"""Serial Lean build and axiom audit for the published Haken modules."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import shutil
import tempfile
import time

ROOT = Path(__file__).resolve().parent
LIB = 'MyMathProject.TopologyPilot.'
TOOLCHAIN = (ROOT / 'lean-toolchain').read_text(encoding='utf8').strip()
VERSION = TOOLCHAIN.split(':v')[-1]
import ctypes
from ctypes import c_uint32, c_size_t
from contextlib import contextmanager

class PerformanceInfo(ctypes.Structure):
    _fields_ = [('cb',c_uint32)] + [
        (name,c_size_t) for name in 'used limit peak physical free cache kernel paged nonpaged page'.split()
    ] + [(name,c_uint32) for name in ('handles','processes','threads')]

def headroom():
    info = PerformanceInfo()
    if not ctypes.windll.psapi.GetPerformanceInfo(ctypes.byref(info),ctypes.sizeof(info)):
        raise RuntimeError("Cannot query Windows commit and physical memory.")
    unit = info.page / (1024**3)
    return (info.limit-info.used)*unit, info.limit*unit, info.free*unit

@contextmanager
def serial_build():
    """One check per worktree. Windows releases mutex ownership even on a crash."""
    if os.name != 'nt':
        yield
        return
    kernel = ctypes.windll.kernel32
    kernel.CreateMutexW.restype = ctypes.c_void_p
    name = 'Local\\LeanHaken_' + hashlib.sha256(str(ROOT).lower().encode()).hexdigest()
    handle = ctypes.c_void_p(kernel.CreateMutexW(None,False,name))
    if not handle.value:
        raise RuntimeError('Could not reserve the compiler.')
    try:
        if kernel.WaitForSingleObject(handle,0) not in [0,128]:
            raise RuntimeError('A verification of this copy is already in progress.')
        try:
            yield
        finally:
            kernel.ReleaseMutex(handle)
    finally:
        kernel.CloseHandle(handle)

def checked_run(command, **kwargs):
    """Keep substantial Windows commit capacity available for other applications."""
    if os.name != 'nt':
        return subprocess.run(command, **kwargs)
    check = kwargs.pop('check',False)
    start = time.monotonic()
    while True:
        remaining,limit,free = headroom()
        if remaining >= max(13,0.3*limit) and free >= 3.5:
            break
        if time.monotonic() - start > 120:
            raise RuntimeError(f'Insufficient Windows memory to start safely ({remaining:.1f} GiB commit, {free:.1f} GiB RAM free).')
        time.sleep(2)
    with subprocess.Popen(command, **kwargs) as proc:
        try:
            while True:
                try:
                    out,err = proc.communicate(timeout=0.75)
                    break
                except subprocess.TimeoutExpired:
                    remaining,limit,free = headroom()
                    if remaining < max(8,0.23*limit) or free < 1.6:
                        raise RuntimeError(f'Stopping this check to preserve Windows memory ({remaining:.1f} GiB commit, {free:.1f} GiB RAM free).')
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.communicate()
        result = subprocess.CompletedProcess(command,proc.returncode,out,err)
    if check:
        result.check_returncode()
    return result

def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024*1024), b''):
            h.update(block)
    return h.hexdigest()

def source_ok(path, expected, allow_eol=False):
    if digest(path)==expected:
        return True
    if not allow_eol:
        return False
    # Git checkouts of the upstream libraries may use LF or CRLF.
    data = path.read_bytes().replace(b'\r\n', b'\n')
    return any(hashlib.sha256(content).hexdigest()==expected
               for content in (data, data.replace(b'\n', b'\r\n')))

def check_sources(files, expected):
    errors = sorted(set(files).symmetric_difference(expected))
    for key, path in files.items():
        if key in expected and (not path.is_file() or
                not source_ok(path, expected[key], allow_eol=not key.startswith('haken/'))):
            errors.append(key)
    if errors:
        raise RuntimeError('Missing or changed source files, first ten: '+str(errors[:10]))
    print('Checked source inventory:', len(files), flush=True)

def package_dirs(base):
    lock = json.loads((base/'lake-manifest.json').read_text(encoding='utf8'))
    paths = []
    for entry in lock['packages']:
        name = entry['name']
        lib = base/entry['dir'] if entry['type']=='path' else base/lock['packagesDir']/name
        paths.append((name,lib))
    return paths

def local_sources(modules, deps, lean, sources):
    """Resolve every module named by the Lean elaborator to real source text."""
    roots = dict(deps)
    known = {'Mathlib':'mathlib','Batteries':'batteries','Aesop':'aesop',
             'ImportGraph':'importGraph','Plausible':'plausible',
             'ProofWidgets':'proofwidgets','LeanSearchClient':'LeanSearchClient',
             'Cli':'Cli','Qq':'Qq'}
    tc = lean.parent.parent / 'src' / 'lean'
    roots['toolchain'] = tc
    roots['haken'] = ROOT
    files = {}
    for name in sorted(set(modules).union(sources)):
        if name in sources:
            owner, src = 'haken', sources[name]
        else:
            parts = name.split('.')
            owner = known.get(parts[0],'toolchain')
            if parts[0]=='Lake':
                parts.insert(0,'lake')
            src = roots[owner].joinpath(*parts).with_suffix('.lean')
        if not src.is_file():
            raise FileNotFoundError('Missing imported source ' + name + ': ' + str(src))
        key = owner + '/' + src.relative_to(roots[owner]).as_posix()
        files[key] = src
    return files

def inspect_log(log, deps, lean, sources, expected):
    modules = [line[9:] for line in log.splitlines() if line.startswith('imported|')]
    if len(modules)<len(sources)-1:
        raise RuntimeError('Lean did not report the module closure')
    missing = set(sources)-set(modules)-{'Audit'}
    if missing:
        raise RuntimeError('Local source outside the main import closure: ' + str(missing))
    checked = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log,re.S)
    requested = re.findall(r'(?m)^#print axioms ([.\w]+)',sources['Audit'].read_text(encoding='utf8'))
    clean = re.findall(r"'([^']+)' does not depend on any axioms",log)
    reported = [name for name,_ in checked]+clean
    if sorted(requested)!=sorted(reported) or not requested or len(requested)!=len(set(requested)):
        missing = set(requested) - set(reported)
        raise RuntimeError('Incomplete or duplicate axiom audit. Missing: '+str(sorted(missing)[:12]))
    allowed = {'propext','Classical.choice','Quot.sound'}
    for name, axioms in checked:
        extra = {x.strip() for x in axioms.split(',')}-allowed
        if extra:
            raise RuntimeError('Unexpected axioms in ' + name + ': ' + str(extra))
    print('Axiom check:',len(reported),'declarations,',len(clean),'axiom-free',flush=True)
    files = local_sources(modules,deps,lean,sources)
    print('Checking local source files:', len(files),flush=True)
    check_sources(files, expected)
    print('Inventory SHA-256:', digest(ROOT/'sources.json'), flush=True)

def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--libraries', type=Path, default=ROOT,
                        help='Lake project containing the pinned mathlib and packages')
    parser.add_argument('--lean', type=Path, help='use a specific real Lean binary')
    parser.add_argument('--incremental', action='store_true',
                        help='cache successful local modules in .build for resumption')
    parser.add_argument('--sources-only', action='store_true',
                        help='check just the local research sources without invoking Lean')
    parser.add_argument('--check-deps', action='store_true',
                        help='check all pinned sources, library paths and import order without compiling')
    parser.add_argument('--replay', choices=['key','leanchecker','lean4lean'],
                        help='key: replay eight modules separately with Lean4Lean. Other choices: fresh replay.')
    args = parser.parse_args()
    if sum((args.sources_only, args.check_deps, bool(args.replay))) > 1:
        parser.error('choose one of --sources-only, --check-deps or --replay')
    args.jobs = 1
    expected = json.loads((ROOT/'sources.json').read_text(encoding='utf8'))
    paths = list((ROOT/'MyMathProject').rglob('*.lean'))+[ROOT/'Haken.lean', ROOT/'Audit.lean']
    files = {'haken/'+p.relative_to(ROOT).as_posix():p for p in paths}
    check_sources(files, {k:v for k,v in expected.items() if k.startswith('haken/')})
    if args.sources_only:
        print('Project files match. No proof checking requested.')
        return
    exe = 'lean.exe' if os.name=='nt' else 'lean'
    if args.lean:
        lean = args.lean.resolve()
    else:
        if not shutil.which('lean'):
            parser.error('Install elan and run lake exe cache get first.')
        prefix = subprocess.check_output(['lean','--print-prefix'],cwd=ROOT, text=True).strip()
        lean = Path(prefix)/'bin'/exe
    version = subprocess.check_output([lean,'--version'], text=True).strip()
    print(version,flush=True)
    if not re.search(r'\bversion ' + re.escape(VERSION) + r'\b',version):
        raise RuntimeError('Wrong Lean version. Use '+TOOLCHAIN)
    base = args.libraries.resolve()
    deps = package_dirs(base)
    roots = dict(deps,toolchain=lean.parent.parent/'src/lean',haken=ROOT)
    for key in expected:
        owner,tail=key.split('/',1)
        files[key] = roots[owner]/tail
    check_sources(files,expected)
    external = version+digest(base/'lake-manifest.json')+str(base)+digest(ROOT/'sources.json')
    build(args,lean,deps,external,expected)
    if not args.check_deps:
        print('SUCCESS: local build and proof audit passed',flush=True)

def build(args,lean,deps,external,expected):
    libs = dict(deps)
    search = []
    for name, lib in deps:
        if not next(lib.rglob('*.lean'), None):
            raise RuntimeError('Missing local dependency source ' + str(lib))
        obj = lib / '.lake/build/lib/lean'
        # The Lean CLI package is used only in development tools.
        if name=='Cli' and not obj.is_dir():
            continue
        if not obj.is_dir() or (obj / 'MyMathProject').exists():
            raise RuntimeError('Invalid dependency object path ' + str(obj))
        search.append(str(obj))
    directory = ROOT/'MyMathProject/TopologyPilot'
    sources = {LIB + f.stem:f for f in directory.glob('HK*.lean')}
    for name in ('Haken','Audit'):
        if (ROOT/(name+'.lean')).exists():
            sources[name] = ROOT/(name+'.lean')
    if not {'Audit','Haken'} <= sources.keys():
        raise FileNotFoundError('Both Haken.lean and Audit.lean must be present.')
    deps_by_module = {}
    for name, src in sources.items():
        txt = src.read_text(encoding='utf8')
        if re.search(r'(?m)^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b|sorryAx|implemented_by|extern\s*"',txt):
            raise ValueError('Check untrusted or unfinished declaration in ' + str(src))
        local_deps = []
        for dep in re.findall(r'(?m)^\s*(?:public\s+)?import\s+([\w.]+)',txt):
            if dep in sources:
                local_deps.append(dep)
            elif dep=='Lean.Elab.Tactic.Omega':
                if not (lean.parent.parent/'src/lean/Lean/Elab/Tactic/Omega.lean').is_file():
                    raise FileNotFoundError(dep)
            elif dep.startswith('Mathlib.'):
                f = Path(*dep.split('.')).with_suffix('.lean')
                if not (libs['mathlib'] / f).is_file():
                    raise FileNotFoundError(str(f))
            else:
                raise ValueError('Unresolved import ' + dep + ' in ' + str(src))
        deps_by_module[name] = local_deps
    # Topological order, independent of changes to file timestamps.
    order, stack = [],set()
    def visit(key):
        if key in order: return
        if key in stack: raise ValueError('Import cycle: ' + key)
        stack.add(key)
        for dep in deps_by_module[key]: visit(dep)
        stack.remove(key)
        order.append(key)
    for name in sorted(sources): visit(name)
    if not order: raise RuntimeError('No Lean sources')
    if args.check_deps:
        print('Preflight passed:',len(order),'project modules. No proofs compiled.')
        return
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.jobs))
    for var in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PLUGIN_PATH']:
        env.pop(var, None)
    with tempfile.TemporaryDirectory(prefix='HakenBuild-') as tmp:
        out = ROOT / '.build' if args.incremental else Path(tmp)
        out.mkdir(exist_ok=True)
        env['LEAN_PATH'] = os.pathsep.join([str(out)] + search)
        keys = {}
        n = len(order)
        for i,name in enumerate(order,1):
            src = sources[name]
            obj = out.joinpath(*name.split('.')).with_suffix('.olean')
            obj.parent.mkdir(parents=True,exist_ok=True)
            stamp = obj.with_suffix('.key')
            keys[name] = hashlib.sha256((external + digest(src) + ''.join(keys[d] for d in deps_by_module[name])).encode()).hexdigest()
            if args.incremental and name!='Audit' and stamp.is_file() and obj.is_file() and stamp.read_text()==keys[name]+':'+digest(obj):
                print(f'{i}/{n} cached {name}',flush=True)
                continue
            stamp.unlink(missing_ok=True)
            print(f'{i}/{n} compiling {name}',flush=True)
            t = time.monotonic()
            result = checked_run([lean, '-j'+str(args.jobs), '-R', '.', '-o', obj, src.relative_to(ROOT)], cwd=ROOT, env=env, stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log = result.stdout.decode('utf8',errors='replace')
            if log and (result.returncode or name in ('Audit','Haken') or not name.startswith(LIB+'HKPL')):
                print('\n'.join(x for x in log.splitlines() if not x.startswith('imported|')),flush=True)
            elif log.strip():
                print('   Upstream port warnings:', log.count('warning:'),flush=True)
            if result.returncode or ('depends on axioms:' in log and re.search('sorryAx|ofReduceBool|ofReduceNat|Lean.trustCompiler',log)):
                raise RuntimeError('Verification failed: ' + name)
            if not obj.is_file(): raise RuntimeError('Missing output: ' + name)
            if name=='Audit':
                inspect_log(log,deps,lean,sources,expected)
            if args.incremental:
                stamp.write_text(keys[name]+':'+digest(obj))
            print('   %.1fs' % (time.monotonic()-t),flush=True)
        if args.replay=='key':
            checker = lean.with_name('lean4lean.exe' if os.name == 'nt' else 'lean4lean')
            isolated = dict(env, LEAN_NUM_THREADS='1')
            for short in ('HKConclusion','HKLocal','HKLoopTheorem','HKAtlas',
                          'HKPL063','HKPL069','HKThicken','HKCenter'):
                name = LIB + short
                print('Checking declarations in', name, flush=True)
                result = checked_run([checker,'-v',name], cwd=ROOT, env=isolated, check=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                lines = result.stdout.decode('utf8',errors='replace')
                report = re.search(r'checked ([1-9][0-9]*) declarations?',lines)
                if not report or ('replaying '+name) not in lines:
                    raise RuntimeError('Missing Lean4Lean module receipt: '+name)
                print('   '+report.group(),flush=True)
        elif args.replay:
            checker = lean.with_name(args.replay + ('.exe' if os.name == 'nt' else ''))
            isolated = dict(env, LEAN_NUM_THREADS='1')
            print('Fresh proof replay:', checker.name, flush=True)
            checked_run([checker,'--fresh','Haken'], cwd=ROOT, env=isolated, check=True)
        print('Built:',n,'local modules,',len(search),'library paths',flush=True)

if __name__ == '__main__':
    with serial_build():
        run()
