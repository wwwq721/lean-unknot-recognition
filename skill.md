# 如何核验平凡结判定工程 · Reproducing the checks

维护唯一的使用说明入口 `skill.md` 和唯一的修改说明入口 `修改说明.md`。内容可以拆分，但须在入口处索引。

[研究范围和主要结果](README.md) · [模块索引和修改步骤](修改说明.md) · [定理入口](Haken.lean) · [公理清单](Audit.lean) · [核验程序](verify.py)

## 先读结论

从 [compression_iff](MyMathProject/TopologyPilot/HKConclusion.lean#L31) 读几何判据。定理量化了管坐标、外部图册和相容条件。要观察程序能判定哪些输入，先读 [classify](MyMathProject/TopologyPilot/HKLocal.lean#L49)，再看 [controls](MyMathProject/TopologyPilot/HKLocal.lean#L160) 中同一配对在不同标记下的输出。程序接收四面体面配对和棱表。它尚不能直接读取任意纽结图。`none` 表示未定。

## 本地运行 · Reproduction

Use Git, [elan](https://github.com/leanprover/elan) and Python 3.10+. Start in the repository root. The first Lake invocation may download the pinned toolchain, dependencies and compiled mathlib cache. Keep [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json) at the checked revisions.

```sh
python verify.py --sources-only
lake exe cache get
python verify.py --check-deps
python verify.py --incremental
```

1. 第一步核对 214 份项目源码的 SHA-256。第二步取得依赖。Windows 上可把 `python` 换成 `py -3`。
2. 第三步检查 Lean 版本、依赖目录、导入顺序和 [5,611 份源码的清单](sources.json)。前面三步都不会验证本项目的证明。
3. 最后一步按顺序编译各模块，核对 [Audit.lean](Audit.lean) 中的公理报告。运行成功时末尾显示 `SUCCESS: local build and proof audit passed`。这只覆盖定理原文里写明的结论和前提。
4. 首次运行就使用 `--incremental`。中断后重跑相同命令，可复用 `.build` 中校验通过的模块。若要独立从头编译本项目，运行 `python verify.py`。已有完全相同版本的依赖时，见 `python verify.py --help` 中的 `--libraries` 和 `--lean`。

The final command builds serially and checks the axiom report. Repeat it to resume. On Windows the script monitors free RAM and commit headroom during compilation. If the guard stops a check, wait for memory to become available before resuming. Other systems need their own memory monitoring. Avoid parallel verification jobs.

## 可选的额外核验 · Optional replay

```sh
python verify.py --incremental --replay key
```

`key` runs Lean4Lean separately on eight selected modules, using their compiled imports. It requires a compatible `lean4lean` binary next to Lean. For a fresh replay of the import closure of `Haken`, replace `key` with `leanchecker` or `lean4lean` when the corresponding executable is installed. A fresh replay may require substantially more memory. See [the recorded scope](README.md#reproduce--复核) for the checks performed.

上述附加检查不能消除数学前提。全依赖重放曾触发内存保护，尚无完整通过的记录。