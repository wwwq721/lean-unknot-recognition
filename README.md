# Unknot recognition in Lean 4 · 平凡结判定

**Partial formalization of Haken's method for tame knots in the 3-sphere.** This project proves a geometric compression-disk criterion under explicit chart hypotheses and verifies finite searches on tetrahedral face pairings. The full decision theorem for arbitrary planar knot diagrams remains open **in this formalization**. The classical mathematical problem is decidable.

**本项目形式化了 Haken 平凡结判定法的部分证明。** 核心结论讨论三维球面中的环境同痕。输入一幅任意纽结图并保证给出正确的是非答案，仍有几步尚未形式化。

[Theorems / 主要定理](Haken.lean) · [Build / 本地核验](skill.md) · [Module guide / 修改说明](修改说明.md) · [Axiom audit / 公理检查](Audit.lean)

## Geometric criterion · 几何判据

Let $K$ be the core of a closed tube in the 3-sphere. Assume the tube coordinates extend over the closed tube, the exterior admits the specified piecewise linear (PL) charts with boundary half-space coordinates, and the interior charts satisfy the stated local compatibility with finite Euclidean coordinates. Then

> The exterior contains a properly embedded disk with essential boundary on the tube wall **if and only if** the core is ambient isotopic in the 3-sphere to the standard circle.

在上述管坐标、分片线性图册及相容性条件下，结外部有一张恰当嵌入的盘，其边界在管壁环面上不可缩，当且仅当管芯能通过整个三维球面的环境同痕变成标准圆周。

Read [`HKDirect.compression_iff`](MyMathProject/TopologyPilot/HKConclusion.lean#L31) with [the definition of compression](MyMathProject/TopologyPilot/HKLoopOutput.lean#L15) and [the ambient isotopy model](MyMathProject/TopologyPilot/HKSphere.lean). The input disk can be topological. [The marked loop theorem application](MyMathProject/TopologyPilot/HKLoopTheorem.lean) produces a PL disk whose boundary may change. [The disk chart construction](MyMathProject/TopologyPilot/HKAtlas.lean) and [the isotopy on the tube](MyMathProject/TopologyPilot/HKShear.lean) handle the geometric implication.

## What the search returns · 如何解读结果

[`HKLocal.classify`](MyMathProject/TopologyPilot/HKLocal.lean#L49) takes a face pairing and an edge list. Its result is evidence to interpret with the corresponding theorem.

| Result | What the search has established | What is needed for a knot conclusion |
| --- | --- | --- |
| `some true` | A basic disk candidate passes the marked intersection test. | `HKLocal.yes` uses a valid meridian, a transverse parametrization for one witness, and the geometric hypotheses. |
| `some false` | No basic vector of positive Euler characteristic contains a quadrilateral. | `HKLocal.reject` uses exterior coordinates, the PL domain and `NormalizeQuad`. It does not require the marking to be correct. |
| `none` | The two tests are inconclusive. | No conclusion about the knot. |

同一个单四面体配对，选择棱 `a` 得到 `some true`，换成棱 `b` 得到 `none`。选错标记导致搜索失败时，程序会保留“未定”的可能。见 [`HKLocal.controls`](MyMathProject/TopologyPilot/HKLocal.lean) 和 [输入数据](MyMathProject/TopologyPilot/HKExamples.lean)。

### Remaining work · 尚待证明

1. Construct the exterior, tube and compatible charts from arbitrary valid diagrams and prove the correspondence.
2. Prove the needed relative normal-surface reduction, including the hypothesis [`NormalizeQuad`](MyMathProject/TopologyPilot/HKLocal.lean) for the negative test.
3. Resolve inconclusive inputs and establish the boundary and extraction hypotheses used in [the conditional recognition theorems](MyMathProject/TopologyPilot/HKConclusion.lean).

## Reproduce · 复核

With Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or newer, run these commands in the repository root. On Windows, `py -3` can replace `python`.

```sh
python verify.py --sources-only
lake exe cache get
python verify.py --check-deps
python verify.py --incremental
```

The first and third commands only check inputs. The last one compiles the proof modules serially and audits the declarations. See [the guide](skill.md) for memory limits and optional replay.

| Recorded check for these sources | Scope |
| --- | --- |
| Lean 4.35.0 | 214 local files compiled in stages. The public Lake setup was checked separately with the pinned dependencies installed locally. |
| [Axiom audit](Audit.lean) | 121 declarations. Only `propext`, `Classical.choice` and `Quot.sound` were reported. The hypotheses remain in the theorem statements. |
| [Lean4Lean](https://github.com/digama0/lean4lean) | 180 declarations across eight modules replayed against their compiled imports. |
| Full fresh replay | Interrupted by a memory guard. No successful full replay is claimed. |

## Sources and prior work · 出处与已有工作

The underlying recognition method is classical. See [Haken (1961)](https://doi.org/10.1007/BF02559591), [Hass, Lagarias and Pippenger](https://arxiv.org/abs/math/9807016), [Burton and Ozlen](https://arxiv.org/abs/1211.1079) and [Lackenby's survey](https://people.maths.ox.ac.uk/lackenby/algorithmic-3-manifold-theory-21012020.pdf).

Citation correction for [HKLocal.lean](MyMathProject/TopologyPilot/HKLocal.lean#L7) — Lemmas 9 and 10 appear in [Burton and Ozlen, version 1, p. 10](https://arxiv.org/pdf/1211.1079v1#page=10). The checked source files retain their original bytes.

Other approaches include [Fish and Lisitsa's automated equational proofs for knot diagrams](https://arxiv.org/abs/1405.4211), [Dhanwani, Saraf and Singh's residual finiteness theorem](https://arxiv.org/abs/2403.17703), [knot theory in Isabelle/HOL](https://isa-afp.org/entries/Knot_Theory.html) and [formalized knot moves for a specific diagram family](https://github.com/JoseBrox/Knot-moves-formalization). No priority claim is made here.

The 70 `HKPL` modules adapt code from [frenzymath/PoincareConjecture at 62db01af](https://github.com/frenzymath/PoincareConjecture/tree/62db01af9388dc1d9b56b66d6674f4c09b2318a2). See [local adaptations](修改说明.md), [upstream modification history](MODIFICATIONS.md), [notices](NOTICE) and [Apache 2.0 terms for the applicable material](LICENSES/Apache-2.0.txt).
