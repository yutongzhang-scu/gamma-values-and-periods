# Gamma values and the ring of periods · Lean 4

A conditional Lean formalization of the seven mathematical sections of [Zhang and Yang's paper](https://github.com/yutongzhang-scu/gamma-values-and-periods). All 12 numbered statements have checked Lean counterparts, including both main theorems. The geometric comparison data are explicit parameters. The orbit hypothesis (O) is retained where needed. The additional upper bound (U) is used for the unit theorem in §7.

**Scope.** No concrete geometric catalogue satisfying all the inputs is constructed here. The translation of the cited results into the coordinate interfaces is open to mathematical review. See [external inputs](EXTERNAL_FACTS.md) and [printed types](verification/claims.txt) before citing the results.

## 阅读入口

这份形式化覆盖论文第 1 至 7 节的 12 条编号命题及其主要推导。两个主定理使用实际定义的积分周期环、分式域和有理点 Gamma 值。几何、比较定理和算术输入在定理类型中显式出现。[证明范围](COVERAGE.md) 逐节说明原文和 Lean 证明的对应及差异。

| 想核对的内容 | 入口 |
| --- | --- |
| 两条主定理的完整结论 | [定理 1.1](GammaPeriods/Claims.lean#L18) · [定理 1.2](GammaPeriods/Claims.lean#L33) |
| 12 条命题的原文和 Lean 类型 | [逐条对读](STATEMENTS.md) · [Lean 源码](GammaPeriods/Claims.lean) |
| 各分母的统一结论及任意代表的版本 | [Results.lean](GammaPeriods/Results.lean#L80) |
| 哪些事实来自外部，哪些是原文假设 | [文献及接口](EXTERNAL_FACTS.md) · [Lean 展开记录](verification/inputs.txt) |
| 如何调用定理 | [Examples.lean](Examples.lean) · [示例输出](verification/examples.txt) |
| 如何验证 | [验证记录](verification/README.md) · [公理审计](verification/audit.txt) · [内核重放](verification/replay.txt) |
| 原论文与授权 | [TeX](paper/Gamma_Values_AMS.tex) · [来源及许可](paper/README.md) |

### 数学结论的适用范围

* **定理 1.1** 在 `ComparisonFacts C` 和 `C.O` 下，证明关于 π 的两个交集、排除 1/π 和 √π、既约 Gamma 值的次数、全部合法有理点生成的 Galois 扩张及其拓扑群同构。
* **定理 1.2** 在同一组条件及 `CMFacts N` 下，对每个 N ≥ 3 给出权格代表、两个交集、纯超越性与超越次数、半群代数、判别和同余。对指定的 19 个分母另有不依赖 `CMFacts` 的证明。
* **命题 7.1** 可单独由 `EffectiveFacts C`、`ArithmeticFacts C`、`C.O` 和 `C.U` 得到。其他编号命题均不要求 (U)。
* **不需要上述几何输入的结果** 包括命题 2.1、命题 2.2 的上界、引理 5.2、零权代数性和精确幂次落入周期域。

这里的“通过”指 Lean 检查了从指定输入到结论的推导。原文的 (O)、(U) 保留为假设。引用文献的坐标化还包含比较图、投影与滤过的兼容条件。工程没有给出满足所有这些接口的几何实例，也没有将这些条件声明为全局公理。

## 本地复现 · Reproduce

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or newer. Run from the repository root. On Windows, replace `python3` with `py -3` if needed.

```sh
python3 scripts/check.py --hashes
lean --version
lake exe cache get
python3 scripts/check.py --lean
```

The first command verifies the distributed snapshot. The last command runs the inventory, `lake build` and the five Lean checks. On a modified checkout omit `--hashes`. The mathlib cache download is optional and greatly reduces build time. Use [the pinned toolchain](lean-toolchain) and [manifest](lake-manifest.json). No prebuilt project objects are distributed.

只检查主定理的调用方式可在构建后执行 `lake env lean Claims.lean`。在其他 Lean 文件中可以直接写

```lean
import GammaPeriods

open GammaPeriods GammaPeriods.Article

#check Claims.theorem_1_1
#check Claims.theorem_1_2
#check Article.results

example {C : Catalogue} (R : ComparisonFacts C) (o : C.O) :
    (↑Real.pi : ℂ)⁻¹ ∉ KZ.periods :=
  (R.first o).inv
```

## Repository notes

The [CI workflow](.github/workflows/lean.yml) runs the source inventory, build and audit on GitHub Actions. Local release checks are documented [here](verification/README.md). Commit the contents of this directory at the repository root, including `.github`, `.gitattributes` and `.gitignore`.

The article is © 2026 Yutong Zhang and Yaoran Yang, [CC BY 4.0](paper/LICENSE). This is an independent Lean translation with some alternative proofs. No separate software license has been selected for the new code.
