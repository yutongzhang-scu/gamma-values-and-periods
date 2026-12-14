# 外部事实、原文假设与证明边界

[首页](README.md) · [逐节对照](COVERAGE.md) · [命题类型](STATEMENTS.md) · [接口展开](verification/inputs.txt)

本文件区分三个层次。

1. **原文假设**。轨道包含 (O) 与第 7 节的上界 (U) 仍需作为命题参数提供。即使某篇文献声称给出相应结论，也没有据此在工程中消去它们。
2. **外部数学资料**。将文献中的比较、上同调、Hodge 理论、CM 和权估计在有限维坐标中需要的性质列为显式结构或命题字段。引用给出复核线索。部分字段需要若干定理、几何构造与选基的兼容性共同推出。
3. **Lean 内部证明**。对任意满足这些条件的资料，逐条证明 [Claims](GammaPeriods/Claims.lean) 中的结论。`Audit.lean` 检查公理依赖。参数可以是很强的命题，公理检查无法判定它们在几何情形下是否成立。

**仍须人工核对的部分**是从具体几何对象构造这些接口的步骤。本库未给出 `∃ C, Nonempty (ComparisonFacts C) ∧ C.O`，也未为每个 N 构造真实阿贝尔簇族并给出 `CMFacts N`。下列“出处”指数学来源，未经 Lean 验证其足以推出所有坐标字段。引用时应包含相应输入条件。

## 1　原文保留的两个假设

### (O)　轨道包含

[原稿第 3 节](paper/Gamma_Values_AMS.tex#L282) 的比较矩阵 P 取 de Rham 到 Betti 的方向。对定义域中的每个绝对系统，要求 Betti 坐标中的有理方程在 2 进侧切出连通单值群，并且对所有代数数系数多项式 f，若 f(P) = 0，则对该群的每个复点 g 有 f(gP) = 0。

* [Catalogue.O](GammaPeriods/External.lean#L31) 的量词只覆盖给定 `C.diagrams` 中的绝对系统。比较资料中的直和条件确保所需系统可以共同选取。对相对系统的断言由 [引理 3.1](GammaPeriods/Claims.lean#L76) 得到。
* [G₂](GammaPeriods/BaseExtension.lean#L73) 采用有限指数子群上的多项式消失条件，[Monodromy.O](GammaPeriods/BaseExtension.lean#L137) 要求有理方程和左作用下的关系保持。[Zariski](GammaPeriods/Zariski.lean) 将其与复侧的连通分量联系。
* [OpenAI, *Monodromy and algebraic relations among periods*, Theorem 7.3](https://github.com/openai/math/blob/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf) 的 2026-12-11 版本第 41 页有 “compatibly presented system” 条件。文中的 Betti 到 de Rham 比较 c 对应这里的 P = c⁻¹，右乘变为取逆后左乘。在 GL 上可清除行列式的幂。要从该文应用到这里还需验证系统满足其条件。原稿也明确将 (O) 作为假设。

### (U)　超越次数上界

[原稿第 7 节](paper/Gamma_Values_AMS.tex#L782) 的上界只对所用绝对系统提出。[Catalogue.U](GammaPeriods/External.lean#L33) 采用 [Zariski.bound](GammaPeriods/Zariski.lean)，比较 k(P) 的超越次数和群的坐标函数代数的超越次数。[OrbitDimension](GammaPeriods/OrbitDimension.lean) 从 (O) 和矩阵可逆性证明相反方向，再由两项条件得到等式。[Long–Le Blanc §8.4–8.5](https://hexagonmath.org/pdf/2612.01535v1) 第 21 页 Hypothesis G 提供相关背景。`Article.results` 仅在最后一个蕴含中引入 (U)。

## 2　比较资料

[Catalogue 与 ComparisonFacts](GammaPeriods/External.lean) 按 `pieces`、`diagrams`、`curve` 记录所选系统及曲线块。`DiagramSum` 记录共同数域、有限指标、相对比较矩阵和 2 进表示，以及绝对比较图。`C.curve` 是选择哪些 Betti 数据用于比较的谓词。要求的外部资料如下。

| 字段 | 需要提供的数学信息 | Lean 在给定输入后完成的步骤 |
| --- | --- | --- |
| `hms` | 每个有限有理半代数体积属于某一相对块矩阵元的 k 线性张成 | 实积分化为体积，复周期的共同多项式表示 |
| `sums` | 对每个 N ≥ 3 和有限块族，给出包含各块及 Fermat 曲线、Tate 线的共同系统和相容的简单正规交叉图 | 提取直和块，导出相对比较和轨道条件，构造联合代入 |
| `genus` | 选定 Fermat 曲线的全纯微分空间维数为 (N−1)(N−2)/2 | 结合显式微分、独立性和计数得到基与特征 |
| `filtered` | 对每个 k 到 ℂ₂ 的嵌入，给定分次比较矩阵、非负滤过与 Tate、曲线块和自同构的相容资料 | 计算每条线的次数，证明余特征落在所需连通群并逐项为多项式 |
| `tateSen` | 不同 Tate 扭曲间的半线性系数为零 | 推广到有限指数子群并分离权 |

### 有效周期与简单正规交叉

[Huber–Müller-Stach, *Periods and Nori Motives*, 2025-07-01 更正版](https://home.mathematik.uni-freiburg.de/arithgeom/preprints/buch-errata/buch-errata.pdf) 的 Theorem 12.2.1（印刷页 273，PDF 第 295 页）和 Lemma 12.2.4（印刷页 277，PDF 第 299 页）用于有效周期比较。这里在倒置 2πi 之前取周期。`ComparisonFacts.hms` 使用从积分到矩阵元张成空间的方向。第 4 节的 `Cyclotomic.HMS` 使用有效矩阵元属于周期环的方向。

[Long–Le Blanc §8.1](https://hexagonmath.org/pdf/2612.01535v1) 第 16 页和 [原文引理 3.1 的证明](paper/Gamma_Values_AMS.tex#L315) 涉及由简单正规交叉对构造辅助光滑簇的步骤。`sums` 除有限直和外，还要提供 [DiagramSum](GammaPeriods/References.lean#L14) 内的 [ComparisonDiagram](GammaPeriods/Squares.lean#L147)。具体包括相对长正合列中所需的正合性、覆盖谱序列给出的有限滤过与等变提升、局部同伦消失及茎判据、Künneth 分解、两种比较方块和 Tate 因子。以上是实际的外部要求，不能将整个字段简单等同于一条文献定理。

[Betti](GammaPeriods/Betti.lean#L119) 与 [CurveH1](GammaPeriods/CurveIntegrals.lean#L53) 需要具体的曲线上同调、积分配对、投影、Tate 列及旋转相容性。曲线亏格来自光滑平面曲线的亏格公式。相关微分、回路与周期计算见 [原稿第 4 节](paper/Gamma_Values_AMS.tex#L510)。

### p 进比较

* [Beilinson, *p-adic periods and derived de Rham cohomology*, Theorem 3.6](https://arxiv.org/pdf/1102.1294)（PDF 第 14 页）给滤过的 de Rham 比较。应用还需形成边界交的相对锥、取分次、限制到局部分解群、处理基变换并与代数自同构相容。实际接口为 [Two.Filtered](GammaPeriods/Cocharacters.lean#L12) 和 [Article.Filtration](GammaPeriods/HolomorphicBasis.lean#L40)。一般版本的引理 3.2 使用 [DeRhamActions](GammaPeriods/GradedBase.lean#L36)。
* [Brinon–Conrad, *CMI Summer School Notes on p-adic Hodge Theory*, Theorem 2.2.7](https://math.stanford.edu/~conrad/papers/notes.pdf)（PDF 第 15 页）给非零扭曲的固定向量消失。见 [Two.TateSen](GammaPeriods/LocalField.lean#L14) 与 [逆圆分特征](GammaPeriods/TateCharacter.lean#L75)。本库使用 Tate 线 ℚ₂(−1) 的次数为 1 的约定。

## 3　分圆 CM 资料

[CMFacts](GammaPeriods/External.lean) 针对一个固定分母 N。它适用于完整的定理 1.2 和引理 4.2。引理 4.1 只需其中关于张量与绝对 Hodge 类的部分。

| 字段 | 外部对应及边界 |
| --- | --- |
| `tensors` | [Tensors](GammaPeriods/HodgeClasses.lean#L28) 选择带基的秩一 E 线族，记录非零周期、两个 Hodge 指数、单位、张量、对偶与 Tate 线。选用诱导基后，乘法和逆写成等式。 |
| `ambient`、`realization` | [EigenTensor](GammaPeriods/EigenTensor.lean#L35) 要求所选线在阿贝尔上同调张量中的有理向量、特征分解、独立的 de Rham 坐标及双分次相容性。包括极化、Künneth 和代数投影实现的后果。 |
| `absoluteHodge` | [Deligne](GammaPeriods/HodgeClasses.lean#L22) 对指定环境要求 Hodge 类为绝对 Hodge 类，且其 de Rham 坐标属于 k。 |
| `effective`、`hms` | [HMS](GammaPeriods/HodgeClasses.lean) 只对所选有效比较矩阵要求每个矩阵元是积分周期。 |
| `cmTypes` | [CMTypes](GammaPeriods/CurveInputs.lean#L74) 对每个从共轭对中各选一元的集合给出指标为其示性函数的有效因子。[CMFactor](GammaPeriods/CurveInputs.lean#L50) 包含相应的 Betti 与 de Rham 向量。 |
| `jacobian` | [AbelJacobi](GammaPeriods/CurveProjectors.lean#L65) 记录 Fermat 曲线、亏格以及代数幂等元所选择的秩一因子在雅可比簇上同调中的实现和比较。Lean 验证需要使用的投影的幂等性、维数及权计算。 |

[Deligne, *Hodge cycles on abelian varieties*](https://www.jmilne.org/math/Documents/Deligne82.pdf) 参见 Milne 2018 重排版 Proposition 2.9（PDF 第 18 页）、Remark 2.10 后的定义与 Main Theorem 2.11（PDF 第 19 页）。[Milne, *Complex Multiplication*](https://www.jmilne.org/math/CourseNotes/CM.pdf) 参见 2020-07-14 的 0.10 版 Proposition 3.12（PDF 第 30 页）与 Corollary 7.10（PDF 第 54 页）。这些来源分别涉及绝对 Hodge 类及其下降、给定 CM 型的实现及定义域。将其用于所选线族还需给出模型、比较基和投影，详见 [原稿引理 4.1](paper/Gamma_Values_AMS.tex#L489) 和 [引理 4.2](paper/Gamma_Values_AMS.tex#L576)。

形式化在 [Separability](GammaPeriods/Separability.lean)、[EigenTensor](GammaPeriods/EigenTensor.lean) 和 [HodgeClasses](GammaPeriods/HodgeClasses.lean) 中处理迹对偶、匹配嵌入以及由绝对类到周期比的推导。零权代数性还有一条不经 CM 资料的 [独立证明](GammaPeriods/ZeroWeight.lean)。

## 4　单位定理的算术资料

[EffectiveFacts](GammaPeriods/UnitInputs.lean) 只有有限体积的有效比较与有限共同直和两项，仍含相容的简单正规交叉比较图。`ComparisonFacts.effective` 证明可由前面的比较资料得到这两个字段。此处可以直接给出更少的输入。

[ArithmeticFacts](GammaPeriods/External.lean) 由 `smooth`、`spreading` 和 `weilII` 组成。

* `smooth q j T` 标记作为剩余域大小为 q、上同调次数为 j 的光滑层项使用的 T。谓词的几何意义须由提供资料者落实。
* [Spread](GammaPeriods/Spread.lean) 需要一个共同 Frobenius 元、q > 1、相对表示的直和分解、各块的有限滤过、每一级与边界交的兼容映射，以及最后一步的连通分支置换表示资料。[Page 与 Components](GammaPeriods/Weil.lean) 给出所用的子商和等变条件。其来源是共同数域上的延拓、良约化、一般基变换、边界交相对复形的谱序列及零次上同调。参见 [原稿第 7 节](paper/Gamma_Values_AMS.tex#L821)。
* [Stratum.weil](GammaPeriods/Spread.lean#L14) 要求每个特征值的绝对值等于 (√q)ʷ，其中整数 w ≥ j。使用的是普通光滑上同调的下界，见 [Deligne, *La conjecture de Weil II*, Corollaire 3.3.5](https://www.numdam.org/item/PMIHES_1980__52__137_0.pdf)（印刷页 206，PDF 第 71 页）。相邻的 3.3.4 讨论紧支撑上同调的上界。具体实例还要对齐几何 Frobenius 的方向和复数嵌入。

在这些资料下，Lean 推出连通群固定零权空间、正权部分的收缩以及单位的代数性。由 [EffectiveFacts.units](GammaPeriods/UnitInputs.lean) 可获得逐点判别和群同构。由 [ComparisonFacts.units](GammaPeriods/Results.lean) 可直接获得自然包含映射的双射性。

## 5　复核方式

在工程根目录构建后运行

```sh
lake env lean Claims.lean
lake env lean Inputs.lean
lake env lean Audit.lean
```

第一项显示 [12 条命题的量词与结论](verification/claims.txt)，第二项列出 [外层参数及其下层结构](verification/inputs.txt)，第三项检查 [项目声明的公理依赖](verification/audit.txt)。若需查看完整定义，可在导入 `GammaPeriods` 后对具体名称使用 `#print`。工程中的 `Paper`、`Realization`、`Systems` 等名称是中间接口，面向论文的最终入口见 [GammaPeriods/Claims.lean](GammaPeriods/Claims.lean)。
