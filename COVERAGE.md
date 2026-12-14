# 全文对照与证明范围

[仓库首页](README.md) · [原文与 Lean 类型逐条对读](STATEMENTS.md) · [外部事实及条件](EXTERNAL_FACTS.md) · [验证记录](verification/README.md)

本项目按论文的数学陈述和推导组织。编号以 [TeX 原稿](paper/Gamma_Values_AMS.tex) 为准，全部 7 个数学节共 12 个定理环境。下表的“输入”省略通常的类型类、变量范围及命题自身的局部前提。没有外部输入的行仍使用 Lean 和 mathlib 的定理。

## 编号命题

| 原稿 | Lean 入口 | 结论 | 使用的外部输入或原文假设 |
| --- | --- | --- | --- |
| [定理 1.1](paper/Gamma_Values_AMS.tex#L91) | [theorem_1_1](GammaPeriods/Claims.lean#L18) | 两个交集、两项排除、次数、Galois 扩张及逆极限 | 比较资料、(O) |
| [定理 1.2](paper/Gamma_Values_AMS.tex#L127) | [theorem_1_2](GammaPeriods/Claims.lean#L33) | 乘性代表、两个交集、自由生成元、秩、展开、半群代数、两项判别和同余 | 比较资料、(O)、CM 资料 |
| [命题 2.1](paper/Gamma_Values_AMS.tex#L178) | [proposition_2_1](GammaPeriods/Claims.lean#L60) | 分母 14 的等式、超越次数至多 3、预测值 4 | 无 |
| [命题 2.2](paper/Gamma_Values_AMS.tex#L211) | [proposition_2_2](GammaPeriods/Claims.lean#L67) | 既约分子域的上界与等号、全体分子域的超越次数 | 上界无，等号用比较资料和 (O) |
| [引理 3.1](paper/Gamma_Values_AMS.tex#L309) | [lemma_3_1](GammaPeriods/Claims.lean#L76) | 从绝对系统的轨道条件推出相对系统的轨道条件 | 简单正规交叉比较图、绝对 (O) |
| [引理 3.2](paper/Gamma_Values_AMS.tex#L392) | [lemma_3_2](GammaPeriods/Claims.lean#L81) | 余特征、多项式性、Tate 线及所选各特征线的作用 | 滤过比较、特征空间资料、Tate–Sen 消失性 |
| [引理 4.1](paper/Gamma_Values_AMS.tex#L489) | [lemma_4_1](GammaPeriods/Claims.lean#L104) | 同权线的周期之比属于非零代数数 | 张量、特征分解、绝对 Hodge 类 |
| [引理 4.2](paper/Gamma_Values_AMS.tex#L576) | [lemma_4_2](GammaPeriods/Claims.lean#L110) | 零权代数性、按权实现 CM 周期与商、非负权有效性 | CM 资料，有独立的无条件零权证明 |
| [引理 5.1](paper/Gamma_Values_AMS.tex#L619) | [lemma_5_1](GammaPeriods/Claims.lean#L117) | 有理线性无关的权推出代数无关 | 比较资料、(O) |
| [引理 5.2](paper/Gamma_Values_AMS.tex#L641) | [lemma_5_2](GammaPeriods/Claims.lean#L125) | 饱和子格的有理函数下降及非负支持 | 无 |
| [推论 6.1](paper/Gamma_Values_AMS.tex#L765) | [corollary_6_1](GammaPeriods/Claims.lean#L134) | 乘积的次数和不同模 1 权的线性无关 | 比较资料、(O) |
| [命题 7.1](paper/Gamma_Values_AMS.tex#L793) | [proposition_7_1](GammaPeriods/Claims.lean#L143) | 单位恰为非零代数数，单位群同构 | 有效比较、算术资料、(O)、(U) |

[Claims.lean](Claims.lean) 是逐条检查脚本。[GammaPeriods/Claims.lean](GammaPeriods/Claims.lean) 包含定理和证明。综合使用时可从 [Article.results](GammaPeriods/Results.lean) 取得适用于所有分母的版本。单独引用定理时，宜用上表中的入口以减少参数。

## 第 1 节　对象与主定理

* [Basic](GammaPeriods/Basic.lean) 在复数内选取代数数域 `k`。`G` 取实 Gamma 的复数像。[Integrals](GammaPeriods/Integrals.lean#L49) 按有理半代数域上绝对可积的有理函数定义实周期，积分域要求分母非零。[Periods](GammaPeriods/Periods.lean#L72) 分别处理实部和虚部，并构造复数子代数。中间使用有限体积的标准形式。
* [Orbit](GammaPeriods/Orbit.lean#L64) 取包含周期的最小中间域 `Fr periods`，并给出分式表示。[Expressions](GammaPeriods/Expressions.lean) 定义 `K N` 和正实分支的 `A N b m`。[Weights](GammaPeriods/Weights.lean#L9) 使用单位群上的分数部分、成对和恒定的整数格及其非负锥，求和范围是 1 到 N−1，允许非既约分子。
* [Branches](GammaPeriods/Branches.lean) 处理其他有理幂分支。[Pi](GammaPeriods/Pi.lean)、[GammaDegree](GammaPeriods/GammaDegree.lean) 和 [Article](GammaPeriods/Article.lean) 给出关于 π 的交集、排除与 Gamma 次数。定理 1.1 的扩张在第 6 节说明。
* [Saturation](GammaPeriods/Saturation.lean)、[Lattice](GammaPeriods/Lattice.lean)、[Representatives](GammaPeriods/Representatives.lean) 给出格的饱和性、收缩与乘性代表。[DirectSum](GammaPeriods/DirectSum.lean) 的 `Main.semigroupEquiv` 直接以交集子代数为终点，`Main.unique_expansion` 给出有限支撑系数的存在唯一性。[ComparisonFacts.any_choice](GammaPeriods/Results.lean#L36) 允许任意满足代表条件的乘性选择。
* 例子包括 Γ(1/3) 的三次幂、Γ(1/3) 本身的次数及排除、Γ(1/3)³/π 和 Γ(1/3)³/π² 的归属。可直接运行 [Examples.lean](Examples.lean)。[DistinctWeights](GammaPeriods/DistinctWeights.lean) 另给出不同权的线性无关性。

## 第 2 节　既约分子

[Fourteen](GammaPeriods/Fourteen.lean) 处理分母 14 的显式 Gamma 恒等式及反例。[Hurwitz](GammaPeriods/Hurwitz.lean)、[Characters](GammaPeriods/Characters.lean)、[Euler](GammaPeriods/Euler.lean) 和 [Rank](GammaPeriods/Rank.lean#L70) 把奇特征、导子和缺失 Euler 因子写成 `survives` 及 `r`。[Spanning](GammaPeriods/Spanning.lean) 处理所有列生成的空间。[ExactRank](GammaPeriods/ExactRank.lean) 与 [SmallDenominators](GammaPeriods/SmallDenominators.lean) 给出精确秩和小分母计算，包括 r₁₄ = 3 以及导子 7 处的特征行为。

[ZeroWeight](GammaPeriods/ZeroWeight.lean) 的 `Distribution.algebraic_of_zero` 独立证明零权的代数性。用这个结果和清分母论证得到无条件上界，再由引理 5.1 补上条件性下界。命题 2.1 中“预测为四”形式化为数值公式的计算，历史出处见原稿。

## 第 3 节　周期关系与代入

1. [External](GammaPeriods/External.lean) 与 [References](GammaPeriods/References.lean) 组织共同数域、相对及绝对直和。由有限体积的表示得到任意有限列周期在同一比较矩阵上的多项式表示。Galois 群与比较的几何来源见 [外部输入](EXTERNAL_FACTS.md)。
2. [Auxiliary](GammaPeriods/Auxiliary.lean) 和 [LocalModel](GammaPeriods/LocalModel.lean) 处理开图、交换收缩和局部同伦。[SNCComparison](GammaPeriods/SNCComparison.lean)、[Squares](GammaPeriods/Squares.lean#L147) 及 [Resolution](GammaPeriods/Resolution.lean) 从覆盖、正合性、局部判据、Künneth 及比较方块数据推出所选直和块的同构和 Tate 因子。`Monodromy.relative` 做轨道条件的下降。
3. [RationalDescent](GammaPeriods/RationalDescent.lean)、[BaseExtension](GammaPeriods/BaseExtension.lean#L137) 和 [Zariski](GammaPeriods/Zariski.lean) 处理有理方程、基变换及连通分量。群按可逆矩阵的点与方程处理。此处不需要把代数群概形本身作为 Lean 对象。
4. [TateCharacter](GammaPeriods/TateCharacter.lean)、[LocalField](GammaPeriods/LocalField.lean)、[Semilinear](GammaPeriods/Semilinear.lean) 和 [GradedBase](GammaPeriods/GradedBase.lean) 处理局部作用、不同扭曲的分离及特征空间基变换。[MixedLines](GammaPeriods/MixedLines.lean) 和 [Simultaneous](GammaPeriods/Simultaneous.lean) 给出同一参数对全部所选线的作用。这里采用半线性系数的分离论证。引理 3.2 的接口以复点群同态和每个矩阵元的多项式见证表达余特征。构造阶段无需 (O)，保存周期关系时才使用 (O)。

## 第 4 节　分圆 CM 周期

[Separability](GammaPeriods/Separability.lean) 计算迹对偶和匹配嵌入的幂等元。[HodgeClasses](GammaPeriods/HodgeClasses.lean)、[EigenTensor](GammaPeriods/EigenTensor.lean) 用张量与对偶把同权问题化为型 (0,0)，再从绝对 Hodge 输入读出代数系数。[CurveInputs](GammaPeriods/CurveInputs.lean) 将给定的 CM 型和有效比较资料用于构造周期。[CMProducts](GammaPeriods/CMProducts.lean) 处理非负权的乘积及任意整数权的商。

[FermatArc](GammaPeriods/FermatArc.lean)、[FermatCycle](GammaPeriods/FermatCycle.lean)、[Regular](GammaPeriods/Regular.lean)、[Differentials](GammaPeriods/Differentials.lean) 处理弧、回路、微分及其局部延拓。[CurveIntegrals](GammaPeriods/CurveIntegrals.lean)、[Rotations](GammaPeriods/Rotations.lean)、[Betti](GammaPeriods/Betti.lean)、[HolomorphicBasis](GammaPeriods/HolomorphicBasis.lean) 与 [CurveProjectors](GammaPeriods/CurveProjectors.lean) 在所给曲线比较数据上计算周期和特征投影。

[Carry](GammaPeriods/Carry.lean) 和 [ExactPower](GammaPeriods/ExactPower.lean) 对应[原稿的幂次公式](paper/Gamma_Values_AMS.tex#L554)。对公分母 q，`Fermat.power_in_field` 证明 A 的 Nq 次幂属于 F，并给出相应权的 Laurent 单项式。`Article.ComparisonFacts.power_action` 在 (O) 下给出其变换式。`Specialization.At` 记录有理式分母在指定点非零，避免以一个未定义点上的商进行代入。

[BetaTypes](GammaPeriods/BetaTypes.lean) 对 3、4、5、6、7、8、9、10、12、14、15、16、18、20、22、24、30、36、42 这 19 个分母提供独立的有效权构造。应用 [finite_certificate](GammaPeriods/Results.lean#L41) 可在这些层次省去 `CMFacts`，仍需比较资料和 (O)。这一有限集并无限制一般定理 1.2 的量词。

### 从周期代入到权格缩放

[原稿的有序乘积](paper/Gamma_Values_AMS.tex#L442) 和 [缩放公式](paper/Gamma_Values_AMS.tex#L613) 可分别通过以下声明检查。这条证明路线从 Fermat 曲线和 Tate 线出发，在 Laurent 环里扩充到代数元，避免为每个代表另选比较系统。

1. [substitution](GammaPeriods/Simultaneous.lean#L12) 将任意有限列周期同时放入一个系统，保留有序余特征乘积与关系保持的见证。不同余特征之间无需交换。
2. [finite_motion](GammaPeriods/Scaling.lean#L12) 在同一代入中处理该列、π 和所有 Bⱼ。各周期的 Laurent 多项式支持在非负锥内。
3. [scaling](GammaPeriods/Scaling.lean#L67) 对任意乘性代表族给出同一有限型代数上的代入，全部代表按各自的权缩放。关键是 [algebraic_preserves](GammaPeriods/RadicalMotion.lean#L30) 和 [algebraic_rep](GammaPeriods/RadicalMotion.lean#L88)。
4. [rational_scaling](GammaPeriods/Scaling.lean#L158) 对任意有限列周期域元素给出分式。分子分母均有非负支持，分母在单位点非零，与所有代表的多项式关系在有理函数域中成立。这里用 [chart_fractions](GammaPeriods/Scaling.lean#L121) 在分式域上提升单射。

## 第 5 节　代数无关性与下降

[Independence](GammaPeriods/Independence.lean) 使用环面代入分离不同的权单项式。[Laurent](GammaPeriods/Laurent.lean)、[Chart](GammaPeriods/Chart.lean)、[Pullback](GammaPeriods/Pullback.lean) 和 [Specialization](GammaPeriods/Specialization.lean) 处理饱和格、Laurent 环和特化。引理 5.2 在形式化中允许任意非零常数，因而可直接应用于原文的代数无关常数。这里用弱零点定理的特化论证。[Descent](GammaPeriods/Descent.lean)、[Axis](GammaPeriods/Axis.lean) 与 [Order](GammaPeriods/Order.lean) 处理交集、坐标阶数与判别。定理 1.2 的两个交集分别以中间域和半群代数映射的像表示。

## 第 6 节　扩张及作用

[Arguments](GammaPeriods/Arguments.lean#L45) 的 `allGamma` 遍历除非正整数以外的全部有理点。[Kummer](GammaPeriods/Kummer.lean)、[Krull](GammaPeriods/Krull.lean)、[Tower](GammaPeriods/Tower.lean)、[Limit](GammaPeriods/Limit.lean) 构造扩张和层间相容性。[ComplexLimit](GammaPeriods/ComplexLimit.lean#L10) 用复单位根的直积子群表示逆极限，整除关系 N ∣ M 的转移映射为 M/N 次幂。`≃ₜ*` 包括拓扑相容性。[GaloisAction](GammaPeriods/GaloisAction.lean) 的 `Tower.action_on_all` 还给出非既约分子在内的作用公式。

[Corollary](GammaPeriods/Corollary.lean) 以同一有限指标集表示乘积，允许负整数指数。[ProductsFamily](GammaPeriods/ProductsFamily.lean) 中 `GammaProduct.independent` 允许各乘积使用各自的有限列表。空乘积和模 1 的比较仍由同一公式处理。

## 第 7 节　单位

[UnitInputs](GammaPeriods/UnitInputs.lean) 单独给出命题 7.1 所用的数据，无需 CM 型或 Hodge–Tate 输入。[OrbitDimension](GammaPeriods/OrbitDimension.lean) 从 (O) 证明下界，结合 (U) 得到维数等式。[Spread](GammaPeriods/Spread.lean)、[Weil](GammaPeriods/Weil.lean) 和 [RawReduction](GammaPeriods/RawReduction.lean) 使用分层、有限置换作用和权估计。[Frobenius](GammaPeriods/Frobenius.lean) 及 [JordanMatrix](GammaPeriods/JordanMatrix.lean) 处理半单部分、正权和零权投影。[Relations](GammaPeriods/Relations.lean)、[UnitsProof](GammaPeriods/UnitsProof.lean) 将轨道上常值转化为代数性，以坐标的代数无关性和超越次数处理原稿关于轨道和位形的论证。

## 如何理解覆盖范围

编号命题的计数反映原文与 Lean 声明的对应。对证明内容的判断还需要阅读定理的参数及其定义。本文档列出主要非编号推导，保留原稿供对照。引言中的文献综述、历史断言、参考文献和 AI 披露未当作数学定理处理，例如引言引用的关于 e 的结果。若要从原文的几何对象直接调用这些定理，须先实现 [外部资料](EXTERNAL_FACTS.md) 中列出的坐标接口。
