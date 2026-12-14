# 论文陈述与 Lean 类型逐条对读

[首页](README.md) · [证明范围](COVERAGE.md) · [外部输入](EXTERNAL_FACTS.md) · [Lean 输出](verification/claims.txt)

左起的链接依次定位原文、原文证明和 Lean 声明。每条先列出原始 TeX，再列出 Lean 的 `#check` 输出，包含隐式参数和外部输入。原文的两条主定理分别在第 6 节和第 5 节证明。打印器使用类型强制转换记号，例如 `↥` 表示把集合或子对象视作类型。

原文摘自 Yutong Zhang 与 Yaoran Yang 的 *Gamma values and the ring of periods*，[CC BY 4.0](paper/README.md)。排版、索引与 Lean 翻译为本项目新增内容。

## Theorem 1.1

[原文](paper/Gamma_Values_AMS.tex#L91-L105) · [原文证明](paper/Gamma_Values_AMS.tex#L725-L763) · [Lean 声明](GammaPeriods/Claims.lean#L18)

```tex
\begin{theorem}\label{first}
Assume \textup{(O)}. Then
\[
 \PP\cap\acl(k(\pi))=k[\pi],\qquad F\cap\acl(k(\pi))=k(\pi).
\]
In particular $1/\pi$ is not a period and $\sqrt\pi$ is not a quotient
of periods. For $0<a<N$ with $\gcd(a,N)=1$,
\[
   [F(\Gamma(a/N)):F]=N.
\]
The extension of $F$ obtained by adjoining all $\Gamma(x)$ with
$x\in\Q\setminus\Z_{\le0}$ is Galois with group
$\varprojlim_{N\ge2}\mu_N$, where for $N\mid M$ the transition map
$\mu_M\to\mu_N$ is $\zeta\mapsto\zeta^{M/N}$.
\end{theorem}
```

```text
GammaPeriods.Claims.theorem_1_1 {C : GammaPeriods.Article.Catalogue} (R : GammaPeriods.Article.ComparisonFacts C)
  (h : C.O) :
  ↑GammaPeriods.KZ.periods ∩ {x | IsAlgebraic (↥GammaPeriods.k⟮↑Real.pi⟯) x} = ↑GammaPeriods.k[↑Real.pi] ∧
    ↑GammaPeriods.Article.F ∩ {x | IsAlgebraic (↥GammaPeriods.k⟮↑Real.pi⟯) x} = ↑GammaPeriods.k⟮↑Real.pi⟯ ∧
      (↑Real.pi)⁻¹ ∉ GammaPeriods.KZ.periods ∧
        ↑√Real.pi ∉ GammaPeriods.Article.F ∧
          (∀ (a N : ℕ),
              0 < a →
                a < N →
                  a.Coprime N →
                    Module.finrank ↥GammaPeriods.Article.F ↥(↥GammaPeriods.Article.F)⟮GammaPeriods.G (↑a / ↑N)⟯ = N) ∧
            IsGalois ↥GammaPeriods.Article.F ↥(GammaPeriods.Tower.allGamma GammaPeriods.KZ.periods) ∧
              Nonempty
                (Gal(↥(GammaPeriods.Tower.allGamma GammaPeriods.KZ.periods)/↥GammaPeriods.Article.F) ≃ₜ*
                  ↥GammaPeriods.Tower.complexLimit)
```

## Theorem 1.2

[原文](paper/Gamma_Values_AMS.tex#L127-L145) · [原文证明](paper/Gamma_Values_AMS.tex#L675-L720) · [Lean 声明](GammaPeriods/Claims.lean#L33)

```tex
\begin{theorem}\label{main}
Assume \textup{(O)}. Each $w\in D_N$ has a representative $c_w$ of the form
\eqref{profile} with $w_{c_w}=w$. The representatives can be chosen
multiplicatively in $w$. With such a choice,
\begin{align}
 F\cap\acl(K_N)&=k(c_w:w\in D_N),\label{field}\\
 \PP\cap\acl(K_N)&=\bigoplus_{w\in D_N^+} k\,c_w .\label{ring}
\end{align}
The field in \eqref{field} is purely transcendental over $k$ of
transcendence degree $1+\varphi(N)/2$. The ring in \eqref{ring}
is isomorphic to $k[D_N^+]$.
For every expression in \eqref{profile},
\begin{align*}
 A\in F &\ \Longleftrightarrow\ w_A(h)\in\Z\quad(h\in U_N),\\
 A\in\PP &\ \Longleftrightarrow\ w_A(h)\in\Z_{\ge0}\quad(h\in U_N).
\end{align*}
For integral $b,m_a$ the integrality test reduces to
$\sum_a a m_a\equiv0\pmod N$.
\end{theorem}
```

```text
GammaPeriods.Claims.theorem_1_2 {C : GammaPeriods.Article.Catalogue} (R : GammaPeriods.Article.ComparisonFacts C)
  (h : C.O) {N : ℕ} [NeZero N] [Fact (2 < N)] (T : GammaPeriods.Article.CMFacts N) :
  ∃ c,
    (∀ (v : ↥(GammaPeriods.Weights.D N)),
        ∃ b m,
          GammaPeriods.Weights.A N b m = GammaPeriods.Descent.value c v ∧
            ∀ (i : GammaPeriods.Weights.U N), GammaPeriods.Weights.profile b m i = ↑(↑v i)) ∧
      (∀ (v w : ↥(GammaPeriods.Weights.D N)),
          GammaPeriods.Descent.value c (v + w) = GammaPeriods.Descent.value c v * GammaPeriods.Descent.value c w) ∧
        ↑GammaPeriods.Article.F ∩ {x | IsAlgebraic (↥(GammaPeriods.Weights.K N)) x} =
            ↑(IntermediateField.adjoin GammaPeriods.k (Set.range (GammaPeriods.Descent.value c))) ∧
          ↑GammaPeriods.KZ.periods ∩ {x | IsAlgebraic (↥(GammaPeriods.Weights.K N)) x} =
              ↑(GammaPeriods.Descent.coneEval GammaPeriods.k c (GammaPeriods.Weights.positive N)).range ∧
            (∀ (x : ℂ),
                x ∈ GammaPeriods.KZ.periods ∧ IsAlgebraic (↥(GammaPeriods.Weights.K N)) x ↔
                  ∃! a, (a.sum fun v b => (algebraMap GammaPeriods.k ℂ) b * GammaPeriods.Descent.value c ↑v) = x) ∧
              GammaPeriods.Descent.genField GammaPeriods.k c =
                  IntermediateField.adjoin GammaPeriods.k (Set.range (GammaPeriods.Weights.generators c)) ∧
                AlgebraicIndependent GammaPeriods.k (GammaPeriods.Weights.generators c) ∧
                  Algebra.trdeg GammaPeriods.k ↥(GammaPeriods.Descent.genField GammaPeriods.k c) =
                      ↑(1 + N.totient / 2) ∧
                    Function.Injective
                        ⇑(GammaPeriods.Descent.coneEval GammaPeriods.k c (GammaPeriods.Weights.positive N)) ∧
                      Nonempty
                          (AddMonoidAlgebra GammaPeriods.k ↥(GammaPeriods.Weights.Dplus N) ≃ₐ[GammaPeriods.k]
                            ↥(GammaPeriods.Descent.coneEval GammaPeriods.k c (GammaPeriods.Weights.positive N)).range) ∧
                        (∀ (b : ℚ) (m : ℕ → ℚ),
                            GammaPeriods.Weights.A N b m ∈ GammaPeriods.Article.F ↔
                              ∀ (i : GammaPeriods.Weights.U N), ∃ z, GammaPeriods.Weights.profile b m i = ↑z) ∧
                          (∀ (b : ℚ) (m : ℕ → ℚ),
                              GammaPeriods.Weights.A N b m ∈ GammaPeriods.KZ.periods ↔
                                ∀ (i : GammaPeriods.Weights.U N),
                                  ∃ z, 0 ≤ z ∧ GammaPeriods.Weights.profile b m i = ↑z) ∧
                            ∀ (b : ℤ) (m : ℕ → ℤ),
                              (GammaPeriods.Weights.A N ↑b fun a => ↑(m a)) ∈ GammaPeriods.Article.F ↔
                                ↑N ∣ ∑ a ∈ Finset.Ico 1 N, ↑a * m a
```

## Proposition 2.1

[原文](paper/Gamma_Values_AMS.tex#L178-L187) · [原文证明](paper/Gamma_Values_AMS.tex#L188-L203) · [Lean 声明](GammaPeriods/Claims.lean#L60)

```tex
\begin{proposition}\label{fourteen}
For $N=14$ one has \cite{Carlton,Nij}
\[
 \Gamma(1/14)\Gamma(9/14)\Gamma(11/14)=4\pi^{3/2}.
\]
Consequently the field generated by $\pi$ and all Gamma values at
reduced fractions of denominator $14$ in $(0,1)$ has transcendence
degree at most three. The prediction in \cite[Conjecture~3.3]{GMR}
is four.
\end{proposition}
```

```text
GammaPeriods.Claims.proposition_2_1 :
  Real.Gamma (1 / 14) * Real.Gamma (9 / 14) * Real.Gamma (11 / 14) = 4 * Real.pi ^ (3 / 2) ∧
    Algebra.trdeg ℚ ↥(IntermediateField.adjoin ℚ (GammaPeriods.reducedGenerators 14)) ≤ 3 ∧ 1 + Nat.totient 14 / 2 = 4
```

## Proposition 2.2

[原文](paper/Gamma_Values_AMS.tex#L211-L216) · [原文证明](paper/Gamma_Values_AMS.tex#L217-L255) · [Lean 声明](GammaPeriods/Claims.lean#L67)

```tex
\begin{proposition}\label{rank}
For $N\ge3$ one has
$\trdeg_k k(\pi,\gamma_a:a\in U_N)\le r_N$.
Under \textup{(O)} equality holds, and
$\trdeg_k K_N=1+\varphi(N)/2$.
\end{proposition}
```

```text
GammaPeriods.Claims.proposition_2_2 (N : ℕ) (hn : 2 < N) :
  Algebra.trdeg GammaPeriods.k ↥(GammaPeriods.reducedField N) ≤ ↑(GammaPeriods.Weights.r N) ∧
    ∀ {C : GammaPeriods.Article.Catalogue},
      GammaPeriods.Article.ComparisonFacts C →
        C.O →
          Algebra.trdeg GammaPeriods.k ↥(GammaPeriods.reducedField N) = ↑(GammaPeriods.Weights.r N) ∧
            Algebra.trdeg GammaPeriods.k ↥(GammaPeriods.Weights.K N) = ↑(1 + N.totient / 2)
```

## Lemma 3.1

[原文](paper/Gamma_Values_AMS.tex#L309-L314) · [原文证明](paper/Gamma_Values_AMS.tex#L315-L372) · [Lean 声明](GammaPeriods/Claims.lean#L76)

```tex
\begin{lemma}\label{snc}
Assume \textup{(O)}. Then \eqref{O} holds for a finite direct sum of
the above relative groups and cohomology groups of smooth
quasi-projective varieties, with the connected $2$-adic monodromy
group of that direct sum.
\end{lemma}
```

```text
GammaPeriods.Claims.lemma_3_1 {Γ J K : Type} [Group Γ] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  (π : Γ →* Matrix J J GammaPeriods.Transport.Two.Q) (M : Matrix J J ℂ) (D : GammaPeriods.SNC.ComparisonDiagram K π M) :
  GammaPeriods.Monodromy.O D.π D.P → GammaPeriods.Monodromy.O π M
```

## Lemma 3.2

[原文](paper/Gamma_Values_AMS.tex#L392-L399) · [原文证明](paper/Gamma_Values_AMS.tex#L400-L438) · [Lean 声明](GammaPeriods/Claims.lean#L81)

```tex
\begin{lemma}\label{ht}
Assume \textup{(O)}. For each $h\in U_N$ there is a cocharacter,
that is, a homomorphism of algebraic groups
$\lambda_h:\Gm\to G_{\C}$, with the following properties.
On all untwisted relative and absolute cohomology its matrix is
polynomial in $t$. On $\Q(-1)$ it acts by $t$. On the identity
eigenline of every indicated $M$ it acts by $t^{p_M(h)}$.
\end{lemma}
```

```text
GammaPeriods.Claims.lemma_3_2 {J I : Type} [Fintype J] [DecidableEq J] {L : IntermediateField ℚ GammaPeriods.k}
  [FiniteDimensional ℚ ↥L] {ρ : ↥L.fixingSubgroup →* Matrix J J GammaPeriods.Transport.Two.Q} {N : ℕ} [NeZero N]
  {ζ : GammaPeriods.k} (p : GammaPeriods.Weights.U N → I → ℤ) (V : GammaPeriods.Transport.Two.CMFamily J I ζ)
  (B :
    ∀ (j : GammaPeriods.k →+* GammaPeriods.Transport.Two.C),
      ∃ D, Nonempty (GammaPeriods.Transport.Two.DeRhamActions D V p))
  (s : GammaPeriods.Transport.Two.TateSen) (hz : IsPrimitiveRoot ζ N) (τ : I)
  (ht : ∀ (h : GammaPeriods.Weights.U N), p h τ = 1) (h : GammaPeriods.Weights.U N) :
  ∃ f,
    (∀ (t : ℂˣ),
        f t ∈ GammaPeriods.Monodromy.Zariski.matrices (GammaPeriods.Monodromy.scalar GammaPeriods.Monodromy.bridge ρ)) ∧
      (∀ (i j : J), ∃ q, ∀ (t : ℂˣ), Polynomial.eval (↑t) q = f t i j) ∧
        (∀ (t : ℂˣ),
            ((f t).mulVec fun i => (algebraMap GammaPeriods.k ℂ) (V.v τ i)) =
              ↑t • fun i => (algebraMap GammaPeriods.k ℂ) (V.v τ i)) ∧
          ∀ (a : I) (t : ℂˣ),
            ((f t).mulVec fun i => (algebraMap GammaPeriods.k ℂ) (V.v a i)) =
              ↑t ^ p h a • fun i => (algebraMap GammaPeriods.k ℂ) (V.v a i)
```

## Lemma 4.1

[原文](paper/Gamma_Values_AMS.tex#L489-L492) · [原文证明](paper/Gamma_Values_AMS.tex#L493-L508) · [Lean 声明](GammaPeriods/Claims.lean#L104)

```tex
\begin{lemma}\label{same}
Two such lines with the same weight function have periods whose
ratio belongs to $k^\times$.
\end{lemma}
```

```text
GammaPeriods.Claims.lemma_4_1 {N : ℕ} [NeZero N] {T : GammaPeriods.Cyclotomic.Tensors N}
  {S : Set GammaPeriods.Cyclotomic.Ambient} (realize : (u : T.Obj) → GammaPeriods.Cyclotomic.EigenTensor T S u)
  (deligne : GammaPeriods.Cyclotomic.Deligne S) (u v : T.Obj) (e : T.p u = T.p v) :
  ∃ a, a ≠ 0 ∧ T.P u / T.P v = (algebraMap GammaPeriods.k ℂ) a
```

## Lemma 4.2

[原文](paper/Gamma_Values_AMS.tex#L576-L582) · [原文证明](paper/Gamma_Values_AMS.tex#L583-L603) · [Lean 声明](GammaPeriods/Claims.lean#L110)

```tex
\begin{lemma}\label{compare}
If $w_A=0$ then $A\in k^\times$. For each $w\in D_N$ there is a
product $P_w$ of CM periods and their inverses with function $w$.
It belongs to $F$ and can be taken in $\PP$ when $w\in D_N^+$.
Every expression in \eqref{profile} of weight $w$ is an algebraic
multiple of $P_w$.
\end{lemma}
```

```text
GammaPeriods.Claims.lemma_4_2 {N : ℕ} [NeZero N] [Fact (2 < N)] (T : GammaPeriods.Article.CMFacts N) :
  (∀ (b : ℚ) (m : ℕ → ℚ),
      GammaPeriods.Weights.profile b m = 0 →
        ∃ a, a ≠ 0 ∧ GammaPeriods.Weights.A N b m = (algebraMap GammaPeriods.k ℂ) a) ∧
    ∀ (v : ↥(GammaPeriods.Weights.D N)),
      ∃ z,
        z ≠ 0 ∧
          z ∈ GammaPeriods.Article.F ∧
            T.motives.data.comparison.QuotientProduct v z ∧
              (↑v ∈ GammaPeriods.Weights.positive N →
                  z ∈ GammaPeriods.KZ.periods ∧ T.motives.data.comparison.Product v z) ∧
                ∀ (b : ℚ) (m : ℕ → ℚ),
                  GammaPeriods.Weights.profile b m = (GammaPeriods.Weights.embed N) v →
                    ∃ a, a ≠ 0 ∧ GammaPeriods.Weights.A N b m = (algebraMap GammaPeriods.k ℂ) a * z
```

## Lemma 5.1

[原文](paper/Gamma_Values_AMS.tex#L619-L623) · [原文证明](paper/Gamma_Values_AMS.tex#L624-L636) · [Lean 声明](GammaPeriods/Claims.lean#L117)

```tex
\begin{lemma}\label{indep}
Assume \textup{(O)}. Expressions of the form \eqref{profile}
with linearly independent weight functions over $\Q$ are algebraically
independent over $k$.
\end{lemma}
```

```text
GammaPeriods.Claims.lemma_5_1 {N : ℕ} [NeZero N] [Fact (2 < N)] {C : GammaPeriods.Article.Catalogue}
  (R : GammaPeriods.Article.ComparisonFacts C) (h : C.O) {ι : Type} (p : ι → GammaPeriods.Weights.Exps)
  (e : LinearIndependent ℚ fun i => GammaPeriods.Weights.profile (p i).1 (p i).2) :
  AlgebraicIndependent GammaPeriods.k fun i => GammaPeriods.Weights.A N (p i).1 (p i).2
```

## Lemma 5.2

[原文](paper/Gamma_Values_AMS.tex#L641-L649) · [原文证明](paper/Gamma_Values_AMS.tex#L650-L673) · [Lean 声明](GammaPeriods/Claims.lean#L125)

```tex
\begin{lemma}\label{pull}
Let $v_1,\ldots,v_d$ be a basis of a saturated sublattice $D$,
and let $c_1,\ldots,c_d\in\C^\times$ be algebraically independent
over $k$. Set $K=k(c_1t^{v_1},\ldots,c_dt^{v_d})$.
If $X\in\C(t_1,\ldots,t_s)$ is algebraic over $K$, then $X\in K$.
If, in addition, $X$ is polynomial in $t$, it is a finite $k$-linear
combination of $c_w t^w$ with
$w\in D\cap\Z_{\ge0}^s$, where $c_{\sum a_iv_i}=\prod c_i^{a_i}$.
\end{lemma}
```

```text
GammaPeriods.Claims.lemma_5_2 {I J : Type} [Fintype I] [Fintype J] {D : AddSubgroup (I → ℤ)} (B : Module.Basis J ℤ ↥D)
  (sat : GammaPeriods.Descent.Pullback.Saturated D) (u : J → ℂˣ) (X : GammaPeriods.Descent.Pullback.L I) :
  let A :=
    IntermediateField.adjoin GammaPeriods.k
      (Set.range fun i => GammaPeriods.Descent.Pullback.j (AddMonoidAlgebra.single ↑(B i) ↑(u i)));
  IsAlgebraic (↥A) X →
    X ∈ A ∧
      ((∃ a ∈ GammaPeriods.Descent.poly I, GammaPeriods.Descent.Pullback.j a = X) →
        X ∈
          (GammaPeriods.Descent.coneEval GammaPeriods.k
              (GammaPeriods.Descent.Pullback.mon (GammaPeriods.Descent.Pullback.extend B u))
              (AddSubmonoid.nonneg (I → ℤ))).range)
```

## Corollary 6.1

[原文](paper/Gamma_Values_AMS.tex#L765-L771) · [原文证明](paper/Gamma_Values_AMS.tex#L772-L780) · [Lean 声明](GammaPeriods/Claims.lean#L134)

```tex
\begin{corollary}
Assume \textup{(O)}. For a finite list $x_i\in\Q\cap(0,1)$ and
integers $n_i$, the degree over $F$ of $\prod_i\Gamma(x_i)^{n_i}$
is the denominator of
$\sum_i n_ix_i$ in lowest terms. Values of such products with
distinct sums in $\Q/\Z$ are linearly independent over $F$.
\end{corollary}
```

```text
GammaPeriods.Claims.corollary_6_1 {C : GammaPeriods.Article.Catalogue} (R : GammaPeriods.Article.ComparisonFacts C)
  (h : C.O) {ι κ : Type} (s : Finset ι) (q : ι → ℚ) (hq : ∀ i ∈ s, 0 < q i ∧ q i < 1) :
  (∀ (m : ι → ℤ),
      Module.finrank ↥GammaPeriods.Article.F ↥(↥GammaPeriods.Article.F)⟮∏ i ∈ s, GammaPeriods.G (q i) ^ m i⟯ =
        (∑ i ∈ s, ↑(m i) * q i).den) ∧
    ∀ (m : κ → ι → ℤ),
      (Function.Injective fun a => Int.fract (∑ i ∈ s, ↑(m a i) * q i)) →
        LinearIndependent ↥GammaPeriods.Article.F fun a => ∏ i ∈ s, GammaPeriods.G (q i) ^ m a i
```

## Proposition 7.1

[原文](paper/Gamma_Values_AMS.tex#L793-L795) · [原文证明](paper/Gamma_Values_AMS.tex#L796-L873) · [Lean 声明](GammaPeriods/Claims.lean#L143)

```tex
\begin{proposition}
Assuming \textup{(O)} and \textup{(U)}, $\PP^\times=k^\times$.
\end{proposition}
```

```text
GammaPeriods.Claims.proposition_7_1 {C : GammaPeriods.Article.Catalogue} (R : GammaPeriods.Article.EffectiveFacts C)
  (h : C.O) (T : GammaPeriods.Article.ArithmeticFacts C) (u : C.U) :
  (∀ (x : ↥GammaPeriods.KZ.periods),
      IsUnit x ↔ ∃ a, a ≠ 0 ∧ (algebraMap GammaPeriods.k ↥GammaPeriods.KZ.periods) a = x) ∧
    Nonempty (GammaPeriods.kˣ ≃* (↥GammaPeriods.KZ.periods)ˣ)
```
