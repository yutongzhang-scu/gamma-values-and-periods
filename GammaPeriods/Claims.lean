import GammaPeriods.Results
import GammaPeriods.GradedBase
import GammaPeriods.UnitInputs
import GammaPeriods.Simultaneous

noncomputable section
namespace GammaPeriods.Claims
open Article KZ Weights Descent IntermediateField Tower Multiplicative

/- Direct checks against the mathematical statements. These statements are
written separately from the proof modules, including the two intersections,
the two membership tests, and the transition-compatible Galois action. -/

section
variable {C : Catalogue} (R : ComparisonFacts C) (h : C.O)
include R h

theorem theorem_1_1 :
    (↑periods : Set ℂ) ∩ {x | IsAlgebraic k⟮(↑Real.pi : ℂ)⟯ x} =
      ↑(Algebra.adjoin k {(↑Real.pi : ℂ)}) ∧
    (↑F : Set ℂ) ∩ {x | IsAlgebraic k⟮(↑Real.pi : ℂ)⟯ x} = ↑k⟮(↑Real.pi : ℂ)⟯ ∧
    (↑Real.pi : ℂ)⁻¹ ∉ periods ∧ (↑(Real.sqrt Real.pi) : ℂ) ∉ F ∧
    (∀ a N : ℕ, 0 < a → a < N → a.Coprime N →
      Module.finrank F F⟮G (a / (N : ℚ))⟯ = N) ∧
    IsGalois F (allGamma periods) ∧
    Nonempty (Gal(allGamma periods / F) ≃ₜ* complexLimit) := by
  have t := R.first h
  exact ⟨Set.ext t.ring_eq, Set.ext t.field_eq, t.inv, t.sqrt,
    fun _ _ ↦ t.degree, t.galois, ⟨R.galois h⟩⟩

variable {N : ℕ} [NeZero N] [Fact (2 < N)]

theorem theorem_1_2 (T : CMFacts N) :
    ∃ c : Weights.Char N,
      (∀ v : D N, ∃ b m, A N b m = value c v ∧ ∀ i, profile b m i = (v.val i : ℚ)) ∧
      (∀ v w : D N, value c (v+w) = value c v * value c w) ∧
      (↑F : Set ℂ) ∩ {x | IsAlgebraic (K N) x} = ↑(adjoin k (Set.range (value c))) ∧
      (↑periods : Set ℂ) ∩ {x | IsAlgebraic (K N) x} = ↑(coneEval k c (positive N)).range ∧
      (∀ x : ℂ, x ∈ periods ∧ IsAlgebraic (K N) x ↔
        ∃! a : Dplus N →₀ k, a.sum (fun v b ↦ algebraMap k ℂ b * value c v.val) = x) ∧
      genField k c = adjoin k (Set.range (generators c)) ∧
      AlgebraicIndependent k (generators c) ∧
      Algebra.trdeg k (genField k c) = ↑(1 + N.totient / 2 : ℕ) ∧
      Function.Injective (coneEval k c (positive N)) ∧
      Nonempty (AddMonoidAlgebra k (Dplus N) ≃ₐ[k] (coneEval k c (positive N)).range) ∧
      (∀ b m, A N b m ∈ F ↔ ∀ i : U N, ∃ z : ℤ, profile b m i = z) ∧
      (∀ b m, A N b m ∈ periods ↔ ∀ i : U N, ∃ z : ℤ, 0 ≤ z ∧ profile b m i = z) ∧
      (∀ (b : ℤ) (m : ℕ → ℤ), A N b (fun a ↦ m a) ∈ F ↔
        (N : ℤ) ∣ ∑ a ∈ Finset.Ico 1 N, (a : ℤ) * m a) := by
  obtain ⟨c,t⟩ := R.second h T
  refine ⟨c,?_,value_add c,Set.ext t.field_eq,Set.ext t.ring_eq,
    t.unique_expansion,t.pure,t.indep,t.degree,
    t.direct,t.equiv,t.field_iff,t.ring_iff,t.congr⟩
  intro v
  obtain ⟨⟨b,m⟩,he,hv⟩ := t.reps v
  exact ⟨b,m,he,hv⟩

end

theorem proposition_2_1 :
    Real.Gamma (1/14) * Real.Gamma (9/14) * Real.Gamma (11/14) =
      4 * Real.pi ^ (3/2 : ℝ) ∧
    Algebra.trdeg ℚ (adjoin ℚ (reducedGenerators 14)) ≤ 3 ∧
    (1 + Nat.totient 14 / 2 : ℕ) = 4 :=
  ⟨Article.proposition_2_1.1,Article.proposition_2_1.2.1,by decide⟩

theorem proposition_2_2 (N : ℕ) (hn : 2 < N) :
    Algebra.trdeg k (reducedField N) ≤ ↑(r N) ∧
    ∀ {C : Catalogue}, ComparisonFacts C → C.O → Algebra.trdeg k (reducedField N) = ↑(r N) ∧
      Algebra.trdeg k (K N) = ↑(1 + N.totient / 2 : ℕ) := by
  let : NeZero N := ⟨by omega⟩
  exact ⟨Article.upper N hn,fun {_} R h ↦ R.ranks h N hn⟩

open Transport

theorem lemma_3_1 {Γ J K : Type} [Group Γ] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (π : Γ →* Matrix J J Two.Q)
    (M : Matrix J J ℂ) (D : SNC.ComparisonDiagram K π M) :
    Monodromy.O D.π D.P → Monodromy.O π M := Monodromy.relative π D

theorem lemma_3_2 {J I : Type} [Fintype J] [DecidableEq J]
    {L : IntermediateField ℚ k} [FiniteDimensional ℚ L]
    {ρ : L.fixingSubgroup →* Matrix J J Two.Q}
    {N : ℕ} [NeZero N] {ζ : k} (p : U N → I → ℤ)
    (V : Two.CMFamily J I ζ)
    (B : ∀ j : k →+* Two.C, ∃ D : Two.Filtered ρ j, Nonempty (Two.DeRhamActions D V p))
    (s : Two.TateSen) (hz : IsPrimitiveRoot ζ N) (τ : I) (ht : ∀ h, p h τ = 1)
    (h : U N) :
    ∃ f : ℂˣ →* Matrix J J ℂ,
      (∀ t, f t ∈ Monodromy.Zariski.matrices (Monodromy.scalar Monodromy.bridge ρ)) ∧
      (∀ i j, ∃ q : Polynomial ℂ, ∀ t : ℂˣ, q.eval (t : ℂ) = f t i j) ∧
      (∀ t, Matrix.mulVec (f t) (fun i ↦ algebraMap k ℂ (V.v τ i)) =
        (t : ℂ) • (fun i ↦ algebraMap k ℂ (V.v τ i))) ∧
      ∀ a t, Matrix.mulVec (f t) (fun i ↦ algebraMap k ℂ (V.v a i)) =
        (t : ℂ) ^ p h a • (fun i ↦ algebraMap k ℂ (V.v a i)) :=
  V.mixed (ρ := ρ) (fun j ↦ by
    obtain ⟨D,⟨W⟩⟩ := B j
    exact ⟨D,⟨W.graded⟩⟩) s hz τ ht h

section
variable {N : ℕ} [NeZero N] [Fact (2 < N)]

omit [Fact (2 < N)] in
theorem lemma_4_1 {T : Cyclotomic.Tensors N} {S : Set Cyclotomic.Ambient}
    (realize : ∀ u, Cyclotomic.EigenTensor T S u) (deligne : Cyclotomic.Deligne S)
    (u v : T.Obj) (e : T.p u = T.p v) :
    ∃ a : k, a ≠ 0 ∧ T.P u / T.P v = algebraMap k ℂ a :=
  Cyclotomic.lemma_4_1 (T := T) (fun x ↦ ⟨(realize x).inclusion⟩) deligne e

theorem lemma_4_2 (T : CMFacts N) :
    (∀ b m, profile (N := N) b m = 0 → ∃ a : k, a ≠ 0 ∧ A N b m = algebraMap k ℂ a) ∧
    (∀ v : D N, ∃ z : ℂ, z ≠ 0 ∧ z ∈ F ∧ T.motives.data.comparison.QuotientProduct v z ∧
      (v.val ∈ positive N → z ∈ periods ∧ T.motives.data.comparison.Product v z) ∧
      ∀ b m, profile b m = embed N v → ∃ a : k, a ≠ 0 ∧ A N b m = algebraMap k ℂ a * z) :=
  Cyclotomic.lemma_4_2 T.motives.data

theorem lemma_5_1 {C : Catalogue} (R : ComparisonFacts C) (h : C.O) {ι : Type} (p : ι → Exps)
    (e : LinearIndependent ℚ (fun i ↦ profile (N := N) (p i).1 (p i).2)) :
    AlgebraicIndependent k (fun i ↦ A N (p i).1 (p i).2) :=
  R.independent h (N := N) p e

end

open Pullback AddMonoidAlgebra in
theorem lemma_5_2 {I J : Type} [Fintype I] [Fintype J] {D : AddSubgroup (I → ℤ)}
    (B : Module.Basis J ℤ D) (sat : Saturated D) (u : J → ℂˣ) (X : L I) :
    let A := IntermediateField.adjoin k (Set.range fun i ↦
      j (single ((B i : D) : I → ℤ) (u i : ℂ)))
    IsAlgebraic A X → X ∈ A ∧
      ((∃ a ∈ poly I, j a = X) →
        X ∈ (coneEval k (mon (extend B u)) (AddSubmonoid.nonneg (I → ℤ))).range) :=
  Pullback.lemma_5_2 B sat u X

theorem corollary_6_1 {C : Catalogue} (R : ComparisonFacts C) (h : C.O) {ι κ : Type}
    (s : Finset ι) (q : ι → ℚ) (hq : ∀ i ∈ s, 0 < q i ∧ q i < 1) :
    (∀ m : ι → ℤ, Module.finrank F F⟮∏ i ∈ s, G (q i) ^ m i⟯ =
      (∑ i ∈ s, (m i : ℚ) * q i).den) ∧
    ∀ m : κ → ι → ℤ, Function.Injective (fun a ↦ Int.fract (∑ i ∈ s, (m a i : ℚ) * q i)) →
      LinearIndependent F (fun a ↦ ∏ i ∈ s, G (q i) ^ m a i) :=
  ⟨Article.corollary_6_1_degree R.refs.library (R.refs.orbit_iff.mp h) s q hq,
   Article.corollary_6_1_independence R.refs.library (R.refs.orbit_iff.mp h) s q hq⟩

theorem proposition_7_1 {C : Catalogue} (R : EffectiveFacts C) (h : C.O) (T : ArithmeticFacts C) (u : C.U) :
    (∀ x : periods, IsUnit x ↔ ∃ a : k, a ≠ 0 ∧ algebraMap k periods a = x) ∧
    Nonempty (kˣ ≃* periodsˣ) :=
  R.units h T u

end GammaPeriods.Claims
