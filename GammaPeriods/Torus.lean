import GammaPeriods.Chart
import GammaPeriods.Relations
import GammaPeriods.Basic

noncomputable section
namespace GammaPeriods.Descent
open AddMonoidAlgebra Multiplicative
variable {I : Type} [Fintype I]
abbrev Torus (I : Type) := I → ℂˣ

def monomial (w : I → ℤ) : Torus I →* ℂ where
  toFun t := ∏ i, (t i : ℂ) ^ w i
  map_one' := by simp
  map_mul' t u := by simp [mul_zpow,Finset.prod_mul_distrib]

theorem monomial_inj : Function.Injective (monomial (I := I)) := by
  classical
  intro w v e
  funext i
  let t : Torus I := fun j ↦ if i = j then Units.mk0 2 (by norm_num) else 1
  have ev (z : I → ℤ) : monomial z t = (2:ℂ)^z i := by
    change ∏ j, (t j : ℂ)^z j = _
    rw [Finset.prod_eq_single i]
    · simp [t]
    · intro j _ h
      simp [t,Ne.symm h]
    · simp
  have h := DFunLike.congr_fun e t
  rw [ev,ev] at h
  apply zpow_right_injective₀ (a := (2:ℝ)) (by norm_num) (by norm_num)
  apply Complex.ofReal_injective
  simpa using h

def torusPoint (t : Torus I) : Multiplicative (I → ℤ) →* ℂ where
  toFun x := monomial x.toAdd t
  map_one' := by simp [monomial]
  map_mul' x y := by
    simp only [monomial,MonoidHom.coe_mk,OneHom.coe_mk,toAdd_mul,Pi.add_apply,
      zpow_add₀ (Units.ne_zero _),Finset.prod_mul_distrib]

def evalT (t : Torus I) : Laurent ℂ (I → ℤ) →ₐ[k] ℂ :=
  (lift ℂ ℂ _ (torusPoint t)).restrictScalars k

@[simp] theorem evalT_single (t : Torus I) (w : I → ℤ) (x : ℂ) :
    evalT t (single w x) = x * monomial w t := by
  change lift ℂ ℂ _ (torusPoint t) _ = _
  rw [lift_single]; rfl

/-- Density of the complex torus for Laurent polynomials, via Dedekind independence. -/
theorem torus_zero {p : Laurent ℂ (I → ℤ)} (h : ∀ t, evalT t p = 0) : p = 0 := by
  have li := (linearIndependent_monoidHom (Torus I) ℂ).comp _ monomial_inj
  apply AddMonoidAlgebra.ext
  apply (linearIndependent_iff.mp li) p.coeff
  funext t
  specialize h t
  change lift ℂ ℂ _ (torusPoint t) p = 0 at h
  rw [lift_apply,Finsupp.sum] at h
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
  exact h

end GammaPeriods.Descent

noncomputable section
namespace GammaPeriods
open MvPolynomial GammaPeriods.Specialization
variable {ι : Type} {B L : Type} [Field B] [Field L] [Algebra B L]
  {A : Subalgebra B L} {f : A →ₐ[B] L}

theorem Specialization.At.preserves {a b : ι → L} (h : ∀ i, At f (a i) (b i)) :
    Preserves B a b := by
  intro p hp
  have H : At f (aeval a p) (aeval b p) := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C r => simpa using At.of_mem f (algebraMap B A r)
    | add p q i j => rw [map_add,map_add]; exact i.add j
    | mul_X p i ih => rw [map_mul,map_mul,aeval_X,aeval_X]; exact ih.mul (h i)
  obtain ⟨u,v,hv,hu,e⟩ := H
  have hu' : u = 0 := Subtype.ext (by simpa [hp] using hu.symm)
  rw [hu',map_zero] at e
  exact (mul_eq_zero.mp e).resolve_right hv

theorem Preserves.specialize {a b : ι → L} (h : Preserves B a b) :
    ∃ f : (aeval (R := B) a).range →ₐ[B] L, ∀ p : MvPolynomial ι B,
      At f (aeval a p) (aeval b p) := by
  obtain ⟨f,hf⟩ := h.exists_map
  refine ⟨f,fun p ↦ ?_⟩
  rw [← hf]
  exact At.of_mem f ((aeval a).rangeRestrict p)

namespace Descent
open AddMonoidAlgebra Multiplicative
variable {I : Type} [Fintype I]

theorem torus_relation {a : ι → ℂ} {b : ι → Laurent ℂ (I → ℤ)}
    (h : ∀ t, Preserves k a (fun i ↦ evalT t (b i))) :
    Preserves k a b := by
  intro p hp
  apply torus_zero
  intro t
  rw [← AlgHom.comp_apply,comp_aeval]
  exact h t p hp

theorem torus_chart {a : ι → ℂ} {b : ι → Laurent ℂ (I → ℤ)}
    {D : AddSubgroup (I → ℤ)} {c : Multiplicative D →* ℂ}
    (ft : Algebra.FiniteType k (aeval (R := k) a).range)
    (h : ∀ t, Preserves k a (fun i ↦ evalT t (b i)))
    (one : ∀ i, atOne k (b i) = a i)
    (gen : ∀ v : D, ∃ i, b i = AddMonoidAlgebra.single (v : I → ℤ) (value c v)) :
    ∃ T : Chart k c, ∀ i, ∃ u : T.A, (u : ℂ) = a i ∧ T.move u = b i := by
  obtain ⟨f,hf⟩ := (torus_relation h).exists_map
  have e : ∀ x, atOne k (f x) = (x : ℂ) := by
    intro x
    obtain ⟨p,rfl⟩ := AlgHom.rangeRestrict_surjective _ x
    rw [hf,← AlgHom.comp_apply,comp_aeval]
    simp only [one]; rfl
  have m (i : ι) : f ((aeval a).rangeRestrict (X i)) = b i := by rw [hf,aeval_X]
  have g : ∀ v : D, ∃ u, f u = AddMonoidAlgebra.single (v : I → ℤ) (value c v) := by
    intro v
    obtain ⟨i,hi⟩ := gen v
    exact ⟨_,(m i).trans hi⟩
  exact ⟨⟨_,ft,f,e,g⟩,fun i ↦ ⟨_,aeval_X _ i,m i⟩⟩

end Descent
end GammaPeriods

noncomputable section
namespace GammaPeriods.Descent
open AddMonoidAlgebra Multiplicative
variable {I J : Type} [Fintype I] [Finite J] {D : AddSubgroup (I → ℤ)}
    {c : Multiplicative D →* ℂ}

omit [Fintype I] in
theorem tuple_ft (a : J → ℂ) (c : Multiplicative D →* ℂ) (fg : AddMonoid.FG D) :
    Algebra.FiniteType k (MvPolynomial.aeval (R := k) (Sum.elim a (value c))).range := by
  obtain ⟨s,hs,hf⟩ := AddMonoid.fg_iff.mp fg
  let t := Set.range a ∪ (value c '' s)
  rw [← Algebra.adjoin_range_eq_range_aeval]
  have eq : Algebra.adjoin k (Set.range (Sum.elim a (value c))) = Algebra.adjoin k t := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      cases i with
      | inl j => exact Algebra.subset_adjoin (Or.inl ⟨j,rfl⟩)
      | inr v =>
        have hv : v ∈ AddSubmonoid.closure s := by rw [hs]; trivial
        change value c v ∈ Algebra.adjoin k t
        induction hv using AddSubmonoid.closure_induction with
        | mem v hv => exact Algebra.subset_adjoin (Or.inr ⟨v,hv,rfl⟩)
        | zero => simp [value]
        | add v w _ _ h g =>
          rw [show value c (v+w) = value c v * value c w from map_mul c _ _]
          exact (Algebra.adjoin k t).mul_mem h g
    · apply Algebra.adjoin_le
      rintro _ (⟨j,rfl⟩|⟨v,_,rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inl j,rfl⟩
      · exact Algebra.subset_adjoin ⟨Sum.inr v,rfl⟩
  rw [eq]
  exact Algebra.FiniteType.adjoin_of_finite ((Set.finite_range a).union (hf.image _))

theorem tuple_chart (a : J → ℂ) (b : J → Laurent ℂ (I → ℤ))
    (fg : AddMonoid.FG D) (one : ∀ i, atOne k (b i) = a i)
    (h : ∀ t, Preserves k (Sum.elim a (value c))
      (Sum.elim (fun i ↦ evalT t (b i)) (fun v ↦ value c v * monomial v.val t))) :
    ∃ T : Chart k c, ∀ i, ∃ u : T.A, (u : ℂ) = a i ∧ T.move u = b i := by
  let z := Sum.elim b (fun v : D ↦ single v.val (value c v))
  have hp (t) : Preserves k (Sum.elim a (value c)) (fun i ↦ evalT t (z i)) := by
    convert h t using 1
    funext i
    cases i <;> simp [z]
  have ho : ∀ i, atOne k (z i) = Sum.elim a (value c) i := by
    intro i
    cases i <;> simp [z,one]
  obtain ⟨T,H⟩ := torus_chart (c := c) (tuple_ft a c fg) hp ho (fun v ↦ ⟨Sum.inr v,rfl⟩)
  exact ⟨T,fun i ↦ H (Sum.inl i)⟩

end GammaPeriods.Descent
