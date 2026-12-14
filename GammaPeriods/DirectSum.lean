import GammaPeriods.Main

noncomputable section
namespace GammaPeriods.Weights.Main
open Descent AddMonoidAlgebra
variable {N : ℕ} [Fact (2 < N)] {P : Subalgebra k ℂ} {c : Weights.Char N} (H : Main P c)

abbrev algebraicPart (P : Subalgebra k ℂ) (N : ℕ) :=
  P ⊓ ((algebraicClosure (K N) ℂ).restrictScalars k).toSubalgebra

include H in
theorem range_eq : (coneEval k c (positive N)).range = algebraicPart P N := by
  ext x
  exact (H.ring_eq x).symm.trans (and_congr_right fun _ ↦
    mem_algebraicClosure_iff.symm)

def semigroupEquiv : AddMonoidAlgebra k (Dplus N) ≃ₐ[k] algebraicPart P N :=
  (AlgEquiv.ofInjective _ H.direct).trans (Subalgebra.equivOfEq _ _ H.range_eq)

def basis : Module.Basis (Dplus N) k (algebraicPart P N) :=
  (AddMonoidAlgebra.basis (Dplus N) k).map H.semigroupEquiv.toLinearEquiv

theorem basis_value (v : Dplus N) : (H.basis v : ℂ) = value c v.val := by
  rw [basis,Module.Basis.map_apply]
  change coneEval k c (positive N) (AddMonoidAlgebra.basis (Dplus N) k v) = _
  rw [AddMonoidAlgebra.basis_apply,coneEval_single,map_one,one_mul]

/- Each element has a unique finitely supported family of coefficients. -/
include H in
theorem unique_expansion (x : ℂ) :
    x ∈ P ∧ IsAlgebraic (K N) x ↔
    ∃! a : Dplus N →₀ k, a.sum (fun v b ↦ algebraMap k ℂ b * value c v.val) = x := by
  let E := H.basis.repr.symm
  have eval (a : Dplus N →₀ k) :
      a.sum (fun v b ↦ algebraMap k ℂ b * value c v.val) = (E a : ℂ) := by
    rw [show E = H.basis.repr.symm from rfl,Module.Basis.repr_symm_apply]
    rw [Finsupp.linearCombination_apply]
    change _ = (algebraicPart P N).val _
    simp only [Finsupp.sum,map_sum,Subalgebra.val_apply,Subalgebra.coe_smul,H.basis_value]
    simp only [Algebra.smul_def]
  simp_rw [eval]
  constructor
  · intro hx
    have h : x ∈ algebraicPart P N := H.range_eq ▸ (H.ring_eq x).mp hx
    obtain ⟨a,ha⟩ := E.surjective ⟨x,h⟩
    exact ⟨a,congrArg Subtype.val ha,fun b hb ↦ E.injective (Subtype.ext
      (hb.trans (congrArg Subtype.val ha).symm))⟩
  · rintro ⟨a,rfl,_⟩
    rw [H.ring_eq,H.range_eq]
    exact (E a).property

end GammaPeriods.Weights.Main
