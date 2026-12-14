import Mathlib

noncomputable section
open Real
namespace GammaPeriods

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

section
variable {B L : Type} [Field B] [Field L] [Algebra B L]

theorem trdeg_generated_le (B : Type) [Field B] [Algebra B L] {ι : Type} (x : ι → L) :
    Algebra.trdeg B (adjoin B (Set.range x)) ≤ Cardinal.mk ι := by
  rw [← trdeg_add_eq B (Algebra.adjoin B (Set.range x)),
    trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic (Algebra.adjoin B (Set.range x)) (adjoin B (Set.range x))), add_zero, Algebra.adjoin_range_eq_range_aeval]
  exact (trdeg_le_of_surjective (MvPolynomial.aeval (R := B) x).rangeRestrict
    (AlgHom.rangeRestrict_surjective _)).trans (by simp)

theorem trdeg_acl (B : Type) [Field B] {E : Type} [Field E] [Algebra B E]
    [Algebra B L] [Algebra E L] [IsScalarTower B E L] :
    Algebra.trdeg B (algebraicClosure E L) = Algebra.trdeg B E := by
  rw [← trdeg_add_eq B E, trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic E L), add_zero]

theorem trdeg_subclosure_le {ι : Type} (x : ι → L) (K : IntermediateField B L)
    (h : K ≤ (algebraicClosure (adjoin B (Set.range x)) L).restrictScalars B) :
    Algebra.trdeg B K ≤ Cardinal.mk ι := by
  apply (trdeg_le_of_injective (inclusion h) (inclusion h).injective).trans
  change Algebra.trdeg B (algebraicClosure (adjoin B (Set.range x)) L) ≤ _
  rw [trdeg_acl]
  exact trdeg_generated_le B x

end

theorem algebraic_of_mem {B L : Type} [Field B] [Field L] [Algebra B L] {K : IntermediateField B L} {x : L} (h : x ∈ K) :
    IsAlgebraic K x := isAlgebraic_algebraMap (⟨x, h⟩ : K) (A := L)

end GammaPeriods
