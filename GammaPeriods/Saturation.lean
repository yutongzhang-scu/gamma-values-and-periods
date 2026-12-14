import GammaPeriods.Pullback

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable (N : ℕ)

/-- The defining equations of the weight lattice, without any choices of
representatives of pairs of embeddings. -/
def defects : (U N → ℤ) →ₗ[ℤ] (U N → ℤ) where
  toFun w h := (w h + w (-h)) - (w 1 + w (-1))
  map_add' := by intros; funext h; simp; abel
  map_smul' := by intros; funext h; simp; ring

theorem lattice_kernel : (D N).toIntSubmodule = LinearMap.ker (defects N) := by
  ext w
  change (∀ h, w h + w (-h) = w 1 + w (-1)) ↔ defects N w = 0
  simp only [funext_iff,defects,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,sub_eq_zero]

theorem saturated : Pullback.Saturated (D N) := by
  unfold Pullback.Saturated
  rw [lattice_kernel]
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro r v hv
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero,
    LinearMap.mem_ker,map_smul] at hv
  rw [Submodule.Quotient.mk_eq_zero,LinearMap.mem_ker]
  exact smul_eq_zero.mp hv

end GammaPeriods.Weights
