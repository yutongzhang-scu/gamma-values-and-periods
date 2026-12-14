import GammaPeriods.Paper

noncomputable section
namespace GammaPeriods.Tower
open IntermediateField Descent
variable {P : Subalgebra k ℂ} (H : GammaTowerInput P)

theorem continuous_res (n : Level) : Continuous (res H n) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro s hs
  rw [map_one,krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨B,hB,h⟩ := hs
  apply (krullTopology_mem_nhds_one_iff _ _ _).mpr
  refine ⟨B.map (inc P n),Module.Finite.equiv (B.equivMap (inc P n)).toLinearEquiv,?_⟩
  intro σ hσ
  apply h
  apply (mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  apply (inc P n).injective
  refine (res_eq H n σ x).trans ?_
  exact (mem_fixingSubgroup_iff _ _).mp hσ _ ((mem_map _).mpr ⟨x,hx,rfl⟩)

theorem continuous_limit : Continuous (galoisEquiv H) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  let := IntermediateField.adjoin.finiteDimensional (Radical.integral (pos n) (power H n))
  have hc : Continuous (chi H n) := continuous_of_discreteTopology
  exact hc.comp (continuous_res H n)

/-- Krull topology on the left and the subspace topology from the product
of finite discrete groups on the right. -/
def galoisHomeomorph : Gal(E P / Fr P) ≃ₜ* limit P where
  toMulEquiv := galoisEquiv H
  continuous_toFun := continuous_limit H
  continuous_invFun := by
    let := galois_union H
    exact Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (galoisEquiv H).toEquiv) (continuous_limit H)

include H in
def allGammaHomeomorph : Gal(allGamma P / Fr P) ≃ₜ* limit P := by
  rw [allGamma_eq H]
  exact galoisHomeomorph H

end GammaPeriods.Tower

noncomputable section
namespace GammaPeriods.Paper
open Descent Tower Weights KZ IntermediateField

def topological_group (C : Geometry periods) (O : C.Orbit) :
    Gal(allGamma periods / F) ≃ₜ* limit periods :=
  allGammaHomeomorph (tower C O)

end GammaPeriods.Paper
