import GammaPeriods.ComplexLimit
import GammaPeriods.ProductsFamily

noncomputable section
namespace GammaPeriods.Tower
open IntermediateField Descent
variable {P : Subalgebra k ℂ} (H : GammaTowerInput P)

theorem eigenvalue (n : Level) {a : ℕ} (ha : 0 < a) (hl : a < n.val)
    (σ : Gal(E P / Fr P)) (v : E P) (hv : (v : ℂ) = gamma n a) :
    (σ v : ℂ) = ((complexHomeomorph P (galoisHomeomorph H σ)).val n).val.val ^ a * gamma n a := by
  let u : Fr P := ⟨_,(H.beta n n.property).gamma_ratio ha hl⟩
  have e : v = algebraMap (Fr P) (E P) u * (inc P n (g P n)) ^ a := by
    apply Subtype.ext
    change (v : ℂ) = gamma n a / x n ^ a * x n ^ a
    rw [hv,div_mul_cancel₀ _ (pow_ne_zero _ (nz _))]
  rw [e,map_mul,AlgEquiv.commutes,map_pow,IntermediateField.coe_mul,IntermediateField.coe_pow,complex_action H,mul_pow,
    mul_left_comm]
  change _ * (gamma n a / x n ^ a * x n ^ a) = _
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (nz _))]

include H in
/-- The isomorphism for the original field of all Gamma values with the
specified action on every numerator, including unreduced fractions. -/
theorem action_on_all :
    ∃ Φ : Gal(allGamma P / Fr P) ≃ₜ* complexLimit,
      ∀ (σ : Gal(allGamma P / Fr P)) (n : Level) (a : ℕ), 0 < a → a < n.val →
        ∃ v : allGamma P, (v : ℂ) = G (a / (n.val : ℚ)) ∧
          (σ v : ℂ) = ((Φ σ).val n).val.val ^ a * G (a / (n.val : ℚ)) := by
  rw [allGamma_eq H]
  refine ⟨(galoisHomeomorph H).trans (complexHomeomorph P),fun σ n a ha hl ↦ ?_⟩
  exact ⟨⟨_,leE P n (mem_level H n ha hl)⟩,rfl,eigenvalue H n ha hl σ _ rfl⟩

end GammaPeriods.Tower
