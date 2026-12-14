import GammaPeriods.HodgeClasses

noncomputable section
namespace GammaPeriods.Cyclotomic
open TensorProduct
variable {E : Type} [Field E] [Algebra ℚ E] {n : ℕ}

/-- Trace identifies the rational dual of a based E-line with E. -/
def traceDual (E : Type) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] :
    E ≃ₗ[ℚ] Module.Dual ℚ E :=
  (Algebra.traceForm ℚ E).toDual (traceForm_nondegenerate ℚ E)

theorem traceDual_apply [FiniteDimensional ℚ E] (x y : E) :
    traceDual E x y = Algebra.trace ℚ E (x*y) := rfl

def average {A : Type} [CommRing A] [Algebra ℚ A] (n : ℕ) (u : A) : A :=
  (n : ℚ)⁻¹ • ∑ i ∈ Finset.range n, u^i

theorem average_fixed {A : Type} [CommRing A] [Algebra ℚ A] {u : A}
    (hu : u^n = 1) : average n u * u = average n u := by
  have e := geom_sum_mul u n
  rw [hu,sub_self,mul_sub,mul_one,sub_eq_zero] at e
  rw [average,smul_mul_assoc,e]

theorem average_idem {A : Type} [CommRing A] [Algebra ℚ A] {u : A}
    (hn : 0 < n) (hu : u^n = 1) : IsIdempotentElem (average n u) := by
  have h (i : ℕ) : average n u * u^i = average n u := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,← mul_assoc,ih,average_fixed hu]
  rw [isIdempotentElem_iff]
  conv_lhs => rhs; unfold average
  rw [mul_smul_comm,Finset.mul_sum]
  simp only [h,Finset.sum_const,Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ (by positivity)]

/-- The separability idempotent for a cyclotomic generator. -/
def matching (n : ℕ) (z : E) : E ⊗[ℚ] E := average n (z ⊗ₜ[ℚ] z⁻¹)

theorem matching_idem (hn : 0 < n) {z : E} (hz : z^n = 1) :
    IsIdempotentElem (matching n z) := by
  apply average_idem hn
  rw [Algebra.TensorProduct.tmul_pow,inv_pow,hz,inv_one,Algebra.TensorProduct.one_def]

theorem matching_eval (hn : 0 < n) {z : E} (hz : z^n = 1) (a b : E →ₐ[ℚ] ℂ) :
    Algebra.TensorProduct.lift a b (fun _ _ ↦ Commute.all _ _) (matching n z) =
      if a z = b z then 1 else 0 := by
  have ha : a z ^ n = 1 := by rw [← map_pow,hz,map_one]
  have hb : b z ^ n = 1 := by rw [← map_pow,hz,map_one]
  have bn : b z ≠ 0 := fun e ↦ zero_ne_one ((zero_pow hn.ne').symm.trans (e ▸ hb))
  simp only [matching,average,map_smul,map_sum,map_pow,Algebra.TensorProduct.lift_tmul,map_inv₀]
  split
  · next e =>
    simp only [e,mul_inv_cancel₀ bn,one_pow,Finset.sum_const,Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ (by positivity)]
  · next e =>
    have h := geom_sum_mul (a z * (b z)⁻¹) n
    rw [mul_pow,inv_pow,ha,hb,inv_one,mul_one,sub_self] at h
    rw [(mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (mt (mul_inv_eq_one₀ bn).mp e)),smul_zero]

end GammaPeriods.Cyclotomic
