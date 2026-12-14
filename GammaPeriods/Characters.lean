import GammaPeriods.Hurwitz
import GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

open DirichletCharacter
variable [NeZero N] {χ : DirichletCharacter ℂ N}


omit [NeZero N] in
theorem odd_ne (h : χ.Odd) : χ ≠ 1 := by
  intro e
  apply h.not_even
  rw [e]
  exact MulChar.one_apply (isUnit_one.neg)

theorem odd_level (h : χ.Odd) : 1 < N :=
  lt_of_le_of_ne (NeZero.one_le) fun e ↦ odd_ne h (level_one' _ e.symm)

theorem L0_primitive (h : χ.Odd) (hp : χ.IsPrimitive) : LFunction χ 0 ≠ 0 := by
  have hi : χ⁻¹.IsPrimitive := by rw [isPrimitive_def,conductor_inv]; exact hp
  have hz := LFunction_apply_one_ne_zero (inv_ne_one.mpr (odd_ne h))
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl one_ne_zero),
    ← sub_zero (1:ℂ), hi.completedLFunction_one_sub,inv_inv] at hz
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inr (odd_level h).ne'),
    h.gammaFactor_def,zero_add,Complex.Gammaℝ_one,div_one]
  intro e
  apply hz
  rw [e,mul_zero,zero_div]

omit [NeZero N] in
theorem unit_pos (hN : 1 < N) (a : U N) : 0 < a.val.val := by
  have : Fact (1 < N) := ⟨hN⟩
  exact Nat.pos_of_ne_zero fun e ↦ a.ne_zero ((ZMod.val_eq_zero _).mp e)

theorem sum_units (χ : DirichletCharacter ℂ N) (f : ZMod N → ℂ) :
    ∑ a : U N, χ a.val * f a.val = ∑ a, χ a * f a :=
  Fintype.sum_of_injective Units.val Units.val_injective _ _
    (fun a ha ↦ by rw [χ.map_nonunit ha,zero_mul]) (fun _ ↦ rfl)

theorem sum_units_zero (h : χ ≠ 1) : ∑ a : U N, χ a.val = 0 := by
  simpa [MulChar.sum_eq_zero_of_ne_one h] using sum_units χ (fun _ ↦ 1)

def freq (χ : DirichletCharacter ℂ N) (f : U N → ℚ) :=
  ∑ a : U N, χ a.val * (f a : ℂ)

theorem L0_formula (h : χ.Odd) : freq χ (column 1) = LFunction χ 0 := by
  have hn := odd_level h
  rw [LFunction,ZMod.LFunction,neg_zero,Complex.cpow_zero,one_mul,← sum_units]
  have he : ∑ a : U N, χ a.val * (1/2) = 0 := by
    rw [← Finset.sum_mul,sum_units_zero (odd_ne h),zero_mul]
  rw [← add_zero (∑ _ : U N, _)]
  conv_rhs => rhs; rw [← he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hx : (a.val.val : ℝ) / N ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨by have := unit_pos hn a; positivity,
      (div_le_one (by positivity)).mpr (by exact_mod_cast (ZMod.val_lt _).le)⟩
  rw [ZMod.toAddCircle_apply,Hurwitz.at_zero hx,column_val hn,Nat.cast_one,mul_one]
  push_cast
  ring

end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

open DirichletCharacter
variable [NeZero N] {χ : DirichletCharacter ℂ N}


omit [NeZero N] in
theorem primitive_odd (h : χ.Odd) : χ.primitiveCharacter.Odd := by
  have e := χ.primitiveCharacter_apply_of_isCoprime
    (show IsCoprime (-1:ℤ) N from isCoprime_one_left.neg_left)
  simp only [Int.cast_neg,Int.cast_one] at e
  exact e.trans h

theorem lift_column {d : ℕ} [NeZero d] (hd : d ∣ N) (a : U d) (h : U N) :
    column (a.val.val * (N/d)) h = column 1 (a * ZMod.unitsMap hd h) := by
  have hn := NeZero.pos N
  have hp := NeZero.pos d
  rw [column,Nat.cast_mul,show (h.val.val : ℚ) * (a.val.val * (↑(N/d) : ℚ)) / N =
      ↑(a.val.val * h.val.val) / (d:ℚ) by
        rw [Nat.cast_mul]
        have e : (↑(N/d) : ℚ) * d = N := by exact_mod_cast Nat.div_mul_cancel hd
        field_simp
        linear_combination (a.val.val : ℚ) * h.val.val * e,
    Int.fract_div_natCast_eq_div_natCast_mod]
  rw [column, Nat.cast_one,mul_one,Int.fract_div_natCast_eq_div_natCast_mod,
      Nat.mod_eq_of_lt (ZMod.val_lt _),Units.val_mul,ZMod.unitsMap_val,ZMod.cast_eq_val,
      show a.val * (h.val.val : ZMod d) = ↑(a.val.val * h.val.val) by rw [Nat.cast_mul,ZMod.natCast_zmod_val]]
  rw [ZMod.val_natCast]

theorem slide {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d) (b : U d) :
    ∑ a : U d, ψ a.val * (column 1 (a*b) : ℂ) = ψ (b⁻¹).val * freq ψ (column 1) := by
  rw [freq,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight b)
  intro a
  change _ = ψ (b⁻¹).val * (ψ (a*b).val * (column 1 (a*b) : ℂ))
  rw [← mul_assoc,← map_mul,← Units.val_mul, mul_comm a b,
      inv_mul_cancel_left]

omit [NeZero N] in
theorem eval_inv (χ : DirichletCharacter ℂ N) (h : U N) :
    χ.primitiveCharacter ((ZMod.unitsMap χ.conductor_dvd_level h)⁻¹).val = χ (h.val⁻¹) := by
  rw [← map_inv,ZMod.unitsMap_val,← changeLevel_eq_cast_of_dvd _ χ.conductor_dvd_level,changeLevel_primitiveCharacter,
    ZMod.inv_coe_unit]

end GammaPeriods.Weights
