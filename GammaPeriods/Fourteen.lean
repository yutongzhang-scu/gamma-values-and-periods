import GammaPeriods.Basic
import GammaPeriods.Trdeg

noncomputable section
open Real
namespace GammaPeriods

/-- Proposition 2.1. Multiplying the three duplication identities cancels
the powers of 2. Recurrence accounts for the surviving factor 4. -/
theorem gamma_fourteen_sqrt :
    Real.Gamma (1/14) * Real.Gamma (9/14) * Real.Gamma (11/14) = 4 * (√π)^3 := by
  have a := Real.Gamma_mul_Gamma_add_half (1/14)
  have b := Real.Gamma_mul_Gamma_add_half (9/14)
  have c := Real.Gamma_mul_Gamma_add_half (11/14)
  rw [show (1:ℝ)/14 + 1/2 = 4/7 by norm_num,
      show (2:ℝ)*(1/14) = 1/7 by norm_num] at a
  rw [show (9:ℝ)/14 + 1/2 = 1/7 + 1 by norm_num,
      show (2:ℝ)*(9/14) = 9/7 by norm_num,
      Real.Gamma_add_one (by norm_num : (1:ℝ)/7 ≠ 0)] at b
  rw [show (11:ℝ)/14 + 1/2 = 9/7 by norm_num,
      show (2:ℝ)*(11/14) = 4/7 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (4:ℝ)/7 ≠ 0)] at c
  have e : (2:ℝ) ^ (1 - 1/7 : ℝ) * 2 ^ (1 - 9/7 : ℝ) * 2 ^ (1 - (4/7+1) : ℝ) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
  have hp : 0 < Real.Gamma (4/7) * (1/7 * Real.Gamma (1/7)) * Real.Gamma (9/7) :=
    mul_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num))))
      (Real.Gamma_pos_of_pos (by norm_num))
  apply mul_right_cancel₀ hp.ne'
  calc
    _ = (Real.Gamma (1/14) * Real.Gamma (4/7)) *
        (Real.Gamma (9/14) * (1/7 * Real.Gamma (1/7))) *
        (Real.Gamma (11/14) * Real.Gamma (9/7)) := by ring
    _ = _ := by
      rw [a, b, c]
      linear_combination (Real.Gamma (1/7)*Real.Gamma (9/7)*(4/7*Real.Gamma (4/7))*(√π)^3)*e

theorem gamma_fourteen :
    Real.Gamma (1/14) * Real.Gamma (9/14) * Real.Gamma (11/14) = 4 * π ^ (3/2 : ℝ) := by
  rw [gamma_fourteen_sqrt, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le]
  norm_num

theorem gamma_fourteen_sq :
    (G (1/14) * G (9/14) * G (11/14))^2 = 16 * (↑π : ℂ)^3 := by
  have h : (Real.Gamma (1/14) * Real.Gamma (9/14) * Real.Gamma (11/14))^2 = 16 * π^3 := by
    rw [gamma_fourteen_sqrt, mul_pow, ← pow_mul, Nat.mul_comm 3 2, pow_mul, Real.sq_sqrt pi_pos.le]
    norm_num
  simpa [G] using congrArg Complex.ofReal h

open IntermediateField

/-- The full field in the coprime-numerator conjecture for N=14
lies in the relative algebraic closure of a three-generator field. -/
theorem reduced_fourteen_trdeg : Algebra.trdeg k (reducedField 14) ≤ 3 := by
  let x : Fin 3 → ℂ := ![↑π, G (1/14), G (9/14)]
  let K := adjoin k (Set.range x)
  let L := (algebraicClosure K ℂ).restrictScalars k
  have inc : K ≤ L := fun z hz ↦ mem_algebraicClosure_iff.mpr (algebraic_of_mem hz)
  have hp : (↑π : ℂ) ∈ K := subset_adjoin k _ ⟨0, rfl⟩
  have ha : G (1/14) ∈ K := subset_adjoin k _ ⟨1, rfl⟩
  have hb : G (9/14) ∈ K := subset_adjoin k _ ⟨2, rfl⟩
  have hc : G (11/14) ∈ L := by
    change G (11/14) ∈ algebraicClosure K ℂ
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    apply algebraic_of_mem
    have hne := mul_ne_zero (G_ne (by norm_num : (0:ℚ)<1/14)) (G_ne (by norm_num : (0:ℚ)<9/14))
    have eq := gamma_fourteen_sq
    rw [mul_pow] at eq
    rw [← mul_div_cancel_left₀ (G (11/14)^2) (pow_ne_zero 2 hne), eq]
    exact K.div_mem (K.mul_mem (by norm_num) (K.pow_mem hp 3)) (K.pow_mem (K.mul_mem ha hb) 2)
  have h : reducedField 14 ≤ L := by
    apply adjoin_le_iff.mpr
    rintro z (rfl | ⟨a, h₁, h₂, hcpr, rfl⟩)
    · exact inc hp
    have cases : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 9 ∨ a = 11 ∨ a = 13 := by
      interval_cases a <;> first | decide | contradiction
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
      exact inc ha
    · convert complementary_mem L (inc hp) (by norm_num : (0:ℚ)<11/14) hc using 2
      norm_num
    · convert complementary_mem L (inc hp) (by norm_num : (0:ℚ)<9/14) (inc hb) using 2
      norm_num
    · norm_num
      exact inc hb
    · norm_num
      exact hc
    · convert complementary_mem L (inc hp) (by norm_num : (0:ℚ)<1/14) (inc ha) using 2
      norm_num
  simpa using trdeg_subclosure_le x (reducedField 14) h

theorem gmr_counterexample :
    Algebra.trdeg k (reducedField 14) < ↑(1 + Nat.totient 14 / 2 : ℕ) := by
  have : 1 + Nat.totient 14 / 2 = 4 := by decide
  rw [this]
  exact reduced_fourteen_trdeg.trans_lt (by norm_num)

end GammaPeriods
