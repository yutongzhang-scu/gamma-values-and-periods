import GammaPeriods.Basic

noncomputable section
open Real
namespace GammaPeriods

/-- We use natural numerators and perform the division in ℚ. -/
def gamma (N a : ℕ) : ℂ := G (a / (N : ℚ))

/-- Euler's beta integral on the positive interval. -/
def beta (N j : ℕ) : ℂ := Complex.betaIntegral (1 / (N : ℂ)) (j / (N : ℂ))

def betaProd (N a : ℕ) : ℂ := ∏ j ∈ Finset.range (a-1), beta N (j+1)

def sinK (N : ℕ) : k := ⟨_,sin_mem (1 / (N : ℚ))⟩

variable {N a : ℕ}

theorem gamma_ne (hN : 0 < N) (ha : 0 < a) : gamma N a ≠ 0 :=
  G_ne (by positivity)

@[simp] theorem gamma_one (N : ℕ) : gamma N 1 = G (1 / (N : ℚ)) := by simp [gamma]

theorem beta_eq (hN : 0 < N) (ha : 0 < a) :
    beta N a = gamma N 1 * gamma N a / gamma N (a+1) := by
  have h : 0 < ((1 : ℂ) / N).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  have h' : 0 < ((a : ℂ) / N).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  simp only [beta, Complex.betaIntegral_eq_Gamma_mul_div _ _ h h', gamma, G_eq]
  push_cast
  rw [← add_div, add_comm (1 : ℂ)]

theorem beta_ne (hN : 0 < N) (ha : 0 < a) : beta N a ≠ 0 := by
  rw [beta_eq hN ha]
  exact div_ne_zero (mul_ne_zero (gamma_ne hN Nat.one_pos) (gamma_ne hN ha))
    (gamma_ne hN (by omega))

theorem betaProd_succ (N : ℕ) (ha : 0 < a) :
    betaProd N (a+1) = betaProd N a * beta N a := by
  unfold betaProd
  rw [Nat.add_sub_cancel, show a = a-1+1 by omega, Finset.prod_range_succ]
  simp

theorem betaProd_ne (hN : 0 < N) (a : ℕ) : betaProd N a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ beta_ne hN (Nat.succ_pos j)

theorem betaProd_mul_gamma (hN : 0 < N) (ha : 0 < a) :
    betaProd N a * gamma N a = gamma N 1 ^ a := by
  induction a,ha using Nat.le_induction with
  | base => simp [betaProd]
  | succ a ha ih =>
    rw [betaProd_succ N ha, mul_assoc, beta_eq hN ha, div_mul_cancel₀ _
      (gamma_ne hN (Nat.succ_pos a)), mul_comm (gamma N 1), ← mul_assoc, ih, pow_succ]

theorem gamma_eq_pow_div (hN : 0 < N) (ha : 0 < a) :
    gamma N a = gamma N 1 ^ a / betaProd N a := by
  rw [← betaProd_mul_gamma hN ha, mul_div_cancel_left₀ _ (betaProd_ne hN a)]

theorem gamma_reflect (hN : 2 ≤ N) :
    gamma N 1 * gamma N (N-1) = ↑Real.pi / algebraMap k ℂ (sinK N) := by
  have eq : ((N-1 : ℕ) : ℚ) / N = 1 - 1 / (N : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one, sub_div,div_self (by positivity)]
  rw [gamma_one,gamma,eq]
  exact reflection _

theorem sinK_ne (hN : 2 ≤ N) : sinK N ≠ 0 := by
  intro h
  have e := gamma_reflect hN
  rw [h,map_zero,div_zero] at e
  exact mul_ne_zero (gamma_ne (by omega : 0 < N) Nat.one_pos)
    (gamma_ne (by omega : 0 < N) (by omega : 0 < N-1)) e

/-- Equation (beta) of §4, including N = 2 (empty product). -/
theorem gamma_pow (hN : 2 ≤ N) :
    gamma N 1 ^ N = ↑Real.pi / algebraMap k ℂ (sinK N) * betaProd N (N-1) := by
  rw [← gamma_reflect hN, mul_comm, ← mul_assoc, mul_comm (betaProd N (N-1)), mul_assoc,
      betaProd_mul_gamma (by omega) (by omega), ← pow_succ', Nat.sub_add_cancel (by omega)]

theorem gamma_half_sq : gamma 2 1 ^ 2 = ↑Real.pi := by
  have e := reflection (1/2)
  norm_num [show (1 : ℚ) - 1/2 = 1/2 by norm_num, ← mul_div_assoc,
    Complex.sin_pi_div_two] at e
  rw [pow_two,gamma_one]
  exact e

end GammaPeriods
