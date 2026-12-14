import GammaPeriods.GammaDegree

noncomputable section
open Real
namespace GammaPeriods

open IntermediateField Finset Descent

variable {P : Subalgebra k ℂ} {N : ℕ} {ι : Type}
variable {s : Finset ι} {a : ι → ℕ} {m : ι → ℤ}

def gammaMonomial (N : ℕ) (s : Finset ι) (a : ι → ℕ) (m : ι → ℤ) : ℂ :=
  ∏ i ∈ s, (gamma N (a i)) ^ m i

def gammaProfile (s : Finset ι) (a : ι → ℕ) (m : ι → ℤ) : ℤ :=
  ∑ i ∈ s, ((a i) : ℤ) * m i

def gammaCorrection (N : ℕ) (s : Finset ι) (a : ι → ℕ) (m : ι → ℤ) : ℂ :=
  ∏ i ∈ s, (gamma N (a i) /
    gamma N 1 ^ (a i)) ^ m i

theorem gammaMonomial_factor (hN : 2 ≤ N)
    (_ha : ∀ i ∈ s, 0 < (a i) ∧ (a i) < N) :
    gammaMonomial N s a m =
      gamma N 1 ^ gammaProfile s a m * gammaCorrection N s a m := by
  classical
  unfold gammaMonomial gammaCorrection gammaProfile
  have hsum : ∀ t : Finset ι,
      (∏ i ∈ t, (gamma N 1) ^ ((a i) * m i)) =
        (gamma N 1) ^ (∑ i ∈ t, ((a i) : ℤ) * m i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (gamma_ne (by omega : 0 < N) Nat.one_pos)]
  calc
    (∏ i ∈ s, gamma N (a i) ^ m i) =
        ∏ i ∈ s, ((gamma N 1) ^ ((a i) * m i) *
          (gamma N (a i) / gamma N 1 ^ (a i)) ^ m i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hn := gamma_ne (by omega : 0 < N) Nat.one_pos
      have hpow : gamma N (a i) =
          gamma N 1 ^ ((a i) : ℤ) *
            (gamma N (a i) / gamma N 1 ^ (a i)) := by
        rw [zpow_natCast, mul_div_cancel₀ _ (pow_ne_zero _ hn)]
      rw [zpow_mul, ← mul_zpow, ← hpow]
    _ = (∏ i ∈ s, (gamma N 1) ^ ((a i) * m i)) *
        ∏ i ∈ s, (gamma N (a i) / gamma N 1 ^ (a i)) ^ m i :=
      Finset.prod_mul_distrib
    _ = _ := by rw [hsum s]

theorem gammaCorrection_mem (B : BetaPeriods P N)
    (ha : ∀ i ∈ s, 0 < (a i) ∧ (a i) < N) :
    gammaCorrection N s a m ∈ Descent.Fr P := by
  unfold gammaCorrection
  apply (Descent.Fr P).prod_mem
  intro i hi
  have hh := ha i hi
  have hr := B.gamma_ratio hh.1 hh.2
  exact (Descent.Fr P).pow_mem hr (m i)

theorem gammaMonomial_ne (hN : 2 ≤ N)
    (ha : ∀ i ∈ s, 0 < (a i) ∧ (a i) < N) :
    gammaMonomial N s a m ≠ 0 := by
  unfold gammaMonomial
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact zpow_ne_zero _ (gamma_ne (by omega) (ha i hi).1)

theorem gammaMonomial_pow_mem (B : BetaPeriods P N) (hN : 2 ≤ N)
    (ha : ∀ i ∈ s, 0 < (a i) ∧ (a i) < N) :
    gammaMonomial N s a m ^ N ∈ Descent.Fr P := by
  rw [gammaMonomial_factor hN ha, mul_pow]
  refine (Fr P).mul_mem ?_ (pow_mem (gammaCorrection_mem B ha) _)
  rw [← zpow_natCast, ← zpow_mul, zpow_mul',zpow_natCast]
  exact (Descent.Fr P).pow_mem (subset_Fr (B.gamma_pow_mem (by omega))) _

theorem gammaMonomial_power_return (B : BetaPeriods P N) (hN : 2 ≤ N)
    (ha : ∀ i ∈ s, 0 < (a i) ∧ (a i) < N) {d : ℕ}
    (hd : gammaMonomial N s a m ^ d ∈ Descent.Fr P) :
    (gamma N 1) ^ (gammaProfile s a m * (d : ℤ)) ∈ Descent.Fr P := by
  have hc := gammaCorrection_mem (m := m) B ha
  rw [gammaMonomial_factor hN ha, mul_pow] at hd
  have hn := gammaMonomial_ne (m := m) hN ha
  rw [gammaMonomial_factor hN ha] at hn
  have e := (Fr P).div_mem hd (pow_mem hc d)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (right_ne_zero_of_mul hn))] at e
  rw [zpow_mul,zpow_natCast]
  exact e

end GammaPeriods
