import GammaPeriods.Product
import GammaPeriods.GammaDegree

noncomputable section
open Real
namespace GammaPeriods

open IntermediateField Finset Descent
variable {P : Subalgebra k ℂ} {N : ℕ} {ι : Type}
variable {s : Finset ι} {a : ι → ℕ} {m : ι → ℤ}

theorem int_div_iff (hN : 0 < N) (r : ℤ) (d : ℕ) :
    (N : ℤ) ∣ r * (d : ℤ) ↔ ∃ b : ℤ, (r : ℚ) / N * d = b := by
  have hn : (N : ℚ) ≠ 0 := by positivity
  simp only [div_mul_eq_mul_div,div_eq_iff hn]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    rw [mul_comm (b : ℚ)]
    exact_mod_cast hb
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    rw [mul_comm (N : ℤ)]
    exact_mod_cast hb

theorem den_dvd_iff (q : ℚ) (d : ℕ) :
    q.den ∣ d ↔ ∃ b : ℤ, q * d = b := by
  have he := int_div_iff q.den_pos q.num d
  rw [Rat.num_div_den,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,
    q.reduced.symm.dvd_mul_left] at he
  exact he

theorem gamma_zpow_iff (B : BetaPeriods P N) (O : FermatOrbit P N) (hN : 2 ≤ N)
    (r : ℤ) : gamma N 1 ^ r ∈ Fr P ↔ (N : ℤ) ∣ r := by
  constructor
  · intro h
    rw [Int.natCast_dvd]
    apply gamma_one_return O hN
    rcases Int.natAbs_eq_iff.mp (rfl : r.natAbs = r.natAbs) with he | he
    · rwa [← zpow_natCast,← he]
    · have he' := (Fr P).inv_mem h
      rwa [← zpow_neg, he, neg_neg,zpow_natCast] at he'
  · rintro ⟨b,rfl⟩
    rw [zpow_mul,zpow_natCast]
    exact (Fr P).pow_mem (subset_Fr (B.gamma_pow_mem hN)) b

theorem gammaMonomial_pow_iff (B : BetaPeriods P N) (O : FermatOrbit P N) (hN : 2 ≤ N)
    (ha : ∀ i ∈ s, 0 < a i ∧ a i < N) (m : ι → ℤ) (d : ℕ) :
    gammaMonomial N s a m ^ d ∈ Fr P ↔
      ((gammaProfile s a m : ℚ) / N).den ∣ d := by
  rw [den_dvd_iff, ← int_div_iff (by omega), ← gamma_zpow_iff B O hN]
  refine ⟨gammaMonomial_power_return B hN ha, fun h ↦ ?_⟩
  rw [gammaMonomial_factor hN ha,mul_pow]
  rw [zpow_mul,zpow_natCast] at h
  exact (Fr P).mul_mem h (pow_mem (gammaCorrection_mem B ha) _)

theorem gammaMonomial_degree (B : BetaPeriods P N) (O : FermatOrbit P N) (hN : 2 ≤ N)
    (ha : ∀ i ∈ s, 0 < a i ∧ a i < N) (m : ι → ℤ) :
    Module.finrank (Fr P) (Fr P)⟮gammaMonomial N s a m⟯ =
      (∑ i ∈ s, (m i : ℚ) * ((a i : ℚ) / N)).den := by
  have he : (∑ i ∈ s, (m i : ℚ) * ((a i : ℚ) / N)) = (gammaProfile s a m : ℚ) / N := by
    unfold gammaProfile
    rw [Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [he]
  exact Radical.degree (gammaMonomial_ne hN ha) (Rat.den_pos _)
    ((gammaMonomial_pow_iff B O hN ha m _).mpr dvd_rfl)
    (fun d ↦ (gammaMonomial_pow_iff B O hN ha m d).mp)

end GammaPeriods
