import GammaPeriods.RationalBeta

noncomputable section
namespace GammaPeriods.KZ

variable {x y : ℚ}

theorem beta_ratio_small (hx : 0 < x) (hu : x < 1) (hy : 0 < y) (hv : y < 1) :
    G x * G y / G (x+y) ∈ periods := by
  let q := fun i : Bool ↦ if i then x else y
  obtain ⟨n,a,ha,hq⟩ := common_denominator Finset.univ q
    (by intro i _; cases i; exact ⟨hy,hv⟩; exact ⟨hx,hu⟩)
  obtain ⟨ha₁,ha₂⟩ := ha true (Finset.mem_univ _)
  obtain ⟨hb₁,hb₂⟩ := ha false (Finset.mem_univ _)
  have he : (x:ℂ) = (a true:ℂ) / n.val := by
    have ht : x = (a true:ℚ) / n.val := hq true (Finset.mem_univ _)
    rw [ht]; push_cast; rfl
  have hf : (y:ℂ) = (a false:ℂ) / n.val := by
    have ht : y = (a false:ℚ) / n.val := hq false (Finset.mem_univ _)
    rw [ht]; push_cast; rfl
  have h := pair_mem ha₁ ha₂ hb₁ hb₂
  rw [pair,← he,← hf,Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hx)
    (by simpa using hy)] at h
  rwa [G_eq,G_eq,G_eq,Rat.cast_add]

theorem rat_mem (q : ℚ) : (q : ℂ) ∈ periods := by
  simpa using periods.algebraMap_mem (q : k)

theorem beta_ratio_one (hy : 0 < y) :
    G 1 * G y / G (1+y) ∈ periods := by
  have h₁ : G 1 = 1 := by simp [G_eq]
  have h₂ : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [h₁,one_mul,add_comm,Tower.recurrence hy.ne']
  convert rat_mem y⁻¹ using 1
  rw [Rat.cast_inv]
  have h := G_ne hy
  field_simp

theorem beta_ratio_step (hx : 0 < x) (hy : 0 < y)
    (h : G x * G y / G (x+y) ∈ periods) :
    G (x+1) * G y / G (x+1+y) ∈ periods := by
  rw [Tower.recurrence hx.ne',add_right_comm,Tower.recurrence (add_pos hx hy).ne']
  convert periods.mul_mem (rat_mem (x/(x+y))) h using 1
  rw [Rat.cast_div]
  ring


theorem positive_rat_induction {P : ℚ → Prop}
    (base : ∀ x : ℚ, 0 < x → x ≤ 1 → P x)
    (step : ∀ x : ℚ, 0 < x → P x → P (x+1)) (hx : 0 < x) : P x := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  induction n generalizing x with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases hu : x ≤ 1
    · exact base x hx hu
    · have h₁ : 0 < x - 1 := by linarith
      push_cast at hn
      simpa using step (x-1) h₁ (ih h₁ (by linarith))

/-- Euler's beta integral at arbitrary positive rational arguments is a KZ period. -/
theorem beta_ratio (hx : 0 < x) (hy : 0 < y) :
    G x * G y / G (x+y) ∈ periods := by
  apply positive_rat_induction (P := fun u ↦ G u * G y / G (u+y) ∈ periods)
    _ (fun _ h ↦ beta_ratio_step h hy) hx
  intro u hu hu'
  rcases hu'.eq_or_lt with rfl | hu'
  · exact beta_ratio_one hy
  · rw [mul_comm,add_comm]
    apply positive_rat_induction (P := fun v ↦ G v * G u / G (v+u) ∈ periods)
      _ (fun _ h ↦ beta_ratio_step h hu) hy
    intro v hv hv'
    rcases hv'.eq_or_lt with rfl | hv'
    · exact beta_ratio_one hu
    · exact beta_ratio_small hv hv' hu hu'

theorem beta_rational (hx : 0 < x) (hy : 0 < y) :
    Complex.betaIntegral (x : ℂ) (y : ℂ) ∈ periods := by
  have h := beta_ratio hx hy
  rw [G_eq,G_eq,G_eq,Rat.cast_add] at h
  rwa [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hx) (by simpa using hy)]

end GammaPeriods.KZ

noncomputable section
namespace GammaPeriods.KZ

variable {x y : ℚ}

variable {ι : Type*} {s : Finset ι} {q : ι → ℚ}

/-- The multivariate beta value, by splitting off one factor at a time. -/
theorem dirichlet_ratio (hq : ∀ i ∈ s, 0 < q i) :
    (∏ i ∈ s, G (q i)) / G (∑ i ∈ s, q i) ∈ periods := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [G_eq]
  | @insert i s hi ih =>
    have hx := hq i (Finset.mem_insert_self _ _)
    have hy : ∀ j ∈ s, 0 < q j := fun j hj ↦ hq j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [div_self (G_ne hx)]
    have hp := Finset.sum_pos hy hs
    convert periods.mul_mem (beta_ratio hx hp) (ih hy) using 1
    have h := G_ne hp
    field_simp

theorem gamma_product (hq : ∀ i ∈ s, 0 < q i) {n : ℕ} (hn : ∑ i ∈ s, q i = n) :
    (∏ i ∈ s, G (q i)) ∈ periods := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hp := Finset.sum_pos hq hs
  have ht : G (∑ i ∈ s, q i) ∈ periods := by
    rw [hn,G_eq]
    cases n with
    | zero => simp
    | succ n =>
      push_cast
      rw [Complex.Gamma_nat_eq_factorial]
      exact periods.natCast_mem _
  simpa only [div_mul_cancel₀ _ (G_ne hp)] using periods.mul_mem (dirichlet_ratio hq) ht

theorem gamma_power {N a : ℕ} (hn : 0 < N) (ha : 0 < a) : gamma N a ^ N ∈ periods := by
  let q := fun _ : Fin N ↦ (a:ℚ)/N
  have h := gamma_product (s := Finset.univ) (q := q)
    (fun _ _ ↦ by dsimp [q]; positivity) (n := a) (by
      simp [q,nsmul_eq_mul]
      field_simp)
  simpa [q,gamma] using h

end GammaPeriods.KZ

noncomputable section
namespace GammaPeriods.KZ
open Descent Tower
variable {ι : Type} {s : Finset ι} {q : ι → ℚ}

/-- The sufficient direction for integral exponents does not use any orbit hypothesis. -/
theorem signed_return (hq : ∀ i ∈ s, 0 < q i ∧ q i < 1) (m : ι → ℤ) (d : ℕ)
    (hd : (ratSum s q m).den ∣ d) : ratProduct s q m ^ d ∈ Fr periods := by
  obtain ⟨n,a,ha,he⟩ := common_denominator s q hq
  have hx : ratProduct s q m = gammaMonomial n s a m :=
    Finset.prod_congr rfl fun i hi ↦ by rw [he i hi,gamma]
  have hs : ratSum s q m = (gammaProfile s a m : ℚ) / n.val := by
    unfold ratSum gammaProfile
    rw [Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i hi]
    push_cast
    ring
  rw [hs,den_dvd_iff,← int_div_iff (pos n)] at hd
  obtain ⟨b,hb⟩ := hd
  rw [hx,gammaMonomial_factor n.property ha,mul_pow]
  refine (Fr periods).mul_mem ?_ (pow_mem (gammaCorrection_mem (beta_periods n) ha) _)
  rw [← zpow_natCast,← zpow_mul,hb,zpow_mul,zpow_natCast]
  exact (Fr periods).pow_mem (subset_Fr (power_period n.property)) b

theorem signed_mem (hq : ∀ i ∈ s, 0 < q i ∧ q i < 1) (m : ι → ℤ)
    (h : ∃ b : ℤ, ratSum s q m = b) : ratProduct s q m ∈ Fr periods := by
  simpa only [pow_one] using signed_return hq m 1 ((den_dvd_iff _ _).mpr (by simpa using h))

end GammaPeriods.KZ
