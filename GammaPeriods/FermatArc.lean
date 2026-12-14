import GammaPeriods.Periods

noncomputable section
namespace GammaPeriods.Fermat
open KZ MeasureTheory Set
variable {N j : ℕ}

def ordinate (N : ℕ) (x : ℝ) := (1-x^N) ^ ((N:ℝ)⁻¹)

theorem on_curve (hn : 0 < N) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    x^N + ordinate N x ^ N = 1 := by
  have he : 0 ≤ 1 - x ^ N := sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)
  rw [ordinate,Real.rpow_inv_natCast_pow he hn.ne',add_sub_cancel]

theorem endpoints (hn : 0 < N) : ordinate N 0 = 1 ∧ ordinate N 1 = 0 := by
  simp [ordinate,zero_pow hn.ne',Real.zero_rpow (show (N:ℝ)⁻¹ ≠ 0 by positivity)]

def density (N j : ℕ) (x : ℝ) := ordinate N x ^ ((j:ℤ)-N)

theorem change_variables (hn : 0 < N) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    |(N:ℝ) * x^(N-1)| • kernel N j (x^N) = (N:ℝ) * density N j x := by
  have hx' := hx.1
  have hp := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 hn.ne')
  have e : (x^N) ^ (1/(N:ℝ)-1) = (x^(N-1))⁻¹ := by
    rw [← Real.rpow_natCast_mul hx.1.le,show (N:ℝ)*(1/N-1) = -((N-1:ℕ):ℝ) by
      rw [Nat.cast_sub hn,Nat.cast_one]; field_simp; ring,
      Real.rpow_neg hx.1.le,Real.rpow_natCast]
  have d : density N j x = (1-x^N) ^ ((j:ℝ)/N-1) := by
    rw [density,ordinate,← Real.rpow_intCast,← Real.rpow_mul hp.le,Int.cast_sub,
      Int.cast_natCast,Int.cast_natCast]
    congr 1
    field_simp
  rw [abs_of_pos (by positivity),smul_eq_mul,kernel,e,d,mul_assoc,← mul_assoc (x^(N-1)),
    mul_inv_cancel₀ (by positivity),one_mul]

theorem power_image (hn : 0 < N) :
    (fun x : ℝ ↦ x^N) '' Ioo 0 1 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨pow_pos h.1 _,pow_lt_one₀ h.1.le h.2 hn.ne'⟩
  · intro h
    exact ⟨x ^ (N:ℝ)⁻¹,⟨Real.rpow_pos_of_pos h.1 _,
      Real.rpow_lt_one h.1.le h.2 (by positivity)⟩,Real.rpow_inv_natCast_pow h.1.le hn.ne'⟩

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open KZ MeasureTheory Set
variable {N j : ℕ}

/-- The integral on the positive arc, with the potentially singular endpoint
removed on a set of measure zero. -/
theorem arc (hj : 0 < j) (hl : j < N) :
    IntegrableOn (density N j) (Ioo 0 1) volume ∧
    (↑(∫ x in Ioo (0:ℝ) 1, density N j x) : ℂ) = beta N j / N := by
  have hn := hj.trans hl
  have hd (x) (_ : x ∈ Ioo (0:ℝ) 1) :
      HasDerivWithinAt (fun x : ℝ ↦ x^N) ((N:ℝ)*x^(N-1)) (Ioo 0 1) x :=
    (hasDerivAt_pow N x).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ x^N) (Ioo 0 1) :=
    (pow_left_strictMonoOn₀ hn.ne').injOn.mono (fun _ h ↦ h.1.le)
  obtain ⟨hi,he⟩ := beta_real hj hl
  have eq : EqOn (fun x : ℝ ↦ |(N:ℝ)*x^(N-1)| • kernel N j (x^N))
      (fun x ↦ (N:ℝ)*density N j x) (Ioo 0 1) := fun _ h ↦ change_variables hn h
  constructor
  · have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj (kernel N j)
    rw [power_image hn] at hh
    have hv := ((hh.mp hi).congr_fun eq measurableSet_Ioo).const_mul ((N:ℝ)⁻¹)
    simpa only [IntegrableOn,inv_mul_cancel_left₀ (show (N:ℝ) ≠ 0 by positivity)] using hv
  · have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj (kernel N j)
    rw [power_image hn,setIntegral_congr_fun measurableSet_Ioo eq,integral_const_mul] at hh
    rw [he,hh,Complex.ofReal_mul,Complex.ofReal_natCast,mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]

end GammaPeriods.Fermat
