import Mathlib

noncomputable section
namespace GammaPeriods.Hurwitz
open Complex HurwitzZeta Set Filter
open scoped Topology


def remainderTerm (r : ℝ) (s : ℂ) (x : ℝ) :=
  ((r+x : ℝ) : ℂ) ^ (-s) - (r : ℂ) ^ (-s) -
    (x : ℂ) * (-s * (r : ℂ) ^ (-s-1))

def box := Metric.ball (1 : ℂ) (3/2)

theorem diffPow {r x : ℝ} (hp : 0 < r+x) (s : ℂ) :
    HasDerivAt (fun t : ℝ ↦ ((r+t : ℝ) : ℂ) ^ s)
      (s * ((r+x : ℝ) : ℂ) ^ (s-1)) x := by
  have h := ((hasDerivAt_id' ((r+x : ℝ) : ℂ)).cpow_const
    (c := s) (ofReal_mem_slitPlane.mpr hp)).comp_ofReal
  simpa using h.comp_const_add r x

theorem small {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ‖x - 0‖ ≤ 1 := by
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2

theorem remBound {r x : ℝ} (hr : 1 ≤ r) (hx : x ∈ Icc (0:ℝ) 1)
    {s : ℂ} (hs : s ∈ box) : ‖remainderTerm r s x‖ ≤ 12 * r ^ (-3/2:ℝ) := by
  have hn : ‖s - 1‖ < 3/2 := by simpa [box,Metric.mem_ball,dist_eq_norm] using hs
  have hs1 : ‖-s‖ ≤ 3 := by
    rw [norm_neg]
    linarith [norm_sub_norm_le s (1:ℂ),norm_one (α := ℂ)]
  have hs2 : ‖-s-1‖ ≤ 4 := by
    linarith [norm_sub_le (-s) (1:ℂ),norm_one (α := ℂ)]
  have he : (-s-1-1).re ≤ -3/2 := by
    have h := re_le_norm (-(s-1))
    rw [norm_neg,neg_re,sub_re,one_re] at h
    simp only [sub_re,neg_re,one_re]
    linarith
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < r+t := by linarith [ht.1]
  let g (t : ℝ) := -s * ((r+t : ℝ) : ℂ) ^ (-s-1)
  have h1 (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      ‖g y - g 0‖ ≤ 12 * r ^ (-3/2:ℝ) := by
    refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ ((diffPow (hp t ht) (-s-1)).const_mul (-s)).hasDerivWithinAt)
      ?_ (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) hy).trans
      (mul_le_of_le_one_right (by positivity) (small hy))
    intro t ht
    rw [norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos (hp t ht),← mul_assoc]
    apply mul_le_mul _ _ (Real.rpow_nonneg (hp t ht).le _) (by norm_num)
    · exact (mul_le_mul hs1 hs2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
    · exact (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < r) (le_add_of_nonneg_right ht.1)
        (he.trans (by norm_num))).trans (Real.rpow_le_rpow_of_exponent_le hr he)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (remainderTerm r s) (g t - g 0) (Icc (0:ℝ) 1) t := by
    have h := ((diffPow (hp t ht) (-s)).sub_const ((r:ℂ)^(-s))).sub
      ((hasDerivAt_id' (t : ℂ)).comp_ofReal.mul_const (-s * (r : ℂ)^(-s-1)))
    simpa only [g,add_zero,one_mul] using! h.hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have h := (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd h1 (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) hx).trans (mul_le_of_le_one_right (by positivity) (small hx))
  simpa [remainderTerm] using h


def delta (x : ℝ) (n : ℕ) (s : ℂ) :=
  remainderTerm (n+1) s x - x * remainderTerm (n+1) s 1

theorem delta_eq (x : ℝ) (n : ℕ) (s : ℂ) :
    delta x n s = (n+1+(x:ℂ))^(-s) - (n+1:ℂ)^(-s) -
      x * ((n+1+1:ℂ)^(-s) - (n+1:ℂ)^(-s)) := by
  simp only [delta,remainderTerm,ofReal_add,ofReal_one,ofReal_natCast]
  ring

theorem delta_diff {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    DifferentiableOn ℂ (fun s ↦ ∑' n, delta x n s) box := by
  have sm : Summable (fun n : ℕ ↦ 24 * ((n:ℝ)+1) ^ (-3/2:ℝ)) := by
    simpa using ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1))).mul_left 24
  apply Complex.differentiableOn_tsum_of_summable_norm sm _ Metric.isOpen_ball
  · intro n s hs
    let r : ℝ := n+1
    have hr : 1 ≤ r := by unfold r; simp
    have b := remBound hr hx hs
    have c := remBound hr (right_mem_Icc.mpr zero_le_one) hs
    have hnx : ‖(x : ℂ)‖ ≤ 1 := by simpa using small hx
    rw [delta]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have h := (mul_le_of_le_one_left (norm_nonneg _) hnx).trans c
    change ‖remainderTerm r s x‖ + ‖(x : ℂ)‖ * ‖remainderTerm r s 1‖ ≤
      24 * r ^ (-3/2:ℝ)
    linarith
  · intro n
    rw [funext (delta_eq x n)]
    have d (a : ℝ) (ha : 0 < a) : Differentiable ℂ (fun s : ℂ ↦ (a:ℂ)^(-s)) :=
      differentiable_id.neg.const_cpow (.inl (ofReal_ne_zero.mpr ha.ne'))
    have d1 := d (n+1) (by positivity)
    have d2 := d (n+1+1) (by positivity)
    have d3 := d (n+1+x) (by have := hx.1; positivity)
    push_cast at d1 d2 d3
    exact ((d3.sub d1).sub ((d2.sub d1).const_mul _)).differentiableOn


theorem series_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    {s : ℂ} (hs : 1 < s.re) :
    ∑' n, delta x n s = hurwitzZeta x s - hurwitzZeta 0 s - (x:ℂ)^(-s) + x := by
  have ha := (hasSum_nat_add_iff' 1).mpr (hasSum_hurwitzZeta_of_one_lt_re hx hs)
  have hb := hasSum_hurwitzZeta_of_one_lt_re (right_mem_Icc.mpr zero_le_one) hs
  have hc := (hasSum_nat_add_iff' 1).mpr hb
  simp only [Finset.sum_range_one,Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_add,ofReal_one,
    AddCircle.coe_period,one_div,← cpow_neg,one_cpow] at ha hb hc
  have h := (ha.sub hb).sub ((hc.sub hb).mul_left (x:ℂ))
  simp only [delta_eq]
  convert h.tsum_eq using 1
  ring

/-- Interpolation between consecutive summands cancels the first derivative.
The corrected sum extends holomorphically across s=0, where all terms vanish. -/
theorem at_zero {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    hurwitzZeta x 0 = 1/2 - x := by
  have hc : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hd : Differentiable ℂ (fun s ↦ hurwitzZeta x s - hurwitzZeta 0 s - (x:ℂ)^(-s) + x) :=
    ((differentiable_hurwitzZeta_sub_hurwitzZeta x 0).sub
      (differentiable_id.neg.const_cpow (.inl (ofReal_ne_zero.mpr hx.1.ne')))).add_const _
  have ho : IsOpen box := Metric.isOpen_ball
  have h₂ : (2:ℂ) ∈ box := by norm_num [box,Metric.mem_ball,dist_eq_norm]
  have h₀ : (0:ℂ) ∈ box := by norm_num [box,Metric.mem_ball,dist_eq_norm]
  have he := ((delta_diff hc).analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hd.differentiableOn.analyticOnNhd ho) (convex_ball _ _).isPreconnected h₂
    (show _ =ᶠ[𝓝 (2:ℂ)] _ from by
      filter_upwards [continuous_re.continuousAt.eventually
        (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num))] with s hs
      exact series_eq hc hs) h₀
  simp [delta_eq,hurwitzZeta_zero,riemannZeta_zero] at he
  linear_combination -he

end GammaPeriods.Hurwitz
