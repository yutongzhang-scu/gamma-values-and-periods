import GammaPeriods.Periods
import GammaPeriods.Corollary

noncomputable section
namespace GammaPeriods.KZ
open MeasureTheory Set MvPolynomial
variable {N a j : ℕ}

def pair (N a j : ℕ) := Complex.betaIntegral ((a:ℂ)/N) ((j:ℂ)/N)

def pairKernel (N a j : ℕ) (t : ℝ) :=
  t ^ ((a:ℝ)/(N:ℝ) - 1) * (1-t) ^ ((j:ℝ)/N - 1)

theorem pairKernel_pos (N a j : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < pairKernel N a j t :=
  mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)

theorem pairKernel_pow (_ha : 0 < a) (hu : a < N) (hj : 0 < j) (hl : j < N) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    pairKernel N a j t ^ N = (t ^ (N-a) * (1-t)^(N-j))⁻¹ := by
  have h := hj.trans hl
  have hn : (N:ℝ) ≠ 0 := by positivity
  have e (a : ℕ) (ha : a ≤ N) : ((a:ℝ)/N - 1) * N = -((N-a:ℕ) : ℝ) := by
    rw [Nat.cast_sub ha]; field_simp; ring
  have e' := e a hu.le
  have hp := (sub_pos.mpr ht.2).le
  rw [pairKernel,mul_pow,← Real.rpow_mul_natCast ht.1.le,← Real.rpow_mul_natCast hp,
    e',e j hl.le,Real.rpow_neg ht.1.le,Real.rpow_neg hp,Real.rpow_natCast,
    Real.rpow_natCast,mul_inv]

theorem pairKernel_graph (ha : 0 < a) (hu : a < N) (hj : 0 < j) (hl : j < N) :
    Semi (subgraph {x : Unit → ℝ | x () ∈ Ioo 0 1} (fun t ↦ pairKernel N a j (t ()))) := by
  let x : MvPolynomial (Unit ⊕ Unit) ℚ := X (.inl ())
  let y : MvPolynomial (Unit ⊕ Unit) ℚ := X (.inr ())
  have h := (Semi.box (Sum.inl (β := Unit) ()) 0 1).inter
    ((Semi.lt 0 y).inter (Semi.lt (y ^ N * (x^(N-a) * (1-x)^(N-j))) 1))
  convert h using 1
  ext a
  simp only [subgraph,mem_ofPred,mem_inter_iff,x,y,aeval_X,map_mul,map_pow,map_zero,
    map_one,map_sub,Rat.cast_zero,Rat.cast_one,Function.comp_apply]
  refine and_congr_right fun ht ↦ and_congr_right fun hy ↦ ?_
  have hp := sub_pos.mpr ht.2
  have hx := ht.1
  rw [← pow_lt_pow_iff_left₀ hy.le (pairKernel_pos N _ j ht).le (by omega : N ≠ 0),
    pairKernel_pow ha hu hj hl ht,← one_div,lt_div_iff₀ (by positivity)]

theorem pair_real (ha : 0 < a) (_hu : a < N) (hj : 0 < j) (hl : j < N) :
    IntegrableOn (pairKernel N a j) (Ioo 0 1) volume ∧
    pair N a j = ↑(∫ t in Ioo (0:ℝ) 1, pairKernel N a j t) := by
  have hn : 0 < N := by omega
  let f := fun t : ℝ ↦ (t:ℂ) ^ ((a:ℂ)/(N:ℂ) - 1) * (1-(t:ℂ)) ^ ((j:ℂ)/N - 1)
  have h : 0 < ((a : ℂ) / N).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  have h' : 0 < ((j : ℂ) / N).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  have hi : IntegrableOn f (Ioo 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent h h')).mono_set Ioo_subset_Ioc_self
  have he : EqOn f (fun t ↦ (pairKernel N a j t : ℂ)) (Ioo 0 1) := by
    intro t ht
    change f t = (pairKernel N a j t : ℂ)
    rw [pairKernel,Complex.ofReal_mul,Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_cpow (sub_pos.mpr ht.2).le]
    push_cast; rfl
  constructor
  · exact (Integrable.re (hi.congr_fun he measurableSet_Ioo))
  · rw [pair,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo,← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioo he

theorem pair_mem (ha : 0 < a) (hu : a < N) (hj : 0 < j) (hl : j < N) : pair N a j ∈ periods := by
  obtain ⟨hi,he⟩ := pair_real ha hu hj hl
  rw [he,ofReal_mem]
  exact integral_graph hi (fun t ht ↦ (pairKernel_pos _ _ _ ht).le) (pairKernel_graph ha hu hj hl)

end GammaPeriods.KZ
