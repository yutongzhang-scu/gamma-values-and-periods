import GammaPeriods.Integrals
import GammaPeriods.GammaDegree

noncomputable section
namespace GammaPeriods.KZ
open MeasureTheory Set MvPolynomial
variable {I J : Type}

open Filter Topology

theorem cuts {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ a : ℚ, (a : ℝ) < x ∧ Semi {t : Unit → ℝ | t () ∈ Ioo (a : ℝ) x} := by
  let p := minpoly ℚ x
  let q := p.map (algebraMap ℚ ℝ)
  have hz : q.eval x = 0 := by
    rw [show q = _ from rfl, Polynomial.eval_map]
    exact minpoly.aeval ℚ x
  have hs : IsCoprime q (Polynomial.derivative q) :=
    (minpoly.irreducible hx.isIntegral).separable.map
  let f := fun t ↦ q.eval t
  have hn : deriv f x ≠ 0 := by
    rw [(q.hasDerivAt x).deriv]
    exact (hs.map (Polynomial.evalRingHom x)).ne_zero_or_ne_zero.resolve_left (not_not.mpr hz)
  let P := Polynomial.aeval (X () : MvPolynomial Unit ℚ) p
  have he (t : Unit → ℝ) : aeval t P = f (t ()) := by
    rw [show P = _ from rfl,← Polynomial.aeval_algHom_apply,aeval_X]
    exact (Polynomial.eval_map _ _).symm
  obtain ⟨s,h,hh⟩ : ∃ s : Set (Unit → ℝ), Semi s ∧
      ∀ᶠ z : ℝ in 𝓝 x, ∀ t : Unit → ℝ, t () = z → (t ∈ s ↔ z < x) := by
    rcases lt_or_gt_of_ne hn with h|h
    · refine ⟨_,Semi.lt 0 P,?_⟩
      filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_neg h hz] with z e
      intro t ht
      simp only [he,ht,map_zero,← sign_eq_one_iff,e]
      rw [sign_eq_one_iff,sub_pos]
    · refine ⟨_,Semi.lt P 0,?_⟩
      filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos h hz] with z e
      intro t ht
      simp only [he,ht,map_zero,← sign_eq_neg_one_iff,e]
      rw [sign_eq_neg_one_iff,sub_neg]
  obtain ⟨l,u,⟨hl,hu⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  obtain ⟨a,ha,hx'⟩ := exists_rat_btwn hl
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hu
  refine ⟨a,hx',?_⟩
  convert (Semi.box () a b).inter h using 1
  ext t
  simp only [mem_ofPred,mem_Ioo,mem_inter_iff]
  constructor
  · rintro ⟨r,w⟩
    exact ⟨⟨r,w.trans hb⟩,(sub ⟨ha.trans r,w.trans hu⟩ t rfl).mpr w⟩
  · rintro ⟨⟨r,w⟩,z⟩
    exact ⟨r,(sub ⟨ha.trans r,w.trans hb'⟩ t rfl).mp z⟩

theorem RealPeriod.of_alg {x : ℝ} (hx : IsAlgebraic ℚ x) : RealPeriod x := by
  obtain ⟨a,ha,h⟩ := cuts hx
  suffices RealPeriod (x-a) by simpa using this.add (rat a)
  have hv : volume {t : Unit → ℝ | t () ∈ Ioo (a : ℝ) x} = ENNReal.ofReal (x-a) :=
    ((volume_preserving_piUnique (fun _ : Unit ↦ ℝ)).measure_preimage
      (measurableSet_Ioo (a := (a : ℝ)) (b := x)).nullMeasurableSet).trans Real.volume_Ioo
  refine ⟨_,inferInstance,_,1,1,h,fun _ _ ↦ by simp,?_,?_⟩
  · simp only [map_one,div_one]
    exact integrableOn_const (by rw [hv]; finiteness)
  · simp only [map_one,div_one,setIntegral_const,smul_eq_mul,mul_one,Measure.real_def,hv,ENNReal.toReal_ofReal (sub_nonneg.mpr ha.le)]

end GammaPeriods.KZ

noncomputable section
namespace GammaPeriods.KZ
open MeasureTheory Set MvPolynomial
variable {I J : Type}

def IsPeriod (z : ℂ) : Prop := RealPeriod z.re ∧ RealPeriod z.im

theorem algebraic_period {z : ℂ} (h : IsAlgebraic ℚ z) : IsPeriod z := by
  have hc : IsAlgebraic ℚ (starRingEnd ℂ z) :=
    IsAlgebraic.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ) h
  have ht : IsAlgebraic ℚ (2:ℂ) := by
    simpa using isAlgebraic_algebraMap (A := ℂ) (2:ℚ)
  have cast (x : ℝ) : IsAlgebraic ℚ (x:ℂ) → RealPeriod x := fun hx ↦
    RealPeriod.of_alg ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)
      Complex.ofReal_injective).mp hx)
  constructor
  · apply cast
    rw [Complex.re_eq_add_conj]
    rw [← mem_algebraicClosure_iff]
    exact (algebraicClosure ℚ ℂ).div_mem (mem_algebraicClosure_iff.mpr (h.add hc)) (mem_algebraicClosure_iff.mpr ht)
  · apply cast
    rw [Complex.im_eq_sub_conj]
    rw [← mem_algebraicClosure_iff]
    exact (algebraicClosure ℚ ℂ).div_mem (mem_algebraicClosure_iff.mpr (h.sub hc))
      (mem_algebraicClosure_iff.mpr (ht.mul (Complex.isIntegral_I ℚ).isAlgebraic))

/-- The actual Kontsevich–Zagier ring, defined by absolute convergence of
rational integrals over finite-dimensional rational semialgebraic domains. -/
def periods : Subalgebra k ℂ where
  carrier := {z | IsPeriod z}
  algebraMap_mem' a := algebraic_period (mem_algebraicClosure_iff.mp a.property)
  zero_mem' := algebraic_period isAlgebraic_zero
  one_mem' := algebraic_period isAlgebraic_one
  add_mem' := fun hx hy ↦ ⟨hx.1.add hy.1,hx.2.add hy.2⟩
  mul_mem' := fun hx hy ↦
    ⟨(hx.1.mul hy.1).sub (hx.2.mul hy.2),(hx.1.mul hy.2).add (hx.2.mul hy.1)⟩

theorem mem_periods {z : ℂ} : z ∈ periods ↔ RealPeriod z.re ∧ RealPeriod z.im := Iff.rfl

theorem ofReal_mem {x : ℝ} : (x:ℂ) ∈ periods ↔ RealPeriod x := by
  rw [mem_periods,Complex.ofReal_re,Complex.ofReal_im]
  exact and_iff_left (by simpa using RealPeriod.rat 0)

end GammaPeriods.KZ

noncomputable section
namespace GammaPeriods.KZ
open MeasureTheory Set MvPolynomial
variable {I J : Type}

theorem pi_mem : (↑Real.pi : ℂ) ∈ periods := by
  let f := fun t : ℝ ↦ 1 / (1+t^2)
  let u := MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)
  have h := volume_preserving_piUnique (fun _ : Unit ↦ ℝ)
  have e : RealPeriod (∫ x in Ioo (0:ℝ) 1, f x) := by
    have hs : Semi (u ⁻¹' Ioo 0 1) := by
      change Semi {x : Unit → ℝ | x () ∈ Ioo 0 1}; simpa using (Semi.box () 0 1)
    refine ⟨_,inferInstance,_,1,1+X () ^ 2,hs,fun t _ ↦ ?_,?_,?_⟩
    · rw [map_add,map_one,map_pow,aeval_X]; positivity
    · simp only [map_one,map_add,map_pow,aeval_X]
      apply (h.integrableOn_comp_preimage u.measurableEmbedding (f := f)).mpr
      have hc : Continuous f := by unfold f; fun_prop (disch := intro; positivity)
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · simp only [map_one,map_add,map_pow,aeval_X]
      exact (h.setIntegral_preimage_emb u.measurableEmbedding f _).symm
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one] at e
  unfold f at e
  rw [integral_one_div_one_add_sq,Real.arctan_zero,sub_zero,Real.arctan_one] at e
  rw [ofReal_mem]
  convert e.mul (RealPeriod.rat 4) using 1
  norm_num

theorem Vol.period {x : ℝ} (h : Vol x) : RealPeriod x := by
  obtain ⟨I,fi,s,hs,hf,rfl⟩ := h
  refine ⟨_,inferInstance,_,1,1,hs,fun _ _ ↦ by simp,?_,?_⟩
  · simp only [map_one,div_one]; exact integrableOn_const hf
  · simp

theorem integral_graph {f : ℝ → ℝ} (h : IntegrableOn f (Ioo 0 1) volume)
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ f t)
    (hs : Semi (subgraph {x : Unit → ℝ | x () ∈ Ioo 0 1} (fun t ↦ f (t ())))) :
    RealPeriod (∫ t in Ioo (0:ℝ) 1, f t) := by
  let u := MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ)
  have e := volume_preserving_piUnique (fun _ : Unit ↦ ℝ)
  rw [← e.setIntegral_preimage_emb u.measurableEmbedding]
  have hb : Semi (u ⁻¹' Ioo 0 1) := by change Semi {x : Unit → ℝ | x () ∈ Ioo 0 1}; simpa using (Semi.box () 0 1)
  have hi := (e.integrableOn_comp_preimage u.measurableEmbedding).mpr h
  convert (vol_under hb hi hs).period using 1
  exact setIntegral_congr_fun hb.measurable (fun t ht ↦ (max_eq_left (hf _ ht)).symm)

end GammaPeriods.KZ

noncomputable section
namespace GammaPeriods.KZ
open MeasureTheory Set MvPolynomial
variable {I J : Type}

variable {N j : ℕ}

def kernel (N j : ℕ) (t : ℝ) :=
  t ^ (1/(N:ℝ) - 1) * (1-t) ^ ((j:ℝ)/N - 1)

theorem kernel_pos (N j : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < kernel N j t :=
  mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)

theorem kernel_pow (hj : 0 < j) (hl : j < N) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    kernel N j t ^ N = (t ^ (N-1) * (1-t)^(N-j))⁻¹ := by
  have h := hj.trans hl
  have hn : (N:ℝ) ≠ 0 := by positivity
  have e (a : ℕ) (ha : a ≤ N) : ((a:ℝ)/N - 1) * N = -((N-a:ℕ) : ℝ) := by
    rw [Nat.cast_sub ha]; field_simp; ring
  have e' := e 1 (by omega)
  rw [Nat.cast_one] at e'
  have hp := (sub_pos.mpr ht.2).le
  rw [kernel,mul_pow,← Real.rpow_mul_natCast ht.1.le,← Real.rpow_mul_natCast hp,
    e',e j hl.le,Real.rpow_neg ht.1.le,Real.rpow_neg hp,Real.rpow_natCast,
    Real.rpow_natCast,mul_inv]

theorem kernel_graph (hj : 0 < j) (hl : j < N) :
    Semi (subgraph {x : Unit → ℝ | x () ∈ Ioo 0 1} (fun t ↦ kernel N j (t ()))) := by
  let x : MvPolynomial (Unit ⊕ Unit) ℚ := X (.inl ())
  let y : MvPolynomial (Unit ⊕ Unit) ℚ := X (.inr ())
  have h := (Semi.box (Sum.inl (β := Unit) ()) 0 1).inter
    ((Semi.lt 0 y).inter (Semi.lt (y ^ N * (x^(N-1) * (1-x)^(N-j))) 1))
  convert h using 1
  ext a
  simp only [subgraph,mem_ofPred,mem_inter_iff,x,y,aeval_X,map_mul,map_pow,map_zero,
    map_one,map_sub,Rat.cast_zero,Rat.cast_one,Function.comp_apply]
  refine and_congr_right fun ht ↦ and_congr_right fun hy ↦ ?_
  have hp := sub_pos.mpr ht.2
  have hx := ht.1
  rw [← pow_lt_pow_iff_left₀ hy.le (kernel_pos N j ht).le (by omega : N ≠ 0),
    kernel_pow hj hl ht,← one_div,lt_div_iff₀ (by positivity)]

theorem beta_real (hj : 0 < j) (hl : j < N) :
    IntegrableOn (kernel N j) (Ioo 0 1) volume ∧
    beta N j = ↑(∫ t in Ioo (0:ℝ) 1, kernel N j t) := by
  have hn : 0 < N := by omega
  let f := fun t : ℝ ↦ (t:ℂ) ^ (1/(N:ℂ) - 1) * (1-(t:ℂ)) ^ ((j:ℂ)/N - 1)
  have h : 0 < ((1 : ℂ) / N).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  have h' : 0 < ((j : ℂ) / N).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  have hi : IntegrableOn f (Ioo 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent h h')).mono_set Ioo_subset_Ioc_self
  have he : EqOn f (fun t ↦ (kernel N j t : ℂ)) (Ioo 0 1) := by
    intro t ht
    change f t = (kernel N j t : ℂ)
    rw [kernel,Complex.ofReal_mul,Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_cpow (sub_pos.mpr ht.2).le]
    push_cast; rfl
  constructor
  · exact (Integrable.re (hi.congr_fun he measurableSet_Ioo))
  · rw [beta,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo,← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioo he

theorem beta_mem (hj : 0 < j) (hl : j < N) : beta N j ∈ periods := by
  obtain ⟨hi,he⟩ := beta_real hj hl
  rw [he,ofReal_mem]
  exact integral_graph hi (fun t ht ↦ (kernel_pos _ _ ht).le) (kernel_graph hj hl)

theorem beta_periods (N : ℕ) : BetaPeriods periods N :=
  ⟨pi_mem,fun _ hj hl ↦ beta_mem hj (by omega)⟩

theorem power_period (hn : 2 ≤ N) : gamma N 1 ^ N ∈ periods :=
  (beta_periods N).gamma_pow_mem hn

end GammaPeriods.KZ
