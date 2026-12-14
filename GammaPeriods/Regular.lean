import GammaPeriods.FermatLabels
import GammaPeriods.FermatCycle

noncomputable section
namespace GammaPeriods.Fermat.Regular
open Filter Topology
variable {N : ℕ} {x y dx dy t u : ℂ}


/-- Local analytic Nth root with specified value at the centre.
Normalization puts the logarithm near 1, even for negative or nonreal values. -/
theorem branch {f : ℂ → ℂ} {z a : ℂ} (hn : 0 < N)
    (hf : AnalyticAt ℂ f z) (ha : a ≠ 0) (he : a^N = f z) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = a ∧ ∀ᶠ w in 𝓝 z, g w ^ N = f w := by
  have h : f z ≠ 0 := he ▸ pow_ne_zero _ ha
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let q := fun w ↦ f w / f z
  let g := fun w ↦ a * Complex.exp (Complex.log (q w) / N)
  have hq : AnalyticAt ℂ q z := hf.div analyticAt_const h
  have heq : q z = 1 := div_self h
  refine ⟨g,analyticAt_const.mul (((hq.clog (by rw [heq]; exact Complex.one_mem_slitPlane)).div
    analyticAt_const hn').cexp),by simp [g,heq],?_⟩
  filter_upwards [hq.continuousAt.eventually_ne (show q z ≠ 0 by simp [heq])] with w hw
  unfold g
  rw [mul_pow,← Complex.exp_nat_mul,mul_div_cancel₀ _ hn',Complex.exp_log hw,he]
  exact mul_div_cancel₀ _ h

def affine (i : Hol N) (x y dx : ℂ) := x^(i.val.a-1) * dx / y^(N-i.val.b)

def other (i : Hol N) (x y dy : ℂ) := -(y^(i.val.b-1) * dy / x^(N-i.val.a))

def infinity (i : Hol N) (t u : ℂ) := -(t^(N-i.val.a-i.val.b-1) / u^(N-i.val.b))

theorem tangent {X Y : ℂ → ℂ} (hn : 0 < N) (hx : HasDerivAt X dx t) (hy : HasDerivAt Y dy t)
    (h : ∀ᶠ z in 𝓝 t, X z ^ N + Y z ^ N = 1) :
    X t ^ (N-1) * dx = -(Y t ^ (N-1) * dy) := by
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : X^N + Y^N =ᶠ[𝓝 t] fun _ ↦ 1 := h
  have d := (e.hasDerivAt_iff.mp ((hx.pow N).add (hy.pow N))).unique (hasDerivAt_const _ _)
  rw [mul_assoc,mul_assoc,← mul_add] at d
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp d).resolve_left hn')

theorem overlap (i : Hol N) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x^(N-1)*dx = -(y^(N-1)*dy)) :
    affine i x y dx = other i x y dy := by
  have := i.val.la
  have := i.val.lb
  have := i.val.ha
  have := i.val.hb
  unfold affine other
  rw [← neg_div,div_eq_div_iff (pow_ne_zero _ hy) (pow_ne_zero _ hx),
    mul_right_comm,← pow_add,show i.val.a-1+(N-i.val.a) = N-1 by omega,
    neg_mul,mul_right_comm,← pow_add,show i.val.b-1+(N-i.val.b) = N-1 by omega]
  exact h

theorem at_infinity (i : Hol N) (ht : t ≠ 0) (hu : u ≠ 0) :
    affine i t⁻¹ (u/t) (-1/t^2) = infinity i t u := by
  have := i.property
  have := i.val.ha
  have e : t^(N-i.val.b) = t^(i.val.a-1)*t^2*t^(N-i.val.a-i.val.b-1) := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  unfold affine infinity
  rw [inv_pow,div_pow,e]
  field_simp

theorem rotations (i : Hol N) {z w : ℂ} (hw : w^N = 1) :
    affine i (z*x) (w*y) (z*dx) = z^i.val.a * w^i.val.b * affine i x y dx := by
  have := i.val.ha
  have := i.val.lb
  have e : (w^(N-i.val.b))⁻¹ = w^i.val.b :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_add,Nat.sub_add_cancel (by omega),hw])
  unfold affine
  rw [mul_pow,mul_pow,div_eq_mul_inv,mul_inv,e,div_eq_mul_inv,
    show z^i.val.a = z^(i.val.a-1)*z by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  ring

/-- The ordinary x-chart, including points with x = 0. -/
theorem x_chart (i : Hol N) (h : x^N + y^N = 1) (hy : y ≠ 0) :
    ∃ Y : ℂ → ℂ, AnalyticAt ℂ Y x ∧ Y x = y ∧
      (∀ᶠ z in 𝓝 x, z^N + Y z ^ N = 1) ∧
      AnalyticAt ℂ (fun z ↦ affine i z (Y z) 1) x := by
  have hn : 0 < N := lt_trans i.val.ha i.val.la
  obtain ⟨Y,hY,he,hs⟩ := branch (f := fun z ↦ 1-z^N) (z := x) hn
    (analyticAt_const.sub (analyticAt_id.pow N)) hy (by linear_combination h)
  refine ⟨Y,hY,he,?_,( (analyticAt_id.pow _).mul analyticAt_const).div
    (hY.pow _) (pow_ne_zero _ (he ▸ hy))⟩
  filter_upwards [hs] with z hz
  rw [hz,add_sub_cancel]

/-- The y-chart, valid also at y = 0. -/
theorem y_chart (i : Hol N) (h : x^N + y^N = 1) (hx : x ≠ 0) :
    ∃ X : ℂ → ℂ, AnalyticAt ℂ X y ∧ X y = x ∧
      (∀ᶠ z in 𝓝 y, X z ^ N + z^N = 1) ∧
      AnalyticAt ℂ (fun z ↦ other i (X z) z 1) y := by
  obtain ⟨X,hX,he,hs,ha⟩ := x_chart (x := y) (y := x) i (by rwa [add_comm]) hx
  refine ⟨X,hX,he,?_,(( (analyticAt_id.pow _).mul analyticAt_const).div
    (hX.pow _) (pow_ne_zero _ (he ▸ hx))).neg⟩
  filter_upwards [hs] with z hz
  rwa [add_comm]

/-- At each point at infinity the coefficient is analytic, and the
order is exactly N-a-b-1 (not just a lower bound). -/
theorem infinity_chart (i : Hol N) (h : 1+u^N = 0) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ U 0 = u ∧
      (∀ᶠ z in 𝓝 0, 1 + U z ^ N = z^N) ∧
      AnalyticAt ℂ (fun z ↦ infinity i z (U z)) 0 ∧
      analyticOrderAt (fun z ↦ infinity i z (U z)) 0 = ↑(N-i.val.a-i.val.b-1) := by
  have hn : 0 < N := lt_trans i.val.ha i.val.la
  have hu : u ≠ 0 := by
    rintro rfl
    simp [zero_pow hn.ne'] at h
  obtain ⟨U,hU,he,hs⟩ := branch (f := fun z ↦ z^N-1) (z := 0) hn
    ((analyticAt_id.pow N).sub analyticAt_const) hu
    (by rw [zero_pow hn.ne']; linear_combination h)
  let m := N-i.val.a-i.val.b-1
  let f := fun z ↦ -((U z) ^ (N-i.val.b))⁻¹
  have ha : AnalyticAt ℂ f 0 := ((hU.pow _).inv (pow_ne_zero _ (he ▸ hu))).neg
  have h0 : f 0 ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (he ▸ hu)))
  have e : (fun z ↦ infinity i z (U z)) = id ^ m * f := by
    funext z
    simp [infinity,div_eq_mul_inv,m,f]
  refine ⟨U,hU,he,?_,?_⟩
  · filter_upwards [hs] with z hz
    rw [hz,add_sub_cancel]
  · rw [e]
    refine ⟨(analyticAt_id.pow m).mul ha,?_⟩
    rw [analyticOrderAt_mul (analyticAt_id.pow m) ha,ha.analyticOrderAt_eq_zero.mpr h0,
      analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,add_zero,nsmul_one]

theorem nonzero (i : Hol N) :
    ∃ x y : ℂ, x^N + y^N = 1 ∧ y ≠ 0 ∧ affine i x y 1 ≠ 0 := by
  have hn : 0 < N := lt_trans i.val.ha i.val.la
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (1/2 : ℂ) hn
  have h : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    norm_num at hz
  exact ⟨z,z,by rw [hz]; norm_num,h,div_ne_zero
    (mul_ne_zero (pow_ne_zero _ h) one_ne_zero) (pow_ne_zero _ h)⟩

def firstForm {j : ℕ} (hj : 0 < j) (hl : j+1 < N) : Hol N :=
  ⟨⟨1,j,by decide,hj,by omega,by omega,by omega⟩,by dsimp; omega⟩

theorem on_arc {j : ℕ} (hj : 0 < j) (hl : j+1 < N) (a b : ℂ) (s : ℝ) :
    affine (firstForm hj hl) (rotate N a b s).1 (rotate N a b s).2 a = form N j a b s := by
  simp only [affine,firstForm,Nat.sub_self,pow_zero,one_mul,form]
  rw [show (j:ℤ)-N = -((N-j:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,div_eq_mul_inv]

end GammaPeriods.Fermat.Regular
