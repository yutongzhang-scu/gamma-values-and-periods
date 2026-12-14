import GammaPeriods.Regular

noncomputable section
namespace GammaPeriods.Fermat
open Regular Matrix Filter Topology
variable {N : ℕ} [Fact (2 < N)] {ζ : ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]


/-- An ordinary chart domain and the coordinate of the form on it. -/
abbrev Ordinary (N : ℕ) := {z : ℂ × ℂ // z.1^N + z.2^N = 1 ∧ z.2 ≠ 0}

def coefficient (i : Hol N) (z : Ordinary N) : ℂ := affine i z.val.1 z.val.2 1

def pullForm {a b : ℂ} (ha : a^N = 1) (hb : b^N = 1)
    (f : Ordinary N → ℂ) (z : Ordinary N) : ℂ :=
  a * f ⟨(a*z.val.1,b*z.val.2), by
    have h : b ≠ 0 := by
      intro h'
      rw [h',zero_pow (by have := Fact.out (p := 2 < N); omega)] at hb
      exact zero_ne_one hb
    exact ⟨by simpa only [mul_pow,ha,hb,one_mul] using z.property.1,mul_ne_zero h z.property.2⟩⟩

omit [Fact (2 < N)] in
theorem coefficient_ne (i : Hol N) : coefficient i ≠ 0 := by
  obtain ⟨x,y,h,hy,he⟩ := Regular.nonzero i
  exact fun e ↦ he (congrFun e ⟨(x,y),h,hy⟩)

theorem coefficient_action {a b : ℂ} (ha : a^N = 1) (hb : b^N = 1) (i : Hol N) :
    pullForm ha hb (coefficient i) = (a^i.val.a * b^i.val.b) • coefficient i := by
  funext z
  have h := rotations (x := z.val.1) (y := z.val.2) (dx := 1) (z := a) i hb
  rw [mul_one] at h
  simp only [pullForm,coefficient,Pi.smul_apply,smul_eq_mul]
  rw [← h]
  simp only [affine,mul_one]
  ring


/-- The coefficient on y ≠ 0 extends as a holomorphic differential to
the three chart types of the projective Fermat curve. -/
structure Extends (f : Ordinary N → ℂ) : Prop where
  ordinary : ∀ z : Ordinary N, ∃ Y g : ℂ → ℂ,
    AnalyticAt ℂ Y z.val.1 ∧ Y z.val.1 = z.val.2 ∧ AnalyticAt ℂ g z.val.1 ∧
    ∀ᶠ t in 𝓝 z.val.1, ∃ h : t^N + (Y t)^N = 1 ∧ Y t ≠ 0, g t = f ⟨(t,Y t),h⟩
  branch : ∀ x : ℂ, x^N = 1 → ∃ X g : ℂ → ℂ,
    AnalyticAt ℂ X 0 ∧ X 0 = x ∧ AnalyticAt ℂ g 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℂ), ∃ h : (X t)^N+t^N = 1,
      ∀ ht : t ≠ 0, g t = deriv X t * f ⟨(X t,t),h,ht⟩
  infinity : ∀ u : ℂ, 1+u^N = 0 → ∃ U g : ℂ → ℂ,
    AnalyticAt ℂ U 0 ∧ U 0 = u ∧ AnalyticAt ℂ g 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℂ), 1 + (U t)^N = t^N ∧ (t ≠ 0 →
      ∃ h : (t⁻¹)^N + (U t / t)^N = 1 ∧ U t / t ≠ 0,
        g t = deriv (fun w : ℂ ↦ w⁻¹) t * f ⟨(t⁻¹,U t / t),h⟩)

omit [Fact (2 < N)] in
theorem extends_coefficient (i : Hol N) : Extends (coefficient i) := by
  have hn : 0 < N := i.val.ha.trans i.val.la
  constructor
  · intro z
    obtain ⟨Y,ha,he,hc,hg⟩ := x_chart i z.property.1 z.property.2
    refine ⟨Y,_,ha,he,hg,?_⟩
    filter_upwards [hc,ha.continuousAt.eventually_ne (he ▸ z.property.2)] with t ht hY
    exact ⟨⟨ht,hY⟩,rfl⟩
  · intro x hx
    have nx : x ≠ 0 := by rintro rfl; simp [zero_pow hn.ne'] at hx
    obtain ⟨X,ha,he,hc,hg⟩ := y_chart (y := 0) i (by rw [hx,zero_pow hn.ne',add_zero]) nx
    refine ⟨X,_,ha,he,hg,?_⟩
    filter_upwards [eventually_eventually_nhds.mpr hc,ha.continuousAt.eventually_ne (he ▸ nx),
      ha.eventually_analyticAt] with t ht hX hd
    refine ⟨ht.self_of_nhds,fun nt ↦ ?_⟩
    have e := tangent hn hd.differentiableAt.hasDerivAt (hasDerivAt_id' t) ht
    rw [← overlap i hX nt e]
    simp only [affine,coefficient,mul_one,mul_div_assoc']
    ring
  · intro u hu
    have nu : u ≠ 0 := by rintro rfl; simp [zero_pow hn.ne'] at hu
    obtain ⟨U,ha,he,hc,hg,_⟩ := infinity_chart i hu
    refine ⟨U,_,ha,he,hg,?_⟩
    filter_upwards [hc,ha.continuousAt.eventually_ne (he ▸ nu)] with t ht hU
    refine ⟨ht,fun nt ↦ ⟨⟨?_,div_ne_zero hU nt⟩,?_⟩⟩
    · rw [inv_pow,div_pow,← one_div,← add_div,ht,div_self (pow_ne_zero _ nt)]
    · rw [← at_infinity i nt hU,(hasDerivAt_inv nt).deriv]
      simp only [affine,coefficient,mul_one]
      ring

/-- The Hodge injection, restricted to differentials on the ordinary
chart. Its domain contains the regular forms. Pullback commutes with
the injection. -/
structure HodgeMap (N : ℕ) [Fact (2 < N)] (ζ : ℂ) (V : Type)
    [AddCommGroup V] [Module ℂ V] where
  root : IsPrimitiveRoot ζ N
  X : Module.End ℂ V
  Y : Module.End ℂ V
  c : V → V
  conjugate : ∀ x ≠ 0, c x ≠ 0
  anti : ∀ (z : ℂ) x, c (z • x) = starRingEnd ℂ z • c x
  cx : ∀ x, X (c x) = c (X x)
  cy : ∀ x, Y (c x) = c (Y x)
  W : Submodule ℂ (Ordinary N → ℂ)
  into : W →ₗ[ℂ] V
  injective : Function.Injective into
  charts : ∀ f, Extends f → f ∈ W
  naturalX : ∀ f : W, ∀ h : pullForm root.pow_eq_one (one_pow N) f.val ∈ W,
    X (into f) = into ⟨_,h⟩
  naturalY : ∀ f : W, ∀ h : pullForm (one_pow N) root.pow_eq_one f.val ∈ W,
    Y (into f) = into ⟨_,h⟩
  dim : Module.finrank ℂ V = 2*((N-1)*(N-2)/2)

namespace HodgeMap
variable (D : HodgeMap N ζ V)

theorem regular (i : Hol N) : coefficient i ∈ D.W := D.charts _ (extends_coefficient i)

def form (i : Hol N) := D.into ⟨_,D.regular i⟩

def hol : Holomorphic N ζ V where
  X := D.X
  Y := D.Y
  v := D.form
  c := D.c
  nonzero i := fun h ↦ coefficient_ne i (congrArg Subtype.val (D.injective (h.trans (map_zero _).symm)))
  conjugate := D.conjugate
  anti := D.anti
  cx := D.cx
  cy := D.cy
  hx i := by
    have h : pullForm D.root.pow_eq_one (one_pow N) (coefficient i) ∈ D.W := by
      rw [coefficient_action,one_pow,mul_one]
      exact D.W.smul_mem _ (D.regular i)
    rw [form,D.naturalX _ h,← map_smul]
    exact congrArg D.into (Subtype.ext (by simpa only [Submodule.coe_smul_of_tower,one_pow,mul_one] using coefficient_action D.root.pow_eq_one (one_pow N) i))
  hy i := by
    have h : pullForm (one_pow N) D.root.pow_eq_one (coefficient i) ∈ D.W := by
      rw [coefficient_action,one_pow,one_mul]
      exact D.W.smul_mem _ (D.regular i)
    rw [form,D.naturalY _ h,← map_smul]
    exact congrArg D.into (Subtype.ext (by simpa only [Submodule.coe_smul_of_tower,one_pow,one_mul] using coefficient_action (one_pow N) D.root.pow_eq_one i))
  dim := D.dim

end HodgeMap

namespace HodgeMap
variable (D : HodgeMap N ζ V)

def diagonal : Diagonal N ζ V := D.hol.diagonal D.root

def firstIndex (L : Submodule ℂ V) : ℤ := by
  classical
  exact if L ≤ Submodule.span ℂ (Set.range D.form) then 1 else 0

theorem indices (i : Label N) : D.firstIndex (Submodule.span ℂ {D.diagonal.B i}) = i.first := by
  classical
  let s := {i : Label N | i.a + i.b < N}
  have e (j : Hol N) : D.diagonal.B j.val = D.form j := by
    simp only [diagonal,Holomorphic.diagonal,Diagonal.fromGenus,Module.Basis.mk_apply]
    rw [extend,dite_eq_left j.property]
    rfl
  have h : Set.range D.form ⊆ D.diagonal.B '' s := by
    rintro _ ⟨j,rfl⟩
    exact ⟨_,j.property,e j⟩
  unfold firstIndex Label.first
  rw [Submodule.span_singleton_le_iff_mem]
  by_cases hi : i.a + i.b < N
  · rw [ite_eq_left hi,ite_eq_left]
    exact Submodule.subset_span ⟨⟨_,hi⟩,(e _).symm⟩
  · rw [ite_eq_right hi,ite_eq_right]
    exact fun hm ↦ D.diagonal.B.linearIndependent.notMem_span_image (s := s) hi
      (Submodule.span_mono h hm)

end HodgeMap

end GammaPeriods.Fermat
