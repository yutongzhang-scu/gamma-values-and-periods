import GammaPeriods.FermatArc

noncomputable section
namespace GammaPeriods.Fermat
open KZ MeasureTheory Set
variable {N j : ℕ}

variable {a b ζ : ℂ}

def rotate (N : ℕ) (a b : ℂ) (x : ℝ) : ℂ × ℂ :=
  (a * x, b * ordinate N x)

theorem rotate_continuous (N : ℕ) (a b : ℂ) : Continuous (rotate N a b) := by
  have ho : Continuous (ordinate N) :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ (N:ℝ)⁻¹)).comp
      (continuous_const.sub (continuous_id.pow N))
  unfold rotate
  fun_prop

theorem rotate_curve (hn : 0 < N) (ha : a^N = 1) (hb : b^N = 1)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (rotate N a b x).1 ^ N + (rotate N a b x).2 ^ N = 1 := by
  simp only [rotate,mul_pow,ha,hb,one_mul]
  exact_mod_cast on_curve hn hx

def form (N j : ℕ) (a b : ℂ) (x : ℝ) :=
  a * (rotate N a b x).2 ^ ((j:ℤ)-N)

theorem pullback (hn : 0 < N) (hb : b^N = 1) (a : ℂ) (x : ℝ) :
    form N j a b x = (a * b^j) * (density N j x : ℂ) := by
  have h : b ≠ 0 := by
    rintro rfl
    simp [zero_pow hn.ne'] at hb
  simp only [form,rotate,mul_zpow,density,Complex.ofReal_zpow]
  rw [zpow_sub₀ h,zpow_natCast,zpow_natCast,hb,div_one,mul_assoc]

theorem rotated_arc (hj : 0 < j) (hl : j < N) (hb : b^N = 1) (a : ℂ) :
    IntegrableOn (form N j a b) (Ioo 0 1) volume ∧
    (∫ x in Ioo (0:ℝ) 1, form N j a b x) = a * b^j * (beta N j / N) := by
  obtain ⟨hi,he⟩ := arc hj hl
  rw [show form N j a b = _ from funext (pullback (j := j) (hj.trans hl) hb a)]
  refine ⟨(Integrable.ofReal hi).const_mul _, ?_⟩
  rw [integral_const_mul,integral_complex_ofReal,he]

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open KZ MeasureTheory Set
variable {N j : ℕ}

open scoped Topology
variable {a b ζ : ℂ}

/-- Affine complex Fermat curve. -/
def Curve (N : ℕ) := {p : ℂ × ℂ // p.1 ^ N + p.2 ^ N = 1}
instance : TopologicalSpace (Curve N) := inferInstanceAs (TopologicalSpace (Subtype _))

abbrev Simplex (N : ℕ) := C(unitInterval, Curve N)
abbrev Chain (N : ℕ) := Simplex N →₀ ℤ
abbrev Points (N : ℕ) := Curve N →₀ ℤ

def simplex (hn : 0 < N) (ha : a ^ N = 1) (hb : b ^ N = 1) : Simplex N :=
  ⟨fun x ↦ ⟨rotate N a b x,rotate_curve hn ha hb x.property⟩,
    ((rotate_continuous _ _ _).comp continuous_subtype_val).subtype_mk _⟩

def boundary (N : ℕ) : Chain N →ₗ[ℤ] Points N :=
  Finsupp.linearCombination ℤ (fun σ ↦ Finsupp.single (σ 1) 1 - Finsupp.single (σ 0) 1)

def integrand (j : ℕ) (σ : Simplex N) (x : ℝ) : ℂ :=
  deriv (IccExtend zero_le_one (fun u ↦ (σ u).val.1)) x *
    (IccExtend zero_le_one (fun u ↦ (σ u).val.2) x) ^ ((j:ℤ)-N)

def evaluate (N j : ℕ) : Chain N →ₗ[ℤ] ℂ :=
  Finsupp.linearCombination ℤ (fun σ ↦ ∫ x in Ioo (0:ℝ) 1, integrand j σ x)

theorem simplex_eq (hn : 0 < N) (ha : a ^ N = 1) (hb : b ^ N = 1) :
    EqOn (integrand j (simplex hn ha hb)) (form N j a b) (Ioo 0 1) := by
  intro x hx
  have he : IccExtend zero_le_one (fun u ↦ ((simplex hn ha hb) u).val.1) =ᶠ[𝓝 x]
      fun t : ℝ ↦ a * (t:ℂ) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [IccExtend_of_mem zero_le_one _ (Ioo_subset_Icc_self ht)]
    rfl
  have hd : HasDerivAt (fun t : ℝ ↦ a * (t:ℂ)) a x := by
    simpa using (hasDerivAt_id' x).ofReal_comp.const_mul a
  rw [integrand,he.deriv_eq,hd.deriv,IccExtend_of_mem zero_le_one _ (Ioo_subset_Icc_self hx)]
  rfl

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open KZ MeasureTheory Set
variable {N j : ℕ}

variable {a b ζ : ℂ}

def edge (hn : 0 < N) (ha : a ^ N = 1) (hb : b ^ N = 1) : Chain N :=
  Finsupp.single (simplex hn ha hb) 1

theorem edge_integral (hj : 0 < j) (hl : j < N) (ha : a ^ N = 1) (hb : b ^ N = 1) :
    evaluate N j (edge (hj.trans hl) ha hb) = a * b ^ j * (beta N j / N) := by
  rw [edge,evaluate,Finsupp.linearCombination_single,one_smul]
  exact (setIntegral_congr_fun measurableSet_Ioo (simplex_eq (hj.trans hl) ha hb)).trans
    (rotated_arc hj hl hb a).2

def cycle (hn : 0 < N) (hz : ζ^N = 1) : Chain N :=
  edge hn (one_pow N : (1:ℂ)^N = 1) (one_pow N : (1:ℂ)^N = 1) -
  edge hn hz (one_pow N : (1:ℂ)^N = 1) -
  edge hn (one_pow N : (1:ℂ)^N = 1) hz + edge hn hz hz

theorem cycle_closed (hn : 0 < N) (hz : ζ^N = 1) : boundary N (cycle hn hz) = 0 := by
  have h₀ {a b : ℂ} (ha : a ^ N = 1) (hb : b ^ N = 1) :
      simplex hn ha hb 0 = simplex hn (one_pow N : (1:ℂ)^N = 1) hb 0 := by
    apply Subtype.ext
    change rotate N a b 0 = rotate N 1 b 0
    simp [rotate]
  have h₁ {a b : ℂ} (ha : a ^ N = 1) (hb : b ^ N = 1) :
      simplex hn ha hb 1 = simplex hn ha (one_pow N : (1:ℂ)^N = 1) 1 := by
    apply Subtype.ext
    change rotate N a b 1 = rotate N a 1 1
    simp [rotate,(endpoints hn).2]
  simp only [cycle,edge,boundary,map_add,map_sub,Finsupp.linearCombination_single,
    one_smul,h₀,h₁]
  abel

theorem cycle_period (hj : 0 < j) (hl : j < N) (hz : IsPrimitiveRoot ζ N) :
    evaluate N j (cycle (hj.trans hl) hz.pow_eq_one) =
      (1-ζ) * (1-ζ^j) * beta N j / N ∧
    evaluate N j (cycle (hj.trans hl) hz.pow_eq_one) ≠ 0 := by
  have hn := hj.trans hl
  have he : evaluate N j (cycle hn hz.pow_eq_one) = (1-ζ) * (1-ζ^j) * beta N j / N := by
    simp only [cycle,map_add,map_sub,edge_integral hj hl,one_pow]
    ring
  refine ⟨he,he.symm ▸ ?_⟩
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hz.ne_one (by omega)).symm)
    (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hj.ne' hl).symm)) (beta_ne hn hj))
    (by exact_mod_cast hn.ne')

end GammaPeriods.Fermat
