import GammaPeriods.Differentials
import GammaPeriods.Cyclotomic

noncomputable section
namespace GammaPeriods.Fermat
open Regular Matrix MeasureTheory Set
variable {N : ℕ} [NeZero N] [Fact (2 < N)] {ζ : ℂ}
  {J : Type} [Fintype J] {j : ℕ}


/-- Chains on which the ordinary chart computes integrals off the endpoints. -/
def Admissible (z : Chain N) : Prop :=
  ∀ σ ∈ z.support, ∃ a b : ℂ, ∃ (ha : a^N = 1) (hb : b^N = 1),
    σ = simplex (NeZero.pos N) ha hb

def ordinaryForm (f : Ordinary N → ℂ) (σ : Simplex N) (x : ℝ) : ℂ :=
  let p := IccExtend zero_le_one σ x
  if h : p.val.2 ≠ 0 then
    deriv (IccExtend zero_le_one (fun u ↦ (σ u).val.1)) x * f ⟨p.val,p.property,h⟩
  else 0

def integrate (f : Ordinary N → ℂ) : Chain N →ₗ[ℤ] ℂ :=
  Finsupp.linearCombination ℤ (fun σ ↦ ∫ x in Ioo (0:ℝ) 1, ordinaryForm f σ x)

omit [Fact (2 < N)] in
theorem ordinary_eq {a b : ℂ} (ha : a^N = 1) (hb : b^N = 1)
    (hj : 0 < j) (hl : j+1 < N) :
    EqOn (ordinaryForm (coefficient (firstForm hj hl)) (simplex (NeZero.pos N) ha hb))
      (integrand j (simplex (NeZero.pos N) ha hb)) (Ioo 0 1) := by
  intro x hx
  have hn := NeZero.pos N
  have hy : 0 < ordinate N x :=
    Real.rpow_pos_of_pos (sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 hn.ne')) _
  have h : (simplex hn ha hb ⟨x,Ioo_subset_Icc_self hx⟩).val.2 ≠ 0 :=
    mul_ne_zero (fun hb0 ↦ by simp [hb0,zero_pow hn.ne'] at hb)
      (Complex.ofReal_ne_zero.mpr hy.ne')
  simp only [ordinaryForm,integrand,IccExtend_of_mem zero_le_one _ (Ioo_subset_Icc_self hx),
    dite_eq_left h,coefficient,affine,firstForm,Nat.sub_self,pow_zero,mul_one]
  rw [show (j:ℤ)-N = -((N-j:ℕ):ℤ) by omega,_root_.zpow_neg,zpow_natCast,one_div]

omit [Fact (2 < N)] in
theorem integrate_eq (hj : 0 < j) (hl : j+1 < N) (z : Chain N) (hs : Admissible z) :
    integrate (coefficient (firstForm hj hl)) z = evaluate N j z := by
  rw [integrate,evaluate,Finsupp.linearCombination_apply,Finsupp.linearCombination_apply]
  apply Finsupp.sum_congr
  intro σ h
  obtain ⟨a,b,ha,hb,rfl⟩ := hs σ h
  rw [setIntegral_congr_fun measurableSet_Ioo (ordinary_eq ha hb hj hl)]

/-- Integration in a rational Betti basis, restricted to the smooth
locus of the affine chart. Each cycle supplies a single functional
valid for all regular forms. -/
structure CurveH1 (N : ℕ) [NeZero N] [Fact (2 < N)] (ζ : ℂ) where
  n : ℕ
  D : HodgeMap N ζ (Fin n → ℂ)
  pairing : ∀ z : Chain N, boundary N z = 0 → Admissible z →
    ∃ r : Fin n → ℚ, ∀ f : D.W, ∑ i, (r i : ℂ) * D.into f i = integrate f.val z

namespace CurveH1
variable (B : CurveH1 N ζ)

theorem integrals (z : Chain N) (hz : boundary N z = 0) (hs : Admissible z) :
    ∃ r : Fin B.n → ℚ, ∀ j, ∀ (hj : 0 < j) (hl : j+1 < N),
      ∑ i, (r i : ℂ) * B.D.form (firstForm hj hl) i = evaluate N j z := by
  obtain ⟨r,hr⟩ := B.pairing z hz hs
  refine ⟨r,fun a ha h ↦ ?_⟩
  rw [HodgeMap.form,hr]
  exact integrate_eq ha h _ hs

theorem period (hj : 0 < j) (hl : j+1 < N) :
    ∃ r : Fin B.n → ℚ,
      ∑ i, (r i : ℂ) * B.D.form (firstForm hj hl) i =
        (1-ζ)*(1-ζ^j)*beta N j / N := by
  obtain ⟨r,h⟩ := B.integrals _ (cycle_closed (NeZero.pos N) B.D.root.pow_eq_one)
    (Cyclotomic.cycle_support _ _)
  exact ⟨r,(h _ hj hl).trans (cycle_period hj (by omega) B.D.root).1⟩

end CurveH1

end GammaPeriods.Fermat
