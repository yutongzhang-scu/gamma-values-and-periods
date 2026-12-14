import GammaPeriods.Carry
import GammaPeriods.Clearing

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

/-- Scalar formulation of the external rank-one CM inputs.
The relation is between the comparison scalar and its first Hodge indices.
Scalars may be multiplied by elements of kˣ by changing bases. -/
structure Lines (N : ℕ) where
  line : ℂ → (U N → ℚ) → Prop
  scalar : ∀ b : k, b ≠ 0 → line (algebraMap k ℂ b) 0
  tensor : ∀ {x y v w}, line x v → line y w → line (x*y) (v+w)
  dual : ∀ {x v}, line x v → line x⁻¹ (-v)
  tate : line (↑Real.pi) 1
  fermat : ∀ j : ℕ, 0 < j → j+1 < N → line (beta N j) (betaWeight N j)
  hodge : ∀ {x}, line x 0 → IsAlgebraic k x

namespace Lines
variable (L : Lines N) {x y : ℂ} {v w : U N → ℚ}

theorem div (hx : L.line x v) (hy : L.line y w) : L.line (x/y) (v-w) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact L.tensor hx (L.dual hy)

theorem one : L.line 1 0 := by simpa using L.scalar 1 one_ne_zero

theorem pow (hx : L.line x v) (n : ℕ) : L.line (x^n) (n • v) := by
  induction n with
  | zero => simpa using L.one
  | succ n ih => rw [pow_succ,succ_nsmul]; exact L.tensor ih hx

theorem zpow (hx : L.line x v) (n : ℤ) : L.line (x^n) (n • v) := by
  cases n with
  | ofNat n => simpa using L.pow hx n
  | negSucc n => rw [show Int.negSucc n = -↑(n+1 : ℕ) from rfl,zpow_neg,neg_smul,natCast_zsmul,zpow_natCast]; exact L.dual (L.pow hx (n+1))

def radical (x : ℂ) (v : U N → ℚ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ L.line (x^n) (n • v)

theorem base (hx : L.line x v) : L.radical x v := ⟨1,Nat.one_pos,by simpa using hx⟩

theorem mul (hx : L.radical x v) (hy : L.radical y w) : L.radical (x*y) (v+w) := by
  obtain ⟨n,hn,hx⟩ := hx
  obtain ⟨m,hm,hy⟩ := hy
  refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
  rw [mul_pow,smul_add]
  have a := L.pow hx m
  have b := L.pow hy n
  rw [← pow_mul,← mul_smul,mul_comm m n] at a
  rw [← pow_mul,Nat.mul_comm m n,← mul_smul] at b
  exact L.tensor a b

theorem quotient (hx : L.radical x v) (hy : L.radical y w) : L.radical (x/y) (v-w) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  apply L.mul hx
  obtain ⟨n,hn,hy⟩ := hy
  exact ⟨n,hn,by rw [inv_pow,smul_neg]; exact L.dual hy⟩

theorem rat_pow {r : ℝ} (hr : 0 < r) (hx : L.radical (↑r) v) (q : ℚ) :
    L.radical (↑(r ^ (q : ℝ))) (q • v) := by
  obtain ⟨n,hn,hx⟩ := hx
  refine ⟨q.den * n,Nat.mul_pos q.den_pos hn,?_⟩
  have he : (q : ℝ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
  rw [pow_mul,← Complex.ofReal_pow,← Real.rpow_mul_natCast hr.le,he,Real.rpow_intCast,
    Complex.ofReal_zpow,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
  have e : (q.den * n) • q • v = q.num • n • v := by
    funext i
    simp only [Pi.smul_apply]
    simp only [nsmul_eq_mul,smul_eq_mul,zsmul_eq_mul,Nat.cast_mul,
      ← Rat.den_mul_eq_num q]
    ring
  rw [e]
  exact L.zpow hx _

end Lines
end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

namespace Lines
variable (L : Lines N) [NeZero N] {a : ℕ}

theorem prod (ha : 0 < a) (hl : a < N) :
    L.line (betaProd N a) (a • column 1 - column a) := by
  induction a,ha using Nat.le_induction with
  | base => simpa [betaProd] using L.one
  | succ i hi ih =>
    have e : (i+1) • (column 1 : U N → ℚ) - column (i+1) =
        (i • column 1 - column i) + betaWeight N i := by
      rw [succ_nsmul]
      funext h
      simp only [Pi.sub_apply,Pi.add_apply,carry_eq hl]
      abel
    rw [e,betaProd_succ N hi]
    exact L.tensor (ih (by omega)) (L.fermat i hi hl)

theorem gamma1 (hn : 2 ≤ N) : L.line (gamma N 1 ^ N) (N • column 1) := by
  have t := L.tensor (L.div L.tate (L.scalar _ (sinK_ne hn)))
    (L.prod (a := N-1) (by omega) (by omega))
  rw [sub_zero,opposite_last hn,← gamma_pow hn] at t
  convert t using 1
  have e : (N-1) • (column 1 : U N → ℚ) + column 1 = N • column 1 := by
    rw [← succ_nsmul,Nat.sub_add_cancel (by omega)]
  rw [← e]
  abel

theorem gamma_rad (ha : 0 < a) (hl : a < N) : L.radical (gamma N a) (column a) := by
  have hn : 0 < N := by omega
  refine ⟨N,hn,?_⟩
  rw [gamma_eq_pow_div hn ha,div_pow,← pow_mul,Nat.mul_comm,pow_mul]
  have e := L.div (L.pow (L.gamma1 (by omega)) a) (L.pow (L.prod ha hl) N)
  rwa [smul_sub,smul_comm a N,sub_sub_cancel] at e

theorem combined (hn : 2 ≤ N) (b : ℚ) (m : ℕ → ℚ) :
    L.radical (A N b m) (profile b m) := by
  have aux (s : Finset ℕ) (hs : s ⊆ Finset.Ico 1 N) :
      L.radical (∏ a ∈ s, (↑(Real.Gamma ((a : ℝ) / N) ^ (m a : ℝ)) : ℂ))
        (∑ a ∈ s, m a • (column a : U N → ℚ)) := by
    induction s using Finset.induction_on with
    | empty => simpa using L.base L.one
    | @insert a s ha ih =>
      obtain ⟨h,i⟩ := Finset.insert_subset_iff.mp hs
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp h
      rw [Finset.prod_insert ha,Finset.sum_insert ha]
      apply L.mul _ (ih i)
      have hp : 0 < a := h₁
      apply L.rat_pow (Real.Gamma_pos_of_pos (by positivity))
      simpa [gamma,G] using L.gamma_rad hp h₂
  have e : (profile b m : U N → ℚ) = b • 1 + ∑ a ∈ Finset.Ico 1 N, m a • column a := by
    ext i
    simp [profile,Finset.sum_apply]
  rw [e,A]
  exact L.mul (L.rat_pow Real.pi_pos (L.base L.tate) b) (aux _ (by rfl))

include L in
theorem zeroWeight (hn : 2 ≤ N) : ZeroWeight N := by
  intro p hp
  obtain ⟨n,h,hx⟩ := L.combined hn p.1 p.2
  change (profile p.1 p.2 : U N → ℚ) = 0 at hp
  rw [hp,smul_zero] at hx
  exact IsAlgebraic.of_pow h (L.hodge hx)

end Lines
end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

namespace Lines
variable (L : Lines N) {x y : ℂ} {w : U N → ℚ}

theorem ratio_alg (hx : L.radical x w) (hy : L.radical y w) : IsAlgebraic k (x/y) := by
  obtain ⟨n,hn,e⟩ := L.quotient hx hy
  rw [sub_self,smul_zero] at e
  exact IsAlgebraic.of_pow hn (L.hodge e)

theorem proportional (hx : L.radical x w) (hy : L.radical y w) (h : y ≠ 0) :
    ∃ b : k, x = algebraMap k ℂ b * y := by
  obtain ⟨b,he⟩ := mem_k_of_alg (L.ratio_alg hx hy)
  exact ⟨b,(div_eq_iff h).mp he.symm⟩

variable {P : Subalgebra k ℂ} {c : Char N}

/-- The external existence theorem for CM abelian varieties of prescribed type. -/
def CMTypes (P : Subalgebra k ℂ) : Prop :=
  ∀ v : D N, isType v.val → ∃ y ∈ P, y ≠ 0 ∧ L.line y (embed N v)

variable [NeZero N] (hn : 2 ≤ N)
include hn

theorem rep_rad (r : realizes c) (v : D N) : L.radical (value c v) (embed N v) := by
  obtain ⟨p,hx,hf⟩ := r v
  have e : (profile p.1 p.2 : U N → ℚ) = embed N v := funext hf
  rw [← hx,← e]
  exact L.combined hn p.1 p.2

theorem types (M : L.CMTypes P) (r : realizes c) : typesRealized P c := by
  intro v hv
  obtain ⟨y,hy,h0,h⟩ := M v hv
  obtain ⟨b,hb⟩ := L.proportional (L.rep_rad hn r v) (L.base h) h0
  rw [hb]
  exact P.mul_mem (P.algebraMap_mem b) hy

include L in
theorem comparison (r : realizes c) : Comparison c :=
  realization_compare r (L.zeroWeight hn)

end Lines
end GammaPeriods.Weights
