import GammaPeriods.Factor
import GammaPeriods.Reduced
import GammaPeriods.ExactRank

noncomputable section
namespace GammaPeriods.Distribution
open Weights DirichletCharacter Finset
variable {n m p : ℕ}

variable [NeZero n] {b : ℚ} {m : ℕ → ℚ}

theorem sum_zero (h : profile (N := n) b m = 0) :
    2 * b + ∑ a ∈ Ico 1 n, m a = 0 := by
  rw [← paired b m (1 : U n),h]
  simp

theorem odd_zero (D : OddDistribution) (h : profile (N := n) b m = 0) :
    ∑ a ∈ Ico 1 n, m a * D.g ((a:ℚ)/n) = 0 := by
  obtain ⟨l,hl⟩ := D.factor_columns (n := n)
  have e : ∑ a ∈ Ico 1 n, (m a : ℂ) • (fun i : U n ↦ 2 * (column a i : ℂ) - 1) = 0 := by
    funext i
    have h1 : b + ∑ a ∈ Ico 1 n, m a * column a i = 0 := congrFun h i
    have h2 := sum_zero h
    have eq : ∑ a ∈ Ico 1 n, m a * (2 * column a i - 1) = 0 := by
      simp only [mul_sub,mul_one,mul_left_comm _ (2:ℚ),sum_sub_distrib,← mul_sum]
      linarith
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact_mod_cast eq
  have he := congrArg l e
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at he
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_sum,Rat.cast_zero,← he]
  apply sum_congr rfl
  intro a ha
  obtain ⟨ha,hl'⟩ := mem_Ico.mp ha
  rw [Rat.cast_mul,hl a ha hl']

theorem test_zero (T : Test) (h : profile (N := n) b m = 0) :
    b * T.l (Real.log Real.pi) + ∑ a ∈ Ico 1 n, m a * T.f ((a:ℚ)/n) = 0 := by
  have e := odd_zero T.gamma h
  have hz : ∑ a ∈ Ico 1 n, m a * (2 * T.f ((a:ℚ)/n) - T.l (Real.log Real.pi)) = 0 := by
    rw [← e]
    apply sum_congr rfl
    intro a ha
    obtain ⟨ha,hl⟩ := mem_Ico.mp ha
    have hp : 0 < a := ha
    have hn := NeZero.pos n
    have he := T.reflect (show 0 < (a:ℚ)/n by positivity)
      ((div_lt_one (by positivity)).mpr (by exact_mod_cast hl))
    change _ = m a * (T.f _ - T.f _)
    rw [← he]
    ring
  simp only [mul_sub,mul_left_comm _ (2:ℚ),sum_sub_distrib,← mul_sum,← sum_mul] at hz
  linear_combination hz / 2 + (T.l (Real.log Real.pi)/2) * sum_zero h

end GammaPeriods.Distribution

noncomputable section
namespace GammaPeriods.Distribution
open Weights DirichletCharacter Finset
variable {n m p : ℕ}

open Real
variable [NeZero n]

theorem algebraic_of_zero {b : ℚ} {m : ℕ → ℚ} (h : profile (N := n) b m = 0) :
    IsAlgebraic ℚ (A n b m) := by
  let r := b • log π + ∑ a ∈ Ico 1 n, m a • log (Gamma (((a:ℚ)/n:ℚ):ℝ))
  have hr : r ∈ logs := by
    by_contra he
    obtain ⟨l,hl,hk⟩ := Submodule.exists_le_ker_of_notMem he
    apply hl
    simp only [r,map_add,map_sum,map_smul,smul_eq_mul]
    exact test_zero ⟨l,hk⟩ h
  have e : A n b m = (exp r : ℂ) := by
    simp only [A,r,exp_add,exp_sum,Complex.ofReal_mul,Complex.ofReal_prod,
      Rat.smul_def,mul_comm (↑b : ℝ),exp_mul (log π),exp_log pi_pos]
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    have hp : 0 < a := (mem_Ico.mp ha).1
    have hn := NeZero.pos n
    rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,mul_comm,exp_mul,
      exp_log (Gamma_pos_of_pos (by positivity))]
  rw [e,← mem_algebraicClosure_iff]
  exact hr

theorem zeroWeight : ZeroWeight n :=
  fun _ h ↦ (algebraic_of_zero h).tower_top k

end GammaPeriods.Distribution

noncomputable section
namespace GammaPeriods.Distribution
open Weights DirichletCharacter Finset
variable {n m p : ℕ}

open Multiplicative

def symbol (a : ℕ) : Exps := (0,fun i ↦ if i = a then 1 else 0)

theorem symbol_expr {a : ℕ} (ha : 0 < a) (hl : a < n) :
    expr n (ofAdd (symbol a)) = gamma n a := gamma_expr ha hl

theorem symbol_weight {a : ℕ} (ha : 0 < a) (hl : a < n) :
    wt n (symbol a) = column a := by
  funext i
  simp [wt,profile,symbol,ite_mul,Finset.mem_Ico,show 1 ≤ a from ha,hl]

/-- A scalar model of the relations in §4 obtained without CM theory. -/
def analytic (n : ℕ) [NeZero n] : Lines n where
  line x v := ∃ p : Exps, wt n p = v ∧ ∃ c : ℂ, IsAlgebraic k c ∧ x = c * expr n (ofAdd p)
  scalar c _ := ⟨0,map_zero _,_,isAlgebraic_algebraMap c,by simp⟩
  tensor := by
    rintro x y v w ⟨p,rfl,a,ha,rfl⟩ ⟨q,rfl,b,hb,rfl⟩
    refine ⟨p+q,map_add _ _ _,a*b,ha.mul hb,?_⟩
    rw [ofAdd_add,map_mul,mul_mul_mul_comm]
  dual := by
    rintro x v ⟨p,rfl,a,ha,rfl⟩
    refine ⟨-p,map_neg _ _,a⁻¹,ha.inv,?_⟩
    rw [ofAdd_neg,MonoidHom.map_inv,mul_inv]
  tate := ⟨(1,0),by ext; simp [wt,profile],1,isAlgebraic_one,by rw [one_mul]; exact (pi_expr n).symm⟩
  fermat := by
    intro j hj hl
    refine ⟨symbol 1 + symbol j - symbol (j+1),?_,1,isAlgebraic_one,?_⟩
    · rw [map_sub,map_add,symbol_weight Nat.one_pos (by omega),symbol_weight hj (by omega),
        symbol_weight (Nat.succ_pos j) hl]
      exact funext fun h ↦ (carry_eq hl h).symm
    · rw [one_mul,ofAdd_sub,ofAdd_add,MonoidHom.map_div,map_mul,
        symbol_expr Nat.one_pos (by omega),symbol_expr hj (by omega),
        symbol_expr (Nat.succ_pos j) hl,beta_eq (NeZero.pos n) hj]
  hodge := by
    rintro x ⟨p,h,c,hc,rfl⟩
    exact hc.mul (zeroWeight p h)

/-- Proposition 2.2, unconditional part. -/
theorem upper [NeZero n] (hn : 1 < n) : Algebra.trdeg k (reducedField n) ≤ ↑(r n) :=
  reduced_upper (analytic n) hn

theorem upper_rat [NeZero n] (hn : 1 < n) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (reducedGenerators n)) ≤ ↑(r n) := by
  rw [trdeg_base_change]
  exact upper hn

end GammaPeriods.Distribution
