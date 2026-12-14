import GammaPeriods.Expressions
import GammaPeriods.Basis

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

abbrev Exps := ℚ × (ℕ → ℚ)

def wt (N : ℕ) : Exps →+ (U N → ℚ) where
  toFun p := profile p.1 p.2
  map_zero' := by ext h; simp [profile]
  map_add' p q := by
    funext h
    simp only [profile,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring

def expr (N : ℕ) : Multiplicative Exps →* ℂ where
  toFun p := A N p.toAdd.1 p.toAdd.2
  map_one' := by change A N 0 0 = 1; simp [A]
  map_mul' p q := by
    change A N (p.toAdd.1+q.toAdd.1) (p.toAdd.2+q.toAdd.2) = _
    have he (a : ℕ) (ha : a ∈ Finset.Ico 1 N) :
        (↑(Real.Gamma ((a : ℝ) / N) ^ (((p.toAdd.2 + q.toAdd.2) a : ℚ) : ℝ)) : ℂ) =
        ↑(Real.Gamma ((a : ℝ) / N) ^ (p.toAdd.2 a : ℝ)) *
        (↑(Real.Gamma ((a : ℝ) / N) ^ (q.toAdd.2 a : ℝ)) : ℂ) := by
      have hp : 0 < a := (Finset.mem_Ico.mp ha).1
      have hn : 0 < N := hp.trans (Finset.mem_Ico.mp ha).2
      rw [Pi.add_apply,Rat.cast_add,Real.rpow_add (Real.Gamma_pos_of_pos (by positivity)),
        Complex.ofReal_mul]
    rw [A,Finset.prod_congr rfl he,Finset.prod_mul_distrib,Rat.cast_add,
      Real.rpow_add Real.pi_pos,Complex.ofReal_mul,mul_mul_mul_comm]
    rfl

def spans (N : ℕ) : Prop :=
  ∀ v : D N, ∃ p : Exps, ∀ h, wt N p h = (v.val h : ℚ)

def realizes (c : Char N) : Prop :=
  ∀ v : D N, ∃ p : Exps, A N p.1 p.2 = value c v ∧ ∀ h, wt N p h = (v.val h : ℚ)

def embed (N : ℕ) : D N →+ (U N → ℚ) where
  toFun v h := v.val h
  map_zero' := by funext h; exact Int.cast_zero
  map_add' v u := by funext h; exact Int.cast_add _ _

theorem multiplicative_choice [Fact (2 < N)] (S : spans N) :
    ∃ c : Char N, realizes c := by
  choose p hp using fun i : I N ↦ S (basis i)
  let s : D N →ₗ[ℤ] Exps := basis.constr ℤ p
  have e : (wt N).toIntLinearMap.comp s = (embed N).toIntLinearMap := by
    apply basis.ext
    intro i
    rw [LinearMap.comp_apply,show s (basis i) = p i from basis.constr_basis ℤ p i]
    exact funext (hp i)
  refine ⟨(expr N).comp (AddMonoidHom.toMultiplicative s.toAddMonoidHom),fun v ↦
    ⟨s v,rfl,?_⟩⟩
  exact congrFun (DFunLike.congr_fun e v)

end GammaPeriods.Weights
