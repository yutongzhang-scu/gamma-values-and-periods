import GammaPeriods.Basic

noncomputable section
namespace GammaPeriods.Distribution
open Real Set Finset
variable {n : ℕ}

def logProduct (n : ℕ) (x : ℝ) : ℝ :=
  (∑ i ∈ range n, log (Gamma ((x+i)/n))) + x * log n

theorem logProduct_convex (hn : 0 < n) : ConvexOn ℝ (Ioi 0) (logProduct n) := by
  have h (s : Finset ℕ) :
      ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ ∑ i ∈ s, log (Gamma ((x+i)/n))) := by
    induction s using Finset.induction_on with
    | empty => simpa using convexOn_const (0:ℝ) (convex_Ioi (0:ℝ))
    | @insert i s hi ih =>
      simp_rw [sum_insert hi]
      suffices ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ log (Gamma ((x+i)/n))) from this.add ih
      refine ⟨convex_Ioi _,?_⟩
      intro x hx y hy a b ha hb he
      change 0 < x at hx
      change 0 < y at hy
      change log (Gamma ((a • x + b • y + i) / n)) ≤ _
      rw [show (a • x + b • y + i) / n = a • ((x+i)/n) + b • ((y+i)/n) by
        simp only [smul_eq_mul]
        linear_combination -((i:ℝ)/n) * he]
      exact convexOn_log_Gamma.2 (show (x+i)/n ∈ Ioi (0:ℝ) by rw [Set.mem_Ioi]; positivity)
        (show (y+i)/n ∈ Ioi (0:ℝ) by rw [Set.mem_Ioi]; positivity) ha hb he
  have hl : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ x * log n) := by
    simpa only [mul_comm _ (log _)] using!
      (convexOn_id (convex_Ioi (0:ℝ))).smul (log_natCast_nonneg n)
  exact (h (range n)).add hl

theorem logProduct_step (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    logProduct n (x+1) = logProduct n x + log x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [logProduct,logProduct,Finset.sum_range_succ _ m,Finset.sum_range_succ' _ m]
  have e : x + 1 + m = x + ((m+1:ℕ):ℝ) := by push_cast; ring
  have hn' : (↑(m+1:ℕ):ℝ) ≠ 0 := by positivity
  rw [e,add_div,div_self hn',Gamma_add_one (div_ne_zero hx.ne' hn'),
    log_mul (div_ne_zero hx.ne' hn') (Gamma_pos_of_pos (by positivity)).ne',
    log_div hx.ne' hn']
  simp only [Nat.cast_succ,Nat.cast_zero,add_zero,add_assoc,add_comm (1:ℝ) (↑_ : ℝ)]
  ring

theorem logProduct_eq (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    logProduct n x - logProduct n 1 = log (Gamma x) :=
  tendsto_nhds_unique (BohrMollerup.tendsto_logGammaSeq (logProduct_convex hn)
    (fun {_} hy ↦ logProduct_step hn hy) hx) (BohrMollerup.tendsto_log_gamma hx)

end GammaPeriods.Distribution

noncomputable section
namespace GammaPeriods.Distribution
open Real Set Finset
variable {n : ℕ}

/-- Logarithms of positive algebraic reals form a rational vector subspace. -/
def logs : Submodule ℚ ℝ where
  carrier := {x | (↑(exp x) : ℂ) ∈ algebraicClosure ℚ ℂ}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (↑(exp (x+y)) : ℂ) ∈ algebraicClosure ℚ ℂ
    rw [exp_add,Complex.ofReal_mul]
    exact (algebraicClosure ℚ ℂ).mul_mem hx hy
  smul_mem' := by
    intro q x hx
    change (↑(exp (q • x)) : ℂ) ∈ algebraicClosure ℚ ℂ
    rw [Rat.smul_def,mul_comm,exp_mul,mem_algebraicClosure_iff]
    apply IsAlgebraic.of_pow q.den_pos
    have h : (q:ℝ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
    rw [← Complex.ofReal_pow,← rpow_mul_natCast (exp_pos _).le,h,rpow_intCast,
      Complex.ofReal_zpow,← mem_algebraicClosure_iff]
    exact (algebraicClosure ℚ ℂ).pow_mem hx _

structure Test where
  l : ℝ →ₗ[ℚ] ℚ
  kills : logs ≤ l.ker

namespace Test
variable (T : Test)
def f (x : ℚ) : ℚ := T.l (log (Gamma x))
def odd (x : ℚ) : ℚ := T.f x - T.f (1-x)

theorem alg {x : ℝ} (hx : 0 < x) (h : (↑x : ℂ) ∈ algebraicClosure ℚ ℂ) :
    T.l (log x) = 0 := by
  apply T.kills
  change (↑(exp (log x)) : ℂ) ∈ algebraicClosure ℚ ℂ
  rwa [exp_log hx]

theorem reflect {x : ℚ} (hx : 0 < x) (hl : x < 1) :
    T.f x + T.f (1-x) = T.l (log π) := by
  have ha := Gamma_pos_of_pos (show 0 < (x:ℝ) by exact_mod_cast hx)
  have hb := Gamma_pos_of_pos (show 0 < ((1-x:ℚ):ℝ) by exact_mod_cast sub_pos.mpr hl)
  have hp := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < π * (x:ℝ) from mul_pos pi_pos (by exact_mod_cast hx))
    ((mul_lt_of_lt_one_right pi_pos) (by exact_mod_cast hl))
  have hs := T.alg hp (by simpa using sin_mem x)
  unfold f
  rw [← map_add,← log_mul ha.ne' hb.ne',Rat.cast_sub,Rat.cast_one,Gamma_mul_Gamma_one_sub,
    log_div pi_ne_zero hp.ne',map_sub,hs,sub_zero]

theorem sum_f (hn : 0 < n) {x : ℚ} (hx : 0 < x) :
    ∑ i ∈ range n, T.f ((x+i)/n) = T.f x + T.l (logProduct n 1) := by
  have h := congrArg T.l (logProduct_eq hn (show (0:ℝ) < x by exact_mod_cast hx))
  rw [map_sub,sub_eq_iff_eq_add] at h
  have hz : T.l (log n) = 0 := T.alg (by positivity) (by simp)
  unfold f
  simp only [Rat.cast_div,Rat.cast_add,Rat.cast_natCast,← map_sum,← h]
  rw [logProduct,map_add,← Rat.smul_def,map_smul,hz,smul_zero,add_zero]

end Test
end GammaPeriods.Distribution

noncomputable section
namespace GammaPeriods.Distribution
open Real Set Finset
variable {n : ℕ}

structure OddDistribution where
  g : ℚ → ℚ
  neg : ∀ x : ℚ, g (1-x) = -g x
  distribution : ∀ {n : ℕ}, 0 < n → ∀ {x : ℚ}, 0 < x → x < 1 →
    ∑ i ∈ range n, g ((x+i)/n) = g x

def Test.gamma (T : Test) : OddDistribution where
  g := T.odd
  neg x := by simp [Test.odd]
  distribution := by
    intro n hn x hx hl
    simp only [Test.odd,sum_sub_distrib,T.sum_f hn hx]
    have e : ∑ i ∈ range n, T.f (1 - (x+i)/n) =
        ∑ i ∈ range n, T.f ((1-x+i)/n) := by
      rw [← sum_range_reflect (fun i : ℕ ↦ T.f ((1-x+i)/n)) n]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.cast_sub (by omega : i ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      congr 1
      field_simp
      ring
    rw [e,T.sum_f hn (sub_pos.mpr hl)]
    ring

def bernoulli : OddDistribution where
  g x := 1 - 2*x
  neg x := by ring
  distribution := by
    intro n hn x _ _
    have e : (∑ i ∈ range n, (i:ℚ)) * 2 = (n:ℚ) * (n-1) := by
      have h := congrArg (Nat.cast (R := ℚ)) (sum_range_id_mul_two n)
      simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,
        Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] using h
    rw [sum_sub_distrib,← mul_sum,← sum_div,sum_add_distrib,sum_const,sum_const,card_range,
      nsmul_eq_mul,nsmul_eq_mul]
    field_simp
    linarith

end GammaPeriods.Distribution
