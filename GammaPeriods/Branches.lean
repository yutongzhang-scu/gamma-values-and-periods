import GammaPeriods.Main

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ} {b : ℚ} {m : ℕ → ℚ} {z : ℂ}


/-- Allow arbitrary, independently chosen values of every rational power. -/
def Branch (N : ℕ) (b : ℚ) (m : ℕ → ℚ) (z : ℂ) : Prop :=
  ∃ t : ℂ, ∃ u : ℕ → ℂ, t ^ b.den = (↑Real.pi : ℂ) ^ b.num ∧
    (∀ a ∈ Finset.Ico 1 N, u a ^ (m a).den =
      (↑(Real.Gamma ((a : ℝ) / N)) : ℂ) ^ (m a).num) ∧
    z = t * ∏ a ∈ Finset.Ico 1 N, u a

theorem standard_power (x : ℝ) (h : 0 ≤ x) (q : ℚ) :
    (↑(x ^ (q : ℝ)) : ℂ) ^ q.den = (↑x : ℂ) ^ q.num := by
  have he : (q : ℝ) * q.den = q.num := by
    exact_mod_cast (div_eq_iff (by positivity : (q.den : ℚ) ≠ 0)).mp (Rat.num_div_den q) |>.symm
  rw [← Complex.ofReal_pow,← Real.rpow_mul_natCast h,he,Real.rpow_intCast,Complex.ofReal_zpow]

theorem gamma_positive (a : ℕ) (ha : a ∈ Finset.Ico 1 N) :
    0 < Real.Gamma ((a : ℝ) / N) := by
  have h := Finset.mem_Ico.mp ha
  have : 0 < a := h.1
  have : 0 < N := by omega
  exact Real.Gamma_pos_of_pos (by positivity)

theorem standard_branch : Branch N b m (A N b m) :=
  ⟨_,_,standard_power _ Real.pi_pos.le _,fun a ha ↦
    standard_power _ (gamma_positive a ha).le _,rfl⟩

theorem torsion {x : ℝ} (hx : 0 < x) (q : ℚ) (h : z ^ q.den = (↑x : ℂ) ^ q.num) :
    IsOfFinOrder (z / ↑(x ^ (q : ℝ))) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q.den,q.den_pos,?_⟩
  rw [div_pow,h,standard_power _ hx.le,div_self (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.ne'))]

theorem Branch.ratio (h : Branch N b m z) : IsOfFinOrder (z / A N b m) := by
  obtain ⟨t,u,ht,hu,rfl⟩ := h
  rw [A,mul_div_mul_comm,← Finset.prod_div_distrib]
  apply (torsion Real.pi_pos b ht).mul
  have all (s : Finset ℕ) (hs : s ⊆ Finset.Ico 1 N) :
      IsOfFinOrder (∏ a ∈ s, u a / ↑(Real.Gamma ((a : ℝ) / N) ^ (m a : ℝ))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s h ih =>
      rw [Finset.prod_insert h]
      obtain ⟨ha,hsub⟩ := Finset.insert_subset_iff.mp hs
      exact (torsion (gamma_positive a ha) _ (hu a ha)).mul (ih hsub)
  exact all _ le_rfl

theorem Branch.unit (h : Branch N b m z) :
    ∃ a : kˣ, z = algebraMap k ℂ a * A N b m := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h.ratio
  have hz : z / A N b m ≠ 0 := fun e ↦ zero_ne_one ((zero_pow hn.ne').symm.trans
    (by rw [← e]; exact he))
  obtain ⟨a,ha⟩ := mem_k_of_alg (IsAlgebraic.of_pow hn
    (show IsAlgebraic k ((z / A N b m) ^ n) from by rw [he]; exact isAlgebraic_one))
  have hne : a ≠ 0 := fun e ↦ hz (by rw [← ha,e,map_zero])
  exact ⟨Units.mk0 a hne,(div_eq_iff (show A N b m ≠ 0 from fun e ↦ hz (by rw [e,div_zero]))).mp ha.symm⟩

theorem Branch.membership (h : Branch N b m z) (P : Subalgebra k ℂ) :
    z ∈ P ↔ A N b m ∈ P := by
  obtain ⟨a,rfl⟩ := h.unit
  refine ⟨fun e ↦ ?_,fun e ↦ P.mul_mem (P.algebraMap_mem _) e⟩
  have H := P.mul_mem (P.algebraMap_mem (↑a⁻¹ : k)) e
  rwa [← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul] at H

theorem Main.branches [Fact (2 < N)] {P : Subalgebra k ℂ} {c : Char N}
    (H : Main P c) (h : Branch N b m z) :
    (z ∈ Fr P ↔ integral (profile (N := N) b m)) ∧
    (z ∈ P ↔ effective (profile (N := N) b m)) :=
  ⟨(h.membership (Fr P).toSubalgebra).trans (H.field_iff b m),
    (h.membership P).trans (H.ring_iff b m)⟩

end GammaPeriods.Weights
