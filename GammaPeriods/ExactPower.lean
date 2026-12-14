import GammaPeriods.External
import GammaPeriods.Branches

/- Section 4, between the two displayed Beta formulas and Lemma 4.2.
The exponents on the Beta factors may be negative. The proof works for
every common denominator q, including q = 0 as a degenerate case. -/

noncomputable section
namespace GammaPeriods.Weights.Lines
open Descent
variable {N : ℕ} [NeZero N] (L : Lines N)

theorem exact_gamma {a : ℕ} (ha : 0 < a) (hl : a < N) :
    L.line (gamma N a ^ N) (N • column a) := by
  rw [gamma_eq_pow_div (NeZero.pos _) ha,div_pow,← pow_mul,Nat.mul_comm,pow_mul]
  have e := L.div (L.pow (L.gamma1 (by omega)) a) (L.pow (L.prod ha hl) N)
  rwa [smul_sub,smul_comm a N,sub_sub_cancel] at e

omit [NeZero N] in
theorem clear_power {x : ℝ} (hx : 0 < x) {v : U N → ℚ}
    (h : L.line ((x : ℂ)^N) (N • v)) {q : ℕ} {b : ℚ} (hb : b.den ∣ q) :
    L.line ((↑(x ^ (b : ℝ)) : ℂ)^(N*q)) ((N*q) • (b • v)) := by
  obtain ⟨d,rfl⟩ := hb
  have hp := L.zpow (L.pow h d) b.num
  have he : (N*(b.den*d)) • (b • v) = b.num • d • N • v := by
    funext i
    simp only [Pi.smul_apply,Pi.mul_apply,Pi.natCast_apply,nsmul_eq_mul,zsmul_eq_mul,smul_eq_mul,Nat.cast_mul,
      ← Rat.den_mul_eq_num b]
    ring
  rw [he,show N*(b.den*d) = b.den*(N*d) by ring,pow_mul,standard_power x hx.le b,
    ← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,pow_mul]
  exact hp

/-- Any common denominator q gives the precise exponent Nq in section 4. -/
theorem exact_power {q : ℕ} (b : ℚ) (m : ℕ → ℚ)
    (hb : b.den ∣ q) (hm : ∀ a ∈ Finset.Ico 1 N, (m a).den ∣ q) :
    L.line (A N b m ^ (N*q)) ((N*q) • profile b m) := by
  have hn := NeZero.pos N
  have e : (profile b m : U N → ℚ) =
      b • 1 + ∑ i ∈ Finset.Ico 1 N, m i • column i := by
    ext i
    simp [profile,Finset.sum_apply]
  rw [A,mul_pow,e,smul_add,Finset.smul_sum,← Finset.prod_pow]
  refine L.tensor (L.clear_power Real.pi_pos (L.pow L.tate N) hb) ?_
  suffices ∀ s : Finset ℕ, s ⊆ Finset.Ico 1 N →
      L.line (∏ a ∈ s, (↑(Real.Gamma ((a:ℝ)/N) ^ (m a:ℝ)) : ℂ) ^ (N*q))
        (∑ a ∈ s, (N*q) • (m a • column a)) from this _ (by rfl)
  intro s hs
  induction s using Finset.induction_on with
  | empty => simpa using L.one
  | @insert a s ha ih =>
    obtain ⟨ha',hs'⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨hp,hl⟩ := Finset.mem_Ico.mp ha'
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    refine L.tensor (L.clear_power (Real.Gamma_pos_of_pos (by positivity)) ?_ (hm a ha')) (ih hs')
    simpa only [gamma,G,Rat.cast_div,Rat.cast_natCast] using L.exact_gamma hp hl

end GammaPeriods.Weights.Lines

namespace GammaPeriods.Fermat
open Descent Weights KZ
variable {N : ℕ} [NeZero N]

theorem scalar_ne (i : Idx N) : scalar N i ≠ 0 := by
  cases i with
  | none => exact piC_ne
  | some j => exact beta_ne (NeZero.pos _) (Finset.mem_Ico.mp j.property).1

omit [NeZero N] in
theorem scalar_mem (i : Idx N) : scalar N i ∈ periods := by
  cases i with
  | none => exact pi_mem
  | some j =>
    obtain ⟨hp,hl⟩ := Finset.mem_Ico.mp j.property
    exact beta_mem hp (by omega : j.val < N)

/-- A single Laurent monomial over the Tate and Beta columns. -/
def betaMonomial (N : ℕ) (x : ℂ) (w : U N → ℚ) [NeZero N] : Prop :=
  ∃ (a : kˣ) (d : Idx N → ℤ),
    x = algebraMap k ℂ a.val * ∏ i, scalar N i ^ d i ∧
    ∀ h, w h = ((∑ i, d i * weight N i h : ℤ) : ℚ)

namespace betaMonomial
variable {x y : ℂ} {v w : U N → ℚ}

theorem of_const (a : k) (ha : a ≠ 0) : betaMonomial N (algebraMap k ℂ a) 0 := by
  exact ⟨Units.mk0 a ha,0,by simp,by simp⟩

theorem of_column (i : Idx N) :
    betaMonomial N (scalar N i) (fun h ↦ (weight N i h : ℚ)) := by
  classical
  refine ⟨1,fun j ↦ if i = j then 1 else 0,?_,?_⟩
  · simp
  · intro h
    simp [ite_mul]

theorem mul (h : betaMonomial N x v) (g : betaMonomial N y w) :
    betaMonomial N (x*y) (v+w) := by
  obtain ⟨a,d,rfl,h⟩ := h
  obtain ⟨b,e,rfl,g⟩ := g
  refine ⟨a*b,d+e,?_,?_⟩
  · simp only [Units.val_mul,map_mul,Pi.add_apply,zpow_add₀ (scalar_ne _),
      Finset.prod_mul_distrib]
    ring
  · intro i
    simp only [Pi.add_apply,h,g,add_mul,Finset.sum_add_distrib,Int.cast_add]

theorem inv (h : betaMonomial N x v) : betaMonomial N x⁻¹ (-v) := by
  obtain ⟨a,d,rfl,h⟩ := h
  refine ⟨a⁻¹,-d,?_,?_⟩
  · simp only [Units.val_inv_eq_inv_val,map_inv₀,Pi.neg_apply,zpow_neg,
      Finset.prod_inv_distrib,mul_inv]
  · intro i
    simp only [Pi.neg_apply,h,neg_mul,Finset.sum_neg_distrib,Int.cast_neg]

theorem field (h : betaMonomial N x v) : x ∈ Fr periods := by
  obtain ⟨a,d,rfl,_⟩ := h
  exact (Fr periods).mul_mem ((Fr periods).algebraMap_mem _) <|
    prod_mem fun i _ ↦ (Fr periods).pow_mem (subset_Fr (scalar_mem i)) _

end betaMonomial

def betaLines (N : ℕ) [NeZero N] : Lines N where
  line x w := betaMonomial N x w ∧ (Distribution.analytic N).line x w
  scalar a h := ⟨betaMonomial.of_const a h,(Distribution.analytic N).scalar a h⟩
  tensor h g := ⟨h.1.mul g.1,(Distribution.analytic N).tensor h.2 g.2⟩
  dual h := ⟨h.1.inv,(Distribution.analytic N).dual h.2⟩
  tate := ⟨by
    have e : (fun h ↦ ((weight N none h) : ℚ)) = 1 := by ext; simp [weight]
    exact e ▸ betaMonomial.of_column (N := N) none,
    (Distribution.analytic N).tate⟩
  fermat j hj hl := ⟨betaMonomial.of_column
    (some ⟨j,Finset.mem_Ico.mpr ⟨hj,by omega⟩⟩),(Distribution.analytic N).fermat j hj hl⟩
  hodge h := (Distribution.analytic N).hodge h.2

end GammaPeriods.Fermat

namespace GammaPeriods.Fermat
open Descent Weights KZ
variable {N : ℕ} [NeZero N]

theorem power_in_field {q : ℕ} (b : ℚ) (m : ℕ → ℚ)
    (hb : b.den ∣ q) (hm : ∀ a ∈ Finset.Ico 1 N, (m a).den ∣ q) :
    betaMonomial N (A N b m ^ (N*q)) ((N*q) • profile b m) ∧
    A N b m ^ (N*q) ∈ Fr periods := by
  have h := ((betaLines N).exact_power b m hb hm).1
  exact ⟨h,h.field⟩

theorem scaled_monomial {I : Type} (s : Finset I)
    (d : I → ℤ) (v : I → U N → ℤ) (t : Torus (U N)) :
    monomial (fun h ↦ ∑ i ∈ s, d i * v i h) t =
    ∏ i ∈ s, monomial (v i) t ^ d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial]
  | @insert i s h ih =>
    rw [Finset.prod_insert h,← ih]
    have eq : (fun l ↦ ∑ j ∈ insert i s, d j * v j l) =
        d i • v i + fun l ↦ ∑ j ∈ s, d j * v j l := by
      ext l
      simp [Finset.sum_insert h]
    rw [eq]
    let T := torusPoint t
    change T (Multiplicative.ofAdd (d i • v i + fun l ↦ ∑ j ∈ s, d j * v j l)) =
      T (Multiplicative.ofAdd (v i)) ^ d i *
        T (Multiplicative.ofAdd (fun l ↦ ∑ j ∈ s, d j * v j l))
    rw [ofAdd_add,ofAdd_zsmul,map_mul,map_zpow]

/-- The same coefficient and the same exponents work on the whole torus. -/
theorem betaMonomial.transform {x : ℂ} {v : U N → ℚ} (H : betaMonomial N x v) :
    ∃ (a : kˣ) (d : Idx N → ℤ) (e : U N → ℤ),
      x = algebraMap k ℂ a.val * ∏ i, scalar N i ^ d i ∧
      (∀ h, v h = (e h : ℚ)) ∧
      ∀ t : Torus (U N),
        algebraMap k ℂ a.val *
          ∏ i, (scalar N i * monomial (weight N i) t) ^ d i = x * monomial e t := by
  obtain ⟨a,d,rfl,hw⟩ := H
  refine ⟨a,d,fun h ↦ ∑ i, d i * weight N i h,rfl,hw,fun t ↦ ?_⟩
  simp only [mul_zpow,Finset.prod_mul_distrib,scaled_monomial,mul_assoc]

end GammaPeriods.Fermat

namespace GammaPeriods.Fermat
open Descent Weights KZ GammaPeriods.Specialization
variable {N : ℕ} [NeZero N]

theorem carry_sum (hn : 2 ≤ N) :
    (∑ j ∈ Finset.Ico 1 (N-1), betaWeight N j) = N • column 1 - (1 : U N → ℚ) := by
  have aux (a : ℕ) (ha : 0 < a) (hl : a < N) :
      (∑ j ∈ Finset.Ico 1 a, betaWeight N j) = a • column 1 - column a := by
    induction a,ha using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      rw [Finset.sum_Ico_succ_top hi,ih (by omega),succ_nsmul]
      ext h
      simp only [Pi.add_apply,Pi.sub_apply,carry_eq hl]
      abel
  rw [aux _ (by omega) (by omega),opposite_last hn]
  have he : (N-1) • (column 1 : U N → ℚ) + column 1 = N • column 1 := by
    rw [← succ_nsmul,Nat.sub_add_cancel (by omega)]
  rw [← he]
  abel

theorem Action.eval_product (S : Action N) (t : Torus (U N)) (d : Idx N → ℤ)
    (s : Finset (Idx N)) :
    At (S.f t) (∏ i ∈ s, scalar N i ^ d i)
      (∏ i ∈ s, (scalar N i * monomial (weight N i) t)^d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using At.of_mem (S.f t) 1
  | @insert i s h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h]
    exact (at_zpow (S.move t i) (mul_ne_zero (scalar_ne i)
      ((Group.isUnit t).map _).ne_zero) _).mul ih

/-- A rational expression regular at every point under consideration.
The specialization witness is in the subalgebra generated by π and the B_j. -/
theorem Action.at_exact (S : Action N) {q : ℕ} (b : ℚ) (m : ℕ → ℚ)
    (hb : b.den ∣ q) (hm : ∀ a ∈ Finset.Ico 1 N, (m a).den ∣ q) :
    ∃ (a : kˣ) (d : Idx N → ℤ) (e : U N → ℤ),
      A N b m ^ (N*q) = algebraMap k ℂ a.val * ∏ i, scalar N i ^ d i ∧
      (∀ h, (N*q : ℕ) * profile b m h = (e h : ℚ)) ∧
      ∀ t : Torus (U N), At (S.f t) (A N b m ^ (N*q)) (A N b m ^ (N*q) * monomial e t) := by
  obtain ⟨a,d,e,hx,hw,ht⟩ := (power_in_field b m hb hm).1.transform
  refine ⟨a,d,e,hx,fun h ↦ ?_,fun t ↦ ?_⟩
  · simpa only [Pi.smul_apply,nsmul_eq_mul] using hw h
  · rw [← ht t,hx]
    have ha : At (S.f t) (algebraMap k ℂ a.val) (algebraMap k ℂ a.val) := by
      simpa using At.of_mem (S.f t) (algebraMap k (R N) a.val)
    exact ha.mul (S.eval_product t d _)

theorem denominators (N : ℕ) (b : ℚ) (m : ℕ → ℚ) :
    ∃ q : ℕ, 0 < q ∧ b.den ∣ q ∧ ∀ a ∈ Finset.Ico 1 N, (m a).den ∣ q := by
  refine ⟨b.den * ∏ a ∈ Finset.Ico 1 N, (m a).den,
    Nat.mul_pos b.den_pos (Finset.prod_pos fun _ _ ↦ Rat.den_pos _),dvd_mul_right _ _,?_⟩
  intro a ha
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ ha) _

end GammaPeriods.Fermat

namespace GammaPeriods.Article
open Descent Weights Fermat KZ GammaPeriods.Specialization
variable {N : ℕ} [NeZero N] [Fact (2 < N)] {C : Catalogue}

/-- One torus action works for all rational powers and all common denominators. -/
theorem ComparisonFacts.power_action (R : ComparisonFacts C) (o : C.O) :
    ∃ S : Fermat.Action N, ∀ (q : ℕ) (b : ℚ) (m : ℕ → ℚ),
      b.den ∣ q → (∀ a ∈ Finset.Ico 1 N, (m a).den ∣ q) →
      A N b m ^ (N*q) ∈ F ∧
      ∃ (a : kˣ) (d : Idx N → ℤ) (e : U N → ℤ),
        A N b m ^ (N*q) = algebraMap k ℂ a.val * ∏ i, scalar N i ^ d i ∧
        (∀ h, (N*q : ℕ) * profile b m h = (e h : ℚ)) ∧
        ∀ t : Torus (U N), At (S.f t) (A N b m ^ (N*q)) (A N b m ^ (N*q) * monomial e t) := by
  have M : JointMotion periods N := motion R.refs.library (R.refs.orbit_iff.mp o)
  obtain ⟨S⟩ := action_of_orbit M.orbit
  exact ⟨S,fun _ b m hb hm ↦ ⟨(power_in_field b m hb hm).2,S.at_exact b m hb hm⟩⟩

end GammaPeriods.Article
