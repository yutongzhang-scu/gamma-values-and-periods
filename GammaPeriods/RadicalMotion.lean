import GammaPeriods.FermatOrbit

noncomputable section
namespace GammaPeriods.Descent
open MvPolynomial
variable {I J : Type} [Fintype I]

/-- A specialization injective on B stays injective on algebraic elements. -/
theorem specialize_zero {R : Type} [CommRing R] [IsDomain R] [Algebra k R]
    {B : Subalgebra k R} (f : R →ₐ[k] ℂ) (hf : ∀ b ∈ B, f b = 0 → b = 0)
    {z : R} (h : IsAlgebraic B z) (e : f z = 0) : z = 0 := by
  by_contra hz
  obtain ⟨r,hr,t,het⟩ := h.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hz)
  apply hr
  apply Subtype.ext
  apply hf _ r.property
  change f (algebraMap B R r) = 0
  rw [het,map_mul,e,zero_mul]

theorem eval_algebraic {R : Type} [CommRing R] [IsDomain R] [Algebra k R] {B : Subalgebra k R}
    {z : J → R} (h : ∀ j, IsAlgebraic B (z j)) (p : MvPolynomial J k) :
    IsAlgebraic B (aeval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,IsScalarTower.algebraMap_apply k B R]
    exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul,aeval_X]; exact hp.mul (h i)

theorem algebraic_preserves {B : Subalgebra k (Laurent ℂ (I → ℤ))}
    (hf : ∀ b ∈ B, atOne k b = 0 → b = 0) {z : J → Laurent ℂ (I → ℤ)} {a : J → ℂ}
    (h : ∀ j, IsAlgebraic B (z j)) (e : ∀ i, atOne k (z i) = a i) :
    ∀ t, Preserves k a (fun i ↦ evalT t (z i)) := by
  intro t p hp
  rw [← comp_aeval,AlgHom.comp_apply]
  have he : atOne k (aeval z p) = 0 := by
    rw [← AlgHom.comp_apply,comp_aeval]
    simpa only [e] using hp
  rw [specialize_zero (atOne k) hf (eval_algebraic h p) he,map_zero]

end GammaPeriods.Descent

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ} [NeZero N] {x : Bool → ℂ}


abbrev Lor (N : ℕ) := Laurent ℂ (U N → ℤ)

omit [NeZero N] in
theorem member_alg (B : Subalgebra k (Lor N)) (b : Lor N) (hb : b ∈ B) :
    IsAlgebraic B b := isAlgebraic_algebraMap (⟨b,hb⟩ : B)

/-- The algebraic closure of the ring of moving periods in the Laurent ring
is stable under tensor products and taking the dual of a line. -/
def algebraicLines (B : Subalgebra k (Lor N))
    (hB : ∀ j, single (weight N j) (scalar N j) ∈ B) : Lines N where
  line x w := x ≠ 0 ∧ (Distribution.analytic N).line x w ∧
    ∃ d : U N → ℤ, (∀ i, (d i : ℚ) = w i) ∧ IsAlgebraic B (single d x)
  scalar a ha := by
    refine ⟨(map_ne_zero _).mpr ha,(Distribution.analytic N).scalar a ha,0,by simp,?_⟩
    exact member_alg B _ (B.algebraMap_mem a)
  tensor := by
    rintro x y v w ⟨hx,hx',d,hd,fx⟩ ⟨hy,hy',e,he,fy⟩
    refine ⟨mul_ne_zero hx hy,(Distribution.analytic N).tensor hx' hy',d+e,
      fun i ↦ by simp [hd,he],?_⟩
    simpa only [single_mul_single] using fx.mul fy
  dual := by
    rintro x v ⟨hx,hx',d,hd,fx⟩
    refine ⟨inv_ne_zero hx,(Distribution.analytic N).dual hx',-d,fun i ↦ by simp [hd],?_⟩
    apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (single_ne_zero.mpr hx)) fx
    rw [single_mul_single,add_neg_cancel,mul_inv_cancel₀ hx,← one_def]
    exact isAlgebraic_one
  tate := ⟨piC_ne,(Distribution.analytic N).tate,1,by simp,member_alg B _ (hB none)⟩
  fermat j hj hl := ⟨beta_ne (NeZero.pos _) hj,(Distribution.analytic N).fermat j hj hl,
    carry N j,fun _ ↦ rfl,member_alg B _ (hB (some ⟨j,Finset.mem_Ico.mpr ⟨hj,by omega⟩⟩))⟩
  hodge h := (Distribution.analytic N).hodge h.2.1

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ} [NeZero N] {x : Bool → ℂ}


theorem algebraic_rep (B : Subalgebra k (Lor N))
    (hB : ∀ j, single (weight N j) (scalar N j) ∈ B) (hn : 2 ≤ N)
    {c : Weights.Char N} (r : realizes c) (v : D N) :
    IsAlgebraic B (single v.val (value c v)) := by
  obtain ⟨n,h,_,_,d,hd,ha⟩ := (algebraicLines B hB).rep_rad hn r v
  have e : d = n • v.val := by
    funext i
    apply Int.cast_injective (α := ℚ)
    rw [hd]
    simp [embed]
  apply IsAlgebraic.of_pow h
  rw [single_pow,← e]
  exact ha

open MvPolynomial

theorem joint_inj {J I : Type} {z : J → Laurent ℂ (I → ℤ)}
    {a : J → ℂ} (h : Preserves k a z) (e : ∀ j, atOne k (z j) = a j) :
    ∀ b ∈ (aeval (R := k) z).range, atOne k b = 0 → b = 0 := by
  rintro _ ⟨p,rfl⟩ hp
  change atOne k (aeval z p) = 0 at hp
  rw [← AlgHom.comp_apply,comp_aeval] at hp
  apply h p
  simpa only [e] using hp

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ} [NeZero N] {x : Bool → ℂ}


/-- Simultaneous transformations of two periods, π and holomorphic Fermat lines. -/
def JointMotion (P : Subalgebra k ℂ) (N : ℕ) [NeZero N] : Prop :=
  ∀ a : Bool → ℂ, (∀ i, a i ∈ P) → ∃ b : Bool → Lor N,
    (∀ i, atOne k (b i) = a i) ∧ (∀ i w, w ∈ (b i).coeff.support → 0 ≤ w) ∧
    ∀ t, Preserves k (Sum.elim a (scalar N))
      (Sum.elim (fun i ↦ evalT t (b i)) (fun j ↦ scalar N j * monomial (weight N j) t))

variable [Fact (2 < N)] {c : Weights.Char N} {P : Subalgebra k ℂ}

theorem JointMotion.effective (H : JointMotion P N) (r : realizes c) :
    EffectiveOrbit P c (positive N) := by
  intro x hx y hy
  let a : Bool → ℂ := fun i ↦ if i then x else y
  obtain ⟨b,ho,hs,h⟩ := H a (by intro i; cases i <;> simp [a,hx,hy])
  let z := Sum.elim b (fun j ↦ single (weight N j) (scalar N j))
  let B := (MvPolynomial.aeval (R := k) z).range
  have hz (i) : z i ∈ B := ⟨MvPolynomial.X i,MvPolynomial.aeval_X _ i⟩
  have he (i) : atOne k (z i) = Sum.elim a (scalar N) i := by
    cases i <;> simp [z,ho]
  have hp : Preserves k (Sum.elim a (scalar N)) z := by
    apply torus_relation
    intro t
    have e : (fun i ↦ evalT t (z i)) =
        Sum.elim (fun i ↦ evalT t (b i)) (fun j ↦ scalar N j * monomial (weight N j) t) := by
      funext i
      cases i <;> simp [z,evalT_single]
    rw [e]
    exact h t
  let Z := Sum.elim b (fun v : D N ↦ single v.val (value c v))
  have ha (i) : IsAlgebraic B (Z i) := by
    cases i with
    | inl i => exact member_alg B _ (hz (Sum.inl i))
    | inr v => exact algebraic_rep B (fun j ↦ hz (Sum.inr j)) (Fact.out (p := 2 < N)).le r v
  have eZ (i) : atOne k (Z i) = Sum.elim a (value c) i := by
    cases i <;> simp [Z,ho]
  have ht (t) : Preserves k (Sum.elim a (value c))
      (Sum.elim (fun i ↦ evalT t (b i)) (fun v ↦ value c v * monomial v.val t)) := by
    have e : (fun i ↦ evalT t (Z i)) =
        Sum.elim (fun i ↦ evalT t (b i)) (fun v ↦ value c v * monomial v.val t) := by
      funext i
      cases i <;> simp [Z,evalT_single]
    rw [← e]
    exact algebraic_preserves (joint_inj hp he) ha eZ t
  have fg := AddGroup.fg_iff_addMonoid_fg.mp
    (Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_basis (basis (N := N))))
  obtain ⟨T,H'⟩ := tuple_chart a b fg ho ht
  obtain ⟨u,hu,eu⟩ := H' true
  obtain ⟨v,hv,_⟩ := H' false
  exact ⟨T,u,v,hu,hv,by rw [eu]; exact hs true⟩

end GammaPeriods.Fermat
