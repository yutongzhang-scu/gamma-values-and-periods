import GammaPeriods.Monodromy
import GammaPeriods.Filtration

noncomputable section
namespace GammaPeriods.Frobenius
open Matrix
variable {J Γ : Type} [Fintype J] [DecidableEq J] [Group Γ]

/-- For an invariant subspace in finite dimension, the inverse of an
invertible operator preserves it too. -/
theorem inverse_closed {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) (hA : Function.Injective A)
    (K : Submodule ℂ V) (hK : ∀ v ∈ K, A v ∈ K)
    (v : V) (h : A v ∈ K) : v ∈ K := by
  have i : Function.Injective (A.restrict hK) :=
    fun _ _ e ↦ Subtype.ext (hA (congrArg Subtype.val e))
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective i ⟨A v,h⟩
  exact hA (show A x.val = A v from congrArg Subtype.val hx) ▸ x.property

/-- An equivariant presentation of an associated graded space by E₁.
No condition on eigenvalues of the quotient is imposed. -/
structure Page (A : Matrix J J ℂ) (P Q : Submodule ℂ (J → ℂ)) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  T : Module.End ℂ V
  Z : Submodule ℂ V
  invariant : ∀ z ∈ Z, T z ∈ Z
  proj : V →ₗ[ℂ] (J → ℂ)
  onto : ∀ v ∈ P, ∃ z ∈ Z, v - proj z ∈ Q
  stable : ∀ v ∈ Q, A *ᵥ v ∈ Q
  equivariant : ∀ z ∈ Z, A *ᵥ proj z - proj (T z) ∈ Q

attribute [instance] Page.add Page.mod Page.finite

omit [DecidableEq J] in
theorem Page.inherits {A : Matrix J J ℂ} {P Q : Submodule ℂ (J → ℂ)} (E : Page A P Q)
    {v : J → ℂ} (hv : v ∈ P) {c : ℂ} (h : A *ᵥ v - c • v ∈ Q) (hn : v ∉ Q) :
    ∃ z : E.V, z ≠ 0 ∧ E.T z = c • z := by
  by_contra! he
  let D := E.T - c • (1 : Module.End ℂ E.V)
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    exact Classical.byContradiction fun e ↦ he z e (sub_eq_zero.mp hz)
  obtain ⟨z,hz,hv'⟩ := E.onto _ hv
  let K := E.Z ⊓ Q.comap E.proj
  have lift (w : E.V) (hw : w ∈ E.Z) (x : J → ℂ)
      (hx : x - E.proj w ∈ Q) (ha : A *ᵥ x - c • x ∈ Q) : D w ∈ K := by
    refine ⟨E.Z.sub_mem (E.invariant _ hw) (E.Z.smul_mem _ hw),?_⟩
    change E.proj (E.T w - c • w) ∈ Q
    have e := Q.sub_mem (Q.sub_mem ha (E.stable _ hx)) (E.equivariant w hw)
    have f := Q.add_mem e (Q.smul_mem c hx)
    rw [map_sub,map_smul]
    rw [mulVec_sub,smul_sub] at f
    convert f using 1
    abel
  have kh (w) (hw : w ∈ K) : D w ∈ K :=
    lift w hw.1 0 (by simpa using Q.neg_mem (show E.proj w ∈ Q from hw.2)) (by simp)
  have hz' := inverse_closed D inj K kh z (lift z hz v hv' h)
  exact hn ((Q.sub_mem_iff_left (show E.proj z ∈ Q from hz'.2)).mp hv')

/-- A subquotient of the permutation representation on the connected
components of the intersections in degree zero. -/
structure Components (ρ : Γ →* Matrix J J ℂ) (U : Subgroup Γ)
    (W : Submodule ℂ (J → ℂ)) where
  I : Type
  [fin : Fintype I]
  perm : U → Equiv.Perm I
  Z : Submodule ℂ (I → ℂ)
  project : (I → ℂ) →ₗ[ℂ] (J → ℂ)
  onto : ∀ v ∈ W, ∃ z ∈ Z, project z = v
  commute : ∀ g : U, ∀ z ∈ Z, ρ g.val *ᵥ project z = project (z ∘ perm g)

attribute [instance] Components.fin

namespace Components
variable {ρ : Γ →* Matrix J J ℂ} {U : Subgroup Γ} [U.FiniteIndex]
    {W : Submodule ℂ (J → ℂ)} (E : Components ρ U W)

def last (h : ∀ γ ∈ U, ρ γ ∈ Monodromy.component ρ) :
    Last (Monodromy.component ρ) W := by
  let f : U → Monodromy.component ρ := fun g ↦ ⟨_,h g g.property⟩
  let g : Set.range f → U := fun x ↦ x.property.choose
  choose z hz he using fun v : W ↦ E.onto v v.property
  refine {
    irr := Monodromy.irreducible ρ
    D := Set.range f
    dense := ?_
    I := E.I
    perm := fun x ↦ E.perm (g x)
    lift := z
    project := E.project
    equivariant := ?_ }
  · intro u hu
    obtain ⟨p,hp⟩ := Monodromy.polynomial (G := Monodromy.component ρ) u
    apply Subtype.ext
    funext x
    change u.val x = 0
    rw [← hp]
    apply x.property.2 U inferInstance p
    rintro _ ⟨t,rfl⟩
    exact (hp (f t)).trans (hu _ ⟨t,rfl⟩)
  · intro x v
    have ex : f (g x) = x.val := x.property.choose_spec
    have e := E.commute (g x) _ (hz v)
    rw [he] at e
    rw [← ex]
    exact e

end Components

/-- Geometric Frobenius and its commuting semisimple part. -/
structure Jordan (A : Matrix J J ℂ) where
  B : (Matrix J J ℂ)ˣ
  a : J → ℂ
  commute : Commute A (conjugate B a)
  nil : IsNilpotent (A - conjugate B a)

/-- Standard Jordan decomposition in a linear algebraic group, only
for the connected groups that occur in the proof. -/
def JordanClosure (ρ : Γ →* Matrix J J ℂ) : Prop :=
  ∀ γ, ρ γ ∈ Monodromy.component ρ → ∀ E : Jordan (ρ γ),
    conjugate E.B E.a ∈ Monodromy.component ρ

/-- Reindex the filtration of each direct summand by j = d - p.
T is the semisimple part on each page, by functoriality. -/
structure Reduction (ρ : Γ →* Matrix J J ℂ) (U : Subgroup Γ) where
  γ : U
  size : ℕ
  large : 1 < size
  Jd : Jordan (ρ γ.val)
  d : ℕ
  F : ℕ → Submodule ℂ (J → ℂ)
  start : F 0 = ⊤
  page : ∀ p, p < d → Page (conjugate Jd.B Jd.a) (F p) (F (p+1))
  last : Components ρ U (F d)

/-- Weil II for the direct sums of smooth strata, before taking subquotients. -/
def Weil {ρ : Γ →* Matrix J J ℂ} {U : Subgroup Γ} (E : Reduction ρ U) : Prop :=
  ∀ p (hp : p < E.d) (z : (E.page p hp).V) (c : ℂ),
    z ≠ 0 → (E.page p hp).T z = c • z →
    ∃ w : ℕ, E.d - p ≤ w ∧ ‖c‖ = Real.sqrt E.size ^ w

namespace Reduction
variable {ρ : Γ →* Matrix J J ℂ} {U : Subgroup Γ} (E : Reduction ρ U)

theorem large_q : 1 < Real.sqrt E.size := by
  rw [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff (by norm_num : (0:ℝ) ≤ 1)]
  exact_mod_cast E.large

theorem weight (h : Weil E) (p) (hp : p < E.d)
    (v) (hv : v ∈ E.F p) (c : ℂ)
    (e : conjugate E.Jd.B E.Jd.a *ᵥ v - c • v ∈ E.F (p+1))
    (hn : v ∉ E.F (p+1)) :
    ∃ w : ℕ, E.d - p ≤ w ∧ ‖c‖ = Real.sqrt E.size ^ w := by
  obtain ⟨z,hz,he⟩ := (E.page p hp).inherits hv e hn
  exact h _ hp z c hz he

theorem eigen (i : J) :
    conjugate E.Jd.B E.Jd.a *ᵥ E.Jd.B.val.col i = E.Jd.a i • E.Jd.B.val.col i := by
  rw [← mulVec_single_one,mulVec_mulVec,conjugate,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one,
    ← mulVec_mulVec,diagonal_mulVec_single,mul_one,← mulVec_smul,← Pi.single_smul',smul_eq_mul,mul_one]

end Reduction

namespace Reduction
variable {ρ : Γ →* Matrix J J ℂ} {U : Subgroup Γ} [U.FiniteIndex] (E : Reduction ρ U)

theorem weights (h : Weil E) (hj : JordanClosure ρ)
    (hU : ∀ γ ∈ U, ρ γ ∈ Monodromy.component ρ) (i : J) :
    ∃ w : ℕ, ‖E.Jd.a i‖ = Real.sqrt E.size ^ w := by
  let v := E.Jd.B.val.col i
  have hv : v ≠ 0 := by
    have e : (↑E.Jd.B⁻¹ : Matrix J J ℂ) *ᵥ v = Pi.single i 1 := by
      unfold v
      rw [← mulVec_single_one,mulVec_mulVec,Units.inv_mul,one_mulVec]
    intro hz
    have eq := congrFun e i
    simp [hz] at eq
  by_contra hn
  have all (p) (hp : p ≤ E.d) : v ∈ E.F p := by
    induction p with
    | zero => rw [E.start]; trivial
    | succ p ih =>
      by_contra hv'
      obtain ⟨w,_,e⟩ := E.weight h p hp v (ih (by omega)) _
        (by rw [show conjugate _ _ *ᵥ v = E.Jd.a i • v from E.eigen i,sub_self]; simp) hv'
      exact hn ⟨w,e⟩
  have e := (E.last.last hU).fixed ⟨_,hj _ (hU _ E.γ.property) E.Jd⟩ ⟨v,all E.d le_rfl⟩
  change conjugate E.Jd.B E.Jd.a *ᵥ v = v at e
  have he : E.Jd.a i = 1 := smul_left_injective ℂ hv
    ((E.eigen i).symm.trans (e.trans (one_smul ℂ v).symm))
  exact hn ⟨0,by rw [he,norm_one,pow_zero]⟩

def filtered (h : Weil E) (hj : JordanClosure ρ)
    (hU : ∀ γ ∈ U, ρ γ ∈ Monodromy.component ρ) :
    Filtered (Monodromy.component ρ) where
  closed := Monodromy.closed ρ
  B := E.Jd.B
  a := E.Jd.a
  member := hj _ (hU _ E.γ.property) E.Jd
  w i := (E.weights h hj hU i).choose
  q := Real.sqrt E.size
  large := E.large_q
  weight i := (E.weights h hj hU i).choose_spec
  d := E.d
  F := E.F
  start := E.start
  bound p hp v hv c he hn := by
    obtain ⟨w,hw,e⟩ := E.weight h p hp v hv c he hn
    rw [e]
    exact pow_le_pow_right₀ E.large_q.le hw
  last := E.last.last hU

end Reduction

end GammaPeriods.Frobenius
