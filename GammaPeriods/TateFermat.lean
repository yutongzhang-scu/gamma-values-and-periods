import GammaPeriods.Grading
import GammaPeriods.Krull

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ}

abbrev Idx (N : ℕ) := Option ↥(Finset.Ico 1 (N-1))

def scalar (N : ℕ) : Idx N → ℂ
  | none => Real.pi
  | some j => beta N j.val

/-- Only one grading, the Tate line and the holomorphic Fermat lines. -/
abbrev Single (N : ℕ) (x : Bool → ℂ) :=
  GradedSystem x (scalar N) (fun _ (_ : Unit) ↦ (1 : ℤ))

theorem at_pow {A : Subalgebra k ℂ} {f : A →ₐ[k] ℂ} {x y : ℂ}
    (h : At f x y) (n : ℕ) : At f (x^n) (y^n) := by
  induction n with
  | zero => simpa using At.of_mem f 1
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem at_zpow {A : Subalgebra k ℂ} {f : A →ₐ[k] ℂ} {x y : ℂ}
    (h : At f x y) (hy : y ≠ 0) (n : ℤ) : At f (x^n) (y^n) := by
  cases n with
  | ofNat n => simpa using at_pow h n
  | negSucc n =>
    rw [zpow_negSucc,zpow_negSucc]
    exact (at_pow h _).inv (pow_ne_zero _ hy)

def tuple (x : Bool → ℂ) (N : ℕ) : Bool ⊕ Idx N ⊕ Bool → ℂ :=
  Sum.elim x (Sum.elim (scalar N) (fun i ↦ if i then Real.pi else (↑Real.pi : ℂ)⁻¹))

def moving (b : Bool → Laurent ℂ (Unit → ℤ)) (N : ℕ) :
    Bool ⊕ Idx N ⊕ Bool → Laurent ℂ (Unit → ℤ) :=
  Sum.elim b (Sum.elim (fun i ↦ single 1 (scalar N i)) (fun i ↦
    if i then single 1 (↑Real.pi) else single (-1) (↑Real.pi : ℂ)⁻¹))

theorem keep {x : Bool → ℂ} {b : Bool → Laurent ℂ (Unit → ℤ)}
    (h : ∀ t, Preserves k (Sum.elim x (scalar N)) (Sum.elim (fun i ↦ evalT t (b i))
      (fun r ↦ scalar N r * monomial 1 t))) :
    Preserves k (tuple x N) (moving b N) := by
  apply torus_relation
  intro t
  obtain ⟨f,hf⟩ := (h t).specialize
  have hz (i) := hf (MvPolynomial.X i)
  simp only [MvPolynomial.aeval_X] at hz
  apply At.preserves (f := f)
  rintro (i|r|j)
  · exact hz (Sum.inl i)
  · simpa only [moving,tuple,Sum.elim_inr,Sum.elim_inl,evalT_single] using hz (Sum.inr r)
  · have ht := hz (Sum.inr none)
    change At f (↑Real.pi) (↑Real.pi * monomial 1 t) at ht
    cases j
    · have e : monomial (-1 : Unit → ℤ) t = (monomial 1 t)⁻¹ := by simp [monomial]
      simp only [moving,tuple,Sum.elim_inr,Bool.false_eq_true,ite_false,evalT_single,e]
      rw [← mul_inv]
      exact ht.inv (mul_ne_zero piC_ne ((Group.isUnit t).map (monomial 1)).ne_zero)
    · simpa [moving,tuple] using ht

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ}

open MvPolynomial

def ev : (Unit → ℤ) →+ ℤ := Pi.evalAddMonoidHom _ ()

theorem chart_of_motion {x : Bool → ℂ} (b : Bool → Laurent ℂ (Unit → ℤ))
    (ho : ∀ i, atOne k (b i) = x i)
    (hs : ∀ i v, v ∈ (b i).coeff.support → 0 ≤ v)
    (h : ∀ t, Preserves k (Sum.elim x (scalar N)) (Sum.elim (fun i ↦ evalT t (b i))
      (fun r ↦ scalar N r * Descent.monomial 1 t))) :
    ∃ T : Chart k piChar, ∃ a b : T.A, (a : ℂ) = x true ∧ (b : ℂ) = x false ∧
    (∀ w ∈ (T.move a).coeff.support, 0 ≤ w) ∧
    (∀ j : ℕ, 0 < j → j+1 < N → ∃ z : T.A, T.move z = single 1 (beta N j)) := by
  classical
  let a := tuple x N
  let u := moving b N
  obtain ⟨f,hf⟩ := (keep (N := N) h).exists_map
  let R := (aeval (R := k) a).range
  let e : R →ₐ[k] Laurent ℂ ℤ := (mapDomainAlgHom k ℂ ev).comp f
  let r (i) : R := (aeval a).rangeRestrict (X i)
  have hr (i) : (r i : ℂ) = a i := aeval_X _ _
  have he (i) : e (r i) = mapDomain ev (u i) := by
    simp only [e,r,a,AlgHom.comp_apply,hf,aeval_X,mapDomainAlgHom_apply,u]
  have ht : Algebra.FiniteType k R := by
    rw [show R = Algebra.adjoin k (Set.range a) from (Algebra.adjoin_range_eq_range_aeval _ _).symm]
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range a)
  have hone (v : R) : atOne k (e v) = v.val := by
    obtain ⟨p,rfl⟩ := AlgHom.rangeRestrict_surjective (aeval (R := k) a) v
    change ((atOne k).comp e) ((aeval a).rangeRestrict p) = aeval a p
    have eq : ((atOne k).comp e).comp (aeval a).rangeRestrict = aeval a := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X]
      change atOne k (e (r i)) = _
      rw [he]
      rcases i with i|i|i
      · change atOne k (mapDomain ev (b i)) = x i
        rw [← ho i]
        generalize b i = v
        induction v using AddMonoidAlgebra.induction with
        | zero => simp
        | single_add a c v _ _ ih => simp only [mapDomain_add,map_add,mapDomain_single,ih,atOne_single]
      · simp only [u,moving,a,tuple,Sum.elim_inr,Sum.elim_inl,mapDomain_single,atOne_single]
      · cases i <;> simp only [u,moving,a,tuple,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true,mapDomain_single,atOne_single]
    exact DFunLike.congr_fun eq p
  have gen (v : (⊤ : AddSubgroup ℤ)) : ∃ t : R, e t = single v.val (value piChar v) := by
    rw [piChar_apply]
    generalize v.val = n
    cases n with
    | ofNat n =>
      refine ⟨r (Sum.inr (Sum.inr true)) ^ n,?_⟩
      rw [map_pow,he]
      change mapDomain ev (single 1 (↑Real.pi : ℂ)) ^ n = _
      rw [mapDomain_single,single_pow]
      congr 1
      · simp [ev]
    | negSucc n =>
      refine ⟨r (Sum.inr (Sum.inr false)) ^ (n+1),?_⟩
      rw [map_pow,he]
      change mapDomain ev (single (-1) (↑Real.pi : ℂ)⁻¹) ^ (n+1) = _
      rw [mapDomain_single,single_pow,inv_pow,zpow_negSucc]
      congr 1
      simp [ev]
      omega
  refine ⟨⟨R,ht,e,hone,gen⟩,r (Sum.inl true),r (Sum.inl false),
    hr (Sum.inl true),hr (Sum.inl false),?_,?_⟩
  · intro w hw
    change w ∈ (e (r _)).coeff.support at hw
    rw [he,coeff_mapDomain] at hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    exact hs true v hv ()
  · intro j hj hl
    let i : Idx N := some ⟨j,Finset.mem_Ico.mpr ⟨hj,by omega⟩⟩
    refine ⟨r (Sum.inr (Sum.inl i)),?_⟩
    change e (r _) = _
    rw [he]
    exact mapDomain_single

theorem chart {x : Bool → ℂ} (S : Single N x) (O : S.A.O) :
    ∃ T : Chart k piChar, ∃ a b : T.A, (a : ℂ) = x true ∧ (b : ℂ) = x false ∧
    (∀ w ∈ (T.move a).coeff.support, 0 ≤ w) ∧
    (∀ j : ℕ, 0 < j → j+1 < N → ∃ z : T.A, T.move z = single 1 (beta N j)) := by
  obtain ⟨b,ho,hs,h⟩ := S.motion O
  exact chart_of_motion b ho hs h

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ}

open Tower

structure Input where
  allowed : Absolute → Prop
  present : ∀ N, 2 < N → ∀ x : Bool → ℂ, (∀ i, x i ∈ periods) →
    ∃ S : Single N x, allowed S.A

def Input.Orbit (C : Input) : Prop := ∀ A, C.allowed A → A.O

namespace Input
variable (C : Input) (O : C.Orbit)
include O

theorem level (hn : 2 < N) : TateOrbit periods ∧ FermatOrbit periods N := by
  have e (a : ℂ) (ha : a ∈ periods) (b : ℂ) (hb : b ∈ periods) :
      ∃ T : Chart k piChar, ∃ u v : T.A, (u : ℂ) = a ∧ (v : ℂ) = b ∧
      (∀ w ∈ (T.move u).coeff.support, 0 ≤ w) ∧
      (∀ j : ℕ, 0 < j → j+1 < N → ∃ z : T.A, T.move z = single 1 (beta N j)) := by
    let x : Bool → ℂ := fun i ↦ if i then a else b
    obtain ⟨S,h⟩ := C.present N hn x (by intro i; cases i <;> simp [x,ha,hb])
    exact chart S (O _ h)
  constructor <;> intro a ha b hb <;> obtain ⟨T,u,v,hu,hv,hs,h⟩ := e a ha b hb
  · exact ⟨T,u,v,hu,hv,hs⟩
  · exact ⟨T,u,v,hu,hv,h⟩

theorem tate : TateOrbit periods := (C.level O (show 2 < 3 by decide)).1

theorem tower : GammaTowerInput periods where
  beta n _ := beta_periods n
  orbit n hn := by
    rcases hn.eq_or_lt with e|h
    · subst n
      exact tate_fermat_two (C.tate O)
    · exact (C.level O h).2

/-- Theorem 1.1 does not require realization of arbitrary CM types. -/
theorem first : First periods := GammaPeriods.first (C.tower O) (C.tate O)

def profinite : Gal(allGamma periods / Fr periods) ≃ₜ* limit periods :=
  allGammaHomeomorph (C.tower O)

end Input
end GammaPeriods.Fermat
