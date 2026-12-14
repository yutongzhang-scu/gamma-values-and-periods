import GammaPeriods.CurveIntegrals
import GammaPeriods.EigenTensor

noncomputable section
namespace GammaPeriods.Cyclotomic
open Weights Fermat Matrix KZ
variable {N : ℕ} [NeZero N] [Fact (2 < N)] {S : Set Ambient} {E : Set Effective} {T : Tensors N}


/-- Allow arbitrary changes of de Rham basis, keeping the Betti basis fixed. -/
def Tensors.based (T : Tensors N) : Tensors N where
  Obj := T.Obj × kˣ
  P u := algebraMap k ℂ u.2.val * T.P u.1
  nz u := mul_ne_zero ((map_ne_zero _).mpr u.2.ne_zero) (T.nz _)
  p u := T.p u.1
  q u := T.q u.1
  conjugate u := T.conjugate u.1
  unit := (T.unit,1)
  unit_P := by simp [T.unit_P]
  unit_p := T.unit_p
  mul u v := (T.mul u.1 v.1,u.2*v.2)
  tensor u v := by simp only [Units.val_mul,map_mul,T.tensor]; ring
  tensor_p _ _ := T.tensor_p _ _
  dual u := (T.dual u.1,u.2⁻¹)
  dual_P u := by simp [T.dual_P,mul_comm]
  dual_p _ := T.dual_p _
  tate := (T.tate,1)
  tau := by simp [T.tau]
  twist := T.twist

omit [NeZero N] [Fact (2 < N)] in
theorem Tensors.rebase (u : T.based.Obj) (a : k) (h : a ≠ 0) :
    ∃ v : T.based.Obj, T.based.P v = algebraMap k ℂ a * T.based.P u ∧
      T.based.p v = T.based.p u := by
  change T.Obj × kˣ at u
  refine ⟨(u.1,Units.mk0 a h * u.2),?_,rfl⟩
  simp [Tensors.based,mul_assoc]

omit [NeZero N] [Fact (2 < N)] in
theorem AlgebraicProjectors.based (h : AlgebraicProjectors T S) :
    AlgebraicProjectors T.based S := by
  intro u
  change T.Obj × kˣ at u
  obtain ⟨B⟩ := h u.1
  refine ⟨⟨B.A,B.member,B.v,fun i ↦ u.2.val⁻¹ * B.row i,B.degree,?_⟩⟩
  simp only [map_mul,map_inv₀,mul_assoc,← Finset.mul_sum,B.comparison,Tensors.based,mul_inv]

/-- Coordinates of the comparison on a CM factor of H¹, before
choosing any functional dual to the Betti basis. -/
structure CMFactor (T : Tensors N) (E : Set Effective) where
  A : Effective
  member : A ∈ E
  u : T.Obj
  b : Fin A.n → k
  d : Fin A.n → k
  nonzero : b ≠ 0
  compare : A.M *ᵥ (fun i ↦ algebraMap k ℂ (d i)) =
    T.P u • (fun i ↦ algebraMap k ℂ (b i))

def CMFactor.model (B : CMFactor T E) : CMModel T.based E := by
  classical
  let i := (Function.ne_iff.mp B.nonzero).choose
  have h : B.b i ≠ 0 := (Function.ne_iff.mp B.nonzero).choose_spec
  refine ⟨B.A,B.member,(B.u,1),⟨Pi.single i (B.b i)⁻¹,B.d⟩,B.b,?_,?_⟩
  · unfold Pairing.read
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same,map_inv₀,inv_mul_cancel₀ ((map_ne_zero _).mpr h)]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  · simpa only [Pairing.vector,Tensors.based,Units.val_one,map_one,one_mul] using B.compare

/-- Milne's existence theorem in the chosen coordinates. -/
def CMTypes (T : Tensors N) (E : Set Effective) : Prop :=
  ∀ Φ : Set (U N), (∀ h, h ∈ Φ ↔ -h ∉ Φ) →
    ∃ B : CMFactor T E, ∀ h, (h ∈ Φ → T.p B.u h = 1) ∧ (h ∉ Φ → T.p B.u h = 0)

omit [NeZero N] [Fact (2 < N)] in
theorem CMTypes.milne (H : CMTypes T E) : Milne T.based E := by
  intro Φ h
  obtain ⟨B,hB⟩ := H Φ h
  exact ⟨B.model,hB⟩

open Fermat.Regular
/-- The H¹ / Jacobian comparison restricted to the diagonal summands.
The de Rham basis is the indicated regular differential. The Betti
basis is defined over k. There is no choice of a cycle here. -/
structure Jacobian (T : Tensors N) where
  ζ : ℂ
  B : CurveH1 N ζ
  label : ∀ i : Hol N, i.val.a = 1 → T.Obj
  betti : ∀ i : Hol N, i.val.a = 1 → Fin B.n → k
  deRham : ∀ (i : Hol N) (ha : i.val.a = 1),
    B.D.form i = T.P (label i ha) • (fun u ↦ algebraMap k ℂ (betti i ha u))
  types : ∀ (i : Hol N) (ha : i.val.a = 1) (h : U N),
    T.p (label i ha) h = B.D.firstIndex (LinearMap.range (B.D.diagonal.project
      (atEmbedding i.val.hb (by have := i.property; omega) h)))

def Jacobian.model (J : Jacobian T) : CurveModel T.based where
  ζ := J.ζ
  primitive := J.B.D.root
  n := J.B.n
  diag := J.B.D.diagonal
  H := J.B.D.firstIndex
  forms := J.B.D.indices
  realize j hj hl z hz hs := by
    obtain ⟨r,hr⟩ := J.B.integrals z hz hs
    let i := firstForm hj hl
    let a := ∑ l, (r l : k) * J.betti i rfl l
    refine ⟨(J.label i rfl,1),a,?_,J.types i rfl⟩
    rw [← hr j hj hl,J.deRham i rfl]
    simp only [a,map_sum,map_mul,map_ratCast,Tensors.based,Units.val_one,map_one,one_mul,
      Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rebase := Tensors.rebase

/-- The inputs for §4. In particular neither an orbit estimate nor
a classification of period values occurs among the fields. -/
structure Motives (N : ℕ) [NeZero N] [Fact (2 < N)] where
  T : Tensors N
  S : Set Ambient
  realize : ∀ u, EigenTensor T S u
  deligne : Deligne S
  E : Set Effective
  hms : HMS E
  milne : CMTypes T E
  jacobian : Jacobian T

def Motives.data (H : Motives N) : Data N where
  T := H.T.based
  S := H.S
  project := AlgebraicProjectors.based (fun u ↦ ⟨(H.realize u).inclusion⟩)
  deligne := H.deligne
  E := H.E
  hms := H.hms
  milne := H.milne.milne
  fermat := H.jacobian.model

end GammaPeriods.Cyclotomic
