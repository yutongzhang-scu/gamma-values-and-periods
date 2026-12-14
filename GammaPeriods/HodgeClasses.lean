import GammaPeriods.Cyclotomic
import GammaPeriods.Necessary

noncomputable section
namespace GammaPeriods.Cyclotomic
open Weights Descent Fermat KZ
variable {N : ℕ} [NeZero N] [Fact (2 < N)]

/-- Coordinates of an ambient tensor of abelian cohomology, with the
Tate twist included. M is the Betti-to-de Rham comparison matrix. -/
structure Ambient where
  n : ℕ
  M : Matrix (Fin n) (Fin n) ℂ
  hodge : (Fin n → ℚ) → Prop
  absolute : (Fin n → ℚ) → Prop

def Ambient.dR (A : Ambient) (v : Fin A.n → ℚ) : Fin A.n → ℂ :=
  A.M.mulVec (fun i ↦ (v i : ℂ))

/-- The two implications used from Deligne, limited to a given collection
of ambient spaces. No period values or pairs of lines occur in them. -/
structure Deligne (S : Set Ambient) : Prop where
  hodge : ∀ A ∈ S, ∀ v, A.hodge v → A.absolute v
  descent : ∀ A ∈ S, ∀ v, A.absolute v → ∀ i, ∃ a : k, algebraMap k ℂ a = A.dR v i

/-- Based E-lines. Tensor and dual bases are taken as the induced bases.
p and q are the two Hodge indices. -/
structure Tensors (N : ℕ) where
  Obj : Type
  P : Obj → ℂ
  nz : ∀ u, P u ≠ 0
  p : Obj → U N → ℤ
  q : Obj → U N → ℤ
  conjugate : ∀ u h, q u h = p u (-h)
  unit : Obj
  unit_P : P unit = 1
  unit_p : p unit = 0
  mul : Obj → Obj → Obj
  tensor : ∀ u v, P (mul u v) = P u * P v
  tensor_p : ∀ u v, p (mul u v) = p u + p v
  dual : Obj → Obj
  dual_P : ∀ u, P (dual u) = (P u)⁻¹
  dual_p : ∀ u, p (dual u) = -p u
  tate : Obj
  tau : P tate = 2 * Real.pi * Complex.I
  twist : p tate = 1

/-- Realization of the rational E-basis vector in a tensor construction
via algebraic projectors, polarization and Künneth. The functional reads
its coordinate at the distinguished embedding. -/
structure Inclusion (T : Tensors N) (S : Set Ambient) (u : T.Obj) where
  A : Ambient
  member : A ∈ S
  v : Fin A.n → ℚ
  row : Fin A.n → k
  degree : (∀ h, T.p u h = 0 ∧ T.q u h = 0) → A.hodge v
  comparison : ∑ i, algebraMap k ℂ (row i) * A.dR v i = (T.P u)⁻¹

def AlgebraicProjectors (T : Tensors N) (S : Set Ambient) : Prop :=
  ∀ u : T.Obj, Nonempty (Inclusion T S u)

variable {S : Set Ambient} {T : Tensors N}

omit [NeZero N] [Fact (2 < N)] in
theorem lemma_4_1 (P : AlgebraicProjectors T S) (D : Deligne S) {u v : T.Obj}
    (h : T.p u = T.p v) : ∃ a : k, a ≠ 0 ∧ T.P u / T.P v = algebraMap k ℂ a := by
  let w := T.mul v (T.dual u)
  obtain ⟨B⟩ := P w
  have hp : T.p w = 0 := by simp [w,T.tensor_p,T.dual_p,h]
  have hv : B.A.hodge B.v :=
    B.degree fun i ↦ by rw [T.conjugate, hp]; exact ⟨rfl,rfl⟩
  choose b hb using D.descent B.A B.member B.v (D.hodge B.A B.member B.v hv)
  let a := ∑ i, B.row i * b i
  have eq : T.P u / T.P v = algebraMap k ℂ a := by
    simp only [a,map_sum,map_mul,hb]
    rw [B.comparison,show w = T.mul v (T.dual u) from rfl,T.tensor,T.dual_P,mul_inv,inv_inv,div_eq_mul_inv,mul_comm]
  refine ⟨a,fun e ↦ div_ne_zero (T.nz u) (T.nz v) ?_,eq⟩
  rw [eq,e,map_zero]

/-- A finite effective comparison matrix. -/
structure Effective where
  n : ℕ
  M : Matrix (Fin n) (Fin n) ℂ

def HMS (E : Set Effective) : Prop :=
  ∀ A ∈ E, ∀ i j, A.M i j ∈ periods

theorem HMS.pair {E : Set Effective} (H : HMS E) {A : Effective}
    (h : A ∈ E) (a : Pairing (Fin A.n)) : a.read (a.vector A.M) ∈ periods := by
  unfold Pairing.read Pairing.vector
  apply Subalgebra.sum_mem
  intro i _
  apply periods.mul_mem (periods.algebraMap_mem _)
  change (∑ j, A.M i j * algebraMap k ℂ (a.col j)) ∈ periods
  exact Subalgebra.sum_mem _ fun j _ ↦ periods.mul_mem (H A h i j) (periods.algebraMap_mem _)

/-- Effective H¹ of a CM abelian variety with a based E-action. -/
structure CMModel (T : Tensors N) (E : Set Effective) where
  A : Effective
  member : A ∈ E
  line : T.Obj
  a : Pairing (Fin A.n)
  basis : Fin A.n → k
  normalized : a.read (fun i ↦ algebraMap k ℂ (basis i)) = 1
  compare : a.vector A.M = T.P line • (fun i ↦ algebraMap k ℂ (basis i))

def Milne (T : Tensors N) (E : Set Effective) : Prop :=
  ∀ Φ : Set (U N), (∀ h, h ∈ Φ ↔ -h ∉ Φ) →
    ∃ M : CMModel T E, ∀ h, (h ∈ Φ → T.p M.line h = 1) ∧ (h ∉ Φ → T.p M.line h = 0)

omit [NeZero N] in
theorem realize_type {E : Set Effective} (M : Milne T E) (H : HMS E) (i : Types N) :
    ∃ u : T.Obj, T.p u = i.val.val ∧ T.P u ∈ periods := by
  let Φ := {h | i.val.val h = 1}
  have sel (h : U N) : h ∈ Φ ↔ -h ∉ Φ := by
    change i.val.val h = 1 ↔ i.val.val (-h) ≠ 1
    have := i.property.1 h
    have := i.property.2 h
    omega
  obtain ⟨B,h⟩ := M Φ sel
  refine ⟨B.line,?_,?_⟩
  · funext j
    rcases i.property.1 j with e|e
    · exact ((h j).2 (show i.val.val j ≠ 1 by omega)).trans e.symm
    · exact ((h j).1 e).trans e.symm
  · have he := H.pair B.member B.a
    rwa [B.compare, Pairing.read_smul, B.normalized, one_mul] at he

/-- Gross's diagonal basis and the H¹ realization via the Jacobian.
The last map supplies the algebraic Betti functional of a closed chain.
Only its unscaled integral occurs here. -/
structure CurveModel (T : Tensors N) where
  ζ : ℂ
  primitive : IsPrimitiveRoot ζ N
  n : ℕ
  diag : Diagonal N ζ (Fin n → ℂ)
  H : Submodule ℂ (Fin n → ℂ) → ℤ
  forms : ∀ i, H (Submodule.span ℂ {diag.B i}) = i.first
  realize : ∀ j : ℕ, ∀ (hj : 0 < j) (hl : j+1 < N),
    ∀ z : Chain N, boundary N z = 0 →
    (∀ σ ∈ z.support, ∃ a b : ℂ, ∃ (ha : a ^ N = 1) (hb : b ^ N = 1),
      σ = simplex (NeZero.pos N) ha hb) →
    ∃ u : T.Obj, ∃ a : k, evaluate N j z = algebraMap k ℂ a * T.P u ∧
      ∀ h, T.p u h = H (LinearMap.range (diag.project (atEmbedding hj hl h)))
  rebase : ∀ u : T.Obj, ∀ a : k, a ≠ 0 →
    ∃ v : T.Obj, T.P v = algebraMap k ℂ a * T.P u ∧ T.p v = T.p u

/-- All inputs used for the CM construction, independent of (O) and (U). -/
structure Data (N : ℕ) [NeZero N] where
  T : Tensors N
  S : Set Ambient
  project : AlgebraicProjectors T S
  deligne : Deligne S
  E : Set Effective
  hms : HMS E
  milne : Milne T E
  fermat : CurveModel T

namespace Data
variable (D : Data N)

def comparison : Comparison N where
  Obj := D.T.Obj
  P := D.T.P
  nz := D.T.nz
  p := D.T.p
  unit := D.T.unit
  unit_P := D.T.unit_P
  unit_p := D.T.unit_p
  mul := D.T.mul
  tensor := D.T.tensor
  tensor_p := D.T.tensor_p
  dual := D.T.dual
  dual_P := D.T.dual_P
  dual_p := D.T.dual_p
  tate := D.T.tate
  tau := D.T.tau
  twist := D.T.twist
  root := D.fermat.ζ
  primitive := D.fermat.primitive
  absolute u v h := by
    obtain ⟨b,hb,he⟩ := lemma_4_1 D.project D.deligne h
    refine ⟨1,b,one_ne_zero,hb,?_⟩
    rw [map_one,one_mul,mul_comm]
    exact (div_eq_iff (D.T.nz _)).mp he
  curve j hj hl z hz hn hs := by
    obtain ⟨u,a,ha,hw⟩ := D.fermat.realize j hj hl z hz hs
    obtain ⟨v,hv,he⟩ := D.fermat.rebase u a (fun e ↦ hn (by simp [ha,e]))
    exact ⟨v,hv.trans ha.symm,fun h ↦ by
      rw [he,hw,Diagonal.line _ D.fermat.primitive,D.fermat.forms]⟩
  cm i := (realize_type D.milne D.hms i).choose
  type i := (realize_type D.milne D.hms i).choose_spec.1
  effective i := (realize_type D.milne D.hms i).choose_spec.2

include D in
theorem typePeriods : TypePeriods N := by
  obtain ⟨c,r⟩ := choice (N := N)
  have hn := (Fact.out (p := 2 < N)).le
  intro v hv
  exact ⟨value c v,D.comparison.lines.types hn D.comparison.family.types r v hv,
    value_ne c v,(Distribution.analytic N).rep_rad hn r v⟩

end Data

end GammaPeriods.Cyclotomic
