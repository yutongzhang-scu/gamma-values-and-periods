import GammaPeriods.HodgeClasses

noncomputable section
namespace GammaPeriods.Cyclotomic
open Weights Fermat KZ
variable {N : ℕ} [NeZero N] [Fact (2 < N)]


/-- Extract one coordinate from a linearly independent family, in
ambient coordinates. No linear independence after base change is needed. -/
theorem read_coordinate {I J : Type} [DecidableEq I] [Fintype J] (v : I → J → k)
    (h : LinearIndependent k v) (a : I) :
    ∃ r : J → k, ∀ b, ∑ j, r j * v b j = if a = b then 1 else 0 := by
  classical
  let W := Submodule.span k (Set.range v)
  let f : W →ₗ[k] k := (Finsupp.lapply a).comp h.repr
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f
  let e := Pi.basisFun k J
  refine ⟨fun j ↦ g (e j),fun b ↦ ?_⟩
  let x : W := ⟨v b,Submodule.subset_span (Set.mem_range_self _)⟩
  have H : g (v b) = (h.repr x) a := DFunLike.congr_fun hg x
  simp only [h.repr_eq_single b x rfl,Finsupp.single_apply,show b = a ↔ a = b from eq_comm] at H
  rw [← H]
  have he := congrArg g (e.sum_repr (v b))
  rw [map_sum] at he
  rw [← he]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul,smul_eq_mul,mul_comm,show e = _ from rfl,Pi.basisFun_repr]

open Matrix

/-- A rational Betti basis element of a rank-one E-space decomposed
along the complex embeddings. Columns d are de Rham eigenvectors
over k. The scalars λ are the comparison in these bases. -/
structure EigenTensor (T : Tensors N) (S : Set Ambient) (u : T.Obj) where
  A : Ambient
  member : A ∈ S
  v : Fin A.n → ℚ
  b : U N → Fin A.n → ℂ
  d : U N → Fin A.n → k
  independent : LinearIndependent k d
  period : U N → ℂ
  identity : period 1 = T.P u
  nz : ∀ i, period i ≠ 0
  split : (fun i ↦ (v i : ℂ)) = ∑ h, b h
  compare : ∀ h, period h • (A.M *ᵥ b h) = fun i ↦ algebraMap k ℂ (d h i)
  bigrading : ℤ → ℤ → Submodule ℂ (Fin A.n → ℂ)
  type : ∀ h, b h ∈ bigrading (T.p u h) (T.q u h)
  hodge : ∀ x : Fin A.n → ℚ, (fun i ↦ (x i : ℂ)) ∈ bigrading 0 0 → A.hodge x

namespace EigenTensor
open Matrix
variable {S : Set Ambient} {T : Tensors N} {u : T.Obj} (E : EigenTensor T S u)

omit [Fact (2 < N)] in
theorem coordinates : E.A.dR E.v =
    ∑ h, (E.period h)⁻¹ • (fun i ↦ algebraMap k ℂ (E.d h i)) := by
  unfold Ambient.dR
  rw [E.split,mulVec_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← E.compare,inv_smul_smul₀ (E.nz _)]

def inclusion : Inclusion T S u := by
  classical
  let r := (read_coordinate E.d E.independent 1).choose
  have hr := (read_coordinate E.d E.independent 1).choose_spec
  refine ⟨E.A,E.member,E.v,r,?_,?_⟩
  · intro h
    apply E.hodge
    rw [E.split]
    exact Submodule.sum_mem _ fun i _ ↦ by simpa [(h i).1,(h i).2] using E.type i
  rw [E.coordinates]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (algebraMap k ℂ (r _)),← Finset.mul_sum,← map_mul,← map_sum]
  simp [r,hr,E.identity]

end EigenTensor

end GammaPeriods.Cyclotomic
