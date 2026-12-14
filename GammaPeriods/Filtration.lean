import GammaPeriods.Frobenius

noncomputable section
namespace GammaPeriods.Frobenius
open Matrix
variable {J : Type} [Fintype J] [DecidableEq J] {G : Submonoid (Matrix J J ℂ)}

/-- Finite image on a Zariski dense family forces a regular function
on an irreducible variety to be constant. -/
theorem finite_constant {X : Type} (R : Subalgebra ℂ (X → ℂ)) (irr : IsDomain R)
    (D : Set X) (dense : ∀ f : R, (∀ x ∈ D, f.val x = 0) → f = 0)
    (f : R) (hf : (f.val '' D).Finite) (x y : X) : f.val x = f.val y := by
  classical
  let q (c : ℂ) := f - algebraMap ℂ R c
  have h : ∏ c ∈ hf.toFinset, q c = 0 := by
    apply dense
    intro t ht
    change (R.val (∏ c ∈ hf.toFinset, q c)) t = 0
    rw [map_prod,Finset.prod_apply]
    apply Finset.prod_eq_zero (i := f.val t) (hf.mem_toFinset.mpr ⟨_,ht,rfl⟩)
    change f.val t - f.val t = 0
    exact sub_self _
  obtain ⟨c,_,hc⟩ := Finset.prod_eq_zero_iff.mp h
  rw [show f = algebraMap ℂ R c from sub_eq_zero.mp hc]
  rfl

abbrev ring (G : Submonoid (Matrix J J ℂ)) : Subalgebra ℂ (G → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun i : J × J ↦ fun g : G ↦ g.val i.1 i.2)

def component (G : Submonoid (Matrix J J ℂ)) (v : J → ℂ) (i : J) : ring G :=
  ⟨fun g ↦ (g.val *ᵥ v) i,by
    have e : (fun g : G ↦ (g.val *ᵥ v) i) = ∑ j, (fun g : G ↦ g.val i j) *
        algebraMap ℂ (G → ℂ) (v j) := by
      funext g
      rw [Finset.sum_apply]
      rfl
    rw [e]
    exact Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.mul_mem _
      (Algebra.subset_adjoin ⟨(i,j),rfl⟩) (Subalgebra.algebraMap_mem _ _)⟩

end GammaPeriods.Frobenius

noncomputable section
namespace GammaPeriods.Frobenius
open Matrix
variable {J : Type} [Fintype J] [DecidableEq J] {G : Submonoid (Matrix J J ℂ)}

/-- Geometry of the last step in the filtration. The component action on a
dense subset factors through a finite set of permutations. -/
structure Last (G : Submonoid (Matrix J J ℂ)) (W : Submodule ℂ (J → ℂ)) where
  irr : IsDomain (ring G)
  D : Set G
  dense : ∀ f : ring G, (∀ x ∈ D, f.val x = 0) → f = 0
  I : Type
  [finite : Fintype I]
  perm : D → Equiv.Perm I
  lift : W → (I → ℂ)
  project : (I → ℂ) →ₗ[ℂ] (J → ℂ)
  equivariant : ∀ (g : D) (v : W), g.val.val *ᵥ v.val = project (lift v ∘ perm g)

attribute [instance] Last.finite

variable {W : Submodule ℂ (J → ℂ)}

theorem Last.fixed (L : Last G W) (g : G) (v : W) : g.val *ᵥ v.val = v.val := by
  classical
  funext i
  let f := component G v.val i
  have hf : (f.val '' L.D).Finite := by
    apply (Set.finite_range fun p : Equiv.Perm L.I ↦ (L.project (L.lift v ∘ p)) i).subset
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨L.perm ⟨a,ha⟩,(congrFun (L.equivariant ⟨a,ha⟩ v) i).symm⟩
  have h := finite_constant _ L.irr _ L.dense _ hf g 1
  change (g.val *ᵥ v.val) i = ((1 : Matrix J J ℂ) *ᵥ v.val) i at h
  rwa [one_mulVec] at h

end GammaPeriods.Frobenius

noncomputable section
namespace GammaPeriods.Frobenius
open Matrix
variable {J : Type} [Fintype J] [DecidableEq J] {G : Submonoid (Matrix J J ℂ)}

/-- Filtered cohomology with strictly positive weights before the last
step. In filtration degree p the lower bound comes from H^(d-p). -/
structure Filtered (G : Submonoid (Matrix J J ℂ)) where
  closed : Closed G
  B : (Matrix J J ℂ)ˣ
  a : J → ℂ
  member : conjugate B a ∈ G
  w : J → ℕ
  q : ℝ
  large : 1 < q
  weight : ∀ i, ‖a i‖ = q ^ w i
  d : ℕ
  F : ℕ → Submodule ℂ (J → ℂ)
  start : F 0 = ⊤
  bound : ∀ p < d, ∀ v ∈ F p, ∀ c : ℂ, conjugate B a *ᵥ v - c • v ∈ F (p+1) →
    v ∉ F (p+1) → q ^ (d-p) ≤ ‖c‖
  last : Last G (F d)

namespace Filtered
variable (S : Filtered G)

theorem eigen (i : J) :
    conjugate S.B S.a *ᵥ S.B.val.col i = S.a i • S.B.val.col i := by
  rw [← mulVec_single_one,mulVec_mulVec,conjugate,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one,
    ← mulVec_mulVec,diagonal_mulVec_single,mul_one,← mulVec_smul,← Pi.single_smul',smul_eq_mul,mul_one]

theorem zero_mem (i : J) (h : S.w i = 0) : S.B.val.col i ∈ S.F S.d := by
  suffices ∀ p ≤ S.d, S.B.val.col i ∈ S.F p from this _ le_rfl
  intro p hp
  induction p with
  | zero => rw [S.start]; trivial
  | succ p ih =>
    by_contra hn
    have ha := S.bound p hp _ (ih (by omega)) (S.a i)
      (by rw [S.eigen,sub_self]; exact Submodule.zero_mem _) hn
    rw [S.weight,h,pow_zero] at ha
    exact (one_lt_pow₀ S.large (by omega : S.d-p ≠ 0)).not_ge ha

def data : Data G where
  closed := S.closed
  B := S.B
  a := S.a
  member := S.member
  w := S.w
  q := S.q
  large := S.large
  weight := S.weight
  fixed g hg i hi j := by
    have e := S.last.fixed ⟨g,hg⟩ ⟨_,S.zero_mem i hi⟩
    change g *ᵥ S.B.val.col i = S.B.val.col i at e
    rw [← mulVec_single_one,mulVec_mulVec,mulVec_single_one,mulVec_single_one] at e
    exact congrFun e j

end Filtered
end GammaPeriods.Frobenius
