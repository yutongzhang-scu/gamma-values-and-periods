import GammaPeriods.Matrices
import GammaPeriods.Units

noncomputable section
namespace GammaPeriods
open MvPolynomial IntermediateField

theorem coords_exist {I R : Type} [Finite I] [CommRing R] [Algebra ℂ R]
    (x : I → R) [IsDomain (Algebra.adjoin ℂ (Set.range x))] :
    ∃ d : ℕ, Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range x)) = d ∧
      ∃ s : Fin d → I, AlgebraicIndependent ℂ (x ∘ s) := by
  classical
  let A := Algebra.adjoin ℂ (Set.range x)
  let y : I → A := fun i ↦ ⟨x i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  have inj : Function.Injective A.val := fun _ _ e ↦ Subtype.ext e
  have eq : Algebra.adjoin ℂ (Set.range y) = ⊤ := by
    apply Subalgebra.map_injective inj
    rw [← Algebra.adjoin_image,← Set.range_comp,Algebra.map_top,Subalgebra.range_val]
    rfl
  let : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range y)) A :=
    ⟨fun a ↦ isAlgebraic_algebraMap (⟨a,by rw [eq]; trivial⟩ : Algebra.adjoin ℂ (Set.range y))⟩
  obtain ⟨u,_,hu,hi⟩ := exists_isTranscendenceBasis_between (R := ℂ) ∅ (Set.range y)
    (Set.empty_subset _) algebraicIndependent_empty
  let := (Set.finite_range y).subset hu |>.fintype
  choose s hs using fun i : u ↦ hu i.property
  let e := (Fintype.equivFin u).symm
  refine ⟨Fintype.card u,by rw [← hi.cardinalMk_eq_trdeg,Cardinal.mk_fintype],s ∘ e,?_⟩
  have h := (hi.1.comp e e.injective).map' inj
  have he : A.val ∘ (Subtype.val ∘ e) = x ∘ (s ∘ e) := by
    funext i
    exact congrArg A.val (hs (e i)).symm
  rwa [he] at h

end GammaPeriods

noncomputable section
namespace GammaPeriods
open MvPolynomial IntermediateField

namespace Absolute
variable (A : Absolute)

def orbit (M : Matrix A.J A.J ℂ) (i : A.J × A.J) (g : A.G) := entries (g.val * M) i

def ringOf (M : Matrix A.J A.J ℂ) := Algebra.adjoin ℂ (Set.range (A.orbit M))

abbrev coordRing := A.ringOf 1

def U : Prop := Algebra.trdeg k (adjoin k (Set.range (entries A.M))) ≤
    Algebra.trdeg ℂ A.coordRing

theorem ring_le (M L : Matrix A.J A.J ℂ) : A.ringOf (M*L) ≤ A.ringOf M := by
  apply Algebra.adjoin_le
  rintro _ ⟨⟨i,j⟩,rfl⟩
  have e : A.orbit (M*L) (i,j) = ∑ a, A.orbit M (i,a) * algebraMap ℂ (A.G → ℂ) (L a j) := by
    funext g
    simp only [orbit,entries,← Matrix.mul_assoc,Finset.sum_apply,Pi.mul_apply]
    rw [Matrix.mul_apply]
    rfl
  rw [e]
  exact Subalgebra.sum_mem _ fun a _ ↦ Subalgebra.mul_mem _
    (Algebra.subset_adjoin ⟨(i,a),rfl⟩) (Subalgebra.algebraMap_mem _ _)

theorem ring_eq (h : IsUnit A.M.det) : A.ringOf A.M = A.coordRing := by
  apply le_antisymm
  · simpa only [one_mul] using A.ring_le 1 A.M
  · simpa only [Matrix.mul_nonsing_inv A.M h] using A.ring_le A.M A.M⁻¹

theorem coords (h : IsUnit A.M.det) (irr : IsDomain A.coordRing) (u : A.U) :
    ∃ d : ℕ, Algebra.trdeg k (adjoin k (Set.range (entries A.M))) ≤ d ∧
      ∃ s : Fin d → A.J × A.J, AlgebraicIndependent ℂ (A.orbit A.M ∘ s) := by
  have eq := A.ring_eq h
  let : IsDomain (Algebra.adjoin ℂ (Set.range (A.orbit A.M))) := by
    change IsDomain (A.ringOf A.M)
    rw [eq]
    exact irr
  obtain ⟨d,he,hs⟩ := coords_exist (A.orbit A.M)
  refine ⟨d,?_,hs⟩
  change Algebra.trdeg ℂ (A.ringOf A.M) = d at he
  rw [eq] at he
  exact u.trans he.le

end Absolute
end GammaPeriods

noncomputable section
namespace GammaPeriods
open MvPolynomial IntermediateField

namespace Projection
variable {A : Absolute} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix J J ℂ} {G : Submonoid (Matrix J J ℂ)} (S : Projection A J M G)

def extended (g : A.G) : (A.J × A.J) ⊕ (J × J) → ℂ :=
  Sum.elim (entries (g.val * A.M)) (entries ((S.act g).val * M))

theorem base : S.extended 1 = Sum.elim (entries A.M) (entries M) := by
  simp [extended]

theorem preserves (o : A.O) (g : A.G) : Preserves k (S.extended 1) (S.extended g) := by
  rw [S.base]
  apply (o g.val g.property).fractions (Sum.elim X S.numerator) (Sum.elim (fun _ ↦ 1) S.denominator)
  · rintro (i|j)
    · simp
    · simpa using S.project 1 j
  · rintro (i|j)
    · simp [extended]
    · exact S.project g j
  · rintro (i|j)
    · simp
    · exact S.nz g j

theorem unchanged :
    adjoin k (Set.range (S.extended 1)) = adjoin k (Set.range (entries A.M)) := by
  let B := adjoin k (Set.range (entries A.M))
  have h (p : MvPolynomial (A.J × A.J) k) : aeval (entries A.M) p ∈ B := by
    have le : Algebra.adjoin k (Set.range (entries A.M)) ≤ B.toSubalgebra :=
      Algebra.adjoin_le (subset_adjoin k _)
    rw [Algebra.adjoin_range_eq_range_aeval] at le
    exact le ⟨p,rfl⟩
  rw [S.base]
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i|j,rfl⟩
    · exact subset_adjoin _ _ ⟨i,rfl⟩
    have hz : aeval (entries A.M) (S.denominator j) ≠ 0 := by simpa using S.nz 1 j
    have eq : entries M j * aeval (entries A.M) (S.denominator j) =
        aeval (entries A.M) (S.numerator j) := by simpa using S.project 1 j
    rw [Sum.elim_inr,(eq_div_iff hz).mpr eq]
    exact B.div_mem (h _) (h _)
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin _ _ ⟨Sum.inl i,rfl⟩

end Projection
end GammaPeriods

noncomputable section
namespace GammaPeriods
open MvPolynomial IntermediateField

namespace Projection
variable {A : Absolute} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix J J ℂ} {G : Submonoid (Matrix J J ℂ)} (S : Projection A J M G)

theorem system (o : A.O) (u : A.U) (h : IsUnit A.M.det) (irr : IsDomain A.coordRing)
    {x y : ℂ} (p q : MvPolynomial (J × J) k)
    (hx : aeval (entries M) p = x) (hy : aeval (entries M) q = y)
    (C : Contraction (fun i g ↦ entries ((S.act g).val * M) i)) :
    Nonempty (UnitSystem x y) := by
  obtain ⟨d,hu,s,hs⟩ := A.coords h irr u
  refine ⟨{
    I := (A.J × A.J) ⊕ (J × J)
    J := J × J
    G := A.G
    α := S.extended 1
    β := fun i g ↦ S.extended g i
    rel := Sum.inr
    base := 1
    id := fun _ ↦ rfl
    p := p
    q := q
    first := by rw [S.base]; exact hx
    second := by rw [S.base]; exact hy
    O := S.preserves o
    d := d
    U := by rw [S.unchanged]; exact hu
    coords := Sum.inl ∘ s
    independent := hs
    contract := C }⟩

end Projection
end GammaPeriods
