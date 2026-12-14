import GammaPeriods.LocalField

noncomputable section
namespace GammaPeriods.Transport.Two
open Matrix Monodromy
variable {J I : Type} [Fintype J] [DecidableEq J]
  {L : IntermediateField ℚ k} {ρ : L.fixingSubgroup →* Matrix J J Q}
  {j : k →+* C}

/-- The associated-graded comparison in coordinates. The filtration is on
the space of de Rham coordinates in a filtration-adapted basis. -/
structure Filtered (ρ : L.fixingSubgroup →* Matrix J J Q) (j : k →+* C) where
  B : (Matrix J J C)ˣ
  r : J → ℤ
  F : ℤ → Submodule C (J → C)
  adapted : ∀ i n, Pi.single i (1 : C) ∈ F n ↔ n ≤ r i
  effective : F 0 = ⊤
  comparison : ∀ g : decomposition L j,
    padic ρ (global L j g) * B.val.map (action g.val.val) =
      B.val * diagonal (fun i ↦ (character g.val.val : C) ^ r i)

namespace Filtered
variable (D : Filtered ρ j)

theorem nonneg (i : J) : 0 ≤ D.r i :=
  (D.adapted i 0).mp (by rw [D.effective]; trivial)

def split : Split J C := ⟨D.B,fun i ↦ (D.r i).toNat⟩

theorem diagonalizes [FiniteDimensional ℚ L] (s : TateSen) :
    ((twists s).restrict (decomposition L j)).Diagonalizes D.split
      ((padic ρ).comp (global L j)) := by
  intro g
  refine (D.comparison g).trans ?_
  change _ = D.B.val * diagonal (fun i ↦ (character g.val.val : C) ^ (D.r i).toNat)
  simp_rw [← zpow_natCast,Int.toNat_of_nonneg (D.nonneg _)]

def grading := D.split.complex bridge

theorem target [FiniteDimensional ℚ L] (s : TateSen) (t : ℂˣ) :
    D.grading.act t ∈ component (scalar bridge ρ) :=
  component_of_local ρ (global L j) _ _ (D.diagonalizes s) bridge t

end Filtered

/-- Betti projectors and a chosen vector in each identity eigenline. -/
structure Lines (J I : Type) [Fintype J] where
  E : I → Matrix J J k
  v : I → J → k
  fixes : ∀ i, E i *ᵥ v i = v i
  nz : ∀ i, v i ≠ 0

/-- Graded realizations of the projectors. Naturality compares the action
of each projector on the two sides, before restricting to an eigenvector. -/
structure GradedLines (D : Filtered ρ j) (V : Lines J I) (p : I → ℤ) where
  Y : I → Matrix J J k
  degrees : ∀ a i l, D.r i ≠ p a → Y a i l = 0
  natural : ∀ a, (V.E a).map embedding * D.B.val = D.B.val * (Y a).map j

namespace GradedLines
variable {D : Filtered ρ j} {V : Lines J I} {p : I → ℤ} (W : GradedLines D V p)
include W

theorem pure (a : I) : D.split.pure embedding (V.v a) (p a) := by
  let v := fun i ↦ embedding (V.v a i)
  let B := (↑D.B⁻¹ : Matrix J J C)
  have e : (V.E a).map embedding *ᵥ v = v := by
    funext i
    simpa [v,mulVec,dotProduct] using congrArg embedding (congrFun (V.fixes a) i)
  have he : B * (V.E a).map embedding = (W.Y a).map j * B := by
    have t := congrArg (fun M ↦ B * M * B) (W.natural a)
    simp only [B,← mul_assoc,Units.inv_mul,one_mul] at t
    rwa [mul_assoc,Units.mul_inv,mul_one] at t
  intro i hi
  have hn : D.r i ≠ p a := by
    simpa [Filtered.split,Int.toNat_of_nonneg (D.nonneg _)] using hi
  change (B *ᵥ v) i = 0
  rw [← e,mulVec_mulVec,he,← mulVec_mulVec]
  simp [mulVec,dotProduct,W.degrees a i _ hn]

theorem homogeneous (a : I) :
    D.grading.homogeneous (fun i ↦ algebraMap k ℂ (V.v a i)) (p a) :=
  D.split.homogeneous bridge extends_embedding (W.pure a)
end GradedLines

variable {N : ℕ} [NeZero N] {ζ : k} {V : Lines J I} {p : (ZMod N)ˣ → I → ℤ}

/-- The filtered comparison is available at every compatible place. -/
def Comparison (ρ : L.fixingSubgroup →* Matrix J J Q) (ζ : k)
    (V : Lines J I) (p : (ZMod N)ˣ → I → ℤ) : Prop :=
  ∀ (h : (ZMod N)ˣ) (j : k →+* C), j (ζ ^ h.val.val) = embedding ζ →
    ∃ D : Filtered ρ j, Nonempty (GradedLines D V (p h))

theorem Comparison.grading [FiniteDimensional ℚ L] (H : Comparison ρ ζ V p)
    (s : TateSen) (hz : IsPrimitiveRoot ζ N) (h : (ZMod N)ˣ) :
    ∃ D : Grading J, (∀ t, D.act t ∈ component (scalar bridge ρ)) ∧
      ∀ a, D.homogeneous (fun i ↦ algebraMap k ℂ (V.v a i)) (p h a) := by
  obtain ⟨j,hj⟩ := place hz h
  obtain ⟨D,⟨W⟩⟩ := H h j hj
  exact ⟨D.grading,D.target s,W.homogeneous⟩

/-- Polynomial cocharacters of the connected group, with a distinguished Tate line. -/
theorem lemma_3_2 [FiniteDimensional ℚ L] (H : Comparison ρ ζ V p)
    (s : TateSen) (hz : IsPrimitiveRoot ζ N) (τ : I) (ht : ∀ h, p h τ = 1)
    (h : (ZMod N)ˣ) :
    ∃ cochar : ℂˣ →* Matrix J J ℂ,
      (∀ t, cochar t ∈ component (scalar bridge ρ)) ∧
      (∀ i j, ∃ q : Polynomial ℂ, ∀ t : ℂˣ, q.eval (t : ℂ) = cochar t i j) ∧
      (∀ t, cochar t *ᵥ (fun i ↦ algebraMap k ℂ (V.v τ i)) =
        (t : ℂ) • (fun i ↦ algebraMap k ℂ (V.v τ i))) ∧
      ∀ a t, cochar t *ᵥ (fun i ↦ algebraMap k ℂ (V.v a i)) =
        (t : ℂ) ^ p h a • (fun i ↦ algebraMap k ℂ (V.v a i)) := by
  obtain ⟨D,hD,hv⟩ := H.grading s hz h
  exact ⟨D.act,hD,D.polynomial,fun t ↦ by simpa [ht] using D.scale (hv τ) t,
    fun a ↦ D.scale (hv a)⟩

end GammaPeriods.Transport.Two
