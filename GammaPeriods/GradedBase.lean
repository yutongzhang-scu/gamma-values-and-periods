import GammaPeriods.MixedLines

noncomputable section
namespace GammaPeriods.Transport.Two
open Matrix Monodromy Weights Descent
variable {J I : Type} [Fintype J] [DecidableEq J]
  {L : IntermediateField ℚ k} {ρ : L.fixingSubgroup →* Matrix J J Q}
  {j : k →+* C} {N : ℕ} [NeZero N] {ζ : k} {p : U N → I → ℤ}

omit [DecidableEq J] in
/-- If every simultaneous eigenvector over k vanishes in a given coordinate,
the same vanishing holds after extending scalars along any embedding j. -/
theorem eigen_base_change (j : k →+* C) (T Z : Matrix J J k) (u : k) (l : J)
    (h : ∀ v, T *ᵥ v = v → Z *ᵥ v = u • v → v l = 0)
    (w : J → C) (hT : T.map j *ᵥ w = w) (hZ : Z.map j *ᵥ w = j u • w) :
    w l = 0 := by
  let : Algebra k C := j.toAlgebra
  apply (Module.forall_dual_apply_eq_zero_iff k (w l)).mp
  intro φ
  have eq (M : Matrix J J k) :
      M *ᵥ (fun i ↦ φ (w i)) = fun i ↦ φ ((M.map j *ᵥ w) i) := by
    funext i
    simp only [mulVec,dotProduct,Matrix.map_apply,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact (map_smul φ (M i a) (w a)).symm
  apply h (fun i ↦ φ (w i))
  · rw [eq,hT]
  · rw [eq,hZ]
    funext i
    exact map_smul φ u (w i)

/-- The ordinary de Rham data over the algebraic numbers. The indices
are determined on simultaneous eigenspaces before 2-adic base change.
Different CM summands may have noncommuting projectors. -/
structure DeRhamActions (D : Filtered ρ j) (V : CMFamily J I ζ) (p : U N → I → ℤ) where
  T : I → Matrix J J k
  Z : I → Matrix J J k
  proj : ∀ a, (V.T a).map embedding * D.B.val = D.B.val * (T a).map j
  act : ∀ a, (V.Z a).map embedding * D.B.val = D.B.val * (Z a).map j
  hodge : ∀ a h, ∀ w : J → k, T a *ᵥ w = w → Z a *ᵥ w = ζ ^ h.val.val • w →
    ∀ l, w l ≠ 0 → D.r l = p h a

variable {V : CMFamily J I ζ} {D : Filtered ρ j}

def DeRhamActions.graded (A : DeRhamActions D V p) : GradedActions D V p where
  T := A.T
  Z := A.Z
  proj := A.proj
  act := A.act
  eigenspaces a h w ht hz l hn := by
    by_contra e
    apply hn
    exact eigen_base_change j _ _ _ l (fun v hv h' ↦
      by_contra fun hne ↦ e (A.hodge a h v hv h' l hne)) w ht hz

end GammaPeriods.Transport.Two
