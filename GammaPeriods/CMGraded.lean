import GammaPeriods.Cocharacters
import GammaPeriods.Zariski

noncomputable section
namespace GammaPeriods.Transport.Two
open Matrix Monodromy Weights
variable {J I : Type} [Fintype J] [DecidableEq J]
  {L : IntermediateField ℚ k} {ρ : L.fixingSubgroup →* Matrix J J Q}
  {j : k →+* C} {N : ℕ} [NeZero N] {ζ : k}
  {p : U N → I → ℤ}
set_option maxHeartbeats 600000

/-- Betti coordinates, with the projector onto the whole E-summand and
the action of the generator of E. Neither is a projector onto one embedding. -/
structure CMFamily (J I : Type) [Fintype J] (ζ : k) where
  T : I → Matrix J J k
  Z : I → Matrix J J k
  v : I → J → k
  fixed : ∀ i, T i *ᵥ v i = v i
  eigen : ∀ i, Z i *ᵥ v i = ζ • v i
  nonzero : ∀ i, v i ≠ 0

/-- Simultaneous eigenspaces on the graded de Rham side and naturality
for the two endomorphisms, before choosing a place for h. -/
structure CMGraded (D : Filtered ρ j) (V : CMFamily J I ζ) (p : U N → I → ℤ) where
  t : I → J → k
  z : I → J → k
  projection : ∀ i, (V.T i).map embedding * D.B.val = D.B.val * (diagonal (t i)).map j
  action : ∀ i, (V.Z i).map embedding * D.B.val = D.B.val * (diagonal (z i)).map j
  type : ∀ i l, t i l ≠ 0 → ∃ h : U N, z i l = ζ ^ h.val.val ∧ D.r l = p h i

omit [NeZero N] in
theorem diagonal_vector {A : Matrix J J k} {x v : J → k} {a : k}
    {B : (Matrix J J C)ˣ} (h : A.map embedding * B.val = B.val * (diagonal x).map j)
    (he : A *ᵥ v = a • v) (l : J) :
    let y := (↑B⁻¹ : Matrix J J C) *ᵥ (fun i ↦ embedding (v i))
    y l ≠ 0 → j (x l) = embedding a := by
  let b := (↑B⁻¹ : Matrix J J C)
  let w := fun i ↦ embedding (v i)
  have e : A.map embedding *ᵥ w = embedding a • w := by
    funext i
    simpa [w,mulVec,dotProduct] using congrArg embedding (congrFun he i)
  have f : b * A.map embedding = (diagonal x).map j * b := by
    have t := congrArg (fun M ↦ b * M * b) h
    simp only [b,← mul_assoc,Units.inv_mul,one_mul] at t
    rwa [mul_assoc,Units.mul_inv,mul_one] at t
  have g := congrArg (fun v ↦ b *ᵥ v) e
  rw [mulVec_mulVec,f,← mulVec_mulVec,mulVec_smul] at g
  intro y hy
  apply mul_right_cancel₀ hy
  have d : (diagonal x).map j = diagonal (fun i ↦ j (x i)) := by
    ext i l
    by_cases h' : i = l <;> simp [h']
  rw [d] at g
  simpa only [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] using congrFun g l

variable {V : CMFamily J I ζ} {D : Filtered ρ j}

theorem CMGraded.pure (W : CMGraded D V p) (hz : IsPrimitiveRoot ζ N)
    (h : U N) (hj : j (ζ ^ h.val.val) = embedding ζ) (i : I) :
    D.split.pure embedding (V.v i) (p h i) := by
  intro l hl
  by_contra hn
  have ht := diagonal_vector (W.projection i)
    ((V.fixed i).trans (one_smul k _).symm) l hn
  have hv := diagonal_vector (W.action i) (V.eigen i) l hn
  have nz : W.t i l ≠ 0 := by
    intro e
    rw [e,map_zero,map_one] at ht
    exact zero_ne_one ht
  obtain ⟨u,hu,he⟩ := W.type i l nz
  have e : u = h := by
    apply Units.ext
    apply ZMod.val_injective
    apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    exact j.injective (by rw [← hu,hv,hj])
  apply hl
  rw [Filtered.split,Int.toNat_of_nonneg (D.nonneg l),he,e]

/-- Lemma 3.2 for arbitrary labelled CM summands, including the Tate line.
The conclusion records all matrix entries, so also regularity on Gₘ. -/
theorem CMFamily.lemma_3_2 [FiniteDimensional ℚ L] (V : CMFamily J I ζ)
    (B : ∀ j : k →+* C, ∃ D : Filtered ρ j, Nonempty (CMGraded D V p))
    (s : TateSen) (hz : IsPrimitiveRoot ζ N) (τ : I) (ht : ∀ h, p h τ = 1)
    (h : U N) :
    ∃ cochar : ℂˣ →* Matrix J J ℂ,
      (∀ t, cochar t ∈ Zariski.matrices (scalar bridge ρ)) ∧
      (∀ i l, ∃ q : Polynomial ℂ, ∀ t : ℂˣ, q.eval (t : ℂ) = cochar t i l) ∧
      (∀ t, cochar t *ᵥ (fun i ↦ algebraMap k ℂ (V.v τ i)) =
        (t : ℂ) • (fun i ↦ algebraMap k ℂ (V.v τ i))) ∧
      ∀ a t, cochar t *ᵥ (fun i ↦ algebraMap k ℂ (V.v a i)) =
        (t : ℂ) ^ p h a • (fun i ↦ algebraMap k ℂ (V.v a i)) := by
  obtain ⟨j,hj⟩ := place hz h
  obtain ⟨D,⟨W⟩⟩ := B j
  have hv (i) := D.split.homogeneous bridge extends_embedding (W.pure hz h hj i)
  rw [Zariski.matrices_eq]
  exact ⟨D.grading.act,D.target s,D.grading.polynomial,
    fun t ↦ by simpa [ht] using D.grading.scale (hv τ) t, fun i ↦ D.grading.scale (hv i)⟩

end GammaPeriods.Transport.Two
