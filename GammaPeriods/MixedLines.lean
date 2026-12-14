import GammaPeriods.CMGraded
import GammaPeriods.BaseExtension

noncomputable section
namespace GammaPeriods.Transport.Two
open Matrix Monodromy Weights Descent
variable {J I : Type} [Fintype J] [DecidableEq J]
  {L : IntermediateField ℚ k} {ρ : L.fixingSubgroup →* Matrix J J Q}
  {j : k →+* C} {N : ℕ} [NeZero N] {ζ : k} {p : U N → I → ℤ}

/-- Endomorphisms on the associated graded. Different projectors need not
commute. No common diagonalizing basis is assumed. The last condition
identifies the degrees of eigenvectors in the image of each summand. -/
structure GradedActions (D : Filtered ρ j) (V : CMFamily J I ζ) (p : U N → I → ℤ) where
  T : I → Matrix J J k
  Z : I → Matrix J J k
  proj : ∀ a, (V.T a).map embedding * D.B.val = D.B.val * (T a).map j
  act : ∀ a, (V.Z a).map embedding * D.B.val = D.B.val * (Z a).map j
  eigenspaces : ∀ a h, ∀ w : J → C, (T a).map j *ᵥ w = w →
    (Z a).map j *ᵥ w = j (ζ ^ h.val.val) • w →
    ∀ l, w l ≠ 0 → D.r l = p h a

variable {V : CMFamily J I ζ} {D : Filtered ρ j}

omit [NeZero N] in
theorem transport_vector {A M : Matrix J J k} {v : J → k} {a : k}
    (sq : A.map embedding * D.B.val = D.B.val * M.map j) (he : A *ᵥ v = a • v) :
    let y := (↑D.B⁻¹ : Matrix J J C) *ᵥ (fun i ↦ embedding (v i))
    M.map j *ᵥ y = embedding a • y := by
  let b := (↑D.B⁻¹ : Matrix J J C)
  let x := fun i ↦ embedding (v i)
  have e : A.map embedding *ᵥ x = embedding a • x := by
    funext i
    simpa [x,mulVec,dotProduct] using congrArg embedding (congrFun he i)
  have f : b * A.map embedding = M.map j * b := by
    have t := congrArg (fun M ↦ b * M * b) sq
    simp only [b,← mul_assoc,Units.inv_mul,one_mul] at t
    rwa [mul_assoc,Units.mul_inv,mul_one] at t
  have g := congrArg (fun v ↦ b *ᵥ v) e
  rw [mulVec_mulVec,f,← mulVec_mulVec,mulVec_smul] at g
  exact g

omit [NeZero N] in
theorem GradedActions.pure (W : GradedActions D V p) (h : U N)
    (hj : j (ζ ^ h.val.val) = embedding ζ) (a : I) :
    D.split.pure embedding (V.v a) (p h a) := by
  have e := transport_vector (W.proj a) ((V.fixed a).trans (one_smul k _).symm)
  have f := transport_vector (W.act a) (V.eigen a)
  simp only [map_one,one_smul] at e
  rw [← hj] at f
  intro l hl
  by_contra hn
  apply hl
  rw [Filtered.split,Int.toNat_of_nonneg (D.nonneg l)]
  exact W.eigenspaces a h _ e f l hn

variable [FiniteDimensional ℚ L]
theorem CMFamily.cocharacters (V : CMFamily J I ζ)
    (B : ∀ j : k →+* C, ∃ D : Filtered ρ j, Nonempty (GradedActions D V p))
    (s : TateSen) (hz : IsPrimitiveRoot ζ N) :
    ∃ G : U N → Grading J, (∀ h t, (G h).act t ∈ Zariski.matrices (scalar bridge ρ)) ∧
      ∀ a h, (G h).homogeneous (fun i ↦ algebraMap k ℂ (V.v a i)) (p h a) := by
  choose j hj using place hz
  choose D W using B
  rw [Zariski.matrices_eq]
  exact ⟨fun h ↦ (D (j h)).grading,fun h ↦ (D (j h)).target s,fun a h ↦
    (D (j h)).split.homogeneous bridge extends_embedding
      ((Classical.choice (W (j h))).pure h (hj h) a)⟩

theorem CMFamily.mixed (V : CMFamily J I ζ)
    (B : ∀ j : k →+* C, ∃ D : Filtered ρ j, Nonempty (GradedActions D V p))
    (s : TateSen) (hz : IsPrimitiveRoot ζ N) (τ : I) (ht : ∀ h, p h τ = 1)
    (h : U N) :
    ∃ f : ℂˣ →* Matrix J J ℂ,
      (∀ t, f t ∈ Zariski.matrices (scalar bridge ρ)) ∧
      (∀ i l, ∃ q : Polynomial ℂ, ∀ t : ℂˣ, q.eval (t : ℂ) = f t i l) ∧
      (∀ t, f t *ᵥ (fun i ↦ algebraMap k ℂ (V.v τ i)) =
        (t : ℂ) • (fun i ↦ algebraMap k ℂ (V.v τ i))) ∧
      ∀ a t, f t *ᵥ (fun i ↦ algebraMap k ℂ (V.v a i)) =
        (t : ℂ) ^ p h a • (fun i ↦ algebraMap k ℂ (V.v a i)) := by
  obtain ⟨G,mem,hom⟩ := V.cocharacters B s hz
  exact ⟨(G h).act,mem h,(G h).polynomial,fun t ↦ by
    simpa [ht] using (G h).scale (hom τ h) t,fun a ↦ (G h).scale (hom a h)⟩

end GammaPeriods.Transport.Two
