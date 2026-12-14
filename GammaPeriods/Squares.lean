import GammaPeriods.Resolution

noncomputable section
namespace GammaPeriods.SNC
open Matrix TensorProduct Monodromy Transport
variable {F J K Γ : Type} [Field F] [Algebra ℚ F] {n : ℕ} [Group Γ]
  {D : Diagram ℚ (Fin n → ℚ)}


/-- Scalar-extended comparison (or étale action), in compatible
bases. Only the two individual arrows and the top Künneth factor
are required to commute. -/
structure Square (D : Diagram ℚ (Fin n → ℚ)) (M : Matrix (Fin n) (Fin n) F) (c : F) where
  abs : Module.End F (F ⊗[ℚ] D.R)
  pair : Module.End F (F ⊗[ℚ] D.V)
  chart : Module.End F (F ⊗[ℚ] D.O)
  first : ∀ x, abs (D.f.baseChange F x) = D.f.baseChange F (pair x)
  second : ∀ x, chart (D.g.baseChange F x) = D.g.baseChange F (pair x)
  kunneth : ∀ j, chart (1 ⊗ₜ[ℚ] (D.kunneth.top (Pi.single j 1)).val) =
    ∑ i, ((∏ _ : Fin D.b, c) * M i j) ⊗ₜ[ℚ] (D.kunneth.top (Pi.single i 1)).val

def Diagram.toAbs (D : Diagram ℚ (Fin n → ℚ)) :=
  (LinearMap.range (eps D.abs D.l)).subtype.comp D.reduction.toLinearMap

def Diagram.toChart (D : Diagram ℚ (Fin n → ℚ)) :=
  (D.kunneth.pieces Set.univ).subtype.comp D.kunneth.top.toLinearMap

def Diagram.toPair (D : Diagram ℚ (Fin n → ℚ)) :=
  (LinearMap.range (eps D.pair D.l)).subtype.comp
    (D.kunneth.selected.trans D.second.symm).toLinearMap

theorem inject_base {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (h : Function.Injective f) : Function.Injective (f.baseChange F) := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr h)
  have e : Function.LeftInverse (g.baseChange F) (f.baseChange F) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add,map_add,a,b]
    | tmul a v =>
      rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
      exact congrArg (fun w ↦ a ⊗ₜ[ℚ] w) (DFunLike.congr_fun hg v)
  exact e.injective

theorem Diagram.base_inj (D : Diagram ℚ (Fin n → ℚ)) :
    Function.Injective (D.g.baseChange F) := inject_base D.g D.stalks.iso.1

theorem Diagram.toPair_abs (D : Diagram ℚ (Fin n → ℚ)) (x : Fin n → ℚ) :
    D.f (D.toPair x) = D.toAbs x := rfl

theorem Diagram.toPair_chart (D : Diagram ℚ (Fin n → ℚ)) (x : Fin n → ℚ) :
    D.g (D.toPair x) = D.toChart x :=
  congrArg Subtype.val (D.second.apply_symm_apply (D.kunneth.selected x))

variable {M : Matrix (Fin n) (Fin n) F} {c : F}

theorem Square.pair_eq (A : Square D M c) (j : Fin n) :
    A.pair (1 ⊗ₜ[ℚ] D.toPair (Pi.single j 1)) =
      ∑ i, (c^D.b * M i j) ⊗ₜ[ℚ] D.toPair (Pi.single i 1) := by
  apply D.base_inj
  rw [← A.second,LinearMap.baseChange_tmul,D.toPair_chart,map_sum]
  simp only [LinearMap.baseChange_tmul,Diagram.toPair_chart]
  simpa only [Diagram.toChart,LinearMap.comp_apply,LinearEquiv.coe_coe,Submodule.subtype_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using A.kunneth j

theorem Square.abs_eq (A : Square D M c) (j : Fin n) :
    A.abs (1 ⊗ₜ[ℚ] D.toAbs (Pi.single j 1)) =
      ∑ i, (c^D.b * M i j) ⊗ₜ[ℚ] D.toAbs (Pi.single i 1) := by
  rw [← D.toPair_abs,← LinearMap.baseChange_tmul,A.first,A.pair_eq,map_sum]
  simp only [LinearMap.baseChange_tmul,Diagram.toPair_abs]

/-- A block decomposition of the two systems before extracting the
comparison on the epsilon summand. -/
structure Squares [DecidableEq K] (S : SumDiagram J K) (A : Matrix K K F) (M : Matrix J J F) (c : F) where
  block : ∀ i j, (S.equiv i).1 ≠ (S.equiv j).1 → M i j = 0
  across : ∀ i j, (S.equiv i).1 ≠ (S.equiv j).1 → A (S.ι i) (S.ι j) = 0
  sq : ∀ a, Square (S.D a)
    (fun i j ↦ M (S.equiv.symm ⟨a,i⟩) (S.equiv.symm ⟨a,j⟩)) c
  basis : ∀ a, (S.D a).R →ₗ[ℚ] (K → F)
  adapted : ∀ a i, basis a ((S.D a).toAbs (Pi.single i 1)) =
    fun l ↦ if S.ι (S.equiv.symm ⟨a,i⟩) = l then 1 else 0
  matrix : ∀ a j, (basis a).liftBaseChange F
    ((sq a).abs (1 ⊗ₜ[ℚ] (S.D a).toAbs (Pi.single j 1))) =
      A.col (S.ι (S.equiv.symm ⟨a,j⟩))

namespace Squares
variable [DecidableEq K] {S : SumDiagram J K} {A : Matrix K K F} {M : Matrix J J F}
  {c : F} (H : Squares S A M c)

include H in
theorem inside (a : S.I) (i j : Fin (S.n a)) :
    A (S.ι (S.equiv.symm ⟨a,i⟩)) (S.ι (S.equiv.symm ⟨a,j⟩)) =
      c ^ (S.D a).b * M (S.equiv.symm ⟨a,i⟩) (S.equiv.symm ⟨a,j⟩) := by
  have h := H.matrix a j
  rw [(H.sq a).abs_eq,map_sum] at h
  have e := congrFun h.symm (S.ι (S.equiv.symm ⟨a,i⟩))
  simp only [Finset.sum_apply,LinearMap.liftBaseChange_tmul,Pi.smul_apply,smul_eq_mul,
    H.adapted,Function.Embedding.apply_eq_iff_eq,Equiv.apply_eq_iff_eq,Sigma.mk.injEq,
    heq_eq_eq,true_and,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true] at e
  exact e

include H in
theorem entry (i j : J) :
    A (S.ι i) (S.ι j) = c ^ S.b i * M i j := by
  by_cases he : (S.equiv i).1 = (S.equiv j).1
  · obtain ⟨⟨a,u⟩,rfl⟩ := S.equiv.symm.surjective i
    obtain ⟨⟨b,v⟩,rfl⟩ := S.equiv.symm.surjective j
    simp only [Equiv.apply_symm_apply] at he
    subst b
    rw [SumDiagram.b,Equiv.apply_symm_apply]
    exact H.inside a u v
  · rw [H.block _ _ he,H.across _ _ he,mul_zero]
end Squares

variable [DecidableEq K]

theorem Squares.natural {S : SumDiagram J K} {A : Matrix K K F} {M : Matrix J J F}
    {c : F} (H : Squares S A M c) : Natural S A M c := by
  intro i j
  let a := (S.equiv i).1
  let E := S.D a
  let row : (Fin (S.n a) → ℚ) →ₗ[ℚ] F :=
    (Pi.basisFun ℚ _).constr ℚ (fun l ↦ c ^ S.b i * M (S.equiv.symm ⟨a,l⟩) j)
  have basis (l : Fin (S.n a)) : row (Pi.single l 1) =
      c ^ S.b i * M (S.equiv.symm ⟨a,l⟩) j := by
    rw [← Pi.basisFun_apply]
    exact Module.Basis.constr_basis _ _ _ _
  obtain ⟨read,hr⟩ := LinearMap.exists_extend (row.comp E.reduction.symm.toLinearMap)
  have he (w : Fin (S.n a) → ℚ) : read (E.reduction w) = row w := by
    have he := DFunLike.congr_fun hr (E.reduction w)
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      Submodule.subtype_apply] using he
  refine ⟨read,?_,?_⟩
  · intro v w h
    obtain ⟨u,hu,hf⟩ := E.commutes w
    have ev : v = u := Subtype.ext (E.stalks.iso.1 (h.trans hu.symm))
    rw [ev,hf,he]
    have e := congrArg row ((Pi.basisFun ℚ _).sum_repr w)
    rw [← e,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul,Pi.basisFun_repr,Pi.basisFun_apply,basis,Algebra.smul_def,mul_left_comm]
  · rw [he,basis,H.entry]
    simp [a]

/-- A diagram over a common number field. These data precede the
calculation of the two selected blocks. -/
structure ComparisonDiagram (K : Type) [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    (ρ : Γ →* Matrix J J Two.Q) (M : Matrix J J ℂ) where
  B : SumDiagram J K
  P : Matrix K K ℂ
  π : Γ →* Matrix K K Two.Q
  invertible : IsUnit P.det
  tate : P B.t B.t = 2 * Real.pi * Complex.I
  single : ∀ γ j, j ≠ B.t → π γ B.t j = 0
  stable : ∀ γ i j, j ∉ Set.range B.ι → π γ (B.ι i) j = 0
  comparison : Squares B P M (P B.t B.t)
  action : ∀ γ, Squares B (π γ) (ρ γ) (π γ B.t B.t)

variable [Fintype J] [DecidableEq J] [Fintype K]
  {ρ : Γ →* Matrix J J Two.Q} {M : Matrix J J ℂ}

def ComparisonDiagram.resolution (D : ComparisonDiagram K ρ M) : Resolution K ρ M where
  B := D.B
  P := D.P
  π := D.π
  invertible := D.invertible
  tate := D.tate
  single := D.single
  stable := D.stable
  summands γ := (D.action γ).across
  comparison := D.comparison.natural
  action γ := (D.action γ).natural

end GammaPeriods.SNC
