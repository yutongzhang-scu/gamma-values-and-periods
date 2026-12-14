import GammaPeriods.External
import GammaPeriods.OrbitDimension

noncomputable section
namespace GammaPeriods.Article
open KZ Monodromy
variable {C : Catalogue}

/-- Only effective comparison and formation of finite sums for §7.
No filtered comparison, Fermat curve, CM type or Tate–Sen assumption. -/
structure EffectiveFacts (C : Catalogue) : Prop where
  hms : ∀ v : ℝ, Vol v → ∃ P ∈ C.pieces, (v : ℂ) ∈ P.span
  sums : ∀ s : Finset Piece, ↑s ⊆ C.pieces →
    ∃ S ∈ C.diagrams, ∀ P ∈ s, P.Summand S.system

theorem ComparisonFacts.effective (R : ComparisonFacts C) : EffectiveFacts C := by
  refine ⟨R.hms,fun s hs ↦ ?_⟩
  let : Fact (2 < 3) := ⟨by decide⟩
  obtain ⟨S,hS,_,h⟩ := R.sums 3 s hs
  exact ⟨S,hS,h⟩

def EffectiveFacts.presentations (R : EffectiveFacts C) : Presentations where
  geometric S := ∃ T ∈ C.diagrams, S = T.system
  present _ hx := by
    classical
    obtain ⟨v,hv,e⟩ := volumes hx
    choose P hp h using fun i ↦ R.hms (v i) (hv i)
    obtain ⟨S,hS,inc⟩ := R.sums (Finset.univ.image P) (by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact hp i)
    have pres : Presents S.system v := by
      intro i
      have m := Piece.inclusion (inc _ (Finset.mem_image_of_mem P (Finset.mem_univ i))) (h i)
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp m
      exact ⟨c,by simpa only [Algebra.smul_def] using hc⟩
    exact ⟨S.system,⟨S,hS,rfl⟩,pres.polynomial e⟩

theorem EffectiveFacts.reduction (R : EffectiveFacts C) (T : ArithmeticFacts C) :
    GoodReduction R.presentations := by
  constructor
  rintro _ ⟨S,hS,rfl⟩
  obtain ⟨A,hA⟩ := T.spreading S hS
  have hw : A.weil := fun i p hp t ↦ T.weilII _ _ _ (hA i p hp t)
  exact ⟨A.raw hw,A.estimates hw⟩

theorem EffectiveFacts.units (R : EffectiveFacts C) (o : C.O)
    (T : ArithmeticFacts C) (u : C.U) :
    (∀ x : periods, IsUnit x ↔ ∃ a : k, a ≠ 0 ∧ algebraMap k periods a = x) ∧
    Nonempty (kˣ ≃* periodsˣ) := by
  have ho : R.presentations.O := by
    rintro _ ⟨S,hS,rfl⟩
    exact (O_equiv _ _).mp (o S hS)
  have hu : R.presentations.Upper := by
    rintro _ ⟨S,hS,rfl⟩
    exact (Zariski.bound_iff _ _).mp (u S hS)
  exact ⟨proposition_7_1 (R.reduction T) ho hu,⟨unit_group (R.reduction T) ho hu⟩⟩

theorem Catalogue.dimension (o : C.O) (u : C.U) (S : DiagramSum) (hs : S ∈ C.diagrams) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range (entries S.R.P))) =
      Zariski.dimension (scalar bridge S.R.π) :=
  (o _ hs).equality S.R.invertible (u _ hs)

end GammaPeriods.Article
