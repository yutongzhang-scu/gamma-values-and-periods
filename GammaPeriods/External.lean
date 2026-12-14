import GammaPeriods.References
import GammaPeriods.CurveProjectors

noncomputable section
namespace GammaPeriods.Article
open KZ Monodromy Transport Weights

/-- A collection of absolute and relative systems. The predicates select the
geometric objects to which comparison and monodromy assertions apply. -/
structure Catalogue where
  pieces : Set Piece
  diagrams : Set DiagramSum
  curve : ∀ (N : ℕ) [NeZero N] [Fact (2 < N)] (S : DiagramSum), Betti S.system N → Prop

/-- External facts in coordinates. No orbit hypothesis or dimension bound
is part of this input. In particular, the data on the curve only see the
holomorphic subspace, not the computation of its basis or its characters. -/
structure ComparisonFacts (C : Catalogue) where
  hms : ∀ v : ℝ, Vol v → ∃ P ∈ C.pieces, (v : ℂ) ∈ P.span
  sums : ∀ (N : ℕ) [NeZero N] [Fact (2 < N)] (s : Finset Piece), ↑s ⊆ C.pieces →
    ∃ S ∈ C.diagrams, (∃ B, C.curve N S B) ∧ ∀ P ∈ s, P.Summand S.system
  genus : ∀ (N : ℕ) [NeZero N] [Fact (2 < N)] (S : DiagramSum) (B : Betti S.system N),
    C.curve N S B → Module.finrank ℂ B.B.D.W = (N-1)*(N-2)/2
  filtered : ∀ (N : ℕ) [NeZero N] [Fact (2 < N)] (S : DiagramSum) (B : Betti S.system N),
    C.curve N S B → ∀ j : k →+* Two.C, ∃ D : Two.Filtered S.ρ j, Nonempty (Filtration B D)
  tateSen : Two.TateSen

namespace Catalogue
variable (C : Catalogue)

def O : Prop := ∀ S ∈ C.diagrams, Monodromy.O S.R.π S.R.P

def U : Prop := ∀ S ∈ C.diagrams, Zariski.bound (scalar bridge S.R.π) S.R.P

theorem relative (o : C.O) (S : DiagramSum) (hs : S ∈ C.diagrams) :
    Monodromy.O S.ρ S.M := Monodromy.relative _ S.R (o S hs)

end Catalogue

variable {C : Catalogue}

def ComparisonFacts.refs (R : ComparisonFacts C) : References where
  relative := C.pieces
  geometric S := S ∈ C.diagrams
  hms := R.hms
  direct_sum N _ _ s h := by
    obtain ⟨S,hS,⟨B,hB⟩,hs⟩ := R.sums N s h
    refine ⟨S,hS,⟨B,fun j ↦ ?_⟩,hs⟩
    obtain ⟨D,⟨F⟩⟩ := R.filtered N S B hB j
    exact ⟨D,⟨F.graded (R.genus N S B hB)⟩⟩
  separation := R.tateSen

open GammaPeriods.Cyclotomic

/-- Rank-one tensor constructions, effective comparison, CM existence,
absolute Hodge classes and the functorial Jacobian comparison. -/
structure CMFacts (N : ℕ) [NeZero N] [Fact (2 < N)] where
  tensors : Tensors N
  ambient : Set Ambient
  realization : ∀ u, EigenTensor tensors ambient u
  absoluteHodge : Deligne ambient
  effective : Set Effective
  hms : HMS effective
  cmTypes : CMTypes tensors effective
  jacobian : AbelJacobi tensors

def CMFacts.motives {N : ℕ} [NeZero N] [Fact (2 < N)] (T : CMFacts N) : Motives N :=
  ⟨T.tensors,T.ambient,T.realization,T.absoluteHodge,T.effective,T.hms,T.cmTypes,T.jacobian.model⟩

open Frobenius

/-- The smooth terms at the chosen place are recorded with their actual
cohomological degree. The weight estimate only concerns individual strata. -/
structure ArithmeticFacts (C : Catalogue) where
  smooth : ℕ → ℕ → Stratum → Prop
  spreading : ∀ S ∈ C.diagrams, ∃ A : Spread (scalar bridge S.ρ),
    ∀ i p hp t, smooth A.q (A.a i - p) ((A.strata i p hp).terms t)
  weilII : ∀ q j T, smooth q j T → T.weil q j

theorem ArithmeticFacts.reduction (A : ArithmeticFacts C) (R : ComparisonFacts C) :
    R.refs.Reduction := by
  intro S hS
  obtain ⟨E,hE⟩ := A.spreading S hS
  exact ⟨E,fun i p hp t ↦ A.weilII _ _ _ (hE i p hp t)⟩

end GammaPeriods.Article
