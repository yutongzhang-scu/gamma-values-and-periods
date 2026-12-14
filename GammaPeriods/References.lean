import GammaPeriods.Squares
import GammaPeriods.GradedCurve
import GammaPeriods.Sources
import GammaPeriods.CurveInputs
import GammaPeriods.Article
import GammaPeriods.BaseExtension
import GammaPeriods.Spread

noncomputable section
namespace GammaPeriods.Article
open Descent KZ SNC Matrix Monodromy Transport Weights Tower

/-- Direct sum over one field, with comparison squares before evaluating blocks. -/
structure DiagramSum where
  L : IntermediateField ℚ k
  [finite : FiniteDimensional ℚ L]
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  K : Type
  [finK : Fintype K]
  [decK : DecidableEq K]
  M : Matrix J J ℂ
  ρ : L.fixingSubgroup →* Matrix J J Two.Q
  R : ComparisonDiagram K ρ M

attribute [instance] DiagramSum.finite DiagramSum.fin DiagramSum.dec DiagramSum.finK DiagramSum.decK

def DiagramSum.system (S : DiagramSum) : System where
  L := S.L
  J := S.J
  K := S.K
  M := S.M
  ρ := S.ρ
  R := S.R.resolution

structure Realized (S : System) (N : ℕ) [NeZero N] [Fact (2 < N)] where
  B : Betti S N
  beilinson : ∀ j : k →+* Two.C, ∃ D : Two.Filtered S.ρ j, Nonempty (GradedCurve B D)

/-- Inputs before simultaneous presentation, calculation of the SNC
blocks and the Fourier, Tate and Hodge--Tate arguments. -/
structure References where
  relative : Set Piece
  geometric : DiagramSum → Prop
  hms : ∀ v : ℝ, Vol v → ∃ P ∈ relative, (v : ℂ) ∈ P.span
  direct_sum : ∀ (N : ℕ) [NeZero N] [Fact (2 < N)] (s : Finset Piece), ↑s ⊆ relative →
    ∃ S : DiagramSum, geometric S ∧ Nonempty (Realized S.system N) ∧
      ∀ P ∈ s, P.Summand S.system
  separation : Two.TateSen

namespace References
variable (C : References)

def sources : Sources where
  relative := C.relative
  geometric S := ∃ T, C.geometric T ∧ T.system = S
  family N _ S := ∀ [Fact (2 < N)], Nonempty (Realized S N)
  hms := C.hms
  direct_sum N _ _ pieces hp := by
    obtain ⟨T,hT,hr,hp'⟩ := C.direct_sum N pieces hp
    exact ⟨T.system,⟨T,hT,rfl⟩,hr,hp'⟩
  fermat _ _ _ _ hf := (Classical.choice hf).B.forms
  comparison _ _ _ _ hf j := by
    obtain ⟨D,⟨G⟩⟩ := (Classical.choice hf).beilinson j
    exact ⟨D,⟨G.rotations⟩⟩
  separation := C.separation

def library : Library := C.sources.library

def O : Prop := ∀ S, C.geometric S → Monodromy.O S.R.π S.R.P

def U : Prop := ∀ S, C.geometric S → Zariski.bound (scalar bridge S.R.π) S.R.P

def Reduction : Prop := ∀ S, C.geometric S →
  ∃ E : Frobenius.Spread (scalar bridge S.ρ), E.weil

theorem orbit_iff : C.O ↔ C.library.O := by
  constructor
  · rintro h _ ⟨S,hS,rfl⟩
    exact (Monodromy.O_equiv _ _).mp (h _ hS)
  · exact fun h S hS ↦ (Monodromy.O_equiv _ _).mpr (h S.system ⟨S,hS,rfl⟩)

theorem upper_iff : C.U ↔ C.library.Upper := by
  constructor
  · rintro h _ ⟨S,hS,rfl⟩
    exact (Zariski.bound_iff _ _).mp (h _ hS)
  · exact fun h S hS ↦ (Zariski.bound_iff _ _).mpr (h S.system ⟨S,hS,rfl⟩)

theorem good (T : C.Reduction) : GoodReduction C.library.presentations :=
  ⟨by
    rintro _ ⟨S,hS,rfl⟩
    obtain ⟨E,h⟩ := T S hS
    exact ⟨E.raw h,E.estimates h⟩⟩

end References

namespace References
variable (C : References) (o : C.O)

include o in
theorem theorem_1_1 : First periods :=
  Article.theorem_1_1 C.library (C.orbit_iff.mp o)

def profinite : Gal(allGamma periods / Fr periods) ≃ₜ* limit periods :=
  Article.profinite C.library (C.orbit_iff.mp o)

include o in
theorem theorem_1_2 {N : ℕ} [NeZero N] [Fact (2 < N)] (T : Cyclotomic.Motives N) :
    ∃ c : Weights.Char N, Main periods c :=
  Article.theorem_1_2 C.library (C.orbit_iff.mp o) T.data

include o in
theorem proposition_7_1 (T : C.Reduction) (u : C.U) (x : periods) :
    IsUnit x ↔ ∃ a : k, a ≠ 0 ∧ algebraMap k periods a = x :=
  Article.proposition_7_1 (C.good T) (C.orbit_iff.mp o) (C.upper_iff.mp u) x

def unit_group (T : C.Reduction) (u : C.U) : kˣ ≃* periodsˣ :=
  Article.unit_group (C.good T) (C.orbit_iff.mp o) (C.upper_iff.mp u)

end References

end GammaPeriods.Article
