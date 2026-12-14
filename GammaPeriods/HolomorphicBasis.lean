import GammaPeriods.GradedCurve

noncomputable section
namespace GammaPeriods.Fermat.HodgeMap
open Regular
variable {N : ℕ} [Fact (2 < N)] {ζ : ℂ} {V : Type}
  [AddCommGroup V] [Module ℂ V] (D : HodgeMap N ζ V)

def sectionForm (i : Hol N) : D.W := ⟨coefficient i, D.regular i⟩

theorem section_independent : LinearIndependent ℂ D.sectionForm := by
  apply LinearIndependent.of_comp D.into
  exact independent (fun i : Hol N ↦ i.val) (fun _ _ h ↦ Subtype.ext h) D.root
    D.X D.Y D.form D.hol.nonzero D.hol.hx D.hol.hy

theorem section_span (genus : Module.finrank ℂ D.W = (N-1)*(N-2)/2) :
    Submodule.span ℂ (Set.range D.sectionForm) = ⊤ := by
  have h := Fact.out (p := 2 < N)
  have : Nonempty (Hol N) := ⟨⟨⟨1,1,by decide,by decide,by omega,by omega,by omega⟩,h⟩⟩
  exact D.section_independent.span_eq_top_of_card_eq_finrank ((hol_count N).trans genus.symm)

def sectionBasis (genus : Module.finrank ℂ D.W = (N-1)*(N-2)/2) :
    Module.Basis (Hol N) ℂ D.W :=
  Module.Basis.mk D.section_independent (D.section_span genus).ge

theorem holomorphic_range (genus : Module.finrank ℂ D.W = (N-1)*(N-2)/2) :
    LinearMap.range D.into = Submodule.span ℂ (Set.range D.form) := by
  rw [LinearMap.range_eq_map, ← D.section_span genus, Submodule.map_span, ← Set.range_comp]
  rfl

end GammaPeriods.Fermat.HodgeMap

noncomputable section
namespace GammaPeriods.Article
open Matrix Monodromy Transport Weights
variable {N : ℕ} [NeZero N] [Fact (2 < N)] {S : System} {j : k →+* Two.C}

/-- Comparison on the curve using the full holomorphic space, before
identifying a basis of differentials or any particular Hodge indices. -/
structure Filtration (P : Betti S N) (D : Two.Filtered S.ρ j) where
  t : S.J → k
  x : S.J → k
  y : S.J → k
  hodge : ∀ i, t i ≠ 0 → ∃ v : Fin P.B.n → ℂ, v ≠ 0 ∧
    P.B.D.X v = algebraMap k ℂ (x i) • v ∧
    P.B.D.Y v = algebraMap k ℂ (y i) • v ∧
    (D.r i = 0 ∨ D.r i = 1) ∧
    (D.r i = 1 ↔ v ∈ LinearMap.range P.B.D.into)
  projection : P.R.T.map embedding * D.B.val = D.B.val * (diagonal t).map j
  first : P.R.X.map embedding * D.B.val = D.B.val * (diagonal x).map j
  second : P.R.Y.map embedding * D.B.val = D.B.val * (diagonal y).map j
  e : S.J
  degree : D.r e = 1
  loop : (P.project none).map embedding * D.B.val =
    D.B.val * (diagonal (Pi.single e (1:k))).map j

def Filtration.graded {P : Betti S N} {D : Two.Filtered S.ρ j} (R : Filtration P D)
    (g : Module.finrank ℂ P.B.D.W = (N-1)*(N-2)/2) : GradedCurve P D where
  t := R.t
  x := R.x
  y := R.y
  hodge i hi := by rw [← P.B.D.holomorphic_range g]; exact R.hodge i hi
  projection := R.projection
  first := R.first
  second := R.second
  e := R.e
  degree := R.degree
  loop := R.loop

end GammaPeriods.Article
