import GammaPeriods

open GammaPeriods GammaPeriods.KZ GammaPeriods.Weights GammaPeriods.Descent
open IntermediateField

section
open GammaPeriods.Article
variable {C : Catalogue} (R : ComparisonFacts C) (o : C.O)
include R o

example : Module.finrank F F⟮G (1/3)⟯ = 3 ∧ G (1/3) ∉ F :=
  third_exclusion R.refs.library (R.refs.orbit_iff.mp o)

example : G (1/3)^3 / (↑Real.pi : ℂ)^2 ∈ F ∧
    G (1/3)^3 / (↑Real.pi : ℂ)^2 ∉ periods :=
  third_example R.refs.library (R.refs.orbit_iff.mp o)

example : Algebra.trdeg ℚ (adjoin ℚ (reducedGenerators 14)) = 3 :=
  exact_fourteen R.refs.library (R.refs.orbit_iff.mp o)

example : Nonempty (Gal(Tower.allGamma periods / F) ≃ₜ* Tower.complexLimit) :=
  ⟨R.galois o⟩

example (p : GammaProduct) : Module.finrank F F⟮p.value⟯ = p.weight.den :=
  (R.products o).1 p

example (T : ArithmeticFacts C) (u : C.U) :
    Function.Bijective (Units.map (algebraMap k periods).toMonoidHom) :=
  (R.units o T u).2

local instance : Fact (2 < 14) := ⟨by decide⟩
example : ∃ c : Weights.Char 14, Main periods c := R.finite_certificate o (by decide)

variable {N : ℕ} [NeZero N] [Fact (2 < N)] (T : CMFacts N)
include T

example (z : ℂ) (b : ℚ) (m : ℕ → ℚ) (hz : Branch N b m z) :
    (z ∈ F ↔ integral (profile (N := N) b m)) ∧
    (z ∈ periods ↔ effective (profile (N := N) b m)) := by
  obtain ⟨c,t⟩ := R.second o T
  exact t.branches hz

example : Nonempty (AddMonoidAlgebra k (Dplus N) ≃ₐ[k] Main.algebraicPart periods N) := by
  obtain ⟨c,t⟩ := R.second o T
  exact ⟨t.semigroupEquiv⟩

end

#check Article.results
#check Article.Catalogue.dimension
#check Article.EffectiveFacts.units
#check Article.ComparisonFacts.substitution
#check Article.ComparisonFacts.any_choice
#check Tower.action_on_all
#check Tower.compat
#check Weights.Main.unique_expansion
#check Weights.saturated

-- No geometric assumptions.
example : G (1/3) ^ 3 / ↑Real.pi ∈ periods := Paper.third_period

example : gamma 14 9 ^ 14 ∈ periods := gamma_power (by decide) (by decide)

example : Algebra.trdeg ℚ (adjoin ℚ (reducedGenerators 14)) ≤ 3 :=
  gmr_counterexample_rat.1

example : Fermat.TypePeriods 14 := Fermat.typePeriods_of_level (by decide)
example : Fermat.TypePeriods 42 := Fermat.types_42

-- Conditional applications. Both the data and the orbit hypothesis are arguments.
section
variable (C : Fermat.Systems) (o : C.O)
include o

example : (↑Real.pi : ℂ)⁻¹ ∉ periods := (C.first o).inv

example : Module.finrank Paper.F Paper.F⟮gamma 3 1⟯ = 3 :=
  (C.first o).degree (by decide) (by decide) (by decide)

local instance : Fact (2 < 14) := ⟨by decide⟩

example : ∃ c : Weights.Char 14, Main periods c :=
  Fermat.second_of_level (N := 14) (by decide) C o

example {N : ℕ} [NeZero N] [Fact (2 < N)] (b : ℚ) (m : ℕ → ℚ)
    (h : A N b m ∈ periods) : effective (profile (N := N) b m) := by
  obtain ⟨c,r⟩ := Weights.choice (N := N)
  exact (C.necessary o r).ring_test b m h

end

-- Print hypotheses and output types alongside the audit.
#check Paper.theorem_1_1
#check Paper.theorem_1_2
#check Paper.proposition_7_1
#check Realization.Inputs.first
#check Realization.Inputs.second
#check Realization.Inputs.unit_iff
#check Fermat.Input.first
#check Fermat.Systems.first
#check Fermat.Systems.necessary
#check Fermat.Systems.second
#check Fermat.second_of_level
#check Fermat.typePeriods_of_level
#check Distribution.upper
#check Distribution.algebraic_of_zero
#check gamma_fourteen
#print First
#print Weights.Main
#print Fermat.Systems
#print Fermat.TypePeriods
#print Absolute.O
#print Absolute.U

section
local instance : Fact (2 < 11) := ⟨by decide⟩

example (b : ℚ) (m : ℕ → ℚ) (h : integral (profile (N := 11) b m)) :
    A 11 b m ∈ Fr periods :=
  Fermat.field_sufficient (by decide) b m h

example (b : ℤ) (m : ℕ → ℤ) (h : (23 : ℤ) ∣ S 23 m) :
    A 23 b (fun i ↦ m i) ∈ Fr periods :=
  Fermat.congr_sufficient (by decide) b m h

example (C : Realization.CycleInputs) (o : C.O) :
    ∃ c : Weights.Char 11, Fermat.FieldConclusion c :=
  Fermat.field_of_level (by decide) C o
end

#check Transport.Twists.specialize
#check Transport.Twists.onKernel
#check ColumnSystem.motion
#check Realization.CycleInputs.first
#check Realization.CycleInputs.necessary
#check Realization.CycleInputs.second
#check Fermat.field_of_level
#check Fermat.field_sufficient
#check Fermat.JointMotion.congr
#check Fermat.second_of_cycles
#print Transport.Twists
#print Realization.Local
#print Realization.CycleData
#print Realization.CycleLevel
#print Realization.CycleInputs
#print Fermat.FieldConclusion
#print Fermat.fieldLevels
#print Fermat.betaLevels

#check Fermat.denominators
#check Fermat.carry_sum
#check Fermat.betaMonomial.transform
#check Article.ComparisonFacts.power_action

example (m : ℕ → ℚ) (h : ∀ a ∈ Finset.Ico 1 7, (m a).den ∣ 6) :
    A 7 (1/2) m ^ (7*6 : ℕ) ∈ Article.F := by
  have hd : (1 / 2 : ℚ).den = 2 := by norm_num
  exact (Fermat.power_in_field (N := 7) (q := 6) (1/2) m (by rw [hd]; decide) h).2

#check Article.ComparisonFacts.finite_motion
#check Article.ComparisonFacts.scaling
#check Article.ComparisonFacts.rational_scaling
