import GammaPeriods

open Lean

/- Inspect every declaration in each imported project module, including
generated declarations. Fail if any dependency is outside the allowlist. -/
run_elab do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  for (modName, modData) in env.header.moduleNames.zip env.header.moduleData do
    unless (`GammaPeriods).isPrefixOf modName do continue
    modules := modules + 1
    for ci in modData.constants do
      if ci.isTheorem then thms := thms + 1
      total := total + 1
      for ax in ← Lean.collectAxioms ci.name do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} used by {ci.name} in {modName}"
  if modules != 144 then throwError "Unexpected module count {modules}"
  if thms == 0 then throwError "No theorems checked"
  logInfo m!"PASS | modules {modules} | declarations {total} | theorem declarations {thms}"
  logInfo m!"Allowed axioms: {allowed}"

#print axioms GammaPeriods.Claims.theorem_1_1
#print axioms GammaPeriods.Claims.theorem_1_2
#print axioms GammaPeriods.Claims.proposition_2_1
#print axioms GammaPeriods.Claims.proposition_2_2
#print axioms GammaPeriods.Claims.lemma_3_1
#print axioms GammaPeriods.Claims.lemma_3_2
#print axioms GammaPeriods.Claims.lemma_4_1
#print axioms GammaPeriods.Claims.lemma_4_2
#print axioms GammaPeriods.Claims.lemma_5_1
#print axioms GammaPeriods.Claims.lemma_5_2
#print axioms GammaPeriods.Claims.corollary_6_1
#print axioms GammaPeriods.Claims.proposition_7_1

open GammaPeriods
#print axioms Monodromy.O.lower
#print axioms Article.Catalogue.dimension
#print axioms Article.EffectiveFacts.units
#print axioms Article.results
#print axioms Article.ComparisonFacts.any_choice
#print axioms Article.ComparisonFacts.substitution
#print axioms Article.ComparisonFacts.finite_certificate
#print axioms Article.ComparisonFacts.products
#print axioms Article.ComparisonFacts.units
#print axioms Article.third_example
#print axioms Article.third_cube
#print axioms Article.third_exclusion
#print axioms Article.exact_fourteen
#print axioms Article.other_two
#print axioms Article.distinct_weights
#print axioms Distribution.algebraic_of_zero
#print axioms Distribution.upper_rat
#print axioms Weights.saturated
#print axioms Weights.Main.branches
#print axioms Weights.Main.semigroupEquiv
#print axioms Weights.Main.unique_expansion
#print axioms Tower.action_on_all
#print axioms Tower.compat
#print axioms Tower.allGamma_eq
#print axioms KZ.gamma_product
#print axioms KZ.gamma_power
#print axioms Fermat.cycle_period
#print axioms Fermat.extends_coefficient
#print axioms Fermat.typePeriods_of_level
#print axioms Fermat.fieldWeights_of_level
#print axioms Cyclotomic.line_projector
#print axioms Cyclotomic.matching_eval
#print axioms Cyclotomic.traceDual_apply
#print axioms SNC.Auxiliary.chart
#print axioms SNC.Auxiliary.reset_commute
#print axioms SNC.Diagram.reduction
#print axioms SNC.Squares.entry
#print axioms Monodromy.Zariski.connected
#print axioms Monodromy.relative
#print axioms Monodromy.irreducible
#print axioms Transport.Two.eigen_base_change
#print axioms Transport.Two.Filtered.target
#print axioms Transport.Twists.finite_separate
#print axioms Frobenius.Raw.data
#print axioms Article.inverse_algebraic

#print axioms Weights.Lines.exact_power
#print axioms Fermat.carry_sum
#print axioms Fermat.power_in_field
#print axioms Fermat.betaMonomial.transform
#print axioms Article.ComparisonFacts.power_action

#print axioms Article.ComparisonFacts.finite_motion
#print axioms Article.ComparisonFacts.scaling
#print axioms Article.chart_fractions
#print axioms Article.ComparisonFacts.rational_scaling
