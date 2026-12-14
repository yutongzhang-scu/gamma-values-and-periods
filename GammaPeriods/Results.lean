import GammaPeriods.External
import GammaPeriods.DirectSum
import GammaPeriods.ComplexLimit
import GammaPeriods.ProductsFamily
import GammaPeriods.SmallDenominators
import GammaPeriods.BetaTypes

noncomputable section
namespace GammaPeriods.Article
open Descent Tower KZ Weights IntermediateField

variable {C : Catalogue} (R : ComparisonFacts C) (o : C.O)

namespace ComparisonFacts

include R o in
theorem first : First periods := R.refs.theorem_1_1 o

def galois : Gal(allGamma periods / F) ≃ₜ* complexLimit :=
  complexGalois (tower R.refs.library (R.refs.orbit_iff.mp o))

include R o in
theorem ranks (N : ℕ) (hn : 2 < N) :
    Algebra.trdeg k (reducedField N) = ↑(r N) ∧
    Algebra.trdeg k (K N) = ↑(1 + N.totient / 2 : ℕ) :=
  proposition_2_2 R.refs.library (R.refs.orbit_iff.mp o) N hn

section
variable {N : ℕ} [NeZero N] [Fact (2 < N)]

include R o in
theorem second (T : CMFacts N) : ∃ c : Weights.Char N, Main periods c :=
  R.refs.theorem_1_2 o T.motives

include R o in
theorem any_choice (T : CMFacts N) {c : Weights.Char N} (h : realizes c) :
    Main periods c :=
  any_representatives R.refs.library (R.refs.orbit_iff.mp o) T.motives.data h

include R o in
theorem finite_certificate (hn : N ∈ Fermat.betaLevels) :
    ∃ c : Weights.Char N, Main periods c :=
  R.refs.library.columns.second (R.refs.library.orbit (R.refs.orbit_iff.mp o))
    (Fermat.typePeriods_of_level hn)

include R o in
theorem profile_iff (p q : Exps) :
    IsAlgebraic ℚ (A N p.1 p.2 / A N q.1 q.2) ↔
      profile (N := N) p.1 p.2 = profile q.1 q.2 :=
  ratio_iff R.refs.library (R.refs.orbit_iff.mp o) (N := N) p q

include R o in
theorem independent {ι : Type} (p : ι → Exps)
    (h : LinearIndependent ℚ (fun i ↦ profile (N := N) (p i).1 (p i).2)) :
    AlgebraicIndependent k (fun i ↦ A N (p i).1 (p i).2) :=
  lemma_5_1 R.refs.library (R.refs.orbit_iff.mp o) (N := N) p h

end

include R o in
theorem products :
    (∀ p : GammaProduct, Module.finrank F F⟮p.value⟯ = p.weight.den) ∧
    ∀ {ι : Type} (p : ι → GammaProduct),
      Function.Injective (fun i ↦ Int.fract (p i).weight) →
      LinearIndependent F (fun i ↦ (p i).value) := by
  have H := tower R.refs.library (R.refs.orbit_iff.mp o)
  exact ⟨GammaProduct.degree H,fun {_} ↦ GammaProduct.independent H⟩

include R o in
theorem units (A : ArithmeticFacts C) (u : C.U) :
    (∀ x : periods, IsUnit x ↔ ∃ a : k, a ≠ 0 ∧ algebraMap k periods a = x) ∧
    Function.Bijective (Units.map (algebraMap k periods).toMonoidHom) :=
  ⟨R.refs.proposition_7_1 o (A.reduction R) u,
    (R.refs.unit_group o (A.reduction R) u).bijective⟩

end ComparisonFacts

/-- One application for all denominators. The logically independent parts
remain implications. In particular U is local to the final result. -/
theorem results (T : ∀ (n : ℕ) [NeZero n] [Fact (2 < n)], CMFacts n)
    (A : ArithmeticFacts C) (R : ComparisonFacts C) (o : C.O) :
    First periods ∧
    Nonempty (Gal(allGamma periods / F) ≃ₜ* complexLimit) ∧
    (∀ (n : ℕ) [NeZero n] [Fact (2 < n)], ∃ c : Weights.Char n, Main periods c ∧
      (∀ x : ℂ, x ∈ periods ∧ IsAlgebraic (K n) x ↔
        ∃! a : Dplus n →₀ k, a.sum (fun v b ↦ algebraMap k ℂ b * value c v.val) = x)) ∧
    (∀ n : ℕ, 2 < n → Algebra.trdeg k (reducedField n) = ↑(r n) ∧
      Algebra.trdeg k (K n) = ↑(1 + n.totient / 2 : ℕ)) ∧
    (∀ p : GammaProduct, Module.finrank F F⟮p.value⟯ = p.weight.den) ∧
    (∀ {ι : Type} (p : ι → GammaProduct),
      Function.Injective (fun i ↦ Int.fract (p i).weight) →
      LinearIndependent F (fun i ↦ (p i).value)) ∧
    (C.U → Function.Bijective (Units.map (algebraMap k periods).toMonoidHom)) := by
  refine ⟨R.first o,⟨R.galois o⟩,?_,R.ranks o,(R.products o).1,(R.products o).2,
    fun u ↦ (R.units o A u).2⟩
  intro n _ _
  obtain ⟨c,h⟩ := R.second o (T n)
  exact ⟨c,h,h.unique_expansion⟩

end GammaPeriods.Article
