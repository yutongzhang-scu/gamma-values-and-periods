import GammaPeriods.ZeroWeight
import GammaPeriods.Paper

noncomputable section
namespace GammaPeriods.Paper
open Descent Tower Weights KZ IntermediateField

open Multiplicative

variable (C : Geometry periods) (O : C.Orbit) {N : ℕ} [NeZero N] [Fact (2 < N)]
include O

theorem any_representatives {c : Weights.Char N} (r : realizes c) : Main periods c := by
  obtain ⟨L,F,H⟩ := C.systems O N
  exact main_of_reps L F.types r (F.effective H r)

/-- Lemma 5.1, for arbitrary families with a common denominator. -/
theorem independent {ι : Type} (p : ι → Exps)
    (h : LinearIndependent ℚ (fun i ↦ wt N (p i))) :
    AlgebraicIndependent k (fun i ↦ expr N (ofAdd (p i))) := by
  obtain ⟨L,F,H⟩ := C.systems O N
  obtain ⟨c,r⟩ := choice (N := N)
  exact independent_weights (F.effective H r)
    (fun i ↦ (realization_compare r Distribution.zeroWeight).compare (p i).1 (p i).2) h

theorem algebraic_iff (p : Exps) :
    IsAlgebraic ℚ (expr N (ofAdd p)) ↔ wt N p = 0 := by
  refine ⟨fun h ↦ ?_,fun h ↦ Distribution.algebraic_of_zero h⟩
  by_contra hn
  have hi := independent C O (N := N) (fun _ : Unit ↦ p) (linearIndependent_unique_iff.mpr hn)
  exact (algebraicIndependent_singleton_iff ()).mp hi (h.tower_top k)

theorem ratio_iff (p q : Exps) :
    IsAlgebraic ℚ (expr N (ofAdd p) / expr N (ofAdd q)) ↔ wt N p = wt N q := by
  simpa only [ofAdd_sub,MonoidHom.map_div,map_sub,sub_eq_zero] using
    algebraic_iff C O (N := N) (p-q)

end GammaPeriods.Paper
