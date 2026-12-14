import GammaPeriods.Corollary

noncomputable section
namespace GammaPeriods
open Descent

/-- Each product can have its own finite list, including the empty list. -/
structure GammaProduct where
  n : ℕ
  q : Fin n → ℚ
  m : Fin n → ℤ
  valid : ∀ i, 0 < q i ∧ q i < 1

namespace GammaProduct

def value (p : GammaProduct) := ∏ i, G (p.q i) ^ p.m i
def weight (p : GammaProduct) := ∑ i, (p.m i : ℚ) * p.q i

variable {P : Subalgebra k ℂ} (H : GammaTowerInput P)
include H

theorem degree (p : GammaProduct) :
    Module.finrank (Fr P) (IntermediateField.adjoin (Fr P) {p.value}) = p.weight.den :=
  product_degree H Finset.univ p.q (fun i _ ↦ p.valid i) p.m

/-- Use the disjoint union of argument lists for each finite subfamily. -/
theorem independent {κ : Type} (p : κ → GammaProduct)
    (h : Function.Injective (fun i ↦ Int.fract (p i).weight)) :
    LinearIndependent (Fr P) (fun i ↦ (p i).value) := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let I := Σ i : s, Fin (p i.val).n
  let q : I → ℚ := fun a ↦ (p a.1.val).q a.2
  let m : s → I → ℤ := fun i a ↦ if a.1 = i then (p a.1.val).m a.2 else 0
  have eq (i : s) : ratProduct Finset.univ q (m i) = (p i.val).value := by
    unfold ratProduct
    rw [Fintype.prod_sigma]
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [value,m,q]
    intro j _ hj
    simp [m,hj]
  have es (i : s) : ratSum Finset.univ q (m i) = (p i.val).weight := by
    unfold ratSum
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [weight,m,q]
    intro j _ hj
    simp [m,hj]
  have hi : Function.Injective (fun i ↦ Int.fract (ratSum Finset.univ q (m i))) := by
    simp_rw [es]
    exact h.comp Subtype.val_injective
  have a := product_independence H Finset.univ q (fun i _ ↦ (p i.1.val).valid i.2) m hi
  rw [funext eq] at a
  exact a

end GammaProduct
end GammaPeriods
