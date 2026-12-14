import GammaPeriods.Laurent

noncomputable section
open Real
namespace GammaPeriods

namespace Descent
open AddMonoidAlgebra
variable {L : Type} [Field L]

/-- Order at zero. The value at the zero polynomial is immaterial. -/
def ord (f : Laurent L ℤ) : ℤ := by
  classical
  exact if h : f.coeff.support.Nonempty then f.coeff.support.min' h else 0

theorem ord_mem {f : Laurent L ℤ} (h : f ≠ 0) : ord f ∈ f.coeff.support := by
  have hs := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp h)
  rw [ord, dite_eq_left hs]
  exact Finset.min'_mem _ _

theorem ord_le {f : Laurent L ℤ} {a : ℤ} (ha : a ∈ f.coeff.support) : ord f ≤ a := by
  rw [ord, dite_eq_left (show f.coeff.support.Nonempty from ⟨a,ha⟩)]
  exact Finset.min'_le _ _ ha

theorem ord_mul {f g : Laurent L ℤ} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord (f*g) = ord f + ord g := by
  have hu : UniqueAdd f.coeff.support g.coeff.support (ord f) (ord g) := by
    intro a b ha hb h
    have := ord_le ha
    have := ord_le hb
    omega
  apply le_antisymm
  · apply ord_le
    rw [Finsupp.mem_support_iff, coeff_mul_add_of_uniqueAdd hu]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (ord_mem hf))
      (Finsupp.mem_support_iff.mp (ord_mem hg))
  · obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_add.mp
      (support_coeff_mul_subset _ _ (ord_mem (mul_ne_zero hf hg)))
    exact he ▸ add_le_add (ord_le ha) (ord_le hb)

theorem ord_single (v : ℤ) {a : L} (ha : a ≠ 0) : ord (single v a) = v := by
  have h := ord_mem ((single_ne_zero (m := v)).mpr ha)
  rw [coeff_single, Finsupp.support_single v ha, Finset.mem_singleton] at h
  exact h

theorem ord_one : ord (1 : Laurent L ℤ) = 0 := by
  rw [one_def, ord_single _ one_ne_zero]

theorem ord_pow {f : Laurent L ℤ} (hf : f ≠ 0) (n : ℕ) :
    ord (f^n) = (n : ℤ) * ord f := by
  induction n with
  | zero => simp [ord_one]
  | succ n ih =>
    rw [pow_succ, ord_mul (pow_ne_zero n hf) hf, ih]
    push_cast
    ring

end Descent

end GammaPeriods
