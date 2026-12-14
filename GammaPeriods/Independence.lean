import GammaPeriods.Arguments
import GammaPeriods.RationalProducts

noncomputable section
namespace GammaPeriods
open IntermediateField Descent Tower
variable {P : Subalgebra k ℂ} (H : GammaTowerInput P)

include H in
theorem powers_independent (n : Level) :
    LinearIndependent (Fr P) (fun i : Fin n.val ↦ x n ^ i.val) := by
  have he := degree H n
  rw [L,IntermediateField.adjoin.finrank (Radical.integral (pos n) (power H n))] at he
  have hl := linearIndependent_pow (K := Fr P) (x n)
  rw [he] at hl
  exact hl

def residue (n : Level) (r : ℤ) : Fin n.val :=
  ⟨(r % n.val).toNat,by
    have := Int.emod_lt_of_pos r (show (0:ℤ) < n.val by exact_mod_cast pos n)
    have := pos n
    omega⟩

theorem residue_cast (n : Level) (r : ℤ) : ((residue n r).val : ℤ) = r % n.val :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pos n).ne'))

variable {ι κ : Type} {s : Finset ι} {a : ι → ℕ}

include H in
theorem factor_unit (n : Level) (ha : ∀ i ∈ s, 0 < a i ∧ a i < n.val) (m : ι → ℤ) :
    ∃ u : (Fr P)ˣ, gammaMonomial n s a m =
      u • (x n ^ (residue n (gammaProfile s a m)).val) := by
  let r := gammaProfile s a m
  let t := (residue n r).val
  have d : (n.val : ℤ) ∣ r - t := by
    rw [show (t : ℤ) = _ from residue_cast n r]
    exact ⟨r / n.val,by have := Int.emod_add_mul_ediv r n.val; omega⟩
  have B := H.beta n n.property
  have e := (gamma_zpow_iff B (H.orbit n n.property) n.property _).mpr d
  let c : Fr P := ⟨_,(Fr P).mul_mem e (gammaCorrection_mem (m := m) B ha)⟩
  have hc : gammaMonomial n s a m = c.val * x n ^ t := by
    rw [gammaMonomial_factor n.property ha]
    change x n ^ r * _ = (x n ^ (r - (t:ℤ)) * _) * x n ^ t
    rw [mul_right_comm,← zpow_natCast,← zpow_add₀ (nz n),sub_add_cancel]
  have hn : c ≠ 0 := by
    intro h
    exact gammaMonomial_ne n.property ha (m := m) (by rw [hc,h]; simp)
  exact ⟨Units.mk0 c hn,hc⟩

include H in
theorem products_independent (n : Level) (ha : ∀ i ∈ s, 0 < a i ∧ a i < n.val)
    (m : κ → ι → ℤ) (h : Function.Injective (fun j ↦ residue n (gammaProfile s a (m j)))) :
    LinearIndependent (Fr P) (fun j ↦ gammaMonomial n s a (m j)) := by
  choose u hu using fun j ↦ factor_unit H n ha (m j)
  rw [funext hu]
  exact ((powers_independent H n).comp _ h).units_smul u

end GammaPeriods
