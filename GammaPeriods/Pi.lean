import GammaPeriods.Basic
import GammaPeriods.Axis

noncomputable section
open Real
namespace GammaPeriods

open Descent IntermediateField AddMonoidAlgebra

instance algClosedK : IsAlgClosed k :=
  (IsAlgClosed.algebraicClosure_eq_bot_iff k ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)

theorem piC_ne : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- Integer powers of the Tate period, with the algebraic factor removed. -/
def piChar : Multiplicative (⊤ : AddSubgroup ℤ) →* ℂ where
  toFun x := (↑Real.pi : ℂ) ^ (x.toAdd : ℤ)
  map_one' := zpow_zero _
  map_mul' _ _ := zpow_add₀ piC_ne _ _

def piLift : ℤ →+ (⊤ : AddSubgroup ℤ) where
  toFun n := ⟨n,trivial⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem piChar_apply (v : (⊤ : AddSubgroup ℤ)) :
    value piChar v = (↑Real.pi : ℂ) ^ (v : ℤ) := rfl

theorem pi_le {P : Subalgebra k ℂ} (hπ : ↑Real.pi ∈ P)
    (v : (⊤ : AddSubgroup ℤ)) (hv : (v : ℤ) ∈ AddSubmonoid.nonneg ℤ) :
    value piChar v ∈ P := by
  have h := P.pow_mem hπ (v : ℤ).toNat
  rw [← zpow_natCast, Int.toNat_of_nonneg (AddSubmonoid.mem_nonneg.mp hv)] at h
  exact h

theorem pi_field : genField k piChar = k⟮(↑Real.pi : ℂ)⟯ := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨v,rfl⟩
    exact IntermediateField.pow_mem _ (mem_adjoin_simple_self _ _) (v : ℤ)
  · apply adjoin_simple_le_iff.mpr
    exact subset_adjoin k _ ⟨piLift 1, zpow_one _⟩

theorem pi_polynomial : (coneEval k piChar (AddSubmonoid.nonneg ℤ)).range =
    Algebra.adjoin k {(↑Real.pi : ℂ)} := by
  apply le_antisymm
  · let A := Algebra.adjoin k {(↑Real.pi : ℂ)}
    have hA : ↑Real.pi ∈ A := Algebra.subset_adjoin (Set.mem_singleton _)
    rintro _ ⟨p,rfl⟩
    change coneEval k piChar (AddSubmonoid.nonneg ℤ) p ∈ A
    induction p using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add v a p _ _ ih =>
      rw [map_add, coneEval_single]
      exact A.add_mem (A.mul_mem (A.algebraMap_mem _) (pi_le hA _ v.property)) ih
  · apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    let v : cone (⊤ : AddSubgroup ℤ) (AddSubmonoid.nonneg ℤ) :=
      ⟨piLift 1, show (0 : ℤ) ≤ 1 by decide⟩
    refine ⟨single v 1, ?_⟩
    change coneEval k piChar (AddSubmonoid.nonneg ℤ) (single v 1) = _
    rw [coneEval_single,map_one,one_mul]
    exact zpow_one _

variable {P : Subalgebra k ℂ}

/-- Concrete Tate-line specialization of the effective orbit condition. -/
def TateOrbit (P : Subalgebra k ℂ) : Prop := EffectiveOrbit P piChar (AddSubmonoid.nonneg ℤ)

theorem pi_field_intersection (O : TateOrbit P) (hπ : ↑Real.pi ∈ P) (x : ℂ) :
    x ∈ Fr P ∧ IsAlgebraic k⟮(↑Real.pi : ℂ)⟯ x ↔ x ∈ k⟮(↑Real.pi : ℂ)⟯ := by
  rw [← pi_field]
  exact orbit_field O piLift (fun _ ↦ rfl)
    (fun v ↦ (Fr P).pow_mem (subset_Fr hπ) (v : ℤ))

theorem pi_ring_intersection (O : TateOrbit P) (hπ : ↑Real.pi ∈ P) (x : ℂ) :
    x ∈ P ∧ IsAlgebraic k⟮(↑Real.pi : ℂ)⟯ x ↔ x ∈ Algebra.adjoin k {(↑Real.pi : ℂ)} := by
  rw [← pi_field, ← pi_polynomial]
  exact orbit_ring O piLift (fun _ ↦ rfl) (pi_le hπ)

theorem inv_pi_not_period (O : TateOrbit P) : (↑Real.pi : ℂ)⁻¹ ∉ P := by
  intro hx
  obtain ⟨z,hz,he⟩ := orbit_nonneg O (AddMonoidHom.id ℤ) (fun _ h ↦ h)
    hx (inv_ne_zero piC_ne) (one_ne_zero : (1 : k) ≠ 0) (piLift (-1)) 1
    (by rw [map_one,one_mul,pow_one]; exact (zpow_neg_one _).symm)
  change -1 = (↑(1 : ℕ) : ℤ) * z at he
  omega

theorem pi_not_square (O : TateOrbit P) {x : ℂ} (hx : x ^ 2 = ↑Real.pi) : x ∉ Fr P := by
  intro h
  have hn : x ≠ 0 := fun hz ↦ piC_ne (by simpa [hz] using hx.symm)
  have hd := orbit_dvd O (AddMonoidHom.id ℤ) h hn (one_ne_zero : (1 : k) ≠ 0)
    (piLift 1) 2 (by rw [map_one,one_mul,hx]; exact (zpow_one _).symm)
  exact (by decide : ¬ (↑(2 : ℕ) : ℤ) ∣ 1) hd

theorem sqrt_pi_not_quotient (O : TateOrbit P) : (↑(Real.sqrt Real.pi) : ℂ) ∉ Fr P := by
  apply pi_not_square O
  rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]

end GammaPeriods
