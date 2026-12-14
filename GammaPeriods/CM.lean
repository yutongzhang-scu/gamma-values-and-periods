import GammaPeriods.Lattice
import GammaPeriods.Pi

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

abbrev Char (N : ℕ) := Multiplicative (D N) →* ℂ
variable {P : Subalgebra k ℂ} {c : Char N}

def typesRealized (P : Subalgebra k ℂ) (c : Char N) : Prop :=
  ∀ v : D N, isType v.val → value c v ∈ P

theorem value_add (c : Char N) (u v : D N) :
    value c (u+v) = value c u * value c v := map_mul c _ _

variable [Fact (2 < N)] (R : typesRealized P c)
include R
theorem in_ring (v : D N) (hv : v.val ∈ positive N) : value c v ∈ P := by
  obtain ⟨s,f,hf,he⟩ := split_positive v hv
  let w : ℕ → D N := fun i ↦ ⟨f i,fun h ↦ ((hf i).2 h).trans ((hf i).2 1).symm⟩
  have e : v = ∑ i ∈ Finset.range s, w i := by
    apply Subtype.ext
    exact he.trans (map_sum (D N).subtype w (Finset.range s)).symm
  rw [e]
  suffices ∀ t : Finset ℕ, value c (∑ i ∈ t, w i) ∈ P from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp [value]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,value_add]
    exact P.mul_mem (R _ (hf i)) ih

theorem in_field (v : D N) : value c v ∈ Fr P := by
  classical
  let : NeZero N := ⟨by have := Fact.out (p := 2 < N); omega⟩
  obtain ⟨h,_,hh⟩ := Finset.exists_min_image Finset.univ v.val Finset.univ_nonempty
  let u : D N := ⟨fun _ ↦ max (-v.val h) 0,fun _ ↦ rfl⟩
  have hu : u.val ∈ positive N := fun i ↦ le_max_right _ _
  have hv : (v+u).val ∈ positive N := by
    intro i
    change 0 ≤ v.val i + max (-v.val h) 0
    have := hh i (Finset.mem_univ _)
    omega
  have e := (Fr P).div_mem (subset_Fr (in_ring R _ hv)) (subset_Fr (in_ring R _ hu))
  rwa [value_add,mul_div_cancel_right₀ _ (value_ne c _)] at e

variable (O : EffectiveOrbit P c (positive N))
include O

theorem field_part (x : ℂ) :
    x ∈ Fr P ∧ IsAlgebraic (genField k c) x ↔ x ∈ genField k c :=
  orbit_field O retract retract_id (in_field R)

theorem ring_part (x : ℂ) :
    x ∈ P ∧ IsAlgebraic (genField k c) x ↔ x ∈ (coneEval k c (positive N)).range :=
  orbit_ring O retract retract_id (in_ring R)

omit R in
def ringEquiv : AddMonoidAlgebra k (Dplus N) ≃ₐ[k] (coneEval k c (positive N)).range :=
  AlgEquiv.ofInjective _ (coneEval_inj (orbit_independent O retract retract_id))

end GammaPeriods.Weights

