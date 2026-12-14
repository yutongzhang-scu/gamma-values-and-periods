import GammaPeriods.Frobenius
import GammaPeriods.Paper

noncomputable section
namespace GammaPeriods.Paper
open Descent Tower Weights KZ IntermediateField

/-- The geometric inputs used for the unit theorem. They are separate
from the dimension bound and from polynomial preservation. -/
structure UnitGeometry (C : Geometry periods) : Prop where
  absolute : ∀ A, C.allowed A → IsUnit A.M.det ∧ IsDomain A.coordRing
  relative : ∀ x ∈ periods, ∀ y ∈ periods,
    ∃ A : Absolute, C.allowed A ∧
    ∃ J : Type, ∃ _ : Fintype J, ∃ _ : DecidableEq J,
    ∃ M : Matrix J J ℂ, ∃ G : Submonoid (Matrix J J ℂ),
    Nonempty (Projection A J M G) ∧ Nonempty (Frobenius.Data G) ∧
    ∃ p q : MvPolynomial (J × J) k, MvPolynomial.aeval (entries M) p = x ∧
      MvPolynomial.aeval (entries M) q = y

def Upper (C : Geometry periods) : Prop := ∀ A, C.allowed A → A.U

variable {C : Geometry periods} (S : UnitGeometry C) (O : C.Orbit) (U : Upper C)
include S O U

theorem unit_data : UnitInput periods := by
  intro x hx y hy
  obtain ⟨A,ha,J,fin,dec,M,G,⟨pr⟩,⟨D⟩,p,q,hp,hq⟩ := S.relative x hx y hy
  obtain ⟨h,irr⟩ := S.absolute A ha
  exact pr.system (O A ha) (U A ha) h irr p q hp hq (D.contract M pr.act pr.onto)

theorem proposition_7_1 (x : periods) :
    IsUnit x ↔ ∃ a : k, a ≠ 0 ∧ algebraMap k periods a = x :=
  unit_iff (unit_data S O U) x

def unit_group : kˣ ≃* periodsˣ := unitsEquiv (unit_data S O U)

end GammaPeriods.Paper
