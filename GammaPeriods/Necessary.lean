import GammaPeriods.RadicalMotion

noncomputable section
namespace GammaPeriods.Descent
open AddMonoidAlgebra
variable {B L H : Type} [Field B] [Field L] [Algebra B L] [AddCommGroup H]
variable {D : AddSubgroup H} {c : Multiplicative D →* L}
variable {P : Subalgebra B L} {E : AddSubmonoid H}

theorem orbit_field_necessary [IsAlgClosed B] (h : EffectiveOrbit P c E) (r : H →+ D)
  (hr : ∀ v : D, r v = v) {x : L} :
  x ∈ Fr P ∧ IsAlgebraic (genField B c) x → x ∈ genField B c := by
  rintro ⟨hx,ha⟩
  obtain ⟨a,ha',b,hb,hb',rfl⟩ := mem_Fr.mp hx
  obtain ⟨T,u,v,rfl,rfl,_⟩ := h a ha' b hb
  obtain ⟨p,q,_,eq⟩ := T.descend r hr hb' ha
  rw [eq]
  exact (genField B c).div_mem (Chart.lift_mem B c _) (Chart.lift_mem B c _)

theorem orbit_ring_necessary [IsAlgClosed B] (h : EffectiveOrbit P c E) (r : H →+ D)
  (hr : ∀ v : D, r v = v) {x : L} :
  x ∈ P ∧ IsAlgebraic (genField B c) x → x ∈ (coneEval B c E).range := by
  rintro ⟨hx,ha⟩
  obtain ⟨T,u,v,rfl,_,hs⟩ := h x hx 1 P.one_mem
  obtain ⟨p,rfl⟩ := T.descend_regular r hr ha
  rw [Chart.coe_realize, lift_apply', Finsupp.sum]
  apply Subalgebra.sum_mem
  intro w hw
  have hw' : (w : H) ∈ (T.move (T.realize p)).coeff.support := by
    rw [Finsupp.mem_support_iff, T.move_realize_coeff]
    exact mul_ne_zero ((map_ne_zero (algebraMap B L)).mpr (Finsupp.mem_support_iff.mp hw)) (value_ne c w)
  exact ⟨single ⟨w,hs _ hw'⟩ (p.coeff w), coneEval_single B c E _ _⟩

end GammaPeriods.Descent

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ} {P : Subalgebra k ℂ} {c : Char N} {w : U N → ℚ} {y : ℂ}
variable (O : EffectiveOrbit P c (positive N))
include O

theorem field_test_necessary (C : compares c y w) : y ∈ Fr P → integral w := by
  intro hy h
  have h0 := C.ne
  obtain ⟨n,hn,v,hv,b,hb,he⟩ := C
  obtain ⟨z,hz⟩ := orbit_dvd O (Pi.evalAddMonoidHom _ h) hy h0 hb v n he
  change v.val h = n * z at hz
  refine ⟨z,mul_left_cancel₀ (show (n:ℚ) ≠ 0 by positivity) ?_⟩
  rw [← hv,hz]
  push_cast
  rfl

theorem ring_test_necessary (C : compares c y w) : y ∈ P → effective w := by
  intro hy h
  have h0 := C.ne
  obtain ⟨n,hn,v,hv,b,hb,he⟩ := C
  obtain ⟨z,hz,hz'⟩ := orbit_nonneg O (Pi.evalAddMonoidHom _ h)
    (fun _ hx ↦ hx h) hy h0 hb v n he
  change v.val h = n * z at hz'
  refine ⟨z,hz,mul_left_cancel₀ (show (n:ℚ) ≠ 0 by positivity) ?_⟩
  rw [← hv,hz']
  push_cast
  rfl

end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ} [NeZero N] {x : Bool → ℂ}

variable [Fact (2 < N)] {c : Weights.Char N} {P : Subalgebra k ℂ}

/-- The inclusions and necessary conditions independent of CM existence. -/
structure Necessary (P : Subalgebra k ℂ) (c : Weights.Char N) : Prop where
  field : ∀ x : ℂ, x ∈ Fr P → IsAlgebraic (K N) x → x ∈ genField k c
  ring : ∀ x : ℂ, x ∈ P → IsAlgebraic (K N) x → x ∈ (coneEval k c (positive N)).range
  independent : AlgebraicIndependent k (generators c)
  degree : Algebra.trdeg k (genField k c) = ↑(1 + N.totient / 2 : ℕ)
  direct : Function.Injective (coneEval k c (positive N))
  field_test : ∀ b m, A N b m ∈ Fr P → integral (profile (N := N) b m)
  ring_test : ∀ b m, A N b m ∈ P → effective (profile (N := N) b m)

theorem JointMotion.necessary (H : JointMotion P N) (r : realizes c) : Necessary P c := by
  have O := H.effective r
  have C := (Distribution.analytic N).comparison (Fact.out (p := 2 < N)).le r
  exact {
    field := fun x hx ha ↦ orbit_field_necessary O retract retract_id ⟨hx,(same_acl C x).mp ha⟩
    ring := fun x hx ha ↦ orbit_ring_necessary O retract retract_id ⟨hx,(same_acl C x).mp ha⟩
    independent := Weights.independent O
    degree := transcendence_degree O
    direct := coneEval_inj (orbit_independent O retract retract_id)
    field_test := fun b m ↦ field_test_necessary O (C.compare b m)
    ring_test := fun b m ↦ ring_test_necessary O (C.compare b m) }

/-- No compatibility of the witnesses with a family of comparison matrices is required. -/
def TypePeriods (N : ℕ) [NeZero N] : Prop :=
  ∀ v : D N, isType v.val → ∃ y ∈ periods, y ≠ 0 ∧
    (Distribution.analytic N).radical y (embed N v)

theorem TypePeriods.realized (M : TypePeriods N) (r : realizes c) : typesRealized periods c := by
  intro v hv
  obtain ⟨y,hy,hn,hl⟩ := M v hv
  let L := Distribution.analytic N
  obtain ⟨a,he⟩ := L.proportional (L.rep_rad (Fact.out (p := 2 < N)).le r v) hl hn
  rw [he]
  exact periods.mul_mem (periods.algebraMap_mem a) hy

theorem JointMotion.main (H : JointMotion periods N) (M : TypePeriods N) (r : realizes c) :
    Main periods c := by
  apply main_of_reps (Distribution.analytic N) _ r (H.effective r)
  intro v hv
  obtain ⟨p,hx,hf⟩ := r v
  refine ⟨_,M.realized r v hv,value_ne c v,p,funext hf,1,isAlgebraic_one,?_⟩
  rw [one_mul]
  exact hx.symm

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ} [NeZero N] {x : Bool → ℂ}


structure Systems where
  absolute : Absolute → Prop
  present : ∀ N : ℕ, ∀ [NeZero N] [Fact (2 < N)], ∀ x : Bool → ℂ,
    (∀ i, x i ∈ periods) → ∃ S : GradedSystem x (scalar N) (weight N), absolute S.A

namespace Systems
variable (C : Systems)
def O : Prop := ∀ A, C.absolute A → A.O
variable (o : C.O) [Fact (2 < N)]
include o

theorem motion : JointMotion periods N := by
  intro a ha
  obtain ⟨S,h⟩ := C.present N a ha
  exact S.motion (o _ h)

theorem necessary {c : Weights.Char N} (r : realizes c) : Necessary periods c :=
  (C.motion o).necessary r

theorem second (h : TypePeriods N) : ∃ c : Weights.Char N, Main periods c := by
  obtain ⟨c,r⟩ := Weights.choice (N := N)
  exact ⟨c,(C.motion o).main h r⟩

theorem trdeg (N : ℕ) [NeZero N] [Fact (2 < N)] :
    Algebra.trdeg k (reducedField N) = ↑(r N) ∧
    Algebra.trdeg k (K N) = ↑(1 + N.totient / 2 : ℕ) := by
  obtain ⟨S,h⟩ := C.present N (fun _ ↦ 0) (fun _ ↦ periods.zero_mem)
  exact proposition_2_2 S (o _ h)

end Systems
end GammaPeriods.Fermat
