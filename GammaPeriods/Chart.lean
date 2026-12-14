import GammaPeriods.Laurent

noncomputable section
open Real
namespace GammaPeriods

namespace Descent
open AddMonoidAlgebra Multiplicative GammaPeriods.Specialization

variable {B L H : Type} [Field B] [Field L] [Algebra B L] [AddCommGroup H]
variable {D : AddSubgroup H} {c : Multiplicative D →* L}

def value (c : Multiplicative D →* L) (v : D) := c (ofAdd v)
theorem value_ne (c : Multiplicative D →* L) (v : D) : value c v ≠ 0 :=
  ((Group.isUnit _).map c).ne_zero

def genField (B : Type) [Field B] [Algebra B L] (c : Multiplicative D →* L) :=
  IntermediateField.adjoin B (Set.range (value c))

/-- A common finite orbit calculation. The coefficient at the identity
is the original element. The chosen monomials belong to the chart,
while arbitrary fractions of its elements need not. -/
structure Chart (B : Type) [Field B] [Algebra B L] (c : Multiplicative D →* L) where
  A : Subalgebra B L
  ft : Algebra.FiniteType B A
  move : A →ₐ[B] Laurent L H
  one : ∀ x, atOne B (move x) = (x : L)
  gen : ∀ v : D, ∃ a : A, move a = single (v : H) (value c v)

namespace Chart

variable (T : Chart B c)

theorem coe_of_gen {v : D} {a : T.A} (ha : T.move a = single (v : H) (value c v)) :
    (a : L) = value c v := by rw [← T.one, ha, atOne_single]

theorem mem (v : D) : value c v ∈ T.A := by
  obtain ⟨a,ha⟩ := T.gen v
  exact T.coe_of_gen ha ▸ a.property

def point : Multiplicative D →* T.A where
  toFun x := ⟨c x, T.mem x.toAdd⟩
  map_one' := Subtype.ext (map_one c)
  map_mul' x y := Subtype.ext (map_mul c x y)

def realize := lift B T.A D T.point

@[simp] theorem coe_realize (p : Laurent B D) :
    (T.realize p : L) = lift B L D c p := by
  induction p using AddMonoidAlgebra.induction with
  | zero => simp [realize]
  | single_add v a p _ _ ih =>
    rw [map_add, Subalgebra.coe_add, ih, map_add]
    simp [realize, point, Algebra.smul_def]

@[simp] theorem move_point (v : D) :
    T.move (T.point (ofAdd v)) = single (v : H) (value c v) := by
  obtain ⟨a,ha⟩ := T.gen v
  rw [show T.point (ofAdd v) = a from Subtype.ext (T.coe_of_gen ha).symm, ha]

@[simp] theorem move_realize_single (v : D) (b : B) :
    T.move (T.realize (single v b)) =
      single (v : H) (algebraMap B L b * value c v) := by
  rw [realize, lift_single, map_smul, move_point]
  ext
  simp [Algebra.smul_def]

/-- The retraction implements the Laurent variable change on the split lattice. -/
def normalize (B : Type) [Field B] [Algebra B L] (c : Multiplicative D →* L)
    (r : H →+ D) : Laurent L H →ₐ[B] Laurent L D :=
  (lift L (Laurent L D) H
    { toFun := fun g ↦ single (r g.toAdd) (c (ofAdd (-(r g.toAdd))))
      map_one' := by simp; rfl
      map_mul' := by
        intro x y
        simp only [toAdd_mul, map_add, neg_add, ofAdd_add, map_mul, single_mul_single] }).restrictScalars B

@[simp] theorem normalize_single (B : Type) [Field B] [Algebra B L] (c : Multiplicative D →* L)
    (r : H →+ D) (v : H) (a : L) :
    normalize B c r (single v a) = single (r v) (a * value c (-(r v))) := by
  simp [normalize, value, Algebra.smul_def, single_mul_single]

theorem undo (B : Type) [Field B] [Algebra B L] (c : Multiplicative D →* L)
    (r : H →+ D) (p : Laurent L H) :
    lift L L D c (normalize B c r p) = atOne B p := by
  induction p using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add v a p _ _ ih =>
    rw [map_add, map_add, ih, map_add, normalize_single, lift_single, atOne_single, smul_eq_mul]
    simp [value, mul_assoc, inv_mul_cancel₀ ((Group.isUnit _).map c).ne_zero]

variable (r : H →+ D) (hr : ∀ v : D, r v = v)
include hr in
theorem norm_gen (v : D) :
    normalize B c r (T.move (T.point (ofAdd v))) = single v 1 := by
  rw [move_point, normalize_single, hr]
  simp [value, mul_inv_cancel₀ ((Group.isUnit _).map c).ne_zero]

include hr in
theorem norm_realize (p : Laurent B D) :
    normalize B c r (T.move (T.realize p)) = mapRingHom D (algebraMap B L) p := by
  induction p using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add v a p _ _ ih =>
    rw [map_add, map_add, map_add, ih, map_add, mapRingHom_single,
      move_realize_single, normalize_single, hr]
    simp [value, mul_assoc, mul_inv_cancel₀ ((Group.isUnit _).map c).ne_zero]

include hr in
include T in
theorem independent : Function.Injective (lift B L D c) := by
  intro p q h
  have e : T.realize p = T.realize q := Subtype.ext (by simpa using h)
  have eq : mapRingHom D (algebraMap B L) p = mapRingHom D (algebraMap B L) q := by
    rw [← T.norm_realize r hr, ← T.norm_realize r hr, e]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro v
  apply (algebraMap B L).injective
  rw [← coeff_mapRingHom (algebraMap B L) p v, ← coeff_mapRingHom (algebraMap B L) q v, eq]

end Chart
end Descent

end GammaPeriods
