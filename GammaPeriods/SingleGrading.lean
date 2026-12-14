import GammaPeriods.Necessary

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ} [NeZero N] {x : Bool → ℂ}

theorem weight_one (j : Idx N) : weight N j 1 = 1 := by
  cases j with
  | none => rfl
  | some j =>
    obtain ⟨_,hl⟩ := Finset.mem_Ico.mp j.property
    have : Fact (1 < N) := ⟨by omega⟩
    simp only [weight,carry,Units.val_one,ZMod.val_one,one_mul,ZMod.val_natCast_of_lt
      (show j.val < N by omega),ite_eq_left (show 1 + j.val < N by omega)]

def restrictOne (S : GradedSystem x (scalar N) (weight N)) : Single N x where
  A := S.A
  J := S.J
  M := S.M
  G := S.G
  proj := S.proj
  X := S.X
  periods := S.periods
  grading _ := S.grading 1
  target _ := S.target 1
  lines r := {
    a := (S.lines r).a
    v := (S.lines r).v
    normalized := (S.lines r).normalized
    compare := (S.lines r).compare
    stable := (S.lines r).stable
    graded := fun _ ↦ by simpa only [weight_one] using (S.lines r).graded 1 }

namespace Systems
variable (C : Systems)

def single : Input where
  allowed := C.absolute
  present N h x hx := by
    have : NeZero N := ⟨by omega⟩
    have : Fact (2 < N) := ⟨h⟩
    obtain ⟨S,hS⟩ := C.present N x hx
    exact ⟨restrictOne S,hS⟩

theorem first (o : C.O) : First periods := C.single.first o

open Tower
def profinite (o : C.O) : Gal(allGamma periods / Fr periods) ≃ₜ* limit periods :=
  C.single.profinite o

end Systems
end GammaPeriods.Fermat
