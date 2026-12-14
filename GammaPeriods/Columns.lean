import GammaPeriods.ColumnSystem
import GammaPeriods.SingleGrading

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ}
theorem chart_of_columns {x : Bool → ℂ} (S : ColumnSystem x (scalar N) (fun _ (_ : Unit) ↦ (1 : ℤ))) (O : S.A.O) :
    ∃ T : Chart k piChar, ∃ a b : T.A, (a : ℂ) = x true ∧ (b : ℂ) = x false ∧
    (∀ w ∈ (T.move a).coeff.support, 0 ≤ w) ∧
    (∀ j : ℕ, 0 < j → j+1 < N → ∃ z : T.A, T.move z = single 1 (beta N j)) := by
  obtain ⟨b,ho,hs,h⟩ := S.motion O
  exact chart_of_motion b ho hs h

variable [NeZero N]

def oneColumn [Fact (2 < N)] {x : Bool → ℂ} (S : ColumnSystem x (scalar N) (weight N)) :
    ColumnSystem x (scalar N) (fun _ (_ : Unit) ↦ (1 : ℤ)) where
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
    value := (S.lines r).value
    pure := fun _ ↦ by simpa only [weight_one] using (S.lines r).pure 1 }

theorem JointMotion.orbit (h : JointMotion periods N) : Orbit N := by
  obtain ⟨_,_,_,h⟩ := h (fun _ ↦ 0) (fun _ ↦ periods.zero_mem)
  intro t
  obtain ⟨f,hf⟩ := (h t).specialize
  apply At.preserves (f := f)
  intro j
  simpa using hf (MvPolynomial.X (Sum.inr j))

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ}

open Tower

structure Columns where
  absolute : Absolute → Prop
  present : ∀ N : ℕ, ∀ [NeZero N] [Fact (2 < N)], ∀ x : Bool → ℂ,
    (∀ i, x i ∈ periods) → ∃ S : ColumnSystem x (scalar N) (weight N), absolute S.A

namespace Columns
variable (C : Columns)
def O : Prop := ∀ A, C.absolute A → A.O
variable (o : C.O)
include o

theorem motion [NeZero N] [Fact (2 < N)] : JointMotion periods N := by
  intro x hx
  obtain ⟨S,h⟩ := C.present N x hx
  exact S.motion (o _ h)

theorem trdeg (N : ℕ) [NeZero N] [Fact (2 < N)] :
    Algebra.trdeg k (reducedField N) = ↑(r N) ∧
    Algebra.trdeg k (K N) = ↑(1 + N.totient / 2 : ℕ) :=
  ⟨reduced_degree (C.motion o).orbit,full_degree (C.motion o).orbit⟩

theorem necessary [NeZero N] [Fact (2 < N)] {c : Weights.Char N} (r : realizes c) :
    Necessary periods c := (C.motion o).necessary r

theorem second [NeZero N] [Fact (2 < N)] (h : TypePeriods N) :
    ∃ c : Weights.Char N, Main periods c := by
  obtain ⟨c,r⟩ := Weights.choice (N := N)
  exact ⟨c,(C.motion o).main h r⟩

theorem level (hn : 2 < N) : TateOrbit periods ∧ FermatOrbit periods N := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (2 < N) := ⟨hn⟩
  have e (a : ℂ) (ha : a ∈ periods) (b : ℂ) (hb : b ∈ periods) :
      ∃ T : Chart k piChar, ∃ u v : T.A, (u : ℂ) = a ∧ (v : ℂ) = b ∧
      (∀ w ∈ (T.move u).coeff.support, 0 ≤ w) ∧
      (∀ j : ℕ, 0 < j → j+1 < N → ∃ z : T.A, T.move z = single 1 (beta N j)) := by
    let x : Bool → ℂ := fun i ↦ if i then a else b
    obtain ⟨S,h⟩ := C.present N x (by intro i; cases i <;> simp [x,ha,hb])
    exact chart_of_columns (oneColumn S) (o _ h)
  constructor <;> intro a ha b hb <;> obtain ⟨T,u,v,hu,hv,hs,h⟩ := e a ha b hb
  · exact ⟨T,u,v,hu,hv,hs⟩
  · exact ⟨T,u,v,hu,hv,h⟩

theorem tate : TateOrbit periods := (C.level o (show 2 < 3 by decide)).1

theorem tower : GammaTowerInput periods where
  beta n _ := beta_periods n
  orbit n hn := by
    rcases hn.eq_or_lt with e|h
    · subst n
      exact tate_fermat_two (C.tate o)
    · exact (C.level o h).2

/-- Theorem 1.1 does not require realization of arbitrary CM types. -/
theorem first : First periods := GammaPeriods.first (C.tower o) (C.tate o)

def profinite : Gal(allGamma periods / Fr periods) ≃ₜ* limit periods :=
  allGammaHomeomorph (C.tower o)

end Columns
end GammaPeriods.Fermat
