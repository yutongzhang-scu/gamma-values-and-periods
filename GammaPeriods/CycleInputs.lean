import GammaPeriods.Realization
import GammaPeriods.Components
import GammaPeriods.Columns

noncomputable section
namespace GammaPeriods.Realization
open Transport SNC Weights KZ Matrix Fermat
variable {N : ℕ} [NeZero N] [Fact (2 < N)]

/-- The periods before removing the algebraic factors of the closed cycles. -/
def cycleValue {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) : Idx N → ℂ
  | none => 2 * Real.pi * Complex.I
  | some j => evaluate N j.val (cycle (NeZero.pos N) hz.pow_eq_one)

omit [Fact (2 < N)] in
theorem scale_cycle {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (j : Idx N) :
    ∃ c : k, c ≠ 0 ∧ scalar N j = algebraMap k ℂ c * cycleValue hz j := by
  cases j with
  | none => exact Cyclotomic.tate_factor
  | some j =>
    obtain ⟨hj,hl⟩ := Finset.mem_Ico.mp j.property
    exact Cyclotomic.normalized (show 0 < j.val by omega) (by omega) hz

def cycleIndex (h : U N) : Idx N → ℤ
  | none => 1
  | some j => (atEmbedding (Finset.mem_Ico.mp j.property).1 (by
      have := (Finset.mem_Ico.mp j.property).2
      omega) h).first

omit [Fact (2 < N)] in
theorem cycleIndex_eq (h : U N) (j : Idx N) : cycleIndex h j = weight N j h := by
  cases j with
  | none => rfl
  | some j =>
    obtain ⟨hj,hl⟩ := Finset.mem_Ico.mp j.property
    have e := (projected_weight hj (show j.val+1 < N by omega) h).trans
      (carry_eq (show j.val+1 < N by omega) h).symm
    exact Int.cast_injective (α := ℚ) e

variable {J : Type} [Fintype J] [DecidableEq J]

/-- A local decomposition group, with the finite quotient used to pass
to the identity component. -/
structure Local (J : Type) [Fintype J] [DecidableEq J]
    (G : Submonoid (Matrix J J ℂ)) (e : ℂ_[2] ≃+* ℂ) where
  Γ : Type
  [group : Group Γ]
  Q : Type
  [grp : Group Q]
  [finite : Finite Q]
  component : Γ →* Q
  T : Twists Γ ℂ_[2]
  ρ : Γ →* Matrix J J ℂ_[2]
  ht : Split J ℂ_[2]
  decompose : T.Diagonalizes ht ρ
  restriction : ∀ g, component g = 1 → InHull G ((ρ g).map e)

attribute [instance] Local.group Local.grp Local.finite

variable {G : Submonoid (Matrix J J ℂ)} {e : ℂ_[2] ≃+* ℂ}

theorem Local.target (S : Local J G e) (t : ℂˣ) :
    InHull G ((S.ht.complex e).act t) :=
  S.T.onKernel S.ht S.ρ S.decompose e S.component S.restriction t

/-- Read the unnormalized closed cycle on the de Rham column. -/
structure CycleData {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (M : Matrix J J ℂ) (D : U N → Grading J) (j : Idx N) where
  a : Pairing J
  integral : a.read (a.vector M) = cycleValue hz j
  degree : ∀ h, (D h).homogeneous (a.vector M) (cycleIndex h j)

namespace CycleData
variable {ζ : ℂ} {hz : IsPrimitiveRoot ζ N} {j : Idx N}
    {M : Matrix J J ℂ} {D : U N → Grading J} (C : CycleData hz M D j)

def column : PureColumn M D (weight N j) (scalar N j) where
  a := ⟨fun i ↦ (scale_cycle hz j).choose * C.a.row i,C.a.col⟩
  value := by
    refine Eq.trans ?_ (scale_cycle hz j).choose_spec.2.symm
    refine Eq.trans ?_ (congrArg (fun x ↦ algebraMap k ℂ (scale_cycle hz j).choose * x) C.integral)
    simp only [Pairing.read,Pairing.vector,map_mul,mul_assoc,Finset.mul_sum]
  pure h := by rw [← cycleIndex_eq]; exact C.degree h

end CycleData

/-- Only one Tate column and the Fermat forms with character (1,j) are needed. -/
structure CycleLevel (N : ℕ) [NeZero N] (x : Bool → ℂ) extends Pair x where
  ι : k →+* ℂ_[2]
  ζ : ℂ
  primitive : IsPrimitiveRoot ζ N
  place : U N → Local J toPair.G (two ι).choose
  cycles : ∀ j : Idx N, CycleData primitive toPair.M
    (fun h ↦ (place h).ht.complex (two ι).choose) j

namespace CycleLevel
variable {x : Bool → ℂ} (S : CycleLevel N x)

def system : ColumnSystem x (scalar N) (weight N) where
  A := S.A
  J := S.J
  M := S.toPair.M
  G := S.toPair.G
  proj := S.basis.blocks.projection
  X := S.toPair.X
  periods := S.toPair.value
  grading h := (S.place h).ht.complex (two S.ι).choose
  target h := (S.place h).target
  lines j := (S.cycles j).column

end CycleLevel

structure CycleInputs where
  absolute : Absolute → Prop
  represent : ∀ N : ℕ, ∀ [NeZero N] [Fact (2 < N)], ∀ x : Bool → ℂ,
    (∀ i, x i ∈ periods) → ∃ S : CycleLevel N x, absolute S.A

namespace CycleInputs
variable (C : CycleInputs)
def columns : Fermat.Columns where
  absolute := C.absolute
  present N _ _ x hx := by
    obtain ⟨S,h⟩ := C.represent N x hx
    exact ⟨S.system,h⟩

def O := ∀ A, C.absolute A → A.O
variable (o : C.O)
include o

theorem first : First periods := C.columns.first o

theorem necessary {c : Weights.Char N} (r : realizes c) : Necessary periods c :=
  C.columns.necessary o r

theorem second (h : TypePeriods N) : ∃ c : Weights.Char N, Main periods c :=
  C.columns.second o h

theorem trdeg (N : ℕ) [NeZero N] [Fact (2 < N)] :
    Algebra.trdeg k (reducedField N) = ↑(r N) ∧
    Algebra.trdeg k (K N) = ↑(1 + N.totient / 2 : ℕ) := C.columns.trdeg o N

end CycleInputs

end GammaPeriods.Realization
