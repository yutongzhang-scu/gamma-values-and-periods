import GammaPeriods.Cyclotomic
import GammaPeriods.Twists
import GammaPeriods.HodgeTate
import GammaPeriods.Filtration
import GammaPeriods.UnitTheorem

noncomputable section
namespace GammaPeriods.Realization
open Transport SNC Weights KZ Matrix MvPolynomial
variable {N : ℕ} [NeZero N] [Fact (2 < N)]

/-- An adapted direct sum and two effective comparison expressions. -/
structure Pair (x : Bool → ℂ) where
  A : Absolute
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  basis : Adapted A J
  coefficients : Bool → J × J → k
  compare : ∀ i, ∑ a : J × J, algebraMap k ℂ (coefficients i a) *
    entries basis.blocks.M a = x i

attribute [instance] Pair.fin Pair.dec

namespace Pair
variable {x : Bool → ℂ} (S : Pair x)
abbrev G := MonoidHom.mrange S.basis.blocks.R
abbrev M := S.basis.blocks.M

def X (i : Bool) : MvPolynomial (S.J × S.J) k :=
  ∑ a, C (S.coefficients i a) * MvPolynomial.X a

theorem value (i : Bool) : aeval (entries S.M) (S.X i) = x i := by
  rw [X,map_sum]
  simp only [map_mul,aeval_C,aeval_X]
  exact S.compare i

end Pair

/-- Arithmetic and comparison inputs. In particular, target membership and
polynomiality of the complex cocharacters are *not* fields. -/
structure Level (T : Cyclotomic.Comparison N) (x : Bool → ℂ) extends Pair x where
  ι : k →+* ℂ_[2]
  H : Submonoid (Matrix J J ℂ_[2])
  closed : Frobenius.Closed toPair.G
  base_change : ∀ e : ℂ_[2] ≃+* ℂ, (∀ a, e (ι a) = algebraMap k ℂ a) →
    ∀ g ∈ H, g.map e ∈ toPair.G
  ht : U N → Split J ℂ_[2]
  tensor : ∀ i t, t ≠ 0 → Respects H ((ht i).act t)
  pairing : Types N → Pairing J
  betti : Types N → J → k
  normalized : ∀ r, (pairing r).read (fun j ↦ algebraMap k ℂ (betti r j)) = 1
  scalar : ∀ r, (pairing r).vector toPair.M =
    T.P (T.cm r) • (fun j ↦ algebraMap k ℂ (betti r j))
  stable : ∀ r, ∀ g ∈ toPair.G, ∃ c : ℂ, g *ᵥ (fun j ↦ algebraMap k ℂ (betti r j)) =
    c • (fun j ↦ algebraMap k ℂ (betti r j))
  hodge : ∀ r i, (ht i).pure ι (betti r) (T.p (T.cm r) i)

end GammaPeriods.Realization

noncomputable section
namespace GammaPeriods.Realization
open Transport SNC Weights KZ Matrix MvPolynomial
variable {N : ℕ} [NeZero N] [Fact (2 < N)]

namespace Level
variable {T : Cyclotomic.Comparison N} {x : Bool → ℂ} (S : Level T x)

def system (e : ℂ_[2] ≃+* ℂ) (he : ∀ a, e (S.ι a) = algebraMap k ℂ a) :
    GradedSystem x T.family.period (fun i ↦ i.val.val) where
  A := S.A
  J := S.J
  M := S.toPair.M
  G := S.toPair.G
  proj := S.basis.blocks.projection
  X := S.toPair.X
  periods := S.toPair.value
  grading i := (S.ht i).complex e
  target i := Transport.target (S.ht i) e S.H S.closed (S.base_change e he) (S.tensor i)
  lines r := {
    a := S.pairing r
    v := S.betti r
    normalized := S.normalized r
    compare := S.scalar r
    stable := S.stable r
    graded := fun i ↦ (S.ht i).homogeneous e he (by rw [← T.type]; exact S.hodge r i) }

def presentation : Presentation T.family x :=
  (S.system (Classical.choose (two S.ι)) (Classical.choose_spec (two S.ι))).toPresentation

end Level

/-- Explicit remaining realization hypotheses, separated from (O). -/
structure Inputs where
  absolute : Absolute → Prop
  cm : ∀ N : ℕ, ∀ [NeZero N] [Fact (2 < N)], Cyclotomic.Comparison N
  represent : ∀ N : ℕ, ∀ [NeZero N] [Fact (2 < N)], ∀ x : Bool → ℂ,
    (∀ i, x i ∈ periods) → ∃ S : Level (cm N) x, absolute S.A

namespace Inputs
variable (D : Inputs)

def geometry : Geometry periods where
  allowed := D.absolute
  present N _ _ := ⟨(D.cm N).lines,(D.cm N).family,fun x h ↦ by
    obtain ⟨S,hS⟩ := D.represent N x h
    exact ⟨S.presentation,hS⟩⟩

def O := ∀ A, D.absolute A → A.O
def U := ∀ A, D.absolute A → A.U

theorem first (o : D.O) : First periods := D.geometry.first o

theorem second (o : D.O) (n : ℕ) [NeZero n] [Fact (2 < n)] :
    (∃ c : Weights.Char n, Main periods c) ∧ Algebra.trdeg k (reducedField n) = ↑(r n) ∧
    Algebra.trdeg k (K n) = ↑(1 + n.totient / 2 : ℕ) := D.geometry.second o n

end Inputs
end GammaPeriods.Realization

noncomputable section
namespace GammaPeriods.Realization
open Transport SNC Weights KZ Matrix MvPolynomial
variable {N : ℕ} [NeZero N] [Fact (2 < N)]

namespace Inputs
variable (D : Inputs)

/-- The extra arithmetic inputs in §7, apart from the upper bound. -/
structure WeightsAtGoodPlace : Prop where
  nonsingular : ∀ A, D.absolute A → IsUnit A.M.det ∧ IsDomain A.coordRing
  good : ∀ x : Bool → ℂ, (∀ i, x i ∈ periods) →
    ∃ S : Pair x, D.absolute S.A ∧ Nonempty (Frobenius.Filtered S.G)

theorem unitGeometry (W : D.WeightsAtGoodPlace) : Paper.UnitGeometry D.geometry where
  absolute := W.nonsingular
  relative := by
    intro x hx y hy
    let z := fun i : Bool ↦ if i then x else y
    obtain ⟨S,ha,⟨F⟩⟩ := W.good z (by intro i; cases i; exact hy; exact hx)
    exact ⟨S.A,ha,S.J,S.fin,S.dec,S.M,S.G,⟨S.basis.blocks.projection⟩,⟨F.data⟩,
      S.X true,S.X false,S.value true,S.value false⟩

def units (W : D.WeightsAtGoodPlace) (o : D.O) (u : D.U) : kˣ ≃* periodsˣ :=
  Paper.unit_group (D.unitGeometry W) o u

theorem unit_iff (W : D.WeightsAtGoodPlace) (o : D.O) (u : D.U) (x : periods) :
    IsUnit x ↔ ∃ a : k, a ≠ 0 ∧ algebraMap k periods a = x :=
  Paper.proposition_7_1 (D.unitGeometry W) o u x

end Inputs
end GammaPeriods.Realization
