import GammaPeriods.Resolution
import GammaPeriods.Cocharacters
import GammaPeriods.CycleInputs

noncomputable section
namespace GammaPeriods.Article
open KZ Matrix MvPolynomial SNC Realization Weights Fermat Transport

abbrev Eight := Bool × Bool × Bool

theorem volumes {x : Bool → ℂ} (hx : ∀ i, x i ∈ periods) :
    ∃ v : Eight → ℝ, (∀ i, Vol (v i)) ∧ ∀ i,
      x i = ((v (i,true,true) : ℂ) - v (i,true,false)) +
        ((v (i,false,true) : ℂ) - v (i,false,false)) * Complex.I := by
  choose a b ha hb hr using fun i ↦ (mem_periods.mp (hx i)).1.diff
  choose c d hc hd hi using fun i ↦ (mem_periods.mp (hx i)).2.diff
  let v : Eight → ℝ := fun (i,r,s) ↦ if r then (if s then a i else b i)
    else (if s then c i else d i)
  refine ⟨v,?_,fun i ↦ ?_⟩
  · rintro ⟨i,r,s⟩
    cases r <;> cases s <;> simp [v,ha,hb,hc,hd]
  · simpa [v,hr,hi] using (Complex.re_add_im (x i)).symm

structure System where
  L : IntermediateField ℚ k
  [finite : FiniteDimensional ℚ L]
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  K : Type
  [finK : Fintype K]
  [decK : DecidableEq K]
  M : Matrix J J ℂ
  ρ : L.fixingSubgroup →* Matrix J J Two.Q
  R : Resolution K ρ M

attribute [instance] System.finite System.fin System.dec System.finK System.decK

def Presents (S : System) (v : Eight → ℝ) : Prop :=
  ∀ i, ∃ c : S.J × S.J → k,
    ∑ a, algebraMap k ℂ (c a) * entries S.M a = (v i : ℂ)

theorem Presents.polynomial {S : System} {x : Bool → ℂ} {v : Eight → ℝ}
    (hv : Presents S v) (e : ∀ i,
      x i = ((v (i,true,true) : ℂ) - v (i,true,false)) +
        ((v (i,false,true) : ℂ) - v (i,false,false)) * Complex.I) :
    ∀ i, ∃ p : MvPolynomial (S.J × S.J) k, aeval (entries S.M) p = x i := by
  choose c hc using hv
  obtain ⟨a,ha⟩ := mem_k_of_alg (x := Complex.I)
    (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))
  let r (i : Eight) := ∑ j, C (c i j) * X j
  have hr (i) : aeval (entries S.M) (r i) = (v i : ℂ) := by
    simpa only [r,map_sum,map_mul,aeval_C,aeval_X] using hc i
  intro i
  refine ⟨r (i,true,true) - r (i,true,false) +
    (r (i,false,true) - r (i,false,false)) * C a,?_⟩
  rw [map_add,map_mul,map_sub,map_sub,hr,hr,hr,hr,aeval_C,ha,e]

variable {N : ℕ} [NeZero N] {S : System}

/-- Comparison of the Tate and Fermat summands. The de Rham classes are
paired with arbitrary closed chains supported on the specified arcs. -/
structure Forms (S : System) (N : ℕ) [NeZero N] where
  ζ : k
  primitive : IsPrimitiveRoot ζ N
  V : Two.Lines S.J (Idx N)
  p : U N → Idx N → ℤ
  tate : ∀ h, p h none = 1
  n : ℕ
  diag : Diagonal N (algebraMap k ℂ ζ) (Fin n → ℂ)
  H : Submodule ℂ (Fin n → ℂ) → ℤ
  forms : ∀ i, H (Submodule.span ℂ {diag.B i}) = i.first
  characters : ∀ h j, p h (some j) = H (LinearMap.range (diag.project
    (atEmbedding (Finset.mem_Ico.mp j.property).1 (by
      have := (Finset.mem_Ico.mp j.property).2
      omega) h)))
  deRham : Idx N → S.J → k
  compare : ∀ a, ∃ z : ℂ, S.M *ᵥ (fun i ↦ algebraMap k ℂ (deRham a i)) =
    z • (fun i ↦ algebraMap k ℂ (V.v a i))
  loop : ∃ r : S.J → k, (Pairing.mk r (deRham none)).read
    ((Pairing.mk r (deRham none)).vector S.M) = 2 * Real.pi * Complex.I
  integral : ∀ a, ∀ z : Chain N, Fermat.boundary N z = 0 →
    (∀ σ ∈ z.support, ∃ x y : ℂ, ∃ (hx : x ^ N = 1) (hy : y ^ N = 1),
      σ = simplex (NeZero.pos N) hx hy) →
    ∃ r : S.J → k, (Pairing.mk r (deRham (some a))).read
      ((Pairing.mk r (deRham (some a))).vector S.M) = evaluate N a.val z

namespace Forms
variable (F : Forms S N)

theorem root : IsPrimitiveRoot (algebraMap k ℂ F.ζ) N :=
  F.primitive.map_of_injective (algebraMap k ℂ).injective

theorem indices (h : U N) (a : Idx N) : F.p h a = cycleIndex h a := by
  cases a with
  | none => exact F.tate h
  | some j => rw [F.characters,Diagonal.line _ F.root,F.forms]; rfl

theorem read (a : Idx N) :
    ∃ r : S.J → k, (Pairing.mk r (F.deRham a)).read
      ((Pairing.mk r (F.deRham a)).vector S.M) = cycleValue F.root a := by
  cases a with
  | none => exact F.loop
  | some j =>
    exact F.integral j _ (cycle_closed (NeZero.pos N) F.root.pow_eq_one)
      (Cyclotomic.cycle_support _ _)

end Forms

section

theorem Forms.columns (F : Forms S N) (s : Two.TateSen)
    (H : Two.Comparison S.ρ F.ζ F.V F.p)
    {x : Bool → ℂ} (hx : ∀ i, ∃ p : MvPolynomial (S.J × S.J) k,
      aeval (entries S.M) p = x i) :
    ∃ B : ColumnSystem x (scalar N) (weight N), B.A = S.R.A := by
  choose D hd hv using H.grading s F.primitive
  choose X hX using hx
  let M := S.R.adapted.blocks.M
  have em : M = S.M := S.R.comparison_eq
  have line (a : Idx N) : Nonempty (CycleData F.root M D a) := by
    obtain ⟨r,hr⟩ := F.read a
    refine ⟨⟨⟨r,F.deRham a⟩,by rw [em]; exact hr,fun h ↦ ?_⟩⟩
    obtain ⟨z,hz⟩ := F.compare a
    rw [em,← F.indices]
    change (D h).homogeneous (S.M *ᵥ (fun i ↦ algebraMap k ℂ (F.deRham a i))) _
    rw [hz]
    intro i hi
    rw [mulVec_smul,Pi.smul_apply,hv h a i hi,smul_zero]
  exact ⟨{
    A := S.R.A
    J := S.J
    M := M
    G := MonoidHom.mrange S.R.adapted.blocks.R
    proj := S.R.adapted.blocks.projection
    X := X
    periods := by rw [em]; exact hX
    grading := D
    target := fun i t ↦ S.R.density (hd i t)
    lines := fun a ↦ (Classical.choice (line a)).column },rfl⟩

end

/-- The class of geometric diagrams is an explicit parameter. The
comparison, realization and orbit assertions can be varied independently. -/
structure Library where
  geometric : System → Prop
  family : ∀ (N : ℕ) [NeZero N], System → Prop
  hms : ∀ (N : ℕ) [NeZero N] [Fact (2 < N)], ∀ v : Eight → ℝ, (∀ i, Vol (v i)) →
    ∃ S : System, geometric S ∧ family N S ∧ Presents S v
  fermat : ∀ (N : ℕ) [NeZero N] [Fact (2 < N)] (S : System), family N S → Forms S N
  beilinson : ∀ (N : ℕ) [NeZero N] [Fact (2 < N)] (S : System) (h : family N S),
    let F := fermat N S h
    Two.Comparison S.ρ F.ζ F.V F.p
  separation : Two.TateSen

namespace Library
variable (C : Library)

def O : Prop := ∀ S, C.geometric S → Monodromy.OrbitHyp S.R.π S.R.P

def Upper : Prop := ∀ S, C.geometric S → S.R.A.U

def columns : Columns where
  absolute A := ∃ S, C.geometric S ∧ A = S.R.A
  present N _ _ x hx := by
    obtain ⟨v,hv,e⟩ := volumes hx
    obtain ⟨S,hs,hf,h⟩ := C.hms N v hv
    obtain ⟨B,hB⟩ := (C.fermat N S hf).columns C.separation (C.beilinson N S hf)
      (h.polynomial e)
    exact ⟨B,S,hs,hB⟩

theorem orbit (o : C.O) : C.columns.O := by
  rintro _ ⟨S,hs,rfl⟩
  exact (o _ hs).relations

theorem present {x : Bool → ℂ} (hx : ∀ i, x i ∈ periods) :
    ∃ S, C.geometric S ∧ ∀ i, ∃ p : MvPolynomial (S.J × S.J) k,
      aeval (entries S.M) p = x i := by
  obtain ⟨v,hv,e⟩ := volumes hx
  have : Fact (2 < 3) := ⟨by decide⟩
  obtain ⟨S,hs,_,h⟩ := C.hms 3 v hv
  exact ⟨S,hs,h.polynomial e⟩

end Library

end GammaPeriods.Article
