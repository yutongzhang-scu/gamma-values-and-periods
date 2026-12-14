import GammaPeriods.Rotations

noncomputable section
namespace GammaPeriods.Article
open KZ Matrix MvPolynomial Monodromy Transport
variable {N : ℕ} [NeZero N] [Fact (2 < N)]


/-- A single effective cohomology comparison, in fixed bases. -/
structure Piece where
  d : ℕ
  matrix : Matrix (Fin d) (Fin d) ℂ

def Piece.span (P : Piece) := Submodule.span k (Set.range (entries P.matrix))

def System.span (S : System) := Submodule.span k (Set.range (entries S.M))

def Piece.Summand (P : Piece) (S : System) :=
  ∃ f : Fin P.d ↪ S.J, ∀ i j, S.M (f i) (f j) = P.matrix i j

theorem Piece.inclusion {P : Piece} {S : System} (H : P.Summand S) :
    P.span ≤ S.span := by
  obtain ⟨f,hf⟩ := H
  apply Submodule.span_mono
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact ⟨(f i,f j),hf i j⟩

/-- The literature inputs, prior to forming a simultaneous presentation.
The summand condition on a direct sum only records its comparison blocks. -/
structure Sources where
  relative : Set Piece
  geometric : System → Prop
  family : ∀ (N : ℕ) [NeZero N], System → Prop
  hms : ∀ v : ℝ, Vol v → ∃ P ∈ relative, (v : ℂ) ∈ P.span
  direct_sum : ∀ (N : ℕ) [NeZero N] [Fact (2 < N)] (s : Finset Piece), ↑s ⊆ relative →
    ∃ S : System, geometric S ∧ family N S ∧ ∀ P ∈ s, P.Summand S
  fermat : ∀ (N : ℕ) [NeZero N] [Fact (2 < N)] (S : System), family N S → Forms S N
  comparison : ∀ (N : ℕ) [NeZero N] [Fact (2 < N)] (S : System) (h : family N S)
    (j : k →+* Two.C), ∃ D : Two.Filtered S.ρ j, Nonempty (Rotations (fermat N S h) D)
  separation : Two.TateSen

theorem Sources.joint (C : Sources) (N : ℕ) [NeZero N] [Fact (2 < N)]
    {ι : Type} [Fintype ι] (v : ι → ℝ) (hv : ∀ i, Vol (v i)) :
    ∃ S, C.geometric S ∧ C.family N S ∧ ∀ i, (v i : ℂ) ∈ S.span := by
  classical
  choose P hp h using fun i ↦ C.hms (v i) (hv i)
  let s := Finset.univ.image P
  have hs : ↑s ⊆ C.relative := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hp i
  obtain ⟨S,hS,hF,H⟩ := C.direct_sum N s hs
  exact ⟨S,hS,hF,fun i ↦ Piece.inclusion (H _ (Finset.mem_image_of_mem P
    (Finset.mem_univ i))) (h i)⟩

theorem Sources.simultaneous (C : Sources) (N : ℕ) [NeZero N] [Fact (2 < N)]
    {ι : Type} [Fintype ι] (x : ι → ℂ) (hx : ∀ i, x i ∈ periods) :
    ∃ S, C.geometric S ∧ C.family N S ∧ ∀ i, x i ∈ S.span := by
  choose a b ha hb hr using fun i ↦ (mem_periods.mp (hx i)).1.diff
  choose c d hc hd hi using fun i ↦ (mem_periods.mp (hx i)).2.diff
  let v := fun ((i,r,s) : ι × Bool × Bool) ↦ if r then (if s then a i else b i)
    else (if s then c i else d i)
  have hv (i) : Vol (v i) := by
    rcases i with ⟨i,r,s⟩
    cases r <;> cases s <;> simp [v,ha,hb,hc,hd]
  obtain ⟨S,hS,hf,h⟩ := C.joint N v hv
  obtain ⟨u,hu⟩ := mem_k_of_alg (x := Complex.I)
    (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))
  refine ⟨S,hS,hf,fun i ↦ ?_⟩
  have m := S.span.add_mem (S.span.sub_mem (h (i,true,true)) (h (i,true,false)))
    (S.span.smul_mem u (S.span.sub_mem (h (i,false,true)) (h (i,false,false))))
  rw [Algebra.smul_def,hu,mul_comm] at m
  rw [← Complex.re_add_im (x i),hr,hi,Complex.ofReal_sub,Complex.ofReal_sub]
  exact m

def Sources.library (C : Sources) : Library where
  geometric := C.geometric
  family := C.family
  hms N _ _ v hv := by
    obtain ⟨S,hS,hF,h⟩ := C.joint N v hv
    refine ⟨S,hS,hF,fun i ↦ ?_⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (h i)
    exact ⟨c,by simpa only [Algebra.smul_def] using hc⟩
  fermat := C.fermat
  beilinson N _ _ S h := (C.fermat N S h).comparison (C.comparison N S h)
  separation := C.separation

end GammaPeriods.Article
