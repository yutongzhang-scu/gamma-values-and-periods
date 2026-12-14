import GammaPeriods.MixedLines
import GammaPeriods.External

noncomputable section
namespace GammaPeriods.Article
open Matrix MvPolynomial Monodromy Transport Descent Weights KZ
variable {I : Type} {C : Catalogue}

/-- Simultaneous polynomial substitution for any finite set of periods.
The very same comparison matrix realizes all the periods and the curve.
We keep the cocharacters and the relation-preserving map as witnesses. -/
theorem ComparisonFacts.substitution (R : ComparisonFacts C) (o : C.O)
    (N : ℕ) [NeZero N] [Fact (2 < N)] [Fintype I] (x : I → ℂ)
    (hx : ∀ i, x i ∈ periods) :
    ∃ S ∈ C.diagrams, ∃ B : Betti S.system N, C.curve N S B ∧
    ∃ G : U N → Grading S.J,
      (∀ h t, (G h).act t ∈ Zariski.matrices (Monodromy.scalar bridge S.ρ)) ∧
      let g := ordered (fun h ↦ ⇑(G h).act) Finset.univ.toList
      g 1 = 1 ∧
      (∀ t, Preserves k (entries S.M) (entries (g t * S.M))) ∧
      (∀ a t, g t *ᵥ (fun l ↦ algebraMap k ℂ (B.forms.V.v a l)) =
        monomial (fun h ↦ B.forms.p h a) t • (fun l ↦ algebraMap k ℂ (B.forms.V.v a l))) ∧
      ∀ i, ∃ f : MvPolynomial (S.J × S.J) k, aeval (entries S.M) f = x i ∧
        Regular (fun t ↦ aeval (entries (g t * S.M)) f) := by
  classical
  choose a b ha hb hr using fun i ↦ (mem_periods.mp (hx i)).1.diff
  choose c d hc hd hi using fun i ↦ (mem_periods.mp (hx i)).2.diff
  let v := fun ((i,r,s) : I × Bool × Bool) ↦ if r then (if s then a i else b i)
    else (if s then c i else d i)
  have hv (i) : Vol (v i) := by
    rcases i with ⟨i,r,s⟩
    cases r <;> cases s <;> simp [v,ha,hb,hc,hd]
  choose P hp h using fun i ↦ R.hms (v i) (hv i)
  obtain ⟨S,hS,⟨B,hB⟩,inc⟩ := R.sums N (Finset.univ.image P) (by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hp i)
  have mem (i) := Piece.inclusion (inc (P i) (Finset.mem_image_of_mem P
    (Finset.mem_univ i))) (h i)
  have cmp : Two.Comparison S.ρ B.forms.ζ B.forms.V B.forms.p := by
    apply Forms.comparison
    intro j
    obtain ⟨D,⟨F⟩⟩ := R.filtered N S B hB j
    exact ⟨D,⟨(F.graded (R.genus N S B hB)).rotations⟩⟩
  choose G hg he using cmp.grading R.tateSen B.forms.primitive
  refine ⟨S,hS,B,hB,G,by rw [Zariski.matrices_eq]; exact hg,?_,?_,?_,?_⟩
  · exact ordered_one _ (fun h ↦ map_one (G h).act) _
  · intro t
    exact (ordered_hull G (fun i u ↦ InHull.of_mem (hg i u)) _ t).relative
      ((O_equiv _ _).mp (C.relative o S hS)).relations
  · intro i t
    exact ordered_vector G _ _ (fun h ↦ he h i) t
  · intro i
    obtain ⟨u,hu⟩ := mem_k_of_alg (x := Complex.I)
      (IsAlgebraic.of_pow (by decide : 0 < 2) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))
    have m := S.system.span.add_mem (S.system.span.sub_mem (mem (i,true,true)) (mem (i,true,false)))
      (S.system.span.smul_mem u (S.system.span.sub_mem (mem (i,false,true)) (mem (i,false,false))))
    have mx : x i ∈ S.system.span := by
      rw [Algebra.smul_def,hu,mul_comm] at m
      rw [← Complex.re_add_im (x i),hr,hi,Complex.ofReal_sub,Complex.ofReal_sub]
      exact m
    change x i ∈ Submodule.span k (Set.range (entries S.M)) at mx
    obtain ⟨e,eq⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp mx
    refine ⟨∑ j, MvPolynomial.C (e j) * X j,?_,?_⟩
    · rw [map_sum,← eq]
      apply Finset.sum_congr rfl
      intro j _
      rw [_root_.map_mul,aeval_C,aeval_X,Algebra.smul_def]
    · exact Regular.aeval _ _ (fun j ↦ ordered_regular _ (fun h ↦ (G h).polynomial) _ S.M j.1 j.2)

end GammaPeriods.Article
