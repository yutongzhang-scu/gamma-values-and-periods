import GammaPeriods.TateFermat
import GammaPeriods.ZeroWeight

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ}

def weight (N : ℕ) [NeZero N] : Idx N → U N → ℤ
  | none => 1
  | some j => carry N j.val

abbrev R (N : ℕ) := (MvPolynomial.aeval (R := k) (scalar N)).range

/-- Only the relations of π and the N-2 Beta values are needed. -/
def Orbit (N : ℕ) [NeZero N] : Prop :=
  ∀ t : Torus (U N), Preserves k (scalar N)
    (fun j ↦ scalar N j * monomial (weight N j) t)

variable [NeZero N]

theorem orbit_of_system {x : Bool → ℂ}
    (S : GradedSystem x (scalar N) (weight N)) (O : S.A.O) : Orbit N := by
  obtain ⟨_,_,_,h⟩ := S.motion O
  intro t
  obtain ⟨f,hf⟩ := (h t).specialize
  apply At.preserves (f := f)
  intro j
  simpa using hf (MvPolynomial.X (Sum.inr j))

structure Action (N : ℕ) [NeZero N] where
  f : Torus (U N) → R N →ₐ[k] ℂ
  move : ∀ t j, At (f t) (scalar N j) (scalar N j * monomial (weight N j) t)

theorem action_of_orbit (H : Orbit N) : Nonempty (Action N) := by
  choose f hf using fun t ↦ (H t).specialize
  exact ⟨⟨f,fun t j ↦ by simpa using hf t (MvPolynomial.X j)⟩⟩

namespace Action
variable (S : Action N)

/-- Tensor expressions simultaneously specialize at all torus points. -/
def moving (x : ℂ) (w : U N → ℚ) : Prop :=
  x ≠ 0 ∧ (Distribution.analytic N).line x w ∧
    ∃ d : U N → ℤ, (∀ i, (d i : ℚ) = w i) ∧
    ∀ t, At (S.f t) x (x * monomial d t)

def lines : Lines N where
  line := S.moving
  scalar a ha := by
    refine ⟨(map_ne_zero _).mpr ha,(Distribution.analytic N).scalar a ha,0,by simp,fun t ↦ ?_⟩
    simpa [monomial] using At.of_mem (S.f t) (algebraMap k (R N) a)
  tensor := by
    rintro x y v w ⟨hx,hx',d,hd,fx⟩ ⟨hy,hy',e,he,fy⟩
    refine ⟨mul_ne_zero hx hy,(Distribution.analytic N).tensor hx' hy',d+e,
      fun i ↦ by simp [hd,he],fun t ↦ ?_⟩
    have heq : monomial (d+e) t = monomial d t * monomial e t :=
      map_mul (torusPoint t) (Multiplicative.ofAdd d) (Multiplicative.ofAdd e)
    rw [heq,mul_mul_mul_comm]
    exact (fx t).mul (fy t)
  dual := by
    rintro x v ⟨hx,hx',d,hd,fx⟩
    refine ⟨inv_ne_zero hx,(Distribution.analytic N).dual hx',-d,
      fun i ↦ by simp [hd],fun t ↦ ?_⟩
    have heq : monomial (-d) t = (monomial d t)⁻¹ :=
      MonoidHom.map_inv (torusPoint t) (Multiplicative.ofAdd d)
    rw [heq,← mul_inv]
    exact (fx t).inv (mul_ne_zero hx ((Group.isUnit t).map (monomial d)).ne_zero)
  tate := ⟨piC_ne,(Distribution.analytic N).tate,1,by simp,fun t ↦ S.move t none⟩
  fermat j hj hl := ⟨beta_ne (NeZero.pos _) hj,(Distribution.analytic N).fermat j hj hl,
    carry N j,fun _ ↦ rfl,fun t ↦ S.move t (some ⟨j,Finset.mem_Ico.mpr ⟨hj,by omega⟩⟩)⟩
  hodge h := (Distribution.analytic N).hodge h.2.1

end Action
end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ}

open MvPolynomial
variable {ι : Type} [NeZero N]

theorem independence {x : ι → ℂ} {d : ι → U N → ℤ} (hx : ∀ i, x i ≠ 0)
    (hd : LinearIndependent ℤ d)
    (H : ∀ t, Preserves k x (fun i ↦ x i * Descent.monomial (d i) t)) :
    AlgebraicIndependent k x := by
  classical
  let g := (Finsupp.linearCombination ℤ d).toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom (ι := ι) Int.ofNatHom.toAddMonoidHom)
  have hg : Function.Injective g := by
    apply (show Function.Injective (Finsupp.linearCombination ℤ d) from hd).comp
    exact Finsupp.mapRange_injective (fun n : ℕ ↦ (n:ℤ)) rfl Nat.cast_injective
  have hX (i) : g (Finsupp.single i 1) = d i := by
    change Finsupp.linearCombination ℤ d
      (Finsupp.mapRange (fun n : ℕ ↦ (n:ℤ)) rfl (Finsupp.single i 1)) = _
    rw [Finsupp.mapRange_single,Nat.cast_one,Finsupp.linearCombination_single,one_smul]
  let z (m : ι →₀ ℕ) := m.prod (fun i n ↦ x i ^ n)
  have hn (m) : z m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ pow_ne_zero _ (hx i))
  have e (m : ι →₀ ℕ) (t) :
      m.prod (fun i n ↦ (x i * Descent.monomial (d i) t) ^ n) =
      z m * Descent.monomial (g m) t := by
    induction m using Finsupp.induction with
    | zero => simp [z,Descent.monomial]
    | @single_add i n m hi _ ih =>
      have hm (w v : U N → ℤ) : Descent.monomial (w + v) t =
          Descent.monomial w t * Descent.monomial v t :=
        map_mul (torusPoint t) (Multiplicative.ofAdd w) (Multiplicative.ofAdd v)
      have hs : g (Finsupp.single i n) = n • d i := by
        rw [← hX,← map_nsmul,Finsupp.smul_single,smul_eq_mul,mul_one]
      have hp : Descent.monomial (n • d i) t = Descent.monomial (d i) t ^ n :=
        map_pow (torusPoint t) (Multiplicative.ofAdd (d i)) n
      unfold z at *
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _),
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _),
        Finsupp.prod_single_index (h := fun i n ↦ (x i * Descent.monomial (d i) t) ^ n) (pow_zero _),
        Finsupp.prod_single_index (h := fun i n ↦ x i ^ n) (pow_zero _),
        ih,map_add,hs,hm,hp,mul_pow]
      ring
  rw [AlgebraicIndependent,injective_iff_map_eq_zero]
  intro p hp
  have li := (linearIndependent_monoidHom (Torus (U N)) ℂ).comp _ (monomial_inj.comp hg)
  let c (m) := algebraMap k ℂ (p.coeff m) * z m
  have he : ∑ m ∈ p.support, c m • ⇑(Descent.monomial (g m)) = 0 := by
    funext t
    have h := H t p hp
    conv_lhs at h => rw [p.as_sum,map_sum]
    simp only [aeval_monomial,e,← mul_assoc] at h
    simpa only [c,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h
  have hc := linearIndependent_iff'.mp li p.support c he
  apply MvPolynomial.ext
  intro m
  rw [coeff_zero]
  by_contra h
  exact mul_ne_zero ((map_ne_zero _).mpr h) (hn m) (hc m (mem_support_iff.mpr h))

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ}

open IntermediateField Multiplicative
variable {ι : Type} [NeZero N]

namespace Action
variable (S : Action N)

theorem independent {x : ι → ℂ} {w : ι → U N → ℚ}
    (hx : ∀ i, S.lines.radical (x i) (w i)) (hw : LinearIndependent ℤ w) :
    AlgebraicIndependent k x := by
  choose n hn h using hx
  have h' (i) : S.moving (x i ^ n i) (n i • w i) := h i
  choose d hd he using fun i ↦ (h' i).2.2
  have hl : LinearIndependent ℤ d := by
    let g : (U N → ℤ) →+ (U N → ℚ) :=
      { toFun := fun a j ↦ a j
        map_zero' := by ext; simp
        map_add' := fun a b ↦ by ext; simp }
    apply LinearIndependent.of_comp g.toIntLinearMap
    have eq : g.toIntLinearMap ∘ d = fun i ↦ (n i : ℤ) • w i := by
      funext i j
      exact (hd i j).trans (by simp)
    rw [eq]
    apply linearIndependent_iff'.mpr
    intro s c hc i hi
    simp only [← mul_smul] at hc
    exact (mul_eq_zero.mp (linearIndependent_iff'.mp hw s (fun j ↦ c j * (n j : ℤ)) hc i hi)).resolve_right
      (by exact_mod_cast (hn i).ne')
  have hi : AlgebraicIndependent k (fun i ↦ x i ^ n i) :=
    independence (fun i ↦ (h' i).1) hl (fun t ↦ At.preserves (f := S.f t) (fun i ↦ he i t))
  exact independent_of_radicals hi (fun i ↦ ⟨n i,hn i,1,one_ne_zero,by simp⟩)

variable [Fact (2 < N)]

include S in
theorem expressions (p : ι → Exps) (hw : LinearIndependent ℚ (fun i ↦ wt N (p i))) :
    AlgebraicIndependent k (fun i ↦ expr N (ofAdd (p i))) :=
  S.independent (fun i ↦ S.lines.combined (Fact.out (p := 2 < N)).le (p i).1 (p i).2)
    (hw.restrict_scalars' ℤ)

include S in
theorem generators_independent {c : Weights.Char N} (r : realizes c) :
    AlgebraicIndependent k (generators c) := by
  refine S.independent (ι := I N) (x := generators c) (w := fun i : I N ↦ embed N (basis i)) ?_ ?_
  · intro i
    exact S.lines.rep_rad (Fact.out (p := 2 < N)).le r (basis i)
  have he : Function.Injective (embed N).toIntLinearMap := by
    intro x y h
    apply Subtype.ext
    funext i
    exact Int.cast_injective (α := ℚ) (congrFun h i)
  exact (basis (N := N)).linearIndependent.map' (embed N).toIntLinearMap (LinearMap.ker_eq_bot_of_injective he)

end Action
end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ}

open IntermediateField Multiplicative
variable [NeZero N] [Fact (2 < N)]

omit [Fact (2 < N)] in
/-- A choice of representatives, without an independence hypothesis,
already gives the unconditional upper bound for the full field. -/
theorem same_degree {c : Weights.Char N} (r : realizes c) :
    Algebra.trdeg k (K N) = Algebra.trdeg k (genField k c) := by
  have C := realization_compare r Distribution.zeroWeight
  have eq : (algebraicClosure (K N) ℂ).restrictScalars k =
      (algebraicClosure (genField k c) ℂ).restrictScalars k := by
    ext x
    exact mem_algebraicClosure_iff.trans ((same_acl C x).trans mem_algebraicClosure_iff.symm)
  rw [← trdeg_acl (L := ℂ) k (E := K N),← trdeg_acl (L := ℂ) k (E := genField k c)]
  exact congrArg (fun E : IntermediateField k ℂ ↦ Algebra.trdeg k E) eq

theorem full_upper :
    Algebra.trdeg k (K N) ≤ ↑(1 + N.totient / 2 : ℕ) := by
  obtain ⟨c,h⟩ := choice (N := N)
  rw [same_degree h,generated,← card_I,← Cardinal.mk_fintype]
  exact trdeg_generated_le k _

theorem full_degree (O : Orbit N) :
    Algebra.trdeg k (K N) = ↑(1 + N.totient / 2 : ℕ) := by
  apply le_antisymm full_upper
  obtain ⟨S⟩ := action_of_orbit O
  obtain ⟨c,h⟩ := choice (N := N)
  rw [same_degree h,generated,← card_I,← Cardinal.mk_fintype]
  let A := adjoin k (Set.range (generators c))
  let x : I N → A := fun i ↦ ⟨generators c i,subset_adjoin k _ ⟨i,rfl⟩⟩
  have hi : AlgebraicIndependent k x := AlgebraicIndependent.of_comp A.val (S.generators_independent h)
  exact hi.cardinalMk_le_trdeg

theorem reduced_degree (O : Orbit N) :
    Algebra.trdeg k (reducedField N) = ↑(r N) := by
  have hn : 1 < N := lt_trans (by decide) (Fact.out (p := 2 < N))
  apply le_antisymm (Distribution.upper hn)
  obtain ⟨S⟩ := action_of_orbit O
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent ℚ (unitCols N)
  let := hi.finite
  let := Fintype.ofFinite b
  have eq := finrank_span_eq_card hi
  rw [show Set.range (Subtype.val : b → _) = b from Subtype.range_coe,he,unit_rank hn] at eq
  choose y hy hl hm using fun w : b ↦ generator_radical S.lines hn _ (hb w.property)
  let g : b → reducedField N := fun i ↦ ⟨_,subset_adjoin _ _ (hm i)⟩
  have ind : AlgebraicIndependent k g := by
    apply AlgebraicIndependent.of_comp (reducedField N).val
    exact S.independent (x := fun i ↦ ↑(y i)) hl (hi.restrict_scalars' ℤ)
  rw [eq,← Cardinal.mk_fintype]
  exact ind.cardinalMk_le_trdeg

theorem proposition_2_2 {x : Bool → ℂ} (S : GradedSystem x (scalar N) (weight N))
    (O : S.A.O) :
    Algebra.trdeg k (reducedField N) = ↑(r N) ∧
    Algebra.trdeg k (K N) = ↑(1 + N.totient / 2 : ℕ) :=
  ⟨reduced_degree (orbit_of_system S O),full_degree (orbit_of_system S O)⟩

end GammaPeriods.Fermat
