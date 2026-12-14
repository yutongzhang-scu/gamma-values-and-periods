import GammaPeriods.Necessary

noncomputable section
namespace GammaPeriods.Descent.Pullback
open AddMonoidAlgebra Multiplicative
variable {I J : Type} {D : AddSubgroup (I → ℤ)}

/-- The definition of saturation from §5. -/
abbrev Saturated (D : AddSubgroup (I → ℤ)) :=
  Module.IsTorsionFree ℤ ((I → ℤ) ⧸ D.toIntSubmodule)

theorem splitting [Fintype I] (sat : Saturated D) :
    ∃ r : (I → ℤ) →+ D, ∀ v : D, r v = v := by
  let P := D.toIntSubmodule
  have : Module.Free ℤ ((I → ℤ) ⧸ P) := Module.free_iff_isTorsionFree.mpr sat
  obtain ⟨s,hs⟩ := Module.projective_lifting_property P.mkQ LinearMap.id P.mkQ_surjective
  have mem (x : I → ℤ) : x - s (P.mkQ x) ∈ D := by
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change P.mkQ _ = 0
    rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  let r : (I → ℤ) →+ D := {
    toFun x := ⟨_,mem x⟩
    map_zero' := Subtype.ext (by simp)
    map_add' x y := Subtype.ext (by simp; abel) }
  refine ⟨r, fun v ↦ Subtype.ext ?_⟩
  change (v : I → ℤ) - s (P.mkQ v) = v
  rw [show P.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero P).mpr v.property,
    map_zero, sub_zero]

abbrev R (I : Type) := Laurent ℂ (I → ℤ)
abbrev L (I : Type) := FractionRing (R I)

def j : R I →ₐ[k] L I := IsScalarTower.toAlgHom k _ _

theorem inj : Function.Injective (j (I := I)) := IsFractionRing.injective _ _

def mon (c : Multiplicative D →* ℂ) : Multiplicative D →* L I where
  toFun v := j (single (v.toAdd : I → ℤ) (c v))
  map_one' := by
    simp only [toAdd_one, ZeroMemClass.coe_zero, map_one]
    exact map_one j
  map_mul' x y := by
    simp only [toAdd_mul, AddSubgroup.coe_add, map_mul, ← map_mul j, single_mul_single]

def move : R I →ₐ[k] Laurent (L I) (I → ℤ) :=
  (lift ℂ (Laurent (L I) (I → ℤ)) (I → ℤ) {
    toFun x := single x.toAdd (j (single x.toAdd 1))
    map_one' := by simp only [toAdd_one]; rw [show (single (0 : I → ℤ) (1 : ℂ)) = 1 from rfl, map_one]; rfl
    map_mul' x y := by rw [toAdd_mul, single_mul_single, ← map_mul, single_mul_single, one_mul]
    }).restrictScalars k

@[simp] theorem move_single (w : I → ℤ) (a : ℂ) :
    move (single w a) = single w (j (single w a)) := by
  simp [move, Algebra.smul_def, single_mul_single]
  rw [IsScalarTower.algebraMap_apply ℂ (R I) (L I)]
  change j (single 0 a) * j (single w 1) = _
  rw [← map_mul, single_mul_single, zero_add, mul_one]

theorem move_one (x : R I) : atOne k (move x) = j x := by
  induction x using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add v a x _ _ ih => rw [map_add, map_add, ih, move_single, atOne_single, map_add]

theorem move_coeff (x : R I) (w : I → ℤ) : (move x).coeff w = j (single w (x.coeff w)) := by
  classical
  induction x using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add v a x _ _ ih =>
    by_cases h : v = w
    · subst v
      simp [ih, single_add]
    · simp [ih, Ne.symm h]

variable [Fintype J] (B : Module.Basis J ℤ D) (c : Multiplicative D →* ℂ)

include B in
theorem contain {V : Submonoid (L I)}
    (h : ∀ i, value (mon c) (B i) ∈ V) (h' : ∀ i, value (mon c) (-B i) ∈ V)
    (v : D) : value (mon c) v ∈ V := by
  classical
  suffices ∀ s : Finset J, value (mon c) (∑ i ∈ s, (B.repr v) i • B i) ∈ V by
    simpa only [Module.Basis.sum_repr] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [value]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, value, ofAdd_add, map_mul]
    apply V.mul_mem _ ih
    generalize B.repr v i = n
    cases n with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, natCast_zsmul, ofAdd_nsmul, map_pow]
      exact V.pow_mem (h i) _
    | negSucc n =>
      rw [Int.negSucc_eq, neg_smul, ← smul_neg, ← Nat.cast_succ, natCast_zsmul, ofAdd_nsmul, map_pow]
      exact V.pow_mem (h' i) _

include B in
theorem generated :
    genField k (mon c) = IntermediateField.adjoin k (Set.range fun i ↦ value (mon c) (B i)) := by
  apply le_antisymm
  · let K := IntermediateField.adjoin k (Set.range fun i ↦ value (mon c) (B i))
    have h (i : J) : value (mon c) (B i) ∈ K :=
      IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨v,rfl⟩
    apply contain B c (V := K.toSubmonoid) h _ v
    intro i
    change value (mon c) _ ∈ K
    rw [value, ofAdd_neg, map_inv]
    exact K.inv_mem (h i)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨B i,rfl⟩

include B in
theorem chart (a b : R I) : ∃ T : Chart k (mon c),
    j a ∈ T.A ∧ j b ∈ T.A ∧ ∀ x : T.A, ∀ y : R I, (x : L I) = j y → T.move x = move y := by
  let s := insert (j a) (insert (j b) (Set.range (fun i ↦ value (mon c) (B i)) ∪
    Set.range (fun i ↦ value (mon c) (-B i))))
  let A := Algebra.adjoin k s
  have hs : s.Finite :=
    (((Set.finite_range _).union (Set.finite_range _)).insert _).insert _
  have ha : s ⊆ A := Algebra.subset_adjoin
  have hA : A ≤ j.range := by
    apply Algebra.adjoin_le
    rintro _ (rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩
    · exact ⟨single ((B i : D) : I → ℤ) (value c _), rfl⟩
    · exact ⟨single ((-B i : D) : I → ℤ) (value c _), rfl⟩
  have all (v : D) : value (mon c) v ∈ A :=
    contain B c (V := A.toSubmonoid) (fun i ↦ ha (.inr (.inr (.inl ⟨i,rfl⟩))))
      (fun i ↦ ha (.inr (.inr (.inr ⟨i,rfl⟩)))) v
  let e := AlgEquiv.ofInjective j (inj (I := I))
  let f := e.symm.toAlgHom.comp (Subalgebra.inclusion hA)
  have hf (x : A) : j (f x) = x := by
    change ((e (e.symm (Subalgebra.inclusion hA x))) : L I) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨⟨A, Algebra.FiniteType.adjoin_of_finite hs, move.comp f, fun x ↦
    (move_one _).trans (hf x), ?_⟩, ha (.inl rfl), ha (.inr (.inl rfl)), ?_⟩
  · intro v
    let x : A := ⟨_,all v⟩
    have eq : f x = single (v : I → ℤ) (value c v) := inj (hf x)
    exact ⟨x, by rw [AlgHom.comp_apply, eq, move_single]; rfl⟩
  · intro x y h
    exact congrArg move (inj ((hf x).trans h))

def extend (u : J → ℂˣ) : Multiplicative D →* ℂ :=
  (Units.coeHom ℂ).comp (AddMonoidHom.toMultiplicativeLeft
    ((B.constr ℤ fun i ↦ Additive.ofMul (u i)).toAddMonoidHom))

omit [Fintype J] in
theorem extend_basis (u : J → ℂˣ) (i : J) : value (extend B u) (B i) = u i := by
  change ((Additive.toMul ((B.constr ℤ fun i ↦ Additive.ofMul (u i)) (B i)) : ℂˣ) : ℂ) = _
  rw [Module.Basis.constr_basis]
  rfl

variable [Fintype I]

include B in
theorem rational (sat : Saturated D) (X : L I) (hX : IsAlgebraic (genField k (mon c)) X) :
    X ∈ genField k (mon c) := by
  obtain ⟨r,hr⟩ := splitting sat
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (R I) X
  obtain ⟨T,ha,hb',_⟩ := chart B c a b
  have hn : j b ≠ 0 := fun e ↦ nonZeroDivisors.ne_zero hb (inj (e.trans (map_zero j).symm))
  obtain ⟨p,q,_,eq⟩ := T.descend r hr (a := ⟨_,ha⟩) (b := ⟨_,hb'⟩) hn hX
  change j a / j b ∈ _
  change j a / j b = _ at eq
  rw [eq]
  exact (genField _ _).div_mem (Chart.lift_mem _ _ _) (Chart.lift_mem _ _ _)

include B in
theorem regular (sat : Saturated D) {a : R I} (ha : a ∈ poly I)
    (hX : IsAlgebraic (genField k (mon c)) (j a)) :
    j a ∈ (coneEval k (mon c) (AddSubmonoid.nonneg (I → ℤ))).range := by
  obtain ⟨r,hr⟩ := splitting sat
  obtain ⟨T,ha',_,hm⟩ := chart B c a 1
  obtain ⟨p,hp⟩ := T.descend_regular r hr (a := ⟨_,ha'⟩) hX
  have he : (T.realize p : L I) = j a := congrArg Subtype.val hp
  have hm' := hm _ _ he
  rw [← he, Chart.coe_realize, lift_apply', Finsupp.sum]
  apply Subalgebra.sum_mem
  intro w hw
  have hw' : (w : I → ℤ) ∈ a.coeff.support := by
    have hne : (T.move (T.realize p)).coeff (w : I → ℤ) ≠ 0 := by
      rw [T.move_realize_coeff]
      exact mul_ne_zero ((map_ne_zero (algebraMap k (L I))).mpr
        (Finsupp.mem_support_iff.mp hw)) (value_ne _ _)
    rw [hm', move_coeff] at hne
    exact Finsupp.mem_support_iff.mpr fun eq ↦ hne (by simp [eq])
  exact ⟨single ⟨w,poly_support ha _ hw'⟩ (p.coeff w),coneEval_single _ _ _ _ _⟩

/-- Lemma 5.2, with arbitrary nonzero constants. The algebraic independence
assumption on the constants is unnecessary for this version of the proof.
The ambient field is the fraction field of the Laurent polynomial ring. -/
theorem lemma_5_2 (sat : Saturated D) (u : J → ℂˣ) (X : L I) :
    let K := IntermediateField.adjoin k (Set.range fun i ↦
      j (single ((B i : D) : I → ℤ) (u i : ℂ)))
    IsAlgebraic K X → X ∈ K ∧
      ((∃ a ∈ poly I, j a = X) →
        X ∈ (coneEval k (mon (extend B u)) (AddSubmonoid.nonneg (I → ℤ))).range) := by
  intro K
  have eq : genField k (mon (extend B u)) = K := by
    rw [generated B]
    congr 2
    funext i
    change j (single _ (value (extend B u) (B i))) = _
    rw [extend_basis]
    rfl
  rw [← eq]
  refine fun h ↦ ⟨rational B _ sat _ h, ?_⟩
  rintro ⟨a,ha,rfl⟩
  exact regular B _ sat ha h

end GammaPeriods.Descent.Pullback
