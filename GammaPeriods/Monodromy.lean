import GammaPeriods.Components

noncomputable section
namespace GammaPeriods.Monodromy
open Transport Matrix MvPolynomial
variable {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J]

/-- Connected monodromy in matrix coordinates, using the intersection
of the closures of the images of all finite-index subgroups. -/
def component (ρ : Γ →* Matrix J J ℂ) : Submonoid (Matrix J J ℂ) where
  carrier := {g | IsUnit g ∧ ∀ H : Subgroup Γ, H.FiniteIndex →
    InHull (MonoidHom.mrange (ρ.comp H.subtype)) g}
  one_mem' := ⟨isUnit_one,fun _ _ ↦ InHull.of_mem (Submonoid.one_mem _)⟩
  mul_mem' a b := ⟨a.1.mul b.1,fun H h ↦ (a.2 H h).mul (b.2 H h)⟩

variable (ρ : Γ →* Matrix J J ℂ)

theorem closed : Frobenius.Closed (component ρ) := by
  intro g hu hd
  exact ⟨hu,fun H h p hp ↦ hd p fun _ hm ↦ hm.2 H h p hp⟩

def ideal (H : Subgroup Γ) :=
  vanishingIdeal ℂ (Set.range fun g : H ↦ entries (ρ g.val))

theorem test (H : Subgroup Γ) (p : MvPolynomial (J × J) ℂ) :
    p ∈ ideal ρ H ↔ ∀ g ∈ H, aeval (entries (ρ g)) p = 0 := by
  rw [ideal,mem_vanishingIdeal_iff]
  exact ⟨fun h g hg ↦ h _ ⟨⟨g,hg⟩,rfl⟩,by rintro h _ ⟨g,rfl⟩; exact h g g.property⟩

theorem finite_stage : ∃ H : Subgroup Γ, H.FiniteIndex ∧
    ∀ g ∈ H, ρ g ∈ component ρ := by
  let S := {I | ∃ H : Subgroup Γ, H.FiniteIndex ∧ I = ideal ρ H}
  obtain ⟨_,⟨H,hH,rfl⟩,max⟩ := wellFounded_gt.has_min S
    ⟨_,⊤,inferInstance,rfl⟩
  refine ⟨H,hH,fun g hg ↦ ⟨(Group.isUnit g).map ρ, ?_⟩⟩
  intro L hL p hp
  have hle : ideal ρ H ≤ ideal ρ (H ⊓ L) := by
    intro q hq
    exact (test _ _ _).mpr fun x hx ↦ (test _ _ _).mp hq _ hx.1
  have he := hle.eq_of_not_lt (max _ ⟨H ⊓ L,inferInstance,rfl⟩)
  apply (test ρ H p).mp _ g hg
  rw [he]
  exact (test _ _ _).mpr fun x hx ↦ hp _ ⟨⟨x,hx.2⟩,rfl⟩


def tr (g : Γ) : MvPolynomial (J × J) ℂ →ₐ[ℂ] MvPolynomial (J × J) ℂ :=
  bind₁ fun i ↦ ∑ a, C (ρ g i.1 a) * X (a,i.2)

theorem tr_eval (g : Γ) (x : Matrix J J ℂ) (p : MvPolynomial (J × J) ℂ) :
    aeval (entries x) (tr ρ g p) = aeval (entries (ρ g * x)) p := by
  rw [tr,aeval_bind₁]
  congr 2
  funext i
  simp [entries,Matrix.mul_apply]

theorem tr_mul (g h : Γ) : (tr ρ h).comp (tr ρ g) = tr ρ (g*h) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [tr,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

def translate (g : Γ) (I : Ideal (MvPolynomial (J × J) ℂ)) := Ideal.comap (tr ρ g) I

theorem translate_mul (g h : Γ) (I : Ideal (MvPolynomial (J × J) ℂ)) :
    translate ρ g (translate ρ h I) = translate ρ (g*h) I := by
  unfold translate
  ext p
  rw [Ideal.mem_comap,Ideal.mem_comap,Ideal.mem_comap,← AlgHom.comp_apply,tr_mul]

theorem translate_one (I : Ideal (MvPolynomial (J × J) ℂ)) : translate ρ 1 I = I := by
  have e : tr ρ 1 = AlgHom.id _ _ := by
    ext i
    simp [tr,Matrix.one_apply,ite_mul]
  unfold translate
  rw [e]
  rfl



theorem translate_mono (g : Γ) {P Q : Ideal (MvPolynomial (J × J) ℂ)}
    (h : P ≤ Q) : translate ρ g P ≤ translate ρ g Q := Ideal.comap_mono h

theorem translate_min {I : Ideal (MvPolynomial (J × J) ℂ)}
    (hI : I ∈ (ideal ρ ⊤).minimalPrimes) (g : Γ) :
    translate ρ g I ∈ (ideal ρ ⊤).minimalPrimes := by
  have le (x : Γ) {P} (h : ideal ρ ⊤ ≤ P) : ideal ρ ⊤ ≤ translate ρ x P := by
    intro p hp
    apply h
    apply (test _ _ _).mpr
    intro a _
    rw [tr_eval,← map_mul]
    exact (test _ _ _).mp hp _ (Subgroup.mem_top _)
  have prime (x : Γ) {P : Ideal (MvPolynomial (J × J) ℂ)} (h : P.IsPrime) :
      (translate ρ x P).IsPrime := Ideal.comap_isPrime _ _
  refine ⟨⟨prime g hI.1.1,le g hI.1.2⟩,?_⟩
  intro P hP h
  have low : translate ρ g⁻¹ P ≤ I := by
    have t : translate ρ g⁻¹ P ≤ translate ρ g⁻¹ (translate ρ g I) := translate_mono ρ _ h
    rwa [translate_mul,inv_mul_cancel,translate_one] at t
  have up := hI.2 ⟨prime g⁻¹ hP.1, le g⁻¹ hP.2⟩ low
  have t : translate ρ g I ≤ translate ρ g (translate ρ g⁻¹ P) := translate_mono ρ _ up
  rwa [translate_mul,mul_inv_cancel,translate_one] at t


theorem stabilizer {I : Ideal (MvPolynomial (J × J) ℂ)}
    (hI : I ∈ (ideal ρ ⊤).minimalPrimes) :
    ∃ H : Subgroup Γ, H.FiniteIndex ∧ ∀ g ∈ H, translate ρ g I = I := by
  classical
  let H : Subgroup Γ := {
    carrier := {g | translate ρ g I = I}
    one_mem' := translate_one ρ I
    mul_mem' := fun {x y} (a : translate ρ x I = I) (b : translate ρ y I = I) ↦
      show translate ρ (x*y) I = I by rw [← translate_mul,b,a]
    inv_mem' := fun {x} (a : translate ρ x I = I) ↦
      show translate ρ x⁻¹ I = I by
        have e := translate_mul ρ x⁻¹ x I
        rwa [a,inv_mul_cancel,translate_one] at e }
  let f (x : Γ ⧸ H) : (ideal ρ ⊤).minimalPrimes :=
    ⟨_,translate_min ρ hI x.out⟩
  have inj : Function.Injective f := by
    intro x y e
    have h : translate ρ x.out I = translate ρ y.out I := congrArg Subtype.val e
    have he : x.out⁻¹ * y.out ∈ H := by
      change translate ρ _ I = I
      rw [← translate_mul,← h,translate_mul,inv_mul_cancel,translate_one]
    exact (Quotient.out_eq x).symm.trans ((QuotientGroup.eq.mpr he).trans (Quotient.out_eq y))
  let := ((ideal ρ ⊤).finite_minimalPrimes_of_isNoetherianRing _).fintype
  have : Finite (Γ ⧸ H) := Finite.of_injective f inj
  exact ⟨H,Subgroup.finiteIndex_of_finite_quotient,fun _ h ↦ h⟩



def van (G : Submonoid (Matrix J J ℂ)) :=
  vanishingIdeal ℂ (Set.range fun g : G ↦ entries g.val)

theorem finite_cover : ∃ U : Subgroup Γ, U.FiniteIndex ∧
    (∀ g ∈ U, ρ g ∈ component ρ) ∧ van (component ρ) = ideal ρ U := by
  obtain ⟨U,hU,h⟩ := finite_stage ρ
  refine ⟨U,hU,h,le_antisymm ?_ ?_⟩
  · intro p hp
    exact (test _ _ _).mpr fun x hx ↦ mem_vanishingIdeal_iff.mp hp _ ⟨⟨_,h x hx⟩,rfl⟩
  · intro p hp
    apply mem_vanishingIdeal_iff.mpr
    rintro _ ⟨g,rfl⟩
    apply g.property.2 U hU p
    rintro _ ⟨x,rfl⟩
    exact (test _ _ _).mp hp x x.property

/-- The closed component is irreducible. Translate a minimal prime
through the identity to obtain a finite-index stabilizer. -/
theorem prime : (van (component ρ)).IsPrime := by
  obtain ⟨U,hU,_,hv⟩ := finite_cover ρ
  let π := ρ.comp U.subtype
  let K := RingHom.ker (aeval (R := ℂ) (entries (1 : Matrix J J ℂ)))
  have : K.IsPrime := RingHom.ker_isPrime _
  have le : ideal π ⊤ ≤ K := by
    intro p hp
    have e := (test π ⊤ p).mp hp 1 (Subgroup.mem_top _)
    rw [map_one] at e
    exact e
  obtain ⟨P,hP,hK⟩ := Ideal.exists_minimalPrimes_le le
  obtain ⟨H,hH,st⟩ := stabilizer π hP
  have hF : (H.map U.subtype).FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hH.index_ne_zero hU.index_ne_zero
  have e : van (component ρ) = P := by
    apply le_antisymm
    · rw [hv]
      refine le_trans ?_ hP.1.2
      exact fun p hp ↦ (test _ _ _).mpr fun x _ ↦ (test _ _ _).mp hp x x.property
    · intro p hp
      apply mem_vanishingIdeal_iff.mpr
      rintro _ ⟨g,rfl⟩
      apply g.property.2 _ hF p
      rintro _ ⟨⟨_,x,hx,rfl⟩,rfl⟩
      have h : p ∈ translate π x P := by rw [st _ hx]; exact hp
      have he : aeval (entries (1 : Matrix J J ℂ)) (tr π x p) = 0 := hK h
      rw [tr_eval,mul_one] at he
      exact he
  rw [e]
  exact hP.1.1


def functions (G : Submonoid (Matrix J J ℂ)) :=
  Algebra.adjoin ℂ (Set.range (fun i : J × J ↦ fun g : G ↦ g.val i.1 i.2))

theorem polynomial {G : Submonoid (Matrix J J ℂ)} (f : functions G) :
    ∃ p : MvPolynomial (J × J) ℂ, ∀ g : G, aeval (entries g.val) p = f.val g := by
  obtain ⟨f,h⟩ := f
  unfold functions at h
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun g ↦ ?_⟩
  change _ = f g
  rw [← hp]
  let a := fun i : J × J ↦ fun g : G ↦ g.val i.1 i.2
  change _ = ((Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp (aeval a)) p
  rw [comp_aeval]
  rfl

theorem irreducible : IsDomain (functions (component ρ)) := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
  refine ⟨⟨?_⟩,inferInstance⟩
  intro f g e
  obtain ⟨p,hp⟩ := polynomial f
  obtain ⟨q,hq⟩ := polynomial g
  have h : p*q ∈ van (component ρ) := by
    apply mem_vanishingIdeal_iff.mpr
    rintro _ ⟨x,rfl⟩
    rw [map_mul,hp,hq]
    exact congrFun (congrArg Subtype.val e) x
  rcases (prime ρ).mem_or_mem h with h|h
  · left
    exact Subtype.ext (funext fun x ↦ (hp x).symm.trans
      (mem_vanishingIdeal_iff.mp h _ ⟨x,rfl⟩))
  · right
    exact Subtype.ext (funext fun x ↦ (hq x).symm.trans
      (mem_vanishingIdeal_iff.mp h _ ⟨x,rfl⟩))

def absolute (M : Matrix J J ℂ) : Absolute := { J := J, M := M, G := component ρ }

theorem domain (M : Matrix J J ℂ) : IsDomain (absolute ρ M).coordRing := by
  have e : (absolute ρ M).coordRing = functions (component ρ) := by
    unfold Absolute.coordRing Absolute.ringOf Absolute.orbit
    simp only [Matrix.mul_one]
    rfl
  rw [e]
  exact irreducible ρ

end GammaPeriods.Monodromy
