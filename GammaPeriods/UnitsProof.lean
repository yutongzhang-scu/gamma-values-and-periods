import GammaPeriods.RawReduction
import GammaPeriods.Inversion
import GammaPeriods.Library

noncomputable section
namespace GammaPeriods.Article
open Monodromy Transport KZ Matrix MvPolynomial
variable {J : Type} [Fintype J] [DecidableEq J]

/-- With the upper dimension bound, a relative polynomial constant on
the absolute orbit takes an algebraic value. -/
theorem descend {A : Absolute} {M : Matrix J J ℂ} {G : Submonoid (Matrix J J ℂ)}
    (S : Projection A J M G) (o : A.O) (u : A.U)
    (h : IsUnit A.M.det) (irr : IsDomain A.coordRing)
    (p : MvPolynomial (J × J) k)
    (hp : ∀ g, aeval (entries ((S.act g).val * M)) p = aeval (entries M) p) :
    IsAlgebraic k (aeval (entries M) p) := by
  obtain ⟨d,hu,s,hs⟩ := A.coords h irr u
  let β := fun i g ↦ S.extended g i
  have H : Preserves k (S.extended 1) β := Preserves.pi (S.preserves o)
  have U : Algebra.trdeg k (aeval (R := k) (S.extended 1)).range ≤ d := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    have le : Algebra.adjoin k (Set.range (S.extended 1)) ≤
        (IntermediateField.adjoin k (Set.range (S.extended 1))).toSubalgebra :=
      Algebra.adjoin_le (IntermediateField.subset_adjoin k _)
    apply (trdeg_le_of_injective (Subalgebra.inclusion le)
      (Subalgebra.inclusion_injective le)).trans
    rw [S.unchanged]
    exact hu
  let r : J × J → MvPolynomial ((A.J × A.J) ⊕ (J × J)) k := fun i ↦ X (Sum.inr i)
  have e (g : A.G) : aeval (S.extended g) (bind₁ r p) = aeval (entries M) p := by
    simp only [aeval_bind₁,r,aeval_X]
    exact hp g
  rw [← e 1]
  apply invariant_alg H U (Sum.inl ∘ s) hs
  funext g
  rw [eval_at,e]
  exact (e 1).symm

theorem lift_constant {G : Submonoid (Matrix J J ℂ)} (M : Matrix J J ℂ)
    (F : Frobenius.Data G) (o : ∀ g ∈ G, Preserves k (entries M) (entries (g*M)))
    (p q : MvPolynomial (J × J) k) (e : aeval (entries M) p * aeval (entries M) q = 1)
    {x : Matrix J J ℂ} (hx : x ∈ G) :
    aeval (entries (x*M)) p = aeval (entries M) p := by
  let C := F.contract M (MonoidHom.id G) Function.surjective_id
  have h (g : G) : aeval (entries (g.val*M)) p * aeval (entries (g.val*M)) q = 1 := by
    rw [← map_mul]
    exact ((o _ g.property).eq (p := p*q) (q := 1) (by rw [map_mul,e,map_one])).trans (map_one _)
  have H (g : G) : aeval (entries (g.val*M)) p = aeval C.origin p := by
    have t := C.constant p q (fun b ↦ by rw [eval_at,eval_at]; exact h b) g
    rw [eval_at] at t
    exact t
  have a := H 1
  rw [Submonoid.coe_one,one_mul] at a
  exact (H ⟨x,hx⟩).trans a.symm

/-- Only a simultaneous presentation of two periods is needed for §7.
There are no hypotheses on Fermat curves or Hodge–Tate comparison. -/
structure Presentations where
  geometric : System → Prop
  present : ∀ x : Bool → ℂ, (∀ i, x i ∈ periods) →
    ∃ S, geometric S ∧ ∀ i, ∃ p : MvPolynomial (S.J × S.J) k,
      aeval (entries S.M) p = x i

def Library.presentations (C : Library) : Presentations :=
  ⟨C.geometric, fun _ ↦ C.present⟩

def Presentations.O (C : Presentations) : Prop :=
  ∀ S, C.geometric S → OrbitHyp S.R.π S.R.P

def Presentations.Upper (C : Presentations) : Prop :=
  ∀ S, C.geometric S → S.R.A.U

structure GoodReduction (C : Presentations) : Prop where
  spread : ∀ S, C.geometric S →
    ∃ E : Frobenius.Raw (scalar bridge S.ρ), E.estimates

variable {C : Presentations}

theorem inverse_algebraic (T : GoodReduction C) (o : C.O) (u : C.Upper)
    {x y : ℂ} (hx : x ∈ periods) (hy : y ∈ periods) (he : x*y = 1) :
    IsAlgebraic k x := by
  obtain ⟨S,hS,h⟩ := C.present (fun i ↦ if i then x else y)
    (fun i ↦ by cases i <;> simp [hx,hy])
  obtain ⟨p,hp⟩ := h true
  obtain ⟨q,hq⟩ := h false
  change aeval (entries S.M) p = x at hp
  change aeval (entries S.M) q = y at hq
  obtain ⟨E,hw⟩ := T.spread S hS
  have e (g : S.R.A.G) := lift_constant S.M (E.data hw) (S.R.lemma_3_1 (o _ hS))
    p q (by rw [hp,hq,he]) (Projected.member S.R g)
  have hx' : aeval (entries S.R.adapted.blocks.M) p = x := by rw [S.R.comparison_eq,hp]
  rw [← hx']
  apply descend S.R.adapted.blocks.projection (o _ hS).relations (u S hS)
    S.R.invertible (domain _ _)
  intro g
  change aeval (entries (S.R.adapted.blocks.R g * S.R.adapted.blocks.M)) p = _
  rw [S.R.comparison_eq]
  exact e g

variable (T : GoodReduction C) (o : C.O) (u : C.Upper)
include T o u

theorem proposition_7_1 (x : periods) :
    IsUnit x ↔ ∃ a : k, a ≠ 0 ∧ algebraMap k periods a = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨a,ha⟩ := mem_k_of_alg
      (inverse_algebraic T o u x.property y.property (congrArg Subtype.val hy))
    have e : algebraMap k periods a = x := Subtype.ext ha
    exact ⟨a,fun h0 ↦ h.ne_zero (by rw [← e,h0,map_zero]),e⟩
  · rintro ⟨a,ha,rfl⟩
    exact (isUnit_iff_ne_zero.mpr ha).map _

def unit_group (T : GoodReduction C) (o : C.O) (u : C.Upper) : kˣ ≃* periodsˣ :=
  MulEquiv.ofBijective (Units.map (algebraMap k periods).toMonoidHom) <| by
    refine ⟨Units.map_injective (algebraMap k periods).injective,fun x ↦ ?_⟩
    obtain ⟨a,ha,e⟩ := (proposition_7_1 T o u x).mp x.isUnit
    exact ⟨Units.mk0 a ha,Units.ext e⟩

end GammaPeriods.Article
