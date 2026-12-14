import GammaPeriods.Monodromy
import GammaPeriods.TateCharacter

noncomputable section
namespace GammaPeriods.Monodromy
open Transport Matrix MvPolynomial
variable {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J]

abbrev padic (ρ : Γ →* Matrix J J Two.Q) : Γ →* Matrix J J Two.C :=
  (algebraMap Two.Q Two.C).mapMatrix.toMonoidHom.comp ρ

def scalar (e : Two.C ≃+* ℂ) (ρ : Γ →* Matrix J J Two.Q) : Γ →* Matrix J J ℂ :=
  e.toRingHom.mapMatrix.toMonoidHom.comp (padic ρ)

def embedding : k →+* Two.C := (IsAlgClosed.lift : k →ₐ[ℚ] Two.C).toRingHom

def bridge := (two embedding).choose

theorem extends_embedding (x : k) : bridge (embedding x) = algebraMap k ℂ x :=
  (two embedding).choose_spec x

theorem change_scalar (e f : Two.C ≃+* ℂ) (ρ : Γ →* Matrix J J Two.Q)
    {g : Matrix J J ℂ} (hg : g ∈ component (scalar e ρ)) :
    g.map (e.symm.trans f) ∈ component (scalar f ρ) := by
  let a := e.symm.trans f
  refine ⟨hg.1.map a.toRingHom.mapMatrix,?_⟩
  intro H hH p hp
  apply (map_eq_zero_iff _ a.symm.injective).mp
  rw [← Transport.pull]
  apply hg.2 H hH
  rintro _ ⟨x,rfl⟩
  rw [Transport.pull]
  have eq : (scalar e ρ x.val).map a = scalar f ρ x.val := by
    ext i j
    exact congrArg f (e.symm_apply_apply _)
  rw [MonoidHom.comp_apply,Subgroup.subtype_apply,eq,hp (scalar f ρ x.val) ⟨x,rfl⟩,map_zero]

def RationalModel (G : Submonoid (Matrix J J ℂ)) : Prop :=
  ∃ S : Set (MvPolynomial (J × J) ℚ),
    ∀ g, g ∈ G ↔ IsUnit g ∧ ∀ p ∈ S, aeval (entries g) p = 0

theorem stable {G : Submonoid (Matrix J J ℂ)} (h : RationalModel G)
    {g : Matrix J J ℂ} (hg : g ∈ G) (e : ℂ ≃+* ℂ) : g.map e ∈ G := by
  obtain ⟨_,h⟩ := h
  obtain ⟨hu,hp⟩ := (h _).mp hg
  refine (h _).mpr ⟨hu.map e.toRingHom.mapMatrix,fun p he ↦ ?_⟩
  have eq := congrArg e.toRingHom (hp p he)
  rw [aeval_def,eval₂_comp_left,RingHom.ext_rat (e.toRingHom.comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ),map_zero] at eq
  exact eq

theorem invariant (e f : Two.C ≃+* ℂ) (ρ : Γ →* Matrix J J Two.Q)
    (h : RationalModel (component (scalar e ρ))) :
    component (scalar f ρ) = component (scalar e ρ) := by
  ext g
  constructor
  · intro hg
    have a := stable h (change_scalar f e ρ hg) (e.symm.trans f)
    simpa [Matrix.map_map,Function.comp_def] using a
  · intro hg
    have a := change_scalar e f ρ (stable h hg (f.symm.trans e))
    simpa [Matrix.map_map,Function.comp_def] using a

theorem restrict (ρ : Γ →* Matrix J J ℂ) (H : Subgroup Γ) [H.FiniteIndex] :
    component (ρ.comp H.subtype) = component ρ := by
  ext g
  constructor
  · intro h
    refine ⟨h.1,fun U _ p hp ↦ h.2 (U.comap H.subtype) inferInstance p ?_⟩
    rintro _ ⟨x,rfl⟩
    exact hp _ ⟨⟨x.val.val,x.property⟩,rfl⟩
  · intro h
    refine ⟨h.1,fun U hU p hp ↦ h.2 (U.map H.subtype) ?_ p ?_⟩
    · constructor
      rw [Subgroup.index_map_subtype]
      exact mul_ne_zero hU.index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H))
    · rintro _ ⟨⟨_,x,hx,rfl⟩,rfl⟩
      exact hp _ ⟨⟨x,hx⟩,rfl⟩

/-- The orbit hypothesis for a single absolute comparison. -/
structure OrbitHyp (ρ : Γ →* Matrix J J Two.Q) (P : Matrix J J ℂ) : Prop where
  rational : RationalModel (component (scalar bridge ρ))
  relations : (absolute (scalar bridge ρ) P).O

theorem OrbitHyp.any {ρ : Γ →* Matrix J J Two.Q} {P : Matrix J J ℂ}
    (o : OrbitHyp ρ P) (e : Two.C ≃+* ℂ) : (absolute (scalar e ρ) P).O := by
  unfold Absolute.O absolute
  rw [invariant _ _ _ o.rational]
  exact o.relations

end GammaPeriods.Monodromy
