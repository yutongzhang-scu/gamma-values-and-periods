import GammaPeriods.Inversion

noncomputable section
namespace GammaPeriods.Monodromy.Zariski
open Matrix MvPolynomial
variable {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J]

variable (ρ : Γ →* Matrix J J ℂ)
set_option maxHeartbeats 800000

/-- GeneralLinear with the Zariski topology on complex points. -/
structure GeneralLinear (J : Type) [Fintype J] [DecidableEq J] where
  mat : Matrix J J ℂ
  unit : IsUnit mat

instance : One (GeneralLinear J) := ⟨⟨1,isUnit_one⟩⟩

def testClosed (s : Set (GeneralLinear J)) : Prop :=
  ∀ g, g ∉ s → ∃ p : MvPolynomial (J × J) ℂ, aeval (entries g.mat) p ≠ 0 ∧
    ∀ x ∈ s, aeval (entries x.mat) p = 0

instance : TopologicalSpace (GeneralLinear J) := TopologicalSpace.ofClosed {s | testClosed s}
  (fun _ _ ↦ ⟨1,by simp,by simp⟩)
  (by
    intro A h g hg
    simp only [Set.mem_sInter,not_forall] at hg
    obtain ⟨s,hs,he⟩ := hg
    obtain ⟨p,hp,hm⟩ := h hs _ he
    exact ⟨p,hp,fun _ hx ↦ hm _ (Set.mem_sInter.mp hx _ hs)⟩)
  (by
    intro A h B k g hg
    obtain ⟨p,hp,hm⟩ := h g (fun hx ↦ hg (.inl hx))
    obtain ⟨q,hq,hn⟩ := k g (fun hx ↦ hg (.inr hx))
    refine ⟨p*q,by rw [map_mul]; exact mul_ne_zero hp hq,fun x hx ↦ ?_⟩
    rw [map_mul]
    exact hx.elim (fun ha ↦ mul_eq_zero_of_left (hm _ ha) _)
      (fun hb ↦ mul_eq_zero_of_right _ (hn _ hb)))

theorem closed_iff {s : Set (GeneralLinear J)} : IsClosed s ↔ testClosed s := by
  rw [← isOpen_compl_iff]
  change testClosed sᶜᶜ ↔ _
  rw [compl_compl]

def point (g : Γ) : GeneralLinear J := ⟨ρ g,(Group.isUnit g).map ρ⟩

def identityPart : Set (GeneralLinear J) := {x | x.mat ∈ component ρ}

theorem closed_part : IsClosed (identityPart ρ) := by
  rw [closed_iff]
  intro g hg
  by_contra! h
  exact hg (closed ρ g.mat g.unit fun p hp ↦ Classical.byContradiction
    fun hn ↦ by
      obtain ⟨x,hx,hne⟩ := h p hn
      exact hne (hp _ hx))

theorem subset_cl (H : Subgroup Γ) [H.FiniteIndex] :
    identityPart ρ ⊆ closure (point ρ '' (H : Set Γ)) := by
  intro x hx
  by_contra hn
  obtain ⟨p,hp,h⟩ := closed_iff.mp isClosed_closure x hn
  apply hp
  apply (show x.mat ∈ component ρ from hx).2 H inferInstance p
  rintro _ ⟨g,rfl⟩
  exact h (point ρ g.val) (subset_closure ⟨g.val,g.property,rfl⟩)

theorem subset_full : identityPart ρ ⊆ closure (Set.range (point ρ)) := by
  simpa using subset_cl ρ ⊤

theorem one_in : (1 : GeneralLinear J) ∈ identityPart ρ := (component ρ).one_mem

theorem preconnected : IsPreconnected (identityPart ρ) := by
  rw [isPreconnected_closed_iff]
  rintro s t hs ht h ⟨x,hx,hxs⟩ ⟨y,hy,hyt⟩
  by_contra hn
  obtain ⟨p,hp,h₁⟩ := closed_iff.mp hs y (fun hy' ↦ hn ⟨_,hy,hy',hyt⟩)
  obtain ⟨q,hq,h₂⟩ := closed_iff.mp ht x (fun hx' ↦ hn ⟨_,hx,hxs,hx'⟩)
  have h0 : p*q ∈ van (component ρ) := by
    apply mem_vanishingIdeal_iff.mpr
    rintro _ ⟨a,rfl⟩
    rw [map_mul]
    let b : GeneralLinear J := ⟨a.val,a.property.1⟩
    exact (h (show b ∈ identityPart ρ from a.property)).elim
      (fun z ↦ mul_eq_zero_of_left (h₁ b z) _) (fun z ↦ mul_eq_zero_of_right _ (h₂ b z))
  rcases (prime ρ).mem_or_mem h0 with a|a
  · exact hp (mem_vanishingIdeal_iff.mp a _ ⟨⟨y.mat,hy⟩,rfl⟩)
  · exact hq (mem_vanishingIdeal_iff.mp a _ ⟨⟨x.mat,hx⟩,rfl⟩)

def coset (a : Γ) := {x : GeneralLinear J | ρ a⁻¹ * x.mat ∈ component ρ}

theorem coset_closed (a : Γ) : IsClosed (coset ρ a) := by
  rw [closed_iff]
  intro x hx
  let y : GeneralLinear J :=
    ⟨ρ a⁻¹ * x.mat, ((Group.isUnit a⁻¹).map ρ).mul x.unit⟩
  obtain ⟨p,hp,h⟩ := closed_iff.mp (closed_part ρ) y hx
  refine ⟨tr ρ a⁻¹ p,by rw [tr_eval]; exact hp,fun g hg ↦ ?_⟩
  rw [tr_eval]
  exact h ⟨ρ a⁻¹ * g.mat, ((Group.isUnit a⁻¹).map ρ).mul g.unit⟩ hg

theorem intersect {a : Γ} {x : GeneralLinear J}
    (hx : x ∈ identityPart ρ) (hy : x ∈ coset ρ a) : ρ a ∈ component ρ := by
  have h : ρ a⁻¹ * x.mat ∈ component ρ := hy
  have hm : ρ a * (ρ a⁻¹ * x.mat) = x.mat := by
    rw [← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
  have e : x.mat * (ρ a⁻¹ * x.mat)⁻¹ = ρ a := by
    calc
      _ = ρ a * (ρ a⁻¹ * x.mat) * (ρ a⁻¹ * x.mat)⁻¹ := by rw [hm]
      _ = _ := by
        rw [mul_assoc,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.1),mul_one]
  exact e ▸ (component ρ).mul_mem (show x.mat ∈ component ρ from hx) (inverse h)

/-- The finite-index description is exactly the topological identity component. -/
theorem connected :
    identityPart ρ = connectedComponentIn (closure (Set.range (point ρ))) 1 := by
  refine le_antisymm ((preconnected ρ).subset_connectedComponentIn (one_in ρ) (subset_full ρ)) ?_
  obtain ⟨H,hH,h⟩ := finite_stage ρ
  let : Finite (Γ ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.mp hH
  let I := {q : Γ ⧸ H // ρ q.out ∉ component ρ}
  let B := ⋃ i : I, coset ρ i.val.out
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun i : I ↦ coset_closed ρ i.val.out)
  have cover : closure (Set.range (point ρ)) ⊆ identityPart ρ ∪ B := by
    apply closure_minimal _ ((closed_part ρ).union hB)
    rintro _ ⟨g,rfl⟩
    let q : Γ ⧸ H := g
    have hg := h _ (QuotientGroup.eq.mp (Quotient.out_eq q) : q.out⁻¹ * g ∈ H)
    by_cases ha : ρ q.out ∈ component ρ
    · left
      change ρ g ∈ component ρ
      simpa only [← map_mul,mul_inv_cancel_left] using (component ρ).mul_mem ha hg
    · right
      exact Set.mem_iUnion.mpr ⟨⟨q,ha⟩,by rw [map_mul] at hg; exact hg⟩
  intro x hx
  by_contra hn
  obtain ⟨y,_,hy,hb⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
    _ _ (closed_part ρ) hB ((connectedComponentIn_subset _ _).trans cover)
    ⟨1,mem_connectedComponentIn (subset_full ρ (one_in ρ)),one_in ρ⟩
    ⟨x,hx,(cover (connectedComponentIn_subset _ _ hx)).resolve_left hn⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hb
  exact i.property (intersect ρ hy hi)

def groupPoints := connectedComponentIn (closure (Set.range (point ρ))) 1

open Transport
def matrices : Submonoid (Matrix J J ℂ) where
  carrier := {g | ∃ h : IsUnit g, (⟨g,h⟩ : GeneralLinear J) ∈ groupPoints ρ}
  one_mem' := ⟨isUnit_one,by rw [groupPoints,← connected]; exact one_in _⟩
  mul_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    refine ⟨hx.mul hy,?_⟩
    rw [groupPoints,← connected] at ex ey ⊢
    exact (component ρ).mul_mem (show x ∈ component ρ from ex) (show y ∈ component ρ from ey)

theorem matrices_eq : matrices ρ = component ρ := by
  ext g
  change (∃ h : IsUnit g, (⟨g,h⟩ : GeneralLinear J) ∈ groupPoints ρ) ↔ _
  rw [groupPoints,← connected]
  exact ⟨fun ⟨_,h⟩ ↦ h,fun h ↦ ⟨h.1,h⟩⟩

def dimension := Algebra.trdeg ℂ (functions (matrices ρ))

def bound (P : Matrix J J ℂ) :=
  Algebra.trdeg k (IntermediateField.adjoin k (Set.range (entries P))) ≤ dimension ρ

theorem bound_iff (P : Matrix J J ℂ) : bound ρ P ↔ (absolute ρ P).U := by
  have e : (absolute ρ P).coordRing = functions (component ρ) := by
    unfold Absolute.coordRing Absolute.ringOf Absolute.orbit
    simp only [Matrix.mul_one]
    rfl
  rw [bound,dimension,matrices_eq,Absolute.U,e]
  rfl

def orbit (P : Matrix J J ℂ) : Prop :=
  RationalModel (matrices ρ) ∧
  ∀ f : MvPolynomial (J × J) k, aeval (entries P) f = 0 →
    ∀ g ∈ groupPoints ρ, aeval (entries (g.mat * P)) f = 0

theorem orbit_iff (π : Γ →* Matrix J J Two.Q) (P : Matrix J J ℂ) :
    orbit (scalar bridge π) P ↔ OrbitHyp π P := by
  rw [orbit,matrices_eq,groupPoints,← connected]
  constructor
  · rintro ⟨h,w⟩
    exact ⟨h,fun g hg f hf ↦ w f hf ⟨g,hg.1⟩ hg⟩
  · intro h
    exact ⟨h.rational, fun f hf g hg ↦ h.relations g.mat hg f hf⟩

end GammaPeriods.Monodromy.Zariski
