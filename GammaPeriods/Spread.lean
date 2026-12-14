import GammaPeriods.RawReduction

noncomputable section
namespace GammaPeriods.Frobenius
open Matrix
variable {J Γ : Type} [Group Γ] [Fintype J] [DecidableEq J]
set_option maxHeartbeats 700000

/-- A single smooth-stratum term with its Frobenius operator. -/
structure Stratum where
  n : ℕ
  T : Module.End ℂ (Fin n → ℂ)

def Stratum.weil (A : Stratum) (q j : ℕ) : Prop :=
  ∀ v ≠ 0, ∀ c : ℂ, A.T v = c • v →
    ∃ w : ℕ, j ≤ w ∧ ‖c‖ = Real.sqrt q ^ w

/-- The E₁ summands of one bidegree. Each projection intertwines Frobenius. -/
structure Strata {A : Matrix J J ℂ} {P Q : Submodule ℂ (J → ℂ)} (D : Page A P Q) where
  index : Type
  [fin : Fintype index]
  terms : index → Stratum
  decompose : D.V ≃ₗ[ℂ] ∀ i, Fin (terms i).n → ℂ
  intertwine : ∀ z i, (decompose (D.T z)) i = (terms i).T (decompose z i)

omit [DecidableEq J] in
theorem Strata.weight {A : Matrix J J ℂ} {P Q : Submodule ℂ (J → ℂ)} {D : Page A P Q}
    (S : Strata D) {q j : ℕ} (h : ∀ i, (S.terms i).weil q j) {v : D.V}
    {c : ℂ} (hv : v ≠ 0) (e : D.T v = c • v) :
    ∃ w : ℕ, j ≤ w ∧ ‖c‖ = Real.sqrt q ^ w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ((map_ne_zero_iff _ S.decompose.injective).mpr hv)
  refine h i _ hi c ?_
  rw [← S.intertwine,e,map_smul]
  rfl

/-- Cohomology degrees may differ between summands. The place, residue
cardinality and Frobenius element are common to the entire system. -/
structure Spread (ρ : Γ →* Matrix J J ℂ) where
  γ : Γ
  q : ℕ
  large : 1 < q
  I : Type
  [fin : Fintype I]
  n : I → ℕ
  π : ∀ i, Γ →* Matrix (Fin (n i)) (Fin (n i)) ℂ
  split : (J → ℂ) ≃ₗ[ℂ] ∀ i, Fin (n i) → ℂ
  comm : ∀ g v i, split (ρ g *ᵥ v) i = π i g *ᵥ split v i
  a : I → ℕ
  F : ∀ i, ℕ → Submodule ℂ (Fin (n i) → ℂ)
  start : ∀ i, F i 0 = ⊤
  page : ∀ i p, p < a i → Page (π i γ) (F i p) (F i (p+1))
  strata : ∀ i p hp, Strata (page i p hp)
  last : ∀ i, Components (π i) ⊤ (F i (a i))

attribute [instance] Spread.fin

/-- An empty bidegree contributes no graded quotient. -/
def emptyPage (A : Matrix J J ℂ) :
    Page A ⊤ ⊤ where
  V := Fin 0 → ℂ
  T := 0
  Z := ⊥
  invariant := by simp
  proj := 0
  onto v _ := ⟨0,Submodule.zero_mem _,by trivial⟩
  stable := by simp
  equivariant := by simp

namespace Spread
variable {ρ : Γ →* Matrix J J ℂ} (S : Spread ρ)

def weil : Prop := ∀ i p (hp : p < S.a i) t,
  ((S.strata i p hp).terms t).weil S.q (S.a i - p)

def d := Finset.univ.sup S.a

theorem le (i) : S.a i ≤ S.d := Finset.le_sup (Finset.mem_univ i)

def step (p : ℕ) (i : S.I) := S.F i (p - (S.d - S.a i))

def shiftedData (h : S.weil) (p : ℕ) (hp : p < S.d) (i : S.I) :
    {D : Page (S.π i S.γ) (S.step p i) (S.step (p+1) i) //
      ∀ v : D.V, ∀ c : ℂ, v ≠ 0 → D.T v = c • v →
        ∃ w : ℕ, S.d - p ≤ w ∧ ‖c‖ = Real.sqrt S.q ^ w} := by
  unfold step
  by_cases e : p < S.d - S.a i
  · rw [Nat.sub_eq_zero_of_le e.le,Nat.sub_eq_zero_of_le e,S.start]
    refine ⟨emptyPage _,fun v _ hv _ ↦ (hv ?_).elim⟩
    exact funext (fun i : Fin 0 ↦ Fin.elim0 i)
  have := S.le i
  rw [show p+1-(S.d-S.a i) = p-(S.d-S.a i)+1 by omega]
  refine ⟨S.page i _ (by omega), fun v c hv he ↦ ?_⟩
  rw [show S.d-p = S.a i - (p-(S.d-S.a i)) by omega]
  exact (S.strata i _ (by omega)).weight (h i _ _) hv he

end Spread

namespace Spread
variable {ρ : Γ →* Matrix J J ℂ} (S : Spread ρ)

def total (p : ℕ) :=
  (Submodule.pi Set.univ (S.step p)).comap S.split.toLinearMap

theorem mem {v : J → ℂ} {p : ℕ} : v ∈ S.total p ↔ ∀ i, S.split v i ∈ S.step p i := by
  simp only [total,Submodule.mem_comap,Submodule.mem_pi,Set.mem_univ,forall_true_left,
    LinearEquiv.coe_coe]

theorem initial : S.total 0 = ⊤ := by
  ext v
  simp [S.mem,step,S.start]

theorem final {v : J → ℂ} : v ∈ S.total S.d ↔ ∀ i, S.split v i ∈ S.F i (S.a i) := by
  have h (i) : S.d - (S.d - S.a i) = S.a i := by have := S.le i; omega
  simp only [S.mem,step,h]

def joint (h : S.weil) (p : ℕ) (hp : p < S.d) :
    Page (ρ S.γ) (S.total p) (S.total (p+1)) := by
  let D := fun i ↦ (S.shiftedData h p hp i).val
  refine {
    V := ∀ i, (D i).V
    T := LinearMap.pi (fun i ↦ (D i).T.comp (LinearMap.proj i))
    Z := Submodule.pi Set.univ (fun i ↦ (D i).Z)
    invariant := fun _ hz i hi ↦ (D i).invariant _ (hz _ hi)
    proj := S.split.symm.toLinearMap.comp
      (LinearMap.pi (fun i ↦ (D i).proj.comp (LinearMap.proj i)))
    onto := ?_
    stable := ?_
    equivariant := ?_ }
  · intro v hv
    choose z hz hvz using fun i ↦ (D i).onto _ (S.mem.mp hv i)
    refine ⟨z,fun i _ ↦ hz i,S.mem.mpr (fun i ↦ ?_)⟩
    simp only [map_sub,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
      Pi.sub_apply,LinearMap.pi_apply,LinearMap.proj_apply]
    exact hvz i
  · intro v hv
    apply S.mem.mpr
    intro i
    rw [S.comm]
    exact (D i).stable _ (S.mem.mp hv i)
  · intro z hz
    apply S.mem.mpr
    intro i
    simp only [map_sub,Pi.sub_apply,S.comm,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply,LinearMap.pi_apply,LinearMap.proj_apply]
    exact (D i).equivariant _ (hz i trivial)

end Spread

namespace Spread
variable {ρ : Γ →* Matrix J J ℂ} (S : Spread ρ)

def components : Components ρ ⊤ (S.total S.d) := by
  let L := fun i ↦ S.last i
  let e := LinearEquiv.piCurry ℂ (fun i (_ : (L i).I) ↦ ℂ)
  let u := LinearMap.pi (fun i ↦ (L i).project.comp (LinearMap.proj i))
  refine {
    I := Σ i, (L i).I
    perm g := Equiv.sigmaCongrRight fun i ↦ (L i).perm g
    Z := (Submodule.pi Set.univ (fun i ↦ (L i).Z)).comap e.toLinearMap
    project := S.split.symm.toLinearMap.comp (u.comp e.toLinearMap)
    onto := ?_
    commute := ?_ }
  · intro v hv
    choose z hz he using fun i ↦ (L i).onto _ (S.final.mp hv i)
    refine ⟨e.symm z,?_,?_⟩
    · rw [Submodule.mem_comap,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
      exact fun i _ ↦ hz i
    · rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
        LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
      exact S.split.symm_apply_eq.mpr (funext he)
  · intro g z hz
    apply S.split.injective
    funext i
    rw [S.comm]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
      u,LinearMap.pi_apply,LinearMap.proj_apply]
    exact (L i).commute g (e z i) (hz i trivial)

def raw (h : S.weil) : Raw ρ where
  γ := S.γ
  size := S.q
  large := S.large
  d := S.d
  F := S.total
  start := S.initial
  page := S.joint h
  last := S.components

theorem estimates (h : S.weil) : (S.raw h).estimates := by
  intro p hp z c hz he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact (S.shiftedData h p hp i).property _ c hi (congrFun he i)

end Spread

end GammaPeriods.Frobenius
