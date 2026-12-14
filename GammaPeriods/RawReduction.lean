import GammaPeriods.JordanMatrix

noncomputable section
namespace GammaPeriods.Frobenius
open Matrix
variable {J Γ : Type} [Fintype J] [DecidableEq J] [Group Γ]


/-- Passage to a subquotient preserves the eigenvalue of any
generalized eigenvector having a nonzero class. -/
theorem Page.generalized {A : Matrix J J ℂ} {P Q : Submodule ℂ (J → ℂ)}
    (E : Page A P Q) (stab : ∀ v ∈ P, A *ᵥ v ∈ P) {v : J → ℂ}
    (hv : v ∈ P) (hn : v ∉ Q) {c : ℂ} {r : ℕ}
    (he : (A - c • (1 : Matrix J J ℂ))^r *ᵥ v ∈ Q) :
    ∃ z : E.V, z ≠ 0 ∧ E.T z = c • z := by
  induction r generalizing v with
  | zero => simp only [pow_zero,one_mulVec] at he; contradiction
  | succ r ih =>
    by_cases h : A *ᵥ v - c • v ∈ Q
    · exact E.inherits hv h hn
    rw [pow_succ,← mulVec_mulVec,sub_mulVec,smul_mulVec,one_mulVec] at he
    exact ih (P.sub_mem (stab _ hv) (P.smul_mem _ hv)) h he

/-- Pre-restriction data at one good place. The operator on the
filtered space and its E₁ terms is the original Frobenius. -/
structure Raw (ρ : Γ →* Matrix J J ℂ) where
  γ : Γ
  size : ℕ
  large : 1 < size
  d : ℕ
  F : ℕ → Submodule ℂ (J → ℂ)
  start : F 0 = ⊤
  page : ∀ p, p < d → Page (ρ γ) (F p) (F (p+1))
  last : Components ρ ⊤ (F d)

namespace Raw
variable {ρ : Γ →* Matrix J J ℂ} (E : Raw ρ)

/-- The Deligne bound is required only on the smooth-stratum terms. -/
def estimates : Prop :=
  ∀ p (hp : p < E.d) (z : (E.page p hp).V) (c : ℂ),
    z ≠ 0 → (E.page p hp).T z = c • z →
    ∃ w : ℕ, E.d - p ≤ w ∧ ‖c‖ = Real.sqrt E.size ^ w

theorem large_q : 1 < Real.sqrt E.size := by
  rw [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff (by norm_num : (0:ℝ) ≤ 1)]
  exact_mod_cast E.large

theorem stable (p : ℕ) (hp : p ≤ E.d) :
    ∀ v ∈ E.F p, ρ E.γ *ᵥ v ∈ E.F p := by
  cases p with
  | zero => rw [E.start]; exact fun _ _ ↦ trivial
  | succ p => exact (E.page p hp).stable

def restrict (U : Subgroup Γ) : Components ρ U (E.F E.d) where
  I := E.last.I
  perm g := E.last.perm ⟨g.val,trivial⟩
  Z := E.last.Z
  project := E.last.project
  onto := E.last.onto
  commute g := E.last.commute ⟨g.val,trivial⟩

end Raw

namespace Raw
variable {ρ : Γ →* Matrix J J ℂ} (E : Raw ρ)

/-- Any column away from the last step has strictly positive weight. -/
theorem positive_weight (h : E.estimates) (D : Jordan (ρ E.γ)) (i : J)
    (hn : D.B.val.col i ∉ E.F E.d) :
    ∃ w : ℕ, 0 < w ∧ ‖D.a i‖ = Real.sqrt E.size ^ w := by
  by_contra! hno
  apply hn
  suffices ∀ p ≤ E.d, D.B.val.col i ∈ E.F p from this _ le_rfl
  intro p hp
  induction p with
  | zero => rw [E.start]; trivial
  | succ p ih =>
    by_contra h'
    obtain ⟨r,hr⟩ := D.generalized i
    obtain ⟨z,hz,he⟩ := (E.page p hp).generalized (E.stable p (by omega))
      (ih (by omega)) h' (c := D.a i) (r := r) (by rw [hr]; exact Submodule.zero_mem _)
    obtain ⟨w,hw,e⟩ := h _ hp _ _ hz he
    exact hno w (by omega) e

theorem weight (h : E.estimates) (D : Jordan (ρ E.γ)) (i : J)
    (n : ℕ) (_hn : 0 < n)
    (hm : conjugate D.B (D.a ^ n) ∈ Monodromy.component ρ)
    (L : Last (Monodromy.component ρ) (E.F E.d)) :
    ∃ w : ℕ, ‖(D.a ^ n) i‖ = (Real.sqrt E.size ^ n) ^ w ∧
      (w = 0 → D.B.val.col i ∈ E.F E.d) := by
  by_cases hv : D.B.val.col i ∈ E.F E.d
  · have e := L.fixed ⟨_,hm⟩ ⟨_,hv⟩
    change conjugate D.B (D.a ^ n) *ᵥ D.B.val.col i = D.B.val.col i at e
    have ha : (D.a ^ n) i = 1 := smul_left_injective ℂ (D.nonzero i)
      (((D.power n).eigen i).symm.trans (e.trans (one_smul ℂ _).symm))
    exact ⟨0,by rw [ha,norm_one,pow_zero],fun _ ↦ hv⟩
  obtain ⟨w,hw,he⟩ := E.positive_weight h D i hv
  refine ⟨w,?_,fun e ↦ (hw.ne' e).elim⟩
  rw [Pi.pow_apply,norm_pow,he,← pow_mul,← pow_mul,mul_comm w n]

end Raw

namespace Raw
variable {ρ : Γ →* Matrix J J ℂ} (E : Raw ρ)

/-- The subgroup, power of Frobenius, semisimple part, all weights
and the trivial action on weight zero are constructed here. -/
def data (h : E.estimates) : Data (Monodromy.component ρ) := by
  classical
  apply Classical.choice
  obtain ⟨U,hU,hg⟩ := Monodromy.finite_stage ρ
  obtain ⟨n,hn,_,hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hU.index_ne_zero E.γ
  let D := Jordan.ofMatrix (ρ E.γ)
  let L := (E.restrict U).last hg
  have hu := hg _ hm
  rw [map_pow] at hu
  have hs : conjugate D.B (D.a ^ n) ∈ Monodromy.component ρ :=
    (D.power n).member (Monodromy.closed ρ) hu.1 hu
  choose w hw he using fun i ↦ E.weight h D i n hn hs L
  refine ⟨{
    closed := Monodromy.closed ρ
    B := D.B
    a := D.a ^ n
    member := hs
    w := w
    q := Real.sqrt E.size ^ n
    large := one_lt_pow₀ E.large_q hn.ne'
    weight := hw
    fixed := ?_ }⟩
  intro g hg' i hi j
  have e := L.fixed ⟨g,hg'⟩ ⟨_,he i hi⟩
  change g *ᵥ D.B.val.col i = D.B.val.col i at e
  rw [← mulVec_single_one,mulVec_mulVec,mulVec_single_one,mulVec_single_one] at e
  exact congrFun e j

end Raw

end GammaPeriods.Frobenius
