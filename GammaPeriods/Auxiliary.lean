import GammaPeriods.SNCComparison

noncomputable section
namespace GammaPeriods.SNC
namespace Auxiliary
variable {X I K : Type} [Field K] {L : I → X → Type}
  [∀ i x, AddCommGroup (L i x)] [∀ i x, Module K (L i x)]
  (σ : ∀ i x, L i x)

/-- Points of the auxiliary space in the sum of O ⊕ O(Dᵢ). The
fibres can be arbitrary K-vector spaces for these constructions. -/
structure Point (K : Type) [Field K] {L : I → X → Type}
    [∀ i x, AddCommGroup (L i x)] [∀ i x, Module K (L i x)] (σ : ∀ i x, L i x) where
  x : X
  u : I → K
  v : ∀ i, L i x
  equation : ∀ i, u i • v i = σ i x

variable {σ}
def Open (p : Point K σ) := ∀ i, p.u i ≠ 0
def Boundary (p : Point K σ) := ∃ i, σ i p.x = 0

theorem off_boundary (p : Point K σ) (h : ¬ Boundary p) : Open p := by
  intro i he
  exact h ⟨i,by rw [← p.equation,he,zero_smul]⟩

def solve (σ : ∀ i x, L i x) (x : X) (u : I → Kˣ) : Point K σ where
  x := x
  u i := u i
  v i := (u i : K)⁻¹ • σ i x
  equation i := smul_inv_smul₀ (u i).ne_zero _

/-- Open chart and its inverse, over the base. -/
def chart (K : Type) [Field K] [∀ i x, Module K (L i x)] (σ : ∀ i x, L i x) :
    {p : Point K σ // Open p} ≃ X × (I → Kˣ) where
  toFun p := (p.val.x,fun i ↦ Units.mk0 (p.val.u i) (p.property i))
  invFun y := ⟨solve σ y.1 y.2,fun i ↦ (y.2 i).ne_zero⟩
  left_inv := by
    rintro ⟨⟨x,u,v,e⟩,h⟩
    apply Subtype.ext
    simp only [solve,Units.val_mk0,Point.mk.injEq,heq_eq_eq,true_and]
    funext i
    rw [← e,inv_smul_smul₀ (show u i ≠ 0 from h i)]
  right_inv y := Prod.ext rfl (funext fun _ ↦ Units.ext rfl)

variable [DecidableEq I]

def reset (i : I) (p : Point K σ) : Point K σ where
  x := p.x
  u j := if j = i then 1 else p.u j
  v j := if j = i then σ j p.x else p.v j
  equation j := by split <;> simp [p.equation]

theorem reset_open (i : I) (p : Point K σ) (h : Open p) : Open (reset i p) := by
  intro j
  change (if j = i then 1 else p.u j) ≠ 0
  split
  · exact one_ne_zero
  · exact h j

theorem reset_boundary (i : I) (p : Point K σ) : Boundary (reset i p) ↔ Boundary p := Iff.rfl

theorem reset_commute (i j : I) :
    Function.Commute (reset (K := K) (σ := σ) i) (reset j) := by
  intro p
  simp only [reset,Point.mk.injEq,heq_eq_eq,true_and]
  constructor <;> funext l <;> split_ifs <;> rfl

theorem reset_idem (i : I) :
    ∀ p : Point K σ, reset i (reset i p) = reset i p := by
  intro p
  simp only [reset,Point.mk.injEq,heq_eq_eq,true_and]
  constructor <;> funext l <;> split_ifs <;> rfl

end Auxiliary
end GammaPeriods.SNC
