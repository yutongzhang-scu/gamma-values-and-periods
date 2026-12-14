import GammaPeriods.HodgeClasses

noncomputable section
namespace GammaPeriods.Cyclotomic
open Weights Descent Fermat KZ
variable {N : ℕ} [NeZero N] [Fact (2 < N)]

namespace Comparison
variable (C : Comparison N)

/-- The actual, unscaled CM period products. Empty products are allowed. -/
inductive Product : D N → ℂ → Prop where
  | one : Product 0 1
  | step (i : Types N) {v x} : Product v x →
      Product (i.val + v) (C.family.period i * x)

theorem Product.spec {C : Comparison N} {v x} (h : C.Product v x) :
    x ∈ periods ∧ x ≠ 0 ∧ C.lines.line x (embed N v) := by
  induction h with
  | one => exact ⟨periods.one_mem,one_ne_zero,by rw [map_zero]; exact C.lines.one⟩
  | step i _ ih =>
    exact ⟨periods.mul_mem (C.family.mem i) ih.1,mul_ne_zero (C.family.nz i) ih.2.1,
      by rw [map_add]; exact C.lines.tensor (C.family.line i) ih.2.2⟩

theorem product_positive (v : D N) (hv : v.val ∈ positive N) :
    ∃ x, C.Product v x := by
  obtain ⟨s,f,hf,he⟩ := split_positive v hv
  let w : ℕ → D N := fun i ↦ ⟨f i, fun h ↦ ((hf i).2 h).trans ((hf i).2 1).symm⟩
  have e : v = ∑ i ∈ Finset.range s, w i := by
    apply Subtype.ext
    exact he.trans (map_sum (D N).subtype w _).symm
  rw [e]
  generalize Finset.range s = r
  induction r using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨1,.one⟩
  | @insert i r hi ih =>
    obtain ⟨x,hx⟩ := ih
    rw [Finset.sum_insert hi]
    exact ⟨_,.step ⟨w i,hf i⟩ hx⟩

def QuotientProduct (v : D N) (z : ℂ) : Prop :=
  ∃ u : D N, ∃ x y, C.Product (v+u) x ∧ C.Product u y ∧ z = x/y

theorem product_any (v : D N) :
    ∃ z, C.QuotientProduct v z ∧ (v.val ∈ positive N → C.Product v z) := by
  classical
  by_cases h : v.val ∈ positive N
  · obtain ⟨x,hx⟩ := C.product_positive v h
    exact ⟨x,⟨0,x,1,by simpa using hx,.one,(div_one _).symm⟩,fun _ ↦ hx⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ v.val Finset.univ_nonempty
  let u : D N := ⟨fun _ ↦ max (-v.val a) 0, fun _ ↦ rfl⟩
  obtain ⟨y,hy⟩ := C.product_positive u (fun _ ↦ le_max_right _ _)
  have hv : (v+u).val ∈ positive N := by
    intro i
    change 0 ≤ v.val i + max (-v.val a) 0
    have := ha i (Finset.mem_univ _)
    omega
  obtain ⟨x,hx⟩ := C.product_positive _ hv
  exact ⟨x/y,⟨u,x,y,hx,hy,rfl⟩,fun e ↦ (h e).elim⟩

end Comparison

/-- Lemma 4.2, including a CM product witness in the positive cone
and the comparison for *all* expressions of the prescribed weight. -/
theorem lemma_4_2 (D₀ : Data N) :
    (∀ b m, profile (N := N) b m = 0 → ∃ a : k, a ≠ 0 ∧ A N b m = algebraMap k ℂ a) ∧
    (∀ v : D N, ∃ z : ℂ, z ≠ 0 ∧ z ∈ Fr periods ∧ D₀.comparison.QuotientProduct v z ∧
      (v.val ∈ positive N → z ∈ periods ∧ D₀.comparison.Product v z) ∧
      ∀ b m, profile b m = embed N v → ∃ a : k, a ≠ 0 ∧ A N b m = algebraMap k ℂ a * z) := by
  let C := D₀.comparison
  have hn := (Fact.out (p := 2 < N)).le
  have nn (b m) : A N b m ≠ 0 := expr_ne N (b,m)
  constructor
  · intro b m h
    obtain ⟨a,ha⟩ := mem_k_of_alg (C.lines.zeroWeight hn (b,m) h)
    change algebraMap k ℂ a = A N b m at ha
    exact ⟨a,fun e ↦ nn b m (by rw [← ha,e,map_zero]),ha.symm⟩
  intro v
  obtain ⟨z,hz,hp⟩ := C.product_any v
  have h := hz
  obtain ⟨u,x,y,hx,hy,rfl⟩ := h
  obtain ⟨hx',hx0,hxl⟩ := hx.spec
  obtain ⟨hy',hy0,hyl⟩ := hy.spec
  have ne := div_ne_zero hx0 hy0
  refine ⟨_,ne,(Fr periods).div_mem (subset_Fr hx') (subset_Fr hy'),hz,
    fun e ↦ ⟨(hp e).spec.1,hp e⟩,?_⟩
  intro b m hw
  have hxy := C.lines.div hxl hyl
  rw [map_add,add_sub_cancel_right] at hxy
  have hA := C.lines.combined hn b m
  rw [hw] at hA
  obtain ⟨a,ha⟩ := C.lines.proportional hA (C.lines.base hxy) ne
  exact ⟨a,fun e ↦ nn b m (by rw [ha,e,map_zero,zero_mul]),ha⟩

end GammaPeriods.Cyclotomic
