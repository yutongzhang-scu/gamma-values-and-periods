import GammaPeriods.Fourteen
import GammaPeriods.Rank

noncomputable section
namespace GammaPeriods
open IntermediateField

theorem trdeg_base_change (s : Set ℂ) :
    Algebra.trdeg ℚ (adjoin ℚ s) = Algebra.trdeg k (adjoin k s) := by
  let B := adjoin ℚ s
  let E := adjoin k s
  let L := (algebraicClosure B ℂ).restrictScalars ℚ
  have h : B ≤ E.restrictScalars ℚ := adjoin_le_iff.mpr (subset_adjoin k s)
  have h' : E.restrictScalars ℚ ≤ L := by
    intro x hx
    change x ∈ E at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact mem_algebraicClosure_iff.mpr (algebraic_of_mem (subset_adjoin ℚ s hx))
    | algebraMap x => exact mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp x.property).tower_top B)
    | add _ _ _ _ ih jh => exact L.add_mem ih jh
    | inv _ _ ih => exact L.inv_mem ih
    | mul _ _ _ _ ih jh => exact L.mul_mem ih jh
  have e : Algebra.trdeg ℚ E = Algebra.trdeg k E := by
    let : FaithfulSMul k E := (faithfulSMul_iff_algebraMap_injective k E).mpr (algebraMap k E).injective
    rw [← trdeg_add_eq ℚ k,trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic ℚ ℂ),zero_add]
  rw [← e]
  apply le_antisymm (trdeg_le_of_injective (inclusion h) (inclusion h).injective)
  exact (trdeg_le_of_injective (inclusion h') (inclusion h').injective).trans
    (trdeg_acl (L := ℂ) ℚ (E := B)).le

theorem gmr_counterexample_rat :
    Algebra.trdeg ℚ (adjoin ℚ (reducedGenerators 14)) ≤ 3 ∧
    Algebra.trdeg ℚ (adjoin ℚ (reducedGenerators 14)) < ↑(1 + Nat.totient 14 / 2 : ℕ) := by
  rw [trdeg_base_change]
  exact ⟨reduced_fourteen_trdeg,gmr_counterexample⟩

end GammaPeriods

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

theorem concrete_column (a : ℕ) (h : U N) :
    column a h = 1 - (((h.val.val * a) % N : ℕ) : ℚ) / N := by
  rw [column,← Nat.cast_mul,Int.fract_div_natCast_eq_div_natCast_mod]

def triple14 : Fin 3 → U 14 → ℚ := ![1,column 1,column 9]

theorem triple14_independent : LinearIndependent ℚ triple14 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_three] at hg
  have h (a : ℕ) (ha : a.Coprime 14) (hl : a < 14) :
      g 0 + g 1 * (1 - ((a * 1 % 14 : ℕ) : ℚ) / 14) +
        g 2 * (1 - ((a * 9 % 14 : ℕ) : ℚ) / 14) = 0 := by
    have e := congrFun hg (ZMod.unitOfCoprime a ha)
    simpa [triple14,concrete_column,ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt hl] using e
  have ha := h 1 (by decide) (by decide)
  have hb := h 3 (by decide) (by decide)
  have hc := h 5 (by decide) (by decide)
  norm_num at ha hb hc
  fin_cases i <;> dsimp <;> linarith

end GammaPeriods.Weights

noncomputable section
namespace GammaPeriods.Weights
open Descent
variable {N : ℕ}

theorem unit14_cases (h : U 14) : h.val.val = 1 ∨ h.val.val = 3 ∨ h.val.val = 5 ∨
    h.val.val = 9 ∨ h.val.val = 11 ∨ h.val.val = 13 := by
  have ha := unit_pos (by decide : 1 < 14) h
  have hl := ZMod.val_lt h.val
  have hc := ZMod.val_coe_unit_coprime h
  generalize h.val.val = a at *
  interval_cases a <;> first | decide | contradiction

theorem rank14 : r 14 = 3 := by
  let S := Submodule.span ℚ (Set.range triple14)
  have h1 : (1 : U 14 → ℚ) ∈ S := Submodule.subset_span ⟨0,rfl⟩
  have ha : column 1 ∈ S := Submodule.subset_span ⟨1,rfl⟩
  have hb : column 9 ∈ S := Submodule.subset_span ⟨2,rfl⟩
  have hc : column 11 ∈ S := by
    have e : (column 11 : U 14 → ℚ) = (3/2:ℚ) • 1 - column 1 - column 9 := by
      ext h
      rcases unit14_cases h with e|e|e|e|e|e <;> norm_num [concrete_column,e]
    rw [e]
    exact S.sub_mem (S.sub_mem (S.smul_mem _ h1) ha) hb
  have hcomp (a b : ℕ) (hab : a + b = 14) (h : column a ∈ S) (ha : 0 < a) (hb : 0 < b) :
      column b ∈ S := by
    have e : (column b : U 14 → ℚ) = 1 - column a := by
      ext u
      rw [Pi.sub_apply,Pi.one_apply]
      have eq : (b : ZMod 14) = -(a : ZMod 14) := by
        rw [eq_neg_iff_add_eq_zero,add_comm,← Nat.cast_add,hab,ZMod.natCast_self]
      have e : column b u = column a (-u) := by
        rw [column_val (by omega : b < 14),column_val (by omega : a < 14),eq,
          Units.val_neg,neg_mul,mul_neg]
      linarith [paired_column ha (by omega : a < 14) u]
    rw [e]
    exact S.sub_mem h1 h
  have e : Submodule.span ℚ (unitCols 14) = S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ (rfl|⟨a,rfl⟩)
      · exact h1
      change column a.val.val ∈ S
      rcases unit14_cases a with e|e|e|e|e|e <;> rw [e]
      · exact ha
      · exact hcomp 11 3 rfl hc (by decide) (by decide)
      · exact hcomp 9 5 rfl hb (by decide) (by decide)
      · exact hb
      · exact hc
      · exact hcomp 1 13 rfl ha (by decide) (by decide)
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨1,rfl⟩
      · exact Set.mem_insert_of_mem _ ⟨ZMod.unitOfCoprime 9 (by decide),rfl⟩
  rw [← unit_rank (by decide : 1 < 14),e,finrank_span_eq_card triple14_independent,Fintype.card_fin]

end GammaPeriods.Weights
