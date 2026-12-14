import GammaPeriods.Necessary
import GammaPeriods.BetaProducts

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ} [NeZero N] {x : Bool → ℂ}

def pairWeight (N a b : ℕ) (h : U N) : ℤ :=
  if h.val.val * a % N + h.val.val * b % N < N then 1 else 0

theorem pairWeight_eq {a b : ℕ} (ha : a < N) (hb : b < N)
    (h : U N) : (pairWeight N a b h : ℚ) =
    column a h + column b h - column ((a+b)%N) h := by
  have hn := NeZero.pos N
  have hn' : (N:ℚ) ≠ 0 := by positivity
  have eq : (((a+b)%N : ℕ) : ZMod N) = (a : ZMod N) + b := by
    rw [← Nat.cast_add]
    exact ZMod.natCast_mod _ _
  rw [column_val ha,column_val hb,column_val (Nat.mod_lt _ hn),eq,mul_add]
  unfold pairWeight
  rw [← ZMod.val_natCast_of_lt ha,← ZMod.val_natCast_of_lt hb,← ZMod.val_mul,← ZMod.val_mul,
    ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb]
  split
  · rename_i hlt
    rw [ZMod.val_add_of_lt hlt,Nat.cast_add,Int.cast_one]
    ring
  · rename_i hge
    rw [ZMod.val_add_of_le (le_of_not_gt hge),Nat.cast_sub (le_of_not_gt hge),Nat.cast_add,
        Int.cast_zero]
    field_simp
    ring

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ} [NeZero N] {x : Bool → ℂ}

variable {a b : ℕ}

theorem pair_period (ha : 0 < a) (hb : 0 < b) (hu : a < N) (hv : b < N) (h : a+b ≠ N) :
    gamma N a * gamma N b / gamma N ((a+b)%N) ∈ periods := by
  have hn := NeZero.pos N
  have hq := beta_ratio (x := a / (N:ℚ)) (y := b / (N:ℚ)) (by positivity) (by positivity)
  rw [← add_div,← Nat.cast_add] at hq
  unfold gamma
  rcases lt_or_gt_of_ne h with hl|hl
  · rwa [Nat.mod_eq_of_lt hl]
  rw [Nat.mod_eq_sub_mod hl.le,Nat.mod_eq_of_lt (show a+b-N < N by omega)]
  let q : ℚ := ((a+b-N:ℕ) : ℚ) / N
  have q0 : 0 < q := by unfold q; exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hl) (by positivity)
  have e : ((a+b:ℕ) : ℚ) / N = q + 1 := by
    unfold q
    rw [Nat.cast_sub hl.le]
    field_simp
    ring
  rw [e,Tower.recurrence q0.ne'] at hq
  have hnq : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  convert periods.mul_mem (rat_mem q) hq using 1
  change G _ * G _ / G q = _
  field_simp

theorem pair_witness (ha : 0 < a) (hb : 0 < b) (hu : a < N) (hv : b < N)
    (h : a+b ≠ N) :
    ∃ y ∈ periods, y ≠ 0 ∧ (Distribution.analytic N).radical y
      (fun i ↦ (pairWeight N a b i : ℚ)) := by
  have hn := NeZero.pos N
  have hc : 0 < (a+b)%N := by
    rcases lt_or_gt_of_ne h with hl|hl
    · rw [Nat.mod_eq_of_lt hl]; omega
    rw [Nat.mod_eq_sub_mod hl.le,Nat.mod_eq_of_lt (show a+b-N < N by omega)]
    omega
  refine ⟨_,pair_period ha hb hu hv h,
    div_ne_zero (mul_ne_zero (gamma_ne hn ha) (gamma_ne hn hb)) (gamma_ne hn hc),?_⟩
  let L := Distribution.analytic N
  have eq : (fun i ↦ (pairWeight N a b i : ℚ)) =
      column a + column b - column ((a+b)%N) := funext (pairWeight_eq hu hv)
  rw [eq]
  exact L.quotient (L.mul (L.gamma_rad ha hu) (L.gamma_rad hb hv))
    (L.gamma_rad hc (Nat.mod_lt _ hn))

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ} [NeZero N] {x : Bool → ℂ}

variable {a b : ℕ}

theorem pair_type (ha : 0 < a) (hb : 0 < b) (hu : a < N) (hv : b < N) (h : a+b ≠ N) :
    isType (pairWeight N a b) := by
  have hn := NeZero.pos N
  have hc : 0 < (a+b)%N := by
    rcases lt_or_gt_of_ne h with hl|hl
    · rw [Nat.mod_eq_of_lt hl]; omega
    rw [Nat.mod_eq_sub_mod hl.le,Nat.mod_eq_of_lt (show a+b-N < N by omega)]
    omega
  constructor
  · intro i; unfold pairWeight; split <;> simp
  · intro i
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add,Int.cast_one,pairWeight_eq hu hv,pairWeight_eq hu hv]
    linarith [paired_column ha hu i,paired_column hb hv i,paired_column hc (Nat.mod_lt _ hn) i]

/-- Binary partition by the value of the weight at each chosen residue. -/
def bit (N i : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (i * p.1 % N + i * p.2 % N < N)

def covers (N : ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [], s => !s.isEmpty
  | i :: t, s => covers N t (s.filter (bit N i)) &&
      covers N t (s.filter (fun p ↦ !(bit N i p)))

omit [NeZero N] in
theorem covers_sound {t : List ℕ} {s : List (ℕ × ℕ)} (H : covers N t s = true)
    (f : ℕ → Bool) : ∃ p ∈ s, ∀ i ∈ t, bit N i p = f i := by
  induction t generalizing s with
  | nil =>
    cases s with
    | nil => simp [covers] at H
    | cons p s => exact ⟨p,by simp,by simp⟩
  | cons i t ih =>
    rw [covers,Bool.and_eq_true] at H
    cases e : f i with
    | false =>
      obtain ⟨p,hp,he⟩ := ih H.2
      simp only [List.mem_filter,Bool.not_eq_true'] at hp
      exact ⟨p,hp.1,by simpa [e,hp.2] using he⟩
    | true =>
      obtain ⟨p,hp,he⟩ := ih H.1
      rw [List.mem_filter] at hp
      exact ⟨p,hp.1,by simpa [e,hp.2] using he⟩

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ} [NeZero N] {x : Bool → ℂ}

def residues (N : ℕ) : List ℕ :=
  (List.range N).filter fun i ↦ decide (i.Coprime N ∧ i < N-i)

def pairs_ok (N : ℕ) (s : List (ℕ × ℕ)) : Bool :=
  s.all fun p ↦ decide (0 < p.1 ∧ 0 < p.2 ∧ p.1 < N ∧ p.2 < N ∧ p.1 + p.2 ≠ N)

theorem from_pairs [Fact (2 < N)] {s : List (ℕ × ℕ)}
    (H : pairs_ok N s && covers N (residues N) s) : TypePeriods N := by
  intro v hv
  rw [Bool.and_eq_true] at H
  let f (n : ℕ) := if e : n.Coprime N then decide (v.val (ZMod.unitOfCoprime n e) = 1) else false
  obtain ⟨⟨a,b⟩,hp,he⟩ := covers_sound H.2 f
  obtain ⟨ha,hb,hu,hw,hl⟩ := of_decide_eq_true (List.all_eq_true.mp H.1 _ hp)
  have ht := pair_type ha hb hu hw hl
  have hn := Fact.out (p := 2 < N)
  have : Fact (1 < N) := ⟨by omega⟩
  have hf (i : U N) (hi : front i) : pairWeight N a b i = v.val i := by
    have hcp := ZMod.val_coe_unit_coprime i
    have hj : i.val.val ∈ residues N := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (ZMod.val_lt _),decide_eq_true ⟨hcp,?_⟩⟩
      unfold front at hi
      rw [Units.val_neg,ZMod.val_neg_of_ne_zero] at hi
      exact hi
    have hval : ZMod.unitOfCoprime i.val.val hcp = i := by
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val]
    have e := he _ hj
    simp only [f,dite_eq_left hcp,hval,bit,decide_eq_decide] at e
    unfold pairWeight
    rcases hv.1 i with h|h <;> simp [e,h]
  obtain ⟨y,hy,hnz,h⟩ := pair_witness ha hb hu hw hl
  refine ⟨y,hy,hnz,?_⟩
  have eq : (fun i ↦ (pairWeight N a b i : ℚ)) = embed N v := by
    funext i
    change (pairWeight N a b i : ℚ) = (v.val i : ℚ)
    apply congrArg
    by_cases hi : front i
    · exact hf i hi
    · have h1 := hf (-i) ((opposite i).mpr hi)
      have h2 := hv.2 i
      have h3 := ht.2 i
      change pairWeight N a b i + pairWeight N a b (-i) = 1 at h3
      rw [h1] at h3
      exact add_right_cancel (h3.trans h2.symm)
  exact eq ▸ h

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ} [NeZero N] {x : Bool → ℂ}


theorem types_3 : TypePeriods 3 := by
  have : Fact (2 < 3) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(2,2)]) (by decide +kernel)

theorem types_4 : TypePeriods 4 := by
  have : Fact (2 < 4) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(2,3)]) (by decide +kernel)

theorem types_5 : TypePeriods 5 := by
  have : Fact (2 < 5) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(2,4),(3,3)]) (by decide +kernel)

theorem types_6 : TypePeriods 6 := by
  have : Fact (2 < 6) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(2,5)]) (by decide +kernel)

theorem types_7 : TypePeriods 7 := by
  have : Fact (2 < 7) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(1,3),(2,2),(2,6),(3,5),(4,4),(4,5)]) (by decide +kernel)

theorem types_8 : TypePeriods 8 := by
  have : Fact (2 < 8) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(2,7),(3,6)]) (by decide +kernel)

theorem types_9 : TypePeriods 9 := by
  have : Fact (2 < 9) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(1,4),(2,8),(3,3),(3,7),(5,5),(6,6)]) (by decide +kernel)

theorem types_10 : TypePeriods 10 := by
  have : Fact (2 < 10) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,3),(2,9),(4,7)]) (by decide +kernel)

theorem types_12 : TypePeriods 12 := by
  have : Fact (2 < 12) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(2,11),(3,10)]) (by decide +kernel)

theorem types_14 : TypePeriods 14 := by
  have : Fact (2 < 14) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(1,4),(2,4),(2,13),(3,12),(5,10),(6,10)]) (by decide +kernel)

theorem types_15 : TypePeriods 15 := by
  have : Fact (2 < 15) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(1,3),(1,7),(2,2),(2,6),(2,14),(3,13),(4,4),
    (4,12),(4,13),(5,5),(8,8),(8,9),(8,11),(10,10)]) (by decide +kernel)

theorem types_16 : TypePeriods 16 := by
  have : Fact (2 < 16) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(1,3),(1,5),(1,6),(2,4),(2,5),(2,15),(3,3),
    (3,14),(4,13),(4,14),(6,11),(6,12),(6,13),(7,11)]) (by decide +kernel)

theorem types_18 : TypePeriods 18 := by
  have : Fact (2 < 18) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(1,3),(1,7),(2,17),(3,16),(4,15),(4,16)]) (by decide +kernel)

theorem types_20 : TypePeriods 20 := by
  have : Fact (2 < 20) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(1,4),(1,5),(1,6),(2,5),(2,19),(3,5),(3,18),
    (5,5),(5,16),(6,15),(7,14),(7,15),(8,15),(10,15)]) (by decide +kernel)

theorem types_22 : TypePeriods 22 := by
  have : Fact (2 < 22) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(1,3),(1,4),(1,7),(1,8),(1,9),(2,3),(2,6),
    (2,7),(2,21),(3,3),(3,5),(3,6),(3,7),(3,20),(4,5),(4,19),
    (4,20),(5,7),(5,18),(5,19),(6,19),(8,15),(8,16),(8,17),(8,18),
    (9,14),(9,16),(9,17),(10,15),(12,15)]) (by decide +kernel)

theorem types_24 : TypePeriods 24 := by
  have : Fact (2 < 24) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(1,3),(1,4),(1,6),(1,9),(2,3),(2,23),(3,3),
    (3,22),(4,21),(4,22),(5,20),(5,21),(6,21),(10,15)]) (by decide +kernel)

theorem types_30 : TypePeriods 30 := by
  have : Fact (2 < 30) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(1,4),(1,5),(1,6),(1,8),(1,12),(2,4),(2,29),
    (3,28),(5,26),(6,25),(6,26),(6,27),(7,24),(9,22)]) (by decide +kernel)

theorem types_36 : TypePeriods 36 := by
  have : Fact (2 < 36) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,10),(1,11),
    (1,13),(1,14),(1,15),(1,16),(2,4),(2,5),(2,6),(2,7),(2,9),
    (2,13),(2,14),(2,35),(3,3),(3,5),(3,7),(3,14),(3,34),(4,5),
    (4,13),(4,33),(4,34),(5,5),(5,7),(5,9),(5,14),(5,32),(5,33),
    (6,31),(6,32),(6,33),(7,7),(7,13),(7,31),(7,32),(8,29),(8,30),
    (8,31),(8,32),(9,29),(9,31),(10,29),(10,31),(11,26),(11,30),(12,25),
    (12,29),(13,29),(14,23),(14,27),(14,29),(15,23),(16,21),(16,27),(17,23),
    (20,23)]) (by decide +kernel)

theorem types_42 : TypePeriods 42 := by
  have : Fact (2 < 42) := ⟨by decide⟩
  exact from_pairs (s := [(1,1),(1,2),(1,3),(1,6),(1,7),(1,8),(1,9),(1,11),(1,13),
    (1,14),(1,16),(1,19),(2,7),(2,8),(2,12),(2,14),(2,15),(2,41),
    (3,7),(3,11),(3,14),(3,40),(4,7),(4,14),(4,39),(4,40),(5,7),
    (5,9),(5,14),(6,8),(6,14),(7,7),(7,36),(8,35),(9,14),(9,34),
    (9,35),(9,36),(10,14),(10,33),(10,34),(10,35),(10,37),(11,35),(12,14),
    (12,31),(12,35),(13,14),(14,29),(14,30),(14,31),(14,33),(14,34),(14,35),
    (15,28),(16,28),(17,28),(18,28),(19,28),(20,28),(23,28),(24,28),(26,28),
    (27,28)]) (by decide +kernel)

end GammaPeriods.Fermat

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ} [NeZero N] {x : Bool → ℂ}


def betaLevels : List ℕ := [3,4,5,6,7,8,9,10,12,14,15,16,18,20,22,24,30,36,42]

theorem typePeriods_of_level (hn : N ∈ betaLevels) : TypePeriods N := by
  simp only [betaLevels,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact types_3
  · exact types_4
  · exact types_5
  · exact types_6
  · exact types_7
  · exact types_8
  · exact types_9
  · exact types_10
  · exact types_12
  · exact types_14
  · exact types_15
  · exact types_16
  · exact types_18
  · exact types_20
  · exact types_22
  · exact types_24
  · exact types_30
  · exact types_36
  · exact types_42

theorem second_of_level [Fact (2 < N)] (hn : N ∈ betaLevels) (C : Systems) (o : C.O) :
    ∃ c : Weights.Char N, Main periods c :=
  C.second o (typePeriods_of_level hn)

end GammaPeriods.Fermat
