import GammaPeriods.FieldWeights
import GammaPeriods.CycleInputs

noncomputable section
namespace GammaPeriods.Fermat
open Descent GammaPeriods.Specialization AddMonoidAlgebra Weights KZ
variable {N : ℕ}
theorem field_3 : FieldWeights 3 := by
  have : Fact (2 < 3) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(2,2)]) (by decide +kernel)

theorem field_4 : FieldWeights 4 := by
  have : Fact (2 < 4) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(2,3)]) (by decide +kernel)

theorem field_5 : FieldWeights 5 := by
  have : Fact (2 < 5) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(3,3)]) (by decide +kernel)

theorem field_6 : FieldWeights 6 := by
  have : Fact (2 < 6) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(2,5)]) (by decide +kernel)

theorem field_7 : FieldWeights 7 := by
  have : Fact (2 < 7) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(4,5)]) (by decide +kernel)

theorem field_8 : FieldWeights 8 := by
  have : Fact (2 < 8) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(3,6)]) (by decide +kernel)

theorem field_9 : FieldWeights 9 := by
  have : Fact (2 < 9) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(5,5)]) (by decide +kernel)

theorem field_10 : FieldWeights 10 := by
  have : Fact (2 < 10) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(4,7)]) (by decide +kernel)

theorem field_11 : FieldWeights 11 := by
  have : Fact (2 < 11) := ⟨by decide⟩
  exact field_of_spike (p := [(1,2)]) (q := [(6,8)]) (by decide +kernel)

theorem field_12 : FieldWeights 12 := by
  have : Fact (2 < 12) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(3,10)]) (by decide +kernel)

theorem field_13 : FieldWeights 13 := by
  have : Fact (2 < 13) := ⟨by decide⟩
  exact field_of_spike (p := [(1,3)]) (q := [(8,9)]) (by decide +kernel)

theorem field_14 : FieldWeights 14 := by
  have : Fact (2 < 14) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(6,10)]) (by decide +kernel)

theorem field_15 : FieldWeights 15 := by
  have : Fact (2 < 15) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(8,9)]) (by decide +kernel)

theorem field_16 : FieldWeights 16 := by
  have : Fact (2 < 16) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(7,11)]) (by decide +kernel)

theorem field_17 : FieldWeights 17 := by
  have : Fact (2 < 17) := ⟨by decide⟩
  exact field_of_spike (p := [(2,3)]) (q := [(10,12)]) (by decide +kernel)

theorem field_18 : FieldWeights 18 := by
  have : Fact (2 < 18) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(4,16)]) (by decide +kernel)

theorem field_19 : FieldWeights 19 := by
  have : Fact (2 < 19) := ⟨by decide⟩
  exact field_of_spike (p := [(3,4)]) (q := [(12,12)]) (by decide +kernel)

theorem field_20 : FieldWeights 20 := by
  have : Fact (2 < 20) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(7,15)]) (by decide +kernel)

theorem field_21 : FieldWeights 21 := by
  have : Fact (2 < 21) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(11,14)]) (by decide +kernel)

theorem field_22 : FieldWeights 22 := by
  have : Fact (2 < 22) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(10,15)]) (by decide +kernel)

theorem field_24 : FieldWeights 24 := by
  have : Fact (2 < 24) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(5,21)]) (by decide +kernel)

theorem field_25 : FieldWeights 25 := by
  have : Fact (2 < 25) := ⟨by decide⟩
  exact field_of_spike (p := [(1,6)]) (q := [(14,18)]) (by decide +kernel)

theorem field_26 : FieldWeights 26 := by
  have : Fact (2 < 26) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(12,19)]) (by decide +kernel)

theorem field_27 : FieldWeights 27 := by
  have : Fact (2 < 27) := ⟨by decide⟩
  exact field_of_spike (p := [(1,7)]) (q := [(14,17)]) (by decide +kernel)

theorem field_28 : FieldWeights 28 := by
  have : Fact (2 < 28) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(13,19)]) (by decide +kernel)

theorem field_30 : FieldWeights 30 := by
  have : Fact (2 < 30) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(6,26)]) (by decide +kernel)

theorem field_32 : FieldWeights 32 := by
  have : Fact (2 < 32) := ⟨by decide⟩
  exact field_of_spike (p := [(1,5)]) (q := [(15,23)]) (by decide +kernel)

theorem field_33 : FieldWeights 33 := by
  have : Fact (2 < 33) := ⟨by decide⟩
  exact field_of_spike (p := [(1,4)]) (q := [(18,20)]) (by decide +kernel)

theorem field_34 : FieldWeights 34 := by
  have : Fact (2 < 34) := ⟨by decide⟩
  exact field_of_spike (p := [(1,7)]) (q := [(15,25)]) (by decide +kernel)

theorem field_35 : FieldWeights 35 := by
  have : Fact (2 < 35) := ⟨by decide⟩
  exact field_of_spike (p := [(1,3)]) (q := [(18,25)]) (by decide +kernel)

theorem field_36 : FieldWeights 36 := by
  have : Fact (2 < 36) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(17,23)]) (by decide +kernel)

theorem field_38 : FieldWeights 38 := by
  have : Fact (2 < 38) := ⟨by decide⟩
  exact field_of_spike (p := [(2,13)]) (q := [(17,26)]) (by decide +kernel)

theorem field_40 : FieldWeights 40 := by
  have : Fact (2 < 40) := ⟨by decide⟩
  exact field_of_spike (p := [(1,3)]) (q := [(15,29)]) (by decide +kernel)

theorem field_42 : FieldWeights 42 := by
  have : Fact (2 < 42) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(20,28)]) (by decide +kernel)

theorem field_44 : FieldWeights 44 := by
  have : Fact (2 < 44) := ⟨by decide⟩
  exact field_of_spike (p := [(1,17)]) (q := [(21,32)]) (by decide +kernel)

theorem field_45 : FieldWeights 45 := by
  have : Fact (2 < 45) := ⟨by decide⟩
  exact field_of_spike (p := [(1,7)]) (q := [(26,29)]) (by decide +kernel)

theorem field_48 : FieldWeights 48 := by
  have : Fact (2 < 48) := ⟨by decide⟩
  exact field_of_spike (p := [(1,2)]) (q := [(30,31)]) (by decide +kernel)

theorem field_50 : FieldWeights 50 := by
  have : Fact (2 < 50) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(24,37)]) (by decide +kernel)

theorem field_54 : FieldWeights 54 := by
  have : Fact (2 < 54) := ⟨by decide⟩
  exact field_of_spike (p := [(1,1)]) (q := [(26,35)]) (by decide +kernel)

theorem field_66 : FieldWeights 66 := by
  have : Fact (2 < 66) := ⟨by decide⟩
  exact field_of_spike (p := [(1,3)]) (q := [(30,41)]) (by decide +kernel)

theorem field_70 : FieldWeights 70 := by
  have : Fact (2 < 70) := ⟨by decide⟩
  exact field_of_spike (p := [(1,3)]) (q := [(39,50)]) (by decide +kernel)

theorem field_90 : FieldWeights 90 := by
  have : Fact (2 < 90) := ⟨by decide⟩
  exact field_of_spike (p := [(1,13)]) (q := [(54,59)]) (by decide +kernel)

def fieldLevels : List ℕ := [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34,35,36,38,40,42,44,45,48,50,54,66,70,90]

theorem fieldWeights_of_level [NeZero N] (hn : N ∈ fieldLevels) : FieldWeights N := by
  simp only [fieldLevels,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact field_3
  · exact field_4
  · exact field_5
  · exact field_6
  · exact field_7
  · exact field_8
  · exact field_9
  · exact field_10
  · exact field_11
  · exact field_12
  · exact field_13
  · exact field_14
  · exact field_15
  · exact field_16
  · exact field_17
  · exact field_18
  · exact field_19
  · exact field_20
  · exact field_21
  · exact field_22
  · exact field_24
  · exact field_25
  · exact field_26
  · exact field_27
  · exact field_28
  · exact field_30
  · exact field_32
  · exact field_33
  · exact field_34
  · exact field_35
  · exact field_36
  · exact field_38
  · exact field_40
  · exact field_42
  · exact field_44
  · exact field_45
  · exact field_48
  · exact field_50
  · exact field_54
  · exact field_66
  · exact field_70
  · exact field_90

theorem field_sufficient [NeZero N] [Fact (2 < N)] (hn : N ∈ fieldLevels)
    (b : ℚ) (m : ℕ → ℚ) (w : integral (profile (N := N) b m)) : A N b m ∈ Fr periods :=
  (fieldWeights_of_level hn).sufficient b m w

theorem field_of_level [NeZero N] [Fact (2 < N)] (hn : N ∈ fieldLevels)
    (C : Realization.CycleInputs) (o : C.O) :
    ∃ c : Weights.Char N, FieldConclusion c := by
  obtain ⟨c,r⟩ := Weights.choice (N := N)
  exact ⟨c,(C.columns.motion o).field (fieldWeights_of_level hn) r⟩

theorem second_of_cycles [NeZero N] [Fact (2 < N)] (hn : N ∈ betaLevels)
    (C : Realization.CycleInputs) (o : C.O) :
    ∃ c : Weights.Char N, Main periods c :=
  C.second o (typePeriods_of_level hn)

end GammaPeriods.Fermat
