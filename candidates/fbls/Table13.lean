import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_1b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_2b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_3b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_4b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_5b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_6b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_7b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_8b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_9b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_10b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_11b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_12b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_13b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_14b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_15b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_16b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_17b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_18b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_19b
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13_20b

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13

open Specs.BabyJubJub
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.GroupLaw
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontCurve
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table11
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table12

def tab1 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab1a ⟨j.val, h0⟩
  else tab1b ⟨j.val - 1024, by omega⟩

theorem tab1_spec (j : Fin 2048) :
    (tab1 j).1 < q ∧ (tab1 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 11) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 11) G_half) = ⟨(tab1 j).1, (tab1 j).2⟩ := by
  unfold tab1
  split_ifs with h0
  · exact tab1a_spec ⟨j.val, h0⟩
  · have hsp := tab1b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab2 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab2a ⟨j.val, h0⟩
  else tab2b ⟨j.val - 1024, by omega⟩

theorem tab2_spec (j : Fin 2048) :
    (tab2 j).1 < q ∧ (tab2 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 23) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 23) G_half) = ⟨(tab2 j).1, (tab2 j).2⟩ := by
  unfold tab2
  split_ifs with h0
  · exact tab2a_spec ⟨j.val, h0⟩
  · have hsp := tab2b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab3 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab3a ⟨j.val, h0⟩
  else tab3b ⟨j.val - 1024, by omega⟩

theorem tab3_spec (j : Fin 2048) :
    (tab3 j).1 < q ∧ (tab3 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 35) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 35) G_half) = ⟨(tab3 j).1, (tab3 j).2⟩ := by
  unfold tab3
  split_ifs with h0
  · exact tab3a_spec ⟨j.val, h0⟩
  · have hsp := tab3b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab4 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab4a ⟨j.val, h0⟩
  else tab4b ⟨j.val - 1024, by omega⟩

theorem tab4_spec (j : Fin 2048) :
    (tab4 j).1 < q ∧ (tab4 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 47) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 47) G_half) = ⟨(tab4 j).1, (tab4 j).2⟩ := by
  unfold tab4
  split_ifs with h0
  · exact tab4a_spec ⟨j.val, h0⟩
  · have hsp := tab4b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab5 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab5a ⟨j.val, h0⟩
  else tab5b ⟨j.val - 1024, by omega⟩

theorem tab5_spec (j : Fin 2048) :
    (tab5 j).1 < q ∧ (tab5 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 59) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 59) G_half) = ⟨(tab5 j).1, (tab5 j).2⟩ := by
  unfold tab5
  split_ifs with h0
  · exact tab5a_spec ⟨j.val, h0⟩
  · have hsp := tab5b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab6 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab6a ⟨j.val, h0⟩
  else tab6b ⟨j.val - 1024, by omega⟩

theorem tab6_spec (j : Fin 2048) :
    (tab6 j).1 < q ∧ (tab6 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 71) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 71) G_half) = ⟨(tab6 j).1, (tab6 j).2⟩ := by
  unfold tab6
  split_ifs with h0
  · exact tab6a_spec ⟨j.val, h0⟩
  · have hsp := tab6b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab7 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab7a ⟨j.val, h0⟩
  else tab7b ⟨j.val - 1024, by omega⟩

theorem tab7_spec (j : Fin 2048) :
    (tab7 j).1 < q ∧ (tab7 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 83) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 83) G_half) = ⟨(tab7 j).1, (tab7 j).2⟩ := by
  unfold tab7
  split_ifs with h0
  · exact tab7a_spec ⟨j.val, h0⟩
  · have hsp := tab7b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab8 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab8a ⟨j.val, h0⟩
  else tab8b ⟨j.val - 1024, by omega⟩

theorem tab8_spec (j : Fin 2048) :
    (tab8 j).1 < q ∧ (tab8 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 95) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 95) G_half) = ⟨(tab8 j).1, (tab8 j).2⟩ := by
  unfold tab8
  split_ifs with h0
  · exact tab8a_spec ⟨j.val, h0⟩
  · have hsp := tab8b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab9 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab9a ⟨j.val, h0⟩
  else tab9b ⟨j.val - 1024, by omega⟩

theorem tab9_spec (j : Fin 2048) :
    (tab9 j).1 < q ∧ (tab9 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 107) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 107) G_half) = ⟨(tab9 j).1, (tab9 j).2⟩ := by
  unfold tab9
  split_ifs with h0
  · exact tab9a_spec ⟨j.val, h0⟩
  · have hsp := tab9b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab10 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab10a ⟨j.val, h0⟩
  else tab10b ⟨j.val - 1024, by omega⟩

theorem tab10_spec (j : Fin 2048) :
    (tab10 j).1 < q ∧ (tab10 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 119) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 119) G_half) = ⟨(tab10 j).1, (tab10 j).2⟩ := by
  unfold tab10
  split_ifs with h0
  · exact tab10a_spec ⟨j.val, h0⟩
  · have hsp := tab10b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab11 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab11a ⟨j.val, h0⟩
  else tab11b ⟨j.val - 1024, by omega⟩

theorem tab11_spec (j : Fin 2048) :
    (tab11 j).1 < q ∧ (tab11 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 131) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 131) G_half) = ⟨(tab11 j).1, (tab11 j).2⟩ := by
  unfold tab11
  split_ifs with h0
  · exact tab11a_spec ⟨j.val, h0⟩
  · have hsp := tab11b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab12 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab12a ⟨j.val, h0⟩
  else tab12b ⟨j.val - 1024, by omega⟩

theorem tab12_spec (j : Fin 2048) :
    (tab12 j).1 < q ∧ (tab12 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 143) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 143) G_half) = ⟨(tab12 j).1, (tab12 j).2⟩ := by
  unfold tab12
  split_ifs with h0
  · exact tab12a_spec ⟨j.val, h0⟩
  · have hsp := tab12b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab13 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab13a ⟨j.val, h0⟩
  else tab13b ⟨j.val - 1024, by omega⟩

theorem tab13_spec (j : Fin 2048) :
    (tab13 j).1 < q ∧ (tab13 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 155) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 155) G_half) = ⟨(tab13 j).1, (tab13 j).2⟩ := by
  unfold tab13
  split_ifs with h0
  · exact tab13a_spec ⟨j.val, h0⟩
  · have hsp := tab13b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab14 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab14a ⟨j.val, h0⟩
  else tab14b ⟨j.val - 1024, by omega⟩

theorem tab14_spec (j : Fin 2048) :
    (tab14 j).1 < q ∧ (tab14 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 167) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 167) G_half) = ⟨(tab14 j).1, (tab14 j).2⟩ := by
  unfold tab14
  split_ifs with h0
  · exact tab14a_spec ⟨j.val, h0⟩
  · have hsp := tab14b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab15 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab15a ⟨j.val, h0⟩
  else tab15b ⟨j.val - 1024, by omega⟩

theorem tab15_spec (j : Fin 2048) :
    (tab15 j).1 < q ∧ (tab15 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 179) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 179) G_half) = ⟨(tab15 j).1, (tab15 j).2⟩ := by
  unfold tab15
  split_ifs with h0
  · exact tab15a_spec ⟨j.val, h0⟩
  · have hsp := tab15b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab16 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab16a ⟨j.val, h0⟩
  else tab16b ⟨j.val - 1024, by omega⟩

theorem tab16_spec (j : Fin 2048) :
    (tab16 j).1 < q ∧ (tab16 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 191) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 191) G_half) = ⟨(tab16 j).1, (tab16 j).2⟩ := by
  unfold tab16
  split_ifs with h0
  · exact tab16a_spec ⟨j.val, h0⟩
  · have hsp := tab16b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab17 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab17a ⟨j.val, h0⟩
  else tab17b ⟨j.val - 1024, by omega⟩

theorem tab17_spec (j : Fin 2048) :
    (tab17 j).1 < q ∧ (tab17 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 203) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 203) G_half) = ⟨(tab17 j).1, (tab17 j).2⟩ := by
  unfold tab17
  split_ifs with h0
  · exact tab17a_spec ⟨j.val, h0⟩
  · have hsp := tab17b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab18 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab18a ⟨j.val, h0⟩
  else tab18b ⟨j.val - 1024, by omega⟩

theorem tab18_spec (j : Fin 2048) :
    (tab18 j).1 < q ∧ (tab18 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 215) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 215) G_half) = ⟨(tab18 j).1, (tab18 j).2⟩ := by
  unfold tab18
  split_ifs with h0
  · exact tab18a_spec ⟨j.val, h0⟩
  · have hsp := tab18b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab19 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab19a ⟨j.val, h0⟩
  else tab19b ⟨j.val - 1024, by omega⟩

theorem tab19_spec (j : Fin 2048) :
    (tab19 j).1 < q ∧ (tab19 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 227) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 227) G_half) = ⟨(tab19 j).1, (tab19 j).2⟩ := by
  unfold tab19
  split_ifs with h0
  · exact tab19a_spec ⟨j.val, h0⟩
  · have hsp := tab19b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

def tab20 (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab20a ⟨j.val, h0⟩
  else tab20b ⟨j.val - 1024, by omega⟩

theorem tab20_spec (j : Fin 2048) :
    (tab20 j).1 < q ∧ (tab20 j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ 239) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ 239) G_half) = ⟨(tab20 j).1, (tab20 j).2⟩ := by
  unfold tab20
  split_ifs with h0
  · exact tab20a_spec ⟨j.val, h0⟩
  · have hsp := tab20b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13
