import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

namespace Solution.BabyJubJubScalarMulGF2.NineRow
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def offset : ℕ := 8167852362783628607015694347264766408218093554052078934765284582917755092891195292497511606191768481791005359151065841305589618138588853832171138628714495

theorem channel_00 : (2 * offset + Specs.BabyJubJub.q) % 8589934592 = (8589934591 : ℕ) % 8589934592 := by
  decide

theorem channel_01 : (2 * offset + Specs.BabyJubJub.q) % 127 = (127 : ℕ) % 127 := by
  decide

theorem channel_02 : (2 * offset + Specs.BabyJubJub.q) % 129 = (255 : ℕ) % 129 := by
  decide

theorem channel_03 : (2 * offset + Specs.BabyJubJub.q) % 511 = (511 : ℕ) % 511 := by
  decide

theorem channel_04 : (2 * offset + Specs.BabyJubJub.q) % 513 = (1023 : ℕ) % 513 := by
  decide

theorem channel_05 : (2 * offset + Specs.BabyJubJub.q) % 2047 = (2047 : ℕ) % 2047 := by
  decide

theorem channel_06 : (2 * offset + Specs.BabyJubJub.q) % 2049 = (4095 : ℕ) % 2049 := by
  decide

theorem channel_07 : (2 * offset + Specs.BabyJubJub.q) % 8191 = (8191 : ℕ) % 8191 := by
  decide

theorem channel_08 : (2 * offset + Specs.BabyJubJub.q) % 8193 = (16383 : ℕ) % 8193 := by
  decide

theorem channel_09 : (2 * offset + Specs.BabyJubJub.q) % 524287 = (524287 : ℕ) % 524287 := by
  decide

theorem channel_10 : (2 * offset + Specs.BabyJubJub.q) % 524289 = (1048575 : ℕ) % 524289 := by
  decide

theorem channel_11 : (2 * offset + Specs.BabyJubJub.q) % 8388607 = (8388607 : ℕ) % 8388607 := by
  decide

theorem channel_12 : (2 * offset + Specs.BabyJubJub.q) % 8388609 = (16777215 : ℕ) % 8388609 := by
  decide

theorem channel_13 : (2 * offset + Specs.BabyJubJub.q) % 131071 = (131071 : ℕ) % 131071 := by
  decide

theorem channel_14 : (2 * offset + Specs.BabyJubJub.q) % 131073 = (262143 : ℕ) % 131073 := by
  decide

theorem channel_15 : (2 * offset + Specs.BabyJubJub.q) % 33554431 = (33554431 : ℕ) % 33554431 := by
  decide

theorem channel_16 : (2 * offset + Specs.BabyJubJub.q) % 33554433 = (67108863 : ℕ) % 33554433 := by
  decide

theorem channel_17 : (2 * offset + Specs.BabyJubJub.q) % 536870911 = (536870911 : ℕ) % 536870911 := by
  decide

theorem channel_18 : (2 * offset + Specs.BabyJubJub.q) % 536870913 = (1073741823 : ℕ) % 536870913 := by
  decide

theorem channel_19 : (2 * offset + Specs.BabyJubJub.q) % 2147483647 = (2147483647 : ℕ) % 2147483647 := by
  decide

theorem channel_20 : (2 * offset + Specs.BabyJubJub.q) % 2147483649 = (4294967295 : ℕ) % 2147483649 := by
  decide

theorem channel_21 : (2 * offset + Specs.BabyJubJub.q) % 16385 = (32767 : ℕ) % 16385 := by
  decide

theorem channel_22 : (2 * offset + Specs.BabyJubJub.q) % 262145 = (524287 : ℕ) % 262145 := by
  decide

theorem channel_23 : (2 * offset + Specs.BabyJubJub.q) % 4194305 = (8388607 : ℕ) % 4194305 := by
  decide

theorem channel_24 : (2 * offset + Specs.BabyJubJub.q) % 67108865 = (134217727 : ℕ) % 67108865 := by
  decide

theorem channel_25 : (2 * offset + Specs.BabyJubJub.q) % 65537 = (131071 : ℕ) % 65537 := by
  decide

theorem channel_26 : (2 * offset + Specs.BabyJubJub.q) % 16777217 = (33554431 : ℕ) % 16777217 := by
  decide

theorem channel_27 : (2 * offset + Specs.BabyJubJub.q) % 4097 = (8191 : ℕ) % 4097 := by
  decide

theorem offset_cancel (a y b c : ℤ) : a - (y + c) + (b + c) = a - y + b := by omega

end Solution.BabyJubJubScalarMulGF2.NineRow
