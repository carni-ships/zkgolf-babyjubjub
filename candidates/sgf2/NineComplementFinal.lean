import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.NineUnpackNot
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.RnsPackFieldsRoundtrip


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem nine_pair_conditions : ninePairConditions pairWs := by
  intro w hw
  simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> decide

theorem nine_ferm_conditions : nineFermConditions fermWs := by
  intro w hw
  simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem nine_low_condition :
    (2 * (offset : ℤ) + (Specs.BabyJubJub.q : ℤ) ≡ 2^32 - 1 [ZMOD (2^32 : ℤ)]) := by decide

theorem nine_complement_rns (e : Environment K) (v : RnsVal) (x : ℤ)
    (hv : RnsRepresents e v (x + (offset : ℤ))) :
    RnsRepresents e (unpackRnsFields (notWord (packRnsFields v)))
      ((Specs.BabyJubJub.q : ℤ) - x + (offset : ℤ)) := by
  rw [nine_unpack_not, pack_fields_roundtrip]
  rcases hv with ⟨hp, hpair, hferm⟩
  exact ⟨nine_complement_mod e v.p2 x _ hp nine_low_condition,
    nine_pair_not_rep e v.pairs x hpair nine_pair_conditions,
    nine_ferm_not_rep e v.ferms x hferm nine_ferm_conditions⟩
end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000




end GF2BatchTileTree

end
