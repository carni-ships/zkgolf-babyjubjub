import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.OddGF2ParitySwap
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Solution.BabyJubJubScalarMulGF2 GF2Core Short GF2Witgen GF2Arith GF2MontHelpers GF2MontRnsStep WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2OddTransfer WeierWindow5Signed GF2Signed5Witgen
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] oddSwapWords oddSwapPoints 



theorem selectedSwapWords_elab (v b : Word 126) : ElabSpec (oddSwapWords v b) 126 := by
  unfold oddSwapWords
  exact (ElabSpec.bind (muxWord_elab v[0] v b) fun a => ElabSpec.pure _).eq (by rfl)

theorem selectedSwapPoints_elab (s : Wire) (p q : MontWire) : ElabSpec (oddSwapPoints s p q) 509 := by
  unfold oddSwapPoints
  exact (ElabSpec.bind (muxMont_elab s p q) fun a => ElabSpec.pure _).eq (by rfl)

theorem selectedSwapWords_safe {n : ℕ} (v b : Word 126) (hv : ReadsW n v) (hb : ReadsW n b) :
    Safe n (oddSwapWords v b) (fun j ab => ReadsW j ab.1 ∧ ReadsW j ab.2) := by
  unfold oddSwapWords
  refine Safe.bind (muxWord_safe v[0] v b (hv 0 (by decide)) hv hb) fun j hj a ha => ?_
  exact Safe.pure _ fun l hl => ⟨ha.mono hl, reads_xorWord (reads_xorWord (hv.mono (hj.trans hl)) (hb.mono (hj.trans hl))) (ha.mono hl)⟩

theorem selectedSwapPoints_safe {n : ℕ} (s : Wire) (p q : MontWire)
    (hs : Reads n s) (hp : ReadsM n p) (hq : ReadsM n q) :
    Safe n (oddSwapPoints s p q) (fun j ab => ReadsM j ab.1 ∧ ReadsM j ab.2) := by
  unfold oddSwapPoints
  refine Safe.bind (muxMont_safe s p q hs hp hq) fun j hj a ha => ?_
  refine Safe.pure _ fun l hl => ⟨readsM_mono ha hl, ?_⟩
  have hpl := readsM_mono hp (hj.trans hl)
  have hql := readsM_mono hq (hj.trans hl)
  have hal := readsM_mono ha hl
  exact ⟨reads_xorWord (reads_xorWord hpl.1 hql.1) hal.1,
    reads_xorWord (reads_xorWord hpl.2.1 hql.2.1) hal.2.1,
    (hpl.2.2.add hql.2.2).add hal.2.2⟩





















end GF2OddAxisIntegrate
