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
import Solution.BabyJubJubScalarMulGF2.FastTagAddOriginHigh
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.WeierDblRnsHighRet

namespace OptOther10
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsAdd
open Solution.BabyJubJubScalarMulGF2.WeierTable17
open Solution.BabyJubJubScalarMulGF2.WeierTable17.PairTree
open Solution.BabyJubJubScalarMulGF2.Short
open GF2BatchTileTree
open GF2BatchTileTree.HighWindow
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000














def oddGridBothHighRnsFastA := 2 * OptOther18.weierDblRnsHighRetElab + 2 * fastMuxA + 8 * fastFiniteAddHighA + GF2BatchTileTree.fastFiniteAddHighOriginA
def oddGridBothHighRnsFastC := 2 * OptOther18.weierDblRnsHighRetCost.constraints + 2 * fastMuxA + 8 * fastFiniteAddHighC + GF2BatchTileTree.fastFiniteAddHighOriginC

def oddGridBothHighRnsFast (p q1 : MontRnsWire) : Circuit K (OddGridOutput × MontRnsWire) := do
  let p2 ← OptOther18.weierDblRnsHighRet p
  let q2 ← OptOther18.weierDblRnsHighRet q1
  let pf ← fastGridFallback p2
  let qf ← fastGridFallback q2
  let a10 ← GF2BatchTileTree.fastFiniteAddHighOrigin pf
  let a20 ← fastFiniteAddHigh a10 pf
  let a30 ← fastFiniteAddHigh a20 pf
  let a11 ← fastFiniteAddHigh a10 qf
  let a12 ← fastFiniteAddHigh a11 qf
  let a13 ← fastFiniteAddHigh a12 qf
  let a31 ← fastFiniteAddHigh a30 qf
  let a32 ← fastFiniteAddHigh a31 qf
  let a33 ← fastFiniteAddHigh a32 qf
  pure (⟨a10,a30,a11,a31,a12,a32,a13,a33,pf,q2⟩, p2)

theorem oddGridBothHighRnsFast_cost (p q1 : MontRnsWire) :
    CostIs (oddGridBothHighRnsFast p q1) ⟨oddGridBothHighRnsFastA, oddGridBothHighRnsFastC⟩ :=
  costIs_eq
    (CostIs.bind (OptOther18.weierDblRnsHighRet_cost p) fun p2 =>
     CostIs.bind (OptOther18.weierDblRnsHighRet_cost q1) fun q2 =>
     CostIs.bind (fastGridFallback_cost p2) fun pf =>
     CostIs.bind (fastGridFallback_cost q2) fun qf =>
     CostIs.bind (GF2BatchTileTree.fastFiniteAddHighOrigin_cost pf) fun a10 =>
     CostIs.bind (fastFiniteAddHigh_cost a10 pf) fun a20 =>
     CostIs.bind (fastFiniteAddHigh_cost a20 pf) fun a30 =>
     CostIs.bind (fastFiniteAddHigh_cost a10 qf) fun a11 =>
     CostIs.bind (fastFiniteAddHigh_cost a11 qf) fun a12 =>
     CostIs.bind (fastFiniteAddHigh_cost a12 qf) fun a13 =>
     CostIs.bind (fastFiniteAddHigh_cost a30 qf) fun a31 =>
     CostIs.bind (fastFiniteAddHigh_cost a31 qf) fun a32 =>
     CostIs.bind (fastFiniteAddHigh_cost a32 qf) fun a33 =>
     CostIs.pure (OddGridOutput.mk a10 a30 a11 a31 a12 a32 a13 a33 pf q2, p2))
    (by
      simp only [oddGridBothHighRnsFastA, oddGridBothHighRnsFastC, ← OptOther18.weierDblRnsHighRetCost_alloc,
        count_add_mk, count_add_zero]
      congr 1 <;> omega)

theorem oddGridBothHighRnsFast_elab (p q1 : MontRnsWire) :
    ElabSpec (oddGridBothHighRnsFast p q1) oddGridBothHighRnsFastA :=
  ElabSpec.eq
    (ElabSpec.bind (OptOther18.weierDblRnsHighRet_elab p) fun p2 =>
     ElabSpec.bind (OptOther18.weierDblRnsHighRet_elab q1) fun q2 =>
     ElabSpec.bind (fastGridFallback_elab p2) fun pf =>
     ElabSpec.bind (fastGridFallback_elab q2) fun qf =>
     ElabSpec.bind (GF2BatchTileTree.fastFiniteAddHighOrigin_elab pf) fun a10 =>
     ElabSpec.bind (fastFiniteAddHigh_elab a10 pf) fun a20 =>
     ElabSpec.bind (fastFiniteAddHigh_elab a20 pf) fun a30 =>
     ElabSpec.bind (fastFiniteAddHigh_elab a10 qf) fun a11 =>
     ElabSpec.bind (fastFiniteAddHigh_elab a11 qf) fun a12 =>
     ElabSpec.bind (fastFiniteAddHigh_elab a12 qf) fun a13 =>
     ElabSpec.bind (fastFiniteAddHigh_elab a30 qf) fun a31 =>
     ElabSpec.bind (fastFiniteAddHigh_elab a31 qf) fun a32 =>
     ElabSpec.bind (fastFiniteAddHigh_elab a32 qf) fun a33 =>
     ElabSpec.pure (OddGridOutput.mk a10 a30 a11 a31 a12 a32 a13 a33 pf q2, p2))
    (by simp only [oddGridBothHighRnsFastA]; omega)

theorem oddGridBothHighRnsFast_checked {aff : Prop} (p q1 : MontRnsWire)
    (hp : aff → AffineMR p) (hq : aff → AffineMR q1) :
    Checked aff (oddGridBothHighRnsFast p q1) (fun r => AffineMR r.1.a10 ∧ AffineMR r.1.a30 ∧ AffineMR r.1.a11 ∧ AffineMR r.1.a31 ∧ AffineMR r.1.a12 ∧ AffineMR r.1.a32 ∧ AffineMR r.1.a13 ∧ AffineMR r.1.a33 ∧ AffineMR r.1.pstep ∧ AffineMR r.1.qdouble ∧ AffineMR r.2) :=
  Checked.bind (OptOther18.weierDblRnsHighRet_checked p hp) fun p2 hp2 =>
  Checked.bind (OptOther18.weierDblRnsHighRet_checked q1 hq) fun q2 hq2 =>
  Checked.bind (fastGridFallback_checked p2 hp2) fun pf hpf =>
  Checked.bind (fastGridFallback_checked q2 hq2) fun qf hqf =>
  Checked.bind (GF2BatchTileTree.fastFiniteAddHighOrigin_checked pf hpf) fun a10 ha10 =>
  Checked.bind (fastFiniteAddHigh_checked a10 pf ha10 hpf) fun a20 ha20 =>
  Checked.bind (fastFiniteAddHigh_checked a20 pf ha20 hpf) fun a30 ha30 =>
  Checked.bind (fastFiniteAddHigh_checked a10 qf ha10 hqf) fun a11 ha11 =>
  Checked.bind (fastFiniteAddHigh_checked a11 qf ha11 hqf) fun a12 ha12 =>
  Checked.bind (fastFiniteAddHigh_checked a12 qf ha12 hqf) fun a13 ha13 =>
  Checked.bind (fastFiniteAddHigh_checked a30 qf ha30 hqf) fun a31 ha31 =>
  Checked.bind (fastFiniteAddHigh_checked a31 qf ha31 hqf) fun a32 ha32 =>
  Checked.bind (fastFiniteAddHigh_checked a32 qf ha32 hqf) fun a33 ha33 =>
  Checked.pure _ fun h => ⟨ha10 h, ha30 h, ha11 h, ha31 h, ha12 h, ha32 h, ha13 h, ha33 h, hpf h, hq2 h, hp2 h⟩

theorem oddGridBothHighRnsFast_safe {n : ℕ} (p q1 : MontRnsWire) (hp : ReadsMR n p) (hq : ReadsMR n q1) :
    Safe n (oddGridBothHighRnsFast p q1) (fun n r => ReadsMR n r.1.a10 ∧ ReadsMR n r.1.a30 ∧ ReadsMR n r.1.a11 ∧ ReadsMR n r.1.a31 ∧ ReadsMR n r.1.a12 ∧ ReadsMR n r.1.a32 ∧ ReadsMR n r.1.a13 ∧ ReadsMR n r.1.a33 ∧ ReadsMR n r.1.pstep ∧ ReadsMR n r.1.qdouble ∧ ReadsMR n r.2) :=
  Safe.bind (OptOther18.weierDblRnsHighRet_safe p hp) fun n2 h2 p2 hp2 =>
  Safe.bind (OptOther18.weierDblRnsHighRet_safe q1 (readsMR_mono hq (by omega))) fun n4 h4 q2 hq2 =>
  Safe.bind (fastGridFallback_safe p2 (readsMR_mono hp2 (by omega))) fun n5 h5 pf hpf =>
  Safe.bind (fastGridFallback_safe q2 (readsMR_mono hq2 (by omega))) fun n6 h6 qf hqf =>
  Safe.bind (GF2BatchTileTree.fastFiniteAddHighOrigin_safe pf (readsMR_mono hpf (by omega))) fun n7 h7 a10 ha10 =>
  Safe.bind (fastFiniteAddHigh_safe a10 pf (readsMR_mono ha10 (by omega)) (readsMR_mono hpf (by omega))) fun n8 h8 a20 ha20 =>
  Safe.bind (fastFiniteAddHigh_safe a20 pf (readsMR_mono ha20 (by omega)) (readsMR_mono hpf (by omega))) fun n9 h9 a30 ha30 =>
  Safe.bind (fastFiniteAddHigh_safe a10 qf (readsMR_mono ha10 (by omega)) (readsMR_mono hqf (by omega))) fun n10 h10 a11 ha11 =>
  Safe.bind (fastFiniteAddHigh_safe a11 qf (readsMR_mono ha11 (by omega)) (readsMR_mono hqf (by omega))) fun n11 h11 a12 ha12 =>
  Safe.bind (fastFiniteAddHigh_safe a12 qf (readsMR_mono ha12 (by omega)) (readsMR_mono hqf (by omega))) fun n12 h12 a13 ha13 =>
  Safe.bind (fastFiniteAddHigh_safe a30 qf (readsMR_mono ha30 (by omega)) (readsMR_mono hqf (by omega))) fun n13 h13 a31 ha31 =>
  Safe.bind (fastFiniteAddHigh_safe a31 qf (readsMR_mono ha31 (by omega)) (readsMR_mono hqf (by omega))) fun n14 h14 a32 ha32 =>
  Safe.bind (fastFiniteAddHigh_safe a32 qf (readsMR_mono ha32 (by omega)) (readsMR_mono hqf (by omega))) fun n15 h15 a33 ha33 =>
  Safe.pure _ fun m hm => ⟨readsMR_mono ha10 (by omega), readsMR_mono ha30 (by omega), readsMR_mono ha11 (by omega), readsMR_mono ha31 (by omega), readsMR_mono ha12 (by omega), readsMR_mono ha32 (by omega), readsMR_mono ha13 (by omega), readsMR_mono ha33 (by omega), readsMR_mono hpf (by omega), readsMR_mono hq2 (by omega), readsMR_mono hp2 (by omega)⟩
end OptOther10
