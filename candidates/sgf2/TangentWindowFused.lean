import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.ColumnCompress
import Solution.BabyJubJubScalarMulGF2.ColumnInterface
import Solution.BabyJubJubScalarMulGF2.EmitColumn
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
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
import Solution.BabyJubJubScalarMulGF2.RowSemantics
import Solution.BabyJubJubScalarMulGF2.SignedBuckets
import Solution.BabyJubJubScalarMulGF2.TangentApproxSemantics
import Solution.BabyJubJubScalarMulGF2.TangentBase
import Solution.BabyJubJubScalarMulGF2.TangentWindow
import Solution.BabyJubJubScalarMulGF2.TangentWindowBridge
import Solution.BabyJubJubScalarMulGF2.TangentWindowTailFused10
import Solution.BabyJubJubScalarMulGF2.WeierCurve
import Solution.BabyJubJubScalarMulGF2.WindowBridge
import Solution.BabyJubJubScalarMulGF2.WindowCompletion
import Solution.BabyJubJubScalarMulGF2.WindowCompress
import Solution.BabyJubJubScalarMulGF2.WordRows

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

/-! ## Tangent window with fused columns 33, 34 and 35

The emitted prefix (columns 0..6) is unchanged.  Columns 7..32 (26 columns)
are checked with the token-aware checker; the remaining nonconstant columns
33, 34 and 35 are checked together by `checkTailFused10`.  Exact cost is
`⟨1442, 1472⟩` (elaboration `1442`), saving one allocation per tangent window
compared with the previous 11-adder tail. -/

def tangentTokRestFlagsF : List Bool :=
  (List.range 25).map (fun i => Nat.testBit 4289518856646 (8 + i))

def tangentTokShapeF : List ℕ := (tangentNZColShape.drop 7).take 26

private theorem getD_checked_42_F (cols : List (List Wire)) (hlen : cols.length = 42)
    (start len i : ℕ) (hi : i < len) (hsum : start + len ≤ 42) :
    (((cols.drop start).take len).getD i []) = cols.getD (start + i) [] := by
  have h1 : i < ((cols.drop start).take len).length := by
    rw [List.length_take, List.length_drop, hlen]; omega
  rw [List.getD_eq_getElem _ _ h1]
  have h2 : start + i < cols.length := by omega
  rw [List.getD_eq_getElem _ _ h2]
  simp only [List.getElem_take, List.getElem_drop]

theorem tangentTokRestFlagsF_length : tangentTokRestFlagsF.length = 25 := by
  simp [tangentTokRestFlagsF]

theorem tangentTokRestFlagsF_getD (i : ℕ) (hi : i < 25) :
    tangentTokRestFlagsF.getD i false = Nat.testBit 4289518856646 (8 + i) := by
  unfold tangentTokRestFlagsF
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

theorem tangentTokFlagsLastOneF (a b x k : List Wire) (h : ℕ) :
    TokFlagsLastOne (((signedWindowBuckets (tangentPositive a b x k h 42)
      (tangentNegative a b x k h 42) tangentBiasNZBuckets).drop 7).take 26)
      (true :: tangentTokRestFlagsF) := by
  intro i hi hfi
  have hi26 : i < 26 := by
    have := hi
    rw [List.length_cons, tangentTokRestFlagsF_length] at this
    omega
  let cols := signedWindowBuckets (tangentPositive a b x k h 42)
    (tangentNegative a b x k h 42) tangentBiasNZBuckets
  have hlen : cols.length = 42 := tangentNZ_bucket_length a b x k h
  have hget : (((cols.drop 7).take 26).getD i []) = cols.getD (7 + i) [] := by
    exact getD_checked_42_F cols hlen 7 26 i hi26 (by omega)
  change (((cols.drop 7).take 26).getD i []).dropLast ++ [(1 : Wire)] =
    ((cols.drop 7).take 26).getD i []
  rw [hget]
  cases i with
  | zero =>
      have hbit : Nat.testBit 4289518856646 7 = true := by decide
      exact tangentNZ_col_last_one a b x k h 7 (by omega)
        (tangentBiasNZ_getD_of_testBit 7 (by omega) hbit)
  | succ j =>
      have hj : j < 25 := by omega
      have hflag : tangentTokRestFlagsF.getD j false = true := by simpa using hfi
      have hbit : Nat.testBit 4289518856646 (8 + j) = true := by
        rw [← tangentTokRestFlagsF_getD j hj]; exact hflag
      have hidx : 7 + (j + 1) = 8 + j := by omega
      rw [hidx]
      exact tangentNZ_col_last_one a b x k h (8 + j) (by omega)
        (tangentBiasNZ_getD_of_testBit (8 + j) (by omega) hbit)

theorem tangentChecked_consF (a b x k : List Wire) (h : ℕ) :
    let cs := ((signedWindowBuckets (tangentPositive a b x k h 42)
      (tangentNegative a b x k h 42) tangentBiasNZBuckets).drop 7).take 26
    ∃ col rest, cs = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧
      TokFlagsLastOne rest tangentTokRestFlagsF ∧ rest.length = 25 := by
  intro cs
  have hcolslen : (signedWindowBuckets (tangentPositive a b x k h 42)
      (tangentNegative a b x k h 42) tangentBiasNZBuckets).length = 42 :=
    tangentNZ_bucket_length a b x k h
  have hcslen : cs.length = 26 := by
    dsimp only [cs]; rw [List.length_take, List.length_drop, hcolslen]; omega
  have hfull : TokFlagsLastOne cs (true :: tangentTokRestFlagsF) := by
    dsimp only [cs]; exact tangentTokFlagsLastOneF a b x k h
  cases hcs : cs with
  | nil => rw [hcs] at hcslen; simp at hcslen
  | cons col rest =>
      rw [hcs] at hcslen hfull
      have hrestlen : rest.length = 25 := by
        simp only [List.length_cons] at hcslen; omega
      have hcol : col.dropLast ++ [(1 : Wire)] = col := by
        have := hfull 0 (by simp) (by simp)
        simpa using this
      have hflags : TokFlagsLastOne rest tangentTokRestFlagsF := by
        intro i hi hfi
        have hfi' : (true :: tangentTokRestFlagsF).getD (i + 1) false = true := by
          simpa using hfi
        have := hfull (i + 1) (by simp [hi]) hfi'
        simpa using this
      exact ⟨col, rest, rfl, hcol, hflags, hrestlen⟩

theorem tangentTokCostNumericF :
    checkWindowTokCount tangentTokShapeF (true :: tangentTokRestFlagsF) 71 = ⟨989, 1015⟩ := by
  decide +kernel

theorem tangentTokElabNumericF :
    checkWindowTokElab tangentTokShapeF (true :: tangentTokRestFlagsF) 71 = 989 := by
  decide +kernel

theorem tangentTokCarryNumericF :
    checkWindowTokCarryLen tangentTokShapeF (true :: tangentTokRestFlagsF) 71 = 10 := by
  decide +kernel


theorem tangentNZ_tail_after26 (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets
    (cols.drop 7).drop 26 = (cols.getD 33 []) :: (cols.getD 34 []) ::
      ((cols.getD 35 []) :: ([] : List Wire) :: List.replicate 5 [(1:Wire)]) := by
  intro cols
  have hlen : cols.length = 42 := tangentNZ_bucket_length a b x k 34
  have htail28 := tangentNZ_tail_after28 a b x k ha hb hx hk
  dsimp only at htail28
  have hlt26 : 26 < (cols.drop 7).length := by simp [List.length_drop, hlen]
  have hdrop26 : (cols.drop 7).drop 26 =
      (cols.drop 7)[26]'hlt26 :: (cols.drop 7).drop 27 :=
    List.drop_eq_getElem_cons hlt26
  rw [hdrop26]
  have hget33 : (cols.drop 7)[26]'hlt26 = cols.getD 33 [] := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
    simp
  rw [hget33]
  have hlt27 : 27 < (cols.drop 7).length := by simp [List.length_drop, hlen]
  have hdrop27 : (cols.drop 7).drop 27 =
      (cols.drop 7)[27]'hlt27 :: (cols.drop 7).drop 28 :=
    List.drop_eq_getElem_cons hlt27
  rw [hdrop27]
  have hget34 : (cols.drop 7)[27]'hlt27 = cols.getD 34 [] := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
    simp
  rw [hget34]
  rw [htail28]


def emitWindowOneF (cols : List (List Wire)) : Circuit K (List Wire × List Wire) := do
  let out ← tangentEmitNZ cols
  let carry ← checkWindowTok ((cols.drop 7).take 26) (true :: tangentTokRestFlagsF) out.2
  let tail ← checkTailFused10 (cols.getD 33 []) (cols.getD 34 []) (cols.getD 35 []) carry
  pure (out.1, tail)

def tangentWindowNZ1F (a b x k : List Wire) (h : ℕ) : Circuit K (List Wire × List Wire) :=
  emitWindowOneF (signedWindowBuckets (tangentPositive a b x k h 42)
    (tangentNegative a b x k h 42) tangentBiasNZBuckets)

theorem tangentWindowNZ1F_cost (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    CostIs (tangentWindowNZ1F a b x k 34)
      (emittedBucketCountOne
          ((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).map List.length)
          tangentFlags 0 +
        checkWindowTokCount
          ((((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).take 26).map List.length)
          (true :: tangentTokRestFlagsF)
          (emittedFinalCarryOne
            ((signedWindowBuckets (tangentPositive a b x k 34 42)
              (tangentNegative a b x k 34 42) tangentBiasNZBuckets).map List.length)
            tangentFlags 0) + ⟨10, 14⟩) := by
  unfold tangentWindowNZ1F emitWindowOneF tangentEmitNZ
  intro n
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
    emitBucketsOne_cost _ tangentFlags [] n]
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append]
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
    checkTailFused10_cost _ _ _ _]
  let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) tangentBiasNZBuckets
  have hshape : cols.map List.length = tangentNZColShape := by
    dsimp only [cols]
    exact tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
  have houtlen : ((emitBucketsOne cols tangentFlags []).output n).2.length = 71 := by
    rw [emitBucketsOne_carry_length, hshape]
    exact tangentEmitCarryNumeric
  have hcons := tangentChecked_consF a b x k 34
  dsimp only at hcons
  rcases hcons with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hcs' : ((cols.drop 7).take 26) = col :: rest := by simpa [cols] using hcs
  have hmapTok : (col.length :: rest.map List.length) = tangentTokShapeF := by
    have hmap : (((cols.drop 7).take 26).map List.length) = tangentTokShapeF := by
      dsimp only [tangentTokShapeF]
      rw [← hshape, List.map_take, List.map_drop]
    rw [hcs'] at hmap
    simpa [List.map_cons] using hmap
  have hrestlen' : tangentTokRestFlagsF.length = rest.length := by
    rw [tangentTokRestFlagsF_length, hrestlen]
  have hcarryNum : emittedFinalCarryOne (List.map List.length cols) tangentFlags 0 = 71 := by
    rw [hshape]; exact tangentEmitCarryNumeric
  have htokcost := checkWindowTok_cost col rest tangentTokRestFlagsF
    ((emitBucketsOne cols tangentFlags []).output n).2 hrestlen' hcol hflagsTok
    (n + (emitBucketsOne cols tangentFlags []).localLength n)
  rw [hcs']
  rw [htokcost]
  simp only [Circuit.pure_operations_eq, operationCount, Count.add_zero, Count.add_assoc,
    emitBucketsOne_carry_length, List.length_nil]
  simp only [List.map_cons]
  rw [hcarryNum, hmapTok]

private theorem plainOps_bind_F {α β : Type} {c : Circuit K α} {f : α → Circuit K β} {n : ℕ}
    (hc : PlainOps (c.operations n))
    (hf : PlainOps ((f (c.output n)).operations (n + c.localLength n))) :
    PlainOps ((c >>= f).operations n) := by
  rw [Circuit.bind_operations_eq, plainOps_append]
  exact ⟨hc, hf⟩

theorem tangentWindowNZ1F_elab (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    ElabSpec (tangentWindowNZ1F a b x k 34)
      (emittedBucketElabOne
          ((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).map List.length)
          tangentFlags 0 +
        checkWindowTokElab
          ((((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).take 26).map List.length)
          (true :: tangentTokRestFlagsF)
          (emittedFinalCarryOne
            ((signedWindowBuckets (tangentPositive a b x k 34 42)
              (tangentNegative a b x k 34 42) tangentBiasNZBuckets).map List.length)
            tangentFlags 0) + 10) := by
  unfold tangentWindowNZ1F emitWindowOneF tangentEmitNZ
  let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) tangentBiasNZBuckets
  have hshape : cols.map List.length = tangentNZColShape := by
    dsimp only [cols]
    exact tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
  have hcons := tangentChecked_consF a b x k 34
  dsimp only at hcons
  rcases hcons with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hcs' : ((cols.drop 7).take 26) = col :: rest := by simpa [cols] using hcs
  have hmapTok : (col.length :: rest.map List.length) = tangentTokShapeF := by
    have hmap : (((cols.drop 7).take 26).map List.length) = tangentTokShapeF := by
      dsimp only [tangentTokShapeF]
      rw [← hshape, List.map_take, List.map_drop]
    rw [hcs'] at hmap
    simpa [List.map_cons] using hmap
  have hrestlen' : tangentTokRestFlagsF.length = rest.length := by
    rw [tangentTokRestFlagsF_length, hrestlen]
  have hcarryNum : emittedFinalCarryOne (List.map List.length cols) tangentFlags 0 = 71 := by
    rw [hshape]; exact tangentEmitCarryNumeric
  have houtlen : ∀ n, (((emitBucketsOne cols tangentFlags []).output n).2).length = 71 := by
    intro n
    rw [emitBucketsOne_carry_length, hshape]
    exact tangentEmitCarryNumeric
  refine ElabSpec.eq (ElabSpec.bind_pair_len
    (β := List Wire × List Wire)
    (l1 := emittedBucketElabOne (List.map List.length cols) tangentFlags 0)
    (L := 71)
    (l2 := checkWindowTokElab (col.length :: rest.map List.length) (true :: tangentTokRestFlagsF) 71 + 10)
    (c := emitBucketsOne cols tangentFlags [])
    (f := fun out => do
      let carry ← checkWindowTok ((cols.drop 7).take 26) (true :: tangentTokRestFlagsF) out.2
      let tail ← checkTailFused10 (cols.getD 33 []) (cols.getD 34 []) (cols.getD 35 []) carry
      pure (out.1, tail))
    (emitBucketsOne_elab cols tangentFlags []) houtlen ?_) ?_
  · intro out hout
    rw [hcs']
    have hcw := checkWindowTok_elab col rest tangentTokRestFlagsF out.2 hrestlen' hcol hflagsTok
    have hcw' : ElabSpec (checkWindowTok (col :: rest) (true :: tangentTokRestFlagsF) out.2)
        (checkWindowTokElab (col.length :: rest.map List.length) (true :: tangentTokRestFlagsF) 71) := by
      refine ElabSpec.eq hcw ?_
      rw [hout]
    have hrest := ElabSpec.bind hcw'
      (fun carry => ElabSpec.bind (checkTailFused10_elab (cols.getD 33 []) (cols.getD 34 []) (cols.getD 35 []) carry)
        fun tail => ElabSpec.pure (out.1, tail))
    refine ElabSpec.eq hrest ?_
    simp
  · dsimp only [cols] at *
    rw [hcs']
    simp [hcarryNum, hmapTok]
    omega

theorem emitWindowOneF_carry_length (cols : List (List Wire)) (n : ℕ) :
    ((emitWindowOneF cols).output n).2.length = 1 := by
  unfold emitWindowOneF tangentEmitNZ
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]
  rw [checkTailFused10_output]
  simp

theorem tangentWindowNZ1F_carry_length (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) (n : ℕ) :
    ((tangentWindowNZ1F a b x k 34).output n).2.length = 1 := by
  unfold tangentWindowNZ1F
  exact emitWindowOneF_carry_length _ n

theorem emitWindowOneF_checked {aff : Prop} (cols : List (List Wire))
    (hc : aff → AffineBuckets cols) :
    Checked aff (emitWindowOneF cols) (fun out => AffineList out.1 ∧ AffineList out.2) := by
  unfold emitWindowOneF tangentEmitNZ
  refine Checked.bind (emitBucketsOne_checked cols tangentFlags []
    hc (fun _ => by simp [AffineList])) fun out hout => ?_
  refine Checked.bind (checkWindowTok_checked ((cols.drop 7).take 26) (true :: tangentTokRestFlagsF) out.2
    (fun h => by
      intro x hx
      exact hc h x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    (fun h => (hout h).2)) fun carry hcarry => ?_
  have hcolAff (h : aff) (i : ℕ) : AffineList (cols.getD i []) := by
    intro x hx
    by_cases hi : i < cols.length
    · rw [List.getD_eq_getElem _ _ hi] at hx
      exact (hc h (cols[i]'hi) (List.getElem_mem hi)) x hx
    · rw [List.getD_eq_default _ _ (by omega)] at hx
      cases hx
  refine Checked.bind (checkTailFused10_checked (cols.getD 33 []) (cols.getD 34 [])
    (cols.getD 35 []) carry (fun h => hcolAff h 33) (fun h => hcolAff h 34)
    (fun h => hcolAff h 35) hcarry)
    fun tail htail => ?_
  exact Checked.pure _ (fun h => ⟨(hout h).1, htail h⟩)

theorem emitWindowOneF_safe {n : ℕ} (cols : List (List Wire))
    (hc : ReadsBuckets n cols) :
    Safe n (emitWindowOneF cols) (fun k out => ReadsList k out.1 ∧ ReadsList k out.2) := by
  unfold emitWindowOneF tangentEmitNZ
  refine Safe.bind (emitBucketsOne_safe cols tangentFlags [] hc (by simp [ReadsList])) fun k hk out hout => ?_
  refine Safe.bind (checkWindowTok_safe ((cols.drop 7).take 26) (true :: tangentTokRestFlagsF) out.2
    (readsBuckets_mono (fun x hx => hc x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) hk) hout.2)
    fun k' hk' carry hcarry => ?_
  have hcolReads (i : ℕ) : ReadsList n (cols.getD i []) := by
    intro x hx
    by_cases hi : i < cols.length
    · rw [List.getD_eq_getElem _ _ hi] at hx
      exact hc (cols[i]'hi) (List.getElem_mem hi) x hx
    · rw [List.getD_eq_default _ _ (by omega)] at hx
      cases hx
  refine Safe.bind (checkTailFused10_safe (cols.getD 33 []) (cols.getD 34 [])
    (cols.getD 35 []) carry
    (readsList_mono (hcolReads 33) (le_trans hk hk'))
    (readsList_mono (hcolReads 34) (le_trans hk hk'))
    (readsList_mono (hcolReads 35) (le_trans hk hk'))
    hcarry) fun k'' hk'' tail htail => ?_
  exact Safe.pure _ (fun k3 hk3 =>
    ⟨readsList_mono hout.1 (le_trans (le_trans hk' hk'') hk3),
     readsList_mono htail hk3⟩)


private theorem bucketValue_suffixF (env : Environment K) (c33 c34 c35 : List Wire) :
    bucketValue env (c33 :: c34 :: c35 :: ([] : List Wire) ::
      List.replicate 5 [(1 : Wire)]) =
      wireSum env c33 + 2 * wireSum env c34 + 4 * wireSum env c35 + 496 := by
  have hrep : bucketValue env (List.replicate 5 [(1 : Wire)]) = 31 := by
    have := bucketValue_replicate_one env 5
    norm_num at this ⊢
    exact this
  simp only [bucketValue, hrep, wireSum, List.map_nil, List.sum_nil, Nat.add_zero]
  ring

private theorem tangentBias33 : Nat.testBit 4289518856646 33 = true := by decide
private theorem tangentBias34 : Nat.testBit 4289518856646 34 = true := by decide

private theorem tangentSuffixF_props (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets
    (cols.getD 33 []).length = 7 ∧ (cols.getD 34 []).length = 3 ∧
    (cols.getD 35 []).length = 1 ∧
    TokenEnd (cols.getD 33 []) ∧ TokenEnd (cols.getD 34 []) := by
  intro cols
  have hlen : cols.length = 42 := tangentNZ_bucket_length a b x k 34
  have hshape : cols.map List.length = tangentNZColShape := by
    dsimp only [cols]
    exact tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
  have h33 : (cols.getD 33 []).length = 7 := by
    rw [getD_length_of_shape cols tangentNZColShape hshape 33 (by rw [hlen]; omega)]
    decide
  have h34 : (cols.getD 34 []).length = 3 := by
    rw [getD_length_of_shape cols tangentNZColShape hshape 34 (by rw [hlen]; omega)]
    decide
  have h35 : (cols.getD 35 []).length = 1 := by
    rw [getD_length_of_shape cols tangentNZColShape hshape 35 (by rw [hlen]; omega)]
    decide
  have ht33 : TokenEnd (cols.getD 33 []) := by
    dsimp only [TokenEnd]
    exact tangentNZ_col_last_one a b x k 34 33 (by omega)
      (tangentBiasNZ_getD_of_testBit 33 (by omega) tangentBias33)
  have ht34 : TokenEnd (cols.getD 34 []) := by
    dsimp only [TokenEnd]
    exact tangentNZ_col_last_one a b x k 34 34 (by omega)
      (tangentBiasNZ_getD_of_testBit 34 (by omega) tangentBias34)
  exact ⟨h33, h34, h35, ht33, ht34⟩

theorem emitWindowOneF_sound (env : Environment K) (cols : List (List Wire))
    (hlen : 7 ≤ cols.length) (hflags : FlagsLastOne cols tangentFlags)
    (hshape : cols.map List.length = tangentNZColShape)
    (htail : (cols.drop 7).drop 26 = (cols.getD 33 []) :: (cols.getD 34 []) ::
      ((cols.getD 35 []) :: ([] : List Wire) :: List.replicate 5 [(1:Wire)]))
    (hprops : (cols.getD 33 []).length = 7 ∧ (cols.getD 34 []).length = 3 ∧
      (cols.getD 35 []).length = 1 ∧ TokenEnd (cols.getD 33 []) ∧
      TokenEnd (cols.getD 34 []))
    (hchecked : ∃ col rest, ((cols.drop 7).take 26) = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧ TokFlagsLastOne rest tangentTokRestFlagsF ∧
      rest.length = 25) :
    soundJudge env (emitWindowOneF cols) (fun out =>
      bucketValue env cols = lowValue env out.1 + 2^cols.length * wireSum env out.2 ∧
      out.1.length = (cols.take 7).length ∧ out.2 = [(1:Wire)]) := by
  unfold emitWindowOneF tangentEmitNZ
  refine soundJudge.bind (emitBucketsOne_sound_len env cols tangentFlags [] hlen hflags) fun out0 h0 => ?_
  have hout0len : out0.2.length = 71 := by
    have := h0.2.2
    rw [hshape] at this
    simpa [tangentEmitCarryNumeric] using this
  rcases hchecked with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hrestlen' : tangentTokRestFlagsF.length = rest.length := by
    rw [tangentTokRestFlagsF_length, hrestlen]
  have hmapTok : (col.length :: rest.map List.length) = tangentTokShapeF := by
    have hmap : (((cols.drop 7).take 26).map List.length) = tangentTokShapeF := by
      dsimp only [tangentTokShapeF]
      rw [← hshape, List.map_take, List.map_drop]
    rw [hcs] at hmap
    simpa [List.map_cons] using hmap
  have hcarryLenL : checkWindowTokCarryLen (col.length :: rest.map List.length)
      (true :: tangentTokRestFlagsF) out0.2.length = 10 := by
    rw [hout0len, hmapTok]
    exact tangentTokCarryNumericF
  have hcolslen : cols.length = 42 := by
    have := congrArg List.length hshape
    simp only [List.length_map] at this
    rw [this]; decide
  rcases hprops with ⟨h33len, h34len, h35len, ht33, ht34⟩
  rw [hcs]
  refine soundJudge.bind (checkWindowTok_sound_len env col rest tangentTokRestFlagsF out0.2
    hrestlen' hcol hflagsTok 10 hcarryLenL) fun carry hcarry => ?_
  refine soundJudge.bind (checkTailFused10_sound env (cols.getD 33 []) (cols.getD 34 [])
    (cols.getD 35 []) carry h33len h34len h35len hcarry.2.2 ht33 ht34 hcarry.2.1)
    fun tail htail' => ?_
  refine soundJudge.pure (out0.1, tail) ?_
  dsimp only
  have hzero : wireSum env [] = 0 := by simp [wireSum]
  have h0' := h0.1
  rw [hzero, Nat.zero_add] at h0'
  have htflen : tangentFlags.length = 7 := rfl
  rw [htflen] at h0'
  have htakeLen : (cols.take 7).length = 7 := by rw [List.length_take]; omega
  have hdrop_len : (cols.drop 7).length = 35 := by simp [List.length_drop, hcolslen]
  have htake26len : ((cols.drop 7).take 26).length = 26 := by
    simp [List.length_take, hdrop_len]
  have htake_drop : (cols.drop 7).take 26 ++ (cols.drop 7).drop 26 = cols.drop 7 :=
    List.take_append_drop 26 _
  have htailval : bucketValue env ((cols.drop 7).drop 26) =
      wireSum env (cols.getD 33 []) + 2 * wireSum env (cols.getD 34 []) +
        4 * wireSum env (cols.getD 35 []) + 496 := by
    rw [htail]
    exact bucketValue_suffixF env _ _ _
  have htail_sum : wireSum env out0.2 + bucketValue env (cols.drop 7) = 2^35 := by
    have hbapp := bucketValue_append env ((cols.drop 7).take 26) ((cols.drop 7).drop 26)
    rw [← htake_drop, hbapp, ← Nat.add_assoc]
    have hprefrel := hcarry.1
    rw [← hcs, hrestlen] at hprefrel
    rw [hprefrel, htake26len, htailval, ← Nat.mul_add]
    have hgrp : wireSum env carry + (wireSum env (cols.getD 33 []) +
        2 * wireSum env (cols.getD 34 []) + 4 * wireSum env (cols.getD 35 []) + 496) =
        (wireSum env carry + wireSum env (cols.getD 33 []) +
          2 * wireSum env (cols.getD 34 []) + 4 * wireSum env (cols.getD 35 [])) + 496 := by
      omega
    rw [hgrp, htail'.2]
    norm_num
  constructor
  · calc bucketValue env cols
        = bucketValue env (cols.take 7) + 2^(cols.take 7).length * bucketValue env (cols.drop 7) :=
            bucketValue_take_drop env cols 7
      _ = (lowValue env out0.1 + 2^7 * wireSum env out0.2) +
            2^7 * bucketValue env (cols.drop 7) := by rw [h0', htakeLen]
      _ = lowValue env out0.1 + 2^7 * (wireSum env out0.2 + bucketValue env (cols.drop 7)) := by ring
      _ = lowValue env out0.1 + 2^7 * 2^35 := by rw [htail_sum]
      _ = lowValue env out0.1 + 2^cols.length * wireSum env tail := by
            rw [hcolslen, htail'.1, wireSum_oneWire]
            norm_num
  · exact ⟨by rw [h0.2.1, htakeLen]; rfl, htail'.1⟩

theorem emitWindowOneF_complete (env : ProverEnvironment K) (cols : List (List Wire))
    (hlen : 7 ≤ cols.length) (hflags : FlagsLastOne cols tangentFlags)
    (hshape : cols.map List.length = tangentNZColShape)
    (htail : (cols.drop 7).drop 26 = (cols.getD 33 []) :: (cols.getD 34 []) ::
      ((cols.getD 35 []) :: ([] : List Wire) :: List.replicate 5 [(1:Wire)]))
    (hprops : (cols.getD 33 []).length = 7 ∧ (cols.getD 34 []).length = 3 ∧
      (cols.getD 35 []).length = 1 ∧ TokenEnd (cols.getD 33 []) ∧
      TokenEnd (cols.getD 34 []))
    (hchecked : ∃ col rest, ((cols.drop 7).take 26) = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧ TokFlagsLastOne rest tangentTokRestFlagsF ∧
      rest.length = 25)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] + bucketValue env.toEnvironment (cols.take 7) =
        lowValue env.toEnvironment low + 2^(cols.take 7).length * wireSum env.toEnvironment carry →
      low.length = (cols.take 7).length →
      2^(cols.drop 7).length ∣
        wireSum env.toEnvironment carry + bucketValue env.toEnvironment (cols.drop 7)) :
    completeJudge env (emitWindowOneF cols) (fun out =>
      bucketValue env.toEnvironment cols =
        lowValue env.toEnvironment out.1 + 2^cols.length * wireSum env.toEnvironment out.2 ∧
      out.1.length = (cols.take 7).length ∧ out.2 = [(1:Wire)]) := by
  unfold emitWindowOneF tangentEmitNZ
  refine completeJudge.bind (emitBucketsOne_complete_len env cols tangentFlags [] hlen hflags) fun out0 h0 => ?_
  have hout0len : out0.2.length = 71 := by
    have := h0.2.2
    rw [hshape] at this
    simpa [tangentEmitCarryNumeric] using this
  rcases hchecked with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hrestlen' : tangentTokRestFlagsF.length = rest.length := by
    rw [tangentTokRestFlagsF_length, hrestlen]
  have hmapTok : (col.length :: rest.map List.length) = tangentTokShapeF := by
    have hmap : (((cols.drop 7).take 26).map List.length) = tangentTokShapeF := by
      dsimp only [tangentTokShapeF]
      rw [← hshape, List.map_take, List.map_drop]
    rw [hcs] at hmap
    simpa [List.map_cons] using hmap
  have hcarryLenL : checkWindowTokCarryLen (col.length :: rest.map List.length)
      (true :: tangentTokRestFlagsF) out0.2.length = 10 := by
    rw [hout0len, hmapTok]
    exact tangentTokCarryNumericF
  have htakeLen : (cols.take 7).length = 7 := by rw [List.length_take]; omega
  have hcolslen : cols.length = 42 := by
    have := congrArg List.length hshape
    simp only [List.length_map] at this
    rw [this]; decide
  have hzero : wireSum env.toEnvironment [] = 0 := by simp [wireSum]
  have htflen : tangentFlags.length = 7 := rfl
  have hdrop_len : (cols.drop 7).length = 35 := by simp [List.length_drop, hcolslen]
  have htake26len : ((cols.drop 7).take 26).length = 26 := by
    simp [List.length_take, hdrop_len]
  rcases hprops with ⟨h33len, h34len, h35len, ht33, ht34⟩
  have htailval : bucketValue env.toEnvironment ((cols.drop 7).drop 26) =
      wireSum env.toEnvironment (cols.getD 33 []) +
        2 * wireSum env.toEnvironment (cols.getD 34 []) +
        4 * wireSum env.toEnvironment (cols.getD 35 []) + 496 := by
    rw [htail]
    exact bucketValue_suffixF env.toEnvironment _ _ _
  have h01 := h0.1
  rw [hzero, Nat.zero_add, htflen] at h01
  have hdiv_full : 2^35 ∣ wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment (cols.drop 7) := by
    have hd := hdiv out0.1 out0.2 (by simpa [hzero, htakeLen] using h01)
      (by rw [h0.2.1, htflen, htakeLen])
    simpa [hdrop_len] using hd
  have htake_drop : (cols.drop 7).take 26 ++ (cols.drop 7).drop 26 = cols.drop 7 :=
    List.take_append_drop 26 _
  have hdecomp : wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 7) =
      (wireSum env.toEnvironment out0.2 +
        bucketValue env.toEnvironment ((cols.drop 7).take 26)) +
          2^26 * bucketValue env.toEnvironment ((cols.drop 7).drop 26) := by
    calc wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 7)
        = wireSum env.toEnvironment out0.2 +
            bucketValue env.toEnvironment ((cols.drop 7).take 26 ++ (cols.drop 7).drop 26) := by
            rw [htake_drop]
      _ = wireSum env.toEnvironment out0.2 +
            (bucketValue env.toEnvironment ((cols.drop 7).take 26) +
              2^((cols.drop 7).take 26).length *
                bucketValue env.toEnvironment ((cols.drop 7).drop 26)) := by
            rw [bucketValue_append]
      _ = (wireSum env.toEnvironment out0.2 +
            bucketValue env.toEnvironment ((cols.drop 7).take 26)) +
          2^26 * bucketValue env.toEnvironment ((cols.drop 7).drop 26) := by
            rw [htake26len]; ring
  obtain ⟨q, hq⟩ := hdiv_full
  have hdiv_prefix : 2^26 ∣ wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment ((cols.drop 7).take 26) := by
    rw [hdecomp] at hq
    have h35 : (2:ℕ)^35 = 2^26 * 512 := by decide
    have hq' : (wireSum env.toEnvironment out0.2 +
        bucketValue env.toEnvironment ((cols.drop 7).take 26)) +
          2^26 * bucketValue env.toEnvironment ((cols.drop 7).drop 26) =
        2^26 * (512 * q) := by
      rw [hq, h35]; ring
    have hle : 2^26 * bucketValue env.toEnvironment ((cols.drop 7).drop 26) ≤
        2^26 * (512 * q) := by omega
    have hqge : bucketValue env.toEnvironment ((cols.drop 7).drop 26) ≤ 512 * q :=
      Nat.le_of_mul_le_mul_left hle (by positivity)
    use 512 * q - bucketValue env.toEnvironment ((cols.drop 7).drop 26)
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdiv_prefix' : 2^((cols.drop 7).take 26).length ∣ wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment ((cols.drop 7).take 26) := by
    simpa [htake26len] using hdiv_prefix
  have hdivTok : 2^(rest.length + 1) ∣
      wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (col :: rest) := by
    have h := hdiv_prefix'
    rw [htake26len, hcs] at h
    have hlen26 : rest.length + 1 = 26 := by omega
    rw [hlen26]
    exact h
  rw [hcs]
  refine completeJudge.bind (checkWindowTok_complete_len env col rest tangentTokRestFlagsF out0.2
    hrestlen' hcol hflagsTok 10 hcarryLenL hdivTok) fun carry hcarry => ?_
  have hcarryrel : wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment ((cols.drop 7).take 26) =
        2^26 * wireSum env.toEnvironment carry := by
    have h := hcarry.1
    rw [← hcs, hrestlen] at h
    simpa using h
  have hdecomp' : wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 7) =
      2^26 * (wireSum env.toEnvironment carry +
        bucketValue env.toEnvironment ((cols.drop 7).drop 26)) := by
    rw [hdecomp, hcarryrel]; ring
  have hq' : 2^26 * (wireSum env.toEnvironment carry +
      bucketValue env.toEnvironment ((cols.drop 7).drop 26)) = 2^26 * (512 * q) := by
    rw [← hdecomp', hq]
    have h35 : (2:ℕ)^35 = 2^26 * 512 := by decide
    rw [h35]; ring
  have hsumS : wireSum env.toEnvironment carry +
      bucketValue env.toEnvironment ((cols.drop 7).drop 26) = 512 * q :=
    Nat.eq_of_mul_eq_mul_left (by positivity) hq'
  have hcarry_le : wireSum env.toEnvironment carry ≤ 10 := by
    have := wireSum_le_length env.toEnvironment carry
    rw [hcarry.2.2] at this
    exact this
  have h33_le : wireSum env.toEnvironment (cols.getD 33 []) ≤ 7 := by
    have := wireSum_le_length env.toEnvironment (cols.getD 33 [])
    rw [h33len] at this; exact this
  have h34_le : wireSum env.toEnvironment (cols.getD 34 []) ≤ 3 := by
    have := wireSum_le_length env.toEnvironment (cols.getD 34 [])
    rw [h34len] at this; exact this
  have h35_le : wireSum env.toEnvironment (cols.getD 35 []) ≤ 1 := by
    have := wireSum_le_length env.toEnvironment (cols.getD 35 [])
    rw [h35len] at this; exact this
  have hsum16 : wireSum env.toEnvironment carry + wireSum env.toEnvironment (cols.getD 33 []) +
      2 * wireSum env.toEnvironment (cols.getD 34 []) +
      4 * wireSum env.toEnvironment (cols.getD 35 []) = 16 := by
    rw [htailval] at hsumS
    omega
  refine completeJudge.bind (checkTailFused10_complete env (cols.getD 33 []) (cols.getD 34 [])
    (cols.getD 35 []) carry h33len h34len h35len hcarry.2.2 ht33 ht34 hcarry.2.1 hsum16)
    fun tail htail' => ?_
  refine completeJudge.pure (out0.1, tail) ?_
  dsimp only
  have h0' := h0.1
  rw [hzero, Nat.zero_add, htflen] at h0'
  have htail_sum : wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment (cols.drop 7) = 2^35 := by
    rw [hdecomp', htailval]
    have hgrp : wireSum env.toEnvironment carry + (wireSum env.toEnvironment (cols.getD 33 []) +
        2 * wireSum env.toEnvironment (cols.getD 34 []) +
        4 * wireSum env.toEnvironment (cols.getD 35 []) + 496) =
        (wireSum env.toEnvironment carry + wireSum env.toEnvironment (cols.getD 33 []) +
          2 * wireSum env.toEnvironment (cols.getD 34 []) +
          4 * wireSum env.toEnvironment (cols.getD 35 [])) + 496 := by omega
    rw [hgrp, hsum16]
    norm_num
  constructor
  · calc bucketValue env.toEnvironment cols
        = bucketValue env.toEnvironment (cols.take 7) +
            2^(cols.take 7).length * bucketValue env.toEnvironment (cols.drop 7) :=
            bucketValue_take_drop env.toEnvironment cols 7
      _ = (lowValue env.toEnvironment out0.1 + 2^7 * wireSum env.toEnvironment out0.2) +
            2^7 * bucketValue env.toEnvironment (cols.drop 7) := by rw [h0', htakeLen]
      _ = lowValue env.toEnvironment out0.1 +
            2^7 * (wireSum env.toEnvironment out0.2 +
              bucketValue env.toEnvironment (cols.drop 7)) := by ring
      _ = lowValue env.toEnvironment out0.1 + 2^7 * 2^35 := by rw [htail_sum]
      _ = lowValue env.toEnvironment out0.1 +
            2^cols.length * wireSum env.toEnvironment tail := by
            rw [hcolslen, htail', wireSum_oneWire]
            norm_num
  · exact ⟨by rw [h0.2.1, htakeLen]; rfl, htail'⟩

theorem tangentWindowNZ1F_checked {aff : Prop} (a b x k : List Wire) (h : ℕ)
    (ha : aff → AffineList a) (hb : aff → AffineList b)
    (hx : aff → AffineList x) (hk : aff → AffineList k) :
    Checked aff (tangentWindowNZ1F a b x k h) (fun out => AffineList out.1 ∧ AffineList out.2) := by
  unfold tangentWindowNZ1F
  refine emitWindowOneF_checked _ fun h' => ?_
  exact affineBuckets_mergeBuckets
    (affineBuckets_mergeBuckets
      (affineBuckets_tangentPositive a b x k h 42 (ha h') (hb h') (hx h') (hk h'))
      (affineBuckets_complementBuckets
        (affineBuckets_tangentNegative a b x k h 42 (ha h') (hb h') (hx h') (hk h'))))
    affineBuckets_tangentBiasNZ

theorem tangentWindowNZ1F_safe {n : ℕ} (a b x k : List Wire) (h : ℕ)
    (ha : ReadsList n a) (hb : ReadsList n b) (hx : ReadsList n x) (hk : ReadsList n k) :
    Safe n (tangentWindowNZ1F a b x k h) (fun m out => ReadsList m out.1 ∧ ReadsList m out.2) := by
  unfold tangentWindowNZ1F
  refine emitWindowOneF_safe _ ?_
  exact readsBuckets_mergeBuckets
    (readsBuckets_mergeBuckets
      (readsBuckets_tangentPositive a b x k h 42 ha hb hx hk)
      (readsBuckets_complementBuckets
        (readsBuckets_tangentNegative a b x k h 42 ha hb hx hk)))
    readsBuckets_tangentBiasNZ

theorem tangentWindowNZ1F_sound (env : Environment K) (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    soundJudge env (tangentWindowNZ1F a b x k 34) (fun out =>
      bucketValue env (signedWindowBuckets (tangentPositive a b x k 34 42)
          (tangentNegative a b x k 34 42) tangentBiasNZBuckets) =
        lowValue env out.1 +
          2^(signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).length * wireSum env out.2 ∧
      out.1.length = ((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).length ∧
      out.2 = [(1:Wire)]) := by
  unfold tangentWindowNZ1F
  have hprops := tangentSuffixF_props a b x k ha hb hx hk
  exact emitWindowOneF_sound env _ (by rw [tangentNZ_bucket_length]; omega)
    (tangentNZ_flagsLastOne a b x k 34)
    (tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias]))
    (tangentNZ_tail_after26 a b x k ha hb hx hk)
    hprops
    (tangentChecked_consF a b x k 34)

theorem tangentWindowNZ1F_complete (env : ProverEnvironment K) (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] +
        bucketValue env.toEnvironment ((signedWindowBuckets (tangentPositive a b x k 34 42)
          (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7) =
        lowValue env.toEnvironment low +
          2^((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).length *
            wireSum env.toEnvironment carry →
      low.length = ((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).length →
      2^((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).length ∣
        wireSum env.toEnvironment carry +
          bucketValue env.toEnvironment ((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7)) :
    completeJudge env (tangentWindowNZ1F a b x k 34) (fun out =>
      bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
          (tangentNegative a b x k 34 42) tangentBiasNZBuckets) =
        lowValue env.toEnvironment out.1 +
          2^(signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).length *
            wireSum env.toEnvironment out.2 ∧
      out.1.length = ((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).length ∧
      out.2 = [(1:Wire)]) := by
  unfold tangentWindowNZ1F
  have hprops := tangentSuffixF_props a b x k ha hb hx hk
  exact emitWindowOneF_complete env _ (by rw [tangentNZ_bucket_length]; omega)
    (tangentNZ_flagsLastOne a b x k 34)
    (tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias]))
    (tangentNZ_tail_after26 a b x k ha hb hx hk)
    hprops
    (tangentChecked_consF a b x k 34)
    hdiv

def tangentWindowCheckedNZ1FCost (a b x k : List Wire) : Count :=
  let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) tangentBiasNZBuckets
  emittedBucketCountOne (cols.map List.length) tangentFlags 0 +
    checkWindowTokCount (((cols.drop 7).take 26).map List.length)
      (true :: tangentTokRestFlagsF)
      (emittedFinalCarryOne (cols.map List.length) tangentFlags 0) + ⟨10, 14⟩

theorem tangentWindowCheckedNZ1F_cost_generic (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    CostIs (tangentWindowNZ1F a b x k 34) (tangentWindowCheckedNZ1FCost a b x k) :=
  tangentWindowNZ1F_cost a b x k ha hb hx hk

def tangentWindowCheckedNZ1FCostConst : Count := ⟨1442, 1472⟩

theorem tangentWindowCheckedNZ1FCost_shape (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) :
    tangentWindowCheckedNZ1FCost a b x k = tangentWindowCheckedNZ1FCostConst := by
  have hshape := tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
  have hdrop : (((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).take 26).map List.length =
      tangentTokShapeF := by
    dsimp only [tangentTokShapeF]
    rw [← hshape, List.map_take, List.map_drop]
  unfold tangentWindowCheckedNZ1FCost tangentWindowCheckedNZ1FCostConst
  dsimp only
  rw [hshape, hdrop, tangentEmitCostNumeric, tangentEmitCarryNumeric, tangentTokCostNumericF]
  decide

theorem tangentWindowNZ1F_elab_eq (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) :
    ElabSpec (tangentWindowNZ1F a b x k 34) tangentWindowCheckedNZ1FCostConst.allocations := by
  have hel := tangentWindowNZ1F_elab a b x k ha hb hx hk
  -- use the elab shape identity via the same numerical reduction
  have hshape_el : emittedBucketElabOne
      ((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).map List.length)
      tangentFlags 0 +
      checkWindowTokElab
        ((((signedWindowBuckets (tangentPositive a b x k 34 42)
          (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).take 26).map List.length)
        (true :: tangentTokRestFlagsF)
        (emittedFinalCarryOne
          ((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).map List.length)
          tangentFlags 0) + 10 = tangentWindowCheckedNZ1FCostConst.allocations := by
    have hshape0 := tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
    have hdrop0 : (((signedWindowBuckets (tangentPositive a b x k 34 42)
          (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).take 26).map List.length =
        tangentTokShapeF := by
      dsimp only [tangentTokShapeF]
      rw [← hshape0, List.map_take, List.map_drop]
    dsimp only [tangentWindowCheckedNZ1FCostConst]
    rw [hshape0, hdrop0, tangentEmitElabNumeric, tangentEmitCarryNumeric, tangentTokElabNumericF]
  refine ElabSpec.eq hel ?_
  exact hshape_el

def tangentWindowCheckedNZ1F (a b x k : List Wire) (h : ℕ) : Circuit K (List Wire × List Wire) :=
  tangentWindowNZ1F a b x k h

theorem tangentWindowCheckedNZ1F_cost (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    CostIs (tangentWindowCheckedNZ1F a b x k 34) tangentWindowCheckedNZ1FCostConst := by
  have h := tangentWindowNZ1F_cost a b x k ha hb hx hk
  have hs := tangentWindowCheckedNZ1FCost_shape a b x k ha hb hx hk
  unfold tangentWindowCheckedNZ1F
  rw [← hs]
  exact h

theorem tangentWindowCheckedNZ1F_elab (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    ElabSpec (tangentWindowCheckedNZ1F a b x k 34) tangentWindowCheckedNZ1FCostConst.allocations := by
  unfold tangentWindowCheckedNZ1F
  exact tangentWindowNZ1F_elab_eq a b x k ha hb hx hk

theorem tangentWindowCheckedNZ1F_checked {aff : Prop} (a b x k : List Wire) (h : ℕ)
    (ha : aff → AffineList a) (hb : aff → AffineList b)
    (hx : aff → AffineList x) (hk : aff → AffineList k) :
    Checked aff (tangentWindowCheckedNZ1F a b x k h)
      (fun out => AffineList out.1 ∧ AffineList out.2) := by
  unfold tangentWindowCheckedNZ1F
  exact tangentWindowNZ1F_checked a b x k h ha hb hx hk

theorem tangentWindowCheckedNZ1F_safe {n : ℕ} (a b x k : List Wire) (h : ℕ)
    (ha : ReadsList n a) (hb : ReadsList n b) (hx : ReadsList n x) (hk : ReadsList n k) :
    Safe n (tangentWindowCheckedNZ1F a b x k h)
      (fun m out => ReadsList m out.1 ∧ ReadsList m out.2) := by
  unfold tangentWindowCheckedNZ1F
  exact tangentWindowNZ1F_safe a b x k h ha hb hx hk

theorem tangentWindowCheckedNZ1F_sound (env : Environment K) (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    soundJudge env (tangentWindowCheckedNZ1F a b x k 34) (fun out =>
      bucketValue env (signedWindowBuckets (tangentPositive a b x k 34 42)
          (tangentNegative a b x k 34 42) tangentBiasNZBuckets) =
        lowValue env out.1 +
          2^(signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).length * wireSum env out.2 ∧
      out.1.length = ((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).length ∧
      out.2 = [(1:Wire)]) := by
  unfold tangentWindowCheckedNZ1F
  exact tangentWindowNZ1F_sound env a b x k ha hb hx hk

theorem tangentWindowCheckedNZ1F_complete (env : ProverEnvironment K) (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] +
        bucketValue env.toEnvironment ((signedWindowBuckets (tangentPositive a b x k 34 42)
          (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7) =
        lowValue env.toEnvironment low +
          2^((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).length *
            wireSum env.toEnvironment carry →
      low.length = ((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).length →
      2^((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).length ∣
        wireSum env.toEnvironment carry +
          bucketValue env.toEnvironment ((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7)) :
    completeJudge env (tangentWindowCheckedNZ1F a b x k 34) (fun out =>
      bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
          (tangentNegative a b x k 34 42) tangentBiasNZBuckets) =
        lowValue env.toEnvironment out.1 +
          2^(signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).length *
            wireSum env.toEnvironment out.2 ∧
      out.1.length = ((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).length ∧
      out.2 = [(1:Wire)]) := by
  unfold tangentWindowCheckedNZ1F
  exact tangentWindowNZ1F_complete env a b x k ha hb hx hk hdiv

theorem tangentWindowCheckedNZ1F_carry_length (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) (n : ℕ) :
    ((tangentWindowCheckedNZ1F a b x k 34).output n).2.length = 1 := by
  unfold tangentWindowCheckedNZ1F
  exact tangentWindowNZ1F_carry_length a b x k ha hb hx hk n

theorem tangentWindowFused_saving :
    tangentWindowCheckedNZ1CostConst = tangentWindowCheckedNZ1FCostConst + ⟨2, 2⟩ := by
  decide

theorem tangentWindowFused_saving62 :
    (tangentWindowCheckedNZ1CostConst.allocations -
        tangentWindowCheckedNZ1FCostConst.allocations) * 62 = 124 ∧
    (tangentWindowCheckedNZ1CostConst.constraints -
        tangentWindowCheckedNZ1FCostConst.constraints) * 62 = 124 := by
  decide

theorem tangentWindowFused10_incremental :
    (⟨1443, 1472⟩ : Count) = tangentWindowCheckedNZ1FCostConst + ⟨1, 0⟩ := by
  decide

theorem tangentWindowCheckedNZ1F_sound_word (env : Environment K)
    (lam v u : Word 254) (klam : Word 256) :
    let a := (tangentHi34 lam).toList
    let b := (tangentHi34 v).toList
    let x := (tangentHi34 u).toList
    let k := (tangentKHi klam).toList
    soundJudge env (tangentWindowCheckedNZ1F a b x k 34) (fun _ =>
      let j := tangentApprox env a b x k + tangentBiasQuot; -65 ≤ j ∧ j < 63) := by
  dsimp only
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let x := (tangentHi34 u).toList
  let k := (tangentKHi klam).toList
  have ha : a.length = 34 := by simp [a]
  have hb : b.length = 34 := by simp [b]
  have hx : x.length = 34 := by simp [x]
  have hk : k.length = 36 := by simp [k]
  unfold tangentWindowCheckedNZ1F
  refine soundJudge.weaken (tangentWindowNZ1F_sound env a b x k ha hb hx hk) fun out hout => ?_
  have hlen42 : (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets).length = 42 :=
    tangentNZ_bucket_length a b x k 34
  have hlen7 : out.1.length = 7 := by
    have := hout.2.1
    simp only [List.length_take, hlen42] at this
    simpa using this
  have hsum1 : wireSum env out.2 = 1 := by
    rw [hout.2.2, wireSum_oneWire]
  have hlowlt : lowValue env out.1 < 2^7 := by
    have h := lowValue_lt env out.1
    rw [hlen7] at h
    exact h
  have hlowZ : (lowValue env out.1 : ℤ) < (2:ℤ)^7 := by exact_mod_cast hlowlt
  have hlow0 : (0:ℤ) ≤ (lowValue env out.1 : ℤ) := by exact_mod_cast Nat.zero_le (lowValue env out.1)
  have hval := tangent_hvalue_relation env a b x k ha hb hx hk
  unfold tangentApprox at hval
  have hbias := tangentBiasNZ_bucketValue env
  have hbiasZ : (bucketValue env tangentBiasNZBuckets : ℤ) =
      (bucketValue env (wordBuckets tangentPublicBias.toList 0 42) : ℤ) := by exact_mod_cast hbias
  have hcastNat : bucketValue env (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets) = lowValue env out.1 + 2^42 := by
    rw [hout.1, hsum1, hlen42]
    norm_num
  have hcast : (bucketValue env (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets) : ℤ) =
      (lowValue env out.1 : ℤ) + (2:ℤ)^42 := by exact_mod_cast hcastNat
  have hsw := signedWindowBuckets_value_eq env (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) tangentBiasNZBuckets
  have hsigned : (bucketValue env (tangentPositive a b x k 34 42) : ℤ) -
      bucketValue env (tangentNegative a b x k 34 42) +
      bucketValue env tangentBiasNZBuckets + bucketWeight (tangentNegative a b x k 34 42) =
      (lowValue env out.1 : ℤ) + (2:ℤ)^42 := by
    rw [← hsw]
    exact hcast
  have hj' : tangentApprox env a b x k + tangentBiasQuot - (-65) =
      (lowValue env out.1 : ℤ) := by
    unfold tangentApprox
    rw [← hbiasZ] at hval
    linarith [hval, hsigned]
  constructor
  · linarith [hj', hlow0]
  · norm_num at hlowZ ⊢
    linarith [hj', hlowZ]

theorem tangentWindowNZ1F_complete_of_window (env : ProverEnvironment K)
    (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36)
    (hwin : bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets) % (2^42) < 2^7) :
    completeJudge env (tangentWindowNZ1F a b x k 34) (fun out =>
      bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
          (tangentNegative a b x k 34 42) tangentBiasNZBuckets) =
        lowValue env.toEnvironment out.1 +
          2^(signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).length *
            wireSum env.toEnvironment out.2 ∧
      out.1.length = ((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).length ∧
      out.2 = [(1:Wire)]) := by
  apply tangentWindowNZ1F_complete env a b x k ha hb hx hk
  intro low carry heq hlowlen
  let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) tangentBiasNZBuckets
  have hlen : cols.length = 42 := tangentNZ_bucket_length a b x k 34
  have htake : (cols.take 7).length = 7 := by
    simp [List.length_take, hlen]
  have hdrop : (cols.drop 7).length = 35 := by
    simp [List.length_drop, hlen]
  have hlow : lowValue env.toEnvironment low < 2^7 := by
    have h := lowValue_lt env.toEnvironment low
    rw [hlowlen, htake] at h
    exact h
  have hdecomp : bucketValue env.toEnvironment cols =
      lowValue env.toEnvironment low + 2^7 *
        (wireSum env.toEnvironment carry + bucketValue env.toEnvironment (cols.drop 7)) := by
    rw [bucketValue_take_drop env.toEnvironment cols 7, htake]
    simp only [wireSum, List.map_nil, List.sum_nil, Nat.zero_add] at heq
    rw [htake] at heq
    rw [heq, Nat.mul_add, Nat.add_assoc]
    rfl
  rw [hdrop]
  exact windowHighDivisibility 7 _ _ _ (Or.inr (Or.inl rfl)) hlow hdecomp hwin

theorem tangentWindowCheckedNZ1F_complete_word
    (env : ProverEnvironment K)
    (lam v u : Word 254) (klam : Word 256)
    (hz : 2 * (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment v : ℤ) -
      3 * (wordVal env.toEnvironment u : ℤ)^2 - (q : ℤ) * (wordVal env.toEnvironment klam : ℤ) +
      ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0) :
    let a := (tangentHi34 lam).toList
    let b := (tangentHi34 v).toList
    let x := (tangentHi34 u).toList
    let k := (tangentKHi klam).toList
    completeJudge env (tangentWindowCheckedNZ1F a b x k 34) (fun _ => True) := by
  dsimp only
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let x := (tangentHi34 u).toList
  let k := (tangentKHi klam).toList
  have ha : a.length = 34 := by simp [a]
  have hb : b.length = 34 := by simp [b]
  have hx : x.length = 34 := by simp [x]
  have hk : k.length = 36 := by simp [k]
  have hwin0 : bucketValue env.toEnvironment (signedWindowBuckets
      (tangentPositive a b x k 34 42) (tangentNegative a b x k 34 42)
      (wordBuckets tangentPublicBias.toList 0 42)) % (2^42) < 2^7 :=
    tangent_honest_window env lam v u klam hz
  have hvalNZ := signedWindowBuckets_NZ_value env.toEnvironment
    (tangentPositive a b x k 34 42) (tangentNegative a b x k 34 42)
  have hwin : bucketValue env.toEnvironment (signedWindowBuckets
      (tangentPositive a b x k 34 42) (tangentNegative a b x k 34 42)
      tangentBiasNZBuckets) % (2^42) < 2^7 := by
    rw [hvalNZ]; exact hwin0
  unfold tangentWindowCheckedNZ1F
  refine completeJudge.weaken (tangentWindowNZ1F_complete_of_window env a b x k ha hb hx hk hwin)
    fun _ _ => trivial

end GF2BatchTileTree.HighWindow


