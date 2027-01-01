import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Solution.BabyJubJubScalarMulGF2.CheckedColumn
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.ColumnCompress
import Solution.BabyJubJubScalarMulGF2.ColumnInterface
import Solution.BabyJubJubScalarMulGF2.EmitColumn
import Solution.BabyJubJubScalarMulGF2.EndColumnInterface
import Solution.BabyJubJubScalarMulGF2.GF2Core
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
import Solution.BabyJubJubScalarMulGF2.RectangleRows
import Solution.BabyJubJubScalarMulGF2.RowSemantics
import Solution.BabyJubJubScalarMulGF2.SignedBuckets
import Solution.BabyJubJubScalarMulGF2.SquareShape
import Solution.BabyJubJubScalarMulGF2.TangentBase
import Solution.BabyJubJubScalarMulGF2.TangentCarry
import Solution.BabyJubJubScalarMulGF2.TangentWindow
import Solution.BabyJubJubScalarMulGF2.TangentWindowTok
import Solution.BabyJubJubScalarMulGF2.WindowBridge
import Solution.BabyJubJubScalarMulGF2.WindowCompletion
import Solution.BabyJubJubScalarMulGF2.WindowCompress
import Solution.BabyJubJubScalarMulGF2.WordRows


section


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

/-! ## Tangent window with trailing constant-one remainder specialization -/

def emitColumnShift (col carry : List Wire) : Circuit K (Wire × List Wire) := do
  let one ← compressColumn (carry ++ col)
  let bit ← emitColumn one.1
  pure (bit.1, one.2 ++ bit.2)

theorem wireSum_oneWire (env : Environment K) :
    wireSum env [(1 : Wire)] = 1 := by
  simp [wireSum]
  change (ZMod.val (1 : K)) = 1
  decide

private theorem wire_add_one_val (env : Environment K) (s : Wire) :
    (s.eval env).val + 1 =
      (((1 : Wire) + s).eval env).val + 2 * (s.eval env).val := by
  rcases f2_cases (s.eval env) with hs | hs <;>
    simp [hs, Expression.eval] <;> decide

private theorem dropLast_append_one_append (xs ys : List Wire) :
    (xs ++ (ys ++ [(1 : Wire)])).dropLast ++ [(1 : Wire)] = xs ++ (ys ++ [(1 : Wire)]) := by
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp

private theorem dropLast_append_one (xs : List Wire) :
    (xs ++ [(1 : Wire)]).dropLast ++ [(1 : Wire)] = xs ++ [(1 : Wire)] := by
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp

theorem checkBuckets_append (xs ys : List (List Wire)) (carry : List Wire) :
    checkBuckets (xs ++ ys) carry =
      (checkBuckets xs carry >>= fun c => checkBuckets ys c) := by
  induction xs generalizing carry with
  | nil => rfl
  | cons col xs ih =>
      simp only [List.cons_append, checkBuckets]
      simp only [ih, bind_assoc]

theorem checkBuckets_single_one_output (x : Wire) (n : ℕ) :
    (checkBuckets [[(1:Wire)]] [x]).output n = [(1:Wire)] := by
  unfold checkBuckets compressColumn checkColumn
  simp [Circuit.bind_output_eq]
  have h : checkBuckets [] [(1:Wire)] = pure [(1:Wire)] := rfl
  rw [h]
  rfl

theorem checkBuckets_append_one_output (xs : List (List Wire)) (carry : List Wire) (n : ℕ)
    (hlen : ((checkBuckets xs carry).output n).length = 1) :
    (checkBuckets (xs ++ [[(1:Wire)]]) carry).output n = [(1:Wire)] := by
  rw [checkBuckets_append]
  rw [Circuit.bind_output_eq]
  cases hout : (checkBuckets xs carry).output n with
  | nil => rw [hout] at hlen; simp at hlen
  | cons x t =>
      cases t with
      | nil => exact checkBuckets_single_one_output x _
      | cons y u => rw [hout] at hlen; simp at hlen

theorem checkBuckets_append_one_sound (env : Environment K) (xs : List (List Wire))
    (carry : List Wire)
    (hlen : ∀ n, ((checkBuckets xs carry).output n).length = 1) :
    soundJudge env (checkBuckets (xs ++ [[(1:Wire)]]) carry) (fun out =>
      out = [(1:Wire)] ∧
      wireSum env carry + bucketValue env (xs ++ [[(1:Wire)]]) = 2^(xs.length+1)) := by
  intro n hs
  obtain ⟨hval, hreq⟩ := checkBuckets_sound env (xs ++ [[(1:Wire)]]) carry n hs
  have hout := checkBuckets_append_one_output xs carry n (hlen n)
  refine ⟨⟨hout, ?_⟩, hreq⟩
  rw [hval, hout]
  simp [wireSum_oneWire]

theorem checkBuckets_append_one_complete (env : ProverEnvironment K) (xs : List (List Wire))
    (carry : List Wire)
    (hlen : ∀ n, ((checkBuckets xs carry).output n).length = 1)
    (hdiv : 2^(xs.length+1) ∣
      wireSum env.toEnvironment carry + bucketValue env.toEnvironment (xs ++ [[(1:Wire)]])) :
    completeJudge env (checkBuckets (xs ++ [[(1:Wire)]]) carry) (fun out =>
      out = [(1:Wire)] ∧
      wireSum env.toEnvironment carry + bucketValue env.toEnvironment (xs ++ [[(1:Wire)]]) = 2^(xs.length+1)) := by
  intro n hw
  obtain ⟨hval, hreq⟩ := checkBuckets_complete env (xs ++ [[(1:Wire)]]) carry (by simpa using hdiv) n hw
  have hout := checkBuckets_append_one_output xs carry n (hlen n)
  refine ⟨⟨hout, ?_⟩, hreq⟩
  rw [hval, hout]
  simp [wireSum_oneWire]

theorem bucketValue_replicate_one (env : Environment K) (m : ℕ) :
    bucketValue env (List.replicate m [(1 : Wire)]) = 2^m - 1 := by
  induction m with
  | zero => simp [bucketValue]
  | succ m ih =>
      rw [List.replicate_succ, bucketValue]
      simp only [wireSum_oneWire, ih, Nat.pow_succ]
      have hpos : 0 < 2^m := Nat.two_pow_pos m
      omega

theorem getD_length_of_shape (cols : List (List Wire)) (shape : List ℕ)
    (hshape : cols.map List.length = shape) (kk : ℕ) (hk : kk < cols.length) :
    (cols.getD kk []).length = shape.getD kk 0 := by
  rw [List.getD_eq_getElem _ _ hk]
  rw [← hshape]
  have hk' : kk < (cols.map List.length).length := by simpa using hk
  rw [List.getD_eq_getElem _ _ hk']
  simp

theorem emitColumnShift_cost (col carry : List Wire) :
    CostIs (emitColumnShift col carry)
      (⟨columnCount (carry ++ col).length +
          emittedCarryCount (columnRemainder (carry ++ col).length),
        columnCount (carry ++ col).length +
          emittedCarryCount (columnRemainder (carry ++ col).length)⟩ : Count) := by
  intro n
  rw [emitColumnShift, Circuit.bind_operations_eq,
    Challenge.CostR1CS.Lemmas.operationCount_append, compressColumn_cost (carry ++ col) n]
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
    emitColumn_cost ((compressColumn (carry ++ col)).output n).1 _]
  rw [compressColumn_remainder_length]
  simp only [Circuit.pure_operations_eq, operationCount, Count.add_zero]
  rfl

theorem emitColumnShift_elab (col carry : List Wire) :
    ElabSpec (emitColumnShift col carry)
      (columnCount (carry ++ col).length +
        emittedCarryCount (columnRemainder (carry ++ col).length)) := by
  unfold emitColumnShift
  refine ⟨?_, ?_⟩
  · intro n
    rw [Circuit.bind_localLength_eq, (compressColumn_elab _).length_eq]
    rw [Circuit.bind_localLength_eq, (emitColumn_elab _).length_eq]
    simp only [Circuit.pure_localLength_eq, Nat.add_zero, compressColumn_remainder_length]
  · intro n
    rw [Circuit.bind_operations_eq, plainOps_append]
    constructor
    · exact (compressColumn_elab _).plain n
    · rw [Circuit.bind_operations_eq, plainOps_append]
      exact ⟨(emitColumn_elab _).plain _, trivial⟩

theorem emitColumnShift_checked {aff : Prop} (col carry : List Wire)
    (hc : aff → AffineList col) (hr : aff → AffineList carry) :
    Checked aff (emitColumnShift col carry) (fun out => Affine out.1 ∧ AffineList out.2) := by
  unfold emitColumnShift
  refine Checked.bind (compressColumn_checked (carry ++ col)
    (fun h => affineList_append (hr h) (hc h))) fun one hone => ?_
  refine Checked.bind (emitColumn_checked one.1 (fun h => (hone h).1)) fun bit hbit => ?_
  exact Checked.pure _ (fun h => ⟨(hbit h).1, affineList_append (hone h).2 (hbit h).2⟩)

theorem emitColumnShift_safe {n : ℕ} (col carry : List Wire)
    (hc : ReadsList n col) (hr : ReadsList n carry) :
    Safe n (emitColumnShift col carry) (fun k out => Reads k out.1 ∧ ReadsList k out.2) := by
  unfold emitColumnShift
  refine Safe.bind (compressColumn_safe (carry ++ col)
    (readsList_append hr hc)) fun k hk one hone => ?_
  refine Safe.bind (emitColumn_safe one.1 hone.1) fun k' hk' bit hbit => ?_
  exact Safe.pure _ (fun k'' hk'' =>
    ⟨(hbit.1).mono hk'',
      readsList_append (readsList_mono hone.2 (le_trans hk' hk''))
        (readsList_mono hbit.2 hk'')⟩)

theorem emitColumnShift_sound (env : Environment K) (col carry : List Wire) :
    soundJudge env (emitColumnShift col carry) (fun out =>
      wireSum env carry + wireSum env col =
        (out.1.eval env).val + 2 * wireSum env out.2) := by
  unfold emitColumnShift
  refine soundJudge.bind (compressColumn_sound env (carry ++ col)) fun one hone => ?_
  refine soundJudge.bind (emitColumn_sound env one.1 hone.2) fun bit hbit => ?_
  apply soundJudge.pure
  rw [wireSum_append] at hone
  rw [wireSum_append]
  nlinarith [hone.1, hbit.1]

theorem emitColumnShift_complete (env : ProverEnvironment K) (col carry : List Wire) :
    completeJudge env (emitColumnShift col carry) (fun out =>
      wireSum env.toEnvironment carry + wireSum env.toEnvironment col =
        (out.1.eval env.toEnvironment).val + 2 * wireSum env.toEnvironment out.2) := by
  unfold emitColumnShift
  refine completeJudge.bind (compressColumn_complete env (carry ++ col)) fun one hone => ?_
  refine completeJudge.bind (emitColumn_complete env one.1 hone.2) fun bit hbit => ?_
  apply completeJudge.pure
  rw [wireSum_append] at hone
  rw [wireSum_append]
  nlinarith [hone.1, hbit.1]

theorem emitColumnShift_carry_length (col carry : List Wire) (n : ℕ) :
    ((emitColumnShift col carry).output n).2.length =
      columnCount (carry ++ col).length +
        emittedCarryCount (columnRemainder (carry ++ col).length) := by
  unfold emitColumnShift
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_append,
    compressColumn_carry_length, compressColumn_remainder_length, emitColumn_carry_length]

def emitColumnLastOne (col carry : List Wire) : Circuit K (Wire × List Wire) := do
  let out ← emitColumnShift ((carry ++ col).dropLast) []
  pure ((1 : Wire) + out.1, out.2 ++ [out.1])

theorem emitColumnLastOne_cost (col carry : List Wire) :
    CostIs (emitColumnLastOne col carry)
      (⟨columnCount ((carry ++ col).dropLast).length +
          emittedCarryCount (columnRemainder ((carry ++ col).dropLast).length),
        columnCount ((carry ++ col).dropLast).length +
          emittedCarryCount (columnRemainder ((carry ++ col).dropLast).length)⟩ : Count) := by
  unfold emitColumnLastOne
  refine costIs_eq (CostIs.bind (emitColumnShift_cost ((carry ++ col).dropLast) []) fun out =>
    CostIs.pure ((1 : Wire) + out.1, out.2 ++ [out.1])) ?_
  simp [Count.add_zero]

theorem emitColumnLastOne_elab (col carry : List Wire) :
    ElabSpec (emitColumnLastOne col carry)
      (columnCount ((carry ++ col).dropLast).length +
        emittedCarryCount (columnRemainder ((carry ++ col).dropLast).length)) := by
  unfold emitColumnLastOne
  refine ElabSpec.eq (ElabSpec.bind (emitColumnShift_elab ((carry ++ col).dropLast) []) fun out =>
    ElabSpec.pure ((1 : Wire) + out.1, out.2 ++ [out.1])) ?_
  simp

private theorem affineList_getD'' {xs : List Wire} (h : AffineList xs) (i : ℕ) :
    Affine (xs.getD i 0) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact affine_const 0

private theorem readsList_getD'' {n : ℕ} {xs : List Wire} (h : ReadsList n xs) (i : ℕ) :
    Reads n (xs.getD i 0) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Reads.const n 0

private theorem affineList_singleton'' {x : Wire} (hx : Affine x) : AffineList [x] := by
  intro y hy; simp at hy; subst y; exact hx

private theorem readsList_singleton'' {n : ℕ} {x : Wire} (hx : Reads n x) : ReadsList n [x] := by
  intro y hy; simp at hy; subst y; exact hx

private theorem affineList_dropLast'' {xs : List Wire} (h : AffineList xs) :
    AffineList xs.dropLast := by
  intro x hx
  exact h x (List.mem_of_mem_dropLast hx)

private theorem readsList_dropLast'' {n : ℕ} {xs : List Wire} (h : ReadsList n xs) :
    ReadsList n xs.dropLast := by
  intro x hx
  exact h x (List.mem_of_mem_dropLast hx)

theorem emitColumnLastOne_checked {aff : Prop} (col carry : List Wire)
    (hc : aff → AffineList col) (hr : aff → AffineList carry) :
    Checked aff (emitColumnLastOne col carry) (fun out => Affine out.1 ∧ AffineList out.2) := by
  unfold emitColumnLastOne
  refine Checked.bind (emitColumnShift_checked ((carry ++ col).dropLast) []
    (fun h => affineList_dropLast'' (affineList_append (hr h) (hc h)))
    (fun _ => by simp [AffineList])) fun out hout => ?_
  exact Checked.pure _ (fun h =>
    ⟨affine_add (affine_const 1) (hout h).1,
      affineList_append (hout h).2 (affineList_singleton'' (hout h).1)⟩)

theorem emitColumnLastOne_safe {n : ℕ} (col carry : List Wire)
    (hc : ReadsList n col) (hr : ReadsList n carry) :
    Safe n (emitColumnLastOne col carry) (fun k out => Reads k out.1 ∧ ReadsList k out.2) := by
  unfold emitColumnLastOne
  refine Safe.bind (emitColumnShift_safe ((carry ++ col).dropLast) []
    (fun x hx => readsList_dropLast'' (readsList_append hr hc) x hx)
    (by simp [ReadsList])) fun k hk out hout => ?_
  exact Safe.pure _ (fun k' hk' =>
    ⟨Reads.add (Reads.const k' 1) ((hout.1).mono hk'),
      readsList_append (readsList_mono hout.2 hk') (readsList_singleton'' ((hout.1).mono hk'))⟩)

theorem emitColumnLastOne_carry_length (col carry : List Wire) (n : ℕ) :
    ((emitColumnLastOne col carry).output n).2.length =
      columnCount ((carry ++ col).dropLast).length +
        emittedCarryCount (columnRemainder ((carry ++ col).dropLast).length) + 1 := by
  unfold emitColumnLastOne
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_append,
    List.length_cons, List.length_nil, emitColumnShift_carry_length, Nat.zero_add, Nat.add_zero]

theorem emitColumnLastOne_sound (env : Environment K) (col carry : List Wire)
    (hlast : (carry ++ col).dropLast ++ [(1 : Wire)] = carry ++ col) :
    soundJudge env (emitColumnLastOne col carry) (fun out =>
      wireSum env carry + wireSum env col =
        (out.1.eval env).val + 2 * wireSum env out.2) := by
  unfold emitColumnLastOne
  refine soundJudge.bind (emitColumnShift_sound env ((carry ++ col).dropLast) []) fun one hone => ?_
  apply soundJudge.pure
  have hpref : wireSum env (carry ++ col) =
      wireSum env ((carry ++ col).dropLast) + 1 := by
    calc wireSum env (carry ++ col)
        = wireSum env (((carry ++ col).dropLast) ++ [(1 : Wire)]) := by rw [hlast]
      _ = wireSum env ((carry ++ col).dropLast) + wireSum env [(1 : Wire)] :=
            wireSum_append env _ _
      _ = wireSum env ((carry ++ col).dropLast) + 1 := by rw [wireSum_oneWire]
  dsimp only
  have hout2 : wireSum env (one.2 ++ [one.1]) =
      wireSum env one.2 + (one.1.eval env).val := by
    rw [wireSum_append]; simp [wireSum]
  have hlhs : wireSum env carry + wireSum env col = wireSum env (carry ++ col) := by
    rw [wireSum_append]
  rw [hout2, hlhs, hpref]
  simp only [wireSum, List.map_nil, List.sum_nil, Nat.zero_add] at hone ⊢
  have hsval := wire_add_one_val env one.1
  nlinarith [hone, hsval]

theorem emitColumnLastOne_complete (env : ProverEnvironment K) (col carry : List Wire)
    (hlast : (carry ++ col).dropLast ++ [(1 : Wire)] = carry ++ col) :
    completeJudge env (emitColumnLastOne col carry) (fun out =>
      wireSum env.toEnvironment carry + wireSum env.toEnvironment col =
        (out.1.eval env.toEnvironment).val + 2 * wireSum env.toEnvironment out.2) := by
  unfold emitColumnLastOne
  refine completeJudge.bind (emitColumnShift_complete env ((carry ++ col).dropLast) []) fun one hone => ?_
  apply completeJudge.pure
  have hpref : wireSum env.toEnvironment (carry ++ col) =
      wireSum env.toEnvironment ((carry ++ col).dropLast) + 1 := by
    calc wireSum env.toEnvironment (carry ++ col)
        = wireSum env.toEnvironment (((carry ++ col).dropLast) ++ [(1 : Wire)]) := by rw [hlast]
      _ = wireSum env.toEnvironment ((carry ++ col).dropLast) +
            wireSum env.toEnvironment [(1 : Wire)] := wireSum_append env.toEnvironment _ _
      _ = wireSum env.toEnvironment ((carry ++ col).dropLast) + 1 := by rw [wireSum_oneWire]
  dsimp only
  have hout2 : wireSum env.toEnvironment (one.2 ++ [one.1]) =
      wireSum env.toEnvironment one.2 + (one.1.eval env.toEnvironment).val := by
    rw [wireSum_append]; simp [wireSum]
  have hlhs : wireSum env.toEnvironment carry + wireSum env.toEnvironment col =
      wireSum env.toEnvironment (carry ++ col) := by
    rw [wireSum_append]
  rw [hout2, hlhs, hpref]
  simp only [wireSum, List.map_nil, List.sum_nil, Nat.zero_add] at hone ⊢
  have hsval := wire_add_one_val env.toEnvironment one.1
  nlinarith [hone, hsval]

def emitBucketsOne : List (List Wire) → List Bool → List Wire → Circuit K (List Wire × List Wire)
  | [], _, carry => pure ([], carry)
  | col :: cols, true :: flags, carry => do
      let out ← emitColumnLastOne col carry
      let rest ← emitBucketsOne cols flags out.2
      pure (out.1 :: rest.1, rest.2)
  | col :: cols, false :: flags, carry => do
      let out ← emitColumnShift col carry
      let rest ← emitBucketsOne cols flags out.2
      pure (out.1 :: rest.1, rest.2)
  | _, [], carry => pure ([], carry)

def emittedBucketCountOne : List ℕ → List Bool → ℕ → Count
  | [], _, _ => ⟨0, 0⟩
  | _, [], _ => ⟨0, 0⟩
  | n :: ns, true :: fs, carry =>
      let c := columnCount (carry + n - 1) +
        emittedCarryCount (columnRemainder (carry + n - 1))
      (⟨c, c⟩ : Count) + emittedBucketCountOne ns fs (c + 1)
  | n :: ns, false :: fs, carry =>
      let c := columnCount (carry + n) +
        emittedCarryCount (columnRemainder (carry + n))
      (⟨c, c⟩ : Count) + emittedBucketCountOne ns fs c

def emittedBucketElabOne : List ℕ → List Bool → ℕ → ℕ
  | [], _, _ => 0
  | _, [], _ => 0
  | n :: ns, true :: fs, carry =>
      let c := columnCount (carry + n - 1) +
        emittedCarryCount (columnRemainder (carry + n - 1))
      c + emittedBucketElabOne ns fs (c + 1)
  | n :: ns, false :: fs, carry =>
      let c := columnCount (carry + n) +
        emittedCarryCount (columnRemainder (carry + n))
      c + emittedBucketElabOne ns fs c

def emittedFinalCarryOne : List ℕ → List Bool → ℕ → ℕ
  | [], _, carry => carry
  | _, [], carry => carry
  | n :: ns, true :: fs, carry =>
      let c := columnCount (carry + n - 1) +
        emittedCarryCount (columnRemainder (carry + n - 1))
      emittedFinalCarryOne ns fs (c + 1)
  | n :: ns, false :: fs, carry =>
      let c := columnCount (carry + n) +
        emittedCarryCount (columnRemainder (carry + n))
      emittedFinalCarryOne ns fs c

theorem emitBucketsOne_cost (cols : List (List Wire)) (flags : List Bool) (carry : List Wire) :
    CostIs (emitBucketsOne cols flags carry)
      (emittedBucketCountOne (cols.map List.length) flags carry.length) := by
  induction cols generalizing flags carry with
  | nil =>
      cases flags <;>
        simpa [emitBucketsOne, emittedBucketCountOne, Count.zero] using CostIs.pure ([], carry)
  | cons col cols ih =>
    cases flags with
    | nil =>
      unfold emitBucketsOne
      change CostIs (pure ([], carry) : Circuit K (List Wire × List Wire)) (⟨0, 0⟩ : Count)
      exact CostIs.pure ([], carry)
    | cons flag fs =>
      cases flag with
      | false =>
        unfold emitBucketsOne
        intro n
        rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
          emitColumnShift_cost col carry n]
        rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append]
        have h := ih fs ((emitColumnShift col carry).output n).2
        rw [emitColumnShift_carry_length, List.length_append] at h
        rw [h]
        simp only [Circuit.pure_operations_eq, operationCount, Count.add_zero, List.map_cons,
          emittedBucketCountOne, List.length_append]
      | true =>
        unfold emitBucketsOne
        intro n
        rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
          emitColumnLastOne_cost col carry n]
        rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append]
        have hdrop : ((carry ++ col).dropLast).length = carry.length + col.length - 1 := by
          rw [List.length_dropLast, List.length_append]
        have h := ih fs ((emitColumnLastOne col carry).output n).2
        rw [emitColumnLastOne_carry_length, hdrop] at h
        rw [h]
        simp only [Circuit.pure_operations_eq, operationCount, Count.add_zero, List.map_cons,
          emittedBucketCountOne, List.length_append]
        rw [hdrop]

theorem emitBucketsOne_elab (cols : List (List Wire)) (flags : List Bool) (carry : List Wire) :
    ElabSpec (emitBucketsOne cols flags carry)
      (emittedBucketElabOne (cols.map List.length) flags carry.length) := by
  induction cols generalizing flags carry with
  | nil =>
      cases flags <;>
        simpa [emitBucketsOne, emittedBucketElabOne] using ElabSpec.pure ([], carry)
  | cons col cols ih =>
    cases flags with
    | nil =>
      simpa [emitBucketsOne, emittedBucketElabOne] using
        (ElabSpec.pure ([], carry) : ElabSpec (pure ([], carry) : Circuit K (List Wire × List Wire)) 0)
    | cons flag fs =>
      cases flag with
      | false =>
        rw [emitBucketsOne]
        refine ⟨?_, ?_⟩
        · intro n
          rw [Circuit.bind_localLength_eq, (emitColumnShift_elab col carry).length_eq]
          rw [Circuit.bind_localLength_eq, (ih fs ((emitColumnShift col carry).output n).2).length_eq]
          simp only [Circuit.pure_localLength_eq, Nat.add_zero, List.map_cons,
            emittedBucketElabOne, List.length_append, emitColumnShift_carry_length]
        · intro n
          rw [Circuit.bind_operations_eq, plainOps_append]
          constructor
          · exact (emitColumnShift_elab col carry).plain n
          · rw [Circuit.bind_operations_eq, plainOps_append]
            exact ⟨(ih fs _).plain _, trivial⟩
      | true =>
        rw [emitBucketsOne]
        refine ⟨?_, ?_⟩
        · intro n
          rw [Circuit.bind_localLength_eq, (emitColumnLastOne_elab col carry).length_eq]
          rw [Circuit.bind_localLength_eq, (ih fs ((emitColumnLastOne col carry).output n).2).length_eq]
          have hdrop : ((carry ++ col).dropLast).length = carry.length + col.length - 1 := by
            rw [List.length_dropLast, List.length_append]
          simp only [Circuit.pure_localLength_eq, Nat.add_zero, List.map_cons,
            emittedBucketElabOne, List.length_append, emitColumnLastOne_carry_length, hdrop]
        · intro n
          rw [Circuit.bind_operations_eq, plainOps_append]
          constructor
          · exact (emitColumnLastOne_elab col carry).plain n
          · rw [Circuit.bind_operations_eq, plainOps_append]
            exact ⟨(ih fs _).plain _, trivial⟩

private theorem affineList_cons'' {x : Wire} {xs : List Wire}
    (hx : Affine x) (hs : AffineList xs) : AffineList (x :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact hs y hy

private theorem readsList_cons'' {n : ℕ} {x : Wire} {xs : List Wire}
    (hx : Reads n x) (hs : ReadsList n xs) : ReadsList n (x :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact hs y hy

theorem emitBucketsOne_carry_length (cols : List (List Wire)) (flags : List Bool)
    (carry : List Wire) (n : ℕ) :
    ((emitBucketsOne cols flags carry).output n).2.length =
      emittedFinalCarryOne (cols.map List.length) flags carry.length := by
  induction cols generalizing flags carry n with
  | nil =>
      cases flags <;> simp [emitBucketsOne, emittedFinalCarryOne, Circuit.pure_output_eq]
  | cons col cols ih =>
    cases flags with
    | nil =>
      simp [emitBucketsOne, emittedFinalCarryOne, Circuit.pure_output_eq]
    | cons flag fs =>
      cases flag with
      | false =>
        unfold emitBucketsOne
        simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]
        rw [ih fs ((emitColumnShift col carry).output n).2]
        simp only [List.map_cons, emittedFinalCarryOne, List.length_append, emitColumnShift_carry_length]
      | true =>
        unfold emitBucketsOne
        simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]
        rw [ih fs ((emitColumnLastOne col carry).output n).2]
        have hdrop : ((carry ++ col).dropLast).length = carry.length + col.length - 1 := by
          rw [List.length_dropLast, List.length_append]
        simp only [List.map_cons, emittedFinalCarryOne, emitColumnLastOne_carry_length, hdrop]

theorem emitBucketsOne_checked {aff : Prop} (cols : List (List Wire)) (flags : List Bool)
    (carry : List Wire) (hc : aff → AffineBuckets cols) (hr : aff → AffineList carry) :
    Checked aff (emitBucketsOne cols flags carry) (fun out => AffineList out.1 ∧ AffineList out.2) := by
  induction cols generalizing flags carry with
  | nil =>
      cases flags <;> exact Checked.pure _ (fun h => ⟨by simp [AffineList], hr h⟩)
  | cons col cols ih =>
    have hc' (h : aff) : AffineList col ∧ AffineBuckets cols := by simpa [AffineBuckets] using hc h
    cases flags with
    | nil =>
      unfold emitBucketsOne
      exact Checked.pure _ (fun h => ⟨by simp [AffineList], hr h⟩)
    | cons flag fs =>
      cases flag with
      | false =>
        unfold emitBucketsOne
        refine Checked.bind (emitColumnShift_checked col carry (fun h => (hc' h).1) hr) fun out hout => ?_
        refine Checked.bind (ih fs out.2 (fun h => (hc' h).2) (fun h => (hout h).2)) fun rest hrest => ?_
        exact Checked.pure _ (fun h => ⟨affineList_cons'' (hout h).1 (hrest h).1, (hrest h).2⟩)
      | true =>
        unfold emitBucketsOne
        refine Checked.bind (emitColumnLastOne_checked col carry (fun h => (hc' h).1) hr) fun out hout => ?_
        refine Checked.bind (ih fs out.2 (fun h => (hc' h).2) (fun h => (hout h).2)) fun rest hrest => ?_
        exact Checked.pure _ (fun h => ⟨affineList_cons'' (hout h).1 (hrest h).1, (hrest h).2⟩)

theorem emitBucketsOne_safe {n : ℕ} (cols : List (List Wire)) (flags : List Bool)
    (carry : List Wire) (hc : ReadsBuckets n cols) (hr : ReadsList n carry) :
    Safe n (emitBucketsOne cols flags carry) (fun k out => ReadsList k out.1 ∧ ReadsList k out.2) := by
  induction cols generalizing n flags carry with
  | nil =>
      cases flags <;> exact Safe.pure _ (fun k hk => ⟨by simp [ReadsList], readsList_mono hr hk⟩)
  | cons col cols ih =>
    have hc' : ReadsList n col ∧ ReadsBuckets n cols := by simpa [ReadsBuckets] using hc
    cases flags with
    | nil =>
      unfold emitBucketsOne
      exact Safe.pure _ (fun k hk => ⟨by simp [ReadsList], readsList_mono hr hk⟩)
    | cons flag fs =>
      cases flag with
      | false =>
        unfold emitBucketsOne
        refine Safe.bind (emitColumnShift_safe col carry hc'.1 hr) fun k hk out hout => ?_
        refine Safe.bind (ih fs out.2 (readsBuckets_mono hc'.2 hk) hout.2) fun k' hk' rest hrest => ?_
        exact Safe.pure _ (fun k'' hk'' =>
          ⟨readsList_cons'' ((hout.1).mono (le_trans hk' hk''))
            (readsList_mono hrest.1 hk''),
            readsList_mono hrest.2 hk''⟩)
      | true =>
        unfold emitBucketsOne
        refine Safe.bind (emitColumnLastOne_safe col carry hc'.1 hr) fun k hk out hout => ?_
        refine Safe.bind (ih fs out.2 (readsBuckets_mono hc'.2 hk) hout.2) fun k' hk' rest hrest => ?_
        exact Safe.pure _ (fun k'' hk'' =>
          ⟨readsList_cons'' ((hout.1).mono (le_trans hk' hk''))
            (readsList_mono hrest.1 hk''),
            readsList_mono hrest.2 hk''⟩)

def FlagsLastOne (cols : List (List Wire)) (flags : List Bool) : Prop :=
  ∀ i (hi : i < flags.length), flags.getD i false = true →
    (cols.getD i []).dropLast ++ [(1 : Wire)] = cols.getD i []

theorem emitBucketsOne_sound (env : Environment K) :
    ∀ (cols : List (List Wire)) (flags : List Bool) (carry : List Wire),
      flags.length ≤ cols.length →
      FlagsLastOne cols flags →
      soundJudge env (emitBucketsOne cols flags carry) (fun out =>
        wireSum env carry + bucketValue env (cols.take flags.length) =
          lowValue env out.1 + 2^flags.length * wireSum env out.2 ∧
        out.1.length = flags.length) := by
  intro cols
  induction cols with
  | nil =>
      intro flags carry hlen hlast
      cases flags with
      | nil => exact soundJudge.pure _ (by simp [bucketValue, lowValue, wireSum])
      | cons b bs => simp at hlen
  | cons col cols ih =>
      intro flags carry hlen hlast
      cases flags with
      | nil =>
        unfold emitBucketsOne
        exact soundJudge.pure _ (by simp [bucketValue, lowValue, wireSum])
      | cons flag fs =>
        have hlen' : fs.length ≤ cols.length := by simpa using hlen
        have htail : FlagsLastOne cols fs := by
          intro i hi hfi
          have hfi' : (flag :: fs).getD (i + 1) false = true := by
            simpa only [List.getD_cons_succ] using hfi
          have := hlast (i + 1) (by simp [hi]) hfi'
          simpa using this
        cases flag with
        | false =>
          unfold emitBucketsOne
          refine soundJudge.bind (emitColumnShift_sound env col carry) fun out0 h0 => ?_
          refine soundJudge.bind (ih fs out0.2 hlen' htail) fun out1 h1 => ?_
          apply soundJudge.pure
          dsimp only
          constructor
          · simp only [List.take_succ_cons, bucketValue, lowValue, List.length_cons, Nat.pow_succ]
            nlinarith [h0, h1.1]
          · simp [h1.2]
        | true =>
          have hhead : col.dropLast ++ [(1 : Wire)] = col := by
            have := hlast 0 (by simp) (by simp)
            simpa using this
          have hlastc : (carry ++ col).dropLast ++ [(1 : Wire)] = carry ++ col := by
            simpa [hhead] using dropLast_append_one_append carry col.dropLast
          unfold emitBucketsOne
          refine soundJudge.bind (emitColumnLastOne_sound env col carry hlastc) fun out0 h0 => ?_
          refine soundJudge.bind (ih fs out0.2 hlen' htail) fun out1 h1 => ?_
          apply soundJudge.pure
          dsimp only
          constructor
          · simp only [List.take_succ_cons, bucketValue, lowValue, List.length_cons, Nat.pow_succ]
            nlinarith [h0, h1.1]
          · simp [h1.2]

theorem emitBucketsOne_complete (env : ProverEnvironment K) :
    ∀ (cols : List (List Wire)) (flags : List Bool) (carry : List Wire),
      flags.length ≤ cols.length →
      FlagsLastOne cols flags →
      completeJudge env (emitBucketsOne cols flags carry) (fun out =>
        wireSum env.toEnvironment carry + bucketValue env.toEnvironment (cols.take flags.length) =
          lowValue env.toEnvironment out.1 + 2^flags.length * wireSum env.toEnvironment out.2 ∧
        out.1.length = flags.length) := by
  intro cols
  induction cols with
  | nil =>
      intro flags carry hlen hlast
      cases flags with
      | nil => exact completeJudge.pure _ (by simp [bucketValue, lowValue, wireSum])
      | cons b bs => simp at hlen
  | cons col cols ih =>
      intro flags carry hlen hlast
      cases flags with
      | nil =>
        unfold emitBucketsOne
        exact completeJudge.pure _ (by simp [bucketValue, lowValue, wireSum])
      | cons flag fs =>
        have hlen' : fs.length ≤ cols.length := by simpa using hlen
        have htail : FlagsLastOne cols fs := by
          intro i hi hfi
          have hfi' : (flag :: fs).getD (i + 1) false = true := by
            simpa only [List.getD_cons_succ] using hfi
          have := hlast (i + 1) (by simp [hi]) hfi'
          simpa using this
        cases flag with
        | false =>
          unfold emitBucketsOne
          refine completeJudge.bind (emitColumnShift_complete env col carry) fun out0 h0 => ?_
          refine completeJudge.bind (ih fs out0.2 hlen' htail) fun out1 h1 => ?_
          apply completeJudge.pure
          dsimp only
          constructor
          · simp only [List.take_succ_cons, bucketValue, lowValue, List.length_cons, Nat.pow_succ]
            nlinarith [h0, h1.1]
          · simp [h1.2]
        | true =>
          have hhead : col.dropLast ++ [(1 : Wire)] = col := by
            have := hlast 0 (by simp) (by simp)
            simpa using this
          have hlastc : (carry ++ col).dropLast ++ [(1 : Wire)] = carry ++ col := by
            simpa [hhead] using dropLast_append_one_append carry col.dropLast
          unfold emitBucketsOne
          refine completeJudge.bind (emitColumnLastOne_complete env col carry hlastc) fun out0 h0 => ?_
          refine completeJudge.bind (ih fs out0.2 hlen' htail) fun out1 h1 => ?_
          apply completeJudge.pure
          dsimp only
          constructor
          · simp only [List.take_succ_cons, bucketValue, lowValue, List.length_cons, Nat.pow_succ]
            nlinarith [h0, h1.1]
          · simp [h1.2]

theorem mergeBuckets_getD_of_lt (xs ys : List (List Wire)) (k : ℕ)
    (hx : k < xs.length) (hy : k < ys.length) :
    (mergeBuckets xs ys).getD k [] = xs.getD k [] ++ ys.getD k [] := by
  induction xs generalizing ys k with
  | nil => simp at hx
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases k with
      | zero => simp [mergeBuckets]
      | succ k =>
        simp only [mergeBuckets, List.getD_cons_succ]
        exact ih ys k (by simpa using hx) (by simpa using hy)

theorem signedWindowBuckets_getD_lt (pos neg bias : List (List Wire)) (k : ℕ)
    (hp : k < pos.length) (hn : k < neg.length) (hb : k < bias.length) :
    (signedWindowBuckets pos neg bias).getD k [] =
      pos.getD k [] ++ (complementBuckets neg).getD k [] ++ bias.getD k [] := by
  unfold signedWindowBuckets
  have hcompLen : (complementBuckets neg).length = neg.length := by simp [complementBuckets]
  have h1len : k < (complementBuckets neg).length := by rw [hcompLen]; exact hn
  have hm1len : k < (mergeBuckets pos (complementBuckets neg)).length := by
    rw [mergeBuckets_length, hcompLen]
    exact lt_of_lt_of_le hp (le_max_left _ _)
  rw [mergeBuckets_getD_of_lt _ bias k hm1len hb]
  rw [mergeBuckets_getD_of_lt pos (complementBuckets neg) k hp h1len]

theorem tangentPositive_length (a b x k : List Wire) (h : ℕ) :
    (tangentPositive a b x k h 42).length = 42 := by
  simp [tangentPositive, mergeBuckets_length, wordBuckets_length, triangleBuckets_length,
    quotientBuckets_length, shiftedBuckets]

theorem tangentNegative_length (a b x k : List Wire) (h : ℕ) :
    (tangentNegative a b x k h 42).length = 42 := by
  simp [tangentNegative, mergeBuckets_length, wordBuckets_length, rectangleBuckets_length,
    quotientBuckets_length]

private theorem testBit_one : Nat.testBit 4289518856646 1 = true := by
  rw [Nat.testBit_succ, Nat.testBit_zero]
  norm_num

private theorem testBit_six : Nat.testBit 4289518856646 6 = true := by
  rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
    Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_zero]
  norm_num

theorem tangentBiasNZ_getD_one : tangentBiasNZBuckets.getD 1 [] = [(1 : Wire)] := by
  unfold tangentBiasNZBuckets
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range]
  rw [testBit_one]
  simp

theorem tangentBiasNZ_getD_six : tangentBiasNZBuckets.getD 6 [] = [(1 : Wire)] := by
  unfold tangentBiasNZBuckets
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range]
  rw [testBit_six]
  simp

theorem tangentNZ_col_last_one (a b x k : List Wire) (h kk : ℕ)
    (hkk : kk < 42) (hb : tangentBiasNZBuckets.getD kk [] = [(1 : Wire)]) :
    ((signedWindowBuckets (tangentPositive a b x k h 42)
        (tangentNegative a b x k h 42) tangentBiasNZBuckets).getD kk []).dropLast ++ [(1 : Wire)] =
      (signedWindowBuckets (tangentPositive a b x k h 42)
        (tangentNegative a b x k h 42) tangentBiasNZBuckets).getD kk [] := by
  have hp : kk < (tangentPositive a b x k h 42).length := by
    rw [tangentPositive_length]; exact hkk
  have hn : kk < (tangentNegative a b x k h 42).length := by
    rw [tangentNegative_length]; exact hkk
  have hbl : kk < tangentBiasNZBuckets.length := by
    rw [tangentBiasNZ_buckets_length]; exact hkk
  have hcol := signedWindowBuckets_getD_lt (tangentPositive a b x k h 42)
    (tangentNegative a b x k h 42) tangentBiasNZBuckets kk hp hn hbl
  rw [hb] at hcol
  rw [hcol]
  simpa only [List.append_assoc] using dropLast_append_one_append _ _

theorem tangentBiasNZ_getD_tail (kk : ℕ) (h1 : 37 ≤ kk) (h2 : kk < 42) :
    tangentBiasNZBuckets.getD kk [] = [(1 : Wire)] := by
  unfold tangentBiasNZBuckets
  rw [List.getD_eq_getElem _ _ (by simp [h2])]
  simp only [List.getElem_map, List.getElem_range]
  interval_cases kk <;>
    (rw [show Nat.testBit 4289518856646 _ = true by decide]; simp)

theorem tangentNZ_col_eq_one (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36)
    (kk : ℕ) (h1 : 37 ≤ kk) (h2 : kk < 42) :
    (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets).getD kk [] = [(1 : Wire)] := by
  let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets
  have hshape : cols.map List.length = tangentNZColShape := by
    dsimp only [cols]; exact tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
  have hlen_cols : cols.length = 42 := by
    dsimp only [cols]; exact tangentNZ_bucket_length a b x k 34
  have hkklen : kk < cols.length := by rw [hlen_cols]; exact h2
  have hclen : (cols.getD kk []).length = 1 := by
    rw [getD_length_of_shape cols tangentNZColShape hshape kk hkklen]
    interval_cases kk <;> decide
  have hlast : (cols.getD kk []).dropLast ++ [(1:Wire)] = cols.getD kk [] := by
    dsimp only [cols]
    exact tangentNZ_col_last_one a b x k 34 kk h2 (tangentBiasNZ_getD_tail kk h1 h2)
  have hdrop : (cols.getD kk []).dropLast = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_dropLast, hclen]
  rw [← hlast, hdrop]
  rfl

theorem tangentNZ_col36_empty (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets
    cols.getD 36 [] = [] := by
  intro cols
  have hlen : cols.length = 42 := tangentNZ_bucket_length a b x k 34
  have hshape : cols.map List.length = tangentNZColShape := by
    dsimp only [cols]
    exact tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
  have h36 : (cols.getD 36 []).length = 0 := by
    rw [getD_length_of_shape cols tangentNZColShape hshape 36 (by rw [hlen]; omega)]
    decide
  exact List.eq_nil_of_length_eq_zero h36

theorem tangentNZ_tail_after29 (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets
    (cols.drop 7).drop 29 = ([] : List Wire) :: List.replicate 5 [(1:Wire)] := by
  intro cols
  have hlen : cols.length = 42 := tangentNZ_bucket_length a b x k 34
  apply List.ext_getElem
  · simp [List.length_drop, hlen]
  · intro i hi1 hi2
    have hi : i < 6 := by simpa using hi2
    have hi6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hi6 with rfl | rfl | rfl | rfl | rfl | rfl
    · have h36 := tangentNZ_col36_empty a b x k ha hb hx hk
      dsimp only at h36
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at h36
      simp only [List.getElem_drop, List.getElem_cons_zero]
      exact h36
    · have hcol := tangentNZ_col_eq_one a b x k ha hb hx hk 37 (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hcol
      simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_replicate]
      exact hcol
    · have hcol := tangentNZ_col_eq_one a b x k ha hb hx hk 38 (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hcol
      simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_replicate]
      exact hcol
    · have hcol := tangentNZ_col_eq_one a b x k ha hb hx hk 39 (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hcol
      simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_replicate]
      exact hcol
    · have hcol := tangentNZ_col_eq_one a b x k ha hb hx hk 40 (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hcol
      simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_replicate]
      exact hcol
    · have hcol := tangentNZ_col_eq_one a b x k ha hb hx hk 41 (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hcol
      simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_replicate]
      exact hcol

theorem tangentNZ_tail_after28 (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets
    (cols.drop 7).drop 28 = (cols.getD 35 []) :: ([] : List Wire) ::
      List.replicate 5 [(1:Wire)] := by
  intro cols
  have hlen : cols.length = 42 := tangentNZ_bucket_length a b x k 34
  have hlt : 28 < (cols.drop 7).length := by simp [List.length_drop, hlen]
  rw [List.drop_eq_getElem_cons hlt]
  have hget : (cols.drop 7)[28]'hlt = cols.getD 35 [] := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
    simp
  rw [hget]
  simpa using tangentNZ_tail_after29 a b x k ha hb hx hk

theorem tangentPrefix_carry_len_three (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36)
    (carry : List Wire) (hlen : carry.length = 71) (n : ℕ) :
    ((checkBuckets (((signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).take 29) carry).output n).length = 3 := by
  let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets
  have hshape : cols.map List.length = tangentNZColShape := by
    dsimp only [cols]; exact tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
  rw [checkBuckets_carry_length, hlen]
  have hmap : (((cols.drop 7).take 29).map List.length) = (tangentNZColShape.drop 7).take 29 := by
    rw [← hshape, List.map_take, List.map_drop]
  rw [hmap]
  decide +kernel

def tangentFlags : List Bool := [false, true, false, false, false, false, true]

def tangentEmitNZ (cols : List (List Wire)) : Circuit K (List Wire × List Wire) :=
  emitBucketsOne cols tangentFlags []

def tangentTokRestFlags : List Bool :=
  (List.range 27).map (fun i => Nat.testBit 4289518856646 (8 + i))

def tangentTokShape : List ℕ := (tangentNZColShape.drop 7).take 28

def emitWindowOne (cols : List (List Wire)) : Circuit K (List Wire × List Wire) := do
  let out ← tangentEmitNZ cols
  let carry ← checkWindowTok ((cols.drop 7).take 28) (true :: tangentTokRestFlags) out.2
  let tail ← checkTailColOne (cols.getD 35 []) carry
  pure (out.1, tail)

def tangentWindowNZ1 (a b x k : List Wire) (h : ℕ) : Circuit K (List Wire × List Wire) :=
  emitWindowOne (signedWindowBuckets (tangentPositive a b x k h 42)
    (tangentNegative a b x k h 42) tangentBiasNZBuckets)

theorem tangentNZ_flagsLastOne (a b x k : List Wire) (h : ℕ) :
    FlagsLastOne (signedWindowBuckets (tangentPositive a b x k h 42)
      (tangentNegative a b x k h 42) tangentBiasNZBuckets) tangentFlags := by
  intro i hi hfi
  have hi7 : i < 7 := by simpa [tangentFlags] using hi
  interval_cases i <;> simp [tangentFlags] at hfi
  · exact tangentNZ_col_last_one a b x k h 1 (by omega) tangentBiasNZ_getD_one
  · exact tangentNZ_col_last_one a b x k h 6 (by omega) tangentBiasNZ_getD_six

private theorem getD_checked_42 (cols : List (List Wire)) (hlen : cols.length = 42)
    (start len i : ℕ) (hi : i < len) (hsum : start + len ≤ 42) :
    (((cols.drop start).take len).getD i []) = cols.getD (start + i) [] := by
  have h1 : i < ((cols.drop start).take len).length := by
    rw [List.length_take, List.length_drop, hlen]; omega
  rw [List.getD_eq_getElem _ _ h1]
  have h2 : start + i < cols.length := by omega
  rw [List.getD_eq_getElem _ _ h2]
  simp only [List.getElem_take, List.getElem_drop]

theorem tangentBiasNZ_getD_of_testBit (kk : ℕ) (hkk : kk < 42)
    (h : Nat.testBit 4289518856646 kk = true) :
    tangentBiasNZBuckets.getD kk [] = [(1 : Wire)] := by
  unfold tangentBiasNZBuckets
  rw [List.getD_eq_getElem _ _ (by simp [hkk])]
  simp only [List.getElem_map, List.getElem_range]
  rw [h]
  simp

theorem tangentTokRestFlags_length : tangentTokRestFlags.length = 27 := by
  simp [tangentTokRestFlags]

theorem tangentTokRestFlags_getD (i : ℕ) (hi : i < 27) :
    tangentTokRestFlags.getD i false = Nat.testBit 4289518856646 (8 + i) := by
  unfold tangentTokRestFlags
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

theorem tangentTokFlagsLastOne (a b x k : List Wire) (h : ℕ) :
    TokFlagsLastOne (((signedWindowBuckets (tangentPositive a b x k h 42)
      (tangentNegative a b x k h 42) tangentBiasNZBuckets).drop 7).take 28)
      (true :: tangentTokRestFlags) := by
  intro i hi hfi
  have hi28 : i < 28 := by
    have := hi
    rw [List.length_cons, tangentTokRestFlags_length] at this
    omega
  let cols := signedWindowBuckets (tangentPositive a b x k h 42)
    (tangentNegative a b x k h 42) tangentBiasNZBuckets
  have hlen : cols.length = 42 := tangentNZ_bucket_length a b x k h
  have hget : (((cols.drop 7).take 28).getD i []) = cols.getD (7 + i) [] := by
    exact getD_checked_42 cols hlen 7 28 i hi28 (by omega)
  change (((cols.drop 7).take 28).getD i []).dropLast ++ [(1 : Wire)] =
    ((cols.drop 7).take 28).getD i []
  rw [hget]
  cases i with
  | zero =>
      have hbit : Nat.testBit 4289518856646 7 = true := by decide
      exact tangentNZ_col_last_one a b x k h 7 (by omega)
        (tangentBiasNZ_getD_of_testBit 7 (by omega) hbit)
  | succ j =>
      have hj : j < 27 := by omega
      have hflag : tangentTokRestFlags.getD j false = true := by simpa using hfi
      have hbit : Nat.testBit 4289518856646 (8 + j) = true := by
        rw [← tangentTokRestFlags_getD j hj]; exact hflag
      have hidx : 7 + (j + 1) = 8 + j := by omega
      rw [hidx]
      exact tangentNZ_col_last_one a b x k h (8 + j) (by omega)
        (tangentBiasNZ_getD_of_testBit (8 + j) (by omega) hbit)

theorem tangentChecked_cons (a b x k : List Wire) (h : ℕ) :
    let cs := ((signedWindowBuckets (tangentPositive a b x k h 42)
      (tangentNegative a b x k h 42) tangentBiasNZBuckets).drop 7).take 28
    ∃ col rest, cs = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧
      TokFlagsLastOne rest tangentTokRestFlags ∧ rest.length = 27 := by
  intro cs
  have hcolslen : (signedWindowBuckets (tangentPositive a b x k h 42)
      (tangentNegative a b x k h 42) tangentBiasNZBuckets).length = 42 :=
    tangentNZ_bucket_length a b x k h
  have hcslen : cs.length = 28 := by
    dsimp only [cs]; rw [List.length_take, List.length_drop, hcolslen]; omega
  have hfull : TokFlagsLastOne cs (true :: tangentTokRestFlags) := by
    dsimp only [cs]; exact tangentTokFlagsLastOne a b x k h
  cases hcs : cs with
  | nil => rw [hcs] at hcslen; simp at hcslen
  | cons col rest =>
      rw [hcs] at hcslen hfull
      have hrestlen : rest.length = 27 := by
        simp only [List.length_cons] at hcslen; omega
      have hcol : col.dropLast ++ [(1 : Wire)] = col := by
        have := hfull 0 (by simp) (by simp)
        simpa using this
      have hflags : TokFlagsLastOne rest tangentTokRestFlags := by
        intro i hi hfi
        have hfi' : (true :: tangentTokRestFlags).getD (i + 1) false = true := by
          simpa using hfi
        have := hfull (i + 1) (by simp [hi]) hfi'
        simpa using this
      exact ⟨col, rest, rfl, hcol, hflags, hrestlen⟩

theorem tangentTokCostNumeric :
    checkWindowTokCount tangentTokShape (true :: tangentTokRestFlags) 71 = ⟨1000, 1028⟩ := by
  decide +kernel

theorem tangentTokElabNumeric :
    checkWindowTokElab tangentTokShape (true :: tangentTokRestFlags) 71 = 1000 := by
  decide +kernel

theorem tangentTokCarryNumeric :
    checkWindowTokCarryLen tangentTokShape (true :: tangentTokRestFlags) 71 = 5 := by
  decide +kernel

theorem tangentEmitCostNumeric :
    emittedBucketCountOne tangentNZColShape tangentFlags 0 = ⟨443, 443⟩ := by
  decide +kernel

theorem tangentEmitElabNumeric :
    emittedBucketElabOne tangentNZColShape tangentFlags 0 = 443 := by
  decide +kernel

theorem tangentEmitCarryNumeric :
    emittedFinalCarryOne tangentNZColShape tangentFlags 0 = 71 := by
  decide +kernel

theorem tangentWindowNZ1_cost (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    CostIs (tangentWindowNZ1 a b x k 34)
      (emittedBucketCountOne
          ((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).map List.length)
          tangentFlags 0 +
        checkWindowTokCount
          ((((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).take 28).map List.length)
          (true :: tangentTokRestFlags)
          (emittedFinalCarryOne
            ((signedWindowBuckets (tangentPositive a b x k 34 42)
              (tangentNegative a b x k 34 42) tangentBiasNZBuckets).map List.length)
            tangentFlags 0) + ⟨1, 3⟩) := by
  unfold tangentWindowNZ1 emitWindowOne tangentEmitNZ
  intro n
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
    emitBucketsOne_cost _ tangentFlags [] n]
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append]
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
    checkTailColOne_cost _ _]
  let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) tangentBiasNZBuckets
  have hshape : cols.map List.length = tangentNZColShape := by
    dsimp only [cols]
    exact tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
  have houtlen : ((emitBucketsOne cols tangentFlags []).output n).2.length = 71 := by
    rw [emitBucketsOne_carry_length, hshape]
    exact tangentEmitCarryNumeric
  have hcons := tangentChecked_cons a b x k 34
  dsimp only at hcons
  rcases hcons with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hcs' : ((cols.drop 7).take 28) = col :: rest := by simpa [cols] using hcs
  have hmapTok : (col.length :: rest.map List.length) = tangentTokShape := by
    have hmap : (((cols.drop 7).take 28).map List.length) = tangentTokShape := by
      dsimp only [tangentTokShape]
      rw [← hshape, List.map_take, List.map_drop]
    rw [hcs'] at hmap
    simpa [List.map_cons] using hmap
  have hrestlen' : tangentTokRestFlags.length = rest.length := by
    rw [tangentTokRestFlags_length, hrestlen]
  have hcarryNum : emittedFinalCarryOne (List.map List.length cols) tangentFlags 0 = 71 := by
    rw [hshape]; exact tangentEmitCarryNumeric
  have htokcost := checkWindowTok_cost col rest tangentTokRestFlags
    ((emitBucketsOne cols tangentFlags []).output n).2 hrestlen' hcol hflagsTok
    (n + (emitBucketsOne cols tangentFlags []).localLength n)
  rw [hcs']
  rw [htokcost]
  simp only [Circuit.pure_operations_eq, operationCount, Count.add_zero, Count.add_assoc,
    emitBucketsOne_carry_length, List.length_nil]
  simp only [List.map_cons]
  rw [hcarryNum, hmapTok]

private theorem plainOps_bind_tok {α β : Type} {c : Circuit K α} {f : α → Circuit K β} {n : ℕ}
    (hc : PlainOps (c.operations n))
    (hf : PlainOps ((f (c.output n)).operations (n + c.localLength n))) :
    PlainOps ((c >>= f).operations n) := by
  rw [Circuit.bind_operations_eq, plainOps_append]
  exact ⟨hc, hf⟩

theorem tangentWindowNZ1_elab (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    ElabSpec (tangentWindowNZ1 a b x k 34)
      (emittedBucketElabOne
          ((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).map List.length)
          tangentFlags 0 +
        checkWindowTokElab
          ((((signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).take 28).map List.length)
          (true :: tangentTokRestFlags)
          (emittedFinalCarryOne
            ((signedWindowBuckets (tangentPositive a b x k 34 42)
              (tangentNegative a b x k 34 42) tangentBiasNZBuckets).map List.length)
            tangentFlags 0) + 1) := by
  unfold tangentWindowNZ1 emitWindowOne tangentEmitNZ
  let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) tangentBiasNZBuckets
  have hshape : cols.map List.length = tangentNZColShape := by
    dsimp only [cols]
    exact tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
  have hcons := tangentChecked_cons a b x k 34
  dsimp only at hcons
  rcases hcons with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hcs' : ((cols.drop 7).take 28) = col :: rest := by simpa [cols] using hcs
  have hmapTok : (col.length :: rest.map List.length) = tangentTokShape := by
    have hmap : (((cols.drop 7).take 28).map List.length) = tangentTokShape := by
      dsimp only [tangentTokShape]
      rw [← hshape, List.map_take, List.map_drop]
    rw [hcs'] at hmap
    simpa [List.map_cons] using hmap
  have hrestlen' : tangentTokRestFlags.length = rest.length := by
    rw [tangentTokRestFlags_length, hrestlen]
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
    (l2 := checkWindowTokElab (col.length :: rest.map List.length) (true :: tangentTokRestFlags) 71 + 1)
    (c := emitBucketsOne cols tangentFlags [])
    (f := fun out => do
      let carry ← checkWindowTok ((cols.drop 7).take 28) (true :: tangentTokRestFlags) out.2
      let tail ← checkTailColOne (cols.getD 35 []) carry
      pure (out.1, tail))
    (emitBucketsOne_elab cols tangentFlags []) houtlen ?_) ?_
  · intro out hout
    rw [hcs']
    have hcw := checkWindowTok_elab col rest tangentTokRestFlags out.2 hrestlen' hcol hflagsTok
    have hcw' : ElabSpec (checkWindowTok (col :: rest) (true :: tangentTokRestFlags) out.2)
        (checkWindowTokElab (col.length :: rest.map List.length) (true :: tangentTokRestFlags) 71) := by
      refine ElabSpec.eq hcw ?_
      rw [hout]
    have hrest := ElabSpec.bind hcw'
      (fun carry => ElabSpec.bind (checkTailColOne_elab (cols.getD 35 []) carry) fun tail => ElabSpec.pure (out.1, tail))
    refine ElabSpec.eq hrest ?_
    simp
  · dsimp only [cols] at *
    rw [hcs']
    simp [hcarryNum, hmapTok]
    omega

theorem emitWindowOne_carry_length (cols : List (List Wire)) (n : ℕ) :
    ((emitWindowOne cols).output n).2.length = 1 := by
  unfold emitWindowOne tangentEmitNZ
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]
  rw [checkTailColOne_output]
  simp

theorem tangentWindowNZ1_carry_length (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) (n : ℕ) :
    ((tangentWindowNZ1 a b x k 34).output n).2.length = 1 := by
  unfold tangentWindowNZ1
  exact emitWindowOne_carry_length _ n

theorem emitWindowOne_checked {aff : Prop} (cols : List (List Wire))
    (hc : aff → AffineBuckets cols) :
    Checked aff (emitWindowOne cols) (fun out => AffineList out.1 ∧ AffineList out.2) := by
  unfold emitWindowOne tangentEmitNZ
  refine Checked.bind (emitBucketsOne_checked cols tangentFlags []
    hc (fun _ => by simp [AffineList])) fun out hout => ?_
  refine Checked.bind (checkWindowTok_checked ((cols.drop 7).take 28) (true :: tangentTokRestFlags) out.2
    (fun h => by
      intro x hx
      exact hc h x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    (fun h => (hout h).2)) fun carry hcarry => ?_
  have hcolAff (h : aff) : AffineList (cols.getD 35 []) := by
    intro x hx
    by_cases h35 : 35 < cols.length
    · rw [List.getD_eq_getElem _ _ h35] at hx
      exact (hc h (cols[35]'h35) (List.getElem_mem h35)) x hx
    · rw [List.getD_eq_default _ _ (by omega)] at hx
      cases hx
  refine Checked.bind (checkTailColOne_checked (cols.getD 35 []) carry hcolAff hcarry)
    fun tail htail => ?_
  exact Checked.pure _ (fun h => ⟨(hout h).1, htail h⟩)

theorem emitWindowOne_safe {n : ℕ} (cols : List (List Wire))
    (hc : ReadsBuckets n cols) :
    Safe n (emitWindowOne cols) (fun k out => ReadsList k out.1 ∧ ReadsList k out.2) := by
  unfold emitWindowOne tangentEmitNZ
  refine Safe.bind (emitBucketsOne_safe cols tangentFlags [] hc (by simp [ReadsList])) fun k hk out hout => ?_
  refine Safe.bind (checkWindowTok_safe ((cols.drop 7).take 28) (true :: tangentTokRestFlags) out.2
    (readsBuckets_mono (fun x hx => hc x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) hk) hout.2)
    fun k' hk' carry hcarry => ?_
  have hcolReads : ReadsList n (cols.getD 35 []) := by
    intro x hx
    by_cases h35 : 35 < cols.length
    · rw [List.getD_eq_getElem _ _ h35] at hx
      exact hc (cols[35]'h35) (List.getElem_mem h35) x hx
    · rw [List.getD_eq_default _ _ (by omega)] at hx
      cases hx
  refine Safe.bind (checkTailColOne_safe (cols.getD 35 []) carry
    (readsList_mono hcolReads (le_trans hk hk')) hcarry) fun k'' hk'' tail htail => ?_
  exact Safe.pure _ (fun k3 hk3 =>
    ⟨readsList_mono hout.1 (le_trans (le_trans hk' hk'') hk3),
     readsList_mono htail hk3⟩)

theorem emitBucketsOne_sound_len (env : Environment K) (cols : List (List Wire))
    (flags : List Bool) (carry : List Wire)
    (hlen : flags.length ≤ cols.length) (hflags : FlagsLastOne cols flags) :
    soundJudge env (emitBucketsOne cols flags carry) (fun out =>
      wireSum env carry + bucketValue env (cols.take flags.length) =
        lowValue env out.1 + 2^flags.length * wireSum env out.2 ∧
      out.1.length = flags.length ∧
      out.2.length = emittedFinalCarryOne (cols.map List.length) flags carry.length) := by
  intro n hs
  obtain ⟨hval, hreq⟩ := emitBucketsOne_sound env cols flags carry hlen hflags n hs
  exact ⟨⟨hval.1, hval.2, emitBucketsOne_carry_length cols flags carry n⟩, hreq⟩

theorem emitBucketsOne_complete_len (env : ProverEnvironment K) (cols : List (List Wire))
    (flags : List Bool) (carry : List Wire)
    (hlen : flags.length ≤ cols.length) (hflags : FlagsLastOne cols flags) :
    completeJudge env (emitBucketsOne cols flags carry) (fun out =>
      wireSum env.toEnvironment carry + bucketValue env.toEnvironment (cols.take flags.length) =
        lowValue env.toEnvironment out.1 + 2^flags.length * wireSum env.toEnvironment out.2 ∧
      out.1.length = flags.length ∧
      out.2.length = emittedFinalCarryOne (cols.map List.length) flags carry.length) := by
  intro n hs
  obtain ⟨hval, hreq⟩ := emitBucketsOne_complete env cols flags carry hlen hflags n hs
  exact ⟨⟨hval.1, hval.2, emitBucketsOne_carry_length cols flags carry n⟩, hreq⟩

theorem emitWindowOne_sound (env : Environment K) (cols : List (List Wire))
    (hlen : 7 ≤ cols.length) (hflags : FlagsLastOne cols tangentFlags)
    (hshape : cols.map List.length = tangentNZColShape)
    (htail : (cols.drop 7).drop 28 = (cols.getD 35 []) :: ([] : List Wire) ::
      List.replicate 5 [(1:Wire)])
    (hchecked : ∃ col rest, ((cols.drop 7).take 28) = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧ TokFlagsLastOne rest tangentTokRestFlags ∧
      rest.length = 27) :
    soundJudge env (emitWindowOne cols) (fun out =>
      bucketValue env cols = lowValue env out.1 + 2^cols.length * wireSum env out.2 ∧
      out.1.length = (cols.take 7).length ∧ out.2 = [(1:Wire)]) := by
  unfold emitWindowOne tangentEmitNZ
  refine soundJudge.bind (emitBucketsOne_sound_len env cols tangentFlags [] hlen hflags) fun out0 h0 => ?_
  have hout0len : out0.2.length = 71 := by
    have := h0.2.2
    rw [hshape] at this
    simpa [tangentEmitCarryNumeric] using this
  rcases hchecked with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hrestlen' : tangentTokRestFlags.length = rest.length := by
    rw [tangentTokRestFlags_length, hrestlen]
  have hmapTok : (col.length :: rest.map List.length) = tangentTokShape := by
    have hmap : (((cols.drop 7).take 28).map List.length) = tangentTokShape := by
      dsimp only [tangentTokShape]
      rw [← hshape, List.map_take, List.map_drop]
    rw [hcs] at hmap
    simpa [List.map_cons] using hmap
  have hcarryLenL : checkWindowTokCarryLen (col.length :: rest.map List.length)
      (true :: tangentTokRestFlags) out0.2.length = 5 := by
    rw [hout0len, hmapTok]
    exact tangentTokCarryNumeric
  have hcolslen : cols.length = 42 := by
    have := congrArg List.length hshape
    simp only [List.length_map] at this
    rw [this]; decide
  have h35len : (cols.getD 35 []).length = 1 := by
    rw [getD_length_of_shape cols tangentNZColShape hshape 35 (by rw [hcolslen]; omega)]
    decide
  rw [hcs]
  refine soundJudge.bind (checkWindowTok_sound_len env col rest tangentTokRestFlags out0.2
    hrestlen' hcol hflagsTok 5 hcarryLenL) fun carry hcarry => ?_
  refine soundJudge.bind (checkTailColOne_sound env (cols.getD 35 []) carry h35len
    hcarry.2.2 hcarry.2.1) fun tail htail' => ?_
  refine soundJudge.pure (out0.1, tail) ?_
  dsimp only
  have hzero : wireSum env [] = 0 := by simp [wireSum]
  have h0' := h0.1
  rw [hzero, Nat.zero_add] at h0'
  have htflen : tangentFlags.length = 7 := rfl
  rw [htflen] at h0'
  have htakeLen : (cols.take 7).length = 7 := by rw [List.length_take]; omega
  have hdrop_len : (cols.drop 7).length = 35 := by simp [List.length_drop, hcolslen]
  have htake28len : ((cols.drop 7).take 28).length = 28 := by
    simp [List.length_take, hdrop_len]
  have htake_drop : (cols.drop 7).take 28 ++ (cols.drop 7).drop 28 = cols.drop 7 :=
    List.take_append_drop 28 _
  have htailval : bucketValue env ((cols.drop 7).drop 28) =
      wireSum env (cols.getD 35 []) + 124 := by
    rw [htail]
    change bucketValue env ([cols.getD 35 []] ++ ([] :: List.replicate 5 [(1:Wire)])) = _
    rw [bucketValue_append]
    have hb : bucketValue env ([] :: List.replicate 5 [(1:Wire)]) = 62 :=
      bucketValue_tail_tangent env
    rw [hb]
    simp [bucketValue]
  have htail_sum : wireSum env out0.2 + bucketValue env (cols.drop 7) = 2^35 := by
    have hbapp := bucketValue_append env ((cols.drop 7).take 28) ((cols.drop 7).drop 28)
    rw [← htake_drop, hbapp, ← Nat.add_assoc]
    have hprefrel := hcarry.1
    rw [← hcs, hrestlen] at hprefrel
    rw [hprefrel, htake28len, htailval, ← Nat.mul_add, ← Nat.add_assoc, htail'.2]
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

theorem emitWindowOne_complete (env : ProverEnvironment K) (cols : List (List Wire))
    (hlen : 7 ≤ cols.length) (hflags : FlagsLastOne cols tangentFlags)
    (hshape : cols.map List.length = tangentNZColShape)
    (htail : (cols.drop 7).drop 28 = (cols.getD 35 []) :: ([] : List Wire) ::
      List.replicate 5 [(1:Wire)])
    (hchecked : ∃ col rest, ((cols.drop 7).take 28) = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧ TokFlagsLastOne rest tangentTokRestFlags ∧
      rest.length = 27)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] + bucketValue env.toEnvironment (cols.take 7) =
        lowValue env.toEnvironment low + 2^(cols.take 7).length * wireSum env.toEnvironment carry →
      low.length = (cols.take 7).length →
      2^(cols.drop 7).length ∣
        wireSum env.toEnvironment carry + bucketValue env.toEnvironment (cols.drop 7)) :
    completeJudge env (emitWindowOne cols) (fun out =>
      bucketValue env.toEnvironment cols =
        lowValue env.toEnvironment out.1 + 2^cols.length * wireSum env.toEnvironment out.2 ∧
      out.1.length = (cols.take 7).length ∧ out.2 = [(1:Wire)]) := by
  unfold emitWindowOne tangentEmitNZ
  refine completeJudge.bind (emitBucketsOne_complete_len env cols tangentFlags [] hlen hflags) fun out0 h0 => ?_
  have hout0len : out0.2.length = 71 := by
    have := h0.2.2
    rw [hshape] at this
    simpa [tangentEmitCarryNumeric] using this
  rcases hchecked with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hrestlen' : tangentTokRestFlags.length = rest.length := by
    rw [tangentTokRestFlags_length, hrestlen]
  have hmapTok : (col.length :: rest.map List.length) = tangentTokShape := by
    have hmap : (((cols.drop 7).take 28).map List.length) = tangentTokShape := by
      dsimp only [tangentTokShape]
      rw [← hshape, List.map_take, List.map_drop]
    rw [hcs] at hmap
    simpa [List.map_cons] using hmap
  have hcarryLenL : checkWindowTokCarryLen (col.length :: rest.map List.length)
      (true :: tangentTokRestFlags) out0.2.length = 5 := by
    rw [hout0len, hmapTok]
    exact tangentTokCarryNumeric
  have htakeLen : (cols.take 7).length = 7 := by rw [List.length_take]; omega
  have hcolslen : cols.length = 42 := by
    have := congrArg List.length hshape
    simp only [List.length_map] at this
    rw [this]; decide
  have hzero : wireSum env.toEnvironment [] = 0 := by simp [wireSum]
  have htflen : tangentFlags.length = 7 := rfl
  have hdrop_len : (cols.drop 7).length = 35 := by simp [List.length_drop, hcolslen]
  have htake28len : ((cols.drop 7).take 28).length = 28 := by
    simp [List.length_take, hdrop_len]
  have h35len : (cols.getD 35 []).length = 1 := by
    rw [getD_length_of_shape cols tangentNZColShape hshape 35 (by rw [hcolslen]; omega)]
    decide
  have htailval : bucketValue env.toEnvironment ((cols.drop 7).drop 28) =
      wireSum env.toEnvironment (cols.getD 35 []) + 124 := by
    rw [htail]
    change bucketValue env.toEnvironment ([cols.getD 35 []] ++
      ([] :: List.replicate 5 [(1:Wire)])) = _
    rw [bucketValue_append]
    have hb : bucketValue env.toEnvironment ([] :: List.replicate 5 [(1:Wire)]) = 62 :=
      bucketValue_tail_tangent env.toEnvironment
    rw [hb]
    simp [bucketValue]
  have hRle : bucketValue env.toEnvironment ((cols.drop 7).drop 28) ≤ 125 := by
    rw [htailval]
    have := wireSum_le_length env.toEnvironment (cols.getD 35 [])
    rw [h35len] at this
    omega
  have h01 := h0.1
  rw [hzero, Nat.zero_add, htflen] at h01
  have hdiv_full : 2^35 ∣ wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment (cols.drop 7) := by
    have hd := hdiv out0.1 out0.2 (by simpa [hzero, htakeLen] using h01)
      (by rw [h0.2.1, htflen, htakeLen])
    simpa [hdrop_len] using hd
  have htake_drop : (cols.drop 7).take 28 ++ (cols.drop 7).drop 28 = cols.drop 7 :=
    List.take_append_drop 28 _
  have hdecomp : wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 7) =
      (wireSum env.toEnvironment out0.2 +
        bucketValue env.toEnvironment ((cols.drop 7).take 28)) +
          2^28 * bucketValue env.toEnvironment ((cols.drop 7).drop 28) := by
    calc wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 7)
        = wireSum env.toEnvironment out0.2 +
            bucketValue env.toEnvironment ((cols.drop 7).take 28 ++ (cols.drop 7).drop 28) := by
            rw [htake_drop]
      _ = wireSum env.toEnvironment out0.2 +
            (bucketValue env.toEnvironment ((cols.drop 7).take 28) +
              2^((cols.drop 7).take 28).length *
                bucketValue env.toEnvironment ((cols.drop 7).drop 28)) := by
            rw [bucketValue_append]
      _ = (wireSum env.toEnvironment out0.2 +
            bucketValue env.toEnvironment ((cols.drop 7).take 28)) +
          2^28 * bucketValue env.toEnvironment ((cols.drop 7).drop 28) := by
            rw [htake28len]; ring
  obtain ⟨q, hq⟩ := hdiv_full
  have hdiv_prefix : 2^28 ∣ wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment ((cols.drop 7).take 28) := by
    rw [hdecomp] at hq
    have h35 : (2:ℕ)^35 = 2^28 * 128 := by decide
    have hq' : (wireSum env.toEnvironment out0.2 +
        bucketValue env.toEnvironment ((cols.drop 7).take 28)) +
          2^28 * bucketValue env.toEnvironment ((cols.drop 7).drop 28) =
        2^28 * (128 * q) := by
      rw [hq, h35]; ring
    have hle : 2^28 * bucketValue env.toEnvironment ((cols.drop 7).drop 28) ≤
        2^28 * (128 * q) := by omega
    have hqge : bucketValue env.toEnvironment ((cols.drop 7).drop 28) ≤ 128 * q :=
      Nat.le_of_mul_le_mul_left hle (by positivity)
    use 128 * q - bucketValue env.toEnvironment ((cols.drop 7).drop 28)
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdiv_prefix' : 2^((cols.drop 7).take 28).length ∣ wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment ((cols.drop 7).take 28) := by
    simpa [htake28len] using hdiv_prefix
  have hdivTok : 2^(rest.length + 1) ∣
      wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (col :: rest) := by
    have h := hdiv_prefix'
    rw [htake28len, hcs] at h
    have hlen28 : rest.length + 1 = 28 := by omega
    rw [hlen28]
    exact h
  rw [hcs]
  refine completeJudge.bind (checkWindowTok_complete_len env col rest tangentTokRestFlags out0.2
    hrestlen' hcol hflagsTok 5 hcarryLenL hdivTok) fun carry hcarry => ?_
  have hcarryrel : wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment ((cols.drop 7).take 28) = 2^28 * wireSum env.toEnvironment carry := by
    have h := hcarry.1
    rw [← hcs, hrestlen] at h
    simpa using h
  have hdecomp' : wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 7) =
      2^28 * (wireSum env.toEnvironment carry +
        bucketValue env.toEnvironment ((cols.drop 7).drop 28)) := by
    rw [hdecomp, hcarryrel]; ring
  have hq' : 2^28 * (wireSum env.toEnvironment carry +
      bucketValue env.toEnvironment ((cols.drop 7).drop 28)) = 2^28 * (128 * q) := by
    rw [← hdecomp', hq]
    have h35 : (2:ℕ)^35 = 2^28 * 128 := by decide
    rw [h35]; ring
  have hsumS : wireSum env.toEnvironment carry +
      bucketValue env.toEnvironment ((cols.drop 7).drop 28) = 128 * q :=
    Nat.eq_of_mul_eq_mul_left (by positivity) hq'
  have hcarry_le : wireSum env.toEnvironment carry ≤ 5 := by
    have := wireSum_le_length env.toEnvironment carry
    rw [hcarry.2.2] at this
    exact this
  have hcol_le : wireSum env.toEnvironment (cols.getD 35 []) ≤ 1 := by
    have := wireSum_le_length env.toEnvironment (cols.getD 35 [])
    rw [h35len] at this
    exact this
  have hsum4 : wireSum env.toEnvironment carry + wireSum env.toEnvironment (cols.getD 35 []) = 4 := by
    rw [htailval] at hsumS
    omega
  refine completeJudge.bind (checkTailColOne_complete env (cols.getD 35 []) carry h35len
    hcarry.2.2 hcarry.2.1 hsum4) fun tail htail' => ?_
  refine completeJudge.pure (out0.1, tail) ?_
  dsimp only
  have h0' := h0.1
  rw [hzero, Nat.zero_add, htflen] at h0'
  have htail_sum : wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment (cols.drop 7) = 2^35 := by
    rw [hdecomp', htailval, ← Nat.add_assoc, hsum4]
    norm_num
  constructor
  · calc bucketValue env.toEnvironment cols
        = bucketValue env.toEnvironment (cols.take 7) +
            2^(cols.take 7).length * bucketValue env.toEnvironment (cols.drop 7) :=
            bucketValue_take_drop env.toEnvironment cols 7
      _ = (lowValue env.toEnvironment out0.1 + 2^7 * wireSum env.toEnvironment out0.2) +
            2^7 * bucketValue env.toEnvironment (cols.drop 7) := by rw [h0', htakeLen]
      _ = lowValue env.toEnvironment out0.1 +
            2^7 * (wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 7)) := by ring
      _ = lowValue env.toEnvironment out0.1 + 2^7 * 2^35 := by rw [htail_sum]
      _ = lowValue env.toEnvironment out0.1 +
            2^cols.length * wireSum env.toEnvironment tail := by
            rw [hcolslen, htail', wireSum_oneWire]
            norm_num
  · exact ⟨by rw [h0.2.1, htakeLen]; rfl, htail'⟩

theorem tangentWindowNZ1_checked {aff : Prop} (a b x k : List Wire) (h : ℕ)
    (ha : aff → AffineList a) (hb : aff → AffineList b)
    (hx : aff → AffineList x) (hk : aff → AffineList k) :
    Checked aff (tangentWindowNZ1 a b x k h) (fun out => AffineList out.1 ∧ AffineList out.2) := by
  unfold tangentWindowNZ1
  refine emitWindowOne_checked _ fun h' => ?_
  exact affineBuckets_mergeBuckets
    (affineBuckets_mergeBuckets
      (affineBuckets_tangentPositive a b x k h 42 (ha h') (hb h') (hx h') (hk h'))
      (affineBuckets_complementBuckets
        (affineBuckets_tangentNegative a b x k h 42 (ha h') (hb h') (hx h') (hk h'))))
    affineBuckets_tangentBiasNZ

theorem tangentWindowNZ1_safe {n : ℕ} (a b x k : List Wire) (h : ℕ)
    (ha : ReadsList n a) (hb : ReadsList n b) (hx : ReadsList n x) (hk : ReadsList n k) :
    Safe n (tangentWindowNZ1 a b x k h) (fun m out => ReadsList m out.1 ∧ ReadsList m out.2) := by
  unfold tangentWindowNZ1
  refine emitWindowOne_safe _ ?_
  exact readsBuckets_mergeBuckets
    (readsBuckets_mergeBuckets
      (readsBuckets_tangentPositive a b x k h 42 ha hb hx hk)
      (readsBuckets_complementBuckets
        (readsBuckets_tangentNegative a b x k h 42 ha hb hx hk)))
    readsBuckets_tangentBiasNZ

theorem tangentWindowNZ1_sound (env : Environment K) (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    soundJudge env (tangentWindowNZ1 a b x k 34) (fun out =>
      bucketValue env (signedWindowBuckets (tangentPositive a b x k 34 42)
          (tangentNegative a b x k 34 42) tangentBiasNZBuckets) =
        lowValue env out.1 +
          2^(signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).length * wireSum env out.2 ∧
      out.1.length = ((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).length ∧
      out.2 = [(1:Wire)]) := by
  unfold tangentWindowNZ1
  exact emitWindowOne_sound env _ (by rw [tangentNZ_bucket_length]; omega)
    (tangentNZ_flagsLastOne a b x k 34)
    (tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias]))
    (tangentNZ_tail_after28 a b x k ha hb hx hk)
    (tangentChecked_cons a b x k 34)

theorem tangentWindowNZ1_complete (env : ProverEnvironment K) (a b x k : List Wire)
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
    completeJudge env (tangentWindowNZ1 a b x k 34) (fun out =>
      bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
          (tangentNegative a b x k 34 42) tangentBiasNZBuckets) =
        lowValue env.toEnvironment out.1 +
          2^(signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).length *
            wireSum env.toEnvironment out.2 ∧
      out.1.length = ((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).length ∧
      out.2 = [(1:Wire)]) := by
  unfold tangentWindowNZ1
  exact emitWindowOne_complete env _ (by rw [tangentNZ_bucket_length]; omega)
    (tangentNZ_flagsLastOne a b x k 34)
    (tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias]))
    (tangentNZ_tail_after28 a b x k ha hb hx hk)
    (tangentChecked_cons a b x k 34)
    hdiv

theorem emittedBucketCountOne_allocations (shapes : List ℕ) (flags : List Bool) (carry : ℕ) :
    (emittedBucketCountOne shapes flags carry).allocations = emittedBucketElabOne shapes flags carry := by
  induction shapes generalizing flags carry with
  | nil => rfl
  | cons n ns ih =>
    cases flags with
    | nil => rfl
    | cons flag fs =>
      cases flag <;> simp [emittedBucketCountOne, emittedBucketElabOne, ih]

theorem tangentWindowNZ1_complete_of_window (env : ProverEnvironment K)
    (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36)
    (hwin : bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets) % (2^42) < 2^7) :
    completeJudge env (tangentWindowNZ1 a b x k 34) (fun out =>
      bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
          (tangentNegative a b x k 34 42) tangentBiasNZBuckets) =
        lowValue env.toEnvironment out.1 +
          2^(signedWindowBuckets (tangentPositive a b x k 34 42)
            (tangentNegative a b x k 34 42) tangentBiasNZBuckets).length *
            wireSum env.toEnvironment out.2 ∧
      out.1.length = ((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).length ∧
      out.2 = [(1:Wire)]) := by
  apply tangentWindowNZ1_complete env a b x k ha hb hx hk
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

def tangentWindowCheckedNZ1 (a b x k : List Wire) (h : ℕ) : Circuit K (List Wire × List Wire) := do
  let out ← tangentWindowNZ1 a b x k h
  pure out

def tangentWindowCheckedNZ1Cost (a b x k : List Wire) : Count :=
  let cols := signedWindowBuckets (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) tangentBiasNZBuckets
  emittedBucketCountOne (cols.map List.length) tangentFlags 0 +
    checkWindowTokCount (((cols.drop 7).take 28).map List.length)
      (true :: tangentTokRestFlags)
      (emittedFinalCarryOne (cols.map List.length) tangentFlags 0) + ⟨1, 3⟩

theorem tangentWindowCheckedNZ1_cost (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    CostIs (tangentWindowCheckedNZ1 a b x k 34) (tangentWindowCheckedNZ1Cost a b x k) := by
  unfold tangentWindowCheckedNZ1
  refine costIs_eq (tangentWindowNZ1_cost a b x k ha hb hx hk) ?_
  unfold tangentWindowCheckedNZ1Cost
  dsimp only

def tangentWindowCheckedNZ1CostConst : Count := ⟨1444, 1474⟩

theorem tangentWindowCheckedNZ1Cost_shape (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) :
    tangentWindowCheckedNZ1Cost a b x k = tangentWindowCheckedNZ1CostConst := by
  have hshape := tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
  have hdrop : (((signedWindowBuckets (tangentPositive a b x k 34 42)
        (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).take 28).map List.length =
      tangentTokShape := by
    dsimp only [tangentTokShape]
    rw [← hshape, List.map_take, List.map_drop]
  unfold tangentWindowCheckedNZ1Cost tangentWindowCheckedNZ1CostConst
  dsimp only
  rw [hshape, hdrop, tangentEmitCostNumeric, tangentEmitCarryNumeric, tangentTokCostNumeric]
  decide

theorem tangentWindowCheckedNZ1_elab (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    ElabSpec (tangentWindowCheckedNZ1 a b x k 34) (tangentWindowCheckedNZ1Cost a b x k).allocations := by
  unfold tangentWindowCheckedNZ1
  refine ElabSpec.eq (tangentWindowNZ1_elab a b x k ha hb hx hk) ?_
  unfold tangentWindowCheckedNZ1Cost
  simp [emittedBucketCountOne_allocations, checkWindowTokCount_allocations]

def tangentWindowCheckedNZ1ElabConst : ℕ := tangentWindowCheckedNZ1CostConst.allocations

theorem tangentWindowCheckedNZ1_elab_eq (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) :
    ElabSpec (tangentWindowCheckedNZ1 a b x k 34) tangentWindowCheckedNZ1ElabConst := by
  have hel := tangentWindowCheckedNZ1_elab a b x k ha hb hx hk
  have hshape := tangentWindowCheckedNZ1Cost_shape a b x k ha hb hx hk
  rw [hshape] at hel
  exact hel

theorem tangentWindowCheckedNZ1_checked {aff : Prop} (a b x k : List Wire) (h : ℕ)
    (ha : aff → AffineList a) (hb : aff → AffineList b)
    (hx : aff → AffineList x) (hk : aff → AffineList k) :
    Checked aff (tangentWindowCheckedNZ1 a b x k h)
      (fun out => AffineList out.1 ∧ AffineList out.2) := by
  unfold tangentWindowCheckedNZ1
  exact tangentWindowNZ1_checked a b x k h ha hb hx hk

theorem tangentWindowCheckedNZ1_safe {n : ℕ} (a b x k : List Wire) (h : ℕ)
    (ha : ReadsList n a) (hb : ReadsList n b) (hx : ReadsList n x) (hk : ReadsList n k) :
    Safe n (tangentWindowCheckedNZ1 a b x k h)
      (fun m out => ReadsList m out.1 ∧ ReadsList m out.2) := by
  unfold tangentWindowCheckedNZ1
  exact tangentWindowNZ1_safe a b x k h ha hb hx hk

theorem signedValue_of_bucketValue (env : Environment K) (a b x k : List Wire) (h : ℕ)
    (out : List Wire × List Wire)
    (hval : bucketValue env (signedWindowBuckets (tangentPositive a b x k h 42)
        (tangentNegative a b x k h 42) tangentBiasNZBuckets) =
      lowValue env out.1 +
        2^(signedWindowBuckets (tangentPositive a b x k h 42)
          (tangentNegative a b x k h 42) tangentBiasNZBuckets).length * wireSum env out.2) :
    (bucketValue env (tangentPositive a b x k h 42) : ℤ) -
        bucketValue env (tangentNegative a b x k h 42) +
        bucketValue env tangentBiasNZBuckets =
      (lowValue env out.1 : ℤ) +
        (2 : ℤ)^(signedWindowBuckets (tangentPositive a b x k h 42)
          (tangentNegative a b x k h 42) tangentBiasNZBuckets).length * wireSum env out.2 -
        bucketWeight (tangentNegative a b x k h 42) := by
  have hm := bucketValue_merge env
    (mergeBuckets (tangentPositive a b x k h 42) (complementBuckets (tangentNegative a b x k h 42)))
    tangentBiasNZBuckets
  have hp := bucketValue_merge env (tangentPositive a b x k h 42)
    (complementBuckets (tangentNegative a b x k h 42))
  have hn := bucketValue_complement env (tangentNegative a b x k h 42)
  have hvalZ : (bucketValue env (mergeBuckets
      (mergeBuckets (tangentPositive a b x k h 42) (complementBuckets (tangentNegative a b x k h 42)))
      tangentBiasNZBuckets) : ℤ) =
      (lowValue env out.1 : ℤ) +
        (2 : ℤ)^(mergeBuckets
          (mergeBuckets (tangentPositive a b x k h 42) (complementBuckets (tangentNegative a b x k h 42)))
          tangentBiasNZBuckets).length * wireSum env out.2 := by
    exact_mod_cast hval
  change (bucketValue env (tangentPositive a b x k h 42) : ℤ) -
      bucketValue env (tangentNegative a b x k h 42) + bucketValue env tangentBiasNZBuckets =
    (lowValue env out.1 : ℤ) +
      (2 : ℤ)^(mergeBuckets
        (mergeBuckets (tangentPositive a b x k h 42) (complementBuckets (tangentNegative a b x k h 42)))
        tangentBiasNZBuckets).length * wireSum env out.2 -
      bucketWeight (tangentNegative a b x k h 42)
  omega

end GF2BatchTileTree.HighWindow

end

section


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

/-! ## Fused tangent tail for columns 33, 34, 35

After checking columns 7..32 the carry has length 10 and ends in a literal token.
The remaining nonconstant columns are 33 (7 wires, token), 34 (3 wires, token)
and 35 (1 wire).  The fused tail performs seven weight-1 full adders, three
weight-2 full adders and one weight-4 full adder, then enforces the resulting
seven-variable weighted equation with three quadratic R1CS rows.  It has cost
`⟨11, 14⟩` and enforces
`wireSum carry + wireSum col33 + 2 * wireSum col34 + 4 * wireSum col35 = 16`. -/

private def ctAssertZeroF (e : Wire) : Circuit K Unit := Circuit.assertZero e

private theorem ctAssertZeroF_cost (e : Wire) : CostIs (ctAssertZeroF e) ⟨0, 1⟩ := fun _ => rfl

private theorem ctAssertZeroF_elab (e : Wire) : ElabSpec (ctAssertZeroF e) 0 :=
  ⟨fun _ => rfl, fun _ => trivial⟩

private theorem ctAssertZeroF_checked {aff : Prop} (e : Wire) (hrow : aff → isR1CSRow e) :
    Checked aff (ctAssertZeroF e) (fun _ => True) where
  rank h := fun _ => ⟨hrow h, trivial⟩
  ir _ := trivial
  output _ _ := trivial

private theorem ctAssertZeroF_safe (n : ℕ) (e : Wire) :
    Safe n (ctAssertZeroF e) (fun _ _ => True) :=
  fun _ _ => ⟨fun _ _ => ⟨trivial, trivial⟩, trivial⟩

private theorem ctAssertZeroF_sound (env : Environment K) (e : Wire) :
    soundJudge env (ctAssertZeroF e) (fun _ => e.eval env = 0) := by
  intro n hs
  exact ⟨hs.1, ⟨trivial, trivial⟩⟩

private theorem ctAssertZeroF_complete (env : ProverEnvironment K) (e : Wire)
    (h : e.eval env.toEnvironment = 0) :
    completeJudge env (ctAssertZeroF e) (fun _ => True) := by
  intro n _
  exact ⟨trivial, h, trivial⟩

private theorem list_eq_getD_range {α : Type} [Inhabited α] (xs : List α) :
    xs = (List.range xs.length).map (fun i => xs.getD i default) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hi1]

private theorem wireSum_getD_sum (env : Environment K) (xs : List Wire) :
    wireSum env xs =
      ∑ i ∈ Finset.range xs.length, ((xs.getD i (0 : Wire)).eval env).val := by
  induction xs with
  | nil => simp [wireSum]
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    simp only [wireSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    omega


private theorem fusedTail_bits (x0 x1 x2 x3 x4 x5 x6 : K)
    (h1 : x0 * (x1 + x2 + x3) + (x0 + x1 + x2 + x3) = 0)
    (h2 : x1 * x2 + (1 + x1 + x2 + x4 + x5) = 0)
    (h3 : x4 * x5 + (1 + x6) = 0) :
    x0.val + 2 * x1.val + 2 * x2.val + 2 * x3.val +
      4 * x4.val + 4 * x5.val + 8 * x6.val = 12 := by
  rcases f2_cases x0 with rfl | rfl <;>
    rcases f2_cases x1 with rfl | rfl <;>
    rcases f2_cases x2 with rfl | rfl <;>
    rcases f2_cases x3 with rfl | rfl <;>
    rcases f2_cases x4 with rfl | rfl <;>
    rcases f2_cases x5 with rfl | rfl <;>
    rcases f2_cases x6 with rfl | rfl <;>
    revert h1 h2 h3
  all_goals
    intro h1 h2 h3
    simp only [ZMod.val_zero, ZMod.val_one]
    try norm_num
    try exact absurd h1 (by decide)
    try exact absurd h2 (by decide)
    try exact absurd h3 (by decide)

private theorem fusedTail_bits_rev (x0 x1 x2 x3 x4 x5 x6 : K)
    (h : x0.val + 2 * x1.val + 2 * x2.val + 2 * x3.val +
      4 * x4.val + 4 * x5.val + 8 * x6.val = 12) :
    x0 * (x1 + x2 + x3) + (x0 + x1 + x2 + x3) = 0 ∧
    x1 * x2 + (1 + x1 + x2 + x4 + x5) = 0 ∧
    x4 * x5 + (1 + x6) = 0 := by
  rcases f2_cases x0 with rfl | rfl <;>
    rcases f2_cases x1 with rfl | rfl <;>
    rcases f2_cases x2 with rfl | rfl <;>
    rcases f2_cases x3 with rfl | rfl <;>
    rcases f2_cases x4 with rfl | rfl <;>
    rcases f2_cases x5 with rfl | rfl <;>
    rcases f2_cases x6 with rfl | rfl <;>
    revert h
  all_goals
    intro h
    simp only [ZMod.val_zero, ZMod.val_one] at h
    first | exact absurd h (by decide) | decide


def splitThreeAdders (xs : List Wire) :
    Circuit K (Wire × Wire × Wire × Wire × Wire × Wire) := do
  let sc0 ← fullAdder (xs.getD 0 (0 : Wire)) (xs.getD 1 (0 : Wire)) (xs.getD 2 (0 : Wire))
  let sc1 ← fullAdder (xs.getD 3 (0 : Wire)) (xs.getD 4 (0 : Wire)) (xs.getD 5 (0 : Wire))
  let sc2 ← fullAdder (xs.getD 6 (0 : Wire)) (xs.getD 7 (0 : Wire)) (xs.getD 8 (0 : Wire))
  pure (sc0.1, sc1.1, sc2.1, sc0.2, sc1.2, sc2.2)

theorem splitThreeAdders_cost (xs : List Wire) :
    CostIs (splitThreeAdders xs) ⟨3, 3⟩ := by
  unfold splitThreeAdders
  refine costIs_eq (CostIs.bind (fullAdder_cost _ _ _) fun sc0 =>
    CostIs.bind (fullAdder_cost _ _ _) fun sc1 =>
    CostIs.bind (fullAdder_cost _ _ _) fun sc2 =>
    CostIs.pure _) ?_
  rfl

theorem splitThreeAdders_elab (xs : List Wire) :
    ElabSpec (splitThreeAdders xs) 3 := by
  unfold splitThreeAdders
  exact ElabSpec.eq (ElabSpec.bind (fullAdder_elab _ _ _) fun sc0 =>
    ElabSpec.bind (fullAdder_elab _ _ _) fun sc1 =>
    ElabSpec.bind (fullAdder_elab _ _ _) fun sc2 =>
    ElabSpec.pure _) rfl

private theorem affine_getD_sf {xs : List Wire} (h : AffineList xs) (i : ℕ) :
    Affine (xs.getD i (0 : Wire)) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact affine_const 0

private theorem reads_getD_sf {n : ℕ} {xs : List Wire} (h : ReadsList n xs) (i : ℕ) :
    Reads n (xs.getD i (0 : Wire)) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Reads.const n 0

theorem splitThreeAdders_checked {aff : Prop} (xs : List Wire)
    (hx : aff → AffineList xs) :
    Checked aff (splitThreeAdders xs)
      (fun out => Affine out.1 ∧ Affine out.2.1 ∧ Affine out.2.2.1 ∧
        Affine out.2.2.2.1 ∧ Affine out.2.2.2.2.1 ∧ Affine out.2.2.2.2.2) := by
  unfold splitThreeAdders
  refine Checked.bind (fullAdder_checked _ _ _ (fun h => affine_getD_sf (hx h) 0)
    (fun h => affine_getD_sf (hx h) 1) (fun h => affine_getD_sf (hx h) 2)) fun sc0 h0 => ?_
  refine Checked.bind (fullAdder_checked _ _ _ (fun h => affine_getD_sf (hx h) 3)
    (fun h => affine_getD_sf (hx h) 4) (fun h => affine_getD_sf (hx h) 5)) fun sc1 h1 => ?_
  refine Checked.bind (fullAdder_checked _ _ _ (fun h => affine_getD_sf (hx h) 6)
    (fun h => affine_getD_sf (hx h) 7) (fun h => affine_getD_sf (hx h) 8)) fun sc2 h2 => ?_
  exact Checked.pure _ (fun h => ⟨(h0 h).1, (h1 h).1, (h2 h).1, (h0 h).2, (h1 h).2, (h2 h).2⟩)

theorem splitThreeAdders_safe {n : ℕ} (xs : List Wire) (hx : ReadsList n xs) :
    Safe n (splitThreeAdders xs) (fun k out =>
      Reads k out.1 ∧ Reads k out.2.1 ∧ Reads k out.2.2.1 ∧
      Reads k out.2.2.2.1 ∧ Reads k out.2.2.2.2.1 ∧ Reads k out.2.2.2.2.2) := by
  unfold splitThreeAdders
  refine Safe.bind (fullAdder_safe _ _ _ (reads_getD_sf hx 0) (reads_getD_sf hx 1)
    (reads_getD_sf hx 2)) fun k hk sc0 h0 => ?_
  have hxk : ReadsList k xs := readsList_mono hx hk
  refine Safe.bind (fullAdder_safe _ _ _ (reads_getD_sf hxk 3) (reads_getD_sf hxk 4)
    (reads_getD_sf hxk 5)) fun k' hk' sc1 h1 => ?_
  have hxk' : ReadsList k' xs := readsList_mono hxk hk'
  refine Safe.bind (fullAdder_safe _ _ _ (reads_getD_sf hxk' 6) (reads_getD_sf hxk' 7)
    (reads_getD_sf hxk' 8)) fun k'' hk'' sc2 h2 => ?_
  exact Safe.pure _ (fun k3 hk3 =>
    let hkk3 : k ≤ k3 := le_trans hk' (le_trans hk'' hk3)
    let hk'k3 : k' ≤ k3 := le_trans hk'' hk3
    let hk''k3 : k'' ≤ k3 := hk3
    ⟨(h0.1).mono hkk3, (h1.1).mono hk'k3, (h2.1).mono hk''k3,
     (h0.2).mono hkk3, (h1.2).mono hk'k3, (h2.2).mono hk''k3⟩)

theorem splitThreeAdders_sound (env : Environment K) (xs : List Wire)
    (hlen : xs.length = 9) :
    soundJudge env (splitThreeAdders xs) (fun out =>
      wireSum env xs =
        (out.1.eval env).val + (out.2.1.eval env).val + (out.2.2.1.eval env).val +
          2 * ((out.2.2.2.1.eval env).val + (out.2.2.2.2.1.eval env).val +
            (out.2.2.2.2.2.eval env).val)) := by
  unfold splitThreeAdders
  refine soundJudge.bind (fullAdder_sound env _ _ _) fun sc0 h0 => ?_
  refine soundJudge.bind (fullAdder_sound env _ _ _) fun sc1 h1 => ?_
  refine soundJudge.bind (fullAdder_sound env _ _ _) fun sc2 h2 => ?_
  apply soundJudge.pure
  rw [wireSum_getD_sum env xs, hlen]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  omega

theorem splitThreeAdders_complete (env : ProverEnvironment K) (xs : List Wire)
    (hlen : xs.length = 9) :
    completeJudge env (splitThreeAdders xs) (fun out =>
      wireSum env.toEnvironment xs =
        (out.1.eval env.toEnvironment).val + (out.2.1.eval env.toEnvironment).val +
          (out.2.2.1.eval env.toEnvironment).val +
          2 * ((out.2.2.2.1.eval env.toEnvironment).val +
            (out.2.2.2.2.1.eval env.toEnvironment).val +
            (out.2.2.2.2.2.eval env.toEnvironment).val)) := by
  unfold splitThreeAdders
  refine completeJudge.bind (fullAdder_complete env _ _ _) fun sc0 h0 => ?_
  refine completeJudge.bind (fullAdder_complete env _ _ _) fun sc1 h1 => ?_
  refine completeJudge.bind (fullAdder_complete env _ _ _) fun sc2 h2 => ?_
  apply completeJudge.pure
  rw [wireSum_getD_sum env.toEnvironment xs, hlen]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  omega


private theorem getD_dropLast_lt {xs : List Wire} {i : ℕ} (hi : i < xs.length - 1) :
    xs.dropLast.getD i (0 : Wire) = xs.getD i (0 : Wire) := by
  have hlt : i < xs.dropLast.length := by rw [List.length_dropLast]; omega
  have hlt' : i < xs.length := by omega
  rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt']
  simp

private theorem affineList_appendF {xs ys : List Wire} (hx : AffineList xs)
    (hy : AffineList ys) : AffineList (xs ++ ys) := by
  intro x hxmem
  rw [List.mem_append] at hxmem
  rcases hxmem with h | h
  · exact hx x h
  · exact hy x h

private theorem readsList_appendF {n : ℕ} {xs ys : List Wire} (hx : ReadsList n xs)
    (hy : ReadsList n ys) : ReadsList n (xs ++ ys) := by
  intro x hxmem
  rw [List.mem_append] at hxmem
  rcases hxmem with h | h
  · exact hx x h
  · exact hy x h

private theorem affineList_singletonF {x : Wire} (hx : Affine x) : AffineList [x] := by
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  exact hx

private theorem readsList_singletonF {n : ℕ} {x : Wire} (hx : Reads n x) : ReadsList n [x] := by
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  exact hx

private theorem affineList_getD_F {xs : List Wire} (h : AffineList xs) (i : ℕ) :
    Affine (xs.getD i (0 : Wire)) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact affine_const 0

private theorem readsList_getD_F {n : ℕ} {xs : List Wire} (h : ReadsList n xs) (i : ℕ) :
    Reads n (xs.getD i (0 : Wire)) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Reads.const n 0

private theorem columnRemainder_15 : columnRemainder 15 = 1 := by decide +kernel

private theorem columnCount_15 : columnCount 15 = 7 := by decide +kernel
private theorem columnCount_9 : columnCount 9 = 4 := by decide +kernel
private theorem columnCount_7 : columnCount 7 = 3 := by decide +kernel
private theorem columnCount_3 : columnCount 3 = 1 := by decide +kernel
private theorem columnCount_1 : columnCount 1 = 0 := by decide +kernel

def tailU (col33 carry : List Wire) : List Wire :=
  [carry.getD 0 (0 : Wire), carry.getD 1 (0 : Wire), carry.getD 2 (0 : Wire),
   carry.getD 3 (0 : Wire), carry.getD 4 (0 : Wire), carry.getD 5 (0 : Wire),
   carry.getD 6 (0 : Wire), carry.getD 7 (0 : Wire), carry.getD 8 (0 : Wire),
   col33.getD 0 (0 : Wire), col33.getD 1 (0 : Wire), col33.getD 2 (0 : Wire),
   col33.getD 3 (0 : Wire), col33.getD 4 (0 : Wire), col33.getD 5 (0 : Wire)]

theorem tailU_length (col33 carry : List Wire) : (tailU col33 carry).length = 15 := rfl

def checkTailFused (col33 col34 col35 carry : List Wire) : Circuit K (List Wire) := do
  let one ← compressColumn (tailU col33 carry)
  let x0 := one.1.getD 0 (0 : Wire)
  let b0 := col34.getD 0 (0 : Wire)
  let b1 := col34.getD 1 (0 : Wire)
  let xs : List Wire := [b0, b1] ++ one.2
  let six ← splitThreeAdders xs
  let w := col35.getD 0 (0 : Wire)
  let sc ← fullAdder w six.2.2.2.1 six.2.2.2.2.1
  let x1 := six.1
  let x2 := six.2.1
  let x3 := six.2.2.1
  let x4 := sc.1
  let x5 := six.2.2.2.2.2
  let x6 := sc.2
  ctAssertZeroF (x0 * (x1 + x2 + x3) + (x0 + x1 + x2 + x3))
  ctAssertZeroF (x1 * x2 + ((1 : Wire) + x1 + x2 + x4 + x5))
  ctAssertZeroF (x4 * x5 + ((1 : Wire) + x6))
  pure [(1 : Wire)]

theorem checkTailFused_cost (col33 col34 col35 carry : List Wire) :
    CostIs (checkTailFused col33 col34 col35 carry) ⟨11, 14⟩ := by
  unfold checkTailFused
  refine costIs_eq (CostIs.bind (compressColumn_cost _) fun one =>
    CostIs.bind (splitThreeAdders_cost _) fun six =>
    CostIs.bind (fullAdder_cost _ _ _) fun sc =>
    CostIs.bind (ctAssertZeroF_cost _) fun _ =>
    CostIs.bind (ctAssertZeroF_cost _) fun _ =>
    CostIs.bind (ctAssertZeroF_cost _) fun _ => CostIs.pure _) ?_
  rw [tailU_length]
  norm_num [columnCount_15]
  decide

theorem checkTailFused_elab (col33 col34 col35 carry : List Wire) :
    ElabSpec (checkTailFused col33 col34 col35 carry) 11 := by
  unfold checkTailFused
  refine ElabSpec.eq (l₂ := 11) (ElabSpec.bind (compressColumn_elab _) fun one =>
    ElabSpec.bind (splitThreeAdders_elab _) fun six =>
    ElabSpec.bind (fullAdder_elab _ _ _) fun sc =>
    ElabSpec.bind (ctAssertZeroF_elab _) fun _ =>
    ElabSpec.bind (ctAssertZeroF_elab _) fun _ =>
    ElabSpec.bind (ctAssertZeroF_elab _) fun _ => ElabSpec.pure _) ?_
  rw [tailU_length]
  norm_num [columnCount_15]

theorem checkTailFused_output (col33 col34 col35 carry : List Wire) (n : ℕ) :
    ((checkTailFused col33 col34 col35 carry).output n) = [(1 : Wire)] := by
  unfold checkTailFused
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]


private theorem affineList_consF {x : Wire} {xs : List Wire} (hx : Affine x)
    (hxs : AffineList xs) : AffineList (x :: xs) := by
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | h
  · exact hx
  · exact hxs y h

private theorem affineList_literal15 (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 : Wire)
    (h0 : Affine a0) (h1 : Affine a1) (h2 : Affine a2) (h3 : Affine a3) (h4 : Affine a4)
    (h5 : Affine a5) (h6 : Affine a6) (h7 : Affine a7) (h8 : Affine a8)
    (i0 : Affine b0) (i1 : Affine b1) (i2 : Affine b2) (i3 : Affine b3) (i4 : Affine b4)
    (i5 : Affine b5) :
    AffineList [a0, a1, a2, a3, a4, a5, a6, a7, a8, b0, b1, b2, b3, b4, b5] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

private theorem readsList_literal15 {n : ℕ} (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 : Wire)
    (h0 : Reads n a0) (h1 : Reads n a1) (h2 : Reads n a2) (h3 : Reads n a3) (h4 : Reads n a4)
    (h5 : Reads n a5) (h6 : Reads n a6) (h7 : Reads n a7) (h8 : Reads n a8)
    (i0 : Reads n b0) (i1 : Reads n b1) (i2 : Reads n b2) (i3 : Reads n b3) (i4 : Reads n b4)
    (i5 : Reads n b5) :
    ReadsList n [a0, a1, a2, a3, a4, a5, a6, a7, a8, b0, b1, b2, b3, b4, b5] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

private theorem affineList_tailU {aff : Prop} (col33 carry : List Wire)
    (h33 : aff → AffineList col33) (hc : aff → AffineList carry) :
    aff → AffineList (tailU col33 carry) := by
  intro h
  unfold tailU
  exact affineList_literal15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (affineList_getD_F (hc h) 0) (affineList_getD_F (hc h) 1) (affineList_getD_F (hc h) 2)
    (affineList_getD_F (hc h) 3) (affineList_getD_F (hc h) 4) (affineList_getD_F (hc h) 5)
    (affineList_getD_F (hc h) 6) (affineList_getD_F (hc h) 7) (affineList_getD_F (hc h) 8)
    (affineList_getD_F (h33 h) 0) (affineList_getD_F (h33 h) 1) (affineList_getD_F (h33 h) 2)
    (affineList_getD_F (h33 h) 3) (affineList_getD_F (h33 h) 4) (affineList_getD_F (h33 h) 5)

private theorem readsList_tailU {n : ℕ} (col33 carry : List Wire)
    (h33 : ReadsList n col33) (hc : ReadsList n carry) :
    ReadsList n (tailU col33 carry) := by
  unfold tailU
  exact readsList_literal15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (readsList_getD_F hc 0) (readsList_getD_F hc 1) (readsList_getD_F hc 2)
    (readsList_getD_F hc 3) (readsList_getD_F hc 4) (readsList_getD_F hc 5)
    (readsList_getD_F hc 6) (readsList_getD_F hc 7) (readsList_getD_F hc 8)
    (readsList_getD_F h33 0) (readsList_getD_F h33 1) (readsList_getD_F h33 2)
    (readsList_getD_F h33 3) (readsList_getD_F h33 4) (readsList_getD_F h33 5)

theorem checkTailFused_checked {aff : Prop} (col33 col34 col35 carry : List Wire)
    (h33 : aff → AffineList col33) (h34 : aff → AffineList col34)
    (h35 : aff → AffineList col35) (hc : aff → AffineList carry) :
    Checked aff (checkTailFused col33 col34 col35 carry) (fun out => AffineList out) := by
  unfold checkTailFused
  refine Checked.bind (compressColumn_checked _ (affineList_tailU col33 carry h33 hc))
    fun one hone => ?_
  refine Checked.bind (splitThreeAdders_checked _ (fun h =>
    affineList_appendF
      (affineList_consF (affineList_getD_F (h34 h) 0) (affineList_consF (affineList_getD_F (h34 h) 1) (by intro x hx; cases hx)))
      (hone h).2)) fun six hsix => ?_
  refine Checked.bind (fullAdder_checked _ _ _
    (fun h => affineList_getD_F (h35 h) 0)
    (fun h => (hsix h).2.2.2.1) (fun h => (hsix h).2.2.2.2.1)) fun sc hsc => ?_
  refine Checked.bind (ctAssertZeroF_checked _
    (fun h => isR1CSRow_mul_add (affineList_getD_F (hone h).1 0)
      (affine_add (affine_add (hsix h).1 (hsix h).2.1) (hsix h).2.2.1)
      (affine_add (affine_add (affine_add (affineList_getD_F (hone h).1 0)
        (hsix h).1) (hsix h).2.1) (hsix h).2.2.1))) fun _ _ => ?_
  refine Checked.bind (ctAssertZeroF_checked _
    (fun h => isR1CSRow_mul_add (hsix h).1 (hsix h).2.1
      (affine_add (affine_add (affine_add (affine_add (affine_const 1)
        (hsix h).1) (hsix h).2.1) (hsc h).1) (hsix h).2.2.2.2.2))) fun _ _ => ?_
  refine Checked.bind (ctAssertZeroF_checked _
    (fun h => isR1CSRow_mul_add (hsc h).1 (hsix h).2.2.2.2.2
      (affine_add (affine_const 1) (hsc h).2))) fun _ _ => ?_
  exact Checked.pure _ (fun h => affineList_singletonF (affine_const 1))


private theorem readsList_consF {n : ℕ} {x : Wire} {xs : List Wire} (hx : Reads n x)
    (hxs : ReadsList n xs) : ReadsList n (x :: xs) := by
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | h
  · exact hx
  · exact hxs y h

theorem checkTailFused_safe {n : ℕ} (col33 col34 col35 carry : List Wire)
    (h33 : ReadsList n col33) (h34 : ReadsList n col34)
    (h35 : ReadsList n col35) (hc : ReadsList n carry) :
    Safe n (checkTailFused col33 col34 col35 carry) (fun k out => ReadsList k out) := by
  unfold checkTailFused
  refine Safe.bind (compressColumn_safe _ (readsList_tailU col33 carry h33 hc))
    fun k hk one hone => ?_
  have h34k : ReadsList k col34 := readsList_mono h34 hk
  have hxsk : ReadsList k ([col34.getD 0 (0 : Wire), col34.getD 1 (0 : Wire)] ++ one.2) :=
    readsList_appendF
      (readsList_consF (readsList_getD_F h34k 0)
        (readsList_consF (readsList_getD_F h34k 1) (by intro x hx; cases hx)))
      (hone.2)
  refine Safe.bind (splitThreeAdders_safe _ hxsk) fun k' hk' six hsix => ?_
  have h35k' : ReadsList k' col35 := readsList_mono (readsList_mono h35 hk) hk'
  refine Safe.bind (fullAdder_safe _ _ _
    (readsList_getD_F h35k' 0)
    (hsix.2.2.2.1)
    (hsix.2.2.2.2.1)) fun k'' hk'' sc hsc => ?_
  refine Safe.bind (ctAssertZeroF_safe k'' _) fun k3 hk3 _ _ => ?_
  refine Safe.bind (ctAssertZeroF_safe k3 _) fun k4 hk4 _ _ => ?_
  refine Safe.bind (ctAssertZeroF_safe k4 _) fun k5 hk5 _ _ => ?_
  exact Safe.pure _ (fun k6 _ => readsList_singletonF (Reads.const k6 1))


private theorem wireSum_dropLast_eq (env : Environment K) (xs : List Wire) (n : ℕ)
    (hlen : xs.length = n + 1) :
    wireSum env xs.dropLast =
      ∑ i ∈ Finset.range n, ((xs.getD i (0 : Wire)).eval env).val := by
  rw [wireSum_getD_sum env xs.dropLast, List.length_dropLast, hlen]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  rw [getD_dropLast_lt (by omega)]

private theorem wireSum_len_one (env : Environment K) {xs : List Wire} (h : xs.length = 1) :
    wireSum env xs = ((xs.getD 0 (0 : Wire)).eval env).val := by
  cases xs with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp [wireSum]
    | cons _ _ => simp at h

private theorem wireSum_token_getD (env : Environment K) (xs : List Wire) (n : ℕ)
    (hlen : xs.length = n + 1) (htok : TokenEnd xs) :
    wireSum env xs =
      (∑ i ∈ Finset.range n, ((xs.getD i (0 : Wire)).eval env).val) + 1 := by
  rw [wireSum_token env xs htok, wireSum_dropLast_eq env xs n hlen]

private theorem wireSum_u15 (env : Environment K) (col33 carry : List Wire)
    (hc : carry.length = 10) (h33 : col33.length = 7) :
    wireSum env (tailU col33 carry)
      = wireSum env carry.dropLast + wireSum env col33.dropLast := by
  unfold tailU
  rw [wireSum_dropLast_eq env carry 9 (by omega), wireSum_dropLast_eq env col33 6 (by omega)]
  simp only [wireSum, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  omega


private theorem compressColumn15_sound (env : Environment K) (xs : List Wire)
    (hlen : xs.length = 15) :
    soundJudge env (compressColumn xs) (fun out =>
      wireSum env xs = wireSum env out.1 + 2 * wireSum env out.2 ∧
      out.1.length = 1 ∧ out.2.length = 7) := by
  intro n hs
  obtain ⟨hval, hreq⟩ := compressColumn_sound env xs n hs
  refine ⟨⟨hval.1, ?_, ?_⟩, hreq⟩
  · rw [compressColumn_remainder_length, hlen, columnRemainder_15]
  · rw [compressColumn_carry_length, hlen, columnCount_15]

private theorem compressColumn15_complete (env : ProverEnvironment K) (xs : List Wire)
    (hlen : xs.length = 15) :
    completeJudge env (compressColumn xs) (fun out =>
      wireSum env.toEnvironment xs =
        wireSum env.toEnvironment out.1 + 2 * wireSum env.toEnvironment out.2 ∧
      out.1.length = 1 ∧ out.2.length = 7) := by
  intro n hw
  obtain ⟨hval, hreq⟩ := compressColumn_complete env xs n hw
  refine ⟨⟨hval.1, ?_, ?_⟩, hreq⟩
  · rw [compressColumn_remainder_length, hlen, columnRemainder_15]
  · rw [compressColumn_carry_length, hlen, columnCount_15]


theorem checkTailFused_sound (env : Environment K)
    (col33 col34 col35 carry : List Wire)
    (h33 : col33.length = 7) (h34 : col34.length = 3) (h35 : col35.length = 1)
    (hc : carry.length = 10)
    (ht33 : TokenEnd col33) (ht34 : TokenEnd col34) (htc : TokenEnd carry) :
    soundJudge env (checkTailFused col33 col34 col35 carry) (fun out =>
      out = [(1 : Wire)] ∧
      wireSum env carry + wireSum env col33 + 2 * wireSum env col34 +
        4 * wireSum env col35 = 16) := by
  unfold checkTailFused
  refine soundJudge.bind (compressColumn15_sound env (tailU col33 carry) (by rw [tailU_length])) fun one hone => ?_
  have hone1 := hone.1
  have honeL := hone.2.1
  have honeC := hone.2.2
  refine soundJudge.bind (splitThreeAdders_sound env
    ([col34.getD 0 (0 : Wire), col34.getD 1 (0 : Wire)] ++ one.2)
    (by simp [honeC])) fun six hsix => ?_
  refine soundJudge.bind (fullAdder_sound env (col35.getD 0 (0 : Wire))
    six.2.2.2.1 six.2.2.2.2.1) fun sc hsc => ?_
  refine soundJudge.bind (ctAssertZeroF_sound env
    ((one.1.getD 0 (0 : Wire)) * (six.1 + six.2.1 + six.2.2.1) +
      ((one.1.getD 0 (0 : Wire)) + six.1 + six.2.1 + six.2.2.1))) fun _ hz1 => ?_
  refine soundJudge.bind (ctAssertZeroF_sound env
    (six.1 * six.2.1 + ((1 : Wire) + six.1 + six.2.1 + sc.1 + six.2.2.2.2.2))) fun _ hz2 => ?_
  refine soundJudge.bind (ctAssertZeroF_sound env
    (sc.1 * six.2.2.2.2.2 + ((1 : Wire) + sc.2))) fun _ hz3 => ?_
  apply soundJudge.pure
  constructor
  · rfl
  · let x0 : K := ((one.1.getD 0 (0 : Wire)).eval env)
    let x1 : K := (six.1.eval env)
    let x2 : K := (six.2.1.eval env)
    let x3 : K := (six.2.2.1.eval env)
    let x4 : K := (sc.1.eval env)
    let x5 : K := (six.2.2.2.2.2.eval env)
    let x6 : K := (sc.2.eval env)
    have h1 : x0 * (x1 + x2 + x3) + (x0 + x1 + x2 + x3) = 0 := by
      simpa [x0, x1, x2, x3, Expression.eval] using hz1
    have h2 : x1 * x2 + (1 + x1 + x2 + x4 + x5) = 0 := by
      simpa [x1, x2, x4, x5, Expression.eval] using hz2
    have h3 : x4 * x5 + (1 + x6) = 0 := by
      simpa [x4, x5, x6, Expression.eval] using hz3
    have hbits := fusedTail_bits x0 x1 x2 x3 x4 x5 x6 h1 h2 h3
    have hcarry_exp : wireSum env carry =
        ((carry.getD 0 (0 : Wire)).eval env).val +
        ((carry.getD 1 (0 : Wire)).eval env).val +
        ((carry.getD 2 (0 : Wire)).eval env).val +
        ((carry.getD 3 (0 : Wire)).eval env).val +
        ((carry.getD 4 (0 : Wire)).eval env).val +
        ((carry.getD 5 (0 : Wire)).eval env).val +
        ((carry.getD 6 (0 : Wire)).eval env).val +
        ((carry.getD 7 (0 : Wire)).eval env).val +
        ((carry.getD 8 (0 : Wire)).eval env).val + 1 := by
      rw [wireSum_token_getD env carry 9 (by omega) htc]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h33_exp : wireSum env col33 =
        ((col33.getD 0 (0 : Wire)).eval env).val +
        ((col33.getD 1 (0 : Wire)).eval env).val +
        ((col33.getD 2 (0 : Wire)).eval env).val +
        ((col33.getD 3 (0 : Wire)).eval env).val +
        ((col33.getD 4 (0 : Wire)).eval env).val +
        ((col33.getD 5 (0 : Wire)).eval env).val + 1 := by
      rw [wireSum_token_getD env col33 6 (by omega) ht33]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h34_exp : wireSum env col34 =
        ((col34.getD 0 (0 : Wire)).eval env).val +
        ((col34.getD 1 (0 : Wire)).eval env).val + 1 := by
      rw [wireSum_token_getD env col34 2 (by omega) ht34]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h35_exp : wireSum env col35 = ((col35.getD 0 (0 : Wire)).eval env).val :=
      wireSum_len_one env h35
    have hu_eq := wireSum_u15 env col33 carry hc h33
    have hone1v : wireSum env one.1 = x0.val := by
      rw [wireSum_len_one env honeL]
    have hA : ((carry.getD 0 (0 : Wire)).eval env).val +
        ((carry.getD 1 (0 : Wire)).eval env).val +
        ((carry.getD 2 (0 : Wire)).eval env).val +
        ((carry.getD 3 (0 : Wire)).eval env).val +
        ((carry.getD 4 (0 : Wire)).eval env).val +
        ((carry.getD 5 (0 : Wire)).eval env).val +
        ((carry.getD 6 (0 : Wire)).eval env).val +
        ((carry.getD 7 (0 : Wire)).eval env).val +
        ((carry.getD 8 (0 : Wire)).eval env).val +
        (((col33.getD 0 (0 : Wire)).eval env).val +
        ((col33.getD 1 (0 : Wire)).eval env).val +
        ((col33.getD 2 (0 : Wire)).eval env).val +
        ((col33.getD 3 (0 : Wire)).eval env).val +
        ((col33.getD 4 (0 : Wire)).eval env).val +
        ((col33.getD 5 (0 : Wire)).eval env).val) =
        x0.val + 2 * wireSum env one.2 := by
      have hcu := wireSum_dropLast_eq env carry 9 (by omega)
      have h33u := wireSum_dropLast_eq env col33 6 (by omega)
      have h1' := hone1
      rw [hu_eq, hcu, h33u, hone1v] at h1'
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1'
      omega
    have hB : ((col34.getD 0 (0 : Wire)).eval env).val +
        ((col34.getD 1 (0 : Wire)).eval env).val + wireSum env one.2 =
        (six.1.eval env).val + (six.2.1.eval env).val + (six.2.2.1.eval env).val +
          2 * ((six.2.2.2.1.eval env).val + (six.2.2.2.2.1.eval env).val +
            (six.2.2.2.2.2.eval env).val) := by
      have hxs : wireSum env ([col34.getD 0 (0 : Wire), col34.getD 1 (0 : Wire)] ++ one.2) =
          ((col34.getD 0 (0 : Wire)).eval env).val +
            ((col34.getD 1 (0 : Wire)).eval env).val + wireSum env one.2 := by
        simp [wireSum, wireSum_append, Nat.add_assoc]
      rw [← hxs]
      exact hsix
    have hFa : ((col35.getD 0 (0 : Wire)).eval env).val +
        (six.2.2.2.1.eval env).val + (six.2.2.2.2.1.eval env).val =
        (sc.1.eval env).val + 2 * (sc.2.eval env).val := hsc
    have hx0 : x0.val = ((one.1.getD 0 (0 : Wire)).eval env).val := rfl
    have hx1 : x1.val = (six.1.eval env).val := rfl
    have hx2 : x2.val = (six.2.1.eval env).val := rfl
    have hx3 : x3.val = (six.2.2.1.eval env).val := rfl
    have hx4 : x4.val = (sc.1.eval env).val := rfl
    have hx5 : x5.val = (six.2.2.2.2.2.eval env).val := rfl
    have hx6 : x6.val = (sc.2.eval env).val := rfl
    rw [hcarry_exp, h33_exp, h34_exp, h35_exp]
    omega

theorem checkTailFused_complete (env : ProverEnvironment K)
    (col33 col34 col35 carry : List Wire)
    (h33 : col33.length = 7) (h34 : col34.length = 3) (h35 : col35.length = 1)
    (hc : carry.length = 10)
    (ht33 : TokenEnd col33) (ht34 : TokenEnd col34) (htc : TokenEnd carry)
    (hsum : wireSum env.toEnvironment carry + wireSum env.toEnvironment col33 +
      2 * wireSum env.toEnvironment col34 + 4 * wireSum env.toEnvironment col35 = 16) :
    completeJudge env (checkTailFused col33 col34 col35 carry)
      (fun out => out = [(1 : Wire)]) := by
  unfold checkTailFused
  refine completeJudge.bind (compressColumn15_complete env (tailU col33 carry) (by rw [tailU_length])) fun one hone => ?_
  have hone1 := hone.1
  have honeL := hone.2.1
  have honeC := hone.2.2
  refine completeJudge.bind (splitThreeAdders_complete env
    ([col34.getD 0 (0 : Wire), col34.getD 1 (0 : Wire)] ++ one.2)
    (by simp [honeC])) fun six hsix => ?_
  refine completeJudge.bind (fullAdder_complete env (col35.getD 0 (0 : Wire))
    six.2.2.2.1 six.2.2.2.2.1) fun sc hsc => ?_
  let x0 : K := ((one.1.getD 0 (0 : Wire)).eval env.toEnvironment)
  let x1 : K := (six.1.eval env.toEnvironment)
  let x2 : K := (six.2.1.eval env.toEnvironment)
  let x3 : K := (six.2.2.1.eval env.toEnvironment)
  let x4 : K := (sc.1.eval env.toEnvironment)
  let x5 : K := (six.2.2.2.2.2.eval env.toEnvironment)
  let x6 : K := (sc.2.eval env.toEnvironment)
  have hcarry_exp : wireSum env.toEnvironment carry =
      ((carry.getD 0 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 1 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 2 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 3 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 4 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 5 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 6 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 7 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 8 (0 : Wire)).eval env.toEnvironment).val + 1 := by
    rw [wireSum_token_getD env.toEnvironment carry 9 (by omega) htc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h33_exp : wireSum env.toEnvironment col33 =
      ((col33.getD 0 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 1 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 2 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 3 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 4 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 5 (0 : Wire)).eval env.toEnvironment).val + 1 := by
    rw [wireSum_token_getD env.toEnvironment col33 6 (by omega) ht33]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h34_exp : wireSum env.toEnvironment col34 =
      ((col34.getD 0 (0 : Wire)).eval env.toEnvironment).val +
      ((col34.getD 1 (0 : Wire)).eval env.toEnvironment).val + 1 := by
    rw [wireSum_token_getD env.toEnvironment col34 2 (by omega) ht34]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h35_exp : wireSum env.toEnvironment col35 =
      ((col35.getD 0 (0 : Wire)).eval env.toEnvironment).val :=
    wireSum_len_one env.toEnvironment h35
  have hu_eq := wireSum_u15 env.toEnvironment col33 carry hc h33
  have hone1v : wireSum env.toEnvironment one.1 = x0.val := by
    rw [wireSum_len_one env.toEnvironment honeL]
  have hA : ((carry.getD 0 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 1 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 2 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 3 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 4 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 5 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 6 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 7 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 8 (0 : Wire)).eval env.toEnvironment).val +
      (((col33.getD 0 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 1 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 2 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 3 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 4 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 5 (0 : Wire)).eval env.toEnvironment).val) =
      x0.val + 2 * wireSum env.toEnvironment one.2 := by
    have hcu := wireSum_dropLast_eq env.toEnvironment carry 9 (by omega)
    have h33u := wireSum_dropLast_eq env.toEnvironment col33 6 (by omega)
    have h1' := hone1
    rw [hu_eq, hcu, h33u, hone1v] at h1'
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1'
    omega
  have hB : ((col34.getD 0 (0 : Wire)).eval env.toEnvironment).val +
      ((col34.getD 1 (0 : Wire)).eval env.toEnvironment).val +
      wireSum env.toEnvironment one.2 =
      (six.1.eval env.toEnvironment).val + (six.2.1.eval env.toEnvironment).val +
        (six.2.2.1.eval env.toEnvironment).val +
        2 * ((six.2.2.2.1.eval env.toEnvironment).val +
          (six.2.2.2.2.1.eval env.toEnvironment).val +
          (six.2.2.2.2.2.eval env.toEnvironment).val) := by
    have hxs : wireSum env.toEnvironment
        ([col34.getD 0 (0 : Wire), col34.getD 1 (0 : Wire)] ++ one.2) =
        ((col34.getD 0 (0 : Wire)).eval env.toEnvironment).val +
          ((col34.getD 1 (0 : Wire)).eval env.toEnvironment).val +
          wireSum env.toEnvironment one.2 := by
      simp [wireSum, wireSum_append, Nat.add_assoc]
    rw [← hxs]
    exact hsix
  have hFa : ((col35.getD 0 (0 : Wire)).eval env.toEnvironment).val +
      (six.2.2.2.1.eval env.toEnvironment).val +
      (six.2.2.2.2.1.eval env.toEnvironment).val =
      (sc.1.eval env.toEnvironment).val + 2 * (sc.2.eval env.toEnvironment).val := hsc
  have hx0 : x0.val = ((one.1.getD 0 (0 : Wire)).eval env.toEnvironment).val := rfl
  have hx1 : x1.val = (six.1.eval env.toEnvironment).val := rfl
  have hx2 : x2.val = (six.2.1.eval env.toEnvironment).val := rfl
  have hx3 : x3.val = (six.2.2.1.eval env.toEnvironment).val := rfl
  have hx4 : x4.val = (sc.1.eval env.toEnvironment).val := rfl
  have hx5 : x5.val = (six.2.2.2.2.2.eval env.toEnvironment).val := rfl
  have hx6 : x6.val = (sc.2.eval env.toEnvironment).val := rfl
  have hV : x0.val + 2 * x1.val + 2 * x2.val + 2 * x3.val +
      4 * x4.val + 4 * x5.val + 8 * x6.val = 12 := by
    have hS := hsum
    rw [hcarry_exp, h33_exp, h34_exp, h35_exp] at hS
    omega
  obtain ⟨h1, h2, h3⟩ := fusedTail_bits_rev x0 x1 x2 x3 x4 x5 x6 hV
  have hz1 : ((one.1.getD 0 (0 : Wire)) * (six.1 + six.2.1 + six.2.2.1) +
      ((one.1.getD 0 (0 : Wire)) + six.1 + six.2.1 + six.2.2.1)).eval env.toEnvironment = 0 := by
    simpa [x0, x1, x2, x3, Expression.eval] using h1
  have hz2 : (six.1 * six.2.1 +
      ((1 : Wire) + six.1 + six.2.1 + sc.1 + six.2.2.2.2.2)).eval env.toEnvironment = 0 := by
    simpa [x1, x2, x4, x5, Expression.eval] using h2
  have hz3 : (sc.1 * six.2.2.2.2.2 + ((1 : Wire) + sc.2)).eval env.toEnvironment = 0 := by
    simpa [x4, x5, x6, Expression.eval] using h3
  refine completeJudge.bind (ctAssertZeroF_complete env _ hz1) fun _ _ => ?_
  refine completeJudge.bind (ctAssertZeroF_complete env _ hz2) fun _ _ => ?_
  refine completeJudge.bind (ctAssertZeroF_complete env _ hz3) fun _ _ => ?_
  exact completeJudge.pure _ rfl

-- placeholder
end GF2BatchTileTree.HighWindow

end
