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
import Solution.BabyJubJubScalarMulGF2.TangentWindowNZ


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

/-! ## Constant-one peeling in checked window columns -/

def TokenEnd (xs : List Wire) : Prop := xs.dropLast ++ [(1 : Wire)] = xs

theorem wireSum_oneWire_tok (env : Environment K) :
    wireSum env [(1 : Wire)] = 1 := by
  simp [wireSum]
  change (ZMod.val (1 : K)) = 1
  decide

theorem wireSum_append_one_tok (env : Environment K) (xs : List Wire) :
    wireSum env (xs ++ [(1 : Wire)]) = wireSum env xs + 1 := by
  rw [wireSum_append, wireSum_oneWire_tok]

theorem wireSum_append_singleton_tok (env : Environment K) (xs : List Wire) (a : Wire) :
    wireSum env (xs ++ [a]) = wireSum env xs + (a.eval env).val := by
  rw [wireSum_append]
  simp [wireSum]

theorem wireSum_token (env : Environment K) (xs : List Wire) (h : TokenEnd xs) :
    wireSum env xs = wireSum env xs.dropLast + 1 := by
  calc wireSum env xs = wireSum env (xs.dropLast ++ [(1 : Wire)]) := by rw [h]
    _ = wireSum env xs.dropLast + 1 := wireSum_append_one_tok env _

theorem wireSum_getD_le_two (env : Environment K) (xs : List Wire) (h : xs.length ≤ 2) :
    wireSum env xs = (xs.getD 0 (0 : Wire) |> Expression.eval env).val +
      (xs.getD 1 (0 : Wire) |> Expression.eval env).val := by
  cases xs with
  | nil => simp [wireSum, Expression.eval]
  | cons a xs =>
    cases xs with
    | nil => simp [wireSum, Expression.eval]
    | cons b xs =>
      cases xs with
      | nil => simp [wireSum]
      | cons c xs => simp at h

private theorem getD_one_of_ne_two {xs : List Wire} (hle : xs.length ≤ 2)
    (hne : xs.length ≠ 2) : xs.getD 1 (0 : Wire) = (0 : Wire) := by
  by_cases h : 1 < xs.length
  · have hge : 2 ≤ xs.length := by omega
    have : xs.length = 2 := by omega
    exact (hne this).elim
  · rw [List.getD_eq_default _ _ (by omega)]

private theorem f2_val_add_eq_one {a b : K} (h : a + b = 1) : a.val + b.val = 1 := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl
  all_goals revert h
  all_goals decide

private theorem f2_add_eq_one_of_val {a b : K} (h : a.val + b.val = 1) : a + b = 1 := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl
  all_goals revert h
  all_goals decide

private theorem dropLast_append_one_tok (xs : List Wire) :
    (xs ++ [(1 : Wire)]).dropLast ++ [(1 : Wire)] = xs ++ [(1 : Wire)] := by
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp

private theorem affineList_getD_tok {xs : List Wire} (h : AffineList xs) (i : ℕ) :
    Affine (xs.getD i (0 : Wire)) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact affine_const 0

private theorem readsList_getD_tok {n : ℕ} {xs : List Wire} (h : ReadsList n xs) (i : ℕ) :
    Reads n (xs.getD i (0 : Wire)) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Reads.const n 0

private theorem affineList_append_tok {xs ys : List Wire} (hx : AffineList xs)
    (hy : AffineList ys) : AffineList (xs ++ ys) := by
  intro x hxmem
  simp only [List.mem_append] at hxmem
  rcases hxmem with h | h
  · exact hx x h
  · exact hy x h

private theorem readsList_append_tok {n : ℕ} {xs ys : List Wire} (hx : ReadsList n xs)
    (hy : ReadsList n ys) : ReadsList n (xs ++ ys) := by
  intro x hxmem
  simp only [List.mem_append] at hxmem
  rcases hxmem with h | h
  · exact hx x h
  · exact hy x h

private theorem affineList_singleton_tok {x : Wire} (hx : Affine x) : AffineList [x] := by
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  exact hx

private theorem readsList_singleton_tok {n : ℕ} {x : Wire} (hx : Reads n x) : ReadsList n [x] := by
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  exact hx

def checkTailThreeTok (carry : List Wire) : Circuit K (List Wire) := do
  let a := carry.getD 0 (0 : Wire)
  let b := carry.getD 1 (0 : Wire)
  assertEqWire (a + b) (1 : Wire)
  pure [(1 : Wire)]

theorem checkTailThreeTok_cost (carry : List Wire) :
    CostIs (checkTailThreeTok carry) ⟨0, 1⟩ := by
  unfold checkTailThreeTok
  exact costIs_eq (CostIs.bind (assertEqWire_cost _ _) fun _ => CostIs.pure _) (by rfl)

theorem checkTailThreeTok_output (carry : List Wire) (n : ℕ) :
    ((checkTailThreeTok carry).output n) = [(1 : Wire)] := rfl

theorem checkTailThreeTok_elab (carry : List Wire) : ElabSpec (checkTailThreeTok carry) 0 := by
  unfold checkTailThreeTok
  exact ElabSpec.eq (ElabSpec.bind (assertEqWire_elab _ _) fun _ => ElabSpec.pure _) rfl

theorem checkTailThreeTok_checked {aff : Prop} (carry : List Wire)
    (hc : aff → AffineList carry) :
    Checked aff (checkTailThreeTok carry) (fun out => AffineList out) := by
  unfold checkTailThreeTok
  refine Checked.bind (assertEqWire_checked
    ((carry.getD 0 (0 : Wire)) + (carry.getD 1 (0 : Wire))) (1 : Wire)
    (fun h => affine_add (affineList_getD_tok (hc h) 0) (affineList_getD_tok (hc h) 1))
    (fun _ => affine_const 1)) fun _ _ => ?_
  exact Checked.pure _ (fun h => affineList_singleton_tok (affine_const 1))

theorem checkTailThreeTok_safe {n : ℕ} (carry : List Wire) :
    Safe n (checkTailThreeTok carry) (fun k out => ReadsList k out) := by
  unfold checkTailThreeTok
  refine Safe.bind (assertEqWire_safe n _ _) fun k _ _ _ => ?_
  exact Safe.pure _ (fun k' _ => readsList_singleton_tok (Reads.const k' 1))

private theorem oneWire_eval_val_tok (env : Environment K) :
    ((1 : Wire).eval env).val = 1 := by
  have := wireSum_oneWire_tok env
  simpa [wireSum] using this

private theorem token_last_eq_one {a b c : Wire} (h : TokenEnd [a, b, c]) : c = (1 : Wire) := by
  have hc := congrArg (fun l => l.getD 2 (0 : Wire)) h
  simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ] at hc
  exact hc.symm

theorem checkTailThreeTok_sound (env : Environment K) (carry : List Wire)
    (hlen : carry.length = 3) (htok : TokenEnd carry) :
    soundJudge env (checkTailThreeTok carry) (fun out =>
      out = [(1 : Wire)] ∧ wireSum env carry = 2) := by
  cases carry with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b u =>
      cases u with
      | nil => simp at hlen
      | cons c v =>
        cases v with
        | nil =>
          unfold checkTailThreeTok
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
          refine soundJudge.bind (assertEqWire_sound env (a + b) (1 : Wire)) fun _ heq => ?_
          apply soundJudge.pure
          have hc : c = (1 : Wire) := token_last_eq_one htok
          have h2 : a.eval env + b.eval env = 1 := by
            have := heq
            simpa [Expression.eval] using this
          have hv : (a.eval env).val + (b.eval env).val = 1 := f2_val_add_eq_one h2
          constructor
          · rfl
          · simp [wireSum, hc, oneWire_eval_val_tok env]
            omega
        | cons d v => simp at hlen

theorem checkTailThreeTok_complete (env : ProverEnvironment K) (carry : List Wire)
    (hlen : carry.length = 3) (htok : TokenEnd carry)
    (hsum : wireSum env.toEnvironment carry = 2) :
    completeJudge env (checkTailThreeTok carry) (fun out => out = [(1 : Wire)]) := by
  cases carry with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b u =>
      cases u with
      | nil => simp at hlen
      | cons c v =>
        cases v with
        | nil =>
          unfold checkTailThreeTok
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
          have hc : c = (1 : Wire) := token_last_eq_one htok
          have hv : (a.eval env.toEnvironment).val + (b.eval env.toEnvironment).val = 1 := by
            have hs := hsum
            simp [wireSum, hc, oneWire_eval_val_tok env.toEnvironment] at hs
            omega
          have heq : (a + b).eval env.toEnvironment = (1 : Wire).eval env.toEnvironment := by
            have h := f2_add_eq_one_of_val hv
            simpa [Expression.eval] using h
          refine completeJudge.bind (assertEqWire_complete env _ _ heq) fun _ _ => ?_
          apply completeJudge.pure
          rfl
        | cons d v => simp at hlen

def checkColumnK1 (col carry : List Wire) : Circuit K (List Wire) := do
  let one ← compressColumn (col ++ carry)
  let a := one.1.getD 0 (0 : Wire)
  let b := one.1.getD 1 (0 : Wire)
  assertEqWire (a + b) (1 : Wire)
  pure (one.2 ++ [(1 : Wire)])

def checkColumnK2 (col carry : List Wire) : Circuit K (List Wire) := do
  let one ← compressColumn (col ++ carry)
  let a := one.1.getD 0 (0 : Wire)
  let b := one.1.getD 1 (0 : Wire)
  assertEqWire a b
  let extra := if one.1.length = 2 then [a] else []
  pure (one.2 ++ extra ++ [(1 : Wire)])

def checkColumnTokCount (n : ℕ) : Count := ⟨columnCount n, columnCount n + 1⟩

def checkColumnK1OutLen (n : ℕ) : ℕ := columnCount n + 1

def checkColumnK2OutLen (n : ℕ) : ℕ :=
  columnCount n + (if columnRemainder n = 2 then 2 else 1)

theorem checkColumnK1_cost (col carry : List Wire) :
    CostIs (checkColumnK1 col carry) (checkColumnTokCount (col ++ carry).length) := by
  unfold checkColumnK1 checkColumnTokCount
  refine costIs_eq (CostIs.bind (compressColumn_cost (col ++ carry)) fun one =>
    CostIs.bind (assertEqWire_cost _ _) fun _ => CostIs.pure _) ?_
  rfl

theorem checkColumnK2_cost (col carry : List Wire) :
    CostIs (checkColumnK2 col carry) (checkColumnTokCount (col ++ carry).length) := by
  unfold checkColumnK2 checkColumnTokCount
  refine costIs_eq (CostIs.bind (compressColumn_cost (col ++ carry)) fun one =>
    CostIs.bind (assertEqWire_cost _ _) fun _ => CostIs.pure _) ?_
  rfl

theorem checkColumnK1_elab (col carry : List Wire) :
    ElabSpec (checkColumnK1 col carry) (columnCount (col ++ carry).length) := by
  unfold checkColumnK1
  refine ElabSpec.eq (ElabSpec.bind (compressColumn_elab (col ++ carry)) fun one =>
    ElabSpec.bind (assertEqWire_elab _ _) fun _ => ElabSpec.pure _) ?_
  simp [Nat.add_assoc]

theorem checkColumnK2_elab (col carry : List Wire) :
    ElabSpec (checkColumnK2 col carry) (columnCount (col ++ carry).length) := by
  unfold checkColumnK2
  refine ElabSpec.eq (ElabSpec.bind (compressColumn_elab (col ++ carry)) fun one =>
    ElabSpec.bind (assertEqWire_elab _ _) fun _ => ElabSpec.pure _) ?_
  simp [Nat.add_assoc]

theorem checkColumnK1_checked {aff : Prop} (col carry : List Wire)
    (hc : aff → AffineList col) (hr : aff → AffineList carry) :
    Checked aff (checkColumnK1 col carry) (fun out => AffineList out) := by
  unfold checkColumnK1
  refine Checked.bind (compressColumn_checked (col ++ carry)
    (fun h => affineList_append_tok (hc h) (hr h))) fun one hone => ?_
  refine Checked.bind (assertEqWire_checked
    ((one.1.getD 0 (0 : Wire)) + (one.1.getD 1 (0 : Wire))) (1 : Wire)
    (fun h => affine_add (affineList_getD_tok (hone h).1 0) (affineList_getD_tok (hone h).1 1))
    (fun _ => affine_const 1)) fun _ _ => ?_
  exact Checked.pure _ (fun h => affineList_append_tok (hone h).2
    (affineList_singleton_tok (affine_const 1)))

theorem checkColumnK2_checked {aff : Prop} (col carry : List Wire)
    (hc : aff → AffineList col) (hr : aff → AffineList carry) :
    Checked aff (checkColumnK2 col carry) (fun out => AffineList out) := by
  unfold checkColumnK2
  refine Checked.bind (compressColumn_checked (col ++ carry)
    (fun h => affineList_append_tok (hc h) (hr h))) fun one hone => ?_
  refine Checked.bind (assertEqWire_checked
    (one.1.getD 0 (0 : Wire)) (one.1.getD 1 (0 : Wire))
    (fun h => affineList_getD_tok (hone h).1 0)
    (fun h => affineList_getD_tok (hone h).1 1)) fun _ _ => ?_
  exact Checked.pure _ (fun h => by
    apply affineList_append_tok (affineList_append_tok (hone h).2 _)
      (affineList_singleton_tok (affine_const 1))
    split_ifs
    · exact affineList_singleton_tok (affineList_getD_tok (hone h).1 0)
    · intro x hx; cases hx)

theorem checkColumnK1_safe {n : ℕ} (col carry : List Wire)
    (hc : ReadsList n col) (hr : ReadsList n carry) :
    Safe n (checkColumnK1 col carry) (fun k out => ReadsList k out) := by
  unfold checkColumnK1
  refine Safe.bind (compressColumn_safe (col ++ carry)
    (readsList_append_tok hc hr)) fun k hk one hone => ?_
  refine Safe.bind (assertEqWire_safe k _ _) fun k' hk' _ _ => ?_
  refine Safe.pure _ (fun k'' hk'' => ?_)
  apply readsList_append_tok (readsList_mono hone.2 (le_trans hk' hk'')) _
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact Reads.const k'' 1

theorem checkColumnK2_safe {n : ℕ} (col carry : List Wire)
    (hc : ReadsList n col) (hr : ReadsList n carry) :
    Safe n (checkColumnK2 col carry) (fun k out => ReadsList k out) := by
  unfold checkColumnK2
  refine Safe.bind (compressColumn_safe (col ++ carry)
    (readsList_append_tok hc hr)) fun k hk one hone => ?_
  refine Safe.bind (assertEqWire_safe k _ _) fun k' hk' _ _ => ?_
  refine Safe.pure _ (fun k'' hk'' => ?_)
  apply readsList_append_tok (readsList_append_tok (readsList_mono hone.2 (le_trans hk' hk'')) _)
    (readsList_singleton_tok (Reads.const k'' 1))
  split_ifs
  · exact readsList_singleton_tok ((readsList_getD_tok hone.1 0).mono (le_trans hk' hk''))
  · intro x hx; cases hx

theorem checkColumnK1_sound (env : Environment K) (col carry : List Wire) :
    soundJudge env (checkColumnK1 col carry) (fun out =>
      wireSum env col + wireSum env carry + 1 = 2 * wireSum env out ∧ TokenEnd out) := by
  unfold checkColumnK1
  refine soundJudge.bind (compressColumn_sound env (col ++ carry)) fun one hone => ?_
  let a := one.1.getD 0 (0 : Wire)
  let b := one.1.getD 1 (0 : Wire)
  refine soundJudge.bind (assertEqWire_sound env (a + b) (1 : Wire)) fun _ heq => ?_
  apply soundJudge.pure
  constructor
  · have hsum : wireSum env (col ++ carry) =
        (a.eval env).val + (b.eval env).val + 2 * wireSum env one.2 := by
      rw [hone.1, wireSum_getD_le_two env one.1 hone.2]
    have hfield : a.eval env + b.eval env = 1 := by
      simpa [Expression.eval] using heq
    have hval : (a.eval env).val + (b.eval env).val = 1 := f2_val_add_eq_one hfield
    rw [wireSum_append] at hsum
    rw [wireSum_append_one_tok]
    omega
  · exact dropLast_append_one_tok _

theorem checkColumnK2_sound (env : Environment K) (col carry : List Wire) :
    soundJudge env (checkColumnK2 col carry) (fun out =>
      wireSum env col + wireSum env carry + 2 = 2 * wireSum env out ∧ TokenEnd out) := by
  unfold checkColumnK2
  refine soundJudge.bind (compressColumn_sound env (col ++ carry)) fun one hone => ?_
  let a := one.1.getD 0 (0 : Wire)
  let b := one.1.getD 1 (0 : Wire)
  refine soundJudge.bind (assertEqWire_sound env a b) fun _ heq => ?_
  apply soundJudge.pure
  constructor
  · have hsum : wireSum env (col ++ carry) =
        (a.eval env).val + (b.eval env).val + 2 * wireSum env one.2 := by
      rw [hone.1, wireSum_getD_le_two env one.1 hone.2]
    have hab : (a.eval env).val = (b.eval env).val := congrArg ZMod.val heq
    rw [wireSum_append] at hsum
    by_cases hlen : one.1.length = 2
    · simp only [hlen, if_true]
      rw [wireSum_append_one_tok, wireSum_append_singleton_tok]
      dsimp only [a, b] at hsum hab ⊢
      rw [hsum, hab]
      omega
    · have hb0 : b = (0 : Wire) := getD_one_of_ne_two hone.2 hlen
      have hbval : (b.eval env).val = 0 := by
        rw [hb0]; simp [Expression.eval]
      have haval : (a.eval env).val = 0 := by omega
      simp only [hlen, if_false, List.append_assoc, List.nil_append]
      rw [wireSum_append_one_tok]
      dsimp only [a, b] at hsum hab ⊢
      rw [hsum, haval, hbval]
      omega
  · by_cases hlen : one.1.length = 2
    · simp only [hlen, if_true]
      exact dropLast_append_one_tok _
    · simp only [hlen, if_false, List.append_assoc, List.nil_append]
      exact dropLast_append_one_tok _

theorem checkColumnK1_complete (env : ProverEnvironment K) (col carry : List Wire)
    (hdiv : 2 ∣ wireSum env.toEnvironment col + wireSum env.toEnvironment carry + 1) :
    completeJudge env (checkColumnK1 col carry) (fun out =>
      wireSum env.toEnvironment col + wireSum env.toEnvironment carry + 1 =
        2 * wireSum env.toEnvironment out ∧ TokenEnd out) := by
  unfold checkColumnK1
  refine completeJudge.bind (compressColumn_complete env (col ++ carry)) fun one hone => ?_
  let a := one.1.getD 0 (0 : Wire)
  let b := one.1.getD 1 (0 : Wire)
  have hsum : wireSum env.toEnvironment (col ++ carry) =
      (a.eval env.toEnvironment).val + (b.eval env.toEnvironment).val +
        2 * wireSum env.toEnvironment one.2 := by
    rw [hone.1, wireSum_getD_le_two env.toEnvironment one.1 hone.2]
  rw [wireSum_append] at hsum
  have heven : 2 ∣ (a.eval env.toEnvironment).val +
      (b.eval env.toEnvironment).val + 2 * wireSum env.toEnvironment one.2 + 1 := by
    rw [← hsum]; exact hdiv
  have hval : (a.eval env.toEnvironment).val + (b.eval env.toEnvironment).val = 1 := by
    have hlt1 := f2_val_lt (a.eval env.toEnvironment)
    have hlt2 := f2_val_lt (b.eval env.toEnvironment)
    obtain ⟨t, ht⟩ := heven
    omega
  have hfield : a.eval env.toEnvironment + b.eval env.toEnvironment = 1 :=
    f2_add_eq_one_of_val hval
  have heq : (a + b).eval env.toEnvironment = (1 : Wire).eval env.toEnvironment := by
    simpa [Expression.eval] using hfield
  refine completeJudge.bind (assertEqWire_complete env (a + b) (1 : Wire) heq) fun _ _ => ?_
  apply completeJudge.pure
  constructor
  · rw [wireSum_append_one_tok]
    omega
  · exact dropLast_append_one_tok _

theorem checkColumnK2_complete (env : ProverEnvironment K) (col carry : List Wire)
    (hdiv : 2 ∣ wireSum env.toEnvironment col + wireSum env.toEnvironment carry + 2) :
    completeJudge env (checkColumnK2 col carry) (fun out =>
      wireSum env.toEnvironment col + wireSum env.toEnvironment carry + 2 =
        2 * wireSum env.toEnvironment out ∧ TokenEnd out) := by
  unfold checkColumnK2
  refine completeJudge.bind (compressColumn_complete env (col ++ carry)) fun one hone => ?_
  let a := one.1.getD 0 (0 : Wire)
  let b := one.1.getD 1 (0 : Wire)
  have hsum : wireSum env.toEnvironment (col ++ carry) =
      (a.eval env.toEnvironment).val + (b.eval env.toEnvironment).val +
        2 * wireSum env.toEnvironment one.2 := by
    rw [hone.1, wireSum_getD_le_two env.toEnvironment one.1 hone.2]
  rw [wireSum_append] at hsum
  have heven : 2 ∣ (a.eval env.toEnvironment).val +
      (b.eval env.toEnvironment).val + 2 * wireSum env.toEnvironment one.2 + 2 := by
    rw [← hsum]; exact hdiv
  have hval : (a.eval env.toEnvironment).val = (b.eval env.toEnvironment).val := by
    have hlt1 := f2_val_lt (a.eval env.toEnvironment)
    have hlt2 := f2_val_lt (b.eval env.toEnvironment)
    obtain ⟨t, ht⟩ := heven
    omega
  have heq : a.eval env.toEnvironment = b.eval env.toEnvironment :=
    ZMod.val_injective 2 hval
  refine completeJudge.bind (assertEqWire_complete env a b heq) fun _ _ => ?_
  apply completeJudge.pure
  constructor
  · by_cases hlen : one.1.length = 2
    · simp only [hlen, if_true]
      rw [wireSum_append_one_tok, wireSum_append_singleton_tok]
      dsimp only [a, b] at hsum hval ⊢
      rw [hsum, hval]
      omega
    · have hb0 : b = (0 : Wire) := getD_one_of_ne_two hone.2 hlen
      have hbval : (b.eval env.toEnvironment).val = 0 := by
        rw [hb0]; simp [Expression.eval]
      have haval : (a.eval env.toEnvironment).val = 0 := by omega
      simp only [hlen, if_false, List.append_assoc, List.nil_append]
      rw [wireSum_append_one_tok]
      dsimp only [a, b] at hsum hval ⊢
      rw [hsum, haval, hbval]
      omega
  · by_cases hlen : one.1.length = 2
    · simp only [hlen, if_true]
      exact dropLast_append_one_tok _
    · simp only [hlen, if_false, List.append_assoc, List.nil_append]
      exact dropLast_append_one_tok _

theorem checkColumnK1_token (col carry : List Wire) (n : ℕ) :
    TokenEnd ((checkColumnK1 col carry).output n) := by
  unfold checkColumnK1
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]
  exact dropLast_append_one_tok _

theorem checkColumnK2_token (col carry : List Wire) (n : ℕ) :
    TokenEnd ((checkColumnK2 col carry).output n) := by
  unfold checkColumnK2
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]
  by_cases h : ((compressColumn (col ++ carry)).output n).1.length = 2
  · simp only [h, if_true]
    exact dropLast_append_one_tok _
  · simp only [h, if_false, List.append_assoc, List.nil_append]
    exact dropLast_append_one_tok _

theorem checkColumnK1_carry_length (col carry : List Wire) (n : ℕ) :
    ((checkColumnK1 col carry).output n).length = checkColumnK1OutLen (col ++ carry).length := by
  unfold checkColumnK1 checkColumnK1OutLen
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_append,
    compressColumn_carry_length, List.length_singleton]

theorem checkColumnK2_carry_length (col carry : List Wire) (n : ℕ) :
    ((checkColumnK2 col carry).output n).length = checkColumnK2OutLen (col ++ carry).length := by
  unfold checkColumnK2 checkColumnK2OutLen
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_append,
    compressColumn_carry_length, compressColumn_remainder_length, List.length_singleton]
  by_cases h : columnRemainder (col.length + carry.length) = 2 <;> simp [h]

private theorem length_dropLast_token {xs : List Wire} (h : TokenEnd xs) :
    xs.dropLast.length + 1 = xs.length := by
  have := congrArg List.length h
  simpa using this

def TokFlagsLastOne (cols : List (List Wire)) (flags : List Bool) : Prop :=
  ∀ i (hi : i < flags.length), flags.getD i false = true →
    (cols.getD i []).dropLast ++ [(1 : Wire)] = cols.getD i []

def checkBucketsTok : List (List Wire) → List Bool → List Wire → Circuit K (List Wire)
  | [], _, carry => pure carry
  | col :: cols, true :: flags, carry => do
      let out ← checkColumnK2 col.dropLast carry.dropLast
      checkBucketsTok cols flags out
  | col :: cols, false :: flags, carry => do
      let out ← checkColumnK1 col carry.dropLast
      checkBucketsTok cols flags out
  | _, [], carry => pure carry

def checkWindowTok (cols : List (List Wire)) (flags : List Bool) (carry : List Wire) :
    Circuit K (List Wire) :=
  match cols, flags with
  | col :: rest, true :: restFlags => do
      let out ← checkColumnK1 col.dropLast carry
      checkBucketsTok rest restFlags out
  | _, _ => pure carry

def checkBucketsTokCount : List ℕ → List Bool → ℕ → Count
  | _, [], _ => Count.zero
  | [], _ :: _, _ => Count.zero
  | n :: ns, true :: fs, carry =>
      let nvar := (n - 1) + (carry - 1)
      checkColumnTokCount nvar +
        checkBucketsTokCount ns fs (checkColumnK2OutLen nvar)
  | n :: ns, false :: fs, carry =>
      let nvar := n + (carry - 1)
      checkColumnTokCount nvar +
        checkBucketsTokCount ns fs (checkColumnK1OutLen nvar)

def checkBucketsTokElab : List ℕ → List Bool → ℕ → ℕ
  | _, [], _ => 0
  | [], _ :: _, _ => 0
  | n :: ns, true :: fs, carry =>
      let nvar := (n - 1) + (carry - 1)
      columnCount nvar + checkBucketsTokElab ns fs (checkColumnK2OutLen nvar)
  | n :: ns, false :: fs, carry =>
      let nvar := n + (carry - 1)
      columnCount nvar + checkBucketsTokElab ns fs (checkColumnK1OutLen nvar)

def checkBucketsTokCarryLen : List ℕ → List Bool → ℕ → ℕ
  | _, [], c => c
  | [], _ :: _, c => c
  | n :: ns, true :: fs, c =>
      let nvar := (n - 1) + (c - 1)
      checkBucketsTokCarryLen ns fs (checkColumnK2OutLen nvar)
  | n :: ns, false :: fs, c =>
      let nvar := n + (c - 1)
      checkBucketsTokCarryLen ns fs (checkColumnK1OutLen nvar)

def checkWindowTokCount (shape : List ℕ) (flags : List Bool) (carry : ℕ) : Count :=
  match shape, flags with
  | n :: ns, true :: fs =>
      let nvar := (n - 1) + carry
      checkColumnTokCount nvar +
        checkBucketsTokCount ns fs (checkColumnK1OutLen nvar)
  | _, _ => Count.zero

def checkWindowTokElab (shape : List ℕ) (flags : List Bool) (carry : ℕ) : ℕ :=
  match shape, flags with
  | n :: ns, true :: fs =>
      let nvar := (n - 1) + carry
      columnCount nvar + checkBucketsTokElab ns fs (checkColumnK1OutLen nvar)
  | _, _ => 0

def checkWindowTokCarryLen (shape : List ℕ) (flags : List Bool) (carry : ℕ) : ℕ :=
  match shape, flags with
  | n :: ns, true :: fs =>
      let nvar := (n - 1) + carry
      checkBucketsTokCarryLen ns fs (checkColumnK1OutLen nvar)
  | _, _ => carry

theorem checkBucketsTok_cost (cols : List (List Wire)) (flags : List Bool) (carry : List Wire)
    (hlen : flags.length = cols.length)
    (hflags : TokFlagsLastOne cols flags) (htok : TokenEnd carry) :
    CostIs (checkBucketsTok cols flags carry)
      (checkBucketsTokCount (cols.map List.length) flags carry.length) := by
  induction cols generalizing flags carry with
  | nil =>
      cases flags with
      | nil => simpa [checkBucketsTok, checkBucketsTokCount, Count.zero] using CostIs.pure carry
      | cons flag fs => simp at hlen
  | cons col cols ih =>
      cases flags with
      | nil => simp at hlen
      | cons flag fs =>
        have hlen' : fs.length = cols.length := by simpa using hlen
        have hflags_rest : TokFlagsLastOne cols fs := by
          intro i hi hfi
          have hfi' : (flag :: fs).getD (i + 1) false = true := by
            simpa only [List.getD_cons_succ] using hfi
          have := hflags (i + 1) (by simp [hi]) hfi'
          simpa using this
        have hdrop : carry.dropLast.length = carry.length - 1 := by
          have := length_dropLast_token htok
          omega
        cases flag with
        | false =>
          unfold checkBucketsTok
          intro n
          rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
            checkColumnK1_cost col carry.dropLast n]
          rw [ih fs ((checkColumnK1 col carry.dropLast).output n) hlen' hflags_rest
            (checkColumnK1_token col carry.dropLast n) _]
          rw [checkColumnK1_carry_length, List.length_append, hdrop]
          simp only [List.map_cons, checkBucketsTokCount, List.length_append, hdrop]
        | true =>
          have hcol : col.dropLast ++ [(1 : Wire)] = col := by
            simpa using hflags 0 (by simp) (by simp)
          have hcol_drop : col.dropLast.length = col.length - 1 := by
            have := length_dropLast_token hcol
            omega
          unfold checkBucketsTok
          intro n
          rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
            checkColumnK2_cost col.dropLast carry.dropLast n]
          rw [ih fs ((checkColumnK2 col.dropLast carry.dropLast).output n) hlen' hflags_rest
            (checkColumnK2_token col.dropLast carry.dropLast n) _]
          rw [checkColumnK2_carry_length, List.length_append, hcol_drop, hdrop]
          simp only [List.map_cons, checkBucketsTokCount, List.length_append, hcol_drop, hdrop]

theorem checkBucketsTok_elab (cols : List (List Wire)) (flags : List Bool) (carry : List Wire)
    (hlen : flags.length = cols.length)
    (hflags : TokFlagsLastOne cols flags) (htok : TokenEnd carry) :
    ElabSpec (checkBucketsTok cols flags carry)
      (checkBucketsTokElab (cols.map List.length) flags carry.length) := by
  induction cols generalizing flags carry with
  | nil =>
      cases flags with
      | nil => simpa [checkBucketsTok, checkBucketsTokElab] using
          (ElabSpec.pure carry : ElabSpec (pure carry : Circuit K (List Wire)) 0)
      | cons flag fs => simp at hlen
  | cons col cols ih =>
      cases flags with
      | nil => simp at hlen
      | cons flag fs =>
        have hlen' : fs.length = cols.length := by simpa using hlen
        have hflags_rest : TokFlagsLastOne cols fs := by
          intro i hi hfi
          have hfi' : (flag :: fs).getD (i + 1) false = true := by
            simpa only [List.getD_cons_succ] using hfi
          have := hflags (i + 1) (by simp [hi]) hfi'
          simpa using this
        have hdrop : carry.dropLast.length = carry.length - 1 := by
          have := length_dropLast_token htok
          omega
        cases flag with
        | false =>
          unfold checkBucketsTok
          refine ⟨?_, ?_⟩
          · intro n
            rw [Circuit.bind_localLength_eq, (checkColumnK1_elab col carry.dropLast).length_eq]
            rw [(ih fs ((checkColumnK1 col carry.dropLast).output n) hlen' hflags_rest
              (checkColumnK1_token col carry.dropLast n)).length_eq]
            rw [checkColumnK1_carry_length, List.length_append, hdrop]
            simp only [List.map_cons, checkBucketsTokElab, List.length_append, hdrop]
          · intro n
            rw [Circuit.bind_operations_eq, plainOps_append]
            exact ⟨(checkColumnK1_elab col carry.dropLast).plain n,
              (ih fs ((checkColumnK1 col carry.dropLast).output n) hlen' hflags_rest
                (checkColumnK1_token col carry.dropLast n)).plain _⟩
        | true =>
          have hcol : col.dropLast ++ [(1 : Wire)] = col := by
            simpa using hflags 0 (by simp) (by simp)
          have hcol_drop : col.dropLast.length = col.length - 1 := by
            have := length_dropLast_token hcol
            omega
          unfold checkBucketsTok
          refine ⟨?_, ?_⟩
          · intro n
            rw [Circuit.bind_localLength_eq, (checkColumnK2_elab col.dropLast carry.dropLast).length_eq]
            rw [(ih fs ((checkColumnK2 col.dropLast carry.dropLast).output n) hlen' hflags_rest
              (checkColumnK2_token col.dropLast carry.dropLast n)).length_eq]
            rw [checkColumnK2_carry_length, List.length_append, hcol_drop, hdrop]
            simp only [List.map_cons, checkBucketsTokElab, List.length_append, hcol_drop, hdrop]
          · intro n
            rw [Circuit.bind_operations_eq, plainOps_append]
            exact ⟨(checkColumnK2_elab col.dropLast carry.dropLast).plain n,
              (ih fs ((checkColumnK2 col.dropLast carry.dropLast).output n) hlen' hflags_rest
                (checkColumnK2_token col.dropLast carry.dropLast n)).plain _⟩

theorem checkBucketsTok_carry_length (cols : List (List Wire)) (flags : List Bool)
    (carry : List Wire) (hlen : flags.length = cols.length)
    (hflags : TokFlagsLastOne cols flags) (htok : TokenEnd carry) (n : ℕ) :
    ((checkBucketsTok cols flags carry).output n).length =
      checkBucketsTokCarryLen (cols.map List.length) flags carry.length := by
  induction cols generalizing flags carry n with
  | nil =>
      cases flags with
      | nil => simp [checkBucketsTok, checkBucketsTokCarryLen, Circuit.pure_output_eq]
      | cons flag fs => simp at hlen
  | cons col cols ih =>
      cases flags with
      | nil => simp at hlen
      | cons flag fs =>
        have hlen' : fs.length = cols.length := by simpa using hlen
        have hflags_rest : TokFlagsLastOne cols fs := by
          intro i hi hfi
          have hfi' : (flag :: fs).getD (i + 1) false = true := by
            simpa only [List.getD_cons_succ] using hfi
          have := hflags (i + 1) (by simp [hi]) hfi'
          simpa using this
        have hdrop : carry.dropLast.length = carry.length - 1 := by
          have := length_dropLast_token htok
          omega
        cases flag with
        | false =>
          unfold checkBucketsTok checkBucketsTokCarryLen
          simp only [Circuit.bind_output_eq]
          rw [ih fs ((checkColumnK1 col carry.dropLast).output n) hlen' hflags_rest
            (checkColumnK1_token col carry.dropLast n) _]
          rw [checkColumnK1_carry_length, List.length_append, hdrop]
          simp only [List.map_cons, checkBucketsTokCarryLen, List.length_append, hdrop]
        | true =>
          have hcol : col.dropLast ++ [(1 : Wire)] = col := by
            simpa using hflags 0 (by simp) (by simp)
          have hcol_drop : col.dropLast.length = col.length - 1 := by
            have := length_dropLast_token hcol
            omega
          unfold checkBucketsTok checkBucketsTokCarryLen
          simp only [Circuit.bind_output_eq]
          rw [ih fs ((checkColumnK2 col.dropLast carry.dropLast).output n) hlen' hflags_rest
            (checkColumnK2_token col.dropLast carry.dropLast n) _]
          rw [checkColumnK2_carry_length, List.length_append, hcol_drop, hdrop]
          simp only [List.map_cons, checkBucketsTokCarryLen, List.length_append, hcol_drop, hdrop]

theorem checkWindowTok_cost (col : List Wire) (rest : List (List Wire))
    (restFlags : List Bool) (carry : List Wire)
    (hlen : restFlags.length = rest.length)
    (hcol : col.dropLast ++ [(1 : Wire)] = col)
    (hflags : TokFlagsLastOne rest restFlags) :
    CostIs (checkWindowTok (col :: rest) (true :: restFlags) carry)
      (checkWindowTokCount (col.length :: rest.map List.length) (true :: restFlags) carry.length) := by
  have hcol_drop : col.dropLast.length = col.length - 1 := by
    have := length_dropLast_token hcol
    omega
  unfold checkWindowTok checkWindowTokCount
  intro n
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
    checkColumnK1_cost col.dropLast carry n]
  rw [checkBucketsTok_cost rest restFlags ((checkColumnK1 col.dropLast carry).output n)
    hlen hflags (checkColumnK1_token col.dropLast carry n) _]
  rw [checkColumnK1_carry_length, List.length_append, hcol_drop]

theorem checkWindowTok_elab (col : List Wire) (rest : List (List Wire))
    (restFlags : List Bool) (carry : List Wire)
    (hlen : restFlags.length = rest.length)
    (hcol : col.dropLast ++ [(1 : Wire)] = col)
    (hflags : TokFlagsLastOne rest restFlags) :
    ElabSpec (checkWindowTok (col :: rest) (true :: restFlags) carry)
      (checkWindowTokElab (col.length :: rest.map List.length) (true :: restFlags) carry.length) := by
  have hcol_drop : col.dropLast.length = col.length - 1 := by
    have := length_dropLast_token hcol
    omega
  unfold checkWindowTok checkWindowTokElab
  refine ⟨?_, ?_⟩
  · intro n
    rw [Circuit.bind_localLength_eq, (checkColumnK1_elab col.dropLast carry).length_eq]
    rw [(checkBucketsTok_elab rest restFlags ((checkColumnK1 col.dropLast carry).output n)
      hlen hflags (checkColumnK1_token col.dropLast carry n)).length_eq]
    rw [checkColumnK1_carry_length, List.length_append, hcol_drop]
  · intro n
    rw [Circuit.bind_operations_eq, plainOps_append]
    exact ⟨(checkColumnK1_elab col.dropLast carry).plain n,
      (checkBucketsTok_elab rest restFlags ((checkColumnK1 col.dropLast carry).output n)
        hlen hflags (checkColumnK1_token col.dropLast carry n)).plain _⟩

theorem checkWindowTok_carry_length (col : List Wire) (rest : List (List Wire))
    (restFlags : List Bool) (carry : List Wire)
    (hlen : restFlags.length = rest.length)
    (hcol : col.dropLast ++ [(1 : Wire)] = col)
    (hflags : TokFlagsLastOne rest restFlags) (n : ℕ) :
    ((checkWindowTok (col :: rest) (true :: restFlags) carry).output n).length =
      checkWindowTokCarryLen (col.length :: rest.map List.length) (true :: restFlags) carry.length := by
  have hcol_drop : col.dropLast.length = col.length - 1 := by
    have := length_dropLast_token hcol
    omega
  unfold checkWindowTok checkWindowTokCarryLen
  simp only [Circuit.bind_output_eq]
  rw [checkBucketsTok_carry_length rest restFlags ((checkColumnK1 col.dropLast carry).output n)
    hlen hflags (checkColumnK1_token col.dropLast carry n) _]
  rw [checkColumnK1_carry_length, List.length_append, hcol_drop]

private theorem affineList_dropLast_tok {xs : List Wire} (h : AffineList xs) :
    AffineList xs.dropLast := by
  intro x hx
  exact h x (List.mem_of_mem_dropLast hx)

private theorem readsList_dropLast_tok {n : ℕ} {xs : List Wire} (h : ReadsList n xs) :
    ReadsList n xs.dropLast := by
  intro x hx
  exact h x (List.mem_of_mem_dropLast hx)

theorem checkBucketsTok_checked {aff : Prop} (cols : List (List Wire)) (flags : List Bool)
    (carry : List Wire) (hc : aff → AffineBuckets cols) (hr : aff → AffineList carry) :
    Checked aff (checkBucketsTok cols flags carry) (fun out => AffineList out) := by
  induction cols generalizing flags carry with
  | nil =>
      cases flags with
      | nil => exact Checked.pure carry (fun h => hr h)
      | cons flag fs => exact Checked.pure carry (fun h => hr h)
  | cons col cols ih =>
      cases flags with
      | nil => exact Checked.pure carry (fun h => hr h)
      | cons flag fs =>
        cases flag with
        | false =>
          unfold checkBucketsTok
          refine Checked.bind (checkColumnK1_checked col carry.dropLast
            (fun h => hc h col (by simp))
            (fun h => affineList_dropLast_tok (hr h))) fun out hout => ?_
          exact ih fs out (fun h c hc' => hc h c (by simp [hc'])) (fun h => hout h)
        | true =>
          unfold checkBucketsTok
          refine Checked.bind (checkColumnK2_checked col.dropLast carry.dropLast
            (fun h => affineList_dropLast_tok (hc h col (by simp)))
            (fun h => affineList_dropLast_tok (hr h))) fun out hout => ?_
          exact ih fs out (fun h c hc' => hc h c (by simp [hc'])) (fun h => hout h)

theorem checkBucketsTok_safe {n : ℕ} (cols : List (List Wire)) (flags : List Bool)
    (carry : List Wire) (hc : ReadsBuckets n cols) (hr : ReadsList n carry) :
    Safe n (checkBucketsTok cols flags carry) (fun k out => ReadsList k out) := by
  induction cols generalizing flags carry n with
  | nil =>
      cases flags with
      | nil => exact Safe.pure carry (fun k hk => readsList_mono hr hk)
      | cons flag fs => exact Safe.pure carry (fun k hk => readsList_mono hr hk)
  | cons col cols ih =>
      cases flags with
      | nil => exact Safe.pure carry (fun k hk => readsList_mono hr hk)
      | cons flag fs =>
        cases flag with
        | false =>
          unfold checkBucketsTok
          refine Safe.bind (checkColumnK1_safe col carry.dropLast
            (hc col (by simp)) (readsList_dropLast_tok hr)) fun k hk out hout => ?_
          exact ih fs out (fun c hc' => readsList_mono (hc c (by simp [hc'])) hk) hout
        | true =>
          unfold checkBucketsTok
          refine Safe.bind (checkColumnK2_safe col.dropLast carry.dropLast
            (readsList_dropLast_tok (hc col (by simp))) (readsList_dropLast_tok hr))
            fun k hk out hout => ?_
          exact ih fs out (fun c hc' => readsList_mono (hc c (by simp [hc'])) hk) hout

theorem checkBucketsTok_token (cols : List (List Wire)) (flags : List Bool) (carry : List Wire)
    (n : ℕ) (htok : TokenEnd carry) :
    TokenEnd ((checkBucketsTok cols flags carry).output n) := by
  induction cols generalizing flags carry n with
  | nil =>
      cases flags with
      | nil => simpa [checkBucketsTok, Circuit.pure_output_eq] using htok
      | cons flag fs => simpa [checkBucketsTok, Circuit.pure_output_eq] using htok
  | cons col cols ih =>
      cases flags with
      | nil => simpa [checkBucketsTok, Circuit.pure_output_eq] using htok
      | cons flag fs =>
        cases flag with
        | false =>
          unfold checkBucketsTok
          simp only [Circuit.bind_output_eq]
          exact ih fs ((checkColumnK1 col carry.dropLast).output n)
            (n + (checkColumnK1 col carry.dropLast).localLength n)
            (checkColumnK1_token col carry.dropLast n)
        | true =>
          unfold checkBucketsTok
          simp only [Circuit.bind_output_eq]
          exact ih fs ((checkColumnK2 col.dropLast carry.dropLast).output n)
            (n + (checkColumnK2 col.dropLast carry.dropLast).localLength n)
            (checkColumnK2_token col.dropLast carry.dropLast n)

theorem checkWindowTok_token (col : List Wire) (rest : List (List Wire))
    (restFlags : List Bool) (carry : List Wire) (n : ℕ) :
    TokenEnd ((checkWindowTok (col :: rest) (true :: restFlags) carry).output n) := by
  unfold checkWindowTok
  simp only [Circuit.bind_output_eq]
  exact checkBucketsTok_token rest restFlags ((checkColumnK1 col.dropLast carry).output n)
    (n + (checkColumnK1 col.dropLast carry).localLength n)
    (checkColumnK1_token col.dropLast carry n)

theorem checkBucketsTok_sound (env : Environment K) :
    ∀ (cols : List (List Wire)) (flags : List Bool) (carry : List Wire),
      flags.length = cols.length →
      TokFlagsLastOne cols flags → TokenEnd carry →
      soundJudge env (checkBucketsTok cols flags carry) (fun out =>
        wireSum env carry + bucketValue env cols = 2^cols.length * wireSum env out ∧
          TokenEnd out) := by
  intro cols
  induction cols with
  | nil =>
      intro flags carry hlen hflags htok
      cases flags with
      | nil =>
          simp only [checkBucketsTok]
          exact soundJudge.pure _ (by simp [bucketValue, htok])
      | cons flag fs => simp at hlen
  | cons col cols ih =>
      intro flags carry hlen hflags htok
      cases flags with
      | nil => simp at hlen
      | cons flag fs =>
        have hlen' : fs.length = cols.length := by simpa using hlen
        have hflags_rest : TokFlagsLastOne cols fs := by
          intro i hi hfi
          have hfi' : (flag :: fs).getD (i + 1) false = true := by
            simpa only [List.getD_cons_succ] using hfi
          have := hflags (i + 1) (by simp [hi]) hfi'
          simpa using this
        have htok_wire := wireSum_token env carry htok
        cases flag with
        | false =>
          unfold checkBucketsTok
          refine soundJudge.bind (checkColumnK1_sound env col carry.dropLast) fun out1 h1 => ?_
          refine soundJudge.weaken (ih fs out1 hlen' hflags_rest h1.2) fun out2 h2 => ?_
          constructor
          · simp only [bucketValue, List.length_cons, Nat.pow_succ]
            have hcomb : wireSum env carry + wireSum env col = 2 * wireSum env out1 := by
              rw [htok_wire]; omega
            rw [← Nat.add_assoc, hcomb, ← Nat.mul_add, h2.1]
            ring
          · exact h2.2
        | true =>
          have hcol : col.dropLast ++ [(1 : Wire)] = col := by
            simpa using hflags 0 (by simp) (by simp)
          have hcol_wire := wireSum_token env col hcol
          unfold checkBucketsTok
          refine soundJudge.bind (checkColumnK2_sound env col.dropLast carry.dropLast) fun out1 h1 => ?_
          refine soundJudge.weaken (ih fs out1 hlen' hflags_rest h1.2) fun out2 h2 => ?_
          constructor
          · simp only [bucketValue, List.length_cons, Nat.pow_succ]
            have hcomb : wireSum env carry + wireSum env col = 2 * wireSum env out1 := by
              rw [htok_wire, hcol_wire]; omega
            rw [← Nat.add_assoc, hcomb, ← Nat.mul_add, h2.1]
            ring
          · exact h2.2

theorem checkBucketsTok_complete (env : ProverEnvironment K) :
    ∀ (cols : List (List Wire)) (flags : List Bool) (carry : List Wire),
      flags.length = cols.length →
      TokFlagsLastOne cols flags → TokenEnd carry →
      (2^cols.length ∣ wireSum env.toEnvironment carry + bucketValue env.toEnvironment cols) →
      completeJudge env (checkBucketsTok cols flags carry) (fun out =>
        wireSum env.toEnvironment carry + bucketValue env.toEnvironment cols =
          2^cols.length * wireSum env.toEnvironment out ∧ TokenEnd out) := by
  intro cols
  induction cols with
  | nil =>
      intro flags carry hlen hflags htok hdiv
      cases flags with
      | nil =>
          simp only [checkBucketsTok]
          exact completeJudge.pure _ (by simp [bucketValue, htok])
      | cons flag fs => simp at hlen
  | cons col cols ih =>
      intro flags carry hlen hflags htok hdiv
      cases flags with
      | nil => simp at hlen
      | cons flag fs =>
        have hlen' : fs.length = cols.length := by simpa using hlen
        have hflags_rest : TokFlagsLastOne cols fs := by
          intro i hi hfi
          have hfi' : (flag :: fs).getD (i + 1) false = true := by
            simpa only [List.getD_cons_succ] using hfi
          have := hflags (i + 1) (by simp [hi]) hfi'
          simpa using this
        have htok_wire := wireSum_token env.toEnvironment carry htok
        cases flag with
        | false =>
          unfold checkBucketsTok
          have htotal : wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: cols) =
              (wireSum env.toEnvironment col + wireSum env.toEnvironment carry.dropLast + 1) +
                2 * bucketValue env.toEnvironment cols := by
            simp only [bucketValue]
            rw [htok_wire]; omega
          have hdiv2 : 2 ∣ wireSum env.toEnvironment col + wireSum env.toEnvironment carry.dropLast + 1 := by
            obtain ⟨t, ht⟩ := hdiv
            simp only [List.length_cons] at ht
            rw [Nat.pow_succ] at ht
            let C := 2^cols.length * t
            have htC : wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: cols) = 2 * C := by
              rw [ht]; dsimp [C]; ring
            have h := htC
            rw [htotal] at h
            exact ⟨C - bucketValue env.toEnvironment cols, by omega⟩
          refine completeJudge.bind (checkColumnK1_complete env col carry.dropLast hdiv2) fun out1 h1 => ?_
          have hnext : 2^cols.length ∣ wireSum env.toEnvironment out1 + bucketValue env.toEnvironment cols := by
            obtain ⟨t, ht⟩ := hdiv
            simp only [List.length_cons] at ht
            rw [Nat.pow_succ] at ht
            let C := 2^cols.length * t
            have htC : wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: cols) = 2 * C := by
              rw [ht]; dsimp [C]; ring
            have htotal2 : wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: cols) =
                2 * (wireSum env.toEnvironment out1 + bucketValue env.toEnvironment cols) := by
              rw [htotal, h1.1]; ring
            have hmul : 2 * (wireSum env.toEnvironment out1 + bucketValue env.toEnvironment cols) = 2 * C := by
              rw [← htotal2, htC]
            have heq := Nat.mul_left_cancel (by decide : 0 < 2) hmul
            exact ⟨t, by simpa [C] using heq⟩
          refine completeJudge.weaken (ih fs out1 hlen' hflags_rest h1.2 hnext) fun out2 h2 => ?_
          constructor
          · simp only [bucketValue, List.length_cons, Nat.pow_succ]
            have hcomb : wireSum env.toEnvironment carry + wireSum env.toEnvironment col =
                2 * wireSum env.toEnvironment out1 := by
              rw [htok_wire]; omega
            rw [← Nat.add_assoc, hcomb, ← Nat.mul_add, h2.1]
            ring
          · exact h2.2
        | true =>
          have hcol : col.dropLast ++ [(1 : Wire)] = col := by
            simpa using hflags 0 (by simp) (by simp)
          have hcol_wire := wireSum_token env.toEnvironment col hcol
          unfold checkBucketsTok
          have htotal : wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: cols) =
              (wireSum env.toEnvironment col.dropLast + wireSum env.toEnvironment carry.dropLast + 2) +
                2 * bucketValue env.toEnvironment cols := by
            simp only [bucketValue]
            rw [htok_wire, hcol_wire]; omega
          have hdiv2 : 2 ∣ wireSum env.toEnvironment col.dropLast + wireSum env.toEnvironment carry.dropLast + 2 := by
            obtain ⟨t, ht⟩ := hdiv
            simp only [List.length_cons] at ht
            rw [Nat.pow_succ] at ht
            let C := 2^cols.length * t
            have htC : wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: cols) = 2 * C := by
              rw [ht]; dsimp [C]; ring
            have h := htC
            rw [htotal] at h
            exact ⟨C - bucketValue env.toEnvironment cols, by omega⟩
          refine completeJudge.bind (checkColumnK2_complete env col.dropLast carry.dropLast hdiv2) fun out1 h1 => ?_
          have hnext : 2^cols.length ∣ wireSum env.toEnvironment out1 + bucketValue env.toEnvironment cols := by
            obtain ⟨t, ht⟩ := hdiv
            simp only [List.length_cons] at ht
            rw [Nat.pow_succ] at ht
            let C := 2^cols.length * t
            have htC : wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: cols) = 2 * C := by
              rw [ht]; dsimp [C]; ring
            have htotal2 : wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: cols) =
                2 * (wireSum env.toEnvironment out1 + bucketValue env.toEnvironment cols) := by
              rw [htotal, h1.1]; ring
            have hmul : 2 * (wireSum env.toEnvironment out1 + bucketValue env.toEnvironment cols) = 2 * C := by
              rw [← htotal2, htC]
            have heq := Nat.mul_left_cancel (by decide : 0 < 2) hmul
            exact ⟨t, by simpa [C] using heq⟩
          refine completeJudge.weaken (ih fs out1 hlen' hflags_rest h1.2 hnext) fun out2 h2 => ?_
          constructor
          · simp only [bucketValue, List.length_cons, Nat.pow_succ]
            have hcomb : wireSum env.toEnvironment carry + wireSum env.toEnvironment col =
                2 * wireSum env.toEnvironment out1 := by
              rw [htok_wire, hcol_wire]; omega
            rw [← Nat.add_assoc, hcomb, ← Nat.mul_add, h2.1]
            ring
          · exact h2.2

theorem checkWindowTok_sound (env : Environment K) (col : List Wire)
    (rest : List (List Wire)) (restFlags : List Bool) (carry : List Wire)
    (hlen : restFlags.length = rest.length)
    (hcol : col.dropLast ++ [(1 : Wire)] = col)
    (hflags : TokFlagsLastOne rest restFlags) :
    soundJudge env (checkWindowTok (col :: rest) (true :: restFlags) carry) (fun out =>
      wireSum env carry + bucketValue env (col :: rest) = 2^(rest.length + 1) * wireSum env out ∧
        TokenEnd out) := by
  have hcol_wire := wireSum_token env col hcol
  unfold checkWindowTok
  refine soundJudge.bind (checkColumnK1_sound env col.dropLast carry) fun out1 h1 => ?_
  refine soundJudge.weaken (checkBucketsTok_sound env rest restFlags out1 hlen hflags h1.2)
    fun out2 h2 => ?_
  constructor
  · simp only [bucketValue, List.length_cons, Nat.pow_succ]
    have hcomb : wireSum env carry + wireSum env col = 2 * wireSum env out1 := by
      rw [hcol_wire]; omega
    rw [← Nat.add_assoc, hcomb, ← Nat.mul_add, h2.1]
    ring
  · exact h2.2

theorem checkWindowTok_complete (env : ProverEnvironment K) (col : List Wire)
    (rest : List (List Wire)) (restFlags : List Bool) (carry : List Wire)
    (hlen : restFlags.length = rest.length)
    (hcol : col.dropLast ++ [(1 : Wire)] = col)
    (hflags : TokFlagsLastOne rest restFlags)
    (hdiv : 2^(rest.length + 1) ∣
      wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: rest)) :
    completeJudge env (checkWindowTok (col :: rest) (true :: restFlags) carry) (fun out =>
      wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: rest) =
        2^(rest.length + 1) * wireSum env.toEnvironment out ∧ TokenEnd out) := by
  have hcol_wire := wireSum_token env.toEnvironment col hcol
  unfold checkWindowTok
  have htotal : wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: rest) =
      (wireSum env.toEnvironment col.dropLast + wireSum env.toEnvironment carry + 1) +
        2 * bucketValue env.toEnvironment rest := by
    simp only [bucketValue]
    rw [hcol_wire]; omega
  have hdiv2 : 2 ∣ wireSum env.toEnvironment col.dropLast + wireSum env.toEnvironment carry + 1 := by
    obtain ⟨t, ht⟩ := hdiv
    let C := 2^rest.length * t
    have htC : wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: rest) = 2 * C := by
      have hpow : 2^(rest.length + 1) = 2 * 2^rest.length := by rw [Nat.pow_succ]; ring
      rw [hpow] at ht; rw [ht]; dsimp [C]; ring
    have h := htC
    rw [htotal] at h
    exact ⟨C - bucketValue env.toEnvironment rest, by omega⟩
  refine completeJudge.bind (checkColumnK1_complete env col.dropLast carry hdiv2) fun out1 h1 => ?_
  have hnext : 2^rest.length ∣
      wireSum env.toEnvironment out1 + bucketValue env.toEnvironment rest := by
    obtain ⟨t, ht⟩ := hdiv
    let C := 2^rest.length * t
    have htC : wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: rest) = 2 * C := by
      have hpow : 2^(rest.length + 1) = 2 * 2^rest.length := by rw [Nat.pow_succ]; ring
      rw [hpow] at ht; rw [ht]; dsimp [C]; ring
    have htotal2 : wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: rest) =
        2 * (wireSum env.toEnvironment out1 + bucketValue env.toEnvironment rest) := by
      rw [htotal, h1.1]; ring
    have hmul : 2 * (wireSum env.toEnvironment out1 + bucketValue env.toEnvironment rest) = 2 * C := by
      rw [← htotal2, htC]
    have heq := Nat.mul_left_cancel (by decide : 0 < 2) hmul
    exact ⟨t, by simpa [C] using heq⟩
  refine completeJudge.weaken (checkBucketsTok_complete env rest restFlags out1 hlen hflags h1.2 hnext)
    fun out2 h2 => ?_
  constructor
  · simp only [bucketValue, List.length_cons, Nat.pow_succ]
    have hcomb : wireSum env.toEnvironment carry + wireSum env.toEnvironment col =
        2 * wireSum env.toEnvironment out1 := by
      rw [hcol_wire]; omega
    rw [← Nat.add_assoc, hcomb, ← Nat.mul_add, h2.1]
    ring
  · exact h2.2

theorem checkWindowTok_sound_len (env : Environment K) (col : List Wire)
    (rest : List (List Wire)) (restFlags : List Bool) (carry : List Wire)
    (hlen : restFlags.length = rest.length)
    (hcol : col.dropLast ++ [(1 : Wire)] = col)
    (hflags : TokFlagsLastOne rest restFlags) (L : ℕ)
    (hlenL : checkWindowTokCarryLen (col.length :: rest.map List.length)
      (true :: restFlags) carry.length = L) :
    soundJudge env (checkWindowTok (col :: rest) (true :: restFlags) carry) (fun out =>
      wireSum env carry + bucketValue env (col :: rest) = 2^(rest.length + 1) * wireSum env out ∧
        TokenEnd out ∧ out.length = L) := by
  intro n hs
  obtain ⟨hval, hreq⟩ := checkWindowTok_sound env col rest restFlags carry hlen hcol hflags n hs
  refine ⟨⟨hval.1, hval.2, ?_⟩, hreq⟩
  rw [checkWindowTok_carry_length col rest restFlags carry hlen hcol hflags n]
  exact hlenL

theorem checkWindowTok_complete_len (env : ProverEnvironment K) (col : List Wire)
    (rest : List (List Wire)) (restFlags : List Bool) (carry : List Wire)
    (hlen : restFlags.length = rest.length)
    (hcol : col.dropLast ++ [(1 : Wire)] = col)
    (hflags : TokFlagsLastOne rest restFlags) (L : ℕ)
    (hlenL : checkWindowTokCarryLen (col.length :: rest.map List.length)
      (true :: restFlags) carry.length = L)
    (hdiv : 2^(rest.length + 1) ∣
      wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: rest)) :
    completeJudge env (checkWindowTok (col :: rest) (true :: restFlags) carry) (fun out =>
      wireSum env.toEnvironment carry + bucketValue env.toEnvironment (col :: rest) =
        2^(rest.length + 1) * wireSum env.toEnvironment out ∧ TokenEnd out ∧ out.length = L) := by
  intro n hs
  obtain ⟨hval, hreq⟩ := checkWindowTok_complete env col rest restFlags carry hlen hcol hflags hdiv n hs
  refine ⟨⟨hval.1, hval.2, ?_⟩, hreq⟩
  rw [checkWindowTok_carry_length col rest restFlags carry hlen hcol hflags n]
  exact hlenL

theorem checkWindowTok_checked {aff : Prop} (cols : List (List Wire)) (flags : List Bool)
    (carry : List Wire) (hc : aff → AffineBuckets cols) (hr : aff → AffineList carry) :
    Checked aff (checkWindowTok cols flags carry) (fun out => AffineList out) := by
  unfold checkWindowTok
  cases cols with
  | nil => exact Checked.pure carry (fun h => hr h)
  | cons col rest =>
      cases flags with
      | nil => exact Checked.pure carry (fun h => hr h)
      | cons flag restFlags =>
          cases flag with
          | false => exact Checked.pure carry (fun h => hr h)
          | true =>
              refine Checked.bind (checkColumnK1_checked col.dropLast carry
                (fun h => affineList_dropLast_tok (hc h col (by simp)))
                hr) fun out hout => ?_
              exact checkBucketsTok_checked rest restFlags out
                (fun h c hc' => hc h c (by simp [hc'])) (fun h => hout h)

theorem checkWindowTok_safe {n : ℕ} (cols : List (List Wire)) (flags : List Bool)
    (carry : List Wire) (hc : ReadsBuckets n cols) (hr : ReadsList n carry) :
    Safe n (checkWindowTok cols flags carry) (fun k out => ReadsList k out) := by
  unfold checkWindowTok
  cases cols with
  | nil => exact Safe.pure carry (fun k hk => readsList_mono hr hk)
  | cons col rest =>
      cases flags with
      | nil => exact Safe.pure carry (fun k hk => readsList_mono hr hk)
      | cons flag restFlags =>
          cases flag with
          | false => exact Safe.pure carry (fun k hk => readsList_mono hr hk)
          | true =>
              refine Safe.bind (checkColumnK1_safe col.dropLast carry
                (readsList_dropLast_tok (hc col (by simp))) hr) fun k hk out hout => ?_
              exact checkBucketsTok_safe rest restFlags out
                (fun c hc' => readsList_mono (hc c (by simp [hc'])) hk) hout

theorem checkColumnK1_plain (col carry : List Wire) :
    ∀ n, PlainOps ((checkColumnK1 col carry).operations n) :=
  fun n => (checkColumnK1_elab col carry).plain n

theorem checkColumnK2_plain (col carry : List Wire) :
    ∀ n, PlainOps ((checkColumnK2 col carry).operations n) :=
  fun n => (checkColumnK2_elab col carry).plain n

theorem checkBucketsTok_plain (cols : List (List Wire)) (flags : List Bool)
    (carry : List Wire) :
    ∀ n, PlainOps ((checkBucketsTok cols flags carry).operations n) := by
  induction cols generalizing flags carry with
  | nil =>
      cases flags with
      | nil => intro n; rw [checkBucketsTok, Circuit.pure_operations_eq]; exact trivial
      | cons flag fs => intro n; rw [checkBucketsTok, Circuit.pure_operations_eq]; exact trivial
  | cons col cols ih =>
      cases flags with
      | nil =>
          intro n
          rw [show checkBucketsTok (col :: cols) [] carry = pure carry from rfl,
            Circuit.pure_operations_eq]
          exact trivial
      | cons flag fs =>
          cases flag with
          | false =>
              intro n
              rw [checkBucketsTok, Circuit.bind_operations_eq, plainOps_append]
              exact ⟨checkColumnK1_plain col carry.dropLast n,
                ih fs ((checkColumnK1 col carry.dropLast).output n) _⟩
          | true =>
              intro n
              rw [checkBucketsTok, Circuit.bind_operations_eq, plainOps_append]
              exact ⟨checkColumnK2_plain col.dropLast carry.dropLast n,
                ih fs ((checkColumnK2 col.dropLast carry.dropLast).output n) _⟩

theorem checkWindowTok_plain (cols : List (List Wire)) (flags : List Bool)
    (carry : List Wire) :
    ∀ n, PlainOps ((checkWindowTok cols flags carry).operations n) := by
  unfold checkWindowTok
  cases cols with
  | nil => intro n; rw [Circuit.pure_operations_eq]; exact trivial
  | cons col rest =>
      cases flags with
      | nil => intro n; rw [Circuit.pure_operations_eq]; exact trivial
      | cons flag restFlags =>
          cases flag with
          | false => intro n; rw [Circuit.pure_operations_eq]; exact trivial
          | true =>
              intro n
              rw [Circuit.bind_operations_eq, plainOps_append]
              exact ⟨checkColumnK1_plain col.dropLast carry n,
                checkBucketsTok_plain rest restFlags
                  ((checkColumnK1 col.dropLast carry).output n) _⟩

theorem ElabSpec.bind_list_len {β : Type} {c : Circuit K (List Wire)}
    {f : List Wire → Circuit K β} {l1 L l2 : ℕ}
    (hc : ElabSpec c l1) (hout : ∀ n, (c.output n).length = L)
    (hf : ∀ a, a.length = L → ElabSpec (f a) l2) :
    ElabSpec (c >>= f) (l1 + l2) where
  length_eq n := by
    rw [Circuit.bind_localLength_eq, hc.length_eq n, (hf _ (hout n)).length_eq _]
  plain n := by
    rw [Circuit.bind_operations_eq, plainOps_append]
    exact ⟨hc.plain n, (hf _ (hout n)).plain _⟩

theorem ElabSpec.bind_pair_len {β : Type} {c : Circuit K (List Wire × List Wire)}
    {f : List Wire × List Wire → Circuit K β} {l1 L l2 : ℕ}
    (hc : ElabSpec c l1) (hout : ∀ n, ((c.output n).2).length = L)
    (hf : ∀ a, a.2.length = L → ElabSpec (f a) l2) :
    ElabSpec (c >>= f) (l1 + l2) where
  length_eq n := by
    rw [Circuit.bind_localLength_eq, hc.length_eq n, (hf _ (hout n)).length_eq _]
  plain n := by
    rw [Circuit.bind_operations_eq, plainOps_append]
    exact ⟨hc.plain n, (hf _ (hout n)).plain _⟩

theorem checkBucketsTokCount_allocations : ∀ (shape : List ℕ) (flags : List Bool) (carry : ℕ),
    (checkBucketsTokCount shape flags carry).allocations =
      checkBucketsTokElab shape flags carry
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | n :: ns, true :: fs, carry => by
      simp only [checkBucketsTokCount, checkBucketsTokElab, checkColumnTokCount, Count.add,
        Count.add_allocations]
      rw [checkBucketsTokCount_allocations ns fs (checkColumnK2OutLen ((n - 1) + (carry - 1)))]
  | n :: ns, false :: fs, carry => by
      simp only [checkBucketsTokCount, checkBucketsTokElab, checkColumnTokCount, Count.add,
        Count.add_allocations]
      rw [checkBucketsTokCount_allocations ns fs (checkColumnK1OutLen (n + (carry - 1)))]

theorem checkWindowTokCount_allocations (shape : List ℕ) (flags : List Bool) (carry : ℕ) :
    (checkWindowTokCount shape flags carry).allocations =
      checkWindowTokElab shape flags carry := by
  cases shape with
  | nil => cases flags <;> rfl
  | cons n ns =>
      cases flags with
      | nil => rfl
      | cons flag fs =>
          cases flag with
          | false => rfl
          | true =>
              simp only [checkWindowTokCount, checkWindowTokElab, checkColumnTokCount, Count.add,
                Count.add_allocations]
              rw [checkBucketsTokCount_allocations ns fs (checkColumnK1OutLen ((n - 1) + carry))]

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

/-! ## Fused checked-column plus tail circuits

`checkTailColOne` consumes a one-wire non-token column together with a five-wire
token-ending carry and enforces `wireSum carry + wireSum col = 4`.
`checkTailColTwo` consumes two two-wire token-ending columns and a four-wire
token-ending carry and enforces `wireSum carry + wireSum colA + 2 * wireSum colB = 8`.
Both return the literal token `[(1 : Wire)]` at cost `⟨1, 3⟩` (one full adder and
two quadratic/affine assertions). -/

private def ctAssertZero (e : Wire) : Circuit K Unit := Circuit.assertZero e

private theorem ctAssertZero_cost (e : Wire) : CostIs (ctAssertZero e) ⟨0, 1⟩ := fun _ => rfl

private theorem ctAssertZero_elab (e : Wire) : ElabSpec (ctAssertZero e) 0 :=
  ⟨fun _ => rfl, fun _ => trivial⟩

private theorem ctAssertZero_checked {aff : Prop} (e : Wire) (hrow : aff → isR1CSRow e) :
    Checked aff (ctAssertZero e) (fun _ => True) where
  rank h := fun _ => ⟨hrow h, trivial⟩
  ir _ := trivial
  output _ _ := trivial

private theorem ctAssertZero_safe (n : ℕ) (e : Wire) :
    Safe n (ctAssertZero e) (fun _ _ => True) :=
  fun _ _ => ⟨fun _ _ => ⟨trivial, trivial⟩, trivial⟩

private theorem ctAssertZero_sound (env : Environment K) (e : Wire) :
    soundJudge env (ctAssertZero e) (fun _ => e.eval env = 0) := by
  intro n hs
  exact ⟨hs.1, ⟨trivial, trivial⟩⟩

private theorem ctAssertZero_complete (env : ProverEnvironment K) (e : Wire)
    (h : e.eval env.toEnvironment = 0) :
    completeJudge env (ctAssertZero e) (fun _ => True) := by
  intro n _
  exact ⟨trivial, h, trivial⟩

private theorem affineList_getD_ct {xs : List Wire} (h : AffineList xs) (i : ℕ) :
    Affine (xs.getD i (0 : Wire)) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact affine_const 0

private theorem readsList_getD_ct {n : ℕ} {xs : List Wire} (h : ReadsList n xs) (i : ℕ) :
    Reads n (xs.getD i (0 : Wire)) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Reads.const n 0

private theorem affineList_singleton_ct {x : Wire} (hx : Affine x) : AffineList [x] := by
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  exact hx

private theorem readsList_singleton_ct {n : ℕ} {x : Wire} (hx : Reads n x) : ReadsList n [x] := by
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  exact hx

private theorem token_last_eq_one_gen (xs : List Wire) (x : Wire)
    (h : TokenEnd (xs ++ [x])) : x = (1 : Wire) := by
  have hlen : (xs ++ [x]).dropLast.length = xs.length := by simp
  have h1 : xs.length < ((xs ++ [x]).dropLast ++ [(1 : Wire)]).length := by simp [hlen]
  have h2 : xs.length < (xs ++ [x]).length := by simp
  have hh := congrArg (fun l => l.getD xs.length (0 : Wire)) h
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hh
  have hleft : ((xs ++ [x]).dropLast ++ [(1 : Wire)])[xs.length]'h1 = (1 : Wire) := by
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  have hright : (xs ++ [x])[xs.length]'h2 = x := by
    rw [List.getElem_append_right (by omega)]
    simp
  rw [hleft, hright] at hh
  exact hh.symm

private theorem tailColOne_bits (s p c2 c3 : K)
    (h1 : s + c2 + c3 + 1 = 0) (h2 : s * c2 + (p + 1) = 0) :
    s.val + 2 * p.val + c2.val + c3.val + 1 = 4 := by
  rcases f2_cases s with rfl | rfl <;>
    rcases f2_cases p with rfl | rfl <;>
    rcases f2_cases c2 with rfl | rfl <;>
    rcases f2_cases c3 with rfl | rfl <;>
    revert h1 h2
  all_goals
    intro h1 h2
    simp only [ZMod.val_zero, ZMod.val_one]
    try norm_num
    try exact absurd h1 (by decide)
    try exact absurd h2 (by decide)

private theorem tailColOne_bits_rev (s p c2 c3 : K)
    (h : s.val + 2 * p.val + c2.val + c3.val + 1 = 4) :
    s + c2 + c3 + 1 = 0 ∧ s * c2 + (p + 1) = 0 := by
  rcases f2_cases s with rfl | rfl <;>
    rcases f2_cases p with rfl | rfl <;>
    rcases f2_cases c2 with rfl | rfl <;>
    rcases f2_cases c3 with rfl | rfl <;>
    revert h
  all_goals
    intro h
    first | decide | exact absurd h (by decide)

private theorem tailColTwo_bits (s p c2 v : K)
    (h1 : s * p + (s + p + 1) = 0) (h2 : (s + c2) * (s + p + v) + (p + c2 + v) = 0) :
    s.val + 2 * p.val + c2.val + 2 * v.val = 4 := by
  rcases f2_cases s with rfl | rfl <;>
    rcases f2_cases p with rfl | rfl <;>
    rcases f2_cases c2 with rfl | rfl <;>
    rcases f2_cases v with rfl | rfl <;>
    revert h1 h2
  all_goals
    intro h1 h2
    simp only [ZMod.val_zero, ZMod.val_one]
    try norm_num
    try exact absurd h1 (by decide)
    try exact absurd h2 (by decide)

private theorem tailColTwo_bits_rev (s p c2 v : K)
    (h : s.val + 2 * p.val + c2.val + 2 * v.val = 4) :
    s * p + (s + p + 1) = 0 ∧ (s + c2) * (s + p + v) + (p + c2 + v) = 0 := by
  rcases f2_cases s with rfl | rfl <;>
    rcases f2_cases p with rfl | rfl <;>
    rcases f2_cases c2 with rfl | rfl <;>
    rcases f2_cases v with rfl | rfl <;>
    revert h
  all_goals
    intro h
    first | decide | exact absurd h (by decide)

def checkTailColOne (col carry : List Wire) : Circuit K (List Wire) := do
  let w := col.getD 0 (0 : Wire)
  let c0 := carry.getD 0 (0 : Wire)
  let c1 := carry.getD 1 (0 : Wire)
  let c2 := carry.getD 2 (0 : Wire)
  let c3 := carry.getD 3 (0 : Wire)
  let sc ← fullAdder w c0 c1
  ctAssertZero (sc.1 + c2 + c3 + (1 : Wire))
  ctAssertZero (sc.1 * c2 + (sc.2 + (1 : Wire)))
  pure [(1 : Wire)]

theorem checkTailColOne_cost (col carry : List Wire) :
    CostIs (checkTailColOne col carry) ⟨1, 3⟩ := by
  unfold checkTailColOne
  refine costIs_eq (CostIs.bind (fullAdder_cost _ _ _) fun sc =>
    CostIs.bind (ctAssertZero_cost _) fun _ =>
    CostIs.bind (ctAssertZero_cost _) fun _ => CostIs.pure _) ?_
  rfl

theorem checkTailColOne_output (col carry : List Wire) (n : ℕ) :
    ((checkTailColOne col carry).output n) = [(1 : Wire)] := by
  unfold checkTailColOne
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]

theorem checkTailColOne_elab (col carry : List Wire) :
    ElabSpec (checkTailColOne col carry) 1 := by
  unfold checkTailColOne
  exact ElabSpec.eq (ElabSpec.bind (fullAdder_elab _ _ _) fun sc =>
    ElabSpec.bind (ctAssertZero_elab _) fun _ =>
    ElabSpec.bind (ctAssertZero_elab _) fun _ => ElabSpec.pure _) rfl

theorem checkTailColOne_checked {aff : Prop} (col carry : List Wire)
    (hc : aff → AffineList col) (hr : aff → AffineList carry) :
    Checked aff (checkTailColOne col carry) (fun out => AffineList out) := by
  unfold checkTailColOne
  refine Checked.bind (fullAdder_checked (col.getD 0 (0 : Wire)) (carry.getD 0 (0 : Wire))
    (carry.getD 1 (0 : Wire))
    (fun h => affineList_getD_ct (hc h) 0)
    (fun h => affineList_getD_ct (hr h) 0)
    (fun h => affineList_getD_ct (hr h) 1)) fun sc hsc => ?_
  refine Checked.bind (ctAssertZero_checked _
    (fun h => Solution.BabyJubJubScalarMulGF2.GF2Core.isR1CSRow_of_affine (affine_add (affine_add
      (affine_add (hsc h).1 (affineList_getD_ct (hr h) 2))
      (affineList_getD_ct (hr h) 3)) (affine_const 1)))) fun _ _ => ?_
  refine Checked.bind (ctAssertZero_checked _
    (fun h => isR1CSRow_mul_add (hsc h).1 (affineList_getD_ct (hr h) 2)
      (affine_add (hsc h).2 (affine_const 1)))) fun _ _ => ?_
  exact Checked.pure _ (fun h => affineList_singleton_ct (affine_const 1))

theorem checkTailColOne_safe {n : ℕ} (col carry : List Wire)
    (hc : ReadsList n col) (hr : ReadsList n carry) :
    Safe n (checkTailColOne col carry) (fun k out => ReadsList k out) := by
  unfold checkTailColOne
  refine Safe.bind (fullAdder_safe _ _ _
    (readsList_getD_ct hc 0) (readsList_getD_ct hr 0) (readsList_getD_ct hr 1))
    fun k hk _ _ => ?_
  refine Safe.bind (ctAssertZero_safe k _) fun k' hk' _ _ => ?_
  refine Safe.bind (ctAssertZero_safe k' _) fun k'' hk'' _ _ => ?_
  exact Safe.pure _ (fun k3 _ => readsList_singleton_ct (Reads.const k3 1))

theorem checkTailColOne_sound (env : Environment K) (col carry : List Wire)
    (hcol : col.length = 1) (hlen : carry.length = 5) (htok : TokenEnd carry) :
    soundJudge env (checkTailColOne col carry) (fun out =>
      out = [(1 : Wire)] ∧ wireSum env carry + wireSum env col = 4) := by
  cases col with
  | nil => simp at hcol
  | cons w ct =>
    cases ct with
    | cons _ _ => simp at hcol
    | nil =>
      cases carry with
      | nil => simp at hlen
      | cons c0 r0 =>
        cases r0 with
        | nil => simp at hlen
        | cons c1 r1 =>
          cases r1 with
          | nil => simp at hlen
          | cons c2 r2 =>
            cases r2 with
            | nil => simp at hlen
            | cons c3 r3 =>
              cases r3 with
              | nil => simp at hlen
              | cons c4 r4 =>
                cases r4 with
                | cons _ _ => simp at hlen
                | nil =>
                  have hc4 : c4 = (1 : Wire) :=
                    token_last_eq_one_gen [c0, c1, c2, c3] c4 htok
                  unfold checkTailColOne
                  simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
                  refine soundJudge.bind (fullAdder_sound env w c0 c1) fun sc hsc => ?_
                  refine soundJudge.bind (ctAssertZero_sound env
                    (sc.1 + c2 + c3 + (1 : Wire))) fun _ h1 => ?_
                  refine soundJudge.bind (ctAssertZero_sound env
                    (sc.1 * c2 + (sc.2 + (1 : Wire)))) fun _ h2 => ?_
                  apply soundJudge.pure
                  constructor
                  · rfl
                  · have h1' : sc.1.eval env + c2.eval env + c3.eval env + 1 = 0 := by
                      simpa [Expression.eval] using h1
                    have h2' : sc.1.eval env * c2.eval env + (sc.2.eval env + 1) = 0 := by
                      simpa [Expression.eval] using h2
                    have hbit := tailColOne_bits (sc.1.eval env) (sc.2.eval env)
                      (c2.eval env) (c3.eval env) h1' h2'
                    have hc4v : (c4.eval env).val = 1 := by
                      rw [hc4]; change (ZMod.val (1 : K)) = 1; decide
                    simp only [wireSum, List.map_cons, List.sum_cons, List.map_nil,
                      List.sum_nil, Nat.add_zero]
                    rw [hc4v]
                    omega

theorem checkTailColOne_complete (env : ProverEnvironment K) (col carry : List Wire)
    (hcol : col.length = 1) (hlen : carry.length = 5) (htok : TokenEnd carry)
    (hsum : wireSum env.toEnvironment carry + wireSum env.toEnvironment col = 4) :
    completeJudge env (checkTailColOne col carry) (fun out => out = [(1 : Wire)]) := by
  cases col with
  | nil => simp at hcol
  | cons w ct =>
    cases ct with
    | cons _ _ => simp at hcol
    | nil =>
      cases carry with
      | nil => simp at hlen
      | cons c0 r0 =>
        cases r0 with
        | nil => simp at hlen
        | cons c1 r1 =>
          cases r1 with
          | nil => simp at hlen
          | cons c2 r2 =>
            cases r2 with
            | nil => simp at hlen
            | cons c3 r3 =>
              cases r3 with
              | nil => simp at hlen
              | cons c4 r4 =>
                cases r4 with
                | cons _ _ => simp at hlen
                | nil =>
                  have hc4 : c4 = (1 : Wire) :=
                    token_last_eq_one_gen [c0, c1, c2, c3] c4 htok
                  have hc4v : (c4.eval env.toEnvironment).val = 1 := by
                    rw [hc4]; change (ZMod.val (1 : K)) = 1; decide
                  have hsum' : (w.eval env.toEnvironment).val +
                      (c0.eval env.toEnvironment).val + (c1.eval env.toEnvironment).val +
                      (c2.eval env.toEnvironment).val + (c3.eval env.toEnvironment).val + 1 = 4 := by
                    simp only [wireSum, List.map_cons, List.sum_cons, List.map_nil,
                      List.sum_nil, Nat.add_zero] at hsum
                    rw [hc4v] at hsum
                    omega
                  unfold checkTailColOne
                  simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
                  refine completeJudge.bind (fullAdder_complete env w c0 c1) fun sc hsc => ?_
                  have hbit : (sc.1.eval env.toEnvironment).val +
                      2 * (sc.2.eval env.toEnvironment).val +
                      (c2.eval env.toEnvironment).val +
                      (c3.eval env.toEnvironment).val + 1 = 4 := by
                    omega
                  obtain ⟨h1', h2'⟩ := tailColOne_bits_rev (sc.1.eval env.toEnvironment)
                    (sc.2.eval env.toEnvironment) (c2.eval env.toEnvironment)
                    (c3.eval env.toEnvironment) hbit
                  have hz1 : (sc.1 + c2 + c3 + (1 : Wire)).eval env.toEnvironment = 0 := by
                    simpa [Expression.eval] using h1'
                  have hz2 : (sc.1 * c2 + (sc.2 + (1 : Wire))).eval env.toEnvironment = 0 := by
                    simpa [Expression.eval] using h2'
                  refine completeJudge.bind (ctAssertZero_complete env _ hz1) fun _ _ => ?_
                  refine completeJudge.bind (ctAssertZero_complete env _ hz2) fun _ _ => ?_
                  exact completeJudge.pure _ rfl

def checkTailColTwo (colA colB carry : List Wire) : Circuit K (List Wire) := do
  let w := colA.getD 0 (0 : Wire)
  let v := colB.getD 0 (0 : Wire)
  let c0 := carry.getD 0 (0 : Wire)
  let c1 := carry.getD 1 (0 : Wire)
  let c2 := carry.getD 2 (0 : Wire)
  let sc ← fullAdder w c0 c1
  ctAssertZero (sc.1 * sc.2 + (sc.1 + sc.2 + (1 : Wire)))
  ctAssertZero ((sc.1 + c2) * (sc.1 + sc.2 + v) + (sc.2 + c2 + v))
  pure [(1 : Wire)]

theorem checkTailColTwo_cost (colA colB carry : List Wire) :
    CostIs (checkTailColTwo colA colB carry) ⟨1, 3⟩ := by
  unfold checkTailColTwo
  refine costIs_eq (CostIs.bind (fullAdder_cost _ _ _) fun sc =>
    CostIs.bind (ctAssertZero_cost _) fun _ =>
    CostIs.bind (ctAssertZero_cost _) fun _ => CostIs.pure _) ?_
  rfl

theorem checkTailColTwo_output (colA colB carry : List Wire) (n : ℕ) :
    ((checkTailColTwo colA colB carry).output n) = [(1 : Wire)] := by
  unfold checkTailColTwo
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]

theorem checkTailColTwo_elab (colA colB carry : List Wire) :
    ElabSpec (checkTailColTwo colA colB carry) 1 := by
  unfold checkTailColTwo
  exact ElabSpec.eq (ElabSpec.bind (fullAdder_elab _ _ _) fun sc =>
    ElabSpec.bind (ctAssertZero_elab _) fun _ =>
    ElabSpec.bind (ctAssertZero_elab _) fun _ => ElabSpec.pure _) rfl

theorem checkTailColTwo_checked {aff : Prop} (colA colB carry : List Wire)
    (ha : aff → AffineList colA) (hb : aff → AffineList colB)
    (hr : aff → AffineList carry) :
    Checked aff (checkTailColTwo colA colB carry) (fun out => AffineList out) := by
  unfold checkTailColTwo
  refine Checked.bind (fullAdder_checked (colA.getD 0 (0 : Wire)) (carry.getD 0 (0 : Wire))
    (carry.getD 1 (0 : Wire))
    (fun h => affineList_getD_ct (ha h) 0)
    (fun h => affineList_getD_ct (hr h) 0)
    (fun h => affineList_getD_ct (hr h) 1)) fun sc hsc => ?_
  refine Checked.bind (ctAssertZero_checked _
    (fun h => isR1CSRow_mul_add (hsc h).1 (hsc h).2
      (affine_add (affine_add (hsc h).1 (hsc h).2) (affine_const 1)))) fun _ _ => ?_
  refine Checked.bind (ctAssertZero_checked _
    (fun h => isR1CSRow_mul_add
      (affine_add (hsc h).1 (affineList_getD_ct (hr h) 2))
      (affine_add (affine_add (hsc h).1 (hsc h).2)
        (affineList_getD_ct (hb h) 0))
      (affine_add (affine_add (hsc h).2 (affineList_getD_ct (hr h) 2))
        (affineList_getD_ct (hb h) 0)))) fun _ _ => ?_
  exact Checked.pure _ (fun h => affineList_singleton_ct (affine_const 1))

theorem checkTailColTwo_safe {n : ℕ} (colA colB carry : List Wire)
    (ha : ReadsList n colA) (hb : ReadsList n colB) (hr : ReadsList n carry) :
    Safe n (checkTailColTwo colA colB carry) (fun k out => ReadsList k out) := by
  unfold checkTailColTwo
  refine Safe.bind (fullAdder_safe _ _ _
    (readsList_getD_ct ha 0) (readsList_getD_ct hr 0) (readsList_getD_ct hr 1))
    fun k hk _ _ => ?_
  refine Safe.bind (ctAssertZero_safe k _) fun k' hk' _ _ => ?_
  refine Safe.bind (ctAssertZero_safe k' _) fun k'' hk'' _ _ => ?_
  exact Safe.pure _ (fun k3 _ => readsList_singleton_ct (Reads.const k3 1))

theorem checkTailColTwo_sound (env : Environment K) (colA colB carry : List Wire)
    (hA : colA.length = 2) (hB : colB.length = 2) (hlen : carry.length = 4)
    (htokA : TokenEnd colA) (htokB : TokenEnd colB) (htok : TokenEnd carry) :
    soundJudge env (checkTailColTwo colA colB carry) (fun out =>
      out = [(1 : Wire)] ∧
      wireSum env carry + wireSum env colA + 2 * wireSum env colB = 8) := by
  cases colA with
  | nil => simp at hA
  | cons w ta =>
    cases ta with
    | nil => simp at hA
    | cons w1 ta2 =>
      cases ta2 with
      | cons _ _ => simp at hA
      | nil =>
        cases colB with
        | nil => simp at hB
        | cons v bt =>
          cases bt with
          | nil => simp at hB
          | cons v1 bt2 =>
            cases bt2 with
            | cons _ _ => simp at hB
            | nil =>
              cases carry with
              | nil => simp at hlen
              | cons c0 r0 =>
                cases r0 with
                | nil => simp at hlen
                | cons c1 r1 =>
                  cases r1 with
                  | nil => simp at hlen
                  | cons c2 r2 =>
                    cases r2 with
                    | nil => simp at hlen
                    | cons c3 r3 =>
                      cases r3 with
                      | cons _ _ => simp at hlen
                      | nil =>
                        have hw1 : w1 = (1 : Wire) :=
                          token_last_eq_one_gen [w] w1 htokA
                        have hv1 : v1 = (1 : Wire) :=
                          token_last_eq_one_gen [v] v1 htokB
                        have hc3 : c3 = (1 : Wire) :=
                          token_last_eq_one_gen [c0, c1, c2] c3 htok
                        unfold checkTailColTwo
                        simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
                        refine soundJudge.bind (fullAdder_sound env w c0 c1) fun sc hsc => ?_
                        refine soundJudge.bind (ctAssertZero_sound env
                          (sc.1 * sc.2 + (sc.1 + sc.2 + (1 : Wire)))) fun _ h1 => ?_
                        refine soundJudge.bind (ctAssertZero_sound env
                          ((sc.1 + c2) * (sc.1 + sc.2 + v) + (sc.2 + c2 + v))) fun _ h2 => ?_
                        apply soundJudge.pure
                        constructor
                        · rfl
                        · have h1' : sc.1.eval env * sc.2.eval env + (sc.1.eval env +
                              sc.2.eval env + 1) = 0 := by
                            simpa [Expression.eval] using h1
                          have h2' : (sc.1.eval env + c2.eval env) *
                              (sc.1.eval env + sc.2.eval env + v.eval env) +
                              (sc.2.eval env + c2.eval env + v.eval env) = 0 := by
                            simpa [Expression.eval] using h2
                          have hbit := tailColTwo_bits (sc.1.eval env) (sc.2.eval env)
                            (c2.eval env) (v.eval env) h1' h2'
                          have hw1v : (w1.eval env).val = 1 := by
                            rw [hw1]; change (ZMod.val (1 : K)) = 1; decide
                          have hv1v : (v1.eval env).val = 1 := by
                            rw [hv1]; change (ZMod.val (1 : K)) = 1; decide
                          have hc3v : (c3.eval env).val = 1 := by
                            rw [hc3]; change (ZMod.val (1 : K)) = 1; decide
                          simp only [wireSum, List.map_cons, List.sum_cons, List.map_nil,
                            List.sum_nil, Nat.add_zero]
                          rw [hw1v, hv1v, hc3v]
                          omega

theorem checkTailColTwo_complete (env : ProverEnvironment K)
    (colA colB carry : List Wire)
    (hA : colA.length = 2) (hB : colB.length = 2) (hlen : carry.length = 4)
    (htokA : TokenEnd colA) (htokB : TokenEnd colB) (htok : TokenEnd carry)
    (hsum : wireSum env.toEnvironment carry + wireSum env.toEnvironment colA +
      2 * wireSum env.toEnvironment colB = 8) :
    completeJudge env (checkTailColTwo colA colB carry) (fun out => out = [(1 : Wire)]) := by
  cases colA with
  | nil => simp at hA
  | cons w ta =>
    cases ta with
    | nil => simp at hA
    | cons w1 ta2 =>
      cases ta2 with
      | cons _ _ => simp at hA
      | nil =>
        cases colB with
        | nil => simp at hB
        | cons v bt =>
          cases bt with
          | nil => simp at hB
          | cons v1 bt2 =>
            cases bt2 with
            | cons _ _ => simp at hB
            | nil =>
              cases carry with
              | nil => simp at hlen
              | cons c0 r0 =>
                cases r0 with
                | nil => simp at hlen
                | cons c1 r1 =>
                  cases r1 with
                  | nil => simp at hlen
                  | cons c2 r2 =>
                    cases r2 with
                    | nil => simp at hlen
                    | cons c3 r3 =>
                      cases r3 with
                      | cons _ _ => simp at hlen
                      | nil =>
                        have hw1 : w1 = (1 : Wire) :=
                          token_last_eq_one_gen [w] w1 htokA
                        have hv1 : v1 = (1 : Wire) :=
                          token_last_eq_one_gen [v] v1 htokB
                        have hc3 : c3 = (1 : Wire) :=
                          token_last_eq_one_gen [c0, c1, c2] c3 htok
                        have hw1v : (w1.eval env.toEnvironment).val = 1 := by
                          rw [hw1]; change (ZMod.val (1 : K)) = 1; decide
                        have hv1v : (v1.eval env.toEnvironment).val = 1 := by
                          rw [hv1]; change (ZMod.val (1 : K)) = 1; decide
                        have hc3v : (c3.eval env.toEnvironment).val = 1 := by
                          rw [hc3]; change (ZMod.val (1 : K)) = 1; decide
                        have hsum' : (w.eval env.toEnvironment).val +
                            (c0.eval env.toEnvironment).val + (c1.eval env.toEnvironment).val +
                            (c2.eval env.toEnvironment).val +
                            2 * (v.eval env.toEnvironment).val = 4 := by
                          simp only [wireSum, List.map_cons, List.sum_cons, List.map_nil,
                            List.sum_nil, Nat.add_zero] at hsum
                          rw [hw1v, hv1v, hc3v] at hsum
                          omega
                        unfold checkTailColTwo
                        simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
                        refine completeJudge.bind (fullAdder_complete env w c0 c1) fun sc hsc => ?_
                        have hbit : (sc.1.eval env.toEnvironment).val +
                            2 * (sc.2.eval env.toEnvironment).val +
                            (c2.eval env.toEnvironment).val +
                            2 * (v.eval env.toEnvironment).val = 4 := by
                          omega
                        obtain ⟨h1', h2'⟩ := tailColTwo_bits_rev (sc.1.eval env.toEnvironment)
                          (sc.2.eval env.toEnvironment) (c2.eval env.toEnvironment)
                          (v.eval env.toEnvironment) hbit
                        have hz1 : (sc.1 * sc.2 + (sc.1 + sc.2 + (1 : Wire))).eval
                            env.toEnvironment = 0 := by
                          simpa [Expression.eval] using h1'
                        have hz2 : ((sc.1 + c2) * (sc.1 + sc.2 + v) +
                            (sc.2 + c2 + v)).eval env.toEnvironment = 0 := by
                          simpa [Expression.eval] using h2'
                        refine completeJudge.bind (ctAssertZero_complete env _ hz1) fun _ _ => ?_
                        refine completeJudge.bind (ctAssertZero_complete env _ hz2) fun _ _ => ?_
                        exact completeJudge.pure _ rfl

end GF2BatchTileTree.HighWindow

end
