import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-!
The doubling denominator needs a fallback only when v is zero.
An odd residue then encodes 0 or m. One product per word distinguishes
the latter case, and the power-of-two residue is already canonical.
-/
namespace Solution.BabyJubJubScalarMulGF2.GF2RnsExtra

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers

set_option maxHeartbeats 800000

private theorem count_sum (a b c d : ℕ) :
    (⟨a, b⟩ : Count) + ⟨c, d⟩ = ⟨a + c, b + d⟩ := rfl

private def low {n : ℕ} (x : Word n) : Wire := if h : 0 < n then x[0] else 0

private theorem affine_low {n : ℕ} {x : Word n} (hx : GF2Core.AffineW x) :
    Affine (low x) := by
  unfold low
  split
  · exact hx 0 ‹_›
  · exact affine_const 0

private theorem reads_low {n k : ℕ} {x : Word n} (hx : ReadsW k x) :
    Reads k (low x) := by
  unfold low
  split
  · exact hx 0 ‹_›
  · exact Reads.const k 0

private def maskWord (m : ℕ) {n : ℕ} (b : Wire) (x : Word n) : Circuit K (Word n) := do
  let a ← andGate b (low x)
  return xorWord (xorWord x (bitScaleWord n a m)) (bitScaleWord n b (slopeD % m))

private theorem maskWord_cost (m : ℕ) {n : ℕ} (b : Wire) (x : Word n) :
    CostIs (maskWord m b x) ⟨1,1⟩ :=
  CostIs.bind (andGate_cost _ _) fun _ => CostIs.pure _

private theorem maskWord_elab (m : ℕ) {n : ℕ} (b : Wire) (x : Word n) :
    ElabSpec (maskWord m b x) 1 :=
  ElabSpec.bind (andGate_elab _ _) fun _ => ElabSpec.pure _

private theorem maskWord_checked (m : ℕ) {n : ℕ} {aff : Prop} (b : Wire) (x : Word n)
    (hb : aff → Affine b) (hx : aff → GF2Core.AffineW x) :
    Checked aff (maskWord m b x) GF2Core.AffineW :=
  Checked.bind (andGate_checked _ _ hb (fun h => affine_low (hx h))) fun _ ha =>
  Checked.pure _ fun h => affine_xorWord (affine_xorWord (hx h) (affine_bitScaleWord _ (ha h) _))
    (affine_bitScaleWord _ (hb h) _)

private theorem maskWord_safe (m : ℕ) {n k : ℕ} (b : Wire) (x : Word n)
    (hb : Reads k b) (hx : ReadsW k x) :
    Safe k (maskWord m b x) (fun u y => ReadsW u y) :=
  Safe.bind (andGate_safe _ _ hb (reads_low hx)) fun _ hk _ ha =>
  Safe.pure _ fun _ hl =>
    reads_xorWord (reads_xorWord (fun i hi => (hx i hi).mono (le_trans hk hl))
      (reads_bitScaleWord _ (ha.mono hl) _)) (reads_bitScaleWord _ (hb.mono (le_trans hk hl)) _)

private theorem xor_left_zero (e : Environment K) {n : ℕ} (x y : Word n)
    (hx : wordVal e x = 0) : wordVal e (xorWord x y) = wordVal e y := by
  apply wordVal_ext
  intro i hi
  simp only [xorWord, Vector.getElem_ofFn, Expression.eval,
    (wordVal_eq_zero_iff e x).mp hx i hi, zero_add]

private theorem xor_right_zero (e : Environment K) {n : ℕ} (x y : Word n)
    (hy : wordVal e y = 0) : wordVal e (xorWord x y) = wordVal e x := by
  apply wordVal_ext
  intro i hi
  simp only [xorWord, Vector.getElem_ofFn, Expression.eval,
    (wordVal_eq_zero_iff e y).mp hy i hi, add_zero]

private abbrev Good (n m : ℕ) : Prop :=
  0 < n ∧ 0 < m ∧ m < 2 ^ n ∧ 2 ^ n ≤ 2 * m ∧ m.testBit 0 = true

private theorem maskWord_eq (e : Environment K) {m n : ℕ} {v : ℤ}
    {b a : Wire} {x : Word n} (hm : Good n m)
    (hx : (wordVal e x : ℤ) ≡ v [ZMOD (m : ℤ)]) (hz : b.eval e = 1 → v = 0)
    (ha : a.eval e = b.eval e * (low x).eval e) :
    (wordVal e (xorWord (xorWord x (bitScaleWord n a m))
      (bitScaleWord n b (slopeD % m))) : ℤ) ≡
      (if b.eval e = 1 then (slopeD : ℤ) else v) [ZMOD (m : ℤ)] := by
  obtain ⟨hn, hp, hlt, hbound, hodd⟩ := hm
  rcases f2_cases (b.eval e) with h | h
  · rw [if_neg (by rw [h]; decide), xor_right_zero, xor_right_zero]
    · exact hx
    · simp [wordVal_bitScaleWord, ha, h]
    · simp [wordVal_bitScaleWord, h]
  rw [if_pos h]
  rw [hz h] at hx
  have hd : m ∣ wordVal e x := by exact_mod_cast Int.modEq_zero_iff_dvd.mp hx
  have hr := wordVal_lt e x
  have hcases : wordVal e x = 0 ∨ wordVal e x = m := by
    obtain ⟨k,hk⟩ := hd
    rcases k with _|_|k
    · left; simpa using hk
    · right; simpa using hk
    · have hbad : 2 * m ≤ wordVal e x := by
        rw [hk, mul_comm 2]
        exact Nat.mul_le_mul_left m (by omega)
      omega
  have he : wordVal e x = wordVal e (bitScaleWord n a m) := by
    rw [wordVal_bitScaleWord, Nat.mod_eq_of_lt hlt, ha, h, one_mul, low, dif_pos hn]
    rcases hcases with h0 | h1
    · rw [h0, (wordVal_eq_zero_iff e x).mp h0 0 hn]; simp
    · have hh := wordVal_testBit e x 0 hn
      rw [h1, hodd] at hh
      have hb := of_decide_eq_true hh.symm
      rw [h1, hb, show (1 : K).val = 1 by decide, one_mul]
  rw [xor_left_zero e _ _ ((wordVal_xor_eq_zero_iff e _ _).mpr he),
    wordVal_bitScaleWord, h, show (1 : K).val = 1 by decide, one_mul,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt slopeD hp) hlt), Int.ModEq]
  exact_mod_cast Nat.mod_mod slopeD m

private theorem maskWord_sound (env : Environment K) {m n : ℕ} {v : ℤ}
    (b : Wire) {x : Word n} (hm : Good n m)
    (hx : (wordVal env x : ℤ) ≡ v [ZMOD (m : ℤ)]) (hz : b.eval env = 1 → v = 0) :
    soundJudge env (maskWord m b x)
      (fun y => (wordVal env y : ℤ) ≡
        (if b.eval env = 1 then (slopeD : ℤ) else v) [ZMOD (m : ℤ)]) :=
  soundJudge.bind (andGate_sound env _ _) fun _ ha =>
  soundJudge.pure _ (maskWord_eq env hm hx hz ha)

private theorem maskWord_complete (env : ProverEnvironment K) {m n : ℕ} {v : ℤ}
    (b : Wire) {x : Word n} (hm : Good n m)
    (hx : (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (m : ℤ)])
    (hz : b.eval env.toEnvironment = 1 → v = 0) :
    completeJudge env (maskWord m b x)
      (fun y => (wordVal env.toEnvironment y : ℤ) ≡
        (if b.eval env.toEnvironment = 1 then (slopeD : ℤ) else v) [ZMOD (m : ℤ)]) :=
  completeJudge.bind (andGate_complete env _ _) fun _ ha =>
  completeJudge.pure _ (maskWord_eq env.toEnvironment hm hx hz ha)

private theorem allM : ∀ w ∈ pairWs, Good w (modVal .mers w) := by decide
private theorem allF : ∀ w ∈ pairWs ++ fermWs, Good (w+1) (modVal .ferm w) := by decide

private def maskP2 (b : Wire) (x : Word pow2W) : Word pow2W :=
  xorWord x (bitScaleWord pow2W b slopeD)

private theorem maskP2_eq (env : Environment K) {v : ℤ} (b : Wire) {x : Word pow2W}
    (hx : (wordVal env x : ℤ) ≡ v [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hz : b.eval env = 1 → v = 0) :
    (wordVal env (maskP2 b x) : ℤ) ≡ (if b.eval env = 1 then (slopeD : ℤ) else v)
      [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  unfold maskP2
  rcases f2_cases (b.eval env) with h | h
  · rw [if_neg (by rw [h]; decide), xor_right_zero]
    · exact hx
    · simp [wordVal_bitScaleWord, h]
  rw [hz h] at hx
  have hd : 2 ^ pow2W ∣ wordVal env x := by
    simp only [modVal] at hx
    exact_mod_cast Int.modEq_zero_iff_dvd.mp hx
  have hzero := Nat.eq_zero_of_dvd_of_lt hd (wordVal_lt env x)
  rw [if_pos h, xor_left_zero _ _ _ hzero, wordVal_bitScaleWord,
    h, show (1 : K).val = 1 by decide, one_mul, Int.ModEq, modVal]
  exact_mod_cast Nat.mod_mod slopeD (2 ^ pow2W)

private def pairMask (b : Wire) : {ws : List ℕ} → PairVec ws → Circuit K (PairVec ws)
  | [], .nil => pure .nil
  | w :: _, .cons x y r => do
    let m ← maskWord (modVal .mers w) b x
    let f ← maskWord (modVal .ferm w) b y
    let t ← pairMask b r
    return .cons m f t

private def fermMask (b : Wire) : {ws : List ℕ} → FermVec ws → Circuit K (FermVec ws)
  | [], .nil => pure .nil
  | w :: _, .cons y r => do
    let f ← maskWord (modVal .ferm w) b y
    let t ← fermMask b r
    return .cons f t

private def pairSteps : List ℕ → ℕ
  | [] => 0
  | _ :: ws => 1 + (1 + pairSteps ws)

private theorem pairMask_cost (b : Wire) : ∀ {ws : List ℕ} (a : PairVec ws),
    CostIs (pairMask b a) ⟨pairSteps ws, pairSteps ws⟩
  | [], .nil => costIs_eq (CostIs.pure _) rfl
  | w :: _, .cons x y r =>
    costIs_eq (CostIs.bind (maskWord_cost (modVal .mers w) b x) fun _ =>
      CostIs.bind (maskWord_cost (modVal .ferm w) b y) fun _ =>
      CostIs.bind (pairMask_cost b r) fun _ => CostIs.pure _) (by simp [pairSteps, count_sum, Count.zero])

private theorem pairMask_elab (b : Wire) : ∀ {ws : List ℕ} (a : PairVec ws),
    ElabSpec (pairMask b a) (pairSteps ws)
  | [], .nil => ElabSpec.pure _
  | w :: _, .cons x y r =>
    ElabSpec.eq (ElabSpec.bind (maskWord_elab (modVal .mers w) b x) fun _ =>
      ElabSpec.bind (maskWord_elab (modVal .ferm w) b y) fun _ =>
      ElabSpec.bind (pairMask_elab b r) fun _ => ElabSpec.pure _) (by simp [pairSteps])

private theorem fermMask_cost (b : Wire) : ∀ {ws : List ℕ} (a : FermVec ws),
    CostIs (fermMask b a) ⟨ws.length, ws.length⟩
  | [], .nil => costIs_eq (CostIs.pure _) rfl
  | w :: _, .cons y r =>
    costIs_eq (CostIs.bind (maskWord_cost (modVal .ferm w) b y) fun _ =>
      CostIs.bind (fermMask_cost b r) fun _ => CostIs.pure _)
      (by simp [count_sum, Count.zero, Nat.add_comm])

private theorem fermMask_elab (b : Wire) : ∀ {ws : List ℕ} (a : FermVec ws),
    ElabSpec (fermMask b a) ws.length
  | [], .nil => ElabSpec.pure _
  | w :: _, .cons y r =>
    ElabSpec.eq (ElabSpec.bind (maskWord_elab (modVal .ferm w) b y) fun _ =>
      ElabSpec.bind (fermMask_elab b r) fun _ => ElabSpec.pure _)
      (by simp [Nat.add_comm])

private theorem pairMask_checked {aff : Prop} (b : Wire) (hb : aff → Affine b) :
    ∀ {ws : List ℕ} {a : PairVec ws}, (aff → PairAffine a) → Checked aff (pairMask b a) PairAffine
  | [], .nil, _ => Checked.pure _ fun _ => trivial
  | w :: _, .cons x y r, ha =>
    Checked.bind (maskWord_checked (modVal .mers w) b x hb (fun h => (ha h).1)) fun _ hm =>
    Checked.bind (maskWord_checked (modVal .ferm w) b y hb (fun h => (ha h).2.1)) fun _ hf =>
    Checked.bind (pairMask_checked b hb (fun h => (ha h).2.2)) fun _ hr =>
    Checked.pure _ fun h => ⟨hm h, hf h, hr h⟩

private theorem fermMask_checked {aff : Prop} (b : Wire) (hb : aff → Affine b) :
    ∀ {ws : List ℕ} {a : FermVec ws}, (aff → FermAffine a) → Checked aff (fermMask b a) FermAffine
  | [], .nil, _ => Checked.pure _ fun _ => trivial
  | w :: _, .cons y r, ha =>
    Checked.bind (maskWord_checked (modVal .ferm w) b y hb (fun h => (ha h).1)) fun _ hf =>
    Checked.bind (fermMask_checked b hb (fun h => (ha h).2)) fun _ hr =>
    Checked.pure _ fun h => ⟨hf h, hr h⟩

private theorem pairMask_safe {n : ℕ} (b : Wire) :
    ∀ {ws : List ℕ} {a : PairVec ws}, Reads n b → PairReads n a →
      Safe n (pairMask b a) (fun m v => PairReads m v)
  | [], .nil, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: _, .cons x y r, hb, ha =>
    Safe.bind (maskWord_safe (modVal .mers w) b x hb ha.1) fun _ h1 _ hm =>
    Safe.bind (maskWord_safe (modVal .ferm w) b y (hb.mono h1)
      (fun i hi => (ha.2.1 i hi).mono h1)) fun _ h2 _ hf =>
    Safe.bind (pairMask_safe b (hb.mono (le_trans h1 h2))
      (pairReads_mono (le_trans h1 h2) ha.2.2)) fun _ h3 _ hr =>
    Safe.pure _ fun _ h4 =>
      ⟨fun i hi => (hm i hi).mono (le_trans h2 (le_trans h3 h4)),
       fun i hi => (hf i hi).mono (le_trans h3 h4),
       pairReads_mono h4 hr⟩

private theorem fermMask_safe {n : ℕ} (b : Wire) :
    ∀ {ws : List ℕ} {a : FermVec ws}, Reads n b → FermReads n a →
      Safe n (fermMask b a) (fun m v => FermReads m v)
  | [], .nil, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: _, .cons y r, hb, ha =>
    Safe.bind (maskWord_safe (modVal .ferm w) b y hb ha.1) fun _ h1 _ hf =>
    Safe.bind (fermMask_safe b (hb.mono h1) (fermReads_mono h1 ha.2)) fun _ h2 _ hr =>
    Safe.pure _ fun _ h3 =>
      ⟨fun i hi => (hf i hi).mono (le_trans h2 h3), fermReads_mono h3 hr⟩

private theorem pairMask_sound (env : Environment K) (b : Wire) {v : ℤ}
    (hz : b.eval env = 1 → v = 0) :
    ∀ {ws : List ℕ} {a : PairVec ws}, (∀ w ∈ ws, w ∈ pairWs) → PairRepresents env a v →
       soundJudge env (pairMask b a)
         (fun r => PairRepresents env r (if b.eval env = 1 then (slopeD : ℤ) else v))
  | [], .nil, _, _ => soundJudge.pure _ trivial
  | w :: _, .cons x y r, sub, ha =>
    let hw := sub w (List.mem_cons_self ..)
    soundJudge.bind (maskWord_sound env b (allM w hw) ha.1 hz) fun _ hm =>
    soundJudge.bind (maskWord_sound env b (allF w (List.mem_append_left _ hw)) ha.2.1 hz) fun _ hf =>
    soundJudge.bind (pairMask_sound env b hz
      (fun i hi => sub i (List.mem_cons_of_mem w hi)) ha.2.2) fun _ hr =>
    soundJudge.pure _ ⟨hm, hf, hr⟩

private theorem fermMask_sound (env : Environment K) (b : Wire) {v : ℤ}
    (hz : b.eval env = 1 → v = 0) :
    ∀ {ws : List ℕ} {a : FermVec ws}, (∀ w ∈ ws, w ∈ fermWs) → FermRepresents env a v →
       soundJudge env (fermMask b a)
         (fun r => FermRepresents env r (if b.eval env = 1 then (slopeD : ℤ) else v))
  | [], .nil, _, _ => soundJudge.pure _ trivial
  | w :: _, .cons y r, sub, ha =>
    let hw := sub w (List.mem_cons_self ..)
    soundJudge.bind (maskWord_sound env b (allF w (List.mem_append_right _ hw)) ha.1 hz) fun _ hf =>
    soundJudge.bind (fermMask_sound env b hz
      (fun i hi => sub i (List.mem_cons_of_mem w hi)) ha.2) fun _ hr =>
    soundJudge.pure _ ⟨hf, hr⟩

private theorem pairMask_complete (env : ProverEnvironment K) (b : Wire) {v : ℤ}
    (hz : b.eval env.toEnvironment = 1 → v = 0) :
    ∀ {ws : List ℕ} {a : PairVec ws}, (∀ w ∈ ws, w ∈ pairWs) → PairRepresents env.toEnvironment a v →
       completeJudge env (pairMask b a)
         (fun r => PairRepresents env.toEnvironment r (if b.eval env.toEnvironment = 1 then (slopeD : ℤ) else v))
  | [], .nil, _, _ => completeJudge.pure _ trivial
  | w :: _, .cons x y r, sub, ha =>
    let hw := sub w (List.mem_cons_self ..)
    completeJudge.bind (maskWord_complete env b (allM w hw) ha.1 hz) fun _ hm =>
    completeJudge.bind (maskWord_complete env b (allF w (List.mem_append_left _ hw)) ha.2.1 hz) fun _ hf =>
    completeJudge.bind (pairMask_complete env b hz
      (fun i hi => sub i (List.mem_cons_of_mem w hi)) ha.2.2) fun _ hr =>
    completeJudge.pure _ ⟨hm, hf, hr⟩

private theorem fermMask_complete (env : ProverEnvironment K) (b : Wire) {v : ℤ}
    (hz : b.eval env.toEnvironment = 1 → v = 0) :
    ∀ {ws : List ℕ} {a : FermVec ws}, (∀ w ∈ ws, w ∈ fermWs) → FermRepresents env.toEnvironment a v →
       completeJudge env (fermMask b a)
         (fun r => FermRepresents env.toEnvironment r (if b.eval env.toEnvironment = 1 then (slopeD : ℤ) else v))
  | [], .nil, _, _ => completeJudge.pure _ trivial
  | w :: _, .cons y r, sub, ha =>
    let hw := sub w (List.mem_cons_self ..)
    completeJudge.bind (maskWord_complete env b (allF w (List.mem_append_right _ hw)) ha.1 hz) fun _ hf =>
    completeJudge.bind (fermMask_complete env b hz
      (fun i hi => sub i (List.mem_cons_of_mem w hi)) ha.2) fun _ hr =>
    completeJudge.pure _ ⟨hf, hr⟩

def maskRns (b : Wire) (a : RnsVal) : Circuit K RnsVal := do
  let p ← pairMask b a.pairs
  let f ← fermMask b a.ferms
  return ⟨maskP2 b a.p2, p, f⟩

def maskRnsWidth : ℕ := pairSteps pairWs + fermWs.length

theorem maskRns_cost (b : Wire) (a : RnsVal) :
    CostIs (maskRns b a) ⟨maskRnsWidth, maskRnsWidth⟩ :=
  costIs_eq (CostIs.bind (pairMask_cost b a.pairs) fun _ =>
    CostIs.bind (fermMask_cost b a.ferms) fun _ => CostIs.pure _) rfl

theorem maskRns_elab (b : Wire) (a : RnsVal) :
    ElabSpec (maskRns b a) maskRnsWidth :=
  ElabSpec.eq (ElabSpec.bind (pairMask_elab b a.pairs) fun _ =>
    ElabSpec.bind (fermMask_elab b a.ferms) fun _ => ElabSpec.pure _) rfl

theorem maskRns_checked {aff : Prop} (b : Wire) (a : RnsVal)
    (hb : aff → Affine b) (ha : aff → RnsAffine a) :
    Checked aff (maskRns b a) RnsAffine :=
  Checked.bind (pairMask_checked b hb (fun h => (ha h).2.1)) fun _ hp =>
  Checked.bind (fermMask_checked b hb (fun h => (ha h).2.2)) fun _ hf =>
  Checked.pure _ fun h => ⟨affine_xorWord (ha h).1 (affine_bitScaleWord _ (hb h) _), hp h, hf h⟩

theorem maskRns_safe {n : ℕ} (b : Wire) (a : RnsVal)
    (hb : Reads n b) (ha : RnsReads n a) :
    Safe n (maskRns b a) (fun m v => RnsReads m v) :=
  Safe.bind (pairMask_safe b hb ha.2.1) fun _ h1 _ hp =>
  Safe.bind (fermMask_safe b (hb.mono h1) (fermReads_mono h1 ha.2.2)) fun _ h2 _ hf =>
  Safe.pure _ fun _ h3 =>
    let h := le_trans h1 (le_trans h2 h3)
    ⟨reads_xorWord (fun i hi => (ha.1 i hi).mono h) (reads_bitScaleWord _ (hb.mono h) _),
      pairReads_mono (le_trans h2 h3) hp, fermReads_mono h3 hf⟩

theorem maskRns_sound (env : Environment K) (b : Wire) (a : RnsVal) {v : ℤ}
    (ha : RnsRepresents env a v) (hz : b.eval env = 1 → v = 0) :
    soundJudge env (maskRns b a)
      (fun r => RnsRepresents env r (if b.eval env = 1 then (slopeD : ℤ) else v)) :=
  soundJudge.bind (pairMask_sound env b hz (fun _ h => h) ha.2.1) fun _ hp =>
  soundJudge.bind (fermMask_sound env b hz (fun _ h => h) ha.2.2) fun _ hf =>
  soundJudge.pure _ ⟨maskP2_eq env b ha.1 hz, hp, hf⟩

theorem maskRns_complete (env : ProverEnvironment K) (b : Wire) (a : RnsVal) {v : ℤ}
    (ha : RnsRepresents env.toEnvironment a v) (hz : b.eval env.toEnvironment = 1 → v = 0) :
    completeJudge env (maskRns b a)
      (fun r => RnsRepresents env.toEnvironment r
        (if b.eval env.toEnvironment = 1 then (slopeD : ℤ) else v)) :=
  completeJudge.bind (pairMask_complete env b hz (fun _ h => h) ha.2.1) fun _ hp =>
  completeJudge.bind (fermMask_complete env b hz (fun _ h => h) ha.2.2) fun _ hf =>
  completeJudge.pure _ ⟨maskP2_eq env.toEnvironment b ha.1 hz, hp, hf⟩

theorem maskRns_savings : muxRnsWidth - maskRnsWidth = 522 := by decide

end Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
