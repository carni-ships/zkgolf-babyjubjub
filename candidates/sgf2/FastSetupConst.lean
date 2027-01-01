import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.GF2RnsMod
import Solution.BabyJubJubScalarMulGF2.GF2RnsMul
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.NineRowOffset
import Solution.BabyJubJubScalarMulGF2.ReverseTargets

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2RnsOps GF2RnsMod GF2RnsExtra GF2RnsMul NineRow
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl
private theorem count_add_mk (a₁ c₁ a₂ c₂ : ℕ) :
    (⟨a₁, c₁⟩ : Count) + ⟨a₂, c₂⟩ = ⟨a₁ + a₂, c₁ + c₂⟩ := rfl

private theorem affine_constBit (b : Bool) : Affine (constBit b) := by
  cases b <;> exact affine_const _

private theorem reads_constBit (k : ℕ) (b : Bool) : Reads k (constBit b) := by
  cases b <;> exact Reads.const k _

private theorem constBit_add_val (env : Environment K) (a : Wire) (b : Bool) :
    (a.eval env).val + ((constBit b).eval env).val =
      ((if b then a + 1 else a).eval env).val +
        2 * ((if b then a else (0 : Wire)).eval env).val := by
  cases b <;> rcases f2_cases (a.eval env) with h | h <;>
    simp [constBit, Expression.eval, h] <;> decide

def fermConstS (n : ℕ) (af : Word (n + 2)) (v : ℕ) (s0 : Wire) : Word (n + 1) :=
  Vector.ofFn fun i : Fin (n + 1) =>
    if i.val = 0 then s0 else
      let a := af[i.val]'(by omega)
      if v.testBit i.val then a + 1 else a

def fermConstCy (n : ℕ) (af : Word (n + 2)) (v : ℕ) (cy0 : Wire) : Word (n + 1) :=
  Vector.ofFn fun i : Fin (n + 1) =>
    if i.val = 0 then cy0 else
      let a := af[i.val]'(by omega)
      if v.testBit i.val then a else (0 : Wire)

/-- The Fermat constant-offset CSA: rows `vpop af`, `bit0Word w (1 + af[w])`, and a
    constant word `v`. The second row has literal zero bits above bit 0, so all CSA
    full adders above bit 0 are affine and omitted; only the bit-0 full adder remains. -/
def fermConstCSA (n : ℕ) (af : Word (n + 2)) (v : ℕ) : Circuit K (Word (n + 1) × Word (n + 1)) := do
  let row0 := vpop af
  let (s0, cy0) ← fullAdder (row0[0]'(by omega)) ((1 : Wire) + af[n + 1]'(by omega))
    (constBit (v.testBit 0))
  pure (fermConstS n af v s0, fermConstCy n af v cy0)

def fermConstCSACost : Count := ⟨1, 1⟩
def fermConstCSAElab : ℕ := 1

theorem fermConstCSA_cost (n : ℕ) (af : Word (n + 2)) (v : ℕ) :
    CostIs (fermConstCSA n af v) fermConstCSACost := by
  unfold fermConstCSA fermConstCSACost
  exact costIs_eq (CostIs.bind (fullAdder_cost _ _ _) fun r => CostIs.pure _) rfl

theorem fermConstCSA_elab (n : ℕ) (af : Word (n + 2)) (v : ℕ) :
    ElabSpec (fermConstCSA n af v) fermConstCSAElab := by
  unfold fermConstCSA fermConstCSAElab
  exact ElabSpec.eq (ElabSpec.bind (fullAdder_elab _ _ _) fun r => ElabSpec.pure _) rfl

theorem fermConstCSA_checked {aff : Prop} (n : ℕ) (af : Word (n + 2)) (v : ℕ)
    (haf : aff → GF2Core.AffineW af) :
    Checked aff (fermConstCSA n af v) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  unfold fermConstCSA
  refine Checked.bind (fullAdder_checked _ _ _
    (fun h => by simpa [vpop] using haf h 0 (by omega))
    (fun h => affine_add (affine_const 1) (haf h (n + 1) (by omega)))
    (fun _ => affine_constBit _)) fun r hr => ?_
  refine Checked.pure _ fun h => ?_
  constructor
  · intro i hi
    simp only [fermConstS, Vector.getElem_ofFn]
    split_ifs with h0 hb
    · exact (hr h).1
    · exact affine_add (by simpa [vpop] using haf h i (by omega)) (affine_const 1)
    · exact by simpa [vpop] using haf h i (by omega)
  · intro i hi
    simp only [fermConstCy, Vector.getElem_ofFn]
    split_ifs with h0 hb
    · exact (hr h).2
    · exact by simpa [vpop] using haf h i (by omega)
    · exact affine_const 0

theorem fermConstCSA_safe {k : ℕ} (n : ℕ) (af : Word (n + 2)) (v : ℕ)
    (haf : ReadsW k af) :
    Safe k (fermConstCSA n af v) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  unfold fermConstCSA
  refine Safe.bind (fullAdder_safe _ _ _
    (by simpa [vpop] using haf 0 (by omega))
    (Reads.add (Reads.const k 1) (haf (n + 1) (by omega)))
    (reads_constBit k (v.testBit 0))) fun _ h1 r hr => ?_
  refine Safe.pure _ fun m hm => ?_
  constructor
  · intro i hi
    simp only [fermConstS, Vector.getElem_ofFn]
    split_ifs with h0 hb
    · exact hr.1.mono hm
    · have h := (by simpa [vpop] using haf i (by omega) : Reads k (af[i]'(by omega))).mono (le_trans h1 hm)
      exact h.add (Reads.const m 1)
    · have h := (by simpa [vpop] using haf i (by omega) : Reads k (af[i]'(by omega))).mono (le_trans h1 hm)
      exact h
  · intro i hi
    simp only [fermConstCy, Vector.getElem_ofFn]
    split_ifs with h0 hb
    · exact hr.2.mono hm
    · have h := (by simpa [vpop] using haf i (by omega) : Reads k (af[i]'(by omega))).mono (le_trans h1 hm)
      exact h
    · exact Reads.const m 0

private theorem sum_fermConstCSA (env : Environment K) (n : ℕ) (af : Word (n + 2))
    (v : ℕ) (s0 cy0 : Wire)
    (hr : ((af[0]'(by omega)).eval env).val +
        (((1 : Wire) + af[n + 1]'(by omega)).eval env).val +
        ((constBit (v.testBit 0)).eval env).val =
      (s0.eval env).val + 2 * (cy0.eval env).val) :
    wordVal env (fermConstS n af v s0) + 2 * wordVal env (fermConstCy n af v cy0) =
      wordVal env (vpop af) +
      wordVal env (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) +
      wordVal env (constWord (n + 1) v) := by
  simp only [wordVal_eq_sum_fin]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi0 : i.val = 0
  · have hi0' : i = 0 := Fin.ext hi0
    subst hi0'
    simp only [fermConstS, fermConstCy, Vector.getElem_ofFn, vpop, Vector.getElem_pop',
      bit0Word, bitScaleWord, constWord, Fin.val_zero, ↓reduceIte, pow_zero, mul_one,
      Nat.testBit_one_zero]
    omega
  · have hi0' : i ≠ 0 := fun h => hi0 (by simp [h])
    have ht : (1 : ℕ).testBit i.val = false := by
      cases h : (1 : ℕ).testBit i.val
      · rfl
      · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h) hi0
    simp only [fermConstS, fermConstCy, Vector.getElem_ofFn, vpop, Vector.getElem_pop',
      bit0Word, bitScaleWord, constWord, hi0, ht, ↓reduceIte]
    have hb := constBit_add_val env (af[i.val]'(by omega)) (v.testBit i.val)
    have hb' : ((af[i.val]'(by omega)).eval env).val +
        ((constBit (v.testBit i.val)).eval env).val =
        ((if v.testBit i.val then af[i.val]'(by omega) + 1
          else af[i.val]'(by omega)).eval env).val +
        2 * ((if v.testBit i.val then af[i.val]'(by omega)
          else (0 : Wire)).eval env).val := hb
    calc
      ((if v.testBit i.val then af[i.val]'(by omega) + 1
          else af[i.val]'(by omega)).eval env).val * 2 ^ i.val +
          2 * (((if v.testBit i.val then af[i.val]'(by omega)
            else (0 : Wire)).eval env).val * 2 ^ i.val)
          = (((if v.testBit i.val then af[i.val]'(by omega) + 1
              else af[i.val]'(by omega)).eval env).val +
              2 * ((if v.testBit i.val then af[i.val]'(by omega)
                else (0 : Wire)).eval env).val) * 2 ^ i.val := by ring
      _ = (((af[i.val]'(by omega)).eval env).val +
              ((constBit (v.testBit i.val)).eval env).val) * 2 ^ i.val := by rw [← hb']
      _ = ((af[i.val]'(by omega)).eval env).val * 2 ^ i.val + 0 * 2 ^ i.val +
              ((constBit (v.testBit i.val)).eval env).val * 2 ^ i.val := by ring

theorem fermConstCSA_sound (env : Environment K) (n : ℕ) (af : Word (n + 2)) (v : ℕ) :
    soundJudge env (fermConstCSA n af v) (fun r =>
      (wordVal env r.1 : ℤ) + 2 * (wordVal env r.2 : ℤ) =
        (wordVal env (vpop af) : ℤ) +
        (wordVal env (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ) +
        (wordVal env (constWord (n + 1) v) : ℤ)) := by
  unfold fermConstCSA
  refine soundJudge.bind (fullAdder_sound env _ _ _) fun r hr => ?_
  refine soundJudge.pure _ ?_
  exact_mod_cast sum_fermConstCSA env n af v r.1 r.2 (by simpa [vpop] using hr)

theorem fermConstCSA_complete (env : ProverEnvironment K) (n : ℕ) (af : Word (n + 2)) (v : ℕ) :
    completeJudge env (fermConstCSA n af v) (fun r =>
      (wordVal env.toEnvironment r.1 : ℤ) + 2 * (wordVal env.toEnvironment r.2 : ℤ) =
        (wordVal env.toEnvironment (vpop af) : ℤ) +
        (wordVal env.toEnvironment (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ) +
        (wordVal env.toEnvironment (constWord (n + 1) v) : ℤ)) := by
  unfold fermConstCSA
  refine completeJudge.bind (fullAdder_complete env _ _ _) fun r hr => ?_
  refine completeJudge.pure _ ?_
  exact_mod_cast sum_fermConstCSA env.toEnvironment n af v r.1 r.2 (by simpa [vpop] using hr)

/-- Add the constant `v` to a Fermat residue using the zero-gate high-bit CSA. -/
def evalFermConstOffset : (w : ℕ) → Word (w + 1) → ℕ → Circuit K (Word (w + 1))
  | 0, _, _ => pure (zeroWord 1)
  | n + 1, af, v => do
      let (s, cy) ← fermConstCSA n af v
      let (sum, cout) ← rippleAddCin s (negRotl1 cy) 0
      pure (sum.push cout)

def evalFermConstOffsetCost (w : ℕ) : Count := ⟨w + 1, w + 1⟩
def evalFermConstOffsetElab (w : ℕ) : ℕ := w + 1

theorem evalFermConstOffset_cost (w : ℕ) (hw : 1 ≤ w) (af : Word (w + 1)) (v : ℕ) :
    CostIs (evalFermConstOffset w af v) (evalFermConstOffsetCost w) := by
  cases w with
  | zero => omega
  | succ n =>
    unfold evalFermConstOffset evalFermConstOffsetCost
    refine costIs_eq (CostIs.bind (fermConstCSA_cost n af v) fun r =>
      CostIs.bind (rippleAddCin_cost r.1 (negRotl1 r.2) 0) fun q => CostIs.pure _) ?_
    change (⟨1, 1⟩ : Count) + (⟨n + 1, n + 1⟩ + ⟨0, 0⟩) = ⟨n + 1 + 1, n + 1 + 1⟩
    simp only [count_add_mk, count_add_zero]
    congr 1 <;> omega

theorem evalFermConstOffset_elab (w : ℕ) (hw : 1 ≤ w) (af : Word (w + 1)) (v : ℕ) :
    ElabSpec (evalFermConstOffset w af v) (evalFermConstOffsetElab w) := by
  cases w with
  | zero => omega
  | succ n =>
    unfold evalFermConstOffset evalFermConstOffsetElab
    refine (ElabSpec.bind (fermConstCSA_elab n af v) fun r =>
      ElabSpec.bind (rippleAddCin_elab r.1 (negRotl1 r.2) 0) fun q => ElabSpec.pure _).eq ?_
    simp only [fermConstCSAElab]
    omega

theorem evalFermConstOffset_checked {aff : Prop} (w : ℕ) (hw : 1 ≤ w)
    (af : Word (w + 1)) (v : ℕ) (haf : aff → GF2Core.AffineW af) :
    Checked aff (evalFermConstOffset w af v) (fun out => GF2Core.AffineW out) := by
  cases w with
  | zero => omega
  | succ n =>
    unfold evalFermConstOffset
    refine Checked.bind (fermConstCSA_checked n af v haf) fun r hr => ?_
    refine Checked.bind (rippleAddCin_checked r.1 (negRotl1 r.2) 0
      (fun h => (hr h).1) (fun h => affine_negRotl1 (hr h).2) (fun _ => affine_const 0)) fun q hq => ?_
    refine Checked.pure _ fun h => ?_
    intro i hi
    by_cases hlt : i < n + 1
    · simpa [Vector.getElem_push_lt hlt] using (hq h).1 i hlt
    · have heq : i = n + 1 := by omega
      subst heq
      simpa [Vector.getElem_push_eq] using (hq h).2

theorem evalFermConstOffset_safe {k : ℕ} (w : ℕ) (hw : 1 ≤ w)
    (af : Word (w + 1)) (v : ℕ) (haf : ReadsW k af) :
    Safe k (evalFermConstOffset w af v) (fun m out => ReadsW m out) := by
  cases w with
  | zero => omega
  | succ n =>
    unfold evalFermConstOffset
    refine Safe.bind (fermConstCSA_safe n af v haf) fun _ h1 r hr => ?_
    refine Safe.bind (rippleAddCin_safe r.1 (negRotl1 r.2) 0 hr.1 (reads_negRotl1 hr.2)
      (Reads.const _ 0)) fun _ h2 q hq => ?_
    refine Safe.pure _ fun _ hm => ?_
    intro i hi
    by_cases hlt : i < n + 1
    · simpa [Vector.getElem_push_lt hlt] using (hq.1 i hlt).mono hm
    · have heq : i = n + 1 := by omega
      subst heq
      simpa [Vector.getElem_push_eq] using hq.2.mono hm

private theorem nat_mod_cast_modEq (a m : ℕ) :
    ((a % m : ℕ) : ℤ) ≡ (a : ℤ) [ZMOD (m : ℤ)] := by
  rw [Int.ModEq, Int.natCast_mod]
  exact Int.emod_emod (a : ℤ) (m : ℤ)

private theorem vpop_add_bit0_mod (env : Environment K) (n : ℕ) (af : Word (n + 2)) :
    ((wordVal env (vpop af) : ℤ) +
      (wordVal env (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ)) ≡
      (wordVal env af : ℤ) + 1 [ZMOD (modVal .ferm (n + 1) : ℤ)] := by
  have h0 : wordVal env (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) =
      (((1 : Wire) + af[n + 1]'(by omega)).eval env).val :=
    wordVal_bit0Word env (by omega) _
  have h1 : ((((1 : Wire) + af[n + 1]'(by omega)).eval env).val : ℤ) =
      1 - (((af[n + 1]'(by omega)).eval env).val : ℤ) := by
    have h := f2_not_val ((af[n + 1]'(by omega)).eval env)
    have hle : ((af[n + 1]'(by omega)).eval env).val ≤ 1 := Nat.le_of_lt_succ (f2_val_lt _)
    simp only [Expression.eval]
    omega
  rw [h0, h1]
  have hpop : wordVal env af = wordVal env (vpop af) + 2 ^ (n + 1) * ((af[n + 1]'(by omega)).eval env).val := by
    simpa [vpop] using wordVal_pop env af
  rw [hpop]
  push_cast
  have h2w : (2 ^ (n + 1) : ℤ) ≡ -1 [ZMOD (modVal .ferm (n + 1) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    simp only [modVal]; push_cast; ring
  have hterm : ((2 ^ (n + 1) : ℤ) * (((af[n + 1]'(by omega)).eval env).val : ℤ)) ≡
      -(((af[n + 1]'(by omega)).eval env).val : ℤ) [ZMOD (modVal .ferm (n + 1) : ℤ)] := by
    simpa using h2w.mul_right (((af[n + 1]'(by omega)).eval env).val : ℤ)
  have hsum := ((Int.ModEq.refl (wordVal env (vpop af) : ℤ)).add hterm).add_right 1
  exact (by convert hsum.symm using 1; ring)

theorem evalFermConstOffset_sound (env : Environment K) (w : ℕ) (hw : 1 ≤ w)
    (af : Word (w + 1)) (v : ℕ) (hv : v < 2 ^ w) :
    soundJudge env (evalFermConstOffset w af v) (fun out =>
      (wordVal env out : ℤ) ≡ (wordVal env af : ℤ) + (v : ℤ) + 2 [ZMOD (modVal .ferm w : ℤ)]) := by
  cases w with
  | zero => omega
  | succ n =>
    unfold evalFermConstOffset
    refine soundJudge.bind (fermConstCSA_sound env n af v) fun r hr => ?_
    refine soundJudge.bind (rippleAddCin_sound env r.1 (negRotl1 r.2) 0) fun q hq => ?_
    refine soundJudge.pure _ ?_
    have hsum : (wordVal env (q.1.push q.2) : ℤ) =
        (wordVal env r.1 : ℤ) + (wordVal env (negRotl1 r.2) : ℤ) := by
      rw [wordVal_push]
      simp only [Expression.eval, ZMod.val_zero, add_zero] at hq
      exact_mod_cast hq.symm
    rw [hsum]
    have hrot := wordVal_carryShift_mod .ferm env (by omega : 1 ≤ n + 1) r.2
    simp only [carryShift, csaBias, Nat.cast_one] at hrot
    have hrow := vpop_add_bit0_mod env n af
    have hcv : (wordVal env (constWord (n + 1) v) : ℤ) = (v : ℤ) := by
      rw [wordVal_constWord, Nat.mod_eq_of_lt hv]
    have h1 : ((wordVal env r.1 : ℤ) + (wordVal env (negRotl1 r.2) : ℤ)) ≡
        (wordVal env r.1 : ℤ) + (2 * (wordVal env r.2 : ℤ) + 1) [ZMOD (modVal .ferm (n + 1) : ℤ)] :=
      hrot.add_left _
    have h2 : (wordVal env r.1 : ℤ) + 2 * (wordVal env r.2 : ℤ) =
        (wordVal env (vpop af) : ℤ) +
        (wordVal env (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ) +
        (wordVal env (constWord (n + 1) v) : ℤ) := hr
    have h2' : (wordVal env r.1 : ℤ) + (2 * (wordVal env r.2 : ℤ) + 1) =
        (wordVal env (vpop af) : ℤ) +
        (wordVal env (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ) +
        (v : ℤ) + 1 := by
      calc
        (wordVal env r.1 : ℤ) + (2 * (wordVal env r.2 : ℤ) + 1)
            = ((wordVal env r.1 : ℤ) + 2 * (wordVal env r.2 : ℤ)) + 1 := by ring
        _ = ((wordVal env (vpop af) : ℤ) +
              (wordVal env (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ) +
              (wordVal env (constWord (n + 1) v) : ℤ)) + 1 := by rw [h2]
        _ = (wordVal env (vpop af) : ℤ) +
              (wordVal env (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ) +
              (v : ℤ) + 1 := by rw [hcv]
    have h3 : ((wordVal env r.1 : ℤ) + (wordVal env (negRotl1 r.2) : ℤ)) ≡
        (wordVal env af : ℤ) + (v : ℤ) + 2 [ZMOD (modVal .ferm (n + 1) : ℤ)] := by
      refine h1.trans ?_
      rw [h2']
      have hh := hrow.add_right ((v : ℤ) + 1)
      have hL : ((wordVal env (vpop af) : ℤ) +
          (wordVal env (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ)) + ((v : ℤ) + 1) =
          (wordVal env (vpop af) : ℤ) +
          (wordVal env (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ) + (v : ℤ) + 1 := by ring
      have hR : (wordVal env af : ℤ) + 1 + ((v : ℤ) + 1) = (wordVal env af : ℤ) + (v : ℤ) + 2 := by ring
      rw [hL, hR] at hh
      exact hh
    exact h3

theorem evalFermConstOffset_complete (env : ProverEnvironment K) (w : ℕ) (hw : 1 ≤ w)
    (af : Word (w + 1)) (v : ℕ) (hv : v < 2 ^ w) :
    completeJudge env (evalFermConstOffset w af v) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡
        (wordVal env.toEnvironment af : ℤ) + (v : ℤ) + 2 [ZMOD (modVal .ferm w : ℤ)]) := by
  cases w with
  | zero => omega
  | succ n =>
    unfold evalFermConstOffset
    refine completeJudge.bind (fermConstCSA_complete env n af v) fun r hr => ?_
    refine completeJudge.bind (rippleAddCin_complete env r.1 (negRotl1 r.2) 0) fun q hq => ?_
    refine completeJudge.pure _ ?_
    let e := env.toEnvironment
    have hsum : (wordVal e (q.1.push q.2) : ℤ) =
        (wordVal e r.1 : ℤ) + (wordVal e (negRotl1 r.2) : ℤ) := by
      rw [wordVal_push]
      simp only [Expression.eval, ZMod.val_zero, add_zero] at hq
      exact_mod_cast hq.symm
    rw [hsum]
    have hrot := wordVal_carryShift_mod .ferm e (by omega : 1 ≤ n + 1) r.2
    simp only [carryShift, csaBias, Nat.cast_one] at hrot
    have hrow := vpop_add_bit0_mod e n af
    have hcv : (wordVal e (constWord (n + 1) v) : ℤ) = (v : ℤ) := by
      rw [wordVal_constWord, Nat.mod_eq_of_lt hv]
    have h1 : ((wordVal e r.1 : ℤ) + (wordVal e (negRotl1 r.2) : ℤ)) ≡
        (wordVal e r.1 : ℤ) + (2 * (wordVal e r.2 : ℤ) + 1) [ZMOD (modVal .ferm (n + 1) : ℤ)] :=
      hrot.add_left _
    have h2 : (wordVal e r.1 : ℤ) + 2 * (wordVal e r.2 : ℤ) =
        (wordVal e (vpop af) : ℤ) +
        (wordVal e (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ) +
        (wordVal e (constWord (n + 1) v) : ℤ) := hr
    have h2' : (wordVal e r.1 : ℤ) + (2 * (wordVal e r.2 : ℤ) + 1) =
        (wordVal e (vpop af) : ℤ) +
        (wordVal e (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ) +
        (v : ℤ) + 1 := by
      calc
        (wordVal e r.1 : ℤ) + (2 * (wordVal e r.2 : ℤ) + 1)
            = ((wordVal e r.1 : ℤ) + 2 * (wordVal e r.2 : ℤ)) + 1 := by ring
        _ = ((wordVal e (vpop af) : ℤ) +
              (wordVal e (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ) +
              (wordVal e (constWord (n + 1) v) : ℤ)) + 1 := by rw [h2]
        _ = (wordVal e (vpop af) : ℤ) +
              (wordVal e (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ) +
              (v : ℤ) + 1 := by rw [hcv]
    have h3 : ((wordVal e r.1 : ℤ) + (wordVal e (negRotl1 r.2) : ℤ)) ≡
        (wordVal e af : ℤ) + (v : ℤ) + 2 [ZMOD (modVal .ferm (n + 1) : ℤ)] := by
      refine h1.trans ?_
      rw [h2']
      have hh := hrow.add_right ((v : ℤ) + 1)
      have hL : ((wordVal env (vpop af) : ℤ) +
          (wordVal env (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ)) + ((v : ℤ) + 1) =
          (wordVal env (vpop af) : ℤ) +
          (wordVal env (bit0Word (n + 1) ((1 : Wire) + af[n + 1]'(by omega))) : ℤ) + (v : ℤ) + 1 := by ring
      have hR : (wordVal env af : ℤ) + 1 + ((v : ℤ) + 1) = (wordVal env af : ℤ) + (v : ℤ) + 2 := by ring
      rw [hL, hR] at hh
      exact hh
    exact h3

/-- Add the fixed power-of-two offset with `addConstCin`, omitting the affine bit-0 gate. -/
def evalPow2ConstOffset (a : Word pow2W) : Circuit K (Word pow2W) := do
  let (sum, _) ← addConstCin a (offset % 2 ^ pow2W) false
  pure sum

theorem evalPow2ConstOffset_cost (a : Word pow2W) :
    CostIs (evalPow2ConstOffset a) ⟨pow2W - 1, pow2W - 1⟩ := by
  unfold evalPow2ConstOffset
  exact costIs_eq (CostIs.bind (addConstCin_cost a _ false) fun r => CostIs.pure _) rfl

theorem evalPow2ConstOffset_elab (a : Word pow2W) :
    ElabSpec (evalPow2ConstOffset a) (pow2W - 1) := by
  unfold evalPow2ConstOffset
  exact ElabSpec.eq (ElabSpec.bind (addConstCin_elab a _ false) fun r => ElabSpec.pure _) rfl

theorem evalPow2ConstOffset_checked {aff : Prop} (a : Word pow2W)
    (ha : aff → GF2Core.AffineW a) :
    Checked aff (evalPow2ConstOffset a) (fun out => GF2Core.AffineW out) := by
  unfold evalPow2ConstOffset
  exact Checked.bind (addConstCin_checked a _ false ha) fun r hr => Checked.pure _ fun h => (hr h).1

theorem evalPow2ConstOffset_safe {k : ℕ} (a : Word pow2W) (ha : ReadsW k a) :
    Safe k (evalPow2ConstOffset a) (fun m out => ReadsW m out) := by
  unfold evalPow2ConstOffset
  exact Safe.bind (addConstCin_safe a _ false ha) fun _ _ r hr =>
    Safe.pure _ fun m hm => fun i hi => (hr.1 i hi).mono hm

private theorem pow2_const_mod (env : Environment K) :
    (wordVal env (constWord pow2W (offset % 2 ^ pow2W)) : ℤ) ≡ (offset : ℤ)
      [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  rw [wordVal_constWord, Nat.mod_mod]
  have h := nat_mod_cast_modEq offset (2 ^ pow2W)
  simpa only [modVal] using h

theorem evalPow2ConstOffset_sound (env : Environment K) (a : Word pow2W) :
    soundJudge env (evalPow2ConstOffset a) (fun out =>
      (wordVal env out : ℤ) ≡ (wordVal env a : ℤ) + (offset : ℤ)
        [ZMOD (modVal .pow2 pow2W : ℤ)]) := by
  unfold evalPow2ConstOffset
  refine soundJudge.bind (addConstCin_sound env a (offset % 2 ^ pow2W) false) fun r hr => ?_
  refine soundJudge.pure _ ?_
  have hr' : (wordVal env a : ℤ) + (wordVal env (constWord pow2W (offset % 2 ^ pow2W)) : ℤ) =
      (wordVal env r.1 : ℤ) + (2 ^ pow2W : ℤ) * (r.2.eval env).val := by
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hr
    exact_mod_cast hr
  have h1 : (wordVal env r.1 : ℤ) ≡
      (wordVal env a : ℤ) + (wordVal env (constWord pow2W (offset % 2 ^ pow2W)) : ℤ)
        [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(r.2.eval env).val, ?_⟩
    simp only [modVal]
    push_cast at hr' ⊢
    linarith
  exact h1.trans ((Int.ModEq.refl (wordVal env a : ℤ)).add (pow2_const_mod env))

theorem evalPow2ConstOffset_complete (env : ProverEnvironment K) (a : Word pow2W) :
    completeJudge env (evalPow2ConstOffset a) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) + (offset : ℤ)
        [ZMOD (modVal .pow2 pow2W : ℤ)]) := by
  unfold evalPow2ConstOffset
  refine completeJudge.bind (addConstCin_complete env a (offset % 2 ^ pow2W) false) fun r hr => ?_
  refine completeJudge.pure _ ?_
  let e := env.toEnvironment
  have hr' : (wordVal e a : ℤ) + (wordVal e (constWord pow2W (offset % 2 ^ pow2W)) : ℤ) =
      (wordVal e r.1 : ℤ) + (2 ^ pow2W : ℤ) * (r.2.eval e).val := by
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hr
    exact_mod_cast hr
  have h1 : (wordVal e r.1 : ℤ) ≡
      (wordVal e a : ℤ) + (wordVal e (constWord pow2W (offset % 2 ^ pow2W)) : ℤ)
        [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(r.2.eval e).val, ?_⟩
    simp only [modVal]
    push_cast at hr' ⊢
    linarith
  exact h1.trans ((Int.ModEq.refl (wordVal e a : ℤ)).add (pow2_const_mod e))

end GF2BatchTileTree
