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
import Solution.BabyJubJubScalarMulGF2.ColumnInterface
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.SquareCost
import Solution.BabyJubJubScalarMulGF2.TangentSquareBridge
import Solution.BabyJubJubScalarMulGF2.TangentSquareSkip
import Solution.BabyJubJubScalarMulGF2.TangentSquareWindowNZ

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

def integratedSquareNZ (a d e f k : RnsVal) (x : Word 33) (kw : Word 35) : Circuit K Unit := do
  retainedSquare a d e f k
  let _ ← squareWindowNZ1 x.toList kw.toList 33
  pure ()

private theorem seqCostNZ {α : Type} (c : Circuit K Unit) (d : Circuit K α) (cc cd : Count)
    (hc : CostIs c cc) (hd : CostIs d cd) :
    CostIs (do c; let _ ← d; pure ()) (cc + cd) := by
  refine costIs_eq (CostIs.bind hc fun _ => CostIs.bind hd fun _ => CostIs.pure ()) ?_
  cases cc; cases cd; rfl

private theorem seqElabNZ {α : Type} (c : Circuit K Unit) (d : Circuit K α) (cc cd : ℕ)
    (hc : ElabSpec c cc) (hd : ElabSpec d cd) :
    ElabSpec (do c; let _ ← d; pure ()) (cc + cd) := by
  exact ElabSpec.eq (ElabSpec.bind hc fun _ => ElabSpec.bind hd fun _ => ElabSpec.pure ()) (by omega)

private theorem seqCheckedNZ {α : Type} {aff : Prop} (c : Circuit K Unit) (d : Circuit K α)
    (hc : Checked aff c (fun _ => True)) (hd : Checked aff d (fun _ => True)) :
    Checked aff (do c; let _ ← d; pure ()) (fun _ => True) := by
  exact Checked.bind hc fun _ _ => Checked.bind hd fun _ _ => Checked.pure () (fun _ => trivial)

private theorem seqSafeNZ {α : Type} {n : ℕ} (c : Circuit K Unit) (d : Circuit K α)
    (hc : Safe n c (fun _ _ => True)) (hd : ∀ m, n ≤ m → Safe m d (fun _ _ => True)) :
    Safe n (do c; let _ ← d; pure ()) (fun _ _ => True) := by
  exact Safe.bind hc fun m hm _ _ => Safe.bind (hd m hm) fun _ _ _ _ => Safe.pure () (fun _ _ => trivial)

private theorem list_of_wordNZ {n : ℕ} (P : Wire → Prop) (v : Word n) (hv : ∀ i : Fin n, P v[i]) : ∀ x ∈ v.toList, P x := by
  intro x hx
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  have hin : i < n := by simpa using hi
  rw [← he, Vector.getElem_toList]
  exact hv ⟨i, hin⟩

private theorem affine_listNZ {n : ℕ} (v : Word n) (hv : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW v) : AffineList v.toList := by
  apply list_of_wordNZ
  intro i
  exact hv i.val i.isLt

private theorem reads_listNZ {m n : ℕ} (v : Word n) (hv : ReadsW m v) : ReadsList m v.toList := by
  apply list_of_wordNZ
  intro i
  exact hv i.val i.isLt

def wordSquareNZCost : Count := retainedSquareCost + squareWindowNZ1CostConst
def wordSquareNZElab : ℕ := retainedSquareElab + squareWindowNZ1ElabConst

theorem integratedSquareNZ_cost (a d e f k : RnsVal) (x : Word 33) (kw : Word 35) :
    CostIs (integratedSquareNZ a d e f k x kw) wordSquareNZCost := by
  unfold integratedSquareNZ wordSquareNZCost
  exact seqCostNZ _ _ _ _ (retainedSquare_cost a d e f k) (squareWindowNZ1_cost_const x kw)

theorem integratedSquareNZ_elab (a d e f k : RnsVal) (x : Word 33) (kw : Word 35) :
    ElabSpec (integratedSquareNZ a d e f k x kw) wordSquareNZElab := by
  unfold integratedSquareNZ wordSquareNZElab
  exact seqElabNZ _ _ _ _ (retainedSquare_elab a d e f k) (squareWindowNZ1_elab_eq x kw)

theorem integratedSquareNZ_checked {aff : Prop} (a d e f k : RnsVal) (x : Word 33) (kw : Word 35)
    (ha : aff → RnsAffine a) (hd : aff → RnsAffine d) (he : aff → RnsAffine e)
    (hf : aff → RnsAffine f) (hk : aff → RnsAffine k)
    (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x)
    (hkw : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW kw) :
    Checked aff (integratedSquareNZ a d e f k x kw) (fun _ => True) := by
  unfold integratedSquareNZ
  apply seqCheckedNZ _ _ (retainedSquare_checked a d e f k ha hd he hf hk)
  exact Checked.weaken (squareWindowNZ1_checked x.toList kw.toList 33
    (fun h => affine_listNZ x (hx h)) (fun h => affine_listNZ kw (hkw h))) (fun _ _ => trivial)

theorem integratedSquareNZ_safe {n : ℕ} (a d e f k : RnsVal) (x : Word 33) (kw : Word 35)
    (ha : RnsReads n a) (hd : RnsReads n d) (he : RnsReads n e)
    (hf : RnsReads n f) (hk : RnsReads n k)
    (hx : ReadsW n x) (hkw : ReadsW n kw) :
    Safe n (integratedSquareNZ a d e f k x kw) (fun _ _ => True) := by
  unfold integratedSquareNZ
  apply seqSafeNZ _ _ (retainedSquare_safe a d e f k ha hd he hf hk)
  intro m hm
  exact Safe.weaken (squareWindowNZ1_safe x.toList kw.toList 33
    (reads_listNZ x (fun i hi => (hx i hi).mono hm))
    (reads_listNZ kw (fun i hi => (hkw i hi).mono hm))) (fun _ _ _ => trivial)

theorem integratedSquareNZ_sound_skip (env : Environment K)
    (a d e f k : RnsVal) (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 35)
    (u v w : ℤ) (hu : 0 ≤ u ∧ u < certT) (hv : 0 ≤ v ∧ v < certT) (hw : 0 ≤ w ∧ w < certT)
    (ha : RnsRepresentsSkip 31 env a (wordVal env (xlo ++ xhi)))
    (hd : RnsRepresentsSkip 31 env d u) (he : RnsRepresentsSkip 31 env e v) (hf : RnsRepresentsSkip 31 env f w)
    (hk : RnsRepresentsSkip 31 env k (wordVal env (klo ++ khi))) :
    soundJudge env (integratedSquareNZ a d e f k xhi khi)
      (fun _ => squareResidual env (xlo ++ xhi) (klo ++ khi) u v w = 0) := by
  unfold integratedSquareNZ
  refine soundJudge.bind (retainedSquare_sound_skip env a d e f k _ u v w _ ha hd he hf hk) fun _ hdv => ?_
  have hdv' : squareRetainedModulus ∣ squareResidual env (xlo ++ xhi) (klo ++ khi) u v w := by
    have hq : (q : ℤ) = certQ := by rfl
    convert hdv using 1 <;> dsimp only [squareResidual] <;> rw [← hq] <;> ring
  refine soundJudge.bind (squareWindowNZ1_sound_concrete env xlo xhi klo khi u v w hu hv hw hdv') fun _ hz => ?_
  exact soundJudge.pure () hz

theorem integratedSquareNZ_complete_skip (env : ProverEnvironment K)
    (a d e f k : RnsVal) (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 35)
    (u v w : ℤ) (hu : 0 ≤ u ∧ u < certT) (hv : 0 ≤ v ∧ v < certT) (hw : 0 ≤ w ∧ w < certT)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a (wordVal env.toEnvironment (xlo ++ xhi)))
    (hd : RnsRepresentsSkip 31 env.toEnvironment d u)
    (he : RnsRepresentsSkip 31 env.toEnvironment e v)
    (hf : RnsRepresentsSkip 31 env.toEnvironment f w)
    (hk : RnsRepresentsSkip 31 env.toEnvironment k (wordVal env.toEnvironment (klo ++ khi)))
    (hz : squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ khi) u v w = 0) :
    completeJudge env (integratedSquareNZ a d e f k xhi khi) (fun _ => True) := by
  unfold integratedSquareNZ
  have hz' : (wordVal env.toEnvironment (xlo ++ xhi) : ℤ) * wordVal env.toEnvironment (xlo ++ xhi) - (u+v+w) - (q : ℤ) * wordVal env.toEnvironment (klo ++ khi) + 4 * (q : ℤ) = 0 := by
    have hq : (q : ℤ) = certQ := by rfl
    dsimp only [squareResidual] at hz
    rw [← hq] at hz
    linarith
  refine completeJudge.bind (retainedSquare_complete_skip env a d e f k _ u v w _ ha hd he hf hk hz') fun _ _ => ?_
  refine completeJudge.bind (squareWindowNZ1_complete_concrete env xlo xhi klo khi u v w hu hv hw hz) fun _ _ => ?_
  exact completeJudge.pure () trivial

def wordSquareNZ (a d e f k : RnsVal) (x : Word 254) (kw : Word 255) : Circuit K Unit :=
  integratedSquareNZ a d e f k (squareXHigh x) (squareKHigh kw)

theorem wordSquareNZ_cost (a d e f k : RnsVal) (x : Word 254) (kw : Word 255) :
    CostIs (wordSquareNZ a d e f k x kw) wordSquareNZCost :=
  integratedSquareNZ_cost a d e f k (squareXHigh x) (squareKHigh kw)

theorem wordSquareNZ_elab (a d e f k : RnsVal) (x : Word 254) (kw : Word 255) :
    ElabSpec (wordSquareNZ a d e f k x kw) wordSquareNZElab :=
  integratedSquareNZ_elab a d e f k (squareXHigh x) (squareKHigh kw)

theorem wordSquareNZ_checked {aff : Prop} (a d e f k : RnsVal) (x : Word 254) (kw : Word 255)
    (ha : aff → RnsAffine a) (hd : aff → RnsAffine d) (he : aff → RnsAffine e)
    (hf : aff → RnsAffine f) (hk : aff → RnsAffine k)
    (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x)
    (hkw : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW kw) :
    Checked aff (wordSquareNZ a d e f k x kw) (fun _ => True) :=
  integratedSquareNZ_checked a d e f k (squareXHigh x) (squareKHigh kw) ha hd he hf hk
    (fun h => affine_sliceWord 221 33 (hx h))
    (fun h => affine_sliceWord 221 35 (hkw h))

theorem wordSquareNZ_safe {n : ℕ} (a d e f k : RnsVal) (x : Word 254) (kw : Word 255)
    (ha : RnsReads n a) (hd : RnsReads n d) (he : RnsReads n e)
    (hf : RnsReads n f) (hk : RnsReads n k)
    (hx : ReadsW n x) (hkw : ReadsW n kw) :
    Safe n (wordSquareNZ a d e f k x kw) (fun _ _ => True) :=
  integratedSquareNZ_safe a d e f k (squareXHigh x) (squareKHigh kw) ha hd he hf hk
    (reads_sliceWord 221 33 hx) (reads_sliceWord 221 35 hkw)

private theorem word254_bound_nz (env : Environment K) (x : Word 254) :
    0 ≤ (wordVal env x : ℤ) ∧ (wordVal env x : ℤ) < certT := by
  constructor
  · exact Nat.cast_nonneg _
  · have h := wordVal_lt env x
    change (wordVal env x : ℤ) < (2 : ℤ)^254
    exact_mod_cast h

theorem wordSquareNZ_sound_skip (env : Environment K)
    (a d e f k : RnsVal) (x u v w : Word 254) (kw : Word 255)
    (ha : RnsRepresentsSkip 31 env a (wordVal env x))
    (hd : RnsRepresentsSkip 31 env d (wordVal env u))
    (he : RnsRepresentsSkip 31 env e (wordVal env v))
    (hf : RnsRepresentsSkip 31 env f (wordVal env w))
    (hk : RnsRepresentsSkip 31 env k (wordVal env kw)) :
    soundJudge env (wordSquareNZ a d e f k x kw)
      (fun _ => (wordVal env x : ℤ) * wordVal env x -
        (wordVal env u + (wordVal env v + wordVal env w) : ℤ) -
        (q : ℤ) * wordVal env kw + 4 * (q : ℤ) = 0) := by
  have ha' : RnsRepresentsSkip 31 env a (wordVal env (squareXLow x ++ squareXHigh x)) := by
    simpa only [squareX_split] using ha
  have hk' : RnsRepresentsSkip 31 env k (wordVal env (squareKLow kw ++ squareKHigh kw)) := by
    simpa only [squareK_val] using hk
  have hs := integratedSquareNZ_sound_skip env a d e f k (squareXLow x) (squareXHigh x)
    (squareKLow kw) (squareKHigh kw) (wordVal env u) (wordVal env v) (wordVal env w)
    (word254_bound_nz env u) (word254_bound_nz env v) (word254_bound_nz env w) ha' hd he hf hk'
  have hq : (q : ℤ) = certQ := by rfl
  change soundJudge env (integratedSquareNZ a d e f k (squareXHigh x) (squareKHigh kw)) _
  convert hs using 1
  funext z
  apply propext
  simp only [squareResidual, squareX_split, squareK_val, ← hq]
  constructor <;> intro h <;> linarith

theorem wordSquareNZ_complete_skip (env : ProverEnvironment K)
    (a d e f k : RnsVal) (x u v w : Word 254) (kw : Word 255)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a (wordVal env.toEnvironment x))
    (hd : RnsRepresentsSkip 31 env.toEnvironment d (wordVal env.toEnvironment u))
    (he : RnsRepresentsSkip 31 env.toEnvironment e (wordVal env.toEnvironment v))
    (hf : RnsRepresentsSkip 31 env.toEnvironment f (wordVal env.toEnvironment w))
    (hk : RnsRepresentsSkip 31 env.toEnvironment k (wordVal env.toEnvironment kw))
    (hz : (wordVal env.toEnvironment x : ℤ) * wordVal env.toEnvironment x -
        (wordVal env.toEnvironment u + (wordVal env.toEnvironment v + wordVal env.toEnvironment w) : ℤ) -
        (q : ℤ) * wordVal env.toEnvironment kw + 4 * (q : ℤ) = 0) :
    completeJudge env (wordSquareNZ a d e f k x kw) (fun _ => True) := by
  have ha' : RnsRepresentsSkip 31 env.toEnvironment a (wordVal env.toEnvironment (squareXLow x ++ squareXHigh x)) := by
    simpa only [squareX_split] using ha
  have hk' : RnsRepresentsSkip 31 env.toEnvironment k (wordVal env.toEnvironment (squareKLow kw ++ squareKHigh kw)) := by
    simpa only [squareK_val] using hk
  have hz' : squareResidual env.toEnvironment (squareXLow x ++ squareXHigh x) (squareKLow kw ++ squareKHigh kw)
      (wordVal env.toEnvironment u) (wordVal env.toEnvironment v) (wordVal env.toEnvironment w) = 0 := by
    dsimp only [squareResidual]
    rw [squareX_split, squareK_val]
    have hq : (q : ℤ) = certQ := by rfl
    rw [← hq]
    linarith
  exact integratedSquareNZ_complete_skip env a d e f k (squareXLow x) (squareXHigh x)
    (squareKLow kw) (squareKHigh kw) (wordVal env.toEnvironment u) (wordVal env.toEnvironment v) (wordVal env.toEnvironment w)
    (word254_bound_nz _ u) (word254_bound_nz _ v) (word254_bound_nz _ w) ha' hd he hf hk' hz'

theorem wordSquareNZ_semantic_sound_skip (env : Environment K)
    (a d e f k : RnsVal) (x u w : Word 254) (kw : Word 255) (v : ℕ) (hv : v < 2^254)
    (ha : RnsRepresentsSkip 31 env a (wordVal env x))
    (hd : RnsRepresentsSkip 31 env d (wordVal env u))
    (he : RnsRepresentsSkip 31 env e v)
    (hf : RnsRepresentsSkip 31 env f (wordVal env w))
    (hk : RnsRepresentsSkip 31 env k (wordVal env kw)) :
    soundJudge env (wordSquareNZ a d e f k x kw) (fun _ =>
      (wordVal env x : ℤ) * wordVal env x - ((wordVal env u : ℤ) + (v + wordVal env w)) -
      (q : ℤ) * wordVal env kw + 4 * (q : ℤ) = 0) := by
  have ha' : RnsRepresentsSkip 31 env a (wordVal env (squareXLow x ++ squareXHigh x)) := by
    simpa only [squareX_split] using ha
  have hk' : RnsRepresentsSkip 31 env k (wordVal env (squareKLow kw ++ squareKHigh kw)) := by
    simpa only [squareK_val] using hk
  have hv' : 0 ≤ (v : ℤ) ∧ (v : ℤ) < certT := by
    constructor
    · exact Nat.cast_nonneg _
    · change (v : ℤ) < (2 : ℤ)^254
      exact_mod_cast hv
  have hs := integratedSquareNZ_sound_skip env a d e f k (squareXLow x) (squareXHigh x)
    (squareKLow kw) (squareKHigh kw) (wordVal env u) v (wordVal env w)
    (word254_bound_nz env u) hv' (word254_bound_nz env w) ha' hd he hf hk'
  have hq : (q : ℤ) = certQ := by rfl
  change soundJudge env (integratedSquareNZ a d e f k (squareXHigh x) (squareKHigh kw)) _
  convert hs using 1
  funext z
  apply propext
  simp only [squareResidual, squareX_split, squareK_val, ← hq]
  constructor <;> intro h <;> linarith

/-! ## Optimized highX3 using the literal-zero/trailing-one square window -/

def highX3NZ (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal) : Circuit K (Word 254 × RnsVal) := do
  let (x3, k2) ← witnessPair508 (weierX3IR508 lam x1 x2)
  let x3R ← toRns x3
  let k2R ← fastToRnsSkip31 k2
  wordSquareNZK2 lamR x1R x2R x3R k2R lam k2
  pure (x3, x3R)

def highX3NZCost : Count := ⟨508, 0⟩ + toRnsCost 254 + fastToRnsSkip31Cost 254 + wordSquareNZK2Cost
def highX3NZElab : ℕ := 508 + toRnsElab 254 + fastToRnsSkip31Elab 254 + wordSquareNZK2Elab

private theorem count_add_assoc_nz (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero_nz (a : Count) : a + Count.zero = a := by cases a; rfl

theorem highX3NZ_cost (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal) :
    CostIs (highX3NZ lam x1 x2 lamR x1R x2R) highX3NZCost := by
  unfold highX3NZ
  refine costIs_eq (CostIs.bind (witnessPair508_cost _) fun p2 =>
    CostIs.bind (toRns_cost p2.1) fun x3R =>
    CostIs.bind (fastToRnsSkip31_cost p2.2) fun k2R =>
    CostIs.bind (wordSquareNZK2_cost lamR x1R x2R x3R k2R lam p2.2) fun _ =>
    CostIs.pure _) ?_
  dsimp only [highX3NZCost]
  simp only [count_add_assoc_nz, count_add_zero_nz]

theorem highX3NZ_elab (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal) :
    ElabSpec (highX3NZ lam x1 x2 lamR x1R x2R) highX3NZElab := by
  unfold highX3NZ
  refine ElabSpec.eq (ElabSpec.bind (witnessPair508_elab _) fun p2 =>
    ElabSpec.bind (toRns_elab p2.1) fun x3R =>
    ElabSpec.bind (fastToRnsSkip31_elab p2.2) fun k2R =>
    ElabSpec.bind (ElabSpec.eq (l₂ := wordSquareNZK2Elab)
      (wordSquareNZK2_elab lamR x1R x2R x3R k2R lam p2.2) rfl) fun _ =>
    ElabSpec.pure _) ?_
  dsimp only [highX3NZElab]; omega

theorem highX3NZ_checked {aff : Prop} (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlam : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW lam)
    (hlamR : aff → RnsAffine lamR) (hx1R : aff → RnsAffine x1R) (hx2R : aff → RnsAffine x2R) :
    Checked aff (highX3NZ lam x1 x2 lamR x1R x2R)
      (fun r => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW r.1 ∧ RnsAffine r.2) := by
  unfold highX3NZ
  exact Checked.bind (witnessPair508_checked _ (isIR_weierX3IR508 lam x1 x2)) fun p2 hp2 =>
    Checked.bind (toRns_checked (fun h => (hp2 h).1)) fun x3R hx3R =>
    Checked.bind (fastToRnsSkip31_checked (fun h => (hp2 h).2)) fun k2R hk2R =>
    Checked.bind (wordSquareNZK2_checked lamR x1R x2R x3R k2R lam p2.2 hlamR hx1R hx2R hx3R hk2R hlam (fun h => (hp2 h).2)) fun _ _ =>
    Checked.pure (p2.1, x3R) (fun h => ⟨(hp2 h).1, hx3R h⟩)

theorem highX3NZ_safe {m : ℕ} (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlam : ReadsW m lam) (hx1 : ReadsW m x1) (hx2 : ReadsW m x2)
    (hlamR : RnsReads m lamR) (hx1R : RnsReads m x1R) (hx2R : RnsReads m x2R) :
    Safe m (highX3NZ lam x1 x2 lamR x1R x2R) (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) := by
  unfold highX3NZ
  refine Safe.bind (witnessPair508_safe (weierX3IR508 lam x1 x2) (fun k hk _ _ hag =>
    eval_weierX3IR508_congr lam x1 x2
      (fun i hi => (hlam i hi).mono hk _ _ hag)
      (fun i hi => (hx1 i hi).mono hk _ _ hag)
      (fun i hi => (hx2 i hi).mono hk _ _ hag))) fun _ hm1 p2 hp2 => ?_
  refine Safe.bind (toRns_safe hp2.1) fun _ hm2 x3R hx3R => ?_
  have h12 := le_trans hm1 hm2
  refine Safe.bind (fastToRnsSkip31_safe (readsW_mono hp2.2 hm2)) fun _ hm3 k2R hk2R => ?_
  have h13 := le_trans h12 hm3
  have h23 := le_trans hm2 hm3
  refine Safe.bind (wordSquareNZK2_safe lamR x1R x2R x3R k2R lam p2.2
    (rnsReads_mono h13 hlamR) (rnsReads_mono h13 hx1R) (rnsReads_mono h13 hx2R)
    (rnsReads_mono hm3 hx3R) hk2R (readsW_mono hlam h13) (readsW_mono hp2.2 h23)) fun _ hm4 _ _ => ?_
  exact Safe.pure (p2.1, x3R) (fun _ hk =>
    ⟨readsW_mono hp2.1 (le_trans (le_trans h23 hm4) hk),
     rnsReads_mono (le_trans (le_trans hm3 hm4) hk) hx3R⟩)

private theorem fq_of_Z_nz {lam x1 x2 x3 k2 : ℕ}
    (h : (lam : ℤ) * (lam : ℤ) - ((x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ))) -
      (q : ℤ) * (k2 : ℤ) + 4 * (q : ℤ) = 0) :
    (x3 : Fq) = (lam : Fq) ^ 2 - (x1 : Fq) - (x2 : Fq) := by
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat] at hc
  have hq0 : (q : Fq) = 0 := ZMod.natCast_self q
  rw [hq0, zero_mul, sub_zero, mul_zero, add_zero] at hc
  linear_combination -hc

theorem highX3NZ_sound (env : Environment K) (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlamR : RnsRepresents env lamR (wordVal env lam))
    (hx1R : RnsRepresents env x1R (wordVal env x1))
    (hx2R : RnsRepresents env x2R (wordVal env x2)) :
    soundJudge env (highX3NZ lam x1 x2 lamR x1R x2R) (fun r =>
      (wordVal env r.1 : Fq) = (wordVal env lam : Fq) ^ 2 - (wordVal env x1 : Fq) - (wordVal env x2 : Fq) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold highX3NZ
  refine soundJudge.bind (witnessPair508_sound env _) fun p2 _ => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) p2.1) fun x3R hx3R => ?_
  refine soundJudge.bind (fastToRnsSkip31_sound env (by simp [pow2W]) p2.2) fun k2R hk2R => ?_
  refine soundJudge.bind (wordSquareNZK2_sound_skip env lamR x1R x2R x3R k2R lam x1 x2 p2.1 p2.2
    (rnsRepresents_skip 31 env hlamR) (rnsRepresents_skip 31 env hx1R)
    (rnsRepresents_skip 31 env hx2R) (rnsRepresents_skip 31 env hx3R) hk2R) fun _ heq => ?_
  refine soundJudge.pure (p2.1, x3R) ⟨?_, hx3R⟩
  exact fq_of_Z_nz heq

theorem highX3NZ_complete (env : ProverEnvironment K) (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx1 : wordVal env.toEnvironment x1 < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hx1R : RnsRepresents env.toEnvironment x1R (wordVal env.toEnvironment x1))
    (hx2R : RnsRepresents env.toEnvironment x2R (wordVal env.toEnvironment x2)) :
    completeJudge env (highX3NZ lam x1 x2 lamR x1R x2R) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) =
        (wordVal env.toEnvironment lam : Fq) ^ 2 - (wordVal env.toEnvironment x1 : Fq) - (wordVal env.toEnvironment x2 : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold highX3NZ
  have hspec := weierX3Raw_spec hlam hx1 hx2
  have hquot := weierX3Raw_quotient_lt254 hlam hx1 hx2
  have heval := eval_weierX3IR508 lam x1 x2 env
  rcases hraw : weierX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2) with ⟨vx3, vk2⟩
  rw [hraw] at hspec hquot
  dsimp only at hspec hquot
  have heval' : (weierX3IR508 lam x1 x2).eval env = pairBitsVec508 vx3 vk2 := by
    rw [heval]; unfold weierX3Value508; have hraw' := hraw; unfold weierX3Raw at hraw'; dsimp only at hraw'; rcases Prod.mk.inj hraw' with ⟨h1, h2⟩; rw [h1, h2]
  clear heval; rename' heval' => heval
  refine completeJudge.bind (witnessPair508_complete env _ (lt_trans hspec.1 q_lt_2_254) hquot heval) fun p2 hp2 => ?_
  have hx3lt : wordVal env.toEnvironment p2.1 < q := by rw [hp2.1]; exact hspec.1
  have hnat : wordVal env.toEnvironment lam * wordVal env.toEnvironment lam + 4 * q =
      wordVal env.toEnvironment p2.2 * q + wordVal env.toEnvironment p2.1 +
      wordVal env.toEnvironment x1 + wordVal env.toEnvironment x2 := by
    rw [hp2.1, hp2.2]; exact hspec.2.2
  have heqZ : (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ) -
      ((wordVal env.toEnvironment x1 : ℤ) + ((wordVal env.toEnvironment x2 : ℤ) + (wordVal env.toEnvironment p2.1 : ℤ))) -
      (q : ℤ) * (wordVal env.toEnvironment p2.2 : ℤ) + 4 * (q : ℤ) = 0 := by
    have hgen : ∀ a b c d e f : ℕ, a * a + 4 * f = e * f + d + b + c →
        (a : ℤ) * a - (b + (c + d)) - f * e + 4 * f = 0 := by
      intro a b c d e f h; zify at h; linarith only [h]
    exact hgen _ _ _ _ _ _ hnat
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) p2.1) fun x3R hx3R => ?_
  refine completeJudge.bind (fastToRnsSkip31_complete env (by simp [pow2W]) p2.2) fun k2R hk2R => ?_
  refine completeJudge.bind (wordSquareNZK2_complete_skip env lamR x1R x2R x3R k2R lam x1 x2 p2.1 p2.2
    (rnsRepresents_skip 31 env.toEnvironment hlamR) (rnsRepresents_skip 31 env.toEnvironment hx1R)
    (rnsRepresents_skip 31 env.toEnvironment hx2R) (rnsRepresents_skip 31 env.toEnvironment hx3R)
    hk2R heqZ) fun _ _ => ?_
  refine completeJudge.pure (p2.1, x3R) ⟨hx3lt, ?_, hx3R⟩
  exact fq_of_Z_nz heqZ

theorem highX3NZ_semantic_sound (env : Environment K) (lam x1 x2 : Word 254)
    (lamR x1R x2R : RnsVal) (x2val : ℕ) (hx2bound : x2val < 2^254)
    (hlamR : RnsRepresents env lamR (wordVal env lam))
    (hx1R : RnsRepresents env x1R (wordVal env x1))
    (hx2R : RnsRepresents env x2R x2val) :
    soundJudge env (highX3NZ lam x1 x2 lamR x1R x2R) (fun r =>
      (wordVal env r.1 : Fq) = (wordVal env lam : Fq)^2 - (wordVal env x1 : Fq) - x2val ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold highX3NZ
  refine soundJudge.bind (witnessPair508_sound env _) fun p2 _ => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) p2.1) fun x3R hx3R => ?_
  refine soundJudge.bind (fastToRnsSkip31_sound env (by simp [pow2W]) p2.2) fun k2R hk2R => ?_
  refine soundJudge.bind (wordSquareNZK2_semantic_sound_skip env lamR x1R x2R x3R k2R lam x1 p2.1 p2.2 x2val hx2bound
    (rnsRepresents_skip 31 env hlamR) (rnsRepresents_skip 31 env hx1R)
    (rnsRepresents_skip 31 env hx2R) (rnsRepresents_skip 31 env hx3R) hk2R) fun _ heq => ?_
  refine soundJudge.pure (p2.1, x3R) ⟨?_, hx3R⟩
  have hc := congrArg (Int.cast : ℤ → Fq) heq
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at hc
  have hq0 : (q : Fq) = 0 := ZMod.natCast_self q
  rw [hq0, zero_mul, sub_zero, mul_zero, add_zero] at hc
  linear_combination -hc

end GF2BatchTileTree.HighWindow
