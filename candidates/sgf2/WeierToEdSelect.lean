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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.DiscardMontToEdComplete
import Solution.BabyJubJubScalarMulGF2.DiscardMontToEdSound
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep
import Solution.BabyJubJubScalarMulGF2.WeierToEdFast

namespace OptOther14

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits)
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsAdd
open Solution.BabyJubJubScalarMulGF2.WeierTable17
open Solution.BabyJubJubScalarMulGF2.DiscardCarry

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem count_eta (c : Count) : c = ⟨c.allocations, c.constraints⟩ := by cases c; rfl
private theorem q_lt_254' : q < 2 ^ 254 := by decide
private theorem A3_lt_254 : A3_nat < 2 ^ 254 := lt_trans A3_nat_lt_q q_lt_254'

private theorem wordVal_const_A3 (env : Environment K) :
    wordVal env (constWord 254 A3_nat) = A3_nat := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt A3_lt_254]

/-! ## Constant RNS value for a negated natural number -/

private theorem negModConst_lt (k : ModKind) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) :
    negModConst k w c < modVal k w :=
  Nat.mod_lt _ (modVal_pos k hw)

def negPairConst (c : ℕ) : (ws : List ℕ) → PairVec ws
  | [] => .nil
  | w :: ws =>
    .cons (constWord w (negModConst .mers w c))
      (constWord (w + 1) (negModConst .ferm w c))
      (negPairConst c ws)

def negFermConst (c : ℕ) : (ws : List ℕ) → FermVec ws
  | [] => .nil
  | w :: ws =>
    .cons (constWord (w + 1) (negModConst .ferm w c)) (negFermConst c ws)

def negConstRns (c : ℕ) : RnsVal where
  p2 := constWord pow2W (negModConst .pow2 pow2W c)
  pairs := negPairConst c pairWs
  ferms := negFermConst c fermWs

theorem negPairConst_affine (c : ℕ) : ∀ ws, PairAffine (negPairConst c ws)
  | [] => trivial
  | w :: ws => ⟨affine_constWord w _, affine_constWord (w + 1) _, negPairConst_affine c ws⟩

theorem negFermConst_affine (c : ℕ) : ∀ ws, FermAffine (negFermConst c ws)
  | [] => trivial
  | w :: ws => ⟨affine_constWord (w + 1) _, negFermConst_affine c ws⟩

theorem negConstRns_affine (c : ℕ) : RnsAffine (negConstRns c) :=
  ⟨affine_constWord pow2W _, negPairConst_affine c pairWs, negFermConst_affine c fermWs⟩

theorem negPairConst_reads (m c : ℕ) : ∀ ws, PairReads m (negPairConst c ws)
  | [] => trivial
  | w :: ws => ⟨reads_constWord m w _, reads_constWord m (w + 1) _, negPairConst_reads m c ws⟩

theorem negFermConst_reads (m c : ℕ) : ∀ ws, FermReads m (negFermConst c ws)
  | [] => trivial
  | w :: ws => ⟨reads_constWord m (w + 1) _, negFermConst_reads m c ws⟩

theorem negConstRns_reads (m c : ℕ) : RnsReads m (negConstRns c) :=
  ⟨reads_constWord m pow2W _, negPairConst_reads m c pairWs, negFermConst_reads m c fermWs⟩

private theorem negConstWord_mod_pow2 (env : Environment K) (w : ℕ) (hw : 1 ≤ w) (c : ℕ) :
    (wordVal env (constWord w (negModConst .pow2 w c)) : ℤ) ≡
      -(c : ℤ) [ZMOD (modVal .pow2 w : ℤ)] := by
  have hlt : negModConst .pow2 w c < 2 ^ w := by
    simpa [modVal] using negModConst_lt .pow2 hw c
  rw [wordVal_constWord, Nat.mod_eq_of_lt hlt]
  exact negModConst_mod .pow2 hw c

private theorem negConstWord_mod_mers (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) :
    (wordVal env (constWord w (negModConst .mers w c)) : ℤ) ≡
      -(c : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  have hlt : negModConst .mers w c < 2 ^ w := by
    have h := negModConst_lt .mers hw c
    simp only [modVal] at h
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    omega
  rw [wordVal_constWord, Nat.mod_eq_of_lt hlt]
  exact negModConst_mod .mers hw c

private theorem negConstWord_mod_ferm (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) :
    (wordVal env (constWord (w + 1) (negModConst .ferm w c)) : ℤ) ≡
      -(c : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have hlt : negModConst .ferm w c < 2 ^ (w + 1) := by
    have h := negModConst_lt .ferm hw c
    simp only [modVal] at h
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have h2 : 2 ^ w + 1 ≤ 2 ^ (w + 1) := by
      rw [pow_succ]; omega
    omega
  rw [wordVal_constWord, Nat.mod_eq_of_lt hlt]
  exact negModConst_mod .ferm hw c

theorem negPairConst_represents (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws), PairRepresents env (negPairConst c ws) (-(c : ℤ))
  | [], _ => trivial
  | w :: ws, hws =>
    ⟨negConstWord_mod_mers env (hws w (List.mem_cons_self ..)) c,
     negConstWord_mod_ferm env (hws w (List.mem_cons_self ..)) c,
     negPairConst_represents env c (fun u hu => hws u (List.mem_cons_of_mem w hu))⟩

theorem negFermConst_represents (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws), FermRepresents env (negFermConst c ws) (-(c : ℤ))
  | [], _ => trivial
  | w :: ws, hws =>
    ⟨negConstWord_mod_ferm env (hws w (List.mem_cons_self ..)) c,
     negFermConst_represents env c (fun u hu => hws u (List.mem_cons_of_mem w hu))⟩

theorem negConstRns_represents (env : Environment K) (c : ℕ) :
    RnsRepresents env (negConstRns c) (-(c : ℤ)) :=
  ⟨negConstWord_mod_pow2 env pow2W pow2W_pos c,
   negPairConst_represents env c pairWs_pos,
   negFermConst_represents env c fermWs_pos⟩

/-! ## Selected-constant Weier-to-Ed -/

def weierToEdDiscardSelCostA : ℕ :=
  506 + rnsSubElab + OptOther15.montToEdWithDiscardOptCostA
def weierToEdDiscardSelCostC : ℕ :=
  506 + rnsSubCost.constraints + OptOther15.montToEdWithDiscardOptCostC

def weierToEdCircuitDiscardSel (acc : MontRnsWire) : Circuit K (Word 254 × Word 254) := do
  let (uM, wrap) ← OptOther12.modSubQDiscardBorrowConstRight acc.1 A3_nat
  let cR := OptOther15.muxRnsConst wrap (-((q - A3_nat : ℕ) : ℤ)) (A3_nat : ℤ)
  let uMR ← rnsSub acc.2.2.2.1 cR
  OptOther15.montToEdCircuitWithDiscardOpt (uM, acc.2.1, acc.2.2.1) uMR acc.2.2.2.2

theorem weierToEdCircuitDiscardSel_cost (acc : MontRnsWire) :
    CostIs (weierToEdCircuitDiscardSel acc)
      ⟨weierToEdDiscardSelCostA, weierToEdDiscardSelCostC⟩ := by
  unfold weierToEdCircuitDiscardSel
  exact costIs_eq
    (CostIs.bind (OptOther12.modSubQDiscardBorrowConstRight_cost acc.1 A3_nat) fun uw =>
     CostIs.bind (rnsSub_cost acc.2.2.2.1
       (OptOther15.muxRnsConst uw.2 (-((q - A3_nat : ℕ) : ℤ)) (A3_nat : ℤ))) fun uMR =>
     OptOther15.montToEdCircuitWithDiscardOpt_cost (uw.1, acc.2.1, acc.2.2.1) uMR acc.2.2.2.2)
    (by
      rw [count_eta rnsSubCost]
      simp only [weierToEdDiscardSelCostA, weierToEdDiscardSelCostC, count_add_mk,
        OptOther12.modSubQDiscardBorrowConstRightCost, Count.zero, rnsSubElab]
      congr 1 <;> omega)

theorem weierToEdCircuitDiscardSel_elab (acc : MontRnsWire) :
    ElabSpec (weierToEdCircuitDiscardSel acc) weierToEdDiscardSelCostA := by
  unfold weierToEdCircuitDiscardSel
  exact (ElabSpec.bind (OptOther12.modSubQDiscardBorrowConstRight_elab acc.1 A3_nat) fun uw =>
    ElabSpec.bind (rnsSub_elab acc.2.2.2.1
      (OptOther15.muxRnsConst uw.2 (-((q - A3_nat : ℕ) : ℤ)) (A3_nat : ℤ))) fun uMR =>
    OptOther15.montToEdCircuitWithDiscardOpt_elab (uw.1, acc.2.1, acc.2.2.1) uMR acc.2.2.2.2).eq (by
      simp only [weierToEdDiscardSelCostA]
      omega)

theorem weierToEdCircuitDiscardSel_checked {aff : Prop} (acc : MontRnsWire) (hacc : aff → AffineMR acc) :
    Checked aff (weierToEdCircuitDiscardSel acc) (fun xy => GF2Core.AffineW xy.1 ∧ GF2Core.AffineW xy.2) := by
  unfold weierToEdCircuitDiscardSel
  refine Checked.bind (OptOther12.modSubQDiscardBorrowConstRight_checked acc.1 A3_nat
    (fun h => (hacc h).1)) fun uw huw => ?_
  refine Checked.bind (rnsSub_checked (a := acc.2.2.2.1)
    (b := OptOther15.muxRnsConst uw.2 (-((q - A3_nat : ℕ) : ℤ)) (A3_nat : ℤ))
    (fun h => (hacc h).2.2.2.1)
    (fun h => OptOther15.muxRnsConst_affine uw.2 _ _ (huw h).2)) fun uMR huMR => ?_
  exact OptOther15.montToEdCircuitWithDiscardOpt_checked (uw.1, acc.2.1, acc.2.2.1) uMR acc.2.2.2.2
    (fun h => ⟨(huw h).1, (hacc h).2.1, (hacc h).2.2.1⟩) huMR (fun h => (hacc h).2.2.2.2)

theorem weierToEdCircuitDiscardSel_safe {n : ℕ} (acc : MontRnsWire) (hacc : ReadsMR n acc) :
    Safe n (weierToEdCircuitDiscardSel acc) (fun m xy => ReadsW m xy.1 ∧ ReadsW m xy.2) := by
  unfold weierToEdCircuitDiscardSel
  refine Safe.bind (OptOther12.modSubQDiscardBorrowConstRight_safe acc.1 A3_nat hacc.1) fun k1 h1 uw huw => ?_
  have hcR : RnsReads k1 (OptOther15.muxRnsConst uw.2 (-((q - A3_nat : ℕ) : ℤ)) (A3_nat : ℤ)) :=
    OptOther15.muxRnsConst_reads uw.2 _ _ huw.2
  refine Safe.bind (rnsSub_safe (rnsReads_mono h1 hacc.2.2.2.1) hcR) fun k2 h2 uMR huMR => ?_
  exact OptOther15.montToEdCircuitWithDiscardOpt_safe (uw.1, acc.2.1, acc.2.2.1) uMR acc.2.2.2.2
    ⟨readsW_mono huw.1 h2,
     readsW_mono hacc.2.1 (le_trans h1 h2),
     hacc.2.2.1.mono (le_trans h1 h2)⟩
    huMR (rnsReads_mono (le_trans h1 h2) hacc.2.2.2.2)

private theorem modSubQ_A3_fq'' (env : Environment K) {a b uM : Word 254}
    (ha : wordVal env a < q) (hb : wordVal env b = A3_nat)
    (hspec : wordVal env uM = if wordVal env a ≥ wordVal env b then wordVal env a - wordVal env b
      else wordVal env a + q - wordVal env b) :
    (wordVal env uM : Fq) = (wordVal env a : Fq) - A3 := by
  have hq_cast : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  by_cases hge : wordVal env a ≥ wordVal env b
  · rw [hspec, if_pos hge, hb]
    have hge' : A3_nat ≤ wordVal env a := by omega
    rw [Nat.cast_sub hge']; rfl
  · rw [hspec, if_neg hge, hb]
    have hge' : A3_nat ≤ wordVal env a + q := by have := A3_nat_lt_q; omega
    rw [Nat.cast_sub hge', Nat.cast_add, hq_cast, _root_.add_zero]; rfl

private theorem weierToEdSel_hval (env : Environment K) (acc : MontRnsWire) (uw : Word 254 × Wire)
    (hspec : wordVal env uw.1 = if wordVal env acc.1 ≥ A3_nat then wordVal env acc.1 - A3_nat
      else wordVal env acc.1 + q - A3_nat)
    (hwrap : (uw.2.eval env).val = if wordVal env acc.1 ≥ A3_nat then 0 else 1) :
    wordVal env uw.1 = (wordVal env acc.1 : ℤ) -
      (if Expression.eval env uw.2 = 1 then -((q - A3_nat : ℕ) : ℤ) else (A3_nat : ℤ)) := by
  by_cases hge : wordVal env acc.1 ≥ A3_nat
  · have hvalw : (Expression.eval env uw.2).val = 0 := by simpa [hge] using hwrap
    have hne : ¬ (Expression.eval env uw.2 = 1) := fun h => by
      have := (f2_eval_eq_one_iff _).mp h; omega
    rw [hspec, if_pos hge, if_neg hne]
    have hle : A3_nat ≤ wordVal env acc.1 := hge
    rw [Nat.cast_sub hle]
  · have hvalw : (Expression.eval env uw.2).val = 1 := by simpa [hge] using hwrap
    have he1 : Expression.eval env uw.2 = 1 := (f2_eval_eq_one_iff _).mpr hvalw
    rw [hspec, if_neg hge, if_pos he1]
    have hA3q : A3_nat ≤ q := le_of_lt A3_nat_lt_q
    have h1 : wordVal env acc.1 + q - A3_nat = wordVal env acc.1 + (q - A3_nat) := by omega
    rw [h1, Nat.cast_add, Nat.cast_sub hA3q]
    ring

theorem weierToEdCircuitDiscardSel_sound (env : Environment K) (R : Point) (acc : MontRnsWire)
    (hR : OnCurve R) (hacc : WeierRnsWireValid env R acc) :
    soundJudge env (weierToEdCircuitDiscardSel acc) (fun xy =>
      wordVal env xy.1 = R.x.val ∧ wordVal env xy.2 = R.y.val) := by
  unfold weierToEdCircuitDiscardSel
  refine soundJudge.bind (OptOther12.modSubQDiscardBorrowConstRight_sound env acc.1 A3_nat hacc.1
    A3_nat_lt_q) fun uw huw => ?_
  obtain ⟨hult, huspec, hwrap⟩ := huw
  have hcR : RnsRepresents env (OptOther15.muxRnsConst uw.2 (-((q - A3_nat : ℕ) : ℤ)) (A3_nat : ℤ))
      (if uw.2.eval env = 1 then -((q - A3_nat : ℕ) : ℤ) else (A3_nat : ℤ)) :=
    OptOther15.muxRnsConst_represents env uw.2 _ _
  refine soundJudge.bind (rnsSub_sound env (a := acc.2.2.2.1)
    (b := OptOther15.muxRnsConst uw.2 (-((q - A3_nat : ℕ) : ℤ)) (A3_nat : ℤ))
    hacc.2.2.2.1 hcR) fun uMR huMR => ?_
  have hb : wordVal env (constWord 254 A3_nat) = A3_nat := wordVal_const_A3 env
  have hu_fq : (wordVal env uw.1 : Fq) = (wordVal env acc.1 : Fq) - A3 :=
    modSubQ_A3_fq'' env hacc.1 hb huspec
  have hval := weierToEdSel_hval env acc uw (by simp only [hb] at huspec; exact huspec)
    (by simp only [hb] at hwrap; exact hwrap)
  have huMR' : RnsRepresents env uMR (wordVal env uw.1 : ℤ) := by
    rw [hval]; exact huMR
  have hm : MontWireValid env R (uw.1, acc.2.1, acc.2.2.1) := by
    refine ⟨hult, hacc.2.1, ?_⟩
    have hvw := hacc.2.2.1
    rw [weierRepValid_iff] at hvw
    have hrep : montRepOfEnv env (uw.1, acc.2.1, acc.2.2.1) =
        ⟨(montRepOfEnv env (acc.1, acc.2.1, acc.2.2.1)).u - A3,
         (montRepOfEnv env (acc.1, acc.2.1, acc.2.2.1)).v,
         (montRepOfEnv env (acc.1, acc.2.1, acc.2.2.1)).isInf⟩ := by
      unfold montRepOfEnv; rw [hu_fq]
    rw [hrep]; exact hvw
  exact OptOther15.montToEdCircuitWithDiscardOpt_sound env R (uw.1, acc.2.1, acc.2.2.1) uMR acc.2.2.2.2 hR hm huMR' hacc.2.2.2.2

theorem weierToEdCircuitDiscardSel_complete (env : ProverEnvironment K) (R : Point) (acc : MontRnsWire)
    (hR : OnCurve R) (hacc : WeierRnsWireValid env.toEnvironment R acc) :
    completeJudge env (weierToEdCircuitDiscardSel acc) (fun _ => True) := by
  unfold weierToEdCircuitDiscardSel
  refine completeJudge.bind (OptOther12.modSubQDiscardBorrowConstRight_complete env acc.1 A3_nat hacc.1
    A3_nat_lt_q) fun uw huw => ?_
  obtain ⟨hult, huspec, hwrap⟩ := huw
  have hcR : RnsRepresents env.toEnvironment (OptOther15.muxRnsConst uw.2 (-((q - A3_nat : ℕ) : ℤ)) (A3_nat : ℤ))
      (if uw.2.eval env.toEnvironment = 1 then -((q - A3_nat : ℕ) : ℤ) else (A3_nat : ℤ)) :=
    OptOther15.muxRnsConst_represents env.toEnvironment uw.2 _ _
  refine completeJudge.bind (rnsSub_complete env (a := acc.2.2.2.1)
    (b := OptOther15.muxRnsConst uw.2 (-((q - A3_nat : ℕ) : ℤ)) (A3_nat : ℤ))
    hacc.2.2.2.1 hcR) fun uMR huMR => ?_
  have hb : wordVal env.toEnvironment (constWord 254 A3_nat) = A3_nat := wordVal_const_A3 env.toEnvironment
  have hu_fq : (wordVal env.toEnvironment uw.1 : Fq) =
      (wordVal env.toEnvironment acc.1 : Fq) - A3 :=
    modSubQ_A3_fq'' env.toEnvironment hacc.1 hb huspec
  have hval := weierToEdSel_hval env.toEnvironment acc uw
    (by simp only [hb] at huspec; exact huspec)
    (by simp only [hb] at hwrap; exact hwrap)
  have huMR' : RnsRepresents env.toEnvironment uMR (wordVal env.toEnvironment uw.1 : ℤ) := by
    rw [hval]; exact huMR
  have hm : MontWireValid env.toEnvironment R (uw.1, acc.2.1, acc.2.2.1) := by
    refine ⟨hult, hacc.2.1, ?_⟩
    have hvw := hacc.2.2.1
    rw [weierRepValid_iff] at hvw
    have hrep : montRepOfEnv env.toEnvironment (uw.1, acc.2.1, acc.2.2.1) =
        ⟨(montRepOfEnv env.toEnvironment (acc.1, acc.2.1, acc.2.2.1)).u - A3,
         (montRepOfEnv env.toEnvironment (acc.1, acc.2.1, acc.2.2.1)).v,
         (montRepOfEnv env.toEnvironment (acc.1, acc.2.1, acc.2.2.1)).isInf⟩ := by
      unfold montRepOfEnv; rw [hu_fq]
    rw [hrep]; exact hvw
  exact OptOther15.montToEdCircuitWithDiscardOpt_complete env R (uw.1, acc.2.1, acc.2.2.1) uMR acc.2.2.2.2 hR hm huMR' hacc.2.2.2.2








end OptOther14
