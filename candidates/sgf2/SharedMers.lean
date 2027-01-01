import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsMul
import Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
import Mathlib.Tactic.LinearCombination
namespace Solution.BabyJubJubScalarMulGF2.GF2RnsVec

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf

/- Factor c as a*p+b modulo 2^w-1. The shift and complement operations of
   the signed expansion are affine. Materialize just p*k before combining
   rotated copies of it with the original k and the other summands. -/
private structure Plan where
  p : ℕ
  a : ℕ
  b : ℕ

private def plan : ℕ → Plan
  | 11 => ⟨5, 258, 16⟩
  | 13 => ⟨8184, 6151, 8159⟩
  | 17 => ⟨9, 16368, 131007⟩
  | 19 => ⟨524284, 524160, 522239⟩
  | 23 => ⟨5, 521984, 8388603⟩
  | 25 => ⟨33552384, 29753342, 16777215⟩
  | 29 => ⟨2049, 473890819, 519045119⟩
  | 31 => ⟨2143289352, 69636, 1073741824⟩
  | _ => ⟨0, 0, 0⟩

private abbrev good (w c : ℕ) : Prop :=
  (plan w).p ≠ 0 ∧
    ((plan w).a : ℤ) * (plan w).p + (plan w).b ≡ (c : ℤ) [ZMOD (modVal .mers w : ℤ)]

def assertScaled {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word w)
    (rows : List (Word w)) (bias : ℤ) : Circuit K Unit :=
  if good w c then do
    let z ← evalMersRows (nafMersRows (plan w).p k) 0
    assertZeroModRows .mers hw
      (rows ++ nafMersRows (plan w).a z ++ nafMersRows (plan w).b k) bias
  else assertZeroModRows .mers hw (rows ++ nafMersRows c k) bias

def assertScaledCost (w c n : ℕ) (bias : ℤ) : Count :=
  if good w c then
    evalMersRowsCost w (nafMersRowCount w (plan w).p) 0 +
      assertZeroModRowsCost .mers w
        (n + nafMersRowCount w (plan w).a + nafMersRowCount w (plan w).b) bias
  else assertZeroModRowsCost .mers w (n + nafMersRowCount w c) bias

def assertScaledElab (w c n : ℕ) (bias : ℤ) : ℕ :=
  if good w c then
    evalMersRowsElab w (nafMersRowCount w (plan w).p) 0 +
      assertZeroModRowsElab .mers w
        (n + nafMersRowCount w (plan w).a + nafMersRowCount w (plan w).b) bias
  else assertZeroModRowsElab .mers w (n + nafMersRowCount w c) bias

theorem assertScaled_cost {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word w)
    (rows : List (Word w)) (bias : ℤ) :
    CostIs (assertScaled hw c k rows bias) (assertScaledCost w c rows.length bias) := by
  unfold assertScaled assertScaledCost
  split
  · refine costIs_eq (CostIs.bind (evalMersRows_cost _ _) fun z =>
      costIs_eq (c₂ := assertZeroModRowsCost .mers w
        (rows.length + nafMersRowCount w (plan w).a + nafMersRowCount w (plan w).b) bias)
        (assertZeroModRows_cost .mers hw _ bias)
        (by simp only [List.length_append, nafMersRows_len])) ?_
    simp only [nafMersRows_len]
  · exact costIs_eq (assertZeroModRows_cost .mers hw _ bias)
      (by simp only [List.length_append, nafMersRows_len])

theorem assertScaled_elab {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word w)
    (rows : List (Word w)) (bias : ℤ) :
    ElabSpec (assertScaled hw c k rows bias) (assertScaledElab w c rows.length bias) := by
  unfold assertScaled assertScaledElab
  split
  · refine ElabSpec.eq (ElabSpec.bind (evalMersRows_elab _ _) fun z =>
      ElabSpec.eq (l₂ := assertZeroModRowsElab .mers w
        (rows.length + nafMersRowCount w (plan w).a + nafMersRowCount w (plan w).b) bias)
        (assertZeroModRows_elab .mers hw _ bias)
        (by simp only [List.length_append, nafMersRows_len])) ?_
    simp only [nafMersRows_len]
  · exact ElabSpec.eq (assertZeroModRows_elab .mers hw _ bias)
      (by simp only [List.length_append, nafMersRows_len])

theorem assertScaled_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word w)
    (rows : List (Word w)) (bias : ℤ) (hk : aff → GF2Core.AffineW k)
    (hrows : aff → ∀ x ∈ rows, GF2Core.AffineW x) :
    Checked aff (assertScaled hw c k rows bias) (fun _ => True) := by
  unfold assertScaled
  split
  · refine Checked.bind (evalMersRows_checked _ 0 fun h => affine_nafMersRows _ (hk h)) fun z hz =>
      assertZeroModRows_checked .mers hw _ bias fun h x hx => ?_
    simp only [List.mem_append] at hx
    rcases hx with ((hx|hx)|hx)
    · exact hrows h x hx
    · exact affine_nafMersRows _ (hz h) x hx
    · exact affine_nafMersRows _ (hk h) x hx
  · refine assertZeroModRows_checked .mers hw _ bias fun h x hx => ?_
    rcases List.mem_append.mp hx with hx|hx
    · exact hrows h x hx
    · exact affine_nafMersRows _ (hk h) x hx

theorem assertScaled_safe {n w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word w)
    (rows : List (Word w)) (bias : ℤ) (hk : ReadsW n k)
    (hrows : ∀ x ∈ rows, ReadsW n x) :
    Safe n (assertScaled hw c k rows bias) (fun _ _ => True) := by
  unfold assertScaled
  split
  · refine Safe.bind (evalMersRows_safe _ 0 (reads_nafMersRows _ hk)) fun m hm z hz =>
      assertZeroModRows_safe .mers hw _ bias fun x hx => ?_
    simp only [List.mem_append] at hx
    rcases hx with ((hx|hx)|hx)
    · exact fun i hi => (hrows x hx i hi).mono hm
    · exact reads_nafMersRows _ hz x hx
    · exact fun i hi => (reads_nafMersRows _ hk x hx i hi).mono hm
  · refine assertZeroModRows_safe .mers hw _ bias fun x hx => ?_
    rcases List.mem_append.mp hx with hx|hx
    · exact hrows x hx
    · exact reads_nafMersRows _ hk x hx

private theorem factor_congr (env : Environment K) {w c : ℕ} (hw : 1 ≤ w) (hg : good w c)
    (k z : Word w) (rows : List (Word w)) (bias : ℤ)
    (hz : (wordVal env z : ℤ) ≡ listWordSum env (nafMersRows (plan w).p k) - 0
      [ZMOD (modVal .mers w : ℤ)]) :
    listWordSum env (rows ++ nafMersRows (plan w).a z ++ nafMersRows (plan w).b k) - bias ≡
      listWordSum env (rows ++ nafMersRows c k) - bias [ZMOD (modVal .mers w : ℤ)] := by
  rw [sub_zero] at hz
  have hp := hz.trans (listWordSum_nafMersRows env hw (plan w).p k)
  have ha := (listWordSum_nafMersRows env hw (plan w).a z).trans
    (hp.mul_left ((plan w).a : ℤ))
  have hb := listWordSum_nafMersRows env hw (plan w).b k
  have hc := (hg.2.mul_right (wordVal env k : ℤ)).trans
    (listWordSum_nafMersRows env hw c k).symm
  rw [add_mul, mul_assoc] at hc
  simp only [listWordSum_append, add_assoc]
  exact (((ha.add hb).trans hc).add_left _).sub_right _

theorem assertScaled_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word w)
    (rows : List (Word w)) (bias : ℤ) :
    soundJudge env (assertScaled hw c k rows bias) (fun _ =>
      (modVal .mers w : ℤ) ∣ (listWordSum env (rows ++ nafMersRows c k) - bias)) := by
  unfold assertScaled
  split
  · rename_i hg
    refine soundJudge.bind (evalMersRows_sound env hw _ 0) fun z hz =>
      soundJudge.weaken (assertZeroModRows_sound .mers env hw _ bias) fun _ hd => ?_
    exact Int.modEq_zero_iff_dvd.mp ((factor_congr env hw hg k z rows bias hz).symm.trans
      (Int.modEq_zero_iff_dvd.mpr hd))
  · exact assertZeroModRows_sound .mers env hw _ bias

theorem assertScaled_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (c : ℕ) (k : Word w) (rows : List (Word w)) (bias : ℤ)
    (hd : (modVal .mers w : ℤ) ∣ (listWordSum env.toEnvironment (rows ++ nafMersRows c k) - bias)) :
    completeJudge env (assertScaled hw c k rows bias) (fun _ => True) := by
  unfold assertScaled
  split
  · rename_i hg
    refine completeJudge.bind (evalMersRows_complete env hw _ 0) fun z hz =>
      assertZeroModRows_complete .mers env hw _ bias ?_
    exact Int.modEq_zero_iff_dvd.mp ((factor_congr env.toEnvironment hw hg k z rows bias hz).trans
      (Int.modEq_zero_iff_dvd.mpr hd))
  · exact assertZeroModRows_complete .mers env hw _ bias hd

end Solution.BabyJubJubScalarMulGF2.GF2RnsVec
