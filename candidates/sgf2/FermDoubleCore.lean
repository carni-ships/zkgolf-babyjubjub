import Solution.BabyJubJubScalarMulGF2.BitOneCombo
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.OneProductCheck

namespace Solution.BabyJubJubScalarMulGF2.FermDouble
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsNaf GF2RnsKara GF2RnsVec LowWordTarget

def row {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) : Word w :=
  setBit (notWord (shl1Trunc (vpop a))) 0 ((vpop a)[w-1]'(by omega))

theorem row_value (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    wordVal env (row hw a) + 1 = wordVal env (notWord (shl1Trunc (vpop a))) +
      (((vpop a)[w-1]'(by omega)).eval env).val := by
  have h := wordVal_setBit env (w := w) (j := 0) (by omega)
    (notWord (shl1Trunc (vpop a))) ((vpop a)[w-1]'(by omega))
  have hz : ((notWord (shl1Trunc (vpop a)))[0]'(by omega)).eval env = 1 := by
    simp [notWord, shl1Trunc, Expression.eval]
  rw [hz] at h
  simpa [row, show (1 : K).val = 1 by decide] using h

theorem row_semantics (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    (wordVal env (row hw a) : ℤ) + 2 * ((a[w].eval env).val : ℤ) + 3 ≡
      -2 * (wordVal env a : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have hr := row_value env hw a
  have hn := wordVal_notWord env (shl1Trunc (vpop a))
  have hs := wordVal_shl1Trunc env hw (vpop a)
  have hv : wordVal env (vpop a) = wordVal env a.pop := wordVal_ext env (fun i hi => by simp [vpop])
  have hp := wordVal_pop env a
  rw [← hv] at hp
  rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
  refine ⟨-2 * ((a[w].eval env).val : ℤ) - (((vpop a)[w-1]'(by omega)).eval env).val - 1, ?_⟩
  zify at hr hn hs hp
  push_cast at *
  nlinarith

theorem row_affine {w : ℕ} (hw : 1 ≤ w) {a : Word (w+1)} (ha : GF2Core.AffineW a) : GF2Core.AffineW (row hw a) := by
  have hlo : GF2Core.AffineW (vpop a) := by
    intro i hi; simpa [vpop] using ha i (by omega)
  have hb : Affine ((vpop a)[w-1]'(by omega)) := by simpa [vpop] using ha (w-1) (by omega)
  exact affine_setBit (affine_notWord (affine_shl1Trunc hlo)) hb

theorem row_reads {n w : ℕ} (hw : 1 ≤ w) {a : Word (w+1)} (ha : ReadsW n a) : ReadsW n (row hw a) := by
  have hlo : ReadsW n (vpop a) := by
    intro i hi; simpa [vpop] using ha i (by omega)
  have hb : Reads n ((vpop a)[w-1]'(by omega)) := by simpa [vpop] using ha (w-1) (by omega)
  exact reads_setBit (reads_notWord (reads_shl1Trunc hlo)) hb

def eligible (w c : ℕ) : Prop :=
  2 ≤ w ∧ Combo.good w c ∧
 (Joint.base w (Combo.high w c)).testBit 1 = false ∧
 (Joint.alt w (Combo.high w c)).testBit 1 = false

instance (w c : ℕ) : Decidable (eligible w c) := by
  unfold eligible
  infer_instance

def extraBits (w c : ℕ) : ℕ := if eligible w c then 0 else 2

def newBase (w : ℕ) : ℕ := if w = 7 ∨ w = 25 then 1 else 0

def special (w c : ℕ) : Prop := (w = 7 ∨ w = 13 ∨ w = 16 ∨ w = 25) ∧ OneProduct.good w (newBase w) c
instance (w c : ℕ) : Decidable (special w c) := by unfold special OneProduct.good; infer_instance

def assertionCost (w qc : ℕ) (cb : ℤ) : Count :=
  let c := negModConst .ferm w qc
  let bias := -3 + nafFermBias w c - cb
  if eligible w c then jointCheckCost w c 1 0 bias
  else if special w c then ⟨1,1⟩ + jointCheckCost w c 1 0 (bias + newBase w - Joint.base w (Combo.high w c))
  else jointCheckCost w c 1 2 bias

def assertionElab (w qc : ℕ) : ℕ :=
  let c := negModConst .ferm w qc
  if eligible w c then jointCheckElab w c 1 0
  else if special w c then 1 + jointCheckElab w c 1 0
  else jointCheckElab w c 1 2

def assertion {w : ℕ} (hw : 1 ≤ w) (a b d k : Word (w+1)) (qc : ℕ) (cb : ℤ) : Circuit K Unit :=
  let c := negModConst .ferm w qc
  let bias := -3 + nafFermBias w c - cb
  if eligible w c then BitOne.check hw c d[w] a b k [row hw d] bias
  else if hs : special w c then OneProduct.check hs.2.1 (newBase w) c d[w] a b k [row hw d] bias
  else jointCheck hw c a b k [row hw d] [d[w], d[w]] bias

theorem assertion_cost {w : ℕ} (hw : 1 ≤ w) (a b d k : Word (w+1)) (qc : ℕ) (cb : ℤ) :
    CostIs (assertion hw a b d k qc cb) (assertionCost w qc cb) := by
  unfold assertion assertionCost
  dsimp only
  split <;> try simp_all only [if_true, if_false, List.length_cons, List.length_nil, zero_add]
  · exact BitOne.check_cost hw _ _ a b k _ _
  · split <;> try simp_all only [if_true, if_false, List.length_cons, List.length_nil, zero_add]
    · exact OneProduct.check_cost _ _ _ _ a b k _ _
    · exact jointCheck_cost hw _ a b k _ _ _

theorem assertion_elab {w : ℕ} (hw : 1 ≤ w) (a b d k : Word (w+1)) (qc : ℕ) (cb : ℤ) :
    ElabSpec (assertion hw a b d k qc cb) (assertionElab w qc) := by
  unfold assertion assertionElab
  dsimp only
  split <;> try simp_all only [if_true, if_false, List.length_cons, List.length_nil, zero_add]
  · exact BitOne.check_elab hw _ _ a b k _ _
  · split <;> try simp_all only [if_true, if_false, List.length_cons, List.length_nil, zero_add]
    · exact OneProduct.check_elab _ _ _ _ a b k _ _
    · exact jointCheck_elab hw _ a b k _ _ _

theorem assertion_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (a b d k : Word (w+1)) (qc : ℕ) (cb : ℤ)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hd : aff → GF2Core.AffineW d) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertion hw a b d k qc cb) (fun _ => True) := by
  unfold assertion
  dsimp only
  split
  · apply BitOne.check_checked hw _ _ a b k _ _ (fun h => hd h w (by omega)) ha hb hk
    intro h x hx; simp only [List.mem_singleton] at hx; subst x; exact row_affine hw (hd h)
  · split
    · apply OneProduct.check_checked _ _ _ _ a b k _ _ (fun h => hd h w (by omega)) ha hb hk
      intro h x hx; simp only [List.mem_singleton] at hx; subst x; exact row_affine hw (hd h)
    · apply jointCheck_checked hw _ a b k _ _ _ ha hb hk
      · intro h x hx; simp only [List.mem_singleton] at hx; subst x; exact row_affine hw (hd h)
      · intro h x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact hd h w (by omega)

theorem assertion_safe {n w : ℕ} (hw : 1 ≤ w) (a b d k : Word (w+1)) (qc : ℕ) (cb : ℤ)
    (ha : ReadsW n a) (hb : ReadsW n b) (hd : ReadsW n d) (hk : ReadsW n k) :
    Safe n (assertion hw a b d k qc cb) (fun _ _ => True) := by
  unfold assertion
  dsimp only
  split
  · apply BitOne.check_safe hw _ _ a b k _ _ (hd w (by omega)) ha hb hk
    intro x hx; simp only [List.mem_singleton] at hx; subst x; exact row_reads hw hd
  · split
    · apply OneProduct.check_safe _ _ _ _ a b k _ _ (hd w (by omega)) ha hb hk
      intro x hx; simp only [List.mem_singleton] at hx; subst x; exact row_reads hw hd
    · apply jointCheck_safe hw _ a b k _ _ _ ha hb hk
      · intro x hx; simp only [List.mem_singleton] at hx; subst x; exact row_reads hw hd
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact hd w (by omega)

theorem assertion_congr (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (a b d k : Word (w+1))
    (qc : ℕ) (cb va vb vd vk : ℤ)
    (hd : (wordVal e d : ℤ) ≡ vd [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal e k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)]) :
    va * vb + listWordSum e [row hw d] + listWordSum e (nafFermRows (negModConst .ferm w qc) k) +
      ((([d[w],d[w]].map fun x => (x.eval e).val).sum : ℕ) : ℤ) -
      (-3 + nafFermBias w (negModConst .ferm w qc) - cb) ≡
    va * vb - 2*vd - qc*vk + cb [ZMOD (modVal .ferm w : ℤ)] := by
  have hr := (row_semantics e hw d).trans ((hd.mul_left (-2)))
  have hk1 := (listWordSum_nafFermRows e hw (negModConst .ferm w qc) k).trans
    (((negModConst_mod .ferm hw qc).mul hk).add_right _)
  have hx := ((hr.add hk1).add_left (va*vb)).add_right
    (-nafFermBias w (negModConst .ferm w qc) + cb)
  simp only [listWordSum, add_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.cast_add, Nat.cast_zero, add_zero] at ⊢
  convert hx using 1 <;> ring

theorem assertion_sound (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (a b d k : Word (w+1))
    (qc : ℕ) (cb va vb vd vk : ℤ)
    (ha : (wordVal e a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hd : (wordVal e d : ℤ) ≡ vd [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal e k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge e (assertion hw a b d k qc cb)
      (fun _ => (modVal .ferm w : ℤ) ∣ (va*vb - 2*vd - qc*vk + cb)) := by
  unfold assertion
  dsimp only
  split
  · rename_i he
    rcases he with ⟨hw2, hg, hz1, hz2⟩
    refine soundJudge.weaken (BitOne.check_sound e hw2 hg hz1 hz2 _ a b k _ _ va vb ha hb) fun _ h => ?_
    apply Int.modEq_zero_iff_dvd.mp
    apply (assertion_congr e hw a b d k qc cb va vb vd vk hd hk).symm.trans
    apply Int.modEq_zero_iff_dvd.mpr
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_zero, add_zero, two_mul] using h
  · split
    · rename_i hs
      refine soundJudge.weaken (OneProduct.check_sound e hs.2 _ a b k _ _ va vb ha hb) fun _ h => ?_
      apply Int.modEq_zero_iff_dvd.mp
      apply (assertion_congr e hw a b d k qc cb va vb vd vk hd hk).symm.trans
      apply Int.modEq_zero_iff_dvd.mpr
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_zero, add_zero, two_mul] using h
    · refine soundJudge.weaken (jointCheck_sound e hw _ a b k _ _ _ va vb ha hb) fun _ h => ?_
      apply Int.modEq_zero_iff_dvd.mp
      apply (assertion_congr e hw a b d k qc cb va vb vd vk hd hk).symm.trans
      exact Int.modEq_zero_iff_dvd.mpr h

theorem assertion_complete (e : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a b d k : Word (w+1))
    (qc : ℕ) (cb va vb vd vk : ℤ)
    (ha : (wordVal e.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hd : (wordVal e.toEnvironment d : ℤ) ≡ vd [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal e.toEnvironment k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hv : (modVal .ferm w : ℤ) ∣ (va*vb - 2*vd - qc*vk + cb)) :
    completeJudge e (assertion hw a b d k qc cb) (fun _ => True) := by
  unfold assertion
  dsimp only
  split
  · rename_i he
    rcases he with ⟨hw2, hg, hz1, hz2⟩
    apply BitOne.check_complete e hw2 hg hz1 hz2 _ a b k _ _ va vb ha hb
    have h := Int.modEq_zero_iff_dvd.mp ((assertion_congr e.toEnvironment hw a b d k qc cb va vb vd vk hd hk).trans
      (Int.modEq_zero_iff_dvd.mpr hv))
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_zero, add_zero, two_mul] using h
  · split
    · rename_i hs
      apply OneProduct.check_complete e hs.2 _ a b k _ _ va vb ha hb
      have h := Int.modEq_zero_iff_dvd.mp ((assertion_congr e.toEnvironment hw a b d k qc cb va vb vd vk hd hk).trans
        (Int.modEq_zero_iff_dvd.mpr hv))
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_zero, add_zero, two_mul] using h
    · apply jointCheck_complete e hw _ a b k _ _ _ va vb ha hb
      apply Int.modEq_zero_iff_dvd.mp
      exact (assertion_congr e.toEnvironment hw a b d k qc cb va vb vd vk hd hk).trans
        (Int.modEq_zero_iff_dvd.mpr hv)

end Solution.BabyJubJubScalarMulGF2.FermDouble
