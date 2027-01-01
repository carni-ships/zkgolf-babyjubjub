import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsKara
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
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara

/- Merge the quotient high row with the signed Fermat product.
The split and direct coefficient plans have the same interface. -/
namespace Combo

def high (w c : ℕ) : ℕ :=
  if SplitFerm.good w c then (SplitFerm.plan w c).h else 2^w+1 - c%(2^w+1)

abbrev good (w c : ℕ) : Prop :=
  Joint.valid w (high w c) ∧ (SplitFerm.good w c ∨ 2 ≤ c%(2^w+1) ∧ c%(2^w+1) < 2^w)

def coeffRows {w : ℕ} (c : ℕ) (k z : Word (w+1)) : List (Word w) :=
  if SplitFerm.good w c then SplitFerm.remaining c k z else nafFermRows c k

def coeffCount (w c : ℕ) :=
  if SplitFerm.good w c then SplitFerm.length w c else nafFermRowCount w c

def aux {w : ℕ} (c : ℕ) (k : Word (w+1)) : Circuit K (Word (w+1)) :=
  if SplitFerm.good w c then SplitFerm.raw (SplitFerm.first c k) else pure k

def auxCount (w c : ℕ) :=
  if SplitFerm.good w c then SplitFerm.rawCount w (SplitFerm.size w c) else 0

def offset (w c : ℕ) : ℤ :=
  if SplitFerm.good w c then SplitFerm.correction w c else 0

theorem coeff_len {w : ℕ} (c : ℕ) (k z : Word (w+1)) :
    (coeffRows c k z).length = coeffCount w c := by
  unfold coeffRows coeffCount
  split
  · exact SplitFerm.remaining_len c k z
  · exact nafFermRows_len c k

theorem coeff_cons {w c : ℕ} (hg : good w c) (k z : Word (w+1)) :
    coeffRows c k z = bitScaleWord w k[w] (high w c) :: (coeffRows c k z).tail := by
  by_cases h : SplitFerm.good w c
  · simp only [coeffRows, high, if_pos h, SplitFerm.remaining, List.tail_cons]
  obtain ⟨h₁,h₂⟩ := hg.2.resolve_left h
  simp only [coeffRows, high, if_neg h, nafFermRows]
  split_ifs <;> first | rfl | omega

theorem coeff_affine {w : ℕ} (c : ℕ) {k z : Word (w+1)} (hk : GF2Core.AffineW k) (hz : GF2Core.AffineW z) :
    ∀ x ∈ coeffRows c k z, GF2Core.AffineW x := by
  unfold coeffRows
  split
  · exact SplitFerm.remaining_affine c hk hz
  · exact affine_nafFermRows _ hk

theorem coeff_reads {w n : ℕ} (c : ℕ) {k z : Word (w+1)} (hk : ReadsW n k) (hz : ReadsW n z) :
    ∀ x ∈ coeffRows c k z, ReadsW n x := by
  unfold coeffRows
  split
  · exact SplitFerm.remaining_reads c hk hz
  · exact reads_nafFermRows _ hk

theorem aux_cost {w : ℕ} (c : ℕ) (k : Word (w+1)) :
    CostIs (aux c k) ⟨auxCount w c, auxCount w c⟩ := by
  unfold aux auxCount
  split
  · exact costIs_eq (SplitFerm.raw_cost _) (by simp only [SplitFerm.first_len])
  · exact CostIs.pure _

theorem aux_elab {w : ℕ} (c : ℕ) (k : Word (w+1)) :
    ElabSpec (aux c k) (auxCount w c) := by
  unfold aux auxCount
  split
  · exact ElabSpec.eq (SplitFerm.raw_elab _) (by simp only [SplitFerm.first_len])
  · exact ElabSpec.pure _

theorem aux_checked {aff : Prop} {w : ℕ} (c : ℕ) (k : Word (w+1)) (hk : aff → GF2Core.AffineW k) :
    Checked aff (aux c k) GF2Core.AffineW := by
  unfold aux
  split
  · exact SplitFerm.raw_checked _ (fun h => SplitFerm.first_affine c (hk h))
  · exact Checked.pure _ hk

theorem aux_safe {w n : ℕ} (c : ℕ) (k : Word (w+1)) (hk : ReadsW n k) :
    Safe n (aux c k) (fun m z => ReadsW m z) := by
  unfold aux
  split
  · exact SplitFerm.raw_safe _ (SplitFerm.first_reads c hk)
  · exact Safe.pure _ (fun _ hm => hk.mono hm)

theorem aux_sound (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word (w+1)) :
    soundJudge e (aux c k) (fun z => listWordSum e (coeffRows c k z) ≡
      listWordSum e (nafFermRows c k) + offset w c [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold aux coeffRows offset
  split
  · rename_i hg
    exact soundJudge.weaken (SplitFerm.raw_sound e hw _) (SplitFerm.congr_rows e hw hg k)
  · exact soundJudge.pure _ (by rw [add_zero])

theorem aux_complete (e : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word (w+1)) :
    completeJudge e (aux c k) (fun z => listWordSum e.toEnvironment (coeffRows c k z) ≡
      listWordSum e.toEnvironment (nafFermRows c k) + offset w c [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold aux coeffRows offset
  split
  · rename_i hg
    exact completeJudge.weaken (SplitFerm.raw_complete e hw _) (SplitFerm.congr_rows e.toEnvironment hw hg k)
  · exact completeJudge.pure _ (by rw [add_zero])

def comboRows {w : ℕ} (c : ℕ) (a b k : Word (w+1)) : Circuit K (List (Word w)) := do
  let z ← aux c k
  if good w c then do
    let rs ← Joint.mixedRows (high w c) k[w] a b
    return rs ++ (coeffRows c k z).tail
  else do
    let rs ← signedMulFermRows a b
    return rs ++ coeffRows c k z

def comboCount (w c : ℕ) :=
  signedMulFermRowCount w + (if good w c then coeffCount w c - 1 else coeffCount w c)

def comboBias (w c : ℕ) : ℤ := signedMulFermBias w + offset w c + (if good w c then Joint.adjust w (high w c) else 0)

def comboCost (w c : ℕ) : Count :=
  (⟨auxCount w c, auxCount w c⟩ : Count) + (⟨4,4⟩ : Count)

def comboElab (w c : ℕ) : ℕ := auxCount w c + 4

theorem comboRows_output_len {w : ℕ} (c : ℕ) (a b k : Word (w+1)) (n : ℕ) :
    ((comboRows c a b k).output n).length = comboCount w c := by
  unfold comboRows comboCount
  simp only [Circuit.bind_output_eq]
  split <;> simp only [Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_append,
    Joint.mixedRows_output_len, signedMulFermRows_output_len, List.length_tail, coeff_len]

theorem comboRows_cost {w : ℕ} (c : ℕ) (a b k : Word (w+1)) :
    CostIs (comboRows c a b k) (comboCost w c) := by
  unfold comboRows comboCost
  refine CostIs.bind (aux_cost c k) fun z => ?_
  split
  · exact CostIs.bind (Joint.mixedRows_cost _ _ a b) fun _ => CostIs.pure _
  · exact CostIs.bind (signedMulFermRows_cost a b) fun _ => CostIs.pure _

theorem comboRows_elab {w : ℕ} (c : ℕ) (a b k : Word (w+1)) :
    ElabSpec (comboRows c a b k) (comboElab w c) := by
  unfold comboRows comboElab
  refine ElabSpec.bind (aux_elab c k) fun z => ?_
  split
  · exact ElabSpec.bind (Joint.mixedRows_elab _ _ a b) fun _ => ElabSpec.pure _
  · exact ElabSpec.bind (signedMulFermRows_elab a b) fun _ => ElabSpec.pure _

theorem comboRows_checked {aff : Prop} {w : ℕ} (c : ℕ) (a b k : Word (w+1))
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hk : aff → GF2Core.AffineW k) :
    Checked aff (comboRows c a b k) (fun rs => ∀ x ∈ rs, GF2Core.AffineW x) := by
  unfold comboRows
  refine Checked.bind (aux_checked c k hk) fun z hz => ?_
  split
  · refine Checked.bind (Joint.mixedRows_checked _ _ a b (fun h => hk h w (by omega)) ha hb) fun rs hr =>
      Checked.pure _ (fun h x hx => ?_)
    rcases List.mem_append.mp hx with hx|hx
    · exact (hr h).2 x hx
    · exact coeff_affine c (hk h) (hz h) x (List.mem_of_mem_tail hx)
  · refine Checked.bind (signedMulFermRows_checked a b ha hb) fun rs hr =>
      Checked.pure _ (fun h x hx => ?_)
    rcases List.mem_append.mp hx with hx|hx
    · exact (hr h).2 x hx
    · exact coeff_affine c (hk h) (hz h) x hx

theorem comboRows_safe {n w : ℕ} (c : ℕ) (a b k : Word (w+1))
    (ha : ReadsW n a) (hb : ReadsW n b) (hk : ReadsW n k) :
    Safe n (comboRows c a b k) (fun j rs => ∀ x ∈ rs, ReadsW j x) := by
  unfold comboRows
  refine Safe.bind (aux_safe c k hk) fun m hm z hz => ?_
  split
  · refine Safe.bind (Joint.mixedRows_safe _ _ a b ((hk w (by omega)).mono hm)
      (ha.mono hm) (hb.mono hm)) fun j hj rs hr => Safe.pure _ (fun l hl x hx => ?_)
    rcases List.mem_append.mp hx with hx|hx
    · exact (hr.2 x hx).mono hl
    · exact (coeff_reads c (hk.mono hm) hz x (List.mem_of_mem_tail hx)).mono (hj.trans hl)
  · refine Safe.bind (signedMulFermRows_safe a b (ha.mono hm) (hb.mono hm)) fun j hj rs hr =>
      Safe.pure _ (fun l hl x hx => ?_)
    rcases List.mem_append.mp hx with hx|hx
    · exact (hr.2 x hx).mono hl
    · exact (coeff_reads c (hk.mono hm) hz x hx).mono (hj.trans hl)

private theorem fused_congr (e : Environment K) {w c : ℕ} (hg : good w c) (a b k z : Word (w+1))
    (rs : List (Word w))
    (hz : listWordSum e (coeffRows c k z) ≡ listWordSum e (nafFermRows c k) + offset w c [ZMOD (modVal .ferm w : ℤ)])
    (hr : listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b + signedMulFermBias w +
      wordVal e (bitScaleWord w k[w] (high w c)) + Joint.adjust w (high w c) [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum e (rs ++ (coeffRows c k z).tail) ≡ (wordVal e a : ℤ) * wordVal e b +
      listWordSum e (nafFermRows c k) + comboBias w c [ZMOD (modVal .ferm w : ℤ)] := by
  rw [coeff_cons hg k z, listWordSum] at hz
  rw [listWordSum_append, comboBias, if_pos hg]
  refine (hr.add_right _).trans ?_
  convert hz.add_left ((wordVal e a : ℤ) * wordVal e b + signedMulFermBias w + Joint.adjust w (high w c)) using 1 <;> ring

private theorem separate_congr (e : Environment K) {w c : ℕ} (hg : ¬ good w c) (a b k z : Word (w+1))
    (rs : List (Word w))
    (hz : listWordSum e (coeffRows c k z) ≡ listWordSum e (nafFermRows c k) + offset w c [ZMOD (modVal .ferm w : ℤ)])
    (hr : listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b + signedMulFermBias w [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum e (rs ++ coeffRows c k z) ≡ (wordVal e a : ℤ) * wordVal e b +
      listWordSum e (nafFermRows c k) + comboBias w c [ZMOD (modVal .ferm w : ℤ)] := by
  rw [listWordSum_append, comboBias, if_neg hg]
  convert hr.add hz using 1 <;> ring

theorem comboRows_sound (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1)) :
    soundJudge e (comboRows c a b k) (fun rs => listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b +
      listWordSum e (nafFermRows c k) + comboBias w c [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold comboRows
  refine soundJudge.bind (aux_sound e hw c k) fun z hz => ?_
  split
  · rename_i hg
    exact soundJudge.bind (Joint.mixedRows_sound e hw hg.1 _ a b) fun rs hr =>
      soundJudge.pure _ (fused_congr e hg a b k z rs hz hr.2)
  · rename_i hg
    exact soundJudge.bind (signedMulFermRows_sound e hw a b) fun rs hr =>
      soundJudge.pure _ (separate_congr e hg a b k z rs hz hr.2)

theorem comboRows_complete (e : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1)) :
    completeJudge e (comboRows c a b k) (fun rs => listWordSum e.toEnvironment rs ≡
      (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b + listWordSum e.toEnvironment (nafFermRows c k) +
      comboBias w c [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold comboRows
  refine completeJudge.bind (aux_complete e hw c k) fun z hz => ?_
  split
  · rename_i hg
    exact completeJudge.bind (Joint.mixedRows_complete e hw hg.1 _ a b) fun rs hr =>
      completeJudge.pure _ (fused_congr e.toEnvironment hg a b k z rs hz hr.2)
  · rename_i hg
    exact completeJudge.bind (signedMulFermRows_complete e hw a b) fun rs hr =>
      completeJudge.pure _ (separate_congr e.toEnvironment hg a b k z rs hz hr.2)

end Combo
end Solution.BabyJubJubScalarMulGF2.GF2RnsVec
