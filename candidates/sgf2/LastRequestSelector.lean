import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.Eight63OutputMetadata
import Solution.BabyJubJubScalarMulGF2.LastRequestLookup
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
import Solution.BabyJubJubScalarMulGF2.Sparse63LookupCells
import Solution.BabyJubJubScalarMulGF2.Sparse63SelectedSlices
import Solution.BabyJubJubScalarMulGF2.SparseGrid
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def eight63SelectedCellPrefix (T : Eight63Table) (out : Vector (Vector (Word 16) 275) 16)
    (r c : ℕ) (hr : r < 63) (hc : c < 1100) : Wire :=
  ((out[r/4]'(by omega))[c/4]'(by omega))[4*(r%4)+c%4]'(by omega) + T[7][c]

theorem eight63SelectedCellPrefix_result (e : Environment K) (T : Eight63Table) (f : Eight63Flags)
    (out : Vector (Vector (Word 16) 275) 16)
    (h : sparseGridResult e (eight63TablesPrefix T) (eight63Reqs f) out)
    (r c : ℕ) (hr : r < 63) (hc : c < 1100) :
    (eight63SelectedCellPrefix T out r c hr hc).eval e =
      ((f[r][0]).eval e * (T[0][c] + T[7][c]).eval e + (f[r][4]).eval e * (T[4][c] + T[7][c]).eval e) +
      ((f[r][1]).eval e * (T[1][c] + T[7][c]).eval e + (f[r][5]).eval e * (T[5][c] + T[7][c]).eval e) +
      ((f[r][2]).eval e * (T[2][c] + T[7][c]).eval e + (f[r][6]).eval e * (T[6][c] + T[7][c]).eval e) +
      (f[r][3]).eval e * (T[3][c] + T[7][c]).eval e + (T[7][c]).eval e := by
  have htab : (eight63TablesPrefix T)[c/4]'(by omega) = (eight63Tables T)[c/4]'(by omega) :=
    eight63TablesPrefix_get T (c/4) (by omega)
  have hh := tileResult_at e _ _ _ _ _ (by
      have hh0 := h (r/4) (by omega) (c/4) (by omega)
      simpa only [htab] using hh0) ⟨r%4, by omega⟩ ⟨c%4, by omega⟩
  have a0 := eight63Reqs_first_cell f r 0 hr (by omega)
  have a1 := eight63Reqs_first_cell f r 1 hr (by omega)
  have a2 := eight63Reqs_first_cell f r 2 hr (by omega)
  have a3 := eight63Reqs_first_cell f r 3 hr (by omega)
  have b0 := eight63Reqs_second_cell f r 0 hr (by omega)
  have b1 := eight63Reqs_second_cell f r 1 hr (by omega)
  have b2 := eight63Reqs_second_cell f r 2 hr (by omega)
  have bp := eight63Reqs_second_pad f r hr
  have x0 := eight63Tables_first_cell T c 0 (by omega) (by omega)
  have x1 := eight63Tables_first_cell T c 1 (by omega) (by omega)
  have x2 := eight63Tables_first_cell T c 2 (by omega) (by omega)
  have x3 := eight63Tables_first_cell T c 3 (by omega) (by omega)
  have y0 := eight63Tables_second_cell T c 0 (by omega) (by omega)
  have y1 := eight63Tables_second_cell T c 1 (by omega) (by omega)
  have y2 := eight63Tables_second_cell T c 2 (by omega) (by omega)
  have yp := eight63Tables_second_pad T c (by omega)
  simp only [tileIndex, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.isValue, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, Nat.zero_add] at hh a0 a1 a2 a3 b0 b1 b2 bp x0 x1 x2 x3 y0 y1 y2 yp
  simp only [Fin.getElem_fin, Fin.val_ofNat] at hh
  norm_num at hh
  simp only [eight63SelectedCellPrefix, Expression.eval]
  rw [hh, a0, b0, x0, y0, a1, b1, x1, y1, a2, b2, x2, y2, a3, bp, x3, yp]
  simp [Expression.eval]

theorem eight63SelectedCellPrefix_oneHot (e : Environment K) (T : Eight63Table) (f : Eight63Flags)
    (out : Vector (Vector (Word 16) 275) 16)
    (h : sparseGridResult e (eight63TablesPrefix T) (eight63Reqs f) out)
    (r c d : ℕ) (hr : r < 63) (hc : c < 1100) (hd : d < 8)
    (hf : ∀ p (hp : p < 8), (f[r][p]).eval e = if p = d then 1 else 0) :
    (eight63SelectedCellPrefix T out r c hr hc).eval e = (T[d][c]).eval e := by
  rw [eight63SelectedCellPrefix_result e T f out h r c hr hc]
  interval_cases d <;> simp [Expression.eval, hf] <;> ring_nf <;> simp [show (2 : K) = 0 by decide]

def eight63SelectedWordPrefix (T : Eight63Table) (signs : Word 63)
    (out : Vector (Vector (Word 16) 275) 16) (r : ℕ) (hr : r < 63) : Word 1134 :=
  Vector.ofFn fun c =>
    if h : c.val < 1100 then
      eight63SelectedCellPrefix T out r c.val hr h +
        (if 550 ≤ c.val ∧ c.val < 1100 then signs[r] else 0)
    else 0

theorem eight63SelectedWordPrefix_correct (e : Environment K) (T : Eight63Table) (f : Eight63Flags)
    (signs : Word 63) (out : Vector (Vector (Word 16) 275) 16)
    (h : sparseGridResult e (eight63TablesPrefix T) (eight63Reqs f) out)
    (r c d : ℕ) (hr : r < 63) (hc : c < 1100) (hd : d < 8)
    (hf : ∀ p (hp : p < 8), (f[r][p]).eval e = if p = d then 1 else 0) :
    ((eight63SelectedWordPrefix T signs out r hr)[c]).eval e =
      (T[d][c]).eval e + (if 550 ≤ c ∧ c < 1100 then signs[r].eval e else 0) := by
  rw [eight63SelectedWordPrefix, Vector.getElem_ofFn]
  simp only [dif_pos hc]
  change (eight63SelectedCellPrefix T out r c hr hc).eval e +
    (if 550 ≤ c ∧ c < 1100 then signs[r] else (0 : Wire)).eval e = _
  rw [eight63SelectedCellPrefix_oneHot e T f out h r c d hr hc hd hf]
  by_cases hcol : 550 ≤ c ∧ c < 1100 <;> simp [hcol, Expression.eval]

def lastRequestSelector (T : Eight63Table) (flags : Eight63Flags) (signs : Word 63) :
    Circuit K (Vector (Word 1134) 63) := do
  let out ← lastRequestLookup T flags
  pure (Vector.ofFn fun r => eight63SelectedWordPrefix T signs out r.val r.isLt)

theorem lastRequestSelector_cost (T : Eight63Table) (flags : Eight63Flags) (signs : Word 63) :
    CostIs (lastRequestSelector T flags signs) ⟨216889,216889⟩ := by
  unfold lastRequestSelector
  exact costIs_eq (CostIs.bind (lastRequestLookup_cost T flags) fun _ => CostIs.pure _) rfl

theorem lastRequestSelector_sound (e : Environment K) (T : Eight63Table) (flags : Eight63Flags)
    (signs : Word 63) (h549 : ∀ d : Fin 8, T[d.val][549] = 0)
    (h1099 : ∀ d : Fin 8, T[d.val][1099] = 0) :
    soundJudge e (lastRequestSelector T flags signs) (Eight63PortFacts e T flags signs) := by
  unfold lastRequestSelector
  apply soundJudge.bind (lastRequestLookup_sound e T flags h549 h1099)
  intro out h
  apply soundJudge.pure
  intro r c d hr hc hd hf
  simpa using eight63SelectedWordPrefix_correct e T flags signs out h r c d hr hc hd hf

theorem lastRequestSelector_complete (e : ProverEnvironment K) (T : Eight63Table) (flags : Eight63Flags)
    (signs : Word 63) (h549 : ∀ d : Fin 8, T[d.val][549] = 0)
    (h1099 : ∀ d : Fin 8, T[d.val][1099] = 0) :
    completeJudge e (lastRequestSelector T flags signs) (Eight63PortFacts e.toEnvironment T flags signs) := by
  unfold lastRequestSelector
  apply completeJudge.bind (lastRequestLookup_complete e T flags h549 h1099)
  intro out h
  apply completeJudge.pure
  intro r c d hr hc hd hf
  simpa using eight63SelectedWordPrefix_correct e.toEnvironment T flags signs out h r c d hr hc hd hf

theorem eight63SelectedWordPrefix_affine (T : Eight63Table) (signs : Word 63)
    (out : Vector (Vector (Word 16) 275) 16) (r : ℕ) (hr : r < 63)
    (ht : GF2Core.AffineW T[7]) (hs : GF2Core.AffineW signs)
    (ho : LastRequestLookupAffine out) :
    GF2Core.AffineW (eight63SelectedWordPrefix T signs out r hr) := by
  intro c hc
  simp only [eight63SelectedWordPrefix, Vector.getElem_ofFn]
  by_cases hc1100 : c < 1100
  · simp only [dif_pos hc1100]
    have hcell : Affine (eight63SelectedCellPrefix T out r c hr hc1100) := by
      simp only [eight63SelectedCellPrefix]
      exact affine_add (ho _ (by omega) _ (by omega) _ (by omega)) (ht _ hc)
    apply affine_add hcell
    split
    · exact hs _ hr
    · exact affine_const _
  · simp only [dif_neg hc1100]
    exact affine_const _

theorem eight63SelectedWordPrefix_reads (k : ℕ) (T : Eight63Table) (signs : Word 63)
    (out : Vector (Vector (Word 16) 275) 16) (r : ℕ) (hr : r < 63)
    (ht : ReadsW k T[7]) (hs : ReadsW k signs)
    (ho : LastRequestLookupReads k out) :
    ReadsW k (eight63SelectedWordPrefix T signs out r hr) := by
  intro c hc
  simp only [eight63SelectedWordPrefix, Vector.getElem_ofFn]
  by_cases hc1100 : c < 1100
  · simp only [dif_pos hc1100]
    have hcell : Reads k (eight63SelectedCellPrefix T out r c hr hc1100) := by
      simp only [eight63SelectedCellPrefix]
      exact Reads.add (ho _ (by omega) _ (by omega) _ (by omega)) (ht _ hc)
    apply Reads.add hcell
    split
    · exact hs _ hr
    · exact Reads.const k _
  · simp only [dif_neg hc1100]
    exact Reads.const k _

theorem eight63SelectedWordsPrefix_affine (T : Eight63Table) (signs : Word 63)
    (out : Vector (Vector (Word 16) 275) 16)
    (ht : GF2Core.AffineW T[7]) (hs : GF2Core.AffineW signs)
    (ho : LastRequestLookupAffine out) :
    ∀ r (hr : r < 63), GF2Core.AffineW
      ((Vector.ofFn fun r : Fin 63 => eight63SelectedWordPrefix T signs out r.val r.isLt)[r]) := by
  intro r hr
  simp only [Vector.getElem_ofFn]
  exact eight63SelectedWordPrefix_affine T signs out r hr ht hs ho

theorem eight63SelectedWordsPrefix_reads (k : ℕ) (T : Eight63Table) (signs : Word 63)
    (out : Vector (Vector (Word 16) 275) 16)
    (ht : ReadsW k T[7]) (hs : ReadsW k signs)
    (ho : LastRequestLookupReads k out) :
    ∀ r (hr : r < 63), ReadsW k
      ((Vector.ofFn fun r : Fin 63 => eight63SelectedWordPrefix T signs out r.val r.isLt)[r]) := by
  intro r hr
  simp only [Vector.getElem_ofFn]
  exact eight63SelectedWordPrefix_reads k T signs out r hr ht hs ho

theorem lastRequestSelector_checked {aff : Prop} (T : Eight63Table) (flags : Eight63Flags) (signs : Word 63)
    (ht : aff → ∀ i (hi : i < 8), GF2Core.AffineW T[i])
    (hf : aff → ∀ i (hi : i < 63), GF2Core.AffineW flags[i])
    (hs : aff → GF2Core.AffineW signs) :
    Checked aff (lastRequestSelector T flags signs) Eight63WordsAffine := by
  unfold lastRequestSelector
  refine Checked.bind (lastRequestLookup_checked T flags ht hf) fun out ho => ?_
  apply Checked.pure
  intro h
  exact eight63SelectedWordsPrefix_affine T signs out (ht h 7 (by omega)) (hs h) (ho h)

theorem lastRequestSelector_safe {k : Nat} (T : Eight63Table) (flags : Eight63Flags) (signs : Word 63)
    (ht : ∀ i (hi : i < 8), ReadsW k T[i])
    (hf : ∀ i (hi : i < 63), ReadsW k flags[i]) (hs : ReadsW k signs) :
    Safe k (lastRequestSelector T flags signs) Eight63WordsReads := by
  unfold lastRequestSelector
  refine Safe.bind (lastRequestLookup_safe T flags ht hf) fun n hn out ho => ?_
  apply Safe.pure
  intro m hm
  exact eight63SelectedWordsPrefix_reads m T signs out ((ht 7 (by omega)).mono (by omega))
    (hs.mono (by omega)) (fun i hi j hj => (ho i hi j hj).mono (by omega))

theorem lastRequestSelector_elab (T : Eight63Table) (flags : Eight63Flags) (signs : Word 63) :
    ElabSpec (lastRequestSelector T flags signs) 216889 := by
  unfold lastRequestSelector
  exact (ElabSpec.bind (lastRequestLookup_elab T flags) fun _ => ElabSpec.pure _).eq (by omega)
end GF2BatchTileTree
