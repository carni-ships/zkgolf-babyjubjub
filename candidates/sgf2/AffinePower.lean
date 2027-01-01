import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsMul
import Mathlib.Tactic.LinearCombination

/-!
# Affine products in a power-of-two channel

For A = 2X+u, let N(u,B) complement a word after XOR with bit u.
Modulo 2^w, R(A,B) = (2A+1)B + A + 1 obeys
R(A,B) = 2R(X,B) + N(u,B). Similarly H(A) = A(A+1) satisfies
H(A) = 4H(X) + 2(N(u,X)+1). A triangular carry-save fold handles
the shifted rows, dropping columns beyond the channel width.
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2RnsKara

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul

private def bitAt {w : ℕ} (a : Word w) (i : ℕ) : Wire := a[i]?.getD 0

private theorem bitAt_affine {w : ℕ} {a : Word w} (ha : GF2Core.AffineW a) (i : ℕ) :
    Affine (bitAt a i) := by
  by_cases h : i < w
  · simpa [bitAt, h] using ha i h
  · simp [bitAt, h]; exact affine_const 0

private theorem bitAt_reads {w n : ℕ} {a : Word w} (ha : ReadsW n a) (i : ℕ) :
    Reads n (bitAt a i) := by
  by_cases h : i < w
  · simpa [bitAt, h] using ha i h
  · simp [bitAt, h]; exact Reads.const n 0

private def suffix {w : ℕ} (a : Word w) (i : ℕ) := sliceWord i w a

private theorem suffix_zero {w : ℕ} (a : Word w) : suffix a 0 = a := by
  ext i hi
  simp [suffix, sliceWord]

private theorem suffix_val (e : Environment K) {w : ℕ} (a : Word w) (i : ℕ) :
    wordVal e (suffix a i) = ∑ j ∈ Finset.range w, ((bitAt a (i+j)).eval e).val * 2^j := by
  rw [wordVal_eq_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hl := Finset.mem_range.mp hj
  by_cases h : i+j < w <;> simp [suffix, sliceWord, bitAt, hl, h]

private theorem suffix_step (e : Environment K) {w : ℕ} (a : Word w) (i : ℕ) :
    (wordVal e (suffix a i) : ℤ) =
      2 * wordVal e (suffix a (i+1)) + ((bitAt a i).eval e).val := by
  have h : (∑ j ∈ Finset.range (w+1), ((bitAt a (i+j)).eval e).val * 2^j) =
      wordVal e (suffix a i) := by
    rw [Finset.sum_range_succ, suffix_val]
    have hge : ¬ i + w < w := by omega
    simp [bitAt, hge, Expression.eval]
  rw [← h, Finset.sum_range_succ', suffix_val]
  simp only [Nat.add_zero, pow_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show i + (j + 1) = i + 1 + j by omega, pow_succ]
  ring

private def xnorWord {w : ℕ} (d : Wire) (x : Word w) := notWord (x.map (fun z => d + z))

private theorem xnor_affine {w : ℕ} {d : Wire} {x : Word w}
    (hd : Affine d) (hx : GF2Core.AffineW x) : GF2Core.AffineW (xnorWord d x) := by
  apply affine_notWord
  intro i hi
  simp only [Vector.getElem_map]
  exact affine_add hd (hx i hi)

private theorem xnor_reads {w n : ℕ} {d : Wire} {x : Word w}
    (hd : Reads n d) (hx : ReadsW n x) : ReadsW n (xnorWord d x) := by
  apply reads_notWord
  intro i hi
  simp only [Vector.getElem_map]
  exact hd.add (hx i hi)

private theorem xnor_val (e : Environment K) {w : ℕ} (d : Wire) (x : Word w) :
    (wordVal e (xnorWord d x) : ℤ) ≡
      (2 * ((d.eval e).val : ℤ) - 1) * wordVal e x + ((d.eval e).val : ℤ) - 1 [ZMOD (2:ℤ)^w] := by
  have hz : (wordVal e (xnorWord d x) : ℤ) =
      wordVal e (notWord (x.map (fun z => d + z))) := rfl
  have h := wordVal_notWord e (x.map (fun z => d + z))
  have hn := wordVal_notWord e x
  zify at h hn
  rw [hz, Int.modEq_iff_dvd]
  rcases f2_cases (d.eval e) with hd | hd
  · have he : wordVal e (x.map (fun z => d + z)) = wordVal e x := by
      apply congrArg toNat
      ext i hi
      simp [Expression.eval, hd]
    rw [he] at h
    refine ⟨-1, ?_⟩
    simp [hd]
    linarith
  · have he : wordVal e (x.map (fun z => d + z)) = wordVal e (notWord x) := by
      apply congrArg toNat
      ext i hi
      simp [notWord, Expression.eval, hd]
    rw [he] at h
    have hv : (d.eval e).val = 1 := by rw [hd]; rfl
    refine ⟨0, ?_⟩
    rw [hv, Nat.cast_one]
    linarith


private def stepShift {w : ℕ} (k : ℕ) (r : Word w × Word w) (x : Word w) :
    Circuit K (Word w × Word w) :=
  if h : k < w then csaPow2Shift k h r.1 r.2 (sliceWord 0 (w-k) x) else pure r

private theorem stepShift_cost {w : ℕ} (k : ℕ) (r : Word w × Word w) (x : Word w) :
    CostIs (stepShift k r x) ⟨w-1-k, w-1-k⟩ := by
  unfold stepShift
  split_ifs with h
  · exact csaPow2Shift_cost k h _ _ _
  · rw [show w-1-k = 0 by omega]; exact CostIs.pure _

private theorem stepShift_elab {w : ℕ} (k : ℕ) (r : Word w × Word w) (x : Word w) :
    ElabSpec (stepShift k r x) (w-1-k) := by
  unfold stepShift
  split_ifs with h
  · exact csaPow2Shift_elab k h _ _ _
  · rw [show w-1-k = 0 by omega]; exact ElabSpec.pure _

private theorem stepShift_checked {aff : Prop} {w : ℕ} (k : ℕ) (r : Word w × Word w) (x : Word w)
    (hr : aff → GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) (hx : aff → GF2Core.AffineW x) :
    Checked aff (stepShift k r x) (fun s => GF2Core.AffineW s.1 ∧ GF2Core.AffineW s.2) := by
  unfold stepShift
  split_ifs with h
  · exact csaPow2Shift_checked k h _ _ _ (fun t => (hr t).1) (fun t => (hr t).2)
      (fun t => affine_sliceWord _ _ (hx t))
  · exact Checked.pure _ hr

private theorem stepShift_safe {w n : ℕ} (k : ℕ) (r : Word w × Word w) (x : Word w)
    (hr : ReadsW n r.1 ∧ ReadsW n r.2) (hx : ReadsW n x) :
    Safe n (stepShift k r x) (fun m s => ReadsW m s.1 ∧ ReadsW m s.2) := by
  unfold stepShift
  split_ifs with h
  · exact csaPow2Shift_safe k h _ _ _ hr.1 hr.2 (reads_sliceWord _ _ hx)
  · exact Safe.pure _ (fun _ hm => ⟨hr.1.mono hm, hr.2.mono hm⟩)

private theorem stepShift_trunc (e : Environment K) {w : ℕ} (k : ℕ) (h : k < w) (x : Word w) :
    2^k * (wordVal e (sliceWord 0 (w-k) x) : ℤ) ≡
      2^k * (wordVal e x : ℤ) [ZMOD (2:ℤ)^w] := by
  have hc := wordVal_sliceWord_zero e (w-k) x (by omega)
  rw [Int.modEq_iff_dvd] at hc ⊢
  obtain ⟨q, hq⟩ := hc
  refine ⟨q, ?_⟩
  rw [← mul_sub, hq, ← mul_assoc, ← pow_add, show k + (w-k) = w by omega]

private theorem stepShift_out {w : ℕ} (k : ℕ) (h : ¬ k < w) (y z : ℤ) :
    y ≡ y + 2^k * z [ZMOD (2:ℤ)^w] := by
  rw [Int.modEq_iff_dvd, add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _


private theorem stepShift_sound (e : Environment K) {w : ℕ} (k : ℕ) (r : Word w × Word w) (x : Word w) :
    soundJudge e (stepShift k r x) (fun s =>
      (wordVal e s.1 : ℤ) + wordVal e s.2 ≡
        (wordVal e r.1 : ℤ) + wordVal e r.2 + 2^k * wordVal e x [ZMOD (2:ℤ)^w]) := by
  unfold stepShift
  split_ifs with h
  · exact soundJudge.weaken (csaPow2Shift_sound e k h _ _ _) fun _ hs =>
      hs.trans ((stepShift_trunc e k h x).add_left _)
  · exact soundJudge.pure _ (stepShift_out k h _ _)


private theorem stepShift_complete (e : ProverEnvironment K) {w : ℕ} (k : ℕ) (r : Word w × Word w) (x : Word w) :
    completeJudge e (stepShift k r x) (fun s =>
      (wordVal e.toEnvironment s.1 : ℤ) + wordVal e.toEnvironment s.2 ≡
        (wordVal e.toEnvironment r.1 : ℤ) + wordVal e.toEnvironment r.2 + 2^k * wordVal e.toEnvironment x [ZMOD (2:ℤ)^w]) := by
  unfold stepShift
  split_ifs with h
  · exact completeJudge.weaken (csaPow2Shift_complete e k h _ _ _) fun _ hs =>
      hs.trans ((stepShift_trunc e.toEnvironment k h x).add_left _)
  · exact completeJudge.pure _ (stepShift_out k h _ _)


private def foldShift {w : ℕ} (shift : ℕ → ℕ) (row : ℕ → Word w) (init : Word w × Word w) :
    ℕ → Circuit K (Word w × Word w)
  | 0 => pure init
  | i+1 => do
    let r ← foldShift shift row init i
    stepShift (shift i) r (row i)

private def foldCost (w : ℕ) (shift : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => foldCost w shift i + (w - 1 - shift i)

private theorem foldShift_cost {w : ℕ} (shift : ℕ → ℕ) (row : ℕ → Word w) (init : Word w × Word w) :
    ∀ m, CostIs (foldShift shift row init m) ⟨foldCost w shift m, foldCost w shift m⟩
  | 0 => CostIs.pure _
  | i+1 => CostIs.bind (foldShift_cost shift row init i) fun _ => stepShift_cost _ _ _

private theorem foldShift_elab {w : ℕ} (shift : ℕ → ℕ) (row : ℕ → Word w) (init : Word w × Word w) :
    ∀ m, ElabSpec (foldShift shift row init m) (foldCost w shift m)
  | 0 => ElabSpec.pure _
  | i+1 => ElabSpec.bind (foldShift_elab shift row init i) fun _ => stepShift_elab _ _ _

private theorem foldShift_checked {aff : Prop} {w : ℕ} (shift : ℕ → ℕ) (row : ℕ → Word w)
    (init : Word w × Word w) (hr : ∀ i, aff → GF2Core.AffineW (row i))
    (hi : aff → GF2Core.AffineW init.1 ∧ GF2Core.AffineW init.2) :
    ∀ m, Checked aff (foldShift shift row init m)
      (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2)
  | 0 => Checked.pure _ hi
  | i+1 => Checked.bind (foldShift_checked shift row init hr hi i) fun _ hs =>
    stepShift_checked _ _ _ hs (hr i)

private theorem foldShift_safe {w n : ℕ} (shift : ℕ → ℕ) (row : ℕ → Word w)
    (init : Word w × Word w) (hr : ∀ i, ReadsW n (row i))
    (hi : ReadsW n init.1 ∧ ReadsW n init.2) :
    ∀ m, Safe n (foldShift shift row init m) (fun k r => ReadsW k r.1 ∧ ReadsW k r.2)
  | 0 => Safe.pure _ fun _ hm => ⟨hi.1.mono hm, hi.2.mono hm⟩
  | i+1 => Safe.bind (foldShift_safe shift row init hr hi i) fun _ hk _ hs =>
    stepShift_safe _ _ _ hs ((hr i).mono hk)

private theorem foldShift_sound (e : Environment K) {w : ℕ} (shift : ℕ → ℕ) (row : ℕ → Word w)
    (init : Word w × Word w) :
    ∀ m, soundJudge e (foldShift shift row init m) (fun r =>
      (wordVal e r.1 : ℤ) + wordVal e r.2 ≡
        (wordVal e init.1 : ℤ) + wordVal e init.2 +
          ∑ i ∈ Finset.range m, (2:ℤ)^(shift i) * wordVal e (row i) [ZMOD (2:ℤ)^w])
  | 0 => soundJudge.pure _ (by simp)
  | i+1 => soundJudge.bind (foldShift_sound e shift row init i) fun _ hs =>
    soundJudge.weaken (stepShift_sound e _ _ _) fun _ ht => by
      rw [Finset.sum_range_succ, ← add_assoc]
      exact ht.trans (hs.add_right _)


private theorem foldShift_complete (e : ProverEnvironment K) {w : ℕ} (shift : ℕ → ℕ) (row : ℕ → Word w)
    (init : Word w × Word w) :
    ∀ m, completeJudge e (foldShift shift row init m) (fun r =>
      (wordVal e.toEnvironment r.1 : ℤ) + wordVal e.toEnvironment r.2 ≡
        (wordVal e.toEnvironment init.1 : ℤ) + wordVal e.toEnvironment init.2 +
          ∑ i ∈ Finset.range m, (2:ℤ)^(shift i) * wordVal e.toEnvironment (row i) [ZMOD (2:ℤ)^w])
  | 0 => completeJudge.pure _ (by simp)
  | i+1 => completeJudge.bind (foldShift_complete e shift row init i) fun _ hs =>
    completeJudge.weaken (stepShift_complete e _ _ _) fun _ ht => by
      rw [Finset.sum_range_succ, ← add_assoc]
      exact ht.trans (hs.add_right _)


/-- Summing all rows leaves only the initial value when the tail is divisible by 2^w. -/
private theorem telescope {w : ℕ} (F row : ℕ → ℤ)
    (h : ∀ i, row i ≡ F i - F (i+1) [ZMOD (2:ℤ)^w])
    (ht : (2:ℤ)^w ∣ F w) :
    ∑ i ∈ Finset.range w, row i ≡ F 0 [ZMOD (2:ℤ)^w] := by
  have hs : ∀ n, ∑ i ∈ Finset.range n, row i ≡ F 0 - F n [ZMOD (2:ℤ)^w] := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (ih.add (h n)).trans (by ring_nf; exact Int.ModEq.refl _)
  have hzero := Int.modEq_zero_iff_dvd.mpr ht
  exact (hs w).trans (by simpa only [sub_zero] using (Int.ModEq.refl (F 0)).sub hzero)

private def prodFun (z b : ℤ) := (2*z+1)*b + z + 1
private def prodRow {w : ℕ} (a b : Word w) (i : ℕ) := xnorWord (bitAt a (i+1)) b
private def prodShift (i : ℕ) := i+1

private theorem prodStep (e : Environment K) {w : ℕ} (a b : Word w) (i : ℕ) :
    (wordVal e (prodRow a b i) : ℤ) ≡
      prodFun (wordVal e (suffix a (i+1))) (wordVal e b) -
      2 * prodFun (wordVal e (suffix a (i+2))) (wordVal e b) [ZMOD (2:ℤ)^w] := by
  apply (xnor_val e _ _).trans
  rw [suffix_step e a (i+1)]
  unfold prodFun
  unfold Int.ModEq; congr 1
  ring

private theorem prodSum (e : Environment K) {w : ℕ} (a b : Word w) :
    (wordVal e (prodRow a b 0) : ℤ) +
      ∑ i ∈ Finset.range w, (2:ℤ)^(prodShift i) * wordVal e (prodRow a b (i+1)) ≡
        prodFun (wordVal e (suffix a 1)) (wordVal e b) [ZMOD (2:ℤ)^w] := by
  let F := fun i : ℕ => (2:ℤ)^(i+1) * prodFun (wordVal e (suffix a (i+2))) (wordVal e b)
  have hs : ∑ i ∈ Finset.range w, (2:ℤ)^(prodShift i) * wordVal e (prodRow a b (i+1)) ≡
      F 0 [ZMOD (2:ℤ)^w] := by
    apply telescope
    · intro i
      apply ((prodStep e a b (i+1)).mul_left ((2:ℤ)^(i+1))).trans
      dsimp [F]
      rw [pow_succ 2 (i+1)]
      unfold Int.ModEq; congr 1
      ring
    · exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  apply ((prodStep e a b 0).add hs).trans
  dsimp [F]
  rw [sub_add_cancel]


private theorem prodFinish (e : Environment K) {w : ℕ} (a b t : Word w) (r : Word w × Wire)
    (ht : wordVal e t = ((1 + bitAt a 0).eval e).val * wordVal e b)
    (hr : wordVal e (notWord (suffix a 1)) + 2^w =
      wordVal e r.1 + wordVal e t + 2^w * (r.2.eval e).val) :
    (wordVal e r.1 : ℤ) + prodFun (wordVal e (suffix a 1)) (wordVal e b) ≡
      (wordVal e a : ℤ) * wordVal e b [ZMOD (2:ℤ)^w] := by
  have hn := wordVal_notWord e (suffix a 1)
  have ha := suffix_step e a 0
  rw [suffix_zero, Nat.zero_add] at ha
  have hu : (((1 + bitAt a 0).eval e).val : ℤ) = 1 - ((bitAt a 0).eval e).val := by
    change (((1 + (bitAt a 0).eval e).val) : ℤ) = _
    rcases f2_cases ((bitAt a 0).eval e) with h | h <;> rw [h] <;> decide
  zify at ht hr hn
  rw [hu] at ht
  rw [Int.modEq_iff_dvd, ha]
  refine ⟨((r.2.eval e).val : ℤ) - 2, ?_⟩
  unfold prodFun
  linarith only [ht, hr, hn]

def xorMulPow2Rows {w : ℕ} (a b : Word w) : Circuit K (List (Word w)) := do
  let t ← andBitWord (1 + bitAt a 0) b
  let r ← subWord (notWord (suffix a 1)) t
  let z ← foldShift prodShift (fun i => prodRow a b (i+1)) (r.1, prodRow a b 0) w
  return [z.1, z.2]

def xorMulPow2RowCount (_w : ℕ) : ℕ := 2

def xorMulPow2Cost (w : ℕ) : ℕ := w + (w + foldCost w prodShift w)

theorem xorMulPow2Rows_output_len {w : ℕ} (a b : Word w) (n : ℕ) :
    ((xorMulPow2Rows a b).output n).length = xorMulPow2RowCount w := by
  simp only [xorMulPow2Rows, Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_cons,
    List.length_nil, xorMulPow2RowCount]

theorem xorMulPow2Rows_cost {w : ℕ} (a b : Word w) :
    CostIs (xorMulPow2Rows a b) ⟨xorMulPow2Cost w, xorMulPow2Cost w⟩ :=
  CostIs.bind (andBitWord_cost _ _) fun _ =>
  CostIs.bind (subWord_cost _ _) fun _ =>
  CostIs.bind (foldShift_cost _ _ _ _) fun _ => CostIs.pure _

theorem xorMulPow2Rows_elab {w : ℕ} (a b : Word w) :
    ElabSpec (xorMulPow2Rows a b) (xorMulPow2Cost w) :=
  ElabSpec.bind (andBitWord_elab _ _) fun _ =>
  ElabSpec.bind (subWord_elab _ _) fun _ =>
  ElabSpec.bind (foldShift_elab _ _ _ _) fun _ => ElabSpec.pure _

theorem xorMulPow2Rows_checked {aff : Prop} {w : ℕ} (a b : Word w)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (xorMulPow2Rows a b) (fun rs =>
      rs.length = xorMulPow2RowCount w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (andBitWord_checked _ (fun h => affine_add (affine_const 1)
    (bitAt_affine (ha h) 0)) _ hb) fun _ ht =>
  Checked.bind (subWord_checked _ _ (fun h => affine_notWord (affine_sliceWord 1 w (ha h))) ht)
    fun _ hr =>
  Checked.bind (foldShift_checked _ _ _ (fun i h => xnor_affine (bitAt_affine (ha h) (i+1+1)) (hb h))
    (fun h => ⟨(hr h).1, xnor_affine (bitAt_affine (ha h) 1) (hb h)⟩) _) fun _ hz =>
  Checked.pure _ fun h => ⟨rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hz h).1
    · exact (hz h).2⟩

theorem xorMulPow2Rows_safe {w n : ℕ} (a b : Word w) (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (xorMulPow2Rows a b) (fun m rs =>
      rs.length = xorMulPow2RowCount w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (andBitWord_safe _ ((Reads.const n 1).add (bitAt_reads ha 0)) _ hb) fun _ ht _ hs =>
  Safe.bind (subWord_safe _ _ ((reads_notWord (reads_sliceWord 1 w ha)).mono ht) hs)
    fun _ hr _ hu =>
  Safe.bind (foldShift_safe _ _ _ (fun i =>
    (xnor_reads (bitAt_reads ha (i+1+1)) hb).mono (ht.trans hr))
    ⟨hu.1, (xnor_reads (bitAt_reads ha 1) hb).mono (ht.trans hr)⟩ _) fun _ _ _ hz =>
  Safe.pure _ fun _ hm => ⟨rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hz.1.mono hm
    · exact hz.2.mono hm⟩

theorem xorMulPow2Rows_sound (e : Environment K) {w : ℕ} (a b : Word w) :
    soundJudge e (xorMulPow2Rows a b) (fun rs => rs.length = xorMulPow2RowCount w ∧
      listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b [ZMOD (modVal .pow2 w : ℤ)]) :=
  soundJudge.bind (andBitWord_sound e _ _) fun t ht =>
  soundJudge.bind (subWord_sound e _ _) fun r hr =>
  soundJudge.bind (foldShift_sound e prodShift (fun i => prodRow a b (i+1)) (r.1, prodRow a b 0) w)
    fun z hz =>
  soundJudge.pure _ ⟨rfl, by
    simp only [listWordSum, add_zero, modVal, Nat.cast_pow, Nat.cast_ofNat]
    rw [add_assoc] at hz
    exact hz.trans (((prodSum e a b).add_left _).trans (prodFinish e a b t r ht hr))⟩


theorem xorMulPow2Rows_complete (e : ProverEnvironment K) {w : ℕ} (a b : Word w) :
    completeJudge e (xorMulPow2Rows a b) (fun rs => rs.length = xorMulPow2RowCount w ∧
      listWordSum e.toEnvironment rs ≡ (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b [ZMOD (modVal .pow2 w : ℤ)]) :=
  completeJudge.bind (andBitWord_complete e _ _) fun t ht =>
  completeJudge.bind (subWord_complete e _ _) fun r hr =>
  completeJudge.bind (foldShift_complete e prodShift (fun i => prodRow a b (i+1)) (r.1, prodRow a b 0) w)
    fun z hz =>
  completeJudge.pure _ ⟨rfl, by
    simp only [listWordSum, add_zero, modVal, Nat.cast_pow, Nat.cast_ofNat]
    rw [add_assoc] at hz
    exact hz.trans (((prodSum e.toEnvironment a b).add_left _).trans (prodFinish e.toEnvironment a b t r ht hr))⟩


private def sqFun (z : ℤ) := z * (z + 1)
private def sqRow {w : ℕ} (a : Word w) (i : ℕ) := xnorWord (bitAt a i) (suffix a (i+1))
private def sqShift (i : ℕ) := 2*i+1
private def sqConst (w : ℕ) := 1 + ∑ i ∈ Finset.range w, (2:ℕ)^(sqShift i)

private theorem squareSum (e : Environment K) {w : ℕ} (a : Word w) :
    (∑ i ∈ Finset.range w, (2:ℤ)^(sqShift i) * (wordVal e (sqRow a i) + 1 : ℤ)) ≡
      sqFun (wordVal e a) [ZMOD (2:ℤ)^w] := by
  let F := fun i : ℕ => (2:ℤ)^(2*i) * sqFun (wordVal e (suffix a i))
  rw [show sqFun (wordVal e a) = F 0 by simp [F, suffix_zero]]
  apply telescope
  · intro i
    apply (((xnor_val e (bitAt a i) (suffix a (i+1))).add_right 1).mul_left
      ((2:ℤ)^(sqShift i))).trans
    dsimp [F, sqFun, sqShift]
    rw [suffix_step e a i, show 2*(i+1) = 2*i+2 by omega, pow_add, pow_add]
    have hbit : ((bitAt a i).eval e).val = 0 ∨ ((bitAt a i).eval e).val = 1 := by
      rcases f2_cases ((bitAt a i).eval e) with h | h <;> rw [h] <;> decide
    rcases hbit with h | h <;> rw [h] <;> push_cast <;> ring_nf <;> exact Int.ModEq.refl _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _

private theorem squareFinish (e : Environment K) {w : ℕ} (a : Word w) :
    (wordVal e (notWord a) : ℤ) + wordVal e (constWord w (sqConst w)) +
      ∑ i ∈ Finset.range w, (2:ℤ)^(sqShift i) * wordVal e (sqRow a i) ≡
      (wordVal e a : ℤ) * wordVal e a [ZMOD (2:ℤ)^w] := by
  have hc : (wordVal e (constWord w (sqConst w)) : ℤ) ≡ (sqConst w : ℤ) [ZMOD (2:ℤ)^w] := by
    rw [wordVal_constWord, Int.modEq_iff_dvd]
    have h := Nat.mod_add_div (sqConst w) (2^w)
    zify at h
    exact ⟨(↑(sqConst w / 2^w : ℕ) : ℤ), by push_cast; linarith⟩
  apply ((hc.add_left _).add_right _).trans
  have hn := wordVal_notWord e a
  zify at hn
  have hs := squareSum e a
  simp only [mul_add, mul_one, Finset.sum_add_distrib, sqFun] at hs
  rw [Int.modEq_iff_dvd] at hs ⊢
  obtain ⟨q, hq⟩ := hs
  refine ⟨q-1, ?_⟩
  unfold sqConst
  push_cast
  linarith only [hn, hq]

def xorSqrPow2Rows {w : ℕ} (a : Word w) : Circuit K (List (Word w)) := do
  let z ← foldShift sqShift (sqRow a) (notWord a, constWord w (sqConst w)) w
  return [z.1, z.2]

def xorSqrPow2RowCount (_w : ℕ) : ℕ := 2
def xorSqrPow2Cost (w : ℕ) : ℕ := foldCost w sqShift w

theorem xorSqrPow2Rows_output_len {w : ℕ} (a : Word w) (n : ℕ) :
    ((xorSqrPow2Rows a).output n).length = xorSqrPow2RowCount w := by
  simp only [xorSqrPow2Rows, Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_cons,
    List.length_nil, xorSqrPow2RowCount]

theorem xorSqrPow2Rows_cost {w : ℕ} (a : Word w) :
    CostIs (xorSqrPow2Rows a) ⟨xorSqrPow2Cost w, xorSqrPow2Cost w⟩ :=
  CostIs.bind (foldShift_cost _ _ _ _) fun _ => CostIs.pure _

theorem xorSqrPow2Rows_elab {w : ℕ} (a : Word w) :
    ElabSpec (xorSqrPow2Rows a) (xorSqrPow2Cost w) :=
  ElabSpec.bind (foldShift_elab _ _ _ _) fun _ => ElabSpec.pure _

theorem xorSqrPow2Rows_checked {aff : Prop} {w : ℕ} (a : Word w)
    (ha : aff → GF2Core.AffineW a) :
    Checked aff (xorSqrPow2Rows a) (fun rs =>
      rs.length = xorSqrPow2RowCount w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (foldShift_checked _ _ _ (fun i h =>
    xnor_affine (bitAt_affine (ha h) i) (affine_sliceWord (i+1) w (ha h)))
    (fun h => ⟨affine_notWord (ha h), affine_constWord _ _⟩) _) fun _ hz =>
  Checked.pure _ fun h => ⟨rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hz h).1
    · exact (hz h).2⟩

theorem xorSqrPow2Rows_safe {w n : ℕ} (a : Word w) (ha : ReadsW n a) :
    Safe n (xorSqrPow2Rows a) (fun m rs =>
      rs.length = xorSqrPow2RowCount w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (foldShift_safe _ _ _ (fun i =>
    xnor_reads (bitAt_reads ha i) (reads_sliceWord (i+1) w ha))
    ⟨reads_notWord ha, ReadsW.constWord _ _ _⟩ _) fun _ _ _ hz =>
  Safe.pure _ fun _ hm => ⟨rfl, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hz.1.mono hm
    · exact hz.2.mono hm⟩

theorem xorSqrPow2Rows_sound (e : Environment K) {w : ℕ} (a : Word w) :
    soundJudge e (xorSqrPow2Rows a) (fun rs => rs.length = xorSqrPow2RowCount w ∧
      listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e a [ZMOD (modVal .pow2 w : ℤ)]) :=
  soundJudge.bind (foldShift_sound e sqShift (sqRow a) (notWord a, constWord w (sqConst w)) w)
    fun z hz =>
  soundJudge.pure _ ⟨rfl, by
    simp only [listWordSum, add_zero, modVal, Nat.cast_pow, Nat.cast_ofNat]
    exact hz.trans (squareFinish e a)⟩


theorem xorSqrPow2Rows_complete (e : ProverEnvironment K) {w : ℕ} (a : Word w) :
    completeJudge e (xorSqrPow2Rows a) (fun rs => rs.length = xorSqrPow2RowCount w ∧
      listWordSum e.toEnvironment rs ≡ (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment a [ZMOD (modVal .pow2 w : ℤ)]) :=
  completeJudge.bind (foldShift_complete e sqShift (sqRow a) (notWord a, constWord w (sqConst w)) w)
    fun z hz =>
  completeJudge.pure _ ⟨rfl, by
    simp only [listWordSum, add_zero, modVal, Nat.cast_pow, Nat.cast_ofNat]
    exact hz.trans (squareFinish e.toEnvironment a)⟩

end Solution.BabyJubJubScalarMulGF2.GF2RnsKara
