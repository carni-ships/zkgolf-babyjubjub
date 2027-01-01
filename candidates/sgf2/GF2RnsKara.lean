import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsMul
import Mathlib.Tactic.LinearCombination

/-!
# Affine modular multiplication rows over GF(2)

Write a word B in the shifted coordinates B+e, where e = 0 for Mersenne
and e = 1 for Fermat. In these coordinates XOR with a broadcast bit d
multiplies a word by 1−2d and a twisted rotation by i multiplies by 2^i.
Summing the first w such rows gives −2(A+e)(B+e). A signed rotation
of the input by w−1 accounts for the factor −2 at no gate cost.
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2RnsKara

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul

private def off (f : Bool) : ℤ := if f then 1 else 0
private def md (f : Bool) (w : ℕ) : ℤ := modVal (if f then .ferm else .mers) w
private def val (e : Environment K) (f : Bool) {w : ℕ} (x : Word w) : ℤ := wordVal e x + off f

private theorem pow_mod (f : Bool) (w : ℕ) :
    (2 : ℤ) ^ w ≡ 1 - 2 * off f [ZMOD md f w] := by
  have hp : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  rw [Int.modEq_iff_dvd]
  refine ⟨-1, ?_⟩
  cases f <;> simp [md, modVal, off, hp] <;> ring

private theorem val_not (e : Environment K) (f : Bool) {w : ℕ} (x : Word w) :
    val e f (notWord x) ≡ -val e f x [ZMOD md f w] := by
  have hn := wordVal_notWord e x
  zify at hn
  have ht := (pow_mod f w).sub_right ((wordVal e x : ℤ) + 1 - off f)
  unfold val
  convert ht using 1 <;> linarith

private def flip {w : ℕ} (d : Wire) (x : Word w) := x.map (fun z => d + z)

private theorem flip_val (e : Environment K) (f : Bool) {w : ℕ} (d : Wire) (x : Word w) :
    val e f (flip d x) ≡ (1 - 2 * ((d.eval e).val : ℤ)) * val e f x [ZMOD md f w] := by
  rcases f2_cases (d.eval e) with hd | hd
  · have he : wordVal e (flip d x) = wordVal e x := by
      apply congrArg toNat
      ext i hi
      simp [flip, Expression.eval, hd]
    simp [val, he, hd]
  · have he : wordVal e (flip d x) = wordVal e (notWord x) := by
      apply congrArg toNat
      ext i hi
      simp [flip, notWord, Expression.eval, hd]
    have hv : (d.eval e).val = 1 := by rw [hd]; rfl
    have eq : val e f (flip d x) = val e f (notWord x) := by unfold val; rw [he]
    rw [eq, hv]
    convert val_not e f x using 1
    ring

private theorem flip_affine {w : ℕ} {d : Wire} {x : Word w}
    (hd : Affine d) (hx : GF2Core.AffineW x) : GF2Core.AffineW (flip d x) := by
  intro i hi
  simp only [flip, Vector.getElem_map]
  exact affine_add hd (hx i hi)

private theorem flip_reads {w m : ℕ} {d : Wire} {x : Word w}
    (hd : Reads m d) (hx : ReadsW m x) : ReadsW m (flip d x) := by
  intro i hi
  simp only [flip, Vector.getElem_map]
  exact hd.add (hx i hi)

private def twist (f : Bool) {w : ℕ} (i : ℕ) (hi : i < w) (x : Word w) : Word w :=
  if f then negRotlWord i hi x else rotlWord i hi x

private theorem twist_val (e : Environment K) (f : Bool) {w : ℕ} (i : ℕ) (hi : i < w) (x : Word w) :
    val e f (twist f i hi x) ≡ 2 ^ i * val e f x [ZMOD md f w] := by
  cases f with
  | false => simpa [val, off, md, twist] using wordVal_rotlWord_mod e i hi x
  | true =>
    have h := (wordVal_negRotlWord_mod e i hi x).add_right 1
    simp only [val, md, off, twist, ↓reduceIte]
    convert h using 1
    ring

private theorem twist_affine (f : Bool) {w : ℕ} (i : ℕ) (hi : i < w) {x : Word w}
    (hx : GF2Core.AffineW x) : GF2Core.AffineW (twist f i hi x) := by
  cases f
  · exact affine_rotlWord i hi hx
  · exact affine_negRotlWord i hi hx

private theorem twist_reads (f : Bool) {w n : ℕ} (i : ℕ) (hi : i < w) {x : Word w}
    (hx : ReadsW n x) : ReadsW n (twist f i hi x) := by
  cases f
  · exact reads_rotlWord i hi hx
  · exact reads_negRotlWord i hi hx

private def rows (f : Bool) {w : ℕ} (a b : Word w) : (k : ℕ) → k ≤ w → List (Word w)
  | 0, _ => []
  | k+1, hk => twist f k (by omega) (flip a[k] b) :: rows f a b k (by omega)

private theorem rows_len (f : Bool) {w : ℕ} (a b : Word w) :
    ∀ k hk, (rows f a b k hk).length = k
  | 0, _ => rfl
  | k+1, _ => by rw [rows, List.length_cons, rows_len]

private theorem rows_affine (f : Bool) {w : ℕ} {a b : Word w}
    (ha : GF2Core.AffineW a) (hb : GF2Core.AffineW b) :
    ∀ k hk, ∀ x ∈ rows f a b k hk, GF2Core.AffineW x
  | 0, _, _, hx => by cases hx
  | k+1, _, x, hx => by
    rw [rows, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact twist_affine f _ _ (flip_affine (ha _ _) hb)
    · exact rows_affine f ha hb k _ x hx

private theorem rows_reads (f : Bool) {w n : ℕ} {a b : Word w}
    (ha : ReadsW n a) (hb : ReadsW n b) :
    ∀ k hk, ∀ x ∈ rows f a b k hk, ReadsW n x
  | 0, _, _, hx => by cases hx
  | k+1, _, x, hx => by
    rw [rows, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact twist_reads f _ _ (flip_reads (ha _ _) hb)
    · exact rows_reads f ha hb k _ x hx

private theorem rows_val (e : Environment K) (f : Bool) {w : ℕ} (a b : Word w) :
    ∀ k hk, listWordSum e (rows f a b k hk) + (k : ℤ) * off f ≡
      (2^k - 1 - 2 * (∑ j ∈ Finset.range k, ((a[j]?.getD 0).eval e).val * 2 ^ j : ℕ)) * val e f b
      [ZMOD md f w]
  | 0, _ => by simp [rows, listWordSum]
  | k+1, hk => by
    have hkw : k < w := by omega
    have ht := (twist_val e f k hkw (flip a[k] b)).trans ((flip_val e f a[k] b).mul_left (2^k))
    have h := ht.add (rows_val e f a b k hkw.le)
    simp only [rows, listWordSum, Finset.sum_range_succ, Vector.getElem?_eq_getElem, hkw,
      Option.getD_some, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ]
    convert h using 1 <;> unfold val <;> ring

/-- In the shifted coordinates, this is multiplication by −1/2. -/
private def prep (f : Bool) {w : ℕ} (b : Word w) : Word w :=
  if hw : 0 < w then twist f (w-1) (by omega) (if f then b else notWord b) else b

private theorem prep_affine (f : Bool) {w : ℕ} {b : Word w} (hb : GF2Core.AffineW b) :
    GF2Core.AffineW (prep f b) := by
  unfold prep
  split_ifs <;> first | exact hb | exact twist_affine _ _ _ hb | exact twist_affine _ _ _ (affine_notWord hb)

private theorem prep_reads (f : Bool) {w n : ℕ} {b : Word w} (hb : ReadsW n b) :
    ReadsW n (prep f b) := by
  unfold prep
  split_ifs <;> first | exact hb | exact twist_reads _ _ _ hb | exact twist_reads _ _ _ (reads_notWord hb)

private theorem prep_val (e : Environment K) (f : Bool) {w : ℕ} (hw : 1 ≤ w) (b : Word w) :
    -2 * val e f (prep f b) ≡ val e f b [ZMOD md f w] := by
  have hi : w - 1 < w := by omega
  have hp : (2 : ℤ) * 2^(w-1) = 2^w := by
    rw [← pow_succ', Nat.sub_add_cancel hw]
  unfold prep
  rw [dif_pos (show 0 < w by omega)]
  refine ((twist_val e f (w-1) hi _).mul_left (-2)).trans ?_
  rw [← mul_assoc, neg_mul, hp]
  apply ((pow_mod f w).neg.mul_right _).trans
  cases f
  · simpa [off] using (val_not e false b).neg
  · simp [off]

private def productRows (f : Bool) {w : ℕ} (a b : Word w) : List (Word w) :=
  rows f a (prep f b) w le_rfl

private theorem product_len (f : Bool) {w : ℕ} (a b : Word w) : (productRows f a b).length = w :=
  rows_len _ _ _ _ _

private theorem product_val (e : Environment K) (f : Bool) {w : ℕ} (a b : Word w) (ok : f = true → 1 ≤ w) :
    listWordSum e (productRows f a b) + (w : ℤ) * off f ≡ val e f a * val e f b [ZMOD md f w] := by
  by_cases hw : 1 ≤ w
  · have h := rows_val e f a (prep f b) w le_rfl
    rw [← wordVal_eq_sum] at h
    refine h.trans ?_
    refine ((((pow_mod f w).sub_right 1).sub_right _).mul_right _).trans ?_
    have t := (prep_val e f hw b).mul_left (val e f a)
    convert t using 1
    unfold val
    ring
  · have hw0 : w = 0 := by omega
    subst w
    have hf : f = false := by cases f <;> simp_all
    subst f
    simp [productRows, rows, listWordSum, val, wordVal_zero_n, off]

/-! ## Mersenne multiplication, including the zero-width specialization -/

def mulMersAndsNoBias (_ : ℕ) : ℕ := 0
def mulMersAndsOpt (_ : ℕ) : ℕ := 0
def mulMersRowCountOpt (w : ℕ) : ℕ := w
def mulMersBiasOpt (_ : ℕ) : ℤ := 0

def mulMersRowsNoBias {w : ℕ} (a b : Word w) : Circuit K (List (Word w)) :=
  pure (productRows false a b)

theorem mulMersRowsNoBias_output_len {w : ℕ} (a b : Word w) (n : ℕ) :
    ((mulMersRowsNoBias a b).output n).length = mulMersRowCountOpt w :=
  product_len false a b

theorem mulMersRowsNoBias_cost {w : ℕ} (a b : Word w) :
    CostIs (mulMersRowsNoBias a b) ⟨mulMersAndsNoBias w, mulMersAndsNoBias w⟩ :=
  CostIs.pure _

theorem mulMersRowsNoBias_elab {w : ℕ} (a b : Word w) :
    ElabSpec (mulMersRowsNoBias a b) (mulMersAndsNoBias w) := ElabSpec.pure _

theorem mulMersRowsNoBias_checked {aff : Prop} {w : ℕ} (a b : Word w)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (mulMersRowsNoBias a b) (fun rs => rs.length = mulMersRowCountOpt w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.pure _ fun h => ⟨product_len false a b, rows_affine false (ha h) (prep_affine false (hb h)) w le_rfl⟩

theorem mulMersRowsNoBias_safe {w n : ℕ} (a b : Word w) (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (mulMersRowsNoBias a b) (fun m rs => rs.length = mulMersRowCountOpt w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.pure _ fun _ hm => ⟨product_len false a b, rows_reads false (ha.mono hm) (prep_reads false (hb.mono hm)) w le_rfl⟩

private theorem mers_val (env : Environment K) {w : ℕ} (a b : Word w) :
    listWordSum env (productRows false a b) ≡ (wordVal env a : ℤ) * (wordVal env b : ℤ)
      [ZMOD (modVal .mers w : ℤ)] := by
  simpa [val, off, md] using product_val env false a b (by simp)

theorem mulMersRowsNoBias_sound (env : Environment K) {w : ℕ} (a b : Word w) :
    soundJudge env (mulMersRowsNoBias a b) (fun rs =>
      rs.length = mulMersRowCountOpt w ∧
      listWordSum env rs ≡ (wordVal env a : ℤ) * (wordVal env b : ℤ) [ZMOD (modVal .mers w : ℤ)]) :=
  soundJudge.pure _ ⟨product_len false a b, mers_val env a b⟩

theorem mulMersRowsNoBias_complete (env : ProverEnvironment K) {w : ℕ} (a b : Word w) :
    completeJudge env (mulMersRowsNoBias a b) (fun rs =>
      rs.length = mulMersRowCountOpt w ∧
      listWordSum env.toEnvironment rs ≡ (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ)
        [ZMOD (modVal .mers w : ℤ)]) :=
  completeJudge.pure _ ⟨product_len false a b, mers_val env.toEnvironment a b⟩

abbrev mulMersRowsOpt {w : ℕ} (a b : Word w) := mulMersRowsNoBias a b

theorem mulMersRowsOpt_output_len {w : ℕ} (a b : Word w) (n : ℕ) :
    ((mulMersRowsOpt a b).output n).length = mulMersRowCountOpt w :=
  product_len false a b

theorem mulMersRowsOpt_cost {w : ℕ} (a b : Word w) :
    CostIs (mulMersRowsOpt a b) ⟨mulMersAndsOpt w, mulMersAndsOpt w⟩ :=
  CostIs.pure _

theorem mulMersRowsOpt_elab {w : ℕ} (a b : Word w) :
    ElabSpec (mulMersRowsOpt a b) (mulMersAndsOpt w) :=
  ElabSpec.pure _

theorem mulMersRowsOpt_checked {aff : Prop} {w : ℕ} (a b : Word w)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (mulMersRowsOpt a b) (fun rs => rs.length = mulMersRowCountOpt w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.pure _ fun h => ⟨product_len false a b, rows_affine false (ha h) (prep_affine false (hb h)) w le_rfl⟩

theorem mulMersRowsOpt_safe {w n : ℕ} (a b : Word w) (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (mulMersRowsOpt a b) (fun m rs => rs.length = mulMersRowCountOpt w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.pure _ fun _ hm => ⟨product_len false a b, rows_reads false (ha.mono hm) (prep_reads false (hb.mono hm)) w le_rfl⟩

theorem mulMersRowsOpt_sound (env : Environment K) {w : ℕ} (a b : Word w) :
    soundJudge env (mulMersRowsOpt a b) (fun rs =>
      rs.length = mulMersRowCountOpt w ∧
      listWordSum env rs + mulMersBiasOpt w ≡ (wordVal env a : ℤ) * (wordVal env b : ℤ) [ZMOD (modVal .mers w : ℤ)]) :=
  by
  simpa [mulMersRowsOpt, mulMersBiasOpt] using mulMersRowsNoBias_sound env a b

theorem mulMersRowsOpt_complete (env : ProverEnvironment K) {w : ℕ} (a b : Word w) :
    completeJudge env (mulMersRowsOpt a b) (fun rs =>
      rs.length = mulMersRowCountOpt w ∧
      listWordSum env.toEnvironment rs + mulMersBiasOpt w ≡ (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ)
        [ZMOD (modVal .mers w : ℤ)]) :=
  by
  simpa [mulMersRowsOpt, mulMersBiasOpt] using mulMersRowsNoBias_complete env a b

/-! ## Fermat multiplication

Use the high bits h and k to write the two operands as (A+1)−(h+1)
and (B+1)−(k+1). Each cross term takes three affine words. The high
product (h+1)(k+1) is one plus the disjoint sum (h XOR k) + 3hk.
-/

private def topRow (w : ℕ) (h k t : Wire) : Word w :=
  Vector.ofFn fun i : Fin w =>
    (bit0Word w (h+k))[i.val] + (bitScaleWord w t (if w = 1 then 0 else 3))[i.val]

private theorem top_affine (w : ℕ) {h k t : Wire} (hh : Affine h) (hk : Affine k) (ht : Affine t) :
    GF2Core.AffineW (topRow w h k t) := by
  intro i hi
  simp only [topRow, Vector.getElem_ofFn]
  exact affine_add (affine_bitScaleWord w (affine_add hh hk) 1 i hi) (affine_bitScaleWord w ht _ i hi)

private theorem top_reads (w : ℕ) {n : ℕ} {h k t : Wire} (hh : Reads n h) (hk : Reads n k) (ht : Reads n t) :
    ReadsW n (topRow w h k t) := by
  intro i hi
  simp only [topRow, Vector.getElem_ofFn]
  exact (reads_bitScaleWord w (hh.add hk) 1 i hi).add (reads_bitScaleWord w ht _ i hi)

private theorem top_val (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (h k t : Wire)
    (ht : t.eval e = h.eval e * k.eval e) :
    (wordVal e (topRow w h k t) : ℤ) + 1 ≡
      ((h.eval e).val + 1 : ℤ) * ((k.eval e).val + 1 : ℤ) [ZMOD md true w] := by
  by_cases hz : t.eval e = 0
  · have ht0 : wordVal e (topRow w h k t) = wordVal e (bit0Word w (h+k)) := by
      apply wordVal_ext
      intro i hi
      simp only [topRow, Vector.getElem_ofFn, Expression.eval]
      unfold bit0Word bitScaleWord
      simp only [Vector.getElem_ofFn]
      split_ifs <;> simp [Expression.eval, hz]
    rw [ht0, wordVal_bit0Word e hw]
    simp only [Expression.eval]
    rw [ht] at hz
    rcases f2_cases (h.eval e) with hh | hh <;> rcases f2_cases (k.eval e) with hk | hk <;>
      rw [hh, hk] at hz ⊢ <;> first | exact Int.ModEq.refl _ | contradiction
  · have hx : h.eval e = 1 := (f2_cases _).resolve_left fun h0 => hz (by rw [ht, h0, zero_mul])
    have hy : k.eval e = 1 := (f2_cases _).resolve_left fun k0 => hz (by rw [ht, k0, mul_zero])
    have he : (h+k).eval e = 0 := by simp only [Expression.eval, hx, hy, f2_add_self]
    have hv : (t.eval e).val = 1 := by rw [ht, hx, hy, one_mul]; rfl
    have ht1 : wordVal e (topRow w h k t) = wordVal e (bitScaleWord w t (if w = 1 then 0 else 3)) := by
      apply wordVal_ext
      intro i hi
      simp only [topRow, Vector.getElem_ofFn, Expression.eval]
      unfold bit0Word bitScaleWord
      simp only [Vector.getElem_ofFn]
      split_ifs <;> simp only [he, Expression.eval, hx, hy, f2_add_self, zero_add]
    rw [ht1, wordVal_bitScaleWord, hv, hx, hy]
    by_cases h1 : w = 1
    · subst w; decide
    · have h4 : 2^2 ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by decide) (by omega)
      rw [if_neg h1, Nat.mod_eq_of_lt (show 3 < (2:ℕ)^w by omega)]
      exact Int.ModEq.refl _

private def adjust {w : ℕ} (d : Wire) (x : Word w) : List (Word w) :=
  [prep true x, notWord (flip d (prep true x)), notWord x]

private theorem adjust_val (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (d : Wire) (x : Word w) :
    listWordSum e (adjust d x) + 3 ≡
      -(((d.eval e).val : ℤ) + 1) * val e true x [ZMOD md true w] := by
  have ht := (val_not e true (flip d (prep true x))).trans (flip_val e true d (prep true x)).neg
  have h := ((Int.ModEq.refl (val e true (prep true x))).add ht).add (val_not e true x)
  have q := (prep_val e true hw x).mul_left (-((d.eval e).val : ℤ))
  have h' := h.trans (show _ ≡ _ [ZMOD md true w] from
    (by
      convert q.sub_right (val e true x) using 1
      ring : _ ≡ -((d.eval e).val : ℤ) * val e true x - val e true x [ZMOD md true w]))
  simp only [adjust, listWordSum]
  convert h' using 1 <;> simp only [val, off, ↓reduceIte] <;> ring

private theorem adjust_affine {w : ℕ} {d : Wire} {x : Word w} (hd : Affine d)
    (hx : GF2Core.AffineW x) : ∀ y ∈ adjust d x, GF2Core.AffineW y := by
  intro y hy
  simp only [adjust, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact prep_affine true hx
  · exact affine_notWord (flip_affine hd (prep_affine true hx))
  · exact affine_notWord hx

private theorem adjust_reads {w n : ℕ} {d : Wire} {x : Word w} (hd : Reads n d)
    (hx : ReadsW n x) : ∀ y ∈ adjust d x, ReadsW n y := by
  intro y hy
  simp only [adjust, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact prep_reads true hx
  · exact reads_notWord (flip_reads hd (prep_reads true hx))
  · exact reads_notWord hx

def mulFermAndsOpt (_ : ℕ) : ℕ := 1
def mulFermRowCountOpt (w : ℕ) : ℕ := w + 7
def mulFermBiasOpt (w : ℕ) : ℤ := -((w : ℤ) + 7)

private def fermRows {w : ℕ} (a b : Word (w+1)) (t : Wire) : List (Word w) :=
  topRow w a[w] b[w] t ::
    (adjust a[w] b.pop ++ adjust b[w] a.pop ++ productRows true a.pop b.pop)

private theorem ferm_len {w : ℕ} (a b : Word (w+1)) (t : Wire) :
    (fermRows a b t).length = mulFermRowCountOpt w := by
  simp [fermRows, adjust, product_len, mulFermRowCountOpt]

private theorem ferm_operand (e : Environment K) {w : ℕ} (x : Word (w+1)) :
    (wordVal e x : ℤ) ≡ val e true x.pop - (((x[w].eval e).val : ℤ) + 1) [ZMOD md true w] := by
  rw [wordVal_pop, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h := ((pow_mod true w).mul_right ((x[w].eval e).val : ℤ)).add_left (wordVal e x.pop : ℤ)
  convert h using 1
  simp [val, off]
  ring

private theorem ferm_val (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (a b : Word (w+1)) (t : Wire)
    (ht : t.eval e = a[w].eval e * b[w].eval e) :
    listWordSum e (fermRows a b t) ≡ (wordVal e a : ℤ) * (wordVal e b : ℤ) + mulFermBiasOpt w
      [ZMOD (modVal .ferm w : ℤ)] := by
  have ha := adjust_val e hw a[w] b.pop
  have hb := adjust_val e hw b[w] a.pop
  have hp := product_val e true a.pop b.pop (fun _ => hw)
  have h := ((top_val e hw a[w] b[w] t ht).add ((ha.add hb).add hp)).add_right (mulFermBiasOpt w)
  have htgt := ((ferm_operand e a).mul (ferm_operand e b)).add_right (mulFermBiasOpt w)
  refine Int.ModEq.trans ?_ htgt.symm
  rw [fermRows, listWordSum, listWordSum_append, listWordSum_append]
  convert h using 1 <;> first | rfl | (simp only [mulFermBiasOpt, off, ↓reduceIte, Nat.add_sub_cancel]; ring) | ring

def mulFermRowsOpt {w : ℕ} (a b : Word (w + 1)) : Circuit K (List (Word w)) := do
  let t ← andGate a[w] b[w]
  return fermRows a b t

theorem mulFermRowsOpt_output_len {w : ℕ} (a b : Word (w+1)) (n : ℕ) :
    ((mulFermRowsOpt a b).output n).length = mulFermRowCountOpt w := by
  simp only [mulFermRowsOpt, Circuit.bind_output_eq, Circuit.pure_output_eq, ferm_len]

theorem mulFermRowsOpt_cost {w : ℕ} (a b : Word (w + 1)) :
    CostIs (mulFermRowsOpt a b) ⟨mulFermAndsOpt w, mulFermAndsOpt w⟩ :=
  CostIs.bind (andGate_cost a[w] b[w]) fun _ => CostIs.pure _

theorem mulFermRowsOpt_elab {w : ℕ} (a b : Word (w + 1)) :
    ElabSpec (mulFermRowsOpt a b) (mulFermAndsOpt w) :=
  ElabSpec.bind (andGate_elab a[w] b[w]) fun _ => ElabSpec.pure _

theorem mulFermRowsOpt_checked {aff : Prop} {w : ℕ} (a b : Word (w + 1))
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (mulFermRowsOpt a b) (fun rs => rs.length = mulFermRowCountOpt w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (andGate_checked a[w] b[w] (fun h => ha h w (by omega)) (fun h => hb h w (by omega))) fun t ht =>
  Checked.pure _ fun h => ⟨ferm_len a b t, fun x hx => by
    have ha' : GF2Core.AffineW a.pop := fun i hi => by simpa using ha h i (by omega)
    have hb' : GF2Core.AffineW b.pop := fun i hi => by simpa using hb h i (by omega)
    simp only [fermRows, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | (hx | hx) | hx
    · exact top_affine w (ha h w _) (hb h w _) (ht h)
    · exact adjust_affine (ha h w _) hb' x hx
    · exact adjust_affine (hb h w _) ha' x hx
    · exact rows_affine true ha' (prep_affine true hb') w le_rfl x hx⟩

theorem mulFermRowsOpt_safe {w n : ℕ} (a b : Word (w + 1)) (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (mulFermRowsOpt a b) (fun m rs => rs.length = mulFermRowCountOpt w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (andGate_safe a[w] b[w] (ha w (by omega)) (hb w (by omega))) fun k hk t ht =>
  Safe.pure _ fun m hm => ⟨ferm_len a b t, fun x hx => by
    have ha' : ReadsW m a.pop := fun i hi => by simpa using (ha i (by omega)).mono (hk.trans hm)
    have hb' : ReadsW m b.pop := fun i hi => by simpa using (hb i (by omega)).mono (hk.trans hm)
    have ah := (ha w (by omega)).mono (hk.trans hm)
    have bh := (hb w (by omega)).mono (hk.trans hm)
    simp only [fermRows, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | (hx | hx) | hx
    · exact top_reads w ah bh (ht.mono hm)
    · exact adjust_reads ah hb' x hx
    · exact adjust_reads bh ha' x hx
    · exact rows_reads true ha' (prep_reads true hb') w le_rfl x hx⟩

theorem mulFermRowsOpt_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a b : Word (w + 1)) :
    soundJudge env (mulFermRowsOpt a b) (fun rs =>
      rs.length = mulFermRowCountOpt w ∧
      listWordSum env rs ≡ (wordVal env a : ℤ) * (wordVal env b : ℤ) + mulFermBiasOpt w
        [ZMOD (modVal .ferm w : ℤ)]) :=
  soundJudge.bind (andGate_sound env a[w] b[w]) fun t ht =>
  soundJudge.pure _ ⟨ferm_len a b t, ferm_val env hw a b t ht⟩

theorem mulFermRowsOpt_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a b : Word (w + 1)) :
    completeJudge env (mulFermRowsOpt a b) (fun rs =>
      rs.length = mulFermRowCountOpt w ∧
      listWordSum env.toEnvironment rs ≡ (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ) +
        mulFermBiasOpt w [ZMOD (modVal .ferm w : ℤ)]) :=
  completeJudge.bind (andGate_complete env a[w] b[w]) fun t ht =>
  completeJudge.pure _ ⟨ferm_len a b t, ferm_val env.toEnvironment hw a b t ht⟩

/-!
## Half-size affine squares

For each pair i < j place their XOR at weight 2^(i+j+1), reusing
the column packing of the original squarer. The triangular sum is
2 A ((2^w−1)−A). A signed half-rotation recovers A²−(2^w−1)A.
-/

private def xorDigit (a b : K) : ℤ := (a + b).val

private theorem xorDigit_eq (a b : K) :
    xorDigit a b = a.val + (b.val : ℤ) - 2 * a.val * b.val := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;> decide

private theorem triangle_xor (a : ℕ → K) (w : ℕ) :
    ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range (w - (i+1)),
      xorDigit (a i) (a (i+1+j)) * 2^(i+(i+1+j)+1) =
    2 * (∑ i ∈ Finset.range w, ((a i).val : ℤ) * 2^i) *
      (2^w - 1 - ∑ i ∈ Finset.range w, ((a i).val : ℤ) * 2^i) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hgeom : ∑ i ∈ Finset.range w, (2 : ℤ)^i = 2^w - 1 := by
      clear ih
      induction w with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    have hstep : ∑ i ∈ Finset.range (w+1), ∑ j ∈ Finset.range (w+1-(i+1)),
          xorDigit (a i) (a (i+1+j)) * 2^(i+(i+1+j)+1) =
        (∑ i ∈ Finset.range w, ∑ j ∈ Finset.range (w-(i+1)),
          xorDigit (a i) (a (i+1+j)) * 2^(i+(i+1+j)+1)) +
        ∑ i ∈ Finset.range w, xorDigit (a i) (a w) * 2^(i+w+1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show w + 1 - (i + 1) = (w - (i + 1)) + 1 by omega, Finset.sum_range_succ,
        show i + 1 + (w - (i+1)) = w by omega]
    have hadd : (∑ i ∈ Finset.range w, xorDigit (a i) (a w) * 2^(i+w+1)) =
        2 * 2^w * ((1 - 2 * ((a w).val : ℤ)) * (∑ i ∈ Finset.range w, ((a i).val : ℤ) * 2^i) +
             (a w).val * (2^w - 1)) := by
      rw [← hgeom, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [xorDigit_eq, pow_succ, pow_add]
      ring
    rw [hstep, ih, hadd, Finset.sum_range_succ, pow_succ]
    rcases f2_cases (a w) with h | h
    · rw [h, show ((0 : K).val : ℤ) = 0 by rfl]; ring
    · rw [h, show ((1 : K).val : ℤ) = 1 by rfl]; ring

private def xorSlot (f : Bool) {w : ℕ} (a : Word w) (r s : ℕ) : Wire :=
  match sqrSlotPair w r s with
  | none => 0
  | some (i, j) =>
    let p := a[i]?.getD 0 + a[j]?.getD 0
    if f && !(i + j + 1 < w) then 1 + p else p

private def xorRow (f : Bool) {w : ℕ} (a : Word w) (r : ℕ) : Word w :=
  Vector.ofFn fun s : Fin w => xorSlot f a r s

private theorem xorRow_affine (f : Bool) {w : ℕ} {a : Word w} (ha : GF2Core.AffineW a)
    (r : ℕ) : GF2Core.AffineW (xorRow f a r) := by
  have hget : ∀ i : ℕ, Affine (a[i]?.getD 0) := fun i => by
    by_cases h : i < w
    · simpa [h] using ha i h
    · simp only [Vector.getElem?_eq_none (by omega : w ≤ i), Option.getD_none]
      exact affine_const _
  intro s hs
  simp only [xorRow, Vector.getElem_ofFn, xorSlot]
  split
  · exact affine_const _
  · rename_i i j _
    split_ifs
    · exact affine_add (affine_const _) (affine_add (hget i) (hget j))
    · exact affine_add (hget i) (hget j)

private theorem xorRow_reads (f : Bool) {w m : ℕ} {a : Word w} (ha : ReadsW m a)
    (r : ℕ) : ReadsW m (xorRow f a r) := by
  have hget : ∀ i : ℕ, Reads m (a[i]?.getD 0) := fun i => by
    by_cases h : i < w
    · simpa [h] using ha i h
    · simp only [Vector.getElem?_eq_none (by omega : w ≤ i), Option.getD_none]
      exact Reads.const _ _
  intro s hs
  simp only [xorRow, Vector.getElem_ofFn, xorSlot]
  split
  · exact Reads.const _ _
  · rename_i i j _
    split_ifs
    · exact Reads.add (Reads.const _ _) (Reads.add (hget i) (hget j))
    · exact Reads.add (hget i) (hget j)

private def xorTerm (e : Environment K) {w : ℕ} (a : Word w) (i j : ℕ) : ℤ :=
  xorDigit ((a[i]?.getD 0).eval e) ((a[j]?.getD 0).eval e) * 2^(i+j+1)

private theorem xorSlot_val (e : Environment K) (f : Bool) {w r s : ℕ} (hw : 1 ≤ w)
    (hr : r < w/2) (hs : s < w) (a : Word w) :
    (((xorSlot f a r s).eval e).val : ℤ) * 2^s ≡
      (match sqrSlotPair w r s with
      | none => (0 : ℤ)
      | some (i,j) => xorTerm e a i j) + off f * sqrFermSlotBias w r s [ZMOD md f w] := by
  unfold xorSlot sqrFermSlotBias
  cases hp : sqrSlotPair w r s with
  | none => simp [Expression.eval]
  | some z =>
    obtain ⟨i, j⟩ := z
    have ⟨hij, hj, hmod, _⟩ := sqrSlotPair_props hw hr hs hp
    by_cases hlt : i+j+1 < w
    · rw [Nat.mod_eq_of_lt hlt] at hmod
      simp [hlt, xorTerm, xorDigit, Expression.eval, hmod, hs]
    · have he : i+j+1 = w+s := by
        have ht : i+j+1 = i+j+1-w+w := by omega
        conv_lhs at hmod => rw [ht]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      have hneg : ∀ d : K, ((1+d).val : ℤ) = 1 - d.val := fun d => by
        rcases f2_cases d with rfl | rfl <;> decide
      have hb := (((pow_mod f w).mul_right ((2:ℤ)^s)).mul_left
        (xorDigit ((a[i]?.getD 0).eval e) ((a[j]?.getD 0).eval e))).add_right (off f * 2^s)
      cases f <;> simp only [xorTerm, xorDigit, Expression.eval, hlt, decide_false, Bool.not_false,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hneg] <;>
        rw [he, pow_add] <;>
        convert hb.symm using 1 <;> simp only [xorDigit, off, Bool.false_eq_true, ↓reduceIte] <;> ring

private def halfRows (f : Bool) {w : ℕ} (a : Word w) : ℕ → List (Word w)
  | 0 => []
  | k+1 => prep f (xorRow f a k) :: halfRows f a k

private theorem half_len (f : Bool) {w : ℕ} (a : Word w) :
    ∀ k, (halfRows f a k).length = k
  | 0 => rfl
  | k+1 => by rw [halfRows, List.length_cons, half_len]

private theorem half_affine (f : Bool) {w : ℕ} {a : Word w} (ha : GF2Core.AffineW a) :
    ∀ k, ∀ x ∈ halfRows f a k, GF2Core.AffineW x
  | 0, _, h => by cases h
  | k+1, x, h => by
    rw [halfRows, List.mem_cons] at h
    rcases h with rfl | h
    · exact prep_affine f (xorRow_affine f ha _)
    · exact half_affine f ha k x h

private theorem half_reads (f : Bool) {w m : ℕ} {a : Word w} (ha : ReadsW m a) :
    ∀ k, ∀ x ∈ halfRows f a k, ReadsW m x
  | 0, _, h => by cases h
  | k+1, x, h => by
    rw [halfRows, List.mem_cons] at h
    rcases h with rfl | h
    · exact prep_reads f (xorRow_reads f ha _)
    · exact half_reads f ha k x h

private theorem half_sum (e : Environment K) (f : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w)
    (k : ℕ) :
    -2 * (listWordSum e (halfRows f a k) + (k : ℤ) * off f) ≡
      (∑ i ∈ Finset.range k, (wordVal e (xorRow f a i) : ℤ)) + (k : ℤ) * off f [ZMOD md f w] := by
  induction k with
  | zero => simp [halfRows, listWordSum]
  | succ k ih =>
    have h := (prep_val e f hw (xorRow f a k)).add ih
    rw [halfRows, listWordSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    convert h using 1 <;> unfold val <;> ring

private theorem packed_sum (e : Environment K) (f : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    (∑ r ∈ Finset.range (w/2), (wordVal e (xorRow f a r) : ℤ)) ≡
      2 * (wordVal e a : ℤ) * (2^w - 1 - wordVal e a) + off f * sqrFermColBiasSum w w
        [ZMOD md f w] := by
  have hs := triangle_xor (fun i => (a[i]?.getD 0).eval e) w
  have he : (wordVal e a : ℤ) = ∑ i ∈ Finset.range w, (((a[i]?.getD 0).eval e).val : ℤ) * 2^i := by
    rw [wordVal_eq_sum]; push_cast; rfl
  rw [← he] at hs
  change (∑ i ∈ Finset.range w, ∑ j ∈ Finset.range (w - (i+1)), xorTerm e a i (i+1+j)) = _ at hs
  rw [← hs, ← sqrPack_sum_bij w hw (xorTerm e a), ← sqrFermPackBiasAux_eq_colBiasSum w hw,
      sqrFermPackBiasAux_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply finset_sum_modEq
  intro r hr
  rw [wordVal_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  push_cast
  apply finset_sum_modEq
  intro s hs
  have hsw := Finset.mem_range.mp hs
  simp only [Vector.getElem?_eq_getElem, hsw, Option.getD_some, xorRow, Vector.getElem_ofFn]
  exact xorSlot_val e f hw (Finset.mem_range.mp hr) hsw a

private theorem half_val (e : Environment K) (f : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    listWordSum e (halfRows f a (w/2)) + ((w/2 : ℕ) : ℤ) * off f ≡
      (wordVal e a : ℤ) * (wordVal e a + 2 * off f) +
      off f * 2^(w-1) * (sqrFermColBiasSum w w + ((w/2 : ℕ) : ℤ)) [ZMOD md f w] := by
  have hp : (2 : ℤ) * 2^(w-1) = 2^w := by rw [← pow_succ', Nat.sub_add_cancel hw]
  let c := (2 * off f - 1) * 2^(w-1)
  have hi : c * -2 ≡ 1 [ZMOD md f w] := by
    rw [show c * -2 = (1 - 2 * off f) * 2^w by unfold c; rw [← hp]; ring]
    refine ((pow_mod f w).mul_left _).trans ?_
    cases f <;> norm_num [off]
  have ht := (half_sum e f hw a (w/2)).trans
    ((packed_sum e f hw a).add_right (((w/2 : ℕ) : ℤ) * off f))
  have hz := ht.trans (((((pow_mod f w).sub_right 1).sub_right (wordVal e a : ℤ)).mul_left
    (2 * (wordVal e a : ℤ))).add_right (off f * sqrFermColBiasSum w w) |>.add_right _)
  refine (show _ ≡ _ [ZMOD md f w] from ?_).trans ((hz.mul_left c).trans ?_)
  · rw [← mul_assoc]; simpa only [one_mul] using hi.symm.mul_right
      (listWordSum e (halfRows f a (w/2)) + ((w/2 : ℕ) : ℤ) * off f)
  · have hq := (hi.mul_right ((wordVal e a : ℤ) * (wordVal e a + 2 * off f))).add_right
      (off f * 2^(w-1) * (sqrFermColBiasSum w w + ((w/2 : ℕ) : ℤ)))
    convert hq using 1 <;> simp only [c, one_mul] <;> cases f <;> simp only [off, Bool.false_eq_true, ↓reduceIte] <;> ring

def xorSqrMersRowCount (w : ℕ) := w / 2

def xorSqrMersRows {w : ℕ} (_ : 1 ≤ w) (a : Word w) : Circuit K (List (Word w)) :=
  pure (halfRows false a (w/2))

theorem xorSqrMersRows_output_len {w : ℕ} (hw : 1 ≤ w) (a : Word w) (n : ℕ) :
    ((xorSqrMersRows hw a).output n).length = xorSqrMersRowCount w := half_len _ _ _

theorem xorSqrMersRows_cost {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    CostIs (xorSqrMersRows hw a) ⟨0, 0⟩ := CostIs.pure _

theorem xorSqrMersRows_elab {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    ElabSpec (xorSqrMersRows hw a) 0 := ElabSpec.pure _

theorem xorSqrMersRows_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (a : Word w)
    (ha : aff → GF2Core.AffineW a) :
    Checked aff (xorSqrMersRows hw a) (fun rs => rs.length = xorSqrMersRowCount w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.pure _ fun h => ⟨half_len _ _ _, half_affine false (ha h) _⟩

theorem xorSqrMersRows_safe {w n : ℕ} (hw : 1 ≤ w) (a : Word w) (ha : ReadsW n a) :
    Safe n (xorSqrMersRows hw a) (fun m rs => rs.length = xorSqrMersRowCount w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.pure _ fun _ hm => ⟨half_len _ _ _, half_reads false (ha.mono hm) _⟩

private theorem mers_square (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    listWordSum e (halfRows false a (w/2)) ≡ (wordVal e a : ℤ) * wordVal e a [ZMOD (modVal .mers w : ℤ)] := by
  simpa [off, md] using half_val e false hw a

theorem xorSqrMersRows_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    soundJudge env (xorSqrMersRows hw a) (fun rs => rs.length = xorSqrMersRowCount w ∧
      listWordSum env rs ≡ (wordVal env a : ℤ) * wordVal env a [ZMOD (modVal .mers w : ℤ)]) :=
  soundJudge.pure _ ⟨half_len _ _ _, mers_square env hw a⟩

theorem xorSqrMersRows_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    completeJudge env (xorSqrMersRows hw a) (fun rs => rs.length = xorSqrMersRowCount w ∧
      listWordSum env.toEnvironment rs ≡ (wordVal env.toEnvironment a : ℤ) * wordVal env.toEnvironment a
        [ZMOD (modVal .mers w : ℤ)]) :=
  completeJudge.pure _ ⟨half_len _ _ _, mers_square env.toEnvironment hw a⟩

def xorSqrFermRowCount (w : ℕ) := w/2 + 4

def xorSqrFermBias (w : ℕ) : ℤ :=
  2^(w-1) * (sqrFermColBiasSum w w + ((w/2 : ℕ) : ℤ)) - ((w/2 : ℕ) : ℤ) - 5

private def fermSquare {w : ℕ} (a : Word (w+1)) : List (Word w) :=
  topRow w a[w] a[w] a[w] :: (adjust a[w] (negRotl1 a.pop) ++ halfRows true a.pop (w/2))

private theorem fermSquare_len {w : ℕ} (a : Word (w+1)) : (fermSquare a).length = xorSqrFermRowCount w := by
  simp [fermSquare, adjust, half_len, xorSqrFermRowCount]

private theorem double_val (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (x : Word w) :
    val e true (negRotl1 x) ≡ 2 * val e true x [ZMOD md true w] := by
  have h := wordVal_negRotl1 e hw x
  zify at h
  rw [Int.modEq_iff_dvd]
  refine ⟨((x[w-1].eval e).val : ℤ), ?_⟩
  simp only [md, off, val, modVal, ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  linarith

private theorem fermSquare_val (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    listWordSum e (fermSquare a) ≡ (wordVal e a : ℤ) * wordVal e a + xorSqrFermBias w
      [ZMOD (modVal .ferm w : ℤ)] := by
  have ht : a[w].eval e = a[w].eval e * a[w].eval e := by
    rcases f2_cases (a[w].eval e) with h | h <;> simp [h]
  have ha := (adjust_val e hw a[w] (negRotl1 a.pop)).trans ((double_val e hw a.pop).mul_left _)
  have hb := half_val e true hw a.pop
  have h := ((top_val e hw a[w] a[w] a[w] ht).add (ha.add hb)).sub_right (4 + ((w/2 : ℕ) : ℤ))
  have htgt := ((ferm_operand e a).mul (ferm_operand e a)).add_right (xorSqrFermBias w)
  refine Int.ModEq.trans ?_ htgt.symm
  rw [fermSquare, listWordSum, listWordSum_append]
  convert h using 1 <;> first | rfl | (simp only [val, xorSqrFermBias, off, ↓reduceIte]; ring)

def xorSqrFermRows {w : ℕ} (_ : 1 ≤ w) (a : Word (w+1)) : Circuit K (List (Word w)) :=
  pure (fermSquare a)

theorem xorSqrFermRows_output_len {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) (n : ℕ) :
    ((xorSqrFermRows hw a).output n).length = xorSqrFermRowCount w := fermSquare_len _

theorem xorSqrFermRows_cost {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    CostIs (xorSqrFermRows hw a) ⟨0, 0⟩ := CostIs.pure _

theorem xorSqrFermRows_elab {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    ElabSpec (xorSqrFermRows hw a) 0 := ElabSpec.pure _

theorem xorSqrFermRows_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1))
    (ha : aff → GF2Core.AffineW a) :
    Checked aff (xorSqrFermRows hw a) (fun rs => rs.length = xorSqrFermRowCount w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.pure _ fun h => ⟨fermSquare_len _, fun x hx => by
    have ha' : GF2Core.AffineW a.pop := fun i hi => by simpa using ha h i (by omega)
    have hh := ha h w (by omega)
    simp only [fermSquare, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact top_affine w hh hh hh
    · exact adjust_affine hh (affine_negRotl1 ha') x hx
    · exact half_affine true ha' _ x hx⟩

theorem xorSqrFermRows_safe {w n : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) (ha : ReadsW n a) :
    Safe n (xorSqrFermRows hw a) (fun m rs => rs.length = xorSqrFermRowCount w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.pure _ fun m hm => ⟨fermSquare_len _, fun x hx => by
    have ha' : ReadsW m a.pop := fun i hi => by simpa using (ha i (by omega)).mono hm
    have hh := (ha w (by omega)).mono hm
    simp only [fermSquare, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact top_reads w hh hh hh
    · exact adjust_reads hh (reads_negRotl1 ha') x hx
    · exact half_reads true ha' _ x hx⟩

theorem xorSqrFermRows_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    soundJudge env (xorSqrFermRows hw a) (fun rs => rs.length = xorSqrFermRowCount w ∧
      listWordSum env rs ≡ (wordVal env a : ℤ) * wordVal env a + xorSqrFermBias w
        [ZMOD (modVal .ferm w : ℤ)]) :=
  soundJudge.pure _ ⟨fermSquare_len _, fermSquare_val env hw a⟩

theorem xorSqrFermRows_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    completeJudge env (xorSqrFermRows hw a) (fun rs => rs.length = xorSqrFermRowCount w ∧
      listWordSum env.toEnvironment rs ≡ (wordVal env.toEnvironment a : ℤ) * wordVal env.toEnvironment a +
        xorSqrFermBias w [ZMOD (modVal .ferm w : ℤ)]) :=
  completeJudge.pure _ ⟨fermSquare_len _, fermSquare_val env.toEnvironment hw a⟩

/-! ## Signed low-bit normalization for Fermat channels

The two low bits absorb 1 minus the high bit. Retain only the carry
out of this pair as a sign. Now X = U(Y) − 2 (1 − 2t), so each cross
term needs only one XOR word. The width-one case uses 4 ≡ 1 mod 3.
-/

private def nextBit {w : ℕ} (a : Word (w+1)) : Wire :=
  if h : 1 < w then a[1] else 1

private def incLow {w : ℕ} (a : Word (w+1)) (c : Wire) : Word w :=
  Vector.ofFn fun i : Fin w =>
    if i.val = 0 then
      if w = 1 then a[0] + (1 + a[w]) + c else a[0] + (1 + a[w])
    else if i.val = 1 then a[i.val] + c else a[i.val]

private def normalizeF {w : ℕ} (a : Word (w+1)) : Circuit K (Word w × Wire) := do
  let c ← andGate a[0] (1 + a[w])
  let t ← andGate c (nextBit a)
  return (incLow a c, t)

private theorem normalizeF_cost {w : ℕ} (a : Word (w+1)) : CostIs (normalizeF a) ⟨2,2⟩ :=
  CostIs.bind (andGate_cost a[0] (1 + a[w])) fun c =>
  CostIs.bind (andGate_cost c (nextBit a)) fun _ => CostIs.pure _

private theorem normalizeF_elab {w : ℕ} (a : Word (w+1)) : ElabSpec (normalizeF a) 2 :=
  ElabSpec.bind (andGate_elab a[0] (1 + a[w])) fun c =>
  ElabSpec.bind (andGate_elab c (nextBit a)) fun _ => ElabSpec.pure _

private theorem normalizeF_checked {aff : Prop} {w : ℕ} (a : Word (w+1)) (ha : aff → GF2Core.AffineW a) :
    Checked aff (normalizeF a) (fun z => GF2Core.AffineW z.1 ∧ Affine z.2) :=
  Checked.bind (andGate_checked a[0] (1 + a[w]) (fun h => ha h 0 (by omega))
    (fun h => affine_add (affine_const 1) (ha h w (by omega)))) fun c hc =>
  Checked.bind (andGate_checked c (nextBit a) hc (fun h => by
    unfold nextBit; split
    · exact ha h 1 (by omega)
    · exact affine_const 1)) fun t ht =>
  Checked.pure _ fun h => ⟨by
    intro i hi
    simp only [incLow, Vector.getElem_ofFn]
    split <;> split
    · exact affine_add (affine_add (ha h 0 _) (affine_add (affine_const 1) (ha h w _))) (hc h)
    · exact affine_add (ha h 0 _) (affine_add (affine_const 1) (ha h w _))
    · exact affine_add (ha h i _) (hc h)
    · exact ha h i _, ht h⟩

private theorem normalizeF_safe {w n : ℕ} (a : Word (w+1)) (ha : ReadsW n a) :
    Safe n (normalizeF a) (fun m z => ReadsW m z.1 ∧ Reads m z.2) :=
  Safe.bind (andGate_safe a[0] (1 + a[w]) (ha 0 (by omega))
    ((Reads.const n 1).add (ha w (by omega)))) fun k hk c hc =>
  Safe.bind (andGate_safe c (nextBit a) hc (by
    unfold nextBit; split
    · exact (ha 1 (by omega)).mono hk
    · exact Reads.const k 1)) fun j hj t ht =>
  Safe.pure _ fun m hm => ⟨by
    have h := ha.mono (hk.trans (hj.trans hm))
    have hc' := hc.mono (hj.trans hm)
    intro i hi
    simp only [incLow, Vector.getElem_ofFn]
    split <;> split
    · exact ((h 0 _).add ((Reads.const m 1).add (h w _))).add hc'
    · exact (h 0 _).add ((Reads.const m 1).add (h w _))
    · exact (h i _).add hc'
    · exact h i _, ht.mono hm⟩

private def signZ (e : Environment K) (t : Wire) : ℤ := 1 - 2 * ((t.eval e).val : ℤ)

private theorem inc_value (e : Environment K) {k : ℕ} (a : Word (k+2+1)) (c t : Wire)
    (hc : c.eval e = a[0].eval e * (1 + a[k+2]).eval e)
    (ht : t.eval e = c.eval e * (nextBit a).eval e) :
    (wordVal e (incLow a c) : ℤ) + 4 * ((t.eval e).val : ℤ) =
      wordVal e a.pop + 1 - ((a[k+2].eval e).val : ℤ) := by
  have tail : (∑ i ∈ Finset.range k, ((incLow a c)[i+1+1]?.getD 0 |>.eval e).val * 2 ^ (i+1+1)) =
      ∑ i ∈ Finset.range k, (a.pop[i+1+1]?.getD 0 |>.eval e).val * 2 ^ (i+1+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i+1+1 < k+2 := by have := Finset.mem_range.mp hi; omega
    simp [Vector.getElem?_eq_getElem, hi', incLow]
  rw [wordVal_eq_sum, wordVal_eq_sum e (n:=k+2) a.pop, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_range_succ']
  rw [tail]
  have bits (x y z : K) :
      (((x + (1 + z)).val : ℤ) + 2 * (y + x * (1 + z)).val) +
        4 * ((x * (1 + z) * y).val : ℤ) = x.val + 2 * (y.val : ℤ) + 1 - z.val := by
    rcases f2_cases x with rfl | rfl <;> rcases f2_cases y with rfl | rfl <;>
      rcases f2_cases z with rfl | rfl <;> decide
  have hb := bits (a[0].eval e) (a[1].eval e) (a[k+2].eval e)
  simp [incLow, nextBit, Expression.eval] at hc ht hb ⊢
  rw [ht, hc]
  linarith
private def normalized (e : Environment K) {w : ℕ} (z : Word w × Wire) : ℤ :=
  val e true z.1 - 2 * signZ e z.2

private theorem normalizeF_val (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) (c t : Wire)
    (hc : c.eval e = a[0].eval e * (1 + a[w]).eval e)
    (ht : t.eval e = c.eval e * (nextBit a).eval e) :
    (wordVal e a : ℤ) ≡ normalized e (incLow a c, t) [ZMOD md true w] := by
  refine (ferm_operand e a).trans ?_
  cases w with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      simp [nextBit, Expression.eval] at hc ht
      simp [normalized, signZ, val, off, wordVal_eq_sum, incLow, Expression.eval, ht, hc]
      rcases f2_cases (a[0].eval e) with h0 | h0 <;>
        rcases f2_cases (a[1].eval e) with h1 | h1 <;> rw [h0, h1] <;> decide
    | succ k =>
      have := inc_value e a c t hc ht
      apply congrArg (fun x : ℤ => x % md true (k+2))
      simp only [normalized, val, off, ↓reduceIte, signZ]
      linarith

private theorem normalizeF_sound (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    soundJudge e (normalizeF a) (fun z => (wordVal e a : ℤ) ≡ normalized e z [ZMOD md true w]) :=
  soundJudge.bind (andGate_sound e a[0] (1 + a[w])) fun c hc =>
  soundJudge.bind (andGate_sound e c (nextBit a)) fun t ht =>
  soundJudge.pure _ (normalizeF_val e hw a c t hc ht)

private theorem normalizeF_complete (e : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    completeJudge e (normalizeF a) (fun z =>
      (wordVal e.toEnvironment a : ℤ) ≡ normalized e.toEnvironment z [ZMOD md true w]) :=
  completeJudge.bind (andGate_complete e a[0] (1 + a[w])) fun c hc =>
  completeJudge.bind (andGate_complete e c (nextBit a)) fun t ht =>
  completeJudge.pure _ (normalizeF_val e.toEnvironment hw a c t hc ht)


private def crossF {w : ℕ} (h : Wire) (x : Word w) := notWord (flip h (negRotl1 x))
private def signsF (w : ℕ) (h k : Wire) := flip h (flip k (negRotl1 (negRotl1 (zeroWord w))))

private theorem crossF_val (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (h : Wire) (x : Word w) :
    val e true (crossF h x) ≡ -(signZ e h * (2 * val e true x)) [ZMOD md true w] :=
  (val_not e true _).trans ((flip_val e true h _).trans ((double_val e hw x).mul_left _)).neg

private theorem signsF_val (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (h k : Wire) :
    val e true (signsF w h k) ≡ signZ e h * (signZ e k * 4) [ZMOD md true w] := by
  have hd := (double_val e hw (negRotl1 (zeroWord w))).trans ((double_val e hw _).mul_left 2)
  have hc : val e true (negRotl1 (negRotl1 (zeroWord w))) ≡ 4 [ZMOD md true w] := by
    simpa [val, wordVal_zeroWord, off] using hd
  exact (flip_val e true h _).trans (((flip_val e true k _).trans (hc.mul_left _)).mul_left _)

def signedMulFermAnds (_ : ℕ) : ℕ := 4
def signedMulFermRowCount (w : ℕ) : ℕ := w + 3
def signedMulFermBias (w : ℕ) : ℤ := -((w : ℤ) + 3)

private def signedProduct {w : ℕ} (a b : Word w × Wire) :=
  crossF a.2 b.1 :: crossF b.2 a.1 :: signsF w a.2 b.2 :: productRows true a.1 b.1

private theorem signedProduct_len {w : ℕ} (a b : Word w × Wire) :
    (signedProduct a b).length = signedMulFermRowCount w := by
  simp [signedProduct, product_len, signedMulFermRowCount]

private theorem signedProduct_val (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (a b : Word w × Wire) :
    listWordSum e (signedProduct a b) ≡ normalized e a * normalized e b + signedMulFermBias w
      [ZMOD (modVal .ferm w : ℤ)] := by
  have hp := product_val e true a.1 b.1 (fun _ => hw)
  have h := ((crossF_val e hw a.2 b.1).add ((crossF_val e hw b.2 a.1).add
    ((signsF_val e hw a.2 b.2).add hp))).add_right (signedMulFermBias w)
  simp only [signedProduct, listWordSum]
  convert h using 1 <;> first | rfl | (simp only [normalized, val, signedMulFermBias, off, ↓reduceIte]; ring)

def signedMulFermRows {w : ℕ} (a b : Word (w+1)) : Circuit K (List (Word w)) := do
  let x ← normalizeF a
  let y ← normalizeF b
  return signedProduct x y

theorem signedMulFermRows_output_len {w : ℕ} (a b : Word (w+1)) (n : ℕ) :
    ((signedMulFermRows a b).output n).length = signedMulFermRowCount w := by
  simp only [signedMulFermRows, Circuit.bind_output_eq, Circuit.pure_output_eq, signedProduct_len]

theorem signedMulFermRows_cost {w : ℕ} (a b : Word (w+1)) :
    CostIs (signedMulFermRows a b) ⟨signedMulFermAnds w, signedMulFermAnds w⟩ :=
  CostIs.bind (normalizeF_cost a) fun _ =>
  CostIs.bind (normalizeF_cost b) fun _ => CostIs.pure _

theorem signedMulFermRows_elab {w : ℕ} (a b : Word (w+1)) :
    ElabSpec (signedMulFermRows a b) (signedMulFermAnds w) :=
  ElabSpec.bind (normalizeF_elab a) fun _ =>
  ElabSpec.bind (normalizeF_elab b) fun _ => ElabSpec.pure _

theorem signedMulFermRows_checked {aff : Prop} {w : ℕ} (a b : Word (w+1))
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (signedMulFermRows a b) (fun rs =>
      rs.length = signedMulFermRowCount w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (normalizeF_checked a ha) fun z hz =>
  Checked.bind (normalizeF_checked b hb) fun q hq =>
  Checked.pure _ fun h => ⟨signedProduct_len _ _, fun x hx => by
    obtain ⟨hz', hs⟩ := hz h
    obtain ⟨hq', ht⟩ := hq h
    simp only [signedProduct, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact affine_notWord (flip_affine hs (affine_negRotl1 hq'))
    · exact affine_notWord (flip_affine ht (affine_negRotl1 hz'))
    · exact flip_affine hs (flip_affine ht (affine_negRotl1 (affine_negRotl1 (affine_zeroWord w))))
    · exact rows_affine true hz' (prep_affine true hq') w le_rfl x hx⟩

theorem signedMulFermRows_safe {w n : ℕ} (a b : Word (w+1)) (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (signedMulFermRows a b) (fun m rs => rs.length = signedMulFermRowCount w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (normalizeF_safe a ha) fun k hk z hz =>
  Safe.bind (normalizeF_safe b (hb.mono hk)) fun j hj q hq =>
  Safe.pure _ fun m hm => ⟨signedProduct_len _ _, fun x hx => by
    have hz' := hz.1.mono (hj.trans hm)
    have hs := hz.2.mono (hj.trans hm)
    have hq' := hq.1.mono hm
    have ht := hq.2.mono hm
    simp only [signedProduct, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact reads_notWord (flip_reads hs (reads_negRotl1 hq'))
    · exact reads_notWord (flip_reads ht (reads_negRotl1 hz'))
    · exact flip_reads hs (flip_reads ht (reads_negRotl1 (reads_negRotl1 (reads_zeroWord m w))))
    · exact rows_reads true hz' (prep_reads true hq') w le_rfl x hx⟩

theorem signedMulFermRows_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a b : Word (w+1)) :
    soundJudge env (signedMulFermRows a b) (fun rs => rs.length = signedMulFermRowCount w ∧
      listWordSum env rs ≡ (wordVal env a : ℤ) * wordVal env b + signedMulFermBias w
        [ZMOD (modVal .ferm w : ℤ)]) :=
  soundJudge.bind (normalizeF_sound env hw a) fun z hz =>
  soundJudge.bind (normalizeF_sound env hw b) fun q hq =>
  soundJudge.pure _ ⟨signedProduct_len _ _,
    (signedProduct_val env hw z q).trans (((hz.mul hq).add_right _).symm)⟩

theorem signedMulFermRows_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a b : Word (w+1)) :
    completeJudge env (signedMulFermRows a b) (fun rs => rs.length = signedMulFermRowCount w ∧
      listWordSum env.toEnvironment rs ≡ (wordVal env.toEnvironment a : ℤ) * wordVal env.toEnvironment b +
        signedMulFermBias w [ZMOD (modVal .ferm w : ℤ)]) :=
  completeJudge.bind (normalizeF_complete env hw a) fun z hz =>
  completeJudge.bind (normalizeF_complete env hw b) fun q hq =>
  completeJudge.pure _ ⟨signedProduct_len _ _,
    (signedProduct_val env.toEnvironment hw z q).trans (((hz.mul hq).add_right _).symm)⟩


def signedSqrFermRowCount (w : ℕ) := w/2 + 1
def signedSqrFermBias (w : ℕ) := xorSqrFermBias w - 1

private def signedSquare {w : ℕ} (a : Word w × Wire) :=
  crossF a.2 (negRotl1 a.1) :: halfRows true a.1 (w/2)

private theorem signedSquare_len {w : ℕ} (a : Word w × Wire) :
    (signedSquare a).length = signedSqrFermRowCount w := by
  simp [signedSquare, half_len, signedSqrFermRowCount]

private theorem signedSquare_val (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w × Wire) :
    listWordSum e (signedSquare a) ≡ normalized e a * normalized e a + signedSqrFermBias w
      [ZMOD (modVal .ferm w : ℤ)] := by
  have hs : signZ e a.2 * signZ e a.2 = 1 := by
    unfold signZ
    rcases f2_cases (a.2.eval e) with h | h <;> rw [h] <;> decide
  have ha := (crossF_val e hw a.2 (negRotl1 a.1)).trans
    ((((double_val e hw a.1).mul_left 2).mul_left (signZ e a.2)).neg)
  have h := (ha.add (half_val e true hw a.1)).sub_right (1 + ((w/2 : ℕ) : ℤ))
  rw [signedSquare, listWordSum]
  convert h using 1 <;> first | rfl | (simp only [normalized, val, off, ↓reduceIte,
    signedSqrFermBias, xorSqrFermBias]; first | (linear_combination 4 * hs) | ring)

def signedSqrFermRows {w : ℕ} (_ : 1 ≤ w) (a : Word (w+1)) : Circuit K (List (Word w)) := do
  let z ← normalizeF a
  return signedSquare z

theorem signedSqrFermRows_output_len {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) (n : ℕ) :
    ((signedSqrFermRows hw a).output n).length = signedSqrFermRowCount w := by
  simp only [signedSqrFermRows, Circuit.bind_output_eq, Circuit.pure_output_eq, signedSquare_len]

theorem signedSqrFermRows_cost {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    CostIs (signedSqrFermRows hw a) ⟨2, 2⟩ :=
  CostIs.bind (normalizeF_cost a) fun _ => CostIs.pure _

theorem signedSqrFermRows_elab {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    ElabSpec (signedSqrFermRows hw a) 2 :=
  ElabSpec.bind (normalizeF_elab a) fun _ => ElabSpec.pure _

theorem signedSqrFermRows_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1))
    (ha : aff → GF2Core.AffineW a) :
    Checked aff (signedSqrFermRows hw a) (fun rs =>
      rs.length = signedSqrFermRowCount w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (normalizeF_checked a ha) fun z hz =>
  Checked.pure _ fun h => ⟨signedSquare_len _, fun x hx => by
    simp only [signedSquare, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact affine_notWord (flip_affine (hz h).2 (affine_negRotl1 (affine_negRotl1 (hz h).1)))
    · exact half_affine true (hz h).1 _ x hx⟩

theorem signedSqrFermRows_safe {w n : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) (ha : ReadsW n a) :
    Safe n (signedSqrFermRows hw a) (fun m rs =>
      rs.length = signedSqrFermRowCount w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (normalizeF_safe a ha) fun _ _ z hz =>
  Safe.pure _ fun _ hm => ⟨signedSquare_len _, fun x hx => by
    have hz' := hz.1.mono hm
    simp only [signedSquare, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact reads_notWord (flip_reads (hz.2.mono hm) (reads_negRotl1 (reads_negRotl1 hz')))
    · exact half_reads true hz' _ x hx⟩

theorem signedSqrFermRows_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    soundJudge env (signedSqrFermRows hw a) (fun rs => rs.length = signedSqrFermRowCount w ∧
      listWordSum env rs ≡ (wordVal env a : ℤ) * wordVal env a + signedSqrFermBias w
        [ZMOD (modVal .ferm w : ℤ)]) :=
  soundJudge.bind (normalizeF_sound env hw a) fun z hz =>
  soundJudge.pure _ ⟨signedSquare_len _,
    (signedSquare_val env hw z).trans (((hz.mul hz).add_right _).symm)⟩

theorem signedSqrFermRows_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w+1)) :
    completeJudge env (signedSqrFermRows hw a) (fun rs => rs.length = signedSqrFermRowCount w ∧
      listWordSum env.toEnvironment rs ≡ (wordVal env.toEnvironment a : ℤ) * wordVal env.toEnvironment a +
        signedSqrFermBias w [ZMOD (modVal .ferm w : ℤ)]) :=
  completeJudge.bind (normalizeF_complete env hw a) fun z hz =>
  completeJudge.pure _ ⟨signedSquare_len _,
    (signedSquare_val env.toEnvironment hw z).trans (((hz.mul hz).add_right _).symm)⟩



/-! ## An affine lookup for the product sign and quotient high bit

Adding a bias translates the four possible values to D, D+8, E and
E+8. Whenever D and E have bit 3 clear, toggling that bit is affine.
All constants are checked before the combined path is selected.
-/
namespace Joint

def base (w C : ℕ) : ℕ :=
  if w = 19 ∧ C = 117907 then 1 else
  if w = 23 ∧ C = 3355054 then 5033556 else
  if w = 29 ∧ C = 480352222 then 56518692 else
  if w = 14 ∧ C = 8962 then 7424 else
  if C%16 < 8 then 0 else if C%16 = 8 then 2^w-C+8 else 16-C%16

def alt (w C : ℕ) : ℕ := (base w C + C) % (2^w+1)

def adjust (w C : ℕ) : ℤ := (base w C : ℤ) + 5

abbrev valid (w C : ℕ) : Prop :=
  C < 2^w ∧ base w C + 8 < 2^w ∧ alt w C + 8 < 2^w ∧
    (base w C ^^^ 8) = base w C + 8 ∧ (alt w C ^^^ 8) = alt w C + 8

private def lut (w C : ℕ) (u v : Wire) : Word w :=
  Vector.ofFn fun i : Fin w =>
    (bitScaleWord w u 8)[i.val] + (bitScaleWord w (1+v) (base w C))[i.val] +
    (bitScaleWord w v (alt w C))[i.val]

private theorem lut_affine (w C : ℕ) {u v : Wire} (hu : Affine u) (hv : Affine v) :
    GF2Core.AffineW (lut w C u v) := by
  intro i hi
  simp only [lut, Vector.getElem_ofFn]
  exact affine_add (affine_add (affine_bitScaleWord w hu 8 i hi)
    (affine_bitScaleWord w (affine_add (affine_const 1) hv) _ i hi)) (affine_bitScaleWord w hv _ i hi)

private theorem lut_reads (w C : ℕ) {m : ℕ} {u v : Wire} (hu : Reads m u) (hv : Reads m v) :
    ReadsW m (lut w C u v) := by
  intro i hi
  simp only [lut, Vector.getElem_ofFn]
  exact ((reads_bitScaleWord w hu 8 i hi).add
    (reads_bitScaleWord w ((Reads.const m 1).add hv) _ i hi)).add (reads_bitScaleWord w hv _ i hi)

private theorem eval_bit (e : Environment K) (d : Bool) (a : Wire) :
    Expression.eval e (if d then a else 0) = if d then a.eval e else 0 := by
  cases d <;> simp [Expression.eval]

private theorem lut_val (e : Environment K) {w C : ℕ} (hc : valid w C) (u v : Wire) :
    (wordVal e (lut w C u v) : ℤ) ≡ ((u.eval e).val : ℤ) * 8 +
      wordVal e (bitScaleWord w v C) + base w C [ZMOD (modVal .ferm w : ℤ)] := by
  obtain ⟨hc,hd,he,hdx,hex⟩ := hc
  let j := (if v.eval e = 0 then base w C else alt w C) + (u.eval e).val * 8
  have hj : j < 2^w := by
    have hu : (u.eval e).val ≤ 1 := by rcases f2_cases (u.eval e) with h|h <;> rw [h] <;> decide
    unfold j
    split <;> omega
  have heq : wordVal e (lut w C u v) = wordVal e (bitScaleWord w 1 j) := by
    apply congrArg toNat
    ext i hi
    simp only [lut, bitScaleWord, Vector.getElem_ofFn, j]
    rcases f2_cases (u.eval e) with hu | hu <;> rcases f2_cases (v.eval e) with hv | hv <;>
      simp [eval_bit, Expression.eval, hu, hv, show (1 : K).val = 1 from rfl,
        show (1 : K)+1 = 0 by decide, ← hdx, ← hex, Nat.testBit_xor]
    · cases (base w C).testBit i <;> cases Nat.testBit 8 i <;> simp [Expression.eval, show (1 : K)+1 = 0 by decide]
    · cases (alt w C).testBit i <;> cases Nat.testBit 8 i <;> simp [Expression.eval, show (1 : K)+1 = 0 by decide]
  rw [heq, wordVal_bitScaleWord, Nat.mod_eq_of_lt hj, wordVal_bitScaleWord, Nat.mod_eq_of_lt hc]
  change ((1 * j : ℕ) : ℤ) ≡ _ [ZMOD (modVal .ferm w : ℤ)]
  have halt : (alt w C : ℤ) ≡ (base w C : ℤ) + C [ZMOD (modVal .ferm w : ℤ)] := by
    unfold alt
    rw [Int.natCast_emod, Nat.cast_add, Int.ModEq, modVal, Int.emod_emod]
  rcases f2_cases (v.eval e) with hv | hv
  · simp [j, hv, add_comm]
  · simp only [j, hv, one_ne_zero, if_false, show (1 : K).val = 1 from rfl, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    convert halt.add_right (((u.eval e).val : ℤ) * 8) using 1 <;> ring

private def partialRows {w : ℕ} (C : ℕ) (v : Wire) (a b : Word w × Wire) :=
  crossF a.2 b.1 :: crossF b.2 a.1 :: lut w C (1+a.2+b.2) v :: productRows true a.1 b.1

private theorem partial_len {w : ℕ} (C : ℕ) (v : Wire) (a b : Word w × Wire) :
    (partialRows C v a b).length = signedMulFermRowCount w := by
  simp [partialRows, product_len, signedMulFermRowCount]

private theorem partial_val (e : Environment K) {w C : ℕ} (hw : 1 ≤ w) (hc : valid w C)
    (v : Wire) (a b : Word w × Wire) :
    listWordSum e (partialRows C v a b) ≡
      normalized e a * normalized e b + signedMulFermBias w + wordVal e (bitScaleWord w v C) + adjust w C
      [ZMOD (modVal .ferm w : ℤ)] := by
  have hl := lut_val e hc (1+a.2+b.2) v
  have hs : ((Expression.eval e (1+a.2+b.2 : Wire)).val : ℤ) * 8 =
      signZ e a.2 * (signZ e b.2 * 4) + 4 := by
    simp only [signZ, Expression.eval]
    rcases f2_cases (a.2.eval e) with ha|ha <;> rcases f2_cases (b.2.eval e) with hb|hb <;>
      rw [ha, hb] <;> decide
  rw [hs] at hl
  have hp := (crossF_val e hw a.2 b.1).add ((crossF_val e hw b.2 a.1).add
    (hl.add (product_val e true a.1 b.1 (fun _ => hw))))
  simp only [partialRows, listWordSum, adjust]
  convert hp.sub_right ((w : ℤ) + 2) using 1 <;> first | rfl | (simp only [normalized, val, signedMulFermBias, off, ↓reduceIte]; ring) | ring

def mixedRows {w : ℕ} (C : ℕ) (v : Wire) (a b : Word (w+1)) : Circuit K (List (Word w)) := do
  let x ← normalizeF a
  let y ← normalizeF b
  return partialRows C v x y

theorem mixedRows_output_len {w : ℕ} (C : ℕ) (v : Wire) (a b : Word (w+1)) (n : ℕ) :
    ((mixedRows C v a b).output n).length = signedMulFermRowCount w := by
  simp only [mixedRows, Circuit.bind_output_eq, Circuit.pure_output_eq, partial_len]

theorem mixedRows_cost {w : ℕ} (C : ℕ) (v : Wire) (a b : Word (w+1)) :
    CostIs (mixedRows C v a b) ⟨4, 4⟩ :=
  CostIs.bind (normalizeF_cost a) fun x =>
  CostIs.bind (normalizeF_cost b) fun y =>
  CostIs.pure _

theorem mixedRows_elab {w : ℕ} (C : ℕ) (v : Wire) (a b : Word (w+1)) :
    ElabSpec (mixedRows C v a b) 4 :=
  ElabSpec.bind (normalizeF_elab a) fun x =>
  ElabSpec.bind (normalizeF_elab b) fun y =>
  ElabSpec.pure _

theorem mixedRows_checked {aff : Prop} {w : ℕ} (C : ℕ) (v : Wire) (a b : Word (w+1))
    (hv : aff → Affine v) (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (mixedRows C v a b) (fun rs =>
      rs.length = signedMulFermRowCount w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (normalizeF_checked a ha) fun z hz =>
  Checked.bind (normalizeF_checked b hb) fun q hq =>
  Checked.pure _ fun h => ⟨partial_len _ _ _ _, fun x hx => by
    obtain ⟨hz', hs⟩ := hz h
    obtain ⟨hq', hf⟩ := hq h
    simp only [partialRows, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact affine_notWord (flip_affine hs (affine_negRotl1 hq'))
    · exact affine_notWord (flip_affine hf (affine_negRotl1 hz'))
    · exact lut_affine w C (affine_add (affine_add (affine_const 1) hs) hf) (hv h)
    · exact rows_affine true hz' (prep_affine true hq') w le_rfl x hx⟩

theorem mixedRows_safe {w n : ℕ} (C : ℕ) (v : Wire) (a b : Word (w+1)) (hv : Reads n v)
    (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (mixedRows C v a b) (fun m rs => rs.length = signedMulFermRowCount w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (normalizeF_safe a ha) fun k hk z hz =>
  Safe.bind (normalizeF_safe b (hb.mono hk)) fun j hj q hq =>
  Safe.pure _ fun m hm => ⟨partial_len _ _ _ _, fun x hx => by
    have hz' := hz.1.mono (hj.trans hm)
    have hs := hz.2.mono (hj.trans hm)
    have hq' := hq.1.mono hm
    have hf := hq.2.mono hm
    simp only [partialRows, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact reads_notWord (flip_reads hs (reads_negRotl1 hq'))
    · exact reads_notWord (flip_reads hf (reads_negRotl1 hz'))
    · exact lut_reads w C (((Reads.const m 1).add hs).add hf)
        (hv.mono (hk.trans (hj.trans hm)))
    · exact rows_reads true hz' (prep_reads true hq') w le_rfl x hx⟩

theorem mixedRows_sound (e : Environment K) {w C : ℕ} (hw : 1 ≤ w) (hc : valid w C)
    (v : Wire) (a b : Word (w+1)) :
    soundJudge e (mixedRows C v a b) (fun rs => rs.length = signedMulFermRowCount w ∧
      listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b + signedMulFermBias w +
        wordVal e (bitScaleWord w v C) + adjust w C [ZMOD (modVal .ferm w : ℤ)]) :=
  soundJudge.bind (normalizeF_sound e hw a) fun z hz =>
  soundJudge.bind (normalizeF_sound e hw b) fun q hq =>
  soundJudge.pure _ ⟨partial_len _ _ _ _, (partial_val e hw hc v z q).trans
    (((((hz.mul hq).add_right _).add_right _).add_right _).symm)⟩

theorem mixedRows_complete (e : ProverEnvironment K) {w C : ℕ} (hw : 1 ≤ w) (hc : valid w C)
    (v : Wire) (a b : Word (w+1)) :
    completeJudge e (mixedRows C v a b) (fun rs => rs.length = signedMulFermRowCount w ∧
      listWordSum e.toEnvironment rs ≡ (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b +
        signedMulFermBias w + wordVal e.toEnvironment (bitScaleWord w v C) + adjust w C
        [ZMOD (modVal .ferm w : ℤ)]) :=
  completeJudge.bind (normalizeF_complete e hw a) fun z hz =>
  completeJudge.bind (normalizeF_complete e hw b) fun q hq =>
  completeJudge.pure _ ⟨partial_len _ _ _ _, (partial_val e.toEnvironment hw hc v z q).trans
    (((((hz.mul hq).add_right _).add_right _).add_right _).symm)⟩

theorem exposed_lut_zero (e : Environment K) {w C : ℕ} (hw : 2 ≤ w)
    (hb : (base w C).testBit 1 = false) (ha : (alt w C).testBit 1 = false) (u v : Wire) :
    ((lut w C u v)[1]'(by omega)).eval e = 0 := by
  simp [lut, bitScaleWord, Expression.eval, hb, ha, show Nat.testBit 8 1 = false by decide]

theorem exposed_partial_shape (e : Environment K) {w C : ℕ} (hw : 2 ≤ w)
    (hb : (base w C).testBit 1 = false) (ha : (alt w C).testBit 1 = false)
    (v : Wire) (a b : Word w × Wire) :
    ∃ x y z tail, partialRows C v a b = x :: y :: z :: tail ∧ (z[1]'(by omega)).eval e = 0 := by
  refine ⟨_, _, _, _, rfl, ?_⟩
  exact exposed_lut_zero e hw hb ha _ _

theorem exposed_lut_three (e : Environment K) {w C : ℕ} (hw : 4 ≤ w)
    (hb : (base w C).testBit 3 = false) (ha : (alt w C).testBit 3 = false) (u v : Wire) :
    ((lut w C u v)[3]'(by omega)).eval e = u.eval e := by
  simp [lut, bitScaleWord, Expression.eval, hb, ha, show Nat.testBit 8 3 = true by decide]

theorem exposed_partial_exact {w C : ℕ} (v : Wire) (a b : Word w × Wire) :
    ∃ x y tail, partialRows C v a b = x :: y :: lut w C (1+a.2+b.2) v :: tail :=
  ⟨_, _, _, rfl⟩

abbrev exposedLutVal := @lut_val
abbrev exposedLut := lut
abbrev exposedPartialRows := @partialRows
abbrev exposedPartialVal := @partial_val
abbrev exposedPartialLen := @partial_len
abbrev exposedNormalizeF := @normalizeF
abbrev exposedNormalizeFSound := @normalizeF_sound
abbrev exposedNormalizeFComplete := @normalizeF_complete
abbrev exposedNormalizeFCost := @normalizeF_cost
abbrev exposedNormalizeFElab := @normalizeF_elab
abbrev exposedNormalizeFChecked := @normalizeF_checked
abbrev exposedNormalizeFSafe := @normalizeF_safe

end Joint

end Solution.BabyJubJubScalarMulGF2.GF2RnsKara
