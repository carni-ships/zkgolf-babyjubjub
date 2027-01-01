import Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve
import Solution.BabyJubJubScalarMulFixedBaseGF2.ProgressionPrime

/-!
Build pairs of canonical Montgomery coordinates by advancing a fixed Edwards
increment. Only the first point of each window needs binary scalar multiplication.
Accumulate homogeneous coordinates and use batch inversion before constructing
the vector. A zero denominator takes the same totalized branch as edToMont.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.Progression

open Specs.BabyJubJub
open Solution.BabyJubJubScalarMulFixedBaseGF2.GroupLaw
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve

private def coords (P : Point) : ℕ × ℕ :=
  let M := edToMont P
  (M.u.val, M.v.val)

private theorem coords_spec (P : Point) :
    (coords P).1 < q ∧ (coords P).2 < q ∧
    edToMont P = ⟨(coords P).1, (coords P).2⟩ := by
  refine ⟨ZMod.val_lt (edToMont P).u, ZMod.val_lt (edToMont P).v, ?_⟩
  simp only [coords, ZMod.natCast_zmod_val]

/-- Homogeneous Edwards coordinates with a common nonzero denominator. -/
private structure Proj where
  x : Fq
  y : Fq
  z : Fq

private def Represents (R : Proj) (P : Point) : Prop :=
  R.z ≠ 0 ∧ R.x = P.x * R.z ∧ R.y = P.y * R.z

private def forward (R : Proj) (Q : Point) : Proj :=
  let zz := R.z * R.z
  let t := d * R.x * Q.x * R.y * Q.y
  let plus := zz + t
  let minus := zz - t
  ⟨R.z * (R.x * Q.y + R.y * Q.x) * minus,
   R.z * (R.y * Q.y - a * R.x * Q.x) * plus, plus * minus⟩

private theorem forward_repr {R : Proj} {P Q : Point} (hR : Represents R P)
    (hP : OnCurve P) (hQ : OnCurve Q) : Represents (forward R Q) (add P Q) := by
  obtain ⟨hz, hx, hy⟩ := hR
  obtain ⟨hu, hv⟩ := add_denom_ne_zero hP hQ
  have hu' : R.z * R.z + d * R.x * Q.x * R.y * Q.y =
      (1 + d * P.x * Q.x * P.y * Q.y) * (R.z * R.z) := by rw [hx, hy]; ring
  have hv' : R.z * R.z - d * R.x * Q.x * R.y * Q.y =
      (1 - d * P.x * Q.x * P.y * Q.y) * (R.z * R.z) := by rw [hx, hy]; ring
  unfold Represents
  dsimp only [forward, add]
  rw [hu', hv', hx, hy]
  refine ⟨mul_ne_zero (mul_ne_zero hu (mul_ne_zero hz hz)) (mul_ne_zero hv (mul_ne_zero hz hz)), ?_, ?_⟩
  · linear_combination -(P.x * Q.y + P.y * Q.x) * (1 - d * P.x * Q.x * P.y * Q.y) *
      R.z ^ 4 * (inv_mul_cancel₀ hu)
  · linear_combination -(P.y * Q.y - a * P.x * Q.x) * (1 + d * P.x * Q.x * P.y * Q.y) *
      R.z ^ 4 * (inv_mul_cancel₀ hv)

/-- Coordinates (u / den, v / den) with one denominator per pair. -/
private structure Scaled where
  u : Fq
  v : Fq
  den : Fq

private def scale (R : Proj) : Scaled :=
  let den := (R.z - R.y) * R.x
  if den = 0 then
    let M := edToMont ⟨R.x / R.z, R.y / R.z⟩
    ⟨M.u, M.v, 1⟩
  else ⟨(R.z + R.y) * R.x, (R.z + R.y) * R.z, den⟩

private def recover (S : Scaled) (r : Fq) : ℕ × ℕ := ((S.u * r).val, (S.v * r).val)

private theorem scale_spec {R : Proj} {P : Point} (hR : Represents R P) :
    (scale R).den ≠ 0 ∧ recover (scale R) (scale R).den⁻¹ = coords P := by
  obtain ⟨hz, hx, hy⟩ := hR
  unfold scale
  dsimp only
  split
  · simp [recover, coords, hx, hy, hz]
  · rename_i hd
    refine ⟨hd, ?_⟩
    rw [hx, hy, show R.z - P.y * R.z = (1 - P.y) * R.z by ring] at hd ⊢
    have hx0 : P.x ≠ 0 := by intro h; simp [h] at hd
    have hy0 : 1 - P.y ≠ 0 := by intro h; simp [h] at hd
    simp only [recover, coords, edToMont]
    congr 2 <;> field_simp [hz, hx0, hy0]

/-- The two passes implement Montgomery's trick. Each row stores the product
    of all denominators before it. The reverse pass starts with one inverse. -/
private def finish : List (Fq × Scaled) → Fq → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], _, out => out
  | (pre, S) :: rest, inv, out =>
    finish rest (inv * S.den) (recover S (inv * pre) :: out)

private def fill (Q : Point) : ℕ → Proj → Fq → List (Fq × Scaled) → List (ℕ × ℕ)
  | 0, _, f, l => finish l f⁻¹ []
  | n + 1, R, f, l =>
    let S := scale R
    fill Q n (forward R Q) (f * S.den) ((f, S) :: l)

private theorem finish_length (l : List (Fq × Scaled)) (r : Fq) (out : List (ℕ × ℕ)) :
    (finish l r out).length = l.length + out.length := by
  induction l generalizing r out with
  | nil => simp [finish]
  | cons v l ih => cases v; rw [finish, ih]; simp; omega

private theorem fill_length (n : ℕ) (R : Proj) (Q : Point) (f : Fq) (l : List (Fq × Scaled)) :
    (fill Q n R f l).length = l.length + n := by
  induction n generalizing R f l with
  | zero => simp [fill, finish_length]
  | succ n ih => rw [fill, ih]; simp; omega

private theorem fill_spec (n : ℕ) {R : Proj} {P Q : Point} (hR : Represents R P)
    (hP : OnCurve P) (hQ : OnCurve Q) {f : Fq} (hf : f ≠ 0) (l : List (Fq × Scaled)) :
    fill Q n R f l =
      finish l f⁻¹ ((List.range n).map (fun i => coords (add P (smul i Q)))) := by
  induction n generalizing P R f l with
  | zero => simp [fill]
  | succ n ih =>
    obtain ⟨hd, hs⟩ := scale_spec hR
    have left : (f * (scale R).den)⁻¹ * (scale R).den = f⁻¹ := by field_simp
    have right : (f * (scale R).den)⁻¹ * f = (scale R).den⁻¹ := by field_simp
    rw [fill, ih (forward_repr hR hP hQ) (add_onCurve hP hQ) (mul_ne_zero hf hd),
        finish, left, right, hs, List.range_succ_eq_map, List.map_cons, List.map_map]
    have stepEq (i : ℕ) : add (add P Q) (smul i Q) = add P (smul (i+1) Q) := by
      rw [add_assoc hP hQ (smul_onCurve hQ i), add_comm Q (smul i Q)]
      rfl
    simp only [smul, add_zero, Function.comp_def, stepEq]

private def rows (n : ℕ) (P Q : Point) : Vector (ℕ × ℕ) n :=
  ⟨(fill Q n ⟨P.x, P.y, 1⟩ 1 []).toArray, by simp [fill_length]⟩

private theorem rows_spec {n : ℕ} {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (j : Fin n) : (rows n P Q).get j = coords (add P (smul j.val Q)) := by
  have hr : Represents ⟨P.x, P.y, 1⟩ P := by simp [Represents]
  change (fill Q n ⟨P.x, P.y, 1⟩ 1 []).toArray[j.val]'(by simp [fill_length]) = _
  simp only [fill_spec n hr hP hQ one_ne_zero, finish, List.getElem_toArray,
    List.getElem_map, List.getElem_range]

/-- The high 16-bit index advances by 2^235 G_half. -/
def initialRows (w : ℕ) : Vector (ℕ × ℕ) (2 ^ w) :=
  rows (2 ^ w) (add (mul (2 ^ 234) G_half) P4) (mul (2 ^ 235) G_half)

def initial (w : ℕ) : Fin (2 ^ w) → ℕ × ℕ := (initialRows w).get

theorem initial_spec (w : ℕ) (j : Fin (2 ^ w)) :
    (initial w j).1 < q ∧ (initial w j).2 < q ∧
    edToMont (add (add (smul (2 ^ 234) G_half) P4) (smul j.val (smul (2 ^ 235) G_half))) =
      ⟨(initial w j).1, (initial w j).2⟩ := by
  unfold initial initialRows
  rw [mul_eq_smul G_half_onCurve (by decide : 2^234 < 2^scalarBits),
    mul_eq_smul G_half_onCurve (by decide : 2^235 < 2^scalarBits),
    rows_spec (add_onCurve (smul_onCurve G_half_onCurve _) P4_onCurve) (smul_onCurve G_half_onCurve _)]
  exact coords_spec _

private theorem mul_zero_point (k : ℕ) : smul k zero = zero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [smul, ih, zero_add]

private theorem killed_gcd {P : Point} (hP : OnCurve P) (m n : ℕ)
    (hm : smul m P = zero) (hn : smul n P = zero) : smul (m.gcd n) P = zero := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simpa only [Nat.gcd_zero_left] using hn
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hm
    have e : smul (n % m + m * (n / m)) P = zero := by rw [Nat.mod_add_div, hn]
    rwa [smul_add hP, Nat.mul_comm m, smul_mul hP, hm, mul_zero_point, add_zero] at e

private theorem signed_ne_zero (w e : ℕ) (hw : w ≤ 17) (j : Fin (2 ^ w)) :
    smul ((2 * j.val + 1) * 2 ^ e) G_half ≠ zero := by
  have hj : j.val < 2 ^ 17 :=
    lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  have hlt : 2 * j.val + 1 < order := by unfold order; omega
  have oddCop := order_prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by positivity) hlt)
  have twoCop : Nat.Coprime order 2 := by decide
  have cop := oddCop.mul_right (twoCop.pow_right e)
  intro heq
  have h := killed_gcd G_half_onCurve order _ smul_l_G_half heq
  rw [cop.gcd_eq_one] at h
  have hne : G_half ≠ zero := by unfold G_half G_half_xNat G_half_yNat zero; decide
  exact hne (by simpa only [smul, zero_add] using h)

/-- Store successive odd multiples of the first point. -/
def signedRows (w e : ℕ) : Vector (ℕ × ℕ) (2 ^ w) :=
  let P := mul (2 ^ e) G_half
  rows (2 ^ w) P (add P P)

def signed (w e : ℕ) : Fin (2 ^ w) → ℕ × ℕ := (signedRows w e).get

theorem signed_spec (w e : ℕ) (hw : w ≤ 17) (he : e < 254) (j : Fin (2 ^ w)) :
    (signed w e j).1 < q ∧ (signed w e j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ e) G_half ≠ zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ e) G_half) =
      ⟨(signed w e j).1, (signed w e j).2⟩ := by
  have hk : 2 ^ e < 2 ^ scalarBits := Nat.pow_lt_pow_right (by decide : 1 < 2) he
  have hP := smul_onCurve G_half_onCurve (2 ^ e)
  have index : 2 ^ e + j.val * (2 ^ e + 2 ^ e) = (2 * j.val + 1) * 2 ^ e := by ring
  simp only [signed, signedRows, mul_eq_smul G_half_onCurve hk,
    rows_spec hP (add_onCurve hP hP)]
  simp only [← smul_add G_half_onCurve,
    ← smul_mul G_half_onCurve, index]
  have h := coords_spec (smul ((2 * j.val + 1) * 2 ^ e) G_half)
  exact ⟨h.1, h.2.1, signed_ne_zero w e hw j, h.2.2⟩

end Solution.BabyJubJubScalarMulFixedBaseGF2.Progression
