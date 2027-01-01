import Mathlib.Tactic

/-! Kernel-checked public coefficient interval certificates for the high-window
quotient approximation. These certify the independent-bit coefficient sums;
they do not by themselves establish the circuit's word decomposition. -/

def certQ : ℤ := 21888242871839275222246405745257275088548364400416034343698204186575808495617
def certT : ℤ := 2^254

def certDigits (h d : Nat) : List (Nat × ℤ) :=
  let base : List (Nat × ℤ) := [(1,-1),(4,-1),(6,1),(8,-1),(11,1),(13,-1),
    (16,1),(18,1),(22,1),(25,-1),(27,1),(32,-1),(34,1)]
  base.map fun (j,s) => (j + (if d = 2 then 1 else 0) - (if h = 33 then 1 else 0),s)

def certCoeff (h d i : Nat) : ℤ :=
  certT * ((certDigits h d).map fun (j,s) =>
    if h ≤ i+j then s * (2 : ℤ)^(i+j-h) else 0).sum - d * certQ * (2 : ℤ)^i

def certLower (h c d : Nat) : ℤ :=
  ((List.range (h+c)).map fun i => min 0 (certCoeff h d i)).sum - d*certQ

def certUpper (h c d : Nat) : ℤ :=
  ((List.range (h+c)).map fun i => max 0 (certCoeff h d i)).sum

theorem q34_single_certificate :
    -576*certT ≤ 100*certLower 34 2 1 ∧ 100*certUpper 34 2 1 ≤ 446*certT := by
  constructor <;> decide

theorem q34_double_certificate :
    -6813*certT ≤ 1000*certLower 34 2 2 ∧ 1000*certUpper 34 2 2 ≤ 4216*certT := by
  constructor <;> decide

theorem q34_wide_certificate :
    -7410*certT ≤ 1000*certLower 34 3 2 ∧ 1000*certUpper 34 3 2 ≤ 4216*certT := by
  constructor <;> decide

theorem q33_single_certificate :
    -562*certT ≤ 100*certLower 33 2 1 ∧ 100*certUpper 33 2 1 ≤ 446*certT := by
  constructor <;> decide

private theorem list_bits_bound (xs : List Nat) (c x : Nat → ℤ)
    (hx : ∀ i ∈ xs, x i = 0 ∨ x i = 1) :
    (xs.map fun i => min 0 (c i)).sum ≤ (xs.map fun i => c i*x i).sum ∧
    (xs.map fun i => c i*x i).sum ≤ (xs.map fun i => max 0 (c i)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hx a (by simp)
    have ht := ih (fun i hi => hx i (by simp [hi]))
    simp only [List.map_cons, List.sum_cons]
    rcases ha with ha | ha <;> simp only [ha, mul_zero, mul_one] <;>
      constructor <;> nlinarith [min_le_left (0 : ℤ) (c a),
        min_le_right (0 : ℤ) (c a), le_max_left (0 : ℤ) (c a),
        le_max_right (0 : ℤ) (c a)]

/-- For arbitrary Boolean high bits and a bounded nonnegative low-tail term,
    the precomputed row bounds hold independently of bit correlations. -/
theorem quotient_cert_interval (h c d : Nat) (x : Nat → ℤ) (tail : ℤ)
    (hx : ∀ i < h+c, x i = 0 ∨ x i = 1)
    (htail : 0 ≤ tail ∧ tail ≤ d*certQ) :
    certLower h c d ≤ ((List.range (h+c)).map fun i => certCoeff h d i * x i).sum - tail ∧
    ((List.range (h+c)).map fun i => certCoeff h d i * x i).sum - tail ≤ certUpper h c d := by
  have hb := list_bits_bound (List.range (h+c)) (certCoeff h d) x (by
    intro i hi
    exact hx i (List.mem_range.mp hi))
  unfold certLower certUpper
  constructor <;> linarith [hb.1, hb.2, htail.1, htail.2]

theorem quotient34_single_bound (x : Nat → ℤ) (tail : ℤ)
    (hx : ∀ i < 36, x i = 0 ∨ x i = 1)
    (ht : 0 ≤ tail ∧ tail ≤ certQ) :
    let err := ((List.range 36).map fun i => certCoeff 34 1 i * x i).sum - tail;
    -576*certT ≤ 100*err ∧ 100*err ≤ 446*certT := by
  dsimp
  have h := quotient_cert_interval 34 2 1 x tail hx (by simpa using ht)
  have hc := q34_single_certificate
  constructor <;> nlinarith [h.1, h.2, hc.1, hc.2]

theorem quotient34_double_bound (x : Nat → ℤ) (tail : ℤ)
    (hx : ∀ i < 36, x i = 0 ∨ x i = 1)
    (ht : 0 ≤ tail ∧ tail ≤ 2*certQ) :
    let err := ((List.range 36).map fun i => certCoeff 34 2 i * x i).sum - tail;
    -6813*certT ≤ 1000*err ∧ 1000*err ≤ 4216*certT := by
  dsimp
  have h := quotient_cert_interval 34 2 2 x tail hx (by simpa using ht)
  have hc := q34_double_certificate
  constructor <;> nlinarith [h.1, h.2, hc.1, hc.2]

theorem quotient34_wide_bound (x : Nat → ℤ) (tail : ℤ)
    (hx : ∀ i < 37, x i = 0 ∨ x i = 1)
    (ht : 0 ≤ tail ∧ tail ≤ 2*certQ) :
    let err := ((List.range 37).map fun i => certCoeff 34 2 i * x i).sum - tail;
    -7410*certT ≤ 1000*err ∧ 1000*err ≤ 4216*certT := by
  dsimp
  have h := quotient_cert_interval 34 3 2 x tail hx (by simpa using ht)
  have hc := q34_wide_certificate
  constructor <;> nlinarith [h.1, h.2, hc.1, hc.2]

theorem quotient33_single_bound (x : Nat → ℤ) (tail : ℤ)
    (hx : ∀ i < 35, x i = 0 ∨ x i = 1)
    (ht : 0 ≤ tail ∧ tail ≤ certQ) :
    let err := ((List.range 35).map fun i => certCoeff 33 1 i * x i).sum - tail;
    -562*certT ≤ 100*err ∧ 100*err ≤ 446*certT := by
  dsimp
  have h := quotient_cert_interval 33 2 1 x tail hx (by simpa using ht)
  have hc := q33_single_certificate
  constructor <;> nlinarith [h.1, h.2, hc.1, hc.2]

/-- The signed coefficient sum is exactly the error of the linearized
    approximation; no independence assumption is needed for this identity. -/
theorem quotient_coefficient_identity (h c d : Nat) (x : Nat → ℤ) :
    ((List.range (h+c)).map fun i => certCoeff h d i * x i).sum =
      certT * ((List.range (h+c)).map fun i =>
        (((certDigits h d).map fun (j,s) =>
          if h ≤ i+j then s * (2 : ℤ)^(i+j-h) else 0).sum) * x i).sum -
      d * certQ * ((List.range (h+c)).map fun i => (2 : ℤ)^i * x i).sum := by
  generalize List.range (h+c) = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    unfold certCoeff
    ring

/-- Exact relationship between a quotient split and the public coefficient
    sum. The caller establishes the quotient split and low-tail bound. -/
theorem quotient_split_identity (h c d : Nat) (x : Nat → ℤ)
    (W low k : ℤ)
    (hk : k = W * ((List.range (h+c)).map fun i => (2 : ℤ)^i * x i).sum + low) :
    W * certT * ((List.range (h+c)).map fun i =>
      (((certDigits h d).map fun (j,s) =>
        if h ≤ i+j then s * (2 : ℤ)^(i+j-h) else 0).sum) * x i).sum - d*certQ*k =
    W * ((List.range (h+c)).map fun i => certCoeff h d i * x i).sum - d*certQ*low := by
  rw [quotient_coefficient_identity, hk]
  ring

/-- Scaled interval for the true low word, avoiding fractional arithmetic. -/
theorem quotient_split_interval (h c d : Nat) (x : Nat → ℤ)
    (W low k : ℤ) (hW : 0 ≤ W) (hlo : 0 ≤ low ∧ low ≤ W)
    (hx : ∀ i < h+c, x i = 0 ∨ x i = 1)
    (hk : k = W * ((List.range (h+c)).map fun i => (2 : ℤ)^i * x i).sum + low) :
    certLower h c d * W ≤
      W * certT * ((List.range (h+c)).map fun i =>
        (((certDigits h d).map fun (j,s) =>
          if h ≤ i+j then s * (2 : ℤ)^(i+j-h) else 0).sum) * x i).sum - d*certQ*k ∧
      W * certT * ((List.range (h+c)).map fun i =>
        (((certDigits h d).map fun (j,s) =>
          if h ≤ i+j then s * (2 : ℤ)^(i+j-h) else 0).sum) * x i).sum - d*certQ*k ≤
      certUpper h c d * W := by
  rw [quotient_split_identity h c d x W low k hk]
  have hb := list_bits_bound (List.range (h+c)) (certCoeff h d) x (by
    intro i hi
    exact hx i (List.mem_range.mp hi))
  have hp : 0 ≤ (d : ℤ)*certQ := mul_nonneg (by exact Nat.cast_nonneg d) (by norm_num [certQ])
  have h1 := mul_nonneg hW (sub_nonneg.mpr hb.1)
  have h2 := mul_nonneg hW (sub_nonneg.mpr hb.2)
  have h3 := mul_nonneg hp (sub_nonneg.mpr hlo.2)
  have h4 := mul_nonneg hp hlo.1
  unfold certLower certUpper
  constructor <;> nlinarith [h1, h2, h3, h4]
