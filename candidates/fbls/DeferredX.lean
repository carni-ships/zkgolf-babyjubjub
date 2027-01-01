import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Interpolated

/-! Defer x as eight signed segments. Original 66-bit limbs occupy even indices. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3

set_option exponentiation.threshold 1024
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def rowDigits (x : Lam) (i : Fin 17) : Wire :=
  bitsSum x.2 (15 * i.val) (if i.val = 16 then 14 else 15)

theorem rowDigits_affine {x : Lam} (h : LamAffine x) : ∀ i, Affine (rowDigits x i) :=
  fun i => bitsSum_affine _ _ _ h.2

theorem rowDigits_reads {n : ℕ} {x : Lam} (h : LamReads n x) :
    ∀ i, Access.Reads n (rowDigits x i) := fun i => bitsSum_reads _ _ _ h.2

theorem rowDigits_partial (m k : ℕ) :
    (∑ i : Fin m, 2 ^ (15 * i.val) * (k / 2 ^ (15 * i.val) % 2 ^ 15)) +
    2 ^ (15 * m) * (k / 2 ^ (15 * m)) = k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul]
    have hv := Nat.mod_add_div (k / 2 ^ (15 * m)) (2 ^ 15)
    nlinarith only [ih, congrArg (fun a => 2 ^ (15*m) * a) hv]

set_option maxHeartbeats 1000000 in
theorem rowDigits_at {env : Environment Host} {x : Lam} {v : ℕ} (h : LamAt env x v) :
    ∃ u : Fin 17 → ℤ, (∀ i, (rowDigits x i).eval env = (u i : Host)) ∧
      (∀ i, |u i| < 2 ^ 15) ∧ (∀ i, 0 ≤ u i) ∧
      ((∑ i, (2 ^ (15 * i.val) : ℤ) * u i : ℤ) : Fq) = v := by
  obtain ⟨-,k,rfl,hlt,hmap⟩ := h
  refine ⟨fun i => ((k.val / 2 ^ (15 * i.val) % 2 ^ 15 : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Int.cast_natCast]
    unfold rowDigits
    split
    next hi =>
      rw [hi, (bitsSum_eval env x.2 k hlt hmap (15 * 16) 14 (by decide) (by decide)).2,
        Nat.mod_eq_of_lt (by omega : k.val / 2 ^ (15*16) < 2 ^ 14),
        Nat.mod_eq_of_lt (by omega : k.val / 2 ^ (15*16) < 2 ^ 15)]
    next hi =>
      exact (bitsSum_eval env x.2 k hlt hmap (15 * i.val) 15 (by omega) (by decide)).2
  · intro i
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast Nat.mod_lt (k.val / 2 ^ (15 * i.val)) (show 0 < 2 ^ 15 by decide)
  · exact fun i => Int.natCast_nonneg _
  · have he := rowDigits_partial 17 k.val
    rw [Nat.div_eq_of_lt (show k.val < 2 ^ (15 * 17) by omega), mul_zero, add_zero] at he
    have hz : (∑ i : Fin 17, (2 ^ (15 * i.val) : ℤ) * ((k.val / 2 ^ (15 * i.val) % 2 ^ 15 : ℕ) : ℤ)) =
        (k.val : ℤ) := by exact_mod_cast he
    rw [hz, Int.cast_natCast]

def channelMass (k : ℕ) :=
  tableSum 17 (fun i => tableSum 17 (fun j => ((2 ^ (15*i+15*j) % q + offsetQ (i+j) * q) / 2 ^ (33*k)) % 2 ^ 33))

set_option maxHeartbeats 7000000 in
theorem channel_mass (k : Fin 8) : channelMass k.val < 2 ^ 38 := by
  fin_cases k <;> decide +kernel

theorem channel_bound (k : Fin 8) {v : Fin 17 → ℤ} {w : Fin 17 → ℤ}
    (hv : ∀ i, |v i| < 2 ^ 15) (hw : ∀ i, |w i| < 2 ^ 15) :
    |weighted v w (channel k)| < 2 ^ 68 := by
  apply weighted_bound (s := 5) (r := 33) hv hw
  simpa only [channelMass, tableSum_eq, channel, weight] using channel_mass k

theorem channel_eq (i : Fin 17) (j : Fin 17) :
    (∑ k : Fin 8, (2 : Fq) ^ (33 * k.val) * (channel k i j : Fq)) =
      2 ^ (15 * i.val) * 2 ^ (15 * j.val) := by
  have hb : weight 15 15 i j + offsetQ (i.val+j.val) * q < 2 ^ 264 := by
    have ht := offsetQ_le ⟨i.val+j.val, by omega⟩
    have hh : weight 15 15 i j < q := Nat.mod_lt _ (by decide)
    change offsetQ (i.val+j.val) ≤ 952 at ht
    unfold q Specs.BabyJubJub.q at hh ⊢
    omega
  have he : ∑ k : Fin 8, (2 : ℕ) ^ (33 * k.val) * channel k i j =
      weight 15 15 i j + offsetQ (i.val+j.val) * q := by
    simp only [channel, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Fin.val_succ, Fin.val_zero, add_zero, mul_zero, pow_zero, one_mul, Nat.div_one]
    omega
  have hq := congrArg (fun u : ℕ => (u:Fq)) he
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hq
  rw [hq, weight, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul]
  have h0 : (q : Fq) = 0 := ZMod.natCast_self q
  rw [h0,mul_zero,add_zero]
  push_cast
  rw [pow_add]

theorem channel_product (v : Fin 17 → ℤ) (w : Fin 17 → ℤ) :
    ((∑ k : Fin 8, 2 ^ (33 * k.val) * weighted v w (channel k) : ℤ) : Fq) =
      ((∑ i, (2 ^ (15 * i.val) : ℤ) * v i : ℤ) : Fq) *
      ((∑ j, (2 ^ (15 * j.val) : ℤ) * w j : ℤ) : Fq) := by
  unfold weighted
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [← mul_assoc, mul_right_comm _ _ (w j : Fq)]
  have hc := channel_eq i j
  calc
    _ = (v i : Fq) * w j * ∑ k : Fin 8, (2 : Fq) ^ (33*k.val) * (channel k i j : Fq) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ = _ := by rw [hc]; ring

def WideAt (env : Environment Host) (x : WideX) (r : ℕ) (X : Fq) : Prop :=
  ∃ v : Fin 8 → ℤ, (∀ i, (x i).eval env = (v i : Host)) ∧
    (∀ i, |v i| < 2 ^ 66 + (r:ℤ) * (2 ^ 67 + 2 ^ 66 + 2 ^ 33)) ∧
    ((∑ i, (2 ^ (33 * i.val) : ℤ) * v i : ℤ) : Fq) = X

private def stretch {α : Type} (z : α) (x : Fin 4 → α) (i : Fin 8) :=
  if i.val % 2 = 0 then x ⟨i.val / 2, by omega⟩ else z

def digits (x : Limb4) : WideX := stretch (constWire 0) (difference x (lit4 0))

theorem digits_affine {x : Limb4} (h : Limb4Affine x) : ∀ i, Affine (digits x i) := by
  intro i
  unfold digits stretch
  split
  · exact difference_affine h (lit4_affine 0) _
  · exact Affine.const _

theorem digits_reads {k : ℕ} {x : Limb4} (h : Limb4Reads k x) : ∀ i, Access.Reads k (digits x i) := by
  intro i
  unfold digits stretch
  split
  · exact difference_reads h (lit4_reads _ 0) _
  · exact Access.constReads _ _

theorem digits_at {env : Environment Host} {x : Limb4} {v : ℕ} (h : Limb4At env x v) :
    WideAt env (digits x) 0 (v : Fq) := by
  obtain ⟨a,ha,hb,he⟩ := difference_at h (lit4_at env 0 (by decide))
  refine ⟨stretch 0 a, ?_, ?_, ?_⟩
  · intro i
    unfold digits stretch
    split
    · exact ha _
    · simp [circuit_norm,constWire]
  · intro i
    unfold stretch
    split
    · simpa using hb ⟨i.val / 2, by omega⟩
    · simp
  · simp only [Nat.cast_zero,sub_zero] at he
    rw [← he]
    congr 1
    simp [Fin.sum_univ_succ,stretch]
    <;> ring


/-- Allow all 66 bits of the top limb. This extra space carries the quotient
used when compressing a table point. -/
theorem digitsWide_at {env : Environment Host} {x0 x1 x2 x3 : Wire} {v : ℕ}
    (hv : v < 2^264)
    (h0 : x0.eval env = ((v % 2^66 : ℕ) : Host))
    (h1 : x1.eval env = ((v / 2^66 % 2^66 : ℕ) : Host))
    (h2 : x2.eval env = ((v / 2^132 % 2^66 : ℕ) : Host))
    (h3 : x3.eval env = ((v / 2^198 : ℕ) : Host)) :
    WideAt env (digits (x0,x1,x2,x3)) 0 (v : Fq) := by
  let a : Fin 4 → ℤ := ![((v % 2^66 : ℕ) : ℤ), ((v / 2^66 % 2^66 : ℕ) : ℤ),
    ((v / 2^132 % 2^66 : ℕ) : ℤ), ((v / 2^198 : ℕ) : ℤ)]
  refine ⟨stretch 0 a,?_,?_,?_⟩
  · intro i
    unfold digits stretch
    split
    · have ha : ∀ j, (difference (x0,x1,x2,x3) (lit4 0) j).eval env = (a j : Host) := by
        intro j
        fin_cases j <;> simp [difference,lit4,circuit_norm,constWire,a,h0,h1,h2,h3] <;> norm_cast
      exact ha _
    · simp [circuit_norm,constWire]
  · intro i
    unfold stretch
    split
    · have ha : ∀ j, |a j| < 2^66 := by
        intro j
        fin_cases j <;> norm_num [a,abs_lt] <;> omega
      simpa using ha ⟨i.val / 2, by omega⟩
    · simp
  · have he : ∑ i, (2^(33*i.val) : ℤ) * stretch 0 a i = (v:ℤ) := by
      norm_num [Fin.sum_univ_succ,stretch,a]
      omega
    rw [he]
    simp


def xBias (i : Fin 8) : ℕ := ![147573952593385960990,147573952591045404643,147573952592475664384,147573952594184693139,147573952596683110549,147573952598211517633,147573952592032647775,147573952589682366454] i

theorem xBias_bound (i : Fin 8) : 2^67 ≤ xBias i ∧ xBias i < 2^67+2^33 := by
  fin_cases i <;> decide +kernel

theorem xBias_mod : ((∑ i : Fin 8, 2^(33*i.val)*(xBias i : ℤ) : ℤ) : Fq) = 168698 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  decide +kernel

def stepX (z x y : WideX) : WideX :=
  fun i => z i - x i - y i - constWire (xBias i)

theorem stepX_at {env : Environment Host} {z x y : WideX} {r : ℕ} {l X Y : Fq}
    {v : Fin 17 → ℤ} {w : Fin 17 → ℤ} (hv : ∀ i, |v i| < 2 ^ 15) (hw : ∀ i, |w i| < 2 ^ 15)
    (hvn : ∀ i, 0 ≤ v i) (hwn : ∀ i, 0 ≤ w i)
    (hv' : ((∑ i, (2 ^ (15 * i.val) : ℤ) * v i : ℤ) : Fq) = l)
    (hw' : ((∑ j, (2 ^ (15 * j.val) : ℤ) * w j : ℤ) : Fq) = l)
    (hx : WideAt env x r X) (hy : WideAt env y 0 Y)
    (hz : ∀ i, (z i).eval env = (weighted v w (channel i) : Host)) :
    WideAt env (stepX z x y) (r + 1) (l * l - X - Y - 168698) := by
  obtain ⟨a,ha,ba,rfl⟩ := hx
  obtain ⟨b,hb,bb,rfl⟩ := hy
  let c (i : Fin 8) : ℤ := xBias i
  refine ⟨fun i => weighted v w (channel i) - a i - b i - c i, ?_, ?_, ?_⟩
  · intro i
    simp only [stepX,c,constWire,circuit_norm,ha,hb,hz]
    push_cast; rfl
  · intro i
    have h1 := ba i
    have h2 := bb i
    have h3 := channel_bound i hv hw
    have hc := xBias_bound i
    have hn : 0 ≤ weighted v w (channel i) := by
      unfold weighted
      apply Finset.sum_nonneg
      intro t _
      refine mul_nonneg (hvn t) ?_
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (Int.natCast_nonneg _) (hwn j)
    rw [abs_lt] at h1 h2 h3 ⊢
    dsimp only [c]
    omega
  · have hc : ((∑ i : Fin 8, (2 ^ (33 * i.val) : ℤ) * c i : ℤ) : Fq) = 168698 := xBias_mod
    simp only [mul_sub,Finset.sum_sub_distrib,Int.cast_sub,channel_product,hv',hw',hc]

def advance (lam : Lam) (x : WideX) (y : Limb4) : Circuit Host WideX := do
  let z ← interpolated (rowDigits lam)
  return stepX z x (digits y)

instance advanceCost (lam : Lam) (x : WideX) (y : Limb4) :
    Cost.HasCost (advance lam x y) ⟨33,33⟩ := by
  unfold advance; infer_instance

instance advanceMeta (lam : Lam) (x : WideX) (y : Limb4) :
    Metadata.Facts (advance lam x y) := by
  unfold advance; infer_instance

theorem advance_checked {aff : Prop} {lam : Lam} {x : WideX} {y : Limb4}
    (hl : aff → LamAffine lam) (hx : aff → ∀ i, Affine (x i)) (hy : aff → Limb4Affine y) :
    Shape.Checked aff (advance lam x y) (fun z => ∀ i, Affine (z i)) := by
  unfold advance
  apply Shape.Checked.bind (interpolated_checked _ (fun h => rowDigits_affine (hl h)))
  intro z hz
  exact Shape.Checked.pure _ (fun h i => (((hz h i).sub (hx h i)).sub (digits_affine (hy h) i)).sub (Affine.const _))

theorem advance_safe {k : ℕ} {lam : Lam} {x : WideX} {y : Limb4}
    (hl : LamReads k lam) (hx : ∀ i, Access.Reads k (x i)) (hy : Limb4Reads k y) :
    Access.Safe k (advance lam x y) (fun n z => ∀ i, Access.Reads n (z i)) := by
  unfold advance
  apply Access.Safe.bind (interpolated_safe (rowDigits_reads hl))
  intro n hn z hz
  apply Access.Safe.pure
  intro m hm i
  exact Access.readsLater (Access.minus (Access.minus (Access.minus (hz i)
    (Access.readsLater (hx i) hn)) (Access.readsLater (digits_reads hy i) hn))
    (Access.constReads _ _)) hm

theorem advance_sound (env : Environment Host) {lam : Lam} {x : WideX} {y : Limb4}
    {r l q' : ℕ} {X : Fq} (hl : LamAt env lam l) (hx : WideAt env x r X) (hy : WideAt env (digits y) 0 (q':Fq)) :
    soundJudge env (advance lam x y) (fun z => WideAt env z (r+1) ((l:Fq)*l - X - q' - 168698)) := by
  obtain ⟨v,ha,hv,hvn,hv'⟩ := rowDigits_at hl
  unfold advance
  apply soundJudge.bind (interpolated_sound env _ _ ha)
  intro z hz
  exact soundJudge.pure _ (stepX_at hv hv hvn hvn hv' hv' hx hy hz)

theorem advance_complete (env : ProverEnvironment Host) {lam : Lam} {x : WideX} {y : Limb4}
    {r l q' : ℕ} {X : Fq} (hl : LamAt env.toEnvironment lam l) (hx : WideAt env.toEnvironment x r X)
    (hy : WideAt env.toEnvironment (digits y) 0 (q':Fq)) :
    completeJudge env (advance lam x y) (fun z => WideAt env.toEnvironment z (r+1) ((l:Fq)*l - X - q' - 168698)) := by
  obtain ⟨v,ha,hv,hvn,hv'⟩ := rowDigits_at hl
  unfold advance
  apply completeJudge.bind (interpolated_complete env _ _ ha)
  intro z hz
  exact completeJudge.pure _ (stepX_at hv hv hvn hvn hv' hv' hx hy hz)


def singleDigits (x : Lam) (i : Fin 254) : Wire := bitsSum x.2 (1 * i.val) 1

theorem singleDigits_affine {x : Lam} (h : LamAffine x) : ∀ i, Affine (singleDigits x i) :=
  fun i => bitsSum_affine _ _ _ h.2

theorem singleDigits_reads {n : ℕ} {x : Lam} (h : LamReads n x) :
    ∀ i, Access.Reads n (singleDigits x i) := fun i => bitsSum_reads _ _ _ h.2

theorem single_partial (m k : ℕ) :
    (∑ i : Fin m, 2 ^ (1 * i.val) * (k / 2 ^ (1 * i.val) % 2)) +
    2 ^ (1 * m) * (k / 2 ^ (1 * m)) = k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul]
    have hv := Nat.mod_add_div (k / 2 ^ (1 * m)) 2
    change k / 2 ^ (1*m) % 2 + 2 * (k / 2 ^ (1*m) / 2 ^ 1) = k / 2 ^ (1*m) at hv
    nlinarith only [ih, congrArg (fun a => 2 ^ (1*m) * a) hv]

set_option maxHeartbeats 1000000 in
theorem singleDigits_at {env : Environment Host} {x : Lam} {v : ℕ} (h : LamAt env x v) :
    Parts env (singleDigits x) 1 (v : Fq) := by
  obtain ⟨-,k,rfl,hlt,hmap⟩ := h
  refine ⟨fun i => ((k.val / 2 ^ (1 * i.val) % 2 : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro i
    rw [Int.cast_natCast]
    exact (bitsSum_eval env x.2 k hlt hmap (1 * i.val) 1 (by omega) (by decide)).2
  · intro i
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast Nat.mod_lt (k.val / 2 ^ (1 * i.val)) (show 0 < 2 by decide)
  · have he := single_partial 254 k.val
    rw [Nat.div_eq_of_lt (show k.val < 2 ^ (1 * 254) from hlt), mul_zero, add_zero] at he
    have hz : (∑ i : Fin 254, (2 ^ (1 * i.val) : ℤ) * ((k.val / 2 ^ (1 * i.val) % 2 : ℕ) : ℤ)) =
        (k.val : ℤ) := by exact_mod_cast he
    rw [hz, Int.cast_natCast]

set_option maxHeartbeats 10000000 in
theorem deltaMass :
    tableSum 8 (fun i => tableSum 254 (fun j => (2 ^ (33*i + 1*j) % q) % 2 ^ 127)) ≤ 79783422106754690124990817078989314340820 ∧
    tableSum 8 (fun i => tableSum 254 (fun j => (2 ^ (33*i + 1*j) % q) / 2 ^ 127)) ≤ 79783422106754690124990817078989314340820 := by
  decide +kernel

theorem deltaBound {v : Fin 8 → ℤ} {w : Fin 254 → ℤ}
    (hv : ∀ i, |v i| < 5017514388237976600576) (hw : ∀ j, |w j| < 2 ^ 1)
    (t : Fin 8 → Fin 254 → ℕ) (hs : (∑ i, ∑ j, t i j) ≤ 79783422106754690124990817078989314340820) :
    |weighted v w t| < 401091735847043972775273738248354185589541867248185091691223449 := by
  unfold weighted
  calc
    _ ≤ ∑ i, |v i * ∑ j, (t i j : ℤ) * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (5017514388237976600576 : ℤ) * (∑ j, (t i j : ℤ) * 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      apply mul_le_mul (hv i).le _ (abs_nonneg _) (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by have := hw j; omega) (by positivity)
    _ = ((∑ i, ∑ j, t i j : ℕ) : ℤ) * 5017514388237976600576 * 1 := by
      simp only [Nat.cast_sum, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ < _ := by omega

def wideDelta (lam : Lam) (x y : WideX) : Circuit Host H2 :=
  bilinear 8 254 33 1 (fun i => x i - y i) (singleDigits lam)

instance wideDeltaCost (lam : Lam) (x y : WideX) : Cost.HasCost (wideDelta lam x y) ⟨16, 16⟩ := by
  unfold wideDelta; infer_instance

instance wideDeltaMeta (lam : Lam) (x y : WideX) : Metadata.Facts (wideDelta lam x y) := by
  unfold wideDelta; infer_instance

theorem wideDelta_checked {aff : Prop} (lam : Lam) (x y : WideX)
    (hl : aff → LamAffine lam) (hx : aff → ∀ i, Affine (x i)) (hy : aff → ∀ i, Affine (y i)) :
    Shape.Checked aff (wideDelta lam x y) H2Affine :=
  bilinear_checked _ _ _ _ _ _ (fun h i => (hx h i).sub (hy h i)) (fun h => singleDigits_affine (hl h))

theorem wideDelta_safe {k : ℕ} {lam : Lam} {x y : WideX}
    (hl : LamReads k lam) (hx : ∀ i, Access.Reads k (x i)) (hy : ∀ i, Access.Reads k (y i)) :
    Access.Safe k (wideDelta lam x y) H2Reads :=
  bilinear_safe _ _ (fun i => Access.minus (hx i) (hy i)) (singleDigits_reads hl)

theorem wide_difference {env : Environment Host} {x y : WideX} {r s : ℕ} {X Y : Fq}
    (hx : WideAt env x r X) (hy : WideAt env y s Y) (hr : r + s ≤ 22) :
    ∃ v : Fin 8 → ℤ, (∀ i, (x i - y i).eval env = (v i : Host)) ∧
      (∀ i, |v i| < 5017514388237976600576) ∧ ((∑ i, (2 ^ (33 * i.val) : ℤ) * v i : ℤ) : Fq) = X-Y := by
  obtain ⟨a,ha,ba,rfl⟩ := hx
  obtain ⟨b,hb,bb,rfl⟩ := hy
  refine ⟨fun i => a i - b i, ?_, ?_, ?_⟩
  · intro i; simp only [circuit_norm,ha,hb,Int.cast_sub]
  · intro i
    have h1 := ba i
    have h2 := bb i
    dsimp only
    rw [abs_lt] at h1 h2 ⊢
    omega
  · simp only [mul_sub,Finset.sum_sub_distrib,Int.cast_sub]

theorem wideDelta_sound (env : Environment Host) {lam : Lam} {x y : WideX} {l r s : ℕ} {X Y : Fq}
    (hl : LamAt env lam l) (hx : WideAt env x r X) (hy : WideAt env y s Y)
    (hr : r + s ≤ 22) :
    soundJudge env (wideDelta lam x y) (fun c => TightSpec env c 401091735847043972775273738248354185589541867248185091691223449 ((X - Y) * l)) := by
  obtain ⟨v, hva, hv, he⟩ := wide_difference hx hy hr
  obtain ⟨w, hwb, hw, rfl'⟩ := singleDigits_at hl
  unfold wideDelta bilinear
  apply soundJudge.bind (form_sound env _ _ _ _ _ _ _ hva hwb); intro l' hl'
  apply soundJudge.bind (form_sound env _ _ _ _ _ _ _ hva hwb); intro h hh
  have ht := deltaMass
  simp only [tableSum_eq] at ht
  exact soundJudge.pure _ ⟨_,_,hl',hh, deltaBound hv hw _ ht.1,
    deltaBound hv hw _ ht.2, by rw [weighted_eq 33 1 v w,he,rfl']⟩

theorem wideDelta_complete (env : ProverEnvironment Host) {lam : Lam} {x y : WideX} {l r s : ℕ} {X Y : Fq}
    (hl : LamAt env.toEnvironment lam l) (hx : WideAt env.toEnvironment x r X) (hy : WideAt env.toEnvironment y s Y)
    (hr : r + s ≤ 22) :
    completeJudge env (wideDelta lam x y) (fun c => TightSpec env.toEnvironment c 401091735847043972775273738248354185589541867248185091691223449 ((X - Y) * l)) := by
  obtain ⟨v, hva, hv, he⟩ := wide_difference hx hy hr
  obtain ⟨w, hwb, hw, rfl'⟩ := singleDigits_at hl
  unfold wideDelta bilinear
  apply completeJudge.bind (form_complete env _ _ _ _ _ _ _ hva hwb); intro l' hl'
  apply completeJudge.bind (form_complete env _ _ _ _ _ _ _ hva hwb); intro h hh
  have ht := deltaMass
  simp only [tableSum_eq] at ht
  exact completeJudge.pure _ ⟨_,_,hl',hh, deltaBound hv hw _ ht.1,
    deltaBound hv hw _ ht.2, by rw [weighted_eq 33 1 v w,he,rfl']⟩

def slopeCheck (sign : Bool) (lam : Lam) (xQ : Limb4) (xP : WideX) (y0 sum yQ : H2) : Circuit Host Unit := do
  let r ← wideDelta lam (digits xQ) xP
  check 82 (by decide) (ordinate sign r (align y0) sum (align yQ))

instance slopeCheckCost (sign : Bool) (lam : Lam) (xQ : Limb4) (xP : WideX) (y0 sum yQ : H2) :
    Cost.HasCost (slopeCheck sign lam xQ xP y0 sum yQ) ⟨182,184⟩ := by
  unfold slopeCheck; infer_instance

instance slopeCheckMeta (sign : Bool) (lam : Lam) (xQ : Limb4) (xP : WideX) (y0 sum yQ : H2) :
    Metadata.Facts (slopeCheck sign lam xQ xP y0 sum yQ) := by
  unfold slopeCheck; infer_instance

theorem slopeCheck_checked {aff : Prop} (sign : Bool) {lam : Lam} {xQ : Limb4} {xP : WideX} {y0 sum yQ : H2}
    (hl : aff → LamAffine lam) (hq : aff → Limb4Affine xQ) (hp : aff → ∀ i, Affine (xP i))
    (hy : aff → H2Affine y0) (hs : aff → H2Affine sum) (ht : aff → H2Affine yQ) :
    Shape.Checked aff (slopeCheck sign lam xQ xP y0 sum yQ) (fun _ => True) := by
  unfold slopeCheck
  apply Shape.Checked.bind (wideDelta_checked _ _ _ hl (fun h => digits_affine (hq h)) hp)
  intro r hr
  exact check_checked _ _ _ (fun h => ordinate_affine sign (hr h) (align_affine (hy h)) (hs h) (align_affine (ht h)))

theorem slopeCheck_safe {k : ℕ} (sign : Bool) {lam : Lam} {xQ : Limb4} {xP : WideX} {y0 sum yQ : H2}
    (hl : LamReads k lam) (hq : Limb4Reads k xQ) (hp : ∀ i, Access.Reads k (xP i))
    (hy : H2Reads k y0) (hs : H2Reads k sum) (ht : H2Reads k yQ) :
    Access.Safe k (slopeCheck sign lam xQ xP y0 sum yQ) (fun _ _ => True) := by
  unfold slopeCheck
  apply Access.Safe.bind (wideDelta_safe hl (digits_reads hq) hp)
  intro k1 h1 r hr
  exact check_safe _ _ (ordinate_reads sign hr (align_reads (H2Reads_later hy h1))
    (H2Reads_later hs h1) (align_reads (H2Reads_later ht h1)))

theorem slopeCheck_sound (env : Environment Host) (sign : Bool)
    {lam : Lam} {xQ : Limb4} {xP : WideX} {y0 sum yQ : H2} {l q' step : ℕ} {p : Fq} {y s t : ℤ}
    (hl : LamAt env lam l) (hq : Limb4At env xQ q') (hp : WideAt env xP step p) (hstep : step ≤ 22)
    (hy : H2AtSigned env y0 y) (hs : TightSpec env sum 401091735847043972775295516319837125651203523223060724856756634 (s : Fq)) (ht : H2AtSigned env yQ t) :
    soundJudge env (slopeCheck sign lam xQ xP y0 sum yQ)
      (fun _ => ((q' : Fq) - p) * l + ((if sign then (1 : ℤ) else -1 : ℤ) : Fq) * (y + (s : Fq)) - t = 0) := by
  unfold slopeCheck
  apply soundJudge.bind (wideDelta_sound env hl (digits_at hq) hp (by omega))
  intro r hr
  exact check_sound env _ _ _ _ (ordinate_at sign hr (align_at hy) hs (align_at ht))

theorem slopeCheck_complete (env : ProverEnvironment Host) (sign : Bool)
    {lam : Lam} {xQ : Limb4} {xP : WideX} {y0 sum yQ : H2} {l q' step : ℕ} {p : Fq} {y s t : ℤ}
    (hl : LamAt env.toEnvironment lam l) (hq : Limb4At env.toEnvironment xQ q')
    (hp : WideAt env.toEnvironment xP step p) (hstep : step ≤ 22) (hy : H2AtSigned env.toEnvironment y0 y)
    (hs : TightSpec env.toEnvironment sum 401091735847043972775295516319837125651203523223060724856756634 (s : Fq)) (ht : H2AtSigned env.toEnvironment yQ t)
    (hz : ((q' : Fq) - p) * l + ((if sign then (1 : ℤ) else -1 : ℤ) : Fq) * (y + (s : Fq)) - t = 0) :
    completeJudge env (slopeCheck sign lam xQ xP y0 sum yQ) (fun _ => True) := by
  unfold slopeCheck
  apply completeJudge.bind (wideDelta_complete env hl (digits_at hq) hp (by omega))
  intro r hr
  exact check_complete env _ _ _ _ (ordinate_at sign hr (align_at hy) hs (align_at ht)) hz


end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding
