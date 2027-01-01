import Solution.BabyJubJubScalarMulFixedBaseBLS12381.WideDivide

/-! Compute the final ordinate as twelve signed segments and fold the final product. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding.Last

open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

abbrev Dig := Fin 8 → Wire
abbrev Column := Fin 254 → Wire
abbrev Matrix := Fin 8 → Fin 254 → ℕ

def channel (k : Fin 12) (i : Fin 8) (j : Fin 254) : ℕ :=
  (weight 33 1 i j / 2 ^ (22*k.val)) % 2 ^ 22

def channelMass (k : ℕ) :=
  tableSum 8 (fun i => tableSum 254 (fun j => (2 ^ (33*i+j) % q / 2 ^ (22*k)) % 2 ^ 22))

set_option maxHeartbeats 26000000 in
theorem channel_mass (k : Fin 12) : channelMass k.val ≤ 2591832020 := by
  fin_cases k <;> decide +kernel

theorem preBound {v : Fin 8 → ℤ} {w : Fin 254 → ℤ}
    (hv : ∀ i, |v i| < 5017514388237976600576) (hw : ∀ j, |w j| < 2 ^ 1)
    (t : Fin 8 → Fin 254 → ℕ) (hs : (∑ i, ∑ j, t i j) ≤ 2591832020) :
    |weighted v w t| < 13004554452245899133383627243521 := by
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

theorem channel_eq (i : Fin 8) (j : Fin 254) :
    (∑ k : Fin 12, (2 : Fq) ^ (22 * k.val) * (channel k i j : Fq)) =
      2 ^ (33 * i.val) * 2 ^ (1 * j.val) := by
  have hb : weight 33 1 i j < 2 ^ 264 :=
    lt_trans (Nat.mod_lt _ (by decide : 0 < q)) (by decide)
  have he : ∑ k : Fin 12, (2 : ℕ) ^ (22 * k.val) * channel k i j = weight 33 1 i j := by
    simp only [channel, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Fin.val_succ, Fin.val_zero, add_zero, mul_zero, pow_zero, one_mul, Nat.div_one]
    omega
  have hq := congrArg (fun u : ℕ => (u:Fq)) he
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hq
  rw [hq, weight, ZMod.natCast_mod]; push_cast; rw [pow_add]

theorem channel_product (v : Fin 8 → ℤ) (w : Fin 254 → ℤ) :
    ((∑ k : Fin 12, 2 ^ (22 * k.val) * weighted v w (channel k) : ℤ) : Fq) =
      ((∑ i, (2 ^ (33 * i.val) : ℤ) * v i : ℤ) : Fq) *
      ((∑ j, (2 ^ (1 * j.val) : ℤ) * w j : ℤ) : Fq) := by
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
    _ = (v i : Fq) * w j * ∑ k : Fin 12, (2 : Fq) ^ (22*k.val) * (channel k i j : Fq) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ = _ := by rw [hc]; ring

def rows (a : Dig) (b : Column) :
    (m : ℕ) → (Fin m → Matrix) → Circuit Host (Fin m → Wire)
  | 0, _ => pure Fin.elim0
  | m + 1, t => do
    let r ← rows a b m (fun i => t i.succ)
    let h ← form 254 b 8 a (t 0)
    return Fin.cases h r

instance rowsCost (a : Dig) (b : Column) (m : ℕ) (t : Fin m → Matrix) :
    Cost.HasCost (rows a b m t) ⟨8*m, 8*m⟩ := by
  induction m with
  | zero => unfold rows; exact ⟨CostIs.pure _⟩
  | succ m ih =>
    unfold rows
    exact ⟨CostIs.bind (ih _).count fun r =>
      CostIs.bind (formCost _ _ _ _ _).count fun h => CostIs.pure (@Fin.cases m (fun _ => Wire) h r)⟩

instance rowsMeta (a : Dig) (b : Column) (m : ℕ) (t : Fin m → Matrix) :
    Metadata.Facts (rows a b m t) := by
  induction m with
  | zero => unfold rows; infer_instance
  | succ m ih =>
    unfold rows
    refine @Metadata.bindMetadata _ _ _ _ (ih _) (fun r => ?_)
    infer_instance

theorem rows_checked {aff : Prop} (a : Dig) (b : Column) (m : ℕ) (t : Fin m → Matrix)
    (ha : aff → ∀ i, Affine (a i)) (hb : aff → ∀ i, Affine (b i)) :
    Shape.Checked aff (rows a b m t) (fun z => ∀ i, Affine (z i)) := by
  induction m with
  | zero => unfold rows; exact Shape.Checked.pure _ fun _ i => Fin.elim0 i
  | succ m ih =>
    unfold rows
    apply Shape.Checked.bind (ih _); intro r hr
    apply Shape.Checked.bind (form_checked _ _ _ _ _ ha hb); intro h hh
    apply Shape.Checked.pure
    intro hf i; cases i using Fin.cases
    · exact hh hf
    · exact hr hf _

theorem rows_safe {n : ℕ} {a : Dig} {b : Column} (m : ℕ) (t : Fin m → Matrix)
    (ha : ∀ i, Access.Reads n (a i)) (hb : ∀ i, Access.Reads n (b i)) :
    Access.Safe n (rows a b m t) (fun k z => ∀ i, Access.Reads k (z i)) := by
  induction m with
  | zero => unfold rows; exact Access.Safe.pure _ fun _ _ i => Fin.elim0 i
  | succ m ih =>
    unfold rows
    apply Access.Safe.bind (ih _); intro k1 h1 r hr
    apply Access.Safe.bind (form_safe _ (fun i => Access.readsLater (ha i) h1)
      (fun j => Access.readsLater (hb j) h1)); intro k2 h2 h hh
    apply Access.Safe.pure
    intro k hk i; cases i using Fin.cases
    · exact Access.readsLater hh hk
    · exact Access.readsLater (hr _) (h2.trans hk)

theorem rows_sound (env : Environment Host) (a : Dig) (b : Column) (m : ℕ) (t : Fin m → Matrix)
    (v : Fin 8 → ℤ) (w : Fin 254 → ℤ)
    (ha : ∀ i, (a i).eval env = (v i : Host)) (hb : ∀ j, (b j).eval env = (w j : Host)) :
    soundJudge env (rows a b m t) (fun z => ∀ i, (z i).eval env = (weighted v w (t i) : Host)) := by
  induction m with
  | zero => unfold rows; exact soundJudge.pure _ fun i => Fin.elim0 i
  | succ m ih =>
    unfold rows
    apply soundJudge.bind (ih _); intro r hr
    apply soundJudge.bind (form_sound env _ _ _ _ _ _ _ ha hb); intro h hh
    apply soundJudge.pure
    intro i; cases i using Fin.cases
    · exact hh
    · exact hr _
theorem rows_complete (env : ProverEnvironment Host) (a : Dig) (b : Column) (m : ℕ) (t : Fin m → Matrix)
    (v : Fin 8 → ℤ) (w : Fin 254 → ℤ)
    (ha : ∀ i, (a i).eval env.toEnvironment = (v i : Host)) (hb : ∀ j, (b j).eval env.toEnvironment = (w j : Host)) :
    completeJudge env (rows a b m t) (fun z => ∀ i, (z i).eval env.toEnvironment = (weighted v w (t i) : Host)) := by
  induction m with
  | zero => unfold rows; exact completeJudge.pure _ fun i => Fin.elim0 i
  | succ m ih =>
    unfold rows
    apply completeJudge.bind (ih _); intro r hr
    apply completeJudge.bind (form_complete env _ _ _ _ _ _ _ ha hb); intro h hh
    apply completeJudge.pure
    intro i; cases i using Fin.cases
    · exact hh
    · exact hr _

abbrev Four := Fin 3 → Wire
abbrev Twelve := Fin 12 → Wire

def spread {α : Type} (z : α) (a : Fin 3 → α) (i : Fin 12) :=
  if i.val % 4 = 0 then a ⟨i.val / 4,by omega⟩ else z

def strip (z : Twelve) (a : Four) (i : Fin 12) :=
  z i - spread (constWire 0) a i

theorem strip_checked {z : Twelve} {a : Four}
    (hz : ∀ i, Affine (z i)) (ha : ∀ i, Affine (a i)) :
    ∀ i, Affine (strip z a i) := by
  intro i
  apply (hz i).sub
  unfold spread
  split
  · exact ha _
  · exact Affine.const _

theorem strip_reads {k : ℕ} {z : Twelve} {a : Four}
    (hz : ∀ i, Access.Reads k (z i)) (ha : ∀ i, Access.Reads k (a i)) :
    ∀ i, Access.Reads k (strip z a i) := by
  intro i
  apply Access.minus (hz i)
  unfold spread
  split
  · exact ha _
  · exact Access.constReads _ _

def TAt (env : Environment Host) (z : Twelve) (v : Fq) : Prop :=
  ∃ a : Fin 12 → ℤ, (∀ i, (z i).eval env = (a i : Host)) ∧
    (∀ i, |a i| < 2^104) ∧ ((∑ i, (2 ^ (22 * i.val) : ℤ) * a i : ℤ) : Fq) = v

theorem strip_at {env : Environment Host} {z : Twelve} {y : Four}
    {v : Fin 8 → ℤ} {w : Fin 254 → ℤ} {Y X L : Fq}
    (hv : ∀ i, |v i| < 5017514388237976600576) (hw : ∀ i, |w i| < 2^1)
    (he : ((∑ i, (2 ^ (33 * i.val) : ℤ) * v i : ℤ) : Fq) = X)
    (hf : ((∑ i, (2 ^ (1 * i.val) : ℤ) * w i : ℤ) : Fq) = L)
    (hy : Parts env y 88 Y) (hz : ∀ i, (z i).eval env = (weighted v w (channel i) : Host)) :
    TAt env (strip z y) (X * L - Y) := by
  obtain ⟨u,hu,hbu,rfl⟩ := hy
  refine ⟨fun i => weighted v w (channel i) - spread 0 u i, ?_, ?_, ?_⟩
  · intro i
    simp only [strip, spread, circuit_norm, hz, Int.cast_sub]
    split
    · rw [hu]
    · simp [constWire,circuit_norm]
  · intro i
    have hm : ∑ k, ∑ j, channel i k j ≤ 2591832020 := by
      simpa only [channelMass, tableSum_eq, channel, weight, one_mul] using channel_mass i
    have h := preBound hv hw _ hm
    have h' : |spread 0 u i| < 2^88 := by unfold spread; split; exact hbu _; simp
    dsimp only; rw [abs_lt] at h h' ⊢; omega
  · simp only [mul_sub, Finset.sum_sub_distrib, Int.cast_sub, channel_product, he, hf]
    have hh : ∑ i : Fin 12, (2 ^ (22 * i.val) : ℤ) * spread 0 u i =
        ∑ i : Fin 3, (2 ^ (88 * i.val) : ℤ) * u i := by
      simp [Fin.sum_univ_succ,spread]
    rw [hh]

set_option maxHeartbeats 18000000 in
theorem finalSmall : CoeffSmall 12 254 22 1 10 := by
  unfold CoeffSmall; decide +kernel

theorem folded_at {env : Environment Host} {v : Fin 12 → ℤ} {w : Fin 254 → ℤ}
    {l h : Wire} {V W : Fq} (hv : ∀ i, |v i| < 2 ^ 104) (hw : ∀ j, |w j| < 2 ^ 1)
    (he : ((∑ i, (2 ^ (22 * i.val) : ℤ) * v i : ℤ) : Fq) = V)
    (hf : ((∑ i, (2 ^ (1 * i.val) : ℤ) * w i : ℤ) : Fq) = W)
    (hl : l.eval env = (weighted v w (lowWeight 22 1) : Host))
    (hh : h.eval env = (weighted v w (highWeight 22 1) : Host)) :
    FoldSpec env (l, h) 115 (V * W) := by
  have hs := finalSmall
  simp only [CoeffSmall, tableSum_eq] at hs
  rw [← he, ← hf]
  exact ⟨_, _, hl, hh, weighted_bound (s:=10) (r:=127) hv hw _ hs.1,
    weighted_bound (s:=10) (r:=127) hv hw _ hs.2, weighted_eq 22 1 v w⟩

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding.Last
