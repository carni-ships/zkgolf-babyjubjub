import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4FinalizeOdd
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table12_0b

/-! Signed-odd `254 = 11 + 19×12 + 15` windowed fixed-base scalar multiplication on BabyJubJub
for `base8` using deferred-y Montgomery addition (`Crt4Mont`), order-4 coset `P4`, 2D factorized
table lookups (`Table12`), and 4-limb `(66, 66, 66, 56)` 2-carry CRT arithmetic (`Crt4Finalize`). -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed12

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq Point base8 scalarBits OnCurve)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.GroupLaw
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontCurve
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Mont
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4FinalizeOdd
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table11 (montToLimbs base8_inSubgroup)
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table12

def win0Table (j : Fin 2048) : ℕ × ℕ :=
  if h0 : j.val < 1024 then tab0a ⟨j.val, h0⟩
  else tab0b ⟨j.val - 1024, by omega⟩

theorem win0Table_spec (j : Fin 2048) :
    (win0Table j).1 < q ∧ (win0Table j).2 < q ∧
    edToMont (Specs.BabyJubJub.add base0_12Point (smul j.val base8)) = ⟨(win0Table j).1, (win0Table j).2⟩ := by
  unfold win0Table
  split_ifs with h0
  · exact tab0a_spec ⟨j.val, h0⟩
  · have hsp := tab0b_spec ⟨j.val - 1024, by omega⟩
    rw [show 1024 + (j.val - 1024) = j.val by omega] at hsp; exact hsp

/-! ### 1. Affine `sumWires` and `OneHot` indicators (`ind2`, `outerInd`, `ind3`, `ind4`, `ind5`, `ind6`, `ind7`) -/

def sumWiresAux (f : Nat → Wire) : Nat → Wire
  | 0 => constWire 0
  | n + 1 => sumWiresAux f n + f n

def sumWires {k : Nat} (f : Fin k → Wire) : Wire :=
  sumWiresAux (fun i => if h : i < k then f ⟨i, h⟩ else constWire 0) k

theorem sumWiresAux_affine (f : Nat → Wire) (n : Nat) (hf : ∀ i < n, Affine (f i)) :
    Affine (sumWiresAux f n) := by
  induction n with
  | zero => exact Affine.const 0
  | succ n ih => exact (ih fun i hi => hf i (by omega)).add (hf n (by omega))

theorem sumWires_affine {k : Nat} (f : Fin k → Wire) (hf : ∀ i : Fin k, Affine (f i)) :
    Affine (sumWires f) :=
  sumWiresAux_affine _ k fun i hi => by simp only [dif_pos hi]; exact hf ⟨i, hi⟩

theorem sumWiresAux_reads {n m : Nat} (f : Nat → Wire) (hf : ∀ i < m, Access.Reads n (f i)) :
    Access.Reads n (sumWiresAux f m) := by
  induction m with
  | zero => exact Access.constReads n 0
  | succ m ih => exact Access.plus (ih fun i hi => hf i (by omega)) (hf m (by omega))

theorem sumWires_reads {n k : Nat} (f : Fin k → Wire) (hf : ∀ i : Fin k, Access.Reads n (f i)) :
    Access.Reads n (sumWires f) :=
  sumWiresAux_reads _ fun i hi => by simp only [dif_pos hi]; exact hf ⟨i, hi⟩

theorem sumWiresAux_eval (env : Environment Host) (f : Nat → Wire) (n : Nat) :
    (sumWiresAux f n).eval env = ∑ i ∈ Finset.range n, (f i).eval env := by
  induction n with
  | zero => simp [sumWiresAux, constWire, circuit_norm]
  | succ n ih =>
    rw [sumWiresAux, Finset.sum_range_succ, ← ih]
    simp [circuit_norm]

theorem sumWires_eval (env : Environment Host) {k : Nat} (f : Fin k → Wire) :
    (sumWires f).eval env = ∑ i : Fin k, (f i).eval env := by
  unfold sumWires
  rw [sumWiresAux_eval, ← Fin.sum_univ_eq_sum_range (fun i => (if h : i < k then f ⟨i, h⟩ else constWire 0).eval env)]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

def OneHot (env : Environment Host) {N : Nat} (v : Vector Wire N) (idx : Fin N) : Prop :=
  ∀ c : Fin N, v[c].eval env = if c = idx then 1 else 0

def ind1 (b : Wire) : Vector Wire 2 := #v[1 - b, b]

theorem ind1_affine {b : Wire} (hb : Affine b) : ∀ c : Fin 2, Affine (ind1 b)[c] := by
  intro c; fin_cases c
  · exact (Affine.const 1).sub hb
  · exact hb

theorem ind1_reads {n : Nat} {b : Wire} (hb : Access.Reads n b) :
    ∀ c : Fin 2, Access.Reads n (ind1 b)[c] := by
  intro c; fin_cases c
  · exact Access.minus (Access.constReads n 1) hb
  · exact hb

theorem ind1_oneHot (env : Environment Host) (b : Wire) (β : Bool)
    (hb : b.eval env = if β then 1 else 0) :
    OneHot env (ind1 b) ⟨β.toNat, by cases β <;> decide⟩ := by
  intro c; cases β <;> fin_cases c <;> simp [ind1, circuit_norm, hb]

def ind2 (b0 b1 : Wire) : Circuit Host (Vector Wire 4) := do
  let m ← mulWire b0 b1
  return #v[1 - b0 - b1 + m, b0 - m, b1 - m, m]

instance ind2Cost (b0 b1 : Wire) : Cost.HasCost (ind2 b0 b1) ⟨1, 1⟩ := by
  unfold ind2; infer_instance

instance ind2Meta (b0 b1 : Wire) : Metadata.Facts (ind2 b0 b1) := by
  unfold ind2; infer_instance

theorem ind2_checked {aff : Prop} (b0 b1 : Wire) (h0 : aff → Affine b0) (h1 : aff → Affine b1) :
    Shape.Checked aff (ind2 b0 b1) (fun v => ∀ c : Fin 4, Affine v[c]) := by
  unfold ind2
  apply Shape.Checked.bind (mulWire_checked b0 b1 h0 h1); intro m hm
  apply Shape.Checked.pure
  intro h c
  fin_cases c
  · exact (((Affine.const 1).sub (h0 h)).sub (h1 h)).add (hm h)
  · exact (h0 h).sub (hm h)
  · exact (h1 h).sub (hm h)
  · exact hm h

theorem ind2_safe {n : Nat} {b0 b1 : Wire} (h0 : Access.Reads n b0) (h1 : Access.Reads n b1) :
    Access.Safe n (ind2 b0 b1) (fun k v => ∀ c : Fin 4, Access.Reads k v[c]) := by
  unfold ind2
  apply Access.Safe.bind (mulWire_safe h0 h1); intro k hk m hm
  apply Access.Safe.pure
  intro k' hk' c
  have h0' := Access.readsLater h0 (hk.trans hk')
  have h1' := Access.readsLater h1 (hk.trans hk')
  have hm' := Access.readsLater hm hk'
  fin_cases c
  · exact Access.plus (Access.minus (Access.minus (Access.constReads k' 1) h0') h1') hm'
  · exact Access.minus h0' hm'
  · exact Access.minus h1' hm'
  · exact hm'

def bits2Idx (β0 β1 : Bool) : Fin 4 :=
  ⟨β0.toNat + 2 * β1.toNat, by cases β0 <;> cases β1 <;> decide⟩

private theorem ind2_oneHot (env : Environment Host) (b0 b1 m : Wire) (β0 β1 : Bool)
    (hb0 : b0.eval env = if β0 then 1 else 0) (hb1 : b1.eval env = if β1 then 1 else 0)
    (hm : m.eval env = b0.eval env * b1.eval env) :
    OneHot env #v[1 - b0 - b1 + m, b0 - m, b1 - m, m] (bits2Idx β0 β1) := by
  intro c
  cases β0 <;> cases β1 <;> fin_cases c <;>
    simp [bits2Idx, circuit_norm, hb0, hb1, hm]

theorem ind2_sound (env : Environment Host) (b0 b1 : Wire) (β0 β1 : Bool)
    (hb0 : b0.eval env = if β0 then 1 else 0) (hb1 : b1.eval env = if β1 then 1 else 0) :
    soundJudge env (ind2 b0 b1) (fun v => OneHot env v (bits2Idx β0 β1)) := by
  unfold ind2
  apply soundJudge.bind (mulWire_sound env b0 b1); intro m hm
  exact soundJudge.pure _ (ind2_oneHot env b0 b1 m β0 β1 hb0 hb1 hm)

theorem ind2_complete (env : ProverEnvironment Host) (b0 b1 : Wire) (β0 β1 : Bool)
    (hb0 : b0.eval env.toEnvironment = if β0 then 1 else 0)
    (hb1 : b1.eval env.toEnvironment = if β1 then 1 else 0) :
    completeJudge env (ind2 b0 b1) (fun v => OneHot env.toEnvironment v (bits2Idx β0 β1)) := by
  unfold ind2
  apply completeJudge.bind (mulWire_complete env b0 b1); intro m hm
  exact completeJudge.pure _ (ind2_oneHot env.toEnvironment b0 b1 m β0 β1 hb0 hb1 hm)

/-! ### Generic `mulPairsAux` and `outerInd` -/

def mulPairsAux {m n : Nat} (u : Fin m → Wire) (v : Fin n → Wire) (hm : 0 < m) :
    (k : Nat) → k ≤ m * n → Circuit Host (Vector Wire k)
  | 0, _ => return #v[]
  | k + 1, hk => do
    let rest ← mulPairsAux u v hm k (by omega)
    let i : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
    let j : Fin n := ⟨k / m, Nat.div_lt_of_lt_mul (by omega)⟩
    let p ← mulWire (u i) (v j)
    return rest.push p

instance mulPairsAuxCost {m n : Nat} (u : Fin m → Wire) (v : Fin n → Wire) (hm : 0 < m)
    (k : Nat) (hk : k ≤ m * n) : Cost.HasCost (mulPairsAux u v hm k hk) ⟨k, k⟩ := by
  induction k with
  | zero => unfold mulPairsAux; infer_instance
  | succ k ih =>
    refine ⟨?_⟩
    unfold mulPairsAux
    have heq : (⟨k + 1, k + 1⟩ : Count) = ⟨k, k⟩ + (⟨1, 1⟩ + Count.zero) := by
      cases k <;> rfl
    rw [heq]
    exact CostIs.bind (ih (by omega)).count fun _ =>
      CostIs.bind (mulWireCost _ _).count fun _ => CostIs.pure _

instance mulPairsAuxMeta {m n : Nat} (u : Fin m → Wire) (v : Fin n → Wire) (hm : 0 < m)
    (k : Nat) (hk : k ≤ m * n) : Metadata.Facts (mulPairsAux u v hm k hk) := by
  induction k with
  | zero => unfold mulPairsAux; infer_instance
  | succ k ih =>
    unfold mulPairsAux
    have := ih (by omega)
    infer_instance

theorem mulPairsAux_checked {aff : Prop} {m n : Nat} (u : Fin m → Wire) (v : Fin n → Wire) (hm : 0 < m)
    (hu : ∀ i, aff → Affine (u i)) (hv : ∀ j, aff → Affine (v j))
    (k : Nat) (hk : k ≤ m * n) :
    Shape.Checked aff (mulPairsAux u v hm k hk) (fun res => ∀ c : Fin k, Affine res[c]) := by
  induction k with
  | zero =>
    unfold mulPairsAux
    exact Shape.Checked.pure _ fun _ c => Fin.elim0 c
  | succ k ih =>
    unfold mulPairsAux
    apply Shape.Checked.bind (ih (by omega)); intro rest hrest
    apply Shape.Checked.bind (mulWire_checked _ _ (hu _) (hv _)); intro p hp
    apply Shape.Checked.pure
    intro h c
    by_cases hc : c.val < k
    · simp only [Fin.getElem_fin, Vector.getElem_push_lt hc]
      exact hrest h ⟨c.val, hc⟩
    · have hceq : c.val = k := by omega
      simp only [Fin.getElem_fin, hceq, Vector.getElem_push_eq]
      exact hp h

theorem mulPairsAux_safe {s m n : Nat} {u : Fin m → Wire} {v : Fin n → Wire} (hm : 0 < m)
    (hu : ∀ i, Access.Reads s (u i)) (hv : ∀ j, Access.Reads s (v j))
    (k : Nat) (hk : k ≤ m * n) :
    Access.Safe s (mulPairsAux u v hm k hk) (fun t res => ∀ c : Fin k, Access.Reads t res[c]) := by
  induction k with
  | zero =>
    unfold mulPairsAux
    exact Access.Safe.pure _ fun _ _ c => Fin.elim0 c
  | succ k ih =>
    unfold mulPairsAux
    apply Access.Safe.bind (ih (by omega)); intro t1 ht1 rest hrest
    apply Access.Safe.bind (mulWire_safe (Access.readsLater (hu _) ht1) (Access.readsLater (hv _) ht1))
    intro t2 ht2 p hp
    apply Access.Safe.pure
    intro t ht c
    by_cases hc : c.val < k
    · simp only [Fin.getElem_fin, Vector.getElem_push_lt hc]
      exact Access.readsLater (hrest ⟨c.val, hc⟩) (ht2.trans ht)
    · have hceq : c.val = k := by omega
      simp only [Fin.getElem_fin, hceq, Vector.getElem_push_eq]
      exact Access.readsLater hp ht

theorem mulPairsAux_sound (env : Environment Host) {m n : Nat} (u : Fin m → Wire) (v : Fin n → Wire)
    (hm : 0 < m) (k : Nat) (hk : k ≤ m * n) :
    soundJudge env (mulPairsAux u v hm k hk) (fun res =>
      ∀ (idx : Fin k), res[idx].eval env =
        (u ⟨idx.val % m, Nat.mod_lt _ hm⟩).eval env *
        (v ⟨idx.val / m, Nat.div_lt_of_lt_mul (by omega)⟩).eval env) := by
  induction k with
  | zero =>
    unfold mulPairsAux
    exact soundJudge.pure _ fun c => Fin.elim0 c
  | succ k ih =>
    unfold mulPairsAux
    apply soundJudge.bind (ih (by omega)); intro rest hrest
    apply soundJudge.bind (mulWire_sound env _ _); intro p hp
    apply soundJudge.pure
    intro idx
    by_cases hc : idx.val < k
    · simp only [Fin.getElem_fin, Vector.getElem_push_lt hc]
      exact hrest ⟨idx.val, hc⟩
    · have hceq : idx.val = k := by omega
      simp only [Fin.getElem_fin, hceq, Vector.getElem_push_eq]
      exact hp

theorem mulPairsAux_complete (env : ProverEnvironment Host) {m n : Nat} (u : Fin m → Wire) (v : Fin n → Wire)
    (hm : 0 < m) (k : Nat) (hk : k ≤ m * n) :
    completeJudge env (mulPairsAux u v hm k hk) (fun res =>
      ∀ (idx : Fin k), res[idx].eval env.toEnvironment =
        (u ⟨idx.val % m, Nat.mod_lt _ hm⟩).eval env.toEnvironment *
        (v ⟨idx.val / m, Nat.div_lt_of_lt_mul (by omega)⟩).eval env.toEnvironment) := by
  induction k with
  | zero =>
    unfold mulPairsAux
    exact completeJudge.pure _ fun c => Fin.elim0 c
  | succ k ih =>
    unfold mulPairsAux
    apply completeJudge.bind (ih (by omega)); intro rest hrest
    apply completeJudge.bind (mulWire_complete env _ _); intro p hp
    apply completeJudge.pure
    intro idx
    by_cases hc : idx.val < k
    · simp only [Fin.getElem_fin, Vector.getElem_push_lt hc]
      exact hrest ⟨idx.val, hc⟩
    · have hceq : idx.val = k := by omega
      simp only [Fin.getElem_fin, hceq, Vector.getElem_push_eq]
      exact hp

private theorem div_lt_of_lt_mul_left {x m n : Nat} (h : x < m * n) : x / m < n :=
  Nat.div_lt_of_lt_mul h

private theorem pair_idx_lt {m n a b : Nat} (ha : a < m) (hb : b < n) : b * m + a < m * n := by
  nlinarith

private theorem sub_one_lt {x n : Nat} (hx : x < n + 1) (h0 : x ≠ 0) : x - 1 < n := by omega

private theorem sub_one_add_one {x : Nat} (h0 : x ≠ 0) : x - 1 + 1 = x := by omega

def outerAssemble {m n : Nat} (u : Vector Wire (m + 1)) (v : Vector Wire (n + 1))
    (p : Vector Wire (m * n)) : Vector Wire ((m + 1) * (n + 1)) :=
  Vector.ofFn fun idx =>
    let a := idx.val % (m + 1)
    let b := idx.val / (m + 1)
    have ha : a < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
    have hb : b < n + 1 := div_lt_of_lt_mul_left idx.isLt
    if ha0 : a = 0 then
      if hb0 : b = 0 then
        u[0] - sumWires (fun j : Fin n =>
          v[j.val + 1] - sumWires (fun i : Fin m =>
            p[j.val * m + i.val]'(pair_idx_lt i.isLt j.isLt)))
      else
        v[b] - sumWires (fun i : Fin m =>
          p[(b - 1) * m + i.val]'(pair_idx_lt i.isLt (sub_one_lt hb hb0)))
    else
      if hb0 : b = 0 then
        u[a] - sumWires (fun j : Fin n =>
          p[j.val * m + (a - 1)]'(pair_idx_lt (sub_one_lt ha ha0) j.isLt))
      else
        p[(b - 1) * m + (a - 1)]'(pair_idx_lt (sub_one_lt ha ha0) (sub_one_lt hb hb0))

theorem outerAssemble_affine {m n : Nat} (u : Vector Wire (m + 1)) (v : Vector Wire (n + 1))
    (p : Vector Wire (m * n))
    (hu : ∀ c : Fin (m + 1), Affine u[c]) (hv : ∀ c : Fin (n + 1), Affine v[c])
    (hp : ∀ c : Fin (m * n), Affine p[c]) :
    ∀ idx : Fin ((m + 1) * (n + 1)), Affine (outerAssemble u v p)[idx] := by
  intro idx
  simp only [outerAssemble, Fin.getElem_fin, Vector.getElem_ofFn]
  split_ifs with ha0 hb0 hb0
  · exact (hu ⟨0, Nat.succ_pos m⟩).sub (sumWires_affine _ fun j =>
      (hv ⟨j.val + 1, by omega⟩).sub (sumWires_affine _ fun i => hp ⟨j.val * m + i.val, pair_idx_lt i.isLt j.isLt⟩))
  · exact (hv ⟨idx.val / (m + 1), div_lt_of_lt_mul_left idx.isLt⟩).sub
      (sumWires_affine _ fun i => hp ⟨_, pair_idx_lt i.isLt (sub_one_lt (div_lt_of_lt_mul_left idx.isLt) hb0)⟩)
  · exact (hu ⟨idx.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩).sub
      (sumWires_affine _ fun j => hp ⟨_, pair_idx_lt (sub_one_lt (Nat.mod_lt _ (Nat.succ_pos m)) ha0) j.isLt⟩)
  · exact hp ⟨_, pair_idx_lt (sub_one_lt (Nat.mod_lt _ (Nat.succ_pos m)) ha0)
      (sub_one_lt (div_lt_of_lt_mul_left idx.isLt) hb0)⟩

theorem outerAssemble_reads {s m n : Nat} (u : Vector Wire (m + 1)) (v : Vector Wire (n + 1))
    (p : Vector Wire (m * n))
    (hu : ∀ c : Fin (m + 1), Access.Reads s u[c]) (hv : ∀ c : Fin (n + 1), Access.Reads s v[c])
    (hp : ∀ c : Fin (m * n), Access.Reads s p[c]) :
    ∀ idx : Fin ((m + 1) * (n + 1)), Access.Reads s (outerAssemble u v p)[idx] := by
  intro idx
  simp only [outerAssemble, Fin.getElem_fin, Vector.getElem_ofFn]
  split_ifs with ha0 hb0 hb0
  · exact Access.minus (hu ⟨0, Nat.succ_pos m⟩) (sumWires_reads _ fun j =>
      Access.minus (hv ⟨j.val + 1, by omega⟩) (sumWires_reads _ fun i => hp ⟨j.val * m + i.val, pair_idx_lt i.isLt j.isLt⟩))
  · exact Access.minus (hv ⟨idx.val / (m + 1), div_lt_of_lt_mul_left idx.isLt⟩)
      (sumWires_reads _ fun i => hp ⟨_, pair_idx_lt i.isLt (sub_one_lt (div_lt_of_lt_mul_left idx.isLt) hb0)⟩)
  · exact Access.minus (hu ⟨idx.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
      (sumWires_reads _ fun j => hp ⟨_, pair_idx_lt (sub_one_lt (Nat.mod_lt _ (Nat.succ_pos m)) ha0) j.isLt⟩)
  · exact hp ⟨_, pair_idx_lt (sub_one_lt (Nat.mod_lt _ (Nat.succ_pos m)) ha0)
      (sub_one_lt (div_lt_of_lt_mul_left idx.isLt) hb0)⟩

private theorem oneHot_sum_tail {env : Environment Host} {k : Nat} {v : Vector Wire (k + 1)}
    {c0 : Fin (k + 1)} (hv : OneHot env v c0) :
    ∑ i : Fin k, v[i.val + 1].eval env = 1 - v[0].eval env := by
  have hsum : ∑ c : Fin (k + 1), v[c].eval env = 1 := by
    have : ∑ c : Fin (k + 1), v[c].eval env = ∑ c : Fin (k + 1), (if c = c0 then (1 : Host) else 0) :=
      Finset.sum_congr rfl fun c _ => hv c
    rw [this, Finset.sum_ite_eq' Finset.univ c0]
    simp
  rw [Fin.sum_univ_succ] at hsum
  have h0 : v[(0 : Fin (k + 1))].eval env = v[0].eval env := rfl
  have htail : (∑ i : Fin k, v[i.succ].eval env) = ∑ i : Fin k, v[i.val + 1].eval env := by
    apply Finset.sum_congr rfl; intro i _; rfl
  rw [h0, htail] at hsum
  linear_combination hsum

private theorem outerAssemble_oneHot {env : Environment Host} {m n : Nat} (hm : 0 < m)
    (u : Vector Wire (m + 1)) (v : Vector Wire (n + 1)) (p : Vector Wire (m * n))
    (a0 : Fin (m + 1)) (b0 : Fin (n + 1))
    (hu : OneHot env u a0) (hv : OneHot env v b0)
    (hp : ∀ idx : Fin (m * n), p[idx].eval env =
      (u[idx.val % m + 1]'(Nat.succ_lt_succ (Nat.mod_lt _ hm))).eval env *
      (v[idx.val / m + 1]'(Nat.succ_lt_succ (div_lt_of_lt_mul_left idx.isLt))).eval env) :
    OneHot env (outerAssemble u v p) ⟨b0.val * (m + 1) + a0.val, pair_idx_lt a0.isLt b0.isLt⟩ := by
  have hpair : ∀ (i : Fin m) (j : Fin n),
      (p[j.val * m + i.val]'(pair_idx_lt i.isLt j.isLt)).eval env =
        u[i.val + 1].eval env * v[j.val + 1].eval env := by
    intro i j
    have h := hp ⟨j.val * m + i.val, pair_idx_lt i.isLt j.isLt⟩
    have hmod : (j.val * m + i.val) % m = i.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    have hdiv : (j.val * m + i.val) / m = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt i.isLt, _root_.zero_add]
    simpa only [Fin.getElem_fin, hmod, hdiv] using h
  have hsum_u := oneHot_sum_tail hu
  have hsum_v := oneHot_sum_tail hv
  intro idx
  set a := idx.val % (m + 1)
  set b := idx.val / (m + 1)
  have ha : a < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
  have hb : b < n + 1 := div_lt_of_lt_mul_left idx.isLt
  have hprod : (outerAssemble u v p)[idx].eval env = u[a].eval env * v[b].eval env := by
    simp only [outerAssemble, Fin.getElem_fin, Vector.getElem_ofFn]
    split_ifs with ha0 hb0 hb0
    · have ha' : a = 0 := ha0; have hb' : b = 0 := hb0
      simp only [circuit_norm, sumWires_eval]
      have hinner : ∀ j : Fin n,
          (v[j.val + 1].eval env - ∑ i : Fin m, (p[j.val * m + i.val]'(pair_idx_lt i.isLt j.isLt)).eval env) =
            u[0].eval env * v[j.val + 1].eval env := by
        intro j
        have hs : (∑ i : Fin m, (p[j.val * m + i.val]'(pair_idx_lt i.isLt j.isLt)).eval env) =
            (∑ i : Fin m, u[i.val + 1].eval env) * v[j.val + 1].eval env := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => hpair i j
        rw [hs, hsum_u]; ring
      have houter : (∑ j : Fin n, (v[j.val + 1].eval env -
          ∑ i : Fin m, (p[j.val * m + i.val]'(pair_idx_lt i.isLt j.isLt)).eval env)) =
          u[0].eval env * (∑ j : Fin n, v[j.val + 1].eval env) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => hinner j
      have hua0 : u[a] = u[0] := by congr 1
      have hvb0 : v[b] = v[0] := by congr 1
      rw [houter, hsum_v, hua0, hvb0]; ring
    · have ha' : a = 0 := ha0
      simp only [circuit_norm, sumWires_eval]
      have hb1 : b - 1 < n := sub_one_lt hb hb0
      have hb1' : b - 1 + 1 = b := sub_one_add_one hb0
      have hs : (∑ i : Fin m, (p[(b - 1) * m + i.val]'(pair_idx_lt i.isLt hb1)).eval env) =
          (∑ i : Fin m, u[i.val + 1].eval env) * v[b].eval env := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        simpa only [hb1'] using hpair i ⟨b - 1, hb1⟩
      have hua0 : u[a] = u[0] := by congr 1
      rw [hs, hsum_u, hua0]; change v[b].eval env - _ = _; ring
    · have hb' : b = 0 := hb0
      simp only [circuit_norm, sumWires_eval]
      have ha1 : a - 1 < m := sub_one_lt ha ha0
      have ha1' : a - 1 + 1 = a := sub_one_add_one ha0
      have hs : (∑ j : Fin n, (p[j.val * m + (a - 1)]'(pair_idx_lt ha1 j.isLt)).eval env) =
          u[a].eval env * (∑ j : Fin n, v[j.val + 1].eval env) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        simpa only [ha1'] using hpair ⟨a - 1, ha1⟩ j
      have hvb0 : v[b] = v[0] := by congr 1
      rw [hs, hsum_v, hvb0]; change u[a].eval env - _ = _; ring
    · have ha1 : a - 1 < m := sub_one_lt ha ha0
      have hb1 : b - 1 < n := sub_one_lt hb hb0
      have ha1' : a - 1 + 1 = a := sub_one_add_one ha0
      have hb1' : b - 1 + 1 = b := sub_one_add_one hb0
      simpa only [ha1', hb1'] using hpair ⟨a - 1, ha1⟩ ⟨b - 1, hb1⟩
  rw [hprod]
  have hua : u[a].eval env = if (⟨a, ha⟩ : Fin (m + 1)) = a0 then 1 else 0 := hu ⟨a, ha⟩
  have hvb : v[b].eval env = if (⟨b, hb⟩ : Fin (n + 1)) = b0 then 1 else 0 := hv ⟨b, hb⟩
  rw [hua, hvb]
  have hiff : idx = ⟨b0.val * (m + 1) + a0.val, pair_idx_lt a0.isLt b0.isLt⟩ ↔
      (⟨a, ha⟩ : Fin (m + 1)) = a0 ∧ (⟨b, hb⟩ : Fin (n + 1)) = b0 := by
    constructor
    · intro h
      have hidx : idx.val = b0.val * (m + 1) + a0.val := congrArg Fin.val h
      constructor
      · apply Fin.ext; simp only [a, hidx]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a0.isLt]
      · apply Fin.ext; simp only [b, hidx]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos m), Nat.div_eq_of_lt a0.isLt, _root_.zero_add]
    · rintro ⟨haeq, hbeq⟩
      apply Fin.ext
      have hae : a = a0.val := congrArg Fin.val haeq
      have hbe : b = b0.val := congrArg Fin.val hbeq
      have hdivmod := Nat.div_add_mod idx.val (m + 1)
      change (m + 1) * b + a = idx.val at hdivmod
      rw [← hdivmod, hae, hbe, Nat.mul_comm]
  by_cases h1 : (⟨a, ha⟩ : Fin (m + 1)) = a0
  · by_cases h2 : (⟨b, hb⟩ : Fin (n + 1)) = b0
    · have h3 := hiff.mpr ⟨h1, h2⟩
      simp [h1, h2, h3]
    · have h3 : idx ≠ ⟨b0.val * (m + 1) + a0.val, pair_idx_lt a0.isLt b0.isLt⟩ := fun h => h2 (hiff.mp h).2
      simp [h1, h2, h3]
  · have h3 : idx ≠ ⟨b0.val * (m + 1) + a0.val, pair_idx_lt a0.isLt b0.isLt⟩ := fun h => h1 (hiff.mp h).1
    simp [h1, h3]

def outerInd {m n : Nat} (hm : 0 < m) (u : Vector Wire (m + 1)) (v : Vector Wire (n + 1)) :
    Circuit Host (Vector Wire ((m + 1) * (n + 1))) := do
  let p ← mulPairsAux (fun i : Fin m => u[i.val + 1]) (fun j : Fin n => v[j.val + 1]) hm (m * n) le_rfl
  return outerAssemble u v p

instance outerIndCost {m n : Nat} (hm : 0 < m) (u : Vector Wire (m + 1)) (v : Vector Wire (n + 1)) :
    Cost.HasCost (outerInd hm u v) ⟨m * n, m * n⟩ := by
  unfold outerInd; infer_instance

instance outerIndMeta {m n : Nat} (hm : 0 < m) (u : Vector Wire (m + 1)) (v : Vector Wire (n + 1)) :
    Metadata.Facts (outerInd hm u v) := by
  unfold outerInd; infer_instance

theorem outerInd_checked {aff : Prop} {m n : Nat} (hm : 0 < m)
    (u : Vector Wire (m + 1)) (v : Vector Wire (n + 1))
    (hu : aff → ∀ c : Fin (m + 1), Affine u[c]) (hv : aff → ∀ c : Fin (n + 1), Affine v[c]) :
    Shape.Checked aff (outerInd hm u v) (fun res => ∀ c : Fin ((m + 1) * (n + 1)), Affine res[c]) := by
  unfold outerInd
  apply Shape.Checked.bind (mulPairsAux_checked _ _ hm (fun i h => hu h ⟨i.val + 1, by omega⟩)
    (fun j h => hv h ⟨j.val + 1, by omega⟩) (m * n) le_rfl)
  intro p hp
  exact Shape.Checked.pure _ fun h => outerAssemble_affine u v p (hu h) (hv h) (hp h)

theorem outerInd_safe {s m n : Nat} (hm : 0 < m)
    {u : Vector Wire (m + 1)} {v : Vector Wire (n + 1)}
    (hu : ∀ c : Fin (m + 1), Access.Reads s u[c]) (hv : ∀ c : Fin (n + 1), Access.Reads s v[c]) :
    Access.Safe s (outerInd hm u v) (fun k res => ∀ c : Fin ((m + 1) * (n + 1)), Access.Reads k res[c]) := by
  unfold outerInd
  apply Access.Safe.bind (mulPairsAux_safe hm (fun i => hu ⟨i.val + 1, by omega⟩)
    (fun j => hv ⟨j.val + 1, by omega⟩) (m * n) le_rfl)
  intro k hk p hp
  exact Access.Safe.pure _ fun k' hk' =>
    outerAssemble_reads u v p (fun c => Access.readsLater (hu c) (hk.trans hk'))
      (fun c => Access.readsLater (hv c) (hk.trans hk'))
      (fun c => Access.readsLater (hp c) hk')

theorem outerInd_sound (env : Environment Host) {m n : Nat} (hm : 0 < m)
    (u : Vector Wire (m + 1)) (v : Vector Wire (n + 1))
    (a0 : Fin (m + 1)) (b0 : Fin (n + 1))
    (hu : OneHot env u a0) (hv : OneHot env v b0) :
    soundJudge env (outerInd hm u v) (fun res =>
      OneHot env res ⟨b0.val * (m + 1) + a0.val, by nlinarith [a0.isLt, b0.isLt]⟩) := by
  unfold outerInd
  apply soundJudge.bind (mulPairsAux_sound env _ _ hm (m * n) le_rfl); intro p hp
  exact soundJudge.pure _ (outerAssemble_oneHot hm u v p a0 b0 hu hv hp)

theorem outerInd_complete (env : ProverEnvironment Host) {m n : Nat} (hm : 0 < m)
    (u : Vector Wire (m + 1)) (v : Vector Wire (n + 1))
    (a0 : Fin (m + 1)) (b0 : Fin (n + 1))
    (hu : OneHot env.toEnvironment u a0) (hv : OneHot env.toEnvironment v b0) :
    completeJudge env (outerInd hm u v) (fun res =>
      OneHot env.toEnvironment res ⟨b0.val * (m + 1) + a0.val, by nlinarith [a0.isLt, b0.isLt]⟩) := by
  unfold outerInd
  apply completeJudge.bind (mulPairsAux_complete env _ _ hm (m * n) le_rfl); intro p hp
  exact completeJudge.pure _ (outerAssemble_oneHot hm u v p a0 b0 hu hv hp)

/-! ### `ind3` (4 muls), `ind4` (11 muls), `ind5` (26 muls), `ind6` (57 muls) -/

def ind3 (b0 b1 b2 : Wire) : Circuit Host (Vector Wire 8) := do
  let lo ← ind2 b0 b1
  outerInd (by decide : 0 < 3) lo (ind1 b2)

instance ind3Cost (b0 b1 b2 : Wire) : Cost.HasCost (ind3 b0 b1 b2) ⟨4, 4⟩ :=
  ⟨by unfold ind3; exact CostIs.bind (ind2Cost b0 b1).count fun lo => (outerIndCost (m := 3) (n := 1) (by decide) lo (ind1 b2)).count⟩

instance ind3Meta (b0 b1 b2 : Wire) : Metadata.Facts (ind3 b0 b1 b2) := by
  unfold ind3
  have := ind2Meta b0 b1
  have := fun lo => outerIndMeta (m := 3) (n := 1) (by decide) lo (ind1 b2)
  exact Metadata.bindMetadata

theorem ind3_checked {aff : Prop} (b0 b1 b2 : Wire)
    (h0 : aff → Affine b0) (h1 : aff → Affine b1) (h2 : aff → Affine b2) :
    Shape.Checked aff (ind3 b0 b1 b2) (fun res => ∀ c : Fin 8, Affine res[c]) := by
  unfold ind3
  apply Shape.Checked.bind (ind2_checked b0 b1 h0 h1); intro lo hlo
  exact outerInd_checked (by decide) lo (ind1 b2) hlo fun h => ind1_affine (h2 h)

theorem ind3_safe {s : Nat} {b0 b1 b2 : Wire}
    (h0 : Access.Reads s b0) (h1 : Access.Reads s b1) (h2 : Access.Reads s b2) :
    Access.Safe s (ind3 b0 b1 b2) (fun k res => ∀ c : Fin 8, Access.Reads k res[c]) := by
  unfold ind3
  apply Access.Safe.bind (ind2_safe h0 h1); intro k1 hk1 lo hlo
  exact outerInd_safe (by decide) hlo (ind1_reads (Access.readsLater h2 hk1))

def bits3Idx (β0 β1 β2 : Bool) : Fin 8 :=
  ⟨β0.toNat + 2 * β1.toNat + 4 * β2.toNat, by cases β0 <;> cases β1 <;> cases β2 <;> decide⟩

private theorem bits3Idx_eq (β0 β1 β2 : Bool) :
    (⟨β2.toNat * 4 + (bits2Idx β0 β1).val, by
      cases β0 <;> cases β1 <;> cases β2 <;> decide⟩ : Fin 8) = bits3Idx β0 β1 β2 := by
  apply Fin.ext; simp only [bits3Idx, bits2Idx]; ring

theorem ind3_sound (env : Environment Host) (b0 b1 b2 : Wire) (β0 β1 β2 : Bool)
    (h0 : b0.eval env = if β0 then 1 else 0) (h1 : b1.eval env = if β1 then 1 else 0)
    (h2 : b2.eval env = if β2 then 1 else 0) :
    soundJudge env (ind3 b0 b1 b2) (fun res => OneHot env res (bits3Idx β0 β1 β2)) := by
  unfold ind3
  apply soundJudge.bind (ind2_sound env b0 b1 β0 β1 h0 h1); intro lo hlo
  have hhi := ind1_oneHot env b2 β2 h2
  have h := outerInd_sound env (by decide : 0 < 3) lo (ind1 b2) (bits2Idx β0 β1) ⟨β2.toNat, by cases β2 <;> decide⟩ hlo hhi
  rw [bits3Idx_eq] at h; exact h

theorem ind3_complete (env : ProverEnvironment Host) (b0 b1 b2 : Wire) (β0 β1 β2 : Bool)
    (h0 : b0.eval env.toEnvironment = if β0 then 1 else 0)
    (h1 : b1.eval env.toEnvironment = if β1 then 1 else 0)
    (h2 : b2.eval env.toEnvironment = if β2 then 1 else 0) :
    completeJudge env (ind3 b0 b1 b2) (fun res => OneHot env.toEnvironment res (bits3Idx β0 β1 β2)) := by
  unfold ind3
  apply completeJudge.bind (ind2_complete env b0 b1 β0 β1 h0 h1); intro lo hlo
  have hhi := ind1_oneHot env.toEnvironment b2 β2 h2
  have h := outerInd_complete env (by decide : 0 < 3) lo (ind1 b2) (bits2Idx β0 β1) ⟨β2.toNat, by cases β2 <;> decide⟩ hlo hhi
  rw [bits3Idx_eq] at h; exact h

def ind4 (b0 b1 b2 b3 : Wire) : Circuit Host (Vector Wire 16) := do
  let lo ← ind2 b0 b1
  let hi ← ind2 b2 b3
  outerInd (by decide : 0 < 3) lo hi

instance ind4Cost (b0 b1 b2 b3 : Wire) : Cost.HasCost (ind4 b0 b1 b2 b3) ⟨11, 11⟩ := by
  unfold ind4; infer_instance

instance ind4Meta (b0 b1 b2 b3 : Wire) : Metadata.Facts (ind4 b0 b1 b2 b3) := by
  unfold ind4; infer_instance

theorem ind4_checked {aff : Prop} (b0 b1 b2 b3 : Wire)
    (h0 : aff → Affine b0) (h1 : aff → Affine b1) (h2 : aff → Affine b2) (h3 : aff → Affine b3) :
    Shape.Checked aff (ind4 b0 b1 b2 b3) (fun res => ∀ c : Fin 16, Affine res[c]) := by
  unfold ind4
  apply Shape.Checked.bind (ind2_checked b0 b1 h0 h1); intro lo hlo
  apply Shape.Checked.bind (ind2_checked b2 b3 h2 h3); intro hi hhi
  exact outerInd_checked (by decide) lo hi hlo hhi

theorem ind4_safe {s : Nat} {b0 b1 b2 b3 : Wire}
    (h0 : Access.Reads s b0) (h1 : Access.Reads s b1) (h2 : Access.Reads s b2) (h3 : Access.Reads s b3) :
    Access.Safe s (ind4 b0 b1 b2 b3) (fun k res => ∀ c : Fin 16, Access.Reads k res[c]) := by
  unfold ind4
  apply Access.Safe.bind (ind2_safe h0 h1); intro k1 hk1 lo hlo
  apply Access.Safe.bind (ind2_safe (Access.readsLater h2 hk1) (Access.readsLater h3 hk1))
  intro k2 hk2 hi hhi
  exact outerInd_safe (by decide) (fun c => Access.readsLater (hlo c) hk2) hhi

def bits4Idx (β0 β1 β2 β3 : Bool) : Fin 16 :=
  ⟨β0.toNat + 2 * β1.toNat + 4 * β2.toNat + 8 * β3.toNat, by
    cases β0 <;> cases β1 <;> cases β2 <;> cases β3 <;> decide⟩

private theorem bits4Idx_eq (β0 β1 β2 β3 : Bool) :
    (⟨(bits2Idx β2 β3).val * 4 + (bits2Idx β0 β1).val, by
      cases β0 <;> cases β1 <;> cases β2 <;> cases β3 <;> decide⟩ : Fin 16) = bits4Idx β0 β1 β2 β3 := by
  apply Fin.ext; simp only [bits4Idx, bits2Idx]; ring

theorem ind4_sound (env : Environment Host) (b0 b1 b2 b3 : Wire) (β0 β1 β2 β3 : Bool)
    (h0 : b0.eval env = if β0 then 1 else 0) (h1 : b1.eval env = if β1 then 1 else 0)
    (h2 : b2.eval env = if β2 then 1 else 0) (h3 : b3.eval env = if β3 then 1 else 0) :
    soundJudge env (ind4 b0 b1 b2 b3) (fun res => OneHot env res (bits4Idx β0 β1 β2 β3)) := by
  unfold ind4
  apply soundJudge.bind (ind2_sound env b0 b1 β0 β1 h0 h1); intro lo hlo
  apply soundJudge.bind (ind2_sound env b2 b3 β2 β3 h2 h3); intro hi hhi
  have h := outerInd_sound env (by decide : 0 < 3) lo hi (bits2Idx β0 β1) (bits2Idx β2 β3) hlo hhi
  rw [bits4Idx_eq] at h; exact h

theorem ind4_complete (env : ProverEnvironment Host) (b0 b1 b2 b3 : Wire) (β0 β1 β2 β3 : Bool)
    (h0 : b0.eval env.toEnvironment = if β0 then 1 else 0)
    (h1 : b1.eval env.toEnvironment = if β1 then 1 else 0)
    (h2 : b2.eval env.toEnvironment = if β2 then 1 else 0)
    (h3 : b3.eval env.toEnvironment = if β3 then 1 else 0) :
    completeJudge env (ind4 b0 b1 b2 b3) (fun res => OneHot env.toEnvironment res (bits4Idx β0 β1 β2 β3)) := by
  unfold ind4
  apply completeJudge.bind (ind2_complete env b0 b1 β0 β1 h0 h1); intro lo hlo
  apply completeJudge.bind (ind2_complete env b2 b3 β2 β3 h2 h3); intro hi hhi
  have h := outerInd_complete env (by decide : 0 < 3) lo hi (bits2Idx β0 β1) (bits2Idx β2 β3) hlo hhi
  rw [bits4Idx_eq] at h; exact h

def ind5 (b0 b1 b2 b3 b4 : Wire) : Circuit Host (Vector Wire 32) := do
  let lo ← ind2 b0 b1
  let hi ← ind3 b2 b3 b4
  outerInd (by decide : 0 < 3) lo hi

instance ind5Cost (b0 b1 b2 b3 b4 : Wire) : Cost.HasCost (ind5 b0 b1 b2 b3 b4) ⟨26, 26⟩ := by
  unfold ind5; infer_instance

instance ind5Meta (b0 b1 b2 b3 b4 : Wire) : Metadata.Facts (ind5 b0 b1 b2 b3 b4) := by
  unfold ind5; infer_instance

theorem ind5_checked {aff : Prop} (b0 b1 b2 b3 b4 : Wire)
    (h0 : aff → Affine b0) (h1 : aff → Affine b1) (h2 : aff → Affine b2)
    (h3 : aff → Affine b3) (h4 : aff → Affine b4) :
    Shape.Checked aff (ind5 b0 b1 b2 b3 b4) (fun res => ∀ c : Fin 32, Affine res[c]) := by
  unfold ind5
  apply Shape.Checked.bind (ind2_checked b0 b1 h0 h1); intro lo hlo
  apply Shape.Checked.bind (ind3_checked b2 b3 b4 h2 h3 h4); intro hi hhi
  exact outerInd_checked (by decide) lo hi hlo hhi

theorem ind5_safe {s : Nat} {b0 b1 b2 b3 b4 : Wire}
    (h0 : Access.Reads s b0) (h1 : Access.Reads s b1) (h2 : Access.Reads s b2)
    (h3 : Access.Reads s b3) (h4 : Access.Reads s b4) :
    Access.Safe s (ind5 b0 b1 b2 b3 b4) (fun k res => ∀ c : Fin 32, Access.Reads k res[c]) := by
  unfold ind5
  apply Access.Safe.bind (ind2_safe h0 h1); intro k1 hk1 lo hlo
  apply Access.Safe.bind (ind3_safe (Access.readsLater h2 hk1) (Access.readsLater h3 hk1) (Access.readsLater h4 hk1))
  intro k2 hk2 hi hhi
  exact outerInd_safe (by decide) (fun c => Access.readsLater (hlo c) hk2) hhi

def bits5Idx (β0 β1 β2 β3 β4 : Bool) : Fin 32 :=
  ⟨β0.toNat + 2 * β1.toNat + 4 * β2.toNat + 8 * β3.toNat + 16 * β4.toNat, by
    cases β0 <;> cases β1 <;> cases β2 <;> cases β3 <;> cases β4 <;> decide⟩

private theorem bits5Idx_eq (β0 β1 β2 β3 β4 : Bool) :
    (⟨(bits3Idx β2 β3 β4).val * 4 + (bits2Idx β0 β1).val, by
      have := (bits3Idx β2 β3 β4).isLt; have := (bits2Idx β0 β1).isLt; omega⟩ : Fin 32) =
      bits5Idx β0 β1 β2 β3 β4 := by
  apply Fin.ext; simp only [bits5Idx, bits3Idx, bits2Idx]; ring

theorem ind5_sound (env : Environment Host) (b0 b1 b2 b3 b4 : Wire) (β0 β1 β2 β3 β4 : Bool)
    (h0 : b0.eval env = if β0 then 1 else 0) (h1 : b1.eval env = if β1 then 1 else 0)
    (h2 : b2.eval env = if β2 then 1 else 0) (h3 : b3.eval env = if β3 then 1 else 0)
    (h4 : b4.eval env = if β4 then 1 else 0) :
    soundJudge env (ind5 b0 b1 b2 b3 b4) (fun res => OneHot env res (bits5Idx β0 β1 β2 β3 β4)) := by
  unfold ind5
  apply soundJudge.bind (ind2_sound env b0 b1 β0 β1 h0 h1); intro lo hlo
  apply soundJudge.bind (ind3_sound env b2 b3 b4 β2 β3 β4 h2 h3 h4); intro hi hhi
  have h := outerInd_sound env (by decide : 0 < 3) lo hi (bits2Idx β0 β1) (bits3Idx β2 β3 β4) hlo hhi
  rw [bits5Idx_eq] at h; exact h

theorem ind5_complete (env : ProverEnvironment Host) (b0 b1 b2 b3 b4 : Wire) (β0 β1 β2 β3 β4 : Bool)
    (h0 : b0.eval env.toEnvironment = if β0 then 1 else 0)
    (h1 : b1.eval env.toEnvironment = if β1 then 1 else 0)
    (h2 : b2.eval env.toEnvironment = if β2 then 1 else 0)
    (h3 : b3.eval env.toEnvironment = if β3 then 1 else 0)
    (h4 : b4.eval env.toEnvironment = if β4 then 1 else 0) :
    completeJudge env (ind5 b0 b1 b2 b3 b4) (fun res => OneHot env.toEnvironment res (bits5Idx β0 β1 β2 β3 β4)) := by
  unfold ind5
  apply completeJudge.bind (ind2_complete env b0 b1 β0 β1 h0 h1); intro lo hlo
  apply completeJudge.bind (ind3_complete env b2 b3 b4 β2 β3 β4 h2 h3 h4); intro hi hhi
  have h := outerInd_complete env (by decide : 0 < 3) lo hi (bits2Idx β0 β1) (bits3Idx β2 β3 β4) hlo hhi
  rw [bits5Idx_eq] at h; exact h

def ind6 (b0 b1 b2 b3 b4 b5 : Wire) : Circuit Host (Vector Wire 64) := do
  let lo ← ind4 b0 b1 b2 b3
  let hi ← ind2 b4 b5
  outerInd (by decide : 0 < 15) lo hi

instance ind6Cost (b0 b1 b2 b3 b4 b5 : Wire) : Cost.HasCost (ind6 b0 b1 b2 b3 b4 b5) ⟨57, 57⟩ := by
  unfold ind6; infer_instance

instance ind6Meta (b0 b1 b2 b3 b4 b5 : Wire) : Metadata.Facts (ind6 b0 b1 b2 b3 b4 b5) := by
  unfold ind6; infer_instance

theorem ind6_checked {aff : Prop} (b0 b1 b2 b3 b4 b5 : Wire)
    (h0 : aff → Affine b0) (h1 : aff → Affine b1) (h2 : aff → Affine b2)
    (h3 : aff → Affine b3) (h4 : aff → Affine b4) (h5 : aff → Affine b5) :
    Shape.Checked aff (ind6 b0 b1 b2 b3 b4 b5) (fun res => ∀ c : Fin 64, Affine res[c]) := by
  unfold ind6
  apply Shape.Checked.bind (ind4_checked b0 b1 b2 b3 h0 h1 h2 h3); intro lo hlo
  apply Shape.Checked.bind (ind2_checked b4 b5 h4 h5); intro hi hhi
  exact outerInd_checked (by decide) lo hi hlo hhi

theorem ind6_safe {s : Nat} {b0 b1 b2 b3 b4 b5 : Wire}
    (h0 : Access.Reads s b0) (h1 : Access.Reads s b1) (h2 : Access.Reads s b2)
    (h3 : Access.Reads s b3) (h4 : Access.Reads s b4) (h5 : Access.Reads s b5) :
    Access.Safe s (ind6 b0 b1 b2 b3 b4 b5) (fun k res => ∀ c : Fin 64, Access.Reads k res[c]) := by
  unfold ind6
  apply Access.Safe.bind (ind4_safe h0 h1 h2 h3); intro k1 hk1 lo hlo
  apply Access.Safe.bind (ind2_safe (Access.readsLater h4 hk1) (Access.readsLater h5 hk1))
  intro k2 hk2 hi hhi
  exact outerInd_safe (by decide) (fun c => Access.readsLater (hlo c) hk2) hhi

def bits6Idx (β0 β1 β2 β3 β4 β5 : Bool) : Fin 64 :=
  ⟨β0.toNat + 2 * β1.toNat + 4 * β2.toNat + 8 * β3.toNat + 16 * β4.toNat + 32 * β5.toNat, by
    have h0 := Bool.toNat_lt β0; have h1 := Bool.toNat_lt β1; have h2 := Bool.toNat_lt β2
    have h3 := Bool.toNat_lt β3; have h4 := Bool.toNat_lt β4; have h5 := Bool.toNat_lt β5; omega⟩

private theorem bits6Idx_eq (β0 β1 β2 β3 β4 β5 : Bool) :
    (⟨(bits2Idx β4 β5).val * 16 + (bits4Idx β0 β1 β2 β3).val, by
      have := (bits2Idx β4 β5).isLt; have := (bits4Idx β0 β1 β2 β3).isLt; omega⟩ : Fin 64) =
      bits6Idx β0 β1 β2 β3 β4 β5 := by
  apply Fin.ext; simp only [bits6Idx, bits4Idx, bits2Idx]; ring

theorem ind6_sound (env : Environment Host) (b0 b1 b2 b3 b4 b5 : Wire) (β0 β1 β2 β3 β4 β5 : Bool)
    (h0 : b0.eval env = if β0 then 1 else 0) (h1 : b1.eval env = if β1 then 1 else 0)
    (h2 : b2.eval env = if β2 then 1 else 0) (h3 : b3.eval env = if β3 then 1 else 0)
    (h4 : b4.eval env = if β4 then 1 else 0) (h5 : b5.eval env = if β5 then 1 else 0) :
    soundJudge env (ind6 b0 b1 b2 b3 b4 b5) (fun res => OneHot env res (bits6Idx β0 β1 β2 β3 β4 β5)) := by
  unfold ind6
  apply soundJudge.bind (ind4_sound env b0 b1 b2 b3 β0 β1 β2 β3 h0 h1 h2 h3); intro lo hlo
  apply soundJudge.bind (ind2_sound env b4 b5 β4 β5 h4 h5); intro hi hhi
  have h := outerInd_sound env (by decide : 0 < 15) lo hi (bits4Idx β0 β1 β2 β3) (bits2Idx β4 β5) hlo hhi
  rw [bits6Idx_eq] at h; exact h

theorem ind6_complete (env : ProverEnvironment Host) (b0 b1 b2 b3 b4 b5 : Wire) (β0 β1 β2 β3 β4 β5 : Bool)
    (h0 : b0.eval env.toEnvironment = if β0 then 1 else 0)
    (h1 : b1.eval env.toEnvironment = if β1 then 1 else 0)
    (h2 : b2.eval env.toEnvironment = if β2 then 1 else 0)
    (h3 : b3.eval env.toEnvironment = if β3 then 1 else 0)
    (h4 : b4.eval env.toEnvironment = if β4 then 1 else 0)
    (h5 : b5.eval env.toEnvironment = if β5 then 1 else 0) :
    completeJudge env (ind6 b0 b1 b2 b3 b4 b5) (fun res => OneHot env.toEnvironment res (bits6Idx β0 β1 β2 β3 β4 β5)) := by
  unfold ind6
  apply completeJudge.bind (ind4_complete env b0 b1 b2 b3 β0 β1 β2 β3 h0 h1 h2 h3); intro lo hlo
  apply completeJudge.bind (ind2_complete env b4 b5 β4 β5 h4 h5); intro hi hhi
  have h := outerInd_complete env (by decide : 0 < 15) lo hi (bits4Idx β0 β1 β2 β3) (bits2Idx β4 β5) hlo hhi
  rw [bits6Idx_eq] at h; exact h


def ind7 (b0 b1 b2 b3 b4 b5 b6 : Wire) : Circuit Host (Vector Wire 128) := do
  let lo ← ind6 b0 b1 b2 b3 b4 b5
  outerInd (by decide : 0 < 63) lo (ind1 b6)

instance ind7Cost (b0 b1 b2 b3 b4 b5 b6 : Wire) : Cost.HasCost (ind7 b0 b1 b2 b3 b4 b5 b6) ⟨120, 120⟩ := by
  refine ⟨?_⟩
  unfold ind7
  exact CostIs.bind (ind6Cost _ _ _ _ _ _).count fun _ =>
    (outerIndCost (by decide : 0 < 63) _ (ind1 b6)).count

instance ind7Meta (b0 b1 b2 b3 b4 b5 b6 : Wire) : Metadata.Facts (ind7 b0 b1 b2 b3 b4 b5 b6) := by
  unfold ind7
  exact Metadata.bindMetadata (hf := fun _ => outerIndMeta (by decide : 0 < 63) _ (ind1 b6))

theorem ind7_checked {aff : Prop} (b0 b1 b2 b3 b4 b5 b6 : Wire)
    (h0 : aff → Affine b0) (h1 : aff → Affine b1) (h2 : aff → Affine b2)
    (h3 : aff → Affine b3) (h4 : aff → Affine b4) (h5 : aff → Affine b5) (h6 : aff → Affine b6) :
    Shape.Checked aff (ind7 b0 b1 b2 b3 b4 b5 b6) (fun res => ∀ c : Fin 128, Affine res[c]) := by
  unfold ind7
  apply Shape.Checked.bind (ind6_checked b0 b1 b2 b3 b4 b5 h0 h1 h2 h3 h4 h5); intro lo hlo
  exact outerInd_checked (by decide) lo (ind1 b6) hlo (fun h => ind1_affine (h6 h))

theorem ind7_safe {s : Nat} {b0 b1 b2 b3 b4 b5 b6 : Wire}
    (h0 : Access.Reads s b0) (h1 : Access.Reads s b1) (h2 : Access.Reads s b2)
    (h3 : Access.Reads s b3) (h4 : Access.Reads s b4) (h5 : Access.Reads s b5) (h6 : Access.Reads s b6) :
    Access.Safe s (ind7 b0 b1 b2 b3 b4 b5 b6) (fun k res => ∀ c : Fin 128, Access.Reads k res[c]) := by
  unfold ind7
  apply Access.Safe.bind (ind6_safe h0 h1 h2 h3 h4 h5); intro k1 hk1 lo hlo
  exact outerInd_safe (by decide) hlo (ind1_reads (Access.readsLater h6 hk1))

def bits7Idx (β0 β1 β2 β3 β4 β5 β6 : Bool) : Fin 128 :=
  ⟨β0.toNat + 2 * β1.toNat + 4 * β2.toNat + 8 * β3.toNat + 16 * β4.toNat + 32 * β5.toNat + 64 * β6.toNat, by
    have h0 := Bool.toNat_lt β0; have h1 := Bool.toNat_lt β1; have h2 := Bool.toNat_lt β2
    have h3 := Bool.toNat_lt β3; have h4 := Bool.toNat_lt β4; have h5 := Bool.toNat_lt β5
    have h6 := Bool.toNat_lt β6; omega⟩

private theorem bits7Idx_eq (β0 β1 β2 β3 β4 β5 β6 : Bool) :
    (⟨(⟨β6.toNat, by cases β6 <;> decide⟩ : Fin 2).val * 64 + (bits6Idx β0 β1 β2 β3 β4 β5).val, by
      have h6 := Bool.toNat_lt β6; have := (bits6Idx β0 β1 β2 β3 β4 β5).isLt; omega⟩ : Fin 128) =
      bits7Idx β0 β1 β2 β3 β4 β5 β6 := by
  apply Fin.ext; simp only [bits7Idx, bits6Idx]; ring

theorem ind7_sound (env : Environment Host) (b0 b1 b2 b3 b4 b5 b6 : Wire) (β0 β1 β2 β3 β4 β5 β6 : Bool)
    (h0 : b0.eval env = if β0 then 1 else 0) (h1 : b1.eval env = if β1 then 1 else 0)
    (h2 : b2.eval env = if β2 then 1 else 0) (h3 : b3.eval env = if β3 then 1 else 0)
    (h4 : b4.eval env = if β4 then 1 else 0) (h5 : b5.eval env = if β5 then 1 else 0)
    (h6 : b6.eval env = if β6 then 1 else 0) :
    soundJudge env (ind7 b0 b1 b2 b3 b4 b5 b6) (fun res => OneHot env res (bits7Idx β0 β1 β2 β3 β4 β5 β6)) := by
  unfold ind7
  apply soundJudge.bind (ind6_sound env b0 b1 b2 b3 b4 b5 β0 β1 β2 β3 β4 β5 h0 h1 h2 h3 h4 h5); intro lo hlo
  have h := outerInd_sound env (by decide : 0 < 63) lo (ind1 b6) (bits6Idx β0 β1 β2 β3 β4 β5)
    ⟨β6.toNat, by cases β6 <;> decide⟩ hlo (ind1_oneHot env b6 β6 h6)
  rw [bits7Idx_eq] at h; exact h

theorem ind7_complete (env : ProverEnvironment Host) (b0 b1 b2 b3 b4 b5 b6 : Wire) (β0 β1 β2 β3 β4 β5 β6 : Bool)
    (h0 : b0.eval env.toEnvironment = if β0 then 1 else 0)
    (h1 : b1.eval env.toEnvironment = if β1 then 1 else 0)
    (h2 : b2.eval env.toEnvironment = if β2 then 1 else 0)
    (h3 : b3.eval env.toEnvironment = if β3 then 1 else 0)
    (h4 : b4.eval env.toEnvironment = if β4 then 1 else 0)
    (h5 : b5.eval env.toEnvironment = if β5 then 1 else 0)
    (h6 : b6.eval env.toEnvironment = if β6 then 1 else 0) :
    completeJudge env (ind7 b0 b1 b2 b3 b4 b5 b6) (fun res => OneHot env.toEnvironment res (bits7Idx β0 β1 β2 β3 β4 β5 β6)) := by
  unfold ind7
  apply completeJudge.bind (ind6_complete env b0 b1 b2 b3 b4 b5 β0 β1 β2 β3 β4 β5 h0 h1 h2 h3 h4 h5); intro lo hlo
  have h := outerInd_complete env (by decide : 0 < 63) lo (ind1 b6) (bits6Idx β0 β1 β2 β3 β4 β5)
    ⟨β6.toNat, by cases β6 <;> decide⟩ hlo (ind1_oneHot env.toEnvironment b6 β6 h6)
  rw [bits7Idx_eq] at h; exact h

def ind8 (b0 b1 b2 b3 b4 b5 b6 b7 : Wire) : Circuit Host (Vector Wire 256) := do
  let lo ← ind7 b0 b1 b2 b3 b4 b5 b6
  outerInd (by decide : 0 < 127) lo (ind1 b7)

instance ind8Cost (b0 b1 b2 b3 b4 b5 b6 b7 : Wire) : Cost.HasCost (ind8 b0 b1 b2 b3 b4 b5 b6 b7) ⟨247, 247⟩ := by
  refine ⟨?_⟩
  unfold ind8
  exact CostIs.bind (ind7Cost _ _ _ _ _ _ _).count fun _ =>
    (outerIndCost (by decide : 0 < 127) _ (ind1 b7)).count

instance ind8Meta (b0 b1 b2 b3 b4 b5 b6 b7 : Wire) : Metadata.Facts (ind8 b0 b1 b2 b3 b4 b5 b6 b7) := by
  unfold ind8
  exact Metadata.bindMetadata (hf := fun _ => outerIndMeta (by decide : 0 < 127) _ (ind1 b7))

theorem ind8_checked {aff : Prop} (b0 b1 b2 b3 b4 b5 b6 b7 : Wire)
    (h0 : aff → Affine b0) (h1 : aff → Affine b1) (h2 : aff → Affine b2)
    (h3 : aff → Affine b3) (h4 : aff → Affine b4) (h5 : aff → Affine b5)
    (h6 : aff → Affine b6) (h7 : aff → Affine b7) :
    Shape.Checked aff (ind8 b0 b1 b2 b3 b4 b5 b6 b7) (fun res => ∀ c : Fin 256, Affine res[c]) := by
  unfold ind8
  apply Shape.Checked.bind (ind7_checked b0 b1 b2 b3 b4 b5 b6 h0 h1 h2 h3 h4 h5 h6); intro lo hlo
  exact outerInd_checked (by decide) lo (ind1 b7) hlo (fun h => ind1_affine (h7 h))

theorem ind8_safe {s : Nat} {b0 b1 b2 b3 b4 b5 b6 b7 : Wire}
    (h0 : Access.Reads s b0) (h1 : Access.Reads s b1) (h2 : Access.Reads s b2)
    (h3 : Access.Reads s b3) (h4 : Access.Reads s b4) (h5 : Access.Reads s b5)
    (h6 : Access.Reads s b6) (h7 : Access.Reads s b7) :
    Access.Safe s (ind8 b0 b1 b2 b3 b4 b5 b6 b7) (fun k res => ∀ c : Fin 256, Access.Reads k res[c]) := by
  unfold ind8
  apply Access.Safe.bind (ind7_safe h0 h1 h2 h3 h4 h5 h6); intro k1 hk1 lo hlo
  exact outerInd_safe (by decide) hlo (ind1_reads (Access.readsLater h7 hk1))

def bits8Idx (β0 β1 β2 β3 β4 β5 β6 β7 : Bool) : Fin 256 :=
  ⟨β0.toNat + 2 * β1.toNat + 4 * β2.toNat + 8 * β3.toNat + 16 * β4.toNat + 32 * β5.toNat + 64 * β6.toNat + 128 * β7.toNat, by
    have h0 := Bool.toNat_lt β0; have h1 := Bool.toNat_lt β1; have h2 := Bool.toNat_lt β2
    have h3 := Bool.toNat_lt β3; have h4 := Bool.toNat_lt β4; have h5 := Bool.toNat_lt β5
    have h6 := Bool.toNat_lt β6; have h7 := Bool.toNat_lt β7; omega⟩

private theorem bits8Idx_eq (β0 β1 β2 β3 β4 β5 β6 β7 : Bool) :
    (⟨(⟨β7.toNat, by cases β7 <;> decide⟩ : Fin 2).val * 128 + (bits7Idx β0 β1 β2 β3 β4 β5 β6).val, by
      have h7 := Bool.toNat_lt β7; have := (bits7Idx β0 β1 β2 β3 β4 β5 β6).isLt; omega⟩ : Fin 256) =
      bits8Idx β0 β1 β2 β3 β4 β5 β6 β7 := by
  apply Fin.ext; simp only [bits8Idx, bits7Idx]; ring

theorem ind8_sound (env : Environment Host) (b0 b1 b2 b3 b4 b5 b6 b7 : Wire) (β0 β1 β2 β3 β4 β5 β6 β7 : Bool)
    (h0 : b0.eval env = if β0 then 1 else 0) (h1 : b1.eval env = if β1 then 1 else 0)
    (h2 : b2.eval env = if β2 then 1 else 0) (h3 : b3.eval env = if β3 then 1 else 0)
    (h4 : b4.eval env = if β4 then 1 else 0) (h5 : b5.eval env = if β5 then 1 else 0)
    (h6 : b6.eval env = if β6 then 1 else 0) (h7 : b7.eval env = if β7 then 1 else 0) :
    soundJudge env (ind8 b0 b1 b2 b3 b4 b5 b6 b7) (fun res => OneHot env res (bits8Idx β0 β1 β2 β3 β4 β5 β6 β7)) := by
  unfold ind8
  apply soundJudge.bind (ind7_sound env b0 b1 b2 b3 b4 b5 b6 β0 β1 β2 β3 β4 β5 β6 h0 h1 h2 h3 h4 h5 h6); intro lo hlo
  have h := outerInd_sound env (by decide : 0 < 127) lo (ind1 b7) (bits7Idx β0 β1 β2 β3 β4 β5 β6)
    ⟨β7.toNat, by cases β7 <;> decide⟩ hlo (ind1_oneHot env b7 β7 h7)
  rw [bits8Idx_eq] at h; exact h

theorem ind8_complete (env : ProverEnvironment Host) (b0 b1 b2 b3 b4 b5 b6 b7 : Wire) (β0 β1 β2 β3 β4 β5 β6 β7 : Bool)
    (h0 : b0.eval env.toEnvironment = if β0 then 1 else 0)
    (h1 : b1.eval env.toEnvironment = if β1 then 1 else 0)
    (h2 : b2.eval env.toEnvironment = if β2 then 1 else 0)
    (h3 : b3.eval env.toEnvironment = if β3 then 1 else 0)
    (h4 : b4.eval env.toEnvironment = if β4 then 1 else 0)
    (h5 : b5.eval env.toEnvironment = if β5 then 1 else 0)
    (h6 : b6.eval env.toEnvironment = if β6 then 1 else 0)
    (h7 : b7.eval env.toEnvironment = if β7 then 1 else 0) :
    completeJudge env (ind8 b0 b1 b2 b3 b4 b5 b6 b7) (fun res => OneHot env.toEnvironment res (bits8Idx β0 β1 β2 β3 β4 β5 β6 β7)) := by
  unfold ind8
  apply completeJudge.bind (ind7_complete env b0 b1 b2 b3 b4 b5 b6 β0 β1 β2 β3 β4 β5 β6 h0 h1 h2 h3 h4 h5 h6); intro lo hlo
  have h := outerInd_complete env (by decide : 0 < 127) lo (ind1 b7) (bits7Idx β0 β1 β2 β3 β4 β5 β6)
    ⟨β7.toNat, by cases β7 <;> decide⟩ hlo (ind1_oneHot env.toEnvironment b7 β7 h7)
  rw [bits8Idx_eq] at h; exact h

/-! ### 2. Bitwise XOR-with-not-sign (`bitXorNot`, `xorBits`) and Signed `H2` (`signH2`) -/

/-- Computes `b ⊕ !s` = `1 - s + b * (2 * s - 1)` in 1 multiplication. -/
def bitXorNot (s b : Wire) : Circuit Host Wire := do
  let p ← mulWire b (constWire 2 * s - constWire 1)
  return constWire 1 - s + p

instance bitXorNotCost (s b : Wire) : Cost.HasCost (bitXorNot s b) ⟨1, 1⟩ := by
  unfold bitXorNot; infer_instance

instance bitXorNotMeta (s b : Wire) : Metadata.Facts (bitXorNot s b) := by
  unfold bitXorNot; infer_instance

theorem bitXorNot_checked {aff : Prop} (s b : Wire) (hs : aff → Affine s) (hb : aff → Affine b) :
    Shape.Checked aff (bitXorNot s b) Affine := by
  unfold bitXorNot
  apply Shape.Checked.bind (mulWire_checked b _ hb fun h => ((hs h).fconst_mul 2).sub (Affine.const 1))
  intro p hp
  exact Shape.Checked.pure _ fun h => ((Affine.const 1).sub (hs h)).add (hp h)

theorem bitXorNot_safe {n : Nat} {s b : Wire} (hs : Access.Reads n s) (hb : Access.Reads n b) :
    Access.Safe n (bitXorNot s b) Access.Reads := by
  unfold bitXorNot
  apply Access.Safe.bind (mulWire_safe hb (Access.minus (Access.times (Access.constReads n 2) hs) (Access.constReads n 1)))
  intro k hk p hp
  exact Access.Safe.pure _ fun m hm =>
    Access.plus (Access.minus (Access.constReads m 1) (Access.readsLater hs (hk.trans hm))) (Access.readsLater hp hm)

private theorem bitXorNot_eval_eq (env : Environment Host) (s b p : Wire) (σ β : Bool)
    (hs : s.eval env = if σ then 1 else 0) (hb : b.eval env = if β then 1 else 0)
    (hp : p.eval env = b.eval env * (constWire 2 * s - constWire 1).eval env) :
    (constWire 1 - s + p).eval env = if (xor β (!σ)) then 1 else 0 := by
  cases σ <;> cases β <;> simp [circuit_norm, constWire, hs, hb, hp] <;> ring

theorem bitXorNot_sound (env : Environment Host) (s b : Wire) (σ β : Bool)
    (hs : s.eval env = if σ then 1 else 0) (hb : b.eval env = if β then 1 else 0) :
    soundJudge env (bitXorNot s b) (fun w => w.eval env = if (xor β (!σ)) then 1 else 0) := by
  unfold bitXorNot
  apply soundJudge.bind (mulWire_sound env b _); intro p hp
  exact soundJudge.pure _ (bitXorNot_eval_eq env s b p σ β hs hb hp)

theorem bitXorNot_complete (env : ProverEnvironment Host) (s b : Wire) (σ β : Bool)
    (hs : s.eval env.toEnvironment = if σ then 1 else 0)
    (hb : b.eval env.toEnvironment = if β then 1 else 0) :
    completeJudge env (bitXorNot s b) (fun w => w.eval env.toEnvironment = if (xor β (!σ)) then 1 else 0) := by
  unfold bitXorNot
  apply completeJudge.bind (mulWire_complete env b _); intro p hp
  exact completeJudge.pure _ (bitXorNot_eval_eq env.toEnvironment s b p σ β hs hb hp)

def xorBitsAux (s : Wire) (f : Nat → Wire) : (k : Nat) → Circuit Host (Vector Wire k)
  | 0 => return #v[]
  | k + 1 => do
    let rest ← xorBitsAux s f k
    let w ← bitXorNot s (f k)
    return rest.push w

instance xorBitsAuxCost (s : Wire) (f : Nat → Wire) (k : Nat) :
    Cost.HasCost (xorBitsAux s f k) ⟨k, k⟩ := by
  induction k with
  | zero => unfold xorBitsAux; infer_instance
  | succ k ih =>
    refine ⟨?_⟩
    unfold xorBitsAux
    have heq : (⟨k + 1, k + 1⟩ : Count) = ⟨k, k⟩ + (⟨1, 1⟩ + Count.zero) := by cases k <;> rfl
    rw [heq]
    exact CostIs.bind ih.count fun _ => CostIs.bind (bitXorNotCost _ _).count fun _ => CostIs.pure _

instance xorBitsAuxMeta (s : Wire) (f : Nat → Wire) (k : Nat) :
    Metadata.Facts (xorBitsAux s f k) := by
  induction k with
  | zero => unfold xorBitsAux; infer_instance
  | succ k ih => unfold xorBitsAux; infer_instance

theorem xorBitsAux_checked {aff : Prop} (s : Wire) (f : Nat → Wire) (k : Nat)
    (hs : aff → Affine s) (hf : ∀ i < k, aff → Affine (f i)) :
    Shape.Checked aff (xorBitsAux s f k) (fun res => ∀ c : Fin k, Affine res[c]) := by
  induction k with
  | zero => unfold xorBitsAux; exact Shape.Checked.pure _ fun _ c => Fin.elim0 c
  | succ k ih =>
    unfold xorBitsAux
    apply Shape.Checked.bind (ih fun i hi => hf i (by omega)); intro rest hrest
    apply Shape.Checked.bind (bitXorNot_checked s (f k) hs (hf k (by omega))); intro w hw
    apply Shape.Checked.pure; intro h c
    by_cases hc : c.val < k
    · simp only [Fin.getElem_fin, Vector.getElem_push_lt hc]; exact hrest h ⟨c.val, hc⟩
    · have hceq : c.val = k := by omega
      simp only [Fin.getElem_fin, hceq, Vector.getElem_push_eq]; exact hw h

theorem xorBitsAux_safe {n : Nat} (s : Wire) (f : Nat → Wire) (k : Nat)
    (hs : Access.Reads n s) (hf : ∀ i < k, Access.Reads n (f i)) :
    Access.Safe n (xorBitsAux s f k) (fun t res => ∀ c : Fin k, Access.Reads t res[c]) := by
  induction k with
  | zero => unfold xorBitsAux; exact Access.Safe.pure _ fun _ _ c => Fin.elim0 c
  | succ k ih =>
    unfold xorBitsAux
    apply Access.Safe.bind (ih fun i hi => hf i (by omega)); intro t1 ht1 rest hrest
    apply Access.Safe.bind (bitXorNot_safe (Access.readsLater hs ht1) (Access.readsLater (hf k (by omega)) ht1))
    intro t2 ht2 w hw
    apply Access.Safe.pure; intro t ht c
    by_cases hc : c.val < k
    · simp only [Fin.getElem_fin, Vector.getElem_push_lt hc]
      exact Access.readsLater (hrest ⟨c.val, hc⟩) (ht2.trans ht)
    · have hceq : c.val = k := by omega
      simp only [Fin.getElem_fin, hceq, Vector.getElem_push_eq]
      exact Access.readsLater hw ht

theorem xorBitsAux_sound (env : Environment Host) (s : Wire) (f : Nat → Wire) (k : Nat)
    (σ : Bool) (β : Nat → Bool)
    (hs : s.eval env = if σ then 1 else 0)
    (hf : ∀ i < k, (f i).eval env = if β i then 1 else 0) :
    soundJudge env (xorBitsAux s f k) (fun res =>
      ∀ c : Fin k, res[c].eval env = if (xor (β c.val) (!σ)) then 1 else 0) := by
  induction k with
  | zero => unfold xorBitsAux; exact soundJudge.pure _ fun c => Fin.elim0 c
  | succ k ih =>
    unfold xorBitsAux
    apply soundJudge.bind (ih fun i hi => hf i (by omega)); intro rest hrest
    apply soundJudge.bind (bitXorNot_sound env s (f k) σ (β k) hs (hf k (by omega))); intro w hw
    apply soundJudge.pure; intro c
    by_cases hc : c.val < k
    · simp only [Fin.getElem_fin, Vector.getElem_push_lt hc]; exact hrest ⟨c.val, hc⟩
    · have hceq : c.val = k := by omega
      simp only [Fin.getElem_fin, hceq, Vector.getElem_push_eq]; exact hw

theorem xorBitsAux_complete (env : ProverEnvironment Host) (s : Wire) (f : Nat → Wire) (k : Nat)
    (σ : Bool) (β : Nat → Bool)
    (hs : s.eval env.toEnvironment = if σ then 1 else 0)
    (hf : ∀ i < k, (f i).eval env.toEnvironment = if β i then 1 else 0) :
    completeJudge env (xorBitsAux s f k) (fun res =>
      ∀ c : Fin k, res[c].eval env.toEnvironment = if (xor (β c.val) (!σ)) then 1 else 0) := by
  induction k with
  | zero => unfold xorBitsAux; exact completeJudge.pure _ fun c => Fin.elim0 c
  | succ k ih =>
    unfold xorBitsAux
    apply completeJudge.bind (ih fun i hi => hf i (by omega)); intro rest hrest
    apply completeJudge.bind (bitXorNot_complete env s (f k) σ (β k) hs (hf k (by omega))); intro w hw
    apply completeJudge.pure; intro c
    by_cases hc : c.val < k
    · simp only [Fin.getElem_fin, Vector.getElem_push_lt hc]; exact hrest ⟨c.val, hc⟩
    · have hceq : c.val = k := by omega
      simp only [Fin.getElem_fin, hceq, Vector.getElem_push_eq]; exact hw

/-- Multiply `yPos : H2` by `(2*s - 1)` in 2 multiplications to obtain signed `yQ`. -/
def signH2 (s : Wire) (yPos : H2) : Circuit Host H2 := do
  let sg := constWire 2 * s - constWire 1
  let lo ← mulWire sg yPos.1
  let hi ← mulWire sg yPos.2
  return (lo, hi)

instance signH2Cost (s : Wire) (yPos : H2) : Cost.HasCost (signH2 s yPos) ⟨2, 2⟩ := by
  unfold signH2; infer_instance

instance signH2Meta (s : Wire) (yPos : H2) : Metadata.Facts (signH2 s yPos) := by
  unfold signH2; infer_instance

theorem signH2_checked {aff : Prop} (s : Wire) (yPos : H2)
    (hs : aff → Affine s) (hy : aff → H2Affine yPos) :
    Shape.Checked aff (signH2 s yPos) H2Affine := by
  unfold signH2
  have hsg : aff → Affine (constWire 2 * s - constWire 1) := fun h => ((hs h).fconst_mul 2).sub (Affine.const 1)
  apply Shape.Checked.bind (mulWire_checked _ yPos.1 hsg fun h => (hy h).1); intro lo hlo
  apply Shape.Checked.bind (mulWire_checked _ yPos.2 hsg fun h => (hy h).2); intro hi hhi
  exact Shape.Checked.pure _ fun h => ⟨hlo h, hhi h⟩

theorem signH2_safe {n : Nat} {s : Wire} {yPos : H2}
    (hs : Access.Reads n s) (hy : H2Reads n yPos) :
    Access.Safe n (signH2 s yPos) H2Reads := by
  unfold signH2
  have hsg : Access.Reads n (constWire 2 * s - constWire 1) :=
    Access.minus (Access.times (Access.constReads n 2) hs) (Access.constReads n 1)
  apply Access.Safe.bind (mulWire_safe hsg hy.1); intro k1 hk1 lo hlo
  apply Access.Safe.bind (mulWire_safe (Access.readsLater hsg hk1) (Access.readsLater hy.2 hk1)); intro k2 hk2 hi hhi
  exact Access.Safe.pure _ fun m hm => ⟨Access.readsLater hlo (hk2.trans hm), Access.readsLater hhi hm⟩

private theorem signH2_at {env : Environment Host} {s lo hi : Wire} {yPos : H2} {σ : Bool} {v : ℕ}
    (hs : s.eval env = if σ then 1 else 0)
    (hy : H2AtSigned env yPos (v : ℤ))
    (hlo : lo.eval env = (constWire 2 * s - constWire 1).eval env * yPos.1.eval env)
    (hhi : hi.eval env = (constWire 2 * s - constWire 1).eval env * yPos.2.eval env) :
    H2AtSigned env (lo, hi) (if σ then (v : ℤ) else -(v : ℤ)) := by
  obtain ⟨a, b, ha, hb, hsum, hy1, hy2⟩ := hy
  cases σ with
  | true =>
    refine ⟨a, b, ha, hb, hsum, ?_, ?_⟩
    · rw [hlo, hy1]; simp [circuit_norm, constWire, hs]; ring
    · rw [hhi, hy2]; simp [circuit_norm, constWire, hs]; ring
  | false =>
    refine ⟨-a, -b, by rw [abs_neg]; exact ha, by rw [abs_neg]; exact hb, by simp only [Bool.false_eq_true, ↓reduceIte]; linarith, ?_, ?_⟩
    · rw [hlo, hy1]; simp [circuit_norm, constWire, hs]
    · rw [hhi, hy2]; simp [circuit_norm, constWire, hs]

theorem signH2_sound (env : Environment Host) (s : Wire) (yPos : H2) (σ : Bool) (v : ℕ)
    (hs : s.eval env = if σ then 1 else 0) (hy : H2AtSigned env yPos (v : ℤ)) :
    soundJudge env (signH2 s yPos) (fun yQ => H2AtSigned env yQ (if σ then (v : ℤ) else -(v : ℤ))) := by
  unfold signH2
  apply soundJudge.bind (mulWire_sound env _ yPos.1); intro lo hlo
  apply soundJudge.bind (mulWire_sound env _ yPos.2); intro hi hhi
  exact soundJudge.pure _ (signH2_at hs hy hlo hhi)

theorem signH2_complete (env : ProverEnvironment Host) (s : Wire) (yPos : H2) (σ : Bool) (v : ℕ)
    (hs : s.eval env.toEnvironment = if σ then 1 else 0) (hy : H2AtSigned env.toEnvironment yPos (v : ℤ)) :
    completeJudge env (signH2 s yPos) (fun yQ => H2AtSigned env.toEnvironment yQ (if σ then (v : ℤ) else -(v : ℤ))) := by
  unfold signH2
  apply completeJudge.bind (mulWire_complete env _ yPos.1); intro lo hlo
  apply completeJudge.bind (mulWire_complete env _ yPos.2); intro hi hhi
  exact completeJudge.pure _ (signH2_at hs hy hlo hhi)

/-! ### 3. 2D Factorized Table Lookup (`lookup2DLimb`, `lookup2DPoint`) -/

def colDot {C : Nat} (indC : Vector Wire C) (vals : Fin C → ℕ) : Wire :=
  sumWires (fun col : Fin C => constWire (vals col) * indC[col])

theorem colDot_affine {C : Nat} (indC : Vector Wire C) (vals : Fin C → ℕ)
    (hC : ∀ c : Fin C, Affine indC[c]) : Affine (colDot indC vals) :=
  sumWires_affine _ fun col => (hC col).fconst_mul (vals col : Host)

theorem colDot_reads {n C : Nat} (indC : Vector Wire C) (vals : Fin C → ℕ)
    (hC : ∀ c : Fin C, Access.Reads n indC[c]) : Access.Reads n (colDot indC vals) :=
  sumWires_reads _ fun col => Access.times (Access.constReads n (vals col)) (hC col)

theorem colDot_eval {env : Environment Host} {C : Nat} (indC : Vector Wire C) (vals : Fin C → ℕ)
    {c0 : Fin C} (hC : OneHot env indC c0) :
    (colDot indC vals).eval env = (vals c0 : Host) := by
  unfold colDot
  rw [sumWires_eval]
  have : (∑ col : Fin C, (constWire (vals col) * indC[col]).eval env) =
      ∑ col : Fin C, (if col = c0 then (vals col : Host) else 0) := by
    apply Finset.sum_congr rfl; intro col _
    have hcol := hC col
    simp only [Fin.getElem_fin] at hcol
    simp only [circuit_norm, constWire, hcol]
    split_ifs <;> simp
  rw [this, Finset.sum_ite_eq' Finset.univ c0]
  simp

def lookup2DRows {C R : Nat} (indC : Vector Wire C) (indR : Vector Wire R)
    (T : Fin R → Fin C → ℕ) : (k : Nat) → k ≤ R → Circuit Host Wire
  | 0, _ => return constWire 0
  | 1, hk => do
    let row : Fin R := ⟨0, by omega⟩
    mulWire indR[row] (colDot indC (T row))
  | k + 2, hk => do
    let acc ← lookup2DRows indC indR T k (by omega)
    let r0 : Fin R := ⟨k, by omega⟩
    let r1 : Fin R := ⟨k + 1, by omega⟩
    let a0 := colDot indC (T r0)
    let a1 := colDot indC (T r1)
    let corr := colDot indC (fun c => (T r0 c * T r1 c) % scalarPrime)
    let p ← mulWire (indR[r0] + a1) (indR[r1] + a0)
    return acc + (p + (-corr))

private theorem lookup2DRows_cost_aux {C R : Nat} (indC : Vector Wire C) (indR : Vector Wire R)
    (T : Fin R → Fin C → ℕ) (k : Nat) (hk : k ≤ R) :
    CostIs (lookup2DRows indC indR T k hk) ⟨(k + 1) / 2, (k + 1) / 2⟩ := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => unfold lookup2DRows; exact CostIs.pure _
    | 1 => unfold lookup2DRows; exact (mulWireCost _ _).count
    | k + 2 =>
      unfold lookup2DRows
      have heq : (⟨(k + 2 + 1) / 2, (k + 2 + 1) / 2⟩ : Count) =
          ⟨(k + 1) / 2, (k + 1) / 2⟩ + (⟨1, 1⟩ + Count.zero) := by
        change (⟨(k + 2 + 1) / 2, (k + 2 + 1) / 2⟩ : Count) =
          ⟨(k + 1) / 2 + (1 + 0), (k + 1) / 2 + (1 + 0)⟩
        congr 1 <;> omega
      rw [heq]
      exact CostIs.bind (ih k (by omega) (by omega)) fun _ =>
        CostIs.bind (mulWireCost _ _).count fun _ => CostIs.pure _

instance lookup2DRowsCost {C R : Nat} (indC : Vector Wire C) (indR : Vector Wire R)
    (T : Fin R → Fin C → ℕ) (k : Nat) (hk : k ≤ R) :
    Cost.HasCost (lookup2DRows indC indR T k hk) ⟨(k + 1) / 2, (k + 1) / 2⟩ :=
  ⟨lookup2DRows_cost_aux indC indR T k hk⟩

instance lookup2DRowsMeta {C R : Nat} (indC : Vector Wire C) (indR : Vector Wire R)
    (T : Fin R → Fin C → ℕ) (k : Nat) (hk : k ≤ R) :
    Metadata.Facts (lookup2DRows indC indR T k hk) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => unfold lookup2DRows; infer_instance
    | 1 => unfold lookup2DRows; infer_instance
    | k + 2 => unfold lookup2DRows; have := ih k (by omega) (by omega); infer_instance

theorem lookup2DRows_checked {aff : Prop} {C R : Nat} (indC : Vector Wire C) (indR : Vector Wire R)
    (T : Fin R → Fin C → ℕ)
    (hC : aff → ∀ c : Fin C, Affine indC[c]) (hR : aff → ∀ r : Fin R, Affine indR[r])
    (k : Nat) (hk : k ≤ R) :
    Shape.Checked aff (lookup2DRows indC indR T k hk) Affine := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => unfold lookup2DRows; exact Shape.Checked.pure _ fun _ => Affine.const 0
    | 1 =>
      unfold lookup2DRows
      exact mulWire_checked _ _ (fun h => hR h ⟨0, by omega⟩) (fun h => colDot_affine indC _ (hC h))
    | k + 2 =>
      unfold lookup2DRows
      apply Shape.Checked.bind (ih k (by omega) (by omega)); intro acc hacc
      apply Shape.Checked.bind (mulWire_checked _ _
        (fun h => (hR h ⟨k, by omega⟩).add (colDot_affine indC _ (hC h)))
        (fun h => (hR h ⟨k + 1, by omega⟩).add (colDot_affine indC _ (hC h))))
      intro p hp
      exact Shape.Checked.pure _ fun h => (hacc h).add ((hp h).add ((colDot_affine indC _ (hC h)).neg))

theorem lookup2DRows_safe {n C R : Nat} {indC : Vector Wire C} {indR : Vector Wire R}
    (T : Fin R → Fin C → ℕ)
    (hC : ∀ c : Fin C, Access.Reads n indC[c]) (hR : ∀ r : Fin R, Access.Reads n indR[r])
    (k : Nat) (hk : k ≤ R) :
    Access.Safe n (lookup2DRows indC indR T k hk) Access.Reads := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => unfold lookup2DRows; exact Access.Safe.pure _ fun m _ => Access.constReads m 0
    | 1 =>
      unfold lookup2DRows
      exact mulWire_safe (hR ⟨0, by omega⟩) (colDot_reads indC _ hC)
    | k + 2 =>
      unfold lookup2DRows
      apply Access.Safe.bind (ih k (by omega) (by omega)); intro t1 ht1 acc hacc
      apply Access.Safe.bind (mulWire_safe
        (Access.plus (Access.readsLater (hR ⟨k, by omega⟩) ht1) (colDot_reads indC _ fun c => Access.readsLater (hC c) ht1))
        (Access.plus (Access.readsLater (hR ⟨k + 1, by omega⟩) ht1) (colDot_reads indC _ fun c => Access.readsLater (hC c) ht1)))
      intro t2 ht2 p hp
      exact Access.Safe.pure _ fun t ht =>
        Access.plus (Access.readsLater hacc (ht2.trans ht))
          (Access.plus (Access.readsLater hp ht) (fun env env' h => by
            show Expression.eval env (-colDot indC (fun c => (T ⟨k, by omega⟩ c * T ⟨k + 1, by omega⟩ c) % scalarPrime)) =
                 Expression.eval env' (-colDot indC (fun c => (T ⟨k, by omega⟩ c * T ⟨k + 1, by omega⟩ c) % scalarPrime))
            have hc := colDot_reads indC (fun c => (T ⟨k, by omega⟩ c * T ⟨k + 1, by omega⟩ c) % scalarPrime)
              (fun c => Access.readsLater (hC c) ((ht1.trans ht2).trans ht)) env env' h
            simp only [Expression.eval] at hc ⊢
            exact congrArg (-1 * ·) hc))

theorem lookup2DRows_sound (env : Environment Host) {C R : Nat} (indC : Vector Wire C) (indR : Vector Wire R)
    (T : Fin R → Fin C → ℕ) (c0 : Fin C) (r0 : Fin R)
    (hC : OneHot env indC c0) (hR : OneHot env indR r0)
    (k : Nat) (hk : k ≤ R) :
    soundJudge env (lookup2DRows indC indR T k hk) (fun w =>
      w.eval env = if r0.val < k then (T r0 c0 : Host) else 0) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      unfold lookup2DRows
      exact soundJudge.pure _ (by simp [constWire, circuit_norm])
    | 1 =>
      unfold lookup2DRows
      apply soundJudge.weaken (mulWire_sound env indR[(⟨0, by omega⟩ : Fin R)] (colDot indC (T ⟨0, by omega⟩))); intro p hp
      have hR0 := hR ⟨0, by omega⟩
      simp only [Fin.getElem_fin] at hR0
      rw [hp, colDot_eval indC _ hC]
      change Expression.eval _ indR[0] * _ = _
      rw [hR0]
      by_cases heq : r0.val = 0
      · have hfeq : (⟨0, by omega⟩ : Fin R) = r0 := Fin.ext heq.symm
        simp [heq, hfeq]
      · have hne : (⟨0, by omega⟩ : Fin R) ≠ r0 := fun h => heq (congrArg Fin.val h).symm
        have hlt : ¬ r0.val < 1 := by omega
        simp [hlt, hne]
    | k + 2 =>
      unfold lookup2DRows
      apply soundJudge.bind (ih k (by omega) (by omega)); intro acc hacc
      dsimp only
      apply soundJudge.bind (mulWire_sound env (indR[(⟨k, by omega⟩ : Fin R)] + colDot indC (T ⟨k + 1, by omega⟩))
        (indR[(⟨k + 1, by omega⟩ : Fin R)] + colDot indC (T ⟨k, by omega⟩))); intro p hp
      apply soundJudge.pure
      have hRk := hR ⟨k, by omega⟩
      have hRk1 := hR ⟨k + 1, by omega⟩
      simp only [Fin.getElem_fin] at hRk hRk1
      simp only [circuit_norm, hacc, hp, hRk, hRk1, colDot_eval indC _ hC]
      have hmod : (((T ⟨k, by omega⟩ c0 * T ⟨k + 1, by omega⟩ c0) % scalarPrime : ℕ) : Host) =
          (T ⟨k, by omega⟩ c0 : Host) * (T ⟨k + 1, by omega⟩ c0 : Host) := by
        rw [← Nat.cast_mul]; exact ZMod.natCast_mod _ scalarPrime
      rw [hmod]
      by_cases hlt : r0.val < k
      · have hne0 : (⟨k, by omega⟩ : Fin R) ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne1 : (⟨k + 1, by omega⟩ : Fin R) ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hlt' : r0.val < k + 2 := by omega
        simp [hlt, hlt', hne0, hne1]; ring
      · by_cases heq0 : r0.val = k
        · have hf0 : (⟨k, by omega⟩ : Fin R) = r0 := Fin.ext heq0.symm
          have hne1 : (⟨k + 1, by omega⟩ : Fin R) ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hlt' : r0.val < k + 2 := by omega
          simp [hlt, hlt', hf0, hne1]; ring
        · by_cases heq1 : r0.val = k + 1
          · have hne0 : (⟨k, by omega⟩ : Fin R) ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hf1 : (⟨k + 1, by omega⟩ : Fin R) = r0 := Fin.ext heq1.symm
            have hlt' : r0.val < k + 2 := by omega
            simp [hlt, hlt', hne0, hf1]; ring
          · have hne0 : (⟨k, by omega⟩ : Fin R) ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hne1 : (⟨k + 1, by omega⟩ : Fin R) ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hlt' : ¬ r0.val < k + 2 := by omega
            simp [hlt, hlt', hne0, hne1]; ring

theorem lookup2DRows_complete (env : ProverEnvironment Host) {C R : Nat} (indC : Vector Wire C) (indR : Vector Wire R)
    (T : Fin R → Fin C → ℕ) (c0 : Fin C) (r0 : Fin R)
    (hC : OneHot env.toEnvironment indC c0) (hR : OneHot env.toEnvironment indR r0)
    (k : Nat) (hk : k ≤ R) :
    completeJudge env (lookup2DRows indC indR T k hk) (fun w =>
      w.eval env.toEnvironment = if r0.val < k then (T r0 c0 : Host) else 0) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      unfold lookup2DRows
      exact completeJudge.pure _ (by simp [constWire, circuit_norm])
    | 1 =>
      unfold lookup2DRows
      apply completeJudge.weaken (mulWire_complete env indR[(⟨0, by omega⟩ : Fin R)] (colDot indC (T ⟨0, by omega⟩))); intro p hp
      have hR0 := hR ⟨0, by omega⟩
      simp only [Fin.getElem_fin] at hR0
      rw [hp, colDot_eval indC _ hC]
      change Expression.eval _ indR[0] * _ = _
      rw [hR0]
      by_cases heq : r0.val = 0
      · have hfeq : (⟨0, by omega⟩ : Fin R) = r0 := Fin.ext heq.symm
        simp [heq, hfeq]
      · have hne : (⟨0, by omega⟩ : Fin R) ≠ r0 := fun h => heq (congrArg Fin.val h).symm
        have hlt : ¬ r0.val < 1 := by omega
        simp [hlt, hne]
    | k + 2 =>
      unfold lookup2DRows
      apply completeJudge.bind (ih k (by omega) (by omega)); intro acc hacc
      dsimp only
      apply completeJudge.bind (mulWire_complete env (indR[(⟨k, by omega⟩ : Fin R)] + colDot indC (T ⟨k + 1, by omega⟩))
        (indR[(⟨k + 1, by omega⟩ : Fin R)] + colDot indC (T ⟨k, by omega⟩))); intro p hp
      apply completeJudge.pure
      have hRk := hR ⟨k, by omega⟩
      have hRk1 := hR ⟨k + 1, by omega⟩
      simp only [Fin.getElem_fin] at hRk hRk1
      simp only [circuit_norm, hacc, hp, hRk, hRk1, colDot_eval indC _ hC]
      have hmod : (((T ⟨k, by omega⟩ c0 * T ⟨k + 1, by omega⟩ c0) % scalarPrime : ℕ) : Host) =
          (T ⟨k, by omega⟩ c0 : Host) * (T ⟨k + 1, by omega⟩ c0 : Host) := by
        rw [← Nat.cast_mul]; exact ZMod.natCast_mod _ scalarPrime
      rw [hmod]
      by_cases hlt : r0.val < k
      · have hne0 : (⟨k, by omega⟩ : Fin R) ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne1 : (⟨k + 1, by omega⟩ : Fin R) ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hlt' : r0.val < k + 2 := by omega
        simp [hlt, hlt', hne0, hne1]; ring
      · by_cases heq0 : r0.val = k
        · have hf0 : (⟨k, by omega⟩ : Fin R) = r0 := Fin.ext heq0.symm
          have hne1 : (⟨k + 1, by omega⟩ : Fin R) ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hlt' : r0.val < k + 2 := by omega
          simp [hlt, hlt', hf0, hne1]; ring
        · by_cases heq1 : r0.val = k + 1
          · have hne0 : (⟨k, by omega⟩ : Fin R) ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hf1 : (⟨k + 1, by omega⟩ : Fin R) = r0 := Fin.ext heq1.symm
            have hlt' : r0.val < k + 2 := by omega
            simp [hlt, hlt', hne0, hf1]; ring
          · have hne0 : (⟨k, by omega⟩ : Fin R) ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hne1 : (⟨k + 1, by omega⟩ : Fin R) ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hlt' : ¬ r0.val < k + 2 := by omega
            simp [hlt, hlt', hne0, hne1]; ring

/-! Two coordinates share one multiplication over the last four selector
rows. Relative to the fourth, three differences suffice in each output.
A selector pair can weight two independent differences at once since
the indicated rows are disjoint and the column indicator is one-hot. -/

private def pickTwo {C R : Nat} (cols : Vector Wire C) (rows : Vector Wire R)
    (i j : Fin R) (u v : Fin C → ℕ) : Circuit Host Wire := do
  let xy ← mulWire (rows[i] + colDot cols v) (rows[j] + colDot cols u)
  return xy - colDot cols (fun c => u c * v c % scalarPrime)

private instance pickTwoCost {C R : Nat} (cols : Vector Wire C) (rows : Vector Wire R)
    (i j : Fin R) (u v : Fin C → ℕ) :
    Cost.HasCost (pickTwo cols rows i j u v) ⟨1, 1⟩ := by
  unfold pickTwo; infer_instance

private instance pickTwoMeta {C R : Nat} (cols : Vector Wire C) (rows : Vector Wire R)
    (i j : Fin R) (u v : Fin C → ℕ) :
    Metadata.Facts (pickTwo cols rows i j u v) := by
  unfold pickTwo; infer_instance

private theorem pickTwo_checked {aff : Prop} {C R : Nat} (cols : Vector Wire C) (rows : Vector Wire R)
    (i j : Fin R) (u v : Fin C → ℕ)
    (hC : aff → ∀ c : Fin C, Affine cols[c]) (hR : aff → ∀ r : Fin R, Affine rows[r]) :
    Shape.Checked aff (pickTwo cols rows i j u v) Affine := by
  unfold pickTwo
  apply Shape.Checked.bind (mulWire_checked _ _
    (fun h => (hR h i).add (colDot_affine _ _ (hC h))) (fun h => (hR h j).add (colDot_affine _ _ (hC h))))
  intro p hp
  exact Shape.Checked.pure _ fun h => (hp h).sub (colDot_affine _ _ (hC h))

private theorem pickTwo_safe {n C R : Nat} {cols : Vector Wire C} {rows : Vector Wire R}
    (i j : Fin R) (u v : Fin C → ℕ)
    (hC : ∀ c : Fin C, Access.Reads n cols[c]) (hR : ∀ r : Fin R, Access.Reads n rows[r]) :
    Access.Safe n (pickTwo cols rows i j u v) Access.Reads := by
  unfold pickTwo
  apply Access.Safe.bind (mulWire_safe (Access.plus (hR i) (colDot_reads _ _ hC))
    (Access.plus (hR j) (colDot_reads _ _ hC)))
  intro k hk p hp
  exact Access.Safe.pure _ fun _ hm => Access.minus (Access.readsLater hp hm)
    (Access.readsLater (colDot_reads _ _ hC) (hk.trans hm))

private theorem pickTwo_eval (env : Environment Host) {C R : Nat} (cols : Vector Wire C) (rows : Vector Wire R)
    (i j : Fin R) (u v : Fin C → ℕ) (c : Fin C) (r : Fin R) (hne : i ≠ j)
    (hC : OneHot env cols c) (hR : OneHot env rows r) (p : Wire)
    (hp : p.eval env = (rows[i] + colDot cols v).eval env * (rows[j] + colDot cols u).eval env) :
    (p - colDot cols (fun c => u c * v c % scalarPrime)).eval env =
      (if i = r then (u c : Host) else 0) + (if j = r then (v c : Host) else 0) := by
  have hmod : (((u c * v c % scalarPrime : ℕ)) : Host) = (u c : Host) * (v c : Host) := by
    rw [← Nat.cast_mul]; exact ZMod.natCast_mod _ scalarPrime
  have hi := hR i
  have hj := hR j
  simp only [Fin.getElem_fin] at hi hj
  simp only [eval_sub, hp, circuit_norm, hi, hj, colDot_eval _ _ hC, hmod]
  split_ifs with h1 h2 h3
  · exact (hne (h1.trans h2.symm)).elim
  all_goals ring

private theorem pickTwo_sound (env : Environment Host) {C R : Nat} (cols : Vector Wire C) (rows : Vector Wire R)
    (i j : Fin R) (u v : Fin C → ℕ) (c : Fin C) (r : Fin R) (hne : i ≠ j)
    (hC : OneHot env cols c) (hR : OneHot env rows r) :
    soundJudge env (pickTwo cols rows i j u v) (fun p => p.eval env =
      (if i = r then (u c : Host) else 0) + (if j = r then (v c : Host) else 0)) := by
  unfold pickTwo
  apply soundJudge.bind (mulWire_sound env _ _); intro p hp
  exact soundJudge.pure _ (pickTwo_eval env cols rows i j u v c r hne hC hR _ hp)

private theorem pickTwo_complete (env : ProverEnvironment Host) {C R : Nat} (cols : Vector Wire C) (rows : Vector Wire R)
    (i j : Fin R) (u v : Fin C → ℕ) (c : Fin C) (r : Fin R) (hne : i ≠ j)
    (hC : OneHot env.toEnvironment cols c) (hR : OneHot env.toEnvironment rows r) :
    completeJudge env (pickTwo cols rows i j u v) (fun p => p.eval env.toEnvironment =
      (if i = r then (u c : Host) else 0) + (if j = r then (v c : Host) else 0)) := by
  unfold pickTwo
  apply completeJudge.bind (mulWire_complete env _ _); intro p hp
  exact completeJudge.pure _ (pickTwo_eval env.toEnvironment cols rows i j u v c r hne hC hR _ hp)

private def rowDiff (x y : ℕ) : ℕ := x + scalarPrime - y % scalarPrime

private theorem rowDiff_cast (x y : ℕ) : (rowDiff x y : Host) = (x : Host) - (y : Host) := by
  unfold rowDiff
  rw [Nat.cast_sub (by have := Nat.mod_lt y (by decide : scalarPrime > 0); omega),
    Nat.cast_add, ZMod.natCast_self, _root_.add_zero, ZMod.natCast_mod]

private abbrev rowA (m : ℕ) : Fin (m + 4) := ⟨m, by omega⟩
private abbrev rowB (m : ℕ) : Fin (m + 4) := ⟨m + 1, by omega⟩
private abbrev rowC (m : ℕ) : Fin (m + 4) := ⟨m + 2, by omega⟩
private abbrev rowD (m : ℕ) : Fin (m + 4) := ⟨m + 3, by omega⟩

private def residual {C m : ℕ} (T : Fin (m + 4) → Fin C → ℕ)
    (i : Fin (m + 4)) (c : Fin C) := rowDiff (T i c) (T (rowD m) c)

private def pairedRows {C m : Nat} (cols : Vector Wire C) (rows : Vector Wire (m + 4))
    (T U : Fin (m + 4) → Fin C → ℕ) : Circuit Host (Wire × Wire) := do
  let x ← lookup2DRows cols rows (residual T) m (by omega)
  let y ← lookup2DRows cols rows (residual U) m (by omega)
  let u ← pickTwo cols rows (rowA m) (rowB m)
    (fun c => rowDiff (residual T (rowA m) c) (residual U (rowA m) c)) (residual T (rowB m))
  let v ← pickTwo cols rows (rowB m) (rowC m) (residual U (rowB m))
    (fun c => rowDiff (residual U (rowC m) c) (residual T (rowC m) c))
  let z ← pickTwo cols rows (rowA m) (rowC m) (residual U (rowA m)) (residual T (rowC m))
  return (colDot cols (T (rowD m)) + x + u + z, colDot cols (U (rowD m)) + y + v + z)

private def pairCost (m : ℕ) := (m + 1) / 2 + ((m + 1) / 2 + (1 + (1 + (1 + 0))))

private instance pairedRowsCost {C m : Nat} (cols : Vector Wire C) (rows : Vector Wire (m + 4))
    (T U : Fin (m + 4) → Fin C → ℕ) :
    Cost.HasCost (pairedRows cols rows T U) ⟨pairCost m, pairCost m⟩ := by
  unfold pairedRows
  exact ⟨CostIs.bind (lookup2DRowsCost _ _ _ _ _).count fun _ =>
    CostIs.bind (lookup2DRowsCost _ _ _ _ _).count fun _ =>
      CostIs.bind (pickTwoCost _ _ _ _ _ _).count fun _ =>
        CostIs.bind (pickTwoCost _ _ _ _ _ _).count fun _ =>
          CostIs.bind (pickTwoCost _ _ _ _ _ _).count fun _ => CostIs.pure _⟩

private instance pairedRowsMeta {C m : Nat} (cols : Vector Wire C) (rows : Vector Wire (m + 4))
    (T U : Fin (m + 4) → Fin C → ℕ) : Metadata.Facts (pairedRows cols rows T U) := by
  unfold pairedRows; infer_instance

private theorem pairedRows_checked {aff : Prop} {C m : Nat} (cols : Vector Wire C) (rows : Vector Wire (m + 4))
    (T U : Fin (m + 4) → Fin C → ℕ)
    (hC : aff → ∀ c : Fin C, Affine cols[c]) (hR : aff → ∀ r : Fin (m + 4), Affine rows[r]) :
    Shape.Checked aff (pairedRows cols rows T U) H2Affine := by
  unfold pairedRows
  apply Shape.Checked.bind (lookup2DRows_checked cols rows _ hC hR m _); intro x hx
  apply Shape.Checked.bind (lookup2DRows_checked cols rows _ hC hR m _); intro y hy
  apply Shape.Checked.bind (pickTwo_checked cols rows _ _ _ _ hC hR); intro u hu
  apply Shape.Checked.bind (pickTwo_checked cols rows _ _ _ _ hC hR); intro v hv
  apply Shape.Checked.bind (pickTwo_checked cols rows _ _ _ _ hC hR); intro z hz
  exact Shape.Checked.pure _ fun h => ⟨
    (((colDot_affine _ _ (hC h)).add (hx h)).add (hu h)).add (hz h),
    (((colDot_affine _ _ (hC h)).add (hy h)).add (hv h)).add (hz h)⟩

private theorem pairedRows_safe {n C m : Nat} {cols : Vector Wire C} {rows : Vector Wire (m + 4)}
    (T U : Fin (m + 4) → Fin C → ℕ)
    (hC : ∀ c : Fin C, Access.Reads n cols[c]) (hR : ∀ r : Fin (m + 4), Access.Reads n rows[r]) :
    Access.Safe n (pairedRows cols rows T U) H2Reads := by
  unfold pairedRows
  apply Access.Safe.bind (lookup2DRows_safe _ hC hR m _); intro k1 hk1 x hx
  apply Access.Safe.bind (lookup2DRows_safe _ (fun c => Access.readsLater (hC c) hk1)
    (fun r => Access.readsLater (hR r) hk1) m _); intro k2 hk2 y hy
  apply Access.Safe.bind (pickTwo_safe _ _ _ _ (fun c => Access.readsLater (hC c) (hk1.trans hk2))
    (fun r => Access.readsLater (hR r) (hk1.trans hk2))); intro k3 hk3 u hu
  have h3 := hk1.trans (hk2.trans hk3)
  apply Access.Safe.bind (pickTwo_safe _ _ _ _ (fun c => Access.readsLater (hC c) h3)
    (fun r => Access.readsLater (hR r) h3)); intro k4 hk4 v hv
  apply Access.Safe.bind (pickTwo_safe _ _ _ _ (fun c => Access.readsLater (hC c) (h3.trans hk4))
    (fun r => Access.readsLater (hR r) (h3.trans hk4))); intro k5 hk5 z hz
  apply Access.Safe.pure; intro j hj
  have hc := fun c => Access.readsLater (hC c) (h3.trans (hk4.trans (hk5.trans hj)))
  exact ⟨Access.plus (Access.plus (Access.plus (colDot_reads _ _ hc) (Access.readsLater hx (by omega)))
      (Access.readsLater hu (by omega))) (Access.readsLater hz hj),
    Access.plus (Access.plus (Access.plus (colDot_reads _ _ hc) (Access.readsLater hy (by omega)))
      (Access.readsLater hv (by omega))) (Access.readsLater hz hj)⟩

private theorem pairedRows_eval {C m : Nat} (T U : Fin (m + 4) → Fin C → ℕ)
    (c : Fin C) (r : Fin (m + 4)) :
    let x := if r.val < m then (residual T r c : Host) else 0
    let y := if r.val < m then (residual U r c : Host) else 0
    let u := (if rowA m = r then (rowDiff (residual T (rowA m) c) (residual U (rowA m) c) : Host) else 0)
      + (if rowB m = r then (residual T (rowB m) c : Host) else 0)
    let v := (if rowB m = r then (residual U (rowB m) c : Host) else 0)
      + (if rowC m = r then (rowDiff (residual U (rowC m) c) (residual T (rowC m) c) : Host) else 0)
    let z := (if rowA m = r then (residual U (rowA m) c : Host) else 0)
      + (if rowC m = r then (residual T (rowC m) c : Host) else 0)
    (T (rowD m) c : Host) + x + u + z = T r c ∧ (U (rowD m) c : Host) + y + v + z = U r c := by
  by_cases hr : r.val < m
  · have ha : rowA m ≠ r := by intro h; have := congrArg Fin.val h; simp at this; omega
    have hb : rowB m ≠ r := by intro h; have := congrArg Fin.val h; simp at this; omega
    have hc : rowC m ≠ r := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [hr, ha, hb, hc, ↓reduceIte, residual, rowDiff_cast]
    constructor <;> ring
  · have cases : r = rowA m ∨ r = rowB m ∨ r = rowC m ∨ r = rowD m := by
      simp only [Fin.ext_iff, rowA, rowB, rowC, rowD]; omega
    rcases cases with rfl | rfl | rfl | rfl <;>
      simp only [hr, ↓reduceIte, residual, rowDiff_cast, rowA, rowB, rowC, rowD, Fin.mk.injEq,
        show m ≠ m + 1 by omega, show m + 1 ≠ m by omega, show m ≠ m + 2 by omega,
        show m + 2 ≠ m by omega, show m + 1 ≠ m + 2 by omega, show m + 2 ≠ m + 1 by omega,
        show m ≠ m + 3 by omega, show m + 1 ≠ m + 3 by omega, show m + 2 ≠ m + 3 by omega] <;>
      constructor <;> ring

private theorem pairedRows_sound (env : Environment Host) {C m : Nat}
    (cols : Vector Wire C) (rows : Vector Wire (m + 4)) (T U : Fin (m + 4) → Fin C → ℕ)
    (c : Fin C) (r : Fin (m + 4)) (hC : OneHot env cols c) (hR : OneHot env rows r) :
    soundJudge env (pairedRows cols rows T U) (fun p =>
      p.1.eval env = T r c ∧ p.2.eval env = U r c) := by
  unfold pairedRows
  apply soundJudge.bind (lookup2DRows_sound env cols rows _ c r hC hR m _); intro x hx
  apply soundJudge.bind (lookup2DRows_sound env cols rows _ c r hC hR m _); intro y hy
  apply soundJudge.bind (pickTwo_sound env cols rows (rowA m) (rowB m) _ _ c r
    (by simp [rowA, rowB]) hC hR); intro u hu
  apply soundJudge.bind (pickTwo_sound env cols rows (rowB m) (rowC m) _ _ c r
    (by simp [rowB, rowC]) hC hR); intro v hv
  apply soundJudge.bind (pickTwo_sound env cols rows (rowA m) (rowC m) _ _ c r
    (by simp [rowA, rowC]) hC hR); intro z hz
  apply soundJudge.pure
  simp only [Expression.eval, colDot_eval _ _ hC, hx, hy, hu, hv, hz]
  exact pairedRows_eval T U c r

private theorem pairedRows_complete (env : ProverEnvironment Host) {C m : Nat}
    (cols : Vector Wire C) (rows : Vector Wire (m + 4)) (T U : Fin (m + 4) → Fin C → ℕ)
    (c : Fin C) (r : Fin (m + 4)) (hC : OneHot env.toEnvironment cols c) (hR : OneHot env.toEnvironment rows r) :
    completeJudge env (pairedRows cols rows T U) (fun p =>
      p.1.eval env.toEnvironment = T r c ∧ p.2.eval env.toEnvironment = U r c) := by
  unfold pairedRows
  apply completeJudge.bind (lookup2DRows_complete env cols rows _ c r hC hR m _); intro x hx
  apply completeJudge.bind (lookup2DRows_complete env cols rows _ c r hC hR m _); intro y hy
  apply completeJudge.bind (pickTwo_complete env cols rows (rowA m) (rowB m) _ _ c r
    (by simp [rowA, rowB]) hC hR); intro u hu
  apply completeJudge.bind (pickTwo_complete env cols rows (rowB m) (rowC m) _ _ c r
    (by simp [rowB, rowC]) hC hR); intro v hv
  apply completeJudge.bind (pickTwo_complete env cols rows (rowA m) (rowC m) _ _ c r
    (by simp [rowA, rowC]) hC hR); intro z hz
  apply completeJudge.pure
  simp only [Expression.eval, colDot_eval _ _ hC, hx, hy, hu, hv, hz]
  exact pairedRows_eval T U c r

/-! Factored rows. Let the low two bits select one of four rows, and the
remaining bits select an inner row. We need only the two separate one-hot
vectors. To avoid their outer product, compute four pairs of functions of
the inner index and the column, then finish with three products involving
the four low-bit indicators. -/

abbrev RowParts (m : ℕ) := Vector Wire 4 × Vector Wire (m + 4)

def joinRow {m : ℕ} (i : Fin 4) (j : Fin (m + 4)) : Fin ((m + 4) * 4) :=
  ⟨j.val * 4 + i.val, by omega⟩

def RowAffine {m : ℕ} (v : RowParts m) : Prop :=
  (∀ i : Fin 4, Affine v.1[i]) ∧ (∀ j : Fin (m + 4), Affine v.2[j])

def RowReads {m : ℕ} (n : ℕ) (v : RowParts m) : Prop :=
  (∀ i : Fin 4, Access.Reads n v.1[i]) ∧ (∀ j : Fin (m + 4), Access.Reads n v.2[j])

theorem RowReads.later {m n k : ℕ} {v : RowParts m} (hv : RowReads n v)
    (hn : n ≤ k) : RowReads k v :=
  ⟨fun i => Access.readsLater (hv.1 i) hn, fun j => Access.readsLater (hv.2 j) hn⟩

def RowHot (env : Environment Host) {m : ℕ} (v : RowParts m) (r : Fin ((m + 4) * 4)) : Prop :=
  ∃ i : Fin 4, ∃ j : Fin (m + 4), r = joinRow i j ∧ OneHot env v.1 i ∧ OneHot env v.2 j

private structure Blend where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  x : ℕ
  y : ℕ

private def blend (T U : Fin 4 → ℕ) : Blend :=
  let a := rowDiff (rowDiff (T 0) (T 3)) (rowDiff (U 0) (U 3))
  let b := rowDiff (T 1) (T 3)
  let c := rowDiff (U 1) (U 3)
  let d := rowDiff (rowDiff (U 2) (U 3)) (rowDiff (T 2) (T 3))
  let e := rowDiff (U 0) (U 3)
  let f := rowDiff (T 2) (T 3)
  ⟨a, b, c, d, e, f, rowDiff (T 3) (a * b + e * f), rowDiff (U 3) (c * d + e * f)⟩

private theorem blend_eval (T U : Fin 4 → ℕ) (i : Fin 4) :
    let s := blend T U
    let r := fun j : Fin 4 => if j = i then (1 : Host) else 0
    let p := (r 0 + s.b) * (r 1 + s.a)
    let qv := (r 1 + s.d) * (r 2 + s.c)
    let z := (r 0 + s.f) * (r 2 + s.e)
    (s.x : Host) + p + z = T i ∧ (s.y : Host) + qv + z = U i := by
  fin_cases i <;> simp [blend, rowDiff_cast] <;> constructor <;> ring

private def plane {C m : ℕ} (T U : Fin ((m + 4) * 4) → Fin C → ℕ)
    (j : Fin (m + 4)) (c : Fin C) : Blend :=
  blend (fun i => T (joinRow i j) c) (fun i => U (joinRow i j) c)

private def nestedRows {C m : ℕ} (cols : Vector Wire C) (rows : RowParts m)
    (T U : Fin ((m + 4) * 4) → Fin C → ℕ) : Circuit Host H2 := do
  let ab ← pairedRows cols rows.2 (fun j c => (plane T U j c).a) (fun j c => (plane T U j c).b)
  let cd ← pairedRows cols rows.2 (fun j c => (plane T U j c).c) (fun j c => (plane T U j c).d)
  let ef ← pairedRows cols rows.2 (fun j c => (plane T U j c).e) (fun j c => (plane T U j c).f)
  let xy ← pairedRows cols rows.2 (fun j c => (plane T U j c).x) (fun j c => (plane T U j c).y)
  let p ← mulWire (rows.1[(0 : Fin 4)] + ab.2) (rows.1[(1 : Fin 4)] + ab.1)
  let qv ← mulWire (rows.1[(1 : Fin 4)] + cd.2) (rows.1[(2 : Fin 4)] + cd.1)
  let z ← mulWire (rows.1[(0 : Fin 4)] + ef.2) (rows.1[(2 : Fin 4)] + ef.1)
  return (xy.1 + p + z, xy.2 + qv + z)

private def nestedCost (m : ℕ) :=
  pairCost m + (pairCost m + (pairCost m + (pairCost m + (1 + (1 + (1 + 0))))))

private instance nestedRowsCost {C m : ℕ} (cols : Vector Wire C) (rows : RowParts m)
    (T U : Fin ((m + 4) * 4) → Fin C → ℕ) :
    Cost.HasCost (nestedRows cols rows T U) ⟨nestedCost m, nestedCost m⟩ := by
  unfold nestedRows
  exact ⟨CostIs.bind (pairedRowsCost _ _ _ _).count fun _ =>
    CostIs.bind (pairedRowsCost _ _ _ _).count fun _ =>
      CostIs.bind (pairedRowsCost _ _ _ _).count fun _ =>
        CostIs.bind (pairedRowsCost _ _ _ _).count fun _ =>
          CostIs.bind (mulWireCost _ _).count fun _ =>
            CostIs.bind (mulWireCost _ _).count fun _ =>
              CostIs.bind (mulWireCost _ _).count fun _ => CostIs.pure _⟩

private instance nestedRowsMeta {C m : ℕ} (cols : Vector Wire C) (rows : RowParts m)
    (T U : Fin ((m + 4) * 4) → Fin C → ℕ) :
    Metadata.Facts (nestedRows cols rows T U) := by
  unfold nestedRows; infer_instance

private theorem nestedRows_checked {aff : Prop} {C m : ℕ} (cols : Vector Wire C) (rows : RowParts m)
    (T U : Fin ((m + 4) * 4) → Fin C → ℕ)
    (hC : aff → ∀ c : Fin C, Affine cols[c]) (hR : aff → RowAffine rows) :
    Shape.Checked aff (nestedRows cols rows T U) H2Affine := by
  unfold nestedRows
  apply Shape.Checked.bind (pairedRows_checked cols rows.2 _ _ hC (fun h => (hR h).2)); intro ab hab
  apply Shape.Checked.bind (pairedRows_checked cols rows.2 _ _ hC (fun h => (hR h).2)); intro cd hcd
  apply Shape.Checked.bind (pairedRows_checked cols rows.2 _ _ hC (fun h => (hR h).2)); intro ef hef
  apply Shape.Checked.bind (pairedRows_checked cols rows.2 _ _ hC (fun h => (hR h).2)); intro xy hxy
  apply Shape.Checked.bind (mulWire_checked _ _ (fun h => ((hR h).1 0).add (hab h).2)
    (fun h => ((hR h).1 1).add (hab h).1)); intro p hp
  apply Shape.Checked.bind (mulWire_checked _ _ (fun h => ((hR h).1 1).add (hcd h).2)
    (fun h => ((hR h).1 2).add (hcd h).1)); intro qv hq
  apply Shape.Checked.bind (mulWire_checked _ _ (fun h => ((hR h).1 0).add (hef h).2)
    (fun h => ((hR h).1 2).add (hef h).1)); intro z hz
  exact Shape.Checked.pure _ fun h =>
    ⟨((hxy h).1.add (hp h)).add (hz h), ((hxy h).2.add (hq h)).add (hz h)⟩

private theorem nestedRows_safe {n C m : ℕ} {cols : Vector Wire C} {rows : RowParts m}
    (T U : Fin ((m + 4) * 4) → Fin C → ℕ)
    (hC : ∀ c : Fin C, Access.Reads n cols[c]) (hR : RowReads n rows) :
    Access.Safe n (nestedRows cols rows T U) H2Reads := by
  unfold nestedRows
  apply Access.Safe.bind (pairedRows_safe _ _ hC hR.2); intro k1 hk1 ab hab
  apply Access.Safe.bind (pairedRows_safe _ _ (fun c => Access.readsLater (hC c) hk1)
    (hR.later hk1).2); intro k2 hk2 cd hcd
  have h2 := hk1.trans hk2
  apply Access.Safe.bind (pairedRows_safe _ _ (fun c => Access.readsLater (hC c) h2)
    (hR.later h2).2); intro k3 hk3 ef hef
  have h3 := h2.trans hk3
  apply Access.Safe.bind (pairedRows_safe _ _ (fun c => Access.readsLater (hC c) h3)
    (hR.later h3).2); intro k4 hk4 xy hxy
  have h4 := h3.trans hk4
  apply Access.Safe.bind (mulWire_safe (Access.plus ((hR.later h4).1 0) (Access.readsLater hab.2 (by omega)))
    (Access.plus ((hR.later h4).1 1) (Access.readsLater hab.1 (by omega)))); intro k5 hk5 p hp
  have h5 := h4.trans hk5
  apply Access.Safe.bind (mulWire_safe (Access.plus ((hR.later h5).1 1) (Access.readsLater hcd.2 (by omega)))
    (Access.plus ((hR.later h5).1 2) (Access.readsLater hcd.1 (by omega)))); intro k6 hk6 qv hq
  have h6 := h5.trans hk6
  apply Access.Safe.bind (mulWire_safe (Access.plus ((hR.later h6).1 0) (Access.readsLater hef.2 (by omega)))
    (Access.plus ((hR.later h6).1 2) (Access.readsLater hef.1 (by omega)))); intro k7 hk7 z hz
  apply Access.Safe.pure; intro j hj
  exact ⟨Access.plus (Access.plus (Access.readsLater hxy.1 (by omega)) (Access.readsLater hp (by omega))) (Access.readsLater hz hj),
    Access.plus (Access.plus (Access.readsLater hxy.2 (by omega)) (Access.readsLater hq (by omega))) (Access.readsLater hz hj)⟩

private theorem nestedRows_sound (env : Environment Host) {C m : ℕ}
    (cols : Vector Wire C) (rows : RowParts m) (T U : Fin ((m + 4) * 4) → Fin C → ℕ)
    (c : Fin C) (r : Fin ((m + 4) * 4)) (hC : OneHot env cols c) (hR : RowHot env rows r) :
    soundJudge env (nestedRows cols rows T U) (fun xy => xy.1.eval env = T r c ∧ xy.2.eval env = U r c) := by
  obtain ⟨i, j, rfl, hi, hj⟩ := hR
  unfold nestedRows
  apply soundJudge.bind (pairedRows_sound env cols rows.2 _ _ c j hC hj); intro ab hab
  apply soundJudge.bind (pairedRows_sound env cols rows.2 _ _ c j hC hj); intro cd hcd
  apply soundJudge.bind (pairedRows_sound env cols rows.2 _ _ c j hC hj); intro ef hef
  apply soundJudge.bind (pairedRows_sound env cols rows.2 _ _ c j hC hj); intro xy hxy
  apply soundJudge.bind (mulWire_sound env _ _); intro p hp
  apply soundJudge.bind (mulWire_sound env _ _); intro qv hq
  apply soundJudge.bind (mulWire_sound env _ _); intro z hz
  apply soundJudge.pure
  simp only [Expression.eval, hxy.1, hxy.2, hp, hq, hz, hab.1, hab.2, hcd.1, hcd.2, hef.1, hef.2, hi 0, hi 1, hi 2]
  exact blend_eval (fun i => T (joinRow i j) c) (fun i => U (joinRow i j) c) i

private theorem nestedRows_complete (env : ProverEnvironment Host) {C m : ℕ}
    (cols : Vector Wire C) (rows : RowParts m) (T U : Fin ((m + 4) * 4) → Fin C → ℕ)
    (c : Fin C) (r : Fin ((m + 4) * 4)) (hC : OneHot env.toEnvironment cols c) (hR : RowHot env.toEnvironment rows r) :
    completeJudge env (nestedRows cols rows T U) (fun xy => xy.1.eval env.toEnvironment = T r c ∧ xy.2.eval env.toEnvironment = U r c) := by
  obtain ⟨i, j, rfl, hi, hj⟩ := hR
  unfold nestedRows
  apply completeJudge.bind (pairedRows_complete env cols rows.2 _ _ c j hC hj); intro ab hab
  apply completeJudge.bind (pairedRows_complete env cols rows.2 _ _ c j hC hj); intro cd hcd
  apply completeJudge.bind (pairedRows_complete env cols rows.2 _ _ c j hC hj); intro ef hef
  apply completeJudge.bind (pairedRows_complete env cols rows.2 _ _ c j hC hj); intro xy hxy
  apply completeJudge.bind (mulWire_complete env _ _); intro p hp
  apply completeJudge.bind (mulWire_complete env _ _); intro qv hq
  apply completeJudge.bind (mulWire_complete env _ _); intro z hz
  apply completeJudge.pure
  simp only [Expression.eval, hxy.1, hxy.2, hp, hq, hz, hab.1, hab.2, hcd.1, hcd.2, hef.1, hef.2, hi 0, hi 1, hi 2]
  exact blend_eval (fun i => T (joinRow i j) c) (fun i => U (joinRow i j) c) i

def split4 (b0 b1 b2 b3 : Wire) : Circuit Host (RowParts 0) := do
  let lo ← ind2 b0 b1
  let hi ← ind2 b2 b3
  return (lo, hi)

instance split4Cost (b0 b1 b2 b3 : Wire) : Cost.HasCost (split4 b0 b1 b2 b3) ⟨2, 2⟩ := by
  unfold split4; infer_instance

instance split4Meta (b0 b1 b2 b3 : Wire) : Metadata.Facts (split4 b0 b1 b2 b3) := by
  unfold split4; infer_instance

theorem split4_checked {aff : Prop} (b0 b1 b2 b3 : Wire)
    (h0 : aff → Affine b0) (h1 : aff → Affine b1) (h2 : aff → Affine b2) (h3 : aff → Affine b3) :
    Shape.Checked aff (split4 b0 b1 b2 b3) RowAffine := by
  unfold split4
  apply Shape.Checked.bind (ind2_checked b0 b1 h0 h1); intro lo hlo
  apply Shape.Checked.bind (ind2_checked b2 b3 h2 h3); intro hi hhi
  exact Shape.Checked.pure _ fun h => ⟨hlo h, hhi h⟩

theorem split4_safe {s : Nat} {b0 b1 b2 b3 : Wire}
    (h0 : Access.Reads s b0) (h1 : Access.Reads s b1) (h2 : Access.Reads s b2) (h3 : Access.Reads s b3) :
    Access.Safe s (split4 b0 b1 b2 b3) RowReads := by
  unfold split4
  apply Access.Safe.bind (ind2_safe h0 h1); intro k1 hk1 lo hlo
  apply Access.Safe.bind (ind2_safe (Access.readsLater h2 hk1) (Access.readsLater h3 hk1))
  intro k2 hk2 hi hhi
  exact Access.Safe.pure _ fun _ h => ⟨fun i => Access.readsLater (hlo i) (hk2.trans h),
    fun j => Access.readsLater (hhi j) h⟩

theorem split4_sound (env : Environment Host) (b0 b1 b2 b3 : Wire) (β0 β1 β2 β3 : Bool)
    (h0 : b0.eval env = if β0 then 1 else 0) (h1 : b1.eval env = if β1 then 1 else 0)
    (h2 : b2.eval env = if β2 then 1 else 0) (h3 : b3.eval env = if β3 then 1 else 0) :
    soundJudge env (split4 b0 b1 b2 b3) (fun res => RowHot env res (bits4Idx β0 β1 β2 β3)) := by
  unfold split4
  apply soundJudge.bind (ind2_sound env b0 b1 β0 β1 h0 h1); intro lo hlo
  apply soundJudge.bind (ind2_sound env b2 b3 β2 β3 h2 h3); intro hi hhi
  exact soundJudge.pure _ ⟨_, _, (bits4Idx_eq _ _ _ _).symm, hlo, hhi⟩

theorem split4_complete (env : ProverEnvironment Host) (b0 b1 b2 b3 : Wire) (β0 β1 β2 β3 : Bool)
    (h0 : b0.eval env.toEnvironment = if β0 then 1 else 0)
    (h1 : b1.eval env.toEnvironment = if β1 then 1 else 0)
    (h2 : b2.eval env.toEnvironment = if β2 then 1 else 0)
    (h3 : b3.eval env.toEnvironment = if β3 then 1 else 0) :
    completeJudge env (split4 b0 b1 b2 b3) (fun res => RowHot env.toEnvironment res (bits4Idx β0 β1 β2 β3)) := by
  unfold split4
  apply completeJudge.bind (ind2_complete env b0 b1 β0 β1 h0 h1); intro lo hlo
  apply completeJudge.bind (ind2_complete env b2 b3 β2 β3 h2 h3); intro hi hhi
  exact completeJudge.pure _ ⟨_, _, (bits4Idx_eq _ _ _ _).symm, hlo, hhi⟩

def split5 (b0 b1 b2 b3 b4 : Wire) : Circuit Host (RowParts 4) := do
  let lo ← ind2 b0 b1
  let hi ← ind3 b2 b3 b4
  return (lo, hi)

instance split5Cost (b0 b1 b2 b3 b4 : Wire) : Cost.HasCost (split5 b0 b1 b2 b3 b4) ⟨5, 5⟩ := by
  unfold split5; infer_instance

instance split5Meta (b0 b1 b2 b3 b4 : Wire) : Metadata.Facts (split5 b0 b1 b2 b3 b4) := by
  unfold split5; infer_instance

theorem split5_checked {aff : Prop} (b0 b1 b2 b3 b4 : Wire)
    (h0 : aff → Affine b0) (h1 : aff → Affine b1) (h2 : aff → Affine b2)
    (h3 : aff → Affine b3) (h4 : aff → Affine b4) :
    Shape.Checked aff (split5 b0 b1 b2 b3 b4) RowAffine := by
  unfold split5
  apply Shape.Checked.bind (ind2_checked b0 b1 h0 h1); intro lo hlo
  apply Shape.Checked.bind (ind3_checked b2 b3 b4 h2 h3 h4); intro hi hhi
  exact Shape.Checked.pure _ fun h => ⟨hlo h, hhi h⟩

theorem split5_safe {s : Nat} {b0 b1 b2 b3 b4 : Wire}
    (h0 : Access.Reads s b0) (h1 : Access.Reads s b1) (h2 : Access.Reads s b2)
    (h3 : Access.Reads s b3) (h4 : Access.Reads s b4) :
    Access.Safe s (split5 b0 b1 b2 b3 b4) RowReads := by
  unfold split5
  apply Access.Safe.bind (ind2_safe h0 h1); intro k1 hk1 lo hlo
  apply Access.Safe.bind (ind3_safe (Access.readsLater h2 hk1) (Access.readsLater h3 hk1) (Access.readsLater h4 hk1))
  intro k2 hk2 hi hhi
  exact Access.Safe.pure _ fun _ h => ⟨fun i => Access.readsLater (hlo i) (hk2.trans h),
    fun j => Access.readsLater (hhi j) h⟩

theorem split5_sound (env : Environment Host) (b0 b1 b2 b3 b4 : Wire) (β0 β1 β2 β3 β4 : Bool)
    (h0 : b0.eval env = if β0 then 1 else 0) (h1 : b1.eval env = if β1 then 1 else 0)
    (h2 : b2.eval env = if β2 then 1 else 0) (h3 : b3.eval env = if β3 then 1 else 0)
    (h4 : b4.eval env = if β4 then 1 else 0) :
    soundJudge env (split5 b0 b1 b2 b3 b4) (fun res => RowHot env res (bits5Idx β0 β1 β2 β3 β4)) := by
  unfold split5
  apply soundJudge.bind (ind2_sound env b0 b1 β0 β1 h0 h1); intro lo hlo
  apply soundJudge.bind (ind3_sound env b2 b3 b4 β2 β3 β4 h2 h3 h4); intro hi hhi
  exact soundJudge.pure _ ⟨_, _, (bits5Idx_eq _ _ _ _ _).symm, hlo, hhi⟩

theorem split5_complete (env : ProverEnvironment Host) (b0 b1 b2 b3 b4 : Wire) (β0 β1 β2 β3 β4 : Bool)
    (h0 : b0.eval env.toEnvironment = if β0 then 1 else 0)
    (h1 : b1.eval env.toEnvironment = if β1 then 1 else 0)
    (h2 : b2.eval env.toEnvironment = if β2 then 1 else 0)
    (h3 : b3.eval env.toEnvironment = if β3 then 1 else 0)
    (h4 : b4.eval env.toEnvironment = if β4 then 1 else 0) :
    completeJudge env (split5 b0 b1 b2 b3 b4) (fun res => RowHot env.toEnvironment res (bits5Idx β0 β1 β2 β3 β4)) := by
  unfold split5
  apply completeJudge.bind (ind2_complete env b0 b1 β0 β1 h0 h1); intro lo hlo
  apply completeJudge.bind (ind3_complete env b2 b3 b4 β2 β3 β4 h2 h3 h4); intro hi hhi
  exact completeJudge.pure _ ⟨_, _, (bits5Idx_eq _ _ _ _ _).symm, hlo, hhi⟩

private theorem bits6Split_eq (β0 β1 β2 β3 β4 β5 : Bool) :
    (⟨(bits4Idx β2 β3 β4 β5).val * 4 + (bits2Idx β0 β1).val, by
      have := (bits4Idx β2 β3 β4 β5).isLt; have := (bits2Idx β0 β1).isLt; omega⟩ : Fin 64) =
      bits6Idx β0 β1 β2 β3 β4 β5 := by
  apply Fin.ext; simp only [bits6Idx, bits4Idx, bits2Idx]; ring

def split6 (b0 b1 b2 b3 b4 b5 : Wire) : Circuit Host (RowParts 12) := do
  let lo ← ind2 b0 b1
  let hi ← ind4 b2 b3 b4 b5
  return (lo, hi)

instance split6Cost (b0 b1 b2 b3 b4 b5 : Wire) : Cost.HasCost (split6 b0 b1 b2 b3 b4 b5) ⟨12, 12⟩ := by
  unfold split6; infer_instance

instance split6Meta (b0 b1 b2 b3 b4 b5 : Wire) : Metadata.Facts (split6 b0 b1 b2 b3 b4 b5) := by
  unfold split6; infer_instance

theorem split6_checked {aff : Prop} (b0 b1 b2 b3 b4 b5 : Wire)
    (h0 : aff → Affine b0) (h1 : aff → Affine b1) (h2 : aff → Affine b2)
    (h3 : aff → Affine b3) (h4 : aff → Affine b4) (h5 : aff → Affine b5) :
    Shape.Checked aff (split6 b0 b1 b2 b3 b4 b5) RowAffine := by
  unfold split6
  apply Shape.Checked.bind (ind2_checked b0 b1 h0 h1); intro lo hlo
  apply Shape.Checked.bind (ind4_checked b2 b3 b4 b5 h2 h3 h4 h5); intro hi hhi
  exact Shape.Checked.pure _ fun h => ⟨hlo h, hhi h⟩

theorem split6_safe {s : Nat} {b0 b1 b2 b3 b4 b5 : Wire}
    (h0 : Access.Reads s b0) (h1 : Access.Reads s b1) (h2 : Access.Reads s b2)
    (h3 : Access.Reads s b3) (h4 : Access.Reads s b4) (h5 : Access.Reads s b5) :
    Access.Safe s (split6 b0 b1 b2 b3 b4 b5) RowReads := by
  unfold split6
  apply Access.Safe.bind (ind2_safe h0 h1); intro k1 hk1 lo hlo
  apply Access.Safe.bind (ind4_safe (Access.readsLater h2 hk1) (Access.readsLater h3 hk1) (Access.readsLater h4 hk1) (Access.readsLater h5 hk1))
  intro k2 hk2 hi hhi
  exact Access.Safe.pure _ fun _ h => ⟨fun i => Access.readsLater (hlo i) (hk2.trans h),
    fun j => Access.readsLater (hhi j) h⟩

theorem split6_sound (env : Environment Host) (b0 b1 b2 b3 b4 b5 : Wire) (β0 β1 β2 β3 β4 β5 : Bool)
    (h0 : b0.eval env = if β0 then 1 else 0) (h1 : b1.eval env = if β1 then 1 else 0)
    (h2 : b2.eval env = if β2 then 1 else 0) (h3 : b3.eval env = if β3 then 1 else 0)
    (h4 : b4.eval env = if β4 then 1 else 0) (h5 : b5.eval env = if β5 then 1 else 0) :
    soundJudge env (split6 b0 b1 b2 b3 b4 b5) (fun res => RowHot env res (bits6Idx β0 β1 β2 β3 β4 β5)) := by
  unfold split6
  apply soundJudge.bind (ind2_sound env b0 b1 β0 β1 h0 h1); intro lo hlo
  apply soundJudge.bind (ind4_sound env b2 b3 b4 b5 β2 β3 β4 β5 h2 h3 h4 h5); intro hi hhi
  exact soundJudge.pure _ ⟨_, _, (bits6Split_eq _ _ _ _ _ _).symm, hlo, hhi⟩

theorem split6_complete (env : ProverEnvironment Host) (b0 b1 b2 b3 b4 b5 : Wire) (β0 β1 β2 β3 β4 β5 : Bool)
    (h0 : b0.eval env.toEnvironment = if β0 then 1 else 0)
    (h1 : b1.eval env.toEnvironment = if β1 then 1 else 0)
    (h2 : b2.eval env.toEnvironment = if β2 then 1 else 0)
    (h3 : b3.eval env.toEnvironment = if β3 then 1 else 0)
    (h4 : b4.eval env.toEnvironment = if β4 then 1 else 0) (h5 : b5.eval env.toEnvironment = if β5 then 1 else 0) :
    completeJudge env (split6 b0 b1 b2 b3 b4 b5) (fun res => RowHot env.toEnvironment res (bits6Idx β0 β1 β2 β3 β4 β5)) := by
  unfold split6
  apply completeJudge.bind (ind2_complete env b0 b1 β0 β1 h0 h1); intro lo hlo
  apply completeJudge.bind (ind4_complete env b2 b3 b4 b5 β2 β3 β4 β5 h2 h3 h4 h5); intro hi hhi
  exact completeJudge.pure _ ⟨_, _, (bits6Split_eq _ _ _ _ _ _).symm, hlo, hhi⟩

private def lookupGridCost (m : ℕ) := nestedCost m + (nestedCost m + (nestedCost m + 0))

def lookup2DPoint {C m : Nat} (indC : Vector Wire C) (indR : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ × ℕ) : Circuit Host (Limb4 × H2) := do
  let lo ← nestedRows indC indR (fun r c => montToLimbs (T r c) ⟨0, by decide⟩)
    (fun r c => montToLimbs (T r c) ⟨1, by decide⟩)
  let hi ← nestedRows indC indR (fun r c => montToLimbs (T r c) ⟨2, by decide⟩)
    (fun r c => montToLimbs (T r c) ⟨3, by decide⟩)
  let y ← nestedRows indC indR (fun r c => montToLimbs (T r c) ⟨4, by decide⟩)
    (fun r c => montToLimbs (T r c) ⟨5, by decide⟩)
  return ((lo.1, lo.2, hi.1, hi.2), y)

instance lookup2DPointCost {C m : Nat} (indC : Vector Wire C) (indR : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ × ℕ) :
    Cost.HasCost (lookup2DPoint indC indR T) ⟨lookupGridCost m, lookupGridCost m⟩ := by
  unfold lookup2DPoint
  exact ⟨CostIs.bind (nestedRowsCost _ _ _ _).count fun _ =>
    CostIs.bind (nestedRowsCost _ _ _ _).count fun _ =>
      CostIs.bind (nestedRowsCost _ _ _ _).count fun _ => CostIs.pure _⟩

instance lookup2DPointMeta {C m : Nat} (indC : Vector Wire C) (indR : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ × ℕ) :
    Metadata.Facts (lookup2DPoint indC indR T) := by
  unfold lookup2DPoint; infer_instance

theorem lookup2DPoint_checked {aff : Prop} {C m : Nat} (indC : Vector Wire C) (indR : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ × ℕ)
    (hC : aff → ∀ c : Fin C, Affine indC[c]) (hR : aff → RowAffine indR) :
    Shape.Checked aff (lookup2DPoint indC indR T) (fun res => Limb4Affine res.1 ∧ H2Affine res.2) := by
  unfold lookup2DPoint
  apply Shape.Checked.bind (nestedRows_checked indC indR _ _ hC hR); intro lo hlo
  apply Shape.Checked.bind (nestedRows_checked indC indR _ _ hC hR); intro hi hhi
  apply Shape.Checked.bind (nestedRows_checked indC indR _ _ hC hR); intro y hy
  exact Shape.Checked.pure _ fun h => ⟨⟨(hlo h).1, (hlo h).2, hhi h⟩, hy h⟩

theorem lookup2DPoint_safe {n C m : Nat} {indC : Vector Wire C} {indR : RowParts m}
    (T : Fin ((m + 4) * 4) → Fin C → ℕ × ℕ)
    (hC : ∀ c : Fin C, Access.Reads n indC[c]) (hR : RowReads n indR) :
    Access.Safe n (lookup2DPoint indC indR T) (fun k res => Limb4Reads k res.1 ∧ H2Reads k res.2) := by
  unfold lookup2DPoint
  apply Access.Safe.bind (nestedRows_safe _ _ hC hR); intro k1 hk1 lo hlo
  apply Access.Safe.bind (nestedRows_safe _ _ (fun c => Access.readsLater (hC c) hk1)
    (hR.later hk1)); intro k2 hk2 hi hhi
  apply Access.Safe.bind (nestedRows_safe _ _ (fun c => Access.readsLater (hC c) (hk1.trans hk2))
    (hR.later (hk1.trans hk2))); intro k3 hk3 y hy
  exact Access.Safe.pure _ fun _ hm =>
    ⟨⟨Access.readsLater hlo.1 (hk2.trans (hk3.trans hm)), Access.readsLater hlo.2 (hk2.trans (hk3.trans hm)),
      H2Reads_later hhi (hk3.trans hm)⟩, H2Reads_later hy hm⟩


private theorem montToLimbs_at {env : Environment Host} {u0 u1 u2 u3 v0 v1 : Wire} {p : ℕ × ℕ}
    (hp1 : p.1 < q) (hp2 : p.2 < q)
    (hu0 : u0.eval env = (montToLimbs p ⟨0, by decide⟩ : Host))
    (hu1 : u1.eval env = (montToLimbs p ⟨1, by decide⟩ : Host))
    (hu2 : u2.eval env = (montToLimbs p ⟨2, by decide⟩ : Host))
    (hu3 : u3.eval env = (montToLimbs p ⟨3, by decide⟩ : Host))
    (hv0 : v0.eval env = (montToLimbs p ⟨4, by decide⟩ : Host))
    (hv1 : v1.eval env = (montToLimbs p ⟨5, by decide⟩ : Host)) :
    Limb4At env (u0, u1, u2, u3) p.1 ∧ H2AtSigned env (v0, v1) (p.2 : ℤ) := by
  have hq254 : q < 2 ^ 254 := by decide
  have h66p : 2 ^ 66 < scalarPrime := by decide
  have h56p : 2 ^ 56 < scalarPrime := by decide
  have hl0 : p.1 % 2 ^ 66 < 2 ^ 66 := Nat.mod_lt _ (by decide)
  have hl1 : (p.1 / 2 ^ 66) % 2 ^ 66 < 2 ^ 66 := Nat.mod_lt _ (by decide)
  have hl2 : (p.1 / 2 ^ 132) % 2 ^ 66 < 2 ^ 66 := Nat.mod_lt _ (by decide)
  have hl3 : p.1 / 2 ^ 198 < 2 ^ 56 := by omega
  have hv0_lt : p.2 % 2 ^ 132 < 2 ^ 132 := Nat.mod_lt _ (by decide)
  have hv1_lt : p.2 / 2 ^ 132 < 2 ^ 122 := by omega
  have hval0 : (u0.eval env).val = p.1 % 2 ^ 66 := by
    rw [hu0]; simp only [montToLimbs]; exact ZMod.val_natCast_of_lt (lt_trans hl0 h66p)
  have hval1 : (u1.eval env).val = (p.1 / 2 ^ 66) % 2 ^ 66 := by
    rw [hu1]; simp only [montToLimbs]; exact ZMod.val_natCast_of_lt (lt_trans hl1 h66p)
  have hval2 : (u2.eval env).val = (p.1 / 2 ^ 132) % 2 ^ 66 := by
    rw [hu2]; simp only [montToLimbs]; exact ZMod.val_natCast_of_lt (lt_trans hl2 h66p)
  have hval3 : (u3.eval env).val = p.1 / 2 ^ 198 := by
    rw [hu3]; simp only [montToLimbs]; exact ZMod.val_natCast_of_lt (lt_trans hl3 h56p)
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hval0]; exact hl0
    · rw [hval1]; exact hl1
    · rw [hval2]; exact hl2
    · rw [hval3]; exact hl3
    · rw [hval0, hval1, hval2, hval3]; omega
  · refine ⟨(p.2 % 2 ^ 132 : ℤ), (p.2 / 2 ^ 132 : ℤ), ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hv0_lt
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hv1_lt
    · exact_mod_cast (by omega : p.2 % 2 ^ 132 + 2 ^ 132 * (p.2 / 2 ^ 132) = p.2)
    · rw [hv0]; simp only [montToLimbs]; norm_cast
    · rw [hv1]; simp only [montToLimbs]; norm_cast

theorem lookup2DPoint_sound (env : Environment Host) {C m : Nat} (indC : Vector Wire C) (indR : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ × ℕ) (c0 : Fin C) (r0 : Fin ((m + 4) * 4))
    (hC : OneHot env indC c0) (hR : RowHot env indR r0)
    (h1 : (T r0 c0).1 < q) (h2 : (T r0 c0).2 < q) :
    soundJudge env (lookup2DPoint indC indR T) (fun res =>
      Limb4At env res.1 (T r0 c0).1 ∧ H2AtSigned env res.2 ((T r0 c0).2 : ℤ)) := by
  unfold lookup2DPoint
  apply soundJudge.bind (nestedRows_sound env indC indR _ _ c0 r0 hC hR); intro lo hlo
  apply soundJudge.bind (nestedRows_sound env indC indR _ _ c0 r0 hC hR); intro hi hhi
  apply soundJudge.bind (nestedRows_sound env indC indR _ _ c0 r0 hC hR); intro y hy
  exact soundJudge.pure _ (montToLimbs_at h1 h2 hlo.1 hlo.2 hhi.1 hhi.2 hy.1 hy.2)

theorem lookup2DPoint_complete (env : ProverEnvironment Host) {C m : Nat} (indC : Vector Wire C) (indR : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ × ℕ) (c0 : Fin C) (r0 : Fin ((m + 4) * 4))
    (hC : OneHot env.toEnvironment indC c0) (hR : RowHot env.toEnvironment indR r0)
    (h1 : (T r0 c0).1 < q) (h2 : (T r0 c0).2 < q) :
    completeJudge env (lookup2DPoint indC indR T) (fun res =>
      Limb4At env.toEnvironment res.1 (T r0 c0).1 ∧ H2AtSigned env.toEnvironment res.2 ((T r0 c0).2 : ℤ)) := by
  unfold lookup2DPoint
  apply completeJudge.bind (nestedRows_complete env indC indR _ _ c0 r0 hC hR); intro lo hlo
  apply completeJudge.bind (nestedRows_complete env indC indR _ _ c0 r0 hC hR); intro hi hhi
  apply completeJudge.bind (nestedRows_complete env indC indR _ _ c0 r0 hC hR); intro y hy
  exact completeJudge.pure _ (montToLimbs_at h1 h2 hlo.1 hlo.2 hhi.1 hhi.2 hy.1 hy.2)


theorem lookup2DPoint_exact_sound (env : Environment Host) {C m : Nat} (indC : Vector Wire C) (indR : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ × ℕ) (c0 : Fin C) (r0 : Fin ((m + 4) * 4))
    (hC : OneHot env indC c0) (hR : RowHot env indR r0)
    (h1 : (T r0 c0).1 < q) (h2 : (T r0 c0).2 < q) :
    soundJudge env (lookup2DPoint indC indR T) (fun res =>
      Limb4At env res.1 (T r0 c0).1 ∧ H2AtSigned env res.2 ((T r0 c0).2 : ℤ) ∧
      res.2.1.eval env = (((T r0 c0).2 % 2^132 : ℕ) : Host) ∧
      res.2.2.eval env = (((T r0 c0).2 / 2^132 : ℕ) : Host)) := by
  unfold lookup2DPoint
  apply soundJudge.bind (nestedRows_sound env indC indR _ _ c0 r0 hC hR); intro lo hlo
  apply soundJudge.bind (nestedRows_sound env indC indR _ _ c0 r0 hC hR); intro hi hhi
  apply soundJudge.bind (nestedRows_sound env indC indR _ _ c0 r0 hC hR); intro y hy
  exact soundJudge.pure _ ⟨(montToLimbs_at h1 h2 hlo.1 hlo.2 hhi.1 hhi.2 hy.1 hy.2).1,(montToLimbs_at h1 h2 hlo.1 hlo.2 hhi.1 hhi.2 hy.1 hy.2).2,hy.1,hy.2⟩

theorem lookup2DPoint_exact_complete (env : ProverEnvironment Host) {C m : Nat} (indC : Vector Wire C) (indR : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ × ℕ) (c0 : Fin C) (r0 : Fin ((m + 4) * 4))
    (hC : OneHot env.toEnvironment indC c0) (hR : RowHot env.toEnvironment indR r0)
    (h1 : (T r0 c0).1 < q) (h2 : (T r0 c0).2 < q) :
    completeJudge env (lookup2DPoint indC indR T) (fun res =>
      Limb4At env.toEnvironment res.1 (T r0 c0).1 ∧ H2AtSigned env.toEnvironment res.2 ((T r0 c0).2 : ℤ) ∧
      res.2.1.eval env.toEnvironment = (((T r0 c0).2 % 2^132 : ℕ) : Host) ∧
      res.2.2.eval env.toEnvironment = (((T r0 c0).2 / 2^132 : ℕ) : Host)) := by
  unfold lookup2DPoint
  apply completeJudge.bind (nestedRows_complete env indC indR _ _ c0 r0 hC hR); intro lo hlo
  apply completeJudge.bind (nestedRows_complete env indC indR _ _ c0 r0 hC hR); intro hi hhi
  apply completeJudge.bind (nestedRows_complete env indC indR _ _ c0 r0 hC hR); intro y hy
  exact completeJudge.pure _ ⟨(montToLimbs_at h1 h2 hlo.1 hlo.2 hhi.1 hhi.2 hy.1 hy.2).1,(montToLimbs_at h1 h2 hlo.1 hlo.2 hhi.1 hhi.2 hy.1 hy.2).2,hy.1,hy.2⟩


/-! Only the final row needs the two additional high halves of the ordinate chunks. -/
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding

private def expandFour (y d : H2) : (Fin 4 → Wire) :=
  ![y.1 - constWire (2^66) * d.1, d.1, y.2 - constWire (2^66) * d.2, d.2]

private theorem expandFour_affine {y d : H2} (hy : H2Affine y) (hd : H2Affine d) :
    ∀ i, Affine (expandFour y d i) := by
  intro i; fin_cases i
  · exact hy.1.sub (hd.1.fconst_mul _)
  · exact hd.1
  · exact hy.2.sub (hd.2.fconst_mul _)
  · exact hd.2

private theorem expandFour_reads {n : ℕ} {y d : H2} (hy : H2Reads n y) (hd : H2Reads n d) :
    ∀ i, Access.Reads n (expandFour y d i) := by
  intro i; fin_cases i
  · exact Access.minus hy.1 (Access.times (Access.constReads _ _) hd.1)
  · exact hd.1
  · exact Access.minus hy.2 (Access.times (Access.constReads _ _) hd.2)
  · exact hd.2

private theorem expandFour_at {env : Environment Host} {s lo hi a b : Wire} {y d : H2}
    {σ : Bool} {v : ℕ} (hv : v < q) (hs : s.eval env = if σ then 1 else 0)
    (hy1 : y.1.eval env = ((v % 2^132 : ℕ) : Host))
    (hy2 : y.2.eval env = ((v / 2^132 : ℕ) : Host))
    (hd1 : d.1.eval env = ((v / 2^66 % 2^66 : ℕ) : Host))
    (hd2 : d.2.eval env = ((v / 2^198 : ℕ) : Host))
    (hlo : lo.eval env = (constWire 2 * s - constWire 1).eval env * y.1.eval env)
    (hhi : hi.eval env = (constWire 2 * s - constWire 1).eval env * y.2.eval env)
    (ha : a.eval env = (constWire 2 * s - constWire 1).eval env * d.1.eval env)
    (hb : b.eval env = (constWire 2 * s - constWire 1).eval env * d.2.eval env) :
    Parts env (expandFour (lo,hi) (a,b)) 66 ((if σ then (v:ℤ) else -(v:ℤ) : ℤ) : Fq) := by
  let g : ℤ := if σ then 1 else -1
  let f : Fin 4 → ℤ := ![g * ↑(v%2^66 : ℕ),g * ↑(v/2^66%2^66 : ℕ),g * ↑(v/2^132%2^66 : ℕ),g * ↑(v/2^198 : ℕ)]
  have e0 : ((v % 2^132 : ℕ) : Host) = ↑(v%2^66 : ℕ) + 2^66 * ↑(v/2^66%2^66 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun t : ℕ => (t : Host)) (show v%2^132 = v%2^66 + 2^66 * (v/2^66%2^66) by omega)
  have e1 : ((v / 2^132 : ℕ) : Host) = ↑(v/2^132%2^66 : ℕ) + 2^66 * ↑(v/2^198 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun t : ℕ => (t : Host)) (show v/2^132 = v/2^132%2^66 + 2^66 * (v/2^198) by omega)
  have eg : (constWire 2 * s - constWire 1).eval env = (g : Host) := by
    cases σ <;> simp [constWire, circuit_norm, hs, g] <;> ring
  rw [eg,hy1,e0] at hlo
  rw [eg,hy2,e1] at hhi
  rw [eg,hd1] at ha
  rw [eg,hd2] at hb
  refine ⟨f,?_,?_,?_⟩
  · intro i
    fin_cases i
    · change (lo - constWire (2^66) * a).eval env = ((g * ↑(v%2^66 : ℕ) : ℤ) : Host)
      simp only [circuit_norm, constWire, hlo, ha, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
      ring
    · change a.eval env = ((g * ↑(v/2^66%2^66 : ℕ) : ℤ) : Host)
      rw [ha,Int.cast_mul,Int.cast_natCast]
    · change (hi - constWire (2^66) * b).eval env = ((g * ↑(v/2^132%2^66 : ℕ) : ℤ) : Host)
      simp only [circuit_norm, constWire, hhi, hb, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
      ring
    · change b.eval env = ((g * ↑(v/2^198 : ℕ) : ℤ) : Host)
      rw [hb,Int.cast_mul,Int.cast_natCast]
  · have hv' : v < 2^254 := lt_trans hv (by decide)
    have digit (d : ℕ) (hd : d < 2^66) : |g * (d:ℤ)| < 2^66 := by
      rw [abs_mul, show |g| = 1 by cases σ <;> simp [g], one_mul, Int.abs_natCast]
      omega
    intro i
    fin_cases i
    · exact digit (v % 2^66) (by omega)
    · exact digit (v / 2^66 % 2^66) (by omega)
    · exact digit (v / 2^132 % 2^66) (by omega)
    · exact digit (v / 2^198) (by omega)
  · have h : ∑ i, (2 ^ (66 * i.val) : ℤ) * f i = (if σ then (v:ℤ) else -(v:ℤ)) := by
      cases σ <;> norm_num [Fin.sum_univ_succ, f, g] <;> omega
    rw [h]

def signRich (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) (y : H2) : Circuit Host (H2 × (Fin 4 → Wire)) := do
  let yQ ← signH2 s y
  if last then
    let d ← nestedRows indC indR (fun r c => (T r c).2 / 2^66 % 2^66) (fun r c => (T r c).2 / 2^198)
    let z ← signH2 s d
    return (yQ, expandFour yQ z)
  else return (yQ,fun _ => constWire 0)

instance signRichCost (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) (y : H2) :
    Cost.HasCost (signRich last s indC indR T y) ⟨if last then 35 else 2,if last then 35 else 2⟩ := by
  cases last <;> simp only [signRich, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

instance signRichMeta (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) (y : H2) :
    Metadata.Facts (signRich last s indC indR T y) := by
  cases last <;> simp only [signRich, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem signRich_checked {aff : Prop} (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) (y : H2) (hs : aff → Affine s)
    (hC : aff → ∀ c : Fin 64, Affine indC[c]) (hR : aff → RowAffine indR) (hy : aff → H2Affine y) :
    Shape.Checked aff (signRich last s indC indR T y)
      (fun yz => H2Affine yz.1 ∧ ∀ i, Affine (yz.2 i)) := by
  unfold signRich
  apply Shape.Checked.bind (signH2_checked _ _ hs hy); intro yQ hq
  split
  · apply Shape.Checked.bind (nestedRows_checked indC indR _ _ hC hR); intro d hd
    apply Shape.Checked.bind (signH2_checked _ _ hs hd); intro z hz
    exact Shape.Checked.pure _ fun h => ⟨hq h,expandFour_affine (hq h) (hz h)⟩
  · exact Shape.Checked.pure _ fun h => ⟨hq h,fun _ => Affine.const _⟩

theorem signRich_safe {n : ℕ} (last : Bool) {s : Wire} {indC : Vector Wire 64} {indR : RowParts 4}
    (T : Fin 32 → Fin 64 → ℕ × ℕ) {y : H2} (hs : Access.Reads n s)
    (hC : ∀ c : Fin 64, Access.Reads n indC[c]) (hR : RowReads n indR) (hy : H2Reads n y) :
    Access.Safe n (signRich last s indC indR T y)
      (fun k yz => H2Reads k yz.1 ∧ ∀ i, Access.Reads k (yz.2 i)) := by
  unfold signRich
  apply Access.Safe.bind (signH2_safe hs hy); intro k1 hk1 yQ hq
  split
  · apply Access.Safe.bind (nestedRows_safe _ _ (fun c => Access.readsLater (hC c) hk1) (hR.later hk1))
    intro k2 hk2 d hd
    apply Access.Safe.bind (signH2_safe (Access.readsLater hs (hk1.trans hk2)) hd)
    intro k3 hk3 z hz
    apply Access.Safe.pure
    intro k hk
    have hq' := H2Reads_later hq (hk2.trans (hk3.trans hk))
    exact ⟨hq',expandFour_reads hq' (H2Reads_later hz hk)⟩
  · exact Access.Safe.pure _ fun k hk => ⟨H2Reads_later hq hk,fun _ => Access.constReads _ _⟩

private theorem signedWires_sound (env : Environment Host) (s : Wire) (y : H2) :
    soundJudge env (signH2 s y) (fun z =>
      z.1.eval env = (constWire 2 * s - constWire 1).eval env * y.1.eval env ∧
      z.2.eval env = (constWire 2 * s - constWire 1).eval env * y.2.eval env) := by
  unfold signH2
  apply soundJudge.bind (mulWire_sound env _ y.1); intro lo hlo
  apply soundJudge.bind (mulWire_sound env _ y.2); intro hi hhi
  exact soundJudge.pure _ ⟨hlo,hhi⟩

theorem signRich_sound (env : Environment Host) (last : Bool) (s : Wire) (indC : Vector Wire 64)
    (indR : RowParts 4) (T : Fin 32 → Fin 64 → ℕ × ℕ) (y : H2) (σ : Bool)
    (c : Fin 64) (r : Fin 32) (hC : OneHot env indC c) (hR : RowHot env indR r)
    (hv : (T r c).2 < q) (hs : s.eval env = if σ then 1 else 0)
    (hy : H2AtSigned env y ((T r c).2 : ℤ))
    (hy1 : y.1.eval env = (((T r c).2 % 2^132 : ℕ) : Host))
    (hy2 : y.2.eval env = (((T r c).2 / 2^132 : ℕ) : Host)) :
    soundJudge env (signRich last s indC indR T y) (fun yz =>
      H2AtSigned env yz.1 (if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ)) ∧
      (last = true → Parts env yz.2 66 ((if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ) : ℤ) : Fq))) := by
  unfold signRich
  apply soundJudge.bind (signedWires_sound env _ y)
  rintro ⟨lo,hi⟩ ⟨hlo,hhi⟩
  have hq := signH2_at hs hy hlo hhi
  split
  · apply soundJudge.bind (nestedRows_sound env indC indR _ _ c r hC hR); intro d hd
    apply soundJudge.bind (signedWires_sound env _ d)
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact soundJudge.pure _ ⟨hq,fun _ => expandFour_at hv hs hy1 hy2 hd.1 hd.2 hlo hhi ha hb⟩
  · exact soundJudge.pure _ ⟨hq,by simp_all⟩

private theorem signedWires_complete (env : ProverEnvironment Host) (s : Wire) (y : H2) :
    completeJudge env (signH2 s y) (fun z =>
      z.1.eval env.toEnvironment = (constWire 2 * s - constWire 1).eval env.toEnvironment * y.1.eval env.toEnvironment ∧
      z.2.eval env.toEnvironment = (constWire 2 * s - constWire 1).eval env.toEnvironment * y.2.eval env.toEnvironment) := by
  unfold signH2
  apply completeJudge.bind (mulWire_complete env _ y.1); intro lo hlo
  apply completeJudge.bind (mulWire_complete env _ y.2); intro hi hhi
  exact completeJudge.pure _ ⟨hlo,hhi⟩

theorem signRich_complete (env : ProverEnvironment Host) (last : Bool) (s : Wire) (indC : Vector Wire 64)
    (indR : RowParts 4) (T : Fin 32 → Fin 64 → ℕ × ℕ) (y : H2) (σ : Bool)
    (c : Fin 64) (r : Fin 32) (hC : OneHot env.toEnvironment indC c) (hR : RowHot env.toEnvironment indR r)
    (hv : (T r c).2 < q) (hs : s.eval env.toEnvironment = if σ then 1 else 0)
    (hy : H2AtSigned env.toEnvironment y ((T r c).2 : ℤ))
    (hy1 : y.1.eval env.toEnvironment = (((T r c).2 % 2^132 : ℕ) : Host))
    (hy2 : y.2.eval env.toEnvironment = (((T r c).2 / 2^132 : ℕ) : Host)) :
    completeJudge env (signRich last s indC indR T y) (fun yz =>
      H2AtSigned env.toEnvironment yz.1 (if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ)) ∧
      (last = true → Parts env.toEnvironment yz.2 66 ((if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ) : ℤ) : Fq))) := by
  unfold signRich
  apply completeJudge.bind (signedWires_complete env _ y)
  rintro ⟨lo,hi⟩ ⟨hlo,hhi⟩
  have hq := signH2_at hs hy hlo hhi
  split
  · apply completeJudge.bind (nestedRows_complete env indC indR _ _ c r hC hR); intro d hd
    apply completeJudge.bind (signedWires_complete env _ d)
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact completeJudge.pure _ ⟨hq,fun _ => expandFour_at hv hs hy1 hy2 hd.1 hd.2 hlo hhi ha hb⟩
  · exact completeJudge.pure _ ⟨hq,by simp_all⟩

/-! ### 4. Signed-Odd `254 = 11 + 19×12 + 15` Algebraic Decomposition -/

def zsmulG (z : ℤ) : Point :=
  if 0 ≤ z then smul z.toNat G_half else edNeg (smul (-z).toNat G_half)

theorem zsmulG_inSubgroup (z : ℤ) : InSubgroupG (zsmulG z) := by
  unfold zsmulG
  split_ifs
  · exact smul_G_half_inSubgroup _
  · have h := smul_G_half_inSubgroup (-z).toNat
    refine ⟨edNeg_onCurve h.1, ?_⟩
    have hneg : Specs.BabyJubJub.add (smul l_order (smul (-z).toNat G_half)) (smul l_order (edNeg (smul (-z).toNat G_half))) = Specs.BabyJubJub.zero := by
      rw [← smul_add_point h.1 (edNeg_onCurve h.1), add_edNeg h.1]
      induction l_order with | zero => rfl | succ k ih => simp [smul, ih, GroupLaw.add_zero]
    rw [h.2, GroupLaw.zero_add] at hneg
    exact hneg

private theorem smul_add_edNeg_cancel {P : Point} (hP : OnCurve P) (a b : ℕ) :
    Specs.BabyJubJub.add (smul (a + b) P) (edNeg (smul b P)) = smul a P := by
  rw [smul_add hP a b, add_assoc (smul_onCurve hP a) (smul_onCurve hP b) (edNeg_onCurve (smul_onCurve hP b)),
      add_edNeg (smul_onCurve hP b), GroupLaw.add_zero]

private theorem edNeg_add_edNeg {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) :
    Specs.BabyJubJub.add (edNeg P) (edNeg Q) = edNeg (Specs.BabyJubJub.add P Q) := by
  have h1 : Specs.BabyJubJub.add (Specs.BabyJubJub.add P Q) (Specs.BabyJubJub.add (edNeg P) (edNeg Q)) = Specs.BabyJubJub.zero := by
    rw [add_assoc hP hQ (add_onCurve (edNeg_onCurve hP) (edNeg_onCurve hQ)),
        ← add_assoc hQ (edNeg_onCurve hP) (edNeg_onCurve hQ),
        GroupLaw.add_comm Q (edNeg P),
        add_assoc (edNeg_onCurve hP) hQ (edNeg_onCurve hQ),
        add_edNeg hQ, GroupLaw.add_zero, add_edNeg hP]
  have h2 := congrArg (fun R => Specs.BabyJubJub.add (edNeg (Specs.BabyJubJub.add P Q)) R) h1
  rw [← add_assoc (edNeg_onCurve (add_onCurve hP hQ)) (add_onCurve hP hQ)
        (add_onCurve (edNeg_onCurve hP) (edNeg_onCurve hQ)),
      GroupLaw.add_comm (edNeg (Specs.BabyJubJub.add P Q)) (Specs.BabyJubJub.add P Q),
      add_edNeg (add_onCurve hP hQ), GroupLaw.zero_add, GroupLaw.add_zero] at h2
  exact h2

theorem zsmulG_add (a b : ℤ) : Specs.BabyJubJub.add (zsmulG a) (zsmulG b) = zsmulG (a + b) := by
  unfold zsmulG
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a + b := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [← smul_add G_half_onCurve]
    congr 1; omega
  · by_cases hab : 0 ≤ a + b
    · simp only [ha, hb, hab, ↓reduceIte]
      have heq : a.toNat = (a + b).toNat + (-b).toNat := by omega
      rw [heq, smul_add_edNeg_cancel G_half_onCurve]
    · simp only [ha, hb, hab, ↓reduceIte]
      have heq : (-b).toNat = (-(a + b)).toNat + a.toNat := by omega
      rw [heq, smul_add G_half_onCurve, ← edNeg_add_edNeg (smul_onCurve G_half_onCurve _) (smul_onCurve G_half_onCurve _),
          GroupLaw.add_comm (smul a.toNat G_half),
          add_assoc (edNeg_onCurve (smul_onCurve G_half_onCurve _)) (edNeg_onCurve (smul_onCurve G_half_onCurve _)) (smul_onCurve G_half_onCurve _),
          GroupLaw.add_comm (edNeg (smul a.toNat G_half)), add_edNeg (smul_onCurve G_half_onCurve _), GroupLaw.add_zero]
  · by_cases hab : 0 ≤ a + b
    · simp only [ha, hb, hab, ↓reduceIte]
      rw [GroupLaw.add_comm]
      have heq : b.toNat = (a + b).toNat + (-a).toNat := by omega
      rw [heq, smul_add_edNeg_cancel G_half_onCurve]
    · simp only [ha, hb, hab, ↓reduceIte]
      rw [GroupLaw.add_comm]
      have heq : (-a).toNat = (-(a + b)).toNat + b.toNat := by omega
      rw [heq, smul_add G_half_onCurve, ← edNeg_add_edNeg (smul_onCurve G_half_onCurve _) (smul_onCurve G_half_onCurve _),
          GroupLaw.add_comm (smul b.toNat G_half),
          add_assoc (edNeg_onCurve (smul_onCurve G_half_onCurve _)) (edNeg_onCurve (smul_onCurve G_half_onCurve _)) (smul_onCurve G_half_onCurve _),
          GroupLaw.add_comm (edNeg (smul b.toNat G_half)), add_edNeg (smul_onCurve G_half_onCurve _), GroupLaw.add_zero]
  · have hab : ¬ (0 ≤ a + b) := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [edNeg_add_edNeg (smul_onCurve G_half_onCurve _) (smul_onCurve G_half_onCurve _),
        ← smul_add G_half_onCurve]
    congr 2; omega

/-- Unsigned slice of `w` bits of `k` starting at bit `off`. -/
def sliceNat (k off w : ℕ) : ℕ := (k / 2 ^ off) % 2 ^ w

/-- Sign bit of a `w`-bit window (`w ≥ 1`) starting at `off`. -/
def winSign (k off w : ℕ) : Bool := k.testBit (off + (w - 1))

/-- Magnitude (`< 2^(w-1)`) of a signed-odd `w`-bit window starting at `off`. -/
def winMag (k off w : ℕ) : ℕ :=
  let low := (k / 2 ^ off) % 2 ^ (w - 1)
  if winSign k off w then low else (2 ^ (w - 1) - 1) - low

theorem winMag_lt (k off w : ℕ) : winMag k off w < 2 ^ (w - 1) := by
  unfold winMag
  have hlt : (k / 2 ^ off) % 2 ^ (w - 1) < 2 ^ (w - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  dsimp only; split_ifs <;> omega

/-- Signed odd integer `(±1) * (2 * mag + 1)` equals `2 * slice - (2^w - 1)`. -/
theorem signedOdd_eq (k off w : ℕ) (hw : 1 ≤ w) :
    (if winSign k off w then (1 : ℤ) else -1) * (2 * (winMag k off w : ℤ) + 1) =
      2 * (sliceNat k off w : ℤ) - ((2 ^ w : ℤ) - 1) := by
  have hw1 : w = (w - 1) + 1 := by omega
  have hpow : (2 : ℕ) ^ w = 2 * 2 ^ (w - 1) := by conv_lhs => rw [hw1]; rw [pow_succ, mul_comm]
  have hpowZ : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by exact_mod_cast hpow
  have htb : winSign k off w = decide ((sliceNat k off w) ≥ 2 ^ (w - 1)) := by
    unfold winSign sliceNat
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv1 : k / 2 ^ (off + (w - 1)) = (k / 2 ^ off) / 2 ^ (w - 1) := by
      rw [pow_add, Nat.div_div_eq_div_mul]
    rw [hdiv1]
    have hdm : ((k / 2 ^ off) % (2 * 2 ^ (w - 1))) / 2 ^ (w - 1) = ((k / 2 ^ off) / 2 ^ (w - 1)) % 2 := by
      rw [mul_comm, Nat.mod_mul_right_div_self]
    rw [hpow]
    have hlt := Nat.mod_lt (k / 2 ^ off) (show 0 < 2 * 2 ^ (w - 1) by positivity)
    have hmod2 := Nat.mod_lt ((k / 2 ^ off) / 2 ^ (w - 1)) (by decide : 0 < 2)
    by_cases hge : (k / 2 ^ off) % (2 * 2 ^ (w - 1)) ≥ 2 ^ (w - 1)
    · have hq1 : ((k / 2 ^ off) % (2 * 2 ^ (w - 1))) / 2 ^ (w - 1) = 1 := by
        have h1 := Nat.div_add_mod ((k / 2 ^ off) % (2 * 2 ^ (w - 1))) (2 ^ (w - 1))
        have h2 := Nat.mod_lt ((k / 2 ^ off) % (2 * 2 ^ (w - 1))) (Nat.two_pow_pos (w - 1))
        nlinarith
      rw [← hdm, hq1]; simp [hge]
    · have hq0 : ((k / 2 ^ off) % (2 * 2 ^ (w - 1))) / 2 ^ (w - 1) = 0 :=
        Nat.div_eq_of_lt (by omega)
      rw [← hdm, hq0]; simp [hge]
  have hlow : (k / 2 ^ off) % 2 ^ (w - 1) = sliceNat k off w % 2 ^ (w - 1) := by
    unfold sliceNat; rw [hpow, Nat.mod_mul_left_mod]
  have hlow_lt : (k / 2 ^ off) % 2 ^ (w - 1) < 2 ^ (w - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsl_lt : sliceNat k off w < 2 * 2 ^ (w - 1) := by
    unfold sliceNat; rw [← hpow]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold winMag
  cases hs : winSign k off w
  · rw [hs] at htb
    have hlt : sliceNat k off w < 2 ^ (w - 1) := by simp at htb; omega
    have hlow_eq : (k / 2 ^ off) % 2 ^ (w - 1) = sliceNat k off w := by
      rw [hlow, Nat.mod_eq_of_lt hlt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : ((2 ^ (w - 1) - 1 - (k / 2 ^ off) % 2 ^ (w - 1) : ℕ) : ℤ) =
        (2 : ℤ) ^ (w - 1) - 1 - (sliceNat k off w : ℤ) := by
      rw [hlow_eq, Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
    rw [hsub, hpowZ]; ring
  · rw [hs] at htb
    have hge : sliceNat k off w ≥ 2 ^ (w - 1) := by simpa using htb.symm
    have hlow_eq : (k / 2 ^ off) % 2 ^ (w - 1) = sliceNat k off w - 2 ^ (w - 1) := by
      rw [hlow]
      have : sliceNat k off w = (sliceNat k off w - 2 ^ (w - 1)) + 2 ^ (w - 1) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [↓reduceIte]
    have hcast : (((k / 2 ^ off) % 2 ^ (w - 1) : ℕ) : ℤ) = (sliceNat k off w : ℤ) - (2 : ℤ) ^ (w - 1) := by
      rw [hlow_eq, Nat.cast_sub hge]; push_cast; ring
    rw [hcast, hpowZ]; ring

def foldCoeff (k : ℕ) (_ : ℕ) : ℤ :=
  ((2 ^ 254 - 2 ^ 11 : ℕ) : ℤ) + 2 * (sliceNat k 0 11 : ℤ)

/-! ### Bit-Index Matching Lemmas -/

private theorem bit_sum_eq_mod (k off : ℕ) :
    ∀ w : ℕ, (∑ j ∈ Finset.range w, (k.testBit (off + j)).toNat * 2 ^ j) = (k / 2 ^ off) % 2 ^ w
  | 0 => by simp [Nat.mod_one]
  | w + 1 => by
    rw [Finset.sum_range_succ, bit_sum_eq_mod k off w]
    have htb : (k.testBit (off + w)).toNat = ((k / 2 ^ off) / 2 ^ w) % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
      have hlt := Nat.mod_lt ((k / 2 ^ off) / 2 ^ w) (by decide : 0 < 2)
      by_cases h : ((k / 2 ^ off) / 2 ^ w) % 2 = 1 <;> simp [h] <;> omega
    rw [htb, pow_succ, Nat.mod_mul, mul_comm (2 ^ w)]

private theorem bits6_bits5_combine (k : ℕ) :
    (bits5Idx (k.testBit 6) (k.testBit 7) (k.testBit 8) (k.testBit 9) (k.testBit 10)).val * 64 +
      (bits6Idx (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3) (k.testBit 4) (k.testBit 5)).val =
      sliceNat k 0 11 := by
  have h := bit_sum_eq_mod k 0 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, pow_zero, Nat.div_one] at h
  unfold sliceNat; simp only [pow_zero, Nat.div_one, ← h, bits5Idx, bits6Idx]
  ring

def win0Grid (r : Fin 32) (c : Fin 64) : ℕ × ℕ :=
  win0Table ⟨r.val * 64 + c.val, by have := r.isLt; have := c.isLt; omega⟩

def win0Init (bits : Vector Wire 254) : Circuit Host MontAcc := do
  let indC ← ind6 bits[0] bits[1] bits[2] bits[3] bits[4] bits[5]
  let indR ← split5 bits[6] bits[7] bits[8] bits[9] bits[10]
  let (x0, y0) ← lookup2DPoint indC indR win0Grid
  return { x := x0, y0 := y0, S0 := constWire 0, S1 := constWire 0, SP := constWire 0 }

instance win0InitCost (bits : Vector Wire 254) : Cost.HasCost (win0Init bits) ⟨155, 155⟩ := by
  unfold win0Init; infer_instance

instance win0InitMeta (bits : Vector Wire 254) : Metadata.Facts (win0Init bits) := by
  unfold win0Init; infer_instance

theorem win0Init_checked {aff : Prop} (bits : Vector Wire 254)
    (hb : ∀ i : Fin 254, aff → Affine bits[i]) :
    Shape.Checked aff (win0Init bits) MontAccAffine := by
  unfold win0Init
  apply Shape.Checked.bind (ind6_checked _ _ _ _ _ _ (hb ⟨0, by decide⟩) (hb ⟨1, by decide⟩)
    (hb ⟨2, by decide⟩) (hb ⟨3, by decide⟩) (hb ⟨4, by decide⟩) (hb ⟨5, by decide⟩)); intro indC hC
  apply Shape.Checked.bind (split5_checked _ _ _ _ _ (hb ⟨6, by decide⟩) (hb ⟨7, by decide⟩)
    (hb ⟨8, by decide⟩) (hb ⟨9, by decide⟩) (hb ⟨10, by decide⟩)); intro indR hR
  apply Shape.Checked.bind (lookup2DPoint_checked indC indR win0Grid hC hR); intro pt hpt
  exact Shape.Checked.pure _ fun h => ⟨(hpt h).1, (hpt h).2, Affine.const 0, Affine.const 0, Affine.const 0⟩

theorem win0Init_safe {n : Nat} {bits : Vector Wire 254}
    (hb : ∀ i : Fin 254, Access.Reads n bits[i]) :
    Access.Safe n (win0Init bits) MontAccReads := by
  unfold win0Init
  apply Access.Safe.bind (ind6_safe (hb ⟨0, by decide⟩) (hb ⟨1, by decide⟩) (hb ⟨2, by decide⟩)
    (hb ⟨3, by decide⟩) (hb ⟨4, by decide⟩) (hb ⟨5, by decide⟩)); intro k1 hk1 indC hC
  apply Access.Safe.bind (split5_safe (Access.readsLater (hb ⟨6, by decide⟩) hk1)
    (Access.readsLater (hb ⟨7, by decide⟩) hk1) (Access.readsLater (hb ⟨8, by decide⟩) hk1)
    (Access.readsLater (hb ⟨9, by decide⟩) hk1) (Access.readsLater (hb ⟨10, by decide⟩) hk1))
  intro k2 hk2 indR hR
  apply Access.Safe.bind (lookup2DPoint_safe win0Grid (fun c => Access.readsLater (hC c) hk2) hR)
  intro k3 _ pt hpt
  exact Access.Safe.pure _ fun m hm =>
    ⟨Limb4Reads_later hpt.1 hm, H2Reads_later hpt.2 hm,
     Access.constReads m 0, Access.constReads m 0, Access.constReads m 0⟩

private theorem win0_montAccAt (env : Environment Host) (k : ℕ) (x0 : Limb4) (y0 : H2)
    (hpt : Limb4At env x0 (win0Table ⟨sliceNat k 0 11, Nat.mod_lt _ (by decide)⟩).1 ∧
           H2AtSigned env y0 ((win0Table ⟨sliceNat k 0 11, Nat.mod_lt _ (by decide)⟩).2 : ℤ)) :
    MontAccAt env { x := x0, y0 := y0, S0 := constWire 0, S1 := constWire 0, SP := constWire 0 }
      0 (Specs.BabyJubJub.add (zsmulG (foldCoeff k 0)) P4)
      (win0Table ⟨sliceNat k 0 11, Nat.mod_lt _ (by decide)⟩).2 0 0 0 := by
  set d0 : Fin 2048 := ⟨sliceNat k 0 11, Nat.mod_lt _ (by decide)⟩
  have ⟨hu_lt, hv_lt, hM⟩ := win0Table_spec d0
  have hpt_eq : Specs.BabyJubJub.add (zsmulG (foldCoeff k 0)) P4 = Specs.BabyJubJub.add base0_12Point (smul d0.val base8) := by
    unfold base0_12Point zsmulG foldCoeff
    have hnn : (0 : ℤ) ≤ ((2 ^ 254 - 2 ^ 11 : ℕ) : ℤ) + 2 * (sliceNat k 0 11 : ℤ) := by omega
    simp only [hnn, ↓reduceIte]
    have hto : (((2 ^ 254 - 2 ^ 11 : ℕ) : ℤ) + 2 * (sliceNat k 0 11 : ℤ)).toNat =
        (2 ^ 254 - 2 ^ 11) + 2 * d0.val := by show _ = (2 ^ 254 - 2 ^ 11) + 2 * sliceNat k 0 11; omega
    rw [hto, smul_add G_half_onCurve,
        show smul (2 * d0.val) G_half = smul d0.val base8 by
          rw [mul_comm, smul_mul G_half_onCurve, show smul 2 G_half = Specs.BabyJubJub.add G_half G_half by simp [smul, GroupLaw.zero_add], add_G_half_self],
        add_assoc (smul_onCurve G_half_onCurve _) (smul_onCurve base8_onCurve _) P4_onCurve,
        GroupLaw.add_comm (smul d0.val base8) P4,
        ← add_assoc (smul_onCurve G_half_onCurve _) P4_onCurve (smul_onCurve base8_onCurve _)]
  rw [hpt_eq]
  refine ⟨coset_add_subgroup base0_12Point_inCoset ⟨smul_onCurve base8_inSubgroup.1 _, by
      rw [← smul_mul base8_inSubgroup.1, mul_comm, smul_mul base8_inSubgroup.1, base8_inSubgroup.2]
      induction d0.val with | zero => rfl | succ n ih => simp [smul, ih, GroupLaw.add_zero]⟩,
    ⟨(win0Table d0).1, hpt.1, by rw [hM]⟩, hv_lt, hpt.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hM]
  · simp
  · simp
  · simp
  · simp
  · simp [constWire, circuit_norm]
  · simp [constWire, circuit_norm]
  · simp [constWire, circuit_norm]

theorem win0Init_sound (env : Environment Host) (bits : Vector Wire 254) (k : ℕ)
    (hb : ∀ i : Fin 254, bits[i].eval env = if k.testBit i.val then 1 else 0) :
    soundJudge env (win0Init bits) (fun acc =>
      MontAccAt env acc 0 (Specs.BabyJubJub.add (zsmulG (foldCoeff k 0)) P4)
        (win0Table ⟨sliceNat k 0 11, Nat.mod_lt _ (by decide)⟩).2 0 0 0) := by
  unfold win0Init
  apply soundJudge.bind (ind6_sound env _ _ _ _ _ _ _ _ _ _ _ _
    (hb ⟨0, by decide⟩) (hb ⟨1, by decide⟩) (hb ⟨2, by decide⟩)
    (hb ⟨3, by decide⟩) (hb ⟨4, by decide⟩) (hb ⟨5, by decide⟩)); intro indC hC
  apply soundJudge.bind (split5_sound env _ _ _ _ _ _ _ _ _ _
    (hb ⟨6, by decide⟩) (hb ⟨7, by decide⟩) (hb ⟨8, by decide⟩)
    (hb ⟨9, by decide⟩) (hb ⟨10, by decide⟩)); intro indR hR
  set c0 := bits6Idx (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3) (k.testBit 4) (k.testBit 5)
  set r0 := bits5Idx (k.testBit 6) (k.testBit 7) (k.testBit 8) (k.testBit 9) (k.testBit 10)
  have hgrid : win0Grid r0 c0 = win0Table ⟨sliceNat k 0 11, Nat.mod_lt _ (by decide)⟩ := by
    unfold win0Grid; congr 1; apply Fin.ext; exact bits6_bits5_combine k
  have ⟨hu_lt, hv_lt, _⟩ := win0Table_spec ⟨sliceNat k 0 11, Nat.mod_lt _ (by decide)⟩
  apply soundJudge.bind (lookup2DPoint_sound env indC indR win0Grid c0 r0 hC hR (hgrid ▸ hu_lt) (hgrid ▸ hv_lt))
  intro pt hpt
  rw [hgrid] at hpt
  exact soundJudge.pure _ (win0_montAccAt env k pt.1 pt.2 hpt)

theorem win0Init_complete (env : ProverEnvironment Host) (bits : Vector Wire 254) (k : ℕ)
    (hb : ∀ i : Fin 254, bits[i].eval env.toEnvironment = if k.testBit i.val then 1 else 0) :
    completeJudge env (win0Init bits) (fun acc =>
      MontAccAt env.toEnvironment acc 0 (Specs.BabyJubJub.add (zsmulG (foldCoeff k 0)) P4)
        (win0Table ⟨sliceNat k 0 11, Nat.mod_lt _ (by decide)⟩).2 0 0 0) := by
  unfold win0Init
  apply completeJudge.bind (ind6_complete env _ _ _ _ _ _ _ _ _ _ _ _
    (hb ⟨0, by decide⟩) (hb ⟨1, by decide⟩) (hb ⟨2, by decide⟩)
    (hb ⟨3, by decide⟩) (hb ⟨4, by decide⟩) (hb ⟨5, by decide⟩)); intro indC hC
  apply completeJudge.bind (split5_complete env _ _ _ _ _ _ _ _ _ _
    (hb ⟨6, by decide⟩) (hb ⟨7, by decide⟩) (hb ⟨8, by decide⟩)
    (hb ⟨9, by decide⟩) (hb ⟨10, by decide⟩)); intro indR hR
  set c0 := bits6Idx (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3) (k.testBit 4) (k.testBit 5)
  set r0 := bits5Idx (k.testBit 6) (k.testBit 7) (k.testBit 8) (k.testBit 9) (k.testBit 10)
  have hgrid : win0Grid r0 c0 = win0Table ⟨sliceNat k 0 11, Nat.mod_lt _ (by decide)⟩ := by
    unfold win0Grid; congr 1; apply Fin.ext; exact bits6_bits5_combine k
  have ⟨hu_lt, hv_lt, _⟩ := win0Table_spec ⟨sliceNat k 0 11, Nat.mod_lt _ (by decide)⟩
  apply completeJudge.bind (lookup2DPoint_complete env indC indR win0Grid c0 r0 hC hR (hgrid ▸ hu_lt) (hgrid ▸ hv_lt))
  intro pt hpt
  rw [hgrid] at hpt
  exact completeJudge.pure _ (win0_montAccAt env.toEnvironment k pt.1 pt.2 hpt)


/-! ## Compressed lookup

Five affine outputs suffice for a shifted representative of the ordinate and
a redundant representative of the abscissa. The exact integer values used
in witness generation can be read directly by evaluating the grid. -/

private structure Solo where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

private def solo (T : Fin 4 → ℕ) : Solo :=
  let a := rowDiff (T 0) (T 3)
  let b := rowDiff (T 1) (T 3)
  ⟨a, b, rowDiff (T 2) (T 3), rowDiff (T 3) (a*b)⟩

private theorem solo_eval (T : Fin 4 → ℕ) (i : Fin 4) :
    let s := solo T
    let r := fun j : Fin 4 => if j = i then (1 : Host) else 0
    let p := (r 0 + s.b) * (r 1 + s.a)
    (s.d : Host) + p + r 2 * s.c = T i := by
  fin_cases i <;> simp [solo, rowDiff_cast] <;> ring

private def sliceRow {C m : ℕ} (T : Fin ((m + 4) * 4) → Fin C → ℕ)
    (j : Fin (m + 4)) (c : Fin C) : Solo :=
  solo (fun i => T (joinRow i j) c)

private def singleRows {C m : ℕ} (cols : Vector Wire C) (rows : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ) : Circuit Host Wire := do
  let ab ← pairedRows cols rows.2 (fun j c => (sliceRow T j c).a) (fun j c => (sliceRow T j c).b)
  let cd ← pairedRows cols rows.2 (fun j c => (sliceRow T j c).c) (fun j c => (sliceRow T j c).d)
  let p ← mulWire (rows.1[(0 : Fin 4)] + ab.2) (rows.1[(1 : Fin 4)] + ab.1)
  let z ← mulWire rows.1[(2 : Fin 4)] cd.1
  return cd.2 + p + z

private def singleCost (m : ℕ) := pairCost m + (pairCost m + (1 + (1 + 0)))

private instance singleRowsCost {C m : ℕ} (cols : Vector Wire C) (rows : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ) :
    Cost.HasCost (singleRows cols rows T) ⟨singleCost m, singleCost m⟩ := by
  unfold singleRows
  exact ⟨CostIs.bind (pairedRowsCost _ _ _ _).count fun _ =>
    CostIs.bind (pairedRowsCost _ _ _ _).count fun _ =>
      CostIs.bind (mulWireCost _ _).count fun _ =>
        CostIs.bind (mulWireCost _ _).count fun _ => CostIs.pure _⟩

private instance singleRowsMeta {C m : ℕ} (cols : Vector Wire C) (rows : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ) :
    Metadata.Facts (singleRows cols rows T) := by
  unfold singleRows; infer_instance

private theorem singleRows_checked {aff : Prop} {C m : ℕ} (cols : Vector Wire C) (rows : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ)
    (hC : aff → ∀ c : Fin C, Affine cols[c]) (hR : aff → RowAffine rows) :
    Shape.Checked aff (singleRows cols rows T) Affine := by
  unfold singleRows
  apply Shape.Checked.bind (pairedRows_checked cols rows.2 _ _ hC (fun h => (hR h).2)); intro ab hab
  apply Shape.Checked.bind (pairedRows_checked cols rows.2 _ _ hC (fun h => (hR h).2)); intro cd hcd
  apply Shape.Checked.bind (mulWire_checked _ _ (fun h => ((hR h).1 0).add (hab h).2)
    (fun h => ((hR h).1 1).add (hab h).1)); intro p hp
  apply Shape.Checked.bind (mulWire_checked _ _ (fun h => (hR h).1 2) (fun h => (hcd h).1)); intro z hz
  exact Shape.Checked.pure _ fun h => ((hcd h).2.add (hp h)).add (hz h)

private theorem singleRows_safe {n C m : ℕ} {cols : Vector Wire C} {rows : RowParts m}
    (T : Fin ((m + 4) * 4) → Fin C → ℕ)
    (hC : ∀ c : Fin C, Access.Reads n cols[c]) (hR : RowReads n rows) :
    Access.Safe n (singleRows cols rows T) Access.Reads := by
  unfold singleRows
  apply Access.Safe.bind (pairedRows_safe _ _ hC hR.2); intro k1 hk1 ab hab
  apply Access.Safe.bind (pairedRows_safe _ _ (fun c => Access.readsLater (hC c) hk1)
    (hR.later hk1).2); intro k2 hk2 cd hcd
  have h2 := hk1.trans hk2
  apply Access.Safe.bind (mulWire_safe (Access.plus ((hR.later h2).1 0) (Access.readsLater hab.2 hk2))
    (Access.plus ((hR.later h2).1 1) (Access.readsLater hab.1 hk2))); intro k3 hk3 p hp
  apply Access.Safe.bind (mulWire_safe ((hR.later (h2.trans hk3)).1 2) (Access.readsLater hcd.1 hk3))
  intro k4 hk4 z hz
  apply Access.Safe.pure; intro j hj
  exact Access.plus (Access.plus (Access.readsLater hcd.2 (by omega)) (Access.readsLater hp (by omega)))
    (Access.readsLater hz hj)

private def rawGrid {C m : ℕ} (cols : Vector Wire C) (rows : RowParts m)
    (T : Fin ((m + 4) * 4) → Fin C → ℕ) : Wire :=
  sumWires fun i : Fin 4 => rows.1[i] * sumWires fun j : Fin (m + 4) =>
    rows.2[j] * colDot cols (T (joinRow i j))

private theorem rawGrid_reads {n C m : ℕ} {cols : Vector Wire C} {rows : RowParts m}
    (T : Fin ((m + 4) * 4) → Fin C → ℕ)
    (hC : ∀ c : Fin C, Access.Reads n cols[c]) (hR : RowReads n rows) :
    Access.Reads n (rawGrid cols rows T) :=
  sumWires_reads _ fun i => Access.times (hR.1 i) (sumWires_reads _ fun j =>
    Access.times (hR.2 j) (colDot_reads _ _ hC))

private theorem rawGrid_eval {env : Environment Host} {C m : ℕ} {cols : Vector Wire C} {rows : RowParts m}
    (T : Fin ((m + 4) * 4) → Fin C → ℕ) {c : Fin C} {r : Fin ((m + 4) * 4)}
    (hC : OneHot env cols c) (hR : RowHot env rows r) :
    (rawGrid cols rows T).eval env = (T r c : Host) := by
  obtain ⟨i, j, rfl, hi, hj⟩ := hR
  simp only [OneHot, Fin.getElem_fin] at hi hj
  simp only [rawGrid, sumWires_eval, circuit_norm, hi, hj, colDot_eval _ _ hC, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem singleRows_sound (env : Environment Host) {C m : ℕ}
    (cols : Vector Wire C) (rows : RowParts m) (T : Fin ((m + 4) * 4) → Fin C → ℕ)
    (c : Fin C) (r : Fin ((m + 4) * 4)) (hC : OneHot env cols c) (hR : RowHot env rows r) :
    soundJudge env (singleRows cols rows T) (fun z => z.eval env = T r c) := by
  obtain ⟨i, j, rfl, hi, hj⟩ := hR
  unfold singleRows
  apply soundJudge.bind (pairedRows_sound env cols rows.2 _ _ c j hC hj); intro ab hab
  apply soundJudge.bind (pairedRows_sound env cols rows.2 _ _ c j hC hj); intro cd hcd
  apply soundJudge.bind (mulWire_sound env _ _); intro p hp
  apply soundJudge.bind (mulWire_sound env _ _); intro z hz
  apply soundJudge.pure
  simp only [Expression.eval, hp, hz, hab.1, hab.2, hcd.1, hcd.2, hi 0, hi 1, hi 2]
  exact solo_eval (fun i => T (joinRow i j) c) i


private theorem singleRows_complete (env : ProverEnvironment Host) {C m : ℕ}
    (cols : Vector Wire C) (rows : RowParts m) (T : Fin ((m + 4) * 4) → Fin C → ℕ)
    (c : Fin C) (r : Fin ((m + 4) * 4)) (hC : OneHot env.toEnvironment cols c) (hR : RowHot env.toEnvironment rows r) :
    completeJudge env (singleRows cols rows T) (fun z => z.eval env.toEnvironment = T r c) := by
  obtain ⟨i, j, rfl, hi, hj⟩ := hR
  unfold singleRows
  apply completeJudge.bind (pairedRows_complete env cols rows.2 _ _ c j hC hj); intro ab hab
  apply completeJudge.bind (pairedRows_complete env cols rows.2 _ _ c j hC hj); intro cd hcd
  apply completeJudge.bind (mulWire_complete env _ _); intro p hp
  apply completeJudge.bind (mulWire_complete env _ _); intro z hz
  apply completeJudge.pure
  simp only [Expression.eval, hp, hz, hab.1, hab.2, hcd.1, hcd.2, hi 0, hi 1, hi 2]
  exact solo_eval (fun i => T (joinRow i j) c) i


private theorem yChunks_at {env : Environment Host} {v : ℕ} {y : H2}
    (hv : v < q)
    (hy1 : y.1.eval env = ((v % 2^132 : ℕ) : Host))
    (hy2 : y.2.eval env = ((v / 2^132 : ℕ) : Host)) :
    H2AtSigned env y (v:ℤ) := by
  have hq : q < 2^254 := by decide
  have hv0 : v % 2^132 < 2^132 := Nat.mod_lt _ (by decide)
  have hv1 : v / 2^132 < 2^122 := by omega
  refine ⟨(v % 2 ^ 132 : ℤ), (v / 2 ^ 132 : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hv0
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hv1
  · exact_mod_cast (by omega : v % 2 ^ 132 + 2 ^ 132 * (v / 2 ^ 132) = v)
  · rw [hy1]; norm_cast
  · rw [hy2]; norm_cast

private def extra (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) : Circuit Host Last.Four := do
  if last then
    let y ← nestedRows indC indR (fun r c => (T r c).2 % 2^88) (fun r c => (T r c).2 / 2^88 % 2^88)
    let z ← singleRows indC indR (fun r c => (T r c).2 / 2^176)
    let ys ← signH2 s y
    let zs ← mulWire (constWire 2 * s - constWire 1) z
    return ![ys.1,ys.2,zs]
  else return fun _ => constWire 0

private instance extraCost (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) :
    Cost.HasCost (extra last s indC indR T) ⟨if last then 50 else 0,if last then 50 else 0⟩ := by
  cases last <;> simp only [extra, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

private instance extraMeta (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) : Metadata.Facts (extra last s indC indR T) := by
  cases last <;> simp only [extra, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

private theorem extra_checked {aff : Prop} (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) (hs : aff → Affine s)
    (hC : aff → ∀ c : Fin 64, Affine indC[c]) (hR : aff → RowAffine indR) :
    Shape.Checked aff (extra last s indC indR T) (fun y => ∀ i, Affine (y i)) := by
  unfold extra
  split
  · apply Shape.Checked.bind (nestedRows_checked indC indR _ _ hC hR); intro y hy
    apply Shape.Checked.bind (singleRows_checked indC indR _ hC hR); intro z hz
    apply Shape.Checked.bind (signH2_checked s y hs hy); intro ys hys
    apply Shape.Checked.bind (mulWire_checked _ _ (fun h => ((hs h).fconst_mul 2).sub (Affine.const 1)) hz); intro zs hzs
    apply Shape.Checked.pure
    intro h i; fin_cases i
    · exact (hys h).1
    · exact (hys h).2
    · exact hzs h
  · exact Shape.Checked.pure _ fun _ _ => Affine.const _

private theorem extra_safe {n : ℕ} (last : Bool) {s : Wire} {indC : Vector Wire 64} {indR : RowParts 4}
    (T : Fin 32 → Fin 64 → ℕ × ℕ) (hs : Access.Reads n s)
    (hC : ∀ c : Fin 64, Access.Reads n indC[c]) (hR : RowReads n indR) :
    Access.Safe n (extra last s indC indR T) (fun k y => ∀ i, Access.Reads k (y i)) := by
  unfold extra
  split
  · apply Access.Safe.bind (nestedRows_safe _ _ hC hR); intro k1 hk1 y hy
    apply Access.Safe.bind (singleRows_safe _ (fun c => Access.readsLater (hC c) hk1) (hR.later hk1)); intro k2 hk2 z hz
    apply Access.Safe.bind (signH2_safe (Access.readsLater hs (hk1.trans hk2)) (H2Reads_later hy hk2)); intro k3 hk3 ys hys
    apply Access.Safe.bind (mulWire_safe (Access.minus (Access.times (Access.constReads _ 2) (Access.readsLater hs (by omega))) (Access.constReads _ 1)) (Access.readsLater hz hk3)); intro k4 hk4 zs hzs
    apply Access.Safe.pure
    intro k hk i; fin_cases i
    · exact Access.readsLater hys.1 (hk4.trans hk)
    · exact Access.readsLater hys.2 (hk4.trans hk)
    · exact Access.readsLater hzs hk
  · exact Access.Safe.pure _ fun _ _ _ => Access.constReads _ _

set_option maxRecDepth 4096 in
private theorem extra_at {env : Environment Host} {s z : Wire} {y ys : H2} {zs : Wire}
    {σ : Bool} {v : ℕ} (hv : v < q) (hs : s.eval env = if σ then 1 else 0)
    (hy1 : y.1.eval env = ((v % 2^88 : ℕ) : Host))
    (hy2 : y.2.eval env = ((v / 2^88 % 2^88 : ℕ) : Host))
    (hz : z.eval env = ((v / 2^176 : ℕ) : Host))
    (hlo : ys.1.eval env = (constWire 2 * s - constWire 1).eval env * y.1.eval env)
    (hhi : ys.2.eval env = (constWire 2 * s - constWire 1).eval env * y.2.eval env)
    (ht : zs.eval env = (constWire 2 * s - constWire 1).eval env * z.eval env) :
    Parts env (![ys.1,ys.2,zs] : Last.Four) 88 ((if σ then (v:ℤ) else -(v:ℤ) : ℤ) : Fq) := by
  let g : ℤ := if σ then 1 else -1
  let f : Fin 3 → ℤ := ![g * ↑(v%2^88 : ℕ),g * ↑(v/2^88%2^88 : ℕ),g * ↑(v/2^176 : ℕ)]
  have eg : (constWire 2 * s - constWire 1).eval env = (g : Host) := by
    cases σ <;> simp [constWire, circuit_norm, hs, g] <;> ring
  rw [eg,hy1] at hlo
  rw [eg,hy2] at hhi
  rw [eg,hz] at ht
  refine ⟨f,?_,?_,?_⟩
  · intro i; fin_cases i
    · change ys.1.eval env = ((g * (v % 2^88 : ℕ) : ℤ) : Host)
      simpa only [Int.cast_mul, Int.cast_natCast] using hlo
    · change ys.2.eval env = ((g * (v / 2^88 % 2^88 : ℕ) : ℤ) : Host)
      simpa only [Int.cast_mul, Int.cast_natCast] using hhi
    · change zs.eval env = ((g * (v / 2^176 : ℕ) : ℤ) : Host)
      simpa only [Int.cast_mul, Int.cast_natCast] using ht
  · have hv' : v < 2^254 := lt_trans hv (by decide)
    have digit (d : ℕ) (hd : d < 2^88) : |g * (d:ℤ)| < 2^88 := by
      rw [abs_mul, show |g| = 1 by cases σ <;> simp [g], one_mul, Int.abs_natCast]
      omega
    intro i; fin_cases i
    · exact digit (v % 2^88) (by omega)
    · exact digit (v / 2^88 % 2^88) (by omega)
    · exact digit (v / 2^176) (by omega)
  · have h : ∑ i, (2 ^ (88 * i.val) : ℤ) * f i = (if σ then (v:ℤ) else -(v:ℤ)) := by
      cases σ <;> norm_num [Fin.sum_univ_succ, f, g] <;> omega
    rw [h]

private theorem extra_sound (env : Environment Host) (last : Bool) (s : Wire) (indC : Vector Wire 64)
    (indR : RowParts 4) (T : Fin 32 → Fin 64 → ℕ × ℕ) (σ : Bool)
    (c : Fin 64) (r : Fin 32) (hC : OneHot env indC c) (hR : RowHot env indR r)
    (hv : (T r c).2 < q) (hs : s.eval env = if σ then 1 else 0) :
    soundJudge env (extra last s indC indR T) (fun z =>
      last = true → Parts env z 88 ((if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ) : ℤ) : Fq)) := by
  unfold extra
  split
  · apply soundJudge.bind (nestedRows_sound env indC indR _ _ c r hC hR); intro y hy
    apply soundJudge.bind (singleRows_sound env indC indR _ c r hC hR); intro z hz
    apply soundJudge.bind (signedWires_sound env s y); intro ys hys
    apply soundJudge.bind (mulWire_sound env _ z); intro zs hzs
    exact soundJudge.pure _ fun _ => extra_at hv hs hy.1 hy.2 hz hys.1 hys.2 hzs
  · exact soundJudge.pure _ (by simp_all)

private theorem extra_complete (env : ProverEnvironment Host) (last : Bool) (s : Wire) (indC : Vector Wire 64)
    (indR : RowParts 4) (T : Fin 32 → Fin 64 → ℕ × ℕ) (σ : Bool)
    (c : Fin 64) (r : Fin 32) (hC : OneHot env.toEnvironment indC c) (hR : RowHot env.toEnvironment indR r)
    (hv : (T r c).2 < q) (hs : s.eval env.toEnvironment = if σ then 1 else 0) :
    completeJudge env (extra last s indC indR T) (fun z =>
      last = true → Parts env.toEnvironment z 88 ((if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ) : ℤ) : Fq)) := by
  unfold extra
  split
  · apply completeJudge.bind (nestedRows_complete env indC indR _ _ c r hC hR); intro y hy
    apply completeJudge.bind (singleRows_complete env indC indR _ c r hC hR); intro z hz
    apply completeJudge.bind (signedWires_complete env s y); intro ys hys
    apply completeJudge.bind (mulWire_complete env _ z); intro zs hzs
    exact completeJudge.pure _ fun _ => extra_at hv hs hy.1 hy.2 hz hys.1 hys.2 hzs
  · exact completeJudge.pure _ (by simp_all)


set_option maxHeartbeats 1000000

private def zVal (p : ℕ × ℕ) := 2^34 * p.2 % q
private def liftU (p : ℕ × ℕ) := p.1 + (1024 * zVal p / q)*q
private def storedV (p : ℕ × ℕ) := zVal p + 2^244 - 2^188 * (liftU p / 2^198)

/-- The multiple of q used to lift u tracks 1024 times the shifted v
to within q. Reading its top limb loses fewer than 2^198 further units. -/
private theorem pack_bounds (p : ℕ × ℕ) (hu : p.1 < q) :
    liftU p < 2^264 ∧ storedV p < 2^245 ∧
    storedV p + 2^188 * (liftU p / 2^198) = zVal p + 2^244 := by
  have hz : zVal p < q := Nat.mod_lt _ (by decide)
  unfold storedV liftU
  norm_num [q, Specs.BabyJubJub.q] at hz hu ⊢
  omega

private theorem lifted_x {env : Environment Host} {p : ℕ × ℕ} {x0 x1 x2 x3 x : Wire}
    (hu : p.1 < q)
    (h0 : x0.eval env = ((liftU p % 2^66 : ℕ) : Host))
    (h1 : x1.eval env = ((liftU p / 2^66 % 2^66 : ℕ) : Host))
    (h2 : x2.eval env = ((liftU p / 2^132 % 2^66 : ℕ) : Host))
    (h3 : x3.eval env = ((liftU p / 2^198 : ℕ) : Host))
    (hx : x.eval env = (p.1 : Host)) :
    Paired.LiftXAt env ((x0,x1,x2,x3),x) p.1 := by
  have h := digitsWide_at (pack_bounds p hu).1 h0 h1 h2 h3
  have e : (liftU p : Fq) = (p.1 : Fq) := by
    have hq : (q:Fq) = 0 := by decide +kernel
    rw [liftU,Nat.cast_add,Nat.cast_mul,hq,mul_zero,_root_.add_zero]
  rw [e] at h
  exact ⟨h,hx,lt_trans hu (by decide)⟩

private theorem lifted_y {env : Environment Host} {p : ℕ × ℕ} {σ : Bool} {s d a lo hi : Wire}
    (hu : p.1 < q) (hs : s.eval env = if σ then 1 else 0)
    (hd : d.eval env = (storedV p : Host))
    (ha : a.eval env = ((liftU p / 2^198 : ℕ) : Host))
    (hlo : lo.eval env = (constWire 2 * s - constWire 1).eval env * (d - constWire (2^244)).eval env)
    (hhi : hi.eval env = (constWire 2 * s - constWire 1).eval env * a.eval env) :
    Paired.SmallYAt env (lo,hi) (if σ then (p.2 : ℤ) else -(p.2 : ℤ)) := by
  obtain ⟨bl,bd,he⟩ := pack_bounds p hu
  let t : ℤ := (storedV p : ℤ) - 2^244
  let b : ℤ := ((liftU p / 2^198 : ℕ) : ℤ)
  have bt : |t| < 2^245 := by rw [abs_lt]; unfold t; omega
  have bb : |b| < 2^66 := by rw [abs_lt]; unfold b; omega
  have he' : t + 2^188*b = (zVal p : ℤ) := by unfold t b; omega
  have hz : ((zVal p : ℤ):Fq) = (2:Fq)^34 * p.2 := by
    rw [Int.cast_natCast,zVal,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have ht : (d - constWire (2^244)).eval env = (t : Host) := by
    simp only [t,circuit_norm,constWire,hd,Int.cast_sub,Int.cast_natCast,Int.cast_pow,
      Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
  have hb : a.eval env = (b : Host) := by rw [ha]; exact (Int.cast_natCast _).symm
  rw [ht] at hlo
  rw [hb] at hhi
  cases σ
  · refine ⟨-t,-b,by simpa using bt,by simpa using bb,?_,?_,?_⟩
    · rw [show -t + 2^188 * -b = -(zVal p:ℤ) by rw [← he']; ring,Int.cast_neg,hz]
      simp
    · rw [hlo]; simp [circuit_norm,constWire,hs]
    · rw [hhi]; simp [circuit_norm,constWire,hs]
  · refine ⟨t,b,bt,bb,?_,?_,?_⟩
    · rw [he',hz]; simp
    · rw [hlo]; simp [circuit_norm,constWire,hs]; ring
    · rw [hhi]; simp [circuit_norm,constWire,hs]; ring

set_option maxHeartbeats 200000

private def packedCore (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) (x a b : Wire) : Circuit Host (Paired.LiftX × Paired.LiftY × Last.Four) := do
  let lo ← nestedRows indC indR (fun r c => liftU (T r c) % 2^66) (fun r c => liftU (T r c) / 2^66 % 2^66)
  let hi ← nestedRows indC indR (fun r c => liftU (T r c) / 2^132 % 2^66) (fun r c => liftU (T r c) / 2^198)
  let d ← singleRows indC indR (fun r c => storedV (T r c))
  let y ← signH2 s (d - constWire (2^244),hi.2)
  let yt ← extra last s indC indR T
  let f := constWire 2 * s - constWire 1
  return (((lo.1,lo.2,hi.1,hi.2),x),(y,(f*a,f*b)),yt)

private theorem packedCore_safe {n : ℕ} (last : Bool) {s : Wire} {indC : Vector Wire 64} {indR : RowParts 4}
    (T : Fin 32 → Fin 64 → ℕ × ℕ) (x a b : Wire) (hs : Access.Reads n s)
    (hC : ∀ c : Fin 64, Access.Reads n indC[c]) (hR : RowReads n indR)
    (hx : Access.Reads n x) (ha0 : Access.Reads n a) (hb0 : Access.Reads n b) :
    Access.Safe n (packedCore last s indC indR T x a b)
      (fun k res => Paired.LiftXReads k res.1 ∧ Paired.LiftYReads k res.2.1 ∧ ∀ i, Access.Reads k (res.2.2 i)) := by
  unfold packedCore
  apply Access.Safe.bind (nestedRows_safe _ _ hC hR); intro k1 hk1 lo hlo
  apply Access.Safe.bind (nestedRows_safe _ _ (fun c => Access.readsLater (hC c) hk1) (hR.later hk1)); intro k2 hk2 hi hhi
  have h2 := hk1.trans hk2
  apply Access.Safe.bind (singleRows_safe _ (fun c => Access.readsLater (hC c) h2) (hR.later h2)); intro k3 hk3 d hd
  have h3 := h2.trans hk3
  apply Access.Safe.bind (signH2_safe (yPos := (d - constWire (2^244),hi.2)) (Access.readsLater hs h3)
    ⟨Access.minus hd (Access.constReads _ _),Access.readsLater hhi.2 hk3⟩)
  intro k4 hk4 y hy
  have h4 := h3.trans hk4
  apply Access.Safe.bind (extra_safe last T (Access.readsLater hs h4)
    (fun c => Access.readsLater (hC c) h4) (hR.later h4))
  intro k5 hk5 yt hyt
  apply Access.Safe.pure
  intro k hk
  have h := h4.trans (hk5.trans hk)
  have ha := H2Reads_later hlo (show k1 ≤ k by omega)
  have hb := H2Reads_later hhi (show k2 ≤ k by omega)
  have hf : Access.Reads k (constWire 2 * s - constWire 1) :=
    Access.minus (Access.times (Access.constReads _ _) (Access.readsLater hs h)) (Access.constReads _ _)
  exact ⟨⟨⟨ha.1,ha.2,hb⟩,Access.readsLater hx h⟩,
    ⟨H2Reads_later hy (hk5.trans hk),Access.times hf (Access.readsLater ha0 h),
      Access.times hf (Access.readsLater hb0 h)⟩,
    fun i => Access.readsLater (hyt i) hk⟩

private theorem packedCore_sound (env : Environment Host) (last : Bool) (s : Wire) (indC : Vector Wire 64)
    (indR : RowParts 4) (T : Fin 32 → Fin 64 → ℕ × ℕ) (x a b : Wire) (σ : Bool)
    (c : Fin 64) (r : Fin 32) (hC : OneHot env indC c) (hR : RowHot env indR r)
    (hu : (T r c).1 < q) (hv : (T r c).2 < q) (hs : s.eval env = if σ then 1 else 0)
    (hx : x.eval env = ((T r c).1:Host))
    (ha0 : a.eval env = (((T r c).2 % 2^132 : ℕ):Host))
    (hb0 : b.eval env = (((T r c).2 / 2^132 : ℕ):Host)) :
    soundJudge env (packedCore last s indC indR T x a b) (fun z =>
      Paired.LiftXAt env z.1 (T r c).1 ∧
      Paired.LiftYAt env z.2.1 (if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ)) ∧
      (last = true → Parts env z.2.2 88 ((if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ) : ℤ) : Fq))) := by
  unfold packedCore
  apply soundJudge.bind (nestedRows_sound env indC indR _ _ c r hC hR); intro lo hlo
  apply soundJudge.bind (nestedRows_sound env indC indR _ _ c r hC hR); intro hi hhi
  apply soundJudge.bind (singleRows_sound env indC indR _ c r hC hR); intro d hd
  apply soundJudge.bind (signedWires_sound env s (d - constWire (2^244),hi.2)); intro v hvv
  apply soundJudge.bind (extra_sound env last s indC indR T σ c r hC hR hv hs); intro yt hyt
  apply soundJudge.pure
  refine ⟨lifted_x (p:=T r c) hu hlo.1 hlo.2 hhi.1 hhi.2 hx,
    ⟨lifted_y (p:=T r c) hu hs hd hhi.2 hvv.1 hvv.2,?_⟩,hyt⟩
  have hy : H2AtSigned env (a,b) ((T r c).2 : ℤ) :=
    yChunks_at (y:=(a,b)) hv ha0 hb0
  exact signH2_at (lo := (constWire 2 * s - constWire 1) * a) (hi := (constWire 2 * s - constWire 1) * b) hs hy rfl rfl


private theorem packedCore_complete (env : ProverEnvironment Host) (last : Bool) (s : Wire) (indC : Vector Wire 64)
    (indR : RowParts 4) (T : Fin 32 → Fin 64 → ℕ × ℕ) (x a b : Wire) (σ : Bool)
    (c : Fin 64) (r : Fin 32) (hC : OneHot env.toEnvironment indC c) (hR : RowHot env.toEnvironment indR r)
    (hu : (T r c).1 < q) (hv : (T r c).2 < q) (hs : s.eval env.toEnvironment = if σ then 1 else 0)
    (hx : x.eval env.toEnvironment = ((T r c).1:Host))
    (ha0 : a.eval env.toEnvironment = (((T r c).2 % 2^132 : ℕ):Host))
    (hb0 : b.eval env.toEnvironment = (((T r c).2 / 2^132 : ℕ):Host)) :
    completeJudge env (packedCore last s indC indR T x a b) (fun z =>
      Paired.LiftXAt env.toEnvironment z.1 (T r c).1 ∧
      Paired.LiftYAt env.toEnvironment z.2.1 (if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ)) ∧
      (last = true → Parts env.toEnvironment z.2.2 88 ((if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ) : ℤ) : Fq))) := by
  unfold packedCore
  apply completeJudge.bind (nestedRows_complete env indC indR _ _ c r hC hR); intro lo hlo
  apply completeJudge.bind (nestedRows_complete env indC indR _ _ c r hC hR); intro hi hhi
  apply completeJudge.bind (singleRows_complete env indC indR _ c r hC hR); intro d hd
  apply completeJudge.bind (signedWires_complete env s (d - constWire (2^244),hi.2)); intro v hvv
  apply completeJudge.bind (extra_complete env last s indC indR T σ c r hC hR hv hs); intro yt hyt
  apply completeJudge.pure
  refine ⟨lifted_x (p:=T r c) hu hlo.1 hlo.2 hhi.1 hhi.2 hx,
    ⟨lifted_y (p:=T r c) hu hs hd hhi.2 hvv.1 hvv.2,?_⟩,hyt⟩
  have hy : H2AtSigned env.toEnvironment (a,b) ((T r c).2 : ℤ) :=
    yChunks_at (y:=(a,b)) hv ha0 hb0
  exact signH2_at (lo := (constWire 2 * s - constWire 1) * a) (hi := (constWire 2 * s - constWire 1) * b) hs hy rfl rfl

def packedPoint (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) : Circuit Host (Paired.LiftX × Paired.LiftY × Last.Four) :=
  packedCore last s indC indR T
    (rawGrid indC indR (fun r c => (T r c).1))
    (rawGrid indC indR (fun r c => (T r c).2 % 2^132))
    (rawGrid indC indR (fun r c => (T r c).2 / 2^132))

instance packedPointCost (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) :
    Cost.HasCost (packedPoint last s indC indR T) ⟨if last then 130 else 80,if last then 130 else 80⟩ := by
  cases last <;> unfold packedPoint packedCore <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

instance packedPointMeta (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) :
    Metadata.Facts (packedPoint last s indC indR T) := by
  unfold packedPoint packedCore; infer_instance

theorem packedPoint_checked {aff : Prop} (last : Bool) (s : Wire) (indC : Vector Wire 64) (indR : RowParts 4)
    (T : Fin 32 → Fin 64 → ℕ × ℕ) (hs : aff → Affine s)
    (hC : aff → ∀ c : Fin 64, Affine indC[c]) (hR : aff → RowAffine indR) :
    Shape.Checked aff (packedPoint last s indC indR T)
      (fun res => Limb4Affine res.1.1 ∧ H2Affine res.2.1.1 ∧ ∀ i, Affine (res.2.2 i)) := by
  unfold packedPoint packedCore
  apply Shape.Checked.bind (nestedRows_checked indC indR _ _ hC hR); intro lo hlo
  apply Shape.Checked.bind (nestedRows_checked indC indR _ _ hC hR); intro hi hhi
  apply Shape.Checked.bind (singleRows_checked indC indR _ hC hR); intro d hd
  apply Shape.Checked.bind (signH2_checked _ (d - constWire (2^244),hi.2) hs fun h => ⟨(hd h).sub (Affine.const _),(hhi h).2⟩); intro y hy
  apply Shape.Checked.bind (extra_checked last s indC indR T hs hC hR); intro yt hyt
  exact Shape.Checked.pure _ fun h => ⟨⟨(hlo h).1,(hlo h).2,hhi h⟩,hy h,hyt h⟩


theorem packedPoint_safe {n : ℕ} (last : Bool) {s : Wire} {indC : Vector Wire 64} {indR : RowParts 4}
    (T : Fin 32 → Fin 64 → ℕ × ℕ) (hs : Access.Reads n s)
    (hC : ∀ c : Fin 64, Access.Reads n indC[c]) (hR : RowReads n indR) :
    Access.Safe n (packedPoint last s indC indR T)
      (fun k res => Paired.LiftXReads k res.1 ∧ Paired.LiftYReads k res.2.1 ∧ ∀ i, Access.Reads k (res.2.2 i)) := by
  exact packedCore_safe last T
    (rawGrid indC indR (fun r c => (T r c).1))
    (rawGrid indC indR (fun r c => (T r c).2 % 2^132))
    (rawGrid indC indR (fun r c => (T r c).2 / 2^132)) hs hC hR
    (rawGrid_reads (C:=64) (m:=4) (cols:=indC) (rows:=indR) (fun r c => (T r c).1) hC hR)
    (rawGrid_reads (C:=64) (m:=4) (cols:=indC) (rows:=indR) (fun r c => (T r c).2 % 2^132) hC hR)
    (rawGrid_reads (C:=64) (m:=4) (cols:=indC) (rows:=indR) (fun r c => (T r c).2 / 2^132) hC hR)

theorem packedPoint_sound (env : Environment Host) (last : Bool) (s : Wire) (indC : Vector Wire 64)
    (indR : RowParts 4) (T : Fin 32 → Fin 64 → ℕ × ℕ) (σ : Bool)
    (c : Fin 64) (r : Fin 32) (hC : OneHot env indC c) (hR : RowHot env indR r)
    (hu : (T r c).1 < q) (hv : (T r c).2 < q) (hs : s.eval env = if σ then 1 else 0) :
    soundJudge env (packedPoint last s indC indR T) (fun z =>
      Paired.LiftXAt env z.1 (T r c).1 ∧
      Paired.LiftYAt env z.2.1 (if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ)) ∧
      (last = true → Parts env z.2.2 88 ((if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ) : ℤ) : Fq))) := by
  exact packedCore_sound env last s indC indR T
    (rawGrid indC indR (fun r c => (T r c).1))
    (rawGrid indC indR (fun r c => (T r c).2 % 2^132))
    (rawGrid indC indR (fun r c => (T r c).2 / 2^132)) σ c r hC hR hu hv hs
    (rawGrid_eval (C:=64) (m:=4) (cols:=indC) (rows:=indR) (c:=c) (r:=r) (fun r c => (T r c).1) hC hR)
    (rawGrid_eval (C:=64) (m:=4) (cols:=indC) (rows:=indR) (c:=c) (r:=r) (fun r c => (T r c).2 % 2^132) hC hR)
    (rawGrid_eval (C:=64) (m:=4) (cols:=indC) (rows:=indR) (c:=c) (r:=r) (fun r c => (T r c).2 / 2^132) hC hR)

theorem packedPoint_complete (env : ProverEnvironment Host) (last : Bool) (s : Wire) (indC : Vector Wire 64)
    (indR : RowParts 4) (T : Fin 32 → Fin 64 → ℕ × ℕ) (σ : Bool)
    (c : Fin 64) (r : Fin 32) (hC : OneHot env.toEnvironment indC c) (hR : RowHot env.toEnvironment indR r)
    (hu : (T r c).1 < q) (hv : (T r c).2 < q) (hs : s.eval env.toEnvironment = if σ then 1 else 0) :
    completeJudge env (packedPoint last s indC indR T) (fun z =>
      Paired.LiftXAt env.toEnvironment z.1 (T r c).1 ∧
      Paired.LiftYAt env.toEnvironment z.2.1 (if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ)) ∧
      (last = true → Parts env.toEnvironment z.2.2 88 ((if σ then ((T r c).2:ℤ) else -((T r c).2:ℤ) : ℤ) : Fq))) := by
  exact packedCore_complete env last s indC indR T
    (rawGrid indC indR (fun r c => (T r c).1))
    (rawGrid indC indR (fun r c => (T r c).2 % 2^132))
    (rawGrid indC indR (fun r c => (T r c).2 / 2^132)) σ c r hC hR hu hv hs
    (rawGrid_eval (C:=64) (m:=4) (cols:=indC) (rows:=indR) (c:=c) (r:=r) (fun r c => (T r c).1) hC hR)
    (rawGrid_eval (C:=64) (m:=4) (cols:=indC) (rows:=indR) (c:=c) (r:=r) (fun r c => (T r c).2 % 2^132) hC hR)
    (rawGrid_eval (C:=64) (m:=4) (cols:=indC) (rows:=indR) (c:=c) (r:=r) (fun r c => (T r c).2 / 2^132) hC hR)

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed12
