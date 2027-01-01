import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.LastRequestPadding
import Solution.BabyJubJubScalarMulGF2.LastRequestTableDuplicates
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
import Solution.BabyJubJubScalarMulGF2.SparseCorrectionsMetadata
import Solution.BabyJubJubScalarMulGF2.SparseGrid
import Solution.BabyJubJubScalarMulGF2.WeierTable17

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-! Generic correction schedule: allocate selected kept products once and
reconstruct the 39-coordinate correction vector from them and constants. -/

def corrSelect {n : Nat} (w : Word 39) (sel : Vector (Fin 39) n) : Word n :=
  Vector.ofFn fun i => w[sel[i]]

def corrReconstruct {n : Nat} (q : Word n) (rec : Vector (Option (Fin n)) 39) : Word 39 :=
  Vector.ofFn fun j => match rec[j] with
    | some i => q[i]
    | none => (0 : Wire)

def corrReconValue {n : Nat} (sel : Vector (Fin 39) n) (rec : Vector (Option (Fin n)) 39)
    (L R : Word 39) (env : Environment K) (j : Fin 39) : K :=
  match rec[j.val] with
    | some i => L[sel[i]].eval env * R[sel[i]].eval env
    | none => 0

def scheduledCorrection {n : Nat} (sel : Vector (Fin 39) n)
    (rec : Vector (Option (Fin n)) 39) (L R : Word 39) : Circuit K (Word 39) := do
  let q ← colAnd (corrSelect L sel) (corrSelect R sel)
  pure (corrReconstruct q rec)

theorem corrSelect_law {Q : Wire → Prop} {n : Nat} (w : Word 39)
    (sel : Vector (Fin 39) n) (h : WordQ Q w) : WordQ Q (corrSelect w sel) := by
  intro i hi
  simp only [corrSelect, Vector.getElem_ofFn]
  exact h _ (sel[i].isLt)

theorem corrReconstruct_law {Q : Wire → Prop} {n : Nat} (L : WireLaw Q)
    (q : Word n) (rec : Vector (Option (Fin n)) 39) (hq : WordQ Q q) :
    WordQ Q (corrReconstruct q rec) := by
  intro j hj
  simp only [corrReconstruct, Vector.getElem_ofFn]
  cases rec[j] with
  | none => exact L.const 0
  | some i => exact hq _ i.isLt

theorem scheduledCorrection_cost {n : Nat} (sel : Vector (Fin 39) n)
    (rec : Vector (Option (Fin n)) 39) (L R : Word 39) :
    CostIs (scheduledCorrection sel rec L R) ⟨n, n⟩ := by
  unfold scheduledCorrection
  exact costIs_eq (CostIs.bind (colAnd_cost _ _) fun _ => CostIs.pure _) rfl

theorem scheduledCorrection_elab {n : Nat} (sel : Vector (Fin 39) n)
    (rec : Vector (Option (Fin n)) 39) (L R : Word 39) :
    ElabSpec (scheduledCorrection sel rec L R) n := by
  unfold scheduledCorrection
  exact (ElabSpec.bind (colAnd_elab _ _) fun _ => ElabSpec.pure _).eq (by omega)

theorem scheduledCorrection_checked {aff : Prop} {n : Nat} (sel : Vector (Fin 39) n)
    (rec : Vector (Option (Fin n)) 39) (L R : Word 39)
    (hL : aff → WordQ Affine L) (hR : aff → WordQ Affine R) :
    Checked aff (scheduledCorrection sel rec L R) GF2Core.AffineW := by
  unfold scheduledCorrection
  refine Checked.bind (colAnd_checked _ _
    (fun h => corrSelect_law _ sel (hL h))
    (fun h => corrSelect_law _ sel (hR h))) fun q hq => ?_
  exact Checked.pure _ (fun h => corrReconstruct_law affineLaw q rec (hq h))

theorem scheduledCorrection_safe {n k : Nat} (sel : Vector (Fin 39) n)
    (rec : Vector (Option (Fin n)) 39) (L R : Word 39)
    (hL : ReadsW k L) (hR : ReadsW k R) :
    Safe k (scheduledCorrection sel rec L R) (fun m w => ReadsW m w) := by
  unfold scheduledCorrection
  refine Safe.bind (colAnd_safe _ _
    (corrSelect_law _ sel hL) (corrSelect_law _ sel hR)) fun p hp q hq => ?_
  exact Safe.pure _ (fun m hm => corrReconstruct_law (readsLaw m) q rec (readsW_mono hq hm))

theorem scheduledCorrection_sound (env : Environment K) {n : Nat}
    (sel : Vector (Fin 39) n) (rec : Vector (Option (Fin n)) 39) (L R : Word 39)
    (excl : List Nat)
    (hrecon : ∀ j : Fin 39, j.val ∉ excl →
      corrReconValue sel rec L R env j = L[j.val].eval env * R[j.val].eval env) :
    soundJudge env (scheduledCorrection sel rec L R)
      (fun out => ∀ j (hj : j < 39), j ∉ excl → out[j].eval env = L[j].eval env * R[j].eval env) := by
  unfold scheduledCorrection
  apply soundJudge.bind (colAnd_sound env _ _)
  intro q hq
  apply soundJudge.pure
  intro j hj hjex
  have hr := hrecon ⟨j, hj⟩ hjex
  unfold corrReconValue at hr
  simp only [corrReconstruct, Vector.getElem_ofFn]
  cases hrec : rec[j] with
  | none =>
      simp only [hrec, Expression.eval] at hr ⊢
      exact hr
  | some i =>
      simp only [hrec] at hr ⊢
      change Expression.eval env q[i.val] = _
      rw [hq i.val i.isLt]
      simp only [corrSelect, Vector.getElem_ofFn] at hr ⊢
      exact hr

theorem scheduledCorrection_complete (env : ProverEnvironment K) {n : Nat}
    (sel : Vector (Fin 39) n) (rec : Vector (Option (Fin n)) 39) (L R : Word 39)
    (excl : List Nat)
    (hrecon : ∀ j : Fin 39, j.val ∉ excl →
      corrReconValue sel rec L R env.toEnvironment j = L[j.val].eval env.toEnvironment * R[j.val].eval env.toEnvironment) :
    completeJudge env (scheduledCorrection sel rec L R)
      (fun out => ∀ j (hj : j < 39), j ∉ excl → out[j].eval env.toEnvironment = L[j].eval env.toEnvironment * R[j].eval env.toEnvironment) := by
  unfold scheduledCorrection
  apply completeJudge.bind (colAnd_complete env _ _)
  intro q hq
  apply completeJudge.pure
  intro j hj hjex
  have hr := hrecon ⟨j, hj⟩ hjex
  unfold corrReconValue at hr
  simp only [corrReconstruct, Vector.getElem_ofFn]
  cases hrec : rec[j] with
  | none =>
      simp only [hrec, Expression.eval] at hr ⊢
      exact hr
  | some i =>
      simp only [hrec] at hr ⊢
      change Expression.eval env q[i.val] = _
      rw [hq i.val i.isLt]
      simp only [corrSelect, Vector.getElem_ofFn] at hr ⊢
      exact hr

/-! Indexed correction builder. -/

def indexedCorrections (f : Nat → SparsePair → Circuit K (Word 39)) :
    {n : Nat} → Vector SparsePair n → Circuit K (Vector (Word 39) n)
  | 0, _ => pure #v[]
  | n+1, xs => do
    let lo ← indexedCorrections f xs.pop
    let hi ← f n xs[n]
    pure (lo.push hi)

def sumCount (c : Nat → Count) : Nat → Count
  | 0 => Count.zero
  | n+1 => sumCount c n + c n

def sumNat (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumNat c n + c n

theorem indexedCorrections_cost (f : Nat → SparsePair → Circuit K (Word 39))
    (c : Nat → Count) (hf : ∀ i x, CostIs (f i x) (c i)) :
    ∀ {n : Nat} (xs : Vector SparsePair n),
    CostIs (indexedCorrections f xs) (sumCount c n)
  | 0, _ => CostIs.pure _
  | n+1, xs => by
    unfold indexedCorrections
    exact costIs_eq (CostIs.bind (indexedCorrections_cost f c hf xs.pop) fun _ =>
      CostIs.bind (hf n xs[n]) fun _ => CostIs.pure _) (by simp [sumCount, Count.add_zero])

theorem indexedCorrections_elab (f : Nat → SparsePair → Circuit K (Word 39))
    (c : Nat → Nat) (hf : ∀ i x, ElabSpec (f i x) (c i)) :
    ∀ {n : Nat} (xs : Vector SparsePair n),
    ElabSpec (indexedCorrections f xs) (sumNat c n)
  | 0, _ => ElabSpec.pure _
  | n+1, xs => by
    unfold indexedCorrections
    exact (ElabSpec.bind (indexedCorrections_elab f c hf xs.pop) fun _ =>
      ElabSpec.bind (hf n xs[n]) fun _ => ElabSpec.pure _).eq (by simp [sumNat, Nat.add_assoc])

theorem indexedCorrections_sound (env : Environment K)
    (f : Nat → SparsePair → Circuit K (Word 39))
    (P : Nat → SparsePair → Word 39 → Prop) :
    ∀ {n : Nat} (xs : Vector SparsePair n),
    (∀ i (hi : i < n), soundJudge env (f i xs[i]) (P i xs[i])) →
    soundJudge env (indexedCorrections f xs) (fun out => ∀ j (hj : j < n), P j xs[j] out[j])
  | 0, _, _ => soundJudge.pure #v[] (fun _ hj => absurd hj (Nat.not_lt_zero _))
  | n+1, xs, hf => by
    have hfpop : ∀ i (hi : i < n), soundJudge env (f i xs.pop[i]) (P i xs.pop[i]) := by
      intro i hi
      have h := hf i (by omega)
      simpa only [Vector.getElem_pop] using h
    unfold indexedCorrections
    apply soundJudge.bind (indexedCorrections_sound env f P xs.pop hfpop)
    intro lo hlo
    apply soundJudge.bind (hf n (Nat.lt_succ_self n))
    intro top htop
    apply soundJudge.pure
    intro j hj
    by_cases h : j < n
    · rw [Vector.getElem_push_lt h]
      simpa only [Vector.getElem_pop] using hlo j h
    · have : j = n := by omega
      subst j
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using htop

theorem indexedCorrections_complete (env : ProverEnvironment K)
    (f : Nat → SparsePair → Circuit K (Word 39))
    (P : Nat → SparsePair → Word 39 → Prop) :
    ∀ {n : Nat} (xs : Vector SparsePair n),
    (∀ i (hi : i < n), completeJudge env (f i xs[i]) (P i xs[i])) →
    completeJudge env (indexedCorrections f xs) (fun out => ∀ j (hj : j < n), P j xs[j] out[j])
  | 0, _, _ => completeJudge.pure #v[] (fun _ hj => absurd hj (Nat.not_lt_zero _))
  | n+1, xs, hf => by
    have hfpop : ∀ i (hi : i < n), completeJudge env (f i xs.pop[i]) (P i xs.pop[i]) := by
      intro i hi
      have h := hf i (by omega)
      simpa only [Vector.getElem_pop] using h
    unfold indexedCorrections
    apply completeJudge.bind (indexedCorrections_complete env f P xs.pop hfpop)
    intro lo hlo
    apply completeJudge.bind (hf n (Nat.lt_succ_self n))
    intro top htop
    apply completeJudge.pure
    intro j hj
    by_cases h : j < n
    · rw [Vector.getElem_push_lt h]
      simpa only [Vector.getElem_pop] using hlo j h
    · have : j = n := by omega
      subst j
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using htop

theorem indexedCorrections_checked {aff : Prop} (f : Nat → SparsePair → Circuit K (Word 39))
    (hf : ∀ i x, (aff → GF2Core.AffineW x.1) → (aff → GF2Core.AffineW x.2) →
      Checked aff (f i x) GF2Core.AffineW) :
    ∀ {n : Nat} (xs : Vector SparsePair n), (aff → SparsePairsAffine xs) →
      Checked aff (indexedCorrections f xs) SparseWordsAffine
  | 0, _, _ => Checked.pure _ (by intro _ i hi; omega)
  | n+1, xs, hx => by
    have hpop : aff → SparsePairsAffine xs.pop := by
      intro h i hi
      simpa only [Vector.getElem_pop] using hx h i (by omega)
    unfold indexedCorrections
    refine Checked.bind (indexedCorrections_checked f hf xs.pop hpop) fun lo hlo => ?_
    refine Checked.bind (hf n xs[n] (fun h => (hx h n (by omega)).1)
      (fun h => (hx h n (by omega)).2)) fun hi hhi => ?_
    apply Checked.pure
    intro h i hbound
    by_cases hlt : i < n
    · rw [Vector.getElem_push_lt hlt]; exact hlo h i hlt
    · have : i = n := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using hhi h

theorem indexedCorrections_safe (f : Nat → SparsePair → Circuit K (Word 39))
    (hf : ∀ k i x, ReadsW k x.1 → ReadsW k x.2 →
      Safe k (f i x) (fun m w => ReadsW m w)) :
    ∀ {n : Nat} (xs : Vector SparsePair n) {k : Nat}, SparsePairsReads k xs →
      Safe k (indexedCorrections f xs) SparseWordsReads
  | 0, _, _, _ => Safe.pure _ (by intro _ _ i hi; omega)
  | n+1, xs, k, hx => by
    have hpop : SparsePairsReads k xs.pop := by
      intro i hi
      simpa only [Vector.getElem_pop] using hx i (by omega)
    unfold indexedCorrections
    refine Safe.bind (indexedCorrections_safe f hf xs.pop hpop) fun m hm lo hlo => ?_
    refine Safe.bind (hf m n xs[n] (readsW_mono (hx n (by omega)).1 hm)
      (readsW_mono (hx n (by omega)).2 hm)) fun p hp hi hhi => ?_
    apply Safe.pure
    intro q hq i hbound
    by_cases hlt : i < n
    · rw [Vector.getElem_push_lt hlt]; exact readsW_mono (hlo i hlt) (by omega)
    · have : i = n := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using readsW_mono hhi hq

/-! Kept-coordinate conversion helper. -/

theorem innerKeep_prod_index (env : Environment K) (X Y : Word 16) (j : Fin 39) :
    (innerKeep (r47Right X))[j.val].eval env * (innerKeep (r47Right Y))[j.val].eval env =
    (r47Right X)[(innerIndices[j.val]).val].eval env * (r47Right Y)[(innerIndices[j.val]).val].eval env := by
  rw [innerKeep_index, innerKeep_index]

theorem innerKeep_left_prod_index (env : Environment K) (A B : Word 16) (j : Fin 39) :
    (innerKeep (r47Left A))[j.val].eval env * (innerKeep (r47Left B))[j.val].eval env =
    (r47Left A)[(innerIndices[j.val]).val].eval env * (r47Left B)[(innerIndices[j.val]).val].eval env := by
  rw [innerKeep_index, innerKeep_index]

theorem innerKeep_prod_nat (env : Environment K) (X Y : Word 16) (j : Nat) (hj : j < 39) :
    (innerKeep (r47Right X))[j].eval env * (innerKeep (r47Right Y))[j].eval env =
    (r47Right X)[(innerIndices[j]'hj).val].eval env * (r47Right Y)[(innerIndices[j]'hj).val].eval env := by
  simpa using innerKeep_prod_index env X Y ⟨j, hj⟩

theorem innerKeep_left_prod_nat (env : Environment K) (A B : Word 16) (j : Nat) (hj : j < 39) :
    (innerKeep (r47Left A))[j].eval env * (innerKeep (r47Left B))[j].eval env =
    (r47Left A)[(innerIndices[j]'hj).val].eval env * (r47Left B)[(innerIndices[j]'hj).val].eval env := by
  simpa using innerKeep_left_prod_index env A B ⟨j, hj⟩

/-! Request correction: 29 products with final-request padding and one
masked-output coordinate (kept index 30, full index 37) omitted. -/

def req15Excl : List Nat := [30]

def table137Excl : List Nat := [29]

def table274Excl : List Nat := [30]

def tableCorrExcl (i : Nat) : List Nat :=
  if i = 137 then table137Excl else if i = 274 then table274Excl else []

def reqCorrExcl (i : Nat) : List Nat :=
  if i = 15 then req15Excl else []

def requestCorrectionSelect29 : Vector (Fin 39) 29 :=
  #v[0,1,2,3,4,5,6,7,8,11,12,15,16,17,18,20,21,22,23,25,26,28,29,33,34,35,36,37,38]

def requestCorrectionReconstruct29 : Vector (Option (Fin 29)) 39 :=
  #v[some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 8,some 8,
     some 9,some 10,none,none,some 11,some 12,some 13,some 14,none,some 15,some 16,
     some 17,some 18,some 12,some 19,some 20,some 14,some 21,some 22,none,some 8,
     none,some 23,some 24,some 25,some 26,some 27,some 28]

def scheduledRequestCorrection29 (A B : Word 16) : Circuit K (Word 39) :=
  scheduledCorrection requestCorrectionSelect29 requestCorrectionReconstruct29
    (innerKeep (r47Left A)) (innerKeep (r47Left B))

theorem scheduledRequestCorrection29_cost (A B : Word 16) :
    CostIs (scheduledRequestCorrection29 A B) ⟨29,29⟩ :=
  scheduledCorrection_cost _ _ _ _

theorem scheduledRequestCorrection29_elab (A B : Word 16) :
    ElabSpec (scheduledRequestCorrection29 A B) 29 :=
  scheduledCorrection_elab _ _ _ _

theorem scheduledRequestCorrection29_checked {aff : Prop} (A B : Word 16)
    (hA : aff → WordQ Affine A) (hB : aff → WordQ Affine B) :
    Checked aff (scheduledRequestCorrection29 A B) GF2Core.AffineW :=
  scheduledCorrection_checked _ _ _ _
    (fun h => law_innerKeep _ (law_r47Left affineLaw A (hA h)))
    (fun h => law_innerKeep _ (law_r47Left affineLaw B (hB h)))

theorem scheduledRequestCorrection29_safe {n : Nat} (A B : Word 16)
    (hA : ReadsW n A) (hB : ReadsW n B) :
    Safe n (scheduledRequestCorrection29 A B) (fun m w => ReadsW m w) :=
  scheduledCorrection_safe _ _ _ _
    (law_innerKeep _ (law_r47Left (readsLaw n) A hA))
    (law_innerKeep _ (law_r47Left (readsLaw n) B hB))

theorem finalRequest_correction_zero_generic (env : Environment K) (A B : Word 16)
    (ha : ∀ i : Fin 16, 12 ≤ i.val → A[i.val].eval env = 0)
    (hb : ∀ i : Fin 16, 12 ≤ i.val → B[i.val].eval env = 0)
    (hb3 : B[3].eval env = 0) :
    ∀ j : Fin 47, j.val = 13 ∨ j.val = 14 ∨ j.val = 22 ∨ j.val = 40 →
    (r47Left A)[j.val].eval env * (r47Left B)[j.val].eval env = 0 := by
  intro j hj
  have ha12 := ha 12 (by decide)
  have ha13 := ha 13 (by decide)
  have ha14 := ha 14 (by decide)
  have ha15 := ha 15 (by decide)
  have hb12 := hb 12 (by decide)
  have hb14 := hb 14 (by decide)
  have hb15 := hb 15 (by decide)
  change A[12].eval env = 0 at ha12
  change A[13].eval env = 0 at ha13
  change A[14].eval env = 0 at ha14
  change A[15].eval env = 0 at ha15
  change B[12].eval env = 0 at hb12
  change B[14].eval env = 0 at hb14
  change B[15].eval env = 0 at hb15
  change B[3].eval env = 0 at hb3
  rcases hj with h | h | h | h <;>
    simp (config := { decide := true }) only [h, r47Left, Vector.getElem_ofFn, ↓reduceIte,
      Expression.eval, ha12, ha13, ha14, ha15, hb3, hb12, hb14, hb15,
      zero_add, add_zero, zero_mul, mul_zero]

theorem finalRequest_correction_duplicates_generic (env : Environment K) (A B : Word 16)
    (ha : ∀ i : Fin 16, 12 ≤ i.val → A[i.val].eval env = 0)
    (hb : ∀ i : Fin 16, 12 ≤ i.val → B[i.val].eval env = 0)
    (hbm : ∀ i : Fin 16, i.val % 4 = 3 → B[i.val].eval env = 0) :
    let r := fun j : Fin 47 => (r47Left A)[j.val].eval env * (r47Left B)[j.val].eval env
    r 8 = r 38 ∧ r 9 = r 38 ∧ r 10 = r 38 ∧ r 18 = r 28 ∧ r 21 = r 33 := by
  dsimp only
  have ha12 := ha 12 (by decide)
  have ha13 := ha 13 (by decide)
  have ha14 := ha 14 (by decide)
  have ha15 := ha 15 (by decide)
  have hb12 := hb 12 (by decide)
  have hb13 := hb 13 (by decide)
  have hb14 := hb 14 (by decide)
  have hb15 := hb 15 (by decide)
  have hb3 := hbm 3 (by decide)
  have hb7 := hbm 7 (by decide)
  have hb11 := hbm 11 (by decide)
  change A[12].eval env = 0 at ha12
  change A[13].eval env = 0 at ha13
  change A[14].eval env = 0 at ha14
  change A[15].eval env = 0 at ha15
  change B[12].eval env = 0 at hb12
  change B[13].eval env = 0 at hb13
  change B[14].eval env = 0 at hb14
  change B[15].eval env = 0 at hb15
  change B[3].eval env = 0 at hb3
  change B[7].eval env = 0 at hb7
  change B[11].eval env = 0 at hb11
  simp (config := { decide := true }) only [r47Left, Vector.getElem_ofFn, ↓reduceIte,
    Expression.eval, ha12, ha13, ha14, ha15, hb3, hb7, hb11, hb12, hb13, hb14, hb15,
    zero_add, add_zero, true_and]

theorem request29_recon (env : Environment K) (A B : Word 16)
    (h13 : (innerKeep (r47Left A))[13].eval env * (innerKeep (r47Left B))[13].eval env = 0)
    (h14 : (innerKeep (r47Left A))[14].eval env * (innerKeep (r47Left B))[14].eval env = 0)
    (h19 : (innerKeep (r47Left A))[19].eval env * (innerKeep (r47Left B))[19].eval env = 0)
    (h32 : (innerKeep (r47Left A))[32].eval env * (innerKeep (r47Left B))[32].eval env = 0)
    (h9 : (innerKeep (r47Left A))[9].eval env * (innerKeep (r47Left B))[9].eval env =
          (innerKeep (r47Left A))[8].eval env * (innerKeep (r47Left B))[8].eval env)
    (h10 : (innerKeep (r47Left A))[10].eval env * (innerKeep (r47Left B))[10].eval env =
           (innerKeep (r47Left A))[8].eval env * (innerKeep (r47Left B))[8].eval env)
    (h24 : (innerKeep (r47Left A))[24].eval env * (innerKeep (r47Left B))[24].eval env =
           (innerKeep (r47Left A))[16].eval env * (innerKeep (r47Left B))[16].eval env)
    (h27 : (innerKeep (r47Left A))[27].eval env * (innerKeep (r47Left B))[27].eval env =
           (innerKeep (r47Left A))[18].eval env * (innerKeep (r47Left B))[18].eval env)
    (h31 : (innerKeep (r47Left A))[31].eval env * (innerKeep (r47Left B))[31].eval env =
           (innerKeep (r47Left A))[8].eval env * (innerKeep (r47Left B))[8].eval env) :
    ∀ j : Fin 39, j.val ∉ req15Excl →
      corrReconValue requestCorrectionSelect29 requestCorrectionReconstruct29
        (innerKeep (r47Left A)) (innerKeep (r47Left B)) env j =
      (innerKeep (r47Left A))[j.val].eval env * (innerKeep (r47Left B))[j.val].eval env := by
  intro j hj
  fin_cases j <;> simp [req15Excl] at hj <;>
    simp [corrReconValue, requestCorrectionReconstruct29, requestCorrectionSelect29,
      h9, h10, h24, h27, h31, h13, h14, h19, h32]

theorem scheduledRequestCorrection29_sound (env : Environment K) (A B : Word 16)
    (ha : ∀ i : Fin 16, 12 ≤ i.val → A[i.val].eval env = 0)
    (hb : ∀ i : Fin 16, 12 ≤ i.val → B[i.val].eval env = 0)
    (hbm : ∀ i : Fin 16, i.val % 4 = 3 → B[i.val].eval env = 0) :
    soundJudge env (scheduledRequestCorrection29 A B)
      (fun q => ∀ i (hi : i < 39), i ∉ req15Excl →
        q[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env) := by
  apply scheduledCorrection_sound (excl := req15Excl)
  intro j hj
  have hz := finalRequest_correction_zero_generic env A B ha hb (hbm 3 (by decide))
  have hd := finalRequest_correction_duplicates_generic env A B ha hb hbm
  have hz13 : (innerKeep (r47Left A))[13].eval env * (innerKeep (r47Left B))[13].eval env = 0 := by
    rw [innerKeep_left_prod_nat env A B 13 (by decide)]
    exact hz 13 (by decide)
  have hz14 : (innerKeep (r47Left A))[14].eval env * (innerKeep (r47Left B))[14].eval env = 0 := by
    rw [innerKeep_left_prod_nat env A B 14 (by decide)]
    exact hz 14 (by decide)
  have hz19 : (innerKeep (r47Left A))[19].eval env * (innerKeep (r47Left B))[19].eval env = 0 := by
    rw [innerKeep_left_prod_nat env A B 19 (by decide)]
    exact hz 22 (by decide)
  have hz32 : (innerKeep (r47Left A))[32].eval env * (innerKeep (r47Left B))[32].eval env = 0 := by
    rw [innerKeep_left_prod_nat env A B 32 (by decide)]
    exact hz 40 (by decide)
  have h9 : (innerKeep (r47Left A))[9].eval env * (innerKeep (r47Left B))[9].eval env =
      (innerKeep (r47Left A))[8].eval env * (innerKeep (r47Left B))[8].eval env := by
    rw [innerKeep_left_prod_nat env A B 9 (by decide), innerKeep_left_prod_nat env A B 8 (by decide)]
    exact hd.2.1.trans hd.1.symm
  have h10 : (innerKeep (r47Left A))[10].eval env * (innerKeep (r47Left B))[10].eval env =
      (innerKeep (r47Left A))[8].eval env * (innerKeep (r47Left B))[8].eval env := by
    rw [innerKeep_left_prod_nat env A B 10 (by decide), innerKeep_left_prod_nat env A B 8 (by decide)]
    exact hd.2.2.1.trans hd.1.symm
  have h24 : (innerKeep (r47Left A))[24].eval env * (innerKeep (r47Left B))[24].eval env =
      (innerKeep (r47Left A))[16].eval env * (innerKeep (r47Left B))[16].eval env := by
    rw [innerKeep_left_prod_nat env A B 24 (by decide), innerKeep_left_prod_nat env A B 16 (by decide)]
    exact hd.2.2.2.1.symm
  have h27 : (innerKeep (r47Left A))[27].eval env * (innerKeep (r47Left B))[27].eval env =
      (innerKeep (r47Left A))[18].eval env * (innerKeep (r47Left B))[18].eval env := by
    rw [innerKeep_left_prod_nat env A B 27 (by decide), innerKeep_left_prod_nat env A B 18 (by decide)]
    exact hd.2.2.2.2.symm
  have h31 : (innerKeep (r47Left A))[31].eval env * (innerKeep (r47Left B))[31].eval env =
      (innerKeep (r47Left A))[8].eval env * (innerKeep (r47Left B))[8].eval env := by
    rw [innerKeep_left_prod_nat env A B 31 (by decide), innerKeep_left_prod_nat env A B 8 (by decide)]
    exact hd.1.symm
  exact request29_recon env A B hz13 hz14 hz19 hz32 h9 h10 h24 h27 h31 j hj

theorem scheduledRequestCorrection29_complete (env : ProverEnvironment K) (A B : Word 16)
    (ha : ∀ i : Fin 16, 12 ≤ i.val → A[i.val].eval env.toEnvironment = 0)
    (hb : ∀ i : Fin 16, 12 ≤ i.val → B[i.val].eval env.toEnvironment = 0)
    (hbm : ∀ i : Fin 16, i.val % 4 = 3 → B[i.val].eval env.toEnvironment = 0) :
    completeJudge env (scheduledRequestCorrection29 A B)
      (fun q => ∀ i (hi : i < 39), i ∉ req15Excl →
        q[i].eval env.toEnvironment = (innerKeep (r47Left A))[i].eval env.toEnvironment * (innerKeep (r47Left B))[i].eval env.toEnvironment) := by
  apply scheduledCorrection_complete (excl := req15Excl)
  intro j hj
  have hz := finalRequest_correction_zero_generic env.toEnvironment A B ha hb (hbm 3 (by decide))
  have hd := finalRequest_correction_duplicates_generic env.toEnvironment A B ha hb hbm
  have hz13 : (innerKeep (r47Left A))[13].eval env.toEnvironment * (innerKeep (r47Left B))[13].eval env.toEnvironment = 0 := by
    rw [innerKeep_left_prod_nat env.toEnvironment A B 13 (by decide)]
    exact hz 13 (by decide)
  have hz14 : (innerKeep (r47Left A))[14].eval env.toEnvironment * (innerKeep (r47Left B))[14].eval env.toEnvironment = 0 := by
    rw [innerKeep_left_prod_nat env.toEnvironment A B 14 (by decide)]
    exact hz 14 (by decide)
  have hz19 : (innerKeep (r47Left A))[19].eval env.toEnvironment * (innerKeep (r47Left B))[19].eval env.toEnvironment = 0 := by
    rw [innerKeep_left_prod_nat env.toEnvironment A B 19 (by decide)]
    exact hz 22 (by decide)
  have hz32 : (innerKeep (r47Left A))[32].eval env.toEnvironment * (innerKeep (r47Left B))[32].eval env.toEnvironment = 0 := by
    rw [innerKeep_left_prod_nat env.toEnvironment A B 32 (by decide)]
    exact hz 40 (by decide)
  have h9 : (innerKeep (r47Left A))[9].eval env.toEnvironment * (innerKeep (r47Left B))[9].eval env.toEnvironment =
      (innerKeep (r47Left A))[8].eval env.toEnvironment * (innerKeep (r47Left B))[8].eval env.toEnvironment := by
    rw [innerKeep_left_prod_nat env.toEnvironment A B 9 (by decide), innerKeep_left_prod_nat env.toEnvironment A B 8 (by decide)]
    exact hd.2.1.trans hd.1.symm
  have h10 : (innerKeep (r47Left A))[10].eval env.toEnvironment * (innerKeep (r47Left B))[10].eval env.toEnvironment =
      (innerKeep (r47Left A))[8].eval env.toEnvironment * (innerKeep (r47Left B))[8].eval env.toEnvironment := by
    rw [innerKeep_left_prod_nat env.toEnvironment A B 10 (by decide), innerKeep_left_prod_nat env.toEnvironment A B 8 (by decide)]
    exact hd.2.2.1.trans hd.1.symm
  have h24 : (innerKeep (r47Left A))[24].eval env.toEnvironment * (innerKeep (r47Left B))[24].eval env.toEnvironment =
      (innerKeep (r47Left A))[16].eval env.toEnvironment * (innerKeep (r47Left B))[16].eval env.toEnvironment := by
    rw [innerKeep_left_prod_nat env.toEnvironment A B 24 (by decide), innerKeep_left_prod_nat env.toEnvironment A B 16 (by decide)]
    exact hd.2.2.2.1.symm
  have h27 : (innerKeep (r47Left A))[27].eval env.toEnvironment * (innerKeep (r47Left B))[27].eval env.toEnvironment =
      (innerKeep (r47Left A))[18].eval env.toEnvironment * (innerKeep (r47Left B))[18].eval env.toEnvironment := by
    rw [innerKeep_left_prod_nat env.toEnvironment A B 27 (by decide), innerKeep_left_prod_nat env.toEnvironment A B 18 (by decide)]
    exact hd.2.2.2.2.symm
  have h31 : (innerKeep (r47Left A))[31].eval env.toEnvironment * (innerKeep (r47Left B))[31].eval env.toEnvironment =
      (innerKeep (r47Left A))[8].eval env.toEnvironment * (innerKeep (r47Left B))[8].eval env.toEnvironment := by
    rw [innerKeep_left_prod_nat env.toEnvironment A B 31 (by decide), innerKeep_left_prod_nat env.toEnvironment A B 8 (by decide)]
    exact hd.1.symm
  exact request29_recon env.toEnvironment A B hz13 hz14 hz19 hz32 h9 h10 h24 h27 h31 j hj

/-! Table correction schedules. -/

theorem table137_kept_zero_generic (env : Environment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 1 → X[i.val].eval env = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 1 → Y[i.val].eval env = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env = 0) :
    ∀ j : Fin 47, j.val = 14 ∨ j.val = 18 ∨ j.val = 28 ∨ j.val = 46 →
    (r47Right X)[j.val].eval env * (r47Right Y)[j.val].eval env = 0 := by
  intro j hj
  have hx1 := hx 1 (by decide)
  have hy1 := hy 1 (by decide)
  have hx5 := hx 5 (by decide)
  have hy5 := hy 5 (by decide)
  have hx9 := hx 9 (by decide)
  have hy9 := hy 9 (by decide)
  have hx13 := hx 13 (by decide)
  have hy13 := hy 13 (by decide)
  have hy12 := hytail 12 (by decide)
  have hy14 := hytail 14 (by decide)
  have hy15 := hytail 15 (by decide)
  change X[1].eval env = 0 at hx1
  change Y[1].eval env = 0 at hy1
  change X[5].eval env = 0 at hx5
  change Y[5].eval env = 0 at hy5
  change X[9].eval env = 0 at hx9
  change Y[9].eval env = 0 at hy9
  change X[13].eval env = 0 at hx13
  change Y[13].eval env = 0 at hy13
  change Y[12].eval env = 0 at hy12
  change Y[14].eval env = 0 at hy14
  change Y[15].eval env = 0 at hy15
  rcases hj with h | h | h | h <;>
    simp (config := { decide := true }) only [h, r47Right, Vector.getElem_ofFn, ↓reduceIte,
      Expression.eval, hx1, hy1, hx5, hy5, hx9, hy9, hx13, hy13, hy12, hy14, hy15,
      zero_add, add_zero, zero_mul, mul_zero]

theorem table274_kept_zero_generic (env : Environment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 3 → X[i.val].eval env = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 3 → Y[i.val].eval env = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env = 0) :
    ∀ j : Fin 47, j.val = 27 ∨ j.val = 31 ∨ j.val = 35 ∨ j.val = 42 →
    (r47Right X)[j.val].eval env * (r47Right Y)[j.val].eval env = 0 := by
  intro j hj
  have hx3 := hx 3 (by decide)
  have hy3 := hy 3 (by decide)
  have hx7 := hx 7 (by decide)
  have hy7 := hy 7 (by decide)
  have hx11 := hx 11 (by decide)
  have hy11 := hy 11 (by decide)
  have hx15 := hx 15 (by decide)
  have hy15 := hy 15 (by decide)
  have hy12 := hytail 12 (by decide)
  have hy13 := hytail 13 (by decide)
  have hy14 := hytail 14 (by decide)
  change X[3].eval env = 0 at hx3
  change Y[3].eval env = 0 at hy3
  change X[7].eval env = 0 at hx7
  change Y[7].eval env = 0 at hy7
  change X[11].eval env = 0 at hx11
  change Y[11].eval env = 0 at hy11
  change X[15].eval env = 0 at hx15
  change Y[15].eval env = 0 at hy15
  change Y[12].eval env = 0 at hy12
  change Y[13].eval env = 0 at hy13
  change Y[14].eval env = 0 at hy14
  rcases hj with h | h | h | h <;>
    simp (config := { decide := true }) only [h, r47Right, Vector.getElem_ofFn, ↓reduceIte,
      Expression.eval, hx3, hy3, hx7, hy7, hx11, hy11, hx15, hy15, hy12, hy13, hy14,
      zero_add, add_zero, zero_mul, mul_zero]

theorem table283_kept_zero_generic (env : Environment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 2 ∨ i.val % 4 = 3 → X[i.val].eval env = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 2 ∨ i.val % 4 = 3 → Y[i.val].eval env = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env = 0) :
    ∀ j : Fin 47, j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨
      j.val = 27 ∨ j.val = 31 ∨ j.val = 33 ∨ j.val = 35 ∨ j.val = 41 ∨
      j.val = 42 ∨ j.val = 43 →
    (r47Right X)[j.val].eval env * (r47Right Y)[j.val].eval env = 0 := by
  intro j hj
  have hx2 := hx 2 (by decide); have hy2 := hy 2 (by decide)
  have hx3 := hx 3 (by decide); have hy3 := hy 3 (by decide)
  have hx6 := hx 6 (by decide); have hy6 := hy 6 (by decide)
  have hx7 := hx 7 (by decide); have hy7 := hy 7 (by decide)
  have hx10 := hx 10 (by decide); have hy10 := hy 10 (by decide)
  have hx11 := hx 11 (by decide); have hy11 := hy 11 (by decide)
  have hx14 := hx 14 (by decide); have hy14 := hy 14 (by decide)
  have hx15 := hx 15 (by decide); have hy15 := hy 15 (by decide)
  have hy12 := hytail 12 (by decide)
  have hy13 := hytail 13 (by decide)
  change X[2].eval env = 0 at hx2; change Y[2].eval env = 0 at hy2
  change X[3].eval env = 0 at hx3; change Y[3].eval env = 0 at hy3
  change X[6].eval env = 0 at hx6; change Y[6].eval env = 0 at hy6
  change X[7].eval env = 0 at hx7; change Y[7].eval env = 0 at hy7
  change X[10].eval env = 0 at hx10; change Y[10].eval env = 0 at hy10
  change X[11].eval env = 0 at hx11; change Y[11].eval env = 0 at hy11
  change X[14].eval env = 0 at hx14; change Y[14].eval env = 0 at hy14
  change X[15].eval env = 0 at hx15; change Y[15].eval env = 0 at hy15
  change Y[12].eval env = 0 at hy12
  change Y[13].eval env = 0 at hy13
  rcases hj with h | h | h | h | h | h | h | h | h | h | h <;>
    simp (config := { decide := true }) only [h, r47Right, Vector.getElem_ofFn, ↓reduceIte,
      Expression.eval, hx2, hy2, hx3, hy3, hx6, hy6, hx7, hy7, hx10, hy10, hx11, hy11,
      hx14, hy14, hx15, hy15, hy12, hy13, zero_add, add_zero, zero_mul, mul_zero]

def table137Select29 : Vector (Fin 39) 29 :=
  #v[0,1,2,3,4,5,7,8,10,11,13,15,17,18,19,20,21,22,23,26,27,28,30,31,33,34,35,36,37]

def table137Reconstruct29 : Vector (Option (Fin 29)) 39 :=
  #v[some 0,some 1,some 2,some 3,some 4,some 5,some 0,some 6,some 7,some 0,some 8,
     some 9,some 0,some 10,none,some 11,none,some 12,some 13,some 14,some 15,some 16,
     some 17,some 18,none,some 17,some 19,some 20,some 21,none,some 22,some 23,some 14,
     some 24,some 25,some 26,some 27,some 28,none]

def table274Select29 : Vector (Fin 39) 29 :=
  #v[0,1,2,3,4,5,6,8,9,10,11,12,13,14,16,17,19,20,21,22,24,26,27,29,32,33,35,37,38]

def table274Reconstruct29 : Vector (Option (Fin 29)) 39 :=
  #v[some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 1,some 7,some 8,some 9,
     some 10,some 11,some 12,some 13,some 1,some 14,some 15,some 15,some 16,some 17,
     some 18,some 19,none,some 20,none,some 21,some 22,none,some 23,none,some 1,
     some 24,some 25,none,some 26,some 14,some 27,some 28]

def table283Select18 : Vector (Fin 39) 18 :=
  #v[0,1,2,3,5,6,9,10,12,13,16,21,22,24,26,29,32,37]

def table283Reconstruct18 : Vector (Option (Fin 18)) 39 :=
  #v[some 0,some 1,some 2,some 3,some 2,some 4,some 5,some 1,some 2,some 6,some 7,
     some 2,some 8,some 9,some 9,some 1,some 10,none,none,none,none,some 11,some 12,
     none,some 13,none,some 14,none,none,some 15,some 13,some 1,some 16,none,none,
     none,some 10,some 17,some 14]

def scheduledTable137 (X Y : Word 16) : Circuit K (Word 39) :=
  scheduledCorrection table137Select29 table137Reconstruct29
    (innerKeep (r47Right X)) (innerKeep (r47Right Y))

def scheduledTable274 (X Y : Word 16) : Circuit K (Word 39) :=
  scheduledCorrection table274Select29 table274Reconstruct29
    (innerKeep (r47Right X)) (innerKeep (r47Right Y))

def scheduledTable283 (X Y : Word 16) : Circuit K (Word 39) :=
  scheduledCorrection table283Select18 table283Reconstruct18
    (innerKeep (r47Right X)) (innerKeep (r47Right Y))

theorem scheduledTable137_cost (X Y : Word 16) : CostIs (scheduledTable137 X Y) ⟨29,29⟩ :=
  scheduledCorrection_cost _ _ _ _
theorem scheduledTable137_elab (X Y : Word 16) : ElabSpec (scheduledTable137 X Y) 29 :=
  scheduledCorrection_elab _ _ _ _
theorem scheduledTable137_checked {aff : Prop} (X Y : Word 16)
    (hX : aff → WordQ Affine X) (hY : aff → WordQ Affine Y) :
    Checked aff (scheduledTable137 X Y) GF2Core.AffineW :=
  scheduledCorrection_checked _ _ _ _
    (fun h => law_innerKeep _ (law_r47Right affineLaw X (hX h)))
    (fun h => law_innerKeep _ (law_r47Right affineLaw Y (hY h)))
theorem scheduledTable137_safe {n : Nat} (X Y : Word 16)
    (hX : ReadsW n X) (hY : ReadsW n Y) :
    Safe n (scheduledTable137 X Y) (fun m w => ReadsW m w) :=
  scheduledCorrection_safe _ _ _ _
    (law_innerKeep _ (law_r47Right (readsLaw n) X hX))
    (law_innerKeep _ (law_r47Right (readsLaw n) Y hY))

theorem scheduledTable274_cost (X Y : Word 16) : CostIs (scheduledTable274 X Y) ⟨29,29⟩ :=
  scheduledCorrection_cost _ _ _ _
theorem scheduledTable274_elab (X Y : Word 16) : ElabSpec (scheduledTable274 X Y) 29 :=
  scheduledCorrection_elab _ _ _ _
theorem scheduledTable274_checked {aff : Prop} (X Y : Word 16)
    (hX : aff → WordQ Affine X) (hY : aff → WordQ Affine Y) :
    Checked aff (scheduledTable274 X Y) GF2Core.AffineW :=
  scheduledCorrection_checked _ _ _ _
    (fun h => law_innerKeep _ (law_r47Right affineLaw X (hX h)))
    (fun h => law_innerKeep _ (law_r47Right affineLaw Y (hY h)))
theorem scheduledTable274_safe {n : Nat} (X Y : Word 16)
    (hX : ReadsW n X) (hY : ReadsW n Y) :
    Safe n (scheduledTable274 X Y) (fun m w => ReadsW m w) :=
  scheduledCorrection_safe _ _ _ _
    (law_innerKeep _ (law_r47Right (readsLaw n) X hX))
    (law_innerKeep _ (law_r47Right (readsLaw n) Y hY))

theorem scheduledTable283_cost (X Y : Word 16) : CostIs (scheduledTable283 X Y) ⟨18,18⟩ :=
  scheduledCorrection_cost _ _ _ _
theorem scheduledTable283_elab (X Y : Word 16) : ElabSpec (scheduledTable283 X Y) 18 :=
  scheduledCorrection_elab _ _ _ _
theorem scheduledTable283_checked {aff : Prop} (X Y : Word 16)
    (hX : aff → WordQ Affine X) (hY : aff → WordQ Affine Y) :
    Checked aff (scheduledTable283 X Y) GF2Core.AffineW :=
  scheduledCorrection_checked _ _ _ _
    (fun h => law_innerKeep _ (law_r47Right affineLaw X (hX h)))
    (fun h => law_innerKeep _ (law_r47Right affineLaw Y (hY h)))
theorem scheduledTable283_safe {n : Nat} (X Y : Word 16)
    (hX : ReadsW n X) (hY : ReadsW n Y) :
    Safe n (scheduledTable283 X Y) (fun m w => ReadsW m w) :=
  scheduledCorrection_safe _ _ _ _
    (law_innerKeep _ (law_r47Right (readsLaw n) X hX))
    (law_innerKeep _ (law_r47Right (readsLaw n) Y hY))

theorem table137_recon (env : Environment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 1 → X[i.val].eval env = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 1 → Y[i.val].eval env = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env = 0) :
    ∀ j : Fin 39, j.val ∉ table137Excl →
      corrReconValue table137Select29 table137Reconstruct29 (innerKeep (r47Right X)) (innerKeep (r47Right Y)) env j =
      (innerKeep (r47Right X))[j.val].eval env * (innerKeep (r47Right Y))[j.val].eval env := by
  have hd := table137_correction_duplicates env X Y hx hy hytail
  have hz := table137_kept_zero_generic env X Y hx hy hytail
  have hz14 : (innerKeep (r47Right X))[14].eval env * (innerKeep (r47Right Y))[14].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 14 (by decide)]
    exact hz 14 (by decide)
  have hz16 : (innerKeep (r47Right X))[16].eval env * (innerKeep (r47Right Y))[16].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 16 (by decide)]
    exact hz 18 (by decide)
  have hz24 : (innerKeep (r47Right X))[24].eval env * (innerKeep (r47Right Y))[24].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 24 (by decide)]
    exact hz 28 (by decide)
  have hz38 : (innerKeep (r47Right X))[38].eval env * (innerKeep (r47Right Y))[38].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 38 (by decide)]
    exact hz 46 (by decide)
  have h6 : (innerKeep (r47Right X))[6].eval env * (innerKeep (r47Right Y))[6].eval env =
      (innerKeep (r47Right X))[0].eval env * (innerKeep (r47Right Y))[0].eval env := by
    rw [innerKeep_prod_nat env X Y 6 (by decide), innerKeep_prod_nat env X Y 0 (by decide)]
    exact hd.1.symm
  have h9 : (innerKeep (r47Right X))[9].eval env * (innerKeep (r47Right Y))[9].eval env =
      (innerKeep (r47Right X))[0].eval env * (innerKeep (r47Right Y))[0].eval env := by
    rw [innerKeep_prod_nat env X Y 9 (by decide), innerKeep_prod_nat env X Y 0 (by decide)]
    exact hd.2.1.symm
  have h12 : (innerKeep (r47Right X))[12].eval env * (innerKeep (r47Right Y))[12].eval env =
      (innerKeep (r47Right X))[0].eval env * (innerKeep (r47Right Y))[0].eval env := by
    rw [innerKeep_prod_nat env X Y 12 (by decide), innerKeep_prod_nat env X Y 0 (by decide)]
    exact hd.2.2.1.symm
  have h32 : (innerKeep (r47Right X))[32].eval env * (innerKeep (r47Right Y))[32].eval env =
      (innerKeep (r47Right X))[19].eval env * (innerKeep (r47Right Y))[19].eval env := by
    rw [innerKeep_prod_nat env X Y 32 (by decide), innerKeep_prod_nat env X Y 19 (by decide)]
    exact hd.2.2.2.1.symm
  have h25 : (innerKeep (r47Right X))[25].eval env * (innerKeep (r47Right Y))[25].eval env =
      (innerKeep (r47Right X))[22].eval env * (innerKeep (r47Right Y))[22].eval env := by
    rw [innerKeep_prod_nat env X Y 25 (by decide), innerKeep_prod_nat env X Y 22 (by decide)]
    exact hd.2.2.2.2.symm
  intro j hj
  fin_cases j <;> simp [table137Excl] at hj <;>
    simp [corrReconValue, table137Reconstruct29, table137Select29,
      h6, h9, h12, h32, h25, hz14, hz16, hz24, hz38]

theorem scheduledTable137_sound (env : Environment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 1 → X[i.val].eval env = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 1 → Y[i.val].eval env = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env = 0) :
    soundJudge env (scheduledTable137 X Y)
      (fun q => ∀ i (hi : i < 39), i ∉ table137Excl →
        q[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env) := by
  apply scheduledCorrection_sound (excl := table137Excl)
  intro j hj
  exact table137_recon env X Y hx hy hytail j hj

theorem scheduledTable137_complete (env : ProverEnvironment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 1 → X[i.val].eval env.toEnvironment = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 1 → Y[i.val].eval env.toEnvironment = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env.toEnvironment = 0) :
    completeJudge env (scheduledTable137 X Y)
      (fun q => ∀ i (hi : i < 39), i ∉ table137Excl →
        q[i].eval env.toEnvironment = (innerKeep (r47Right X))[i].eval env.toEnvironment * (innerKeep (r47Right Y))[i].eval env.toEnvironment) := by
  apply scheduledCorrection_complete (excl := table137Excl)
  intro j hj
  exact table137_recon env.toEnvironment X Y hx hy hytail j hj

theorem table274_recon (env : Environment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 3 → X[i.val].eval env = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 3 → Y[i.val].eval env = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env = 0) :
    ∀ j : Fin 39, j.val ∉ table274Excl →
      corrReconValue table274Select29 table274Reconstruct29 (innerKeep (r47Right X)) (innerKeep (r47Right Y)) env j =
      (innerKeep (r47Right X))[j.val].eval env * (innerKeep (r47Right Y))[j.val].eval env := by
  have hd := table274_correction_duplicates env X Y hx hy hytail
  have hz := table274_kept_zero_generic env X Y hx hy hytail
  have hz23 : (innerKeep (r47Right X))[23].eval env * (innerKeep (r47Right Y))[23].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 23 (by decide)]
    exact hz 27 (by decide)
  have hz25 : (innerKeep (r47Right X))[25].eval env * (innerKeep (r47Right Y))[25].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 25 (by decide)]
    exact hz 31 (by decide)
  have hz28 : (innerKeep (r47Right X))[28].eval env * (innerKeep (r47Right Y))[28].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 28 (by decide)]
    exact hz 35 (by decide)
  have hz34 : (innerKeep (r47Right X))[34].eval env * (innerKeep (r47Right Y))[34].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 34 (by decide)]
    exact hz 42 (by decide)
  have h7 : (innerKeep (r47Right X))[7].eval env * (innerKeep (r47Right Y))[7].eval env =
      (innerKeep (r47Right X))[1].eval env * (innerKeep (r47Right Y))[1].eval env := by
    rw [innerKeep_prod_nat env X Y 7 (by decide), innerKeep_prod_nat env X Y 1 (by decide)]
    exact hd.1.symm
  have h15 : (innerKeep (r47Right X))[15].eval env * (innerKeep (r47Right Y))[15].eval env =
      (innerKeep (r47Right X))[1].eval env * (innerKeep (r47Right Y))[1].eval env := by
    rw [innerKeep_prod_nat env X Y 15 (by decide), innerKeep_prod_nat env X Y 1 (by decide)]
    exact hd.2.1.symm
  have h31 : (innerKeep (r47Right X))[31].eval env * (innerKeep (r47Right Y))[31].eval env =
      (innerKeep (r47Right X))[1].eval env * (innerKeep (r47Right Y))[1].eval env := by
    rw [innerKeep_prod_nat env X Y 31 (by decide), innerKeep_prod_nat env X Y 1 (by decide)]
    exact hd.2.2.1.symm
  have h36 : (innerKeep (r47Right X))[36].eval env * (innerKeep (r47Right Y))[36].eval env =
      (innerKeep (r47Right X))[16].eval env * (innerKeep (r47Right Y))[16].eval env := by
    rw [innerKeep_prod_nat env X Y 36 (by decide), innerKeep_prod_nat env X Y 16 (by decide)]
    exact hd.2.2.2.1.symm
  have h18 : (innerKeep (r47Right X))[18].eval env * (innerKeep (r47Right Y))[18].eval env =
      (innerKeep (r47Right X))[17].eval env * (innerKeep (r47Right Y))[17].eval env := by
    rw [innerKeep_prod_nat env X Y 18 (by decide), innerKeep_prod_nat env X Y 17 (by decide)]
    exact hd.2.2.2.2.symm
  intro j hj
  fin_cases j <;> simp [table274Excl] at hj <;>
    simp [corrReconValue, table274Reconstruct29, table274Select29,
      h7, h15, h31, h36, h18, hz23, hz25, hz28, hz34]

theorem scheduledTable274_sound (env : Environment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 3 → X[i.val].eval env = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 3 → Y[i.val].eval env = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env = 0) :
    soundJudge env (scheduledTable274 X Y)
      (fun q => ∀ i (hi : i < 39), i ∉ table274Excl →
        q[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env) := by
  apply scheduledCorrection_sound (excl := table274Excl)
  intro j hj
  exact table274_recon env X Y hx hy hytail j hj

theorem scheduledTable274_complete (env : ProverEnvironment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 3 → X[i.val].eval env.toEnvironment = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 3 → Y[i.val].eval env.toEnvironment = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env.toEnvironment = 0) :
    completeJudge env (scheduledTable274 X Y)
      (fun q => ∀ i (hi : i < 39), i ∉ table274Excl →
        q[i].eval env.toEnvironment = (innerKeep (r47Right X))[i].eval env.toEnvironment * (innerKeep (r47Right Y))[i].eval env.toEnvironment) := by
  apply scheduledCorrection_complete (excl := table274Excl)
  intro j hj
  exact table274_recon env.toEnvironment X Y hx hy hytail j hj

theorem table283_recon (env : Environment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 2 ∨ i.val % 4 = 3 → X[i.val].eval env = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 2 ∨ i.val % 4 = 3 → Y[i.val].eval env = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env = 0) :
    ∀ j : Fin 39,
      corrReconValue table283Select18 table283Reconstruct18 (innerKeep (r47Right X)) (innerKeep (r47Right Y)) env j =
      (innerKeep (r47Right X))[j.val].eval env * (innerKeep (r47Right Y))[j.val].eval env := by
  have hd := table283_correction_duplicates env X Y hx hy hytail
  have hz := table283_kept_zero_generic env X Y hx hy hytail
  have hz17 : (innerKeep (r47Right X))[17].eval env * (innerKeep (r47Right Y))[17].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 17 (by decide)]
    exact hz 20 (by decide)
  have hz18 : (innerKeep (r47Right X))[18].eval env * (innerKeep (r47Right Y))[18].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 18 (by decide)]
    exact hz 21 (by decide)
  have hz19 : (innerKeep (r47Right X))[19].eval env * (innerKeep (r47Right Y))[19].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 19 (by decide)]
    exact hz 22 (by decide)
  have hz20 : (innerKeep (r47Right X))[20].eval env * (innerKeep (r47Right Y))[20].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 20 (by decide)]
    exact hz 23 (by decide)
  have hz23 : (innerKeep (r47Right X))[23].eval env * (innerKeep (r47Right Y))[23].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 23 (by decide)]
    exact hz 27 (by decide)
  have hz25 : (innerKeep (r47Right X))[25].eval env * (innerKeep (r47Right Y))[25].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 25 (by decide)]
    exact hz 31 (by decide)
  have hz27 : (innerKeep (r47Right X))[27].eval env * (innerKeep (r47Right Y))[27].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 27 (by decide)]
    exact hz 33 (by decide)
  have hz28 : (innerKeep (r47Right X))[28].eval env * (innerKeep (r47Right Y))[28].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 28 (by decide)]
    exact hz 35 (by decide)
  have hz33 : (innerKeep (r47Right X))[33].eval env * (innerKeep (r47Right Y))[33].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 33 (by decide)]
    exact hz 41 (by decide)
  have hz34 : (innerKeep (r47Right X))[34].eval env * (innerKeep (r47Right Y))[34].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 34 (by decide)]
    exact hz 42 (by decide)
  have hz35 : (innerKeep (r47Right X))[35].eval env * (innerKeep (r47Right Y))[35].eval env = 0 := by
    rw [innerKeep_prod_nat env X Y 35 (by decide)]
    exact hz 43 (by decide)
  have h7 : (innerKeep (r47Right X))[7].eval env * (innerKeep (r47Right Y))[7].eval env =
      (innerKeep (r47Right X))[1].eval env * (innerKeep (r47Right Y))[1].eval env := by
    rw [innerKeep_prod_nat env X Y 7 (by decide), innerKeep_prod_nat env X Y 1 (by decide)]
    exact hd.1.symm
  have h15 : (innerKeep (r47Right X))[15].eval env * (innerKeep (r47Right Y))[15].eval env =
      (innerKeep (r47Right X))[1].eval env * (innerKeep (r47Right Y))[1].eval env := by
    rw [innerKeep_prod_nat env X Y 15 (by decide), innerKeep_prod_nat env X Y 1 (by decide)]
    exact hd.2.1.symm
  have h31 : (innerKeep (r47Right X))[31].eval env * (innerKeep (r47Right Y))[31].eval env =
      (innerKeep (r47Right X))[1].eval env * (innerKeep (r47Right Y))[1].eval env := by
    rw [innerKeep_prod_nat env X Y 31 (by decide), innerKeep_prod_nat env X Y 1 (by decide)]
    exact hd.2.2.1.symm
  have h4 : (innerKeep (r47Right X))[4].eval env * (innerKeep (r47Right Y))[4].eval env =
      (innerKeep (r47Right X))[2].eval env * (innerKeep (r47Right Y))[2].eval env := by
    rw [innerKeep_prod_nat env X Y 4 (by decide), innerKeep_prod_nat env X Y 2 (by decide)]
    exact hd.2.2.2.1.symm
  have h8 : (innerKeep (r47Right X))[8].eval env * (innerKeep (r47Right Y))[8].eval env =
      (innerKeep (r47Right X))[2].eval env * (innerKeep (r47Right Y))[2].eval env := by
    rw [innerKeep_prod_nat env X Y 8 (by decide), innerKeep_prod_nat env X Y 2 (by decide)]
    exact hd.2.2.2.2.1.symm
  have h11 : (innerKeep (r47Right X))[11].eval env * (innerKeep (r47Right Y))[11].eval env =
      (innerKeep (r47Right X))[2].eval env * (innerKeep (r47Right Y))[2].eval env := by
    rw [innerKeep_prod_nat env X Y 11 (by decide), innerKeep_prod_nat env X Y 2 (by decide)]
    exact hd.2.2.2.2.2.1.symm
  have h14 : (innerKeep (r47Right X))[14].eval env * (innerKeep (r47Right Y))[14].eval env =
      (innerKeep (r47Right X))[13].eval env * (innerKeep (r47Right Y))[13].eval env := by
    rw [innerKeep_prod_nat env X Y 14 (by decide), innerKeep_prod_nat env X Y 13 (by decide)]
    exact hd.2.2.2.2.2.2.1.symm
  have h36 : (innerKeep (r47Right X))[36].eval env * (innerKeep (r47Right Y))[36].eval env =
      (innerKeep (r47Right X))[16].eval env * (innerKeep (r47Right Y))[16].eval env := by
    rw [innerKeep_prod_nat env X Y 36 (by decide), innerKeep_prod_nat env X Y 16 (by decide)]
    exact hd.2.2.2.2.2.2.2.1.symm
  have h30 : (innerKeep (r47Right X))[30].eval env * (innerKeep (r47Right Y))[30].eval env =
      (innerKeep (r47Right X))[24].eval env * (innerKeep (r47Right Y))[24].eval env := by
    rw [innerKeep_prod_nat env X Y 30 (by decide), innerKeep_prod_nat env X Y 24 (by decide)]
    exact hd.2.2.2.2.2.2.2.2.1.symm
  have h38 : (innerKeep (r47Right X))[38].eval env * (innerKeep (r47Right Y))[38].eval env =
      (innerKeep (r47Right X))[26].eval env * (innerKeep (r47Right Y))[26].eval env := by
    rw [innerKeep_prod_nat env X Y 38 (by decide), innerKeep_prod_nat env X Y 26 (by decide)]
    exact hd.2.2.2.2.2.2.2.2.2.symm
  intro j
  fin_cases j <;> simp [corrReconValue, table283Reconstruct18, table283Select18,
    h7, h15, h31, h4, h8, h11, h14, h36, h30, h38,
    hz17, hz18, hz19, hz20, hz23, hz25, hz27, hz28, hz33, hz34, hz35]

theorem scheduledTable283_sound (env : Environment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 2 ∨ i.val % 4 = 3 → X[i.val].eval env = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 2 ∨ i.val % 4 = 3 → Y[i.val].eval env = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env = 0) :
    soundJudge env (scheduledTable283 X Y)
      (fun q => ∀ i (hi : i < 39), i ∉ [] →
        q[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env) := by
  apply scheduledCorrection_sound (excl := [])
  intro j _
  exact table283_recon env X Y hx hy hytail j

theorem scheduledTable283_complete (env : ProverEnvironment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 2 ∨ i.val % 4 = 3 → X[i.val].eval env.toEnvironment = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 2 ∨ i.val % 4 = 3 → Y[i.val].eval env.toEnvironment = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env.toEnvironment = 0) :
    completeJudge env (scheduledTable283 X Y)
      (fun q => ∀ i (hi : i < 39), i ∉ [] →
        q[i].eval env.toEnvironment = (innerKeep (r47Right X))[i].eval env.toEnvironment * (innerKeep (r47Right Y))[i].eval env.toEnvironment) := by
  apply scheduledCorrection_complete (excl := [])
  intro j _
  exact table283_recon env.toEnvironment X Y hx hy hytail j

/-! Selection of ordinary and specialized corrections by index. -/

def lastRequestTableCorrection (i : Nat) (x : SparsePair) : Circuit K (Word 39) :=
  if i = 137 then scheduledTable137 x.1 x.2
  else if i = 274 then scheduledTable274 x.1 x.2
  else if i = 283 then scheduledTable283 x.1 x.2
  else innerTableCorrection x.1 x.2

def lastRequestRequestCorrection (i : Nat) (x : SparsePair) : Circuit K (Word 39) :=
  if i = 15 then scheduledRequestCorrection29 x.1 x.2
  else innerRequestCorrection x.1 x.2

def tableCorrCount (i : Nat) : Count :=
  if i = 137 ∨ i = 274 then ⟨29,29⟩ else if i = 283 then ⟨18,18⟩ else ⟨39,39⟩

def reqCorrCount (i : Nat) : Count :=
  if i = 15 then ⟨29,29⟩ else ⟨39,39⟩

def tableCorrNat (i : Nat) : Nat :=
  if i = 137 ∨ i = 274 then 29 else if i = 283 then 18 else 39

def reqCorrNat (i : Nat) : Nat :=
  if i = 15 then 29 else 39

theorem lastRequestTableCorrection_cost (i : Nat) (x : SparsePair) :
    CostIs (lastRequestTableCorrection i x) (tableCorrCount i) := by
  unfold lastRequestTableCorrection tableCorrCount
  by_cases h137 : i = 137
  · subst i; simp only [↓reduceIte, true_or]; exact scheduledTable137_cost x.1 x.2
  · by_cases h274 : i = 274
    · subst i; simp only [h137, ↓reduceIte, true_or]; exact scheduledTable274_cost x.1 x.2
    · by_cases h283 : i = 283
      · subst i; simp only [h137, h274, ↓reduceIte, show ¬(283 = 137 ∨ 283 = 274) by decide]; exact scheduledTable283_cost x.1 x.2
      · simp only [h137, h274, h283, ↓reduceIte, show ¬(i = 137 ∨ i = 274) by simp [h137,h274]]; exact innerTableCorrection_cost x.1 x.2

theorem lastRequestRequestCorrection_cost (i : Nat) (x : SparsePair) :
    CostIs (lastRequestRequestCorrection i x) (reqCorrCount i) := by
  unfold lastRequestRequestCorrection reqCorrCount
  by_cases h : i = 15
  · subst i; simp only [↓reduceIte]; exact scheduledRequestCorrection29_cost x.1 x.2
  · simp only [h, ↓reduceIte]; exact innerRequestCorrection_cost x.1 x.2

theorem lastRequestTableCorrection_elab (i : Nat) (x : SparsePair) :
    ElabSpec (lastRequestTableCorrection i x) (tableCorrNat i) := by
  unfold lastRequestTableCorrection tableCorrNat
  by_cases h137 : i = 137
  · subst i; simp only [↓reduceIte, true_or]; exact scheduledTable137_elab x.1 x.2
  · by_cases h274 : i = 274
    · subst i; simp only [h137, ↓reduceIte, true_or]; exact scheduledTable274_elab x.1 x.2
    · by_cases h283 : i = 283
      · subst i; simp only [h137, h274, ↓reduceIte, show ¬(283 = 137 ∨ 283 = 274) by decide]; exact scheduledTable283_elab x.1 x.2
      · simp only [h137, h274, h283, ↓reduceIte, show ¬(i = 137 ∨ i = 274) by simp [h137,h274]]; exact innerTableCorrection_elab x.1 x.2

theorem lastRequestRequestCorrection_elab (i : Nat) (x : SparsePair) :
    ElabSpec (lastRequestRequestCorrection i x) (reqCorrNat i) := by
  unfold lastRequestRequestCorrection reqCorrNat
  by_cases h : i = 15
  · subst i; simp only [↓reduceIte]; exact scheduledRequestCorrection29_elab x.1 x.2
  · simp only [h, ↓reduceIte]; exact innerRequestCorrection_elab x.1 x.2

theorem lastRequestTableCorrection_checked {aff : Prop} (i : Nat) (x : SparsePair)
    (hx : aff → GF2Core.AffineW x.1) (hy : aff → GF2Core.AffineW x.2) :
    Checked aff (lastRequestTableCorrection i x) GF2Core.AffineW := by
  unfold lastRequestTableCorrection
  by_cases h137 : i = 137
  · subst i; simp only [↓reduceIte]; exact scheduledTable137_checked x.1 x.2 hx hy
  · by_cases h274 : i = 274
    · subst i; simp only [h137, ↓reduceIte]; exact scheduledTable274_checked x.1 x.2 hx hy
    · by_cases h283 : i = 283
      · subst i; simp only [h137, h274, ↓reduceIte]; exact scheduledTable283_checked x.1 x.2 hx hy
      · simp only [h137, h274, h283, ↓reduceIte]; exact innerTableCorrection_checked x.1 x.2 hx hy

theorem lastRequestRequestCorrection_checked {aff : Prop} (i : Nat) (x : SparsePair)
    (hx : aff → GF2Core.AffineW x.1) (hy : aff → GF2Core.AffineW x.2) :
    Checked aff (lastRequestRequestCorrection i x) GF2Core.AffineW := by
  unfold lastRequestRequestCorrection
  by_cases h : i = 15
  · subst i; simp only [↓reduceIte]; exact scheduledRequestCorrection29_checked x.1 x.2 hx hy
  · simp only [h, ↓reduceIte]; exact innerRequestCorrection_checked x.1 x.2 hx hy

theorem lastRequestTableCorrection_safe (k i : Nat) (x : SparsePair)
    (hx : ReadsW k x.1) (hy : ReadsW k x.2) :
    Safe k (lastRequestTableCorrection i x) (fun m w => ReadsW m w) := by
  unfold lastRequestTableCorrection
  by_cases h137 : i = 137
  · subst i; simp only [↓reduceIte]; exact scheduledTable137_safe x.1 x.2 hx hy
  · by_cases h274 : i = 274
    · subst i; simp only [h137, ↓reduceIte]; exact scheduledTable274_safe x.1 x.2 hx hy
    · by_cases h283 : i = 283
      · subst i; simp only [h137, h274, ↓reduceIte]; exact scheduledTable283_safe x.1 x.2 hx hy
      · simp only [h137, h274, h283, ↓reduceIte]; exact innerTableCorrection_safe x.1 x.2 hx hy

theorem lastRequestRequestCorrection_safe (k i : Nat) (x : SparsePair)
    (hx : ReadsW k x.1) (hy : ReadsW k x.2) :
    Safe k (lastRequestRequestCorrection i x) (fun m w => ReadsW m w) := by
  unfold lastRequestRequestCorrection
  by_cases h : i = 15
  · subst i; simp only [↓reduceIte]; exact scheduledRequestCorrection29_safe x.1 x.2 hx hy
  · simp only [h, ↓reduceIte]; exact innerRequestCorrection_safe x.1 x.2 hx hy

end GF2BatchTileTree
