import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.LastRequestCorrectionSchedule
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
import Solution.BabyJubJubScalarMulGF2.SparseGrid
import Solution.BabyJubJubScalarMulGF2.SparseRowProof
import Solution.BabyJubJubScalarMulGF2.SparseTileMetadata
import Solution.BabyJubJubScalarMulGF2.WeierTable17

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-! Restricted correction relations: coordinates in `excl` are not
required to equal the corresponding product. -/

def sparseReqRelExcl (e : Environment K) (u : SparsePair) (r : Word 39) (excl : List Nat) : Prop :=
  ∀ i (hi : i < 39), i ∉ excl → r[i].eval e = (innerKeep (r47Left u.1))[i].eval e * (innerKeep (r47Left u.2))[i].eval e

def sparseTabRelExcl (e : Environment K) (x : SparsePair) (s : Word 39) (excl : List Nat) : Prop :=
  ∀ i (hi : i < 39), i ∉ excl → s[i].eval e = (innerKeep (r47Right x.1))[i].eval e * (innerKeep (r47Right x.2))[i].eval e

theorem sparseReqRel_excl_nil {e : Environment K} {u : SparsePair} {r : Word 39}
    (h : sparseReqRel e u r) : sparseReqRelExcl e u r [] :=
  fun i hi _ => h i hi

theorem sparseTabRel_excl_nil {e : Environment K} {x : SparsePair} {s : Word 39}
    (h : sparseTabRel e x s) : sparseTabRelExcl e x s [] :=
  fun i hi _ => h i hi

theorem sparseReqRel_excl_nil_inv {e : Environment K} {u : SparsePair} {r : Word 39}
    (h : sparseReqRelExcl e u r []) : sparseReqRel e u r :=
  fun i hi => h i hi (by simp)

theorem sparseTabRel_excl_nil_inv {e : Environment K} {x : SparsePair} {s : Word 39}
    (h : sparseTabRelExcl e x s []) : sparseTabRel e x s :=
  fun i hi => h i hi (by simp)

theorem soundJudge_mono {env : Environment K} {α : Type} {circ : Circuit K α} {p q : α → Prop}
    (h : soundJudge env circ p) (hpq : ∀ a, p a → q a) : soundJudge env circ q :=
  fun n hh => ⟨hpq _ (h n hh).1, (h n hh).2⟩

theorem completeJudge_mono {env : ProverEnvironment K} {α : Type} {circ : Circuit K α} {p q : α → Prop}
    (h : completeJudge env circ p) (hpq : ∀ a, p a → q a) : completeJudge env circ q :=
  fun n hh => ⟨hpq _ (h n hh).1, (h n hh).2⟩

/-! Table/request-index-aware tile schedule. -/

def tileSelect {n : Nat} (w : Word 47) (sel : Vector (Fin 47) n) : Word n :=
  Vector.ofFn fun i => w[sel[i].val]

def tileReconstruct {n : Nat} (q : Word n) (r s : Word 47)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47) : Word 47 :=
  Vector.ofFn fun j => match rec[j] with
    | some i => q[i.val]
    | none => if useR[j] then r[j] else s[j]

def tileReconValue {n : Nat} (sel : Vector (Fin 47) n)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (L R : Word 47) (r s : Word 47) (env : Environment K) (j : Fin 47) : K :=
  match rec[j] with
  | some i => L[sel[i.val].val].eval env * R[sel[i.val].val].eval env
  | none => if useR[j] = true then r[j].eval env else s[j].eval env

def scheduledTile {n : Nat} (sel : Vector (Fin 47) n)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (A B X Y : Word 16) (r s : Word 39) : Circuit K (Word 16) := do
  let q ← colAnd (tileSelect (sparseLeft A Y) sel) (tileSelect (sparseRight B X) sel)
  let rr := innerFull r
  let ss := innerFull s
  pure (r47Out (tileReconstruct q rr ss rec useR) rr ss)

theorem tileSelect_law {Q : Wire → Prop} {n : Nat} (w : Word 47)
    (sel : Vector (Fin 47) n) (h : WordQ Q w) : WordQ Q (tileSelect w sel) := by
  intro i hi
  simp only [tileSelect, Vector.getElem_ofFn]
  exact h _ (sel[i].isLt)

theorem tileReconstruct_law {Q : Wire → Prop} {n : Nat} (L : WireLaw Q)
    (q : Word n) (r s : Word 47)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (hq : WordQ Q q) (hr : WordQ Q r) (hs : WordQ Q s) :
    WordQ Q (tileReconstruct q r s rec useR) := by
  intro j hj
  let jf : Fin 47 := ⟨j, hj⟩
  simp only [tileReconstruct, Vector.getElem_ofFn]
  change Q (match rec[jf] with
    | some i => q[i.val]
    | none => if useR[jf] = true then r[jf.val] else s[jf.val])
  cases hrec : rec[jf] with
  | some i => simp only [hrec]; exact hq _ i.isLt
  | none =>
      by_cases h : useR[jf] = true
      · simp only [hrec, h, ↓reduceIte]; exact hr _ jf.isLt
      · simp only [hrec, h, Bool.false_eq_true, ↓reduceIte]; exact hs _ jf.isLt

theorem scheduledTile_cost {n : Nat} (sel : Vector (Fin 47) n)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (A B X Y : Word 16) (r s : Word 39) :
    CostIs (scheduledTile sel rec useR A B X Y r s) ⟨n, n⟩ := by
  unfold scheduledTile
  exact costIs_eq (CostIs.bind (colAnd_cost _ _) fun _ => CostIs.pure _) rfl

theorem scheduledTile_elab {n : Nat} (sel : Vector (Fin 47) n)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (A B X Y : Word 16) (r s : Word 39) :
    ElabSpec (scheduledTile sel rec useR A B X Y r s) n := by
  unfold scheduledTile
  exact (ElabSpec.bind (colAnd_elab _ _) fun _ => ElabSpec.pure _).eq (by omega)

theorem scheduledTile_checked {aff : Prop} {n : Nat} (sel : Vector (Fin 47) n)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (A B X Y : Word 16) (r s : Word 39)
    (hA : aff → WordQ Affine A) (hB : aff → WordQ Affine B)
    (hX : aff → WordQ Affine X) (hY : aff → WordQ Affine Y)
    (hr : aff → WordQ Affine r) (hs : aff → WordQ Affine s) :
    Checked aff (scheduledTile sel rec useR A B X Y r s) GF2Core.AffineW := by
  unfold scheduledTile
  refine Checked.bind (colAnd_checked _ _
    (fun h => tileSelect_law _ sel (sparseLeft_law affineLaw A Y (hA h) (hY h)))
    (fun h => tileSelect_law _ sel (sparseRight_law affineLaw B X (hB h) (hX h)))) fun q hq => ?_
  exact Checked.pure _ (fun h => law_output affineLaw _ _ _
    (tileReconstruct_law affineLaw q _ _ rec useR (hq h)
      (law_innerFull affineLaw r (hr h)) (law_innerFull affineLaw s (hs h)))
    (law_innerFull affineLaw r (hr h)) (law_innerFull affineLaw s (hs h)))

theorem scheduledTile_safe {n m : Nat} (sel : Vector (Fin 47) n)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (A B X Y : Word 16) (r s : Word 39)
    (hA : WordQ (Reads m) A) (hB : WordQ (Reads m) B)
    (hX : WordQ (Reads m) X) (hY : WordQ (Reads m) Y)
    (hr : WordQ (Reads m) r) (hs : WordQ (Reads m) s) :
    Safe m (scheduledTile sel rec useR A B X Y r s) (fun k w => ReadsW k w) := by
  unfold scheduledTile
  refine Safe.bind (colAnd_safe _ _
    (tileSelect_law _ sel (sparseLeft_law (readsLaw m) A Y hA hY))
    (tileSelect_law _ sel (sparseRight_law (readsLaw m) B X hB hX))) fun p hp q hq => ?_
  refine Safe.pure _ fun t ht => ?_
  exact law_output (readsLaw t) _ _ _
    (tileReconstruct_law (readsLaw t) q _ _ rec useR (readsW_mono hq ht)
      (law_innerFull (readsLaw t) r (readsW_mono hr (by omega)))
      (law_innerFull (readsLaw t) s (readsW_mono hs (by omega))))
    (law_innerFull (readsLaw t) r (readsW_mono hr (by omega)))
    (law_innerFull (readsLaw t) s (readsW_mono hs (by omega)))

theorem tileReconstruct_eval (env : Environment K) {n : Nat}
    (sel : Vector (Fin 47) n) (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (L R : Word 47) (q : Word n) (r s : Word 47)
    (hq : ∀ i (hi : i < n), q[i].eval env = (tileSelect L sel)[i].eval env * (tileSelect R sel)[i].eval env)
    (hrec : ∀ j : Fin 47, tileReconValue sel rec useR L R r s env j = L[j.val].eval env * R[j.val].eval env) :
    ∀ j (hj : j < 47), (tileReconstruct q r s rec useR)[j].eval env = L[j].eval env * R[j].eval env := by
  intro j hj
  let jf : Fin 47 := ⟨j, hj⟩
  have hjrec := hrec jf
  simp only [tileReconstruct, Vector.getElem_ofFn]
  change Expression.eval env (match rec[jf] with
    | some i => q[i.val]
    | none => if useR[jf] = true then r[jf.val] else s[jf.val]) = _
  cases hrec' : rec[jf] with
  | some i =>
      unfold tileReconValue at hjrec
      rw [hrec'] at hjrec
      simp only [hrec'] at hjrec ⊢
      change q[i.val].eval env = _
      have hqi := hq i.val i.isLt
      simp only [tileSelect, Vector.getElem_ofFn] at hqi
      rw [hqi]
      simpa using hjrec
  | none =>
      unfold tileReconValue at hjrec
      rw [hrec'] at hjrec
      simp only [hrec'] at hjrec ⊢
      by_cases hu : useR[jf] = true
      · simp only [hu, ↓reduceIte] at hjrec ⊢
        simpa using hjrec
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hjrec ⊢
        simpa using hjrec

theorem scheduledTile_sound (env : Environment K) {n : Nat}
    (sel : Vector (Fin 47) n) (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (A B X Y : Word 16) (r s : Word 39)
    (hr : sparseReqRel env (A, B) r)
    (hs : sparseTabRel env (X, Y) s)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    (hrec : ∀ j : Fin 47, tileReconValue sel rec useR (sparseLeft A Y) (sparseRight B X)
      (innerFull r) (innerFull s) env j =
      (sparseLeft A Y)[j.val].eval env * (sparseRight B X)[j.val].eval env) :
    soundJudge env (scheduledTile sel rec useR A B X Y r s) (tileResult env A B X Y) := by
  unfold scheduledTile
  apply soundJudge.bind (colAnd_sound env _ _)
  intro q hq
  apply soundJudge.pure
  have hqrec : ∀ i (hi : i < 47),
      (tileReconstruct q (innerFull r) (innerFull s) rec useR)[i].eval env =
      (sparseLeft A Y)[i].eval env * (sparseRight B X)[i].eval env :=
    tileReconstruct_eval env sel rec useR (sparseLeft A Y) (sparseRight B X) q
      (innerFull r) (innerFull s) hq hrec
  exact reference_cross_bridge env A B X Y
    (tileReconstruct q (innerFull r) (innerFull s) rec useR) (innerFull r) (innerFull s)
    (sparse_projection env A B X Y
      (tileReconstruct q (innerFull r) (innerFull s) rec useR) r s hqrec hr hs hB hY)

theorem scheduledTile_complete (env : ProverEnvironment K) {n : Nat}
    (sel : Vector (Fin 47) n) (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (A B X Y : Word 16) (r s : Word 39)
    (hr : sparseReqRel env.toEnvironment (A, B) r)
    (hs : sparseTabRel env.toEnvironment (X, Y) s)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env.toEnvironment = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env.toEnvironment = 0)
    (hrec : ∀ j : Fin 47, tileReconValue sel rec useR (sparseLeft A Y) (sparseRight B X)
      (innerFull r) (innerFull s) env.toEnvironment j =
      (sparseLeft A Y)[j.val].eval env.toEnvironment * (sparseRight B X)[j.val].eval env.toEnvironment) :
    completeJudge env (scheduledTile sel rec useR A B X Y r s) (tileResult env.toEnvironment A B X Y) := by
  unfold scheduledTile
  apply completeJudge.bind (colAnd_complete env _ _)
  intro q hq
  apply completeJudge.pure
  have hqrec : ∀ i (hi : i < 47),
      (tileReconstruct q (innerFull r) (innerFull s) rec useR)[i].eval env.toEnvironment =
      (sparseLeft A Y)[i].eval env.toEnvironment * (sparseRight B X)[i].eval env.toEnvironment :=
    tileReconstruct_eval env.toEnvironment sel rec useR (sparseLeft A Y) (sparseRight B X) q
      (innerFull r) (innerFull s) hq hrec
  exact reference_cross_bridge env.toEnvironment A B X Y
    (tileReconstruct q (innerFull r) (innerFull s) rec useR) (innerFull r) (innerFull s)
    (sparse_projection env.toEnvironment A B X Y
      (tileReconstruct q (innerFull r) (innerFull s) rec useR) r s hqrec hr hs hB hY)

end GF2BatchTileTree
