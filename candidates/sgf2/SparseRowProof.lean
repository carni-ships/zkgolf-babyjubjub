import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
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
import Solution.BabyJubJubScalarMulGF2.SparseTileProof


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
attribute [local irreducible] sparsePairTile innerRequestCorrection innerTableCorrection

def sparseReqRel (e : Environment K) (u : SparsePair) (r : Word 39) : Prop :=
  ∀ i (hi : i < 39), r[i].eval e = (innerKeep (r47Left u.1))[i].eval e * (innerKeep (r47Left u.2))[i].eval e
def sparseTabRel (e : Environment K) (x : SparsePair) (s : Word 39) : Prop :=
  ∀ i (hi : i < 39), s[i].eval e = (innerKeep (r47Right x.1))[i].eval e * (innerKeep (r47Right x.2))[i].eval e
def sparseReqZeros (e : Environment K) (u : SparsePair) : Prop :=
  ∀ i (hi : i < 16), i % 4 = 3 → u.2[i].eval e = 0
def sparseTabZeros (e : Environment K) (x : SparsePair) : Prop :=
  ∀ i (hi : i < 16), 12 ≤ i → x.2[i].eval e = 0

theorem sparseRow_sound (e : Environment K) (u : SparsePair) (r : Word 39)
    (hr : sparseReqRel e u r) (hz : sparseReqZeros e u) :
    ∀ {n : ℕ} (xs : Vector SparsePair n) (ss : Vector (Word 39) n),
    (∀ j (hj : j < n), sparseTabRel e xs[j] ss[j]) →
    (∀ j (hj : j < n), sparseTabZeros e xs[j]) →
    soundJudge e (sparseRow u r xs ss) (fun out => ∀ j (hj : j < n), tileResult e u.1 u.2 xs[j].1 xs[j].2 out[j])
  | 0, _, _, _, _ => soundJudge.pure #v[] (fun _ hj => absurd hj (Nat.not_lt_zero _))
  | n+1, xs, ss, hs, hzs => by
    have hsp : ∀ j (hj : j < n), sparseTabRel e xs.pop[j] ss.pop[j] := by
      intro j hj
      simpa only [Vector.getElem_pop] using hs j (Nat.lt_succ_of_lt hj)
    have hzsp : ∀ j (hj : j < n), sparseTabZeros e xs.pop[j] := by
      intro j hj
      simpa only [Vector.getElem_pop] using hzs j (Nat.lt_succ_of_lt hj)
    apply soundJudge.bind (sparseRow_sound e u r hr hz xs.pop ss.pop hsp hzsp)
    intro lo hlo
    apply soundJudge.bind (sparsePairTile_sound e u.1 u.2 xs[n].1 xs[n].2 r ss[n] hr (hs n (Nat.lt_succ_self n)) hz (hzs n (Nat.lt_succ_self n)))
    intro top htop
    apply soundJudge.pure
    intro j hj
    by_cases h : j < n
    · rw [Vector.getElem_push_lt h]; simpa only [Vector.getElem_pop] using hlo j h
    · have : j = n := by omega
      subst j
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using htop

theorem sparseRow_complete (e : ProverEnvironment K) (u : SparsePair) (r : Word 39)
    (hr : sparseReqRel e.toEnvironment u r) (hz : sparseReqZeros e.toEnvironment u) :
    ∀ {n : ℕ} (xs : Vector SparsePair n) (ss : Vector (Word 39) n),
    (∀ j (hj : j < n), sparseTabRel e.toEnvironment xs[j] ss[j]) →
    (∀ j (hj : j < n), sparseTabZeros e.toEnvironment xs[j]) →
    completeJudge e (sparseRow u r xs ss) (fun out => ∀ j (hj : j < n), tileResult e.toEnvironment u.1 u.2 xs[j].1 xs[j].2 out[j])
  | 0, _, _, _, _ => completeJudge.pure #v[] (fun _ hj => absurd hj (Nat.not_lt_zero _))
  | n+1, xs, ss, hs, hzs => by
    have hsp : ∀ j (hj : j < n), sparseTabRel e.toEnvironment xs.pop[j] ss.pop[j] := by
      intro j hj
      simpa only [Vector.getElem_pop] using hs j (Nat.lt_succ_of_lt hj)
    have hzsp : ∀ j (hj : j < n), sparseTabZeros e.toEnvironment xs.pop[j] := by
      intro j hj
      simpa only [Vector.getElem_pop] using hzs j (Nat.lt_succ_of_lt hj)
    apply completeJudge.bind (sparseRow_complete e u r hr hz xs.pop ss.pop hsp hzsp)
    intro lo hlo
    apply completeJudge.bind (sparsePairTile_complete e u.1 u.2 xs[n].1 xs[n].2 r ss[n] hr (hs n (Nat.lt_succ_self n)) hz (hzs n (Nat.lt_succ_self n)))
    intro top htop
    apply completeJudge.pure
    intro j hj
    by_cases h : j < n
    · rw [Vector.getElem_push_lt h]; simpa only [Vector.getElem_pop] using hlo j h
    · have : j = n := by omega
      subst j
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using htop
end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
attribute [local irreducible] sparsePairTile innerRequestCorrection innerTableCorrection

def sparseGridResult (e : Environment K) {n m : ℕ} (xs : Vector SparsePair n)
    (us : Vector SparsePair m) (out : Vector (Vector (Word 16) n) m) : Prop :=
  ∀ i (hi : i < m) j (hj : j < n), tileResult e us[i].1 us[i].2 xs[j].1 xs[j].2 out[i][j]

theorem sparseGrid_sound (e : Environment K) {n : ℕ} (xs : Vector SparsePair n) (ss : Vector (Word 39) n)
    (hs : ∀ j (hj : j < n), sparseTabRel e xs[j] ss[j])
    (hzs : ∀ j (hj : j < n), sparseTabZeros e xs[j]) :
    ∀ {m : ℕ} (us : Vector SparsePair m) (rs : Vector (Word 39) m),
    (∀ j (hj : j < m), sparseReqRel e us[j] rs[j]) →
    (∀ j (hj : j < m), sparseReqZeros e us[j]) →
    soundJudge e (sparseGrid xs ss us rs) (sparseGridResult e xs us)
  | 0, _, _, _, _ => soundJudge.pure #v[] (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | m+1, us, rs, hr, hz => by
    have hr' : ∀ j (hj : j < m), sparseReqRel e us.pop[j] rs.pop[j] := by
      intro j hj
      simpa only [Vector.getElem_pop] using hr j (Nat.lt_succ_of_lt hj)
    have hz' : ∀ j (hj : j < m), sparseReqZeros e us.pop[j] := by
      intro j hj
      simpa only [Vector.getElem_pop] using hz j (Nat.lt_succ_of_lt hj)
    apply soundJudge.bind (sparseGrid_sound e xs ss hs hzs us.pop rs.pop hr' hz')
    intro lo hlo
    apply soundJudge.bind (sparseRow_sound e us[m] rs[m] (hr m (Nat.lt_succ_self m)) (hz m (Nat.lt_succ_self m)) xs ss hs hzs)
    intro top htop
    apply soundJudge.pure
    intro i hi j hj
    by_cases h : i < m
    · rw [Vector.getElem_push_lt h]; simpa only [Vector.getElem_pop] using hlo i h j hj
    · have : i = m := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using htop j hj

theorem sparseGrid_complete (e : ProverEnvironment K) {n : ℕ} (xs : Vector SparsePair n) (ss : Vector (Word 39) n)
    (hs : ∀ j (hj : j < n), sparseTabRel e.toEnvironment xs[j] ss[j])
    (hzs : ∀ j (hj : j < n), sparseTabZeros e.toEnvironment xs[j]) :
    ∀ {m : ℕ} (us : Vector SparsePair m) (rs : Vector (Word 39) m),
    (∀ j (hj : j < m), sparseReqRel e.toEnvironment us[j] rs[j]) →
    (∀ j (hj : j < m), sparseReqZeros e.toEnvironment us[j]) →
    completeJudge e (sparseGrid xs ss us rs) (sparseGridResult e.toEnvironment xs us)
  | 0, _, _, _, _ => completeJudge.pure #v[] (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | m+1, us, rs, hr, hz => by
    have hr' : ∀ j (hj : j < m), sparseReqRel e.toEnvironment us.pop[j] rs.pop[j] := by
      intro j hj
      simpa only [Vector.getElem_pop] using hr j (Nat.lt_succ_of_lt hj)
    have hz' : ∀ j (hj : j < m), sparseReqZeros e.toEnvironment us.pop[j] := by
      intro j hj
      simpa only [Vector.getElem_pop] using hz j (Nat.lt_succ_of_lt hj)
    apply completeJudge.bind (sparseGrid_complete e xs ss hs hzs us.pop rs.pop hr' hz')
    intro lo hlo
    apply completeJudge.bind (sparseRow_complete e us[m] rs[m] (hr m (Nat.lt_succ_self m)) (hz m (Nat.lt_succ_self m)) xs ss hs hzs)
    intro top htop
    apply completeJudge.pure
    intro i hi j hj
    by_cases h : i < m
    · rw [Vector.getElem_push_lt h]; simpa only [Vector.getElem_pop] using hlo i h j hj
    · have : i = m := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using htop j hj
end GF2BatchTileTree

end
