import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Mathlib.Tactic.LinearCombination

namespace Solution.BabyJubJubScalarMulGF2.DiscardCarry
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- An adder whose most significant carry is not allocated. -/
def rippleSum {n : ℕ} (a b : Word (n + 1)) (cin : Wire) : Circuit K (Word (n + 1)) := do
  let (lo, carry) ← rippleAddCin (vpop a) (vpop b) cin
  pure (lo.push (a[n] + b[n] + carry))

theorem rippleSum_cost {n : ℕ} (a b : Word (n + 1)) (cin : Wire) :
    CostIs (rippleSum a b cin) ⟨n, n⟩ :=
  costIs_eq (CostIs.bind (rippleAddCin_cost (vpop a) (vpop b) cin) fun _ => CostIs.pure _) (by
    change (⟨n,n⟩ : Count) + ⟨0,0⟩ = ⟨n,n⟩; rfl)

theorem rippleSum_elab {n : ℕ} (a b : Word (n + 1)) (cin : Wire) :
    ElabSpec (rippleSum a b cin) n :=
  (ElabSpec.bind (rippleAddCin_elab (vpop a) (vpop b) cin) fun _ => ElabSpec.pure _).eq (by omega)

theorem rippleSum_checked {aff : Prop} {n : ℕ} (a b : Word (n + 1)) (cin : Wire)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hc : aff → Affine cin) :
    Checked aff (rippleSum a b cin) GF2Core.AffineW :=
  Checked.bind (rippleAddCin_checked (vpop a) (vpop b) cin
    (fun h i hi => by simpa using ha h i (Nat.lt_succ_of_lt hi))
    (fun h i hi => by simpa using hb h i (Nat.lt_succ_of_lt hi)) hc) fun r hr =>
  Checked.pure _ fun h => by
    intro i hi
    by_cases hn : i < n
    · rw [Vector.getElem_push_lt hn]; exact (hr h).1 i hn
    · have : i = n := by omega
      subst i; rw [Vector.getElem_push_eq]
      exact affine_add (affine_add (ha h n (Nat.lt_succ_self n)) (hb h n (Nat.lt_succ_self n))) (hr h).2

theorem rippleSum_safe {n k : ℕ} (a b : Word (n + 1)) (cin : Wire)
    (ha : ReadsW k a) (hb : ReadsW k b) (hc : Reads k cin) :
    Safe k (rippleSum a b cin) (fun k' w => ReadsW k' w) :=
  Safe.bind (rippleAddCin_safe (vpop a) (vpop b) cin
    (fun i hi => by simpa using ha i (Nat.lt_succ_of_lt hi))
    (fun i hi => by simpa using hb i (Nat.lt_succ_of_lt hi)) hc) fun k1 hk1 r hr =>
  Safe.pure _ fun k2 hk2 => by
    intro i hi
    by_cases hn : i < n
    · rw [Vector.getElem_push_lt hn]; exact (hr.1 i hn).mono hk2
    · have : i = n := by omega
      subst i; rw [Vector.getElem_push_eq]
      exact (((ha n (Nat.lt_succ_self n)).mono (le_trans hk1 hk2)).add
        ((hb n (Nat.lt_succ_self n)).mono (le_trans hk1 hk2))).add (hr.2.mono hk2)

def modSubQDiscard (a b : Word 254) : Circuit K (Word 254) := do
  let (d, cout) ← subWord a b
  rippleSum d (maskConst 254 (1 + cout) q) 0

theorem modSubQDiscard_cost (a b : Word 254) : CostIs (modSubQDiscard a b) ⟨507,507⟩ :=
  costIs_eq (CostIs.bind (subWord_cost a b) fun r => rippleSum_cost r.1 _ 0) (by
    change (⟨254,254⟩ : Count) + ⟨253,253⟩ = ⟨507,507⟩; rfl)

theorem modSubQDiscard_elab (a b : Word 254) : ElabSpec (modSubQDiscard a b) 507 :=
  (ElabSpec.bind (subWord_elab a b) fun r => rippleSum_elab r.1 _ 0).eq (by omega)

theorem modSubQDiscard_checked {aff : Prop} (a b : Word 254)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (modSubQDiscard a b) GF2Core.AffineW :=
  Checked.bind (subWord_checked a b ha hb) fun r hr =>
  rippleSum_checked r.1 (maskConst 254 (1 + r.2) q) 0
    (fun h => (hr h).1) (fun h => affine_maskConst 254 (affine_add (affine_const 1) (hr h).2) q)
    (fun _ => affine_const 0)

theorem modSubQDiscard_safe {k : ℕ} (a b : Word 254) (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (modSubQDiscard a b) (fun k' w => ReadsW k' w) :=
  Safe.bind (subWord_safe a b ha hb) fun k1 _ r hr =>
  rippleSum_safe r.1 (maskConst 254 (1 + r.2) q) 0
    hr.1 (reads_maskConst 254 ((Reads.const k1 1).add hr.2) q) (Reads.const k1 0)

end Solution.BabyJubJubScalarMulGF2.DiscardCarry
