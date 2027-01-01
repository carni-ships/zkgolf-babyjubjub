import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Signed5Witgen
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.TagFinishAffineMath
import Solution.BabyJubJubScalarMulGF2.TagLooseDouble

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def ca : ℕ := 16844677244244390442524007062882072103043144410301043074654172183949743209193
private def cb : ℕ := 5207167245944361550688922101840675726116230069291695210849463345244271118934

/-- The left and right sides of a non-pivot tag affine-line equation. -/
def tagAffineLeft (x : Word 254) (i : ℕ) (hi : i < 253) : Wire :=
  x[i + 1] + (if ca.testBit (i + 1) then 1 else 0)

def tagAffineRight (x : Word 254) (i : ℕ) (_hi : i < 253) : Wire :=
  if ca.testBit (i + 1) != cb.testBit (i + 1) then
    x[0] + (if ca.testBit 0 then 1 else 0)
  else 0

def tagAffineCheck (x : Word 254) : (i : ℕ) → i ≤ 253 → Circuit K Unit
  | 0, _ => pure ()
  | i + 1, hi => do
    tagAffineCheck x i (by omega)
    assertEqWire (tagAffineLeft x i (by omega)) (tagAffineRight x i (by omega))

theorem tagAffineCheck_cost (x : Word 254) :
    ∀ (i : ℕ) (hi : i ≤ 253), CostIs (tagAffineCheck x i hi) ⟨0, i⟩
  | 0, _ => CostIs.pure ()
  | i + 1, hi =>
    costIs_eq (CostIs.bind (tagAffineCheck_cost x i (by omega)) fun _ => assertEqWire_cost _ _) rfl

theorem tagAffineCheck_elab (x : Word 254) :
    ∀ (i : ℕ) (hi : i ≤ 253), ElabSpec (tagAffineCheck x i hi) 0
  | 0, _ => ElabSpec.pure ()
  | i + 1, hi =>
    ElabSpec.eq (ElabSpec.bind (tagAffineCheck_elab x i (by omega)) fun _ => assertEqWire_elab _ _) (by omega)

theorem tagAffineCheck_checked {aff : Prop} (x : Word 254) (hx : aff → GF2Core.AffineW x) :
    ∀ (i : ℕ) (hi : i ≤ 253), Checked aff (tagAffineCheck x i hi) (fun _ => True)
  | 0, _ => Checked.pure () fun _ => trivial
  | i + 1, hi =>
    Checked.bind (tagAffineCheck_checked x hx i (by omega)) fun _ _ =>
    assertEqWire_checked _ _ (fun h => by
      unfold tagAffineLeft
      apply affine_add (hx h (i + 1) (by omega))
      split <;> exact affine_const _) (fun h => by
      unfold tagAffineRight
      split
      · apply affine_add (hx h 0 (by omega))
        split <;> exact affine_const _
      · exact affine_const _)

theorem tagAffineCheck_safe {n : ℕ} (x : Word 254) :
    ∀ (i : ℕ) (hi : i ≤ 253), Safe n (tagAffineCheck x i hi) (fun _ _ => True)
  | 0, _ => Safe.pure () fun _ _ => trivial
  | i + 1, hi =>
    Safe.bind (tagAffineCheck_safe x i (by omega)) fun k _ _ _ =>
    assertEqWire_safe k _ _

theorem tagAffineCheck_sound (env : Environment K) (x : Word 254) :
    ∀ (i : ℕ) (hi : i ≤ 253),
      soundJudge env (tagAffineCheck x i hi) (fun _ => ∀ j (hj : j < i),
        (tagAffineLeft x j (by omega)).eval env = (tagAffineRight x j (by omega)).eval env)
  | 0, _ => soundJudge.pure () fun _ hj => by omega
  | i + 1, hi =>
    soundJudge.bind (tagAffineCheck_sound env x i (by omega)) fun _ hprev =>
    soundJudge.weaken (assertEqWire_sound env _ _) fun _ hcur j hj => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact hprev j hlt
      · exact hcur

theorem tagAffineCheck_complete (env : ProverEnvironment K) (x : Word 254) :
    ∀ (i : ℕ) (hi : i ≤ 253),
      (∀ j (hj : j < i), (tagAffineLeft x j (by omega)).eval env.toEnvironment =
        (tagAffineRight x j (by omega)).eval env.toEnvironment) →
      completeJudge env (tagAffineCheck x i hi) (fun _ => True)
  | 0, _, _ => completeJudge.pure () trivial
  | i + 1, hi, hall =>
    completeJudge.bind (tagAffineCheck_complete env x i (by omega) fun j hj => hall j (by omega)) fun _ _ =>
    assertEqWire_complete env _ _ (hall i (by omega))
private def tagBit (n : ℕ) (i : Fin 254) : K := if n.testBit i.val then 1 else 0

private theorem tagAffine_equation (env : Environment K) (x : Word 254)
    (j : ℕ) (hj : j < 253) :
    (tagAffineLeft x j hj).eval env = (tagAffineRight x j hj).eval env ↔
      x[j + 1].eval env + tagBit ca ⟨j + 1, by omega⟩ =
        (x[0].eval env + tagBit ca 0) *
          (tagBit ca ⟨j + 1, by omega⟩ + tagBit cb ⟨j + 1, by omega⟩) := by
  unfold tagAffineLeft tagAffineRight tagBit
  cases ha : ca.testBit (j + 1) <;> cases hb : cb.testBit (j + 1) <;>
    simp [ha, hb, ca, Expression.eval, f2_add_self]

theorem tagAffineCheck_line_iff (env : Environment K) (x : Word 254) :
    (∀ j (hj : j < 253), (tagAffineLeft x j hj).eval env =
      (tagAffineRight x j hj).eval env) ↔
    (fun i : Fin 254 => x[i.val].eval env) = tagBit ca ∨
      (fun i : Fin 254 => x[i.val].eval env) = tagBit cb := by
  rw [← affine_line_iff (0 : Fin 254) _ _ _ (by decide)]
  constructor
  · intro h i hi
    have hz : 0 < i.val := by
      have : i.val ≠ 0 := by intro h0; apply hi; apply Fin.ext; simpa using h0
      omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.val ≠ 0)
    have hfin : i = ⟨j + 1, by omega⟩ := Fin.ext hj
    rw [hfin]
    simpa using (tagAffine_equation env x j (by omega)).mp (h j (by omega))
  · intro h j hj
    apply (tagAffine_equation env x j hj).mpr
    simpa using h ⟨j + 1, by omega⟩ (by intro he; have := congrArg Fin.val he; simp at this)

private theorem tagBit_wordVal_iff (env : Environment K) (x : Word 254) (n : ℕ)
    (hn : n < 2 ^ 254) :
    (fun i : Fin 254 => x[i.val].eval env) = tagBit n ↔ wordVal env x = n := by
  have hc (i : Fin 254) : ((constWord 254 n)[i.val].eval env) = tagBit n i := by
    simp only [constWord, Vector.getElem_ofFn, constBit, tagBit]
    cases n.testBit i.val <;> rfl
  constructor
  · intro h
    have he : wordVal env x = wordVal env (constWord 254 n) := by
      apply wordVal_ext
      intro i hi
      simpa [hc ⟨i, hi⟩] using congrFun h ⟨i, hi⟩
    rw [wordVal_constWord, Nat.mod_eq_of_lt hn] at he
    exact he
  · intro h
    funext i
    rw [← hc i]
    apply ZMod.val_injective
    rw [← GF2Signed5Recode.wordVal_bit_at' env x i.val i.isLt,
      ← GF2Signed5Recode.wordVal_bit_at' env (constWord 254 n) i.val i.isLt,
      wordVal_constWord, Nat.mod_eq_of_lt hn, h]

theorem tagAffineCheck_raw_iff (env : Environment K) (x : Word 254) :
    (∀ j (hj : j < 253), (tagAffineLeft x j hj).eval env =
      (tagAffineRight x j hj).eval env) ↔ wordVal env x = ca ∨ wordVal env x = cb := by
  rw [tagAffineCheck_line_iff, tagBit_wordVal_iff env x ca (by decide),
    tagBit_wordVal_iff env x cb (by decide)]

end Solution.BabyJubJubScalarMulGF2.Short
