import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont

/- Unelaborated research draft. The assembled circuit has no proved semantic
   contract yet; in particular its padded word is not a full 31-bit RNS limb. -/
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.P2Producer

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont

def middle (a : Word 31) : Word 28 := sliceWord 1 28 a

def middleConstant : ℕ := (negX4Nat / 2) % 2 ^ 28

def highBit (a : Word 31) (carry : Wire) : Wire :=
  a[29] + constBit (negX4Nat.testBit 29) + 1 + carry

def assemble (a : Word 31) (r : Word 28 × Wire) : Word 31 :=
  ((#v[a[0]] ++ r.1).push (highBit a r.2)).push 0

/-- Only bits 0–29 have intended subtraction semantics; bit 30 is zero. -/
def subtractLow30 (a : Word 31) : Circuit K (Word 31) := do
  let r ← subConstRight (middle a) middleConstant
  pure (assemble a r)

/-- Intended contract, deliberately only modulo 2^30. -/
def Low30Represents (env : Environment K) (a out : Word 31) : Prop :=
  (wordVal env (sliceWord 0 30 out) : ℤ) ≡
    (wordVal env a : ℤ) - (negX4Nat : ℤ) [ZMOD (2 ^ 30 : ℤ)]

-- These are proof attempts, not evidence until elaborated and kernel checked.
theorem subtractLow30_cost (a : Word 31) :
    CostIs (subtractLow30 a) ⟨27, 27⟩ :=
  costIs_eq (CostIs.bind (subConstRight_cost (middle a) middleConstant)
    fun _ => CostIs.pure _) (by rfl)

theorem subtractLow30_elab (a : Word 31) :
    ElabSpec (subtractLow30 a) 27 :=
  (ElabSpec.bind (subConstRight_elab (middle a) middleConstant)
    fun _ => ElabSpec.pure _).eq (by omega)

theorem middle_affine (a : Word 31) (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (middle a) :=
  affine_sliceWord 1 28 ha

theorem middle_reads {k : ℕ} (a : Word 31) (ha : ReadsW k a) :
    ReadsW k (middle a) :=
  reads_sliceWord 1 28 ha

-- The analogous helpers in GF2Arith are private and cannot be imported by name.
private theorem affine_constBit_draft (b : Bool) : Affine (constBit b) := by
  cases b <;> exact affine_const _

private theorem reads_constBit_draft (k : ℕ) (b : Bool) : Reads k (constBit b) := by
  cases b <;> exact Reads.const _ _

theorem highBit_affine (a : Word 31) (carry : Wire)
    (ha : GF2Core.AffineW a) (hc : Affine carry) :
    Affine (highBit a carry) := by
  unfold highBit
  exact affine_add (affine_add (affine_add (ha 29 (by decide))
    (affine_constBit_draft _)) (affine_const 1)) hc

theorem highBit_reads {k : ℕ} (a : Word 31) (carry : Wire)
    (ha : ReadsW k a) (hc : Reads k carry) :
    Reads k (highBit a carry) := by
  unfold highBit
  exact (((ha 29 (by decide)).add (reads_constBit_draft k _)).add
    (Reads.const k 1)).add hc

-- The following only establish the middle primitive's existing arithmetic
-- relation, not soundness or completeness of the assembled low-30 result.
theorem middle_sound (env : Environment K) (a : Word 31) :
    soundJudge env (subConstRight (middle a) middleConstant) (fun r =>
      wordVal env (middle a) + 2 ^ 28 = wordVal env r.1 +
        wordVal env (constWord 28 middleConstant) + 2 ^ 28 * (r.2.eval env).val) :=
  subConstRight_sound env (middle a) middleConstant

theorem middle_complete (env : ProverEnvironment K) (a : Word 31) :
    completeJudge env (subConstRight (middle a) middleConstant) (fun r =>
      wordVal env.toEnvironment (middle a) + 2 ^ 28 =
        wordVal env.toEnvironment r.1 +
        wordVal env.toEnvironment (constWord 28 middleConstant) +
        2 ^ 28 * (r.2.eval env.toEnvironment).val) :=
  subConstRight_complete env (middle a) middleConstant

end Solution.BabyJubJubScalarMulFixedBaseGF2.P2Producer
