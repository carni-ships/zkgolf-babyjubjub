import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FusedKPrefix
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
namespace Solution.BabyJubJubScalarMulGF2.FusedBindClosed
open Challenge.F2Bits Challenge.WitgenIR Witgen
open GF2Core GF2Witgen GF2WitgenRns WitgenNat WitgenBigNat MontIR MontFermat
open Montgomery.Native64x8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem divStep_lengths (n : List ℕ) (b : ℕ) (st : List ℕ × List ℕ) :
    (divStep n b st).1.length = st.1.length ∧ (divStep n b st).2.length = st.2.length := by
  simp only [divStep]
  split <;> simp [length_shl1, length_subb]

theorem divIter_lengths (n x : List ℕ) (bits : ℕ) (q r : List ℕ) : ∀ j,
    (divIter n x bits q r j).1.length = q.length ∧
    (divIter n x bits q r j).2.length = r.length := by
  intro j
  induction j with
  | zero => simp [divIter]
  | succ j ih =>
    simp only [divIter]
    have h := divStep_lengths n (bitAt x (bits - 1 - j)) (divIter n x bits q r j)
    exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩

theorem y3_rem_length (m xp xd yp : Word 254) (env : ProverEnvironment K) :
    ((FusedPrefix.y3Value m xp xd yp env).2.take 8).length = 8 := by
  unfold FusedPrefix.y3Value divmod
  rw [List.length_take, (divIter_lengths _ _ _ _ _ _).2]
  decide

theorem computes_stages (S : Array (Step K)) (m xp xd yp : Word 254) :
    Computes FusedBind.PrefixEvals S (FusedBind.stages m xp xd yp) (FusedBind.prefixValue m xp xd yp) :=
  FusedBind.computes_prefix S m xp xd yp (y3_rem_length m xp xd yp)
end Solution.BabyJubJubScalarMulGF2.FusedBindClosed
