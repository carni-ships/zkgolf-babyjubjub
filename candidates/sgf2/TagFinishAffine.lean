import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.TagFinishAffineCircuit

namespace OptTagFinish
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontRnsStep Short
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def ca : ℕ := 16844677244244390442524007062882072103043144410301043074654172183949743209193
def cb : ℕ := 5207167245944361550688922101840675726116230069291695210849463345244271118934

def tagFinishAffine (m : MontRnsWire) : Circuit K Unit :=
  tagAffineCheck m.1 253 (by decide)

theorem cost (m : MontRnsWire) : CostIs (tagFinishAffine m) ⟨0, 253⟩ :=
  tagAffineCheck_cost m.1 253 (by decide)

theorem elaboration (m : MontRnsWire) : ElabSpec (tagFinishAffine m) 0 :=
  tagAffineCheck_elab m.1 253 (by decide)

theorem checked {aff : Prop} (m : MontRnsWire) (hm : aff → AffineMR m) :
    Checked aff (tagFinishAffine m) (fun _ => True) :=
  tagAffineCheck_checked m.1 (fun h => (hm h).1) 253 (by decide)

theorem safe {n : ℕ} (m : MontRnsWire) : Safe n (tagFinishAffine m) (fun _ _ => True) :=
  tagAffineCheck_safe m.1 253 (by decide)

theorem sound (env : Environment K) (m : MontRnsWire) :
    soundJudge env (tagFinishAffine m) (fun _ => wordVal env m.1 = ca ∨ wordVal env m.1 = cb) :=
  soundJudge.weaken (tagAffineCheck_sound env m.1 253 (by decide)) fun _ h =>
    (tagAffineCheck_raw_iff env m.1).mp h

theorem complete (env : ProverEnvironment K) (m : MontRnsWire)
    (h : wordVal env.toEnvironment m.1 = ca ∨ wordVal env.toEnvironment m.1 = cb) :
    completeJudge env (tagFinishAffine m) (fun _ => True) :=
  tagAffineCheck_complete env m.1 253 (by decide) ((tagAffineCheck_raw_iff env.toEnvironment m.1).mpr h)









end OptTagFinish
