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
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TagGridFastAdd


section


namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
open GF2Witgen GF2WitgenRns GF2RnsExtra WeierWitgen
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def fastMux (s : Wire) (x y : MontRnsWire) : Circuit K MontRnsWire := do
  let m ← muxMont s (project x) (project y)
  let u ← muxRns s x.2.2.2.1 y.2.2.2.1
  let v ← muxRns s x.2.2.2.2 y.2.2.2.2
  pure (m.1, m.2.1, m.2.2, u, v)

def fastMuxA := 509 + 2*muxRnsWidth

theorem fastMux_cost (s : Wire) (x y : MontRnsWire) : CostIs (fastMux s x y) ⟨fastMuxA, fastMuxA⟩ := by
  apply costIs_eq (CostIs.bind (muxMont_cost s (project x) (project y)) fun m =>
    CostIs.bind (muxRns_cost s x.2.2.2.1 y.2.2.2.1) fun u =>
    CostIs.bind (muxRns_cost s x.2.2.2.2 y.2.2.2.2) fun v => CostIs.pure _)
  simp [fastMuxA, count_add_mk, count_add_zero]; omega

theorem fastMux_elab (s : Wire) (x y : MontRnsWire) : ElabSpec (fastMux s x y) fastMuxA := by
  exact ElabSpec.eq (ElabSpec.bind (muxMont_elab s (project x) (project y)) fun m =>
    ElabSpec.bind (muxRns_elab s x.2.2.2.1 y.2.2.2.1) fun u =>
    ElabSpec.bind (muxRns_elab s x.2.2.2.2 y.2.2.2.2) fun v => ElabSpec.pure _) (by simp [fastMuxA]; omega)

theorem fastMux_checked {aff : Prop} (s : Wire) (x y : MontRnsWire) (hs : aff → Affine s)
    (hx : aff → AffineMR x) (hy : aff → AffineMR y) : Checked aff (fastMux s x y) AffineMR :=
  Checked.bind (muxMont_checked s (project x) (project y) hs (fun h => project_affine (hx h)) (fun h => project_affine (hy h))) fun m hm =>
  Checked.bind (muxRns_checked s x.2.2.2.1 y.2.2.2.1 hs (fun h => (hx h).2.2.2.1) (fun h => (hy h).2.2.2.1)) fun u hu =>
  Checked.bind (muxRns_checked s x.2.2.2.2 y.2.2.2.2 hs (fun h => (hx h).2.2.2.2) (fun h => (hy h).2.2.2.2)) fun v hv =>
  Checked.pure _ fun h => ⟨(hm h).1, (hm h).2.1, (hm h).2.2, hu h, hv h⟩

theorem fastMux_safe {n : ℕ} (s : Wire) (x y : MontRnsWire) (hs : Reads n s)
    (hx : ReadsMR n x) (hy : ReadsMR n y) : Safe n (fastMux s x y) ReadsMR :=
  Safe.bind (muxMont_safe s (project x) (project y) hs (project_reads hx) (project_reads hy)) fun _ h1 m hm =>
  Safe.bind (muxRns_safe s x.2.2.2.1 y.2.2.2.1 (hs.mono h1) (rnsReads_mono h1 hx.2.2.2.1) (rnsReads_mono h1 hy.2.2.2.1)) fun _ h2 u hu =>
  Safe.bind (muxRns_safe s x.2.2.2.2 y.2.2.2.2 (hs.mono (le_trans h1 h2)) (rnsReads_mono (le_trans h1 h2) hx.2.2.2.2) (rnsReads_mono (le_trans h1 h2) hy.2.2.2.2)) fun _ h3 v hv =>
  Safe.pure _ fun _ h4 => ⟨readsW_mono hm.1 (le_trans h2 (le_trans h3 h4)), readsW_mono hm.2.1 (le_trans h2 (le_trans h3 h4)), hm.2.2.mono (le_trans h2 (le_trans h3 h4)), rnsReads_mono (le_trans h3 h4) hu, rnsReads_mono h4 hv⟩

private theorem fastWireValid_of_eq (env : Environment K) {P : Point} {x r : MontWire}
    (hx : WeierWireValid env P x)
    (hu : wordVal env r.1 = wordVal env x.1)
    (hv : wordVal env r.2.1 = wordVal env x.2.1)
    (hinf : r.2.2.eval env = x.2.2.eval env) : WeierWireValid env P r := by
  refine ⟨by rw [hu]; exact hx.1, by rw [hv]; exact hx.2.1, ?_⟩
  have hrep : montRepOfEnv env r = montRepOfEnv env x := by
    unfold montRepOfEnv; rw [hu, hv, hinf]
  rw [hrep]; exact hx.2.2

theorem fastMux_sound (e : Environment K) (s : Wire) (P Q : Point) (x y : MontRnsWire)
    (hx : WeierRnsWireValid e P x) (hy : WeierRnsWireValid e Q y) :
    soundJudge e (fastMux s x y) (fun r => WeierRnsWireValid e (if s.eval e = 1 then P else Q) r) :=
  soundJudge.bind (muxMont_sound e s (project x) (project y)) fun m hm =>
  soundJudge.bind (muxRns_sound e s _ _ hx.2.2.2.1 hy.2.2.2.1) fun u hu =>
  soundJudge.bind (muxRns_sound e s _ _ hx.2.2.2.2 hy.2.2.2.2) fun v hv =>
  soundJudge.pure _ (by
    rcases f2_cases (s.eval e) with h | h
    · simp only [h, if_neg (by decide : (0 : K) ≠ 1)] at hm hu hv ⊢
      have hh := fastWireValid_of_eq e (project_valid hy) hm.1 hm.2.1 hm.2.2
      exact ⟨hh.1, hh.2.1, hh.2.2, by simpa only [hm.1, project, if_true] using hu, by simpa only [hm.2.1, project, if_true] using hv⟩
    · simp only [h, if_pos rfl] at hm hu hv ⊢
      have hh := fastWireValid_of_eq e (project_valid hx) hm.1 hm.2.1 hm.2.2
      exact ⟨hh.1, hh.2.1, hh.2.2, by simpa only [hm.1, project, if_true] using hu, by simpa only [hm.2.1, project, if_true] using hv⟩)

theorem fastMux_complete (e : ProverEnvironment K) (s : Wire) (P Q : Point) (x y : MontRnsWire)
    (hx : WeierRnsWireValid e.toEnvironment P x) (hy : WeierRnsWireValid e.toEnvironment Q y) :
    completeJudge e (fastMux s x y) (fun r => WeierRnsWireValid e.toEnvironment (if s.eval e.toEnvironment = 1 then P else Q) r) :=
  completeJudge.bind (muxMont_complete e s (project x) (project y)) fun m hm =>
  completeJudge.bind (muxRns_complete e s _ _ hx.2.2.2.1 hy.2.2.2.1) fun u hu =>
  completeJudge.bind (muxRns_complete e s _ _ hx.2.2.2.2 hy.2.2.2.2) fun v hv =>
  completeJudge.pure _ (by
    rcases f2_cases (s.eval e.toEnvironment) with h | h
    · simp only [h, if_neg (by decide : (0 : K) ≠ 1)] at hm hu hv ⊢
      have hh := fastWireValid_of_eq e.toEnvironment (project_valid hy) hm.1 hm.2.1 hm.2.2
      exact ⟨hh.1, hh.2.1, hh.2.2, by simpa only [hm.1, project, if_true] using hu, by simpa only [hm.2.1, project, if_true] using hv⟩
    · simp only [h, if_pos rfl] at hm hu hv ⊢
      have hh := fastWireValid_of_eq e.toEnvironment (project_valid hx) hm.1 hm.2.1 hm.2.2
      exact ⟨hh.1, hh.2.1, hh.2.2, by simpa only [hm.1, project, if_true] using hu, by simpa only [hm.2.1, project, if_true] using hv⟩)

end Solution.BabyJubJubScalarMulGF2.Short

end

section



namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
open GF2Witgen GF2WitgenRns GF2RnsExtra WeierWitgen
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


















end Solution.BabyJubJubScalarMulGF2.Short

end
