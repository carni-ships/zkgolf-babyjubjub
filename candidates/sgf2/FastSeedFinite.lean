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
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2Mux8Coordinates
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2SeedSelect
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedGridRns
import Solution.BabyJubJubScalarMulGF2.OddGF2SignedRowTag

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve add zero)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
open Solution.BabyJubJubScalarMulGF2.MontComplete Solution.BabyJubJubScalarMulGF2.MontCurve Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.Short
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Finite multiplexer: both inputs have zero infinity bit, so the infinity mux gate is
    omitted and the output infinity bit is the literal zero wire. -/
def muxMontZero (s : Wire) (x y : MontWire) : Circuit K MontWire := do
  let u ← muxWord s x.1 y.1
  let v ← muxWord s x.2.1 y.2.1
  pure (u, v, (0 : Wire))

theorem muxMontZero_cost (s : Wire) (x y : MontWire) :
    CostIs (muxMontZero s x y) ⟨508, 508⟩ :=
  costIs_eq
    (CostIs.bind (muxWord_cost s x.1 y.1) fun _ =>
     CostIs.bind (muxWord_cost s x.2.1 y.2.1) fun _ =>
     CostIs.pure _)
    (by simp only [count_add_mk, Count.zero])

theorem muxMontZero_elab (s : Wire) (x y : MontWire) :
    ElabSpec (muxMontZero s x y) 508 :=
  ElabSpec.eq
    (ElabSpec.bind (muxWord_elab s x.1 y.1) fun _ =>
     ElabSpec.bind (muxWord_elab s x.2.1 y.2.1) fun _ =>
     ElabSpec.pure _)
    (by omega)

theorem muxMontZero_checked {aff : Prop} (s : Wire) (x y : MontWire)
    (hs : aff → Affine s) (hx : aff → AffineM x) (hy : aff → AffineM y) :
    Checked aff (muxMontZero s x y) AffineM :=
  Checked.bind (muxWord_checked s x.1 y.1 hs (fun h => (hx h).1) (fun h => (hy h).1)) fun u hu =>
  Checked.bind (muxWord_checked s x.2.1 y.2.1 hs (fun h => (hx h).2.1) (fun h => (hy h).2.1)) fun v hv =>
  Checked.pure (u, v, (0 : Wire)) fun h => ⟨hu h, hv h, affine_const 0⟩

theorem muxMontZero_safe {k : ℕ} (s : Wire) (x y : MontWire)
    (hs : Reads k s) (hx : ReadsM k x) (hy : ReadsM k y) :
    Safe k (muxMontZero s x y) (fun m r => ReadsM m r) :=
  Safe.bind (muxWord_safe s x.1 y.1 hs hx.1 hy.1) fun _ hm1 u hu =>
  Safe.bind (muxWord_safe s x.2.1 y.2.1 (hs.mono hm1) (readsW_mono hx.2.1 hm1) (readsW_mono hy.2.1 hm1))
    fun _ hm2 v hv =>
  Safe.pure (u, v, (0 : Wire)) fun _ hk =>
    ⟨readsW_mono hu (le_trans hm2 hk), readsW_mono hv hk, Reads.const _ 0⟩

theorem muxMontZero_sound (env : Environment K) (s : Wire) (x y : MontWire) :
    soundJudge env (muxMontZero s x y) (fun r =>
      wordVal env r.1 = (if s.eval env = 1 then wordVal env x.1 else wordVal env y.1) ∧
      wordVal env r.2.1 = (if s.eval env = 1 then wordVal env x.2.1 else wordVal env y.2.1) ∧
      r.2.2.eval env = 0) :=
  soundJudge.bind (muxWord_sound env s x.1 y.1) fun u hu =>
  soundJudge.bind (muxWord_sound env s x.2.1 y.2.1) fun v hv =>
  soundJudge.pure (u, v, (0 : Wire)) ⟨hu, hv, rfl⟩

theorem muxMontZero_complete (env : ProverEnvironment K) (s : Wire) (x y : MontWire) :
    completeJudge env (muxMontZero s x y) (fun r =>
      wordVal env.toEnvironment r.1 =
        (if s.eval env.toEnvironment = 1 then wordVal env.toEnvironment x.1 else wordVal env.toEnvironment y.1) ∧
      wordVal env.toEnvironment r.2.1 =
        (if s.eval env.toEnvironment = 1 then wordVal env.toEnvironment x.2.1 else wordVal env.toEnvironment y.2.1) ∧
      r.2.2.eval env.toEnvironment = 0) :=
  completeJudge.bind (muxWord_complete env s x.1 y.1) fun u hu =>
  completeJudge.bind (muxWord_complete env s x.2.1 y.2.1) fun v hv =>
  completeJudge.pure (u, v, (0 : Wire)) ⟨hu, hv, rfl⟩

private theorem weierWireValid_of_eq (env : Environment K) {P : Point} {x r : MontWire}
    (hx : WeierWireValid env P x)
    (hu : wordVal env r.1 = wordVal env x.1)
    (hv : wordVal env r.2.1 = wordVal env x.2.1)
    (hinf : r.2.2.eval env = x.2.2.eval env) :
    WeierWireValid env P r := by
  refine ⟨by rw [hu]; exact hx.1, by rw [hv]; exact hx.2.1, ?_⟩
  have hrep : montRepOfEnv env r = montRepOfEnv env x := by
    unfold montRepOfEnv; rw [hu, hv, hinf]
  rw [hrep]; exact hx.2.2

theorem muxWeierZero_sound (env : Environment K) (s : Wire) (P1 P0 : Point) (x y : MontWire)
    (hx : WeierWireValid env P1 x) (hy : WeierWireValid env P0 y)
    (hx0 : x.2.2.eval env = 0) (hy0 : y.2.2.eval env = 0) :
    soundJudge env (muxMontZero s x y) (fun r =>
      WeierWireValid env (if s.eval env = 1 then P1 else P0) r ∧ r.2.2.eval env = 0) :=
  soundJudge.weaken (muxMontZero_sound env s x y) fun r ⟨hu, hv, hinf⟩ => by
    rcases f2_cases (s.eval env) with hs | hs
    · rw [hs, if_neg (by decide : (0 : K) ≠ 1)] at hu hv ⊢
      refine ⟨weierWireValid_of_eq env hy hu hv ?_, hinf⟩
      rw [hinf, hy0]
    · rw [hs, if_pos rfl] at hu hv ⊢
      refine ⟨weierWireValid_of_eq env hx hu hv ?_, hinf⟩
      rw [hinf, hx0]

theorem muxWeierZero_complete (env : ProverEnvironment K) (s : Wire) (P1 P0 : Point) (x y : MontWire)
    (hx : WeierWireValid env.toEnvironment P1 x) (hy : WeierWireValid env.toEnvironment P0 y)
    (hx0 : x.2.2.eval env.toEnvironment = 0) (hy0 : y.2.2.eval env.toEnvironment = 0) :
    completeJudge env (muxMontZero s x y) (fun r =>
      WeierWireValid env.toEnvironment (if s.eval env.toEnvironment = 1 then P1 else P0) r ∧
        r.2.2.eval env.toEnvironment = 0) :=
  completeJudge.weaken (muxMontZero_complete env s x y) fun r ⟨hu, hv, hinf⟩ => by
    rcases f2_cases (s.eval env.toEnvironment) with hs | hs
    · rw [hs, if_neg (by decide : (0 : K) ≠ 1)] at hu hv ⊢
      refine ⟨weierWireValid_of_eq env.toEnvironment hy hu hv ?_, hinf⟩
      rw [hinf, hy0]
    · rw [hs, if_pos rfl] at hu hv ⊢
      refine ⟨weierWireValid_of_eq env.toEnvironment hx hu hv ?_, hinf⟩
      rw [hinf, hx0]

def muxWeier4Zero (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire) : Circuit K MontWire := do
  let lo ← muxMontZero b0 m1 m0
  let hi ← muxMontZero b0 m3 m2
  muxMontZero b1 hi lo

theorem muxWeier4Zero_cost (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire) :
    CostIs (muxWeier4Zero b0 b1 m0 m1 m2 m3) ⟨1524, 1524⟩ :=
  costIs_eq
    (CostIs.bind (muxMontZero_cost b0 m1 m0) fun lo =>
     CostIs.bind (muxMontZero_cost b0 m3 m2) fun hi =>
     muxMontZero_cost b1 hi lo)
    (by simp only [count_add_mk])

theorem muxWeier4Zero_elab (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire) :
    ElabSpec (muxWeier4Zero b0 b1 m0 m1 m2 m3) 1524 :=
  ElabSpec.eq
    (ElabSpec.bind (muxMontZero_elab b0 m1 m0) fun lo =>
     ElabSpec.bind (muxMontZero_elab b0 m3 m2) fun hi =>
     muxMontZero_elab b1 hi lo)
    (by omega)

theorem muxWeier4Zero_checked {aff : Prop} (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire)
    (hb0 : aff → Affine b0) (hb1 : aff → Affine b1)
    (hm0 : aff → AffineM m0) (hm1 : aff → AffineM m1)
    (hm2 : aff → AffineM m2) (hm3 : aff → AffineM m3) :
    Checked aff (muxWeier4Zero b0 b1 m0 m1 m2 m3) AffineM :=
  Checked.bind (muxMontZero_checked b0 m1 m0 hb0 hm1 hm0) fun lo hlo =>
  Checked.bind (muxMontZero_checked b0 m3 m2 hb0 hm3 hm2) fun hi hhi =>
  muxMontZero_checked b1 hi lo hb1 hhi hlo

theorem muxWeier4Zero_safe {n : ℕ} (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire)
    (hb0 : Reads n b0) (hb1 : Reads n b1)
    (hm0 : ReadsM n m0) (hm1 : ReadsM n m1) (hm2 : ReadsM n m2) (hm3 : ReadsM n m3) :
    Safe n (muxWeier4Zero b0 b1 m0 m1 m2 m3) ReadsM :=
  Safe.bind (muxMontZero_safe b0 m1 m0 hb0 hm1 hm0) fun _ h1 lo hlo =>
  Safe.bind (muxMontZero_safe b0 m3 m2 (hb0.mono h1) (readsM_mono hm3 h1) (readsM_mono hm2 h1))
    fun _ h2 hi hhi =>
  muxMontZero_safe b1 hi lo (hb1.mono (le_trans h1 h2)) hhi (readsM_mono hlo h2)

theorem muxWeier4Zero_sound (env : Environment K) (b0 b1 : Wire)
    (P0 P1 P2 P3 : Point) (m0 m1 m2 m3 : MontWire)
    (h0 : WeierWireValid env P0 m0) (h1 : WeierWireValid env P1 m1)
    (h2 : WeierWireValid env P2 m2) (h3 : WeierWireValid env P3 m3)
    (hi0 : m0.2.2.eval env = 0) (hi1 : m1.2.2.eval env = 0)
    (hi2 : m2.2.2.eval env = 0) (hi3 : m3.2.2.eval env = 0) :
    soundJudge env (muxWeier4Zero b0 b1 m0 m1 m2 m3) (fun r =>
      WeierWireValid env (match (b0.eval env).val + 2 * (b1.eval env).val with
        | 0 => P0 | 1 => P1 | 2 => P2 | _ => P3) r ∧ r.2.2.eval env = 0) :=
  soundJudge.bind (muxWeierZero_sound env b0 P1 P0 m1 m0 h1 h0 hi1 hi0) fun lo hlo =>
  soundJudge.bind (muxWeierZero_sound env b0 P3 P2 m3 m2 h3 h2 hi3 hi2) fun hi hhi =>
  soundJudge.weaken (muxWeierZero_sound env b1 _ _ hi lo hhi.1 hlo.1 hhi.2 hlo.2) (fun r hr => by
    rcases f2_cases (b0.eval env) with hb0 | hb0 <;> rcases f2_cases (b1.eval env) with hb1 | hb1
    · rw [hb0, hb1, if_neg (by decide : (0 : K) ≠ 1), if_neg (by decide : (0 : K) ≠ 1)] at hr
      rw [hb0, hb1]; exact hr
    · rw [hb0, hb1, if_pos rfl, if_neg (by decide : (0 : K) ≠ 1)] at hr
      rw [hb0, hb1]; exact hr
    · rw [hb0, hb1, if_neg (by decide : (0 : K) ≠ 1), if_pos rfl] at hr
      rw [hb0, hb1]; exact hr
    · rw [hb0, hb1, if_pos rfl, if_pos rfl] at hr
      rw [hb0, hb1]; exact hr)

theorem muxWeier4Zero_complete (env : ProverEnvironment K) (b0 b1 : Wire)
    (P0 P1 P2 P3 : Point) (m0 m1 m2 m3 : MontWire)
    (h0 : WeierWireValid env.toEnvironment P0 m0) (h1 : WeierWireValid env.toEnvironment P1 m1)
    (h2 : WeierWireValid env.toEnvironment P2 m2) (h3 : WeierWireValid env.toEnvironment P3 m3)
    (hi0 : m0.2.2.eval env.toEnvironment = 0) (hi1 : m1.2.2.eval env.toEnvironment = 0)
    (hi2 : m2.2.2.eval env.toEnvironment = 0) (hi3 : m3.2.2.eval env.toEnvironment = 0) :
    completeJudge env (muxWeier4Zero b0 b1 m0 m1 m2 m3) (fun r =>
      WeierWireValid env.toEnvironment
        (match (b0.eval env.toEnvironment).val + 2 * (b1.eval env.toEnvironment).val with
          | 0 => P0 | 1 => P1 | 2 => P2 | _ => P3) r ∧
        r.2.2.eval env.toEnvironment = 0) :=
  completeJudge.bind (muxWeierZero_complete env b0 P1 P0 m1 m0 h1 h0 hi1 hi0) fun lo hlo =>
  completeJudge.bind (muxWeierZero_complete env b0 P3 P2 m3 m2 h3 h2 hi3 hi2) fun hi hhi =>
  completeJudge.weaken (muxWeierZero_complete env b1 _ _ hi lo hhi.1 hlo.1 hhi.2 hlo.2) (fun r hr => by
    rcases f2_cases (b0.eval env.toEnvironment) with hb0 | hb0 <;>
      rcases f2_cases (b1.eval env.toEnvironment) with hb1 | hb1
    · rw [hb0, hb1, if_neg (by decide : (0 : K) ≠ 1), if_neg (by decide : (0 : K) ≠ 1)] at hr
      rw [hb0, hb1]; exact hr
    · rw [hb0, hb1, if_pos rfl, if_neg (by decide : (0 : K) ≠ 1)] at hr
      rw [hb0, hb1]; exact hr
    · rw [hb0, hb1, if_neg (by decide : (0 : K) ≠ 1), if_pos rfl] at hr
      rw [hb0, hb1]; exact hr
    · rw [hb0, hb1, if_pos rfl, if_pos rfl] at hr
      rw [hb0, hb1]; exact hr)

def oddSeedMuxZero (bits : Wire × Wire × Wire) (cells : Vector MontWire 8) : Circuit K MontWire := do
  let lo ← muxWeier4Zero bits.1 bits.2.1 cells[0] cells[1] cells[2] cells[3]
  let hi ← muxWeier4Zero bits.1 bits.2.1 cells[4] cells[5] cells[6] cells[7]
  muxMontZero bits.2.2 hi lo

theorem oddSeedMuxZero_cost (bits : Wire × Wire × Wire) (cells : Vector MontWire 8) :
    CostIs (oddSeedMuxZero bits cells) ⟨3556, 3556⟩ :=
  costIs_eq
    (CostIs.bind (muxWeier4Zero_cost _ _ _ _ _ _) fun lo =>
     CostIs.bind (muxWeier4Zero_cost _ _ _ _ _ _) fun hi =>
     muxMontZero_cost _ hi lo)
    (by simp only [count_add_mk])

theorem oddSeedMuxZero_elab (bits : Wire × Wire × Wire) (cells : Vector MontWire 8) :
    ElabSpec (oddSeedMuxZero bits cells) 3556 :=
  ElabSpec.eq
    (ElabSpec.bind (muxWeier4Zero_elab _ _ _ _ _ _) fun lo =>
     ElabSpec.bind (muxWeier4Zero_elab _ _ _ _ _ _) fun hi =>
     muxMontZero_elab _ hi lo)
    (by omega)

theorem oddSeedMuxZero_checked {aff : Prop} (bits : Wire × Wire × Wire) (cells : Vector MontWire 8)
    (hb : aff → Affine bits.1 ∧ Affine bits.2.1 ∧ Affine bits.2.2)
    (hc : aff → ∀ i (hi : i < 8), AffineM cells[i]) :
    Checked aff (oddSeedMuxZero bits cells) AffineM := by
  unfold oddSeedMuxZero
  refine Checked.bind (muxWeier4Zero_checked _ _ _ _ _ _ (fun h => (hb h).1) (fun h => (hb h).2.1)
    (fun h => hc h 0 (by decide)) (fun h => hc h 1 (by decide))
    (fun h => hc h 2 (by decide)) (fun h => hc h 3 (by decide))) fun lo hlo => ?_
  refine Checked.bind (muxWeier4Zero_checked _ _ _ _ _ _ (fun h => (hb h).1) (fun h => (hb h).2.1)
    (fun h => hc h 4 (by decide)) (fun h => hc h 5 (by decide))
    (fun h => hc h 6 (by decide)) (fun h => hc h 7 (by decide))) fun hi hhi => ?_
  exact muxMontZero_checked _ _ _ (fun h => (hb h).2.2) hhi hlo

theorem oddSeedMuxZero_safe {n : ℕ} (bits : Wire × Wire × Wire) (cells : Vector MontWire 8)
    (hb : Reads n bits.1 ∧ Reads n bits.2.1 ∧ Reads n bits.2.2)
    (hc : ∀ i (hi : i < 8), ReadsM n cells[i]) :
    Safe n (oddSeedMuxZero bits cells) ReadsM := by
  unfold oddSeedMuxZero
  refine Safe.bind (muxWeier4Zero_safe _ _ _ _ _ _ hb.1 hb.2.1
    (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide)) (hc 3 (by decide)))
    fun k hk lo hlo => ?_
  refine Safe.bind (muxWeier4Zero_safe _ _ _ _ _ _ (hb.1.mono hk) (hb.2.1.mono hk)
    (readsM_mono (hc 4 (by decide)) hk) (readsM_mono (hc 5 (by decide)) hk)
    (readsM_mono (hc 6 (by decide)) hk) (readsM_mono (hc 7 (by decide)) hk))
    fun m hm hi hhi => ?_
  exact muxMontZero_safe _ _ _ (hb.2.2.mono (by omega)) hhi (readsM_mono hlo hm)

theorem oddSeedMuxZero_sound (e : Environment K) (bits : Wire × Wire × Wire)
    (cells : Vector MontWire 8) (p : Fin 8 → Point)
    (h : ∀ d : Fin 8, WeierWireValid e (p d) cells[d])
    (hinf : ∀ d : Fin 8, cells[d].2.2.eval e = 0) :
    soundJudge e (oddSeedMuxZero bits cells) (WeierWireValid e (oddSeedMuxPoint e bits p)) := by
  unfold oddSeedMuxZero oddSeedMuxPoint
  apply soundJudge.bind (muxWeier4Zero_sound e _ _ _ _ _ _ _ _ _ _
    (h 0) (h 1) (h 2) (h 3) (hinf 0) (hinf 1) (hinf 2) (hinf 3)); intro lo hlo
  apply soundJudge.bind (muxWeier4Zero_sound e _ _ _ _ _ _ _ _ _ _
    (h 4) (h 5) (h 6) (h 7) (hinf 4) (hinf 5) (hinf 6) (hinf 7)); intro hi hhi
  exact (muxWeierZero_sound e _ _ _ hi lo hhi.1 hlo.1 hhi.2 hlo.2).weaken (fun _ hr => hr.1)

theorem oddSeedMuxZero_complete (e : ProverEnvironment K) (bits : Wire × Wire × Wire)
    (cells : Vector MontWire 8) (p : Fin 8 → Point)
    (h : ∀ d : Fin 8, WeierWireValid e.toEnvironment (p d) cells[d])
    (hinf : ∀ d : Fin 8, cells[d].2.2.eval e.toEnvironment = 0) :
    completeJudge e (oddSeedMuxZero bits cells)
      (WeierWireValid e.toEnvironment (oddSeedMuxPoint e.toEnvironment bits p)) := by
  unfold oddSeedMuxZero oddSeedMuxPoint
  apply completeJudge.bind (muxWeier4Zero_complete e _ _ _ _ _ _ _ _ _ _
    (h 0) (h 1) (h 2) (h 3) (hinf 0) (hinf 1) (hinf 2) (hinf 3)); intro lo hlo
  apply completeJudge.bind (muxWeier4Zero_complete e _ _ _ _ _ _ _ _ _ _
    (h 4) (h 5) (h 6) (h 7) (hinf 4) (hinf 5) (hinf 6) (hinf 7)); intro hi hhi
  exact (muxWeierZero_complete e _ _ _ hi lo hhi.1 hlo.1 hhi.2 hlo.2).weaken (fun _ hr => hr.1)

private theorem muxMontZero_coords_sound (e : Environment K) (s : Wire) (x y : MontWire) :
    soundJudge e (muxMontZero s x y) (fun z => muxCoords e z (if s.eval e = 1 then x else y)) := by
  refine soundJudge.weaken (muxMontZero_sound e s x y) ?_
  intro z hz
  unfold muxCoords
  by_cases hs : s.eval e = 1 <;> simp [hs, hz.1, hz.2.1]

private theorem muxMontZero_coords_complete (e : ProverEnvironment K) (s : Wire) (x y : MontWire) :
    completeJudge e (muxMontZero s x y)
      (fun z => muxCoords e.toEnvironment z (if s.eval e.toEnvironment = 1 then x else y)) := by
  refine completeJudge.weaken (muxMontZero_complete e s x y) ?_
  intro z hz
  unfold muxCoords
  by_cases hs : s.eval e.toEnvironment = 1 <;> simp [hs, hz.1, hz.2.1]

private theorem mux4CoordsZero_sound (e : Environment K) (b0 b1 : Wire)
    (m0 m1 m2 m3 : MontWire) :
    soundJudge e (muxWeier4Zero b0 b1 m0 m1 m2 m3)
      (fun z => muxCoords e z (mux4Chosen e b0 b1 m0 m1 m2 m3)) := by
  unfold muxWeier4Zero
  apply soundJudge.bind (muxMontZero_coords_sound e b0 m1 m0); intro lo hlo
  apply soundJudge.bind (muxMontZero_coords_sound e b0 m3 m2); intro hi hhi
  apply soundJudge.weaken (muxMontZero_coords_sound e b1 hi lo); intro z hz
  by_cases h0 : b0.eval e = 1 <;> by_cases h1 : b1.eval e = 1 <;>
    simp_all [muxCoords, mux4Chosen]

private theorem mux4CoordsZero_complete (e : ProverEnvironment K) (b0 b1 : Wire)
    (m0 m1 m2 m3 : MontWire) :
    completeJudge e (muxWeier4Zero b0 b1 m0 m1 m2 m3)
      (fun z => muxCoords e.toEnvironment z (mux4Chosen e.toEnvironment b0 b1 m0 m1 m2 m3)) := by
  unfold muxWeier4Zero
  apply completeJudge.bind (muxMontZero_coords_complete e b0 m1 m0); intro lo hlo
  apply completeJudge.bind (muxMontZero_coords_complete e b0 m3 m2); intro hi hhi
  apply completeJudge.weaken (muxMontZero_coords_complete e b1 hi lo); intro z hz
  by_cases h0 : b0.eval e.toEnvironment = 1 <;> by_cases h1 : b1.eval e.toEnvironment = 1 <;>
    simp_all [muxCoords, mux4Chosen]

theorem mux8CoordsZero_sound (e : Environment K) (bits : Wire × Wire × Wire)
    (cells : Vector MontWire 8) :
    soundJudge e (oddSeedMuxZero bits cells) (fun z => muxCoords e z (mux8Chosen e bits cells)) := by
  unfold oddSeedMuxZero
  refine soundJudge.bind (mux4CoordsZero_sound e bits.1 bits.2.1 cells[0] cells[1] cells[2] cells[3])
    (fun lo hlo => ?_)
  refine soundJudge.bind (mux4CoordsZero_sound e bits.1 bits.2.1 cells[4] cells[5] cells[6] cells[7])
    (fun hi hhi => ?_)
  refine soundJudge.weaken (muxMontZero_coords_sound e bits.2.2 hi lo) ?_
  intro z hz
  unfold muxCoords at hz ⊢
  by_cases h : bits.2.2.eval e = 1
  · simp only [h, if_true] at hz
    simp only [mux8Chosen, h, if_true]
    exact ⟨hz.1.trans hhi.1, hz.2.trans hhi.2⟩
  · simp only [h, if_false] at hz
    simp only [mux8Chosen, h, if_false]
    exact ⟨hz.1.trans hlo.1, hz.2.trans hlo.2⟩

theorem mux8CoordsZero_complete (e : ProverEnvironment K) (bits : Wire × Wire × Wire)
    (cells : Vector MontWire 8) :
    completeJudge e (oddSeedMuxZero bits cells)
      (fun z => muxCoords e.toEnvironment z (mux8Chosen e.toEnvironment bits cells)) := by
  unfold oddSeedMuxZero
  refine completeJudge.bind (mux4CoordsZero_complete e bits.1 bits.2.1 cells[0] cells[1] cells[2] cells[3])
    (fun lo hlo => ?_)
  refine completeJudge.bind (mux4CoordsZero_complete e bits.1 bits.2.1 cells[4] cells[5] cells[6] cells[7])
    (fun hi hhi => ?_)
  refine completeJudge.weaken (muxMontZero_coords_complete e bits.2.2 hi lo) ?_
  intro z hz
  unfold muxCoords at hz ⊢
  by_cases h : bits.2.2.eval e.toEnvironment = 1
  · simp only [h, if_true] at hz
    simp only [mux8Chosen, h, if_true]
    exact ⟨hz.1.trans hhi.1, hz.2.trans hhi.2⟩
  · simp only [h, if_false] at hz
    simp only [mux8Chosen, h, if_false]
    exact ⟨hz.1.trans hlo.1, hz.2.trans hlo.2⟩


theorem weierWireValid_inf_zero {env : Environment K} {P : Point} (hP : P ≠ zero) {m : MontWire}
    (hm : WeierWireValid env P m) : m.2.2.eval env = 0 := by
  have hrep : WeierRepValid P (montRepOfEnv env m) := hm.2.2
  unfold WeierRepValid MontRepValid at hrep
  simp only [hP, if_false] at hrep
  have hinf : decide (m.2.2.eval env = 1) = false := by
    by_cases ho : P = order2
    · simp only [ho, if_true] at hrep; exact hrep.1
    · simp only [ho, if_false] at hrep; exact hrep.1
  have hne1 : m.2.2.eval env ≠ 1 := by simpa using hinf
  rcases f2_cases (m.2.2.eval env) with h | h
  · exact h
  · exact absurd h hne1

theorem oddGridPoints_ne_zero (P Q : Point) (hP : OnCurve P) (hQ : OnCurve Q)
    (ann : TagAnn) (k : Fin 8) : (oddGridPoints P Q)[k] ≠ zero := by
  have htag : ∀ i j, tagAt P Q i j ≠ zero := by
    intro i j hz
    have h2 : add (tagAt P Q i j) (tagAt P Q i j) ≠ zero :=
      (tagAt_ok hP hQ i j).nonzero2 (joint_on hP hQ i j) ann
    exact h2 (by rw [hz, GroupLaw.zero_add])
  fin_cases k
  · simpa [oddGridPoints] using htag 1 0
  · simpa [oddGridPoints] using htag 3 0
  · simpa [oddGridPoints] using htag 1 1
  · simpa [oddGridPoints] using htag 3 1
  · simpa [oddGridPoints] using htag 1 2
  · simpa [oddGridPoints] using htag 3 2
  · simpa [oddGridPoints] using htag 1 3
  · simpa [oddGridPoints] using htag 3 3

def oddSeedSelectZero (out : OddGridBoundTopOutput) : Circuit K MontWire :=
  oddSeedMuxZero (oddSeedBits out) (Vector.ofFn fun i => project (oddGridCells out.1.1)[i])

theorem oddSeedSelectZero_cost (out : OddGridBoundTopOutput) :
    CostIs (oddSeedSelectZero out) ⟨3556, 3556⟩ :=
  oddSeedMuxZero_cost _ _

theorem oddSeedSelectZero_elab (out : OddGridBoundTopOutput) :
    ElabSpec (oddSeedSelectZero out) 3556 :=
  oddSeedMuxZero_elab _ _

end GF2BatchTileTree
