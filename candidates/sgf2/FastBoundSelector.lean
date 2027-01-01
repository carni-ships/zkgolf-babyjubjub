import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Solution.BabyJubJubScalarMulGF2.OddGF2Recoder
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2TopRequest
import Solution.BabyJubJubScalarMulGF2.RecodeReads
import Solution.BabyJubJubScalarMulGF2.SelectedRecodeChecked

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch GF2BatchTileTree WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- First eight outputs of `indicators a b c 0`, with the zero fourth input
specialized: three products `x_i * c` and one product `a * b`. -/
def indicators8ZeroOutput (x0 x1 x2 c u0 u1 u2 : Wire) : Word 8 :=
  #v[x0 + u0, x1 + u1, x2 + u2,
     (1 + c) + (x0 + u0) + (x1 + u1) + (x2 + u2),
     u0, u1, u2, c + u0 + u1 + u2]

def indicators8Zero (a b c : Wire) : Circuit K (Word 8) := do
  let p ← andGate a b
  let x0 := 1 + a + b + p
  let x1 := a + p
  let x2 := b + p
  let u0 ← andGate x0 c
  let u1 ← andGate x1 c
  let u2 ← andGate x2 c
  pure (indicators8ZeroOutput x0 x1 x2 c u0 u1 u2)

theorem indicators8Zero_cost (a b c : Wire) :
    CostIs (indicators8Zero a b c) ⟨4,4⟩ := by
  unfold indicators8Zero
  apply costIs_eq (CostIs.bind (andGate_cost _ _) fun _ =>
    CostIs.bind (andGate_cost _ _) fun _ =>
    CostIs.bind (andGate_cost _ _) fun _ =>
    CostIs.bind (andGate_cost _ _) fun _ => CostIs.pure _)
  rfl

theorem indicators8Zero_elab (a b c : Wire) :
    ElabSpec (indicators8Zero a b c) 4 := by
  unfold indicators8Zero
  exact (ElabSpec.bind (andGate_elab _ _) fun _ =>
    ElabSpec.bind (andGate_elab _ _) fun _ =>
    ElabSpec.bind (andGate_elab _ _) fun _ =>
    ElabSpec.bind (andGate_elab _ _) fun _ => ElabSpec.pure _).eq (by omega)

theorem indicators8Zero_checked {aff : Prop} (a b c : Wire)
    (ha : aff → Affine a) (hb : aff → Affine b) (hc : aff → Affine c) :
    Checked aff (indicators8Zero a b c) GF2Core.AffineW := by
  unfold indicators8Zero
  refine Checked.bind (andGate_checked a b ha hb) fun p hp => ?_
  have hx0 : aff → Affine (1 + a + b + p) :=
    fun h => affine_add (affine_add (affine_add (affine_const _) (ha h)) (hb h)) (hp h)
  have hx1 : aff → Affine (a + p) := fun h => affine_add (ha h) (hp h)
  have hx2 : aff → Affine (b + p) := fun h => affine_add (hb h) (hp h)
  refine Checked.bind (andGate_checked _ c hx0 hc) fun u0 hu0 => ?_
  refine Checked.bind (andGate_checked _ c hx1 hc) fun u1 hu1 => ?_
  refine Checked.bind (andGate_checked _ c hx2 hc) fun u2 hu2 => ?_
  apply Checked.pure
  intro h i hi
  interval_cases i <;>
    simp only [indicators8ZeroOutput, Vector.getElem_mk, List.getElem_cons_zero,
      List.getElem_cons_succ]
  · exact affine_add (hx0 h) (hu0 h)
  · exact affine_add (hx1 h) (hu1 h)
  · exact affine_add (hx2 h) (hu2 h)
  · exact affine_add (affine_add (affine_add (affine_add (affine_const _) (hc h))
      (affine_add (hx0 h) (hu0 h))) (affine_add (hx1 h) (hu1 h))) (affine_add (hx2 h) (hu2 h))
  · exact hu0 h
  · exact hu1 h
  · exact hu2 h
  · exact affine_add (affine_add (affine_add (hc h) (hu0 h)) (hu1 h)) (hu2 h)

theorem indicators8Zero_safe {n : ℕ} (a b c : Wire)
    (ha : Reads n a) (hb : Reads n b) (hc : Reads n c) :
    Safe n (indicators8Zero a b c) (fun m w => ReadsW m w) := by
  unfold indicators8Zero
  refine Safe.bind (andGate_safe a b ha hb) fun n1 h1 p hp => ?_
  have hx0 : Reads n1 (1 + a + b + p) :=
    Reads.add (Reads.add (Reads.add (Reads.const n1 1) (ha.mono h1)) (hb.mono h1)) hp
  refine Safe.bind (andGate_safe _ c hx0 (hc.mono h1)) fun n2 h2 u0 hu0 => ?_
  refine Safe.bind (andGate_safe _ c
    ((ha.mono (by omega)).add (hp.mono (by omega)))
    (hc.mono (by omega))) fun n3 h3 u1 hu1 => ?_
  refine Safe.bind (andGate_safe _ c
    ((hb.mono (by omega)).add (hp.mono (by omega)))
    (hc.mono (by omega))) fun n4 h4 u2 hu2 => ?_
  apply Safe.pure
  intro m hm i hi
  interval_cases i <;>
    simp only [indicators8ZeroOutput, Vector.getElem_mk, List.getElem_cons_zero,
      List.getElem_cons_succ]
  · exact (((Reads.const _ _).add (ha.mono (by omega))).add (hb.mono (by omega)) |>.add (hp.mono (by omega))).add (hu0.mono (by omega))
  · exact ((ha.mono (by omega)).add (hp.mono (by omega))).add (hu1.mono (by omega))
  · exact ((hb.mono (by omega)).add (hp.mono (by omega))).add (hu2.mono (by omega))
  · exact ((((Reads.const _ _).add (hc.mono (by omega))).add
      ((((Reads.const _ _).add (ha.mono (by omega))).add (hb.mono (by omega)) |>.add (hp.mono (by omega))).add (hu0.mono (by omega)))).add
      (((ha.mono (by omega)).add (hp.mono (by omega))).add (hu1.mono (by omega)))).add
      (((hb.mono (by omega)).add (hp.mono (by omega))).add (hu2.mono (by omega)))
  · exact hu0.mono (by omega)
  · exact hu1.mono (by omega)
  · exact hu2.mono (by omega)
  · exact (((hc.mono (by omega)).add (hu0.mono (by omega))).add (hu1.mono (by omega))).add (hu2.mono (by omega))

private theorem indicators8Zero_value (env : Environment K) (a b c p u0 u1 u2 : Wire)
    (hp : p.eval env = a.eval env * b.eval env)
    (hu0 : u0.eval env = (1 + a + b + p).eval env * c.eval env)
    (hu1 : u1.eval env = (a + p).eval env * c.eval env)
    (hu2 : u2.eval env = (b + p).eval env * c.eval env)
    (i : ℕ) (hi : i < 8) :
    (indicators8ZeroOutput (1 + a + b + p) (a + p) (b + p) c u0 u1 u2)[i].eval env =
    if i = (a.eval env).val + 2*(b.eval env).val + 4*(c.eval env).val then 1 else 0 := by
  have hadd : (1 : K) + 1 = 0 := by decide
  interval_cases i <;>
    simp only [indicators8ZeroOutput, Vector.getElem_mk, List.getElem_cons_zero,
      List.getElem_cons_succ] <;>
    rcases f2_cases (a.eval env) with ea | ea <;>
    rcases f2_cases (b.eval env) with eb | eb <;>
    rcases f2_cases (c.eval env) with ec | ec <;>
    simp_all [Expression.eval, hp, hu0, hu1, hu2, ZMod.val_zero, ZMod.val_one, hadd]

theorem indicators8Zero_sound (env : Environment K) (a b c : Wire) :
    soundJudge env (indicators8Zero a b c) (fun out => ∀ i (hi : i < 8),
      out[i].eval env =
        if i = (a.eval env).val + 2*(b.eval env).val + 4*(c.eval env).val then 1 else 0) := by
  unfold indicators8Zero
  apply soundJudge.bind (andGate_sound env a b); intro p hp
  apply soundJudge.bind (andGate_sound env _ c); intro u0 hu0
  apply soundJudge.bind (andGate_sound env _ c); intro u1 hu1
  apply soundJudge.bind (andGate_sound env _ c); intro u2 hu2
  apply soundJudge.pure
  intro i hi
  exact indicators8Zero_value env a b c p u0 u1 u2 hp hu0 hu1 hu2 i hi

theorem indicators8Zero_complete (env : ProverEnvironment K) (a b c : Wire) :
    completeJudge env (indicators8Zero a b c) (fun out => ∀ i (hi : i < 8),
      out[i].eval env.toEnvironment =
        if i = (a.eval env.toEnvironment).val + 2*(b.eval env.toEnvironment).val +
          4*(c.eval env.toEnvironment).val then 1 else 0) := by
  unfold indicators8Zero
  apply completeJudge.bind (andGate_complete env a b); intro p hp
  apply completeJudge.bind (andGate_complete env _ c); intro u0 hu0
  apply completeJudge.bind (andGate_complete env _ c); intro u1 hu1
  apply completeJudge.bind (andGate_complete env _ c); intro u2 hu2
  apply completeJudge.pure
  intro i hi
  exact indicators8Zero_value env.toEnvironment a b c p u0 u1 u2 hp hu0 hu1 hu2 i hi

/-! Fast recoder and top-request circuits with the same relations. -/

def recodeFast (lo hi p q carry : Wire) : Circuit K (Word 8 × Wire × Wire) := do
  let pc ← andGate p carry
  let qc ← andGate q pc
  let x := p + carry
  let y := q + pc
  let z ← andGate (1 + hi) x
  let either := p + carry + pc
  let qe ← andGate q either
  let nonzero := either + q + qe
  let adjust ← andGate hi (qc + nonzero)
  let mag3 := 1 + lo + hi
  let keys ← indicators8Zero mag3 x (y + z)
  pure (keys, 1 + hi, nonzero + adjust)

theorem recodeFast_cost (lo hi p q carry : Wire) :
    CostIs (recodeFast lo hi p q carry) ⟨9,9⟩ := by
  unfold recodeFast
  apply costIs_eq (CostIs.bind (andGate_cost _ _) fun _ =>
    CostIs.bind (andGate_cost _ _) fun _ =>
    CostIs.bind (andGate_cost _ _) fun _ =>
    CostIs.bind (andGate_cost _ _) fun _ =>
    CostIs.bind (andGate_cost _ _) fun _ =>
    CostIs.bind (indicators8Zero_cost _ _ _) fun _ => CostIs.pure _)
  rfl

theorem recodeFast_elab (lo hi p q carry : Wire) :
    ElabSpec (recodeFast lo hi p q carry) 9 := by
  unfold recodeFast
  exact (ElabSpec.bind (andGate_elab _ _) fun _ =>
    ElabSpec.bind (andGate_elab _ _) fun _ =>
    ElabSpec.bind (andGate_elab _ _) fun _ =>
    ElabSpec.bind (andGate_elab _ _) fun _ =>
    ElabSpec.bind (andGate_elab _ _) fun _ =>
    ElabSpec.bind (indicators8Zero_elab _ _ _) fun _ => ElabSpec.pure _).eq (by omega)

theorem recodeFast_checked {aff : Prop} (lo hi p q carry : Wire)
    (hl : aff → Affine lo) (hh : aff → Affine hi) (hp : aff → Affine p)
    (hq : aff → Affine q) (hc : aff → Affine carry) :
    Checked aff (recodeFast lo hi p q carry)
      (fun r => GF2Core.AffineW r.1 ∧ Affine r.2.1 ∧ Affine r.2.2) := by
  unfold recodeFast
  refine Checked.bind (andGate_checked p carry hp hc) fun pc hpc => ?_
  refine Checked.bind (andGate_checked q pc hq hpc) fun qc hqc => ?_
  refine Checked.bind (andGate_checked (1 + hi) (p + carry)
    (fun h => affine_add (affine_const _) (hh h))
    (fun h => affine_add (hp h) (hc h))) fun z hz => ?_
  refine Checked.bind (andGate_checked q (p + carry + pc) hq
    (fun h => affine_add (affine_add (hp h) (hc h)) (hpc h))) fun qe hqe => ?_
  refine Checked.bind (andGate_checked hi (qc + (p + carry + pc + q + qe)) hh
    (fun h => affine_add (hqc h) (affine_add (affine_add (affine_add (affine_add (hp h) (hc h)) (hpc h)) (hq h)) (hqe h)))) fun adjust hadjust => ?_
  refine Checked.bind (indicators8Zero_checked (1 + lo + hi) (p + carry) (q + pc + z)
    (fun h => affine_add (affine_add (affine_const _) (hl h)) (hh h))
    (fun h => affine_add (hp h) (hc h))
    (fun h => affine_add (affine_add (hq h) (hpc h)) (hz h))) fun keys hkeys => ?_
  apply Checked.pure
  intro h
  refine ⟨hkeys h, affine_add (affine_const _) (hh h), ?_⟩
  exact affine_add (affine_add (affine_add (affine_add (affine_add (hp h) (hc h)) (hpc h)) (hq h)) (hqe h)) (hadjust h)

theorem recodeFast_safe {n : ℕ} (lo hi p q carry : Wire)
    (hl : Reads n lo) (hh : Reads n hi) (hp : Reads n p)
    (hq : Reads n q) (hc : Reads n carry) :
    Safe n (recodeFast lo hi p q carry)
      (fun m r => ReadsW m r.1 ∧ Reads m r.2.1 ∧ Reads m r.2.2) := by
  unfold recodeFast
  refine Safe.bind (andGate_safe p carry hp hc) fun n1 h1 pc hpc => ?_
  refine Safe.bind (andGate_safe q pc (hq.mono h1) hpc) fun n2 h2 qc hqc => ?_
  refine Safe.bind (andGate_safe (1 + hi) (p + carry)
    ((Reads.const _ _).add (hh.mono (by omega)))
    ((hp.mono (by omega)).add (hc.mono (by omega)))) fun n3 h3 z hz => ?_
  refine Safe.bind (andGate_safe q (p + carry + pc) (hq.mono (by omega))
    (((hp.mono (by omega)).add (hc.mono (by omega))).add (hpc.mono (by omega)))) fun n4 h4 qe hqe => ?_
  refine Safe.bind (andGate_safe hi (qc + (p + carry + pc + q + qe)) (hh.mono (by omega))
    ((hqc.mono (by omega)).add ((((hp.mono (by omega)).add (hc.mono (by omega))).add (hpc.mono (by omega)) |>.add (hq.mono (by omega))) |>.add hqe))) fun n5 h5 adjust hadjust => ?_
  refine Safe.bind (indicators8Zero_safe (1 + lo + hi) (p + carry) (q + pc + z)
    (((Reads.const _ _).add (hl.mono (by omega))).add (hh.mono (by omega)))
    ((hp.mono (by omega)).add (hc.mono (by omega)))
    (((hq.mono (by omega)).add (hpc.mono (by omega))).add (hz.mono (by omega)))) fun n6 h6 keys hkeys => ?_
  apply Safe.pure
  intro m hm
  refine ⟨hkeys.mono hm, ?_, ?_⟩
  · exact (Reads.const _ _).add (hh.mono (by omega))
  · exact (((((hp.mono (by omega)).add (hc.mono (by omega))).add (hpc.mono (by omega))).add (hq.mono (by omega))).add (hqe.mono (by omega))).add (hadjust.mono (by omega))

theorem recodeFast_sound (env : Environment K) (lo hi p q carry : Wire) :
    soundJudge env (recodeFast lo hi p q carry) (recodeRel env lo hi p q carry) := by
  unfold recodeFast
  apply soundJudge.bind (andGate_sound env _ _); intro pc hpc
  apply soundJudge.bind (andGate_sound env _ _); intro qc hqc
  apply soundJudge.bind (andGate_sound env _ _); intro z hz
  apply soundJudge.bind (andGate_sound env _ _); intro qe hqe
  apply soundJudge.bind (andGate_sound env _ _); intro adj hadj
  apply soundJudge.bind (indicators8Zero_sound env _ _ _); intro keys hkeys
  apply soundJudge.pure
  dsimp [recodeRel]
  simp only [Expression.eval, Vector.getElem_ofFn] at hpc hqc hz hqe hadj hkeys ⊢
  simp only [hpc, hqc, hz, hqe, hadj] at hkeys ⊢
  constructor
  · intro i h
    simpa using hkeys i (by omega)
  · simp

theorem recodeFast_complete (env : ProverEnvironment K) (lo hi p q carry : Wire) :
    completeJudge env (recodeFast lo hi p q carry) (recodeRel env.toEnvironment lo hi p q carry) := by
  unfold recodeFast
  apply completeJudge.bind (andGate_complete env _ _); intro pc hpc
  apply completeJudge.bind (andGate_complete env _ _); intro qc hqc
  apply completeJudge.bind (andGate_complete env _ _); intro z hz
  apply completeJudge.bind (andGate_complete env _ _); intro qe hqe
  apply completeJudge.bind (andGate_complete env _ _); intro adj hadj
  apply completeJudge.bind (indicators8Zero_complete env _ _ _); intro keys hkeys
  apply completeJudge.pure
  dsimp [recodeRel]
  simp only [Expression.eval, Vector.getElem_ofFn] at hpc hqc hz hqe hadj hkeys ⊢
  simp only [hpc, hqc, hz, hqe, hadj] at hkeys ⊢
  constructor
  · intro i h
    simpa using hkeys i (by omega)
  · simp

def recodeRunFast : List FourWire → Wire → Circuit K (List DigitOut × Wire)
  | [], c => pure ([], c)
  | (lo, hi, p, q) :: xs, c => do
      let r ← recodeFast lo hi p q c
      let tail ← recodeRunFast xs r.2.2
      return ((r.1, r.2.1) :: tail.1, tail.2)

theorem recodeRunFast_cost (xs : List FourWire) (c : Wire) :
    CostIs (recodeRunFast xs c) ⟨xs.length * 9, xs.length * 9⟩ := by
  induction xs generalizing c with
  | nil => exact CostIs.pure _
  | cons x xs ih =>
    rcases x with ⟨lo, hi, p, q⟩
    simp only [recodeRunFast]
    apply costIs_eq (CostIs.bind (recodeFast_cost lo hi p q c) fun r =>
      CostIs.bind (ih r.2.2) fun _ => CostIs.pure _)
    simp only [List.length_cons]
    have he : (xs.length + 1) * 9 = 9 + xs.length * 9 := by omega
    rw [he]
    rfl

theorem recodeRunFast_elab (xs : List FourWire) (c : Wire) :
    ElabSpec (recodeRunFast xs c) (xs.length * 9) := by
  induction xs generalizing c with
  | nil => exact ElabSpec.pure _
  | cons x xs ih =>
    rcases x with ⟨lo, hi, p, q⟩
    simp only [recodeRunFast]
    exact (ElabSpec.bind (recodeFast_elab lo hi p q c) fun r =>
      ElabSpec.bind (ih r.2.2) fun _ => ElabSpec.pure _).eq (by simp only [List.length_cons]; omega)

theorem recodeRunFast_sound (env : Environment K) (xs : List FourWire) (c : Wire) :
    soundJudge env (recodeRunFast xs c) (fun r => RecodeRunRel env xs c r.1 r.2) := by
  induction xs generalizing c with
  | nil =>
    simpa [recodeRunFast, RecodeRunRel] using soundJudge.pure ([],c)
      (show ([] : List DigitOut) = [] ∧ c.eval env = c.eval env from ⟨rfl,rfl⟩)
  | cons x xs ih =>
    rcases x with ⟨lo, hi, p, q⟩
    simp only [recodeRunFast]
    apply soundJudge.bind (recodeFast_sound env lo hi p q c)
    intro r hr
    apply soundJudge.bind (ih r.2.2)
    intro tail ht
    apply soundJudge.pure
    exact ⟨r.1,r.2.1,r.2.2,tail.1,rfl,hr,ht⟩

theorem recodeRunFast_complete (env : ProverEnvironment K) (xs : List FourWire) (c : Wire) :
    completeJudge env (recodeRunFast xs c) (fun r => RecodeRunRel env.toEnvironment xs c r.1 r.2) := by
  induction xs generalizing c with
  | nil =>
    simpa [recodeRunFast, RecodeRunRel] using completeJudge.pure ([],c)
      (show ([] : List DigitOut) = [] ∧ c.eval env.toEnvironment = c.eval env.toEnvironment from ⟨rfl,rfl⟩)
  | cons x xs ih =>
    rcases x with ⟨lo, hi, p, q⟩
    simp only [recodeRunFast]
    apply completeJudge.bind (recodeFast_complete env lo hi p q c)
    intro r hr
    apply completeJudge.bind (ih r.2.2)
    intro tail ht
    apply completeJudge.pure
    exact ⟨r.1,r.2.1,r.2.2,tail.1,rfl,hr,ht⟩

theorem recodeRunFast_checked {aff : Prop} (xs : List FourWire) (c : Wire)
    (hx : aff → ∀ x ∈ xs, FourAffine x) (hc : aff → Affine c) :
    Checked aff (recodeRunFast xs c) (fun r =>
      (∀ d ∈ r.1, GF2Core.AffineW d.1 ∧ Affine d.2) ∧ Affine r.2) := by
  induction xs generalizing c with
  | nil =>
    simp only [recodeRunFast]
    exact Checked.pure _ (fun h => ⟨by simp, hc h⟩)
  | cons x xs ih =>
    rcases x with ⟨lo, hi, p, q⟩
    simp only [recodeRunFast]
    refine Checked.bind (recodeFast_checked lo hi p q c
      (fun h => (hx h (lo, hi, p, q) (by simp)).1)
      (fun h => (hx h (lo, hi, p, q) (by simp)).2.1)
      (fun h => (hx h (lo, hi, p, q) (by simp)).2.2.1)
      (fun h => (hx h (lo, hi, p, q) (by simp)).2.2.2) hc) fun r hr => ?_
    refine Checked.bind (ih r.2.2 (fun h x hm => hx h x (by simp [hm])) (fun h => (hr h).2.2)) fun tail ht => ?_
    apply Checked.pure
    intro h
    constructor
    · intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact ⟨(hr h).1, (hr h).2.1⟩
      · exact (ht h).1 d hd
    · exact (ht h).2

theorem recodeRunFast_safe {n : ℕ} (xs : List FourWire) (c : Wire)
    (hx : ∀ x ∈ xs, FourReads n x) (hc : Reads n c) :
    Safe n (recodeRunFast xs c) (fun m r =>
      (∀ d ∈ r.1, ReadsW m d.1 ∧ Reads m d.2) ∧ Reads m r.2) := by
  induction xs generalizing n c with
  | nil =>
    simp only [recodeRunFast]
    apply Safe.pure
    intro m hm
    exact ⟨by simp, hc.mono hm⟩
  | cons x xs ih =>
    rcases x with ⟨lo, hi, p, q⟩
    have h := hx (lo, hi, p, q) (by simp)
    simp only [FourReads] at h
    simp only [recodeRunFast]
    refine Safe.bind (recodeFast_safe lo hi p q c h.1 h.2.1 h.2.2.1 h.2.2.2 hc) fun j hj r hr => ?_
    refine Safe.bind (ih r.2.2 (fun x hmem => ?_) hr.2.2) fun k hk tail ht => ?_
    · rcases hx x (by simp [hmem]) with ⟨a,b,c,d⟩
      exact ⟨a.mono hj,b.mono hj,c.mono hj,d.mono hj⟩
    · apply Safe.pure
      intro m hm
      constructor
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact ⟨hr.1.mono (by omega), hr.2.1.mono (by omega)⟩
        · exact ⟨(ht.1 d hd).1.mono hm, (ht.1 d hd).2.mono hm⟩
      · exact ht.2.mono hm

def topRequestFast (aHigh bLow bHigh carry : Wire) : Circuit K (Word 8 × Wire) := do
  let c ← andGate bLow carry
  let overflow ← andGate bHigh c
  let keys ← indicators8Zero aHigh (bLow + carry) (bHigh + c)
  pure (keys, overflow)

theorem topRequestFast_cost (a b c carry : Wire) :
    CostIs (topRequestFast a b c carry) ⟨6,6⟩ := by
  unfold topRequestFast
  apply costIs_eq (CostIs.bind (andGate_cost _ _) fun _ =>
    CostIs.bind (andGate_cost _ _) fun _ =>
    CostIs.bind (indicators8Zero_cost _ _ _) fun _ => CostIs.pure _)
  rfl

theorem topRequestFast_elab (a b c carry : Wire) :
    ElabSpec (topRequestFast a b c carry) 6 := by
  unfold topRequestFast
  exact (ElabSpec.bind (andGate_elab _ _) fun _ =>
    ElabSpec.bind (andGate_elab _ _) fun _ =>
    ElabSpec.bind (indicators8Zero_elab _ _ _) fun _ => ElabSpec.pure _).eq (by omega)

theorem topRequestFast_checked {aff : Prop} (a b c carry : Wire)
    (ha : aff → Affine a) (hb : aff → Affine b) (hc : aff → Affine c) (hd : aff → Affine carry) :
    Checked aff (topRequestFast a b c carry) (fun out => GF2Core.AffineW out.1 ∧ Affine out.2) := by
  unfold topRequestFast
  refine Checked.bind (andGate_checked b carry hb hd) fun x hx => ?_
  refine Checked.bind (andGate_checked c x hc hx) fun y hy => ?_
  refine Checked.bind (indicators8Zero_checked a (b + carry) (c + x) ha
    (fun h => affine_add (hb h) (hd h)) (fun h => affine_add (hc h) (hx h))) fun keys hk => ?_
  exact Checked.pure _ (fun h => ⟨hk h, hy h⟩)

theorem topRequestFast_safe {n : ℕ} (a b c carry : Wire)
    (ha : Reads n a) (hb : Reads n b) (hc : Reads n c) (hd : Reads n carry) :
    Safe n (topRequestFast a b c carry) (fun m out => ReadsW m out.1 ∧ Reads m out.2) := by
  unfold topRequestFast
  refine Safe.bind (andGate_safe b carry hb hd) fun n1 h1 x hx => ?_
  refine Safe.bind (andGate_safe c x (hc.mono h1) hx) fun n2 h2 y hy => ?_
  refine Safe.bind (indicators8Zero_safe a (b + carry) (c + x)
    (ha.mono (by omega)) ((hb.mono (by omega)).add (hd.mono (by omega)))
    ((hc.mono (by omega)).add (hx.mono h2))) fun n3 h3 keys hkeys => ?_
  exact Safe.pure _ (fun m hm => ⟨hkeys.mono hm, hy.mono (by omega)⟩)

theorem topRequestFast_sound (env : Environment K) (a b c carry : Wire) :
    soundJudge env (topRequestFast a b c carry) (TopRequestRel env a b c carry) := by
  unfold topRequestFast
  apply soundJudge.bind (andGate_sound env _ _); intro x hx
  apply soundJudge.bind (andGate_sound env _ _); intro y hy
  apply soundJudge.bind (indicators8Zero_sound env _ _ _); intro keys hk
  apply soundJudge.pure
  dsimp [TopRequestRel]
  simp only [Expression.eval, Vector.getElem_ofFn] at hx hy hk ⊢
  simp only [hx, hy] at hk ⊢
  constructor
  · intro i hi
    simpa using hk i (by omega)
  · trivial

theorem topRequestFast_complete (env : ProverEnvironment K) (a b c carry : Wire) :
    completeJudge env (topRequestFast a b c carry) (TopRequestRel env.toEnvironment a b c carry) := by
  unfold topRequestFast
  apply completeJudge.bind (andGate_complete env _ _); intro x hx
  apply completeJudge.bind (andGate_complete env _ _); intro y hy
  apply completeJudge.bind (indicators8Zero_complete env _ _ _); intro keys hk
  apply completeJudge.pure
  dsimp [TopRequestRel]
  simp only [Expression.eval, Vector.getElem_ofFn] at hx hy hk ⊢
  simp only [hx, hy] at hk ⊢
  constructor
  · intro i hi
    simpa using hk i (by omega)
  · trivial

end GF2OddTransfer
