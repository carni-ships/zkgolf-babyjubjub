import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMul
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsNaf
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsNaf

/- For k = lo - hi over Z/(2^w+1), evaluate the low part of
   (a*p+b)*lo - c*hi with a biased intermediate z for p*lo.
   Its Wallace-tree and signed-rotation constants pass to the final
   assertion. It does not need a correction row of its own. -/
namespace SplitFerm

structure Plan where
  p : ℕ
  a : ℕ
  b : ℕ
  h : ℕ

def plan : ℕ → Plan
  | 19 => ⟨5, 394237, 8064, 117907⟩
  | 22 => ⟨257, 3936321, 256, 3387057⟩
  | 23 => ⟨529, 8128547, 0, 3355054⟩
  | 26 => ⟨2097147, 17039504, 0, 52175572⟩
  | 29 => ⟨3, 18839553, 32, 480352222⟩
  | 31 => ⟨2147467262, 300941313, 512, 902837515⟩
  | _ => ⟨0, 0, 0, 0⟩

abbrev good (w c : ℕ) : Prop :=
  (plan w).p ≠ 0 ∧ (plan w).p ≤ 2^w ∧ (plan w).b ≤ 2^w ∧ (plan w).h < 2^w ∧
    ((plan w).a : ℤ) * (plan w).p + (plan w).b ≡ (c : ℤ) [ZMOD (modVal .ferm w : ℤ)] ∧
    ((plan w).h : ℤ) ≡ -(c : ℤ) [ZMOD (modVal .ferm w : ℤ)]

def raw {w : ℕ} (rs : List (Word w)) : Circuit K (Word (w+1)) := do
  let r ← wallaceMod .ferm rs
  let q ← rippleAddCin r.1 r.2 (0 : Wire)
  pure (q.1.push q.2)

def rawCount (w n : ℕ) : ℕ := (n - 2)*w + w

theorem raw_cost {w : ℕ} (rs : List (Word w)) :
    CostIs (raw rs) ⟨rawCount w rs.length, rawCount w rs.length⟩ :=
  costIs_eq
    (CostIs.bind (wallaceMod_cost .ferm _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _) (by rfl)

theorem raw_elab {w : ℕ} (rs : List (Word w)) :
    ElabSpec (raw rs) (rawCount w rs.length) :=
  ElabSpec.eq
    (ElabSpec.bind (wallaceMod_elab .ferm _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _) (by rfl)

theorem raw_checked {aff : Prop} {w : ℕ} (rows : List (Word w))
    (hrows : aff → ∀ x ∈ rows, GF2Core.AffineW x) :
    Checked aff (raw rows) (fun out => GF2Core.AffineW out) := by
  refine Checked.bind (wallaceMod_checked .ferm rows hrows) fun r hr => ?_
  refine Checked.bind (rippleAddCin_checked r.1 r.2 (0 : Wire) (fun h => (hr h).1) (fun h => (hr h).2) (fun _ => affine_const 0)) fun q hq => Checked.pure _ fun h => ?_
  intro i hi
  by_cases hlt : i < w
  · simpa [Vector.getElem_push_lt hlt] using (hq h).1 i hlt
  · have heq : i = w := by omega
    subst heq; simpa [Vector.getElem_push_eq] using (hq h).2

theorem raw_safe {n w : ℕ} (rows : List (Word w))
    (hrows : ∀ x ∈ rows, ReadsW n x) :
    Safe n (raw rows) (fun m out => ReadsW m out) := by
  refine Safe.bind (wallaceMod_safe .ferm rows hrows) fun _ _ r hr => ?_
  refine Safe.bind (rippleAddCin_safe r.1 r.2 (0 : Wire) hr.1 hr.2 (Reads.const _ 0)) fun _ _ q hq => Safe.pure _ fun _ hm => ?_
  intro i hi
  by_cases hlt : i < w
  · simpa [Vector.getElem_push_lt hlt] using (hq.1 i hlt).mono hm
  · have heq : i = w := by omega
    subst heq; simpa [Vector.getElem_push_eq] using hq.2.mono hm

theorem raw_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) :
    soundJudge env (raw rows) (fun out =>
      (wordVal env out : ℤ) ≡ listWordSum env rows + (((rows.length - 2) * csaBias .ferm : ℕ) : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine soundJudge.bind (wallaceMod_sound .ferm env hw rows) fun r hr => ?_
  refine soundJudge.bind (rippleAddCin_sound env r.1 r.2 (0 : Wire)) fun q hq => ?_
  refine soundJudge.pure _ ?_
  have hsum : (wordVal env (q.1.push q.2) : ℤ) = (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) := by
    rw [wordVal_push]
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hq
    exact_mod_cast hq.symm
  rw [hsum]
  exact hr

theorem raw_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) :
    completeJudge env (raw rows) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡ listWordSum env.toEnvironment rows + (((rows.length - 2) * csaBias .ferm : ℕ) : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine completeJudge.bind (wallaceMod_complete .ferm env hw rows) fun r hr => ?_
  refine completeJudge.bind (rippleAddCin_complete env r.1 r.2 (0 : Wire)) fun q hq => ?_
  refine completeJudge.pure _ ?_
  have hsum : (wordVal env.toEnvironment (q.1.push q.2) : ℤ) =
      (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) := by
    rw [wordVal_push]
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hq
    exact_mod_cast hq.symm
  rw [hsum]
  exact hr

def first {w : ℕ} (k : Word (w+1)) := nafFermLoRows (plan w).p (vpop k)

def remaining {w : ℕ} (k z : Word (w+1)) :=
  bitScaleWord w k[w] (plan w).h ::
    (nafFermRows (plan w).a z ++ nafFermLoRows (plan w).b (vpop k))

def size (w : ℕ) := nafFermLoRowCount w (plan w).p
def length (w : ℕ) := nafFermRowCount w (plan w).a + nafFermLoRowCount w (plan w).b + 1

def correction (w c : ℕ) : ℤ :=
  (plan w).a * (nafFermLoBias w (plan w).p + (((size w - 2) * csaBias .ferm : ℕ) : ℤ)) +
    nafFermBias w (plan w).a + nafFermLoBias w (plan w).b - nafFermBias w c

theorem first_len {w : ℕ} (k : Word (w+1)) : (first k).length = size w :=
  nafFermLoRows_len _ _

theorem remaining_len {w : ℕ} (k z : Word (w+1)) : (remaining k z).length = length w := by
  simp only [remaining, length, List.length_cons, List.length_append, nafFermRows_len, nafFermLoRows_len]

private theorem low_affine {w : ℕ} {x : Word (w + 1)} (hx : GF2Core.AffineW x) : GF2Core.AffineW (vpop x) :=
  fun i hi => by simpa [vpop, Vector.getElem_ofFn, Vector.getElem_pop] using hx i (by omega)

private theorem low_reads {n w : ℕ} {x : Word (w + 1)} (hx : ReadsW n x) : ReadsW n (vpop x) :=
  fun i hi => by simpa [vpop, Vector.getElem_ofFn, Vector.getElem_pop] using hx i (by omega)

theorem first_affine {w : ℕ} {k : Word (w+1)} (hk : GF2Core.AffineW k) :
    ∀ x ∈ first k, GF2Core.AffineW x :=
  affine_nafFermLoRows _ (low_affine hk)

theorem first_reads {w n : ℕ} {k : Word (w+1)} (hk : ReadsW n k) :
    ∀ x ∈ first k, ReadsW n x :=
  reads_nafFermLoRows _ (low_reads hk)

theorem remaining_affine {w : ℕ} {k z : Word (w+1)}
    (hk : GF2Core.AffineW k) (hz : GF2Core.AffineW z) :
    ∀ x ∈ remaining k z, GF2Core.AffineW x := by
  intro x hx
  simp only [remaining, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | hx
  · exact affine_bitScaleWord w (hk w (by omega)) _
  · exact affine_nafFermRows _ hz x hx
  · exact affine_nafFermLoRows _ (low_affine hk) x hx

theorem remaining_reads {w n : ℕ} {k z : Word (w+1)}
    (hk : ReadsW n k) (hz : ReadsW n z) :
    ∀ x ∈ remaining k z, ReadsW n x := by
  intro x hx
  simp only [remaining, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | hx
  · exact reads_bitScaleWord w (hk w (by omega)) _
  · exact reads_nafFermRows _ hz x hx
  · exact reads_nafFermLoRows _ (low_reads hk) x hx

theorem congr_rows (env : Environment K) {w c : ℕ} (hw : 1 ≤ w) (hg : good w c)
    (k z : Word (w + 1))
    (hz : (wordVal env z : ℤ) ≡ listWordSum env (first k) +
      ((((first k).length - 2) * csaBias .ferm : ℕ) : ℤ) [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum env (remaining k z) ≡ listWordSum env (nafFermRows c k) + correction w c
      [ZMOD (modVal .ferm w : ℤ)] := by
  obtain ⟨_, hpb, hbb, hhb, hpab, hhi⟩ := hg
  have hk : (wordVal env k : ℤ) ≡ (wordVal env (vpop k) : ℤ) - ((k[w].eval env).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
    have hv : wordVal env (vpop k) = wordVal env (Vector.pop k) := by unfold vpop; simp [wordVal]
    rw [wordVal_pop env k, ← hv, Int.modEq_iff_dvd,
        show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-((k[w].eval env).val : ℤ), by push_cast; ring⟩
  rw [first_len] at hz
  have hp := hz.trans ((listWordSum_nafFermLoRows env hw (plan w).p hpb (vpop k)).add_right _)
  have ha := (listWordSum_nafFermRows env hw (plan w).a z).trans
    ((hp.mul_left ((plan w).a : ℤ)).add_right (nafFermBias w (plan w).a))
  have hb := listWordSum_nafFermLoRows env hw (plan w).b hbb (vpop k)
  have hc := (listWordSum_nafFermRows env hw c k).trans
    ((hk.mul_left (c : ℤ)).add_right (nafFermBias w c))
  have hsign := hhi.mul_right ((k[w].eval env).val : ℤ)
  have hlo := hpab.mul_right (wordVal env (vpop k) : ℤ)
  simp only [remaining, listWordSum, listWordSum_append, wordVal_bitScaleWord,
    Nat.mod_eq_of_lt hhb, Nat.cast_mul]
  rw [mul_comm _ ((plan w).h : ℤ)]
  refine (hsign.add (ha.add hb)).trans (?_ : _ ≡ _ [ZMOD (modVal .ferm w : ℤ)])
  refine Int.ModEq.trans ?_ ((hc.add_right (correction w c)).symm)
  have h := hlo.add_right (-(c : ℤ) * ((k[w].eval env).val : ℤ) + nafFermBias w c + correction w c)
  unfold correction at *
  convert h using 1 <;> ring

end SplitFerm

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
