import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2ConstMulQ
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Karatsuba254
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen

/-!
# GF(2) Nondeterministic Montgomery Curve Arithmetic

Implements:
- `witnessPair509`: allocates `(Word 254 × Word 255)` from a `WitgenIR K 509` (509 allocs, 0 constraints).
- `assertMulModEq`: verifies `a * b = k * q + c` over `ℕ` (1 `mul254` + 1 `constMulQ` + 509-bit add & eq).
- `montAddStep`: affine Montgomery point addition `(x1, y1) + (x2, y2) = (x3, y3)` with `x3, y3 < q`.
- `montFinalize`: converts `edToMont (add R P4) = (u, v)` directly to Edwards `(R.x, R.y)` with `< q`.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont

set_option maxRecDepth 8192

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Karatsuba254
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve

/-! ## 0. Small local helpers -/

private theorem count_add_mk (a₁ c₁ a₂ c₂ : ℕ) :
    (⟨a₁, c₁⟩ : Count) + ⟨a₂, c₂⟩ = ⟨a₁ + a₂, c₁ + c₂⟩ := rfl

private theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; simp [Count.zero, count_add_mk]

private theorem reads_constWord (k n v : ℕ) : ReadsW k (constWord n v) := fun i hi => by
  simp only [constWord, Vector.getElem_ofFn, constBit]
  split_ifs
  · exact Reads.const k 1
  · exact Reads.const k 0

private theorem readsW_mono {m m' n : ℕ} {w : Word n} (hw : ReadsW m w) (h : m ≤ m') :
    ReadsW m' w := fun i hi => (hw i hi).mono h

private theorem q_cast_zero : (q : Fq) = 0 := ZMod.natCast_self q

private theorem modSubQ_fq {a b r : ℕ} (ha : a < q) (hb : b < q)
    (hr : r = if a ≥ b then a - b else a + q - b) :
    (r : Fq) = (a : Fq) - (b : Fq) := by
  subst hr
  split_ifs with hge
  · have h : a - b + b = a := Nat.sub_add_cancel hge
    have hc := congrArg (Nat.cast : ℕ → Fq) h
    rw [Nat.cast_add] at hc
    linear_combination hc
  · have h : a + q - b + b = a + q := Nat.sub_add_cancel (by omega)
    have hc := congrArg (Nat.cast : ℕ → Fq) h
    rw [Nat.cast_add, Nat.cast_add, q_cast_zero] at hc
    linear_combination hc

/-! ## 1. `witnessPair509`: nondeterministic `(Word 254 × Word 255)` allocator -/

def split509 (w : Word 509) : Word 254 × Word 255 :=
  (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega),
   Vector.ofFn fun i : Fin 255 => w[254 + i.val]'(by omega))

def witnessPair509 (ir : Witgen.WitgenIR K 509) : Circuit K (Word 254 × Word 255) := do
  let w ← allocWord 509 ir
  pure (split509 w)

theorem witnessPair509_cost (ir : Witgen.WitgenIR K 509) :
    CostIs (witnessPair509 ir) ⟨509, 0⟩ :=
  costIs_eq (CostIs.bind (allocWord_cost 509 ir) fun _ => CostIs.pure _)
    (count_add_zero _)

theorem witnessPair509_elab (ir : Witgen.WitgenIR K 509) :
    ElabSpec (witnessPair509 ir) 509 :=
  ElabSpec.eq (ElabSpec.bind (allocWord_elab 509 ir) fun _ => ElabSpec.pure _) (by omega)

theorem witnessPair509_checked {aff : Prop} (ir : Witgen.WitgenIR K 509) (hir : IsIR ir) :
    Checked aff (witnessPair509 ir) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (allocWord_checked 509 ir hir) fun w hw =>
  Checked.pure (split509 w) fun h =>
    ⟨fun i hi => by
       show Affine ((split509 w).1[i])
       simp only [split509, Vector.getElem_ofFn]
       exact hw h i (by omega),
     fun i hi => by
       show Affine ((split509 w).2[i])
       simp only [split509, Vector.getElem_ofFn]
       exact hw h (254 + i) (by omega)⟩

theorem witnessPair509_safe {m : ℕ} (ir : Witgen.WitgenIR K 509)
    (hir : ∀ k, m ≤ k → ∀ env env' : ProverEnvironment K, env.AgreesBelow k env' →
      ir.eval env = ir.eval env') :
    Safe m (witnessPair509 ir) (fun k r => ReadsW k r.1 ∧ ReadsW k r.2) :=
  Safe.bind (allocWord_safe ir hir) fun _ _ w hw =>
  Safe.pure (split509 w) fun _ hk =>
    ⟨fun i hi => by simp only [split509, Vector.getElem_ofFn]; exact (hw i (by omega)).mono hk,
     fun i hi => by simp only [split509, Vector.getElem_ofFn]; exact (hw (254 + i) (by omega)).mono hk⟩

theorem witnessPair509_sound (env : Environment K) (ir : Witgen.WitgenIR K 509) :
    soundJudge env (witnessPair509 ir) (fun _ => True) :=
  soundJudge.bind (allocWord_sound env 509 ir) fun _ _ => soundJudge.pure _ trivial

theorem witnessPair509_complete (env : ProverEnvironment K) (ir : Witgen.WitgenIR K 509)
    {va vb : ℕ} (hva : va < 2 ^ 254) (hvb : vb < 2 ^ 255)
    (heval : ir.eval env = pairBitsVec va vb) :
    completeJudge env (witnessPair509 ir) (fun r =>
      wordVal env.toEnvironment r.1 = va ∧ wordVal env.toEnvironment r.2 = vb) :=
  completeJudge.bind (allocWord_complete env 509 ir) fun w hw =>
  completeJudge.pure (split509 w) (by
    have hbit : ∀ i (hi : i < 509), w[i].eval env.toEnvironment = (pairBitsVec va vb)[i] := by
      intro i hi
      have := congrArg (fun v : Vector K 509 => v[i]) (hw.trans heval)
      simpa using this
    exact ⟨wordVal_pairBits_fst env.toEnvironment hva hbit,
           wordVal_pairBits_snd env.toEnvironment hvb hbit⟩)

/-! ## 1b. `witnessPair508`: 508-bit `(254, 254)` allocator for `montX3IR508` -/

def split508 (w : Word 508) : Word 254 × Word 254 :=
  (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega),
   Vector.ofFn fun i : Fin 254 => w[254 + i.val]'(by omega))

def witnessPair508 (ir : Witgen.WitgenIR K 508) : Circuit K (Word 254 × Word 254) := do
  let w ← allocWord 508 ir
  pure (split508 w)

theorem witnessPair508_cost (ir : Witgen.WitgenIR K 508) :
    CostIs (witnessPair508 ir) ⟨508, 0⟩ :=
  costIs_eq (CostIs.bind (allocWord_cost 508 ir) fun _ => CostIs.pure _)
    (count_add_zero _)

theorem witnessPair508_elab (ir : Witgen.WitgenIR K 508) :
    ElabSpec (witnessPair508 ir) 508 :=
  ElabSpec.eq (ElabSpec.bind (allocWord_elab 508 ir) fun _ => ElabSpec.pure _) (by omega)

theorem witnessPair508_checked {aff : Prop} (ir : Witgen.WitgenIR K 508) (hir : IsIR ir) :
    Checked aff (witnessPair508 ir) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (allocWord_checked 508 ir hir) fun w hw =>
  Checked.pure (split508 w) fun h =>
    ⟨fun i hi => by
       show Affine ((split508 w).1[i])
       simp only [split508, Vector.getElem_ofFn]
       exact hw h i (by omega),
     fun i hi => by
       show Affine ((split508 w).2[i])
       simp only [split508, Vector.getElem_ofFn]
       exact hw h (254 + i) (by omega)⟩

theorem witnessPair508_safe {m : ℕ} (ir : Witgen.WitgenIR K 508)
    (hir : ∀ k, m ≤ k → ∀ env env' : ProverEnvironment K, env.AgreesBelow k env' →
      ir.eval env = ir.eval env') :
    Safe m (witnessPair508 ir) (fun k r => ReadsW k r.1 ∧ ReadsW k r.2) :=
  Safe.bind (allocWord_safe ir hir) fun _ _ w hw =>
  Safe.pure (split508 w) fun _ hk =>
    ⟨fun i hi => by simp only [split508, Vector.getElem_ofFn]; exact (hw i (by omega)).mono hk,
     fun i hi => by simp only [split508, Vector.getElem_ofFn]; exact (hw (254 + i) (by omega)).mono hk⟩

theorem witnessPair508_sound (env : Environment K) (ir : Witgen.WitgenIR K 508) :
    soundJudge env (witnessPair508 ir) (fun _ => True) :=
  soundJudge.bind (allocWord_sound env 508 ir) fun _ _ => soundJudge.pure _ trivial

theorem witnessPair508_complete (env : ProverEnvironment K) (ir : Witgen.WitgenIR K 508)
    {va vb : ℕ} (hva : va < 2 ^ 254) (hvb : vb < 2 ^ 254)
    (heval : ir.eval env = pairBitsVec508 va vb) :
    completeJudge env (witnessPair508 ir) (fun r =>
      wordVal env.toEnvironment r.1 = va ∧ wordVal env.toEnvironment r.2 = vb) :=
  completeJudge.bind (allocWord_complete env 508 ir) fun w hw =>
  completeJudge.pure (split508 w) (by
    have hbit : ∀ i (hi : i < 508), w[i].eval env.toEnvironment = (pairBitsVec508 va vb)[i] := by
      intro i hi
      have := congrArg (fun v : Vector K 508 => v[i]) (hw.trans heval)
      simpa using this
    exact ⟨wordVal_pairBits_fst508 env.toEnvironment hva hbit,
           wordVal_pairBits_snd508 env.toEnvironment hvb hbit⟩)

/-! ## 1c. `witnessPair510`: 510-bit `(254, 256)` allocator -/

def split510 (w : Word 510) : Word 254 × Word 256 :=
  (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega),
   Vector.ofFn fun i : Fin 256 => w[254 + i.val]'(by omega))

def witnessPair510 (ir : Witgen.WitgenIR K 510) : Circuit K (Word 254 × Word 256) := do
  let w ← allocWord 510 ir
  pure (split510 w)

theorem witnessPair510_cost (ir : Witgen.WitgenIR K 510) :
    CostIs (witnessPair510 ir) ⟨510, 0⟩ :=
  costIs_eq (CostIs.bind (allocWord_cost 510 ir) fun _ => CostIs.pure _)
    (count_add_zero _)

theorem witnessPair510_elab (ir : Witgen.WitgenIR K 510) :
    ElabSpec (witnessPair510 ir) 510 :=
  ElabSpec.eq (ElabSpec.bind (allocWord_elab 510 ir) fun _ => ElabSpec.pure _) (by omega)

theorem witnessPair510_checked {aff : Prop} (ir : Witgen.WitgenIR K 510) (hir : IsIR ir) :
    Checked aff (witnessPair510 ir) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (allocWord_checked 510 ir hir) fun w hw =>
  Checked.pure (split510 w) fun h =>
    ⟨fun i hi => by
       show Affine ((split510 w).1[i])
       simp only [split510, Vector.getElem_ofFn]
       exact hw h i (by omega),
     fun i hi => by
       show Affine ((split510 w).2[i])
       simp only [split510, Vector.getElem_ofFn]
       exact hw h (254 + i) (by omega)⟩

theorem witnessPair510_safe {m : ℕ} (ir : Witgen.WitgenIR K 510)
    (hir : ∀ k, m ≤ k → ∀ env env' : ProverEnvironment K, env.AgreesBelow k env' →
      ir.eval env = ir.eval env') :
    Safe m (witnessPair510 ir) (fun k r => ReadsW k r.1 ∧ ReadsW k r.2) :=
  Safe.bind (allocWord_safe ir hir) fun _ _ w hw =>
  Safe.pure (split510 w) fun _ hk =>
    ⟨fun i hi => by simp only [split510, Vector.getElem_ofFn]; exact (hw i (by omega)).mono hk,
     fun i hi => by simp only [split510, Vector.getElem_ofFn]; exact (hw (254 + i) (by omega)).mono hk⟩

theorem witnessPair510_sound (env : Environment K) (ir : Witgen.WitgenIR K 510) :
    soundJudge env (witnessPair510 ir) (fun _ => True) :=
  soundJudge.bind (allocWord_sound env 510 ir) fun _ _ => soundJudge.pure _ trivial

theorem witnessPair510_complete (env : ProverEnvironment K) (ir : Witgen.WitgenIR K 510)
    {va vb : ℕ} (hva : va < 2 ^ 254) (hvb : vb < 2 ^ 256)
    (heval : ir.eval env = pairBitsVec510 va vb) :
    completeJudge env (witnessPair510 ir) (fun r =>
      wordVal env.toEnvironment r.1 = va ∧ wordVal env.toEnvironment r.2 = vb) :=
  completeJudge.bind (allocWord_complete env 510 ir) fun w hw =>
  completeJudge.pure (split510 w) (by
    have hbit : ∀ i (hi : i < 510), w[i].eval env.toEnvironment = (pairBitsVec510 va vb)[i] := by
      intro i hi
      have := congrArg (fun v : Vector K 510 => v[i]) (hw.trans heval)
      simpa using this
    exact ⟨wordVal_pairBits_fst510 env.toEnvironment hva hbit,
           wordVal_pairBits_snd510 env.toEnvironment hvb hbit⟩)

/-! ## 2. Arithmetic helpers for 509-bit identities -/

private theorem pow508_add_pow256_lt_509 : 2 ^ 508 + 2 ^ 256 < 2 ^ 509 := by
  have h1 : 2 ^ 256 < 2 ^ 508 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have h2 : 2 ^ 508 + 2 ^ 508 = 2 ^ 509 := by rw [← mul_two, ← pow_succ]
  exact h2 ▸ Nat.add_lt_add_left h1 (2 ^ 508)

private theorem mul254_lt_2_508 {a b : ℕ} (ha : a < 2 ^ 254) (hb : b < 2 ^ 254) :
    a * b < 2 ^ 508 := by
  calc a * b < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' ha hb
    _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm

private theorem zmod_eq_of_nat_mul_eq {a b k c : ℕ} (h : a * b = k * q + c) :
    (a : Fq) * (b : Fq) = (c : Fq) := by
  have hcast := congrArg (Nat.cast : ℕ → Fq) h
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, q_cast_zero, mul_zero, zero_add] at hcast
  exact hcast

private theorem carry_zero_of_lt {n v s c : ℕ} (hv : v < 2 ^ n) (h : v = s + 2 ^ n * c) : c = 0 := by
  by_contra hne
  have hge : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hne
  have hmul : 2 ^ n ≤ 2 ^ n * c := Nat.le_mul_of_pos_right _ hge
  exact Nat.not_lt_of_ge (le_trans hmul (Nat.le_add_left _ s)) (h ▸ hv)

/-! ## 3. `assertMulModEq`: verifies `a * b = k * q + c` over `ℕ` -/

def assertMulModEqCostA : ℕ := mul254Cost + constMulQCost + 509
def assertMulModEqCostC : ℕ := mul254Cost + constMulQCost + 509 + 509 + 1

def assertMulModEq (a b c : Word 254) (k : Word 255) : Circuit K Unit := do
  let lhs ← mul254 a b
  let kq ← constMulQ k
  let rhs ← rippleAddCin kq (zextWord c 255) 0
  assertEqWord (zextWord lhs 1) rhs.1
  assertEqWire rhs.2 0

theorem assertMulModEq_cost (a b c : Word 254) (k : Word 255) :
    CostIs (assertMulModEq a b c k) ⟨assertMulModEqCostA, assertMulModEqCostC⟩ :=
  costIs_eq
    (CostIs.bind (mul254_cost a b) fun lhs =>
     CostIs.bind (constMulQ_cost k) fun kq =>
     CostIs.bind (rippleAddCin_cost kq (zextWord c 255) 0) fun rhs =>
     CostIs.bind (assertEqWord_cost (zextWord lhs 1) rhs.1) fun _ =>
     assertEqWire_cost rhs.2 0)
    (by simp only [assertMulModEqCostA, assertMulModEqCostC, count_add_mk]; congr 1 <;> omega)

theorem assertMulModEq_elab (a b c : Word 254) (k : Word 255) :
    ElabSpec (assertMulModEq a b c k) assertMulModEqCostA :=
  ElabSpec.eq
    (ElabSpec.bind (mul254_elab a b) fun lhs =>
     ElabSpec.bind (constMulQ_elab k) fun kq =>
     ElabSpec.bind (rippleAddCin_elab kq (zextWord c 255) 0) fun rhs =>
     ElabSpec.bind (assertEqWord_elab (zextWord lhs 1) rhs.1) fun _ =>
     assertEqWire_elab rhs.2 0)
    (by simp only [assertMulModEqCostA]; omega)

theorem assertMulModEq_checked {aff : Prop} (a b c : Word 254) (k : Word 255)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b)
    (hc : aff → GF2Core.AffineW c) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertMulModEq a b c k) (fun _ => True) :=
  Checked.bind (mul254_checked a b ha hb) fun lhs hlhs =>
  Checked.bind (constMulQ_checked k hk) fun kq hkq =>
  Checked.bind (rippleAddCin_checked kq (zextWord c 255) 0 hkq
    (fun h => affine_zextWord (hc h) 255) (fun _ => affine_const 0)) fun rhs hrhs =>
  Checked.bind (assertEqWord_checked (zextWord lhs 1) rhs.1
    (fun h => affine_zextWord (hlhs h) 1) (fun h => (hrhs h).1)) fun _ _ =>
  assertEqWire_checked rhs.2 0 (fun h => (hrhs h).2) (fun _ => affine_const 0)

theorem assertMulModEq_safe {m : ℕ} (a b c : Word 254) (k : Word 255)
    (ha : ReadsW m a) (hb : ReadsW m b) (hc : ReadsW m c) (hk : ReadsW m k) :
    Safe m (assertMulModEq a b c k) (fun _ _ => True) :=
  Safe.bind (mul254_safe a b ha hb) fun _ hm1 _ _ =>
  Safe.bind (constMulQ_safe k (fun i hi => (hk i hi).mono hm1)) fun m2 hm2 kq hkq =>
  Safe.bind (rippleAddCin_safe kq (zextWord c 255) 0 hkq
    (reads_zextWord (fun i hi => (hc i hi).mono (le_trans hm1 hm2)) 255) (Reads.const m2 0))
    fun m3 _ rhs _ =>
  Safe.bind (assertEqWord_safe m3 _ rhs.1) fun m4 _ _ _ =>
  assertEqWire_safe m4 rhs.2 0

theorem assertMulModEq_sound (env : Environment K) (a b c : Word 254) (k : Word 255) :
    soundJudge env (assertMulModEq a b c k) (fun _ =>
      wordVal env a * wordVal env b = wordVal env k * q + wordVal env c) :=
  soundJudge.bind (mul254_sound env a b) fun lhs hlhs =>
  soundJudge.bind (constMulQ_sound env k) fun kq hkq =>
  soundJudge.bind (rippleAddCin_sound env kq (zextWord c 255) 0) fun rhs hrhs =>
  soundJudge.bind (assertEqWord_sound env (zextWord lhs 1) rhs.1) fun _ heq =>
  soundJudge.weaken (assertEqWire_sound env rhs.2 0) fun _ hc0 => by
    simp only [Expression.eval, ZMod.val_zero, add_zero, wordVal_zextWord] at hrhs heq hc0
    rw [hc0, ZMod.val_zero, Nat.mul_zero, add_zero] at hrhs
    rw [← hlhs, heq, ← hrhs, hkq]

theorem assertMulModEq_complete (env : ProverEnvironment K) (a b c : Word 254) (k : Word 255)
    (heq : wordVal env.toEnvironment a * wordVal env.toEnvironment b =
      wordVal env.toEnvironment k * q + wordVal env.toEnvironment c) :
    completeJudge env (assertMulModEq a b c k) (fun _ => True) :=
  completeJudge.bind (mul254_complete env a b) fun lhs hlhs =>
  completeJudge.bind (constMulQ_complete env k) fun kq hkq =>
  completeJudge.bind (rippleAddCin_complete env kq (zextWord c 255) 0) fun rhs hrhs => by
    simp only [Expression.eval, ZMod.val_zero, add_zero, wordVal_zextWord] at hrhs
    have hlt : wordVal env.toEnvironment kq + wordVal env.toEnvironment c < 2 ^ 509 := by
      rw [hkq, ← heq]
      exact lt_trans (mul254_lt_2_508 (wordVal_lt env.toEnvironment a) (wordVal_lt env.toEnvironment b))
        (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    have hc0_val : (rhs.2.eval env.toEnvironment).val = 0 := carry_zero_of_lt hlt hrhs
    have hc0 : rhs.2.eval env.toEnvironment = (0 : Wire).eval env.toEnvironment :=
      (ZMod.val_eq_zero _).mp hc0_val
    have hweq : wordVal env.toEnvironment (zextWord lhs 1) = wordVal env.toEnvironment rhs.1 := by
      rw [wordVal_zextWord, hlhs, heq, ← hkq, hrhs, hc0_val, Nat.mul_zero, add_zero]
    exact completeJudge.bind (assertEqWord_complete env (zextWord lhs 1) rhs.1 hweq) fun _ _ =>
      assertEqWire_complete env rhs.2 0 hc0

/-! ## 4. `montAddStep`: affine Montgomery addition `(x1, y1) + (x2, y2)` -/

def montAddStepCostA : ℕ :=
  508 + 508 + 509 + assertMulModEqCostA +
  509 + sqr254Cost + 509 + constMulQCost + 254 + 254 + 255 + 509 + 253 +
  508 + 509 + mul254Cost + 509 + constMulQCost + 254 + 509 + 253

def montAddStepCostC : ℕ :=
  508 + 508 + 0 + assertMulModEqCostC +
  0 + sqr254Cost + 509 + constMulQCost + 254 + 254 + 255 + 509 + 509 + 1 + 1 + 254 +
  508 + 0 + mul254Cost + 509 + constMulQCost + 254 + 509 + 509 + 1 + 1 + 254

def montAddStep (x1 y1 x2 y2 : Word 254) : Circuit K (Word 254 × Word 254) := do
  -- 1. Slope lam = (y2 - y1) / (x2 - x1) mod q
  let dx ← modSubQ x2 x1
  let dy ← modSubQ y2 y1
  let (lam, k1) ← witnessPair509 (divModQIR dy dx)
  assertMulModEq lam dx dy k1
  -- 2. x3 = lam^2 - A - x1 - x2 mod q
  let (x3, k2) ← witnessPair509 (montX3IR lam x1 x2)
  let lam2 ← sqr254 lam
  let lhs2 ← rippleAddCin (zextWord lam2 1) (constWord 509 (4 * q)) 0
  let kq2 ← constMulQ k2
  let s1 ← addWord x3 x1
  let s2 ← addWord x2 (constWord 254 montANat)
  let s3 ← addWord s1 s2
  let rhs2 ← rippleAddCin kq2 (zextWord s3 253) 0
  assertEqWord lhs2.1 rhs2.1
  assertEqWire lhs2.2 0
  assertEqWire rhs2.2 0
  assertLtQ x3
  -- 3. y3 = lam * (x1 - x3) - y1 mod q
  let dx3 ← modSubQ x1 x3
  let (y3, k3) ← witnessPair509 (montY3IR lam dx3 y1)
  let prod3 ← mul254 lam dx3
  let lhs3 ← rippleAddCin (zextWord prod3 1) (constWord 509 (2 * q)) 0
  let kq3 ← constMulQ k3
  let sy ← addWord y3 y1
  let rhs3 ← rippleAddCin kq3 (zextWord sy 254) 0
  assertEqWord lhs3.1 rhs3.1
  assertEqWire lhs3.2 0
  assertEqWire rhs3.2 0
  assertLtQ y3
  return (x3, y3)

theorem montAddStep_cost (x1 y1 x2 y2 : Word 254) :
    CostIs (montAddStep x1 y1 x2 y2) ⟨montAddStepCostA, montAddStepCostC⟩ :=
  costIs_eq
    (CostIs.bind (modSubQ_cost x2 x1) fun dx =>
     CostIs.bind (modSubQ_cost y2 y1) fun dy =>
     CostIs.bind (witnessPair509_cost (divModQIR dy dx)) fun lk1 =>
     CostIs.bind (assertMulModEq_cost lk1.1 dx dy lk1.2) fun _ =>
     CostIs.bind (witnessPair509_cost (montX3IR lk1.1 x1 x2)) fun xk2 =>
     CostIs.bind (sqr254_cost lk1.1) fun lam2 =>
     CostIs.bind (rippleAddCin_cost (zextWord lam2 1) (constWord 509 (4 * q)) 0) fun lhs2 =>
     CostIs.bind (constMulQ_cost xk2.2) fun kq2 =>
     CostIs.bind (addWord_cost xk2.1 x1) fun s1 =>
     CostIs.bind (addWord_cost x2 (constWord 254 montANat)) fun s2 =>
     CostIs.bind (addWord_cost s1 s2) fun s3 =>
     CostIs.bind (rippleAddCin_cost kq2 (zextWord s3 253) 0) fun rhs2 =>
     CostIs.bind (assertEqWord_cost lhs2.1 rhs2.1) fun _ =>
     CostIs.bind (assertEqWire_cost lhs2.2 0) fun _ =>
     CostIs.bind (assertEqWire_cost rhs2.2 0) fun _ =>
     CostIs.bind (assertLtQ_cost xk2.1) fun _ =>
     CostIs.bind (modSubQ_cost x1 xk2.1) fun dx3 =>
     CostIs.bind (witnessPair509_cost (montY3IR lk1.1 dx3 y1)) fun yk3 =>
     CostIs.bind (mul254_cost lk1.1 dx3) fun prod3 =>
     CostIs.bind (rippleAddCin_cost (zextWord prod3 1) (constWord 509 (2 * q)) 0) fun lhs3 =>
     CostIs.bind (constMulQ_cost yk3.2) fun kq3 =>
     CostIs.bind (addWord_cost yk3.1 y1) fun sy =>
     CostIs.bind (rippleAddCin_cost kq3 (zextWord sy 254) 0) fun rhs3 =>
     CostIs.bind (assertEqWord_cost lhs3.1 rhs3.1) fun _ =>
     CostIs.bind (assertEqWire_cost lhs3.2 0) fun _ =>
     CostIs.bind (assertEqWire_cost rhs3.2 0) fun _ =>
     CostIs.bind (assertLtQ_cost yk3.1) fun _ =>
     CostIs.pure _)
    (by simp only [montAddStepCostA, montAddStepCostC, count_add_mk, count_add_zero]; congr 1 <;> omega)

theorem montAddStep_elab (x1 y1 x2 y2 : Word 254) :
    ElabSpec (montAddStep x1 y1 x2 y2) montAddStepCostA :=
  ElabSpec.eq
    (ElabSpec.bind (modSubQ_elab x2 x1) fun dx =>
     ElabSpec.bind (modSubQ_elab y2 y1) fun dy =>
     ElabSpec.bind (witnessPair509_elab (divModQIR dy dx)) fun lk1 =>
     ElabSpec.bind (assertMulModEq_elab lk1.1 dx dy lk1.2) fun _ =>
     ElabSpec.bind (witnessPair509_elab (montX3IR lk1.1 x1 x2)) fun xk2 =>
     ElabSpec.bind (sqr254_elab lk1.1) fun lam2 =>
     ElabSpec.bind (rippleAddCin_elab (zextWord lam2 1) (constWord 509 (4 * q)) 0) fun lhs2 =>
     ElabSpec.bind (constMulQ_elab xk2.2) fun kq2 =>
     ElabSpec.bind (addWord_elab xk2.1 x1) fun s1 =>
     ElabSpec.bind (addWord_elab x2 (constWord 254 montANat)) fun s2 =>
     ElabSpec.bind (addWord_elab s1 s2) fun s3 =>
     ElabSpec.bind (rippleAddCin_elab kq2 (zextWord s3 253) 0) fun rhs2 =>
     ElabSpec.bind (assertEqWord_elab lhs2.1 rhs2.1) fun _ =>
     ElabSpec.bind (assertEqWire_elab lhs2.2 0) fun _ =>
     ElabSpec.bind (assertEqWire_elab rhs2.2 0) fun _ =>
     ElabSpec.bind (assertLtQ_elab xk2.1) fun _ =>
     ElabSpec.bind (modSubQ_elab x1 xk2.1) fun dx3 =>
     ElabSpec.bind (witnessPair509_elab (montY3IR lk1.1 dx3 y1)) fun yk3 =>
     ElabSpec.bind (mul254_elab lk1.1 dx3) fun prod3 =>
     ElabSpec.bind (rippleAddCin_elab (zextWord prod3 1) (constWord 509 (2 * q)) 0) fun lhs3 =>
     ElabSpec.bind (constMulQ_elab yk3.2) fun kq3 =>
     ElabSpec.bind (addWord_elab yk3.1 y1) fun sy =>
     ElabSpec.bind (rippleAddCin_elab kq3 (zextWord sy 254) 0) fun rhs3 =>
     ElabSpec.bind (assertEqWord_elab lhs3.1 rhs3.1) fun _ =>
     ElabSpec.bind (assertEqWire_elab lhs3.2 0) fun _ =>
     ElabSpec.bind (assertEqWire_elab rhs3.2 0) fun _ =>
     ElabSpec.bind (assertLtQ_elab yk3.1) fun _ =>
     ElabSpec.pure _)
    (by simp only [montAddStepCostA]; omega)

theorem montAddStep_checked {aff : Prop} (x1 y1 x2 y2 : Word 254)
    (hx1 : aff → GF2Core.AffineW x1) (hy1 : aff → GF2Core.AffineW y1)
    (hx2 : aff → GF2Core.AffineW x2) (hy2 : aff → GF2Core.AffineW y2) :
    Checked aff (montAddStep x1 y1 x2 y2) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (modSubQ_checked x2 x1 hx2 hx1) fun dx hdx =>
  Checked.bind (modSubQ_checked y2 y1 hy2 hy1) fun dy hdy =>
  Checked.bind (witnessPair509_checked (divModQIR dy dx) (isIR_divModQIR dy dx)) fun lk1 hlk1 =>
  Checked.bind (assertMulModEq_checked lk1.1 dx dy lk1.2
    (fun h => (hlk1 h).1) hdx hdy (fun h => (hlk1 h).2)) fun _ _ =>
  Checked.bind (witnessPair509_checked (montX3IR lk1.1 x1 x2) (isIR_montX3IR lk1.1 x1 x2)) fun xk2 hxk2 =>
  Checked.bind (sqr254_checked lk1.1 (fun h => (hlk1 h).1)) fun lam2 hlam2 =>
  Checked.bind (rippleAddCin_checked (zextWord lam2 1) (constWord 509 (4 * q)) 0
    (fun h => affine_zextWord (hlam2 h) 1) (fun _ => affine_constWord 509 _) (fun _ => affine_const 0))
    fun lhs2 hlhs2 =>
  Checked.bind (constMulQ_checked xk2.2 (fun h => (hxk2 h).2)) fun kq2 hkq2 =>
  Checked.bind (addWord_checked xk2.1 x1 (fun h => (hxk2 h).1) hx1) fun s1 hs1 =>
  Checked.bind (addWord_checked x2 (constWord 254 montANat) hx2 (fun _ => affine_constWord 254 _))
    fun s2 hs2 =>
  Checked.bind (addWord_checked s1 s2 hs1 hs2) fun s3 hs3 =>
  Checked.bind (rippleAddCin_checked kq2 (zextWord s3 253) 0 hkq2
    (fun h => affine_zextWord (hs3 h) 253) (fun _ => affine_const 0)) fun rhs2 hrhs2 =>
  Checked.bind (assertEqWord_checked lhs2.1 rhs2.1 (fun h => (hlhs2 h).1) (fun h => (hrhs2 h).1)) fun _ _ =>
  Checked.bind (assertEqWire_checked lhs2.2 0 (fun h => (hlhs2 h).2) (fun _ => affine_const 0)) fun _ _ =>
  Checked.bind (assertEqWire_checked rhs2.2 0 (fun h => (hrhs2 h).2) (fun _ => affine_const 0)) fun _ _ =>
  Checked.bind (assertLtQ_checked xk2.1 (fun h => (hxk2 h).1)) fun _ _ =>
  Checked.bind (modSubQ_checked x1 xk2.1 hx1 (fun h => (hxk2 h).1)) fun dx3 hdx3 =>
  Checked.bind (witnessPair509_checked (montY3IR lk1.1 dx3 y1) (isIR_montY3IR lk1.1 dx3 y1)) fun yk3 hyk3 =>
  Checked.bind (mul254_checked lk1.1 dx3 (fun h => (hlk1 h).1) hdx3) fun prod3 hprod3 =>
  Checked.bind (rippleAddCin_checked (zextWord prod3 1) (constWord 509 (2 * q)) 0
    (fun h => affine_zextWord (hprod3 h) 1) (fun _ => affine_constWord 509 _) (fun _ => affine_const 0))
    fun lhs3 hlhs3 =>
  Checked.bind (constMulQ_checked yk3.2 (fun h => (hyk3 h).2)) fun kq3 hkq3 =>
  Checked.bind (addWord_checked yk3.1 y1 (fun h => (hyk3 h).1) hy1) fun sy hsy =>
  Checked.bind (rippleAddCin_checked kq3 (zextWord sy 254) 0 hkq3
    (fun h => affine_zextWord (hsy h) 254) (fun _ => affine_const 0)) fun rhs3 hrhs3 =>
  Checked.bind (assertEqWord_checked lhs3.1 rhs3.1 (fun h => (hlhs3 h).1) (fun h => (hrhs3 h).1)) fun _ _ =>
  Checked.bind (assertEqWire_checked lhs3.2 0 (fun h => (hlhs3 h).2) (fun _ => affine_const 0)) fun _ _ =>
  Checked.bind (assertEqWire_checked rhs3.2 0 (fun h => (hrhs3 h).2) (fun _ => affine_const 0)) fun _ _ =>
  Checked.bind (assertLtQ_checked yk3.1 (fun h => (hyk3 h).1)) fun _ _ =>
  Checked.pure (xk2.1, yk3.1) fun h => ⟨(hxk2 h).1, (hyk3 h).1⟩

theorem montAddStep_safe {m : ℕ} (x1 y1 x2 y2 : Word 254)
    (hx1 : ReadsW m x1) (hy1 : ReadsW m y1) (hx2 : ReadsW m x2) (hy2 : ReadsW m y2) :
    Safe m (montAddStep x1 y1 x2 y2) (fun m' r => ReadsW m' r.1 ∧ ReadsW m' r.2) :=
  Safe.bind (modSubQ_safe x2 x1 hx2 hx1) fun _ hm1 dx hdx =>
  Safe.bind (modSubQ_safe y2 y1 (readsW_mono hy2 hm1) (readsW_mono hy1 hm1)) fun _ hm2 dy hdy =>
  have h12 : m ≤ _ := le_trans hm1 hm2
  Safe.bind (witnessPair509_safe (divModQIR dy dx) fun k hk _ _ hag =>
    eval_divModQIR_congr dy dx
      (fun i hi => (hdy i hi).mono hk _ _ hag)
      (fun i hi => (hdx i hi).mono (le_trans hm2 hk) _ _ hag)) fun _ hm3 lk1 hlk1 =>
  have h13 : m ≤ _ := le_trans h12 hm3
  Safe.bind (assertMulModEq_safe lk1.1 dx dy lk1.2 hlk1.1
    (readsW_mono hdx (le_trans hm2 hm3)) (readsW_mono hdy hm3) hlk1.2) fun _ hm4 _ _ =>
  have h14 : m ≤ _ := le_trans h13 hm4
  Safe.bind (witnessPair509_safe (montX3IR lk1.1 x1 x2) fun k hk _ _ hag =>
    eval_montX3IR_congr lk1.1 x1 x2
      (fun i hi => (hlk1.1 i hi).mono (le_trans hm4 hk) _ _ hag)
      (fun i hi => (hx1 i hi).mono (le_trans h14 hk) _ _ hag)
      (fun i hi => (hx2 i hi).mono (le_trans h14 hk) _ _ hag)) fun _ hm5 xk2 hxk2 =>
  have h15 : m ≤ _ := le_trans h14 hm5
  Safe.bind (sqr254_safe lk1.1 (readsW_mono hlk1.1 (le_trans hm4 hm5))) fun m6 hm6 lam2 hlam2 =>
  Safe.bind (rippleAddCin_safe (zextWord lam2 1) (constWord 509 (4 * q)) 0
    (reads_zextWord hlam2 1) (reads_constWord m6 509 _) (Reads.const m6 0)) fun _ hm7 lhs2 _ =>
  have h57 : _ ≤ _ := le_trans hm6 hm7
  Safe.bind (constMulQ_safe xk2.2 (readsW_mono hxk2.2 h57)) fun _ hm8 kq2 hkq2 =>
  have h58 : _ ≤ _ := le_trans h57 hm8
  Safe.bind (addWord_safe xk2.1 x1 (readsW_mono hxk2.1 h58) (readsW_mono hx1 (le_trans h15 h58)))
    fun m9 hm9 s1 hs1 =>
  Safe.bind (addWord_safe x2 (constWord 254 montANat)
    (readsW_mono hx2 (le_trans (le_trans h15 h58) hm9)) (reads_constWord m9 254 _)) fun _ hm10 s2 hs2 =>
  Safe.bind (addWord_safe s1 s2 (readsW_mono hs1 hm10) hs2) fun m11 hm11 s3 hs3 =>
  Safe.bind (rippleAddCin_safe kq2 (zextWord s3 253) 0
    (readsW_mono hkq2 (le_trans hm9 (le_trans hm10 hm11))) (reads_zextWord hs3 253) (Reads.const m11 0))
    fun m12 hm12 rhs2 _ =>
  Safe.bind (assertEqWord_safe m12 lhs2.1 rhs2.1) fun m13 hm13 _ _ =>
  Safe.bind (assertEqWire_safe m13 lhs2.2 0) fun m14 hm14 _ _ =>
  Safe.bind (assertEqWire_safe m14 rhs2.2 0) fun _ hm15 _ _ =>
  have h5_15 : _ ≤ _ := le_trans h58 (le_trans hm9 (le_trans hm10 (le_trans hm11 (le_trans hm12 (le_trans hm13 (le_trans hm14 hm15))))))
  Safe.bind (assertLtQ_safe xk2.1 (readsW_mono hxk2.1 h5_15)) fun _ hm16 _ _ =>
  have h5_16 : _ ≤ _ := le_trans h5_15 hm16
  have h1_16 : m ≤ _ := le_trans h15 h5_16
  Safe.bind (modSubQ_safe x1 xk2.1 (readsW_mono hx1 h1_16) (readsW_mono hxk2.1 h5_16)) fun _ hm17 dx3 hdx3 =>
  have h3_17 : _ ≤ _ := le_trans (le_trans hm4 hm5) (le_trans h5_16 hm17)
  have h1_17 : m ≤ _ := le_trans h1_16 hm17
  Safe.bind (witnessPair509_safe (montY3IR lk1.1 dx3 y1) fun k hk _ _ hag =>
    eval_montY3IR_congr lk1.1 dx3 y1
      (fun i hi => (hlk1.1 i hi).mono (le_trans h3_17 hk) _ _ hag)
      (fun i hi => (hdx3 i hi).mono hk _ _ hag)
      (fun i hi => (hy1 i hi).mono (le_trans h1_17 hk) _ _ hag)) fun _ hm18 yk3 hyk3 =>
  Safe.bind (mul254_safe lk1.1 dx3 (readsW_mono hlk1.1 (le_trans h3_17 hm18)) (readsW_mono hdx3 hm18))
    fun m19 hm19 prod3 hprod3 =>
  Safe.bind (rippleAddCin_safe (zextWord prod3 1) (constWord 509 (2 * q)) 0
    (reads_zextWord hprod3 1) (reads_constWord m19 509 _) (Reads.const m19 0)) fun _ hm20 lhs3 _ =>
  Safe.bind (constMulQ_safe yk3.2 (readsW_mono hyk3.2 (le_trans hm19 hm20))) fun _ hm21 kq3 hkq3 =>
  have h18_21 : _ ≤ _ := le_trans hm19 (le_trans hm20 hm21)
  Safe.bind (addWord_safe yk3.1 y1 (readsW_mono hyk3.1 h18_21)
    (readsW_mono hy1 (le_trans h1_17 (le_trans hm18 h18_21)))) fun m22 hm22 sy hsy =>
  Safe.bind (rippleAddCin_safe kq3 (zextWord sy 254) 0 (readsW_mono hkq3 hm22)
    (reads_zextWord hsy 254) (Reads.const m22 0)) fun m23 hm23 rhs3 _ =>
  Safe.bind (assertEqWord_safe m23 lhs3.1 rhs3.1) fun m24 hm24 _ _ =>
  Safe.bind (assertEqWire_safe m24 lhs3.2 0) fun m25 hm25 _ _ =>
  Safe.bind (assertEqWire_safe m25 rhs3.2 0) fun _ hm26 _ _ =>
  have h18_26 : _ ≤ _ := le_trans h18_21 (le_trans hm22 (le_trans hm23 (le_trans hm24 (le_trans hm25 hm26))))
  Safe.bind (assertLtQ_safe yk3.1 (readsW_mono hyk3.1 h18_26)) fun _ hm27 _ _ =>
  Safe.pure (xk2.1, yk3.1) fun _ hm28 =>
    ⟨readsW_mono hxk2.1 (le_trans h5_16 (le_trans hm17 (le_trans hm18 (le_trans h18_26 (le_trans hm27 hm28))))),
     readsW_mono hyk3.1 (le_trans h18_26 (le_trans hm27 hm28))⟩

private theorem four_q_lt_509 : 4 * q < 2 ^ 509 := by
  have h1 : 4 * q < 2 ^ 256 := by norm_num [Specs.BabyJubJub.q]
  exact lt_trans h1 (Nat.pow_lt_pow_right (by norm_num) (by norm_num))

private theorem two_q_lt_509 : 2 * q < 2 ^ 509 := by
  have h1 : 2 * q < 2 ^ 256 := by norm_num [Specs.BabyJubJub.q]
  exact lt_trans h1 (Nat.pow_lt_pow_right (by norm_num) (by norm_num))

private theorem montANat_lt_254 : montANat < 2 ^ 254 := by norm_num [montANat]

private theorem montAdd_algebra {vx1 vy1 vx2 vy2 vlam vx3 vy3 vdx vdy vdx3 vk1 vk2 vk3 : ℕ}
    (hne : (vx1 : Fq) ≠ (vx2 : Fq))
    (hdx : (vdx : Fq) = (vx2 : Fq) - (vx1 : Fq))
    (hdy : (vdy : Fq) = (vy2 : Fq) - (vy1 : Fq))
    (hdx3 : (vdx3 : Fq) = (vx1 : Fq) - (vx3 : Fq))
    (hmul1 : vlam * vdx = vk1 * q + vdy)
    (hx3_nat : vlam * vlam + 4 * q = vk2 * q + (vx3 + vx1 + (vx2 + montANat)))
    (hy3_nat : vlam * vdx3 + 2 * q = vk3 * q + (vy3 + vy1)) :
    (⟨(vx3 : Fq), (vy3 : Fq)⟩ : MontPoint) =
      montAdd ⟨(vx1 : Fq), (vy1 : Fq)⟩ ⟨(vx2 : Fq), (vy2 : Fq)⟩ := by
  have hdx_ne : (vx2 : Fq) - (vx1 : Fq) ≠ 0 := sub_ne_zero.mpr hne.symm
  have hlam_eq : (vlam : Fq) = ((vy2 : Fq) - (vy1 : Fq)) / ((vx2 : Fq) - (vx1 : Fq)) := by
    apply eq_div_of_mul_eq hdx_ne
    have h1 := zmod_eq_of_nat_mul_eq hmul1
    rw [hdx, hdy] at h1; exact h1
  have hx3_fq : (vx3 : Fq) = (vlam : Fq) ^ 2 - A_mont - (vx1 : Fq) - (vx2 : Fq) := by
    have hcast := congrArg (Nat.cast : ℕ → Fq) hx3_nat
    simp only [Nat.cast_add, Nat.cast_mul, q_cast_zero, mul_zero, add_zero, zero_add, montANat_eq] at hcast
    linear_combination -hcast
  have hy3_fq : (vy3 : Fq) = (vlam : Fq) * ((vx1 : Fq) - (vx3 : Fq)) - (vy1 : Fq) := by
    have hcast := congrArg (Nat.cast : ℕ → Fq) hy3_nat
    simp only [Nat.cast_add, Nat.cast_mul, q_cast_zero, mul_zero, add_zero, zero_add, hdx3] at hcast
    linear_combination -hcast
  simp only [montAdd, hlam_eq] at hx3_fq hy3_fq ⊢
  congr 1
  rw [hy3_fq, hx3_fq]

theorem montAddStep_sound (env : Environment K) (x1 y1 x2 y2 : Word 254)
    (hx1 : wordVal env x1 < q) (hy1 : wordVal env y1 < q)
    (hx2 : wordVal env x2 < q) (hy2 : wordVal env y2 < q)
    (hne : (wordVal env x1 : Fq) ≠ (wordVal env x2 : Fq)) :
    soundJudge env (montAddStep x1 y1 x2 y2) (fun r =>
      wordVal env r.1 < q ∧ wordVal env r.2 < q ∧
      (⟨(wordVal env r.1 : Fq), (wordVal env r.2 : Fq)⟩ : MontPoint) =
        montAdd ⟨(wordVal env x1 : Fq), (wordVal env y1 : Fq)⟩
                ⟨(wordVal env x2 : Fq), (wordVal env y2 : Fq)⟩) :=
  soundJudge.bind (modSubQ_sound env x2 x1 hx2 hx1) fun dx hdx =>
  soundJudge.bind (modSubQ_sound env y2 y1 hy2 hy1) fun dy hdy =>
  soundJudge.bind (witnessPair509_sound env (divModQIR dy dx)) fun lk1 _ =>
  soundJudge.bind (assertMulModEq_sound env lk1.1 dx dy lk1.2) fun _ hmul1 =>
  soundJudge.bind (witnessPair509_sound env (montX3IR lk1.1 x1 x2)) fun xk2 _ =>
  soundJudge.bind (sqr254_sound env lk1.1) fun lam2 hlam2 =>
  soundJudge.bind (rippleAddCin_sound env (zextWord lam2 1) (constWord 509 (4 * q)) 0) fun lhs2 hlhs2 =>
  soundJudge.bind (constMulQ_sound env xk2.2) fun kq2 hkq2 =>
  soundJudge.bind (addWord_sound env xk2.1 x1) fun s1 hs1 =>
  soundJudge.bind (addWord_sound env x2 (constWord 254 montANat)) fun s2 hs2 =>
  soundJudge.bind (addWord_sound env s1 s2) fun s3 hs3 =>
  soundJudge.bind (rippleAddCin_sound env kq2 (zextWord s3 253) 0) fun rhs2 hrhs2 =>
  soundJudge.bind (assertEqWord_sound env lhs2.1 rhs2.1) fun _ heq2 =>
  soundJudge.bind (assertEqWire_sound env lhs2.2 0) fun _ hlc2 =>
  soundJudge.bind (assertEqWire_sound env rhs2.2 0) fun _ hrc2 =>
  soundJudge.bind (assertLtQ_sound env xk2.1) fun _ hx3lt =>
  soundJudge.bind (modSubQ_sound env x1 xk2.1 hx1 hx3lt) fun dx3 hdx3 =>
  soundJudge.bind (witnessPair509_sound env (montY3IR lk1.1 dx3 y1)) fun yk3 _ =>
  soundJudge.bind (mul254_sound env lk1.1 dx3) fun prod3 hprod3 =>
  soundJudge.bind (rippleAddCin_sound env (zextWord prod3 1) (constWord 509 (2 * q)) 0) fun lhs3 hlhs3 =>
  soundJudge.bind (constMulQ_sound env yk3.2) fun kq3 hkq3 =>
  soundJudge.bind (addWord_sound env yk3.1 y1) fun sy hsy =>
  soundJudge.bind (rippleAddCin_sound env kq3 (zextWord sy 254) 0) fun rhs3 hrhs3 =>
  soundJudge.bind (assertEqWord_sound env lhs3.1 rhs3.1) fun _ heq3 =>
  soundJudge.bind (assertEqWire_sound env lhs3.2 0) fun _ hlc3 =>
  soundJudge.bind (assertEqWire_sound env rhs3.2 0) fun _ hrc3 =>
  soundJudge.bind (assertLtQ_sound env yk3.1) fun _ hy3lt =>
  soundJudge.pure (xk2.1, yk3.1) (by
    refine ⟨hx3lt, hy3lt, ?_⟩
    have hx3_nat : wordVal env lk1.1 * wordVal env lk1.1 + 4 * q =
        wordVal env xk2.2 * q + (wordVal env xk2.1 + wordVal env x1 + (wordVal env x2 + montANat)) := by
      simp only [Expression.eval, ZMod.val_zero, add_zero, wordVal_zextWord,
        wordVal_constWord] at hlhs2 hrhs2 hlc2 hrc2 hs2
      rw [Nat.mod_eq_of_lt four_q_lt_509, hlam2, hlc2, ZMod.val_zero, Nat.mul_zero, add_zero] at hlhs2
      rw [hkq2, hs3, hs1, hs2, Nat.mod_eq_of_lt montANat_lt_254, hrc2, ZMod.val_zero, Nat.mul_zero, add_zero] at hrhs2
      exact hlhs2.trans (heq2.trans hrhs2.symm)
    have hy3_nat : wordVal env lk1.1 * wordVal env dx3 + 2 * q =
        wordVal env yk3.2 * q + (wordVal env yk3.1 + wordVal env y1) := by
      simp only [Expression.eval, ZMod.val_zero, add_zero, wordVal_zextWord,
        wordVal_constWord] at hlhs3 hrhs3 hlc3 hrc3
      rw [Nat.mod_eq_of_lt two_q_lt_509, hprod3, hlc3, ZMod.val_zero, Nat.mul_zero, add_zero] at hlhs3
      rw [hkq3, hsy, hrc3, ZMod.val_zero, Nat.mul_zero, add_zero] at hrhs3
      exact hlhs3.trans (heq3.trans hrhs3.symm)
    exact montAdd_algebra hne (modSubQ_fq hx2 hx1 hdx.2) (modSubQ_fq hy2 hy1 hdy.2)
      (modSubQ_fq hx1 hx3lt hdx3.2) hmul1 hx3_nat hy3_nat)

private theorem divModQRaw_spec' {a b : ℕ} (ha : a < q) (hb : b < q) (hne : b ≠ 0) :
    (divModQRaw a b).1 < q ∧ (divModQRaw a b).2 < 2 ^ 255 ∧
      (divModQRaw a b).1 * b = (divModQRaw a b).2 * q + a := by
  have h := divModQRaw_spec ha hb hne
  rcases hpair : divModQRaw a b with ⟨v1, v2⟩
  rw [hpair] at h
  exact h

private theorem montX3Raw_spec' {vlam vx1 vx2 : ℕ} (hlam : vlam < q) (hx1 : vx1 < q) (hx2 : vx2 < q) :
    (montX3Raw vlam vx1 vx2).1 < q ∧ (montX3Raw vlam vx1 vx2).2 < 2 ^ 255 ∧
      vlam * vlam + 4 * q = (montX3Raw vlam vx1 vx2).2 * q + (montX3Raw vlam vx1 vx2).1 + vx1 + vx2 + montANat := by
  have h := montX3Raw_spec hlam hx1 hx2
  rcases hpair : montX3Raw vlam vx1 vx2 with ⟨v1, v2⟩
  rw [hpair] at h
  exact h

private theorem eval_montX3IR_raw (lam x1 x2 : Word 254) (env : ProverEnvironment K) :
    (montX3IR lam x1 x2).eval env =
      pairBitsVec (montX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2)).1
                  (montX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2)).2 := by
  rw [eval_montX3IR]
  simp only [montX3Value, montX3Raw]

private theorem montY3Raw_spec' {vlam vdx3 vy1 : ℕ} (hlam : vlam < q) (hdx3 : vdx3 < q) (hy1 : vy1 < q) :
    (montY3Raw vlam vdx3 vy1).1 < q ∧ (montY3Raw vlam vdx3 vy1).2 < 2 ^ 255 ∧
      vlam * vdx3 + 2 * q = (montY3Raw vlam vdx3 vy1).2 * q + (montY3Raw vlam vdx3 vy1).1 + vy1 := by
  have h := montY3Raw_spec hlam hdx3 hy1
  rcases hpair : montY3Raw vlam vdx3 vy1 with ⟨v1, v2⟩
  rw [hpair] at h
  exact h

private theorem eval_montY3IR_raw (lam dx3 y1 : Word 254) (env : ProverEnvironment K) :
    (montY3IR lam dx3 y1).eval env =
      pairBitsVec (montY3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment dx3) (wordVal env.toEnvironment y1)).1
                  (montY3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment dx3) (wordVal env.toEnvironment y1)).2 := by
  rw [eval_montY3IR]
  simp only [montY3Value, montY3Raw]

theorem montAddStep_complete (env : ProverEnvironment K) (x1 y1 x2 y2 : Word 254)
    (hx1 : wordVal env.toEnvironment x1 < q) (hy1 : wordVal env.toEnvironment y1 < q)
    (hx2 : wordVal env.toEnvironment x2 < q) (hy2 : wordVal env.toEnvironment y2 < q)
    (hne : (wordVal env.toEnvironment x1 : Fq) ≠ (wordVal env.toEnvironment x2 : Fq)) :
    completeJudge env (montAddStep x1 y1 x2 y2) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧ wordVal env.toEnvironment r.2 < q ∧
      (⟨(wordVal env.toEnvironment r.1 : Fq), (wordVal env.toEnvironment r.2 : Fq)⟩ : MontPoint) =
        montAdd ⟨(wordVal env.toEnvironment x1 : Fq), (wordVal env.toEnvironment y1 : Fq)⟩
                ⟨(wordVal env.toEnvironment x2 : Fq), (wordVal env.toEnvironment y2 : Fq)⟩) :=
  completeJudge.bind (modSubQ_complete env x2 x1 hx2 hx1) fun dx hdx =>
  completeJudge.bind (modSubQ_complete env y2 y1 hy2 hy1) fun dy hdy => by
    have hdx_fq := modSubQ_fq hx2 hx1 hdx.2
    have hdy_fq := modSubQ_fq hy2 hy1 hdy.2
    have hdx_ne_nat : wordVal env.toEnvironment dx ≠ 0 := by
      intro h0
      have hfq : (wordVal env.toEnvironment dx : Fq) = 0 := by rw [h0]; rfl
      rw [hdx_fq] at hfq
      exact hne (sub_eq_zero.mp hfq).symm
    have hdiv := divModQRaw_spec' hdy.1 hdx.1 hdx_ne_nat
    refine completeJudge.bind (witnessPair509_complete env (divModQIR dy dx)
      (lt_trans hdiv.1 q_lt_2_254) hdiv.2.1 (eval_divModQIR dy dx env)) fun lk1 hlk1 => ?_
    have hmul1 : wordVal env.toEnvironment lk1.1 * wordVal env.toEnvironment dx =
        wordVal env.toEnvironment lk1.2 * q + wordVal env.toEnvironment dy := by
      rw [hlk1.1, hlk1.2]; exact hdiv.2.2
    have hlam_lt : wordVal env.toEnvironment lk1.1 < q := by rw [hlk1.1]; exact hdiv.1
    refine completeJudge.bind (assertMulModEq_complete env lk1.1 dx dy lk1.2 hmul1) fun _ _ => ?_
    have hx3spec := montX3Raw_spec' hlam_lt hx1 hx2
    have hx3eval : (montX3IR lk1.1 x1 x2).eval env =
        pairBitsVec (montX3Raw (wordVal env.toEnvironment lk1.1) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2)).1
                    (montX3Raw (wordVal env.toEnvironment lk1.1) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2)).2 :=
      eval_montX3IR_raw lk1.1 x1 x2 env
    refine completeJudge.bind (witnessPair509_complete env (montX3IR lk1.1 x1 x2)
      (lt_trans hx3spec.1 q_lt_2_254) hx3spec.2.1 hx3eval) fun xk2 hxk2 => ?_
    have hx3_lt : wordVal env.toEnvironment xk2.1 < q := by rw [hxk2.1]; exact hx3spec.1
    have hx3_eq : wordVal env.toEnvironment lk1.1 * wordVal env.toEnvironment lk1.1 + 4 * q =
        wordVal env.toEnvironment xk2.2 * q +
        (wordVal env.toEnvironment xk2.1 + wordVal env.toEnvironment x1 + (wordVal env.toEnvironment x2 + montANat)) := by
      rw [hxk2.1, hxk2.2]; linarith [hx3spec.2.2]
    refine completeJudge.bind (sqr254_complete env lk1.1) fun lam2 hlam2 => ?_
    refine completeJudge.bind (rippleAddCin_complete env (zextWord lam2 1) (constWord 509 (4 * q)) 0) fun lhs2 hlhs2 => ?_
    refine completeJudge.bind (constMulQ_complete env xk2.2) fun kq2 hkq2 => ?_
    refine completeJudge.bind (addWord_complete env xk2.1 x1) fun s1 hs1 => ?_
    refine completeJudge.bind (addWord_complete env x2 (constWord 254 montANat)) fun s2 hs2 => ?_
    refine completeJudge.bind (addWord_complete env s1 s2) fun s3 hs3 => ?_
    refine completeJudge.bind (rippleAddCin_complete env kq2 (zextWord s3 253) 0) fun rhs2 hrhs2 => ?_
    have hlhs2_lt : wordVal env.toEnvironment lk1.1 * wordVal env.toEnvironment lk1.1 + 4 * q < 2 ^ 509 := by
      have hsq := mul254_lt_2_508 (lt_trans hlam_lt q_lt_2_254) (lt_trans hlam_lt q_lt_2_254)
      have h4q : 4 * q < 2 ^ 256 := by norm_num [Specs.BabyJubJub.q]
      exact lt_trans (Nat.add_lt_add hsq h4q) pow508_add_pow256_lt_509
    simp only [Expression.eval, ZMod.val_zero, add_zero, wordVal_zextWord, wordVal_constWord] at hlhs2 hrhs2 hs2
    rw [hlam2, Nat.mod_eq_of_lt four_q_lt_509] at hlhs2
    rw [hkq2, hs3, hs1, hs2, Nat.mod_eq_of_lt montANat_lt_254] at hrhs2
    have hlc2_val : (lhs2.2.eval env.toEnvironment).val = 0 := carry_zero_of_lt hlhs2_lt hlhs2
    have hrc2_val : (rhs2.2.eval env.toEnvironment).val = 0 :=
      carry_zero_of_lt (hx3_eq ▸ hlhs2_lt) hrhs2
    have hlc2 : lhs2.2.eval env.toEnvironment = (0 : Wire).eval env.toEnvironment := (ZMod.val_eq_zero _).mp hlc2_val
    have hrc2 : rhs2.2.eval env.toEnvironment = (0 : Wire).eval env.toEnvironment := (ZMod.val_eq_zero _).mp hrc2_val
    have heq2 : wordVal env.toEnvironment lhs2.1 = wordVal env.toEnvironment rhs2.1 := by
      rw [hlc2_val, Nat.mul_zero, add_zero] at hlhs2
      rw [hrc2_val, Nat.mul_zero, add_zero] at hrhs2
      exact hlhs2.symm.trans (hx3_eq.trans hrhs2)
    refine completeJudge.bind (assertEqWord_complete env lhs2.1 rhs2.1 heq2) fun _ _ => ?_
    refine completeJudge.bind (assertEqWire_complete env lhs2.2 0 hlc2) fun _ _ => ?_
    refine completeJudge.bind (assertEqWire_complete env rhs2.2 0 hrc2) fun _ _ => ?_
    refine completeJudge.bind (assertLtQ_complete env xk2.1 hx3_lt) fun _ _ => ?_
    refine completeJudge.bind (modSubQ_complete env x1 xk2.1 hx1 hx3_lt) fun dx3 hdx3 => ?_
    have hy3spec := montY3Raw_spec' hlam_lt hdx3.1 hy1
    have hy3eval : (montY3IR lk1.1 dx3 y1).eval env =
        pairBitsVec (montY3Raw (wordVal env.toEnvironment lk1.1) (wordVal env.toEnvironment dx3) (wordVal env.toEnvironment y1)).1
                    (montY3Raw (wordVal env.toEnvironment lk1.1) (wordVal env.toEnvironment dx3) (wordVal env.toEnvironment y1)).2 :=
      eval_montY3IR_raw lk1.1 dx3 y1 env
    refine completeJudge.bind (witnessPair509_complete env (montY3IR lk1.1 dx3 y1)
      (lt_trans hy3spec.1 q_lt_2_254) hy3spec.2.1 hy3eval) fun yk3 hyk3 => ?_
    have hy3_lt : wordVal env.toEnvironment yk3.1 < q := by rw [hyk3.1]; exact hy3spec.1
    have hy3_eq : wordVal env.toEnvironment lk1.1 * wordVal env.toEnvironment dx3 + 2 * q =
        wordVal env.toEnvironment yk3.2 * q + (wordVal env.toEnvironment yk3.1 + wordVal env.toEnvironment y1) := by
      rw [hyk3.1, hyk3.2]; linarith [hy3spec.2.2]
    refine completeJudge.bind (mul254_complete env lk1.1 dx3) fun prod3 hprod3 => ?_
    refine completeJudge.bind (rippleAddCin_complete env (zextWord prod3 1) (constWord 509 (2 * q)) 0) fun lhs3 hlhs3 => ?_
    refine completeJudge.bind (constMulQ_complete env yk3.2) fun kq3 hkq3 => ?_
    refine completeJudge.bind (addWord_complete env yk3.1 y1) fun sy hsy => ?_
    refine completeJudge.bind (rippleAddCin_complete env kq3 (zextWord sy 254) 0) fun rhs3 hrhs3 => ?_
    have hlhs3_lt : wordVal env.toEnvironment lk1.1 * wordVal env.toEnvironment dx3 + 2 * q < 2 ^ 509 := by
      have hm := mul254_lt_2_508 (lt_trans hlam_lt q_lt_2_254) (lt_trans hdx3.1 q_lt_2_254)
      have h2q : 2 * q < 2 ^ 256 := by norm_num [Specs.BabyJubJub.q]
      exact lt_trans (Nat.add_lt_add hm h2q) pow508_add_pow256_lt_509
    simp only [Expression.eval, ZMod.val_zero, add_zero, wordVal_zextWord, wordVal_constWord] at hlhs3 hrhs3
    rw [hprod3, Nat.mod_eq_of_lt two_q_lt_509] at hlhs3
    rw [hkq3, hsy] at hrhs3
    have hlc3_val : (lhs3.2.eval env.toEnvironment).val = 0 := carry_zero_of_lt hlhs3_lt hlhs3
    have hrc3_val : (rhs3.2.eval env.toEnvironment).val = 0 :=
      carry_zero_of_lt (hy3_eq ▸ hlhs3_lt) hrhs3
    have hlc3 : lhs3.2.eval env.toEnvironment = (0 : Wire).eval env.toEnvironment := (ZMod.val_eq_zero _).mp hlc3_val
    have hrc3 : rhs3.2.eval env.toEnvironment = (0 : Wire).eval env.toEnvironment := (ZMod.val_eq_zero _).mp hrc3_val
    have heq3 : wordVal env.toEnvironment lhs3.1 = wordVal env.toEnvironment rhs3.1 := by
      rw [hlc3_val, Nat.mul_zero, add_zero] at hlhs3
      rw [hrc3_val, Nat.mul_zero, add_zero] at hrhs3
      exact hlhs3.symm.trans (hy3_eq.trans hrhs3)
    refine completeJudge.bind (assertEqWord_complete env lhs3.1 rhs3.1 heq3) fun _ _ => ?_
    refine completeJudge.bind (assertEqWire_complete env lhs3.2 0 hlc3) fun _ _ => ?_
    refine completeJudge.bind (assertEqWire_complete env rhs3.2 0 hrc3) fun _ _ => ?_
    refine completeJudge.bind (assertLtQ_complete env yk3.1 hy3_lt) fun _ _ => ?_
    exact completeJudge.pure (xk2.1, yk3.1) ⟨hx3_lt, hy3_lt,
      montAdd_algebra hne hdx_fq hdy_fq (modSubQ_fq hx1 hx3_lt hdx3.2) hmul1 hx3_eq hy3_eq⟩

/-! ## 5. `montFinalize`: recover Edwards `(R.x, R.y)` from `edToMont (add R P4) = (u, v)` -/

def negX4Nat : ℕ := q - x4Nat

theorem negX4Nat_lt_q : negX4Nat < q := by norm_num [negX4Nat, x4Nat, Specs.BabyJubJub.q]
theorem v4Nat_lt_q : v4Nat < q := by norm_num [v4Nat, Specs.BabyJubJub.q]
theorem q_sub_one_lt_q : q - 1 < q := by norm_num [Specs.BabyJubJub.q]
theorem one_lt_q : 1 < q := by norm_num [Specs.BabyJubJub.q]

theorem negX4Nat_cast : (negX4Nat : Fq) = -x4 := by
  have hle : x4Nat ≤ q := by norm_num [x4Nat, Specs.BabyJubJub.q]
  have h : negX4Nat + x4Nat = q := Nat.sub_add_cancel hle
  have hcast := congrArg (Nat.cast : ℕ → Fq) h
  rw [Nat.cast_add, q_cast_zero] at hcast
  change (negX4Nat : Fq) = -(x4Nat : Fq)
  linear_combination hcast

def montFinalizeCostA : ℕ :=
  508 + 508 + 509 + assertMulModEqCostA + 253 +
  509 + assertMulModEqCostA + 253 +
  509 + assertMulModEqCostA + 253 +
  509 + assertMulModEqCostA + 253

def montFinalizeCostC : ℕ :=
  508 + 508 + 0 + assertMulModEqCostC + 254 +
  0 + assertMulModEqCostC + 254 +
  0 + assertMulModEqCostC + 254 +
  0 + assertMulModEqCostC + 254

def montFinalize (u v : Word 254) : Circuit K (Word 254 × Word 254) := do
  -- 1. uM1 = u - 1 mod q, uP1 = u + 1 mod q
  let uM1 ← modSubQ u (constWord 254 1)
  let uP1 ← modSubQ u (constWord 254 (q - 1))
  -- 2. numX = (-x4) * (u - 1) mod q
  let (numX, kNX) ← witnessPair509 (mulModQIR (constWord 254 negX4Nat) uM1)
  assertMulModEq (constWord 254 negX4Nat) uM1 numX kNX
  assertLtQ numX
  -- 3. xOut = numX / (u + 1) mod q
  let (xOut, kX) ← witnessPair509 (divModQIR numX uP1)
  assertMulModEq xOut uP1 numX kX
  assertLtQ xOut
  -- 4. numY = v4 * u mod q
  let (numY, kNY) ← witnessPair509 (mulModQIR (constWord 254 v4Nat) u)
  assertMulModEq (constWord 254 v4Nat) u numY kNY
  assertLtQ numY
  -- 5. yOut = numY / v mod q
  let (yOut, kY) ← witnessPair509 (divModQIR numY v)
  assertMulModEq yOut v numY kY
  assertLtQ yOut
  return (xOut, yOut)

theorem montFinalize_cost (u v : Word 254) :
    CostIs (montFinalize u v) ⟨montFinalizeCostA, montFinalizeCostC⟩ :=
  costIs_eq
    (CostIs.bind (modSubQ_cost u _) fun uM1 =>
     CostIs.bind (modSubQ_cost u _) fun uP1 =>
     CostIs.bind (witnessPair509_cost _) fun nx =>
     CostIs.bind (assertMulModEq_cost _ uM1 nx.1 nx.2) fun _ =>
     CostIs.bind (assertLtQ_cost nx.1) fun _ =>
     CostIs.bind (witnessPair509_cost _) fun xk =>
     CostIs.bind (assertMulModEq_cost xk.1 uP1 nx.1 xk.2) fun _ =>
     CostIs.bind (assertLtQ_cost xk.1) fun _ =>
     CostIs.bind (witnessPair509_cost _) fun ny =>
     CostIs.bind (assertMulModEq_cost _ u ny.1 ny.2) fun _ =>
     CostIs.bind (assertLtQ_cost ny.1) fun _ =>
     CostIs.bind (witnessPair509_cost _) fun yk =>
     CostIs.bind (assertMulModEq_cost yk.1 v ny.1 yk.2) fun _ =>
     CostIs.bind (assertLtQ_cost yk.1) fun _ =>
     CostIs.pure _)
    (by simp only [montFinalizeCostA, montFinalizeCostC, count_add_mk, count_add_zero]; congr 1 <;> omega)

theorem montFinalize_elab (u v : Word 254) :
    ElabSpec (montFinalize u v) montFinalizeCostA :=
  ElabSpec.eq
    (ElabSpec.bind (modSubQ_elab u _) fun uM1 =>
     ElabSpec.bind (modSubQ_elab u _) fun uP1 =>
     ElabSpec.bind (witnessPair509_elab _) fun nx =>
     ElabSpec.bind (assertMulModEq_elab _ uM1 nx.1 nx.2) fun _ =>
     ElabSpec.bind (assertLtQ_elab nx.1) fun _ =>
     ElabSpec.bind (witnessPair509_elab _) fun xk =>
     ElabSpec.bind (assertMulModEq_elab xk.1 uP1 nx.1 xk.2) fun _ =>
     ElabSpec.bind (assertLtQ_elab xk.1) fun _ =>
     ElabSpec.bind (witnessPair509_elab _) fun ny =>
     ElabSpec.bind (assertMulModEq_elab _ u ny.1 ny.2) fun _ =>
     ElabSpec.bind (assertLtQ_elab ny.1) fun _ =>
     ElabSpec.bind (witnessPair509_elab _) fun yk =>
     ElabSpec.bind (assertMulModEq_elab yk.1 v ny.1 yk.2) fun _ =>
     ElabSpec.bind (assertLtQ_elab yk.1) fun _ =>
     ElabSpec.pure _)
    (by simp only [montFinalizeCostA]; omega)

theorem montFinalize_checked {aff : Prop} (u v : Word 254)
    (hu : aff → GF2Core.AffineW u) (hv : aff → GF2Core.AffineW v) :
    Checked aff (montFinalize u v) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (modSubQ_checked u _ hu (fun _ => affine_constWord 254 _)) fun uM1 huM1 =>
  Checked.bind (modSubQ_checked u _ hu (fun _ => affine_constWord 254 _)) fun uP1 huP1 =>
  Checked.bind (witnessPair509_checked _ (isIR_mulModQIR _ uM1)) fun nx hnx =>
  Checked.bind (assertMulModEq_checked _ uM1 nx.1 nx.2
    (fun _ => affine_constWord 254 _) huM1 (fun h => (hnx h).1) (fun h => (hnx h).2)) fun _ _ =>
  Checked.bind (assertLtQ_checked nx.1 (fun h => (hnx h).1)) fun _ _ =>
  Checked.bind (witnessPair509_checked _ (isIR_divModQIR nx.1 uP1)) fun xk hxk =>
  Checked.bind (assertMulModEq_checked xk.1 uP1 nx.1 xk.2
    (fun h => (hxk h).1) huP1 (fun h => (hnx h).1) (fun h => (hxk h).2)) fun _ _ =>
  Checked.bind (assertLtQ_checked xk.1 (fun h => (hxk h).1)) fun _ _ =>
  Checked.bind (witnessPair509_checked _ (isIR_mulModQIR _ u)) fun ny hny =>
  Checked.bind (assertMulModEq_checked _ u ny.1 ny.2
    (fun _ => affine_constWord 254 _) hu (fun h => (hny h).1) (fun h => (hny h).2)) fun _ _ =>
  Checked.bind (assertLtQ_checked ny.1 (fun h => (hny h).1)) fun _ _ =>
  Checked.bind (witnessPair509_checked _ (isIR_divModQIR ny.1 v)) fun yk hyk =>
  Checked.bind (assertMulModEq_checked yk.1 v ny.1 yk.2
    (fun h => (hyk h).1) hv (fun h => (hny h).1) (fun h => (hyk h).2)) fun _ _ =>
  Checked.bind (assertLtQ_checked yk.1 (fun h => (hyk h).1)) fun _ _ =>
  Checked.pure (xk.1, yk.1) fun h => ⟨(hxk h).1, (hyk h).1⟩

theorem montFinalize_safe {m : ℕ} (u v : Word 254) (hu : ReadsW m u) (hv : ReadsW m v) :
    Safe m (montFinalize u v) (fun m' r => ReadsW m' r.1 ∧ ReadsW m' r.2) :=
  Safe.bind (modSubQ_safe u _ hu (reads_constWord m 254 _)) fun m1 hm1 uM1 huM1 =>
  Safe.bind (modSubQ_safe u _ (readsW_mono hu hm1) (reads_constWord m1 254 _)) fun m2 hm2 uP1 huP1 =>
  have h12 : m ≤ m2 := le_trans hm1 hm2
  Safe.bind (witnessPair509_safe _ fun k hk _ _ hag =>
    eval_mulModQIR_congr _ uM1
      (fun i hi => (reads_constWord m2 254 negX4Nat i hi).mono hk _ _ hag)
      (fun i hi => (huM1 i hi).mono (le_trans hm2 hk) _ _ hag)) fun m3 hm3 nx hnx =>
  Safe.bind (assertMulModEq_safe _ uM1 nx.1 nx.2 (reads_constWord m3 254 _)
    (readsW_mono huM1 (le_trans hm2 hm3)) hnx.1 hnx.2) fun _ hm4 _ _ =>
  Safe.bind (assertLtQ_safe nx.1 (readsW_mono hnx.1 hm4)) fun _ hm5 _ _ =>
  have h25 : m2 ≤ _ := le_trans hm3 (le_trans hm4 hm5)
  have h35 : m3 ≤ _ := le_trans hm4 hm5
  Safe.bind (witnessPair509_safe _ fun k hk _ _ hag =>
    eval_divModQIR_congr nx.1 uP1
      (fun i hi => (hnx.1 i hi).mono (le_trans h35 hk) _ _ hag)
      (fun i hi => (huP1 i hi).mono (le_trans h25 hk) _ _ hag)) fun _ hm6 xk hxk =>
  Safe.bind (assertMulModEq_safe xk.1 uP1 nx.1 xk.2 hxk.1
    (readsW_mono huP1 (le_trans h25 hm6)) (readsW_mono hnx.1 (le_trans h35 hm6)) hxk.2) fun _ hm7 _ _ =>
  Safe.bind (assertLtQ_safe xk.1 (readsW_mono hxk.1 hm7)) fun m8 hm8 _ _ =>
  have h18 : m ≤ m8 := le_trans h12 (le_trans h25 (le_trans hm6 (le_trans hm7 hm8)))
  Safe.bind (witnessPair509_safe _ fun k hk _ _ hag =>
    eval_mulModQIR_congr _ u
      (fun i hi => (reads_constWord m8 254 v4Nat i hi).mono hk _ _ hag)
      (fun i hi => (hu i hi).mono (le_trans h18 hk) _ _ hag)) fun m9 hm9 ny hny =>
  Safe.bind (assertMulModEq_safe _ u ny.1 ny.2 (reads_constWord m9 254 _)
    (readsW_mono hu (le_trans h18 hm9)) hny.1 hny.2) fun _ hm10 _ _ =>
  Safe.bind (assertLtQ_safe ny.1 (readsW_mono hny.1 hm10)) fun _ hm11 _ _ =>
  have h9_11 : m9 ≤ _ := le_trans hm10 hm11
  have h1_11 : m ≤ _ := le_trans h18 (le_trans hm9 h9_11)
  Safe.bind (witnessPair509_safe _ fun k hk _ _ hag =>
    eval_divModQIR_congr ny.1 v
      (fun i hi => (hny.1 i hi).mono (le_trans h9_11 hk) _ _ hag)
      (fun i hi => (hv i hi).mono (le_trans h1_11 hk) _ _ hag)) fun _ hm12 yk hyk =>
  Safe.bind (assertMulModEq_safe yk.1 v ny.1 yk.2 hyk.1
    (readsW_mono hv (le_trans h1_11 hm12)) (readsW_mono hny.1 (le_trans h9_11 hm12)) hyk.2) fun _ hm13 _ _ =>
  Safe.bind (assertLtQ_safe yk.1 (readsW_mono hyk.1 hm13)) fun _ hm14 _ _ =>
  Safe.pure (xk.1, yk.1) fun _ hm15 =>
    ⟨readsW_mono hxk.1 (le_trans hm7 (le_trans hm8 (le_trans hm9 (le_trans h9_11 (le_trans hm12 (le_trans hm13 (le_trans hm14 hm15))))))),
     readsW_mono hyk.1 (le_trans hm13 (le_trans hm14 hm15))⟩

private theorem constWord_val_lt (env : Environment K) {c : ℕ} (hc : c < q) :
    wordVal env (constWord 254 c) = c := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt (lt_trans hc q_lt_2_254)]

private theorem cast_q_sub_one : ((q - 1 : ℕ) : Fq) = -1 := by
  have h : (q - 1) + 1 = q := Nat.sub_add_cancel (by norm_num [Specs.BabyJubJub.q])
  have hc := congrArg (Nat.cast : ℕ → Fq) h
  rw [Nat.cast_add, Nat.cast_one, q_cast_zero] at hc
  linear_combination hc

theorem montFinalize_sound (env : Environment K) (u v : Word 254) (R : Point)
    (hR : InSubgroupG R)
    (hu : wordVal env u < q) (hv : wordVal env v < q)
    (hM : (⟨(wordVal env u : Fq), (wordVal env v : Fq)⟩ : MontPoint) = edToMont (Specs.BabyJubJub.add R P4)) :
    soundJudge env (montFinalize u v) (fun r =>
      wordVal env r.1 = R.x.val ∧ wordVal env r.2 = R.y.val) :=
  soundJudge.bind (modSubQ_sound env u (constWord 254 1) hu (by rw [constWord_val_lt env one_lt_q]; exact one_lt_q)) fun uM1 huM1 =>
  soundJudge.bind (modSubQ_sound env u (constWord 254 (q - 1)) hu (by rw [constWord_val_lt env q_sub_one_lt_q]; exact q_sub_one_lt_q)) fun uP1 huP1 =>
  soundJudge.bind (witnessPair509_sound env _) fun nx _ =>
  soundJudge.bind (assertMulModEq_sound env _ uM1 nx.1 nx.2) fun _ hnxEq =>
  soundJudge.bind (assertLtQ_sound env nx.1) fun _ _ =>
  soundJudge.bind (witnessPair509_sound env _) fun xk _ =>
  soundJudge.bind (assertMulModEq_sound env xk.1 uP1 nx.1 xk.2) fun _ hxEq =>
  soundJudge.bind (assertLtQ_sound env xk.1) fun _ hxLt =>
  soundJudge.bind (witnessPair509_sound env _) fun ny _ =>
  soundJudge.bind (assertMulModEq_sound env _ u ny.1 ny.2) fun _ hnyEq =>
  soundJudge.bind (assertLtQ_sound env ny.1) fun _ _ =>
  soundJudge.bind (witnessPair509_sound env _) fun yk _ =>
  soundJudge.bind (assertMulModEq_sound env yk.1 v ny.1 yk.2) fun _ hyEq =>
  soundJudge.bind (assertLtQ_sound env yk.1) fun _ hyLt =>
  soundJudge.pure (xk.1, yk.1) (by
    have hfin := final_ed_coords hR
    dsimp only at hfin
    have hMu : (edToMont (Specs.BabyJubJub.add R P4)).u = (wordVal env u : Fq) :=
      (congrArg MontPoint.u hM).symm
    have hMv : (edToMont (Specs.BabyJubJub.add R P4)).v = (wordVal env v : Fq) :=
      (congrArg MontPoint.v hM).symm
    rw [hMu, hMv] at hfin
    obtain ⟨hu1_ne, hv_ne, hRx, hRy⟩ := hfin
    have huM1_fq : (wordVal env uM1 : Fq) = (wordVal env u : Fq) - 1 := by
      have h1 := modSubQ_fq hu (by rw [constWord_val_lt env one_lt_q]; exact one_lt_q) huM1.2
      rw [constWord_val_lt env one_lt_q, Nat.cast_one] at h1; exact h1
    have huP1_fq : (wordVal env uP1 : Fq) = (wordVal env u : Fq) + 1 := by
      have h1 := modSubQ_fq hu (by rw [constWord_val_lt env q_sub_one_lt_q]; exact q_sub_one_lt_q) huP1.2
      rw [constWord_val_lt env q_sub_one_lt_q, cast_q_sub_one] at h1; linear_combination h1
    have hnx_fq : (wordVal env nx.1 : Fq) = (-x4) * ((wordVal env u : Fq) - 1) := by
      have h1 := zmod_eq_of_nat_mul_eq hnxEq
      rw [constWord_val_lt env negX4Nat_lt_q, negX4Nat_cast, huM1_fq] at h1
      exact h1.symm
    have hx_fq : (wordVal env xk.1 : Fq) = R.x := by
      have h1 := zmod_eq_of_nat_mul_eq hxEq
      rw [huP1_fq, hnx_fq, ← hRx] at h1
      exact mul_right_cancel₀ hu1_ne h1
    have hny_fq : (wordVal env ny.1 : Fq) = v4 * (wordVal env u : Fq) := by
      have h1 := zmod_eq_of_nat_mul_eq hnyEq
      rw [constWord_val_lt env v4Nat_lt_q] at h1
      exact h1.symm
    have hy_fq : (wordVal env yk.1 : Fq) = R.y := by
      have h1 := zmod_eq_of_nat_mul_eq hyEq
      rw [hny_fq, ← hRy] at h1
      exact mul_right_cancel₀ hv_ne h1
    exact ⟨by rw [← hx_fq, ZMod.val_natCast, Nat.mod_eq_of_lt hxLt],
           by rw [← hy_fq, ZMod.val_natCast, Nat.mod_eq_of_lt hyLt]⟩)

private theorem mulModQRaw_spec' {a b : ℕ} (ha : a < q) (hb : b < q) :
    (mulModQRaw a b).1 < q ∧ (mulModQRaw a b).2 < 2 ^ 255 ∧
      a * b = (mulModQRaw a b).2 * q + (mulModQRaw a b).1 := by
  have h := mulModQRaw_spec ha hb
  rcases hpair : mulModQRaw a b with ⟨v1, v2⟩
  rw [hpair] at h
  exact h

private theorem eval_mulModQIR_raw (a b : Word 254) (env : ProverEnvironment K) :
    (mulModQIR a b).eval env =
      pairBitsVec (mulModQRaw (wordVal env.toEnvironment a) (wordVal env.toEnvironment b)).1
                  (mulModQRaw (wordVal env.toEnvironment a) (wordVal env.toEnvironment b)).2 := by
  rw [eval_mulModQIR]
  simp only [mulModQValue, mulModQRaw]

theorem montFinalize_complete (env : ProverEnvironment K) (u v : Word 254) (R : Point)
    (hR : InSubgroupG R)
    (hu : wordVal env.toEnvironment u < q) (hv : wordVal env.toEnvironment v < q)
    (hM : (⟨(wordVal env.toEnvironment u : Fq), (wordVal env.toEnvironment v : Fq)⟩ : MontPoint) =
          edToMont (Specs.BabyJubJub.add R P4)) :
    completeJudge env (montFinalize u v) (fun _ => True) := by
  have hfin := final_ed_coords hR
  dsimp only at hfin
  have hMu : (edToMont (Specs.BabyJubJub.add R P4)).u = (wordVal env.toEnvironment u : Fq) :=
    (congrArg MontPoint.u hM).symm
  have hMv : (edToMont (Specs.BabyJubJub.add R P4)).v = (wordVal env.toEnvironment v : Fq) :=
    (congrArg MontPoint.v hM).symm
  rw [hMu, hMv] at hfin
  obtain ⟨hu1_ne, hv_ne, _, _⟩ := hfin
  refine completeJudge.bind (modSubQ_complete env u (constWord 254 1) hu
    (by rw [constWord_val_lt env.toEnvironment one_lt_q]; exact one_lt_q)) fun uM1 huM1 => ?_
  refine completeJudge.bind (modSubQ_complete env u (constWord 254 (q - 1)) hu
    (by rw [constWord_val_lt env.toEnvironment q_sub_one_lt_q]; exact q_sub_one_lt_q)) fun uP1 huP1 => ?_
  have hnegX4_lt : wordVal env.toEnvironment (constWord 254 negX4Nat) < q := by
    rw [constWord_val_lt env.toEnvironment negX4Nat_lt_q]; exact negX4Nat_lt_q
  have hnx_spec := mulModQRaw_spec' hnegX4_lt huM1.1
  refine completeJudge.bind (witnessPair509_complete env (mulModQIR (constWord 254 negX4Nat) uM1)
    (lt_trans hnx_spec.1 q_lt_2_254) hnx_spec.2.1 (eval_mulModQIR_raw (constWord 254 negX4Nat) uM1 env)) fun nx hnx => ?_
  have hnx_lt : wordVal env.toEnvironment nx.1 < q := by rw [hnx.1]; exact hnx_spec.1
  refine completeJudge.bind (assertMulModEq_complete env _ uM1 nx.1 nx.2 (by rw [hnx.1, hnx.2]; exact hnx_spec.2.2)) fun _ _ => ?_
  refine completeJudge.bind (assertLtQ_complete env nx.1 hnx_lt) fun _ _ => ?_
  have huP1_fq : (wordVal env.toEnvironment uP1 : Fq) = (wordVal env.toEnvironment u : Fq) + 1 := by
    have h1 := modSubQ_fq hu (by rw [constWord_val_lt env.toEnvironment q_sub_one_lt_q]; exact q_sub_one_lt_q) huP1.2
    rw [constWord_val_lt env.toEnvironment q_sub_one_lt_q, cast_q_sub_one] at h1; linear_combination h1
  have huP1_ne : wordVal env.toEnvironment uP1 ≠ 0 := by
    intro h0
    have hfq : (wordVal env.toEnvironment uP1 : Fq) = 0 := by rw [h0]; rfl
    rw [huP1_fq] at hfq
    exact hu1_ne hfq
  have hx_spec := divModQRaw_spec' hnx_lt huP1.1 huP1_ne
  refine completeJudge.bind (witnessPair509_complete env (divModQIR nx.1 uP1)
    (lt_trans hx_spec.1 q_lt_2_254) hx_spec.2.1 (eval_divModQIR nx.1 uP1 env)) fun xk hxk => ?_
  have hx_lt : wordVal env.toEnvironment xk.1 < q := by rw [hxk.1]; exact hx_spec.1
  refine completeJudge.bind (assertMulModEq_complete env xk.1 uP1 nx.1 xk.2 (by rw [hxk.1, hxk.2]; exact hx_spec.2.2)) fun _ _ => ?_
  refine completeJudge.bind (assertLtQ_complete env xk.1 hx_lt) fun _ _ => ?_
  have hv4_lt : wordVal env.toEnvironment (constWord 254 v4Nat) < q := by
    rw [constWord_val_lt env.toEnvironment v4Nat_lt_q]; exact v4Nat_lt_q
  have hny_spec := mulModQRaw_spec' hv4_lt hu
  refine completeJudge.bind (witnessPair509_complete env (mulModQIR (constWord 254 v4Nat) u)
    (lt_trans hny_spec.1 q_lt_2_254) hny_spec.2.1 (eval_mulModQIR_raw (constWord 254 v4Nat) u env)) fun ny hny => ?_
  have hny_lt : wordVal env.toEnvironment ny.1 < q := by rw [hny.1]; exact hny_spec.1
  refine completeJudge.bind (assertMulModEq_complete env _ u ny.1 ny.2 (by rw [hny.1, hny.2]; exact hny_spec.2.2)) fun _ _ => ?_
  refine completeJudge.bind (assertLtQ_complete env ny.1 hny_lt) fun _ _ => ?_
  have hv_ne_nat : wordVal env.toEnvironment v ≠ 0 := by
    intro h0; apply hv_ne; rw [h0]; rfl
  have hy_spec := divModQRaw_spec' hny_lt hv hv_ne_nat
  refine completeJudge.bind (witnessPair509_complete env (divModQIR ny.1 v)
    (lt_trans hy_spec.1 q_lt_2_254) hy_spec.2.1 (eval_divModQIR ny.1 v env)) fun yk hyk => ?_
  have hy_lt : wordVal env.toEnvironment yk.1 < q := by rw [hyk.1]; exact hy_spec.1
  refine completeJudge.bind (assertMulModEq_complete env yk.1 v ny.1 yk.2 (by rw [hyk.1, hyk.2]; exact hy_spec.2.2)) fun _ _ => ?_
  refine completeJudge.bind (assertLtQ_complete env yk.1 hy_lt) fun _ _ => ?_
  exact completeJudge.pure (xk.1, yk.1) trivial

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont
