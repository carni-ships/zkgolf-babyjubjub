import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Solution.BabyJubJubScalarMulGF2.NarrowRecombine126Trunc
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncMultiplier
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncNonZero
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncTopArith
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ReverseTargets


section






namespace OptOrderWindow7BTruncRelation3
open OptOrderWindow7BTrunc
open OptTightRecombine126
open Solution.BabyJubJubScalarMulGF2.Short
open Solution.BabyJubJubScalarMulGF2

set_option maxRecDepth 32768
set_option exponentiation.threshold 512
set_option maxHeartbeats 2000000
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.MontCurve

/-- A word whose every bit is the same wire. Pure wiring, no gates. -/
def repWire : (n : ℕ) → Wire → Word n
  | 0, _ => #v[]
  | m + 1, x => (repWire m x).push x

theorem wordVal_repWire (env : Environment K) : (n : ℕ) → (x : Wire) →
    wordVal env (repWire n x) = (x.eval env).val * (2^n - 1)
  | 0, x => by simp [repWire, wordVal_zero_n]
  | m + 1, x => by
      rw [repWire, wordVal_push, wordVal_repWire env m x]
      have hp : 2^(m+1) = 2^m + 2^m := by rw [pow_succ']; ring
      have h1 : 1 ≤ 2^m := Nat.one_le_two_pow
      have h2 : 2^m - 1 + 2^m = 2^(m+1) - 1 := by rw [hp]; omega
      calc (x.eval env).val * (2^m - 1) + 2^m * (x.eval env).val
          = (x.eval env).val * (2^m - 1) + (x.eval env).val * 2^m := by ring
        _ = (x.eval env).val * ((2^m - 1) + 2^m) := by rw [← Nat.mul_add]
        _ = (x.eval env).val * (2^(m+1) - 1) := by rw [h2]

private theorem affine_repWire {n : ℕ} {x : Wire} (hx : Affine x) :
    GF2Core.AffineW (repWire n x) := by
  induction n with
  | zero => intro i hi; omega
  | succ m ih =>
      intro i hi
      rw [repWire]
      by_cases h : i < m
      · rw [Vector.getElem_push_lt h]; exact ih i h
      · have heq : i = m := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact hx

private theorem affine_append {m n : ℕ} {a : Word m} {b : Word n}
    (ha : GF2Core.AffineW a) (hb : GF2Core.AffineW b) : GF2Core.AffineW (a ++ b) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_append_left h]; exact ha i h
  · rw [Vector.getElem_append_right hi (by omega)]; exact hb (i - m) (by omega)

private theorem affine_push {m : ℕ} {w : Word m} {x : Wire}
    (hw : GF2Core.AffineW w) (hx : Affine x) : GF2Core.AffineW (w.push x) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_push_lt h]; exact hw i h
  · have heq : i = m := by omega
    subst heq; rw [Vector.getElem_push_eq]; exact hx

private theorem affine_pop {m : ℕ} {w : Word (m + 1)}
    (hw : GF2Core.AffineW w) : GF2Core.AffineW w.pop :=
  fun i hi => by simpa [Vector.getElem_pop] using hw i (Nat.lt_succ_of_lt hi)

private theorem readsW_pop {m k : ℕ} {w : Word (m + 1)}
    (hw : ReadsW k w) : ReadsW k w.pop :=
  fun i hi => by simpa [Vector.getElem_pop] using hw i (Nat.lt_succ_of_lt hi)

private theorem bit_add_one_val (env : Environment K) (x : Wire) :
    ((1 + x).eval env).val = 1 - (x.eval env).val := by
  simpa only [Expression.eval] using f2_not_val (x.eval env)

/-- The scalar `k` is already divided by eight. -/
def checkRelation (k : Word 254) (n d : Word 126) (c : Word 127) (s : Wire) : Circuit K Unit := do
  assertNonZeroWord d
  let kd ← mul256x126NarrowTrunc (zextWord k 2) d
  let oc ← window7bTruncOrderMul c
  let ns ← maskWord s n
  let r ← subWord n (shlWord 1 ns).pop
  let r2 ← subWord kd.pop oc.pop
  let hR : Wire := (1 : Wire) + r.2 + (shlWord 1 ns)[126]
  let hL : Wire := (1 : Wire) + r2.2 + oc[377]
  let lhs : Word 378 := r2.1.push hL
  let rhs : Word 378 := r.1 ++ repWire 252 hR
  assertEqWord lhs rhs

def checkRelationCostA : ℕ := 124 + mul256x126NarrowTruncCost + 5398 + 126 + 126 + 377
def checkRelationCostC : ℕ := checkRelationCostA + 1 + 378

theorem checkRelation_cost (k : Word 254) (n d : Word 126) (c : Word 127) (s : Wire) :
    CostIs (checkRelation k n d c s) ⟨checkRelationCostA, checkRelationCostC⟩ :=
  costIs_eq
    (CostIs.bind (assertNonZeroWord_cost d) fun _ =>
     CostIs.bind (mul256x126NarrowTrunc_cost (zextWord k 2) d) fun kd =>
     CostIs.bind (window7bTruncOrderMul_cost c) fun oc =>
     CostIs.bind (maskWord_cost s n) fun ns =>
     CostIs.bind (subWord_cost n (shlWord 1 ns).pop) fun r =>
     CostIs.bind (subWord_cost kd.pop oc.pop) fun r2 =>
     assertEqWord_cost (r2.1.push ((1 : Wire) + r2.2 + oc[377]))
       (r.1 ++ repWire 252 ((1 : Wire) + r.2 + (shlWord 1 ns)[126])))
    (by simp only [checkRelationCostA, checkRelationCostC, mul256x126NarrowTruncCost, count_add_mk])

theorem checkRelation_elab (k : Word 254) (n d : Word 126) (c : Word 127) (s : Wire) :
    ElabSpec (checkRelation k n d c s) checkRelationCostA :=
  ElabSpec.eq
    (ElabSpec.bind (assertNonZeroWord_elab d) fun _ =>
     ElabSpec.bind (mul256x126NarrowTrunc_elab (zextWord k 2) d) fun kd =>
     ElabSpec.bind (window7bTruncOrderMul_elab c) fun oc =>
     ElabSpec.bind (maskWord_elab s n) fun ns =>
     ElabSpec.bind (subWord_elab n (shlWord 1 ns).pop) fun r =>
     ElabSpec.bind (subWord_elab kd.pop oc.pop) fun r2 =>
     assertEqWord_elab (r2.1.push ((1 : Wire) + r2.2 + oc[377]))
       (r.1 ++ repWire 252 ((1 : Wire) + r.2 + (shlWord 1 ns)[126])))
    (by simp only [checkRelationCostA, mul256x126NarrowTruncCost])

theorem checkRelation_checked {aff : Prop} (k : Word 254) (n d : Word 126) (c : Word 127) (s : Wire)
    (hk : aff → GF2Core.AffineW k) (hn : aff → GF2Core.AffineW n) (hd : aff → GF2Core.AffineW d)
    (hc : aff → GF2Core.AffineW c) (hs : aff → Affine s) :
    Checked aff (checkRelation k n d c s) (fun _ => True) :=
  Checked.bind (assertNonZeroWord_checked d hd) fun _ _ =>
  Checked.bind (mul256x126NarrowTrunc_checked (zextWord k 2) d (fun h => affine_zextWord (hk h) 2) hd) fun kd hkd =>
  Checked.bind (window7bTruncOrderMul_checked c hc) fun oc hoc =>
  Checked.bind (maskWord_checked s n hs hn) fun ns hns =>
  Checked.bind (subWord_checked n (shlWord 1 ns).pop hn
    (fun h => affine_pop (affine_shlWord 1 (hns h)))) fun r hr =>
  Checked.bind (subWord_checked kd.pop oc.pop
    (fun h => affine_pop (hkd h)) (fun h => affine_pop (hoc h))) fun r2 hr2 =>
  assertEqWord_checked (r2.1.push ((1 : Wire) + r2.2 + oc[377]))
    (r.1 ++ repWire 252 ((1 : Wire) + r.2 + (shlWord 1 ns)[126]))
    (fun h => affine_push (hr2 h).1
      (affine_add (affine_add (affine_const 1) (hr2 h).2) ((hoc h) 377 (by omega))))
    (fun h => affine_append (hr h).1
      (affine_repWire (affine_add (affine_add (affine_const 1) (hr h).2)
        ((affine_shlWord 1 (hns h)) 126 (by omega)))))

theorem checkRelation_safe {m : ℕ} (k : Word 254) (n d : Word 126) (c : Word 127) (s : Wire)
    (hk : ReadsW m k) (hn : ReadsW m n) (hd : ReadsW m d) (hc : ReadsW m c) (hs : Reads m s) :
    Safe m (checkRelation k n d c s) (fun _ _ => True) := by
  apply Safe.bind (assertNonZeroWord_safe d hd); intro m1 hm1 _ _
  apply Safe.bind (mul256x126NarrowTrunc_safe (zextWord k 2) d
    (reads_zextWord (readsW_mono hk hm1) 2) (readsW_mono hd hm1)); intro m2 hm2 kd hkd
  apply Safe.bind (window7bTruncOrderMul_safe c (readsW_mono hc (le_trans hm1 hm2))); intro m3 hm3 oc hoc
  apply Safe.bind (maskWord_safe s n (hs.mono (le_trans hm1 (le_trans hm2 hm3)))
    (readsW_mono hn (le_trans hm1 (le_trans hm2 hm3)))); intro m4 hm4 ns hns
  apply Safe.bind (subWord_safe n (shlWord 1 ns).pop
    (readsW_mono hn (le_trans hm1 (le_trans hm2 (le_trans hm3 hm4))))
    (readsW_pop (reads_shlWord 1 hns))); intro m5 hm5 r hr
  apply Safe.bind (subWord_safe kd.pop oc.pop
    (readsW_pop (readsW_mono hkd (le_trans hm3 (le_trans hm4 hm5))))
    (readsW_pop (readsW_mono hoc (le_trans hm4 hm5)))); intro m6 hm6 r2 hr2
  exact assertEqWord_safe m6 _ _

/-- Natural number interpretation of the signed scalar certificate. -/
def CheckedRelationLocal (env : Environment K) (k : Word 254) (n d : Word 126) (c : Word 127) (s : Wire) : Prop :=
  0 < wordVal env d ∧
  wordVal env k * wordVal env d + (s.eval env).val * wordVal env n =
    l_order * wordVal env c + ((1+s).eval env).val * wordVal env n

end OptOrderWindow7BTruncRelation3

end

section


namespace OptOrderWindow7BTruncRelation3
open OptOrderWindow7BTrunc
open Solution.BabyJubJubScalarMulGF2.Short
open Solution.BabyJubJubScalarMulGF2

set_option maxRecDepth 32768
set_option exponentiation.threshold 512
set_option maxHeartbeats 2000000
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.MontCurve

theorem eq_of_mod_eq {M X Y a h : ℕ} (hX : X < M) (hY : Y < M)
    (ha : a < 2) (hh : h < 2) (heq : X + M * a = Y + M * h) : X = Y := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hh' : h = 0 ∨ h = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hh' with rfl | rfl <;> omega

theorem product_lt_377 (a b : ℕ) (ha : a < 2^251) (hb : b < 2^126) :
    a * b < 2^377 := by
  have hp : a * b ≤ (2^251 - 1) * (2^126 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  norm_num at hp ⊢
  omega

theorem order_prod_bound (C : ℕ) (hC : C < 2^127) :
    l_order * C ≤ (2^251 - 1) * (2^127 - 1) := by
  have hl : l_order ≤ 2^251 - 1 := by decide
  exact Nat.mul_le_mul hl (by omega)

theorem kd_add_ns_lt (K D S N : ℕ) (hK : K < 2^251) (hD : D < 2^126)
    (hS : S < 2) (hN : N < 2^126) :
    K * D + 2 * (S * N) < 2^378 := by
  have hkd : K * D < 2^377 := product_lt_377 K D hK hD
  have hSN : S * N ≤ 2^126 - 1 := by
    have hS1 : S ≤ 1 := by omega
    calc S * N ≤ 1 * N := Nat.mul_le_mul_right N hS1
      _ = N := one_mul N
      _ ≤ 2^126 - 1 := by omega
  omega

theorem n_add_oc_lt (N C : ℕ) (hN : N < 2^126) (hC : C < 2^127) :
    N + l_order * C < 2^378 := by
  have hoc := order_prod_bound C hC
  norm_num at hoc ⊢
  omega

theorem arith_sound
    (K D N C S kd oc ns tlo coutR lhs coutL R : ℕ)
    (hK : K < 2^251) (hD : D < 2^126) (hS : S < 2) (hN : N < 2^126) (hC : C < 2^127)
    (hcoutR : coutR < 2) (hcoutL : coutL < 2)
    (hkd : kd = K * D) (hoc : oc = l_order * C) (hns : ns = S * N)
    (hr : N + 2^127 = tlo + 2 * ns + 2^127 * coutR)
    (hR : R = tlo + 2^127 * ((1 - coutR) * (2^251 - 1)))
    (hr2 : kd + 2^378 = lhs + oc + 2^378 * coutL)
    (heq : lhs = R) :
    K * D + S * N = l_order * C + (1 - S) * N := by
  subst hns
  have hr1 : tlo + 2 * (S * N) = N + 2^127 * (1 - coutR) := by omega
  have hRh : R + 2 * (S * N) = N + 2^378 * (1 - coutR) := by
    have hcalc : tlo + 2^127 * ((1 - coutR) * (2^251 - 1)) + 2 * (S * N)
        = (tlo + 2 * (S * N)) + 2^127 * ((1 - coutR) * (2^251 - 1)) := by ring
    rw [hR, hcalc, hr1]
    have hfac : 2^127 * (1 - coutR) + 2^127 * ((1 - coutR) * (2^251 - 1))
        = 2^378 * (1 - coutR) := by
      have h2 : 1 + (2^251 - 1) = 2^251 := by norm_num
      have h3 : (1 - coutR) + (1 - coutR) * (2^251 - 1) = (1 - coutR) * 2^251 := by
        calc (1 - coutR) + (1 - coutR) * (2^251 - 1)
            = (1 - coutR) * 1 + (1 - coutR) * (2^251 - 1) := by rw [Nat.mul_one]
          _ = (1 - coutR) * (1 + (2^251 - 1)) := by rw [Nat.mul_add]
          _ = (1 - coutR) * 2^251 := by rw [h2]
      calc 2^127 * (1 - coutR) + 2^127 * ((1 - coutR) * (2^251 - 1))
          = 2^127 * ((1 - coutR) + (1 - coutR) * (2^251 - 1)) := by rw [Nat.mul_add]
        _ = 2^127 * ((1 - coutR) * 2^251) := by rw [h3]
        _ = 2^378 * (1 - coutR) := by
            have hp : 2^378 = 2^127 * 2^251 := by norm_num
            rw [hp]; ring
    rw [Nat.add_assoc, hfac]
  have hr2' : lhs + oc = kd + 2^378 * (1 - coutL) := by omega
  have hr2R : R + oc = kd + 2^378 * (1 - coutL) := by rw [← heq]; exact hr2'
  have hX : kd + 2 * (S * N) < 2^378 := by
    rw [hkd]; exact kd_add_ns_lt _ _ _ _ hK hD hS hN
  have hY : N + oc < 2^378 := by
    rw [hoc]; exact n_add_oc_lt _ _ hN hC
  have hmod : (kd + 2 * (S * N)) + 2^378 * (1 - coutL) =
      (N + oc) + 2^378 * (1 - coutR) := by
    omega
  have hXY : kd + 2 * (S * N) = N + oc :=
    eq_of_mod_eq hX hY (by omega) (by omega) hmod
  rw [hkd, hoc] at hXY
  rcases (by omega : S = 0 ∨ S = 1) with h | h <;> simp [h] at hXY ⊢ <;> omega

theorem arith_complete
    (K D N C S kd oc ns tlo coutR lhs coutL R : ℕ)
    (hK : K < 2^251) (hD : D < 2^126) (hS : S < 2) (hN : N < 2^126) (hC : C < 2^127)
    (hcoutR : coutR < 2) (hcoutL : coutL < 2)
    (hkd : kd = K * D) (hoc : oc = l_order * C) (hns : ns = S * N)
    (hrel : K * D + S * N = l_order * C + (1 - S) * N)
    (hL : lhs < 2^378) (hRlt : R < 2^378)
    (hr : N + 2^127 = tlo + 2 * ns + 2^127 * coutR)
    (hR : R = tlo + 2^127 * ((1 - coutR) * (2^251 - 1)))
    (hr2 : kd + 2^378 = lhs + oc + 2^378 * coutL) :
    lhs = R := by
  subst hns
  have hr1 : tlo + 2 * (S * N) = N + 2^127 * (1 - coutR) := by omega
  have hRh : R + 2 * (S * N) = N + 2^378 * (1 - coutR) := by
    have hcalc : tlo + 2^127 * ((1 - coutR) * (2^251 - 1)) + 2 * (S * N)
        = (tlo + 2 * (S * N)) + 2^127 * ((1 - coutR) * (2^251 - 1)) := by ring
    rw [hR, hcalc, hr1]
    have hfac : 2^127 * (1 - coutR) + 2^127 * ((1 - coutR) * (2^251 - 1))
        = 2^378 * (1 - coutR) := by
      have h2 : 1 + (2^251 - 1) = 2^251 := by norm_num
      have h3 : (1 - coutR) + (1 - coutR) * (2^251 - 1) = (1 - coutR) * 2^251 := by
        calc (1 - coutR) + (1 - coutR) * (2^251 - 1)
            = (1 - coutR) * 1 + (1 - coutR) * (2^251 - 1) := by rw [Nat.mul_one]
          _ = (1 - coutR) * (1 + (2^251 - 1)) := by rw [Nat.mul_add]
          _ = (1 - coutR) * 2^251 := by rw [h2]
      calc 2^127 * (1 - coutR) + 2^127 * ((1 - coutR) * (2^251 - 1))
          = 2^127 * ((1 - coutR) + (1 - coutR) * (2^251 - 1)) := by rw [Nat.mul_add]
        _ = 2^127 * ((1 - coutR) * 2^251) := by rw [h3]
        _ = 2^378 * (1 - coutR) := by
            have hp : 2^378 = 2^127 * 2^251 := by norm_num
            rw [hp]; ring
    rw [Nat.add_assoc, hfac]
  have hr2' : lhs + oc = kd + 2^378 * (1 - coutL) := by omega
  have hKrel : kd + 2 * (S * N) = N + oc := by
    rw [hkd, hoc]
    rcases (by omega : S = 0 ∨ S = 1) with h | h <;> simp [h] at hrel ⊢ <;> omega
  have hmod : lhs + 2^378 * (1 - coutR) = R + 2^378 * (1 - coutL) := by
    have hA : lhs + oc + 2 * (S * N) = N + oc + 2^378 * (1 - coutL) := by
      have := hr2'; omega
    have hB : R + oc + 2 * (S * N) = N + oc + 2^378 * (1 - coutR) := by
      have := hRh; omega
    omega
  exact eq_of_mod_eq hL hRlt (by omega) (by omega) hmod

/-- When the top bit of `shlWord 1 ns` is set, the low 126-bit subtraction
`n - (shlWord 1 ns).pop` must produce carry one. -/
theorem rhs_top_reach (env : Environment K) (n ns : Word 126) (s : Wire)
    (r : Word 126 × Wire)
    (hns : wordVal env ns = (s.eval env).val * wordVal env n)
    (hr : wordVal env n + 2^126 =
      wordVal env r.1 + wordVal env ((shlWord 1 ns : Word 127)).pop + 2^126 * (r.2.eval env).val)
    (hb : (((shlWord 1 ns : Word 127))[126].eval env).val = 1) :
    (r.2.eval env).val = 1 := by
  have hbs : wordVal env (shlWord 1 ns : Word 127) =
      wordVal env ((shlWord 1 ns : Word 127)).pop +
        2^126 * (((shlWord 1 ns : Word 127)[126]).eval env).val := by
    rw [wordVal_pop]
  have hbsval : wordVal env (shlWord 1 ns : Word 127) = 2 * wordVal env ns := by
    rw [wordVal_shlWord]; omega
  have hSlt := f2_val_lt (s.eval env)
  have hNlt := wordVal_lt env n
  have hbl := wordVal_lt env ((shlWord 1 ns : Word 127)).pop
  have hdlt := wordVal_lt env r.1
  have hc := f2_val_lt (r.2.eval env)
  have hns_ge : 2^125 ≤ wordVal env ns := by omega
  have hS1 : (s.eval env).val = 1 := by
    rcases (by omega : (s.eval env).val = 0 ∨ (s.eval env).val = 1) with h0 | h1
    · rw [h0] at hns; simp at hns; omega
    · exact h1
  have hnsN : wordVal env ns = wordVal env n := by rw [hns, hS1]; simp
  have hB : wordVal env ((shlWord 1 ns : Word 127)).pop + 2^126 = 2 * wordVal env n := by omega
  rcases (by omega : (r.2.eval env).val = 0 ∨ (r.2.eval env).val = 1) with h0 | h1
  · exfalso
    have : wordVal env r.1 = 2^127 - wordVal env n := by omega
    omega
  · exact h1

end OptOrderWindow7BTruncRelation3

end
