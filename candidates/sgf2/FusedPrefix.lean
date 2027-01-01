import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.HonestGenerator
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring


section


namespace Solution.BabyJubJubScalarMulGF2.FusedPrefix
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open GF2Core GF2Witgen GF2WitgenRns WitgenNat WitgenBigNat MontIR
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def y3 (m xp xd yp : Word 254) : M K (List (U64Expr K) × List (U64Expr K)) := do
  let mxP ← mulP (wordDigits m) (wordDigits xp)
  let left ← addP mxP (constDigits y3Bias 16) (uc 0)
  let mxD ← mulP (wordDigits m) (wordDigits xd)
  let right ← addP mxD (wordDigits yp) (uc 0)
  let diff ← subP left right (uc 0)
  divmodP qDigits diff.1 16 9 512

def y3Value (m xp xd yp : Word 254) (env : ProverEnvironment K) : List ℕ × List ℕ :=
  let mD := ofNat (wordVal env.toEnvironment m) 8
  let xpD := ofNat (wordVal env.toEnvironment xp) 8
  let xdD := ofNat (wordVal env.toEnvironment xd) 8
  let ypD := ofNat (wordVal env.toEnvironment yp) 8
  let left := addc (WitgenNat.mul mD xpD) (ofNat y3Bias 16) 0
  let right := addc (WitgenNat.mul mD xdD) ypD 0
  divmod (ofNat q 8) (subb left right 0) 16 9 512

theorem computes_y3 (S : Array (Step K)) (m xp xd yp : Word 254) :
    ComputesPair S (y3 m xp xd yp) (y3Value m xp xd yp) := by
  unfold y3
  have hm := evalsBig_wordDigits (S := S) m
  have hxp := evalsBig_wordDigits (S := S) xp
  have hxd := evalsBig_wordDigits (S := S) xd
  have hyp := evalsBig_wordDigits (S := S) yp
  refine Computes.bind (computesBig_mulP _ _ hm hxp) fun S1 mxp hS1 hmxp => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hmxp
    (evalsBig_constDigits y3Bias 16) (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos))
    fun S2 left hS2 hleft => ?_
  refine Computes.bind (computesBig_mulP _ _ (hm.mono (hS1.trans hS2)) (hxd.mono (hS1.trans hS2)))
    fun S3 mxd hS3 hmxd => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hmxd
    (hyp.mono (hS1.trans (hS2.trans hS3))) (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos))
    fun S4 right hS4 hright => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hleft.mono (hS3.trans hS4)) hright (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S5 diff hS5 hdiff => ?_
  exact computesPair_divmodP qDigits diff.1 16 9 512 (evalsBig_constDigits q 8) hdiff.1

end Solution.BabyJubJubScalarMulGF2.FusedPrefix

end

section


namespace Solution.BabyJubJubScalarMulGF2.FusedSlopePrefix
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open GF2Core GF2Witgen GF2WitgenRns WitgenNat WitgenBigNat MontIR MontFermat
open Montgomery.Native64x8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem lval_lt_pow_base : ∀ {xs : List ℕ}, Bounded xs → lval xs < base ^ xs.length
  | [], _ => by simp [lval]
  | d :: ds, h => by
    have hd : d < base := h d List.mem_cons_self
    have hds : Bounded ds := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ih := lval_lt_pow_base hds
    simp only [lval, List.length_cons, pow_succ']
    have h1 : d + base * lval ds < base + base * lval ds := Nat.add_lt_add_right hd _
    have h2 : base + base * lval ds = base * (lval ds + 1) := by ring
    have h3 : base * (lval ds + 1) ≤ base * base ^ ds.length :=
      Nat.mul_le_mul_left base (Nat.succ_le_of_lt ih)
    exact lt_of_lt_of_le (h2 ▸ h1) h3

private theorem length_addc : ∀ (a b : List ℕ) (c : ℕ),
    (addc a b c).length = max a.length b.length + 1
  | [], [], _ => by simp [addc]
  | [], _ :: bs, c => by simp [addc, length_addc [] bs _]
  | _ :: as, [], c => by simp [addc, length_addc as [] _]
  | _ :: as, _ :: bs, c => by simp only [addc, List.length_cons, length_addc as bs _]; omega

theorem bounded_take {xs : List ℕ} (hB : Bounded xs) (k : ℕ) : Bounded (xs.take k) :=
  fun x hx => hB x (List.mem_of_mem_take hx)

theorem evalsBig_take {S : Array (Step K)} {ds : List (U64Expr K)} {dv}
    (h : EvalsBig S ds dv) (k : ℕ) :
    EvalsBig S (ds.take k) (fun env => (dv env).take k) := by
  refine ⟨fun env => ?_, fun env => bounded_take (h.bounded env) k, fun i hi => ?_⟩
  · simp [List.length_take, h.length_eq env]
  · have hik : i < k := by simp [List.length_take] at hi; omega
    have hilen : i < ds.length := by simp [List.length_take] at hi; omega
    have hev := h.evals i hilen
    simpa [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hik] using hev

theorem bounded_padNat {xs : List ℕ} (hB : Bounded xs) (k : ℕ) : Bounded (padNat xs k) := by
  intro d hd
  rw [padNat, List.mem_append] at hd
  rcases hd with h1 | h2
  · exact hB d h1
  · rw [List.mem_replicate] at h2; rw [h2.2]; exact WitgenNat.base_pos

private def dummyEnv : ProverEnvironment K :=
  ProverEnvironment.mk ⟨fun _ => 0, fun _ _ => #[]⟩ (ProverHint.empty K)

theorem evalsBig_padDigits {S : Array (Step K)} {ds : List (U64Expr K)} {dv}
    (h : EvalsBig S ds dv) (k : ℕ) :
    EvalsBig S (padDigits ds k) (fun env => padNat (dv env) k) := by
  refine ⟨fun env => by simp [padDigits, padNat, h.length_eq env],
    fun env => bounded_padNat (h.bounded env) k, fun i hi => ?_⟩
  have hi' : i < ds.length + k := by simpa [padDigits] using hi
  by_cases hlt : i < ds.length
  · have hidx : (padDigits ds k)[i]'hi = ds[i]'hlt := by
      simp [padDigits, List.getElem_append_left hlt]
    rw [hidx]
    refine (h.evals i hlt).congr fun env => ?_
    have hlt' : i < (dv env).length := by rw [h.length_eq env]; exact hlt
    simp [padNat, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
  · have hge : ds.length ≤ i := Nat.le_of_not_lt hlt
    have hidx : (padDigits ds k)[i]'hi = uc 0 := by
      simp [padDigits, List.getElem_append_right hge]
    rw [hidx]
    refine (EvalsU.uc 0 (by norm_num)).congr fun env => ?_
    have hge' : (dv env).length ≤ i := by rw [h.length_eq env]; exact hge
    have hlt2 : i - (dv env).length < k := by rw [h.length_eq env]; omega
    simp [padNat, List.getD_eq_getElem?_getD, List.getElem?_append_right hge', hlt2]

theorem rem_len {xs : List ℕ} (hB : Bounded xs) (hle : xs.length ≤ 16) :
    ((divmod (ofNat q 8) xs 16 9 512).2.take 8).length = 8 := by
  have hlt := lval_lt_pow_base hB
  have hbp : base ^ 16 = 2 ^ 512 := by rw [base_pow]; simp [W]
  have hlt' : lval xs < 2 ^ 512 := lt_of_lt_of_le hlt (hbp ▸ Nat.pow_le_pow_right WitgenNat.base_pos hle)
  have hdm := divmod_spec (ofNat q 8) xs 512 16 9 (bounded_ofNat q 8) hB
    (by rw [lval_ofNat_of_lt q_lt_base8]; exact q_pos)
    (by rw [length_ofNat]; norm_num) hlt' pow512_le_base16
  rw [List.length_take, hdm.2.2.2.1]; rfl

def slope (xp xd yp : Word 254) (yd : List (U64Expr K)) : M K (L8 K) := do
  let num0 ← addP (wordDigits yp) qDigits (uc 0)
  let num1 ← subP num0 yd (uc 0)
  let numqr ← divmodP qDigits (padDigits num1.1 7) 16 9 512
  let den0 ← addP (wordDigits xp) qDigits (uc 0)
  let den1 ← subP den0 (wordDigits xd) (uc 0)
  let denqr ← divmodP qDigits den1.1 16 9 512
  quotientP (L8.ofList (numqr.2.take 8)) (L8.ofList (denqr.2.take 8))

def slopeValue (xp xd yp : Word 254) (Y : ProverEnvironment K → List ℕ) (env : ProverEnvironment K) : Limbs8 :=
  let xP := ofNat (wordVal env.toEnvironment xp) 8
  let xD := ofNat (wordVal env.toEnvironment xd) 8
  let yP := ofNat (wordVal env.toEnvironment yp) 8
  let num := padNat (subb (addc yP (ofNat q 8) 0) (Y env) 0) 7
  let den := subb (addc xP (ofNat q 8) 0) xD 0
  quotientLimbs (limbsOfDigits ((divmod (ofNat q 8) num 16 9 512).2.take 8))
    (limbsOfDigits ((divmod (ofNat q 8) den 16 9 512).2.take 8))

theorem computes_slope (S : Array (Step K)) (xp xd yp : Word 254)
    (yd : List (U64Expr K)) (Y : ProverEnvironment K → List ℕ)
    (hy : EvalsBig S yd Y) (hlen : yd.length = 8) :
    Computes (fun S n V => EvalsL8 S n V ∧ ∀ env, (V env).Bounded)
      S (slope xp xd yp yd) (slopeValue xp xd yp Y) := by
  unfold slope slopeValue
  have hxp := evalsBig_wordDigits (S := S) xp
  have hxd := evalsBig_wordDigits (S := S) xd
  have hyp := evalsBig_wordDigits (S := S) yp
  refine Computes.bind (computesBig_addP _ _ (uc 0) hyp (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos)) fun S1 num0 hS1 hnum0 => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hnum0 (hy.mono hS1)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S2 num1 hS2 hnum1 => ?_
  have hnum := evalsBig_padDigits hnum1.1 7
  refine Computes.bind (computesPair_divmodP qDigits (padDigits num1.1 7) 16 9 512
    (evalsBig_constDigits q 8) hnum) fun S3 numqr hS3 hnumqr => ?_
  have hnum8 := evalsBig_take hnumqr.2 8
  have hS13 := hS1.trans (hS2.trans hS3)
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hxp.mono hS13) (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos)) fun S4 den0 hS4 hden0 => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hden0 (hxd.mono (hS13.trans hS4))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 den1 hS5 hden1 => ?_
  refine Computes.bind (computesPair_divmodP qDigits den1.1 16 9 512
    (evalsBig_constDigits q 8) hden1.1) fun S6 denqr hS6 hdenqr => ?_
  have hden8 := evalsBig_take hdenqr.2 8
  have hnum_len : (numqr.2.take 8).length = 8 := by
    rw [← hnum8.length_eq dummyEnv]
    exact rem_len (hnum.bounded dummyEnv) (by simp [padNat, length_subb, length_addc, length_ofNat])
  have hden_len : (denqr.2.take 8).length = 8 := by
    rw [← hden8.length_eq dummyEnv]
    exact rem_len (hden1.1.bounded dummyEnv) (by simp [length_subb, length_addc, length_ofNat])
  have hres := computesL8_quotientP (evalsL8_ofList (hnum8.mono (hS4.trans (hS5.trans hS6))) hnum_len)
    (evalsL8_ofList hden8 hden_len)
  refine ⟨hres.1, hres.2, ?_⟩
  intro env
  exact (quotientLimbs_spec _ _
    (limbsOfDigits_spec (hnum8.bounded env) (by rw [hnum8.length_eq env]; exact hnum_len)).1
    (limbsOfDigits_spec (hden8.bounded env) (by rw [hden8.length_eq env]; exact hden_len)).1).1
end Solution.BabyJubJubScalarMulGF2.FusedSlopePrefix

end
