import Solution.BabyJubJubScalarMulFixedBaseBLS12381.FoldProduct

/-! Reuse the validated bit decomposition on the column side of folded products. -/
namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

def twoDigits (x : Lam) (i : Fin 127) : Wire := bitsSum x.2 (2 * i.val) 2

theorem twoDigits_affine {x : Lam} (h : LamAffine x) : ∀ i, Affine (twoDigits x i) :=
  fun i => bitsSum_affine _ _ _ h.2

theorem twoDigits_reads {n : ℕ} {x : Lam} (h : LamReads n x) :
    ∀ i, Access.Reads n (twoDigits x i) := fun i => bitsSum_reads _ _ _ h.2

theorem fromDigits_partial (m k : ℕ) :
    (∑ i : Fin m, 2 ^ (2 * i.val) * (k / 2 ^ (2 * i.val) % 4)) +
    2 ^ (2 * m) * (k / 2 ^ (2 * m)) = k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul]
    have hv := Nat.mod_add_div (k / 2 ^ (2 * m)) 4
    change k / 2 ^ (2*m) % 4 + 4 * (k / 2 ^ (2*m) / 2 ^ 2) = k / 2 ^ (2*m) at hv
    nlinarith only [ih, congrArg (fun a => 2 ^ (2*m) * a) hv]

set_option maxHeartbeats 1000000 in
theorem twoDigits_at {env : Environment Host} {x : Lam} {v : ℕ} (h : LamAt env x v) :
    Parts env (twoDigits x) 2 (v : Fq) := by
  obtain ⟨-,k,rfl,hlt,hmap⟩ := h
  refine ⟨fun i => ((k.val / 2 ^ (2 * i.val) % 4 : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro i
    rw [Int.cast_natCast]
    exact (bitsSum_eval env x.2 k hlt hmap (2 * i.val) 2 (by omega) (by decide)).2
  · intro i
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast Nat.mod_lt (k.val / 2 ^ (2 * i.val)) (show 0 < 4 by decide)
  · have he := fromDigits_partial 127 k.val
    rw [Nat.div_eq_of_lt (show k.val < 2 ^ (2 * 127) from hlt), mul_zero, add_zero] at he
    have hz : (∑ i : Fin 127, (2 ^ (2 * i.val) : ℤ) * ((k.val / 2 ^ (2 * i.val) % 4 : ℕ) : ℤ)) =
        (k.val : ℤ) := by exact_mod_cast he
    rw [hz, Int.cast_natCast]

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding
