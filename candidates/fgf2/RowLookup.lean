import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsLookup

/-! Share a low-bit decoder between several constant rows. Only the residues feed
    constraints. The ordinary coordinate is needed by the witness program and can
    be a directly evaluated expression. Its reads and value are still proved. -/
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.RowLookup
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsLookup

attribute [local irreducible] muxRns selectConstTable selectConstTableRns

private def witMux (s : Wire) (x y : Word 254) : Word 254 :=
  Vector.ofFn (fun i => s * x[i] + (1 + s) * y[i])

private theorem witMux_reads {k : ℕ} {s : Wire} {x y : Word 254}
    (hs : Reads k s) (hx : ReadsW k x) (hy : ReadsW k y) : ReadsW k (witMux s x y) := by
  intro i hi
  simp only [witMux, Vector.getElem_ofFn]
  exact (hs.mul (hx i hi)).add (((Reads.const k 1).add hs).mul (hy i hi))

private theorem witMux_val (env : Environment K) (s : Wire) (x y : Word 254) :
    wordVal env (witMux s x y) = if s.eval env = 1 then wordVal env x else wordVal env y := by
  rcases f2_cases (s.eval env) with h | h
  · rw [if_neg (by simp [h])]; apply wordVal_ext; intro i hi
    simp [witMux, Expression.eval, h]
  · rw [if_pos h]; apply wordVal_ext; intro i hi
    simp [witMux, Expression.eval, h, f2_add_self]

def lowDigits {n : ℕ} : (h : ℕ) → Word (n + h) → Word n
  | 0, b => b
  | h+1, b => lowDigits h (vpop b)

theorem lowDigits_affine {n : ℕ} : ∀ (h : ℕ) (b : Word (n + h)),
    GF2Core.AffineW b → GF2Core.AffineW (lowDigits h b)
  | 0, _, hb => hb
  | h+1, b, hb => lowDigits_affine h (vpop b)
    (fun i hi => by simpa using hb i (Nat.lt_succ_of_lt hi))

theorem lowDigits_reads {k n : ℕ} : ∀ (h : ℕ) (b : Word (n + h)),
    ReadsW k b → ReadsW k (lowDigits h b)
  | 0, _, hb => hb
  | h+1, b, hb => lowDigits_reads h (vpop b)
    (fun i hi => by simpa using hb i (Nat.lt_succ_of_lt hi))

abbrev Row := Word 254 × RnsVal

def RowSpec (env : Environment K) (v : ℕ) (r : Row) : Prop :=
  wordVal env r.1 = v % 2^254 ∧ RnsRepresents env r.2 v

/- The unshifted coordinates occur only in witness expressions. Compute them
   directly with the same selector as the constrained, shifted ordinate. -/
def witRow {n : ℕ} (oh : Word (2 ^ n)) : (h : ℕ) → Word (n + h) → (ℕ → ℕ) → Word 254
  | 0, _, f => selectConstTable 254 oh (fun i => f i.val)
  | h+1, b, f => witMux b[n+h]
    (witRow oh h (vpop b) (fun j => f (j + 2 ^ (n + h)))) (witRow oh h (vpop b) f)

theorem witRow_reads {n k : ℕ} (oh : Word (2 ^ n)) :
    ∀ (h : ℕ) (b : Word (n + h)) (f : ℕ → ℕ),
      ReadsW k oh → ReadsW k b → ReadsW k (witRow oh h b f)
  | 0, _, _, hoh, _ => reads_selectConstTable 254 hoh _
  | h+1, b, f, hoh, hb =>
    have hl : ReadsW k (vpop b) := fun i hi => by simpa using hb i (Nat.lt_succ_of_lt hi)
    witMux_reads (hb _ (Nat.lt_succ_self _))
      (witRow_reads oh h (vpop b) (fun j => f (j + 2 ^ (n + h))) hoh hl)
      (witRow_reads oh h (vpop b) f hoh hl)

private theorem witStep (env : Environment K) {d : ℕ} (b : Word (d+1)) (f : ℕ → ℕ)
    (l r : Word 254) (hl : wordVal env l = f (wordVal env (vpop b)) % 2^254)
    (hr : wordVal env r = f (wordVal env (vpop b) + 2 ^ d) % 2^254) :
    wordVal env (witMux b[d] r l) = f (wordVal env b) % 2^254 := by
  have heq : wordVal env (vpop b) = wordVal env b.pop := wordVal_ext env fun i hi => by simp [vpop]
  rw [witMux_val, wordVal_pop env b, ← heq]
  rcases f2_cases (b[d].eval env) with hs | hs
  · simp only [hs, zero_ne_one, ↓reduceIte, ZMod.val_zero, mul_zero, add_zero]
    exact hl
  · simp only [hs, ↓reduceIte, ZMod.val_one, mul_one]
    exact hr

theorem witRow_val (env : Environment K) {n : ℕ} (oh : Word (2 ^ n)) :
    ∀ (h : ℕ) (b : Word (n + h)) (f : ℕ → ℕ),
      (∀ i (hi : i < 2 ^ n), oh[i].eval env = if i = wordVal env (lowDigits h b) then 1 else 0) →
      wordVal env (witRow oh h b f) = f (wordVal env b) % 2^254
  | 0, b, _, ho => wordVal_selectConstTable env 254 oh _ _ (wordVal_lt env b) ho
  | h+1, b, f, ho => witStep env b f _ _
      (witRow_val env oh h (vpop b) f ho)
      (witRow_val env oh h (vpop b) (fun j => f (j + 2 ^ (n + h))) ho)

end Solution.BabyJubJubScalarMulFixedBaseGF2.RowLookup
