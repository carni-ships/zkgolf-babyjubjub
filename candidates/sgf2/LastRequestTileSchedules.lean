import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.LastRequestTileIdentities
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

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def nf137Dropped : List Nat := [12, 36]
def nf137Sel : Vector (Fin 47) 43 := #v[0,1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31,32,33,34,35,37,38,39,40,41,42,43,44,45]
def nf137Rec : Vector (Option (Fin 43)) 47 := #v[some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,some 10,some 11,none,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,none,some 27,some 28,some 29,some 30,some 31,some 32,some 33,none,some 34,some 35,some 36,some 37,some 38,some 39,some 40,some 41,some 42,none]
def nf137UseR : Vector Bool 47 := #v[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true]
def nf137Mask : Vector Bool 16 := #v[false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false]

theorem nf137_recon (env : Environment K) (A B X Y : Word 16) (r s : Word 39)
    (exR : List Nat) (hr : sparseReqRelExcl env (A, B) r exR)
    (hx : ∀ i (hi : i < 16), i % 4 = 1 → X[i].eval env = 0)
    (hy : ∀ i (hi : i < 16), i % 4 = 1 → Y[i].eval env = 0)
    (h24 : 24 ∉ exR) (h38 : 38 ∉ exR) :
    ∀ j : Fin 47, j.val ∉ nf137Dropped →
      tileReconValue nf137Sel nf137Rec nf137UseR
        (sparseLeft A Y) (sparseRight B X) (innerFull r) (innerFull s) env j =
        (sparseLeft A Y)[j.val].eval env * (sparseRight B X)[j.val].eval env := by
  have hq := table137_q_eq_r env A B X Y r hx hy (hr 24 (by decide) h24) (hr 38 (by decide) h38)
  intro j hj
  fin_cases j <;> simp [nf137Dropped] at hj <;>
    simp [tileReconValue, nf137Sel, nf137Rec, nf137UseR, hq.1, hq.2]

def nf274Dropped : List Nat := [7, 37]
def nf274Sel : Vector (Fin 47) 43 := #v[0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,38,39,40,41,43,44,45,46]
def nf274Rec : Vector (Option (Fin 43)) 47 := #v[some 0,some 1,some 2,some 3,some 4,some 5,some 6,none,some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 32,some 33,none,some 34,none,some 35,some 36,some 37,some 38,none,some 39,some 40,some 41,some 42]
def nf274UseR : Vector Bool 47 := #v[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false]
def nf274Mask : Vector Bool 16 := #v[false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true]

theorem nf274_recon (env : Environment K) (A B X Y : Word 16) (r s : Word 39)
    (exR : List Nat) (hr : sparseReqRelExcl env (A, B) r exR)
    (hx : ∀ i (hi : i < 16), i % 4 = 3 → X[i].eval env = 0)
    (hy : ∀ i (hi : i < 16), i % 4 = 3 → Y[i].eval env = 0)
    (h28 : 28 ∉ exR) (h34 : 34 ∉ exR) :
    ∀ j : Fin 47, j.val ∉ nf274Dropped →
      tileReconValue nf274Sel nf274Rec nf274UseR
        (sparseLeft A Y) (sparseRight B X) (innerFull r) (innerFull s) env j =
        (sparseLeft A Y)[j.val].eval env * (sparseRight B X)[j.val].eval env := by
  have hq := table274_q_eq_r env A B X Y r hx hy (hr 28 (by decide) h28) (hr 34 (by decide) h34)
  intro j hj
  fin_cases j <;> simp [nf274Dropped] at hj <;>
    simp [tileReconValue, nf274Sel, nf274Rec, nf274UseR, hq.1, hq.2]

def nf283Dropped : List Nat := [7, 11, 32, 37, 43]
def nf283Sel : Vector (Fin 47) 38 := #v[0,1,2,3,4,5,6,8,9,10,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31,34,36,38,39,40,41,44,45,46]
def nf283Rec : Vector (Option (Fin 38)) 47 := #v[some 0,some 1,some 2,some 3,some 4,some 5,some 6,none,some 7,some 8,some 9,none,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,none,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,none,none,some 29,none,some 30,none,some 31,some 32,some 33,some 34,none,none,some 35,some 36,some 37]
def nf283UseR : Vector Bool 47 := #v[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false]
def nf283Mask : Vector Bool 16 := #v[false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true]

theorem nf283_recon (env : Environment K) (A B X Y : Word 16) (r s : Word 39)
    (exR : List Nat) (hr : sparseReqRelExcl env (A, B) r exR)
    (hx : ∀ i (hi : i < 16), (i % 4 = 2 ∨ i % 4 = 3) → X[i].eval env = 0)
    (hy : ∀ i (hi : i < 16), (i % 4 = 2 ∨ i % 4 = 3) → Y[i].eval env = 0)
    (h20 : 20 ∉ exR) (h27 : 27 ∉ exR) (h28 : 28 ∉ exR) (h34 : 34 ∉ exR) :
    ∀ j : Fin 47, j.val ∉ nf283Dropped →
      tileReconValue nf283Sel nf283Rec nf283UseR
        (sparseLeft A Y) (sparseRight B X) (innerFull r) (innerFull s) env j =
        (sparseLeft A Y)[j.val].eval env * (sparseRight B X)[j.val].eval env := by
  have hq := table283_q_eq_r env A B X Y r hx hy (hr 20 (by decide) h20) (hr 27 (by decide) h27)
    (hr 28 (by decide) h28) (hr 34 (by decide) h34)
  intro j hj
  fin_cases j <;> simp [nf283Dropped] at hj <;>
    simp [tileReconValue, nf283Sel, nf283Rec, nf283UseR,
      hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]

def f137Dropped : List Nat := [9, 10, 12, 24, 36, 37]
def f137Sel : Vector (Fin 47) 36 := #v[0,1,2,3,4,5,6,7,8,11,15,16,17,18,19,20,21,22,23,25,26,27,29,30,31,32,33,34,35,38,39,41,42,43,44,45]
def f137Rec : Vector (Option (Fin 36)) 47 := #v[some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,none,none,some 9,none,none,some 23,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,none,some 19,some 20,some 21,none,some 22,some 23,some 24,some 25,some 26,some 27,some 28,none,none,some 29,some 30,none,some 31,some 32,some 33,some 34,some 35,none]
def f137UseR : Vector Bool 47 := #v[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true]
def f137Mask : Vector Bool 16 := #v[false,true,false,false,false,true,false,false,false,true,false,false,true,true,true,true]

theorem f137_recon (env : Environment K) (A B X Y : Word 16) (r s : Word 39)
    (exR exS : List Nat)
    (hr : sparseReqRelExcl env (A, B) r exR)
    (hs : sparseTabRelExcl env (X, Y) s exS)
    (hA : ∀ i (hi : i < 16), 12 ≤ i → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), 12 ≤ i → B[i].eval env = 0)
    (hB3 : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    (hx : ∀ i (hi : i < 16), i % 4 = 1 → X[i].eval env = 0)
    (hy : ∀ i (hi : i < 16), i % 4 = 1 → Y[i].eval env = 0)
    (h24 : 24 ∉ exR) (h38 : 38 ∉ exR) (h13 : 13 ∉ exS) (h32 : 32 ∉ exS) :
    ∀ j : Fin 47, j.val ∉ f137Dropped →
      tileReconValue f137Sel f137Rec f137UseR
        (sparseLeft A Y) (sparseRight B X) (innerFull r) (innerFull s) env j =
        (sparseLeft A Y)[j.val].eval env * (sparseRight B X)[j.val].eval env := by
  have hq := table137_q_eq_r env A B X Y r hx hy (hr 24 (by decide) h24) (hr 38 (by decide) h38)
  have h13p := (lastRequest_products env A B X Y s (hs 13 (by decide) h13) (hs 32 (by decide) h32)
    (hA 12 (by decide) (by decide))
    (hB 12 (by decide) (by decide)) (hA 14 (by decide) (by decide))
    (hB 14 (by decide) (by decide))).1
  have h40 := (lastRequest_products env A B X Y s (hs 13 (by decide) h13) (hs 32 (by decide) h32)
    (hA 12 (by decide) (by decide))
    (hB 12 (by decide) (by decide)) (hA 14 (by decide) (by decide))
    (hB 14 (by decide) (by decide))).2
  have h14 := q14_eq_q30 env A B X Y
    (hA 12 (by decide) (by decide)) (hA 15 (by decide) (by decide))
    (hB3 3 (by decide) (by decide)) (hB 12 (by decide) (by decide)) (hB 15 (by decide) (by decide))
    (hx 1 (by decide) (by decide)) (hx 13 (by decide) (by decide))
    (hy 1 (by decide) (by decide)) (hY 12 (by decide) (by decide)) (hY 13 (by decide) (by decide))
  intro j hj
  fin_cases j <;> simp [f137Dropped] at hj <;>
    simp [tileReconValue, f137Sel, f137Rec, f137UseR, hq.1, hq.2, h13p, h40, h14]

def f274Dropped : List Nat := [7, 10, 37]
def f274Sel : Vector (Fin 47) 40 := #v[0,1,2,3,4,5,6,8,9,11,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,38,39,41,43,44,45,46]
def f274Rec : Vector (Option (Fin 40)) 47 := #v[some 0,some 1,some 2,some 3,some 4,some 5,some 6,none,some 7,some 8,none,some 9,some 10,none,some 11,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,none,some 32,none,some 33,some 34,none,some 35,none,some 36,some 37,some 38,some 39]
def f274UseR : Vector Bool 47 := #v[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false]
def f274Mask : Vector Bool 16 := #v[false,false,false,true,false,false,false,true,false,false,false,true,true,true,true,true]

theorem f274_recon (env : Environment K) (A B X Y : Word 16) (r s : Word 39)
    (exR exS : List Nat)
    (hr : sparseReqRelExcl env (A, B) r exR)
    (hs : sparseTabRelExcl env (X, Y) s exS)
    (hA : ∀ i (hi : i < 16), 12 ≤ i → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), 12 ≤ i → B[i].eval env = 0)
    (hx : ∀ i (hi : i < 16), i % 4 = 3 → X[i].eval env = 0)
    (hy : ∀ i (hi : i < 16), i % 4 = 3 → Y[i].eval env = 0)
    (h28 : 28 ∉ exR) (h34 : 34 ∉ exR) (h13 : 13 ∉ exS) (h32 : 32 ∉ exS) :
    ∀ j : Fin 47, j.val ∉ f274Dropped →
      tileReconValue f274Sel f274Rec f274UseR
        (sparseLeft A Y) (sparseRight B X) (innerFull r) (innerFull s) env j =
        (sparseLeft A Y)[j.val].eval env * (sparseRight B X)[j.val].eval env := by
  have hq := table274_q_eq_r env A B X Y r hx hy (hr 28 (by decide) h28) (hr 34 (by decide) h34)
  have hp := lastRequest_products env A B X Y s (hs 13 (by decide) h13) (hs 32 (by decide) h32)
    (hA 12 (by decide) (by decide))
    (hB 12 (by decide) (by decide)) (hA 14 (by decide) (by decide))
    (hB 14 (by decide) (by decide))
  intro j hj
  fin_cases j <;> simp [f274Dropped] at hj <;>
    simp [tileReconValue, f274Sel, f274Rec, f274UseR, hq.1, hq.2, hp.1, hp.2]

def f283Dropped : List Nat := [7, 8, 10, 11, 32, 37, 43]
def f283Sel : Vector (Fin 47) 33 := #v[0,1,2,3,4,5,6,9,12,14,15,16,17,18,19,20,21,24,25,26,27,28,29,30,31,34,36,38,39,41,44,45,46]
def f283Rec : Vector (Option (Fin 33)) 47 := #v[some 0,some 1,some 2,some 3,some 4,some 5,some 6,none,none,some 7,none,none,some 8,none,some 9,some 10,some 11,some 12,some 13,some 14,some 15,some 16,some 23,none,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,none,none,some 25,none,some 26,none,some 27,some 28,none,some 29,none,none,some 30,some 31,some 32]
def f283UseR : Vector Bool 47 := #v[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false]
def f283Mask : Vector Bool 16 := #v[false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true]

theorem f283_recon (env : Environment K) (A B X Y : Word 16) (r s : Word 39)
    (exR exS : List Nat)
    (hr : sparseReqRelExcl env (A, B) r exR)
    (hs : sparseTabRelExcl env (X, Y) s exS)
    (hA : ∀ i (hi : i < 16), 12 ≤ i → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), 12 ≤ i → B[i].eval env = 0)
    (hB3 : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    (hx : ∀ i (hi : i < 16), (i % 4 = 2 ∨ i % 4 = 3) → X[i].eval env = 0)
    (hy : ∀ i (hi : i < 16), (i % 4 = 2 ∨ i % 4 = 3) → Y[i].eval env = 0)
    (h20 : 20 ∉ exR) (h27 : 27 ∉ exR) (h28 : 28 ∉ exR) (h34 : 34 ∉ exR)
    (h13 : 13 ∉ exS) (h32 : 32 ∉ exS) :
    ∀ j : Fin 47, j.val ∉ f283Dropped →
      tileReconValue f283Sel f283Rec f283UseR
        (sparseLeft A Y) (sparseRight B X) (innerFull r) (innerFull s) env j =
        (sparseLeft A Y)[j.val].eval env * (sparseRight B X)[j.val].eval env := by
  have hq := table283_q_eq_r env A B X Y r hx hy (hr 20 (by decide) h20) (hr 27 (by decide) h27)
    (hr 28 (by decide) h28) (hr 34 (by decide) h34)
  have hp := lastRequest_products env A B X Y s (hs 13 (by decide) h13) (hs 32 (by decide) h32)
    (hA 12 (by decide) (by decide))
    (hB 12 (by decide) (by decide)) (hA 14 (by decide) (by decide))
    (hB 14 (by decide) (by decide))
  have h22 := q22_eq_q30 env A B X Y
    (hA 14 (by decide) (by decide)) (hA 15 (by decide) (by decide))
    (hB3 3 (by decide) (by decide)) (hB 14 (by decide) (by decide)) (hB 15 (by decide) (by decide))
    (hx 10 (by decide) (by decide)) (hx 14 (by decide) (by decide))
    (hy 10 (by decide) (by decide)) (hY 12 (by decide) (by decide)) (hy 14 (by decide) (by decide))
  intro j hj
  fin_cases j <;> simp [f283Dropped] at hj <;>
    simp [tileReconValue, f283Sel, f283Rec, f283UseR,
      hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, hp.1, hp.2, h22]

def ordFinalDropped : List Nat := [10, 37]
def ordFinalSel : Vector (Fin 47) 43 := #v[0,1,2,3,4,5,6,7,8,9,11,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,38,39,41,42,43,44,45,46]
def ordFinalRec : Vector (Option (Fin 43)) 47 := #v[some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,none,some 10,some 11,none,some 12,some 13,some 14,some 15,some 16,some 17,some 18,some 19,some 20,some 21,some 22,some 23,some 24,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 32,some 33,some 34,none,some 35,some 36,none,some 37,some 38,some 39,some 40,some 41,some 42]
def ordFinalUseR : Vector Bool 47 := #v[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
def ordFinalMask : Vector Bool 16 := #v[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true]

theorem ordFinal_recon (env : Environment K) (A B X Y : Word 16) (r s : Word 39)
    (exS : List Nat) (hs : sparseTabRelExcl env (X, Y) s exS)
    (hA : ∀ i (hi : i < 16), 12 ≤ i → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), 12 ≤ i → B[i].eval env = 0)
    (h13 : 13 ∉ exS) (h32 : 32 ∉ exS) :
    ∀ j : Fin 47, j.val ∉ ordFinalDropped →
      tileReconValue ordFinalSel ordFinalRec ordFinalUseR
        (sparseLeft A Y) (sparseRight B X) (innerFull r) (innerFull s) env j =
        (sparseLeft A Y)[j.val].eval env * (sparseRight B X)[j.val].eval env := by
  have hp := lastRequest_products env A B X Y s (hs 13 (by decide) h13) (hs 32 (by decide) h32)
    (hA 12 (by decide) (by decide))
    (hB 12 (by decide) (by decide)) (hA 14 (by decide) (by decide))
    (hB 14 (by decide) (by decide))
  intro j hj
  fin_cases j <;> simp [ordFinalDropped] at hj <;>
    simp [tileReconValue, ordFinalSel, ordFinalRec, ordFinalUseR, hp.1, hp.2]

end GF2BatchTileTree
