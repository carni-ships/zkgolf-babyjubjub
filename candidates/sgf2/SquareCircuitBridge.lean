import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RectangleTailBridge
import Solution.BabyJubJubScalarMulGF2.SquareNoWrap
import Solution.BabyJubJubScalarMulGF2.SquareWindow

set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

attribute [local irreducible] highValue triangleBuckets quotientBuckets bucketValue wordVal

def squareRetainedModulus : ℤ :=
  3992366915876839757673580096112511366573646832230075669439551038959658052084556674301776396148335325204784378129821773926180506465407616711393280

def squareScale : ℤ := (2:ℤ)^475

def squareApprox (env : Environment K) (x : Word 33) (k : Word 35) : ℤ :=
  highValue env x.toList 33 - bucketValue env (triangleBuckets x.toList 33 42) -
    ((bucketValue env (quotientBuckets k.toList 33 1 42 true) : ℤ) -
      bucketValue env (quotientBuckets k.toList 33 1 42 false))

def squareResidual (env : Environment K) (x : Word 254) (k : Word 256) (u v w : ℤ) : ℤ :=
  (wordVal env x : ℤ)*(wordVal env x : ℤ)-u-v-w-certQ*wordVal env k+4*certQ



end GF2BatchTileTree.HighWindow
