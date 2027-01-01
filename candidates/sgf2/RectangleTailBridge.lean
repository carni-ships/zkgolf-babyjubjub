import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces


section







namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators



theorem centered_rectangle_identity (M A B F : ℤ) :
    M*(2*A+F)-2*A*B = M*F-2*A*(B-M) := by ring


end GF2BatchTileTree.HighWindow

end

section

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

def highValue (env : Environment K) (w : List Wire) (n : Nat) : ℤ :=
  ∑ i ∈ Finset.range n, (2:ℤ)^i * (((w.getD i 0).eval env).val : ℤ)





attribute [local irreducible] highValue



end GF2BatchTileTree.HighWindow

end
