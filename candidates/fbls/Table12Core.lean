import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table11Core

set_option maxRecDepth 8000

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table12

open Specs.BabyJubJub
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.GroupLaw
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontCurve
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table11

def offset12PtNat : ℕ × ℕ := (16649341364114117117621421734251664146660668046911955566767726592925635198578, 7748960900676194980576640837833581997434321031241472498956708450720765177355)
def base0_12PtNat : ℕ × ℕ := (17002187075764070924420004277415797843115976441984791825120610774741737181999, 16970628788634265353303235162891437234210323112964058384001256705626186947313)
def base0_12Mont : ℕ × ℕ := (11578747942609556337622445662570069954495457524713657214682139801524744712390, 476796691006431481553005599086560033133875151586444894845271328699605281919)

theorem offset12Pt_eq :
    (⟨offset12PtNat.1, offset12PtNat.2⟩ : Point) = smul (2 ^ 254 - 2 ^ 11) G_half := by
  have hchk : checkEdStepNat offset12PtNat.1 offset12PtNat.2
      (pow2GHalfTable[11]).1 (pow2GHalfTable[11]).2
      (pow2GHalfTable[254]).1 (pow2GHalfTable[254]).2 = true := by rfl
  have h12 := pow2GHalf_eq 11 (by omega)
  have h254 := pow2GHalf_eq 254 (by omega)
  have hoff_on : OnCurve (⟨offset12PtNat.1, offset12PtNat.2⟩ : Point) := by
    unfold OnCurve offset12PtNat a d; decide
  have hadd : add ⟨offset12PtNat.1, offset12PtNat.2⟩ (smul (2 ^ 11) G_half) = smul (2 ^ 254) G_half := by
    rw [← h12, ← h254]
    exact checkEdStepNat_sound hchk hoff_on (h12 ▸ smul_onCurve G_half_onCurve _)
  have hsub : add (smul (2 ^ 254 - 2 ^ 11) G_half) (smul (2 ^ 11) G_half) = smul (2 ^ 254) G_half := by
    rw [← smul_add G_half_onCurve, Nat.sub_add_cancel (by norm_num : 2 ^ 11 ≤ 2 ^ 254)]
  have hEq : add ⟨offset12PtNat.1, offset12PtNat.2⟩ (smul (2 ^ 11) G_half) =
      add (smul (2 ^ 254 - 2 ^ 11) G_half) (smul (2 ^ 11) G_half) := hadd.trans hsub.symm
  have hcancel := congrArg (fun R => add R (edNeg (smul (2 ^ 11) G_half))) hEq
  have h12_on := smul_onCurve G_half_onCurve (2 ^ 11)
  have hneg_on := edNeg_onCurve h12_on
  rw [add_assoc hoff_on h12_on hneg_on, add_assoc (smul_onCurve G_half_onCurve _) h12_on hneg_on,
      add_edNeg h12_on, GroupLaw.add_zero, GroupLaw.add_zero] at hcancel
  exact hcancel

def base0_12Point : Point := add (smul (2 ^ 254 - 2 ^ 11) G_half) P4

theorem base0_12Point_inCoset : InCosetP4 base0_12Point := by
  unfold base0_12Point
  rw [GroupLaw.add_comm]
  exact coset_add_subgroup P4_inCoset (smul_G_half_inSubgroup _)

theorem base0_12Pt_eq : (⟨base0_12PtNat.1, base0_12PtNat.2⟩ : Point) = base0_12Point := by
  have hchk : checkEdStepNat offset12PtNat.1 offset12PtNat.2 x4Nat 0 base0_12PtNat.1 base0_12PtNat.2 = true := by decide
  have hoff_on : OnCurve (⟨offset12PtNat.1, offset12PtNat.2⟩ : Point) := by
    rw [offset12Pt_eq]; exact smul_onCurve G_half_onCurve _
  have hP4 : (⟨x4Nat, (0 : ℕ)⟩ : Point) = P4 := by unfold P4 x4; simp
  have h := checkEdStepNat_sound hchk hoff_on (hP4 ▸ P4_onCurve)
  rw [offset12Pt_eq, hP4] at h
  exact h.symm

theorem base0_12Mont_spec :
    base0_12Mont.1 < q ∧ base0_12Mont.2 < q ∧ edToMont base0_12Point = ⟨base0_12Mont.1, base0_12Mont.2⟩ := by
  have hchk : checkEdToMontNat base0_12PtNat.1 base0_12PtNat.2 base0_12Mont.1 base0_12Mont.2 = true := by rfl
  have ⟨hu, hv, _, _, hm⟩ := checkEdToMontNat_sound hchk
  rw [base0_12Pt_eq] at hm
  exact ⟨hu, hv, hm⟩

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table12
