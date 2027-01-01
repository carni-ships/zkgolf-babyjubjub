import Solution.BabyJubJubScalarMulGF2.DoubleYHint
import Solution.BabyJubJubScalarMulGF2.DeferredSlopeCore
import Solution.BabyJubJubScalarMulGF2.DeferredResidual

namespace Solution.BabyJubJubScalarMulGF2.DeferredDoubleY
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open GF2Core GF2Arith GF2Witgen GF2WitgenRns GF2MontRnsStep GF2RnsVec GF2RnsExtra GF2MontHelpers GF2MontHelpersRns
open DoubleYHint
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- Zero-allocation replacement for `witnessPair509 (montY3SubIR lam x x₂ y)`:
    returns `Hint` carrying `(lam, x, x₂, y)` plus the RNS residual `raw`. -/
def circuit (lam x x₂ y : Word 254) (lamR xR x₂R yR : RnsVal) :
    Circuit K (Hint × RnsVal) := do
  let raw ← DeferredResidual.residual lamR xR x₂R yR
  pure ((⟨lam, x, x₂, y⟩ : Hint), raw)

def cost : Count := rnsSubCost + rnsMulSubCost
def elabCount : ℕ := rnsSubElab + rnsMulSubElab

theorem circuit_cost (lam x x₂ y : Word 254) (lamR xR x₂R yR : RnsVal) :
    CostIs (circuit lam x x₂ y lamR xR x₂R yR) cost := by
  unfold circuit
  refine costIs_eq (CostIs.bind (DeferredResidual.residual_cost lamR xR x₂R yR) fun raw =>
    CostIs.pure ((⟨lam, x, x₂, y⟩ : Hint), raw)) rfl

theorem circuit_elab (lam x x₂ y : Word 254) (lamR xR x₂R yR : RnsVal) :
    ElabSpec (circuit lam x x₂ y lamR xR x₂R yR) elabCount := by
  unfold circuit
  refine ElabSpec.eq (ElabSpec.bind (DeferredResidual.residual_elab lamR xR x₂R yR) fun raw =>
    ElabSpec.pure ((⟨lam, x, x₂, y⟩ : Hint), raw)) (by simp only [elabCount, Nat.add_zero])

theorem circuit_checked {aff : Prop} (lam x x₂ y : Word 254) (lamR xR x₂R yR : RnsVal)
    (hlw : aff → GF2Core.AffineW lam) (hxw : aff → GF2Core.AffineW x)
    (hx₂w : aff → GF2Core.AffineW x₂) (hyw : aff → GF2Core.AffineW y)
    (hl : aff → RnsAffine lamR) (hx : aff → RnsAffine xR)
    (hx₂ : aff → RnsAffine x₂R) (hy : aff → RnsAffine yR) :
    Checked aff (circuit lam x x₂ y lamR xR x₂R yR)
      (fun r => (aff → r.1.Affine) ∧ RnsAffine r.2) := by
  unfold circuit
  refine Checked.bind (DeferredResidual.residual_checked hl hx hx₂ hy) fun raw hr => ?_
  exact Checked.pure ((⟨lam, x, x₂, y⟩ : Hint), raw) (fun h => ⟨fun h' => ⟨hlw h', hxw h', hx₂w h', hyw h'⟩, hr h⟩)

theorem circuit_safe {m : ℕ} (lam x x₂ y : Word 254) (lamR xR x₂R yR : RnsVal)
    (hl : ReadsW m lam) (hx : ReadsW m x) (hx₂ : ReadsW m x₂) (hy : ReadsW m y)
    (hlR : RnsReads m lamR) (hxR : RnsReads m xR)
    (hx₂R : RnsReads m x₂R) (hyR : RnsReads m yR) :
    Safe m (circuit lam x x₂ y lamR xR x₂R yR)
      (fun k r => r.1.Reads k ∧ RnsReads k r.2) := by
  unfold circuit
  refine Safe.bind (DeferredResidual.residual_safe hlR hxR hx₂R hyR) fun _ hn raw hr => ?_
  exact Safe.pure ((⟨lam, x, x₂, y⟩ : Hint), raw) (fun _ hk =>
    ⟨Hint.Reads.mono ⟨hl, hx, hx₂, hy⟩ (le_trans hn hk), rnsReads_mono hk hr⟩)

theorem circuit_sound (env : Environment K) (lam x x₂ y : Word 254) (lamR xR x₂R yR : RnsVal)
    (hl : RnsRepresents env lamR (wordVal env lam)) (hx : RnsRepresents env xR (wordVal env x))
    (hx₂ : RnsRepresents env x₂R (wordVal env x₂)) (hy : RnsRepresents env yR (wordVal env y)) :
    soundJudge env (circuit lam x x₂ y lamR xR x₂R yR) (fun r =>
      RnsRepresents env r.2 ((wordVal env lam : ℤ) * ((wordVal env x : ℤ) - wordVal env x₂) - wordVal env y)) := by
  unfold circuit
  refine soundJudge.bind (DeferredResidual.residual_sound env hl hx hx₂ hy) fun raw hr => ?_
  exact soundJudge.pure ((⟨lam, x, x₂, y⟩ : Hint), raw) hr

theorem circuit_complete (env : ProverEnvironment K) (lam x x₂ y : Word 254) (lamR xR x₂R yR : RnsVal)
    (hl : wordVal env.toEnvironment lam < q) (hx : wordVal env.toEnvironment x < q)
    (hx₂ : wordVal env.toEnvironment x₂ < q) (hy : wordVal env.toEnvironment y < q)
    (hlR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hxR : RnsRepresents env.toEnvironment xR (wordVal env.toEnvironment x))
    (hx₂R : RnsRepresents env.toEnvironment x₂R (wordVal env.toEnvironment x₂))
    (hyR : RnsRepresents env.toEnvironment yR (wordVal env.toEnvironment y)) :
    completeJudge env (circuit lam x x₂ y lamR xR x₂R yR) (fun r =>
      r.1.LtQ env.toEnvironment ∧
      let (vy, vk) := rawPair r.1 env
      vy < q ∧ vk < 2 ^ 255 ∧
      ((wordVal env.toEnvironment lam : ℤ) * ((wordVal env.toEnvironment x : ℤ) - wordVal env.toEnvironment x₂) - wordVal env.toEnvironment y) =
        (vy : ℤ) + (q : ℤ) * ((vk : ℤ) - 2^254) ∧
      RnsRepresents env.toEnvironment r.2 ((wordVal env.toEnvironment lam : ℤ) * ((wordVal env.toEnvironment x : ℤ) - wordVal env.toEnvironment x₂) - wordVal env.toEnvironment y)) := by
  unfold circuit
  have hspec := montY3SubRaw_spec hl hx hx₂ hy
  rcases hraw : montY3SubRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x)
    (wordVal env.toEnvironment x₂) (wordVal env.toEnvironment y) with ⟨vy, vk⟩
  rw [hraw] at hspec
  dsimp only at hspec
  have hnat : wordVal env.toEnvironment lam * wordVal env.toEnvironment x + y3Bias =
      wordVal env.toEnvironment lam * wordVal env.toEnvironment x₂ + wordVal env.toEnvironment y +
      vk * q + vy := hspec.2.2
  have heq : ((wordVal env.toEnvironment lam : ℤ) * ((wordVal env.toEnvironment x : ℤ) - wordVal env.toEnvironment x₂) - wordVal env.toEnvironment y) =
      (vy : ℤ) + (q : ℤ) * ((vk : ℤ) - 2^254) := by
    zify at hnat
    change (wordVal env.toEnvironment lam : ℤ) * wordVal env.toEnvironment x + (q : ℤ) * 2^254 =
      (wordVal env.toEnvironment lam : ℤ) * wordVal env.toEnvironment x₂ + wordVal env.toEnvironment y +
      (vk : ℤ) * q + vy at hnat
    nlinarith only [hnat]
  refine completeJudge.bind (DeferredResidual.residual_complete env hlR hxR hx₂R hyR) fun raw hr => ?_
  refine completeJudge.pure ((⟨lam, x, x₂, y⟩ : Hint), raw) ?_
  refine ⟨⟨hl, hx, hx₂, hy⟩, ?_⟩
  dsimp only
  unfold rawPair
  rw [hraw]
  exact ⟨hspec.1, hspec.2.1, heq, hr⟩

end Solution.BabyJubJubScalarMulGF2.DeferredDoubleY
