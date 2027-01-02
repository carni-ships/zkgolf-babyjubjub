import Solution.Secp256k1ScalarMulFixedBase.HostDecomp
import Solution.Secp256k1ScalarMulFixedBase.Radix16OutputPrefixCertificate
import Solution.Secp256k1ScalarMulFixedBase.Radix16OddOutputRelation
import Solution.Secp256k1ScalarMulFixedBase.Radix16BinaryCondRelation
import Solution.Secp256k1ScalarMulFixedBase.HostCore
import Solution.Secp256k1ScalarMulFixedBase.Radix16FinalXRankTwoXZero
set_option backward.isDefEq.respectTransparency false
/- The final chord's certificate also certifies the output y-link, whose residual is
   projected after rotating by 2^64 (as a hosted seed). -/
namespace Solution.Secp256k1ScalarMulFixedBase.FinalHost
open CoupledMod (K)
open TriProjection (lin)
open HostRotate (dot rotated lowPart highPart original)
open LazyBounds32 (Bounded)
open Radix16OddState (State)
open Radix16BinaryDescriptor (StrongBounds)
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

abbrev yShift := Radix16OutputPrefixCertificate.shift
abbrev yMax := Radix16OutputPrefixCertificate.maxima

def biasY (w : Vector ℕ 16) : K := ∑ i : Fin 16, (w[i.val] : K) * (yShift[i.val] : K)

abbrev yFullMax := 164425528040314215480745862598861592204803786739770418690521572768863269472925637260621067719
abbrev yLowMax := 86137519443966366009496357391223130761887255

theorem y_numerical : dot rotated yMax ≤ yFullMax ∧ dot lowPart yMax ≤ yLowMax := by decide +kernel

theorem shift_facts : (∀ i : Fin 16, Radix16EndpointBounds.finalBound[i.val] ≤ yShift[i.val]) ∧
    P256 ∣ Sparse32.value (2^16 : ℕ) yShift :=
  ⟨Radix16OutputPrefixCertificate.numerical_bounds.1, Radix16OutputPrefixCertificate.numerical_bounds.2.2.2.2⟩

theorem max_eq (i : Fin 16) : yMax[i.val] = Radix16EndpointBounds.finalBound[i.val] + yShift[i.val] := by
  simp only [yMax, Radix16OutputPrefixCertificate.maxima, Vector.getElem_ofFn]

private theorem orig (v : Vector ℕ 16) : dot original v = Sparse32.value (2^16:ℕ) v := by
  unfold dot Sparse32.value
  apply Finset.sum_congr rfl;intro i _
  have h : ∀ i : Fin 16, original[i.val]=(2^16:ℕ)^i.val := by decide +kernel
  rw [h];ring

theorem y_decomp (x : Vector ℤ 16) (hx : Bounded x Radix16EndpointBounds.finalBound) :
    ∃ E L H : ℕ, E = (2^32+977)*L + 2^96*H ∧ E ≤ yFullMax ∧ L ≤ yLowMax ∧
      lin rotated (x.map (Int.castRingHom K)) + biasY rotated = (E : K) ∧
      lin lowPart (x.map (Int.castRingHom K)) + biasY lowPart = (L : K) ∧
      (P256 ∣ E ↔ Radix16Repr.fpValue x = 0) := by
  let v : Vector ℕ 16 := Vector.ofFn fun i => (x[i.val] + (yShift[i.val] : ℤ)).toNat
  have hnn (i : Fin 16) : 0 ≤ x[i.val] + (yShift[i.val] : ℤ) := by
    have h1 := (abs_le.mp (hx i)).1
    have h2 : (Radix16EndpointBounds.finalBound[i.val] : ℤ) ≤ (yShift[i.val] : ℤ) := by
      exact_mod_cast shift_facts.1 i
    linarith
  have hv (i : Fin 16) : ((v[i.val] : ℕ) : ℤ) = x[i.val] + (yShift[i.val] : ℤ) := by
    simp only [v, Vector.getElem_ofFn]
    exact Int.toNat_of_nonneg (hnn i)
  have hm (i : Fin 16) : v[i.val] ≤ yMax[i.val] := by
    have h := (abs_le.mp (hx i)).2
    have e := hv i
    rw [max_eq]
    omega
  have hlin (w : Vector ℕ 16) : lin w (x.map (Int.castRingHom K)) + biasY w = ((dot w v : ℕ) : K) := by
    unfold lin biasY dot
    rw [← Finset.sum_add_distrib]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    have e : ((v[i.val] : ℕ) : K) = ((x[i.val] + (yShift[i.val] : ℤ) : ℤ) : K) := by
      rw [← hv i]; simp
    simp only [Vector.getElem_map, Int.coe_castRingHom]
    rw [e]
    push_cast
    ring
  refine ⟨dot rotated v, dot lowPart v, dot highPart v, HostRotate.partition v,
    (HostRotate.mono _ _ _ hm).trans y_numerical.1, (HostRotate.mono _ _ _ hm).trans y_numerical.2,
    hlin rotated, hlin lowPart, ?_⟩
  rw [HostRotate.divisible, orig]
  have hval : ((Sparse32.value (2^16:ℕ) v : ℕ) : ℤ) =
      Sparse32.value (2^16:ℤ) x + ((Sparse32.value (2^16:ℕ) yShift : ℕ) : ℤ) := by
    unfold Sparse32.value
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv i]
    ring
  obtain ⟨c, hc⟩ := shift_facts.2
  have hz : Radix16Repr.fpValue x = 0 ↔ (P256 : ℤ) ∣ Sparse32.value (2^16:ℤ) x := by
    unfold Radix16Repr.fpValue
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  rw [hz, ← Int.natCast_dvd_natCast, hval, hc]
  push_cast
  constructor
  · intro h
    exact (Int.dvd_add_left (Dvd.intro _ rfl : (P256:ℤ) ∣ (P256:ℤ) * (c:ℤ))).mp h
  · intro h
    exact Int.dvd_add h (Dvd.intro _ rfl)

theorem config_last : Radix16QuartetContracts.config Radix16BinaryOutputBridge.last =
    Radix16BinaryCertificates.config Radix16BinaryOutputBridge.last := rfl
theorem params_last : Radix16QuartetContracts.params Radix16BinaryOutputBridge.last =
    Radix16BinaryCertificates.params Radix16BinaryOutputBridge.last := rfl

theorem final_free (input : Radix16OddState.Inputs (F circomPrime)) (lam : BigInt 16 (F circomPrime))
    (hs : StrongBounds Radix16BinaryOutputBridge.root input.state)
    (ht : Radix16TablePoint.Bounds input.table) (hl : BigInt.Normalized 16 lam) :
    Radix16OddState.StateBounds Radix16BinaryOutputBridge.finalState (Radix16OddState.update input lam) ∧
    Radix16OddCache.cacheValue (Radix16OddState.update input lam).intercept =
      Radix16OddState.lamValue (Radix16OddState.update input lam)*Radix16TablePoint.xValue input.table -
        Radix16TablePoint.yValue input.table := by
  rcases input with ⟨a, t⟩
  have ch := Radix16BinaryOutputBridge.children
  have ha : StrongBounds Radix16BinaryProductBounds.leftState[Radix16BinaryOutputBridge.last.val] a := by
    rw [ch.1]; exact hs
  have hb : StrongBounds Radix16BinaryProductBounds.rightState[Radix16BinaryOutputBridge.last.val]
      (Radix16OddInit.state t) := by
    rw [ch.2.1]; exact Radix16BinaryStateAdapters.leaf_bounds _ ht
  have hB := Radix16BinaryContext.update_bounds _ _ _ (Radix16BinaryDescriptor.shape_eq Radix16BinaryOutputBridge.last)
    a (Radix16OddInit.state t) lam ha.1 hb.1 hl
    (Radix16BinaryDescriptor.next_cache_bound Radix16BinaryOutputBridge.last _ lam hb hl)
  have hS : StrongBounds (Radix16BinaryDescriptor.after Radix16BinaryOutputBridge.last)
      (Radix16BinaryContext.update a (Radix16OddInit.state t) lam) := by
    refine ⟨hB, ?_⟩
    intro h
    change (21:ℕ)+1 = 0 at h
    omega
  rw [Radix16BinaryOutputBridge.table_update] at hS
  exact ⟨Radix16BinaryOutputBridge.final_bounds _ hS, Radix16BinaryOutputBridge.update_cache_link a t ht lam hl⟩

open HostModel (yp forms weight)

theorem lin_sub (w : Vector ℕ 16) (a b : Vector K 16) : lin w (Radix16Repr.sub a b) = lin w a - lin w b := by
  unfold lin Radix16Repr.sub
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Vector.getElem_ofFn]
  ring

theorem yPin_eq (s : State (F circomPrime)) (t out : Radix16TablePoint.Table (F circomPrime))
    (p : Vector (F circomPrime) 2)
    (hp : CoupledSparse.Spec forms ⟨Radix16Slope.coeff s.lam, Radix16OddOutputRelation.sub6 t.x out.x⟩ p)
    (o : Fin 2) :
    p[o.val] - yp (weight o) t.y - yp (weight o) out.y + biasY (weight o) =
      lin (weight o) ((Radix16OddOutputRelation.yInteger s t out).map (Int.castRingHom K)) + biasY (weight o) := by
  rw [← Radix16OddOutputRelation.y_repr]
  unfold Radix16OddOutputRelation.yRelation
  rw [lin_sub, lin_sub, HostModel.yp_eq, HostModel.yp_eq]
  have h : p[o.val] = lin (weight o) (Radix16.multiply (Radix16Slope.coeff s.lam)
      (Radix16Table.embed (Radix16OddOutputRelation.sub6 t.x out.x))) := by
    rw [show Radix16Table.embed (Radix16OddOutputRelation.sub6 t.x out.x) =
      Radix16OddTable.embed (Radix16OddOutputRelation.sub6 t.x out.x) from rfl, HostModel.product o]
    simpa only [Vector.getElem_ofFn] using congrArg (fun v : Vector (F circomPrime) 2 => v[o.val]) hp
  rw [h]

open Radix16OddState (lamValue xValue yValue) in
theorem y_iff (s : State (F circomPrime)) (t out : Radix16TablePoint.Table (F circomPrime))
    (hx : Radix16TablePoint.xValue out = xValue Radix16OddOutputRelation.finalState s)
    (hline : Radix16OddCache.cacheValue s.intercept =
      lamValue s*Radix16TablePoint.xValue t-Radix16TablePoint.yValue t) :
    Radix16Repr.fpValue (Radix16OddOutputRelation.yInteger s t out) = 0 ↔
      Radix16TablePoint.yValue out = yValue Radix16OddOutputRelation.finalState s := by
  simp only [Radix16OddOutputRelation.yInteger,Radix16Repr.fpValue_sub,Radix16Repr.fpValue_product]
  change lamValue s*(Radix16TablePoint.xValue t-Radix16TablePoint.xValue out)-
    Radix16TablePoint.yValue t-Radix16TablePoint.yValue out = 0 ↔ _
  rw [yValue,hline,← hx]
  constructor <;> intro h <;> linear_combination -h

end Solution.Secp256k1ScalarMulFixedBase.FinalHost

/-! ### Three-member final group: y-link (rotated, split 2^64), x-link (split 2^112), chord (split 2^176). -/

namespace Solution.Secp256k1ScalarMulFixedBase.FinalHost
open CoupledMod (K qvalue)
open TriProjection (lin)
open HostRotate (dot original)
open LazyBounds32 (Bounded)
open private CoupledMod.qEquation from Solution.Secp256k1ScalarMulFixedBase.CoupledRanges
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

abbrev xShift := Radix16FinalXRankTwoCertificate.shift
abbrev xMax := Radix16FinalXRankTwoCertificate.maxima
abbrev xBound := Radix16FinalXRankTwoCertificate.bound

def xLowW : Vector ℕ 16 := #v[1,65536,4294967296,0,0,0,0,0,0,0,0,0,0,0,0,0]
def xHighW : Vector ℕ 16 := #v[0,0,0,65536,4294967296,281474976710656,18446744073709551616,
  1208925819614629174706176,79228162514264337593543950336,5192296858534827628530496329220096,
  340282366920938463463374607431768211456,22300745198530623141535718272648361505980416,
  1461501637330902918203684832716283019655932542976,95780971304118053647396689196894323976171195136475136,
  6277101735386680763835789423207666416102355444464034512896,411376139330301510538742295639337626245683966408394965837152256]

def biasX (w : Vector ℕ 16) : K := ∑ i : Fin 16, (w[i.val] : K) * (xShift[i.val] : K)

abbrev xFullMax := 1503179718260838015977667822149050804679980067994475340448948459487064296759830469819
abbrev xLowMax := 2481682844243185520303291

theorem x_coefficient : ∀ i : Fin 16, original[i.val] = xLowW[i.val] + 2^32*xHighW[i.val] := by decide +kernel

theorem x_partition (v : Vector ℕ 16) : dot original v = dot xLowW v + 2^32*dot xHighW v := by
  unfold dot; rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw [x_coefficient i,Nat.add_mul,Nat.mul_assoc]

theorem x_numerical : dot original xMax ≤ xFullMax ∧ dot xLowW xMax ≤ xLowMax := by decide +kernel

theorem x_shift_facts : (∀ i : Fin 16, xBound[i.val] ≤ xShift[i.val]) ∧ P256 ∣ Sparse32.value (2^16 : ℕ) xShift :=
  ⟨Radix16FinalXRankTwoCertificate.numerical_bounds.1, Radix16FinalXRankTwoCertificate.numerical_bounds.2.2.2.2⟩

theorem x_max_eq (i : Fin 16) : xMax[i.val] = xBound[i.val] + xShift[i.val] := by
  simp only [xMax, Radix16FinalXRankTwoCertificate.maxima, Vector.getElem_ofFn]

private theorem orig' (v : Vector ℕ 16) : dot original v = Sparse32.value (2^16:ℕ) v := by
  unfold dot Sparse32.value
  apply Finset.sum_congr rfl;intro i _
  have h : ∀ i : Fin 16, original[i.val]=(2^16:ℕ)^i.val := by decide +kernel
  rw [h];ring

theorem x_decomp (x : Vector ℤ 16) (hx : Bounded x xBound) :
    ∃ E L H : ℕ, E = L + 2^32*H ∧ E ≤ xFullMax ∧ L ≤ xLowMax ∧
      lin original (x.map (Int.castRingHom K)) + biasX original = (E : K) ∧
      lin xLowW (x.map (Int.castRingHom K)) + biasX xLowW = (L : K) ∧
      (P256 ∣ E ↔ Radix16Repr.fpValue x = 0) := by
  let v : Vector ℕ 16 := Vector.ofFn fun i => (x[i.val] + (xShift[i.val] : ℤ)).toNat
  have hnn (i : Fin 16) : 0 ≤ x[i.val] + (xShift[i.val] : ℤ) := by
    have h1 := (abs_le.mp (hx i)).1
    have h2 : (xBound[i.val] : ℤ) ≤ (xShift[i.val] : ℤ) := by exact_mod_cast x_shift_facts.1 i
    linarith
  have hv (i : Fin 16) : ((v[i.val] : ℕ) : ℤ) = x[i.val] + (xShift[i.val] : ℤ) := by
    simp only [v, Vector.getElem_ofFn]
    exact Int.toNat_of_nonneg (hnn i)
  have hm (i : Fin 16) : v[i.val] ≤ xMax[i.val] := by
    have h := (abs_le.mp (hx i)).2
    have e := hv i
    rw [x_max_eq]
    omega
  have hlin (w : Vector ℕ 16) : lin w (x.map (Int.castRingHom K)) + biasX w = ((dot w v : ℕ) : K) := by
    unfold lin biasX dot
    rw [← Finset.sum_add_distrib]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    have e : ((v[i.val] : ℕ) : K) = ((x[i.val] + (xShift[i.val] : ℤ) : ℤ) : K) := by
      rw [← hv i]; simp
    simp only [Vector.getElem_map, Int.coe_castRingHom]
    rw [e]
    push_cast
    ring
  refine ⟨dot original v, dot xLowW v, dot xHighW v, x_partition v,
    (HostRotate.mono _ _ _ hm).trans x_numerical.1, (HostRotate.mono _ _ _ hm).trans x_numerical.2,
    hlin original, hlin xLowW, ?_⟩
  rw [orig']
  have hval : ((Sparse32.value (2^16:ℕ) v : ℕ) : ℤ) =
      Sparse32.value (2^16:ℤ) x + ((Sparse32.value (2^16:ℕ) xShift : ℕ) : ℤ) := by
    unfold Sparse32.value
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv i]
    ring
  obtain ⟨c, hc⟩ := x_shift_facts.2
  have hz : Radix16Repr.fpValue x = 0 ↔ (P256 : ℤ) ∣ Sparse32.value (2^16:ℤ) x := by
    unfold Radix16Repr.fpValue
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  rw [hz, ← Int.natCast_dvd_natCast, hval, hc]
  push_cast
  constructor
  · intro h
    exact (Int.dvd_add_left (Dvd.intro _ rfl : (P256:ℤ) ∣ (P256:ℤ) * (c:ℤ))).mp h
  · intro h
    exact Int.dvd_add h (Dvd.intro _ rfl)

abbrev cfgF := Radix16QuartetContracts.config Radix16BinaryOutputBridge.last

def c3value (eF lF eX lX eY lY : K) : K :=
  (lF + (2^32+977)*qvalue eF + 2^80*(lY + qvalue eY) + 2^144*(lX + (2^32+977)*qvalue eX)) / 2^176

def Ranges3 (eF lF eX lX eY lY : K) : Prop :=
  (qvalue eF).val < 2^56 ∧ (qvalue eX).val < 2^24 ∧ (qvalue eY).val < 2^51 ∧
    (c3value eF lF eX lX eY lY).val < 2^59

theorem tri_facts :
    cfgF.base = 2^176 ∧ cfgF.quotientBits = 56 ∧
    cfgF.lowMaximum + 2^176*cfgF.highMaximum < circomPrime*2^64 ∧
    P256*(2^56-1) < circomPrime*2^64 ∧
    xFullMax/P256 < 2^24 ∧ xFullMax < circomPrime*2^27 ∧ P256*(2^24-1) < circomPrime*2^27 ∧
    yFullMax/P256 < 2^51 ∧ yFullMax < circomPrime*2^54 ∧ P256*(2^51-1) < circomPrime*2^54 ∧
    cfgF.lowMaximum + (2^56-1)*(2^32+977) + 2^80*(yLowMax+(2^51-1)) +
      2^144*(xLowMax+(2^24-1)*(2^32+977)) < 2^176*2^59 ∧
    2^176*2^59 < circomPrime ∧ (2^56 : ℕ) < circomPrime ∧ cfgF.lowMaximum + 2^176*cfgF.highMaximum < P256*2^56 := by
  decide +kernel

private theorem cap {e t full : ℕ} (b q : ℕ) (he : e ≤ full) (hf : full < circomPrime*2^b) (ht : t < 2^q)
    (hq : P256*(2^q-1) < circomPrime*2^b) :
    |(e : ℤ) - (P256 : ℤ)*t| < (circomPrime : ℤ)*2^b := by
  have hpt : P256*t < circomPrime*2^b := by
    have : P256*t ≤ P256*(2^q-1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have he' : (e : ℤ) < (circomPrime : ℤ)*2^b := by exact_mod_cast (lt_of_le_of_lt he hf)
  have hpt' : (P256 : ℤ)*t < (circomPrime : ℤ)*2^b := by exact_mod_cast hpt
  have h0 : (0 : ℤ) ≤ (P256 : ℤ)*t := by positivity
  have h1 : (0 : ℤ) ≤ e := by positivity
  rw [abs_lt]
  constructor <;> linarith

private theorem zero_of_dvd_lt {k m x : ℤ} (hm : 0 < m) (hxm : m ≤ k) (h : k ∣ x) (hx : |x| < m) : x = 0 := by
  obtain ⟨y, rfl⟩ := h
  have h1 : |k * y| < k := lt_of_lt_of_le hx hxm
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le hm hxm)] at h1
  have hy : |y| < 1 := by nlinarith
  have hy0 : y = 0 := by rw [abs_lt] at hy; omega
  rw [hy0, mul_zero]

private theorem unpack3 (a b c : ℤ) (ha : |a| < 2^64) (hb : |b| < 2^27) (hc : |c| < 2^54)
    (h : (2^176 : ℤ) ∣ (circomPrime : ℤ)*((2^32+977)*(a + 2^144*b) + 2^80*c)) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have cop : IsCoprime (2^176 : ℤ) (circomPrime : ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    decide +kernel
  obtain ⟨z,hz⟩ := cop.dvd_of_dvd_mul_left h
  have hdiv : (2^80 : ℤ) ∣ (2^32+977)*a := by
    use 2^96*z - c - 2^64*(2^32+977)*b
    linear_combination hz
  have hu : IsCoprime (2^80 : ℤ) (2^32+977) := by
    apply IsCoprime.pow_left; apply Int.isCoprime_iff_gcd_eq_one.mpr
    decide +kernel
  have ha0 : a = 0 := zero_of_dvd_lt (by norm_num) (by norm_num) (hu.dvd_of_dvd_mul_left hdiv) ha
  rw [ha0] at hz
  have hdivc : (2^64 : ℤ) ∣ c := by
    use 2^32*z - (2^32+977)*b
    have h80 : (2^80 : ℤ) * (c + 2^64*(2^32+977)*b) = (2^80 : ℤ) * (2^96*z) := by
      linear_combination hz
    have h80' : c + 2^64*(2^32+977)*b = 2^96*z := mul_left_cancel₀ (by norm_num) h80
    linear_combination h80'
  have hc0 : c = 0 := zero_of_dvd_lt (by norm_num) (by norm_num) hdivc hc
  rw [hc0] at hz
  have hdivb : (2^32 : ℤ) ∣ (2^32+977)*b := by
    use z
    have h144 : (2^144 : ℤ) * ((2^32+977)*b) = (2^144 : ℤ) * (2^32*z) := by
      linear_combination hz
    exact mul_left_cancel₀ (by norm_num) h144
  have hub : IsCoprime (2^32 : ℤ) (2^32+977) := by
    apply IsCoprime.pow_left; apply Int.isCoprime_iff_gcd_eq_one.mpr
    decide +kernel
  have hb0 : b = 0 := zero_of_dvd_lt (by norm_num) (by norm_num) (hub.dvd_of_dvd_mul_left hdivb) hb
  exact ⟨ha0, hb0, hc0⟩

theorem triple (EF EX EY LF LX LY HF HX HY tF tX tY C : ℤ)
    (sF : EF = LF + 2^176*HF) (sX : EX = LX + 2^32*HX) (sY : EY = (2^32+977)*LY + 2^96*HY)
    (fF : (circomPrime : ℤ) ∣ EF - (P256 : ℤ)*tF) (fX : (circomPrime : ℤ) ∣ EX - (P256 : ℤ)*tX)
    (fY : (circomPrime : ℤ) ∣ EY - (P256 : ℤ)*tY)
    (bF : |EF - (P256 : ℤ)*tF| < (circomPrime : ℤ)*2^64) (bX : |EX - (P256 : ℤ)*tX| < (circomPrime : ℤ)*2^27)
    (bY : |EY - (P256 : ℤ)*tY| < (circomPrime : ℤ)*2^54)
    (hs : LF + (2^32+977)*tF + 2^80*(LY + tY) + 2^144*(LX + (2^32+977)*tX) = 2^176*C) :
    EF = (P256 : ℤ)*tF ∧ EX = (P256 : ℤ)*tX ∧ EY = (P256 : ℤ)*tY := by
  obtain ⟨a,na⟩ := fF
  obtain ⟨b,nb⟩ := fX
  obtain ⟨c,nc⟩ := fY
  have hp : (0 : ℤ) < circomPrime := by decide
  have bound {E Q k limit : ℤ} (h : E-(P256 : ℤ)*Q=(circomPrime : ℤ)*k)
      (h' : |E-(P256 : ℤ)*Q| < (circomPrime : ℤ)*limit) : |k| < limit := by
    rw [h,abs_mul,abs_of_pos hp] at h'
    exact lt_of_mul_lt_mul_left h' (le_of_lt hp)
  have hq : (P256 : ℤ) = 2^256-(2^32+977) := by decide
  have hd : (2^176 : ℤ) ∣ (circomPrime : ℤ)*((2^32+977)*(a + 2^144*b) + 2^80*c) := by
    use (2^32+977)*(C + HF + HX - 2^80*tF - 2^224*tX) + HY - 2^160*tY
    calc
      _ = (2^32+977)*((circomPrime : ℤ)*a) + 2^144*(2^32+977)*((circomPrime : ℤ)*b) + 2^80*((circomPrime : ℤ)*c) := by ring
      _ = _ := by rw [← na, ← nb, ← nc, sF, sX, sY, hq]; linear_combination (2^32+977)*hs
  obtain ⟨rfl,rfl,rfl⟩ := unpack3 a b c (bound na bF) (bound nb bX) (bound nc bY) hd
  simp only [mul_zero, sub_eq_zero] at na nb nc
  exact ⟨na, nb, nc⟩

theorem range_iff3 {LF HF EX LX HX EY LY HY : ℕ}
    (sX : EX = LX + 2^32*HX) (sY : EY = (2^32+977)*LY + 2^96*HY)
    (lF : LF ≤ cfgF.lowMaximum) (hF : HF ≤ cfgF.highMaximum)
    (eX : EX ≤ xFullMax) (lX : LX ≤ xLowMax) (eY : EY ≤ yFullMax) (lY : LY ≤ yLowMax) :
    Ranges3 ((LF + 2^176*HF : ℕ) : K) LF EX LX EY LY ↔
      P256 ∣ LF + 2^176*HF ∧ P256 ∣ EX ∧ P256 ∣ EY := by
  have tf := tri_facts
  obtain ⟨EF, sF⟩ : ∃ E, E = LF + 2^176*HF := ⟨_, rfl⟩
  rw [← sF]
  have eF : EF ≤ cfgF.lowMaximum + 2^176*cfgF.highMaximum := by
    have : 2^176*HF ≤ 2^176*cfgF.highMaximum := Nat.mul_le_mul_left _ hF
    omega
  let tF := (qvalue (EF : K)).val
  let tX := (qvalue (EX : K)).val
  let tY := (qvalue (EY : K)).val
  let c := (c3value (EF : K) LF EX LX EY LY).val
  let m : ℕ := LF + (2^32+977)*tF + 2^80*(LY + tY) + 2^144*(LX + (2^32+977)*tX)
  have heq : (m : K) = (2^176 : K)*(c : K) := by
    dsimp [m,tF,tX,tY,c]
    push_cast
    simp only [ZMod.natCast_zmod_val, c3value]
    field_simp [show (2:K) ≠ 0 from by decide] <;> ring
  have hmb (h1 : tF < 2^56) (h2 : tX < 2^24) (h3 : tY < 2^51) : m < 2^176*2^59 := by
    have cap := tf.2.2.2.2.2.2.2.2.2.2.1
    have a1 : (2^32+977)*tF ≤ (2^56-1)*(2^32+977) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have b2 : (2^32+977)*tX ≤ (2^24-1)*(2^32+977) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have a2 : 2^144*(LX + (2^32+977)*tX) ≤ 2^144*(xLowMax+(2^24-1)*(2^32+977)) :=
      Nat.mul_le_mul_left _ (by omega)
    have a3 : 2^80*(LY + tY) ≤ 2^80*(yLowMax+(2^51-1)) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [m]
    omega
  have hnat : 2^176*2^59 < circomPrime := tf.2.2.2.2.2.2.2.2.2.2.2.1
  constructor
  · rintro ⟨h1,h2,h3,hc⟩
    change tF < _ at h1
    change tX < _ at h2
    change tY < _ at h3
    change c < _ at hc
    have hn : m = 2^176*c := by
      apply Radix16SignedModulus.bounded_nat_eq
        ((hmb h1 h2 h3).trans hnat)
        ((Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 2^176)).trans hnat)
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using heq
    have bF := cap 64 56 eF tf.2.2.1 h1 tf.2.2.2.1
    have bX := cap 27 24 eX tf.2.2.2.2.2.1 h2 tf.2.2.2.2.2.2.1
    have bY := cap 54 51 eY tf.2.2.2.2.2.2.2.2.1 h3 tf.2.2.2.2.2.2.2.2.2.1
    have hp := triple (EF : ℤ) EX EY LF LX LY HF HX HY tF tX tY c
      (by exact_mod_cast sF) (by exact_mod_cast sX) (by exact_mod_cast sY)
      (CoupledMod.qEquation _) (CoupledMod.qEquation _) (CoupledMod.qEquation _) bF bX bY
      (by exact_mod_cast hn)
    exact ⟨⟨tF,by exact_mod_cast hp.1⟩,⟨tX,by exact_mod_cast hp.2.1⟩,⟨tY,by exact_mod_cast hp.2.2⟩⟩
  · rintro ⟨d₀,d₁,d₂⟩
    have hq₀ : EF/P256 < 2^56 := by
      have := tf.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact lt_of_le_of_lt (Nat.div_le_div_right eF) ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by
        rw [Nat.mul_comm]; exact this))
    have hq₁ : EX/P256 < 2^24 := lt_of_le_of_lt (Nat.div_le_div_right eX) tf.2.2.2.2.1
    have hq₂ : EY/P256 < 2^51 := lt_of_le_of_lt (Nat.div_le_div_right eY) tf.2.2.2.2.2.2.2.1
    have val (E : ℕ) (q : ℕ) (d : P256 ∣ E) (hq : E/P256 < 2^q) (hqn : (2^q : ℕ) < circomPrime) :
        (qvalue (E : K)).val = E/P256 := by
      have h := Radix16SignedModulus.quotient_roundtrip ModZero32.p_native_ne (Nat.div_mul_cancel d).symm
      rw [qvalue, h, ZMod.val_natCast_of_lt (hq.trans hqn)]
    have hv₀ : tF = EF/P256 := val EF 56 d₀ hq₀ tf.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hv₁ : tX = EX/P256 := val EX 24 d₁ hq₁ (by decide)
    have hv₂ : tY = EY/P256 := val EY 51 d₂ hq₂ (by decide)
    have et₀ : tF*P256 = EF := by rw [hv₀]; exact Nat.div_mul_cancel d₀
    have et₁ : tX*P256 = EX := by rw [hv₁]; exact Nat.div_mul_cancel d₁
    have et₂ : tY*P256 = EY := by rw [hv₂]; exact Nat.div_mul_cancel d₂
    have ht₀ : tF < 2^56 := by rw [hv₀]; exact hq₀
    have ht₁ : tX < 2^24 := by rw [hv₁]; exact hq₁
    have ht₂ : tY < 2^51 := by rw [hv₂]; exact hq₂
    have hdiv : 2^176 ∣ m := by
      have hm : (2^32+977)*(m : ℤ) = 2^176*((2^32+977)*(2^80*(tF:ℤ)+2^224*(tX:ℤ)-(HF:ℤ)-(HX:ℤ))+2^160*(tY:ℤ)-(HY:ℤ)) := by
        dsimp only [m]; push_cast
        have r₀ : (tF:ℤ)*(P256:ℤ) = (LF:ℤ)+2^176*(HF:ℤ) := by exact_mod_cast (et₀.trans sF)
        have r₁ : (tX:ℤ)*(P256:ℤ) = (LX:ℤ)+2^32*(HX:ℤ) := by exact_mod_cast (et₁.trans sX)
        have r₂ : (tY:ℤ)*(P256:ℤ) = (2^32+977)*(LY:ℤ)+2^96*(HY:ℤ) := by exact_mod_cast (et₂.trans sY)
        rw [show (P256:ℤ) = 2^256-(2^32+977) from by decide] at r₀ r₁ r₂
        linear_combination -(2^32+977)*r₀-(2^144)*(2^32+977)*r₁-(2^80)*r₂
      have hu : IsCoprime (2^176 : ℤ) (2^32+977) := by
        apply IsCoprime.pow_left; apply Int.isCoprime_iff_gcd_eq_one.mpr
        decide +kernel
      exact_mod_cast (show (2^176 : ℤ) ∣ (m:ℤ) from hu.dvd_of_dvd_mul_left ⟨_,hm⟩)
    have hmc : m/2^176 < 2^59 := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      simpa only [Nat.mul_comm] using hmb ht₀ ht₁ ht₂
    have hcf : ((m/2^176:ℕ):K) = (c:K) := by
      apply mul_left_cancel₀ (show (2^176:K) ≠ 0 from by decide)
      rw [← heq]
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:K)) (Nat.mul_div_cancel' hdiv)
    have hcv : m/2^176 = c := Radix16SignedModulus.bounded_nat_eq
      (hmc.trans (by decide)) (ZMod.val_lt _) hcf
    refine ⟨ht₀, ht₁, ht₂, ?_⟩
    change c < _
    rw [← hcv]
    exact hmc

end Solution.Secp256k1ScalarMulFixedBase.FinalHost

namespace Solution.Secp256k1ScalarMulFixedBase.FinalHost
open CoupledMod (K qvalue)
open TriProjection (lin)
open HostRotate (original rotated lowPart)
open LazyBounds32 (Bounded)
open Radix16BinaryDescriptor (StrongBounds)
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

theorem final_iff3 (input : Radix16OddState.Inputs (F circomPrime)) (lam : BigInt 16 (F circomPrime))
    (hs : StrongBounds Radix16BinaryOutputBridge.root input.state)
    (ht : Radix16TablePoint.Bounds input.table) (hl : BigInt.Normalized 16 lam)
    (xz : Vector ℤ 16) (hxz : Bounded xz xBound) (yz : Vector ℤ 16) (hyz : Bounded yz Radix16EndpointBounds.finalBound) :
    Ranges3
      ((Radix16OddBaseRelation.relation input lam)[0]'(by decide) +
        (Radix16SignedShift.offset16 (Radix16BinaryCertificates.params Radix16BinaryOutputBridge.last))[0]'(by decide))
      ((Radix16OddBaseRelation.relation input lam)[1]'(by decide) +
        (Radix16SignedShift.offset16 (Radix16BinaryCertificates.params Radix16BinaryOutputBridge.last))[1]'(by decide))
      (lin original (xz.map (Int.castRingHom K)) + biasX original)
      (lin xLowW (xz.map (Int.castRingHom K)) + biasX xLowW)
      (lin rotated (yz.map (Int.castRingHom K)) + biasY rotated)
      (lin lowPart (yz.map (Int.castRingHom K)) + biasY lowPart) ↔
    Radix16SignedShift.Spec (Radix16BinaryCertificates.config Radix16BinaryOutputBridge.last)
      (Radix16SignedShift.offset16 (Radix16BinaryCertificates.params Radix16BinaryOutputBridge.last))
      (Radix16OddBaseRelation.relation input lam) ∧
      Radix16Repr.fpValue xz = 0 ∧ Radix16Repr.fpValue yz = 0 := by
  have ch := Radix16BinaryOutputBridge.children
  have ha : StrongBounds Radix16BinaryProductBounds.leftState[Radix16BinaryOutputBridge.last.val] input.state := by
    rw [ch.1]; exact hs
  have hb : StrongBounds Radix16BinaryProductBounds.rightState[Radix16BinaryOutputBridge.last.val]
      (Radix16OddInit.state input.table) := by
    rw [ch.2.1]; exact Radix16BinaryStateAdapters.leaf_bounds _ ht
  have ho : Radix16QuartetContracts.NeedsOrigin Radix16BinaryOutputBridge.last input.state
      (Radix16OddInit.state input.table) := fun h => absurd h (by decide)
  obtain ⟨L,H,hL,hH,h0,h1⟩ := HostDecomp.merge_decomp Radix16BinaryOutputBridge.last ch.2.2 _ _ lam ha hb ho hl
  obtain ⟨EX,LX,HX,hsx,hex,hlx,px0,px1,pxiff⟩ := x_decomp xz hxz
  obtain ⟨EY,LY,HY,hsy,hey,hly,py0,py1,pyiff⟩ := y_decomp yz hyz
  rw [Radix16BinaryCondRelation.relation_eq] at h0 h1
  rw [← config_last, ← params_last]
  have e0 : (Radix16OddBaseRelation.relation input lam)[0]'(by decide) +
      (Radix16SignedShift.offset16 (Radix16QuartetContracts.params Radix16BinaryOutputBridge.last))[0]'(by decide) =
      ((L+2^176*H : ℕ) : F circomPrime) := by
    rw [← h0]; simp only [Radix16SignedShift.shiftedValue, Vector.getElem_ofFn]
  have e1 : (Radix16OddBaseRelation.relation input lam)[1]'(by decide) +
      (Radix16SignedShift.offset16 (Radix16QuartetContracts.params Radix16BinaryOutputBridge.last))[1]'(by decide) =
      (L : F circomPrime) := by
    rw [← h1]; simp only [Radix16SignedShift.shiftedValue, Vector.getElem_ofFn]
  rw [e0, e1, px0, px1, py0, py1, range_iff3 hsx hsy hL hH hex hlx hey hly]
  have hb' := tri_facts.1
  have hm := Radix16SignedModulus.ranges_iff (Radix16QuartetContracts.config Radix16BinaryOutputBridge.last)
    (Radix16SignedShift.shiftedValue (Radix16QuartetContracts.config Radix16BinaryOutputBridge.last)
      (Radix16SignedShift.offset16 (Radix16QuartetContracts.params Radix16BinaryOutputBridge.last))
      (Radix16OddBaseRelation.relation input lam))
    L H hL hH (by rw [h0, hb']) h1
  rw [Radix16SignedShift.Spec, hm, hb']
  exact and_congr Iff.rfl (and_congr pxiff pyiff)

open Radix16OddState (xValue) in
theorem x_iff (s : Radix16OddState.State (F circomPrime)) (out : Radix16TablePoint.Table (F circomPrime)) :
    Radix16Repr.fpValue (Radix16OddOutputRelation.xInteger s out) = 0 ↔
      Radix16TablePoint.xValue out = xValue Radix16OddOutputRelation.finalState s := by
  simp only [Radix16OddOutputRelation.xInteger,Radix16Repr.fpValue_sub,sub_eq_zero]
  exact eq_comm

end Solution.Secp256k1ScalarMulFixedBase.FinalHost
