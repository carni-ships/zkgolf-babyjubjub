import Solution.Secp256k1ScalarMul.TableFreeCanon
namespace Solution.Secp256k1ScalarMul.TableFreeEntry
open TableFreeDonor (K)
open Specs.ShortWeierstrass Specs.Secp256k1
abbrev Inputs := TableFreeAdd.Inputs
structure Out (F : Type) where
  pos : FlaggedPoint F
  neg : FlaggedPoint F
  lo : Emu F
  deriving ProvableStruct
def S (i : Inputs K) (o : Out K) :=
  let g := add curve (decodePoint i.p.point) (decodePoint i.other.point)
  (TableFreeCanon.Good o.pos ∧ decodePoint o.pos=g) ∧ (TableFreeCanon.Good o.neg ∧ decodePoint o.neg=GLVBuildTable.negGP g) ∧
  (TableFreeSwap.exact i.p → TableFreeSwap.exact i.other → XHalves.HalvesOf o.pos.x o.lo)

lemma secp_y_ne_zero {x y : Specs.Secp256k1.Fp} (hcurve : y ^ 2 = x ^ 3 + 7) : y ≠ 0 :=
  ProofBlocker.noOrderTwo ⟨x, y⟩ (by simpa [Specs.ShortWeierstrass.OnCurve, Specs.Secp256k1.curve] using hcurve)

end Solution.Secp256k1ScalarMul.TableFreeEntry

namespace Solution.Secp256k1ScalarMul.TableFreeCanonNoXBitsMux
open TableFreeDonor (K)
open PatTable GLVBuildTable
set_option maxRecDepth 16000
set_option maxHeartbeats 250000

structure Inputs (F : Type) where
  P : FlaggedPoint F
  b0 : fields limbBits F
  qIsInf : F
  pNegY : Emu F
  deriving ProvableStruct

def Assump (i : Inputs K) : Prop :=
  TableFreeCanonNoX.GoodX i.P ∧
  IsBool i.qIsInf ∧
  (i.P.isInf = 1 → i.qIsInf = 0) ∧
  (i.P.isInf = 0 → decodeFe i.P.y ≠ 0) ∧
  (∀ k : Fin limbBits, IsBool (i.b0[k.val]'k.isLt)) ∧
  (i.qIsInf = 0 → i.P.isInf = 0 →
    ∑ k : Fin limbBits, (i.b0[k.val]'k.isLt).val * 2 ^ k.val = (i.P.y[0]'(by decide)).val) ∧
  Fe.Valid i.pNegY ∧ (i.qIsInf = 1 → decodeFe i.pNegY = -decodeFe i.P.y)

def Spec (i : Inputs K) (o : TableFreeCanon.Out K) : Prop :=
  (TableFreeCanon.Good o.pos ∧ decodePoint o.pos = decodePoint i.P) ∧
  (TableFreeCanon.Good o.neg ∧ decodePoint o.neg = negGP (decodePoint i.P)) ∧
  o.pos.x = i.P.x ∧ o.pos.y = i.P.y ∧ o.pos.isInf = i.P.isInf

def zeroConst : Var Emu K := emuConst 0
private lemma valid_zero : Fe.Valid (emuOfNat 0 : Emu K) := by
  exact ⟨fun i => by fin_cases i <;> decide, by decide⟩
def main (i : Var Inputs K) : Circuit K (Var TableFreeCanon.Out K) := do
  let skip := i.P.isInf + i.qIsInf
  let ny ← subcircuit NegYFromBits.circuit ⟨i.P.y, i.b0, skip⟩
  let negY ← subcircuit (Mux.circuit (M := Emu)) { selector := skip, ifTrue := i.pNegY, ifFalse := ny }
  return ⟨i.P, withY i.P negY⟩

instance elaborated : ElaboratedCircuit K Inputs TableFreeCanon.Out main := by
  unfold main; elaborate_circuit

private lemma ha : NegYFromBits.circuit.Assumptions = NegYFromBits.Assumptions := rfl
private lemma hs : NegYFromBits.circuit.Spec = NegYFromBits.Spec := rfl
private lemma hn : NegYFromBits.circuit.channelsWithRequirements = [] := rfl
private lemma ma : (Mux.circuit (M := Emu)).Assumptions = Mux.Assumptions := rfl
private lemma ms : (Mux.circuit (M := Emu)).Spec = Mux.Spec := rfl
private lemma mn : (Mux.circuit (M := Emu)).channelsWithRequirements = [] := rfl

private lemma skip_bool {a b : K} (ha : IsBool a) (hb : IsBool b) (himp : a = 1 → b = 0) :
    IsBool (a + b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left; simp
  · right; simp
  · right; simp
  · exact absurd (himp rfl) zero_ne_one.symm

attribute [local irreducible] NegYFromBits.circuit Mux.circuit

private lemma post (P : FlaggedPoint K) (b0 : fields limbBits K) (qInf : K) (pNegY ny negY : Emu K)
    (h : Assump ⟨P, b0, qInf, pNegY⟩)
    (hng : NegYFromBits.Assumptions ⟨P.y, b0, P.isInf + qInf⟩ → NegYFromBits.Spec ⟨P.y, b0, P.isInf + qInf⟩ ny)
    (hneg : negY = if P.isInf + qInf = 1 then pNegY else ny) :
    Spec ⟨P, b0, qInf, pNegY⟩ ⟨P, valueFP P.x negY P.isInf⟩ := by
  obtain ⟨⟨hV, hx0⟩, hqb, hno11, hynz, hbB, hbS, hpv, hpneg⟩ := h
  dsimp only at hV hx0 hqb hno11 hynz hbB hbS hpv hpneg
  have hsb : IsBool (P.isInf + qInf) := skip_bool hV.1 hqb hno11
  have hneg_assump : NegYFromBits.Assumptions ⟨P.y, b0, P.isInf + qInf⟩ := by
    refine ⟨hsb, hV.2.2.1, ?_, fun _ => hbB, ?_⟩
    · intro hs0
      dsimp only at hs0
      have hP0 : P.isInf = 0 := by
        rcases hV.1 with h0 | h1
        · exact h0
        · rw [h1, hno11 h1, add_zero] at hs0; exact absurd hs0 one_ne_zero
      exact hynz hP0
    · intro hs0
      dsimp only at hs0
      have hP0 : P.isInf = 0 := by
        rcases hV.1 with h0 | h1
        · exact h0
        · rw [h1, hno11 h1, add_zero] at hs0; exact absurd hs0 one_ne_zero
      have hq0 : qInf = 0 := by rw [hP0, zero_add] at hs0; exact hs0
      exact hbS hq0 hP0
  have ng := hng hneg_assump
  have hneg_valid : Fe.Valid negY := by
    by_cases hs1 : P.isInf + qInf = 1
    · rw [hneg, if_pos hs1]; exact hpv
    · rw [hneg, if_neg hs1]
      have hs0 : P.isInf + qInf = 0 := by rcases hsb with h0 | h1; exact h0; exact absurd h1 hs1
      exact (ng.1 hs0).1
  have hx0d : P.isInf = 1 → decodeFe P.x = 0 := fun h1 => by rw [hx0 h1, PatTable.decode_zero]
  have nc : (valueFP P.x negY P.isInf).Valid ∧ decodePoint (valueFP P.x negY P.isInf) = GLVBuildTable.negGP (decodePoint P) := by
    by_cases hP1 : P.isInf = 1
    · refine ⟨⟨hV.1, hV.2.1, hneg_valid, fun h0 => absurd (h0.symm.trans hP1) zero_ne_one⟩, ?_⟩
      change decodePoint ⟨P.x, negY, P.isInf⟩ = _
      rw [CompleteAdd.decodePoint_of_isInf (p := ⟨P.x, negY, P.isInf⟩) hP1, CompleteAdd.decodePoint_of_isInf hP1]
      rfl
    · have hP0 : P.isInf = 0 := by rcases hV.1 with h0 | h1; exact h0; exact absurd h1 hP1
      have hneg_val : decodeFe negY = -decodeFe P.y := by
        by_cases hq1 : qInf = 1
        · rw [hneg, if_pos (by simp [hP0, hq1])]; exact hpneg hq1
        · have hq0 : qInf = 0 := by rcases hqb with h0 | h1; exact h0; exact absurd h1 hq1
          rw [hneg, if_neg (by simp [hP0, hq0]), (ng.1 (by simp [hP0, hq0])).2]
      exact neg_valueFP hV hneg_valid hneg_val
  exact ⟨⟨⟨hV, hx0d⟩, rfl⟩, ⟨⟨nc.1, hx0d⟩, nc.2⟩, rfl, rfl, rfl⟩

lemma soundness : Soundness K main Assump Spec := by
  intro n e i z he h hh
  subst z; rcases i with ⟨⟨x, y, f⟩, b0, qInf, pNegY⟩
  rw [← elaborated.output_eq]
  simp only [main, withY, ha, hs, hn, ma, ms, mn, Mux.Assumptions, Mux.Spec, circuit_norm] at hh ⊢
  simp only [circuit_norm] at h
  have hsb : IsBool (Expression.eval e f + Expression.eval e qInf) :=
    skip_bool h.1.1.1 h.2.1 h.2.2.1
  exact post _ _ _ _ _ _ h hh.1 (hh.2 hsb)

lemma completeness : Completeness K main Assump := by
  intro n e i hh z he h
  subst z; rcases i with ⟨⟨x, y, f⟩, b0, qInf, pNegY⟩
  simp only [main, withY, ha, hs, ma, ms, Mux.Assumptions, Mux.Spec, circuit_norm] at hh ⊢
  simp only [circuit_norm] at h
  have hsb : IsBool (Expression.eval e.toEnvironment f + Expression.eval e.toEnvironment qInf) :=
    skip_bool h.1.1.1 h.2.1 h.2.2.1
  refine ⟨⟨hsb, h.1.1.2.2.1, ?_, fun _ => h.2.2.2.2.1, ?_⟩, hsb⟩
  · intro hs0
    dsimp only at h hs0
    have hP0 : Expression.eval e.toEnvironment f = 0 := by
      rcases h.1.1.1 with h0 | h1
      · exact h0
      · dsimp only at h1
        have hq0 : Expression.eval e.toEnvironment qInf = 0 := h.2.2.1 h1
        rw [h1, hq0, add_zero] at hs0; exact absurd hs0 one_ne_zero
    exact h.2.2.2.1 hP0
  · intro hs0
    dsimp only at h hs0
    have hP0 : Expression.eval e.toEnvironment f = 0 := by
      rcases h.1.1.1 with h0 | h1
      · exact h0
      · dsimp only at h1
        have hq0 : Expression.eval e.toEnvironment qInf = 0 := h.2.2.1 h1
        rw [h1, hq0, add_zero] at hs0; exact absurd hs0 one_ne_zero
    have hq0 : Expression.eval e.toEnvironment qInf = 0 := by rw [hP0, zero_add] at hs0; exact hs0
    exact h.2.2.2.2.2.1 hq0 hP0

def circuit : FormalCircuit K Inputs TableFreeCanon.Out where
  main; elaborated; Assumptions := Assump; Spec; soundness; completeness
  requirementsChannelsLawful := by
    intro i n; refine ⟨?_, ?_, ?_⟩
    · simp only [main, mn, hn, circuit_norm, seval]
    · intro ch hc; simp only [main, circuit_norm, seval] at hc
    · intro e h; simp only [main, circuit_norm, seval]

end Solution.Secp256k1ScalarMul.TableFreeCanonNoXBitsMux

section
namespace Solution.Secp256k1ScalarMul.TableFreePairEntry
open TableFreeDonor (K)
open Specs.ShortWeierstrass Specs.Secp256k1
set_option maxHeartbeats 800000
structure PairInputs (F : Type) where
  base : TableFreePairAdd.Inputs F
  pNegY : Emu F
  deriving ProvableStruct
abbrev Inputs := PairInputs
structure Out (F : Type) where
  r1 : TableFreeEntry.Out F
  r2 : TableFreeEntry.Out F
  deriving ProvableStruct
def A (i : Inputs K) : Prop :=
  TableFreePairAdd.A i.base ∧
  i.base.p.point.isInf = 0 ∧
  Fe.Valid i.pNegY ∧
  decodeFe i.pNegY = -decodeFe i.base.p.point.y
def S (i : Inputs K) (o : Out K) :=
  TableFreeEntry.S (TableFreePairAdd.in1 i.base) o.r1 ∧ TableFreeEntry.S (TableFreePairAdd.in2 i.base) o.r2
noncomputable def main (i : Var Inputs K) : Circuit K (Var Out K) := do
  let p ← subcircuit TableFreePairAdd.circuit i.base
  let c1 ← subcircuit TableFreeCanonNoXBitsMux.circuit ⟨p.o1.P, p.o1b0, i.base.q1.point.isInf, i.pNegY⟩
  let c2 ← subcircuit TableFreeCanonNoXBitsMux.circuit ⟨p.o2.P, p.o2b0, i.base.q2.point.isInf, i.pNegY⟩
  return ⟨⟨c1.pos,c1.neg,p.o1.lo⟩,⟨c2.pos,c2.neg,p.o2.lo⟩⟩
noncomputable instance elaborated : ElaboratedCircuit K Inputs Out main := by unfold main;elaborate_circuit
private lemma aa : TableFreePairAdd.circuit.Assumptions=TableFreePairAdd.A := rfl
private lemma as_ : TableFreePairAdd.circuit.Spec=TableFreePairAdd.S := rfl
private lemma an : TableFreePairAdd.circuit.channelsWithRequirements=[] := rfl
private lemma ca : TableFreeCanonNoXBitsMux.circuit.Assumptions=TableFreeCanonNoXBitsMux.Assump := rfl
private lemma cs : TableFreeCanonNoXBitsMux.circuit.Spec=TableFreeCanonNoXBitsMux.Spec := rfl
private lemma cn : TableFreeCanonNoXBitsMux.circuit.channelsWithRequirements=[] := rfl
private lemma evO1P (e : Environment K) (v : Var TableFreePairAdd.Out K) : ProvableStruct.eval e v.o1.P=(ProvableStruct.eval e v).o1.P := by rcases v with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩;simp only [circuit_norm]
private lemma evO2P (e : Environment K) (v : Var TableFreePairAdd.Out K) : ProvableStruct.eval e v.o2.P=(ProvableStruct.eval e v).o2.P := by rcases v with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩;simp only [circuit_norm]
private lemma evO1L (e : Environment K) (v : Var TableFreePairAdd.Out K) : Vector.map (Expression.eval e) v.o1.lo=(ProvableStruct.eval e v).o1.lo := by rcases v with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩;simp only [circuit_norm]
private lemma evO2L (e : Environment K) (v : Var TableFreePairAdd.Out K) : Vector.map (Expression.eval e) v.o2.lo=(ProvableStruct.eval e v).o2.lo := by rcases v with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩;simp only [circuit_norm]
private lemma evO1B0 (e : Environment K) (v : Var TableFreePairAdd.Out K) : Vector.map (Expression.eval e) v.o1b0=(ProvableStruct.eval e v).o1b0 := by rcases v with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩;simp only [circuit_norm]
private lemma evO2B0 (e : Environment K) (v : Var TableFreePairAdd.Out K) : Vector.map (Expression.eval e) v.o2b0=(ProvableStruct.eval e v).o2b0 := by rcases v with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩;simp only [circuit_norm]
private lemma evPos (e : Environment K) (v : Var TableFreeCanon.Out K) : ProvableStruct.eval e v.pos=(ProvableStruct.eval e v).pos := by cases v;simp only [circuit_norm]
private lemma evNeg (e : Environment K) (v : Var TableFreeCanon.Out K) : ProvableStruct.eval e v.neg=(ProvableStruct.eval e v).neg := by cases v;simp only [circuit_norm]
private lemma halves_of_canon {P : FlaggedPoint K} {lo : Emu K}
    (hl : XHalves.HalvesOf (if P.isInf = 1 then emuOfNat 0 else P.x) lo)
    (hx0 : P.isInf = 1 → P.x = emuOfNat 0) : XHalves.HalvesOf P.x lo := by
  by_cases h1 : P.isInf = 1
  · rw [if_pos h1] at hl; rw [hx0 h1]; exact hl
  · rw [if_neg h1] at hl; exact hl
private lemma add_qInf_eq {P Q R : FlaggedPoint K}
    (hP0 : P.isInf = 0) (hQ1 : Q.isInf = 1)
    (hRP : decodePoint R = add curve (decodePoint P) (decodePoint Q))
    (hRb : IsBool R.isInf) :
    R.isInf = 0 ∧ decodeFe R.y = decodeFe P.y := by
  have hQz : decodePoint Q = .infinity := CompleteAdd.decodePoint_of_isInf hQ1
  rw [hQz, show add curve (decodePoint P) .infinity = decodePoint P from by
    cases decodePoint P <;> rfl] at hRP
  have hPs : decodePoint P = .affine { x := decodeFe P.x, y := decodeFe P.y } :=
    CompleteAdd.decodePoint_of_finite hP0
  rw [hPs] at hRP
  have hR0 : R.isInf = 0 := by
    rcases hRb with h0 | h1
    · exact h0
    · rw [CompleteAdd.decodePoint_of_isInf h1] at hRP
      cases hRP
  refine ⟨hR0, ?_⟩
  rw [CompleteAdd.decodePoint_of_finite hR0] at hRP
  exact congrArg (fun p => match p with | .affine q => q.y | .infinity => 0) hRP

attribute [local irreducible] TableFreePairAdd.circuit TableFreeCanonNoXBitsMux.circuit TableFreePairAdd.elaborated TableFreePairAdd.A TableFreePairAdd.S
private lemma evBase (e : Environment K) (v : Var Inputs K) : ProvableStruct.eval e v.base = (ProvableStruct.eval e v).base := by cases v; simp only [circuit_norm]
private lemma evPNegY (e : Environment K) (v : Var Inputs K) : Vector.map (Expression.eval e) v.pNegY = (ProvableStruct.eval e v).pNegY := by cases v; simp only [circuit_norm]

private lemma canon_assump {P Q R : FlaggedPoint K} {b0 : fields limbBits K} {pNegY : Emu K}
    (hP0 : P.isInf = 0) (hQb : IsBool Q.isInf)
    (hpv : Fe.Valid pNegY) (hpd : decodeFe pNegY = -decodeFe P.y)
    (hR : R.Valid) (hRx : R.isInf = 1 → R.x = emuOfNat 0)
    (hRP : decodePoint R = add curve (decodePoint P) (decodePoint Q))
    (hbB : ∀ k : Fin limbBits, IsBool (b0[k.val]'k.isLt))
    (hbS : Q.isInf = 0 → ∑ k : Fin limbBits, (b0[k.val]'k.isLt).val * 2 ^ k.val = (R.y[0]'(by decide)).val) :
    TableFreeCanonNoXBitsMux.Assump ⟨R, b0, Q.isInf, pNegY⟩ := by
  refine ⟨⟨hR, hRx⟩, hQb, ?_,
    fun h0 => ProofBlocker.noOrderTwo _ (hR.2.2.2 h0), hbB, fun hq0 _ => hbS hq0, ?_⟩
  · intro h1
    rcases hQb with hq0 | hq1
    · exact hq0
    · have := (add_qInf_eq hP0 hq1 hRP hR.1).1
      rw [h1] at this; exact absurd this one_ne_zero
  · exact ⟨hpv, fun hq1 => hpd.trans (congrArg Neg.neg (add_qInf_eq hP0 hq1 hRP hR.1).2.symm)⟩

private lemma q1_bool {b : TableFreePairAdd.Inputs K} (hb : TableFreePairAdd.A b) : IsBool b.q1.point.isInf := by
  unfold TableFreePairAdd.A at hb; exact hb.1.1.2.1.1
private lemma q2_bool {b : TableFreePairAdd.Inputs K} (hb : TableFreePairAdd.A b) : IsBool b.q2.point.isInf := by
  unfold TableFreePairAdd.A at hb; exact hb.2.1.1.2.1.1
private lemma evFPPt (e : Environment K) (v : Var TableFreeSwap.Pt K) : ProvableStruct.eval e v.point = (ProvableStruct.eval e v).point := by rcases v with ⟨⟨_,_,_⟩,_⟩; simp only [circuit_norm]

lemma soundness : Soundness K main A S := by
  intro n e i z he h hh; subst z
  rw [← elaborated.output_eq]
  rcases i with ⟨⟨p, q1, q2⟩, pNegY⟩
  simp only [main, aa, as_, an, ca, cs, cn, evO1P, evO2P, evO1L, evO2L, evO1B0, evO2B0, evPos, evNeg, circuit_norm] at hh ⊢
  dsimp only [A] at h
  simp only [circuit_norm] at h
  obtain ⟨hbase, hp0, hpv, hpd⟩ := h
  have hs := hh.1 hbase
  unfold TableFreePairAdd.S at hs
  obtain ⟨ha1, ha2, hb1B, hb1S, hb2B, hb2S⟩ := hs
  have h1 := canon_assump (P := (ProvableStruct.eval e p).point) (Q := (ProvableStruct.eval e q1).point) hp0 (q1_bool hbase) hpv hpd ha1.1.1 ha1.2.2 ha1.1.2.1 hb1B hb1S
  have h2 := canon_assump (P := (ProvableStruct.eval e p).point) (Q := (ProvableStruct.eval e q2).point) hp0 (q2_bool hbase) hpv hpd ha2.1.1 ha2.2.2 ha2.1.2.1 hb2B hb2S
  rw [← evFPPt e q1] at h1; rw [← evFPPt e q2] at h2
  have hc1 := hh.2.1 h1
  have hc2 := hh.2.2 h2
  refine ⟨⟨⟨hc1.1.1, hc1.1.2.trans ha1.1.2.1⟩, ⟨hc1.2.1.1, hc1.2.1.2.trans (congrArg GLVBuildTable.negGP ha1.1.2.1)⟩, fun hp hq => ?_⟩,
    ⟨⟨hc2.1.1, hc2.1.2.trans ha2.1.2.1⟩, ⟨hc2.2.1.1, hc2.2.1.2.trans (congrArg GLVBuildTable.negGP ha2.1.2.1)⟩, fun hp hq => ?_⟩⟩
  · rw [hc1.2.2.1]; exact halves_of_canon (ha1.2.1 hp hq) ha1.2.2
  · rw [hc2.2.2.1]; exact halves_of_canon (ha2.2.1 hp hq) ha2.2.2

lemma completeness : Completeness K main A := by
  intro n e i hh z he h; subst z
  rcases i with ⟨⟨p, q1, q2⟩, pNegY⟩
  simp only [main, aa, as_, ca, cs, evO1P, evO2P, evO1B0, evO2B0, circuit_norm] at hh ⊢
  dsimp only [A] at h
  simp only [circuit_norm] at h
  obtain ⟨hbase, hp0, hpv, hpd⟩ := h
  have hs := hh.1 hbase
  unfold TableFreePairAdd.S at hs
  obtain ⟨ha1, ha2, hb1B, hb1S, hb2B, hb2S⟩ := hs
  have h1 := canon_assump (P := (ProvableStruct.eval e.toEnvironment p).point) (Q := (ProvableStruct.eval e.toEnvironment q1).point) hp0 (q1_bool hbase) hpv hpd ha1.1.1 ha1.2.2 ha1.1.2.1 hb1B hb1S
  have h2 := canon_assump (P := (ProvableStruct.eval e.toEnvironment p).point) (Q := (ProvableStruct.eval e.toEnvironment q2).point) hp0 (q2_bool hbase) hpv hpd ha2.1.1 ha2.2.2 ha2.1.2.1 hb2B hb2S
  rw [← evFPPt e.toEnvironment q1] at h1; rw [← evFPPt e.toEnvironment q2] at h2
  exact ⟨hbase, h1, h2⟩

noncomputable def circuit : FormalCircuit K Inputs Out where
  main;elaborated;Assumptions := A;Spec := S;soundness;completeness
  requirementsChannelsLawful := by
    intro i n;refine ⟨?_,?_,?_⟩
    · simp only [main,cn,an,circuit_norm,seval]
    · intro ch hc;simp only [main,circuit_norm,seval] at hc
    · intro e h;simp only [main,circuit_norm,seval]
end Solution.Secp256k1ScalarMul.TableFreePairEntry
end
