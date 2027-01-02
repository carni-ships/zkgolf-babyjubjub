import Solution.Secp256k1ScalarMul.TableFreeAssemblyTraits
import Solution.Secp256k1ScalarMul.TableFreeSwapTraits
import Solution.Secp256k1ScalarMul.TableFreePatternCost
import Solution.Secp256k1ScalarMul.XHalvesGadget

section
namespace Solution.Secp256k1ScalarMul.TableFreePattern
open TableFreeDonor (K)
open EndoPattern Solution.Secp256k1ScalarMulFixedBase.LazyVar Challenge.CostR1CS Cost Challenge.WitgenIR TableFreeCW
set_option maxRecDepth 15000
set_option maxHeartbeats 250000
theorem shape (i : Var Inp K) (hi : EndoPattern.AffineInput i.raw) (hpy : AffineW i.pNegY) (hqy : AffineW i.qNegY) : IsR1CSCirc (main i) := by
  unfold main
  have hp : EndoPairBase.AffineInput (pInput i.raw) := ⟨hi.2.r0,hi.2.r1.1⟩
  have hq : EndoPairBase.AffineInput (qInput i.raw) := ⟨hi.2.r2,hi.2.r3.1⟩
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (circuit:=EndoPairBase.Bytes.circuit) (EndoPairBase.Bytes.shape _ hp hpy)) fun np=>?_
  let p:=EndoPairBase.Bytes.circuit.output ⟨pInput i.raw, i.pNegY⟩ np
  have hpp:=EndoPairBase.Bytes.aff ⟨pInput i.raw, i.pNegY⟩ np hp hpy
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (circuit:=EndoPairBase.Bytes.circuit) (EndoPairBase.Bytes.shape _ hq hqy)) fun nq=>?_
  let q:=EndoPairBase.Bytes.circuit.output ⟨qInput i.raw, i.qNegY⟩ nq
  have hqq:=EndoPairBase.Bytes.aff ⟨qInput i.raw, i.qNegY⟩ nq hq hqy
  refine IsR1CSCirc.bind_out (MulCell.shape_call _ hi.1.sign2 hi.1.sign3) fun nz=>?_
  let z:=(subcircuit MulCell.circuit (mulInput i.raw)).output nz
  have hz : Affine z:=MulCell.affine_call_output _ _
  have hps : TableFreeSwap.Aff (ps i.raw p) := ⟨hi.1.sign1,hpp⟩
  have hqs : TableFreeSwap.Aff (qs i.raw q z) := ⟨(hi.1.sign2.add hi.1.sign3).sub (Affine.fconst_mul 2 hz),hqq⟩
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (circuit:=TableFreeSwap.circuit) (TableFreeSwap.shape _ hps)) fun nu=>?_
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (circuit:=TableFreeSwap.circuit) (TableFreeSwap.shape _ hqs)) fun nv=>?_
  have hu:=TableFreeSwap.aff _ nu hps
  have hv:=TableFreeSwap.aff _ nv hqs
  have swNY : ∀ (s : Var TableFreeSwap.Inputs K) (m : ℕ), AffineW s.p.sumNegY → AffineW s.p.diffNegY →
      AffineW (TableFreeSwap.circuit.output s m).sum.negY ∧ AffineW (TableFreeSwap.circuit.output s m).diff.negY := by
    intro s m h1 h2
    have hm := (affineProvable_sub_mux (TableFreeSwap.muxNegY s) (m+40)).affineW
    refine ⟨hm, fun j hj => ?_⟩
    change Affine ((TableFreeSwap.remE s.p.sumNegY s.p.diffNegY ((Mux.circuit (M:=Emu)).output (TableFreeSwap.muxNegY s) (m+40)))[j]'hj)
    rw [TableFreeSwap.remE, Vector.getElem_ofFn]; exact ((h1 j hj).add (h2 j hj)).sub (hm j hj)
  have hun := swNY (ps i.raw p) nu hpp.2.2.1 hpp.2.2.2
  have hvn := swNY (qs i.raw q z) nv hqq.2.2.1 hqq.2.2.2
  exact IsR1CSCirc.subcircuit (circuit:=TableFreeAssembly.circuit) (TableFreeAssembly.shape _ ⟨hu.1,hu.2,hv.1,hv.2,hun.1,hun.2,hvn.1,hvn.2⟩)
open private ep eq et from Solution.Secp256k1ScalarMul.TableFreePattern
private lemma inp_parts {i : Var Inp K} {e e' : ProverEnvironment K} (hi : eval e i=eval e' i) :
    eval e i.raw=eval e' i.raw ∧ eval e i.pNegY=eval e' i.pNegY ∧ eval e i.qNegY=eval e' i.qNegY := by
  rcases i with ⟨r,p,q⟩
  exact ⟨(Inp.mk.inj (by simpa only [circuit_norm] using hi)).1,
    (Inp.mk.inj (by simpa only [circuit_norm] using hi)).2.1,
    (Inp.mk.inj (by simpa only [circuit_norm] using hi)).2.2⟩
private lemma pNegStable (i : Var Inp K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) :
    eval e (⟨pInput i.raw, i.pNegY⟩ : Var EndoPairBase.Bytes.InputsNeg K)=eval e' (⟨pInput i.raw, i.pNegY⟩ : Var EndoPairBase.Bytes.InputsNeg K) := by
  obtain ⟨hr,hp,_⟩:=inp_parts hi
  have hpi := p_input_stable i.raw hr
  simp only [circuit_norm, EndoPairBase.Bytes.InputsNeg.mk.injEq] at hpi hp ⊢
  exact ⟨hpi, hp⟩
private lemma qNegStable (i : Var Inp K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) :
    eval e (⟨qInput i.raw, i.qNegY⟩ : Var EndoPairBase.Bytes.InputsNeg K)=eval e' (⟨qInput i.raw, i.qNegY⟩ : Var EndoPairBase.Bytes.InputsNeg K) := by
  obtain ⟨hr,_,hq⟩:=inp_parts hi
  have hqi := q_input_stable i.raw hr
  simp only [circuit_norm, EndoPairBase.Bytes.InputsNeg.mk.injEq] at hqi hq ⊢
  exact ⟨hqi, hq⟩
private lemma psStable (i : Var Inputs K) (p : Var EndoPairBase.Bytes.Out K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (hp : eval e p=eval e' p) : eval e (ps i p)=eval e' (ps i p) := by simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,ep] at *;rw [hi,hp]
private lemma qsStable (i : Var Inputs K) (p : Var EndoPairBase.Bytes.Out K) (z : Expression K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (hp : eval e p=eval e' p) (hz : z.eval e=z.eval e') : eval e (qs i p z)=eval e' (qs i p z) := by simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,eq] at *;rw [hi,hp,hz]
private lemma asStable (u v : Var TableFreeSwap.Pair K) (e e' : ProverEnvironment K) (hu : eval e u=eval e' u) (hv : eval e v=eval e' v) : eval e (asm_ u v)=eval e' (asm_ u v) := by simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,et] at *;rw [hu,hv]
open Challenge.Utils.ComputableWitnessLemmas
private lemma bl (i : Var EndoPairBase.Bytes.InputsNeg K) (n : ℕ) : (subcircuit EndoPairBase.Bytes.circuit i).localLength n=1720 := rfl
private lemma sl (i : Var TableFreeSwap.Inputs K) (n : ℕ) : (subcircuit TableFreeSwap.circuit i).localLength n=44 := rfl
private lemma al (i : Var TableFreeAssembly.Inputs K) (n : ℕ) : (subcircuit TableFreeAssembly.circuit i).localLength n=6806 := rfl
attribute [local irreducible] EndoPairBase.Bytes.circuit TableFreeSwap.circuit TableFreeAssembly.circuit MulCell.circuit
theorem computableWitnesses : circuit.base.ComputableWitnesses := by
  intro n input env env'
  change Operations.forAllFlat n (FormalCircuitBase.computableWitnessCondition input env env') ((main input).operations n)
  apply FormalCircuitBase.Operations.forAllFlat_of_structuralComputableWitnesses
  let p := (subcircuit EndoPairBase.Bytes.circuit ⟨pInput input.raw, input.pNegY⟩).output n
  let q := (subcircuit EndoPairBase.Bytes.circuit ⟨qInput input.raw, input.qNegY⟩).output (n+1720)
  let z := (subcircuit MulCell.circuit (mulInput input.raw)).output (n+3440)
  let u := (subcircuit TableFreeSwap.circuit (ps input.raw p)).output (n+3441)
  let v := (subcircuit TableFreeSwap.circuit (qs input.raw q z)).output (n+3485)
  simp only [main,Circuit.bind_structuralComputableWitnesses_iff,
    FormalCircuit.subcircuit_structuralComputableWitnesses_iff,
    bl,sl,mul_length,Nat.add_assoc,Nat.reduceAdd]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
      (Parent := Inp) EndoPairBase.Bytes.circuit input ⟨pInput input.raw, input.pNegY⟩ n
      (fun _ _ _ _ _ hi => pNegStable input _ _ hi) EndoPairBase.Bytes.cw env env'
  · exact FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
      (Parent := Inp) EndoPairBase.Bytes.circuit input ⟨qInput input.raw, input.qNegY⟩ (n+1720)
      (fun _ _ _ _ _ hi => qNegStable input _ _ hi) EndoPairBase.Bytes.cw env env'
  · exact FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
      (Parent := Inp) MulCell.circuit input (mulInput input.raw) (n+3440)
      (fun _ _ _ _ _ hi => mul_input_stable input.raw (inp_parts hi).1) MulCell.computableWitnesses env env'
  · refine FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
      (Parent := Inp) TableFreeSwap.circuit input (ps input.raw p) (n+3441) ?_
      TableFreeSwap.cw env env'
    intro k e e' hk hag hi
    exact psStable input.raw p e e' (inp_parts hi).1 (EndoPairBase.Bytes.stable _ n (pNegStable input _ _ hi) hag (by omega))
  · refine FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
      (Parent := Inp) TableFreeSwap.circuit input (qs input.raw q z) (n+3485) ?_
      TableFreeSwap.cw env env'
    intro k e e' hk hag hi
    exact qsStable input.raw q z e e' (inp_parts hi).1 (EndoPairBase.Bytes.stable _ (n+1720) (qNegStable input _ _ hi) hag (by omega))
      (MulCell.output_stable _ (n+3440) hag (by omega))
  · refine FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
      (Parent := Inp) TableFreeAssembly.circuit input (asm_ u v) (n+3529) ?_
      TableFreeAssembly.cw env env'
    intro k e e' hk hag hi
    have hp := EndoPairBase.Bytes.stable ⟨pInput input.raw, input.pNegY⟩ n (pNegStable input _ _ hi) hag (by omega)
    have hq := EndoPairBase.Bytes.stable ⟨qInput input.raw, input.qNegY⟩ (n+1720) (qNegStable input _ _ hi) hag (by omega)
    have hz := MulCell.output_stable (mulInput input.raw) (n+3440) hag (by omega)
    exact asStable u v e e'
      (TableFreeSwap.stable _ (n+3441) (psStable input.raw p e e' (inp_parts hi).1 hp) hag (by omega))
      (TableFreeSwap.stable _ (n+3485) (qsStable input.raw q z e e' (inp_parts hi).1 hq hz) hag (by omega))

private lemma slot (i : Var Inp K) (n : ℕ) : ∃ xs : Var TableFreeAssembly.Inputs K, (main i).output n=TableFreeAssembly.circuit.output xs (n+3529) := by
  unfold main
  simp only [Circuit.bind_output_eq,bl,sl,mul_length,Nat.add_assoc,Nat.reduceAdd]
  exact ⟨_,rfl⟩
lemma raw_affine (i : Var Inp K) (n : ℕ) : PatTable.Assemble.RawAffine ((main i).output n).raw := by
  obtain ⟨xs,h⟩:=slot i n;rw [h];exact (TableFreeAssembly.aff _ _).1
lemma lows_affine (i : Var Inp K) (n : ℕ) : ∀ (j : ℕ) (hj : j<8), AffineW (((main i).output n).lows[j]'hj) := by
  obtain ⟨xs,h⟩:=slot i n;rw [h];exact (TableFreeAssembly.aff _ _).2
lemma output_stable (i : Var Inp K) (n : ℕ) {k : ℕ} {e e' : ProverEnvironment K} (he : e.AgreesBelow k e') (hk : n+10335≤k) : eval e ((main i).output n)=eval e' ((main i).output n) := by
  obtain ⟨xs,h⟩:=slot i n;rw [h];exact TableFreeAssembly.stable _ _ he (by omega)
lemma localLength (i : Var Inp K) : circuit.localLength i=10335 := by
  change elaborated.localLength i=10335
  rw [←elaborated.localLength_eq i 0]
  simp only [main,Circuit.bind_localLength_eq,bl,sl,mul_length,al,Nat.reduceAdd]
lemma cost_call (i : Var Inp K) : CostIs (subcircuit circuit i) ⟨10335,10409⟩ := CostIs.subcircuit (circuit:=circuit) (cost i)
lemma shape_call (i : Var Inp K) (hi : EndoPattern.AffineInput i.raw) (hpy : AffineW i.pNegY) (hqy : AffineW i.qNegY) : IsR1CSCirc (subcircuit circuit i) := IsR1CSCirc.subcircuit (circuit:=circuit) (shape _ hi hpy hqy)
lemma usesIR_call (i : Var Inp K) : UsesIRCirc (subcircuit circuit i) := UsesIRCirc.subcircuit (circuit:=circuit) (ir _)
end Solution.Secp256k1ScalarMul.TableFreePattern
end

section
namespace Solution.Secp256k1ScalarMul.Lazy.TableFreeTable
open GLVBuildTable Cost Challenge.CostR1CS
set_option autoImplicit false

def preparedCircuit := FastOddTable.Prepare.circuit

def Assumptions (i : GLVBuildTable.Inputs (F circomPrime)) : Prop :=
  OddTable.Assumptions i ∧ i.P.isInf=0 ∧
    (i.Q.isInf=1 → i.Q.x=emuOfNat 0 ∧ i.Q.y=emuOfNat 0)

structure Out (F : Type) where
  t : GLVBuildTable.Table F
  l : XHalves.Table.Outputs F
  deriving ProvableStruct

/-- The low halves of the eight odd rows' `x` coordinates. -/
def LowsSpec (t : GLVBuildTable.Table (F circomPrime)) (l : XHalves.Table.Outputs (F circomPrime)) : Prop :=
  ∀ j : Fin 8, XHalves.HalvesOf (t.tx[2*j.val+1]'(by omega)) (l.lows[j.val]'j.isLt)

def Spec (i : GLVBuildTable.Inputs (F circomPrime)) (o : Out (F circomPrime)) : Prop :=
  (OddTable.Spec i o.t ∧
    ∀ j : Fin 16, (entry o.t j.val j.isLt).isInf=1 → decodeFe (entry o.t j.val j.isLt).x=0) ∧
  LowsSpec o.t o.l

def negPyAt (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) : Var Emu (F circomPrime) := NegYAffine.circuit.output i.P (n+682)
def negQyAt (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) : Var Emu (F circomPrime) := NegYAffine.circuit.output i.Q (n+750)
def qNegYExpr {K : Type} [Add K] [Sub K] (qy negQy r2y : Emu K) : Emu K :=
  Vector.ofFn fun j : Fin numLimbs => qy[j.val]'j.isLt + negQy[j.val]'j.isLt - r2y[j.val]'j.isLt

lemma qNegY_spec {qy negQy r2y : Emu (F circomPrime)} {s2 : F circomPrime}
    (hs2 : IsBool s2)
    (hqv : Fe.Valid qy)
    (hneg : Fe.Valid negQy ∧ decodeFe negQy = -decodeFe qy)
    (hr2 : r2y = if s2 = 1 then negQy else qy) :
    Fe.Valid (qNegYExpr qy negQy r2y) ∧ decodeFe (qNegYExpr qy negQy r2y) = -decodeFe r2y := by
  rcases hs2 with h0 | h1
  · subst h0
    have hr : r2y = qy := by simpa only [zero_ne_one, ite_false] using hr2
    have heq : qNegYExpr qy negQy r2y = negQy := by
      apply Vector.ext; intro j hj
      simp [qNegYExpr, hr]
    rw [heq, hr]; exact hneg
  · subst h1
    have hr : r2y = negQy := by simpa only [ite_true] using hr2
    have heq : qNegYExpr qy negQy r2y = qy := by
      apply Vector.ext; intro j hj
      simp [qNegYExpr, hr]
    rw [heq, hr, hneg.2, neg_neg]; exact ⟨hqv, rfl⟩

structure PrepOut (F : Type) where
  bases : Bases F
  negPy : Emu F
  negQy : Emu F
  deriving ProvableStruct

namespace PrepNeg
open Specs.Secp256k1 Challenge.WitgenIR Challenge.Utils.ComputableWitnessLemmas
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

def main (input : Var GLVBuildTable.Inputs (F circomPrime)) :
    Circuit (F circomPrime) (Var PrepOut (F circomPrime)) := do
  let phiPx ← subcircuit MulModBeta32.circuit { a := input.P.x }
  let phiQx ← subcircuit MulModBeta32.circuit { a := input.Q.x }
  let negPy ← subcircuit NegYAffine.circuit input.P
  let negQy ← subcircuit NegYAffine.circuit input.Q
  let r1y ← subcircuit (Mux.circuit (M := Emu))
    { selector := input.sign1, ifTrue := negPy, ifFalse := input.P.y }
  let r2y ← subcircuit (Mux.circuit (M := Emu))
    { selector := input.sign2, ifTrue := negQy, ifFalse := input.Q.y }
  let r3y ← subcircuit (Mux.circuit (M := Emu))
    { selector := input.sign3, ifTrue := negQy, ifFalse := input.Q.y }
  return ⟨{
    r0 := { x := input.P.x, y := input.P.y, isInf := input.P.isInf }
    r1 := { x := phiPx, y := r1y, isInf := input.P.isInf }
    r2 := { x := input.Q.x, y := r2y, isInf := input.Q.isInf }
    r3 := { x := phiQx, y := r3y, isInf := input.Q.isInf }
  }, negPy, negQy⟩

def Spec (i : GLVBuildTable.Inputs (F circomPrime)) (o : PrepOut (F circomPrime)) : Prop :=
  FastOddTable.Prepare.Spec i o.bases ∧
    NegYAffine.Spec o.bases.r0 o.negPy ∧
    NegYAffine.Spec o.bases.r2 (qNegYExpr i.Q.y o.negQy o.bases.r2.y)

instance elaborated : ElaboratedCircuit (F circomPrime) GLVBuildTable.Inputs PrepOut main := by
  elaborate_circuit

private lemma out_eq_all (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) :
    elaborated.output i n = ⟨GLVBuildTable.Prepare.elaborated.output i n, negPyAt i n, negQyAt i n⟩ := rfl

private lemma ops_eq (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) :
    (main i).operations n = (GLVBuildTable.Prepare.main i).operations n := rfl

private theorem neg_soundness : Soundness (F circomPrime) main Assumptions
    (fun i o => NegYAffine.Spec i.P o.negPy ∧ NegYAffine.Spec i.Q o.negQy ∧
      o.bases.r2.y = if i.sign2 = 1 then o.negQy else i.Q.y) := by
  circuit_proof_start [MulModBeta32.circuit, MulModBeta32.Assumptions, MulModBeta32.Spec,
    NegYAffine.circuit, NegYAffine.Assumptions, NegYAffine.Spec,
    Mux.circuit, Mux.Assumptions, Mux.Spec]
  have hprep := FastOddTable.Prepare.prepare_assumptions_tuple h_assumptions
  obtain ⟨_, _, hnp, hnq, _, hm2, _⟩ := h_holds
  exact ⟨hnp ⟨hprep.1, hprep.2.2.2.2.2.2.1⟩,
    hnq ⟨hprep.2.1, hprep.2.2.2.2.2.2.2⟩,
    hm2 hprep.2.2.2.2.1⟩

theorem soundness : Soundness (F circomPrime) main Assumptions Spec := by
  intro n e i x hi ha hh
  have hprep := FastOddTable.Prepare.prepare_assumptions_tuple ha
  have hbase : GLVBuildTable.Prepare.Spec x (eval e (PrepNeg.elaborated.output i n)).bases := by
    have hh' : ConstraintsHold.Soundness e ((GLVBuildTable.Prepare.main i).operations n) := by
      rw [← ops_eq]; exact hh
    have hs := (GLVBuildTable.Prepare.soundness n e i x hi hprep hh').1
    rw [out_eq_all]
    simpa only [circuit_norm] using hs
  have hneg := (neg_soundness n e i x hi ha hh).1
  have hqz := ha.2.2
  have hb := hbase
  have hfspec : FastOddTable.Prepare.Spec x (eval e (PrepNeg.elaborated.output i n)).bases := by
    refine ⟨⟨hb.1, ?_, ?_⟩, ?_, ?_⟩
    · intro h2; have hz := hqz (hb.2.1.1.symm.trans h2)
      exact ⟨emu_eq_zero_of_valid_decode_zero (hb.1 2).1.2.1 (hb.2.2.2 hz.1).1,
        emu_eq_zero_of_valid_decode_zero (hb.1 2).1.2.2.1 (hb.2.2.1 hz.2).1⟩
    · intro h3; have hz := hqz (hb.2.1.2.symm.trans h3)
      exact ⟨emu_eq_zero_of_valid_decode_zero (hb.1 3).1.2.1 (hb.2.2.2 hz.1).2,
        emu_eq_zero_of_valid_decode_zero (hb.1 3).1.2.2.1 (hb.2.2.1 hz.2).2⟩
    · intro h2; have hz := hqz (hb.2.1.1.symm.trans h2)
      exact ⟨emu_eq_zero_of_valid_decode_zero (hb.1 2).1.2.1 (hb.2.2.2 hz.1).1,
        emu_eq_zero_of_valid_decode_zero (hb.1 2).1.2.2.1 (hb.2.2.1 hz.2).1⟩
    · intro h3; have hz := hqz (hb.2.1.2.symm.trans h3)
      exact ⟨emu_eq_zero_of_valid_decode_zero (hb.1 3).1.2.1 (hb.2.2.2 hz.1).2,
        emu_eq_zero_of_valid_decode_zero (hb.1 3).1.2.2.1 (hb.2.2.1 hz.2).2⟩
  have hr0 : (eval e (PrepNeg.elaborated.output i n)).bases.r0 = x.P := by
    rw [out_eq_all]; subst hi; rcases i with ⟨⟨px,py,pf⟩,_,_,_,_,_⟩; simp only [GLVBuildTable.Prepare.elaborated, circuit_norm]
  refine ⟨⟨hfspec, hr0 ▸ hneg.1, qNegY_spec hprep.2.2.2.2.1 hprep.2.1.2.2.1 hneg.2.1 hneg.2.2⟩, ?_⟩
  exact (neg_soundness n e i x hi ha hh).2

attribute [local irreducible] NegYAffine.circuit
set_option maxHeartbeats 1600000 in
theorem completeness : Completeness (F circomPrime) main Assumptions := by
  intro n e i hw x hi ha
  have hprep := FastOddTable.Prepare.prepare_assumptions_tuple ha
  rw [ops_eq] at hw ⊢
  exact GLVBuildTable.Prepare.completeness n e i hw x hi hprep

def circuit : FormalCircuit (F circomPrime) GLVBuildTable.Inputs PrepOut where
  main; elaborated; Assumptions; Spec; soundness; completeness

lemma costIs_sub (i : Var GLVBuildTable.Inputs (F circomPrime)) :
    CostIs (subcircuit circuit i) ⟨830,838⟩ := by
  apply CostIs.subcircuit
  exact OddTable.costIs_prepare i
lemma shape_call (i : Var GLVBuildTable.Inputs (F circomPrime)) (hi : OddTable.AffineInput i) :
    IsR1CSCirc (subcircuit circuit i) := by
  apply IsR1CSCirc.subcircuit
  intro n
  exact OddTable.shape_prepare i hi n
lemma usesIR (i : Var GLVBuildTable.Inputs (F circomPrime)) :
    UsesIRCirc (main i) := by
  exact GLVBuildTable.Prepare.usesIR i
lemma computableWitnesses : circuit.base.ComputableWitnesses := by
  intro n i env env'
  exact GLVBuildTable.Prepare.computableWitnesses n i env env'
end PrepNeg

noncomputable def main (i : Var GLVBuildTable.Inputs (F circomPrime)) : Circuit (F circomPrime) (Var Out (F circomPrime)) := do
  let bp ← subcircuit PrepNeg.circuit i
  let r ← subcircuit TableFreePattern.circuit ⟨⟨i, bp.bases⟩, bp.negPy, qNegYExpr i.Q.y bp.negQy bp.bases.r2.y⟩
  return ⟨Pack.pack r.raw,⟨r.lows⟩⟩

def basesAt (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) := preparedCircuit.output i n
noncomputable def rawAt (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) :=
  TableFreePattern.circuit.output ⟨⟨i, basesAt i n⟩, negPyAt i n, qNegYExpr i.Q.y (negQyAt i n) (basesAt i n).r2.y⟩ (n+830)
noncomputable def tableAt (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) : Var Out (F circomPrime) :=
  ⟨Pack.pack (rawAt i n).raw,⟨(rawAt i n).lows⟩⟩
lemma prepare_assumptions : preparedCircuit.Assumptions=Assumptions := rfl
lemma prepare_spec : preparedCircuit.Spec=FastOddTable.Prepare.Spec := rfl
lemma pattern_assumptions : TableFreePattern.circuit.Assumptions=TableFreePattern.Assump := rfl
lemma pattern_spec : TableFreePattern.circuit.Spec=TableFreePattern.PSpecNeg := rfl
lemma evRaw (env : Environment (F circomPrime)) (r : Var TableFreeAssembly.Out (F circomPrime)) : eval env r.raw=(eval env r).raw := by
  cases r;simp only [circuit_norm]
lemma evOut (env : Environment (F circomPrime)) (r : Var TableFreeAssembly.Out (F circomPrime)) :
    eval env (⟨Pack.pack r.raw,⟨r.lows⟩⟩ : Var Out (F circomPrime))=⟨eval env (Pack.pack r.raw),⟨(eval env r).lows⟩⟩ := by
  cases r;simp only [circuit_norm]
lemma prepare_requirements : preparedCircuit.channelsWithRequirements=[] := rfl
lemma pattern_requirements : TableFreePattern.circuit.channelsWithRequirements=[] := rfl
lemma prepare_length (i : Var GLVBuildTable.Inputs (F circomPrime)) : preparedCircuit.localLength i=830 :=
  FastOddTable.Prepare.localLength i

private lemma prep_requirements : PrepNeg.circuit.channelsWithRequirements = [] := rfl
private lemma prep_guarantees : PrepNeg.circuit.channelsWithGuarantees = [] := rfl
private lemma pattern_guarantees : TableFreePattern.circuit.channelsWithGuarantees = [] := rfl

lemma eval_qNegY (env : Environment (F circomPrime)) (qy negQy r2y : Var Emu (F circomPrime)) :
    eval env (qNegYExpr qy negQy r2y) = qNegYExpr (eval env qy) (eval env negQy) (eval env r2y) := by
  apply Vector.ext; intro j hj
  simp [qNegYExpr, circuit_norm]
private lemma eval_qNegY_map (env : Environment (F circomPrime)) (qy negQy r2y : Var Emu (F circomPrime)) :
    (qNegYExpr qy negQy r2y).map (Expression.eval env) = qNegYExpr (qy.map (Expression.eval env)) (negQy.map (Expression.eval env)) (r2y.map (Expression.eval env)) := by
  apply Vector.ext; intro j hj
  simp [qNegYExpr, circuit_norm]
private lemma ev_inp_qy (env : Environment (F circomPrime)) (i : Var GLVBuildTable.Inputs (F circomPrime)) :
    (ProvableStruct.eval env i).Q.y = i.Q.y.map (Expression.eval env) := by
  rcases i with ⟨_, ⟨_,_,_⟩, _,_,_,_⟩; simp only [circuit_norm]
private lemma ev_bases_r2y (env : Environment (F circomPrime)) (b : Var Bases (F circomPrime)) :
    (ProvableStruct.eval env b).r2.y = b.r2.y.map (Expression.eval env) := by
  rcases b with ⟨_,_,⟨_,_,_⟩,_⟩; simp only [circuit_norm]

private lemma prep_assumptions : PrepNeg.circuit.Assumptions = Assumptions := rfl
private lemma prep_spec : PrepNeg.circuit.Spec = PrepNeg.Spec := rfl
private lemma hpl (i : Var GLVBuildTable.Inputs (F circomPrime)) : PrepNeg.circuit.localLength i = 830 := by
  change PrepNeg.elaborated.localLength i = 830; rfl
private lemma hpo (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) :
    PrepNeg.circuit.output i n = ⟨basesAt i n, negPyAt i n, negQyAt i n⟩ := by
  change PrepNeg.elaborated.output i n = ⟨basesAt i n, negPyAt i n, negQyAt i n⟩; rfl

attribute [local irreducible] PrepNeg.circuit preparedCircuit TableFreePattern.circuit

set_option maxHeartbeats 800000
noncomputable instance elaborated : ElaboratedCircuit (F circomPrime) GLVBuildTable.Inputs Out main where
  localLength := fun _ => 11165
  localLength_eq i n := by
    simp only [main,circuit_norm,hpl,TableFreePattern.localLength]
  output := tableAt
  output_eq i n := by
    simp only [main,tableAt,rawAt,circuit_norm,hpl,hpo]
  channelsLawful := by
    simp only [ElaboratedCircuit.ChannelsLawful,main,circuit_norm,seval,
      prep_guarantees,pattern_guarantees]

lemma model {i : GLVBuildTable.Inputs (F circomPrime)} {b : Bases (F circomPrime)}
    {r : GLVBuildTable.RawTable (F circomPrime)} (hb : FastOddTable.Prepare.Spec i b) (hr : PatTable.Spec b r) :
    ∀ j : Fin 16, (rawEntry r j).Valid ∧ decodePoint (rawEntry r j)=OddTable.oddPoint (signedBase i) j.val := by
  intro j
  refine ⟨(hr j).1,?_⟩
  rw [(hr j).2.1]
  have h : (fun k => decodePoint (baseEntry b k))=signedBase i := funext (fun k => (hb.1.1 k).2)
  rw [h]
  rfl

theorem soundness : Soundness (F circomPrime) main Assumptions Spec := by
  intro i₀ env input_var input h_input h_assumptions h_holds
  subst h_input
  simp only [main,circuit_norm,prep_assumptions,prep_spec,pattern_assumptions,pattern_spec,
    prep_requirements,pattern_requirements,hpl,hpo,true_or,and_true] at h_holds
  obtain ⟨hp,hr⟩ := h_holds
  let bp : PrepOut (F circomPrime) := eval env (⟨basesAt input_var i₀, negPyAt input_var i₀, negQyAt input_var i₀⟩ : Var PrepOut (F circomPrime))
  let r := eval env (TableFreePattern.circuit.output ⟨⟨input_var, basesAt input_var i₀⟩, negPyAt input_var i₀, qNegYExpr input_var.Q.y (negQyAt input_var i₀) (basesAt input_var i₀).r2.y⟩ (i₀+830))
  have hp' : PrepNeg.Spec (eval env input_var) bp := by
    simpa only [bp,circuit_norm] using hp (by simpa only [circuit_norm] using h_assumptions)
  have ha : TableFreePattern.Assump ⟨⟨eval env input_var, bp.bases⟩, bp.negPy, qNegYExpr (eval env input_var).Q.y bp.negQy bp.bases.r2.y⟩ :=
    ⟨⟨h_assumptions.1, h_assumptions.2.1, hp'.1⟩, hp'.2.1, hp'.2.2⟩
  have hr2 : TableFreePattern.PSpec ⟨eval env input_var, bp.bases⟩ r := by
    have hhr := hr (by simpa only [bp,eval_qNegY_map,ev_inp_qy,ev_bases_r2y,circuit_norm] using ha)
    simpa only [bp,r,TableFreePattern.PSpecNeg,circuit_norm] using hhr
  have hr' : PatTable.Spec bp.bases r.raw := hr2.1
  dsimp only [elaborated,ElaboratedCircuit.output,Spec,OddTable.Spec,tableAt,rawAt]
  constructor
  · rw [evOut]
    have hx : ∀ (k : ℕ) (hk : k<16), (eval env (Pack.pack (TableFreePattern.circuit.output ⟨⟨input_var, basesAt input_var i₀⟩, negPyAt input_var i₀, qNegYExpr input_var.Q.y (negQyAt input_var i₀) (basesAt input_var i₀).r2.y⟩ (i₀+830)).raw)).tx[k]=(rawEntry r.raw ⟨k,hk⟩).x := by
      intro k hk;rw [←evRaw];exact congrArg FlaggedPoint.x (Pack.eval_pack_entry_whole env _ ⟨k,hk⟩)
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro j
      rw [Pack.eval_pack_entry_whole,evRaw]
      exact model hp'.1 hr' j
    · intro j
      rw [Pack.eval_pack_entry_whole,evRaw]
      exact (hr' j).2.2
    · obtain ⟨l1,l3,l5,l7,l9,l11,l13,l15⟩:=hr2.2
      intro j;fin_cases j
      · rw [hx];exact l1
      · rw [hx];exact l3
      · rw [hx];exact l5
      · rw [hx];exact l7
      · rw [hx];exact l9
      · rw [hx];exact l11
      · rw [hx];exact l13
      · rw [hx];exact l15
  · simp only [main,circuit_norm,prep_requirements,pattern_requirements,hpl,hpo]

theorem completeness : Completeness (F circomPrime) main Assumptions := by
  circuit_proof_start_core
  subst h_input
  simp only [main,circuit_norm,prep_assumptions,prep_spec,pattern_assumptions,pattern_spec,hpl,hpo] at h_env ⊢
  have hp : PrepNeg.Spec (eval env input_var) (eval env (⟨basesAt input_var i₀, negPyAt input_var i₀, negQyAt input_var i₀⟩ : Var PrepOut (F circomPrime))) := by
    simpa only [circuit_norm] using h_env.1 (by simpa only [circuit_norm] using h_assumptions)
  refine ⟨by simpa only [circuit_norm] using h_assumptions, ?_⟩
  exact (show TableFreePattern.Assump ⟨⟨eval env input_var, (eval env (⟨basesAt input_var i₀, negPyAt input_var i₀, negQyAt input_var i₀⟩ : Var PrepOut (F circomPrime))).bases⟩, (eval env (⟨basesAt input_var i₀, negPyAt input_var i₀, negQyAt input_var i₀⟩ : Var PrepOut (F circomPrime))).negPy, qNegYExpr (eval env input_var).Q.y (eval env (⟨basesAt input_var i₀, negPyAt input_var i₀, negQyAt input_var i₀⟩ : Var PrepOut (F circomPrime))).negQy (eval env (⟨basesAt input_var i₀, negPyAt input_var i₀, negQyAt input_var i₀⟩ : Var PrepOut (F circomPrime))).bases.r2.y⟩ from
    ⟨⟨h_assumptions.1, h_assumptions.2.1, hp.1⟩, hp.2.1, hp.2.2⟩) |> fun ha => by
      simpa only [eval_qNegY_map,ev_inp_qy,ev_bases_r2y,circuit_norm] using ha

noncomputable def circuit : FormalCircuit (F circomPrime) GLVBuildTable.Inputs Out where
  main; elaborated; Assumptions; Spec; soundness; completeness
  requirementsChannelsLawful := by
    intro i n
    simp only [main,circuit_norm,prep_requirements,pattern_requirements,seval]

end Solution.Secp256k1ScalarMul.Lazy.TableFreeTable
end
