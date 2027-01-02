import Solution.Secp256k1ScalarMul.TableFreeInnerCW
namespace Solution.Secp256k1ScalarMul
open TableFreeDonor (K)
open TableFreeCW
open PatTable.Assemble
open Challenge.CostR1CS Cost
open Solution.Secp256k1ScalarMulFixedBase
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

namespace TableFreePairAdd
private lemma safe_ei (i : Var Inputs K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) : eval e (TableFreeAdd.ei (in1 i))=eval e' (TableFreeAdd.ei (in1 i)) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.ee,eIn1] at *
  congr 2
private lemma safe_di (i : Var Inputs K) (t : Expression K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (ht : Expression.eval e.toEnvironment t=Expression.eval e'.toEnvironment t) : eval e (dInE i t)=eval e' (dInE i t) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,edIn] at *
  congr 1
private lemma safe_ci1 (i : Var Inputs K) (t : Expression K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (ht : Expression.eval e.toEnvironment t=Expression.eval e'.toEnvironment t) : eval e (TableFreeAdd.ci (in1 i) t)=eval e' (TableFreeAdd.ci (in1 i) t) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.ect,eIn1] at *
  congr 1;congr 1
private lemma safe_ci2 (i : Var Inputs K) (t : Expression K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (ht : Expression.eval e.toEnvironment t=Expression.eval e'.toEnvironment t) : eval e (TableFreeAdd.ci (in2 i) t)=eval e' (TableFreeAdd.ci (in2 i) t) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.ect,eIn2] at *
  congr 1;congr 1
private lemma safe_mh1 (i : Var Inputs K) (t : Expression K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (ht : Expression.eval e.toEnvironment t=Expression.eval e'.toEnvironment t) : eval e (TableFreeAdd.modeHalf (in1 i) t)=eval e' (TableFreeAdd.modeHalf (in1 i) t) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,emh,eIn1] at *
  congr 1;congr 1
private lemma safe_mh2 (i : Var Inputs K) (t : Expression K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (ht : Expression.eval e.toEnvironment t=Expression.eval e'.toEnvironment t) : eval e (TableFreeAdd.modeHalf (in2 i) t)=eval e' (TableFreeAdd.modeHalf (in2 i) t) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,emh,eIn2] at *
  congr 1;congr 1
private lemma safe_pt1 (i : Var Inputs K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) : eval e (TableFreeAdd.points (in1 i))=eval e' (TableFreeAdd.points (in1 i)) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.ep,eIn1] at *
  congr 2
private lemma safe_pt2 (i : Var Inputs K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) : eval e (TableFreeAdd.points (in2 i))=eval e' (TableFreeAdd.points (in2 i)) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.ep,eIn2] at *
  congr 2
private lemma safe_ch1 (i : Var Inputs K) (d d2 : Var (fields 16) K) (mh : Var TableFreeModeHalf.Out K) (v : Var TableFreeVirtual.Out K) (e e' : ProverEnvironment K)
    (hi : eval e i=eval e' i) (hd : eval e d=eval e' d) (hd2 : eval e d2=eval e' d2) (hmh : eval e mh=eval e' mh) (hv : eval e v=eval e' v) :
    eval e (TableFreeAdd.checkE (in1 i) ⟨d,d2,mh.n,mh.nn⟩ v)=eval e' (TableFreeAdd.checkE (in1 i) ⟨d,d2,mh.n,mh.nn⟩ v) := by
  have hdm : d.map (Expression.eval e.toEnvironment)=d.map (Expression.eval e'.toEnvironment) := by simpa only [circuit_norm] using hd
  have hd2m : d2.map (Expression.eval e.toEnvironment)=d2.map (Expression.eval e'.toEnvironment) := by simpa only [circuit_norm] using hd2
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.ec,eIn1,emOut] at hi hmh hv ⊢
  rw [hi,hdm,hd2m,hmh,hv]
private lemma safe_ch2 (i : Var Inputs K) (d d2 : Var (fields 16) K) (mh : Var TableFreeModeHalf.Out K) (v : Var TableFreeVirtual.Out K) (e e' : ProverEnvironment K)
    (hi : eval e i=eval e' i) (hd : eval e d=eval e' d) (hd2 : eval e d2=eval e' d2) (hmh : eval e mh=eval e' mh) (hv : eval e v=eval e' v) :
    eval e (TableFreeAdd.checkE (in2 i) ⟨d,d2,mh.n,mh.nn⟩ v)=eval e' (TableFreeAdd.checkE (in2 i) ⟨d,d2,mh.n,mh.nn⟩ v) := by
  have hdm : d.map (Expression.eval e.toEnvironment)=d.map (Expression.eval e'.toEnvironment) := by simpa only [circuit_norm] using hd
  have hd2m : d2.map (Expression.eval e.toEnvironment)=d2.map (Expression.eval e'.toEnvironment) := by simpa only [circuit_norm] using hd2
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.ec,eIn2,emOut] at hi hmh hv ⊢
  rw [hi,hdm,hd2m,hmh,hv]
private lemma safe_mx1 (i : Var Inputs K) (c : Expression K) (v : Var TableFreeVirtual.Out K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (hc : Expression.eval e.toEnvironment c=Expression.eval e'.toEnvironment c) (hv : eval e v=eval e' v) : eval e (TableFreeAdd.xi (in1 i) c v)=eval e' (TableFreeAdd.xi (in1 i) c v) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.ex,eIn1] at *;rw [hi,hc,hv]
private lemma safe_my1 (i : Var Inputs K) (v : Var TableFreeVirtual.Out K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (hv : eval e v=eval e' v) : eval e (TableFreeAdd.yi (in1 i) v)=eval e' (TableFreeAdd.yi (in1 i) v) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.ey,eIn1] at *;rw [hi,hv]
private lemma safe_ml1 (i : Var Inputs K) (c : Expression K) (v : Var TableFreeVirtual.Out K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (hc : Expression.eval e.toEnvironment c=Expression.eval e'.toEnvironment c) (hv : eval e v=eval e' v) : eval e (TableFreeAdd.li (in1 i) c v)=eval e' (TableFreeAdd.li (in1 i) c v) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.el,eIn1] at *;rw [hi,hc,hv]
private lemma safe_mx2 (i : Var Inputs K) (c : Expression K) (v : Var TableFreeVirtual.Out K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (hc : Expression.eval e.toEnvironment c=Expression.eval e'.toEnvironment c) (hv : eval e v=eval e' v) : eval e (TableFreeAdd.xi (in2 i) c v)=eval e' (TableFreeAdd.xi (in2 i) c v) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.ex,eIn2] at *;rw [hi,hc,hv]
private lemma safe_my2 (i : Var Inputs K) (v : Var TableFreeVirtual.Out K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (hv : eval e v=eval e' v) : eval e (TableFreeAdd.yi (in2 i) v)=eval e' (TableFreeAdd.yi (in2 i) v) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.ey,eIn2] at *;rw [hi,hv]
private lemma safe_ml2 (i : Var Inputs K) (c : Expression K) (v : Var TableFreeVirtual.Out K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) (hc : Expression.eval e.toEnvironment c=Expression.eval e'.toEnvironment c) (hv : eval e v=eval e' v) : eval e (TableFreeAdd.li (in2 i) c v)=eval e' (TableFreeAdd.li (in2 i) c v) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,TableFreeAdd.el,eIn2] at *;rw [hi,hc,hv]
private lemma tEq (i : Var Inputs K) (n : ℕ) {k : ℕ} {e e' : ProverEnvironment K} (he : e.AgreesBelow k e') (hk : n+3≤k) :
    (EqFe.circuit.output (TableFreeAdd.ei (in1 i)) n).eval e=(EqFe.circuit.output (TableFreeAdd.ei (in1 i)) n).eval e' := by
  rw [show EqFe.circuit.output (TableFreeAdd.ei (in1 i)) n=var ⟨n+2⟩ from rfl];exact he (n+2) (by omega)
section
set_option maxHeartbeats 2000000
attribute [local irreducible] EqFe.circuit CancelLow.circuit TableFreeModeHalf.circuit TableFreeCheck.circuit TableFreeVirtual.circuit Mux.circuit Radix16Square.circuit
private lemma cw_part2 (i : Var Inputs K) (n0 : ℕ) (t : Expression K)
    (d d2 : Var (fields 16) K) (x1 y1 : Var Emu K) (c1 : Expression K) (l1 : Var Emu K) (o1b0 : Var (fields limbBits) K)
    (ht : ∀ (k : ℕ) (e e' : ProverEnvironment K), n0≤k → e.AgreesBelow k e' → eval e i=eval e' i → Expression.eval e.toEnvironment t=Expression.eval e'.toEnvironment t)
    (hd : ∀ (k : ℕ) (e e' : ProverEnvironment K), n0≤k → e.AgreesBelow k e' → eval e d=eval e' d)
    (hd2 : ∀ (k : ℕ) (e e' : ProverEnvironment K), n0≤k → e.AgreesBelow k e' → eval e d2=eval e' d2) :
    Runs i n0 (do
      let c2 ← subcircuit CancelLow.circuit (TableFreeAdd.ci (in2 i) t)
      let mh2 ← subcircuit TableFreeModeHalf.circuit (TableFreeAdd.modeHalf (in2 i) t)
      let v2 ← TableFreeVirtual.circuit (TableFreeAdd.points (in2 i))
      assertion TableFreeCheck.circuit (TableFreeAdd.checkE (in2 i) ⟨d,d2,mh2.n,mh2.nn⟩ v2)
      let x2 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.xi (in2 i) c2 v2)
      let y2 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.yi (in2 i) v2)
      let l2 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.li (in2 i) c2 v2)
      return (⟨⟨⟨x1,y1,c1⟩,l1⟩,⟨⟨x2,y2,c2⟩,l2⟩,o1b0,v2.yb0⟩ : Var Out K)) := by
  refine bind (call _ CancelLow.computableWitnesses _ _ _ ?_)
    (bind (call _ TableFreeModeHalf.cw _ _ _ ?_)
    (bind (gen _ TableFreeVirtual.cw _ _ _ ?_)
    (bind (ass _ TableFreeCheck.cw _ _ _ ?_)
    (bind (call _ Mux.computableWitnesses _ _ _ ?_)
    (bind (call _ Mux.computableWitnesses _ _ _ ?_)
    (bind (call _ Mux.computableWitnesses _ _ _ ?_)
    (pure_ _ _ _)))))))
  · intro k e e' hk he hi;exact safe_ci2 _ _ _ _ hi (ht k e e' hk he hi)
  · intro k e e' hk he hi;exact safe_mh2 _ _ _ _ hi (ht k e e' (by simp only [circuit_norm,TableFreeAdd.cl] at hk ⊢;omega) he hi)
  · intro k e e' hk he hi;exact safe_pt2 _ _ _ hi
  · intro k e e' hk he hi;apply safe_ch2 _ _ _ _ _ _ _ hi
    · exact hd k e e' (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl] at hk ⊢;omega) he
    · exact hd2 k e e' (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl] at hk ⊢;omega) he
    · exact TableFreeModeHalf.stable _ _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl] at hk ⊢;omega)
    · exact TableFreeVirtual.stable _ _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl] at hk ⊢;omega)
  · intro k e e' hk he hi;apply safe_mx2 _ _ _ _ _ hi
    · exact CancelLow.eval_output_of_agreesBelow _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega)
    · exact TableFreeVirtual.stable _ _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega)
  · intro k e e' hk he hi;apply safe_my2 _ _ _ _ hi
    exact TableFreeVirtual.stable _ _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega)
  · intro k e e' hk he hi;apply safe_ml2 _ _ _ _ _ hi
    · exact CancelLow.eval_output_of_agreesBelow _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega)
    · exact TableFreeVirtual.stable _ _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega)

private lemma cw_part1 (i : Var Inputs K) (n0 : ℕ) (t : Expression K)
    (d d2 : Var (fields 16) K)
    (ht : ∀ (k : ℕ) (e e' : ProverEnvironment K), n0≤k → e.AgreesBelow k e' → eval e i=eval e' i → Expression.eval e.toEnvironment t=Expression.eval e'.toEnvironment t)
    (hd : ∀ (k : ℕ) (e e' : ProverEnvironment K), n0≤k → e.AgreesBelow k e' → eval e d=eval e' d)
    (hd2 : ∀ (k : ℕ) (e e' : ProverEnvironment K), n0≤k → e.AgreesBelow k e' → eval e d2=eval e' d2) :
    Runs i n0 (do
      let c1 ← subcircuit CancelLow.circuit (TableFreeAdd.ci (in1 i) t)
      let mh1 ← subcircuit TableFreeModeHalf.circuit (TableFreeAdd.modeHalf (in1 i) t)
      let v1 ← TableFreeVirtual.circuit (TableFreeAdd.points (in1 i))
      assertion TableFreeCheck.circuit (TableFreeAdd.checkE (in1 i) ⟨d,d2,mh1.n,mh1.nn⟩ v1)
      let x1 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.xi (in1 i) c1 v1)
      let y1 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.yi (in1 i) v1)
      let l1 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.li (in1 i) c1 v1)
      let c2 ← subcircuit CancelLow.circuit (TableFreeAdd.ci (in2 i) t)
      let mh2 ← subcircuit TableFreeModeHalf.circuit (TableFreeAdd.modeHalf (in2 i) t)
      let v2 ← TableFreeVirtual.circuit (TableFreeAdd.points (in2 i))
      assertion TableFreeCheck.circuit (TableFreeAdd.checkE (in2 i) ⟨d,d2,mh2.n,mh2.nn⟩ v2)
      let x2 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.xi (in2 i) c2 v2)
      let y2 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.yi (in2 i) v2)
      let l2 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.li (in2 i) c2 v2)
      return (⟨⟨⟨x1,y1,c1⟩,l1⟩,⟨⟨x2,y2,c2⟩,l2⟩,v1.yb0,v2.yb0⟩ : Var Out K)) := by
  refine bind (call _ CancelLow.computableWitnesses _ _ _ ?_)
    (bind (call _ TableFreeModeHalf.cw _ _ _ ?_)
    (bind (gen _ TableFreeVirtual.cw _ _ _ ?_)
    (bind (ass _ TableFreeCheck.cw _ _ _ ?_)
    (bind (call _ Mux.computableWitnesses _ _ _ ?_)
    (bind (call _ Mux.computableWitnesses _ _ _ ?_)
    (bind (call _ Mux.computableWitnesses _ _ _ ?_)
    (cw_part2 i _ t d d2 _ _ _ _ _ ?_ ?_ ?_)))))))
  · intro k e e' hk he hi;exact safe_ci1 _ _ _ _ hi (ht k e e' hk he hi)
  · intro k e e' hk he hi;exact safe_mh1 _ _ _ _ hi (ht k e e' (by simp only [circuit_norm,TableFreeAdd.cl] at hk ⊢;omega) he hi)
  · intro k e e' hk he hi;exact safe_pt1 _ _ _ hi
  · intro k e e' hk he hi;apply safe_ch1 _ _ _ _ _ _ _ hi
    · exact hd k e e' (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl] at hk ⊢;omega) he
    · exact hd2 k e e' (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl] at hk ⊢;omega) he
    · exact TableFreeModeHalf.stable _ _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl] at hk ⊢;omega)
    · exact TableFreeVirtual.stable _ _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl] at hk ⊢;omega)
  · intro k e e' hk he hi;apply safe_mx1 _ _ _ _ _ hi
    · exact CancelLow.eval_output_of_agreesBelow _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega)
    · exact TableFreeVirtual.stable _ _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega)
  · intro k e e' hk he hi;apply safe_my1 _ _ _ _ hi
    exact TableFreeVirtual.stable _ _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega)
  · intro k e e' hk he hi;apply safe_ml1 _ _ _ _ _ hi
    · exact CancelLow.eval_output_of_agreesBelow _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega)
    · exact TableFreeVirtual.stable _ _ he (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega)
  · intro k e e' hk he hi;exact ht k e e' (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega) he hi
  · intro k e e' hk he;exact hd k e e' (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega) he
  · intro k e e' hk he;exact hd2 k e e' (by simp only [circuit_norm,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,TableFreeAdd.ml] at hk ⊢;omega) he

lemma cw : circuit.ComputableWitnesses := by
  apply cert (c:=circuit);intro n i;change Runs i n (main i);unfold main
  refine bind (call _ EqFe.computableWitnesses _ _ _ ?_)
    (bind (call _ Mux.computableWitnesses _ _ _ ?_)
    (bind (call _ Radix16Square.computableWitnesses _ _ _ ?_)
    (cw_part1 i _ _ _ _ ?_ ?_ ?_)))
  · intro k e e' hk he hi;exact safe_ei _ _ _ hi
  · intro k e e' hk he hi;exact safe_di _ _ _ _ hi (tEq i n he (by simp only [circuit_norm, TableFreeAdd.eqfel] at hk;omega))
  · intro k e e' hk he hi
    exact TableFreeWordCW.stableMux (dInE i _) _ he (by simp only [circuit_norm,TableFreeAdd.eqfel,mlw] at hk ⊢;omega)
  · intro k e e' hk he _;exact tEq i n he (by simp only [circuit_norm,TableFreeAdd.eqfel,mlw,sql] at hk ⊢;omega)
  · intro k e e' hk he;exact TableFreeWordCW.stableMux (dInE i _) _ he (by simp only [circuit_norm,TableFreeAdd.eqfel,mlw,sql] at hk ⊢;omega)
  · intro k e e' hk he;exact Radix16Square.output_stable _ _ he (by simp only [circuit_norm,TableFreeAdd.eqfel,mlw,sql] at hk ⊢;omega)
end
lemma evO1P (e : ProverEnvironment K) (v : Var Out K) : eval e v.o1.P=(eval e v).o1.P := by
  rcases v with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩;simp only [circuit_norm]
lemma evO2P (e : ProverEnvironment K) (v : Var Out K) : eval e v.o2.P=(eval e v).o2.P := by
  rcases v with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩;simp only [circuit_norm]
lemma evO1L (e : ProverEnvironment K) (v : Var Out K) : eval e v.o1.lo=(eval e v).o1.lo := by
  rcases v with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩;simp only [circuit_norm]
lemma evO2L (e : ProverEnvironment K) (v : Var Out K) : eval e v.o2.lo=(eval e v).o2.lo := by
  rcases v with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩;simp only [circuit_norm]
lemma evO1B0 (e : ProverEnvironment K) (v : Var Out K) : eval e v.o1b0=(eval e v).o1b0 := by
  rcases v with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩;simp only [circuit_norm]
lemma evO2B0 (e : ProverEnvironment K) (v : Var Out K) : eval e v.o2b0=(eval e v).o2b0 := by
  rcases v with ⟨⟨_,_⟩,⟨_,_⟩,_,_⟩;simp only [circuit_norm]
lemma stable (i : Var Inputs K) (n : ℕ) {k : ℕ} {e e' : ProverEnvironment K} (ha : e.AgreesBelow k e') (hk : n+1629≤k) : eval e (circuit.output i n)=eval e' (circuit.output i n) := by
  rw [out]
  have evYb0 : ∀ (env : ProverEnvironment K) (v : Var TableFreeVirtual.Out K), eval env v.yb0 = (eval env v).yb0 := by
    intro env v; cases v; simp only [circuit_norm]
  have hv1 : eval e (TableFreeVirtual.circuit.output (TableFreeAdd.points (in1 i)) (n+76)).yb0 =
      eval e' (TableFreeVirtual.circuit.output (TableFreeAdd.points (in1 i)) (n+76)).yb0 := by
    rw [evYb0, evYb0]; exact congrArg (fun x => x.yb0) (TableFreeVirtual.stable _ (n+76) ha (by omega))
  have hv2 : eval e (TableFreeVirtual.circuit.output (TableFreeAdd.points (in2 i)) (n+871)).yb0 =
      eval e' (TableFreeVirtual.circuit.output (TableFreeAdd.points (in2 i)) (n+871)).yb0 := by
    rw [evYb0, evYb0]; exact congrArg (fun x => x.yb0) (TableFreeVirtual.stable _ (n+871) ha (by omega))
  simp only [at1_,at2_,circuit_norm,FlaggedPoint.mk.injEq,TableFreeAdd.Out.mk.injEq,Out.mk.injEq] at hv1 hv2 ⊢
  refine ⟨⟨⟨?_,?_,ha _ (by omega)⟩,?_⟩,⟨⟨?_,?_,ha _ (by omega)⟩,?_⟩,hv1,hv2⟩ <;> ext j hj <;> simp only [Vector.getElem_map,Vector.getElem_mapRange,Expression.eval] <;> apply ha <;> change j<4 at hj <;> omega
end TableFreePairAdd

namespace TableFreeCanon
end TableFreeCanon
namespace TableFreeCanonNoX
lemma cw : circuit.ComputableWitnesses := by
  apply cert (c:=circuit);intro n i;change Runs i n (main i);unfold main
  exact bind (fun e e'=>canonNoX_computable i i n e e' (fromInput i n)) (pure_ _ _ _)
lemma stable (p : Var FlaggedPoint K) (n : ℕ) {k : ℕ} {e e' : ProverEnvironment K} (hp : eval e p=eval e' p) (he : e.AgreesBelow k e') (hk : n+72≤k) :
    eval e (circuit.output p n)=eval e' (circuit.output p n) := by
  obtain ⟨h1,h2⟩:=canonNoX_stable p n hp he hk
  rw [show circuit.output p n=(main p).output n from (elaborated.output_eq p n).symm]
  simpa only [main,circuit_norm,TableFreeCanon.Out.mk.injEq] using And.intro h1 h2
lemma aff (p : Var FlaggedPoint K) (n : ℕ) (hp : AffineFP p) :
    AffineFP (circuit.output p n).pos ∧ AffineFP (circuit.output p n).neg := by
  rw [show circuit.output p n=(main p).output n from (elaborated.output_eq p n).symm]
  exact canonNoX_affine p n hp
end TableFreeCanonNoX
namespace TableFreeEntry
lemma evMk (e : ProverEnvironment K) (a b : Var FlaggedPoint K) (c : Var Emu K) : eval e (⟨a,b,c⟩ : Var Out K)=⟨eval e a,eval e b,eval e c⟩ := by
  simp only [circuit_norm]
lemma evPos (e : ProverEnvironment K) (v : Var TableFreeCanon.Out K) : eval e v.pos=(eval e v).pos := by
  cases v;simp only [circuit_norm]
lemma evNeg (e : ProverEnvironment K) (v : Var TableFreeCanon.Out K) : eval e v.neg=(eval e v).neg := by
  cases v;simp only [circuit_norm]
end TableFreeEntry

namespace TableFreeCanonNoXBitsMux
private lemma ml4 (s : Var (Mux.Inputs Emu) K) : (Mux.circuit (M := Emu)).localLength s = 4 := rfl
private lemma stableMux4 (s : Var (Mux.Inputs Emu) K) (off : ℕ) {k : ℕ} {e e' : ProverEnvironment K}
    (he : e.AgreesBelow k e') (hk : off + 4 ≤ k) :
    eval e ((Mux.circuit (M := Emu)).output s off) = eval e' ((Mux.circuit (M := Emu)).output s off) := by
  rw [TableFreeAdd.mo]
  ext j hj
  simp only [circuit_norm, varFromOffset, ProvableType.toElements_fromElements, Vector.getElem_mapRange, Expression.eval]
  exact he (off + j) (by change j < 4 at hj; omega)
private lemma ny_len (s : Var NegYFromBits.Inputs K) : NegYFromBits.circuit.localLength s = 11 := rfl
private lemma ny_stable (s : Var NegYFromBits.Inputs K) (off k : ℕ) {e e' : ProverEnvironment K}
    (hs : eval e s = eval e' s) (he : e.AgreesBelow k e') (hk : off + 11 ≤ k) :
    eval e (NegYFromBits.circuit.output s off) = eval e' (NegYFromBits.circuit.output s off) := by
  have hsp : (ProvableStruct.eval e.toEnvironment s).y = (ProvableStruct.eval e'.toEnvironment s).y ∧
      (ProvableStruct.eval e.toEnvironment s).isInf = (ProvableStruct.eval e'.toEnvironment s).isInf := by
    simp only [CircuitType.eval_expression_prover_to_verifier, ProvableStruct.eval_eq_eval] at hs
    exact ⟨congrArg (fun x => x.y) hs, congrArg (fun x => x.isInf) hs⟩
  have heq : NegYFromBits.circuit.output s off =
      NegYFromBits.result s.y (1 - s.isInf) (var ⟨off + 4⟩) (var ⟨off + 6⟩) (var ⟨off + 8⟩) := by
    change NegYFromBits.elaborated.output s off = _
    rw [← NegYFromBits.elaborated.output_eq]
    simp only [NegYFromBits.main, NegYFromBits.isZero, NegYFromBits.gatedIsZero, NegYFromBits.borrowStepFF, NegYFromBits.borrowLastFF, circuit_norm, Nat.add_assoc, Nat.reduceAdd]
  rw [heq]
  have hb1 : e.get (off + 4) = e'.get (off + 4) := he (off + 4) (by omega)
  have hb2 : e.get (off + 6) = e'.get (off + 6) := he (off + 6) (by omega)
  have hb3 : e.get (off + 8) = e'.get (off + 8) := he (off + 8) (by omega)
  ext j hj
  simp only [NegYFromBits.result]
  interval_cases j <;> simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, Expression.eval, circuit_norm, hsp.1, hsp.2, hb1, hb2, hb3]
lemma cw : circuit.ComputableWitnesses := by
  apply cert (c:=circuit);intro n i;change Runs i n (main i);unfold main
  have hi_parts : ∀ (e e' : ProverEnvironment K), eval e i = eval e' i →
      eval e i.P = eval e' i.P ∧ eval e i.b0 = eval e' i.b0 ∧
      Expression.eval e.toEnvironment i.qIsInf = Expression.eval e'.toEnvironment i.qIsInf ∧
      eval e i.pNegY = eval e' i.pNegY := by
    intro e e' hi; rcases i with ⟨P,b0,q,pn⟩; simpa only [circuit_norm,Inputs.mk.injEq] using hi
  refine bind (call _ NegYFromBits.computableWitnesses _ _ _ ?_)
    (bind (call _ Mux.computableWitnesses _ _ _ ?_) (pure_ _ _ _))
  · intro k e e' _ _ hi
    obtain ⟨hP,hb,hq,_⟩ := hi_parts e e' hi
    have hpi : Expression.eval e.toEnvironment i.P.isInf = Expression.eval e'.toEnvironment i.P.isInf :=
      (Lazy.OddTable.point_parts hP).2.2
    have hpy : Vector.map (Expression.eval e.toEnvironment) i.P.y = Vector.map (Expression.eval e'.toEnvironment) i.P.y :=
      (Lazy.OddTable.point_parts hP).2.1
    simp only [circuit_norm,NegYFromBits.Inputs.mk.injEq,Expression.eval] at hpi hpy hb hq ⊢
    exact ⟨hpy,hb,by rw [hpi,hq]⟩
  · intro k e e' hk he hi
    obtain ⟨hP,hb,hq,hpn⟩ := hi_parts e e' hi
    have hpi : Expression.eval e.toEnvironment i.P.isInf = Expression.eval e'.toEnvironment i.P.isInf :=
      (Lazy.OddTable.point_parts hP).2.2
    have hpy : Vector.map (Expression.eval e.toEnvironment) i.P.y = Vector.map (Expression.eval e'.toEnvironment) i.P.y :=
      (Lazy.OddTable.point_parts hP).2.1
    have hs : eval e (⟨i.P.y, i.b0, i.P.isInf + i.qIsInf⟩ : Var NegYFromBits.Inputs K) =
        eval e' (⟨i.P.y, i.b0, i.P.isInf + i.qIsInf⟩ : Var NegYFromBits.Inputs K) := by
      simp only [circuit_norm, NegYFromBits.Inputs.mk.injEq, Expression.eval] at hpy hb hpi hq ⊢
      exact ⟨hpy, hb, by rw [hpi, hq]⟩
    have hny := ny_stable _ n k hs he (by simp only [circuit_norm, ml4, ny_len] at hk ⊢; omega)
    simp only [circuit_norm,ml4,Mux.Inputs.mk.injEq,Expression.eval] at hpi hq hpn hny ⊢
    exact ⟨by rw [hpi, hq],hpn,hny⟩
lemma stable (i : Var Inputs K) (n : ℕ) {k : ℕ} {e e' : ProverEnvironment K} (hP : eval e i.P=eval e' i.P) (he : e.AgreesBelow k e') (hk : n+15≤k) :
    eval e (circuit.output i n)=eval e' (circuit.output i n) := by
  have hny := stableMux4 { selector := i.P.isInf + i.qIsInf, ifTrue := i.pNegY, ifFalse := NegYFromBits.circuit.output ⟨i.P.y, i.b0, i.P.isInf + i.qIsInf⟩ n } (n+11) he (by change n+15≤k at hk; omega)
  rw [show circuit.output i n=(main i).output n from (elaborated.output_eq i n).symm]
  simp only [main,circuit_norm,ml4,ny_len,TableFreeCanon.Out.mk.injEq] at hP hny ⊢
  exact ⟨hP, by simp only [PatTable.withY, circuit_norm, FlaggedPoint.mk.injEq, Nat.add_assoc, Nat.reduceAdd]; exact ⟨by simpa only [circuit_norm] using congrArg (fun x => x.x) hP, hny, congrArg (fun x => x.isInf) hP⟩⟩
lemma aff (i : Var Inputs K) (n : ℕ) (hP : AffineFP i.P) :
    AffineFP (circuit.output i n).pos ∧ AffineFP (circuit.output i n).neg := by
  rw [show circuit.output i n=(main i).output n from (elaborated.output_eq i n).symm]
  simp only [main,circuit_norm,ml4,ny_len,Nat.add_assoc,Nat.reduceAdd]
  exact ⟨hP, hP.1, (affineProvable_sub_mux _ (n+11)).affineW, hP.2.2⟩
end TableFreeCanonNoXBitsMux

namespace TableFreePairEntry
open Challenge.CostR1CS Cost Challenge.WitgenIR
lemma out (i : Var Inputs K) (n : ℕ) :
    circuit.output i n=⟨⟨(TableFreeCanonNoXBitsMux.circuit.output ⟨(TableFreePairAdd.circuit.output i.base n).o1.P,(TableFreePairAdd.circuit.output i.base n).o1b0,i.base.q1.point.isInf,i.pNegY⟩ (n+1629)).pos,
      (TableFreeCanonNoXBitsMux.circuit.output ⟨(TableFreePairAdd.circuit.output i.base n).o1.P,(TableFreePairAdd.circuit.output i.base n).o1b0,i.base.q1.point.isInf,i.pNegY⟩ (n+1629)).neg,
      (TableFreePairAdd.circuit.output i.base n).o1.lo⟩,
      ⟨(TableFreeCanonNoXBitsMux.circuit.output ⟨(TableFreePairAdd.circuit.output i.base n).o2.P,(TableFreePairAdd.circuit.output i.base n).o2b0,i.base.q2.point.isInf,i.pNegY⟩ (n+1644)).pos,
      (TableFreeCanonNoXBitsMux.circuit.output ⟨(TableFreePairAdd.circuit.output i.base n).o2.P,(TableFreePairAdd.circuit.output i.base n).o2b0,i.base.q2.point.isInf,i.pNegY⟩ (n+1644)).neg,
      (TableFreePairAdd.circuit.output i.base n).o2.lo⟩⟩ := by
  change elaborated.output i n=_;rw [←elaborated.output_eq]
  simp only [main,circuit_norm,TableFreePairAdd.len,show ∀ (x : Var TableFreeCanonNoXBitsMux.Inputs K), TableFreeCanonNoXBitsMux.circuit.localLength x=15 from fun _=>rfl,Nat.add_assoc,Nat.reduceAdd]
lemma cost (i : Var Inputs K) : CostIs (main i) ⟨1659,1670⟩ := by
  unfold main;change CostIs _ ((⟨1629,1640⟩:Count)+(⟨19,19⟩+(⟨19,19⟩+Count.zero)))
  exact CostIs.bind (CostIs.subcircuit (circuit:=TableFreePairAdd.circuit) (TableFreePairAdd.cost _)) fun _=>
    CostIs.bind (CostIs.subcircuit (circuit:=TableFreeCanonNoXBitsMux.circuit) (TableFreeCanonNoXBitsMux.cost _)) fun _=>
    CostIs.bind (CostIs.subcircuit (circuit:=TableFreeCanonNoXBitsMux.circuit) (TableFreeCanonNoXBitsMux.cost _)) fun _=>CostIs.pure _
lemma shape (i : Var Inputs K) (h : TableFreePairAdd.Aff i.base) (hpn : AffineW i.pNegY) : IsR1CSCirc (main i) := by
  unfold main
  exact IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (circuit:=TableFreePairAdd.circuit) (TableFreePairAdd.shape _ h)) fun n=>
    IsR1CSCirc.bind (IsR1CSCirc.subcircuit (circuit:=TableFreeCanonNoXBitsMux.circuit) (TableFreeCanonNoXBitsMux.shape _ (TableFreePairAdd.aff1 i.base n) (TableFreePairAdd.affB01 i.base n) h.2.1.1.2.2 hpn)) fun _=>
    IsR1CSCirc.bind (IsR1CSCirc.subcircuit (circuit:=TableFreeCanonNoXBitsMux.circuit) (TableFreeCanonNoXBitsMux.shape _ (TableFreePairAdd.aff2 i.base n) (TableFreePairAdd.affB02 i.base n) h.2.2.1.1.2.2 hpn)) fun _=>IsR1CSCirc.pure _
lemma ir (i : Var Inputs K) : UsesIRCirc (main i) := by
  unfold main
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreePairAdd.circuit) (TableFreePairAdd.ir _)) fun _=>
    UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreeCanonNoXBitsMux.circuit) (TableFreeCanonNoXBitsMux.ir _)) fun _=>
    UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreeCanonNoXBitsMux.circuit) (TableFreeCanonNoXBitsMux.ir _)) fun _=>UsesIRCirc.pure _
section
attribute [local irreducible] TableFreePairAdd.circuit TableFreeCanonNoXBitsMux.circuit
lemma cw : circuit.ComputableWitnesses := by
  apply cert (c:=circuit);intro n i;change Runs i n (main i);unfold main
  have hi_parts : ∀ (e e' : ProverEnvironment K), eval e i = eval e' i →
      eval e i.base = eval e' i.base ∧ eval e i.pNegY = eval e' i.pNegY := by
    intro e e' hi; rcases i with ⟨b,pn⟩; simpa only [circuit_norm,PairInputs.mk.injEq] using hi
  exact bind (call _ TableFreePairAdd.cw _ _ _ (fun _ e e' _ _ hi => (hi_parts e e' hi).1))
    (bind (call _ TableFreeCanonNoXBitsMux.cw _ _ _ (fun _ e e' hk he hi => by
      obtain ⟨hb,hpn⟩ := hi_parts e e' hi
      have ha := TableFreePairAdd.stable i.base n he (by simp only [circuit_norm, TableFreePairAdd.len] at hk ⊢;omega)
      have hP : eval e (TableFreePairAdd.circuit.output i.base n).o1.P = eval e' (TableFreePairAdd.circuit.output i.base n).o1.P := by
        rw [TableFreePairAdd.evO1P,TableFreePairAdd.evO1P,ha]
      have hb0 : eval e (TableFreePairAdd.circuit.output i.base n).o1b0 = eval e' (TableFreePairAdd.circuit.output i.base n).o1b0 := by
        rw [TableFreePairAdd.evO1B0,TableFreePairAdd.evO1B0,ha]
      have hq : Expression.eval e.toEnvironment i.base.q1.point.isInf = Expression.eval e'.toEnvironment i.base.q1.point.isInf := by
        have h := congrArg (fun x : TableFreePairAdd.Inputs K => x.q1.point.isInf) hb
        have ev1 : ∀ (env : ProverEnvironment K) (b : Var TableFreePairAdd.Inputs K), (eval env b).q1.point.isInf = Expression.eval env.toEnvironment b.q1.point.isInf := by
          intro env b; rcases b with ⟨⟨⟨_,_,_⟩,_⟩,⟨⟨_,_,_⟩,_⟩,⟨⟨_,_,_⟩,_⟩,_⟩; simp only [circuit_norm]
        rwa [ev1, ev1] at h
      have mkEq : ∀ (P : Var FlaggedPoint K) (b0 : Var (fields limbBits) K) (q : Expression K) (pn : Var Emu K),
          eval e (⟨P,b0,q,pn⟩ : Var TableFreeCanonNoXBitsMux.Inputs K) = eval e' (⟨P,b0,q,pn⟩ : Var TableFreeCanonNoXBitsMux.Inputs K) ↔
          eval e P = eval e' P ∧ eval e b0 = eval e' b0 ∧ Expression.eval e.toEnvironment q = Expression.eval e'.toEnvironment q ∧ eval e pn = eval e' pn := by
        intro P b0 q pn; simp only [circuit_norm,TableFreeCanonNoXBitsMux.Inputs.mk.injEq]
      exact (mkEq _ _ _ _).2 ⟨hP,hb0,hq,hpn⟩))
    (bind (call _ TableFreeCanonNoXBitsMux.cw _ _ _ (fun _ e e' hk he hi => by
      obtain ⟨hb,hpn⟩ := hi_parts e e' hi
      have ha := TableFreePairAdd.stable i.base n he (by simp only [circuit_norm, TableFreePairAdd.len] at hk ⊢;omega)
      have hP : eval e (TableFreePairAdd.circuit.output i.base n).o2.P = eval e' (TableFreePairAdd.circuit.output i.base n).o2.P := by
        rw [TableFreePairAdd.evO2P,TableFreePairAdd.evO2P,ha]
      have hb0 : eval e (TableFreePairAdd.circuit.output i.base n).o2b0 = eval e' (TableFreePairAdd.circuit.output i.base n).o2b0 := by
        rw [TableFreePairAdd.evO2B0,TableFreePairAdd.evO2B0,ha]
      have hq : Expression.eval e.toEnvironment i.base.q2.point.isInf = Expression.eval e'.toEnvironment i.base.q2.point.isInf := by
        have h := congrArg (fun x : TableFreePairAdd.Inputs K => x.q2.point.isInf) hb
        have ev2 : ∀ (env : ProverEnvironment K) (b : Var TableFreePairAdd.Inputs K), (eval env b).q2.point.isInf = Expression.eval env.toEnvironment b.q2.point.isInf := by
          intro env b; rcases b with ⟨⟨⟨_,_,_⟩,_⟩,⟨⟨_,_,_⟩,_⟩,⟨⟨_,_,_⟩,_⟩,_⟩; simp only [circuit_norm]
        rwa [ev2, ev2] at h
      have mkEq : ∀ (P : Var FlaggedPoint K) (b0 : Var (fields limbBits) K) (q : Expression K) (pn : Var Emu K),
          eval e (⟨P,b0,q,pn⟩ : Var TableFreeCanonNoXBitsMux.Inputs K) = eval e' (⟨P,b0,q,pn⟩ : Var TableFreeCanonNoXBitsMux.Inputs K) ↔
          eval e P = eval e' P ∧ eval e b0 = eval e' b0 ∧ Expression.eval e.toEnvironment q = Expression.eval e'.toEnvironment q ∧ eval e pn = eval e' pn := by
        intro P b0 q pn; simp only [circuit_norm,TableFreeCanonNoXBitsMux.Inputs.mk.injEq]
      exact (mkEq _ _ _ _).2 ⟨hP,hb0,hq,hpn⟩))
    (pure_ _ _ _)))
end
lemma aff1 (i : Var Inputs K) (n : ℕ) : AffineFP (circuit.output i n).r1.pos ∧ AffineFP (circuit.output i n).r1.neg := by rw [out];exact TableFreeCanonNoXBitsMux.aff ⟨(TableFreePairAdd.circuit.output i.base n).o1.P,(TableFreePairAdd.circuit.output i.base n).o1b0,i.base.q1.point.isInf,i.pNegY⟩ (n+1629) (TableFreePairAdd.aff1 i.base n)
lemma aff2 (i : Var Inputs K) (n : ℕ) : AffineFP (circuit.output i n).r2.pos ∧ AffineFP (circuit.output i n).r2.neg := by rw [out];exact TableFreeCanonNoXBitsMux.aff ⟨(TableFreePairAdd.circuit.output i.base n).o2.P,(TableFreePairAdd.circuit.output i.base n).o2b0,i.base.q2.point.isInf,i.pNegY⟩ (n+1644) (TableFreePairAdd.aff2 i.base n)
lemma affLo1 (i : Var Inputs K) (n : ℕ) : AffineW (circuit.output i n).r1.lo := by rw [out];exact TableFreePairAdd.affLo1 _ _
lemma affLo2 (i : Var Inputs K) (n : ℕ) : AffineW (circuit.output i n).r2.lo := by rw [out];exact TableFreePairAdd.affLo2 _ _
lemma evMk (e : ProverEnvironment K) (a b : TableFreeEntry.Out (Expression K)) : eval e (⟨a,b⟩ : Var Out K)=⟨eval e a,eval e b⟩ := by
  simp only [circuit_norm]
lemma stable (i : Var Inputs K) (n : ℕ) {k : ℕ} {e e' : ProverEnvironment K} (he : e.AgreesBelow k e') (hk : n+1659≤k) :
    eval e (circuit.output i n)=eval e' (circuit.output i n) := by
  rw [out]
  have ha:=TableFreePairAdd.stable i.base n he (by omega)
  have hl1 : eval e (TableFreePairAdd.circuit.output i.base n).o1.lo=eval e' (TableFreePairAdd.circuit.output i.base n).o1.lo := by rw [TableFreePairAdd.evO1L,TableFreePairAdd.evO1L,ha]
  have hl2 : eval e (TableFreePairAdd.circuit.output i.base n).o2.lo=eval e' (TableFreePairAdd.circuit.output i.base n).o2.lo := by rw [TableFreePairAdd.evO2L,TableFreePairAdd.evO2L,ha]
  have hc1:=TableFreeCanonNoXBitsMux.stable ⟨(TableFreePairAdd.circuit.output i.base n).o1.P,(TableFreePairAdd.circuit.output i.base n).o1b0,i.base.q1.point.isInf,i.pNegY⟩ (n+1629) (by change eval e (TableFreePairAdd.circuit.output i.base n).o1.P = eval e' (TableFreePairAdd.circuit.output i.base n).o1.P; rw [TableFreePairAdd.evO1P,TableFreePairAdd.evO1P,ha]) he (by omega)
  have hc2:=TableFreeCanonNoXBitsMux.stable ⟨(TableFreePairAdd.circuit.output i.base n).o2.P,(TableFreePairAdd.circuit.output i.base n).o2b0,i.base.q2.point.isInf,i.pNegY⟩ (n+1644) (by change eval e (TableFreePairAdd.circuit.output i.base n).o2.P = eval e' (TableFreePairAdd.circuit.output i.base n).o2.P; rw [TableFreePairAdd.evO2P,TableFreePairAdd.evO2P,ha]) he (by omega)
  rw [evMk,evMk]
  congr 1
  · rw [TableFreeEntry.evMk,TableFreeEntry.evMk,TableFreeEntry.evPos,TableFreeEntry.evPos,TableFreeEntry.evNeg,TableFreeEntry.evNeg,hc1,hl1]
  · rw [TableFreeEntry.evMk,TableFreeEntry.evMk,TableFreeEntry.evPos,TableFreeEntry.evPos,TableFreeEntry.evNeg,TableFreeEntry.evNeg,hc2,hl2]
end TableFreePairEntry

end Solution.Secp256k1ScalarMul
