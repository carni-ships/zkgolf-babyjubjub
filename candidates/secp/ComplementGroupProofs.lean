import Solution.Secp256k1ScalarMul.ComplementGroup
/- Source: Solution.Secp256k1ScalarMul.Radix16LazyScalarMulGroupCost -/
section CoalescedSource2




namespace Solution.Secp256k1ScalarMul.Radix16LazyScalarMul.GroupCheck
open ComplementChain (AffineTableV)
open LazyScalarMul
open Lazy Cost Challenge.CostR1CS
open Solution.Secp256k1ScalarMulFixedBase LazyVar
open Challenge.Utils.ComputableWitnessLemmas
set_option maxHeartbeats 250000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
attribute [local irreducible] CostIs main isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS

private theorem core_cost (i : Var ComplementChain.Inputs CF) :
    CostIs (subcircuit TerminalGroupedChain.circuit i) ⟨65974,72310⟩ := by
  apply CostIs.subcircuit
  simpa only [TerminalGroupedChain.circuit,CostIs] using TerminalGroupedChain.costIs i
private theorem core_shape (i : Var ComplementChain.Inputs CF) (hi : ComplementChain.AffineInput i) :
    IsR1CSCirc (subcircuit TerminalGroupedChain.circuit i) :=
  IsR1CSCirc.subcircuit (TerminalGroupedChain.shape i hi)
private lemma core_affine (i : Var ComplementChain.Inputs CF) (hi : ComplementChain.AffineInput i) (o : ℕ) :
    TerminalGroupedOutput.AffineOutput (TerminalGroupedChain.circuit.output i o) :=
  TerminalGroupedChain.affine_output i hi o
private theorem core_cw : TerminalGroupedChain.circuit.ComputableWitnesses :=
  TerminalGroupedChain.computableWitnesses

private lemma chain_congr {i i' : Inputs CF} {t t' : GLVBuildTable.Table CF}
    {l l' : XHalves.Table.Outputs CF} (hi : i=i') (ht : t=t') (hl : l=l') :
    chainInput i t l = chainInput i' t' l' := by subst hi ht hl; rfl

attribute [local irreducible] RefinedOddTable.circuit AggModes.circuit TerminalGroupedChain.circuit TerminalGroupedCheck.circuit TableFreeTable.elaborated

def cost : Count := ⟨77318,83746⟩
private theorem costWith
    (odd : FormalCircuit CF GLVBuildTable.Inputs TableFreeTable.Out)
    (mode : FormalAssertion CF Modes.Inputs) (chain : FormalCircuit CF Radix16Chain.Inputs TerminalGroupedOutput.Outputs)
    (term : FormalAssertion CF TerminalGroupedCheck.Inputs)
    (ho : ∀ i, CostIs (subcircuit odd i) ⟨11173,11255⟩)
    (hm : ∀ i, CostIs (assertion mode i) ⟨0,6⟩)
    (hc : ∀ i, CostIs (subcircuit chain i) ⟨65974,72310⟩)
    (ht : ∀ i, CostIs (assertion term i) ⟨139,143⟩)
    (i : Var Inputs CF) : CostIs (mainWith odd mode chain term i) cost := by
  change CostIs _ (⟨11173,11255⟩ + (⟨0,6⟩ + (⟨65974,72310⟩ + ⟨139,143⟩)))
  unfold mainWith
  exact CostIs.bind (ho _) fun _ => CostIs.bind (hm _) fun _ =>
    CostIs.bind (hc _) fun _ => ht _

theorem costIs_main (i : Var Inputs CF) : CostIs (main i) cost := by
  unfold main
  exact costWith RefinedOddTable.circuit AggModes.circuit TerminalGroupedChain.circuit TerminalGroupedCheck.circuit
    RefinedOddTable.costIs_sub (fun i => CostIs.assertion (by simpa only [AggModes.circuit,CostIs] using AggModes.cost i))
    core_cost (fun i => CostIs.assertion (by simpa only [TerminalGroupedCheck.circuit,CostIs] using TerminalGroupedCheck.cost i)) i


lemma odd_output_eq (i : Var GLVBuildTable.Inputs CF) (n : ℕ) :
    RefinedOddTable.circuit.output i n = ⟨GLVBuildTable.Pack.pack
      ((TableFreePattern.main ⟨⟨i,TableFreeTable.basesAt i n⟩,TableFreeTable.negPyAt i n,TableFreeTable.qNegYExpr i.Q.y (TableFreeTable.negQyAt i n) (TableFreeTable.basesAt i n).r2.y⟩).output (n+830)).raw,
      ⟨((TableFreePattern.main ⟨⟨i,TableFreeTable.basesAt i n⟩,TableFreeTable.negPyAt i n,TableFreeTable.qNegYExpr i.Q.y (TableFreeTable.negQyAt i n) (TableFreeTable.basesAt i n).r2.y⟩).output (n+830)).lows⟩⟩ := by
  rw [RefinedOddTable.output_identity]
  exact TableFreeTable.output_raw i n


def RawAffine (r : Var GLVBuildTable.RawTable CF) : Prop :=
    AffineFP r.t0 ∧
    AffineFP r.t1 ∧
    AffineFP r.t2 ∧
    AffineFP r.t3 ∧
    AffineFP r.t4 ∧
    AffineFP r.t5 ∧
    AffineFP r.t6 ∧
    AffineFP r.t7 ∧
    AffineFP r.t8 ∧
    AffineFP r.t9 ∧
    AffineFP r.t10 ∧
    AffineFP r.t11 ∧
    AffineFP r.t12 ∧
    AffineFP r.t13 ∧
    AffineFP r.t14 ∧
    AffineFP r.t15

def rawRows (r : Var GLVBuildTable.RawTable CF) := #v[r.t0,r.t1,r.t2,r.t3,r.t4,r.t5,r.t6,r.t7,r.t8,r.t9,r.t10,r.t11,r.t12,r.t13,r.t14,r.t15]

private lemma rows_affine (r : Var GLVBuildTable.RawTable CF) (h : RawAffine r) :
    ∀ j : Fin 16, AffineFP (rawRows r)[j] := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15

private lemma vector_pack_affine (es : Vector (Var FlaggedPoint CF) 16)
    (h : ∀ j : Fin 16, AffineFP es[j]) :
    AffineTableV (Vector.ofFn (fun j : Fin 16 => es[j].x))
      (Vector.ofFn (fun j : Fin 16 => es[j].y)) (Vector.ofFn (fun j : Fin 16 => es[j].isInf)) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    simpa only [Vector.getElem_ofFn] using (h ⟨j,hj⟩).1
  · intro j hj
    simpa only [Vector.getElem_ofFn] using (h ⟨j,hj⟩).2.1
  · intro j hj
    simpa only [Vector.getElem_ofFn] using (h ⟨j,hj⟩).2.2

lemma pack_affine (r : Var GLVBuildTable.RawTable CF) (h : RawAffine r) :
    AffineTableV (GLVBuildTable.Pack.pack r).tx (GLVBuildTable.Pack.pack r).ty
      (GLVBuildTable.Pack.pack r).tinf := vector_pack_affine (rawRows r) (rows_affine r h)

lemma odd_output_affine (i : Var GLVBuildTable.Inputs CF) (n : ℕ) :
    AffineTableV (RefinedOddTable.circuit.output i n).t.tx (RefinedOddTable.circuit.output i n).t.ty
      (RefinedOddTable.circuit.output i n).t.tinf := by
  rw [odd_output_eq]
  exact pack_affine _ (TableFreePattern.raw_affine _ _)

lemma odd_lows_affine (i : Var GLVBuildTable.Inputs CF) (n : ℕ) :
    ∀ (j : ℕ) (hj : j<8), AffineW ((RefinedOddTable.circuit.output i n).l.lows[j]'hj) := by
  rw [odd_output_eq]
  exact TableFreePattern.lows_affine _ _

def packValue {K : Type} (input : GLVBuildTable.RawTable K) : GLVBuildTable.Table K :=
  let es := #v[input.t0,input.t1,input.t2,input.t3,input.t4,input.t5,input.t6,input.t7,
    input.t8,input.t9,input.t10,input.t11,input.t12,input.t13,input.t14,input.t15]
  ⟨Vector.ofFn (fun j : Fin 16 => es[j].x),Vector.ofFn (fun j : Fin 16 => es[j].y),
    Vector.ofFn (fun j : Fin 16 => es[j].isInf)⟩

lemma eval_packValue (e : ProverEnvironment CF) (i : Var GLVBuildTable.RawTable CF) :
    eval e (GLVBuildTable.Pack.pack i)=packValue (eval e i) := by
  rcases i with ⟨⟨x0,y0,f0⟩,⟨x1,y1,f1⟩,⟨x2,y2,f2⟩,⟨x3,y3,f3⟩,⟨x4,y4,f4⟩,⟨x5,y5,f5⟩,⟨x6,y6,f6⟩,⟨x7,y7,f7⟩,⟨x8,y8,f8⟩,⟨x9,y9,f9⟩,⟨x10,y10,f10⟩,⟨x11,y11,f11⟩,⟨x12,y12,f12⟩,⟨x13,y13,f13⟩,⟨x14,y14,f14⟩,⟨x15,y15,f15⟩⟩
  simp only [GLVBuildTable.Pack.pack,packValue,circuit_norm,GLVBuildTable.Table.mk.injEq]
  refine ⟨?_,?_,?_⟩
  all_goals
    apply Vector.ext
    intro j hj
    interval_cases j <;> simp only [eval_vector,Vector.getElem_map,Vector.getElem_ofFn,circuit_norm]

lemma evOdd (e : ProverEnvironment CF) (r : Var TableFreeAssembly.Out CF) :
    eval e (⟨GLVBuildTable.Pack.pack r.raw,⟨r.lows⟩⟩ : Var TableFreeTable.Out CF) =
      ⟨eval e (GLVBuildTable.Pack.pack r.raw),⟨(eval e r).lows⟩⟩ := by
  cases r
  simp only [circuit_norm]
lemma evRawP (e : ProverEnvironment CF) (r : Var TableFreeAssembly.Out CF) : eval e r.raw=(eval e r).raw := by
  cases r;simp only [circuit_norm]

lemma odd_output_stable (i : Var GLVBuildTable.Inputs CF) (n : ℕ) {k : ℕ}
    {e e' : ProverEnvironment CF} (hag : e.AgreesBelow k e') (hk : n+11173≤k) :
    eval e (RefinedOddTable.circuit.output i n)=eval e' (RefinedOddTable.circuit.output i n) := by
  rw [odd_output_eq,evOdd,evOdd,eval_packValue,eval_packValue,evRawP,evRawP]
  have hraw := TableFreePattern.output_stable ⟨⟨i,TableFreeTable.basesAt i n⟩,TableFreeTable.negPyAt i n,TableFreeTable.qNegYExpr i.Q.y (TableFreeTable.negQyAt i n) (TableFreeTable.basesAt i n).r2.y⟩ (n+830) hag (by omega)
  rw [hraw]

lemma evTp (e : ProverEnvironment CF) (x : Var TableFreeTable.Out CF) : eval e x.t=(eval e x).t := by
  cases x;simp only [circuit_norm]
lemma evLp (e : ProverEnvironment CF) (x : Var TableFreeTable.Out CF) : eval e x.l=(eval e x).l := by
  cases x;simp only [circuit_norm]

structure AffineInput (i : Var Inputs CF) : Prop where
  P : AffineFP i.P
  Q : AffineFP i.Q
  active : Affine i.active
  u1s : Affine i.c.u1.sign
  u2s : Affine i.c.u2.sign
  v1s : Affine i.c.v1.sign
  v2s : Affine i.c.v2.sign
  u1b : AffineW i.c.u1.bits
  u2b : AffineW i.c.u2.bits
  v1b : AffineW i.c.v1.bits
  v2b : AffineW i.c.v2.bits

theorem shape (i : Var Inputs CF) (hi : AffineInput i) : IsR1CSCirc (main i) := by
  unfold main mainWith
  refine IsR1CSCirc.bind_out (RefinedOddTable.shape_call _ ⟨hi.P,hi.Q,hi.u1s,hi.u2s,hi.v1s,hi.v2s⟩) fun nt => ?_
  have ht := odd_output_affine (tableInput i) nt
  have hl := odd_lows_affine (tableInput i) nt
  refine IsR1CSCirc.bind (IsR1CSCirc.assertion (by
    simpa only [AggModes.circuit,IsR1CSCirc,circuit_norm,FormalCircuitBase.output,ElaboratedCircuit.output] using AggModes.shape (modeInput i (RefinedOddTable.circuit.output (tableInput i) nt).t)
      ⟨hi.active,ht.2.2,hi.u1b,hi.u2b,hi.v1b,hi.v2b⟩)) fun _ => ?_
  have hc : ComplementChain.AffineInput (chainInput i (RefinedOddTable.circuit.output (tableInput i) nt).t
      (RefinedOddTable.circuit.output (tableInput i) nt).l) :=
    ⟨hi.active,ht,hi.u1b,hi.u2b,hi.v1b,hi.v2b,fun j hj => hl j hj⟩
  refine IsR1CSCirc.bind_out (core_shape _ hc) fun nc => ?_
  have ho := core_affine _ hc nc
  apply IsR1CSCirc.assertion
  simpa only [TerminalGroupedCheck.circuit,IsR1CSCirc,circuit_norm,FormalCircuitBase.output,ElaboratedCircuit.output] using TerminalGroupedCheck.shape
    (terminalInput i (RefinedOddTable.circuit.output (tableInput i) nt).t
      (TerminalGroupedChain.circuit.output (chainInput i (RefinedOddTable.circuit.output (tableInput i) nt).t
        (RefinedOddTable.circuit.output (tableInput i) nt).l) nc))
    ⟨hi.active,ho.inf,ht.2.2 0 (by decide),ho.x,ht.1 0 (by decide),ht.2.1 0 (by decide),ho.yGroups⟩


private lemma mode_congr (i : Var Inputs CF) (t : Var GLVBuildTable.Table CF) (e e' : ProverEnvironment CF)
    (hi : eval e i=eval e' i) (ht : eval e t=eval e' t) : eval e (modeInput i t)=eval e' (modeInput i t) := by
  simpa only [eval_modeInput,circuit_norm] using congrArg₂ modeInput hi ht
private lemma chainEv_congr (i : Var Inputs CF) (t : Var GLVBuildTable.Table CF) (l : Var XHalves.Table.Outputs CF)
    (e e' : ProverEnvironment CF) (hi : eval e i=eval e' i) (ht : eval e t=eval e' t) (hl : eval e l=eval e' l) :
    eval e (chainInput i t l)=eval e' (chainInput i t l) := by
  simpa only [eval_chainInput,circuit_norm] using chain_congr hi ht hl

private lemma term_congr (i : Var Inputs CF) (t : Var GLVBuildTable.Table CF) (o : Var TerminalGroupedOutput.Outputs CF)
    (e e' : ProverEnvironment CF) (hi : eval e i=eval e' i) (ht : eval e t=eval e' t) (ho : eval e o=eval e' o) :
    eval e (terminalInput i t o)=eval e' (terminalInput i t o) := by
  have he := congrArg₂ (fun p (q : GLVBuildTable.Table CF × TerminalGroupedOutput.Outputs CF) => terminalInput p q.1 q.2) hi
    (show (eval e t,eval e o)=(eval e' t,eval e' o) from Prod.ext ht ho)
  simpa only [circuit_norm,eval_terminalInput] using he

theorem computableWitnesses : circuit.ComputableWitnesses := by
  intro n i env env'
  change Operations.forAllFlat n (Challenge.Utils.ComputableWitnessLemmas.FormalCircuitBase.computableWitnessCondition i env env') ((main i).operations n)
  apply FormalCircuitBase.Operations.forAllFlat_of_structuralComputableWitnesses
  simp only [main,mainWith,Circuit.bind_structuralComputableWitnesses_iff,
    FormalCircuit.subcircuit_structuralComputableWitnesses_iff,
    FormalAssertion.assertion_structuralComputableWitnesses_iff]
  refine ⟨?_,?_,?_,?_⟩
  · refine FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
      (Parent := Inputs) RefinedOddTable.circuit _ _ _ ?_ RefinedOddTable.computableWitnesses env env'
    intro k e e' _ _ hi
    simpa only [eval_tableInput,circuit_norm] using congrArg tableInput hi
  · refine FormalAssertion.assertion_flatStructuralComputableWitnesses_of_condition
      (Parent := Inputs) AggModes.circuit _ _ _ ?_ AggModes.computableWitnesses env env'
    intro k e e' hk hag hi
    have ht := odd_output_stable (tableInput i) n hag (by
      simpa only [circuit_norm,RefinedOddTable.localLength,FormalCircuitBase.localLength,odd_length] using hk)
    have ht' : eval e (RefinedOddTable.circuit.output (tableInput i) n).t = eval e' (RefinedOddTable.circuit.output (tableInput i) n).t := by
      rw [evTp,evTp,ht]
    exact mode_congr _ _ e e' hi ht'
  · refine FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
      (Parent := Inputs) TerminalGroupedChain.circuit _ _ _ ?_ core_cw env env'
    intro k e e' hk hag hi
    have hk' : n+11173≤k := by
      simpa only [circuit_norm,RefinedOddTable.localLength,FormalCircuitBase.localLength,odd_length,mode_length,Nat.add_zero] using hk
    have ht := odd_output_stable (tableInput i) n hag hk'
    have ht' : eval e (RefinedOddTable.circuit.output (tableInput i) n).t = eval e' (RefinedOddTable.circuit.output (tableInput i) n).t := by
      rw [evTp,evTp,ht]
    have hl' : eval e (RefinedOddTable.circuit.output (tableInput i) n).l = eval e' (RefinedOddTable.circuit.output (tableInput i) n).l := by
      rw [evLp,evLp,ht]
    have hq : eval e (chainInput i (RefinedOddTable.circuit.output (tableInput i) n).t
          (RefinedOddTable.circuit.output (tableInput i) n).l) =
        eval e' (chainInput i (RefinedOddTable.circuit.output (tableInput i) n).t
          (RefinedOddTable.circuit.output (tableInput i) n).l) := by
      exact chainEv_congr _ _ _ e e' hi ht' hl'
    simpa only [circuit_norm,RefinedOddTable.localLength,FormalCircuitBase.localLength,odd_length] using hq
  · refine FormalAssertion.assertion_flatStructuralComputableWitnesses_of_condition
      (Parent := Inputs) TerminalGroupedCheck.circuit _ _ _ ?_ TerminalGroupedCheck.computableWitnesses env env'
    intro k e e' hk hag hi
    have hk' : chainOffset i n + 65974 ≤ k := by
      simpa only [chainOffset,tableVar,oddVar,circuit_norm,TerminalGroupedChain.coreLength] using hk
    have hoff : chainOffset i n = n+11173+0 := by
      have hm : AggModes.circuit.localLength (modeInput i (tableVar i n)) = 0 := mode_length _
      have ho : RefinedOddTable.circuit.localLength (tableInput i) = 11173 := odd_length _
      unfold chainOffset
      rw [hm,ho]
    have ho := odd_output_stable (tableInput i) n hag (by omega)
    have ht : eval e (tableVar i n) = eval e' (tableVar i n) := by
      unfold tableVar oddVar;rw [evTp,evTp,ho]
    have hl : eval e (halvesVar i n) = eval e' (halvesVar i n) := by
      unfold halvesVar oddVar;rw [evLp,evLp,ho]
    have hci : eval e (chainInput i (tableVar i n) (halvesVar i n)) = eval e' (chainInput i (tableVar i n) (halvesVar i n)) := by
      exact chainEv_congr _ _ _ e e' hi ht hl
    have hr := TerminalGroupedChain.coreOutput_stable (chainInput i (tableVar i n) (halvesVar i n)) (chainOffset i n) hci hag hk'
    exact term_congr _ _ _ e e' hi ht hr

end Solution.Secp256k1ScalarMul.Radix16LazyScalarMul.GroupCheck

end CoalescedSource2

