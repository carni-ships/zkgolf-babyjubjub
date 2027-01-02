import Solution.Secp256k1ScalarMul.TerminalGroupedChainProofs
import Solution.Secp256k1ScalarMul.TerminalGroupedCheck
import Solution.Secp256k1ScalarMul.ComplementRefinedTable
import Solution.Secp256k1ScalarMul.Lazy_LazyScalarMulScalarCost
import Solution.Secp256k1ScalarMul.Radix16PackGoalGlue
import Solution.Secp256k1ScalarMul.Radix16PackTerminal

/- Source: Solution.Secp256k1ScalarMul.Radix16LazyScalarMulGroup -/
section CoalescedSource0




namespace Solution.Secp256k1ScalarMul.Radix16LazyScalarMul.GroupCheck
open LazyScalarMul
open Lazy
open Solution.Secp256k1ScalarMulFixedBase LazyVar SparseX
set_option maxHeartbeats 150000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

def terminalBaseInput {K : Type} (i : Inputs K) (t : GLVBuildTable.Table K)
    (o : Radix16Step.Outputs K) : Radix16Terminal.Inputs K :=
  ⟨i.active,o.inf,o.x,o.y,t.tx[0],t.ty[0],t.tinf[0]⟩

def terminalInput {K : Type} (i : Inputs K) (t : GLVBuildTable.Table K)
    (o : TerminalGroupedOutput.Outputs K) : TerminalGroupedCheck.Inputs K :=
  ⟨terminalBaseInput i t o.point,o.yGroups⟩

variable {l : XHalves.Table.Outputs CF}

lemma endpoint_canonical_iff {i : Inputs CF} {t : GLVBuildTable.Table CF} {o : Radix16Step.Outputs CF}
    (hf : i.active=1 → t.tinf[0]=0) :
    Endpoint i t (Radix16Relaxed.canonical o) ↔ Endpoint i t o := by
  constructor
  · rintro ⟨hi,he⟩
    refine ⟨hi,fun ha => ?_⟩
    have h0 : o.inf=0 := hi.trans (hf ha)
    simpa only [Radix16Relaxed.canonical,h0,zero_ne_one,if_false] using he ha
  · rintro ⟨hi,he⟩
    refine ⟨hi,fun ha => ?_⟩
    have h0 : o.inf=0 := hi.trans (hf ha)
    simpa only [Radix16Relaxed.canonical,h0,zero_ne_one,if_false] using he ha

lemma math_sound_relaxed {i : Inputs CF} {t : GLVBuildTable.Table CF} {o : Radix16Step.Outputs CF}
    (hi : Assumptions i) (ht : OddTable.Spec (tableInput i) t)
    (hm : Modes.Spec (modeInput i t)) (ho : ComplementChain.Spec 64 (chainInput i t l) o)
    (he : Endpoint i t o) : Spec i :=
  math_sound hi ht hm (ComplementChain.canonical_spec ho)
    ((endpoint_canonical_iff (fun ha => hm.2.1 ha 0)).mpr he)

lemma terminal_complete_relaxed {i : Inputs CF} {t : GLVBuildTable.Table CF} {o : Radix16Step.Outputs CF}
    (hi : Assumptions i) (ht : OddTable.Spec (tableInput i) t) (hs : Spec i)
    (ho : ComplementChain.Spec 64 (chainInput i t l) o) : Endpoint i t o := by
  have hm := mode_complete hi ht hs
  exact (endpoint_canonical_iff (fun ha => hm.2.1 ha 0)).mp
    (terminal_complete hi ht hs (ComplementChain.canonical_spec ho))

lemma terminal_ready {i : Inputs CF} {t : GLVBuildTable.Table CF} {o : Radix16Step.Outputs CF}
    (ht : OddTable.Spec (tableInput i) t) (hm : Modes.Spec (modeInput i t))
    (ho : ComplementChain.Spec 64 (chainInput i t l) o) : Radix16Terminal.Assumptions (terminalBaseInput i t o) :=
  ⟨hm.1,fun _ => ⟨ho.1.2.1,ho.1.2.2.1,(ht 0).1.2.1.1,(ht 0).1.2.2.1.1⟩⟩

lemma grouped_terminal_ready {i : Inputs CF} {t : GLVBuildTable.Table CF}
    {o : TerminalGroupedOutput.Outputs CF}
    (ht : OddTable.Spec (tableInput i) t) (hm : Modes.Spec (modeInput i t))
    (ho : TerminalGroupedChain.Spec (chainInput i t l) o) :
    TerminalGroupedCheck.Assumptions (terminalInput i t o) :=
  ⟨terminal_ready ht hm ho.1,ho.2⟩

/-- Derived from the actual odd table and constrained Modes; never arbitrary metadata. -/
lemma paired_chain_ready {i : Inputs CF} {t : GLVBuildTable.Table CF}
    (h : Assumptions i) (ht : OddTable.Spec (tableInput i) t)
    (hm : Modes.Spec (modeInput i t)) :
    ComplementChain.PairedInputAssumptions (chainInput i t l) :=
  ⟨chain_ready h ht hm,fun ha => ComplementLookup.paired_of_oddTable
    (table_ready h) ht (hm.2.1 ha)⟩

/-- Actual PatTable x-zero provenance discharges the existing core contract.
No y-zero fact is assumed: the core retains its independent 8/8 seed. The low
halves come straight from the table's byte-checked coordinates. -/
lemma refined_chain_ready {i : Inputs CF} {o : TableFreeTable.Out CF}
    (h : Assumptions i) (ht : RefinedOddTable.Spec (tableInput i) o)
    (hm : Modes.Spec (modeInput i o.t)) :
    ComplementChain.PairedAssumptions (chainInput i o.t o.l) := by
  have hb := paired_chain_ready (l := o.l) h ht.1.1 hm
  rcases hb.1 with ⟨ha,hv,h0,h1,h2,h3,hf⟩
  refine ⟨⟨ha,⟨hv,ht.1.2,h0,h1,h2,h3⟩,hf⟩,hb.2,?_,?_⟩
  · intro hactive
    exact (hm.2.2 hactive).2.2.2.2
  · intro j
    have hl := ht.2
    fin_cases j
    · exact hl 0
    · exact hl 1
    · exact hl 2
    · exact hl 3
    · exact hl 4
    · exact hl 5
    · exact hl 6
    · exact hl 7

/-- Actual table validity provides Boolean flags; no public assumption is added. -/
lemma agg_mode_ready {i : Inputs CF} {t : GLVBuildTable.Table CF}
    (ht : OddTable.Spec (tableInput i) t) : AggModes.Assumptions (modeInput i t) :=
  fun j => (ht j).1.1

lemma terminal_spec_eq (i : Inputs CF) (t : GLVBuildTable.Table CF)
    (o : TerminalGroupedOutput.Outputs CF) :
    TerminalGroupedCheck.Spec (terminalInput i t o) = Endpoint i t o.point := rfl

/-- The public caller fixes P.isInf to literal zero. Q remains arbitrary valid. -/
def FastAssumptions (i : Inputs CF) : Prop := Assumptions i ∧ i.P.isInf=0
lemma fast_table_ready {i : Inputs CF} (h : Assumptions i) (hf : i.P.isInf=0) :
    RefinedOddTable.Assumptions (tableInput i) := ⟨table_ready h,hf,q_canon h⟩

lemma odd_assumptions : RefinedOddTable.circuit.Assumptions = RefinedOddTable.Assumptions := rfl
lemma odd_spec : RefinedOddTable.circuit.Spec = RefinedOddTable.Spec := rfl
lemma mode_assumptions : AggModes.circuit.Assumptions = AggModes.Assumptions := rfl
lemma mode_spec : AggModes.circuit.Spec = Modes.Spec := rfl
lemma chain_assumptions : TerminalGroupedChain.circuit.Assumptions = ComplementChain.PairedAssumptions := TerminalGroupedChain.circuit_assumptions
lemma chain_spec : TerminalGroupedChain.circuit.Spec = TerminalGroupedChain.Spec := TerminalGroupedChain.circuit_spec
lemma terminal_assumptions : TerminalGroupedCheck.circuit.Assumptions = TerminalGroupedCheck.Assumptions := rfl
lemma terminal_spec : TerminalGroupedCheck.circuit.Spec = TerminalGroupedCheck.Spec := rfl
lemma odd_length (i : Var GLVBuildTable.Inputs CF) :
    RefinedOddTable.circuit.elaborated.localLength i = 11173 := RefinedOddTable.localLength i
lemma mode_length (i : Var Modes.Inputs CF) :
    AggModes.circuit.elaborated.localLength i = 0 := rfl
private lemma elaboratedLength {I O : TypeMap} [ProvableType I] [ProvableType O]
    (c : FormalCircuit CF I O) (i : Var I CF) (n : ℕ) (h : c.localLength i=n) :
    c.elaborated.localLength i=n := h
lemma chain_length (i : Var Radix16Chain.Inputs CF) :
    TerminalGroupedChain.circuit.elaborated.localLength i = 65974 :=
  elaboratedLength TerminalGroupedChain.circuit i 65974 (TerminalGroupedChain.coreLength i)
lemma terminal_length (i : Var TerminalGroupedCheck.Inputs CF) :
    TerminalGroupedCheck.circuit.elaborated.localLength i = 139 := rfl
private lemma odd_channels : RefinedOddTable.circuit.channelsWithRequirements = [] := rfl
private lemma mode_channels : AggModes.circuit.channelsWithRequirements = [] := rfl
private lemma chain_channels : TerminalGroupedChain.circuit.channelsWithRequirements = [] :=
  TerminalGroupedChain.circuit_channels
private lemma terminal_channels : TerminalGroupedCheck.circuit.channelsWithRequirements = [] := rfl

attribute [local irreducible] RefinedOddTable.circuit AggModes.circuit TerminalGroupedChain.circuit TerminalGroupedCheck.circuit TableFreeTable.elaborated

def mainWith (odd : FormalCircuit CF GLVBuildTable.Inputs TableFreeTable.Out)
    (mode : FormalAssertion CF Modes.Inputs) (chain : FormalCircuit CF Radix16Chain.Inputs TerminalGroupedOutput.Outputs)
    (term : FormalAssertion CF TerminalGroupedCheck.Inputs) (i : Var Inputs CF) : Circuit CF Unit := do
  let o ← subcircuit odd (tableInput i)
  assertion mode (modeInput i o.t)
  let c ← subcircuit chain (chainInput i o.t o.l)
  assertion term (terminalInput i o.t c)

private noncomputable def elaboratedWith
    (odd : FormalCircuit CF GLVBuildTable.Inputs TableFreeTable.Out)
    (mode : FormalAssertion CF Modes.Inputs) (chain : FormalCircuit CF Radix16Chain.Inputs TerminalGroupedOutput.Outputs)
    (term : FormalAssertion CF TerminalGroupedCheck.Inputs)
    (ho : ∀ i, odd.elaborated.localLength i=11173)
    (hm : ∀ i, mode.elaborated.localLength i=0)
    (hc : ∀ i, chain.elaborated.localLength i=65974)
    (ht : ∀ i, term.elaborated.localLength i=139) :
    ElaboratedCircuit CF Inputs unit (mainWith odd mode chain term) := by
  let e : ElaboratedCircuit CF Inputs unit (mainWith odd mode chain term) := by
    refine ExplicitCircuits.toElaborated _ ?explicit ?elaborated
    · infer_explicit_circuits
    · constructor
      · dsimp only [autoParam]
        intros
        dsimp (config := { instances := true }) only [explicit_circuit_norm]
        simp only [ho,hm,hc,ht]
      · dsimp only [autoParam]; intros; rfl
  exact { e with
    localLength := fun _ => 77286
    localLength_eq := by
      intro i n
      rw [e.localLength_eq]
      dsimp (config := { instances := true }) only [e,explicit_circuit_norm]
      simp only [ho,hm,hc,ht,Nat.reduceAdd] }

noncomputable def main := mainWith RefinedOddTable.circuit AggModes.circuit TerminalGroupedChain.circuit TerminalGroupedCheck.circuit

noncomputable instance elaborated : ElaboratedCircuit CF Inputs unit main :=
  elaboratedWith RefinedOddTable.circuit AggModes.circuit TerminalGroupedChain.circuit TerminalGroupedCheck.circuit
    odd_length mode_length chain_length terminal_length

lemma evT (e : Environment CF) (x : Var TableFreeTable.Out CF) : ProvableStruct.eval e x.t=(ProvableStruct.eval e x).t := by
  cases x;simp only [circuit_norm]
lemma evL (e : Environment CF) (x : Var TableFreeTable.Out CF) : ProvableStruct.eval e x.l=(ProvableStruct.eval e x).l := by
  cases x;simp only [circuit_norm]

lemma eval_tableInput (e : Environment CF) (i : Var Inputs CF) :
    ProvableStruct.eval e (tableInput i)=tableInput (eval e i) := by
  rcases i with ⟨P,Q,⟨⟨s1,b1⟩,⟨s2,b2⟩,⟨s3,b3⟩,⟨s4,b4⟩⟩,a⟩
  simp only [tableInput,buildInput,circuit_norm]
lemma eval_modeInput (e : Environment CF) (i : Var Inputs CF) (t : Var GLVBuildTable.Table CF) :
    ProvableStruct.eval e (modeInput i t)=modeInput (eval e i) (eval e t) := by
  cases i; cases t
  simp only [modeInput,circuit_norm]
lemma eval_chainInput (e : Environment CF) (i : Var Inputs CF) (t : Var GLVBuildTable.Table CF)
    (l : Var XHalves.Table.Outputs CF) :
    ProvableStruct.eval e (chainInput i t l)=chainInput (eval e i) (eval e t) (eval e l) := by
  rcases i with ⟨P,Q,⟨⟨s1,b1⟩,⟨s2,b2⟩,⟨s3,b3⟩,⟨s4,b4⟩⟩,a⟩
  cases t
  cases l
  simp only [chainInput,circuit_norm]
lemma eval_halvesInput (e : Environment CF) (t : Var GLVBuildTable.Table CF) :
    ProvableStruct.eval e (halvesInput t)=halvesInput (eval e t) := by
  cases t
  simp only [halvesInput,circuit_norm,eval_vector,Vector.getElem_map,Vector.map_mk,List.map_toArray,
    List.map_cons,List.map_nil]
lemma eval_terminalInput (e : Environment CF) (i : Var Inputs CF)
    (t : Var GLVBuildTable.Table CF) (o : Var TerminalGroupedOutput.Outputs CF) :
    ProvableStruct.eval e (terminalInput i t o)=terminalInput (eval e i) (eval e t) (eval e o) := by
  cases i; cases t
  rcases o with ⟨⟨oi,ox,oy⟩,yg⟩
  simp only [terminalInput,terminalBaseInput,circuit_norm,eval_vector,Vector.getElem_map]

attribute [local irreducible] tableInput modeInput chainInput terminalInput halvesInput
attribute [local circuit_norm ↓ high] eval_tableInput eval_modeInput eval_chainInput eval_terminalInput eval_halvesInput

noncomputable def oddVar (i : Var Inputs CF) (n : ℕ) := RefinedOddTable.circuit.output (tableInput i) n
noncomputable def tableVar (i : Var Inputs CF) (n : ℕ) := (oddVar i n).t
noncomputable def halvesVar (i : Var Inputs CF) (n : ℕ) := (oddVar i n).l
noncomputable def chainOffset (i : Var Inputs CF) (n : ℕ) :=
  n + RefinedOddTable.circuit.localLength (tableInput i) +
    AggModes.circuit.localLength (modeInput i (tableVar i n))
noncomputable def chainVar (i : Var Inputs CF) (n : ℕ) :=
  TerminalGroupedChain.circuit.output (chainInput i (tableVar i n) (halvesVar i n)) (chainOffset i n)

theorem soundness : FormalAssertion.Soundness CF main FastAssumptions Spec := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm] at h_assumptions
  rcases h_assumptions with ⟨h_assumptions,h_finite⟩
  simp only [main,mainWith,circuit_norm,odd_assumptions,odd_spec,
    mode_assumptions,mode_spec,
    chain_assumptions,chain_spec,terminal_assumptions,terminal_spec,evT,evL] at h_holds ⊢
  obtain ⟨ht,hm,hc,he⟩ := h_holds
  let od := eval env (oddVar input_var i₀)
  let ov := eval env (chainVar input_var i₀)
  have htr : RefinedOddTable.Spec (tableInput (ProvableStruct.eval env input_var)) od := by
    have h := ht (by simpa only [eval_tableInput,circuit_norm] using fast_table_ready h_assumptions h_finite)
    simpa only [od,oddVar,eval_tableInput,circuit_norm] using h
  have ht' := htr.1.1
  have hmAss := agg_mode_ready (t := od.t) ht'
  have hm' : Modes.Spec (modeInput (ProvableStruct.eval env input_var) od.t) := by
    have h := hm (by simpa only [od,oddVar,eval_modeInput,circuit_norm] using hmAss)
    simpa only [od,oddVar,eval_modeInput,circuit_norm] using h
  have hcAss := refined_chain_ready h_assumptions htr hm'
  have hc' : TerminalGroupedChain.Spec (chainInput (ProvableStruct.eval env input_var) od.t od.l) ov := by
    have h := hc (by simpa only [od,oddVar,eval_chainInput,circuit_norm] using hcAss)
    simpa only [ov,od,chainVar,chainOffset,oddVar,tableVar,halvesVar,eval_chainInput,evT,evL,circuit_norm] using h
  have heAss := grouped_terminal_ready ht' hm' hc'
  have he' : TerminalGroupedCheck.Spec (terminalInput (ProvableStruct.eval env input_var) od.t ov) := by
    have h := he (by simpa only [ov,od,chainVar,chainOffset,oddVar,tableVar,halvesVar,eval_terminalInput,terminalInput,eval_vector,Vector.getElem_map,evT,evL,circuit_norm] using heAss)
    simpa only [ov,od,chainVar,chainOffset,oddVar,tableVar,halvesVar,eval_terminalInput,evT,evL,circuit_norm] using h
  refine ⟨?_,Or.inr ?_,Or.inr ?_,Or.inr ?_,Or.inr ?_⟩
  · simpa only [circuit_norm] using math_sound_relaxed h_assumptions ht' hm' hc'.1 ((terminal_spec_eq _ _ _).mp he')
  · simpa only [eval_tableInput,circuit_norm] using fast_table_ready h_assumptions h_finite
  · simpa only [od,oddVar,eval_modeInput,circuit_norm] using hmAss
  · simpa only [od,oddVar,eval_chainInput,circuit_norm] using hcAss
  · simpa only [ov,od,chainVar,chainOffset,oddVar,tableVar,halvesVar,eval_terminalInput,terminalInput,eval_vector,Vector.getElem_map,evT,evL,circuit_norm] using heAss

theorem completeness : FormalAssertion.Completeness CF main FastAssumptions Spec := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm] at h_assumptions h_spec
  rcases h_assumptions with ⟨h_assumptions,h_finite⟩
  simp only [main,mainWith,circuit_norm,odd_assumptions,odd_spec,
    mode_assumptions,mode_spec,
    chain_assumptions,chain_spec,terminal_assumptions,terminal_spec,evT,evL] at h_env ⊢
  obtain ⟨ht,hc⟩ := h_env
  let od := eval env (oddVar input_var i₀)
  let ov := eval env (chainVar input_var i₀)
  have htr : RefinedOddTable.Spec (tableInput (ProvableStruct.eval env input_var)) od := by
    have h := ht (by simpa only [eval_tableInput,circuit_norm] using fast_table_ready h_assumptions h_finite)
    simpa only [od,oddVar,eval_tableInput,circuit_norm] using h
  have ht' := htr.1.1
  have hm := mode_complete h_assumptions ht' h_spec
  have hcAss := refined_chain_ready h_assumptions htr hm
  have hc' : TerminalGroupedChain.Spec (chainInput (ProvableStruct.eval env input_var) od.t od.l) ov := by
    have h := hc (by simpa only [od,oddVar,eval_chainInput,circuit_norm] using hcAss)
    simpa only [ov,od,chainVar,chainOffset,oddVar,tableVar,halvesVar,eval_chainInput,evT,evL,circuit_norm] using h
  have heAss := grouped_terminal_ready ht' hm hc'
  have he := terminal_complete_relaxed h_assumptions ht' h_spec hc'.1
  refine ⟨?_,⟨?_,?_⟩,?_,?_,?_⟩
  · simpa only [eval_tableInput,circuit_norm] using fast_table_ready h_assumptions h_finite
  · simpa only [od,oddVar,eval_modeInput,circuit_norm] using agg_mode_ready (t := od.t) ht'
  · simpa only [od,oddVar,eval_modeInput,circuit_norm] using hm
  · simpa only [od,oddVar,eval_chainInput,circuit_norm] using hcAss
  · simpa only [ov,od,chainVar,chainOffset,oddVar,tableVar,halvesVar,eval_terminalInput,terminalInput,eval_vector,Vector.getElem_map,evT,evL,circuit_norm] using heAss
  · simpa only [←terminal_spec_eq,ov,od,chainVar,chainOffset,oddVar,tableVar,halvesVar,eval_terminalInput,evT,evL,circuit_norm] using he

noncomputable def circuit : FormalAssertion CF Inputs where
  main; elaborated; Spec; soundness; completeness
  Assumptions := FastAssumptions
  requirementsChannelsLawful := by
    intro i n
    simp only [main,mainWith,circuit_norm,odd_channels,mode_channels,chain_channels,terminal_channels]

end Solution.Secp256k1ScalarMul.Radix16LazyScalarMul.GroupCheck

end CoalescedSource0

