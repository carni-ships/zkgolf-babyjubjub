import Solution.Secp256k1ScalarMul.TableFreeAddCW
import Solution.Secp256k1ScalarMul.TableFreeSign
import Solution.Secp256k1ScalarMul.TableFreePattern

section
namespace Solution.Secp256k1ScalarMul.TableFreeSign
open TableFreeDonor (K)
open Challenge.CostR1CS Cost TableFreeCW
open Solution.Secp256k1ScalarMulFixedBase
open TableFreeSwap
open private evO evZ from Solution.Secp256k1ScalarMul.TableFreeSign
set_option maxHeartbeats 250000
private lemma zeroAff : AffineW (zero : Var W K) := by intro j hj;rw [zero,Vector.getElem_replicate];exact Affine.const _
private lemma negAff (v : Var W K) (hv : AffineW v) : AffineW (neg v) := by intro j hj;rw [neg,Vector.getElem_map];exact (hv _ _).neg
private lemma pack16Aff (v : Var W K) (hv : AffineW v) : AffineW (TableFreeLows.pack16 v) := by
  intro j hj;change j<4 at hj
  interval_cases j <;> simp only [TableFreeLows.pack16,Vector.getElem_mk,List.getElem_toArray,List.getElem_cons_zero,List.getElem_cons_succ] <;>
    exact Affine.add (Affine.add (hv _ _) (Affine.fconst_mul _ (hv _ _))) (Affine.fconst_mul _ (Affine.add (hv _ _) (Affine.fconst_mul _ (hv _ _))))
lemma shape (i : Var Pt K) (hi : PtAff i) : IsR1CSCirc (main i) := by
  unfold main
  refine IsR1CSCirc.bind_out (TableFreeStructure.mux _ _ _ hi.1.2.2 zeroAff hi.2.1) fun _=>?_
  exact IsR1CSCirc.bind_out (TableFreeStructure.mux _ _ _ hi.1.2.2 zeroAff hi.2.2) fun _=>IsR1CSCirc.pure _
private lemma out (i : Var Pt K) (n : ℕ) :
    let x := (Mux.circuit (M:=W)).output (sel i.point.isInf i.x) n
    let y := (Mux.circuit (M:=W)).output (sel i.point.isInf i.y) (n+16)
    let px := TableFreeLows.pack16 x
    let py := TableFreeLows.pack16 y
    circuit.output i n = mk ⟨⟨px,py,i.point.isInf⟩,⟨px,i.negY,i.point.isInf⟩⟩ x y i.negY py := rfl
lemma aff (i : Var Pt K) (n : ℕ) (hi : PtAff i) (hny : AffineW i.negY) : PtAff (circuit.output i n).pos ∧ PtAff (circuit.output i n).neg := by
  let x := (Mux.circuit (M:=W)).output (sel i.point.isInf i.x) n
  let y := (Mux.circuit (M:=W)).output (sel i.point.isInf i.y) (n+16)
  have hx:=(affineProvable_sub_mux (sel i.point.isInf i.x) n).affineW
  have hy:=(affineProvable_sub_mux (sel i.point.isInf i.y) (n+16)).affineW
  have hpx:=pack16Aff x hx
  have hpy:=pack16Aff y hy
  rw [out];exact ⟨⟨⟨hpx,hpy,hi.1.2.2⟩,hx,hy⟩,⟨⟨hpx,hny,hi.1.2.2⟩,hx,negAff _ hy⟩⟩
private lemma inp (i : Var Pt K) (e e' : ProverEnvironment K) (hi : eval e i=eval e' i) :
   eval e i.point=eval e' i.point ∧ eval e (sel i.point.isInf i.x)=eval e' (sel i.point.isInf i.x) ∧ eval e (sel i.point.isInf i.y)=eval e' (sel i.point.isInf i.y) ∧ eval e i.negY=eval e' i.negY := by
  rcases i with ⟨⟨px,py,f⟩,x,y,ny⟩
  simp only [sel,circuit_norm,Pt.mk.injEq,FlaggedPoint.mk.injEq,Mux.Inputs.mk.injEq,evZ,true_and] at hi ⊢
  exact ⟨hi.1,⟨hi.1.2.2,hi.2.1⟩,⟨hi.1.2.2,hi.2.2.1⟩,hi.2.2.2⟩
private lemma pack16Eq (v : Var W K) (e e' : ProverEnvironment K) (hv : eval e v=eval e' v) :
    eval e (TableFreeLows.pack16 v)=eval e' (TableFreeLows.pack16 v) := by
  have hw := TableFreeWordCW.word e e' v hv
  have h : (TableFreeLows.pack16 v).map (Expression.eval e.toEnvironment) =
           (TableFreeLows.pack16 v).map (Expression.eval e'.toEnvironment) := by
    rw [TableFreeLows.eval_pack16, TableFreeLows.eval_pack16, hw]
  simpa only [circuit_norm] using h
private lemma outEq (px py ny : Var Emu K) (f : Expression K) (e e' : ProverEnvironment K)
    (hx : eval e px=eval e' px) (hy : eval e py=eval e' py) (hny : eval e ny=eval e' ny)
    (hf : Expression.eval e.toEnvironment f=Expression.eval e'.toEnvironment f) :
    eval e (⟨⟨px,py,f⟩,⟨px,ny,f⟩⟩ : Var TableFreeCanon.Out K)=
      eval e' (⟨⟨px,py,f⟩,⟨px,ny,f⟩⟩ : Var TableFreeCanon.Out K) := by
  simp only [circuit_norm,TableFreeCanon.Out.mk.injEq,FlaggedPoint.mk.injEq] at hx hy hny ⊢
  exact ⟨⟨hx,hy,hf⟩,⟨hx,hny,hf⟩⟩
section
attribute [local irreducible] Mux.circuit
lemma cw : circuit.ComputableWitnesses := by
  apply cert (c:=circuit);intro n i;change Runs i n (main i);unfold main
  refine bind (TableFreeWordCW.mux i _ _ (fun _ e e' _ _ hi=>(inp i e e' hi).2.1)) ?_
  exact bind (TableFreeWordCW.mux i _ _ (fun _ e e' _ _ hi=>(inp i e e' hi).2.2.1)) (pure_ _ _ _)
private lemma resultEq (r : Var TableFreeCanon.Out K) (x y : Var W K) (ny py : Var Emu K) (e e' : ProverEnvironment K)
    (hr : eval e r=eval e' r) (hx : eval e x=eval e' x) (hy : eval e y=eval e' y) (hny : eval e ny=eval e' ny) (hpy : eval e py=eval e' py) :
    eval e (mk r x y ny py)=eval e' (mk r x y ny py) := by
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,evO] at hr ⊢
  rw [hr,TableFreeWordCW.word e e' x hx,TableFreeWordCW.word e e' y hy,TableFreeWordCW.word e e' ny hny,TableFreeWordCW.word e e' py hpy]
lemma stable (i : Var Pt K) (n : ℕ) {k : ℕ} {e e' : ProverEnvironment K} (hi : eval e i=eval e' i) (he : e.AgreesBelow k e') (hk : n+32≤k) :
    eval e (circuit.output i n)=eval e' (circuit.output i n) := by
  have hx := TableFreeWordCW.stableMux (sel i.point.isInf i.x) n he (by change n+16≤k;omega)
  have hy := TableFreeWordCW.stableMux (sel i.point.isInf i.y) (n+16) he (by change n+16+16≤k;omega)
  have hpx := pack16Eq _ e e' hx
  have hpy := pack16Eq _ e e' hy
  have hf : Expression.eval e.toEnvironment i.point.isInf=Expression.eval e'.toEnvironment i.point.isInf :=
    (Lazy.OddTable.point_parts (inp i e e' hi).1).2.2
  have hny := (inp i e e' hi).2.2.2
  rw [out];exact resultEq _ _ _ _ _ e e' (outEq _ _ _ _ e e' hpx hpy hny hf) hx hy hny hpy
end
end Solution.Secp256k1ScalarMul.TableFreeSign
end

section
namespace Solution.Secp256k1ScalarMul.TableFreeAssembly
open TableFreeDonor (K)
open Challenge.Utils.ComputableWitnessLemmas TableFreeCW Challenge.CostR1CS Cost PatTable.Assemble
set_option maxHeartbeats 350000
set_option maxRecDepth 17000
def Aff (i : Var Inputs K) := TableFreeSwap.PtAff i.up ∧ TableFreeSwap.PtAff i.um ∧ TableFreeSwap.PtAff i.vp ∧ TableFreeSwap.PtAff i.vm ∧
  AffineW i.up.negY ∧ AffineW i.um.negY ∧ AffineW i.vp.negY ∧ AffineW i.vm.negY
private lemma len1 (i : Var TableFreeSetup.Inputs K) : TableFreeSetup.circuit.localLength i=57 := by rfl
private lemma len2 (i : Var TableFreeSwap.Pt K) : TableFreeSign.circuit.localLength i=32 := by rfl
private lemma len3 (i : Var TableFreePairEntry.Inputs K) : TableFreePairEntry.circuit.localLength i=1659 := TableFreePairEntry.len i
attribute [local irreducible] isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS
section
variable (a b : Var TableFreeSetup.Inputs K) (c d : Var TableFreeSwap.Pt K) (i0 i1 i2 i3 : Var TableFreePairEntry.Inputs K) (r : Var Out K)
private lemma fs (ha : AffineW a.x ∧ AffineW a.y) (hb : AffineW b.x ∧ AffineW b.y) (hc : TableFreeSwap.PtAff c) (hd : TableFreeSwap.PtAff d)
    (hi0 : TableFreePairAdd.Aff i0.base ∧ AffineW i0.pNegY) (hi1 : TableFreePairAdd.Aff i1.base ∧ AffineW i1.pNegY)
    (hi2 : TableFreePairAdd.Aff i2.base ∧ AffineW i2.pNegY) (hi3 : TableFreePairAdd.Aff i3.base ∧ AffineW i3.pNegY) :
    IsR1CSCirc (frame TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit a b c d i0 i1 i2 i3 r) := by
  unfold frame
  refine IsR1CSCirc.bind (IsR1CSCirc.subcircuit (circuit:=TableFreeSetup.circuit) (TableFreeSetup.shape a ha.1 ha.2)) fun _=>?_
  refine IsR1CSCirc.bind (IsR1CSCirc.subcircuit (circuit:=TableFreeSetup.circuit) (TableFreeSetup.shape b hb.1 hb.2)) fun _=>?_
  refine IsR1CSCirc.bind (IsR1CSCirc.subcircuit (circuit:=TableFreeSign.circuit) (TableFreeSign.shape c hc)) fun _=>?_
  refine IsR1CSCirc.bind (IsR1CSCirc.subcircuit (circuit:=TableFreeSign.circuit) (TableFreeSign.shape d hd)) fun _=>?_
  refine IsR1CSCirc.bind (IsR1CSCirc.subcircuit (circuit:=TableFreePairEntry.circuit) (TableFreePairEntry.shape i0 hi0.1 hi0.2)) fun _=>?_
  refine IsR1CSCirc.bind (IsR1CSCirc.subcircuit (circuit:=TableFreePairEntry.circuit) (TableFreePairEntry.shape i1 hi1.1 hi1.2)) fun _=>?_
  refine IsR1CSCirc.bind (IsR1CSCirc.subcircuit (circuit:=TableFreePairEntry.circuit) (TableFreePairEntry.shape i2 hi2.1 hi2.2)) fun _=>?_
  refine IsR1CSCirc.bind (IsR1CSCirc.subcircuit (circuit:=TableFreePairEntry.circuit) (TableFreePairEntry.shape i3 hi3.1 hi3.2)) fun _=>?_
  exact IsR1CSCirc.pure _
private lemma fw (p : Var Inputs K) (n : ℕ) (ha : Safe p n a) (hb : Safe p (n+57) b) (hc : Safe p (n+114) c) (hd : Safe p (n+146) d)
    (hi0 : Safe p (n+178) i0) (hi1 : Safe p (n+1845) i1) (hi2 : Safe p (n+3512) i2) (hi3 : Safe p (n+5179) i3) :
    Runs p n (frame TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit a b c d i0 i1 i2 i3 r) := by
  unfold frame
  refine bind (call _ TableFreeSetup.cw _ _ _ ?_) ?_
  · simpa only [circuit_norm,len1,len2,len3,Nat.add_assoc,Nat.reduceAdd] using ha
  refine bind (call _ TableFreeSetup.cw _ _ _ ?_) ?_
  · simpa only [circuit_norm,len1,len2,len3,Nat.add_assoc,Nat.reduceAdd] using hb
  refine bind (call _ TableFreeSign.cw _ _ _ ?_) ?_
  · simpa only [circuit_norm,len1,len2,len3,Nat.add_assoc,Nat.reduceAdd] using hc
  refine bind (call _ TableFreeSign.cw _ _ _ ?_) ?_
  · simpa only [circuit_norm,len1,len2,len3,Nat.add_assoc,Nat.reduceAdd] using hd
  refine bind (call _ TableFreePairEntry.cw _ _ _ ?_) ?_
  · simpa only [circuit_norm,len1,len2,len3,Nat.add_assoc,Nat.reduceAdd] using hi0
  refine bind (call _ TableFreePairEntry.cw _ _ _ ?_) ?_
  · simpa only [circuit_norm,len1,len2,len3,Nat.add_assoc,Nat.reduceAdd] using hi1
  refine bind (call _ TableFreePairEntry.cw _ _ _ ?_) ?_
  · simpa only [circuit_norm,len1,len2,len3,Nat.add_assoc,Nat.reduceAdd] using hi2
  refine bind (call _ TableFreePairEntry.cw _ _ _ ?_) ?_
  · simpa only [circuit_norm,len1,len2,len3,Nat.add_assoc,Nat.reduceAdd] using hi3
  exact pure_ _ _ _
end
attribute [local irreducible] TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit frame
private lemma parts (i : Var Inputs K) (e e' : ProverEnvironment K) (h : eval e i=eval e' i) : eval e i.up=eval e' i.up ∧ eval e i.um=eval e' i.um ∧ eval e i.vp=eval e' i.vp ∧ eval e i.vm=eval e' i.vm := by cases i;simpa only [circuit_norm,Inputs.mk.injEq] using h
private lemma fromPt (p : Var TableFreeSwap.Pt K) (e e' : ProverEnvironment K) (h : eval e p=eval e' p) : eval e (si p)=eval e' (si p) := by cases p;simp only [si,circuit_norm,TableFreeSwap.Pt.mk.injEq,TableFreeSetup.Inputs.mk.injEq] at h ⊢;exact ⟨h.2.1,h.2.2.1⟩
private lemma fromPtNY (p : Var TableFreeSwap.Pt K) (e e' : ProverEnvironment K) (h : eval e p=eval e' p) : eval e p.negY=eval e' p.negY := by cases p;simp only [circuit_norm,TableFreeSwap.Pt.mk.injEq] at h ⊢;exact h.2.2.2
private lemma fromSign (p : Var TableFreeSign.Out K) (e e' : ProverEnvironment K) (h : eval e p=eval e' p) : eval e p.pos=eval e' p.pos ∧ eval e p.neg=eval e' p.neg := by cases p;simpa only [circuit_norm,TableFreeSign.Out.mk.injEq] using h
private lemma fromPair (p q1 q2 : Var TableFreeSwap.Pt K) (u : Var TableFreeSetup.Out K) (py : Var Emu K) (e e' : ProverEnvironment K)
    (hp : eval e p=eval e' p) (hq1 : eval e q1=eval e' q1) (hq2 : eval e q2=eval e' q2) (hu : eval e u=eval e' u) (hpy : eval e py=eval e' py) :
    eval e (⟨⟨p,q1,q2,u⟩,py⟩ : Var TableFreePairEntry.Inputs K)=eval e' (⟨⟨p,q1,q2,u⟩,py⟩ : Var TableFreePairEntry.Inputs K) := by
  simp only [circuit_norm,TableFreePairEntry.PairInputs.mk.injEq,TableFreePairAdd.Inputs.mk.injEq] at hp hq1 hq2 hu hpy ⊢;exact ⟨⟨hp,hq1,hq2,hu⟩,hpy⟩
private lemma eqOps (i : Var Inputs K) (n : ℕ) : (main i).operations n=(body TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit i n).operations n := program_ops _ _ _ i n
lemma shape (i : Var Inputs K) (hi : Aff i) : IsR1CSCirc (main i) := by
  intro n;rw [eqOps];unfold body
  let sup := TableFreeSetup.circuit.output (si i.up) n
  let sum := TableFreeSetup.circuit.output (si i.um) (n+57)
  let v := TableFreeSign.circuit.output i.vp (n+114)
  let w := TableFreeSign.circuit.output i.vm (n+146)
  obtain ⟨up,um,vp,vm,hupn,humn,hvpn,hvmn⟩:=hi
  have ap:=TableFreeSetup.aff (si i.up) n
  have am:=TableFreeSetup.aff (si i.um) (n+57)
  have av:=TableFreeSign.aff i.vp (n+114) vp hvpn
  have aw:=TableFreeSign.aff i.vm (n+146) vm hvmn
  exact fs (si i.up) (si i.um) i.vp i.vm
    ⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ ⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ ⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ ⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩
    (packL (TableFreePairEntry.circuit.output (⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+3512)).r2
      (TableFreePairEntry.circuit.output (⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+178)).r2
      (TableFreePairEntry.circuit.output (⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+5179)).r1
      (TableFreePairEntry.circuit.output (⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+1845)).r1
      (TableFreePairEntry.circuit.output (⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+5179)).r2
      (TableFreePairEntry.circuit.output (⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+1845)).r2
      (TableFreePairEntry.circuit.output (⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+3512)).r1
      (TableFreePairEntry.circuit.output (⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+178)).r1)
    up.2 um.2 vp vm ⟨⟨up,av.1,av.2,ap⟩,hupn⟩ ⟨⟨up,aw.1,aw.2,ap⟩,hupn⟩ ⟨⟨um,av.1,av.2,am⟩,humn⟩ ⟨⟨um,aw.1,aw.2,am⟩,humn⟩ n
lemma cw : circuit.ComputableWitnesses := by
  apply cert (c:=circuit);intro n i e e';change FormalCircuitBase.Operations.StructuralComputableWitnesses i e e' n ((main i).operations n)
  rw [eqOps];unfold body
  let sup := TableFreeSetup.circuit.output (si i.up) n
  let sum := TableFreeSetup.circuit.output (si i.um) (n+57)
  let v := TableFreeSign.circuit.output i.vp (n+114)
  let w := TableFreeSign.circuit.output i.vm (n+146)
  let p0 := TableFreePairEntry.circuit.output (⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+178)
  let p1 := TableFreePairEntry.circuit.output (⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+1845)
  let p2 := TableFreePairEntry.circuit.output (⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+3512)
  let p3 := TableFreePairEntry.circuit.output (⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+5179)
  apply fw (si i.up) (si i.um) i.vp i.vm
    ⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ ⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ ⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ ⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩
    (packL p2.r2 p0.r2 p3.r1 p1.r1 p3.r2 p1.r2 p2.r1 p0.r1) i n ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e e'
  · intro k a b hk he h;apply fromPt;exact (parts i a b h).1
  · intro k a b hk he h;apply fromPt;exact (parts i a b h).2.1
  · intro k a b hk he h;exact (parts i a b h).2.2.1
  · intro k a b hk he h;exact (parts i a b h).2.2.2
  · intro k a b hk he h;apply fromPair
    · exact (parts i a b h).1
    · exact (fromSign _ a b (TableFreeSign.stable i.vp (n+114) (parts i a b h).2.2.1 he (by omega))).1
    · exact (fromSign _ a b (TableFreeSign.stable i.vp (n+114) (parts i a b h).2.2.1 he (by omega))).2
    · exact TableFreeSetup.stable (si i.up) n he (by omega)
    · exact fromPtNY _ a b (parts i a b h).1
  · intro k a b hk he h;apply fromPair
    · exact (parts i a b h).1
    · exact (fromSign _ a b (TableFreeSign.stable i.vm (n+146) (parts i a b h).2.2.2 he (by omega))).1
    · exact (fromSign _ a b (TableFreeSign.stable i.vm (n+146) (parts i a b h).2.2.2 he (by omega))).2
    · exact TableFreeSetup.stable (si i.up) n he (by omega)
    · exact fromPtNY _ a b (parts i a b h).1
  · intro k a b hk he h;apply fromPair
    · exact (parts i a b h).2.1
    · exact (fromSign _ a b (TableFreeSign.stable i.vp (n+114) (parts i a b h).2.2.1 he (by omega))).1
    · exact (fromSign _ a b (TableFreeSign.stable i.vp (n+114) (parts i a b h).2.2.1 he (by omega))).2
    · exact TableFreeSetup.stable (si i.um) (n+57) he (by omega)
    · exact fromPtNY _ a b (parts i a b h).2.1
  · intro k a b hk he h;apply fromPair
    · exact (parts i a b h).2.1
    · exact (fromSign _ a b (TableFreeSign.stable i.vm (n+146) (parts i a b h).2.2.2 he (by omega))).1
    · exact (fromSign _ a b (TableFreeSign.stable i.vm (n+146) (parts i a b h).2.2.2 he (by omega))).2
    · exact TableFreeSetup.stable (si i.um) (n+57) he (by omega)
    · exact fromPtNY _ a b (parts i a b h).2.1
open private fout from Solution.Secp256k1ScalarMul.TableFreeAssembly
private lemma at_ (i : Var Inputs K) (n : ℕ) : circuit.output i n=
  let sup := TableFreeSetup.circuit.output (si i.up) n
  let sum := TableFreeSetup.circuit.output (si i.um) (n+57)
  let v := TableFreeSign.circuit.output i.vp (n+114)
  let w := TableFreeSign.circuit.output i.vm (n+146)
  let p0 := TableFreePairEntry.circuit.output (⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+178)
  let p1 := TableFreePairEntry.circuit.output (⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+1845)
  let p2 := TableFreePairEntry.circuit.output (⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+3512)
  let p3 := TableFreePairEntry.circuit.output (⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+5179)
  (packL p2.r2 p0.r2 p3.r1 p1.r1 p3.r2 p1.r2 p2.r1 p0.r1) := by
  rw [show circuit.output i n=(main i).output n from (elaborated.output_eq i n).symm]
  rw [show (main i).output n=(body TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit i n).output n from program_output _ _ _ i n];unfold body;rw [fout]
open private evP evR1 evR2 from Solution.Secp256k1ScalarMul.TableFreeAssembly
lemma aff (i : Var Inputs K) (n : ℕ) : RawAffine (circuit.output i n).raw ∧ ∀ (j : ℕ) (h : j<8), AffineW ((circuit.output i n).lows[j]'h) := by
  let sup := TableFreeSetup.circuit.output (si i.up) n
  let sum := TableFreeSetup.circuit.output (si i.um) (n+57)
  let v := TableFreeSign.circuit.output i.vp (n+114)
  let w := TableFreeSign.circuit.output i.vm (n+146)
  let i0 : Var TableFreePairEntry.Inputs K := ⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩
  let i1 : Var TableFreePairEntry.Inputs K := ⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩
  let i2 : Var TableFreePairEntry.Inputs K := ⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩
  let i3 : Var TableFreePairEntry.Inputs K := ⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩
  rw [at_]
  have h15:=TableFreePairEntry.aff1 i0 (n+178)
  have h3:=TableFreePairEntry.aff2 i0 (n+178)
  have h7:=TableFreePairEntry.aff1 i1 (n+1845)
  have h11:=TableFreePairEntry.aff2 i1 (n+1845)
  have h13:=TableFreePairEntry.aff1 i2 (n+3512)
  have h1:=TableFreePairEntry.aff2 i2 (n+3512)
  have h5:=TableFreePairEntry.aff1 i3 (n+5179)
  have h9:=TableFreePairEntry.aff2 i3 (n+5179)
  refine ⟨⟨h15.2,h1.1,h13.2,h3.1,h11.2,h5.1,h9.2,h7.1,h7.2,h9.1,h5.2,h11.1,h3.2,h13.1,h1.2,h15.1⟩,?_⟩
  intro j hj;simp only [packL]
  interval_cases j
  · exact TableFreePairEntry.affLo2 _ _
  · exact TableFreePairEntry.affLo2 _ _
  · exact TableFreePairEntry.affLo1 _ _
  · exact TableFreePairEntry.affLo1 _ _
  · exact TableFreePairEntry.affLo2 _ _
  · exact TableFreePairEntry.affLo2 _ _
  · exact TableFreePairEntry.affLo1 _ _
  · exact TableFreePairEntry.affLo1 _ _
lemma stable (i : Var Inputs K) (n : ℕ) {k : ℕ} {e e' : ProverEnvironment K} (he : e.AgreesBelow k e') (hk : n+6814≤k) : eval e (circuit.output i n)=eval e' (circuit.output i n) := by
  let sup := TableFreeSetup.circuit.output (si i.up) n
  let sum := TableFreeSetup.circuit.output (si i.um) (n+57)
  let v := TableFreeSign.circuit.output i.vp (n+114)
  let w := TableFreeSign.circuit.output i.vm (n+146)
  let p0 := TableFreePairEntry.circuit.output (⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+178)
  let p1 := TableFreePairEntry.circuit.output (⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+1845)
  let p2 := TableFreePairEntry.circuit.output (⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+3512)
  let p3 := TableFreePairEntry.circuit.output (⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+5179)
  rw [at_]
  have h0 : eval e p0=eval e' p0 := TableFreePairEntry.stable (⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+178) he (by omega)
  have h1 : eval e p1=eval e' p1 := TableFreePairEntry.stable (⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+1845) he (by omega)
  have h2 : eval e p2=eval e' p2 := TableFreePairEntry.stable (⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+3512) he (by omega)
  have h3 : eval e p3=eval e' p3 := TableFreePairEntry.stable (⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+5179) he (by omega)
  change eval e (packL p2.r2 p0.r2 p3.r1 p1.r1 p3.r2 p1.r2 p2.r1 p0.r1)=eval e' (packL p2.r2 p0.r2 p3.r1 p1.r1 p3.r2 p1.r2 p2.r1 p0.r1)
  simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,evP,evR1,evR2] at h0 h1 h2 h3 ⊢
  rw [h0,h1,h2,h3]
end Solution.Secp256k1ScalarMul.TableFreeAssembly
end
