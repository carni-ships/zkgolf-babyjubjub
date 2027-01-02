import Solution.Secp256k1ScalarMul.TableFreeEntry
import Solution.Secp256k1ScalarMul.TableFreeStructure
namespace Solution.Secp256k1ScalarMul
open TableFreeDonor (K)
open Challenge.CostR1CS Cost Challenge.WitgenIR
open Solution.Secp256k1ScalarMulFixedBase SmallSquare Radix16 Radix16Products
open PatTable.Assemble
attribute [local irreducible] isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS
set_option maxHeartbeats 350000
set_option maxRecDepth 14000
namespace TableFreeSwap
def PtAff (p : Var Pt K) := AffineFP p.point ∧ AffineW p.x ∧ AffineW p.y
end TableFreeSwap
namespace TableFreeAdd
def Aff (i : Var Inputs K) := TableFreeSwap.PtAff i.p ∧ TableFreeSwap.PtAff i.other ∧ AffineW i.setup.nt ∧ AffineW i.setup.ct
lemma checkAff (i : Var Inputs K) (m : Var TableFreeMode.Out K) (v : Var TableFreeVirtual.Out K) (h : Aff i)
    (hm : TableFreeMode.OutAff m) (hv : TableFreeVirtual.OutAff v) : TableFreeCheck.Aff (checkE i m v) :=
  let hx := FastPoint.affDigits _ hv.1.2
  ⟨hm.2.1,affine_vaddE _ _ (affine_vaddE _ _ hx h.1.2.1) h.2.1.2.1,hm.2.2.2,hm.1,
  affine_vaddE _ _ (FastPoint.affDigits _ hv.2.1.2) h.1.2.2,hm.2.2.1,affine_vsubE _ _ h.1.2.1 hx⟩

lemma ml (i : Var (Mux.Inputs Emu) K) : (Mux.circuit (M:=Emu)).localLength i=4 := rfl
lemma mo (i : Var (Mux.Inputs Emu) K) (n : ℕ) : (Mux.circuit (M:=Emu)).output i n=varFromOffset Emu n := rfl
lemma eqfel (i : Var EqFe.Inputs K) : EqFe.circuit.localLength i=3 := rfl
lemma cl (i : Var CancelLow.Inputs K) : CancelLow.circuit.localLength i=2 := rfl
lemma co (i : Var CancelLow.Inputs K) (n : ℕ) : CancelLow.circuit.output i n=var ⟨n+1⟩ := rfl
lemma vl (i : Var CompleteAdd.Inputs K) : TableFreeVirtual.circuit.localLength i=528 := rfl
lemma zl (i : Var TableFreeCheck.Inputs K) : TableFreeCheck.circuit.localLength i=218 := rfl

end TableFreeAdd

namespace TableFreePairAdd
def Aff (i : Var Inputs K) := TableFreeSwap.PtAff i.p ∧ TableFreeSwap.PtAff i.q1 ∧ TableFreeSwap.PtAff i.q2 ∧ AffineW i.setup.nt ∧ AffineW i.setup.ct
lemma in1Aff (i : Var Inputs K) (h : Aff i) : TableFreeAdd.Aff (in1 i) := ⟨h.1,h.2.1,h.2.2.2⟩
lemma in2Aff (i : Var Inputs K) (h : Aff i) : TableFreeAdd.Aff (in2 i) := ⟨h.1,h.2.2.1,h.2.2.2⟩
lemma shape (i : Var Inputs K) (hi : Aff i) : IsR1CSCirc (main i) := by
  have hi1 := in1Aff i hi
  have hi2 := in2Aff i hi
  unfold main
  refine IsR1CSCirc.bind_out (isR1CS_sub_eqFe _ hi.2.1.1.1 hi.1.1.1) fun a=>?_
  have ht:=affine_sub_eqFe (TableFreeAdd.ei (in1 i)) a
  refine IsR1CSCirc.bind_out (TableFreeStructure.mux _ _ _ ht (affine_vaddE _ _ hi.1.2.2 hi.1.2.2) (affine_vsubE _ _ hi.2.1.2.1 hi.1.2.1)) fun d=>?_
  let tVal := EqFe.circuit.output (TableFreeAdd.ei (in1 i)) a
  let dVal := (Mux.circuit (M:=fields 16)).output (dInE i tVal) d
  have hd : AffineW dVal := (affineProvable_sub_mux (dInE i tVal) d).affineW
  refine IsR1CSCirc.bind_out (TableFreeStructure.sq _ hd) fun d2=>?_
  have hd2 : AffineW (Radix16Square.circuit.output dVal d2) := Radix16Square.affine_call_output dVal d2
  refine IsR1CSCirc.bind_out (isR1CS_sub_cancelLow _ ht hi.1.1.2.1 hi.2.1.1.2.1) fun c1=>?_
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (circuit:=TableFreeModeHalf.circuit) (TableFreeModeHalf.shape _ ⟨hi.1.2.2,hi.2.1.2.2,hi.2.2.2.1,hi.2.2.2.2,ht⟩)) fun mh1=>?_
  have hmh1 := TableFreeModeHalf.aff (TableFreeAdd.modeHalf (in1 i) tVal) mh1
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuitWithAssertion (circuit:=TableFreeVirtual.circuit) (TableFreeVirtual.shape _)) fun v1=>?_
  have hv1 := TableFreeVirtual.aff (TableFreeAdd.points (in1 i)) v1
  refine IsR1CSCirc.bind (IsR1CSCirc.assertion (circuit:=TableFreeCheck.circuit) (TableFreeCheck.shape _ (TableFreeAdd.checkAff (in1 i) _ _ hi1 ⟨hd,hd2,hmh1.1,hmh1.2⟩ hv1))) fun _=>?_
  have hd1 : AffineW (TableFreeFlags.dx i.p.point.x i.q1.point.x) := by
    intro j hj;rw [TableFreeFlags.dx,Vector.getElem_ofFn];exact Affine.sub (hi.1.1.1 _ _) (hi.2.1.1.1 _ _)
  refine IsR1CSCirc.bind (isR1CS_sub_mux _ (hi.2.1.1.2.2.add (affine_sub_cancelLow _ c1)) hd1.affineProvable hv1.1.1.affineProvable) fun _=>?_
  refine IsR1CSCirc.bind (isR1CS_sub_mux _ hi.2.1.1.2.2 hi.1.1.2.1.affineProvable hv1.2.1.1.affineProvable) fun _=>?_
  have hld1 : AffineW (TableFreeLows.lowsDiff i.p.x i.q1.x) := by
    intro j hj;simp only [TableFreeLows.lowsDiff,TableFreeLows.lowsOf,Vector.getElem_ofFn]
    interval_cases j <;> simp only [Vector.getElem_mk,List.getElem_toArray,List.getElem_cons_zero,List.getElem_cons_succ] <;>
      exact Affine.sub (Affine.add (hi.1.2.1 _ _) (Affine.fconst_mul _ (hi.1.2.1 _ _))) (Affine.add (hi.2.1.2.1 _ _) (Affine.fconst_mul _ (hi.2.1.2.1 _ _)))
  have hlb1 : AffineW (TableFreeLows.lowsOf (TableFree.fromBytes (TableFreeVirtual.circuit.output (TableFreeAdd.points (in1 i)) v1).x.bytes)) := by
    have hx:=FastPoint.affDigits _ hv1.1.2
    intro j hj;simp only [TableFreeLows.lowsOf]
    interval_cases j <;> (try simp only [Vector.getElem_mk,List.getElem_toArray,List.getElem_cons_zero,List.getElem_cons_succ]) <;>
      exact Affine.add (hx _ _) (Affine.fconst_mul _ (hx _ _))
  refine IsR1CSCirc.bind (isR1CS_sub_mux _ (hi.2.1.1.2.2.add (affine_sub_cancelLow _ c1)) hld1.affineProvable hlb1.affineProvable) fun _=>?_
  refine IsR1CSCirc.bind_out (isR1CS_sub_cancelLow _ ht hi.1.1.2.1 hi.2.2.1.1.2.1) fun c2=>?_
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (circuit:=TableFreeModeHalf.circuit) (TableFreeModeHalf.shape _ ⟨hi.1.2.2,hi.2.2.1.2.2,hi.2.2.2.1,hi.2.2.2.2,ht⟩)) fun mh2=>?_
  have hmh2 := TableFreeModeHalf.aff (TableFreeAdd.modeHalf (in2 i) tVal) mh2
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuitWithAssertion (circuit:=TableFreeVirtual.circuit) (TableFreeVirtual.shape _)) fun v2=>?_
  have hv2 := TableFreeVirtual.aff (TableFreeAdd.points (in2 i)) v2
  refine IsR1CSCirc.bind (IsR1CSCirc.assertion (circuit:=TableFreeCheck.circuit) (TableFreeCheck.shape _ (TableFreeAdd.checkAff (in2 i) _ _ hi2 ⟨hd,hd2,hmh2.1,hmh2.2⟩ hv2))) fun _=>?_
  have hd2x : AffineW (TableFreeFlags.dx i.p.point.x i.q2.point.x) := by
    intro j hj;rw [TableFreeFlags.dx,Vector.getElem_ofFn];exact Affine.sub (hi.1.1.1 _ _) (hi.2.2.1.1.1 _ _)
  refine IsR1CSCirc.bind (isR1CS_sub_mux _ (hi.2.2.1.1.2.2.add (affine_sub_cancelLow _ c2)) hd2x.affineProvable hv2.1.1.affineProvable) fun _=>?_
  refine IsR1CSCirc.bind (isR1CS_sub_mux _ hi.2.2.1.1.2.2 hi.1.1.2.1.affineProvable hv2.2.1.1.affineProvable) fun _=>?_
  have hld2 : AffineW (TableFreeLows.lowsDiff i.p.x i.q2.x) := by
    intro j hj;simp only [TableFreeLows.lowsDiff,TableFreeLows.lowsOf,Vector.getElem_ofFn]
    interval_cases j <;> simp only [Vector.getElem_mk,List.getElem_toArray,List.getElem_cons_zero,List.getElem_cons_succ] <;>
      exact Affine.sub (Affine.add (hi.1.2.1 _ _) (Affine.fconst_mul _ (hi.1.2.1 _ _))) (Affine.add (hi.2.2.1.2.1 _ _) (Affine.fconst_mul _ (hi.2.2.1.2.1 _ _)))
  have hlb2 : AffineW (TableFreeLows.lowsOf (TableFree.fromBytes (TableFreeVirtual.circuit.output (TableFreeAdd.points (in2 i)) v2).x.bytes)) := by
    have hx:=FastPoint.affDigits _ hv2.1.2
    intro j hj;simp only [TableFreeLows.lowsOf]
    interval_cases j <;> (try simp only [Vector.getElem_mk,List.getElem_toArray,List.getElem_cons_zero,List.getElem_cons_succ]) <;>
      exact Affine.add (hx _ _) (Affine.fconst_mul _ (hx _ _))
  exact IsR1CSCirc.bind (isR1CS_sub_mux _ (hi.2.2.1.1.2.2.add (affine_sub_cancelLow _ c2)) hld2.affineProvable hlb2.affineProvable) fun _=>IsR1CSCirc.pure _
lemma ir (i : Var Inputs K) : UsesIRCirc (main i) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=EqFe.circuit) (EqFe.usesIR _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=Mux.circuit) (ArithmeticIR.usesIR_mux _)) fun _=>?_
  refine UsesIRCirc.bind (TableFreeStructure.sqIR _) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=CancelLow.circuit) (CancelLow.usesIR _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreeModeHalf.circuit) (TableFreeModeHalf.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (circuit:=TableFreeVirtual.circuit) (TableFreeVirtual.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.assertion (circuit:=TableFreeCheck.circuit) (TableFreeCheck.usesIR _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=Mux.circuit) (ArithmeticIR.usesIR_mux _)) fun _=>UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=Mux.circuit) (ArithmeticIR.usesIR_mux _)) fun _=>UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=Mux.circuit) (ArithmeticIR.usesIR_mux _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=CancelLow.circuit) (CancelLow.usesIR _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreeModeHalf.circuit) (TableFreeModeHalf.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (circuit:=TableFreeVirtual.circuit) (TableFreeVirtual.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.assertion (circuit:=TableFreeCheck.circuit) (TableFreeCheck.usesIR _)) fun _=>?_
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=Mux.circuit) (ArithmeticIR.usesIR_mux _)) fun _=>UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=Mux.circuit) (ArithmeticIR.usesIR_mux _)) fun _=>UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=Mux.circuit) (ArithmeticIR.usesIR_mux _)) fun _=>UsesIRCirc.pure _
def at1_ (n : ℕ) : Var FlaggedPoint K := ⟨varFromOffset Emu (n+822),varFromOffset Emu (n+826),var ⟨n+40⟩⟩
def at2_ (n : ℕ) : Var FlaggedPoint K := ⟨varFromOffset Emu (n+1617),varFromOffset Emu (n+1621),var ⟨n+835⟩⟩
lemma mlw (i : Var (Mux.Inputs (fields 16)) K) : (Mux.circuit (M:=fields 16)).localLength i=16 := rfl
lemma sql (i : Var (fields 16) K) : Radix16Square.circuit.localLength i=20 := rfl
lemma mhl (i : Var TableFreeModeHalf.Inputs K) : TableFreeModeHalf.circuit.localLength i=35 := rfl
lemma len (i : Var Inputs K) : circuit.localLength i=1629 := by
  change elaborated.localLength i=1629;rw [←elaborated.localLength_eq i 0]
  simp only [main,circuit_norm,TableFreeAdd.ml,TableFreeAdd.eqfel,mlw,sql,TableFreeAdd.cl,mhl,TableFreeAdd.vl,TableFreeAdd.zl,Nat.add_assoc,Nat.reduceAdd]
lemma out (i : Var Inputs K) (n : ℕ) :
    circuit.output i n=⟨⟨at1_ n,varFromOffset Emu (n+830)⟩,⟨at2_ n,varFromOffset Emu (n+1625)⟩,
      (TableFreeVirtual.circuit.output (TableFreeAdd.points (in1 i)) (n+76)).yb0,
      (TableFreeVirtual.circuit.output (TableFreeAdd.points (in2 i)) (n+871)).yb0⟩ := by
  change ElaboratedCircuit.output main i n=_;rw [←elaborated.output_eq]
  simp only [main,at1_,at2_,circuit_norm,FlaggedPoint.mk.injEq,TableFreeAdd.Out.mk.injEq,Out.mk.injEq,TableFreeAdd.ml,TableFreeAdd.mo,TableFreeAdd.eqfel,mlw,sql,TableFreeAdd.cl,TableFreeAdd.co,mhl,TableFreeAdd.vl,TableFreeAdd.zl,Nat.add_assoc,Nat.reduceAdd]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩ <;> ext j hj <;> simp only [Vector.getElem_mapRange] <;> congr 2 <;> omega
lemma aff1 (i : Var Inputs K) (n : ℕ) : AffineFP (circuit.output i n).o1.P := by
  rw [out];exact ⟨affineW_varFromOffset _ _,affineW_varFromOffset _ _,Affine.var _⟩
lemma aff2 (i : Var Inputs K) (n : ℕ) : AffineFP (circuit.output i n).o2.P := by
  rw [out];exact ⟨affineW_varFromOffset _ _,affineW_varFromOffset _ _,Affine.var _⟩
lemma affLo1 (i : Var Inputs K) (n : ℕ) : AffineW (circuit.output i n).o1.lo := by
  rw [out];exact affineW_varFromOffset _ _
lemma affLo2 (i : Var Inputs K) (n : ℕ) : AffineW (circuit.output i n).o2.lo := by
  rw [out];exact affineW_varFromOffset _ _
lemma affB01 (i : Var Inputs K) (n : ℕ) : AffineW (circuit.output i n).o1b0 := by
  rw [out];exact (TableFreeVirtual.aff (TableFreeAdd.points (in1 i)) (n+76)).2.2
lemma affB02 (i : Var Inputs K) (n : ℕ) : AffineW (circuit.output i n).o2b0 := by
  rw [out];exact (TableFreeVirtual.aff (TableFreeAdd.points (in2 i)) (n+871)).2.2
end TableFreePairAdd

namespace TableFreeCanon
end TableFreeCanon
namespace TableFreeCanonNoX
lemma cost (P : Var FlaggedPoint K) : CostIs (main P) ⟨72,73⟩ := by
  unfold main;change CostIs _ ((⟨72,73⟩:Count)+Count.zero)
  exact CostIs.bind (canonNoX_cost P) fun _=>CostIs.pure _
lemma shape (P : Var FlaggedPoint K) (h : AffineFP P) : IsR1CSCirc (main P) := by
  unfold main;exact IsR1CSCirc.bind (canonNoX_shape _ h) fun _=>IsR1CSCirc.pure _
lemma ir (P : Var FlaggedPoint K) : UsesIRCirc (main P) := by
  unfold main;exact UsesIRCirc.bind (canonNoX_usesIR _) fun _=>UsesIRCirc.pure _
end TableFreeCanonNoX
namespace TableFreeCanonNoXBitsMux
lemma cost (i : Var Inputs K) : CostIs (main i) ⟨15,15⟩ := by
  unfold main;change CostIs _ ((⟨11,11⟩:Count)+(⟨4,4⟩+Count.zero))
  refine CostIs.bind (NegYFromBits.costIs_sub _ NegYFromBits.circuit NegYFromBits.costIs) fun _=>?_
  exact CostIs.bind (costIs_sub_mux _) fun _=>CostIs.pure _
lemma shape (i : Var Inputs K) (hP : AffineFP i.P) (hb : AffineW i.b0) (hq : Affine i.qIsInf) (hpn : AffineW i.pNegY) : IsR1CSCirc (main i) := by
  unfold main
  have hskip : Affine (i.P.isInf + i.qIsInf) := Affine.add hP.2.2 hq
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (circuit := NegYFromBits.circuit) (NegYFromBits.isR1CS _ hP.2.1 hb hskip)) fun n2=>?_
  have hny : AffineW ((subcircuit NegYFromBits.circuit ⟨i.P.y, i.b0, i.P.isInf + i.qIsInf⟩).output n2) := by
    have heq : (subcircuit NegYFromBits.circuit ⟨i.P.y, i.b0, i.P.isInf + i.qIsInf⟩).output n2 =
        NegYFromBits.result i.P.y (1 - (i.P.isInf + i.qIsInf)) (var ⟨n2 + 4⟩) (var ⟨n2 + 6⟩) (var ⟨n2 + 8⟩) := by
      change NegYFromBits.elaborated.output _ n2 = _
      rw [← NegYFromBits.elaborated.output_eq]
      simp only [NegYFromBits.main, NegYFromBits.isZero, NegYFromBits.gatedIsZero, NegYFromBits.borrowStepFF, NegYFromBits.borrowLastFF, circuit_norm, Nat.add_assoc, Nat.reduceAdd]
    rw [heq]
    exact NegYFromBits.affine_result _ _ _ _ _ hP.2.1 (Affine.sub (Affine.const 1) hskip) (Affine.var _) (Affine.var _) (Affine.var _)
  exact IsR1CSCirc.bind (isR1CS_sub_mux _ hskip hpn.affineProvable hny.affineProvable) fun _=>IsR1CSCirc.pure _
lemma ir (i : Var Inputs K) : UsesIRCirc (main i) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit := NegYFromBits.circuit) (NegYFromBits.usesIR _)) fun _=>?_
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=Mux.circuit) (ArithmeticIR.usesIR_mux _)) fun _=>UsesIRCirc.pure _
end TableFreeCanonNoXBitsMux
lemma TableFreePairEntry.len (i : Var TableFreePairEntry.Inputs K) : TableFreePairEntry.circuit.localLength i=1659 := by
  change TableFreePairEntry.elaborated.localLength i=1659
  rw [←TableFreePairEntry.elaborated.localLength_eq i 0]
  simp only [TableFreePairEntry.main,circuit_norm,TableFreePairAdd.len,show ∀ (x : Var TableFreeCanonNoXBitsMux.Inputs K), TableFreeCanonNoXBitsMux.circuit.localLength x=15 from fun _=>rfl,Nat.reduceAdd]
end Solution.Secp256k1ScalarMul
