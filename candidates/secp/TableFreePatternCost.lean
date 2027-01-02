import Solution.Secp256k1ScalarMul.TableFreePattern
import Solution.Secp256k1ScalarMul.TableFreeAddCW
import Solution.Secp256k1ScalarMul.TableFreeDonorCost
import Solution.Secp256k1ScalarMul.EndoPatternProofs
namespace Solution.Secp256k1ScalarMul
open TableFreeDonor (K)
open Challenge.CostR1CS Cost Challenge.WitgenIR
open Solution.Secp256k1ScalarMulFixedBase
open PatTable.Assemble
set_option maxRecDepth 15000
set_option maxHeartbeats 300000
namespace TableFreeSign
lemma cost (i : Var TableFreeSwap.Pt K) : CostIs (main i) ⟨32,32⟩ := by
  unfold main;change CostIs _ ((⟨16,16⟩:Count)+(⟨16,16⟩+Count.zero))
  refine CostIs.bind (costIs_sub_mux _) fun _=>?_
  exact CostIs.bind (costIs_sub_mux _) fun _=>CostIs.pure _
lemma ir (i : Var TableFreeSwap.Pt K) : UsesIRCirc (main i) := by
  unfold main
  refine UsesIRCirc.bind (TableFreeStructure.muxIR _) fun _=>?_
  exact UsesIRCirc.bind (TableFreeStructure.muxIR _) fun _=>UsesIRCirc.pure _
end TableFreeSign
namespace TableFreeAssembly
variable (a b : Var TableFreeSetup.Inputs K) (c d : Var TableFreeSwap.Pt K) (i0 i1 i2 i3 : Var TableFreePairEntry.Inputs K) (r : Var TableFreeAssembly.Out K)
private lemma fc : CostIs (frame TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit a b c d i0 i1 i2 i3 r) ⟨6814,6858⟩ := by
  unfold frame
  change CostIs _ ((⟨57,57⟩:Count)+((⟨57,57⟩:Count)+((⟨32,32⟩:Count)+((⟨32,32⟩:Count)+((⟨1659,1670⟩:Count)+((⟨1659,1670⟩:Count)+((⟨1659,1670⟩:Count)+((⟨1659,1670⟩:Count)+(Count.zero)))))))))
  refine CostIs.bind (CostIs.subcircuit (circuit:=TableFreeSetup.circuit) (TableFreeSetup.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.subcircuit (circuit:=TableFreeSetup.circuit) (TableFreeSetup.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.subcircuit (circuit:=TableFreeSign.circuit) (TableFreeSign.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.subcircuit (circuit:=TableFreeSign.circuit) (TableFreeSign.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.subcircuit (circuit:=TableFreePairEntry.circuit) (TableFreePairEntry.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.subcircuit (circuit:=TableFreePairEntry.circuit) (TableFreePairEntry.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.subcircuit (circuit:=TableFreePairEntry.circuit) (TableFreePairEntry.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.subcircuit (circuit:=TableFreePairEntry.circuit) (TableFreePairEntry.cost _)) fun _=>?_
  exact CostIs.pure _
private lemma fi : UsesIRCirc (frame TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit a b c d i0 i1 i2 i3 r) := by
  unfold frame
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreeSetup.circuit) (TableFreeSetup.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreeSetup.circuit) (TableFreeSetup.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreeSign.circuit) (TableFreeSign.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreeSign.circuit) (TableFreeSign.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreePairEntry.circuit) (TableFreePairEntry.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreePairEntry.circuit) (TableFreePairEntry.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreePairEntry.circuit) (TableFreePairEntry.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreePairEntry.circuit) (TableFreePairEntry.ir _)) fun _=>?_
  exact UsesIRCirc.pure _

attribute [local irreducible] TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit frame operationCount operationsUseIR
lemma cost (i : Var Inputs K) : CostIs (main i) ⟨6814,6858⟩ := by
  intro n
  rw [show (main i).operations n=(body TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit i n).operations n from program_ops _ _ _ i n]
  unfold body
  let sup := TableFreeSetup.circuit.output (si i.up) n
  let sum := TableFreeSetup.circuit.output (si i.um) (n+57)
  let v := TableFreeSign.circuit.output i.vp (n+114)
  let w := TableFreeSign.circuit.output i.vm (n+146)
  let p0 := TableFreePairEntry.circuit.output (⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+178)
  let p1 := TableFreePairEntry.circuit.output (⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+1837)
  let p2 := TableFreePairEntry.circuit.output (⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+3496)
  let p3 := TableFreePairEntry.circuit.output (⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+5155)
  exact fc (si i.up) (si i.um) i.vp i.vm ⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ ⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ ⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ ⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ (packL p2.r2 p0.r2 p3.r1 p1.r1 p3.r2 p1.r2 p2.r1 p0.r1) n
lemma ir (i : Var Inputs K) : UsesIRCirc (main i) := by
  intro n
  rw [show (main i).operations n=(body TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit i n).operations n from program_ops _ _ _ i n]
  unfold body
  let sup := TableFreeSetup.circuit.output (si i.up) n
  let sum := TableFreeSetup.circuit.output (si i.um) (n+57)
  let v := TableFreeSign.circuit.output i.vp (n+114)
  let w := TableFreeSign.circuit.output i.vm (n+146)
  let p0 := TableFreePairEntry.circuit.output (⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+178)
  let p1 := TableFreePairEntry.circuit.output (⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (n+1837)
  let p2 := TableFreePairEntry.circuit.output (⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+3496)
  let p3 := TableFreePairEntry.circuit.output (⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (n+5155)
  exact fi (si i.up) (si i.um) i.vp i.vm ⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ ⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ ⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ ⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ (packL p2.r2 p0.r2 p3.r1 p1.r1 p3.r2 p1.r2 p2.r1 p0.r1) n
end TableFreeAssembly
namespace TableFreePattern
open EndoPattern Solution.Secp256k1ScalarMulFixedBase.LazyVar
lemma cost (i : Var Inp K) : CostIs (main i) ⟨10343,10417⟩ := by
  unfold main
  change CostIs _ ((⟨1720,1735⟩:Count)+(⟨1720,1735⟩+(⟨1,1⟩+(⟨44,44⟩+(⟨44,44⟩+⟨6814,6858⟩)))))
  refine CostIs.bind (CostIs.subcircuit (circuit:=EndoPairBase.Bytes.circuit) (EndoPairBase.Bytes.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.subcircuit (circuit:=EndoPairBase.Bytes.circuit) (EndoPairBase.Bytes.cost _)) fun _=>?_
  refine CostIs.bind (MulCell.costIs_call _) fun _=>?_
  refine CostIs.bind (CostIs.subcircuit (circuit:=TableFreeSwap.circuit) (TableFreeSwap.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.subcircuit (circuit:=TableFreeSwap.circuit) (TableFreeSwap.cost _)) fun _=>?_
  exact CostIs.subcircuit (circuit:=TableFreeAssembly.circuit) (TableFreeAssembly.cost _)
lemma ir (i : Var Inp K) : UsesIRCirc (main i) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=EndoPairBase.Bytes.circuit) (EndoPairBase.Bytes.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=EndoPairBase.Bytes.circuit) (EndoPairBase.Bytes.ir _)) fun _=>?_
  refine UsesIRCirc.bind (mul_ir _) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreeSwap.circuit) (TableFreeSwap.ir _)) fun _=>?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=TableFreeSwap.circuit) (TableFreeSwap.ir _)) fun _=>?_
  exact UsesIRCirc.subcircuit (circuit:=TableFreeAssembly.circuit) (TableFreeAssembly.ir _)
end TableFreePattern
end Solution.Secp256k1ScalarMul
