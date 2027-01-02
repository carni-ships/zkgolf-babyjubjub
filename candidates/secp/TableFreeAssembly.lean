import Solution.Secp256k1ScalarMul.TableFreeSign
import Solution.Secp256k1ScalarMul.TableFreeEntry
import Solution.Secp256k1ScalarMul.TableFreeEntryTraits
namespace Solution.Secp256k1ScalarMul.TableFreeAssembly
open TableFreeDonor (K)
open PatTable GLVBuildTable
open Specs.ShortWeierstrass Specs.Secp256k1
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
structure Inputs (F : Type) where
  up : TableFreeSwap.Pt F
  um : TableFreeSwap.Pt F
  vp : TableFreeSwap.Pt F
  vm : TableFreeSwap.Pt F
  deriving ProvableStruct
def points {F : Type} (i : Inputs F) : PatTable.Assemble.Inputs F := ⟨i.up.point,i.um.point,i.vp.point,i.vm.point⟩
structure Out (F : Type) where
  raw : GLVBuildTable.RawTable F
  lows : Vector (Emu F) 8
  deriving ProvableStruct
def A (i : Inputs K) := Assemble.Assumptions (points i) ∧ TableFreeSwap.agrees i.up ∧ TableFreeSwap.agrees i.um ∧ TableFreeSwap.agrees i.vp ∧ TableFreeSwap.agrees i.vm ∧
  TableFreeSwap.exact i.up ∧ TableFreeSwap.exact i.um ∧ TableFreeSwap.exact i.vp ∧ TableFreeSwap.exact i.vm ∧
  TableFreeSwap.exactY i.vp ∧ TableFreeSwap.exactY i.vm ∧
  EndoPairBase.Bytes.NegOk i.up.point i.up.negY ∧ EndoPairBase.Bytes.NegOk i.um.point i.um.negY ∧
  EndoPairBase.Bytes.NegOk i.vp.point i.vp.negY ∧ EndoPairBase.Bytes.NegOk i.vm.point i.vm.negY
/-- The low halves of the eight odd rows. -/
def LowsSpec (r : GLVBuildTable.RawTable K) (l : Vector (Emu K) 8) : Prop :=
  XHalves.HalvesOf r.t1.x l[0] ∧ XHalves.HalvesOf r.t3.x l[1] ∧ XHalves.HalvesOf r.t5.x l[2] ∧ XHalves.HalvesOf r.t7.x l[3] ∧
  XHalves.HalvesOf r.t9.x l[4] ∧ XHalves.HalvesOf r.t11.x l[5] ∧ XHalves.HalvesOf r.t13.x l[6] ∧ XHalves.HalvesOf r.t15.x l[7]
def S (i : Inputs K) (o : Out K) := Assemble.Spec (points i) o.raw ∧ LowsSpec o.raw o.lows
def si {F : Type} (p : TableFreeSwap.Pt F) : TableFreeSetup.Inputs F := ⟨p.x,p.y⟩
def pack {F : Type} (r1 r3 r5 r7 r9 r11 r13 r15 : TableFreeEntry.Out F) : GLVBuildTable.RawTable F := ⟨r15.neg,r1.pos,r13.neg,r3.pos,r11.neg,r5.pos,r9.neg,r7.pos,r7.neg,r9.pos,r5.neg,r11.pos,r3.neg,r13.pos,r1.neg,r15.pos⟩
def packL {F : Type} (r1 r3 r5 r7 r9 r11 r13 r15 : TableFreeEntry.Out F) : Out F := ⟨pack r1 r3 r5 r7 r9 r11 r13 r15,#v[r1.lo,r3.lo,r5.lo,r7.lo,r9.lo,r11.lo,r13.lo,r15.lo]⟩
noncomputable def frame (setupC : FormalCircuit K TableFreeSetup.Inputs TableFreeSetup.Out)
    (signC : FormalCircuit K TableFreeSwap.Pt TableFreeSign.Out)
    (pairC : FormalCircuit K TableFreePairEntry.Inputs TableFreePairEntry.Out)
    (a : Var TableFreeSetup.Inputs K) (b : Var TableFreeSetup.Inputs K) (c : Var TableFreeSwap.Pt K) (d : Var TableFreeSwap.Pt K)
    (i0 : Var TableFreePairEntry.Inputs K) (i1 : Var TableFreePairEntry.Inputs K) (i2 : Var TableFreePairEntry.Inputs K) (i3 : Var TableFreePairEntry.Inputs K)
    (res : Var Out K) : Circuit K (Var Out K) := do
  let _ ← subcircuit setupC a
  let _ ← subcircuit setupC b
  let _ ← subcircuit signC c
  let _ ← subcircuit signC d
  let _ ← subcircuit pairC i0
  let _ ← subcircuit pairC i1
  let _ ← subcircuit pairC i2
  let _ ← subcircuit pairC i3
  return res
private def FH {I O : TypeMap} [ProvableType I] [ProvableType O] (fc : FormalCircuit K I O) (x : Var I K) (e : Environment K) (n : ℕ) :=
  fc.Assumptions (eval e x) → fc.Spec (eval e x) (eval e (fc.output x n))
section
variable (setupC : FormalCircuit K TableFreeSetup.Inputs TableFreeSetup.Out)
    (signC : FormalCircuit K TableFreeSwap.Pt TableFreeSign.Out)
    (pairC : FormalCircuit K TableFreePairEntry.Inputs TableFreePairEntry.Out)
variable (a : Var TableFreeSetup.Inputs K) (b : Var TableFreeSetup.Inputs K) (c : Var TableFreeSwap.Pt K) (d : Var TableFreeSwap.Pt K)
    (i0 : Var TableFreePairEntry.Inputs K) (i1 : Var TableFreePairEntry.Inputs K) (i2 : Var TableFreePairEntry.Inputs K) (i3 : Var TableFreePairEntry.Inputs K) (res : Var Out K)
variable (n : ℕ)
variable (hl1 : ∀ i,setupC.localLength i=57) (hl2 : ∀ i,signC.localLength i=32) (hl3 : ∀ i,pairC.localLength i=1657)
include hl1 hl2 hl3 in
private lemma fsound (e : Environment K) : ConstraintsHold.Soundness e ((frame setupC signC pairC a b c d i0 i1 i2 i3 res).operations n) ↔
  FH setupC a e n ∧ FH setupC b e (n+57) ∧ FH signC c e (n+114) ∧ FH signC d e (n+146) ∧ FH pairC i0 e (n+178) ∧ FH pairC i1 e (n+1835) ∧ FH pairC i2 e (n+3492) ∧ FH pairC i3 e (n+5149) := by
  simp only [frame,FH,circuit_norm,hl1,hl2,hl3,Nat.add_assoc,Nat.reduceAdd]
include hl1 hl2 hl3 in
private lemma fuses (e : ProverEnvironment K) : e.UsesLocalWitnessesCompleteness n ((frame setupC signC pairC a b c d i0 i1 i2 i3 res).operations n) ↔
  FH setupC a e.toEnvironment n ∧ FH setupC b e.toEnvironment (n+57) ∧ FH signC c e.toEnvironment (n+114) ∧ FH signC d e.toEnvironment (n+146) ∧ FH pairC i0 e.toEnvironment (n+178) ∧ FH pairC i1 e.toEnvironment (n+1835) ∧ FH pairC i2 e.toEnvironment (n+3492) ∧ FH pairC i3 e.toEnvironment (n+5149) := by
  simp only [frame,FH,circuit_norm,hl1,hl2,hl3,Nat.add_assoc,Nat.reduceAdd]
private lemma fcomplete (e : ProverEnvironment K) : ConstraintsHold.Completeness e ((frame setupC signC pairC a b c d i0 i1 i2 i3 res).operations n) ↔
  setupC.Assumptions (eval e a) ∧ setupC.Assumptions (eval e b) ∧ signC.Assumptions (eval e c) ∧ signC.Assumptions (eval e d) ∧ pairC.Assumptions (eval e i0) ∧ pairC.Assumptions (eval e i1) ∧ pairC.Assumptions (eval e i2) ∧ pairC.Assumptions (eval e i3) := by
  simp only [frame,FH,circuit_norm]
private lemma fout : (frame setupC signC pairC a b c d i0 i1 i2 i3 res).output n=res := by simp only [frame,circuit_norm]
private lemma freq (e : Environment K) (h1 : setupC.channelsWithRequirements=[]) (h2 : signC.channelsWithRequirements=[]) (h3 : pairC.channelsWithRequirements=[]) : Operations.Requirements e ((frame setupC signC pairC a b c d i0 i1 i2 i3 res).operations n) := by simp only [frame,h1,h2,h3,circuit_norm]
end
noncomputable def body (setupC : FormalCircuit K TableFreeSetup.Inputs TableFreeSetup.Out)
    (signC : FormalCircuit K TableFreeSwap.Pt TableFreeSign.Out)
    (pairC : FormalCircuit K TableFreePairEntry.Inputs TableFreePairEntry.Out) (i : Var Inputs K) (off : ℕ) : Circuit K (Var Out K) :=
  let sup := setupC.output (si i.up) off
  let sum := setupC.output (si i.um) (off+57)
  let v := signC.output i.vp (off+114)
  let w := signC.output i.vm (off+146)
  let p0 := pairC.output (⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (off+178)
  let p1 := pairC.output (⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K) (off+1835)
  let p2 := pairC.output (⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (off+3492)
  let p3 := pairC.output (⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K) (off+5149)
  frame setupC signC pairC (si i.up) (si i.um) i.vp i.vm
    (⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K)
    (⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ : Var TableFreePairEntry.Inputs K)
    (⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K)
    (⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ : Var TableFreePairEntry.Inputs K)
    (packL p2.r2 p0.r2 p3.r1 p1.r1 p3.r2 p1.r2 p2.r1 p0.r1)
noncomputable def program (setupC : FormalCircuit K TableFreeSetup.Inputs TableFreeSetup.Out)
    (signC : FormalCircuit K TableFreeSwap.Pt TableFreeSign.Out)
    (pairC : FormalCircuit K TableFreePairEntry.Inputs TableFreePairEntry.Out) (i : Var Inputs K) : Circuit K (Var Out K) := do
  let n ← getOffset
  body setupC signC pairC i n
noncomputable abbrev main := program TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit
lemma program_ops (setupC : FormalCircuit K TableFreeSetup.Inputs TableFreeSetup.Out)
    (signC : FormalCircuit K TableFreeSwap.Pt TableFreeSign.Out)
    (pairC : FormalCircuit K TableFreePairEntry.Inputs TableFreePairEntry.Out) (i : Var Inputs K) (n : ℕ) :
    (program setupC signC pairC i).operations n=(body setupC signC pairC i n).operations n := rfl
lemma program_output (setupC : FormalCircuit K TableFreeSetup.Inputs TableFreeSetup.Out)
    (signC : FormalCircuit K TableFreeSwap.Pt TableFreeSign.Out)
    (pairC : FormalCircuit K TableFreePairEntry.Inputs TableFreePairEntry.Out) (i : Var Inputs K) (n : ℕ) :
    (program setupC signC pairC i).output n=(body setupC signC pairC i n).output n := rfl
private lemma l1' (i : Var TableFreeSetup.Inputs K) : TableFreeSetup.circuit.localLength i=57 := rfl
private lemma l2' (i : Var TableFreeSwap.Pt K) : TableFreeSign.circuit.localLength i=32 := rfl
private lemma l3' (i : Var TableFreePairEntry.Inputs K) : TableFreePairEntry.circuit.localLength i=1657 := TableFreePairEntry.len i
private lemma g1 : TableFreeSetup.circuit.channelsWithGuarantees=[] := rfl
private lemma g2 : TableFreeSign.circuit.channelsWithGuarantees=[] := rfl
private lemma g3 : TableFreePairEntry.circuit.channelsWithGuarantees=[] := rfl
attribute [local irreducible] TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit
noncomputable instance elaborated : ElaboratedCircuit K Inputs Out main where
  localLength := fun _=>6806
  localLength_eq := by intro i n;simp only [main,program,body,frame,circuit_norm,l1',l2',l3',Nat.reduceAdd]
  subcircuitsConsistent := by intro i n;simp only [main,program,body,frame,circuit_norm,l1',l2',l3',Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] <;> repeat' constructor <;> omega
  channelsLawful := by simp only [ElaboratedCircuit.ChannelsLawful,main,program,body,frame,g1,g2,g3,circuit_norm,seval]
private lemma post (i : Inputs K) (sup sum : TableFreeSetup.Out K) (v w : TableFreeSign.Out K)
    (h : A i) (hp : sup=TableFreeSetup.value (si i.up)) (hm : sum=TableFreeSetup.value (si i.um))
    (hv : TableFreeSign.A i.vp → TableFreeSign.S i.vp v) (hw : TableFreeSign.A i.vm → TableFreeSign.S i.vm w) :
    (TableFreeSign.A i.vp ∧ TableFreeSign.A i.vm) ∧
    (TableFreePairEntry.A ⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ ∧ TableFreePairEntry.A ⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ ∧ TableFreePairEntry.A ⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ ∧ TableFreePairEntry.A ⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩) ∧
    (∀ (p0 p1 p2 p3 : TableFreePairEntry.Out K),
      TableFreePairEntry.S ⟨⟨i.up,v.pos,v.neg,sup⟩,i.up.negY⟩ p0 → TableFreePairEntry.S ⟨⟨i.up,w.pos,w.neg,sup⟩,i.up.negY⟩ p1 → TableFreePairEntry.S ⟨⟨i.um,v.pos,v.neg,sum⟩,i.um.negY⟩ p2 → TableFreePairEntry.S ⟨⟨i.um,w.pos,w.neg,sum⟩,i.um.negY⟩ p3 →
      S i (packL p2.r2 p0.r2 p3.r1 p1.r1 p3.r2 p1.r2 p2.r1 p0.r1)) := by
  obtain ⟨⟨up,um,vp,vm,uf,mf⟩,uas,mas,vas,was,eup,eum,evp,evm,evpy,evmy,hupn,humn,hvpn,hvmn⟩:=h
  have av : TableFreeSign.A i.vp := ⟨vp,vas,evp,evpy,hvpn⟩
  have aw : TableFreeSign.A i.vm := ⟨vm,was,evm,evmy,hvmn⟩
  have hvp_v := hupn.1
  have hvp_d := hupn.2.1 uf
  have hvm_v := humn.1
  have hvm_d := humn.2.1 mf
  obtain ⟨⟨vpg,vpd⟩,⟨vng,vnd⟩,vex,veqx,veqf,veqw⟩:=hv av
  obtain ⟨⟨wpg,wpd⟩,⟨wng,wnd⟩,wex,weqx,weqf,weqw⟩:=hw aw
  obtain ⟨vpx,vnx⟩:=vex evp
  obtain ⟨wpx,wnx⟩:=wex evm
  refine ⟨⟨av,aw⟩,⟨
    ⟨⟨⟨⟨up,vpg.1.1,uf,vpg.1.2⟩,uas,vpg.2,hp⟩,⟨⟨up,vng.1.1,uf,vng.1.2⟩,uas,vng.2,hp⟩,veqx,veqf,veqw,by
      intro h0
      have hd1 := CompleteAdd.decodePoint_of_finite h0
      have hd2 := CompleteAdd.decodePoint_of_finite (veqf.trans h0)
      rw [hd1, hd2, vpd] at vnd
      simpa [GLVBuildTable.negGP] using vnd⟩,uf,hvp_v,hvp_d⟩,
    ⟨⟨⟨⟨up,wpg.1.1,uf,wpg.1.2⟩,uas,wpg.2,hp⟩,⟨⟨up,wng.1.1,uf,wng.1.2⟩,uas,wng.2,hp⟩,weqx,weqf,weqw,by
      intro h0
      have hd1 := CompleteAdd.decodePoint_of_finite h0
      have hd2 := CompleteAdd.decodePoint_of_finite (weqf.trans h0)
      rw [hd1, hd2, wpd] at wnd
      simpa [GLVBuildTable.negGP] using wnd⟩,uf,hvp_v,hvp_d⟩,
    ⟨⟨⟨⟨um,vpg.1.1,mf,vpg.1.2⟩,mas,vpg.2,hm⟩,⟨⟨um,vng.1.1,mf,vng.1.2⟩,mas,vng.2,hm⟩,veqx,veqf,veqw,by
      intro h0
      have hd1 := CompleteAdd.decodePoint_of_finite h0
      have hd2 := CompleteAdd.decodePoint_of_finite (veqf.trans h0)
      rw [hd1, hd2, vpd] at vnd
      simpa [GLVBuildTable.negGP] using vnd⟩,mf,hvm_v,hvm_d⟩,
    ⟨⟨⟨⟨um,wpg.1.1,mf,wpg.1.2⟩,mas,wpg.2,hm⟩,⟨⟨um,wng.1.1,mf,wng.1.2⟩,mas,wng.2,hm⟩,weqx,weqf,weqw,by
      intro h0
      have hd1 := CompleteAdd.decodePoint_of_finite h0
      have hd2 := CompleteAdd.decodePoint_of_finite (weqf.trans h0)
      rw [hd1, hd2, wpd] at wnd
      simpa [GLVBuildTable.negGP] using wnd⟩,mf,hvm_v,hvm_d⟩⟩,?_⟩
  intro p0 p1 p2 p3 ⟨h15,h3⟩ ⟨h7,h11⟩ ⟨h13,h1⟩ ⟨h5,h9⟩
  refine ⟨?_,(h1.2.2 eum vnx),(h3.2.2 eup vnx),(h5.2.2 eum wpx),(h7.2.2 eup wpx),(h9.2.2 eum wnx),(h11.2.2 eup wnx),(h13.2.2 eum vpx),(h15.2.2 eup vpx)⟩
  intro j
  fin_cases j
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h15.2.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p0.r1.neg=Assemble.target (points i) 0
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h1.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p2.r2.pos=Assemble.target (points i) 1
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h13.2.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p2.r1.neg=Assemble.target (points i) 2
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h3.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p0.r2.pos=Assemble.target (points i) 3
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h11.2.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p1.r2.neg=Assemble.target (points i) 4
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h5.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p3.r1.pos=Assemble.target (points i) 5
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h9.2.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p3.r2.neg=Assemble.target (points i) 6
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h7.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p1.r1.pos=Assemble.target (points i) 7
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h7.2.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p1.r1.neg=Assemble.target (points i) 8
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h9.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p3.r2.pos=Assemble.target (points i) 9
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h5.2.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p3.r1.neg=Assemble.target (points i) 10
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h11.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p1.r2.pos=Assemble.target (points i) 11
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h3.2.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p0.r2.neg=Assemble.target (points i) 12
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h13.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p2.r1.pos=Assemble.target (points i) 13
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h1.2.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p2.r2.neg=Assemble.target (points i) 14
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
  · obtain ⟨⟨hh,hc⟩,hd⟩:=h15.1
    refine ⟨hh,?_,hc⟩
    change decodePoint p0.r1.pos=Assemble.target (points i) 15
    simp only [TableFreePairAdd.in1,TableFreePairAdd.in2,vpd,vnd,wpd,wnd] at hd;exact hd
attribute [local semireducible] TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit
private lemma a1 : TableFreeSetup.circuit.Assumptions=fun _=>True := rfl
private lemma s1 : TableFreeSetup.circuit.Spec=fun i o=>o=TableFreeSetup.value i := rfl
private lemma n1 : TableFreeSetup.circuit.channelsWithRequirements=[] := rfl
private lemma a2 : TableFreeSign.circuit.Assumptions=TableFreeSign.A := rfl
private lemma s2 : TableFreeSign.circuit.Spec=TableFreeSign.S := rfl
private lemma n2 : TableFreeSign.circuit.channelsWithRequirements=[] := rfl
private lemma a3 : TableFreePairEntry.circuit.Assumptions=TableFreePairEntry.A := rfl
private lemma s3 : TableFreePairEntry.circuit.Spec=TableFreePairEntry.S := rfl
private lemma n3 : TableFreePairEntry.circuit.channelsWithRequirements=[] := rfl
private lemma evS (e : Environment K) (p : Var TableFreeSwap.Pt K) : ProvableStruct.eval e (si p)=si (ProvableStruct.eval e p) := by cases p;simp only [si,circuit_norm]
private lemma evP (e : Environment K) (r1 r3 r5 r7 r9 r11 r13 r15 : Var TableFreeEntry.Out K) : ProvableStruct.eval e (packL r1 r3 r5 r7 r9 r11 r13 r15)=packL (ProvableStruct.eval e r1) (ProvableStruct.eval e r3) (ProvableStruct.eval e r5) (ProvableStruct.eval e r7) (ProvableStruct.eval e r9) (ProvableStruct.eval e r11) (ProvableStruct.eval e r13) (ProvableStruct.eval e r15) := by
  cases r1;cases r3;cases r5;cases r7;cases r9;cases r11;cases r13;cases r15;simp only [packL,pack,circuit_norm,eval_vector]
private lemma evR1 (e : Environment K) (v : Var TableFreePairEntry.Out K) : ProvableStruct.eval e v.r1=(ProvableStruct.eval e v).r1 := by cases v;simp only [circuit_norm]
private lemma evR2 (e : Environment K) (v : Var TableFreePairEntry.Out K) : ProvableStruct.eval e v.r2=(ProvableStruct.eval e v).r2 := by cases v;simp only [circuit_norm]
private lemma evPos (e : Environment K) (v : Var TableFreeSign.Out K) : ProvableStruct.eval e v.pos=(ProvableStruct.eval e v).pos := by cases v;simp only [circuit_norm]
private lemma evNeg (e : Environment K) (v : Var TableFreeSign.Out K) : ProvableStruct.eval e v.neg=(ProvableStruct.eval e v).neg := by cases v;simp only [circuit_norm]
private lemma evNY (e : Environment K) (v : Var TableFreeSwap.Pt K) : Vector.map (Expression.eval e) v.negY=(ProvableStruct.eval e v).negY := by cases v;simp only [circuit_norm]
private lemma l1 (i : Var TableFreeSetup.Inputs K) : TableFreeSetup.circuit.localLength i=57 := rfl
private lemma l2 (p : Var TableFreeSwap.Pt K) : TableFreeSign.circuit.localLength p=32 := rfl
private lemma l3 (i : Var TableFreePairEntry.Inputs K) : TableFreePairEntry.circuit.localLength i=1657 := TableFreePairEntry.len i
attribute [local irreducible] TableFreeSetup.circuit TableFreeSign.circuit TableFreePairEntry.circuit
section
variable (setupC : FormalCircuit K TableFreeSetup.Inputs TableFreeSetup.Out)
    (signC : FormalCircuit K TableFreeSwap.Pt TableFreeSign.Out)
    (pairC : FormalCircuit K TableFreePairEntry.Inputs TableFreePairEntry.Out)
variable (a1 : setupC.Assumptions=fun _=>True) (s1 : setupC.Spec=fun i o=>o=TableFreeSetup.value i) (n1 : setupC.channelsWithRequirements=[]) (a2 : signC.Assumptions=TableFreeSign.A) (s2 : signC.Spec=TableFreeSign.S) (n2 : signC.channelsWithRequirements=[]) (a3 : pairC.Assumptions=TableFreePairEntry.A) (s3 : pairC.Spec=TableFreePairEntry.S) (n3 : pairC.channelsWithRequirements=[])
variable (l1 : ∀ i,setupC.localLength i=57) (l2 : ∀ i,signC.localLength i=32) (l3 : ∀ i,pairC.localLength i=1657)
variable [el : ElaboratedCircuit K Inputs Out (program setupC signC pairC)]
include a1 s1 in
private lemma readSetup (e : Environment K) (p : Var TableFreeSwap.Pt K) (n : ℕ) (h : FH setupC (si p) e n) :
    ProvableStruct.eval e (setupC.output (si p) n)=TableFreeSetup.value (si (ProvableStruct.eval e p)) := by
  simp only [FH,a1,s1,evS,circuit_norm] at h;exact h
include a2 s2 in
private lemma readSign (e : Environment K) (p : Var TableFreeSwap.Pt K) (n : ℕ) (h : FH signC p e n) :
    TableFreeSign.A (ProvableStruct.eval e p) → TableFreeSign.S (ProvableStruct.eval e p) (ProvableStruct.eval e (signC.output p n)) := by
  simp only [FH,a2,s2,circuit_norm] at h;exact h
private lemma pairEv (e : Environment K) (p q1 q2 : Var TableFreeSwap.Pt K) (u : Var TableFreeSetup.Out K) (py : Var Emu K) :
    ProvableStruct.eval e (⟨⟨p,q1,q2,u⟩,py⟩ : Var TableFreePairEntry.Inputs K)=⟨⟨ProvableStruct.eval e p,ProvableStruct.eval e q1,ProvableStruct.eval e q2,ProvableStruct.eval e u⟩,Vector.map (Expression.eval e) py⟩ := by simp only [circuit_norm]
include a3 s3 in
private lemma readPair (e : Environment K) (p q1 q2 : Var TableFreeSwap.Pt K) (u : Var TableFreeSetup.Out K) (py : Var Emu K) (n : ℕ)
    (h : FH pairC ⟨⟨p,q1,q2,u⟩,py⟩ e n) :
    TableFreePairEntry.A ⟨⟨ProvableStruct.eval e p,ProvableStruct.eval e q1,ProvableStruct.eval e q2,ProvableStruct.eval e u⟩,Vector.map (Expression.eval e) py⟩ →
    TableFreePairEntry.S ⟨⟨ProvableStruct.eval e p,ProvableStruct.eval e q1,ProvableStruct.eval e q2,ProvableStruct.eval e u⟩,Vector.map (Expression.eval e) py⟩ (ProvableStruct.eval e (pairC.output ⟨⟨p,q1,q2,u⟩,py⟩ n)) := by
  simp only [FH,a3,s3,pairEv,circuit_norm] at h;exact h
include a3 in
private lemma isPair (ep : ProverEnvironment K) (p q1 q2 : Var TableFreeSwap.Pt K) (u : Var TableFreeSetup.Out K) (py : Var Emu K) :
    pairC.Assumptions (eval ep (⟨⟨p,q1,q2,u⟩,py⟩ : Var TableFreePairEntry.Inputs K))=TableFreePairEntry.A ⟨⟨ProvableStruct.eval ep.toEnvironment p,ProvableStruct.eval ep.toEnvironment q1,ProvableStruct.eval ep.toEnvironment q2,ProvableStruct.eval ep.toEnvironment u⟩,Vector.map (Expression.eval ep.toEnvironment) py⟩ := by simp only [a3,pairEv,circuit_norm]
include a2 in
private lemma isSign (ep : ProverEnvironment K) (p : Var TableFreeSwap.Pt K) : signC.Assumptions (eval ep p)=TableFreeSign.A (ProvableStruct.eval ep.toEnvironment p) := by simp only [a2,circuit_norm]
include l1 l2 l3 a1 s1 a2 s2 a3 s3
include n1 n2 n3 in
lemma soundP : Soundness K (program setupC signC pairC) A S := by
  intro n e i z he h hh;subst z;rcases i with ⟨up,um,vp,vm⟩
  rw [←ElaboratedCircuit.output_eq]
  rw [show (program setupC signC pairC ⟨up,um,vp,vm⟩).operations n=(body setupC signC pairC ⟨up,um,vp,vm⟩ n).operations n from rfl] at hh
  unfold body at hh
  rw [fsound _ _ _ _ _ _ _ _ _ _ _ _ n l1 l2 l3 e] at hh
  obtain ⟨hp,hm,hv,hw,h0,h1,h2,h3⟩:=hh
  have hi : A (⟨ProvableStruct.eval e up,ProvableStruct.eval e um,ProvableStruct.eval e vp,ProvableStruct.eval e vm⟩) := by simpa only [circuit_norm] using h
  obtain ⟨⟨av,aw⟩,⟨ar0,ar1,ar2,ar3⟩,sp⟩:=post _ _ _ _ _ hi (readSetup setupC a1 s1 e _ _ hp) (readSetup setupC a1 s1 e _ _ hm) (readSign signC a2 s2 e _ _ hv) (readSign signC a2 s2 e _ _ hw)
  constructor
  · rw [show (program setupC signC pairC ⟨up,um,vp,vm⟩).output n=(body setupC signC pairC ⟨up,um,vp,vm⟩ n).output n from rfl]
    unfold body;rw [fout]
    simp only [ProvableStruct.eval_eq_eval,evP,evR1,evR2]
    rw [show ProvableStruct.eval e (⟨up,um,vp,vm⟩ : Var Inputs K)=⟨ProvableStruct.eval e up,ProvableStruct.eval e um,ProvableStruct.eval e vp,ProvableStruct.eval e vm⟩ by simp only [circuit_norm]]
    apply sp
    · have hrow:=readPair pairC a3 s3 e _ _ _ _ _ _ h0
      rw [evPos,evNeg,evNY] at hrow;exact hrow ar0
    · have hrow:=readPair pairC a3 s3 e _ _ _ _ _ _ h1
      rw [evPos,evNeg,evNY] at hrow;exact hrow ar1
    · have hrow:=readPair pairC a3 s3 e _ _ _ _ _ _ h2
      rw [evPos,evNeg,evNY] at hrow;exact hrow ar2
    · have hrow:=readPair pairC a3 s3 e _ _ _ _ _ _ h3
      rw [evPos,evNeg,evNY] at hrow;exact hrow ar3
  · rw [show (program setupC signC pairC ⟨up,um,vp,vm⟩).operations n=(body setupC signC pairC ⟨up,um,vp,vm⟩ n).operations n from rfl];unfold body;exact freq _ _ _ _ _ _ _ _ _ _ _ _ _ e n1 n2 n3
lemma completeP : Completeness K (program setupC signC pairC) A := by
  intro n e i hh z he h;subst z;rcases i with ⟨up,um,vp,vm⟩
  have hop : (program setupC signC pairC ⟨up,um,vp,vm⟩).operations n=(body setupC signC pairC ⟨up,um,vp,vm⟩ n).operations n := rfl
  rw [hop] at hh ⊢
  unfold body at hh ⊢
  rw [fuses _ _ _ _ _ _ _ _ _ _ _ _ n l1 l2 l3 e] at hh
  obtain ⟨hp,hm,hv,hw,_⟩:=hh
  have hi : A (⟨ProvableStruct.eval e.toEnvironment up,ProvableStruct.eval e.toEnvironment um,ProvableStruct.eval e.toEnvironment vp,ProvableStruct.eval e.toEnvironment vm⟩) := by simpa only [circuit_norm] using h
  obtain ⟨⟨av,aw⟩,⟨ar0,ar1,ar2,ar3⟩,sp⟩:=post _ _ _ _ _ hi (readSetup setupC a1 s1 e.toEnvironment _ _ hp) (readSetup setupC a1 s1 e.toEnvironment _ _ hm) (readSign signC a2 s2 e.toEnvironment _ _ hv) (readSign signC a2 s2 e.toEnvironment _ _ hw)
  rw [fcomplete]
  refine ⟨a1 ▸ trivial,a1 ▸ trivial,?_,?_,?_,?_,?_,?_⟩
  · rw [isSign _ a2];exact av
  · rw [isSign _ a2];exact aw
  · rw [isPair _ a3,evPos,evNeg,evNY];exact ar0
  · rw [isPair _ a3,evPos,evNeg,evNY];exact ar1
  · rw [isPair _ a3,evPos,evNeg,evNY];exact ar2
  · rw [isPair _ a3,evPos,evNeg,evNY];exact ar3
end
lemma soundness : Soundness K main A S := soundP _ _ _ a1 s1 n1 a2 s2 n2 a3 s3 n3 l1 l2 l3
lemma completeness : Completeness K main A := completeP _ _ _ a1 s1 a2 s2 a3 s3 l1 l2 l3
noncomputable def circuit : FormalCircuit K Inputs Out where
  main;elaborated;Assumptions := A;Spec := S;soundness;completeness
  requirementsChannelsLawful := by
    intro i n;refine ⟨?_,?_,?_⟩
    · simp only [main,program,body,frame,n1,n2,n3,circuit_norm,seval]
    · intro ch hc;simp only [main,program,body,frame,n1,n2,n3,circuit_norm,seval] at hc
    · intro e h;simp only [main,program,body,frame,n1,n2,n3,circuit_norm,seval]
end Solution.Secp256k1ScalarMul.TableFreeAssembly
