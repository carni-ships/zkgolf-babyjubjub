import Solution.Secp256k1ScalarMul.TableFreeAdd
import Solution.Secp256k1ScalarMul.CompleteAdd
import Solution.Secp256k1ScalarMul.DivOrZeroS32
import Solution.Secp256k1ScalarMul.FoldCertificateCost
import Solution.Secp256k1ScalarMul.MulSubCircuitCost
import Solution.Secp256k1ScalarMul.FastPointTraits
import Solution.Secp256k1ScalarMul.TableFreeTransfer

section
namespace Solution.Secp256k1ScalarMul
open Challenge.CostR1CS Cost
open TableFreeDonor (K)
open Solution.Secp256k1ScalarMulFixedBase
namespace TableFreeMode
end TableFreeMode
namespace TableFreeModeHalf
theorem cost (i : Var Inputs K) : CostIs (main i) ⟨35,35⟩ := by
  unfold main
  change CostIs _ ((⟨16,16⟩:Count)+((⟨17,17⟩:Count)+(⟨2,2⟩+Count.zero)))
  refine CostIs.bind (costIs_sub_mux _) fun _=>?_
  refine CostIs.bind (Projection.cost11 _) fun _=>?_
  exact CostIs.bind (costIs_sub_mux _) fun _=>CostIs.pure _
end TableFreeModeHalf
namespace TableFreeSetup
theorem cost (i : Var Inputs K) : CostIs (main i) ⟨57,57⟩ := by
  unfold main
  change CostIs _ (Radix16Square.squareCost+(Radix16Square.squareCost+((⟨17,17⟩:Count)+Count.zero)))
  refine CostIs.bind (Radix16Square.costIs_call _) fun _=>?_
  refine CostIs.bind (Radix16Square.costIs_call _) fun _=>?_
  exact CostIs.bind (Projection.cost11 _) fun _=>CostIs.pure _
end TableFreeSetup
namespace TableFreeVirtual
private lemma vpbB0_ops (x : Var Emu K) (n : ℕ) :
    (ValidPBytes.mainWithB0 x).operations n = (ValidPBytes.main x).operations n := by
  simp only [ValidPBytes.mainWithB0, ValidPBytes.main, circuit_norm]
private lemma vpbB0_cost (x : Var Emu K) : CostIs (ValidPBytes.circuitWithB0 x) ⟨260, 265⟩ :=
  CostIs.subcircuitWithAssertion (fun n => by
    change operationCount ((ValidPBytes.mainWithB0 x).operations n) = ⟨260, 265⟩
    rw [vpbB0_ops]; exact PointValidCost.costIs_validPBytes x n)
private lemma vpbB0_shape (x : Var Emu K) (hx : AffineW x) : IsR1CSCirc (ValidPBytes.circuitWithB0 x) :=
  IsR1CSCirc.subcircuitWithAssertion (fun n => by
    change operationsIsR1CS ((ValidPBytes.mainWithB0 x).operations n)
    rw [vpbB0_ops]; exact PointValidCost.isR1CS_validPBytes x hx n)
private lemma vpbB0_ir (x : Var Emu K) : Challenge.WitgenIR.UsesIRCirc (ValidPBytes.circuitWithB0 x) :=
  Challenge.WitgenIR.UsesIRCirc.subcircuitWithAssertion (fun n => by
    change Challenge.WitgenIR.operationsUseIR ((ValidPBytes.mainWithB0 x).operations n)
    rw [vpbB0_ops]; exact ValidPBytes.usesIR x n)
theorem cost (i : Var CompleteAdd.Inputs K) : CostIs (main i) ⟨528,530⟩ := by
  unfold main
  change CostIs _ ((⟨8,0⟩:Count)+(⟨260,265⟩+(⟨260,265⟩+Count.zero)))
  refine CostIs.bind (CostIs.witnessIR XY _) fun _=>?_
  refine CostIs.bind (PointValidCost.costIs_sub_validPBytes _) fun _=>?_
  exact CostIs.bind (vpbB0_cost _) fun _=>CostIs.pure _
end TableFreeVirtual
namespace TableFreePairAdd
theorem cost (i : Var Inputs K) : CostIs (main i) ⟨1627,1638⟩ := by
  unfold main
  change CostIs _ ((⟨3,4⟩:Count)+(⟨16,16⟩+(Radix16Square.squareCost+(⟨2,2⟩+(⟨35,35⟩+(⟨528,530⟩+(⟨218,221⟩+(⟨4,4⟩+(⟨4,4⟩+(⟨4,4⟩+(⟨35,35⟩+(⟨528,530⟩+(⟨218,221⟩+(⟨4,4⟩+(⟨4,4⟩+(⟨4,4⟩+Count.zero))))))))))))))))
  refine CostIs.bind (costIs_sub_eqFe _) fun _=>?_
  refine CostIs.bind (costIs_sub_mux _) fun _=>?_
  refine CostIs.bind (Radix16Square.costIs_call _) fun _=>?_
  refine CostIs.bind (costIs_sub_cancelLow _) fun _=>?_
  refine CostIs.bind (CostIs.subcircuit (circuit:=TableFreeModeHalf.circuit) (TableFreeModeHalf.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.subcircuitWithAssertion (circuit:=TableFreeVirtual.circuit) (TableFreeVirtual.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.assertion (circuit:=TableFreeCheck.circuit) (TableFreeCheck.cost _)) fun _=>?_
  refine CostIs.bind (costIs_sub_mux _) fun _=>?_
  refine CostIs.bind (costIs_sub_mux _) fun _=>?_
  refine CostIs.bind (costIs_sub_mux _) fun _=>?_
  refine CostIs.bind (CostIs.subcircuit (circuit:=TableFreeModeHalf.circuit) (TableFreeModeHalf.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.subcircuitWithAssertion (circuit:=TableFreeVirtual.circuit) (TableFreeVirtual.cost _)) fun _=>?_
  refine CostIs.bind (CostIs.assertion (circuit:=TableFreeCheck.circuit) (TableFreeCheck.cost _)) fun _=>?_
  refine CostIs.bind (costIs_sub_mux _) fun _=>?_
  refine CostIs.bind (costIs_sub_mux _) fun _=>?_
  exact CostIs.bind (costIs_sub_mux _) fun _=>CostIs.pure _
end TableFreePairAdd
end Solution.Secp256k1ScalarMul
end

section
namespace Solution.Secp256k1ScalarMul
open TableFreeDonor (K)
open Solution.Secp256k1ScalarMulFixedBase SmallSquare Radix16 Radix16Products
open Challenge.CostR1CS Cost Challenge.WitgenIR
attribute [local irreducible] isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS
set_option maxRecDepth 16000
set_option maxHeartbeats 230000
namespace TableFreeStructure
abbrev W := fields 16
lemma sq (a : Var W K) (ha : AffineW a) : IsR1CSCirc (subcircuit Radix16Square.circuit a) :=
  IsR1CSCirc.subcircuit (circuit:=Radix16Square.circuit) (Radix16Square.shape _ ha)
lemma mux (s : Expression K) (a b : Var W K) (hs : Affine s) (ha : AffineW a) (hb : AffineW b) :
    IsR1CSCirc (subcircuit (Mux.circuit (M:=W)) ⟨s,a,b⟩) := isR1CS_sub_mux _ hs ha.affineProvable hb.affineProvable
lemma scaled (c : K) (a : Var W K) (ha : AffineW a) : AffineW (TableFreeSetup.scale (Expression.const c) a) := by
  intro j hj;rw [TableFreeSetup.scale,Vector.getElem_ofFn];exact Affine.fconst_mul _ (ha _ _)
lemma seven : AffineW (TableFreeSetup.k7 : Var W K) := by
  intro j hj;rw [TableFreeSetup.k7,Vector.getElem_ofFn];split <;> exact Affine.const _
lemma sqIR (i : Var W K) : UsesIRCirc (subcircuit Radix16Square.circuit i) := UsesIRCirc.subcircuit (Radix16Square.usesIR i)
lemma muxIR {M : TypeMap} [ProvableType M] (i : Var (Mux.Inputs M) K) : UsesIRCirc (subcircuit (Mux.circuit (M:=M)) i) := UsesIRCirc.subcircuit (ArithmeticIR.usesIR_mux i)
end TableFreeStructure
open TableFreeStructure
namespace TableFreeSetup
lemma shape (i : Var Inputs K) (hx : AffineW i.x) (hy : AffineW i.y) : IsR1CSCirc (main i) := by
  unfold main
  refine IsR1CSCirc.bind (sq _ hx) fun _=>?_
  refine IsR1CSCirc.bind_out (sq _ hy) fun n=>?_
  exact IsR1CSCirc.bind (IsR1CSCirc.subcircuit (circuit:=Projection.circuit11) (Projection.main_r1cs _ _ _ _ hx (affine_vsubE _ _ (Radix16Square.affine_call_output _ n) seven))) fun _=>IsR1CSCirc.pure _
private lemma s12Aff (i : Var Projection.Inputs K) (n : ℕ) : AffineW (Projection.circuit11.output i n) := by
  rw [show Projection.circuit11.output i n=(Projection.main _ _ _ i).output n from (Projection.circuit11.elaborated.output_eq i n).symm]
  exact Projection.affine_output _ _ _ _ _
lemma aff (i : Var Inputs K) (n : ℕ) : AffineW (circuit.output i n).nt ∧ AffineW (circuit.output i n).ct := by
  change AffineW (ElaboratedCircuit.output main i n).nt ∧ AffineW (ElaboratedCircuit.output main i n).ct
  rw [←elaborated.output_eq];simp only [main,circuit_norm]
  refine ⟨scaled _ _ (Radix16Square.affine_call_output _ _),TableFreeCheck.affine_embed11 _ ?_⟩
  intro j hj;rw [scale2,Vector.getElem_ofFn];exact Affine.fconst_mul _ (s12Aff _ _ _ _)
lemma ir (i : Var Inputs K) : UsesIRCirc (main i) := by
  unfold main;exact UsesIRCirc.bind (sqIR _) fun _=>UsesIRCirc.bind (sqIR _) fun _=>UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=Projection.circuit11) (Projection.main_usesIR _ _ _ _)) fun _=>UsesIRCirc.pure _
end TableFreeSetup
namespace TableFreeMode
def OutAff (o : Var Out K) := AffineW o.d ∧ AffineW o.d2 ∧ AffineW o.n ∧ AffineW o.nn
end TableFreeMode
namespace TableFreeModeHalf
def Aff (i : Var Inputs K) := AffineW i.py ∧ AffineW i.sy ∧ AffineW i.nt ∧ AffineW i.ct ∧ Affine i.t
def OutAff (o : Var Out K) := AffineW o.n ∧ AffineW o.nn
private lemma r12Aff (i : Var Projection.Inputs K) (n : ℕ) : AffineW (Projection.circuit11.output i n) := by
  rw [show Projection.circuit11.output i n=(Projection.main _ _ _ i).output n from (Projection.circuit11.elaborated.output_eq i n).symm]
  exact Projection.affine_output _ _ _ _ _
lemma shape (i : Var Inputs K) (h : Aff i) : IsR1CSCirc (main i) := by
  obtain ⟨hy,hs,ht,hc,hb⟩:=h
  unfold main
  refine IsR1CSCirc.bind (mux _ _ _ hb ht (affine_vsubE _ _ hs hy)) fun _=>?_
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (circuit:=Projection.circuit11) (Projection.main_r1cs _ _ _ _ (affine_vsubE _ _ hs hy) (affine_vsubE _ _ hs hy))) fun r=>?_
  exact IsR1CSCirc.bind (isR1CS_sub_mux _ hb (Radix16Projection.affine_pairExpr _ _ hc).affineProvable (r12Aff _ r).affineProvable) fun _=>IsR1CSCirc.pure _
lemma aff (i : Var Inputs K) (n : ℕ) : OutAff (circuit.output i n) := by
  change OutAff (ElaboratedCircuit.output main i n)
  rw [←elaborated.output_eq];simp only [main,OutAff,circuit_norm]
  exact ⟨(affineProvable_sub_mux _ _).affineW,TableFreeCheck.affine_embed11 _ (affineProvable_sub_mux _ _).affineW⟩
lemma ir (i : Var Inputs K) : UsesIRCirc (main i) := by
  unfold main;exact UsesIRCirc.bind (muxIR _) fun _=>UsesIRCirc.bind (UsesIRCirc.subcircuit (circuit:=Projection.circuit11) (Projection.main_usesIR _ _ _ _)) fun _=>UsesIRCirc.bind (muxIR _) fun _=>UsesIRCirc.pure _
end TableFreeModeHalf
namespace TableFreeCheck
def Aff (i : Var Inputs K) := AffineW i.d2 ∧ AffineW i.sx ∧ AffineW i.nn ∧ AffineW i.d ∧ AffineW i.sy ∧ AffineW i.n ∧ AffineW i.dx
lemma sub2Aff (a b : Var (fields 2) K) (ha : AffineW a) (hb : AffineW b) : AffineW (sub2 a b) := by
  intro s hs;rw [sub2,Vector.getElem_ofFn];exact Affine.sub (ha _ _) (hb _ _)
lemma join4Aff (a b : Var (fields 2) K) (ha : AffineW a) (hb : AffineW b) : AffineW (join4 a b) := by
  intro s hs
  change s < 4 at hs
  interval_cases s <;> simp only [join4]
  · exact ha 0 (by decide)
  · exact ha 1 (by decide)
  · exact hb 0 (by decide)
  · exact hb 1 (by decide)
lemma proj11Aff (i : Var Projection.Inputs K) (n : ℕ) : AffineW (Projection.circuit11.output i n) := by
  rw [show Projection.circuit11.output i n=(Projection.main _ _ _ i).output n from (Projection.circuit11.elaborated.output_eq i n).symm]
  exact Projection.affine_output _ _ _ _ _
lemma proj7Aff (i : Var Projection.Inputs K) (n : ℕ) : AffineW (Projection.circuit7.output i n) := by
  rw [show Projection.circuit7.output i n=(Projection.main _ _ _ i).output n from (Projection.circuit7.elaborated.output_eq i n).symm]
  exact Projection.affine_output _ _ _ _ _
lemma shape (i : Var Inputs K) (h : Aff i) : IsR1CSCirc (main i) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=h
  unfold main
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (circuit:=Projection.circuit11) (Projection.main_r1cs _ _ _ _ h1 h2)) fun x=>?_
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (circuit:=Projection.circuit7) (Projection.main_r1cs _ _ _ _ h4 h5)) fun y=>?_
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (circuit:=Projection.circuit7) (Projection.main_r1cs _ _ _ _ h6 h7)) fun z=>?_
  exact IsR1CSCirc.assertion (circuit:=TableFreePairCert.circuit) (TableFreePairCert.shape _ (join4Aff _ _ (sub2Aff _ _ (proj11Aff _ x) (Radix16Projection.affine_pairExpr _ _ h3)) (sub2Aff _ _ (proj7Aff _ y) (proj7Aff _ z))))
end TableFreeCheck
namespace TableFreeVirtual
lemma xyAff (n : ℕ) : AffineW (varFromOffset (F:=K) XY n).x ∧ AffineW (varFromOffset (F:=K) XY n).y := by
  simp only [circuit_norm]
  exact ⟨affineW_mapRange_var _,affineW_mapRange_var _⟩
def OutAff (v : Var Out K) := (AffineW v.x.word ∧ AffineW v.x.bytes) ∧ (AffineW v.y.word ∧ AffineW v.y.bytes) ∧ AffineW v.yb0
lemma b0Aff (x : Var Emu K) (hx : AffineW x) (n : ℕ) : AffineW (ValidPBytes.circuitWithB0.output x n).b0 := by
  have hlo : AffineW (Vector.mapRange 63 (fun i => (var { index := n + i } : Expression K))) := by
    intro i hi; rw [Vector.getElem_mapRange]; exact Affine.var _
  intro j hj
  simp only [ValidPBytes.circuitWithB0, circuit_norm]
  by_cases hlt : j < 63
  · simp only [hlt, dif_pos]
    exact Affine.var _
  · have hj63 : j = 63 := by change j < 64 at hj; omega
    subst hj63
    simp only [lt_irrefl, dite_false]
    exact Affine.fconst_mul _ (Affine.sub (hx 0 (by decide)) (Cost.affine_fieldFromBitsExpr _ hlo))
lemma shape (i : Var CompleteAdd.Inputs K) : IsR1CSCirc (main i) := by
  unfold main
  refine IsR1CSCirc.bind_out (IsR1CSCirc.witnessIR XY _) fun n=>?_
  refine IsR1CSCirc.bind (PointValidCost.isR1CS_sub_validPBytes _ (xyAff n).1) fun _=>?_
  exact IsR1CSCirc.bind (vpbB0_shape _ (xyAff n).2) fun _=>IsR1CSCirc.pure _
lemma aff (i : Var CompleteAdd.Inputs K) (n : ℕ) : OutAff (circuit.output i n) := by
  change OutAff (ElaboratedCircuit.output main i n)
  have hh:=xyAff n
  rw [←elaborated.output_eq];simp only [main,OutAff,circuit_norm] at hh ⊢
  exact ⟨⟨hh.1,PointValidCost.affineW_validPBytes_output _ hh.1 _⟩,⟨hh.2,PointValidCost.affineW_validPBytes_output _ hh.2 _⟩,b0Aff _ hh.2 _⟩
lemma ir (i : Var CompleteAdd.Inputs K) : UsesIRCirc (main i) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.witnessIR XY _ ?_) fun _=>?_
  · unfold TableFreeAdvice.ir;trivial
  refine UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (circuit:=ValidPBytes.circuit) (ValidPBytes.usesIR _)) fun _=>?_
  exact UsesIRCirc.bind (vpbB0_ir _) fun _=>UsesIRCirc.pure _
end TableFreeVirtual
end Solution.Secp256k1ScalarMul
end
