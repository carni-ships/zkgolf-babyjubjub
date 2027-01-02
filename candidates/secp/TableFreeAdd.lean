import Solution.Secp256k1ScalarMul.TableFreeAddModel
import Solution.Secp256k1ScalarMul.TableFreeLowsSel
namespace Solution.Secp256k1ScalarMul.TableFreeAdd
open TableFreeDonor (K)
open TableFree (fromBytes)
open Solution.Secp256k1ScalarMulFixedBase SmallSquare Radix16 Radix16Products
set_option maxRecDepth 24000
set_option maxHeartbeats 400000
def ei {F : Type} (i : Inputs F) : EqFe.Inputs F := ⟨i.other.point.x,i.p.point.x⟩
def ci {F : Type} (i : Inputs F) (t : F) : CancelLow.Inputs F := ⟨t,i.p.point.y,i.other.point.y⟩
def xi {F : Type} [Add F] [Sub F] (i : Inputs F) (c : F) (v : TableFreeVirtual.Out F) : Mux.Inputs Emu F :=
  ⟨i.other.point.isInf+c,TableFreeFlags.dx i.p.point.x i.other.point.x,v.x.word⟩
def yi {F : Type} (i : Inputs F) (v : TableFreeVirtual.Out F) : Mux.Inputs Emu F :=
  ⟨i.other.point.isInf,i.p.point.y,v.y.word⟩
def li {F : Type} [Add F] [Sub F] [Mul F] [OfNat F 256] [OfNat F 65536] (i : Inputs F) (c : F) (v : TableFreeVirtual.Out F) : Mux.Inputs Emu F :=
  ⟨i.other.point.isInf+c,TableFreeLows.lowsDiff i.p.x i.other.x,TableFreeLows.lowsOf (fromBytes v.x.bytes)⟩

lemma facts (i : Inputs K) (h : A i) {t c : K} (ht : EqFe.Spec (ei i) t) (hc : IsBool t → CancelLow.Spec (ci i t) c) :
    t=TableFreeFlags.bit (sflag i) ∧ IsBool t ∧
    c=(if i.other.point.isInf=1 then 0 else if TableFreeRoute.canceled i.p.point i.other.point then 1 else 0) ∧
    IsBool (i.other.point.isInf+c) := by
  have tf:=mode_ready i h ht
  have tb:=tf.symm ▸ TableFreeFlags.bitBool (sflag i)
  have cc:=TableFreeFlags.cancelEq h.1 ht (hc tb)
  exact ⟨tf,tb,cc,TableFreeFlags.selectBool h.1.2.1.1 cc⟩
private lemma virtualVal (i : Inputs K) (v : TableFreeVirtual.Out K) (hint : ProverHint K)
    (h : TableFreeVirtual.PS (points i) v hint) : TableFreeVirtual.S v ∧
    (⟨decodeFe v.x.word,decodeFe v.y.word⟩ : Specs.ShortWeierstrass.Point Specs.Secp256k1.Fp)=
      TableFree.chart (decodeFe i.p.point.x) (decodeFe i.p.point.y) (decodeFe i.other.point.x) (decodeFe i.other.point.y) := by
  let P := TableFree.chart (decodeFe i.p.point.x) (decodeFe i.p.point.y) (decodeFe i.other.point.x) (decodeFe i.other.point.y)
  have xx : v.x.word=emuOfNat P.x.val := congrArg TableFreeVirtual.XY.x h.1
  have yy : v.y.word=emuOfNat P.y.val := congrArg TableFreeVirtual.XY.y h.1
  exact ⟨⟨⟨xx ▸ CompleteAdd.fe_valid_emuOfNat (ZMod.val_lt P.x),h.2.1⟩,⟨yy ▸ CompleteAdd.fe_valid_emuOfNat (ZMod.val_lt P.y),h.2.2.1⟩,h.2.2.2⟩,by rw [xx,yy,CompleteAdd.decodeFe_emuOfNat_val,CompleteAdd.decodeFe_emuOfNat_val]⟩
lemma finish (i : Inputs K) (h : A i) {t c : K} {m : TableFreeMode.Out K} {v : TableFreeVirtual.Out K} {x y : Emu K}
    (ht : EqFe.Spec (ei i) t) (hc : IsBool t → CancelLow.Spec (ci i t) c)
    (hm : IsBool t → m=TableFreeMode.value (mode i t)) (hv : TableFreeVirtual.S v)
    (hs : TableFreeCheck.A (check i m v) → TableFreeCheck.S (check i m v))
    (hx : IsBool (i.other.point.isInf+c) → Mux.Spec (xi i c v) x)
    (hy : IsBool i.other.point.isInf → Mux.Spec (yi i v) y)
    {l : Emu K} (hl : IsBool (i.other.point.isInf+c) → Mux.Spec (li i c v) l) : S i ⟨⟨x,y,c⟩,l⟩ := by
  obtain ⟨tf,tb,cc,cb⟩:=facts i h ht hc
  obtain ⟨ad,sp⟩:=residual i h tf (hm tb) hv
  refine ⟨?_,?_,?_⟩
  · change CompleteAdd.Spec (points i) ⟨x,y,c⟩
    rw [TableFreeFlags.selected h.1 cc (hx cb) (hy h.1.2.1.1)]
    exact TableFreeRoute.correct _ _ h.1 hv.1.1 hv.2.1.1 (sp.mp (hs ad))
  · intro hpe hqe
    have hvl := TableFreeLows.halves_of_exact (TableFreeLows.exact_of_bytes hv.1.1.1 hv.1.2)
    change XHalves.HalvesOf (if c=1 then emuOfNat 0 else x) l
    rw [hx cb]
    exact TableFreeLows.lows_canon h.1 cc hpe hqe hvl (hl cb)
  · intro hc1
    have hq : i.other.point.isInf ≠ 1 := by
      intro hq
      rw [if_pos hq] at cc
      exact zero_ne_one (cc.symm.trans hc1)
    rw [if_neg hq] at cc
    have he : TableFreeRoute.canceled i.p.point i.other.point := by
      by_contra hn
      rw [if_neg hn] at cc
      exact zero_ne_one (cc.symm.trans hc1)
    have q0 : i.other.point.isInf = 0 := by
      rcases h.1.2.1.1 with q | q
      · exact q
      · exact absurd q hq
    change c = 1 at hc1
    have hs1 : i.other.point.isInf + c = 1 := by rw [q0, hc1, zero_add]
    change x = emuOfNat 0
    have hxc := hx cb
    dsimp only [Mux.Spec, xi] at hxc
    rw [hxc, if_pos hs1]
    have hxy : i.p.point.x = i.other.point.x := TableFreeLows.limbs_eq h.1.1.2.1 h.1.2.1.2.1 he.1
    rw [hxy, TableFreeLows.dx_self]
lemma honest (i : Inputs K) (h : A i) {t c : K} {m : TableFreeMode.Out K} {v : TableFreeVirtual.Out K}
    (ht : EqFe.Spec (ei i) t) (hc : IsBool t → CancelLow.Spec (ci i t) c)
    (hm : IsBool t → m=TableFreeMode.value (mode i t)) (hint : ProverHint K) (hv : TableFreeVirtual.PS (points i) v hint) :
    IsBool t ∧ IsBool t ∧ (TableFreeCheck.A (check i m v) ∧ TableFreeCheck.S (check i m v)) ∧ IsBool (i.other.point.isInf+c) ∧ IsBool i.other.point.isInf ∧ IsBool (i.other.point.isInf+c) := by
  obtain ⟨tf,tb,cc,cb⟩:=facts i h ht hc
  obtain ⟨sv,cv⟩:=virtualVal i v hint hv
  obtain ⟨ad,sp⟩:=residual i h tf (hm tb) sv
  exact ⟨tb,tb,⟨ad,sp.mpr cv⟩,cb,h.1.2.1.1,cb⟩
lemma eb (e : Environment K) (b : Var (fields coordBytes) K) :
    (fromBytes b).map (Expression.eval e)=fromBytes (b.map (Expression.eval e)) := by
  ext j hj;simp only [fromBytes,Vector.getElem_map,Vector.getElem_ofFn,Expression.eval]
lemma edx (e : Environment K) (a b : Var Emu K) :
    (TableFreeFlags.dx a b).map (Expression.eval e)=TableFreeFlags.dx (a.map (Expression.eval e)) (b.map (Expression.eval e)) := by
  ext j hj;simp only [TableFreeFlags.dx,Vector.getElem_map,Vector.getElem_ofFn,circuit_norm]
lemma ec (e : Environment K) (i : Var Inputs K) (m : Var TableFreeMode.Out K) (v : Var TableFreeVirtual.Out K) :
    ProvableStruct.eval e (checkE i m v)=check (ProvableStruct.eval e i) (ProvableStruct.eval e m) (ProvableStruct.eval e v) := by
  rcases i with ⟨⟨p,x,y⟩,⟨q,a,b⟩,s⟩;cases m;rcases v with ⟨⟨_,_⟩,⟨_,_⟩⟩
  simp only [checkE,check,circuit_norm,map_vaddE,map_vsubE,eb]
lemma ee (e : Environment K) (i : Var Inputs K) : ProvableStruct.eval e (ei i)=ei (ProvableStruct.eval e i) := by
  rcases i with ⟨⟨⟨_,_,_⟩,_,_⟩,⟨⟨_,_,_⟩,_,_⟩,_⟩;simp only [ei,circuit_norm]
lemma ect (e : Environment K) (i : Var Inputs K) (t : Expression K) : ProvableStruct.eval e (ci i t)=ci (ProvableStruct.eval e i) (Expression.eval e t) := by
  rcases i with ⟨⟨⟨_,_,_⟩,_,_⟩,⟨⟨_,_,_⟩,_,_⟩,_⟩;simp only [ci,circuit_norm]
lemma ep (e : Environment K) (i : Var Inputs K) : ProvableStruct.eval e (points i)=points (ProvableStruct.eval e i) := by
  rcases i with ⟨⟨_,_,_⟩,⟨_,_,_⟩,_⟩;simp only [points,circuit_norm]
lemma ex (e : Environment K) (i : Var Inputs K) (c : Expression K) (v : Var TableFreeVirtual.Out K) : ProvableStruct.eval e (xi i c v)=xi (ProvableStruct.eval e i) (Expression.eval e c) (ProvableStruct.eval e v) := by
  rcases i with ⟨⟨⟨_,_,_⟩,_,_⟩,⟨⟨_,_,_⟩,_,_⟩,_⟩;rcases v with ⟨⟨_,_⟩,⟨_,_⟩⟩;simp only [xi,circuit_norm,edx]
lemma ey (e : Environment K) (i : Var Inputs K) (v : Var TableFreeVirtual.Out K) : ProvableStruct.eval e (yi i v)=yi (ProvableStruct.eval e i) (ProvableStruct.eval e v) := by
  rcases i with ⟨⟨⟨_,_,_⟩,_,_⟩,⟨⟨_,_,_⟩,_,_⟩,_⟩;rcases v with ⟨⟨_,_⟩,⟨_,_⟩⟩;simp only [yi,circuit_norm]
lemma el (e : Environment K) (i : Var Inputs K) (c : Expression K) (v : Var TableFreeVirtual.Out K) : ProvableStruct.eval e (li i c v)=li (ProvableStruct.eval e i) (Expression.eval e c) (ProvableStruct.eval e v) := by
  rcases i with ⟨⟨⟨_,_,_⟩,_,_⟩,⟨⟨_,_,_⟩,_,_⟩,_⟩;rcases v with ⟨⟨_,_⟩,⟨_,_⟩⟩
  simp only [li,circuit_norm,TableFreeLows.eval_lowsDiff,TableFreeLows.eval_lowsOf,eb]
lemma ea : EqFe.circuit.Assumptions=fun _=>True := rfl
lemma es : EqFe.circuit.Spec=EqFe.Spec := rfl
lemma en : EqFe.circuit.channelsWithRequirements=[] := rfl
lemma ca : CancelLow.circuit.Assumptions=CancelLow.Assumptions := rfl
lemma cs : CancelLow.circuit.Spec=CancelLow.Spec := rfl
lemma cn : CancelLow.circuit.channelsWithRequirements=[] := rfl
lemma da : TableFreeCheck.circuit.Assumptions=TableFreeCheck.A := rfl
lemma ds : TableFreeCheck.circuit.Spec=TableFreeCheck.S := rfl
lemma dn : TableFreeCheck.circuit.channelsWithRequirements=[] := rfl
lemma va : TableFreeVirtual.circuit.Assumptions=fun _ _=>True := rfl
lemma vs : TableFreeVirtual.circuit.Spec=fun _ o _=>TableFreeVirtual.S o := rfl
lemma vp : TableFreeVirtual.circuit.ProverAssumptions=fun _ _ _=>True := rfl
lemma vb : TableFreeVirtual.circuit.ProverSpec=TableFreeVirtual.PS := rfl
lemma vn : TableFreeVirtual.circuit.channelsWithRequirements=[] := rfl
lemma xa : (Mux.circuit (M:=Emu)).Assumptions=Mux.Assumptions := rfl
lemma xs : (Mux.circuit (M:=Emu)).Spec=Mux.Spec := rfl
lemma xn : (Mux.circuit (M:=Emu)).channelsWithRequirements=[] := rfl

end Solution.Secp256k1ScalarMul.TableFreeAdd

section
namespace Solution.Secp256k1ScalarMul.TableFreePairAdd
open TableFreeDonor (K)
open TableFree (fromBytes)
open Solution.Secp256k1ScalarMulFixedBase SmallSquare Radix16 Radix16Products
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000
structure Inputs (F : Type) where
  p : TableFreeSwap.Pt F
  q1 : TableFreeSwap.Pt F
  q2 : TableFreeSwap.Pt F
  setup : TableFreeSetup.Out F
  deriving ProvableStruct
structure Out (F : Type) where
  o1 : TableFreeAdd.Out F
  o2 : TableFreeAdd.Out F
  o1b0 : fields limbBits F
  o2b0 : fields limbBits F
  deriving ProvableStruct
def in1 {F : Type} (i : Inputs F) : TableFreeAdd.Inputs F := ⟨i.p,i.q1,i.setup⟩
def in2 {F : Type} (i : Inputs F) : TableFreeAdd.Inputs F := ⟨i.p,i.q2,i.setup⟩
def A (i : Inputs K) := TableFreeAdd.A (in1 i) ∧ TableFreeAdd.A (in2 i) ∧
  (i.q2.point.x=i.q1.point.x ∧ i.q2.point.isInf=i.q1.point.isInf ∧ i.q2.x=i.q1.x ∧
    (i.q1.point.isInf=0 → decodeFe i.q2.point.y = -decodeFe i.q1.point.y))
def S (i : Inputs K) (o : Out K) := TableFreeAdd.S (in1 i) o.o1 ∧ TableFreeAdd.S (in2 i) o.o2 ∧
  (∀ k : Fin limbBits, IsBool (o.o1b0[k.val]'k.isLt)) ∧
  (i.q1.point.isInf = 0 → ∑ k : Fin limbBits, (o.o1b0[k.val]'k.isLt).val * 2 ^ k.val = (o.o1.P.y[0]'(by decide)).val) ∧
  (∀ k : Fin limbBits, IsBool (o.o2b0[k.val]'k.isLt)) ∧
  (i.q2.point.isInf = 0 → ∑ k : Fin limbBits, (o.o2b0[k.val]'k.isLt).val * 2 ^ k.val = (o.o2.P.y[0]'(by decide)).val)
def dIn (i : Inputs K) (t : K) : Mux.Inputs (fields 16) K :=
  ⟨t,vadd i.p.y i.p.y,vsub i.q1.x i.p.x⟩
def dInE (i : Var Inputs K) (t : Expression K) : Var (Mux.Inputs (fields 16)) K :=
  ⟨t,vaddE i.p.y i.p.y,vsubE i.q1.x i.p.x⟩
noncomputable def main (i : Var Inputs K) : Circuit K (Var Out K) := do
  let t ← subcircuit EqFe.circuit (TableFreeAdd.ei (in1 i))
  let d ← subcircuit (Mux.circuit (M:=fields 16)) (dInE i t)
  let d2 ← subcircuit Radix16Square.circuit d
  let c1 ← subcircuit CancelLow.circuit (TableFreeAdd.ci (in1 i) t)
  let mh1 ← subcircuit TableFreeModeHalf.circuit (TableFreeAdd.modeHalf (in1 i) t)
  let v1 ← TableFreeVirtual.circuit (TableFreeAdd.points (in1 i))
  assertion TableFreeCheck.circuit (TableFreeAdd.checkE (in1 i) ⟨d,d2,mh1.n,mh1.nn⟩ v1)
  let x1 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.xi (in1 i) c1 v1)
  let y1 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.yi (in1 i) v1)
  let l1 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.li (in1 i) c1 v1)
  let c2 := t - c1
  let mh2 ← subcircuit TableFreeModeHalf.circuit (TableFreeAdd.modeHalf (in2 i) t)
  let v2 ← TableFreeVirtual.circuit (TableFreeAdd.points (in2 i))
  assertion TableFreeCheck.circuit (TableFreeAdd.checkE (in2 i) ⟨d,d2,mh2.n,mh2.nn⟩ v2)
  let x2 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.xi (in2 i) c2 v2)
  let y2 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.yi (in2 i) v2)
  let l2 ← subcircuit (Mux.circuit (M:=Emu)) (TableFreeAdd.li (in2 i) c2 v2)
  return ⟨⟨⟨x1,y1,c1⟩,l1⟩,⟨⟨x2,y2,c2⟩,l2⟩,v1.yb0,v2.yb0⟩
noncomputable instance elaborated : ElaboratedCircuit K Inputs Out main := by unfold main;elaborate_circuit
lemma eIn1 (e : Environment K) (i : Var Inputs K) : ProvableStruct.eval e (in1 i)=in1 (ProvableStruct.eval e i) := by
  rcases i with ⟨p,q1,q2,s⟩;simp only [in1,circuit_norm]
lemma eIn2 (e : Environment K) (i : Var Inputs K) : ProvableStruct.eval e (in2 i)=in2 (ProvableStruct.eval e i) := by
  rcases i with ⟨p,q1,q2,s⟩;simp only [in2,circuit_norm]
lemma edIn (e : Environment K) (i : Var Inputs K) (t : Expression K) :
    ProvableStruct.eval e (dInE i t)=dIn (ProvableStruct.eval e i) (Expression.eval e t) := by
  rcases i with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,_⟩;simp only [dInE,dIn,circuit_norm,map_vaddE,map_vsubE]
lemma emh (e : Environment K) (i : Var TableFreeAdd.Inputs K) (t : Expression K) :
    ProvableStruct.eval e (TableFreeAdd.modeHalf i t)=TableFreeAdd.modeHalf (ProvableStruct.eval e i) (Expression.eval e t) := by
  rcases i with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_⟩⟩;simp only [TableFreeAdd.modeHalf,circuit_norm]
lemma emOut (e : Environment K) (d d2 : Var (fields 16) K) (mh : Var TableFreeModeHalf.Out K) :
    ProvableStruct.eval e (⟨d,d2,mh.n,mh.nn⟩ : Var TableFreeMode.Out K)=
      ⟨d.map (Expression.eval e),d2.map (Expression.eval e),(ProvableStruct.eval e mh).n,(ProvableStruct.eval e mh).nn⟩ := by
  cases mh;simp only [circuit_norm]
private lemma mxwa : (Mux.circuit (M:=fields 16)).Assumptions=Mux.Assumptions := rfl
private lemma mxws : (Mux.circuit (M:=fields 16)).Spec=Mux.Spec := rfl
private lemma mxwn : (Mux.circuit (M:=fields 16)).channelsWithRequirements=[] := rfl
private lemma sqa : Radix16Square.circuit.Assumptions=fun _=>True := rfl
private lemma sqs : Radix16Square.circuit.Spec=fun i o=>o=mulVec i i := rfl
private lemma sqn : Radix16Square.circuit.channelsWithRequirements=[] := rfl
private lemma mha : TableFreeModeHalf.circuit.Assumptions=TableFreeModeHalf.A := rfl
private lemma mhs : TableFreeModeHalf.circuit.Spec=fun i o=>o=TableFreeModeHalf.value i := rfl
private lemma mhn : TableFreeModeHalf.circuit.channelsWithRequirements=[] := rfl
attribute [local irreducible] EqFe.circuit CancelLow.circuit TableFreeModeHalf.circuit TableFreeCheck.circuit TableFreeVirtual.circuit Mux.circuit Radix16Square.circuit
private lemma evQ1Inf (e : Environment K) (i : Var Inputs K) :
    Expression.eval e i.q1.point.isInf = (ProvableStruct.eval e i).q1.point.isInf := by
  rcases i with ⟨⟨_, _, _⟩, ⟨⟨_, _, _⟩, _, _⟩, ⟨⟨_, _, _⟩, _, _⟩, _⟩; simp only [circuit_norm]
private lemma evQ2Inf (e : Environment K) (i : Var Inputs K) :
    Expression.eval e i.q2.point.isInf = (ProvableStruct.eval e i).q2.point.isInf := by
  rcases i with ⟨⟨_, _, _⟩, ⟨⟨_, _, _⟩, _, _⟩, ⟨⟨_, _, _⟩, _, _⟩, _⟩; simp only [circuit_norm]
private lemma evVW (e : Environment K) (v : Var TableFreeVirtual.Out K) :
    (ProvableStruct.eval e v).y.word = Vector.map (Expression.eval e) v.y.word := by
  rcases v with ⟨x, ⟨yw, yb⟩, yb0⟩; simp only [circuit_norm]
private lemma evYB0 (e : Environment K) (v : Var TableFreeVirtual.Out K) :
    (ProvableStruct.eval e v).yb0 = Vector.map (Expression.eval e) v.yb0 := by
  rcases v with ⟨x, y, yb0⟩; simp only [circuit_norm]
private lemma cancel_complement (i : Inputs K) (h : A i) {t c1 : K}
    (ht : EqFe.Spec (TableFreeAdd.ei (in1 i)) t)
    (hc1 : IsBool t → CancelLow.Spec (TableFreeAdd.ci (in1 i) t) c1) :
    IsBool t → CancelLow.Spec (TableFreeAdd.ci (in2 i) t) (t - c1) := by
  intro tb
  have h1 := h.1.1
  have h2 := h.2.1.1
  have heq := h.2.2
  have hc := hc1 tb
  change c1 = if i.p.point.y[0] = i.q1.point.y[0] then 0 else t at hc
  change t - c1 = if i.p.point.y[0] = i.q2.point.y[0] then 0 else t
  rcases tb with rfl | rfl
  · simp only [ite_self] at hc ⊢; rw [hc, sub_self]
  · obtain ⟨hp, hq1, hpf, hcanon1⟩ := h1
    obtain ⟨_, hq2, _, _⟩ := h2
    change i.p.point.isInf = 0 at hpf
    have hx1 : decodeFe i.q1.point.x = decodeFe i.p.point.x := by
      have hh := EqFe.flag_eq_decode_eq hq1.2.1 hp.2.1 ht
      rw [if_pos (by simp [hh])] at hh
      exact hh
    have hq1f : i.q1.point.isInf = 0 := by
      rcases hq1.1 with h0 | h1i
      · exact h0
      · exfalso
        have qp := hcanon1 h1i
        have pp := OrderFactsCerts.noXZero_secp (P := ⟨decodeFe i.p.point.x, decodeFe i.p.point.y⟩) (hp.2.2.2 hpf)
        change decodeFe i.p.point.x ≠ 0 at pp
        exact pp (hx1.symm.trans qp)
    have hq2f : i.q2.point.isInf = 0 := heq.2.1.trans hq1f
    have hx2 : decodeFe i.q2.point.x = decodeFe i.p.point.x := by rw [heq.1]; exact hx1
    have hy_opp : decodeFe i.q2.point.y = -decodeFe i.q1.point.y := heq.2.2.2 hq1f
    have hp_y_ne : decodeFe i.p.point.y ≠ 0 :=
      ProofBlocker.noOrderTwo ⟨decodeFe i.p.point.x, decodeFe i.p.point.y⟩ (hp.2.2.2 hpf)
    have heq1 := low_y_eq_iff_of_same_x hp hq1 hpf hq1f hx1
    have heq2 := low_y_eq_iff_of_same_x hp hq2 hpf hq2f hx2
    by_cases hpy : i.p.point.y[0] = i.q1.point.y[0]
    · rw [if_pos hpy] at hc; rw [hc, sub_zero]
      have hde : decodeFe i.p.point.y = decodeFe i.q1.point.y := heq1.mp hpy
      have hopp : decodeFe i.p.point.y + decodeFe i.q2.point.y = 0 := by rw [hde, hy_opp, add_neg_cancel]
      rw [if_neg (opposite_y_low_limb_ne hp.2.2.1 hq2.2.2.1 hopp hp_y_ne)]
    · rw [if_neg hpy] at hc; rw [hc, sub_self]
      have hor := same_x_y_eq_or_opp hp hq1 hpf hq1f hx1
      have hde : decodeFe i.p.point.y = decodeFe i.q2.point.y := by
        rcases hor with he | ho
        · exact False.elim (hpy (heq1.mpr he.symm))
        · rw [hy_opp]; exact eq_neg_of_add_eq_zero_left ho
      rw [if_pos (heq2.mpr hde)]
lemma soundness : Soundness K main A S := by
  intro n e i z he h hh;subst z
  rw [←elaborated.output_eq]
  simp only [main,TableFreeAdd.ea,TableFreeAdd.es,TableFreeAdd.en,mxwa,mxws,mxwn,sqa,sqs,sqn,
    TableFreeAdd.ca,TableFreeAdd.cs,TableFreeAdd.cn,mha,mhs,mhn,TableFreeAdd.da,TableFreeAdd.ds,TableFreeAdd.dn,
    TableFreeAdd.va,TableFreeAdd.vs,TableFreeAdd.vn,TableFreeAdd.xa,TableFreeAdd.xs,TableFreeAdd.xn,
    eIn1,eIn2,edIn,emh,emOut,TableFreeAdd.ee,TableFreeAdd.ect,TableFreeAdd.ep,TableFreeAdd.ec,
    TableFreeAdd.ex,TableFreeAdd.ey,TableFreeAdd.el,circuit_norm] at hh ⊢
  simp only [circuit_norm] at h
  obtain ⟨ht,hd,hd2,hc1,hm1,hv1,hs1,hx1,hy1,hl1,hm2,hv2,hs2,hx2,hy2,hl2⟩:=hh
  have h1 := h.1
  have h2 := h.2.1
  have heq := h.2.2
  have hc2 := cancel_complement (ProvableStruct.eval e i) h ht hc1
  have ht2 : EqFe.Spec (TableFreeAdd.ei (in2 (ProvableStruct.eval e i))) (Expression.eval e (EqFe.circuit.output (TableFreeAdd.ei (in1 i)) n)) := by
    change EqFe.Spec ⟨(ProvableStruct.eval e i).q2.point.x,(ProvableStruct.eval e i).p.point.x⟩ _
    rw [heq.1];exact ht
  refine ⟨TableFreeAdd.finish (in1 _) h1 ht hc1 (fun tb => ?_) hv1 hs1 hx1 hy1 hl1,
    TableFreeAdd.finish (in2 _) h2 ht2 hc2 (fun tb => ?_) hv2 hs2 hx2 hy2 hl2,
    ?_, ?_, ?_, ?_⟩
  · have hmh := hm1 tb
    have hd' := hd tb
    change _ = if _ = 1 then vadd _ _ else vsub _ _ at hd'
    rw [hmh]
    exact TableFreeAdd.modeHalf_eq (in1 _) hd' hd2
  · have hmh := hm2 tb
    have hd' := hd tb
    change _ = if _ = 1 then vadd (ProvableStruct.eval e i).p.y (ProvableStruct.eval e i).p.y else vsub (ProvableStruct.eval e i).q1.x (ProvableStruct.eval e i).p.x at hd'
    rw [← heq.2.2] at hd'
    rw [hmh]
    exact TableFreeAdd.modeHalf_eq (in2 _) hd' hd2
  · have hB := hv1.2.2.1; rw [evYB0] at hB; exact hB
  · intro hq0
    have hy := hy1 h1.1.2.1.1
    simp only [Mux.Spec, TableFreeAdd.yi, in1, in2, circuit_norm, evVW] at hy
    rw [if_neg (by rw [hq0]; exact zero_ne_one)] at hy
    have hS := hv1.2.2.2; rw [evYB0, evVW] at hS
    exact hS.trans (congrArg (fun v : Emu K => (v[0]'(by decide)).val) hy.symm)
  · have hB := hv2.2.2.1; rw [evYB0] at hB; exact hB
  · intro hq0
    have hy := hy2 h2.1.2.1.1
    simp only [Mux.Spec, TableFreeAdd.yi, in1, in2, circuit_norm, evVW] at hy
    rw [if_neg (by rw [hq0]; exact zero_ne_one)] at hy
    have hS := hv2.2.2.2; rw [evYB0, evVW] at hS
    exact hS.trans (congrArg (fun v : Emu K => (v[0]'(by decide)).val) hy.symm)
lemma completeness : Completeness K main A := by
  intro n e i hh z he h;subst z
  simp only [main,TableFreeAdd.ea,TableFreeAdd.es,mxwa,mxws,sqa,sqs,
    TableFreeAdd.ca,TableFreeAdd.cs,mha,mhs,TableFreeAdd.da,TableFreeAdd.ds,
    TableFreeAdd.va,TableFreeAdd.vs,TableFreeAdd.vp,TableFreeAdd.vb,TableFreeAdd.xa,TableFreeAdd.xs,
    eIn1,eIn2,edIn,emh,emOut,TableFreeAdd.ee,TableFreeAdd.ect,TableFreeAdd.ep,TableFreeAdd.ec,
    TableFreeAdd.ex,TableFreeAdd.ey,TableFreeAdd.el,circuit_norm] at hh ⊢
  simp only [circuit_norm] at h
  obtain ⟨ht,hd,hd2,hc1,hm1,hv1,hx1,hy1,hl1,hm2,hv2,_⟩:=hh
  have h1 := h.1
  have h2 := h.2.1
  have heq := h.2.2
  have hc2 := cancel_complement (ProvableStruct.eval e.toEnvironment i) h ht hc1
  have ht2 : EqFe.Spec (TableFreeAdd.ei (in2 (ProvableStruct.eval e.toEnvironment i))) (Expression.eval e.toEnvironment (EqFe.circuit.output (TableFreeAdd.ei (in1 i)) n)) := by
    change EqFe.Spec ⟨(ProvableStruct.eval e.toEnvironment i).q2.point.x,(ProvableStruct.eval e.toEnvironment i).p.point.x⟩ _
    rw [heq.1];exact ht
  obtain ⟨_,tb,_,cb1⟩ := TableFreeAdd.facts (in1 _) h1 ht hc1
  obtain ⟨_,_,_,cb2⟩ := TableFreeAdd.facts (in2 _) h2 ht2 hc2
  refine ⟨tb,tb,tb,?_,cb1,h1.1.2.1.1,cb1,
    tb,tb,?_,cb2,h2.1.2.1.1,cb2⟩
  · exact (TableFreeAdd.honest (in1 _) h1 ht hc1 (fun tb' => by
      have hmh := hm1 tb'
      have hd' := hd tb'
      change _ = if _ = 1 then vadd _ _ else vsub _ _ at hd'
      rw [hmh]
      exact TableFreeAdd.modeHalf_eq (in1 _) hd' hd2) _ hv1.2).2.2.1
  · exact (TableFreeAdd.honest (in2 _) h2 ht2 hc2 (fun tb' => by
      have hmh := hm2 tb'
      have hd' := hd tb'
      change _ = if _ = 1 then vadd (ProvableStruct.eval e.toEnvironment i).p.y (ProvableStruct.eval e.toEnvironment i).p.y else vsub (ProvableStruct.eval e.toEnvironment i).q1.x (ProvableStruct.eval e.toEnvironment i).p.x at hd'
      rw [← heq.2.2] at hd'
      rw [hmh]
      exact TableFreeAdd.modeHalf_eq (in2 _) hd' hd2) _ hv2.2).2.2.1
noncomputable def circuit : FormalCircuit K Inputs Out where
  main; elaborated; Assumptions := A; Spec := S; soundness; completeness
  requirementsChannelsLawful := by
    intro i n;refine ⟨?_,?_,?_⟩
    · simp only [main,TableFreeAdd.en,mxwn,sqn,TableFreeAdd.cn,mhn,TableFreeAdd.dn,TableFreeAdd.vn,TableFreeAdd.xn,circuit_norm,seval]
    · intro ch hc;simp only [main,TableFreeAdd.en,mxwn,sqn,TableFreeAdd.cn,mhn,TableFreeAdd.dn,TableFreeAdd.vn,TableFreeAdd.xn,circuit_norm,seval] at hc
    · intro e h;simp only [main,TableFreeAdd.en,mxwn,sqn,TableFreeAdd.cn,mhn,TableFreeAdd.dn,TableFreeAdd.vn,TableFreeAdd.xn,circuit_norm,seval]
end Solution.Secp256k1ScalarMul.TableFreePairAdd
end
