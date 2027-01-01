import Solution.BabyJubJubScalarMulFixedBaseGF2.OneProductRows
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.OneProduct
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsNaf GF2RnsKara GF2RnsVec

def lookupShape {w : ℕ} (C : ℕ) (v : Wire) (rs : List (Word w)) : Prop :=
  ∃ a b u tail, rs = a :: b :: Joint.exposedLut w C u v :: tail

theorem mixed_shape_sound (e : Environment K) {w C : ℕ} (hw : 1 ≤ w)
    (v : Wire) (a b : Word (w+1)) :
    soundJudge e (Joint.mixedRows C v a b) (lookupShape C v) := by
  unfold Joint.mixedRows
  refine soundJudge.bind (Joint.exposedNormalizeFSound e hw a) fun z _ => ?_
  refine soundJudge.bind (Joint.exposedNormalizeFSound e hw b) fun q _ => ?_
  apply soundJudge.pure
  obtain ⟨x,y,tail,ht⟩ := Joint.exposed_partial_exact v z q
  exact ⟨x,y,1+z.2+q.2,tail,ht⟩

theorem mixed_shape_complete (e : ProverEnvironment K) {w C : ℕ} (hw : 1 ≤ w)
    (v : Wire) (a b : Word (w+1)) :
    completeJudge e (Joint.mixedRows C v a b) (lookupShape C v) := by
  unfold Joint.mixedRows
  refine completeJudge.bind (Joint.exposedNormalizeFComplete e hw a) fun z _ => ?_
  refine completeJudge.bind (Joint.exposedNormalizeFComplete e hw b) fun q _ => ?_
  apply completeJudge.pure
  obtain ⟨x,y,tail,ht⟩ := Joint.exposed_partial_exact v z q
  exact ⟨x,y,1+z.2+q.2,tail,ht⟩

theorem combo_shape_sound (e : Environment K) {w c : ℕ} (hw : 1 ≤ w) (hg : Combo.good w c)
    (a b k : Word (w+1)) : soundJudge e (Combo.comboRows c a b k) (lookupShape (Combo.high w c) k[w]) := by
  unfold Combo.comboRows
  refine soundJudge.bind (Combo.aux_sound e hw c k) fun z _ => ?_
  rw [if_pos hg]
  refine soundJudge.bind (mixed_shape_sound e hw k[w] a b) fun rs hrs => ?_
  obtain ⟨x,y,u,tail,rfl⟩ := hrs
  exact soundJudge.pure _ ⟨x,y,u,tail ++ (Combo.coeffRows c k z).tail,rfl⟩

theorem combo_shape_complete (e : ProverEnvironment K) {w c : ℕ} (hw : 1 ≤ w) (hg : Combo.good w c)
    (a b k : Word (w+1)) : completeJudge e (Combo.comboRows c a b k) (lookupShape (Combo.high w c) k[w]) := by
  unfold Combo.comboRows
  refine completeJudge.bind (Combo.aux_complete e hw c k) fun z _ => ?_
  rw [if_pos hg]
  refine completeJudge.bind (mixed_shape_complete e hw k[w] a b) fun rs hrs => ?_
  obtain ⟨x,y,u,tail,rfl⟩ := hrs
  exact completeJudge.pure _ ⟨x,y,u,tail ++ (Combo.coeffRows c k z).tail,rfl⟩

end Solution.BabyJubJubScalarMulFixedBaseGF2.OneProduct
