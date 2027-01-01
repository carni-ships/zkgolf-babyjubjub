import Solution.BabyJubJubScalarMulBLS12381.OddAxisArrays
namespace Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid.OddSelect.Unsigned
open Specs.BLS12381Fr Specs.BabyJubJub Challenge.CostR1CS Challenge.WitgenIR
open Baseline Crt4Core Crt4MontComplete Crt16X3 Folding JumboMont MontCurve MontComplete GroupLaw Short
open Short.MuxCore Short.Mux12 Short.BatchMux ProjectedGrid.Grouped Folding.GreedyDigit Short.OddAxisCircuit
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

def runLoop (xs : List FourWire) (carry : Baseline.Wire) (g : Vector SevenRead 8)
    (cache : Vec 70) (acc : DState) : Circuit Host (DState × Baseline.Wire) := do
  let r ← run xs carry
  if hd : r.1.length = 62 then
    let out ← oddLoop (oddPick g cache (outKey r.1 hd) (outNeg r.1 hd)) acc
    return (out,r.2)
  else
    let out ← oddLoop (oddPick g cache (fun _ _ => constWire 0) (fun _ => constWire 0)) acc
    return (out,r.2)

instance runLoopCost (xs : List FourWire) (carry : Baseline.Wire) (g : Vector SevenRead 8)
    (cache : Vec 70) (acc : DState) :
    Cost.HasCost (runLoop xs carry g cache acc)
      ⟨xs.length*11+75357,xs.length*11+75492⟩ := by
  unfold runLoop
  have loopcost (k : ℕ → Vec 8) (n : ℕ → Baseline.Wire) :
      Cost.HasCost (oddLoop (oddPick g cache k n) acc) ⟨75357,75492⟩ := by
    simpa using (oddLoop_cost (oddPick g cache k n) 94 acc)
  letI (k : ℕ → Vec 8) (n : ℕ → Baseline.Wire) := loopcost k n
  letI (r : List DigitOut × Baseline.Wire) : Cost.HasCost
      (if hd : r.1.length = 62 then do
        let out ← oddLoop (oddPick g cache (outKey r.1 hd) (outNeg r.1 hd)) acc
        pure (out,r.2)
       else do
        let out ← oddLoop (oddPick g cache (fun _ _ => constWire 0) (fun _ => constWire 0)) acc
        pure (out,r.2)) ⟨75357,75492⟩ := by
    split <;> infer_instance
  infer_instance

theorem runLoop_sound (env : Environment Host) (xs : List (FourWire × FourBool))
    (carry : Baseline.Wire) (C : Bool) (g : Vector SevenRead 8) (cache : Vec 70)
    (P Q T : Point) (zs ds as_ : ℕ → Point) (ann : TagAnn) (acc : DState)
    (hx : xs.length = 62) (hin : InputsAt env xs) (hcarry : carry.eval env = bh C)
    (hz : ∀ j, j < 62 → OnCurve (zs (j+1))) (hd : ∀ j, j < 62 → OnCurve (ds j))
    (hs : ∀ (he : (expected xs C).length = 62) j, j < 62 →
      Tagged (ds j) (selectedPoint P Q T (outIndex (expected xs C) he j) (outSign (expected xs C) he j)))
    (hzt : ∀ j, j < 62 → zs j = add (smul 4 (zs (j+1))) (ds j))
    (hat : ∀ (he : (expected xs C).length = 62) j, j < 62 →
      as_ j = add (smul 4 (as_ (j+1))) (selectedPoint P Q T (outIndex (expected xs C) he j) (outSign (expected xs C) he j)))
    (hc : Cached env (xtable (recodeOddGrid g)) (ytable (recodeOddGrid g)) cache)
    (hg : OddSevenProp (SevenReadValid env) g P Q T)
    (ha : Tagged (zs 62) (as_ 62)) (hacc : GreedyLoopValid env acc (as_ 62)) :
    soundJudge env (runLoop (xs.map Prod.fst) carry g cache acc) (fun r =>
      Tagged (zs 0) (as_ 0) ∧ GreedyLoopValid env r.1 (as_ 0) ∧ r.2.eval env = bh (finalCarry xs C)) := by
  unfold runLoop
  apply soundJudge.bind (run_sound env xs carry C hin hcarry)
  intro r hr
  obtain ⟨hrlen,he,hkeys,hneg,hfinal⟩ := run_arrays_total env xs C r.1 r.2 hx hr
  simp only [dif_pos hrlen]
  apply soundJudge.bind (pickedLoop_sound env g cache (outKey r.1 hrlen) (outNeg r.1 hrlen)
    (outIndex (expected xs C) he) (outSign (expected xs C) he) P Q T zs ds as_ ann
    hz hd (hs he) hzt (hat he) hkeys hneg hc hg acc ha hacc)
  intro out hout
  exact soundJudge.pure _ ⟨hout.1,hout.2,hfinal⟩

theorem runLoop_complete (env : ProverEnvironment Host) (xs : List (FourWire × FourBool))
    (carry : Baseline.Wire) (C : Bool) (g : Vector SevenRead 8) (cache : Vec 70)
    (P Q T : Point) (zs ds as_ : ℕ → Point) (ann : TagAnn) (acc : DState)
    (hx : xs.length = 62) (hin : InputsAt env.toEnvironment xs) (hcarry : carry.eval env.toEnvironment = bh C)
    (hz : ∀ j, j < 62 → OnCurve (zs (j+1))) (hd : ∀ j, j < 62 → OnCurve (ds j))
    (hs : ∀ (he : (expected xs C).length = 62) j, j < 62 →
      Tagged (ds j) (selectedPoint P Q T (outIndex (expected xs C) he j) (outSign (expected xs C) he j)))
    (hzt : ∀ j, j < 62 → zs j = add (smul 4 (zs (j+1))) (ds j))
    (hat : ∀ (he : (expected xs C).length = 62) j, j < 62 →
      as_ j = add (smul 4 (as_ (j+1))) (selectedPoint P Q T (outIndex (expected xs C) he j) (outSign (expected xs C) he j)))
    (hc : Cached env.toEnvironment (xtable (recodeOddGrid g)) (ytable (recodeOddGrid g)) cache)
    (hg : OddSevenProp (SevenReadHonest env.toEnvironment) g P Q T)
    (ha : Tagged (zs 62) (as_ 62)) (hacc : GreedyCanonical env.toEnvironment acc (as_ 62)) :
    completeJudge env (runLoop (xs.map Prod.fst) carry g cache acc) (fun r =>
      Tagged (zs 0) (as_ 0) ∧ GreedyCanonical env.toEnvironment r.1 (as_ 0) ∧ r.2.eval env.toEnvironment = bh (finalCarry xs C)) := by
  unfold runLoop
  apply completeJudge.bind (run_complete env xs carry C hin hcarry)
  intro r hr
  obtain ⟨hrlen,he,hkeys,hneg,hfinal⟩ := run_arrays_total env.toEnvironment xs C r.1 r.2 hx hr
  simp only [dif_pos hrlen]
  apply completeJudge.bind (pickedLoop_complete env g cache (outKey r.1 hrlen) (outNeg r.1 hrlen)
    (outIndex (expected xs C) he) (outSign (expected xs C) he) P Q T zs ds as_ ann
    hz hd (hs he) hzt (hat he) hkeys hneg hc hg acc ha hacc)
  intro out hout
  exact completeJudge.pure _ ⟨hout.1,hout.2,hfinal⟩

end Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid.OddSelect.Unsigned
