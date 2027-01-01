import Solution.BabyJubJubScalarMulFixedBaseGF2.FastDecoder
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18Opt

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.MixedDecoder

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.FastDecoder
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18Opt

def group (w : Word 32) (p : Fin 32 → Prop) [DecidablePred p] : Wire :=
  xorWord (Vector.ofFn fun i => if p i then w[i] else 0)

def flags (w : Word 32) : Word 3 :=
  Vector.ofFn fun i => group w (fun j => j.val % 3 = i.val)

def rows (w : Word 32) : Word 11 :=
  Vector.ofFn fun i => group w (fun j => j.val / 3 = i.val)

def decode (b : Word 16) : Circuit K (Word 6144 × Word 11) := do
  let top ← fastDecode (sliceWord b 11 5 (by decide))
  let f := flags top
  let low := sliceWord b 0 11 (by decide)
  let a ← decodeTree f[0] low
  let c ← decodeTree f[1] low
  let u ← fastDecode low
  let d := Vector.ofFn fun i : Fin 2048 => u[i] + a[i] + c[i]
  return (((a ++ c) ++ d).cast (by decide), rows top)

theorem decode_cost (b : Word 16) : CostIs (decode b) ⟨6156, 6156⟩ := by
  unfold decode
  apply costIs_eq (CostIs.bind (fastDecode_cost _) fun _ =>
    CostIs.bind (decodeTree_cost _ _) fun _ =>
    CostIs.bind (decodeTree_cost _ _) fun _ =>
    CostIs.bind (fastDecode_cost _) fun _ => CostIs.pure _) 
  decide

theorem decode_elab (b : Word 16) : ElabSpec (decode b) 6156 := by
  unfold decode
  apply (ElabSpec.bind (fastDecode_elab _) fun _ =>
    ElabSpec.bind (decodeTree_elab _ _) fun _ =>
    ElabSpec.bind (decodeTree_elab _ _) fun _ =>
    ElabSpec.bind (fastDecode_elab _) fun _ => ElabSpec.pure _).eq
  decide

theorem group_affine (w : Word 32) (p : Fin 32 → Prop) [DecidablePred p]
    (hw : GF2Core.AffineW w) : Affine (group w p) := by
  apply xorWord_affine
  intro i hi
  simp only [Vector.getElem_ofFn]
  split_ifs with hp
  · exact hw i hi
  · exact affine_const _

theorem group_reads {k : ℕ} (w : Word 32) (p : Fin 32 → Prop) [DecidablePred p]
    (hw : ReadsW k w) : Reads k (group w p) := by
  apply xorWord_reads
  intro i hi
  simp only [Vector.getElem_ofFn]
  split_ifs with hp
  · exact hw i hi
  · exact Reads.const _ _

theorem flags_affine (w : Word 32) (hw : GF2Core.AffineW w) : GF2Core.AffineW (flags w) := by
  intro i hi
  simp only [flags, Vector.getElem_ofFn]
  exact group_affine _ _ hw

theorem rows_affine (w : Word 32) (hw : GF2Core.AffineW w) : GF2Core.AffineW (rows w) := by
  intro i hi
  simp only [rows, Vector.getElem_ofFn]
  exact group_affine _ _ hw

theorem flags_reads {k : ℕ} (w : Word 32) (hw : ReadsW k w) : ReadsW k (flags w) := by
  intro i hi
  simp only [flags, Vector.getElem_ofFn]
  exact group_reads _ _ hw

theorem rows_reads {k : ℕ} (w : Word 32) (hw : ReadsW k w) : ReadsW k (rows w) := by
  intro i hi
  simp only [rows, Vector.getElem_ofFn]
  exact group_reads _ _ hw

private theorem affine_append {m n : ℕ} {a : Word m} {b : Word n}
    (ha : GF2Core.AffineW a) (hb : GF2Core.AffineW b) : GF2Core.AffineW (a ++ b) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_append_left h]; exact ha i h
  · rw [Vector.getElem_append_right hi (by omega)]; exact hb (i - m) (by omega)

private theorem reads_append {k m n : ℕ} {a : Word m} {b : Word n}
    (ha : ReadsW k a) (hb : ReadsW k b) : ReadsW k (a ++ b) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_append_left h]; exact ha i h
  · rw [Vector.getElem_append_right hi (by omega)]; exact hb (i - m) (by omega)

theorem decode_checked {aff : Prop} (b : Word 16) (hb : aff → GF2Core.AffineW b) :
    Checked aff (decode b) (fun x => GF2Core.AffineW x.1 ∧ GF2Core.AffineW x.2) := by
  unfold decode
  refine Checked.bind (fastDecode_checked _ (fun h => affine_sliceWord (hb h) 11 5 (by decide))) fun top ht => ?_
  refine Checked.bind (decodeTree_checked (flags top)[0] _ (fun h => flags_affine _ (ht h) 0 (by decide))
    (fun h => affine_sliceWord (hb h) 0 11 (by decide))) fun a ha => ?_
  refine Checked.bind (decodeTree_checked (flags top)[1] _ (fun h => flags_affine _ (ht h) 1 (by decide))
    (fun h => affine_sliceWord (hb h) 0 11 (by decide))) fun c hc => ?_
  refine Checked.bind (fastDecode_checked _ (fun h => affine_sliceWord (hb h) 0 11 (by decide))) fun u hu => ?_
  have hd : aff → GF2Core.AffineW (Vector.ofFn fun i : Fin 2048 => u[i] + a[i] + c[i]) := by
    intro h i hi
    simp only [Vector.getElem_ofFn]
    exact affine_add (affine_add (hu h i hi) (ha h i hi)) (hc h i hi)
  refine Checked.pure _ (fun h => ⟨?_, rows_affine top (ht h)⟩)
  intro i hi
  simp only [Vector.getElem_cast]
  exact affine_append (affine_append (ha h) (hc h)) (hd h) i (by omega)

theorem decode_safe {k : ℕ} (b : Word 16) (hb : ReadsW k b) :
    Safe k (decode b) (fun k' x => ReadsW k' x.1 ∧ ReadsW k' x.2) := by
  unfold decode
  refine Safe.bind (fastDecode_safe _ (reads_sliceWord hb 11 5 (by decide))) fun k1 hk1 top ht => ?_
  refine Safe.bind (decodeTree_safe (flags top)[0] _ (flags_reads top ht 0 (by decide))
    (reads_sliceWord (fun i hi => (hb i hi).mono hk1) 0 11 (by decide))) fun k2 hk2 a ha => ?_
  refine Safe.bind (decodeTree_safe (flags top)[1] _ ((flags_reads top ht 1 (by decide)).mono hk2)
    (reads_sliceWord (fun i hi => (hb i hi).mono (le_trans hk1 hk2)) 0 11 (by decide))) fun k3 hk3 c hc => ?_
  refine Safe.bind (fastDecode_safe _ (reads_sliceWord (fun i hi => (hb i hi).mono (le_trans hk1 (le_trans hk2 hk3))) 0 11 (by decide))) fun k4 hk4 u hu => ?_
  refine Safe.pure _ (fun k5 hk5 => ⟨?_, rows_reads top (fun i hi => (ht i hi).mono (le_trans hk2 (le_trans hk3 (le_trans hk4 hk5))))⟩)
  intro i hi
  simp only [Vector.getElem_cast]
  apply reads_append (reads_append (fun i hi => (ha i hi).mono (le_trans hk3 (le_trans hk4 hk5)))
    (fun i hi => (hc i hi).mono (le_trans hk4 hk5))) _ i (by omega)
  intro j hj
  simp only [Vector.getElem_ofFn]
  exact Reads.add (Reads.add ((hu j hj).mono hk5) ((ha j hj).mono (le_trans hk3 (le_trans hk4 hk5))))
    ((hc j hj).mono (le_trans hk4 hk5))

open scoped BigOperators

theorem group_eval (env : Environment K) (w : Word 32) (p : Fin 32 → Prop) [DecidablePred p]
    (j : Fin 32) (hw : ∀ i : Fin 32, w[i].eval env = if i = j then 1 else 0) :
    (group w p).eval env = if p j then 1 else 0 := by
  unfold group
  rw [xorWord_eval]
  have h : (∑ i : Fin 32, (if p i then w[i] else 0).eval env) =
      ∑ i : Fin 32, (if i = j then (if p j then 1 else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hij : i = j
    · subst i
      have hh := hw j
      simp at hh
      split_ifs <;> simp_all [Expression.eval]
    · have hh := hw i
      simp [hij] at hh
      split_ifs <;> simp [Expression.eval, hh]
  simpa using h

theorem flags_eval (env : Environment K) (w : Word 32) (j : Fin 32)
    (hw : ∀ i : Fin 32, w[i].eval env = if i = j then 1 else 0) :
    ∀ i (hi : i < 3), (flags w)[i].eval env = if i = j.val % 3 then 1 else 0 := by
  intro i hi
  simp only [flags, Vector.getElem_ofFn]
  rw [group_eval env w _ j hw]
  by_cases h : i = j.val % 3 <;> simp_all [eq_comm]

theorem rows_eval (env : Environment K) (w : Word 32) (j : Fin 32)
    (hw : ∀ i : Fin 32, w[i].eval env = if i = j then 1 else 0) :
    ∀ i (hi : i < 11), (rows w)[i].eval env = if i = j.val / 3 then 1 else 0 := by
  intro i hi
  simp only [rows, Vector.getElem_ofFn]
  rw [group_eval env w _ j hw]
  by_cases h : i = j.val / 3 <;> simp_all [eq_comm]

private theorem parity_eval (env : Environment K) (top : Word 32) (a c u : Word 2048)
    (j : Fin 32) (lo : ℕ)
    (ht : ∀ i : Fin 32, top[i].eval env = if i = j then 1 else 0)
    (ha : ∀ i (hi : i < 2048), a[i].eval env = if i = lo then (flags top)[0].eval env else 0)
    (hc : ∀ i (hi : i < 2048), c[i].eval env = if i = lo then (flags top)[1].eval env else 0)
    (hu : ∀ i (hi : i < 2048), u[i].eval env = if i = lo then 1 else 0) :
    ∀ i (hi : i < 2048), (Vector.ofFn fun j : Fin 2048 => u[j] + a[j] + c[j])[i].eval env =
      if i = lo then (flags top)[2].eval env else 0 := by
  intro i hi
  simp only [Vector.getElem_ofFn, Expression.eval]
  change (u[i].eval env + a[i].eval env + c[i].eval env) = _
  rw [hu i hi, ha i hi, hc i hi]
  have hf := flags_eval env top j ht
  by_cases h : i = lo
  · simp only [h, ↓reduceIte, hf 0 (by decide), hf 1 (by decide), hf 2 (by decide)]
    have hm := Nat.mod_lt j.val (by decide : 0 < 3)
    have h11 : (1 : K) + 1 = 0 := by decide
    interval_cases hmod : j.val % 3 <;> simp [h11]
  · simp [h]

private theorem mixed_eval (env : Environment K) (top : Word 32) (a c d : Word 2048)
    (j : Fin 32) (lo k : ℕ) (hlo : lo < 2048) (hk : k = lo + 2048 * j.val)
    (ht : ∀ i : Fin 32, top[i].eval env = if i = j then 1 else 0)
    (ha : ∀ i (hi : i < 2048), a[i].eval env = if i = lo then (flags top)[0].eval env else 0)
    (hc : ∀ i (hi : i < 2048), c[i].eval env = if i = lo then (flags top)[1].eval env else 0)
    (hd : ∀ i (hi : i < 2048), d[i].eval env = if i = lo then (flags top)[2].eval env else 0) :
    (∀ i (hi : i < 6144), (((a ++ c) ++ d).cast (by decide) : Word 6144)[i].eval env = if i = k % 6144 then 1 else 0) ∧
    (∀ i (hi : i < 11), (rows top)[i].eval env = if i = k / 6144 then 1 else 0) := by
  have hf := flags_eval env top j ht
  have hr := rows_eval env top j ht
  have hmod : k % 6144 = lo + 2048 * (j.val % 3) := by omega
  have hdiv : k / 6144 = j.val / 3 := by omega
  constructor
  · intro i hi
    simp only [Vector.getElem_cast]
    by_cases h0 : i < 2048
    · rw [Vector.getElem_append_left (by omega), Vector.getElem_append_left h0, ha i h0, hf 0 (by decide), hmod]
      split_ifs <;> simp_all <;> omega
    · by_cases h1 : i < 4096
      · rw [Vector.getElem_append_left (by omega), Vector.getElem_append_right (by omega) (by omega), hc (i - 2048) (by omega), hf 1 (by decide), hmod]
        split_ifs <;> simp_all <;> omega
      · rw [Vector.getElem_append_right (by omega) (by omega), hd (i - 4096) (by omega), hf 2 (by decide), hmod]
        have hj := j.isLt
        have hm := Nat.mod_lt j.val (by decide : 0 < 3)
        split_ifs <;> simp_all <;> omega
  · intro i hi
    rw [hr i hi, hdiv]

theorem decode_sound (env : Environment K) (b : Word 16) :
    soundJudge env (decode b) (fun out =>
      (∀ i (hi : i < 6144), out.1[i].eval env = if i = wordVal env b % 6144 then 1 else 0) ∧
      (∀ i (hi : i < 11), out.2[i].eval env = if i = wordVal env b / 6144 then 1 else 0)) := by
  unfold decode
  refine soundJudge.bind (fastDecode_sound env _) fun top ht => ?_
  refine soundJudge.bind (decodeTree_sound env (flags top)[0] _) fun a ha => ?_
  refine soundJudge.bind (decodeTree_sound env (flags top)[1] _) fun c hc => ?_
  refine soundJudge.bind (fastDecode_sound env _) fun u hu => ?_
  let j : Fin 32 := ⟨wordVal env (sliceWord b 11 5 (by decide)), by have := wordVal_lt env (sliceWord b 11 5 (by decide)); omega⟩
  have ht' : ∀ i : Fin 32, top[i].eval env = if i = j then 1 else 0 := by
    intro i
    have h := ht i.val i.isLt
    simpa [j, Fin.ext_iff] using h
  have hlo := wordVal_lt env (sliceWord b 0 11 (by decide))
  have hkbound := wordVal_lt env b
  have htop := wordVal_sliceWord env b 11 5 (by decide)
  have hlow := wordVal_sliceWord env b 0 11 (by decide)
  have hk : wordVal env b = wordVal env (sliceWord b 0 11 (by decide)) + 2048 * j.val := by
    simp only [j, sliceNat] at htop hlow ⊢
    norm_num at htop hlow hkbound ⊢
    omega
  exact soundJudge.pure _ (mixed_eval env top a c _ j _ _ (by simpa using hlo) hk ht' ha hc (parity_eval env top a c u j _ ht' ha hc hu))

theorem decode_complete (env : ProverEnvironment K) (b : Word 16) :
    completeJudge env (decode b) (fun out =>
      (∀ i (hi : i < 6144), out.1[i].eval env.toEnvironment = if i = wordVal env.toEnvironment b % 6144 then 1 else 0) ∧
      (∀ i (hi : i < 11), out.2[i].eval env.toEnvironment = if i = wordVal env.toEnvironment b / 6144 then 1 else 0)) := by
  unfold decode
  refine completeJudge.bind (fastDecode_complete env _) fun top ht => ?_
  refine completeJudge.bind (decodeTree_complete env (flags top)[0] _) fun a ha => ?_
  refine completeJudge.bind (decodeTree_complete env (flags top)[1] _) fun c hc => ?_
  refine completeJudge.bind (fastDecode_complete env _) fun u hu => ?_
  let j : Fin 32 := ⟨wordVal env.toEnvironment (sliceWord b 11 5 (by decide)), by have := wordVal_lt env.toEnvironment (sliceWord b 11 5 (by decide)); omega⟩
  have ht' : ∀ i : Fin 32, top[i].eval env.toEnvironment = if i = j then 1 else 0 := by
    intro i
    have h := ht i.val i.isLt
    simpa [j, Fin.ext_iff] using h
  have hlo := wordVal_lt env.toEnvironment (sliceWord b 0 11 (by decide))
  have hkbound := wordVal_lt env.toEnvironment b
  have htop := wordVal_sliceWord env.toEnvironment b 11 5 (by decide)
  have hlow := wordVal_sliceWord env.toEnvironment b 0 11 (by decide)
  have hk : wordVal env.toEnvironment b = wordVal env.toEnvironment (sliceWord b 0 11 (by decide)) + 2048 * j.val := by
    simp only [j, sliceNat] at htop hlow ⊢
    norm_num at htop hlow hkbound ⊢
    omega
  exact completeJudge.pure _ (mixed_eval env.toEnvironment top a c _ j _ _ (by simpa using hlo) hk ht' ha hc (parity_eval env.toEnvironment top a c u j _ ht' ha hc hu))


end Solution.BabyJubJubScalarMulFixedBaseGF2.MixedDecoder
