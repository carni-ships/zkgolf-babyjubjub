import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec

/-!
An ordinate v and its opposite q-v have complementary encodings when the
same constant B is added to each. For each d-bit residue modulo m, choose
2B + q = 2^d - 1 (mod m). All sign changes then use affine GF(2) expressions.
-/
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.SignedResidues

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec

def B : ℕ :=
  8167852362783628607015694347264766408218093554052078934765284582917755092891195292497511606191768481791005359151065841305589618138588853832171138628714495

def Represents (env : Environment K) (v : RnsVal) (y : ℤ) :=
  RnsRepresents env v (y + B)

private def compatible (d m : ℕ) : Prop :=
  ((2^d : ℕ) : ℤ) - 1 ≡ (q : ℤ) + B + B [ZMOD (m : ℤ)]

private theorem compatible_pow :
    compatible pow2W (modVal .pow2 pow2W) := by
  unfold compatible
  decide

private theorem compatible_pair : ∀ w ∈ pairWs,
    compatible w (modVal .mers w) ∧ compatible (w+1) (modVal .ferm w) := by
  unfold compatible
  decide

private theorem compatible_ferm : ∀ w ∈ fermWs,
    compatible (w+1) (modVal .ferm w) := by
  unfold compatible
  decide

private def toggle {d : ℕ} (s : Wire) (x : Word d) : Word d :=
  x.map fun a => (1 : Wire) + s + a

private theorem toggle_affine {d : ℕ} {s : Wire} {x : Word d}
    (hs : Affine s) (hx : GF2Core.AffineW x) : GF2Core.AffineW (toggle s x) := by
  intro i hi
  simp only [toggle, Vector.getElem_map]
  exact affine_add (affine_add (affine_const 1) hs) (hx i hi)

private theorem toggle_reads {k d : ℕ} {s : Wire} {x : Word d}
    (hs : Reads k s) (hx : ReadsW k x) : ReadsW k (toggle s x) := by
  intro i hi
  simp only [toggle, Vector.getElem_map]
  exact ((Reads.const k 1).add hs).add (hx i hi)

private theorem toggle_value {d m : ℕ} (env : Environment K) (s : Wire)
    (x : Word d) (y : ℕ) (hy : y < q) (hne : y ≠ 0)
    (hc : compatible d m)
    (hx : (wordVal env x : ℤ) ≡ (y : ℤ) + B [ZMOD (m : ℤ)]) :
    (wordVal env (toggle s x) : ℤ) ≡
      (if s.eval env = 1 then (y : ℤ) else (((q-y)%q : ℕ) : ℤ)) + B [ZMOD (m : ℤ)] := by
  rcases f2_cases (s.eval env) with hs | hs
  · have heq : wordVal env (toggle s x) = wordVal env (notWord x) := by
      apply wordVal_ext
      intro i hi
      simp [toggle, notWord, Expression.eval, hs]
    rw [if_neg (by simp [hs]), heq, Nat.mod_eq_of_lt (show q-y < q by omega)]
    have hn := wordVal_notWord env x
    unfold compatible at hc
    have h := hc.sub hx
    rw [show ((2^d : ℕ) : ℤ) - 1 - (wordVal env x : ℤ) = (wordVal env (notWord x) : ℤ) by omega,
        show (q : ℤ) + B + B - ((y : ℤ) + B) = ((q-y : ℕ) : ℤ) + B by omega] at h
    exact h
  · have heq : wordVal env (toggle s x) = wordVal env x := by
      apply wordVal_ext
      intro i hi
      simp [toggle, Expression.eval, hs, f2_add_self]
    rw [if_pos hs, heq]
    exact hx

private def signPairs (s : Wire) : {ws : List ℕ} → PairVec ws → PairVec ws
  | [], .nil => .nil
  | _ :: _, .cons x y zs => .cons (toggle s x) (toggle s y) (signPairs s zs)

private def signFerms (s : Wire) : {ws : List ℕ} → FermVec ws → FermVec ws
  | [], .nil => .nil
  | _ :: _, .cons y zs => .cons (toggle s y) (signFerms s zs)

def applySign (s : Wire) (v : RnsVal) : RnsVal :=
  ⟨toggle s v.p2, signPairs s v.pairs, signFerms s v.ferms⟩

private theorem pairs_affine {s : Wire} (hs : Affine s) :
    ∀ {ws : List ℕ} {v : PairVec ws}, PairAffine v → PairAffine (signPairs s v)
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _ _, h =>
    ⟨toggle_affine hs h.1, toggle_affine hs h.2.1, pairs_affine hs h.2.2⟩

private theorem ferms_affine {s : Wire} (hs : Affine s) :
    ∀ {ws : List ℕ} {v : FermVec ws}, FermAffine v → FermAffine (signFerms s v)
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, h => ⟨toggle_affine hs h.1, ferms_affine hs h.2⟩

theorem applySign_affine {s : Wire} {v : RnsVal} (hs : Affine s) (hv : RnsAffine v) :
    RnsAffine (applySign s v) :=
  ⟨toggle_affine hs hv.1, pairs_affine hs hv.2.1, ferms_affine hs hv.2.2⟩

private theorem pairs_reads {k : ℕ} {s : Wire} (hs : Reads k s) :
    ∀ {ws : List ℕ} {v : PairVec ws}, PairReads k v → PairReads k (signPairs s v)
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _ _, h =>
    ⟨toggle_reads hs h.1, toggle_reads hs h.2.1, pairs_reads hs h.2.2⟩

private theorem ferms_reads {k : ℕ} {s : Wire} (hs : Reads k s) :
    ∀ {ws : List ℕ} {v : FermVec ws}, FermReads k v → FermReads k (signFerms s v)
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, h => ⟨toggle_reads hs h.1, ferms_reads hs h.2⟩

theorem applySign_reads {k : ℕ} {s : Wire} {v : RnsVal} (hs : Reads k s) (hv : RnsReads k v) :
    RnsReads k (applySign s v) :=
  ⟨toggle_reads hs hv.1, pairs_reads hs hv.2.1, ferms_reads hs hv.2.2⟩

private theorem pairs_value (env : Environment K) (s : Wire) (y : ℕ) (hy : y < q) (hne : y ≠ 0) :
    ∀ {ws : List ℕ} {v : PairVec ws}, (∀ w ∈ ws, w ∈ pairWs) →
    PairRepresents env v ((y : ℤ) + B) →
    PairRepresents env (signPairs s v)
      ((if s.eval env = 1 then (y : ℤ) else (((q-y)%q : ℕ) : ℤ)) + B)
  | [], .nil, _, _ => trivial
  | w :: _, .cons x z _, hw, h =>
    have hc := compatible_pair w (hw _ (List.mem_cons_self ..))
    ⟨toggle_value env s x y hy hne hc.1 h.1, toggle_value env s z y hy hne hc.2 h.2.1,
     pairs_value env s y hy hne (fun t ht => hw t (List.mem_cons_of_mem _ ht)) h.2.2⟩

private theorem ferms_value (env : Environment K) (s : Wire) (y : ℕ) (hy : y < q) (hne : y ≠ 0) :
    ∀ {ws : List ℕ} {v : FermVec ws}, (∀ w ∈ ws, w ∈ fermWs) →
    FermRepresents env v ((y : ℤ) + B) →
    FermRepresents env (signFerms s v)
      ((if s.eval env = 1 then (y : ℤ) else (((q-y)%q : ℕ) : ℤ)) + B)
  | [], .nil, _, _ => trivial
  | w :: _, .cons z _, hw, h =>
    ⟨toggle_value env s z y hy hne (compatible_ferm w (hw _ (List.mem_cons_self ..))) h.1,
     ferms_value env s y hy hne (fun t ht => hw t (List.mem_cons_of_mem _ ht)) h.2⟩

theorem applySign_value (env : Environment K) (s : Wire) (v : RnsVal)
    (y : ℕ) (hy : y < q) (hne : y ≠ 0)
    (hv : RnsRepresents env v ((y + B : ℕ) : ℤ)) :
    Represents env (applySign s v)
      (if s.eval env = 1 then (y : ℤ) else (((q-y)%q : ℕ) : ℤ)) := by
  rw [Nat.cast_add] at hv
  exact ⟨toggle_value env s v.p2 y hy hne compatible_pow hv.1,
    pairs_value env s y hy hne (fun _ h => h) hv.2.1,
    ferms_value env s y hy hne (fun _ h => h) hv.2.2⟩

end Solution.BabyJubJubScalarMulFixedBaseGF2.SignedResidues
