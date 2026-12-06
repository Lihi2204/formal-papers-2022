module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Mandel, Alexander Ushakov, "The
   Diophantine problem for systems of algebraic equations with exponents", arXiv:2210.00086,
   https://arxiv.org/abs/2210.00086, DOI: https://doi.org/10.1016/j.jalgebra.2023.08.025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00086.EvalPolyTime

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Solution Verification: Lemma 3.1 (`arXiv:2210.00086`, §3)

This module completes the proof of **Lemma 3.1 (`le:check-sol`)** of Mandel–Ushakov
(`arXiv:2210.00086v2`, `main.tex:515–548`) under standard Lean axioms alone (`propext`,
`Classical.choice`, `Quot.sound`), with zero megatheorems:

1. **Bit-size vs. binary encoding length (`uniformSize_le_length_encodeRawExpSystem`)**:
   proves `uniformSize E ≤ (encodeRawExpSystem inp).length` whenever `inp.Encodes E`.
2. **Division-free denominator clearing (`rawTermCoeff`)**: computes the integer coefficients of
   `clearLhsPoly E i j` and `-clearRhsPoly E i` directly from `inp.toIntList` in polynomial time.
3. **Lacunary gap compression (`compExp`, `aeval_sum_compExp_eq_zero_iff`)**: compresses gaps
   exceeding `W = d + 16 d^3 (6 L + 6)` down to `W` while preserving root evaluation at
   nontorsion algebraic bases via `absLogHeight₁_ge_div_natDegree_cube` and
   `Polynomial.aeval_add_X_pow_mul_eq_zero_iff_of_absLogHeight₁`.
4. **Polynomial-time solution verifier (`checkExpSystemSol`, `checkExpSystemSol_eq_true_iff`)**:
   decides whether `z : Fin k → ℤ` solves `E : ExpSystem s k` in time polynomial in
   `(encodeRawExpSystem inp).length + (encodeBinaryIntList (List.ofFn z)).length`.
-/

public section

namespace Papers.arxiv_2210_00086

open Computability NumberField Polynomial PaperLib PaperLib.Polynomial

section VerifierCombinators
local notation "CPT" => ComputableInPolyTime
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : CPT (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : CPT (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : CPT ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma peq {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma ple {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma plen {f : α → List Bool} (hf : CPT ea id f) :
    CPT ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))
private lemma pbint_eq {f g : α → ℤ} (hf : CPT ea encodeBinaryInt f)
    (hg : CPT ea encodeBinaryInt g) : CPT ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_eq
private lemma pbint_lt {f g : α → ℤ} (hf : CPT ea encodeBinaryInt f)
    (hg : CPT ea encodeBinaryInt g) : CPT ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_lt
private lemma pbint_sub {f g : α → ℤ} (hf : CPT ea encodeBinaryInt f)
    (hg : CPT ea encodeBinaryInt g) : CPT ea encodeBinaryInt (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_sub
private lemma pbint_mul {f g : α → ℤ} (hf : CPT ea encodeBinaryInt f)
    (hg : CPT ea encodeBinaryInt g) : CPT ea encodeBinaryInt (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_mul
private lemma pbint_neg {f : α → ℤ} (hf : CPT ea encodeBinaryInt f) :
    CPT ea encodeBinaryInt (fun x ↦ -f x) := hf.comp computableInPolyTime_binaryInt_neg
private lemma pbintL_len {f : α → List ℤ} (hf : CPT ea encodeBinaryIntList f) :
    CPT ea unaryUnit (fun x ↦ (f x).length) := hf.comp computableInPolyTime_binaryIntList_length
private lemma pbintL_getD {f : α → List ℤ} {g : α → ℕ} (hf : CPT ea encodeBinaryIntList f)
    (hg : CPT ea unaryUnit g) : CPT ea encodeBinaryInt (fun x ↦ (f x).getD (g x) 0) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryIntList_getD
private lemma pbnat_eq {f g : α → ℕ} (hf : CPT ea encodeBinaryNat f)
    (hg : CPT ea encodeBinaryNat g) : CPT ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_eq
private lemma pbnat_lt {f g : α → ℕ} (hf : CPT ea encodeBinaryNat f)
    (hg : CPT ea encodeBinaryNat g) : CPT ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_lt
private lemma pbnat_sub {f g : α → ℕ} (hf : CPT ea encodeBinaryNat f)
    (hg : CPT ea encodeBinaryNat g) : CPT ea encodeBinaryNat (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_sub
private lemma pbnat_min {f g : α → ℕ} (hf : CPT ea encodeBinaryNat f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x ↦ min (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_min_unary
private lemma pbnat_mod {f g : α → ℕ} (hf : CPT ea encodeBinaryNat f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x ↦ if g x = 0 then 0 else f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_mod_unary_pos
private lemma pbnatL_len {f : α → List ℕ} (hf : CPT ea encodeBinaryNatList f) :
    CPT ea unaryUnit (fun x ↦ (f x).length) := hf.comp computableInPolyTime_binaryNatList_length
private lemma pbnatL_getD {f : α → List ℕ} {g : α → ℕ} (hf : CPT ea encodeBinaryNatList f)
    (hg : CPT ea unaryUnit g) : CPT ea encodeBinaryNat (fun x ↦ (f x).getD (g x) 0) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNatList_getD
private lemma to_raw {f : α → β} (hf : CPT ea eb f) :
    CPT ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x)) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
end VerifierCombinators

/-! ### Section 1: Encoding Bit-Length Envelope and List Reductions -/

private def encBitCost (zs : List ℤ) : ℕ :=
  (zs.map fun z ↦ 2 * (encodeBinaryInt z).length + 2).sum

private lemma encBitCost_eq_length (zs : List ℤ) :
    encBitCost zs = (encodeBinaryIntList zs).length := by
  rw [encodeBinaryIntList_def, length_encodeFramedBoolLists, List.map_map, List.length_map,
    encBitCost]
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply] at ih ⊢; omega

private lemma encBitCost_append (a b : List ℤ) :
    encBitCost (a ++ b) = encBitCost a + encBitCost b := by
  simp [encBitCost, List.map_append, List.sum_append]

private lemma encBitCost_cons_ge (z : ℤ) (zs : List ℤ) :
    encBitCost zs ≤ encBitCost (z :: zs) := by
  simp only [encBitCost, List.map_cons, List.sum_cons]; omega

private lemma logb_natAbs_add_two_le (z : ℤ) :
    Real.logb 2 ((z.natAbs : ℝ) + 2) ≤ ((2 * (encodeBinaryInt z).length + 2 : ℕ) : ℝ) := by
  set n := (encodeBinaryInt z).length
  have hn : n = (encodeBinaryInt z).length := rfl
  have hlt : z.natAbs < 2 ^ n :=
    (lt_two_pow_length_encodeBinaryNat z.natAbs).trans_le
      (Nat.pow_le_pow_right (by decide) (by rw [hn, length_encodeBinaryInt]; omega))
  have hpow : z.natAbs + 2 ≤ 2 ^ (2 * n + 2) := by
    have h1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by have := Nat.one_le_two_pow (n := n); omega
    have h2 : 2 ^ (n + 1) ≤ 2 ^ (2 * n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpowR : (z.natAbs : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * n + 2 : ℕ) := by exact_mod_cast hpow
  calc Real.logb 2 ((z.natAbs : ℝ) + 2)
      ≤ Real.logb 2 ((2 : ℝ) ^ (2 * n + 2 : ℕ)) :=
        (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr hpowR
    _ = ((2 * n + 2 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

private lemma ratBitSize_le_encBitCost (r : ℚ) :
    ratBitSize r ≤ (encBitCost [r.num, (r.den : ℤ)] : ℝ) := by
  rw [ratBitSize_def]
  have h1 : Real.logb 2 ((r.num.natAbs : ℝ) + 1) ≤
      ((2 * (encodeBinaryInt r.num).length + 2 : ℕ) : ℝ) :=
    ((Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr (by linarith)).trans
      (logb_natAbs_add_two_le r.num)
  have h2 : Real.logb 2 ((r.den : ℝ) + 1) ≤
      ((2 * (encodeBinaryInt (r.den : ℤ)).length + 2 : ℕ) : ℝ) := by
    have hd : (((r.den : ℤ).natAbs : ℝ) + 2) = (r.den : ℝ) + 2 := by simp
    exact ((Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr
      (by linarith)).trans (hd ▸ logb_natAbs_add_two_le (r.den : ℤ))
  simp only [encBitCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  push_cast at h1 h2 ⊢; linarith

private lemma sum_finRange_le_encBitCost_flatMap {n : ℕ} (g : Fin n → List ℤ) (w : Fin n → ℝ)
    (hw : ∀ i : Fin n, w i ≤ (encBitCost (g i) : ℝ)) :
    (∑ i : Fin n, w i) ≤ (encBitCost ((List.finRange n).flatMap g) : ℝ) := by
  have hmap : ∀ l : List (Fin n), (l.map w).sum ≤ (encBitCost (l.flatMap g) : ℝ) := fun l ↦ by
    induction l with
    | nil => simp [encBitCost]
    | cons a l ih =>
      simp only [List.map_cons, List.flatMap_cons, List.sum_cons, encBitCost_append, Nat.cast_add]
      linarith [hw a]
  simpa [Fin.sum_univ_def] using hmap (List.finRange n)

/-- Every validly encoded exponential system `inp.Encodes E` satisfies
`uniformSize E ≤ (encodeRawExpSystem inp).length`. -/
theorem uniformSize_le_length_encodeRawExpSystem {s k : ℕ} {E : ExpSystem s k}
    {inp : RawExpSystemInput} (henc : inp.Encodes E) :
    uniformSize E ≤ ((encodeRawExpSystem inp).length : ℝ) := by
  rcases henc with ⟨hs, hk, hbase, hlhs, hrhs⟩
  subst hs; subst hk
  rw [encodeRawExpSystem_def, ← encBitCost_eq_length]
  have hbase_le : (∑ i : Fin inp.numEqs, basePolyBitSize (E.base i)) ≤
      (encBitCost (inp.basePolyCoeffs.flatMap fun cs ↦ (cs.length : ℤ) :: cs) : ℝ) := by
    rw [hbase, List.flatMap_map]
    refine sum_finRange_le_encBitCost_flatMap _ _ fun i ↦ ?_
    rw [basePolyBitSize_def]
    set P := TauCeti.primitiveMinpoly (E.base i)
    have hsum : ∀ m : ℕ,
        (∑ j ∈ Finset.range m, Real.logb 2 (((P.coeff j).natAbs : ℝ) + 2)) ≤
          (encBitCost ((List.range m).map P.coeff) : ℝ) := fun m ↦ by
      induction m with
      | zero => simp [encBitCost]
      | succ m ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_cons, List.map_nil,
          encBitCost_append, Nat.cast_add]
        have hm := logb_natAbs_add_two_le (P.coeff m)
        have hc1 : (encBitCost [P.coeff m] : ℝ) =
            ((2 * (encodeBinaryInt (P.coeff m)).length + 2 : ℕ) : ℝ) := by simp [encBitCost]
        linarith
    exact (hsum (P.natDegree + 1)).trans (by exact_mod_cast encBitCost_cons_ge _ _)
  have hvec_le : ∀ {d : ℕ} (q : Fin d → ℚ),
      (∑ h : Fin d, ratBitSize (q h)) ≤
        (encBitCost ((((List.finRange d).map fun h ↦ ((q h).num, ((q h).den : ℤ))).length : ℤ) ::
          ((List.finRange d).map fun h ↦ ((q h).num, ((q h).den : ℤ))).flatMap
            fun p ↦ [p.1, p.2]) : ℝ) := fun {d} q ↦ by
    rw [List.flatMap_map]
    exact (sum_finRange_le_encBitCost_flatMap
      (fun h : Fin d ↦ [(q h).num, ((q h).den : ℤ)]) (fun h ↦ ratBitSize (q h))
      fun h ↦ ratBitSize_le_encBitCost (q h)).trans (by exact_mod_cast encBitCost_cons_ge _ _)
  have hlhs_le : (∑ i : Fin inp.numEqs, ∑ j : Fin inp.numVars,
      ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.lhsCoord i j h)) ≤
      (encBitCost (inp.lhsCoords.flatMap fun row ↦
        (row.length : ℤ) :: row.flatMap fun vec ↦
          (vec.length : ℤ) :: vec.flatMap fun p ↦ [p.1, p.2]) : ℝ) := by
    rw [hlhs, List.flatMap_map]
    refine sum_finRange_le_encBitCost_flatMap _ _ fun i ↦ ?_
    rw [List.flatMap_map]
    exact (sum_finRange_le_encBitCost_flatMap _ _ fun j ↦ hvec_le (E.lhsCoord i j)).trans
      (by exact_mod_cast encBitCost_cons_ge _ _)
  have hrhs_le : (∑ i : Fin inp.numEqs,
      ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h)) ≤
      (encBitCost (inp.rhsCoords.flatMap fun vec ↦
        (vec.length : ℤ) :: vec.flatMap fun p ↦ [p.1, p.2]) : ℝ) := by
    rw [hrhs, List.flatMap_map]
    exact sum_finRange_le_encBitCost_flatMap _ _ fun i ↦ hvec_le (E.rhsCoord i)
  rw [uniformSize_def, fixedBaseSize_def, Finset.sum_add_distrib]
  change _ ≤ (encBitCost ([(inp.numEqs : ℤ), (inp.numVars : ℤ), (inp.basePolyCoeffs.length : ℤ)] ++
    inp.basePolyCoeffs.flatMap (fun cs ↦ (cs.length : ℤ) :: cs) ++
    [(inp.lhsCoords.length : ℤ)] ++
    inp.lhsCoords.flatMap (fun row ↦
      (row.length : ℤ) :: row.flatMap fun vec ↦
        (vec.length : ℤ) :: vec.flatMap fun p ↦ [p.1, p.2]) ++
    [(inp.rhsCoords.length : ℤ)] ++
    inp.rhsCoords.flatMap (fun vec ↦
      (vec.length : ℤ) :: vec.flatMap fun p ↦ [p.1, p.2])) : ℝ)
  simp only [encBitCost_append, Nat.cast_add]
  have hnn1 : (0 : ℝ) ≤ encBitCost [(inp.numEqs : ℤ), (inp.numVars : ℤ),
      (inp.basePolyCoeffs.length : ℤ)] := Nat.cast_nonneg _
  have hnn2 : (0 : ℝ) ≤ encBitCost [(inp.lhsCoords.length : ℤ)] := Nat.cast_nonneg _
  have hnn3 : (0 : ℝ) ≤ encBitCost [(inp.rhsCoords.length : ℤ)] := Nat.cast_nonneg _
  linarith

private def minExpList (zs : List ℤ) : ℤ := zs.foldl min 0

private lemma foldl_min_props (l : List ℤ) (a : ℤ) :
    l.foldl min a ≤ a ∧ (∀ z ∈ l, l.foldl min a ≤ z) ∧
      (∀ b : ℤ, b ≤ a → (∀ z ∈ l, b ≤ z) → b ≤ l.foldl min a) := by
  induction l generalizing a with
  | nil => exact ⟨le_rfl, fun _ h ↦ absurd h (List.not_mem_nil), fun _ hba _ ↦ hba⟩
  | cons y l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (min a y)
    refine ⟨h1.trans (min_le_left a y), fun z hz ↦ ?_, fun b hba hbl ↦ ?_⟩
    · rcases List.mem_cons.mp hz with hzy | hz'
      · exact hzy ▸ h1.trans (min_le_right a y)
      · exact h2 z hz'
    · exact h3 b (le_min hba (hbl y (List.mem_cons.mpr (Or.inl rfl)))) fun z hz ↦
        hbl z (List.mem_cons.mpr (Or.inr hz))

private lemma minExpList_le_zero (zs : List ℤ) : minExpList zs ≤ 0 :=
  (foldl_min_props zs 0).1

private lemma minExpList_ofFn {k : ℕ} (z : Fin k → ℤ) :
    minExpList (List.ofFn z) = minExp z := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact minExpList_le_zero _
    · rcases Finset.mem_image.mp hy' with ⟨j, _, rfl⟩
      exact (foldl_min_props (List.ofFn z) 0).2.1 (z j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · refine (foldl_min_props (List.ofFn z) 0).2.2 (minExp z) (minExp_le_zero z) fun y hy ↦ ?_
    rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
    exact minExp_le_apply z j

private lemma foldl_min_min_left (l : List ℤ) (a b : ℤ) :
    l.foldl min (min a b) = min a (l.foldl min b) := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons, ← ih, min_assoc]

private lemma computableInPolyTime_minExpList :
    ComputableInPolyTime encodeBinaryIntList encodeBinaryInt minExpList := by
  have hm := computableInPolyTime_binaryIntList_minD
  exact (ComputableInPolyTime.ite (pbint_lt hm (pconst 0)) hm (pconst 0)).of_eq fun zs ↦ by
    cases zs with
    | nil => simp [minExpList]
    | cons a l =>
      simp only [minExpList, List.foldl_cons, List.headD_cons, decide_eq_true_eq,
        foldl_min_min_left, min_self]
      split_ifs with h
      · exact (min_eq_right h.le).symm
      · exact (min_eq_left (not_lt.mp h)).symm

/-! ### Section 2: Division-Free Denominator Clearing (`rawTermCoeff`) -/

private def rawEqDenList (xs : List ℤ) (i : ℕ) : List ℤ :=
  let k := rawNumVarsClamped xs
  let d := (rawBasePolySlice xs i).length - 1
  (List.range ((k + 1) * d)).map fun u ↦
    if u / d < k then rawLhsCoordDen xs i (u / d) (u % d) else rawRhsCoordDen xs i (u % d)

private def prodExcept (ds : List ℤ) (u : ℕ) : ℤ :=
  ((List.range ds.length).map fun v ↦ if v = u then 1 else ds.getD v 0).prod

private def rawTermCoeff (xs : List ℤ) (i t h : ℕ) : ℤ :=
  let k := rawNumVarsClamped xs
  let d := (rawBasePolySlice xs i).length - 1
  let ds := rawEqDenList xs i
  if h < d then
    if t < k then rawLhsCoordNum xs i t h * prodExcept ds (t * d + h)
    else if t = k then -(rawRhsCoordNum xs i h * prodExcept ds (k * d + h))
    else 0
  else 0

private lemma computableInPolyTime_rawEqDenList :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList unaryUnit) encodeBinaryIntList
      (fun p ↦ rawEqDenList p.1 p.2) := by
  let enc := encodeProdList encodeBinaryIntList unaryUnit
  let encU := encodeProdList enc unaryUnit
  have hxs0 : ComputableInPolyTime enc encodeBinaryIntList Prod.fst := pfst
  have hk := hxs0.comp computableInPolyTime_rawNumVarsClamped
  have hd := psub (pbintL_len computableInPolyTime_rawBasePolySlice) (pconst 1)
  have hxsU : ComputableInPolyTime encU encodeBinaryIntList (fun q ↦ q.1.1) := pfst.comp hxs0
  have hiU : ComputableInPolyTime encU unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hkU := (pfst : ComputableInPolyTime encU enc Prod.fst).comp hk
  have hdU := (pfst : ComputableInPolyTime encU enc Prod.fst).comp hd
  have hjU := pdiv psnd hdU
  have hhU := pmod psnd hdU
  have hlhs := (((hxsU.prodMk hiU).prodMk hjU).prodMk hhU).comp computableInPolyTime_rawLhsCoordDen
  have hrhs := ((hxsU.prodMk hiU).prodMk hhU).comp computableInPolyTime_rawRhsCoordDen
  exact (computableInPolyTime_build_intList (pmul (padd hk (pconst 1)) hd)
    (ComputableInPolyTime.ite (plt hjU hkU) hlhs hrhs)).of_eq fun ⟨_, _⟩ ↦ by
      simp only [rawEqDenList, Function.comp_apply, decide_eq_true_eq]

private lemma computableInPolyTime_prodExcept :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList unaryUnit) encodeBinaryInt
      (fun p ↦ prodExcept p.1 p.2) := by
  let enc := encodeProdList encodeBinaryIntList unaryUnit
  let encU := encodeProdList enc unaryUnit
  have hds0 : ComputableInPolyTime enc encodeBinaryIntList Prod.fst := pfst
  have hfstU : ComputableInPolyTime encU enc Prod.fst := pfst
  have hlist := computableInPolyTime_build_intList (ea := enc) (pbintL_len hds0)
    (ComputableInPolyTime.ite (peq psnd (hfstU.comp psnd)) (pconst 1)
      (pbintL_getD (hfstU.comp hds0) psnd))
  exact (hlist.comp computableInPolyTime_binaryIntList_prod).of_eq fun ⟨_, _⟩ ↦ by
    simp only [prodExcept, Function.comp_apply, decide_eq_true_eq]

private lemma computableInPolyTime_rawTermCoeff :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit)
        unaryUnit) encodeBinaryInt
      (fun q ↦ rawTermCoeff q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let enc :=
    encodeProdList (encodeProdList (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit)
      unaryUnit
  have hxsi : ComputableInPolyTime enc (encodeProdList encodeBinaryIntList unaryUnit)
      (fun q ↦ q.1.1) := pfst.comp pfst
  have hxs : ComputableInPolyTime enc encodeBinaryIntList (fun q ↦ q.1.1.1) := hxsi.comp pfst
  have hi : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.2) := hxsi.comp psnd
  have ht : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hh : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hk := hxs.comp computableInPolyTime_rawNumVarsClamped
  have hd := psub (pbintL_len (hxsi.comp computableInPolyTime_rawBasePolySlice)) (pconst 1)
  have hds := hxsi.comp computableInPolyTime_rawEqDenList
  have hlhs := pbint_mul
    ((((hxs.prodMk hi).prodMk ht).prodMk hh).comp computableInPolyTime_rawLhsCoordNum)
    ((hds.prodMk (padd (pmul ht hd) hh)).comp computableInPolyTime_prodExcept)
  have hrhs := pbint_neg (pbint_mul
    (((hxs.prodMk hi).prodMk hh).comp computableInPolyTime_rawRhsCoordNum)
    ((hds.prodMk (padd (pmul hk hd) hh)).comp computableInPolyTime_prodExcept))
  exact (ComputableInPolyTime.ite (plt hh hd)
    (ComputableInPolyTime.ite (plt ht hk) hlhs
      (ComputableInPolyTime.ite (peq ht hk) hrhs (pconst 0)))
    (pconst 0)).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ by
      simp only [rawTermCoeff, Function.comp_apply, decide_eq_true_eq]

private lemma getElem_mul_prodExcept {ds : List ℤ} {u : ℕ} (hu : u < ds.length) :
    ds[u] * prodExcept ds u = ds.prod := by
  induction ds generalizing u with
  | nil => cases hu
  | cons a ds ih =>
    rw [prodExcept, List.length_cons, List.range_succ_eq_map, List.map_cons]
    cases u with
    | zero =>
      simp only [↓reduceIte, List.map_map, List.prod_cons, one_mul, List.getElem_cons_zero]
      have hmap : List.map ((fun v ↦ if v = 0 then 1 else (a :: ds).getD v 0) ∘ (· + 1))
          (List.range ds.length) = ds :=
        List.ext_getElem (by simp) fun v hv _ ↦ by
          have hv' : v < ds.length := by simpa using hv
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv']
      rw [hmap]
    | succ u =>
      have hu' : u < ds.length := Nat.lt_of_succ_lt_succ hu
      have h0 : ¬(0 = u + 1) := by omega
      simp only [h0, ↓reduceIte, List.getD_cons_zero, List.map_map, List.prod_cons,
        List.getElem_cons_succ]
      have hmap : List.map ((fun v ↦ if v = u + 1 then 1 else (a :: ds).getD v 0) ∘ (· + 1))
          (List.range ds.length) =
          (List.range ds.length).map fun v ↦ if v = u then 1 else ds.getD v 0 :=
        List.map_congr_left fun v _ ↦ by simp
      rw [hmap]
      calc ds[u] * (a * prodExcept ds u)
          = a * (ds[u] * prodExcept ds u) := by ring
        _ = a * ds.prod := by rw [ih hu']

private lemma prod_range_mul_eq {R : Type*} [CommMonoid R] (k d : ℕ) (f : ℕ → ℕ → R) :
    ((List.range (k * d)).map fun u ↦ f (u / d) (u % d)).prod =
      ∏ j : Fin k, ∏ h : Fin d, f j.1 h.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : List.range ((k + 1) * d) =
        List.range (k * d) ++ (List.range d).map (k * d + ·) := by
      rw [Nat.add_one_mul, List.range_add]
    rw [hsplit, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc, Fin.val_last]
    congr 1
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [List.map_map]
      have hcongr : List.map ((fun u ↦ f (u / d) (u % d)) ∘ (k * d + ·)) (List.range d) =
          (List.finRange d).map fun h : Fin d ↦ f k h.1 := by
        refine List.ext_getElem (by simp) fun h hh _ ↦ ?_
        have hh' : h < d := by simpa using hh
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.val_cast,
          Function.comp_apply]
        have hdiv : (k * d + h) / d = k := by
          rw [mul_comm k d, Nat.mul_add_div hd, Nat.div_eq_of_lt hh', add_zero]
        have hmod : (k * d + h) % d = h := by
          rw [mul_comm k d, Nat.mul_add_mod, Nat.mod_eq_of_lt hh']
        rw [hdiv, hmod]
      rw [hcongr, Fin.prod_univ_def]

private lemma rat_mul_num_of_den_mul_eq {D : ℕ} {B : ℤ} (q : ℚ)
    (hDB : (q.den : ℤ) * B = (D : ℤ)) : ((D : ℚ) * q).num = q.num * B := by
  have hD : (D : ℚ) = (q.den : ℚ) * (B : ℚ) := by exact_mod_cast hDB.symm
  have hmul : (q.den : ℚ) * q = q.num := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  have hq : (D : ℚ) * q = ((q.num * B : ℤ) : ℚ) := by
    calc (D : ℚ) * q = (B : ℚ) * ((q.den : ℚ) * q) := by rw [hD]; ring
      _ = ((q.num * B : ℤ) : ℚ) := by rw [hmul]; push_cast; ring
  rw [hq, Rat.num_intCast]

private lemma rawEqDenList_prod_eq_of_encodes {s k : ℕ} {E : ExpSystem s k}
    {inp : RawExpSystemInput} (henc : inp.Encodes E) (i : Fin s) :
    (rawEqDenList inp.toIntList i).prod = (eqDenomProd E i : ℤ) := by
  have hs : 0 < s := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact i.elim0)
  have hk_eq := rawNumVarsClamped_eq_of_encodes henc hs
  have hslice := rawBasePolySlice_eq_of_encodes henc i
  set d := (minpoly ℚ (E.base i)).natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (E.base i))
  have hd_eq : (rawBasePolySlice inp.toIntList i).length - 1 = d := by
    rw [hslice, List.length_map, List.length_range, Nat.add_sub_cancel,
      TauCeti.natDegree_primitiveMinpoly]
  rw [rawEqDenList, hk_eq, hd_eq]
  have hsplit : List.range ((k + 1) * d) =
      List.range (k * d) ++ (List.range d).map (k * d + ·) := by
    rw [Nat.add_one_mul, List.range_add]
  rw [hsplit, List.map_append, List.prod_append]
  have hlhs : ((List.range (k * d)).map fun u ↦
      if u / d < k then rawLhsCoordDen inp.toIntList i (u / d) (u % d)
      else rawRhsCoordDen inp.toIntList i (u % d)).prod =
      ∏ j : Fin k, ∏ h : Fin d, ((E.lhsCoord i j h).den : ℤ) := by
    have hcongr : ((List.range (k * d)).map fun u ↦
        if u / d < k then rawLhsCoordDen inp.toIntList i (u / d) (u % d)
        else rawRhsCoordDen inp.toIntList i (u % d)) =
        (List.range (k * d)).map fun u ↦ rawLhsCoordDen inp.toIntList i (u / d) (u % d) :=
      List.map_congr_left fun u hu ↦ by
        have hu' : u < k * d := List.mem_range.mp hu
        have hlt : u / d < k := (Nat.div_lt_iff_lt_mul hd_pos).mpr hu'
        simp [hlt]
    rw [hcongr, prod_range_mul_eq]
    exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun h _ ↦
      rawLhsCoordDen_eq_of_encodes henc i j h
  have hrhs : (((List.range d).map (k * d + ·)).map fun u ↦
      if u / d < k then rawLhsCoordDen inp.toIntList i (u / d) (u % d)
      else rawRhsCoordDen inp.toIntList i (u % d)).prod =
      ∏ h : Fin d, ((E.rhsCoord i h).den : ℤ) := by
    rw [List.map_map]
    have hcongr : List.map ((fun u ↦
        if u / d < k then rawLhsCoordDen inp.toIntList i (u / d) (u % d)
        else rawRhsCoordDen inp.toIntList i (u % d)) ∘ (k * d + ·)) (List.range d) =
        (List.finRange d).map fun h : Fin d ↦ ((E.rhsCoord i h).den : ℤ) := by
      refine List.ext_getElem (by simp) fun h hh _ ↦ ?_
      have hh' : h < d := by simpa using hh
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange,
        Function.comp_apply]
      have hdiv : (k * d + h) / d = k := by
        rw [mul_comm k d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hh', add_zero]
      have hmod : (k * d + h) % d = h := by
        rw [mul_comm k d, Nat.mul_add_mod, Nat.mod_eq_of_lt hh']
      rw [hdiv, hmod, ite_eq_right_iff.mpr (by omega)]
      exact (rawRhsCoordDen_eq_of_encodes henc i ⟨h, hh'⟩).trans
        (congrArg (fun x ↦ ((E.rhsCoord i x).den : ℤ)) (Fin.ext rfl))
    rw [hcongr, Fin.prod_univ_def]
  rw [hlhs, hrhs, eqDenomProd_def, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  congr 1; exact Finset.prod_congr rfl fun _ _ ↦ (Nat.cast_prod _ _).symm

private lemma rawTermCoeff_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) (i : Fin s) :
    (∀ (j : Fin k) (h : Fin (minpoly ℚ (E.base i)).natDegree),
      rawTermCoeff inp.toIntList i j.1 h.1 = ((eqDenomProd E i : ℚ) * E.lhsCoord i j h).num) ∧
    (∀ h : Fin (minpoly ℚ (E.base i)).natDegree,
      rawTermCoeff inp.toIntList i k h.1 = -((eqDenomProd E i : ℚ) * E.rhsCoord i h).num) := by
  have hs : 0 < s := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact i.elim0)
  have hk_eq := rawNumVarsClamped_eq_of_encodes henc hs
  have hslice := rawBasePolySlice_eq_of_encodes henc i
  set d := (minpoly ℚ (E.base i)).natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (E.base i))
  have hd_eq : (rawBasePolySlice inp.toIntList i).length - 1 = d := by
    rw [hslice, List.length_map, List.length_range, Nat.add_sub_cancel,
      TauCeti.natDegree_primitiveMinpoly]
  have hprod := rawEqDenList_prod_eq_of_encodes henc i
  set ds := rawEqDenList inp.toIntList i
  have hds_len : ds.length = (k + 1) * d := by simp [ds, rawEqDenList, hk_eq, hd_eq]
  refine ⟨fun j h ↦ ?_, fun h ↦ ?_⟩
  · have hu : j.1 * d + h.1 < ds.length := by
      rw [hds_len]; nlinarith [j.2, h.2]
    have hdu : ds[j.1 * d + h.1] = ((E.lhsCoord i j h).den : ℤ) := by
      simp only [ds, rawEqDenList, hk_eq, hd_eq, List.getElem_map, List.getElem_range]
      have hdiv : (j.1 * d + h.1) / d = j.1 := by
        rw [mul_comm j.1 d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt h.2, add_zero]
      have hmod : (j.1 * d + h.1) % d = h.1 := by
        rw [mul_comm j.1 d, Nat.mul_add_mod, Nat.mod_eq_of_lt h.2]
      rw [hdiv, hmod, ite_eq_left_iff.mpr (fun hn ↦ absurd j.2 hn)]
      exact rawLhsCoordDen_eq_of_encodes henc i j h
    have hmul : ((E.lhsCoord i j h).den : ℤ) * prodExcept ds (j.1 * d + h.1) =
        (eqDenomProd E i : ℤ) := by
      rw [← hdu, getElem_mul_prodExcept hu, hprod]
    rw [rawTermCoeff, hk_eq, hd_eq, ite_eq_left_iff.mpr (fun hn ↦ absurd h.2 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd j.2 hn),
      rawLhsCoordNum_eq_of_encodes henc i j h]
    exact (rat_mul_num_of_den_mul_eq (E.lhsCoord i j h) hmul).symm
  · have hu : k * d + h.1 < ds.length := by rw [hds_len]; nlinarith [h.2]
    have hdu : ds[k * d + h.1] = ((E.rhsCoord i h).den : ℤ) := by
      simp only [ds, rawEqDenList, hk_eq, hd_eq, List.getElem_map, List.getElem_range]
      have hdiv : (k * d + h.1) / d = k := by
        rw [mul_comm k d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt h.2, add_zero]
      have hmod : (k * d + h.1) % d = h.1 := by
        rw [mul_comm k d, Nat.mul_add_mod, Nat.mod_eq_of_lt h.2]
      rw [hdiv, hmod, ite_eq_right_iff.mpr (by omega)]
      exact rawRhsCoordDen_eq_of_encodes henc i h
    have hmul : ((E.rhsCoord i h).den : ℤ) * prodExcept ds (k * d + h.1) =
        (eqDenomProd E i : ℤ) := by
      rw [← hdu, getElem_mul_prodExcept hu, hprod]
    rw [rawTermCoeff, hk_eq, hd_eq, ite_eq_left_iff.mpr (fun hn ↦ absurd h.2 hn),
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
      rawRhsCoordNum_eq_of_encodes henc i h]
    rw [rat_mul_num_of_den_mul_eq (E.rhsCoord i h) hmul]

/-! ### Section 3: Lacunary Gap Compression (`compExp`) -/

private def leIdx (es : List ℕ) (a b : ℕ) : Bool :=
  decide (es.getD a 0 < es.getD b 0) || (decide (es.getD a 0 = es.getD b 0) && decide (a ≤ b))

private def rankOf (es : List ℕ) (t : ℕ) : ℕ :=
  ((List.range es.length).filter fun u ↦ decide (u ≠ t) && leIdx es u t).length

private def idxAtRankAux (es : List ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | u + 1 => if rankOf es u = r then u else idxAtRankAux es r u
private def idxAtRank (es : List ℕ) (r : ℕ) : ℕ := idxAtRankAux es r es.length
private def sortedVal (es : List ℕ) (r : ℕ) : ℕ := es.getD (idxAtRank es r) 0
private def compSortedAux (es : List ℕ) (W : ℕ) : ℕ → ℕ
  | 0 => min (sortedVal es 0) W
  | r + 1 => compSortedAux es W r + min (sortedVal es (r + 1) - sortedVal es r) W
private def compExp (es : List ℕ) (W t : ℕ) : ℕ := compSortedAux es W (rankOf es t)
private lemma rankOf_le_length (es : List ℕ) (t : ℕ) : rankOf es t ≤ es.length := by
  simpa [rankOf] using List.length_filter_le _ (List.range es.length)
private lemma idxAtRankAux_le (es : List ℕ) (r u : ℕ) : idxAtRankAux es r u ≤ u := by
  induction u with
  | zero => simp [idxAtRankAux]
  | succ u ih => rw [idxAtRankAux]; split_ifs <;> omega
private lemma compSortedAux_le (es : List ℕ) (W r : ℕ) : compSortedAux es W r ≤ (r + 1) * W := by
  induction r with
  | zero => simp [compSortedAux]
  | succ r ih => rw [compSortedAux, Nat.add_one_mul]; exact Nat.add_le_add ih (min_le_right _ _)
private lemma compExp_le (es : List ℕ) (W t : ℕ) : compExp es W t ≤ (es.length + 1) * W :=
  (compSortedAux_le es W (rankOf es t)).trans
    (Nat.mul_le_mul_right W (Nat.add_le_add_right (rankOf_le_length es t) 1))

private lemma computableInPolyTime_rankOf :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
      (fun p ↦ rankOf p.1 p.2) := by
  let enc := encodeProdList encodeBinaryNatList unaryUnit
  let encU := encodeProdList enc unaryUnit
  have hes : ComputableInPolyTime encU encodeBinaryNatList (fun q ↦ q.1.1) := pfst.comp pfst
  have ht : ComputableInPolyTime encU unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hu : ComputableInPolyTime encU unaryUnit Prod.snd := psnd
  have hgu := pbnatL_getD hes hu; have hgt := pbnatL_getD hes ht
  have hle := (pbnat_lt hgu hgt).or ((pbnat_eq hgu hgt).and (ple hu ht))
  exact ((pbnatL_len pfst).count_lt ((peq hu ht).not.and hle)).of_eq fun ⟨_, _⟩ ↦ rfl

private lemma computableInPolyTime_idxAtRank :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
      (fun p ↦ idxAtRank p.1 p.2) := by
  let enc := encodeProdList encodeBinaryNatList unaryUnit
  let encS := encodeProdList (encodeProdList enc unaryUnit) unaryUnit
  have hes : ComputableInPolyTime encS encodeBinaryNatList (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hr : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hu : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hstep := ComputableInPolyTime.ite
    (peq ((hes.prodMk hu).comp computableInPolyTime_rankOf) hr) hu psnd
  exact (computableInPolyTime_iterate_unaryNat (bound := fun p : List ℕ × ℕ ↦ p.1.length)
    (fun p u ↦ idxAtRankAux p.1 p.2 u) (fun _ ↦ rfl)
    (fun _ _ ↦ by simp [idxAtRankAux, Function.comp_apply])
    (pbnatL_len pfst) (pconst 0) hstep Polynomial.X fun ⟨es, r⟩ u hu ↦ by
      dsimp only at hu; have h1 := idxAtRankAux_le es r u
      have h2 := length_le_length_encodeBinaryNatList es
      have hL : (encodeProdList encodeBinaryNatList unaryUnit (es, r)).length =
          (encodeBinaryNatList es).length + r := by rw [length_encodeProdList, length_unaryUnit]
      simp only [Polynomial.eval_X]; omega).of_eq fun ⟨_, _⟩ ↦ rfl

private lemma computableInPolyTime_compExp :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit) unaryUnit
      (fun q ↦ compExp q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
  let encS := encodeProdList (encodeProdList enc unaryUnit) unaryUnit
  have hes : ComputableInPolyTime enc encodeBinaryNatList (fun q ↦ q.1.1) := pfst.comp pfst
  have hW : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have ht : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hrank := (hes.prodMk ht).comp computableInPolyTime_rankOf
  have hesS : ComputableInPolyTime encS encodeBinaryNatList (fun r ↦ r.1.1.1.1) :=
    (pfst.comp pfst).comp hes
  have hWS : ComputableInPolyTime encS unaryUnit (fun r ↦ r.1.1.1.2) :=
    (pfst.comp pfst).comp hW
  have hrS : ComputableInPolyTime encS unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hval0 := pbnatL_getD hes ((hes.prodMk (pconst 0)).comp computableInPolyTime_idxAtRank)
  have hvalCur := pbnatL_getD hesS ((hesS.prodMk hrS).comp computableInPolyTime_idxAtRank)
  have hvalNxt := pbnatL_getD hesS
    ((hesS.prodMk (padd hrS (pconst 1))).comp computableInPolyTime_idxAtRank)
  have hinit := pbnat_min hval0 hW
  have hstep := padd psnd (pbnat_min (pbnat_sub hvalNxt hvalCur) hWS)
  let S : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) * Polynomial.X
  exact (computableInPolyTime_iterate_unaryNat
    (bound := fun q : (List ℕ × ℕ) × ℕ ↦ rankOf q.1.1 q.2)
    (fun q r ↦ compSortedAux q.1.1 q.1.2 r) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hrank hinit hstep S
    fun ⟨⟨es, W⟩, t⟩ r hr ↦ by
      set L := (enc ((es, W), t)).length
      have hL : L = (encodeBinaryNatList es).length + W + t := by
        dsimp only [L, enc]
        rw [length_encodeProdList, length_encodeProdList, length_unaryUnit, length_unaryUnit]
      have hr_le : r ≤ L :=
        (hr.trans (rankOf_le_length es t)).trans
          ((length_le_length_encodeBinaryNatList es).trans (by omega))
      have hW_le : W ≤ L := by omega
      have hb := compSortedAux_le es W r
      change compSortedAux es W r ≤ S.eval L
      simp only [S, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact hb.trans (Nat.mul_le_mul (by omega) hW_le)).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma exists_rank_equiv (es : List ℕ) :
    ∃ π : Fin es.length ≃ Fin es.length,
      (∀ t : Fin es.length, rankOf es t.1 = (π.symm t).1) ∧
      (∀ r : Fin es.length, idxAtRank es r.1 = (π r).1) ∧
      (∀ r : Fin es.length, sortedVal es r.1 = es[(π r).1]) ∧
      (∀ r₁ r₂ : Fin es.length, r₁ ≤ r₂ → es[(π r₁).1] ≤ es[(π r₂).1]) := by
  let ltL : Fin es.length → Fin es.length → Prop := fun a b ↦
    es[a.1] < es[b.1] ∨ (es[a.1] = es[b.1] ∧ a < b)
  have hirr : ∀ a, ¬ltL a a := fun a h ↦ by rcases h with h | ⟨_, h⟩ <;> omega
  have htr : ∀ {a b c}, ltL a b → ltL b c → ltL a c := fun {a b c} h1 h2 ↦ by
    rcases h1 with h1 | ⟨h1e, h1l⟩ <;> rcases h2 with h2 | ⟨h2e, h2l⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h1e.trans h2e, lt_trans h1l h2l⟩
  let Slt : Fin es.length → Finset (Fin es.length) := fun t ↦
    (Finset.univ : Finset (Fin es.length)).filter fun u ↦ ltL u t
  let rk : Fin es.length → Fin es.length := fun t ↦
    ⟨(Slt t).card, by
      have hnot : t ∉ Slt t := by simp [Slt, hirr t]
      have hlt : (Slt t).card < (Finset.univ : Finset (Fin es.length)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun heq ↦ hnot (heq.symm ▸ Finset.mem_univ t)⟩)
      simpa using hlt⟩
  have hrk_lt : ∀ {a b}, ltL a b → rk a < rk b := fun {a b} hab ↦ by
    refine Fin.lt_def.mpr (show (Slt a).card < (Slt b).card from
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, htr (Finset.mem_filter.mp hu).2 hab⟩
    · have ha_in : a ∈ Slt b := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
      rw [← heq] at ha_in; exact hirr a (Finset.mem_filter.mp ha_in).2
  have hinj : Function.Injective rk := fun a b hab ↦ by
    rcases lt_trichotomy es[a.1] es[b.1] with h | heq | h
    · exact absurd (hrk_lt (Or.inl h)) (by rw [hab]; exact lt_irrefl _)
    · rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd (hrk_lt (Or.inr ⟨heq, hlt⟩)) (by rw [hab]; exact lt_irrefl _)
      · rfl
      · exact absurd (hrk_lt (Or.inr ⟨heq.symm, hgt⟩)) (by rw [hab]; exact lt_irrefl _)
    · exact absurd (hrk_lt (Or.inl h)) (by rw [hab]; exact lt_irrefl _)
  let e : Fin es.length ≃ Fin es.length :=
    Equiv.ofBijective rk ((Fintype.bijective_iff_injective_and_card rk).mpr ⟨hinj, rfl⟩)
  have hrk_eq : ∀ t : Fin es.length, rankOf es t.1 = (e t).1 := fun t ↦ by
    rw [rankOf, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    change _ = (Slt t).card
    refine Finset.card_bij (fun (u : ℕ) hu ↦ (⟨u, List.mem_range.mp (List.mem_filter.mp
        (List.mem_toFinset.mp hu)).1⟩ : Fin es.length)) (fun u hu ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
      (fun (u : Fin es.length) hu ↦ ⟨u.1, ?_, rfl⟩)
    · have hmem := List.mem_filter.mp (List.mem_toFinset.mp hu)
      have hu_lt : u < es.length := List.mem_range.mp hmem.1; have hp := hmem.2
      simp only [leIdx, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt,
        List.getElem?_eq_getElem t.2, Option.getD_some] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hp.2 with hlt | ⟨heq, hle⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, Fin.lt_def.mpr (by dsimp only; have := hp.1; omega)⟩
    · rw [List.mem_toFinset, List.mem_filter]; refine ⟨List.mem_range.mpr u.2, ?_⟩
      simp only [leIdx, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem u.2,
        List.getElem?_eq_getElem t.2, Option.getD_some]
      rcases (Finset.mem_filter.mp hu).2 with h | ⟨heq, hlt⟩
      · exact ⟨fun h0 ↦ by have hut := Fin.ext h0; subst hut; exact lt_irrefl _ h, Or.inl h⟩
      · exact ⟨fun h0 ↦ (Fin.lt_def.mp hlt).ne h0, Or.inr ⟨heq, (Fin.lt_def.mp hlt).le⟩⟩
  let π := e.symm
  have hidx : ∀ r : Fin es.length, idxAtRank es r.1 = (π r).1 := fun r ↦ by
    have haux : ∀ u ≤ es.length, (π r).1 < u → idxAtRankAux es r.1 u = (π r).1 := by
      intro u hu hlt; induction u with
      | zero => omega
      | succ u ih =>
        rw [idxAtRankAux]; rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt'
        · subst heq; have hr_eq : rankOf es (π r).1 = r.1 := by rw [hrk_eq (π r)]; simp [π]
          simp [hr_eq]
        · have hne : rankOf es u ≠ r.1 := by
            rw [hrk_eq ⟨u, by omega⟩]; intro h0
            have hπ : (⟨u, by omega⟩ : Fin es.length) = π r := by simp [π, ← Fin.ext h0]
            exact hlt'.ne (congrArg Fin.val hπ).symm
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; exact ih (by omega) hlt'
    exact haux es.length le_rfl (π r).2
  refine ⟨π, fun t ↦ hrk_eq t, hidx, fun r ↦ ?_, fun r₁ r₂ hle ↦ ?_⟩
  · rw [sortedVal, hidx r, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (π r).2,
      Option.getD_some]
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · by_contra hgt; have hrk21 := hrk_lt (Or.inl (not_le.mp hgt) : ltL (π r₂) (π r₁))
      rw [show rk (π r₂) = r₂ from e.apply_symm_apply r₂,
        show rk (π r₁) = r₁ from e.apply_symm_apply r₁] at hrk21
      exact absurd hlt (not_lt.mpr hrk21.le)

private lemma lacunary_split_at_gap {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0) (hord : ¬IsOfFinOrder α)
    {m d B : ℕ} (hd : d = (minpoly ℚ α).natDegree) (g : Fin m → ℤ[X])
    (hg_deg : ∀ t, g t = 0 ∨ (g t).natDegree < d)
    (hsuppB : d * m ≤ 2 ^ B) (hmaxB : ∀ t n, ((g t).coeff n).natAbs * m ≤ 2 ^ B)
    {S₀ S₁ : Finset (Fin m)} (hdisj : Disjoint S₀ S₁) {e : Fin m → ℕ} {cut : ℕ}
    (hlow : ∀ t ∈ S₀, e t + d + 16 * d ^ 3 * (2 * B + 2) ≤ cut)
    (hhigh : ∀ t ∈ S₁, cut ≤ e t) :
    aeval α (∑ t ∈ S₀ ∪ S₁, g t * X ^ (e t)) = 0 ↔
      aeval α (∑ t ∈ S₀, g t * X ^ (e t)) = 0 ∧
        aeval α (∑ t ∈ S₁, g t * X ^ (e t)) = 0 := by
  have hd_pos : 1 ≤ d := hd ▸ minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  set P₀ : ℤ[X] := ∑ t ∈ S₀, g t * X ^ (e t)
  set P₁ : ℤ[X] := ∑ t ∈ S₁, g t * X ^ (e t - cut)
  have hX_mul : X ^ cut * P₁ = ∑ t ∈ S₁, g t * X ^ (e t) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [mul_comm (X ^ cut), mul_assoc, ← pow_add, Nat.sub_add_cancel (hhigh t ht)]
  have hunion : (∑ t ∈ S₀ ∪ S₁, g t * X ^ (e t)) = P₀ + X ^ cut * P₁ := by
    rw [Finset.sum_union hdisj, hX_mul]
  have hdeg0 : P₀ = 0 ∨ P₀.natDegree < cut ∧
      (16 * (d : ℝ) ^ 3 * (2 * (B : ℝ) + 2)) ≤ (cut : ℝ) - (P₀.natDegree : ℝ) := by
    by_cases h0 : P₀ = 0
    · exact Or.inl h0
    · right; rcases S₀.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
      · exact absurd Finset.sum_empty h0
      have hcut_ge := hlow t₀ ht₀
      have hle : P₀.natDegree ≤ cut - 16 * d ^ 3 * (2 * B + 2) - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le S₀ _ fun t ht ↦ ?_
        rcases hg_deg t with hgt0 | hgt_lt
        · simp [hgt0]
        · have ht_le := hlow t ht
          have h1 : (g t * X ^ (e t)).natDegree ≤ (g t).natDegree + e t :=
            Polynomial.natDegree_mul_le.trans (by simp)
          omega
      refine ⟨by omega, ?_⟩
      have hcast : ((16 * d ^ 3 * (2 * B + 2) : ℕ) : ℝ) ≤ ((cut - P₀.natDegree : ℕ) : ℝ) := by
        exact_mod_cast (show 16 * d ^ 3 * (2 * B + 2) ≤ cut - P₀.natDegree by omega)
      rw [Nat.cast_sub (by omega)] at hcast; push_cast at hcast; exact hcast
  have hdeg_or : P₀ = 0 ∨ P₀.natDegree < cut := hdeg0.imp id And.left
  have hsupp_le : (P₀ + X ^ cut * P₁).support.card ≤ 2 ^ B := by
    rw [← hunion]
    have h1 : ∀ t : Fin m, (g t * X ^ (e t)).support.card ≤ d := fun t ↦ by
      rcases hg_deg t with h0 | hlt
      · simp [h0]
      · have hsub : (g t * X ^ (e t)).support ⊆ (Finset.range d).image (· + e t) := fun u hu ↦ by
          rw [mem_support_iff, coeff_mul_X_pow'] at hu
          split_ifs at hu with heu
          · refine Finset.mem_image.mpr ⟨u - e t, Finset.mem_range.mpr ?_, Nat.sub_add_cancel heu⟩
            by_contra hge
            exact hu (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hge)))
          · exact absurd rfl hu
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hsum_supp : ∀ S : Finset (Fin m),
        (∑ t ∈ S, g t * X ^ (e t)).support.card ≤ ∑ _t ∈ S, d := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact ((Finset.card_le_card support_add).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add (h1 a) ih)
    have hcard : ∑ _t ∈ S₀ ∪ S₁, d ≤ d * m := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left d ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
    exact ((hsum_supp _).trans hcard).trans hsuppB
  have hmax_le : natAbsMax (P₀ + X ^ cut * P₁) ≤ 2 ^ B := by
    rw [← hunion]; set P := ∑ t ∈ S₀ ∪ S₁, g t * X ^ (e t)
    rcases eq_or_ne P 0 with hP0 | hPne
    · rw [hP0, natAbsMax_zero]; exact Nat.zero_le _
    · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hPne)
        (fun n ↦ (P.coeff n).natAbs)
      rw [natAbsMax_def, hu]
      have htri : ∀ S : Finset (Fin m), ((∑ t ∈ S, g t * X ^ (e t)).coeff u).natAbs ≤
          ∑ t ∈ S, ((g t * X ^ (e t)).coeff u).natAbs := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, coeff_add, Finset.sum_insert ha]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      rcases (S₀ ∪ S₁).eq_empty_or_nonempty with hemp | hneS
      · simp [P, hemp]
      · obtain ⟨t_max, _, ht_max⟩ := Finset.exists_max_image (S₀ ∪ S₁)
          (fun t ↦ ((g t * X ^ (e t)).coeff u).natAbs) hneS
        have hsum_le : ∑ t ∈ S₀ ∪ S₁, ((g t * X ^ (e t)).coeff u).natAbs ≤
            ((g t_max * X ^ (e t_max)).coeff u).natAbs * m := by
          calc ∑ t ∈ S₀ ∪ S₁, ((g t * X ^ (e t)).coeff u).natAbs
              ≤ ∑ _t ∈ S₀ ∪ S₁, ((g t_max * X ^ (e t_max)).coeff u).natAbs := by
                exact Finset.sum_le_sum fun t ht ↦ ht_max t ht
            _ = (S₀ ∪ S₁).card * ((g t_max * X ^ (e t_max)).coeff u).natAbs := by simp [smul_eq_mul]
            _ ≤ m * ((g t_max * X ^ (e t_max)).coeff u).natAbs :=
                Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
            _ = ((g t_max * X ^ (e t_max)).coeff u).natAbs * m := mul_comm _ _
        have hterm_max : ((g t_max * X ^ (e t_max)).coeff u).natAbs * m ≤ 2 ^ B := by
          rw [coeff_mul_X_pow']; split_ifs <;> [exact hmaxB t_max (u - e t_max); simp]
        exact ((htri _).trans hsum_le).trans hterm_max
  have hsplit := Polynomial.aeval_add_X_pow_mul_eq_zero_iff_of_absLogHeight₁
    (Algebra.IsAlgebraic.isAlgebraic α) hα0 hdeg_or fun hP₀ hP₁ ↦ by
      have hgap_deg := (hdeg0.resolve_left hP₀).2
      have hht := absLogHeight₁_ge_div_natDegree_cube (Algebra.IsAlgebraic.isAlgebraic α) hα0 hord
      rw [← hd] at hht
      have hlog1 : Real.log (((P₀ + X ^ cut * P₁).support.card : ℝ) - 1) ≤
          (B : ℝ) * Real.log 2 := by
        have hc2 := Polynomial.two_le_card_support_of_add_X_pow_mul hP₀ hP₁
          (hdeg0.resolve_left hP₀).1
        have hpos : 0 < ((P₀ + X ^ cut * P₁).support.card : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (P₀ + X ^ cut * P₁).support.card := by exact_mod_cast hc2
          linarith
        have hle2B : ((P₀ + X ^ cut * P₁).support.card : ℝ) - 1 ≤ (2 : ℝ) ^ B := by
          have : ((P₀ + X ^ cut * P₁).support.card : ℝ) ≤ (2 : ℝ) ^ B := by
            exact_mod_cast hsupp_le
          linarith
        exact (Real.log_le_log hpos hle2B).trans_eq (Real.log_pow 2 B)
      have hlog2 : Real.log (natAbsMax (P₀ + X ^ cut * P₁) : ℝ) ≤ (B : ℝ) * Real.log 2 := by
        rcases Nat.eq_zero_or_pos (natAbsMax (P₀ + X ^ cut * P₁)) with hm0 | hmp
        · rw [hm0, Nat.cast_zero, Real.log_zero]; positivity
        · exact (Real.log_le_log (by exact_mod_cast hmp) (by exact_mod_cast hmax_le)).trans_eq
            (Real.log_pow 2 B)
      have hd_posR : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
      have hprod_ge : (2 * (B : ℝ) + 2) * Real.log 2 ≤
          ((cut : ℝ) - (P₀.natDegree : ℝ)) * absLogHeight₁ α := by
        calc (2 * (B : ℝ) + 2) * Real.log 2
            = (16 * (d : ℝ) ^ 3 * (2 * (B : ℝ) + 2)) * (Real.log 2 / (16 * (d : ℝ) ^ 3)) := by
              field_simp [hd_posR.ne']
          _ ≤ ((cut : ℝ) - (P₀.natDegree : ℝ)) * (Real.log 2 / (16 * (d : ℝ) ^ 3)) :=
              mul_le_mul_of_nonneg_right hgap_deg (by positivity)
          _ ≤ ((cut : ℝ) - (P₀.natDegree : ℝ)) * absLogHeight₁ α :=
              mul_le_mul_of_nonneg_left hht (by linarith [hgap_deg,
                show (0 : ℝ) ≤ 16 * (d : ℝ) ^ 3 * (2 * (B : ℝ) + 2) by positivity])
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  rw [hunion, ← hX_mul, map_mul, map_pow, aeval_X, mul_eq_zero,
    or_iff_right (pow_ne_zero cut hα0)]
  exact hsplit

private lemma aeval_sum_compExp_eq_zero_iff {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {m d B : ℕ} (hd : d = (minpoly ℚ α).natDegree)
    (g : Fin m → ℤ[X]) (hg_deg : ∀ t, g t = 0 ∨ (g t).natDegree < d)
    (hsuppB : d * m ≤ 2 ^ B) (hmaxB : ∀ t n, ((g t).coeff n).natAbs * m ≤ 2 ^ B)
    (es : List ℕ) (hes_len : es.length = m) :
    let W := d + 16 * d ^ 3 * (2 * B + 2)
    aeval α (∑ t : Fin m, g t * X ^ (compExp es W t.1)) = 0 ↔
      aeval α (∑ t : Fin m, g t * X ^ (es.getD t.1 0)) = 0 := by
  intro W
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  obtain ⟨π, hrk, hidx, hval, hmono⟩ := exists_rank_equiv es
  let rkF : Fin m → ℕ := fun t ↦ (π.symm (Fin.cast hes_len.symm t)).1
  have hrk_t : ∀ t : Fin m, rankOf es t.1 = rkF t := fun t ↦ hrk (Fin.cast hes_len.symm t)
  have hval_r : ∀ r : ℕ, (hr : r < m) →
      sortedVal es r = es[(π ⟨r, hes_len ▸ hr⟩).1] := fun r hr ↦ hval ⟨r, hes_len ▸ hr⟩
  have hmono_r : ∀ r₁ r₂ : ℕ, (h1 : r₁ ≤ r₂) → (h2 : r₂ < m) →
      sortedVal es r₁ ≤ sortedVal es r₂ := fun r₁ r₂ h1 h2 ↦ by
    rw [hval_r r₁ (lt_of_le_of_lt h1 h2), hval_r r₂ h2]
    exact hmono ⟨r₁, hes_len ▸ lt_of_le_of_lt h1 h2⟩ ⟨r₂, hes_len ▸ h2⟩ h1
  have hc_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → compSortedAux es W r₁ ≤ compSortedAux es W r₂ := by
    intro r₁ r₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step r _ ih => rw [compSortedAux]; omega
  let S_int : ℕ → ℕ → Finset (Fin m) := fun a b ↦
    Finset.univ.filter fun t : Fin m ↦ a ≤ rkF t ∧ rkF t ≤ b
  have hrkF_lt : ∀ t : Fin m, rkF t < m := fun t ↦ by
    have := (π.symm (Fin.cast hes_len.symm t)).2; dsimp only [rkF]; omega
  have hgetD_eq : ∀ t : Fin m, es.getD t.1 0 = sortedVal es (rkF t) := fun t ↦ by
    have hidx_eq : (π ⟨rkF t, hes_len ▸ hrkF_lt t⟩).1 = t.1 :=
      congrArg Fin.val (π.apply_symm_apply (Fin.cast hes_len.symm t))
    have h1 : es[(π ⟨rkF t, hes_len ▸ hrkF_lt t⟩).1] =
        es.getD (π ⟨rkF t, hes_len ▸ hrkF_lt t⟩).1 0 := by simp [List.getD_eq_getElem?_getD]
    rw [hval_r (rkF t) (hrkF_lt t), h1, hidx_eq]
  have hmain : ∀ len : ℕ, ∀ a b : ℕ, b - a = len → a ≤ b → b < m →
      (aeval α (∑ t ∈ S_int a b, g t * X ^ (compExp es W t.1)) = 0 ↔
        aeval α (∑ t ∈ S_int a b, g t * X ^ (es.getD t.1 0)) = 0) := by
    intro len
    induction len using Nat.strong_induction_on with
    | ind len ih =>
      intro a b hlen hab hbm
      by_cases hbig : ∃ r, a ≤ r ∧ r < b ∧ W < sortedVal es (r + 1) - sortedVal es r
      · rcases hbig with ⟨r, har, hrb, hW_lt⟩
        have hunion : S_int a b = S_int a r ∪ S_int (r + 1) b := by
          ext t; simp only [S_int, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hdisj : Disjoint (S_int a r) (S_int (r + 1) b) :=
          Finset.disjoint_left.mpr fun t h1 h2 ↦ by
            simp only [S_int, Finset.mem_filter] at h1 h2; omega
        have hc_step : compSortedAux es W (r + 1) = compSortedAux es W r + W := by
          rw [compSortedAux, min_eq_right hW_lt.le]
        have hsp1 := lacunary_split_at_gap hα0 hord hd g hg_deg hsuppB hmaxB hdisj
          (e := fun t ↦ compExp es W t.1) (cut := compSortedAux es W (r + 1))
          (fun t ht ↦ by
            have hr_le : rkF t ≤ r := (Finset.mem_filter.mp ht).2.2
            have h1 : compExp es W t.1 ≤ compSortedAux es W r := by
              rw [compExp, hrk_t]; exact hc_mono _ _ hr_le
            rw [hc_step]; dsimp only [W] at h1 ⊢; omega)
          (fun t ht ↦ by
            have hr_ge : r + 1 ≤ rkF t := (Finset.mem_filter.mp ht).2.1
            rw [compExp, hrk_t]; exact hc_mono _ _ hr_ge)
        have hsp2 := lacunary_split_at_gap hα0 hord hd g hg_deg hsuppB hmaxB hdisj
          (e := fun t ↦ es.getD t.1 0) (cut := sortedVal es (r + 1))
          (fun t ht ↦ by
            have hr_le : rkF t ≤ r := (Finset.mem_filter.mp ht).2.2
            have h1 : es.getD t.1 0 ≤ sortedVal es r := by
              rw [hgetD_eq t]; exact hmono_r (rkF t) r hr_le (lt_trans hrb hbm)
            dsimp only [W] at hW_lt; omega)
          (fun t ht ↦ by
            have hr_ge : r + 1 ≤ rkF t := (Finset.mem_filter.mp ht).2.1
            rw [hgetD_eq t]; exact hmono_r (r + 1) (rkF t) hr_ge (hrkF_lt t))
        rw [hunion, hsp1, hsp2,
          ih (r - a) (by omega) a r rfl har (lt_trans hrb hbm),
          ih (b - (r + 1)) (by omega) (r + 1) b rfl (by omega) hbm]
      · push Not at hbig
        have hdiff : ∀ r, a ≤ r → r ≤ b →
            compSortedAux es W r = compSortedAux es W a + (sortedVal es r - sortedVal es a) := by
          intro r har hrb
          induction har with
          | refl => simp
          | @step q haq ihq =>
            have hqb : q < b := Nat.lt_of_succ_le hrb
            change compSortedAux es W (q + 1) =
              compSortedAux es W a + (sortedVal es (q + 1) - sortedVal es a)
            rw [compSortedAux, ihq hqb.le, min_eq_left (hbig q haq hqb)]
            have hm1 := hmono_r a q haq (lt_trans hqb hbm)
            have hm2 := hmono_r q (q + 1) (Nat.le_succ q) (lt_of_le_of_lt hrb hbm)
            omega
        let baseP : ℤ[X] := ∑ t ∈ S_int a b, g t * X ^ (es.getD t.1 0 - sortedVal es a)
        have hlhs : (∑ t ∈ S_int a b, g t * X ^ (compExp es W t.1)) =
            X ^ (compSortedAux es W a) * baseP := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          obtain ⟨hat, htb⟩ := (Finset.mem_filter.mp ht).2
          rw [compExp, hrk_t, hdiff (rkF t) hat htb, ← hgetD_eq t, pow_add]; ring
        have hrhs : (∑ t ∈ S_int a b, g t * X ^ (es.getD t.1 0)) =
            X ^ (sortedVal es a) * baseP := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          obtain ⟨hat, htb⟩ := (Finset.mem_filter.mp ht).2
          have hge : sortedVal es a ≤ es.getD t.1 0 := by
            rw [hgetD_eq t]; exact hmono_r a (rkF t) hat (lt_of_le_of_lt htb hbm)
          rw [← mul_assoc, mul_comm (X ^ (sortedVal es a)), mul_assoc, ← pow_add,
            Nat.add_sub_cancel' hge]
        rw [hlhs, hrhs, map_mul, map_mul, map_pow, map_pow, aeval_X,
          mul_eq_zero, or_iff_right (pow_ne_zero _ hα0),
          mul_eq_zero, or_iff_right (pow_ne_zero _ hα0)]
  have huniv : S_int 0 (m - 1) = Finset.univ := by
    ext t; simp only [S_int, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, iff_true]
    exact Nat.le_pred_of_lt (hrkF_lt t)
  rw [← huniv]
  exact hmain (m - 1) 0 (m - 1) (Nat.sub_zero _) (Nat.zero_le _) (Nat.sub_lt hm_pos Nat.one_pos)

/-! ### Section 4: Polynomial-Time Verifier `checkExpSystemSol` (`Lemma 3.1`, `le:check-sol`) -/

private def rawExpList (zs : List ℤ) : List ℕ :=
  let m := minExpList zs
  (List.range (zs.length + 1)).map fun t ↦
    if t < zs.length then (zs.getD t 0 - m).natAbs else (-m).natAbs

private def rawGapCap (xs : List ℤ) (i : ℕ) : ℕ :=
  let d := (rawBasePolySlice xs i).length - 1
  let B := 3 * (encodeBinaryIntList xs).length + 2
  d + 16 * d ^ 3 * (2 * B + 2)

private def effExp (xs zs : List ℤ) (i t : ℕ) : ℕ :=
  let P := rawBasePolySlice xs i
  let n := detectROUOrder P
  let es := rawExpList zs
  if n ≠ 0 then (es.getD t 0) % n else compExp es (rawGapCap xs i) t

private def rawDegBound (xs : List ℤ) (i : ℕ) : ℕ :=
  let P := rawBasePolySlice xs i
  let d := P.length - 1
  let k := rawNumVarsClamped xs
  let n := detectROUOrder P
  if n ≠ 0 then d + n else d + (k + 2) * rawGapCap xs i

private def evalCoeffList (xs zs : List ℤ) (i : ℕ) : List ℤ :=
  let d := (rawBasePolySlice xs i).length - 1
  let k := rawNumVarsClamped xs
  (List.range (rawDegBound xs i)).map fun u ↦
    ((List.range (k + 1)).map fun t ↦
      let e := effExp xs zs i t
      if e ≤ u && u < e + d then rawTermCoeff xs i t (u - e) else 0).sum

/-- Raw integer-list boolean verifier testing whether `zs` solves the system encoded by `xs`. -/
def checkExpSystemSolRaw (xs zs : List ℤ) : Bool :=
  decide ((zs.length : ℤ) = xs.getD 1 0) &&
    (List.range (rawNumEqs xs)).all fun i ↦
      polyPseudoDivIsZero (rawBasePolySlice xs i) (evalCoeffList xs zs i)

/-- **Lemma 3.1 (`le:check-sol`) Verifier**: checks whether `zs : List ℤ` solves the system
encoded by `inp : RawExpSystemInput`. -/
def checkExpSystemSol (inp : RawExpSystemInput) (zs : List ℤ) : Bool :=
  checkExpSystemSolRaw inp.toIntList zs

private lemma checkExpSystemSolRaw_def (xs zs : List ℤ) :
    checkExpSystemSolRaw xs zs =
      (decide ((zs.length : ℤ) = xs.getD 1 0) &&
        (List.range (rawNumEqs xs)).all fun i ↦
          polyPseudoDivIsZero (rawBasePolySlice xs i) (evalCoeffList xs zs i)) := rfl

private lemma computableInPolyTime_rawExpList :
    ComputableInPolyTime encodeBinaryIntList encodeBinaryNatList rawExpList := by
  let enc := encodeBinaryIntList
  let encT := encodeProdList enc unaryUnit
  have hzs : ComputableInPolyTime encT enc Prod.fst := pfst
  have ht : ComputableInPolyTime encT unaryUnit Prod.snd := psnd
  have hlen := computableInPolyTime_binaryIntList_length
  have hm := hzs.comp computableInPolyTime_minExpList
  have hlt := plt ht (hzs.comp hlen)
  have hlhs := (pbint_sub (pbintL_getD hzs ht) hm).comp computableInPolyTime_int_natAbs
  have hrhs := (pbint_neg hm).comp computableInPolyTime_int_natAbs
  exact (computableInPolyTime_build_natList (padd hlen (pconst 1))
    (ComputableInPolyTime.ite hlt hlhs hrhs)).of_eq fun _ ↦ by
      simp only [rawExpList, Function.comp_apply, decide_eq_true_eq]

private lemma computableInPolyTime_rawGapCap :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit
      (fun p ↦ rawGapCap p.1 p.2) := by
  let enc := encodeProdList encodeBinaryIntList unaryUnit
  have hxs : ComputableInPolyTime enc encodeBinaryIntList Prod.fst := pfst
  have hd := psub (pbintL_len computableInPolyTime_rawBasePolySlice) (pconst 1)
  have hL := plen (to_raw hxs)
  have hB := padd (pmul (pconst 3) hL) (pconst 2)
  have hd3 := pmul hd (pmul hd hd)
  exact (padd hd (pmul (pmul (pconst 16) hd3) (padd (pmul (pconst 2) hB) (pconst 2)))).of_eq
    fun ⟨_, _⟩ ↦ by dsimp only [rawGapCap, Function.comp_apply, id_eq]; ring

private lemma computableInPolyTime_effExp :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList encodeBinaryIntList encodeBinaryIntList)
        unaryUnit) unaryUnit) unaryUnit
      (fun q ↦ effExp q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let enc :=
    encodeProdList (encodeProdList (encodeProdList encodeBinaryIntList encodeBinaryIntList)
      unaryUnit) unaryUnit
  have hxs : ComputableInPolyTime enc encodeBinaryIntList (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hzs : ComputableInPolyTime enc encodeBinaryIntList (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hi : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have ht : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hP := (hxs.prodMk hi).comp computableInPolyTime_rawBasePolySlice
  have hn := hP.comp computableInPolyTime_detectROUOrder
  have hes := hzs.comp computableInPolyTime_rawExpList
  have hW := (hxs.prodMk hi).comp computableInPolyTime_rawGapCap
  have hmod := pbnat_mod (pbnatL_getD hes ht) hn
  have hcomp := ((hes.prodMk hW).prodMk ht).comp computableInPolyTime_compExp
  exact (ComputableInPolyTime.ite (peq hn (pconst 0)).not hmod hcomp).of_eq
    fun ⟨⟨⟨xs, zs⟩, i⟩, t⟩ ↦ by
      dsimp only [effExp, Function.comp_apply]
      by_cases h0 : detectROUOrder (rawBasePolySlice xs i) = 0 <;> simp [h0]

private lemma computableInPolyTime_rawDegBound :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit
      (fun p ↦ rawDegBound p.1 p.2) := by
  let enc := encodeProdList encodeBinaryIntList unaryUnit
  have hxs : ComputableInPolyTime enc encodeBinaryIntList Prod.fst := pfst
  have hP := computableInPolyTime_rawBasePolySlice
  have hd := psub (pbintL_len hP) (pconst 1)
  have hk := hxs.comp computableInPolyTime_rawNumVarsClamped
  have hn := hP.comp computableInPolyTime_detectROUOrder
  have hW := computableInPolyTime_rawGapCap
  exact (ComputableInPolyTime.ite (peq hn (pconst 0)).not (padd hd hn)
    (padd hd (pmul (padd hk (pconst 2)) hW))).of_eq fun ⟨xs, i⟩ ↦ by
      dsimp only [rawDegBound, Function.comp_apply]
      by_cases h0 : detectROUOrder (rawBasePolySlice xs i) = 0 <;> simp [h0]

private lemma computableInPolyTime_evalCoeffList :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryIntList encodeBinaryIntList) unaryUnit)
      encodeBinaryIntList (fun p ↦ evalCoeffList p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList (encodeProdList encodeBinaryIntList encodeBinaryIntList) unaryUnit
  let encU := encodeProdList enc unaryUnit
  let encUT := encodeProdList encU unaryUnit
  have hxs : ComputableInPolyTime enc encodeBinaryIntList (fun p ↦ p.1.1) := pfst.comp pfst
  have hi : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hfstU : ComputableInPolyTime encU enc Prod.fst := pfst
  have hfstUT : ComputableInPolyTime encUT encU Prod.fst := pfst
  have hxsU := hfstU.comp hxs
  have hiU := hfstU.comp hi
  have hkU := hxsU.comp computableInPolyTime_rawNumVarsClamped
  have hxsUT := hfstUT.comp hxsU
  have hiUT := hfstUT.comp hiU
  have huUT : ComputableInPolyTime encUT unaryUnit (fun r ↦ r.1.2) := hfstUT.comp psnd
  have htUT : ComputableInPolyTime encUT unaryUnit Prod.snd := psnd
  have hdUT := psub (pbintL_len ((hxsUT.prodMk hiUT).comp computableInPolyTime_rawBasePolySlice))
    (pconst 1)
  have heUT := ((hfstUT.comp hfstU).prodMk htUT).comp computableInPolyTime_effExp
  have hcond := (ple heUT huUT).and (plt huUT (padd heUT hdUT))
  have hterm := ComputableInPolyTime.ite hcond
    ((((hxsUT.prodMk hiUT).prodMk htUT).prodMk (psub huUT heUT)).comp
      computableInPolyTime_rawTermCoeff) (pconst 0)
  have hsumU := (computableInPolyTime_build_intList (padd hkU (pconst 1)) hterm).comp
    computableInPolyTime_binaryIntList_sum
  exact (computableInPolyTime_build_intList
    ((hxs.prodMk hi).comp computableInPolyTime_rawDegBound) hsumU).of_eq
    fun ⟨⟨_, _⟩, _⟩ ↦ by dsimp only [evalCoeffList, Function.comp_apply]

/-- `checkExpSystemSolRaw` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_checkExpSystemSolRaw :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList encodeBinaryIntList) encodeBool
      (fun p ↦ checkExpSystemSolRaw p.1 p.2) := by
  let enc := encodeProdList encodeBinaryIntList encodeBinaryIntList
  let encI := encodeProdList enc unaryUnit
  have hxs : ComputableInPolyTime enc encodeBinaryIntList Prod.fst := pfst
  have hzs : ComputableInPolyTime enc encodeBinaryIntList Prod.snd := psnd
  have hfstI : ComputableInPolyTime encI enc Prod.fst := pfst
  have hiI : ComputableInPolyTime encI unaryUnit Prod.snd := psnd
  have hzsLenZ := ((pbintL_len hzs).comp
    computableInPolyTime_unaryUnit_to_binaryNat).comp computableInPolyTime_int_ofNat
  have hlenEq := pbint_eq hzsLenZ (pbintL_getD hxs (pconst 1))
  have hs := hxs.comp computableInPolyTime_rawNumEqs
  have hP := ((hfstI.comp hxs).prodMk hiI).comp computableInPolyTime_rawBasePolySlice
  have hG := computableInPolyTime_evalCoeffList
  have hall := hs.forall_lt ((hP.prodMk hG).comp computableInPolyTime_polyPseudoDivIsZero)
  exact (hlenEq.and hall).of_eq fun ⟨_, _⟩ ↦ by rw [checkExpSystemSolRaw_def]; rfl

/-- **Lemma 3.1 (`le:check-sol`, Polynomial-Time Complexity)**: checking whether a candidate
exponent vector `zs` solves `inp : RawExpSystemInput` runs in deterministic polynomial time in
`(encodeRawExpSystem inp).length + (encodeBinaryIntList zs).length`. -/
theorem computableInPolyTime_checkExpSystemSol :
    ComputableInPolyTime (encodeProdList encodeRawExpSystem encodeBinaryIntList) encodeBool
      (fun p ↦ checkExpSystemSol p.1 p.2) := by
  let enc := encodeProdList encodeRawExpSystem encodeBinaryIntList
  have hinp : ComputableInPolyTime enc encodeRawExpSystem Prod.fst := pfst
  have hzs : ComputableInPolyTime enc encodeBinaryIntList Prod.snd := psnd
  have htoInt : ComputableInPolyTime encodeRawExpSystem encodeBinaryIntList
      RawExpSystemInput.toIntList :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  exact (((hinp.comp htoInt).prodMk hzs).comp computableInPolyTime_checkExpSystemSolRaw).of_eq
    fun ⟨_, _⟩ ↦ rfl

private lemma ofCoeffList_evalCoeffList_eq {d m D : ℕ} (e : ℕ → ℕ) (c : ℕ → ℕ → ℤ)
    (he : ∀ t < m, e t + d ≤ D) :
    ofCoeffList ((List.range D).map fun u ↦
      ((List.range m).map fun t ↦
        if e t ≤ u && u < e t + d then c t (u - e t) else 0).sum) =
      ∑ t ∈ Finset.range m, (∑ h ∈ Finset.range d, Polynomial.monomial h (c t h)) * X ^ (e t) := by
  have hlist_sum : ∀ (n : ℕ) (f : ℕ → ℤ),
      ((List.range n).map f).sum = ∑ t ∈ Finset.range n, f t := fun n f ↦ by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  ext u
  rw [coeff_ofCoeffList, finsetSum_coeff]
  by_cases hu : u < D
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
      Option.map_some, Option.getD_some, hlist_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [coeff_mul_X_pow', finsetSum_coeff]
    by_cases het : e t ≤ u
    · by_cases hlt : u < e t + d
      · simp only [het, hlt, decide_true, Bool.and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (u - e t)
          (fun h _ hne ↦ by
            rw [coeff_monomial_apply]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne)
          (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm), coeff_monomial_apply]
        simp only [↓reduceIte]
      · simp only [het, hlt, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
        exact (Finset.sum_eq_zero fun h hh ↦ by
          rw [coeff_monomial_apply]
          exact ite_eq_right_iff.mpr fun _ ↦ by have := Finset.mem_range.mp hh; omega).symm
    · simp [het]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    symm
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have htd := he t (Finset.mem_range.mp ht)
    rw [coeff_mul_X_pow']
    split_ifs with het
    · rw [finsetSum_coeff]
      exact Finset.sum_eq_zero fun h hh ↦ by
        rw [coeff_monomial_apply]
        exact ite_eq_right_iff.mpr fun _ ↦ by have := Finset.mem_range.mp hh; omega
    · rfl

private lemma cleared_num_natAbs_le_two_pow {D L : ℕ} {q : ℚ} (hdvd : q.den ∣ D)
    (hD : D ≤ 2 ^ L) (hq : ratBitSize q ≤ (L : ℝ)) :
    ((D : ℚ) * q).num.natAbs ≤ 2 ^ (2 * L) := by
  rcases hdvd with ⟨m, rfl⟩
  have hmul : ((q.den * m : ℕ) : ℚ) * q = ((m * q.num : ℤ) : ℚ) := by
    have h1 : (q.den : ℚ) * q = q.num := by rw [mul_comm]; exact Rat.mul_den_eq_num q
    calc ((q.den * m : ℕ) : ℚ) * q = (m : ℚ) * ((q.den : ℚ) * q) := by push_cast; ring
      _ = ((m * q.num : ℤ) : ℚ) := by rw [h1]; push_cast; ring
  rw [hmul, Rat.num_intCast, Int.natAbs_mul, Int.natAbs_natCast]
  have hlog : Real.logb 2 ((q.num.natAbs : ℝ) + 1) ≤ (L : ℝ) := by
    have hd : 0 ≤ Real.logb 2 ((q.den : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.le_add_left 1 q.den)
    linarith [ratBitSize_def q]
  have hlt : (q.num.natAbs : ℝ) + 1 ≤ ((2 ^ L : ℕ) : ℝ) := by
    calc (q.num.natAbs : ℝ) + 1
        = (2 : ℝ) ^ Real.logb 2 ((q.num.natAbs : ℝ) + 1) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      _ = ((2 ^ L : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  have hm : m ≤ 2 ^ L := (Nat.le_mul_of_pos_left m q.pos).trans hD
  have hn : q.num.natAbs ≤ 2 ^ L :=
    (by exact_mod_cast (show (q.num.natAbs : ℝ) < ((2 ^ L : ℕ) : ℝ) by linarith) :
      q.num.natAbs < 2 ^ L).le
  exact (Nat.mul_le_mul hm hn).trans_eq (by rw [← pow_add, two_mul])

/-- **Lemma 3.1 (`le:check-sol`, Exactness on General Candidate Lists)**: for every valid encoding
`inp.Encodes E` (`E : ExpSystem s k`) and candidate integer list `zs : List ℤ`,
`checkExpSystemSol inp zs = true` if and only if `zs.length = k` and `j ↦ zs.getD j.1 0` solves `E`.
-/
theorem checkExpSystemSol_eq_true_iff_list {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) (zs : List ℤ) :
    checkExpSystemSol inp zs = true ↔
      zs.length = k ∧ E.IsSolution (fun j : Fin k ↦ zs.getD j.1 0) := by
  have hx1 : inp.toIntList.getD 1 0 = (k : ℤ) := by rcases henc with ⟨_, rfl, _, _, _⟩; rfl
  rw [checkExpSystemSol, checkExpSystemSolRaw_def, hx1, Bool.and_eq_true, decide_eq_true_eq,
    Nat.cast_inj, rawNumEqs_eq_of_encodes henc, List.all_eq_true]
  refine and_congr_right fun hlen ↦ ?_
  let z : Fin k → ℤ := fun j ↦ zs.getD j.1 0
  have hzs_eq : zs = List.ofFn z :=
    List.ext_getElem (by simp [hlen]) fun j hj _ ↦ by
      simp [z, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  change (∀ x ∈ List.range s, polyPseudoDivIsZero (rawBasePolySlice inp.toIntList x)
      (evalCoeffList inp.toIntList zs x) = true) ↔ E.IsSolution z
  rw [hzs_eq, isSolution_iff_forall_aeval_shiftedEvalPoly_eq_zero]
  have hrange : (∀ x ∈ List.range s, polyPseudoDivIsZero (rawBasePolySlice inp.toIntList x)
      (evalCoeffList inp.toIntList (List.ofFn z) x) = true) ↔
      ∀ i : Fin s, polyPseudoDivIsZero (rawBasePolySlice inp.toIntList i.1)
        (evalCoeffList inp.toIntList (List.ofFn z) i.1) = true :=
    ⟨fun h i ↦ h i.1 (List.mem_range.mpr i.2), fun h x hx ↦ h ⟨x, List.mem_range.mp hx⟩⟩
  rw [hrange]; refine forall_congr' fun i ↦ ?_
  have hs : 0 < s := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact i.elim0)
  set xs := inp.toIntList
  let d := (minpoly ℚ (E.base i)).natDegree
  have hk_eq : rawNumVarsClamped xs = k := rawNumVarsClamped_eq_of_encodes henc hs
  have hslice := rawBasePolySlice_eq_of_encodes henc i
  have hd_slice : (rawBasePolySlice xs i.1).length - 1 = d := by
    rw [hslice, List.length_map, List.length_range, Nat.add_sub_cancel,
      TauCeti.natDegree_primitiveMinpoly]
  have hdiv_iff : polyPseudoDivIsZero (rawBasePolySlice xs i.1)
      (evalCoeffList xs (List.ofFn z) i.1) = true ↔
      aeval (E.base i) (ofCoeffList (evalCoeffList xs (List.ofFn z) i.1)) = 0 := by
    rw [hslice]; exact polyPseudoDivIsZero_eq_true_iff_aeval (E.base i) _
  let es := rawExpList (List.ofFn z)
  have hes_len : es.length = k + 1 := by simp [es, rawExpList]
  have he_deg : ∀ t < k + 1, effExp xs (List.ofFn z) i.1 t + d ≤ rawDegBound xs i.1 := fun t _ ↦ by
    rw [effExp, rawDegBound, hd_slice, hk_eq]
    split_ifs with hn
    · have := Nat.mod_lt (es.getD t 0) (Nat.pos_of_ne_zero hn); dsimp only [es] at this; omega
    · have h : compExp es (rawGapCap xs i.1) t ≤ (k + 2) * rawGapCap xs i.1 :=
        (compExp_le es (rawGapCap xs i.1) t).trans_eq (by rw [hes_len])
      dsimp only [es] at h; omega
  let g : Fin (k + 1) → ℤ[X] := fun t ↦
    ∑ h ∈ Finset.range d, Polynomial.monomial h (rawTermCoeff xs i.1 t.1 h)
  have heval_poly : ofCoeffList (evalCoeffList xs (List.ofFn z) i.1) =
      ∑ t : Fin (k + 1), g t * X ^ (effExp xs (List.ofFn z) i.1 t.1) := by
    rw [evalCoeffList, hk_eq, hd_slice, ofCoeffList_evalCoeffList_eq _ _ he_deg,
      ← Fin.sum_univ_eq_sum_range]
  obtain ⟨hlhs_tc, hrhs_tc⟩ := rawTermCoeff_eq_of_encodes henc i
  have hg_lhs : ∀ j : Fin k, g j.castSucc = clearLhsPoly E i j := fun j ↦ by
    rw [clearLhsPoly_def]; symm
    refine Finset.sum_bij (fun (h : Fin d) _ ↦ h.1) (fun h _ ↦ Finset.mem_range.mpr h.2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun h hh ↦ ⟨⟨h, Finset.mem_range.mp hh⟩, Finset.mem_univ _, rfl⟩)
      fun h _ ↦ by rw [Fin.val_castSucc, hlhs_tc j h]
  have hg_rhs : g (Fin.last k) = -clearRhsPoly E i := by
    rw [clearRhsPoly_def, ← Finset.sum_neg_distrib]; symm
    refine Finset.sum_bij (fun (h : Fin d) _ ↦ h.1) (fun h _ ↦ Finset.mem_range.mpr h.2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun h hh ↦ ⟨⟨h, Finset.mem_range.mp hh⟩, Finset.mem_univ _, rfl⟩)
      fun h _ ↦ by rw [Fin.val_last, hrhs_tc h, map_neg]
  have hes_lhs : ∀ j : Fin k, es.getD j.1 0 = (z j - minExp z).toNat := fun j ↦ by
    have hj_len : j.1 < (List.ofFn z).length := by simp [j.2]
    have hj1 : j.1 < (List.ofFn z).length + 1 := by omega
    simp only [es, rawExpList, minExpList_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hj1, Option.map_some, Option.getD_some, hj_len,
      ↓reduceIte, List.getElem?_ofFn, j.2, ↓reduceDIte, Fin.eta]
    have := minExp_le_apply z j; omega
  have hes_rhs : es.getD k 0 = (-minExp z).toNat := by
    have hk1 : k < (List.ofFn z).length + 1 := by simp
    have hnk : ¬(k < (List.ofFn z).length) := by simp
    simp only [es, rawExpList, minExpList_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hk1, Option.map_some, Option.getD_some, hnk,
      ↓reduceIte]
    have := minExp_le_zero z; omega
  have hraw_poly : (∑ t : Fin (k + 1), g t * X ^ (es.getD t.1 0)) = shiftedEvalPoly E i z := by
    rw [Fin.sum_univ_castSucc, Fin.val_last, hg_rhs, hes_rhs, shiftedEvalPoly_def, sub_eq_add_neg,
      neg_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [hg_lhs j, Fin.val_castSucc, hes_lhs j]
  rw [hdiv_iff, heval_poly, ← hraw_poly]
  have hdet := @detectROUOrder_eq (E.base i) (Classical.dec _)
  dsimp only at hdet; rw [← hslice] at hdet
  by_cases hfin : IsOfFinOrder (E.base i)
  · have hpos : orderOf (E.base i) ≠ 0 := (orderOf_pos_iff.mpr hfin).ne'
    have hdet' : detectROUOrder (rawBasePolySlice xs i.1) = orderOf (E.base i) := by
      rw [hdet]; exact @ite_eq_left_of_eq_true _ _ (Classical.dec _) _ _ (eq_true hfin)
    have hsum_eq :
        aeval (E.base i) (∑ t : Fin (k + 1), g t * X ^ (effExp xs (List.ofFn z) i.1 t.1)) =
          aeval (E.base i) (∑ t : Fin (k + 1), g t * X ^ (es.getD t.1 0)) := by
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have heff : effExp xs (List.ofFn z) i.1 t.1 = (es.getD t.1 0) % orderOf (E.base i) := by
        rw [effExp, hdet', ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
      rw [heff, map_mul, map_mul, map_pow, map_pow, aeval_X]
      congr 1
      conv_rhs => rw [← Nat.div_add_mod (es.getD t.1 0) (orderOf (E.base i)), pow_add, pow_mul,
        pow_orderOf_eq_one, one_pow, one_mul]
    rw [hsum_eq]
  · have hdet' : detectROUOrder (rawBasePolySlice xs i.1) = 0 := by
      rw [hdet]; exact @ite_eq_right_of_eq_false _ _ (Classical.dec _) _ _ (eq_false hfin)
    have heff : ∀ t : Fin (k + 1),
        effExp xs (List.ofFn z) i.1 t.1 = compExp es (rawGapCap xs i.1) t.1 := fun t ↦ by
      rw [effExp, hdet', ite_eq_right_iff.mpr (by simp)]
    simp_rw [heff]
    set L := (encodeBinaryIntList xs).length
    have hL_unif : uniformSize E ≤ (L : ℝ) := by
      simpa [encodeRawExpSystem_def, xs, L] using uniformSize_le_length_encodeRawExpSystem henc
    have hbp_nn : ∀ i' : Fin s, 0 ≤ basePolyBitSize (E.base i') := fun i' ↦
      le_of_lt ((Nat.cast_nonneg _).trans_lt (natDegree_lt_basePolyBitSize (E.base i')))
    have hbp_sum_nn : 0 ≤ ∑ i' : Fin s, basePolyBitSize (E.base i') :=
      Finset.sum_nonneg fun i' _ ↦ hbp_nn i'
    have hfb_le_L : fixedBaseSize E ≤ (L : ℝ) := by linarith [uniformSize_def E]
    have hd_lt_L : d < L := by
      have h1 : (d : ℝ) < basePolyBitSize (E.base i) := natDegree_lt_basePolyBitSize (E.base i)
      have h2 : basePolyBitSize (E.base i) ≤ ∑ i' : Fin s, basePolyBitSize (E.base i') :=
        Finset.single_le_sum (fun i' _ ↦ hbp_nn i') (Finset.mem_univ i)
      exact_mod_cast (show (d : ℝ) < (L : ℝ) by
        linarith [uniformSize_def E, zero_le_fixedBaseSize E])
    have hk_lt_pow : k < 2 ^ L := by
      have hget_le : (xs.getD 1 0).natAbs ≤ (xs.map Int.natAbs).sum := by
        by_cases h1 : 1 < xs.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
          exact List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
            (List.mem_map.mpr ⟨xs[1], List.getElem_mem h1, rfl⟩)
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : xs.length ≤ 1)]
      rw [hx1, Int.natAbs_natCast] at hget_le
      exact hget_le.trans_lt (intList_abs_sum_lt_two_pow xs)
    have hB_supp : d * (k + 1) ≤ 2 ^ (3 * L + 2) := by
      have hd2 : d ≤ 2 ^ L := (hd_lt_L.trans (Nat.lt_two_pow_self (n := L))).le
      calc d * (k + 1) ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hd2 hk_lt_pow
        _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ (3 * L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hD_le : eqDenomProd E i ≤ 2 ^ L := by
      have h1 := (eqDenomProd_lt_two_rpow_uniformSize E i).trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL_unif)
      rw [Real.rpow_natCast] at h1
      exact (by exact_mod_cast h1 : eqDenomProd E i < 2 ^ L).le
    have heq_fb : (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i)).natDegree,
        ratBitSize (E.lhsCoord i j h)) +
        ∑ h : Fin (minpoly ℚ (E.base i)).natDegree, ratBitSize (E.rhsCoord i h) ≤ (L : ℝ) := by
      refine le_trans ?_ hfb_le_L; rw [fixedBaseSize_def]
      exact Finset.single_le_sum
        (f := fun i' : Fin s ↦
          (∑ j : Fin k, ∑ h : Fin (minpoly ℚ (E.base i')).natDegree,
              ratBitSize (E.lhsCoord i' j h)) +
            ∑ h : Fin (minpoly ℚ (E.base i')).natDegree, ratBitSize (E.rhsCoord i' h))
        (fun i' _ ↦ add_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            zero_le_one.trans (one_le_ratBitSize _))
          (Finset.sum_nonneg fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _)))
        (Finset.mem_univ i)
    have hg_deg : ∀ t : Fin (k + 1), g t = 0 ∨ (g t).natDegree < d := fun t ↦ by
      by_cases h0 : g t = 0
      · exact Or.inl h0
      · refine Or.inr (lt_of_not_ge fun hge ↦ leadingCoeff_ne_zero.mpr h0 ?_)
        rw [Polynomial.leadingCoeff, finsetSum_coeff]
        exact Finset.sum_eq_zero fun h hh ↦ by
          rw [coeff_monomial_apply]
          exact ite_eq_right_iff.mpr fun _ ↦ by have := Finset.mem_range.mp hh; omega
    have hB_max : ∀ (t : Fin (k + 1)) (n : ℕ),
        ((g t).coeff n).natAbs * (k + 1) ≤ 2 ^ (3 * L + 2) := fun t n ↦ by
      have hc_le : ((g t).coeff n).natAbs ≤ 2 ^ (2 * L) := by
        rw [finsetSum_coeff]
        by_cases hn : n < d
        · rw [Finset.sum_eq_single n
            (fun h _ hne ↦ by
              rw [coeff_monomial_apply]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne)
            (fun hm ↦ absurd (Finset.mem_range.mpr hn) hm), coeff_monomial_apply]
          simp only [↓reduceIte]
          let hfin_d : Fin (minpoly ℚ (E.base i)).natDegree := ⟨n, hn⟩
          by_cases ht : t.1 < k
          · let j : Fin k := ⟨t.1, ht⟩
            rw [hlhs_tc j hfin_d]
            have hdvd : (E.lhsCoord i j hfin_d).den ∣ eqDenomProd E i := by
              rw [eqDenomProd_def]; exact dvd_mul_of_dvd_left
                (dvd_trans
                  (Finset.dvd_prod_of_mem (fun h' ↦ (E.lhsCoord i j h').den)
                    (Finset.mem_univ hfin_d))
                  (Finset.dvd_prod_of_mem
                    (fun j' ↦ ∏ h' : Fin (minpoly ℚ (E.base i)).natDegree,
                      (E.lhsCoord i j' h').den) (Finset.mem_univ j))) _
            have hq : ratBitSize (E.lhsCoord i j hfin_d) ≤ (L : ℝ) := by
              have h1 := Finset.single_le_sum (f := fun h' ↦ ratBitSize (E.lhsCoord i j h'))
                (fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _)) (Finset.mem_univ hfin_d)
              have h2 := Finset.single_le_sum
                (f := fun j' ↦ ∑ h' : Fin (minpoly ℚ (E.base i)).natDegree,
                  ratBitSize (E.lhsCoord i j' h'))
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _))
                (Finset.mem_univ j)
              have h3 : 0 ≤ ∑ h' : Fin (minpoly ℚ (E.base i)).natDegree,
                  ratBitSize (E.rhsCoord i h') :=
                Finset.sum_nonneg fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _)
              linarith
            exact cleared_num_natAbs_le_two_pow hdvd hD_le hq
          · have htk : t.1 = k := by have := t.2; omega
            rw [htk, hrhs_tc hfin_d, Int.natAbs_neg]
            have hdvd : (E.rhsCoord i hfin_d).den ∣ eqDenomProd E i := by
              rw [eqDenomProd_def]; exact dvd_mul_of_dvd_right
                (Finset.dvd_prod_of_mem (fun h' ↦ (E.rhsCoord i h').den)
                  (Finset.mem_univ hfin_d)) _
            have hq : ratBitSize (E.rhsCoord i hfin_d) ≤ (L : ℝ) := by
              have h1 := Finset.single_le_sum (f := fun h' ↦ ratBitSize (E.rhsCoord i h'))
                (fun _ _ ↦ zero_le_one.trans (one_le_ratBitSize _)) (Finset.mem_univ hfin_d)
              have h2 : 0 ≤ ∑ j' : Fin k, ∑ h' : Fin (minpoly ℚ (E.base i)).natDegree,
                  ratBitSize (E.lhsCoord i j' h') :=
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  zero_le_one.trans (one_le_ratBitSize _)
              linarith
            exact cleared_num_natAbs_le_two_pow hdvd hD_le hq
        · rw [Finset.sum_eq_zero fun h hh ↦ by
            rw [coeff_monomial_apply]
            exact ite_eq_right_iff.mpr fun _ ↦ by have := Finset.mem_range.mp hh; omega]
          simp
      calc ((g t).coeff n).natAbs * (k + 1) ≤ 2 ^ (2 * L) * 2 ^ L := Nat.mul_le_mul hc_le hk_lt_pow
        _ = 2 ^ (3 * L) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ (3 * L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hgap_eq : rawGapCap xs i.1 = d + 16 * d ^ 3 * (2 * (3 * L + 2) + 2) := by
      rw [rawGapCap, hd_slice]
    rw [hgap_eq]
    exact aeval_sum_compExp_eq_zero_iff (E.base_ne_zero i) hfin rfl g hg_deg hB_supp hB_max es
      hes_len

/-- **Lemma 3.1 (`le:check-sol`, Exactness on `Fin k → ℤ`)**: for every valid encoding
`inp.Encodes E` (`E : ExpSystem s k`) and candidate exponent vector `z : Fin k → ℤ`,
`checkExpSystemSol inp (List.ofFn z) = true ↔ E.IsSolution z`. -/
theorem checkExpSystemSol_eq_true_iff {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) (z : Fin k → ℤ) :
    checkExpSystemSol inp (List.ofFn z) = true ↔ E.IsSolution z := by
  rw [checkExpSystemSol_eq_true_iff_list henc]
  simp only [List.length_ofFn, true_and]
  have hget : (fun j : Fin k ↦ (List.ofFn z).getD j.1 0) = z := by
    ext j; simp [List.getD_eq_getElem?_getD]
  rw [hget]

end Papers.arxiv_2210_00086

end
