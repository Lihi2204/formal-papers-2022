module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Chistov, Ruslan Magdiev, "Geodesic
   words in central extension of the Klein bottle group", arXiv:2204.07383 (v1),
   https://arxiv.org/abs/2204.07383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Rotate
public import Papers.arxiv_2204_07383.Contours

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Closed-Form Word Length, Standard Representatives, Dead-End Freeness, and Geodesic Continuations

This module establishes the closed-form word-length formula, parity-column decomposition of all
geodesic words, standard geodesic languages, cyclic-shift characterization of central-fiber
geodesics, absence of dead-end elements, and geodesic continuation classification for the central
extension $cK$ (`CentralKleinGroup`) of the Klein bottle group studied by Oleg Chistov and Ruslan
Magdiev (`arXiv:2204.07383v1`), formalized unconditionally under standard Lean axioms.

## Main declarations

* `ckWordLengthFormula`, `wordLength_ckSymmGenSet_eq`, `wordLength_centralKleinGroup_eq`:
  universal closed-form word length on $cK$, equal to $|m|$ when $k = 0 \land n = 0$ and to
  $|k + m| + |k| + (\text{if } n = 0 \text{ then } 2 \text{ else } |n|)$ otherwise.
* `signedBoolSum`, `horizLetters`, `evenVertLetters`, `oddVertLetters`,
  `ckGenerators_isGeodesic_iff_parityDecomposition`: exact parity-column coordinate invariants and
  complete characterization of all geodesic words representing every $(k, m, n) \in \mathbb{Z}^3$.
* `rawStandardWord`, `standardWordNonneg`, `standardWord`, `prefixClosedStandardWord`,
  `ckStandardLanguage`, `ckStandardFreeLanguage`, `ckReflectedStandardLanguage`,
  `ckFullStandardLanguage`, `ckFullStandardFreeLanguage`, `isGeodesic_standardWordNonneg`,
  `isGeodesic_standardWord`, `ckStandardLanguage_isGeodesic`, `ckFullStandardLanguage_isGeodesic`,
  `exists_strictPrefix_ckFullStandardLanguage`: standard representatives, free-reduction repair at
  $(0, m, 0)$, full-group standard languages, geodesicity, and strict-prefix closure.
* `paperLoopWord`, `ckLoopWord`, `eval_paperLoopWord_eq_neg`, `eval_paperLoopWord_ne_ckT_zpow`,
  `isGeodesic_ckT_zero_iff`, `isGeodesic_ckT_zpow_iff_cyclicShift`,
  `not_exists_geodesic_ckT_zpow_end_b_inv_of_pos`, `not_isDeadEndElement_ckT_zpow`,
  `not_isDeadEndElement_of_prefix_geodesic_ckT_zpow`: complete cyclic-shift characterization of
  geodesic representatives of $\{a, b\}^k = (k, 0, 0)$ and dead-end-freeness of their prefixes.
* `not_isDeadEndElement_of_n_zero_or_one`, `not_isDeadEndElement_of_m_zero`,
  `not_isDeadEndElement_of_k_neg_abs_le_m`, `not_isDeadEndElement_of_k_neg_abs_ge_m`,
  `not_isDeadEndElement_of_k_pos_m_pos`, `not_isDeadEndElement_centralKleinGroup`,
  `not_groupIsDeadEnd_centralKleinGroup`, `not_isDeadEndWord_centralKleinGroup`: casewise lemmas and
  global absence of dead-end elements and dead-end words in $cK$.
* `forall_isGeodesic_append_singleton_iff`, `isGeodesic_append_of_k_neg_gt_m`,
  `isGeodesic_append_of_k_neg_le_m_even`, `isGeodesic_append_of_k_neg_le_m_odd`,
  `isGeodesic_append_of_k_pos`, `not_isGeodesic_append_a_of_n_zero_k_ne_zero`,
  `counterexample_branch1_n_zero`, `counterexample_branch2_n_zero`,
  `counterexample_branch4_n_zero`, `counterexample_branch3_neg_n`,
  `counterexample_branch4_neg_m`: geodesic continuation theorems and sharp boundary counterexamples.

## Source correspondence

Corresponds to `main.tex`:
* Section 2, Theorem 1 (lines 140–141) and Subsection 5.1, Lemmas 5.5–5.9 (lines 343–390, including
  `\label{lol}`): absence of dead-end elements in $cK$ (`not_isDeadEndElement_centralKleinGroup`,
  `not_groupIsDeadEnd_centralKleinGroup`, `not_isDeadEndElement_of_n_zero_or_one`,
  `not_isDeadEndElement_of_m_zero`, `not_isDeadEndElement_of_k_neg_abs_le_m`,
  `not_isDeadEndElement_of_k_neg_abs_ge_m`, `not_isDeadEndElement_of_k_pos_m_pos`).
* Section 2, Theorem 3 (lines 150–166) and Subsection 5.2, Theorem 5.12 (lines 416–458): geodesic
  continuation classification (`isGeodesic_append_of_k_neg_gt_m`,
  `isGeodesic_append_of_k_neg_le_m_even`, `isGeodesic_append_of_k_neg_le_m_odd`,
  `isGeodesic_append_of_k_pos`).
* Subsection 5.1, Definitions & Proposition 5.10 (lines 328–332 and 392–402): standard
  representatives $b^{k+m} a b^k a^{n-1}$ and geodesicity of $St(cK, \{a, b\})$ (`rawStandardWord`,
  `standardWordNonneg`, `standardWord`, `prefixClosedStandardWord`, `ckStandardLanguage`,
  `ckStandardFreeLanguage`, `ckFullStandardLanguage`, `ckStandardLanguage_isGeodesic`,
  `ckFullStandardLanguage_isGeodesic`, `exists_strictPrefix_ckFullStandardLanguage`).
* Subsection 5.1, Lemma 5.4 & Corollary (lines 333–341): cyclic-shift classification of geodesic
  representatives of $(k, 0, 0)$ (`isGeodesic_ckT_zpow_iff_cyclicShift`,
  `not_exists_geodesic_ckT_zpow_end_b_inv_of_pos`, `not_isDeadEndElement_ckT_zpow`,
  `not_isDeadEndElement_of_prefix_geodesic_ckT_zpow`).
-/

@[expose] public section

namespace Papers.arxiv_2204_07383

/-! ### Closed-Form Word Length Formula and Normal-Form Generator Steps -/

/-- Exact closed-form word length on `CKNormalForm` with respect to $\{a, a^{-1}, b, b^{-1}\}$:
$|m|$ when $k = 0 \land n = 0$, and $|k + m| + |k| + (\text{if } n = 0 \text{ then } 2 \text{ else }
|n|)$ otherwise. -/
def ckWordLengthFormula (x : CKNormalForm) : ℕ :=
  if x.k = 0 ∧ x.n = 0 then x.m.natAbs
  else (x.k + x.m).natAbs + x.k.natAbs + if x.n = 0 then 2 else x.n.natAbs

theorem ckWordLengthFormula_def (x : CKNormalForm) :
    ckWordLengthFormula x = if x.k = 0 ∧ x.n = 0 then x.m.natAbs
      else (x.k + x.m).natAbs + x.k.natAbs + if x.n = 0 then 2 else x.n.natAbs := rfl

@[simp, grind =] theorem ckWordLengthFormula_one : ckWordLengthFormula 1 = 0 := rfl
@[simp, grind =] theorem ckWordLengthFormula_zero_zero (m : ℤ) :
    ckWordLengthFormula ⟨0, m, 0⟩ = m.natAbs := by simp [ckWordLengthFormula_def]

theorem ckWordLengthFormula_of_n_zero {k : ℤ} (hk : k ≠ 0) (m : ℤ) :
    ckWordLengthFormula ⟨k, m, 0⟩ = (k + m).natAbs + k.natAbs + 2 := by
  simp [ckWordLengthFormula_def, hk]

theorem ckWordLengthFormula_of_n_ne_zero (k m : ℤ) {n : ℤ} (hn : n ≠ 0) :
    ckWordLengthFormula ⟨k, m, n⟩ = (k + m).natAbs + k.natAbs + n.natAbs := by
  simp [ckWordLengthFormula_def, hn]

/-- Monotone-rectangle simplification: when $k < 0$, $|k| \le m$, and $1 \le n$,
`ckWordLengthFormula ⟨k, m, n⟩ = (m + n).natAbs`. -/
theorem ckWordLengthFormula_of_k_neg_abs_le_m {k m n : ℤ} (hk : k < 0) (hkm : |k| ≤ m)
    (hn : 1 ≤ n) : ckWordLengthFormula ⟨k, m, n⟩ = (m + n).natAbs := by
  rw [ckWordLengthFormula_of_n_ne_zero k m (by omega)]
  have habs : |k| = -k := abs_of_neg hk; omega

/-- `ckWordLengthFormula` is invariant under $(k, m, n) \mapsto (k, m, -n)$. -/
@[simp, grind =] theorem ckWordLengthFormula_negNAut (x : CKNormalForm) :
    ckWordLengthFormula (CKNormalForm.negNAut x) = ckWordLengthFormula x := by
  change ckWordLengthFormula ⟨x.k, x.m, -x.n⟩ = ckWordLengthFormula x
  simp [ckWordLengthFormula_def]

/-- `ckWordLengthFormula` is invariant under $(k, m, n) \mapsto (-k, -m, -n)$. -/
@[simp, grind =] theorem ckWordLengthFormula_negAllAut (x : CKNormalForm) :
    ckWordLengthFormula (CKNormalForm.negAllAut x) = ckWordLengthFormula x := by
  change ckWordLengthFormula ⟨-x.k, -x.m, -x.n⟩ = ckWordLengthFormula x
  have hsum : (-x.k + -x.m).natAbs = (x.k + x.m).natAbs := by rw [← neg_add, Int.natAbs_neg]
  simp [ckWordLengthFormula_def, hsum]

/-- `ckWordLengthFormula` is invariant under group inversion on `CKNormalForm`. -/
@[simp, grind =] theorem ckWordLengthFormula_inv (x : CKNormalForm) :
    ckWordLengthFormula x⁻¹ = ckWordLengthFormula x := by
  rcases x with ⟨k, m, n⟩
  by_cases hev : Even n
  · have hsum : (-k + -m).natAbs = (k + m).natAbs := by rw [← neg_add, Int.natAbs_neg]
    simp [ckWordLengthFormula_def, hev, hsum]
  · have hn0 : n ≠ 0 := fun h0 ↦ hev (h0 ▸ ⟨0, rfl⟩)
    have hinv : (⟨k, m, n⟩ : CKNormalForm)⁻¹ = ⟨-k - m, m, -n⟩ := by ext <;> simp [hev]
    rw [hinv, ckWordLengthFormula_of_n_ne_zero _ _ (neg_ne_zero.mpr hn0),
      ckWordLengthFormula_of_n_ne_zero _ _ hn0]; omega

private lemma mul_genA_pos (k m n : ℤ) :
    (⟨k, m, n⟩ : CKNormalForm) * ⟨0, 0, 1⟩ = ⟨k, m, n + 1⟩ := by ext <;> simp
private lemma mul_genA_neg (k m n : ℤ) :
    (⟨k, m, n⟩ : CKNormalForm) * ⟨0, 0, -1⟩ = ⟨k, m, n - 1⟩ := by ext <;> simp [sub_eq_add_neg]

private lemma mul_genB_pos (k m n : ℤ) : (⟨k, m, n⟩ : CKNormalForm) * ⟨0, 1, 0⟩ =
    if Even n then ⟨k, m + 1, n⟩ else ⟨k + 1, m - 1, n⟩ := by
  split_ifs with hev <;> ext <;> simp [int_emod_two_eq_ite, hev, sub_eq_add_neg]
private lemma mul_genB_neg (k m n : ℤ) : (⟨k, m, n⟩ : CKNormalForm) * ⟨0, -1, 0⟩ =
    if Even n then ⟨k, m - 1, n⟩ else ⟨k - 1, m + 1, n⟩ := by
  split_ifs with hev <;> ext <;> simp [int_emod_two_eq_ite, hev, sub_eq_add_neg]

private lemma ckLetter_a_true : ckLetter (.a, true) = ckA := rfl
private lemma ckLetter_a_false : ckLetter (.a, false) = ckA⁻¹ := rfl
private lemma ckLetter_b_true : ckLetter (.b, true) = ckB := rfl
private lemma ckLetter_b_false : ckLetter (.b, false) = ckB⁻¹ := rfl

private lemma ckNormalFormEquiv_ckLetter : ∀ p : Gen × Bool,
    ckNormalFormEquiv (ckLetter p) =
      match p with
      | (.a, true) => ⟨0, 0, 1⟩ | (.a, false) => ⟨0, 0, -1⟩
      | (.b, true) => ⟨0, 1, 0⟩ | (.b, false) => ⟨0, -1, 0⟩
  | (.a, true) => ckNormalFormEquiv_ckA
  | (.a, false) => by rw [ckLetter_a_false, map_inv, ckNormalFormEquiv_ckA]; decide
  | (.b, true) => ckNormalFormEquiv_ckB
  | (.b, false) => by rw [ckLetter_b_false, map_inv, ckNormalFormEquiv_ckB]; decide

/-! ### Parity-Column Decomposition and Lower Bound -/

/-- Signed integer sum of a boolean sign list (`true ↦ 1`, `false ↦ -1`). -/
def signedBoolSum : List Bool → ℤ
  | [] => 0
  | true :: tl => 1 + signedBoolSum tl
  | false :: tl => -1 + signedBoolSum tl

@[simp, grind =] theorem signedBoolSum_nil : signedBoolSum [] = 0 := rfl
@[simp, grind =] theorem signedBoolSum_cons_true (tl : List Bool) :
    signedBoolSum (true :: tl) = 1 + signedBoolSum tl := rfl
@[simp, grind =] theorem signedBoolSum_cons_false (tl : List Bool) :
    signedBoolSum (false :: tl) = -1 + signedBoolSum tl := rfl

@[simp, grind =] theorem signedBoolSum_append (l₁ l₂ : List Bool) :
    signedBoolSum (l₁ ++ l₂) = signedBoolSum l₁ + signedBoolSum l₂ := by
  induction l₁ with
  | nil => simp
  | cons b tl ih => cases b <;> simp [ih, add_assoc]

@[simp, grind =] theorem signedBoolSum_replicate (n : ℕ) (b : Bool) :
    signedBoolSum (List.replicate n b) = if b then (n : ℤ) else -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => cases b <;> simp [List.replicate_succ, ih]; ring

/-- Triangle inequality `|signedBoolSum L| ≤ L.length` for any boolean sign list. -/
theorem natAbs_signedBoolSum_le_length (L : List Bool) :
    (signedBoolSum L).natAbs ≤ L.length := by
  induction L with
  | nil => simp
  | cons b tl ih =>
    cases b <;> simp only [signedBoolSum_cons_true, signedBoolSum_cons_false, List.length_cons] <;>
      omega

/-- Every boolean sign list with zero signed sum has even length. -/
theorem even_length_of_signedBoolSum_eq_zero {L : List Bool} (h0 : signedBoolSum L = 0) :
    Even L.length := by
  have hmod : ∀ M : List Bool, (signedBoolSum M + (M.length : ℤ)) % 2 = 0 := fun M ↦ by
    induction M with
    | nil => rfl
    | cons b tl ih =>
      cases b <;> simp only [signedBoolSum_cons_true, signedBoolSum_cons_false, List.length_cons,
        Nat.cast_add, Nat.cast_one] <;> omega
  have hm := hmod L
  exact ⟨L.length / 2, by omega⟩

/-- Equality `|signedBoolSum L| = L.length` holds if and only if all entries of `L` share a uniform
sign matching `0 ≤ signedBoolSum L`. -/
theorem natAbs_signedBoolSum_eq_length_iff (L : List Bool) :
    (signedBoolSum L).natAbs = L.length ↔
      L = List.replicate (signedBoolSum L).natAbs (decide (0 ≤ signedBoolSum L)) := by
  constructor
  · induction L with
    | nil => intro _; rfl
    | cons b tl ih =>
      intro heq
      have hle := natAbs_signedBoolSum_le_length tl
      cases b
      · rw [signedBoolSum_cons_false, List.length_cons] at heq
        rw [signedBoolSum_cons_false]
        have htl_nonpos : signedBoolSum tl ≤ 0 := by omega
        have htl_eq : (signedBoolSum tl).natAbs = tl.length := by omega
        have hsum_neg : ¬ (0 ≤ -1 + signedBoolSum tl) := by omega
        rw [heq, decide_eq_false hsum_neg, List.replicate_succ, List.cons.injEq]
        refine ⟨rfl, (ih htl_eq).trans ?_⟩
        rw [htl_eq]
        rcases eq_or_lt_of_le htl_nonpos with hzero | hlt
        · have hlen0 : tl.length = 0 := by rw [← htl_eq, hzero]; rfl
          simp [hlen0]
        · rw [decide_eq_false (by omega)]
      · rw [signedBoolSum_cons_true, List.length_cons] at heq
        rw [signedBoolSum_cons_true]
        have htl_nonneg : 0 ≤ signedBoolSum tl := by omega
        have htl_eq : (signedBoolSum tl).natAbs = tl.length := by omega
        have hsum_nonneg : 0 ≤ 1 + signedBoolSum tl := by omega
        rw [heq, decide_eq_true hsum_nonneg, List.replicate_succ, List.cons.injEq]
        exact ⟨rfl, (ih htl_eq).trans (by rw [htl_eq, decide_eq_true htl_nonneg])⟩
  · intro hL; simpa using (congrArg List.length hL).symm

/-- Signs of all horizontal (`Gen.a`) letters in `w` in left-to-right order. -/
def horizLetters : List (Gen × Bool) → List Bool
  | [] => []
  | (.a, s) :: tl => s :: horizLetters tl
  | (.b, _) :: tl => horizLetters tl

/-- Signs of vertical (`Gen.b`) letters in `w` occurring at columns sharing the starting parity
`evenCol = true` (even horizontal coordinate when started at `0`). -/
def evenVertLetters : Bool → List (Gen × Bool) → List Bool
  | _, [] => []
  | evenCol, (.a, _) :: tl => evenVertLetters (!evenCol) tl
  | true, (.b, s) :: tl => s :: evenVertLetters true tl
  | false, (.b, _) :: tl => evenVertLetters false tl

/-- Signs of vertical (`Gen.b`) letters in `w` occurring at columns opposite to `evenCol = true`
(odd horizontal coordinate when started at `0`). -/
def oddVertLetters : Bool → List (Gen × Bool) → List Bool
  | _, [] => []
  | evenCol, (.a, _) :: tl => oddVertLetters (!evenCol) tl
  | true, (.b, _) :: tl => oddVertLetters true tl
  | false, (.b, s) :: tl => s :: oddVertLetters false tl

@[simp, grind =] theorem horizLetters_nil : horizLetters [] = [] := rfl
@[simp, grind =] theorem evenVertLetters_nil (c : Bool) : evenVertLetters c [] = [] := rfl
@[simp, grind =] theorem oddVertLetters_nil (c : Bool) : oddVertLetters c [] = [] := rfl
@[simp, grind =] theorem evenVertLetters_cons_a (c s : Bool) (tl : List (Gen × Bool)) :
    evenVertLetters c ((.a, s) :: tl) = evenVertLetters (!c) tl := rfl
@[simp, grind =] theorem oddVertLetters_cons_a (c s : Bool) (tl : List (Gen × Bool)) :
    oddVertLetters c ((.a, s) :: tl) = oddVertLetters (!c) tl := rfl
@[simp, grind =] theorem evenVertLetters_true_cons_b (s : Bool) (tl : List (Gen × Bool)) :
    evenVertLetters true ((.b, s) :: tl) = s :: evenVertLetters true tl := rfl
@[simp, grind =] theorem evenVertLetters_false_cons_b (s : Bool) (tl : List (Gen × Bool)) :
    evenVertLetters false ((.b, s) :: tl) = evenVertLetters false tl := rfl
@[simp, grind =] theorem oddVertLetters_true_cons_b (s : Bool) (tl : List (Gen × Bool)) :
    oddVertLetters true ((.b, s) :: tl) = oddVertLetters true tl := rfl
@[simp, grind =] theorem oddVertLetters_false_cons_b (s : Bool) (tl : List (Gen × Bool)) :
    oddVertLetters false ((.b, s) :: tl) = s :: oddVertLetters false tl := rfl

@[simp, grind =] theorem horizLetters_append (w₁ w₂ : List (Gen × Bool)) :
    horizLetters (w₁ ++ w₂) = horizLetters w₁ ++ horizLetters w₂ := by
  induction w₁ with
  | nil => rfl
  | cons p tl ih => rcases p with ⟨_ | _, s⟩ <;> simp [horizLetters, ih]

/-- Every letter of `w` belongs to exactly one of `horizLetters`, `evenVertLetters`, or
`oddVertLetters`. -/
theorem length_eq_horiz_add_evenVert_add_oddVert (c : Bool) (w : List (Gen × Bool)) :
    w.length =
      (horizLetters w).length + (evenVertLetters c w).length + (oddVertLetters c w).length := by
  induction w generalizing c with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨_ | _, s⟩
    · simp only [List.length_cons, horizLetters, evenVertLetters_cons_a, oddVertLetters_cons_a]
      have h := ih (!c); omega
    · cases c
      · simp only [List.length_cons, horizLetters, evenVertLetters_false_cons_b,
          oddVertLetters_false_cons_b]
        have h := ih false; omega
      · simp only [List.length_cons, horizLetters, evenVertLetters_true_cons_b,
          oddVertLetters_true_cons_b]
        have h := ih true; omega

/-- If `w` contains no horizontal (`Gen.a`) letters, then `oddVertLetters true w` is empty. -/
theorem oddVertLetters_true_eq_nil_of_horizLetters_eq_nil {w : List (Gen × Bool)}
    (hh : horizLetters w = []) : oddVertLetters true w = [] := by
  induction w with
  | nil => rfl
  | cons p tl ih => match p with | (.a, _) => simp [horizLetters] at hh | (.b, _) => exact ih hh

private lemma decide_even_add_one (n : ℤ) : decide (Even (n + 1)) = !decide (Even n) := by
  by_cases hn : Even n
  · have hnot : ¬ Even (n + 1) := by
      rw [Int.even_add, show Even (1 : ℤ) ↔ False by decide]; simp [hn]
    simp [hn, hnot]
  · obtain ⟨q, hq⟩ := Int.not_even_iff_odd.mp hn
    have hev : Even (n + 1) := ⟨q + 1, by omega⟩; simp [hn, hev]

private lemma decide_even_sub_one (n : ℤ) : decide (Even (n - 1)) = !decide (Even n) := by
  by_cases hn : Even n
  · have hnot : ¬ Even (n - 1) := by
      rw [Int.even_sub, show Even (1 : ℤ) ↔ False by decide]; simp [hn]
    simp [hn, hnot]
  · obtain ⟨q, hq⟩ := Int.not_even_iff_odd.mp hn
    have hev : Even (n - 1) := ⟨q, by omega⟩; simp [hn, hev]

/-- Exact coordinate evolution of `(k + m, k, n)` along any signed word `w` starting from `x`. -/
theorem ckNormalForm_mul_ckEval_coords (x : CKNormalForm) (w : List (Gen × Bool)) :
    (x * ckNormalFormEquiv (ckEval w)).k + (x * ckNormalFormEquiv (ckEval w)).m =
        (x.k + x.m) + signedBoolSum (evenVertLetters (decide (Even x.n)) w) ∧
      (x * ckNormalFormEquiv (ckEval w)).k =
        x.k + signedBoolSum (oddVertLetters (decide (Even x.n)) w) ∧
      (x * ckNormalFormEquiv (ckEval w)).n =
        x.n + signedBoolSum (horizLetters w) := by
  induction w generalizing x with
  | nil => simp
  | cons p tl ih =>
    rcases x with ⟨k, m, n⟩
    dsimp only
    rw [ckEval_cons, map_mul, ← mul_assoc, ckNormalFormEquiv_ckLetter]
    rcases p with ⟨_ | _, _ | _⟩
    · rw [mul_genA_neg]
      have h := ih ⟨k, m, n - 1⟩; dsimp only at h
      rw [decide_even_sub_one] at h
      simp only [horizLetters, evenVertLetters_cons_a, oddVertLetters_cons_a,
        signedBoolSum_cons_false]
      exact ⟨h.1, h.2.1, by omega⟩
    · rw [mul_genA_pos]
      have h := ih ⟨k, m, n + 1⟩; dsimp only at h
      rw [decide_even_add_one] at h
      simp only [horizLetters, evenVertLetters_cons_a, oddVertLetters_cons_a,
        signedBoolSum_cons_true]
      exact ⟨h.1, h.2.1, by omega⟩
    · rw [mul_genB_neg]
      by_cases hev : Even n
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim, decide_eq_true hev]
        have h := ih ⟨k, m - 1, n⟩; dsimp only at h; rw [decide_eq_true hev] at h
        simp only [horizLetters, evenVertLetters_true_cons_b, oddVertLetters_true_cons_b,
          signedBoolSum_cons_false]
        exact ⟨by omega, h.2.1, h.2.2⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ (hev h).elim, decide_eq_false hev]
        have h := ih ⟨k - 1, m + 1, n⟩; dsimp only at h; rw [decide_eq_false hev] at h
        simp only [horizLetters, evenVertLetters_false_cons_b, oddVertLetters_false_cons_b,
          signedBoolSum_cons_false]
        exact ⟨by omega, by omega, h.2.2⟩
    · rw [mul_genB_pos]
      by_cases hev : Even n
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim, decide_eq_true hev]
        have h := ih ⟨k, m + 1, n⟩; dsimp only at h; rw [decide_eq_true hev] at h
        simp only [horizLetters, evenVertLetters_true_cons_b, oddVertLetters_true_cons_b,
          signedBoolSum_cons_true]
        exact ⟨by omega, h.2.1, h.2.2⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ (hev h).elim, decide_eq_false hev]
        have h := ih ⟨k + 1, m - 1, n⟩; dsimp only at h; rw [decide_eq_false hev] at h
        simp only [horizLetters, evenVertLetters_false_cons_b, oddVertLetters_false_cons_b,
          signedBoolSum_cons_true]
        exact ⟨by omega, by omega, h.2.2⟩

/-- Normal-form coordinates of `ckEval w` expressed as signed sums of `evenVertLetters`,
`oddVertLetters`, and `horizLetters`. -/
theorem ckNormalForm_ckEval_coords (w : List (Gen × Bool)) :
    (ckNormalFormEquiv (ckEval w)).k + (ckNormalFormEquiv (ckEval w)).m =
        signedBoolSum (evenVertLetters true w) ∧
      (ckNormalFormEquiv (ckEval w)).k = signedBoolSum (oddVertLetters true w) ∧
      (ckNormalFormEquiv (ckEval w)).n = signedBoolSum (horizLetters w) := by
  have hev0 : decide (Even (0 : ℤ)) = true := decide_eq_true ⟨0, rfl⟩
  simpa [hev0] using ckNormalForm_mul_ckEval_coords 1 w

/-- When `(ckNormalFormEquiv (ckEval w)).n = 0` and `(ckNormalFormEquiv (ckEval w)).k ≠ 0`, `w`
contains at least two horizontal (`Gen.a`) letters. -/
theorem two_le_length_horizLetters_of_n_zero_k_ne_zero {w : List (Gen × Bool)}
    (hn : (ckNormalFormEquiv (ckEval w)).n = 0) (hk : (ckNormalFormEquiv (ckEval w)).k ≠ 0) :
    2 ≤ (horizLetters w).length := by
  obtain ⟨_, hk_sum, hn_sum⟩ := ckNormalForm_ckEval_coords w
  have heven : Even (horizLetters w).length := even_length_of_signedBoolSum_eq_zero (hn_sum ▸ hn)
  have hne_nil : horizLetters w ≠ [] := fun hnil ↦
    hk (by rw [hk_sum, oddVertLetters_true_eq_nil_of_horizLetters_eq_nil hnil, signedBoolSum_nil])
  have hpos : 0 < (horizLetters w).length := List.length_pos_of_ne_nil hne_nil
  obtain ⟨q, hq⟩ := heven; omega

/-- Universal lower bound: `ckWordLengthFormula (ckNormalFormEquiv (ckEval w)) ≤ w.length` for
every signed word `w`. -/
theorem ckWordLengthFormula_ckEval_le_length (w : List (Gen × Bool)) :
    ckWordLengthFormula (ckNormalFormEquiv (ckEval w)) ≤ w.length := by
  obtain ⟨hkm, hk, hn⟩ := ckNormalForm_ckEval_coords w
  have hlen := length_eq_horiz_add_evenVert_add_oddVert true w
  have he := natAbs_signedBoolSum_le_length (evenVertLetters true w)
  have ho := natAbs_signedBoolSum_le_length (oddVertLetters true w)
  have hh := natAbs_signedBoolSum_le_length (horizLetters w)
  have hh2_imp := two_le_length_horizLetters_of_n_zero_k_ne_zero (w := w)
  rcases hnf : ckNormalFormEquiv (ckEval w) with ⟨k, m, n⟩
  rw [hnf] at hkm hk hn hh2_imp
  dsimp only at hkm hk hn hh2_imp
  rw [← hkm] at he; rw [← hk] at ho; rw [← hn] at hh
  rw [ckWordLengthFormula_def, hlen]; dsimp only
  by_cases hkn : k = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := hkn; simp only [and_self, ↓reduceIte]; omega
  · simp only [hkn, ↓reduceIte]
    split_ifs with hn0
    · have hh2 := hh2_imp hn0 fun hk0 ↦ hkn ⟨hk0, hn0⟩; omega
    · omega

/-- Universal lower bound on `Group.wordLength ckSymmGenSet g` by `ckWordLengthFormula`. -/
theorem ckWordLengthFormula_le_wordLength (g : CentralKleinGroup) :
    ckWordLengthFormula (ckNormalFormEquiv g) ≤ Group.wordLength ckSymmGenSet g := by
  obtain ⟨w, rfl, hlen⟩ := exists_ckEval_length_eq_wordLength g
  exact hlen ▸ ckWordLengthFormula_ckEval_le_length w

/-! ### Standard Representatives, Exact Word Length, and Geodesic Languages -/

/-- Literal unreduced standard word $b^{k+m} a b^k a^{n-1}$ from `(k, m, n) : ℤ`. -/
def rawStandardWord (k m n : ℤ) : List (Gen × Bool) :=
  genPowWord .b (k + m) ++ [(.a, true)] ++ genPowWord .b k ++ genPowWord .a (n - 1)

theorem rawStandardWord_def (k m n : ℤ) : rawStandardWord k m n =
    genPowWord .b (k + m) ++ [(.a, true)] ++ genPowWord .b k ++ genPowWord .a (n - 1) := rfl

@[simp, grind =] theorem length_rawStandardWord (k m n : ℤ) :
    (rawStandardWord k m n).length = (k + m).natAbs + 1 + k.natAbs + (n - 1).natAbs := by
  simp [rawStandardWord_def]; omega

/-- For every triple `(k, m, n) ∈ ℤ³`, `rawStandardWord k m n` evaluates to
`{a, b}^k b^m a^n = ckNormalFormEquiv.symm ⟨k, m, n⟩`. -/
@[simp, grind =] theorem ckEval_rawStandardWord (k m n : ℤ) :
    ckEval (rawStandardWord k m n) = ckNormalFormEquiv.symm ⟨k, m, n⟩ := by
  rw [rawStandardWord_def]
  simp only [ckEval_append, ckEval_singleton, ckLetter_a_true, ckEval_genPowWord_b,
    ckEval_genPowWord_a, ckNormalFormEquiv_symm_apply]
  have hcomm := ckT_zpow_comm k (ckB ^ m)
  calc ckB ^ (k + m) * ckA * ckB ^ k * ckA ^ (n - 1)
      = ckB ^ m * (ckB ^ k * ckA * ckB ^ k) * ckA ^ (n - 1) := by
          rw [add_comm k m, zpow_add]; group
    _ = (ckB ^ m * ckT ^ k) * (ckA * ckA ^ (n - 1)) := by
          rw [ckB_zpow_mul_ckA_mul_ckB_zpow]; group
    _ = ckT ^ k * ckB ^ m * ckA ^ n := by
          rw [← hcomm, ← zpow_one_add, show 1 + (n - 1) = n by ring]

/-- Freely reduced standard geodesic representative for $n \ge 0$: reduces the canceling $a a^{-1}$
suffix of `rawStandardWord 0 m 0` to `genPowWord .b m`. -/
def standardWordNonneg (k m n : ℤ) : List (Gen × Bool) :=
  if k = 0 ∧ n = 0 then genPowWord .b m else rawStandardWord k m n

theorem standardWordNonneg_def (k m n : ℤ) :
    standardWordNonneg k m n = if k = 0 ∧ n = 0 then genPowWord .b m else rawStandardWord k m n :=
  rfl

@[simp, grind =] theorem ckEval_standardWordNonneg (k m n : ℤ) :
    ckEval (standardWordNonneg k m n) = ckNormalFormEquiv.symm ⟨k, m, n⟩ := by
  rw [standardWordNonneg_def]; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; simp
  · exact ckEval_rawStandardWord k m n

/-- In the free group `FreeGroup Gen`, `rawStandardWord k m n` and `standardWordNonneg k m n`
define the exact same element for all `(k, m, n) ∈ ℤ³`. -/
theorem mk_rawStandardWord_eq_mk_standardWordNonneg (k m n : ℤ) :
    FreeGroup.mk (rawStandardWord k m n) = FreeGroup.mk (standardWordNonneg k m n) := by
  rw [standardWordNonneg_def]; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have hstep : FreeGroup.Red.Step
        (genPowWord .b m ++ (.a, true) :: (.a, false) :: []) (genPowWord .b m ++ []) :=
      FreeGroup.Red.Step.not
    rw [List.append_nil] at hstep
    have heq : rawStandardWord 0 m 0 = genPowWord .b m ++ [(.a, true), (.a, false)] := by
      simp [rawStandardWord_def, genPowWord_def]
    rw [heq]; exact Quot.sound hstep
  · rfl

/-- Full-group standard geodesic representative on `CKNormalForm`, extending `standardWordNonneg`
to $n < 0$ via the reflection automorphism $a \mapsto a^{-1}$, $b \mapsto b$. -/
def standardWord (x : CKNormalForm) : List (Gen × Bool) :=
  if 0 ≤ x.n then standardWordNonneg x.k x.m x.n
  else genPowWord .b (x.k + x.m) ++ [(.a, false)] ++ genPowWord .b x.k ++ genPowWord .a (x.n + 1)

theorem standardWord_def (x : CKNormalForm) : standardWord x =
    if 0 ≤ x.n then standardWordNonneg x.k x.m x.n
    else genPowWord .b (x.k + x.m) ++ [(.a, false)] ++ genPowWord .b x.k ++
      genPowWord .a (x.n + 1) := rfl

@[simp, grind =] theorem ckEval_standardWord (x : CKNormalForm) :
    ckEval (standardWord x) = ckNormalFormEquiv.symm x := by
  rw [standardWord_def]; split_ifs with hn
  · exact ckEval_standardWordNonneg x.k x.m x.n
  · simp only [ckEval_append, ckEval_singleton, ckLetter_a_false, ckEval_genPowWord_b,
      ckEval_genPowWord_a, ckNormalFormEquiv_symm_apply]
    have hcomm := ckT_zpow_comm x.k (ckB ^ x.m)
    calc ckB ^ (x.k + x.m) * ckA⁻¹ * ckB ^ x.k * ckA ^ (x.n + 1)
        = ckB ^ x.m * (ckB ^ x.k * ckA⁻¹ * ckB ^ x.k) * ckA ^ (x.n + 1) := by
            rw [add_comm x.k x.m, zpow_add]; group
      _ = (ckB ^ x.m * ckT ^ x.k) * (ckA⁻¹ * ckA ^ (x.n + 1)) := by
            rw [ckB_zpow_mul_ckA_inv_mul_ckB_zpow]; group
      _ = ckT ^ x.k * ckB ^ x.m * ckA ^ x.n := by
            rw [← hcomm, ← zpow_neg_one, ← zpow_add, show -1 + (x.n + 1) = x.n by ring]

@[simp, grind =] theorem length_standardWord (x : CKNormalForm) :
    (standardWord x).length = ckWordLengthFormula x := by
  rw [standardWord_def, standardWordNonneg_def, ckWordLengthFormula_def]
  split_ifs <;>
    simp only [length_rawStandardWord, List.length_append, List.length_singleton,
      length_genPowWord] <;> omega

/-- Exact closed-form word length over `ckSymmGenSet` for every element of `CentralKleinGroup`. -/
theorem wordLength_ckSymmGenSet_eq (g : CentralKleinGroup) :
    Group.wordLength ckSymmGenSet g = ckWordLengthFormula (ckNormalFormEquiv g) := by
  apply le_antisymm _ (ckWordLengthFormula_le_wordLength g)
  have hev : ckEval (standardWord (ckNormalFormEquiv g)) = g := by
    rw [ckEval_standardWord, ckNormalFormEquiv.symm_apply_apply]
  exact (hev ▸ wordLength_ckEval_le (standardWord (ckNormalFormEquiv g))).trans_eq
    (length_standardWord (ckNormalFormEquiv g))

/-- Exact closed-form word length over `ckGenerators` for every element of `CentralKleinGroup`. -/
theorem wordLength_centralKleinGroup_eq (g : CentralKleinGroup) :
    ckGenerators.wordLength g = ckWordLengthFormula (ckNormalFormEquiv g) := by
  rw [ckGenerators_wordLength_eq, wordLength_ckSymmGenSet_eq]

/-- Complete parity-column characterization of all geodesic words in `CentralKleinGroup`: `w` is
geodesic if and only if its even-column vertical letters are uniform of length `|k + m|`, its
odd-column vertical letters are uniform of length `|k|`, and its horizontal letters are empty when
`k = 0 ∧ n = 0`, an alternating pair `[true, false]` or `[false, true]` when `k ≠ 0 ∧ n = 0`, and
uniform of length `|n|` when `n ≠ 0`. -/
theorem ckGenerators_isGeodesic_iff_parityDecomposition (w : List (Gen × Bool)) :
    ckGenerators.IsGeodesic w ↔
      let x := ckNormalFormEquiv (ckEval w)
      evenVertLetters true w =
          List.replicate (x.k + x.m).natAbs (decide (0 ≤ x.k + x.m)) ∧
        oddVertLetters true w = List.replicate x.k.natAbs (decide (0 ≤ x.k)) ∧
        (if x.n = 0 then
          if x.k = 0 then horizLetters w = []
          else horizLetters w = [true, false] ∨ horizLetters w = [false, true]
        else horizLetters w = List.replicate x.n.natAbs (decide (0 ≤ x.n))) := by
  rw [ckGenerators_isGeodesic_iff, wordLength_ckSymmGenSet_eq]
  obtain ⟨hkm, hk, hn⟩ := ckNormalForm_ckEval_coords w
  have hlen := length_eq_horiz_add_evenVert_add_oddVert true w
  have he_le := natAbs_signedBoolSum_le_length (evenVertLetters true w)
  have ho_le := natAbs_signedBoolSum_le_length (oddVertLetters true w)
  have hh_le := natAbs_signedBoolSum_le_length (horizLetters w)
  have hh2_imp := two_le_length_horizLetters_of_n_zero_k_ne_zero (w := w)
  rcases hnf : ckNormalFormEquiv (ckEval w) with ⟨k, m, n⟩
  rw [hnf] at hkm hk hn hh2_imp
  dsimp only at hkm hk hn hh2_imp ⊢
  rw [← hkm] at he_le; rw [← hk] at ho_le; rw [← hn] at hh_le
  constructor
  · intro hgeo
    rw [ckWordLengthFormula_def] at hgeo; dsimp only at hgeo
    by_cases hkn : k = 0 ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := hkn; simp only [and_self, ↓reduceIte] at hgeo ⊢
      have he_eq : (signedBoolSum (evenVertLetters true w)).natAbs =
          (evenVertLetters true w).length := by rw [← hkm]; omega
      have ho_len : (oddVertLetters true w).length = 0 := by omega
      have hh_len : (horizLetters w).length = 0 := by omega
      exact ⟨hkm ▸ (natAbs_signedBoolSum_eq_length_iff _).mp he_eq,
        by simp [List.eq_nil_of_length_eq_zero ho_len], List.eq_nil_of_length_eq_zero hh_len⟩
    · simp only [hkn, ↓reduceIte] at hgeo
      by_cases hn0 : n = 0
      · have hk_ne : k ≠ 0 := fun hk0 ↦ hkn ⟨hk0, hn0⟩
        have hh2 := hh2_imp hn0 hk_ne
        simp only [hn0, hk_ne, ↓reduceIte] at hgeo ⊢
        have he_eq : (signedBoolSum (evenVertLetters true w)).natAbs =
            (evenVertLetters true w).length := by rw [← hkm]; omega
        have ho_eq : (signedBoolSum (oddVertLetters true w)).natAbs =
            (oddVertLetters true w).length := by rw [← hk]; omega
        have hh_eq2 : (horizLetters w).length = 2 := by omega
        refine ⟨hkm ▸ (natAbs_signedBoolSum_eq_length_iff _).mp he_eq,
          hk ▸ (natAbs_signedBoolSum_eq_length_iff _).mp ho_eq, ?_⟩
        match hL : horizLetters w with
        | [] | [_] | _ :: _ :: _ :: _ => simp [hL] at hh_eq2
        | [b₁, b₂] => rw [hL, hn0] at hn; cases b₁ <;> cases b₂ <;> simp at hn ⊢
      · simp only [hn0, ↓reduceIte] at hgeo ⊢
        exact ⟨hkm ▸ (natAbs_signedBoolSum_eq_length_iff _).mp (by rw [← hkm]; omega),
          hk ▸ (natAbs_signedBoolSum_eq_length_iff _).mp (by rw [← hk]; omega),
          hn ▸ (natAbs_signedBoolSum_eq_length_iff _).mp (by rw [← hn]; omega)⟩
  · rintro ⟨he_rep, ho_rep, hh_rep⟩
    have he_len : (evenVertLetters true w).length = (k + m).natAbs := by simp [he_rep]
    have ho_len : (oddVertLetters true w).length = k.natAbs := by simp [ho_rep]
    rw [ckWordLengthFormula_def, hlen, he_len, ho_len]; dsimp only
    by_cases hn0 : n = 0
    · by_cases hk0 : k = 0
      · simp only [hn0, hk0, and_self, ↓reduceIte] at hh_rep ⊢; simp [hh_rep]
      · simp only [hn0, hk0, and_true, ↓reduceIte] at hh_rep ⊢
        rcases hh_rep with hh_eq | hh_eq <;> simp [hh_eq] <;> omega
    · simp only [hn0, and_false, ↓reduceIte] at hh_rep ⊢; simp [hh_rep]; omega

/-- When `0 ≤ n` and `k ≠ 0 ∨ n ≠ 0`, `rawStandardWord k m n` is geodesic for every `m : ℤ`. -/
theorem isGeodesic_rawStandardWord_of_nonneg {k m n : ℤ} (hn : 0 ≤ n) (hkn : k ≠ 0 ∨ n ≠ 0) :
    ckGenerators.IsGeodesic (rawStandardWord k m n) := by
  rw [ckGenerators_isGeodesic_iff, ckEval_rawStandardWord, wordLength_ckSymmGenSet_eq,
    ckNormalFormEquiv.apply_symm_apply, ckWordLengthFormula_def, length_rawStandardWord]
  have hnot : ¬ (k = 0 ∧ n = 0) := by tauto
  simp only [hnot, ↓reduceIte]; split_ifs <;> omega

/-- Degenerate boundary witness: at $k = 0, n = 0$, the literal formula `rawStandardWord 0 m 0`
($b^m a a^{-1}$) is neither freely reduced nor geodesic for any $m \in \mathbb{Z}$. -/
theorem not_isGeodesic_rawStandardWord_zero_zero (m : ℤ) :
    ¬ FreeGroup.IsReduced (rawStandardWord 0 m 0) ∧
      ¬ ckGenerators.IsGeodesic (rawStandardWord 0 m 0) := by
  have hgeo : ¬ ckGenerators.IsGeodesic (rawStandardWord 0 m 0) := by
    rw [ckGenerators_isGeodesic_iff, ckEval_rawStandardWord, wordLength_ckSymmGenSet_eq,
      ckNormalFormEquiv.apply_symm_apply, ckWordLengthFormula_zero_zero, length_rawStandardWord]
    omega
  refine ⟨fun hred ↦ ?_, hgeo⟩
  have heq : rawStandardWord 0 m 0 = genPowWord .b m ++ [(.a, true), (.a, false)] := by
    simp [rawStandardWord_def, genPowWord_def]
  rw [heq] at hred
  exact hred.not_step
    (FreeGroup.Red.Step.not (L₁ := genPowWord .b m) (L₂ := []) (x := .a) (b := true))

/-- Every `standardWordNonneg k m n` with $n \ge 0$ is geodesic in `CentralKleinGroup`. -/
theorem isGeodesic_standardWordNonneg {k m n : ℤ} (hn : 0 ≤ n) :
    ckGenerators.IsGeodesic (standardWordNonneg k m n) := by
  have heq : standardWord ⟨k, m, n⟩ = standardWordNonneg k m n := by simp [standardWord_def, hn]
  rw [ckGenerators_isGeodesic_iff, ← heq, ckEval_standardWord, wordLength_ckSymmGenSet_eq,
    ckNormalFormEquiv.apply_symm_apply, length_standardWord]

/-- Every `standardWord x` ($x \in \mathbb{Z}^3$) is geodesic in `CentralKleinGroup`. -/
theorem isGeodesic_standardWord (x : CKNormalForm) : ckGenerators.IsGeodesic (standardWord x) := by
  rw [ckGenerators_isGeodesic_iff, ckEval_standardWord, wordLength_ckSymmGenSet_eq,
    ckNormalFormEquiv.apply_symm_apply, length_standardWord]

/-- Prefix-closed full-group standard representative: places the even-column vertical block at the
right end ($a b^k a^{-1} b^{k+m}$) when $n = 0 \land k \neq 0$, so every standard representative
admits a strict extension inside the language. -/
def prefixClosedStandardWord (x : CKNormalForm) : List (Gen × Bool) :=
  if x.n = 0 then
    if x.k = 0 then genPowWord .b x.m
    else [(.a, true)] ++ genPowWord .b x.k ++ [(.a, false)] ++ genPowWord .b (x.k + x.m)
  else if 0 < x.n then
    genPowWord .b (x.k + x.m) ++ [(.a, true)] ++ genPowWord .b x.k ++ genPowWord .a (x.n - 1)
  else
    genPowWord .b (x.k + x.m) ++ [(.a, false)] ++ genPowWord .b x.k ++ genPowWord .a (x.n + 1)

theorem prefixClosedStandardWord_def (x : CKNormalForm) : prefixClosedStandardWord x =
    if x.n = 0 then
      if x.k = 0 then genPowWord .b x.m
      else [(.a, true)] ++ genPowWord .b x.k ++ [(.a, false)] ++ genPowWord .b (x.k + x.m)
    else if 0 < x.n then
      genPowWord .b (x.k + x.m) ++ [(.a, true)] ++ genPowWord .b x.k ++ genPowWord .a (x.n - 1)
    else
      genPowWord .b (x.k + x.m) ++ [(.a, false)] ++ genPowWord .b x.k ++
        genPowWord .a (x.n + 1) := rfl

@[simp, grind =] theorem ckEval_prefixClosedStandardWord (x : CKNormalForm) :
    ckEval (prefixClosedStandardWord x) = ckNormalFormEquiv.symm x := by
  rw [prefixClosedStandardWord_def]; split_ifs with hn0 hk0 hn_pos
  · simp [hn0, hk0]
  · simp only [ckEval_append, ckEval_singleton, ckLetter_a_true, ckLetter_a_false,
      ckEval_genPowWord_b, ckNormalFormEquiv_symm_apply, hn0, zpow_zero, mul_one]
    calc ckA * ckB ^ x.k * ckA⁻¹ * ckB ^ (x.k + x.m)
        = (ckT ^ x.k * ckB ^ (-x.k) * ckA) * ckA⁻¹ * ckB ^ (x.k + x.m) := by rw [ckA_mul_ckB_zpow]
      _ = ckT ^ x.k * (ckB ^ (-x.k) * ckB ^ (x.k + x.m)) := by group
      _ = ckT ^ x.k * ckB ^ x.m := by rw [← zpow_add, show -x.k + (x.k + x.m) = x.m by ring]
  · simpa [rawStandardWord_def] using ckEval_rawStandardWord x.k x.m x.n
  · have hn_neg : ¬ (0 ≤ x.n) := by omega
    have hstd := ckEval_standardWord x
    rwa [standardWord_def, ite_eq_right_iff.mpr fun h ↦ (hn_neg h).elim] at hstd

@[simp, grind =] theorem length_prefixClosedStandardWord (x : CKNormalForm) :
    (prefixClosedStandardWord x).length = ckWordLengthFormula x := by
  rw [prefixClosedStandardWord_def, ckWordLengthFormula_def]
  split_ifs <;>
    simp only [List.length_append, List.length_singleton, length_genPowWord] <;> omega

/-- Every `prefixClosedStandardWord x` is geodesic in `CentralKleinGroup`. -/
theorem isGeodesic_prefixClosedStandardWord (x : CKNormalForm) :
    ckGenerators.IsGeodesic (prefixClosedStandardWord x) := by
  rw [ckGenerators_isGeodesic_iff, ckEval_prefixClosedStandardWord, wordLength_ckSymmGenSet_eq,
    ckNormalFormEquiv.apply_symm_apply, length_prefixClosedStandardWord]

/-- Positive-quadrant ($m \ge 0, n \ge 0$) standard geodesic language on signed generator lists. -/
def ckStandardLanguage : Set (List (Gen × Bool)) :=
  {w | ∃ k m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ w = standardWordNonneg k m n}

/-- Positive-quadrant ($m \ge 0, n \ge 0$) standard geodesic language in `FreeGroup Gen`. -/
def ckStandardFreeLanguage : Set (FreeGroup Gen) :=
  {x | ∃ k m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ x = FreeGroup.mk (rawStandardWord k m n)}

/-- Reflected full-group standard language `Set.range standardWord`. -/
def ckReflectedStandardLanguage : Set (List (Gen × Bool)) := Set.range standardWord

/-- Prefix-closed full-group standard language `Set.range prefixClosedStandardWord`. -/
def ckFullStandardLanguage : Set (List (Gen × Bool)) := Set.range prefixClosedStandardWord

/-- Prefix-closed full-group standard language in `FreeGroup Gen`. -/
def ckFullStandardFreeLanguage : Set (FreeGroup Gen) := FreeGroup.mk '' ckFullStandardLanguage

/-- `ckStandardFreeLanguage` coincides with `FreeGroup.mk '' ckStandardLanguage`. -/
theorem ckStandardFreeLanguage_eq_image :
    ckStandardFreeLanguage = FreeGroup.mk '' ckStandardLanguage := by
  ext x; simp only [ckStandardFreeLanguage, ckStandardLanguage, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨k, m, n, hm, hn, rfl⟩
    exact ⟨standardWordNonneg k m n, ⟨k, m, n, hm, hn, rfl⟩,
      (mk_rawStandardWord_eq_mk_standardWordNonneg k m n).symm⟩
  · rintro ⟨w, ⟨k, m, n, hm, hn, rfl⟩, rfl⟩
    exact ⟨k, m, n, hm, hn, (mk_rawStandardWord_eq_mk_standardWordNonneg k m n).symm⟩

/-- Every word in `ckStandardLanguage` is geodesic in `CentralKleinGroup`. -/
theorem ckStandardLanguage_isGeodesic {w : List (Gen × Bool)} (hw : w ∈ ckStandardLanguage) :
    ckGenerators.IsGeodesic w := by
  rcases hw with ⟨k, m, n, _, hn, rfl⟩; exact isGeodesic_standardWordNonneg hn

/-- Every element of `ckStandardFreeLanguage` belongs to `geodesicLanguage ckRelators`. -/
theorem ckStandardFreeLanguage_subset_geodesicLanguage :
    ckStandardFreeLanguage ⊆ geodesicLanguage ckRelators := by
  rw [ckStandardFreeLanguage_eq_image]; rintro _ ⟨w, hw, rfl⟩
  exact (isGeodesic_iff_isReduced_and_mem_geodesicLanguage.mp (ckStandardLanguage_isGeodesic hw)).2

/-- Every word in `ckReflectedStandardLanguage` is geodesic in `CentralKleinGroup`. -/
theorem ckReflectedStandardLanguage_isGeodesic {w : List (Gen × Bool)}
    (hw : w ∈ ckReflectedStandardLanguage) : ckGenerators.IsGeodesic w := by
  rcases hw with ⟨x, rfl⟩; exact isGeodesic_standardWord x

/-- Every word in `ckFullStandardLanguage` is geodesic in `CentralKleinGroup`. -/
theorem ckFullStandardLanguage_isGeodesic {w : List (Gen × Bool)}
    (hw : w ∈ ckFullStandardLanguage) : ckGenerators.IsGeodesic w := by
  rcases hw with ⟨x, rfl⟩; exact isGeodesic_prefixClosedStandardWord x

/-- Every element of `ckFullStandardFreeLanguage` belongs to `geodesicLanguage ckRelators`. -/
theorem ckFullStandardFreeLanguage_subset_geodesicLanguage :
    ckFullStandardFreeLanguage ⊆ geodesicLanguage ckRelators := by
  rintro _ ⟨w, hw, rfl⟩
  exact (isGeodesic_iff_isReduced_and_mem_geodesicLanguage.mp
    (ckFullStandardLanguage_isGeodesic hw)).2

/-- `ckFullStandardLanguage` contains a representative for every element of `CentralKleinGroup`. -/
theorem exists_ckFullStandardLanguage_rep (g : CentralKleinGroup) :
    ∃ w ∈ ckFullStandardLanguage, ckGenerators.wordProd w = g :=
  ⟨prefixClosedStandardWord (ckNormalFormEquiv g), ⟨ckNormalFormEquiv g, rfl⟩, by simp⟩

private lemma genPowWord_add_one_of_nonneg (g : Gen) {z : ℤ} (hz : 0 ≤ z) :
    genPowWord g (z + 1) = genPowWord g z ++ [(g, true)] := by
  have hz1 : 0 ≤ z + 1 := by omega
  have hnat : (z + 1).natAbs = z.natAbs + 1 := by omega
  rw [genPowWord_def, genPowWord_def, ite_eq_left_iff.mpr fun h ↦ (h hz1).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hz).elim, hnat, List.replicate_add, List.replicate_one]

private lemma genPowWord_sub_one_of_neg (g : Gen) {z : ℤ} (hz : z < 0) :
    genPowWord g (z - 1) = genPowWord g z ++ [(g, false)] := by
  have hz1 : ¬ (0 ≤ z - 1) := by omega
  have hzn : ¬ (0 ≤ z) := by omega
  have hnat : (z - 1).natAbs = z.natAbs + 1 := by omega
  rw [genPowWord_def, genPowWord_def, ite_eq_right_iff.mpr fun h ↦ (hz1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hzn h).elim, hnat, List.replicate_add, List.replicate_one]

private lemma genPowWord_sub_one_of_nonpos (g : Gen) {z : ℤ} (hz : z ≤ 0) :
    genPowWord g (z - 1) = genPowWord g z ++ [(g, false)] := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · simp [genPowWord_def]
  · exact genPowWord_sub_one_of_neg g hlt

private lemma strictPrefix_of_append_singleton {u v : List (Gen × Bool)} (p : Gen × Bool)
    (h : v = u ++ [p]) : u <+: v ∧ u ≠ v :=
  ⟨⟨[p], h.symm⟩, fun heq ↦ by have hl := congrArg List.length (heq.trans h); simp at hl⟩

/-- Every word in `ckFullStandardLanguage` is a strict prefix of another word in
`ckFullStandardLanguage`. -/
theorem exists_strictPrefix_ckFullStandardLanguage {w : List (Gen × Bool)}
    (hw : w ∈ ckFullStandardLanguage) :
    ∃ u ∈ ckFullStandardLanguage, w <+: u ∧ w ≠ u := by
  rcases hw with ⟨⟨k, m, n⟩, rfl⟩
  by_cases hn0 : n = 0
  · subst hn0
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨_, ⟨⟨0, m, 1⟩, rfl⟩, strictPrefix_of_append_singleton (.a, true) ?_⟩
      simp [prefixClosedStandardWord_def, genPowWord_def]
    · by_cases hkm : 0 ≤ k + m
      · refine ⟨_, ⟨⟨k, m + 1, 0⟩, rfl⟩, strictPrefix_of_append_singleton (.b, true) ?_⟩
        simp only [prefixClosedStandardWord_def, hk0, ↓reduceIte,
          show k + (m + 1) = (k + m) + 1 by ring,
          genPowWord_add_one_of_nonneg .b hkm, List.append_assoc]
      · push Not at hkm
        refine ⟨_, ⟨⟨k, m - 1, 0⟩, rfl⟩, strictPrefix_of_append_singleton (.b, false) ?_⟩
        simp only [prefixClosedStandardWord_def, hk0, ↓reduceIte,
          show k + (m - 1) = (k + m) - 1 by ring,
          genPowWord_sub_one_of_neg .b hkm, List.append_assoc]
  · by_cases hn_pos : 0 < n
    · refine ⟨_, ⟨⟨k, m, n + 1⟩, rfl⟩, strictPrefix_of_append_singleton (.a, true) ?_⟩
      have hn1_ne : n + 1 ≠ 0 := by omega
      have hn1_pos : 0 < n + 1 := by omega
      have hsub : 0 ≤ n - 1 := by omega
      simp only [prefixClosedStandardWord_def, hn0, hn_pos, hn1_ne, hn1_pos, ↓reduceIte,
        show n + 1 - 1 = (n - 1) + 1 by ring,
        genPowWord_add_one_of_nonneg .a hsub, List.append_assoc]
    · refine ⟨_, ⟨⟨k, m, n - 1⟩, rfl⟩, strictPrefix_of_append_singleton (.a, false) ?_⟩
      have hn1_ne : n - 1 ≠ 0 := by omega
      have hn1_pos : ¬ (0 < n - 1) := by omega
      have hadd : n + 1 ≤ 0 := by omega
      simp only [prefixClosedStandardWord_def, hn0, hn_pos, hn1_ne, hn1_pos, ↓reduceIte,
        show n - 1 + 1 = (n + 1) - 1 by ring,
        genPowWord_sub_one_of_nonpos .a hadd, List.append_assoc]

/-! ### Complete Characterization of Geodesic Words for `(k, 0, 0)` -/

/-- Literal central-loop word $b^{-k} a^{-1} b^{-k} a$ written with negated exponent $-k$. -/
def paperLoopWord (k : ℤ) : List (Gen × Bool) :=
  genPowWord .b (-k) ++ [(.a, false)] ++ genPowWord .b (-k) ++ [(.a, true)]

/-- Canonical central-loop word $b^k a^{-1} b^k a$ evaluating to $\{a, b\}^k = (k, 0, 0)$. -/
def ckLoopWord (k : ℤ) : List (Gen × Bool) :=
  genPowWord .b k ++ [(.a, false)] ++ genPowWord .b k ++ [(.a, true)]

theorem paperLoopWord_def (k : ℤ) : paperLoopWord k =
    genPowWord .b (-k) ++ [(.a, false)] ++ genPowWord .b (-k) ++ [(.a, true)] := rfl
theorem ckLoopWord_def (k : ℤ) :
    ckLoopWord k = genPowWord .b k ++ [(.a, false)] ++ genPowWord .b k ++ [(.a, true)] := rfl

@[simp, grind =] theorem length_ckLoopWord (k : ℤ) :
    (ckLoopWord k).length = 2 * k.natAbs + 2 := by simp [ckLoopWord_def]; omega

/-- `ckLoopWord k` ($b^k a^{-1} b^k a$) evaluates to `ckT ^ k` for all $k \in \mathbb{Z}$. -/
@[simp, grind =] theorem ckEval_ckLoopWord (k : ℤ) : ckEval (ckLoopWord k) = ckT ^ k := by
  rw [ckLoopWord_def]
  simp only [ckEval_append, ckEval_singleton, ckLetter_a_true, ckLetter_a_false,
    ckEval_genPowWord_b]
  calc ckB ^ k * ckA⁻¹ * ckB ^ k * ckA = (ckT ^ k * ckA⁻¹) * ckA := by
        rw [ckB_zpow_mul_ckA_inv_mul_ckB_zpow]
    _ = ckT ^ k := by group

/-- Sign-discrepancy evaluation: `paperLoopWord k` ($b^{-k} a^{-1} b^{-k} a$) evaluates to
`ckT ^ (-k) = (-k, 0, 0)`. -/
@[simp, grind =] theorem eval_paperLoopWord_eq_neg (k : ℤ) :
    ckEval (paperLoopWord k) = ckT ^ (-k) := ckEval_ckLoopWord (-k)

/-- Whenever $k \neq 0$, `paperLoopWord k` ($b^{-k} a^{-1} b^{-k} a$) does not represent
`ckT ^ k = (k, 0, 0)`. -/
theorem eval_paperLoopWord_ne_ckT_zpow {k : ℤ} (hk : k ≠ 0) :
    ckEval (paperLoopWord k) ≠ ckT ^ k := by
  rw [eval_paperLoopWord_eq_neg]; intro heq
  have h := congrArg (fun g ↦ (ckNormalFormEquiv g).k) heq
  simp only [ckNormalFormEquiv_ckT_zpow] at h; omega

/-- At $k = 0$, the unique geodesic representative of $(0, 0, 0) = 1$ is `[]`. -/
theorem isGeodesic_ckT_zero_iff (w : List (Gen × Bool)) :
    (ckGenerators.IsGeodesic w ∧ ckEval w = 1) ↔ w = [] := by
  refine ⟨fun ⟨hw, hev⟩ ↦ ?_, fun h ↦ h ▸ ⟨isGeodesic_nil ckGenerators, rfl⟩⟩
  rw [ckGenerators_isGeodesic_iff, hev, wordLength_ckSymmGenSet_eq, map_one,
    ckWordLengthFormula_one] at hw
  exact List.eq_nil_of_length_eq_zero hw.symm

/-- `ckLoopWord 0` ($a^{-1} a$) is not geodesic. -/
theorem not_isGeodesic_ckLoopWord_zero : ¬ ckGenerators.IsGeodesic (ckLoopWord 0) := by
  intro hw
  have hnil := (isGeodesic_ckT_zero_iff (ckLoopWord 0)).mp ⟨hw, by simp⟩
  simp [ckLoopWord_def] at hnil

private lemma isRotated_iff_exists_append {α : Type*} {l₁ l₂ : List α} :
    List.IsRotated l₁ l₂ ↔ ∃ u v : List α, l₁ = u ++ v ∧ l₂ = v ++ u := by
  refine ⟨fun h ↦ ?_, fun ⟨u, v, h1, h2⟩ ↦ h1 ▸ h2 ▸ List.isRotated_append⟩
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp h
  exact ⟨l₁.take n, l₁.drop n, (List.take_append_drop n l₁).symm,
    List.rotate_eq_drop_append_take hn⟩

private lemma genPowWord_eq_replicate_decide (g : Gen) (z : ℤ) :
    genPowWord g z = List.replicate z.natAbs (g, decide (0 ≤ z)) := by
  rw [genPowWord_def]; split_ifs with hz <;> simp [hz]

private lemma eq_replicate_of_all_b_and_map_snd {u : List (Gen × Bool)} {n : ℕ} {s : Bool}
    (hb : ∀ p ∈ u, p.1 = .b) (hsnd : u.map Prod.snd = List.replicate n s) :
    u = List.replicate n (.b, s) := by
  induction u generalizing n with
  | nil => simp at hsnd; simp [← hsnd]
  | cons p tl ih =>
    rcases n with _ | n
    · simp at hsnd
    · rw [List.map_cons, List.replicate_succ, List.cons.injEq] at hsnd
      have hp : p = (.b, s) := Prod.ext (hb p List.mem_cons_self) hsnd.1
      rw [hp, List.replicate_succ, List.cons.injEq]
      exact ⟨rfl, ih (fun q hq ↦ hb q (List.mem_cons_of_mem p hq)) hsnd.2⟩

private lemma swap_append_of_eq_replicate {α : Type*} {u v : List α} {n : ℕ} {x : α}
    (h : u ++ v = List.replicate n x) : v ++ u = List.replicate n x := by
  have hlen : u.length + v.length = n := by simpa using congrArg List.length h
  have hu : u = List.replicate u.length x := List.eq_replicate_iff.mpr
    ⟨rfl, fun a ha ↦ List.eq_of_mem_replicate (h ▸ List.mem_append_left v ha)⟩
  have hv : v = List.replicate v.length x := List.eq_replicate_iff.mpr
    ⟨rfl, fun a ha ↦ List.eq_of_mem_replicate (h ▸ List.mem_append_right u ha)⟩
  conv_lhs => rw [hu, hv, ← List.replicate_add, Nat.add_comm, hlen]

private lemma split_at_single_a : ∀ {w : List (Gen × Bool)} {s : Bool},
    horizLetters w = [s] → ∃ u₁ u₂ : List (Gen × Bool), w = u₁ ++ [(.a, s)] ++ u₂ ∧
      (∀ p ∈ u₁, p.1 = .b) ∧ (∀ p ∈ u₂, p.1 = .b)
  | [], _, h => by simp at h
  | (.a, _) :: tl, s, h => by
    simp only [horizLetters, List.cons.injEq] at h; obtain ⟨rfl, htl⟩ := h
    refine ⟨[], tl, rfl, by simp, fun p hp ↦ ?_⟩
    rcases p with ⟨_ | _, ps⟩
    · exfalso
      have hmem : ps ∈ horizLetters tl := by
        clear htl; induction tl with
        | nil => simp at hp
        | cons q qtl ih =>
          rcases List.mem_cons.mp hp with rfl | hq
          · simp [horizLetters]
          · rcases q with ⟨_ | _, _⟩ <;> simp [horizLetters, ih hq]
      rw [htl] at hmem; simp at hmem
    · rfl
  | (.b, bs) :: tl, s, h => by
    obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := split_at_single_a (w := tl) h
    refine ⟨(.b, bs) :: u₁, u₂, by simp [List.append_assoc], fun p hp ↦ ?_, hu₂⟩
    exact (List.mem_cons.mp hp).elim (fun hp' ↦ hp' ▸ rfl) (hu₁ p)

private lemma split_at_two_a : ∀ {w : List (Gen × Bool)} {s₁ s₂ : Bool},
    horizLetters w = [s₁, s₂] → ∃ u₀ u₁ u₂ : List (Gen × Bool),
      w = u₀ ++ [(.a, s₁)] ++ u₁ ++ [(.a, s₂)] ++ u₂ ∧
        (∀ p ∈ u₀, p.1 = .b) ∧ (∀ p ∈ u₁, p.1 = .b) ∧ (∀ p ∈ u₂, p.1 = .b)
  | [], _, _, h => by simp at h
  | (.a, _) :: tl, s₁, s₂, h => by
    simp only [horizLetters, List.cons.injEq] at h; obtain ⟨rfl, htl⟩ := h
    obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := split_at_single_a htl
    exact ⟨[], u₁, u₂, rfl, by simp, hu₁, hu₂⟩
  | (.b, bs) :: tl, s₁, s₂, h => by
    obtain ⟨u₀, u₁, u₂, rfl, hu₀, hu₁, hu₂⟩ := split_at_two_a (w := tl) h
    refine ⟨(.b, bs) :: u₀, u₁, u₂, by simp [List.append_assoc], fun p hp ↦ ?_, hu₁, hu₂⟩
    exact (List.mem_cons.mp hp).elim (fun hp' ↦ hp' ▸ rfl) (hu₀ p)

private lemma vertLetters_two_a {u₀ u₁ u₂ : List (Gen × Bool)} (s₁ s₂ : Bool)
    (hu₀ : ∀ p ∈ u₀, p.1 = .b) (hu₁ : ∀ p ∈ u₁, p.1 = .b) (hu₂ : ∀ p ∈ u₂, p.1 = .b) :
    evenVertLetters true (u₀ ++ [(.a, s₁)] ++ u₁ ++ [(.a, s₂)] ++ u₂) = (u₀ ++ u₂).map Prod.snd ∧
      oddVertLetters true (u₀ ++ [(.a, s₁)] ++ u₁ ++ [(.a, s₂)] ++ u₂) = u₁.map Prod.snd := by
  have hall : ∀ {u : List (Gen × Bool)}, (∀ p ∈ u, p.1 = .b) → ∀ r,
      evenVertLetters true (u ++ r) = u.map Prod.snd ++ evenVertLetters true r ∧
      oddVertLetters true (u ++ r) = oddVertLetters true r ∧
      evenVertLetters false (u ++ r) = evenVertLetters false r ∧
      oddVertLetters false (u ++ r) = u.map Prod.snd ++ oddVertLetters false r := by
    intro u hu r; induction u with
    | nil => simp
    | cons p tl ih =>
      rcases p with ⟨g, s⟩; cases hu (g, s) List.mem_cons_self
      obtain ⟨h1, h2, h3, h4⟩ := ih (fun q hq ↦ hu q (List.mem_cons_of_mem _ hq))
      simp [h1, h2, h3, h4]
  have hassoc : u₀ ++ [(.a, s₁)] ++ u₁ ++ [(.a, s₂)] ++ u₂ =
      u₀ ++ ((.a, s₁) :: (u₁ ++ ((.a, s₂) :: (u₂ ++ [])))) := by simp [List.append_assoc]
  rw [hassoc, (hall hu₀ _).1, (hall hu₀ _).2.1, evenVertLetters_cons_a, oddVertLetters_cons_a,
    Bool.not_true, (hall hu₁ _).2.2.1, (hall hu₁ _).2.2.2, evenVertLetters_cons_a,
    oddVertLetters_cons_a, Bool.not_false, (hall hu₂ _).1, (hall hu₂ _).2.1]
  simp

/-- Complete characterization of geodesic representatives of $(k, 0, 0) = \{a, b\}^k$ for
$k \neq 0$: a signed word `w` is a geodesic representative of `ckT ^ k` if and only if `w` is a
cyclic shift (`List.IsRotated`) of `ckLoopWord k` ($b^k a^{-1} b^k a$). -/
theorem isGeodesic_ckT_zpow_iff_cyclicShift {k : ℤ} (hk : k ≠ 0) (w : List (Gen × Bool)) :
    (ckGenerators.IsGeodesic w ∧ ckEval w = ckT ^ k) ↔ List.IsRotated w (ckLoopWord k) := by
  constructor
  · rintro ⟨hw_geo, hw_eval⟩
    have hpar := (ckGenerators_isGeodesic_iff_parityDecomposition w).mp hw_geo
    simp only [hw_eval, ckNormalFormEquiv_ckT_zpow, add_zero, ↓reduceIte, hk] at hpar
    obtain ⟨heven, hodd, hhoriz⟩ := hpar
    have hhs : ∃ s : Bool, horizLetters w = [s, !s] :=
      hhoriz.elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
    obtain ⟨s, hs⟩ := hhs
    obtain ⟨u₀, u₁, u₂, rfl, hu₀, hu₁, hu₂⟩ := split_at_two_a hs
    obtain ⟨he_eq, ho_eq⟩ := vertLetters_two_a s (!s) hu₀ hu₁ hu₂
    rw [he_eq] at heven; rw [ho_eq] at hodd
    have hu₁_eq : u₁ = genPowWord .b k :=
      (genPowWord_eq_replicate_decide .b k).symm ▸ eq_replicate_of_all_b_and_map_snd hu₁ hodd
    have hu₀₂_all : ∀ p ∈ u₀ ++ u₂, p.1 = .b := fun p hp ↦
      (List.mem_append.mp hp).elim (hu₀ p) (hu₂ p)
    have hu₂₀_eq : u₂ ++ u₀ = genPowWord .b k := (genPowWord_eq_replicate_decide .b k).symm ▸
      swap_append_of_eq_replicate (eq_replicate_of_all_b_and_map_snd hu₀₂_all heven)
    rw [isRotated_iff_exists_append]
    cases s
    · exact ⟨u₀ ++ [(.a, false)] ++ genPowWord .b k ++ [(.a, true)], u₂,
        by simp [hu₁_eq, List.append_assoc],
        by rw [ckLoopWord_def, ← hu₂₀_eq]; simp [List.append_assoc]⟩
    · exact ⟨u₀ ++ [(.a, true)], genPowWord .b k ++ [(.a, false)] ++ u₂,
        by simp [hu₁_eq, List.append_assoc],
        by rw [ckLoopWord_def, ← hu₂₀_eq]; simp [List.append_assoc]⟩
  · intro hrot
    obtain ⟨u, v, rfl, hvu⟩ := isRotated_iff_exists_append.mp hrot
    have hv_mul : ckEval v * ckEval u = ckT ^ k := by
      rw [← ckEval_append, ← hvu, ckEval_ckLoopWord]
    have hev : ckEval (u ++ v) = ckT ^ k := by
      have hcomm := ckT_zpow_comm k (ckEval v)
      calc ckEval (u ++ v) = ckEval u * ckEval v := ckEval_append u v
        _ = (ckEval v)⁻¹ * (ckEval v * ckEval u) * ckEval v := by group
        _ = (ckEval v)⁻¹ * (ckT ^ k * ckEval v) := by rw [hv_mul, mul_assoc]
        _ = (ckEval v)⁻¹ * (ckEval v * ckT ^ k) := by rw [hcomm]
        _ = ckT ^ k := by group
    refine ⟨?_, hev⟩
    rw [ckGenerators_isGeodesic_iff, hev, wordLength_ckSymmGenSet_eq, ckNormalFormEquiv_ckT_zpow,
      ckWordLengthFormula_of_n_zero hk 0]
    have hlen : (u ++ v).length = (ckLoopWord k).length := by
      rw [hvu, List.length_append, List.length_append, Nat.add_comm]
    rw [hlen, length_ckLoopWord]; omega

/-- For $k > 0$, $(k, 0, 0) = \{a, b\}^k$ has no geodesic representative ending in $b^{-1}$. -/
theorem not_exists_geodesic_ckT_zpow_end_b_inv_of_pos {k : ℤ} (hk : 0 < k) :
    ¬ ∃ u : List (Gen × Bool), ckGenerators.IsGeodesic u ∧ ckEval u = ckT ^ k ∧
        ∃ v : List (Gen × Bool), u = v ++ [(.b, false)] := by
  rintro ⟨u, hu_geo, hu_eval, v, rfl⟩
  have hrot := (isGeodesic_ckT_zpow_iff_cyclicShift hk.ne' (v ++ [(.b, false)])).mp
    ⟨hu_geo, hu_eval⟩
  have hmem : (.b, false) ∈ ckLoopWord k := hrot.mem_iff.mp (by simp)
  rw [ckLoopWord_def, genPowWord_def, ite_eq_left_iff.mpr fun h ↦ (h hk.le).elim] at hmem
  simp at hmem

/-- For $k < 0$, $(k, 0, 0) = \{a, b\}^k$ has no geodesic representative ending in $b$. -/
theorem not_exists_geodesic_ckT_zpow_end_b_of_neg {k : ℤ} (hk : k < 0) :
    ¬ ∃ u : List (Gen × Bool), ckGenerators.IsGeodesic u ∧ ckEval u = ckT ^ k ∧
        ∃ v : List (Gen × Bool), u = v ++ [(.b, true)] := by
  rintro ⟨u, hu_geo, hu_eval, v, rfl⟩
  have hrot := (isGeodesic_ckT_zpow_iff_cyclicShift hk.ne (v ++ [(.b, true)])).mp ⟨hu_geo, hu_eval⟩
  have hmem : (.b, true) ∈ ckLoopWord k := hrot.mem_iff.mp (by simp)
  have hnot : ¬ (0 ≤ k) := by omega
  rw [ckLoopWord_def, genPowWord_def, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at hmem
  simp at hmem

/-- At $k = -1 < 0$, $(-1, 0, 0) = \{a, b\}^{-1}$ does admit a geodesic representative
$a^{-1} b^{-1} a b^{-1}$ ending in $b^{-1}$. -/
theorem exists_geodesic_ckT_inv_end_b_inv :
    let u : List (Gen × Bool) := [(.a, false), (.b, false), (.a, true), (.b, false)]
    ckGenerators.IsGeodesic u ∧ ckEval u = ckT ^ (-1 : ℤ) ∧
      u = [(.a, false), (.b, false), (.a, true)] ++ [(.b, false)] := by
  have hrot : List.IsRotated [(.a, false), (.b, false), (.a, true), (.b, false)]
      (ckLoopWord (-1)) := by
    rw [isRotated_iff_exists_append]
    exact ⟨[(.a, false), (.b, false), (.a, true)], [(.b, false)], rfl, by decide⟩
  obtain ⟨hgeo, hev⟩ := (isGeodesic_ckT_zpow_iff_cyclicShift (k := -1) (by omega) _).mpr hrot
  exact ⟨hgeo, hev, rfl⟩

/-- No central element `ckT ^ k` ($(k, 0, 0)$) is a dead end in `CentralKleinGroup`. -/
theorem not_isDeadEndElement_ckT_zpow (k : ℤ) : ¬ IsDeadEndElement ckGenerators (ckT ^ k) := by
  rw [ck_isDeadEndElement_iff_forall_lastLetter]; intro hall
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · exact not_exists_geodesic_ckT_zpow_end_b_of_neg hk (hall (.b, true))
  · obtain ⟨u, hu_geo, hu_eval, v, rfl⟩ := hall (.a, true)
    rw [zpow_zero] at hu_eval
    have hnil := (isGeodesic_ckT_zero_iff _).mp ⟨hu_geo, hu_eval⟩; simp at hnil
  · exact not_exists_geodesic_ckT_zpow_end_b_inv_of_pos hk (hall (.b, false))

/-- No prefix of any geodesic representative of `ckT ^ k` ($(k, 0, 0)$) evaluates to a dead-end
element or forms a dead-end word in `CentralKleinGroup`. -/
theorem not_isDeadEndElement_of_prefix_geodesic_ckT_zpow (k : ℤ) {u w : List (Gen × Bool)}
    (hpre : u <+: w) (hw_geo : ckGenerators.IsGeodesic w) (hw_eval : ckEval w = ckT ^ k) :
    ¬ IsDeadEndElement ckGenerators (ckEval u) ∧ ¬ IsDeadEndWord ckGenerators u := by
  have hnot_elem : ¬ IsDeadEndElement ckGenerators (ckEval u) := by
    rcases hpre with ⟨_ | ⟨⟨i, b⟩, tl⟩, rfl⟩
    · rw [List.append_nil] at hw_eval; rw [hw_eval]; exact not_isDeadEndElement_ckT_zpow k
    · intro hdead
      have hu_geo : ckGenerators.IsGeodesic u := isGeodesic_of_prefix ⟨(i, b) :: tl, rfl⟩ hw_geo
      have hstep_geo : ckGenerators.IsGeodesic (u ++ [(i, b)]) :=
        isGeodesic_of_prefix ⟨tl, by simp⟩ hw_geo
      have hle := hdead i b
      rw [← ckGenerators_wordProd_eq_ckEval, ← ckGenerators.wordProd_append, hstep_geo.eq,
        hu_geo.eq, List.length_append, List.length_singleton] at hle; omega
  exact ⟨hnot_elem, fun hdw ↦ hnot_elem (ckGenerators_wordProd_eq_ckEval u ▸ hdw.2)⟩

/-! ### Casewise Dead-End Freeness Lemmas and Global Absence of Dead Ends -/

private lemma not_isDeadEnd_of_step {x : CKNormalForm} (p : Gen × Bool)
    (hgt : ckWordLengthFormula x < ckWordLengthFormula (x * ckNormalFormEquiv (ckLetter p))) :
    ¬ IsDeadEndElement ckGenerators (ckNormalFormEquiv.symm x) := by
  intro hdead; rcases p with ⟨i, b⟩; have hle := hdead i b
  rw [ckGenerators_wordProd_eq_ckEval, ckEval_singleton, wordLength_centralKleinGroup_eq,
    wordLength_centralKleinGroup_eq, map_mul, ckNormalFormEquiv.apply_symm_apply] at hle; omega

/-- Auxiliary geodesic family $a b^k a^{-1} b^{k+m}$ representing $(k, m, 0)$ for all $k \neq 0$
and $m \in \mathbb{Z}$. -/
theorem isGeodesic_a_bPow_aInv_bPow {k : ℤ} (hk : k ≠ 0) (m : ℤ) :
    ckGenerators.IsGeodesic
      ([(.a, true)] ++ genPowWord .b k ++ [(.a, false)] ++ genPowWord .b (k + m)) := by
  have heq : prefixClosedStandardWord ⟨k, m, 0⟩ =
      [(.a, true)] ++ genPowWord .b k ++ [(.a, false)] ++ genPowWord .b (k + m) := by
    simp [prefixClosedStandardWord_def, hk]
  exact heq ▸ isGeodesic_prefixClosedStandardWord ⟨k, m, 0⟩

/-- Auxiliary geodesic family $b^k a b^k a$ representing $(k, 0, 2)$ for all $k \in \mathbb{Z}$. -/
theorem isGeodesic_bPow_a_bPow_a (k : ℤ) :
    ckGenerators.IsGeodesic
      (genPowWord .b k ++ [(.a, true)] ++ genPowWord .b k ++ [(.a, true)]) := by
  have heq : standardWordNonneg k 0 2 =
      genPowWord .b k ++ [(.a, true)] ++ genPowWord .b k ++ [(.a, true)] := by
    simp [standardWordNonneg_def, rawStandardWord_def, genPowWord_def]
  exact heq ▸ isGeodesic_standardWordNonneg (k := k) (m := 0) (n := 2) (by omega)

/-- Every element `(k, m, n)` with `n ∈ {0, 1}` is not a dead end in `CentralKleinGroup`. -/
theorem not_isDeadEndElement_of_n_zero_or_one {k m n : ℤ} (hn : n = 0 ∨ n = 1) :
    ¬ IsDeadEndElement ckGenerators (ckNormalFormEquiv.symm ⟨k, m, n⟩) := by
  rcases hn with rfl | rfl
  · by_cases hk : k = 0
    · subst hk; refine not_isDeadEnd_of_step (.a, true) ?_
      rw [ckNormalFormEquiv_ckLetter, mul_genA_pos, ckWordLengthFormula_zero_zero,
        ckWordLengthFormula_of_n_ne_zero 0 m (by omega)]; omega
    · have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
      by_cases hkm : 0 ≤ k + m
      · refine not_isDeadEnd_of_step (.b, true) ?_
        rw [ckNormalFormEquiv_ckLetter, mul_genB_pos, ite_eq_left_iff.mpr fun h ↦ (h hev0).elim,
          ckWordLengthFormula_of_n_zero hk, ckWordLengthFormula_of_n_zero hk]; omega
      · refine not_isDeadEnd_of_step (.b, false) ?_
        rw [ckNormalFormEquiv_ckLetter, mul_genB_neg, ite_eq_left_iff.mpr fun h ↦ (h hev0).elim,
          ckWordLengthFormula_of_n_zero hk, ckWordLengthFormula_of_n_zero hk]; omega
  · refine not_isDeadEnd_of_step (.a, true) ?_
    rw [ckNormalFormEquiv_ckLetter, mul_genA_pos, ckWordLengthFormula_of_n_ne_zero k m (by omega),
      ckWordLengthFormula_of_n_ne_zero k m (by omega)]; omega

/-- Every element of the form `(k, 0, n)` is not a dead end in `CentralKleinGroup`. -/
theorem not_isDeadEndElement_of_m_zero (k n : ℤ) :
    ¬ IsDeadEndElement ckGenerators (ckNormalFormEquiv.symm ⟨k, 0, n⟩) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · refine not_isDeadEnd_of_step (.a, false) ?_
    rw [ckNormalFormEquiv_ckLetter, mul_genA_neg, ckWordLengthFormula_of_n_ne_zero k 0 hn.ne,
      ckWordLengthFormula_of_n_ne_zero k 0 (by omega)]; omega
  · exact not_isDeadEndElement_of_n_zero_or_one (Or.inl rfl)
  · refine not_isDeadEnd_of_step (.a, true) ?_
    rw [ckNormalFormEquiv_ckLetter, mul_genA_pos, ckWordLengthFormula_of_n_ne_zero k 0 hn.ne',
      ckWordLengthFormula_of_n_ne_zero k 0 (by omega)]; omega

/-- Monotone rectangle length formula: when $k < 0$, $|k| \le m$, and $1 \le n$, the standard
representative `standardWordNonneg k m n` has exact integer length $m + n$. -/
theorem length_standardWordNonneg_of_k_neg_abs_le_m {k m n : ℤ} (hk : k < 0) (hkm : |k| ≤ m)
    (hn : 1 ≤ n) : ((standardWordNonneg k m n).length : ℤ) = m + n := by
  rw [standardWordNonneg_def, ite_eq_right_iff.mpr fun h ↦ (hk.ne h.1).elim, length_rawStandardWord]
  have habs : |k| = -k := abs_of_neg hk; omega

private lemma step_b_inv_of_k_neg_gt_m {k m n : ℤ} (hk : k < 0) (hkm : m < |k|) :
    ckWordLengthFormula (⟨k, m, n⟩ * ckNormalFormEquiv (ckLetter (.b, false))) =
      ckWordLengthFormula ⟨k, m, n⟩ + 1 := by
  rw [ckNormalFormEquiv_ckLetter, mul_genB_neg]
  have hk_abs : |k| = -k := abs_of_neg hk
  by_cases hpar : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hpar).elim, ckWordLengthFormula_def, ckWordLengthFormula_def]
    have hnot : ¬ (k = 0 ∧ n = 0) := fun h ↦ hk.ne h.1
    simp only [hnot, ↓reduceIte]; split_ifs <;> omega
  · have hn0 : n ≠ 0 := fun h0 ↦ hpar (h0 ▸ ⟨0, rfl⟩)
    rw [ite_eq_right_iff.mpr fun h ↦ (hpar h).elim, ckWordLengthFormula_of_n_ne_zero _ _ hn0,
      ckWordLengthFormula_of_n_ne_zero _ _ hn0]; omega

private lemma step_b_of_k_neg_le_m_even {k m n : ℤ} (hk : k < 0) (hkm : |k| ≤ m) (hpar : Even n) :
    ckWordLengthFormula (⟨k, m, n⟩ * ckNormalFormEquiv (ckLetter (.b, true))) =
      ckWordLengthFormula ⟨k, m, n⟩ + 1 := by
  have hk_abs : |k| = -k := abs_of_neg hk
  rw [ckNormalFormEquiv_ckLetter, mul_genB_pos, ite_eq_left_iff.mpr fun h ↦ (h hpar).elim,
    ckWordLengthFormula_def, ckWordLengthFormula_def]
  have hnot : ¬ (k = 0 ∧ n = 0) := fun h ↦ hk.ne h.1
  simp only [hnot, ↓reduceIte]; split_ifs <;> omega

private lemma step_b_of_k_pos {k m n : ℤ} (hk : 0 < k) (hm : 0 ≤ m) :
    ckWordLengthFormula (⟨k, m, n⟩ * ckNormalFormEquiv (ckLetter (.b, true))) =
      ckWordLengthFormula ⟨k, m, n⟩ + 1 := by
  rw [ckNormalFormEquiv_ckLetter, mul_genB_pos]
  by_cases hpar : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hpar).elim, ckWordLengthFormula_def, ckWordLengthFormula_def]
    have hnot : ¬ (k = 0 ∧ n = 0) := fun h ↦ hk.ne' h.1
    simp only [hnot, ↓reduceIte]; split_ifs <;> omega
  · have hn0 : n ≠ 0 := fun h0 ↦ hpar (h0 ▸ ⟨0, rfl⟩)
    rw [ite_eq_right_iff.mpr fun h ↦ (hpar h).elim, ckWordLengthFormula_of_n_ne_zero _ _ hn0,
      ckWordLengthFormula_of_n_ne_zero _ _ hn0]; omega

/-- Every element `(k, m, n)` with `k < 0` and `|k| ≤ m` is not a dead end in
`CentralKleinGroup`. -/
theorem not_isDeadEndElement_of_k_neg_abs_le_m {k m n : ℤ} (hk : k < 0) (hkm : |k| ≤ m) :
    ¬ IsDeadEndElement ckGenerators (ckNormalFormEquiv.symm ⟨k, m, n⟩) := by
  by_cases hev : Even n
  · exact not_isDeadEnd_of_step (.b, true) (by rw [step_b_of_k_neg_le_m_even hk hkm hev]; omega)
  · have hn0 : n ≠ 0 := fun h0 ↦ hev (h0 ▸ ⟨0, rfl⟩)
    refine not_isDeadEnd_of_step (.b, false) ?_
    rw [ckNormalFormEquiv_ckLetter, mul_genB_neg, ite_eq_right_iff.mpr fun h ↦ (hev h).elim,
      ckWordLengthFormula_of_n_ne_zero _ _ hn0, ckWordLengthFormula_of_n_ne_zero _ _ hn0]
    omega

/-- Every element `(k, m, n)` with `k < 0` and `m ≤ |k|` is not a dead end in
`CentralKleinGroup`. -/
theorem not_isDeadEndElement_of_k_neg_abs_ge_m {k m n : ℤ} (hk : k < 0) (hkm : m ≤ |k|) :
    ¬ IsDeadEndElement ckGenerators (ckNormalFormEquiv.symm ⟨k, m, n⟩) :=
  (eq_or_lt_of_le hkm).elim (fun heq ↦ not_isDeadEndElement_of_k_neg_abs_le_m hk heq.symm.le)
    fun hlt ↦ not_isDeadEnd_of_step (.b, false) (by rw [step_b_inv_of_k_neg_gt_m hk hlt]; omega)

/-- Every element `(k, m, n)` with `0 < k` and `0 < m` is not a dead end in
`CentralKleinGroup`. -/
theorem not_isDeadEndElement_of_k_pos_m_pos {k m n : ℤ} (hk : 0 < k) (hm : 0 < m) :
    ¬ IsDeadEndElement ckGenerators (ckNormalFormEquiv.symm ⟨k, m, n⟩) :=
  not_isDeadEnd_of_step (.b, true) (by rw [step_b_of_k_pos hk hm.le]; omega)

/-- Global absence of dead-end elements in `CentralKleinGroup`, proved from the strict-prefix
standard geodesic language `ckFullStandardLanguage`. -/
theorem not_isDeadEndElement_centralKleinGroup (g : CentralKleinGroup) :
    ¬ IsDeadEndElement ckGenerators g :=
  not_isDeadEndElement_of_strictPrefix_language ckGenerators ckFullStandardLanguage
    (fun _ hw ↦ ckFullStandardLanguage_isGeodesic hw) exists_ckFullStandardLanguage_rep
    (fun _ hw ↦ exists_strictPrefix_ckFullStandardLanguage hw) g

/-- No element of `CentralKleinGroup` is a strict dead end. -/
theorem not_isStrictDeadEndElement_centralKleinGroup (g : CentralKleinGroup) :
    ¬ IsStrictDeadEndElement ckGenerators g :=
  fun hg ↦ not_isDeadEndElement_centralKleinGroup g hg.isDeadEndElement

/-- Metric dead-end freeness: `CentralKleinGroup` has no dead ends at depth `1` with respect to
`Group.wordLength ckSymmGenSet`. -/
theorem not_groupIsDeadEnd_centralKleinGroup (g : CentralKleinGroup) :
    ¬ Group.IsDeadEnd (fun x ↦ (Group.wordLength ckSymmGenSet x : ℝ)) 1 g := by
  have hfun : (fun x ↦ (Group.wordLength ckSymmGenSet x : ℝ)) =
      fun x ↦ (Group.wordLength (Set.range ckGenerators.val) x : ℝ) := by
    ext x; rw [ckGenerators_def, presentedGenerators_val, range_of_ckRelators,
      wordLength_pair_eq_ckSymmGenSet]
  rw [hfun, ← isDeadEndElement_iff_groupIsDeadEnd]; exact not_isDeadEndElement_centralKleinGroup g

/-- No signed generator word is a dead-end word in `CentralKleinGroup`. -/
theorem not_isDeadEndWord_centralKleinGroup (w : List (Gen × Bool)) :
    ¬ IsDeadEndWord ckGenerators w := fun hw ↦ not_isDeadEndElement_centralKleinGroup _ hw.2

/-! ### Geodesic Continuations and Boundary Sharpness Counterexamples -/

/-- Universal continuation criterion: *every* geodesic representative of `g` extends geodesically
by `s` if and only if right multiplication by `ckLetter s` increases `ckWordLengthFormula`
by `1`. -/
theorem forall_isGeodesic_append_singleton_iff (g : CentralKleinGroup) (s : Gen × Bool) :
    (∀ w : List (Gen × Bool), ckGenerators.IsGeodesic w → ckEval w = g →
      ckGenerators.IsGeodesic (w ++ [s])) ↔
    ckWordLengthFormula (ckNormalFormEquiv g * ckNormalFormEquiv (ckLetter s)) =
      ckWordLengthFormula (ckNormalFormEquiv g) + 1 := by
  constructor
  · intro hall
    obtain ⟨w, hw_geo, hw_prod⟩ := ckGenerators.exists_isGeodesic g
    rw [ckGenerators_wordProd_eq_ckEval] at hw_prod
    have hws := hall w hw_geo hw_prod
    rw [ckGenerators_isGeodesic_iff, ckEval_append, ckEval_singleton, hw_prod,
      wordLength_ckSymmGenSet_eq, map_mul, List.length_append, List.length_singleton] at hws
    rw [ckGenerators_isGeodesic_iff, hw_prod, wordLength_ckSymmGenSet_eq] at hw_geo; omega
  · intro hstep w hw_geo hw_eval
    rw [ckGenerators_isGeodesic_iff, hw_eval, wordLength_ckSymmGenSet_eq] at hw_geo
    rw [ckGenerators_isGeodesic_iff, ckEval_append, ckEval_singleton, hw_eval,
      wordLength_ckSymmGenSet_eq, map_mul, hstep, hw_geo, List.length_append,
      List.length_singleton]

private lemma isGeodesic_append_a_of_one_le_n {k m n : ℤ} (hn : 1 ≤ n)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (hev : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    ckGenerators.IsGeodesic (w ++ [(.a, true)]) := by
  refine (forall_isGeodesic_append_singleton_iff _ (.a, true)).mpr ?_ w hw hev
  rw [ckNormalFormEquiv.apply_symm_apply, ckNormalFormEquiv_ckLetter, mul_genA_pos,
    ckWordLengthFormula_of_n_ne_zero k m (by omega),
    ckWordLengthFormula_of_n_ne_zero k m (by omega)]; omega

/-- Vertical continuation for $k < 0 \land m < |k|$ (valid at all $n \in \mathbb{Z}$, including
$n = 0$): every geodesic representative of $(k, m, n)$ continues geodesically with $b^{-1}$. -/
theorem isGeodesic_append_b_inv_of_k_neg_gt_m {k m n : ℤ} (hk : k < 0) (hkm : m < |k|)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (hev : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    ckGenerators.IsGeodesic (w ++ [(.b, false)]) :=
  (forall_isGeodesic_append_singleton_iff _ (.b, false)).mpr
    (by rw [ckNormalFormEquiv.apply_symm_apply]; exact step_b_inv_of_k_neg_gt_m hk hkm) w hw hev

/-- First geodesic continuation regime ($k < 0$, $m < |k|$, $1 \le n$): every geodesic
representative of $(k, m, n)$ continues geodesically with both $a$ and $b^{-1}$. -/
theorem isGeodesic_append_of_k_neg_gt_m {k m n : ℤ} (hk : k < 0) (hkm : m < |k|) (hn : 1 ≤ n)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (hev : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    ckGenerators.IsGeodesic (w ++ [(.a, true)]) ∧
      ckGenerators.IsGeodesic (w ++ [(.b, false)]) :=
  ⟨isGeodesic_append_a_of_one_le_n hn hw hev, isGeodesic_append_b_inv_of_k_neg_gt_m hk hkm hw hev⟩

/-- Vertical continuation for $k < 0$, $|k| \le m$, and $n \bmod 2 = 0$ (valid for all even
$n \in \mathbb{Z}$, including $n = 0$): every geodesic representative of $(k, m, n)$ continues
geodesically with $b$. -/
theorem isGeodesic_append_b_of_k_neg_le_m_even {k m n : ℤ} (hk : k < 0) (hkm : |k| ≤ m)
    (heven : n % 2 = 0) {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (hev : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    ckGenerators.IsGeodesic (w ++ [(.b, true)]) :=
  (forall_isGeodesic_append_singleton_iff _ (.b, true)).mpr
    (by rw [ckNormalFormEquiv.apply_symm_apply]
        exact step_b_of_k_neg_le_m_even hk hkm (Int.even_iff.mpr heven)) w hw hev

/-- Second geodesic continuation regime ($k < 0$, $|k| \le m$, $n \bmod 2 = 0$, $1 \le n$): every
geodesic representative of $(k, m, n)$ continues geodesically with both $a$ and $b$. -/
theorem isGeodesic_append_of_k_neg_le_m_even {k m n : ℤ} (hk : k < 0) (hkm : |k| ≤ m)
    (heven : n % 2 = 0) (hn : 1 ≤ n) {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (hev : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    ckGenerators.IsGeodesic (w ++ [(.a, true)]) ∧
      ckGenerators.IsGeodesic (w ++ [(.b, true)]) :=
  ⟨isGeodesic_append_a_of_one_le_n hn hw hev,
    isGeodesic_append_b_of_k_neg_le_m_even hk hkm heven hw hev⟩

/-- Third geodesic continuation regime ($k < 0$, $|k| \le m$, $n \bmod 2 \neq 0$, $0 \le n$):
every geodesic representative of $(k, m, n)$ continues geodesically with both $a$ and $b^{-1}$. -/
theorem isGeodesic_append_of_k_neg_le_m_odd {k m n : ℤ} (hk : k < 0) (hkm : |k| ≤ m)
    (hodd : n % 2 ≠ 0) (hn : 0 ≤ n) {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (hev : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    ckGenerators.IsGeodesic (w ++ [(.a, true)]) ∧
      ckGenerators.IsGeodesic (w ++ [(.b, false)]) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hodd rfl
  have hn1 : 1 ≤ n := by omega
  refine ⟨isGeodesic_append_a_of_one_le_n hn1 hw hev, ?_⟩
  refine (forall_isGeodesic_append_singleton_iff _ (.b, false)).mpr ?_ w hw hev
  have hnot_even : ¬ Even n := fun he ↦ hodd (Int.even_iff.mp he)
  have hk_abs : |k| = -k := abs_of_neg hk
  have hkm1 : |k - 1| ≤ m + 1 := by rw [abs_of_neg (by omega)]; omega
  rw [ckNormalFormEquiv.apply_symm_apply, ckNormalFormEquiv_ckLetter, mul_genB_neg,
    ite_eq_right_iff.mpr fun h ↦ (hnot_even h).elim,
    ckWordLengthFormula_of_k_neg_abs_le_m (by omega) hkm1 hn1,
    ckWordLengthFormula_of_k_neg_abs_le_m hk hkm hn1]; omega

/-- Vertical continuation for $0 < k$ and $0 \le m$ (valid at all $n \in \mathbb{Z}$, including
$n = 0$): every geodesic representative of $(k, m, n)$ continues geodesically with $b$. -/
theorem isGeodesic_append_b_of_k_pos {k m n : ℤ} (hk : 0 < k) (hm : 0 ≤ m)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (hev : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    ckGenerators.IsGeodesic (w ++ [(.b, true)]) :=
  (forall_isGeodesic_append_singleton_iff _ (.b, true)).mpr
    (by rw [ckNormalFormEquiv.apply_symm_apply]; exact step_b_of_k_pos hk hm) w hw hev

/-- Fourth geodesic continuation regime ($0 < k$, $0 \le m$, $1 \le n$): every geodesic
representative of $(k, m, n)$ continues geodesically with both $a$ and $b$. -/
theorem isGeodesic_append_of_k_pos {k m n : ℤ} (hk : 0 < k) (hm : 0 ≤ m) (hn : 1 ≤ n)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (hev : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    ckGenerators.IsGeodesic (w ++ [(.a, true)]) ∧
      ckGenerators.IsGeodesic (w ++ [(.b, true)]) :=
  ⟨isGeodesic_append_a_of_one_le_n hn hw hev, isGeodesic_append_b_of_k_pos hk hm hw hev⟩

private lemma not_isGeodesic_append_of_wordLength_le {g : CentralKleinGroup} {p : Gen × Bool}
    (hle : ckGenerators.wordLength (g * ckLetter p) ≤ ckGenerators.wordLength g)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w) (hev : ckEval w = g) :
    ¬ ckGenerators.IsGeodesic (w ++ [p]) := by
  intro hws
  have h1 : ckGenerators.wordLength g = w.length :=
    hev ▸ ckGenerators_wordLength_eq (ckEval w) ▸ (ckGenerators_isGeodesic_iff w).mp hw
  have h2 : ckGenerators.wordLength (g * ckLetter p) = w.length + 1 := by
    have hg := (ckGenerators_isGeodesic_iff (w ++ [p])).mp hws
    rwa [ckEval_append, ckEval_singleton, hev, ← ckGenerators_wordLength_eq, List.length_append,
      List.length_singleton] at hg
  omega

private lemma wl_symm (x : CKNormalForm) :
    ckGenerators.wordLength (ckNormalFormEquiv.symm x) = ckWordLengthFormula x := by
  rw [wordLength_centralKleinGroup_eq, ckNormalFormEquiv.apply_symm_apply]

private lemma wl_symm_mul (x : CKNormalForm) (g : CentralKleinGroup) :
    ckGenerators.wordLength (ckNormalFormEquiv.symm x * g) =
      ckWordLengthFormula (x * ckNormalFormEquiv g) := by
  rw [wordLength_centralKleinGroup_eq, map_mul, ckNormalFormEquiv.apply_symm_apply]

/-- Universal obstruction at $n = 0$: for *every* $k \neq 0$ and $m \in \mathbb{Z}$, right
multiplication by $a$ or $a^{-1}$ strictly decreases the word length of $(k, m, 0)$ from
$|k + m| + |k| + 2$ to $|k + m| + |k| + 1$, so *no* geodesic representative of $(k, m, 0)$
continues geodesically with $a$ or $a^{-1}$. -/
theorem not_isGeodesic_append_a_of_n_zero_k_ne_zero {k : ℤ} (hk : k ≠ 0) (m : ℤ) (s : Bool)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (hev : ckEval w = ckNormalFormEquiv.symm ⟨k, m, 0⟩) :
    ¬ ckGenerators.IsGeodesic (w ++ [(.a, s)]) := by
  refine not_isGeodesic_append_of_wordLength_le ?_ hw hev
  rw [wl_symm_mul, wl_symm, ckWordLengthFormula_of_n_zero hk m, ckNormalFormEquiv_ckLetter]
  cases s
  · rw [mul_genA_neg, ckWordLengthFormula_of_n_ne_zero k m (by omega)]; omega
  · rw [mul_genA_pos, ckWordLengthFormula_of_n_ne_zero k m (by omega)]; omega

/-- Boundary counterexample at $n = 0$ for the first continuation regime ($k < 0 \land m < |k|$,
$m \ge 0, n \ge 0$): $(-1, 0, 0)$ has word length $4$ while $(-1, 0, 0) \cdot a = (-1, 0, 1)$ has
word length $3$, so no geodesic representative of $(-1, 0, 0)$ continues geodesically with $a$. -/
theorem counterexample_branch1_n_zero :
    (-1 : ℤ) < 0 ∧ (0 : ℤ) < |-1| ∧ (0 : ℤ) ≤ 0 ∧
      ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨-1, 0, 0⟩) = 4 ∧
      ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨-1, 0, 0⟩ * ckA) = 3 ∧
      ∀ w : List (Gen × Bool), ckGenerators.IsGeodesic w →
        ckEval w = ckNormalFormEquiv.symm ⟨-1, 0, 0⟩ →
        ¬ ckGenerators.IsGeodesic (w ++ [(.a, true)]) :=
  ⟨by omega, by decide, le_rfl, by rw [wl_symm]; decide,
    by rw [wl_symm_mul, ckNormalFormEquiv_ckA]; decide,
    fun _ hw hev ↦ not_isGeodesic_append_a_of_n_zero_k_ne_zero (by omega) 0 true hw hev⟩

/-- Boundary counterexample at $n = 0$ for the second continuation regime ($k < 0 \land |k| \le m$,
$n \bmod 2 = 0$, $m \ge 0, n \ge 0$): $(-1, 1, 0)$ has word length $3$ while
$(-1, 1, 0) \cdot a = (-1, 1, 1)$ has word length $2$, so no geodesic representative of
$(-1, 1, 0)$ continues geodesically with $a$. -/
theorem counterexample_branch2_n_zero :
    (-1 : ℤ) < 0 ∧ |(-1 : ℤ)| ≤ 1 ∧ (0 : ℤ) % 2 = 0 ∧ (0 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 0 ∧
      ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨-1, 1, 0⟩) = 3 ∧
      ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨-1, 1, 0⟩ * ckA) = 2 ∧
      ∀ w : List (Gen × Bool), ckGenerators.IsGeodesic w →
        ckEval w = ckNormalFormEquiv.symm ⟨-1, 1, 0⟩ →
        ¬ ckGenerators.IsGeodesic (w ++ [(.a, true)]) :=
  ⟨by omega, by decide, rfl, by omega, le_rfl, by rw [wl_symm]; decide,
    by rw [wl_symm_mul, ckNormalFormEquiv_ckA]; decide,
    fun _ hw hev ↦ not_isGeodesic_append_a_of_n_zero_k_ne_zero (by omega) 1 true hw hev⟩

/-- Boundary counterexamples at $n = 0$ for the fourth continuation regime ($k > 0$, $m \ge 0,
n \ge 0$, both at $m = 0$ and at $m = 1 > 0$): $(1, 0, 0)$ has word length $4$ while $(1, 0, 1)$
has word length $3$, and $(1, 1, 0)$ has word length $5$ while $(1, 1, 1)$ has word length $4$, so
neither admits any geodesic representative continuing with $a$. -/
theorem counterexample_branch4_n_zero :
    (0 : ℤ) < 1 ∧ (0 : ℤ) < 1 ∧
      ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨1, 0, 0⟩) = 4 ∧
      ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨1, 0, 0⟩ * ckA) = 3 ∧
      ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨1, 1, 0⟩) = 5 ∧
      ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨1, 1, 0⟩ * ckA) = 4 ∧
      (∀ w : List (Gen × Bool), ckGenerators.IsGeodesic w →
        ckEval w = ckNormalFormEquiv.symm ⟨1, 0, 0⟩ →
        ¬ ckGenerators.IsGeodesic (w ++ [(.a, true)])) ∧
      (∀ w : List (Gen × Bool), ckGenerators.IsGeodesic w →
        ckEval w = ckNormalFormEquiv.symm ⟨1, 1, 0⟩ →
        ¬ ckGenerators.IsGeodesic (w ++ [(.a, true)])) :=
  ⟨by omega, by omega, by rw [wl_symm]; decide,
    by rw [wl_symm_mul, ckNormalFormEquiv_ckA]; decide, by rw [wl_symm]; decide,
    by rw [wl_symm_mul, ckNormalFormEquiv_ckA]; decide,
    fun _ hw hev ↦ not_isGeodesic_append_a_of_n_zero_k_ne_zero (by omega) 0 true hw hev,
    fun _ hw hev ↦ not_isGeodesic_append_a_of_n_zero_k_ne_zero (by omega) 1 true hw hev⟩

/-- Sharpness witness for the $n \ge 0$ standing convention in the third continuation regime:
$(-1, 1, -3)$ satisfies $k < 0$, $|k| \le m$, and $n \bmod 2 \neq 0$, has word length $4$, while
$(-1, 1, -3) \cdot a = (-1, 1, -2)$ has word length $3$. -/
theorem counterexample_branch3_neg_n :
    (-1 : ℤ) < 0 ∧ |(-1 : ℤ)| ≤ 1 ∧ (-3 : ℤ) % 2 ≠ 0 ∧
      ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨-1, 1, -3⟩) = 4 ∧
      ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨-1, 1, -3⟩ * ckA) = 3 ∧
      ∀ w : List (Gen × Bool), ckGenerators.IsGeodesic w →
        ckEval w = ckNormalFormEquiv.symm ⟨-1, 1, -3⟩ →
        ¬ ckGenerators.IsGeodesic (w ++ [(.a, true)]) := by
  have hl1 : ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨-1, 1, -3⟩) = 4 := by
    rw [wl_symm]; decide
  have hl2 : ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨-1, 1, -3⟩ * ckA) = 3 := by
    rw [wl_symm_mul, ckNormalFormEquiv_ckA]; decide
  exact ⟨by omega, by decide, by decide, hl1, hl2, fun _ hw hev ↦
    not_isGeodesic_append_of_wordLength_le (p := (.a, true))
      (by rw [ckLetter_a_true, hl1, hl2]; omega) hw hev⟩

/-- Sharpness witness for the $m \ge 0$ standing convention in the fourth continuation regime:
$(1, -2, 2)$ satisfies $k > 0$ and $1 \le n$, has word length $4$, while
$(1, -2, 2) \cdot b = (1, -1, 2)$ has word length $3$, so no geodesic representative continues
geodesically with $b$. -/
theorem counterexample_branch4_neg_m :
    (0 : ℤ) < 1 ∧ (1 : ℤ) ≤ 2 ∧
      ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨1, -2, 2⟩) = 4 ∧
      ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨1, -2, 2⟩ * ckB) = 3 ∧
      ∀ w : List (Gen × Bool), ckGenerators.IsGeodesic w →
        ckEval w = ckNormalFormEquiv.symm ⟨1, -2, 2⟩ →
        ¬ ckGenerators.IsGeodesic (w ++ [(.b, true)]) := by
  have hl1 : ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨1, -2, 2⟩) = 4 := by
    rw [wl_symm]; decide
  have hl2 : ckGenerators.wordLength (ckNormalFormEquiv.symm ⟨1, -2, 2⟩ * ckB) = 3 := by
    rw [wl_symm_mul, ckNormalFormEquiv_ckB]; decide
  exact ⟨by omega, by omega, hl1, hl2, fun _ hw hev ↦
    not_isGeodesic_append_of_wordLength_le (p := (.b, true))
      (by rw [ckLetter_b_true, hl1, hl2]; omega) hw hev⟩

end Papers.arxiv_2204_07383

end
