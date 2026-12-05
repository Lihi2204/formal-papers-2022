module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12375.PivotAlgorithm

/-!
# Backward-Marking Negative-Minor Witness

This module formalizes the $O(n^2)$ backward-marking procedure (`\label{claim-alg-works}` item 4)
that locates a strictly negative consecutive minor of `basisChangeMatrix R a e` whenever
`pivotAlgReport a e` reports `.notTnn`, following Section 3.1 of Galvin and Zhang
(`main.tex`).

## Main declarations

- `Papers.arxiv_2208_12375.IsNegPivotWitnessAt`, `Papers.arxiv_2208_12375.maxPosColBefore`,
  `Papers.arxiv_2208_12375.negWitnessMarks`, `Papers.arxiv_2208_12375.negWitnessLen`,
  `Papers.arxiv_2208_12375.negWitnessTurns`, `Papers.arxiv_2208_12375.negWitnessRows`,
  `Papers.arxiv_2208_12375.negWitnessCols`, `Papers.arxiv_2208_12375.negWitnessOps`,
  `Papers.arxiv_2208_12375.negWitnessOps_le`:
  backward-marking algorithm and quadratic operation bound.
- `Papers.arxiv_2208_12375.det_submatrix_gridPathMatrix_lt_zero_of_negWitness`,
  `Papers.arxiv_2208_12375.pivotAlgReport_notTnn_spec`:
  proof that all non-intersecting path tuples carry non-positive weight and at least one canonical
  single-turn tuple carries strictly negative weight, witnessing `¬ IsTotallyNonneg`.

## Source correspondence

Source file: `main.tex`, Section 3.1:
- `\label{claim-alg-works}` item 4 (`main.tex:536, 574-619`): `IsNegPivotWitnessAt`,
  `negWitnessMarks`, `negWitnessOps_le`, `det_submatrix_gridPathMatrix_lt_zero_of_negWitness`,
  `pivotAlgReport_notTnn_spec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Finset Digraph

section NegWitnessDefs

variable {n : ℕ} {R : Type*} [Zero R] [LinearOrder R]

/-- Hypothesis bundle at the first negative entry `(m, k₀)` (`k₀ ≤ m`) in column-by-column
scanning: columns `< k₀` are nonnegative below the diagonal with positives strictly above zeros,
column `k₀` is strictly positive strictly above row `m`, and `A m k₀ < 0`. -/
def IsNegPivotWitnessAt (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) : Prop :=
  k₀ ≤ m ∧ (∀ j : Fin n, j < k₀ → ∀ i : Fin n, j ≤ i → 0 ≤ A i j) ∧
    (∀ j : Fin n, j < k₀ → ∀ i₁ i₂ : Fin n, j ≤ i₁ → i₁ ≤ i₂ → A i₁ j = 0 → A i₂ j = 0) ∧
    (∀ i : Fin n, k₀ ≤ i → i < m → 0 < A i k₀) ∧ A m k₀ < 0

lemma isNegPivotWitnessAt_def (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    IsNegPivotWitnessAt A m k₀ = (k₀ ≤ m ∧
      (∀ j : Fin n, j < k₀ → ∀ i : Fin n, j ≤ i → 0 ≤ A i j) ∧
      (∀ j : Fin n, j < k₀ → ∀ i₁ i₂ : Fin n, j ≤ i₁ → i₁ ≤ i₂ → A i₁ j = 0 → A i₂ j = 0) ∧
      (∀ i : Fin n, k₀ ≤ i → i < m → 0 < A i k₀) ∧ A m k₀ < 0) := rfl

lemma IsNegPivotWitnessAt.le {A : Matrix (Fin n) (Fin n) R} {m k₀ : Fin n}
    (hW : IsNegPivotWitnessAt A m k₀) : k₀ ≤ m := hW.1
lemma IsNegPivotWitnessAt.col_nonneg {A : Matrix (Fin n) (Fin n) R} {m k₀ : Fin n}
    (hW : IsNegPivotWitnessAt A m k₀) {j i : Fin n} (hj : j < k₀) (hji : j ≤ i) : 0 ≤ A i j :=
  hW.2.1 j hj i hji
lemma IsNegPivotWitnessAt.zero_below_zero {A : Matrix (Fin n) (Fin n) R} {m k₀ : Fin n}
    (hW : IsNegPivotWitnessAt A m k₀) {j i₁ i₂ : Fin n} (hj : j < k₀) (hji : j ≤ i₁)
    (hii : i₁ ≤ i₂) (hz : A i₁ j = 0) : A i₂ j = 0 := hW.2.2.1 j hj i₁ i₂ hji hii hz
lemma IsNegPivotWitnessAt.col_pos_above {A : Matrix (Fin n) (Fin n) R} {m k₀ : Fin n}
    (hW : IsNegPivotWitnessAt A m k₀) {i : Fin n} (hki : k₀ ≤ i) (him : i < m) : 0 < A i k₀ :=
  hW.2.2.2.1 i hki him
lemma IsNegPivotWitnessAt.entry_neg {A : Matrix (Fin n) (Fin n) R} {m k₀ : Fin n}
    (hW : IsNegPivotWitnessAt A m k₀) : A m k₀ < 0 := hW.2.2.2.2
lemma IsNegPivotWitnessAt.col_pos_of_pos_below {A : Matrix (Fin n) (Fin n) R} {m k₀ : Fin n}
    (hW : IsNegPivotWitnessAt A m k₀) {j i₁ i₂ : Fin n} (hj : j < k₀) (hji : j ≤ i₁)
    (hii : i₁ ≤ i₂) (hpos : 0 < A i₂ j) : 0 < A i₁ j :=
  (lt_or_eq_of_le (hW.col_nonneg hj hji)).elim id fun h0 ↦
    absurd (hW.zero_below_zero hj hji hii h0.symm) (ne_of_gt hpos)

/-- Maximal column index `j < k` with `0 < A r j`, or `none` if every column `< k` in row `r`
has weight `≤ 0`. -/
def maxPosColBefore (A : Matrix (Fin n) (Fin n) R) (r k : Fin n) : Option (Fin n) :=
  ((List.finRange k.1).reverse.find? fun j ↦
    decide (0 < A r ⟨j.1, lt_trans j.2 k.2⟩)).map fun j ↦ ⟨j.1, lt_trans j.2 k.2⟩

lemma maxPosColBefore_def (A : Matrix (Fin n) (Fin n) R) (r k : Fin n) :
    maxPosColBefore A r k = ((List.finRange k.1).reverse.find? fun j ↦
      decide (0 < A r ⟨j.1, lt_trans j.2 k.2⟩)).map fun j ↦ ⟨j.1, lt_trans j.2 k.2⟩ := rfl

/-- `maxPosColBefore A r k = none` iff every column `j < k` in row `r` is `≤ 0`. -/
theorem maxPosColBefore_none_iff (A : Matrix (Fin n) (Fin n) R) (r k : Fin n) :
    maxPosColBefore A r k = none ↔ ∀ j : Fin n, j < k → A r j ≤ 0 := by
  rw [maxPosColBefore_def, Option.map_eq_none_iff, List.find?_eq_none]
  simp only [List.mem_reverse, List.mem_finRange, decide_eq_true_eq, not_lt, forall_const]
  exact ⟨fun h j hjk ↦ h ⟨j.1, hjk⟩, fun h j ↦ h ⟨j.1, lt_trans j.2 k.2⟩ j.2⟩

/-- `maxPosColBefore A r k = some j` iff `j < k`, `0 < A r j`, and every column `j'` strictly
between `j` and `k` has `A r j' ≤ 0`. -/
theorem maxPosColBefore_some_iff (A : Matrix (Fin n) (Fin n) R) (r k j : Fin n) :
    maxPosColBefore A r k = some j ↔
      j < k ∧ 0 < A r j ∧ ∀ j' : Fin n, j < j' → j' < k → A r j' ≤ 0 := by
  rw [maxPosColBefore_def, Option.map_eq_some_iff]; constructor
  · rintro ⟨d, hd, hdj⟩
    obtain ⟨hd_pred, t, _, ht_get, ht_before⟩ := List.find?_eq_some_iff_getElem.mp hd
    rw [List.getElem_reverse] at ht_get
    simp only [List.length_finRange, List.getElem_finRange] at ht_get
    have hd_val : d.1 = k.1 - 1 - t := by simpa using (congrArg Fin.val ht_get).symm
    have hj_eq : (⟨d.1, lt_trans d.2 k.2⟩ : Fin n) = j := hdj
    have hj_val : j.1 = d.1 := (congrArg Fin.val hj_eq).symm
    refine ⟨Fin.lt_def.mpr (hj_eq ▸ d.2), hj_eq ▸ of_decide_eq_true hd_pred, fun j' h1 h2 ↦ ?_⟩
    have hfalse := ht_before (k.1 - 1 - j'.1)
      (by have : j.1 < j'.1 := h1; have : j'.1 < k.1 := h2; omega)
    rw [List.getElem_reverse] at hfalse
    simp only [List.length_finRange, List.getElem_finRange, Fin.val_cast, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt] at hfalse
    exact (Fin.ext (by have : j'.1 < k.1 := h2; dsimp only; omega) :
      (⟨k.1 - 1 - (k.1 - 1 - j'.1), lt_trans (by omega) k.2⟩ : Fin n) = j') ▸ hfalse
  · rintro ⟨hjk, hpos, hmax⟩; have hjk' : j.1 < k.1 := hjk
    refine ⟨⟨j.1, hjk⟩, List.find?_eq_some_iff_getElem.mpr
      ⟨by simpa using hpos, k.1 - 1 - j.1, by simp; omega, ?_, fun t ht ↦ ?_⟩, Fin.ext rfl⟩
    · rw [List.getElem_reverse]; simp only [List.length_finRange, List.getElem_finRange]
      ext; simp; omega
    · rw [List.getElem_reverse]
      simp only [List.length_finRange, List.getElem_finRange, Fin.val_cast, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt]
      exact hmax ⟨k.1 - 1 - t, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
        (Fin.lt_def.mpr (by dsimp only; omega))

/-- Number of column-entry comparisons performed by `maxPosColBefore A r k`. -/
def maxPosColBeforeOps (A : Matrix (Fin n) (Fin n) R) (r k : Fin n) : ℕ :=
  match maxPosColBefore A r k with | none => k.1 | some j => k.1 - j.1

lemma maxPosColBeforeOps_def (A : Matrix (Fin n) (Fin n) R) (r k : Fin n) :
    maxPosColBeforeOps A r k =
      match maxPosColBefore A r k with | none => k.1 | some j => k.1 - j.1 := rfl

/-- Recursive backward marking list `[k_l, ..., k_0]` starting at row `r` and column `k`. -/
def negWitnessMarksAux (A : Matrix (Fin n) (Fin n) R) : ℕ → Fin n → List (Fin n)
  | 0, k => [k]
  | r + 1, k => if hr : r < n then match maxPosColBefore A ⟨r, hr⟩ k with
      | none => [k] | some j => negWitnessMarksAux A r j ++ [k] else [k]

/-- Definitional characterization of `negWitnessMarksAux`. -/
theorem negWitnessMarksAux_def (A : Matrix (Fin n) (Fin n) R) (r : ℕ) (k : Fin n) :
    negWitnessMarksAux A r k = match r with
      | 0 => [k]
      | m + 1 => if hm : m < n then match maxPosColBefore A ⟨m, hm⟩ k with
          | none => [k] | some j => negWitnessMarksAux A m j ++ [k] else [k] := by
  cases r <;> rfl

/-- Base case of `negWitnessMarksAux` at row `0`. -/
@[simp, grind =]
theorem negWitnessMarksAux_zero (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    negWitnessMarksAux A 0 k = [k] := rfl

/-- Recursive step of `negWitnessMarksAux` at row `r + 1`. -/
@[simp, grind =]
theorem negWitnessMarksAux_succ (A : Matrix (Fin n) (Fin n) R) (r : ℕ) (k : Fin n) :
    negWitnessMarksAux A (r + 1) k = if hr : r < n then
      match maxPosColBefore A ⟨r, hr⟩ k with
      | none => [k] | some j => negWitnessMarksAux A r j ++ [k]
    else [k] := rfl

/-- Recursive operation counter for `negWitnessMarksAux`. -/
def negWitnessMarksOpsAux (A : Matrix (Fin n) (Fin n) R) : ℕ → Fin n → ℕ
  | 0, _ => 1
  | r + 1, k => if hr : r < n then maxPosColBeforeOps A ⟨r, hr⟩ k + 1 +
      match maxPosColBefore A ⟨r, hr⟩ k with | none => 0 | some j => negWitnessMarksOpsAux A r j
    else 1

private lemma negWitnessMarksOpsAux_le (A : Matrix (Fin n) (Fin n) R) :
    ∀ (r : ℕ) (k : Fin n), negWitnessMarksOpsAux A r k ≤ r + 1 + k.1
  | 0, k => by simp [negWitnessMarksOpsAux]
  | r + 1, k => by
    rw [negWitnessMarksOpsAux]; by_cases hr : r < n
    · rw [dite_eq_left hr]; cases hscan : maxPosColBefore A ⟨r, hr⟩ k with
      | none => simp [maxPosColBeforeOps_def, hscan]
      | some j =>
        have hlt : j.1 < k.1 := ((maxPosColBefore_some_iff A ⟨r, hr⟩ k j).mp hscan).1
        have ih := negWitnessMarksOpsAux_le A r j
        simp only [maxPosColBeforeOps_def, hscan]
        have := Nat.sub_add_cancel hlt.le; omega
    · rw [dite_eq_right hr]; omega

private lemma negWitnessMarksAux_length_pos (A : Matrix (Fin n) (Fin n) R) :
    ∀ (r : ℕ) (k : Fin n), 0 < (negWitnessMarksAux A r k).length
  | 0, k => by simp [negWitnessMarksAux]
  | r + 1, k => by
    rw [negWitnessMarksAux]
    split_ifs with hr <;> [cases maxPosColBefore A ⟨r, hr⟩ k <;> simp; simp]

private lemma negWitnessMarksAux_length_le (A : Matrix (Fin n) (Fin n) R) :
    ∀ (r : ℕ) (k : Fin n),
      (negWitnessMarksAux A r k).length - 1 ≤ r ∧ (negWitnessMarksAux A r k).length - 1 ≤ k.1
  | 0, k => by simp [negWitnessMarksAux]
  | r + 1, k => by
    rw [negWitnessMarksAux]; split_ifs with hr
    · cases hscan : maxPosColBefore A ⟨r, hr⟩ k with
      | none => simp
      | some j =>
        have : j.1 < k.1 := ((maxPosColBefore_some_iff A ⟨r, hr⟩ k j).mp hscan).1
        have := negWitnessMarksAux_length_pos A r j
        obtain ⟨ih1, ih2⟩ := negWitnessMarksAux_length_le A r j
        dsimp only; simp only [List.length_append, List.length_singleton]; omega
    · simp

private lemma negWitnessMarksAux_getLast (A : Matrix (Fin n) (Fin n) R) :
    ∀ (r : ℕ) (k : Fin n),
      (negWitnessMarksAux A r k)[(negWitnessMarksAux A r k).length - 1]'(Nat.sub_lt
        (negWitnessMarksAux_length_pos A r k) Nat.zero_lt_one) = k
  | 0, k => by simp [negWitnessMarksAux]
  | r + 1, k => by
    have hform : negWitnessMarksAux A (r + 1) k = [k] ∨
        ∃ j, negWitnessMarksAux A (r + 1) k = negWitnessMarksAux A r j ++ [k] := by
      rw [negWitnessMarksAux.eq_2]; split_ifs with hr
      · cases maxPosColBefore A ⟨r, hr⟩ k with
        | none => left; rfl | some j => right; exact ⟨j, rfl⟩
      · left; rfl
    rcases hform with hL | ⟨j, hL⟩ <;> (simp only [hL]; simp)

private lemma negWitnessMarksAux_spec (A : Matrix (Fin n) (Fin n) R) :
    ∀ (r : ℕ) (hrn : r < n) (k : Fin n),
      (negWitnessMarksAux A r k).Pairwise (· < ·) ∧
        (∀ (t : ℕ) (ht : t + 1 < (negWitnessMarksAux A r k).length),
          maxPosColBefore A ⟨r - ((negWitnessMarksAux A r k).length - 1) + t, by
            have := (negWitnessMarksAux_length_le A r k).1; omega⟩
            ((negWitnessMarksAux A r k)[t + 1]'ht) =
            some ((negWitnessMarksAux A r k)[t]'(by omega))) ∧
        (r - ((negWitnessMarksAux A r k).length - 1) = 0 ∨
          (0 < r - ((negWitnessMarksAux A r k).length - 1) ∧
            maxPosColBefore A ⟨r - ((negWitnessMarksAux A r k).length - 1) - 1, by
                have := (negWitnessMarksAux_length_le A r k).1; omega⟩
              ((negWitnessMarksAux A r k)[0]'(negWitnessMarksAux_length_pos A r k)) = none))
  | 0, _, k => ⟨by simp [negWitnessMarksAux],
      fun t ht ↦ by simp [negWitnessMarksAux] at ht, Or.inl (by simp [negWitnessMarksAux])⟩
  | r + 1, hr1, k => by
    have hr : r < n := Nat.lt_of_succ_lt hr1
    cases hscan : maxPosColBefore A ⟨r, hr⟩ k with
    | none =>
      have hL : negWitnessMarksAux A (r + 1) k = [k] := by simp [negWitnessMarksAux, hr, hscan]
      exact ⟨by simp only [hL]; simp, fun t ht ↦ by simp only [hL] at ht; simp at ht,
        Or.inr ⟨by simp only [hL]; simp, by simp only [hL]; simpa using hscan⟩⟩
    | some j =>
      have hL : negWitnessMarksAux A (r + 1) k = negWitnessMarksAux A r j ++ [k] := by
        simp [negWitnessMarksAux, hr, hscan]
      obtain ⟨hpw', hstep', hstop'⟩ := negWitnessMarksAux_spec A r hr j
      have hpos' := negWitnessMarksAux_length_pos A r j
      have hler' := (negWitnessMarksAux_length_le A r j).1
      have hlast' := negWitnessMarksAux_getLast A r j
      have hjk : j < k := ((maxPosColBefore_some_iff A ⟨r, hr⟩ k j).mp hscan).1
      have hsub : r + 1 - ((negWitnessMarksAux A r j ++ [k]).length - 1) =
          r - ((negWitnessMarksAux A r j).length - 1) := by
        simp only [List.length_append, List.length_singleton]; omega
      have hlt_k : ∀ x ∈ negWitnessMarksAux A r j, x < k := fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        rcases lt_or_eq_of_le (Nat.le_pred_of_lt hi) with hlt | heq
        · exact ((List.pairwise_iff_getElem.mp hpw') i ((negWitnessMarksAux A r j).length - 1)
            hi (by omega) hlt).trans (hlast'.symm ▸ hjk)
        · simp only [heq]; exact hlast'.symm ▸ hjk
      refine ⟨by rw [hL, List.pairwise_append]
                 exact ⟨hpw', by simp, fun x hx y hy ↦ (List.mem_singleton.mp hy) ▸ hlt_k x hx⟩,
        fun t ht ↦ ?_, ?_⟩
      · have ht' : t < (negWitnessMarksAux A r j).length := by rw [hL] at ht; simp at ht; omega
        simp only [hL, List.getElem_append_left ht']
        by_cases htl : t + 1 < (negWitnessMarksAux A r j).length
        · simp only [List.getElem_append_left htl]
          convert hstep' t htl using 2; ext; exact congrArg (· + t) hsub
        · have hteq : t = (negWitnessMarksAux A r j).length - 1 := by omega
          rw [List.getElem_append_right (by omega : (negWitnessMarksAux A r j).length ≤ t + 1)]
          simp only [show t + 1 - (negWitnessMarksAux A r j).length = 0 by omega,
            List.getElem_cons_zero]
          have hrow : (⟨r + 1 - ((negWitnessMarksAux A r j ++ [k]).length - 1) + t,
              by simp only [List.length_append, List.length_singleton]; omega⟩ : Fin n) =
              ⟨r, hr⟩ := by ext; simp only [List.length_append, List.length_singleton]; omega
          rw [hrow, show (negWitnessMarksAux A r j)[t]'ht' = j from by simpa [hteq] using hlast',
            hscan]
      · simp only [hL, List.getElem_append_left hpos']
        rcases hstop' with h0 | ⟨hpos, hs⟩
        · exact Or.inl (hsub.trans h0)
        · refine Or.inr ⟨hsub ▸ hpos, ?_⟩
          convert hs using 2; ext; simp only [List.length_append, List.length_singleton]; omega

/-- Backward-marked column list `[k_l, ..., k_0]` produced from `(A, m, k₀)`. -/
def negWitnessMarks (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) : List (Fin n) :=
  negWitnessMarksAux A m.1 k₀

lemma negWitnessMarks_def (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    negWitnessMarks A m k₀ = negWitnessMarksAux A m.1 k₀ := rfl

/-- Length index `l` (`l + 1` total marked edges) for `negWitnessMarks`. -/
def negWitnessLen (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) : ℕ :=
  (negWitnessMarks A m k₀).length - 1

lemma negWitnessLen_def (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    negWitnessLen A m k₀ = (negWitnessMarks A m k₀).length - 1 := rfl

/-- Upper bounds `negWitnessLen A m k₀ ≤ k₀.1` and `negWitnessLen A m k₀ ≤ m.1`. -/
theorem negWitnessLen_le (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    negWitnessLen A m k₀ ≤ k₀.1 ∧ negWitnessLen A m k₀ ≤ m.1 :=
  ⟨(negWitnessMarksAux_length_le A m.1 k₀).2, (negWitnessMarksAux_length_le A m.1 k₀).1⟩

private lemma negWitnessMarks_length_eq (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    (negWitnessMarks A m k₀).length = negWitnessLen A m k₀ + 1 := by
  rw [negWitnessLen_def, negWitnessMarks_def]; have := negWitnessMarksAux_length_pos A m.1 k₀; omega

/-- Turn column sequence `turns : Fin (l + 1) → Fin n` extracted from `negWitnessMarks`. -/
def negWitnessTurns (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n)
    (i : Fin (negWitnessLen A m k₀ + 1)) : Fin n :=
  (negWitnessMarks A m k₀)[i.1]'(by rw [negWitnessMarks_length_eq]; exact i.isLt)

@[simp] theorem negWitnessTurns_apply (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n)
    (i : Fin (negWitnessLen A m k₀ + 1)) : negWitnessTurns A m k₀ i =
      (negWitnessMarks A m k₀)[i.1]'(by rw [negWitnessMarks_length_eq]; exact i.isLt) := rfl

/-- Converting `negWitnessTurns A m k₀` to a list recovers `negWitnessMarks A m k₀`. -/
theorem list_ofFn_negWitnessTurns (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    List.ofFn (negWitnessTurns A m k₀) = negWitnessMarks A m k₀ :=
  List.ext_getElem (by simp [negWitnessMarks_length_eq]) fun i hi _ ↦ by
    simp only [List.getElem_ofFn, negWitnessTurns_apply]

/-- Consecutive source row indices `rows i = m + 1 - l + i` in `Fin (n + 1)`. -/
def negWitnessRows (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n)
    (i : Fin (negWitnessLen A m k₀ + 1)) : Fin (n + 1) :=
  ⟨m.1 + 1 - negWitnessLen A m k₀ + i.1, by
    have := (negWitnessLen_le A m k₀).2; have := i.isLt; have := m.isLt; omega⟩

@[simp] theorem negWitnessRows_val (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n)
    (i : Fin (negWitnessLen A m k₀ + 1)) :
    (negWitnessRows A m k₀ i).1 = m.1 + 1 - negWitnessLen A m k₀ + i.1 := rfl

/-- Consecutive sink row indices `cols i = k₀ - l + i` in `Fin (n + 1)`. -/
def negWitnessCols (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n)
    (i : Fin (negWitnessLen A m k₀ + 1)) : Fin (n + 1) :=
  ⟨k₀.1 - negWitnessLen A m k₀ + i.1, by
    have := (negWitnessLen_le A m k₀).1; have := i.isLt; have := k₀.isLt; omega⟩

@[simp] theorem negWitnessCols_val (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n)
    (i : Fin (negWitnessLen A m k₀ + 1)) :
    (negWitnessCols A m k₀ i).1 = k₀.1 - negWitnessLen A m k₀ + i.1 := rfl

/-- Strict monotonicity of `negWitnessTurns`. -/
theorem strictMono_negWitnessTurns (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    StrictMono (negWitnessTurns A m k₀) := fun i j hij ↦
  (List.pairwise_iff_getElem.mp (negWitnessMarksAux_spec A m.1 m.isLt k₀).1) i.1 j.1
    (by change i.1 < (negWitnessMarks A m k₀).length; rw [negWitnessMarks_length_eq]; exact i.isLt)
    (by change j.1 < (negWitnessMarks A m k₀).length; rw [negWitnessMarks_length_eq]; exact j.isLt)
    hij

/-- Last marked column equals `k₀`. -/
theorem negWitnessTurns_last (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    negWitnessTurns A m k₀ (Fin.last (negWitnessLen A m k₀)) = k₀ := by
  rw [negWitnessTurns_apply]; exact negWitnessMarksAux_getLast A m.1 k₀

/-- Column bound `(turns i).1 ≤ (cols i).1 = k₀.1 - l + i.1`. -/
theorem negWitnessTurns_le_cols (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n)
    (i : Fin (negWitnessLen A m k₀ + 1)) :
    (negWitnessTurns A m k₀ i).1 ≤ (negWitnessCols A m k₀ i).1 := by
  have hmono : ∀ (d : ℕ) (j : Fin (negWitnessLen A m k₀ + 1)),
      j.1 + d = negWitnessLen A m k₀ → (negWitnessTurns A m k₀ j).1 + d ≤ k₀.1 := by
    intro d; induction d with
    | zero => intro j hj; obtain rfl : j = Fin.last _ := Fin.ext (by simpa using hj)
              rw [negWitnessTurns_last]; simp
    | succ d ih =>
      intro j hj; have hs := strictMono_negWitnessTurns A m k₀
        (show j < ⟨j.1 + 1, by omega⟩ from Fin.lt_def.mpr (by simp))
      have hprev := ih ⟨j.1 + 1, by omega⟩ (by simp; omega); omega
  have h1 := hmono (negWitnessLen A m k₀ - i.1) i (by have := i.isLt; omega)
  have h2 := (negWitnessLen_le A m k₀).1; have := i.isLt; simp only [negWitnessCols_val]; omega

/-- Backward marking step property: for each `i : Fin l`, `turns i.castSucc` is the maximal
column `< turns i.succ` where row `m - l + i` is strictly positive. -/
theorem negWitnessTurns_step_spec (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n)
    (i : Fin (negWitnessLen A m k₀)) :
    maxPosColBefore A ⟨m.1 - negWitnessLen A m k₀ + i.1,
          by have := (negWitnessLen_le A m k₀).2; have := i.isLt; have := m.isLt; omega⟩
        (negWitnessTurns A m k₀ i.succ) =
      some (negWitnessTurns A m k₀ i.castSucc) := by
  have hlen := negWitnessMarks_length_eq A m k₀
  have hs := (negWitnessMarksAux_spec A m.1 m.isLt k₀).2.1 i.1 (hlen ▸ Nat.succ_lt_succ i.isLt)
  simp only [negWitnessTurns_apply, negWitnessMarks_def, Fin.val_succ, Fin.val_castSucc]
  convert hs using 2; ext; simp [negWitnessLen_def, negWitnessMarks_def]

/-- Stopping condition of `negWitnessMarks`: either `m.1 = l` (hit row `0`) or no column `<
turns 0` in row `m.1 - l - 1` is strictly positive. -/
theorem negWitnessTurns_stop (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    m.1 - negWitnessLen A m k₀ = 0 ∨
      (0 < m.1 - negWitnessLen A m k₀ ∧ maxPosColBefore A
        ⟨m.1 - negWitnessLen A m k₀ - 1, by omega⟩ (negWitnessTurns A m k₀ 0) = none) := by
  simpa [negWitnessTurns_apply, negWitnessLen_def, negWitnessMarks_def] using
    (negWitnessMarksAux_spec A m.1 m.isLt k₀).2.2

/-- Strict monotonicity of `negWitnessRows`. -/
theorem strictMono_negWitnessRows (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    StrictMono (negWitnessRows A m k₀) := fun _ _ hij ↦
  Fin.lt_def.mpr (by simp only [negWitnessRows_val]; exact Nat.add_lt_add_left hij _)

/-- Consecutive row increment `(rows i.succ).1 = (rows i.castSucc).1 + 1`. -/
theorem negWitnessRows_succ (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n)
    (i : Fin (negWitnessLen A m k₀)) :
    (negWitnessRows A m k₀ i.succ).1 = (negWitnessRows A m k₀ i.castSucc).1 + 1 := by
  simp [negWitnessRows_val]; omega

/-- Strict monotonicity of `negWitnessCols`. -/
theorem strictMono_negWitnessCols (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    StrictMono (negWitnessCols A m k₀) := fun _ _ hij ↦
  Fin.lt_def.mpr (by simp only [negWitnessCols_val]; exact Nat.add_lt_add_left hij _)

/-- Consecutive column increment `(cols i.succ).1 = (cols i.castSucc).1 + 1`. -/
theorem negWitnessCols_succ (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n)
    (i : Fin (negWitnessLen A m k₀)) :
    (negWitnessCols A m k₀ i.succ).1 = (negWitnessCols A m k₀ i.castSucc).1 + 1 := by
  simp [negWitnessCols_val]; omega

/-- Last source equals `m.succ`. -/
theorem negWitnessRows_last (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    negWitnessRows A m k₀ (Fin.last (negWitnessLen A m k₀)) = m.succ := by
  have := (negWitnessLen_le A m k₀).2; ext; simp [negWitnessRows_val]; omega

/-- Last sink equals `k₀.castSucc`. -/
theorem negWitnessCols_last (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    negWitnessCols A m k₀ (Fin.last (negWitnessLen A m k₀)) = k₀.castSucc := by
  have := (negWitnessLen_le A m k₀).1; ext; simp [negWitnessCols_val]; omega

/-- Sink-below-source inequality `cols i < rows i` whenever `k₀ ≤ m`. -/
theorem negWitnessCols_lt_rows (A : Matrix (Fin n) (Fin n) R) {m k₀ : Fin n} (hkm : k₀ ≤ m)
    (i : Fin (negWitnessLen A m k₀ + 1)) :
    negWitnessCols A m k₀ i < negWitnessRows A m k₀ i := by
  have := (negWitnessLen_le A m k₀).1; have := (negWitnessLen_le A m k₀).2
  have : k₀.1 ≤ m.1 := hkm; simp only [Fin.lt_def, negWitnessCols_val, negWitnessRows_val]; omega

/-- Operation count of the $O(n^2)$ negative-minor witness construction (`negWitnessMarks` scan
plus path-system construction). -/
def negWitnessOps (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) : ℕ :=
  negWitnessMarksOpsAux A m.1 k₀ + (negWitnessLen A m k₀ + 1) * (m.1 + 1)

lemma negWitnessOps_def (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) : negWitnessOps A m k₀ =
    negWitnessMarksOpsAux A m.1 k₀ + (negWitnessLen A m k₀ + 1) * (m.1 + 1) := rfl

/-- Quadratic $O(n^2)$ operation bound `negWitnessOps A m k₀ ≤ (n + 1) ^ 2`. -/
theorem negWitnessOps_le (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n) :
    negWitnessOps A m k₀ ≤ (n + 1) ^ 2 := by
  have h1 := negWitnessMarksOpsAux_le A m.1 k₀; have h2 := (negWitnessLen_le A m k₀).1
  have hm := m.isLt; have hk := k₀.isLt
  have hmul : (negWitnessLen A m k₀ + 1) * (m.1 + 1) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
  rw [negWitnessOps_def]; nlinarith

end NegWitnessDefs

section NegativeMinorWitness

private lemma gridAcyc (n : ℕ) :
    @TauCeti.Quiver.IsAcyclic (Fin (n + 1) × Fin (n + 2)) ⟨(planarGrid n).AdjHom⟩ :=
  isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n)

private lemma pathWeight_gridWeights_nonpos_of_unique_neg_arrow {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} {u v : Fin (n + 1) × Fin (n + 2)}
    {p : TauCeti.ArrowWalk (planarGrid n).AdjHom u v} {a₀ : Σ x y, (planarGrid n).AdjHom x y}
    (ha₀ : a₀ ∈ p.arrows) (hle : gridWeights A a₀.1 a₀.2.1 a₀.2.2 ≤ 0)
    (hnn : ∀ a ∈ p.arrows, a ≠ a₀ → 0 ≤ gridWeights A a.1 a.2.1 a.2.2) :
    TauCeti.pathWeight (gridWeights A) p ≤ 0 := by
  rcases a₀ with ⟨x₀, y₀, e₀⟩; change gridWeights A x₀ y₀ e₀ ≤ 0 at hle
  obtain ⟨p₁, p₂, hp_eq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha₀
  have hnd : p.arrows.Nodup := ((planarGrid_isAcyclic n).isPath_arrowWalk p).nodup_arrows
  have harr : p.arrows = p₁.arrows ++ [⟨x₀, y₀, e₀⟩] ++ p₂.arrows := by
    rw [hp_eq, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_comp,
      TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
      List.nil_append, List.append_assoc]
  rw [harr] at hnd
  have hp₁_nn := pathWeight_gridWeights_nonneg_of_mem_arrows fun a ha ↦
    hnn a (by rw [harr]; simp [ha]) fun h ↦ (List.nodup_append.mp
      (List.nodup_append.mp hnd).1).2.2 _ (h ▸ ha) _ (List.mem_singleton_self _) rfl
  have hp₂_nn := pathWeight_gridWeights_nonneg_of_mem_arrows fun a ha ↦
    hnn a (by rw [harr]; simp [ha]) fun h ↦
      (List.nodup_append.mp hnd).2.2 _ (by simp) _ (h ▸ ha) rfl
  rw [hp_eq, TauCeti.pathWeight_comp, TauCeti.pathWeight_comp, TauCeti.pathWeight_cons,
    TauCeti.pathWeight_nil, one_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hp₁_nn (mul_nonpos_of_nonpos_of_nonneg hle hp₂_nn)

private lemma gridWeights_firstVerticalTurn_eq {n : ℕ} {R : Type*} [One R]
    (A : Matrix (Fin n) (Fin n) R) {r c : Fin (n + 1)} (hcr : c < r)
    (p : TauCeti.ArrowWalk (planarGrid n).AdjHom (gridSource n r) (gridSink n c))
    (e : (planarGrid n).AdjHom (r, ⟨(firstVerticalTurn hcr p).1 + 1, by omega⟩)
      (⟨r.1 - 1, by omega⟩, ⟨(firstVerticalTurn hcr p).1 + 1, by omega⟩)) :
    gridWeights A (r, ⟨(firstVerticalTurn hcr p).1 + 1, by omega⟩)
        (⟨r.1 - 1, by omega⟩, ⟨(firstVerticalTurn hcr p).1 + 1, by omega⟩) e =
      A ⟨r.1 - 1, by have := r.isLt; omega⟩ (firstVerticalTurn hcr p) := by
  have hne : (r : Fin (n + 1)) ≠ ⟨r.1 - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp only at this; have : c.1 < r.1 := hcr; omega
  obtain ⟨_, _, _, _, _, _, hwt⟩ := gridWeights_of_fst_ne A hne e; rw [hwt]; congr 1

private lemma sigma_adjHom_ext {n : ℕ} {x₁ y₁ x₂ y₂ : Fin (n + 1) × Fin (n + 2)}
    {e₁ : (planarGrid n).AdjHom x₁ y₁} {e₂ : (planarGrid n).AdjHom x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (⟨x₁, y₁, e₁⟩ : Σ x y, (planarGrid n).AdjHom x y) = ⟨x₂, y₂, e₂⟩ := by
  subst hx hy
  exact congrArg (fun e ↦ (⟨x₁, y₁, e⟩ : Σ x y, (planarGrid n).AdjHom x y))
    (Subsingleton.elim e₁ e₂)

private lemma pathTuple_canonical_neg {n : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} {m k₀ : Fin n} (hW : IsNegPivotWitnessAt A m k₀) :
    ∃ P₀ ∈ TauCeti.nonIntersectingFinset (gridAcyc n)
        (gridSource n ∘ negWitnessRows A m k₀) (gridSink n ∘ negWitnessCols A m k₀) 1,
      TauCeti.pathTupleWeight (gridWeights A) P₀ < 0 := by
  let P₀ : TauCeti.PathTuple (planarGrid n).AdjHom
      (gridSource n ∘ negWitnessRows A m k₀) (gridSink n ∘ negWitnessCols A m k₀) 1 :=
    fun i ↦ singleTurnWalk (negWitnessCols_lt_rows A hW.le i) (negWitnessTurns_le_cols A m k₀ i)
  have hP₀_nonint : TauCeti.IsNonIntersecting P₀ := (TauCeti.isNonIntersecting_iff_forall_lt).mpr
    fun i j hij ↦ areVertexDisjoint_singleTurnWalk (negWitnessCols_lt_rows A hW.le i)
      (negWitnessCols_lt_rows A hW.le j) (negWitnessTurns_le_cols A m k₀ i)
      (negWitnessTurns_le_cols A m k₀ j) (strictMono_negWitnessRows A m k₀ hij)
      (strictMono_negWitnessCols A m k₀ hij) (strictMono_negWitnessTurns A m k₀ hij)
  refine ⟨P₀, (TauCeti.mem_nonIntersectingFinset (gridAcyc n)).mpr hP₀_nonint, ?_⟩
  rw [TauCeti.pathTupleWeight_def, Fin.prod_univ_castSucc]
  have hpref_pos : ∀ i : Fin (negWitnessLen A m k₀),
      0 < TauCeti.pathWeight (gridWeights A) (P₀ i.castSucc) := fun i ↦
    pathWeight_gridWeights_pos_of_mem_arrows fun a ha ↦ by
      rcases gridWeights_mem_arrows_singleTurnWalk A (negWitnessCols_lt_rows A hW.le i.castSucc)
          (negWitnessTurns_le_cols A m k₀ i.castSucc) ha with
        ⟨_, hwt⟩ | ⟨rowIdx, hcol_le, hrow_lt, _, _, hwt⟩
      · rw [hwt]; exact zero_lt_one
      · rw [hwt]
        obtain ⟨_, hpos_bot, _⟩ := (maxPosColBefore_some_iff _ _ _ _).mp
          (negWitnessTurns_step_spec A m k₀ i)
        have ht_lt_k0 : negWitnessTurns A m k₀ i.castSucc < k₀ :=
          (strictMono_negWitnessTurns A m k₀ (Fin.castSucc_lt_last i)).trans_eq
            (negWitnessTurns_last A m k₀)
        have := (negWitnessLen_le A m k₀).2
        have hrow_lt' : rowIdx.1 < m.1 - negWitnessLen A m k₀ + i.1 + 1 := by
          simp only [negWitnessRows_val, Fin.val_castSucc] at hrow_lt; omega
        exact hW.col_pos_of_pos_below ht_lt_k0
          (Fin.le_def.mpr ((negWitnessTurns_le_cols A m k₀ i.castSucc).trans hcol_le))
          (Fin.le_def.mpr (by dsimp only; omega)) hpos_bot
  have hlast_neg :
      TauCeti.pathWeight (gridWeights A) (P₀ (Fin.last (negWitnessLen A m k₀))) < 0 := by
    have hlt_last := negWitnessCols_lt_rows A hW.le (Fin.last (negWitnessLen A m k₀))
    have hturn_last := negWitnessTurns_le_cols A m k₀ (Fin.last (negWitnessLen A m k₀))
    let q₀ := singleTurnWalk hlt_last hturn_last
    change TauCeti.pathWeight (gridWeights A) q₀ < 0
    obtain ⟨e, he⟩ := firstVerticalTurn_mem_arrows hlt_last q₀
    have hwt_e := gridWeights_firstVerticalTurn_eq A hlt_last q₀ e
    have hturns_last := negWitnessTurns_last A m k₀
    have hft : firstVerticalTurn hlt_last q₀ = k₀ :=
      (firstVerticalTurn_singleTurnWalk hlt_last hturn_last).trans hturns_last
    have hrows_last : (negWitnessRows A m k₀ (Fin.last (negWitnessLen A m k₀))).1 = m.1 + 1 := by
      rw [negWitnessRows_last A m k₀]; rfl
    have hcols_last : (negWitnessCols A m k₀ (Fin.last (negWitnessLen A m k₀))).1 = k₀.1 := by
      rw [negWitnessCols_last A m k₀]; rfl
    refine pathWeight_gridWeights_neg_of_unique_neg_arrow he ?_ fun a ha hne ↦ ?_
    · rw [hwt_e, hft]; convert hW.entry_neg using 2; ext; dsimp only; omega
    · rcases gridWeights_mem_arrows_singleTurnWalk A hlt_last hturn_last ha with
        ⟨_, hwt⟩ | ⟨rowIdx, hcol_le, hrow_lt, hax, hay, hwt⟩
      · rw [hwt]; exact zero_lt_one
      · rw [hwt, hturns_last]
        have hcol_k : k₀ ≤ rowIdx := Fin.le_def.mpr (by omega)
        have hrow_m : rowIdx.1 < m.1 + 1 := by omega
        refine hW.col_pos_above hcol_k (lt_of_le_of_ne (Nat.lt_succ_iff.mp hrow_m) fun hrm ↦ hne ?_)
        have hfv := congrArg Fin.val hft
        rw [hturns_last, hrm] at hax hay
        exact sigma_adjHom_ext
          (Prod.ext (Fin.ext ((congrArg (fun w ↦ w.1.1) hax).trans
              ((Fin.val_succ m).trans hrows_last.symm)))
            (Fin.ext ((congrArg (fun w ↦ w.2.1) hax).trans (congrArg (· + 1) hfv.symm))))
          (Prod.ext (Fin.ext ((congrArg (fun w ↦ w.1.1) hay).trans (by
              simp only [Fin.val_castSucc, hrows_last, Nat.add_sub_cancel])))
            (Fin.ext ((congrArg (fun w ↦ w.2.1) hay).trans (congrArg (· + 1) hfv.symm))))
  exact mul_neg_of_pos_of_neg (Finset.prod_pos fun i _ ↦ hpref_pos i) hlast_neg

private lemma pathTuple_all_nonpos {n : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} {m k₀ : Fin n} (hW : IsNegPivotWitnessAt A m k₀) :
    ∀ P ∈ TauCeti.nonIntersectingFinset (gridAcyc n)
        (gridSource n ∘ negWitnessRows A m k₀) (gridSink n ∘ negWitnessCols A m k₀) 1,
      TauCeti.pathTupleWeight (gridWeights A) P ≤ 0 := by
  intro P hP
  have hP_nonint := (TauCeti.mem_nonIntersectingFinset (gridAcyc n)).mp hP
  have hle_l := (negWitnessLen_le A m k₀).1; have hle_m := (negWitnessLen_le A m k₀).2
  have hkm : k₀.1 ≤ m.1 := hW.le
  have hpref_nn : ∀ i : Fin (negWitnessLen A m k₀),
      0 ≤ TauCeti.pathWeight (gridWeights A) (P i.castSucc) := fun i ↦
    pathWeight_gridWeights_nonneg_of_mem_arrows fun a ha ↦ by
      by_cases hrow : a.1.1 = a.2.1.1
      · rw [gridWeights_horiz A hrow a.2.2]; exact zero_le_one
      · obtain ⟨_, hc, h1, _, h3, _, hwt⟩ := gridWeights_of_fst_ne A hrow a.2.2; rw [hwt]
        have hcol_le : a.1.2.1 - 1 ≤ (negWitnessCols A m k₀ i.castSucc).1 :=
          col_sub_one_le_of_mem_arrows_vert ha hrow
        simp only [negWitnessCols_val, Fin.val_castSucc] at hcol_le
        have hj_lt : (⟨a.1.2.1 - 1, hc⟩ : Fin n) < k₀ := Fin.lt_def.mpr (by
          dsimp only; have := i.isLt; omega)
        exact hW.col_nonneg hj_lt (Fin.le_def.mpr (by dsimp only; omega))
  let j : Fin (negWitnessLen A m k₀ + 1) → Fin n := fun i ↦
    firstVerticalTurn (negWitnessCols_lt_rows A hW.le i) (P i)
  have hj_mono : StrictMono j := Fin.strictMono_iff_lt_succ.mpr fun i ↦
    firstVerticalTurn_lt_of_areVertexDisjoint (negWitnessRows_succ A m k₀ i).symm
      (negWitnessCols_lt_rows A hW.le i.castSucc) (negWitnessCols_lt_rows A hW.le i.succ)
      ((TauCeti.isNonIntersecting_iff.mp hP_nonint) i.castSucc_lt_succ.ne)
  have hj_last_le : j (Fin.last (negWitnessLen A m k₀)) ≤ k₀ := Fin.le_def.mpr <|
    (firstVerticalTurn_le (negWitnessCols_lt_rows A hW.le (Fin.last _))
      (P (Fin.last _))).trans_eq (congrArg Fin.val (negWitnessCols_last A m k₀))
  rcases eq_or_lt_of_le hj_last_le with hj_eq | hj_lt
  · have hlast_np :
        TauCeti.pathWeight (gridWeights A) (P (Fin.last (negWitnessLen A m k₀))) ≤ 0 := by
      have hlt_last := negWitnessCols_lt_rows A hW.le (Fin.last (negWitnessLen A m k₀))
      obtain ⟨e, he⟩ := firstVerticalTurn_mem_arrows hlt_last (P (Fin.last _))
      have hwt_e := gridWeights_firstVerticalTurn_eq A hlt_last (P (Fin.last _)) e
      have hrows_last : (negWitnessRows A m k₀ (Fin.last (negWitnessLen A m k₀))).1 = m.1 + 1 :=
        (congrArg Fin.val (negWitnessRows_last A m k₀)).trans rfl
      have hcols_last : (negWitnessCols A m k₀ (Fin.last (negWitnessLen A m k₀))).1 = k₀.1 :=
        (congrArg Fin.val (negWitnessCols_last A m k₀)).trans rfl
      have hm_lt := m.isLt; have hj_eq' : firstVerticalTurn hlt_last (P (Fin.last _)) = k₀ := hj_eq
      refine pathWeight_gridWeights_nonpos_of_unique_neg_arrow he ?_ fun a ha hne ↦ ?_
      · change gridWeights A _ _ e ≤ 0
        rw [hwt_e, hj_eq', show (⟨(negWitnessRows A m k₀ (Fin.last _)).1 - 1, by omega⟩ :
          Fin n) = m from Fin.ext (by dsimp only; omega)]; exact le_of_lt hW.entry_neg
      · by_cases hrow : a.1.1 = a.2.1.1
        · rw [gridWeights_horiz A hrow a.2.2]; exact zero_le_one
        · obtain ⟨hv, hc, h1, h2, h3, _, hwt⟩ := gridWeights_of_fst_ne A hrow a.2.2; rw [hwt]
          have hcol_k0 : a.1.2.1 - 1 ≤ k₀.1 :=
            (col_sub_one_le_of_mem_arrows_vert ha hrow).trans_eq hcols_last
          have hsrc_mem := TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows (P (Fin.last _)) ha
          have hrow_ub : a.1.1.1 ≤ m.1 + 1 := by
            have hb := Fin.le_def.mp (mem_vertices_arrowWalk_planarGrid_bounds hsrc_mem).2.1
            change a.1.1.1 ≤ (negWitnessRows A m k₀ (Fin.last _)).1 at hb; omega
          rcases lt_or_eq_of_le hcol_k0 with hclt | hceq
          · exact hW.col_nonneg (Fin.lt_def.mpr (by dsimp only; omega))
              (Fin.le_def.mpr (by dsimp only; omega))
          · have hrow_lt : (⟨a.2.1.1, hv⟩ : Fin n) < m :=
              lt_of_le_of_ne (Fin.le_def.mpr (by dsimp only; omega)) fun hrm ↦ hne <| by
                have ha21 : a.2.1.1.1 = m.1 := by simpa using congrArg Fin.val hrm
                have ha11 : a.1.1.1 = m.1 + 1 := by omega
                have ha12 : a.1.2.1 = k₀.1 + 1 := by omega
                have ha22 : a.2.1.2.1 = k₀.1 + 1 := (congrArg Fin.val h2).symm.trans ha12
                have hjv := congrArg Fin.val hj_eq'
                exact sigma_adjHom_ext
                  (Prod.ext (Fin.ext (ha11.trans hrows_last.symm))
                    (Fin.ext (by simp only; rw [ha12, hjv])))
                  (Prod.ext (Fin.ext (by simp only [hrows_last, Nat.add_sub_cancel, ha21]))
                    (Fin.ext (by simp only; rw [ha22, hjv])))
            rw [show (⟨a.1.2.1 - 1, hc⟩ : Fin n) = k₀ from Fin.ext hceq]
            exact le_of_lt (hW.col_pos_above (Fin.le_def.mpr (by change k₀.1 ≤ a.2.1.1.1; omega))
              hrow_lt)
    rw [TauCeti.pathTupleWeight_def, Fin.prod_univ_castSucc]
    exact mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun i _ ↦ hpref_nn i) hlast_np
  · by_cases hzero : ∃ i : Fin (negWitnessLen A m k₀ + 1),
        A ⟨m.1 - negWitnessLen A m k₀ + i.1, by have := i.isLt; omega⟩ (j i) = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      obtain ⟨e, he⟩ := firstVerticalTurn_mem_arrows (negWitnessCols_lt_rows A hW.le i₀) (P i₀)
      have hwt_e := gridWeights_firstVerticalTurn_eq A (negWitnessCols_lt_rows A hW.le i₀)
        (P i₀) e
      have hrow_i₀ : (⟨(negWitnessRows A m k₀ i₀).1 - 1, by
          have := (negWitnessRows A m k₀ i₀).isLt; simp [negWitnessRows_val]; omega⟩ : Fin n) =
          ⟨m.1 - negWitnessLen A m k₀ + i₀.1, by have := i₀.isLt; omega⟩ := by
        ext; simp only [negWitnessRows_val]; omega
      rw [TauCeti.pathTupleWeight_def]
      refine le_of_eq (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
      rw [TauCeti.pathWeight_def]; refine List.prod_eq_zero (List.mem_map.mpr ⟨_, he, ?_⟩)
      change gridWeights A _ _ e = 0
      rw [hwt_e]; exact (congrArg (fun r ↦ A r (j i₀)) hrow_i₀).trans hi₀
    · push Not at hzero
      have hj_lt_k0 : ∀ i : Fin (negWitnessLen A m k₀ + 1), j i < k₀ := fun i ↦
        (eq_or_lt_of_le (Fin.le_last i)).elim (fun h ↦ h ▸ hj_lt) fun h ↦ (hj_mono h).trans hj_lt
      have hj_pos : ∀ i : Fin (negWitnessLen A m k₀ + 1),
          0 < A ⟨m.1 - negWitnessLen A m k₀ + i.1, by have := i.isLt; omega⟩ (j i) := fun i ↦ by
        have hle2 : (j i).1 ≤ (negWitnessCols A m k₀ i).1 :=
          firstVerticalTurn_le (negWitnessCols_lt_rows A hW.le i) (P i)
        simp only [negWitnessCols_val] at hle2
        exact lt_of_le_of_ne (hW.col_nonneg (hj_lt_k0 i) (Fin.le_def.mpr (by dsimp only; omega)))
          (Ne.symm (hzero i))
      have hcol_pos_row : ∀ (i : Fin (negWitnessLen A m k₀ + 1)) (r : Fin n),
          (j i).1 ≤ r.1 → r.1 ≤ m.1 - negWitnessLen A m k₀ + i.1 → 0 < A r (j i) :=
        fun i r h1 h2 ↦ hW.col_pos_of_pos_below (hj_lt_k0 i) (Fin.le_def.mpr h1)
          (Fin.le_def.mpr h2) (hj_pos i)
      have hind : ∀ r ≤ negWitnessLen A m k₀,
          j ⟨negWitnessLen A m k₀ - r, Nat.lt_succ_of_le (Nat.sub_le _ r)⟩ <
            negWitnessTurns A m k₀
              ⟨negWitnessLen A m k₀ - r, Nat.lt_succ_of_le (Nat.sub_le _ r)⟩ := by
        intro r; induction r with
        | zero =>
          intro _; rw [show (⟨negWitnessLen A m k₀ - 0, Nat.lt_succ_of_le (Nat.sub_le _ 0)⟩ :
            Fin (negWitnessLen A m k₀ + 1)) = Fin.last _ from Fin.ext (by simp),
            negWitnessTurns_last A m k₀]; exact hj_lt
        | succ r ih =>
          intro hr
          let i' : Fin (negWitnessLen A m k₀ + 1) :=
            ⟨negWitnessLen A m k₀ - r, Nat.lt_succ_of_le (Nat.sub_le _ r)⟩
          let i0 : Fin (negWitnessLen A m k₀) := ⟨negWitnessLen A m k₀ - (r + 1), by omega⟩
          have hi0_succ : i0.succ = i' := Fin.ext (by simp [i0, i']; omega)
          have hji'_lt : j i' < negWitnessTurns A m k₀ i' := ih (Nat.le_of_succ_le hr)
          have htu : (negWitnessTurns A m k₀ i').1 ≤ k₀.1 - negWitnessLen A m k₀ + i'.1 := by
            simpa [negWitnessCols_val] using negWitnessTurns_le_cols A m k₀ i'
          have hpos_prev := hcol_pos_row i' ⟨m.1 - negWitnessLen A m k₀ + i0.1, by omega⟩
            (by have : (j i').1 < (negWitnessTurns A m k₀ i').1 := hji'_lt
                dsimp only [i0, i'] at *; omega) (by dsimp only [i0, i']; omega)
          have hmax := (maxPosColBefore_some_iff _ _ _ _).mp (negWitnessTurns_step_spec A m k₀ i0)
          exact (hj_mono (by simp [Fin.lt_def, i']; omega)).trans_le (not_lt.mp fun hlt ↦
            absurd hpos_prev (not_lt.mpr (hmax.2.2 (j i') hlt (hi0_succ ▸ hji'_lt))))
      have h0' : j 0 < negWitnessTurns A m k₀ 0 := by
        simpa [Nat.sub_self] using hind (negWitnessLen A m k₀) le_rfl
      have htu0 : (negWitnessTurns A m k₀ 0).1 ≤ k₀.1 - negWitnessLen A m k₀ := by
        simpa [negWitnessCols_val] using negWitnessTurns_le_cols A m k₀ 0
      have hml_pos : 0 < m.1 - negWitnessLen A m k₀ := by
        have : (j 0).1 < (negWitnessTurns A m k₀ 0).1 := h0'; omega
      rcases negWitnessTurns_stop A m k₀ with hstop0 | ⟨_, hstop⟩
      · exact absurd hstop0 hml_pos.ne'
      · exact absurd (hcol_pos_row 0 ⟨m.1 - negWitnessLen A m k₀ - 1, by omega⟩
          (by have : (j 0).1 < (negWitnessTurns A m k₀ 0).1 := h0'; dsimp only; omega)
          (by dsimp only; omega)) (not_lt.mpr ((maxPosColBefore_none_iff _ _ _).mp hstop (j 0) h0'))

/-- Negative-minor theorem for any configuration satisfying `IsNegPivotWitnessAt`: the
consecutive minor on `rows = negWitnessRows A m k₀` and `cols = negWitnessCols A m k₀` is
strictly negative, witnessed by a canonical `singleTurnWalk` tuple while every non-intersecting
tuple has non-positive weight. -/
theorem det_submatrix_gridPathMatrix_lt_zero_of_negWitness {n : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} {m k₀ : Fin n} (hW : IsNegPivotWitnessAt A m k₀) :
    let rows := negWitnessRows A m k₀; let cols := negWitnessCols A m k₀
    StrictMono rows ∧ StrictMono cols ∧
      (∀ i : Fin (negWitnessLen A m k₀),
        (rows i.succ).1 = (rows i.castSucc).1 + 1 ∧ (cols i.succ).1 = (cols i.castSucc).1 + 1) ∧
      (∃ P₀ ∈ TauCeti.nonIntersectingFinset
          (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
          (gridSource n ∘ rows) (gridSink n ∘ cols) 1,
        TauCeti.pathTupleWeight (gridWeights A) P₀ < 0) ∧
      (∀ P ∈ TauCeti.nonIntersectingFinset
          (isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
          (gridSource n ∘ rows) (gridSink n ∘ cols) 1,
        TauCeti.pathTupleWeight (gridWeights A) P ≤ 0) ∧
      ((gridPathMatrix A).submatrix rows cols).det < 0 := by
  classical
  intro rows cols
  have hrows := strictMono_negWitnessRows A m k₀; have hcols := strictMono_negWitnessCols A m k₀
  obtain ⟨P₀, hP₀_mem, hP₀_neg⟩ := pathTuple_canonical_neg hW
  have hall_np := pathTuple_all_nonpos hW
  refine ⟨hrows, hcols, fun i ↦ ⟨negWitnessRows_succ A m k₀ i, negWitnessCols_succ A m k₀ i⟩,
    ⟨P₀, hP₀_mem, hP₀_neg⟩, hall_np, ?_⟩
  rw [det_submatrix_gridPathMatrix A hrows hcols, ← Finset.add_sum_erase _ _ hP₀_mem]
  exact add_lt_of_lt_of_nonpos hP₀_neg
    (Finset.sum_nonpos fun P hP ↦ hall_np P (Finset.mem_of_mem_erase hP))

end NegativeMinorWitness

section NotTnnSpec

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]

private lemma pivotAlgState_notTnn_spec (a e : Fin n → R) :
    ∀ k ≤ n, ∀ (A : Matrix (Fin n) (Fin n) R) (m k₀ : Fin n),
      pivotAlgState a e k = (A, some (.notTnn m k₀)) →
        IsNegPivotWitnessAt A m k₀ ∧ gridPathMatrix A = basisChangeMatrix R a e
  | 0, _, _, _, _, h => by simp at h
  | k + 1, hkn, A, m, k₀, h => by
    have hk : k < n := hkn
    cases hs : (pivotAlgState a e k).2 with
    | some _ =>
      rw [pivotAlgState_succ_of_some hs] at h; exact pivotAlgState_notTnn_spec a e k hk.le A m k₀ h
    | none =>
      have hinv := pivotAlgState_active_invariant a e k hk.le hs
      have hpath := gridPathMatrix_pivotAlgState_of_none a e k hk.le hs
      rcases pivotAlgState_step_cases hk hs (hinv.1 hk) with
        ⟨_, hst⟩ | ⟨m', hm', hscan, hneg, hst⟩ | ⟨_, _, _, _, hst⟩
      · rw [hst] at h; cases h
      · obtain ⟨rfl, rfl, hk_eq⟩ :
            (pivotAlgState a e k).1 = A ∧ m' = m ∧ (⟨k, hk⟩ : Fin n) = k₀ := by
          simpa using hst.symm.trans h
        obtain ⟨_, _, habove⟩ := (firstNonPosInCol_some_iff _ ⟨k, hk⟩ m').mp ⟨hm', hscan⟩
        rw [← hk_eq]
        exact ⟨⟨hm', fun j hj ↦ (hinv.2.1 j hj).1, fun j hj ↦ (hinv.2.1 j hj).2, habove, hneg⟩,
          hpath⟩
      · rw [hst] at h; cases h

/-- Negative-minor correctness for a `.notTnn A m k₀` report: `negWitnessRows A m k₀` and
`negWitnessCols A m k₀` give consecutive rows and columns witnessing a strictly negative minor of
`basisChangeMatrix R a e`, proving it is not totally nonnegative. -/
theorem pivotAlgReport_notTnn_spec [IsStrictOrderedRing R] {a e : Fin n → R}
    {A : Matrix (Fin n) (Fin n) R} {m k₀ : Fin n} (hrep : pivotAlgReport a e = .notTnn A m k₀) :
    let rows := negWitnessRows A m k₀; let cols := negWitnessCols A m k₀
    IsNegPivotWitnessAt A m k₀ ∧ StrictMono rows ∧ StrictMono cols ∧
      (∀ i : Fin (negWitnessLen A m k₀),
        (rows i.succ).1 = (rows i.castSucc).1 + 1 ∧ (cols i.succ).1 = (cols i.castSucc).1 + 1) ∧
      (∃ P₀ ∈ TauCeti.nonIntersectingFinset
          (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
          (gridSource n ∘ rows) (gridSink n ∘ cols) 1,
        TauCeti.pathTupleWeight (gridWeights A) P₀ < 0) ∧
      (∀ P ∈ TauCeti.nonIntersectingFinset
          (Digraph.isAcyclic_iff_quiverIsAcyclic.mp (planarGrid_isAcyclic n))
          (gridSource n ∘ rows) (gridSink n ∘ cols) 1,
        TauCeti.pathTupleWeight (gridWeights A) P ≤ 0) ∧
      ((basisChangeMatrix R a e).submatrix rows cols).det < 0 ∧
      ¬ (basisChangeMatrix R a e).IsTotallyNonneg := by
  rw [pivotAlgReport_notTnn_iff] at hrep
  obtain ⟨hW, hpath⟩ := pivotAlgState_notTnn_spec a e n le_rfl A m k₀ hrep
  have hdet := det_submatrix_gridPathMatrix_lt_zero_of_negWitness hW; rw [hpath] at hdet
  exact ⟨hW, hdet.1, hdet.2.1, hdet.2.2.1, hdet.2.2.2.1, hdet.2.2.2.2.1, hdet.2.2.2.2.2,
    fun htnn ↦ not_le_of_gt hdet.2.2.2.2.2 (htnn hdet.1 hdet.2.1)⟩

end NotTnnSpec

end Papers.arxiv_2208_12375
