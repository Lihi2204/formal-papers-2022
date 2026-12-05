module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saikat Panja and Sachchidanand Prasad, "The image of polynomials and Waring type problems on
upper triangular matrix algebras", arXiv:2206.08827, https://arxiv.org/abs/2206.08827, Journal of
Algebra (2023), DOI https://doi.org/10.1016/j.jalgebra.2023.04.027. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_08827.MultiIndex

/-!
# Explicit `4 × 4` Product Formulas and Worked Multi-Index Examples

Specialization of the multi-index $p$-inductive polynomial calculus from
`Papers/arxiv_2206_08827/MultiIndex.lean` to explicit low-weight expansions, $4 \times 4$ matrix
product and polynomial-map formulas, and the concrete examples in `sec_poly_and_power.tex`, all
inside `namespace Papers.arxiv_2206_08827`:

1. Weight-`1`, weight-`2`, and `(0, 3)` weight-`3` expansions (`wordWeightEntry_one`,
   `wordWeightEntry_two`, `wordWeightEntry_three_zero_three`, `polyWeightEntry_one`,
   `polyWeightEntry_two`, `polyWeightEntry_three_zero_three`).
2. Explicit $4 \times 4$ product and polynomial map formulas (`list_prod_map_four_*`,
   `lift_four_apply_*`).
3. Concrete examples for $x^2 + y + z$ (`examplePolyOne`) and $x y + y x$ (`examplePolyTwo`).

## Main declarations

- `Papers.arxiv_2206_08827.wordWeightEntry_one`,
  `Papers.arxiv_2206_08827.wordWeightEntry_two`,
  `Papers.arxiv_2206_08827.polyWeightEntry_one`,
  `Papers.arxiv_2206_08827.polyWeightEntry_two`
- `Papers.arxiv_2206_08827.list_prod_map_four_succ`,
  `Papers.arxiv_2206_08827.list_prod_map_four_02`,
  `Papers.arxiv_2206_08827.list_prod_map_four_13`,
  `Papers.arxiv_2206_08827.list_prod_map_four_03`,
  `Papers.arxiv_2206_08827.lift_four_apply_succ`,
  `Papers.arxiv_2206_08827.lift_four_apply_02`,
  `Papers.arxiv_2206_08827.lift_four_apply_13`,
  `Papers.arxiv_2206_08827.lift_four_apply_03`
- `Papers.arxiv_2206_08827.examplePolyOne`, `Papers.arxiv_2206_08827.examplePolyTwo`

## Source correspondence

- `sec_poly_and_power.tex` (`\label{eq:step-1}`, lines 186–323):
  `wordWeightEntry_one`, `wordWeightEntry_two`, `examplePolyOne`, `examplePolyTwo`.
- `sec_proof_for_4.tex` (`\label{lem:product}`, lines 4–169; `\label{lem:polynomialMap}`,
  lines 173–290): `list_prod_map_four_succ`, `list_prod_map_four_02`, `list_prod_map_four_13`,
  `list_prod_map_four_03`, `lift_four_apply_succ`, `lift_four_apply_02`, `lift_four_apply_13`,
  `lift_four_apply_03`.

## Formalization Notes

In `sec_poly_and_power.tex`, the displayed example matrices contain minor copy-paste typos
(line 207 repeats `(a_1 + h_1) c_1 + c_2 + c_3` instead of `(a_1 + l_1) d_1 + d_2 + d_3` in the
`(1, 4)` entry of Example 1, line 269 prints `c_2` for `d_2`, and lines 305–321 list three
variables for the two-variable polynomial `x y + y x`); the multi-index polynomial formulas in
lines 234–251 and 304–322 are exact on their true variable counts (`Fin 3` and `Fin 2`).
-/

public section

namespace Papers.arxiv_2206_08827

open FreeAlgebra

/-! ### 1. Explicit `4 × 4` product and polynomial map formulas (`sec_proof_for_4.tex`) -/

section FourByFour

variable {R : Type*} [CommSemiring R] {n m : ℕ}

private lemma prod_filter_lt_zero {k : ℕ} (f : Fin (k + 1) → R) :
    ∏ j ∈ Finset.univ.filter (· < (0 : Fin (k + 1))), f j = 1 := by simp

private lemma prod_filter_zero_lt {k : ℕ} (f : Fin (k + 1) → R) :
    ∏ j ∈ Finset.univ.filter ((0 : Fin (k + 1)) < ·), f j = ∏ j : Fin k, f j.succ := by
  rw [Finset.prod_filter, Fin.prod_univ_succ]; simp [Fin.succ_pos]

private lemma prod_filter_lt_succ {k : ℕ} (s : Fin k) (f : Fin (k + 1) → R) :
    ∏ j ∈ Finset.univ.filter (· < s.succ), f j =
      f 0 * ∏ j ∈ Finset.univ.filter (· < s), f j.succ := by
  rw [Finset.prod_filter, Fin.prod_univ_succ, Finset.prod_filter]; simp [Fin.succ_pos]

private lemma prod_filter_succ_lt {k : ℕ} (s : Fin k) (f : Fin (k + 1) → R) :
    ∏ j ∈ Finset.univ.filter (s.succ < ·), f j =
      ∏ j ∈ Finset.univ.filter (s < ·), f j.succ := by
  rw [Finset.prod_filter, Fin.prod_univ_succ, Finset.prod_filter]; simp

private lemma prod_filter_zero_lt_and_lt_succ {k : ℕ} (t : Fin k) (f : Fin (k + 1) → R) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ (0 : Fin (k + 1)) < j ∧ j < t.succ), f j =
      ∏ j ∈ Finset.univ.filter (· < t), f j.succ := by
  rw [Finset.prod_filter, Fin.prod_univ_succ, Finset.prod_filter]; simp [Fin.succ_pos]

private lemma prod_filter_succ_lt_and_lt_succ {k : ℕ} (s t : Fin k) (f : Fin (k + 1) → R) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ s.succ < j ∧ j < t.succ), f j =
      ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ s < j ∧ j < t), f j.succ := by
  rw [Finset.prod_filter, Fin.prod_univ_succ, Finset.prod_filter]; simp

private lemma sum_filter_zero_lt {M : Type*} [AddCommMonoid M] {k : ℕ} (g : Fin (k + 1) → M) :
    ∑ t ∈ Finset.univ.filter ((0 : Fin (k + 1)) < ·), g t = ∑ t : Fin k, g t.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ]; simp [Fin.succ_pos]

private lemma sum_filter_succ_lt {M : Type*} [AddCommMonoid M] {k : ℕ} (s : Fin k)
    (g : Fin (k + 1) → M) :
    ∑ t ∈ Finset.univ.filter (s.succ < ·), g t =
      ∑ t ∈ Finset.univ.filter (s < ·), g t.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]; simp

private lemma getElem_cons_zero_fin {α : Type*} (x : α) (w : List α) :
    (x :: w)[(0 : Fin (w.length + 1))] = x := rfl

private lemma getElem_cons_succ_fin {α : Type*} (x : α) (w : List α) (i : Fin w.length) :
    (x :: w)[i.succ] = w[i] := rfl

/-- Weight-`1` word entry expansion: for `α < β`,
`wordWeightEntry u w α β 1` sums `(∏_{j < s} a_{αα}) * a_{αβ} * (∏_{j > s} a_{ββ})`. -/
theorem wordWeightEntry_one (u : Fin n → UpperTriangularAlg R m) (w : List (Fin n))
    {α β : Fin m} (hαβ : α < β) :
    wordWeightEntry u w α β 1 =
      ∑ s : Fin w.length,
        (∏ j ∈ Finset.univ.filter (· < s), (u w[j] : Matrix (Fin m) (Fin m) R) α α) *
        (u w[s] : Matrix (Fin m) (Fin m) R) α β *
        (∏ j ∈ Finset.univ.filter (s < ·), (u w[j] : Matrix (Fin m) (Fin m) R) β β) := by
  induction w with
  | nil => simp [wordWeightEntry_def]
  | cons x w ih =>
    rw [wordWeightEntry_cons_succ, ih]
    have hsec : ∑ γ ∈ Finset.univ.filter (α < ·),
        (u x : Matrix (Fin m) (Fin m) R) α γ * wordWeightEntry u w γ β 0 =
        (u x : Matrix (Fin m) (Fin m) R) α β *
          ∏ j : Fin w.length, (u w[j] : Matrix (Fin m) (Fin m) R) β β := by
      rw [Finset.sum_eq_single β]
      · rw [wordWeightEntry_zero_self]
      · intro γ _ hne; rw [wordWeightEntry_zero_of_ne u w hne, mul_zero]
      · intro hβ; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαβ⟩) hβ
    rw [hsec]
    change _ = ∑ s : Fin (w.length + 1),
      (∏ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j < s),
        (u (x :: w)[j] : Matrix (Fin m) (Fin m) R) α α) *
      (u (x :: w)[s] : Matrix (Fin m) (Fin m) R) α β *
      (∏ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ s < j),
        (u (x :: w)[j] : Matrix (Fin m) (Fin m) R) β β)
    rw [Fin.sum_univ_succ, prod_filter_lt_zero, prod_filter_zero_lt, one_mul, Finset.mul_sum,
      add_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [prod_filter_lt_succ, prod_filter_succ_lt]
    simp_rw [getElem_cons_zero_fin, getElem_cons_succ_fin]; ring

/-- Weight-`2` word entry expansion: `wordWeightEntry u w α β 2` sums over
intermediate vertices `α < γ < β` and pairs `s < t`. -/
theorem wordWeightEntry_two (u : Fin n → UpperTriangularAlg R m) (w : List (Fin n))
    (α β : Fin m) :
    wordWeightEntry u w α β 2 =
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin m ↦ α < γ ∧ γ < β),
        ∑ s : Fin w.length, ∑ t ∈ Finset.univ.filter (s < ·),
          (∏ j ∈ Finset.univ.filter (· < s), (u w[j] : Matrix (Fin m) (Fin m) R) α α) *
          (u w[s] : Matrix (Fin m) (Fin m) R) α γ *
          (∏ j ∈ Finset.univ.filter (fun j ↦ s < j ∧ j < t),
            (u w[j] : Matrix (Fin m) (Fin m) R) γ γ) *
          (u w[t] : Matrix (Fin m) (Fin m) R) γ β *
          (∏ j ∈ Finset.univ.filter (t < ·), (u w[j] : Matrix (Fin m) (Fin m) R) β β) := by
  induction w with
  | nil => simp [wordWeightEntry_def]
  | cons x w ih =>
    rw [wordWeightEntry_cons_succ, ih, Finset.mul_sum]
    have hsec : ∑ γ ∈ Finset.univ.filter (α < ·),
        (u x : Matrix (Fin m) (Fin m) R) α γ * wordWeightEntry u w γ β 1 =
        ∑ γ ∈ Finset.univ.filter (fun γ : Fin m ↦ α < γ ∧ γ < β),
          (u x : Matrix (Fin m) (Fin m) R) α γ * wordWeightEntry u w γ β 1 := by
      symm
      refine Finset.sum_subset (fun γ hγ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hγ).2.1⟩) fun γ hγ hnot ↦ ?_
      rw [Finset.mem_filter] at hγ hnot
      have hng : ¬ γ < β := fun hlt ↦ hnot ⟨Finset.mem_univ _, hγ.2, hlt⟩
      rw [wordWeightEntry_def, strictChains_one_of_not_lt hng, Finset.sum_empty, mul_zero]
    rw [hsec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [wordWeightEntry_one u w (Finset.mem_filter.mp hγ).2.2]
    change _ = ∑ s : Fin (w.length + 1),
      ∑ t ∈ Finset.univ.filter (fun t : Fin (w.length + 1) ↦ s < t),
        (∏ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j < s),
          (u (x :: w)[j] : Matrix (Fin m) (Fin m) R) α α) *
        (u (x :: w)[s] : Matrix (Fin m) (Fin m) R) α γ *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ s < j ∧ j < t),
          (u (x :: w)[j] : Matrix (Fin m) (Fin m) R) γ γ) *
        (u (x :: w)[t] : Matrix (Fin m) (Fin m) R) γ β *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ t < j),
          (u (x :: w)[j] : Matrix (Fin m) (Fin m) R) β β)
    rw [Fin.sum_univ_succ, sum_filter_zero_lt, add_comm]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [prod_filter_lt_zero, prod_filter_zero_lt_and_lt_succ, prod_filter_succ_lt]
      simp_rw [getElem_cons_zero_fin, getElem_cons_succ_fin]; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [sum_filter_succ_lt, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [prod_filter_lt_succ, prod_filter_succ_lt_and_lt_succ, prod_filter_succ_lt]
      simp_rw [getElem_cons_zero_fin, getElem_cons_succ_fin]; ring

/-- Weight-`3` word entry expansion at `(0, 3)` in `4 × 4` upper-triangular matrices. -/
theorem wordWeightEntry_three_zero_three (u : Fin n → UpperTriangularAlg R 4) (w : List (Fin n)) :
    wordWeightEntry u w (0 : Fin 4) (3 : Fin 4) 3 =
      ∑ s : Fin w.length, ∑ t ∈ Finset.univ.filter (s < ·), ∑ v ∈ Finset.univ.filter (t < ·),
        (∏ j ∈ Finset.univ.filter (· < s), (u w[j] : Matrix (Fin 4) (Fin 4) R) 0 0) *
        (u w[s] : Matrix (Fin 4) (Fin 4) R) 0 1 *
        (∏ j ∈ Finset.univ.filter (fun j ↦ s < j ∧ j < t),
          (u w[j] : Matrix (Fin 4) (Fin 4) R) 1 1) *
        (u w[t] : Matrix (Fin 4) (Fin 4) R) 1 2 *
        (∏ j ∈ Finset.univ.filter (fun j ↦ t < j ∧ j < v),
          (u w[j] : Matrix (Fin 4) (Fin 4) R) 2 2) *
        (u w[v] : Matrix (Fin 4) (Fin 4) R) 2 3 *
        (∏ j ∈ Finset.univ.filter (v < ·), (u w[j] : Matrix (Fin 4) (Fin 4) R) 3 3) := by
  induction w with
  | nil => simp [wordWeightEntry_def]
  | cons x w ih =>
    rw [wordWeightEntry_cons_succ, ih]
    have hsec : ∑ γ ∈ Finset.univ.filter ((0 : Fin 4) < ·),
        (u x : Matrix (Fin 4) (Fin 4) R) 0 γ * wordWeightEntry u w γ 3 2 =
        (u x : Matrix (Fin 4) (Fin 4) R) 0 1 * wordWeightEntry u w 1 3 2 := by
      rw [Finset.sum_eq_single (1 : Fin 4)]
      · intro γ hγ hne; rw [Finset.mem_filter] at hγ
        have hlt : ((3 : Fin 4) : ℕ) < (γ : ℕ) + 2 := by fin_cases γ <;> simp_all
        rw [wordWeightEntry_eq_zero_of_lt u w hlt, mul_zero]
      · intro h1; exact absurd (by decide) h1
    have hmid : (Finset.univ.filter fun γ : Fin 4 ↦ (1 : Fin 4) < γ ∧ γ < 3) = {2} := by decide
    rw [hsec, wordWeightEntry_two u w 1 3, hmid, Finset.sum_singleton]
    change _ = ∑ s : Fin (w.length + 1),
      ∑ t ∈ Finset.univ.filter (fun t : Fin (w.length + 1) ↦ s < t),
        ∑ v ∈ Finset.univ.filter (fun v : Fin (w.length + 1) ↦ t < v),
          (∏ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ j < s),
            (u (x :: w)[j] : Matrix (Fin 4) (Fin 4) R) 0 0) *
          (u (x :: w)[s] : Matrix (Fin 4) (Fin 4) R) 0 1 *
          (∏ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ s < j ∧ j < t),
            (u (x :: w)[j] : Matrix (Fin 4) (Fin 4) R) 1 1) *
          (u (x :: w)[t] : Matrix (Fin 4) (Fin 4) R) 1 2 *
          (∏ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ t < j ∧ j < v),
            (u (x :: w)[j] : Matrix (Fin 4) (Fin 4) R) 2 2) *
          (u (x :: w)[v] : Matrix (Fin 4) (Fin 4) R) 2 3 *
          (∏ j ∈ Finset.univ.filter (fun j : Fin (w.length + 1) ↦ v < j),
            (u (x :: w)[j] : Matrix (Fin 4) (Fin 4) R) 3 3)
    rw [Fin.sum_univ_succ, sum_filter_zero_lt, add_comm]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [sum_filter_succ_lt, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [prod_filter_lt_zero, prod_filter_zero_lt_and_lt_succ, prod_filter_succ_lt_and_lt_succ,
        prod_filter_succ_lt]
      simp_rw [getElem_cons_zero_fin, getElem_cons_succ_fin]; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [sum_filter_succ_lt, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [sum_filter_succ_lt, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [prod_filter_lt_succ, prod_filter_succ_lt_and_lt_succ, prod_filter_succ_lt_and_lt_succ,
        prod_filter_succ_lt]
      simp_rw [getElem_cons_zero_fin, getElem_cons_succ_fin]; ring

/-- **4 × 4 product formula, superdiagonal entries `(l, l + 1)`**. -/
theorem list_prod_map_four_succ (u : Fin n → UpperTriangularAlg R 4) (w : List (Fin n))
    (l : Fin 3) :
    ((w.map u).prod : Matrix (Fin 4) (Fin 4) R) l.castSucc l.succ =
      ∑ s : Fin w.length,
        (∏ j ∈ Finset.univ.filter (· < s),
          (u w[j] : Matrix (Fin 4) (Fin 4) R) l.castSucc l.castSucc) *
        (u w[s] : Matrix (Fin 4) (Fin 4) R) l.castSucc l.succ *
        (∏ j ∈ Finset.univ.filter (s < ·),
          (u w[j] : Matrix (Fin 4) (Fin 4) R) l.succ l.succ) := by
  rw [list_prod_map_apply_of_lt u w Fin.castSucc_lt_succ]
  have hsub : (l.succ : ℕ) - (l.castSucc : ℕ) = 1 := by simp
  rw [hsub, Finset.Icc_self, Finset.sum_singleton, wordWeightEntry_one u w Fin.castSucc_lt_succ]

/-- **4 × 4 product formula, `(0, 2)` entry** (`\label{lem:product}`, `sec_proof_for_4.tex`). -/
theorem list_prod_map_four_02 (u : Fin n → UpperTriangularAlg R 4) (w : List (Fin n)) :
    ((w.map u).prod : Matrix (Fin 4) (Fin 4) R) 0 2 =
      (∑ s : Fin w.length,
        (∏ j ∈ Finset.univ.filter (· < s), (u w[j] : Matrix (Fin 4) (Fin 4) R) 0 0) *
        (u w[s] : Matrix (Fin 4) (Fin 4) R) 0 2 *
        (∏ j ∈ Finset.univ.filter (s < ·), (u w[j] : Matrix (Fin 4) (Fin 4) R) 2 2)) +
      ∑ s : Fin w.length, ∑ t ∈ Finset.univ.filter (s < ·),
        (∏ j ∈ Finset.univ.filter (· < s), (u w[j] : Matrix (Fin 4) (Fin 4) R) 0 0) *
        (u w[s] : Matrix (Fin 4) (Fin 4) R) 0 1 *
        (∏ j ∈ Finset.univ.filter (fun j ↦ s < j ∧ j < t),
          (u w[j] : Matrix (Fin 4) (Fin 4) R) 1 1) *
        (u w[t] : Matrix (Fin 4) (Fin 4) R) 1 2 *
        (∏ j ∈ Finset.univ.filter (t < ·), (u w[j] : Matrix (Fin 4) (Fin 4) R) 2 2) := by
  rw [list_prod_map_apply_of_lt u w (by decide : (0 : Fin 4) < 2)]
  have hIcc : Finset.Icc 1 (((2 : Fin 4) : ℕ) - ((0 : Fin 4) : ℕ)) = {1, 2} := by decide
  have hmid : (Finset.univ.filter fun γ : Fin 4 ↦ (0 : Fin 4) < γ ∧ γ < 2) = {1} := by decide
  rw [hIcc, Finset.sum_pair (by decide), wordWeightEntry_one u w (by decide),
    wordWeightEntry_two u w 0 2, hmid, Finset.sum_singleton]

/-- **4 × 4 product formula, `(1, 3)` entry** (`\label{lem:product}`, `sec_proof_for_4.tex`). -/
theorem list_prod_map_four_13 (u : Fin n → UpperTriangularAlg R 4) (w : List (Fin n)) :
    ((w.map u).prod : Matrix (Fin 4) (Fin 4) R) 1 3 =
      (∑ s : Fin w.length,
        (∏ j ∈ Finset.univ.filter (· < s), (u w[j] : Matrix (Fin 4) (Fin 4) R) 1 1) *
        (u w[s] : Matrix (Fin 4) (Fin 4) R) 1 3 *
        (∏ j ∈ Finset.univ.filter (s < ·), (u w[j] : Matrix (Fin 4) (Fin 4) R) 3 3)) +
      ∑ s : Fin w.length, ∑ t ∈ Finset.univ.filter (s < ·),
        (∏ j ∈ Finset.univ.filter (· < s), (u w[j] : Matrix (Fin 4) (Fin 4) R) 1 1) *
        (u w[s] : Matrix (Fin 4) (Fin 4) R) 1 2 *
        (∏ j ∈ Finset.univ.filter (fun j ↦ s < j ∧ j < t),
          (u w[j] : Matrix (Fin 4) (Fin 4) R) 2 2) *
        (u w[t] : Matrix (Fin 4) (Fin 4) R) 2 3 *
        (∏ j ∈ Finset.univ.filter (t < ·), (u w[j] : Matrix (Fin 4) (Fin 4) R) 3 3) := by
  rw [list_prod_map_apply_of_lt u w (by decide : (1 : Fin 4) < 3)]
  have hIcc : Finset.Icc 1 (((3 : Fin 4) : ℕ) - ((1 : Fin 4) : ℕ)) = {1, 2} := by decide
  have hmid : (Finset.univ.filter fun γ : Fin 4 ↦ (1 : Fin 4) < γ ∧ γ < 3) = {2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), wordWeightEntry_one u w (by decide),
    wordWeightEntry_two u w 1 3, hmid, Finset.sum_singleton]

/-- **4 × 4 product formula, `(0, 3)` entry** (`\label{lem:product}`, `sec_proof_for_4.tex`). -/
theorem list_prod_map_four_03 (u : Fin n → UpperTriangularAlg R 4) (w : List (Fin n)) :
    ((w.map u).prod : Matrix (Fin 4) (Fin 4) R) 0 3 =
      (∑ s : Fin w.length,
        (∏ j ∈ Finset.univ.filter (· < s), (u w[j] : Matrix (Fin 4) (Fin 4) R) 0 0) *
        (u w[s] : Matrix (Fin 4) (Fin 4) R) 0 3 *
        (∏ j ∈ Finset.univ.filter (s < ·), (u w[j] : Matrix (Fin 4) (Fin 4) R) 3 3)) +
      (∑ s : Fin w.length, ∑ t ∈ Finset.univ.filter (s < ·),
        (∏ j ∈ Finset.univ.filter (· < s), (u w[j] : Matrix (Fin 4) (Fin 4) R) 0 0) *
        (u w[s] : Matrix (Fin 4) (Fin 4) R) 0 1 *
        (∏ j ∈ Finset.univ.filter (fun j ↦ s < j ∧ j < t),
          (u w[j] : Matrix (Fin 4) (Fin 4) R) 1 1) *
        (u w[t] : Matrix (Fin 4) (Fin 4) R) 1 3 *
        (∏ j ∈ Finset.univ.filter (t < ·), (u w[j] : Matrix (Fin 4) (Fin 4) R) 3 3)) +
      (∑ s : Fin w.length, ∑ t ∈ Finset.univ.filter (s < ·),
        (∏ j ∈ Finset.univ.filter (· < s), (u w[j] : Matrix (Fin 4) (Fin 4) R) 0 0) *
        (u w[s] : Matrix (Fin 4) (Fin 4) R) 0 2 *
        (∏ j ∈ Finset.univ.filter (fun j ↦ s < j ∧ j < t),
          (u w[j] : Matrix (Fin 4) (Fin 4) R) 2 2) *
        (u w[t] : Matrix (Fin 4) (Fin 4) R) 2 3 *
        (∏ j ∈ Finset.univ.filter (t < ·), (u w[j] : Matrix (Fin 4) (Fin 4) R) 3 3)) +
      ∑ s : Fin w.length, ∑ t ∈ Finset.univ.filter (s < ·), ∑ v ∈ Finset.univ.filter (t < ·),
        (∏ j ∈ Finset.univ.filter (· < s), (u w[j] : Matrix (Fin 4) (Fin 4) R) 0 0) *
        (u w[s] : Matrix (Fin 4) (Fin 4) R) 0 1 *
        (∏ j ∈ Finset.univ.filter (fun j ↦ s < j ∧ j < t),
          (u w[j] : Matrix (Fin 4) (Fin 4) R) 1 1) *
        (u w[t] : Matrix (Fin 4) (Fin 4) R) 1 2 *
        (∏ j ∈ Finset.univ.filter (fun j ↦ t < j ∧ j < v),
          (u w[j] : Matrix (Fin 4) (Fin 4) R) 2 2) *
        (u w[v] : Matrix (Fin 4) (Fin 4) R) 2 3 *
        (∏ j ∈ Finset.univ.filter (v < ·), (u w[j] : Matrix (Fin 4) (Fin 4) R) 3 3) := by
  rw [list_prod_map_apply_of_lt u w (by decide : (0 : Fin 4) < 3)]
  have hIcc : Finset.Icc 1 (((3 : Fin 4) : ℕ) - ((0 : Fin 4) : ℕ)) = {1, 2, 3} := by decide
  have hmid : (Finset.univ.filter fun γ : Fin 4 ↦ (0 : Fin 4) < γ ∧ γ < 3) = {1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    wordWeightEntry_one u w (by decide), wordWeightEntry_two u w 0 3,
    wordWeightEntry_three_zero_three u w, hmid, Finset.sum_pair (by decide)]
  ring

private lemma strictChains_two_eq (α β : Fin m) :
    strictChains m α β 2 =
      (Finset.univ.filter fun γ : Fin m ↦ α < γ ∧ γ < β).image (fun γ ↦ ![α, γ, β]) := by
  ext η
  simp only [mem_strictChains_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hmono, h0, h2⟩
    refine ⟨η 1, ⟨by simpa [h0] using hmono (by decide : (0 : Fin 3) < 1),
      by have h2' : η 2 = β := h2; simpa [h2'] using hmono (by decide : (1 : Fin 3) < 2)⟩, ?_⟩
    funext t; fin_cases t; exacts [h0.symm, rfl, h2.symm]
  · rintro ⟨γ, ⟨hαγ, hγβ⟩, rfl⟩
    exact ⟨Fin.strictMono_iff_lt_succ.mpr fun t ↦ by fin_cases t; exacts [hαγ, hγβ], rfl, rfl⟩

/-- Weight-`1` polynomial entry expansion: for `α < β`, `polyWeightEntry u p α β 1` sums
`eval ![diagVec u α, diagVec u β] (mipPoly p ![i]) * (u i) α β`. -/
theorem polyWeightEntry_one (u : Fin n → UpperTriangularAlg R m) (p : FreeAlgebra R (Fin n))
    {α β : Fin m} (hαβ : α < β) :
    polyWeightEntry u p α β 1 =
      ∑ i : Fin n,
        MvPolynomial.eval (Function.uncurry ![diagVec u α, diagVec u β]) (mipPoly p ![i]) *
          (u i : Matrix (Fin m) (Fin m) R) α β := by
  rw [polyWeightEntry_def, strictChains_one_of_lt hαβ, Finset.sum_singleton]
  let e : Fin n ≃ (Fin 1 → Fin n) := (Equiv.funUnique (Fin 1) (Fin n)).symm
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : e i = ![i] := funext fun t ↦ by fin_cases t; rfl
  have hv : (fun q : Fin 2 × Fin n ↦
      (u q.2 : Matrix (Fin m) (Fin m) R) (![α, β] q.1) (![α, β] q.1)) =
      Function.uncurry ![diagVec u α, diagVec u β] := funext fun ⟨a, _⟩ ↦ by fin_cases a <;> simp
  rw [he, hv, Fin.prod_univ_one]; rfl

/-- Weight-`2` polynomial entry expansion over intermediate vertices `α < γ < β` and `(i, j)`. -/
theorem polyWeightEntry_two (u : Fin n → UpperTriangularAlg R m) (p : FreeAlgebra R (Fin n))
    (α β : Fin m) :
    polyWeightEntry u p α β 2 =
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin m ↦ α < γ ∧ γ < β),
        ∑ i : Fin n, ∑ j : Fin n,
          MvPolynomial.eval
            (Function.uncurry ![diagVec u α, diagVec u γ, diagVec u β]) (mipPoly p ![i, j]) *
            ((u i : Matrix (Fin m) (Fin m) R) α γ * (u j : Matrix (Fin m) (Fin m) R) γ β) := by
  rw [polyWeightEntry_def, strictChains_two_eq, Finset.sum_image (fun _ _ _ _ h ↦ by
    simpa using congrFun h 1)]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
    ⟨fun q ↦ ![q.1, q.2], fun f ↦ (f 0, f 1), fun ⟨_, _⟩ ↦ rfl,
      fun f ↦ funext fun t ↦ by fin_cases t <;> rfl⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hv : (fun q : Fin 3 × Fin n ↦
      (u q.2 : Matrix (Fin m) (Fin m) R) (![α, γ, β] q.1) (![α, γ, β] q.1)) =
      Function.uncurry ![diagVec u α, diagVec u γ, diagVec u β] :=
    funext fun ⟨a, _⟩ ↦ by fin_cases a <;> simp
  rw [hv, Fin.prod_univ_two]; rfl

/-- Weight-`3` polynomial entry expansion at `(0, 3)` in `4 × 4` upper-triangular matrices. -/
theorem polyWeightEntry_three_zero_three (u : Fin n → UpperTriangularAlg R 4)
    (p : FreeAlgebra R (Fin n)) :
    polyWeightEntry u p (0 : Fin 4) (3 : Fin 4) 3 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        MvPolynomial.eval
          (Function.uncurry ![diagVec u 0, diagVec u 1, diagVec u 2, diagVec u 3])
          (mipPoly p ![i, j, k]) *
          ((u i : Matrix (Fin 4) (Fin 4) R) 0 1 *
           (u j : Matrix (Fin 4) (Fin 4) R) 1 2 *
           (u k : Matrix (Fin 4) (Fin 4) R) 2 3) := by
  rw [polyWeightEntry_def, strictChains_eq_singleton_of_add (by decide), Finset.sum_singleton]
  have hη : (fun t : Fin 4 ↦ (⟨(0 : Fin 4).val + t.val, by omega⟩ : Fin 4)) = ![0, 1, 2, 3] :=
    funext fun t ↦ by fin_cases t <;> rfl
  rw [hη]
  let e : ((Fin n × Fin n) × Fin n) ≃ (Fin 3 → Fin n) :=
    ⟨fun q ↦ ![q.1.1, q.1.2, q.2], fun f ↦ ((f 0, f 1), f 2), fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      fun f ↦ funext fun t ↦ by fin_cases t <;> rfl⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have hv : (fun q : Fin 4 × Fin n ↦
      (u q.2 : Matrix (Fin 4) (Fin 4) R) (![0, 1, 2, 3] q.1) (![0, 1, 2, 3] q.1)) =
      Function.uncurry ![diagVec u 0, diagVec u 1, diagVec u 2, diagVec u 3] :=
    funext fun ⟨a, _⟩ ↦ by fin_cases a <;> simp
  rw [hv, Fin.prod_univ_three]; rfl

/-- **4 × 4 polynomial map, superdiagonal entries `(l, l + 1)`**. -/
theorem lift_four_apply_succ (u : Fin n → UpperTriangularAlg R 4) (p : FreeAlgebra R (Fin n))
    (l : Fin 3) :
    (FreeAlgebra.lift R u p : Matrix (Fin 4) (Fin 4) R) l.castSucc l.succ =
      ∑ i : Fin n,
        MvPolynomial.eval
          (Function.uncurry ![diagVec u l.castSucc, diagVec u l.succ]) (mipPoly p ![i]) *
          (u i : Matrix (Fin 4) (Fin 4) R) l.castSucc l.succ := by
  rw [lift_apply_eq_sum_polyWeightEntry u p Fin.castSucc_lt_succ]
  have hsub : (l.succ : ℕ) - (l.castSucc : ℕ) = 1 := by simp
  rw [hsub, Finset.Icc_self, Finset.sum_singleton, polyWeightEntry_one u p Fin.castSucc_lt_succ]

/-- **4 × 4 polynomial map, `(0, 2)` entry**. -/
theorem lift_four_apply_02 (u : Fin n → UpperTriangularAlg R 4) (p : FreeAlgebra R (Fin n)) :
    (FreeAlgebra.lift R u p : Matrix (Fin 4) (Fin 4) R) 0 2 =
      (∑ i : Fin n,
        MvPolynomial.eval (Function.uncurry ![diagVec u 0, diagVec u 2]) (mipPoly p ![i]) *
          (u i : Matrix (Fin 4) (Fin 4) R) 0 2) +
      ∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.eval
          (Function.uncurry ![diagVec u 0, diagVec u 1, diagVec u 2]) (mipPoly p ![i, j]) *
          ((u i : Matrix (Fin 4) (Fin 4) R) 0 1 * (u j : Matrix (Fin 4) (Fin 4) R) 1 2) := by
  rw [lift_apply_eq_sum_polyWeightEntry u p (by decide : (0 : Fin 4) < 2)]
  have hIcc : Finset.Icc 1 (((2 : Fin 4) : ℕ) - ((0 : Fin 4) : ℕ)) = {1, 2} := by decide
  have hmid : (Finset.univ.filter fun γ : Fin 4 ↦ (0 : Fin 4) < γ ∧ γ < 2) = {1} := by decide
  rw [hIcc, Finset.sum_pair (by decide), polyWeightEntry_one u p (by decide),
    polyWeightEntry_two u p 0 2, hmid, Finset.sum_singleton]

/-- **4 × 4 polynomial map, `(1, 3)` entry**. -/
theorem lift_four_apply_13 (u : Fin n → UpperTriangularAlg R 4) (p : FreeAlgebra R (Fin n)) :
    (FreeAlgebra.lift R u p : Matrix (Fin 4) (Fin 4) R) 1 3 =
      (∑ i : Fin n,
        MvPolynomial.eval (Function.uncurry ![diagVec u 1, diagVec u 3]) (mipPoly p ![i]) *
          (u i : Matrix (Fin 4) (Fin 4) R) 1 3) +
      ∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.eval
          (Function.uncurry ![diagVec u 1, diagVec u 2, diagVec u 3]) (mipPoly p ![i, j]) *
          ((u i : Matrix (Fin 4) (Fin 4) R) 1 2 * (u j : Matrix (Fin 4) (Fin 4) R) 2 3) := by
  rw [lift_apply_eq_sum_polyWeightEntry u p (by decide : (1 : Fin 4) < 3)]
  have hIcc : Finset.Icc 1 (((3 : Fin 4) : ℕ) - ((1 : Fin 4) : ℕ)) = {1, 2} := by decide
  have hmid : (Finset.univ.filter fun γ : Fin 4 ↦ (1 : Fin 4) < γ ∧ γ < 3) = {2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), polyWeightEntry_one u p (by decide),
    polyWeightEntry_two u p 1 3, hmid, Finset.sum_singleton]

/-- **4 × 4 polynomial map, `(0, 3)` entry**. -/
theorem lift_four_apply_03 (u : Fin n → UpperTriangularAlg R 4) (p : FreeAlgebra R (Fin n)) :
    (FreeAlgebra.lift R u p : Matrix (Fin 4) (Fin 4) R) 0 3 =
      (∑ i : Fin n,
        MvPolynomial.eval (Function.uncurry ![diagVec u 0, diagVec u 3]) (mipPoly p ![i]) *
          (u i : Matrix (Fin 4) (Fin 4) R) 0 3) +
      (∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.eval
          (Function.uncurry ![diagVec u 0, diagVec u 1, diagVec u 3]) (mipPoly p ![i, j]) *
          ((u i : Matrix (Fin 4) (Fin 4) R) 0 1 * (u j : Matrix (Fin 4) (Fin 4) R) 1 3)) +
      (∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.eval
          (Function.uncurry ![diagVec u 0, diagVec u 2, diagVec u 3]) (mipPoly p ![i, j]) *
          ((u i : Matrix (Fin 4) (Fin 4) R) 0 2 * (u j : Matrix (Fin 4) (Fin 4) R) 2 3)) +
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        MvPolynomial.eval
          (Function.uncurry ![diagVec u 0, diagVec u 1, diagVec u 2, diagVec u 3])
          (mipPoly p ![i, j, k]) *
          ((u i : Matrix (Fin 4) (Fin 4) R) 0 1 *
           (u j : Matrix (Fin 4) (Fin 4) R) 1 2 *
           (u k : Matrix (Fin 4) (Fin 4) R) 2 3) := by
  rw [lift_apply_eq_sum_polyWeightEntry u p (by decide : (0 : Fin 4) < 3)]
  have hIcc : Finset.Icc 1 (((3 : Fin 4) : ℕ) - ((0 : Fin 4) : ℕ)) = {1, 2, 3} := by decide
  have hmid : (Finset.univ.filter fun γ : Fin 4 ↦ (0 : Fin 4) < γ ∧ γ < 3) = {1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    polyWeightEntry_one u p (by decide), polyWeightEntry_two u p 0 3,
    polyWeightEntry_three_zero_three u p, hmid, Finset.sum_pair (by decide)]
  ring

end FourByFour

/-! ### 2. Concrete examples (`sec_poly_and_power.tex`, lines 186–323) -/

section Examples

variable (R : Type*) [CommSemiring R]

/-- The worked example polynomial $x^2 + y + z$ in `FreeAlgebra R (Fin 3)`. -/
def examplePolyOne : FreeAlgebra R (Fin 3) :=
  FreeAlgebra.ι R 0 ^ 2 + FreeAlgebra.ι R 1 + FreeAlgebra.ι R 2

/-- Definitional expansion of `examplePolyOne`. -/
theorem examplePolyOne_def :
    examplePolyOne R = FreeAlgebra.ι R 0 ^ 2 + FreeAlgebra.ι R 1 + FreeAlgebra.ι R 2 := by rfl

/-- Weight-`1` multi-index polynomials of `examplePolyOne R = x^2 + y + z`. -/
theorem mipPoly_examplePolyOne_one (i : Fin 3) :
    mipPoly (examplePolyOne R) ![i] =
      if i = 0 then MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) else 1 := by
  have hsq : FreeAlgebra.ι R (0 : Fin 3) ^ 2 =
      (([0, 0] : List (Fin 3)).map (FreeAlgebra.ι R)).prod := by simp [sq]
  rw [examplePolyOne_def, mipPoly_add, mipPoly_add, hsq, mipPoly_list_prod_map_ι,
    mipPoly_ι_one, mipPoly_ι_one]
  fin_cases i <;> simp [wordMipPoly_succ_cons, MvPolynomial.rename_X]

/-- Weight-`2` multi-index polynomials of `examplePolyOne R = x^2 + y + z`. -/
theorem mipPoly_examplePolyOne_two (i j : Fin 3) :
    mipPoly (examplePolyOne R) ![i, j] = if i = 0 ∧ j = 0 then 1 else 0 := by
  have hsq : FreeAlgebra.ι R (0 : Fin 3) ^ 2 =
      (([0, 0] : List (Fin 3)).map (FreeAlgebra.ι R)).prod := by simp [sq]
  rw [examplePolyOne_def, mipPoly_add, mipPoly_add, hsq, mipPoly_list_prod_map_ι,
    mipPoly_ι_succ_succ, mipPoly_ι_succ_succ, add_zero, add_zero]
  fin_cases i <;> fin_cases j <;> simp [wordMipPoly_succ_cons]

/-- Weight-`3` multi-index polynomials of `examplePolyOne R = x^2 + y + z` all vanish. -/
theorem mipPoly_examplePolyOne_three (i j k : Fin 3) :
    mipPoly (examplePolyOne R) ![i, j, k] = 0 := by
  have hsq : FreeAlgebra.ι R (0 : Fin 3) ^ 2 =
      (([0, 0] : List (Fin 3)).map (FreeAlgebra.ι R)).prod := by simp [sq]
  rw [examplePolyOne_def, mipPoly_add, mipPoly_add, hsq, mipPoly_list_prod_map_ι,
    mipPoly_ι_succ_succ, mipPoly_ι_succ_succ, wordMipPoly_eq_zero_of_length_lt R (by decide),
    add_zero, add_zero]

/-- The worked example polynomial $x y + y x$ in `FreeAlgebra R (Fin 2)`. -/
def examplePolyTwo : FreeAlgebra R (Fin 2) :=
  FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 + FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0

/-- Definitional expansion of `examplePolyTwo`. -/
theorem examplePolyTwo_def :
    examplePolyTwo R =
      FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 + FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0 := by rfl

/-- Weight-`1` multi-index polynomials of `examplePolyTwo R = x y + y x`. -/
theorem mipPoly_examplePolyTwo_one (i : Fin 2) :
    mipPoly (examplePolyTwo R) ![i] =
      if i = 0 then MvPolynomial.X (0, 1) + MvPolynomial.X (1, 1)
      else MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) := by
  have h01 : FreeAlgebra.ι R (0 : Fin 2) * FreeAlgebra.ι R 1 =
      (([0, 1] : List (Fin 2)).map (FreeAlgebra.ι R)).prod := by simp
  have h10 : FreeAlgebra.ι R (1 : Fin 2) * FreeAlgebra.ι R 0 =
      (([1, 0] : List (Fin 2)).map (FreeAlgebra.ι R)).prod := by simp
  rw [examplePolyTwo_def, mipPoly_add, h01, h10, mipPoly_list_prod_map_ι, mipPoly_list_prod_map_ι]
  fin_cases i <;> simp [wordMipPoly_succ_cons, MvPolynomial.rename_X, add_comm]

/-- Weight-`2` multi-index polynomials of `examplePolyTwo R = x y + y x`. -/
theorem mipPoly_examplePolyTwo_two (i j : Fin 2) :
    mipPoly (examplePolyTwo R) ![i, j] = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := by
  have h01 : FreeAlgebra.ι R (0 : Fin 2) * FreeAlgebra.ι R 1 =
      (([0, 1] : List (Fin 2)).map (FreeAlgebra.ι R)).prod := by simp
  have h10 : FreeAlgebra.ι R (1 : Fin 2) * FreeAlgebra.ι R 0 =
      (([1, 0] : List (Fin 2)).map (FreeAlgebra.ι R)).prod := by simp
  rw [examplePolyTwo_def, mipPoly_add, h01, h10, mipPoly_list_prod_map_ι, mipPoly_list_prod_map_ι]
  fin_cases i <;> fin_cases j <;> simp [wordMipPoly_succ_cons]

/-- Weight-`3` multi-index polynomials of `examplePolyTwo R = x y + y x` all vanish. -/
theorem mipPoly_examplePolyTwo_three (i j k : Fin 2) :
    mipPoly (examplePolyTwo R) ![i, j, k] = 0 := by
  have h01 : FreeAlgebra.ι R (0 : Fin 2) * FreeAlgebra.ι R 1 =
      (([0, 1] : List (Fin 2)).map (FreeAlgebra.ι R)).prod := by simp
  have h10 : FreeAlgebra.ι R (1 : Fin 2) * FreeAlgebra.ι R 0 =
      (([1, 0] : List (Fin 2)).map (FreeAlgebra.ι R)).prod := by simp
  rw [examplePolyTwo_def, mipPoly_add, h01, h10, mipPoly_list_prod_map_ι, mipPoly_list_prod_map_ι,
    wordMipPoly_eq_zero_of_length_lt R (by decide), wordMipPoly_eq_zero_of_length_lt R (by decide),
    add_zero]

end Examples

end Papers.arxiv_2206_08827
