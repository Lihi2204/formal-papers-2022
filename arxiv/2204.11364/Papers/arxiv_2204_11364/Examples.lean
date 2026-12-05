module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2204_11364.LinearScheme
public import Papers.arxiv_2204_11364.Regime2Pairwise

import Papers.arxiv_2204_11364.PolyUtil
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Worked Examples 1 and 2 of Two-Round Linear Secure Aggregation

Complete formalization of Worked Examples 1 and 2 of `arXiv:2204.11364` instantiating
`linearSecAggScheme` with explicit `(a_V, s_k)` vectors, proving full feasibility (`IsFeasible`),
exact optimal communication rates `(1, 1/U)`, exact nontrivial groupwise key counts matching
`neededKeyCount`, capacity-region inclusions, and concrete prime-field witnesses over `ZMod 7` and
`ZMod 2`. Worked Example 3 `(6, 4, 3)` is formalized in `Example3.lean`.

## Main declarations

- Active key counter and two-element subset constructor:
  `activeKeyCard`, `activeKeyCard_def`, `exPairGroupSubset`, `exPairGroupSubset_def`,
  `coe_exPairGroupSubset`.
- Worked case `(K, U, S) = (3, 2, 2)` (`(2 : F) ≠ 0` and `ZMod 7`):
  `example1A`, `example1S`, `example1_fullRank`, `example1_nullOrtho`, `example1_nullRank`,
  `example1_decodableRank`, `example1Scheme`, `example1Scheme_isFeasible`,
  `example1Scheme_rates`, `example1Scheme_activeKeyCard`, `example1_achievable`,
  `example1_capacityRegion_superset`, `example1_achievable_zmod7`.
- Worked case `(K, U, S) = (4, 3, 2)` (arbitrary finite field `F` and `ZMod 2`):
  `example2A`, `example2S`, `example2_align_12`, `example2_align_13`, `example2_align_23`,
  `example2_subspace_align`, `example2_fullRank`, `example2_nullOrtho`, `example2_nullRank`,
  `example2_decodableRank`, `example2Scheme`, `example2Scheme_isFeasible`,
  `example2Scheme_rates`, `example2Scheme_activeKeyCard`, `example2_achievable`,
  `example2_capacityRegion_superset`, `example2_achievable_zmod2`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section IV.A (`\label{ex:case 1}`, lines 554–736): `(K, U, S) = (3, 2, 2)` linear scheme,
    key vectors `\eqref{eq:choice of a for example 1}`, second-round projections `(22)`–`(24)`,
    rates `(1, 1/2)`.
  - Section IV.B (`\label{ex:case 2}`, lines 901–1048): `(K, U, S) = (4, 3, 2)` linear scheme,
    subspace-aligned key vectors `\eqref{eq:example 2 selected vectors}`, second-round
    projections `(27)`–`(30)`, rates `(1, 1/3)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2204_11364

universe u w x y

/-! ### 1. Active Key Counter, Pair Constructor, and Matrix Rank Helpers -/

section Helpers

/-- Number of groupwise key subsets `V` to which `scheme` assigns a nontrivial key alphabet
(`1 < Fintype.card (scheme.keySpace V)`). -/
def activeKeyCard {F : Type u} {K U S L : ℕ}
    (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) : ℕ :=
  (Finset.univ.filter fun V : GroupSubset K S ↦ 1 < Fintype.card (scheme.keySpace V)).card

/-- Definitional unfolding of `activeKeyCard`. -/
theorem activeKeyCard_def {F : Type u} {K U S L : ℕ}
    (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    activeKeyCard scheme =
      (Finset.univ.filter fun V : GroupSubset K S ↦
        1 < Fintype.card (scheme.keySpace V)).card := by
  rfl

/-- Two-element groupwise key subset `{i, j}` of `Fin K` for explicit worked examples. -/
def exPairGroupSubset {K : ℕ} (i j : Fin K)
    (h : ({i, j} : Finset (Fin K)).card = 2 := by decide) : GroupSubset K 2 :=
  ⟨{i, j}, h⟩

/-- Definitional unfolding of `exPairGroupSubset`. -/
theorem exPairGroupSubset_def {K : ℕ} (i j : Fin K) (h : ({i, j} : Finset (Fin K)).card = 2) :
    exPairGroupSubset i j h = ⟨{i, j}, h⟩ := by
  rfl

@[simp]
theorem coe_exPairGroupSubset {K : ℕ} (i j : Fin K) (h : ({i, j} : Finset (Fin K)).card = 2) :
    (exPairGroupSubset i j h).1 = {i, j} := by
  rfl

private lemma dot_fin2 {R : Type*} [Semiring R] (v : Fin 2 → R) (a b : R) :
    v ⬝ᵥ ![a, b] = v 0 * a + v 1 * b := by
  simp [dotProduct, Fin.sum_univ_two]

private lemma dot_fin3 {R : Type*} [Semiring R] (v : Fin 3 → R) (a b c : R) :
    v ⬝ᵥ ![a, b, c] = v 0 * a + v 1 * b + v 2 * c := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma ext_fin2 {α : Type*} [Zero α] {v : Fin 2 → α} (h0 : v 0 = 0) (h1 : v 1 = 0) :
    v = 0 := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma ext_fin3 {α : Type*} [Zero α] {v : Fin 3 → α} (h0 : v 0 = 0) (h1 : v 1 = 0)
    (h2 : v 2 = 0) : v = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

private lemma rank_eq_of_vecMul_eq_zero {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    (M : Matrix m n F) {r : ℕ} (hcard : Fintype.card m = r)
    (hinj : ∀ v : m → F, M.vecMul v = 0 → v = 0) :
    M.rank = r := by
  classical
  rw [← hcard, Matrix.rank_eq_card_iff_vecMul_injective]
  change Function.Injective M.vecMulLinear
  exact LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun v hv ↦ hinj v hv)

private lemma vecMul_col_eq {R m n : Type*} [Semiring R] [Fintype m] (M : Matrix m n R)
    {v : m → R} (hv : M.vecMul v = 0) (c : n) :
    v ⬝ᵥ (fun i ↦ M i c) = 0 :=
  congr_fun hv c

private lemma rank_eq_pred_of_null_and_succAbove {F n : Type*} [Field F] [Fintype n] {m : ℕ}
    (M : Matrix (Fin (m + 1)) n F) {u : Fin (m + 1) → F} (hu0 : u ≠ 0)
    (huM : ∀ c : n, u ⬝ᵥ (fun j ↦ M j c) = 0) (i : Fin (m + 1))
    (hinj : ∀ v : Fin m → F, (M.submatrix i.succAbove id).vecMul v = 0 → v = 0) :
    M.rank = m := by
  have hle : M.rank ≤ m := by
    have hnull := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
    have hu_mem : u ∈ LinearMap.ker M.vecMulLinear := by
      rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply]; ext c; exact huM c
    have hker_pos : 0 < Module.finrank F (LinearMap.ker M.vecMulLinear) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨u, hu_mem⟩, by simpa using hu0⟩
    have hrange : Module.finrank F (LinearMap.range M.vecMulLinear) = M.rank := by
      rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row]
    rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull; omega
  have hge : m ≤ M.rank := by
    have hrk : (M.submatrix i.succAbove id).rank = m :=
      rank_eq_of_vecMul_eq_zero _ (Fintype.card_fin m) hinj
    exact hrk.symm.trans_le (Matrix.rank_submatrix_le M i.succAbove id)
  exact le_antisymm hle hge

private lemma submatrix_succAbove_col {R n : Type*} [Semiring R] {m : ℕ}
    (a : n → Fin (m + 1) → R) (i : Fin (m + 1)) {v : Fin m → R}
    (hv : ((Matrix.of fun j (c : n) ↦ a c j).submatrix i.succAbove id).vecMul v = 0)
    (c : n) :
    (∑ l : Fin m, v l * a c (i.succAbove l)) = 0 :=
  congr_fun hv c

private lemma vecMul_subset_sum_eq_zero {F : Type*} [Field F] {K U : ℕ} (s : Fin K → Fin U → F)
    (A : Finset (Fin K)) {v : ↥A → F}
    (hv : (Matrix.of fun (k : ↥A) (j : Fin U) ↦ s k.1 j).vecMul v = 0) (j : Fin U) :
    (∑ k : Fin K, (if hk : k ∈ A then v ⟨k, hk⟩ else 0) * s k j) = 0 := by
  have hj := congr_fun hv j
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
  refine Eq.trans ?_ hj
  have hfilt : (∑ k : Fin K, (if hk : k ∈ A then v ⟨k, hk⟩ else 0) * s k j) =
      ∑ k ∈ A, (if hk : k ∈ A then v ⟨k, hk⟩ else 0) * s k j := by
    rw [← Finset.sum_filter_of_ne (p := fun k ↦ k ∈ A)]
    · congr 1; ext k; simp
    · intro k _ hne; by_contra hnot; simp [hnot] at hne
  rw [hfilt, ← Finset.sum_attach A]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]

end Helpers

/-! ### 2. Worked Example 1: `(K, U, S) = (3, 2, 2)` -/

section Example1

/-- Key-coding vectors `a_V ∈ F^2` for the `(3, 2, 2)` linear scheme:
`{0, 1} ↦ ![1, 1]`, `{0, 2} ↦ ![1, 2]`, `{1, 2} ↦ ![1, 3]`. -/
def example1A (F : Type u) [Ring F] (V : GroupSubset 3 2) : Fin 2 → F :=
  if V.1 = {0, 1} then ![1, 1]
  else if V.1 = {0, 2} then ![1, 2]
  else if V.1 = {1, 2} then ![1, 3]
  else 0

/-- Definitional unfolding of `example1A`. -/
theorem example1A_def (F : Type u) [Ring F] (V : GroupSubset 3 2) :
    example1A F V =
      if V.1 = {0, 1} then ![1, 1]
      else if V.1 = {0, 2} then ![1, 2]
      else if V.1 = {1, 2} then ![1, 3]
      else 0 := by
  rfl

@[simp] theorem example1A_pair01 (F : Type u) [Ring F] (h) :
    example1A F (exPairGroupSubset 0 1 h) = ![1, 1] := by simp [example1A_def]

@[simp] theorem example1A_pair02 (F : Type u) [Ring F] (h) :
    example1A F (exPairGroupSubset 0 2 h) = ![1, 2] := by
  simp [example1A_def, show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide]

@[simp] theorem example1A_pair12 (F : Type u) [Ring F] (h) :
    example1A F (exPairGroupSubset 1 2 h) = ![1, 3] := by
  simp [example1A_def, show ({1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
    show ({1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide]

/-- Second-round projection vectors `s_k ∈ F^2` for the `(3, 2, 2)` linear scheme:
`0 ↦ ![3, -1]`, `1 ↦ ![2, -1]`, `2 ↦ ![1, -1]`. -/
def example1S (F : Type u) [Ring F] (k : Fin 3) : Fin 2 → F :=
  match k with
  | 0 => ![3, -1]
  | 1 => ![2, -1]
  | 2 => ![1, -1]

/-- Definitional unfolding of `example1S`. -/
theorem example1S_def (F : Type u) [Ring F] (k : Fin 3) :
    example1S F k =
      match k with
      | 0 => ![3, -1]
      | 1 => ![2, -1]
      | 2 => ![1, -1] := by
  rfl

@[simp] theorem example1S_zero (F : Type u) [Ring F] : example1S F 0 = ![3, -1] := by rfl
@[simp] theorem example1S_one (F : Type u) [Ring F] : example1S F 1 = ![2, -1] := by rfl
@[simp] theorem example1S_two (F : Type u) [Ring F] : example1S F 2 = ![1, -1] := by rfl

/-- Full-rank key protection condition (`rank = 2`) for `(3, 2, 2)` when `(2 : F) ≠ 0`. -/
theorem example1_fullRank {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (k : Fin 3) :
    (Matrix.of fun (j : Fin 2) (V : UserKeySubset 3 2 k) ↦ example1A F V.1 j).rank = 2 := by
  refine rank_eq_of_vecMul_eq_zero _ (Fintype.card_fin 2) fun v hv ↦ ?_
  fin_cases k
  · have c0 := vecMul_col_eq _ hv ⟨exPairGroupSubset 0 1, by decide⟩
    have c1 := vecMul_col_eq _ hv ⟨exPairGroupSubset 0 2, by decide⟩
    simp only [Matrix.of_apply, example1A_pair01, example1A_pair02, dot_fin2, mul_one] at c0 c1
    exact ext_fin2 (by linear_combination 2 * c0 - c1) (by linear_combination c1 - c0)
  · have c0 := vecMul_col_eq _ hv ⟨exPairGroupSubset 0 1, by decide⟩
    have c1 := vecMul_col_eq _ hv ⟨exPairGroupSubset 1 2, by decide⟩
    simp only [Matrix.of_apply, example1A_pair01, example1A_pair12, dot_fin2, mul_one] at c0 c1
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (by linear_combination c1 - c0 : (2 : F) * v 1 = 0)
      ).resolve_left h2
    exact ext_fin2 (by linear_combination c0 - hv1) hv1
  · have c0 := vecMul_col_eq _ hv ⟨exPairGroupSubset 0 2, by decide⟩
    have c1 := vecMul_col_eq _ hv ⟨exPairGroupSubset 1 2, by decide⟩
    simp only [Matrix.of_apply, example1A_pair02, example1A_pair12, dot_fin2, mul_one] at c0 c1
    exact ext_fin2 (by linear_combination 3 * c0 - 2 * c1) (by linear_combination c1 - c0)

/-- Orthogonality of `example1S F k` to all keys `V` not known by user `k`. -/
theorem example1_nullOrtho {F : Type u} [Ring F] (k : Fin 3) (V : GroupSubset 3 2)
    (hk : k ∉ V.1) :
    example1S F k ⬝ᵥ example1A F V = 0 := by
  rw [example1A_def]
  split_ifs with h01 h02 h12
  · rw [h01] at hk; fin_cases k <;> simp_all
  · rw [h02] at hk; fin_cases k <;> simp_all
  · rw [h12] at hk; fin_cases k <;> simp_all
  · simp

/-- Null-space rank condition (`rank = 1`) for the non-user key submatrix in `(3, 2, 2)`. -/
theorem example1_nullRank {F : Type u} [Field F] (k : Fin 3) :
    (Matrix.of fun (j : Fin 2) (V : { V : GroupSubset 3 2 // k ∉ V.1 }) ↦
      example1A F V.1 j).rank = 1 := by
  have hs_ne : example1S F k ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun h0 1; fin_cases k <;> simp at h1
  refine rank_eq_pred_of_null_and_succAbove _ hs_ne
    (fun V ↦ example1_nullOrtho k V.1 V.2) 1 fun v hv ↦ ?_
  fin_cases k
  · have c := submatrix_succAbove_col (fun V : { V : GroupSubset 3 2 // (0 : Fin 3) ∉ V.1 } ↦
      example1A F V.1) 1 hv ⟨exPairGroupSubset 1 2, by decide⟩
    ext i; fin_cases i; simpa [Fin.sum_univ_one] using c
  · have c := submatrix_succAbove_col (fun V : { V : GroupSubset 3 2 // (1 : Fin 3) ∉ V.1 } ↦
      example1A F V.1) 1 hv ⟨exPairGroupSubset 0 2, by decide⟩
    ext i; fin_cases i; simpa [Fin.sum_univ_one] using c
  · have c := submatrix_succAbove_col (fun V : { V : GroupSubset 3 2 // (2 : Fin 3) ∉ V.1 } ↦
      example1A F V.1) 1 hv ⟨exPairGroupSubset 0 1, by decide⟩
    ext i; fin_cases i; simpa [Fin.sum_univ_one] using c

/-- Second-round decodability rank condition (`rank = 2`) for `(3, 2, 2)` when `(2 : F) ≠ 0`. -/
theorem example1_decodableRank {F : Type u} [Field F] (h2 : (2 : F) ≠ 0)
    (A : Finset (Fin 3)) (hA : A.card = 2) :
    (Matrix.of fun (k : ↥A) (j : Fin 2) ↦ example1S F k.1 j).rank = 2 := by
  have hcard : Fintype.card ↥A = 2 := by rw [Fintype.card_coe, hA]
  refine rank_eq_of_vecMul_eq_zero _ hcard fun v hv ↦ ?_
  let w : Fin 3 → F := fun k ↦ if hk : k ∈ A then v ⟨k, hk⟩ else 0
  have hj0 := vecMul_subset_sum_eq_zero (example1S F) A hv 0
  have hj1 := vecMul_subset_sum_eq_zero (example1S F) A hv 1
  change (∑ k : Fin 3, w k * example1S F k 0) = 0 at hj0
  change (∑ k : Fin 3, w k * example1S F k 1) = 0 at hj1
  simp only [Fin.sum_univ_three, Fin.isValue, example1S_zero, example1S_one, example1S_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hj0 hj1
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := A) (t := Finset.univ) (by simp [hA])
  have hw_all : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
    fin_cases k₀
    · have ha : w 0 = 0 := by simp at hk₀; simp [w, hk₀]
      exact ⟨ha, by linear_combination hj0 + hj1 - 2 * ha,
        by linear_combination -(hj0 + 2 * hj1) + ha⟩
    · have ha : w 1 = 0 := by simp at hk₀; simp [w, hk₀]
      have hw0 : w 0 = 0 := (mul_eq_zero.mp (by
        linear_combination hj0 + hj1 - ha : (2 : F) * w 0 = 0)).resolve_left h2
      exact ⟨hw0, ha, by linear_combination -hj1 - hw0 - ha⟩
    · have ha : w 2 = 0 := by simp at hk₀; simp [w, hk₀]
      exact ⟨by linear_combination hj0 + 2 * hj1 + ha,
        by linear_combination -(hj0 + 3 * hj1) - 2 * ha, ha⟩
  ext ⟨k, hk⟩
  have hwk : w k = v ⟨k, hk⟩ := dite_eq_left hk
  rw [← hwk]; fin_cases k <;> simp [hw_all]

/-- Concrete `(3, 2, 2)` two-round linear secure aggregation scheme with blocklength `2 * m`
(`d = 1`, zero padding). -/
def example1Scheme (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] (m : ℕ) :
    GroupSecAggScheme.{u, u, u, u} F 3 2 2 (m * 2 * 1) :=
  linearSecAggScheme F m 0 0 (finOneLinearEquiv F) Finset.univ (example1A F) (example1S F)

/-- Definitional unfolding of `example1Scheme`. -/
theorem example1Scheme_def (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] (m : ℕ) :
    example1Scheme F m =
      linearSecAggScheme F m 0 0 (finOneLinearEquiv F) Finset.univ (example1A F)
        (example1S F) := by
  rfl

/-- Full feasibility of `example1Scheme F m` over any finite field `F` with `(2 : F) ≠ 0`. -/
theorem example1Scheme_isFeasible (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (h2 : (2 : F) ≠ 0) (m : ℕ) :
    IsFeasible (example1Scheme F m) := by
  rw [example1Scheme_def]
  exact linearSecAggScheme_isFeasible F (K := 3) (U := 2) (d := 1) m 0 0
    (finOneLinearEquiv F) Finset.univ (example1A F) (example1S F)
    (fun V hV ↦ absurd (Finset.mem_univ V) hV) (example1_fullRank h2)
    example1_nullOrtho (example1_decodableRank h2)

/-- Exact optimal communication rates `(R₁, R₂) = (1, 1 / 2)` of `example1Scheme F m` for
`1 ≤ m`. -/
theorem example1Scheme_rates (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    {m : ℕ} (hm : 1 ≤ m) :
    round1Rate F (example1Scheme F m) = 1 ∧ round2Rate F (example1Scheme F m) = 1 / 2 :=
  ⟨by simpa [example1Scheme_def] using linearSecAggScheme_round1Rate F m 0 0
        (finOneLinearEquiv F) Finset.univ (example1A F) (example1S F)
        (by decide) (by decide) hm (by decide),
   by simpa [example1Scheme_def] using linearSecAggScheme_round2Rate F m 0 0
        (finOneLinearEquiv F) Finset.univ (example1A F) (example1S F)
        (by decide) (by decide) hm (by decide)⟩

/-- Exact nontrivial groupwise key count `3 = neededKeyCount 3 2` of `example1Scheme F m` for
`1 ≤ m`. -/
theorem example1Scheme_activeKeyCard (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    {m : ℕ} (hm : 1 ≤ m) :
    activeKeyCard (example1Scheme F m) = 3 ∧ neededKeyCount 3 2 = 3 := by
  refine ⟨?_, by decide⟩
  rw [activeKeyCard_def, example1Scheme_def,
    linearSecAggScheme_activeKeyCard_eq F m 0 0 (finOneLinearEquiv F) Finset.univ
      (example1A F) (example1S F) hm (by decide),
    Finset.card_univ, card_groupSubset]
  decide

/-- Achievability of `(R₁, R₂) = (1, 1 / 2)` for `(K, U, S) = (3, 2, 2)` over any finite field
`F` with `(2 : F) ≠ 0`. -/
theorem example1_achievable (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (h2 : (2 : F) ≠ 0) :
    Achievable F 3 2 2 1 (1 / 2) := by
  have hrates := example1Scheme_rates F (le_refl 1)
  exact ⟨2, by decide, example1Scheme F 1, example1Scheme_isFeasible F h2 1, hrates.1, hrates.2⟩

/-- Capacity-region inclusion `{R₁ ≥ 1, R₂ ≥ 1 / 2} ⊆ CapacityRegion F 3 2 2` when
`(2 : F) ≠ 0`. -/
theorem example1_capacityRegion_superset (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (h2 : (2 : F) ≠ 0) :
    { p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / 2 ≤ p.2 } ⊆ CapacityRegion F 3 2 2 := by
  simpa using capacityRegion_superset_of_linearCoding F (K := 3) (U := 2) (d := 1)
    (by decide) (by decide) (by decide) (finOneLinearEquiv F) Finset.univ
    (example1A F) (example1S F) (fun V hV ↦ absurd (Finset.mem_univ V) hV)
    (example1_fullRank h2) example1_nullOrtho (example1_decodableRank h2)

/-- Concrete unconditional inhabitation witness: `(R₁, R₂) = (1, 1 / 2)` is achievable for
`(K, U, S) = (3, 2, 2)` over the prime field `ZMod 7`. -/
theorem example1_achievable_zmod7 :
    @Achievable (ZMod 7) (@ZMod.instField 7 ⟨by decide⟩) inferInstance inferInstance
      3 2 2 1 (1 / 2) :=
  @example1_achievable (ZMod 7) (@ZMod.instField 7 ⟨by decide⟩) inferInstance inferInstance
    inferInstance (by decide)

end Example1

/-! ### 3. Worked Example 2: `(K, U, S) = (4, 3, 2)` -/

section Example2

/-- Subspace-aligned key-coding vectors `a_V ∈ F^3` for the `(4, 3, 2)` linear scheme over any
ring `F`. -/
def example2A (F : Type u) [Ring F] (V : GroupSubset 4 2) : Fin 3 → F :=
  if V.1 = {0, 1} then ![1, 0, 0]
  else if V.1 = {0, 2} then ![0, 1, 0]
  else if V.1 = {0, 3} then ![0, 0, 1]
  else if V.1 = {1, 2} then ![1, -1, 0]
  else if V.1 = {1, 3} then ![1, 0, -1]
  else if V.1 = {2, 3} then ![0, 1, -1]
  else 0

/-- Definitional unfolding of `example2A`. -/
theorem example2A_def (F : Type u) [Ring F] (V : GroupSubset 4 2) :
    example2A F V =
      if V.1 = {0, 1} then ![1, 0, 0]
      else if V.1 = {0, 2} then ![0, 1, 0]
      else if V.1 = {0, 3} then ![0, 0, 1]
      else if V.1 = {1, 2} then ![1, -1, 0]
      else if V.1 = {1, 3} then ![1, 0, -1]
      else if V.1 = {2, 3} then ![0, 1, -1]
      else 0 := by
  rfl

@[simp] theorem example2A_pair01 (F : Type u) [Ring F] (h) :
    example2A F (exPairGroupSubset 0 1 h) = ![1, 0, 0] := by simp [example2A_def]

@[simp] theorem example2A_pair02 (F : Type u) [Ring F] (h) :
    example2A F (exPairGroupSubset 0 2 h) = ![0, 1, 0] := by
  rw [example2A_def, coe_exPairGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

@[simp] theorem example2A_pair03 (F : Type u) [Ring F] (h) :
    example2A F (exPairGroupSubset 0 3 h) = ![0, 0, 1] := by
  rw [example2A_def, coe_exPairGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

@[simp] theorem example2A_pair12 (F : Type u) [Ring F] (h) :
    example2A F (exPairGroupSubset 1 2 h) = ![1, -1, 0] := by
  rw [example2A_def, coe_exPairGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

@[simp] theorem example2A_pair13 (F : Type u) [Ring F] (h) :
    example2A F (exPairGroupSubset 1 3 h) = ![1, 0, -1] := by
  rw [example2A_def, coe_exPairGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

@[simp] theorem example2A_pair23 (F : Type u) [Ring F] (h) :
    example2A F (exPairGroupSubset 2 3 h) = ![0, 1, -1] := by
  rw [example2A_def, coe_exPairGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

/-- Pairwise difference construction `a_{1,2} = a_{0,1} - a_{0,2}` for `(4, 3, 2)`. -/
theorem example2_align_12 (F : Type u) [Ring F] :
    example2A F (exPairGroupSubset 1 2) =
      example2A F (exPairGroupSubset 0 1) - example2A F (exPairGroupSubset 0 2) := by
  ext j; fin_cases j <;> simp

/-- Pairwise difference construction `a_{1,3} = a_{0,1} - a_{0,3}` for `(4, 3, 2)`. -/
theorem example2_align_13 (F : Type u) [Ring F] :
    example2A F (exPairGroupSubset 1 3) =
      example2A F (exPairGroupSubset 0 1) - example2A F (exPairGroupSubset 0 3) := by
  ext j; fin_cases j <;> simp

/-- Pairwise difference construction `a_{2,3} = a_{0,2} - a_{0,3}` for `(4, 3, 2)`. -/
theorem example2_align_23 (F : Type u) [Ring F] :
    example2A F (exPairGroupSubset 2 3) =
      example2A F (exPairGroupSubset 0 2) - example2A F (exPairGroupSubset 0 3) := by
  ext j; fin_cases j <;> simp

/-- Interference-alignment relation `a_{1,2} - a_{1,3} = -a_{2,3}` placing `{a_{1,2}, a_{1,3},
a_{2,3}}` in a `2`-dimensional subspace. -/
theorem example2_subspace_align (F : Type u) [Ring F] :
    example2A F (exPairGroupSubset 1 2) - example2A F (exPairGroupSubset 1 3) =
      -example2A F (exPairGroupSubset 2 3) := by
  ext j; fin_cases j <;> simp

/-- Second-round projection vectors `s_k ∈ F^3` for the `(4, 3, 2)` linear scheme:
`0 ↦ ![1, 1, 1]`, `1 ↦ ![1, 0, 0]`, `2 ↦ ![0, 1, 0]`, `3 ↦ ![0, 0, 1]`. -/
def example2S (F : Type u) [Ring F] (k : Fin 4) : Fin 3 → F :=
  match k with
  | 0 => ![1, 1, 1]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 0, 1]

/-- Definitional unfolding of `example2S`. -/
theorem example2S_def (F : Type u) [Ring F] (k : Fin 4) :
    example2S F k =
      match k with
      | 0 => ![1, 1, 1]
      | 1 => ![1, 0, 0]
      | 2 => ![0, 1, 0]
      | 3 => ![0, 0, 1] := by
  rfl

@[simp] theorem example2S_zero (F : Type u) [Ring F] : example2S F 0 = ![1, 1, 1] := by rfl
@[simp] theorem example2S_one (F : Type u) [Ring F] : example2S F 1 = ![1, 0, 0] := by rfl
@[simp] theorem example2S_two (F : Type u) [Ring F] : example2S F 2 = ![0, 1, 0] := by rfl
@[simp] theorem example2S_three (F : Type u) [Ring F] : example2S F 3 = ![0, 0, 1] := by rfl

/-- Characteristic-free full-rank key protection condition (`rank = 3`) for `(4, 3, 2)`. -/
theorem example2_fullRank {F : Type u} [Field F] (k : Fin 4) :
    (Matrix.of fun (j : Fin 3) (V : UserKeySubset 4 2 k) ↦ example2A F V.1 j).rank = 3 := by
  refine rank_eq_of_vecMul_eq_zero _ (Fintype.card_fin 3) fun v hv ↦ ?_
  fin_cases k
  · have c0 := vecMul_col_eq _ hv ⟨exPairGroupSubset 0 1, by decide⟩
    have c1 := vecMul_col_eq _ hv ⟨exPairGroupSubset 0 2, by decide⟩
    have c2 := vecMul_col_eq _ hv ⟨exPairGroupSubset 0 3, by decide⟩
    simp only [Matrix.of_apply, example2A_pair01, example2A_pair02, example2A_pair03, dot_fin3,
      mul_zero, mul_one, add_zero, zero_add] at c0 c1 c2
    exact ext_fin3 c0 c1 c2
  · have c0 := vecMul_col_eq _ hv ⟨exPairGroupSubset 0 1, by decide⟩
    have c1 := vecMul_col_eq _ hv ⟨exPairGroupSubset 1 2, by decide⟩
    have c2 := vecMul_col_eq _ hv ⟨exPairGroupSubset 1 3, by decide⟩
    simp only [Matrix.of_apply, example2A_pair01, example2A_pair12, example2A_pair13, dot_fin3,
      mul_zero, mul_one, add_zero] at c0 c1 c2
    exact ext_fin3 c0 (by linear_combination c0 - c1) (by linear_combination c0 - c2)
  · have c0 := vecMul_col_eq _ hv ⟨exPairGroupSubset 0 2, by decide⟩
    have c1 := vecMul_col_eq _ hv ⟨exPairGroupSubset 1 2, by decide⟩
    have c2 := vecMul_col_eq _ hv ⟨exPairGroupSubset 2 3, by decide⟩
    simp only [Matrix.of_apply, example2A_pair02, example2A_pair12, example2A_pair23, dot_fin3,
      mul_zero, mul_one, add_zero, zero_add] at c0 c1 c2
    exact ext_fin3 (by linear_combination c1 + c0) c0 (by linear_combination c0 - c2)
  · have c0 := vecMul_col_eq _ hv ⟨exPairGroupSubset 0 3, by decide⟩
    have c1 := vecMul_col_eq _ hv ⟨exPairGroupSubset 1 3, by decide⟩
    have c2 := vecMul_col_eq _ hv ⟨exPairGroupSubset 2 3, by decide⟩
    simp only [Matrix.of_apply, example2A_pair03, example2A_pair13, example2A_pair23, dot_fin3,
      mul_zero, mul_one, zero_add] at c0 c1 c2
    exact ext_fin3 (by linear_combination c1 + c0) (by linear_combination c2 + c0) c0

/-- Characteristic-free orthogonality of `example2S F k` to all keys `V` not known by user `k`. -/
theorem example2_nullOrtho {F : Type u} [Ring F] (k : Fin 4) (V : GroupSubset 4 2)
    (hk : k ∉ V.1) :
    example2S F k ⬝ᵥ example2A F V = 0 := by
  rw [example2A_def]
  split_ifs with h01 h02 h03 h12 h13 h23
  · rw [h01] at hk; fin_cases k <;> simp_all
  · rw [h02] at hk; fin_cases k <;> simp_all
  · rw [h03] at hk; fin_cases k <;> simp_all
  · rw [h12] at hk; fin_cases k <;> simp_all
  · rw [h13] at hk; fin_cases k <;> simp_all
  · rw [h23] at hk; fin_cases k <;> simp_all
  · simp

/-- Characteristic-free null-space rank condition (`rank = 2`) for `(4, 3, 2)`. -/
theorem example2_nullRank {F : Type u} [Field F] (k : Fin 4) :
    (Matrix.of fun (j : Fin 3) (V : { V : GroupSubset 4 2 // k ∉ V.1 }) ↦
      example2A F V.1 j).rank = 2 := by
  fin_cases k
  · have hs : example2S F 0 ≠ 0 := fun h ↦ by simpa using congr_fun h 0
    refine rank_eq_pred_of_null_and_succAbove _ hs
      (fun V ↦ example2_nullOrtho 0 V.1 V.2) 0 fun v hv ↦ ?_
    have c0 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 4 2 // (0 : Fin 4) ∉ V.1 } ↦ example2A F V.1) 0 hv
      ⟨exPairGroupSubset 1 2, by decide⟩
    have c1 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 4 2 // (0 : Fin 4) ∉ V.1 } ↦ example2A F V.1) 0 hv
      ⟨exPairGroupSubset 1 3, by decide⟩
    have h0 : v 0 = 0 := by simpa [Fin.sum_univ_two] using c0
    have h1 : v 1 = 0 := by simpa [Fin.sum_univ_two] using c1
    exact ext_fin2 h0 h1
  · have hs : example2S F 1 ≠ 0 := fun h ↦ by simpa using congr_fun h 0
    refine rank_eq_pred_of_null_and_succAbove _ hs
      (fun V ↦ example2_nullOrtho 1 V.1 V.2) 0 fun v hv ↦ ?_
    have c0 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 4 2 // (1 : Fin 4) ∉ V.1 } ↦ example2A F V.1) 0 hv
      ⟨exPairGroupSubset 0 2, by decide⟩
    have c1 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 4 2 // (1 : Fin 4) ∉ V.1 } ↦ example2A F V.1) 0 hv
      ⟨exPairGroupSubset 0 3, by decide⟩
    have h0 : v 0 = 0 := by simpa [Fin.sum_univ_two] using c0
    have h1 : v 1 = 0 := by simpa [Fin.sum_univ_two] using c1
    exact ext_fin2 h0 h1
  · have hs : example2S F 2 ≠ 0 := fun h ↦ by simpa using congr_fun h 1
    refine rank_eq_pred_of_null_and_succAbove _ hs
      (fun V ↦ example2_nullOrtho 2 V.1 V.2) 1 fun v hv ↦ ?_
    have c0 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 4 2 // (2 : Fin 4) ∉ V.1 } ↦ example2A F V.1) 1 hv
      ⟨exPairGroupSubset 0 1, by decide⟩
    have c1 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 4 2 // (2 : Fin 4) ∉ V.1 } ↦ example2A F V.1) 1 hv
      ⟨exPairGroupSubset 0 3, by decide⟩
    have h0 : v 0 = 0 := by simpa [Fin.sum_univ_two, Fin.succAbove] using c0
    have h1 : v 1 = 0 := by simpa [Fin.sum_univ_two, Fin.succAbove] using c1
    exact ext_fin2 h0 h1
  · have hs : example2S F 3 ≠ 0 := fun h ↦ by simpa using congr_fun h 2
    refine rank_eq_pred_of_null_and_succAbove _ hs
      (fun V ↦ example2_nullOrtho 3 V.1 V.2) 2 fun v hv ↦ ?_
    have c0 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 4 2 // (3 : Fin 4) ∉ V.1 } ↦ example2A F V.1) 2 hv
      ⟨exPairGroupSubset 0 1, by decide⟩
    have c1 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 4 2 // (3 : Fin 4) ∉ V.1 } ↦ example2A F V.1) 2 hv
      ⟨exPairGroupSubset 0 2, by decide⟩
    have h0 : v 0 = 0 := by simpa [Fin.sum_univ_two, Fin.succAbove] using c0
    have h1 : v 1 = 0 := by simpa [Fin.sum_univ_two, Fin.succAbove] using c1
    exact ext_fin2 h0 h1

/-- Characteristic-free second-round decodability rank condition (`rank = 3`) for `(4, 3, 2)`. -/
theorem example2_decodableRank {F : Type u} [Field F] (A : Finset (Fin 4)) (hA : A.card = 3) :
    (Matrix.of fun (k : ↥A) (j : Fin 3) ↦ example2S F k.1 j).rank = 3 := by
  have hcard : Fintype.card ↥A = 3 := by rw [Fintype.card_coe, hA]
  refine rank_eq_of_vecMul_eq_zero _ hcard fun v hv ↦ ?_
  let w : Fin 4 → F := fun k ↦ if hk : k ∈ A then v ⟨k, hk⟩ else 0
  have hj0 : w 0 + w 1 = 0 := by
    simpa [Fin.sum_univ_four] using vecMul_subset_sum_eq_zero (example2S F) A hv 0
  have hj1 : w 0 + w 2 = 0 := by
    simpa [Fin.sum_univ_four] using vecMul_subset_sum_eq_zero (example2S F) A hv 1
  have hj2 : w 0 + w 3 = 0 := by
    simpa [Fin.sum_univ_four] using vecMul_subset_sum_eq_zero (example2S F) A hv 2
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := A) (t := Finset.univ) (by simp [hA])
  have hw0 : w 0 = 0 := by
    fin_cases k₀
    · simp at hk₀; simp [w, hk₀]
    · have ha : w 1 = 0 := by simp at hk₀; simp [w, hk₀]
      linear_combination hj0 - ha
    · have ha : w 2 = 0 := by simp at hk₀; simp [w, hk₀]
      linear_combination hj1 - ha
    · have ha : w 3 = 0 := by simp at hk₀; simp [w, hk₀]
      linear_combination hj2 - ha
  have hw1 : w 1 = 0 := by linear_combination hj0 - hw0
  have hw2 : w 2 = 0 := by linear_combination hj1 - hw0
  have hw3 : w 3 = 0 := by linear_combination hj2 - hw0
  ext ⟨k, hk⟩
  have hwk : w k = v ⟨k, hk⟩ := dite_eq_left hk
  rw [← hwk]; fin_cases k <;> simp [hw0, hw1, hw2, hw3]

/-- Concrete `(4, 3, 2)` two-round linear secure aggregation scheme with blocklength `3 * m`
(`d = 1`, zero padding) over any finite field `F`. -/
def example2Scheme (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] (m : ℕ) :
    GroupSecAggScheme.{u, u, u, u} F 4 3 2 (m * 3 * 1) :=
  linearSecAggScheme F m 0 0 (finOneLinearEquiv F) Finset.univ (example2A F) (example2S F)

/-- Definitional unfolding of `example2Scheme`. -/
theorem example2Scheme_def (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] (m : ℕ) :
    example2Scheme F m =
      linearSecAggScheme F m 0 0 (finOneLinearEquiv F) Finset.univ (example2A F)
        (example2S F) := by
  rfl

/-- Full feasibility of `example2Scheme F m` over every finite field `F`. -/
theorem example2Scheme_isFeasible (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (m : ℕ) :
    IsFeasible (example2Scheme F m) := by
  rw [example2Scheme_def]
  exact linearSecAggScheme_isFeasible F (K := 4) (U := 3) (d := 1) m 0 0
    (finOneLinearEquiv F) Finset.univ (example2A F) (example2S F)
    (fun V hV ↦ absurd (Finset.mem_univ V) hV)
    example2_fullRank example2_nullOrtho example2_decodableRank

/-- Exact optimal communication rates `(R₁, R₂) = (1, 1 / 3)` of `example2Scheme F m` for
`1 ≤ m`. -/
theorem example2Scheme_rates (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    {m : ℕ} (hm : 1 ≤ m) :
    round1Rate F (example2Scheme F m) = 1 ∧ round2Rate F (example2Scheme F m) = 1 / 3 :=
  ⟨by simpa [example2Scheme_def] using linearSecAggScheme_round1Rate F m 0 0
        (finOneLinearEquiv F) Finset.univ (example2A F) (example2S F)
        (by decide) (by decide) hm (by decide),
   by simpa [example2Scheme_def] using linearSecAggScheme_round2Rate F m 0 0
        (finOneLinearEquiv F) Finset.univ (example2A F) (example2S F)
        (by decide) (by decide) hm (by decide)⟩

/-- Exact nontrivial groupwise key count `6 = neededKeyCount 4 3` of `example2Scheme F m` for
`1 ≤ m`. -/
theorem example2Scheme_activeKeyCard (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    {m : ℕ} (hm : 1 ≤ m) :
    activeKeyCard (example2Scheme F m) = 6 ∧ neededKeyCount 4 3 = 6 := by
  refine ⟨?_, by decide⟩
  rw [activeKeyCard_def, example2Scheme_def,
    linearSecAggScheme_activeKeyCard_eq F m 0 0 (finOneLinearEquiv F) Finset.univ
      (example2A F) (example2S F) hm (by decide),
    Finset.card_univ, card_groupSubset]
  decide

/-- Achievability of `(R₁, R₂) = (1, 1 / 3)` for `(K, U, S) = (4, 3, 2)` over every finite field
`F`. -/
theorem example2_achievable (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] :
    Achievable F 4 3 2 1 (1 / 3) := by
  have hrates := example2Scheme_rates F (le_refl 1)
  exact ⟨3, by decide, example2Scheme F 1, example2Scheme_isFeasible F 1, hrates.1, hrates.2⟩

/-- Capacity-region inclusion `{R₁ ≥ 1, R₂ ≥ 1 / 3} ⊆ CapacityRegion F 4 3 2` over every finite
field `F`. -/
theorem example2_capacityRegion_superset (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] :
    { p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / 3 ≤ p.2 } ⊆ CapacityRegion F 4 3 2 := by
  simpa using capacityRegion_superset_of_linearCoding F (K := 4) (U := 3) (d := 1)
    (by decide) (by decide) (by decide) (finOneLinearEquiv F) Finset.univ
    (example2A F) (example2S F) (fun V hV ↦ absurd (Finset.mem_univ V) hV)
    example2_fullRank example2_nullOrtho example2_decodableRank

/-- Concrete unconditional inhabitation witness: `(R₁, R₂) = (1, 1 / 3)` is achievable for
`(K, U, S) = (4, 3, 2)` over `ZMod 2`. -/
theorem example2_achievable_zmod2 : Achievable (ZMod 2) 4 3 2 1 (1 / 3) :=
  example2_achievable (ZMod 2)

end Example2

end Papers.arxiv_2204_11364
