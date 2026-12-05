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

public import Papers.arxiv_2204_11364.Examples

import Papers.arxiv_2204_11364.PolyUtil
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Worked Example 3: `(K, U, S) = (6, 4, 3)` with Zero-Forcing Alignment

Complete formalization of Worked Example 3 and Table I of `arXiv:2204.11364`, instantiating
`linearSecAggScheme` with `13 = neededKeyCount 6 4` active `3`-user keys, zero-forcing alignment
identities, full-rank/null-space/decodability proofs for `(42 : F) ≠ 0`, exact rates `(1, 1/4)`,
and a concrete `ZMod 11` witness. All proofs use standard Lean axioms.

## Main declarations

- Active subsets and triple constructor:
  `exTripleGroupSubset`, `exTripleGroupSubset_def`, `coe_exTripleGroupSubset`,
  `example3ActiveV`, `example3ActiveV_def`, `card_example3ActiveV`.
- Zero-forcing vectors and properties (`(42 : F) ≠ 0` and `ZMod 11`):
  `example3A`, `example3A_def`, `example3A_of_notMem`, `example3_zeroForce_024`,
  `example3_zeroForce_025`, `example3_zeroForce_124`, `example3_zeroForce_125`,
  `example3_zeroForce_245`, `example3S`, `example3S_def`, `example3_fullRank`,
  `example3_nullOrtho`, `example3_nullRank`, `example3_decodableRank`.
- Scheme, feasibility, rates, key count, and capacity region:
  `example3Scheme`, `example3Scheme_def`, `example3Scheme_isFeasible`, `example3Scheme_rates`,
  `example3Scheme_activeKeyCard`, `example3_achievable`, `example3_capacityRegion_superset`,
  `example3_achievable_zmod11`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section IV.C (`\label{ex:case 3}` and Table I `\label{tab:ex3}`, lines 1155–1334):
    `(K, U, S) = (6, 4, 3)` linear scheme with `13` active keys, zero-forcing identities
    `\eqref{eq:ex3 a135}`–`\eqref{eq:ex3 356}`, second-round vectors `\sv_1, \dots, \sv_6`,
    rates `(1, 1/4)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2204_11364

universe u

/-! ### 1. Local Matrix Rank Helpers and Triple Constructor -/

section Helpers

/-- Three-element groupwise key subset `{i, j, k}` of `Fin K` for worked Example 3. -/
def exTripleGroupSubset {K : ℕ} (i j k : Fin K)
    (h : ({i, j, k} : Finset (Fin K)).card = 3 := by decide) : GroupSubset K 3 :=
  ⟨{i, j, k}, h⟩

/-- Definitional unfolding of `exTripleGroupSubset`. -/
theorem exTripleGroupSubset_def {K : ℕ} (i j k : Fin K)
    (h : ({i, j, k} : Finset (Fin K)).card = 3) :
    exTripleGroupSubset i j k h = ⟨{i, j, k}, h⟩ := by
  rfl

@[simp]
theorem coe_exTripleGroupSubset {K : ℕ} (i j k : Fin K)
    (h : ({i, j, k} : Finset (Fin K)).card = 3) :
    (exTripleGroupSubset i j k h).1 = {i, j, k} := by
  rfl

private lemma dot_fin4 {R : Type*} [Semiring R] (v : Fin 4 → R) (a b c d : R) :
    v ⬝ᵥ ![a, b, c, d] = v 0 * a + v 1 * b + v 2 * c + v 3 * d := by
  simp [dotProduct, Fin.sum_univ_four]

private lemma ext_fin3 {α : Type*} [Zero α] {v : Fin 3 → α} (h0 : v 0 = 0) (h1 : v 1 = 0)
    (h2 : v 2 = 0) : v = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

private lemma ext_fin4 {α : Type*} [Zero α] {v : Fin 4 → α} (h0 : v 0 = 0) (h1 : v 1 = 0)
    (h2 : v 2 = 0) (h3 : v 3 = 0) : v = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]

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

/-! ### 2. Worked Example 3: `(K, U, S) = (6, 4, 3)` with Zero-Forcing Alignment -/

section Example3

/-- The `13` active groupwise key subsets in `GroupSubset 6 3` for `(K, U, S) = (6, 4, 3)`,
comprising all `3`-subsets containing `{0, 1}` (`4` subsets) or containing user `2` (`9`
additional subsets), leaving `7` subsets inactive. -/
def example3ActiveV : Finset (GroupSubset 6 3) :=
  Finset.univ.filter fun V ↦ (0 ∈ V.1 ∧ 1 ∈ V.1) ∨ 2 ∈ V.1

/-- Definitional unfolding of `example3ActiveV`. -/
theorem example3ActiveV_def :
    example3ActiveV = Finset.univ.filter fun V ↦ (0 ∈ V.1 ∧ 1 ∈ V.1) ∨ 2 ∈ V.1 := by
  rfl

/-- `example3ActiveV` has cardinality `13`, matching `neededKeyCount 6 4 = 13`. -/
theorem card_example3ActiveV : example3ActiveV.card = 13 ∧ neededKeyCount 6 4 = 13 :=
  ⟨by decide, by decide⟩

/-- Key-coding vectors `a_V ∈ F^4` for the `(6, 4, 3)` linear scheme: unit basis vectors on
`{0, 1, c}`, linear combinations on `{c, 2, 3}` / `{2, 3, c}`, zero-forced combinations on
`{0, 2, 4}`, `{0, 2, 5}`, `{1, 2, 4}`, `{1, 2, 5}`, `{2, 4, 5}`, and `0` on the `7` remaining
triples. -/
def example3A (F : Type u) [Ring F] (V : GroupSubset 6 3) : Fin 4 → F :=
  if V.1 = {0, 1, 2} then ![1, 0, 0, 0]
  else if V.1 = {0, 1, 3} then ![0, 1, 0, 0]
  else if V.1 = {0, 1, 4} then ![0, 0, 1, 0]
  else if V.1 = {0, 1, 5} then ![0, 0, 0, 1]
  else if V.1 = {0, 2, 3} then ![1, 4, 0, 0]
  else if V.1 = {1, 2, 3} then ![1, 8, 0, 0]
  else if V.1 = {2, 3, 4} then ![1, 1, 1, 0]
  else if V.1 = {2, 3, 5} then ![1, 2, 0, 1]
  else if V.1 = {0, 2, 4} then ![3, 0, 4, 0]
  else if V.1 = {0, 2, 5} then ![1, 0, 0, 2]
  else if V.1 = {1, 2, 4} then ![7, 0, 8, 0]
  else if V.1 = {1, 2, 5} then ![3, 0, 0, 4]
  else if V.1 = {2, 4, 5} then ![1, 0, 2, -1]
  else 0

/-- Definitional unfolding of `example3A`. -/
theorem example3A_def (F : Type u) [Ring F] (V : GroupSubset 6 3) :
    example3A F V =
      if V.1 = {0, 1, 2} then ![1, 0, 0, 0]
      else if V.1 = {0, 1, 3} then ![0, 1, 0, 0]
      else if V.1 = {0, 1, 4} then ![0, 0, 1, 0]
      else if V.1 = {0, 1, 5} then ![0, 0, 0, 1]
      else if V.1 = {0, 2, 3} then ![1, 4, 0, 0]
      else if V.1 = {1, 2, 3} then ![1, 8, 0, 0]
      else if V.1 = {2, 3, 4} then ![1, 1, 1, 0]
      else if V.1 = {2, 3, 5} then ![1, 2, 0, 1]
      else if V.1 = {0, 2, 4} then ![3, 0, 4, 0]
      else if V.1 = {0, 2, 5} then ![1, 0, 0, 2]
      else if V.1 = {1, 2, 4} then ![7, 0, 8, 0]
      else if V.1 = {1, 2, 5} then ![3, 0, 0, 4]
      else if V.1 = {2, 4, 5} then ![1, 0, 2, -1]
      else 0 := by
  rfl

@[simp] private lemma example3A_012 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 0 1 2 h) = ![1, 0, 0, 0] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp
@[simp] private lemma example3A_013 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 0 1 3 h) = ![0, 1, 0, 0] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]
@[simp] private lemma example3A_014 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 0 1 4 h) = ![0, 0, 1, 0] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]
@[simp] private lemma example3A_015 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 0 1 5 h) = ![0, 0, 0, 1] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]
@[simp] private lemma example3A_023 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 0 2 3 h) = ![1, 4, 0, 0] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]
@[simp] private lemma example3A_123 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 1 2 3 h) = ![1, 8, 0, 0] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]
@[simp] private lemma example3A_234 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 2 3 4 h) = ![1, 1, 1, 0] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]
@[simp] private lemma example3A_235 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 2 3 5 h) = ![1, 2, 0, 1] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]
@[simp] private lemma example3A_024 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 0 2 4 h) = ![3, 0, 4, 0] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]
@[simp] private lemma example3A_025 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 0 2 5 h) = ![1, 0, 0, 2] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]
@[simp] private lemma example3A_124 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 1 2 4 h) = ![7, 0, 8, 0] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]
@[simp] private lemma example3A_125 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 1 2 5 h) = ![3, 0, 0, 4] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]
@[simp] private lemma example3A_245 (F : Type u) [Ring F] (h) :
    example3A F (exTripleGroupSubset 2 4 5 h) = ![1, 0, 2, -1] := by
  rw [example3A_def, coe_exTripleGroupSubset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

/-- Every inactive key subset `V ∉ example3ActiveV` is assigned `example3A F V = 0`. -/
theorem example3A_of_notMem (F : Type u) [Ring F] {V : GroupSubset 6 3}
    (hV : V ∉ example3ActiveV) :
    example3A F V = 0 := by
  rw [example3ActiveV_def, Finset.mem_filter] at hV
  have hnot : ¬((0 ∈ V.1 ∧ 1 ∈ V.1) ∨ 2 ∈ V.1) := fun h ↦ hV ⟨Finset.mem_univ V, h⟩
  have hne : ∀ S : Finset (Fin 6), (0 ∈ S ∧ 1 ∈ S) ∨ 2 ∈ S → V.1 ≠ S :=
    fun S hS hEq ↦ hnot (hEq ▸ hS)
  rw [example3A_def]
  simp only [hne {0, 1, 2} (by decide), hne {0, 1, 3} (by decide),
    hne {0, 1, 4} (by decide), hne {0, 1, 5} (by decide),
    hne {0, 2, 3} (by decide), hne {1, 2, 3} (by decide),
    hne {2, 3, 4} (by decide), hne {2, 3, 5} (by decide),
    hne {0, 2, 4} (by decide), hne {0, 2, 5} (by decide),
    hne {1, 2, 4} (by decide), hne {1, 2, 5} (by decide),
    hne {2, 4, 5} (by decide), ↓reduceIte]

/-- Zero-forcing identity `a_{0,2,4} = 4 • a_{2,3,4} - a_{0,2,3}` eliminating coordinate `1`. -/
theorem example3_zeroForce_024 (F : Type u) [Ring F] :
    example3A F (exTripleGroupSubset 0 2 4) =
      (4 : F) • example3A F (exTripleGroupSubset 2 3 4) -
        example3A F (exTripleGroupSubset 0 2 3) := by
  ext j; fin_cases j <;> simp; norm_num

/-- Zero-forcing identity `a_{0,2,5} = 2 • a_{2,3,5} - a_{0,2,3}` eliminating coordinate `1`. -/
theorem example3_zeroForce_025 (F : Type u) [Ring F] :
    example3A F (exTripleGroupSubset 0 2 5) =
      (2 : F) • example3A F (exTripleGroupSubset 2 3 5) -
        example3A F (exTripleGroupSubset 0 2 3) := by
  ext j; fin_cases j <;> simp; all_goals norm_num

/-- Zero-forcing identity `a_{1,2,4} = 8 • a_{2,3,4} - a_{1,2,3}` eliminating coordinate `1`. -/
theorem example3_zeroForce_124 (F : Type u) [Ring F] :
    example3A F (exTripleGroupSubset 1 2 4) =
      (8 : F) • example3A F (exTripleGroupSubset 2 3 4) -
        example3A F (exTripleGroupSubset 1 2 3) := by
  ext j; fin_cases j <;> simp; norm_num

/-- Zero-forcing identity `a_{1,2,5} = 4 • a_{2,3,5} - a_{1,2,3}` eliminating coordinate `1`. -/
theorem example3_zeroForce_125 (F : Type u) [Ring F] :
    example3A F (exTripleGroupSubset 1 2 5) =
      (4 : F) • example3A F (exTripleGroupSubset 2 3 5) -
        example3A F (exTripleGroupSubset 1 2 3) := by
  ext j; fin_cases j <;> simp; all_goals norm_num

/-- Zero-forcing identity `a_{2,4,5} = 2 • a_{2,3,4} - a_{2,3,5}` eliminating coordinate `1`. -/
theorem example3_zeroForce_245 (F : Type u) [Ring F] :
    example3A F (exTripleGroupSubset 2 4 5) =
      (2 : F) • example3A F (exTripleGroupSubset 2 3 4) -
        example3A F (exTripleGroupSubset 2 3 5) := by
  ext j; fin_cases j <;> simp; norm_num

/-- Second-round projection vectors `s_k ∈ F^4` for the `(6, 4, 3)` linear scheme:
`0 ↦ ![-8, 1, 7, 6]`, `1 ↦ ![-4, 1, 3, 2]`, and `2..5` as the standard basis of `F^4`. -/
def example3S (F : Type u) [Ring F] (k : Fin 6) : Fin 4 → F :=
  match k with
  | 0 => ![-8, 1, 7, 6]
  | 1 => ![-4, 1, 3, 2]
  | 2 => ![1, 0, 0, 0]
  | 3 => ![0, 1, 0, 0]
  | 4 => ![0, 0, 1, 0]
  | 5 => ![0, 0, 0, 1]

/-- Definitional unfolding of `example3S`. -/
theorem example3S_def (F : Type u) [Ring F] (k : Fin 6) :
    example3S F k =
      match k with
      | 0 => ![-8, 1, 7, 6]
      | 1 => ![-4, 1, 3, 2]
      | 2 => ![1, 0, 0, 0]
      | 3 => ![0, 1, 0, 0]
      | 4 => ![0, 0, 1, 0]
      | 5 => ![0, 0, 0, 1] := by
  rfl

@[simp] theorem example3S_zero (F : Type u) [Ring F] : example3S F 0 = ![-8, 1, 7, 6] := by rfl
@[simp] theorem example3S_one (F : Type u) [Ring F] : example3S F 1 = ![-4, 1, 3, 2] := by rfl
@[simp] theorem example3S_two (F : Type u) [Ring F] : example3S F 2 = ![1, 0, 0, 0] := by rfl
@[simp] theorem example3S_three (F : Type u) [Ring F] : example3S F 3 = ![0, 1, 0, 0] := by rfl
@[simp] theorem example3S_four (F : Type u) [Ring F] : example3S F 4 = ![0, 0, 1, 0] := by rfl
@[simp] theorem example3S_five (F : Type u) [Ring F] : example3S F 5 = ![0, 0, 0, 1] := by rfl

private lemma two_three_seven_ne_zero {F : Type u} [Field F] (h42 : (42 : F) ≠ 0) :
    (2 : F) ≠ 0 ∧ (3 : F) ≠ 0 ∧ (7 : F) ≠ 0 ∧ (4 : F) ≠ 0 ∧ (8 : F) ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := fun h ↦ h42 (by rw [show (42 : F) = 2 * 21 by norm_num, h, zero_mul])
  have h3 : (3 : F) ≠ 0 := fun h ↦ h42 (by rw [show (42 : F) = 3 * 14 by norm_num, h, zero_mul])
  have h7 : (7 : F) ≠ 0 := fun h ↦ h42 (by rw [show (42 : F) = 7 * 6 by norm_num, h, zero_mul])
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 * 4 by norm_num]; exact mul_ne_zero h2 h4
  exact ⟨h2, h3, h7, h4, h8⟩

/-- Full-rank key protection condition (`rank = 4`) for `(6, 4, 3)` when `(42 : F) ≠ 0`. -/
theorem example3_fullRank {F : Type u} [Field F] (h42 : (42 : F) ≠ 0) (k : Fin 6) :
    (Matrix.of fun (j : Fin 4) (V : UserKeySubset 6 3 k) ↦ example3A F V.1 j).rank = 4 := by
  obtain ⟨h2, _, _, h4, _⟩ := two_three_seven_ne_zero h42
  refine rank_eq_of_vecMul_eq_zero _ (Fintype.card_fin 4) fun v hv ↦ ?_
  have h01 : ∀ (hk2 : k ∈ (exTripleGroupSubset 0 1 2).1)
      (hk3 : k ∈ (exTripleGroupSubset 0 1 3).1) (hk4 : k ∈ (exTripleGroupSubset 0 1 4).1)
      (hk5 : k ∈ (exTripleGroupSubset 0 1 5).1), v = 0 := fun hk2 hk3 hk4 hk5 ↦ by
    have c0 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 0 1 2, hk2⟩
    have c1 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 0 1 3, hk3⟩
    have c2 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 0 1 4, hk4⟩
    have c3 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 0 1 5, hk5⟩
    simp only [Matrix.of_apply, example3A_012, example3A_013, example3A_014, example3A_015,
      dot_fin4, mul_zero, mul_one, add_zero, zero_add] at c0 c1 c2 c3
    exact ext_fin4 c0 c1 c2 c3
  have h23 : ∀ (hk0 : k ∈ (exTripleGroupSubset 0 2 3).1)
      (hk1 : k ∈ (exTripleGroupSubset 1 2 3).1) (hk4 : k ∈ (exTripleGroupSubset 2 3 4).1)
      (hk5 : k ∈ (exTripleGroupSubset 2 3 5).1), v = 0 := fun hk0 hk1 hk4 hk5 ↦ by
    have c0 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 0 2 3, hk0⟩
    have c1 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 1 2 3, hk1⟩
    have c2 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 2 3 4, hk4⟩
    have c3 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 2 3 5, hk5⟩
    simp only [Matrix.of_apply, example3A_023, example3A_123, example3A_234, example3A_235,
      dot_fin4, mul_zero, mul_one, add_zero] at c0 c1 c2 c3
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (by linear_combination c1 - c0 : (4 : F) * v 1 = 0)
      ).resolve_left h4
    have hv0 : v 0 = 0 := by linear_combination c0 - 4 * hv1
    exact ext_fin4 hv0 hv1 (by linear_combination c2 - hv0 - hv1)
      (by linear_combination c3 - hv0 - 2 * hv1)
  fin_cases k
  · exact h01 (by decide) (by decide) (by decide) (by decide)
  · exact h01 (by decide) (by decide) (by decide) (by decide)
  · exact h23 (by decide) (by decide) (by decide) (by decide)
  · exact h23 (by decide) (by decide) (by decide) (by decide)
  · have c0 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 0 2 4, by decide⟩
    have c1 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 1 2 4, by decide⟩
    have c2 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 2 3 4, by decide⟩
    have c3 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 2 4 5, by decide⟩
    simp only [Matrix.of_apply, example3A_024, example3A_124, example3A_234, example3A_245,
      dot_fin4, mul_zero, mul_one, add_zero] at c0 c1 c2 c3
    have hv0 : v 0 = 0 := by linear_combination c1 - 2 * c0
    have hv2 : v 2 = 0 := (mul_eq_zero.mp (by
      linear_combination c0 - 3 * hv0 : (4 : F) * v 2 = 0)).resolve_left h4
    exact ext_fin4 hv0 (by linear_combination c2 - hv0 - hv2) hv2
      (by linear_combination -c3 + hv0 + 2 * hv2)
  · have c0 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 0 2 5, by decide⟩
    have c1 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 1 2 5, by decide⟩
    have c2 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 2 3 5, by decide⟩
    have c3 := vecMul_col_eq _ hv ⟨exTripleGroupSubset 2 4 5, by decide⟩
    simp only [Matrix.of_apply, example3A_025, example3A_125, example3A_235, example3A_245,
      dot_fin4, mul_zero, mul_one, add_zero] at c0 c1 c2 c3
    have hv0 : v 0 = 0 := by linear_combination c1 - 2 * c0
    have hv3 : v 3 = 0 := (mul_eq_zero.mp (by
      linear_combination c0 - hv0 : (2 : F) * v 3 = 0)).resolve_left h2
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (by
      linear_combination c2 - hv0 - hv3 : (2 : F) * v 1 = 0)).resolve_left h2
    have hv2 : v 2 = 0 := (mul_eq_zero.mp (by
      linear_combination c3 - hv0 + hv3 : (2 : F) * v 2 = 0)).resolve_left h2
    exact ext_fin4 hv0 hv1 hv2 hv3

private lemma dot_ite_eq {F : Type u} [Ring F] {P : Prop} [Decidable P] (u a b : Fin 4 → F)
    (ha : P → u ⬝ᵥ a = 0) (hb : ¬P → u ⬝ᵥ b = 0) :
    u ⬝ᵥ (if P then a else b) = 0 := by
  split_ifs with h
  · exact ha h
  · exact hb h

private lemma dot_ex3S_of_mem {F : Type u} [Ring F] {k : Fin 6} {V S : Finset (Fin 6)}
    (hk : k ∉ V) (hVS : V = S) (v : Fin 4 → F)
    (h0 : ∀ k' : Fin 6, k' ∉ S → example3S F k' ⬝ᵥ v = 0) :
    example3S F k ⬝ᵥ v = 0 :=
  h0 k (hVS ▸ hk)

/-- Orthogonality of `example3S F k` to all groupwise keys `V` not known by user `k`. -/
theorem example3_nullOrtho {F : Type u} [Ring F] (k : Fin 6) (V : GroupSubset 6 3)
    (hk : k ∉ V.1) :
    example3S F k ⬝ᵥ example3A F V = 0 := by
  rw [example3A_def]
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | simp
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | simp
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | simp
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | simp
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | simp
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | simp
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | (simp; done) | (simp; norm_num)
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | (simp; done) | (simp; norm_num)
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | (simp; done) | (simp; norm_num)
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | (simp; done) | (simp; norm_num)
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | (simp; done) | (simp; norm_num)
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | (simp; done) | (simp; norm_num)
  refine dot_ite_eq _ _ _ (fun h ↦ dot_ex3S_of_mem hk h _ fun k' hk' ↦ ?_) fun _ ↦ ?_
  · fin_cases k' <;> first | exact absurd (by decide) hk' | (simp; done) | (simp; norm_num)
  simp

/-- Null-space rank condition (`rank = 3`) for `(6, 4, 3)` when `(42 : F) ≠ 0`. -/
theorem example3_nullRank {F : Type u} [Field F] (h42 : (42 : F) ≠ 0) (k : Fin 6) :
    (Matrix.of fun (j : Fin 4) (V : { V : GroupSubset 6 3 // k ∉ V.1 }) ↦
      example3A F V.1 j).rank = 3 := by
  obtain ⟨_, _, _, h4, h8⟩ := two_three_seven_ne_zero h42
  fin_cases k
  · have hs : example3S F 0 ≠ 0 := fun h ↦ by simpa using congr_fun h 1
    refine rank_eq_pred_of_null_and_succAbove _ hs
      (fun V ↦ example3_nullOrtho 0 V.1 V.2) 0 fun v hv ↦ ?_
    have c0 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (0 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 0 hv
      ⟨exTripleGroupSubset 1 2 3, by decide⟩
    have c1 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (0 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 0 hv
      ⟨exTripleGroupSubset 2 3 4, by decide⟩
    have c2 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (0 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 0 hv
      ⟨exTripleGroupSubset 2 3 5, by decide⟩
    have hv0 : v 0 = 0 :=
      (by simpa [Fin.sum_univ_three] using c0 : v 0 = 0 ∨ (8 : F) = 0).resolve_right h8
    have hv1 : v 1 = 0 := by simpa [Fin.sum_univ_three, hv0] using c1
    have hv2 : v 2 = 0 := by simpa [Fin.sum_univ_three, hv0] using c2
    exact ext_fin3 hv0 hv1 hv2
  · have hs : example3S F 1 ≠ 0 := fun h ↦ by simpa using congr_fun h 1
    refine rank_eq_pred_of_null_and_succAbove _ hs
      (fun V ↦ example3_nullOrtho 1 V.1 V.2) 0 fun v hv ↦ ?_
    have c0 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (1 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 0 hv
      ⟨exTripleGroupSubset 0 2 3, by decide⟩
    have c1 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (1 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 0 hv
      ⟨exTripleGroupSubset 2 3 4, by decide⟩
    have c2 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (1 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 0 hv
      ⟨exTripleGroupSubset 2 3 5, by decide⟩
    have hv0 : v 0 = 0 :=
      (by simpa [Fin.sum_univ_three] using c0 : v 0 = 0 ∨ (4 : F) = 0).resolve_right h4
    have hv1 : v 1 = 0 := by simpa [Fin.sum_univ_three, hv0] using c1
    have hv2 : v 2 = 0 := by simpa [Fin.sum_univ_three, hv0] using c2
    exact ext_fin3 hv0 hv1 hv2
  · have hs : example3S F 2 ≠ 0 := fun h ↦ by simpa using congr_fun h 0
    refine rank_eq_pred_of_null_and_succAbove _ hs
      (fun V ↦ example3_nullOrtho 2 V.1 V.2) 0 fun v hv ↦ ?_
    have c0 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (2 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 0 hv
      ⟨exTripleGroupSubset 0 1 3, by decide⟩
    have c1 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (2 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 0 hv
      ⟨exTripleGroupSubset 0 1 4, by decide⟩
    have c2 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (2 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 0 hv
      ⟨exTripleGroupSubset 0 1 5, by decide⟩
    have hv0 : v 0 = 0 := by simpa [Fin.sum_univ_three] using c0
    have hv1 : v 1 = 0 := by simpa [Fin.sum_univ_three] using c1
    have hv2 : v 2 = 0 := by simpa [Fin.sum_univ_three] using c2
    exact ext_fin3 hv0 hv1 hv2
  · have hs : example3S F 3 ≠ 0 := fun h ↦ by simpa using congr_fun h 1
    refine rank_eq_pred_of_null_and_succAbove _ hs
      (fun V ↦ example3_nullOrtho 3 V.1 V.2) 1 fun v hv ↦ ?_
    have c0 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (3 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 1 hv
      ⟨exTripleGroupSubset 0 1 2, by decide⟩
    have c1 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (3 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 1 hv
      ⟨exTripleGroupSubset 0 1 4, by decide⟩
    have c2 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (3 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 1 hv
      ⟨exTripleGroupSubset 0 1 5, by decide⟩
    have hv0 : v 0 = 0 := by simpa [Fin.sum_univ_three, Fin.succAbove] using c0
    have hv1 : v 1 = 0 := by simpa [Fin.sum_univ_three, Fin.succAbove] using c1
    have hv2 : v 2 = 0 := by simpa [Fin.sum_univ_three, Fin.succAbove] using c2
    exact ext_fin3 hv0 hv1 hv2
  · have hs : example3S F 4 ≠ 0 := fun h ↦ by simpa using congr_fun h 2
    refine rank_eq_pred_of_null_and_succAbove _ hs
      (fun V ↦ example3_nullOrtho 4 V.1 V.2) 2 fun v hv ↦ ?_
    have c0 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (4 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 2 hv
      ⟨exTripleGroupSubset 0 1 2, by decide⟩
    have c1 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (4 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 2 hv
      ⟨exTripleGroupSubset 0 1 3, by decide⟩
    have c2 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (4 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 2 hv
      ⟨exTripleGroupSubset 0 1 5, by decide⟩
    have hv0 : v 0 = 0 := by simpa [Fin.sum_univ_three, Fin.succAbove] using c0
    have hv1 : v 1 = 0 := by simpa [Fin.sum_univ_three, Fin.succAbove] using c1
    have hv2 : v 2 = 0 := by simpa [Fin.sum_univ_three, Fin.succAbove] using c2
    exact ext_fin3 hv0 hv1 hv2
  · have hs : example3S F 5 ≠ 0 := fun h ↦ by simpa using congr_fun h 3
    refine rank_eq_pred_of_null_and_succAbove _ hs
      (fun V ↦ example3_nullOrtho 5 V.1 V.2) 3 fun v hv ↦ ?_
    have c0 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (5 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 3 hv
      ⟨exTripleGroupSubset 0 1 2, by decide⟩
    have c1 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (5 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 3 hv
      ⟨exTripleGroupSubset 0 1 3, by decide⟩
    have c2 := submatrix_succAbove_col
      (fun V : { V : GroupSubset 6 3 // (5 : Fin 6) ∉ V.1 } ↦ example3A F V.1) 3 hv
      ⟨exTripleGroupSubset 0 1 4, by decide⟩
    have hv0 : v 0 = 0 := by simpa [Fin.sum_univ_three, Fin.succAbove] using c0
    have hv1 : v 1 = 0 := by simpa [Fin.sum_univ_three, Fin.succAbove] using c1
    have hv2 : v 2 = 0 := by simpa [Fin.sum_univ_three, Fin.succAbove] using c2
    exact ext_fin3 hv0 hv1 hv2

/-- Second-round decodability rank condition (`rank = 4`) across all `15` four-element surviving
subsets `A ⊆ Fin 6` when `(42 : F) ≠ 0`. -/
theorem example3_decodableRank {F : Type u} [Field F] (h42 : (42 : F) ≠ 0)
    (A : Finset (Fin 6)) (hA : A.card = 4) :
    (Matrix.of fun (k : ↥A) (j : Fin 4) ↦ example3S F k.1 j).rank = 4 := by
  obtain ⟨h2, h3, h7, h4, h8⟩ := two_three_seven_ne_zero h42
  have h6 : (6 : F) ≠ 0 := by rw [show (6 : F) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have hcard : Fintype.card ↥A = 4 := by rw [Fintype.card_coe, hA]
  refine rank_eq_of_vecMul_eq_zero _ hcard fun v hv ↦ ?_
  let w : Fin 6 → F := fun k ↦ if hk : k ∈ A then v ⟨k, hk⟩ else 0
  have hj0 : -(w 0 * 8) + -(w 1 * 4) + w 2 = 0 := by
    have h := vecMul_subset_sum_eq_zero (example3S F) A hv 0
    change (∑ k : Fin 6, w k * example3S F k 0) = 0 at h
    simp only [Fin.sum_univ_six, Fin.isValue, example3S_zero, example3S_one, example3S_two,
      example3S_three, example3S_four, example3S_five, Matrix.cons_val_zero, mul_neg, mul_one,
      mul_zero, add_zero] at h
    exact h
  have hj1 : w 0 + w 1 + w 3 = 0 := by
    have h := vecMul_subset_sum_eq_zero (example3S F) A hv 1
    change (∑ k : Fin 6, w k * example3S F k 1) = 0 at h
    simp only [Fin.sum_univ_six, Fin.isValue, example3S_zero, example3S_one, example3S_two,
      example3S_three, example3S_four, example3S_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero] at h
    exact h
  have hj2 : w 0 * 7 + w 1 * 3 + w 4 = 0 := by
    have h := vecMul_subset_sum_eq_zero (example3S F) A hv 2
    change (∑ k : Fin 6, w k * example3S F k 2) = 0 at h
    simp only [Fin.sum_univ_six, Fin.isValue, example3S_zero, example3S_one, example3S_two,
      example3S_three, example3S_four, example3S_five, Matrix.cons_val, mul_one, mul_zero,
      add_zero] at h
    exact h
  have hj3 : w 0 * 6 + w 1 * 2 + w 5 = 0 := by
    have h := vecMul_subset_sum_eq_zero (example3S F) A hv 3
    change (∑ k : Fin 6, w k * example3S F k 3) = 0 at h
    simp only [Fin.sum_univ_six, Fin.isValue, example3S_zero, example3S_one, example3S_two,
      example3S_three, example3S_four, example3S_five, Matrix.cons_val, mul_one, mul_zero,
      add_zero] at h
    exact h
  have hcomp : 1 < (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      hA]; decide
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcomp
  have hni : i ∉ A := (Finset.mem_sdiff.mp hi).2
  have hnj : j ∉ A := (Finset.mem_sdiff.mp hj).2
  have hpair : ∀ a b : Fin 6, a < b → a ∉ A → b ∉ A → w 0 = 0 ∧ w 1 = 0 := by
    intro a b hab hna hnb
    fin_cases a <;> fin_cases b
    all_goals try exact absurd hab (by decide)
    · exact ⟨by simp at hna; simp [w, hna], by simp at hnb; simp [w, hnb]⟩
    · have ha : w 0 = 0 := by simp at hna; simp [w, hna]
      have hb : w 2 = 0 := by simp at hnb; simp [w, hnb]
      exact ⟨ha, (mul_eq_zero.mp (by linear_combination -hj0 - 8 * ha + hb : (4 : F) * w 1 = 0)
        ).resolve_left h4⟩
    · have ha : w 0 = 0 := by simp at hna; simp [w, hna]
      have hb : w 3 = 0 := by simp at hnb; simp [w, hnb]
      exact ⟨ha, by linear_combination hj1 - ha - hb⟩
    · have ha : w 0 = 0 := by simp at hna; simp [w, hna]
      have hb : w 4 = 0 := by simp at hnb; simp [w, hnb]
      exact ⟨ha, (mul_eq_zero.mp (by linear_combination hj2 - 7 * ha - hb : (3 : F) * w 1 = 0)
        ).resolve_left h3⟩
    · have ha : w 0 = 0 := by simp at hna; simp [w, hna]
      have hb : w 5 = 0 := by simp at hnb; simp [w, hnb]
      exact ⟨ha, (mul_eq_zero.mp (by linear_combination hj3 - 6 * ha - hb : (2 : F) * w 1 = 0)
        ).resolve_left h2⟩
    · have ha : w 1 = 0 := by simp at hna; simp [w, hna]
      have hb : w 2 = 0 := by simp at hnb; simp [w, hnb]
      exact ⟨(mul_eq_zero.mp (by linear_combination -hj0 - 4 * ha + hb : (8 : F) * w 0 = 0)
        ).resolve_left h8, ha⟩
    · have ha : w 1 = 0 := by simp at hna; simp [w, hna]
      have hb : w 3 = 0 := by simp at hnb; simp [w, hnb]
      exact ⟨by linear_combination hj1 - ha - hb, ha⟩
    · have ha : w 1 = 0 := by simp at hna; simp [w, hna]
      have hb : w 4 = 0 := by simp at hnb; simp [w, hnb]
      exact ⟨(mul_eq_zero.mp (by linear_combination hj2 - 3 * ha - hb : (7 : F) * w 0 = 0)
        ).resolve_left h7, ha⟩
    · have ha : w 1 = 0 := by simp at hna; simp [w, hna]
      have hb : w 5 = 0 := by simp at hnb; simp [w, hnb]
      exact ⟨(mul_eq_zero.mp (by linear_combination hj3 - 2 * ha - hb : (6 : F) * w 0 = 0)
        ).resolve_left h6, ha⟩
    · have ha : w 2 = 0 := by simp at hna; simp [w, hna]
      have hb : w 3 = 0 := by simp at hnb; simp [w, hnb]
      have hw0 : w 0 = 0 := (mul_eq_zero.mp (by
        linear_combination -hj0 - 4 * hj1 + ha + 4 * hb : (4 : F) * w 0 = 0)).resolve_left h4
      exact ⟨hw0, by linear_combination hj1 - hw0 - hb⟩
    · have ha : w 2 = 0 := by simp at hna; simp [w, hna]
      have hb : w 4 = 0 := by simp at hnb; simp [w, hnb]
      have hw0 : w 0 = 0 := (mul_eq_zero.mp (by
        linear_combination 3 * hj0 + 4 * hj2 - 3 * ha - 4 * hb : (4 : F) * w 0 = 0)
        ).resolve_left h4
      exact ⟨hw0, (mul_eq_zero.mp (by linear_combination -hj0 - 8 * hw0 + ha : (4 : F) * w 1 = 0)
        ).resolve_left h4⟩
    · have ha : w 2 = 0 := by simp at hna; simp [w, hna]
      have hb : w 5 = 0 := by simp at hnb; simp [w, hnb]
      have hw0 : w 0 = 0 := (mul_eq_zero.mp (by
        linear_combination hj0 + 2 * hj3 - ha - 2 * hb : (4 : F) * w 0 = 0)).resolve_left h4
      exact ⟨hw0, (mul_eq_zero.mp (by linear_combination hj3 - 6 * hw0 - hb : (2 : F) * w 1 = 0)
        ).resolve_left h2⟩
    · have ha : w 3 = 0 := by simp at hna; simp [w, hna]
      have hb : w 4 = 0 := by simp at hnb; simp [w, hnb]
      have hw0 : w 0 = 0 := (mul_eq_zero.mp (by
        linear_combination hj2 - 3 * hj1 + 3 * ha - hb : (4 : F) * w 0 = 0)).resolve_left h4
      exact ⟨hw0, by linear_combination hj1 - hw0 - ha⟩
    · have ha : w 3 = 0 := by simp at hna; simp [w, hna]
      have hb : w 5 = 0 := by simp at hnb; simp [w, hnb]
      have hw0 : w 0 = 0 := (mul_eq_zero.mp (by
        linear_combination hj3 - 2 * hj1 + 2 * ha - hb : (4 : F) * w 0 = 0)).resolve_left h4
      exact ⟨hw0, by linear_combination hj1 - hw0 - ha⟩
    · have ha : w 4 = 0 := by simp at hna; simp [w, hna]
      have hb : w 5 = 0 := by simp at hnb; simp [w, hnb]
      have hw0 : w 0 = 0 := (mul_eq_zero.mp (by
        linear_combination 3 * hj3 - 2 * hj2 + 2 * ha - 3 * hb : (4 : F) * w 0 = 0)
        ).resolve_left h4
      exact ⟨hw0, (mul_eq_zero.mp (by linear_combination hj3 - 6 * hw0 - hb : (2 : F) * w 1 = 0)
        ).resolve_left h2⟩
  obtain ⟨hw0, hw1⟩ : w 0 = 0 ∧ w 1 = 0 := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hpair i j hlt hni hnj
    · exact absurd rfl hij
    · exact hpair j i hgt hnj hni
  have hw2 : w 2 = 0 := by linear_combination hj0 + 8 * hw0 + 4 * hw1
  have hw3 : w 3 = 0 := by linear_combination hj1 - hw0 - hw1
  have hw4 : w 4 = 0 := by linear_combination hj2 - 7 * hw0 - 3 * hw1
  have hw5 : w 5 = 0 := by linear_combination hj3 - 6 * hw0 - 2 * hw1
  ext ⟨k, hk⟩
  have hwk : w k = v ⟨k, hk⟩ := dite_eq_left hk
  rw [← hwk]; fin_cases k <;> simp [hw0, hw1, hw2, hw3, hw4, hw5]

/-- Concrete `(6, 4, 3)` two-round linear secure aggregation scheme with `13` active groupwise
keys and blocklength `4 * m` (`d = 1`, zero padding). -/
def example3Scheme (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] (m : ℕ) :
    GroupSecAggScheme.{u, u, u, u} F 6 4 3 (m * 4 * 1) :=
  linearSecAggScheme F m 0 0 (finOneLinearEquiv F) example3ActiveV (example3A F) (example3S F)

/-- Definitional unfolding of `example3Scheme`. -/
theorem example3Scheme_def (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] (m : ℕ) :
    example3Scheme F m =
      linearSecAggScheme F m 0 0 (finOneLinearEquiv F) example3ActiveV (example3A F)
        (example3S F) := by
  rfl

/-- Full feasibility of `example3Scheme F m` over any finite field `F` with `(42 : F) ≠ 0`. -/
theorem example3Scheme_isFeasible (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (h42 : (42 : F) ≠ 0) (m : ℕ) :
    IsFeasible (example3Scheme F m) := by
  rw [example3Scheme_def]
  exact linearSecAggScheme_isFeasible F (K := 6) (U := 4) (d := 1) m 0 0
    (finOneLinearEquiv F) example3ActiveV (example3A F) (example3S F)
    (fun _ hV ↦ example3A_of_notMem F hV)
    (example3_fullRank h42) example3_nullOrtho (example3_decodableRank h42)

/-- Exact optimal communication rates `(R₁, R₂) = (1, 1 / 4)` of `example3Scheme F m` for
`1 ≤ m`. -/
theorem example3Scheme_rates (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    {m : ℕ} (hm : 1 ≤ m) :
    round1Rate F (example3Scheme F m) = 1 ∧ round2Rate F (example3Scheme F m) = 1 / 4 :=
  ⟨by simpa [example3Scheme_def] using linearSecAggScheme_round1Rate F m 0 0
        (finOneLinearEquiv F) example3ActiveV (example3A F) (example3S F)
        (by decide) (by decide) hm (by decide),
   by simpa [example3Scheme_def] using linearSecAggScheme_round2Rate F m 0 0
        (finOneLinearEquiv F) example3ActiveV (example3A F) (example3S F)
        (by decide) (by decide) hm (by decide)⟩

/-- Exact nontrivial groupwise key count `13 = neededKeyCount 6 4` of `example3Scheme F m` for
`1 ≤ m`. -/
theorem example3Scheme_activeKeyCard (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    {m : ℕ} (hm : 1 ≤ m) :
    activeKeyCard (example3Scheme F m) = 13 ∧ neededKeyCount 6 4 = 13 := by
  refine ⟨?_, card_example3ActiveV.2⟩
  rw [activeKeyCard_def, example3Scheme_def,
    linearSecAggScheme_activeKeyCard_eq F m 0 0 (finOneLinearEquiv F) example3ActiveV
      (example3A F) (example3S F) hm (by decide),
    card_example3ActiveV.1]

/-- Achievability of `(R₁, R₂) = (1, 1 / 4)` for `(K, U, S) = (6, 4, 3)` over any finite field
`F` with `(42 : F) ≠ 0`. -/
theorem example3_achievable (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (h42 : (42 : F) ≠ 0) :
    Achievable F 6 4 3 1 (1 / 4) := by
  have hrates := example3Scheme_rates F (le_refl 1)
  exact ⟨4, by decide, example3Scheme F 1, example3Scheme_isFeasible F h42 1, hrates.1, hrates.2⟩

/-- Capacity-region inclusion `{R₁ ≥ 1, R₂ ≥ 1 / 4} ⊆ CapacityRegion F 6 4 3` when
`(42 : F) ≠ 0`. -/
theorem example3_capacityRegion_superset (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (h42 : (42 : F) ≠ 0) :
    { p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / 4 ≤ p.2 } ⊆ CapacityRegion F 6 4 3 := by
  simpa using capacityRegion_superset_of_linearCoding F (K := 6) (U := 4) (d := 1)
    (by decide) (by decide) (by decide) (finOneLinearEquiv F) example3ActiveV
    (example3A F) (example3S F) (fun _ hV ↦ example3A_of_notMem F hV)
    (example3_fullRank h42) example3_nullOrtho (example3_decodableRank h42)

/-- Concrete unconditional inhabitation witness: `(R₁, R₂) = (1, 1 / 4)` is achievable for
`(K, U, S) = (6, 4, 3)` over the prime field `ZMod 11`. -/
theorem example3_achievable_zmod11 :
    @Achievable (ZMod 11) (@ZMod.instField 11 ⟨by decide⟩) inferInstance inferInstance
      6 4 3 1 (1 / 4) :=
  @example3_achievable (ZMod 11) (@ZMod.instField 11 ⟨by decide⟩) inferInstance inferInstance
    inferInstance (by decide)

end Example3

end Papers.arxiv_2204_11364
