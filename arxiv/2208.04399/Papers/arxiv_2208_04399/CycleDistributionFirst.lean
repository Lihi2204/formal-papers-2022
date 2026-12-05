module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Michael Tait, Vu
   Thi Huong Thu, "Geometric structures in pseudo-random graphs", arXiv:2208.04399,
   https://arxiv.org/abs/2208.04399, DOI: https://doi.org/10.4153/s0008414x24000245. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2208_04399.PathCycleCounting
public import Papers.arxiv_2208_04399.TensorCounting

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum.Prime

/-!
# Distribution of Cycles via the First Counting Lemma

This module formalizes the cycle-distribution theorem for
`(n, d, λ)`-graphs under standard Lean axioms, following the tensor-product counting proof in
Section 3.4. We define the subset-supported pinned-walk function `pinnedWalkFunc` on `V × V`,
establish its `L¹`, `L²`, marginal `L²`, and `tensorEdgeBilin` identities, derive the odd and even
closed-walk tensor recurrences from `IsNdlGraph.abs_tensorEdgeBilin_sub_le`, prove uniform
quantitative and asymptotic (`Filter.Tendsto` and `=o[l]`) closed-walk discrepancy bounds for all
`m ≥ 3`, and instantiate the asymptotic theorem on proper subsets of Paley graphs over
`GaloisField 5 (i + 2)`.

## Main declarations

* `Papers.arxiv_2208_04399.pinnedWalkFunc` (`pinnedWalkFunc_def`, `pinnedWalkFunc_apply`,
  `pinnedWalkFunc_nonneg`, `tensorEdgeBilin_pinnedWalkFunc_even`,
  `tensorEdgeBilin_pinnedWalkFunc_odd`, `univL1Norm_pinnedWalkFunc`, `univL2Norm_pinnedWalkFunc`,
  `univL2Norm_rowSum_pinnedWalkFunc`, `univL2Norm_colSum_pinnedWalkFunc`): subset-supported
  pinned-walk function on `V × V` and norm/bilinear bridges.
* `Papers.arxiv_2208_04399.IsNdlGraph.abs_closedWalkCount_odd_sub_mul_walkCount_le`,
  `IsNdlGraph.abs_closedWalkCount_even_sub_sq_walkCount_le`: odd and even closed-walk tensor
  recurrences.
* `Papers.arxiv_2208_04399.exists_const_abs_closedWalkCount_sub_le`,
  `closedWalkCount_sub_isBigO`, `closedWalkCount_sub_isBigO_of_isLittleO`,
  `closedWalkCount_sub_isBigO_of_isLittleO_of_four_le`: quantitative and asymptotic
  cycle-distribution bounds.
* `Papers.arxiv_2208_04399.paleyGraph_galoisField_five_closedWalkCount_witness`: intended-domain
  asymptotic witness on proper subsets of `paleyGraph (GaloisField 5 (i + 2))`.

## Source correspondence

* `main.tex` (`arXiv:2208.04399`):
  * Section 1.2,  (lines 132–181): `exists_const_abs_closedWalkCount_sub_le`,
    `closedWalkCount_sub_isBigO`, `closedWalkCount_sub_isBigO_of_isLittleO`,
    `closedWalkCount_sub_isBigO_of_isLittleO_of_four_le`,
    `paleyGraph_galoisField_five_closedWalkCount_witness`.
  * Section 3.4 (lines 660–881): `pinnedWalkFunc`, `tensorEdgeBilin_pinnedWalkFunc_even`,
    `tensorEdgeBilin_pinnedWalkFunc_odd`, `univL1Norm_pinnedWalkFunc`,
    `univL2Norm_pinnedWalkFunc`, `univL2Norm_rowSum_pinnedWalkFunc`,
    `univL2Norm_colSum_pinnedWalkFunc`,
    `IsNdlGraph.abs_closedWalkCount_odd_sub_mul_walkCount_le` (line 817),
    `IsNdlGraph.abs_closedWalkCount_even_sub_sq_walkCount_le` (line 873).

## Formalization Notes

In `main.tex` (`arXiv:2208.04399`), line 873 writes
`|C_{2k}(U) - (d^2 / n^2) P_{k-1}(U)|` with a missing exponent `2` on `P_{k-1}(U)` that is
restored immediately on line 877; lines 702, 817, and 873 also inherit the `d λ / n^2` denominator
typo from  in place of `d λ / n` (see `TensorCounting.lean`), which leaves the
order of the `O(λ |U|^{m-1} d^{m-1} / n^{m-1})` error term in  unchanged.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset SimpleGraph FiniteField Asymptotics
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. Subset-Supported Pinned-Walk Function and Tensor-Bilinear Bridges -/

/-- Real-valued pinned-walk count on `V × V` supported on `U × U`, evaluating to
`pinnedWalkCount G U k p.1 p.2` when `p.1 ∈ U ∧ p.2 ∈ U` and `0` otherwise. -/
noncomputable def pinnedWalkFunc {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (k : ℕ) (p : V × V) : ℝ := by
  classical exact if p.1 ∈ U ∧ p.2 ∈ U then (pinnedWalkCount G U k p.1 p.2 : ℝ) else 0

/-- Unapplied definitional expansion of `pinnedWalkFunc` under `[DecidableEq V]`. -/
theorem pinnedWalkFunc_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (k : ℕ) : pinnedWalkFunc G U k =
      fun p : V × V ↦ if p.1 ∈ U ∧ p.2 ∈ U then (pinnedWalkCount G U k p.1 p.2 : ℝ) else 0 := by
  ext p; unfold pinnedWalkFunc; split_ifs <;> rfl

/-- Pointwise evaluation of `pinnedWalkFunc` under `[DecidableEq V]`. -/
@[simp]
theorem pinnedWalkFunc_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (k : ℕ) (p : V × V) : pinnedWalkFunc G U k p =
      if p.1 ∈ U ∧ p.2 ∈ U then (pinnedWalkCount G U k p.1 p.2 : ℝ) else 0 := by
  rw [pinnedWalkFunc_def]

/-- Pointwise nonnegativity of `pinnedWalkFunc`. -/
theorem pinnedWalkFunc_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (k : ℕ) (p : V × V) : 0 ≤ pinnedWalkFunc G U k p := by
  classical
  rw [pinnedWalkFunc_apply]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]

private lemma sum_univ_of_notMem_zero {V : Type*} [Fintype V] (U : Finset V) (f : V → ℝ)
    (hf : ∀ x ∉ U, f x = 0) : (∑ x : V, f x) = ∑ x ∈ U, f x :=
  (sum_subset (subset_univ U) fun x _ hx ↦ hf x hx).symm

private lemma tensorEdgeBilin_pinnedWalkFunc_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (a b : ℕ) :
    tensorEdgeBilin G (pinnedWalkFunc G U a) (pinnedWalkFunc G U b) =
      ∑ x ∈ U, ∑ y ∈ U, ∑ z ∈ U, ∑ w ∈ U, if G.Adj x z ∧ G.Adj y w then
        (pinnedWalkCount G U a x y : ℝ) * (pinnedWalkCount G U b z w : ℝ) else 0 := by
  classical
  rw [tensorEdgeBilin_eq_sum_adj, sum_univ_of_notMem_zero U _ fun x hx ↦ by simp [hx]]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_univ_of_notMem_zero U _ fun y hy ↦ by simp [hx, hy]]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [sum_univ_of_notMem_zero U _ fun z hz ↦ by simp [hz]]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [sum_univ_of_notMem_zero U _ fun w hw ↦ by simp [hz, hw]]
  exact sum_congr rfl fun w hw ↦ by simp [hx, hy, hz, hw]

/-- Even closed-walk identity `tensorEdgeBilin G f_{k-1} f_{k-1} = C_{2k}(U)` for `2 ≤ k`. -/
theorem tensorEdgeBilin_pinnedWalkFunc_even {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    tensorEdgeBilin G (pinnedWalkFunc G U (k - 1)) (pinnedWalkFunc G U (k - 1)) =
      (closedWalkCount G U (2 * k) : ℝ) := by
  classical
  rw [tensorEdgeBilin_pinnedWalkFunc_eq_sum, closedWalkCount_two_mul_eq_sum_two_edges G U hk]

/-- Odd closed-walk identity `tensorEdgeBilin G f_k f_{k-1} = C_{2k+1}(U)` for `1 ≤ k`. -/
theorem tensorEdgeBilin_pinnedWalkFunc_odd {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    tensorEdgeBilin G (pinnedWalkFunc G U k) (pinnedWalkFunc G U (k - 1)) =
      (closedWalkCount G U (2 * k + 1) : ℝ) := by
  classical
  rw [tensorEdgeBilin_pinnedWalkFunc_eq_sum,
    closedWalkCount_two_mul_add_one_eq_sum_two_edges G U hk]

/-- Unnormalized `L¹` norm of `pinnedWalkFunc G U k` equals `walkCount G U k`. -/
theorem univL1Norm_pinnedWalkFunc {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (k : ℕ) : univL1Norm (pinnedWalkFunc G U k) = (walkCount G U k : ℝ) := by
  classical
  rw [univL1Norm_of_nonneg (pinnedWalkFunc_nonneg G U k), Fintype.sum_prod_type,
    walkCount_eq_sum_pinnedWalkCount, Nat.cast_sum,
    sum_univ_of_notMem_zero U _ fun x hx ↦ by simp [hx]]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [Nat.cast_sum, sum_univ_of_notMem_zero U _ fun y hy ↦ by simp [hx, hy]]
  exact sum_congr rfl fun y hy ↦ by simp [hx, hy]

/-- Unnormalized `L²` norm of `pinnedWalkFunc G U k` equals `√(closedWalkCount G U (2 * k))`. -/
theorem univL2Norm_pinnedWalkFunc {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (k : ℕ) :
    univL2Norm (pinnedWalkFunc G U k) = Real.sqrt (closedWalkCount G U (2 * k) : ℝ) := by
  classical
  rw [univL2Norm_def, ← sum_sq_pinnedWalkCount G U k]; congr 1
  simp_rw [Fintype.sum_prod_type, sq_abs]
  rw [sum_univ_of_notMem_zero U _ fun x hx ↦ by simp [hx]]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_univ_of_notMem_zero U _ fun y hy ↦ by simp [hx, hy]]
  exact sum_congr rfl fun y hy ↦ by simp [hx, hy]

private lemma rowSum_pinnedWalkFunc_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (k : ℕ) (x : V) : rowSum (pinnedWalkFunc G U k) x =
      if x ∈ U then ∑ y ∈ U, (pinnedWalkCount G U k x y : ℝ) else 0 := by
  rw [rowSum_apply]
  by_cases hx : x ∈ U
  · simp only [hx, ↓reduceIte]
    rw [sum_univ_of_notMem_zero U _ fun y hy ↦ by simp [hx, hy]]
    exact sum_congr rfl fun y hy ↦ by simp [hx, hy]
  · simp [hx]

private lemma colSum_pinnedWalkFunc_eq_rowSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Finset V) (k : ℕ) : colSum (pinnedWalkFunc G U k) = rowSum (pinnedWalkFunc G U k) := by
  classical
  ext y; rw [colSum_apply, rowSum_apply]; refine sum_congr rfl fun x _ ↦ ?_
  simp only [pinnedWalkFunc_apply, pinnedWalkCount_symm G U k x y]
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx, hy]

/-- Unnormalized `L²` norm of the row marginal `rowSum (pinnedWalkFunc G U k)` equals
`√(walkCount G U (2 * k))`. -/
theorem univL2Norm_rowSum_pinnedWalkFunc {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Finset V) (k : ℕ) :
    univL2Norm (rowSum (pinnedWalkFunc G U k)) = Real.sqrt (walkCount G U (2 * k) : ℝ) := by
  classical
  rw [univL2Norm_def, ← sum_sq_sum_pinnedWalkCount G U k]; congr 1
  simp_rw [sq_abs, rowSum_pinnedWalkFunc_eq]
  rw [sum_univ_of_notMem_zero U _ fun x hx ↦ by simp [hx]]
  exact sum_congr rfl fun x hx ↦ by simp [hx]

/-- Unnormalized `L²` norm of the column marginal `colSum (pinnedWalkFunc G U k)` equals
`√(walkCount G U (2 * k))`. -/
theorem univL2Norm_colSum_pinnedWalkFunc {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Finset V) (k : ℕ) :
    univL2Norm (colSum (pinnedWalkFunc G U k)) = Real.sqrt (walkCount G U (2 * k) : ℝ) := by
  rw [colSum_pinnedWalkFunc_eq_rowSum, univL2Norm_rowSum_pinnedWalkFunc]

/-! ### 2. Closed-Walk Tensor Recurrences -/

/-- **Odd closed-walk tensor recurrence**: in an `(n, d, λ)`-graph `G`, for every subset
`U : Finset V` and `1 ≤ k`, `|C_{2k+1}(U) - (d² / n²) P_k(U) P_{k-1}(U)| ≤
λ² √(C_{2k}(U) C_{2k-2}(U)) + (2 d λ / n) √(P_{2k}(U) P_{2k-2}(U))`. -/
theorem IsNdlGraph.abs_closedWalkCount_odd_sub_mul_walkCount_le {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    |(closedWalkCount G U (2 * k + 1) : ℝ) -
        ((d : ℝ) ^ 2 / (n : ℝ) ^ 2) * (walkCount G U k : ℝ) * (walkCount G U (k - 1) : ℝ)| ≤
      lam ^ 2 * Real.sqrt ((closedWalkCount G U (2 * k) : ℝ) *
          (closedWalkCount G U (2 * k - 2) : ℝ)) +
        (2 * (d : ℝ) * lam / (n : ℝ)) *
          Real.sqrt ((walkCount G U (2 * k) : ℝ) * (walkCount G U (2 * k - 2) : ℝ)) := by
  have h := hG.abs_tensorEdgeBilin_sub_le (pinnedWalkFunc_nonneg G U k)
    (pinnedWalkFunc_nonneg G U (k - 1))
  rw [tensorEdgeBilin_pinnedWalkFunc_odd G U hk, univL1Norm_pinnedWalkFunc,
    univL1Norm_pinnedWalkFunc, univL2Norm_pinnedWalkFunc, univL2Norm_pinnedWalkFunc,
    univL2Norm_rowSum_pinnedWalkFunc, univL2Norm_rowSum_pinnedWalkFunc,
    univL2Norm_colSum_pinnedWalkFunc, univL2Norm_colSum_pinnedWalkFunc,
    show 2 * (k - 1) = 2 * k - 2 by omega] at h
  refine h.trans_eq ?_
  rw [mul_assoc (lam ^ 2), ← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

/-- **Even closed-walk tensor recurrence**: in an `(n, d, λ)`-graph `G`, for every subset
`U : Finset V` and `2 ≤ k`,
`|C_{2k}(U) - (d² / n²) P_{k-1}(U)²| ≤ λ² C_{2k-2}(U) + (2 d λ / n) P_{2k-2}(U)`. -/
theorem IsNdlGraph.abs_closedWalkCount_even_sub_sq_walkCount_le {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam)
    (U : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    |(closedWalkCount G U (2 * k) : ℝ) -
        ((d : ℝ) ^ 2 / (n : ℝ) ^ 2) * (walkCount G U (k - 1) : ℝ) ^ 2| ≤
      lam ^ 2 * (closedWalkCount G U (2 * k - 2) : ℝ) +
        (2 * (d : ℝ) * lam / (n : ℝ)) * (walkCount G U (2 * k - 2) : ℝ) := by
  have h := hG.abs_tensorEdgeBilin_sub_le (pinnedWalkFunc_nonneg G U (k - 1))
    (pinnedWalkFunc_nonneg G U (k - 1))
  rw [tensorEdgeBilin_pinnedWalkFunc_even G U hk, univL1Norm_pinnedWalkFunc,
    univL2Norm_pinnedWalkFunc, univL2Norm_rowSum_pinnedWalkFunc,
    univL2Norm_colSum_pinnedWalkFunc, show 2 * (k - 1) = 2 * k - 2 by omega,
    mul_assoc ((d : ℝ) ^ 2 / (n : ℝ) ^ 2), ← sq (walkCount G U (k - 1) : ℝ),
    mul_assoc (lam ^ 2), Real.mul_self_sqrt (Nat.cast_nonneg _),
    Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
  exact h.trans_eq (by ring)

/-! ### 3. Quantitative and Asymptotic Cycle Distribution -/

private lemma mul_pow_div_pow (a d n : ℝ) (r : ℕ) : a * d ^ r / n ^ r = a * (d / n) ^ r := by
  rw [div_pow, mul_div_assoc]

private lemma pow_two_mul (x : ℝ) (j : ℕ) : x ^ (2 * j) = (x ^ j) ^ 2 := by rw [mul_comm, pow_mul]

private lemma eta_mul_succ {lam n d u : ℝ} (hn : n ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0) (r : ℕ) :
    (lam * n / (d * u)) * (u ^ (r + 1) * (d / n) ^ (r + 1)) = lam * u ^ r * (d / n) ^ r := by
  rw [pow_succ u r, pow_succ (d / n) r]; simp only [div_eq_mul_inv, mul_inv_rev]
  calc lam * n * (u⁻¹ * d⁻¹) * (u ^ r * u * ((d * n⁻¹) ^ r * (d * n⁻¹)))
      = (lam * u ^ r * (d * n⁻¹) ^ r) * (n * n⁻¹) * (d * d⁻¹) * (u * u⁻¹) := by ring
    _ = lam * u ^ r * (d * n⁻¹) ^ r := by
      rw [mul_inv_cancel₀ hn, mul_inv_cancel₀ hd, mul_inv_cancel₀ hu]; ring

private lemma ndl_pos_bounds {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) (hd : 0 < d) {U : Finset V}
    (hU : lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ)) :
    (0 : ℝ) < (n : ℝ) ∧ (0 : ℝ) < (d : ℝ) ∧ (0 : ℝ) < (#U : ℝ) ∧
      lam * (n : ℝ) / ((d : ℝ) * (#U : ℝ)) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hU_pos : (0 : ℝ) < (#U : ℝ) := zero_lt_one.trans ((hG.one_lt_lam_mul_div hd).trans_le hU)
  exact ⟨hn_pos, hd_pos, hU_pos,
    (div_le_one (mul_pos hd_pos hU_pos)).mpr (by linarith [(div_le_iff₀ hd_pos).mp hU])⟩

private lemma walkCount_le_one_add {P M C η : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hη : η ≤ 1)
    (h : |P - M| ≤ C * η * M) : P ≤ (1 + C) * M := by
  have h1 := (le_abs_self _).trans h
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη hC) hM
  linarith

private lemma abs_mul_walk_diff_le {P₁ P₂ M₁ M₂ δ c₁ c₂ η : ℝ} (hP₂ : 0 ≤ P₂) (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hδ : 0 ≤ δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hη_nn : 0 ≤ η) (hη : η ≤ 1)
    (h₁ : |P₁ - M₁| ≤ c₁ * η * M₁) (h₂ : |P₂ - M₂| ≤ c₂ * η * M₂) :
    |δ * P₁ * P₂ - δ * M₁ * M₂| ≤ (c₁ * (1 + c₂) + c₂) * (η * (δ * M₁ * M₂)) := by
  have hP₂_le := walkCount_le_one_add hM₂ hc₂.le hη h₂
  have hinner : |(P₁ - M₁) * P₂ + M₁ * (P₂ - M₂)| ≤ (c₁ * (1 + c₂) + c₂) * η * (M₁ * M₂) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hP₂, abs_mul, abs_of_nonneg hM₁]
    exact (add_le_add (mul_le_mul h₁ hP₂_le hP₂ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ hM₁)).trans_eq (by ring)
  rw [show δ * P₁ * P₂ - δ * M₁ * M₂ = δ * ((P₁ - M₁) * P₂ + M₁ * (P₂ - M₂)) by ring,
    abs_mul, abs_of_nonneg hδ]
  exact (mul_le_mul_of_nonneg_left hinner hδ).trans_eq (by ring)

private lemma odd_sqrt_product_bound {C₁ C₂ M₁ M₂ F₁ F₂ A B D₁ D₂ lam η : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hη_nn : 0 ≤ η) (hη : η ≤ 1) (hbd₁ : C₁ ≤ D₁ * (M₁ + F₁)) (hbd₂ : C₂ ≤ D₂ * (M₂ + F₂))
    (ht₁ : lam ^ 4 * M₁ * M₂ = (A * η) ^ 2) (ht₂ : lam ^ 4 * M₁ * F₂ = A * B)
    (ht₃ : lam ^ 4 * F₁ * M₂ = A * B * η ^ 2) (ht₄ : lam ^ 4 * F₁ * F₂ = B ^ 2) :
    lam ^ 2 * Real.sqrt (C₁ * C₂) ≤ (1 + D₁ + D₂) * (A + B) := by
  have hη_sq : η ^ 2 ≤ 1 := by nlinarith
  have hexp : lam ^ 4 * ((M₁ + F₁) * (M₂ + F₂)) =
      lam ^ 4 * M₁ * M₂ + lam ^ 4 * M₁ * F₂ + lam ^ 4 * F₁ * M₂ + lam ^ 4 * F₁ * F₂ := by ring
  have hcross_nn : 0 ≤ lam ^ 4 * ((M₁ + F₁) * (M₂ + F₂)) := by
    rw [hexp, ht₁, ht₂, ht₃, ht₄]; positivity
  have hcross : lam ^ 4 * ((M₁ + F₁) * (M₂ + F₂)) ≤ (A + B) ^ 2 := by
    rw [hexp, ht₁, ht₂, ht₃, ht₄]
    have h1 : (A * η) ^ 2 ≤ A ^ 2 := by
      rw [mul_pow]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hη_sq (sq_nonneg A)
    have h3 : A * B * η ^ 2 ≤ A * B := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hη_sq (mul_nonneg hA hB)
    nlinarith
  have hsq : (lam ^ 2 * Real.sqrt (C₁ * C₂)) ^ 2 ≤ ((1 + D₁ + D₂) * (A + B)) ^ 2 := by
    calc (lam ^ 2 * Real.sqrt (C₁ * C₂)) ^ 2
        = lam ^ 4 * (C₁ * C₂) := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hC₁ hC₂)]; ring
      _ ≤ lam ^ 4 * ((D₁ * (M₁ + F₁)) * (D₂ * (M₂ + F₂))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hbd₁ hbd₂ hC₂ (le_trans hC₁ hbd₁)) (by positivity)
      _ = (D₁ * D₂) * (lam ^ 4 * ((M₁ + F₁) * (M₂ + F₂))) := by ring
      _ ≤ (1 + D₁ + D₂) ^ 2 * (A + B) ^ 2 :=
          mul_le_mul (by nlinarith) hcross hcross_nn (by positivity)
      _ = ((1 + D₁ + D₂) * (A + B)) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma odd_cycle_step_algebra (j : ℕ)
    {C_odd C2k C2k2 Pk Pk1 P2k P2k2 p lam u η ck ck1 c2k c2k2 D1 D2 : ℝ}
    (hp : 0 < p) (hu : 0 < u) (hlam : 0 ≤ lam) (hη_nn : 0 ≤ η) (hη_le : η ≤ 1)
    (hC2k : 0 ≤ C2k) (hC2k2 : 0 ≤ C2k2) (hPk1 : 0 ≤ Pk1) (hP2k : 0 ≤ P2k) (hP2k2 : 0 ≤ P2k2)
    (hck : 0 < ck) (hck1 : 0 < ck1) (hc2k : 0 < c2k) (hc2k2 : 0 < c2k2) (hD1 : 0 < D1)
    (hD2 : 0 < D2) (hη_step : ∀ r : ℕ, η * (u ^ (r + 1) * p ^ (r + 1)) = lam * u ^ r * p ^ r)
    (hrec : |C_odd - p ^ 2 * Pk * Pk1| ≤
      lam ^ 2 * Real.sqrt (C2k * C2k2) + 2 * p * lam * Real.sqrt (P2k * P2k2))
    (hbd_k : |Pk - u ^ (j + 3) * p ^ (j + 2)| ≤ ck * η * (u ^ (j + 3) * p ^ (j + 2)))
    (hbd_k1 : |Pk1 - u ^ (j + 2) * p ^ (j + 1)| ≤ ck1 * η * (u ^ (j + 2) * p ^ (j + 1)))
    (hbd_2k : |P2k - u ^ (2 * j + 5) * p ^ (2 * j + 4)| ≤
      c2k * η * (u ^ (2 * j + 5) * p ^ (2 * j + 4)))
    (hbd_2k2 : |P2k2 - u ^ (2 * j + 3) * p ^ (2 * j + 2)| ≤
      c2k2 * η * (u ^ (2 * j + 3) * p ^ (2 * j + 2)))
    (hD1_bd : C2k ≤ D1 * (u ^ (2 * j + 4) * p ^ (2 * j + 4) + lam ^ (2 * j + 2) * u ^ 2 * p))
    (hD2_bd : C2k2 ≤ D2 * (u ^ (2 * j + 2) * p ^ (2 * j + 2) + lam ^ (2 * j) * u ^ 2 * p)) :
    |C_odd - u ^ (2 * j + 5) * p ^ (2 * j + 5)| ≤
      ((ck * (1 + ck1) + ck1) + 2 * (1 + c2k + c2k2) + (1 + D1 + D2)) *
        (lam * u ^ (2 * j + 4) * p ^ (2 * j + 4) + lam ^ (2 * j + 3) * u ^ 2 * p) := by
  let A : ℝ := lam * u ^ (2 * j + 4) * p ^ (2 * j + 4)
  let B : ℝ := lam ^ (2 * j + 3) * u ^ 2 * p
  have hmain : |p ^ 2 * Pk * Pk1 - u ^ (2 * j + 5) * p ^ (2 * j + 5)| ≤
      (ck * (1 + ck1) + ck1) * A := by
    have hM_prod : p ^ 2 * (u ^ (j + 3) * p ^ (j + 2)) * (u ^ (j + 2) * p ^ (j + 1)) =
        u ^ (2 * j + 5) * p ^ (2 * j + 5) := by simp only [pow_add, pow_two_mul]; ring
    rw [← hM_prod]
    exact (abs_mul_walk_diff_le hPk1 (by positivity) (by positivity) (by positivity)
      hck hck1 hη_nn hη_le hbd_k hbd_k1).trans_eq (by rw [hM_prod, hη_step (2 * j + 4)])
  have hmarg : 2 * p * lam * Real.sqrt (P2k * P2k2) ≤ 2 * (1 + c2k + c2k2) * A := by
    have hP2k_le := walkCount_le_one_add (by positivity) hc2k.le hη_le hbd_2k
    have hP2k2_le := walkCount_le_one_add (by positivity) hc2k2.le hη_le hbd_2k2
    let S : ℝ := u ^ (2 * j + 4) * p ^ (2 * j + 3)
    have hprod_S : (u ^ (2 * j + 5) * p ^ (2 * j + 4)) * (u ^ (2 * j + 3) * p ^ (2 * j + 2)) =
        S ^ 2 := by dsimp only [S]; simp only [pow_add, pow_two_mul]; ring
    have hsq : Real.sqrt (P2k * P2k2) ^ 2 ≤ ((1 + c2k + c2k2) * S) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg hP2k hP2k2)]
      calc P2k * P2k2
          ≤ ((1 + c2k) * (u ^ (2 * j + 5) * p ^ (2 * j + 4))) *
              ((1 + c2k2) * (u ^ (2 * j + 3) * p ^ (2 * j + 2))) :=
            mul_le_mul hP2k_le hP2k2_le hP2k2 (by positivity)
        _ = ((1 + c2k) * (1 + c2k2)) * S ^ 2 := by rw [← hprod_S]; ring
        _ ≤ (1 + c2k + c2k2) ^ 2 * S ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg S)
        _ = ((1 + c2k + c2k2) * S) ^ 2 := by ring
    refine (mul_le_mul_of_nonneg_left ((abs_le_of_sq_le_sq' hsq (by positivity)).2)
      (by positivity)).trans_eq ?_
    dsimp only [S, A]; simp only [pow_add, pow_two_mul]; ring
  have hC_sqrt : lam ^ 2 * Real.sqrt (C2k * C2k2) ≤ (1 + D1 + D2) * (A + B) := by
    refine odd_sqrt_product_bound hC2k hC2k2 (by positivity) (by positivity) hD1 hD2 hη_nn hη_le
      hD1_bd hD2_bd ?_ ?_ ?_ ?_
    · have hAη : A * η = lam ^ 2 * u ^ (2 * j + 3) * p ^ (2 * j + 3) := by
        calc A * η = lam * (η * (u ^ (2 * j + 4) * p ^ (2 * j + 4))) := by dsimp only [A]; ring
          _ = lam ^ 2 * u ^ (2 * j + 3) * p ^ (2 * j + 3) := by rw [hη_step (2 * j + 3)]; ring
      rw [hAη]; simp only [pow_add, pow_two_mul]; ring
    · dsimp only [A, B]; simp only [pow_add, pow_two_mul]; ring
    · have hAη2 : A * η ^ 2 = lam ^ 3 * u ^ (2 * j + 2) * p ^ (2 * j + 2) := by
        calc A * η ^ 2
            = lam * η * (η * (u ^ (2 * j + 4) * p ^ (2 * j + 4))) := by dsimp only [A]; ring
          _ = lam ^ 2 * (η * (u ^ (2 * j + 3) * p ^ (2 * j + 3))) := by
            rw [hη_step (2 * j + 3)]; ring
          _ = lam ^ 3 * u ^ (2 * j + 2) * p ^ (2 * j + 2) := by rw [hη_step (2 * j + 2)]; ring
      rw [show A * B * η ^ 2 = (A * η ^ 2) * B by ring, hAη2]
      dsimp only [B]; simp only [pow_add, pow_two_mul]; ring
    · dsimp only [B]; simp only [pow_add, pow_two_mul]; ring
  have htri := (abs_sub_le C_odd (p ^ 2 * Pk * Pk1)
    (u ^ (2 * j + 5) * p ^ (2 * j + 5))).trans (add_le_add hrec hmain)
  have hB1 : 0 ≤ (ck * (1 + ck1) + ck1) * B := by positivity
  have hB2 : 0 ≤ 2 * (1 + c2k + c2k2) * B := by positivity
  linarith

private lemma even_cycle_step_algebra (j : ℕ) {C_even C2k2 Pk1 P2k2 p lam u η ck1 c2k2 D : ℝ}
    (hp : 0 < p) (hu : 0 < u) (hlam : 0 ≤ lam) (hη_nn : 0 ≤ η) (hη_le : η ≤ 1) (hPk1 : 0 ≤ Pk1)
    (hck1 : 0 < ck1) (hc2k2 : 0 < c2k2) (hD : 0 < D)
    (hη_step : ∀ r : ℕ, η * (u ^ (r + 1) * p ^ (r + 1)) = lam * u ^ r * p ^ r)
    (hrec : |C_even - p ^ 2 * (Pk1 * Pk1)| ≤ lam ^ 2 * C2k2 + 2 * p * lam * P2k2)
    (hbd_k1 : |Pk1 - u ^ (j + 2) * p ^ (j + 1)| ≤ ck1 * η * (u ^ (j + 2) * p ^ (j + 1)))
    (hbd_2k2 : |P2k2 - u ^ (2 * j + 3) * p ^ (2 * j + 2)| ≤
      c2k2 * η * (u ^ (2 * j + 3) * p ^ (2 * j + 2)))
    (hD_bd : C2k2 ≤ D * (u ^ (2 * j + 2) * p ^ (2 * j + 2) + lam ^ (2 * j) * u ^ 2 * p)) :
    |C_even - u ^ (2 * j + 4) * p ^ (2 * j + 4)| ≤
      (ck1 * (2 + ck1) + 2 * (1 + c2k2) + D) *
        (lam * u ^ (2 * j + 3) * p ^ (2 * j + 3) + lam ^ (2 * j + 2) * u ^ 2 * p) := by
  let E1 : ℝ := lam * u ^ (2 * j + 3) * p ^ (2 * j + 3)
  let E2 : ℝ := lam ^ (2 * j + 2) * u ^ 2 * p
  have hE1_nn : 0 ≤ E1 := by positivity
  have hmain : |p ^ 2 * (Pk1 * Pk1) - u ^ (2 * j + 4) * p ^ (2 * j + 4)| ≤
      ck1 * (2 + ck1) * E1 := by
    have hM_sq : p ^ 2 * (u ^ (j + 2) * p ^ (j + 1)) * (u ^ (j + 2) * p ^ (j + 1)) =
        u ^ (2 * j + 4) * p ^ (2 * j + 4) := by simp only [pow_add, pow_two_mul]; ring
    rw [← mul_assoc (p ^ 2), ← hM_sq]
    exact (abs_mul_walk_diff_le hPk1 (by positivity) (by positivity) (by positivity)
      hck1 hck1 hη_nn hη_le hbd_k1 hbd_k1).trans_eq
      (by rw [hM_sq, hη_step (2 * j + 3)]; dsimp only [E1]; ring)
  have hC_err : lam ^ 2 * C2k2 ≤ D * (E1 + E2) := by
    have hmul := mul_le_mul_of_nonneg_left hD_bd (sq_nonneg lam)
    have hηE1 : η * E1 = lam ^ 2 * (u ^ (2 * j + 2) * p ^ (2 * j + 2)) := by
      calc η * E1 = lam * (η * (u ^ (2 * j + 3) * p ^ (2 * j + 3))) := by dsimp only [E1]; ring
        _ = lam ^ 2 * (u ^ (2 * j + 2) * p ^ (2 * j + 2)) := by rw [hη_step (2 * j + 2)]; ring
    have ht1 : lam ^ 2 * (u ^ (2 * j + 2) * p ^ (2 * j + 2)) ≤ E1 := by
      rw [← hηE1]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hη_le hE1_nn
    have ht2 : lam ^ 2 * (lam ^ (2 * j) * u ^ 2 * p) = E2 := by
      dsimp only [E2]; simp only [pow_add]; ring
    nlinarith
  have hP_err : 2 * p * lam * P2k2 ≤ 2 * (1 + c2k2) * E1 :=
    (mul_le_mul_of_nonneg_left (walkCount_le_one_add (by positivity) hc2k2.le hη_le hbd_2k2)
      (by positivity)).trans_eq (by dsimp only [E1]; simp only [pow_add, pow_two_mul]; ring)
  have htri := (abs_sub_le C_even (p ^ 2 * (Pk1 * Pk1))
    (u ^ (2 * j + 4) * p ^ (2 * j + 4))).trans (add_le_add hrec hmain)
  have hE2_1 : 0 ≤ ck1 * (2 + ck1) * E2 := by positivity
  have hE2_2 : 0 ≤ 2 * (1 + c2k2) * E2 := by positivity
  linarith

/-- **Quantitative distribution of cycles**: for every `m ≥ 3`, there exists an absolute constant
`C > 0` (depending only on `m`) such that for every `(n, d, λ)`-graph `G` with `0 < d` on a
nonempty finite vertex type and every subset `U` with `λ n / d ≤ #U`,
`|C_m(U) - #U^m d^m / n^m| ≤ C (λ #U^{m-1} d^{m-1} / n^{m-1} + λ^{m-2} #U^2 d / n)`. -/
theorem exists_const_abs_closedWalkCount_sub_le {m : ℕ} (hm : 3 ≤ m) :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        |(closedWalkCount G U m : ℝ) - (#U : ℝ) ^ m * (d : ℝ) ^ m / (n : ℝ) ^ m| ≤
          C * (lam * (#U : ℝ) ^ (m - 1) * (d : ℝ) ^ (m - 1) / (n : ℝ) ^ (m - 1) +
            lam ^ (m - 2) * (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have heven_upper : ∀ r : ℕ, 1 ≤ r → 2 * r < m →
        ∃ D > 0, ∀ {W : Type _} [Fintype W] [Nonempty W] {H : SimpleGraph W} {n' d' : ℕ}
          {lam' : ℝ}, IsNdlGraph H n' d' lam' → 0 < d' → ∀ S : Finset W,
          lam' * (n' : ℝ) / (d' : ℝ) ≤ (#S : ℝ) → (closedWalkCount H S (2 * r) : ℝ) ≤
            D * ((#S : ℝ) ^ (2 * r) * ((d' : ℝ) / (n' : ℝ)) ^ (2 * r) +
              lam' ^ (2 * r - 2) * (#S : ℝ) ^ 2 * ((d' : ℝ) / (n' : ℝ))) := by
      intro r hr1 hrm
      rcases eq_or_lt_of_le hr1 with rfl | hr2
      · obtain ⟨c1, hc1_pos, hc1⟩ := exists_const_abs_walkCount_sub_le 1
        refine ⟨1 + c1, by positivity, fun {W} _ _ {H n' d' lam'} hH hd' S hS ↦ ?_⟩
        obtain ⟨hn'_pos, _, _, hη_le⟩ := ndl_pos_bounds hH hd' hS
        have hP1 := walkCount_le_one_add (by positivity) hc1_pos.le hη_le (hc1 hH hd' S hS)
        rw [show 2 * 1 = 2 from rfl, show 2 - 2 = 0 from rfl, pow_zero, one_mul,
          closedWalkCount_two_eq_walkCount_one]
        simp only [pow_one, mul_div_assoc] at hP1
        have hMc2_nn : 0 ≤ (#S : ℝ) ^ 2 * ((d' : ℝ) / (n' : ℝ)) ^ 2 := by positivity
        nlinarith
      · obtain ⟨K, hK_pos, hK⟩ := ih (2 * r) hrm (by omega)
        refine ⟨1 + K, by positivity, fun {W} _ _ {H n' d' lam'} hH hd' S hS ↦ ?_⟩
        obtain ⟨hn'_pos, hd'_pos, hS_pos, hη'_le⟩ := ndl_pos_bounds hH hd' hS
        have hK_bd := (le_abs_self _).trans (hK hH hd' S hS)
        rw [mul_pow_div_pow, mul_pow_div_pow, mul_div_assoc] at hK_bd
        have hMc_nn : 0 ≤ (#S : ℝ) ^ (2 * r) * ((d' : ℝ) / (n' : ℝ)) ^ (2 * r) := by positivity
        have hE1_le : lam' * (#S : ℝ) ^ (2 * r - 1) * ((d' : ℝ) / (n' : ℝ)) ^ (2 * r - 1) ≤
            (#S : ℝ) ^ (2 * r) * ((d' : ℝ) / (n' : ℝ)) ^ (2 * r) := by
          have hE1_eq : lam' * (#S : ℝ) ^ (2 * r - 1) * ((d' : ℝ) / (n' : ℝ)) ^ (2 * r - 1) =
              (lam' * (n' : ℝ) / ((d' : ℝ) * (#S : ℝ))) *
                ((#S : ℝ) ^ (2 * r) * ((d' : ℝ) / (n' : ℝ)) ^ (2 * r)) := by
            conv_rhs => rw [show 2 * r = (2 * r - 1) + 1 by omega]
            exact (eta_mul_succ hn'_pos.ne' hd'_pos.ne' hS_pos.ne' (2 * r - 1)).symm
          rw [hE1_eq]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hη'_le hMc_nn
        have hE2_nn : 0 ≤ lam' ^ (2 * r - 2) * (#S : ℝ) ^ 2 * ((d' : ℝ) / (n' : ℝ)) := by
          have := hH.lam_nonneg; positivity
        nlinarith
    rcases eq_or_lt_of_le hm with rfl | hm4
    · obtain ⟨c1, hc1_pos, hc1⟩ := exists_const_abs_walkCount_sub_le 1
      obtain ⟨c2, hc2_pos, hc2⟩ := exists_const_abs_walkCount_sub_le 2
      refine ⟨1 + c1 + c2, by positivity, fun {V} _ _ {G n d lam} hG hd U hU ↦ ?_⟩
      obtain ⟨hn_pos, hd_pos, hU_pos, hη_le⟩ := ndl_pos_bounds hG hd hU
      have hrec := hG.abs_closedWalkCount_odd_sub_walkCount_le U 1
      rw [show 2 * 1 + 1 = 3 from rfl, show 2 * 1 = 2 from rfl,
        closedWalkCount_two_eq_walkCount_one] at hrec
      have hP1 := walkCount_le_one_add (by positivity) hc1_pos.le hη_le (hc1 hG hd U hU)
      simp only [pow_one, mul_div_assoc] at hP1
      have hP2_bd := hc2 hG hd U hU; rw [mul_pow_div_pow] at hP2_bd
      rw [mul_pow_div_pow, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, pow_one,
        mul_pow_div_pow, mul_div_assoc]
      have hmain : |((d : ℝ) / (n : ℝ)) * (walkCount G U 2 : ℝ) -
          (#U : ℝ) ^ 3 * ((d : ℝ) / (n : ℝ)) ^ 3| ≤
            c2 * (lam * (#U : ℝ) ^ 2 * ((d : ℝ) / (n : ℝ)) ^ 2) := by
        rw [show (#U : ℝ) ^ 3 * ((d : ℝ) / (n : ℝ)) ^ 3 =
            ((d : ℝ) / (n : ℝ)) * ((#U : ℝ) ^ 3 * ((d : ℝ) / (n : ℝ)) ^ 2) by ring,
          ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left hP2_bd (by positivity)).trans_eq ?_
        rw [← eta_mul_succ hn_pos.ne' hd_pos.ne' hU_pos.ne' 2]; ring
      have hlam_bd : lam * (walkCount G U 1 : ℝ) ≤
          (1 + c1) * (lam * (#U : ℝ) ^ 2 * ((d : ℝ) / (n : ℝ))) :=
        (mul_le_mul_of_nonneg_left hP1 hG.lam_nonneg).trans_eq (by ring)
      have htri := (abs_sub_le (closedWalkCount G U 3 : ℝ)
        (((d : ℝ) / (n : ℝ)) * (walkCount G U 2 : ℝ))
        ((#U : ℝ) ^ 3 * ((d : ℝ) / (n : ℝ)) ^ 3)).trans (add_le_add hrec hmain)
      have h1 : 0 ≤ (1 + c1) * (lam * (#U : ℝ) ^ 2 * ((d : ℝ) / (n : ℝ)) ^ 2) := by
        have := hG.lam_nonneg; positivity
      have h2 : 0 ≤ c2 * (lam * (#U : ℝ) ^ 2 * ((d : ℝ) / (n : ℝ))) := by
        have := hG.lam_nonneg; positivity
      linarith
    · let j : ℕ := m / 2 - 2
      by_cases hodd : m % 2 = 1
      · obtain ⟨ck, hck_pos, hck⟩ := exists_const_abs_walkCount_sub_le (j + 2)
        obtain ⟨ck1, hck1_pos, hck1⟩ := exists_const_abs_walkCount_sub_le (j + 1)
        obtain ⟨c2k, hc2k_pos, hc2k⟩ := exists_const_abs_walkCount_sub_le (2 * j + 4)
        obtain ⟨c2k2, hc2k2_pos, hc2k2⟩ := exists_const_abs_walkCount_sub_le (2 * j + 2)
        obtain ⟨D1, hD1_pos, hD1⟩ := heven_upper (j + 2) (by omega) (by omega)
        obtain ⟨D2, hD2_pos, hD2⟩ := heven_upper (j + 1) (by omega) (by omega)
        refine ⟨(ck * (1 + ck1) + ck1) + 2 * (1 + c2k + c2k2) + (1 + D1 + D2), by positivity,
          fun {V} _ _ {G n d lam} hG hd U hU ↦ ?_⟩
        obtain ⟨hn_pos, hd_pos, hU_pos, hη_le⟩ := ndl_pos_bounds hG hd hU
        have hb1 := hck hG hd U hU; rw [mul_pow_div_pow] at hb1
        have hb2 := hck1 hG hd U hU; rw [mul_pow_div_pow] at hb2
        have hb3 := hc2k hG hd U hU; rw [mul_pow_div_pow] at hb3
        have hb4 := hc2k2 hG hd U hU; rw [mul_pow_div_pow] at hb4
        have hd1 := hD1 hG hd U hU
        rw [show 2 * (j + 2) = 2 * j + 4 by omega,
          show 2 * j + 4 - 2 = 2 * j + 2 by omega] at hd1
        have hd2 := hD2 hG hd U hU
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 2 * j + 2 - 2 = 2 * j by omega] at hd2
        have hrec := hG.abs_closedWalkCount_odd_sub_mul_walkCount_le U (k := j + 2) (by omega)
        rw [show 2 * (j + 2) + 1 = 2 * j + 5 by omega, show j + 2 - 1 = j + 1 by omega,
          show 2 * (j + 2) = 2 * j + 4 by omega, show 2 * j + 4 - 2 = 2 * j + 2 by omega,
          ← div_pow (d : ℝ) (n : ℝ) 2,
          show 2 * (d : ℝ) * lam / (n : ℝ) = 2 * ((d : ℝ) / (n : ℝ)) * lam by ring] at hrec
        rw [show m = 2 * j + 5 by omega, show 2 * j + 5 - 1 = 2 * j + 4 by omega,
          show 2 * j + 5 - 2 = 2 * j + 3 by omega,
          mul_pow_div_pow, mul_pow_div_pow, mul_div_assoc]
        exact odd_cycle_step_algebra j (div_pos hd_pos hn_pos) hU_pos hG.lam_nonneg
          (by have := hG.lam_nonneg; positivity) hη_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hck_pos hck1_pos hc2k_pos
          hc2k2_pos hD1_pos hD2_pos (eta_mul_succ hn_pos.ne' hd_pos.ne' hU_pos.ne')
          hrec hb1 hb2 hb3 hb4 hd1 hd2
      · obtain ⟨ck1, hck1_pos, hck1⟩ := exists_const_abs_walkCount_sub_le (j + 1)
        obtain ⟨c2k2, hc2k2_pos, hc2k2⟩ := exists_const_abs_walkCount_sub_le (2 * j + 2)
        obtain ⟨D, hD_pos, hD⟩ := heven_upper (j + 1) (by omega) (by omega)
        refine ⟨ck1 * (2 + ck1) + 2 * (1 + c2k2) + D, by positivity,
          fun {V} _ _ {G n d lam} hG hd U hU ↦ ?_⟩
        obtain ⟨hn_pos, hd_pos, hU_pos, hη_le⟩ := ndl_pos_bounds hG hd hU
        have hb1 := hck1 hG hd U hU; rw [mul_pow_div_pow] at hb1
        have hb2 := hc2k2 hG hd U hU; rw [mul_pow_div_pow] at hb2
        have hd1 := hD hG hd U hU
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 2 * j + 2 - 2 = 2 * j by omega] at hd1
        have hrec := hG.abs_closedWalkCount_even_sub_sq_walkCount_le U (k := j + 2) (by omega)
        rw [show 2 * (j + 2) = 2 * j + 4 by omega, show j + 2 - 1 = j + 1 by omega,
          show 2 * j + 4 - 2 = 2 * j + 2 by omega, ← div_pow (d : ℝ) (n : ℝ) 2,
          sq (walkCount G U (j + 1) : ℝ),
          show 2 * (d : ℝ) * lam / (n : ℝ) = 2 * ((d : ℝ) / (n : ℝ)) * lam by ring] at hrec
        rw [show m = 2 * j + 4 by omega, show 2 * j + 4 - 1 = 2 * j + 3 by omega,
          show 2 * j + 4 - 2 = 2 * j + 2 by omega,
          mul_pow_div_pow, mul_pow_div_pow, mul_div_assoc]
        exact even_cycle_step_algebra j (div_pos hd_pos hn_pos) hU_pos hG.lam_nonneg
          (by have := hG.lam_nonneg; positivity) hη_le (Nat.cast_nonneg _) hck1_pos hc2k2_pos
          hD_pos (eta_mul_succ hn_pos.ne' hd_pos.ne' hU_pos.ne') hrec hb1 hb2 hd1

/-- **Asymptotic distribution of cycles (`Filter.Tendsto` form)**: along any filter `l`, for
families of `(n_i, d_i, λ_i)`-graphs `G_i` with `0 < d_i`, eventually nonempty subsets `U_i`,
and `λ_i n_i / (d_i #U_i) → 0`, the closed-walk discrepancy of length `m ≥ 3` satisfies
`C_m(U_i) - #U_i^m d_i^m / n_i^m =
O(λ_i #U_i^{m-1} d_i^{m-1} / n_i^{m-1} + λ_i^{m-2} #U_i^2 d_i / n_i)`. -/
theorem closedWalkCount_sub_isBigO {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)]
    [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)} {n d : ι → ℕ} {lam : ι → ℝ}
    {U : ∀ i, Finset (V i)} {l : Filter ι}
    (hG : ∀ i, IsNdlGraph (G i) (n i) (d i) (lam i)) (hd : ∀ i, 0 < d i)
    (hU : ∀ᶠ i in l, (U i).Nonempty)
    (htend : Filter.Tendsto (fun i ↦ lam i * (n i : ℝ) / ((d i : ℝ) * (#(U i) : ℝ))) l (nhds 0))
    {m : ℕ} (hm : 3 ≤ m) :
    (fun i ↦ (closedWalkCount (G i) (U i) m : ℝ) -
        (#(U i) : ℝ) ^ m * (d i : ℝ) ^ m / (n i : ℝ) ^ m) =O[l]
      (fun i ↦ lam i * (#(U i) : ℝ) ^ (m - 1) * (d i : ℝ) ^ (m - 1) / (n i : ℝ) ^ (m - 1) +
        lam i ^ (m - 2) * (#(U i) : ℝ) ^ 2 * (d i : ℝ) / (n i : ℝ)) := by
  obtain ⟨C, -, hC⟩ := exists_const_abs_closedWalkCount_sub_le hm
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  have hev_lt : ∀ᶠ i in l, |lam i * (n i : ℝ) / ((d i : ℝ) * (#(U i) : ℝ))| < 1 := by
    filter_upwards [htend (Metric.ball_mem_nhds 0 zero_lt_one)] with i hi
    simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] using hi
  filter_upwards [hU, hev_lt] with i hi_ne hi_lt
  have hd_pos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hd i)
  have hU_pos : (0 : ℝ) < (#(U i) : ℝ) := Nat.cast_pos.mpr hi_ne.card_pos
  have hn_pos : (0 : ℝ) < (n i : ℝ) := (hG i).card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hlam_nn : 0 ≤ lam i := (hG i).lam_nonneg
  have hle : lam i * (n i : ℝ) / (d i : ℝ) ≤ (#(U i) : ℝ) := by
    have h1 := (div_le_one (mul_pos hd_pos hU_pos)).mp ((le_abs_self _).trans hi_lt.le)
    rw [div_le_iff₀ hd_pos]; linarith
  have hrhs_nn : 0 ≤ lam i * (#(U i) : ℝ) ^ (m - 1) * (d i : ℝ) ^ (m - 1) / (n i : ℝ) ^ (m - 1) +
      lam i ^ (m - 2) * (#(U i) : ℝ) ^ 2 * (d i : ℝ) / (n i : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
  exact hC (hG i) (hd i) (U i) hle

/-- **Asymptotic distribution of cycles (`IsLittleO` form)**: for any family of `(n_i, d_i, λ_i)`
graphs `G_i` with `0 < d_i` and vertex subsets `U_i` satisfying `(λ_i n_i / d_i) =o[l] #U_i`,
every closed-walk length `m ≥ 3` satisfies `C_m(U_i) - #U_i^m d_i^m / n_i^m =
O(λ_i #U_i^{m-1} d_i^{m-1} / n_i^{m-1} + λ_i^{m-2} #U_i^2 d_i / n_i)`. -/
theorem closedWalkCount_sub_isBigO_of_isLittleO {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)]
    [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)} {n d : ι → ℕ} {lam : ι → ℝ}
    {U : ∀ i, Finset (V i)} {l : Filter ι}
    (hG : ∀ i, IsNdlGraph (G i) (n i) (d i) (lam i)) (hd : ∀ i, 0 < d i)
    (ho : (fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[l] (fun i ↦ (#(U i) : ℝ)))
    {m : ℕ} (hm : 3 ≤ m) :
    (fun i ↦ (closedWalkCount (G i) (U i) m : ℝ) -
        (#(U i) : ℝ) ^ m * (d i : ℝ) ^ m / (n i : ℝ) ^ m) =O[l]
      (fun i ↦ lam i * (#(U i) : ℝ) ^ (m - 1) * (d i : ℝ) ^ (m - 1) / (n i : ℝ) ^ (m - 1) +
        lam i ^ (m - 2) * (#(U i) : ℝ) ^ 2 * (d i : ℝ) / (n i : ℝ)) := by
  have hU : ∀ᶠ i in l, (U i).Nonempty := by
    filter_upwards [ho.bound zero_lt_one] with i hi
    have hgt : 1 < lam i * (n i : ℝ) / (d i : ℝ) := (hG i).one_lt_lam_mul_div (hd i)
    have h1 : lam i * (n i : ℝ) / (d i : ℝ) ≤ |(#(U i) : ℝ)| := by
      simpa only [Real.norm_eq_abs, one_mul] using (le_abs_self _).trans hi
    rw [abs_of_nonneg (Nat.cast_nonneg #(U i))] at h1
    exact card_pos.mp (Nat.cast_pos.mp (zero_lt_one.trans (hgt.trans_le h1)))
  have htend : Filter.Tendsto (fun i ↦ lam i * (n i : ℝ) / ((d i : ℝ) * (#(U i) : ℝ)))
      l (nhds 0) := by simpa only [div_div] using ho.tendsto_div_nhds_zero
  exact closedWalkCount_sub_isBigO hG hd hU htend hm

/-- Specialization of `closedWalkCount_sub_isBigO_of_isLittleO` to cycle lengths `m ≥ 4`. -/
theorem closedWalkCount_sub_isBigO_of_isLittleO_of_four_le {ι : Type*} {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)}
    {n d : ι → ℕ} {lam : ι → ℝ} {U : ∀ i, Finset (V i)} {l : Filter ι}
    (hG : ∀ i, IsNdlGraph (G i) (n i) (d i) (lam i)) (hd : ∀ i, 0 < d i)
    (ho : (fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[l] (fun i ↦ (#(U i) : ℝ)))
    {m : ℕ} (hm : 4 ≤ m) :
    (fun i ↦ (closedWalkCount (G i) (U i) m : ℝ) -
        (#(U i) : ℝ) ^ m * (d i : ℝ) ^ m / (n i : ℝ) ^ m) =O[l]
      (fun i ↦ lam i * (#(U i) : ℝ) ^ (m - 1) * (d i : ℝ) ^ (m - 1) / (n i : ℝ) ^ (m - 1) +
        lam i ^ (m - 2) * (#(U i) : ℝ) ^ 2 * (d i : ℝ) / (n i : ℝ)) :=
  closedWalkCount_sub_isBigO_of_isLittleO hG hd ho (by omega)

/-! ### 4. Intended-Domain Asymptotic Paley Witness over `GaloisField 5 (i + 2)` -/

private lemma nat_add_one_sq_le_five_pow_add_two (i : ℕ) :
    ((i : ℝ) + 1) ^ 2 ≤ (5 : ℝ) ^ (i + 2) := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    rw [Nat.cast_succ, show i + 1 + 2 = (i + 2) + 1 by omega, pow_succ (5 : ℝ) (i + 2)]; nlinarith

/-- Intended-domain asymptotic witness for `closedWalkCount_sub_isBigO_of_isLittleO` on the Paley
graph family `G_i = paleyGraph (GaloisField 5 (i + 2))` with proper vertex subsets
`U_i = Finset.univ.erase 0` (`U_i ≠ Finset.univ`, `#U_i = 5^{i+2} - 1`): all hypotheses hold along
`Filter.atTop`, and for every `m ≥ 4` the closed-walk discrepancy satisfies the `O(...)` bound. -/
theorem paleyGraph_galoisField_five_closedWalkCount_witness :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let _ : ∀ i : ℕ, Fintype (GaloisField 5 (i + 2)) := fun _ ↦ Fintype.ofFinite _
    let _ : ∀ i : ℕ, DecidableEq (GaloisField 5 (i + 2)) := fun _ ↦ Classical.decEq _
    let hcard : ∀ i : ℕ, Fintype.card (GaloisField 5 (i + 2)) % 4 = 1 :=
      fun i ↦ card_galoisField_mod_four_eq_one rfl (Nat.succ_ne_zero (i + 1))
    let G : ∀ i : ℕ, SimpleGraph (GaloisField 5 (i + 2)) :=
      fun i ↦ paleyGraph (GaloisField 5 (i + 2)) (hcard i)
    let n : ℕ → ℕ := fun i ↦ Fintype.card (GaloisField 5 (i + 2))
    let d : ℕ → ℕ := fun i ↦ (n i - 1) / 2
    let lam : ℕ → ℝ := fun i ↦ (Real.sqrt (n i) + 1) / 2
    let U : ∀ i : ℕ, Finset (GaloisField 5 (i + 2)) := fun _ ↦ Finset.univ.erase 0
    (∀ i, IsNdlGraph (G i) (n i) (d i) (lam i)) ∧ (∀ i, 0 < d i) ∧ (∀ i, U i ≠ Finset.univ) ∧
      ((fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[Filter.atTop] (fun i ↦ (#(U i) : ℝ))) ∧
      (∀ ⦃m : ℕ⦄, 4 ≤ m →
        (fun i ↦ (closedWalkCount (G i) (U i) m : ℝ) -
            (#(U i) : ℝ) ^ m * (d i : ℝ) ^ m / (n i : ℝ) ^ m) =O[Filter.atTop]
          (fun i ↦ lam i * (#(U i) : ℝ) ^ (m - 1) * (d i : ℝ) ^ (m - 1) / (n i : ℝ) ^ (m - 1) +
            lam i ^ (m - 2) * (#(U i) : ℝ) ^ 2 * (d i : ℝ) / (n i : ℝ))) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let _ : ∀ i : ℕ, Fintype (GaloisField 5 (i + 2)) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ i : ℕ, DecidableEq (GaloisField 5 (i + 2)) := fun _ ↦ Classical.decEq _
  let hcard : ∀ i : ℕ, Fintype.card (GaloisField 5 (i + 2)) % 4 = 1 :=
    fun i ↦ card_galoisField_mod_four_eq_one rfl (Nat.succ_ne_zero (i + 1))
  let G : ∀ i : ℕ, SimpleGraph (GaloisField 5 (i + 2)) :=
    fun i ↦ paleyGraph (GaloisField 5 (i + 2)) (hcard i)
  let n : ℕ → ℕ := fun i ↦ Fintype.card (GaloisField 5 (i + 2))
  let d : ℕ → ℕ := fun i ↦ (n i - 1) / 2
  let lam : ℕ → ℝ := fun i ↦ (Real.sqrt (n i) + 1) / 2
  let U : ∀ i : ℕ, Finset (GaloisField 5 (i + 2)) := fun _ ↦ Finset.univ.erase 0
  have hn_eq : ∀ i, n i = 5 ^ (i + 2) := fun i ↦ by
    dsimp only [n]; rw [← Nat.card_eq_fintype_card, GaloisField.card 5 (i + 2) (by omega)]
  have hn_ge25 : ∀ i, 25 ≤ n i := fun i ↦ by
    rw [hn_eq i]; exact Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.le_add_left 2 i)
  have hG : ∀ i, IsNdlGraph (G i) (n i) (d i) (lam i) := fun i ↦ isNdlGraph_paleyGraph (hcard i)
  have hd : ∀ i, 0 < d i := fun i ↦ by dsimp only [d]; have := hn_ge25 i; omega
  have hU_ne : ∀ i, U i ≠ Finset.univ := fun i hU_eq ↦
    notMem_erase 0 Finset.univ (hU_eq ▸ mem_univ (0 : GaloisField 5 (i + 2)))
  have hUi_real : ∀ i, (#(U i) : ℝ) = (n i : ℝ) - 1 := fun i ↦ by
    have hU_card : #(U i) = n i - 1 := by
      dsimp only [U, n]; rw [card_erase_of_mem (mem_univ 0), card_univ]
    rw [hU_card, Nat.cast_sub (by have := hn_ge25 i; omega), Nat.cast_one]
  have ho : (fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[Filter.atTop] (fun i ↦ (#(U i) : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Filter.Tendsto (fun i : ℕ ↦ (8 : ℝ) / ((i : ℝ) + 1)) Filter.atTop (nhds 0) from
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop))
        (fun i ↦ by have := (hG i).lam_nonneg; positivity) (fun i ↦ ?_)
      have hni_ge : (25 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn_ge25 i
      have hdi_mul : 2 * d i = n i - 1 := by
        dsimp only [d]; have : n i % 4 = 1 := hcard i; have := hn_ge25 i; omega
      have hdi_real : 2 * (d i : ℝ) = (n i : ℝ) - 1 := by
        have h1 : ((2 * d i : ℕ) : ℝ) = ((n i - 1 : ℕ) : ℝ) := congrArg Nat.cast hdi_mul
        simpa [Nat.cast_sub (by have := hn_ge25 i; omega : 1 ≤ n i)] using h1
      have hUi := hUi_real i
      have hsqrt_ge1 : 1 ≤ Real.sqrt (n i : ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
      have hlam_le : lam i ≤ Real.sqrt (n i : ℝ) := by dsimp only [lam]; linarith
      have hsqrt_ge_i : (i : ℝ) + 1 ≤ Real.sqrt (n i : ℝ) := by
        refine (abs_le_of_sq_le_sq' ?_ (Real.sqrt_nonneg _)).2
        rw [Real.sq_sqrt (by linarith), hn_eq i, Nat.cast_pow, Nat.cast_ofNat]
        exact nat_add_one_sq_le_five_pow_add_two i
      have hprod_le : lam i * ((i : ℝ) + 1) ≤ (n i : ℝ) :=
        (mul_le_mul hlam_le hsqrt_ge_i (by positivity) (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt (by linarith))
      rw [div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    · refine Filter.Eventually.of_forall fun i h0 ↦ ?_
      have hni_ge : (25 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn_ge25 i
      linarith [hUi_real i]
  exact ⟨hG, hd, hU_ne, ho,
    fun _ hm ↦ closedWalkCount_sub_isBigO_of_isLittleO_of_four_le hG hd ho hm⟩

end Papers.arxiv_2208_04399
