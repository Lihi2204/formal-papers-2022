module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyang Xiong, Fangshuo Liao, Anastasios
   Kyrillidis, "Strong Lottery Ticket Hypothesis with $\varepsilon$--perturbation",
   arXiv:2210.16589 (v1), https://arxiv.org/abs/2210.16589. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2210_16589.MLPSetup
public import Papers.arxiv_2210_16589.SubsetSumExtension

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Strong Lottery Ticket Approximation and Non-Degenerate Witness

Formalizes the deterministic approximation hierarchy from $\varepsilon$-perturbed subset sums to
single weights, single layers (with exact hidden width $2 d_1 m$), and deep $2L$-layer ReLU MLPs
(in both $\ell_\infty$ and $\ell_2$ norms), together with a concrete non-degenerate $2$-layer
target / $4$-layer candidate ReLU MLP witness from Section 5 and Appendix B of Xiong, Liao, and
Kyrillidis (`arXiv:2210.16589v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_16589.appendVec`, `Papers.arxiv_2210_16589.mul_relu_mul_maskVal`,
  `Papers.arxiv_2210_16589.single_weight_approx_core`,
  `Papers.arxiv_2210_16589.single_weight_of_subset_approx`,
  `Papers.arxiv_2210_16589.single_weight_lt_of_subset_approx`: single-weight approximation
  matching Section 5 Lemma 1 / Appendix B Lemma 8.
- `Papers.arxiv_2210_16589.blockEquiv`, `Papers.arxiv_2210_16589.blockPos`,
  `Papers.arxiv_2210_16589.blockNeg`, `Papers.arxiv_2210_16589.single_layer_of_block_approx`,
  `Papers.arxiv_2210_16589.single_layer_vecInfNorm_of_block_approx`,
  `Papers.arxiv_2210_16589.single_layer_vecTwoNorm_of_block_approx`: single-layer approximation
  with exact hidden width $2 (d_1 m)$ matching Appendix B Lemma 9.
- `Papers.arxiv_2210_16589.blockInputMat`, `Papers.arxiv_2210_16589.blockOutputMat`,
  `Papers.arxiv_2210_16589.strong_lth_of_layer_approx`,
  `Papers.arxiv_2210_16589.strong_lth_twoNorm_of_layer_approx`,
  `Papers.arxiv_2210_16589.strong_lth_of_block_approx`,
  `Papers.arxiv_2210_16589.strong_lth_twoNorm_of_block_approx`: deep-network deterministic
  approximation in $\ell_\infty$ and $\ell_2$ norms matching Section 5 Theorem 2 / Appendix B
  Theorem 4.
- `Papers.arxiv_2210_16589.exists_nondegenerate_strong_lth_witness`: explicit non-degenerate
  $2$-layer target / $4$-layer candidate ReLU MLP witness.

## Source correspondence

- `sample_paper.tex`, Section 5 Footnote 1 (L327), Figure 1
  (`figures/slth_diagram_v2.pdf`), Section 5 Lemma 1 / Appendix B Lemma 8
  (`\label{lem:single_weight}`, L330–374, L900–987), Appendix B Lemma 9
  (`\label{lem:single_layer}`, L989–1079), and Section 5 Theorem 2 / Appendix B Theorem 4
  (`\label{thm:pslth}`, L382–404, L1129–1179).

## Formalization Notes

None.
-/

open Finset Matrix

public section

namespace Papers.arxiv_2210_16589

/-! ### Deterministic single-weight approximation -/

section SingleWeightApprox

/-- Concatenate two length-`n` vectors into a length-`2 * n` vector. -/
def appendVec {n : ℕ} {α : Type*} (a b : Fin n → α) : Fin (2 * n) → α :=
  fun i ↦ if h : i.1 < n then a ⟨i.1, h⟩ else b ⟨i.1 - n, by omega⟩

theorem appendVec_apply_lt {n : ℕ} {α : Type*} (a b : Fin n → α) (i : Fin (2 * n))
    (h : i.1 < n) : appendVec a b i = a ⟨i.1, h⟩ := by simp [appendVec, h]

theorem appendVec_apply_ge {n : ℕ} {α : Type*} (a b : Fin n → α) (i : Fin (2 * n))
    (h : n ≤ i.1) : appendVec a b i = b ⟨i.1 - n, by omega⟩ := by
  have hnot : ¬(i.1 < n) := by omega
  simp [appendVec, hnot]

private theorem sum_fin_two_mul {n : ℕ} (f : Fin (2 * n) → ℝ) :
    (∑ i : Fin (2 * n), f i) =
      (∑ i : Fin n, f ⟨i.1, by omega⟩) + (∑ i : Fin n, f ⟨n + i.1, by omega⟩) := by
  have hcast : (∑ i : Fin (2 * n), f i) =
      ∑ i : Fin (n + n), f (Fin.cast (two_mul n).symm i) :=
    Fintype.sum_equiv (finCongr (two_mul n)) _ _ (fun _ ↦ rfl)
  rw [hcast, Fin.sum_univ_add]; rfl

/-- Applying a binary pruning mask `s` to the first-layer weight before ReLU is identical to
applying it to the second-layer weight. -/
theorem mul_relu_mul_maskVal (v u x : ℝ) (s : Bool) :
    v * relu (u * maskVal s * x) = (if s then v else 0) * relu (u * x) := by
  cases s with
  | false => simp [maskVal_false, relu_zero]
  | true => simp [maskVal_true]

/-- Deterministic single-weight approximation core: if both halves `v₁, v₂` admit `δ`-accurate
`ε`-perturbed subset sums on `[-1/2, 1/2]`, then every `w ∈ [-1/2, 1/2]` is approximated within
`δ * |x|` for all `x : ℝ`. -/
theorem single_weight_approx_core {n : ℕ} (v₁ v₂ : Fin n → ℝ) {ε δ : ℝ}
    (hv₁ : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox v₁ ε δ z)
    (hv₂ : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox v₂ ε δ z) :
    ∀ w ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ∃ s : Fin (2 * n) → Bool, ∃ y : Fin (2 * n) → ℝ,
        (∀ i : Fin (2 * n), y i ∈ Set.Icc (-ε) ε) ∧
        ∀ x : ℝ,
          |w * x - ∑ i : Fin (2 * n),
            (appendVec v₁ v₂ i + y i) *
              relu ((if i.1 < n then (1 : ℝ) else -1) * maskVal (s i) * x)| ≤ δ * |x| := by
  intro w hw
  have hw_neg : -w ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hw.2], by linarith [hw.1]⟩
  obtain ⟨s₁, y₁, hy₁, hle₁⟩ := (hasPerturbedSubsetApprox_iff v₁ ε δ w).mp (hv₁ w hw)
  obtain ⟨s₂, y₂, hy₂, hle₂⟩ := (hasPerturbedSubsetApprox_iff v₂ ε δ (-w)).mp (hv₂ (-w) hw_neg)
  rw [perturbedSubsetSum_def] at hle₁ hle₂
  refine ⟨appendVec s₁ s₂, appendVec y₁ y₂, fun i ↦ ?_, fun x ↦ ?_⟩
  · by_cases hi : i.1 < n
    · rw [appendVec_apply_lt y₁ y₂ i hi]; exact hy₁ _
    · rw [appendVec_apply_ge y₁ y₂ i (by omega)]; exact hy₂ _
  · set a₁ : ℝ := ∑ i : Fin n, if s₁ i then v₁ i + y₁ i else 0
    set a₂ : ℝ := ∑ i : Fin n, if s₂ i then v₂ i + y₂ i else 0
    have hsum : (∑ i : Fin (2 * n),
        (appendVec v₁ v₂ i + appendVec y₁ y₂ i) *
          relu ((if i.1 < n then (1 : ℝ) else -1) * maskVal (appendVec s₁ s₂ i) * x)) =
        a₁ * relu x + a₂ * relu (-x) := by
      simp_rw [mul_relu_mul_maskVal]
      rw [sum_fin_two_mul]
      congr 1
      · have h1 : (∑ i : Fin n,
            (if appendVec s₁ s₂ ⟨i.1, by omega⟩ then
              appendVec v₁ v₂ ⟨i.1, by omega⟩ + appendVec y₁ y₂ ⟨i.1, by omega⟩ else 0) *
              relu ((if (⟨i.1, by omega⟩ : Fin (2 * n)).1 < n then (1 : ℝ) else -1) * x)) =
            ∑ i : Fin n, (if s₁ i then v₁ i + y₁ i else 0) * relu x :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [appendVec_apply_lt s₁ s₂ _ i.isLt, appendVec_apply_lt v₁ v₂ _ i.isLt,
              appendVec_apply_lt y₁ y₂ _ i.isLt]; simp [i.isLt]
        rw [h1, ← Finset.sum_mul]
      · have h2 : (∑ i : Fin n,
            (if appendVec s₁ s₂ ⟨n + i.1, by omega⟩ then
              appendVec v₁ v₂ ⟨n + i.1, by omega⟩ + appendVec y₁ y₂ ⟨n + i.1, by omega⟩ else 0) *
              relu ((if (⟨n + i.1, by omega⟩ : Fin (2 * n)).1 < n then (1 : ℝ) else -1) * x)) =
            ∑ i : Fin n, (if s₂ i then v₂ i + y₂ i else 0) * relu (-x) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hge : n ≤ (⟨n + i.1, by omega⟩ : Fin (2 * n)).1 := Nat.le_add_right n i.1
            have hn : ¬(n + i.1 < n) := by omega
            have hsub : (⟨n + i.1 - n, by omega⟩ : Fin n) = i :=
              Fin.ext (Nat.add_sub_cancel_left n i.1)
            rw [appendVec_apply_ge s₁ s₂ _ hge, appendVec_apply_ge v₁ v₂ _ hge,
              appendVec_apply_ge y₁ y₂ _ hge, hsub]; simp [hn]
        rw [h2, ← Finset.sum_mul]
    rw [hsum]
    have hdecomp : x = relu x - relu (-x) := by simpa using eq_relu_sub_relu_neg 1 x
    have hwx : w * x - (a₁ * relu x + a₂ * relu (-x)) =
        (w - a₁) * relu x + (-w - a₂) * relu (-x) := by
      calc w * x - (a₁ * relu x + a₂ * relu (-x))
          = w * (relu x - relu (-x)) - (a₁ * relu x + a₂ * relu (-x)) := by nth_rw 1 [hdecomp]
        _ = (w - a₁) * relu x + (-w - a₂) * relu (-x) := by ring
    rw [hwx]
    calc |(w - a₁) * relu x + (-w - a₂) * relu (-x)|
        ≤ |(w - a₁) * relu x| + |(-w - a₂) * relu (-x)| := abs_add_le _ _
      _ = |a₁ - w| * relu x + |a₂ - -w| * relu (-x) := by
          rw [abs_mul, abs_mul, abs_sub_comm w a₁, abs_sub_comm (-w) a₂,
            abs_of_nonneg (relu_nonneg x), abs_of_nonneg (relu_nonneg (-x))]
      _ ≤ δ * relu x + δ * relu (-x) :=
          add_le_add (mul_le_mul_of_nonneg_right hle₁ (relu_nonneg x))
            (mul_le_mul_of_nonneg_right hle₂ (relu_nonneg (-x)))
      _ = δ * |x| := by rw [← mul_add, relu_add_relu_neg_eq_abs]

/-- Equivalent form of `single_weight_approx_core` with the binary mask placed on `v + y`. -/
theorem single_weight_approx_core_maskOnV {n : ℕ} (v₁ v₂ : Fin n → ℝ) {ε δ : ℝ}
    (hv₁ : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox v₁ ε δ z)
    (hv₂ : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox v₂ ε δ z) :
    ∀ w ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ∃ s : Fin (2 * n) → Bool, ∃ y : Fin (2 * n) → ℝ,
        (∀ i : Fin (2 * n), y i ∈ Set.Icc (-ε) ε) ∧
        ∀ x : ℝ,
          |w * x - ∑ i : Fin (2 * n),
            (if s i then appendVec v₁ v₂ i + y i else 0) *
              relu ((if i.1 < n then (1 : ℝ) else -1) * x)| ≤ δ * |x| := by
  intro w hw
  obtain ⟨s, y, hy, hbound⟩ := single_weight_approx_core v₁ v₂ hv₁ hv₂ w hw
  exact ⟨s, y, hy, fun x ↦ by simpa only [mul_relu_mul_maskVal] using hbound x⟩

/-- Deterministic single-weight approximation: `(η / 2)`-accurate subset sums yield error `≤ η / 2`
uniformly for `|x| ≤ 1`. -/
theorem single_weight_of_subset_approx {n : ℕ} (v₁ v₂ : Fin n → ℝ) {ε η : ℝ}
    (hη : 0 < η)
    (hv₁ : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox v₁ ε (η / 2) z)
    (hv₂ : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox v₂ ε (η / 2) z) :
    ∀ w ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ∃ s : Fin (2 * n) → Bool, ∃ y : Fin (2 * n) → ℝ,
        (∀ i : Fin (2 * n), y i ∈ Set.Icc (-ε) ε) ∧
        ∀ x : ℝ, |x| ≤ 1 →
          |w * x - ∑ i : Fin (2 * n),
            (appendVec v₁ v₂ i + y i) *
              relu ((if i.1 < n then (1 : ℝ) else -1) * maskVal (s i) * x)| ≤ η / 2 := by
  intro w hw
  obtain ⟨s, y, hy, hbound⟩ := single_weight_approx_core v₁ v₂ hv₁ hv₂ w hw
  exact ⟨s, y, hy, fun x hx ↦
    (hbound x).trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (mul_one _))⟩

/-- Strict `< η` corollary of `single_weight_of_subset_approx` uniformly on `|x| ≤ 1`. -/
theorem single_weight_lt_of_subset_approx {n : ℕ} (v₁ v₂ : Fin n → ℝ) {ε η : ℝ}
    (hη : 0 < η)
    (hv₁ : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox v₁ ε (η / 2) z)
    (hv₂ : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox v₂ ε (η / 2) z) :
    ∀ w ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ∃ s : Fin (2 * n) → Bool, ∃ y : Fin (2 * n) → ℝ,
        (∀ i : Fin (2 * n), y i ∈ Set.Icc (-ε) ε) ∧
        ∀ x : ℝ, |x| ≤ 1 →
          |w * x - ∑ i : Fin (2 * n),
            (appendVec v₁ v₂ i + y i) *
              relu ((if i.1 < n then (1 : ℝ) else -1) * maskVal (s i) * x)| < η := by
  intro w hw
  obtain ⟨s, y, hy, hbound⟩ := single_weight_of_subset_approx v₁ v₂ hη hv₁ hv₂ w hw
  exact ⟨s, y, hy, fun x hx ↦ (hbound x hx).trans_lt (half_lt_self hη)⟩

end SingleWeightApprox

/-! ### Deterministic single-layer approximation (exact hidden width `2 * (d₁ * m)`) -/

section SingleLayerApprox

/-- Equivalence indexing the `d₁ * m` blocks of hidden neurons in each half of a single layer. -/
def blockEquiv (d₁ m : ℕ) : Fin d₁ × Fin m ≃ Fin (d₁ * m) := finProdFinEquiv

theorem blockEquiv_eq (d₁ m : ℕ) : blockEquiv d₁ m = finProdFinEquiv := by rfl

/-- Positive-branch second-layer weight block of size `m` for output `i` and input `j` inside a
layer of hidden width `2 * (d₁ * m)`. -/
def blockPos {d₂ d₁ m : ℕ} (V : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) ℝ)
    (i : Fin d₂) (j : Fin d₁) : Fin m → ℝ :=
  fun k ↦ V i ⟨(finProdFinEquiv (j, k)).1,
    Nat.lt_of_lt_of_le (finProdFinEquiv (j, k)).isLt (Nat.le_mul_of_pos_left _ zero_lt_two)⟩

@[simp]
theorem blockPos_apply {d₂ d₁ m : ℕ} (V : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) ℝ)
    (i : Fin d₂) (j : Fin d₁) (k : Fin m) :
    blockPos V i j k = V i ⟨(finProdFinEquiv (j, k)).1,
      Nat.lt_of_lt_of_le (finProdFinEquiv (j, k)).isLt
        (Nat.le_mul_of_pos_left _ zero_lt_two)⟩ := by rfl

/-- Negative-branch second-layer weight block of size `m` for output `i` and input `j` inside a
layer of hidden width `2 * (d₁ * m)`. -/
def blockNeg {d₂ d₁ m : ℕ} (V : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) ℝ)
    (i : Fin d₂) (j : Fin d₁) : Fin m → ℝ :=
  fun k ↦ V i ⟨d₁ * m + (finProdFinEquiv (j, k)).1, by
    have hlt := (finProdFinEquiv (j, k)).isLt; omega⟩

@[simp]
theorem blockNeg_apply {d₂ d₁ m : ℕ} (V : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) ℝ)
    (i : Fin d₂) (j : Fin d₁) (k : Fin m) :
    blockNeg V i j k = V i ⟨d₁ * m + (finProdFinEquiv (j, k)).1, by
      have hlt := (finProdFinEquiv (j, k)).isLt; omega⟩ := by rfl

/-- Deterministic single-layer approximation in $\ell_1$ norm with hidden width `2 * (d₁ * m)`. -/
theorem single_layer_of_block_approx {d₁ d₂ m : ℕ}
    (U : Matrix (Fin (2 * (d₁ * m))) (Fin d₁) ℝ)
    (V : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) ℝ)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    (hU : ∀ (h : Fin (2 * (d₁ * m))) (j : Fin d₁), U h j = if h.1 < d₁ * m then 1 else -1)
    (hW : matMaxNorm W ≤ 1 / 2)
    (hBlock : ∀ (i : Fin d₂) (j : Fin d₁) (z : ℝ), z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      HasPerturbedSubsetApprox (blockPos V i j) ε (η / (2 * d₁ * d₂)) z ∧
      HasPerturbedSubsetApprox (blockNeg V i j) ε (η / (2 * d₁ * d₂)) z) :
    ∃ (S : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) Bool)
      (B : Matrix (Fin (2 * (d₁ * m))) (Fin d₁) Bool)
      (Y : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) ℝ),
      matMaxNorm Y ≤ ε ∧
      ∀ x : Fin d₁ → ℝ, vecInfNorm x ≤ 1 →
        ∑ i : Fin d₂, |(W *ᵥ x) i - prunedTwoLayerLayer U V S B Y x i| < η := by
  classical
  by_cases hd : d₁ = 0 ∨ d₂ = 0
  · refine ⟨Matrix.of fun _ _ ↦ false, Matrix.of fun _ _ ↦ false, 0, by simpa using hε,
      fun x _ ↦ ?_⟩
    rcases hd with rfl | rfl
    · have hzero : ∀ i : Fin d₂, (W *ᵥ x) i - prunedTwoLayerLayer U V
          (Matrix.of fun _ _ ↦ false) (Matrix.of fun _ _ ↦ false) 0 x i = 0 := fun i ↦ by
        rw [prunedTwoLayerLayer_def, mulVec_apply, mulVec_apply, dotProduct, dotProduct,
          Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 j),
          Finset.sum_eq_zero (fun h _ ↦ Fin.elim0 (Fin.cast (by omega) h)), sub_zero]
      simp_rw [hzero, abs_zero, Finset.sum_const_zero]; exact hη
    · simpa using hη
  push Not at hd
  rcases hd with ⟨hd₁_ne, hd₂_ne⟩
  let N : ℕ := d₁ * m
  let δ : ℝ := η / (2 * d₁ * d₂)
  have hδ : 0 ≤ δ := by positivity
  have hW_mem : ∀ (i : Fin d₂) (j : Fin d₁), W i j ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun i j ↦
    let hab := abs_le.mp ((matMaxNorm_le_iff (by norm_num)).mp hW i j); ⟨by linarith, hab.2⟩
  have hchoice : ∀ (i : Fin d₂) (j : Fin d₁),
      ∃ s : Fin (2 * m) → Bool, ∃ y : Fin (2 * m) → ℝ,
        (∀ k : Fin (2 * m), y k ∈ Set.Icc (-ε) ε) ∧
        ∀ t : ℝ, |W i j * t - ∑ k : Fin (2 * m),
            (if s k then appendVec (blockPos V i j) (blockNeg V i j) k + y k else 0) *
              relu ((if k.1 < m then (1 : ℝ) else -1) * t)| ≤ δ * |t| :=
    fun i j ↦ single_weight_approx_core_maskOnV (blockPos V i j) (blockNeg V i j)
      (fun z hz ↦ (hBlock i j z hz).1) (fun z hz ↦ (hBlock i j z hz).2) (W i j) (hW_mem i j)
  let sIJ : Fin d₂ → Fin d₁ → Fin (2 * m) → Bool := fun i j ↦ Classical.choose (hchoice i j)
  let yIJ : Fin d₂ → Fin d₁ → Fin (2 * m) → ℝ :=
    fun i j ↦ Classical.choose (Classical.choose_spec (hchoice i j))
  have hyIJ_mem : ∀ i j k, yIJ i j k ∈ Set.Icc (-ε) ε :=
    fun i j ↦ (Classical.choose_spec (Classical.choose_spec (hchoice i j))).1
  have happroxIJ : ∀ i j t, |W i j * t - ∑ k : Fin (2 * m),
        (if sIJ i j k then appendVec (blockPos V i j) (blockNeg V i j) k + yIJ i j k else 0) *
          relu ((if k.1 < m then (1 : ℝ) else -1) * t)| ≤ δ * |t| :=
    fun i j ↦ (Classical.choose_spec (Classical.choose_spec (hchoice i j))).2
  let decode : Fin N → Fin d₁ × Fin m := fun idx ↦ finProdFinEquiv.symm idx
  let B : Matrix (Fin (2 * N)) (Fin d₁) Bool := Matrix.of fun h j ↦
    let idx : Fin N := if hlt : h.1 < N then ⟨h.1, hlt⟩ else ⟨h.1 - N, by omega⟩
    decide (j = (decode idx).1)
  let S : Matrix (Fin d₂) (Fin (2 * N)) Bool := Matrix.of fun i h ↦
    if hlt : h.1 < N then let p := decode ⟨h.1, hlt⟩; sIJ i p.1 ⟨p.2.1, by omega⟩
    else let p := decode ⟨h.1 - N, by omega⟩; sIJ i p.1 ⟨m + p.2.1, by omega⟩
  let Y : Matrix (Fin d₂) (Fin (2 * N)) ℝ := Matrix.of fun i h ↦
    if hlt : h.1 < N then let p := decode ⟨h.1, hlt⟩; yIJ i p.1 ⟨p.2.1, by omega⟩
    else let p := decode ⟨h.1 - N, by omega⟩; yIJ i p.1 ⟨m + p.2.1, by omega⟩
  refine ⟨S, B, Y, (matMaxNorm_le_iff hε).mpr fun i h ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only [Y, Matrix.of_apply]; split_ifs <;> exact abs_le.mpr (hyIJ_mem _ _ _)
  · have hfirst : ∀ (x : Fin d₁ → ℝ) (h : Fin (2 * N)),
        ((applyMaskPerturb B U 0) *ᵥ x) h =
          if hlt : h.1 < N then x (decode ⟨h.1, hlt⟩).1
          else -x (decode ⟨h.1 - N, by omega⟩).1 := by
      intro x h; rw [mulVec_apply, dotProduct]; simp only [Matrix.row_apply]
      split_ifs with hlt
      · have hlt' : h.1 < d₁ * m := hlt
        have hterm : ∀ j : Fin d₁, applyMaskPerturb B U 0 h j * x j =
            if j = (decode ⟨h.1, hlt⟩).1 then x j else 0 := fun j ↦ by
          simp only [applyMaskPerturb_apply, B, Matrix.of_apply, hU h j, hlt, hlt', ↓reduceDIte,
            ↓reduceIte, maskVal_def]
          by_cases hj : j = (decode ⟨h.1, hlt⟩).1 <;> simp [hj]
        simp_rw [hterm]; simp
      · have hnot' : ¬(h.1 < d₁ * m) := hlt
        have hterm : ∀ j : Fin d₁, applyMaskPerturb B U 0 h j * x j =
            if j = (decode ⟨h.1 - N, by omega⟩).1 then -x j else 0 := fun j ↦ by
          simp only [applyMaskPerturb_apply, B, Matrix.of_apply, hU h j, hlt, hnot', ↓reduceDIte,
            ↓reduceIte, maskVal_def]
          by_cases hj : j = (decode ⟨h.1 - N, by omega⟩).1 <;> simp [hj]
        simp_rw [hterm]; simp
    have hlayer_eq : ∀ i : Fin d₂, prunedTwoLayerLayer U V S B Y x i =
          ∑ j : Fin d₁, ∑ k : Fin (2 * m),
            (if sIJ i j k then appendVec (blockPos V i j) (blockNeg V i j) k + yIJ i j k else 0) *
              relu ((if k.1 < m then (1 : ℝ) else -1) * x j) := by
      intro i
      rw [prunedTwoLayerLayer_def, mulVec_apply, dotProduct]
      simp only [Matrix.row_apply, reluVec_apply]
      simp_rw [hfirst]
      rw [sum_fin_two_mul]
      have hpos_sum : (∑ idx : Fin N,
          applyMaskPerturb S V Y i ⟨idx.1, by omega⟩ *
            relu (if hlt : (⟨idx.1, by omega⟩ : Fin (2 * N)).1 < N then
              x (decode ⟨(⟨idx.1, by omega⟩ : Fin (2 * N)).1, hlt⟩).1
            else -x (decode ⟨(⟨idx.1, by omega⟩ : Fin (2 * N)).1 - N, by omega⟩).1)) =
          ∑ j : Fin d₁, ∑ k : Fin m,
            (if sIJ i j ⟨k.1, by omega⟩ then
              blockPos V i j k + yIJ i j ⟨k.1, by omega⟩ else 0) * relu (1 * x j) := by
        rw [← Fintype.sum_equiv (finProdFinEquiv (m := d₁) (n := m))
          (fun p : Fin d₁ × Fin m ↦
            (if sIJ i p.1 ⟨p.2.1, by omega⟩ then
              blockPos V i p.1 p.2 + yIJ i p.1 ⟨p.2.1, by omega⟩ else 0) * relu (1 * x p.1))
          _ (fun p ↦ ?_)]
        · exact Fintype.sum_prod_type _
        · have hlt : (finProdFinEquiv p).1 < N := (finProdFinEquiv p).isLt
          have hdec : decode ⟨(finProdFinEquiv p).1, hlt⟩ = p := finProdFinEquiv.symm_apply_apply p
          simp only [applyMaskPerturb_apply, S, Y, Matrix.of_apply, hlt, ↓reduceDIte, hdec,
            maskVal_def, blockPos_apply]
          cases sIJ i p.1 ⟨p.2.1, by omega⟩ <;> simp
      have hneg_sum : (∑ idx : Fin N,
          applyMaskPerturb S V Y i ⟨N + idx.1, by omega⟩ *
            relu (if hlt : (⟨N + idx.1, by omega⟩ : Fin (2 * N)).1 < N then
              x (decode ⟨(⟨N + idx.1, by omega⟩ : Fin (2 * N)).1, hlt⟩).1
            else -x (decode ⟨(⟨N + idx.1, by omega⟩ : Fin (2 * N)).1 - N, by omega⟩).1)) =
          ∑ j : Fin d₁, ∑ k : Fin m,
            (if sIJ i j ⟨m + k.1, by omega⟩ then
              blockNeg V i j k + yIJ i j ⟨m + k.1, by omega⟩ else 0) * relu ((-1 : ℝ) * x j) := by
        rw [← Fintype.sum_equiv (finProdFinEquiv (m := d₁) (n := m))
          (fun p : Fin d₁ × Fin m ↦
            (if sIJ i p.1 ⟨m + p.2.1, by omega⟩ then
              blockNeg V i p.1 p.2 + yIJ i p.1 ⟨m + p.2.1, by omega⟩ else 0) *
              relu ((-1 : ℝ) * x p.1))
          _ (fun p ↦ ?_)]
        · exact Fintype.sum_prod_type _
        · have hnot : ¬(N + (finProdFinEquiv p).1 < N) := by omega
          have hsub : (⟨N + (finProdFinEquiv p).1 - N, by omega⟩ : Fin N) =
              finProdFinEquiv p := Fin.ext (Nat.add_sub_cancel_left N (finProdFinEquiv p).1)
          have hdec : decode ⟨N + (finProdFinEquiv p).1 - N, by omega⟩ = p := by
            rw [hsub]; exact finProdFinEquiv.symm_apply_apply p
          simp only [applyMaskPerturb_apply, S, Y, Matrix.of_apply, hnot, ↓reduceDIte, hdec,
            maskVal_def, blockNeg_apply]
          dsimp only [N]
          cases sIJ i p.1 ⟨m + p.2.1, by omega⟩ <;> simp
      rw [hpos_sum, hneg_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_fin_two_mul]; congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by
          rw [appendVec_apply_lt _ _ _ k.isLt]; simp [k.isLt]
      · exact Finset.sum_congr rfl fun k _ ↦ by
          have hge : m ≤ (⟨m + k.1, by omega⟩ : Fin (2 * m)).1 := Nat.le_add_right m k.1
          have hn : ¬(m + k.1 < m) := by omega
          have hsub : (⟨m + k.1 - m, by omega⟩ : Fin m) = k :=
            Fin.ext (Nat.add_sub_cancel_left m k.1)
          rw [appendVec_apply_ge _ _ _ hge, hsub]; simp [hn]
    have hrow_err : ∀ i : Fin d₂,
        |(W *ᵥ x) i - prunedTwoLayerLayer U V S B Y x i| ≤ (d₁ : ℝ) * δ := fun i ↦ by
      rw [mulVec_apply, dotProduct, hlayer_eq i, ← Finset.sum_sub_distrib]
      simp only [Matrix.row_apply]
      calc |∑ j : Fin d₁, (W i j * x j - ∑ k : Fin (2 * m),
            (if sIJ i j k then appendVec (blockPos V i j) (blockNeg V i j) k + yIJ i j k else 0) *
              relu ((if k.1 < m then (1 : ℝ) else -1) * x j))|
          ≤ ∑ j : Fin d₁, |W i j * x j - ∑ k : Fin (2 * m),
              (if sIJ i j k then
                appendVec (blockPos V i j) (blockNeg V i j) k + yIJ i j k else 0) *
                relu ((if k.1 < m then (1 : ℝ) else -1) * x j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin d₁, δ * |x j| := Finset.sum_le_sum fun j _ ↦ happroxIJ i j (x j)
        _ ≤ ∑ _j : Fin d₁, δ * 1 := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ((abs_apply_le_vecInfNorm x j).trans hx) hδ
        _ = (d₁ : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd₁_ne)
    have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd₂_ne)
    calc ∑ i : Fin d₂, |(W *ᵥ x) i - prunedTwoLayerLayer U V S B Y x i|
        ≤ ∑ _i : Fin d₂, (d₁ : ℝ) * δ := Finset.sum_le_sum fun i _ ↦ hrow_err i
      _ = (d₂ : ℝ) * ((d₁ : ℝ) * δ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = η / 2 := by dsimp only [δ]; field_simp
      _ < η := half_lt_self hη

/-- Corollary of `single_layer_of_block_approx` bounding the $\ell_\infty$ output error. -/
theorem single_layer_vecInfNorm_of_block_approx {d₁ d₂ m : ℕ}
    (U : Matrix (Fin (2 * (d₁ * m))) (Fin d₁) ℝ)
    (V : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) ℝ)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    (hU : ∀ (h : Fin (2 * (d₁ * m))) (j : Fin d₁), U h j = if h.1 < d₁ * m then 1 else -1)
    (hW : matMaxNorm W ≤ 1 / 2)
    (hBlock : ∀ (i : Fin d₂) (j : Fin d₁) (z : ℝ), z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      HasPerturbedSubsetApprox (blockPos V i j) ε (η / (2 * d₁ * d₂)) z ∧
      HasPerturbedSubsetApprox (blockNeg V i j) ε (η / (2 * d₁ * d₂)) z) :
    ∃ (S : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) Bool)
      (B : Matrix (Fin (2 * (d₁ * m))) (Fin d₁) Bool)
      (Y : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) ℝ),
      matMaxNorm Y ≤ ε ∧
      ∀ x : Fin d₁ → ℝ, vecInfNorm x ≤ 1 →
        vecInfNorm (W *ᵥ x - prunedTwoLayerLayer U V S B Y x) < η := by
  obtain ⟨S, B, Y, hY, hsum⟩ := single_layer_of_block_approx U V W hε hη hU hW hBlock
  exact ⟨S, B, Y, hY, fun x hx ↦ (vecInfNorm_le_sum_abs _).trans_lt (hsum x hx)⟩

/-- Corollary of `single_layer_of_block_approx` bounding the $\ell_2$ output error on
`vecInfNorm x ≤ 1` (and hence also on `vecTwoNorm x ≤ 1` via `vecInfNorm_le_vecTwoNorm`). -/
theorem single_layer_vecTwoNorm_of_block_approx {d₁ d₂ m : ℕ}
    (U : Matrix (Fin (2 * (d₁ * m))) (Fin d₁) ℝ)
    (V : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) ℝ)
    (W : Matrix (Fin d₂) (Fin d₁) ℝ) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    (hU : ∀ (h : Fin (2 * (d₁ * m))) (j : Fin d₁), U h j = if h.1 < d₁ * m then 1 else -1)
    (hW : matMaxNorm W ≤ 1 / 2)
    (hBlock : ∀ (i : Fin d₂) (j : Fin d₁) (z : ℝ), z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      HasPerturbedSubsetApprox (blockPos V i j) ε (η / (2 * d₁ * d₂)) z ∧
      HasPerturbedSubsetApprox (blockNeg V i j) ε (η / (2 * d₁ * d₂)) z) :
    ∃ (S : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) Bool)
      (B : Matrix (Fin (2 * (d₁ * m))) (Fin d₁) Bool)
      (Y : Matrix (Fin d₂) (Fin (2 * (d₁ * m))) ℝ),
      matMaxNorm Y ≤ ε ∧
      ∀ x : Fin d₁ → ℝ, vecInfNorm x ≤ 1 →
        vecTwoNorm (W *ᵥ x - prunedTwoLayerLayer U V S B Y x) < η := by
  obtain ⟨S, B, Y, hY, hsum⟩ := single_layer_of_block_approx U V W hε hη hU hW hBlock
  exact ⟨S, B, Y, hY, fun x hx ↦ (vecTwoNorm_le_sum_abs _).trans_lt (hsum x hx)⟩

end SingleLayerApprox

/-! ### Deep-network deterministic approximation (`ℓ_∞` and `ℓ_2` norms) -/

section DeepNetworkApprox

/-- First-layer weight matrix of the `ℓ`-th candidate block, reindexed to width `d ℓ.castSucc`. -/
def blockInputMat {L : ℕ} {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ) (ℓ : Fin L) :
    Matrix (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (Fin (d ℓ.castSucc)) ℝ :=
  Matrix.of fun r c ↦ U ⟨2 * ℓ.1, by omega⟩ r (c.cast (hd_even ℓ.castSucc).symm)

@[simp]
theorem blockInputMat_apply {L : ℕ} {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (ℓ : Fin L) (r : Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (c : Fin (d ℓ.castSucc)) :
    blockInputMat U hd_even ℓ r c =
      U ⟨2 * ℓ.1, by omega⟩ r (c.cast (hd_even ℓ.castSucc).symm) := by rfl

/-- Second-layer weight matrix of the `ℓ`-th candidate block, reindexed to width `d ℓ.succ`. -/
def blockOutputMat {L : ℕ} {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ) (ℓ : Fin L) :
    Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) ℝ :=
  Matrix.of fun r c ↦ U ⟨2 * ℓ.1 + 1, by omega⟩ (r.cast (hd_even ℓ.succ).symm) c

@[simp]
theorem blockOutputMat_apply {L : ℕ} {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (U : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (ℓ : Fin L) (r : Fin (d ℓ.succ)) (c : Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) :
    blockOutputMat U hd_even ℓ r c =
      U ⟨2 * ℓ.1 + 1, by omega⟩ (r.cast (hd_even ℓ.succ).symm) c := by rfl

private theorem one_add_div_pow_sub_one_lt {L : ℕ} (hL : 1 ≤ L) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) : (1 + η / (2 * L)) ^ L - 1 < η := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have harg_pos : 0 < η / (2 * L) := by positivity
  have hexp1 : 1 + η / (2 * L) < Real.exp (η / (2 * L)) := by
    simpa [add_comm] using Real.add_one_lt_exp harg_pos.ne'
  have hpow : (1 + η / (2 * L)) ^ L < Real.exp (η / 2) := by
    have hlt := pow_lt_pow_left₀ hexp1 (by positivity) (Nat.pos_iff_ne_zero.mp hL)
    rw [← Real.exp_nat_mul] at hlt
    have hmul : (L : ℝ) * (η / (2 * L)) = η / 2 := by field_simp
    rwa [hmul] at hlt
  have hexp2 : Real.exp (η / 2) < 1 / (1 - η / 2) :=
    Real.exp_bound_div_one_sub_of_interval' (by linarith) (by linarith)
  have hsub : 1 / (1 - η / 2) - 1 ≤ η := by
    have hden : (0 : ℝ) < 1 - η / 2 := by linarith
    rw [div_sub_one hden.ne', div_le_iff₀ hden]; nlinarith
  linarith

private theorem vecCast_reluVec {m n : ℕ} (h : m = n) (v : Fin m → ℝ) :
    vecCast h (reluVec v) = reluVec (vecCast h v) := by
  ext i; simp [vecCast_apply, reluVec_apply]

private theorem candMLPLayer_two_mul_succ {L : ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (M : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    {k : ℕ} (hk : k + 1 ≤ L) (x : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ) :
    candMLPLayer M (2 * (k + 1)) (by omega) x =
      let pre := (M ⟨2 * k + 1, by omega⟩) *ᵥ
        reluVec ((M ⟨2 * k, by omega⟩) *ᵥ candMLPLayer M (2 * k) (by omega) x)
      if k + 1 = L then pre else reluVec pre := by
  have hstep1 : candMLPLayer M (2 * k + 1) (by omega) x =
      reluVec ((M ⟨2 * k, by omega⟩) *ᵥ candMLPLayer M (2 * k) (by omega) x) := by
    rw [candMLPLayer_succ]; exact ite_eq_right (fun h ↦ by omega)
  have hstep2 : candMLPLayer M (2 * (k + 1)) (by omega) x =
      let pre := (M ⟨2 * k + 1, by omega⟩) *ᵥ candMLPLayer M (2 * k + 1) (by omega) x
      if 2 * k + 2 = 2 * L then pre else reluVec pre := by
    change candMLPLayer M ((2 * k + 1) + 1) (by omega) x = _; rw [candMLPLayer_succ]
  rw [hstep2, hstep1]
  have heq : (2 * k + 2 = 2 * L) ↔ (k + 1 = L) := by omega
  simp only [heq]

private theorem dep_matrix_cast {L : ℕ} {α : Type*} {r c : Fin L → ℕ}
    (M : ∀ ℓ : Fin L, Matrix (Fin (r ℓ)) (Fin (c ℓ)) α) {ℓ₁ ℓ₂ : Fin L} (h : ℓ₁ = ℓ₂)
    {nr nc : ℕ} (hr : nr = r ℓ₁) (hc : nc = c ℓ₁) (i : Fin nr) (j : Fin nc) :
    M ℓ₁ (i.cast hr) (j.cast hc) =
      M ℓ₂ (i.cast (hr.trans (congrArg r h))) (j.cast (hc.trans (congrArg c h))) := by
  subst h; rfl

private def assembleMasks {L : ℕ} {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (Sℓ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) Bool)
    (Bℓ : ∀ ℓ : Fin L, Matrix (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (Fin (d ℓ.castSucc)) Bool)
    (m : Fin (2 * L)) : Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) Bool :=
  let ℓ : Fin L := ⟨m.1 / 2, by omega⟩
  if hpar : m.1 % 2 = 0 then
    have h1 : dHat m.succ = dHat ⟨2 * ℓ.1 + 1, by omega⟩ := by
      congr 1; ext; simp [ℓ]; omega
    have h0 : dHat m.castSucc = d ℓ.castSucc :=
      (congrArg dHat (Fin.ext (by simp [ℓ]; omega))).trans (hd_even ℓ.castSucc)
    Matrix.of fun r c ↦ Bℓ ℓ (r.cast h1) (c.cast h0)
  else
    have h2 : dHat m.succ = d ℓ.succ :=
      (congrArg dHat (Fin.ext (by simp [ℓ]; omega))).trans (hd_even ℓ.succ)
    have h1 : dHat m.castSucc = dHat ⟨2 * ℓ.1 + 1, by omega⟩ := by
      congr 1; ext; simp [ℓ]; omega
    Matrix.of fun r c ↦ Sℓ ℓ (r.cast h2) (c.cast h1)

private def assemblePerturbs {L : ℕ} {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (Yℓ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) ℝ)
    (m : Fin (2 * L)) : Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ :=
  if hpar : m.1 % 2 = 0 then 0
  else
    let ℓ : Fin L := ⟨m.1 / 2, by omega⟩
    have h2 : dHat m.succ = d ℓ.succ :=
      (congrArg dHat (Fin.ext (by simp [ℓ]; omega))).trans (hd_even ℓ.succ)
    have h1 : dHat m.castSucc = dHat ⟨2 * ℓ.1 + 1, by omega⟩ := by
      congr 1; ext; simp [ℓ]; omega
    Matrix.of fun r c ↦ Yℓ ℓ (r.cast h2) (c.cast h1)

private theorem assembleMasks_even {L : ℕ} {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (Sℓ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) Bool)
    (Bℓ : ∀ ℓ : Fin L, Matrix (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (Fin (d ℓ.castSucc)) Bool)
    (ℓ : Fin L) (r : Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (c : Fin (dHat ⟨2 * ℓ.1, by omega⟩)) :
    assembleMasks hd_even Sℓ Bℓ ⟨2 * ℓ.1, by omega⟩ r c =
      Bℓ ℓ r (c.cast (hd_even ℓ.castSucc)) := by
  have hpar : (⟨2 * ℓ.1, by omega⟩ : Fin (2 * L)).1 % 2 = 0 := Nat.mul_mod_right 2 ℓ.1
  dsimp only [assembleMasks]; simp only [hpar, ↓reduceDIte, Matrix.of_apply]
  simpa using dep_matrix_cast Bℓ (Fin.ext (by simp) : (⟨2 * ℓ.1 / 2, by omega⟩ : Fin L) = ℓ)
    _ _ r c

private theorem assembleMasks_odd {L : ℕ} {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (Sℓ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) Bool)
    (Bℓ : ∀ ℓ : Fin L, Matrix (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (Fin (d ℓ.castSucc)) Bool)
    (ℓ : Fin L) (i : Fin (d ℓ.succ)) (r : Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) :
    assembleMasks hd_even Sℓ Bℓ ⟨2 * ℓ.1 + 1, by omega⟩ (i.cast (hd_even ℓ.succ).symm) r =
      Sℓ ℓ i r := by
  have hpar : ¬((⟨2 * ℓ.1 + 1, by omega⟩ : Fin (2 * L)).1 % 2 = 0) := by dsimp; omega
  dsimp only [assembleMasks]; simp only [hpar, ↓reduceDIte, Matrix.of_apply, Fin.cast_cast]
  simpa using dep_matrix_cast Sℓ
    (Fin.ext (by dsimp; omega) : (⟨(2 * ℓ.1 + 1) / 2, by omega⟩ : Fin L) = ℓ) _ _ i r

private theorem assemblePerturbs_even {L : ℕ} {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (Yℓ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) ℝ)
    (ℓ : Fin L) : assemblePerturbs hd_even Yℓ ⟨2 * ℓ.1, by omega⟩ = 0 := by
  have hpar : (⟨2 * ℓ.1, by omega⟩ : Fin (2 * L)).1 % 2 = 0 := Nat.mul_mod_right 2 ℓ.1
  dsimp only [assemblePerturbs]; simp only [hpar, ↓reduceDIte]

private theorem assemblePerturbs_odd {L : ℕ} {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (Yℓ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) ℝ)
    (ℓ : Fin L) (i : Fin (d ℓ.succ)) (r : Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) :
    assemblePerturbs hd_even Yℓ ⟨2 * ℓ.1 + 1, by omega⟩ (i.cast (hd_even ℓ.succ).symm) r =
      Yℓ ℓ i r := by
  have hpar : ¬((⟨2 * ℓ.1 + 1, by omega⟩ : Fin (2 * L)).1 % 2 = 0) := by dsimp; omega
  dsimp only [assemblePerturbs]; simp only [hpar, ↓reduceDIte, Matrix.of_apply, Fin.cast_cast]
  simpa using dep_matrix_cast Yℓ
    (Fin.ext (by dsimp; omega) : (⟨(2 * ℓ.1 + 1) / 2, by omega⟩ : Fin L) = ℓ) _ _ i r

private theorem assemblePerturbs_feasible {L : ℕ} {d : Fin (L + 1) → ℕ}
    {dHat : Fin (2 * L + 1) → ℕ}
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (Yℓ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hYℓ_max : ∀ ℓ : Fin L, matMaxNorm (Yℓ ℓ) ≤ ε) :
    PerturbFeasible ε (assemblePerturbs hd_even Yℓ) := by
  rw [perturbFeasible_iff]
  intro ℓ
  refine ⟨by rw [assemblePerturbs_even hd_even Yℓ ℓ, matMaxNorm_zero], ?_⟩
  have hpar : ¬((⟨2 * ℓ.1 + 1, by omega⟩ : Fin (2 * L)).1 % 2 = 0) := by dsimp; omega
  refine (matMaxNorm_le_iff hε).mpr fun r c ↦ ?_
  dsimp only [assemblePerturbs]; simp only [hpar, ↓reduceDIte, Matrix.of_apply]
  exact (abs_entry_le_matMaxNorm (Yℓ _) _ _).trans (hYℓ_max _)

private theorem assemble_step_rel {L : ℕ} {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (U : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    (Sℓ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) Bool)
    (Bℓ : ∀ ℓ : Fin L, Matrix (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (Fin (d ℓ.castSucc)) Bool)
    (Yℓ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) ℝ)
    (k : ℕ) (hk : k + 1 ≤ L) (v : Fin (dHat ⟨2 * k, by omega⟩) → ℝ) :
    let ℓ : Fin L := ⟨k, hk⟩
    let S := assembleMasks hd_even Sℓ Bℓ
    let Y := assemblePerturbs hd_even Yℓ
    vecCast (hd_even ℓ.succ)
      ((applyMaskPerturb (S ⟨2 * k + 1, by omega⟩)
          (U ⟨2 * k + 1, by omega⟩) (Y ⟨2 * k + 1, by omega⟩)) *ᵥ
        reluVec ((applyMaskPerturb (S ⟨2 * k, by omega⟩)
          (U ⟨2 * k, by omega⟩) (Y ⟨2 * k, by omega⟩)) *ᵥ v)) =
      prunedTwoLayerLayer (blockInputMat U hd_even ℓ) (blockOutputMat U hd_even ℓ)
        (Sℓ ℓ) (Bℓ ℓ) (Yℓ ℓ) (vecCast (hd_even ℓ.castSucc) v) := by
  let ℓ : Fin L := ⟨k, hk⟩
  ext i
  rw [vecCast_apply, prunedTwoLayerLayer_def]
  simp only [mulVec_apply, dotProduct, Matrix.row_apply, reluVec_apply, applyMaskPerturb_apply,
    blockInputMat_apply, blockOutputMat_apply, Matrix.zero_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hS1 := assembleMasks_odd hd_even Sℓ Bℓ ℓ i r
  have hY1 := assemblePerturbs_odd hd_even Yℓ ℓ i r
  have hinner :
      (∑ c : Fin (dHat ⟨2 * k, by omega⟩),
        maskVal (assembleMasks hd_even Sℓ Bℓ ⟨2 * k, by omega⟩ r c) *
          (U ⟨2 * k, by omega⟩ r c + assemblePerturbs hd_even Yℓ ⟨2 * k, by omega⟩ r c) * v c) =
      ∑ c' : Fin (d ℓ.castSucc),
        maskVal (Bℓ ℓ r c') *
          (U ⟨2 * ℓ.1, by omega⟩ r (c'.cast (hd_even ℓ.castSucc).symm) + 0) *
          vecCast (hd_even ℓ.castSucc) v c' := by
    refine Fintype.sum_equiv (finCongr (hd_even ℓ.castSucc)) _ _ fun c ↦ ?_
    rw [assembleMasks_even hd_even Sℓ Bℓ ℓ r c, assemblePerturbs_even hd_even Yℓ ℓ,
      Matrix.zero_apply, vecCast_apply]
    rfl
  exact congrArg₂ (· * ·) (by rw [hS1, hY1]) (congrArg relu hinner)

private theorem strong_lth_of_layer_approx_core {L : ℕ} (hL : 1 ≤ L)
    {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
    (U : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    (vNorm : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ)
    (hv_nonneg : ∀ {n} (v : Fin n → ℝ), 0 ≤ vNorm v)
    (hv_zero : ∀ {n}, vNorm (0 : Fin n → ℝ) = 0)
    (hv_eq0 : ∀ {n} (v : Fin n → ℝ), vNorm v = 0 → v = 0)
    (hv_add : ∀ {n} (u v : Fin n → ℝ), vNorm (u + v) ≤ vNorm u + vNorm v)
    (hv_sub : ∀ {n} (u v : Fin n → ℝ), vNorm (u - v) ≤ vNorm u + vNorm v)
    (hv_smul : ∀ {n} (c : ℝ) (v : Fin n → ℝ), vNorm (c • v) = |c| * vNorm v)
    (hv_relu : ∀ {n} (v : Fin n → ℝ), vNorm (reluVec v) ≤ vNorm v)
    (hv_relu_sub : ∀ {n} (u v : Fin n → ℝ), vNorm (reluVec u - reluVec v) ≤ vNorm (u - v))
    {ε η : ℝ} (hε : 0 ≤ ε) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hW_op : ∀ (ℓ : Fin L) (v : Fin (d ℓ.castSucc) → ℝ), vNorm ((W ℓ) *ᵥ v) ≤ vNorm v)
    (hLayer : ∀ ℓ : Fin L,
      ∃ (Sℓ : Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) Bool)
        (Bℓ : Matrix (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (Fin (d ℓ.castSucc)) Bool)
        (Yℓ : Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) ℝ),
        matMaxNorm Yℓ ≤ ε ∧
        ∀ v : Fin (d ℓ.castSucc) → ℝ, vNorm v ≤ 1 →
          vNorm ((W ℓ) *ᵥ v - prunedTwoLayerLayer (blockInputMat U hd_even ℓ)
            (blockOutputMat U hd_even ℓ) Sℓ Bℓ Yℓ v) ≤ η / (2 * L)) :
    ∃ (S : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) Bool)
      (Y : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ),
      PerturbFeasible ε Y ∧
      ∀ x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ, vNorm x ≤ 1 →
        vNorm (targetMLP W x - vecCast (hd_even ⟨L, Nat.lt_succ_self L⟩)
          (prunedPerturbedMLP U S Y (vecCast (hd_even ⟨0, Nat.zero_lt_succ L⟩).symm x))) < η := by
  classical
  let Sℓ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) Bool :=
    fun ℓ ↦ Classical.choose (hLayer ℓ)
  let Bℓ : ∀ ℓ : Fin L, Matrix (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (Fin (d ℓ.castSucc)) Bool :=
    fun ℓ ↦ Classical.choose (Classical.choose_spec (hLayer ℓ))
  let Yℓ : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) ℝ :=
    fun ℓ ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hLayer ℓ)))
  have hYℓ_max : ∀ ℓ : Fin L, matMaxNorm (Yℓ ℓ) ≤ ε :=
    fun ℓ ↦ (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hLayer ℓ)))).1
  have hBlock_err : ∀ ℓ : Fin L, ∀ v : Fin (d ℓ.castSucc) → ℝ, vNorm v ≤ 1 →
      vNorm ((W ℓ) *ᵥ v - prunedTwoLayerLayer (blockInputMat U hd_even ℓ)
        (blockOutputMat U hd_even ℓ) (Sℓ ℓ) (Bℓ ℓ) (Yℓ ℓ) v) ≤ η / (2 * L) :=
    fun ℓ ↦ (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hLayer ℓ)))).2
  let S := assembleMasks hd_even Sℓ Bℓ
  let Y := assemblePerturbs hd_even Yℓ
  refine ⟨S, Y, assemblePerturbs_feasible hd_even Yℓ hε hYℓ_max, fun x hx ↦ ?_⟩
  let δ : ℝ := η / (2 * L)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hblock_hom : ∀ (ℓ : Fin L) (v : Fin (d ℓ.castSucc) → ℝ),
      vNorm ((W ℓ) *ᵥ v - prunedTwoLayerLayer (blockInputMat U hd_even ℓ)
        (blockOutputMat U hd_even ℓ) (Sℓ ℓ) (Bℓ ℓ) (Yℓ ℓ) v) ≤ δ * vNorm v := fun ℓ v ↦ by
    rcases le_or_gt (vNorm v) 0 with hv0 | hv_pos
    · have hv_zero' : v = 0 := hv_eq0 v (le_antisymm hv0 (hv_nonneg v))
      simp only [hv_zero', mulVec_zero, prunedTwoLayerLayer_zero, sub_self, hv_zero,
        mul_zero, le_rfl]
    · have hunit : vNorm ((vNorm v)⁻¹ • v) ≤ 1 := by
        rw [hv_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
      have hhom := prunedTwoLayerLayer_smul_nonneg (blockInputMat U hd_even ℓ)
        (blockOutputMat U hd_even ℓ) (Sℓ ℓ) (Bℓ ℓ) (Yℓ ℓ) hv_pos.le ((vNorm v)⁻¹ • v)
      have hsmul : (W ℓ) *ᵥ v - prunedTwoLayerLayer (blockInputMat U hd_even ℓ)
            (blockOutputMat U hd_even ℓ) (Sℓ ℓ) (Bℓ ℓ) (Yℓ ℓ) v =
          vNorm v • ((W ℓ) *ᵥ ((vNorm v)⁻¹ • v) - prunedTwoLayerLayer (blockInputMat U hd_even ℓ)
            (blockOutputMat U hd_even ℓ) (Sℓ ℓ) (Bℓ ℓ) (Yℓ ℓ) ((vNorm v)⁻¹ • v)) := by
        simp only [smul_sub, mulVec_smul, ← hhom, smul_inv_smul₀ hv_pos.ne']
      rw [hsmul, hv_smul, abs_of_pos hv_pos]
      exact (mul_le_mul_of_nonneg_left (hBlock_err ℓ _ hunit) hv_pos.le).trans_eq (mul_comm _ _)
  let x₀ : Fin (dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩) → ℝ :=
    vecCast (hd_even ⟨0, Nat.zero_lt_succ L⟩).symm x
  have hind : ∀ (k : ℕ) (hk : k ≤ L),
      vNorm (vecCast (hd_even ⟨k, Nat.lt_succ_of_le hk⟩)
        (prunedPerturbedMLPLayer U S Y (2 * k) (by omega) x₀)) ≤ (1 + δ) ^ k ∧
      vNorm (targetMLPLayer W k hk x - vecCast (hd_even ⟨k, Nat.lt_succ_of_le hk⟩)
        (prunedPerturbedMLPLayer U S Y (2 * k) (by omega) x₀)) ≤ (1 + δ) ^ k - 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have huHat0 : vecCast (hd_even ⟨0, Nat.lt_succ_of_le hk⟩)
          (prunedPerturbedMLPLayer U S Y (2 * 0) (by omega) x₀) = x := by
        ext i; rw [vecCast_apply, prunedPerturbedMLPLayer_def]
        change candMLPLayer _ 0 _ x₀ _ = x i
        rw [candMLPLayer_zero]; dsimp only [x₀]; rw [vecCast_apply]; rfl
      rw [targetMLPLayer_zero, huHat0, sub_self, hv_zero, pow_zero, sub_self]; exact ⟨hx, le_rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih_norm, ih_err⟩ := ih (Nat.le_of_lt hk)
      let ℓ : Fin L := ⟨k, hk⟩
      let uPrev : Fin (d ℓ.castSucc) → ℝ := targetMLPLayer W k (Nat.le_of_lt hk) x
      let uHatPrev : Fin (d ℓ.castSucc) → ℝ := vecCast (hd_even ℓ.castSucc)
        (prunedPerturbedMLPLayer U S Y (2 * k) (by omega) x₀)
      let gBlock : Fin (d ℓ.succ) → ℝ := prunedTwoLayerLayer (blockInputMat U hd_even ℓ)
        (blockOutputMat U hd_even ℓ) (Sℓ ℓ) (Bℓ ℓ) (Yℓ ℓ) uHatPrev
      have hcand_step : vecCast (hd_even ⟨k + 1, Nat.lt_succ_of_le hk⟩)
          (prunedPerturbedMLPLayer U S Y (2 * (k + 1)) (by omega) x₀) =
          if k + 1 = L then gBlock else reluVec gBlock := by
        rw [prunedPerturbedMLPLayer_def,
          candMLPLayer_two_mul_succ (fun m ↦ applyMaskPerturb (S m) (U m) (Y m)) hk x₀]
        have hstep_eq := assemble_step_rel hd_even U Sℓ Bℓ Yℓ k hk
          (prunedPerturbedMLPLayer U S Y (2 * k) (by omega) x₀)
        nth_rw 1 [prunedPerturbedMLPLayer_def] at hstep_eq
        dsimp only; split_ifs
        · exact hstep_eq
        · rw [vecCast_reluVec]; exact congrArg reluVec hstep_eq
      have hg_err : vNorm ((W ℓ) *ᵥ uHatPrev - gBlock) ≤ δ * (1 + δ) ^ k :=
        (hblock_hom ℓ uHatPrev).trans (mul_le_mul_of_nonneg_left ih_norm hδ_nonneg)
      have hg_norm : vNorm gBlock ≤ (1 + δ) ^ (k + 1) := by
        have hsub : gBlock = (W ℓ) *ᵥ uHatPrev - ((W ℓ) *ᵥ uHatPrev - gBlock) := by ring
        calc vNorm gBlock
            = vNorm ((W ℓ) *ᵥ uHatPrev - ((W ℓ) *ᵥ uHatPrev - gBlock)) := by rw [← hsub]
          _ ≤ vNorm ((W ℓ) *ᵥ uHatPrev) + vNorm ((W ℓ) *ᵥ uHatPrev - gBlock) := hv_sub _ _
          _ ≤ vNorm uHatPrev + δ * (1 + δ) ^ k := add_le_add (hW_op ℓ uHatPrev) hg_err
          _ ≤ (1 + δ) ^ k + δ * (1 + δ) ^ k := add_le_add ih_norm le_rfl
          _ = (1 + δ) ^ (k + 1) := by ring
      have hpre_err : vNorm ((W ℓ) *ᵥ uPrev - gBlock) ≤ (1 + δ) ^ (k + 1) - 1 := by
        have hsplit : (W ℓ) *ᵥ uPrev - gBlock =
            (W ℓ) *ᵥ (uPrev - uHatPrev) + ((W ℓ) *ᵥ uHatPrev - gBlock) := by rw [mulVec_sub]; ring
        calc vNorm ((W ℓ) *ᵥ uPrev - gBlock)
            ≤ vNorm ((W ℓ) *ᵥ (uPrev - uHatPrev)) + vNorm ((W ℓ) *ᵥ uHatPrev - gBlock) := by
              rw [hsplit]; exact hv_add _ _
          _ ≤ vNorm (uPrev - uHatPrev) + δ * (1 + δ) ^ k :=
              add_le_add (hW_op ℓ (uPrev - uHatPrev)) hg_err
          _ ≤ ((1 + δ) ^ k - 1) + δ * (1 + δ) ^ k := add_le_add ih_err le_rfl
          _ = (1 + δ) ^ (k + 1) - 1 := by ring
      rw [targetMLPLayer_succ W hk x, hcand_step]
      split_ifs
      · exact ⟨hg_norm, hpre_err⟩
      · exact ⟨(hv_relu gBlock).trans hg_norm, (hv_relu_sub ((W ℓ) *ᵥ uPrev) gBlock).trans hpre_err⟩
  rw [targetMLP_def, prunedPerturbedMLP_def]
  exact (hind L le_rfl).2.trans_lt (one_add_div_pow_sub_one_lt hL hη0 hη1)

/-- Deterministic deep-network approximation in $\ell_\infty$ norm from layerwise approximations. -/
theorem strong_lth_of_layer_approx {L : ℕ} (hL : 1 ≤ L)
    {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
    (U : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη0 : 0 < η) (hη1 : η ≤ 1) (hW : TargetAssump W)
    (hLayer : ∀ ℓ : Fin L,
      ∃ (Sℓ : Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) Bool)
        (Bℓ : Matrix (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (Fin (d ℓ.castSucc)) Bool)
        (Yℓ : Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) ℝ),
        matMaxNorm Yℓ ≤ ε ∧
        ∀ v : Fin (d ℓ.castSucc) → ℝ, vecInfNorm v ≤ 1 →
          vecInfNorm ((W ℓ) *ᵥ v - prunedTwoLayerLayer (blockInputMat U hd_even ℓ)
            (blockOutputMat U hd_even ℓ) Sℓ Bℓ Yℓ v) ≤ η / (2 * L)) :
    ∃ (S : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) Bool)
      (Y : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ),
      PerturbFeasible ε Y ∧
      ∀ x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ, vecInfNorm x ≤ 1 →
        vecInfNorm (targetMLP W x - vecCast (hd_even ⟨L, Nat.lt_succ_self L⟩)
          (prunedPerturbedMLP U S Y (vecCast (hd_even ⟨0, Nat.zero_lt_succ L⟩).symm x))) < η :=
  strong_lth_of_layer_approx_core hL hd_even W U (fun v ↦ vecInfNorm v)
    vecInfNorm_nonneg vecInfNorm_zero
    (fun v hv ↦ by ext i; exact abs_nonpos_iff.mp (hv ▸ abs_apply_le_vecInfNorm v i))
    vecInfNorm_add_le vecInfNorm_sub_le vecInfNorm_smul vecInfNorm_reluVec_le
    vecInfNorm_reluVec_sub_le hε hη0 hη1
    (fun ℓ v ↦ (vecInfNorm_mulVec_le (W ℓ) v).trans
      ((mul_le_mul_of_nonneg_right ((targetAssump_iff W).mp hW ℓ).1
        (vecInfNorm_nonneg v)).trans_eq (one_mul _)))
    hLayer

/-- Deterministic deep-network approximation in Euclidean ($\ell_2$) norm from layerwise
approximations. -/
theorem strong_lth_twoNorm_of_layer_approx {L : ℕ} (hL : 1 ≤ L)
    {d : Fin (L + 1) → ℕ} {dHat : Fin (2 * L + 1) → ℕ}
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
    (U : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη0 : 0 < η) (hη1 : η ≤ 1) (hW : TargetTwoNormAssump W)
    (hLayer : ∀ ℓ : Fin L,
      ∃ (Sℓ : Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) Bool)
        (Bℓ : Matrix (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) (Fin (d ℓ.castSucc)) Bool)
        (Yℓ : Matrix (Fin (d ℓ.succ)) (Fin (dHat ⟨2 * ℓ.1 + 1, by omega⟩)) ℝ),
        matMaxNorm Yℓ ≤ ε ∧
        ∀ v : Fin (d ℓ.castSucc) → ℝ, vecTwoNorm v ≤ 1 →
          vecTwoNorm ((W ℓ) *ᵥ v - prunedTwoLayerLayer (blockInputMat U hd_even ℓ)
            (blockOutputMat U hd_even ℓ) Sℓ Bℓ Yℓ v) ≤ η / (2 * L)) :
    ∃ (S : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) Bool)
      (Y : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ),
      PerturbFeasible ε Y ∧
      ∀ x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ, vecTwoNorm x ≤ 1 →
        vecTwoNorm (targetMLP W x - vecCast (hd_even ⟨L, Nat.lt_succ_self L⟩)
          (prunedPerturbedMLP U S Y (vecCast (hd_even ⟨0, Nat.zero_lt_succ L⟩).symm x))) < η :=
  strong_lth_of_layer_approx_core hL hd_even W U (fun v ↦ vecTwoNorm v)
    vecTwoNorm_nonneg vecTwoNorm_zero (fun v hv ↦ (vecTwoNorm_eq_zero_iff v).mp hv)
    vecTwoNorm_add_le vecTwoNorm_sub_le vecTwoNorm_smul vecTwoNorm_reluVec_le
    vecTwoNorm_reluVec_sub_le hε hη0 hη1 (fun ℓ ↦ ((targetTwoNormAssump_iff W).mp hW ℓ).1) hLayer

private theorem reindex_prunedTwoLayerLayer {d₁ d₂ k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (U : Matrix (Fin k₁) (Fin d₁) ℝ) (V : Matrix (Fin d₂) (Fin k₁) ℝ)
    (S0 : Matrix (Fin d₂) (Fin k₂) Bool) (B0 : Matrix (Fin k₂) (Fin d₁) Bool)
    (Y0 : Matrix (Fin d₂) (Fin k₂) ℝ) (v : Fin d₁ → ℝ) :
    prunedTwoLayerLayer U V (Matrix.of fun r c ↦ S0 r (c.cast hk))
      (Matrix.of fun r c ↦ B0 (r.cast hk) c) (Matrix.of fun r c ↦ Y0 r (c.cast hk)) v =
    prunedTwoLayerLayer (Matrix.of fun r c ↦ U (r.cast hk.symm) c)
      (Matrix.of fun r c ↦ V r (c.cast hk.symm)) S0 B0 Y0 v := by
  ext i
  rw [prunedTwoLayerLayer_def, prunedTwoLayerLayer_def]
  simp only [mulVec_apply, dotProduct, Matrix.row_apply, reluVec_apply, applyMaskPerturb_apply,
    Matrix.of_apply]
  rw [Fintype.sum_equiv (finCongr hk).symm]; intro r; rfl

private theorem candInit_blockInputMat_eq {L : ℕ} {d : Fin (L + 1) → ℕ} {m : Fin L → ℕ}
    {dHat : Fin (2 * L + 1) → ℕ}
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (hd_odd : ∀ ℓ : Fin L, dHat ⟨2 * ℓ.1 + 1, by omega⟩ = 2 * (d ℓ.castSucc * m ℓ))
    {U : ∀ p : Fin (2 * L), Matrix (Fin (dHat p.succ)) (Fin (dHat p.castSucc)) ℝ}
    (hCand : CandInitAssump U) (ℓ : Fin L)
    (h : Fin (2 * (d ℓ.castSucc * m ℓ))) (j : Fin (d ℓ.castSucc)) :
    (Matrix.of fun r c ↦ blockInputMat U hd_even ℓ (r.cast (hd_odd ℓ).symm) c) h j =
      if h.1 < d ℓ.castSucc * m ℓ then 1 else -1 := by
  simp only [Matrix.of_apply, blockInputMat_apply]
  rw [((candInitAssump_iff U).mp hCand ℓ).1 _ _]
  simp only [Fin.val_cast, hd_odd ℓ]
  have hcmp : (2 * h.1 < 2 * (d ℓ.castSucc * m ℓ)) ↔ (h.1 < d ℓ.castSucc * m ℓ) := by omega
  simp only [hcmp]

/-- End-to-end deterministic deep-network approximation in $\ell_\infty$ norm directly from
blockwise $\varepsilon$-perturbed subset-sum approximations with exact hidden widths
`2 * (d ℓ.castSucc * m ℓ)`. -/
theorem strong_lth_of_block_approx {L : ℕ} (hL : 1 ≤ L)
    (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ) (dHat : Fin (2 * L + 1) → ℕ)
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (hd_odd : ∀ ℓ : Fin L, dHat ⟨2 * ℓ.1 + 1, by omega⟩ = 2 * (d ℓ.castSucc * m ℓ))
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
    (U : ∀ p : Fin (2 * L), Matrix (Fin (dHat p.succ)) (Fin (dHat p.castSucc)) ℝ)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hW : TargetAssump W) (hCand : CandInitAssump U)
    (hBlock : ∀ (ℓ : Fin L) (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) (z : ℝ),
      z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      let Vℓ : Matrix (Fin (d ℓ.succ)) (Fin (2 * (d ℓ.castSucc * m ℓ))) ℝ :=
        Matrix.of fun r c ↦ blockOutputMat U hd_even ℓ r (c.cast (hd_odd ℓ).symm)
      HasPerturbedSubsetApprox (blockPos Vℓ i j) ε
        ((η / (2 * L)) / (2 * d ℓ.castSucc * d ℓ.succ)) z ∧
      HasPerturbedSubsetApprox (blockNeg Vℓ i j) ε
        ((η / (2 * L)) / (2 * d ℓ.castSucc * d ℓ.succ)) z) :
    ∃ (S : ∀ p : Fin (2 * L), Matrix (Fin (dHat p.succ)) (Fin (dHat p.castSucc)) Bool)
      (Y : ∀ p : Fin (2 * L), Matrix (Fin (dHat p.succ)) (Fin (dHat p.castSucc)) ℝ),
      PerturbFeasible ε Y ∧
      ∀ x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ, vecInfNorm x ≤ 1 →
        vecInfNorm (targetMLP W x - vecCast (hd_even ⟨L, Nat.lt_succ_self L⟩)
          (prunedPerturbedMLP U S Y (vecCast (hd_even ⟨0, Nat.zero_lt_succ L⟩).symm x))) < η := by
  refine strong_lth_of_layer_approx hL hd_even W U hε hη0 hη1 hW (fun ℓ ↦ ?_)
  obtain ⟨S0, B0, Y0, hY0, herr⟩ := single_layer_vecInfNorm_of_block_approx
    (Matrix.of fun r c ↦ blockInputMat U hd_even ℓ (r.cast (hd_odd ℓ).symm) c)
    (Matrix.of fun r c ↦ blockOutputMat U hd_even ℓ r (c.cast (hd_odd ℓ).symm))
    (W ℓ) hε (by positivity) (candInit_blockInputMat_eq hd_even hd_odd hCand ℓ)
    (((targetAssump_iff W).mp hW ℓ).2) (fun i j z hz ↦ hBlock ℓ i j z hz)
  refine ⟨Matrix.of fun r c ↦ S0 r (c.cast (hd_odd ℓ)),
    Matrix.of fun r c ↦ B0 (r.cast (hd_odd ℓ)) c,
    Matrix.of fun r c ↦ Y0 r (c.cast (hd_odd ℓ)),
    (matMaxNorm_le_iff hε).mpr fun r c ↦
      (abs_entry_le_matMaxNorm Y0 r (c.cast (hd_odd ℓ))).trans hY0,
    fun v hv ↦ by rw [reindex_prunedTwoLayerLayer (hd_odd ℓ)]; exact (herr v hv).le⟩

/-- End-to-end deterministic deep-network approximation in Euclidean ($\ell_2$) norm directly from
blockwise $\varepsilon$-perturbed subset-sum approximations with exact hidden widths
`2 * (d ℓ.castSucc * m ℓ)`. -/
theorem strong_lth_twoNorm_of_block_approx {L : ℕ} (hL : 1 ≤ L)
    (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ) (dHat : Fin (2 * L + 1) → ℕ)
    (hd_even : ∀ ℓ : Fin (L + 1), dHat ⟨2 * ℓ.1, by omega⟩ = d ℓ)
    (hd_odd : ∀ ℓ : Fin L, dHat ⟨2 * ℓ.1 + 1, by omega⟩ = 2 * (d ℓ.castSucc * m ℓ))
    (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
    (U : ∀ p : Fin (2 * L), Matrix (Fin (dHat p.succ)) (Fin (dHat p.castSucc)) ℝ)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hW : TargetTwoNormAssump W) (hCand : CandInitAssump U)
    (hBlock : ∀ (ℓ : Fin L) (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) (z : ℝ),
      z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      let Vℓ : Matrix (Fin (d ℓ.succ)) (Fin (2 * (d ℓ.castSucc * m ℓ))) ℝ :=
        Matrix.of fun r c ↦ blockOutputMat U hd_even ℓ r (c.cast (hd_odd ℓ).symm)
      HasPerturbedSubsetApprox (blockPos Vℓ i j) ε
        ((η / (2 * L)) / (2 * d ℓ.castSucc * d ℓ.succ)) z ∧
      HasPerturbedSubsetApprox (blockNeg Vℓ i j) ε
        ((η / (2 * L)) / (2 * d ℓ.castSucc * d ℓ.succ)) z) :
    ∃ (S : ∀ p : Fin (2 * L), Matrix (Fin (dHat p.succ)) (Fin (dHat p.castSucc)) Bool)
      (Y : ∀ p : Fin (2 * L), Matrix (Fin (dHat p.succ)) (Fin (dHat p.castSucc)) ℝ),
      PerturbFeasible ε Y ∧
      ∀ x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ, vecTwoNorm x ≤ 1 →
        vecTwoNorm (targetMLP W x - vecCast (hd_even ⟨L, Nat.lt_succ_self L⟩)
          (prunedPerturbedMLP U S Y (vecCast (hd_even ⟨0, Nat.zero_lt_succ L⟩).symm x))) < η := by
  refine strong_lth_twoNorm_of_layer_approx hL hd_even W U hε hη0 hη1 hW (fun ℓ ↦ ?_)
  obtain ⟨S0, B0, Y0, hY0, herr⟩ := single_layer_vecTwoNorm_of_block_approx
    (Matrix.of fun r c ↦ blockInputMat U hd_even ℓ (r.cast (hd_odd ℓ).symm) c)
    (Matrix.of fun r c ↦ blockOutputMat U hd_even ℓ r (c.cast (hd_odd ℓ).symm))
    (W ℓ) hε (by positivity) (candInit_blockInputMat_eq hd_even hd_odd hCand ℓ)
    (((targetTwoNormAssump_iff W).mp hW ℓ).2) (fun i j z hz ↦ hBlock ℓ i j z hz)
  refine ⟨Matrix.of fun r c ↦ S0 r (c.cast (hd_odd ℓ)),
    Matrix.of fun r c ↦ B0 (r.cast (hd_odd ℓ)) c,
    Matrix.of fun r c ↦ Y0 r (c.cast (hd_odd ℓ)),
    (matMaxNorm_le_iff hε).mpr fun r c ↦
      (abs_entry_le_matMaxNorm Y0 r (c.cast (hd_odd ℓ))).trans hY0,
    fun v hv ↦ by
      rw [reindex_prunedTwoLayerLayer (hd_odd ℓ)]
      exact (herr v ((vecInfNorm_le_vecTwoNorm v).trans hv)).le⟩

end DeepNetworkApprox

/-! ### Concrete non-degenerate multi-layer ReLU MLP witness -/

section NondegeneracyWitness

/-- Target widths `[2, 2, 1]` for a genuine $2$-layer ReLU MLP witness. -/
abbrev witnessTargetWidths : Fin 3 → ℕ
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1

/-- Candidate widths `[2, 4, 2, 4, 1]` for a $4$-layer candidate MLP (`2 * (2 * 1) = 4`). -/
abbrev witnessCandWidths : Fin 5 → ℕ
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 1

private noncomputable def witnessW0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 1 then -1 / 2 else 1 / 2

private noncomputable def witnessW1 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j.1 = 0 then 1 / 2 else -1 / 2

private def witnessU0 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i.1 < 2 then 1 else -1

private noncomputable def witnessU1 : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then
      if j.1 = 0 then 1 / 4 else if j.1 = 1 then 3 / 4 else if j.1 = 2 then -1 / 4 else -3 / 4
    else
      if j.1 = 0 then 3 / 4 else if j.1 = 1 then -1 / 4 else if j.1 = 2 then -3 / 4 else 1 / 4

private noncomputable def witnessU3 : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ j ↦ if j.1 = 0 ∨ j.1 = 3 then 1 / 4 else -1 / 4

private def witnessB0 : Matrix (Fin 4) (Fin 2) Bool :=
  Matrix.of fun i j ↦ decide (i.1 % 2 = j.1)

private noncomputable def witnessY1 : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 ∨ j.1 = 3 then 1 / 4 else -1 / 4)
    else (if j.1 < 2 then -1 / 4 else 1 / 4)

private noncomputable def witnessY3 : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ j ↦ if j.1 = 0 ∨ j.1 = 3 then 1 / 4 else -1 / 4

/-- Nontrivial target weights for `witnessTargetWidths`. -/
noncomputable def witnessW :
    ∀ ℓ : Fin 2, Matrix (Fin (witnessTargetWidths ℓ.succ))
      (Fin (witnessTargetWidths ℓ.castSucc)) ℝ
  | ⟨0, _⟩ => witnessW0 | ⟨1, _⟩ => witnessW1

/-- Candidate initialization weights for `witnessCandWidths` satisfying `CandInitAssump`. -/
noncomputable def witnessU :
    ∀ m : Fin 4, Matrix (Fin (witnessCandWidths m.succ))
      (Fin (witnessCandWidths m.castSucc)) ℝ
  | ⟨0, _⟩ => witnessU0 | ⟨1, _⟩ => witnessU1 | ⟨2, _⟩ => witnessU0 | ⟨3, _⟩ => witnessU3

/-- Binary pruning masks for `witnessCandWidths`. -/
def witnessS :
    ∀ m : Fin 4, Matrix (Fin (witnessCandWidths m.succ))
      (Fin (witnessCandWidths m.castSucc)) Bool
  | ⟨0, _⟩ => witnessB0 | ⟨1, _⟩ => Matrix.of fun _ _ ↦ true
  | ⟨2, _⟩ => witnessB0 | ⟨3, _⟩ => Matrix.of fun _ _ ↦ true

/-- Nonzero feasible perturbation matrices for `witnessCandWidths` with max-norm `1 / 4`. -/
noncomputable def witnessY :
    ∀ m : Fin 4, Matrix (Fin (witnessCandWidths m.succ))
      (Fin (witnessCandWidths m.castSucc)) ℝ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => witnessY1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => witnessY3

theorem witness_targetAssump : TargetAssump (L := 2) witnessW := by
  rw [targetAssump_iff]; intro ℓ
  match ℓ with
  | ⟨0, _⟩ =>
    refine ⟨(matOpInfNorm_le_iff zero_le_one).mpr fun i ↦ ?_,
      (matMaxNorm_le_iff (by norm_num)).mpr fun i j ↦ ?_⟩
    · change ∑ j : Fin 2, |witnessW0 i j| ≤ 1
      fin_cases i <;> (simp only [Fin.sum_univ_two, witnessW0, Matrix.of_apply]; norm_num)
    · fin_cases i <;> fin_cases j <;> (simp only [witnessW, witnessW0, Matrix.of_apply]; norm_num)
  | ⟨1, _⟩ =>
    refine ⟨(matOpInfNorm_le_iff zero_le_one).mpr fun i ↦ ?_,
      (matMaxNorm_le_iff (by norm_num)).mpr fun i j ↦ ?_⟩
    · change ∑ j : Fin 2, |witnessW1 i j| ≤ 1
      fin_cases i; simp only [Fin.sum_univ_two, witnessW1, Matrix.of_apply]; norm_num
    · fin_cases i; fin_cases j <;> (simp only [witnessW, witnessW1, Matrix.of_apply]; norm_num)

theorem witness_targetTwoNormAssump : TargetTwoNormAssump (L := 2) witnessW := by
  refine targetTwoNormAssump_of_opInf_opOne witness_targetAssump fun ℓ ↦ ?_
  match ℓ with
  | ⟨0, _⟩ =>
    refine (matOpInfNorm_le_iff zero_le_one).mpr fun i ↦ ?_
    change ∑ j : Fin 2, |witnessW0 j i| ≤ 1
    fin_cases i <;> (simp only [Fin.sum_univ_two, witnessW0, Matrix.of_apply]; norm_num)
  | ⟨1, _⟩ =>
    refine (matOpInfNorm_le_iff zero_le_one).mpr fun i ↦ ?_
    change ∑ j : Fin 1, |witnessW1 j i| ≤ 1
    fin_cases i <;> (simp only [Fin.sum_univ_one, witnessW1, Matrix.of_apply]; norm_num)

theorem witness_candInitAssump : CandInitAssump (L := 2) witnessU := by
  rw [candInitAssump_iff]; intro ℓ; fin_cases ℓ
  · refine ⟨fun i j ↦ ?_, (matMaxNorm_le_iff zero_le_one).mpr fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [witnessU, witnessU0, witnessCandWidths, Matrix.of_apply]
    · fin_cases i <;> fin_cases j <;> simp [witnessU, witnessU1, Matrix.of_apply] <;> norm_num
  · refine ⟨fun i j ↦ ?_, (matMaxNorm_le_iff zero_le_one).mpr fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [witnessU, witnessU0, witnessCandWidths, Matrix.of_apply]
    · fin_cases i; fin_cases j <;> simp [witnessU, witnessU3, Matrix.of_apply] <;> norm_num

theorem witness_perturbFeasible : PerturbFeasible (L := 2) (1 / 4) witnessY := by
  rw [perturbFeasible_iff]; intro ℓ; fin_cases ℓ
  · refine ⟨matMaxNorm_zero, (matMaxNorm_le_iff (by norm_num)).mpr fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [witnessY, witnessY1, Matrix.of_apply] <;> norm_num
  · refine ⟨matMaxNorm_zero, (matMaxNorm_le_iff (by norm_num)).mpr fun i j ↦ ?_⟩
    fin_cases i; fin_cases j <;> simp [witnessY, witnessY3, Matrix.of_apply] <;> norm_num

private theorem witness_layer1_eq (z : Fin 2 → ℝ) :
    prunedTwoLayerLayer witnessU0 witnessU1 (Matrix.of fun _ _ ↦ true) witnessB0 witnessY1 z =
      witnessW0 *ᵥ z := by
  have hz0 : relu (z 0) - relu (-z 0) = z 0 := by simpa using (eq_relu_sub_relu_neg 1 (z 0)).symm
  have hz1 : relu (z 1) - relu (-z 1) = z 1 := by simpa using (eq_relu_sub_relu_neg 1 (z 1)).symm
  ext i; rw [prunedTwoLayerLayer_def]
  fin_cases i <;>
  · simp only [mulVec_apply, dotProduct, Matrix.row_apply, reluVec_apply, applyMaskPerturb_apply,
      witnessU0, witnessU1, witnessB0, witnessY1, witnessW0, Matrix.of_apply,
      maskVal_true, Matrix.zero_apply, Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue]
    norm_num
    first
      | linear_combination (1 / 2 : ℝ) * hz0 + (1 / 2 : ℝ) * hz1
      | linear_combination (1 / 2 : ℝ) * hz0 - (1 / 2 : ℝ) * hz1

private theorem witness_layer2_eq (z : Fin 2 → ℝ) :
    prunedTwoLayerLayer witnessU0 witnessU3 (Matrix.of fun _ _ ↦ true) witnessB0 witnessY3 z =
      witnessW1 *ᵥ z := by
  have hz0 : relu (z 0) - relu (-z 0) = z 0 := by simpa using (eq_relu_sub_relu_neg 1 (z 0)).symm
  have hz1 : relu (z 1) - relu (-z 1) = z 1 := by simpa using (eq_relu_sub_relu_neg 1 (z 1)).symm
  ext i; rw [prunedTwoLayerLayer_def]; fin_cases i
  simp only [mulVec_apply, dotProduct, Matrix.row_apply, reluVec_apply, applyMaskPerturb_apply,
    witnessU0, witnessU3, witnessB0, witnessY3, witnessW1, Matrix.of_apply,
    maskVal_true, Matrix.zero_apply, Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue]
  norm_num; linear_combination (1 / 2 : ℝ) * hz0 - (1 / 2 : ℝ) * hz1

theorem witness_approx_exact (x : Fin 2 → ℝ) :
    prunedPerturbedMLP (L := 2) witnessU witnessS witnessY x = targetMLP (L := 2) witnessW x := by
  have hcand : prunedPerturbedMLP (L := 2) witnessU witnessS witnessY x =
      prunedTwoLayerLayer witnessU0 witnessU3 (Matrix.of fun _ _ ↦ true) witnessB0 witnessY3
        (reluVec (prunedTwoLayerLayer witnessU0 witnessU1
          (Matrix.of fun _ _ ↦ true) witnessB0 witnessY1 x)) := by
    rw [prunedPerturbedMLP_def, prunedPerturbedMLPLayer_def]
    have h4 := candMLPLayer_two_mul_succ (L := 2) (dHat := witnessCandWidths)
      (fun m ↦ applyMaskPerturb (witnessS m) (witnessU m) (witnessY m)) (k := 1) le_rfl x
    have h2 := candMLPLayer_two_mul_succ (L := 2) (dHat := witnessCandWidths)
      (fun m ↦ applyMaskPerturb (witnessS m) (witnessU m) (witnessY m)) (k := 0) (by omega) x
    rw [h4, h2, candMLPLayer_zero]
    simp only [Nat.reduceAdd, ↓reduceIte, Nat.reduceEqDiff, prunedTwoLayerLayer_def]; rfl
  have htarg : targetMLP (L := 2) witnessW x = witnessW1 *ᵥ reluVec (witnessW0 *ᵥ x) := by
    rw [targetMLP_def, targetMLPLayer_succ, targetMLPLayer_succ, targetMLPLayer_zero]
    simp only [Nat.reduceAdd, ↓reduceIte, Nat.reduceEqDiff]; rfl
  rw [hcand, htarg, witness_layer1_eq x, witness_layer2_eq]

/-- Concrete non-degenerate multi-layer ReLU MLP witness demonstrating joint consistency of
`TargetAssump`, `TargetTwoNormAssump`, `CandInitAssump`, `PerturbFeasible`, nontrivial weights,
nonzero perturbations, genuine ReLU nonlinearity, and functional approximation error `< 1 / 10` on
the $\ell_\infty$-unit ball. -/
theorem exists_nondegenerate_strong_lth_witness :
    ∃ (L : ℕ) (d : Fin (L + 1) → ℕ) (dHat : Fin (2 * L + 1) → ℕ)
      (hd0 : dHat ⟨0, Nat.zero_lt_succ (2 * L)⟩ = d ⟨0, Nat.zero_lt_succ L⟩)
      (hdL : dHat ⟨2 * L, Nat.lt_succ_self (2 * L)⟩ = d ⟨L, Nat.lt_succ_self L⟩)
      (W : ∀ ℓ : Fin L, Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ)
      (U : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ)
      (S : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) Bool)
      (Y : ∀ m : Fin (2 * L), Matrix (Fin (dHat m.succ)) (Fin (dHat m.castSucc)) ℝ),
      L = 2 ∧ TargetAssump W ∧ TargetTwoNormAssump W ∧ CandInitAssump U ∧
      PerturbFeasible (1 / 4) Y ∧ (∀ ℓ : Fin L, W ℓ ≠ 0) ∧
      (∀ ℓ : Fin L, Y ⟨2 * ℓ.1 + 1, by omega⟩ ≠ 0) ∧
      (∃ x₁ x₂ : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ,
        targetMLP W (x₁ + x₂) ≠ targetMLP W x₁ + targetMLP W x₂) ∧
      (∀ x : Fin (d ⟨0, Nat.zero_lt_succ L⟩) → ℝ, vecInfNorm x ≤ 1 →
        vecInfNorm (targetMLP W x -
          vecCast hdL (prunedPerturbedMLP U S Y (vecCast hd0.symm x))) < 1 / 10) := by
  refine ⟨2, witnessTargetWidths, witnessCandWidths, rfl, rfl,
    witnessW, witnessU, witnessS, witnessY, rfl, witness_targetAssump,
    witness_targetTwoNormAssump, witness_candInitAssump, witness_perturbFeasible,
    ?_, ?_, ?_, ?_⟩
  · intro ℓ; fin_cases ℓ <;> intro h
    · change witnessW0 = 0 at h
      have h00 := congrFun (congrFun h 0) 0; simp [witnessW0, Matrix.of_apply] at h00
    · change witnessW1 = 0 at h
      have h00 := congrFun (congrFun h 0) 0; simp [witnessW1, Matrix.of_apply] at h00
  · intro ℓ; fin_cases ℓ <;> intro h
    · change witnessY1 = 0 at h
      have h00 := congrFun (congrFun h 0) 0; simp [witnessY1, Matrix.of_apply] at h00
    · change witnessY3 = 0 at h
      have h00 := congrFun (congrFun h 0) 0; simp [witnessY3, Matrix.of_apply] at h00
  · let e₀ : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
    let e₁ : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 0 else 1
    refine ⟨e₀, e₁, fun h ↦ ?_⟩
    have h0 := congrFun h 0
    simp only [targetMLP_def, targetMLPLayer_succ, targetMLPLayer_zero, Nat.reduceAdd,
      Nat.reduceEqDiff, ↓reduceIte] at h0
    change (witnessW1 *ᵥ reluVec (witnessW0 *ᵥ (e₀ + e₁))) 0 =
      (witnessW1 *ᵥ reluVec (witnessW0 *ᵥ e₀)) 0 +
      (witnessW1 *ᵥ reluVec (witnessW0 *ᵥ e₁)) 0 at h0
    simp only [witnessW0, witnessW1, e₀, e₁, mulVec_apply, dotProduct, Matrix.row_apply,
      reluVec_apply, relu_def, Fin.sum_univ_two, Pi.add_apply, Matrix.of_apply, Fin.isValue] at h0
    norm_num at h0
  · intro x _
    simp only [vecCast_rfl]; rw [witness_approx_exact x, sub_self, vecInfNorm_zero]; norm_num

end NondegeneracyWitness

end Papers.arxiv_2210_16589

end
