module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Ilse C. F. Ipsen,
   "Precision-aware deterministic and probabilistic error bounds for floating point summation",
   arXiv:2203.15928v3, https://arxiv.org/abs/2203.15928, DOI:
   https://doi.org/10.1007/s00211-023-01370-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15928.TreeGrafting
public import Papers.arxiv_2203_15928.TreeMartingale
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted General Summation and Probabilistic Forward-Error Bounds

This module formalizes under standard Lean axioms the shifted general floating-point summation
algorithm, its associated grafted computational tree on $2n + 2$ leaves ($4n + 3$ vertices), the
exact evaluation and forward-error equivalence between the algorithmic execution and the tree
model, the deterministic partial-sum norm bound in terms of centered and uncentered inputs, and
the closed-form high-probability forward-error bounds for shifted summation.

## Main declarations

* `Papers.arxiv_2203_15928.shiftedSummand`,
  `Papers.arxiv_2203_15928.shiftedCompensation`,
  `Papers.arxiv_2203_15928.shiftedExtSummand`,
  `Papers.arxiv_2203_15928.shiftedPartialSum`,
  `Papers.arxiv_2203_15928.shiftedSummandHat`,
  `Papers.arxiv_2203_15928.shiftedCompensationHat`,
  `Papers.arxiv_2203_15928.shiftedTreeRoundoff`,
  `Papers.arxiv_2203_15928.shiftedCenteredSumHat`,
  `Papers.arxiv_2203_15928.shiftedComputedSum`,
  `Papers.arxiv_2203_15928.shiftedForwardError`:
  exact and floating-point quantities of shifted general summation.
* `Papers.arxiv_2203_15928.shiftedTreeInput`,
  `Papers.arxiv_2203_15928.CompTree.shiftedTree`,
  `Papers.arxiv_2203_15928.CompTree.card_shiftedTree_vertices`,
  `Papers.arxiv_2203_15928.CompTree.height_shiftedTree`,
  `Papers.arxiv_2203_15928.CompTree.numLeafPairNodes_shiftedTree`,
  `Papers.arxiv_2203_15928.CompTree.numNonLeafParentNodes_shiftedTree`,
  `Papers.arxiv_2203_15928.CompTree.computedSum_shiftedTree`,
  `Papers.arxiv_2203_15928.CompTree.forwardError_shiftedTree`,
  `Papers.arxiv_2203_15928.CompTree.sum_sq_exactPartialSum_shiftedTree`:
  associated computational tree and structural/evaluation identities.
* `Papers.arxiv_2203_15928.shifted_sqrt_partialSum_le_inputs`,
  `Papers.arxiv_2203_15928.measureReal_abs_shiftedForwardError_le_chain`,
  `Papers.arxiv_2203_15928.measureReal_abs_shiftedForwardError_le_partialSum`,
  `Papers.arxiv_2203_15928.measureReal_abs_shiftedForwardError_le_inputs`,
  `Papers.arxiv_2203_15928.exists_shiftedSummation_two_bounds`:
  deterministic norm inequality, probabilistic forward-error bounds, and $n = 2$ non-vacuity.

## Source correspondence

* `Centering.tex` (, lines 1–96):
  -  (lines 27–39): `shiftedSummand`, `shiftedCompensation`,
    `shiftedExtSummand`, `shiftedPartialSum`,
    `exactSum_shiftedSummand_add_shiftedCompensation`, `shiftedSummandHat`,
    `shiftedCompensationHat`, `shiftedTreeRoundoff`, `shiftedCenteredSumHat`,
    `shiftedComputedSum`, `shiftedForwardError`, `shiftedForwardError_zero_roundoff`.
  -  and tree structure/reduction (lines 52–83, 93): `shiftedTreeInput`,
    `CompTree.shiftedTree`, `CompTree.card_shiftedTree_vertices`, `CompTree.height_shiftedTree`,
    `CompTree.numLeafPairNodes_shiftedTree`, `CompTree.numNonLeafParentNodes_shiftedTree`,
    `CompTree.computedSum_shiftedTree`, `CompTree.forwardError_shiftedTree`,
    `CompTree.sum_sq_exactPartialSum_shiftedTree`.
  -  (lines 84–91): `shifted_sqrt_partialSum_le_inputs`,
    `measureReal_abs_shiftedForwardError_le_chain`,
    `measureReal_abs_shiftedForwardError_le_partialSum`,
    `measureReal_abs_shiftedForwardError_le_inputs`, `exists_shiftedSummation_two_bounds`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset MeasureTheory

namespace Papers.arxiv_2203_15928

/-! ### 1. Direct Algorithmic Model of Shifted General Summation -/

/-- Exact centered summands $y_k = x_k - c$ for $k \in \{0, \dots, n - 1\}$. -/
def shiftedSummand {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (k : Fin n) : ℝ :=
  x k - c

theorem shiftedSummand_def {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    shiftedSummand x c = fun k ↦ x k - c := by rfl

@[simp, grind =]
theorem shiftedSummand_apply {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (k : Fin n) :
    shiftedSummand x c k = x k - c := by rfl

/-- Exact shift-compensation term $y_{n+1} = n c$. -/
def shiftedCompensation (n : ℕ) (c : ℝ) : ℝ :=
  (n : ℝ) * c

theorem shiftedCompensation_def (n : ℕ) (c : ℝ) :
    shiftedCompensation n c = (n : ℝ) * c := by rfl

@[simp, grind =]
theorem shiftedCompensation_zero_right (n : ℕ) : shiftedCompensation n 0 = 0 := by
  simp [shiftedCompensation]

/-- Extended exact summand vector $(y_1, \dots, y_n, y_{n+1}) \in \mathbb{R}^{n+1}$ combining the
centered summands $x_k - c$ at indices $k < n$ with the compensation term $n c$ at index $n$. -/
def shiftedExtSummand {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (k : Fin (n + 1)) : ℝ :=
  if hk : k.val < n then x ⟨k.val, hk⟩ - c else (n : ℝ) * c

theorem shiftedExtSummand_def {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (k : Fin (n + 1)) :
    shiftedExtSummand x c k = if hk : k.val < n then x ⟨k.val, hk⟩ - c else (n : ℝ) * c := by
  rfl

@[simp, grind =]
theorem shiftedExtSummand_castSucc {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (k : Fin n) :
    shiftedExtSummand x c k.castSucc = shiftedSummand x c k := by
  simp [shiftedExtSummand_def, k.isLt]

@[simp, grind =]
theorem shiftedExtSummand_last {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    shiftedExtSummand x c (Fin.last n) = shiftedCompensation n c := by
  simp [shiftedExtSummand_def, shiftedCompensation_def]

theorem shiftedExtSummand_of_lt {n : ℕ} (x : Fin n → ℝ) (c : ℝ) {k : Fin (n + 1)}
    (hk : k.val < n) : shiftedExtSummand x c k = x ⟨k.val, hk⟩ - c := by
  simp [shiftedExtSummand_def, hk]

theorem shiftedExtSummand_of_eq {n : ℕ} (x : Fin n → ℝ) (c : ℝ) {k : Fin (n + 1)}
    (hk : k.val = n) : shiftedExtSummand x c k = (n : ℝ) * c := by
  have hnot : ¬ k.val < n := by omega
  simp [shiftedExtSummand_def, hnot]

/-- Exact internal partial sums $t_2, \dots, t_n$ produced when summing the centered summands
$y_1, \dots, y_n$ along the inner computational tree `T_in`. -/
def shiftedPartialSum {n : ℕ} (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ)
    (j : Fin (n - 1)) : ℝ :=
  T_in.exactPartialSum (shiftedSummand x c) j

theorem shiftedPartialSum_def {n : ℕ} (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ)
    (j : Fin (n - 1)) :
    shiftedPartialSum T_in x c j = T_in.exactPartialSum (shiftedSummand x c) j := by rfl

/-- Exactness of shifted general summation: adding the exact sum of $y_1, \dots, y_n$ on `T_in`
and the compensation $y_{n+1} = n c$ recovers $\sum_{k=1}^n x_k$. -/
theorem exactSum_shiftedSummand_add_shiftedCompensation {n : ℕ} (T_in : CompTree n)
    (x : Fin n → ℝ) (c : ℝ) :
    T_in.exactSum (shiftedSummand x c) + shiftedCompensation n c = ∑ k : Fin n, x k := by
  rw [T_in.exactSum_eq_sum, shiftedCompensation_def]
  simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- The sum of all $n + 1$ extended exact summands $y_1, \dots, y_{n+1}$ equals $\sum_k x_k$. -/
theorem sum_shiftedExtSummand {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    ∑ k : Fin (n + 1), shiftedExtSummand x c k = ∑ k : Fin n, x k := by
  rw [Fin.sum_univ_castSucc]
  simp [shiftedCompensation_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Computed centered summands $\widehat{y}_k = \mathrm{fl}(x_k - c)$ using roundoffs `0 .. n - 1`
of the chronological roundoff vector `d : Fin (2 * n + 1) → ℝ`. -/
def shiftedSummandHat {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (d : Fin (2 * n + 1) → ℝ)
    (k : Fin n) : ℝ :=
  FloatingPoint.flSub (x k) c (d ⟨k.val, by omega⟩)

theorem shiftedSummandHat_def {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (d : Fin (2 * n + 1) → ℝ) :
    shiftedSummandHat x c d = fun k ↦ FloatingPoint.flSub (x k) c (d ⟨k.val, by omega⟩) := by rfl

@[simp, grind =]
theorem shiftedSummandHat_apply {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (d : Fin (2 * n + 1) → ℝ)
    (k : Fin n) :
    shiftedSummandHat x c d k = FloatingPoint.flSub (x k) c (d ⟨k.val, by omega⟩) := by rfl

/-- Computed shift compensation $\widehat{y}_{n+1} = \mathrm{fl}(n c)$ at roundoff index `n`. -/
def shiftedCompensationHat (n : ℕ) (c : ℝ) (d : Fin (2 * n + 1) → ℝ) : ℝ :=
  FloatingPoint.flMul (n : ℝ) c (d ⟨n, by omega⟩)

theorem shiftedCompensationHat_def (n : ℕ) (c : ℝ) (d : Fin (2 * n + 1) → ℝ) :
    shiftedCompensationHat n c d = FloatingPoint.flMul (n : ℝ) c (d ⟨n, by omega⟩) := by rfl

/-- Roundoff slice `d ⟨n + 1 + j, _⟩` for the `n - 1` additions inside `T_in`. -/
def shiftedTreeRoundoff {n : ℕ} (d : Fin (2 * n + 1) → ℝ) (j : Fin (n - 1)) : ℝ :=
  d ⟨n + 1 + j.val, by omega⟩

theorem shiftedTreeRoundoff_def {n : ℕ} (d : Fin (2 * n + 1) → ℝ) :
    shiftedTreeRoundoff d = fun j ↦ d ⟨n + 1 + j.val, by omega⟩ := by rfl

@[simp, grind =]
theorem shiftedTreeRoundoff_apply {n : ℕ} (d : Fin (2 * n + 1) → ℝ) (j : Fin (n - 1)) :
    shiftedTreeRoundoff d j = d ⟨n + 1 + j.val, by omega⟩ := by rfl

/-- Computed centered sum $\widehat{t}_n$ obtained by evaluating `T_in` on $\widehat{y}_1, \dots,
\widehat{y}_n$. -/
def shiftedCenteredSumHat {n : ℕ} (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ)
    (d : Fin (2 * n + 1) → ℝ) : ℝ :=
  T_in.computedSum (shiftedSummandHat x c d) (shiftedTreeRoundoff d)

theorem shiftedCenteredSumHat_def {n : ℕ} (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ)
    (d : Fin (2 * n + 1) → ℝ) :
    shiftedCenteredSumHat T_in x c d =
      T_in.computedSum (shiftedSummandHat x c d) (shiftedTreeRoundoff d) := by rfl

/-- Computed output $\widehat{s}_n = \mathrm{fl}(\widehat{t}_n + \widehat{y}_{n+1})$ of shifted
general summation using the final addition roundoff at index `2 * n`. -/
def shiftedComputedSum {n : ℕ} (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ)
    (d : Fin (2 * n + 1) → ℝ) : ℝ :=
  FloatingPoint.flAdd (shiftedCenteredSumHat T_in x c d) (shiftedCompensationHat n c d)
    (d ⟨2 * n, by omega⟩)

theorem shiftedComputedSum_def {n : ℕ} (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ)
    (d : Fin (2 * n + 1) → ℝ) :
    shiftedComputedSum T_in x c d =
      FloatingPoint.flAdd (shiftedCenteredSumHat T_in x c d) (shiftedCompensationHat n c d)
        (d ⟨2 * n, by omega⟩) := by rfl

/-- Forward error $e_n = \widehat{s}_n - \sum_{k=1}^n x_k$ of shifted general summation. -/
def shiftedForwardError {n : ℕ} (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ)
    (d : Fin (2 * n + 1) → ℝ) : ℝ :=
  shiftedComputedSum T_in x c d - ∑ k : Fin n, x k

theorem shiftedForwardError_def {n : ℕ} (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ)
    (d : Fin (2 * n + 1) → ℝ) :
    shiftedForwardError T_in x c d = shiftedComputedSum T_in x c d - ∑ k : Fin n, x k := by rfl

private theorem computedSum_zero_roundoff {n : ℕ} (T : CompTree n) (y : Fin n → ℝ) :
    T.computedSum y 0 = T.exactSum y := by
  have herr : T.forwardError y 0 = 0 := by rw [T.forwardError_eq_sum_prod]; simp
  linarith [T.forwardError_def y 0]

/-- With zero roundoffs, `shiftedComputedSum` recovers the exact sum $\sum_k x_k$. -/
@[simp, grind =]
theorem shiftedComputedSum_zero_roundoff {n : ℕ} (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ) :
    shiftedComputedSum T_in x c 0 = ∑ k : Fin n, x k := by
  have hy : shiftedSummandHat x c 0 = shiftedSummand x c := by
    ext k; simp [FloatingPoint.flSub_def]
  have hd : shiftedTreeRoundoff (0 : Fin (2 * n + 1) → ℝ) = 0 := by ext j; rfl
  rw [shiftedComputedSum_def, shiftedCenteredSumHat_def, hy, hd,
    computedSum_zero_roundoff, shiftedCompensationHat_def, FloatingPoint.flMul_def,
    FloatingPoint.flAdd_def]
  simp only [Pi.zero_apply, add_zero, mul_one, ← shiftedCompensation_def]
  exact exactSum_shiftedSummand_add_shiftedCompensation T_in x c

/-- With zero roundoffs, the forward error of shifted general summation vanishes. -/
@[simp, grind =]
theorem shiftedForwardError_zero_roundoff {n : ℕ} (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ) :
    shiftedForwardError T_in x c 0 = 0 := by
  rw [shiftedForwardError_def, shiftedComputedSum_zero_roundoff, sub_self]

/-! ### 2. Associated Computational Tree `CompTree.shiftedTree` -/

/-- Leaf input vector of length $2n + 2$ for the computational tree of shifted summation:
for $k < n$, leaves $2k$ and $2k + 1$ hold $x_k$ and $-c$ (whose rounded sum is
$\mathrm{fl}(x_k - c)$), while leaves $2n$ and $2n + 1$ hold $n c$ and $0$ (whose rounded sum is
$n c (1 + \delta) = \mathrm{fl}(n c)$ under exact storage of $n$ and $c$). -/
def shiftedTreeInput {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (idx : Fin (2 * n + 2)) : ℝ :=
  if hk : idx.val / 2 < n then
    if idx.val % 2 = 0 then x ⟨idx.val / 2, hk⟩ else -c
  else
    if idx.val % 2 = 0 then (n : ℝ) * c else 0

theorem shiftedTreeInput_def {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (idx : Fin (2 * n + 2)) :
    shiftedTreeInput x c idx =
      if hk : idx.val / 2 < n then
        if idx.val % 2 = 0 then x ⟨idx.val / 2, hk⟩ else -c
      else
        if idx.val % 2 = 0 then (n : ℝ) * c else 0 := by rfl

@[simp, grind =]
theorem shiftedTreeInput_two_mul {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (k : Fin n) :
    shiftedTreeInput x c ⟨2 * k.val, by omega⟩ = x k := by
  have hdiv : 2 * k.val / 2 = k.val := Nat.mul_div_right k.val two_pos
  have hmod : 2 * k.val % 2 = 0 := Nat.mul_mod_right 2 k.val
  simp [shiftedTreeInput_def, hdiv, hmod, k.isLt]

@[simp, grind =]
theorem shiftedTreeInput_two_mul_add_one {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (k : Fin n) :
    shiftedTreeInput x c ⟨2 * k.val + 1, by omega⟩ = -c := by
  have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
  have hmod : (2 * k.val + 1) % 2 = 1 := by omega
  simp [shiftedTreeInput_def, hdiv, hmod, k.isLt]

@[simp, grind =]
theorem shiftedTreeInput_two_mul_last {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    shiftedTreeInput x c ⟨2 * n, by omega⟩ = (n : ℝ) * c := by
  have hdiv : 2 * n / 2 = n := Nat.mul_div_right n two_pos
  have hmod : 2 * n % 2 = 0 := Nat.mul_mod_right 2 n
  simp [shiftedTreeInput_def, hdiv, hmod]

@[simp, grind =]
theorem shiftedTreeInput_two_mul_last_add_one {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    shiftedTreeInput x c ⟨2 * n + 1, by omega⟩ = 0 := by
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  simp [shiftedTreeInput_def, hdiv, hmod]

namespace CompTree

variable {n : ℕ}

/-- Computational tree on $2n + 2$ inputs associated with shifted general summation over `T_in`:
$n + 1$ bottom leaf-pair trees are grafted onto the outer tree joining `T_in` with a single-leaf
compensation branch. -/
def shiftedTree (T_in : CompTree n) : CompTree (2 * n + 2) :=
  (CompTree.graftUniform (T_in.join (CompTree.sequential 1 le_rfl)) (by decide : 1 ≤ 2)
    (fun _ ↦ CompTree.sequential 2 (by decide))).cast (by ring : (n + 1) * 2 = 2 * n + 2)

theorem shiftedTree_def (T_in : CompTree n) :
    T_in.shiftedTree =
      (CompTree.graftUniform (T_in.join (CompTree.sequential 1 le_rfl)) (by decide : 1 ≤ 2)
        (fun _ ↦ CompTree.sequential 2 (by decide))).cast (by ring : (n + 1) * 2 = 2 * n + 2) :=
  by rfl

/-- The computational tree for shifted summation on `n` inputs has $4n + 3$ total vertices. -/
theorem card_shiftedTree_vertices (T_in : CompTree n) :
    Fintype.card (TreeVertex (2 * n + 2)) = 4 * n + 3 := by
  have := T_in.one_le
  rw [card_treeVertex (by omega : 1 ≤ 2 * n + 2)]; omega

/-- The height of `T_in.shiftedTree` equals two plus the height of `T_in`. -/
@[simp, grind =]
theorem height_shiftedTree (T_in : CompTree n) :
    T_in.shiftedTree.height = T_in.height + 2 := by
  rw [shiftedTree_def, height_cast,
    height_graftUniform_const _ (by decide) _ (fun _ ↦ height_sequential 2 (by decide)),
    height_join, height_sequential 1 le_rfl]
  omega

/-- `T_in.shiftedTree` has $n + 1$ leaf-pair nodes (the $n$ centering pairs plus the compensation
pair). -/
@[simp, grind =]
theorem numLeafPairNodes_shiftedTree (T_in : CompTree n) :
    T_in.shiftedTree.numLeafPairNodes = n + 1 := by
  rw [shiftedTree_def, numLeafPairNodes_cast,
    numLeafPairNodes_graftUniform_of_two_le _ (by decide) (by decide)]
  simp

/-- `T_in.shiftedTree` has exactly `n` internal nodes with at least one internal child
($\tilde{n} = n$, the $n - 1$ internal nodes of `T_in` together with the final root addition). -/
@[simp, grind =]
theorem numNonLeafParentNodes_shiftedTree (T_in : CompTree n) :
    T_in.shiftedTree.numNonLeafParentNodes = n := by
  rw [T_in.shiftedTree.numNonLeafParentNodes_eq_sub, T_in.numLeafPairNodes_shiftedTree]
  omega

private theorem computedSum_one (T : CompTree 1) (u : Fin 1 → ℝ) (δ : Fin (1 - 1) → ℝ) :
    T.computedSum u δ = u 0 := by
  rw [T.computedSum_def, T.root_of_eq_one rfl, T.computedVertexSum_inl]; rfl

private theorem computedSum_two (T : CompTree 2) (u : Fin 2 → ℝ) (δ : Fin (2 - 1) → ℝ) :
    T.computedSum u δ = FloatingPoint.flAdd (u 0) (u 1) (δ 0) := by
  rw [T.computedSum_def, T.root_of_two_le le_rfl]
  change T.computedVertexSum u δ (Sum.inr 0) = _
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := (T.isLeafPairNode_def 0).mp (T.isLeafPairNode_zero le_rfl)
  have hne : i ≠ j := fun h ↦ T.left_ne_right 0 (by rw [hi, hj, h])
  rw [T.computedVertexSum_inr, hi, hj, T.computedVertexSum_inl, T.computedVertexSum_inl,
    FloatingPoint.flAdd_def, FloatingPoint.flAdd_def]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hne ⊢
  · exact absurd rfl hne
  · ring
  · exact absurd rfl hne

private theorem exactPartialSum_two (T : CompTree 2) (u : Fin 2 → ℝ) (k : Fin (2 - 1)) :
    T.exactPartialSum u k = u 0 + u 1 := by
  obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
  rw [T.exactPartialSum_def, show (Sum.inr (0 : Fin 1) : TreeVertex 2) = T.root from
    (T.root_of_two_le le_rfl).symm, ← T.exactSum_def, T.exactSum_eq_sum, Fin.sum_univ_two]

/-- Floating-point evaluation of `T_in.shiftedTree` on `shiftedTreeInput x c` along `d` coincides
identically with the algorithmic output `shiftedComputedSum T_in x c d`. -/
theorem computedSum_shiftedTree (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ)
    (d : Fin (2 * n + 1) → ℝ) :
    T_in.shiftedTree.computedSum (shiftedTreeInput x c) d = shiftedComputedSum T_in x c d := by
  have hn1 : 1 ≤ n := T_in.one_le
  have hcast : (n + 1) * 2 = 2 * n + 2 := by ring
  let x' : Fin ((n + 1) * 2) → ℝ := fun i ↦ shiftedTreeInput x c (Fin.cast hcast i)
  let d' : Fin ((n + 1) * 2 - 1) → ℝ :=
    fun k ↦ d (Fin.cast (congrArg (· - 1) hcast) k)
  rw [shiftedTree_def, computedSum_cast, computedSum_graftUniform, computedSum_join,
    computedSum_one, shiftedComputedSum_def, shiftedCenteredSumHat_def]
  have hblock : ∀ q : Fin (n + 1),
      (CompTree.sequential 2 (by decide)).computedSum (graftBlockInput x' q)
        (graftBlockRoundoff (by decide : 1 ≤ 2) d' q) =
        if hq : q.val < n then shiftedSummandHat x c d ⟨q.val, hq⟩
        else shiftedCompensationHat n c d := fun q ↦ by
    rw [computedSum_two]
    have h0 : graftBlockInput x' q 0 = shiftedTreeInput x c ⟨2 * q.val, by omega⟩ := by
      rw [graftBlockInput_apply]; exact congrArg (shiftedTreeInput x c) (Fin.ext (by dsimp; ring))
    have h1 : graftBlockInput x' q 1 = shiftedTreeInput x c ⟨2 * q.val + 1, by omega⟩ := by
      rw [graftBlockInput_apply]; exact congrArg (shiftedTreeInput x c) (Fin.ext (by dsimp; ring))
    have hd0 : graftBlockRoundoff (by decide : 1 ≤ 2) d' q 0 = d ⟨q.val, by omega⟩ := by
      rw [graftBlockRoundoff_apply]; exact congrArg d (Fin.ext (by dsimp; omega))
    rw [h0, h1, hd0]
    refine Fin.lastCases ?_ (fun k ↦ ?_) q
    · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, shiftedTreeInput_two_mul_last,
        shiftedTreeInput_two_mul_last_add_one, shiftedCompensationHat_def,
        FloatingPoint.flAdd_def, FloatingPoint.flMul_def]
      ring
    · simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.eta, shiftedTreeInput_two_mul,
        shiftedTreeInput_two_mul_add_one, shiftedSummandHat_apply,
        FloatingPoint.flAdd_def, FloatingPoint.flSub_def]
      ring
  have hleft_in : joinLeftInput (fun q : Fin (n + 1) ↦
      (CompTree.sequential 2 (by decide)).computedSum (graftBlockInput x' q)
        (graftBlockRoundoff (by decide : 1 ≤ 2) d' q)) = shiftedSummandHat x c d := by
    ext k; rw [joinLeftInput_apply, hblock _]; simp [k.isLt]
  have hleft_rd : joinLeftRoundoff (n₁ := n) (n₂ := 1)
      (graftTopRoundoff (by decide : 1 ≤ 2) d') = shiftedTreeRoundoff d := by
    ext j; rw [joinLeftRoundoff_apply, graftTopRoundoff_apply, shiftedTreeRoundoff_apply]
    exact congrArg d (Fin.ext (by dsimp; omega))
  have hright_in : joinRightInput (n₁ := n) (n₂ := 1) (fun q : Fin (n + 1) ↦
      (CompTree.sequential 2 (by decide)).computedSum (graftBlockInput x' q)
        (graftBlockRoundoff (by decide : 1 ≤ 2) d' q)) 0 = shiftedCompensationHat n c d := by
    rw [joinRightInput_apply, hblock _]; simp
  have hroot_rd : joinRootRoundoff T_in.one_le (le_rfl : 1 ≤ 1)
      (graftTopRoundoff (by decide : 1 ≤ 2) d') = d ⟨2 * n, by omega⟩ := by
    rw [joinRootRoundoff_apply, graftTopRoundoff_apply]
    exact congrArg d (Fin.ext (by dsimp; omega))
  rw [hleft_in, hleft_rd, hright_in, hroot_rd]

/-- Exact sum of `T_in.shiftedTree` on `shiftedTreeInput x c` equals $\sum_k x_k$. -/
theorem exactSum_shiftedTree (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ) :
    T_in.shiftedTree.exactSum (shiftedTreeInput x c) = ∑ k : Fin n, x k := by
  rw [← computedSum_zero_roundoff, T_in.computedSum_shiftedTree, shiftedComputedSum_zero_roundoff]

/-- Forward error of `T_in.shiftedTree` on `shiftedTreeInput x c` along `d` coincides identically
with `shiftedForwardError T_in x c d`. -/
theorem forwardError_shiftedTree (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ)
    (d : Fin (2 * n + 1) → ℝ) :
    T_in.shiftedTree.forwardError (shiftedTreeInput x c) d = shiftedForwardError T_in x c d := by
  rw [T_in.shiftedTree.forwardError_def, T_in.computedSum_shiftedTree, T_in.exactSum_shiftedTree,
    shiftedForwardError_def]

/-- Sum of squared exact partial sums of `T_in.shiftedTree` on `shiftedTreeInput x c` equals
$s_n^2 + \sum_{j=2}^n t_j^2 + \sum_{k=1}^{n+1} y_k^2$. -/
theorem sum_sq_exactPartialSum_shiftedTree (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ) :
    ∑ idx : Fin (2 * n + 1),
        (T_in.shiftedTree.exactPartialSum (shiftedTreeInput x c) idx) ^ 2 =
      (∑ k : Fin n, x k) ^ 2 +
        (∑ j : Fin (n - 1), (shiftedPartialSum T_in x c j) ^ 2) +
        ∑ k : Fin (n + 1), (shiftedExtSummand x c k) ^ 2 := by
  have hcast : (n + 1) * 2 = 2 * n + 2 := by ring
  let x' : Fin ((n + 1) * 2) → ℝ := fun i ↦ shiftedTreeInput x c (Fin.cast hcast i)
  change ∑ idx : Fin ((2 * n + 2) - 1),
      (T_in.shiftedTree.exactPartialSum (shiftedTreeInput x c) idx) ^ 2 = _
  rw [shiftedTree_def, sum_sq_exactPartialSum_cast, sum_sq_exactPartialSum_graftUniform]
  have hpair_sum : ∀ q : Fin (n + 1),
      graftBlockInput x' q 0 + graftBlockInput x' q 1 = shiftedExtSummand x c q := fun q ↦ by
    have h0 : graftBlockInput x' q 0 = shiftedTreeInput x c ⟨2 * q.val, by omega⟩ := by
      rw [graftBlockInput_apply]; exact congrArg (shiftedTreeInput x c) (Fin.ext (by dsimp; ring))
    have h1 : graftBlockInput x' q 1 = shiftedTreeInput x c ⟨2 * q.val + 1, by omega⟩ := by
      rw [graftBlockInput_apply]; exact congrArg (shiftedTreeInput x c) (Fin.ext (by dsimp; ring))
    rw [h0, h1]
    refine Fin.lastCases ?_ (fun k ↦ ?_) q
    · simp only [Fin.val_last, shiftedExtSummand_last, shiftedCompensation_def,
        shiftedTreeInput_two_mul_last, shiftedTreeInput_two_mul_last_add_one, add_zero]
    · simp only [Fin.val_castSucc, shiftedExtSummand_castSucc, shiftedSummand_apply,
        shiftedTreeInput_two_mul, shiftedTreeInput_two_mul_add_one]
      ring
  have hbot : (∑ q : Fin (n + 1), ∑ k : Fin (2 - 1),
      ((CompTree.sequential 2 (by decide)).exactPartialSum (graftBlockInput x' q) k) ^ 2) =
      ∑ k : Fin (n + 1), (shiftedExtSummand x c k) ^ 2 :=
    Finset.sum_congr rfl fun q _ ↦ by
      rw [Fin.sum_univ_one, exactPartialSum_two, hpair_sum q]
  have htop_in : (fun q : Fin (n + 1) ↦ ∑ r : Fin 2, graftBlockInput x' q r) =
      shiftedExtSummand x c := by
    ext q; rw [Fin.sum_univ_two, hpair_sum q]
  have hleft_ext : joinLeftInput (n₁ := n) (n₂ := 1) (shiftedExtSummand x c) =
      shiftedSummand x c := by
    ext k; rw [joinLeftInput_apply]; exact shiftedExtSummand_castSucc x c k
  rw [hbot, htop_in, sum_sq_exactPartialSum_join, hleft_ext, sum_shiftedExtSummand]
  have hzero : (∑ k₂ : Fin (1 - 1), ((CompTree.sequential 1 le_rfl).exactPartialSum
      (joinRightInput (shiftedExtSummand x c)) k₂) ^ 2) = 0 := by simp
  rw [hzero]
  simp only [shiftedPartialSum_def]
  ring

end CompTree

/-! ### 3. Deterministic Partial-Sum Norm Inequality and High-Probability Error Bounds -/

private theorem sum_sq_le_sq_sum_of_nonneg {n : ℕ} (a : Fin n → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ∑ k : Fin n, a k ^ 2 ≤ (∑ k : Fin n, a k) ^ 2 := by
  calc ∑ k : Fin n, a k ^ 2
      = ∑ k : Fin n, a k * a k := Finset.sum_congr rfl fun _ _ ↦ sq _
    _ ≤ ∑ k : Fin n, (∑ i : Fin n, a i) * a k := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i _ ↦ ha i) (Finset.mem_univ k)) (ha k)
    _ = (∑ k : Fin n, a k) ^ 2 := by rw [← Finset.mul_sum, sq]

/-- **Deterministic Euclidean partial-sum bound for shifted general summation**:
$$\sqrt{\left(\sum_k x_k\right)^2 + \sum_j t_j^2 + \sum_k y_k^2}
  \le n |c| + \sqrt{h_{\mathrm{in}} + 2} \sum_k (|x_k - c| + |x_k|).$$ -/
theorem shifted_sqrt_partialSum_le_inputs {n : ℕ} (T_in : CompTree n) (x : Fin n → ℝ) (c : ℝ) :
    Real.sqrt ((∑ k : Fin n, x k) ^ 2 +
        (∑ j : Fin (n - 1), (shiftedPartialSum T_in x c j) ^ 2) +
        ∑ k : Fin (n + 1), (shiftedExtSummand x c k) ^ 2) ≤
      (n : ℝ) * |c| + Real.sqrt (T_in.height + 2 : ℝ) * ∑ k : Fin n, (|x k - c| + |x k|) := by
  let Q : ℝ := (∑ k : Fin n, x k) ^ 2 +
    (∑ j : Fin (n - 1), (shiftedPartialSum T_in x c j) ^ 2) + ∑ k : Fin n, (x k - c) ^ 2
  have hQ_nn : 0 ≤ Q := add_nonneg (add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hext : ∑ k : Fin (n + 1), (shiftedExtSummand x c k) ^ 2 =
      (∑ k : Fin n, (x k - c) ^ 2) + ((n : ℝ) * c) ^ 2 := by
    rw [Fin.sum_univ_castSucc]; simp [shiftedCompensation_def]
  have hsplit : Real.sqrt (Q + ((n : ℝ) * c) ^ 2) ≤ (n : ℝ) * |c| + Real.sqrt Q := by
    have hnc_nn : 0 ≤ (n : ℝ) * |c| := by positivity
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hnc_sq : ((n : ℝ) * |c|) ^ 2 = ((n : ℝ) * c) ^ 2 := by rw [mul_pow, sq_abs, mul_pow]
    nlinarith [Real.sq_sqrt hQ_nn, mul_nonneg hnc_nn (Real.sqrt_nonneg Q)]
  let SX : ℝ := ∑ k : Fin n, |x k|
  let SY : ℝ := ∑ k : Fin n, |x k - c|
  have hSX_nn : 0 ≤ SX := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSY_nn : 0 ≤ SY := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : (∑ k : Fin n, x k) ^ 2 ≤ SX ^ 2 := by
    rw [← sq_abs (∑ k : Fin n, x k)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
  have h2 : ∑ j : Fin (n - 1), (shiftedPartialSum T_in x c j) ^ 2 ≤
      (T_in.height : ℝ) * SY ^ 2 := by
    have htree := T_in.sqrt_sum_sq_exactPartialSum_le (shiftedSummand x c)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htree 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    simpa only [shiftedPartialSum_def, shiftedSummand_apply, SY] using hsq
  have h3 : ∑ k : Fin n, (x k - c) ^ 2 ≤ SY ^ 2 := by
    simpa only [sq_abs] using
      sum_sq_le_sq_sum_of_nonneg (fun k ↦ |x k - c|) (fun _ ↦ abs_nonneg _)
  have hQ_bound : Real.sqrt Q ≤
      Real.sqrt (T_in.height + 2 : ℝ) * ∑ k : Fin n, (|x k - c| + |x k|) := by
    have hh_nn : (0 : ℝ) ≤ (T_in.height : ℝ) := Nat.cast_nonneg _
    have hsum_eq : ∑ k : Fin n, (|x k - c| + |x k|) = SY + SX := Finset.sum_add_distrib
    rw [hsum_eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    dsimp only [Q]
    nlinarith [sq_nonneg SX, sq_nonneg SY, mul_nonneg hSX_nn hSY_nn,
      mul_nonneg hh_nn (sq_nonneg SX), mul_nonneg hh_nn (mul_nonneg hSX_nn hSY_nn)]
  rw [hext, show (∑ k : Fin n, x k) ^ 2 +
      (∑ j : Fin (n - 1), (shiftedPartialSum T_in x c j) ^ 2) +
      ((∑ k : Fin n, (x k - c) ^ 2) + ((n : ℝ) * c) ^ 2) = Q + ((n : ℝ) * c) ^ 2 by ring]
  exact hsplit.trans (add_le_add le_rfl hQ_bound)

section ProbShifted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Probabilistic forward-error bound for shifted general summation (two-stage chain)**:
under mean-independent roundoffs bounded by `u`, with probability at least `1 - (δ + η)` the
forward error satisfies both the partial-sum Euclidean bound and the centered/uncentered input
bound with height $h = h_{\mathrm{in}} + 2$ and $\phi_{n, h, u, \eta}$. -/
theorem measureReal_abs_shiftedForwardError_le_chain {n : ℕ} (T_in : CompTree n)
    (x : Fin n → ℝ) (c : ℝ) {d : Fin (2 * n + 1) → Ω → ℝ} {u η δ : ℝ}
    (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |shiftedForwardError T_in x c (fun idx ↦ d idx ω)| ≤
        u * azumaFactor δ * (1 + phiTree n (T_in.height + 2) u η) *
          Real.sqrt ((∑ k : Fin n, x k) ^ 2 +
            (∑ j : Fin (n - 1), (shiftedPartialSum T_in x c j) ^ 2) +
            ∑ k : Fin (n + 1), (shiftedExtSummand x c k) ^ 2) ∧
      u * azumaFactor δ * (1 + phiTree n (T_in.height + 2) u η) *
          Real.sqrt ((∑ k : Fin n, x k) ^ 2 +
            (∑ j : Fin (n - 1), (shiftedPartialSum T_in x c j) ^ 2) +
            ∑ k : Fin (n + 1), (shiftedExtSummand x c k) ^ 2) ≤
        u * azumaFactor δ * (1 + phiTree n (T_in.height + 2) u η) *
          ((n : ℝ) * |c| +
            Real.sqrt (T_in.height + 2 : ℝ) * ∑ k : Fin n, (|x k - c| + |x k|))} := by
  have hfac : 0 ≤ u * azumaFactor δ * (1 + phiTree n (T_in.height + 2) u η) :=
    mul_nonneg (mul_nonneg hu (azumaFactor_nonneg δ))
      (add_nonneg zero_le_one (phiTree_nonneg n (T_in.height + 2) hu η))
  have hbase := T_in.shiftedTree.measureReal_abs_forwardError_le_phiTree_partialSum
    (shiftedTreeInput x c) hu hη0 hη1 hδ0 hδ1 hd
  refine hbase.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [T_in.forwardError_shiftedTree, T_in.numNonLeafParentNodes_shiftedTree,
    T_in.height_shiftedTree] at hω
  change _ ≤ u * azumaFactor δ * (1 + phiTree n (T_in.height + 2) u η) *
    Real.sqrt (∑ idx : Fin (2 * n + 1),
      (T_in.shiftedTree.exactPartialSum (shiftedTreeInput x c) idx) ^ 2) at hω
  rw [T_in.sum_sq_exactPartialSum_shiftedTree] at hω
  exact ⟨hω, mul_le_mul_of_nonneg_left (shifted_sqrt_partialSum_le_inputs T_in x c) hfac⟩

/-- **Probabilistic forward-error bound for shifted general summation in terms of partial
sums**. -/
theorem measureReal_abs_shiftedForwardError_le_partialSum {n : ℕ} (T_in : CompTree n)
    (x : Fin n → ℝ) (c : ℝ) {d : Fin (2 * n + 1) → Ω → ℝ} {u η δ : ℝ}
    (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |shiftedForwardError T_in x c (fun idx ↦ d idx ω)| ≤
      u * azumaFactor δ * (1 + phiTree n (T_in.height + 2) u η) *
        Real.sqrt ((∑ k : Fin n, x k) ^ 2 +
          (∑ j : Fin (n - 1), (shiftedPartialSum T_in x c j) ^ 2) +
          ∑ k : Fin (n + 1), (shiftedExtSummand x c k) ^ 2)} :=
  (measureReal_abs_shiftedForwardError_le_chain T_in x c hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun _ hω ↦ hω.1)

/-- **Probabilistic forward-error bound for shifted general summation in terms of inputs and shift
`c`**. -/
theorem measureReal_abs_shiftedForwardError_le_inputs {n : ℕ} (T_in : CompTree n)
    (x : Fin n → ℝ) (c : ℝ) {d : Fin (2 * n + 1) → Ω → ℝ} {u η δ : ℝ}
    (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 - η)
    (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |shiftedForwardError T_in x c (fun idx ↦ d idx ω)| ≤
      u * azumaFactor δ * (1 + phiTree n (T_in.height + 2) u η) *
        ((n : ℝ) * |c| +
          Real.sqrt (T_in.height + 2 : ℝ) * ∑ k : Fin n, (|x k - c| + |x k|))} :=
  (measureReal_abs_shiftedForwardError_le_chain T_in x c hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun _ hω ↦ hω.1.trans hω.2)

end ProbShifted

/-! ### 4. Intended-Domain Non-Vacuity on Two-Input Shifted Summation -/

/-- **Intended-domain non-vacuity check on `n = 2` inputs**: on `T_in = CompTree.sequential 2`
with clustered non-constant inputs `x = ![10, 12]`, empirical-mean shift `c = 11`, `u = 1 / 16`,
`η = 1 / 8`, and `δ = 1 / 4`, the associated shifted computational tree has `11` vertices, height
`3`, and `2` non-leaf-parent nodes, centering strictly reduces the summand magnitudes, and both
probabilistic error bounds hold on a non-trivial Rademacher product space `Fin 5 → Bool`. -/
theorem exists_shiftedSummation_two_bounds :
    let T_in : CompTree 2 := CompTree.sequential 2 (by decide)
    let x : Fin 2 → ℝ := ![10, 12]
    let c : ℝ := 11
    let u : ℝ := 1 / 16; let η : ℝ := 1 / 8; let δ : ℝ := 1 / 4
    Fintype.card (TreeVertex (2 * 2 + 2)) = 11 ∧
      T_in.shiftedTree.height = 3 ∧
      T_in.shiftedTree.numNonLeafParentNodes = 2 ∧
      ∑ k : Fin 2, shiftedSummand x c k = 0 ∧
      (∀ k : Fin 2, |shiftedSummand x c k| < |x k|) ∧
      ∑ k : Fin 2, |shiftedSummand x c k| < ∑ k : Fin 2, |x k| ∧
      0 < 1 - (δ + η) ∧
      ∃ (P : Measure (Fin 5 → Bool)) (_ : IsProbabilityMeasure P)
        (d : Fin 5 → (Fin 5 → Bool) → ℝ),
        IsMeanIndepRoundoffSeq P d u ∧
        (∃ ω₁ ω₂ : Fin 5 → Bool, d 0 ω₁ ≠ d 0 ω₂) ∧
        1 - (δ + η) ≤ P.real {ω | |shiftedForwardError T_in x c (fun idx ↦ d idx ω)| ≤
          u * azumaFactor δ * (1 + phiTree 2 (T_in.height + 2) u η) *
            Real.sqrt ((∑ k : Fin 2, x k) ^ 2 +
              (∑ j : Fin (2 - 1), (shiftedPartialSum T_in x c j) ^ 2) +
              ∑ k : Fin (2 + 1), (shiftedExtSummand x c k) ^ 2)} ∧
        1 - (δ + η) ≤ P.real {ω | |shiftedForwardError T_in x c (fun idx ↦ d idx ω)| ≤
          u * azumaFactor δ * (1 + phiTree 2 (T_in.height + 2) u η) *
            ((2 : ℝ) * |c| +
              Real.sqrt (T_in.height + 2 : ℝ) * ∑ k : Fin 2, (|x k - c| + |x k|))} := by
  intro T_in x c u η δ
  have hcard : Fintype.card (TreeVertex (2 * 2 + 2)) = 11 := T_in.card_shiftedTree_vertices
  have hheight : T_in.shiftedTree.height = 3 := by simp [T_in]
  have hnl : T_in.shiftedTree.numNonLeafParentNodes = 2 := T_in.numNonLeafParentNodes_shiftedTree
  have hmean : ∑ k : Fin 2, shiftedSummand x c k = 0 := by
    rw [Fin.sum_univ_two]; norm_num [x, c]
  have hpt : ∀ k : Fin 2, |shiftedSummand x c k| < |x k| := fun k ↦ by
    fin_cases k <;> norm_num [x, c]
  have hsum_lt : ∑ k : Fin 2, |shiftedSummand x c k| < ∑ k : Fin 2, |x k| := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [x, c]
  obtain ⟨P, hP, d, hd, hne⟩ :=
    exists_nontrivial_meanIndepRoundoffSeq (m := 2 * 2 + 1) (by decide) (by norm_num [u] : 0 < u)
  exact ⟨hcard, hheight, hnl, hmean, hpt, hsum_lt, by norm_num [δ, η], P, hP, d, hd, hne,
    measureReal_abs_shiftedForwardError_le_partialSum T_in x c (by norm_num [u])
      (by norm_num [η]) (by norm_num [η]) (by norm_num [δ]) (by norm_num [δ, η]) hd,
    measureReal_abs_shiftedForwardError_le_inputs T_in x c (by norm_num [u])
      (by norm_num [η]) (by norm_num [η]) (by norm_num [δ]) (by norm_num [δ, η]) hd⟩

end Papers.arxiv_2203_15928

end
