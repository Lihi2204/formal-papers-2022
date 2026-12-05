module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jianbin Yang,
   "Approximation Theory of Wavelet Frame Based Image Restoration", arXiv:2208.10416,
   https://arxiv.org/abs/2208.10416, DOI: https://doi.org/10.1016/j.acha.2024.101712. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finsupp.Pointwise

/-!
# Shared Definitions for Wavelet Frame Image Restoration

Canonical carriers, discrete norms, 2D filter convolutions, periodized fast framelet analysis
and synthesis operators, discrete total variation, hypothesis spaces, and standing assumptions
for Jian-Feng Cai, Jae Kyu Choi, and Jianbin Yang,
*Approximation Theory of Wavelet Frame Based Image Restoration* (`arXiv:2208.10416`).

## Main declarations

* `Papers.arxiv_2208_10416.Grid`: the 2D regular pixel grid `Fin N × Fin N`.
* `Papers.arxiv_2208_10416.gridL1Norm`, `Papers.arxiv_2208_10416.gridL2NormSq`,
  `Papers.arxiv_2208_10416.gridL2Norm`, `Papers.arxiv_2208_10416.gridLinfNorm`:
  discrete $\ell_1$, $\ell_2$, and $\ell_\infty$ norms on `Grid N → ℝ`.
* `Papers.arxiv_2208_10416.matLinfOpNorm`: the $\ell_\infty$-induced operator norm
  `‖A‖_\infty = \max_i \sum_j |A_{ij}|` on `Matrix (Grid N) (Grid N) ℝ`.
* `Papers.arxiv_2208_10416.Filter1D`, `Papers.arxiv_2208_10416.Filter2D`,
  `Papers.arxiv_2208_10416.tensorFilter`, `Papers.arxiv_2208_10416.conv1D`,
  `Papers.arxiv_2208_10416.conv2D`, `Papers.arxiv_2208_10416.reflect2D`,
  `Papers.arxiv_2208_10416.upsample2D`, `Papers.arxiv_2208_10416.periodize2D`,
  `Papers.arxiv_2208_10416.pconv`: discrete filter operations on `ℤ`, `ℤ × ℤ`, and `Grid N`.
* `Papers.arxiv_2208_10416.BandIdx`, `Papers.arxiv_2208_10416.multilevelFilter`,
  `Papers.arxiv_2208_10416.waveletAnalysis`, `Papers.arxiv_2208_10416.waveletSynthesis`,
  `Papers.arxiv_2208_10416.weightedWaveletL1Norm`, `Papers.arxiv_2208_10416.waveletL1Norm`:
  multi-level tensor-product framelet decomposition and weighted $\ell_1$-norms.
* `Papers.arxiv_2208_10416.discreteTV`, `Papers.arxiv_2208_10416.coveringNum`,
  `Papers.arxiv_2208_10416.HypothesisSpace`, `Papers.arxiv_2208_10416.RelaxedHypothesisSpace`,
  `Papers.arxiv_2208_10416.IsWaveletFrameMinimizer`, `Papers.arxiv_2208_10416.AssumptionA1`,
  `Papers.arxiv_2208_10416.AssumptionA2`, `Papers.arxiv_2208_10416.fullError`,
  `Papers.arxiv_2208_10416.subsetError`: variational model, hypothesis spaces, and error
  functionals.

## Source correspondence

* `FrameApproximation_ArXiv.tex`:
  - Eq. `\label{Linear_IP_Incomplete}`, `\label{WaveletFrameModel}`
    (Section 1, lines 589–612).
  - Eq. `\label{FilterDefinition}`, `\label{Waveletl1normSimple}`
    (Section 2.1, lines 705–742).
  - Assumptions `A1`, `A2`, Eq. `\label{HypothesisSpace}`,
    Covering Number Definition (lines 790–795), Eq. `\label{DiscreteGradient}`, and Eq.
    `\label{RelaxedFeasibleSet}` (Section 2.2, lines 750–848).
  - Eq. `\label{FullExpect}` and `\label{PartialExpect}` (Section 3.1, lines 1114–1120).

## Formalization Notes

* In Assumption A2, $\Upsilon : \Gamma \to \mathbb{N}$ is paired
  with $\beta \ge -1$, whereas Theorem 2 requires $-1 < \beta < 1$ (and Theorem 4 uses
  $-1 \le \beta \le 1$). We formalize `AssumptionA2` with `β : ℝ` as a parameter and expose
  the exact hypotheses (`-1 ≤ β ∧ β ≤ 1` or `-1 < β ∧ β < 1`) on each theorem.
-/

@[expose] public section

open Finset
open scoped NNReal ENNReal Matrix Pointwise

namespace Papers.arxiv_2208_10416

/-! ### 1. Grid and Discrete Norms -/

/-- Two-dimensional regular pixel grid $\boldsymbol{\Omega} = \{0, 1, \dots, N-1\}^2$. -/
abbrev Grid (N : ℕ) : Type := Fin N × Fin N

/-- Cardinality of `Grid N` is $N^2$. -/
theorem card_grid (N : ℕ) : Fintype.card (Grid N) = N ^ 2 := by
  simp [sq]

/-- Discrete $\ell_1$-norm
$\|\mathbf{u}\|_{\ell_1(\boldsymbol{\Omega})} = \sum_{\mathbf{k}} |\mathbf{u}[\mathbf{k}]|$. -/
def gridL1Norm {N : ℕ} (u : Grid N → ℝ) : ℝ :=
  ∑ k : Grid N, |u k|

theorem gridL1Norm_def {N : ℕ} (u : Grid N → ℝ) :
    gridL1Norm u = ∑ k : Grid N, |u k| := rfl

@[simp, grind =]
theorem gridL1Norm_zero (N : ℕ) : gridL1Norm (0 : Grid N → ℝ) = 0 := by
  simp [gridL1Norm]

theorem gridL1Norm_nonneg {N : ℕ} (u : Grid N → ℝ) : 0 ≤ gridL1Norm u :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem gridL1Norm_neg {N : ℕ} (u : Grid N → ℝ) : gridL1Norm (-u) = gridL1Norm u := by
  simp [gridL1Norm]

theorem gridL1Norm_smul {N : ℕ} (c : ℝ) (u : Grid N → ℝ) :
    gridL1Norm (c • u) = |c| * gridL1Norm u := by
  simp [gridL1Norm, abs_mul, Finset.mul_sum]

theorem gridL1Norm_add_le {N : ℕ} (u v : Grid N → ℝ) :
    gridL1Norm (u + v) ≤ gridL1Norm u + gridL1Norm v := by
  simp only [gridL1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _

theorem gridL1Norm_sub_le {N : ℕ} (u v : Grid N → ℝ) :
    gridL1Norm (u - v) ≤ gridL1Norm u + gridL1Norm v := by
  simpa [sub_eq_add_neg, gridL1Norm_neg] using gridL1Norm_add_le u (-v)

/-- Squared discrete $\ell_2$-norm
$\|\mathbf{u}\|_{\ell_2(\boldsymbol{\Omega})}^2 = \sum_{\mathbf{k}} \mathbf{u}[\mathbf{k}]^2$. -/
def gridL2NormSq {N : ℕ} (u : Grid N → ℝ) : ℝ :=
  ∑ k : Grid N, u k ^ 2

theorem gridL2NormSq_def {N : ℕ} (u : Grid N → ℝ) :
    gridL2NormSq u = ∑ k : Grid N, u k ^ 2 := rfl

@[simp, grind =]
theorem gridL2NormSq_zero (N : ℕ) : gridL2NormSq (0 : Grid N → ℝ) = 0 := by
  simp [gridL2NormSq]

theorem gridL2NormSq_nonneg {N : ℕ} (u : Grid N → ℝ) : 0 ≤ gridL2NormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Discrete $\ell_2$-norm
$\|\mathbf{u}\|_{\ell_2(\boldsymbol{\Omega})} =
\sqrt{\sum_{\mathbf{k}} \mathbf{u}[\mathbf{k}]^2}$. -/
noncomputable def gridL2Norm {N : ℕ} (u : Grid N → ℝ) : ℝ :=
  Real.sqrt (gridL2NormSq u)

theorem gridL2Norm_def {N : ℕ} (u : Grid N → ℝ) :
    gridL2Norm u = Real.sqrt (gridL2NormSq u) := rfl

@[simp, grind =]
theorem gridL2Norm_sq {N : ℕ} (u : Grid N → ℝ) :
    gridL2Norm u ^ 2 = gridL2NormSq u :=
  Real.sq_sqrt (gridL2NormSq_nonneg u)

/-- Discrete $\ell_\infty$-norm
$\|\mathbf{u}\|_{\ell_\infty(\boldsymbol{\Omega})} = \sup_{\mathbf{k}} |\mathbf{u}[\mathbf{k}]|$,
matching Mathlib's product sup norm `‖u‖` on `Grid N → ℝ`. -/
noncomputable def gridLinfNorm {N : ℕ} (u : Grid N → ℝ) : ℝ := ‖u‖

theorem gridLinfNorm_def {N : ℕ} (u : Grid N → ℝ) : gridLinfNorm u = ‖u‖ := rfl

@[simp, grind =]
theorem gridLinfNorm_zero (N : ℕ) : gridLinfNorm (0 : Grid N → ℝ) = 0 := by
  simp [gridLinfNorm]

theorem gridLinfNorm_nonneg {N : ℕ} (u : Grid N → ℝ) : 0 ≤ gridLinfNorm u :=
  norm_nonneg u

theorem abs_apply_le_gridLinfNorm {N : ℕ} (u : Grid N → ℝ) (k : Grid N) :
    |u k| ≤ gridLinfNorm u := by
  simpa [gridLinfNorm, Real.norm_eq_abs] using norm_le_pi_norm u k

theorem gridLinfNorm_le_iff {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (u : Grid N → ℝ) :
    gridLinfNorm u ≤ r ↔ ∀ k : Grid N, |u k| ≤ r := by
  simpa [gridLinfNorm, Real.norm_eq_abs] using pi_norm_le_iff_of_nonneg hr (x := u)

theorem gridL1Norm_le_card_mul_gridLinfNorm {N : ℕ} (u : Grid N → ℝ) :
    gridL1Norm u ≤ (N ^ 2 : ℝ) * gridLinfNorm u := by
  calc gridL1Norm u = ∑ k : Grid N, |u k| := rfl
    _ ≤ ∑ _k : Grid N, gridLinfNorm u :=
        Finset.sum_le_sum fun k _ ↦ abs_apply_le_gridLinfNorm u k
    _ = (N ^ 2 : ℝ) * gridLinfNorm u := by simp [sq]

/-- Box membership $\mathbf{u} \in [0, M]^{\boldsymbol{\Omega}}$ implies
$\|\mathbf{u}\|_{\ell_\infty(\boldsymbol{\Omega})} \le M$. -/
theorem gridLinfNorm_le_of_mem_box {N : ℕ} {M : ℝ} (hM : 0 ≤ M) {u : Grid N → ℝ}
    (hu : ∀ k : Grid N, u k ∈ Set.Icc 0 M) : gridLinfNorm u ≤ M :=
  (gridLinfNorm_le_iff hM u).mpr fun k ↦
    abs_le.mpr ⟨by linarith [(hu k).1], (hu k).2⟩

/-- Operator norm
$\|\mathbf{A}\|_\infty = \max_{\mathbf{k}} \sum_{\mathbf{n}} |\mathbf{A}[\mathbf{k}, \mathbf{n}]|$
induced by $\ell_\infty(\boldsymbol{\Omega})$, using `Matrix.linftyOpNormedAddCommGroup`. -/
noncomputable def matLinfOpNorm {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) : ℝ :=
  @Norm.norm (Matrix (Grid N) (Grid N) ℝ) Matrix.linftyOpNormedAddCommGroup.toNorm A

theorem matLinfOpNorm_def {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) :
    matLinfOpNorm A =
      @Norm.norm (Matrix (Grid N) (Grid N) ℝ) Matrix.linftyOpNormedAddCommGroup.toNorm A := rfl

theorem matLinfOpNorm_eq_sup_sum {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) :
    matLinfOpNorm A =
      ((Finset.univ : Finset (Grid N)).sup fun i ↦ ∑ j : Grid N, ‖A i j‖₊ : ℝ≥0) := by
  rw [matLinfOpNorm_def]
  exact Matrix.linfty_opNorm_def A

theorem matLinfOpNorm_nonneg {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) :
    0 ≤ matLinfOpNorm A := by
  rw [matLinfOpNorm_eq_sup_sum]
  exact NNReal.coe_nonneg _

theorem gridLinfNorm_mulVec_le {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) (u : Grid N → ℝ) :
    gridLinfNorm (A *ᵥ u) ≤ matLinfOpNorm A * gridLinfNorm u := by
  simpa [gridLinfNorm, matLinfOpNorm] using Matrix.linfty_opNorm_mulVec A u

/-- Minimum singular value $\sigma_{\min}(\mathbf{A})$ of a matrix on `Grid N`, routed directly
through `Matrix.minSingularValue`. -/
noncomputable def matMinSingularValue {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) : ℝ :=
  Matrix.minSingularValue A

theorem matMinSingularValue_def {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) :
    matMinSingularValue A = Matrix.minSingularValue A := rfl

theorem matMinSingularValue_nonneg {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) :
    0 ≤ matMinSingularValue A :=
  Matrix.minSingularValue_nonneg A

/-- Coercivity $\sigma_{\min}(\mathbf{A})^2 \|\mathbf{u}\|_{\ell_2}^2 \le
\|\mathbf{A}\mathbf{u}\|_{\ell_2}^2$. -/
theorem sq_matMinSingularValue_mul_gridL2NormSq_le {N : ℕ}
    (A : Matrix (Grid N) (Grid N) ℝ) (u : Grid N → ℝ) :
    matMinSingularValue A ^ 2 * gridL2NormSq u ≤ gridL2NormSq (A *ᵥ u) := by
  have h := Matrix.sq_minSingularValue_mul_norm_sq_le A (WithLp.toLp 2 u)
  have hnorm_u : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Grid N))‖ ^ 2 = gridL2NormSq u := by
    simp [EuclideanSpace.norm_sq_eq, gridL2NormSq]
  have hnorm_Au :
      ‖A.toEuclideanLin (WithLp.toLp 2 u)‖ ^ 2 = gridL2NormSq (A *ᵥ u) := by
    simp [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, gridL2NormSq]
  rw [matMinSingularValue_def, ← hnorm_u, ← hnorm_Au]
  exact h

/-! ### 2. Discrete Filters, 2D Convolutions, and Periodization -/

/-- Finitely supported 1D discrete filter on `ℤ`. -/
abbrev Filter1D : Type := ℤ →₀ ℝ

/-- Finitely supported 2D discrete filter on `ℤ × ℤ`. -/
abbrev Filter2D : Type := (ℤ × ℤ) →₀ ℝ

/-- Tensor product of two 1D discrete filters $\mathbf{a}_{(\alpha_1,\alpha_2)}[k_1,k_2] =
\mathbf{a}_{\alpha_1}[k_1]\,\mathbf{a}_{\alpha_2}[k_2]$. -/
noncomputable def tensorFilter (a₁ a₂ : Filter1D) : Filter2D :=
  Finsupp.onFinset (a₁.support ×ˢ a₂.support) (fun k ↦ a₁ k.1 * a₂ k.2) fun k hk ↦ by
    rcases mul_ne_zero_iff.mp hk with ⟨h1, h2⟩
    exact Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr h1, Finsupp.mem_support_iff.mpr h2⟩

theorem tensorFilter_def (a₁ a₂ : Filter1D) :
    tensorFilter a₁ a₂ =
      Finsupp.onFinset (a₁.support ×ˢ a₂.support) (fun k ↦ a₁ k.1 * a₂ k.2) fun k hk ↦ by
        rcases mul_ne_zero_iff.mp hk with ⟨h1, h2⟩
        exact Finset.mem_product.mpr
          ⟨Finsupp.mem_support_iff.mpr h1, Finsupp.mem_support_iff.mpr h2⟩ :=
  rfl

@[simp, grind =]
theorem tensorFilter_apply (a₁ a₂ : Filter1D) (k : ℤ × ℤ) :
    tensorFilter a₁ a₂ k = a₁ k.1 * a₂ k.2 := by
  simp [tensorFilter]

/-- Standard discrete convolution $(\mathbf{a} \ast \mathbf{b})[k] = \sum_{n \in \mathbb{Z}}
\mathbf{a}[n]\,\mathbf{b}[k - n]$ on `ℤ`. -/
noncomputable def conv1D (a b : Filter1D) : Filter1D :=
  Finsupp.onFinset (a.support + b.support) (fun k ↦ ∑ n ∈ a.support, a n * b (k - n)) fun k hk ↦ by
    obtain ⟨n, hn, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rcases mul_ne_zero_iff.mp hprod with ⟨_, hb⟩
    refine Finset.mem_add.mpr ⟨n, hn, k - n, Finsupp.mem_support_iff.mpr hb, by omega⟩

theorem conv1D_def (a b : Filter1D) :
    conv1D a b =
      Finsupp.onFinset (a.support + b.support) (fun k ↦ ∑ n ∈ a.support, a n * b (k - n))
        fun k hk ↦ by
          obtain ⟨n, hn, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
          rcases mul_ne_zero_iff.mp hprod with ⟨_, hb⟩
          refine Finset.mem_add.mpr ⟨n, hn, k - n, Finsupp.mem_support_iff.mpr hb, by omega⟩ :=
  rfl

@[simp, grind =]
theorem conv1D_apply (a b : Filter1D) (k : ℤ) :
    conv1D a b k = ∑ n ∈ a.support, a n * b (k - n) := by
  simp [conv1D]

/-- Standard discrete convolution $(\mathbf{a} \ast \mathbf{b})[\mathbf{k}] =
\sum_{\mathbf{n} \in \mathbb{Z}^2} \mathbf{a}[\mathbf{n}]\,\mathbf{b}[\mathbf{k} - \mathbf{n}]$
on `ℤ × ℤ`. -/
noncomputable def conv2D (a b : Filter2D) : Filter2D :=
  Finsupp.onFinset (a.support + b.support) (fun k ↦ ∑ n ∈ a.support, a n * b (k - n)) fun k hk ↦ by
    obtain ⟨n, hn, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rcases mul_ne_zero_iff.mp hprod with ⟨_, hb⟩
    refine Finset.mem_add.mpr ⟨n, hn, k - n, Finsupp.mem_support_iff.mpr hb, by simp⟩

theorem conv2D_def (a b : Filter2D) :
    conv2D a b =
      Finsupp.onFinset (a.support + b.support) (fun k ↦ ∑ n ∈ a.support, a n * b (k - n))
        fun k hk ↦ by
          obtain ⟨n, hn, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
          rcases mul_ne_zero_iff.mp hprod with ⟨_, hb⟩
          refine Finset.mem_add.mpr ⟨n, hn, k - n, Finsupp.mem_support_iff.mpr hb, by simp⟩ :=
  rfl

@[simp, grind =]
theorem conv2D_apply (a b : Filter2D) (k : ℤ × ℤ) :
    conv2D a b k = ∑ n ∈ a.support, a n * b (k - n) := by
  simp [conv2D]

/-- Spatial reflection $\mathbf{a}[-\cdot]$ of a 2D filter. -/
noncomputable def reflect2D (a : Filter2D) : Filter2D :=
  a.mapDomain Neg.neg

theorem reflect2D_def (a : Filter2D) : reflect2D a = a.mapDomain Neg.neg := rfl

@[simp, grind =]
theorem reflect2D_apply (a : Filter2D) (k : ℤ × ℤ) : reflect2D a k = a (-k) := by
  conv_lhs => rw [reflect2D_def, ← neg_neg k]
  exact Finsupp.mapDomain_apply_of_injective neg_injective a (-k)

/-- Dyadic upsampling $\widetilde{\mathbf{a}}_l[\mathbf{k}] = \mathbf{a}[2^{-l}\mathbf{k}]$ if
$\mathbf{k} \in 2^l \mathbb{Z}^2$ and $0$ otherwise. -/
noncomputable def upsample2D (l : ℕ) (a : Filter2D) : Filter2D :=
  a.mapDomain fun k : ℤ × ℤ ↦ ((2 : ℤ) ^ l * k.1, (2 : ℤ) ^ l * k.2)

theorem upsample2D_def (l : ℕ) (a : Filter2D) :
    upsample2D l a = a.mapDomain fun k : ℤ × ℤ ↦ ((2 : ℤ) ^ l * k.1, (2 : ℤ) ^ l * k.2) := rfl

private lemma upsample2D_inj (l : ℕ) :
    Function.Injective (fun k : ℤ × ℤ ↦ ((2 : ℤ) ^ l * k.1, (2 : ℤ) ^ l * k.2)) := by
  have h2 : (2 : ℤ) ^ l ≠ 0 := pow_ne_zero l (by decide)
  intro k₁ k₂ h
  simp only [Prod.mk.injEq, mul_eq_mul_left_iff, h2, or_false] at h
  exact Prod.ext h.1 h.2

@[simp, grind =]
theorem upsample2D_apply_mul (l : ℕ) (a : Filter2D) (k : ℤ × ℤ) :
    upsample2D l a ((2 : ℤ) ^ l * k.1, (2 : ℤ) ^ l * k.2) = a k :=
  Finsupp.mapDomain_apply_of_injective (upsample2D_inj l) a k

theorem upsample2D_apply_of_not_dvd (l : ℕ) (a : Filter2D) (k : ℤ × ℤ)
    (hk : ¬((2 : ℤ) ^ l ∣ k.1 ∧ (2 : ℤ) ^ l ∣ k.2)) :
    upsample2D l a k = 0 := by
  rw [upsample2D_def]
  refine Finsupp.mapDomain_of_notMem_range a k ?_
  rintro ⟨m, hm⟩
  apply hk
  rw [Prod.mk.injEq] at hm
  exact ⟨⟨m.1, hm.1.symm⟩, ⟨m.2, hm.2.symm⟩⟩

/-- $N$-periodization operator $\mathbf{P}_N(\mathbf{a})[\mathbf{k}] =
\sum_{\mathbf{k}' \in \mathbb{Z}^2} \mathbf{a}[\mathbf{k} + N\mathbf{k}']$ on $\mathbb{Z}^2$. -/
noncomputable def periodize2D (N : ℕ) (a : Filter2D) (k : ℤ × ℤ) : ℝ :=
  ∑ m ∈ a.support with (m.1 ≡ k.1 [ZMOD N]) ∧ (m.2 ≡ k.2 [ZMOD N]), a m

theorem periodize2D_def (N : ℕ) (a : Filter2D) (k : ℤ × ℤ) :
    periodize2D N a k =
      ∑ m ∈ a.support with (m.1 ≡ k.1 [ZMOD N]) ∧ (m.2 ≡ k.2 [ZMOD N]), a m := rfl

/-- Periodic discrete convolution $(\mathbf{a} \circledast \mathbf{u})[\mathbf{k}] =
\sum_{\mathbf{n} \in \boldsymbol{\Omega}}
\mathbf{P}_N(\mathbf{a})[\mathbf{k} - \mathbf{n}]\,\mathbf{u}[\mathbf{n}]$. -/
noncomputable def pconv {N : ℕ} (a : Filter2D) (u : Grid N → ℝ) (k : Grid N) : ℝ :=
  ∑ n : Grid N, periodize2D N a ((k.1 : ℤ) - (n.1 : ℤ), (k.2 : ℤ) - (n.2 : ℤ)) * u n

theorem pconv_def {N : ℕ} (a : Filter2D) (u : Grid N → ℝ) (k : Grid N) :
    pconv a u k =
      ∑ n : Grid N, periodize2D N a ((k.1 : ℤ) - (n.1 : ℤ), (k.2 : ℤ) - (n.2 : ℤ)) * u n := rfl

/-! ### 3. Multi-Level Fast Framelet Transform and Weighted $\ell_1$-Norms -/

/-- Band index $\boldsymbol{\alpha} = (\alpha_1, \alpha_2) \in \{0, \dots, r\}^2$. -/
abbrev BandIdx (r : ℕ) : Type := Fin (r + 1) × Fin (r + 1)

/-- Multi-level cascade filter $\mathbf{a}_{l,\boldsymbol{\alpha}}$ defined inductively by
$\mathbf{a}_{0,\boldsymbol{\alpha}} = \mathbf{a}_{\boldsymbol{\alpha}}$ and
$\mathbf{a}_{l+1,\boldsymbol{\alpha}} = \widetilde{\mathbf{a}}_{l+1,\boldsymbol{\alpha}} \ast
\mathbf{a}_{l,\mathbf{0}}$. -/
noncomputable def multilevelFilter {r : ℕ} (a : BandIdx r → Filter2D) :
    ℕ → BandIdx r → Filter2D
  | 0, α => a α
  | l + 1, α => conv2D (upsample2D (l + 1) (a α)) (multilevelFilter a l (0, 0))

theorem multilevelFilter_zero {r : ℕ} (a : BandIdx r → Filter2D) (α : BandIdx r) :
    multilevelFilter a 0 α = a α := rfl

theorem multilevelFilter_succ {r : ℕ} (a : BandIdx r → Filter2D) (l : ℕ) (α : BandIdx r) :
    multilevelFilter a (l + 1) α =
      conv2D (upsample2D (l + 1) (a α)) (multilevelFilter a l (0, 0)) := rfl

/-- Framelet coefficient $(\mathbf{W}_{l,\boldsymbol{\alpha}}\mathbf{u})[\mathbf{k}] =
(\mathbf{a}_{l,\boldsymbol{\alpha}}[-\cdot] \circledast \mathbf{u})[\mathbf{k}]$. -/
noncomputable def waveletAnalysis {r N : ℕ} (a : BandIdx r → Filter2D)
    (l : ℕ) (α : BandIdx r) (u : Grid N → ℝ) : Grid N → ℝ :=
  pconv (reflect2D (multilevelFilter a l α)) u

theorem waveletAnalysis_def {r N : ℕ} (a : BandIdx r → Filter2D)
    (l : ℕ) (α : BandIdx r) (u : Grid N → ℝ) :
    waveletAnalysis a l α u = pconv (reflect2D (multilevelFilter a l α)) u := rfl

/-- Adjoint / synthesis framelet transform $\mathbf{W}^T$ for $L \ge 1$ decomposition levels,
summing over high-pass bands $(l, \boldsymbol{\alpha}) \in \{0, \dots, L-1\} \times \mathbb{B}$
and the coarsest low-pass band $(L - 1, \mathbf{0})$
(`\label{Decomposition}`–`\label{PerfectRecon}`). -/
noncomputable def waveletSynthesis {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (c : ℕ → BandIdx r → Grid N → ℝ) : Grid N → ℝ :=
  (∑ l ∈ Finset.range L, ∑ α : BandIdx r with α ≠ (0, 0),
    pconv (multilevelFilter a l α) (c l α)) +
  (if 0 < L then pconv (multilevelFilter a (L - 1) (0, 0)) (c (L - 1) (0, 0)) else 0)

theorem waveletSynthesis_def {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (c : ℕ → BandIdx r → Grid N → ℝ) :
    waveletSynthesis a L c =
      (∑ l ∈ Finset.range L, ∑ α : BandIdx r with α ≠ (0, 0),
        pconv (multilevelFilter a l α) (c l α)) +
      (if 0 < L then pconv (multilevelFilter a (L - 1) (0, 0)) (c (L - 1) (0, 0)) else 0) := rfl

/-- Weighted $\ell_1$-norm $\|\boldsymbol{\lambda} \cdot \mathbf{W}\mathbf{u}\|_1 =
\sum_{\mathbf{k} \in \boldsymbol{\Omega}} \sum_{l=0}^{L-1}
\sum_{\boldsymbol{\alpha} \in \mathbb{B}}
\lambda_{l,\boldsymbol{\alpha}}[\mathbf{k}]\,
|(\mathbf{W}_{l,\boldsymbol{\alpha}}\mathbf{u})[\mathbf{k}]|$. -/
noncomputable def weightedWaveletL1Norm {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (lam : ℕ → BandIdx r → Grid N → ℝ) (u : Grid N → ℝ) : ℝ :=
  ∑ k : Grid N, ∑ l ∈ Finset.range L, ∑ α : BandIdx r with α ≠ (0, 0),
    lam l α k * |waveletAnalysis a l α u k|

theorem weightedWaveletL1Norm_def {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (lam : ℕ → BandIdx r → Grid N → ℝ) (u : Grid N → ℝ) :
    weightedWaveletL1Norm a L lam u =
      ∑ k : Grid N, ∑ l ∈ Finset.range L, ∑ α : BandIdx r with α ≠ (0, 0),
        lam l α k * |waveletAnalysis a l α u k| := rfl

/-- Unweighted $\ell_1$-norm $\|\mathbf{W}\mathbf{u}\|_1$ of high-pass wavelet frame
coefficients. -/
noncomputable def waveletL1Norm {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (u : Grid N → ℝ) : ℝ :=
  weightedWaveletL1Norm a L (fun _ _ _ ↦ 1) u

theorem waveletL1Norm_def {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ) (u : Grid N → ℝ) :
    waveletL1Norm a L u =
      ∑ k : Grid N, ∑ l ∈ Finset.range L, ∑ α : BandIdx r with α ≠ (0, 0),
        |waveletAnalysis a l α u k| := by
  simp [waveletL1Norm, weightedWaveletL1Norm]

/-! ### 4. Discrete Total Variation, Covering Number, and Variational Model -/

/-- Discrete total variation $\|\nabla \mathbf{u}\|_1 =
\sum_{j=1}^2 \sum_{\mathbf{k}, \mathbf{k}+\mathbf{e}_j \in \boldsymbol{\Omega}}
|\mathbf{u}[\mathbf{k}+\mathbf{e}_j] - \mathbf{u}[\mathbf{k}]|$. -/
def discreteTV {N : ℕ} (u : Grid N → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (N - 1), ∑ j ∈ Finset.univ,
    if h1 : i + 1 < N then |u (⟨i + 1, h1⟩, j) - u (⟨i, by omega⟩, j)| else 0) +
  (∑ i ∈ Finset.univ, ∑ j ∈ Finset.range (N - 1),
    if h2 : j + 1 < N then |u (i, ⟨j + 1, h2⟩) - u (i, ⟨j, by omega⟩)| else 0)

theorem discreteTV_def {N : ℕ} (u : Grid N → ℝ) :
    discreteTV u =
      (∑ i ∈ Finset.range (N - 1), ∑ j ∈ Finset.univ,
        if h1 : i + 1 < N then |u (⟨i + 1, h1⟩, j) - u (⟨i, by omega⟩, j)| else 0) +
      (∑ i ∈ Finset.univ, ∑ j ∈ Finset.range (N - 1),
        if h2 : j + 1 < N then |u (i, ⟨j + 1, h2⟩) - u (i, ⟨j, by omega⟩)| else 0) := rfl

theorem discreteTV_nonneg {N : ℕ} (u : Grid N → ℝ) : 0 ≤ discreteTV u := by
  rw [discreteTV_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_)
  · split_ifs <;> positivity
  · split_ifs <;> positivity

/-- Covering number $\mathcal{N}(\mathscr{M}, r)$ of
$\mathscr{M} \subseteq \mathbb{R}^{\boldsymbol{\Omega}}$
with respect to $\|\cdot\|_{\ell_\infty(\boldsymbol{\Omega})}$, routed directly through
Mathlib's `Metric.coveringNumber`. -/
noncomputable def coveringNum {N : ℕ} (S : Set (Grid N → ℝ)) (r : ℝ) : ℕ∞ :=
  Metric.coveringNumber (Real.toNNReal r) S

theorem coveringNum_def {N : ℕ} (S : Set (Grid N → ℝ)) (r : ℝ) :
    coveringNum S r = Metric.coveringNumber (Real.toNNReal r) S := rfl

/-- Standing Assumption A1: $\sigma_{\min}(\mathbf{A}) > 0$
with lower bound $\sigma_{\min}$ and upper bound $C_\infty \ge \|\mathbf{A}\|_\infty$
independent of $|\boldsymbol{\Omega}|$. -/
def AssumptionA1 {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) (σMin CInf : ℝ) : Prop :=
  0 < σMin ∧ σMin ≤ matMinSingularValue A ∧ matLinfOpNorm A ≤ CInf

@[simp, grind =]
theorem assumptionA1_iff {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) (σMin CInf : ℝ) :
    AssumptionA1 A σMin CInf ↔
      0 < σMin ∧ σMin ≤ matMinSingularValue A ∧ matLinfOpNorm A ≤ CInf := Iff.rfl

/-- Standing Assumption A2:
$\lambda_{l,\boldsymbol{\alpha}}[\mathbf{k}] = 2^{\beta \Upsilon(l,\boldsymbol{\alpha},\mathbf{k})}$
with $\Upsilon : \Gamma \to \mathbb{N}$ bounded by $\frac{1}{2}\log_2 |\boldsymbol{\Omega}|$. -/
def AssumptionA2 {r N : ℕ} (L : ℕ) (β : ℝ) (lam : ℕ → BandIdx r → Grid N → ℝ)
    (Υ : ℕ → BandIdx r → Grid N → ℕ) : Prop :=
  ∀ l ∈ Finset.range L, ∀ α : BandIdx r, α ≠ (0, 0) → ∀ k : Grid N,
    lam l α k = (2 : ℝ) ^ (β * (Υ l α k : ℝ)) ∧
      (Υ l α k : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 2 (N ^ 2 : ℝ)

@[simp, grind =]
theorem assumptionA2_iff {r N : ℕ} (L : ℕ) (β : ℝ) (lam : ℕ → BandIdx r → Grid N → ℝ)
    (Υ : ℕ → BandIdx r → Grid N → ℕ) :
    AssumptionA2 L β lam Υ ↔
      ∀ l ∈ Finset.range L, ∀ α : BandIdx r, α ≠ (0, 0) → ∀ k : Grid N,
        lam l α k = (2 : ℝ) ^ (β * (Υ l α k : ℝ)) ∧
          (Υ l α k : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 2 (N ^ 2 : ℝ) := Iff.rfl

/-- Full-grid mean squared prediction error
$\mathcal{E}(\mathbf{u}) = \frac{1}{|\boldsymbol{\Omega}|}
\sum_{\mathbf{k} \in \boldsymbol{\Omega}}
|(\mathbf{A}\mathbf{u})[\mathbf{k}] - (\mathbf{A}\mathbf{f})[\mathbf{k}]|^2$. -/
noncomputable def fullError {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ)
    (f u : Grid N → ℝ) : ℝ :=
  gridL2NormSq (A *ᵥ u - A *ᵥ f) / (N ^ 2 : ℝ)

theorem fullError_def {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) (f u : Grid N → ℝ) :
    fullError A f u = gridL2NormSq (A *ᵥ u - A *ᵥ f) / (N ^ 2 : ℝ) := rfl

theorem fullError_nonneg {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) (f u : Grid N → ℝ) :
    0 ≤ fullError A f u :=
  div_nonneg (gridL2NormSq_nonneg _) (sq_nonneg _)

/-- Empirical mean squared error over the observed subset
$\boldsymbol{\Lambda} \subseteq \boldsymbol{\Omega}$:
$\mathcal{E}_{\boldsymbol{\Lambda}}(\mathbf{u}) = \frac{1}{|\boldsymbol{\Lambda}|}
\sum_{\mathbf{k} \in \boldsymbol{\Lambda}}
|(\mathbf{A}\mathbf{u})[\mathbf{k}] - (\mathbf{A}\mathbf{f})[\mathbf{k}]|^2$. -/
noncomputable def subsetError {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ)
    (Λ : Finset (Grid N)) (f u : Grid N → ℝ) : ℝ :=
  (∑ k ∈ Λ, ((A *ᵥ u) k - (A *ᵥ f) k) ^ 2) / (Λ.card : ℝ)

theorem subsetError_def {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ)
    (Λ : Finset (Grid N)) (f u : Grid N → ℝ) :
    subsetError A Λ f u = (∑ k ∈ Λ, ((A *ᵥ u) k - (A *ᵥ f) k) ^ 2) / (Λ.card : ℝ) := rfl

theorem subsetError_nonneg {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ)
    (Λ : Finset (Grid N)) (f u : Grid N → ℝ) :
    0 ≤ subsetError A Λ f u :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Feasible constraint set for the wavelet frame restoration model. -/
def FeasibleSet {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ)
    (Λ : Finset (Grid N)) (g : Grid N → ℝ) (M η : ℝ) : Set (Grid N → ℝ) :=
  {u | (∀ k : Grid N, u k ∈ Set.Icc 0 M) ∧
    (∑ k ∈ Λ, ((A *ᵥ u) k - g k) ^ 2) / (Λ.card : ℝ) ≤ η ^ 2}

@[simp, grind =]
theorem mem_feasibleSet_iff {N : ℕ} {A : Matrix (Grid N) (Grid N) ℝ}
    {Λ : Finset (Grid N)} {g : Grid N → ℝ} {M η : ℝ} {u : Grid N → ℝ} :
    u ∈ FeasibleSet A Λ g M η ↔
      (∀ k : Grid N, u k ∈ Set.Icc 0 M) ∧
        (∑ k ∈ Λ, ((A *ᵥ u) k - g k) ^ 2) / (Λ.card : ℝ) ≤ η ^ 2 := Iff.rfl

/-- Minimizer predicate for the wavelet frame restoration problem. -/
noncomputable def IsWaveletFrameMinimizer {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (lam : ℕ → BandIdx r → Grid N → ℝ) (A : Matrix (Grid N) (Grid N) ℝ)
    (Λ : Finset (Grid N)) (g : Grid N → ℝ) (M η : ℝ) (uStar : Grid N → ℝ) : Prop :=
  uStar ∈ FeasibleSet A Λ g M η ∧
    ∀ u ∈ FeasibleSet A Λ g M η,
      weightedWaveletL1Norm a L lam uStar ≤ weightedWaveletL1Norm a L lam u

@[simp, grind =]
theorem isWaveletFrameMinimizer_iff {r N : ℕ} {a : BandIdx r → Filter2D} {L : ℕ}
    {lam : ℕ → BandIdx r → Grid N → ℝ} {A : Matrix (Grid N) (Grid N) ℝ}
    {Λ : Finset (Grid N)} {g : Grid N → ℝ} {M η : ℝ} {uStar : Grid N → ℝ} :
    IsWaveletFrameMinimizer a L lam A Λ g M η uStar ↔
      uStar ∈ FeasibleSet A Λ g M η ∧
        ∀ u ∈ FeasibleSet A Λ g M η,
          weightedWaveletL1Norm a L lam uStar ≤ weightedWaveletL1Norm a L lam u := Iff.rfl

/-- Hypothesis space $\mathscr{M}$. -/
def HypothesisSpace {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (lam : ℕ → BandIdx r → Grid N → ℝ) (A : Matrix (Grid N) (Grid N) ℝ)
    (Λ : Finset (Grid N)) (f g : Grid N → ℝ) (M η : ℝ) : Set (Grid N → ℝ) :=
  {u | weightedWaveletL1Norm a L lam u ≤ weightedWaveletL1Norm a L lam f ∧
    u ∈ FeasibleSet A Λ g M η}

@[simp, grind =]
theorem mem_hypothesisSpace_iff {r N : ℕ} {a : BandIdx r → Filter2D} {L : ℕ}
    {lam : ℕ → BandIdx r → Grid N → ℝ} {A : Matrix (Grid N) (Grid N) ℝ}
    {Λ : Finset (Grid N)} {f g : Grid N → ℝ} {M η : ℝ} {u : Grid N → ℝ} :
    u ∈ HypothesisSpace a L lam A Λ f g M η ↔
      weightedWaveletL1Norm a L lam u ≤ weightedWaveletL1Norm a L lam f ∧
        u ∈ FeasibleSet A Λ g M η := Iff.rfl

/-- If the true image $\mathbf{f}$ is feasible, then $\mathbf{f} \in \mathscr{M}$ and any
minimizer $\mathbf{u}^{\boldsymbol{\Lambda}}$ belongs to $\mathscr{M}$. -/
theorem mem_hypothesisSpace_of_minimizer {r N : ℕ} {a : BandIdx r → Filter2D} {L : ℕ}
    {lam : ℕ → BandIdx r → Grid N → ℝ} {A : Matrix (Grid N) (Grid N) ℝ}
    {Λ : Finset (Grid N)} {f g : Grid N → ℝ} {M η : ℝ} {uStar : Grid N → ℝ}
    (hf : f ∈ FeasibleSet A Λ g M η)
    (hu : IsWaveletFrameMinimizer a L lam A Λ g M η uStar) :
    uStar ∈ HypothesisSpace a L lam A Λ f g M η :=
  ⟨hu.2 f hf, hu.1⟩

/-- Relaxed total-variation and $\ell_\infty$-bounded hypothesis space $\widetilde{\mathscr{M}}$. -/
noncomputable def RelaxedHypothesisSpace {N : ℕ} (tvBound M : ℝ) : Set (Grid N → ℝ) :=
  {u | discreteTV u ≤ tvBound ∧ gridLinfNorm u ≤ M}

@[simp, grind =]
theorem mem_relaxedHypothesisSpace_iff {N : ℕ} {tvBound M : ℝ} {u : Grid N → ℝ} :
    u ∈ RelaxedHypothesisSpace tvBound M ↔
      discreteTV u ≤ tvBound ∧ gridLinfNorm u ≤ M := Iff.rfl

end Papers.arxiv_2208_10416
