module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Luan, Yoonkyung Lee, Yunzhang Zhu, "On Measuring Model Complexity in Heteroscedastic Linear
Regression", arXiv:2204.07021 (v1), https://arxiv.org/abs/2204.07021. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heteroscedastic Model Complexity Definitions and Basic Properties

Core definitions and elementary properties for measuring model complexity in heteroscedastic linear
regression: weighted quadratic forms and bilinear pairings, empirical averages, harmonic mean of
error-variance weights and its harmonic–arithmetic mean comparison, linear regression procedures,
extended classical and predictive degrees of freedom ($\mathrm{df}_{\mathrm{F}}$ and
$\mathrm{df}_{\mathrm{R}}$), weighted training and prediction errors, and the optimal-weight,
homoscedastic-leverage, and duplicate-data remarks from Section 3 of Luan, Lee, and Zhu.

## Main declarations

- `Papers.«arxiv-2204.07021».weightedInner`,
  `Papers.«arxiv-2204.07021».weightedNormSq`: matrix-weighted bilinear pairing
  $\langle u, v \rangle_A = u^{\mathsf{T}} A v$ and weighted squared norm
  $\|v\|_A^2 = v^{\mathsf{T}} A v$.
- `Papers.«arxiv-2204.07021».meanVal`,
  `Papers.«arxiv-2204.07021».harmonicMean`: empirical average
  $\bar{w} = \frac{1}{n}\sum_{i=1}^n w_i$ and harmonic mean
  $\zeta_\tau = (\frac{1}{n}\sum_{i=1}^n \tau_i^{-1})^{-1}$, with the HM–AM inequality
  `harmonicMean_le_meanVal` and strict-equality characterization `harmonicMean_eq_meanVal_iff`.
- `Papers.«arxiv-2204.07021».dfFLinear`,
  `Papers.«arxiv-2204.07021».dfRLinear`: extended classical model degrees of
  freedom $\mathrm{df}_{\mathrm{F}} = \bar{w}^{-1} \mathrm{tr}(H T W)$ and predictive model
  degrees of freedom
  $\mathrm{df}_{\mathrm{R}} = \mathrm{df}_{\mathrm{F}} + \frac{n}{2\bar{w}}
  (\mathbb{E}[w_\ast \|h_\ast\|_T^2] - \frac{1}{n}\mathrm{tr}(W H T H^{\mathsf{T}}))$.
- `Papers.«arxiv-2204.07021».wErrT`,
  `Papers.«arxiv-2204.07021».wErrF`,
  `Papers.«arxiv-2204.07021».wErrR`,
  `Papers.«arxiv-2204.07021».wErrFHat`: weighted training error, in-sample
  prediction error, out-of-sample prediction error, and unbiased in-sample risk estimator.
- `Papers.«arxiv-2204.07021».dfFLinear_optimal_weights`,
  `Papers.«arxiv-2204.07021».dfFLinear_optimal_weights_le`: optimal-weight
  simplification $\mathrm{df}_{\mathrm{F}} = \zeta_\tau \mathrm{tr}(H)$ and deflation bound
  $\mathrm{df}_{\mathrm{F}} \le \bar{\tau}\mathrm{tr}(H)$ (Remark 3.1).
- `Papers.«arxiv-2204.07021».dfFLinear_homoscedastic_bounds`,
  `Papers.«arxiv-2204.07021».dfFLinear_homoscedastic_inf_sup_bounds`,
  `Papers.«arxiv-2204.07021».dfFLinear_homoscedastic_single_weight`: leverage
  range bounds $n \min_i h_{ii} \le \mathrm{df}_{\mathrm{F}} \le n \max_i h_{ii}$ and single-point
  attainment under equal error variances (Remark 3.2).
- `Papers.«arxiv-2204.07021».duplicate_data_rss_decomp`,
  `Papers.«arxiv-2204.07021».dfFLinear_duplicate_data_eq`: sum-of-squares
  decomposition and degrees-of-freedom invariance under replicate collapsing (Remark 3.3).

## Source correspondence

From `predictive_df_wls_arxiv.tex` (`arXiv:2204.07021v1`):
- Section 2 (`\label{sec: review_df}`, `\label{eq: dfF_unweighted}`,
  `\label{eq: dfR_unweighted}`): unweighted specializations (`dfFLinear_const_weights`,
  `dfRLinear_const_weights`, `dfRLinear_homoscedastic`).
- Section 3 (`\label{sec: extend_df}`, `\label{eq: dfF_weighted}`,
  `\label{eq: dfF_linear_weighted}`, `\label{eq: dfR_weighted}`): `wErrT`, `wErrF`, `wErrR`,
  `wOptF`, `dfFCov`, `wErrFHat`, `dfFLinear`, `dfRLinear`, `dfFLinear_smul_weights`,
  `dfRLinear_smul_weights`.
- Remark 3.1 (`\label{rmk: optimal_weights}`, `\label{eq: dfF_weighted_optimal}`):
  `harmonicMean`, `harmonicMean_le_meanVal`, `harmonicMean_eq_meanVal_iff`,
  `dfFLinear_optimal_weights`, `dfFLinear_optimal_weights_le`.
- Remark 3.2 (Equal error variances): `dfFLinear_homoscedastic`,
  `dfFLinear_homoscedastic_bounds`, `dfFLinear_homoscedastic_inf_sup_bounds`,
  `dfFLinear_homoscedastic_single_weight`.
- Remark 3.3 (Duplicate data): `duplicate_data_rss_decomp`, `dfFLinear_duplicate_data_eq`.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_07021

/-! ### Weighted Inner Products and Squared Norms -/

section WeightedForms

variable {ι : Type*} [Fintype ι]

/-- Matrix-weighted bilinear pairing $\langle u, v \rangle_A = u^{\mathsf{T}} A v$ for vectors
`u v : ι → ℝ` and matrix `A : Matrix ι ι ℝ`. -/
def weightedInner (A : Matrix ι ι ℝ) (u v : ι → ℝ) : ℝ :=
  u ⬝ᵥ (A *ᵥ v)

/-- Definitional equation for `weightedInner`. -/
lemma weightedInner_def (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    weightedInner A u v = u ⬝ᵥ (A *ᵥ v) := rfl

/-- Coordinate expansion of `weightedInner`. -/
lemma weightedInner_eq_sum (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    weightedInner A u v = ∑ i : ι, ∑ j : ι, u i * A i j * v j := by
  simp only [weightedInner_def, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- Diagonal specialization of `weightedInner`. -/
@[simp, grind =]
lemma weightedInner_diagonal [DecidableEq ι] (d u v : ι → ℝ) :
    weightedInner (Matrix.diagonal d) u v = ∑ i : ι, d i * u i * v i := by
  simp only [weightedInner_def, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[simp, grind =]
lemma weightedInner_one [DecidableEq ι] (u v : ι → ℝ) :
    weightedInner (1 : Matrix ι ι ℝ) u v = u ⬝ᵥ v := by
  simp [weightedInner_def]

lemma weightedInner_comm_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : ι → ℝ) :
    weightedInner A u v = weightedInner A v u := by
  rw [weightedInner_def, weightedInner_def, Matrix.dotProduct_mulVec, dotProduct_comm,
    ← Matrix.mulVec_transpose, hA.eq]

lemma weightedInner_sub_left (A : Matrix ι ι ℝ) (u₁ u₂ v : ι → ℝ) :
    weightedInner A (u₁ - u₂) v = weightedInner A u₁ v - weightedInner A u₂ v := by
  simp [weightedInner_def, sub_dotProduct]

lemma weightedInner_sub_right (A : Matrix ι ι ℝ) (u v₁ v₂ : ι → ℝ) :
    weightedInner A u (v₁ - v₂) = weightedInner A u v₁ - weightedInner A u v₂ := by
  simp [weightedInner_def, Matrix.mulVec_sub, dotProduct_sub]

lemma weightedInner_add_left (A : Matrix ι ι ℝ) (u₁ u₂ v : ι → ℝ) :
    weightedInner A (u₁ + u₂) v = weightedInner A u₁ v + weightedInner A u₂ v := by
  simp [weightedInner_def, add_dotProduct]

lemma weightedInner_add_right (A : Matrix ι ι ℝ) (u v₁ v₂ : ι → ℝ) :
    weightedInner A u (v₁ + v₂) = weightedInner A u v₁ + weightedInner A u v₂ := by
  simp [weightedInner_def, Matrix.mulVec_add, dotProduct_add]

lemma weightedInner_smul_left (A : Matrix ι ι ℝ) (c : ℝ) (u v : ι → ℝ) :
    weightedInner A (c • u) v = c * weightedInner A u v := by
  simp [weightedInner_def, smul_dotProduct, smul_eq_mul]

lemma weightedInner_smul_right (A : Matrix ι ι ℝ) (c : ℝ) (u v : ι → ℝ) :
    weightedInner A u (c • v) = c * weightedInner A u v := by
  simp [weightedInner_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Matrix-weighted squared norm $\|v\|_A^2 = v^{\mathsf{T}} A v$. -/
def weightedNormSq (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  weightedInner A v v

/-- Definitional equation for `weightedNormSq`. -/
lemma weightedNormSq_def (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    weightedNormSq A v = v ⬝ᵥ (A *ᵥ v) := rfl

/-- Diagonal specialization of `weightedNormSq`: $\|v\|_{\mathrm{diag}(d)}^2 = \sum_i d_i v_i^2$. -/
@[simp, grind =]
lemma weightedNormSq_diagonal [DecidableEq ι] (d v : ι → ℝ) :
    weightedNormSq (Matrix.diagonal d) v = ∑ i : ι, d i * v i ^ 2 := by
  simp only [weightedNormSq, weightedInner_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Identity-weighted squared norm $\|v\|_I^2 = \sum_i v_i^2$. -/
@[simp, grind =]
lemma weightedNormSq_one [DecidableEq ι] (v : ι → ℝ) :
    weightedNormSq (1 : Matrix ι ι ℝ) v = ∑ i : ι, v i ^ 2 := by
  simp only [weightedNormSq, weightedInner_one, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

lemma weightedNormSq_sub_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : ι → ℝ) :
    weightedNormSq A (u - v) =
      weightedNormSq A u - 2 * weightedInner A u v + weightedNormSq A v := by
  simp only [weightedNormSq, weightedInner_sub_left, weightedInner_sub_right]
  rw [weightedInner_comm_of_isSymm hA v u]
  ring

lemma weightedNormSq_diagonal_nonneg [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (v : ι → ℝ) : 0 ≤ weightedNormSq (Matrix.diagonal d) v := by
  rw [weightedNormSq_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)

lemma weightedNormSq_diagonal_pos [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {v : ι → ℝ} (hv : v ≠ 0) : 0 < weightedNormSq (Matrix.diagonal d) v := by
  rw [weightedNormSq_diagonal]
  have hne : ∃ i : ι, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ _, mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)⟩

lemma weightedNormSq_one_nonneg [DecidableEq ι] (v : ι → ℝ) :
    0 ≤ weightedNormSq (1 : Matrix ι ι ℝ) v := by
  rw [weightedNormSq_one]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

lemma weightedNormSq_one_pos [DecidableEq ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < weightedNormSq (1 : Matrix ι ι ℝ) v := by
  rw [weightedNormSq_one]
  have hne : ∃ i : ι, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩

end WeightedForms

/-! ### Empirical Mean and Harmonic Mean ($\bar{w}$, $\zeta_\tau$) -/

section Means

variable {ι : Type*} [Fintype ι]

/-- Empirical arithmetic mean $\bar{v} = \frac{1}{|\iota|} \sum_{i \in \iota} v_i$. -/
def meanVal (v : ι → ℝ) : ℝ :=
  (∑ i : ι, v i) / (Fintype.card ι : ℝ)

/-- Definitional equation for `meanVal`. -/
lemma meanVal_def (v : ι → ℝ) :
    meanVal v = (∑ i : ι, v i) / (Fintype.card ι : ℝ) := rfl

lemma meanVal_pos [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    0 < meanVal v := by
  rw [meanVal_def]
  exact div_pos (Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty)
    (Nat.cast_pos.mpr Fintype.card_pos)

lemma meanVal_const [Nonempty ι] (c : ℝ) :
    meanVal (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [meanVal_def, hcard]

lemma meanVal_smul (c : ℝ) (v : ι → ℝ) :
    meanVal (fun i ↦ c * v i) = c * meanVal v := by
  simp [meanVal_def, ← Finset.mul_sum, mul_div_assoc]

/-- Empirical harmonic mean $\zeta_\tau = \left(\frac{1}{|\iota|} \sum_{i \in \iota} \tau_i^{-1}
\right)^{-1}$ of positive variance-modulation factors $\tau_i$. -/
def harmonicMean (τ : ι → ℝ) : ℝ :=
  (meanVal (fun i ↦ (τ i)⁻¹))⁻¹

/-- Definitional equation for `harmonicMean`. -/
lemma harmonicMean_def (τ : ι → ℝ) :
    harmonicMean τ = ((∑ i : ι, (τ i)⁻¹) / (Fintype.card ι : ℝ))⁻¹ := rfl

lemma harmonicMean_eq_inv_meanVal (τ : ι → ℝ) :
    harmonicMean τ = (meanVal (fun i ↦ (τ i)⁻¹))⁻¹ := rfl

lemma meanVal_inv_eq_inv_harmonicMean (τ : ι → ℝ) :
    meanVal (fun i ↦ (τ i)⁻¹) = (harmonicMean τ)⁻¹ := (inv_inv _).symm

lemma harmonicMean_pos [Nonempty ι] {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    0 < harmonicMean τ :=
  inv_pos.mpr (meanVal_pos fun i ↦ inv_pos.mpr (hτ i))

lemma harmonicMean_const [Nonempty ι] {c : ℝ} :
    harmonicMean (fun _ : ι ↦ c) = c := by
  simp [harmonicMean, meanVal_const]

/-- Cauchy--Schwarz product bound: for positive $\tau_i$,
$|\iota|^2 \le (\sum_i \tau_i) (\sum_i \tau_i^{-1})$, with exact remainder
$\frac{1}{2} \sum_{i,j} (\sqrt{\tau_i / \tau_j} - \sqrt{\tau_j / \tau_i})^2$. -/
lemma sq_card_le_sum_mul_sum_inv {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    ((Fintype.card ι : ℝ)) ^ 2 ≤ (∑ i : ι, τ i) * (∑ i : ι, (τ i)⁻¹) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ Real.sqrt (τ i)) (fun i ↦ Real.sqrt (τ i)⁻¹)
  have hlhs : ∑ i : ι, Real.sqrt (τ i) * Real.sqrt (τ i)⁻¹ = (Fintype.card ι : ℝ) := by
    calc ∑ i : ι, Real.sqrt (τ i) * Real.sqrt (τ i)⁻¹
        = ∑ i : ι, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Real.sqrt_mul (hτ i).le, mul_inv_cancel₀ (hτ i).ne', Real.sqrt_one]
      _ = (Fintype.card ι : ℝ) := by simp
  have hrhs1 : ∑ i : ι, (Real.sqrt (τ i)) ^ 2 = ∑ i : ι, τ i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hτ i).le
  have hrhs2 : ∑ i : ι, (Real.sqrt (τ i)⁻¹) ^ 2 = ∑ i : ι, (τ i)⁻¹ :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (inv_nonneg.mpr (hτ i).le)
  simpa only [hlhs, hrhs1, hrhs2] using hcs

/-- **Harmonic–arithmetic mean inequality** (Remark 3.1): for strictly positive variance weights
$\tau_i > 0$, $\zeta_\tau \le \bar{\tau}$. -/
theorem harmonicMean_le_meanVal [Nonempty ι] {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    harmonicMean τ ≤ meanVal τ := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_inv : 0 < ∑ i : ι, (τ i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hτ i)) Finset.univ_nonempty
  have hcs := sq_card_le_sum_mul_sum_inv hτ
  rw [harmonicMean_def, meanVal_def, inv_div]
  rw [div_le_div_iff₀ hsum_inv hcard]
  linarith

/-- **Harmonic–arithmetic mean equality characterization** (Remark 3.1): for strictly positive
$\tau_i > 0$, $\zeta_\tau = \bar{\tau}$ if and only if all $\tau_i$ are equal. -/
theorem harmonicMean_eq_meanVal_iff [Nonempty ι] {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    harmonicMean τ = meanVal τ ↔ ∀ i j : ι, τ i = τ j := by
  constructor
  · intro heq i j
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_inv : 0 < ∑ k : ι, (τ k)⁻¹ :=
      Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hτ k)) Finset.univ_nonempty
    rw [harmonicMean_def, meanVal_def, inv_div, div_eq_div_iff hsum_inv.ne' hcard.ne'] at heq
    have hdiff : ∑ a : ι, ∑ b : ι, (τ a - τ b) ^ 2 / (τ a * τ b) = 0 := by
      have hterm : ∀ a b : ι,
          (τ a - τ b) ^ 2 / (τ a * τ b) = τ a * (τ b)⁻¹ + τ b * (τ a)⁻¹ - 2 := fun a b ↦ by
        have ha := (hτ a).ne'
        have hb := (hτ b).ne'
        field_simp [ha, hb]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      have hprod : (∑ a : ι, τ a) * (∑ b : ι, (τ b)⁻¹) = (Fintype.card ι : ℝ) ^ 2 := by
        linarith
      have hprod' : (∑ a : ι, (τ a)⁻¹) * (∑ b : ι, τ b) = (Fintype.card ι : ℝ) ^ 2 := by
        linarith
      have hsum_comm : ∑ a : ι, (∑ b : ι, τ b) * (τ a)⁻¹ =
          (∑ b : ι, τ b) * (∑ a : ι, (τ a)⁻¹) := by
        rw [← Finset.mul_sum]
      nlinarith
    have hnonneg : ∀ a ∈ (Finset.univ : Finset ι),
        0 ≤ ∑ b : ι, (τ a - τ b) ^ 2 / (τ a * τ b) := fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ div_nonneg (sq_nonneg _) (mul_pos (hτ a) (hτ b)).le
    have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff i (Finset.mem_univ i)
    have hnonneg_i : ∀ b ∈ (Finset.univ : Finset ι),
        0 ≤ (τ i - τ b) ^ 2 / (τ i * τ b) := fun b _ ↦
      div_nonneg (sq_nonneg _) (mul_pos (hτ i) (hτ b)).le
    have hij_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg_i).mp hi_zero j (Finset.mem_univ j)
    have hsq : (τ i - τ j) ^ 2 = 0 := by
      have hmul := (div_eq_zero_iff.mp hij_zero).resolve_right (mul_pos (hτ i) (hτ j)).ne'
      exact hmul
    linarith [sq_eq_zero_iff.mp hsq]
  · intro hconst
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hτ_eq : τ = fun _ ↦ τ i₀ := funext fun i ↦ hconst i i₀
    rw [hτ_eq, harmonicMean_const, meanVal_const]

end Means

/-! ### Weighted Errors and Extended Model Degrees of Freedom -/

section WeightedErrorsAndDF

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Weighted training error
$\mathrm{wErrT}_{X, y} = \frac{1}{n} \sum_{i=1}^n w_i (y_i - \hat{\mu}_i)^2$
for evaluation weights $w$, observed responses $y$, and fitted values $\hat{\mu}$. -/
def wErrT (w y μHat : ι → ℝ) : ℝ :=
  (∑ i : ι, w i * (y i - μHat i) ^ 2) / (Fintype.card ι : ℝ)

/-- Definitional equation for `wErrT`. -/
lemma wErrT_def (w y μHat : ι → ℝ) :
    wErrT w y μHat = (∑ i : ι, w i * (y i - μHat i) ^ 2) / (Fintype.card ι : ℝ) := rfl

/-- Weighted quadratic form representation
$\mathrm{wErrT}_{X, y} = \frac{1}{n} \|y - \hat{\mu}\|_W^2$. -/
lemma wErrT_eq_weightedNormSq [DecidableEq ι] (w y μHat : ι → ℝ) :
    wErrT w y μHat = weightedNormSq (Matrix.diagonal w) (y - μHat) / (Fintype.card ι : ℝ) := by
  simp [wErrT_def, weightedNormSq_diagonal]

/-- Weighted in-sample prediction error
$\mathrm{wErrF}_{X, y} = \frac{1}{n} \mathbb{E}[\|\tilde{y} - \hat{\mu}\|_W^2 \mid X, y]$
evaluated at a fixed fitted vector $\hat{\mu}$ against an independent response copy $\tilde{y}$
under measure `P`. -/
def wErrF (P : Measure Ω) (w : ι → ℝ) (yTilde : Ω → ι → ℝ) (μHat : ι → ℝ) : ℝ :=
  (∫ ω, (∑ i : ι, w i * (yTilde ω i - μHat i) ^ 2) ∂P) / (Fintype.card ι : ℝ)

/-- Definitional equation for `wErrF`. -/
lemma wErrF_def (P : Measure Ω) (w : ι → ℝ) (yTilde : Ω → ι → ℝ) (μHat : ι → ℝ) :
    wErrF P w yTilde μHat =
      (∫ ω, (∑ i : ι, w i * (yTilde ω i - μHat i) ^ 2) ∂P) / (Fintype.card ι : ℝ) := rfl

/-- Weighted out-of-sample prediction error
$\mathrm{wErrR}_{X, y} = \mathbb{E}[w_\ast (y_\ast - \hat{\mu}_\ast)^2 \mid X, y]$
for a test pair $(x_\ast, y_\ast)$ under measure `P`. -/
def wErrR (P : Measure Ω) (wStar yStar μHatStar : Ω → ℝ) : ℝ :=
  ∫ ω, wStar ω * (yStar ω - μHatStar ω) ^ 2 ∂P

/-- Definitional equation for `wErrR`. -/
lemma wErrR_def (P : Measure Ω) (wStar yStar μHatStar : Ω → ℝ) :
    wErrR P wStar yStar μHatStar = ∫ ω, wStar ω * (yStar ω - μHatStar ω) ^ 2 ∂P := rfl

/-- Weighted expected in-sample optimism
$\mathrm{wOptF}_X = \frac{2}{n} \sum_{i=1}^n w_i \mathrm{Cov}(y_i, \hat{\mu}_i \mid X)$. -/
def wOptF (P : Measure Ω) (w : ι → ℝ) (y μHat : ι → Ω → ℝ) : ℝ :=
  (2 / (Fintype.card ι : ℝ)) * ∑ i : ι, w i * cov[y i, μHat i; P]

/-- Definitional equation for `wOptF`. -/
lemma wOptF_def (P : Measure Ω) (w : ι → ℝ) (y μHat : ι → Ω → ℝ) :
    wOptF P w y μHat = (2 / (Fintype.card ι : ℝ)) * ∑ i : ι, w i * cov[y i, μHat i; P] := rfl

/-- Covariance-based extended classical model degrees of freedom
$\mathrm{df}_{\mathrm{F}} = \sum_{i=1}^n \frac{w_i}{\bar{w}}
\frac{\mathrm{Cov}(y_i, \hat{\mu}_i \mid X)}{\sigma_\varepsilon^2}$
(Equation (3.1) / `\label{eq: dfF_weighted}`). -/
def dfFCov (P : Measure Ω) (σSq : ℝ) (w : ι → ℝ) (y μHat : ι → Ω → ℝ) : ℝ :=
  ∑ i : ι, (w i / meanVal w) * (cov[y i, μHat i; P] / σSq)

/-- Definitional equation for `dfFCov`. -/
lemma dfFCov_def (P : Measure Ω) (σSq : ℝ) (w : ι → ℝ) (y μHat : ι → Ω → ℝ) :
    dfFCov P σSq w y μHat = ∑ i : ι, (w i / meanVal w) * (cov[y i, μHat i; P] / σSq) := rfl

/-- Relation between `wOptF` and `dfFCov`:
$\mathrm{wOptF}_X = \frac{2}{n} \bar{w} \sigma_\varepsilon^2 \mathrm{df}_{\mathrm{F}}$. -/
lemma wOptF_eq_dfFCov [Nonempty ι] {P : Measure Ω} {σSq : ℝ} (hσ : σSq ≠ 0)
    {w : ι → ℝ} (hw : meanVal w ≠ 0) (y μHat : ι → Ω → ℝ) :
    wOptF P w y μHat =
      (2 / (Fintype.card ι : ℝ)) * meanVal w * σSq * dfFCov P σSq w y μHat := by
  rw [wOptF_def, dfFCov_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hσ, hw]

/-- Scaling invariance of `dfFCov` with respect to positive rescaling of the evaluation weights
$w$. -/
lemma dfFCov_smul_weights {P : Measure Ω} {σSq c : ℝ} (hc : c ≠ 0)
    (w : ι → ℝ) (y μHat : ι → Ω → ℝ) :
    dfFCov P σSq (fun i ↦ c * w i) y μHat = dfFCov P σSq w y μHat := by
  simp only [dfFCov_def, meanVal_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_div_mul_left _ _ hc]

/-- Unbiased in-sample risk estimator
$\widehat{\mathrm{wErrF}} = \mathrm{wErrT}_{X, y} + \frac{2}{n} \bar{w} \sigma_\varepsilon^2
\mathrm{df}_{\mathrm{F}}$. -/
def wErrFHat (σSq dfF : ℝ) (w y μHat : ι → ℝ) : ℝ :=
  wErrT w y μHat + (2 / (Fintype.card ι : ℝ)) * meanVal w * σSq * dfF

/-- Definitional equation for `wErrFHat`. -/
lemma wErrFHat_def (σSq dfF : ℝ) (w y μHat : ι → ℝ) :
    wErrFHat σSq dfF w y μHat =
      wErrT w y μHat + (2 / (Fintype.card ι : ℝ)) * meanVal w * σSq * dfF := rfl

section LinearProcedures

variable [DecidableEq ι]

/-- Extended classical model degrees of freedom for a linear procedure with hat matrix $H$,
variance-modulation vector $\tau$ ($T = \mathrm{diag}(\tau)$), and evaluation weights $w$
($W = \mathrm{diag}(w)$):
$\mathrm{df}_{\mathrm{F}} = \frac{1}{\bar{w}} \mathrm{tr}(H T W)$
(Equation (3.2) / `\label{eq: dfF_linear_weighted}`). -/
def dfFLinear (H : Matrix ι ι ℝ) (τ w : ι → ℝ) : ℝ :=
  (H * Matrix.diagonal τ * Matrix.diagonal w).trace / meanVal w

/-- Definitional equation for `dfFLinear`. -/
lemma dfFLinear_def (H : Matrix ι ι ℝ) (τ w : ι → ℝ) :
    dfFLinear H τ w = (H * Matrix.diagonal τ * Matrix.diagonal w).trace / meanVal w := rfl

/-- Sum expansion of `dfFLinear`:
$\mathrm{df}_{\mathrm{F}} = \sum_{i=1}^n \frac{w_i}{\bar{w}} h_{ii} \tau_i$. -/
lemma dfFLinear_eq_sum (H : Matrix ι ι ℝ) (τ w : ι → ℝ) :
    dfFLinear H τ w = ∑ i : ι, (w i / meanVal w) * H i i * τ i := by
  rw [dfFLinear_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Scaling invariance of `dfFLinear` under nonzero rescaling of $w$. -/
lemma dfFLinear_smul_weights {c : ℝ} (hc : c ≠ 0) (H : Matrix ι ι ℝ) (τ w : ι → ℝ) :
    dfFLinear H τ (fun i ↦ c * w i) = dfFLinear H τ w := by
  simp only [dfFLinear_eq_sum, meanVal_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_div_mul_left _ _ hc]

/-- Under constant evaluation weights and constant error variances ($\tau_i = 1$), `dfFLinear`
reduces to $\mathrm{tr}(H)$. -/
lemma dfFLinear_const_weights [Nonempty ι] {c : ℝ} (hc : c ≠ 0) (H : Matrix ι ι ℝ) :
    dfFLinear H (fun _ ↦ 1) (fun _ ↦ c) = H.trace := by
  rw [dfFLinear_eq_sum, meanVal_const, Matrix.trace]
  simp [hc]

/-- Extended predictive model degrees of freedom for a linear procedure with hat matrix $H$,
variance-modulation vector $\tau$, evaluation weights $w$, and out-of-sample weighted squared
hat-vector norm expectation $E_{\mathrm{oos}} = \mathbb{E}[w_\ast \|h_\ast\|_T^2 \mid X]$:
$\mathrm{df}_{\mathrm{R}} = \mathrm{df}_{\mathrm{F}} + \frac{n}{2\bar{w}}
\left(E_{\mathrm{oos}} - \frac{1}{n}\mathrm{tr}(W H T H^{\mathsf{T}})\right)$
(Equation (3.6) / `\label{eq: dfR_weighted}`). -/
def dfRLinear (H : Matrix ι ι ℝ) (τ w : ι → ℝ) (oosWeightedNormSqExp : ℝ) : ℝ :=
  dfFLinear H τ w +
    ((Fintype.card ι : ℝ) / (2 * meanVal w)) *
      (oosWeightedNormSqExp -
        (Matrix.diagonal w * H * Matrix.diagonal τ * Hᵀ).trace / (Fintype.card ι : ℝ))

/-- Definitional equation for `dfRLinear`. -/
lemma dfRLinear_def (H : Matrix ι ι ℝ) (τ w : ι → ℝ) (oosWeightedNormSqExp : ℝ) :
    dfRLinear H τ w oosWeightedNormSqExp =
      dfFLinear H τ w +
        ((Fintype.card ι : ℝ) / (2 * meanVal w)) *
          (oosWeightedNormSqExp -
            (Matrix.diagonal w * H * Matrix.diagonal τ * Hᵀ).trace / (Fintype.card ι : ℝ)) := rfl

/-- Scaling invariance of `dfRLinear` when both $w$ and $w_\ast$ are scaled by $c \neq 0$. -/
lemma dfRLinear_smul_weights {c : ℝ} (hc : c ≠ 0) (H : Matrix ι ι ℝ) (τ w : ι → ℝ)
    (oosWeightedNormSqExp : ℝ) :
    dfRLinear H τ (fun i ↦ c * w i) (c * oosWeightedNormSqExp) =
      dfRLinear H τ w oosWeightedNormSqExp := by
  have hdiag : Matrix.diagonal (fun i ↦ c * w i) = c • Matrix.diagonal w := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [dfRLinear_def, dfRLinear_def, dfFLinear_smul_weights hc, meanVal_smul, hdiag]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hpull : c * oosWeightedNormSqExp -
      c * (Matrix.diagonal w * H * Matrix.diagonal τ * Hᵀ).trace / (Fintype.card ι : ℝ) =
      c * (oosWeightedNormSqExp -
        (Matrix.diagonal w * H * Matrix.diagonal τ * Hᵀ).trace / (Fintype.card ι : ℝ)) := by
    ring
  rw [hpull]
  have hcancel : (Fintype.card ι : ℝ) / (2 * (c * meanVal w)) * (c * (oosWeightedNormSqExp -
      (Matrix.diagonal w * H * Matrix.diagonal τ * Hᵀ).trace / (Fintype.card ι : ℝ))) =
      (Fintype.card ι : ℝ) / (2 * meanVal w) * (oosWeightedNormSqExp -
        (Matrix.diagonal w * H * Matrix.diagonal τ * Hᵀ).trace / (Fintype.card ι : ℝ)) := by
    by_cases hw : meanVal w = 0
    · simp [hw]
    · field_simp [hc, hw]
  rw [hcancel]

/-- Specialization of `dfRLinear` to constant evaluation weights $w \equiv c > 0$:
$\mathrm{df}_{\mathrm{R}} = \mathrm{df}_{\mathrm{F}} + \frac{n}{2}
\left(\mathbb{E}[\|h_\ast\|_T^2 \mid X] - \frac{1}{n} \mathrm{tr}(H T H^{\mathsf{T}})\right)$. -/
lemma dfRLinear_const_weights [Nonempty ι] {c : ℝ} (hc : c ≠ 0) (H : Matrix ι ι ℝ)
    (τ : ι → ℝ) (oosNormSqExp : ℝ) :
    dfRLinear H τ (fun _ ↦ c) (c * oosNormSqExp) =
      dfFLinear H τ (fun _ ↦ 1) +
        ((Fintype.card ι : ℝ) / 2) *
          (oosNormSqExp - (H * Matrix.diagonal τ * Hᵀ).trace / (Fintype.card ι : ℝ)) := by
  have h1 : (fun _ : ι ↦ c) = (fun i ↦ c * (1 : ℝ)) := by ext; ring
  rw [h1, dfRLinear_smul_weights hc, dfRLinear_def, meanVal_const]
  have hdiag1 : Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
  rw [hdiag1, Matrix.one_mul, mul_one]

/-- Specialization of `dfRLinear` to the homoscedastic unweighted setting ($w \equiv 1$,
$\tau \equiv 1$):
$\mathrm{df}_{\mathrm{R}} = \mathrm{tr}(H) + \frac{n}{2}(\mathbb{E}[\|h_\ast\|^2 \mid X] -
\frac{1}{n} \mathrm{tr}(H^{\mathsf{T}} H))$ (Equation (2.5) / `\label{eq: dfR_unweighted}`). -/
lemma dfRLinear_homoscedastic [Nonempty ι] (H : Matrix ι ι ℝ) (oosNormSqExp : ℝ) :
    dfRLinear H (fun _ ↦ 1) (fun _ ↦ 1) oosNormSqExp =
      H.trace + ((Fintype.card ι : ℝ) / 2) *
        (oosNormSqExp - (Hᵀ * H).trace / (Fintype.card ι : ℝ)) := by
  have h := dfRLinear_const_weights (c := 1) one_ne_zero H (fun _ ↦ 1) oosNormSqExp
  rw [one_mul] at h
  rw [h, dfFLinear_const_weights one_ne_zero, Matrix.diagonal_one, Matrix.mul_one,
    Matrix.trace_mul_comm H Hᵀ]

/-! ### Remarks 3.1, 3.2, and 3.3 -/

/-- **Remark 3.1 (Optimal weights)** (`\label{rmk: optimal_weights}`,
`\label{eq: dfF_weighted_optimal}`):
when evaluation weights are proportional to inverse error variances, $w_i = c / \tau_i$ ($c \neq 0$,
$\tau_i > 0$), we have $\mathrm{df}_{\mathrm{F}} = \zeta_\tau \mathrm{tr}(H)$. -/
theorem dfFLinear_optimal_weights {c : ℝ} (hc : c ≠ 0) (H : Matrix ι ι ℝ) {τ : ι → ℝ}
    (hτ : ∀ i, 0 < τ i) :
    dfFLinear H τ (fun i ↦ c * (τ i)⁻¹) = harmonicMean τ * H.trace := by
  rw [dfFLinear_smul_weights hc, dfFLinear_def, harmonicMean]
  have hTW : Matrix.diagonal τ * Matrix.diagonal (fun i ↦ (τ i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ τ i * (τ i)⁻¹) = fun _ ↦ (1 : ℝ) :=
      funext fun i ↦ mul_inv_cancel₀ (hτ i).ne'
    rw [h1, Matrix.diagonal_one]
  rw [Matrix.mul_assoc, hTW, Matrix.mul_one, div_eq_inv_mul]

/-- **Remark 3.1 (Deflation inequality)**: under optimal weights $w_i = c / \tau_i$ ($c \neq 0$,
$\tau_i > 0$) and $\mathrm{tr}(H) \ge 0$, $\mathrm{df}_{\mathrm{F}} = \zeta_\tau \mathrm{tr}(H)
\le \bar{\tau} \mathrm{tr}(H)$, with strict inequality whenever $\mathrm{tr}(H) > 0$ and the
$\tau_i$ are not all equal. -/
theorem dfFLinear_optimal_weights_le [Nonempty ι] {c : ℝ} (hc : c ≠ 0) (H : Matrix ι ι ℝ)
    {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) (htr : 0 ≤ H.trace) :
    dfFLinear H τ (fun i ↦ c * (τ i)⁻¹) ≤ meanVal τ * H.trace := by
  rw [dfFLinear_optimal_weights hc H hτ]
  exact mul_le_mul_of_nonneg_right (harmonicMean_le_meanVal hτ) htr

/-- **Remark 3.2 (Equal error variances)**: when $\tau_i = 1$ for all $i$,
$\mathrm{df}_{\mathrm{F}} = \sum_{i=1}^n (w_i / \bar{w}) h_{ii}$. -/
theorem dfFLinear_homoscedastic (H : Matrix ι ι ℝ) (w : ι → ℝ) :
    dfFLinear H (fun _ ↦ 1) w = ∑ i : ι, (w i / meanVal w) * H i i := by
  simp [dfFLinear_eq_sum]

/-- **Remark 3.2 (Leverage range bounds)**: when $\tau_i = 1$ and $w_i > 0$ for all $i$,
for any lower and upper bounds $L \le h_{ii} \le U$ on the leverages,
$n L \le \mathrm{df}_{\mathrm{F}} \le n U$. In particular, taking $L = \min_i h_{ii}$ and
$U = \max_i h_{ii}$ gives $n \min_i h_{ii} \le \mathrm{df}_{\mathrm{F}} \le n \max_i h_{ii}$. -/
theorem dfFLinear_homoscedastic_bounds [Nonempty ι] (H : Matrix ι ι ℝ) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {L U : ℝ} (hL : ∀ i, L ≤ H i i) (hU : ∀ i, H i i ≤ U) :
    (Fintype.card ι : ℝ) * L ≤ dfFLinear H (fun _ ↦ 1) w ∧
      dfFLinear H (fun _ ↦ 1) w ≤ (Fintype.card ι : ℝ) * U := by
  have hwbar : 0 < meanVal w := meanVal_pos hw
  have hsum_norm : ∑ i : ι, w i / meanVal w = (Fintype.card ι : ℝ) := by
    rw [← Finset.sum_div, meanVal_def]
    have hsum : 0 < ∑ i : ι, w i := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hsum.ne', hcard.ne']
  rw [dfFLinear_homoscedastic]
  constructor
  · calc (Fintype.card ι : ℝ) * L
        = (∑ i : ι, w i / meanVal w) * L := by rw [hsum_norm]
      _ = ∑ i : ι, (w i / meanVal w) * L := Finset.sum_mul ..
      _ ≤ ∑ i : ι, (w i / meanVal w) * H i i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hL i) (div_pos (hw i) hwbar).le
  · calc ∑ i : ι, (w i / meanVal w) * H i i
        ≤ ∑ i : ι, (w i / meanVal w) * U :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hU i) (div_pos (hw i) hwbar).le
      _ = (∑ i : ι, w i / meanVal w) * U := (Finset.sum_mul ..).symm
      _ = (Fintype.card ι : ℝ) * U := by rw [hsum_norm]

/-- **Remark 3.2 (Exact min/max leverage range bounds)**: when $\tau_i = 1$ and $w_i > 0$ for all
$i$, $n \min_i h_{ii} \le \mathrm{df}_{\mathrm{F}} \le n \max_i h_{ii}$. -/
theorem dfFLinear_homoscedastic_inf_sup_bounds [Nonempty ι] (H : Matrix ι ι ℝ) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) :
    (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ H i i) ≤
        dfFLinear H (fun _ ↦ 1) w ∧
      dfFLinear H (fun _ ↦ 1) w ≤
        (Fintype.card ι : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ H i i) :=
  dfFLinear_homoscedastic_bounds H hw
    (fun i ↦ Finset.inf'_le (fun j ↦ H j j) (Finset.mem_univ i))
    (fun i ↦ Finset.le_sup' (fun j ↦ H j j) (Finset.mem_univ i))

/-- **Remark 3.2 (Single-point weight attainment)**: under $\tau_i = 1$, assigning all weight to a
single observation $k$ gives $\mathrm{df}_{\mathrm{F}} = n h_{kk}$, realizing the extreme leverage
bounds when $k$ attains $\min_i h_{ii}$ or $\max_i h_{ii}$. -/
theorem dfFLinear_homoscedastic_single_weight (H : Matrix ι ι ℝ) (k : ι) :
    dfFLinear H (fun _ ↦ 1) (Pi.single k 1) = (Fintype.card ι : ℝ) * H k k := by
  have hwbar : meanVal (Pi.single k (1 : ℝ)) = (Fintype.card ι : ℝ)⁻¹ := by
    rw [meanVal_def]
    simp [Pi.single_apply, div_eq_mul_inv]
  rw [dfFLinear_homoscedastic, hwbar]
  rw [Finset.sum_eq_single k]
  · simp [div_eq_mul_inv]
  · intro i _ hik
    simp [Pi.single_eq_of_ne hik]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- **Remark 3.3 (Duplicate data, sum-of-squares decomposition)**:
for $k$ distinct covariate groups with $n_i > 0$ replicates $y_{i, j}$ and group averages
$\bar{y}_i = \frac{1}{n_i} \sum_{j=1}^{n_i} y_{i, j}$,
$\sum_{i=1}^k \sum_{j=1}^{n_i} (y_{i, j} - \hat{\mu}_i)^2 =
\sum_{i=1}^k \sum_{j=1}^{n_i} (y_{i, j} - \bar{y}_i)^2 +
\sum_{i=1}^k n_i (\bar{y}_i - \hat{\mu}_i)^2$. -/
theorem duplicate_data_rss_decomp {κ : Type*} [Fintype κ] (nRep : κ → ℕ)
    (hn : ∀ i, 0 < nRep i) (y : (i : κ) → Fin (nRep i) → ℝ) (μHat : κ → ℝ) :
    let yBar : κ → ℝ := fun i ↦ (∑ j : Fin (nRep i), y i j) / (nRep i : ℝ)
    ∑ i : κ, ∑ j : Fin (nRep i), (y i j - μHat i) ^ 2 =
      (∑ i : κ, ∑ j : Fin (nRep i), (y i j - yBar i) ^ 2) +
        ∑ i : κ, (nRep i : ℝ) * (yBar i - μHat i) ^ 2 := by
  intro yBar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hni : (nRep i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
  have hcross : ∑ j : Fin (nRep i), (y i j - yBar i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [yBar]
    field_simp [hni]
    ring
  have hexpand : ∀ j : Fin (nRep i),
      (y i j - μHat i) ^ 2 =
        (y i j - yBar i) ^ 2 + 2 * (yBar i - μHat i) * (y i j - yBar i) +
          (yBar i - μHat i) ^ 2 := fun j ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Remark 3.3 (Duplicate data, degrees-of-freedom invariance)**:
when $n = \sum_{i=1}^k n_i$ replicates are collapsed to $k$ group means with group error variance
$\mathrm{Var}(\bar{y}_i) = \sigma_\varepsilon^2 / n_i$ and weights $w_i = n_i$, the unnormalized
sample-size-consistent trace formula $\sum_{i=1}^k w_i h_{ii} (1 / n_i) = \mathrm{tr}(H)$ matches
the OLS degrees of freedom on the full data, whereas normalizing by $\bar{w}_k = n / k$ scales it
by $k / n$ (the harmonic mean of $\tau_i = 1 / n_i$ up to scale). -/
theorem dfFLinear_duplicate_data_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (nRep : κ → ℕ) (hn : ∀ i, 0 < nRep i) (H : Matrix κ κ ℝ) :
    let w : κ → ℝ := fun i ↦ (nRep i : ℝ)
    let τ : κ → ℝ := fun i ↦ (nRep i : ℝ)⁻¹
    dfFLinear H τ w = ((Fintype.card κ : ℝ) / (∑ i : κ, (nRep i : ℝ))) * H.trace ∧
      (H * Matrix.diagonal τ * Matrix.diagonal w).trace = H.trace := by
  intro w τ
  have hTW : Matrix.diagonal τ * Matrix.diagonal w = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ τ i * w i) = fun _ ↦ (1 : ℝ) :=
      funext fun i ↦ inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hn i).ne')
    rw [h1, Matrix.diagonal_one]
  have htr : (H * Matrix.diagonal τ * Matrix.diagonal w).trace = H.trace := by
    rw [Matrix.mul_assoc, hTW, Matrix.mul_one]
  refine ⟨?_, htr⟩
  rw [dfFLinear_def, htr, meanVal_def, div_div_eq_mul_div]
  simp only [w]
  ring

end LinearProcedures

end WeightedErrorsAndDF

end Papers.arxiv_2204_07021
