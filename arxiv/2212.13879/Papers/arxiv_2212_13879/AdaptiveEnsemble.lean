module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Liang, Teng Huang, Yi He, Song Deng,
   Di Wu, and Xin Luo, "Multi-Metric AutoRec for High Dimensional and Sparse User Behavior Data
   Prediction", arXiv:2212.13879 (v1), https://arxiv.org/abs/2212.13879.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2212_13879.BaseModels

import Mathlib.Tactic.FinCases

/-!
# Self-Adaptive Multi-Metric Ensemble Weighting and Prediction (`MMA`)

This module formalizes Section 3.2 (Definitions 1–3 and Equations (5)–(8)) of Cheng Liang,
Teng Huang, Yi He, Song Deng, Di Wu, and Xin Luo,
*Multi-Metric AutoRec for High Dimensional and Sparse User Behavior Data Prediction*
(`arXiv:2212.13879v1`).

## Main declarations

- **Separate and accumulative validation losses (Definitions 1–2, Eqs. (5)–(6))**:
  - `Papers.arxiv_2212_13879.separateLoss`, `Papers.arxiv_2212_13879.separateLoss_def`,
    `Papers.arxiv_2212_13879.separateLoss_nonneg`, `Papers.arxiv_2212_13879.separateLoss_sq`,
    `Papers.arxiv_2212_13879.separateLoss_eq_zero_iff`
  - `Papers.arxiv_2212_13879.accumLoss`, `Papers.arxiv_2212_13879.accumLoss_def`,
    `Papers.arxiv_2212_13879.accumLoss_zero`, `Papers.arxiv_2212_13879.accumLoss_one`,
    `Papers.arxiv_2212_13879.accumLoss_succ`, `Papers.arxiv_2212_13879.accumLoss_nonneg`,
    `Papers.arxiv_2212_13879.accumLoss_mono`
  - `Papers.arxiv_2212_13879.modelSeparateLoss`, `Papers.arxiv_2212_13879.modelAccumLoss`
- **Self-adaptive softmax ensemble weights and predictions (Definition 3, Eqs. (7)–(8))**:
  - `Papers.arxiv_2212_13879.ensembleWeight`, `Papers.arxiv_2212_13879.ensembleWeight_def`,
    `Papers.arxiv_2212_13879.ensembleWeight_eq_softmax`,
    `Papers.arxiv_2212_13879.ensembleWeight_pos`, `Papers.arxiv_2212_13879.ensembleWeight_nonneg`,
    `Papers.arxiv_2212_13879.ensembleWeight_le_one`, `Papers.arxiv_2212_13879.sum_ensembleWeight`,
    `Papers.arxiv_2212_13879.isSimplexWeightOn_ensembleWeight`
  - `ensembleWeight_zero_delta`, `ensembleWeight_const`,
    `Papers.arxiv_2212_13879.ensembleWeight_add_const`,
    `ensembleWeight_lt_iff`, `ensembleWeight_le_iff`,
    `Papers.arxiv_2212_13879.ensembleWeight_eq_iff`
  - `Papers.arxiv_2212_13879.tendsto_ensembleWeight_nhds_zero`,
    `Papers.arxiv_2212_13879.tendsto_ensembleWeight_atTop_of_nonminimal`,
    `Papers.arxiv_2212_13879.tendsto_ensembleWeight_atTop_of_unique_min`
  - `Papers.arxiv_2212_13879.mmaPrediction`, `Papers.arxiv_2212_13879.mmaPrediction_def`,
    `mmaPrediction_apply`, `mmaPrediction_const_models`,
    `Papers.arxiv_2212_13879.mmaPrediction_entry_bounds`
- **Iteration weight-update law and non-monotonicity counterexamples**:
  - `Papers.arxiv_2212_13879.ensembleWeight_succ_eq`,
    `Papers.arxiv_2212_13879.ensembleWeight_succ_gt_iff`,
    `Papers.arxiv_2212_13879.ensembleWeight_succ_lt_iff`
  - `Papers.arxiv_2212_13879.exists_loss_decrease_weight_decrease_witness`,
    `Papers.arxiv_2212_13879.exists_loss_increase_weight_increase_witness`

## Source correspondence

- `The_proposed_MMA_Model.tex`, Section 3.2:
  - Definition 1 (`Sl^t(n)`, lines 60–64): `separateLoss`, `modelSeparateLoss`.
  - Definition 2 (`Al^t(n)`, Eq. (6), `\label{eq:al_base_model}`, lines 66–70):
    `accumLoss`, `modelAccumLoss`.
  - Definition 3 (`\varepsilon^t(n)`, Eq. (7), `\label{eq:ensembel_weight}`, lines 72–77):
    `ensembleWeight`, `ensembleWeight_eq_softmax`, `sum_ensembleWeight`.
  - Equation (8) (`\label{eq:prediction}`, lines 78–82): `mmaPrediction`, `mmaPrediction_apply`.
  - Line 58 prose weight-update claim vs. Definitions 1–3: sharp recurrence
    `ensembleWeight_succ_eq` and `ensembleWeight_succ_gt_iff`, with four-network AutoRec
    counterexamples `exists_loss_decrease_weight_decrease_witness` and
    `exists_loss_increase_weight_increase_witness` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2212_13879

/-! ### Separate and Accumulative Losses of Base Models (Definitions 1–2) -/

section SeparateAndAccumLoss

/-- Separate loss `Sl^t(n) = √(∑_{j,k} ((x_{j,k} - xHat_{j,k}) * m_{j,k})^2 / ‖X‖₀)`
of a base model prediction `Xhat` against target matrix `X` and validation mask `M`. -/
noncomputable def separateLoss {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (maskedL2SqDataLoss X Xhat M / (matrixL0Norm X : ℝ))

/-- Definitional expansion of `MultiMetricAutoRec.separateLoss`. -/
theorem separateLoss_def {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) :
    separateLoss X Xhat M =
      Real.sqrt (maskedL2SqDataLoss X Xhat M / (matrixL0Norm X : ℝ)) := rfl

/-- Nonnegativity of `separateLoss`. -/
theorem separateLoss_nonneg {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ separateLoss X Xhat M :=
  Real.sqrt_nonneg _

/-- Squaring `separateLoss` recovers the normalized masked `L₂²` error whenever `0 ≤ ‖X‖₀`. -/
theorem separateLoss_sq {m n : ℕ} (X Xhat M : Matrix (Fin m) (Fin n) ℝ) :
    (separateLoss X Xhat M) ^ 2 = maskedL2SqDataLoss X Xhat M / (matrixL0Norm X : ℝ) := by
  rw [separateLoss_def]
  exact Real.sq_sqrt (div_nonneg (maskedL2SqDataLoss_nonneg X Xhat M) (Nat.cast_nonneg _))

/-- Zero-loss characterization for `separateLoss` when `0 < ‖X‖₀` and `M` is a binary mask. -/
theorem separateLoss_eq_zero_iff {m n : ℕ} (X Xhat : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin n) ℝ} (hX : 0 < matrixL0Norm X) (hM : IsBinaryMask M) :
    separateLoss X Xhat M = 0 ↔ ∀ j k, M j k = 1 → Xhat j k = X j k := by
  have hXpos : (0 : ℝ) < (matrixL0Norm X : ℝ) := Nat.cast_pos.mpr hX
  rw [separateLoss_def,
    Real.sqrt_eq_zero (div_nonneg (maskedL2SqDataLoss_nonneg X Xhat M) hXpos.le),
    div_eq_zero_iff, or_iff_left hXpos.ne', maskedL2SqDataLoss_eq_zero_iff X Xhat hM]

/-- Separate loss of base model `t` at iteration `h` for an AutoRec trajectory `chains`. -/
noncomputable def modelSeparateLoss {m cols : ℕ} (act : ℝ → ℝ)
    (chains : ℕ → Fin 4 → NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin cols) ℝ) (h : ℕ) (t : Fin 4) : ℝ :=
  separateLoss X (autoRecReconstruct act (chains h t) X) M

/-- Definitional expansion of `MultiMetricAutoRec.modelSeparateLoss`. -/
theorem modelSeparateLoss_def {m cols : ℕ} (act : ℝ → ℝ)
    (chains : ℕ → Fin 4 → NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin cols) ℝ) (h : ℕ) (t : Fin 4) :
    modelSeparateLoss act chains X M h t =
      separateLoss X (autoRecReconstruct act (chains h t) X) M := rfl

/-- Accumulative loss `Al^t(n) = ∑_{h=1}^n Sl^t(h)` of the `t`-th base model over iterations `1`
through `n`. -/
def accumLoss (sl : ℕ → Fin 4 → ℝ) (n : ℕ) (t : Fin 4) : ℝ :=
  ∑ h ∈ Finset.Icc 1 n, sl h t

/-- Definitional expansion of `MultiMetricAutoRec.accumLoss`. -/
theorem accumLoss_def (sl : ℕ → Fin 4 → ℝ) (n : ℕ) (t : Fin 4) :
    accumLoss sl n t = ∑ h ∈ Finset.Icc 1 n, sl h t := rfl

@[simp, grind =]
lemma accumLoss_zero (sl : ℕ → Fin 4 → ℝ) (t : Fin 4) : accumLoss sl 0 t = 0 := by
  simp [accumLoss_def]

@[simp, grind =]
lemma accumLoss_one (sl : ℕ → Fin 4 → ℝ) (t : Fin 4) : accumLoss sl 1 t = sl 1 t := by
  simp [accumLoss_def]

/-- Inductive recurrence `Al^t(n + 1) = Al^t(n) + Sl^t(n + 1)` for accumulative loss. -/
theorem accumLoss_succ (sl : ℕ → Fin 4 → ℝ) (n : ℕ) (t : Fin 4) :
    accumLoss sl (n + 1) t = accumLoss sl n t + sl (n + 1) t := by
  rw [accumLoss_def, accumLoss_def]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc, not_and, not_le]
    omega
  rw [hIcc, Finset.sum_insert hnot, add_comm]

/-- Nonnegativity of `accumLoss` whenever step losses on `1..n` are nonnegative. -/
theorem accumLoss_nonneg {sl : ℕ → Fin 4 → ℝ} {n : ℕ} {t : Fin 4}
    (hsl : ∀ h ∈ Finset.Icc 1 n, 0 ≤ sl h t) :
    0 ≤ accumLoss sl n t :=
  Finset.sum_nonneg hsl

/-- Monotonicity of `accumLoss` in the iteration count when step losses are nonnegative. -/
theorem accumLoss_mono {sl : ℕ → Fin 4 → ℝ} {n₁ n₂ : ℕ} {t : Fin 4}
    (hn : n₁ ≤ n₂) (hsl : ∀ h ∈ Finset.Icc (n₁ + 1) n₂, 0 ≤ sl h t) :
    accumLoss sl n₁ t ≤ accumLoss sl n₂ t := by
  rw [accumLoss_def, accumLoss_def]
  have hsub : Finset.Icc 1 n₁ ⊆ Finset.Icc 1 n₂ :=
    Finset.Icc_subset_Icc_right hn
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun h hh₁ hh₂ ↦ ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hh₁ hh₂
  exact hsl h (Finset.mem_Icc.mpr ⟨by omega, hh₁.2⟩)

/-- Accumulative validation loss of base model `t` at iteration `n` for AutoRec trajectory
`chains`. -/
noncomputable def modelAccumLoss {m cols : ℕ} (act : ℝ → ℝ)
    (chains : ℕ → Fin 4 → NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin cols) ℝ) (n : ℕ) (t : Fin 4) : ℝ :=
  accumLoss (modelSeparateLoss act chains X M) n t

/-- Definitional expansion of `MultiMetricAutoRec.modelAccumLoss`. -/
theorem modelAccumLoss_def {m cols : ℕ} (act : ℝ → ℝ)
    (chains : ℕ → Fin 4 → NeuralNetwork.ANNChain m m)
    (X M : Matrix (Fin m) (Fin cols) ℝ) (n : ℕ) (t : Fin 4) :
    modelAccumLoss act chains X M n t = accumLoss (modelSeparateLoss act chains X M) n t := rfl

end SeparateAndAccumLoss

/-! ### Self-Adaptive Ensemble Weights and MMA Prediction -/

section EnsembleWeightsAndPrediction

/-- Self-adaptive softmax ensemble weight
`ε^t(n) = exp(-δ * Al^t(n)) / ∑_{s=1}^4 exp(-δ * Al^s(n))`
of base model `t : Fin 4` with balance factor `delta`. -/
noncomputable def ensembleWeight (delta : ℝ) (al : Fin 4 → ℝ) (t : Fin 4) : ℝ :=
  Real.exp (-(delta * al t)) / ∑ s : Fin 4, Real.exp (-(delta * al s))

/-- Definitional expansion of `MultiMetricAutoRec.ensembleWeight`. -/
theorem ensembleWeight_def (delta : ℝ) (al : Fin 4 → ℝ) (t : Fin 4) :
    ensembleWeight delta al t =
      Real.exp (-(delta * al t)) / ∑ s : Fin 4, Real.exp (-(delta * al s)) := rfl

/-- Bridge to `Finset.softmax`: `ensembleWeight delta al` equals
`(Finset.univ : Finset (Fin 4)).softmax (fun s ↦ -(delta * al s))`. -/
theorem ensembleWeight_eq_softmax (delta : ℝ) (al : Fin 4 → ℝ) :
    ensembleWeight delta al =
      (Finset.univ : Finset (Fin 4)).softmax (fun s ↦ -(delta * al s)) := by
  ext t
  rw [ensembleWeight_def, Finset.softmax_apply]

/-- Every self-adaptive ensemble weight `ensembleWeight delta al t` is strictly positive. -/
theorem ensembleWeight_pos (delta : ℝ) (al : Fin 4 → ℝ) (t : Fin 4) :
    0 < ensembleWeight delta al t := by
  rw [ensembleWeight_eq_softmax]
  exact Finset.softmax_pos Finset.univ_nonempty _ t

/-- Nonnegativity of `ensembleWeight`. -/
theorem ensembleWeight_nonneg (delta : ℝ) (al : Fin 4 → ℝ) (t : Fin 4) :
    0 ≤ ensembleWeight delta al t :=
  (ensembleWeight_pos delta al t).le

/-- Upper bound `ensembleWeight delta al t ≤ 1`. -/
theorem ensembleWeight_le_one (delta : ℝ) (al : Fin 4 → ℝ) (t : Fin 4) :
    ensembleWeight delta al t ≤ 1 := by
  rw [ensembleWeight_eq_softmax]
  exact Finset.softmax_le_one _ (Finset.mem_univ t)

/-- Normalization of ensemble weights: `∑ t : Fin 4, ensembleWeight delta al t = 1`. -/
@[simp, grind =]
theorem sum_ensembleWeight (delta : ℝ) (al : Fin 4 → ℝ) :
    ∑ t : Fin 4, ensembleWeight delta al t = 1 := by
  rw [ensembleWeight_eq_softmax]
  exact Finset.sum_softmax Finset.univ_nonempty _

/-- `ensembleWeight delta al` is a probability simplex weight on `Finset.univ`. -/
theorem isSimplexWeightOn_ensembleWeight (delta : ℝ) (al : Fin 4 → ℝ) :
    (Finset.univ : Finset (Fin 4)).IsSimplexWeightOn (ensembleWeight delta al) := by
  rw [ensembleWeight_eq_softmax]
  exact Finset.isSimplexWeightOn_softmax Finset.univ_nonempty _

/-- When balance factor `delta = 0`, all four base models receive equal weight `1 / 4`. -/
@[simp, grind =]
theorem ensembleWeight_zero_delta (al : Fin 4 → ℝ) (t : Fin 4) :
    ensembleWeight 0 al t = 1 / 4 := by
  rw [ensembleWeight_eq_softmax]
  have hzero : (fun s : Fin 4 ↦ -((0 : ℝ) * al s)) = fun _ ↦ (0 : ℝ) := by
    ext s
    simp
  rw [hzero, Finset.softmax_const Finset.univ_nonempty (0 : ℝ) t]
  norm_num

/-- When all four base models have identical accumulative loss `c`, every model receives weight
`1 / 4`. -/
theorem ensembleWeight_const (delta c : ℝ) (t : Fin 4) :
    ensembleWeight delta (fun _ ↦ c) t = 1 / 4 := by
  rw [ensembleWeight_eq_softmax, Finset.softmax_const Finset.univ_nonempty (-(delta * c)) t]
  norm_num

/-- Shift invariance: adding a common constant `c` to all accumulative losses leaves
`ensembleWeight` unchanged. -/
theorem ensembleWeight_add_const (delta : ℝ) (al : Fin 4 → ℝ) (c : ℝ) :
    ensembleWeight delta (fun s ↦ al s + c) = ensembleWeight delta al := by
  rw [ensembleWeight_eq_softmax, ensembleWeight_eq_softmax]
  have hshift :
      (fun s : Fin 4 ↦ -(delta * (al s + c))) = fun s : Fin 4 ↦ -(delta * al s) + -(delta * c) := by
    ext s
    ring
  rw [hshift, Finset.softmax_add_const]

/-- Strict weight ordering across base models when `0 < delta`:
`ensembleWeight delta al t₁ < ensembleWeight delta al t₂` if and only if `al t₂ < al t₁`. -/
theorem ensembleWeight_lt_iff {delta : ℝ} (hdelta : 0 < delta) (al : Fin 4 → ℝ)
    (t₁ t₂ : Fin 4) :
    ensembleWeight delta al t₁ < ensembleWeight delta al t₂ ↔ al t₂ < al t₁ := by
  have hden : 0 < ∑ s : Fin 4, Real.exp (-(delta * al s)) :=
    Finset.sum_exp_pos Finset.univ_nonempty _
  rw [ensembleWeight_def, ensembleWeight_def, div_lt_div_iff_of_pos_right hden,
    Real.exp_lt_exp, neg_lt_neg_iff, mul_lt_mul_iff_right₀ hdelta]

/-- Non-strict weight ordering across base models when `0 < delta`:
`ensembleWeight delta al t₁ ≤ ensembleWeight delta al t₂` if and only if `al t₂ ≤ al t₁`. -/
theorem ensembleWeight_le_iff {delta : ℝ} (hdelta : 0 < delta) (al : Fin 4 → ℝ)
    (t₁ t₂ : Fin 4) :
    ensembleWeight delta al t₁ ≤ ensembleWeight delta al t₂ ↔ al t₂ ≤ al t₁ := by
  have hden : 0 < ∑ s : Fin 4, Real.exp (-(delta * al s)) :=
    Finset.sum_exp_pos Finset.univ_nonempty _
  rw [ensembleWeight_def, ensembleWeight_def, div_le_div_iff_of_pos_right hden,
    Real.exp_le_exp, neg_le_neg_iff, mul_le_mul_iff_right₀ hdelta]

/-- Equal weight characterization when `0 < delta`:
`ensembleWeight delta al t₁ = ensembleWeight delta al t₂` if and only if `al t₁ = al t₂`. -/
theorem ensembleWeight_eq_iff {delta : ℝ} (hdelta : 0 < delta) (al : Fin 4 → ℝ)
    (t₁ t₂ : Fin 4) :
    ensembleWeight delta al t₁ = ensembleWeight delta al t₂ ↔ al t₁ = al t₂ := by
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ by rw [ensembleWeight_def, ensembleWeight_def, h]⟩
  · exact (ensembleWeight_le_iff hdelta al t₂ t₁).mp h.ge
  · exact (ensembleWeight_le_iff hdelta al t₁ t₂).mp h.le

/-- Balance-factor limit `δ → 0`: as `delta → 0`, every base model weight converges to `1 / 4`. -/
theorem tendsto_ensembleWeight_nhds_zero (al : Fin 4 → ℝ) (t : Fin 4) :
    Filter.Tendsto (fun delta : ℝ ↦ ensembleWeight delta al t) (nhds 0) (nhds (1 / 4)) := by
  have hrew : (fun delta : ℝ ↦ ensembleWeight delta al t) =
      fun delta : ℝ ↦ (Finset.univ : Finset (Fin 4)).softmax (fun s ↦ -(delta * al s)) t := by
    ext delta
    rw [ensembleWeight_eq_softmax]
  rw [hrew]
  have hlim := Finset.tendsto_softmax_neg_mul_nhds_zero Finset.univ_nonempty al t
  norm_num at hlim
  exact hlim

/-- Balance-factor limit `δ → +∞` for non-minimal cumulative loss: if some base model has strictly
smaller accumulative loss than `t`, then `ensembleWeight delta al t → 0` as `delta → +∞`. -/
theorem tendsto_ensembleWeight_atTop_of_nonminimal (al : Fin 4 → ℝ) {t s : Fin 4}
    (hts : al s < al t) :
    Filter.Tendsto (fun delta : ℝ ↦ ensembleWeight delta al t) Filter.atTop (nhds 0) := by
  have hrew : (fun delta : ℝ ↦ ensembleWeight delta al t) =
      fun delta : ℝ ↦ (Finset.univ : Finset (Fin 4)).softmax (fun j ↦ -(delta * al j)) t := by
    ext delta
    rw [ensembleWeight_eq_softmax]
  rw [hrew]
  exact Finset.tendsto_softmax_neg_mul_atTop_of_gt Finset.univ_nonempty al
    (lt_of_le_of_lt (Finset.inf'_le al (Finset.mem_univ s)) hts)

/-- Balance-factor limit `δ → +∞` for a unique minimal-loss model: if `al t < al s` for all
`s ≠ t`, then `ensembleWeight delta al t → 1` as `delta → +∞`. -/
theorem tendsto_ensembleWeight_atTop_of_unique_min (al : Fin 4 → ℝ) {t : Fin 4}
    (huniq : ∀ s : Fin 4, s ≠ t → al t < al s) :
    Filter.Tendsto (fun delta : ℝ ↦ ensembleWeight delta al t) Filter.atTop (nhds 1) := by
  have hrew : (fun delta : ℝ ↦ ensembleWeight delta al t) =
      fun delta : ℝ ↦ (Finset.univ : Finset (Fin 4)).softmax (fun j ↦ -(delta * al j)) t := by
    ext delta
    rw [ensembleWeight_eq_softmax]
  rw [hrew]
  have hinf : (Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty al = al t := by
    refine le_antisymm (Finset.inf'_le al (Finset.mem_univ t))
      (Finset.le_inf' Finset.univ_nonempty al fun s _ ↦ ?_)
    by_cases hst : s = t
    · rw [hst]
    · exact (huniq s hst).le
  have hset :
      {j ∈ ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) |
        al j = (Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty al} =
      ({t} : Set (Fin 4)) := by
    ext s
    simp only [Finset.coe_univ, Set.sep_univ, Set.mem_ofPred_eq, Set.mem_singleton_iff, hinf]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    by_contra hne
    exact absurd h (huniq s hne).ne'
  have hlim := Finset.tendsto_softmax_neg_mul_atTop_of_eq_inf' Finset.univ_nonempty al hinf.symm
  rw [hset, Set.ncard_singleton] at hlim
  norm_num at hlim
  exact hlim

/-- Combined MMA ensemble prediction `xHat_{j,k} = ∑_{t=1}^4 w_t * xHat^t_{j,k}` formed from
weights `w` and four base prediction matrices `xHat`. -/
def mmaPrediction {m cols : ℕ} (w : Fin 4 → ℝ)
    (xHat : Fin 4 → Matrix (Fin m) (Fin cols) ℝ) : Matrix (Fin m) (Fin cols) ℝ :=
  Matrix.of fun j k ↦ ∑ t : Fin 4, w t * xHat t j k

/-- Definitional expansion of `MultiMetricAutoRec.mmaPrediction`. -/
theorem mmaPrediction_def {m cols : ℕ} (w : Fin 4 → ℝ)
    (xHat : Fin 4 → Matrix (Fin m) (Fin cols) ℝ) :
    mmaPrediction w xHat = Matrix.of fun j k ↦ ∑ t : Fin 4, w t * xHat t j k := rfl

@[simp, grind =]
lemma mmaPrediction_apply {m cols : ℕ} (w : Fin 4 → ℝ)
    (xHat : Fin 4 → Matrix (Fin m) (Fin cols) ℝ) (j : Fin m) (k : Fin cols) :
    mmaPrediction w xHat j k = ∑ t : Fin 4, w t * xHat t j k := rfl

/-- If all four base models agree on `Y` and `∑ t, w t = 1`, then
`mmaPrediction w (fun _ ↦ Y) = Y`. -/
theorem mmaPrediction_const_models {m cols : ℕ} {w : Fin 4 → ℝ}
    (hw : ∑ t : Fin 4, w t = 1) (Y : Matrix (Fin m) (Fin cols) ℝ) :
    mmaPrediction w (fun _ ↦ Y) = Y := by
  ext j k
  rw [mmaPrediction_apply, ← Finset.sum_mul, hw, one_mul]

/-- Entrywise convex-combination bounds: for any simplex weight `w` on `Fin 4`, every entry of
`mmaPrediction w xHat` lies between the minimum and maximum base predictions at `(j, k)`. -/
theorem mmaPrediction_entry_bounds {m cols : ℕ} {w : Fin 4 → ℝ}
    (hw : (Finset.univ : Finset (Fin 4)).IsSimplexWeightOn w)
    (xHat : Fin 4 → Matrix (Fin m) (Fin cols) ℝ) {a b : ℝ}
    (hab : ∀ t : Fin 4, ∀ j k, a ≤ xHat t j k ∧ xHat t j k ≤ b) (j : Fin m) (k : Fin cols) :
    a ≤ mmaPrediction w xHat j k ∧ mmaPrediction w xHat j k ≤ b := by
  rw [mmaPrediction_apply]
  refine ⟨?_, ?_⟩
  · calc a = ∑ t : Fin 4, w t * a := by rw [← Finset.sum_mul, hw.2, one_mul]
      _ ≤ ∑ t : Fin 4, w t * xHat t j k :=
        Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_left (hab t j k).1 (hw.1 t (Finset.mem_univ t))
  · calc ∑ t : Fin 4, w t * xHat t j k
        ≤ ∑ t : Fin 4, w t * b :=
          Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left (hab t j k).2 (hw.1 t (Finset.mem_univ t))
      _ = b := by rw [← Finset.sum_mul, hw.2, one_mul]

end EnsembleWeightsAndPrediction

/-! ### Exact Iteration Weight-Update Law & Section 3.2 Counterexamples -/

section IterationUpdateAndCounterexamples

/-- Exact multiplicative weight update across consecutive iterations `n` and `n + 1`:
`ε^t(n + 1) = (ε^t(n) * exp(-δ * Sl^t(n + 1))) / ∑ s, ε^s(n) * exp(-δ * Sl^s(n + 1))`. -/
theorem ensembleWeight_succ_eq (delta : ℝ) (sl : ℕ → Fin 4 → ℝ) (n : ℕ) (t : Fin 4) :
    ensembleWeight delta (accumLoss sl (n + 1)) t =
      (ensembleWeight delta (accumLoss sl n) t * Real.exp (-(delta * sl (n + 1) t))) /
        ∑ s : Fin 4,
          ensembleWeight delta (accumLoss sl n) s * Real.exp (-(delta * sl (n + 1) s)) := by
  set Z : ℝ := ∑ s : Fin 4, Real.exp (-(delta * accumLoss sl n s))
  have hZ : 0 < Z := Finset.sum_exp_pos Finset.univ_nonempty _
  have hsplit (s : Fin 4) :
      Real.exp (-(delta * accumLoss sl (n + 1) s)) =
        Real.exp (-(delta * accumLoss sl n s)) * Real.exp (-(delta * sl (n + 1) s)) := by
    rw [accumLoss_succ, ← Real.exp_add]
    congr 1
    ring
  have hnum :
      ensembleWeight delta (accumLoss sl n) t * Real.exp (-(delta * sl (n + 1) t)) =
        Real.exp (-(delta * accumLoss sl (n + 1) t)) / Z := by
    rw [ensembleWeight_def, hsplit t, div_mul_eq_mul_div]
  have hden :
      (∑ s : Fin 4,
        ensembleWeight delta (accumLoss sl n) s * Real.exp (-(delta * sl (n + 1) s))) =
      (∑ s : Fin 4, Real.exp (-(delta * accumLoss sl (n + 1) s))) / Z := by
    have hterm :
        (∑ s : Fin 4,
          ensembleWeight delta (accumLoss sl n) s * Real.exp (-(delta * sl (n + 1) s))) =
        ∑ s : Fin 4, Real.exp (-(delta * accumLoss sl (n + 1) s)) / Z :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [ensembleWeight_def, hsplit s, div_mul_eq_mul_div]
    rw [hterm, ← Finset.sum_div]
  rw [hnum, hden, div_div_div_cancel_right₀ hZ.ne', ensembleWeight_def]

/-- Sharp condition for an ensemble weight increase `ε^t(n) < ε^t(n + 1)`:
the weight strictly increases if and only if `exp(-δ * Sl^t(n + 1))` strictly exceeds the
`ε(n)`-weighted average `∑ s, ε^s(n) * exp(-δ * Sl^s(n + 1))`. -/
theorem ensembleWeight_succ_lt_iff (delta : ℝ) (sl : ℕ → Fin 4 → ℝ) (n : ℕ) (t : Fin 4) :
    ensembleWeight delta (accumLoss sl n) t < ensembleWeight delta (accumLoss sl (n + 1)) t ↔
      (∑ s : Fin 4,
        ensembleWeight delta (accumLoss sl n) s * Real.exp (-(delta * sl (n + 1) s))) <
      Real.exp (-(delta * sl (n + 1) t)) := by
  have hwpos : 0 < ensembleWeight delta (accumLoss sl n) t :=
    ensembleWeight_pos delta (accumLoss sl n) t
  have hdenpos :
      0 < ∑ s : Fin 4,
        ensembleWeight delta (accumLoss sl n) s * Real.exp (-(delta * sl (n + 1) s)) :=
    Finset.sum_pos
      (fun s _ ↦ mul_pos (ensembleWeight_pos delta _ s) (Real.exp_pos _))
      Finset.univ_nonempty
  rw [ensembleWeight_succ_eq, lt_div_iff₀ hdenpos, mul_lt_mul_iff_right₀ hwpos]

/-- Sharp condition for an ensemble weight decrease `ε^t(n + 1) < ε^t(n)`:
the weight strictly decreases if and only if `exp(-δ * Sl^t(n + 1))` is strictly below the
`ε(n)`-weighted average `∑ s, ε^s(n) * exp(-δ * Sl^s(n + 1))`. -/
theorem ensembleWeight_succ_gt_iff (delta : ℝ) (sl : ℕ → Fin 4 → ℝ) (n : ℕ) (t : Fin 4) :
    ensembleWeight delta (accumLoss sl (n + 1)) t < ensembleWeight delta (accumLoss sl n) t ↔
      Real.exp (-(delta * sl (n + 1) t)) <
        ∑ s : Fin 4,
          ensembleWeight delta (accumLoss sl n) s * Real.exp (-(delta * sl (n + 1) s)) := by
  have hwpos : 0 < ensembleWeight delta (accumLoss sl n) t :=
    ensembleWeight_pos delta (accumLoss sl n) t
  have hdenpos :
      0 < ∑ s : Fin 4,
        ensembleWeight delta (accumLoss sl n) s * Real.exp (-(delta * sl (n + 1) s)) :=
    Finset.sum_pos
      (fun s _ ↦ mul_pos (ensembleWeight_pos delta _ s) (Real.exp_pos _))
      Finset.univ_nonempty
  rw [ensembleWeight_succ_eq, div_lt_iff₀ hdenpos, mul_lt_mul_iff_right₀ hwpos]

private noncomputable def scalarAutoRecNet (p : ℝ) : NeuralNetwork.ANNChain 1 1 :=
  singleHiddenAutoRec
    (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ 0) (fun _ ↦ 0)
    (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ 2 * p) (fun _ ↦ 0)

private lemma separateLoss_scalarAutoRecNet {p : ℝ} (hp : p ≤ 1) :
    separateLoss (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ))
      (autoRecReconstruct Real.sigmoid (scalarAutoRecNet p)
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)))
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) = 1 - p := by
  have hL0 : matrixL0Norm (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) = 1 := by
    have hM : IsBinaryMask (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) :=
      fun _ _ ↦ Or.inr rfl
    have hsum := matrixL0Norm_isBinaryMask_eq_sum hM
    simp only [Fin.sum_univ_one, Matrix.of_apply, Nat.cast_eq_one] at hsum
    exact hsum
  have hrec :
      autoRecReconstruct Real.sigmoid (scalarAutoRecNet p)
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) 0 0 = p := by
    simp only [autoRecReconstruct_apply, scalarAutoRecNet, realize_singleHiddenAutoRec_apply]
    simp [Real.sigmoid_zero]
    ring
  rw [separateLoss_def, hL0, maskedL2SqDataLoss_eq_double_sum, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Matrix.of_apply, Fin.isValue, Nat.cast_one, div_one, mul_one]
  rw [hrec, Real.sqrt_sq (sub_nonneg.mpr hp)]

private noncomputable def ceDecChains (h : ℕ) (t : Fin 4) : NeuralNetwork.ANNChain 1 1 :=
  if h = 1 then scalarAutoRecNet 0
  else if h = 2 then (if t = 0 then scalarAutoRecNet (1 / 2) else scalarAutoRecNet 1)
  else scalarAutoRecNet 0

private noncomputable def ceIncChains (h : ℕ) (t : Fin 4) : NeuralNetwork.ANNChain 1 1 :=
  if h = 1 then scalarAutoRecNet 1
  else if h = 2 then (if t = 0 then scalarAutoRecNet (1 / 2) else scalarAutoRecNet 0)
  else scalarAutoRecNet 0

/-- Witness trajectory showing that a base model's separate loss can strictly decrease from
iteration `1` to iteration `2` (`Sl⁰(2) < Sl⁰(1)`) while its softmax ensemble weight at
`delta = 1` strictly decreases (`ε⁰(2) < ε⁰(1)`) for a four-model `Real.sigmoid`-activated
AutoRec trajectory on a sparse matrix `X` (`0 < ‖X‖₀`) with binary mask `M`. -/
theorem exists_loss_decrease_weight_decrease_witness :
    ∃ (X M : Matrix (Fin 1) (Fin 1) ℝ)
      (chains : ℕ → Fin 4 → NeuralNetwork.ANNChain 1 1),
      IsBinaryMask M ∧
      0 < matrixL0Norm X ∧
      modelSeparateLoss Real.sigmoid chains X M 2 0 <
        modelSeparateLoss Real.sigmoid chains X M 1 0 ∧
      ensembleWeight 1 (modelAccumLoss Real.sigmoid chains X M 2) 0 <
        ensembleWeight 1 (modelAccumLoss Real.sigmoid chains X M 1) 0 := by
  let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hM : IsBinaryMask M := fun j k ↦ Or.inr rfl
  have hX : 0 < matrixL0Norm X := by
    rw [matrixL0Norm_pos_iff]
    exact ⟨0, 0, by simp [X]⟩
  have hsl1 : ∀ t : Fin 4, modelSeparateLoss Real.sigmoid ceDecChains X M 1 t = 1 := by
    intro t
    rw [modelSeparateLoss_def, show ceDecChains 1 t = scalarAutoRecNet 0 from by simp [ceDecChains]]
    simpa [X, M] using separateLoss_scalarAutoRecNet (p := 0) (by norm_num)
  have hsl20 : modelSeparateLoss Real.sigmoid ceDecChains X M 2 0 = 1 / 2 := by
    rw [modelSeparateLoss_def,
      show ceDecChains 2 0 = scalarAutoRecNet (1 / 2) from by simp [ceDecChains]]
    dsimp only [X, M]
    rw [separateLoss_scalarAutoRecNet (p := 1 / 2) (by norm_num)]
    norm_num
  have hsl2s : ∀ s : Fin 4, s ≠ 0 → modelSeparateLoss Real.sigmoid ceDecChains X M 2 s = 0 := by
    intro s hs
    rw [modelSeparateLoss_def,
      show ceDecChains 2 s = scalarAutoRecNet 1 from by simp [ceDecChains, hs]]
    simpa [X, M] using separateLoss_scalarAutoRecNet (p := 1) le_rfl
  have hal1 : ∀ t : Fin 4, modelAccumLoss Real.sigmoid ceDecChains X M 1 t = 1 := by
    intro t
    rw [modelAccumLoss_def, accumLoss_one, hsl1 t]
  have hw1 : ensembleWeight 1 (modelAccumLoss Real.sigmoid ceDecChains X M 1) 0 = 1 / 4 := by
    have hfun : modelAccumLoss Real.sigmoid ceDecChains X M 1 = fun _ ↦ (1 : ℝ) := funext hal1
    rw [hfun, ensembleWeight_const]
  have hal20 : modelAccumLoss Real.sigmoid ceDecChains X M 2 0 = 3 / 2 := by
    rw [modelAccumLoss_def, accumLoss_succ, accumLoss_one, hsl1 0, hsl20]
    norm_num
  have hal2s : ∀ s : Fin 4, s ≠ 0 → modelAccumLoss Real.sigmoid ceDecChains X M 2 s = 1 := by
    intro s hs
    rw [modelAccumLoss_def, accumLoss_succ, accumLoss_one, hsl1 s, hsl2s s hs, add_zero]
  have hw2 : ensembleWeight 1 (modelAccumLoss Real.sigmoid ceDecChains X M 2) 0 < 1 / 4 := by
    rw [ensembleWeight_def, Fin.sum_univ_four, hal20,
      hal2s 1 (by decide), hal2s 2 (by decide), hal2s 3 (by decide)]
    have hexp : Real.exp (-(1 * (3 / 2 : ℝ))) < Real.exp (-(1 * (1 : ℝ))) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hpos : 0 < Real.exp (-(1 * (3 / 2 : ℝ))) +
        Real.exp (-(1 * (1 : ℝ))) + Real.exp (-(1 * (1 : ℝ))) + Real.exp (-(1 * (1 : ℝ))) := by
      positivity
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith
  refine ⟨X, M, ceDecChains, hM, hX, ?_, ?_⟩
  · rw [hsl20, hsl1 0]
    norm_num
  · rw [hw1]
    exact hw2

/-- Witness trajectory showing that a base model's separate loss can strictly increase from
iteration `1` to iteration `2` (`Sl⁰(1) < Sl⁰(2)`) while its softmax ensemble weight at
`delta = 1` strictly increases (`ε⁰(1) < ε⁰(2)`) for a four-model `Real.sigmoid`-activated
AutoRec trajectory on a sparse matrix `X` (`0 < ‖X‖₀`) with binary mask `M`. -/
theorem exists_loss_increase_weight_increase_witness :
    ∃ (X M : Matrix (Fin 1) (Fin 1) ℝ)
      (chains : ℕ → Fin 4 → NeuralNetwork.ANNChain 1 1),
      IsBinaryMask M ∧
      0 < matrixL0Norm X ∧
      modelSeparateLoss Real.sigmoid chains X M 1 0 <
        modelSeparateLoss Real.sigmoid chains X M 2 0 ∧
      ensembleWeight 1 (modelAccumLoss Real.sigmoid chains X M 1) 0 <
        ensembleWeight 1 (modelAccumLoss Real.sigmoid chains X M 2) 0 := by
  let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hM : IsBinaryMask M := fun j k ↦ Or.inr rfl
  have hX : 0 < matrixL0Norm X := by
    rw [matrixL0Norm_pos_iff]
    exact ⟨0, 0, by simp [X]⟩
  have hsl1 : ∀ t : Fin 4, modelSeparateLoss Real.sigmoid ceIncChains X M 1 t = 0 := by
    intro t
    rw [modelSeparateLoss_def, show ceIncChains 1 t = scalarAutoRecNet 1 from by simp [ceIncChains]]
    simpa [X, M] using separateLoss_scalarAutoRecNet (p := 1) le_rfl
  have hsl20 : modelSeparateLoss Real.sigmoid ceIncChains X M 2 0 = 1 / 2 := by
    rw [modelSeparateLoss_def,
      show ceIncChains 2 0 = scalarAutoRecNet (1 / 2) from by simp [ceIncChains]]
    dsimp only [X, M]
    rw [separateLoss_scalarAutoRecNet (p := 1 / 2) (by norm_num)]
    norm_num
  have hsl2s : ∀ s : Fin 4, s ≠ 0 → modelSeparateLoss Real.sigmoid ceIncChains X M 2 s = 1 := by
    intro s hs
    rw [modelSeparateLoss_def,
      show ceIncChains 2 s = scalarAutoRecNet 0 from by simp [ceIncChains, hs]]
    simpa [X, M] using separateLoss_scalarAutoRecNet (p := 0) (by norm_num)
  have hal1 : ∀ t : Fin 4, modelAccumLoss Real.sigmoid ceIncChains X M 1 t = 0 := by
    intro t
    rw [modelAccumLoss_def, accumLoss_one, hsl1 t]
  have hw1 : ensembleWeight 1 (modelAccumLoss Real.sigmoid ceIncChains X M 1) 0 = 1 / 4 := by
    have hfun : modelAccumLoss Real.sigmoid ceIncChains X M 1 = fun _ ↦ (0 : ℝ) := funext hal1
    rw [hfun, ensembleWeight_const]
  have hal20 : modelAccumLoss Real.sigmoid ceIncChains X M 2 0 = 1 / 2 := by
    rw [modelAccumLoss_def, accumLoss_succ, accumLoss_one, hsl1 0, hsl20, zero_add]
  have hal2s : ∀ s : Fin 4, s ≠ 0 → modelAccumLoss Real.sigmoid ceIncChains X M 2 s = 1 := by
    intro s hs
    rw [modelAccumLoss_def, accumLoss_succ, accumLoss_one, hsl1 s, hsl2s s hs, zero_add]
  have hw2 : 1 / 4 < ensembleWeight 1 (modelAccumLoss Real.sigmoid ceIncChains X M 2) 0 := by
    rw [ensembleWeight_def, Fin.sum_univ_four, hal20,
      hal2s 1 (by decide), hal2s 2 (by decide), hal2s 3 (by decide)]
    have hexp : Real.exp (-(1 * (1 : ℝ))) < Real.exp (-(1 * (1 / 2 : ℝ))) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hpos : 0 < Real.exp (-(1 * (1 / 2 : ℝ))) +
        Real.exp (-(1 * (1 : ℝ))) + Real.exp (-(1 * (1 : ℝ))) + Real.exp (-(1 * (1 : ℝ))) := by
      positivity
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    linarith
  refine ⟨X, M, ceIncChains, hM, hX, ?_, ?_⟩
  · rw [hsl1 0, hsl20]
    norm_num
  · rw [hw1]
    exact hw2

end IterationUpdateAndCounterexamples

end Papers.arxiv_2212_13879
