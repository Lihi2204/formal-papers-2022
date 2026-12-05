module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yang Liu and Robert J. B. Goudie, "A General Framework for Cutting Feedback within Modularised
Bayesian Inference", arXiv:2211.03274 (v1), https://arxiv.org/abs/2211.03274 (published in J R Stat
Soc Series B Stat Methodol (2025) 87(4):1171-1199, https://doi.org/10.1093/jrsssb/qkaf012).
Original paper copyright (c) 2022-2025 Yang Liu and Robert J. B. Goudie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_03274.LongitudinalModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard Bayesian Inference and Estimation Bias for the Longitudinal Model

Formalizes Section 3.2.2 (`manuscript.tex` lines 1295–1415) of Yang Liu and Robert J. B. Goudie,
*"A General Framework for Cutting Feedback within Modularised Bayesian Inference"*
(`arXiv:2211.03274v1`), analyzing standard Bayesian inference under the first-order linearized
longitudinal Gaussian regression model, under standard Lean axioms.

## Main declarations

- `trueTildeQ`, `literalPrintedTildeQ`, `trueTildeQ_mulVec`, `literalTildeQ_ne_trueTildeQ`,
  `linearizedObs`, `linearizedMean_eq`, `linearizedMean_misspecified_eq`
- `longitudinalBlockB`, `longitudinalBlockB_mulVec`, `longitudinalBlockPrecision`,
  `longitudinalBlockPrecision_posDef`, `longitudinalBlockPrecision_inv_posDef`,
  `standardPrecisionDiagBlock`, `standardPrecisionOffDiagBlock`,
  `longitudinalBlockPrecision_diag_lt`, `longitudinalBlockPrecision_diag_last`,
  `standardPrecisionDiagBlock_eq`, `longitudinalBlockPrecision_offDiag`,
  `standardPrecisionOffDiagBlock_eq`, `longitudinalBlockPrecision_far`,
  `standardPrecisionOffDiagBlock_one_zero_ne_zero`
- `tailCovariateVec`, `standardBayesPostMean`, `standardBayesBias`, `standardBayesQuadratic`,
  `standardBayesQuadratic_eq`, `standardBayesPosterior_eq`,
  `standardBayesPosterior_misspecified_eq`, `standardBayesCov_ne_precision`,
  `exactBTQBlock1_eq`, `exactBTQBlockMid_eq`, `exactBTQBlockLast_eq`, `exactBTQ_block1_ne_printed`
- `schurS2`, `standardBayesBias_theta1_eq_schur`, `standardBayesBias_theta1_ne_zero`,
  `standardBayesBias_theta1_ne_zero_of_cutBias_eq_zero`,
  `integral_standardBayesBiasTheta1_ne_zero_of_support`, `integral_standardBayesBiasTheta1_ne_zero`

## Source correspondence

- Linearized model and $\tilde{Q}_t$ (`manuscript.tex:1296-1312`): `trueTildeQ`,
  `literalPrintedTildeQ`, `trueTildeQ_mulVec`, `literalTildeQ_ne_trueTildeQ`, `linearizedObs`,
  `linearizedMean_eq`.
- Block matrix $B$ and precision $\Lambda = B^\mathsf{T} B + I_{2T}$ (`manuscript.tex:1315-1371`):
  `longitudinalBlockB`, `longitudinalBlockB_mulVec`, `longitudinalBlockPrecision`,
  `longitudinalBlockPrecision_posDef`, `standardPrecisionDiagBlock`,
  `standardPrecisionOffDiagBlock`, `longitudinalBlockPrecision_diag_lt`,
  `longitudinalBlockPrecision_diag_last`, `longitudinalBlockPrecision_offDiag`,
  `standardPrecisionOffDiagBlock_one_zero_ne_zero`.
- Conjugate posterior and $B^\mathsf{T}(0_{n\times 1}, Q_2, \dots, Q_T)^\mathsf{T}$
  (`manuscript.tex:1341-1400`): `tailCovariateVec`, `standardBayesPostMean`, `standardBayesBias`,
  `standardBayesQuadratic_eq`, `standardBayesPosterior_eq`,
  `standardBayesPosterior_misspecified_eq`, `exactBTQBlock1_eq`, `exactBTQBlockMid_eq`,
  `exactBTQBlockLast_eq`, `exactBTQ_block1_ne_printed`.
- Closed-form $T = 2$ bias and nonzero expectation (`manuscript.tex:1402-1414`): `schurS2`,
  `standardBayesBias_theta1_eq_schur`, `standardBayesBias_theta1_ne_zero`,
  `standardBayesBias_theta1_ne_zero_of_cutBias_eq_zero`, `integral_standardBayesBiasTheta1_ne_zero`.

## Formalization Notes

Four discrepancies in Section 3.2.2 (`manuscript.tex:1295-1415`; see
`README.md#formalization-notes`):
1. **$\tilde{Q}_t$ column (`manuscript.tex:1306-1311`)**: Lines 1306–1311 print column 2 as
   $(p_{t1}, \dots, p_{tn})^\mathsf{T}$ instead of $(q_{t1}, \dots, q_{tn})^\mathsf{T}$
   (`literalTildeQ_ne_trueTildeQ`).
2. **Off-diagonal block $\Lambda_t^{(2)}$ (`manuscript.tex:1365-1370`)**: Entry $(1, 0)$ of the
   superdiagonal block $(m_{t-1}^\ast \tilde{Q}_t)^\mathsf{T} P_t$ is $m_{t-1}^\ast \sum_i q_{ti}$
   (and the subdiagonal block is its transpose), not $0$
   (`standardPrecisionOffDiagBlock_one_zero_ne_zero`).
3. **Bias product $B^\mathsf{T}(0_{n\times 1}, Q_2, \dots, Q_T)^\mathsf{T}$
   (`manuscript.tex:1385-1400`)**: Row 2 is $m_1^\ast \sum_i q_{2i}^2$, not $\sum (q_{2i}
   m_1^\ast)^2$ (`exactBTQ_block1_ne_printed`), and lines 1395–1399 carry extra $m^\ast$ factors
   (`exactBTQBlock1_eq`, `exactBTQBlockMid_eq`, `exactBTQBlockLast_eq`).
4. **Posterior covariance (`manuscript.tex:1343, 1374`)**: Both normal posterior displays print
   precision $\Lambda$ where covariance $\Lambda^{-1}$ belongs (`standardBayesPosterior_eq`,
   `standardBayesPosterior_misspecified_eq`, `standardBayesCov_ne_precision`).
-/

public section

namespace Papers.arxiv_2211_03274

open Finset Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

section Helpers
private lemma fin_two_eq_or (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
private lemma ext_fin_two {α : Type*} {f g : Fin 2 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g := by ext i; rcases fin_two_eq_or i with rfl | rfl <;> assumption
private lemma matrix_ext_fin_two {α : Type*} {M N : Matrix (Fin 2) (Fin 2) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := ext_fin_two (ext_fin_two h00 h01) (ext_fin_two h10 h11)
private lemma longitudinalDesignP_apply (n : ℕ) (p : Fin n → ℝ) (i : Fin n) (j : Fin 2) :
    longitudinalDesignP n p i j = if j = 0 then 1 else p i := rfl
private lemma longitudinalPrecision_apply (n : ℕ) (p : Fin n → ℝ) (j k : Fin 2) :
    longitudinalPrecision n p j k =
      if j = 0 then (if k = 0 then (n : ℝ) + 1 else ∑ i : Fin n, p i)
      else (if k = 0 then ∑ i : Fin n, p i else (∑ i : Fin n, p i ^ 2) + 1) := rfl
private lemma longitudinalDet_eq (n : ℕ) (p : Fin n → ℝ) : longitudinalDet n p =
    ((n : ℝ) + 1) * ((∑ i : Fin n, p i ^ 2) + 1) - (∑ i : Fin n, p i) ^ 2 := rfl
private lemma longitudinalPrecisionInv_apply (n : ℕ) (p : Fin n → ℝ) (j k : Fin 2) :
    longitudinalPrecisionInv n p j k =
      if j = 0 then (if k = 0 then ((∑ i, p i ^ 2) + 1) / longitudinalDet n p
        else -(∑ i, p i) / longitudinalDet n p)
      else (if k = 0 then -(∑ i, p i) / longitudinalDet n p
        else ((n : ℝ) + 1) / longitudinalDet n p) := rfl
private lemma cutBiasVec_eq (n : ℕ) (p q : Fin n → ℝ) :
    cutBiasVec n p q = (longitudinalPrecisionInv n p * (longitudinalDesignP n p)ᵀ).mulVec q := rfl
private lemma cutBiasIntercept_eq (n : ℕ) (p q : Fin n → ℝ) : cutBiasIntercept n p q =
    (((∑ i : Fin n, p i ^ 2) + 1) * (∑ i : Fin n, q i) -
      (∑ i : Fin n, p i) * ∑ i : Fin n, p i * q i) / longitudinalDet n p := rfl
private lemma cutBiasParam_eq (n : ℕ) (p q : Fin n → ℝ) : cutBiasParam n p q =
    (((n : ℝ) + 1) * (∑ i : Fin n, p i * q i) -
      (∑ i : Fin n, p i) * ∑ i : Fin n, q i) / longitudinalDet n p := rfl
private lemma measurable_sum_finset {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
private lemma integral_multivariateGaussianPDFReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (∫ z : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDFReal m₀ S z ∂volume) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₀ S z)
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m₀ S).aestronglyMeasurable]
  have hlin : (∫⁻ z, ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal m₀ S z) ∂volume) = 1 := by
    rw [(TauCeti.Probability.multivariateGaussianPDF_def m₀ S).symm,
      ← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m₀, measure_univ]
  rw [hlin, ENNReal.toReal_one]
end Helpers

-- 1. Linearized model and auxiliary matrix Q̃_t
section LinearizedModel
/-- Corrected $n \times 2$ lag matrix $\tilde{Q}_t$ with zero first column and `q_t` in column 2. -/
def trueTildeQ (n : ℕ) (q_t : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 0 else q_t i
/-- Definition equation for `trueTildeQ`. -/
theorem trueTildeQ_def (n : ℕ) (q_t : Fin n → ℝ) :
    trueTildeQ n q_t = Matrix.of fun i j ↦ if j = 0 then 0 else q_t i := by unfold trueTildeQ; rfl
/-- Entrywise evaluation of `trueTildeQ`. -/
@[simp] theorem trueTildeQ_apply (n : ℕ) (q_t : Fin n → ℝ) (i : Fin n) (j : Fin 2) :
    trueTildeQ n q_t i j = if j = 0 then 0 else q_t i := by unfold trueTildeQ; rfl
/-- Literal $n \times 2$ matrix printed on `manuscript.tex:1306-1311` with `p_t` in column 2. -/
def literalPrintedTildeQ (n : ℕ) (p_t : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 0 else p_t i
/-- Definition equation for `literalPrintedTildeQ`. -/
theorem literalPrintedTildeQ_def (n : ℕ) (p_t : Fin n → ℝ) :
    literalPrintedTildeQ n p_t = Matrix.of fun i j ↦ if j = 0 then 0 else p_t i := by
  unfold literalPrintedTildeQ; rfl
/-- Entrywise evaluation of `literalPrintedTildeQ`. -/
@[simp] theorem literalPrintedTildeQ_apply (n : ℕ) (p_t : Fin n → ℝ) (i : Fin n) (j : Fin 2) :
    literalPrintedTildeQ n p_t i j = if j = 0 then 0 else p_t i := by
  unfold literalPrintedTildeQ; rfl
/-- Action of $m \tilde{Q}_t$ on a two-vector $\nu = (\nu_0, \nu_1)^\mathsf{T}$. -/
theorem trueTildeQ_mulVec_apply (n : ℕ) (q_t : Fin n → ℝ) (m : ℝ) (ν : Fin 2 → ℝ) (i : Fin n) :
    (m • trueTildeQ n q_t).mulVec ν i = m * q_t i * ν 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc]
/-- Action of $m \tilde{Q}_t$ on `![a, θ]` extracting $m q_{ti} \theta$. -/
theorem trueTildeQ_mulVec (n : ℕ) (q_t : Fin n → ℝ) (m a θ : ℝ) (i : Fin n) :
    (m • (trueTildeQ n q_t).mulVec ![a, θ]) i = m * q_t i * θ := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc]
/-- Whenever `p_t ≠ q_t`, `literalPrintedTildeQ n p_t` differs from `trueTildeQ n q_t`. -/
theorem literalTildeQ_ne_trueTildeQ_of_ne {n : ℕ} {p_t q_t : Fin n → ℝ} (h : p_t ≠ q_t) :
    literalPrintedTildeQ n p_t ≠ trueTildeQ n q_t := fun heq ↦
  h (funext fun i ↦ by simpa using congrArg (fun M : Matrix (Fin n) (Fin 2) ℝ ↦ M i 1) heq)
/-- Concrete $n = 1$ discrepancy witness showing `literalPrintedTildeQ ≠ trueTildeQ`. -/
theorem literalTildeQ_ne_trueTildeQ :
    ∃ p_t q_t : Fin 1 → ℝ, literalPrintedTildeQ 1 p_t ≠ trueTildeQ 1 q_t :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, literalTildeQ_ne_trueTildeQ_of_ne fun h ↦ one_ne_zero (congrFun h 0)⟩
/-- First-order Taylor shifted response $\tilde{X}_t = X_t - Q_t f^\ast(\theta_{t-1}^\star) +
Q_t m_{t-1}^\ast \theta_{t-1}^\star$ ($t > 0$) and $\tilde{X}_0 = X_0$. -/
def linearizedObs {T n : ℕ} (q : Fin T → Fin n → ℝ) (fStar : ℝ → ℝ)
    (mStar thetaStar : Fin T → ℝ) (xObs : Fin T → Fin n → ℝ) : Fin T × Fin n → ℝ := fun (t, i) ↦
  if ht : 0 < t.val then
    xObs t i - q t i * fStar (thetaStar ⟨t.val - 1, by omega⟩) +
      q t i * mStar ⟨t.val - 1, by omega⟩ * thetaStar ⟨t.val - 1, by omega⟩
  else xObs t i
/-- Definition equation for `linearizedObs`. -/
theorem linearizedObs_def {T n : ℕ} (q : Fin T → Fin n → ℝ) (fStar : ℝ → ℝ)
    (mStar thetaStar : Fin T → ℝ) (xObs : Fin T → Fin n → ℝ) :
    linearizedObs q fStar mStar thetaStar xObs = fun (t, i) ↦
      if ht : 0 < t.val then
        xObs t i - q t i * fStar (thetaStar ⟨t.val - 1, by omega⟩) +
          q t i * mStar ⟨t.val - 1, by omega⟩ * thetaStar ⟨t.val - 1, by omega⟩
      else xObs t i := by unfold linearizedObs; rfl
/-- Coordinate evaluation of `linearizedObs`. -/
@[simp] theorem linearizedObs_apply {T n : ℕ} (q : Fin T → Fin n → ℝ) (fStar : ℝ → ℝ)
    (mStar thetaStar : Fin T → ℝ) (xObs : Fin T → Fin n → ℝ) (t : Fin T) (i : Fin n) :
    linearizedObs q fStar mStar thetaStar xObs (t, i) =
      if ht : 0 < t.val then
        xObs t i - q t i * fStar (thetaStar ⟨t.val - 1, by omega⟩) +
          q t i * mStar ⟨t.val - 1, by omega⟩ * thetaStar ⟨t.val - 1, by omega⟩
      else xObs t i := by unfold linearizedObs; rfl
/-- Vector of tail covariates $(0_{n\times 1}, Q_2, \dots, Q_T)^\mathsf{T}$ appearing under
additive misspecification $f = f^\ast + \delta$. -/
def tailCovariateVec {T n : ℕ} (q : Fin T → Fin n → ℝ) : Fin T × Fin n → ℝ :=
  fun (t, i) ↦ if 0 < t.val then q t i else 0
/-- Definition equation for `tailCovariateVec`. -/
theorem tailCovariateVec_def {T n : ℕ} (q : Fin T → Fin n → ℝ) :
    tailCovariateVec q = fun (t, i) ↦ if 0 < t.val then q t i else 0 := by
  unfold tailCovariateVec; rfl
/-- Coordinate evaluation of `tailCovariateVec`. -/
@[simp] theorem tailCovariateVec_apply {T n : ℕ} (q : Fin T → Fin n → ℝ) (t : Fin T) (i : Fin n) :
    tailCovariateVec q (t, i) = if 0 < t.val then q t i else 0 := by unfold tailCovariateVec; rfl
end LinearizedModel

-- 2. Full (nT) x (2T) block design matrix B and block precision Lambda = B^T B + I
section BlockPrecision
/-- Full $(nT) \times (2T)$ block design matrix $B$ with diagonal blocks $P_t$ and subdiagonal
blocks $m_{t-1}^\ast \tilde{Q}_t$ ($t > 0$). -/
def longitudinalBlockB {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ) :
    Matrix (Fin T × Fin n) (Fin T × Fin 2) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦
    if t = s then longitudinalDesignP n (p t) i j
    else if t.val = s.val + 1 then (mStar s • trueTildeQ n (q t)) i j else 0
/-- Definition equation for `longitudinalBlockB`. -/
theorem longitudinalBlockB_def {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ) :
    longitudinalBlockB p q mStar = Matrix.of fun (t, i) (s, j) ↦
      if t = s then longitudinalDesignP n (p t) i j
      else if t.val = s.val + 1 then (mStar s • trueTildeQ n (q t)) i j else 0 := by
  unfold longitudinalBlockB; rfl
/-- Entrywise evaluation of `longitudinalBlockB`. -/
@[simp] theorem longitudinalBlockB_apply {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (t s : Fin T) (i : Fin n) (j : Fin 2) :
    longitudinalBlockB p q mStar (t, i) (s, j) =
      if t = s then longitudinalDesignP n (p t) i j
      else if t.val = s.val + 1 then (mStar s • trueTildeQ n (q t)) i j else 0 := by
  unfold longitudinalBlockB; rfl
private lemma longitudinalBlockB_apply_split {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) (t s : Fin T) (i : Fin n) (j : Fin 2) :
    longitudinalBlockB p q mStar (t, i) (s, j) =
      (if t = s then longitudinalDesignP n (p t) i j else 0) +
      (if t.val = s.val + 1 then (mStar s • trueTildeQ n (q t)) i j else 0) := by
  by_cases hts : t = s
  · subst hts; simp
  · simp [hts]
/-- Exact blockwise multiplication $(B \nu)_{(t, i)}$ for `longitudinalBlockB`. -/
theorem longitudinalBlockB_mulVec {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (ν : Fin T × Fin 2 → ℝ) (t : Fin T) (i : Fin n) :
    (longitudinalBlockB p q mStar).mulVec ν (t, i) = ν (t, 0) + p t i * ν (t, 1) +
      if ht : 0 < t.val then
        mStar ⟨t.val - 1, by omega⟩ * q t i * ν (⟨t.val - 1, by omega⟩, 1) else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [longitudinalBlockB_apply_split, add_mul, sum_add_distrib]
  have h1 : (∑ s : Fin T, ∑ j : Fin 2,
      (if t = s then longitudinalDesignP n (p t) i j else 0) * ν (s, j)) =
      ν (t, 0) + p t i * ν (t, 1) := by
    rw [Finset.sum_eq_single t (fun s _ hts ↦ by simp [hts.symm]) (by simp)]
    simp [Fin.sum_univ_two]
  have h2 : (∑ s : Fin T, ∑ j : Fin 2,
      (if t.val = s.val + 1 then (mStar s • trueTildeQ n (q t)) i j else 0) * ν (s, j)) =
      if ht : 0 < t.val then
        mStar ⟨t.val - 1, by omega⟩ * q t i * ν (⟨t.val - 1, by omega⟩, 1) else 0 := by
    by_cases ht : 0 < t.val
    · let prev : Fin T := ⟨t.val - 1, by omega⟩
      have hprev : t.val = prev.val + 1 := (Nat.sub_add_cancel ht).symm
      rw [Finset.sum_eq_single prev (fun s _ hne ↦ by
        have hs : t.val ≠ s.val + 1 := fun h ↦ hne (Fin.ext (by dsimp [prev]; omega))
        simp [hs]) (by simp)]
      simp only [ht, ↓reduceDIte]
      simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hprev h]
      simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, trueTildeQ_apply,
        one_ne_zero, ↓reduceIte, mul_zero, zero_mul, zero_add]
      dsimp only [prev]
    · have hnone : ∀ s : Fin T, t.val ≠ s.val + 1 := fun _ h ↦ ht (by omega)
      simp [ht, hnone]
  rw [h1, h2]
/-- Shifted Taylor-linearized mean equals `(longitudinalBlockB p q mStar).mulVec ν`. -/
theorem linearizedMean_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ) (fStar : ℝ → ℝ)
    (mStar thetaStar : Fin T → ℝ) (ν : Fin T → Fin 2 → ℝ) (t : Fin T) (i : Fin n) :
    linearizedObs q fStar mStar thetaStar (fun s k ↦ ν s 0 + p s k * ν s 1 +
      if hs : 0 < s.val then
        q s k * (fStar (thetaStar ⟨s.val - 1, by omega⟩) + mStar ⟨s.val - 1, by omega⟩ *
          (ν ⟨s.val - 1, by omega⟩ 1 - thetaStar ⟨s.val - 1, by omega⟩)) else 0) (t, i) =
      (longitudinalBlockB p q mStar).mulVec (Function.uncurry ν) (t, i) := by
  rw [linearizedObs_apply, longitudinalBlockB_mulVec]
  by_cases ht : 0 < t.val
  · simp [ht]; ring
  · simp [ht]
/-- Under additive misspecification $f = f^\ast + \delta$, the shifted linearized mean equals
`B *ᵥ ν + δ • tailCovariateVec q`. -/
theorem linearizedMean_misspecified_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ) (fStar : ℝ → ℝ)
    (mStar thetaStar : Fin T → ℝ) (delta : ℝ) (ν : Fin T → Fin 2 → ℝ) (t : Fin T) (i : Fin n) :
    linearizedObs q fStar mStar thetaStar (fun s k ↦ ν s 0 + p s k * ν s 1 +
      if hs : 0 < s.val then
        q s k * (fStar (thetaStar ⟨s.val - 1, by omega⟩) + delta + mStar ⟨s.val - 1, by omega⟩ *
          (ν ⟨s.val - 1, by omega⟩ 1 - thetaStar ⟨s.val - 1, by omega⟩)) else 0) (t, i) =
      ((longitudinalBlockB p q mStar).mulVec (Function.uncurry ν) +
        delta • tailCovariateVec q) (t, i) := by
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, linearizedObs_apply, longitudinalBlockB_mulVec,
    tailCovariateVec_apply]
  by_cases ht : 0 < t.val
  · simp [ht]; ring
  · simp [ht]
/-- Full $(2T) \times (2T)$ block posterior precision matrix $\Lambda = B^\mathsf{T} B + I_{2T}$. -/
def longitudinalBlockPrecision {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ) :
    Matrix (Fin T × Fin 2) (Fin T × Fin 2) ℝ :=
  (longitudinalBlockB p q mStar)ᵀ * longitudinalBlockB p q mStar + 1
/-- Definition equation for `longitudinalBlockPrecision`. -/
theorem longitudinalBlockPrecision_def {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ) :
    longitudinalBlockPrecision p q mStar =
      (longitudinalBlockB p q mStar)ᵀ * longitudinalBlockB p q mStar + 1 := by
  unfold longitudinalBlockPrecision; rfl
/-- Symmetry $\Lambda^\mathsf{T} = \Lambda$ of `longitudinalBlockPrecision`. -/
theorem longitudinalBlockPrecision_transpose {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) :
    (longitudinalBlockPrecision p q mStar)ᵀ = longitudinalBlockPrecision p q mStar := by
  rw [longitudinalBlockPrecision_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_one]
/-- Positive definiteness of $\Lambda = B^\mathsf{T} B + I_{2T}$. -/
theorem longitudinalBlockPrecision_posDef {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) : (longitudinalBlockPrecision p q mStar).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨longitudinalBlockPrecision_transpose p q mStar, fun x hx ↦ ?_⟩
  rw [longitudinalBlockPrecision_def, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, show star x = x from rfl,
    Matrix.vecMul_transpose]
  have h1 : 0 ≤ (longitudinalBlockB p q mStar *ᵥ x) ⬝ᵥ (longitudinalBlockB p q mStar *ᵥ x) :=
    sum_nonneg fun _ _ ↦ mul_self_nonneg _
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by by_contra! h; exact hx (funext h)
  have h2 : 0 < x ⬝ᵥ x := lt_of_lt_of_le (mul_self_pos.mpr hk)
    (Finset.single_le_sum (f := fun a ↦ x a * x a) (fun _ _ ↦ mul_self_nonneg _) (mem_univ k))
  linarith
/-- Strict positivity of $\det(\Lambda) > 0$. -/
theorem longitudinalBlockPrecision_det_pos {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) : 0 < (longitudinalBlockPrecision p q mStar).det :=
  (longitudinalBlockPrecision_posDef p q mStar).det_pos
/-- Right-inverse identity $\Lambda \Lambda^{-1} = I_{2T}$. -/
theorem longitudinalBlockPrecision_mul_inv {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) :
    longitudinalBlockPrecision p q mStar * (longitudinalBlockPrecision p q mStar)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (longitudinalBlockPrecision_det_pos p q mStar).ne'.isUnit
/-- Left-inverse identity $\Lambda^{-1} \Lambda = I_{2T}$. -/
theorem longitudinalBlockPrecision_inv_mul {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) :
    (longitudinalBlockPrecision p q mStar)⁻¹ * longitudinalBlockPrecision p q mStar = 1 :=
  Matrix.nonsing_inv_mul _ (longitudinalBlockPrecision_det_pos p q mStar).ne'.isUnit
/-- Matrix-inverse involution $(\Lambda^{-1})^{-1} = \Lambda$. -/
theorem longitudinalBlockPrecision_inv_inv_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) :
    ((longitudinalBlockPrecision p q mStar)⁻¹)⁻¹ = longitudinalBlockPrecision p q mStar :=
  Matrix.inv_eq_right_inv (longitudinalBlockPrecision_inv_mul p q mStar)
/-- Positive definiteness of the standard posterior covariance matrix $\Lambda^{-1}$. -/
theorem longitudinalBlockPrecision_inv_posDef {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) : (longitudinalBlockPrecision p q mStar)⁻¹.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have htr : ((longitudinalBlockPrecision p q mStar)⁻¹)ᵀ =
      (longitudinalBlockPrecision p q mStar)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, longitudinalBlockPrecision_transpose]
  refine ⟨show ((longitudinalBlockPrecision p q mStar)⁻¹)ᴴ = _ from htr, fun x hx ↦ ?_⟩
  set y := (longitudinalBlockPrecision p q mStar)⁻¹.mulVec x
  have hxy : (longitudinalBlockPrecision p q mStar).mulVec y = x := by
    rw [Matrix.mulVec_mulVec, longitudinalBlockPrecision_mul_inv, Matrix.one_mulVec]
  have hy : y ≠ 0 := fun h0 ↦ hx (by rw [← hxy, h0, Matrix.mulVec_zero])
  rw [show star x = x from rfl, ← hxy, dotProduct_comm]
  exact (longitudinalBlockPrecision_posDef p q mStar).dotProduct_mulVec_pos hy
/-- $2 \times 2$ diagonal block $\Lambda_t^{(1)}$ of `longitudinalBlockPrecision`. -/
def standardPrecisionDiagBlock {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (t : Fin T) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j k ↦
    if j = 0 then (if k = 0 then (n : ℝ) + 1 else ∑ i : Fin n, p t i)
    else if k = 0 then ∑ i : Fin n, p t i
    else (∑ i : Fin n, p t i ^ 2) + 1 +
      if ht : t.val + 1 < T then ∑ i : Fin n, (mStar t * q ⟨t.val + 1, ht⟩ i) ^ 2 else 0
/-- Definition equation for `standardPrecisionDiagBlock`. -/
theorem standardPrecisionDiagBlock_def {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (t : Fin T) :
    standardPrecisionDiagBlock p q mStar t = Matrix.of fun j k ↦
      if j = 0 then (if k = 0 then (n : ℝ) + 1 else ∑ i : Fin n, p t i)
      else if k = 0 then ∑ i : Fin n, p t i
      else (∑ i : Fin n, p t i ^ 2) + 1 +
        if ht : t.val + 1 < T then ∑ i : Fin n, (mStar t * q ⟨t.val + 1, ht⟩ i) ^ 2 else 0 := by
  unfold standardPrecisionDiagBlock; rfl
/-- Superdiagonal $2 \times 2$ block $\Lambda_t^{(2)}$ linking period `s` to `t = s + 1`. -/
def standardPrecisionOffDiagBlock {n : ℕ} (p_t q_t : Fin n → ℝ) (m_s : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; m_s * ∑ i : Fin n, q_t i, m_s * ∑ i : Fin n, p_t i * q_t i]
/-- Definition equation for `standardPrecisionOffDiagBlock`. -/
theorem standardPrecisionOffDiagBlock_def {n : ℕ} (p_t q_t : Fin n → ℝ) (m_s : ℝ) :
    standardPrecisionOffDiagBlock p_t q_t m_s =
      !![0, 0; m_s * ∑ i : Fin n, q_t i, m_s * ∑ i : Fin n, p_t i * q_t i] := by
  unfold standardPrecisionOffDiagBlock; rfl
private lemma longitudinalBlockPrecision_entry_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) (s t : Fin T) (j k : Fin 2) :
    longitudinalBlockPrecision p q mStar (s, j) (t, k) =
      (if s = t then
        (∑ i : Fin n, longitudinalDesignP n (p s) i j * longitudinalDesignP n (p s) i k) +
          (if j = k then 1 else 0) +
          (if hs : s.val + 1 < T then ∑ i : Fin n,
            (mStar s • trueTildeQ n (q ⟨s.val + 1, hs⟩)) i j *
              (mStar s • trueTildeQ n (q ⟨s.val + 1, hs⟩)) i k else 0) else 0) +
      (if t.val = s.val + 1 then
        ∑ i : Fin n, (mStar s • trueTildeQ n (q t)) i j * longitudinalDesignP n (p t) i k
      else 0) +
      (if s.val = t.val + 1 then
        ∑ i : Fin n, longitudinalDesignP n (p s) i j * (mStar t • trueTildeQ n (q s)) i k
      else 0) := by
  rw [longitudinalBlockPrecision_def, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.transpose_apply, longitudinalBlockB_apply_split]
  have hone : (1 : Matrix (Fin T × Fin 2) (Fin T × Fin 2) ℝ) (s, j) (t, k) =
      if s = t then (if j = k then 1 else 0) else 0 := by
    by_cases hst : s = t <;> simp [Matrix.one_apply, hst, Prod.ext_iff]
  have hsplit : ∀ r : Fin T, (∑ i : Fin n,
      ((if r = s then longitudinalDesignP n (p r) i j else 0) +
        (if r.val = s.val + 1 then (mStar s • trueTildeQ n (q r)) i j else 0)) *
      ((if r = t then longitudinalDesignP n (p r) i k else 0) +
        (if r.val = t.val + 1 then (mStar t • trueTildeQ n (q r)) i k else 0))) =
      (∑ i : Fin n, (if r = s then longitudinalDesignP n (p r) i j else 0) *
        (if r = t then longitudinalDesignP n (p r) i k else 0)) +
      (∑ i : Fin n, (if r = s then longitudinalDesignP n (p r) i j else 0) *
        (if r.val = t.val + 1 then (mStar t • trueTildeQ n (q r)) i k else 0)) +
      (∑ i : Fin n, (if r.val = s.val + 1 then (mStar s • trueTildeQ n (q r)) i j else 0) *
        (if r = t then longitudinalDesignP n (p r) i k else 0)) +
      (∑ i : Fin n, (if r.val = s.val + 1 then (mStar s • trueTildeQ n (q r)) i j else 0) *
        (if r.val = t.val + 1 then (mStar t • trueTildeQ n (q r)) i k else 0)) := fun r ↦ by
    simp_rw [add_mul, mul_add, sum_add_distrib]; ring
  simp_rw [hsplit, sum_add_distrib]
  have hA : (∑ r : Fin T, ∑ i : Fin n, (if r = s then longitudinalDesignP n (p r) i j else 0) *
      (if r = t then longitudinalDesignP n (p r) i k else 0)) =
      if s = t then ∑ i, longitudinalDesignP n (p s) i j * longitudinalDesignP n (p s) i k
      else 0 := by
    rw [Finset.sum_eq_single s (fun r _ hrs ↦ by simp [hrs]) (by simp)]
    by_cases hst : s = t <;> simp [hst]
  have hB : (∑ r : Fin T, ∑ i : Fin n, (if r = s then longitudinalDesignP n (p r) i j else 0) *
      (if r.val = t.val + 1 then (mStar t • trueTildeQ n (q r)) i k else 0)) =
      if s.val = t.val + 1 then
        ∑ i, longitudinalDesignP n (p s) i j * (mStar t • trueTildeQ n (q s)) i k else 0 := by
    rw [Finset.sum_eq_single s (fun r _ hrs ↦ by simp [hrs]) (by simp)]
    by_cases h : s.val = t.val + 1 <;> simp [h]
  have hC : (∑ r : Fin T, ∑ i : Fin n,
      (if r.val = s.val + 1 then (mStar s • trueTildeQ n (q r)) i j else 0) *
        (if r = t then longitudinalDesignP n (p r) i k else 0)) =
      if t.val = s.val + 1 then
        ∑ i, (mStar s • trueTildeQ n (q t)) i j * longitudinalDesignP n (p t) i k else 0 := by
    rw [Finset.sum_eq_single t (fun r _ hrt ↦ by simp [hrt]) (by simp)]
    by_cases h : t.val = s.val + 1 <;> simp [h]
  have hD : (∑ r : Fin T, ∑ i : Fin n,
      (if r.val = s.val + 1 then (mStar s • trueTildeQ n (q r)) i j else 0) *
        (if r.val = t.val + 1 then (mStar t • trueTildeQ n (q r)) i k else 0)) =
      if s = t then if hs : s.val + 1 < T then ∑ i : Fin n,
        (mStar s • trueTildeQ n (q ⟨s.val + 1, hs⟩)) i j *
          (mStar s • trueTildeQ n (q ⟨s.val + 1, hs⟩)) i k else 0 else 0 := by
    by_cases hs : s.val + 1 < T
    · rw [Finset.sum_eq_single ⟨s.val + 1, hs⟩
        (fun r _ hr ↦ by simp [show r.val ≠ s.val + 1 from fun h ↦ hr (Fin.ext h)]) (by simp)]
      by_cases hst : s = t
      · subst hst; simp [hs]
      · have hne' : s.val ≠ t.val := Fin.val_ne_of_ne hst
        simp [hst, hne']
    · have hnone : ∀ r : Fin T, r.val ≠ s.val + 1 := fun r hr ↦ hs (hr ▸ r.isLt)
      simp [hs, hnone]
  rw [hA, hB, hC, hD, hone]
  by_cases hst : s = t
  · simp [hst]; ring
  · simp [hst, add_comm]
/-- Diagonal $(t, t)$ block of `longitudinalBlockPrecision` for $t + 1 < T$. -/
theorem longitudinalBlockPrecision_diag_lt {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    {t : Fin T} (ht : t.val + 1 < T) :
    (Matrix.of fun j k : Fin 2 ↦ longitudinalBlockPrecision p q mStar (t, j) (t, k)) =
      !![(n : ℝ) + 1, ∑ i : Fin n, p t i;
        ∑ i : Fin n, p t i,
          (∑ i : Fin n, (p t i ^ 2 + (mStar t * q ⟨t.val + 1, ht⟩ i) ^ 2)) + 1] := by
  refine matrix_ext_fin_two ?_ ?_ ?_ ?_
  · simp [longitudinalBlockPrecision_entry_eq, ht]
  · simp [longitudinalBlockPrecision_entry_eq, ht]
  · simp [longitudinalBlockPrecision_entry_eq, ht]
  · simp [longitudinalBlockPrecision_entry_eq, ht, Finset.sum_add_distrib, sq]; ring
/-- Diagonal $(t, t)$ block of `longitudinalBlockPrecision` for the terminal period $t + 1 = T$. -/
theorem longitudinalBlockPrecision_diag_last {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) {t : Fin T} (ht : t.val + 1 = T) :
    (Matrix.of fun j k : Fin 2 ↦ longitudinalBlockPrecision p q mStar (t, j) (t, k)) =
      !![(n : ℝ) + 1, ∑ i : Fin n, p t i;
        ∑ i : Fin n, p t i, (∑ i : Fin n, p t i ^ 2) + 1] := by
  have hnot : ¬ t.val + 1 < T := by omega
  refine matrix_ext_fin_two ?_ ?_ ?_ ?_ <;> simp [longitudinalBlockPrecision_entry_eq, hnot, sq]
/-- Identification of every $(t, t)$ diagonal block with `standardPrecisionDiagBlock`. -/
theorem standardPrecisionDiagBlock_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (t : Fin T) :
    (Matrix.of fun j k : Fin 2 ↦ longitudinalBlockPrecision p q mStar (t, j) (t, k)) =
      standardPrecisionDiagBlock p q mStar t := by
  by_cases ht : t.val + 1 < T
  · rw [longitudinalBlockPrecision_diag_lt p q mStar ht]
    refine matrix_ext_fin_two ?_ ?_ ?_ ?_
    · simp [standardPrecisionDiagBlock_def]
    · simp [standardPrecisionDiagBlock_def]
    · simp [standardPrecisionDiagBlock_def]
    · simp [standardPrecisionDiagBlock_def, ht, sum_add_distrib]; ring
  · rw [longitudinalBlockPrecision_diag_last p q mStar (by omega)]
    refine matrix_ext_fin_two ?_ ?_ ?_ ?_ <;> simp [standardPrecisionDiagBlock_def, ht]
/-- Off-diagonal adjacent $(s, t)$ and $(t, s)$ blocks ($t = s + 1$) of
`longitudinalBlockPrecision`. -/
theorem longitudinalBlockPrecision_offDiag {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) {s t : Fin T} (hst : t.val = s.val + 1) :
    (Matrix.of fun j k : Fin 2 ↦ longitudinalBlockPrecision p q mStar (s, j) (t, k)) =
        standardPrecisionOffDiagBlock (p t) (q t) (mStar s) ∧
      (Matrix.of fun j k : Fin 2 ↦ longitudinalBlockPrecision p q mStar (t, j) (s, k)) =
        (standardPrecisionOffDiagBlock (p t) (q t) (mStar s))ᵀ := by
  have hne : s ≠ t := fun h ↦ by subst h; omega
  have hnot2 : s.val ≠ (s.val + 1) + 1 := by omega
  have h1 : (Matrix.of fun j k : Fin 2 ↦ longitudinalBlockPrecision p q mStar (s, j) (t, k)) =
      standardPrecisionOffDiagBlock (p t) (q t) (mStar s) := by
    refine matrix_ext_fin_two ?_ ?_ ?_ ?_
    · simp [longitudinalBlockPrecision_entry_eq, hne, hst, hnot2, standardPrecisionOffDiagBlock_def]
    · simp [longitudinalBlockPrecision_entry_eq, hne, hst, hnot2, standardPrecisionOffDiagBlock_def]
    · simp [longitudinalBlockPrecision_entry_eq, hne, hst, hnot2, standardPrecisionOffDiagBlock_def,
        Finset.mul_sum, mul_comm]
    · simp only [Matrix.of_apply, longitudinalBlockPrecision_entry_eq, hne, ↓reduceIte, hst,
        hnot2, Matrix.smul_apply, smul_eq_mul, trueTildeQ_apply, one_ne_zero,
        longitudinalDesignP_apply, zero_add, add_zero, standardPrecisionOffDiagBlock_def,
        Matrix.cons_val_one, Matrix.cons_val_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨h1, ?_⟩
  ext j k
  have hsym := congrArg (fun M : Matrix (Fin T × Fin 2) (Fin T × Fin 2) ℝ ↦ M (t, j) (s, k))
    (longitudinalBlockPrecision_transpose p q mStar)
  rw [Matrix.of_apply, ← hsym, Matrix.transpose_apply, Matrix.transpose_apply]
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M k j) h1
/-- Identification of the $(s, t)$ off-diagonal block ($t = s + 1$) with
`standardPrecisionOffDiagBlock`. -/
theorem standardPrecisionOffDiagBlock_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    {s t : Fin T} (hst : t.val = s.val + 1) :
    (Matrix.of fun j k : Fin 2 ↦ longitudinalBlockPrecision p q mStar (s, j) (t, k)) =
      standardPrecisionOffDiagBlock (p t) (q t) (mStar s) :=
  (longitudinalBlockPrecision_offDiag p q mStar hst).1
/-- Non-adjacent blocks ($s \neq t$ and $|s - t| \ge 2$) of `longitudinalBlockPrecision` vanish. -/
theorem longitudinalBlockPrecision_far {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    {s t : Fin T} (hne : s ≠ t) (h1 : t.val ≠ s.val + 1) (h2 : s.val ≠ t.val + 1)
    (j k : Fin 2) :
    longitudinalBlockPrecision p q mStar (s, j) (t, k) = 0 := by
  simp [longitudinalBlockPrecision_entry_eq, hne, h1, h2]
/-- Witness showing entry $(1, 0)$ of `standardPrecisionOffDiagBlock` is nonzero whereas
`manuscript.tex:1365-1370` prints `0`. -/
theorem standardPrecisionOffDiagBlock_one_zero_ne_zero :
    ∃ (n : ℕ) (p_t q_t : Fin n → ℝ) (m_s : ℝ),
      standardPrecisionOffDiagBlock p_t q_t m_s 1 0 ≠ 0 :=
  ⟨1, fun _ ↦ 0, fun _ ↦ 1, 1, by simp [standardPrecisionOffDiagBlock_def]⟩
end BlockPrecision

-- 3. Conjugate Gaussian posterior and exact product B^T (0, Q_2, ..., Q_T)^T
section StandardBayesPosterior
/-- Standard Bayesian posterior mean $\Lambda^{-1} B^\mathsf{T} \tilde{X}$. -/
noncomputable def standardBayesPostMean {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (xTilde : Fin T × Fin n → ℝ) : Fin T × Fin 2 → ℝ :=
  (longitudinalBlockPrecision p q mStar)⁻¹.mulVec ((longitudinalBlockB p q mStar)ᵀ.mulVec xTilde)
/-- Definition equation for `standardBayesPostMean`. -/
theorem standardBayesPostMean_def {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (xTilde : Fin T × Fin n → ℝ) : standardBayesPostMean p q mStar xTilde =
      (longitudinalBlockPrecision p q mStar)⁻¹.mulVec
        ((longitudinalBlockB p q mStar)ᵀ.mulVec xTilde) := by
  unfold standardBayesPostMean; rfl
/-- Standard Bayesian estimation bias $\Delta = \delta \Lambda^{-1} B^\mathsf{T} (0_{n\times 1},
Q_2, \dots, Q_T)^\mathsf{T}$. -/
noncomputable def standardBayesBias {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (delta : ℝ) : Fin T × Fin 2 → ℝ :=
  delta • ((longitudinalBlockPrecision p q mStar)⁻¹.mulVec
    ((longitudinalBlockB p q mStar)ᵀ.mulVec (tailCovariateVec q)))
/-- Definition equation for `standardBayesBias`. -/
theorem standardBayesBias_def {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (delta : ℝ) : standardBayesBias p q mStar delta =
      delta • ((longitudinalBlockPrecision p q mStar)⁻¹.mulVec
        ((longitudinalBlockB p q mStar)ᵀ.mulVec (tailCovariateVec q))) := by
  unfold standardBayesBias; rfl
/-- Shifting $\tilde{X}$ by $-\delta (0, Q_2, \dots, Q_T)^\mathsf{T}$ shifts
`standardBayesPostMean` by `-standardBayesBias`. -/
theorem standardBayesPostMean_sub_delta_tail {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) (xTilde : Fin T × Fin n → ℝ) (delta : ℝ) :
    standardBayesPostMean p q mStar (xTilde - delta • tailCovariateVec q) =
      standardBayesPostMean p q mStar xTilde - standardBayesBias p q mStar delta := by
  rw [standardBayesPostMean_def, standardBayesPostMean_def, standardBayesBias_def,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul]
/-- Negative twice-log-joint quadratic potential $\|\tilde{X} - B \nu\|_2^2 + \|\nu\|_2^2$. -/
def standardBayesQuadratic {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (xTilde : Fin T × Fin n → ℝ) (ν : Fin T × Fin 2 → ℝ) : ℝ :=
  (xTilde - (longitudinalBlockB p q mStar).mulVec ν) ⬝ᵥ
      (xTilde - (longitudinalBlockB p q mStar).mulVec ν) + ν ⬝ᵥ ν
/-- Definition equation for `standardBayesQuadratic`. -/
theorem standardBayesQuadratic_def {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (xTilde : Fin T × Fin n → ℝ) (ν : Fin T × Fin 2 → ℝ) :
    standardBayesQuadratic p q mStar xTilde ν =
      (xTilde - (longitudinalBlockB p q mStar).mulVec ν) ⬝ᵥ
        (xTilde - (longitudinalBlockB p q mStar).mulVec ν) + ν ⬝ᵥ ν := by
  unfold standardBayesQuadratic; rfl
/-- Completion of squares for `standardBayesQuadratic` around `standardBayesPostMean`. -/
theorem standardBayesQuadratic_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (xTilde : Fin T × Fin n → ℝ) (ν : Fin T × Fin 2 → ℝ) :
    standardBayesQuadratic p q mStar xTilde ν =
      (ν - standardBayesPostMean p q mStar xTilde) ⬝ᵥ
        ((longitudinalBlockPrecision p q mStar).mulVec
          (ν - standardBayesPostMean p q mStar xTilde)) +
        standardBayesQuadratic p q mStar xTilde (standardBayesPostMean p q mStar xTilde) := by
  set B := longitudinalBlockB p q mStar
  set Λ := longitudinalBlockPrecision p q mStar
  set μ := standardBayesPostMean p q mStar xTilde
  have hΛμ : Λ.mulVec μ = Bᵀ.mulVec xTilde := by
    rw [show μ = Λ⁻¹.mulVec (Bᵀ.mulVec xTilde) from standardBayesPostMean_def p q mStar xTilde,
      Matrix.mulVec_mulVec, longitudinalBlockPrecision_mul_inv, Matrix.one_mulVec]
  have hsym : ∀ u v : Fin T × Fin 2 → ℝ, u ⬝ᵥ (Λ.mulVec v) = v ⬝ᵥ (Λ.mulVec u) := fun u v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      longitudinalBlockPrecision_transpose, dotProduct_comm]
  have hquad : ∀ v : Fin T × Fin 2 → ℝ, standardBayesQuadratic p q mStar xTilde v =
      xTilde ⬝ᵥ xTilde + v ⬝ᵥ (Λ.mulVec v) - 2 * (v ⬝ᵥ (Bᵀ.mulVec xTilde)) := fun v ↦ by
    have hBv1 : (B.mulVec v) ⬝ᵥ (B.mulVec v) + v ⬝ᵥ v = v ⬝ᵥ (Λ.mulVec v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose B, Matrix.mulVec_mulVec,
        dotProduct_comm _ v, show v ⬝ᵥ v = v ⬝ᵥ ((1 : Matrix _ _ ℝ).mulVec v) by
          rw [Matrix.one_mulVec], ← dotProduct_add, ← Matrix.add_mulVec,
        ← longitudinalBlockPrecision_def]
    have hBv2 : xTilde ⬝ᵥ (B.mulVec v) = v ⬝ᵥ (Bᵀ.mulVec xTilde) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose B, dotProduct_comm]
    rw [standardBayesQuadratic_def, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm (B.mulVec v) xTilde, hBv2]
    linarith [hBv1]
  have hc1 : ν ⬝ᵥ (Λ.mulVec μ) = ν ⬝ᵥ (Bᵀ.mulVec xTilde) := by rw [hΛμ]
  have hc2 : μ ⬝ᵥ (Λ.mulVec ν) = ν ⬝ᵥ (Bᵀ.mulVec xTilde) := by rw [← hsym ν μ, hc1]
  rw [hquad ν, hquad μ, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    hc1, hc2, hΛμ]
  ring
private lemma standardBayesJoint_eq_const_mul_pdf {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) (xTilde : Fin T × Fin n → ℝ) :
    ∃ C : ℝ, C ≠ 0 ∧ ∀ ν : Fin T × Fin 2 → ℝ,
      TauCeti.Probability.multivariateGaussianPDFReal 0
          (1 : Matrix (Fin T × Fin 2) (Fin T × Fin 2) ℝ) (WithLp.toLp 2 ν) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 ((longitudinalBlockB p q mStar).mulVec ν))
          (1 : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ) (WithLp.toLp 2 xTilde) =
      C * TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 (standardBayesPostMean p q mStar xTilde))
        (longitudinalBlockPrecision p q mStar)⁻¹ (WithLp.toLp 2 ν) := by
  set B := longitudinalBlockB p q mStar
  set Λ := longitudinalBlockPrecision p q mStar
  set μ := standardBayesPostMean p q mStar xTilde
  set cPrior : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin T × Fin 2) : ℝ) / 2) *
    (1 : Matrix (Fin T × Fin 2) (Fin T × Fin 2) ℝ).det ^ (-(1 : ℝ) / 2)
  set cLik : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin T × Fin n) : ℝ) / 2) *
    (1 : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ).det ^ (-(1 : ℝ) / 2)
  set cPost : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin T × Fin 2) : ℝ) / 2) *
    Λ⁻¹.det ^ (-(1 : ℝ) / 2)
  set qMin : ℝ := standardBayesQuadratic p q mStar xTilde μ
  have hcPrior : 0 < cPrior := by
    have : 0 < (1 : Matrix (Fin T × Fin 2) (Fin T × Fin 2) ℝ).det := by
      rw [Matrix.det_one]; norm_num
    positivity
  have hcLik : 0 < cLik := by
    have : 0 < (1 : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ).det := by
      rw [Matrix.det_one]; norm_num
    positivity
  have hcPost : 0 < cPost := by
    have : 0 < Λ⁻¹.det := (longitudinalBlockPrecision_inv_posDef p q mStar).det_pos; positivity
  refine ⟨cPrior * cLik * Real.exp (-qMin / 2) / cPost, by positivity, fun ν ↦ ?_⟩
  have hInPrior : inner ℝ (WithLp.toLp 2 ν - (0 : EuclideanSpace ℝ (Fin T × Fin 2)))
      ((1 : Matrix (Fin T × Fin 2) (Fin T × Fin 2) ℝ)⁻¹.toEuclideanLin
        (WithLp.toLp 2 ν - 0)) = ν ⬝ᵥ ν := by
    rw [sub_zero, inv_one, Matrix.toLpLin_one, LinearMap.id_apply, PiLp.inner_apply, dotProduct]
    exact sum_congr rfl fun _ _ ↦ by simp; ring
  have hInLik : inner ℝ (WithLp.toLp 2 xTilde - WithLp.toLp 2 (B.mulVec ν))
      ((1 : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ)⁻¹.toEuclideanLin
        (WithLp.toLp 2 xTilde - WithLp.toLp 2 (B.mulVec ν))) =
      (xTilde - B.mulVec ν) ⬝ᵥ (xTilde - B.mulVec ν) := by
    rw [inv_one, Matrix.toLpLin_one, LinearMap.id_apply, PiLp.inner_apply, dotProduct]
    exact sum_congr rfl fun _ _ ↦ by simp; ring
  have hInPost : inner ℝ (WithLp.toLp 2 ν - WithLp.toLp 2 μ)
      (Λ⁻¹⁻¹.toEuclideanLin (WithLp.toLp 2 ν - WithLp.toLp 2 μ)) =
      (ν - μ) ⬝ᵥ Λ.mulVec (ν - μ) := by
    rw [longitudinalBlockPrecision_inv_inv_eq, show WithLp.toLp 2 ν - WithLp.toLp 2 μ =
        WithLp.toLp 2 (ν - μ) from rfl, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct]
    exact sum_congr rfl fun _ _ ↦ by simp [Λ, mul_comm]
  simp_rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  rw [hInPrior, hInLik, hInPost]
  have hexp1 : Real.exp (-(ν ⬝ᵥ ν) / 2) *
      Real.exp (-((xTilde - B.mulVec ν) ⬝ᵥ (xTilde - B.mulVec ν)) / 2) =
      Real.exp (-standardBayesQuadratic p q mStar xTilde ν / 2) := by
    rw [← Real.exp_add]; congr 1; rw [standardBayesQuadratic_def]; ring
  have hexp2 : Real.exp (-standardBayesQuadratic p q mStar xTilde ν / 2) =
      Real.exp (-qMin / 2) * Real.exp (-((ν - μ) ⬝ᵥ Λ.mulVec (ν - μ)) / 2) := by
    rw [standardBayesQuadratic_eq p q mStar xTilde ν, ← Real.exp_add]; congr 1; ring
  calc (cPrior * Real.exp (-(ν ⬝ᵥ ν) / 2)) *
        (cLik * Real.exp (-((xTilde - B.mulVec ν) ⬝ᵥ (xTilde - B.mulVec ν)) / 2))
      = (cPrior * cLik) * (Real.exp (-(ν ⬝ᵥ ν) / 2) *
          Real.exp (-((xTilde - B.mulVec ν) ⬝ᵥ (xTilde - B.mulVec ν)) / 2)) := by ring
    _ = (cPrior * cLik) * (Real.exp (-qMin / 2) *
          Real.exp (-((ν - μ) ⬝ᵥ Λ.mulVec (ν - μ)) / 2)) := by rw [hexp1, hexp2]
    _ = cPrior * cLik * Real.exp (-qMin / 2) / cPost *
          (cPost * Real.exp (-((ν - μ) ⬝ᵥ Λ.mulVec (ν - μ)) / 2)) := by field_simp [hcPost.ne']
/-- Full conjugate Gaussian posterior density identity on `EuclideanSpace ℝ (Fin T × Fin 2)`
under the correctly specified linearized model: $\mathcal{N}(\Lambda^{-1} B^\mathsf{T} \tilde{X},
\Lambda^{-1})$. -/
theorem standardBayesPosterior_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    (xTilde : Fin T × Fin n → ℝ) (ν : EuclideanSpace ℝ (Fin T × Fin 2)) :
    let joint : EuclideanSpace ℝ (Fin T × Fin 2) → ℝ := fun z ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0
          (1 : Matrix (Fin T × Fin 2) (Fin T × Fin 2) ℝ) z *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 ((longitudinalBlockB p q mStar).mulVec (WithLp.ofLp z)))
          (1 : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ) (WithLp.toLp 2 xTilde)
    joint ν / (∫ z : EuclideanSpace ℝ (Fin T × Fin 2), joint z ∂volume) =
      TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 (standardBayesPostMean p q mStar xTilde))
        (longitudinalBlockPrecision p q mStar)⁻¹ ν := by
  intro joint
  obtain ⟨C, hC, hEq⟩ := standardBayesJoint_eq_const_mul_pdf p q mStar xTilde
  have hJoint : ∀ z : EuclideanSpace ℝ (Fin T × Fin 2),
      joint z = C * TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 (standardBayesPostMean p q mStar xTilde))
        (longitudinalBlockPrecision p q mStar)⁻¹ z := fun z ↦ by
    simpa [joint, WithLp.toLp_ofLp] using hEq (WithLp.ofLp z)
  have hMarg : (∫ z : EuclideanSpace ℝ (Fin T × Fin 2), joint z ∂volume) = C := by
    simp_rw [hJoint, integral_const_mul,
      integral_multivariateGaussianPDFReal_eq_one _
        (longitudinalBlockPrecision_inv_posDef p q mStar), mul_one]
  rw [hJoint ν, hMarg, mul_div_cancel_left₀ _ hC]
/-- Full conjugate Gaussian posterior density identity on `EuclideanSpace ℝ (Fin T × Fin 2)`
under additive misspecification $f = f^\ast + \delta$: mean shifts by `-standardBayesBias` with
covariance $\Lambda^{-1}$. -/
theorem standardBayesPosterior_misspecified_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ)
    (mStar : Fin T → ℝ) (xTilde : Fin T × Fin n → ℝ) (delta : ℝ)
    (ν : EuclideanSpace ℝ (Fin T × Fin 2)) :
    let jointMis : EuclideanSpace ℝ (Fin T × Fin 2) → ℝ := fun z ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0
          (1 : Matrix (Fin T × Fin 2) (Fin T × Fin 2) ℝ) z *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 ((longitudinalBlockB p q mStar).mulVec (WithLp.ofLp z) +
            delta • tailCovariateVec q))
          (1 : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ) (WithLp.toLp 2 xTilde)
    jointMis ν / (∫ z : EuclideanSpace ℝ (Fin T × Fin 2), jointMis z ∂volume) =
      TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 (standardBayesPostMean p q mStar xTilde - standardBayesBias p q mStar delta))
        (longitudinalBlockPrecision p q mStar)⁻¹ ν := by
  intro jointMis
  have hShift : jointMis = fun z ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0
          (1 : Matrix (Fin T × Fin 2) (Fin T × Fin 2) ℝ) z *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 ((longitudinalBlockB p q mStar).mulVec (WithLp.ofLp z)))
          (1 : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ)
          (WithLp.toLp 2 (xTilde - delta • tailCovariateVec q)) := by
    ext z; dsimp only [jointMis]
    have hdiff : WithLp.toLp 2 xTilde -
        WithLp.toLp 2 ((longitudinalBlockB p q mStar).mulVec (WithLp.ofLp z) +
          delta • tailCovariateVec q) =
        WithLp.toLp 2 (xTilde - delta • tailCovariateVec q) -
          WithLp.toLp 2 ((longitudinalBlockB p q mStar).mulVec (WithLp.ofLp z)) := by
      apply WithLp.ofLp_injective 2; ext k; simp [sub_eq_add_neg, add_assoc]
    simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, hdiff]
  rw [hShift, standardBayesPosterior_eq p q mStar (xTilde - delta • tailCovariateVec q) ν,
    standardBayesPostMean_sub_delta_tail]
/-- Witness showing the posterior covariance $\Lambda^{-1}$ differs from $\Lambda$ (correcting
`manuscript.tex:1343, 1374`). -/
theorem standardBayesCov_ne_precision :
    ∃ (p q : Fin 1 → Fin 1 → ℝ) (mStar : Fin 1 → ℝ),
      (longitudinalBlockPrecision p q mStar)⁻¹ ≠ longitudinalBlockPrecision p q mStar := by
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun h ↦ ?_⟩
  let Λ := longitudinalBlockPrecision (T := 1) (n := 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
  have h1 := congrArg (fun M : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ ↦
    (M * Λ) ((0 : Fin 1), (0 : Fin 2)) ((0 : Fin 1), (0 : Fin 2))) h
  rw [longitudinalBlockPrecision_inv_mul, Matrix.one_apply_eq] at h1
  have hd := longitudinalBlockPrecision_diag_last (T := 1) (n := 1)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (t := 0) rfl
  have h00 : Λ (0, 0) (0, 0) = (1 : ℝ) + 1 := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hd
  have h01 : Λ (0, 0) (0, 1) = 0 := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hd
  have h10 : Λ (0, 1) (0, 0) = 0 := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hd
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
  simp [Fin.sum_univ_two, Λ, h00, h01, h10] at h1
  norm_num at h1
private lemma longitudinalBlockB_transpose_mulVec_tailCovariateVec {T n : ℕ}
    (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ) (s : Fin T) (j : Fin 2) :
    ((longitudinalBlockB p q mStar)ᵀ.mulVec (tailCovariateVec q)) (s, j) =
      (if 0 < s.val then (if j = 0 then ∑ i : Fin n, q s i else ∑ i : Fin n, p s i * q s i)
      else 0) +
      if hs : s.val + 1 < T then
        (if j = 0 then 0 else mStar s * ∑ i : Fin n, q ⟨s.val + 1, hs⟩ i ^ 2) else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Matrix.transpose_apply, longitudinalBlockB_apply_split, tailCovariateVec_apply,
    add_mul, sum_add_distrib]
  have h1 : (∑ t : Fin T, ∑ i : Fin n, (if t = s then longitudinalDesignP n (p t) i j else 0) *
      if 0 < t.val then q t i else 0) = if 0 < s.val then
        (if j = 0 then ∑ i : Fin n, q s i else ∑ i : Fin n, p s i * q s i) else 0 := by
    rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [hts]) (by simp)]
    by_cases hs : 0 < s.val <;> by_cases hj : j = 0 <;> simp [hs, hj, mul_comm]
  have h2 : (∑ t : Fin T, ∑ i : Fin n,
      (if t.val = s.val + 1 then (mStar s • trueTildeQ n (q t)) i j else 0) *
        if 0 < t.val then q t i else 0) = if hs : s.val + 1 < T then
        (if j = 0 then 0 else mStar s * ∑ i : Fin n, q ⟨s.val + 1, hs⟩ i ^ 2) else 0 := by
    by_cases hs : s.val + 1 < T
    · rw [Finset.sum_eq_single ⟨s.val + 1, hs⟩
        (fun t _ hne ↦ by simp [show t.val ≠ s.val + 1 from fun h ↦ hne (Fin.ext h)]) (by simp)]
      have hpos : 0 < (⟨s.val + 1, hs⟩ : Fin T).val := Nat.succ_pos s.val
      by_cases hj : j = 0 <;>
        simp [hs, hpos, hj, Matrix.smul_apply, smul_eq_mul, trueTildeQ_apply,
          Finset.mul_sum, mul_assoc, sq]
    · have hnone : ∀ t : Fin T, t.val ≠ s.val + 1 := fun t ht ↦ hs (ht ▸ t.isLt)
      simp [hs, hnone]
  rw [h1, h2]
/-- Exact block 1 ($s = 0$) of $B^\mathsf{T}(0_{n\times 1}, Q_2, \dots, Q_T)^\mathsf{T}$. -/
theorem exactBTQBlock1_eq {T n : ℕ} (hT : 2 ≤ T) (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ) :
    (fun j : Fin 2 ↦
      ((longitudinalBlockB p q mStar)ᵀ.mulVec (tailCovariateVec q)) (⟨0, by omega⟩, j)) =
      ![0, mStar ⟨0, by omega⟩ * ∑ i : Fin n, q ⟨1, by omega⟩ i ^ 2] := by
  refine ext_fin_two ?_ ?_ <;>
    simp [longitudinalBlockB_transpose_mulVec_tailCovariateVec, show 0 + 1 < T by omega]
/-- Exact interior block $s$ ($0 < s$, $s + 1 < T$) of
$B^\mathsf{T}(0_{n\times 1}, Q_2, \dots, Q_T)^\mathsf{T}$. -/
theorem exactBTQBlockMid_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    {s : Fin T} (hs0 : 0 < s.val) (hs1 : s.val + 1 < T) :
    (fun j : Fin 2 ↦
      ((longitudinalBlockB p q mStar)ᵀ.mulVec (tailCovariateVec q)) (s, j)) =
      ![∑ i : Fin n, q s i,
        (∑ i : Fin n, p s i * q s i) + mStar s * ∑ i : Fin n, q ⟨s.val + 1, hs1⟩ i ^ 2] := by
  refine ext_fin_two ?_ ?_ <;>
    simp [longitudinalBlockB_transpose_mulVec_tailCovariateVec, hs0, hs1]
/-- Exact terminal block $s$ ($0 < s$, $s + 1 = T$) of
$B^\mathsf{T}(0_{n\times 1}, Q_2, \dots, Q_T)^\mathsf{T}$. -/
theorem exactBTQBlockLast_eq {T n : ℕ} (p q : Fin T → Fin n → ℝ) (mStar : Fin T → ℝ)
    {s : Fin T} (hs0 : 0 < s.val) (hs1 : s.val + 1 = T) :
    (fun j : Fin 2 ↦
      ((longitudinalBlockB p q mStar)ᵀ.mulVec (tailCovariateVec q)) (s, j)) =
      ![∑ i : Fin n, q s i, ∑ i : Fin n, p s i * q s i] := by
  have hnot : ¬ s.val + 1 < T := by omega
  refine ext_fin_two ?_ ?_ <;>
    simp [longitudinalBlockB_transpose_mulVec_tailCovariateVec, hs0, hnot]
/-- Witness showing row 2 entry $m_0^\ast \sum_i q_{1i}^2$ differs from the printed expression
$\sum_i (q_{1i} m_0^\ast)^2$ on `manuscript.tex:1394`. -/
theorem exactBTQ_block1_ne_printed :
    ∃ (n : ℕ) (q₁ : Fin n → ℝ) (m₀ : ℝ),
      m₀ * ∑ i : Fin n, q₁ i ^ 2 ≠ ∑ i : Fin n, (q₁ i * m₀) ^ 2 :=
  ⟨1, fun _ ↦ 1, 2, by norm_num⟩
end StandardBayesPosterior

-- 4. Schur complement formula and nonzero expected standard Bayesian bias (T = 2)
section NonzeroStandardBayesBias
/-- Schur-complement factor
$s_2 = \sum_{i=1}^n (q_{1i} - (K_{10} + p_{1i} K_{11}))^2 + K_{10}^2 + K_{11}^2 \ge 0$. -/
noncomputable def schurS2 {n : ℕ} (p₁ q₁ : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (q₁ i - (cutBiasVec n p₁ q₁ 0 + p₁ i * cutBiasVec n p₁ q₁ 1)) ^ 2) +
    cutBiasVec n p₁ q₁ 0 ^ 2 + cutBiasVec n p₁ q₁ 1 ^ 2
/-- Definition equation for `schurS2`. -/
theorem schurS2_def {n : ℕ} (p₁ q₁ : Fin n → ℝ) : schurS2 p₁ q₁ =
    (∑ i : Fin n, (q₁ i - (cutBiasVec n p₁ q₁ 0 + p₁ i * cutBiasVec n p₁ q₁ 1)) ^ 2) +
      cutBiasVec n p₁ q₁ 0 ^ 2 + cutBiasVec n p₁ q₁ 1 ^ 2 := by unfold schurS2; rfl
/-- Nonnegativity of `schurS2 p₁ q₁`. -/
theorem schurS2_nonneg {n : ℕ} (p₁ q₁ : Fin n → ℝ) : 0 ≤ schurS2 p₁ q₁ := by
  rw [schurS2_def]
  exact add_nonneg (add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
/-- Strict positivity `0 < schurS2 p₁ q₁` whenever `q₁ ≠ 0`. -/
theorem schurS2_pos_of_ne_zero {n : ℕ} (p₁ : Fin n → ℝ) {q₁ : Fin n → ℝ} (hq : q₁ ≠ 0) :
    0 < schurS2 p₁ q₁ := by
  refine lt_of_le_of_ne (schurS2_nonneg p₁ q₁) (Ne.symm fun h0 ↦ hq ?_)
  rw [schurS2_def] at h0
  have ha : 0 ≤ ∑ i : Fin n,
      (q₁ i - (cutBiasVec n p₁ q₁ 0 + p₁ i * cutBiasVec n p₁ q₁ 1)) ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum : ∑ i : Fin n,
      (q₁ i - (cutBiasVec n p₁ q₁ 0 + p₁ i * cutBiasVec n p₁ q₁ 1)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (cutBiasVec n p₁ q₁ 0), sq_nonneg (cutBiasVec n p₁ q₁ 1)]
  have hk0 : cutBiasVec n p₁ q₁ 0 = 0 := by nlinarith [sq_nonneg (cutBiasVec n p₁ q₁ 1)]
  have hk1 : cutBiasVec n p₁ q₁ 1 = 0 := by nlinarith
  have hterm := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum
  ext i
  have hi := sq_eq_zero_iff.mp (hterm i (mem_univ i))
  rw [hk0, hk1, mul_zero, add_zero, sub_zero] at hi
  exact hi
private lemma cutBiasVec_mul_precision {n : ℕ} (p q : Fin n → ℝ) :
    (longitudinalPrecision n p).mulVec (cutBiasVec n p q) =
      (longitudinalDesignP n p)ᵀ.mulVec q := by
  rw [cutBiasVec_eq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    longitudinalPrecision_mul_inv, Matrix.one_mul]
/-- Alternative inner-product form `schurS2 p₁ q₁ = ∑ q₁^2 - (K_{10} ∑ q₁ + K_{11} ∑ p₁ q₁)`. -/
theorem schurS2_eq_sub {n : ℕ} (p₁ q₁ : Fin n → ℝ) :
    schurS2 p₁ q₁ = (∑ i : Fin n, q₁ i ^ 2) -
      (cutBiasVec n p₁ q₁ 0 * ∑ i : Fin n, q₁ i +
        cutBiasVec n p₁ q₁ 1 * ∑ i : Fin n, p₁ i * q₁ i) := by
  set k₀ := cutBiasVec n p₁ q₁ 0; set k₁ := cutBiasVec n p₁ q₁ 1
  have hmul := cutBiasVec_mul_precision p₁ q₁
  have hm0 : ((n : ℝ) + 1) * k₀ + (∑ i : Fin n, p₁ i) * k₁ = ∑ i : Fin n, q₁ i := by
    simpa [k₀, k₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, longitudinalPrecision_apply,
      longitudinalDesignP_apply] using congrFun hmul 0
  have hm1 : (∑ i : Fin n, p₁ i) * k₀ + ((∑ i : Fin n, p₁ i ^ 2) + 1) * k₁ =
      ∑ i : Fin n, p₁ i * q₁ i := by
    simpa [k₀, k₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, longitudinalPrecision_apply,
      longitudinalDesignP_apply] using congrFun hmul 1
  have hexp : ∑ i : Fin n, (q₁ i - (k₀ + p₁ i * k₁)) ^ 2 =
      (∑ i : Fin n, q₁ i ^ 2) - 2 * k₀ * (∑ i : Fin n, q₁ i) -
        2 * k₁ * (∑ i : Fin n, p₁ i * q₁ i) + (n : ℝ) * k₀ ^ 2 +
        2 * k₀ * k₁ * (∑ i : Fin n, p₁ i) + k₁ ^ 2 * (∑ i : Fin n, p₁ i ^ 2) := by
    have hterm : ∀ i : Fin n, (q₁ i - (k₀ + p₁ i * k₁)) ^ 2 =
        q₁ i ^ 2 - 2 * k₀ * q₁ i - 2 * k₁ * (p₁ i * q₁ i) +
          k₀ ^ 2 + 2 * k₀ * k₁ * p₁ i + k₁ ^ 2 * p₁ i ^ 2 := fun _ ↦ by ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [schurS2_def]
  change (∑ i : Fin n, (q₁ i - (k₀ + p₁ i * k₁)) ^ 2) + k₀ ^ 2 + k₁ ^ 2 =
    (∑ i : Fin n, q₁ i ^ 2) - (k₀ * ∑ i : Fin n, q₁ i + k₁ * ∑ i : Fin n, p₁ i * q₁ i)
  rw [hexp, ← hm0, ← hm1]; ring
/-- Exact closed-form two-period ($T = 2$) Schur complement formula for
`standardBayesBias ... (0, 1)`. -/
theorem standardBayesBias_theta1_eq_schur {n : ℕ} (p q : Fin 2 → Fin n → ℝ) (mStar : Fin 2 → ℝ)
    (delta : ℝ) :
    standardBayesBias p q mStar delta (0, 1) =
      delta * (mStar 0 * longitudinalPrecisionInv n (p 0) 1 1 * schurS2 (p 1) (q 1)) /
        (1 + mStar 0 ^ 2 * longitudinalPrecisionInv n (p 0) 1 1 * schurS2 (p 1) (q 1)) := by
  let c₁ := longitudinalPrecisionInv n (p 0) 1 1
  let s₂ := schurS2 (p 1) (q 1); let m₀ := mStar 0; let K₁ := cutBiasVec n (p 1) (q 1)
  have hc₁ : 0 < c₁ := by
    simp only [c₁, longitudinalPrecisionInv_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    exact div_pos (by positivity) (longitudinalDet_pos n (p 0))
  have hs₂ : 0 ≤ s₂ := schurS2_nonneg (p 1) (q 1)
  let denom := 1 + m₀ ^ 2 * c₁ * s₂
  have hden : 0 < denom := by dsimp [denom]; positivity
  let v : Fin 2 × Fin 2 → ℝ := fun (t, j) ↦
    if t = 0 then (m₀ * s₂ / denom) * longitudinalPrecisionInv n (p 0) j 1 else (1 / denom) * K₁ j
  have hs2_eq := schurS2_eq_sub (p 1) (q 1)
  have hb00 (j k : Fin 2) : longitudinalBlockPrecision p q mStar (0, j) (0, k) =
      longitudinalPrecision n (p 0) j k +
        if j = 1 ∧ k = 1 then m₀ ^ 2 * ∑ i : Fin n, q 1 i ^ 2 else 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M j k)
      (longitudinalBlockPrecision_diag_lt p q mStar (t := 0) (by decide))
    rcases fin_two_eq_or j with rfl | rfl <;> rcases fin_two_eq_or k with rfl | rfl <;>
      simp [longitudinalPrecision_apply, sum_add_distrib, mul_pow, ← mul_sum] at h ⊢ <;> linarith
  have hb11 (j k : Fin 2) : longitudinalBlockPrecision p q mStar (1, j) (1, k) =
      longitudinalPrecision n (p 1) j k := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M j k)
      (longitudinalBlockPrecision_diag_last p q mStar (t := 1) (by decide))
    rcases fin_two_eq_or j with rfl | rfl <;> rcases fin_two_eq_or k with rfl | rfl <;>
      simpa [longitudinalPrecision_apply] using h
  have hoff := longitudinalBlockPrecision_offDiag p q mStar (s := 0) (t := 1) rfl
  have hb01 (j k : Fin 2) : longitudinalBlockPrecision p q mStar (0, j) (1, k) =
      if j = 1 then (if k = 0 then m₀ * ∑ i, q 1 i else m₀ * ∑ i, p 1 i * q 1 i) else 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M j k) hoff.1
    rcases fin_two_eq_or j with rfl | rfl <;> rcases fin_two_eq_or k with rfl | rfl <;>
      simpa [standardPrecisionOffDiagBlock_def] using h
  have hb10 (j k : Fin 2) : longitudinalBlockPrecision p q mStar (1, j) (0, k) =
      if k = 1 then (if j = 0 then m₀ * ∑ i, q 1 i else m₀ * ∑ i, p 1 i * q 1 i) else 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M j k) hoff.2
    rcases fin_two_eq_or j with rfl | rfl <;> rcases fin_two_eq_or k with rfl | rfl <;>
      simpa [standardPrecisionOffDiagBlock_def] using h
  have hL0 (j : Fin 2) : ∑ k : Fin 2, longitudinalPrecision n (p 0) j k *
      longitudinalPrecisionInv n (p 0) k 1 = if j = 1 then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M j 1)
      (longitudinalPrecision_mul_inv n (p 0))
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h.trans (by by_cases hj : j = 1 <;> simp [hj])
  have hKmul (j : Fin 2) : ∑ k : Fin 2, longitudinalPrecision n (p 1) j k * K₁ k =
      if j = 0 then ∑ i, q 1 i else ∑ i, p 1 i * q 1 i := by
    have h := congrFun (cutBiasVec_mul_precision (p 1) (q 1)) j
    rw [Matrix.mulVec, dotProduct] at h; rw [h]
    rcases fin_two_eq_or j with rfl | rfl <;> simp [Matrix.mulVec, dotProduct]
  have hbt1 := exactBTQBlock1_eq (by decide) p q mStar
  have hbt2 := exactBTQBlockLast_eq p q mStar (s := 1) (by decide) rfl
  have hbt1_0 : ((longitudinalBlockB p q mStar)ᵀ.mulVec (tailCovariateVec q)) (0, 0) = 0 :=
    congrFun hbt1 0
  have hbt1_1 : ((longitudinalBlockB p q mStar)ᵀ.mulVec (tailCovariateVec q)) (0, 1) =
      m₀ * ∑ i : Fin n, q 1 i ^ 2 := congrFun hbt1 1
  have hbt2_0 : ((longitudinalBlockB p q mStar)ᵀ.mulVec (tailCovariateVec q)) (1, 0) =
      ∑ i : Fin n, q 1 i := congrFun hbt2 0
  have hbt2_1 : ((longitudinalBlockB p q mStar)ᵀ.mulVec (tailCovariateVec q)) (1, 1) =
      ∑ i : Fin n, p 1 i * q 1 i := congrFun hbt2 1
  have hΛv : (longitudinalBlockPrecision p q mStar).mulVec v =
      (longitudinalBlockB p q mStar)ᵀ.mulVec (tailCovariateVec q) := by
    ext ⟨t, j⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    rcases fin_two_eq_or t with rfl | rfl <;> rcases fin_two_eq_or j with rfl | rfl
    · rw [hbt1_0]
      simp only [Fin.sum_univ_two, hb00, hb01, v, ↓reduceIte, zero_ne_one, false_and,
        add_zero, zero_mul]
      have h0 := hL0 0; simp only [zero_ne_one, ↓reduceIte, Fin.sum_univ_two] at h0
      change longitudinalPrecision n (p 0) 0 0 * (m₀ * s₂ / denom *
          longitudinalPrecisionInv n (p 0) 0 1) +
        longitudinalPrecision n (p 0) 0 1 * (m₀ * s₂ / denom * c₁) = 0
      rw [show longitudinalPrecision n (p 0) 0 0 * (m₀ * s₂ / denom *
          longitudinalPrecisionInv n (p 0) 0 1) +
          longitudinalPrecision n (p 0) 0 1 * (m₀ * s₂ / denom * c₁) = (m₀ * s₂ / denom) *
            (longitudinalPrecision n (p 0) 0 0 * longitudinalPrecisionInv n (p 0) 0 1 +
              longitudinalPrecision n (p 0) 0 1 * c₁) by ring, h0, mul_zero]
    · rw [hbt1_1]
      simp only [Fin.sum_univ_two, hb00, hb01, v, ↓reduceIte, one_ne_zero, zero_ne_one,
        true_and, add_zero]
      have h1 := hL0 1; simp only [↓reduceIte, Fin.sum_univ_two] at h1
      have hk : K₁ 0 * ∑ i, q 1 i + K₁ 1 * ∑ i, p 1 i * q 1 i = (∑ i, q 1 i ^ 2) - s₂ := by
        linarith [hs2_eq]
      change longitudinalPrecision n (p 0) 1 0 * (m₀ * s₂ / denom *
          longitudinalPrecisionInv n (p 0) 0 1) +
        (longitudinalPrecision n (p 0) 1 1 + m₀ ^ 2 * ∑ i, q 1 i ^ 2) * (m₀ * s₂ / denom * c₁) +
        ((m₀ * ∑ i, q 1 i) * (1 / denom * K₁ 0) +
          (m₀ * ∑ i, p 1 i * q 1 i) * (1 / denom * K₁ 1)) = m₀ * ∑ i, q 1 i ^ 2
      rw [show longitudinalPrecision n (p 0) 1 0 * (m₀ * s₂ / denom *
          longitudinalPrecisionInv n (p 0) 0 1) +
          (longitudinalPrecision n (p 0) 1 1 + m₀ ^ 2 * ∑ i, q 1 i ^ 2) * (m₀ * s₂ / denom * c₁) +
          ((m₀ * ∑ i, q 1 i) * (1 / denom * K₁ 0) +
            (m₀ * ∑ i, p 1 i * q 1 i) * (1 / denom * K₁ 1)) =
          (m₀ * s₂ / denom) * (longitudinalPrecision n (p 0) 1 0 *
            longitudinalPrecisionInv n (p 0) 0 1 + longitudinalPrecision n (p 0) 1 1 * c₁) +
          (m₀ ^ 3 * s₂ * c₁ * ∑ i, q 1 i ^ 2 +
            m₀ * (K₁ 0 * ∑ i, q 1 i + K₁ 1 * ∑ i, p 1 i * q 1 i)) / denom by ring, h1, hk]
      field_simp [hden.ne']; dsimp [denom]; ring
    · rw [hbt2_0]
      simp only [Fin.sum_univ_two, hb10, hb11, v, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul,
        zero_add]
      have h0 := hKmul 0; simp only [↓reduceIte, Fin.sum_univ_two] at h0
      change (m₀ * ∑ i, q 1 i) * (m₀ * s₂ / denom * c₁) +
        (longitudinalPrecision n (p 1) 0 0 * (1 / denom * K₁ 0) +
          longitudinalPrecision n (p 1) 0 1 * (1 / denom * K₁ 1)) = ∑ i, q 1 i
      rw [show (m₀ * ∑ i, q 1 i) * (m₀ * s₂ / denom * c₁) +
          (longitudinalPrecision n (p 1) 0 0 * (1 / denom * K₁ 0) +
            longitudinalPrecision n (p 1) 0 1 * (1 / denom * K₁ 1)) =
          (m₀ ^ 2 * c₁ * s₂ / denom) * ∑ i, q 1 i + (1 / denom) *
            (longitudinalPrecision n (p 1) 0 0 * K₁ 0 + longitudinalPrecision n (p 1) 0 1 * K₁ 1)
          by ring, h0]
      field_simp [hden.ne']; dsimp [denom]; ring
    · rw [hbt2_1]
      simp only [Fin.sum_univ_two, hb10, hb11, v, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul,
        zero_add]
      have h1 := hKmul 1; simp only [one_ne_zero, ↓reduceIte, Fin.sum_univ_two] at h1
      change (m₀ * ∑ i, p 1 i * q 1 i) * (m₀ * s₂ / denom * c₁) +
        (longitudinalPrecision n (p 1) 1 0 * (1 / denom * K₁ 0) +
          longitudinalPrecision n (p 1) 1 1 * (1 / denom * K₁ 1)) = ∑ i, p 1 i * q 1 i
      rw [show (m₀ * ∑ i, p 1 i * q 1 i) * (m₀ * s₂ / denom * c₁) +
          (longitudinalPrecision n (p 1) 1 0 * (1 / denom * K₁ 0) +
            longitudinalPrecision n (p 1) 1 1 * (1 / denom * K₁ 1)) =
          (m₀ ^ 2 * c₁ * s₂ / denom) * ∑ i, p 1 i * q 1 i + (1 / denom) *
            (longitudinalPrecision n (p 1) 1 0 * K₁ 0 + longitudinalPrecision n (p 1) 1 1 * K₁ 1)
          by ring, h1]
      field_simp [hden.ne']; dsimp [denom]; ring
  have hsol : (longitudinalBlockPrecision p q mStar)⁻¹.mulVec
      ((longitudinalBlockB p q mStar)ᵀ.mulVec (tailCovariateVec q)) = v := by
    rw [← hΛv, Matrix.mulVec_mulVec, longitudinalBlockPrecision_inv_mul, Matrix.one_mulVec]
  rw [standardBayesBias_def, Pi.smul_apply, smul_eq_mul, hsol]
  simp only [v, ↓reduceIte]; change delta * (m₀ * s₂ / denom * c₁) = delta * (m₀ * c₁ * s₂) / denom
  ring
/-- Nonvanishing of `standardBayesBias p q mStar delta (0, 1)` whenever `delta ≠ 0`, `mStar 0 ≠ 0`,
and `q 1 ≠ 0` ($T = 2$). -/
theorem standardBayesBias_theta1_ne_zero {n : ℕ} (p q : Fin 2 → Fin n → ℝ) (mStar : Fin 2 → ℝ)
    {delta : ℝ} (hdelta : delta ≠ 0) (hm0 : mStar 0 ≠ 0) (hq : q 1 ≠ 0) :
    standardBayesBias p q mStar delta (0, 1) ≠ 0 := by
  rw [standardBayesBias_theta1_eq_schur]
  have hc₁ : 0 < longitudinalPrecisionInv n (p 0) 1 1 := by
    simp only [longitudinalPrecisionInv_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    exact div_pos (by positivity) (longitudinalDet_pos n (p 0))
  have hs₂ : 0 < schurS2 (p 1) (q 1) := schurS2_pos_of_ne_zero (p 1) hq
  have hden : 0 < 1 + mStar 0 ^ 2 * longitudinalPrecisionInv n (p 0) 1 1 * schurS2 (p 1) (q 1) := by
    positivity
  exact div_ne_zero (mul_ne_zero hdelta (mul_ne_zero (mul_ne_zero hm0 hc₁.ne') hs₂.ne')) hden.ne'
/-- Pointwise separation witness for $T = 2, n = 2$: cut inference has zero bias
(`cutBiasIntercept = 0` and `cutBiasParam = 0`), while standard Bayesian inference has strictly
nonzero $\theta_1$ bias. -/
theorem standardBayesBias_theta1_ne_zero_of_cutBias_eq_zero (mStar : Fin 2 → ℝ) {delta : ℝ}
    (hdelta : delta ≠ 0) (hm0 : mStar 0 ≠ 0) :
    ∃ p q : Fin 2 → Fin 2 → ℝ, cutBiasIntercept 2 (p 1) (q 1) = 0 ∧
      cutBiasParam 2 (p 1) (q 1) = 0 ∧ standardBayesBias p q mStar delta (0, 1) ≠ 0 := by
  refine ⟨fun _ _ ↦ 0, ![0, ![1, -1]], ?_, ?_, ?_⟩
  · simp [cutBiasIntercept_eq, Fin.sum_univ_two]
  · simp [cutBiasParam_eq, Fin.sum_univ_two]
  · exact standardBayesBias_theta1_ne_zero _ _ mStar hdelta hm0 fun h ↦ by
      have h0 := congrFun h 0; simp at h0
private lemma measurable_longitudinalDet {n : ℕ} : Measurable (longitudinalDet n) := by
  rw [show longitudinalDet n = fun p : Fin n → ℝ ↦
      ((n : ℝ) + 1) * ((∑ i : Fin n, p i ^ 2) + 1) - (∑ i : Fin n, p i) ^ 2 from
    funext (longitudinalDet_eq n)]
  exact (measurable_const.mul ((measurable_sum_finset _ fun i _ ↦
    (measurable_pi_apply i).pow_const 2).add measurable_const)).sub
    ((measurable_sum_finset _ fun i _ ↦ measurable_pi_apply i).pow_const 2)
private lemma measurable_cutBiasVec {n : ℕ} (j : Fin 2) :
    Measurable (fun pq : (Fin n → ℝ) × (Fin n → ℝ) ↦ cutBiasVec n pq.1 pq.2 j) := by
  have hp : Measurable (fun pq : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, pq.1 i) :=
    measurable_sum_finset _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst
  have hp2 : Measurable (fun pq : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, pq.1 i ^ 2) :=
    measurable_sum_finset _ fun i _ ↦ ((measurable_pi_apply i).comp measurable_fst).pow_const 2
  have hq : Measurable (fun pq : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, pq.2 i) :=
    measurable_sum_finset _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd
  have hpq : Measurable (fun pq : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, pq.1 i * pq.2 i) :=
    measurable_sum_finset _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd)
  have hdet : Measurable (fun pq : (Fin n → ℝ) × (Fin n → ℝ) ↦ longitudinalDet n pq.1) :=
    measurable_longitudinalDet.comp measurable_fst
  rcases fin_two_eq_or j with rfl | rfl
  · rw [show (fun pq : (Fin n → ℝ) × (Fin n → ℝ) ↦ cutBiasVec n pq.1 pq.2 0) =
      fun pq ↦ (((∑ i : Fin n, pq.1 i ^ 2) + 1) * (∑ i : Fin n, pq.2 i) -
        (∑ i : Fin n, pq.1 i) * ∑ i : Fin n, pq.1 i * pq.2 i) / longitudinalDet n pq.1 from
      funext fun pq ↦ by rw [cutBiasVec_zero_eq_cutBiasIntercept, cutBiasIntercept_eq]]
    exact (((hp2.add measurable_const).mul hq).sub (hp.mul hpq)).div hdet
  · rw [show (fun pq : (Fin n → ℝ) × (Fin n → ℝ) ↦ cutBiasVec n pq.1 pq.2 1) =
      fun pq ↦ (((n : ℝ) + 1) * (∑ i : Fin n, pq.1 i * pq.2 i) -
        (∑ i : Fin n, pq.1 i) * ∑ i : Fin n, pq.2 i) / longitudinalDet n pq.1 from
      funext fun pq ↦ by rw [cutBiasVec_one_eq_cutBiasParam, cutBiasParam_eq]]
    exact ((measurable_const.mul hpq).sub (hp.mul hq)).div hdet
private lemma measurable_schurS2 {n : ℕ} :
    Measurable (fun pq : (Fin n → ℝ) × (Fin n → ℝ) ↦ schurS2 pq.1 pq.2) := by
  rw [show (fun pq : (Fin n → ℝ) × (Fin n → ℝ) ↦ schurS2 pq.1 pq.2) =
      fun pq ↦ (∑ i : Fin n, (pq.2 i - (cutBiasVec n pq.1 pq.2 0 +
        pq.1 i * cutBiasVec n pq.1 pq.2 1)) ^ 2) +
        cutBiasVec n pq.1 pq.2 0 ^ 2 + cutBiasVec n pq.1 pq.2 1 ^ 2 from
      funext fun pq ↦ schurS2_def pq.1 pq.2]
  have hk0 := measurable_cutBiasVec (n := n) 0; have hk1 := measurable_cutBiasVec (n := n) 1
  exact ((measurable_sum_finset _ fun i _ ↦ (((measurable_pi_apply i).comp measurable_snd).sub
    (hk0.add (((measurable_pi_apply i).comp measurable_fst).mul hk1))).pow_const 2).add
    (hk0.pow_const 2)).add (hk1.pow_const 2)
private lemma measurable_standardBayesBias_theta1 {n : ℕ} (mStar : Fin 2 → ℝ) (delta : ℝ) :
    Measurable (fun pq : (Fin 2 → Fin n → ℝ) × (Fin 2 → Fin n → ℝ) ↦
      standardBayesBias pq.1 pq.2 mStar delta (0, 1)) := by
  rw [show (fun pq : (Fin 2 → Fin n → ℝ) × (Fin 2 → Fin n → ℝ) ↦
      standardBayesBias pq.1 pq.2 mStar delta (0, 1)) =
      fun pq ↦ delta * (mStar 0 * (((n : ℝ) + 1) / longitudinalDet n (pq.1 0)) *
        schurS2 (pq.1 1) (pq.2 1)) / (1 + mStar 0 ^ 2 * (((n : ℝ) + 1) /
        longitudinalDet n (pq.1 0)) * schurS2 (pq.1 1) (pq.2 1)) from
    funext fun pq ↦ by
      rw [standardBayesBias_theta1_eq_schur]; simp [longitudinalPrecisionInv_apply]]
  have hc1 : Measurable (fun pq : (Fin 2 → Fin n → ℝ) × (Fin 2 → Fin n → ℝ) ↦
      ((n : ℝ) + 1) / longitudinalDet n (pq.1 0)) :=
    measurable_const.div
      (measurable_longitudinalDet.comp ((measurable_pi_apply 0).comp measurable_fst))
  have hs2 : Measurable (fun pq : (Fin 2 → Fin n → ℝ) × (Fin 2 → Fin n → ℝ) ↦
      schurS2 (pq.1 1) (pq.2 1)) := by
    rw [show (fun pq : (Fin 2 → Fin n → ℝ) × (Fin 2 → Fin n → ℝ) ↦ schurS2 (pq.1 1) (pq.2 1)) =
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ schurS2 x.1 x.2) ∘
        (fun pq ↦ (pq.1 1, pq.2 1)) from rfl]
    exact measurable_schurS2.comp
      (((measurable_pi_apply 1).comp measurable_fst).prodMk
        ((measurable_pi_apply 1).comp measurable_snd))
  exact (measurable_const.mul ((measurable_const.mul hc1).mul hs2)).div
    (measurable_const.add ((measurable_const.mul hc1).mul hs2))
/-- Uniform bound `|standardBayesBias p q mStar delta (0, 1)| ≤ |delta| / |mStar 0|`. -/
theorem abs_standardBayesBias_theta1_le {n : ℕ} (p q : Fin 2 → Fin n → ℝ) (mStar : Fin 2 → ℝ)
    {delta : ℝ} (hm0 : mStar 0 ≠ 0) :
    |standardBayesBias p q mStar delta (0, 1)| ≤ |delta| / |mStar 0| := by
  rw [standardBayesBias_theta1_eq_schur]
  set c₁ := longitudinalPrecisionInv n (p 0) 1 1; set s₂ := schurS2 (p 1) (q 1)
  have hc₁ : 0 < c₁ := by
    simp only [c₁, longitudinalPrecisionInv_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    exact div_pos (by positivity) (longitudinalDet_pos n (p 0))
  have hs₂ : 0 ≤ s₂ := schurS2_nonneg (p 1) (q 1)
  have hden : 0 < 1 + mStar 0 ^ 2 * c₁ * s₂ := by positivity
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (abs_pos.mpr hm0)]
  simp only [abs_mul, abs_of_pos hc₁, abs_of_nonneg hs₂]
  have hsq : |mStar 0| * |mStar 0| = mStar 0 ^ 2 := by rw [← sq, sq_abs]
  calc (|delta| * (|mStar 0| * c₁ * s₂)) * |mStar 0|
      = |delta| * (|mStar 0| * |mStar 0| * c₁ * s₂) := by ring
    _ = |delta| * (mStar 0 ^ 2 * c₁ * s₂) := by rw [hsq]
    _ ≤ |delta| * (1 + mStar 0 ^ 2 * c₁ * s₂) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
/-- General Bochner nonzero expected standard Bayesian bias when `q ω 1 ≠ 0` on a set of
positive measure. -/
theorem integral_standardBayesBiasTheta1_ne_zero_of_support {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (p q : Ω → Fin 2 → Fin n → ℝ) (mStar : Fin 2 → ℝ) {delta : ℝ}
    (hdelta : delta ≠ 0) (hm0 : mStar 0 ≠ 0)
    (hint : Integrable (fun ω ↦ standardBayesBias (p ω) (q ω) mStar delta (0, 1)) μ)
    (hpos : 0 < μ {ω | q ω 1 ≠ 0}) :
    (∫ ω, standardBayesBias (p ω) (q ω) mStar delta (0, 1) ∂μ) ≠ 0 := by
  have hsign : ∀ ω : Ω, 0 ≤ delta * mStar 0 * standardBayesBias (p ω) (q ω) mStar delta (0, 1) :=
    fun ω ↦ by
      rw [standardBayesBias_theta1_eq_schur]
      have hc₁ : 0 < longitudinalPrecisionInv n (p ω 0) 1 1 := by
        simp only [longitudinalPrecisionInv_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        exact div_pos (by positivity) (longitudinalDet_pos n (p ω 0))
      have hs₂ : 0 ≤ schurS2 (p ω 1) (q ω 1) := schurS2_nonneg (p ω 1) (q ω 1)
      have hden : 0 < 1 + mStar 0 ^ 2 * longitudinalPrecisionInv n (p ω 0) 1 1 *
          schurS2 (p ω 1) (q ω 1) := by positivity
      rw [mul_div_assoc', show delta * mStar 0 * (delta * (mStar 0 *
          longitudinalPrecisionInv n (p ω 0) 1 1 * schurS2 (p ω 1) (q ω 1))) =
          (delta * mStar 0) ^ 2 * longitudinalPrecisionInv n (p ω 0) 1 1 *
            schurS2 (p ω 1) (q ω 1) by ring]
      exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hc₁.le) hs₂) hden.le
  have hsupp : {ω | q ω 1 ≠ 0} ⊆
      Function.support (fun ω ↦ standardBayesBias (p ω) (q ω) mStar delta (0, 1)) := fun ω hq ↦
    standardBayesBias_theta1_ne_zero (p ω) (q ω) mStar hdelta hm0 hq
  rcases lt_or_gt_of_ne (mul_ne_zero hdelta hm0) with hneg | hgt
  · have hnn : 0 ≤ fun ω ↦ -standardBayesBias (p ω) (q ω) mStar delta (0, 1) := fun ω ↦ by
      dsimp; nlinarith [hsign ω]
    have hsupp_neg : Function.support (fun ω ↦ -standardBayesBias (p ω) (q ω) mStar delta (0, 1)) =
        Function.support (fun ω ↦ standardBayesBias (p ω) (q ω) mStar delta (0, 1)) := by
      ext ω; simp [Function.mem_support]
    have hpos_int : 0 < ∫ ω, -standardBayesBias (p ω) (q ω) mStar delta (0, 1) ∂μ := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnn hint.neg, hsupp_neg]
      exact lt_of_lt_of_le hpos (measure_mono hsupp)
    rw [integral_neg] at hpos_int; linarith
  · have hnn : 0 ≤ fun ω ↦ standardBayesBias (p ω) (q ω) mStar delta (0, 1) := fun ω ↦ by
      dsimp; nlinarith [hsign ω]
    have hpos_int : 0 < ∫ ω, standardBayesBias (p ω) (q ω) mStar delta (0, 1) ∂μ := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnn hint]
      exact lt_of_lt_of_le hpos (measure_mono hsupp)
    exact hpos_int.ne'
private lemma standardBayesBias_pi_eq_schur {n : ℕ} (mStar : Fin 2 → ℝ) (delta : ℝ)
    (ω : Fin 4 → Fin n → ℝ) :
    standardBayesBias ![ω 0, ω 1] ![ω 2, ω 3] mStar delta (0, 1) =
      delta * (mStar 0 * (((n : ℝ) + 1) / longitudinalDet n (ω 0)) * schurS2 (ω 1) (ω 3)) /
        (1 + mStar 0 ^ 2 * (((n : ℝ) + 1) / longitudinalDet n (ω 0)) *
          schurS2 (ω 1) (ω 3)) := by
  rw [standardBayesBias_theta1_eq_schur]; simp [longitudinalPrecisionInv_apply]
private lemma measurable_pi_inv_det {n : ℕ} :
    Measurable (fun ω : Fin 4 → Fin n → ℝ ↦ ((n : ℝ) + 1) / longitudinalDet n (ω 0)) :=
  measurable_const.div (measurable_longitudinalDet.comp (measurable_pi_apply 0))
private lemma measurable_pi_schurS2 {n : ℕ} :
    Measurable (fun ω : Fin 4 → Fin n → ℝ ↦ schurS2 (ω 1) (ω 3)) := by
  rw [show (fun ω : Fin 4 → Fin n → ℝ ↦ schurS2 (ω 1) (ω 3)) =
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ schurS2 x.1 x.2) ∘
        (fun ω : Fin 4 → Fin n → ℝ ↦ (ω 1, ω 3)) from rfl]
  exact measurable_schurS2.comp ((measurable_pi_apply 1).prodMk (measurable_pi_apply 3))
private lemma measurable_pi_schur_rhs {n : ℕ} (mStar : Fin 2 → ℝ) (delta : ℝ) :
    Measurable (fun ω : Fin 4 → Fin n → ℝ ↦
      delta * (mStar 0 * (((n : ℝ) + 1) / longitudinalDet n (ω 0)) * schurS2 (ω 1) (ω 3)) /
        (1 + mStar 0 ^ 2 * (((n : ℝ) + 1) / longitudinalDet n (ω 0)) *
          schurS2 (ω 1) (ω 3))) :=
  (measurable_const.mul ((measurable_const.mul measurable_pi_inv_det).mul
    measurable_pi_schurS2)).div
    (measurable_const.add ((measurable_const.mul measurable_pi_inv_det).mul
      measurable_pi_schurS2))
private lemma measurable_pi_standardBayesBias_theta1 {n : ℕ} (mStar : Fin 2 → ℝ) (delta : ℝ) :
    Measurable (fun ω : Fin 4 → Fin n → ℝ ↦
      standardBayesBias ![ω 0, ω 1] ![ω 2, ω 3] mStar delta (0, 1)) :=
  (funext (standardBayesBias_pi_eq_schur mStar delta)) ▸
    measurable_pi_schur_rhs mStar delta
private lemma pi_measure_pos_eval_three {n : ℕ} (μStep : Fin 4 → Measure (Fin n → ℝ))
    [∀ k, IsProbabilityMeasure (μStep k)] (hq_supp : 0 < μStep 3 {v : Fin n → ℝ | v ≠ 0}) :
    0 < Measure.pi μStep {ω : Fin 4 → Fin n → ℝ | (![ω 2, ω 3]) 1 ≠ 0} := by
  have hpre : {ω : Fin 4 → Fin n → ℝ | (![ω 2, ω 3]) 1 ≠ 0} =
      (Function.eval (β := fun _ : Fin 4 ↦ Fin n → ℝ) 3) ⁻¹'
        ({(0 : Fin n → ℝ)}ᶜ : Set (Fin n → ℝ)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_singleton_iff, Function.eval]
  rw [hpre, (MeasureTheory.measurePreserving_eval μStep 3).measure_preimage
    (measurableSet_singleton (0 : Fin n → ℝ)).compl.nullMeasurableSet]
  exact hq_supp
private lemma integrable_pi_standardBayesBias_theta1 {n : ℕ}
    (μStep : Fin 4 → Measure (Fin n → ℝ)) [∀ k, IsProbabilityMeasure (μStep k)]
    (mStar : Fin 2 → ℝ) (delta : ℝ) (hm0 : mStar 0 ≠ 0) :
    Integrable (fun ω : Fin 4 → Fin n → ℝ ↦
      standardBayesBias ![ω 0, ω 1] ![ω 2, ω 3] mStar delta (0, 1)) (Measure.pi μStep) :=
  MeasureTheory.Integrable.of_bound
    (measurable_pi_standardBayesBias_theta1 mStar delta).aestronglyMeasurable
    (|delta| / |mStar 0|) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_standardBayesBias_theta1_le ![ω 0, ω 1] ![ω 2, ω 3] mStar hm0)
/-- Under an independent product probability measure `Measure.pi μStep` on `Fin 4 → Fin n → ℝ`
where $Q_1$ is centered (giving zero expected cut bias) and nonzero with positive probability,
standard Bayesian inference has strictly nonzero expected bias on $\theta_1$. -/
theorem integral_standardBayesBiasTheta1_ne_zero {n : ℕ}
    (μStep : Fin 4 → Measure (Fin n → ℝ)) [∀ k, IsProbabilityMeasure (μStep k)]
    (mStar : Fin 2 → ℝ) {delta : ℝ} (hdelta : delta ≠ 0) (hm0 : mStar 0 ≠ 0)
    (hq_int : ∀ i : Fin n, Integrable (fun v ↦ v i) (μStep 3))
    (hq_zero : ∀ i : Fin n, ∫ v, v i ∂(μStep 3) = 0)
    (hq_supp : 0 < μStep 3 {v : Fin n → ℝ | v ≠ 0}) (p₁ : Fin n → ℝ) :
    (∫ v, cutBiasIntercept n p₁ v ∂(μStep 3) = 0) ∧
      (∫ v, cutBiasParam n p₁ v ∂(μStep 3) = 0) ∧
      (∫ ω : Fin 4 → Fin n → ℝ,
        standardBayesBias ![ω 0, ω 1] ![ω 2, ω 3] mStar delta (0, 1) ∂(Measure.pi μStep)) ≠ 0 :=
  ⟨integral_cutBiasIntercept_eq_zero p₁ hq_int hq_zero,
    integral_cutBiasParam_eq_zero p₁ hq_int hq_zero,
    @integral_standardBayesBiasTheta1_ne_zero_of_support (Fin 4 → Fin n → ℝ) inferInstance
      (Measure.pi μStep) n (fun ω ↦ ![ω 0, ω 1]) (fun ω ↦ ![ω 2, ω 3]) mStar delta hdelta hm0
      (integrable_pi_standardBayesBias_theta1 μStep mStar delta hm0)
      (pi_measure_pos_eval_three μStep hq_supp)⟩
end NonzeroStandardBayesBias

end Papers.arxiv_2211_03274
