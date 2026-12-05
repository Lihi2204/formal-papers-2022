module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Nir Weinberger, "Mean
   Estimation in High-Dimensional Binary Markov Gaussian Mixture Models", arXiv:2206.02455,
   https://arxiv.org/abs/2206.02455. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02455.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Block Averages, Spectral Estimators, Correlation Estimators, and Lemma 6

Block decomposition (`n = k * ℓ`), empirical/population block covariance matrices, measurable
spectral extraction (`maxEigenval` and `maxEigenvec`), rank-1 Davis–Kahan recovery, PCA and
correlation/flip estimators (`pcaEstimator`, `corrEstimator`, `flipEstimator`), and **Lemma 6**
(`\ref{lem:analysis of the random gain}`) for *Mean Estimation in High-Dimensional Binary Markov
Gaussian Mixture Models* (`arXiv:2206.02455`).

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Section 2 and `\eqref{eq: general PCA estimation rule}`: `blockIndex`, `blockSampleAvg`,
    `blockSignGain`, `blockNoiseAvg`, `gainSecondMoment`, `empBlockCov`, `popBlockCov`,
    `maxEigenval`, `maxEigenvec`, `pcaEstimator`.
  - Eq. `\eqref{eq: estimator for rho}` and Section 3: `corrEstimator`, `flipEstimator`,
    `oneDimCorrEstimator`, `oneDimFlipEstimator`.
  - Lemma `\ref{lem:analysis of the random gain}`: `blockSignGain_sq_nonneg`,
    `blockSignGain_sq_le_one`, `one_div_le_gainSecondMoment`, `gainSecondMoment_le_one`,
    `variance_blockSignGain_sq_le`, `integral_one_sub_blockSignGain_sq_le`,
    `half_le_gainSecondMoment`, `iIndepFun_blockSignGain_sq`.

## Formalization Notes

None for the definitions and Lemma `\ref{lem:analysis of the random gain}` formalized in this
module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2206_02455

/-! ### 1. Block Partition, Block Averages, and Empirical/Population Covariances -/

section BlockStructure

/-- Canonical index `(i, j) ↦ i * k + j` in `Fin (k * ℓ)` for block `i : Fin ℓ` and offset
`j : Fin k`. -/
def blockIndex {k ℓ : ℕ} (i : Fin ℓ) (j : Fin k) : Fin (k * ℓ) :=
  ⟨i.val * k + j.val, by nlinarith [i.isLt, j.isLt]⟩

lemma blockIndex_def {k ℓ : ℕ} (i : Fin ℓ) (j : Fin k) :
    blockIndex i j = ⟨i.val * k + j.val, by nlinarith [i.isLt, j.isLt]⟩ := rfl

lemma blockIndex_injective {k ℓ : ℕ} :
    Function.Injective (fun p : Fin ℓ × Fin k ↦ blockIndex p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hv : i₁.val * k + j₁.val = i₂.val * k + j₂.val := congrArg Fin.val h
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact j₁.elim0
  have hdiv : (k * i₁.val + j₁.val) / k = (k * i₂.val + j₂.val) / k := by
    rw [mul_comm k i₁.val, mul_comm k i₂.val, hv]
  rw [Nat.mul_add_div hk_pos, Nat.mul_add_div hk_pos,
    Nat.div_eq_of_lt j₁.isLt, Nat.div_eq_of_lt j₂.isLt, add_zero, add_zero] at hdiv
  have hj : j₁.val = j₂.val := by rw [hdiv] at hv; omega
  exact Prod.ext (Fin.ext hdiv) (Fin.ext hj)

lemma blockIndex_strictMono_right {k ℓ : ℕ} (i : Fin ℓ) :
    StrictMono (fun j : Fin k ↦ blockIndex i j) := by
  intro j₁ j₂ h
  change i.val * k + j₁.val < i.val * k + j₂.val
  omega

/-- Product equivalence `Fin ℓ × Fin k ≃ Fin (k * ℓ)` via `blockIndex`. -/
def blockIndexEquiv (k ℓ : ℕ) : Fin ℓ × Fin k ≃ Fin (k * ℓ) where
  toFun p := blockIndex p.1 p.2
  invFun m :=
    let hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
      have hm := m.isLt; simp [hk0] at hm
    (⟨m.val / k, Nat.div_lt_of_lt_mul (by simp [m.isLt])⟩,
      ⟨m.val % k, Nat.mod_lt m.val hk⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact j.elim0
    ext
    · change (i.val * k + j.val) / k = i.val
      rw [mul_comm i.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]
    · change (i.val * k + j.val) % k = j.val
      rw [mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv m := by
    ext
    have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
      have hm := m.isLt; simp [h0] at hm
    change m.val / k * k + m.val % k = m.val
    rw [mul_comm]
    exact Nat.div_add_mod m.val k

/-- `i`-th block sample average `X̄_i = k⁻¹ ∑_{j ∈ I_i} X_j` (deterministic un-randomized
block average; in quadratic expressions `X̄_i X̄_iᵀ` the Rademacher sign `R_i ∈ {±1}` cancels). -/
noncomputable def blockSampleAvg {d : ℕ} (k ℓ : ℕ)
    (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) (i : Fin ℓ) :
    EuclideanSpace ℝ (Fin d) :=
  ((k : ℝ)⁻¹) • ∑ j : Fin k, X (blockIndex i j)

lemma blockSampleAvg_def {d : ℕ} (k ℓ : ℕ)
    (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) (i : Fin ℓ) :
    blockSampleAvg k ℓ X i = ((k : ℝ)⁻¹) • ∑ j : Fin k, X (blockIndex i j) := rfl

@[fun_prop] lemma measurable_blockSampleAvg {d k ℓ : ℕ} (i : Fin ℓ) :
    Measurable (fun X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦ blockSampleAvg k ℓ X i) := by
  unfold blockSampleAvg
  have hsum : Measurable (fun X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin k, X (blockIndex i j)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply (blockIndex i j)
  exact hsum.const_smul ((k : ℝ)⁻¹)

/-- `i`-th block sign gain `S̄_i = k⁻¹ ∑_{j ∈ I_i} signVal (S_{j+1})` for
`s : Fin (k * ℓ + 1) → Bool`. -/
noncomputable def blockSignGain (k ℓ : ℕ)
    (s : Fin (k * ℓ + 1) → Bool) (i : Fin ℓ) : ℝ :=
  ((k : ℝ)⁻¹) * ∑ j : Fin k, signVal (s (blockIndex i j).succ)

lemma blockSignGain_def (k ℓ : ℕ) (s : Fin (k * ℓ + 1) → Bool) (i : Fin ℓ) :
    blockSignGain k ℓ s i = ((k : ℝ)⁻¹) * ∑ j : Fin k, signVal (s (blockIndex i j).succ) := rfl

lemma measurable_blockSignGain (k ℓ : ℕ) (i : Fin ℓ) :
    Measurable (fun s : Fin (k * ℓ + 1) → Bool ↦ blockSignGain k ℓ s i) := .of_discrete

/-- `i`-th block noise average `Z̄_i = k⁻¹ ∑_{j ∈ I_i} Z_j`. -/
noncomputable def blockNoiseAvg {d : ℕ} (k ℓ : ℕ)
    (Z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) (i : Fin ℓ) :
    EuclideanSpace ℝ (Fin d) :=
  ((k : ℝ)⁻¹) • ∑ j : Fin k, Z (blockIndex i j)

lemma blockNoiseAvg_def {d : ℕ} (k ℓ : ℕ)
    (Z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) (i : Fin ℓ) :
    blockNoiseAvg k ℓ Z i = ((k : ℝ)⁻¹) • ∑ j : Fin k, Z (blockIndex i j) := rfl

@[fun_prop] lemma measurable_blockNoiseAvg {d k ℓ : ℕ} (i : Fin ℓ) :
    Measurable (fun Z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦ blockNoiseAvg k ℓ Z i) := by
  unfold blockNoiseAvg
  have hsum : Measurable (fun Z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin k, Z (blockIndex i j)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply (blockIndex i j)
  exact hsum.const_smul ((k : ℝ)⁻¹)

/-- Decomposition of the block sample average `blockSampleAvg` of `gaussianMarkovSample θ sz`
into `blockSignGain • θ + blockNoiseAvg`. -/
lemma blockSampleAvg_gaussianMarkovSample {d k ℓ : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)))
    (i : Fin ℓ) :
    blockSampleAvg k ℓ (gaussianMarkovSample θ sz) i =
      blockSignGain k ℓ sz.1 i • θ + blockNoiseAvg k ℓ sz.2 i := by
  simp only [blockSampleAvg_def, blockSignGain_def, blockNoiseAvg_def, gaussianMarkovSample_apply,
    Finset.sum_add_distrib, smul_add, ← Finset.sum_smul, smul_smul]

/-- Second moment `ξ_k = E[(k⁻¹ ∑_{j=1}^k S_j)^2]` of the block sign gain under
`markovSignMeasure k δ`. -/
noncomputable def gainSecondMoment (k : ℕ) (δ : ℝ) : ℝ :=
  ∫ s : Fin (k + 1) → Bool, ((((k : ℝ)⁻¹) * ∑ j : Fin k, signVal (s j.succ)) ^ 2)
    ∂(markovSignMeasure k δ)

lemma gainSecondMoment_def (k : ℕ) (δ : ℝ) :
    gainSecondMoment k δ =
      ∫ s : Fin (k + 1) → Bool, ((((k : ℝ)⁻¹) * ∑ j : Fin k, signVal (s j.succ)) ^ 2)
        ∂(markovSignMeasure k δ) := rfl

lemma gainSecondMoment_eq_blockSignGain {k ℓ : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (_hℓ : 0 < ℓ) (i : Fin ℓ) :
    gainSecondMoment k δ =
      ∫ s : Fin (k * ℓ + 1) → Bool, (blockSignGain k ℓ s i) ^ 2 ∂(markovSignMeasure (k * ℓ) δ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [gainSecondMoment_def, blockSignGain_def]
  have ham : i.val * k + k ≤ k * ℓ := by
    have := i.isLt
    nlinarith
  have hmap := markovSignMeasure_map_shiftWindow (n := k * ℓ) (m := k) (a := i.val * k) ham h0 h1
  have hcomp : (fun s : Fin (k * ℓ + 1) → Bool ↦ (blockSignGain k ℓ s i) ^ 2) =
      (fun r : Fin (k + 1) → Bool ↦ ((((k : ℝ)⁻¹) * ∑ j : Fin k, signVal (r j.succ)) ^ 2)) ∘
        shiftWindow ham := by
    ext s
    simp only [Function.comp_apply, blockSignGain_def, shiftWindow_apply, blockIndex, Fin.succ_mk,
      Fin.val_succ]
    have hsum : ∑ j : Fin k, signVal (s ⟨i.val * k + j.val + 1, by
          have hi := i.isLt; have hj := j.isLt; nlinarith⟩) =
        ∑ j : Fin k, signVal (s ⟨i.val * k + (j.val + 1), by
          have hi := i.isLt; have hj := j.isLt; omega⟩) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : (⟨i.val * k + j.val + 1, by
            have hi := i.isLt; have hj := j.isLt; nlinarith⟩ : Fin (k * ℓ + 1)) =
          ⟨i.val * k + (j.val + 1), by
            have hi := i.isLt; have hj := j.isLt; omega⟩ := Fin.ext (by ring)
      rw [heq]
    rw [hsum]
  rw [gainSecondMoment_def, ← hmap, hcomp,
    integral_map (Measurable.aemeasurable .of_discrete)
      (Measurable.aestronglyMeasurable .of_discrete)]
  rfl

/-- Empirical block sample covariance matrix `Σ̂_{n, k}(X) = ℓ⁻¹ ∑_{i=1}^ℓ X̄_i X̄_iᵀ`. -/
noncomputable def empBlockCov {d : ℕ} (k ℓ : ℕ)
    (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
    Matrix.vecMulVec (blockSampleAvg k ℓ X i).ofLp (blockSampleAvg k ℓ X i).ofLp

lemma empBlockCov_def {d : ℕ} (k ℓ : ℕ)
    (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    empBlockCov k ℓ X =
      ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
        Matrix.vecMulVec (blockSampleAvg k ℓ X i).ofLp (blockSampleAvg k ℓ X i).ofLp := rfl

lemma empBlockCov_eq_sampleSecondMoment {d : ℕ} (k ℓ : ℕ)
    (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    empBlockCov k ℓ X =
      TauCeti.sampleSecondMoment (fun i : Fin ℓ ↦ (blockSampleAvg k ℓ X i).ofLp) := by
  ext a b
  simp [empBlockCov_def, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]

lemma isHermitian_empBlockCov {d : ℕ} (k ℓ : ℕ)
    (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    (empBlockCov k ℓ X).IsHermitian := by
  rw [empBlockCov_eq_sampleSecondMoment]
  exact TauCeti.isHermitian_sampleSecondMoment _

lemma posSemidef_empBlockCov {d : ℕ} (k ℓ : ℕ)
    (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    (empBlockCov k ℓ X).PosSemidef := by
  rw [empBlockCov_eq_sampleSecondMoment]
  exact TauCeti.posSemidef_sampleSecondMoment _

@[fun_prop] lemma measurable_empBlockCov {d k ℓ : ℕ} :
    Measurable (empBlockCov (d := d) k ℓ) := by
  unfold empBlockCov
  have hsum : Measurable (fun X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin ℓ,
        Matrix.vecMulVec (blockSampleAvg k ℓ X i).ofLp (blockSampleAvg k ℓ X i).ofLp) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
    have hcoord (c : Fin d) :
        Measurable (fun X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
          (blockSampleAvg k ℓ X i).ofLp c) :=
      (EuclideanSpace.proj c).continuous.measurable.comp (measurable_blockSampleAvg i)
    exact (hcoord a).mul (hcoord b)
  exact hsum.const_smul ((ℓ : ℝ)⁻¹)

/-- Population block covariance matrix `Σ_{n, k}(θ) = ξ_k θ θᵀ + k⁻¹ I_d`. -/
noncomputable def popBlockCov {d : ℕ} (k : ℕ) (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.spikedCovariance ((k : ℝ)⁻¹) (gainSecondMoment k δ * ‖θ‖ ^ 2)
    (if θ = 0 then 0 else (‖θ‖⁻¹ • θ).ofLp)

lemma popBlockCov_def {d : ℕ} (k : ℕ) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    popBlockCov k δ θ =
      Matrix.spikedCovariance ((k : ℝ)⁻¹) (gainSecondMoment k δ * ‖θ‖ ^ 2)
        (if θ = 0 then 0 else (‖θ‖⁻¹ • θ).ofLp) := rfl

lemma popBlockCov_eq_vecMulVec {d : ℕ} (k : ℕ) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    popBlockCov k δ θ =
      ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (gainSecondMoment k δ) • Matrix.vecMulVec θ.ofLp θ.ofLp := by
  rw [popBlockCov_def, Matrix.spikedCovariance_def]
  by_cases hθ : θ = 0
  · subst hθ
    ext a b
    simp [Matrix.vecMulVec]
  · rw [ite_eq_right hθ]
    ext a b
    have hnorm : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, PiLp.smul_apply, star_trivial]
    have hsq : ‖θ‖⁻¹ * (‖θ‖⁻¹ * ‖θ‖ ^ 2) = 1 := by field_simp [hnorm]
    calc
      (k : ℝ)⁻¹ * (if a = b then 1 else 0) +
          gainSecondMoment k δ * ‖θ‖ ^ 2 * ((‖θ‖⁻¹ * θ.ofLp a) * (‖θ‖⁻¹ * θ.ofLp b))
        = (k : ℝ)⁻¹ * (if a = b then 1 else 0) +
            gainSecondMoment k δ * (θ.ofLp a * θ.ofLp b) *
              (‖θ‖⁻¹ * (‖θ‖⁻¹ * ‖θ‖ ^ 2)) := by ring
      _ = (k : ℝ)⁻¹ * (if a = b then 1 else 0) +
            gainSecondMoment k δ * (θ.ofLp a * θ.ofLp b) := by rw [hsq, mul_one]

lemma isHermitian_popBlockCov {d : ℕ} (k : ℕ) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    (popBlockCov k δ θ).IsHermitian := by
  rw [popBlockCov_def]
  exact Matrix.isHermitian_spikedCovariance _ _ _

lemma l2_opNorm_empBlockCov_sub_popBlockCov_le {d : ℕ} (k ℓ : ℕ) (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d))
    (sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))) :
    ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖ ≤
      |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) ^ 2 - gainSecondMoment k δ| *
          ‖θ‖ ^ 2 +
        2 * ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
          (blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖ * ‖θ‖ +
        ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
          Matrix.vecMulVec (blockNoiseAvg k ℓ sz.2 i).ofLp (blockNoiseAvg k ℓ sz.2 i).ofLp -
            ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
  let sbar : Fin ℓ → ℝ := fun i ↦ blockSignGain k ℓ sz.1 i
  let zbar : Fin ℓ → EuclideanSpace ℝ (Fin d) := fun i ↦ blockNoiseAvg k ℓ sz.2 i
  let u : EuclideanSpace ℝ (Fin d) :=
    ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, sbar i • zbar i
  let A : Matrix (Fin d) (Fin d) ℝ :=
    (((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (sbar i) ^ 2 - gainSecondMoment k δ) •
      Matrix.vecMulVec θ.ofLp θ.ofLp
  let B : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.vecMulVec u.ofLp θ.ofLp + Matrix.vecMulVec θ.ofLp u.ofLp
  let C : Matrix (Fin d) (Fin d) ℝ :=
    ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (zbar i).ofLp (zbar i).ofLp -
      ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hdecomp : empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ =
      A + B + C := by
    ext a b
    have hsum_ofLp (f : Fin ℓ → EuclideanSpace ℝ (Fin d)) (c : Fin d) :
        (∑ i : Fin ℓ, f i).ofLp c = ∑ i : Fin ℓ, (f i).ofLp c := by
      classical
      induction (Finset.univ : Finset (Fin ℓ)) using Finset.induction with
      | empty => simp
      | insert i S hi ih => simp [Finset.sum_insert hi, ih]
    simp only [empBlockCov_def, popBlockCov_eq_vecMulVec, blockSampleAvg_gaussianMarkovSample,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
      A, B, C, u, sbar, zbar]
    rw [hsum_ofLp, hsum_ofLp]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib]
    have hs1 : (ℓ : ℝ)⁻¹ * ∑ x : Fin ℓ, sbar x * θ.ofLp a * (sbar x * θ.ofLp b) =
        ((ℓ : ℝ)⁻¹ * ∑ x : Fin ℓ, sbar x ^ 2) * (θ.ofLp a * θ.ofLp b) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hs2 : (ℓ : ℝ)⁻¹ * ∑ x : Fin ℓ, (zbar x).ofLp a * (sbar x * θ.ofLp b) =
        ((ℓ : ℝ)⁻¹ * ∑ x : Fin ℓ, sbar x * (zbar x).ofLp a) * θ.ofLp b := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hs3 : (ℓ : ℝ)⁻¹ * ∑ x : Fin ℓ, sbar x * θ.ofLp a * (zbar x).ofLp b =
        θ.ofLp a * ((ℓ : ℝ)⁻¹ * ∑ x : Fin ℓ, sbar x * (zbar x).ofLp b) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    dsimp only [sbar, zbar] at hs1 hs2 hs3
    rw [hs1, hs2, hs3]
    ring
  have hnorm_rank1 (x y : EuclideanSpace ℝ (Fin d)) :
      ‖Matrix.vecMulVec x.ofLp y.ofLp‖ ≤ ‖x‖ * ‖y‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg x) (norm_nonneg y))
      fun w ↦ ?_
    have hmul : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
        (Matrix.vecMulVec x.ofLp y.ofLp) w = ⟪y, w⟫_ℝ • x := by
      ext a
      change (Matrix.vecMulVec x.ofLp y.ofLp *ᵥ w.ofLp) a = ⟪y, w⟫_ℝ * x.ofLp a
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, norm_smul, Real.norm_eq_abs]
    calc
      |⟪y, w⟫_ℝ| * ‖x‖ ≤ (‖y‖ * ‖w‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm y w) (norm_nonneg x)
      _ = (‖x‖ * ‖y‖) * ‖w‖ := by ring
  have hA : ‖A‖ ≤
      |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (sbar i) ^ 2 - gainSecondMoment k δ| * ‖θ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (sbar i) ^ 2 - gainSecondMoment k δ| *
          ‖Matrix.vecMulVec θ.ofLp θ.ofLp‖
        ≤ |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (sbar i) ^ 2 - gainSecondMoment k δ| * (‖θ‖ * ‖θ‖) :=
          mul_le_mul_of_nonneg_left (hnorm_rank1 θ θ) (abs_nonneg _)
      _ = _ := by ring
  have hB : ‖B‖ ≤ 2 * ‖u‖ * ‖θ‖ := by
    calc
      ‖B‖ ≤ ‖Matrix.vecMulVec u.ofLp θ.ofLp‖ + ‖Matrix.vecMulVec θ.ofLp u.ofLp‖ :=
        norm_add_le _ _
      _ ≤ ‖u‖ * ‖θ‖ + ‖θ‖ * ‖u‖ := add_le_add (hnorm_rank1 u θ) (hnorm_rank1 θ u)
      _ = 2 * ‖u‖ * ‖θ‖ := by ring
  rw [hdecomp]
  calc
    ‖A + B + C‖ ≤ ‖A + B‖ + ‖C‖ := norm_add_le _ _
    _ ≤ (‖A‖ + ‖B‖) + ‖C‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hA hB) le_rfl

end BlockStructure

/-! ### 2. Measurable Spectral Extraction, Davis–Kahan Bound, and Estimators -/

section SpectralAndEstimators

/-- Canonical symmetrization `(A + Aᵀ) / 2` of a real matrix as a Hermitian subtype element. -/
noncomputable def symmHermitian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    {B : Matrix (Fin d) (Fin d) ℝ // B.IsHermitian} :=
  ⟨((2 : ℝ)⁻¹) • (A + Aᵀ), by
    ext i j; simp [Matrix.add_apply, Matrix.transpose_apply]; ring⟩

lemma measurable_symmHermitian {d : ℕ} :
    Measurable (symmHermitian (d := d)) := by
  have hT : Measurable
      (Matrix.transpose : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply i).comp (measurable_pi_apply j)
  have hmat : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ ((2 : ℝ)⁻¹) • (A + Aᵀ)) :=
    (measurable_id.add hT).const_smul ((2 : ℝ)⁻¹)
  exact Measurable.subtype_mk (p := Matrix.IsHermitian) hmat

lemma symmHermitian_eq_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    symmHermitian A = ⟨A, hA⟩ := by
  apply Subtype.ext
  change ((2 : ℝ)⁻¹) • (A + Aᵀ) = A
  have hsym : Aᵀ = A := hA
  rw [hsym, ← two_smul ℝ A, smul_smul]
  norm_num

/-- Largest eigenvalue `λ_max(A)` of a real matrix (via symmetrization `(A + Aᵀ) / 2` so the
function is defined and measurable on all `Matrix (Fin d) (Fin d) ℝ`, returning `0` when
`d = 0`). -/
noncomputable def maxEigenval {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if hd : 0 < d then
    (symmHermitian A).2.eigenvalues₀ ⟨0, by simpa using hd⟩
  else 0

lemma maxEigenval_eq_eigenvalues₀ {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    maxEigenval A = hA.eigenvalues₀ ⟨0, by simpa using hd⟩ := by
  rw [maxEigenval, dite_eq_left hd]
  have hsub := symmHermitian_eq_self hA
  have h1 := congrArg (fun B : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} ↦
    B.2.eigenvalues₀ ⟨0, by simpa using hd⟩) hsub
  exact h1

lemma maxEigenval_eq_zero_of_not_pos {d : ℕ} (hd : ¬ 0 < d) (A : Matrix (Fin d) (Fin d) ℝ) :
    maxEigenval A = 0 := by
  rw [maxEigenval, dite_eq_right hd]

lemma measurable_maxEigenval {d : ℕ} :
    Measurable (maxEigenval (d := d)) := by
  by_cases hd : 0 < d
  · have hfn : (maxEigenval (d := d)) = fun A ↦
        (symmHermitian A).2.eigenvalues₀ ⟨0, by simpa using hd⟩ := by
      ext A; rw [maxEigenval, dite_eq_left hd]
    rw [hfn]
    exact (measurable_pi_apply (⟨0, by simpa using hd⟩ : Fin (Fintype.card (Fin d)))).comp
      ((Matrix.measurable_eigenvalues₀ (n := Fin d) (𝕜 := ℝ)).comp measurable_symmHermitian)
  · have hfn : (maxEigenval (d := d)) = fun _ ↦ 0 := by
      ext A; rw [maxEigenval, dite_eq_right hd]
    rw [hfn]
    exact measurable_const

/-- Deterministic measurable column selector picking the first nonzero column of a matrix. -/
noncomputable def pickFirstNonzeroRealCol {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Fin d → ℝ :=
  (List.finRange d).foldr
    (fun r acc ↦ if (fun a ↦ M a r) ≠ 0 then (fun a ↦ M a r) else acc)
    0

private lemma measurable_pickFirstNonzeroRealCol {d : ℕ} :
    Measurable (pickFirstNonzeroRealCol (d := d)) := by
  suffices h : ∀ L : List (Fin d),
      Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        L.foldr (fun r acc ↦ if (fun a ↦ M a r) ≠ 0 then (fun a ↦ M a r) else acc) 0) from
    h (List.finRange d)
  intro L
  induction L with
  | nil => exact measurable_const
  | cons r L ih =>
    simp only [List.foldr_cons]
    have hcol : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ fun a ↦ M a r) :=
      measurable_pi_iff.mpr fun a ↦ (measurable_pi_apply r).comp (measurable_pi_apply a)
    have hset : MeasurableSet {M : Matrix (Fin d) (Fin d) ℝ | (fun a ↦ M a r) ≠ 0} :=
      (measurableSet_eq_fun hcol measurable_const).compl
    exact Measurable.ite hset hcol ih

private lemma pickFirstNonzeroRealCol_spec {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ≠ 0) :
    (∃ r : Fin d, pickFirstNonzeroRealCol M = fun a ↦ M a r) ∧ pickFirstNonzeroRealCol M ≠ 0 := by
  have hcol_ex : ∃ r : Fin d, (fun a ↦ M a r) ≠ 0 := by
    by_contra h
    push Not at h
    apply hM
    ext a r
    exact congrFun (h r) a
  suffices h : ∀ L : List (Fin d), (∃ r ∈ L, (fun a ↦ M a r) ≠ 0) →
      (∃ r ∈ L, L.foldr (fun r acc ↦ if (fun a ↦ M a r) ≠ 0 then (fun a ↦ M a r) else acc) 0 =
        fun a ↦ M a r) ∧
      L.foldr (fun r acc ↦ if (fun a ↦ M a r) ≠ 0 then (fun a ↦ M a r) else acc) 0 ≠ 0 by
    obtain ⟨r₀, hr₀⟩ := hcol_ex
    obtain ⟨⟨r, _, hr⟩, hne⟩ := h (List.finRange d) ⟨r₀, List.mem_finRange r₀, hr₀⟩
    exact ⟨⟨r, hr⟩, hne⟩
  intro L
  induction L with
  | nil => rintro ⟨r, hr, _⟩; cases hr
  | cons r L ih =>
    intro hex
    simp only [List.foldr_cons]
    split_ifs with hr
    · exact ⟨⟨r, List.mem_cons_self, rfl⟩, hr⟩
    · obtain ⟨r', hr', hne'⟩ := hex
      rcases List.mem_cons.mp hr' with rfl | hr'L
      · exact absurd hne' hr
      · obtain ⟨⟨r'', hr'', heq⟩, hnz⟩ := ih ⟨r', hr'L, hne'⟩
        exact ⟨⟨r'', List.mem_cons_of_mem r hr'', heq⟩, hnz⟩

/-- Orthogonal projection onto the top eigenspace of a real symmetric matrix. -/
noncomputable def topKerProjReal {d : ℕ} (hd : 0 < d)
    (B : {B : Matrix (Fin d) (Fin d) ℝ // B.IsHermitian}) : Matrix (Fin d) (Fin d) ℝ :=
  Unitary.conjStarAlgAut ℝ _ B.2.eigenvectorUnitary
    (Matrix.diagonal fun j ↦
      if B.2.eigenvalues j = B.2.eigenvalues₀ ⟨0, by simpa using hd⟩ then 1 else 0)

private lemma topKerProjReal_measurable {d : ℕ} (hd : 0 < d) :
    Measurable (topKerProjReal (d := d) hd) := by
  let idx0 : Fin (Fintype.card (Fin d)) := ⟨0, by simpa using hd⟩
  let Q : ℕ → {B : Matrix (Fin d) (Fin d) ℝ // B.IsHermitian} → Matrix (Fin d) (Fin d) ℝ :=
    fun k B ↦
      (1 + ((k + 1 : ℕ) : ℝ) • (B.1 - (B.2.eigenvalues₀ idx0) • 1) ^ 2)⁻¹
  have hinv_meas :
      Measurable (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
    have heq : (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) =
        fun A ↦ (A.det)⁻¹ • A.adjugate := by
      ext A a b; simp [Matrix.inv_def]
    rw [heq]
    exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  have hQ_meas (k : ℕ) : Measurable (Q k) := by
    have hB : Measurable (fun B : {B : Matrix (Fin d) (Fin d) ℝ // B.IsHermitian} ↦ B.1) :=
      measurable_subtype_coe
    have hμ : Measurable (fun B : {B : Matrix (Fin d) (Fin d) ℝ // B.IsHermitian} ↦
        B.2.eigenvalues₀ idx0) :=
      (measurable_pi_apply idx0).comp (Matrix.measurable_eigenvalues₀ (n := Fin d) (𝕜 := ℝ))
    have hsub : Measurable (fun B : {B : Matrix (Fin d) (Fin d) ℝ // B.IsHermitian} ↦
        B.1 - (B.2.eigenvalues₀ idx0) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      hB.sub (hμ.smul measurable_const)
    have hsq : Measurable (fun B : {B : Matrix (Fin d) (Fin d) ℝ // B.IsHermitian} ↦
        (B.1 - (B.2.eigenvalues₀ idx0) • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2) :=
      hsub.pow_const 2
    exact hinv_meas.comp (measurable_const.add
      ((continuous_const_smul ((k + 1 : ℕ) : ℝ)).measurable.comp hsq))
  refine measurable_of_tendsto_metrizable hQ_meas (tendsto_pi_nhds.mpr fun B ↦ ?_)
  set μ : ℝ := B.2.eigenvalues₀ idx0
  set U := B.2.eigenvectorUnitary
  have hQ_eq (k : ℕ) : Q k B =
      Unitary.conjStarAlgAut ℝ _ U
        (Matrix.diagonal fun j ↦
          (1 + ((k + 1 : ℕ) : ℝ) * (B.2.eigenvalues j - μ) ^ 2)⁻¹) := by
    let dg : Fin d → ℝ := fun j ↦ 1 + ((k + 1 : ℕ) : ℝ) * (B.2.eigenvalues j - μ) ^ 2
    have hdg_ne (j : Fin d) : dg j ≠ 0 := by positivity
    have hmat_eq : 1 + ((k + 1 : ℕ) : ℝ) • (B.1 - μ • 1) ^ 2 =
        Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal dg) := by
      have hB_diag : B.1 = Unitary.conjStarAlgAut ℝ _ U
          (Matrix.diagonal (RCLike.ofReal ∘ B.2.eigenvalues)) := B.2.spectral_theorem
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = Unitary.conjStarAlgAut ℝ _ U 1 :=
        (map_one _).symm
      rw [hB_diag]
      conv_lhs => rw [h1, ← map_smul, ← map_sub, ← map_pow, ← map_smul, ← map_add]
      congr 1
      have hsub_diag : Matrix.diagonal (RCLike.ofReal ∘ B.2.eigenvalues) -
          μ • (1 : Matrix (Fin d) (Fin d) ℝ) =
          Matrix.diagonal (fun j : Fin d ↦ B.2.eigenvalues j - μ) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      rw [hsub_diag, sq, Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul, dg]
        ring
      · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
    have hmul : Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal dg) *
        Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun j ↦ (dg j)⁻¹) = 1 := by
      rw [← map_mul, Matrix.diagonal_mul_diagonal]
      have hdiag1 : Matrix.diagonal (fun j ↦ dg j * (dg j)⁻¹) = 1 := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [mul_inv_cancel₀ (hdg_ne a)]
        · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      rw [hdiag1, map_one]
    dsimp only [Q]
    rw [hmat_eq]
    exact Matrix.inv_eq_right_inv hmul
  simp_rw [hQ_eq]
  have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Unitary.conjStarAlgAut ℝ _ U M) :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine hcont.continuousAt.tendsto.comp ?_
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq]
    by_cases hμ : B.2.eigenvalues a = μ
    · have hμ' : B.2.eigenvalues a = B.2.eigenvalues₀ ⟨0, by simpa using hd⟩ := hμ
      rw [ite_eq_left hμ']
      simp only [hμ, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, inv_one]
      exact tendsto_const_nhds
    · have hμ' : B.2.eigenvalues a ≠ B.2.eigenvalues₀ ⟨0, by simpa using hd⟩ := hμ
      rw [ite_eq_right hμ']
      have hpos : 0 < (B.2.eigenvalues a - μ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hμ)
      refine Filter.Tendsto.inv_tendsto_atTop ?_
      refine Filter.tendsto_atTop_add_const_left _ 1 ?_
      exact (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_add_atTop_nat 1)).atTop_mul_const hpos
  · simp [Matrix.diagonal_apply_ne _ hab]

/-- Measurably selects a unit top eigenvector `v_max(A)` of a real matrix (via symmetrization
`(A + Aᵀ) / 2`, returning `0` if `d = 0`). -/
noncomputable def maxEigenvec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  if hd : 0 < d then
    let v := pickFirstNonzeroRealCol (topKerProjReal hd (symmHermitian A))
    WithLp.toLp 2 ((‖WithLp.toLp 2 v‖)⁻¹ • v)
  else 0

lemma measurable_maxEigenvec {d : ℕ} :
    Measurable (maxEigenvec (d := d)) := by
  by_cases hd : 0 < d
  · have hfn : (maxEigenvec (d := d)) = fun A ↦
        (let v := pickFirstNonzeroRealCol (topKerProjReal hd (symmHermitian A))
         WithLp.toLp 2 ((‖WithLp.toLp 2 v‖)⁻¹ • v)) := by
      ext A; rw [maxEigenvec, dite_eq_left hd]
    rw [hfn]
    have hv : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦
        pickFirstNonzeroRealCol (topKerProjReal hd (symmHermitian A))) :=
      measurable_pickFirstNonzeroRealCol.comp
        ((topKerProjReal_measurable hd).comp measurable_symmHermitian)
    have hsc : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦
        (‖WithLp.toLp 2 (pickFirstNonzeroRealCol (topKerProjReal hd (symmHermitian A)))‖)⁻¹) :=
      (continuous_norm.measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp hv)).inv
    exact (PiLp.continuous_toLp 2 _).measurable.comp (hsc.smul hv)
  · have hfn : (maxEigenvec (d := d)) = fun _ ↦ 0 := by
      ext A; rw [maxEigenvec, dite_eq_right hd]
    rw [hfn]
    exact measurable_const

theorem maxEigenvec_spec {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    ‖maxEigenvec A‖ = 1 ∧
      A *ᵥ (maxEigenvec A).ofLp = (maxEigenval A) • (maxEigenvec A).ofLp := by
  let B : {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian} := ⟨A, hA⟩
  let idx0 : Fin (Fintype.card (Fin d)) := ⟨0, by simpa using hd⟩
  set P := topKerProjReal hd B
  set μ := B.2.eigenvalues₀ idx0
  have hP_ne : P ≠ 0 := by
    let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    have he_val : B.2.eigenvalues (e idx0) = μ := by
      simp [Matrix.IsHermitian.eigenvalues, e, μ]
    intro h0
    have hdiag0 : (Matrix.diagonal fun j : Fin d ↦
        if B.2.eigenvalues j = μ then (1 : ℝ) else 0) = 0 := by
      have h1 := congrArg (Unitary.conjStarAlgAut ℝ _ (star B.2.eigenvectorUnitary)) h0
      simp only [P, topKerProjReal, ← Unitary.conjStarAlgAut_mul_apply, Unitary.star_mul_self,
        map_one, map_zero] at h1
      exact h1
    have h1 := congrFun (congrFun hdiag0 (e idx0)) (e idx0)
    simp [he_val] at h1
  have hBP : B.1 * P = μ • P := by
    have hmul : B.1 * P = Unitary.conjStarAlgAut ℝ _ B.2.eigenvectorUnitary
        (Matrix.diagonal (RCLike.ofReal ∘ B.2.eigenvalues)) * P :=
      congrArg (· * P) B.2.spectral_theorem
    rw [hmul]
    dsimp only [P, topKerProjReal]
    rw [← map_mul, ← map_smul, Matrix.diagonal_mul_diagonal]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hμ : B.2.eigenvalues a = μ
      · simp [hμ, μ]
      · simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
          Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        have hμ' : B.2.eigenvalues a ≠ B.2.eigenvalues₀ ⟨0, by simpa using hd⟩ := hμ
        rw [ite_eq_right hμ', ite_eq_right hμ']
    · simp [Matrix.diagonal_apply_ne _ hab]
  obtain ⟨⟨r, hr⟩, hv_ne⟩ := pickFirstNonzeroRealCol_spec hP_ne
  set v := pickFirstNonzeroRealCol P
  have hv_norm_pos : 0 < ‖WithLp.toLp 2 v‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hv_ne
    ext a
    exact congrFun (congrArg WithLp.ofLp h0) a
  have hBv : A *ᵥ v = μ • v := by
    have hcol : v = P *ᵥ Pi.single r 1 := by
      ext a
      rw [hr, Matrix.mulVec_single_one, Matrix.col_apply]
    change B.1 *ᵥ v = μ • v
    rw [hcol, Matrix.mulVec_mulVec, hBP, Matrix.smul_mulVec]
  have hmax_eq : maxEigenvec A = WithLp.toLp 2 ((‖WithLp.toLp 2 v‖)⁻¹ • v) := by
    rw [maxEigenvec, dite_eq_left hd, symmHermitian_eq_self hA]
  rw [hmax_eq, maxEigenval_eq_eigenvalues₀ hd hA]
  constructor
  · rw [show WithLp.toLp 2 ((‖WithLp.toLp 2 v‖)⁻¹ • v) =
        (‖WithLp.toLp 2 v‖)⁻¹ • WithLp.toLp 2 v from rfl,
      norm_smul, norm_inv, Real.norm_of_nonneg hv_norm_pos.le,
      inv_mul_cancel₀ hv_norm_pos.ne']
  · change A *ᵥ ((‖WithLp.toLp 2 v‖)⁻¹ • v) =
      μ • ((‖WithLp.toLp 2 v‖)⁻¹ • v)
    rw [Matrix.mulVec_smul, hBv, smul_comm]

theorem norm_maxEigenvec {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    ‖maxEigenvec A‖ = 1 := (maxEigenvec_spec hd hA).1

/-- Rank-1 Davis–Kahan bound for `maxEigenvec` against `popBlockCov k δ θ`:
`signLoss (maxEigenvec A) (‖θ‖⁻¹ • θ) ≤`
`4 * ‖A - popBlockCov k δ θ‖ / (gainSecondMoment k δ * ‖θ‖ ^ 2)`
whenever `0 < d`, `θ ≠ 0`, and `0 < gainSecondMoment k δ`. -/
theorem signLoss_maxEigenvec_popBlockCov_le {d k : ℕ} (hd : 0 < d) (δ : ℝ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0) (hξ : 0 < gainSecondMoment k δ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    signLoss (maxEigenvec A) (‖θ‖⁻¹ • θ) ≤
      4 * ‖A - popBlockCov k δ θ‖ / (gainSecondMoment k δ * ‖θ‖ ^ 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hspec := maxEigenvec_spec hd hA
  have hu_norm : ∑ i : Fin d, ‖(maxEigenvec A).ofLp i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hspec.1, one_pow]
  let v : Fin d → ℝ := (‖θ‖⁻¹ • θ).ofLp
  have hv_norm : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg θ),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hθ), one_pow]
  have hgap : 0 < gainSecondMoment k δ * ‖θ‖ ^ 2 :=
    mul_pos hξ (sq_pos_of_pos (norm_pos_iff.mpr hθ))
  have hpop : popBlockCov k δ θ =
      Matrix.spikedCovariance ((k : ℝ)⁻¹) (gainSecondMoment k δ * ‖θ‖ ^ 2) v := by
    rw [popBlockCov_def, ite_eq_right hθ]
  have hu_eig : A *ᵥ (maxEigenvec A).ofLp =
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • (maxEigenvec A).ofLp := by
    rw [← maxEigenval_eq_eigenvalues₀ hd hA]
    exact hspec.2
  have hdk := Matrix.min_norm_sub_le_of_top_eigenvector ((k : ℝ)⁻¹) hgap hv_norm hA hu_norm hu_eig
  rw [← hpop] at hdk
  have hloss : signLoss (maxEigenvec A) (‖θ‖⁻¹ • θ) =
      min ‖WithLp.toLp 2 ((maxEigenvec A).ofLp - v)‖
        ‖WithLp.toLp 2 (-(maxEigenvec A).ofLp - v)‖ := by
    rw [signLoss_def]
    have h1 : maxEigenvec A - ‖θ‖⁻¹ • θ = WithLp.toLp 2 ((maxEigenvec A).ofLp - v) := by
      ext i; simp [v]
    have h2 : ‖maxEigenvec A + ‖θ‖⁻¹ • θ‖ =
        ‖WithLp.toLp 2 (-(maxEigenvec A).ofLp - v)‖ := by
      rw [← norm_neg]
      congr 1
      ext i
      simp only [PiLp.neg_apply, PiLp.add_apply, v, Pi.sub_apply, Pi.neg_apply]
      ring
    rw [h1, h2]
  rw [hloss]
  refine hdk.trans ?_
  have h4 : 2 * Real.sqrt 2 ≤ 4 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (4 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
  gcongr

/-- General block-PCA estimator `\hatθ_cov(X; k)` of Eq. `(8)`:
`√((λ_max(Σ̂_{n, k}(X)) - k⁻¹)_+ / ξ_k) • v_max(Σ̂_{n, k}(X))`. -/
noncomputable def pcaEstimator {d : ℕ} (k ℓ : ℕ) (δ : ℝ)
    (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let S := empBlockCov k ℓ X
  Real.sqrt (max (maxEigenval S - (k : ℝ)⁻¹) 0 / gainSecondMoment k δ) • maxEigenvec S

lemma pcaEstimator_def {d : ℕ} (k ℓ : ℕ) (δ : ℝ)
    (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    pcaEstimator k ℓ δ X =
      Real.sqrt (max (maxEigenval (empBlockCov k ℓ X) - (k : ℝ)⁻¹) 0 / gainSecondMoment k δ) •
        maxEigenvec (empBlockCov k ℓ X) := rfl

@[fun_prop] lemma measurable_pcaEstimator {d k ℓ : ℕ} (δ : ℝ) :
    Measurable (pcaEstimator (d := d) k ℓ δ) := by
  unfold pcaEstimator
  have h1 : Measurable (fun X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (max (maxEigenval (empBlockCov k ℓ X) - (k : ℝ)⁻¹) 0 / gainSecondMoment k δ)) :=
    Real.continuous_sqrt.measurable.comp
      ((((measurable_maxEigenval.comp measurable_empBlockCov).sub measurable_const).max
        measurable_const).div_const _)
  exact h1.smul (measurable_maxEigenvec.comp measurable_empBlockCov)

/-- Plug-in correlation estimator
`\hatρ_corr(X; θ_♯) = ‖θ_♯‖⁻² * (2 / n) ∑_{i=1}^{n/2} ⟪X_{2i}, X_{2i-1}⟫` (for `n = 2 * m`). -/
noncomputable def corrEstimator {d : ℕ} (m : ℕ) (θsharp : EuclideanSpace ℝ (Fin d))
    (X : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖θsharp‖ ^ 2)⁻¹ * ((1 / (m : ℝ)) *
    ∑ i : Fin m, ⟪X ⟨2 * i.val + 1, by omega⟩, X ⟨2 * i.val, by omega⟩⟫_ℝ)

lemma corrEstimator_def {d : ℕ} (m : ℕ) (θsharp : EuclideanSpace ℝ (Fin d))
    (X : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    corrEstimator m θsharp X =
      (‖θsharp‖ ^ 2)⁻¹ * ((1 / (m : ℝ)) *
        ∑ i : Fin m, ⟪X ⟨2 * i.val + 1, by omega⟩, X ⟨2 * i.val, by omega⟩⟫_ℝ) := rfl

@[fun_prop] lemma measurable_corrEstimator {d m : ℕ} (θsharp : EuclideanSpace ℝ (Fin d)) :
    Measurable (corrEstimator m θsharp) := by
  unfold corrEstimator
  refine Measurable.const_mul (Measurable.const_mul ?_ _) _
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    continuous_inner.measurable.comp
      ((measurable_pi_apply (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m))).prodMk
        (measurable_pi_apply (⟨2 * i.val, by omega⟩ : Fin (2 * m))))

/-- Plug-in flip probability estimator `\hatδ_corr(X; θ_♯) = (1 - \hatρ_corr(X; θ_♯)) / 2`. -/
noncomputable def flipEstimator {d : ℕ} (m : ℕ) (θsharp : EuclideanSpace ℝ (Fin d))
    (X : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - corrEstimator m θsharp X) / 2

lemma flipEstimator_def {d : ℕ} (m : ℕ) (θsharp : EuclideanSpace ℝ (Fin d))
    (X : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    flipEstimator m θsharp X = (1 - corrEstimator m θsharp X) / 2 := rfl

@[fun_prop] lemma measurable_flipEstimator {d m : ℕ} (θsharp : EuclideanSpace ℝ (Fin d)) :
    Measurable (flipEstimator m θsharp) :=
  (measurable_const.sub (measurable_corrEstimator θsharp)).div_const 2

/-- One-dimensional correlation estimator `\hatρ_corr(U_1^{2m}; t)` for `U_i = t * S_i + W_i`. -/
noncomputable def oneDimCorrEstimator (m : ℕ) (t : ℝ) (U : Fin (2 * m) → ℝ) : ℝ :=
  (t ^ 2)⁻¹ * ((1 / (m : ℝ)) *
    ∑ i : Fin m, U ⟨2 * i.val + 1, by omega⟩ * U ⟨2 * i.val, by omega⟩)

lemma oneDimCorrEstimator_def (m : ℕ) (t : ℝ) (U : Fin (2 * m) → ℝ) :
    oneDimCorrEstimator m t U =
      (t ^ 2)⁻¹ * ((1 / (m : ℝ)) *
        ∑ i : Fin m, U ⟨2 * i.val + 1, by omega⟩ * U ⟨2 * i.val, by omega⟩) := rfl

@[fun_prop] lemma measurable_oneDimCorrEstimator (m : ℕ) (t : ℝ) :
    Measurable (oneDimCorrEstimator m t) := by
  unfold oneDimCorrEstimator
  refine Measurable.const_mul (Measurable.const_mul ?_ _) _
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_pi_apply (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m))).mul
      (measurable_pi_apply (⟨2 * i.val, by omega⟩ : Fin (2 * m)))

/-- One-dimensional flip estimator `\hatδ_corr(U_1^{2m}; t) = (1 - \hatρ_corr(U_1^{2m}; t)) / 2`. -/
noncomputable def oneDimFlipEstimator (m : ℕ) (t : ℝ) (U : Fin (2 * m) → ℝ) : ℝ :=
  (1 - oneDimCorrEstimator m t U) / 2

lemma oneDimFlipEstimator_def (m : ℕ) (t : ℝ) (U : Fin (2 * m) → ℝ) :
    oneDimFlipEstimator m t U = (1 - oneDimCorrEstimator m t U) / 2 := rfl

@[fun_prop] lemma measurable_oneDimFlipEstimator (m : ℕ) (t : ℝ) :
    Measurable (oneDimFlipEstimator m t) :=
  (measurable_const.sub (measurable_oneDimCorrEstimator m t)).div_const 2

end SpectralAndEstimators

/-! ### 3. Lemma 6: Analysis of the Random Block Gain -/

section Lemma6

private lemma blockSignGain_one_eq {k : ℕ} (s : Fin (k + 1) → Bool) :
    blockSignGain k 1 (s ∘ (Fin.castOrderIso (by ring)).toEquiv) ⟨0, zero_lt_one⟩ =
      ((k : ℝ)⁻¹) * ∑ j : Fin k, signVal (s j.succ) := by
  simp only [blockSignGain_def, Function.comp_apply, blockIndex]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  exact Fin.ext (by simp)

lemma abs_blockSignGain_le_one {k ℓ : ℕ} (s : Fin (k * ℓ + 1) → Bool) (i : Fin ℓ) :
    |blockSignGain k ℓ s i| ≤ 1 := by
  rw [blockSignGain_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
    calc
      (k : ℝ)⁻¹ * |∑ j : Fin k, signVal (s (blockIndex i j).succ)|
        ≤ (k : ℝ)⁻¹ * ∑ j : Fin k, |signVal (s (blockIndex i j).succ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg k))
      _ = (k : ℝ)⁻¹ * (k : ℝ) := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')

/-- Lemma 6 (`\ref{lem:analysis of the random gain}`), lower bound: `0 ≤ S̄_i^2`. -/
lemma blockSignGain_sq_nonneg {k ℓ : ℕ} (s : Fin (k * ℓ + 1) → Bool) (i : Fin ℓ) :
    0 ≤ (blockSignGain k ℓ s i) ^ 2 := sq_nonneg _

/-- Lemma 6 (`\ref{lem:analysis of the random gain}`), upper bound: `S̄_i^2 ≤ 1` pointwise. -/
lemma blockSignGain_sq_le_one {k ℓ : ℕ} (s : Fin (k * ℓ + 1) → Bool) (i : Fin ℓ) :
    (blockSignGain k ℓ s i) ^ 2 ≤ 1 := by
  have h1 : |blockSignGain k ℓ s i| ^ 2 ≤ (1 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_blockSignGain_le_one s i) 2
  rw [sq_abs, one_pow] at h1
  exact h1

lemma gainSecondMoment_le_one (k : ℕ) (δ : ℝ) :
    gainSecondMoment k δ ≤ 1 := by
  rw [gainSecondMoment_def]
  have hle : ∀ s : Fin (k + 1) → Bool,
      (((k : ℝ)⁻¹) * ∑ j : Fin k, signVal (s j.succ)) ^ 2 ≤ (1 : ℝ) := by
    intro s
    rw [← blockSignGain_one_eq s]
    exact blockSignGain_sq_le_one _ _
  calc
    ∫ s : Fin (k + 1) → Bool, (((k : ℝ)⁻¹) * ∑ j : Fin k, signVal (s j.succ)) ^ 2
        ∂(markovSignMeasure k δ)
      ≤ ∫ _ : Fin (k + 1) → Bool, (1 : ℝ) ∂(markovSignMeasure k δ) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) Integrable.of_finite
          (ae_of_all _ hle)
    _ = 1 := by simp

lemma one_div_le_gainSecondMoment {k : ℕ} (hk : 0 < k) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    (k : ℝ)⁻¹ ≤ gainSecondMoment k δ := by
  have hδ1 : δ ≤ 1 := h1.trans (by norm_num)
  have hρ_nonneg : 0 ≤ markovCorr δ := markovCorr_nonneg h1
  have hexp : gainSecondMoment k δ =
      (k : ℝ)⁻¹ ^ 2 * ∑ j₁ : Fin k, ∑ j₂ : Fin k,
        markovCorr δ ^ ((max j₁.val j₂.val) - (min j₁.val j₂.val)) := by
    rw [gainSecondMoment_def]
    have hpt : ∀ s : Fin (k + 1) → Bool,
        (((k : ℝ)⁻¹) * ∑ j : Fin k, signVal (s j.succ)) ^ 2 =
          (k : ℝ)⁻¹ ^ 2 * ∑ j₁ : Fin k, ∑ j₂ : Fin k,
            signVal (s j₁.succ) * signVal (s j₂.succ) := by
      intro s
      rw [mul_pow, sq (∑ j : Fin k, signVal (s j.succ)), Finset.sum_mul_sum]
    simp_rw [hpt, integral_const_mul]
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    congr 1
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rcases le_total j₁.succ j₂.succ with h12 | h21
    · have hj : j₁.val ≤ j₂.val := Nat.le_of_succ_le_succ h12
      rw [integral_signVal_mul_markovSignMeasure h0 hδ1 h12,
        max_eq_right hj, min_eq_left hj, Fin.val_succ, Fin.val_succ]
      congr 1
      omega
    · have hj : j₂.val ≤ j₁.val := Nat.le_of_succ_le_succ h21
      have hcomm : (fun s : Fin (k + 1) → Bool ↦ signVal (s j₁.succ) * signVal (s j₂.succ)) =
          (fun s : Fin (k + 1) → Bool ↦ signVal (s j₂.succ) * signVal (s j₁.succ)) := by
        ext s; exact mul_comm _ _
      rw [hcomm, integral_signVal_mul_markovSignMeasure h0 hδ1 h21,
        max_eq_left hj, min_eq_right hj, Fin.val_succ, Fin.val_succ]
      congr 1
      omega
  rw [hexp]
  have hdiag : (k : ℝ) ≤ ∑ j₁ : Fin k, ∑ j₂ : Fin k,
      markovCorr δ ^ ((max j₁.val j₂.val) - (min j₁.val j₂.val)) := by
    calc
      (k : ℝ) = ∑ j₁ : Fin k, (1 : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ j₁ : Fin k, ∑ j₂ : Fin k,
            markovCorr δ ^ ((max j₁.val j₂.val) - (min j₁.val j₂.val)) := by
          refine Finset.sum_le_sum fun j₁ _ ↦ ?_
          have hsingle := Finset.single_le_sum (f := fun j₂ : Fin k ↦
              markovCorr δ ^ ((max j₁.val j₂.val) - (min j₁.val j₂.val)))
            (fun j₂ _ ↦ pow_nonneg hρ_nonneg _) (Finset.mem_univ j₁)
          simpa using hsingle
  calc
    (k : ℝ)⁻¹ = (k : ℝ)⁻¹ ^ 2 * (k : ℝ) := by
        rw [sq, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), mul_one]
    _ ≤ (k : ℝ)⁻¹ ^ 2 * ∑ j₁ : Fin k, ∑ j₂ : Fin k,
          markovCorr δ ^ ((max j₁.val j₂.val) - (min j₁.val j₂.val)) :=
        mul_le_mul_of_nonneg_left hdiag (sq_nonneg _)

/-- Lemma 6 (`\ref{lem:analysis of the random gain}`), variance self-bounding inequality:
`Var[(S̄_i)^2] ≤ E[1 - (S̄_i)^2]`. -/
theorem variance_blockSignGain_sq_le {k ℓ : ℕ} (δ : ℝ) (i : Fin ℓ) :
    variance (fun s : Fin (k * ℓ + 1) → Bool ↦ (blockSignGain k ℓ s i) ^ 2)
        (markovSignMeasure (k * ℓ) δ) ≤
      ∫ s : Fin (k * ℓ + 1) → Bool, (1 - (blockSignGain k ℓ s i) ^ 2)
        ∂(markovSignMeasure (k * ℓ) δ) := by
  let X : (Fin (k * ℓ + 1) → Bool) → ℝ := fun s ↦ 1 - (blockSignGain k ℓ s i) ^ 2
  have hvar_eq : variance (fun s ↦ (blockSignGain k ℓ s i) ^ 2) (markovSignMeasure (k * ℓ) δ) =
      variance X (markovSignMeasure (k * ℓ) δ) := by
    have h1 : (fun s : Fin (k * ℓ + 1) → Bool ↦ (blockSignGain k ℓ s i) ^ 2) =
        fun s ↦ (1 : ℝ) - X s := by ext s; simp [X]
    rw [h1, variance_const_sub (.of_discrete)]
  have hX_nonneg : ∀ s, 0 ≤ X s := fun s ↦ sub_nonneg.mpr (blockSignGain_sq_le_one s i)
  have hX_le_one : ∀ s, X s ≤ 1 := fun s ↦ sub_le_self 1 (blockSignGain_sq_nonneg s i)
  have hX_sq_le : ∀ s, X s ^ 2 ≤ X s := fun s ↦ by
    nlinarith [hX_nonneg s, hX_le_one s]
  rw [hvar_eq, variance_eq_sub (MemLp.of_discrete (μ := markovSignMeasure (k * ℓ) δ))]
  calc
    ∫ s, X s ^ 2 ∂(markovSignMeasure (k * ℓ) δ) -
        (∫ s, X s ∂(markovSignMeasure (k * ℓ) δ)) ^ 2
      ≤ ∫ s, X s ^ 2 ∂(markovSignMeasure (k * ℓ) δ) := sub_le_self _ (sq_nonneg _)
    _ ≤ ∫ s, X s ∂(markovSignMeasure (k * ℓ) δ) :=
        integral_mono Integrable.of_finite Integrable.of_finite hX_sq_le

/-- Lemma 6 (`\ref{lem:analysis of the random gain}`), Markov correlation upper bound:
`E[1 - (S̄_i)^2] ≤ 4 * δ * k` for `δ ∈ [0, 1]` and positive block length `k`. -/
theorem integral_one_sub_blockSignGain_sq_le {k ℓ : ℕ} (hk : 0 < k) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hℓ : 0 < ℓ) (i : Fin ℓ) :
    ∫ s : Fin (k * ℓ + 1) → Bool, (1 - (blockSignGain k ℓ s i) ^ 2)
        ∂(markovSignMeasure (k * ℓ) δ) ≤
      4 * δ * k := by
  have h2δ0 : 0 ≤ 2 * δ := by linarith
  have h1_sub : 1 - gainSecondMoment k δ ≤ 4 * δ * k := by
    let Y : (Fin (k + 1) → Bool) → ℝ := fun r ↦ ((k : ℝ)⁻¹) * ∑ j : Fin k, signVal (r j.succ)
    have hY_abs : ∀ r, |Y r| ≤ 1 := fun r ↦ by
      have h := abs_blockSignGain_le_one (k := k) (ℓ := 1)
        (r ∘ (Fin.castOrderIso (by ring)).toEquiv) ⟨0, zero_lt_one⟩
      rwa [blockSignGain_one_eq] at h
    have hgain_eq : 1 - gainSecondMoment k δ =
        ∫ r, (1 - Y r ^ 2) ∂(markovSignMeasure k δ) := by
      rw [gainSecondMoment_def, integral_sub Integrable.of_finite Integrable.of_finite]
      simp [Y]
    have hneg_even : ∫ r in {r : Fin (k + 1) → Bool | r 0 = false}, (1 - Y r ^ 2)
        ∂(markovSignMeasure k δ) =
        ∫ r in {r : Fin (k + 1) → Bool | r 0 = true}, (1 - Y r ^ 2)
          ∂(markovSignMeasure k δ) := by
      conv_lhs => rw [← markovSignMeasure_map_neg (n := k) δ]
      have hpre : (fun r : Fin (k + 1) → Bool ↦ fun m ↦ !r m) ⁻¹'
          {r : Fin (k + 1) → Bool | r 0 = false} =
          {r : Fin (k + 1) → Bool | r 0 = true} := by ext r; simp
      rw [setIntegral_map (.of_discrete) (Measurable.aestronglyMeasurable .of_discrete)
        (Measurable.aemeasurable .of_discrete), hpre]
      refine setIntegral_congr_fun (.of_discrete) fun r _ ↦ ?_
      have hY_neg : Y (fun m ↦ !r m) = -Y r := by
        simp [Y, signVal_not, Finset.sum_neg_distrib]
      rw [hY_neg, neg_sq]
    have hsplit : ∫ r, (1 - Y r ^ 2) ∂(markovSignMeasure k δ) =
        2 * ∫ r in {r : Fin (k + 1) → Bool | r 0 = true}, (1 - Y r ^ 2)
          ∂(markovSignMeasure k δ) := by
      have huniv : {r : Fin (k + 1) → Bool | r 0 = true} ∪
          {r : Fin (k + 1) → Bool | r 0 = false} = Set.univ := by
        ext r; cases hr : r 0 <;> simp [hr]
      have hdisj : Disjoint {r : Fin (k + 1) → Bool | r 0 = true}
          {r : Fin (k + 1) → Bool | r 0 = false} := by
        rw [Set.disjoint_left]; intro r hr1 hr2; simp_all
      have hsum := setIntegral_union (f := fun r : Fin (k + 1) → Bool ↦ 1 - Y r ^ 2)
        hdisj (.of_discrete)
        (Integrable.of_finite (μ := markovSignMeasure k δ)).integrableOn
        (Integrable.of_finite (μ := markovSignMeasure k δ)).integrableOn
      rw [huniv, setIntegral_univ (μ := markovSignMeasure k δ), hneg_even] at hsum
      linarith
    have hpt_le : ∀ r : Fin (k + 1) → Bool, 1 - Y r ^ 2 ≤ 2 * (1 - Y r) := fun r ↦ by
      have h1Y : 0 ≤ 1 - Y r := sub_nonneg.mpr (abs_le.mp (hY_abs r)).2
      have h2Y : 1 + Y r ≤ 2 := by linarith [(abs_le.mp (hY_abs r)).2]
      calc
        1 - Y r ^ 2 = (1 - Y r) * (1 + Y r) := by ring
        _ ≤ (1 - Y r) * 2 := mul_le_mul_of_nonneg_left h2Y h1Y
        _ = 2 * (1 - Y r) := by ring
    have hint_le : 2 * ∫ r in {r : Fin (k + 1) → Bool | r 0 = true}, (1 - Y r ^ 2)
        ∂(markovSignMeasure k δ) ≤
        2 * ∫ r in {r : Fin (k + 1) → Bool | r 0 = true}, (2 * (1 - Y r))
          ∂(markovSignMeasure k δ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact setIntegral_mono_on Integrable.of_finite.integrableOn
        Integrable.of_finite.integrableOn (.of_discrete) fun r _ ↦ hpt_le r
    have hlin : 2 * ∫ r in {r : Fin (k + 1) → Bool | r 0 = true}, (2 * (1 - Y r))
        ∂(markovSignMeasure k δ) =
        2 - 2 * (k : ℝ)⁻¹ * ∑ j : Fin k, markovCorr δ ^ (j.val + 1) := by
      have hmass : (markovSignMeasure k δ).real {r : Fin (k + 1) → Bool | r 0 = true} = 1 / 2 :=
        markovSignMeasure_site_bool h0 h1 0 true
      rw [integral_const_mul, integral_sub Integrable.of_finite.integrableOn
        Integrable.of_finite.integrableOn, setIntegral_const, smul_eq_mul, hmass]
      have hY_sum : ∫ r in {r : Fin (k + 1) → Bool | r 0 = true}, Y r ∂(markovSignMeasure k δ) =
          (k : ℝ)⁻¹ * ∑ j : Fin k,
            ∫ r in {r : Fin (k + 1) → Bool | r 0 = true}, signVal (r j.succ)
              ∂(markovSignMeasure k δ) := by
        simp_rw [Y, integral_const_mul]
        congr 1
        exact integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite.integrableOn)
      rw [hY_sum]
      have hcond : ∀ j : Fin k,
          ∫ r in {r : Fin (k + 1) → Bool | r 0 = true}, signVal (r j.succ)
              ∂(markovSignMeasure k δ) = (1 / 2) * markovCorr δ ^ (j.val + 1) := fun j ↦ by
        have h := integral_cond_start_true_signVal h0 h1 j.succ
        simp only [Fin.val_succ] at h
        linarith
      simp_rw [hcond, ← Finset.mul_sum]
      ring
    have hbern : ∀ j : Fin k, 1 - 2 * (j.val + 1 : ℝ) * δ ≤ markovCorr δ ^ (j.val + 1) := by
      intro j
      have hpow : ∀ m : ℕ, 1 - (m : ℝ) * (2 * δ) ≤ (1 - 2 * δ) ^ m := by
        intro m
        by_cases hhalf : δ ≤ 1 / 2
        · have h12 : 0 ≤ 1 - 2 * δ := by linarith
          induction m with
          | zero => simp
          | succ r ihr =>
            have hr1 : 1 - ((r + 1 : ℕ) : ℝ) * (2 * δ) ≤
                (1 - (r : ℝ) * (2 * δ)) * (1 - 2 * δ) := by
              have hprod : 0 ≤ (r : ℝ) * (2 * δ) * (2 * δ) := by positivity
              push_cast
              linarith
            calc
              1 - ((r + 1 : ℕ) : ℝ) * (2 * δ)
                ≤ (1 - (r : ℝ) * (2 * δ)) * (1 - 2 * δ) := hr1
              _ ≤ (1 - 2 * δ) ^ r * (1 - 2 * δ) :=
                  mul_le_mul_of_nonneg_right ihr h12
              _ = (1 - 2 * δ) ^ (r + 1) := (pow_succ _ _).symm
        · push Not at hhalf
          rcases m with _ | _ | r
          · simp
          · simp
          · have h1_abs : |1 - 2 * δ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have hpow_ge : -(1 : ℝ) ≤ (1 - 2 * δ) ^ (r + 2) := by
              have habs : |(1 - 2 * δ) ^ (r + 2)| ≤ 1 := by
                rw [abs_pow]
                exact pow_le_one₀ (abs_nonneg _) h1_abs
              exact (abs_le.mp habs).1
            have hm_ge : (2 : ℝ) ≤ (r + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 r
            have h2δ_ge : 1 ≤ 2 * δ := by linarith
            nlinarith
      simpa [markovCorr_def, mul_assoc, mul_comm, mul_left_comm] using hpow (j.val + 1)
    have hsum_bern :
        2 - 2 * (k : ℝ)⁻¹ * ∑ j : Fin k, markovCorr δ ^ (j.val + 1) ≤
          2 - 2 * (k : ℝ)⁻¹ * ∑ j : Fin k, (1 - 2 * (j.val + 1 : ℝ) * δ) := by
      gcongr with j _
      exact hbern j
    have hsum_eval : 2 - 2 * (k : ℝ)⁻¹ * ∑ j : Fin k, (1 - 2 * (j.val + 1 : ℝ) * δ) =
        2 * δ * ((k : ℝ) + 1) := by
      have hsum_nat : ∑ j : Fin k, (j.val + 1 : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
        have hnat : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) := by
          intro m
          induction m with
          | zero => simp
          | succ r ihr =>
            rw [Finset.sum_range_succ, mul_add, ihr]
            ring
        have hcast : (2 : ℝ) * ∑ j : Fin k, ((j.val : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) := by
          have hfin : ∑ j : Fin k, (j.val + 1) = ∑ j ∈ Finset.range k, (j + 1) := by
            rw [← Fin.sum_univ_eq_sum_range (fun j ↦ j + 1)]
          exact_mod_cast (by rw [hfin]; exact hnat k)
        linarith
      have hsub_sum : ∑ j : Fin k, (1 - 2 * (j.val + 1 : ℝ) * δ) =
          (k : ℝ) - 2 * δ * ∑ j : Fin k, (j.val + 1 : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_one, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [hsub_sum, hsum_nat]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      field_simp [hk_ne]
      ring
    have hle_4dk : 2 * δ * ((k : ℝ) + 1) ≤ 4 * δ * k := by
      have hk1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      nlinarith
    rw [hgain_eq, hsplit]
    exact hint_le.trans (hlin.le.trans (hsum_bern.trans (hsum_eval.le.trans hle_4dk)))
  have heq : ∫ s : Fin (k * ℓ + 1) → Bool, (1 - (blockSignGain k ℓ s i) ^ 2)
      ∂(markovSignMeasure (k * ℓ) δ) = 1 - gainSecondMoment k δ := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      gainSecondMoment_eq_blockSignGain h0 h1 hℓ i]
    simp
  rw [heq]
  exact h1_sub

/-- Corollary of Lemma 6: `1 / 2 ≤ ξ_k` whenever `0 < k`, `0 ≤ δ ≤ 1`, and `8 * δ * k ≤ 1` (in
particular for `k ≤ 1 / (8 * δ)`). -/
lemma half_le_gainSecondMoment {k : ℕ} (hk : 0 < k) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hkδ : 8 * δ * k ≤ 1) :
    1 / 2 ≤ gainSecondMoment k δ := by
  have h := integral_one_sub_blockSignGain_sq_le hk (ℓ := 1) h0 h1 zero_lt_one ⟨0, zero_lt_one⟩
  rw [integral_sub Integrable.of_finite Integrable.of_finite] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have heq : ∫ s : Fin (k * 1 + 1) → Bool, (blockSignGain k 1 s ⟨0, zero_lt_one⟩) ^ 2
      ∂(markovSignMeasure (k * 1) δ) = gainSecondMoment k δ := by
    rw [← gainSecondMoment_eq_blockSignGain h0 h1 zero_lt_one ⟨0, zero_lt_one⟩]
  rw [heq] at h
  linarith

/-- Independence across blocks of the squared block sign gains `((blockSignGain k ℓ s i) ^ 2)`
for `i : Fin ℓ`. This is the exact Markov-chain symmetry used when applying Bernstein's inequality
in Lemma 7 (`\ref{lem:concentration of empirical terms}`). -/
theorem iIndepFun_blockSignGain_sq {k ℓ : ℕ} (δ : ℝ) :
    iIndepFun (fun i : Fin ℓ ↦ fun s : Fin (k * ℓ + 1) → Bool ↦
      (blockSignGain k ℓ s i) ^ 2)
      (markovSignMeasure (k * ℓ) δ) := by
  classical
  rw [markovSignMeasure_def]
  have hcomp : iIndepFun (fun i : Fin ℓ ↦ fun sf : Bool × (Fin (k * ℓ) → Bool) ↦
      (blockSignGain k ℓ (markovPathFromInnovations sf) i) ^ 2)
      (markovInnovationMeasure (k * ℓ) δ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have heq : (fun i : Fin ℓ ↦ fun sf : Bool × (Fin (0 * ℓ) → Bool) ↦
          (blockSignGain 0 ℓ (markovPathFromInnovations sf) i) ^ 2) =
          fun _ _ ↦ 0 := by
        ext i sf; simp [blockSignGain_def]
      rw [heq]
      refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S s _ ↦ ?_
      have hconst (i : Fin ℓ) : ((fun _ : Bool × (Fin (0 * ℓ) → Bool) ↦ (0 : ℝ)) ⁻¹' s i) =
          if (0 : ℝ) ∈ s i then (Set.univ : Set (Bool × (Fin (0 * ℓ) → Bool))) else ∅ := by
        ext sf; split_ifs with h <;> simp [h]
      simp_rw [hconst]
      by_cases h0 : ∀ i ∈ S, (0 : ℝ) ∈ s i
      · have hinter : (⋂ i ∈ S,
            if (0 : ℝ) ∈ s i then (Set.univ : Set (Bool × (Fin (0 * ℓ) → Bool))) else ∅) =
            Set.univ := by
          ext sf
          simp only [Set.mem_iInter]
          exact ⟨fun _ ↦ trivial, fun _ i hi ↦ by simp [h0 i hi]⟩
        rw [hinter, measure_univ, Finset.prod_eq_one]
        intro i hi; simp [h0 i hi]
      · push Not at h0
        obtain ⟨i₀, hi₀S, hi₀⟩ := h0
        have hinter : (⋂ i ∈ S,
            if (0 : ℝ) ∈ s i then (Set.univ : Set (Bool × (Fin (0 * ℓ) → Bool))) else ∅) =
            ∅ := by
          ext sf
          simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
          intro h; have := h i₀ hi₀S; simp [hi₀] at this
        rw [hinter, measure_empty]
        exact (Finset.prod_eq_zero hi₀S (by simp [hi₀])).symm
    let bflip (i : Fin ℓ) (r : Fin (k - 1)) : Fin (k * ℓ) :=
      ⟨i.val * k + 1 + r.val, by
        have hi := i.isLt
        have hr := r.isLt
        have hk1 : 1 + r.val < k := by omega
        nlinarith⟩
    let evalBlock (i : Fin ℓ) (f : Fin (k * ℓ) → Bool) (r : Fin (k - 1)) : Bool :=
      f (bflip i r)
    let blockFn (g : Fin (k - 1) → Bool) : ℝ :=
      (((k : ℝ)⁻¹) * (1 + ∑ r : Fin (k - 1),
        ∏ m : Fin (r.val + 1), (-signVal (g ⟨m.val, by omega⟩)))) ^ 2
    have hpt : ∀ i : Fin ℓ, ∀ sf : Bool × (Fin (k * ℓ) → Bool),
        (blockSignGain k ℓ (markovPathFromInnovations sf) i) ^ 2 =
          blockFn (evalBlock i sf.2) := by
      intro i sf
      let a := i.val * k + 1
      have ha : a ≤ k * ℓ := by
        have hi := i.isLt
        have hk1 : 1 ≤ k := hk
        change i.val * k + 1 ≤ k * ℓ
        nlinarith
      have hstart : (signVal (markovPathFromInnovations sf ⟨a, Nat.lt_succ_of_le ha⟩)) ^ 2 = 1 :=
        signVal_sq _
      have h0_factor : signVal (markovPathFromInnovations sf (blockIndex i ⟨0, hk⟩).succ) =
          signVal (markovPathFromInnovations sf ⟨a, Nat.lt_succ_of_le ha⟩) := rfl
      have hsucc_factor : ∀ r : Fin (k - 1),
          signVal (markovPathFromInnovations sf
              (blockIndex i ⟨r.val + 1, by have := r.isLt; omega⟩).succ) =
            signVal (markovPathFromInnovations sf ⟨a, Nat.lt_succ_of_le ha⟩) *
              ∏ m : Fin (r.val + 1), (-signVal (evalBlock i sf.2 ⟨m.val, by omega⟩)) := by
        intro r
        have hrb : r.val + 1 < k := by have := r.isLt; omega
        rw [markovInnovations_fold_sign sf (blockIndex i ⟨r.val + 1, hrb⟩).succ,
          markovInnovations_fold_sign sf ⟨a, Nat.lt_succ_of_le ha⟩]
        have hj_val : (blockIndex i ⟨r.val + 1, hrb⟩).succ.val = a + (r.val + 1) := by
          change (i.val * k + (r.val + 1)) + 1 = (i.val * k + 1) + (r.val + 1)
          ring
        let e : Fin (blockIndex i ⟨r.val + 1, hrb⟩).succ.val ≃ Fin a ⊕ Fin (r.val + 1) :=
          (Fin.castOrderIso hj_val).toEquiv.trans finSumFinEquiv.symm
        rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type, mul_assoc]
        have hL : ∏ m : Fin a, (-signVal (sf.2 ⟨(e.symm (Sum.inl m)).val,
              Nat.lt_of_lt_of_le (e.symm (Sum.inl m)).isLt (Nat.lt_succ_iff.mp (by omega))⟩)) =
            ∏ m : Fin a, (-signVal (sf.2 ⟨m.val, by omega⟩)) := by
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          have hm_idx : (e.symm (Sum.inl m)).val = m.val := by simp [e]
          simp [hm_idx]
        have hR : ∏ m : Fin (r.val + 1), (-signVal (sf.2 ⟨(e.symm (Sum.inr m)).val,
              Nat.lt_of_lt_of_le (e.symm (Sum.inr m)).isLt (Nat.lt_succ_iff.mp (by omega))⟩)) =
            ∏ m : Fin (r.val + 1), (-signVal (evalBlock i sf.2 ⟨m.val, by omega⟩)) := by
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          have hm_idx : (e.symm (Sum.inr m)).val = (bflip i ⟨m.val, by omega⟩).val := by
            simp [e, bflip, a]
          simp [evalBlock, hm_idx]
        rw [hL, hR]
      have hsum_split :
          (∑ j : Fin k, signVal (markovPathFromInnovations sf (blockIndex i j).succ)) =
          signVal (markovPathFromInnovations sf ⟨a, Nat.lt_succ_of_le ha⟩) *
            (1 + ∑ r : Fin (k - 1),
              ∏ m : Fin (r.val + 1), (-signVal (evalBlock i sf.2 ⟨m.val, by omega⟩))) := by
        let e : Fin k ≃ Fin ((k - 1) + 1) := Fin.castOrderIso (Nat.sub_add_cancel hk).symm
        rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
        have hzero : e.symm 0 = ⟨0, hk⟩ := by
          ext; change ((Fin.castOrderIso (Nat.sub_add_cancel hk).symm).symm 0).val = 0; simp
        have hsucc : ∀ r : Fin (k - 1),
            e.symm r.succ = ⟨r.val + 1, by have := r.isLt; omega⟩ := fun r ↦ by
          ext; change ((Fin.castOrderIso (Nat.sub_add_cancel hk).symm).symm r.succ).val = r.val + 1
          simp [Fin.val_succ]
        rw [hzero, h0_factor]
        simp_rw [hsucc, hsucc_factor]
        rw [← Finset.mul_sum]
        ring
      simp only [blockSignGain_def, blockFn]
      rw [hsum_split, show ((k : ℝ)⁻¹ * (signVal _ * _)) =
          signVal (markovPathFromInnovations sf ⟨a, Nat.lt_succ_of_le ha⟩) *
            ((k : ℝ)⁻¹ * (1 + ∑ r : Fin (k - 1),
              ∏ m : Fin (r.val + 1), (-signVal (evalBlock i sf.2 ⟨m.val, by omega⟩)))) by ring,
        mul_pow, hstart, one_mul]
    have heq : (fun i : Fin ℓ ↦ fun sf : Bool × (Fin (k * ℓ) → Bool) ↦
        (blockSignGain k ℓ (markovPathFromInnovations sf) i) ^ 2) =
        fun i sf ↦ blockFn (evalBlock i sf.2) := by
      ext i sf; exact hpt i sf
    rw [heq]
    have hinj : Function.Injective (fun p : Fin ℓ × Fin (k - 1) ↦ bflip p.1 p.2) := by
      rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
      have hv : i₁.val * k + 1 + r₁.val = i₂.val * k + 1 + r₂.val := congrArg Fin.val h
      have hle1 : 1 + r₁.val < k := by have := r₁.isLt; omega
      have hle2 : 1 + r₂.val < k := by have := r₂.isLt; omega
      have hdiv : (k * i₁.val + (1 + r₁.val)) / k = (k * i₂.val + (1 + r₂.val)) / k := by
        rw [mul_comm k i₁.val, mul_comm k i₂.val,
          show i₁.val * k + (1 + r₁.val) = i₂.val * k + (1 + r₂.val) by omega]
      rw [Nat.mul_add_div hk, Nat.mul_add_div hk,
        Nat.div_eq_of_lt hle1, Nat.div_eq_of_lt hle2, add_zero, add_zero] at hdiv
      have hr : r₁.val = r₂.val := by rw [hdiv] at hv; omega
      exact Prod.ext (Fin.ext hdiv) (Fin.ext hr)
    have hind_all : iIndepFun (fun p : Fin ℓ × Fin (k - 1) ↦
        fun sf : Bool × (Fin (k * ℓ) → Bool) ↦ sf.2 (bflip p.1 p.2))
        (markovInnovationMeasure (k * ℓ) δ) := by
      rw [markovInnovationMeasure_def]
      have hpi_prod : iIndepFun (fun m : Fin (k * ℓ) ↦
          fun sf : Bool × (Fin (k * ℓ) → Bool) ↦ sf.2 m)
          ((boolBernoulli (1 / 2)).prod (Measure.pi fun _ ↦ boolBernoulli δ)) := by
        rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ Measurable.aemeasurable .of_discrete)]
        have hcomp : (fun sf : Bool × (Fin (k * ℓ) → Bool) ↦ fun m : Fin (k * ℓ) ↦ sf.2 m) =
            Prod.snd := rfl
        rw [hcomp, Measure.map_snd_prod, measure_univ, one_smul]
        symm
        refine Measure.pi_eq fun U _ ↦ ?_
        rw [Measure.pi_pi]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        have hmp := measurePreserving_eval (fun _ : Fin (k * ℓ) ↦ boolBernoulli δ) m
        have hm_eq : (((boolBernoulli (1 / 2)).prod
            (Measure.pi fun _ ↦ boolBernoulli δ)).map (fun sf ↦ sf.2 m)) = boolBernoulli δ := by
          change (((boolBernoulli (1 / 2)).prod
            (Measure.pi fun _ ↦ boolBernoulli δ)).map (Function.eval m ∘ Prod.snd)) =
            boolBernoulli δ
          rw [← Measure.map_map (.of_discrete) (.of_discrete), Measure.map_snd_prod,
            measure_univ, one_smul, hmp.map_eq]
        rw [hm_eq]
      exact hpi_prod.precomp hinj
    have hind_blocks : iIndepFun (fun i : Fin ℓ ↦ fun sf : Bool × (Fin (k * ℓ) → Bool) ↦
        evalBlock i sf.2) (markovInnovationMeasure (k * ℓ) δ) := by
      refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S s hs ↦ ?_
      induction S using Finset.induction with
      | empty => simp
      | insert a S' haS' ih =>
        rw [Finset.set_biInter_insert, Finset.prod_insert haS']
        have hdisj : Disjoint
            ({p : Fin ℓ × Fin (k - 1) | p.1 = a} : Set (Fin ℓ × Fin (k - 1)))
            ({p : Fin ℓ × Fin (k - 1) | p.1 ∈ S'} : Set (Fin ℓ × Fin (k - 1))) := by
          rw [Set.disjoint_left]
          rintro ⟨i, r⟩ h1 h2
          rw [Set.mem_ofPred_eq] at h1 h2
          exact haS' (h1 ▸ h2)
        have hind_pair := hind_all.indepFun_set
          {p : Fin ℓ × Fin (k - 1) | p.1 = a}
          {p : Fin ℓ × Fin (k - 1) | p.1 ∈ S'} hdisj (fun _ ↦ .of_discrete)
        let φa : (↥{p : Fin ℓ × Fin (k - 1) | p.1 = a} → Bool) → (Fin (k - 1) → Bool) :=
          fun z r ↦ z ⟨(a, r), rfl⟩
        let ψS' : (↥{p : Fin ℓ × Fin (k - 1) | p.1 ∈ S'} → Bool) →
            (∀ i : ↥S', Fin (k - 1) → Bool) :=
          fun z i r ↦ z ⟨(i.1, r), i.2⟩
        have hind_comp := hind_pair.comp (φ := φa) (ψ := ψS') .of_discrete .of_discrete
        let Aa : Set (Bool × (Fin (k * ℓ) → Bool)) :=
          (fun sf ↦ evalBlock a sf.2) ⁻¹' s a
        let BS' : Set (Bool × (Fin (k * ℓ) → Bool)) :=
          ⋂ i ∈ S', (fun sf ↦ evalBlock i sf.2) ⁻¹' s i
        have hAa : Aa = (φa ∘ fun sf (p : ↥{p : Fin ℓ × Fin (k - 1) | p.1 = a}) ↦
            sf.2 (bflip p.1.1 p.1.2)) ⁻¹' s a := rfl
        have hBS' : BS' = (ψS' ∘ fun sf (p : ↥{p : Fin ℓ × Fin (k - 1) | p.1 ∈ S'}) ↦
            sf.2 (bflip p.1.1 p.1.2)) ⁻¹'
            {y : ∀ i : ↥S', Fin (k - 1) → Bool | ∀ i : ↥S', y i ∈ s i.1} := by
          ext sf
          simp [BS', ψS', evalBlock]
        have h_eq_mul := hind_comp.measure_inter_preimage_eq_mul
          (s a) {y : ∀ i : ↥S', Fin (k - 1) → Bool | ∀ i : ↥S', y i ∈ s i.1}
          .of_discrete .of_discrete
        rw [← hAa, ← hBS'] at h_eq_mul
        have hprod_eq : (markovInnovationMeasure (k * ℓ) δ) BS' =
            ∏ x ∈ S', (markovInnovationMeasure (k * ℓ) δ) ((fun sf ↦ evalBlock x sf.2) ⁻¹' s x) :=
          ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
        change (markovInnovationMeasure (k * ℓ) δ) (Aa ∩ BS') =
          (markovInnovationMeasure (k * ℓ) δ) Aa *
            ∏ x ∈ S', (markovInnovationMeasure (k * ℓ) δ) ((fun sf ↦ evalBlock x sf.2) ⁻¹' s x)
        rw [h_eq_mul, hprod_eq]
    exact hind_blocks.comp (fun _ ↦ blockFn) (fun _ ↦ .of_discrete)
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S s hs ↦ ?_
  have hmap_biInter : ((markovInnovationMeasure (k * ℓ) δ).map markovPathFromInnovations)
      (⋂ i ∈ S, (fun s' ↦ (blockSignGain k ℓ s' i) ^ 2) ⁻¹' s i) =
      (markovInnovationMeasure (k * ℓ) δ)
        (⋂ i ∈ S, (fun sf ↦ (blockSignGain k ℓ (markovPathFromInnovations sf) i) ^ 2) ⁻¹' s i) := by
    rw [Measure.map_apply (markovPathFromInnovations_measurable _) (.of_discrete)]
    congr 1
    ext sf; simp
  have hmap_single (i : Fin ℓ) : ((markovInnovationMeasure (k * ℓ) δ).map markovPathFromInnovations)
      ((fun s' ↦ (blockSignGain k ℓ s' i) ^ 2) ⁻¹' s i) =
      (markovInnovationMeasure (k * ℓ) δ)
        ((fun sf ↦ (blockSignGain k ℓ (markovPathFromInnovations sf) i) ^ 2) ⁻¹' s i) := by
    rw [Measure.map_apply (markovPathFromInnovations_measurable _) (.of_discrete)]
    rfl
  rw [hmap_biInter]
  simp_rw [hmap_single]
  exact hcomp.measure_inter_preimage_eq_mul S (sets := s) hs

end Lemma6

end Papers.arxiv_2206_02455
