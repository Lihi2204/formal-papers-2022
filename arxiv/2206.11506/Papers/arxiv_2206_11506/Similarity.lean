module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyou Chen, Hideyuki Miyahara, Louis-S.
   Bouchard, Vwani Roychowdhury, "Quantum Approximation of Normalized Schatten Norms and
   Applications to Learning", arXiv:2206.11506, https://arxiv.org/abs/2206.11506, DOI:
   https://doi.org/10.1103/PhysRevA.106.052409. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11506.QuantumEstimation

import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Fidelity-Based Similarity Metrics, Cantelli Bounds, and Theorem 4

This module formalizes Section 5 of Chen, Miyahara, Bouchard, and Roychowdhury,
*Quantum Approximation of Normalized Schatten Norms and Applications to Learning*
(`arXiv:2206.11506`, `main.tex:563-646`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2206_11506.theorem4Radius`: the corrected concentration radius
  `min { (8 log(2 / δ̂) / m)^{1/4}, √(8 log(2 / δ̂) / m) * ‖U₁ - U₂‖_{S_2}⁻¹ }` for unitary
  differences `U₁ - U₂`.
* `Papers.arxiv_2206_11506.theorem4PaperRadius`: the paper's literal concentration radius
  with factor `2` in place of `8` (`main.tex:631, 643`).

## Main results

* `Papers.arxiv_2206_11506.cantelli_inequality` and
  `Papers.arxiv_2206_11506.cantelli_lower_prob`: the one-sided Chebyshev-Cantelli inequality.
* `Papers.arxiv_2206_11506.lemma3_unitary_pureState_similar`: Lemma 4 (`\label{lemma3}`,
  `main.tex:569-588`).
* `Papers.arxiv_2206_11506.lemma5_mixed_pureState_similar`: Lemma 5 (`main.tex:605-624`),
  with the real-radicand domain guard and a Jensen-based expectation proof avoiding the
  independence step in `main.tex:616-617`.
* `Papers.arxiv_2206_11506.theorem4_proof_concentration_counterexample`: an explicit
  3-qubit, 2-sample counterexample refuting the literal factor-`2` concentration inequality in
  the proof of Theorem 4 (`main.tex:642-644`, and hence `main.tex:637-639`).
* `Papers.arxiv_2206_11506.theorem4_concentration_repaired` and
  `Papers.arxiv_2206_11506.theorem4_similarity_certification`: Theorem 4 (`main.tex:627-646`)
  repaired with the sharp Hoeffding constant `8` arising from the valid mixed quantum operation
  `(1 / 2) • (U₁ - U₂)`.
-/

public section

namespace Papers.arxiv_2206_11506

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

/-! ### Chebyshev-Cantelli Inequality (`main.tex:585-587, 621-623`) -/

/-- **Chebyshev-Cantelli inequality**: for a square-integrable real random variable `X` on a
probability space and `t > 0`,
`ℙ(X ≤ 𝔼[X] - t) ≤ Var[X] / (Var[X] + t²)`. -/
theorem cantelli_inequality {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | X ω ≤ (∫ y, X y ∂μ) - t} ≤ variance X μ / (variance X μ + t ^ 2) := by
  set m : ℝ := ∫ y, X y ∂μ
  set v : ℝ := variance X μ
  have hv_nn : 0 ≤ v := variance_nonneg X μ
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hXm : Integrable (fun ω ↦ m - X ω) μ := (integrable_const m).sub hX1
  have hXm_int : ∫ ω, (m - X ω) ∂μ = 0 := by
    rw [integral_sub (integrable_const m) hX1, integral_const, probReal_univ, one_smul,
      sub_self]
  have hXm_sq : Integrable (fun ω ↦ (m - X ω) ^ 2) μ := by
    have hmem : MemLp (fun ω ↦ m - X ω) 2 μ := (memLp_const m).sub hX
    exact hmem.integrable_sq
  have hXm_sq_int : ∫ ω, (m - X ω) ^ 2 ∂μ = v := by
    have h := ProbabilityTheory.variance_eq_integral hX.aestronglyMeasurable.aemeasurable
    have hsq (ω : Ω) : (m - X ω) ^ 2 = (X ω - m) ^ 2 := by ring
    simp_rw [hsq]
    exact h.symm
  have hmarkov (u : ℝ) (hu : 0 < u) :
      (t + u) ^ 2 * μ.real {ω | X ω ≤ m - t} ≤ v + u ^ 2 := by
    have hsub : {ω | X ω ≤ m - t} ⊆ {ω | (t + u) ^ 2 ≤ (m - X ω + u) ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hle : t + u ≤ m - X ω + u := by linarith
      exact pow_le_pow_left₀ (by linarith) hle 2
    have hquad1 : Integrable (fun ω ↦ (m - X ω) ^ 2 + (2 * u) * (m - X ω)) μ :=
      hXm_sq.add (hXm.const_mul (2 * u))
    have hquad_int : Integrable (fun ω ↦ (m - X ω + u) ^ 2) μ := by
      have heq : (fun ω ↦ (m - X ω + u) ^ 2) =
          fun ω ↦ ((m - X ω) ^ 2 + (2 * u) * (m - X ω)) + u ^ 2 := by
        funext ω; ring
      rw [heq]
      exact hquad1.add (integrable_const (u ^ 2))
    have hquad_val : ∫ ω, (m - X ω + u) ^ 2 ∂μ = v + u ^ 2 := by
      have heq : (fun ω ↦ (m - X ω + u) ^ 2) =
          fun ω ↦ ((m - X ω) ^ 2 + (2 * u) * (m - X ω)) + u ^ 2 := by
        funext ω; ring
      rw [heq, integral_add hquad1 (integrable_const (u ^ 2)),
        integral_add hXm_sq (hXm.const_mul (2 * u)), integral_const_mul, hXm_int, mul_zero,
        add_zero, hXm_sq_int, integral_const, probReal_univ, one_smul]
    calc
      (t + u) ^ 2 * μ.real {ω | X ω ≤ m - t}
        ≤ (t + u) ^ 2 * μ.real {ω | (t + u) ^ 2 ≤ (m - X ω + u) ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)
      _ ≤ ∫ ω, (m - X ω + u) ^ 2 ∂μ :=
          MeasureTheory.mul_meas_ge_le_integral_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hquad_int ((t + u) ^ 2)
      _ = v + u ^ 2 := hquad_val
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have hp0 : μ.real {ω | X ω ≤ m - t} = 0 := by
      by_contra hne
      have hp_pos : 0 < μ.real {ω | X ω ≤ m - t} :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      let u : ℝ := t * Real.sqrt (μ.real {ω | X ω ≤ m - t}) / 2
      have hu_pos : 0 < u := by positivity
      have h1 := hmarkov u hu_pos
      rw [← hv0, zero_add] at h1
      have h2 : t ^ 2 * μ.real {ω | X ω ≤ m - t} ≤ (t + u) ^ 2 * μ.real {ω | X ω ≤ m - t} := by
        refine mul_le_mul_of_nonneg_right ?_ hp_pos.le
        exact pow_le_pow_left₀ ht.le (by linarith) 2
      have hu2 : u ^ 2 = t ^ 2 * μ.real {ω | X ω ≤ m - t} / 4 := by
        dsimp [u]
        rw [div_pow, mul_pow, Real.sq_sqrt hp_pos.le]
        ring
      have h3 : t ^ 2 * μ.real {ω | X ω ≤ m - t} ≤ t ^ 2 * μ.real {ω | X ω ≤ m - t} / 4 := by
        linarith
      have h4 : 0 < t ^ 2 * μ.real {ω | X ω ≤ m - t} := mul_pos (sq_pos_of_pos ht) hp_pos
      linarith
    rw [hp0, ← hv0, zero_div]
  · have hu_pos : 0 < v / t := div_pos hv_pos ht
    have h1 := hmarkov (v / t) hu_pos
    have hden : 0 < (t + v / t) ^ 2 := sq_pos_of_pos (by linarith)
    have hle : μ.real {ω | X ω ≤ m - t} ≤ (v + (v / t) ^ 2) / (t + v / t) ^ 2 :=
      (le_div_iff₀' hden).mpr h1
    refine hle.trans_eq ?_
    have hvt : v + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [ht.ne', hvt]
    ring

/-- Lower-tail complement form of the Chebyshev-Cantelli inequality:
`1 - Var[X] / (Var[X] + t²) ≤ ℙ(𝔼[X] - t ≤ X)` for `t > 0`. -/
theorem cantelli_lower_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {t : ℝ}
    (hmeas : MeasurableSet {ω | (∫ y, X y ∂μ) - t ≤ X ω}) (ht : 0 < t) :
    1 - variance X μ / (variance X μ + t ^ 2) ≤
      μ.real {ω | (∫ y, X y ∂μ) - t ≤ X ω} := by
  have hsub : {ω | (∫ y, X y ∂μ) - t ≤ X ω}ᶜ ⊆ {ω | X ω ≤ (∫ y, X y ∂μ) - t} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    exact hω.le
  have hcompl := (measureReal_mono hsub).trans (cantelli_inequality μ hX ht)
  rw [measureReal_compl hmeas, probReal_univ] at hcompl
  linarith

/-! ### Lemma 3: Unitary Pure-State Similarity (`main.tex:569-588`) -/

/-- Monotonicity helper for Cantelli ratios: if `0 ≤ v ≤ V` and `0 < t₀ ≤ t`, then
`v / (v + t²) ≤ V / (V + t₀²)`. -/
private theorem cantelli_ratio_mono {v V t₀ t : ℝ} (hv : 0 ≤ v) (hV : v ≤ V)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    v / (v + t ^ 2) ≤ V / (V + t₀ ^ 2) := by
  have hV_nn : 0 ≤ V := hv.trans hV
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have h1 : 0 < v + t ^ 2 := by positivity
  have h2 : 0 < V + t₀ ^ 2 := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have htsq : t₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ht₀.le ht 2
  nlinarith

/-- Pointwise lower bound `1 - ‖(U₁ - U₂) ψ‖² ≤ ℱ(U₁ ψ, U₂ ψ)` for unitary `U₁, U₂` and unit
vector `ψ`. -/
private theorem unitary_fidelity_ge_one_sub_norm_sq {N : ℕ}
    (U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ) (ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    1 - ‖Matrix.toEuclideanLin
          ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) ψ‖ ^ 2 ≤
      pureStateFidelity
        (Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ)
        (Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ) := by
  have hψ : ‖(ψ : EuclideanSpace ℂ (Fin N))‖ = 1 := by simp
  have hnorm1 : ‖Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ‖ = 1 := by
    rw [MixedQuantumOp.norm_toEuclideanLin_unitary, hψ]
  have hnorm2 : ‖Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ‖ = 1 := by
    rw [MixedQuantumOp.norm_toEuclideanLin_unitary, hψ]
  have hdiff_lin :
      Matrix.toEuclideanLin ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) ψ =
        Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ -
          Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ := by
    simp [map_sub]
  have hreal : ∀ (u v : EuclideanSpace ℂ (Fin N)), ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
    intro u v
    simp only [PiLp.inner_apply, Complex.re_sum, Complex.inner, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, Complex.mul_re]
  have hre_id :
      (⟪Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ,
        Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ⟫_ℂ).re =
      1 - ‖Matrix.toEuclideanLin
        ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) ψ‖ ^ 2 / 2 := by
    have hsub := norm_sub_sq_real
      (Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ)
      (Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ)
    rw [← hdiff_lin, hnorm1, hnorm2, hreal] at hsub
    linarith
  have hsq := re_inner_sq_le_pureStateFidelity
    (Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ)
    (Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ)
  rw [hre_id] at hsq
  set d := ‖Matrix.toEuclideanLin
    ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) ψ‖ ^ 2
  have hpoly : (1 - d / 2) ^ 2 = 1 - d + (d / 2) ^ 2 := by ring
  nlinarith only [hsq, hpoly, sq_nonneg (d / 2)]

/-- First- and second-moment bounds for pure-state fidelity between two unitaries `U₁, U₂`:
`𝔼[ℱ] ≥ 1 - s²` and `Var[ℱ] ≤ 2 s²` where `s = ‖U₁ - U₂‖_{S_2} < 1`. -/
private theorem lemma3_fidelity_moments {N : ℕ} [NeZero N]
    (U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ)
    (hs_lt : normalizedSchattenNorm 2
      ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) < 1) :
    Continuous (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
      pureStateFidelity
        (Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ)
        (Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ)) ∧
    MemLp (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
      pureStateFidelity
        (Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ)
        (Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ)) 2 (uniformPureStateMeasure N) ∧
    1 - normalizedSchattenNorm 2
        ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) ^ 2 ≤
      ∫ ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
        pureStateFidelity
          (Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ)
          (Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ)
        ∂uniformPureStateMeasure N ∧
    variance (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
      pureStateFidelity
        (Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ)
        (Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ))
      (uniformPureStateMeasure N) ≤
      2 * normalizedSchattenNorm 2
        ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) ^ 2 := by
  have := isProbabilityMeasure_uniformPureStateMeasure N
  set F : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → ℝ := fun ψ ↦
    pureStateFidelity
      (Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ)
      (Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ)
  set s : ℝ := normalizedSchattenNorm 2
    ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ))
  have hs_nn : 0 ≤ s := normalizedSchattenNorm_nonneg 2 _
  have hF_cont : Continuous F :=
    continuous_pureStateFidelity
      ((Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ)).continuous_of_finiteDimensional.comp
        continuous_subtype_val)
      ((Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ)).continuous_of_finiteDimensional.comp
        continuous_subtype_val)
  have hF_mem : ∀ ψ, F ψ ∈ Set.Icc (0 : ℝ) 1 := fun ψ ↦ by
    have hψ : ‖(ψ : EuclideanSpace ℂ (Fin N))‖ = 1 := by simp
    refine ⟨pureStateFidelity_nonneg _ _, pureStateFidelity_le_one ?_ ?_⟩
    · rw [MixedQuantumOp.norm_toEuclideanLin_unitary, hψ]
    · rw [MixedQuantumOp.norm_toEuclideanLin_unitary, hψ]
  have hF_memLp : MemLp F 2 (uniformPureStateMeasure N) :=
    MemLp.of_bound hF_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ψ ↦ by
      rw [Real.norm_of_nonneg (hF_mem ψ).1]; exact (hF_mem ψ).2)
  have hF_int : Integrable F (uniformPureStateMeasure N) := hF_memLp.integrable one_le_two
  have hdiff_int : Integrable (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
      ‖Matrix.toEuclideanLin
        ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) ψ‖ ^ 2)
      (uniformPureStateMeasure N) := by
    have hcont : Continuous (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
        ‖Matrix.toEuclideanLin
          ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) ψ‖ ^ 2) :=
      (((Matrix.toEuclideanLin ((U₁ : Matrix (Fin N) (Fin N) ℂ) -
        (U₂ : Matrix (Fin N) (Fin N) ℂ))).continuous_of_finiteDimensional.comp
          continuous_subtype_val).norm).pow 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean_ge : 1 - s ^ 2 ≤ ∫ ψ, F ψ ∂uniformPureStateMeasure N := by
    have hsub_int : Integrable (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
        1 - ‖Matrix.toEuclideanLin
          ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) ψ‖ ^ 2)
        (uniformPureStateMeasure N) :=
      (integrable_const (1 : ℝ)).sub hdiff_int
    have hmono := integral_mono hsub_int hF_int (unitary_fidelity_ge_one_sub_norm_sq U₁ U₂)
    rw [integral_sub (integrable_const (1 : ℝ)) hdiff_int, integral_const, probReal_univ,
      smul_eq_mul, mul_one, integral_sq_norm_toEuclideanLin_uniformPureStateMeasure] at hmono
    exact hmono
  have hvar_le : variance F (uniformPureStateMeasure N) ≤ 2 * s ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub hF_memLp]
    have hF2_le : ∫ ψ, F ψ ^ 2 ∂uniformPureStateMeasure N ≤ 1 := by
      have h1 := integral_mono hF_memLp.integrable_sq (integrable_const (1 : ℝ)) fun ψ ↦ by
        nlinarith only [(hF_mem ψ).1, (hF_mem ψ).2]
      rwa [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    have h1s_nn : 0 ≤ 1 - s ^ 2 := by nlinarith only [hs_nn, hs_lt]
    have hmsq : (1 - s ^ 2) ^ 2 ≤ (∫ ψ, F ψ ∂uniformPureStateMeasure N) ^ 2 :=
      pow_le_pow_left₀ h1s_nn hmean_ge 2
    have hsq_eq : (∫ ψ, (F ^ 2) ψ ∂uniformPureStateMeasure N) =
        ∫ ψ, F ψ ^ 2 ∂uniformPureStateMeasure N := rfl
    rw [hsq_eq]
    have h1 : 1 - (1 - s ^ 2) ^ 2 = 2 * s ^ 2 - s ^ 4 := by ring
    nlinarith only [hF2_le, hmsq, h1, sq_nonneg (s ^ 2)]
  exact ⟨hF_cont, hF_memLp, hmean_ge, hvar_le⟩

/-- **Lemma 4** (`\label{lemma3}`, `main.tex:569-588`): if `U₁, U₂ ∈ U(N)` (`N > 0`), `0 ≤ ε`,
`0 < δ ≤ 1`, and `‖U₁ - U₂‖_{S_2} ≤ ε / (1 + √(2 (1 / δ - 1)))`, then `U₁` and `U₂` are pure-state
`(ε, δ)`-similar. -/
theorem lemma3_unitary_pureState_similar {N : ℕ} [NeZero N]
    (U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hbound : normalizedSchattenNorm 2
      ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) ≤
        ε / (1 + Real.sqrt (2 * (1 / δ - 1)))) :
    IsPureStateSimilar U₁ U₂ ε δ := by
  have := isProbabilityMeasure_uniformPureStateMeasure N
  rw [isPureStateSimilar_iff]
  let F : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → ℝ := fun ψ ↦
    pureStateFidelity
      (Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ)
      (Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ)
  by_cases hε1 : 1 ≤ ε
  · have huniv : {ψ | 1 - ε ≤ F ψ} = Set.univ := by
      ext ψ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith [pureStateFidelity_nonneg
        (Matrix.toEuclideanLin (U₁ : Matrix (Fin N) (Fin N) ℂ) ψ)
        (Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ)]
    change 1 - δ ≤ (uniformPureStateMeasure N).real {ψ | 1 - ε ≤ F ψ}
    rw [huniv, probReal_univ]
    linarith
  by_cases hε0 : ε = 0
  · subst hε0
    have hnorm0 : normalizedSchattenNorm 2
        ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ)) = 0 := by
      simp only [zero_div] at hbound
      exact le_antisymm hbound (normalizedSchattenNorm_nonneg 2 _)
    have hdiff0 : (U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ) = 0 :=
      (normalizedSchattenNorm_eq_zero_iff (NeZero.pos N) (by norm_num) _).mp hnorm0
    have hUeq : (U₁ : Matrix (Fin N) (Fin N) ℂ) = (U₂ : Matrix (Fin N) (Fin N) ℂ) :=
      sub_eq_zero.mp hdiff0
    have huniv : {ψ | 1 - (0 : ℝ) ≤ F ψ} = Set.univ := by
      ext ψ
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, sub_zero, F, hUeq]
      have hψ : ‖(ψ : EuclideanSpace ℂ (Fin N))‖ = 1 := by simp
      have hnorm : ‖Matrix.toEuclideanLin (U₂ : Matrix (Fin N) (Fin N) ℂ) ψ‖ = 1 := by
        rw [MixedQuantumOp.norm_toEuclideanLin_unitary, hψ]
      rw [pureStateFidelity_self_of_norm_eq_one hnorm]
    change 1 - δ ≤ (uniformPureStateMeasure N).real {ψ | 1 - (0 : ℝ) ≤ F ψ}
    rw [huniv, probReal_univ]
    linarith
  by_cases hδeq : δ = 1
  · subst hδeq
    rw [sub_self]
    exact measureReal_nonneg
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  have hε_lt : ε < 1 := not_le.mp hε1
  have hδ_lt : δ < 1 := lt_of_le_of_ne hδ1 hδeq
  let s : ℝ := normalizedSchattenNorm 2
    ((U₁ : Matrix (Fin N) (Fin N) ℂ) - (U₂ : Matrix (Fin N) (Fin N) ℂ))
  have hs_nn : 0 ≤ s := normalizedSchattenNorm_nonneg 2 _
  have hden_ge : 1 ≤ 1 + Real.sqrt (2 * (1 / δ - 1)) := by
    linarith [Real.sqrt_nonneg (2 * (1 / δ - 1))]
  have hs_le_eps : s ≤ ε := hbound.trans (div_le_self hε hden_ge)
  have hs_lt_one : s < 1 := lt_of_le_of_lt hs_le_eps hε_lt
  have hs_sq_le_s : s ^ 2 ≤ s := by nlinarith only [hs_nn, hs_lt_one]
  obtain ⟨hF_cont, hF_memLp, hmean_ge, hvar_le⟩ := lemma3_fidelity_moments U₁ U₂ hs_lt_one
  let t : ℝ := (∫ ψ, F ψ ∂uniformPureStateMeasure N) - (1 - ε)
  have ht₀_pos : 0 < ε - s ^ 2 := by nlinarith only [hs_nn, hs_lt_one, hs_le_eps, hε_pos]
  have ht_ge : ε - s ^ 2 ≤ t := by dsimp [t]; linarith only [hmean_ge]
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht_ge
  have hset_eq :
      {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
        (∫ y, F y ∂uniformPureStateMeasure N) - t ≤ F ψ} =
      {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 | 1 - ε ≤ F ψ} := by
    ext ψ; simp only [Set.mem_ofPred_eq, t]; constructor <;> intro h <;> linarith
  have hmeas_good : MeasurableSet
      {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
        (∫ y, F y ∂uniformPureStateMeasure N) - t ≤ F ψ} :=
    measurableSet_le measurable_const hF_cont.measurable
  have hcant := cantelli_lower_prob (uniformPureStateMeasure N) hF_memLp hmeas_good ht_pos
  rw [hset_eq] at hcant
  have hratio_mono := cantelli_ratio_mono (variance_nonneg F _) hvar_le ht₀_pos ht_ge
  have hratio_le : 2 * s ^ 2 / (2 * s ^ 2 + (ε - s ^ 2) ^ 2) ≤ δ := by
    have hden_pos : 0 < 2 * s ^ 2 + (ε - s ^ 2) ^ 2 := by positivity
    rw [div_le_iff₀ hden_pos]
    have hmul : s * (1 + Real.sqrt (2 * (1 / δ - 1))) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp hbound
    have hprod_le : s * Real.sqrt (2 * (1 / δ - 1)) ≤ ε - s ^ 2 := by
      linarith only [hmul, hs_sq_le_s]
    have hrad_nn : 0 ≤ 2 * (1 / δ - 1) := by
      have : 1 ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith only [hδ1])
      linarith only [this]
    have hsq_le : s ^ 2 * (2 * (1 / δ - 1)) ≤ (ε - s ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg hs_nn (Real.sqrt_nonneg _)) hprod_le 2
      rwa [mul_pow, Real.sq_sqrt hrad_nn] at this
    have hmul_δ := mul_le_mul_of_nonneg_left hsq_le hδ0.le
    have hcancel : δ * (s ^ 2 * (2 * (1 / δ - 1))) = 2 * s ^ 2 * (1 - δ) := by
      field_simp [hδ0.ne']
    rw [hcancel] at hmul_δ
    linarith only [hmul_δ]
  change 1 - δ ≤ (uniformPureStateMeasure N).real {ψ | 1 - ε ≤ F ψ}
  linarith only [hcant, hratio_mono, hratio_le]

/-! ### Lemma 5: Mixed Quantum Operation Pure-State Similarity (`main.tex:603-624`) -/

/-- **Lemma 5** (`main.tex:605-624`): let `Ũ₁, Ũ₂` be mixed quantum operations (`N > 0`),
`0 < ε`, `0 < δ ≤ 1`, and `τ = mixedSizeParam Ũ₁ Ũ₂`. Assuming the radicand is nonnegative
(`0 ≤ ε² - (1 / δ - 1) (τ - τ⁴)`), if
`‖Ũ₁ - Ũ₂‖_{S_2} ≤ √((ε² - (1 / δ - 1) (τ - τ⁴)) / (2 τ (ε + (1 / δ - 1) τ²)))`,
then `Ũ₁` and `Ũ₂` are mixed pure-state `(ε, δ)`-similar. -/
theorem lemma5_mixed_pureState_similar {N K₁ K₂ : ℕ} [NeZero N]
    (U₁ : MixedQuantumOp N K₁) (U₂ : MixedQuantumOp N K₂) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hrad : 0 ≤ ε ^ 2 - (1 / δ - 1) * (mixedSizeParam U₁ U₂ - mixedSizeParam U₁ U₂ ^ 4))
    (hbound : normalizedSchattenNorm 2 (U₁.toMatrix - U₂.toMatrix) ≤
      Real.sqrt ((ε ^ 2 - (1 / δ - 1) * (mixedSizeParam U₁ U₂ - mixedSizeParam U₁ U₂ ^ 4)) /
        (2 * mixedSizeParam U₁ U₂ * (ε + (1 / δ - 1) * mixedSizeParam U₁ U₂ ^ 2)))) :
    IsMixedPureStateSimilar U₁ U₂ ε δ := by
  have := isProbabilityMeasure_uniformPureStateMeasure N
  rw [isMixedPureStateSimilar_iff]
  let τ : ℝ := mixedSizeParam U₁ U₂
  let F : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → ℝ := fun ψ ↦
    pureStateFidelity (Matrix.toEuclideanLin U₁.toMatrix ψ) (Matrix.toEuclideanLin U₂.toMatrix ψ)
  have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := mixedSizeParam_mem_Icc U₁ U₂
  -- Degenerate cases: τ = 0 or δ = 1.
  by_cases hτ0 : τ = 0
  · have huniv : {ψ | τ ^ 2 - ε ≤ F ψ} = Set.univ := by
      ext ψ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hτ0]
      linarith [pureStateFidelity_nonneg (Matrix.toEuclideanLin U₁.toMatrix ψ)
        (Matrix.toEuclideanLin U₂.toMatrix ψ)]
    change 1 - δ ≤ (uniformPureStateMeasure N).real {ψ | τ ^ 2 - ε ≤ F ψ}
    rw [huniv, probReal_univ]
    linarith
  by_cases hδeq : δ = 1
  · subst hδeq
    rw [sub_self]
    exact measureReal_nonneg
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1 (Ne.symm hτ0)
  have hτ_le : τ ≤ 1 := hτ_mem.2
  have hδ_lt : δ < 1 := lt_of_le_of_ne hδ1 hδeq
  have hinv_sub_pos : 0 < 1 / δ - 1 := by
    have : 1 < 1 / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
    linarith
  let s : ℝ := normalizedSchattenNorm 2 (U₁.toMatrix - U₂.toMatrix)
  have hs_nn : 0 ≤ s := normalizedSchattenNorm_nonneg 2 _
  have hden_pos : 0 < 2 * τ * (ε + (1 / δ - 1) * τ ^ 2) := by positivity
  have hs_sq_bound :
      2 * τ * (ε + (1 / δ - 1) * τ ^ 2) * s ^ 2 ≤ ε ^ 2 - (1 / δ - 1) * (τ - τ ^ 4) := by
    have hsq := pow_le_pow_left₀ hs_nn hbound 2
    rw [Real.sq_sqrt (div_nonneg hrad hden_pos.le)] at hsq
    have hmul := (le_div_iff₀ hden_pos).mp hsq
    linarith
  have hτ_sub_nn : 0 ≤ τ - τ ^ 4 := by
    have hτ3 : τ ^ 3 ≤ 1 := by nlinarith [sq_nonneg τ]
    nlinarith
  have hτs_lt_eps : τ * s ^ 2 < ε := by
    have h1 : 2 * τ * ε * s ^ 2 ≤ 2 * τ * (ε + (1 / δ - 1) * τ ^ 2) * s ^ 2 := by
      have : 0 ≤ 2 * τ * ((1 / δ - 1) * τ ^ 2) * s ^ 2 := by positivity
      linarith
    have h2 : ε ^ 2 - (1 / δ - 1) * (τ - τ ^ 4) ≤ ε ^ 2 := by
      have : 0 ≤ (1 / δ - 1) * (τ - τ ^ 4) := mul_nonneg hinv_sub_pos.le hτ_sub_nn
      linarith
    have h3 : 2 * τ * ε * s ^ 2 ≤ ε ^ 2 := by linarith
    have h4 : 2 * τ * s ^ 2 ≤ ε := by nlinarith
    nlinarith [mul_nonneg hτ_pos.le (sq_nonneg s)]
  -- Continuity and boundedness of F.
  have hF_cont : Continuous F :=
    continuous_pureStateFidelity
      ((Matrix.toEuclideanLin U₁.toMatrix).continuous_of_finiteDimensional.comp
        continuous_subtype_val)
      ((Matrix.toEuclideanLin U₂.toMatrix).continuous_of_finiteDimensional.comp
        continuous_subtype_val)
  have hF_mem : ∀ ψ, F ψ ∈ Set.Icc (0 : ℝ) 1 := fun ψ ↦ by
    have hψ : ‖(ψ : EuclideanSpace ℂ (Fin N))‖ = 1 := by simp
    refine ⟨pureStateFidelity_nonneg _ _, pureStateFidelity_le_one ?_ ?_⟩
    · simpa [hψ] using U₁.norm_toEuclideanLin_le ψ
    · simpa [hψ] using U₂.norm_toEuclideanLin_le ψ
  have hF_memLp : MemLp F 2 (uniformPureStateMeasure N) :=
    MemLp.of_bound hF_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ψ ↦ by
      rw [Real.norm_of_nonneg (hF_mem ψ).1]; exact (hF_mem ψ).2)
  have hF_int : Integrable F (uniformPureStateMeasure N) := hF_memLp.integrable one_le_two
  -- Jensen lower bound: 𝔼[F] ≥ 𝔼[Y²] ≥ (𝔼[Y])² = (τ - s²/2)² ≥ τ² - τ s²,
  -- where Y(ψ) = Re⟨Ũ₁ ψ, Ũ₂ ψ⟩.
  let Y : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → ℝ := fun ψ ↦
    (⟪Matrix.toEuclideanLin U₁.toMatrix ψ, Matrix.toEuclideanLin U₂.toMatrix ψ⟫_ℂ).re
  have hY_cont : Continuous Y :=
    Complex.continuous_re.comp
      (((Matrix.toEuclideanLin U₁.toMatrix).continuous_of_finiteDimensional.comp
        continuous_subtype_val).inner
        ((Matrix.toEuclideanLin U₂.toMatrix).continuous_of_finiteDimensional.comp
          continuous_subtype_val))
  have hY_memLp : MemLp Y 2 (uniformPureStateMeasure N) :=
    MemLp.of_bound hY_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ψ ↦ by
      have hψ : ‖(ψ : EuclideanSpace ℂ (Fin N))‖ = 1 := by simp
      have h1 : ‖Matrix.toEuclideanLin U₁.toMatrix ψ‖ ≤ 1 := by
        simpa [hψ] using U₁.norm_toEuclideanLin_le ψ
      have h2 : ‖Matrix.toEuclideanLin U₂.toMatrix ψ‖ ≤ 1 := by
        simpa [hψ] using U₂.norm_toEuclideanLin_le ψ
      calc
        |Y ψ| ≤ ‖⟪Matrix.toEuclideanLin U₁.toMatrix ψ, Matrix.toEuclideanLin U₂.toMatrix ψ⟫_ℂ‖ :=
          Complex.abs_re_le_norm _
        _ ≤ ‖Matrix.toEuclideanLin U₁.toMatrix ψ‖ * ‖Matrix.toEuclideanLin U₂.toMatrix ψ‖ :=
          norm_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have hY_pt : ∀ ψ, Y ψ =
      (‖Matrix.toEuclideanLin U₁.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 +
        ‖Matrix.toEuclideanLin U₂.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2) / 2 -
      ‖Matrix.toEuclideanLin (U₁.toMatrix - U₂.toMatrix)
        (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 / 2 := by
    intro ψ
    have hreal : ∀ (u v : EuclideanSpace ℂ (Fin N)), ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
      intro u v
      simp only [PiLp.inner_apply, Complex.re_sum, Complex.inner, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, Complex.mul_re]
    have hdiff_lin :
        Matrix.toEuclideanLin (U₁.toMatrix - U₂.toMatrix) (ψ : EuclideanSpace ℂ (Fin N)) =
          Matrix.toEuclideanLin U₁.toMatrix ψ - Matrix.toEuclideanLin U₂.toMatrix ψ := by
      simp [map_sub]
    have hsub := norm_sub_sq_real
      (Matrix.toEuclideanLin U₁.toMatrix (ψ : EuclideanSpace ℂ (Fin N)))
      (Matrix.toEuclideanLin U₂.toMatrix (ψ : EuclideanSpace ℂ (Fin N)))
    rw [← hdiff_lin, hreal] at hsub
    dsimp [Y]
    linarith
  have hint_A : Integrable (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
      (‖Matrix.toEuclideanLin U₁.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 +
        ‖Matrix.toEuclideanLin U₂.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2) / 2)
      (uniformPureStateMeasure N) := by
    have hcont : Continuous (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
        (‖Matrix.toEuclideanLin U₁.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 +
          ‖Matrix.toEuclideanLin U₂.toMatrix (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2) / 2) :=
      (((((Matrix.toEuclideanLin U₁.toMatrix).continuous_of_finiteDimensional.comp
          continuous_subtype_val).norm).pow 2).add
        ((((Matrix.toEuclideanLin U₂.toMatrix).continuous_of_finiteDimensional.comp
          continuous_subtype_val).norm).pow 2)).div_const 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_B : Integrable (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
      ‖Matrix.toEuclideanLin (U₁.toMatrix - U₂.toMatrix) (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 / 2)
      (uniformPureStateMeasure N) := by
    have hcont : Continuous (fun ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
        ‖Matrix.toEuclideanLin (U₁.toMatrix - U₂.toMatrix)
          (ψ : EuclideanSpace ℂ (Fin N))‖ ^ 2 / 2) :=
      ((((Matrix.toEuclideanLin (U₁.toMatrix -
        U₂.toMatrix)).continuous_of_finiteDimensional.comp
          continuous_subtype_val).norm).pow 2).div_const 2
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hY_mean : ∫ ψ, Y ψ ∂uniformPureStateMeasure N = τ - s ^ 2 / 2 := by
    simp_rw [hY_pt]
    rw [integral_sub hint_A hint_B, integral_avg_sq_norm_eq_mixedSizeParam,
      integral_div, integral_sq_norm_toEuclideanLin_uniformPureStateMeasure]
  have hmean_ge : τ ^ 2 - τ * s ^ 2 ≤ ∫ ψ, F ψ ∂uniformPureStateMeasure N := by
    have hvarY := variance_nonneg Y (uniformPureStateMeasure N)
    rw [ProbabilityTheory.variance_eq_sub hY_memLp, hY_mean] at hvarY
    have hY2_le_F : ∫ ψ, Y ψ ^ 2 ∂uniformPureStateMeasure N ≤
        ∫ ψ, F ψ ∂uniformPureStateMeasure N :=
      integral_mono hY_memLp.integrable_sq hF_int fun ψ ↦
        re_inner_sq_le_pureStateFidelity _ _
    have hsq_eq : (∫ ψ, (Y ^ 2) ψ ∂uniformPureStateMeasure N) =
        ∫ ψ, Y ψ ^ 2 ∂uniformPureStateMeasure N := rfl
    rw [hsq_eq] at hvarY
    nlinarith
  -- Variance upper bound: Var[F] ≤ τ - τ⁴ + 2 τ³ s².
  have hvar_le : variance F (uniformPureStateMeasure N) ≤ τ - τ ^ 4 + 2 * τ ^ 3 * s ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub hF_memLp]
    have hF2_le_τ : ∫ ψ, F ψ ^ 2 ∂uniformPureStateMeasure N ≤ τ := by
      change ∫ ψ, F ψ ^ 2 ∂uniformPureStateMeasure N ≤ mixedSizeParam U₁ U₂
      rw [← integral_avg_sq_norm_eq_mixedSizeParam]
      refine integral_mono hF_memLp.integrable_sq hint_A fun ψ ↦ ?_
      have hψ : ‖(ψ : EuclideanSpace ℂ (Fin N))‖ = 1 := by simp
      have h1 : ‖Matrix.toEuclideanLin U₁.toMatrix ψ‖ ≤ 1 := by
        simpa [hψ] using U₁.norm_toEuclideanLin_le ψ
      have h2 : ‖Matrix.toEuclideanLin U₂.toMatrix ψ‖ ≤ 1 := by
        simpa [hψ] using U₂.norm_toEuclideanLin_le ψ
      have h1sq : ‖Matrix.toEuclideanLin U₁.toMatrix ψ‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (Matrix.toEuclideanLin U₁.toMatrix ψ)]
      have h2sq : ‖Matrix.toEuclideanLin U₂.toMatrix ψ‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (Matrix.toEuclideanLin U₂.toMatrix ψ)]
      have hF_le_prod := pureStateFidelity_le_mul_norm_sq
        (Matrix.toEuclideanLin U₁.toMatrix ψ) (Matrix.toEuclideanLin U₂.toMatrix ψ)
      have hprod_le_avg :
          ‖Matrix.toEuclideanLin U₁.toMatrix ψ‖ ^ 2 * ‖Matrix.toEuclideanLin U₂.toMatrix ψ‖ ^ 2 ≤
            (‖Matrix.toEuclideanLin U₁.toMatrix ψ‖ ^ 2 +
              ‖Matrix.toEuclideanLin U₂.toMatrix ψ‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg ‖Matrix.toEuclideanLin U₁.toMatrix ψ‖,
          sq_nonneg ‖Matrix.toEuclideanLin U₂.toMatrix ψ‖]
      have hFsq_le_F : F ψ ^ 2 ≤ F ψ := by nlinarith [(hF_mem ψ).1, (hF_mem ψ).2]
      exact hFsq_le_F.trans (hF_le_prod.trans hprod_le_avg)
    have hsq_eq : (∫ ψ, (F ^ 2) ψ ∂uniformPureStateMeasure N) =
        ∫ ψ, F ψ ^ 2 ∂uniformPureStateMeasure N := rfl
    rw [hsq_eq]
    by_cases hsign : 0 ≤ τ ^ 2 - τ * s ^ 2
    · have hmsq : (τ ^ 2 - τ * s ^ 2) ^ 2 ≤ (∫ ψ, F ψ ∂uniformPureStateMeasure N) ^ 2 :=
        pow_le_pow_left₀ hsign hmean_ge 2
      nlinarith only [hF2_le_τ, hmsq, sq_nonneg (τ * s ^ 2)]
    · have hneg : τ ^ 2 - τ * s ^ 2 < 0 := not_le.mp hsign
      have h1 : τ ^ 4 - 2 * τ ^ 3 * s ^ 2 ≤ 0 := by
        have hmul : τ ^ 2 * (τ ^ 2 - τ * s ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg τ) hneg.le
        have h2 : 0 ≤ τ ^ 3 * s ^ 2 := mul_nonneg (pow_nonneg hτ_pos.le 3) (sq_nonneg s)
        linarith
      nlinarith only [hF2_le_τ, h1, sq_nonneg (∫ ψ, F ψ ∂uniformPureStateMeasure N)]
  -- Apply Cantelli with t = 𝔼[F] - (τ² - ε) ≥ ε - τ s² > 0.
  let t : ℝ := (∫ ψ, F ψ ∂uniformPureStateMeasure N) - (τ ^ 2 - ε)
  have ht₀_pos : 0 < ε - τ * s ^ 2 := by linarith
  have ht_ge : ε - τ * s ^ 2 ≤ t := by dsimp [t]; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht_ge
  have hset_eq :
      {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
        (∫ y, F y ∂uniformPureStateMeasure N) - t ≤ F ψ} =
      {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 | τ ^ 2 - ε ≤ F ψ} := by
    ext ψ; simp only [Set.mem_ofPred_eq, t]; constructor <;> intro h <;> linarith
  have hmeas_good : MeasurableSet
      {ψ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
        (∫ y, F y ∂uniformPureStateMeasure N) - t ≤ F ψ} :=
    measurableSet_le measurable_const hF_cont.measurable
  have hcant := cantelli_lower_prob (uniformPureStateMeasure N) hF_memLp hmeas_good ht_pos
  rw [hset_eq] at hcant
  let V : ℝ := τ - τ ^ 4 + 2 * τ ^ 3 * s ^ 2
  have hV_nn : 0 ≤ V := by dsimp [V]; positivity
  have hratio_mono := cantelli_ratio_mono (variance_nonneg F _) hvar_le ht₀_pos ht_ge
  have hratio_le : V / (V + (ε - τ * s ^ 2) ^ 2) ≤ δ := by
    have hden : 0 < V + (ε - τ * s ^ 2) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have hkey : (1 / δ - 1) * V ≤ (ε - τ * s ^ 2) ^ 2 := by
      dsimp [V]
      nlinarith only [hs_sq_bound, sq_nonneg (τ * s ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hkey hδ0.le
    have hcancel : δ * ((1 / δ - 1) * V) = (1 - δ) * V := by
      field_simp [hδ0.ne']
    rw [hcancel] at hmul
    linarith
  change 1 - δ ≤ (uniformPureStateMeasure N).real {ψ | τ ^ 2 - ε ≤ F ψ}
  linarith

/-! ### Theorem 4: Counterexample to Factor-2 Concentration & Sharp Repair (`main.tex:627-646`) -/

/-- The paper's literal concentration radius with factor `2` inside the radicals
(`main.tex:631, 643`). -/
noncomputable def theorem4PaperRadius (m : ℕ) (δhat s : ℝ) : ℝ :=
  min ((2 * Real.log (2 / δhat) / (m : ℝ)) ^ (1 / 4 : ℝ))
    (Real.sqrt (2 * Real.log (2 / δhat) / (m : ℝ)) * s⁻¹)

/-- The repaired sharp concentration radius with factor `8` inside the radicals, arising from
applying Theorem 3 to the valid mixed quantum operation `(1 / 2) • (U₁ - U₂)` (which has
per-sample range `[0, 1]`, equivalently `[0, 4]` for `U₁ - U₂`). -/
noncomputable def theorem4Radius (m : ℕ) (δhat s : ℝ) : ℝ :=
  if s = 0 then (8 * Real.log (2 / δhat) / (m : ℝ)) ^ (1 / 4 : ℝ)
  else min ((8 * Real.log (2 / δhat) / (m : ℝ)) ^ (1 / 4 : ℝ))
    (Real.sqrt (8 * Real.log (2 / δhat) / (m : ℝ)) * s⁻¹)

/-- `theorem4Radius` is always bounded above by its fourth-root branch. -/
theorem theorem4Radius_le_fourth_root (m : ℕ) (δhat s : ℝ) :
    theorem4Radius m δhat s ≤ (8 * Real.log (2 / δhat) / (m : ℝ)) ^ (1 / 4 : ℝ) := by
  unfold theorem4Radius
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Elementary product lower bound `1 - ∑ᵢ aᵢ ≤ ∏ᵢ (1 - aᵢ)` for `aᵢ ∈ [0, 1]`. -/
private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hax1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hih := ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    calc
      1 - (a x + ∑ i ∈ s, a i)
        ≤ (1 - a x) * (1 - ∑ i ∈ s, a i) := by nlinarith
      _ ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
          mul_le_mul_of_nonneg_left hih (by linarith)

/-- **Counterexample to the concentration inequality in the proof of Theorem 4**
(`main.tex:642-644`, and hence `main.tex:637-639`):
on `n = 3` qubits (`N = 8`), with `U₁ = I₈`, `U₂ = diag(1, -1, -1, -1, -1, -1, -1, -1)`,
`m = 2`, and `δ̂ = 2 exp(-9) ∈ (0, 1)`, the literal factor-`2` bound fails:
`ℙ(‖U₁ - U₂‖_{S_2} ≤ \widehat{‖U₁ - U₂‖_{S_2}} + theorem4PaperRadius 2 δ̂ ‖U₁ - U₂‖_{S_2})`
`< 1 - δ̂`. -/
theorem theorem4_proof_concentration_counterexample :
    ∃ (n m : ℕ) (U₁ U₂ : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (δhat : ℝ),
      0 < m ∧ 0 < δhat ∧ δhat < 1 ∧
      (iidUniformPiMeasure m).real
        {θ | normalizedSchattenNorm 2
            ((U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
              (U₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) ≤
          schattenTwoEstimator
            ((U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
              (U₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) θ +
            theorem4PaperRadius m δhat
              (normalizedSchattenNorm 2
                ((U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
                  (U₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))} <
      1 - δhat := by
  let U₁ : Matrix.unitaryGroup (Fin (2 ^ 3)) ℂ := 1
  let d : Fin (2 ^ 3) → ℂ := fun i ↦ if i.val = 0 then 1 else -1
  have hU₂_mem : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin (2 ^ 3)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin (2 ^ 3) ↦ d i * star d i) = fun _ ↦ 1 := by
      funext i; dsimp [d]; split_ifs <;> simp
    rw [h1, Matrix.diagonal_one]
  let U₂ : Matrix.unitaryGroup (Fin (2 ^ 3)) ℂ := ⟨Matrix.diagonal d, hU₂_mem⟩
  let δhat : ℝ := 2 * Real.exp (-9)
  have hδ_pos : 0 < δhat := by positivity
  have hexp9_gt : (27 / 10 : ℝ) ^ 9 < Real.exp 9 := by
    have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (27 / 10 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
      pow_lt_pow_left₀ he (by norm_num) (by decide)
    have hexp : (Real.exp 1) ^ 9 = Real.exp 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hδ_lt_one : δhat < 1 := by
    dsimp [δhat]
    rw [Real.exp_neg]
    have h1 : (2 : ℝ) < Real.exp 9 := by
      have : (2 : ℝ) < (27 / 10 : ℝ) ^ 9 := by norm_num
      linarith
    have : 2 * (Real.exp 9)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (Real.exp_pos 9)]
      linarith
    exact this
  refine ⟨3, 2, U₁, U₂, δhat, by decide, hδ_pos, hδ_lt_one, ?_⟩
  let A : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ := (U₁ : Matrix _ _ ℂ) - (U₂ : Matrix _ _ ℂ)
  -- Compute A * Aᴴ = diag(0, 4, 4, 4, 4, 4, 4, 4) and s² = 7 / 2.
  have hA_diag : A = Matrix.diagonal (fun i : Fin (2 ^ 3) ↦ if i.val = 0 then (0 : ℂ) else 2) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [A, U₁, U₂, Matrix.sub_apply, OneMemClass.coe_one, Matrix.one_apply_eq,
        Matrix.diagonal_apply_eq, d]
      split_ifs <;> norm_num
    · simp [A, U₁, U₂, Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  have hAAh : A * Aᴴ =
      Matrix.diagonal (fun i : Fin (2 ^ 3) ↦ if i.val = 0 then (0 : ℂ) else 4) := by
    rw [hA_diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i.val = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte, Pi.star_apply]
      norm_num
  have hs_sq : normalizedSchattenNorm 2 A ^ 2 = 7 / 2 := by
    rw [normalizedSchattenNorm_two_sq_eq_re_trace_mul_conjTranspose_div, hAAh,
      Matrix.trace_diagonal]
    have hsum : (∑ i : Fin (2 ^ 3), if i.val = 0 then (0 : ℂ) else 4).re = 28 := by
      rw [Complex.re_sum]
      have hval : ∀ i : Fin 8, (if i.val = 0 then (0 : ℂ) else 4).re =
          if i.val = 0 then (0 : ℝ) else 4 := fun i ↦ by split_ifs <;> simp
      change (∑ i : Fin 8, (if i.val = 0 then (0 : ℂ) else 4).re) = 28
      simp_rw [hval]
      rw [Fin.sum_univ_eight]
      norm_num
    rw [hsum]
    norm_num
  have hs_eq : normalizedSchattenNorm 2 A = Real.sqrt (7 / 2) := by
    rw [← hs_sq, Real.sqrt_sq (normalizedSchattenNorm_nonneg 2 A)]
  -- Compute exact paper radius: a = √(2 log(2 / δ̂) / 2) = √9 = 3, Δ = 3 / √(7/2).
  have hlog_val : 2 * Real.log (2 / δhat) / (2 : ℝ) = 9 := by
    dsimp [δhat]
    have hdiv : (2 : ℝ) / (2 * Real.exp (-9)) = Real.exp 9 := by
      rw [Real.exp_neg]
      field_simp [ne_of_gt (Real.exp_pos 9)]
    rw [hdiv, Real.log_exp]
    ring
  have hrad_val : theorem4PaperRadius 2 δhat (normalizedSchattenNorm 2 A) =
      3 / Real.sqrt (7 / 2) := by
    unfold theorem4PaperRadius
    rw [Nat.cast_ofNat, hlog_val, hs_eq]
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt9, ← div_eq_mul_inv]
    refine min_eq_right ?_
    have h1 : (9 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 := by
      have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h9, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
      rw [Real.sqrt_eq_rpow]
    rw [h1]
    have hsq : (3 / Real.sqrt (7 / 2)) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hpos1 : 0 ≤ 3 / Real.sqrt (7 / 2) := by positivity
    have hpos2 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  -- Compute single-sample quadratic form Z(θ) = 4 * (1 - cos²(2θ) cos²(4θ) cos²(8θ)).
  let Z : ℝ → ℝ := fun θ ↦
    (⟪samplingVec (2 ^ 3) θ, Matrix.toEuclideanLin (A * Aᴴ) (samplingVec (2 ^ 3) θ)⟫_ℂ).re
  have hZ_formula (θ : ℝ) :
      Z θ = 4 * (1 - (Real.cos (2 * θ) ^ 2 * Real.cos (4 * θ) ^ 2 * Real.cos (8 * θ) ^ 2)) := by
    have hinner :
        ⟪samplingVec (2 ^ 3) θ, Matrix.toEuclideanLin (A * Aᴴ) (samplingVec (2 ^ 3) θ)⟫_ℂ =
        ∑ i : Fin (2 ^ 3),
          ((samplingVecReal (2 ^ 3) θ i ^ 2 : ℝ) : ℂ) * (if i.val = 0 then (0 : ℂ) else 4) := by
      rw [hAAh]
      simp only [Matrix.toEuclideanLin, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, samplingVec_apply, Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    have hZ_sum :
        Z θ = 4 * ((∑ i : Fin (2 ^ 3), samplingVecReal (2 ^ 3) θ i ^ 2) -
          samplingVecReal (2 ^ 3) θ ⟨0, by decide⟩ ^ 2) := by
      rw [show Z θ = (⟪samplingVec (2 ^ 3) θ,
          Matrix.toEuclideanLin (A * Aᴴ) (samplingVec (2 ^ 3) θ)⟫_ℂ).re from rfl,
        hinner, Complex.re_sum]
      have hterm (i : Fin (2 ^ 3)) :
          (((samplingVecReal (2 ^ 3) θ i ^ 2 : ℝ) : ℂ) *
            (if i.val = 0 then (0 : ℂ) else 4)).re =
          if i.val = 0 then 0 else 4 * samplingVecReal (2 ^ 3) θ i ^ 2 := by
        split_ifs
        · simp
        · rw [mul_comm, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.mul_sum]
      congr 1
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i : Fin (2 ^ 3) ↦ samplingVecReal (2 ^ 3) θ i ^ 2)
        (Finset.mem_univ ⟨0, by decide⟩)
      have hfilt : Finset.univ.filter (fun i : Fin (2 ^ 3) ↦ ¬i.val = 0) =
          Finset.univ.erase ⟨0, by decide⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
          ne_eq, Fin.ext_iff]
      rw [hfilt]
      linarith
    have hnorm_sum : ∑ i : Fin (2 ^ 3), samplingVecReal (2 ^ 3) θ i ^ 2 = 1 := by
      have h1 := samplingVec_norm_sq_eq_one_pow_two 3 θ
      rw [EuclideanSpace.norm_sq_eq] at h1
      simp_rw [samplingVec_apply] at h1
      simpa using h1
    have hx0 : samplingVecReal (2 ^ 3) θ ⟨0, by decide⟩ ^ 2 =
        Real.cos (2 * θ) ^ 2 * Real.cos (4 * θ) ^ 2 * Real.cos (8 * θ) ^ 2 := by
      rw [samplingVecReal_pow_two_zero 3 θ, Fin.prod_univ_three]
      have h0 : (lacunaryFreq (0 : Fin 3) : ℝ) = 2 := by simp
      have h1 : (lacunaryFreq (1 : Fin 3) : ℝ) = 4 := by
        rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, lacunaryFreq_succ, lacunaryFreq_zero]
        norm_num
      have h2 : (lacunaryFreq (2 : Fin 3) : ℝ) = 8 := by
        rw [show (2 : Fin 3) = ((0 : Fin 1).succ : Fin 2).succ from rfl,
          lacunaryFreq_succ, lacunaryFreq_succ, lacunaryFreq_zero]
        norm_num
      rw [h0, h1, h2]
      ring
    rw [hZ_sum, hnorm_sum, hx0]
  -- Upper bound Z(θ) ≤ 336 * (θ - k * π / 2)² for any integer k!
  have hZ_quad_bound (k : ℤ) (θ : ℝ) : Z θ ≤ 336 * (θ - (k : ℝ) * (Real.pi / 2)) ^ 2 := by
    let u : ℝ := θ - (k : ℝ) * (Real.pi / 2)
    have hcos_shift (m : ℕ) : Real.cos ((2 * (m : ℝ)) * θ) ^ 2 =
        Real.cos ((2 * (m : ℝ)) * u) ^ 2 := by
      have harg : (2 * (m : ℝ)) * θ = (2 * (m : ℝ)) * u + ((m * k : ℤ) : ℝ) * Real.pi := by
        dsimp [u]; push_cast; ring
      rw [harg, Real.cos_add_int_mul_pi, mul_pow]
      have hsign : ((-1 : ℝ) ^ ((m : ℤ) * k)) ^ 2 = 1 := by
        rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]
        simp
      rw [hsign, one_mul]
    have h2 := hcos_shift 1
    have h4 := hcos_shift 2
    have h8 := hcos_shift 4
    norm_num at h2 h4 h8
    rw [hZ_formula, h2, h4, h8]
    have hc2 : Real.cos (2 * u) ^ 2 = 1 - Real.sin (2 * u) ^ 2 := Real.cos_sq' (2 * u)
    have hc4 : Real.cos (4 * u) ^ 2 = 1 - Real.sin (4 * u) ^ 2 := Real.cos_sq' (4 * u)
    have hc8 : Real.cos (8 * u) ^ 2 = 1 - Real.sin (8 * u) ^ 2 := Real.cos_sq' (8 * u)
    have hprod_ge :
        1 - (Real.sin (2 * u) ^ 2 + Real.sin (4 * u) ^ 2 + Real.sin (8 * u) ^ 2) ≤
          Real.cos (2 * u) ^ 2 * Real.cos (4 * u) ^ 2 * Real.cos (8 * u) ^ 2 := by
      rw [hc2, hc4, hc8]
      let f3 : Fin 3 → ℝ := fun i ↦
        match i with
        | ⟨0, _⟩ => Real.sin (2 * u) ^ 2
        | ⟨1, _⟩ => Real.sin (4 * u) ^ 2
        | ⟨2, _⟩ => Real.sin (8 * u) ^ 2
      have hfin := one_sub_sum_le_prod_one_sub (Finset.univ : Finset (Fin 3)) f3
        (fun i _ ↦ by fin_cases i <;> exact sq_nonneg _)
        (fun i _ ↦ by fin_cases i <;> exact Real.sin_sq_le_one _)
      simp only [Fin.sum_univ_three, Fin.prod_univ_three, f3] at hfin
      exact hfin
    have hs2 : Real.sin (2 * u) ^ 2 ≤ (2 * u) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := 2 * u)) 2
      rwa [sq_abs, sq_abs] at this
    have hs4 : Real.sin (4 * u) ^ 2 ≤ (4 * u) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := 4 * u)) 2
      rwa [sq_abs, sq_abs] at this
    have hs8 : Real.sin (8 * u) ^ 2 ≤ (8 * u) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := 8 * u)) 2
      rwa [sq_abs, sq_abs] at this
    have hsum_sq : (2 * u) ^ 2 + (4 * u) ^ 2 + (8 * u) ^ 2 = 84 * u ^ 2 := by ring
    change 4 * (1 - Real.cos (2 * u) ^ 2 * Real.cos (4 * u) ^ 2 * Real.cos (8 * u) ^ 2) ≤
      336 * u ^ 2
    linarith only [hprod_ge, hs2, hs4, hs8, hsum_sq]
  -- Define the 4-interval subset E ⊆ [-π, π] of total length 8r (r = 1/70) where Z(θ) < 1/14.
  let r : ℝ := 1 / 70
  let I₁ : Set ℝ := Set.Icc (-r) r
  let I₂ : Set ℝ := Set.Icc (Real.pi / 2 - r) (Real.pi / 2 + r)
  let I₃ : Set ℝ := Set.Icc (-Real.pi / 2 - r) (-Real.pi / 2 + r)
  let I₄ : Set ℝ := Set.Icc (-Real.pi) (-Real.pi + r)
  let I₅ : Set ℝ := Set.Icc (Real.pi - r) Real.pi
  let E : Set ℝ := I₁ ∪ I₂ ∪ I₃ ∪ I₄ ∪ I₅
  have hpi_gt : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hZ_lt_on_E : ∀ θ ∈ E, Z θ < 1 / 14 := by
    intro θ hθ
    have h336 : 336 * r ^ 2 < 1 / 14 := by dsimp [r]; norm_num
    rcases hθ with (((h1 | h2) | h3) | h4) | h5
    · have hu : (θ - ((0 : ℤ) : ℝ) * (Real.pi / 2)) ^ 2 ≤ r ^ 2 := by
        simp only [Int.cast_zero, zero_mul, sub_zero]
        nlinarith [h1.1, h1.2]
      linarith [hZ_quad_bound 0 θ]
    · have hu : (θ - ((1 : ℤ) : ℝ) * (Real.pi / 2)) ^ 2 ≤ r ^ 2 := by
        simp only [Int.cast_one, one_mul]
        nlinarith [h2.1, h2.2]
      linarith [hZ_quad_bound 1 θ]
    · have hu : (θ - ((-1 : ℤ) : ℝ) * (Real.pi / 2)) ^ 2 ≤ r ^ 2 := by
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        nlinarith [h3.1, h3.2]
      linarith [hZ_quad_bound (-1) θ]
    · have hu : (θ - ((-2 : ℤ) : ℝ) * (Real.pi / 2)) ^ 2 ≤ r ^ 2 := by
        have : ((-2 : ℤ) : ℝ) * (Real.pi / 2) = -Real.pi := by push_cast; ring
        rw [this]
        nlinarith [h4.1, h4.2]
      linarith [hZ_quad_bound (-2) θ]
    · have hu : (θ - ((2 : ℤ) : ℝ) * (Real.pi / 2)) ^ 2 ≤ r ^ 2 := by
        have : ((2 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi := by push_cast; ring
        rw [this]
        nlinarith [h5.1, h5.2]
      linarith [hZ_quad_bound 2 θ]
  -- Measure lower bound: uniformPiMeasure.real E = 4 r / π = 2 / (35 π).
  have hE_sub : E ⊆ Set.Icc (-Real.pi) Real.pi := by
    intro θ hθ
    rcases hθ with (((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩) | ⟨ha, hb⟩) | ⟨ha, hb⟩ <;>
      exact ⟨by dsimp [r] at *; linarith, by dsimp [r] at *; linarith⟩
  have hE_meas : MeasurableSet E :=
    (((measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc).union
      measurableSet_Icc).union measurableSet_Icc
  have hvol_E : volume E = ENNReal.ofReal (8 * r) := by
    have hd12 : Disjoint I₁ I₂ := Set.disjoint_left.mpr fun x ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ↦ by
      dsimp [r] at *; linarith
    have hd123 : Disjoint (I₁ ∪ I₂) I₃ := Set.disjoint_left.mpr fun x h12 ⟨h3a, h3b⟩ ↦ by
      rcases h12 with ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ <;> dsimp [r] at * <;> linarith
    have hd1234 : Disjoint (I₁ ∪ I₂ ∪ I₃) I₄ := Set.disjoint_left.mpr fun x h123 ⟨h4a, h4b⟩ ↦ by
      rcases h123 with (⟨h1a, h1b⟩ | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩ <;> dsimp [r] at * <;> linarith
    have hd12345 : Disjoint (I₁ ∪ I₂ ∪ I₃ ∪ I₄) I₅ :=
      Set.disjoint_left.mpr fun x h1234 ⟨h5a, h5b⟩ ↦ by
        rcases h1234 with ((⟨h1a, h1b⟩ | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩) | ⟨h4a, h4b⟩ <;>
          dsimp [r] at * <;> linarith
    simp only [E]
    rw [measure_union hd12345 measurableSet_Icc, measure_union hd1234 measurableSet_Icc,
      measure_union hd123 measurableSet_Icc, measure_union hd12 measurableSet_Icc,
      Real.volume_Icc, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
    rw [← ENNReal.ofReal_add (by dsimp [r]; linarith) (by dsimp [r]; linarith),
      ← ENNReal.ofReal_add (by dsimp [r]; linarith) (by dsimp [r]; linarith),
      ← ENNReal.ofReal_add (by dsimp [r]; linarith) (by dsimp [r]; linarith),
      ← ENNReal.ofReal_add (by dsimp [r]; linarith) (by dsimp [r]; linarith)]
    congr 1
    ring
  have hprob_E : uniformPiMeasure.real E = 2 / (35 * Real.pi) := by
    rw [measureReal_uniformPiMeasure_of_subset hE_sub, Measure.real, hvol_E,
      ENNReal.toReal_ofReal (by dsimp [r]; positivity)]
    dsimp [r]
    field_simp [Real.pi_ne_zero]
    ring
  -- Product event E × E lies inside the failure event (complement of the paper's good event).
  let bad : Set (Fin 2 → ℝ) :=
    {θ | schattenTwoEstimator A θ +
      theorem4PaperRadius 2 δhat (normalizedSchattenNorm 2 A) < normalizedSchattenNorm 2 A}
  have hEE_sub_bad : Set.pi Set.univ (fun _ : Fin 2 ↦ E) ⊆ bad := by
    intro θ hθ
    have hθ0 : θ 0 ∈ E := hθ 0 (Set.mem_univ 0)
    have hθ1 : θ 1 ∈ E := hθ 1 (Set.mem_univ 1)
    have havg : (traceEstimator (A * Aᴴ) θ).re < 1 / 14 := by
      rw [traceEstimator_re, Fin.sum_univ_two]
      change (Z (θ 0) + Z (θ 1)) / (2 : ℝ) < 1 / 14
      linarith [hZ_lt_on_E (θ 0) hθ0, hZ_lt_on_E (θ 1) hθ1]
    have hsqrt_lt : schattenTwoEstimator A θ < Real.sqrt (1 / 14) := by
      rw [schattenTwoEstimator_eq_sqrt_avg, ← traceEstimator_re]
      exact Real.sqrt_lt_sqrt (re_traceEstimator_mul_conjTranspose_nonneg A θ) havg
    have hgap :
        normalizedSchattenNorm 2 A - theorem4PaperRadius 2 δhat (normalizedSchattenNorm 2 A) =
        Real.sqrt (1 / 14) := by
      rw [hrad_val, hs_eq]
      have hpos : 0 < Real.sqrt (7 / 2) := Real.sqrt_pos.mpr (by norm_num)
      have hlhs : Real.sqrt (7 / 2) - 3 / Real.sqrt (7 / 2) = 1 / (2 * Real.sqrt (7 / 2)) := by
        field_simp [hpos.ne']
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hlhs]
      have hsq : (1 / (2 * Real.sqrt (7 / 2))) ^ 2 = (Real.sqrt (1 / 14)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      have h1 : 0 ≤ 1 / (2 * Real.sqrt (7 / 2)) := by positivity
      have h2 : 0 ≤ Real.sqrt (1 / 14) := Real.sqrt_nonneg _
      nlinarith
    simp only [Set.mem_ofPred_eq, bad]
    linarith
  have hbad_ge : (2 / (35 * Real.pi)) ^ 2 ≤ (iidUniformPiMeasure 2).real bad := by
    have hpi_meas :
        (iidUniformPiMeasure 2).real (Set.pi Set.univ (fun _ : Fin 2 ↦ E)) =
          (2 / (35 * Real.pi)) ^ 2 := by
      rw [measureReal_iidUniformPiMeasure_pi, hprob_E]
    rw [← hpi_meas]
    exact measureReal_mono hEE_sub_bad
  -- Numerical comparison: δ̂ = 2 e^{-9} < 2 / (27/10)^9 < (2 / (35 * 3.1416))^2 < (2 / (35 π))^2.
  have hδ_lt_bad : δhat < (2 / (35 * Real.pi)) ^ 2 := by
    have h1 : δhat < 2 / (27 / 10 : ℝ) ^ 9 := by
      dsimp [δhat]
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) hexp9_gt
    have h2 : (2 / (35 * (3.1416 : ℝ))) ^ 2 < (2 / (35 * Real.pi)) ^ 2 := by
      refine pow_lt_pow_left₀ ?_ (by positivity) (by decide)
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have h3 : 2 / (27 / 10 : ℝ) ^ 9 < (2 / (35 * (3.1416 : ℝ))) ^ 2 := by norm_num
    linarith
  have hbad_gt : δhat < (iidUniformPiMeasure 2).real bad := lt_of_lt_of_le hδ_lt_bad hbad_ge
  have hmeas_good : MeasurableSet
      {θ : Fin 2 → ℝ | normalizedSchattenNorm 2 A ≤
        schattenTwoEstimator A θ + theorem4PaperRadius 2 δhat (normalizedSchattenNorm 2 A)} :=
    measurableSet_le measurable_const
      ((continuous_schattenTwoEstimator A).add continuous_const).measurable
  have hcompl_eq :
      {θ : Fin 2 → ℝ | normalizedSchattenNorm 2 A ≤
        schattenTwoEstimator A θ + theorem4PaperRadius 2 δhat (normalizedSchattenNorm 2 A)}ᶜ =
      bad := by
    ext θ; simp [bad, not_le]
  have hadd :
      (iidUniformPiMeasure 2).real
        {θ | normalizedSchattenNorm 2 A ≤
          schattenTwoEstimator A θ + theorem4PaperRadius 2 δhat (normalizedSchattenNorm 2 A)} +
      (iidUniformPiMeasure 2).real bad = 1 := by
    rw [← hcompl_eq, measureReal_compl hmeas_good, measureReal_univ_iidUniformPiMeasure]
    ring
  linarith

/-- **Repaired concentration bound for Theorem 4** (`main.tex:637-644`, sharp constant `8`):
for any `n`-qubit unitaries `U₁, U₂`, sample size `m > 0`, and `δ̂ ∈ (0, 1]`,
`ℙ(| \widehat{‖U₁ - U₂‖_{S_2}} - ‖U₁ - U₂‖_{S_2} | ≤ theorem4Radius m δ̂ ‖U₁ - U₂‖_{S_2}) ≥ 1 - δ̂`,
and in particular
`ℙ(‖U₁ - U₂‖_{S_2} ≤ \widehat{‖U₁ - U₂‖_{S_2}} + theorem4Radius m δ̂ ‖U₁ - U₂‖_{S_2}) ≥ 1 - δ̂`. -/
theorem theorem4_concentration_repaired {n m : ℕ} (hm : 0 < m)
    (U₁ U₂ : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) {δhat : ℝ}
    (hδ0 : 0 < δhat) (hδ1 : δhat ≤ 1) :
    1 - δhat ≤ (iidUniformPiMeasure m).real
      {θ | |schattenTwoEstimator
          ((U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
            (U₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) θ -
        normalizedSchattenNorm 2
          ((U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
            (U₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))| ≤
          theorem4Radius m δhat
            (normalizedSchattenNorm 2
              ((U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
                (U₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))} := by
  let A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := (U₁ : Matrix _ _ ℂ) - (U₂ : Matrix _ _ ℂ)
  let s : ℝ := normalizedSchattenNorm 2 A
  let rad : ℝ := theorem4Radius m δhat s
  have hN : 0 < 2 ^ n := pow_pos (by decide) n
  have hs_nn : 0 ≤ s := normalizedSchattenNorm_nonneg 2 A
  have hlog_nn : 0 ≤ Real.log (2 / δhat) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let t : ℝ := Real.sqrt (8 * Real.log (2 / δhat) / (m : ℝ))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have hrad_nn : 0 ≤ rad := by
    dsimp [rad, theorem4Radius]
    split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_min (Real.rpow_nonneg (by positivity) _) (mul_nonneg ht_nn (inv_nonneg.mpr hs_nn))
  -- Pointwise range bound: 0 ≤ Re⟨x(θ), (A * Aᴴ) x(θ)⟩ ≤ 4 via valid mixed op halfSub U₁ U₂.
  let f : ℝ → ℝ := fun θ ↦
    (⟪samplingVec (2 ^ n) θ, Matrix.toEuclideanLin (A * Aᴴ) (samplingVec (2 ^ n) θ)⟫_ℂ).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp ((continuous_samplingVec (2 ^ n)).inner
      ((Matrix.toEuclideanLin (A * Aᴴ)).continuous_of_finiteDimensional.comp
        (continuous_samplingVec (2 ^ n))))
  have hf_mem : ∀ θ, f θ ∈ Set.Icc (0 : ℝ) 4 := fun θ ↦ by
    have hhalf := (MixedQuantumOp.halfSub U₁ U₂).re_inner_mul_conjTranspose_mem_Icc
      (samplingVec_norm_eq_one_pow_two n θ)
    have hmat : (MixedQuantumOp.halfSub U₁ U₂).toMatrix *
        (MixedQuantumOp.halfSub U₁ U₂).toMatrixᴴ = ((1 / 4 : ℝ) : ℂ) • (A * Aᴴ) := by
      rw [MixedQuantumOp.toMatrix_halfSub, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal]
      congr 1
      norm_num
    rw [hmat, map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hhalf
    change (1 / 4 : ℝ) * f θ ∈ Set.Icc (0 : ℝ) 1 at hhalf
    exact ⟨by linarith [hhalf.1], by linarith [hhalf.2]⟩
  have hf_int : ∫ θ, f θ ∂uniformPiMeasure = s ^ 2 := by
    have hint_c : Integrable (fun θ ↦
        ⟪samplingVec (2 ^ n) θ, Matrix.toEuclideanLin (A * Aᴴ) (samplingVec (2 ^ n) θ)⟫_ℂ)
        uniformPiMeasure := by
      have hcont_c : Continuous (fun θ ↦
          ⟪samplingVec (2 ^ n) θ, Matrix.toEuclideanLin (A * Aᴴ) (samplingVec (2 ^ n) θ)⟫_ℂ) :=
        (continuous_samplingVec (2 ^ n)).inner
          ((Matrix.toEuclideanLin (A * Aᴴ)).continuous_of_finiteDimensional.comp
            (continuous_samplingVec (2 ^ n)))
      exact integrable_uniformPiMeasure_of_continuous hcont_c
    have hre : ∫ θ, f θ ∂uniformPiMeasure =
        (∫ θ, ⟪samplingVec (2 ^ n) θ,
          Matrix.toEuclideanLin (A * Aᴴ) (samplingVec (2 ^ n) θ)⟫_ℂ ∂uniformPiMeasure).re :=
      Complex.reCLM.integral_comp_comm hint_c
    rw [hre, lemma1_expect_quadForm_eq_normalizedTrace hN (A * Aᴴ),
      ← Complex.ofReal_natCast, Complex.div_ofReal_re,
      normalizedSchattenNorm_two_sq_eq_re_trace_mul_conjTranspose_div]
  -- Hoeffding on [0, 4]: ℙ(|M - s²| ≥ t) ≤ 2 exp(-2 m t² / 16) = δ̂.
  have hhoeff := hoeffding_iidUniformPi_real_abs_ge hm hf_cont.measurable
    (by norm_num : (0 : ℝ) < 4) hf_mem ht_nn
  rw [hf_int] at hhoeff
  have hexp_eq : 2 * Real.exp (-2 * (m : ℝ) * t ^ 2 / (4 - 0) ^ 2) = δhat := by
    dsimp [t]
    rw [Real.sq_sqrt (by positivity)]
    have harg : -2 * (m : ℝ) * (8 * Real.log (2 / δhat) / (m : ℝ)) / (4 - 0) ^ 2 =
        -Real.log (2 / δhat) := by
      field_simp [hm_pos.ne']
      ring
    rw [harg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]
    ring
  rw [hexp_eq] at hhoeff
  -- Relate t to rad * max rad s so Appendix A applies cleanly!
  have ht_le_rad : t ≤ rad * max rad s := by
    have hrpow4 : (8 * Real.log (2 / δhat) / (m : ℝ)) ^ (1 / 4 : ℝ) = Real.sqrt t := by
      dsimp [t]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
    by_cases hs0 : s = 0
    · dsimp [rad, theorem4Radius]
      simp only [hs0, ↓reduceIte, hrpow4, max_eq_left (Real.sqrt_nonneg t)]
      rw [← sq, Real.sq_sqrt ht_nn]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      dsimp [rad, theorem4Radius]
      simp only [hs0, ↓reduceIte, hrpow4]
      rcases le_total (Real.sqrt t) s with hle | hle
      · have hmin : min (Real.sqrt t) (t * s⁻¹) = t * s⁻¹ := by
          refine min_eq_right ?_
          rw [← div_eq_mul_inv, div_le_iff₀ hs_pos]
          calc
            t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_nn).symm
            _ ≤ Real.sqrt t * s := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg t)
        have hmax : max (t * s⁻¹) s = s := by
          refine max_eq_right ?_
          rw [← div_eq_mul_inv, div_le_iff₀ hs_pos]
          calc
            t = Real.sqrt t ^ 2 := (Real.sq_sqrt ht_nn).symm
            _ ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg t) hle 2
            _ = s * s := sq s
        rw [hmin, hmax, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
      · have hmin : min (Real.sqrt t) (t * s⁻¹) = Real.sqrt t := by
          refine min_eq_left ?_
          rw [← div_eq_mul_inv, le_div_iff₀ hs_pos]
          calc
            Real.sqrt t * s ≤ Real.sqrt t * Real.sqrt t :=
              mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg t)
            _ = t := Real.mul_self_sqrt ht_nn
        rw [hmin, max_eq_left hle, ← sq, Real.sq_sqrt ht_nn]
  have havg_eq (θ : Fin m → ℝ) :
      (∑ i : Fin m, f (θ i)) / (m : ℝ) = (traceEstimator (A * Aᴴ) θ).re := by
    rw [traceEstimator_re]
  simp_rw [havg_eq] at hhoeff
  have hbad_sub :
      {θ : Fin m → ℝ | rad < |schattenTwoEstimator A θ - s|} ⊆
        {θ : Fin m → ℝ | t ≤ |(traceEstimator (A * Aᴴ) θ).re - s ^ 2|} := by
    intro θ hθ
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_le] at hnot
    have hle := appendix_sqrt_error_of_sq_error_le hs_nn hrad_nn (hnot.le.trans ht_le_rad)
    rw [traceEstimator_re, ← schattenTwoEstimator_eq_sqrt_avg] at hle
    exact not_lt.mpr hle hθ
  have hbad_le : (iidUniformPiMeasure m).real
      {θ | rad < |schattenTwoEstimator A θ - s|} ≤ δhat :=
    (measureReal_mono hbad_sub).trans hhoeff
  have hmeas_good : MeasurableSet
      {θ : Fin m → ℝ | |schattenTwoEstimator A θ - s| ≤ rad} :=
    measurableSet_le ((continuous_schattenTwoEstimator A).sub continuous_const).abs.measurable
      measurable_const
  have hcompl_eq :
      {θ : Fin m → ℝ | |schattenTwoEstimator A θ - s| ≤ rad}ᶜ =
        {θ : Fin m → ℝ | rad < |schattenTwoEstimator A θ - s|} := by
    ext θ; simp [not_le]
  have hadd :
      (iidUniformPiMeasure m).real {θ | |schattenTwoEstimator A θ - s| ≤ rad} +
      (iidUniformPiMeasure m).real {θ | rad < |schattenTwoEstimator A θ - s|} = 1 := by
    rw [← hcompl_eq, measureReal_compl hmeas_good, measureReal_univ_iidUniformPiMeasure]
    ring
  linarith

/-- **Theorem 4 (repaired)** (`main.tex:627-646`): for arbitrary `ε ≥ 0`, `δ ∈ (0, 1]`,
`δ̂ ∈ (0, 1]`, `m > 0`, and `n`-qubit unitary quantum operations `U₁, U₂`, with probability at least
`1 - δ̂` over `θ_1, ..., θ_m ∼ Uni[-π, π]`, the empirical certification inequality (with the
repaired Hoeffding constant `8` from `(1 / 2) • (U₁ - U₂)`) implies that `U₁` and `U₂` are
pure-state `(ε, δ)`-similar. -/
theorem theorem4_similarity_certification {n m : ℕ} (hm : 0 < m)
    (U₁ U₂ : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) {ε δ δhat : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδhat0 : 0 < δhat) (hδhat1 : δhat ≤ 1) :
    1 - δhat ≤ (iidUniformPiMeasure m).real
      {θ | schattenTwoEstimator
            ((U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
              (U₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) θ +
          theorem4Radius m δhat
            (normalizedSchattenNorm 2
              ((U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
                (U₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))) ≤
          ε / (1 + Real.sqrt (2 * (1 / δ - 1))) →
        IsPureStateSimilar U₁ U₂ ε δ} := by
  have hconc := theorem4_concentration_repaired hm U₁ U₂ hδhat0 hδhat1
  refine hconc.trans (measureReal_mono ?_)
  intro θ hθ htest
  simp only [Set.mem_ofPred_eq] at hθ
  have hle : normalizedSchattenNorm 2
      ((U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
        (U₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) ≤
      schattenTwoEstimator
        ((U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
          (U₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) θ +
        theorem4Radius m δhat
          (normalizedSchattenNorm 2
            ((U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
              (U₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))) := by
    have := (abs_le.mp hθ).1
    linarith
  have : NeZero (2 ^ n) := ⟨Nat.ne_of_gt (pow_pos (by decide) n)⟩
  exact lemma3_unitary_pureState_similar U₁ U₂ hε hδ0 hδ1 (hle.trans htest)

end Papers.arxiv_2206_11506
