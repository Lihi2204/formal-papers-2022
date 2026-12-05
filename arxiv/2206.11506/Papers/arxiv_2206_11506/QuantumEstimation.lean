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

public import Papers.arxiv_2206_11506.QuantumCircuits
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Quantum Measurement Complexity and Schatten 2-Norm Estimation

This module formalizes Section 4.3–4.4 (Lemma 2, Lemma 3 `\label{lem-mea}`, Equation (6), and
Theorem 3) of Chen, Miyahara, Bouchard, and Roychowdhury, *Quantum Approximation of Normalized
Schatten Norms and Applications to Learning* (`arXiv:2206.11506`, `main.tex:505-554`), under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2206_11506.hadamardMeasurementMeasure` and
  `Papers.arxiv_2206_11506.hadamardTestEstimator`: i.i.d. Bernoulli Hadamard-test measurement
  model (`main.tex:505-511`).
* `Papers.arxiv_2206_11506.mixedQuadFormMeasurementMeasure` and
  `Papers.arxiv_2206_11506.mixedQuadFormEstimator`: Equation (4) empirical
  estimator combining all off-diagonal real/imaginary Hadamard tests (`main.tex:464-465, 532-538`).
* `Papers.arxiv_2206_11506.quantumSchattenTwoEstimator`: the quantum estimator
  `\widehat{‖Ũ‖_{S_2}}` defined via `S(θ)` (eq. (6) `\label{quantum-s2}`, `main.tex:543`).

## Main results

* `Papers.arxiv_2206_11506.lemma2_hadamardTest_sample_complexity`: Lemma 2 (`\label{lemma2}`,
  `main.tex:505-531`).
* `Papers.arxiv_2206_11506.lemma_mixed_measurement_complexity` and
  `Papers.arxiv_2206_11506.lemma_mixed_measurement_complexity_total`: Lemma 3
  (`\label{lem-mea}`, `main.tex:532-538`).
* `Papers.arxiv_2206_11506.theorem3_quantum_schatten_two_approximation` and
  `Papers.arxiv_2206_11506.theorem3_quantum_schatten_two_approximation_min_form`: Theorem 3
  (`\label{theorem3}`, `main.tex:547-554`), achieving dimension-independent sample complexity with
  the depth-1 sampling circuit `S(θ)`.
-/

public section

namespace Papers.arxiv_2206_11506

open Matrix MeasureTheory ProbabilityTheory Cslib.Quantum
open scoped BigOperators InnerProductSpace

/-! ### Lemma 2 & Lemma `lem-mea` (`main.tex:505-538`) -/

/-- The i.i.d. `m`-measurement Bernoulli probability measure for a Hadamard test with control
outcome probability `p : unitInterval` (`true` = observing `|1⟩`). -/
noncomputable def hadamardMeasurementMeasure (p : unitInterval) (m : ℕ) :
    Measure (Fin m → Bool) :=
  Measure.pi fun _ : Fin m ↦ ProbabilityTheory.bernoulliMeasure true false p

/-- `hadamardMeasurementMeasure p m` is a probability measure. -/
instance isProbabilityMeasure_hadamardMeasurementMeasure (p : unitInterval) (m : ℕ) :
    IsProbabilityMeasure (hadamardMeasurementMeasure p m) := by
  unfold hadamardMeasurementMeasure
  infer_instance

/-- Empirical Hadamard test estimate `1 - 2 \widehat{Pr(1)}` from `m` binary outcomes
`M_1, ..., M_m ∈ {0, 1}` (`main.tex:510-511`). -/
noncomputable def hadamardTestEstimator {m : ℕ} (M : Fin m → Bool) : ℝ :=
  1 - 2 * ((∑ i : Fin m, if M i then (1 : ℝ) else 0) / (m : ℝ))

/-- **Lemma 2** (`main.tex:505-531`): `m ≥ 2 log(2/δ) / ε²` i.i.d. measurements on the control
qubit of a Hadamard test bound `|(1 - 2 \widehat{Pr(1)}) - (1 - 2 Pr(1))| ≤ ε` with probability
at least `1 - δ`. -/
theorem lemma2_hadamardTest_sample_complexity (p : unitInterval) {m : ℕ} (hm : 0 < m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm_ge : 2 * Real.log (2 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ (hadamardMeasurementMeasure p m).real
      {M | |hadamardTestEstimator M - (1 - 2 * (p : ℝ))| ≤ ε} := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hf_meas : Measurable f := measurable_of_finite f
  have hf_mem : ∀ b, f b ∈ Set.Icc (0 : ℝ) 1 := by
    intro b; cases b <;> simp [f]
  have hf_int : ∫ b, f b ∂ProbabilityTheory.bernoulliMeasure true false p = (p : ℝ) := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp [f]
  have hhoeff := hoeffding_iid_real_abs_ge (ProbabilityTheory.bernoulliMeasure true false p)
    hm hf_meas zero_lt_one hf_mem (by linarith : 0 ≤ ε / 2)
  rw [hf_int] at hhoeff
  have hexp_le : 2 * Real.exp (-2 * (m : ℝ) * (ε / 2) ^ 2 / (1 - 0) ^ 2) ≤ δ := by
    have hsimp : -2 * (m : ℝ) * (ε / 2) ^ 2 / (1 - 0) ^ 2 = -(m : ℝ) * ε ^ 2 / 2 := by ring
    rw [hsimp]
    have hmul : 2 * Real.log (2 / δ) ≤ (m : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).mp hm_ge
    have hneg : -(m : ℝ) * ε ^ 2 / 2 ≤ -Real.log (2 / δ) := by linarith
    have hexp : Real.exp (-(m : ℝ) * ε ^ 2 / 2) ≤ Real.exp (-Real.log (2 / δ)) :=
      Real.exp_le_exp.mpr hneg
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ), inv_div] at hexp
    linarith
  have hset_sub :
      {M : Fin m → Bool | ε < |hadamardTestEstimator M - (1 - 2 * (p : ℝ))|} ⊆
        {M : Fin m → Bool | ε / 2 ≤ |(∑ i : Fin m, f (M i)) / (m : ℝ) - (p : ℝ)|} := by
    intro M hM
    simp only [Set.mem_ofPred_eq, hadamardTestEstimator, f] at hM ⊢
    have heq :
        |1 - 2 * ((∑ i : Fin m, if M i then (1 : ℝ) else 0) / (m : ℝ)) - (1 - 2 * (p : ℝ))| =
          2 * |(∑ i : Fin m, if M i then (1 : ℝ) else 0) / (m : ℝ) - (p : ℝ)| := by
      have : 1 - 2 * ((∑ i : Fin m, if M i then (1 : ℝ) else 0) / (m : ℝ)) - (1 - 2 * (p : ℝ)) =
          (-2) * ((∑ i : Fin m, if M i then (1 : ℝ) else 0) / (m : ℝ) - (p : ℝ)) := by ring
      rw [this, abs_mul]
      norm_num
    rw [heq] at hM
    linarith
  have hbad_le :
      (hadamardMeasurementMeasure p m).real
        {M | ε < |hadamardTestEstimator M - (1 - 2 * (p : ℝ))|} ≤ δ :=
    (measureReal_mono hset_sub).trans (hhoeff.trans hexp_le)
  have hmeas_good :
      MeasurableSet {M : Fin m → Bool | |hadamardTestEstimator M - (1 - 2 * (p : ℝ))| ≤ ε} :=
    MeasurableSet.of_discrete
  have hcompl_eq :
      {M : Fin m → Bool | |hadamardTestEstimator M - (1 - 2 * (p : ℝ))| ≤ ε}ᶜ =
        {M : Fin m → Bool | ε < |hadamardTestEstimator M - (1 - 2 * (p : ℝ))|} := by
    ext M; simp [not_le]
  have hadd :
      (hadamardMeasurementMeasure p m).real
        {M | |hadamardTestEstimator M - (1 - 2 * (p : ℝ))| ≤ ε} +
      (hadamardMeasurementMeasure p m).real
        {M | ε < |hadamardTestEstimator M - (1 - 2 * (p : ℝ))|} = 1 := by
    rw [← hcompl_eq, measureReal_compl hmeas_good, probReal_univ]
    ring
  linarith

/-- Index set of off-diagonal pairs `(κ₁, κ₂)` with `κ₁ < κ₂` in `Fin K`. -/
def offDiagPairs (K : ℕ) : Finset (Fin K × Fin K) :=
  Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2

/-- Cardinality bound `#(offDiagPairs K) ≤ K²`. -/
theorem card_offDiagPairs_le (K : ℕ) : (offDiagPairs K).card ≤ K * K := by
  calc
    (offDiagPairs K).card ≤ (Finset.univ : Finset (Fin K × Fin K)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = K * K := by simp

/-- Inner product norm bound `‖⟨x, U₁ U₂ᴴ x⟩‖ ≤ 1` for unit `x` and unitaries `U₁, U₂`. -/
private theorem norm_inner_unitary_mul_conjTranspose_le_one {N : ℕ}
    (U₁ U₂ : Matrix.unitaryGroup (Fin N) ℂ) {x : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ = 1) :
    ‖⟪x, Matrix.toEuclideanLin
      ((U₁ : Matrix (Fin N) (Fin N) ℂ) * (U₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ) x⟫_ℂ‖ ≤ 1 := by
  have hmat : (U₁ : Matrix (Fin N) (Fin N) ℂ) * (U₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ =
      ((U₁ * star U₂ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
    simp [Matrix.star_eq_conjTranspose]
  rw [hmat]
  calc
    ‖⟪x, Matrix.toEuclideanLin
        ((U₁ * star U₂ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) x⟫_ℂ‖
      ≤ ‖x‖ * ‖Matrix.toEuclideanLin
          ((U₁ * star U₂ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) x‖ :=
        norm_inner_le_norm _ _
    _ = ‖x‖ * ‖x‖ := by rw [MixedQuantumOp.norm_toEuclideanLin_unitary]
    _ = 1 := by rw [hx, one_mul]

/-- Hadamard-test control-1 probability `(1 - Re⟨x, U_{κ₁} U_{κ₂}ᴴ x⟩) / 2 ∈ [0, 1]`. -/
noncomputable def pairReProb {N K : ℕ} (U : MixedQuantumOp N K)
    {x : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ = 1) (p : Fin K × Fin K) : unitInterval :=
  ⟨(1 - (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix (Fin N) (Fin N) ℂ) *
      (U.unitary p.2 : Matrix (Fin N) (Fin N) ℂ)ᴴ) x⟫_ℂ).re) / 2, by
    have hnorm := norm_inner_unitary_mul_conjTranspose_le_one (U.unitary p.1) (U.unitary p.2) hx
    have habs : |(⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix (Fin N) (Fin N) ℂ) *
        (U.unitary p.2 : Matrix (Fin N) (Fin N) ℂ)ᴴ) x⟫_ℂ).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans hnorm
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩⟩

/-- Hadamard-test control-1 probability `(1 - Im⟨x, U_{κ₁} U_{κ₂}ᴴ x⟩) / 2 ∈ [0, 1]`. -/
noncomputable def pairImProb {N K : ℕ} (U : MixedQuantumOp N K)
    {x : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ = 1) (p : Fin K × Fin K) : unitInterval :=
  ⟨(1 - (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix (Fin N) (Fin N) ℂ) *
      (U.unitary p.2 : Matrix (Fin N) (Fin N) ℂ)ᴴ) x⟫_ℂ).im) / 2, by
    have hnorm := norm_inner_unitary_mul_conjTranspose_le_one (U.unitary p.1) (U.unitary p.2) hx
    have habs : |(⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix (Fin N) (Fin N) ℂ) *
        (U.unitary p.2 : Matrix (Fin N) (Fin N) ℂ)ᴴ) x⟫_ℂ).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans hnorm
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩⟩

/-- Joint product measure for running `m` Hadamard-test measurements for every pair
`p ∈ offDiagPairs K` and both real (`false`) and imaginary (`true`) components. -/
noncomputable def mixedQuadFormMeasurementMeasure {N K : ℕ} (U : MixedQuantumOp N K)
    {x : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ = 1) (m : ℕ) :
    Measure ((Fin K × Fin K) × Bool → Fin m → Bool) :=
  Measure.pi fun idx ↦
    hadamardMeasurementMeasure
      (if idx.2 then pairImProb U hx idx.1 else pairReProb U hx idx.1) m

/-- `mixedQuadFormMeasurementMeasure` is a probability measure. -/
instance isProbabilityMeasure_mixedQuadFormMeasurementMeasure {N K : ℕ}
    (U : MixedQuantumOp N K) {x : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ = 1) (m : ℕ) :
    IsProbabilityMeasure (mixedQuadFormMeasurementMeasure U hx m) := by
  unfold mixedQuadFormMeasurementMeasure
  infer_instance

/-- Equation (2) empirical estimator of `Re⟨x, Ũ Ũᴴ x⟩` from per-pair real/imaginary
Hadamard test outcomes (`main.tex:464-465, 537`). -/
noncomputable def mixedQuadFormEstimator {N K m : ℕ} (U : MixedQuantumOp N K)
    (M : (Fin K × Fin K) × Bool → Fin m → Bool) : ℝ :=
  (∑ κ : Fin K, ‖U.coeff κ‖ ^ 2) +
  (∑ p ∈ offDiagPairs K,
    2 * (U.coeff p.1 * star (U.coeff p.2)).re * hadamardTestEstimator (M (p, false))) -
  (∑ p ∈ offDiagPairs K,
    2 * (U.coeff p.1 * star (U.coeff p.2)).im * hadamardTestEstimator (M (p, true)))

/-- Error decomposition of `mixedQuadFormEstimator U M - Re⟨x, Ũ Ũᴴ x⟩` into per-pair real and
imaginary Hadamard test errors. -/
private theorem mixedQuadFormEstimator_sub_eq {N K m : ℕ} (U : MixedQuantumOp N K)
    {x : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ = 1)
    (M : (Fin K × Fin K) × Bool → Fin m → Bool) :
    mixedQuadFormEstimator U M -
      (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re =
    (∑ p ∈ offDiagPairs K,
      2 * (U.coeff p.1 * star (U.coeff p.2)).re *
        (hadamardTestEstimator (M (p, false)) -
          (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
            (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).re)) -
    (∑ p ∈ offDiagPairs K,
      2 * (U.coeff p.1 * star (U.coeff p.2)).im *
        (hadamardTestEstimator (M (p, true)) -
          (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
            (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).im)) := by
  rw [mixedQuadFormEstimator, mixedQuantumOp_quadForm_eq U hx]
  simp only [offDiagPairs]
  have h1 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2),
        2 * (U.coeff p.1 * star (U.coeff p.2)).re *
          (hadamardTestEstimator (M (p, false)) -
            (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
              (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).re)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2),
        2 * (U.coeff p.1 * star (U.coeff p.2)).re * hadamardTestEstimator (M (p, false))) -
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2),
        2 * (U.coeff p.1 * star (U.coeff p.2)).re *
          (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
            (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).re) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have h2 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2),
        2 * (U.coeff p.1 * star (U.coeff p.2)).im *
          (hadamardTestEstimator (M (p, true)) -
            (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
              (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).im)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2),
        2 * (U.coeff p.1 * star (U.coeff p.2)).im * hadamardTestEstimator (M (p, true))) -
      (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2),
        2 * (U.coeff p.1 * star (U.coeff p.2)).im *
          (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
            (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).im) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [h1, h2]
  ring

/-- Shared union-bound core for Lemma `lem-mea`: whenever per-test accuracy `ε₁` and failure
probability `δ₁ = δ / (2 K²)` hold and simultaneous `ε₁`-accuracy across `offDiagPairs K`
guarantees total error `≤ ε`, the overall estimator is `ε`-accurate with probability `≥ 1 - δ`. -/
private theorem lemma_mixed_measurement_core {N K m : ℕ} (hK : 0 < K) (hm : 0 < m)
    (U : MixedQuantumOp N K) {x : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ = 1)
    {ε ε₁ δ : ℝ} (hε₁ : 0 < ε₁) (hδ : 0 < δ)
    (hm_sub : 2 * Real.log (2 / (δ / (2 * (K : ℝ) ^ 2))) / ε₁ ^ 2 ≤ (m : ℝ))
    (hdet : ∀ M : (Fin K × Fin K) × Bool → Fin m → Bool,
      (∀ p ∈ offDiagPairs K,
        |hadamardTestEstimator (M (p, false)) -
          (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
            (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).re| ≤ ε₁ ∧
        |hadamardTestEstimator (M (p, true)) -
          (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
            (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).im| ≤ ε₁) →
      |mixedQuadFormEstimator U M -
        (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re| ≤ ε) :
    1 - δ ≤ (mixedQuadFormMeasurementMeasure U hx m).real
      {M | |mixedQuadFormEstimator U M -
        (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re| ≤ ε} := by
  let P := mixedQuadFormMeasurementMeasure U hx m
  let δ₁ : ℝ := δ / (2 * (K : ℝ) ^ 2)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hδ₁ : 0 < δ₁ := by positivity
  let badIdx (idx : (Fin K × Fin K) × Bool) : Set ((Fin K × Fin K) × Bool → Fin m → Bool) :=
    {M | ε₁ < |hadamardTestEstimator (M idx) -
      (1 - 2 * ((if idx.2 then pairImProb U hx idx.1 else pairReProb U hx idx.1 : unitInterval) :
        ℝ))|}
  have hbadIdx_le (idx : (Fin K × Fin K) × Bool) : P.real (badIdx idx) ≤ δ₁ := by
    let q : unitInterval := if idx.2 then pairImProb U hx idx.1 else pairReProb U hx idx.1
    have hmp : MeasurePreserving (Function.eval idx) P (hadamardMeasurementMeasure q m) :=
      MeasureTheory.measurePreserving_eval _ idx
    have hpre : badIdx idx = (Function.eval idx) ⁻¹'
        {v : Fin m → Bool | ε₁ < |hadamardTestEstimator v - (1 - 2 * (q : ℝ))|} := rfl
    rw [hpre, hmp.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    have hlem2 := lemma2_hadamardTest_sample_complexity q hm hε₁ hδ₁ hm_sub
    have hmeas : MeasurableSet
        {v : Fin m → Bool | |hadamardTestEstimator v - (1 - 2 * (q : ℝ))| ≤ ε₁} :=
      MeasurableSet.of_discrete
    have hcompl :
        {v : Fin m → Bool | |hadamardTestEstimator v - (1 - 2 * (q : ℝ))| ≤ ε₁}ᶜ =
          {v : Fin m → Bool | ε₁ < |hadamardTestEstimator v - (1 - 2 * (q : ℝ))|} := by
      ext v; simp [not_le]
    have hadd :
        (hadamardMeasurementMeasure q m).real
          {v | |hadamardTestEstimator v - (1 - 2 * (q : ℝ))| ≤ ε₁} +
        (hadamardMeasurementMeasure q m).real
          {v | ε₁ < |hadamardTestEstimator v - (1 - 2 * (q : ℝ))|} = 1 := by
      rw [← hcompl, measureReal_compl hmeas, probReal_univ]
      ring
    linarith
  let idxs : Finset ((Fin K × Fin K) × Bool) := (offDiagPairs K) ×ˢ (Finset.univ : Finset Bool)
  have hsub :
      {M | ε < |mixedQuadFormEstimator U M -
        (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re|} ⊆
      ⋃ idx ∈ idxs, badIdx idx := by
    intro M hM
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt, badIdx] at hnot
    have hgood : ∀ p ∈ offDiagPairs K,
        |hadamardTestEstimator (M (p, false)) -
          (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
            (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).re| ≤ ε₁ ∧
        |hadamardTestEstimator (M (p, true)) -
          (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
            (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).im| ≤ ε₁ := by
      intro p hp
      have hre := hnot (p, false) (Finset.mem_product.mpr ⟨hp, Finset.mem_univ false⟩)
      have him := hnot (p, true) (Finset.mem_product.mpr ⟨hp, Finset.mem_univ true⟩)
      have hre_val : 1 - 2 * ((pairReProb U hx p : unitInterval) : ℝ) =
          (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
            (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).re := by
        unfold pairReProb
        dsimp
        ring
      have him_val : 1 - 2 * ((pairImProb U hx p : unitInterval) : ℝ) =
          (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
            (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).im := by
        unfold pairImProb
        dsimp
        ring
      simp only [Bool.false_eq_true, ↓reduceIte] at hre
      simp only [↓reduceIte] at him
      rw [hre_val] at hre
      rw [him_val] at him
      exact ⟨hre, him⟩
    exact not_lt.mpr (hdet M hgood) hM
  have hunion_le : P.real (⋃ idx ∈ idxs, badIdx idx) ≤ δ := by
    calc
      P.real (⋃ idx ∈ idxs, badIdx idx)
        ≤ ∑ idx ∈ idxs, P.real (badIdx idx) := measureReal_biUnion_finset_le idxs badIdx
      _ ≤ ∑ _idx ∈ idxs, δ₁ := Finset.sum_le_sum fun idx _ ↦ hbadIdx_le idx
      _ = (idxs.card : ℝ) * δ₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (K : ℝ) ^ 2) * δ₁ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ₁.le
          have hcard : idxs.card ≤ 2 * (K * K) := by
            rw [Finset.card_product]
            simp only [Finset.card_univ, Fintype.card_bool]
            linarith [card_offDiagPairs_le K]
          exact_mod_cast (by simpa [sq] using hcard)
      _ = δ := by dsimp [δ₁]; field_simp [hK_pos.ne']
  have hbad_le :
      P.real {M | ε < |mixedQuadFormEstimator U M -
        (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re|} ≤ δ :=
    (measureReal_mono hsub (measure_ne_top P _)).trans hunion_le
  have hmeas_good :
      MeasurableSet {M : (Fin K × Fin K) × Bool → Fin m → Bool |
        |mixedQuadFormEstimator U M -
          (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re| ≤ ε} :=
    MeasurableSet.of_discrete
  have hcompl_eq :
      {M : (Fin K × Fin K) × Bool → Fin m → Bool |
        |mixedQuadFormEstimator U M -
          (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re| ≤ ε}ᶜ =
      {M : (Fin K × Fin K) × Bool → Fin m → Bool |
        ε < |mixedQuadFormEstimator U M -
          (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re|} := by
    ext M; simp [not_le]
  have hadd :
      P.real {M | |mixedQuadFormEstimator U M -
        (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re| ≤ ε} +
      P.real {M | ε < |mixedQuadFormEstimator U M -
        (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re|} = 1 := by
    rw [← hcompl_eq, measureReal_compl hmeas_good, probReal_univ]
    ring
  linarith

/-- **Lemma `lem-mea`** (`main.tex:532-538`, per-test measurement complexity):
given a unit vector `x` and mixed quantum operation `Ũ = ∑_{κ=1}^K α_κ U_κ` (`K ≥ 1`,
`∑ |α_κ| ≤ 1`), using `m ≥ 32 K⁴ log(4 K² / δ) / ε²` measurements per Hadamard test yields
`|mixedQuadFormEstimator U M - Re⟨x, Ũ Ũᴴ x⟩| ≤ ε` with probability at least `1 - δ`. -/
theorem lemma_mixed_measurement_complexity {N K m : ℕ} (hK : 0 < K) (hm : 0 < m)
    (U : MixedQuantumOp N K) {x : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ = 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm_ge : 32 * (K : ℝ) ^ 4 * Real.log (4 * (K : ℝ) ^ 2 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ (mixedQuadFormMeasurementMeasure U hx m).real
      {M | |mixedQuadFormEstimator U M -
        (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re| ≤ ε} := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let ε₁ : ℝ := ε / (4 * (K : ℝ) ^ 2)
  have hε₁ : 0 < ε₁ := by positivity
  have hm_sub : 2 * Real.log (2 / (δ / (2 * (K : ℝ) ^ 2))) / ε₁ ^ 2 ≤ (m : ℝ) := by
    have hrew : 2 * Real.log (2 / (δ / (2 * (K : ℝ) ^ 2))) / ε₁ ^ 2 =
        32 * (K : ℝ) ^ 4 * Real.log (4 * (K : ℝ) ^ 2 / δ) / ε ^ 2 := by
      dsimp [ε₁]
      have harg : 2 / (δ / (2 * (K : ℝ) ^ 2)) = 4 * (K : ℝ) ^ 2 / δ := by
        field_simp [hδ.ne', hK_pos.ne']
        ring
      rw [harg]
      field_simp [hε.ne', hK_pos.ne']
      ring
    rwa [hrew]
  refine lemma_mixed_measurement_core hK hm U hx hε₁ hδ hm_sub fun M hgood ↦ ?_
  have hcoeff_le (κ : Fin K) : ‖U.coeff κ‖ ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg (U.coeff j)) (Finset.mem_univ κ)).trans
      U.sum_norm_le_one
  have hre_sum_le :
      |∑ p ∈ offDiagPairs K,
        2 * (U.coeff p.1 * star (U.coeff p.2)).re *
          (hadamardTestEstimator (M (p, false)) -
            (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
              (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).re)| ≤
        ((offDiagPairs K).card : ℝ) * (2 * ε₁) := by
    calc
      |∑ p ∈ offDiagPairs K, _|
        ≤ ∑ p ∈ offDiagPairs K,
            |2 * (U.coeff p.1 * star (U.coeff p.2)).re *
              (hadamardTestEstimator (M (p, false)) -
                (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
                  (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).re)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ offDiagPairs K, (2 * ε₁) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hcr : |(U.coeff p.1 * star (U.coeff p.2)).re| ≤ 1 := by
            calc
              |(U.coeff p.1 * star (U.coeff p.2)).re|
                ≤ ‖U.coeff p.1 * star (U.coeff p.2)‖ := Complex.abs_re_le_norm _
              _ = ‖U.coeff p.1‖ * ‖U.coeff p.2‖ := by rw [norm_mul, norm_star]
              _ ≤ 1 * 1 := mul_le_mul (hcoeff_le p.1) (hcoeff_le p.2) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          exact mul_le_mul (by linarith) (hgood p hp).1 (abs_nonneg _) (by norm_num)
      _ = ((offDiagPairs K).card : ℝ) * (2 * ε₁) := by rw [Finset.sum_const, nsmul_eq_mul]
  have him_sum_le :
      |∑ p ∈ offDiagPairs K,
        2 * (U.coeff p.1 * star (U.coeff p.2)).im *
          (hadamardTestEstimator (M (p, true)) -
            (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
              (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).im)| ≤
        ((offDiagPairs K).card : ℝ) * (2 * ε₁) := by
    calc
      |∑ p ∈ offDiagPairs K, _|
        ≤ ∑ p ∈ offDiagPairs K,
            |2 * (U.coeff p.1 * star (U.coeff p.2)).im *
              (hadamardTestEstimator (M (p, true)) -
                (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
                  (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).im)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ offDiagPairs K, (2 * ε₁) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hci : |(U.coeff p.1 * star (U.coeff p.2)).im| ≤ 1 := by
            calc
              |(U.coeff p.1 * star (U.coeff p.2)).im|
                ≤ ‖U.coeff p.1 * star (U.coeff p.2)‖ := Complex.abs_im_le_norm _
              _ = ‖U.coeff p.1‖ * ‖U.coeff p.2‖ := by rw [norm_mul, norm_star]
              _ ≤ 1 * 1 := mul_le_mul (hcoeff_le p.1) (hcoeff_le p.2) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          exact mul_le_mul (by linarith) (hgood p hp).2 (abs_nonneg _) (by norm_num)
      _ = ((offDiagPairs K).card : ℝ) * (2 * ε₁) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((offDiagPairs K).card : ℝ) ≤ (K : ℝ) ^ 2 := by
    have h := card_offDiagPairs_le K
    exact_mod_cast (by simpa [sq] using h)
  rw [mixedQuadFormEstimator_sub_eq U hx M]
  calc
    |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ ≤ ((offDiagPairs K).card : ℝ) * (2 * ε₁) +
          ((offDiagPairs K).card : ℝ) * (2 * ε₁) := add_le_add hre_sum_le him_sum_le
    _ = ((offDiagPairs K).card : ℝ) * (4 * ε₁) := by ring
    _ ≤ (K : ℝ) ^ 2 * (4 * ε₁) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ε := by dsimp [ε₁]; field_simp [hK_pos.ne']

/-- Stronger total-measurement version of **Lemma `lem-mea`** (`main.tex:532-538`):
using the tighter `ℓ₁` weight sum `∑_{κ₁ < κ₂} 2 |α_{κ₁}| |α_{κ₂}| ≤ 1`, only
`m_each ≥ 8 log(4 K² / δ) / ε²` measurements per Hadamard test suffice, so the **total**
number of measurements across all `2 * #(offDiagPairs K) ≤ 2 K²` tests is bounded by
`2 K² * m_each = O(K² log(4 K² / δ) / ε²) ⊆ O(32 K⁴ log(4 K² / δ) / ε²)`. -/
theorem lemma_mixed_measurement_complexity_total {N K m : ℕ} (hK : 0 < K) (hm : 0 < m)
    (U : MixedQuantumOp N K) {x : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ = 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm_ge : 8 * Real.log (4 * (K : ℝ) ^ 2 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ (mixedQuadFormMeasurementMeasure U hx m).real
      {M | |mixedQuadFormEstimator U M -
        (⟪x, Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) x⟫_ℂ).re| ≤ ε} := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let ε₁ : ℝ := ε / 2
  have hε₁ : 0 < ε₁ := by positivity
  have hm_sub : 2 * Real.log (2 / (δ / (2 * (K : ℝ) ^ 2))) / ε₁ ^ 2 ≤ (m : ℝ) := by
    have hrew : 2 * Real.log (2 / (δ / (2 * (K : ℝ) ^ 2))) / ε₁ ^ 2 =
        8 * Real.log (4 * (K : ℝ) ^ 2 / δ) / ε ^ 2 := by
      dsimp [ε₁]
      have harg : 2 / (δ / (2 * (K : ℝ) ^ 2)) = 4 * (K : ℝ) ^ 2 / δ := by
        field_simp [hδ.ne', hK_pos.ne']; ring
      rw [harg]
      field_simp [hε.ne']; ring
    rwa [hrew]
  refine lemma_mixed_measurement_core hK hm U hx hε₁ hδ hm_sub fun M hgood ↦ ?_
  have hsum_pairs_le : ∑ p ∈ offDiagPairs K, 2 * (‖U.coeff p.1‖ * ‖U.coeff p.2‖) ≤ 1 := by
    have hsq : (∑ κ : Fin K, ‖U.coeff κ‖) ^ 2 ≤ 1 := by
      nlinarith [U.sum_norm_le_one, Finset.sum_nonneg fun κ (_ : κ ∈ Finset.univ) ↦
        norm_nonneg (U.coeff κ)]
    have hexpand :
        (∑ κ : Fin K, ‖U.coeff κ‖) ^ 2 =
          ∑ p : Fin K × Fin K, ‖U.coeff p.1‖ * ‖U.coeff p.2‖ := by
      rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    have hlt_le :
        ∑ p ∈ offDiagPairs K, 2 * (‖U.coeff p.1‖ * ‖U.coeff p.2‖) ≤
          ∑ p : Fin K × Fin K, ‖U.coeff p.1‖ * ‖U.coeff p.2‖ := by
      let S_lt := offDiagPairs K
      let S_gt := Finset.univ.filter fun p : Fin K × Fin K ↦ p.2 < p.1
      have hdisj : Disjoint S_lt S_gt :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
      have hgt : ∑ p ∈ S_gt, ‖U.coeff p.1‖ * ‖U.coeff p.2‖ =
          ∑ p ∈ S_lt, ‖U.coeff p.1‖ * ‖U.coeff p.2‖ := by
        refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
        · intro ⟨a, b⟩ h; simp [S_lt, offDiagPairs, (Finset.mem_filter.mp h).2]
        · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
        · intro ⟨a, b⟩ h
          exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩
        · intro ⟨a, b⟩ _; exact mul_comm _ _
      calc
        ∑ p ∈ S_lt, 2 * (‖U.coeff p.1‖ * ‖U.coeff p.2‖)
          = (∑ p ∈ S_lt, ‖U.coeff p.1‖ * ‖U.coeff p.2‖) +
              (∑ p ∈ S_gt, ‖U.coeff p.1‖ * ‖U.coeff p.2‖) := by rw [← Finset.mul_sum, hgt, two_mul]
        _ = ∑ p ∈ S_lt ∪ S_gt, ‖U.coeff p.1‖ * ‖U.coeff p.2‖ := (Finset.sum_union hdisj).symm
        _ ≤ ∑ p : Fin K × Fin K, ‖U.coeff p.1‖ * ‖U.coeff p.2‖ :=
            Finset.sum_le_univ_sum_of_nonneg fun p ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  have hre_le :
      |∑ p ∈ offDiagPairs K,
        2 * (U.coeff p.1 * star (U.coeff p.2)).re *
          (hadamardTestEstimator (M (p, false)) -
            (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
              (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).re)| ≤ ε₁ := by
    calc
      |∑ p ∈ offDiagPairs K, _|
        ≤ ∑ p ∈ offDiagPairs K,
            |2 * (U.coeff p.1 * star (U.coeff p.2)).re *
              (hadamardTestEstimator (M (p, false)) -
                (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
                  (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).re)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ offDiagPairs K, (2 * (‖U.coeff p.1‖ * ‖U.coeff p.2‖)) * ε₁ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hcr : |(U.coeff p.1 * star (U.coeff p.2)).re| ≤ ‖U.coeff p.1‖ * ‖U.coeff p.2‖ := by
            calc
              |(U.coeff p.1 * star (U.coeff p.2)).re|
                ≤ ‖U.coeff p.1 * star (U.coeff p.2)‖ := Complex.abs_re_le_norm _
              _ = ‖U.coeff p.1‖ * ‖U.coeff p.2‖ := by rw [norm_mul, norm_star]
          exact mul_le_mul (by linarith) (hgood p hp).1 (abs_nonneg _) (by positivity)
      _ = (∑ p ∈ offDiagPairs K, 2 * (‖U.coeff p.1‖ * ‖U.coeff p.2‖)) * ε₁ := by
          rw [Finset.sum_mul]
      _ ≤ 1 * ε₁ := mul_le_mul_of_nonneg_right hsum_pairs_le hε₁.le
      _ = ε₁ := one_mul _
  have him_le :
      |∑ p ∈ offDiagPairs K,
        2 * (U.coeff p.1 * star (U.coeff p.2)).im *
          (hadamardTestEstimator (M (p, true)) -
            (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
              (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).im)| ≤ ε₁ := by
    calc
      |∑ p ∈ offDiagPairs K, _|
        ≤ ∑ p ∈ offDiagPairs K,
            |2 * (U.coeff p.1 * star (U.coeff p.2)).im *
              (hadamardTestEstimator (M (p, true)) -
                (⟪x, Matrix.toEuclideanLin ((U.unitary p.1 : Matrix _ _ ℂ) *
                  (U.unitary p.2 : Matrix _ _ ℂ)ᴴ) x⟫_ℂ).im)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ offDiagPairs K, (2 * (‖U.coeff p.1‖ * ‖U.coeff p.2‖)) * ε₁ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hci : |(U.coeff p.1 * star (U.coeff p.2)).im| ≤ ‖U.coeff p.1‖ * ‖U.coeff p.2‖ := by
            calc
              |(U.coeff p.1 * star (U.coeff p.2)).im|
                ≤ ‖U.coeff p.1 * star (U.coeff p.2)‖ := Complex.abs_im_le_norm _
              _ = ‖U.coeff p.1‖ * ‖U.coeff p.2‖ := by rw [norm_mul, norm_star]
          exact mul_le_mul (by linarith) (hgood p hp).2 (abs_nonneg _) (by positivity)
      _ = (∑ p ∈ offDiagPairs K, 2 * (‖U.coeff p.1‖ * ‖U.coeff p.2‖)) * ε₁ := by
          rw [Finset.sum_mul]
      _ ≤ 1 * ε₁ := mul_le_mul_of_nonneg_right hsum_pairs_le hε₁.le
      _ = ε₁ := one_mul _
  rw [mixedQuadFormEstimator_sub_eq U hx M]
  exact (abs_sub _ _).trans ((add_le_add hre_le him_le).trans_eq (by dsimp [ε₁]; ring))

/-! ### Quantum Schatten 2-Norm Estimator & Theorem 3 (`main.tex:543-554`) -/

/-- Quantum estimator `\widehat{‖Ũ‖_{S_2}}` defined via the depth-1 sampling circuit `S(θ_i)`
(eq. (6) `\label{quantum-s2}`, `main.tex:543`). -/
noncomputable def quantumSchattenTwoEstimator {n K m : ℕ} (U : MixedQuantumOp (2 ^ n) K)
    (θ : Fin m → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin m,
    (⟪(samplingCircuit n (θ i)).run (fun _ ↦ false),
      Matrix.toEuclideanLin (matrixToQubits (U.toMatrix * U.toMatrixᴴ))
        ((samplingCircuit n (θ i)).run (fun _ ↦ false))⟫_ℂ).re) / (m : ℝ))

/-- The quantum circuit estimator (eq. (6)) coincides identically with `schattenTwoEstimator`
on `U.toMatrix`. -/
theorem quantumSchattenTwoEstimator_eq_schattenTwoEstimator {n K m : ℕ}
    (U : MixedQuantumOp (2 ^ n) K) (θ : Fin m → ℝ) :
    quantumSchattenTwoEstimator U θ = schattenTwoEstimator U.toMatrix θ := by
  rw [quantumSchattenTwoEstimator, schattenTwoEstimator_eq_sqrt_avg]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_matrixToQubits, samplingCircuit_run_zero_eq_samplingVec]

/-- **Theorem 3** (`\label{theorem3}`, `main.tex:547-554`): for any `n`-qubit mixed quantum
operation `Ũ = ∑_κ α_κ U_κ` (`∑ |α_κ| ≤ 1`), using the depth-1 sampling circuit `S(θ)` (eq. (5))
and dimension-independent sample complexity
`m > log(2/δ) / (2 ε² (max ε ‖Ũ‖_{S_2})²)` (which equals
`(log(2/δ) / (2 ε²)) * min(ε⁻², ‖Ũ‖_{S_2}⁻²)` when `Ũ ≠ 0`),
`ℙ(| \widehat{‖Ũ‖_{S_2}} - ‖Ũ‖_{S_2} | < ε) > 1 - δ`. -/
theorem theorem3_quantum_schatten_two_approximation {n K m : ℕ} (hm : 0 < m)
    (U : MixedQuantumOp (2 ^ n) K) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm_ge : Real.log (2 / δ) /
      (2 * ε ^ 2 * (max ε (normalizedSchattenNorm 2 U.toMatrix)) ^ 2) < (m : ℝ)) :
    1 - δ < (iidUniformPiMeasure m).real
      {θ | |quantumSchattenTwoEstimator U θ - normalizedSchattenNorm 2 U.toMatrix| < ε} := by
  simp_rw [quantumSchattenTwoEstimator_eq_schattenTwoEstimator]
  have hN : 0 < 2 ^ n := pow_pos (by decide) n
  have hbound : ∀ θ,
      (⟪samplingVec (2 ^ n) θ,
        Matrix.toEuclideanLin (U.toMatrix * U.toMatrixᴴ) (samplingVec (2 ^ n) θ)⟫_ℂ).re ≤ 1 :=
    fun θ ↦ (U.re_inner_mul_conjTranspose_mem_Icc (samplingVec_norm_eq_one_pow_two n θ)).2
  exact theorem2_schatten_two_approximation_explicit hN hm U.toMatrix zero_lt_one hbound hε hδ
    (by simpa using hm_ge)

/-- **Theorem 3** (`main.tex:547-551`), stated directly with the paper's
`m > (log(2/δ) / (2 ε²)) * min(ε⁻², ‖Ũ‖_{S_2}⁻²)` sample-complexity expression for nonzero `Ũ`. -/
theorem theorem3_quantum_schatten_two_approximation_min_form {n K m : ℕ} (hm : 0 < m)
    (U : MixedQuantumOp (2 ^ n) K) (hU : U.toMatrix ≠ 0) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm_ge : (Real.log (2 / δ) / (2 * ε ^ 2)) *
      min ((ε ^ 2)⁻¹) ((normalizedSchattenNorm 2 U.toMatrix ^ 2)⁻¹) < (m : ℝ)) :
    1 - δ < (iidUniformPiMeasure m).real
      {θ | |quantumSchattenTwoEstimator U θ - normalizedSchattenNorm 2 U.toMatrix| < ε} := by
  have hN : 0 < 2 ^ n := pow_pos (by decide) n
  have hs_pos : 0 < normalizedSchattenNorm 2 U.toMatrix :=
    lt_of_le_of_ne (normalizedSchattenNorm_nonneg 2 U.toMatrix)
      (Ne.symm (mt (normalizedSchattenNorm_eq_zero_iff hN (by norm_num) U.toMatrix).mp hU))
  have hmin_eq :
      min ((ε ^ 2)⁻¹) ((normalizedSchattenNorm 2 U.toMatrix ^ 2)⁻¹) =
        ((max ε (normalizedSchattenNorm 2 U.toMatrix)) ^ 2)⁻¹ := by
    rcases le_total ε (normalizedSchattenNorm 2 U.toMatrix) with hle | hle
    · rw [max_eq_right hle, min_eq_right]
      exact inv_anti₀ (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le hle 2)
    · rw [max_eq_left hle, min_eq_left]
      exact inv_anti₀ (sq_pos_of_pos hs_pos) (pow_le_pow_left₀ hs_pos.le hle 2)
  have hm_ge' : Real.log (2 / δ) /
      (2 * ε ^ 2 * (max ε (normalizedSchattenNorm 2 U.toMatrix)) ^ 2) < (m : ℝ) := by
    rw [hmin_eq] at hm_ge
    have hEq :
        (Real.log (2 / δ) / (2 * ε ^ 2)) *
          ((max ε (normalizedSchattenNorm 2 U.toMatrix)) ^ 2)⁻¹ =
        Real.log (2 / δ) / (2 * ε ^ 2 * (max ε (normalizedSchattenNorm 2 U.toMatrix)) ^ 2) := by
      rw [← div_eq_mul_inv, div_div]
    rwa [← hEq]
  exact theorem3_quantum_schatten_two_approximation hm U hε hδ hm_ge'

end Papers.arxiv_2206_11506
