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

public import Papers.arxiv_2206_11506.Similarity

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Applications to Quantum Circuit Learning and Non-Vacuity Witnesses

This module formalizes Section 6 (Algorithm 1, Table 6, central finite-difference gradient
estimation, and square-root unitary learning) of Chen, Miyahara, Bouchard, and Roychowdhury,
*Quantum Approximation of Normalized Schatten Norms and Applications to Learning*
(`arXiv:2206.11506`, `main.tex:649-698`), together with non-degenerate intended-domain joint
witnesses for the main results, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2206_11506.circuitLearningObjective`: the sample-based variational objective
  `f(ξ) = 2 - (1 / m) ∑_{i=1}^m 2 Re⟨0| S†(θ_i) V† U(ξ) S(θ_i) |0⟩` (Algorithm 1, line 8,
  `main.tex:667`).
* `Papers.arxiv_2206_11506.learningCircuit`: the Table 6 Hadamard test
  circuit (`main.tex:686-692`).
* `Papers.arxiv_2206_11506.sqrtLearningObjective`: the square-root unitary learning objective
  `U(ξ) U(ξ) ≈ V` (`main.tex:697`).

## Main results

* `Papers.arxiv_2206_11506.circuitLearningObjective_eq_sq_estimator`,
  `Papers.arxiv_2206_11506.circuitLearningObjective_nonneg`, and
  `Papers.arxiv_2206_11506.circuitLearningObjective_eq_zero_of_eq`.
* `Papers.arxiv_2206_11506.expect_circuitLearningObjective_eq_sq_normalizedSchattenTwo`:
  unbiasedness `𝔼[f(ξ)] = ‖U(ξ) - V‖_{S_2}²`.
* `Papers.arxiv_2206_11506.learningCircuit_one_sub_two_prob_one`: Table 6 circuit correctness.
* `Papers.arxiv_2206_11506.tendsto_centralDiff_deriv`: central finite-difference gradient
  convergence (`main.tex:695`).
* `Papers.arxiv_2206_11506.nondegenerate_mixedQuantumOp_witness`,
  `Papers.arxiv_2206_11506.nondegenerate_lemma3_witness`,
  `Papers.arxiv_2206_11506.nondegenerate_lemma5_witness`, and
  `Papers.arxiv_2206_11506.nondegenerate_theorem4_witness`: intended-domain non-vacuity
  witnesses.
-/

public section

namespace Papers.arxiv_2206_11506

open Matrix MeasureTheory ProbabilityTheory Cslib.Quantum
open scoped BigOperators InnerProductSpace

/-! ### Algorithm 1 Objective Function & Table 6 Circuit (`main.tex:654-697`) -/

/-- Sample-based quantum circuit learning objective from Algorithm 1, line 8 (`main.tex:667`):
`f(ξ) = 2 - (1 / m) ∑_{i=1}^m 2 Re⟨0| S†(θ_i) V† U(ξ) S(θ_i) |0⟩`. -/
noncomputable def circuitLearningObjective {n m : ℕ} {Ξ : Type*}
    (V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (U : Ξ → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (θ : Fin m → ℝ) (ξ : Ξ) : ℝ :=
  2 - (∑ i : Fin m,
    2 * (⟪(samplingCircuit n (θ i)).run (fun _ ↦ false),
      unitaryEquiv (unitaryToQubits (star V * U ξ))
        ((samplingCircuit n (θ i)).run (fun _ ↦ false))⟫_ℂ).re) / (m : ℝ)

/-- Pointwise identity for a single angle `θ`:
`2 - 2 Re⟨0| S†(θ) V† U S(θ) |0⟩ = Re⟨x(θ), (U - V)ᴴ (U - V) x(θ)⟩`. -/
theorem circuitLearning_single_eq {n : ℕ}
    (V U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (θ : ℝ) :
    2 - 2 * (⟪(samplingCircuit n θ).run (fun _ ↦ false),
      unitaryEquiv (unitaryToQubits (star V * U))
        ((samplingCircuit n θ).run (fun _ ↦ false))⟫_ℂ).re =
      (⟪samplingVec (2 ^ n) θ,
        Matrix.toEuclideanLin
          (((U : Matrix _ _ ℂ) - (V : Matrix _ _ ℂ))ᴴ *
            ((U : Matrix _ _ ℂ) - (V : Matrix _ _ ℂ)))
          (samplingVec (2 ^ n) θ)⟫_ℂ).re := by
  have hinner_eq :
      ⟪(samplingCircuit n θ).run (fun _ ↦ false),
        unitaryEquiv (unitaryToQubits (star V * U))
          ((samplingCircuit n θ).run (fun _ ↦ false))⟫_ℂ =
      ⟪samplingVec (2 ^ n) θ,
        Matrix.toEuclideanLin ((V : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ))
          (samplingVec (2 ^ n) θ)⟫_ℂ := by
    have hact :
        unitaryEquiv (unitaryToQubits (star V * U))
          ((samplingCircuit n θ).run (fun _ ↦ false)) =
        Matrix.toEuclideanLin (matrixToQubits ((V : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)))
          ((samplingCircuit n θ).run (fun _ ↦ false)) := by
      rw [unitaryEquiv_unitaryToQubits]
      simp [Matrix.star_eq_conjTranspose]
    rw [hact, inner_matrixToQubits, samplingCircuit_run_zero_eq_samplingVec]
  rw [hinner_eq]
  have hmul :
      ((U : Matrix _ _ ℂ) - (V : Matrix _ _ ℂ))ᴴ * ((U : Matrix _ _ ℂ) - (V : Matrix _ _ ℂ)) =
        2 • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
          (U : Matrix _ _ ℂ)ᴴ * (V : Matrix _ _ ℂ) -
          (V : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ) := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.mem_unitaryGroup_iff'.mp V.2]
    simp only [Matrix.star_eq_conjTranspose, two_smul]
    abel
  have hx := samplingVec_norm_eq_one_pow_two n θ
  have h1 : ⟪samplingVec (2 ^ n) θ,
      Matrix.toEuclideanLin (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        (samplingVec (2 ^ n) θ)⟫_ℂ = 1 := by
    have h1v : Matrix.toEuclideanLin (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        (samplingVec (2 ^ n) θ) = samplingVec (2 ^ n) θ := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [h1v, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hx]
    simp
  have hadj :
      ⟪samplingVec (2 ^ n) θ,
        Matrix.toEuclideanLin
          ((U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
            (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
          (samplingVec (2 ^ n) θ)⟫_ℂ =
      star ⟪samplingVec (2 ^ n) θ,
        Matrix.toEuclideanLin
          ((V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ *
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
          (samplingVec (2 ^ n) θ)⟫_ℂ := by
    let M₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := V.val
    let M₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := U.val
    have hct : (M₁ᴴ * M₂)ᴴ = M₂ᴴ * M₁ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    change ⟪samplingVec (2 ^ n) θ, Matrix.toEuclideanLin (M₂ᴴ * M₁) (samplingVec (2 ^ n) θ)⟫_ℂ =
      star ⟪samplingVec (2 ^ n) θ, Matrix.toEuclideanLin (M₁ᴴ * M₂) (samplingVec (2 ^ n) θ)⟫_ℂ
    rw [← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    exact (inner_conj_symm (𝕜 := ℂ) (Matrix.toEuclideanLin (M₁ᴴ * M₂) (samplingVec (2 ^ n) θ))
      (samplingVec (2 ^ n) θ)).symm
  rw [hmul]
  simp only [two_smul, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    inner_sub_right, inner_add_right, h1, hadj, Complex.sub_re, Complex.add_re,
    Complex.one_re, Complex.star_def, Complex.conj_re]
  ring

/-- **Algorithm 1 objective identity** (`main.tex:667, 672`): for `m > 0`,
`circuitLearningObjective V U θ ξ = Re(traceEstimator ((U ξ - V)ᴴ * (U ξ - V)) θ)`. -/
theorem circuitLearningObjective_eq_sq_estimator {n m : ℕ} (hm : 0 < m) {Ξ : Type*}
    (V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (U : Ξ → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (θ : Fin m → ℝ) (ξ : Ξ) :
    circuitLearningObjective V U θ ξ =
      (traceEstimator
        (((U ξ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
            (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))ᴴ *
          ((U ξ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
            (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))) θ).re := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  unfold circuitLearningObjective
  rw [traceEstimator_re]
  have hsum :
      (∑ i : Fin m, (⟪samplingVec (2 ^ n) (θ i),
        Matrix.toEuclideanLin
          (((U ξ : Matrix _ _ ℂ) - (V : Matrix _ _ ℂ))ᴴ *
            ((U ξ : Matrix _ _ ℂ) - (V : Matrix _ _ ℂ)))
          (samplingVec (2 ^ n) (θ i))⟫_ℂ).re) =
      (m : ℝ) * 2 -
        ∑ i : Fin m, 2 * (⟪(samplingCircuit n (θ i)).run (fun _ ↦ false),
          unitaryEquiv (unitaryToQubits (star V * U ξ))
            ((samplingCircuit n (θ i)).run (fun _ ↦ false))⟫_ℂ).re := by
    simp_rw [← circuitLearning_single_eq V (U ξ)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, sub_div, mul_div_cancel_left₀ _ hm_ne]

/-- Nonnegativity of `circuitLearningObjective` for `m > 0`. -/
theorem circuitLearningObjective_nonneg {n m : ℕ} (hm : 0 < m) {Ξ : Type*}
    (V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (U : Ξ → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (θ : Fin m → ℝ) (ξ : Ξ) :
    0 ≤ circuitLearningObjective V U θ ξ := by
  rw [circuitLearningObjective_eq_sq_estimator hm]
  let A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := (U ξ : Matrix _ _ ℂ) - (V : Matrix _ _ ℂ)
  have hct : Aᴴ * Aᴴᴴ = Aᴴ * A := by rw [Matrix.conjTranspose_conjTranspose]
  change 0 ≤ (traceEstimator (Aᴴ * A) θ).re
  rw [← hct]
  exact re_traceEstimator_mul_conjTranspose_nonneg Aᴴ θ

/-- Zero-loss optimality: when `U ξ = V`, the circuit learning objective vanishes identically. -/
theorem circuitLearningObjective_eq_zero_of_eq {n m : ℕ} (hm : 0 < m) {Ξ : Type*}
    (V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (U : Ξ → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (θ : Fin m → ℝ) {ξ : Ξ} (hUV : U ξ = V) :
    circuitLearningObjective V U θ ξ = 0 := by
  rw [circuitLearningObjective_eq_sq_estimator hm, hUV, sub_self, Matrix.mul_zero,
    traceEstimator_zero, Complex.zero_re]

/-- **Unbiasedness of the Algorithm 1 objective** (`main.tex:653, 667`):
`𝔼_{θ ∼ 𝒟^{⊗ m}}[circuitLearningObjective V U θ ξ] = ‖U(ξ) - V‖_{S_2}²`. -/
theorem expect_circuitLearningObjective_eq_sq_normalizedSchattenTwo {n m : ℕ} (hm : 0 < m)
    {Ξ : Type*} (V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (U : Ξ → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (ξ : Ξ) :
    ∫ θ, circuitLearningObjective V U θ ξ ∂iidUniformPiMeasure m =
      normalizedSchattenNorm 2
        ((U ξ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
          (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) ^ 2 := by
  let A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := (U ξ : Matrix _ _ ℂ) - (V : Matrix _ _ ℂ)
  let g : ℝ → ℝ := fun t ↦
    (⟪samplingVec (2 ^ n) t, Matrix.toEuclideanLin (Aᴴ * A) (samplingVec (2 ^ n) t)⟫_ℂ).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp ((continuous_samplingVec (2 ^ n)).inner
      ((Matrix.toEuclideanLin (Aᴴ * A)).continuous_of_finiteDimensional.comp
        (continuous_samplingVec (2 ^ n))))
  have hg_int1 : Integrable g uniformPiMeasure :=
    integrable_uniformPiMeasure_of_continuous hg_cont
  have hg_mean : ∫ t, g t ∂uniformPiMeasure = normalizedSchattenNorm 2 A ^ 2 := by
    have hint_c : Integrable (fun t ↦
        ⟪samplingVec (2 ^ n) t, Matrix.toEuclideanLin (Aᴴ * A) (samplingVec (2 ^ n) t)⟫_ℂ)
        uniformPiMeasure := by
      have hcont_c : Continuous (fun t ↦
          ⟪samplingVec (2 ^ n) t, Matrix.toEuclideanLin (Aᴴ * A) (samplingVec (2 ^ n) t)⟫_ℂ) :=
        (continuous_samplingVec (2 ^ n)).inner
          ((Matrix.toEuclideanLin (Aᴴ * A)).continuous_of_finiteDimensional.comp
            (continuous_samplingVec (2 ^ n)))
      exact integrable_uniformPiMeasure_of_continuous hcont_c
    have hre : ∫ t, g t ∂uniformPiMeasure =
        (∫ t, ⟪samplingVec (2 ^ n) t,
          Matrix.toEuclideanLin (Aᴴ * A) (samplingVec (2 ^ n) t)⟫_ℂ ∂uniformPiMeasure).re :=
      Complex.reCLM.integral_comp_comm hint_c
    rw [hre, lemma1_expect_quadForm_eq_normalizedTrace (pow_pos (by decide) n) (Aᴴ * A),
      ← Complex.ofReal_natCast, Complex.div_ofReal_re,
      normalizedSchattenNorm_two_sq_eq_re_trace_conjTranspose_mul_div]
  have heq : (fun θ : Fin m → ℝ ↦ circuitLearningObjective V U θ ξ) =
      fun θ ↦ (∑ i : Fin m, g (θ i)) / (m : ℝ) := by
    funext θ
    rw [circuitLearningObjective_eq_sq_estimator hm, traceEstimator_re]
  rw [heq, integral_div]
  have hmp (i : Fin m) :
      MeasurePreserving (Function.eval i) (iidUniformPiMeasure m) uniformPiMeasure :=
    measurePreserving_eval_iidUniformPiMeasure m i
  have hg_int_pi (i : Fin m) :
      Integrable (fun θ : Fin m → ℝ ↦ g (θ i)) (iidUniformPiMeasure m) := by
    have h1 : Integrable g (Measure.map (Function.eval i) (iidUniformPiMeasure m)) := by
      rw [(hmp i).map_eq]
      exact hg_int1
    exact (integrable_map_measure h1.aestronglyMeasurable
      (hmp i).measurable.aemeasurable).mp h1
  have hg_eval (i : Fin m) :
      ∫ θ, g (θ i) ∂iidUniformPiMeasure m = ∫ t, g t ∂uniformPiMeasure := by
    rw [← (hmp i).map_eq, integral_map (hmp i).measurable.aemeasurable
      (by rw [(hmp i).map_eq]; exact hg_cont.aestronglyMeasurable)]
  rw [integral_finsetSum _ fun i _ ↦ hg_int_pi i]
  simp_rw [hg_eval, hg_mean]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hm_ne]

/-- **Table 6 quantum circuit** (`\label{learningckt}`, `main.tex:686-692`): estimates
`Re⟨0| S†(θ) V† U S(θ) |0⟩` via a single clean control qubit. -/
noncomputable def learningCircuit {n : ℕ} (θ : ℝ)
    (V U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) : Circuit (n + 1) :=
  preparedHadamardTestReCircuit (samplingCircuit n θ) (unitaryToQubits (star V * U))

/-- **Table 6 circuit correctness** (`\label{learningckt}`, `main.tex:686-692`):
`1 - 2 Pr(1) = Re⟨0| S†(θ) V† U S(θ) |0⟩`. -/
theorem learningCircuit_one_sub_two_prob_one {n : ℕ} (θ : ℝ)
    (V U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    1 - 2 * measureProb ((learningCircuit θ V U).run (fun _ ↦ false)) (controlOneOutcomes n) =
      (⟪(samplingCircuit n θ).run (fun _ ↦ false),
        unitaryEquiv (unitaryToQubits (star V * U))
          ((samplingCircuit n θ).run (fun _ ↦ false))⟫_ℂ).re :=
  preparedHadamardTestReCircuit_one_sub_two_prob_one (samplingCircuit n θ)
    (unitaryToQubits (star V * U))

/-- **Central finite-difference derivative convergence** (`main.tex:695`):
for any differentiable `f : ℝ → ℝ` with derivative `f'` at `x`,
`(f(x + ε) - f(x - ε)) / (2 ε) → f'` as `ε → 0` (`ε ≠ 0`). -/
theorem tendsto_centralDiff_deriv {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    Filter.Tendsto (fun ε : ℝ ↦ (f (x + ε) - f (x - ε)) / (2 * ε))
      (nhdsWithin 0 ({0}ᶜ)) (nhds f') := by
  have h1 : Filter.Tendsto (fun ε : ℝ ↦ (f (x + ε) - f x) / ε)
      (nhdsWithin 0 ({0}ᶜ)) (nhds f') := by
    have h0 := hasDerivAt_iff_tendsto_slope_zero.mp hf
    simpa [div_eq_inv_mul] using h0
  have hneg_map : Filter.Tendsto (fun ε : ℝ ↦ -ε) (nhdsWithin 0 ({0}ᶜ)) (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε ⊢
      exact neg_ne_zero.mpr hε
  have h2 : Filter.Tendsto (fun ε : ℝ ↦ (f (x - ε) - f x) / (-ε))
      (nhdsWithin 0 ({0}ᶜ)) (nhds f') :=
    (h1.comp hneg_map).congr fun ε ↦ by simp [sub_eq_add_neg]
  have havg : Filter.Tendsto
      (fun ε : ℝ ↦ ((f (x + ε) - f x) / ε + (f (x - ε) - f x) / (-ε)) / 2)
      (nhdsWithin 0 ({0}ᶜ)) (nhds ((f' + f') / 2)) :=
    (h1.add h2).div_const 2
  have havg_eq : (f' + f') / 2 = f' := by ring
  rw [havg_eq] at havg
  refine havg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hne : ε ≠ 0 := by simpa using hε
  field_simp [hne]
  ring

/-- Objective for learning the square root of a unitary quantum operation `V`
using `U(ξ) U(ξ) ≈ V` (`main.tex:697`). -/
noncomputable def sqrtLearningObjective {n m : ℕ} {Ξ : Type*}
    (V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (U : Ξ → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (θ : Fin m → ℝ) (ξ : Ξ) : ℝ :=
  circuitLearningObjective V (fun η ↦ U η * U η) θ ξ

/-- Exact square-root optimality: if `U ξ * U ξ = V`, `sqrtLearningObjective` vanishes. -/
theorem sqrtLearningObjective_eq_zero_of_sq_eq {n m : ℕ} (hm : 0 < m) {Ξ : Type*}
    (V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (U : Ξ → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (θ : Fin m → ℝ) {ξ : Ξ} (hsq : U ξ * U ξ = V) :
    sqrtLearningObjective V U θ ξ = 0 :=
  circuitLearningObjective_eq_zero_of_eq hm V (fun η ↦ U η * U η) θ hsq

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witnesses -/

/-- Non-degenerate 2-qubit (`N = 4`), `K = 2` non-unitary mixed quantum operation witness:
`Ũ = (1/2) I₄ + (1/2) diag(1, -1, 1, -1) = diag(1, 0, 1, 0)`, with `0 < ‖Ũ‖_{S_2} < 1`. -/
theorem nondegenerate_mixedQuantumOp_witness :
    ∃ (U : MixedQuantumOp 4 2),
      U.toMatrix ≠ 0 ∧ U.toMatrix ≠ 1 ∧
      normalizedSchattenNorm 2 U.toMatrix = Real.sqrt (1 / 2) := by
  let d : Fin 4 → ℂ := ![1, -1, 1, -1]
  have hZ : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin 4 ↦ d i * star d i) = fun _ ↦ 1 := by
      funext i; fin_cases i <;> simp [d]
    rw [h1, Matrix.diagonal_one]
  let U : MixedQuantumOp 4 2 :=
    { coeff := ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
      unitary := ![1, ⟨Matrix.diagonal d, hZ⟩]
      sum_norm_le_one := by
        simp [Fin.sum_univ_two]
        norm_num }
  have hU_diag : U.toMatrix = Matrix.diagonal (![(1 : ℂ), 0, 1, 0]) := by
    ext i j
    rw [MixedQuantumOp.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [U, Fin.sum_univ_two, d] <;> norm_num
  refine ⟨U, ?_, ?_, ?_⟩
  · intro h0
    have := congrFun (congrFun (hU_diag.symm.trans h0) 0) 0
    simp at this
  · intro h1
    have := congrFun (congrFun (hU_diag.symm.trans h1) 1) 1
    simp at this
  · have hsq : normalizedSchattenNorm 2 U.toMatrix ^ 2 = 1 / 2 := by
      rw [normalizedSchattenNorm_two_sq_eq_re_trace_mul_conjTranspose_div, hU_diag,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      simp [Fin.sum_univ_four]
      norm_num
    rw [← hsq, Real.sqrt_sq (normalizedSchattenNorm_nonneg 2 U.toMatrix)]

/-- Non-degenerate joint witness for **Lemma 4**: distinct 1-qubit (`N = 2`) unitaries `U₁ = I₂`
and `U₂ = diag(1, e^{i/4})` satisfy all hypotheses of Lemma 4 at `ε = 1/2, δ = 1/2`, and are
pure-state `(1/2, 1/2)`-similar. -/
theorem nondegenerate_lemma3_witness :
    ∃ (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ),
      U₁ ≠ U₂ ∧
      normalizedSchattenNorm 2
          ((U₁ : Matrix (Fin 2) (Fin 2) ℂ) - (U₂ : Matrix (Fin 2) (Fin 2) ℂ)) ≤
        (1 / 2 : ℝ) / (1 + Real.sqrt (2 * (1 / (1 / 2 : ℝ) - 1))) ∧
      IsPureStateSimilar U₁ U₂ (1 / 2) (1 / 2) := by
  let U₁ : Matrix.unitaryGroup (Fin 2) ℂ := 1
  let d : Fin 2 → ℂ := fun i ↦ if i.val = 0 then 1 else Complex.exp (Complex.I * ((1 / 4 : ℝ) : ℂ))
  have hU₂_mem : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin 2 ↦ d i * star d i) = fun _ ↦ 1 := by
      funext i
      fin_cases i
      · simp [d]
      · simp only [d, one_ne_zero, ↓reduceIte, Pi.star_apply, Complex.star_def,
          Complex.mul_conj', ← Complex.ofReal_pow]
        have hnorm : ‖Complex.exp (Complex.I * ((1 / 4 : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        rw [hnorm]
        norm_num
    rw [h1, Matrix.diagonal_one]
  let U₂ : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Matrix.diagonal d, hU₂_mem⟩
  have hne : U₁ ≠ U₂ := by
    intro h
    have h11 := congrFun (congrFun (congrArg Subtype.val h) 1) 1
    simp only [U₁, U₂, OneMemClass.coe_one, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      d, Fin.val_one, one_ne_zero, ↓reduceIte] at h11
    have hre := congrArg Complex.re h11
    have hexp_re : (Complex.exp (Complex.I * ((1 / 4 : ℝ) : ℂ))).re = Real.cos (1 / 4) := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    have hcos_lt : Real.cos (1 / 4) < 1 := by
      have hpos : (0 : ℝ) < 1 / 4 := by norm_num
      have hlt : (1 / 4 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hpos.le, hlt.le⟩ hpos
      simpa using this
    rw [hexp_re, Complex.one_re] at hre
    linarith
  have hnorm_le :
      normalizedSchattenNorm 2
          ((U₁ : Matrix (Fin 2) (Fin 2) ℂ) - (U₂ : Matrix (Fin 2) (Fin 2) ℂ)) ≤
        (1 / 2 : ℝ) / (1 + Real.sqrt (2 * (1 / (1 / 2 : ℝ) - 1))) := by
    have hdiff : (U₁ : Matrix (Fin 2) (Fin 2) ℂ) - (U₂ : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal (fun i : Fin 2 ↦
          if i.val = 0 then (0 : ℂ) else 1 - Complex.exp (Complex.I * ((1 / 4 : ℝ) : ℂ))) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U₁, U₂, d]
    have hsq : normalizedSchattenNorm 2
        ((U₁ : Matrix (Fin 2) (Fin 2) ℂ) - (U₂ : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 =
        1 - Real.cos (1 / 4) := by
      rw [normalizedSchattenNorm_two_sq_eq_re_trace_mul_conjTranspose_div, hdiff,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      simp only [Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, zero_mul, Fin.val_one, one_ne_zero,
        zero_add, Pi.star_apply, Nat.cast_ofNat]
      have hexp : Complex.exp (Complex.I * ((1 / 4 : ℝ) : ℂ)) =
          (Real.cos (1 / 4) : ℂ) + (Real.sin (1 / 4) : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [hexp]
      have hsc : Real.cos (1 / 4) ^ 2 + Real.sin (1 / 4) ^ 2 = 1 := Real.cos_sq_add_sin_sq (1 / 4)
      simp only [Complex.star_def, map_sub, map_one, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, mul_neg, sub_zero, add_zero, zero_add]
      nlinarith
    have hcos_ge : 1 - 1 / 32 ≤ Real.cos (1 / 4) := by
      have hdouble : Real.cos (1 / 4 : ℝ) = 1 - 2 * Real.sin (1 / 8) ^ 2 := by
        have h1 : (1 / 4 : ℝ) = 2 * (1 / 8) := by norm_num
        rw [h1, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (1 / 8)]
      have hsin : Real.sin (1 / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := (1 / 8 : ℝ))) 2
        rwa [sq_abs, sq_abs] at this
      linarith
    have hsq_le : normalizedSchattenNorm 2
        ((U₁ : Matrix (Fin 2) (Fin 2) ℂ) - (U₂ : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 ≤
        1 / 32 := by
      linarith
    have hrhs_ge : (1 / 5 : ℝ) ≤
        (1 / 2 : ℝ) / (1 + Real.sqrt (2 * (1 / (1 / 2 : ℝ) - 1))) := by
      have h2 : 2 * (1 / (1 / 2 : ℝ) - 1) = 2 := by norm_num
      rw [h2]
      have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
        have hsq2 : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hnn := normalizedSchattenNorm_nonneg 2
      ((U₁ : Matrix (Fin 2) (Fin 2) ℂ) - (U₂ : Matrix (Fin 2) (Fin 2) ℂ))
    have hle15 : normalizedSchattenNorm 2
        ((U₁ : Matrix (Fin 2) (Fin 2) ℂ) - (U₂ : Matrix (Fin 2) (Fin 2) ℂ)) ≤ 1 / 5 := by
      nlinarith
    exact hle15.trans hrhs_ge
  exact ⟨U₁, U₂, hne, hnorm_le,
    lemma3_unitary_pureState_similar U₁ U₂ (by norm_num) (by norm_num) (by norm_num) hnorm_le⟩

/-- Non-degenerate joint witness for **Lemma 5**: distinct non-unitary mixed quantum operations
`Ũ₁ = (9/10) I₂` and `Ũ₂ = (8/10) I₂` on `N = 2` satisfy all hypotheses (including the real-radicand
guard) of Lemma 5 at `ε = 1/2, δ = 4/5`, and are mixed pure-state `(1/2, 4/5)`-similar. -/
theorem nondegenerate_lemma5_witness :
    ∃ (U₁ U₂ : MixedQuantumOp 2 1),
      U₁.toMatrix ≠ U₂.toMatrix ∧
      0 ≤ (1 / 2 : ℝ) ^ 2 -
        (1 / (4 / 5 : ℝ) - 1) * (mixedSizeParam U₁ U₂ - mixedSizeParam U₁ U₂ ^ 4) ∧
      normalizedSchattenNorm 2 (U₁.toMatrix - U₂.toMatrix) ≤
        Real.sqrt (((1 / 2 : ℝ) ^ 2 -
          (1 / (4 / 5 : ℝ) - 1) * (mixedSizeParam U₁ U₂ - mixedSizeParam U₁ U₂ ^ 4)) /
          (2 * mixedSizeParam U₁ U₂ *
            ((1 / 2 : ℝ) + (1 / (4 / 5 : ℝ) - 1) * mixedSizeParam U₁ U₂ ^ 2))) ∧
      IsMixedPureStateSimilar U₁ U₂ (1 / 2) (4 / 5) := by
  let U₁ : MixedQuantumOp 2 1 :=
    { coeff := fun _ ↦ ((9 / 10 : ℝ) : ℂ)
      unitary := fun _ ↦ 1
      sum_norm_le_one := by simp; norm_num }
  let U₂ : MixedQuantumOp 2 1 :=
    { coeff := fun _ ↦ ((8 / 10 : ℝ) : ℂ)
      unitary := fun _ ↦ 1
      sum_norm_le_one := by simp; norm_num }
  have hU₁ : U₁.toMatrix = ((9 / 10 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    rw [MixedQuantumOp.toMatrix_apply]
    simp [U₁]
  have hU₂ : U₂.toMatrix = ((8 / 10 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    rw [MixedQuantumOp.toMatrix_apply]
    simp [U₂]
  have hne : U₁.toMatrix ≠ U₂.toMatrix := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [hU₁, hU₂, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    have hre := congrArg Complex.re h00
    norm_num at hre
  have hτ : mixedSizeParam U₁ U₂ = 145 / 200 := by
    rw [mixedSizeParam_eq_avg_schatten_sq, hU₁, hU₂,
      normalizedSchattenNorm_smul (by norm_num), normalizedSchattenNorm_smul (by norm_num)]
    have h1 : normalizedSchattenNorm 2 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      normalizedSchattenNorm_two_unitary (by decide) 1
    rw [h1]
    simp only [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 10), mul_one]
    norm_num
  have hrad : 0 ≤ (1 / 2 : ℝ) ^ 2 -
      (1 / (4 / 5 : ℝ) - 1) * (mixedSizeParam U₁ U₂ - mixedSizeParam U₁ U₂ ^ 4) := by
    rw [hτ]; norm_num
  have hdiff : normalizedSchattenNorm 2 (U₁.toMatrix - U₂.toMatrix) = 1 / 10 := by
    have hsub :
        U₁.toMatrix - U₂.toMatrix = ((1 / 10 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hU₁, hU₂, ← sub_smul]
      congr 1
      norm_num
    have h1 : normalizedSchattenNorm 2 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      normalizedSchattenNorm_two_unitary (by decide) 1
    rw [hsub, normalizedSchattenNorm_smul (by norm_num), h1]
    simp only [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10), mul_one]
  have hbound : normalizedSchattenNorm 2 (U₁.toMatrix - U₂.toMatrix) ≤
      Real.sqrt (((1 / 2 : ℝ) ^ 2 -
        (1 / (4 / 5 : ℝ) - 1) * (mixedSizeParam U₁ U₂ - mixedSizeParam U₁ U₂ ^ 4)) /
        (2 * mixedSizeParam U₁ U₂ *
          ((1 / 2 : ℝ) + (1 / (4 / 5 : ℝ) - 1) * mixedSizeParam U₁ U₂ ^ 2))) := by
    rw [hdiff, hτ]
    have hsq : (1 / 10 : ℝ) ^ 2 ≤
        ((1 / 2 : ℝ) ^ 2 - (1 / (4 / 5 : ℝ) - 1) * (145 / 200 - (145 / 200 : ℝ) ^ 4)) /
        (2 * (145 / 200) * ((1 / 2 : ℝ) + (1 / (4 / 5 : ℝ) - 1) * (145 / 200 : ℝ) ^ 2)) := by
      norm_num
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num)] at hsqrt
  exact ⟨U₁, U₂, hne, hrad, hbound,
    lemma5_mixed_pureState_similar U₁ U₂ (by norm_num) (by norm_num) (by norm_num) hrad hbound⟩

/-- Non-degenerate joint witness for the repaired **Theorem 4**: distinct 1-qubit unitaries
`U₁ = I₂` and `U₂ = diag(1, e^{i/16})` (`U₁ ≠ U₂`, `‖U₁ - U₂‖_{S_2} > 0`) trigger the repaired
Theorem 4 certification criterion at `m = 240000`, `ε = 1/2`, `δ = 1/2`, `δ̂ = 1/2` for every
sample tuple `θ`, certifying `IsPureStateSimilar U₁ U₂ (1/2) (1/2)`. -/
theorem nondegenerate_theorem4_witness :
    ∃ (U₁ U₂ : Matrix.unitaryGroup (Fin (2 ^ 1)) ℂ),
      U₁ ≠ U₂ ∧
      0 < normalizedSchattenNorm 2
        ((U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
          (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) ∧
      (∀ θ : Fin 240000 → ℝ,
        schattenTwoEstimator
          ((U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
            (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) θ +
        theorem4Radius 240000 (1 / 2)
          (normalizedSchattenNorm 2
            ((U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
              (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ))) ≤
        (1 / 2 : ℝ) / (1 + Real.sqrt (2 * (1 / (1 / 2 : ℝ) - 1)))) ∧
      IsPureStateSimilar U₁ U₂ (1 / 2) (1 / 2) := by
  let U₁ : Matrix.unitaryGroup (Fin (2 ^ 1)) ℂ := 1
  let d : Fin (2 ^ 1) → ℂ := fun i ↦
    if i.val = 0 then 1 else Complex.exp (Complex.I * ((1 / 16 : ℝ) : ℂ))
  have hU₂_mem : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin (2 ^ 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin (2 ^ 1) ↦ d i * star d i) = fun _ ↦ 1 := by
      funext i
      fin_cases i
      · simp [d]
      · simp only [d, one_ne_zero, ↓reduceIte, Pi.star_apply, Complex.star_def,
          Complex.mul_conj', ← Complex.ofReal_pow]
        have hnorm : ‖Complex.exp (Complex.I * ((1 / 16 : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        rw [hnorm]
        norm_num
    rw [h1, Matrix.diagonal_one]
  let U₂ : Matrix.unitaryGroup (Fin (2 ^ 1)) ℂ := ⟨Matrix.diagonal d, hU₂_mem⟩
  have hcos_lt : Real.cos (1 / 16) < 1 := by
    have hpos : (0 : ℝ) < 1 / 16 := by norm_num
    have hlt : (1 / 16 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hpos.le, hlt.le⟩ hpos
  have hne : U₁ ≠ U₂ := by
    intro h
    have h11 := congrFun (congrFun (congrArg Subtype.val h) 1) 1
    simp only [U₁, U₂, OneMemClass.coe_one, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      d, Fin.val_one, one_ne_zero, ↓reduceIte] at h11
    have hre := congrArg Complex.re h11
    have hexp_re : (Complex.exp (Complex.I * ((1 / 16 : ℝ) : ℂ))).re = Real.cos (1 / 16) := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    rw [hexp_re, Complex.one_re] at hre
    linarith
  have hdiff : (U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
      (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) =
      Matrix.diagonal (fun i : Fin (2 ^ 1) ↦
        if i.val = 0 then (0 : ℂ) else 1 - Complex.exp (Complex.I * ((1 / 16 : ℝ) : ℂ))) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U₁, U₂, d]
  have hnorm_entry_sq :
      ‖(1 : ℂ) - Complex.exp (Complex.I * ((1 / 16 : ℝ) : ℂ))‖ ^ 2 =
        2 * (1 - Real.cos (1 / 16)) := by
    have hexp : Complex.exp (Complex.I * ((1 / 16 : ℝ) : ℂ)) =
        (Real.cos (1 / 16) : ℂ) + (Real.sin (1 / 16) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp, Complex.sq_norm, Complex.normSq_apply]
    have hsc := Real.cos_sq_add_sin_sq (1 / 16)
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    nlinarith
  have hcos_ge : 1 - 1 / 512 ≤ Real.cos (1 / 16) := by
    have hdouble : Real.cos (1 / 16 : ℝ) = 1 - 2 * Real.sin (1 / 32) ^ 2 := by
      have h1 : (1 / 16 : ℝ) = 2 * (1 / 32) := by norm_num
      rw [h1, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (1 / 32)]
    have hsin : Real.sin (1 / 32) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := (1 / 32 : ℝ))) 2
      rwa [sq_abs, sq_abs] at this
    linarith
  have hs_pos :
      0 < normalizedSchattenNorm 2
        ((U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
          (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) := by
    have hnn := normalizedSchattenNorm_nonneg 2
      ((U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) - (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ))
    have hne_mat : (U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
        (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) ≠ 0 := by
      intro h0
      exact hne (Subtype.ext (sub_eq_zero.mp h0))
    have hs_ne : normalizedSchattenNorm 2
        ((U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
          (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) ≠ 0 :=
      fun h0 ↦ hne_mat ((normalizedSchattenNorm_eq_zero_iff (by decide) (by norm_num) _).mp h0)
    exact lt_of_le_of_ne hnn hs_ne.symm
  have hest_le (θ : Fin 240000 → ℝ) :
      schattenTwoEstimator
        ((U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
          (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) θ ≤ 1 / 16 := by
    let D : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ :=
      (U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) - (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
    have hterm (t : ℝ) :
        (⟪samplingVec (2 ^ 1) t, Matrix.toEuclideanLin (D * Dᴴ) (samplingVec (2 ^ 1) t)⟫_ℂ).re ≤
          1 / 256 := by
      rw [quadForm_mul_conjTranspose_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
      have hvec : ‖Matrix.toEuclideanLin Dᴴ (samplingVec (2 ^ 1) t)‖ ^ 2 =
          ‖(1 : ℂ) - Complex.exp (Complex.I * ((1 / 16 : ℝ) : ℂ))‖ ^ 2 *
            ‖(samplingVec (2 ^ 1) t).ofLp 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        change (∑ i : Fin 2, ‖(Matrix.toEuclideanLin Dᴴ (samplingVec (2 ^ 1) t)).ofLp i‖ ^ 2) = _
        rw [Fin.sum_univ_two]
        have hD : D = Matrix.diagonal (fun i : Fin (2 ^ 1) ↦
            if i.val = 0 then (0 : ℂ)
            else 1 - Complex.exp (Complex.I * ((1 / 16 : ℝ) : ℂ))) := hdiff
        have h0 : (Matrix.toEuclideanLin Dᴴ (samplingVec (2 ^ 1) t)).ofLp 0 = 0 := by
          simp only [hD, Matrix.diagonal_conjTranspose, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec_diagonal, Pi.star_apply, Fin.val_zero, ↓reduceIte, star_zero, zero_mul]
        have h1 : (Matrix.toEuclideanLin Dᴴ (samplingVec (2 ^ 1) t)).ofLp 1 =
            star ((1 : ℂ) - Complex.exp (Complex.I * ((1 / 16 : ℝ) : ℂ))) *
              (samplingVec (2 ^ 1) t).ofLp 1 := by
          simp only [hD, Matrix.diagonal_conjTranspose, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec_diagonal, Pi.star_apply, Fin.val_one, one_ne_zero, ↓reduceIte]
        rw [h0, h1, norm_zero, zero_pow (by decide), zero_add, norm_mul, norm_star, mul_pow]
      have hx1 : ‖(samplingVec (2 ^ 1) t).ofLp 1‖ ^ 2 ≤ 1 := by
        have hsum : ‖samplingVec (2 ^ 1) t‖ ^ 2 = 1 := samplingVec_norm_sq_eq_one_pow_two 1 t
        rw [EuclideanSpace.norm_sq_eq] at hsum
        change (∑ i : Fin 2, ‖(samplingVec (2 ^ 1) t).ofLp i‖ ^ 2) = 1 at hsum
        rw [Fin.sum_univ_two] at hsum
        nlinarith [sq_nonneg ‖(samplingVec (2 ^ 1) t).ofLp 0‖]
      rw [hvec, hnorm_entry_sq]
      nlinarith [sq_nonneg ‖(samplingVec (2 ^ 1) t).ofLp 1‖]
    rw [schattenTwoEstimator_eq_sqrt_avg]
    have havg : (∑ i : Fin 240000,
        (⟪samplingVec (2 ^ 1) (θ i),
          Matrix.toEuclideanLin (D * Dᴴ) (samplingVec (2 ^ 1) (θ i))⟫_ℂ).re) / (240000 : ℝ) ≤
        1 / 256 := by
      have hsum : ∑ i : Fin 240000,
          (⟪samplingVec (2 ^ 1) (θ i),
            Matrix.toEuclideanLin (D * Dᴴ) (samplingVec (2 ^ 1) (θ i))⟫_ℂ).re ≤
          ∑ _i : Fin 240000, (1 / 256 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hterm (θ i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hdiv := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 240000)
      simpa using hdiv
    have hsq := Real.sqrt_le_sqrt havg
    have h16 : Real.sqrt (1 / 256 : ℝ) = 1 / 16 := by
      rw [show (1 / 256 : ℝ) = (1 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact hsq.trans_eq h16
  have hrad_le :
      theorem4Radius 240000 (1 / 2)
        (normalizedSchattenNorm 2
          ((U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
            (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ))) ≤ 1 / 10 := by
    refine (theorem4Radius_le_fourth_root 240000 (1 / 2) _).trans ?_
    have h2 : (2 : ℝ) / (1 / 2) = 4 := by norm_num
    rw [h2]
    have hlog_le : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlog_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hbase : 8 * Real.log 4 / (240000 : ℝ) ≤ (1 / 10 : ℝ) ^ (4 : ℝ) := by
      norm_num
      linarith
    calc
      (8 * Real.log 4 / (240000 : ℝ)) ^ (1 / 4 : ℝ)
        ≤ ((1 / 10 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = (1 / 10 : ℝ) ^ ((4 : ℝ) * (1 / 4 : ℝ)) :=
          (Real.rpow_mul (by norm_num) _ _).symm
      _ = 1 / 10 := by norm_num
  have hrhs_ge : (1 / 5 : ℝ) ≤
      (1 / 2 : ℝ) / (1 + Real.sqrt (2 * (1 / (1 / 2 : ℝ) - 1))) := by
    have h2 : 2 * (1 / (1 / 2 : ℝ) - 1) = 2 := by norm_num
    rw [h2]
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hall (θ : Fin 240000 → ℝ) :
      schattenTwoEstimator
        ((U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
          (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) θ +
      theorem4Radius 240000 (1 / 2)
        (normalizedSchattenNorm 2
          ((U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
            (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ))) ≤
      (1 / 2 : ℝ) / (1 + Real.sqrt (2 * (1 / (1 / 2 : ℝ) - 1))) := by
    linarith [hest_le θ, hrad_le, hrhs_ge]
  have hcert := theorem4_similarity_certification (n := 1) (m := 240000) (by decide)
    U₁ U₂ (ε := 1 / 2) (δ := 1 / 2) (δhat := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsim : IsPureStateSimilar U₁ U₂ (1 / 2) (1 / 2) := by
    by_contra hnot
    have hemp :
        {θ : Fin 240000 → ℝ |
          schattenTwoEstimator
              ((U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
                (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) θ +
            theorem4Radius 240000 (1 / 2)
              (normalizedSchattenNorm 2
                ((U₁ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) -
                  (U₂ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ))) ≤
            (1 / 2 : ℝ) / (1 + Real.sqrt (2 * (1 / (1 / 2 : ℝ) - 1))) →
          IsPureStateSimilar U₁ U₂ (1 / 2) (1 / 2)} = ∅ := by
      ext θ
      exact ⟨fun h ↦ hnot (h (hall θ)), False.elim⟩
    rw [hemp, measureReal_empty] at hcert
    norm_num at hcert
  exact ⟨U₁, U₂, hne, hs_pos, hall, hsim⟩

end Papers.arxiv_2206_11506
