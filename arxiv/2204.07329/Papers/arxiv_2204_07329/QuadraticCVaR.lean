module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Risk-Aware Stability,
   Ultimate Boundedness, and Positive Invariance", arXiv:2204.07329 (v2),
   https://arxiv.org/abs/2204.07329, DOI: https://doi.org/10.1109/TAC.2023.3301817. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Papers.arxiv_2204_07329.Preliminaries
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Worst-Case CVaR Bounds for Quadratic Losses under Second-Order Moment Ambiguity

Formalization of Lemma 2.3 of Masako Kishida, *"Risk-Aware Stability, Ultimate Boundedness, and
Positive Invariance"* (`arXiv:2204.07329v2`).

## Main declarations

- `Papers.arxiv_2204_07329.integral_quadratic_loss_of_mem_momentAmbiguitySet` and
  `Papers.arxiv_2204_07329.integrable_quadratic_loss_of_mem_momentAmbiguitySet`: Exact
  expectation and integrability of shifted quadratic losses under zero-mean second-order moment
  ambiguity.
- `Papers.arxiv_2204_07329.worstCaseCVaR_zero_mean_quadratic_bounds` and
  `Papers.arxiv_2204_07329.worstCaseCVaR_zero_mean_quadratic_eq`: Upper and lower bounds and
  exact closed form for worst-case CVaR of quadratic losses (`Lemma 2.3`,
  `lem:CVaR_zero_mean_bound`).
- `Papers.arxiv_2204_07329.momentAmbiguitySet_nonempty`: Nonemptiness of
  `MomentAmbiguitySet 0 Sigma` for any positive semidefinite `Sigma`.

## Source correspondence

- Lemma 2.3 (`root2.tex:180-192`, `lem:CVaR_zero_mean_bound`):
  `worstCaseCVaR_zero_mean_quadratic_bounds`, `worstCaseCVaR_zero_mean_quadratic_eq`.

## Formalization Notes

In `Lemma 2.3` (`root2.tex:181`), the shift vector `b` for `L(\xi) = \|A\xi + b\|^2 + c` with
`A \in \mathbb{R}^{m \times n}` is printed as `b \in \mathbb{R}^n` instead of `b \in \mathbb{R}^m`;
we use the dimensionally well-typed `b : EuclideanSpace ℝ (Fin m)`.
-/

open MeasureTheory
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2204_07329

public section

/-! ### 1. Quadratic Loss Moments under `MomentAmbiguitySet` -/

private lemma toEuclideanLin_apply_ofLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (A.toEuclideanLin x).ofLp i = ∑ j : Fin n, A i j * x.ofLp j :=
  rfl

private lemma continuous_euclideanSpace_apply {n : ℕ} (j : Fin n) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp j) :=
  (continuous_apply j).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).continuous

private lemma integrable_sum_of_mem {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_of_mem {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_of_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finset_sum_measure_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (μ : ι → Measure Ω) (E : Set Ω) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, add_apply, ih]

private lemma integrable_finset_sum_measure_of_mem {Ω ι : Type*} [MeasurableSpace Ω]
    {s : Finset ι} {μ : ι → Measure Ω} {g : Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable g (μ i)) :
    Integrable g (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure_of_mem {Ω ι : Type*} [MeasurableSpace Ω]
    {s : Finset ι} {μ : ι → Measure Ω} {g : Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable g (μ i)) :
    (∫ ω, g ω ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫ ω, g ω ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add_measure (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_measure_of_mem fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Exact expectation of a shifted quadratic loss `\|A \xi + b\|^2 + c` under any distribution
`P ∈ MomentAmbiguitySet 0 Sigma`. -/
theorem integral_quadratic_loss_of_mem_momentAmbiguitySet {m n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ MomentAmbiguitySet 0 Sigma)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    (∫ ξ, (‖A.toEuclideanLin ξ + b‖ ^ 2 + c) ∂P) =
      (Sigma * Aᵀ * A).trace + ‖b‖ ^ 2 + c := by
  rw [mem_momentAmbiguitySet_iff] at hP
  obtain ⟨hprob, hsq, hmean, hcov⟩ := hP
  have hcoord_int : ∀ j : Fin n, Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp j) P := by
    intro j
    have hdom : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ.ofLp j‖ ≤ 1 + ‖ξ‖ ^ 2 := by
      intro ξ
      have hj : |ξ.ofLp j| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (ξ.ofLp j)]
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hsq) ?_
      (Filter.Eventually.of_forall hdom)
    exact (continuous_euclideanSpace_apply j).aestronglyMeasurable
  have hprod_int : ∀ j k : Fin n,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp j * ξ.ofLp k) P := by
    intro j k
    have hdom : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ.ofLp j * ξ.ofLp k‖ ≤ ‖ξ‖ ^ 2 := by
      intro ξ
      rw [Real.norm_eq_abs, abs_mul]
      have hj : |ξ.ofLp j| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
      have hk : |ξ.ofLp k| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ k
      nlinarith [abs_nonneg (ξ.ofLp j), abs_nonneg (ξ.ofLp k)]
    refine Integrable.mono' hsq ?_ (Filter.Eventually.of_forall hdom)
    exact ((continuous_euclideanSpace_apply j).mul
      (continuous_euclideanSpace_apply k)).aestronglyMeasurable
  let f1 : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    ∑ j : Fin n, ∑ k : Fin n, (Aᵀ * A) j k * (ξ.ofLp j * ξ.ofLp k)
  let f2 : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    ∑ j : Fin n, (2 * ∑ i : Fin m, b.ofLp i * A i j) * ξ.ofLp j
  let f3 : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ ‖b‖ ^ 2 + c
  have hexpand : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖A.toEuclideanLin ξ + b‖ ^ 2 + c) =
      (f1 + f2) + f3 := by
    ext ξ
    simp only [Pi.add_apply, f1, f2, f3]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.add_apply, toEuclideanLin_apply_ofLp,
      Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : ∑ x : Fin m, ((∑ x_1 : Fin n, A x x_1 * ξ.ofLp x_1) + b.ofLp x) ^ 2 =
        ((∑ x : Fin m, (∑ x_1 : Fin n, A x x_1 * ξ.ofLp x_1) ^ 2) +
         (∑ x : Fin m, 2 * b.ofLp x * (∑ x_1 : Fin n, A x x_1 * ξ.ofLp x_1))) +
        ∑ x : Fin m, b.ofLp x ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1]
    have hq : ∑ x : Fin m, (∑ x_1 : Fin n, A x x_1 * ξ.ofLp x_1) ^ 2 =
        ∑ j : Fin n, ∑ k : Fin n, (∑ i : Fin m, A i j * A i k) * (ξ.ofLp j * ξ.ofLp k) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hl : ∑ x : Fin m, 2 * b.ofLp x * (∑ x_1 : Fin n, A x x_1 * ξ.ofLp x_1) =
        ∑ j : Fin n, (2 * ∑ i : Fin m, b.ofLp i * A i j) * ξ.ofLp j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hq, hl]
    ring
  have hint_term1 : Integrable f1 P :=
    integrable_sum_of_mem Finset.univ fun j _ ↦
      integrable_sum_of_mem Finset.univ fun k _ ↦ (hprod_int j k).const_mul _
  have hint_term2 : Integrable f2 P :=
    integrable_sum_of_mem Finset.univ fun j _ ↦ (hcoord_int j).const_mul _
  have hf1_int : ∫ ξ, f1 ξ ∂P = (Sigma * Aᵀ * A).trace := by
    rw [integral_sum_of_mem
      (f := fun (j : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) ↦
        ∑ k : Fin n, (Aᵀ * A) j k * (ξ.ofLp j * ξ.ofLp k))
      Finset.univ fun j _ ↦
        integrable_sum_of_mem Finset.univ fun k _ ↦ (hprod_int j k).const_mul _]
    have hinner : ∀ j : Fin n,
        (∫ ξ : EuclideanSpace ℝ (Fin n),
          ∑ k : Fin n, (Aᵀ * A) j k * (ξ.ofLp j * ξ.ofLp k) ∂P) =
        ∑ k : Fin n, (Aᵀ * A) j k * Sigma j k := by
      intro j
      rw [integral_sum_of_mem
        (f := fun (k : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) ↦
          (Aᵀ * A) j k * (ξ.ofLp j * ξ.ofLp k))
        Finset.univ fun k _ ↦ (hprod_int j k).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]
      have h := hcov j k
      simp only [PiLp.zero_apply, sub_zero] at h
      rw [h]
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.transpose_apply]
    ring
  have hf2_int : ∫ ξ, f2 ξ ∂P = 0 := by
    rw [integral_sum_of_mem
      (f := fun (j : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) ↦
        (2 * ∑ i : Fin m, b.ofLp i * A i j) * ξ.ofLp j)
      Finset.univ fun j _ ↦ (hcoord_int j).const_mul _]
    have hzero : ∀ j : Fin n,
        (∫ ξ : EuclideanSpace ℝ (Fin n),
          (2 * ∑ i : Fin m, b.ofLp i * A i j) * ξ.ofLp j ∂P) = 0 := by
      intro j
      rw [integral_const_mul, hmean j, PiLp.zero_apply, mul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hzero j, Finset.sum_const_zero]
  have hf3_int : ∫ ξ, f3 ξ ∂P = ‖b‖ ^ 2 + c := by
    simp only [f3, integral_const, probReal_univ, one_smul]
  have hsplit : ∫ ξ, (f1 + f2 + f3) ξ ∂P = (∫ ξ, f1 ξ ∂P) + (∫ ξ, f2 ξ ∂P) + ∫ ξ, f3 ξ ∂P := by
    have h12 : (∫ ξ, (f1 + f2 + f3) ξ ∂P) = (∫ ξ, (f1 + f2) ξ ∂P) + ∫ ξ, f3 ξ ∂P :=
      integral_add (hint_term1.add hint_term2) (integrable_const _)
    have h1_2 : (∫ ξ, (f1 + f2) ξ ∂P) = (∫ ξ, f1 ξ ∂P) + ∫ ξ, f2 ξ ∂P :=
      integral_add hint_term1 hint_term2
    linarith
  rw [hexpand, hsplit, hf1_int, hf2_int, hf3_int]
  ring

/-- Integrability of `\|A \xi + b\|^2 + c` under any `P ∈ MomentAmbiguitySet 0 Sigma`. -/
theorem integrable_quadratic_loss_of_mem_momentAmbiguitySet {m n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ MomentAmbiguitySet 0 Sigma)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    Integrable (fun ξ ↦ ‖A.toEuclideanLin ξ + b‖ ^ 2 + c) P := by
  rw [mem_momentAmbiguitySet_iff] at hP
  obtain ⟨_, hsq, _, _⟩ := hP
  have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖A.toEuclideanLin ξ + b‖ ^ 2 + c := by
    fun_prop
  have hdom : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖‖A.toEuclideanLin ξ + b‖ ^ 2 + c‖ ≤
        2 * Matrix.spectralNorm A ^ 2 * ‖ξ‖ ^ 2 + (2 * ‖b‖ ^ 2 + |c|) := by
    intro ξ
    have h1 : ‖A.toEuclideanLin ξ + b‖ ≤ Matrix.spectralNorm A * ‖ξ‖ + ‖b‖ :=
      (norm_add_le _ _).trans (add_le_add_left (Matrix.norm_toEuclideanLin_le_spectralNorm A ξ) _)
    have h2 : ‖A.toEuclideanLin ξ + b‖ ^ 2 ≤
        2 * Matrix.spectralNorm A ^ 2 * ‖ξ‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      have hsq1 : ‖A.toEuclideanLin ξ + b‖ ^ 2 ≤ (Matrix.spectralNorm A * ‖ξ‖ + ‖b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (Matrix.spectralNorm A * ‖ξ‖ - ‖b‖)]
    rw [Real.norm_eq_abs]
    have habs : |‖A.toEuclideanLin ξ + b‖ ^ 2 + c| ≤ ‖A.toEuclideanLin ξ + b‖ ^ 2 + |c| :=
      (abs_add_le _ _).trans (add_le_add_left (by rw [abs_of_nonneg (sq_nonneg _)]) _)
    linarith
  exact Integrable.mono' ((hsq.const_mul _).add (integrable_const _))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall hdom)

/-! ### 2. Extremal Distribution and Worst-Case CVaR Bounds (`Lemma 2.3`) -/

/-- Explicit discrete distribution in `MomentAmbiguitySet 0 Sigma` supported on `0` and scaled
eigenvectors `\pm \sqrt{n / \varepsilon \cdot \lambda_k} u_k`, achieving the exact lower bound
of `Lemma 2.3` (`lem:CVaR_zero_mean_bound`). -/
private noncomputable def extremalDiscreteMeasure {n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  if _hn : n = 0 then
    Measure.dirac 0
  else
    let U : Matrix (Fin n) (Fin n) ℝ := (hSigma.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let v : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
      WithLp.toLp 2 (fun i ↦ Real.sqrt ((n : ℝ) / ε * hSigma.1.eigenvalues k) * U i k)
    ENNReal.ofReal (1 - ε) • Measure.dirac 0 +
      ∑ k : Fin n,
        (ENNReal.ofReal (ε / (2 * (n : ℝ))) • Measure.dirac (v k) +
         ENNReal.ofReal (ε / (2 * (n : ℝ))) • Measure.dirac (-v k))

private lemma extremalDiscreteMeasure_mem_and_cvar_ge {m n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    extremalDiscreteMeasure hSigma ε ∈ MomentAmbiguitySet 0 Sigma ∧
      c + ‖b‖ ^ 2 + ε⁻¹ * (Sigma * Aᵀ * A).trace ≤
        cvar (extremalDiscreteMeasure hSigma ε) ε (fun ξ ↦ ‖A.toEuclideanLin ξ + b‖ ^ 2 + c) := by
  by_cases hn : n = 0
  · subst hn
    have hP0 : extremalDiscreteMeasure hSigma ε = Measure.dirac (0 : EuclideanSpace ℝ (Fin 0)) :=
      dite_eq_left rfl
    rw [hP0, mem_momentAmbiguitySet_iff]
    have hsq0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 0) ↦ ‖ξ‖ ^ 2) (Measure.dirac 0) := by
      simp
    refine ⟨⟨inferInstance, hsq0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, ?_⟩
    have htrace0 : (Sigma * Aᵀ * A).trace = 0 := by simp [Matrix.trace]
    rw [htrace0, mul_zero, add_zero]
    have hcvar0 : cvar (Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))) ε
        (fun ξ ↦ ‖A.toEuclideanLin ξ + b‖ ^ 2 + c) = ‖b‖ ^ 2 + c := by
      have hint0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 0) ↦ ‖A.toEuclideanLin ξ + b‖ ^ 2 + c)
          (Measure.dirac 0) := integrable_dirac (by simp)
      have h := integral_le_cvar hint0 hε
      have h2 := cvar_le_obj hint0 hε (‖b‖ ^ 2 + c)
      rw [integral_dirac] at h h2
      simp only [map_zero, zero_add, sub_self, max_self, mul_zero, add_zero] at h h2
      linarith
    linarith
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    set U : Matrix (Fin n) (Fin n) ℝ := (hSigma.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    set lam : Fin n → ℝ := fun k ↦ Real.sqrt ((n : ℝ) / ε * hSigma.1.eigenvalues k)
    set v : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (fun i ↦ lam k * U i k)
    set w0 : ℝ := 1 - ε
    set wk : ℝ := ε / (2 * (n : ℝ))
    have hw0_nonneg : 0 ≤ w0 := sub_nonneg.mpr hε.2.le
    have hwk_nonneg : 0 ≤ wk := div_nonneg hε.1.le (by positivity)
    have hP_eq : extremalDiscreteMeasure hSigma ε =
        ENNReal.ofReal w0 • Measure.dirac 0 +
          ∑ k : Fin n, (ENNReal.ofReal wk • Measure.dirac (v k) +
            ENNReal.ofReal wk • Measure.dirac (-v k)) := dite_eq_right hn
    have hsum_w : w0 + ∑ _k : Fin n, (wk + wk) = 1 := by
      simp only [w0, wk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have hprob : IsProbabilityMeasure (extremalDiscreteMeasure hSigma ε) := by
      refine ⟨?_⟩
      rw [hP_eq, add_apply, finset_sum_measure_apply]
      simp only [smul_apply, add_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one, ← ENNReal.ofReal_add hwk_nonneg hwk_nonneg]
      rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
          (fun _ _ ↦ add_nonneg hwk_nonneg hwk_nonneg),
        ← ENNReal.ofReal_add hw0_nonneg
          (Finset.sum_nonneg fun _ _ ↦ add_nonneg hwk_nonneg hwk_nonneg),
        hsum_w, ENNReal.ofReal_one]
    have hint_formula : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
        (∫ ξ, g ξ ∂extremalDiscreteMeasure hSigma ε) =
          w0 * g 0 + ∑ k : Fin n, (wk * g (v k) + wk * g (-v k)) := by
      intro g
      have hterm_int : ∀ k : Fin n,
          Integrable g (ENNReal.ofReal wk • Measure.dirac (v k) +
            ENNReal.ofReal wk • Measure.dirac (-v k)) := fun k ↦
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
          ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      rw [hP_eq, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        (integrable_finset_sum_measure_of_mem fun k _ ↦ hterm_int k),
        integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal hw0_nonneg]
      congr 1
      rw [integral_finset_sum_measure_of_mem fun k _ ↦ hterm_int k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hwk_nonneg]
    have hsq_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2)
        (extremalDiscreteMeasure hSigma ε) := by
      rw [hP_eq]
      exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
        (integrable_finset_sum_measure_of_mem fun k _ ↦
          ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
            ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top))
    have hmean : ∀ i : Fin n, (∫ ξ, ξ.ofLp i ∂extremalDiscreteMeasure hSigma ε) = 0 := by
      intro i
      rw [hint_formula]
      simp [v]
    have hspec : Sigma = U * Matrix.diagonal (hSigma.1.eigenvalues) * Uᵀ := by
      have hs := hSigma.1.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hs
    have hlam_sq : ∀ k : Fin n, 2 * wk * lam k ^ 2 = hSigma.1.eigenvalues k := by
      intro k
      have hsq : lam k ^ 2 = (n : ℝ) / ε * hSigma.1.eigenvalues k :=
        Real.sq_sqrt (mul_nonneg (div_nonneg hn_pos.le hε.1.le) (hSigma.eigenvalues_nonneg k))
      rw [hsq]
      simp only [wk]
      field_simp
      exact mul_div_cancel_left₀ _ hε.1.ne'
    have hcov : ∀ i j : Fin n,
        (∫ ξ, (ξ.ofLp i - (0 : EuclideanSpace ℝ (Fin n)).ofLp i) *
          (ξ.ofLp j - (0 : EuclideanSpace ℝ (Fin n)).ofLp j) ∂extremalDiscreteMeasure hSigma ε) =
          Sigma i j := by
      intro i j
      simp only [PiLp.zero_apply, sub_zero]
      rw [hint_formula]
      have hv_coord : ∀ k : Fin n, (v k).ofLp i = lam k * U i k := fun _ ↦ rfl
      have hv_coord_j : ∀ k : Fin n, (v k).ofLp j = lam k * U j k := fun _ ↦ rfl
      have hneg_coord : ∀ k : Fin n, (-v k).ofLp i = -(lam k * U i k) := fun _ ↦ rfl
      have hneg_coord_j : ∀ k : Fin n, (-v k).ofLp j = -(lam k * U j k) := fun _ ↦ rfl
      simp only [hv_coord, hv_coord_j, hneg_coord, hneg_coord_j, neg_mul, mul_neg, neg_neg]
      have h0 : w0 * ((0 : EuclideanSpace ℝ (Fin n)).ofLp i *
          (0 : EuclideanSpace ℝ (Fin n)).ofLp j) = 0 := by simp
      rw [h0, zero_add]
      have hterm : ∀ k : Fin n,
          wk * (lam k * U i k * (lam k * U j k)) +
          wk * (lam k * U i k * (lam k * U j k)) =
            U i k * (hSigma.1.eigenvalues k * U j k) := by
        intro k
        have h1 : wk * (lam k * U i k * (lam k * U j k)) +
            wk * (lam k * U i k * (lam k * U j k)) =
            (2 * wk * lam k ^ 2) * U i k * U j k := by ring
        rw [h1, hlam_sq k]
        ring
      simp_rw [hterm]
      have hspec_ij : Sigma i j = (U * Matrix.diagonal (hSigma.1.eigenvalues) * Uᵀ) i j :=
        congrFun (congrFun hspec i) j
      rw [hspec_ij]
      simp [Matrix.mul_apply, Matrix.diagonal, mul_assoc]
    have hmem : extremalDiscreteMeasure hSigma ε ∈ MomentAmbiguitySet 0 Sigma := by
      rw [mem_momentAmbiguitySet_iff]
      exact ⟨hprob, hsq_int, hmean, hcov⟩
    refine ⟨hmem, ?_⟩
    have hε_pos : 0 < ε := hε.1
    have hε_inv_pos : 0 < ε⁻¹ := inv_pos.mpr hε_pos
    have hsym_pair : ∀ k : Fin n,
        (‖A.toEuclideanLin (v k) + b‖ ^ 2 + c) +
        (‖A.toEuclideanLin (-v k) + b‖ ^ 2 + c) =
          2 * ‖A.toEuclideanLin (v k)‖ ^ 2 + 2 * ‖b‖ ^ 2 + 2 * c := by
      intro k
      rw [map_neg, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.neg_apply]
      have hsum : ∑ i : Fin m,
          (((A.toEuclideanLin (v k)).ofLp i + b.ofLp i) ^ 2 +
            (-(A.toEuclideanLin (v k)).ofLp i + b.ofLp i) ^ 2) =
          2 * ∑ i : Fin m, (A.toEuclideanLin (v k)).ofLp i ^ 2 + 2 * ∑ i : Fin m, b.ofLp i ^ 2 := by
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hadd_c :
          (∑ i : Fin m, ((A.toEuclideanLin (v k)).ofLp i + b.ofLp i) ^ 2) + c +
            ((∑ i : Fin m, (-(A.toEuclideanLin (v k)).ofLp i + b.ofLp i) ^ 2) + c) =
          ∑ i : Fin m,
            (((A.toEuclideanLin (v k)).ofLp i + b.ofLp i) ^ 2 +
              (-(A.toEuclideanLin (v k)).ofLp i + b.ofLp i) ^ 2) + 2 * c := by
        rw [Finset.sum_add_distrib]
        ring
      rw [hadd_c, hsum]
    have hquad_sum : ∑ k : Fin n, (2 * wk) * ‖A.toEuclideanLin (v k)‖ ^ 2 =
        (Sigma * Aᵀ * A).trace := by
      have hterm : ∀ k : Fin n,
          (2 * wk) * ‖A.toEuclideanLin (v k)‖ ^ 2 =
            hSigma.1.eigenvalues k * ∑ i : Fin n, ∑ j : Fin n, U i k * (Aᵀ * A) i j * U j k := by
        intro k
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, toEuclideanLin_apply_ofLp,
          Matrix.mul_apply, Matrix.transpose_apply]
        have hv_eq : ∀ i : Fin n, (v k).ofLp i = lam k * U i k := fun _ ↦ rfl
        simp_rw [hv_eq]
        have h1 : ∑ l : Fin m, (∑ i : Fin n, A l i * (lam k * U i k)) ^ 2 =
            lam k ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
              U i k * (∑ l : Fin m, A l i * A l j) * U j k := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
        rw [h1, ← mul_assoc, hlam_sq k]
      have hterm' : ∀ k : Fin n,
          (2 * wk) * ‖A.toEuclideanLin (v k)‖ ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin m,
              hSigma.1.eigenvalues k * (U i k * (A l i * A l j) * U j k) := by
        intro k
        rw [hterm k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hat : (Aᵀ * A) i j = ∑ l : Fin m, A l i * A l j := by
          rw [Matrix.mul_apply]
          rfl
        rw [hat, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm' k]
      have hspec_tr : (Sigma * Aᵀ * A).trace =
          (U * Matrix.diagonal (hSigma.1.eigenvalues) * Uᵀ * Aᵀ * A).trace :=
        congrArg (fun M ↦ (M * Aᵀ * A).trace) hspec
      rw [hspec_tr]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_mul]
      -- LHS sums over (k, i, j, l); RHS sums over (x, x_1, x_2, x_3). Reorder LHS to (i, l, j, k):
      conv_lhs =>
        arg 2; ext k; arg 2; ext i
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext k
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext l
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i; arg 2; ext l
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun (i : Fin n) _ ↦ ?_
      refine Finset.sum_congr rfl fun (l : Fin m) _ ↦ ?_
      refine Finset.sum_congr rfl fun (j : Fin n) _ ↦ ?_
      refine Finset.sum_congr rfl fun (k : Fin n) _ ↦ ?_
      ring
    apply le_cvar_of_forall_le
    intro β
    rw [hint_formula]
    have hw0_nonneg' : 0 ≤ w0 * max (‖A.toEuclideanLin 0 + b‖ ^ 2 + c - β) 0 :=
      mul_nonneg hw0_nonneg (le_max_right _ _)
    have hpair_ge : ∀ k : Fin n,
        2 * wk * (‖A.toEuclideanLin (v k)‖ ^ 2 + ‖b‖ ^ 2 + c - β) ≤
          wk * max (‖A.toEuclideanLin (v k) + b‖ ^ 2 + c - β) 0 +
          wk * max (‖A.toEuclideanLin (-v k) + b‖ ^ 2 + c - β) 0 := by
      intro k
      have hm1 : ‖A.toEuclideanLin (v k) + b‖ ^ 2 + c - β ≤
          max (‖A.toEuclideanLin (v k) + b‖ ^ 2 + c - β) 0 := le_max_left _ _
      have hm2 : ‖A.toEuclideanLin (-v k) + b‖ ^ 2 + c - β ≤
          max (‖A.toEuclideanLin (-v k) + b‖ ^ 2 + c - β) 0 := le_max_left _ _
      have hsum_ge : 2 * (‖A.toEuclideanLin (v k)‖ ^ 2 + ‖b‖ ^ 2 + c - β) ≤
          max (‖A.toEuclideanLin (v k) + b‖ ^ 2 + c - β) 0 +
          max (‖A.toEuclideanLin (-v k) + b‖ ^ 2 + c - β) 0 := by
        linarith [hsym_pair k]
      nlinarith [mul_le_mul_of_nonneg_left hsum_ge hwk_nonneg]
    have hsum_ge :
        ∑ k : Fin n, 2 * wk * (‖A.toEuclideanLin (v k)‖ ^ 2 + ‖b‖ ^ 2 + c - β) ≤
          ∑ k : Fin n, (wk * max (‖A.toEuclideanLin (v k) + b‖ ^ 2 + c - β) 0 +
            wk * max (‖A.toEuclideanLin (-v k) + b‖ ^ 2 + c - β) 0) :=
      Finset.sum_le_sum fun k _ ↦ hpair_ge k
    have hsum_eval :
        (∑ k : Fin n, 2 * wk * (‖A.toEuclideanLin (v k)‖ ^ 2 + ‖b‖ ^ 2 + c - β)) =
          (Sigma * Aᵀ * A).trace + ε * (‖b‖ ^ 2 + c - β) := by
      have hsplit : ∀ k : Fin n,
          2 * wk * (‖A.toEuclideanLin (v k)‖ ^ 2 + ‖b‖ ^ 2 + c - β) =
            (2 * wk) * ‖A.toEuclideanLin (v k)‖ ^ 2 + (2 * wk) * (‖b‖ ^ 2 + c - β) :=
        fun k ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib, hquad_sum]
      congr 1
      simp only [wk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hinv_mul : ε⁻¹ * ((Sigma * Aᵀ * A).trace + ε * (‖b‖ ^ 2 + c - β)) =
        ε⁻¹ * (Sigma * Aᵀ * A).trace + (‖b‖ ^ 2 + c - β) := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hε_pos.ne', one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hsum_ge hε_inv_pos.le, hinv_mul]

/-- **Lemma 2.3** (`lem:CVaR_zero_mean_bound`, general shifted quadratic loss): for a zero-mean
second-order moment ambiguity set `MomentAmbiguitySet 0 Sigma` with `Sigma.PosSemidef`,
`c + \|b\|^2 + \varepsilon^{-1} \mathrm{Tr}(\Sigma A^\top A) \leq
\sup_{P \in \mathcal{P}} P\text{-CVaR}_\varepsilon[\|A\xi + b\|^2 + c] \leq
c + \varepsilon^{-1}(\mathrm{Tr}(\Sigma A^\top A) + \|b\|^2)`. -/
theorem worstCaseCVaR_zero_mean_quadratic_bounds {m n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    c + ‖b‖ ^ 2 + ε⁻¹ * (Sigma * Aᵀ * A).trace ≤
      worstCaseCVaR (MomentAmbiguitySet 0 Sigma) ε
        (fun ξ ↦ ‖A.toEuclideanLin ξ + b‖ ^ 2 + c) ∧
    worstCaseCVaR (MomentAmbiguitySet 0 Sigma) ε
      (fun ξ ↦ ‖A.toEuclideanLin ξ + b‖ ^ 2 + c) ≤
      c + ε⁻¹ * ((Sigma * Aᵀ * A).trace + ‖b‖ ^ 2) := by
  have hPstar := extremalDiscreteMeasure_mem_and_cvar_ge hSigma hε A b c
  have hne : (MomentAmbiguitySet 0 Sigma).Nonempty := ⟨extremalDiscreteMeasure hSigma ε, hPstar.1⟩
  have hupper_each : ∀ P ∈ MomentAmbiguitySet 0 Sigma,
      cvar P ε (fun ξ ↦ ‖A.toEuclideanLin ξ + b‖ ^ 2 + c) ≤
        c + ε⁻¹ * ((Sigma * Aᵀ * A).trace + ‖b‖ ^ 2) := by
    intro P hP
    have hP' := (mem_momentAmbiguitySet_iff).mp hP
    obtain ⟨hprob, _, _, _⟩ := hP'
    have hint := integrable_quadratic_loss_of_mem_momentAmbiguitySet hP A b c
    have hobj := cvar_le_obj hint hε c
    have hmax : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        max (‖A.toEuclideanLin ξ + b‖ ^ 2 + c - c) 0) =
        fun ξ ↦ ‖A.toEuclideanLin ξ + b‖ ^ 2 := by
      ext ξ
      simp
    rw [hmax] at hobj
    have hexp0 : (∫ ξ, ‖A.toEuclideanLin ξ + b‖ ^ 2 ∂P) = (Sigma * Aᵀ * A).trace + ‖b‖ ^ 2 := by
      have hexp_c := integral_quadratic_loss_of_mem_momentAmbiguitySet hP A b 0
      simpa using hexp_c
    rw [hexp0] at hobj
    exact hobj
  have hbdd : BddAbove
      ((fun P ↦ cvar P ε (fun ξ ↦ ‖A.toEuclideanLin ξ + b‖ ^ 2 + c)) ''
        MomentAmbiguitySet 0 Sigma) :=
    ⟨c + ε⁻¹ * ((Sigma * Aᵀ * A).trace + ‖b‖ ^ 2),
      by rintro _ ⟨P, hP, rfl⟩; exact hupper_each P hP⟩
  exact ⟨hPstar.2.trans (le_worstCaseCVaR hPstar.1 ε _ hbdd),
    worstCaseCVaR_le hne ε _ hupper_each⟩

/-- **Lemma 2.3** (`lem:CVaR_zero_mean_bound`, homogeneous quadratic loss `b = 0, c = 0`):
`\sup_{P \in \mathcal{P}} P\text{-CVaR}_\varepsilon[\|A\xi\|^2] =
\varepsilon^{-1} \mathrm{Tr}(\Sigma A^\top A)`. -/
theorem worstCaseCVaR_zero_mean_quadratic_eq {m n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (A : Matrix (Fin m) (Fin n) ℝ) :
    worstCaseCVaR (MomentAmbiguitySet 0 Sigma) ε (fun ξ ↦ ‖A.toEuclideanLin ξ‖ ^ 2) =
      ε⁻¹ * (Sigma * Aᵀ * A).trace := by
  have hb := worstCaseCVaR_zero_mean_quadratic_bounds hSigma hε A 0 0
  simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hb
  exact le_antisymm hb.2 hb.1

/-- Nonemptiness of `MomentAmbiguitySet 0 Sigma` for any positive semidefinite `Sigma`. -/
theorem momentAmbiguitySet_nonempty {n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosSemidef) :
    (MomentAmbiguitySet 0 Sigma).Nonempty :=
  ⟨extremalDiscreteMeasure hSigma (1 / 2),
    (extremalDiscreteMeasure_mem_and_cvar_ge hSigma (by norm_num) (0 : Matrix (Fin 0) (Fin n) ℝ)
      0 0).1⟩

end

end Papers.arxiv_2204_07329
