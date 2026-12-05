module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Almudena Carrera Vazquez, Daniel J. Egger,
   David Ochsner, Stefan Woerner, "Well-conditioned multi-product formulas for hardware-friendly
   Hamiltonian simulation", arXiv:2207.11268, https://arxiv.org/abs/2207.11268, DOI:
   https://doi.org/10.22331/q-2023-07-25-1067. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2207_11268.ExtrapolationWeights

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Algorithmic Noise Amplification and Bernoulli Sampling Variance

This module formalizes the non-algorithmic error amplification analysis of Section 2.2
(`main.tex:316-328, 349`) and
the Bernoulli sampling noise model of Appendix D (`main.tex:687-713`) in `arXiv:2207.11268`.

## Main definitions

- `Papers.arxiv_2207_11268.bernoulliMeasure`: probability measure on `Bool` with parameter
  `p ∈ [0, 1]`.
- `Papers.arxiv_2207_11268.bernoulliVal`: `{0, 1}`-valued Bernoulli random variable.
- `Papers.arxiv_2207_11268.bernoulliSampleMean`: `M`-shot empirical mean of a Bernoulli variable.
- `Papers.arxiv_2207_11268.bernoulliMPFEstimator`: MPF-weighted estimator
  $E^l(M) = \sum_{j=1}^l a_j \hat{E}_j(M)$.

## Main results

- `Papers.arxiv_2207_11268.mpf_noisy_error_bound`: worst-case non-algorithmic noise
  amplification bound
  $|\sum_j a_j (E + \varepsilon_j + \varepsilon'_j) - E| \le
  |\sum_j a_j \varepsilon_j| + \|\vec{a}\|_1 \delta$.
- `Papers.arxiv_2207_11268.mpf_noisy_error_tight`: exact tightness achieved by the sign-aligned
  perturbation $\varepsilon'_j = \mathrm{sign}(a_j) \delta$ (`main.tex:349`).
- `Papers.arxiv_2207_11268.bernoulliMPFEstimator_expectation`: unbiasedness
  $\mathbb{E}[E^l(M)] = p$.
- `Papers.arxiv_2207_11268.bernoulliMPFEstimator_variance`: exact variance
  $\mathrm{Var}(E^l(M)) = \|\vec{a}\|_2^2 \, p(1 - p) / M$.
- `Papers.arxiv_2207_11268.bernoulliMPFEstimator_variance_le` and
  `Papers.arxiv_2207_11268.bernoulliMPFEstimator_variance_ge`: upper bound
  $\le \|\vec{a}\|_1^2 / (4 M)$ and Cauchy–Schwarz lower bound
  $\ge (\|\vec{a}\|_1^2 / l) \, p(1 - p) / M$ (exhibiting exponential variance blowup on
  ill-conditioned harmonic sequences).
- `Papers.arxiv_2207_11268.bernoulliMPFEstimator_uniform_eq`: recovery of the simple average
  of `l M` samples when $a_j = 1/l$ (`main.tex:712`).
-/

public section

namespace Papers.arxiv_2207_11268

open Finset MeasureTheory ProbabilityTheory

section NoiseAmplification

/-- Non-algorithmic error amplification bound (Section 2.2, `main.tex:318-326`): if `∑_j a_j =
1` and each
non-algorithmic error satisfies `|ε'_j| ≤ δ`, then
`|∑_j a_j (E + ε_j + ε'_j) - E| ≤ |∑_j a_j ε_j| + ‖a‖₁ * δ`. -/
theorem mpf_noisy_error_bound {l : ℕ} {a ε ε' : Fin l → ℝ} {E δ : ℝ}
    (hsum : ∑ j : Fin l, a j = 1) (hε' : ∀ j : Fin l, |ε' j| ≤ δ) :
    |∑ j : Fin l, a j * (E + ε j + ε' j) - E| ≤
      |∑ j : Fin l, a j * ε j| + conditionNumber a * δ := by
  have hdecomp : ∑ j : Fin l, a j * (E + ε j + ε' j) - E =
      (∑ j : Fin l, a j * ε j) + ∑ j : Fin l, a j * ε' j := by
    have h1 : ∑ j : Fin l, a j * (E + ε j + ε' j) =
        (∑ j : Fin l, a j) * E + (∑ j : Fin l, a j * ε j) + ∑ j : Fin l, a j * ε' j := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, hsum, one_mul]
    ring
  rw [hdecomp]
  have hnoise : |∑ j : Fin l, a j * ε' j| ≤ conditionNumber a * δ := by
    calc
      |∑ j : Fin l, a j * ε' j|
          ≤ ∑ j : Fin l, |a j * ε' j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin l, |a j| * |ε' j| := by
            refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin l, |a j| * δ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hε' j) (abs_nonneg _)
      _ = conditionNumber a * δ := by rw [← Finset.sum_mul]; rfl
  exact le_trans (abs_add_le _ _) (add_le_add le_rfl hnoise)

/-- Tightness of the non-algorithmic noise amplification bound via sign-aligned perturbations
`ε'_j = sign(a_j) * δ` (`main.tex:349`). -/
theorem mpf_noisy_error_tight {l : ℕ} {a : Fin l → ℝ} {E δ : ℝ}
    (hsum : ∑ j : Fin l, a j = 1) (hδ : 0 ≤ δ) :
    let ε' : Fin l → ℝ := fun j ↦ (if 0 ≤ a j then 1 else -1) * δ
    (∀ j : Fin l, |ε' j| = δ) ∧
      |∑ j : Fin l, a j * (E + ε' j) - E| = conditionNumber a * δ := by
  intro ε'
  constructor
  · intro j
    dsimp [ε']
    by_cases h : 0 ≤ a j <;> simp [h, abs_of_nonneg hδ]
  · have hrew : ∑ j : Fin l, a j * (E + ε' j) - E = ∑ j : Fin l, a j * ε' j := by
      have h1 : ∑ j : Fin l, a j * (E + ε' j) =
          (∑ j : Fin l, a j) * E + ∑ j : Fin l, a j * ε' j := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, hsum, one_mul]; ring
    rw [hrew]
    have hterm : ∀ j : Fin l, a j * ε' j = |a j| * δ := by
      intro j
      dsimp [ε']
      by_cases h : 0 ≤ a j
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (lt_of_not_ge h)]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    exact abs_of_nonneg (mul_nonneg (conditionNumber_nonneg a) hδ)

end NoiseAmplification

section BernoulliSampling

/-- Bernoulli(`p`) probability measure on `Bool` (`true` with probability `p`, `false` with
probability `1 - p`). -/
noncomputable def bernoulliMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- Real-valued Bernoulli outcome (`true ↦ 1`, `false ↦ 0`). -/
def bernoulliVal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Empirical mean of `M` Bernoulli samples (`main.tex:705`). -/
noncomputable def bernoulliSampleMean (M : ℕ) (ω : Fin M → Bool) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, bernoulliVal (ω m)

/-- MPF-combined Bernoulli estimator `E^l(M) = ∑_{j=1}^l a_j E_j(M)` (`main.tex:708`). -/
noncomputable def bernoulliMPFEstimator {l : ℕ} (a : Fin l → ℝ) (M : ℕ)
    (ω : Fin l → Fin M → Bool) : ℝ :=
  ∑ j : Fin l, a j * bernoulliSampleMean M (ω j)

/-- Product probability measure for `l` independent circuits of `M` i.i.d. Bernoulli(`p`) shots. -/
noncomputable def bernoulliMPFMeasure (l M : ℕ) (p : ℝ) : Measure (Fin l → Fin M → Bool) :=
  Measure.pi fun _ : Fin l ↦ Measure.pi fun _ : Fin M ↦ bernoulliMeasure p

/-- `bernoulliMeasure p` is a probability measure whenever `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_bernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliMeasure p) := by
  constructor
  simp only [bernoulliMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  norm_num

/-- Explicit expectation formula under `bernoulliMeasure p`. -/
theorem integral_bernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂(bernoulliMeasure p) = p * f true + (1 - p) * f false := by
  have : IsProbabilityMeasure (bernoulliMeasure p) :=
    isProbabilityMeasure_bernoulliMeasure hp0 hp1
  have hf_int1 : Integrable f (ENNReal.ofReal p • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hf_int2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [bernoulliMeasure, integral_add_measure hf_int1 hf_int2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

/-- The mean of a `Bernoulli(p)` variable is `p`. -/
theorem integral_bernoulliVal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ b, bernoulliVal b ∂(bernoulliMeasure p) = p := by
  rw [integral_bernoulliMeasure hp0 hp1]
  simp [bernoulliVal]

/-- The variance of a `Bernoulli(p)` variable is `p * (1 - p)`. -/
theorem variance_bernoulliVal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Var[bernoulliVal; bernoulliMeasure p] = p * (1 - p) := by
  have : IsProbabilityMeasure (bernoulliMeasure p) :=
    isProbabilityMeasure_bernoulliMeasure hp0 hp1
  rw [variance_eq_integral (by fun_prop), integral_bernoulliVal hp0 hp1,
    integral_bernoulliMeasure hp0 hp1]
  simp only [bernoulliVal, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma integral_pi_eval {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {i : ι} {f : Ω i → ℝ} (hf : Integrable f (μ i)) :
    ∫ ω, f (ω i) ∂(Measure.pi μ) = ∫ x, f x ∂(μ i) := by
  have hmp : MeasurePreserving (Function.eval i) (Measure.pi μ) (μ i) :=
    measurePreserving_eval μ i
  have h := integral_map hmp.measurable.aemeasurable (by
    rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

/-- Exact expectation of the `M`-shot Bernoulli sample mean: `𝔼[E_j(M)] = p`. -/
theorem bernoulliSampleMean_expectation {M : ℕ} (hM : 1 ≤ M) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, bernoulliSampleMean M ω ∂(Measure.pi fun _ : Fin M ↦ bernoulliMeasure p) = p := by
  have : IsProbabilityMeasure (bernoulliMeasure p) :=
    isProbabilityMeasure_bernoulliMeasure hp0 hp1
  unfold bernoulliSampleMean
  rw [integral_const_mul, integral_finsetSum]
  · have hterm : ∀ m : Fin M,
        ∫ ω, bernoulliVal (ω m) ∂(Measure.pi fun _ : Fin M ↦ bernoulliMeasure p) = p := by
      intro m
      rw [integral_pi_eval (Integrable.of_finite), integral_bernoulliVal hp0 hp1]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hM0]
  · intro m _
    exact Integrable.of_finite

/-- Exact variance of the `M`-shot Bernoulli sample mean: `Var(E_j(M)) = p(1 - p) / M`. -/
theorem bernoulliSampleMean_variance {M : ℕ} (hM : 1 ≤ M) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Var[bernoulliSampleMean M; Measure.pi fun _ : Fin M ↦ bernoulliMeasure p] =
      p * (1 - p) / (M : ℝ) := by
  have : IsProbabilityMeasure (bernoulliMeasure p) :=
    isProbabilityMeasure_bernoulliMeasure hp0 hp1
  have hrew : bernoulliSampleMean M =
      fun ω ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, bernoulliVal (ω m) := rfl
  rw [hrew, variance_const_mul]
  have hsum_var :
      Var[fun ω : Fin M → Bool ↦ ∑ m : Fin M, bernoulliVal (ω m);
          Measure.pi fun _ : Fin M ↦ bernoulliMeasure p] =
        ∑ _m : Fin M, Var[bernoulliVal; bernoulliMeasure p] := by
    have hpi := variance_sum_pi (μ := fun _ : Fin M ↦ bernoulliMeasure p)
      (X := fun _ : Fin M ↦ bernoulliVal) (fun _ ↦ MemLp.of_discrete)
    have hfun : (∑ m : Fin M, fun ω : Fin M → Bool ↦ bernoulliVal (ω m)) =
        fun ω : Fin M → Bool ↦ ∑ m : Fin M, bernoulliVal (ω m) := by
      ext ω; simp [Finset.sum_apply]
    rwa [hfun] at hpi
  rw [hsum_var, variance_bernoulliVal hp0 hp1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hM0]

/-- Unbiasedness of the MPF-combined Bernoulli estimator (Appendix D, `main.tex:695-709`):
whenever `∑_j a_j = 1` and `M ≥ 1`, `𝔼[E^l(M)] = p`. -/
theorem bernoulliMPFEstimator_expectation {l M : ℕ} (hM : 1 ≤ M) {a : Fin l → ℝ}
    (hsum : ∑ j : Fin l, a j = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, bernoulliMPFEstimator a M ω ∂(bernoulliMPFMeasure l M p) = p := by
  have : IsProbabilityMeasure (bernoulliMeasure p) :=
    isProbabilityMeasure_bernoulliMeasure hp0 hp1
  unfold bernoulliMPFEstimator bernoulliMPFMeasure
  rw [integral_finsetSum]
  · have hterm : ∀ j : Fin l,
        ∫ ω, a j * bernoulliSampleMean M (ω j)
          ∂(Measure.pi fun _ : Fin l ↦ Measure.pi fun _ : Fin M ↦ bernoulliMeasure p) =
          a j * p := by
      intro j
      rw [integral_const_mul,
        integral_pi_eval (μ := fun _ : Fin l ↦ Measure.pi fun _ : Fin M ↦ bernoulliMeasure p)
          (Integrable.of_finite),
        bernoulliSampleMean_expectation hM hp0 hp1]
    simp_rw [hterm]
    rw [← Finset.sum_mul, hsum, one_mul]
  · intro j _
    exact Integrable.of_finite

/-- Exact variance of the MPF-combined Bernoulli estimator (Appendix D, `main.tex:701-709`):
`Var(E^l(M)) = (∑_j a_j²) * p(1 - p) / M`. -/
theorem bernoulliMPFEstimator_variance {l M : ℕ} (hM : 1 ≤ M) (a : Fin l → ℝ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Var[bernoulliMPFEstimator a M; bernoulliMPFMeasure l M p] =
      (∑ j : Fin l, (a j) ^ 2) * (p * (1 - p) / (M : ℝ)) := by
  have : IsProbabilityMeasure (bernoulliMeasure p) :=
    isProbabilityMeasure_bernoulliMeasure hp0 hp1
  unfold bernoulliMPFMeasure
  have hpi := variance_sum_pi
    (μ := fun _ : Fin l ↦ Measure.pi fun _ : Fin M ↦ bernoulliMeasure p)
    (X := fun j : Fin l ↦ fun ω ↦ a j * bernoulliSampleMean M ω)
    (fun _ ↦ MemLp.of_discrete)
  have hrew : (∑ j : Fin l, fun ω : Fin l → Fin M → Bool ↦ a j * bernoulliSampleMean M (ω j)) =
      bernoulliMPFEstimator a M := by
    ext ω; simp [bernoulliMPFEstimator, Finset.sum_apply]
  rw [← hrew, hpi]
  have hterm : ∀ j : Fin l,
      Var[fun ω ↦ a j * bernoulliSampleMean M ω;
          Measure.pi fun _ : Fin M ↦ bernoulliMeasure p] =
        (a j) ^ 2 * (p * (1 - p) / (M : ℝ)) := by
    intro j
    rw [variance_const_mul, bernoulliSampleMean_variance hM hp0 hp1]
  simp_rw [hterm]
  rw [← Finset.sum_mul]

/-- Condition-number upper bound on the Bernoulli MPF sampling variance (`main.tex:701`):
`Var(E^l(M)) ≤ ‖a‖₁² * p(1 - p) / M ≤ ‖a‖₁² / (4 M)`. -/
theorem bernoulliMPFEstimator_variance_le {l M : ℕ} (hM : 1 ≤ M) (a : Fin l → ℝ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Var[bernoulliMPFEstimator a M; bernoulliMPFMeasure l M p] ≤
      (conditionNumber a) ^ 2 * (p * (1 - p) / (M : ℝ)) ∧
    (conditionNumber a) ^ 2 * (p * (1 - p) / (M : ℝ)) ≤
      (conditionNumber a) ^ 2 / (4 * (M : ℝ)) := by
  rw [bernoulliMPFEstimator_variance hM a hp0 hp1]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hp_prod : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hp_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hl2_le_l1 : ∑ j : Fin l, (a j) ^ 2 ≤ (conditionNumber a) ^ 2 :=
    sum_sq_le_conditionNumber_sq a
  constructor
  · exact mul_le_mul_of_nonneg_right hl2_le_l1 (div_nonneg hp_prod (le_of_lt hM_pos))
  · have hdiv : p * (1 - p) / (M : ℝ) ≤ 1 / (4 * (M : ℝ)) := by
      rw [div_le_div_iff₀ hM_pos (by positivity)]
      nlinarith
    have := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (conditionNumber a))
    rwa [mul_one_div] at this

/-- Cauchy–Schwarz lower bound on the Bernoulli MPF sampling variance (`main.tex:703-704`):
`Var(E^l(M)) ≥ (‖a‖₁² / l) * p(1 - p) / M`, showing that exponentially ill-conditioned sequences
(`‖a‖₁ = e^{Ω(l)}`) suffer exponential sampling-variance growth as `l` increases. -/
theorem bernoulliMPFEstimator_variance_ge {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) (a : Fin l → ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((conditionNumber a) ^ 2 / (l : ℝ)) * (p * (1 - p) / (M : ℝ)) ≤
      Var[bernoulliMPFEstimator a M; bernoulliMPFMeasure l M p] := by
  rw [bernoulliMPFEstimator_variance hM a hp0 hp1]
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hp_prod : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hcs : (conditionNumber a) ^ 2 ≤ (l : ℝ) * ∑ j : Fin l, (a j) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin l)))
      (f := fun j ↦ |a j|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h1
    exact h1
  have hdiv : (conditionNumber a) ^ 2 / (l : ℝ) ≤ ∑ j : Fin l, (a j) ^ 2 :=
    (div_le_iff₀ hl_pos).mpr (by linarith)
  exact mul_le_mul_of_nonneg_right hdiv (div_nonneg hp_prod (le_of_lt hM_pos))

/-- Recovery of the simple average of `l * M` samples when `a_j = 1 / l` (`main.tex:711-712`). -/
theorem bernoulliMPFEstimator_uniform_eq {l M : ℕ} (ω : Fin l → Fin M → Bool) :
    bernoulliMPFEstimator (fun _ : Fin l ↦ (l : ℝ)⁻¹) M ω =
      ((l * M : ℕ) : ℝ)⁻¹ * ∑ j : Fin l, ∑ m : Fin M, bernoulliVal (ω j m) := by
  unfold bernoulliMPFEstimator bernoulliSampleMean
  rw [Nat.cast_mul, mul_inv, mul_assoc, Finset.mul_sum, Finset.mul_sum]

end BernoulliSampling

end Papers.arxiv_2207_11268
