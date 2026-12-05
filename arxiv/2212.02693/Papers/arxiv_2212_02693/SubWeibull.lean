module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Killian Wood and Emiliano Dall'Anese, "Online Saddle Point Tracking with Decision-Dependent Data",
arXiv:2212.02693, https://arxiv.org/abs/2212.02693. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Gamma.Growth

/-!
# Sub-Weibull Random Variables, Tail Equivalence, Inclusion, and Closure Properties

Formalization of sub-Weibull random variables and their moment, tail, inclusion, and closure
properties from *Online Saddle Point Tracking with Decision-Dependent Data* (`arXiv:2212.02693`),
Section 3.2 (`preprint.tex`; no separate version metadata file is
present in `arXiv:2212.02693`):

* **Definition 2 (`Papers.arxiv_2212_02693.IsSubWeibull`)**: Orlicz-moment sub-Weibull condition
  $\|\xi\|_p \le \nu p^\theta$ for all real $p \ge 1$ on `AEMeasurable` random variables,
  formulated via extended Lebesgue integrals `lintegral` so non-integrable functions are excluded.
* **Lemma 3.4 (`Papers.arxiv_2212_02693.IsSubWeibullTail`, equivalence, and constant repair)**:
  equivalence between the tail probability characterization (c1) and moment growth (c2), together
  with the sharp constant
  `Papers.arxiv_2212_02693.subWeibullConst θ = (max (2e/θ) (1/log 2)) ^ θ` and an explicit
  counterexample showing `(2e/θ)^θ` fails for all $\theta > 2e\log 2$.
* **Lemma 3.5 (`Papers.arxiv_2212_02693.IsSubWeibull.mono`)**: monotonicity in $(\theta, \nu)$.
* **Lemma 3.6 (`Papers.arxiv_2212_02693.IsSubWeibull.add`, `mul`, `const_mul`, `finset_sum_le`)**:
  closure under addition, products (via Hölder's inequality with
  $\psi(\theta_1, \theta_2) = (\theta_1+\theta_2)^{\theta_1+\theta_2} /
  (\theta_1^{\theta_1}\theta_2^{\theta_2})$), nonzero scalar multiplication, and nonnegative
  weighted finite sums.

## Main declarations

* `Papers.arxiv_2212_02693.IsSubWeibull`, `Papers.arxiv_2212_02693.isSubWeibull_iff_eLpNorm`,
  `Papers.arxiv_2212_02693.isSubWeibull_iff_integrable_integral`,
  `Papers.arxiv_2212_02693.IsSubWeibull.integral_abs_le`: Definition 2 and
  moment/integrability APIs.
* `Papers.arxiv_2212_02693.IsSubWeibullTail`, `Papers.arxiv_2212_02693.subWeibullConst`,
  `Papers.arxiv_2212_02693.exists_counterexample_subWeibull_tail_const`,
  `Papers.arxiv_2212_02693.isSubWeibullTail_of_isSubWeibull_of_le`,
  `Papers.arxiv_2212_02693.isSubWeibullTail_of_isSubWeibull`,
  `Papers.arxiv_2212_02693.isSubWeibull_of_isSubWeibullTail`,
  `Papers.arxiv_2212_02693.isSubWeibull_iff_isSubWeibullTail`,
  `Papers.arxiv_2212_02693.isSubWeibull_nat_iff_real`: Lemma 3.4, repaired constant, and
  counterexample.
* `Papers.arxiv_2212_02693.IsSubWeibull.mono`: Lemma 3.5.
* `Papers.arxiv_2212_02693.IsSubWeibull.add`, `Papers.arxiv_2212_02693.psiSubWeibull`,
  `Papers.arxiv_2212_02693.IsSubWeibull.mul`, `Papers.arxiv_2212_02693.IsSubWeibull.const_mul`,
  `Papers.arxiv_2212_02693.IsSubWeibull.finset_sum_le`: Lemma 3.6.

## Source correspondence

* Section 3.2, Definition 2: `Papers.arxiv_2212_02693.IsSubWeibull`.
* Section 3.2, Lemma 3.4:
  `Papers.arxiv_2212_02693.IsSubWeibullTail`,
  `Papers.arxiv_2212_02693.isSubWeibullTail_of_isSubWeibull`,
  `Papers.arxiv_2212_02693.isSubWeibull_of_isSubWeibullTail`,
  `Papers.arxiv_2212_02693.isSubWeibull_iff_isSubWeibullTail`,
  `Papers.arxiv_2212_02693.exists_counterexample_subWeibull_tail_const`.
* Section 3.2, Lemma 3.5:
  `Papers.arxiv_2212_02693.IsSubWeibull.mono`.
* Section 3.2, Lemma 3.6:
  `Papers.arxiv_2212_02693.IsSubWeibull.add`,
  `Papers.arxiv_2212_02693.psiSubWeibull`, `Papers.arxiv_2212_02693.IsSubWeibull.mul`,
  `Papers.arxiv_2212_02693.IsSubWeibull.const_mul`.

## Formalization Notes

* Section 3.2, Lemma 3.4 (`preprint.tex` line 459): the implication `(c2) → (c1)` with
  `ν₁ = (2e/θ)^θ ν₂` fails whenever `θ > 2e log 2` (since `(c2)` at `ε = ν₂` gives `P(|ξ| ≥ ν₂)`
  up to `1`, whereas `2 exp(-(θ/(2e))) < 1`). Formalized by
  `Papers.arxiv_2212_02693.exists_counterexample_subWeibull_tail_const`, valid on
  `0 < θ ≤ 2e log 2` by `Papers.arxiv_2212_02693.isSubWeibullTail_of_isSubWeibull_of_le`, and
  repaired for all `θ > 0` using `Papers.arxiv_2212_02693.subWeibullConst θ` in
  `Papers.arxiv_2212_02693.isSubWeibullTail_of_isSubWeibull`.
-/

@[expose] public section

namespace Papers.arxiv_2212_02693

noncomputable section

open Filter MeasureTheory Real Set ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Definition 2: Moment-growth sub-Weibull random variables -/

section SubWeibullDef

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sub-Weibull random variable with tail parameter `θ > 0` and variance proxy `ν > 0`
(Definition 2 / moment condition (c2)): `ξ` is `AEMeasurable` and satisfies
`∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ p) ∂μ ≤ ENNReal.ofReal ((ν * p ^ θ) ^ p)` for all real `p ≥ 1`.
Formulated via `lintegral` so non-integrable functions cannot satisfy the bound through Bochner
default `0`. -/
def IsSubWeibull (ξ : Ω → ℝ) (μ : Measure Ω) (θ ν : ℝ) : Prop :=
  AEMeasurable ξ μ ∧ 0 < θ ∧ 0 < ν ∧
    ∀ p : ℝ, 1 ≤ p → ∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ p) ∂μ ≤ ENNReal.ofReal ((ν * p ^ θ) ^ p)

/-- Definitional unfolding of `Papers.arxiv_2212_02693.IsSubWeibull`. -/
theorem isSubWeibull_def (ξ : Ω → ℝ) (μ : Measure Ω) (θ ν : ℝ) :
    IsSubWeibull ξ μ θ ν =
      (AEMeasurable ξ μ ∧ 0 < θ ∧ 0 < ν ∧ ∀ p : ℝ, 1 ≤ p →
        ∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ p) ∂μ ≤ ENNReal.ofReal ((ν * p ^ θ) ^ p)) :=
  rfl

/-- Equivalence unfolding `Papers.arxiv_2212_02693.IsSubWeibull`. -/
@[simp, grind =]
theorem isSubWeibull_iff {ξ : Ω → ℝ} {μ : Measure Ω} {θ ν : ℝ} :
    IsSubWeibull ξ μ θ ν ↔
      AEMeasurable ξ μ ∧ 0 < θ ∧ 0 < ν ∧ ∀ p : ℝ, 1 ≤ p →
        ∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ p) ∂μ ≤ ENNReal.ofReal ((ν * p ^ θ) ^ p) :=
  Iff.rfl

/-- `IsSubWeibull` implies `AEMeasurable`. -/
theorem IsSubWeibull.aemeasurable {ξ : Ω → ℝ} {μ : Measure Ω} {θ ν : ℝ}
    (h : IsSubWeibull ξ μ θ ν) : AEMeasurable ξ μ :=
  h.1

/-- `IsSubWeibull` implies `AEStronglyMeasurable`. -/
theorem IsSubWeibull.aestronglyMeasurable {ξ : Ω → ℝ} {μ : Measure Ω} {θ ν : ℝ}
    (h : IsSubWeibull ξ μ θ ν) : AEStronglyMeasurable ξ μ :=
  h.1.aestronglyMeasurable

/-- Almost-everywhere congruence for `Papers.arxiv_2212_02693.IsSubWeibull`. -/
theorem IsSubWeibull.congr_ae {ξ η : Ω → ℝ} {μ : Measure Ω} {θ ν : ℝ}
    (h : IsSubWeibull ξ μ θ ν) (hξη : ξ =ᵐ[μ] η) :
    IsSubWeibull η μ θ ν := by
  refine ⟨h.1.congr hξη, h.2.1, h.2.2.1, fun p hp ↦ ?_⟩
  rw [lintegral_congr_ae (hξη.symm.mono fun _ hω ↦ congrArg (fun x ↦ ENNReal.ofReal (|x| ^ p)) hω)]
  exact h.2.2.2 p hp

/-- The zero random variable satisfies `IsSubWeibull` for any `0 < θ` and `0 < ν` on any
measure `μ`. -/
theorem isSubWeibull_zero {μ : Measure Ω} {θ ν : ℝ} (hθ : 0 < θ) (hν : 0 < ν) :
    IsSubWeibull (fun _ : Ω ↦ (0 : ℝ)) μ θ ν := by
  refine ⟨aemeasurable_const, hθ, hν, fun p hp ↦ ?_⟩
  have hp0 : p ≠ 0 := by linarith
  simp [Real.zero_rpow hp0]

/-- Equivalence between `IsSubWeibull` and `Integrable (|ξ|^p)` plus the real Bochner `L^p` norm
bound `(∫ ω, |ξ ω| ^ p ∂μ) ^ (1 / p) ≤ ν * p ^ θ` for all `p ≥ 1`. -/
theorem isSubWeibull_iff_integrable_integral {ξ : Ω → ℝ} {μ : Measure Ω} {θ ν : ℝ} :
    IsSubWeibull ξ μ θ ν ↔
      AEMeasurable ξ μ ∧ 0 < θ ∧ 0 < ν ∧ ∀ p : ℝ, 1 ≤ p →
        Integrable (fun ω ↦ |ξ ω| ^ p) μ ∧ (∫ ω, |ξ ω| ^ p ∂μ) ^ (1 / p) ≤ ν * p ^ θ := by
  refine ⟨fun ⟨hξ, hθ, hν, hbound⟩ ↦ ⟨hξ, hθ, hν, fun p hp ↦ ?_⟩,
    fun ⟨hξ, hθ, hν, hbound⟩ ↦ ⟨hξ, hθ, hν, fun p hp ↦ ?_⟩⟩
  · have hp0 : 0 < p := by linarith
    have hmeas : AEStronglyMeasurable (fun ω ↦ |ξ ω| ^ p) μ :=
      ((continuous_abs.measurable.comp_aemeasurable hξ).pow_const p).aestronglyMeasurable
    have hfin : HasFiniteIntegral (fun ω ↦ |ξ ω| ^ p) μ := by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p)] using
        (hbound p hp).trans_lt ENNReal.ofReal_lt_top
    have hint : Integrable (fun ω ↦ |ξ ω| ^ p) μ := ⟨hmeas, hfin⟩
    refine ⟨hint, ?_⟩
    have hle : ∫ ω, |ξ ω| ^ p ∂μ ≤ (ν * p ^ θ) ^ p := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        hmeas]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound p hp)
    calc (∫ ω, |ξ ω| ^ p ∂μ) ^ (1 / p)
        ≤ ((ν * p ^ θ) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hle
            (one_div_nonneg.mpr hp0.le)
      _ = ν * p ^ θ := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
  · have hp0 : 0 < p := by linarith
    obtain ⟨hint, hrpow⟩ := hbound p hp
    have hle : ∫ ω, |ξ ω| ^ p ∂μ ≤ (ν * p ^ θ) ^ p := by
      calc ∫ ω, |ξ ω| ^ p ∂μ
          = ((∫ ω, |ξ ω| ^ p ∂μ) ^ (1 / p)) ^ p := by
            rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
              one_div_mul_cancel hp0.ne', Real.rpow_one]
        _ ≤ (ν * p ^ θ) ^ p :=
            Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦
              Real.rpow_nonneg (abs_nonneg _) p) _) hrpow hp0.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact ENNReal.ofReal_le_ofReal hle

/-- Equivalence between `IsSubWeibull` and `AEMeasurable ξ μ` plus the `eLpNorm` bound
`eLpNorm ξ (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (ν * p ^ θ)` for all `p ≥ 1`. -/
theorem isSubWeibull_iff_eLpNorm {ξ : Ω → ℝ} {μ : Measure Ω} {θ ν : ℝ} :
    IsSubWeibull ξ μ θ ν ↔
      AEMeasurable ξ μ ∧ 0 < θ ∧ 0 < ν ∧ ∀ p : ℝ, 1 ≤ p →
        eLpNorm ξ (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (ν * p ^ θ) := by
  refine and_congr_right fun hξ ↦ and_congr_right fun hθ ↦ and_congr_right fun hν ↦
    forall₂_congr fun p hp ↦ ?_
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top hξ.aestronglyMeasurable, eLpNorm',
    ENNReal.toReal_ofReal hp0.le]
  have hrew : ∫⁻ a, ‖ξ a‖ₑ ^ p ∂μ = ∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ p) ∂μ :=
    lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  rw [hrew]
  have hrhs_nn : 0 ≤ ν * p ^ θ := by positivity
  rw [← ENNReal.ofReal_rpow_of_nonneg hrhs_nn hp0.le]
  constructor
  · intro h
    calc (∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ p) ∂μ) ^ (1 / p)
        ≤ (ENNReal.ofReal (ν * p ^ θ) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hp0.le)
      _ = ENNReal.ofReal (ν * p ^ θ) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  · intro h
    calc ∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ p) ∂μ
        = ((∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ p) ∂μ) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal (ν * p ^ θ) ^ p := ENNReal.rpow_le_rpow h hp0.le

/-- Any sub-Weibull variable has `|ξ| ^ p` integrable for all `p ≥ 1`. -/
theorem IsSubWeibull.integrable_abs_rpow {ξ : Ω → ℝ} {μ : Measure Ω} {θ ν : ℝ}
    (h : IsSubWeibull ξ μ θ ν) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |ξ ω| ^ p) μ :=
  ((isSubWeibull_iff_integrable_integral.mp h).2.2.2 p hp).1

/-- Any sub-Weibull variable is Bochner integrable. -/
theorem IsSubWeibull.integrable {ξ : Ω → ℝ} {μ : Measure Ω} {θ ν : ℝ}
    (h : IsSubWeibull ξ μ θ ν) : Integrable ξ μ := by
  have habs := h.integrable_abs_rpow le_rfl
  simp only [Real.rpow_one] at habs
  exact habs.mono' h.aestronglyMeasurable (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])

/-- First-moment bound: any sub-Weibull variable satisfies `∫ ω, |ξ ω| ∂μ ≤ ν`. -/
theorem IsSubWeibull.integral_abs_le {ξ : Ω → ℝ} {μ : Measure Ω} {θ ν : ℝ}
    (h : IsSubWeibull ξ μ θ ν) :
    ∫ ω, |ξ ω| ∂μ ≤ ν := by
  have h1 := ((isSubWeibull_iff_integrable_integral.mp h).2.2.2 1 le_rfl).2
  simpa using h1

end SubWeibullDef

/-! ### Lemma 3.4: Tail-probability equivalence, sharp constant, and counterexample -/

section TailEquivalence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Tail-probability characterization (c1) of a sub-Weibull random variable: `ξ` is `AEMeasurable`
and satisfies `μ {ω | ε ≤ |ξ ω|} ≤ ENNReal.ofReal (2 * Real.exp (-((ε / ν₁) ^ (1 / θ))))` for all
`ε > 0`. -/
def IsSubWeibullTail (ξ : Ω → ℝ) (μ : Measure Ω) (θ ν₁ : ℝ) : Prop :=
  AEMeasurable ξ μ ∧ 0 < θ ∧ 0 < ν₁ ∧
    ∀ ε : ℝ, 0 < ε → μ {ω | ε ≤ |ξ ω|} ≤ ENNReal.ofReal (2 * Real.exp (-((ε / ν₁) ^ (1 / θ))))

/-- Definitional unfolding of `Papers.arxiv_2212_02693.IsSubWeibullTail`. -/
theorem isSubWeibullTail_def (ξ : Ω → ℝ) (μ : Measure Ω) (θ ν₁ : ℝ) :
    IsSubWeibullTail ξ μ θ ν₁ =
      (AEMeasurable ξ μ ∧ 0 < θ ∧ 0 < ν₁ ∧ ∀ ε : ℝ, 0 < ε →
        μ {ω | ε ≤ |ξ ω|} ≤ ENNReal.ofReal (2 * Real.exp (-((ε / ν₁) ^ (1 / θ))))) :=
  rfl

/-- Equivalence unfolding `Papers.arxiv_2212_02693.IsSubWeibullTail`. -/
@[simp, grind =]
theorem isSubWeibullTail_iff {ξ : Ω → ℝ} {μ : Measure Ω} {θ ν₁ : ℝ} :
    IsSubWeibullTail ξ μ θ ν₁ ↔
      AEMeasurable ξ μ ∧ 0 < θ ∧ 0 < ν₁ ∧ ∀ ε : ℝ, 0 < ε →
        μ {ω | ε ≤ |ξ ω|} ≤ ENNReal.ofReal (2 * Real.exp (-((ε / ν₁) ^ (1 / θ)))) :=
  Iff.rfl

/-- On a probability space, `Papers.arxiv_2212_02693.IsSubWeibullTail` is equivalent to the
real-valued tail bound `μ.real {ω | ε ≤ |ξ ω|} ≤ 2 * Real.exp (-((ε / ν₁) ^ (1 / θ)))` for
`ε > 0`. -/
theorem isSubWeibullTail_iff_measureReal {ξ : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ ν₁ : ℝ} :
    IsSubWeibullTail ξ μ θ ν₁ ↔
      AEMeasurable ξ μ ∧ 0 < θ ∧ 0 < ν₁ ∧ ∀ ε : ℝ, 0 < ε →
        μ.real {ω | ε ≤ |ξ ω|} ≤ 2 * Real.exp (-((ε / ν₁) ^ (1 / θ))) := by
  refine ⟨fun ⟨hξ, hθ, hν, htail⟩ ↦ ⟨hξ, hθ, hν, fun ε hε ↦
      ENNReal.toReal_le_of_le_ofReal (by positivity) (htail ε hε)⟩,
    fun ⟨hξ, hθ, hν, htail⟩ ↦ ⟨hξ, hθ, hν, fun ε hε ↦ ?_⟩⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (htail ε hε)

/-- On a probability space, `Papers.arxiv_2212_02693.IsSubWeibullTail ξ μ θ ν₁` coincides with
`AEMeasurable ξ μ ∧ ProbabilityTheory.HasSubWeibullTail ξ μ 2 ν₁ (1 / θ)`. -/
theorem isSubWeibullTail_iff_hasSubWeibullTail {ξ : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ ν₁ : ℝ} :
    IsSubWeibullTail ξ μ θ ν₁ ↔ AEMeasurable ξ μ ∧ HasSubWeibullTail ξ μ 2 ν₁ (1 / θ) := by
  rw [isSubWeibullTail_iff, hasSubWeibullTail_iff]
  constructor
  · rintro ⟨hξ, hθ, hν, htail⟩
    refine ⟨hξ, two_pos, hν, one_div_pos.mpr hθ, fun ε hε ↦ ?_⟩
    rcases hε.eq_or_lt with rfl | hεpos
    · simp only [zero_div, Real.zero_rpow (one_div_pos.mpr hθ).ne', neg_zero, Real.exp_zero,
        mul_one]
      exact (measure_mono (Set.subset_univ _)).trans (by simp)
    · exact htail ε hεpos
  · rintro ⟨hξ, _, hν, hr, htail⟩
    exact ⟨hξ, one_div_pos.mp hr, hν, fun ε hε ↦ htail ε hε.le⟩

/-- Repaired sub-Weibull moment-to-tail scaling factor:
`subWeibullConst θ = (max (2 * Real.exp 1 / θ) (1 / Real.log 2)) ^ θ`, which equals
`(2 * Real.exp 1 / θ) ^ θ` for `0 < θ ≤ 2 * Real.exp 1 * Real.log 2` and `(1 / Real.log 2) ^ θ`
above that threshold. -/
def subWeibullConst (θ : ℝ) : ℝ :=
  (max (2 * Real.exp 1 / θ) (1 / Real.log 2)) ^ θ

/-- Definitional unfolding of `Papers.arxiv_2212_02693.subWeibullConst`. -/
theorem subWeibullConst_def (θ : ℝ) :
    subWeibullConst θ = (max (2 * Real.exp 1 / θ) (1 / Real.log 2)) ^ θ :=
  rfl

/-- Positivity of `Papers.arxiv_2212_02693.subWeibullConst` for every `θ : ℝ`. -/
theorem subWeibullConst_pos (θ : ℝ) : 0 < subWeibullConst θ := by
  have hlog2 : 0 < 1 / Real.log 2 := one_div_pos.mpr (Real.log_pos one_lt_two)
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le hlog2 (le_max_right _ _)) θ

/-- On `0 < θ ≤ 2 * Real.exp 1 * Real.log 2`, `Papers.arxiv_2212_02693.subWeibullConst θ` equals
the textbook factor `(2 * Real.exp 1 / θ) ^ θ`. -/
theorem subWeibullConst_eq_of_le {θ : ℝ} (hθ : 0 < θ)
    (hle : θ ≤ 2 * Real.exp 1 * Real.log 2) :
    subWeibullConst θ = (2 * Real.exp 1 / θ) ^ θ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmax : 1 / Real.log 2 ≤ 2 * Real.exp 1 / θ := by
    rw [div_le_div_iff₀ hlog2 hθ]
    linarith
  rw [subWeibullConst_def, max_eq_left hmax]

private lemma markov_rpow_le {ξ : Ω → ℝ} {μ : Measure Ω}
    {θ ν₂ : ℝ} (h : IsSubWeibull ξ μ θ ν₂) {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p) :
    μ.real {ω | ε ≤ |ξ ω|} ≤ ((ν₂ * p ^ θ) / ε) ^ p := by
  have hp0 : 0 < p := by linarith
  have hθ := h.2.1
  have hν₂ := h.2.2.1
  have hf_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (|ξ ω| ^ p)) μ :=
    ((continuous_abs.measurable.comp_aemeasurable h.1).pow_const p).ennreal_ofReal
  have hsub : {ω | ε ≤ |ξ ω|} ⊆ {ω | ENNReal.ofReal (ε ^ p) ≤ ENNReal.ofReal (|ξ ω| ^ p)} :=
    fun ω (hω : ε ≤ |ξ ω|) ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hε.le hω hp0.le)
  have hmarkov := mul_meas_ge_le_lintegral₀ hf_meas (ENNReal.ofReal (ε ^ p))
  have hle_enn : ENNReal.ofReal (ε ^ p) * μ {ω | ε ≤ |ξ ω|} ≤
      ENNReal.ofReal ((ν₂ * p ^ θ) ^ p) :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans (h.2.2.2 p hp))
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hε.le p),
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hto
  have hεp_pos : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  calc μ.real {ω | ε ≤ |ξ ω|}
      ≤ (ν₂ * p ^ θ) ^ p / ε ^ p := (le_div_iff₀' hεp_pos).mpr hto
    _ = ((ν₂ * p ^ θ) / ε) ^ p := (Real.div_rpow (by positivity) hε.le p).symm

/-- **Counterexample to Lemma 3.4 (and Theorem 3.3(2)) for `θ > 2 * Real.exp 1 * Real.log 2`**:
on `Bool` equipped with the fair-coin probability measure
`μ = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false`, the symmetric
zero-mean non-constant Rademacher variable `ξ b = if b then 1 else -1` satisfies
`IsSubWeibull ξ μ θ 1` for every `θ > 2 * Real.exp 1 * Real.log 2`, yet violates the claimed
tail probability bound with `ν₁ = (2 * Real.exp 1 / θ) ^ θ * 1` at `ε = 1`. -/
theorem exists_counterexample_subWeibull_tail_const {θ : ℝ}
    (hθ : 2 * Real.exp 1 * Real.log 2 < θ) :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (ξ : Bool → ℝ),
      ξ true ≠ ξ false ∧
      ∫ ω, ξ ω ∂μ = 0 ∧
      IsSubWeibull ξ μ θ 1 ∧
      ¬ IsSubWeibullTail ξ μ θ ((2 * Real.exp 1 / θ) ^ θ * 1) ∧
      2 * Real.exp (-((1 / ((2 * Real.exp 1 / θ) ^ θ * 1)) ^ (1 / θ))) <
        μ.real {ω | (1 : ℝ) ≤ |ξ ω|} := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hθ_pos : 0 < θ := lt_trans (by positivity) hθ
  have hdiv : (1 : ℝ) / ((2 * Real.exp 1 / θ) ^ θ * 1) = (θ / (2 * Real.exp 1)) ^ θ := by
    rw [mul_one, one_div, ← Real.inv_rpow (by positivity), inv_div]
  have hexp_lt : 2 * Real.exp (-((1 / ((2 * Real.exp 1 / θ) ^ θ * 1)) ^ (1 / θ))) < 1 := by
    rw [hdiv, ← Real.rpow_mul (by positivity), mul_one_div_cancel hθ_pos.ne', Real.rpow_one]
    have hgt : Real.log 2 < θ / (2 * Real.exp 1) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have hexp : Real.exp (-(θ / (2 * Real.exp 1))) < 1 / 2 := by
      calc Real.exp (-(θ / (2 * Real.exp 1)))
          < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (neg_lt_neg hgt)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    linarith
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, ENNReal.inv_two_add_inv_two]
  have hμ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let ξ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have habs : ∀ ω : Bool, |ξ ω| = 1 := by
    intro ω
    cases ω <;> simp [ξ]
  have hset : {ω : Bool | (1 : ℝ) ≤ |ξ ω|} = Set.univ := by
    ext ω
    simp [habs]
  have hmeas1 : μ.real {ω | (1 : ℝ) ≤ |ξ ω|} = 1 := by
    rw [hset, measureReal_def, hμ_univ, ENNReal.toReal_one]
  refine ⟨μ, hμ, ξ, by norm_num [ξ], ?_, ?_, ?_, hmeas1.symm ▸ hexp_lt⟩
  · have ht : Integrable ξ ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hf : Integrable ξ ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
      from rfl, integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ξ]
  · refine ⟨AEMeasurable.of_discrete, hθ_pos, one_pos, fun p hp ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    have hpow : (1 : ℝ) ≤ (1 * p ^ θ) ^ p := by
      rw [one_mul]
      exact Real.one_le_rpow (Real.one_le_rpow hp hθ_pos.le) hp0.le
    have hlint : ∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ p) ∂μ = 1 := by
      rw [show (fun ω ↦ ENNReal.ofReal (|ξ ω| ^ p)) = fun _ ↦ (1 : ℝ≥0∞) from
        funext fun ω ↦ by simp [habs], lintegral_const, one_mul, hμ_univ]
    rw [hlint, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hpow
  · rw [isSubWeibullTail_iff]
    rintro ⟨_, _, _, htail⟩
    have h1 := htail 1 one_pos
    rw [hset, hμ_univ] at h1
    have h1' := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    rw [ENNReal.toReal_one] at h1'
    linarith

private lemma tail_bound_aux {ξ : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ ν₂ ε c : ℝ} (h : IsSubWeibull ξ μ θ ν₂) (hε : 0 < ε) (hc : 0 < c)
    (hc_exp : 2 * Real.exp 1 / θ ≤ c) (hc_log : 1 / Real.log 2 ≤ c) :
    μ.real {ω | ε ≤ |ξ ω|} ≤ 2 * Real.exp (-((ε / (c ^ θ * ν₂)) ^ (1 / θ))) := by
  have hθ := h.2.1
  have hν₂ := h.2.2.1
  set u : ℝ := (ε / ν₂) ^ (1 / θ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos hε hν₂) _
  have hu_pow : u ^ θ = ε / ν₂ := by
    rw [← Real.rpow_mul (div_pos hε hν₂).le, one_div_mul_cancel hθ.ne', Real.rpow_one]
  set t : ℝ := (ε / (c ^ θ * ν₂)) ^ (1 / θ)
  have ht_eq : t = u / c := by
    have hdiv : ε / (c ^ θ * ν₂) = (ε / ν₂) / c ^ θ := by ring
    rw [show t = (ε / (c ^ θ * ν₂)) ^ (1 / θ) from rfl, hdiv,
      Real.div_rpow (div_pos hε hν₂).le (Real.rpow_pos_of_pos hc θ).le,
      ← Real.rpow_mul hc.le, mul_one_div_cancel hθ.ne', Real.rpow_one]
  have hrate_c : 1 / c ≤ θ / (2 * Real.exp 1) := by
    calc 1 / c ≤ 1 / (2 * Real.exp 1 / θ) :=
          one_div_le_one_div_of_le (by positivity) hc_exp
      _ = θ / (2 * Real.exp 1) := by rw [one_div_div]
  by_cases ht_le : t ≤ Real.log 2
  · have h1le : (1 : ℝ) ≤ 2 * Real.exp (-t) := by
      have hexp : Real.exp (-Real.log 2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (neg_le_neg ht_le)
      rw [Real.exp_neg, Real.exp_log two_pos] at hexp
      linarith
    exact (measureReal_mono (Set.subset_univ _)).trans (by simpa using h1le)
  · push Not at ht_le
    have ht_pos : 0 < t := (Real.log_pos one_lt_two).trans ht_le
    by_cases hu_ge : Real.exp 1 ≤ u
    · set p : ℝ := u / Real.exp 1
      have hp1 : 1 ≤ p := (one_le_div (Real.exp_pos 1)).mpr hu_ge
      have hmk := markov_rpow_le h hε hp1
      have hratio : (ν₂ * p ^ θ) / ε = Real.exp (-θ) := by
        have hε_eq : ε = ν₂ * u ^ θ := by
          rw [hu_pow]
          field_simp [hν₂.ne']
        rw [hε_eq, mul_div_mul_left _ _ hν₂.ne', ← Real.div_rpow (by positivity) hu_pos.le]
        have hp_div : p / u = (Real.exp 1)⁻¹ := by
          dsimp only [p]
          field_simp [hu_pos.ne']
        rw [hp_div, Real.inv_rpow (Real.exp_pos 1).le, Real.rpow_def_of_pos (Real.exp_pos 1),
          Real.log_exp, one_mul, ← Real.exp_neg]
      have hmk_exp : ((ν₂ * p ^ θ) / ε) ^ p = Real.exp (-(θ * u / Real.exp 1)) := by
        rw [hratio, ← Real.exp_mul]
        congr 1
        dsimp only [p]
        ring
      have hrate : t ≤ θ * u / Real.exp 1 := by
        rw [ht_eq, div_eq_mul_inv]
        rw [one_div] at hrate_c
        calc u * c⁻¹ ≤ u * (θ / (2 * Real.exp 1)) := mul_le_mul_of_nonneg_left hrate_c hu_pos.le
          _ = (θ * u / Real.exp 1) / 2 := by ring
          _ ≤ θ * u / Real.exp 1 := half_le_self (by positivity)
      calc μ.real {ω | ε ≤ |ξ ω|}
          ≤ ((ν₂ * p ^ θ) / ε) ^ p := hmk
        _ = Real.exp (-(θ * u / Real.exp 1)) := hmk_exp
        _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (neg_le_neg hrate)
        _ ≤ 2 * Real.exp (-t) := le_mul_of_one_le_left (Real.exp_nonneg _) one_le_two
    · push Not at hu_ge
      have hmk := markov_rpow_le h hε le_rfl
      have hmk_exp : ((ν₂ * (1 : ℝ) ^ θ) / ε) ^ (1 : ℝ) = Real.exp (-(θ * Real.log u)) := by
        rw [Real.one_rpow, mul_one, Real.rpow_one]
        have hε_eq : ε = ν₂ * u ^ θ := by
          rw [hu_pow]
          field_simp [hν₂.ne']
        rw [hε_eq, div_mul_cancel_left₀ hν₂.ne', Real.rpow_def_of_pos hu_pos, Real.exp_neg,
          mul_comm (Real.log u) θ]
      set u₀ : ℝ := c * Real.log 2
      have hu₀_ge1 : 1 ≤ u₀ := by
        dsimp only [u₀]
        calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 :=
              (one_div_mul_cancel (Real.log_pos one_lt_two).ne').symm
          _ ≤ c * Real.log 2 := mul_le_mul_of_nonneg_right hc_log (Real.log_pos one_lt_two).le
      have hu₀_pos : 0 < u₀ := by linarith
      have hu₀_lt_u : u₀ < u := by
        rw [ht_eq] at ht_le
        linarith [(lt_div_iff₀ hc).mp ht_le]
      have hlog_u : (u - u₀) / (2 * Real.exp 1) ≤ Real.log u := by
        have h1 : 1 - u₀ / u ≤ Real.log (u / u₀) := by
          have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hu₀_pos hu_pos)
          rw [Real.log_div hu₀_pos.ne' hu_pos.ne'] at hlog_sub
          rw [Real.log_div hu_pos.ne' hu₀_pos.ne']
          linarith
        have h2 : (u - u₀) / u = 1 - u₀ / u := by field_simp [hu_pos.ne']
        have h3 : (u - u₀) / (2 * Real.exp 1) ≤ (u - u₀) / u :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hu₀_lt_u.le) hu_pos (by linarith)
        have hlog0 : 0 ≤ Real.log u₀ := Real.log_nonneg hu₀_ge1
        rw [Real.log_div hu_pos.ne' hu₀_pos.ne'] at h1
        linarith
      have htheta_log : t - Real.log 2 ≤ θ * Real.log u := by
        calc t - Real.log 2 = (u - u₀) / c := by
              rw [ht_eq]
              dsimp only [u₀]
              field_simp [hc.ne']
          _ = (1 / c) * (u - u₀) := by ring
          _ ≤ (θ / (2 * Real.exp 1)) * (u - u₀) :=
              mul_le_mul_of_nonneg_right hrate_c (sub_nonneg.mpr hu₀_lt_u.le)
          _ = θ * ((u - u₀) / (2 * Real.exp 1)) := by ring
          _ ≤ θ * Real.log u := mul_le_mul_of_nonneg_left hlog_u hθ.le
      calc μ.real {ω | ε ≤ |ξ ω|}
          ≤ ((ν₂ * (1 : ℝ) ^ θ) / ε) ^ (1 : ℝ) := hmk
        _ = Real.exp (-(θ * Real.log u)) := hmk_exp
        _ ≤ Real.exp (Real.log 2 - t) := Real.exp_le_exp.mpr (by linarith)
        _ = 2 * Real.exp (-t) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log two_pos]

/-- **Repaired Lemma 3.4 ((c2) → (c1), sharp for all `θ > 0`)**: on a probability space,
`IsSubWeibull ξ μ θ ν₂` implies `IsSubWeibullTail ξ μ θ (subWeibullConst θ * ν₂)`. -/
theorem isSubWeibullTail_of_isSubWeibull {ξ : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ ν₂ : ℝ} (h : IsSubWeibull ξ μ θ ν₂) :
    IsSubWeibullTail ξ μ θ (subWeibullConst θ * ν₂) := by
  have hθ := h.2.1
  have hν₂ := h.2.2.1
  set c : ℝ := max (2 * Real.exp 1 / θ) (1 / Real.log 2)
  have hc : 0 < c := lt_of_lt_of_le (one_div_pos.mpr (Real.log_pos one_lt_two)) (le_max_right _ _)
  rw [isSubWeibullTail_iff_measureReal]
  refine ⟨h.1, hθ, mul_pos (subWeibullConst_pos θ) hν₂, fun ε hε ↦ ?_⟩
  simpa only [subWeibullConst_def] using
    tail_bound_aux h hε hc (le_max_left _ _) (le_max_right _ _)

/-- **Lemma 3.4 ((c2) → (c1) on `0 < θ ≤ 2 * Real.exp 1 * Real.log 2`)**: when
`θ ≤ 2 * Real.exp 1 * Real.log 2`, the factor `(2 * Real.exp 1 / θ) ^ θ * ν₂` holds. -/
theorem isSubWeibullTail_of_isSubWeibull_of_le {ξ : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ ν₂ : ℝ} (h : IsSubWeibull ξ μ θ ν₂) (hle : θ ≤ 2 * Real.exp 1 * Real.log 2) :
    IsSubWeibullTail ξ μ θ ((2 * Real.exp 1 / θ) ^ θ * ν₂) := by
  rw [← subWeibullConst_eq_of_le h.2.1 hle]
  exact isSubWeibullTail_of_isSubWeibull h

/-- **Lemma 3.4 ((c1) → (c2))**: on a probability space, `IsSubWeibullTail ξ μ θ ν₁` implies
`IsSubWeibull ξ μ θ (2 * Real.exp 2 * (θ + 2) ^ (θ + 2) * ν₁)`. -/
theorem isSubWeibull_of_isSubWeibullTail {ξ : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ ν₁ : ℝ} (h : IsSubWeibullTail ξ μ θ ν₁) :
    IsSubWeibull ξ μ θ (2 * Real.exp 2 * (θ + 2) ^ (θ + 2) * ν₁) := by
  obtain ⟨hξ, hsw⟩ := isSubWeibullTail_iff_hasSubWeibullTail.mp h
  have hθ := h.2.1
  have hν₁ := h.2.2.1
  set C : ℝ := 2 * Real.exp 2 * (θ + 2) ^ (θ + 2) * ν₁
  have hC_pos : 0 < C := by positivity
  refine ⟨hξ, hθ, hC_pos, fun p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hmom := hsw.lintegral_abs_rpow_le hξ hp0
  have hdiv : p / (1 / θ) + 1 = p * θ + 1 := by field_simp
  rw [hdiv] at hmom
  refine hmom.trans (ENNReal.ofReal_le_ofReal ?_)
  have hgam : Real.Gamma (p * θ + 1) ≤ (p * θ + 2) ^ (p * θ + 2) := by
    by_cases h2 : p * θ + 1 ≤ 2
    · have h1 := gamma_le_one_of_mem_Icc ⟨by linarith [mul_pos hp0 hθ], h2⟩
      have hgt1 : 1 ≤ p * θ + 2 := by linarith [mul_pos hp0 hθ]
      exact h1.trans (Real.one_le_rpow hgt1 (by positivity))
    · push Not at h2
      have hgt := Real.Gamma_le_add_one_rpow h2.le
      simpa only [show p * θ + 1 + 1 = p * θ + 2 by ring] using hgt
  have hbase : p * θ + 2 ≤ p * (θ + 2) := by nlinarith
  have hpow_g : (p * θ + 2) ^ (p * θ + 2) ≤ (p * (θ + 2)) ^ (p * θ + 2) :=
    Real.rpow_le_rpow (by positivity) hbase (by positivity)
  have hp_exp : p ≤ Real.exp p := (lt_add_one p).le.trans (Real.add_one_le_exp p)
  have hp2 : p ^ (2 : ℝ) ≤ (Real.exp 2) ^ p := by
    calc p ^ (2 : ℝ) ≤ (Real.exp p) ^ (2 : ℝ) := Real.rpow_le_rpow hp0.le hp_exp zero_le_two
      _ = Real.exp (2 * p) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos p), Real.log_exp]
          ring_nf
      _ = (Real.exp 2) ^ p := by
          rw [Real.rpow_def_of_pos (Real.exp_pos 2), Real.log_exp]
  have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hp
  have hth2 : (θ + 2) ^ (2 : ℝ) ≤ ((θ + 2) ^ (2 : ℝ)) ^ p := by
    have h1le : 1 ≤ (θ + 2) ^ (2 : ℝ) := Real.one_le_rpow (by linarith) zero_le_two
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1le hp
  have hgam_mul : 2 * Real.Gamma (p * θ + 1) ≤
      (2 * Real.exp 2 * (θ + 2) ^ (θ + 2)) ^ p * (p ^ θ) ^ p := by
    calc 2 * Real.Gamma (p * θ + 1)
        ≤ 2 * (p * (θ + 2)) ^ (p * θ + 2) :=
            mul_le_mul_of_nonneg_left (hgam.trans hpow_g) zero_le_two
      _ = 2 * ((p * (θ + 2)) ^ (p * θ) * (p * (θ + 2)) ^ (2 : ℝ)) := by
            rw [Real.rpow_add (by positivity)]
      _ = 2 * ((p ^ (p * θ) * (θ + 2) ^ (p * θ)) *
            (p ^ (2 : ℝ) * (θ + 2) ^ (2 : ℝ))) := by
            rw [Real.mul_rpow hp0.le (by positivity), Real.mul_rpow hp0.le (by positivity)]
      _ = (2 * p ^ (2 : ℝ) * (θ + 2) ^ (2 : ℝ)) * ((θ + 2) ^ (θ * p) * p ^ (θ * p)) := by
            rw [mul_comm p θ]
            ring
      _ ≤ ((2 : ℝ) ^ p * (Real.exp 2) ^ p * ((θ + 2) ^ (2 : ℝ)) ^ p) *
            (((θ + 2) ^ θ) ^ p * (p ^ θ) ^ p) := by
            have h1 : 2 * p ^ (2 : ℝ) * (θ + 2) ^ (2 : ℝ) ≤
                (2 : ℝ) ^ p * (Real.exp 2) ^ p * ((θ + 2) ^ (2 : ℝ)) ^ p :=
              mul_le_mul (mul_le_mul h2p hp2 (by positivity) (by positivity)) hth2
                (by positivity) (by positivity)
            have h2 : (θ + 2) ^ (θ * p) * p ^ (θ * p) = ((θ + 2) ^ θ) ^ p * (p ^ θ) ^ p := by
              rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hp0.le]
            rw [← h2]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((2 * Real.exp 2) ^ p * (((θ + 2) ^ θ) ^ p * ((θ + 2) ^ (2 : ℝ)) ^ p)) * (p ^ θ) ^ p := by
            rw [Real.mul_rpow zero_le_two (Real.exp_pos 2).le]
            ring
      _ = (2 * Real.exp 2 * (θ + 2) ^ (θ + 2)) ^ p * (p ^ θ) ^ p := by
            rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_add (by positivity),
              ← Real.mul_rpow (by positivity) (by positivity)]
  calc 2 * ν₁ ^ p * Real.Gamma (p * θ + 1)
      = ν₁ ^ p * (2 * Real.Gamma (p * θ + 1)) := by ring
    _ ≤ ν₁ ^ p * ((2 * Real.exp 2 * (θ + 2) ^ (θ + 2)) ^ p * (p ^ θ) ^ p) :=
        mul_le_mul_of_nonneg_left hgam_mul (by positivity)
    _ = (C * p ^ θ) ^ p := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow hν₁.le (by positivity)]
        congr 1
        dsimp only [C]
        ring

/-- **Lemma 3.4 (Equivalence of (c1) and (c2))**: on a probability space, existence of a
tail-bound parameter `ν₁` for `IsSubWeibullTail ξ μ θ ν₁` is equivalent to existence of a
moment-growth parameter `ν₂` for `IsSubWeibull ξ μ θ ν₂`. -/
theorem isSubWeibull_iff_isSubWeibullTail {ξ : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ℝ} :
    (∃ ν₂ : ℝ, IsSubWeibull ξ μ θ ν₂) ↔ (∃ ν₁ : ℝ, IsSubWeibullTail ξ μ θ ν₁) :=
  ⟨fun ⟨ν₂, h⟩ ↦ ⟨subWeibullConst θ * ν₂, isSubWeibullTail_of_isSubWeibull h⟩,
   fun ⟨ν₁, h⟩ ↦ ⟨2 * Real.exp 2 * (θ + 2) ^ (θ + 2) * ν₁, isSubWeibull_of_isSubWeibullTail h⟩⟩

/-- **Real vs integer moment equivalence**: on a probability space, polynomial moment bounds for
all natural orders `k ≥ 1` are equivalent to `IsSubWeibull` for all real orders `p ≥ 1`. -/
theorem isSubWeibull_nat_iff_real {ξ : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ℝ} :
    (∃ ν₂ : ℝ, IsSubWeibull ξ μ θ ν₂) ↔
      AEMeasurable ξ μ ∧ 0 < θ ∧ ∃ ν' : ℝ, 0 < ν' ∧ ∀ k : ℕ, 1 ≤ k →
        ∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ (k : ℝ)) ∂μ ≤
          ENNReal.ofReal ((ν' * (k : ℝ) ^ θ) ^ (k : ℝ)) := by
  refine ⟨fun ⟨ν₂, h⟩ ↦ ⟨h.1, h.2.1, ν₂, h.2.2.1, fun k hk ↦
      h.2.2.2 (k : ℝ) (Nat.one_le_cast.mpr hk)⟩, ?_⟩
  rintro ⟨hξ, hθ, ν', hν', hnat⟩
  refine ⟨2 ^ θ * ν', isSubWeibull_iff_eLpNorm.mpr ⟨hξ, hθ, by positivity, fun p hp ↦ ?_⟩⟩
  let k : ℕ := Nat.ceil p
  have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.mpr (by linarith)
  have hpk : p ≤ (k : ℝ) := Nat.le_ceil p
  have hk_lt : (k : ℝ) < p + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk_le2p : (k : ℝ) ≤ 2 * p := by linarith
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hp0 : 0 < p := by linarith
  have hk_norm : eLpNorm ξ (ENNReal.ofReal k) μ ≤ ENNReal.ofReal (ν' * (k : ℝ) ^ θ) := by
    have hk_ne0 : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.mpr hk0).ne'
    have hk_ne_top : ENNReal.ofReal k ≠ ∞ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_eLpNorm' hk_ne0 hk_ne_top hξ.aestronglyMeasurable, eLpNorm',
      ENNReal.toReal_ofReal hk0.le]
    have hrew : ∫⁻ a, ‖ξ a‖ₑ ^ (k : ℝ) ∂μ = ∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ (k : ℝ)) ∂μ :=
      lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hk0.le]
    rw [hrew]
    calc (∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ (k : ℝ)) ∂μ) ^ (1 / (k : ℝ))
        ≤ (ENNReal.ofReal ((ν' * (k : ℝ) ^ θ) ^ (k : ℝ))) ^ (1 / (k : ℝ)) :=
          ENNReal.rpow_le_rpow (hnat k hk1) (one_div_nonneg.mpr hk0.le)
      _ = ENNReal.ofReal ((ν' * (k : ℝ) ^ θ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) := rfl
      _ = ENNReal.ofReal (ν' * (k : ℝ) ^ θ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hk0.le),
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hk0.ne', Real.rpow_one]
  have hmono : eLpNorm ξ (ENNReal.ofReal p) μ ≤ eLpNorm ξ (ENNReal.ofReal k) μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpk)
  have hkr : ν' * (k : ℝ) ^ θ ≤ (2 ^ θ * ν') * p ^ θ := by
    calc ν' * (k : ℝ) ^ θ ≤ ν' * (2 * p) ^ θ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk0.le hk_le2p hθ.le) hν'.le
      _ = (2 ^ θ * ν') * p ^ θ := by
          rw [Real.mul_rpow zero_le_two hp0.le]
          ring
  exact hmono.trans (hk_norm.trans (ENNReal.ofReal_le_ofReal hkr))

end TailEquivalence

/-! ### Lemma 3.5 & Lemma 3.6: Inclusion and closure properties -/

section InclusionAndClosure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Lemma 3.5 (Sub-Weibull Inclusion)**: if `ξ ~ subW(θ, ν)` and `θ ≤ θ'`, `ν ≤ ν'`, then
`ξ ~ subW(θ', ν')`. -/
theorem IsSubWeibull.mono {ξ : Ω → ℝ} {μ : Measure Ω} {θ ν θ' ν' : ℝ}
    (h : IsSubWeibull ξ μ θ ν) (hθ : θ ≤ θ') (hν : ν ≤ ν') :
    IsSubWeibull ξ μ θ' ν' := by
  have hν0 : 0 < ν := h.2.2.1
  have hθ0 : 0 < θ := h.2.1
  refine ⟨h.1, hθ0.trans_le hθ, hν0.trans_le hν, fun p hp ↦ ?_⟩
  refine (h.2.2.2 p hp).trans (ENNReal.ofReal_le_ofReal ?_)
  have hp0 : 0 < p := by linarith
  have hpow : p ^ θ ≤ p ^ θ' := Real.rpow_le_rpow_of_exponent_le hp hθ
  have hmul : ν * p ^ θ ≤ ν' * p ^ θ' :=
    mul_le_mul hν hpow (by positivity) (hν0.trans_le hν).le
  exact Real.rpow_le_rpow (by positivity) hmul hp0.le

/-- **Lemma 3.6(1) (Sum Closure)**: if `ξ₁ ~ subW(θ₁, ν₁)` and `ξ₂ ~ subW(θ₂, ν₂)` (possibly
coupled on the same probability/measure space), then `ξ₁ + ξ₂ ~ subW(max θ₁ θ₂, ν₁ + ν₂)`. -/
theorem IsSubWeibull.add {ξ₁ ξ₂ : Ω → ℝ} {μ : Measure Ω} {θ₁ ν₁ θ₂ ν₂ : ℝ}
    (h₁ : IsSubWeibull ξ₁ μ θ₁ ν₁) (h₂ : IsSubWeibull ξ₂ μ θ₂ ν₂) :
    IsSubWeibull (fun ω ↦ ξ₁ ω + ξ₂ ω) μ (max θ₁ θ₂) (ν₁ + ν₂) := by
  have h₁' := h₁.mono (le_max_left θ₁ θ₂) le_rfl
  have h₂' := h₂.mono (le_max_right θ₁ θ₂) le_rfl
  have hθ₁ : 0 < θ₁ := h₁.2.1
  have hν₁ : 0 < ν₁ := h₁.2.2.1
  have hν₂ : 0 < ν₂ := h₂.2.2.1
  rw [isSubWeibull_iff_eLpNorm] at h₁' h₂' ⊢
  refine ⟨h₁.1.add h₂.1, lt_of_lt_of_le hθ₁ (le_max_left _ _), add_pos hν₁ hν₂,
    fun p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have htri : eLpNorm (ξ₁ + ξ₂) (ENNReal.ofReal p) μ ≤
      eLpNorm ξ₁ (ENNReal.ofReal p) μ + eLpNorm ξ₂ (ENNReal.ofReal p) μ :=
    eLpNorm_add_le hp1
  calc eLpNorm (fun ω ↦ ξ₁ ω + ξ₂ ω) (ENNReal.ofReal p) μ
      ≤ eLpNorm ξ₁ (ENNReal.ofReal p) μ + eLpNorm ξ₂ (ENNReal.ofReal p) μ := htri
    _ ≤ ENNReal.ofReal (ν₁ * p ^ max θ₁ θ₂) + ENNReal.ofReal (ν₂ * p ^ max θ₁ θ₂) :=
        add_le_add (h₁'.2.2.2 p hp) (h₂'.2.2.2 p hp)
    _ = ENNReal.ofReal ((ν₁ + ν₂) * p ^ max θ₁ θ₂) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

/-- The sub-Weibull product scaling factor
`ψ(θ₁, θ₂) = (θ₁ + θ₂) ^ (θ₁ + θ₂) / (θ₁ ^ θ₁ * θ₂ ^ θ₂)` from Lemma 3.6(2). -/
def psiSubWeibull (θ₁ θ₂ : ℝ) : ℝ :=
  (θ₁ + θ₂) ^ (θ₁ + θ₂) / (θ₁ ^ θ₁ * θ₂ ^ θ₂)

/-- Definitional unfolding of `Papers.arxiv_2212_02693.psiSubWeibull`. -/
theorem psiSubWeibull_def (θ₁ θ₂ : ℝ) :
    psiSubWeibull θ₁ θ₂ = (θ₁ + θ₂) ^ (θ₁ + θ₂) / (θ₁ ^ θ₁ * θ₂ ^ θ₂) :=
  rfl

/-- Positivity of `Papers.arxiv_2212_02693.psiSubWeibull` for `0 < θ₁, θ₂`. -/
theorem psiSubWeibull_pos {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    0 < psiSubWeibull θ₁ θ₂ := by
  dsimp only [psiSubWeibull]
  positivity

/-- **Lemma 3.6(2) (Product Closure)**: if `ξ₁ ~ subW(θ₁, ν₁)` and `ξ₂ ~ subW(θ₂, ν₂)` (possibly
coupled), then `ξ₁ * ξ₂ ~ subW(θ₁ + θ₂, psiSubWeibull θ₁ θ₂ * ν₁ * ν₂)`. -/
theorem IsSubWeibull.mul {ξ₁ ξ₂ : Ω → ℝ} {μ : Measure Ω} {θ₁ ν₁ θ₂ ν₂ : ℝ}
    (h₁ : IsSubWeibull ξ₁ μ θ₁ ν₁) (h₂ : IsSubWeibull ξ₂ μ θ₂ ν₂) :
    IsSubWeibull (fun ω ↦ ξ₁ ω * ξ₂ ω) μ (θ₁ + θ₂) (psiSubWeibull θ₁ θ₂ * ν₁ * ν₂) := by
  have hθ₁ := h₁.2.1
  have hθ₂ := h₂.2.1
  have hν₁ := h₁.2.2.1
  have hν₂ := h₂.2.2.1
  set r : ℝ := (θ₁ + θ₂) / θ₁
  set s : ℝ := (θ₁ + θ₂) / θ₂
  have hr1 : 1 < r := (one_lt_div hθ₁).mpr (by linarith)
  have hinv_sum : r⁻¹ + s⁻¹ = 1 := by
    dsimp only [r, s]
    field_simp
  have hconj : r.HolderConjugate s := Real.holderConjugate_iff.mpr ⟨hr1, hinv_sum⟩
  refine ⟨h₁.1.mul h₂.1, add_pos hθ₁ hθ₂,
    mul_pos (mul_pos (psiSubWeibull_pos hθ₁ hθ₂) hν₁) hν₂, fun p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hpr : 1 ≤ p * r := by nlinarith
  have hps : 1 ≤ p * s := by nlinarith [(one_lt_div hθ₂).mpr (by linarith : θ₂ < θ₁ + θ₂)]
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (|ξ₁ ω| ^ p)
  let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (|ξ₂ ω| ^ p)
  have hf_meas : AEMeasurable f μ :=
    ((continuous_abs.measurable.comp_aemeasurable h₁.1).pow_const p).ennreal_ofReal
  have hg_meas : AEMeasurable g μ :=
    ((continuous_abs.measurable.comp_aemeasurable h₂.1).pow_const p).ennreal_ofReal
  have hprod : ∫⁻ ω, ENNReal.ofReal (|ξ₁ ω * ξ₂ ω| ^ p) ∂μ = ∫⁻ ω, (f * g) ω ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    simp only [f, g, Pi.mul_apply, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p)]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf_meas hg_meas
  have hfr_eq : (fun ω ↦ f ω ^ r) = fun ω ↦ ENNReal.ofReal (|ξ₁ ω| ^ (p * r)) := by
    ext ω
    dsimp only [f]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p) hconj.nonneg,
      ← Real.rpow_mul (abs_nonneg _)]
  have hgs_eq : (fun ω ↦ g ω ^ s) = fun ω ↦ ENNReal.ofReal (|ξ₂ ω| ^ (p * s)) := by
    ext ω
    dsimp only [g]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p) hconj.symm.nonneg,
      ← Real.rpow_mul (abs_nonneg _)]
  rw [hfr_eq] at hholder
  rw [hgs_eq] at hholder
  have hb₁ := (ENNReal.rpow_le_rpow (h₁.2.2.2 (p * r) hpr) (one_div_nonneg.mpr hconj.nonneg))
  have hb₂ := (ENNReal.rpow_le_rpow (h₂.2.2.2 (p * s) hps) (one_div_nonneg.mpr hconj.symm.nonneg))
  have h1_simp : ENNReal.ofReal ((ν₁ * (p * r) ^ θ₁) ^ (p * r)) ^ (1 / r) =
      ENNReal.ofReal ((ν₁ * (p * r) ^ θ₁) ^ p) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hconj.nonneg),
      ← Real.rpow_mul (by positivity), mul_assoc p r (1 / r),
      mul_one_div_cancel hconj.ne_zero, mul_one]
  have h2_simp : ENNReal.ofReal ((ν₂ * (p * s) ^ θ₂) ^ (p * s)) ^ (1 / s) =
      ENNReal.ofReal ((ν₂ * (p * s) ^ θ₂) ^ p) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hconj.symm.nonneg),
      ← Real.rpow_mul (by positivity), mul_assoc p s (1 / s),
      mul_one_div_cancel hconj.symm.ne_zero, mul_one]
  rw [h1_simp] at hb₁
  rw [h2_simp] at hb₂
  rw [hprod]
  refine hholder.trans ((mul_le_mul' hb₁ hb₂).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  have hpsi_eq : psiSubWeibull θ₁ θ₂ = r ^ θ₁ * s ^ θ₂ := by
    dsimp only [psiSubWeibull, r, s]
    rw [Real.div_rpow (by positivity) hθ₁.le, Real.div_rpow (by positivity) hθ₂.le,
      div_mul_div_comm, ← Real.rpow_add (by positivity)]
  rw [hpsi_eq, Real.mul_rpow hp0.le hconj.nonneg, Real.mul_rpow hp0.le hconj.symm.nonneg,
    Real.rpow_add hp0]
  ring

/-- **Lemma 3.6(3) (Scalar Multiplication Closure)**: if `ξ ~ subW(θ, ν)` and `c ≠ 0`, then
`c * ξ ~ subW(θ, |c| * ν)`. -/
theorem IsSubWeibull.const_mul {ξ : Ω → ℝ} {μ : Measure Ω} {θ ν : ℝ}
    (h : IsSubWeibull ξ μ θ ν) {c : ℝ} (hc : c ≠ 0) :
    IsSubWeibull (fun ω ↦ c * ξ ω) μ θ (|c| * ν) := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hν : 0 < ν := h.2.2.1
  refine ⟨h.1.const_mul c, h.2.1, mul_pos hc_pos hν, fun p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hrew : (fun ω ↦ ENNReal.ofReal (|c * ξ ω| ^ p)) =
      fun ω ↦ ENNReal.ofReal (|c| ^ p) * ENNReal.ofReal (|ξ ω| ^ p) := by
    ext ω
    rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (ξ ω)),
      ENNReal.ofReal_mul (by positivity)]
  rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (h.2.2.2 p hp) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  ring

/-- **Finite weighted sum closure**: a finite linear combination `∑ i ∈ s, a i * ξ i` with
nonnegative weights `a i ≥ 0` and `∑ i ∈ s, a i * ν i ≤ B` (`0 < B`) of `subW(θ, ν i)` variables
satisfies `subW(θ, B)`. -/
theorem IsSubWeibull.finset_sum_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} {ξ : ι → Ω → ℝ}
    {μ : Measure Ω} {θ : ℝ} {ν : ι → ℝ} {B : ℝ} (hθ : 0 < θ) (hB : 0 < B)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hξ : ∀ i ∈ s, IsSubWeibull (ξ i) μ θ (ν i))
    (hsum : ∑ i ∈ s, a i * ν i ≤ B) :
    IsSubWeibull (fun ω ↦ ∑ i ∈ s, a i * ξ i ω) μ θ B := by
  have hmeas : AEMeasurable (fun ω ↦ ∑ i ∈ s, a i * ξ i ω) μ := by
    classical
    have hterm : ∀ i ∈ s, AEMeasurable (fun ω ↦ a i * ξ i ω) μ :=
      fun i hi ↦ (hξ i hi).1.const_mul (a i)
    clear ha hξ hsum
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
        have hsum_eq : (fun ω ↦ ∑ j ∈ insert i t, a j * ξ j ω) =
            fun ω ↦ a i * ξ i ω + ∑ j ∈ t, a j * ξ j ω := by
          ext ω
          exact Finset.sum_insert hi
        rw [hsum_eq]
        exact (hterm i (Finset.mem_insert_self i t)).add
          (ih fun j hj ↦ hterm j (Finset.mem_insert_of_mem hj))
  rw [isSubWeibull_iff_eLpNorm]
  refine ⟨hmeas, hθ, hB, fun p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hfn_eq : (fun ω ↦ ∑ i ∈ s, a i * ξ i ω) = ∑ i ∈ s, (fun ω ↦ a i * ξ i ω) := by
    ext ω
    simp [Finset.sum_apply]
  rw [hfn_eq]
  have htri : eLpNorm (∑ i ∈ s, fun ω ↦ a i * ξ i ω) (ENNReal.ofReal p) μ ≤
      ∑ i ∈ s, eLpNorm (fun ω ↦ a i * ξ i ω) (ENNReal.ofReal p) μ :=
    eLpNorm_sum_le hp1
  have hterm_le : ∀ i ∈ s, eLpNorm (fun ω ↦ a i * ξ i ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (a i * ν i * p ^ θ) := by
    intro i hi
    have hai : 0 ≤ a i := ha i hi
    rcases hai.eq_or_lt with hai0 | hai_pos
    · simp [← hai0]
    · have hcm := isSubWeibull_iff_eLpNorm.mp ((hξ i hi).const_mul hai_pos.ne')
      rw [abs_of_pos hai_pos] at hcm
      exact hcm.2.2.2 p hp
  have hsum_enn : ∑ i ∈ s, eLpNorm (fun ω ↦ a i * ξ i ω) (ENNReal.ofReal p) μ ≤
      ∑ i ∈ s, ENNReal.ofReal (a i * ν i * p ^ θ) :=
    Finset.sum_le_sum hterm_le
  have hnonneg : ∀ i ∈ s, 0 ≤ a i * ν i * p ^ θ := fun i hi ↦
    mul_nonneg (mul_nonneg (ha i hi) (hξ i hi).2.2.1.le) (by positivity)
  have hofReal_sum : ∑ i ∈ s, ENNReal.ofReal (a i * ν i * p ^ θ) =
      ENNReal.ofReal (∑ i ∈ s, a i * ν i * p ^ θ) :=
    (ENNReal.ofReal_sum_of_nonneg hnonneg).symm
  have hreal_le : ∑ i ∈ s, a i * ν i * p ^ θ ≤ B * p ^ θ := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum (by positivity)
  exact htri.trans (hsum_enn.trans (hofReal_sum ▸ ENNReal.ofReal_le_ofReal hreal_le))

end InclusionAndClosure

end

end Papers.arxiv_2212_02693
