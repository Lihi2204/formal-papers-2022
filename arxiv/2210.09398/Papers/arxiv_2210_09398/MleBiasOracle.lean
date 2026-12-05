module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Yang, Xinqiao Liu, Haoyu Wei,
   "Concentration inequalities of MLE and robust MLE", arXiv:2210.09398,
   https://arxiv.org/abs/2210.09398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2210_09398.MleConcentration
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Mardia MLE Bias Expansion, Oracle Inequalities, and Sub-Exponential Counterexample

Formalizes the asymptotic MLE bias expansion of Mardia, Southworth, and Taylor (1999, eq. (8)),
Corollary 2 (`\label{cor:error}`) of Yang, Liu, and Wei (`arXiv:2210.09398`, Section 2.1,
L188–204, and Section 3, L405–421), and a concrete Rademacher counterexample to the literal
`\log(1/\delta)` threshold in `\label{eq:subEbias}` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.09398».mardia_mle_bias_expansion`: signed Mardia (1999) eq. (8) bias
  expansion $\mathrm{E}[\hat{\theta}_n] - \theta^* =
  \kappa(X, \theta^*) / (2 n I(\theta^*)^2) + O(n^{-3/2})$.
* `Papers.«arxiv-2210.09398».tendsto_mul_integral_mle_sub_true_eq_scoreSkewness`: absolute
  bias bound $|\mathrm{E}[\hat{\theta}_n] - \theta^*| \le |\kappa(X, \theta^*)| /
  (2 n I(\theta^*)^2) + \mathrm{rem}(n)$ with $n \cdot \mathrm{rem}(n) \to 0$.
* `Papers.«arxiv-2210.09398».mle_subGaussian_oracle_inequality`: Corollary 2 sub-Gaussian oracle
  inequality for $|\hat{\theta}_n - \theta^*|$.
* `Papers.«arxiv-2210.09398».mle_subExponential_oracle_inequality`: repaired Corollary 2
  sub-exponential oracle inequality (`\label{eq:subEbias}` with $\log(2 / \delta)$).
* `Papers.«arxiv-2210.09398».exists_counterexample_literal_subEbias_log_one_div`: Rademacher
  counterexample refuting literal `\label{eq:subEbias}` with $\log(1 / \delta)$.

## Source correspondence

* `main.tex` Section 2.1 (L188–203, Corollary `\label{cor:error}`,
  eq. `\label{eq:subEbias}`) and Section 3 (L405–421).

## Formalization notes

* In `main.tex` (`\label{eq:subEbias}`, L197–199, L418), Corollary 2
  uses $\log(1 / \delta)$ rather than $\log(2 / \delta)$ for the two-sided quantile bound;
  `mle_subExponential_oracle_inequality` proves the repaired $\log(2 / \delta)$ bound and
  `exists_counterexample_literal_subEbias_log_one_div` refutes the literal $\log(1 / \delta)$ form.
-/

public section

namespace Papers.arxiv_2210_09398

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology

/-! ### 1. Elementary Four-Factor $L^4$ Hölder and Centered I.I.D. Moment Bounds -/

section LpMoments

private lemma abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

private lemma pow_four_nonneg_val (x : ℝ) : 0 ≤ x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _

private lemma am_gm_four {a b c d : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c)
    (_hd : 0 ≤ d) : 4 * (a * b * c * d) ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a * b - c * d)]

private lemma integrable_pow_four_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 P) : Integrable (fun ω ↦ f ω ^ 4) P := by
  refine (hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr (ae_of_all P fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, abs_pow_four]

private lemma integrable_pow_four_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf_m : AEStronglyMeasurable f P) (hg_m : AEStronglyMeasurable g P)
    (hf4 : Integrable (fun ω ↦ f ω ^ 4) P) (hg4 : Integrable (fun ω ↦ g ω ^ 4) P) :
    Integrable (fun ω ↦ (f ω + g ω) ^ 4) P := by
  refine ((hf4.add hg4).const_mul 8).mono' ((hf_m.add hg_m).pow 4) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_four_nonneg_val _), Pi.add_apply]
  nlinarith [sq_nonneg (f ω - g ω), sq_nonneg (f ω ^ 2 - g ω ^ 2)]

private lemma integrable_pow_four_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf_m : AEStronglyMeasurable f P) (hg_m : AEStronglyMeasurable g P)
    (hf4 : Integrable (fun ω ↦ f ω ^ 4) P) (hg4 : Integrable (fun ω ↦ g ω ^ 4) P) :
    Integrable (fun ω ↦ (f ω - g ω) ^ 4) P := by
  have hg4' : Integrable (fun ω ↦ (-g ω) ^ 4) P :=
    hg4.congr (ae_of_all P fun ω ↦ by simp only; ring)
  exact (integrable_pow_four_add hf_m hg_m.neg hf4 hg4').congr
    (ae_of_all P fun ω ↦ by simp only [Pi.neg_apply, sub_eq_add_neg])

private lemma integrable_mul₄_of_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B C D : Ω → ℝ} (hAm : AEStronglyMeasurable A P) (hBm : AEStronglyMeasurable B P)
    (hCm : AEStronglyMeasurable C P) (hDm : AEStronglyMeasurable D P)
    (hA4 : Integrable (fun ω ↦ A ω ^ 4) P) (hB4 : Integrable (fun ω ↦ B ω ^ 4) P)
    (hC4 : Integrable (fun ω ↦ C ω ^ 4) P) (hD4 : Integrable (fun ω ↦ D ω ^ 4) P) :
    Integrable (fun ω ↦ A ω * B ω * C ω * D ω) P ∧
      ∫ ω, |A ω * B ω * C ω * D ω| ∂P ≤
        ((∫ ω, A ω ^ 4 ∂P) * (∫ ω, B ω ^ 4 ∂P) * (∫ ω, C ω ^ 4 ∂P) * (∫ ω, D ω ^ 4 ∂P)) ^
          ((1 : ℝ) / 4) := by
  have hint : Integrable (fun ω ↦ A ω * B ω * C ω * D ω) P := by
    refine ((((hA4.add hB4).add hC4).add hD4).const_mul (1 / 4 : ℝ)).mono'
      (((hAm.mul hBm).mul hCm).mul hDm) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have ham := am_gm_four (abs_nonneg (A ω)) (abs_nonneg (B ω))
      (abs_nonneg (C ω)) (abs_nonneg (D ω))
    simp only [abs_pow_four] at ham; dsimp only [Pi.add_apply]; linarith
  refine ⟨hint, ?_⟩
  have hnn : ∀ {f : Ω → ℝ}, 0 ≤ ∫ ω, f ω ^ 4 ∂P := fun {f} ↦
    integral_nonneg fun ω ↦ pow_four_nonneg_val (f ω)
  set iA := ∫ ω, A ω ^ 4 ∂P; set iB := ∫ ω, B ω ^ 4 ∂P
  set iC := ∫ ω, C ω ^ 4 ∂P; set iD := ∫ ω, D ω ^ 4 ∂P
  have zc : ∀ {f : Ω → ℝ}, Integrable (fun ω ↦ f ω ^ 4) P → ∫ ω, f ω ^ 4 ∂P = 0 →
      ∀ᵐ ω ∂P, f ω = 0 := fun {f} hf4 h0 ↦
    ((integral_eq_zero_iff_of_nonneg (fun ω ↦ pow_four_nonneg_val (f ω)) hf4).mp h0).mono
      fun _ hω ↦ eq_zero_of_pow_eq_zero hω
  have hrpow_nn : 0 ≤ (iA * iB * iC * iD) ^ ((1 : ℝ) / 4) :=
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hnn hnn) hnn) hnn) _
  rcases hnn.eq_or_lt with hA0 | hA_pos
  · exact (integral_eq_zero_of_ae ((zc hA4 hA0.symm).mono fun _ h ↦ by simp [h])).trans_le hrpow_nn
  rcases hnn.eq_or_lt with hB0 | hB_pos
  · exact (integral_eq_zero_of_ae ((zc hB4 hB0.symm).mono fun _ h ↦ by simp [h])).trans_le hrpow_nn
  rcases hnn.eq_or_lt with hC0 | hC_pos
  · exact (integral_eq_zero_of_ae ((zc hC4 hC0.symm).mono fun _ h ↦ by simp [h])).trans_le hrpow_nn
  rcases hnn.eq_or_lt with hD0 | hD_pos
  · exact (integral_eq_zero_of_ae ((zc hD4 hD0.symm).mono fun _ h ↦ by simp [h])).trans_le hrpow_nn
  set a := iA ^ ((1 : ℝ) / 4); set b := iB ^ ((1 : ℝ) / 4)
  set c := iC ^ ((1 : ℝ) / 4); set d := iD ^ ((1 : ℝ) / 4)
  have pow4_eq : ∀ {x : ℝ}, 0 ≤ x → (x ^ ((1 : ℝ) / 4)) ^ 4 = x := fun hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hpt : ∀ ω, |A ω * B ω * C ω * D ω| ≤ (a * b * c * d) * ((1 / 4 : ℝ) *
      (A ω ^ 4 / iA + B ω ^ 4 / iB + C ω ^ 4 / iC + D ω ^ 4 / iD)) := fun ω ↦ by
    have ham := am_gm_four (by positivity : 0 ≤ |A ω| / a) (by positivity : 0 ≤ |B ω| / b)
      (by positivity : 0 ≤ |C ω| / c) (by positivity : 0 ≤ |D ω| / d)
    rw [div_pow, div_pow, div_pow, div_pow, pow4_eq hA_pos.le, pow4_eq hB_pos.le,
      pow4_eq hC_pos.le, pow4_eq hD_pos.le, abs_pow_four, abs_pow_four, abs_pow_four,
      abs_pow_four] at ham
    have hmul : |A ω * B ω * C ω * D ω| / (a * b * c * d) =
        (|A ω| / a) * (|B ω| / b) * (|C ω| / c) * (|D ω| / d) := by
      rw [abs_mul, abs_mul, abs_mul]; ring
    exact ((div_le_iff₀ (by positivity)).mp (hmul.symm ▸ by linarith)).trans_eq (mul_comm _ _)
  have h12 : Integrable (fun ω ↦ A ω ^ 4 / iA + B ω ^ 4 / iB) P :=
    (hA4.div_const iA).add (hB4.div_const iB)
  have h123 : Integrable (fun ω ↦ A ω ^ 4 / iA + B ω ^ 4 / iB + C ω ^ 4 / iC) P :=
    h12.add (hC4.div_const iC)
  have hsum_int : Integrable (fun ω ↦ (a * b * c * d) * ((1 / 4 : ℝ) *
      (A ω ^ 4 / iA + B ω ^ 4 / iB + C ω ^ 4 / iC + D ω ^ 4 / iD))) P :=
    ((h123.add (hD4.div_const iD)).const_mul _).const_mul _
  have hsum_eval : ∫ ω, (a * b * c * d) * ((1 / 4 : ℝ) *
      (A ω ^ 4 / iA + B ω ^ 4 / iB + C ω ^ 4 / iC + D ω ^ 4 / iD)) ∂P = a * b * c * d := by
    rw [integral_const_mul, integral_const_mul, integral_add h123 (hD4.div_const iD),
      integral_add h12 (hC4.div_const iC), integral_add (hA4.div_const iA) (hB4.div_const iB),
      integral_div, integral_div, integral_div, integral_div,
      div_self hA_pos.ne', div_self hB_pos.ne', div_self hC_pos.ne', div_self hD_pos.ne']; ring
  exact (integral_mono hint.abs hsum_int hpt).trans_eq (hsum_eval.trans (by
    dsimp only [a, b, c, d]
    rw [← Real.mul_rpow hA_pos.le hB_pos.le, ← Real.mul_rpow (by positivity) hC_pos.le,
      ← Real.mul_rpow (by positivity) hD_pos.le]))

private lemma rpow_fourth_le_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {b : ℝ} (hb : 0 ≤ b) (hle : ∫ ω, f ω ^ 4 ∂P ≤ b ^ 4) :
    (∫ ω, f ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ b :=
  (Real.rpow_le_rpow (integral_nonneg fun ω ↦ pow_four_nonneg_val (f ω)) hle (by norm_num)).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num)

private lemma holder4_n_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B C D : Ω → ℝ} {a b c d eA eB eC eD : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAm : AEStronglyMeasurable A P) (hBm : AEStronglyMeasurable B P)
    (hCm : AEStronglyMeasurable C P) (hDm : AEStronglyMeasurable D P)
    (hA4 : Integrable (fun ω ↦ A ω ^ 4) P) (hB4 : Integrable (fun ω ↦ B ω ^ 4) P)
    (hC4 : Integrable (fun ω ↦ C ω ^ 4) P) (hD4 : Integrable (fun ω ↦ D ω ^ 4) P)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hAa : (∫ ω, A ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ a * (n : ℝ) ^ eA)
    (hBb : (∫ ω, B ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ b * (n : ℝ) ^ eB)
    (hCc : (∫ ω, C ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ c * (n : ℝ) ^ eC)
    (hDd : (∫ ω, D ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ d * (n : ℝ) ^ eD)
    (he : eA + eB + eC + eD ≤ -(3 / 2 : ℝ)) :
    Integrable (fun ω ↦ A ω * B ω * C ω * D ω) P ∧
      ∫ ω, |A ω * B ω * C ω * D ω| ∂P ≤ a * b * c * d * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := integrable_mul₄_of_pow_four hAm hBm hCm hDm hA4 hB4 hC4 hD4
  refine ⟨h.1, h.2.trans ?_⟩
  have hnn : ∀ {f : Ω → ℝ}, 0 ≤ ∫ ω, f ω ^ 4 ∂P := fun {f} ↦
    integral_nonneg fun ω ↦ pow_four_nonneg_val (f ω)
  rw [Real.mul_rpow (by positivity) hnn, Real.mul_rpow (by positivity) hnn, Real.mul_rpow hnn hnn]
  have hprod := mul_le_mul (mul_le_mul (mul_le_mul hAa hBb (by positivity) (by positivity)) hCc
    (by positivity) (by positivity)) hDd (by positivity) (by positivity)
  have hrpow : (n : ℝ) ^ eA * (n : ℝ) ^ eB * (n : ℝ) ^ eC * (n : ℝ) ^ eD ≤
      (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) he
  exact hprod.trans ((mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ a * b * c * d)).trans_eq'
    (by ring))

private lemma holder3_n_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Ω → ℝ} {a b c : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAm : AEStronglyMeasurable A P) (hBm : AEStronglyMeasurable B P)
    (hCm : AEStronglyMeasurable C P) (hA4 : Integrable (fun ω ↦ A ω ^ 4) P)
    (hB4 : Integrable (fun ω ↦ B ω ^ 4) P) (hC4 : Integrable (fun ω ↦ C ω ^ 4) P)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hAa : (∫ ω, A ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ a * (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hBb : (∫ ω, B ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ b * (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hCc : (∫ ω, C ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ c * (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    Integrable (fun ω ↦ A ω * B ω * C ω) P ∧
      ∫ ω, |A ω * B ω * C ω| ∂P ≤ a * b * c * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  simpa only [mul_one] using holder4_n_bound hn hAm hBm hCm aestronglyMeasurable_const hA4 hB4 hC4
    (integrable_const (1 ^ 4 : ℝ)) ha hb hc zero_le_one hAa hBb hCc
    (by simp [probReal_univ]) (by norm_num : -(1 / 2 : ℝ) + -(1 / 2) + -(1 / 2) + 0 ≤ -(3 / 2))

private lemma integrable_mul₂_of_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ}
    (hAm : AEStronglyMeasurable A P) (hBm : AEStronglyMeasurable B P)
    (hA4 : Integrable (fun ω ↦ A ω ^ 4) P) (hB4 : Integrable (fun ω ↦ B ω ^ 4) P) :
    Integrable (fun ω ↦ A ω * B ω) P := by
  simpa only [mul_one] using (integrable_mul₄_of_pow_four hAm hBm aestronglyMeasurable_const
    aestronglyMeasurable_const hA4 hB4 (integrable_const (1 ^ 4 : ℝ))
    (integrable_const (1 ^ 4 : ℝ))).1

private lemma integrable_of_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → ℝ}
    (hAm : AEStronglyMeasurable A P) (hA4 : Integrable (fun ω ↦ A ω ^ 4) P) : Integrable A P := by
  simpa only [mul_one] using integrable_mul₂_of_pow_four hAm aestronglyMeasurable_const
    hA4 (integrable_const (1 ^ 4 : ℝ))

private lemma sq_integral_sq_le_integral_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg_m : AEStronglyMeasurable g P)
    (hg4 : Integrable (fun ω ↦ g ω ^ 4) P) : (∫ ω, g ω ^ 2 ∂P) ^ 2 ≤ ∫ ω, g ω ^ 4 ∂P := by
  have hg2_int : Integrable (fun ω ↦ g ω ^ 2) P := by
    simpa only [sq] using integrable_mul₂_of_pow_four hg_m hg_m hg4 hg4
  set m := ∫ ω, g ω ^ 2 ∂P
  have h0 : 0 ≤ ∫ ω, (g ω ^ 2 - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun ω ↦ g ω ^ 4 - 2 * m * g ω ^ 2) P :=
    hg4.sub (hg2_int.const_mul (2 * m))
  have heval : ∫ ω, (g ω ^ 2 - m) ^ 2 ∂P = ∫ ω, g ω ^ 4 ∂P - m ^ 2 := by
    rw [show (fun ω ↦ (g ω ^ 2 - m) ^ 2) = fun ω ↦ g ω ^ 4 - 2 * m * g ω ^ 2 + m ^ 2 from
        funext fun _ ↦ by ring,
      integral_add hsub (integrable_const (m ^ 2)), integral_sub hg4 (hg2_int.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]; dsimp only [m]; ring
  linarith

private lemma integral_prod4_eq_zero_of_unique {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [IsProbabilityMeasure ν] {n : ℕ} {g : 𝒳 → ℝ} (hg_m : AEStronglyMeasurable g ν)
    (hg_zero : ∫ x, g x ∂ν = 0) {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∫ z : Fin n → 𝒳, g (z a) * g (z b) * g (z c) * g (z d)
      ∂(Measure.pi (fun _ : Fin n ↦ ν)) = 0 := by
  let μ' : Measure ({i : Fin n // i ≠ a} → 𝒳) := Measure.pi (fun _ ↦ ν)
  have hmp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ ν) a
  let F : 𝒳 × ({i : Fin n // i ≠ a} → 𝒳) → ℝ := fun p ↦
    g p.1 * (g (p.2 ⟨b, hab.symm⟩) * g (p.2 ⟨c, hac.symm⟩) * g (p.2 ⟨d, had.symm⟩))
  have hc : ∀ j, AEStronglyMeasurable (fun p : 𝒳 × ({i : Fin n // i ≠ a} → 𝒳) ↦ g (p.2 j))
      (ν.prod μ') := fun j ↦ hg_m.comp_measurePreserving
    ((measurePreserving_eval (fun _ : {i : Fin n // i ≠ a} ↦ ν) j).comp
      MeasureTheory.measurePreserving_snd)
  have hF_m : AEStronglyMeasurable F (ν.prod μ') :=
    (hg_m.comp_measurePreserving MeasureTheory.measurePreserving_fst).mul
      (((hc ⟨b, hab.symm⟩).mul (hc ⟨c, hac.symm⟩)).mul (hc ⟨d, had.symm⟩))
  rw [show (fun z : Fin n → 𝒳 ↦ g (z a) * g (z b) * g (z c) * g (z d)) =
      fun z ↦ F (Equiv.piSplitAt a (fun _ : Fin n ↦ 𝒳) z) from funext fun z ↦ by
        dsimp only [F]; simp [Equiv.piSplitAt]; ring,
    ← show ∫ p : 𝒳 × ({i : Fin n // i ≠ a} → 𝒳), F p ∂(ν.prod μ') =
        ∫ z : Fin n → 𝒳, F (Equiv.piSplitAt a (fun _ : Fin n ↦ 𝒳) z)
          ∂(Measure.pi (fun _ : Fin n ↦ ν)) from by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hF_m)]]
  dsimp only [F]
  rw [integral_prod_mul (f := g) (g := fun y : {i : Fin n // i ≠ a} → 𝒳 ↦
    g (y ⟨b, hab.symm⟩) * g (y ⟨c, hac.symm⟩) * g (y ⟨d, had.symm⟩)), hg_zero, zero_mul]

private lemma integral_prod4_le_of_pair {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [IsProbabilityMeasure ν] {n : ℕ} {g : 𝒳 → ℝ} (hg_lp : MemLp g 4 ν) (a b : Fin n) :
    ∫ z : Fin n → 𝒳, g (z a) * g (z a) * g (z b) * g (z b)
      ∂(Measure.pi (fun _ : Fin n ↦ ν)) ≤ ∫ x, g x ^ 4 ∂ν := by
  have hg_m := hg_lp.aestronglyMeasurable
  by_cases hab : a = b
  · subst hab; have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) a
    exact (by
      conv_lhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ (hg_m.pow 4))]
      exact integral_congr_ae (.of_forall fun z ↦ by dsimp only [Function.eval]; ring) :
      ∫ x, g x ^ 4 ∂ν = ∫ z : Fin n → 𝒳, g (z a) * g (z a) * g (z a) * g (z a)
        ∂(Measure.pi (fun _ : Fin n ↦ ν))).symm.le
  · have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ ν) hab
    have hF_m := ((hg_m.pow 2).comp_measurePreserving MeasureTheory.measurePreserving_fst).mul
      ((hg_m.pow 2).comp_measurePreserving MeasureTheory.measurePreserving_snd)
    rw [← show ∫ q : 𝒳 × 𝒳, g q.1 ^ 2 * g q.2 ^ 2 ∂(ν.prod ν) =
        ∫ z : Fin n → 𝒳, g (z a) * g (z a) * g (z b) * g (z b)
          ∂(Measure.pi (fun _ : Fin n ↦ ν)) from by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hF_m)]
      congr 1; ext z; ring,
      integral_prod_mul (f := fun x ↦ g x ^ 2) (g := fun y ↦ g y ^ 2), ← sq]
    exact sq_integral_sq_le_integral_pow_four hg_m (integrable_pow_four_of_memLp_four hg_lp)

private lemma quadruple_dichotomy {α : Type*} (t₁ t₂ t₃ t₄ : α) :
    (t₁ = t₂ ∧ t₃ = t₄) ∨ (t₁ = t₃ ∧ t₂ = t₄) ∨ (t₁ = t₄ ∧ t₂ = t₃) ∨
      (t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₁ ≠ t₄) ∨ (t₂ ≠ t₁ ∧ t₂ ≠ t₃ ∧ t₂ ≠ t₄) ∨
      (t₃ ≠ t₁ ∧ t₃ ≠ t₂ ∧ t₃ ≠ t₄) ∨ (t₄ ≠ t₁ ∧ t₄ ≠ t₂ ∧ t₄ ≠ t₃) := by
  by_cases h12 : t₁ = t₂ <;> by_cases h13 : t₁ = t₃ <;> by_cases h14 : t₁ = t₄ <;>
    by_cases h23 : t₂ = t₃ <;> by_cases h24 : t₂ = t₄ <;> by_cases h34 : t₃ = t₄ <;>
    simp_all [ne_comm]

private lemma memLp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω from
        funext fun ω ↦ Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_avg_four {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [IsProbabilityMeasure ν] {g : 𝒳 → ℝ} (hg_lp : MemLp g 4 ν) (n : ℕ) :
    MemLp (fun z : Fin n → 𝒳 ↦ (1 / (n : ℝ)) * ∑ i : Fin n, g (z i)) 4
      (Measure.pi (fun _ : Fin n ↦ ν)) :=
  (memLp_finset_sum_fun Finset.univ fun i _ ↦
    hg_lp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ ν) i)).const_mul _

private lemma integral_avg_pow_four_le {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [IsProbabilityMeasure ν] {g : 𝒳 → ℝ} (hg_lp : MemLp g 4 ν) (hg_zero : ∫ x, g x ∂ν = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun z : Fin n → 𝒳 ↦ ((1 / (n : ℝ)) * ∑ i : Fin n, g (z i)) ^ 4)
        (Measure.pi (fun _ : Fin n ↦ ν)) ∧
      ∫ z : Fin n → 𝒳, ((1 / (n : ℝ)) * ∑ i : Fin n, g (z i)) ^ 4
          ∂(Measure.pi (fun _ : Fin n ↦ ν)) ≤
        (3 / (n : ℝ) ^ 2) * ∫ x, g x ^ 4 ∂ν := by
  set P := Measure.pi (fun _ : Fin n ↦ ν)
  refine ⟨integrable_pow_four_of_memLp_four (memLp_avg_four hg_lp n), ?_⟩
  have hc_lp : ∀ i : Fin n, MemLp (fun z : Fin n → 𝒳 ↦ g (z i)) 4 P :=
    fun i ↦ hg_lp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ ν) i)
  have hc4 : ∀ i : Fin n, Integrable (fun z : Fin n → 𝒳 ↦ g (z i) ^ 4) P :=
    fun i ↦ integrable_pow_four_of_memLp_four (hc_lp i)
  have hterm_int : ∀ p : Fin n × Fin n × Fin n × Fin n,
      Integrable (fun z : Fin n → 𝒳 ↦ g (z p.1) * g (z p.2.1) * g (z p.2.2.1) * g (z p.2.2.2)) P :=
    fun p ↦ (integrable_mul₄_of_pow_four (hc_lp p.1).aestronglyMeasurable
      (hc_lp p.2.1).aestronglyMeasurable (hc_lp p.2.2.1).aestronglyMeasurable
      (hc_lp p.2.2.2).aestronglyMeasurable (hc4 p.1) (hc4 p.2.1) (hc4 p.2.2.1) (hc4 p.2.2.2)).1
  have hexpand : ∀ z : Fin n → 𝒳, (∑ i : Fin n, g (z i)) ^ 4 =
      ∑ p : Fin n × Fin n × Fin n × Fin n,
        g (z p.1) * g (z p.2.1) * g (z p.2.2.1) * g (z p.2.2.2) := fun z ↦ by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  set E4 := ∫ x, g x ^ 4 ∂ν
  have hE4_nn : 0 ≤ E4 := integral_nonneg fun x ↦ pow_four_nonneg_val (g x)
  have hterm_le : ∀ p : Fin n × Fin n × Fin n × Fin n,
      ∫ z, g (z p.1) * g (z p.2.1) * g (z p.2.2.1) * g (z p.2.2.2) ∂P ≤
        (if p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 then E4 else 0) +
        (if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then E4 else 0) +
        (if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then E4 else 0) := fun p ↦ by
    have hz : ∀ {a b c d : Fin n}, a ≠ b → a ≠ c → a ≠ d →
        (∀ z : Fin n → 𝒳, g (z p.1) * g (z p.2.1) * g (z p.2.2.1) * g (z p.2.2.2) =
          g (z a) * g (z b) * g (z c) * g (z d)) →
        ∫ z, g (z p.1) * g (z p.2.1) * g (z p.2.2.1) * g (z p.2.2.2) ∂P = 0 :=
      fun hab hac had heq ↦ (integral_congr_ae (.of_forall heq)).trans
        (integral_prod4_eq_zero_of_unique hg_lp.aestronglyMeasurable hg_zero hab hac had)
    have h0 : ∀ (q : Prop) [Decidable q], 0 ≤ if q then E4 else 0 :=
      fun _ _ ↦ by split_ifs <;> linarith [hE4_nn]
    have hrhs_nn : 0 ≤ (if p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 then E4 else 0) +
        (if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then E4 else 0) +
        (if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then E4 else 0) :=
      add_nonneg (add_nonneg (h0 _) (h0 _)) (h0 _)
    have hpair : ∀ {a b : Fin n}, (∀ z : Fin n → 𝒳,
        g (z p.1) * g (z p.2.1) * g (z p.2.2.1) * g (z p.2.2.2) =
          g (z a) * g (z a) * g (z b) * g (z b)) →
        ∫ z, g (z p.1) * g (z p.2.1) * g (z p.2.2.1) * g (z p.2.2.2) ∂P ≤ E4 :=
      fun {a b} heq ↦ (integral_congr_ae (.of_forall heq)).le.trans
        (integral_prod4_le_of_pair hg_lp a b)
    rcases quadruple_dichotomy p.1 p.2.1 p.2.2.1 p.2.2.2 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [show (if p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 then E4 else 0) = E4 by simp [h1, h2]]
      exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (hpair (a := p.2.1) (b := p.2.2.2) fun _ ↦ by rw [h1, h2]) (h0 _)) (h0 _)
    · rw [show (if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then E4 else 0) = E4 by simp [h1, h2]]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (h0 _)
        (hpair (a := p.1) (b := p.2.1) fun _ ↦ by rw [← h1, ← h2]; ring)) (h0 _)
    · rw [show (if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then E4 else 0) = E4 by simp [h1, h2]]
      exact le_add_of_nonneg_of_le (add_nonneg (h0 _) (h0 _))
        (hpair (a := p.1) (b := p.2.1) fun _ ↦ by rw [← h1, ← h2]; ring)
    · exact (hz h1 h2 h3 fun _ ↦ rfl).trans_le hrhs_nn
    · exact (hz h1 h2 h3 fun _ ↦ by ring).trans_le hrhs_nn
    · exact (hz h1 h2 h3 fun _ ↦ by ring).trans_le hrhs_nn
    · exact (hz h1 h2 h3 fun _ ↦ by ring).trans_le hrhs_nn
  have hsum1 : ∑ p : Fin n × Fin n × Fin n × Fin n,
      (if p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 then E4 else 0) = (n : ℝ) ^ 2 * E4 := by
    simp only [Fintype.sum_prod_type, show ∀ a b c : Fin n, ∑ d : Fin n,
      (if a = b ∧ c = d then E4 else 0) = if a = b then E4 else 0 from fun a b c ↦ by
      by_cases h : a = b <;> simp [h]]
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum2 : ∑ p : Fin n × Fin n × Fin n × Fin n,
      (if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then E4 else 0) = (n : ℝ) ^ 2 * E4 := by
    simp only [Fintype.sum_prod_type, show ∀ a b c : Fin n, ∑ d : Fin n,
      (if a = c ∧ b = d then E4 else 0) = if a = c then E4 else 0 from fun a b c ↦ by
      by_cases h : a = c <;> simp [h]]
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum3 : ∑ p : Fin n × Fin n × Fin n × Fin n,
      (if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then E4 else 0) = (n : ℝ) ^ 2 * E4 := by
    simp only [Fintype.sum_prod_type, show ∀ a b c : Fin n, ∑ d : Fin n,
      (if a = d ∧ b = c then E4 else 0) = if b = c then E4 else 0 from fun a b c ↦ by
      by_cases h : b = c <;> simp [h]]
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum_le : ∫ z, (∑ i : Fin n, g (z i)) ^ 4 ∂P ≤ 3 * (n : ℝ) ^ 2 * E4 := by
    simp_rw [hexpand]; rw [MeasureTheory.integral_finsetSum Finset.univ fun p _ ↦ hterm_int p]
    refine (Finset.sum_le_sum fun p _ ↦ hterm_le p).trans ?_
    simp only [Finset.sum_add_distrib, hsum1, hsum2, hsum3]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show (fun z : Fin n → 𝒳 ↦ ((1 / (n : ℝ)) * ∑ i : Fin n, g (z i)) ^ 4) =
      fun z ↦ (1 / (n : ℝ)) ^ 4 * (∑ i : Fin n, g (z i)) ^ 4 from funext fun _ ↦ mul_pow _ _ 4,
    integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hn_pos.ne'])

private lemma avg_rpow_fourth_le {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [IsProbabilityMeasure ν] {g : 𝒳 → ℝ} (hg_lp : MemLp g 4 ν) (hg_zero : ∫ x, g x ∂ν = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ z : Fin n → 𝒳, ((1 / (n : ℝ)) * ∑ i : Fin n, g (z i)) ^ 4
        ∂(Measure.pi (fun _ : Fin n ↦ ν))) ^ ((1 : ℝ) / 4) ≤
      (3 * ∫ x, g x ^ 4 ∂ν) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnn : 0 ≤ 3 * ∫ x, g x ^ 4 ∂ν := mul_nonneg (by norm_num)
    (integral_nonneg fun x ↦ pow_four_nonneg_val (g x))
  refine rpow_fourth_le_of_le (by positivity) ?_
  rw [mul_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn,
    ← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le,
    show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
    show (-(1 / 2 : ℝ)) * (4 : ℕ) = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hn_pos.le, Real.rpow_natCast]
  exact (integral_avg_pow_four_le hg_lp hg_zero hn).2.trans_eq (by ring)

private lemma integral_avg_mul_avg_eq {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳}
    [IsProbabilityMeasure ν] {g h : 𝒳 → ℝ} (hg_lp : MemLp g 4 ν) (hh_lp : MemLp h 4 ν)
    (hg_zero : ∫ x, g x ∂ν = 0) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun z : Fin n → 𝒳 ↦
        ((1 / (n : ℝ)) * ∑ i : Fin n, g (z i)) * ((1 / (n : ℝ)) * ∑ j : Fin n, h (z j)))
        (Measure.pi (fun _ : Fin n ↦ ν)) ∧
      ∫ z : Fin n → 𝒳,
          ((1 / (n : ℝ)) * ∑ i : Fin n, g (z i)) * ((1 / (n : ℝ)) * ∑ j : Fin n, h (z j))
          ∂(Measure.pi (fun _ : Fin n ↦ ν)) =
        (1 / (n : ℝ)) * ∫ x, g x * h x ∂ν := by
  set P := Measure.pi (fun _ : Fin n ↦ ν)
  have havg_g := memLp_avg_four hg_lp n; have havg_h := memLp_avg_four hh_lp n
  refine ⟨integrable_mul₂_of_pow_four havg_g.aestronglyMeasurable havg_h.aestronglyMeasurable
    (integrable_pow_four_of_memLp_four havg_g) (integrable_pow_four_of_memLp_four havg_h), ?_⟩
  have hcoord : ∀ {f : 𝒳 → ℝ}, MemLp f 4 ν → ∀ i : Fin n, MemLp (fun z : Fin n → 𝒳 ↦ f (z i)) 4 P :=
    fun hf i ↦ hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ ν) i)
  have hpair_int : ∀ p : Fin n × Fin n, Integrable (fun z : Fin n → 𝒳 ↦ g (z p.1) * h (z p.2)) P :=
    fun p ↦ integrable_mul₂_of_pow_four (hcoord hg_lp p.1).aestronglyMeasurable
      (hcoord hh_lp p.2).aestronglyMeasurable
      (integrable_pow_four_of_memLp_four (hcoord hg_lp p.1))
      (integrable_pow_four_of_memLp_four (hcoord hh_lp p.2))
  have hpair_eq : ∀ p : Fin n × Fin n,
      ∫ z : Fin n → 𝒳, g (z p.1) * h (z p.2) ∂P =
        if p.1 = p.2 then ∫ x, g x * h x ∂ν else 0 := fun p ↦ by
    by_cases hp : p.1 = p.2 <;> simp only [hp, ↓reduceIte]
    · have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) p.2
      exact (by rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ (hg_lp.aestronglyMeasurable.mul hh_lp.aestronglyMeasurable))] :
        ∫ x, g x * h x ∂ν = ∫ z : Fin n → 𝒳, g (z p.2) * h (z p.2) ∂P).symm
    · have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ ν) hp
      have hF_m := (hg_lp.aestronglyMeasurable.comp_measurePreserving
        MeasureTheory.measurePreserving_fst).mul
        (hh_lp.aestronglyMeasurable.comp_measurePreserving MeasureTheory.measurePreserving_snd)
      rw [show ∫ z : Fin n → 𝒳, g (z p.1) * h (z p.2) ∂P = ∫ q : 𝒳 × 𝒳, g q.1 * h q.2 ∂(ν.prod ν)
          from by rw [← hmp.map_eq,
            integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hF_m)],
        integral_prod_mul, hg_zero, zero_mul]
  rw [show (fun z : Fin n → 𝒳 ↦
        ((1 / (n : ℝ)) * ∑ i : Fin n, g (z i)) * ((1 / (n : ℝ)) * ∑ j : Fin n, h (z j))) =
      fun z ↦ (1 / (n : ℝ)) ^ 2 * ∑ p : Fin n × Fin n, g (z p.1) * h (z p.2) from funext fun z ↦ by
        rw [Fintype.sum_prod_type, mul_mul_mul_comm, ← sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum],
    integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun p _ ↦ hpair_int p]
  simp_rw [hpair_eq, Fintype.sum_prod_type]
  rw [show ∑ i : Fin n, ∑ j : Fin n, (if i = j then ∫ x, g x * h x ∂ν else 0) =
      (n : ℝ) * ∫ x, g x * h x ∂ν from by simp [Finset.sum_const, nsmul_eq_mul]]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  field_simp [hn_pos.ne']

end LpMoments

/-! ### 2. Deterministic Score Taylor Expansion and Mardia (1999) Eq. (8) Bias Expansion -/

section MardiaBias

private lemma deriv_empNegLogLik_local {𝒳 : Type*} {l : 𝒳 → ℝ → ℝ} {n : ℕ}
    (hl : ∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (l x) θ) (z : Fin n → 𝒳) (θ : ℝ) :
    deriv (empNegLogLik l n z) θ = (1 / (n : ℝ)) * ∑ i : Fin n, deriv (l (z i)) θ := by
  rw [show empNegLogLik l n z = fun θ' ↦ (1 / (n : ℝ)) * ∑ i : Fin n, l (z i) θ' from
    funext (empNegLogLik_def l n z)]
  exact ((HasDerivAt.fun_sum fun i _ ↦ (hl (z i) θ).hasDerivAt).const_mul (1 / (n : ℝ))).deriv

private lemma hasDerivAt_deriv_empNegLogLik_local {𝒳 : Type*} {l : 𝒳 → ℝ → ℝ} {n : ℕ}
    (hl₁ : ∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (l x) θ)
    (hl₂ : ∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (deriv (l x)) θ) (z : Fin n → 𝒳) (θ : ℝ) :
    HasDerivAt (deriv (empNegLogLik l n z))
      ((1 / (n : ℝ)) * ∑ i : Fin n, deriv (deriv (l (z i))) θ) θ := by
  rw [show deriv (empNegLogLik l n z) = fun θ' ↦ (1 / (n : ℝ)) * ∑ i : Fin n, deriv (l (z i)) θ'
    from funext (deriv_empNegLogLik_local hl₁ z)]
  exact (HasDerivAt.fun_sum fun i _ ↦ (hl₂ (z i) θ).hasDerivAt).const_mul (1 / (n : ℝ))

private lemma deriv_deriv_empNegLogLik_local {𝒳 : Type*} {l : 𝒳 → ℝ → ℝ} {n : ℕ}
    (hl₁ : ∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (l x) θ)
    (hl₂ : ∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (deriv (l x)) θ) (z : Fin n → 𝒳) (θ : ℝ) :
    deriv (deriv (empNegLogLik l n z)) θ =
      (1 / (n : ℝ)) * ∑ i : Fin n, deriv (deriv (l (z i))) θ :=
  (hasDerivAt_deriv_empNegLogLik_local hl₁ hl₂ z θ).deriv

private lemma deriv_empNegLogLik_mle_eq_zero {𝒳 : Type*} {l : 𝒳 → ℝ → ℝ} {n : ℕ}
    {f : (Fin n → 𝒳) → ℝ} (hf : IsMleEstimator l Set.univ n f) (z : Fin n → 𝒳) :
    deriv (empNegLogLik l n z) (f z) = 0 :=
  (((isMleEstimator_iff l Set.univ n f).mp hf z).2.isLocalMin Filter.univ_mem).deriv_eq_zero

private lemma abs_mle_sub_true_le_inv_cH {𝒳 : Type*} [PseudoMetricSpace 𝒳] {l : 𝒳 → ℝ → ℝ}
    {n : ℕ} (hn : 1 ≤ n) {cH cl : ℝ} (hl : HasRegularScore l Set.univ cH cl)
    {f : (Fin n → 𝒳) → ℝ} (hf : IsMleEstimator l Set.univ n f) (θStar : ℝ) (z : Fin n → 𝒳) :
    |f z - θStar| ≤ cH⁻¹ * |(1 / (n : ℝ)) * ∑ i : Fin n, deriv (l (z i)) θStar| := by
  obtain ⟨hcH, _, hl₁, hl₂, hcH_le, _⟩ := (hasRegularScore_iff l Set.univ cH cl).mp hl
  let g := deriv (empNegLogLik l n z)
  have hdiff : ∀ θ : ℝ, DifferentiableAt ℝ g θ := fun θ ↦
    (hasDerivAt_deriv_empNegLogLik_local hl₁ hl₂ z θ).differentiableAt
  have hderiv_ge : ∀ θ : ℝ, cH ≤ deriv g θ := fun θ ↦ by
    rw [deriv_deriv_empNegLogLik_local hl₁ hl₂ z θ]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (by simp; field_simp : cH = (1 / (n : ℝ)) * ∑ _i : Fin n, cH).trans_le
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcH_le (z i) θ (Set.mem_univ θ))
        (by positivity))
  have hbound : ∀ {a b : ℝ}, a < b → cH * (b - a) ≤ |g b - g a| := fun {a b} hab ↦ by
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hab
      (continuous_iff_continuousAt.mpr fun θ ↦ (hdiff θ).continuousAt).continuousOn
      fun θ _ ↦ (hdiff θ).hasDerivAt
    have h2 := mul_le_mul_of_nonneg_right ((hderiv_ge ξ).trans_eq hslope) (sub_pos.mpr hab).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at h2; exact h2.trans (le_abs_self _)
  have hmain : cH * |f z - θStar| ≤ |g (f z) - g θStar| := by
    rcases lt_trichotomy (f z) θStar with hlt | heq | hgt
    · rw [abs_sub_comm (f z) θStar, abs_of_pos (sub_pos.mpr hlt), abs_sub_comm (g (f z))]
      exact hbound hlt
    · simp [heq]
    · rw [abs_of_pos (sub_pos.mpr hgt)]; exact hbound hgt
  dsimp only [g] at hmain
  rw [deriv_empNegLogLik_mle_eq_zero hf z, zero_sub, abs_neg,
    deriv_empNegLogLik_local hl₁ z θStar] at hmain
  exact (le_inv_mul_iff₀ hcH).mpr hmain

private lemma abs_taylor_score_remainder_le {𝒳 : Type*} [PseudoMetricSpace 𝒳] {l : 𝒳 → ℝ → ℝ}
    {n : ℕ} (hn : 1 ≤ n) {cH cl M4 : ℝ} (hl : HasRegularScore l Set.univ cH cl)
    (hl_cont : ∀ x : 𝒳, ContDiff ℝ 3 (l x)) (hM4_nn : 0 ≤ M4)
    (hM4 : ∀ x : 𝒳, ∀ θ₁ θ₂ : ℝ,
      |deriv (deriv (deriv (l x))) θ₁ - deriv (deriv (deriv (l x))) θ₂| ≤ M4 * |θ₁ - θ₂|)
    {f : (Fin n → 𝒳) → ℝ} (hf : IsMleEstimator l Set.univ n f) (θStar I : ℝ) (z : Fin n → 𝒳) :
    let Ubar := (1 / (n : ℝ)) * ∑ i : Fin n, deriv (l (z i)) θStar
    let Vbar := (1 / (n : ℝ)) * ∑ i : Fin n, (deriv (deriv (l (z i))) θStar - I)
    let Wbar := (1 / (n : ℝ)) * ∑ i : Fin n, deriv (deriv (deriv (l (z i)))) θStar
    let Δ := f z - θStar
    |Ubar + (I + Vbar) * Δ + (1 / 2) * Wbar * Δ ^ 2| ≤ (M4 / 2) * |Δ| ^ 3 := by
  intro Ubar Vbar Wbar Δ
  obtain ⟨_, _, hl₁, hl₂, _, _⟩ := (hasRegularScore_iff l Set.univ cH cl).mp hl
  have hl₃ : ∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (deriv (deriv (l x))) θ := fun x θ ↦
    (((hl_cont x).deriv' (n := (2 : ℕ))).deriv' (n := (1 : ℕ))).differentiable (by norm_num) θ
  let g := deriv (empNegLogLik l n z)
  have hg_cont : ContDiff ℝ 2 g := by
    rw [show g = fun θ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, deriv (l (z i)) θ from
      funext (deriv_empNegLogLik_local hl₁ z)]
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦ (hl_cont (z i)).deriv' (n := (2 : ℕ)))
  have hg0 : g (f z) = 0 := deriv_empNegLogLik_mle_eq_zero hf z
  have hg_star : g θStar = Ubar := deriv_empNegLogLik_local hl₁ z θStar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdg_star : deriv g θStar = I + Vbar := by
    rw [deriv_deriv_empNegLogLik_local hl₁ hl₂ z θStar]
    dsimp only [Vbar]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  by_cases hne : θStar = f z
  · have hΔ0 : Δ = 0 := by dsimp [Δ]; linarith
    have hU0 : Ubar = 0 := by rw [← hg_star, hne, hg0]
    simp [hΔ0, hU0]
  · obtain ⟨ξ, hξ, hRem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
      (hg_cont.contDiffOn)
    have hpoly : taylorWithinEval g 1 (uIcc θStar (f z)) θStar (f z) =
        g θStar + deriv g θStar * (f z - θStar) := by
      rw [TauCeti.taylorWithinEval_uIcc_eq_univ hne (hg_cont.contDiffAt.of_le (by norm_num))]
      simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
        iteratedDeriv_one, smul_eq_mul, mul_comm]
    rw [hpoly, hg0, hg_star, hdg_star, show iteratedDeriv (1 + 1) g ξ = deriv (deriv g) ξ from by
      simp [iteratedDeriv_succ, iteratedDeriv_zero],
      show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num] at hRem
    have hRem' : Ubar + (I + Vbar) * Δ + (1 / 2) * Wbar * Δ ^ 2 =
        -(1 / 2) * (deriv (deriv g) ξ - Wbar) * Δ ^ 2 := by dsimp only [Δ]; linarith
    have hdiff_le : |deriv (deriv g) ξ - Wbar| ≤ M4 * |Δ| := by
      rw [show deriv (deriv g) ξ = (1 / (n : ℝ)) * ∑ i : Fin n, deriv (deriv (deriv (l (z i)))) ξ
        from by
          rw [show deriv g = fun θ' ↦ (1 / (n : ℝ)) * ∑ i : Fin n, deriv (deriv (l (z i))) θ' from
            funext (deriv_deriv_empNegLogLik_local hl₁ hl₂ z)]
          exact ((HasDerivAt.fun_sum fun i _ ↦ (hl₃ (z i) ξ).hasDerivAt).const_mul _).deriv]
      dsimp only [Wbar]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      have hle_n : (1 / (n : ℝ)) * |∑ i : Fin n, (deriv (deriv (deriv (l (z i)))) ξ -
          deriv (deriv (deriv (l (z i)))) θStar)| ≤ M4 * |ξ - θStar| :=
        (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ Finset.univ).trans
          (Finset.sum_le_sum fun i _ ↦ hM4 (z i) ξ θStar)) (by positivity)).trans_eq
          (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne'])
      exact hle_n.trans (mul_le_mul_of_nonneg_left
        (by simpa only [Δ] using Set.abs_sub_left_of_mem_uIcc (Set.uIoo_subset_uIcc_self hξ))
        hM4_nn)
    rw [hRem', abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
      (sq_nonneg _)).trans_eq (by ring)

private lemma integral_abs_mul_Q_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Vbar Wbar Δ X Q : Ω → ℝ} {I M4 b1 b2 b3 : ℝ} {n : ℕ}
    (hI_pos : 0 < I) (hM4_nn : 0 ≤ M4) (hXQ : Integrable (fun ω ↦ X ω * Q ω) P)
    (hQ_abs : ∀ ω, |Q ω| ≤
      I⁻¹ * (|Vbar ω * Δ ω| + (1 / 2 : ℝ) * |Wbar ω * Δ ω ^ 2| + (M4 / 2) * |Δ ω| ^ 3))
    (h1 : Integrable (fun ω ↦ X ω * Vbar ω * Δ ω) P ∧
      ∫ ω, |X ω * Vbar ω * Δ ω| ∂P ≤ b1 * (n : ℝ) ^ (-(3 / 2 : ℝ)))
    (h2 : Integrable (fun ω ↦ X ω * Wbar ω * Δ ω * Δ ω) P ∧
      ∫ ω, |X ω * Wbar ω * Δ ω * Δ ω| ∂P ≤ b2 * (n : ℝ) ^ (-(3 / 2 : ℝ)))
    (h3 : Integrable (fun ω ↦ X ω * Δ ω * Δ ω * Δ ω) P ∧
      ∫ ω, |X ω * Δ ω * Δ ω * Δ ω| ∂P ≤ b3 * (n : ℝ) ^ (-(3 / 2 : ℝ))) :
    ∫ ω, |X ω * Q ω| ∂P ≤
      I⁻¹ * (b1 + (1 / 2 : ℝ) * b2 + M4 / 2 * b3) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h1a : Integrable (fun ω ↦ |X ω * Vbar ω * Δ ω|) P := h1.1.abs
  have h2a : Integrable (fun ω ↦ (1 / 2 : ℝ) * |X ω * Wbar ω * Δ ω * Δ ω|) P :=
    h2.1.abs.const_mul _
  have h3a : Integrable (fun ω ↦ (M4 / 2) * |X ω * Δ ω * Δ ω * Δ ω|) P := h3.1.abs.const_mul _
  have h12a : Integrable (fun ω ↦
      |X ω * Vbar ω * Δ ω| + (1 / 2 : ℝ) * |X ω * Wbar ω * Δ ω * Δ ω|) P := h1a.add h2a
  have h123a : Integrable (fun ω ↦
      (|X ω * Vbar ω * Δ ω| + (1 / 2 : ℝ) * |X ω * Wbar ω * Δ ω * Δ ω|) +
        (M4 / 2) * |X ω * Δ ω * Δ ω * Δ ω|) P := h12a.add h3a
  refine (integral_mono hXQ.abs (h123a.const_mul I⁻¹) fun ω ↦ ?_).trans ?_
  · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hQ_abs ω) (abs_nonneg _)).trans_eq
      (by simp only [abs_mul, abs_pow]; ring)
  · rw [integral_const_mul, integral_add h12a h3a, integral_add h1a h2a,
      integral_const_mul, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1.2
      (mul_le_mul_of_nonneg_left h2.2 (by positivity)))
      (mul_le_mul_of_nonneg_left h3.2 (by positivity))) (inv_pos.mpr hI_pos).le).trans_eq (by ring)

private lemma mardia_remainder_integral_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Vbar Wbar Wcbar Δ D R Q E : Ω → ℝ}
    (I μ₃ M4 aV aWc aW aΔ aD : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hI_pos : 0 < I) (hM4_nn : 0 ≤ M4)
    (haV_nn : 0 ≤ aV) (haWc_nn : 0 ≤ aWc) (haW_nn : 0 ≤ aW) (haΔ_nn : 0 ≤ aΔ) (haD_nn : 0 ≤ aD)
    (hV_m : AEStronglyMeasurable Vbar P) (hW_m : AEStronglyMeasurable Wbar P)
    (hWc_m : AEStronglyMeasurable Wcbar P) (hΔ_m : AEStronglyMeasurable Δ P)
    (hD_m : AEStronglyMeasurable D P) (hR_m : AEStronglyMeasurable R P)
    (hV4 : Integrable (fun ω ↦ Vbar ω ^ 4) P) (hW4 : Integrable (fun ω ↦ Wbar ω ^ 4) P)
    (hWc4 : Integrable (fun ω ↦ Wcbar ω ^ 4) P) (hΔ4 : Integrable (fun ω ↦ Δ ω ^ 4) P)
    (hD4 : Integrable (fun ω ↦ D ω ^ 4) P)
    (hVr : (∫ ω, Vbar ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ aV * (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hWcr : (∫ ω, Wcbar ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ aWc * (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hWr : (∫ ω, Wbar ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ aW * (n : ℝ) ^ (0 : ℝ))
    (hΔr : (∫ ω, Δ ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ aΔ * (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hDr : (∫ ω, D ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ aD * (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hR_le : ∀ ω, |R ω| ≤ (M4 / 2) * |Δ ω| ^ 3)
    (hQ_def : ∀ ω, Q ω = -I⁻¹ * (Vbar ω * Δ ω + (1 / 2) * Wbar ω * Δ ω ^ 2 + R ω))
    (hE_def : ∀ ω, E ω = -(Vbar ω * Q ω) / I - (μ₃ / (2 * I)) * (D ω * Q ω) -
      (1 / (2 * I)) * (Wcbar ω * Δ ω ^ 2) - R ω / I) :
    Integrable E P ∧
      |∫ ω, E ω ∂P| ≤
        ((I ^ 2)⁻¹ * (aV * aV * aΔ + (1 / 2 : ℝ) * aV * aW * aΔ ^ 2 + M4 / 2 * aV * aΔ ^ 3) +
         (|μ₃| / (2 * I)) * I⁻¹ *
           (aV * aΔ * aD + (1 / 2 : ℝ) * aW * aΔ ^ 2 * aD + M4 / 2 * aΔ ^ 3 * aD) +
         ((1 / (2 * I)) * (aWc * aΔ ^ 2) + I⁻¹ * ((M4 / 2) * aΔ ^ 3))) /
          (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 := holder3_n_bound hn hV_m hV_m hΔ_m hV4 hV4 hΔ4 haV_nn haV_nn haΔ_nn hVr hVr hΔr
  have h2 := holder4_n_bound hn hV_m hW_m hΔ_m hΔ_m hV4 hW4 hΔ4 hΔ4 haV_nn haW_nn haΔ_nn haΔ_nn
    hVr hWr hΔr hΔr (by norm_num)
  have h3 := holder4_n_bound hn hV_m hΔ_m hΔ_m hΔ_m hV4 hΔ4 hΔ4 hΔ4 haV_nn haΔ_nn haΔ_nn haΔ_nn
    hVr hΔr hΔr hΔr (by norm_num)
  have h4 := holder3_n_bound hn hD_m hV_m hΔ_m hD4 hV4 hΔ4 haD_nn haV_nn haΔ_nn hDr hVr hΔr
  have h5 := holder4_n_bound hn hD_m hW_m hΔ_m hΔ_m hD4 hW4 hΔ4 hΔ4 haD_nn haW_nn haΔ_nn haΔ_nn
    hDr hWr hΔr hΔr (by norm_num)
  have h6 := holder4_n_bound hn hD_m hΔ_m hΔ_m hΔ_m hD4 hΔ4 hΔ4 hΔ4 haD_nn haΔ_nn haΔ_nn haΔ_nn
    hDr hΔr hΔr hΔr (by norm_num)
  have h7 := holder3_n_bound hn hWc_m hΔ_m hΔ_m hWc4 hΔ4 hΔ4 haWc_nn haΔ_nn haΔ_nn hWcr hΔr hΔr
  have h8 := holder3_n_bound hn hΔ_m hΔ_m hΔ_m hΔ4 hΔ4 hΔ4 haΔ_nn haΔ_nn haΔ_nn hΔr hΔr hΔr
  have mk_mulR : ∀ {X : Ω → ℝ}, AEStronglyMeasurable X P →
      Integrable (fun ω ↦ X ω * Δ ω * Δ ω * Δ ω) P → Integrable (fun ω ↦ X ω * R ω) P :=
    fun {X} hXm hXΔ3 ↦ (hXΔ3.abs.const_mul (M4 / 2)).mono' (hXm.mul hR_m) (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hR_le ω) (abs_nonneg _)).trans_eq
        (by rw [abs_mul, abs_mul, abs_mul, pow_three]; ring))
  have mk_mulQ : ∀ {X : Ω → ℝ}, Integrable (fun ω ↦ X ω * Vbar ω * Δ ω) P →
      Integrable (fun ω ↦ X ω * Wbar ω * Δ ω * Δ ω) P → Integrable (fun ω ↦ X ω * R ω) P →
      Integrable (fun ω ↦ X ω * Q ω) P := fun hXV hXW hXR ↦
    (((hXV.add (hXW.const_mul (1 / 2))).add hXR).const_mul (-I⁻¹)).congr (ae_of_all P fun ω ↦ by
      dsimp only [Pi.add_apply]; rw [hQ_def ω]; ring)
  have hVQ_int := mk_mulQ h1.1 h2.1 (mk_mulR hV_m h3.1)
  have hDQ_int := mk_mulQ h4.1 h5.1 (mk_mulR hD_m h6.1)
  have hR_int : Integrable R P :=
    (h8.1.abs.const_mul (M4 / 2)).mono' hR_m (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (hR_le ω).trans_eq (by rw [abs_mul, abs_mul, pow_three]; ring))
  have hWcΔ2_int : Integrable (fun ω ↦ Wcbar ω * Δ ω ^ 2) P := by
    simpa only [sq, mul_assoc] using h7.1
  have hE_int : Integrable E P := by
    rw [show E = fun ω ↦ -(Vbar ω * Q ω) / I - (μ₃ / (2 * I)) * (D ω * Q ω) -
      (1 / (2 * I)) * (Wcbar ω * Δ ω ^ 2) - R ω / I from funext hE_def]
    exact (((hVQ_int.neg.div_const I).sub (hDQ_int.const_mul (μ₃ / (2 * I)))).sub
      (hWcΔ2_int.const_mul (1 / (2 * I)))).sub (hR_int.div_const I)
  refine ⟨hE_int, ?_⟩
  have hQ_abs : ∀ ω, |Q ω| ≤
      I⁻¹ * (|Vbar ω * Δ ω| + (1 / 2 : ℝ) * |Wbar ω * Δ ω ^ 2| + (M4 / 2) * |Δ ω| ^ 3) := fun ω ↦ by
    rw [hQ_def ω, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hI_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hhalf : |(1 / 2 : ℝ) * Wbar ω * Δ ω ^ 2| = (1 / 2 : ℝ) * |Wbar ω * Δ ω ^ 2| := by
      rw [mul_assoc (1 / 2 : ℝ), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_add_le (Vbar ω * Δ ω) ((1 / 2 : ℝ) * Wbar ω * Δ ω ^ 2),
      abs_add_le (Vbar ω * Δ ω + (1 / 2 : ℝ) * Wbar ω * Δ ω ^ 2) (R ω), hR_le ω]
  have hVQ_bound : ∫ ω, |-(Vbar ω * Q ω) / I| ∂P ≤ (I ^ 2)⁻¹ * (aV * aV * aΔ +
      (1 / 2 : ℝ) * aV * aW * aΔ ^ 2 + M4 / 2 * aV * aΔ ^ 3) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [show (fun ω ↦ |-(Vbar ω * Q ω) / I|) = fun ω ↦ I⁻¹ * |Vbar ω * Q ω| from funext fun _ ↦ by
      rw [abs_div, abs_neg, abs_of_pos hI_pos, div_eq_mul_inv, mul_comm], integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_abs_mul_Q_le hI_pos hM4_nn hVQ_int hQ_abs h1 h2 h3)
      (by positivity)).trans_eq (by ring)
  have hDQ_bound : ∫ ω, |(μ₃ / (2 * I)) * (D ω * Q ω)| ∂P ≤ (|μ₃| / (2 * I)) * I⁻¹ *
      (aV * aΔ * aD + (1 / 2 : ℝ) * aW * aΔ ^ 2 * aD + M4 / 2 * aΔ ^ 3 * aD) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [show (fun ω ↦ |(μ₃ / (2 * I)) * (D ω * Q ω)|) = fun ω ↦ (|μ₃| / (2 * I)) * |D ω * Q ω|
      from funext fun _ ↦ by rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * I)],
      integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_abs_mul_Q_le hI_pos hM4_nn hDQ_int hQ_abs h4 h5 h6)
      (by positivity)).trans_eq (by ring)
  have hWc_part : ∫ ω, |(1 / (2 * I)) * (Wcbar ω * Δ ω ^ 2)| ∂P ≤
      (1 / (2 * I)) * (aWc * aΔ ^ 2) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [show (fun ω ↦ |(1 / (2 * I)) * (Wcbar ω * Δ ω ^ 2)|) = fun ω ↦
        (1 / (2 * I)) * |Wcbar ω * Δ ω * Δ ω| from funext fun _ ↦ by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * I)), sq, mul_assoc],
      integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h7.2 (by positivity)).trans_eq (by ring)
  have hR_part : ∫ ω, |R ω / I| ∂P ≤ I⁻¹ * ((M4 / 2) * aΔ ^ 3) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    refine (integral_mono (hR_int.div_const I).abs ((h8.1.abs.const_mul (M4 / 2)).const_mul I⁻¹)
      fun ω ↦ ?_).trans ?_
    · rw [abs_div, abs_of_pos hI_pos, div_eq_mul_inv, mul_comm]
      exact (mul_le_mul_of_nonneg_left (hR_le ω) (by positivity)).trans_eq
        (by rw [abs_mul, abs_mul, pow_three]; ring)
    · rw [integral_const_mul, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8.2 (by positivity))
        (by positivity)).trans_eq (by ring)
  have hvq : Integrable (fun ω ↦ |-(Vbar ω * Q ω) / I|) P := (hVQ_int.neg.div_const I).abs
  have hdq : Integrable (fun ω ↦ |(μ₃ / (2 * I)) * (D ω * Q ω)|) P :=
    (hDQ_int.const_mul (μ₃ / (2 * I))).abs
  have hwc : Integrable (fun ω ↦ |(1 / (2 * I)) * (Wcbar ω * Δ ω ^ 2)|) P :=
    (hWcΔ2_int.const_mul (1 / (2 * I))).abs
  have hr : Integrable (fun ω ↦ |R ω / I|) P := (hR_int.div_const I).abs
  have hi12 : Integrable (fun ω ↦ |-(Vbar ω * Q ω) / I| + |(μ₃ / (2 * I)) * (D ω * Q ω)|) P :=
    hvq.add hdq
  have hi123 : Integrable (fun ω ↦ |-(Vbar ω * Q ω) / I| + |(μ₃ / (2 * I)) * (D ω * Q ω)| +
      |(1 / (2 * I)) * (Wcbar ω * Δ ω ^ 2)|) P := hi12.add hwc
  calc |∫ ω, E ω ∂P| ≤ ∫ ω, |E ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (|-(Vbar ω * Q ω) / I| + |(μ₃ / (2 * I)) * (D ω * Q ω)| +
          |(1 / (2 * I)) * (Wcbar ω * Δ ω ^ 2)| + |R ω / I|) ∂P :=
        integral_mono hE_int.abs (hi123.add hr) fun ω ↦ by
          rw [hE_def ω]
          linarith [abs_sub (-(Vbar ω * Q ω) / I - (μ₃ / (2 * I)) * (D ω * Q ω) -
            (1 / (2 * I)) * (Wcbar ω * Δ ω ^ 2)) (R ω / I),
            abs_sub (-(Vbar ω * Q ω) / I - (μ₃ / (2 * I)) * (D ω * Q ω))
              ((1 / (2 * I)) * (Wcbar ω * Δ ω ^ 2)),
            abs_sub (-(Vbar ω * Q ω) / I) ((μ₃ / (2 * I)) * (D ω * Q ω))]
    _ = ∫ ω, |-(Vbar ω * Q ω) / I| ∂P + ∫ ω, |(μ₃ / (2 * I)) * (D ω * Q ω)| ∂P +
          ∫ ω, |(1 / (2 * I)) * (Wcbar ω * Δ ω ^ 2)| ∂P + ∫ ω, |R ω / I| ∂P := by
        rw [integral_add hi123 hr, integral_add hi12 hwc, integral_add hvq hdq]
    _ ≤ _ := (add_le_add (add_le_add (add_le_add hVQ_bound hDQ_bound) hWc_part) hR_part).trans_eq
        (by rw [Real.rpow_neg hn_pos.le]; ring)

/-- Signed Mardia (1999) eq. (8) bias expansion for the MLE over $\Theta = \mathbb{R}$:
$\mathrm{E}[\hat{\theta}_n] - \theta^* =
\kappa(X, \theta^*) / (2 n I(\theta^*)^2) + \mathrm{rem}(n)$
with $|\mathrm{rem}(n)| = O(n^{-3/2})$, hence $n \cdot \mathrm{rem}(n) \to 0$
(`arXiv:2210.09398` Section 2.1, L188, and Section 3, L407–410). -/
theorem mardia_mle_bias_expansion {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {ν : Measure 𝒳} [IsProbabilityMeasure ν] {l : 𝒳 → ℝ → ℝ} {θStar cH cl M4 : ℝ}
    {f_seq : ∀ n : ℕ, (Fin n → 𝒳) → ℝ}
    (hl : HasRegularScore l Set.univ cH cl)
    (hl_cont : ∀ x : 𝒳, ContDiff ℝ 3 (l x))
    (hM4 : ∀ x : 𝒳, ∀ θ₁ θ₂ : ℝ,
      |deriv (deriv (deriv (l x))) θ₁ - deriv (deriv (deriv (l x))) θ₂| ≤ M4 * |θ₁ - θ₂|)
    (hf : ∀ n : ℕ, 1 ≤ n → IsMleEstimator l Set.univ n (f_seq n))
    (hf_meas : ∀ n : ℕ, 1 ≤ n → Measurable (f_seq n))
    (hscore_zero : ∫ x, deriv (l x) θStar ∂ν = 0)
    (hbartlett : ∫ x, deriv (l x) θStar ^ 2 ∂ν = fisherInfoAt l id ν θStar)
    (hU_lp : MemLp (fun x ↦ deriv (l x) θStar) 4 ν)
    (hV_lp : MemLp (fun x ↦ deriv (deriv (l x)) θStar) 4 ν)
    (hW_lp : MemLp (fun x ↦ deriv (deriv (deriv (l x))) θStar) 4 ν) :
    ∃ rem : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n →
        |∫ z, f_seq n z ∂(Measure.pi (fun _ : Fin n ↦ ν)) - θStar -
          scoreSkewnessAt l id ν θStar / (2 * (n : ℝ) * fisherInfoAt l id ν θStar ^ 2)| ≤
          rem n) ∧
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * rem n) Filter.atTop (𝓝 0) := by
  obtain ⟨hcH, _, _, _, hcH_le, _⟩ := (hasRegularScore_iff l Set.univ cH cl).mp hl
  have hnonempty : Nonempty 𝒳 := by
    by_contra h; rw [not_nonempty_iff] at h
    simpa [Set.univ_eq_empty_iff.mpr h] using measure_univ (μ := ν)
  have hM4_nn : 0 ≤ M4 := by simpa using (abs_nonneg _).trans (hM4 (Classical.arbitrary 𝒳) 0 1)
  set I := fisherInfoAt l id ν θStar
  have hV_raw_int := integrable_of_pow_four hV_lp.aestronglyMeasurable
    (integrable_pow_four_of_memLp_four hV_lp)
  have hI_ge : cH ≤ I := by
    rw [show I = ∫ x, deriv (deriv (l x)) θStar ∂ν from fisherInfoAt_def l id ν θStar]
    exact (by simp [probReal_univ] : cH = ∫ _x : 𝒳, cH ∂ν).trans_le
      (integral_mono (integrable_const cH) hV_raw_int fun x ↦ hcH_le x θStar (mem_univ _))
  have hI_pos : 0 < I := hcH.trans_le hI_ge
  let U : 𝒳 → ℝ := fun x ↦ deriv (l x) θStar
  let V : 𝒳 → ℝ := fun x ↦ deriv (deriv (l x)) θStar - I
  let W : 𝒳 → ℝ := fun x ↦ deriv (deriv (deriv (l x))) θStar
  let μ₃ : ℝ := ∫ x, W x ∂ν
  let Wc : 𝒳 → ℝ := fun x ↦ W x - μ₃
  have hV_lp' : MemLp V 4 ν := hV_lp.sub (memLp_const I)
  have hWc_lp : MemLp Wc 4 ν := hW_lp.sub (memLp_const μ₃)
  have hV_zero : ∫ x, V x ∂ν = 0 := by
    rw [show V = fun x ↦ deriv (deriv (l x)) θStar - I from rfl, integral_sub hV_raw_int
      (integrable_const I), integral_const, probReal_univ, smul_eq_mul, one_mul,
      show I = ∫ x, deriv (deriv (l x)) θStar ∂ν from by simpa using fisherInfoAt_def l id ν θStar,
      sub_self]
  have hWc_zero : ∫ x, Wc x ∂ν = 0 := by
    rw [show Wc = fun x ↦ W x - μ₃ from rfl, integral_sub (integrable_of_pow_four
      hW_lp.aestronglyMeasurable (integrable_pow_four_of_memLp_four hW_lp)) (integrable_const μ₃),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact sub_self _
  set EU4 := ∫ x, U x ^ 4 ∂ν; set EV4 := ∫ x, V x ^ 4 ∂ν; set EWc4 := ∫ x, Wc x ^ 4 ∂ν
  have hEWc4_nn : 0 ≤ EWc4 := integral_nonneg fun x ↦ pow_four_nonneg_val (Wc x)
  set aU := (3 * EU4) ^ ((1 : ℝ) / 4); set aV := (3 * EV4) ^ ((1 : ℝ) / 4)
  set aWc := (3 * EWc4) ^ ((1 : ℝ) / 4); set aW := (8 * (3 * EWc4 + μ₃ ^ 4)) ^ ((1 : ℝ) / 4)
  set aΔ := cH⁻¹ * aU; set aD := aΔ + I⁻¹ * aU
  let C : ℝ :=
    (I ^ 2)⁻¹ * (aV * aV * aΔ + (1 / 2 : ℝ) * aV * aW * aΔ ^ 2 + M4 / 2 * aV * aΔ ^ 3) +
    (|μ₃| / (2 * I)) * I⁻¹ *
      (aV * aΔ * aD + (1 / 2 : ℝ) * aW * aΔ ^ 2 * aD + M4 / 2 * aΔ ^ 3 * aD) +
    ((1 / (2 * I)) * (aWc * aΔ ^ 2) + I⁻¹ * ((M4 / 2) * aΔ ^ 3))
  refine ⟨fun n ↦ C / (n : ℝ) ^ (3 / 2 : ℝ), fun n hn ↦ ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set P := Measure.pi (fun _ : Fin n ↦ ν)
    let Ubar : (Fin n → 𝒳) → ℝ := fun z ↦ (1 / (n : ℝ)) * ∑ i : Fin n, U (z i)
    let Vbar : (Fin n → 𝒳) → ℝ := fun z ↦ (1 / (n : ℝ)) * ∑ i : Fin n, V (z i)
    let Wbar : (Fin n → 𝒳) → ℝ := fun z ↦ (1 / (n : ℝ)) * ∑ i : Fin n, W (z i)
    let Wcbar : (Fin n → 𝒳) → ℝ := fun z ↦ (1 / (n : ℝ)) * ∑ i : Fin n, Wc (z i)
    let Δ : (Fin n → 𝒳) → ℝ := fun z ↦ f_seq n z - θStar
    have hUbar_m := (memLp_avg_four hU_lp n).aestronglyMeasurable
    have hVbar_m := (memLp_avg_four hV_lp' n).aestronglyMeasurable
    have hWcbar_m := (memLp_avg_four hWc_lp n).aestronglyMeasurable
    have hWbar_m := (memLp_avg_four hW_lp n).aestronglyMeasurable
    have hΔ_m : AEStronglyMeasurable Δ P :=
      ((hf_meas n hn).sub measurable_const).aestronglyMeasurable
    have hUbar_mom := integral_avg_pow_four_le hU_lp hscore_zero hn
    have hVbar_mom := integral_avg_pow_four_le hV_lp' hV_zero hn
    have hWcbar_mom := integral_avg_pow_four_le hWc_lp hWc_zero hn
    have hWbar4 := integrable_pow_four_of_memLp_four (memLp_avg_four hW_lp n)
    have hΔ_pt : ∀ z, |Δ z| ≤ cH⁻¹ * |Ubar z| := fun z ↦
      abs_mle_sub_true_le_inv_cH hn hl (hf n hn) θStar z
    have hΔ4 : Integrable (fun z ↦ Δ z ^ 4) P := by
      refine (hUbar_mom.1.const_mul (cH⁻¹ ^ 4)).mono' (hΔ_m.pow 4) (ae_of_all P fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_four_nonneg_val _), ← abs_pow_four (Δ z)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hΔ_pt z) 4).trans_eq (by rw [mul_pow, abs_pow_four])
    have hWbar_eq : ∀ z, Wbar z = Wcbar z + μ₃ := fun z ↦ by
      dsimp only [Wbar, Wcbar, Wc]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub]
      field_simp [hn_pos.ne']; ring
    have hUbar_int4_le : ∫ z, Ubar z ^ 4 ∂P ≤ (aU * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4 := by
      have hnn : 0 ≤ ∫ z, Ubar z ^ 4 ∂P := integral_nonneg fun z ↦ pow_four_nonneg_val (Ubar z)
      refine (pow_le_pow_left₀ (Real.rpow_nonneg hnn _)
        (avg_rpow_fourth_le hU_lp hscore_zero hn) 4).trans_eq' ?_
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn]; norm_num
    have hW_rpow_le : (∫ z, Wbar z ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ aW * (n : ℝ) ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one]; refine rpow_fourth_le_of_le (by positivity) ?_
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity : 0 ≤ 8 * (3 * EWc4 + μ₃ ^ 4))]
      norm_num
      have hWc_add : Integrable (fun z ↦ Wcbar z ^ 4 + μ₃ ^ 4) P :=
        hWcbar_mom.1.add (integrable_const _)
      refine (integral_mono hWbar4 (hWc_add.const_mul 8) fun z ↦ by
        change Wbar z ^ 4 ≤ _; rw [hWbar_eq z]
        nlinarith [sq_nonneg (Wcbar z - μ₃), sq_nonneg (Wcbar z ^ 2 - μ₃ ^ 2)]).trans ?_
      rw [integral_const_mul, integral_add hWcbar_mom.1 (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      have hWc_le1 : ∫ z, Wcbar z ^ 4 ∂P ≤ 3 * EWc4 := hWcbar_mom.2.trans
        ((mul_le_mul_of_nonneg_right (div_le_self (by norm_num)
          (one_le_pow₀ (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)))) hEWc4_nn).trans_eq (by ring))
      linarith
    have norm4_le_of_pt : ∀ {F : (Fin n → 𝒳) → ℝ} {c : ℝ}, 0 ≤ c →
        (∀ z, |F z| ≤ c * |Ubar z|) → Integrable (fun z ↦ F z ^ 4) P →
        (∫ z, F z ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ c * aU * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro F c hc hpt hF4; refine rpow_fourth_le_of_le (by positivity) ?_
      have hle : ∫ z, F z ^ 4 ∂P ≤ c ^ 4 * ∫ z, Ubar z ^ 4 ∂P := by
        rw [← integral_const_mul]; refine integral_mono hF4 (hUbar_mom.1.const_mul _) fun z ↦ ?_
        rw [← abs_pow_four (F z)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hpt z) 4).trans_eq (by rw [mul_pow, abs_pow_four])
      exact hle.trans ((mul_le_mul_of_nonneg_left hUbar_int4_le (by positivity)).trans_eq (by ring))
    have hΔ_rpow_le := norm4_le_of_pt (by positivity) hΔ_pt hΔ4
    let D : (Fin n → 𝒳) → ℝ := fun z ↦ Δ z - Ubar z / I
    have hD_m : AEStronglyMeasurable D P := hΔ_m.sub (hUbar_m.mul_const I⁻¹)
    have hD4 : Integrable (fun z ↦ D z ^ 4) P := integrable_pow_four_sub hΔ_m
      (hUbar_m.mul_const I⁻¹) hΔ4 ((hUbar_mom.1.const_mul (I⁻¹ ^ 4)).congr (ae_of_all P fun z ↦ by
        simp only [div_eq_mul_inv]; ring))
    have hD_rpow_le : (∫ z, D z ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ aD * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      (norm4_le_of_pt (c := cH⁻¹ + I⁻¹) (by positivity) (fun z ↦ by
        have huv : |Ubar z / I| = I⁻¹ * |Ubar z| := by
          rw [abs_div, abs_of_pos hI_pos, div_eq_mul_inv, mul_comm]
        have hsub : |Δ z - Ubar z / I| ≤ |Δ z| + |Ubar z / I| := abs_sub _ _
        dsimp only [D]; linarith [hΔ_pt z]) hD4).trans_eq (by dsimp only [aD, aΔ]; ring)
    let R : (Fin n → 𝒳) → ℝ := fun z ↦ -(Ubar z + (I + Vbar z) * Δ z + (1 / 2) * Wbar z * Δ z ^ 2)
    have hR_le : ∀ z, |R z| ≤ (M4 / 2) * |Δ z| ^ 3 := fun z ↦ by
      dsimp only [R]; rw [abs_neg]
      exact abs_taylor_score_remainder_le hn hl hl_cont hM4_nn hM4 (hf n hn) θStar I z
    have hR_m : AEStronglyMeasurable R P :=
      ((hUbar_m.add ((aestronglyMeasurable_const.add hVbar_m).mul hΔ_m)).add
        ((aestronglyMeasurable_const.mul hWbar_m).mul (hΔ_m.pow 2))).neg
    let Q : (Fin n → 𝒳) → ℝ := fun z ↦ -I⁻¹ * (Vbar z * Δ z + (1 / 2) * Wbar z * Δ z ^ 2 + R z)
    have hΔ_Q : ∀ z, Δ z = -Ubar z / I + Q z := fun z ↦ by
      dsimp only [Q, R]; field_simp [hI_pos.ne']; ring
    let E : (Fin n → 𝒳) → ℝ := fun z ↦
      -(Vbar z * Q z) / I - (μ₃ / (2 * I)) * (D z * Q z) -
        (1 / (2 * I)) * (Wcbar z * Δ z ^ 2) - R z / I
    have hΔ_split : ∀ z, Δ z =
        -Ubar z / I + Ubar z * Vbar z / I ^ 2 - (μ₃ / (2 * I ^ 3)) * Ubar z ^ 2 + E z := fun z ↦ by
      have hDQ : Δ z ^ 2 - (Ubar z / I) ^ 2 = D z * Q z := by
        have hsum : Δ z + Ubar z / I = Q z := by rw [hΔ_Q z, neg_div]; ring
        dsimp only [D]; rw [← hsum]; ring
      have h1 : I * Q z = -(Vbar z * (-Ubar z / I + Q z) +
          (1 / 2) * (Wcbar z * Δ z ^ 2 + μ₃ * ((Ubar z / I) ^ 2 + D z * Q z)) + R z) := by
        have hq : I * Q z = -(Vbar z * Δ z + (1 / 2) * Wbar z * Δ z ^ 2 + R z) := by
          dsimp only [Q]; field_simp [hI_pos.ne']
        have hW : Wbar z * Δ z ^ 2 = Wcbar z * Δ z ^ 2 + μ₃ * ((Ubar z / I) ^ 2 + D z * Q z) := by
          rw [hWbar_eq z]; linear_combination μ₃ * hDQ
        linear_combination hq - Vbar z * (hΔ_Q z) - (1 / 2) * hW
      have hQ_eq : Q z = Ubar z * Vbar z / I ^ 2 - (μ₃ / (2 * I ^ 3)) * Ubar z ^ 2 + E z := by
        apply mul_left_cancel₀ hI_pos.ne'; rw [h1]; dsimp only [E]; field_simp [hI_pos.ne']; ring
      rw [hΔ_Q z, hQ_eq]; ring
    obtain ⟨hE_int, hE_bound⟩ := mardia_remainder_integral_bound (Vbar := Vbar) (Wbar := Wbar)
      (Wcbar := Wcbar) (Δ := Δ) (D := D) (R := R) (Q := Q) (E := E) I μ₃ M4 aV aWc aW aΔ aD hn
      hI_pos hM4_nn (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _) (by positivity) (by positivity)
      hVbar_m hWbar_m hWcbar_m hΔ_m hD_m hR_m hVbar_mom.1 hWbar4 hWcbar_mom.1 hΔ4 hD4
      (avg_rpow_fourth_le hV_lp' hV_zero hn) (avg_rpow_fourth_le hWc_lp hWc_zero hn) hW_rpow_le
      hΔ_rpow_le hD_rpow_le hR_le (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hUbar_zero : ∫ z, Ubar z ∂P = 0 := by
      have hcoord : ∀ i : Fin n, Integrable (fun z : Fin n → 𝒳 ↦ U (z i)) P ∧
          ∫ z : Fin n → 𝒳, U (z i) ∂P = 0 := fun i ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i
        have hci := hU_lp.comp_measurePreserving hmp
        refine ⟨integrable_of_pow_four hci.aestronglyMeasurable
          (integrable_pow_four_of_memLp_four hci), ?_⟩
        rwa [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (hmp.map_eq.symm ▸ hU_lp.aestronglyMeasurable)] at hscore_zero
      dsimp only [Ubar]
      rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).1]
      simp [fun i ↦ (hcoord i).2]
    have hUV_avg := integral_avg_mul_avg_eq hU_lp hV_lp' hscore_zero hn
    have hUU_avg := integral_avg_mul_avg_eq hU_lp hU_lp hscore_zero hn
    have hUV_nu : ∫ x, U x * V x ∂ν = ∫ x, U x * deriv (deriv (l x)) θStar ∂ν := by
      have hUV_int := integrable_mul₂_of_pow_four hU_lp.aestronglyMeasurable
        hV_lp.aestronglyMeasurable (integrable_pow_four_of_memLp_four hU_lp)
        (integrable_pow_four_of_memLp_four hV_lp)
      have hU_int := integrable_of_pow_four hU_lp.aestronglyMeasurable
        (integrable_pow_four_of_memLp_four hU_lp)
      rw [show (fun x ↦ U x * V x) = fun x ↦ U x * deriv (deriv (l x)) θStar - I * U x from
          funext fun x ↦ by dsimp only [V]; ring,
        integral_sub hUV_int (hU_int.const_mul I), integral_const_mul, hscore_zero, mul_zero,
        sub_zero]
    have h1 : Integrable (fun z ↦ -Ubar z / I) P :=
      (integrable_of_pow_four hUbar_m hUbar_mom.1).neg.div_const I
    have h2 : Integrable (fun z ↦ Ubar z * Vbar z / I ^ 2) P := hUV_avg.1.div_const (I ^ 2)
    have h12 : Integrable (fun z ↦ -Ubar z / I + Ubar z * Vbar z / I ^ 2) P := h1.add h2
    have h3 : Integrable (fun z ↦ (μ₃ / (2 * I ^ 3)) * Ubar z ^ 2) P := by
      simpa only [sq] using hUU_avg.1.const_mul (μ₃ / (2 * I ^ 3))
    have h123 : Integrable (fun z ↦
        -Ubar z / I + Ubar z * Vbar z / I ^ 2 - (μ₃ / (2 * I ^ 3)) * Ubar z ^ 2) P := h12.sub h3
    have hmain_int : ∫ z, Δ z ∂P =
        scoreSkewnessAt l id ν θStar / (2 * (n : ℝ) * I ^ 2) + ∫ z, E z ∂P := by
      rw [integral_congr_ae (.of_forall hΔ_split), integral_add h123 hE_int, integral_sub h12 h3,
        integral_add h1 h2, integral_div, integral_neg, hUbar_zero, neg_zero, zero_div, zero_add,
        integral_div, hUV_avg.2, hUV_nu, integral_const_mul,
        show (fun z ↦ Ubar z ^ 2) = fun z ↦ Ubar z * Ubar z from funext fun z ↦ sq (Ubar z),
        hUU_avg.2, show ∫ x, U x * U x ∂ν = I from by simpa only [← sq] using hbartlett,
        scoreSkewnessAt_def]
      dsimp only [U, μ₃, W]; simp only [id_eq]; field_simp [hI_pos.ne', hn_pos.ne']
    have hf_int : Integrable (f_seq n) P :=
      ((integrable_of_pow_four hΔ_m hΔ4).add (integrable_const θStar)).congr
        (ae_of_all P fun z ↦ by dsimp [Δ]; ring)
    rw [show ∫ z, f_seq n z ∂P - θStar = ∫ z, Δ z ∂P from by
      dsimp only [Δ]; rw [integral_sub hf_int (integrable_const θStar), integral_const,
        probReal_univ, smul_eq_mul, one_mul], hmain_int, add_sub_cancel_left]
    exact hE_bound
  · have hev : (fun n : ℕ ↦ (n : ℝ) * (C / (n : ℝ) ^ (3 / 2 : ℝ))) =ᶠ[atTop]
        fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [mul_div_assoc', mul_comm (n : ℝ) C, mul_div_assoc,
        show (n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) from by
          conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_sub (Nat.cast_pos.mpr hn)]; norm_num]
    rw [tendsto_congr' hev]
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul C

/-- Absolute Mardia (1999) eq. (8) bias bound for the MLE over $\Theta = \mathbb{R}$:
$|\mathrm{E}[\hat{\theta}_n] - \theta^*| \le |\kappa(X, \theta^*)| / (2 n I(\theta^*)^2) +
\mathrm{rem}(n)$ with $n \cdot \mathrm{rem}(n) \to 0$
(`arXiv:2210.09398` Section 2.1, L188, and Section 3, L407–416). -/
theorem tendsto_mul_integral_mle_sub_true_eq_scoreSkewness {𝒳 : Type*} [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {ν : Measure 𝒳} [IsProbabilityMeasure ν] {l : 𝒳 → ℝ → ℝ}
    {θStar cH cl M4 : ℝ} {f_seq : ∀ n : ℕ, (Fin n → 𝒳) → ℝ}
    (hl : HasRegularScore l Set.univ cH cl)
    (hl_cont : ∀ x : 𝒳, ContDiff ℝ 3 (l x))
    (hM4 : ∀ x : 𝒳, ∀ θ₁ θ₂ : ℝ,
      |deriv (deriv (deriv (l x))) θ₁ - deriv (deriv (deriv (l x))) θ₂| ≤ M4 * |θ₁ - θ₂|)
    (hf : ∀ n : ℕ, 1 ≤ n → IsMleEstimator l Set.univ n (f_seq n))
    (hf_meas : ∀ n : ℕ, 1 ≤ n → Measurable (f_seq n))
    (hscore_zero : ∫ x, deriv (l x) θStar ∂ν = 0)
    (hbartlett : ∫ x, deriv (l x) θStar ^ 2 ∂ν = fisherInfoAt l id ν θStar)
    (hU_lp : MemLp (fun x ↦ deriv (l x) θStar) 4 ν)
    (hV_lp : MemLp (fun x ↦ deriv (deriv (l x)) θStar) 4 ν)
    (hW_lp : MemLp (fun x ↦ deriv (deriv (deriv (l x))) θStar) 4 ν) :
    ∃ rem : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n →
        |∫ z, f_seq n z ∂(Measure.pi (fun _ : Fin n ↦ ν)) - θStar| ≤
          |scoreSkewnessAt l id ν θStar| /
            (2 * (n : ℝ) * fisherInfoAt l id ν θStar ^ 2) + rem n) ∧
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * rem n) Filter.atTop (𝓝 0) := by
  obtain ⟨rem, hbound, htend⟩ := mardia_mle_bias_expansion hl hl_cont hM4 hf hf_meas
    hscore_zero hbartlett hU_lp hV_lp hW_lp
  refine ⟨rem, fun n hn ↦ ?_, htend⟩
  set P := Measure.pi (fun _ : Fin n ↦ ν)
  set bias := ∫ z, f_seq n z ∂P - θStar
  set lead := scoreSkewnessAt l id ν θStar / (2 * (n : ℝ) * fisherInfoAt l id ν θStar ^ 2)
  have hlead_abs : |lead| =
      |scoreSkewnessAt l id ν θStar| / (2 * (n : ℝ) * fisherInfoAt l id ν θStar ^ 2) := by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ) * fisherInfoAt l id ν θStar ^ 2)]
  calc |bias| = |(bias - lead) + lead| := by ring_nf
    _ ≤ |bias - lead| + |lead| := abs_add_le _ _
    _ ≤ rem n + |lead| := add_le_add (hbound n hn) le_rfl
    _ = _ := by rw [hlead_abs, add_comm]

end MardiaBias

/-! ### 3. Corollary 2 (`\label{cor:error}`) Sub-Gaussian and Sub-Exponential Oracle Inequalities -/

section OracleInequalities

private lemma pos_orliczTheta2Norm_dist_of_regular {𝒳 : Type*} [MeasurableSpace 𝒳]
    [PseudoMetricSpace 𝒳] {ν : Measure 𝒳} [IsProbabilityMeasure ν] {l : 𝒳 → ℝ → ℝ}
    {θStar cH cl : ℝ} (hl : HasRegularScore l Set.univ cH cl)
    (hscore_zero : ∫ x, deriv (l x) θStar ∂ν = 0)
    (hbartlett : ∫ x, deriv (l x) θStar ^ 2 ∂ν = fisherInfoAt l id ν θStar)
    (hU_lp : MemLp (fun x ↦ deriv (l x) θStar) 4 ν)
    (hV_lp : MemLp (fun x ↦ deriv (deriv (l x)) θStar) 4 ν)
    (hdist : HasFiniteTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν)) :
    0 < orliczTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν) := by
  obtain ⟨hcH, _, _, _, hcH_le, hlip⟩ := (hasRegularScore_iff l Set.univ cH cl).mp hl
  set U : 𝒳 → ℝ := fun x ↦ deriv (l x) θStar
  have hU_m := hU_lp.aestronglyMeasurable; have hU4 := integrable_pow_four_of_memLp_four hU_lp
  have hU2_int : Integrable (fun x ↦ U x ^ 2) ν := by
    simpa only [sq] using integrable_mul₂_of_pow_four hU_m hU_m hU4 hU4
  have hU_int := integrable_of_pow_four hU_m hU4
  have hI_ge : cH ≤ fisherInfoAt l id ν θStar := by
    rw [fisherInfoAt_def]
    exact (by simp [probReal_univ] : cH = ∫ _x : 𝒳, cH ∂ν).trans_le (integral_mono
      (integrable_const cH) (integrable_of_pow_four hV_lp.aestronglyMeasurable
        (integrable_pow_four_of_memLp_four hV_lp)) fun x ↦ hcH_le x θStar (mem_univ _))
  have h1 : Integrable (fun p : 𝒳 × 𝒳 ↦ U p.1 ^ 2) (ν.prod ν) :=
    MeasureTheory.measurePreserving_fst.integrable_comp_of_integrable hU2_int
  have h2 : Integrable (fun p : 𝒳 × 𝒳 ↦ U p.2 ^ 2) (ν.prod ν) :=
    MeasureTheory.measurePreserving_snd.integrable_comp_of_integrable hU2_int
  have h12 : Integrable (fun p : 𝒳 × 𝒳 ↦ U p.1 * U p.2) (ν.prod ν) := hU_int.mul_prod hU_int
  have h1_sub : Integrable (fun p : 𝒳 × 𝒳 ↦ U p.1 ^ 2 - 2 * (U p.1 * U p.2)) (ν.prod ν) :=
    h1.sub (h12.const_mul 2)
  have h_fn : (fun p : 𝒳 × 𝒳 ↦ (U p.1 - U p.2) ^ 2) =
      fun p ↦ (U p.1 ^ 2 - 2 * (U p.1 * U p.2)) + U p.2 ^ 2 := funext fun p ↦ by ring
  have hprod_eq : ∫ p : 𝒳 × 𝒳, (U p.1 - U p.2) ^ 2 ∂(ν.prod ν) = 2 * fisherInfoAt l id ν θStar := by
    rw [h_fn, integral_add h1_sub h2, integral_sub h1 (h12.const_mul 2),
      integral_const_mul, integral_prod _ h1, integral_prod _ h2, integral_prod_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, hscore_zero]
    rw [show ∫ x, U x ^ 2 ∂ν = fisherInfoAt l id ν θStar from hbartlett]; ring
  have hdist2_int : Integrable (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2 ^ 2) (ν.prod ν) := by
    simpa only [show 2 * (0 + 1) = 2 by rfl] using ((hasFiniteTheta2Norm_iff _ _).mp hdist).1 0
  have hprod_le : ∫ p : 𝒳 × 𝒳, (U p.1 - U p.2) ^ 2 ∂(ν.prod ν) ≤
      cl ^ 2 * ∫ p : 𝒳 × 𝒳, dist p.1 p.2 ^ 2 ∂(ν.prod ν) := by
    rw [← integral_const_mul]
    refine integral_mono (h_fn ▸ h1_sub.add h2) (hdist2_int.const_mul (cl ^ 2)) fun p ↦ ?_
    rw [← sq_abs (U p.1 - U p.2)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hlip p.1 p.2 θStar (mem_univ _)) 2).trans_eq
      (mul_pow _ _ 2)
  have hmom := integral_pow_two_mul_succ_le_theta2 hdist 0
  norm_num at hmom; by_contra! hle
  rw [le_antisymm hle (orliczTheta2Norm_nonneg _ _)] at hmom; nlinarith [sq_nonneg cl]

private lemma measureReal_abs_le_of_gt_le_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g) {q B : ℝ}
    (hgt : P.real {ω | q < |g ω|} ≤ B) : 1 - B ≤ P.real {ω | |g ω| ≤ q} := by
  have hm : MeasurableSet {ω | q < |g ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hg)
  rw [show {ω | |g ω| ≤ q} = {ω | q < |g ω|}ᶜ from by ext ω; simp [not_lt],
    measureReal_compl hm, probReal_univ]; linarith

/-- Corollary 2 (`\label{cor:error}`): sub-Gaussian finite-sample oracle inequality for the MLE
over $\Theta = \mathbb{R}$, combining `mle_measureReal_abs_sub_gt_le_subG_pi` with Mardia's
eq. (8) bias expansion (`arXiv:2210.09398` Section 2.1, L189–195, and Section 3, L405–417). -/
theorem mle_subGaussian_oracle_inequality {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {ν : Measure 𝒳} [IsProbabilityMeasure ν] {l : 𝒳 → ℝ → ℝ} {θStar cH cl M4 : ℝ}
    {f_seq : ∀ n : ℕ, (Fin n → 𝒳) → ℝ}
    (hl : HasRegularScore l Set.univ cH cl)
    (hl_cont : ∀ x : 𝒳, ContDiff ℝ 3 (l x))
    (hM4 : ∀ x : 𝒳, ∀ θ₁ θ₂ : ℝ,
      |deriv (deriv (deriv (l x))) θ₁ - deriv (deriv (deriv (l x))) θ₂| ≤ M4 * |θ₁ - θ₂|)
    (hf : ∀ n : ℕ, 1 ≤ n → IsMleEstimator l Set.univ n (f_seq n))
    (hf_meas : ∀ n : ℕ, 1 ≤ n → Measurable (f_seq n))
    (hscore_zero : ∫ x, deriv (l x) θStar ∂ν = 0)
    (hbartlett : ∫ x, deriv (l x) θStar ^ 2 ∂ν = fisherInfoAt l id ν θStar)
    (hU_lp : MemLp (fun x ↦ deriv (l x) θStar) 4 ν)
    (hV_lp : MemLp (fun x ↦ deriv (deriv (l x)) θStar) 4 ν)
    (hW_lp : MemLp (fun x ↦ deriv (deriv (deriv (l x))) θStar) 4 ν)
    (hdist : HasFiniteTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν)) :
    ∃ rem : ℕ → ℝ, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * rem n) Filter.atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        let P := Measure.pi (fun _ : Fin n ↦ ν)
        let d2 : Fin n → ℝ := fun _ ↦
          orliczTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν)
        1 - δ ≤ P.real {z |
          |f_seq n z - θStar| ≤
            4 * cl / (Real.sqrt (n : ℝ) * cH) *
              Real.sqrt ((1 / (n : ℝ)) * (∑ k : Fin n, d2 k ^ 2) * Real.log (2 / δ)) +
            |scoreSkewnessAt l id ν θStar| /
              (2 * (n : ℝ) * fisherInfoAt l id ν θStar ^ 2) + rem n} := by
  obtain ⟨rem, hbias, htend⟩ := tendsto_mul_integral_mle_sub_true_eq_scoreSkewness hl hl_cont hM4
    hf hf_meas hscore_zero hbartlett hU_lp hV_lp hW_lp
  refine ⟨rem, htend, fun n hn δ hδ ↦ ?_⟩
  obtain ⟨hcH, _, _, _, _, _⟩ := (hasRegularScore_iff l Set.univ cH cl).mp hl
  have hd2_pos := pos_orliczTheta2Norm_dist_of_regular hl hscore_zero hbartlett hU_lp hV_lp hdist
  have _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  set P := Measure.pi (fun _ : Fin n ↦ ν)
  set d2₀ := orliczTheta2Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν)
  set t := 4 * cl / (Real.sqrt (n : ℝ) * cH) *
    Real.sqrt ((1 / (n : ℝ)) * (∑ _k : Fin n, d2₀ ^ 2) * Real.log (2 / δ))
  have htail := mle_measureReal_abs_sub_gt_le_subG_pi (fun _ : Fin n ↦ ν) convex_univ hl
    (hf n hn) (hf_meas n hn) (fun _ ↦ hdist) (by positivity : 0 ≤ t)
  have hsum_d2 : ∑ _k : Fin n, d2₀ ^ 2 = (n : ℝ) * d2₀ ^ 2 := by simp
  have hv_pos : 0 < 16 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ _k : Fin n, d2₀ ^ 2 := by
    rw [hsum_d2]; positivity
  have ht_sq : t ^ 2 =
      (16 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ _k : Fin n, d2₀ ^ 2) * Real.log (2 / δ) := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hn_pos.le, hsum_d2]; field_simp [hcH.ne', hn_pos.ne']; ring
  rw [show 2 * Real.exp (-t ^ 2 /
      (16 * cl ^ 2 / (cH ^ 2 * (n : ℝ) ^ 2) * ∑ _k : Fin n, d2₀ ^ 2)) = δ from by
    rw [neg_div, ht_sq, mul_div_cancel_left₀ _ hv_pos.ne', Real.exp_neg,
      Real.exp_log (div_pos (by norm_num) hδ.1), inv_div]; ring] at htail
  refine (measureReal_abs_le_of_gt_le_local ((hf_meas n hn).sub measurable_const) htail).trans
    (measureReal_mono fun z hz ↦ ?_)
  dsimp only [Set.mem_ofPred_eq, Pi.sub_apply] at hz ⊢
  linarith [abs_sub_le (f_seq n z) (∫ w, f_seq n w ∂P) θStar, hbias n hn]

/-- Corollary 2 (`\label{cor:error}`, repaired `\label{eq:subEbias}`): sub-exponential
finite-sample oracle inequality for the MLE over $\Theta = \mathbb{R}$, using the corrected
two-sided threshold $\log(2 / \delta)$ in place of the source's $\log(1 / \delta)$
(`arXiv:2210.09398` Section 2.1, L196–200, and Section 3, L418–420). -/
theorem mle_subExponential_oracle_inequality {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {ν : Measure 𝒳} [IsProbabilityMeasure ν] {l : 𝒳 → ℝ → ℝ} {θStar cH cl M4 : ℝ}
    {f_seq : ∀ n : ℕ, (Fin n → 𝒳) → ℝ}
    (hl : HasRegularScore l Set.univ cH cl)
    (hl_cont : ∀ x : 𝒳, ContDiff ℝ 3 (l x))
    (hM4 : ∀ x : 𝒳, ∀ θ₁ θ₂ : ℝ,
      |deriv (deriv (deriv (l x))) θ₁ - deriv (deriv (deriv (l x))) θ₂| ≤ M4 * |θ₁ - θ₂|)
    (hf : ∀ n : ℕ, 1 ≤ n → IsMleEstimator l Set.univ n (f_seq n))
    (hf_meas : ∀ n : ℕ, 1 ≤ n → Measurable (f_seq n))
    (hscore_zero : ∫ x, deriv (l x) θStar ∂ν = 0)
    (hbartlett : ∫ x, deriv (l x) θStar ^ 2 ∂ν = fisherInfoAt l id ν θStar)
    (hU_lp : MemLp (fun x ↦ deriv (l x) θStar) 4 ν)
    (hV_lp : MemLp (fun x ↦ deriv (deriv (l x)) θStar) 4 ν)
    (hW_lp : MemLp (fun x ↦ deriv (deriv (deriv (l x))) θStar) 4 ν)
    (hdist : HasFiniteTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν)) :
    ∃ rem : ℕ → ℝ, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * rem n) Filter.atTop (𝓝 0) ∧
      ∀ (n : ℕ) (hn : 1 ≤ n), ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        let P := Measure.pi (fun _ : Fin n ↦ ν)
        let d1 : Fin n → ℝ := fun _ ↦
          orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν)
        1 - δ ≤ P.real {z |
          |f_seq n z - θStar| ≤
            2 * cl / (Real.sqrt (n : ℝ) * cH) *
              Real.sqrt ((1 / (n : ℝ)) * (∑ k : Fin n, d1 k ^ 2) * Real.log (2 / δ)) +
            (1 / (n : ℝ)) *
              ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ d1 * Real.log (2 / δ)) /
                (cH / cl) +
              |scoreSkewnessAt l id ν θStar| / (2 * fisherInfoAt l id ν θStar ^ 2)) +
            rem n} := by
  obtain ⟨rem, hbias, htend⟩ := tendsto_mul_integral_mle_sub_true_eq_scoreSkewness hl hl_cont hM4
    hf hf_meas hscore_zero hbartlett hU_lp hV_lp hW_lp
  refine ⟨rem, htend, fun n hn δ hδ ↦ ?_⟩
  obtain ⟨hcH, hcl, _, _, _, _⟩ := (hasRegularScore_iff l Set.univ cH cl).mp hl
  have _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  set P := Measure.pi (fun _ : Fin n ↦ ν)
  set d1₀ := orliczTheta1Norm (fun p : 𝒳 × 𝒳 ↦ dist p.1 p.2) (ν.prod ν)
  have hq := mle_measureReal_abs_sub_le_quantile_ge_pi (fun _ : Fin n ↦ ν) convex_univ hl
    (hf n hn) (hf_meas n hn) (fun _ ↦ hdist) hlog_pos.le
  rw [show 1 - 2 * Real.exp (-Real.log (2 / δ)) = 1 - δ from by
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ.1), inv_div]; ring] at hq
  have hsqrt_eq :
      2 * (cl / (cH * (n : ℝ))) * Real.sqrt ((∑ _k : Fin n, d1₀ ^ 2) * Real.log (2 / δ)) =
        2 * cl / (Real.sqrt (n : ℝ) * cH) *
          Real.sqrt ((1 / (n : ℝ)) * (∑ _k : Fin n, d1₀ ^ 2) * Real.log (2 / δ)) := by
    rw [show (1 / (n : ℝ)) * (∑ _k : Fin n, d1₀ ^ 2) * Real.log (2 / δ) =
        (n : ℝ)⁻¹ * ((∑ _k : Fin n, d1₀ ^ 2) * Real.log (2 / δ)) by ring,
      Real.sqrt_mul (x := (n : ℝ)⁻¹) (by positivity), Real.sqrt_inv]
    field_simp [hcH.ne', (Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]; ring
  have hsup_eq : (cl / (cH * (n : ℝ))) *
        Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin n ↦ d1₀) * Real.log (2 / δ) =
      (1 / (n : ℝ)) * ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun _ : Fin n ↦ d1₀) *
        Real.log (2 / δ)) / (cH / cl)) := by field_simp [hcH.ne', hcl.ne', hn_pos.ne']
  refine hq.trans (measureReal_mono fun z hz ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hz ⊢
  linarith [abs_sub_le (f_seq n z) (∫ w, f_seq n w ∂P) θStar, hbias n hn, show
    |scoreSkewnessAt l id ν θStar| / (2 * (n : ℝ) * fisherInfoAt l id ν θStar ^ 2) =
      (1 / (n : ℝ)) * (|scoreSkewnessAt l id ν θStar| / (2 * fisherInfoAt l id ν θStar ^ 2))
    from by ring]

end OracleInequalities

/-! ### 4. Counterexample to Literal `\label{eq:subEbias}` with $\log(1 / \delta)$ -/

section Counterexample

private lemma two_pow_le_factorial_succ (k : ℕ) : (2 : ℝ) ^ k ≤ ((k + 1).factorial : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
      have h2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      nlinarith [show (0 : ℝ) ≤ ((k + 1).factorial : ℝ) from Nat.cast_nonneg _]

private lemma rademacher_dist_hasFiniteTheta1Norm :
    HasFiniteTheta1Norm (fun p : ℝ × ℝ ↦ dist p.1 p.2)
      (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) ∧
      orliczTheta1Norm (fun p : ℝ × ℝ ↦ dist p.1 p.2)
        (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) = 1 := by
  set ν := TauCeti.Probability.rademacherMeasure
  have hae_rad : ∀ᵐ x ∂ν, x = 1 ∨ x = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have hae_pair := (Measure.quasiMeasurePreserving_fst.ae hae_rad).and
    (Measure.quasiMeasurePreserving_snd.ae hae_rad)
  have hint : ∀ k : ℕ, Integrable (fun p : ℝ × ℝ ↦ |dist p.1 p.2| ^ (k + 1)) (ν.prod ν) := fun k ↦
    (integrable_const ((2 : ℝ) ^ (k + 1))).mono'
      ((continuous_abs.comp continuous_dist).pow (k + 1)).aestronglyMeasurable
      (hae_pair.mono fun p hp ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rcases hp.1 with h1 | h1 <;>
          rcases hp.2 with h2 | h2 <;> simp [h1, h2, Real.dist_eq] <;> norm_num) _)
  have hmoment : ∀ k : ℕ, ∫ p : ℝ × ℝ, |dist p.1 p.2| ^ (k + 1) ∂(ν.prod ν) = 2 ^ k := fun k ↦ by
    rw [integral_prod _ (hint k)]
    simp_rw [fun x : ℝ ↦ show ∫ y : ℝ, |dist x y| ^ (k + 1) ∂ν =
      (1 / 2 : ℝ) * |dist x (-1)| ^ (k + 1) + (1 / 2 : ℝ) * |dist x 1| ^ (k + 1) from by
        rw [TauCeti.Probability.integral_rademacherMeasure]; simp [smul_eq_mul]]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul, Real.dist_eq]; norm_num [pow_succ']; ring
  have hterm : ∀ k : ℕ, theta1Term (fun p : ℝ × ℝ ↦ dist p.1 p.2) (ν.prod ν) k ≤ 1 := fun k ↦ by
    rw [theta1Term_def, hmoment k]
    exact (Real.rpow_le_rpow (by positivity) (div_le_one_of_le₀
      (two_pow_le_factorial_succ k) (Nat.cast_nonneg _)) (by positivity)).trans_eq (Real.one_rpow _)
  have hbdd : BddAbove (Set.range (theta1Term (fun p : ℝ × ℝ ↦ dist p.1 p.2) (ν.prod ν))) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact hterm k⟩
  refine ⟨(hasFiniteTheta1Norm_iff _ _).mpr ⟨hint, hbdd⟩, ?_⟩
  rw [orliczTheta1Norm_def]
  exact le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸ hterm k)
    (le_csSup hbdd ⟨0, by rw [theta1Term_def, hmoment 0]; norm_num⟩)

private lemma ae_abs_avg_rademacher_ge_inv_of_odd (m : ℕ) :
    ∀ᵐ z : Fin (2 * m + 1) → ℝ
      ∂(Measure.pi (fun _ : Fin (2 * m + 1) ↦ TauCeti.Probability.rademacherMeasure)),
      (1 / ((2 * m + 1 : ℕ) : ℝ)) ≤
        |(1 / ((2 * m + 1 : ℕ) : ℝ)) * ∑ i : Fin (2 * m + 1), z i| := by
  set n := 2 * m + 1; set ν := TauCeti.Probability.rademacherMeasure
  have hae_all : ∀ᵐ z : Fin n → ℝ ∂(Measure.pi (fun _ : Fin n ↦ ν)),
      ∀ i : Fin n, z i = 1 ∨ z i = -1 := Filter.eventually_all.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id)
  refine hae_all.mono fun z hz ↦ ?_
  let a : Fin n → ℤ := fun i ↦ if z i = 1 then 0 else -1
  have hsum_eq : ∑ i : Fin n, z i = ((2 * (∑ i : Fin n, a i) + (n : ℤ) : ℤ) : ℝ) := by
    have hz_int : ∀ i : Fin n, z i = ((2 * a i + 1 : ℤ) : ℝ) := fun i ↦ by
      rcases hz i with h1 | h1 <;> simp [a, h1]; norm_num
    simp_rw [hz_int]; push_cast
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hsum_abs : (1 : ℝ) ≤ |∑ i : Fin n, z i| := by
    rw [hsum_eq, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by dsimp only [n]; omega)
  rw [abs_mul, abs_of_pos (one_div_pos.mpr (by exact_mod_cast (by omega : 0 < n)))]
  exact (mul_one (1 / (n : ℝ))).symm.trans_le (mul_le_mul_of_nonneg_left hsum_abs (by positivity))

/-- Counterexample to the literal `\label{eq:subEbias}` inequality using $\log(1 / \delta)$:
for the quadratic location model $l(x, \theta) = (x - \theta)^2 / 2$ under the Rademacher law on
$\mathbb{R}$ with true parameter $\theta^* = 0$, $c_H = c_l = 1$, $M_4 = 0$, and sample mean MLE
$f_n(x) = \frac{1}{n}\sum_{i=1}^n x_i$, all standing hypotheses of Corollary 2 hold with
$I(0) = 1$, $\kappa(X, 0) = 0$, $\|d(X_1, Y_1)\|_{\theta_1} = 1$, and exact Mardia remainder
$\mathrm{rem}(n) = 0$. Yet:
1. For every odd sample size $n = 2m + 1$, the literal `\label{eq:subEbias}` inequality with exact
   remainder $0$ fails at $\delta = \exp(-1 / (100 n)) \in (0, 1)$.
2. No $o(1 / n)$ remainder sequence $\mathrm{rem} : \mathbb{N} \to \mathbb{R}$ can make the
   literal $\log(1 / \delta)$ bound hold for all $n \ge 1$ and $\delta \in (0, 1)$
   (`arXiv:2210.09398` Section 2.1, `\label{eq:subEbias}`). -/
theorem exists_counterexample_literal_subEbias_log_one_div :
    let l : ℝ → ℝ → ℝ := fun x θ ↦ (x - θ) ^ 2 / 2
    let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let f_seq : ∀ n : ℕ, (Fin n → ℝ) → ℝ := fun n x ↦ (1 / (n : ℝ)) * ∑ i : Fin n, x i
    HasRegularScore l Set.univ 1 1 ∧
      (∀ x : ℝ, ContDiff ℝ 3 (l x)) ∧
      (∀ x : ℝ, ∀ θ₁ θ₂ : ℝ,
        |deriv (deriv (deriv (l x))) θ₁ - deriv (deriv (deriv (l x))) θ₂| ≤ 0 * |θ₁ - θ₂|) ∧
      (∀ n : ℕ, 1 ≤ n → IsMleEstimator l Set.univ n (f_seq n) ∧ Measurable (f_seq n)) ∧
      ∫ x, deriv (l x) 0 ∂ν = 0 ∧
      fisherInfoAt l id ν 0 = 1 ∧
      ∫ x, deriv (l x) 0 ^ 2 ∂ν = fisherInfoAt l id ν 0 ∧
      scoreSkewnessAt l id ν 0 = 0 ∧
      MemLp (fun x ↦ deriv (l x) 0) 4 ν ∧
      MemLp (fun x ↦ deriv (deriv (l x)) 0) 4 ν ∧
      MemLp (fun x ↦ deriv (deriv (deriv (l x))) 0) 4 ν ∧
      HasFiniteTheta1Norm (fun p : ℝ × ℝ ↦ dist p.1 p.2) (ν.prod ν) ∧
      orliczTheta1Norm (fun p : ℝ × ℝ ↦ dist p.1 p.2) (ν.prod ν) = 1 ∧
      (∀ m : ℕ,
        let n := 2 * m + 1
        let d1 : Fin n → ℝ := fun _ ↦
          orliczTheta1Norm (fun p : ℝ × ℝ ↦ dist p.1 p.2) (ν.prod ν)
        let P := Measure.pi (fun _ : Fin n ↦ ν)
        ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
          P.real {z | |f_seq n z - 0| ≤
            2 * 1 / (Real.sqrt (n : ℝ) * 1) *
              Real.sqrt ((1 / (n : ℝ)) * (∑ k : Fin n, d1 k ^ 2) * Real.log (1 / δ)) +
            (1 / (n : ℝ)) * ((Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ d1 *
              Real.log (δ⁻¹)) / (1 / 1) +
              |scoreSkewnessAt l id ν 0| / (2 * fisherInfoAt l id ν 0 ^ 2))} < 1 - δ) ∧
      ¬ (∃ rem : ℕ → ℝ, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * rem n) Filter.atTop (𝓝 0) ∧
        ∀ (n : ℕ) (hn : 1 ≤ n), ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
          let d1 : Fin n → ℝ := fun _ ↦
            orliczTheta1Norm (fun p : ℝ × ℝ ↦ dist p.1 p.2) (ν.prod ν)
          let P := Measure.pi (fun _ : Fin n ↦ ν)
          1 - δ ≤ P.real {z | |f_seq n z - 0| ≤
            2 * 1 / (Real.sqrt (n : ℝ) * 1) *
              Real.sqrt ((1 / (n : ℝ)) * (∑ k : Fin n, d1 k ^ 2) * Real.log (1 / δ)) +
            (1 / (n : ℝ)) * ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ d1 *
              Real.log (δ⁻¹)) / (1 / 1) +
              |scoreSkewnessAt l id ν 0| / (2 * fisherInfoAt l id ν 0 ^ 2)) + rem n}) := by
  intro l ν f_seq
  have hl_eq : ∀ x : ℝ, l x = fun θ ↦ (θ - x) ^ 2 / 2 := fun x ↦ funext fun _ ↦ by dsimp [l]; ring
  have hl_cont : ∀ x : ℝ, ContDiff ℝ 3 (l x) := fun x ↦
    hl_eq x ▸ ((contDiff_id.sub contDiff_const).pow 2).div_const 2
  have hderiv1 : ∀ x θ : ℝ, deriv (l x) θ = θ - x := fun x θ ↦
    hl_eq x ▸ ((((hasDerivAt_id θ).sub_const x).pow 2).div_const 2).congr_deriv (by simp) |>.deriv
  have hderiv2 : ∀ x θ : ℝ, deriv (deriv (l x)) θ = 1 := fun x θ ↦ by
    rw [show deriv (l x) = fun θ' ↦ θ' - x from funext (hderiv1 x)]
    exact ((hasDerivAt_id θ).sub_const x).deriv
  have hderiv3 : ∀ x θ : ℝ, deriv (deriv (deriv (l x))) θ = 0 := fun x θ ↦ by
    rw [show deriv (deriv (l x)) = fun _ ↦ 1 from funext (hderiv2 x)]
    exact (hasDerivAt_const θ (1 : ℝ)).deriv
  have hreg : HasRegularScore l Set.univ 1 1 := (hasRegularScore_iff _ _ _ _).mpr
    ⟨one_pos, one_pos, fun x θ ↦ (hl_cont x).differentiable (by norm_num) θ, fun x θ ↦ by
      rw [show deriv (l x) = fun θ' ↦ θ' - x from funext (hderiv1 x)]
      exact differentiableAt_id.sub (differentiableAt_const x),
      fun x θ _ ↦ (hderiv2 x θ).symm.le,
      fun x y θ _ ↦ by rw [hderiv1 x θ, hderiv1 y θ, Real.dist_eq]; simp [abs_sub_comm]⟩
  have hm4 : ∀ x θ₁ θ₂ : ℝ,
      |deriv (deriv (deriv (l x))) θ₁ - deriv (deriv (deriv (l x))) θ₂| ≤ 0 * |θ₁ - θ₂| :=
    fun x θ₁ θ₂ ↦ by rw [hderiv3 x θ₁, hderiv3 x θ₂]; simp
  have hmle : ∀ n : ℕ, 1 ≤ n → IsMleEstimator l Set.univ n (f_seq n) ∧ Measurable (f_seq n) := by
    intro n hn; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    refine ⟨(isMleEstimator_iff _ _ _ _).mpr fun x ↦ ⟨mem_univ _, fun θ _ ↦ ?_⟩,
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)⟩
    set θ₀ := f_seq n x
    have hsum0 : ∑ i : Fin n, (x i - θ₀) = 0 := by
      dsimp only [θ₀, f_seq]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]; field_simp [hn_pos.ne']; ring
    have hdiff : empNegLogLik l n x θ - empNegLogLik l n x θ₀ = (θ - θ₀) ^ 2 / 2 := by
      rw [empNegLogLik_def, empNegLogLik_def, ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [fun i : Fin n ↦ show l (x i) θ - l (x i) θ₀ =
        (θ₀ - θ) * (x i - θ₀) + (θ - θ₀) ^ 2 / 2 from by dsimp [l]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, mul_zero, zero_add, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
    exact sub_nonneg.mp (hdiff ▸ div_nonneg (sq_nonneg (θ - θ₀)) zero_le_two)
  have hscore0 : ∫ x, deriv (l x) 0 ∂ν = 0 := by
    simp_rw [hderiv1 _ 0, zero_sub]
    rw [integral_neg, TauCeti.Probability.integral_id_rademacherMeasure, neg_zero]
  have hfisher : fisherInfoAt l id ν 0 = 1 := by
    rw [fisherInfoAt_def]; simp_rw [id_eq, hderiv2 _ 0]; simp [probReal_univ]
  have hbart : ∫ x, deriv (l x) 0 ^ 2 ∂ν = fisherInfoAt l id ν 0 := by
    rw [hfisher]; simp_rw [hderiv1 _ 0, zero_sub, neg_sq]
    rw [TauCeti.Probability.integral_pow_rademacherMeasure]; norm_num
  have hskew : scoreSkewnessAt l id ν 0 = 0 := by
    rw [scoreSkewnessAt_def]; simp_rw [id_eq, hderiv2 _ 0, hderiv3 _ 0, mul_one]
    rw [hscore0, integral_zero]; ring
  have hU_lp : MemLp (fun x ↦ deriv (l x) 0) 4 ν := by
    rw [show (fun x : ℝ ↦ deriv (l x) 0) = fun x ↦ -x from funext fun x ↦ by rw [hderiv1 x 0]; ring]
    refine MemLp.of_bound measurable_id.neg.aestronglyMeasurable 1
      ((TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id).mono
        fun x hx ↦ by rw [Real.norm_eq_abs, abs_neg]; rcases hx with rfl | rfl <;> norm_num)
  have hV_lp : MemLp (fun x ↦ deriv (deriv (l x)) 0) 4 ν := by
    simpa only [hderiv2 _ 0] using memLp_const (1 : ℝ)
  have hW_lp : MemLp (fun x ↦ deriv (deriv (deriv (l x))) 0) 4 ν := by
    simpa only [hderiv3 _ 0] using memLp_const (0 : ℝ)
  obtain ⟨hfin1, hd1_eq⟩ := rademacher_dist_hasFiniteTheta1Norm
  have h_fail_odd : ∀ (m : ℕ) (r : ℝ), r < 1 / (2 * ((2 * m + 1 : ℕ) : ℝ)) →
      let n := 2 * m + 1
      let d1 : Fin n → ℝ := fun _ ↦
        orliczTheta1Norm (fun p : ℝ × ℝ ↦ dist p.1 p.2) (ν.prod ν)
      let P := Measure.pi (fun _ : Fin n ↦ ν)
      ∃ δ ∈ Set.Ioo (0 : ℝ) 1, P.real {z | |f_seq n z - 0| ≤
        2 * 1 / (Real.sqrt (n : ℝ) * 1) *
          Real.sqrt ((1 / (n : ℝ)) * (∑ k : Fin n, d1 k ^ 2) * Real.log (1 / δ)) +
        (1 / (n : ℝ)) * ((Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ d1 *
          Real.log (δ⁻¹)) / (1 / 1) +
          |scoreSkewnessAt l id ν 0| / (2 * fisherInfoAt l id ν 0 ^ 2)) + r} < 1 - δ := by
    intro m r hr n d1 P
    set δ := Real.exp (-(1 : ℝ) / (100 * (n : ℝ)))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by norm_num) (by positivity))⟩
    set rhs : ℝ := 2 * 1 / (Real.sqrt (n : ℝ) * 1) *
        Real.sqrt ((1 / (n : ℝ)) * (∑ k : Fin n, d1 k ^ 2) * Real.log (1 / δ)) +
      (1 / (n : ℝ)) * ((Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ d1 *
        Real.log (δ⁻¹)) / (1 / 1) +
        |scoreSkewnessAt l id ν 0| / (2 * fisherInfoAt l id ν 0 ^ 2)) + r
    have hlog : Real.log (1 / δ) = 1 / (100 * (n : ℝ)) := by
      rw [one_div, Real.log_inv, Real.log_exp]; ring
    have hsum_d1 : ∑ k : Fin n, d1 k ^ 2 = (n : ℝ) := by
      have hd1 : ∀ k : Fin n, d1 k = 1 := fun _ ↦ hd1_eq; simp [hd1]
    have hsup_d1 : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ d1 = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ hd1_eq.le)
        (hd1_eq.ge.trans (Finset.le_sup' d1 (Finset.mem_univ (⟨0, by omega⟩ : Fin n))))
    have hrhs_lt : rhs < 1 / (n : ℝ) := by
      dsimp only [rhs]; rw [hsum_d1, hsup_d1, ← one_div, hlog, hskew, hfisher]
      have h1 : Real.sqrt ((1 / (n : ℝ)) * (n : ℝ) * (1 / (100 * (n : ℝ)))) =
          1 / (10 * Real.sqrt (n : ℝ)) := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity),
          div_mul_div_comm, one_mul, mul_mul_mul_comm, Real.mul_self_sqrt hn_pos.le]
        field_simp [hn_pos.ne']; norm_num
      have hterm1 : 2 * 1 / (Real.sqrt (n : ℝ) * 1) * (1 / (10 * Real.sqrt (n : ℝ))) =
          1 / (5 * (n : ℝ)) := by
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
      have hterm2 : (1 / (n : ℝ)) * ((1 * (1 / (100 * (n : ℝ)))) / (1 / 1) +
          |0| / (2 * 1 ^ 2)) ≤ 1 / (100 * (n : ℝ)) := by
        simp only [abs_zero, zero_div, add_zero, div_one, one_mul]
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        rw [show (1 / (n : ℝ)) * (1 / (100 * (n : ℝ))) = 1 / (100 * (n : ℝ) ^ 2) by ring]
        gcongr; nlinarith
      have hsum_eq : 1 / (n : ℝ) -
          (1 / (5 * (n : ℝ)) + 1 / (100 * (n : ℝ)) + 1 / (2 * (n : ℝ))) =
          29 / (100 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
      have hgap : (0 : ℝ) < 29 / (100 * (n : ℝ)) := by positivity
      rw [h1, hterm1]; change r < 1 / (2 * (n : ℝ)) at hr; linarith
    have hnull : P {z | |f_seq n z - 0| ≤ rhs} = 0 := measure_mono_null
      (fun z hz ↦ by simp only [Set.mem_ofPred_eq, sub_zero] at hz ⊢; linarith)
      (ae_iff.mp (ae_abs_avg_rademacher_ge_inv_of_odd m))
    refine ⟨δ, hδ_mem, ?_⟩
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; linarith [hδ_mem.2]
  refine ⟨hreg, hl_cont, hm4, hmle, hscore0, hfisher, hbart, hskew,
    hU_lp, hV_lp, hW_lp, hfin1, hd1_eq, fun m ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ_mem, hlt⟩ := h_fail_odd m 0 (by positivity)
    exact ⟨δ, hδ_mem, by simpa only [add_zero] using hlt⟩
  · rintro ⟨rem, htend, hbound⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 (1 / 2) (by norm_num))
    have hr_lt : rem (2 * N + 1) < 1 / (2 * ((2 * N + 1 : ℕ) : ℝ)) := by
      have h1 := hN (2 * N + 1) (by omega); rw [lt_div_iff₀ (by positivity)]; linarith
    obtain ⟨δ, hδ_mem, hlt⟩ := h_fail_odd N (rem (2 * N + 1)) hr_lt
    linarith [hbound (2 * N + 1) (by omega) δ hδ_mem]

end Counterexample

end Papers.arxiv_2210_09398
