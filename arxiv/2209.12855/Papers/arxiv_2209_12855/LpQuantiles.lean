module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeria Bignozzi, Luca Merlo, Lea Petrella,
   "Inter-order relations between moments of a Student $t$ distribution, with an application to
   $L_p$-quantiles", arXiv:2209.12855, https://arxiv.org/abs/2209.12855v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12855.AsymmetricLoss
public import Papers.arxiv_2209_12855.LpQuantileDefs
public import Papers.arxiv_2209_12855.MomentRelations
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.HalfStudentT.Moments
import TauCeti.Probability.Distributions.StudentT.Cdf
import TauCeti.Probability.Distributions.StudentT.Moments
import TauCeti.Probability.Distributions.StudentT.Quantile

/-!
# Equality Relations for $L_p$-Quantiles of the Student $t$ Distribution

This module completes the formalization of Section 4 of Bignozzi, Merlo, and Petrella
("Inter-order relations between moments of a Student $t$ distribution, with an application to
$L_p$-quantiles", arXiv:2209.12855) under standard Lean axioms, combining the general
$L_p$-quantile theory in `Papers.arxiv-2209.12855.LpQuantileDefs` with the Student $t$
inter-order partial moment relations in `Papers.arxiv-2209.12855.MomentRelations`.

## Main declarations

* `Papers.arxiv_2209_12855.lpQuantile_studentTMeasure_eq`,
  `Papers.arxiv_2209_12855.lpQuantile_studentT_eq` — inter-order equality of Student $t$
  $L_p$-quantiles: for $n \ge 1$ degrees of freedom, $1 \le j \le n$, and any $\tau \in (0, 1)$,
  $\rho_{n - j + 1, \tau}(Y) = \rho_{j, \tau}(Y)$.
* `Papers.arxiv_2209_12855.lpQuantile_studentT_affine_eq`,
  `Papers.arxiv_2209_12855.lpQuantile_studentTMeasure_map_affine_eq` — positive affine
  invariance of the inter-order equality $\rho_{n - j + 1, \tau}(X) = \rho_{j, \tau}(X)$ for
  $X \overset{d}{=} a + b Y$ ($a \in \mathbb{R}, b > 0$).
* `Papers.arxiv_2209_12855.lpQuantile_studentT_one_eq`,
  `Papers.arxiv_2209_12855.lpQuantile_studentT_two_eq`,
  `Papers.arxiv_2209_12855.lpQuantile_studentT_two_two_eq`,
  `Papers.arxiv_2209_12855.lpQuantile_studentT_three_one_eq`,
  `Papers.arxiv_2209_12855.lpQuantile_studentT_four_one_eq`,
  `Papers.arxiv_2209_12855.lpQuantile_studentT_four_two_eq` — classical special cases ($j = 1$
  quantile equality, $j = 2$ expectile equality, and the $n = 2, 3, 4$ cases discussed in the
  paper).
* `Papers.arxiv_2209_12855.strictMonoOn_lpQuantile_studentT`,
  `Papers.arxiv_2209_12855.lpQuantile_studentT_one_sub`,
  `Papers.arxiv_2209_12855.lpQuantile_studentT_half`,
  `Papers.arxiv_2209_12855.lpQuantile_studentT_pos`,
  `Papers.arxiv_2209_12855.lpQuantile_studentT_neg_of_lt_half` — monotonicity, reflection
  symmetry about $\tau = 1/2$, and sign properties for Student $t$ $L_p$-quantiles.
* `Papers.arxiv_2209_12855.lpQuantile_studentT_isMinOn_score`,
  `Papers.arxiv_2209_12855.lpQuantile_studentT_score_lt_of_ne`,
  `Papers.arxiv_2209_12855.lpQuantile_studentT_three_two_eq_zero_witness` — joint
  non-vacuity and simultaneous expected-loss minimization witnesses.

## Source correspondence

* Section 4, Theorem 4.1 (`\label{mainth}`, `\eqref{eq:equalitiLp}`):
  `lpQuantile_studentTMeasure_eq`, `lpQuantile_studentT_eq`.
* Section 4, Corollary 4.2:
  `lpQuantile_studentTMeasure_map_affine_eq`, `lpQuantile_studentT_affine_eq`.
* Section 4, Figure 2 and surrounding discussion:
  `strictMonoOn_lpQuantile_studentT`, `lpQuantile_studentT_one_sub`,
  `lpQuantile_studentT_half`, `lpQuantile_studentT_three_one_eq`,
  `lpQuantile_studentT_four_one_eq`, `lpQuantile_studentT_four_two_eq`,
  `lpQuantile_studentT_two_two_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

namespace Papers.arxiv_2209_12855

/-! ### Integrability and regularity lemmas for Student $t$ laws -/

private lemma integrable_abs_pow_studentTMeasure {n : ℕ} (hn : 0 < n) {k : ℕ} (hkn : k < n) :
    Integrable (fun y : ℝ ↦ |y| ^ k) (studentTMeasure (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (integrable_pow_halfStudentTMeasure_iff hnR one_pos k).mpr (by exact_mod_cast hkn)
  rw [halfStudentTMeasure_of_pos one_pos, integrable_map_measure (by fun_prop) (by fun_prop)] at h
  simpa [Function.comp_def] using h

private lemma isNegInvariant_studentTMeasure (n : ℕ) :
    (studentTMeasure (n : ℝ)).IsNegInvariant :=
  ⟨by rw [Measure.neg_def, studentTMeasure_map_neg]⟩

private lemma isProbabilityMeasure_studentTMeasure_nat {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (studentTMeasure (n : ℝ)) :=
  isProbabilityMeasure_studentTMeasure (by exact_mod_cast hn)

private lemma integrable_id_studentTMeasure_nat {n : ℕ} (hn : 2 ≤ n) :
    Integrable id (studentTMeasure (n : ℝ)) :=
  (integrable_id_studentTMeasure_iff (by exact_mod_cast (by omega : 0 < n))).mpr
    (by exact_mod_cast (by omega : 1 < n))

private lemma integrable_abs_pow_studentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {n : ℕ} (hn : 0 < n) {k : ℕ} (hkn : k < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) :
    Integrable (fun ω ↦ |Y ω| ^ k) P := by
  have h := integrable_abs_pow_studentTMeasure hn hkn
  rw [← hY.map_eq, integrable_map_measure (by fun_prop) hY.aemeasurable] at h
  simpa [Function.comp_def] using h

private lemma integrable_id_studentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {n : ℕ} (hn : 2 ≤ n) (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) :
    Integrable Y P := by
  have h := integrable_id_studentTMeasure_nat hn
  rw [← hY.map_eq, integrable_map_measure aestronglyMeasurable_id hY.aemeasurable] at h
  simpa [Function.comp_def] using h

private lemma lpQuantile_studentTMeasure_eq_one_case {n : ℕ} (hn : 2 ≤ n) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    measureLpQuantile n τ (studentTMeasure (n : ℝ)) =
      measureLpQuantile 1 τ (studentTMeasure (n : ℝ)) := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hprob := isProbabilityMeasure_studentTMeasure_nat hn0
  have hcont := continuous_cdf_studentTMeasure hnR
  have hmono := strictMono_cdf_studentTMeasure hnR
  have hint_n := integrable_abs_pow_studentTMeasure hn0 (by omega : n - 1 < n)
  have hint_1 := integrable_abs_pow_studentTMeasure hn0 (by omega : 1 - 1 < n)
  set m := measureLpQuantile 1 τ (studentTMeasure (n : ℝ))
  have hfoc₁ : τ * (∫ y in Set.Ioi m, (y - m) ^ (1 - 1) ∂studentTMeasure (n : ℝ)) =
      (1 - τ) * (∫ y in Set.Iic m, (m - y) ^ (1 - 1) ∂studentTMeasure (n : ℝ)) :=
    (measureLpQuantile_eq_iff_setIntegral_foc le_rfl hτ (studentTMeasure (n : ℝ)) hcont hmono
      hint_1 m).mp rfl
  have hup := upperPartialMoment_studentTMeasure_sub (n := n) (j := 1) le_rfl hn0 m
  have hlo := lowerPartialMoment_studentTMeasure_sub (n := n) (j := 1) le_rfl hn0 m
  simp only [upperPartialMoment_def, lowerPartialMoment_def, id_eq] at hup hlo
  change ∫ y in Set.Ioi m, (y - m) ^ (n - 1) ∂studentTMeasure (n : ℝ) =
      momentScaleFactor n 1 m *
        ∫ y in Set.Ioi m, (y - m) ^ (1 - 1) ∂studentTMeasure (n : ℝ) at hup
  change ∫ y in Set.Iic m, (m - y) ^ (n - 1) ∂studentTMeasure (n : ℝ) =
      momentScaleFactor n 1 m *
        ∫ y in Set.Iic m, (m - y) ^ (1 - 1) ∂studentTMeasure (n : ℝ) at hlo
  have hfoc_n : τ * (∫ y in Set.Ioi m, (y - m) ^ (n - 1) ∂studentTMeasure (n : ℝ)) =
      (1 - τ) * (∫ y in Set.Iic m, (m - y) ^ (n - 1) ∂studentTMeasure (n : ℝ)) := by
    rw [hup, hlo]
    calc
      τ * (momentScaleFactor n 1 m * ∫ y in Set.Ioi m, (y - m) ^ (1 - 1) ∂studentTMeasure (n : ℝ))
          = momentScaleFactor n 1 m *
              (τ * ∫ y in Set.Ioi m, (y - m) ^ (1 - 1) ∂studentTMeasure (n : ℝ)) := by ring
      _ = momentScaleFactor n 1 m *
            ((1 - τ) * ∫ y in Set.Iic m, (m - y) ^ (1 - 1) ∂studentTMeasure (n : ℝ)) := by
          rw [hfoc₁]
      _ = (1 - τ) *
            (momentScaleFactor n 1 m *
              ∫ y in Set.Iic m, (m - y) ^ (1 - 1) ∂studentTMeasure (n : ℝ)) := by ring
  exact (measureLpQuantile_eq_iff_setIntegral_foc (by omega : 1 ≤ n) hτ
    (studentTMeasure (n : ℝ)) hcont hmono hint_n m).mpr hfoc_n

private lemma lpQuantile_studentTMeasure_eq_ge_two_case {n j : ℕ} (hj : 2 ≤ j) (hjn : j < n)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    measureLpQuantile (n - j + 1) τ (studentTMeasure (n : ℝ)) =
      measureLpQuantile j τ (studentTMeasure (n : ℝ)) := by
  have hn0 : 0 < n := by omega
  have hprob := isProbabilityMeasure_studentTMeasure_nat hn0
  have hint_nj := integrable_abs_pow_studentTMeasure hn0 (by omega : n - j + 1 - 1 < n)
  have hint_j := integrable_abs_pow_studentTMeasure hn0 (by omega : j - 1 < n)
  set m := measureLpQuantile j τ (studentTMeasure (n : ℝ))
  have hk_j : 1 ≤ j - 1 := by omega
  have hk_nj : 1 ≤ n - j := by omega
  have hfoc_j : τ * (∫ y, (y - m)⁺ ^ (j - 1) ∂studentTMeasure (n : ℝ)) =
      (1 - τ) * (∫ y, (y - m)⁻ ^ (j - 1) ∂studentTMeasure (n : ℝ)) :=
    (measureLpQuantile_eq_iff_foc hj hτ (studentTMeasure (n : ℝ)) hint_j m).mp rfl
  have hup := upperPartialMoment_studentTMeasure_sub (n := n) (j := j) (by omega) hjn.le m
  have hlo := lowerPartialMoment_studentTMeasure_sub (n := n) (j := j) (by omega) hjn.le m
  rw [upperPartialMoment_eq_integral_posPart_pow aemeasurable_id hk_nj,
    upperPartialMoment_eq_integral_posPart_pow aemeasurable_id hk_j] at hup
  rw [lowerPartialMoment_eq_integral_negPart_pow aemeasurable_id hk_nj,
    lowerPartialMoment_eq_integral_negPart_pow aemeasurable_id hk_j] at hlo
  simp only [id_eq] at hup hlo
  have hnj1 : n - j + 1 - 1 = n - j := by omega
  have hfoc_nj : τ * (∫ y, (y - m)⁺ ^ (n - j + 1 - 1) ∂studentTMeasure (n : ℝ)) =
      (1 - τ) * (∫ y, (y - m)⁻ ^ (n - j + 1 - 1) ∂studentTMeasure (n : ℝ)) := by
    rw [hnj1, hup, hlo]
    calc
      τ * (momentScaleFactor n j m * ∫ y, (y - m)⁺ ^ (j - 1) ∂studentTMeasure (n : ℝ)) =
          momentScaleFactor n j m *
            (τ * ∫ y, (y - m)⁺ ^ (j - 1) ∂studentTMeasure (n : ℝ)) := by ring
      _ = momentScaleFactor n j m *
            ((1 - τ) * ∫ y, (y - m)⁻ ^ (j - 1) ∂studentTMeasure (n : ℝ)) := by rw [hfoc_j]
      _ = (1 - τ) *
            (momentScaleFactor n j m * ∫ y, (y - m)⁻ ^ (j - 1) ∂studentTMeasure (n : ℝ)) := by ring
  exact (measureLpQuantile_eq_iff_foc (by omega : 2 ≤ n - j + 1) hτ
    (studentTMeasure (n : ℝ)) hint_nj m).mpr hfoc_nj

/-! ### Main inter-order equality theorems -/

/-- **Inter-order equality of Student $t$ $L_p$-quantiles (measure form)**: for any integer
degrees of freedom `n ≥ 1`, any `1 ≤ j ≤ n`, and any `τ ∈ (0, 1)`, the $L_{n-j+1}$-quantile
and $L_j$-quantile of `studentTMeasure n` coincide. -/
theorem lpQuantile_studentTMeasure_eq {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    measureLpQuantile (n - j + 1) τ (studentTMeasure (n : ℝ)) =
      measureLpQuantile j τ (studentTMeasure (n : ℝ)) := by
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
  · have : j = 1 := by omega
    subst this
    rfl
  · rcases eq_or_lt_of_le hj with rfl | hj2
    · rw [show n - 1 + 1 = n by omega]
      exact lpQuantile_studentTMeasure_eq_one_case hn2 hτ
    · rcases eq_or_lt_of_le hjn with rfl | hjn_lt
      · have h1 : j - j + 1 = 1 := by omega
        rw [h1]
        exact (lpQuantile_studentTMeasure_eq_one_case hn2 hτ).symm
      · exact lpQuantile_studentTMeasure_eq_ge_two_case hj2 hjn_lt hτ

/-- **Inter-order equality of Student $t$ $L_p$-quantiles**: for a random variable `Y` with
Student $t$ distribution of `n ≥ 1` integer degrees of freedom, any `1 ≤ j ≤ n`, and any level
`τ ∈ (0, 1)`, $\rho_{n - j + 1, \tau}(Y) = \rho_{j, \tau}(Y)$. -/
theorem lpQuantile_studentT_eq {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {P : Measure Ω}
    {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (hY : HasLaw Y (studentTMeasure (n : ℝ)) P)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    lpQuantile (n - j + 1) τ Y P = lpQuantile j τ Y P := by
  rw [lpQuantile_eq_of_hasLaw hY, lpQuantile_eq_of_hasLaw hY]
  exact lpQuantile_studentTMeasure_eq hj hjn hτ

/-- **Measure-level inter-order equality for affine Student $t$ laws**: for any `a : ℝ`, `b > 0`,
`1 ≤ j ≤ n`, and `τ ∈ (0, 1)`, the $L_{n-j+1}$-quantile and $L_j$-quantile of the pushed-forward
law `(studentTMeasure n).map (fun x ↦ a + b * x)` coincide. -/
theorem lpQuantile_studentTMeasure_map_affine_eq {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    measureLpQuantile (n - j + 1) τ ((studentTMeasure (n : ℝ)).map fun x ↦ a + b * x) =
      measureLpQuantile j τ ((studentTMeasure (n : ℝ)).map fun x ↦ a + b * x) := by
  have hn0 : 0 < n := by omega
  have hprob := isProbabilityMeasure_studentTMeasure_nat hn0
  have hint_nj := integrable_abs_pow_studentTMeasure hn0 (by omega : n - j + 1 - 1 < n)
  have hint_j := integrable_abs_pow_studentTMeasure hn0 (by omega : j - 1 < n)
  rw [measureLpQuantile_map_affine (by omega : 1 ≤ n - j + 1) hτ _ hint_nj a hb,
    measureLpQuantile_map_affine hj hτ _ hint_j a hb,
    lpQuantile_studentTMeasure_eq hj hjn hτ]

/-- **Inter-order equality for affine transformations of Student $t$**: if `X` has the same law
as `a + b * Y` where `Y` has Student $t$ distribution with `n ≥ 1` degrees of freedom, `a : ℝ`,
and `0 < b`, then $\rho_{n - j + 1, \tau}(X) = \rho_{j, \tau}(X)$ for all `1 ≤ j ≤ n` and
`τ ∈ (0, 1)`. -/
theorem lpQuantile_studentT_affine_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Ω → ℝ} {P : Measure Ω} {Y : Ω' → ℝ} {Q : Measure Ω'} {n j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (hY : HasLaw Y (studentTMeasure (n : ℝ)) Q)
    (a : ℝ) {b : ℝ} (hb : 0 < b)
    (hX : IdentDistrib X (fun ω ↦ a + b * Y ω) P Q) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    lpQuantile (n - j + 1) τ X P = lpQuantile j τ X P := by
  have hm : Measurable (fun x : ℝ ↦ a + b * x) := by fun_prop
  have hcomp : P.map X = (studentTMeasure (n : ℝ)).map (fun x ↦ a + b * x) := by
    rw [hX.map_eq]
    have hfun : (fun ω ↦ a + b * Y ω) = (fun x ↦ a + b * x) ∘ Y := rfl
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hY.aemeasurable, hY.map_eq]
  rw [lpQuantile_def, lpQuantile_def, hcomp]
  exact lpQuantile_studentTMeasure_map_affine_eq hj hjn hτ a hb

/-! ### Classical specializations (`j = 1`, `j = 2`, `n = 2, 3, 4`) -/

/-- Special case `j = 1`: for a Student $t$ distribution with `n ≥ 1` degrees of freedom, the
$L_n$-quantile coincides with the $L_1$-quantile (ordinary quantile). -/
theorem lpQuantile_studentT_one_eq {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) (hY : HasLaw Y (studentTMeasure (n : ℝ)) P)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    lpQuantile n τ Y P = (P.map Y).quantile τ := by
  have hn0 : 0 < n := by omega
  have hprob := isProbabilityMeasure_studentTMeasure_nat hn0
  have heq := lpQuantile_studentT_eq le_rfl hn hY hτ
  rw [show n - 1 + 1 = n by omega] at heq
  rw [heq, lpQuantile_def, hY.map_eq, measureLpQuantile_one_eq_quantile]

/-- Explicit quantile formula for the $L_n$-quantile of a Student $t$ distribution with `n ≥ 1`
degrees of freedom. -/
theorem lpQuantile_studentT_eq_quantile {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) (hY : HasLaw Y (studentTMeasure (n : ℝ)) P)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    lpQuantile n τ Y P = (studentTMeasure (n : ℝ)).quantile τ := by
  rw [lpQuantile_studentT_one_eq hn hY hτ, hY.map_eq]

/-- Special case `j = 2`: for a Student $t$ distribution with `n ≥ 2` degrees of freedom, the
$L_{n-1}$-quantile coincides with the $L_2$-quantile (expectile). -/
theorem lpQuantile_studentT_two_eq {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {P : Measure Ω}
    {n : ℕ} (hn : 2 ≤ n) (hY : HasLaw Y (studentTMeasure (n : ℝ)) P)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    lpQuantile (n - 1) τ Y P = lpQuantile 2 τ Y P := by
  simpa only [show n - 2 + 1 = n - 1 by omega] using lpQuantile_studentT_eq (by omega) hn hY hτ

/-- Koenker's `n = 2` case: for a Student $t$ distribution with `2` degrees of freedom, the
expectile (`p = 2`) and quantile (`p = 1`) coincide at every level `τ ∈ (0, 1)`. -/
theorem lpQuantile_studentT_two_two_eq {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {P : Measure Ω} (hY : HasLaw Y (studentTMeasure (2 : ℝ)) P)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    lpQuantile 2 τ Y P = lpQuantile 1 τ Y P := by
  simpa using lpQuantile_studentT_eq (n := 2) (j := 1) le_rfl (by omega) hY hτ

/-- Specialization at `n = 3`: $\rho_{3,\tau}(Y) = \rho_{1,\tau}(Y)$ for all
$\tau \in (0, 1)$. -/
theorem lpQuantile_studentT_three_one_eq {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {P : Measure Ω} (hY : HasLaw Y (studentTMeasure (3 : ℝ)) P)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    lpQuantile 3 τ Y P = lpQuantile 1 τ Y P := by
  simpa using lpQuantile_studentT_eq (n := 3) (j := 1) le_rfl (by omega) hY hτ

/-- Specialization at `n = 4`, `j = 1`: $\rho_{4,\tau}(Y) = \rho_{1,\tau}(Y)$ for all
$\tau \in (0, 1)$. -/
theorem lpQuantile_studentT_four_one_eq {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {P : Measure Ω} (hY : HasLaw Y (studentTMeasure (4 : ℝ)) P)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    lpQuantile 4 τ Y P = lpQuantile 1 τ Y P := by
  simpa using lpQuantile_studentT_eq (n := 4) (j := 1) le_rfl (by omega) hY hτ

/-- Specialization at `n = 4`, `j = 2`: $\rho_{3,\tau}(Y) = \rho_{2,\tau}(Y)$ for all
$\tau \in (0, 1)$. -/
theorem lpQuantile_studentT_four_two_eq {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {P : Measure Ω} (hY : HasLaw Y (studentTMeasure (4 : ℝ)) P)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    lpQuantile 3 τ Y P = lpQuantile 2 τ Y P := by
  simpa using lpQuantile_studentT_eq (n := 4) (j := 2) (by omega) (by omega) hY hτ

/-! ### Monotonicity, symmetry about $\tau = 1/2$, and score optimality -/

/-- For a Student $t$ random variable with `n` degrees of freedom and `1 ≤ j ≤ n`, the map
`τ ↦ lpQuantile j τ Y P` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_lpQuantile_studentT {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {P : Measure Ω} {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) :
    StrictMonoOn (fun τ ↦ lpQuantile j τ Y P) (Set.Ioo 0 1) := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hprob := isProbabilityMeasure_studentTMeasure_nat hn0
  have hcont := continuous_cdf_studentTMeasure hnR
  have hint := integrable_abs_pow_studentTMeasure hn0 (by omega : j - 1 < n)
  simp_rw [lpQuantile_eq_of_hasLaw hY]
  exact strictMonoOn_measureLpQuantile hj (studentTMeasure (n : ℝ)) hcont hint

/-- Reflection symmetry of Student $t$ $L_p$-quantiles:
$\rho_{j, 1 - \tau}(Y) = -\rho_{j, \tau}(Y)$ for `1 ≤ j ≤ n` and `τ ∈ (0, 1)`. -/
theorem lpQuantile_studentT_one_sub {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {P : Measure Ω}
    {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (hY : HasLaw Y (studentTMeasure (n : ℝ)) P)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    lpQuantile j (1 - τ) Y P = -lpQuantile j τ Y P := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hprob := isProbabilityMeasure_studentTMeasure_nat hn0
  have hinv := isNegInvariant_studentTMeasure n
  have hcont := continuous_cdf_studentTMeasure hnR
  have hmono := (strictMono_cdf_studentTMeasure hnR).strictMonoOn
    (cdf (studentTMeasure (n : ℝ)) ⁻¹' Set.Ioo 0 1)
  have hint := integrable_abs_pow_studentTMeasure hn0 (by omega : j - 1 < n)
  rw [lpQuantile_eq_of_hasLaw hY, lpQuantile_eq_of_hasLaw hY]
  exact measureLpQuantile_one_sub_of_isNegInvariant hj hτ (studentTMeasure (n : ℝ))
    hcont hmono hint

/-- At the center level `τ = 1 / 2`, every Student $t$ $L_j$-quantile vanishes (`1 ≤ j ≤ n`). -/
theorem lpQuantile_studentT_half {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {P : Measure Ω}
    {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) :
    lpQuantile j (1 / 2) Y P = 0 := by
  have h := lpQuantile_studentT_one_sub hj hjn hY (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  norm_num at h
  linarith

/-- For `τ ∈ (1 / 2, 1)` and `1 ≤ j ≤ n`, $\rho_{j,\tau}(Y) > 0$ for Student $t$ with `n` d.f. -/
theorem lpQuantile_studentT_pos {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {P : Measure Ω}
    {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (hY : HasLaw Y (studentTMeasure (n : ℝ)) P)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    0 < lpQuantile j τ Y P := by
  have hmono := strictMonoOn_lpQuantile_studentT hj hjn hY
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hτ' : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
  simpa only [lpQuantile_studentT_half hj hjn hY] using hmono hhalf hτ' hτ.1

/-- For `τ ∈ (0, 1 / 2)` and `1 ≤ j ≤ n`, $\rho_{j,\tau}(Y) < 0$ for Student $t$ with `n` d.f. -/
theorem lpQuantile_studentT_neg_of_lt_half {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {P : Measure Ω} {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    lpQuantile j τ Y P < 0 := by
  have hmono := strictMonoOn_lpQuantile_studentT hj hjn hY
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hτ' : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
  simpa only [lpQuantile_studentT_half hj hjn hY] using hmono hτ' hhalf hτ.2

/-- **Simultaneous score minimization**: when `1 ≤ j < n` and `Y` has Student $t$ law with `n`
degrees of freedom (so the `j`-th moment is finite), $\rho_{n - j + 1, \tau}(Y)$ simultaneously
globally minimizes the $j$-th asymmetric power loss $\E[\ell_{j,\tau}(Y - m)]$, and does so
strictly uniquely. -/
theorem lpQuantile_studentT_isMinOn_score {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {P : Measure Ω} {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsMinOn (fun m : ℝ ↦ ∫ ω, asymmetricPowerLoss j τ (Y ω - m) ∂P) Set.univ
      (lpQuantile (n - j + 1) τ Y P) := by
  have hn0 : 0 < n := by omega
  have hprob : IsProbabilityMeasure P := by
    have h := isProbabilityMeasure_studentTMeasure_nat hn0
    rw [← hY.map_eq, Measure.isProbabilityMeasure_map_iff hY.aemeasurable] at h
    exact h
  rw [lpQuantile_studentT_eq hj hjn.le hY hτ]
  rcases eq_or_lt_of_le hj with rfl | hj2
  · have hn2 : 2 ≤ n := by omega
    have hcont : Continuous (cdf (P.map Y)) := by
      rw [hY.map_eq]; exact continuous_cdf_studentTMeasure (by exact_mod_cast hn0 : (0 : ℝ) < n)
    have hmono : StrictMono (cdf (P.map Y)) := by
      rw [hY.map_eq]; exact strictMono_cdf_studentTMeasure (by exact_mod_cast hn0 : (0 : ℝ) < n)
    exact isMinOn_expected_asymmetricPowerLoss_one hτ Y P hY.aemeasurable hcont hmono
      (integrable_id_studentT hn2 hY)
  · exact isMinOn_expected_asymmetricPowerLoss hj2 hτ Y P hY.aemeasurable
      (integrable_abs_pow_studentT hn0 hjn hY)

/-- Strict uniqueness of the simultaneous minimizer $\rho_{n - j + 1, \tau}(Y)$ of
$\E[\ell_{j,\tau}(Y - m)]$ when `1 ≤ j < n`. -/
theorem lpQuantile_studentT_score_lt_of_ne {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {P : Measure Ω} {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℝ} (hm : m ≠ lpQuantile (n - j + 1) τ Y P) :
    ∫ ω, asymmetricPowerLoss j τ (Y ω - lpQuantile (n - j + 1) τ Y P) ∂P <
      ∫ ω, asymmetricPowerLoss j τ (Y ω - m) ∂P := by
  have hn0 : 0 < n := by omega
  have hprob : IsProbabilityMeasure P := by
    have h := isProbabilityMeasure_studentTMeasure_nat hn0
    rw [← hY.map_eq, Measure.isProbabilityMeasure_map_iff hY.aemeasurable] at h
    exact h
  rw [lpQuantile_studentT_eq hj hjn.le hY hτ] at hm ⊢
  rcases eq_or_lt_of_le hj with rfl | hj2
  · have hn2 : 2 ≤ n := by omega
    have hcont : Continuous (cdf (P.map Y)) := by
      rw [hY.map_eq]; exact continuous_cdf_studentTMeasure (by exact_mod_cast hn0 : (0 : ℝ) < n)
    have hmono : StrictMono (cdf (P.map Y)) := by
      rw [hY.map_eq]; exact strictMono_cdf_studentTMeasure (by exact_mod_cast hn0 : (0 : ℝ) < n)
    exact expected_asymmetricPowerLoss_one_lt_of_ne hτ Y P hY.aemeasurable hcont hmono
      (integrable_id_studentT hn2 hY) hm
  · exact expected_asymmetricPowerLoss_lt_of_ne hj2 hτ Y P hY.aemeasurable
      (integrable_abs_pow_studentT hn0 hjn hY) hm

/-! ### Non-vacuity and concrete benchmark witnesses -/

/-- Canonical Student $t$ $L_p$-quantile witness for `n = 3`, `j = 2`, `τ = 1 / 2`:
`id` under `studentTMeasure 3` is a genuine probability space with finite second moment on which
both $\rho_{2, 1/2}$ and $\rho_{3 - 2 + 1, 1/2}$ evaluate to `0` and strictly minimize the
expected squared asymmetric loss. -/
theorem lpQuantile_studentT_three_two_eq_zero_witness :
    ∃ (P : Measure ℝ) (Y : ℝ → ℝ),
      IsProbabilityMeasure P ∧ HasLaw Y (studentTMeasure (3 : ℝ)) P ∧
        lpQuantile 2 (1 / 2) Y P = 0 ∧
        (∀ m : ℝ, m ≠ 0 →
          ∫ ω, asymmetricPowerLoss 2 (1 / 2) (Y ω - 0) ∂P <
            ∫ ω, asymmetricPowerLoss 2 (1 / 2) (Y ω - m) ∂P) := by
  have hprob := isProbabilityMeasure_studentTMeasure_nat (n := 3) (by norm_num)
  have hY : HasLaw (id : ℝ → ℝ) (studentTMeasure ((3 : ℕ) : ℝ)) (studentTMeasure ((3 : ℕ) : ℝ)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨studentTMeasure (3 : ℝ), id, hprob, hY, lpQuantile_studentT_half (by omega)
    (by omega) hY, fun m hm ↦ ?_⟩
  have heq := lpQuantile_studentT_half (n := 3) (j := 2) (by omega) (by omega) hY
  have h32 : lpQuantile (3 - 2 + 1) (1 / 2) (id : ℝ → ℝ) (studentTMeasure ((3 : ℕ) : ℝ)) = 0 := by
    simpa only [show 3 - 2 + 1 = 2 by norm_num] using heq
  have hτ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hlt := lpQuantile_studentT_score_lt_of_ne (n := 3) (j := 2)
    (by omega) (by omega) hY hτ (by rwa [h32])
  rw [h32] at hlt
  simpa only [Nat.cast_ofNat] using hlt

end Papers.arxiv_2209_12855
