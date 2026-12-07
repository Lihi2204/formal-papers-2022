module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Bhattacharjee, Vikash Kumar Dubey,
   Archan Mukhopadhyay, Sagar Chakraborty, "Periodic orbits in deterministic discrete-time
   evolutionary game dynamics: An information-theoretic perspective", arXiv:2210.00520 (v3),
   https://arxiv.org/abs/2210.00520, DOI: https://doi.org/10.1103/PhysRevE.107.064405. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00520.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Escort Divergence Bounds, Multi-Step Telescoping, and Correction-Term Analysis

This module establishes the analytical properties of the escort logarithm `escortLog` and escort
divergence `escortDiv`, proves the single-step and multi-step escort divergence lower bounds for
discrete-time escort-incentive dynamics on arbitrary finite strategy sets using the sign-adapted
nonnegative correction term `escortCorrection`, and proves a closed-form `q = 3` counterexample
showing why the literal fixed-index-2 correction term `escortCorrectionLiteral` requires the
ordering assumption `xHat 0 ≥ x 0`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_00520.escortLog_sub_eq_integral`,
  `Papers.arxiv_2210_00520.escortLog_mono`, `Papers.arxiv_2210_00520.escortLog_id`,
  `Papers.arxiv_2210_00520.escortDiv_self`, `Papers.arxiv_2210_00520.escortDiv_nonneg`,
  `Papers.arxiv_2210_00520.escortDiv_id_eq_discreteKLDiv`: fundamental properties of `escortLog`
  and `escortDiv`, including reduction to `discreteKLDiv` when `σ = id`.
- `Papers.arxiv_2210_00520.integral_escortLog_ge`,
  `Papers.arxiv_2210_00520.integral_inv_escort_ge`,
  `Papers.arxiv_2210_00520.integral_inv_escort_le`: bilateral integral bounds for monotone
  positive escort functions.
- `Papers.arxiv_2210_00520.escortCorrection_nonneg`,
  `Papers.arxiv_2210_00520.escortCorrectionLiteral_nonneg`,
  `Papers.arxiv_2210_00520.escortCorrection_eq_literal_of_ge`,
  `Papers.arxiv_2210_00520.escortDivDiff_eq_sum_integral`,
  `Papers.arxiv_2210_00520.escortDivDiff_ge_sum_mul_integral`,
  `Papers.arxiv_2210_00520.escortDivDiff_escortIncentive_ge`,
  `Papers.arxiv_2210_00520.escortDivDiff_escortIncentive_ge_literal`,
  `Papers.arxiv_2210_00520.eiss_with_correction_of_escortDivDiff_neg`,
  `Papers.arxiv_2210_00520.eiss_implies_corrected_eiss`: single-step divergence bounds and
  corrected EISS implications.
- `Papers.arxiv_2210_00520.escortDivDiffM_eq_sum`,
  `Papers.arxiv_2210_00520.escortDivDiffM_escortIncentive_ge`,
  `Papers.arxiv_2210_00520.iso_escort_with_correction_of_escortDivDiffM_neg`: multi-step
  telescoping bounds and corrected escort ISO implications.
- `Papers.arxiv_2210_00520.escortLog_cube`, `Papers.arxiv_2210_00520.escortDiv_cube`,
  `Papers.arxiv_2210_00520.counterexample_escortDivDiff_literal_single_step`,
  `Papers.arxiv_2210_00520.counterexample_escortDivDiffM_literal_two_step`: explicit `q = 3`
  formulas and single-step and two-step counterexamples to the fixed-index-2 correction formula
  without the `xHat 0 ≥ x 0` ordering assumption.

## Source correspondence

Source file: `pre_resub2.tex` (`arXiv:2210.00520v3`):
- Sec. II.B (, Eq. (10)), Sec. III.B
  (, Eq. (20)), Appendix A (,
  Eqs. , , –,
  ), Appendix C (,
  Eqs. (C1a)–(C1c), ).

## Formalization Notes

See `README.md#formalization-notes` for the sign-ordering discrepancy in Appendix A and Appendix
C, resolved by the
sign-adapted correction `escortCorrection`.
-/

public section

open scoped BigOperators
open ProbabilityTheory InformationTheory MeasureTheory

namespace Papers.arxiv_2210_00520

section EscortLogAndDiv

variable {ι : Type*}

private lemma uIcc_subset_Ioc_of_mem {a b : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hb : b ∈ Set.Ioc (0 : ℝ) 1) : Set.uIcc a b ⊆ Set.Ioc (0 : ℝ) 1 := by
  intro u hu
  rw [Set.mem_uIcc] at hu
  rcases hu with ⟨hau, hub⟩ | ⟨hbu, hua⟩
  · exact ⟨lt_of_lt_of_le ha.1 hau, le_trans hub hb.2⟩
  · exact ⟨lt_of_lt_of_le hb.1 hbu, le_trans hua ha.2⟩

private lemma antitoneOn_inv_escort {σ : ℝ → ℝ} (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) :
    AntitoneOn (fun u ↦ (σ u)⁻¹) (Set.Ioc (0 : ℝ) 1) := by
  intro u hu v hv huv
  exact inv_anti₀ (hσ_pos u hu) (hσ_mono hu hv huv)

private lemma intervalIntegrable_inv_escort {σ : ℝ → ℝ}
    (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun u ↦ (σ u)⁻¹) volume a b :=
  ((antitoneOn_inv_escort hσ_pos hσ_mono).mono (uIcc_subset_Ioc_of_mem ha hb)).intervalIntegrable

private lemma IsInteriorProbDist.mem_Ioc [Fintype ι] {x : ι → ℝ} (hx : IsInteriorProbDist x)
    (i : ι) : x i ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨hx.pos i, hx.isProbDist.le_one i⟩

/-- Difference of escort logarithms expressed as an integral over `a..b`. -/
theorem escortLog_sub_eq_integral {σ : ℝ → ℝ} (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    escortLog σ b - escortLog σ a = ∫ u in a..b, (σ u)⁻¹ := by
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h1a := intervalIntegrable_inv_escort hσ_pos hσ_mono h1 ha
  have hab := intervalIntegrable_inv_escort hσ_pos hσ_mono ha hb
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1a hab
  rw [escortLog_def, escortLog_def]
  linarith

/-- The escort logarithm is nondecreasing on `(0, 1]` whenever `σ` is positive and nondecreasing
on `(0, 1]`. -/
theorem escortLog_mono {σ : ℝ → ℝ} (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) :
    MonotoneOn (escortLog σ) (Set.Ioc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hsub := escortLog_sub_eq_integral hσ_pos hσ_mono ha hb
  have hnn : 0 ≤ ∫ u in a..b, (σ u)⁻¹ := by
    refine intervalIntegral.integral_nonneg hab fun u hu ↦ ?_
    have hu_mem : u ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le ha.1 hu.1, le_trans hu.2 hb.2⟩
    exact inv_nonneg.mpr (hσ_pos u hu_mem).le
  linarith

private lemma intervalIntegrable_escortLog {σ : ℝ → ℝ}
    (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    IntervalIntegrable (escortLog σ) volume a b :=
  ((escortLog_mono hσ_pos hσ_mono).mono (uIcc_subset_Ioc_of_mem ha hb)).intervalIntegrable

/-- For the identity escort function, `escortLog id` coincides with the natural logarithm on
`(0, ∞)`. -/
theorem escortLog_id {x : ℝ} (hx : 0 < x) : escortLog id x = Real.log x := by
  rw [escortLog_def]
  change ∫ u in (1 : ℝ)..x, u⁻¹ = Real.log x
  rw [integral_inv_of_pos (by norm_num) hx, div_one]

/-- The escort divergence vanishes on identical arguments. -/
theorem escortDiv_self [Fintype ι] (σ : ℝ → ℝ) (p : ι → ℝ) : escortDiv σ p p = 0 := by
  rw [escortDiv_def]
  simp

/-- Bilateral lower bound for the integral of `escortLog σ`: holds for both `a ≤ b` and `b < a`. -/
theorem integral_escortLog_ge {σ : ℝ → ℝ} (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ v in a..b, escortLog σ v ≥ (b - a) * escortLog σ a := by
  have hmono := escortLog_mono hσ_pos hσ_mono
  have hint := intervalIntegrable_escortLog hσ_pos hσ_mono ha hb
  rcases le_total a b with hab | hba
  · have hle : ∫ v in a..b, escortLog σ a ≤ ∫ v in a..b, escortLog σ v := by
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun v hv ↦ ?_
      exact hmono ha ⟨lt_of_lt_of_le ha.1 hv.1, le_trans hv.2 hb.2⟩ hv.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle
  · have hle : ∫ v in b..a, escortLog σ v ≤ ∫ v in b..a, escortLog σ a := by
      refine intervalIntegral.integral_mono_on hba hint.symm intervalIntegrable_const fun v hv ↦ ?_
      exact hmono ⟨lt_of_lt_of_le hb.1 hv.1, le_trans hv.2 ha.2⟩ ha hv.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    rw [intervalIntegral.integral_symm b a]
    linarith

/-- Bilateral lower bound for the integral of `(σ u)⁻¹`: holds for both `a ≤ b` and `b < a`. -/
theorem integral_inv_escort_ge {σ : ℝ → ℝ} (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ u in a..b, (σ u)⁻¹ ≥ (b - a) / σ b := by
  have hanti := antitoneOn_inv_escort hσ_pos hσ_mono
  have hint := intervalIntegrable_inv_escort hσ_pos hσ_mono ha hb
  rcases le_total a b with hab | hba
  · have hle : ∫ u in a..b, (σ b)⁻¹ ≤ ∫ u in a..b, (σ u)⁻¹ := by
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun u hu ↦ ?_
      exact hanti ⟨lt_of_lt_of_le ha.1 hu.1, le_trans hu.2 hb.2⟩ hb hu.2
    rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hle
    exact hle
  · have hle : ∫ u in b..a, (σ u)⁻¹ ≤ ∫ u in b..a, (σ b)⁻¹ := by
      refine intervalIntegral.integral_mono_on hba hint.symm intervalIntegrable_const fun u hu ↦ ?_
      exact hanti hb ⟨lt_of_lt_of_le hb.1 hu.1, le_trans hu.2 ha.2⟩ hu.1
    rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hle
    rw [intervalIntegral.integral_symm b a]
    have hneg : -((a - b) / σ b) = (b - a) / σ b := by ring
    linarith

/-- Bilateral upper bound for the integral of `(σ u)⁻¹`: holds for both `a ≤ b` and `b < a`. -/
theorem integral_inv_escort_le {σ : ℝ → ℝ} (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ u in a..b, (σ u)⁻¹ ≤ (b - a) / σ a := by
  have hge := integral_inv_escort_ge hσ_pos hσ_mono hb ha
  rw [intervalIntegral.integral_symm b a]
  have hneg : -((a - b) / σ a) = (b - a) / σ a := by ring
  linarith

/-- Nonnegativity of the escort divergence for vectors with coordinates in `(0, 1]`. -/
theorem escortDiv_nonneg [Fintype ι] {σ : ℝ → ℝ}
    (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ escortDiv σ p q := by
  rw [escortDiv_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hint := intervalIntegrable_escortLog hσ_pos hσ_mono (hq i) (hp i)
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  linarith [integral_escortLog_ge hσ_pos hσ_mono (hq i) (hp i)]

/-- For interior probability distributions, the escort divergence with `σ = id` equals the
discrete Kullback–Leibler divergence. -/
theorem escortDiv_id_eq_discreteKLDiv [Fintype ι] {p q : ι → ℝ}
    (hp : IsInteriorProbDist p) (hq : IsInteriorProbDist q) :
    escortDiv id p q = discreteKLDiv p q := by
  rw [escortDiv_def, discreteKLDiv_eq_sum]
  have hterm : ∀ i : ι,
      ∫ v in q i..p i, (escortLog id v - escortLog id (q i)) =
        p i * Real.log (p i / q i) - (p i - q i) := by
    intro i
    have hcongr : ∫ v in q i..p i, (escortLog id v - escortLog id (q i)) =
        ∫ v in q i..p i, (Real.log v - Real.log (q i)) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      have hv_pos : 0 < v := by
        rw [Set.mem_uIcc] at hv
        rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact lt_of_lt_of_le (hq.pos i) h1
        · exact lt_of_lt_of_le (hp.pos i) h1
      rw [escortLog_id hv_pos, escortLog_id (hq.pos i)]
    have hlog_int : IntervalIntegrable Real.log volume (q i) (p i) := by
      refine ContinuousOn.intervalIntegrable fun v hv ↦ ?_
      have hv_ne : v ≠ 0 := by
        rw [Set.mem_uIcc] at hv
        rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (lt_of_lt_of_le (hq.pos i) h1).ne'
        · exact (lt_of_lt_of_le (hp.pos i) h1).ne'
      exact (Real.continuousAt_log hv_ne).continuousWithinAt
    rw [hcongr, intervalIntegral.integral_sub hlog_int intervalIntegrable_const,
      integral_log, intervalIntegral.integral_const, smul_eq_mul,
      Real.log_div (hp.ne_zero i) (hq.ne_zero i)]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one]
  ring

end EscortLogAndDiv

section SingleStepBounds

variable {ι : Type*}

private lemma sub_mul_inv_sub_nonneg {σ : ℝ → ℝ}
    (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ (a - b) * ((σ b)⁻¹ - (σ a)⁻¹) := by
  have hanti := antitoneOn_inv_escort hσ_pos hσ_mono
  rcases le_total b a with hba | hab
  · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (hanti hb ha hba))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) (sub_nonpos.mpr (hanti ha hb hab))

/-- The sign-adapted escort correction term is nonnegative for monotone positive escort
functions. -/
theorem escortCorrection_nonneg [Fintype ι] {σ : ℝ → ℝ}
    (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) (xHat : ι → ℝ) {x x' : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) (hx' : ∀ i, x' i ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ escortCorrection σ xHat x x' := by
  rw [escortCorrection_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [mul_assoc]
  exact mul_nonneg (le_max_right _ _) (sub_mul_inv_sub_nonneg hσ_pos hσ_mono (hx i) (hx' i))

/-- The fixed-index-2 literal escort correction term is nonnegative for monotone positive escort
functions. -/
theorem escortCorrectionLiteral_nonneg {σ : ℝ → ℝ}
    (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) (xHat : Fin 2 → ℝ) {x x' : Fin 2 → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) (hx' : ∀ i, x' i ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ escortCorrectionLiteral σ xHat x x' := by
  rw [escortCorrectionLiteral_def, mul_assoc]
  exact mul_nonneg (abs_nonneg _) (sub_mul_inv_sub_nonneg hσ_pos hσ_mono (hx 1) (hx' 1))

/-- On two-strategy probability distributions with `xHat 0 ≥ x 0`, the sign-adapted correction term
coincides with the literal fixed-index-2 formula. -/
theorem escortCorrection_eq_literal_of_ge (σ : ℝ → ℝ) {xHat x : Fin 2 → ℝ} (x' : Fin 2 → ℝ)
    (hxHat : IsProbDist xHat) (hx : IsProbDist x) (hge : xHat 0 ≥ x 0) :
    escortCorrection σ xHat x x' = escortCorrectionLiteral σ xHat x x' := by
  have hsumHat : xHat 0 + xHat 1 = 1 := by
    simpa [Fin.sum_univ_two] using hxHat.sum_eq_one
  have hsumX : x 0 + x 1 = 1 := by
    simpa [Fin.sum_univ_two] using hx.sum_eq_one
  have h0 : max (x 0 - xHat 0) 0 = 0 := max_eq_right (by linarith)
  have h1 : max (x 1 - xHat 1) 0 = |xHat 0 - x 0| := by
    have hdiff : x 1 - xHat 1 = xHat 0 - x 0 := by linarith
    rw [hdiff, max_eq_left (by linarith), abs_of_nonneg (by linarith)]
  rw [escortCorrection_def, escortCorrectionLiteral_def, Fin.sum_univ_two, h0, h1]
  ring

/-- Exact decomposition of the single-step escort divergence change into boundary escort-logarithm
terms and a remaining integral between `T x` and `x`. -/
theorem escortDivDiff_eq_sum_integral [Fintype ι] {σ : ℝ → ℝ}
    (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) (T : (ι → ℝ) → (ι → ℝ)) {xHat x : ι → ℝ}
    (hxHat : ∀ i, xHat i ∈ Set.Ioc (0 : ℝ) 1) (hx : ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1)
    (hTx : ∀ i, T x i ∈ Set.Ioc (0 : ℝ) 1) :
    escortDivDiff σ T xHat x =
      ∑ i : ι, (-(xHat i - T x i) * escortLog σ (T x i) +
        (xHat i - x i) * escortLog σ (x i) +
        ∫ v in T x i..x i, escortLog σ v) := by
  rw [escortDivDiff_def, escortDiv_def, escortDiv_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := intervalIntegrable_escortLog hσ_pos hσ_mono (hTx i) (hxHat i)
  have h2 := intervalIntegrable_escortLog hσ_pos hσ_mono (hx i) (hxHat i)
  have h3 := intervalIntegrable_escortLog hσ_pos hσ_mono (hTx i) (hx i)
  rw [intervalIntegral.integral_sub h1 intervalIntegrable_const,
    intervalIntegral.integral_sub h2 intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]
  have hadd := intervalIntegral.integral_add_adjacent_intervals h3 h2
  linarith

/-- Lower bound on the single-step escort divergence change in terms of integrals of `(σ u)⁻¹`. -/
theorem escortDivDiff_ge_sum_mul_integral [Fintype ι] {σ : ℝ → ℝ}
    (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) (T : (ι → ℝ) → (ι → ℝ)) {xHat x : ι → ℝ}
    (hxHat : ∀ i, xHat i ∈ Set.Ioc (0 : ℝ) 1) (hx : ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1)
    (hTx : ∀ i, T x i ∈ Set.Ioc (0 : ℝ) 1) :
    escortDivDiff σ T xHat x ≥
      ∑ i : ι, (xHat i - x i) * ∫ u in T x i..x i, (σ u)⁻¹ := by
  rw [escortDivDiff_eq_sum_integral hσ_pos hσ_mono T hxHat hx hTx]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlog := integral_escortLog_ge hσ_pos hσ_mono (hTx i) (hx i)
  have hsub := escortLog_sub_eq_integral hσ_pos hσ_mono (hTx i) (hx i)
  rw [← hsub]
  linarith

/-- Unconditional single-step escort divergence lower bound for the discrete-time escort-incentive
map on an arbitrary finite strategy set, using the sign-adapted correction term
`escortCorrection`. -/
theorem escortDivDiff_escortIncentive_ge [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)} {σ : ℝ → ℝ}
    (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) {xHat x : ι → ℝ}
    (hxHat : IsInteriorProbDist xHat) (hx : IsInteriorProbDist x)
    (hx' : IsInteriorProbDist (escortIncentiveMap φ σ x)) :
    escortDivDiff σ (escortIncentiveMap φ σ) xHat x ≥
      -∑ i : ι, xHat i * (φ x i / σ (x i)) +
        ∑ i : ι, x i * (φ x i / σ (x i)) -
        escortCorrection σ xHat x (escortIncentiveMap φ σ x) := by
  set x' := escortIncentiveMap φ σ x
  have hstep1 := escortDivDiff_ge_sum_mul_integral hσ_pos hσ_mono (escortIncentiveMap φ σ)
    hxHat.mem_Ioc hx.mem_Ioc hx'.mem_Ioc
  have hpoint : ∀ i : ι,
      (xHat i - x i) * ∫ u in x' i..x i, (σ u)⁻¹ ≥
        (xHat i - x i) * ((x i - x' i) / σ (x i)) -
          max (x i - xHat i) 0 * (x i - x' i) * ((σ (x' i))⁻¹ - (σ (x i))⁻¹) := by
    intro i
    rcases le_or_gt (x i) (xHat i) with hle | hlt
    · have hge := integral_inv_escort_ge hσ_pos hσ_mono (hx'.mem_Ioc i) (hx.mem_Ioc i)
      have hmul := mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr hle)
      have hmax : max (x i - xHat i) 0 = 0 := max_eq_right (sub_nonpos.mpr hle)
      rw [hmax]
      linarith
    · have hle_int := integral_inv_escort_le hσ_pos hσ_mono (hx'.mem_Ioc i) (hx.mem_Ioc i)
      have hmul := mul_le_mul_of_nonpos_left hle_int (sub_nonpos.mpr hlt.le)
      have hmax : max (x i - xHat i) 0 = x i - xHat i := max_eq_left (sub_nonneg.mpr hlt.le)
      rw [hmax]
      have hid : (xHat i - x i) * ((x i - x' i) / σ (x' i)) =
          (xHat i - x i) * ((x i - x' i) / σ (x i)) -
            (x i - xHat i) * (x i - x' i) * ((σ (x' i))⁻¹ - (σ (x i))⁻¹) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      linarith
  have hstep2 : ∑ i : ι, (xHat i - x i) * ∫ u in x' i..x i, (σ u)⁻¹ ≥
      ∑ i : ι, (xHat i - x i) * ((x i - x' i) / σ (x i)) - escortCorrection σ xHat x x' := by
    rw [escortCorrection_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hpoint i
  have hsum_eq : ∑ i : ι, (xHat i - x i) * ((x i - x' i) / σ (x i)) =
      -∑ i : ι, xHat i * (φ x i / σ (x i)) + ∑ i : ι, x i * (φ x i / σ (x i)) := by
    set C : ℝ := (∑ j : ι, φ x j) / (∑ j : ι, σ (x j))
    have hterm : ∀ i : ι,
        (xHat i - x i) * ((x i - x' i) / σ (x i)) =
          (xHat i - x i) * C - (xHat i * (φ x i / σ (x i)) - x i * (φ x i / σ (x i))) := by
      intro i
      have hσi : σ (x i) ≠ 0 := (hσ_pos (x i) (hx.mem_Ioc i)).ne'
      have hx'i : x i - x' i =
          (σ (x i) / ∑ j : ι, σ (x j)) * (∑ j : ι, φ x j) - φ x i := by
        change x i - escortIncentiveMap φ σ x i = _
        rw [escortIncentiveMap_apply, escortDist_apply]
        ring
      have hdiv : (x i - x' i) / σ (x i) = C - φ x i / σ (x i) := by
        rw [hx'i, sub_div]
        congr 1
        dsimp only [C]
        field_simp [hσi]
      rw [hdiv]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, hxHat.sum_eq_one, hx.sum_eq_one]
    ring
  linarith

/-- Single-step escort divergence lower bound for two-strategy games using the literal
fixed-index-2 correction term `escortCorrectionLiteral` under the ordering assumption
`xHat 0 ≥ x 0`. -/
theorem escortDivDiff_escortIncentive_ge_literal {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {σ : ℝ → ℝ}
    (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) {xHat x : Fin 2 → ℝ}
    (hxHat : IsInteriorProbDist xHat) (hx : IsInteriorProbDist x)
    (hx' : IsInteriorProbDist (escortIncentiveMap φ σ x)) (hge : xHat 0 ≥ x 0) :
    escortDivDiff σ (escortIncentiveMap φ σ) xHat x ≥
      -∑ i : Fin 2, xHat i * (φ x i / σ (x i)) +
        ∑ i : Fin 2, x i * (φ x i / σ (x i)) -
        escortCorrectionLiteral σ xHat x (escortIncentiveMap φ σ x) := by
  have hmain := escortDivDiff_escortIncentive_ge hσ_pos hσ_mono hxHat hx hx'
  rw [escortCorrection_eq_literal_of_ge σ _ hxHat.isProbDist hx.isProbDist hge] at hmain
  exact hmain

/-- Negative single-step escort divergence change implies the corrected EISS inequality. -/
theorem eiss_with_correction_of_escortDivDiff_neg [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)}
    {σ : ℝ → ℝ} (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) {xHat x : ι → ℝ}
    (hxHat : IsInteriorProbDist xHat) (hx : IsInteriorProbDist x)
    (hx' : IsInteriorProbDist (escortIncentiveMap φ σ x))
    (hneg : escortDivDiff σ (escortIncentiveMap φ σ) xHat x < 0) :
    ∑ i : ι, xHat i * (φ x i / σ (x i)) >
      ∑ i : ι, x i * (φ x i / σ (x i)) -
        escortCorrection σ xHat x (escortIncentiveMap φ σ x) := by
  have hge := escortDivDiff_escortIncentive_ge hσ_pos hσ_mono hxHat hx hx'
  linarith

/-- Any state satisfying the strict EISS inequality automatically satisfies the corrected EISS
inequality, since `escortCorrection` is nonnegative. -/
theorem eiss_implies_corrected_eiss [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)} {σ : ℝ → ℝ}
    (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) {xHat x : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1)
    (hx' : ∀ i, escortIncentiveMap φ σ x i ∈ Set.Ioc (0 : ℝ) 1)
    (heiss : ∑ i : ι, xHat i * (φ x i / σ (x i)) > ∑ i : ι, x i * (φ x i / σ (x i))) :
    ∑ i : ι, xHat i * (φ x i / σ (x i)) >
      ∑ i : ι, x i * (φ x i / σ (x i)) -
        escortCorrection σ xHat x (escortIncentiveMap φ σ x) := by
  have hcorr := escortCorrection_nonneg hσ_pos hσ_mono xHat hx hx'
  linarith

end SingleStepBounds

section MultiStepBounds

variable {ι : Type*}

/-- Telescoping identity for the `m`-step discrete change in escort divergence. -/
theorem escortDivDiffM_eq_sum [Fintype ι] (σ : ℝ → ℝ) (T : (ι → ℝ) → (ι → ℝ)) (m : ℕ)
    (xHat x : ι → ℝ) :
    escortDivDiffM σ T m xHat x =
      ∑ j ∈ Finset.range m, escortDivDiff σ T xHat (T^[j] x) := by
  rw [escortDivDiffM_def]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, escortDivDiff_def, Function.iterate_succ_apply']
    ring

/-- Unconditional `m`-step escort divergence lower bound for the discrete-time escort-incentive
map on an arbitrary finite strategy set, using the sign-adapted correction term
`escortCorrection`. -/
theorem escortDivDiffM_escortIncentive_ge [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)} {σ : ℝ → ℝ}
    (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) (m : ℕ) {xHat x : ι → ℝ}
    (hxHat : IsInteriorProbDist xHat)
    (horbit : ∀ j ≤ m, IsInteriorProbDist ((escortIncentiveMap φ σ)^[j] x)) :
    let T := escortIncentiveMap φ σ
    escortDivDiffM σ T m xHat x ≥
      -∑ j ∈ Finset.range m, ∑ i : ι, xHat i * (φ (T^[j] x) i / σ (T^[j] x i)) +
        ∑ j ∈ Finset.range m, ∑ i : ι, T^[j] x i * (φ (T^[j] x) i / σ (T^[j] x i)) -
        ∑ j ∈ Finset.range m, escortCorrection σ xHat (T^[j] x) (T^[j + 1] x) := by
  intro T
  rw [escortDivDiffM_eq_sum]
  have hterm : ∀ j ∈ Finset.range m,
      escortDivDiff σ T xHat (T^[j] x) ≥
        -∑ i : ι, xHat i * (φ (T^[j] x) i / σ (T^[j] x i)) +
          ∑ i : ι, T^[j] x i * (φ (T^[j] x) i / σ (T^[j] x i)) -
          escortCorrection σ xHat (T^[j] x) (T^[j + 1] x) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hxj : IsInteriorProbDist (T^[j] x) := horbit j hj_lt.le
    have hxj1 : IsInteriorProbDist (T (T^[j] x)) := by
      simpa [Function.iterate_succ_apply'] using horbit (j + 1) hj_lt
    have hge := escortDivDiff_escortIncentive_ge hσ_pos hσ_mono hxHat hxj hxj1
    simpa [T, Function.iterate_succ_apply'] using hge
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  exact hsum

/-- Negative `m`-step escort divergence change implies the corrected multi-step escort ISO
inequality, with a nonnegative cumulative correction term. -/
theorem iso_escort_with_correction_of_escortDivDiffM_neg [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)}
    {σ : ℝ → ℝ} (hσ_pos : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 < σ u)
    (hσ_mono : MonotoneOn σ (Set.Ioc (0 : ℝ) 1)) (m : ℕ) {xHat x : ι → ℝ}
    (hxHat : IsInteriorProbDist xHat)
    (horbit : ∀ j ≤ m, IsInteriorProbDist ((escortIncentiveMap φ σ)^[j] x))
    (hneg : escortDivDiffM σ (escortIncentiveMap φ σ) m xHat x < 0) :
    let T := escortIncentiveMap φ σ
    (∑ j ∈ Finset.range m, ∑ i : ι, xHat i * (φ (T^[j] x) i / σ (T^[j] x i)) >
      ∑ j ∈ Finset.range m, ∑ i : ι, T^[j] x i * (φ (T^[j] x) i / σ (T^[j] x i)) -
        ∑ j ∈ Finset.range m, escortCorrection σ xHat (T^[j] x) (T^[j + 1] x)) ∧
      0 ≤ ∑ j ∈ Finset.range m, escortCorrection σ xHat (T^[j] x) (T^[j + 1] x) := by
  intro T
  have hge := escortDivDiffM_escortIncentive_ge hσ_pos hσ_mono m hxHat horbit
  refine ⟨by linarith, Finset.sum_nonneg fun j hj ↦ ?_⟩
  have hj_lt : j < m := Finset.mem_range.mp hj
  exact escortCorrection_nonneg hσ_pos hσ_mono xHat (horbit j hj_lt.le).mem_Ioc
    (horbit (j + 1) hj_lt).mem_Ioc

end MultiStepBounds

section CubeCounterexample

variable {ι : Type*}

private lemma zero_notMem_uIcc_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 : ℝ) ∉ Set.uIcc a b := by
  rw [Set.mem_uIcc]
  rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith

/-- Closed-form escort logarithm for the cubic escort function `σ(u) = u ^ 3`. -/
theorem escortLog_cube {x : ℝ} (hx : 0 < x) :
    escortLog (fun u ↦ u ^ 3) x = (1 - x⁻¹ ^ 2) / 2 := by
  rw [escortLog_def]
  have hcongr : ∫ u in (1 : ℝ)..x, (u ^ 3)⁻¹ = ∫ u in (1 : ℝ)..x, u ^ (-3 : ℤ) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [zpow_neg, zpow_ofNat]
  rw [hcongr, integral_zpow (Or.inr ⟨by norm_num, zero_notMem_uIcc_of_pos (by norm_num) hx⟩)]
  norm_num [zpow_neg, zpow_ofNat]
  ring

/-- Closed-form escort divergence for the cubic escort function `σ(u) = u ^ 3`. -/
theorem escortDiv_cube [Fintype ι] {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    escortDiv (fun u ↦ u ^ 3) p q =
      (1 / 2 : ℝ) * ∑ i : ι, (p i - q i) ^ 2 / (p i * (q i) ^ 2) := by
  rw [escortDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : p i ≠ 0 := (hp i).ne'
  have hqi : q i ≠ 0 := (hq i).ne'
  have hcongr :
      ∫ v in q i..p i, (escortLog (fun u ↦ u ^ 3) v - escortLog (fun u ↦ u ^ 3) (q i)) =
        ∫ v in q i..p i, ((q i)⁻¹ ^ 2 / 2 - v ^ (-2 : ℤ) / 2) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    have hv_pos : 0 < v := by
      rw [Set.mem_uIcc] at hv
      rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact lt_of_lt_of_le (hq i) h1
      · exact lt_of_lt_of_le (hp i) h1
    rw [escortLog_cube hv_pos, escortLog_cube (hq i), zpow_neg, zpow_ofNat]
    ring
  have hpow_int : IntervalIntegrable (fun v : ℝ ↦ v ^ (-2 : ℤ) / 2) volume (q i) (p i) := by
    refine (ContinuousOn.intervalIntegrable fun v hv ↦ ?_).div_const 2
    have hv_ne : v ≠ 0 := by
      rw [Set.mem_uIcc] at hv
      rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (lt_of_lt_of_le (hq i) h1).ne'
      · exact (lt_of_lt_of_le (hp i) h1).ne'
    exact (continuousAt_zpow₀ v (-2) (Or.inl hv_ne)).continuousWithinAt
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hpow_int,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div,
    integral_zpow (Or.inr ⟨by norm_num, zero_notMem_uIcc_of_pos (hq i) (hp i)⟩)]
  have h1 : (p i) ^ (-2 + 1 : ℤ) = (p i)⁻¹ := by norm_num
  have h2 : (q i) ^ (-2 + 1 : ℤ) = (q i)⁻¹ := by norm_num
  rw [h1, h2]
  field_simp [hpi, hqi]
  ring

private lemma rpow_three_eq_pow_three (u : ℝ) : u ^ (3 : ℝ) = u ^ 3 := by
  exact_mod_cast Real.rpow_natCast u 3

private lemma cubeGame_map_binaryPrior (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let A := payoffMatrix2x2 0 1 9 0
    let σ : ℝ → ℝ := fun u ↦ u ^ 3
    let φ := qReplicatorIncentive 3 (payoffFitness A)
    escortIncentiveMap φ σ (binaryPrior p) =
      binaryPrior (p + p ^ 3 * (1 - p) ^ 3 * (1 - 10 * p) / (p ^ 3 + (1 - p) ^ 3)) := by
  intro A σ φ
  have hD : 0 < p ^ 3 + (1 - p) ^ 3 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hDne : p ^ 3 + (1 - p) ^ 3 ≠ 0 := hD.ne'
  ext i
  fin_cases i
  · change escortIncentiveMap φ σ (binaryPrior p) 0 =
      binaryPrior (p + p ^ 3 * (1 - p) ^ 3 * (1 - 10 * p) / (p ^ 3 + (1 - p) ^ 3)) 0
    rw [escortIncentiveMap_apply, escortDist_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [φ, σ, A, qReplicatorIncentive_apply, payoffFitness_apply, Fin.sum_univ_two,
      payoffMatrix2x2_zero_zero, payoffMatrix2x2_zero_one, payoffMatrix2x2_one_zero,
      payoffMatrix2x2_one_one, binaryPrior_zero, binaryPrior_one, rpow_three_eq_pow_three]
    field_simp [hDne]
    ring
  · change escortIncentiveMap φ σ (binaryPrior p) 1 =
      binaryPrior (p + p ^ 3 * (1 - p) ^ 3 * (1 - 10 * p) / (p ^ 3 + (1 - p) ^ 3)) 1
    rw [escortIncentiveMap_apply, escortDist_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [φ, σ, A, qReplicatorIncentive_apply, payoffFitness_apply, Fin.sum_univ_two,
      payoffMatrix2x2_zero_zero, payoffMatrix2x2_zero_one, payoffMatrix2x2_one_zero,
      payoffMatrix2x2_one_one, binaryPrior_zero, binaryPrior_one, rpow_three_eq_pow_three]
    field_simp [hDne]
    ring

private lemma cubeGame_step_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let p' := p + p ^ 3 * (1 - p) ^ 3 * (1 - 10 * p) / (p ^ 3 + (1 - p) ^ 3)
    0 < p' ∧ p' < 1 := by
  intro p'
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hD_ge : (1 : ℝ) / 4 ≤ p ^ 3 + (1 - p) ^ 3 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hD : 0 < p ^ 3 + (1 - p) ^ 3 := by linarith
  have hprod_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hcube_le : p ^ 3 * (1 - p) ^ 3 ≤ 1 / 64 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hp0.le hq0.le) hprod_le 3
    nlinarith [show (p * (1 - p)) ^ 3 = p ^ 3 * (1 - p) ^ 3 by ring]
  constructor
  · have hnum : 0 < p * (p ^ 3 + (1 - p) ^ 3) + p ^ 3 * (1 - p) ^ 3 * (1 - 10 * p) := by
      have hsub : p * (p ^ 3 + (1 - p) ^ 3) + p ^ 3 * (1 - p) ^ 3 * (1 - 10 * p) =
          p * ((p ^ 3 + (1 - p) ^ 3) - 10 * (p ^ 3 * (1 - p) ^ 3)) +
            p ^ 3 * (1 - p) ^ 3 := by ring
      have hpos1 : 0 < (p ^ 3 + (1 - p) ^ 3) - 10 * (p ^ 3 * (1 - p) ^ 3) := by linarith
      have hpos2 : 0 < p ^ 3 * (1 - p) ^ 3 := by positivity
      nlinarith
    have heq : p' =
        (p * (p ^ 3 + (1 - p) ^ 3) + p ^ 3 * (1 - p) ^ 3 * (1 - 10 * p)) /
          (p ^ 3 + (1 - p) ^ 3) := by
      dsimp only [p']; field_simp [hD.ne']
    rw [heq]; exact div_pos hnum hD
  · have hnum : 0 < (1 - p) * (p ^ 3 + (1 - p) ^ 3) - p ^ 3 * (1 - p) ^ 3 * (1 - 10 * p) := by
      have hsub : (1 - p) * (p ^ 3 + (1 - p) ^ 3) - p ^ 3 * (1 - p) ^ 3 * (1 - 10 * p) =
          (1 - p) * (p ^ 3 * (1 - (1 - p) ^ 2) + (1 - p) ^ 3) +
            10 * p ^ 4 * (1 - p) ^ 3 := by ring
      have hsq : (1 - p) ^ 2 < 1 := by nlinarith
      have hpos1 : 0 < p ^ 3 * (1 - (1 - p) ^ 2) + (1 - p) ^ 3 := by nlinarith [pow_pos hp0 3]
      have hpos2 : 0 ≤ 10 * p ^ 4 * (1 - p) ^ 3 := by positivity
      nlinarith
    have heq : 1 - p' =
        ((1 - p) * (p ^ 3 + (1 - p) ^ 3) - p ^ 3 * (1 - p) ^ 3 * (1 - 10 * p)) /
          (p ^ 3 + (1 - p) ^ 3) := by
      dsimp only [p']; field_simp [hD.ne']; ring
    have hpos : 0 < 1 - p' := by rw [heq]; exact div_pos hnum hD
    linarith

private lemma cubeGame_preserves_interior :
    let A := payoffMatrix2x2 0 1 9 0
    let σ : ℝ → ℝ := fun u ↦ u ^ 3
    let φ := qReplicatorIncentive 3 (payoffFitness A)
    ∀ y : Fin 2 → ℝ, IsInteriorProbDist y → IsInteriorProbDist (escortIncentiveMap φ σ y) := by
  intro A σ φ y hy
  have hy_eq : y = binaryPrior (y 0) := eq_binaryPrior_of_sum_eq_one hy.sum_eq_one
  have hy0 : 0 < y 0 ∧ y 0 < 1 := by
    rw [hy_eq, isInteriorProbDist_binaryPrior_iff] at hy
    exact hy
  rw [hy_eq, cubeGame_map_binaryPrior (y 0) hy0.1 hy0.2, isInteriorProbDist_binaryPrior_iff]
  exact cubeGame_step_mem_Ioo hy0.1 hy0.2

private lemma cubeGame_eiss_sum (pHat p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let A := payoffMatrix2x2 0 1 9 0
    let σ : ℝ → ℝ := fun u ↦ u ^ 3
    let φ := qReplicatorIncentive 3 (payoffFitness A)
    (-∑ i : Fin 2, binaryPrior pHat i * (φ (binaryPrior p) i / σ (binaryPrior p i))) +
      ∑ i : Fin 2, binaryPrior p i * (φ (binaryPrior p) i / σ (binaryPrior p i)) =
      (p - pHat) * (1 - 10 * p) := by
  intro A σ φ
  have hp3 : p ^ 3 ≠ 0 := pow_ne_zero 3 hp0.ne'
  have hq3 : (1 - p) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_pos.mpr hp1).ne'
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [φ, σ, A, qReplicatorIncentive_apply, payoffFitness_apply, Fin.sum_univ_two,
    payoffMatrix2x2_zero_zero, payoffMatrix2x2_zero_one, payoffMatrix2x2_one_zero,
    payoffMatrix2x2_one_one, binaryPrior_zero, binaryPrior_one, rpow_three_eq_pow_three]
  field_simp [hp3, hq3]
  ring

/-- Single-step counterexample showing that the literal fixed-index-2 correction term
`escortCorrectionLiteral` fails to lower-bound `escortDivDiff` on a forward-invariant `q = 3`
replicator game when `xHat 0 < x 0`. -/
theorem counterexample_escortDivDiff_literal_single_step :
    let A := payoffMatrix2x2 0 1 9 0
    let σ : ℝ → ℝ := fun u ↦ u ^ 3
    let φ := qReplicatorIncentive 3 (payoffFitness A)
    let T := escortIncentiveMap φ σ
    let xHat := binaryPrior (1 / 10)
    let x := binaryPrior (1 / 5)
    IsInteriorProbDist xHat ∧
      T xHat = xHat ∧
      (∀ y : Fin 2 → ℝ, IsInteriorProbDist y → IsInteriorProbDist (T y)) ∧
      escortDivDiff σ T xHat x <
        -∑ i : Fin 2, xHat i * (φ x i / σ (x i)) +
          ∑ i : Fin 2, x i * (φ x i / σ (x i)) -
          escortCorrectionLiteral σ xHat x (T x) := by
  intro A σ φ T xHat x
  have hxHat : IsInteriorProbDist xHat :=
    isInteriorProbDist_binaryPrior_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfix : T xHat = xHat := by
    dsimp only [T, xHat]
    rw [cubeGame_map_binaryPrior (1 / 10) (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hinv := cubeGame_preserves_interior
  refine ⟨hxHat, hfix, hinv, ?_⟩
  have hTx : T x = binaryPrior (1561 / 8125) := by
    dsimp only [T, x]
    rw [cubeGame_map_binaryPrior (1 / 5) (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hx_int : IsInteriorProbDist x :=
    isInteriorProbDist_binaryPrior_iff.mpr ⟨by norm_num, by norm_num⟩
  have hTx_int : IsInteriorProbDist (T x) := hinv x hx_int
  have heiss := cubeGame_eiss_sum (1 / 10) (1 / 5) (by norm_num) (by norm_num)
  rw [escortDivDiff_def, escortDiv_cube hxHat.pos hTx_int.pos, escortDiv_cube hxHat.pos hx_int.pos,
    escortCorrectionLiteral_def, hTx]
  dsimp only [xHat, x] at heiss ⊢
  rw [heiss, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only [σ]
  simp only [binaryPrior_zero, binaryPrior_one]
  norm_num

/-- Two-step counterexample showing that the multi-step escort divergence lower bound fails when
the literal fixed-index-2 correction term `escortCorrectionLiteral` is summed over an orbit with
`xHat 0 < x 0`. -/
theorem counterexample_escortDivDiffM_literal_two_step :
    let A := payoffMatrix2x2 0 1 9 0
    let σ : ℝ → ℝ := fun u ↦ u ^ 3
    let φ := qReplicatorIncentive 3 (payoffFitness A)
    let T := escortIncentiveMap φ σ
    let xHat := binaryPrior (1 / 10)
    let x := binaryPrior (1 / 5)
    IsInteriorProbDist xHat ∧
      T xHat = xHat ∧
      (∀ y : Fin 2 → ℝ, IsInteriorProbDist y → IsInteriorProbDist (T y)) ∧
      escortDivDiffM σ T 2 xHat x <
        -∑ j ∈ Finset.range 2, ∑ i : Fin 2, xHat i * (φ (T^[j] x) i / σ (T^[j] x i)) +
          ∑ j ∈ Finset.range 2, ∑ i : Fin 2, T^[j] x i * (φ (T^[j] x) i / σ (T^[j] x i)) -
          ∑ j ∈ Finset.range 2, escortCorrectionLiteral σ xHat (T^[j] x) (T^[j + 1] x) := by
  intro A σ φ T xHat x
  have hxHat : IsInteriorProbDist xHat :=
    isInteriorProbDist_binaryPrior_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfix : T xHat = xHat := by
    dsimp only [T, xHat]
    rw [cubeGame_map_binaryPrior (1 / 10) (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hinv := cubeGame_preserves_interior
  refine ⟨hxHat, hfix, hinv, ?_⟩
  set p1 : ℝ := 1561 / 8125
  set p2 : ℝ := p1 + p1 ^ 3 * (1 - p1) ^ 3 * (1 - 10 * p1) / (p1 ^ 3 + (1 - p1) ^ 3)
  have hp1_mem : 0 < p1 ∧ p1 < 1 := ⟨by norm_num [p1], by norm_num [p1]⟩
  have hTx : T x = binaryPrior p1 := by
    dsimp only [T, x, p1]
    rw [cubeGame_map_binaryPrior (1 / 5) (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hT2x : T (T x) = binaryPrior p2 := by
    rw [hTx]; exact cubeGame_map_binaryPrior p1 hp1_mem.1 hp1_mem.2
  have hx_int : IsInteriorProbDist x :=
    isInteriorProbDist_binaryPrior_iff.mpr ⟨by norm_num, by norm_num⟩
  have hT2x_int : IsInteriorProbDist (T (T x)) := hinv (T x) (hinv x hx_int)
  rw [escortDivDiffM_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Function.iterate_zero, Function.iterate_succ_apply', id_eq]
  rw [escortDiv_cube hxHat.pos hT2x_int.pos, escortDiv_cube hxHat.pos hx_int.pos]
  have heiss0 := cubeGame_eiss_sum (1 / 10) (1 / 5) (by norm_num) (by norm_num)
  have heiss1 := cubeGame_eiss_sum (1 / 10) p1 hp1_mem.1 hp1_mem.2
  rw [hT2x, hTx]
  dsimp only [xHat, x]
  set s0 := ∑ i : Fin 2,
    binaryPrior (1 / 10) i * (φ (binaryPrior (1 / 5)) i / σ (binaryPrior (1 / 5) i))
  set s1 := ∑ i : Fin 2, binaryPrior (1 / 10) i * (φ (binaryPrior p1) i / σ (binaryPrior p1 i))
  set t0 := ∑ i : Fin 2,
    binaryPrior (1 / 5) i * (φ (binaryPrior (1 / 5)) i / σ (binaryPrior (1 / 5) i))
  set t1 := ∑ i : Fin 2, binaryPrior p1 i * (φ (binaryPrior p1) i / σ (binaryPrior p1 i))
  have hre : -(s0 + s1) + (t0 + t1) = (-s0 + t0) + (-s1 + t1) := by ring
  rw [hre, heiss0, heiss1, escortCorrectionLiteral_def, escortCorrectionLiteral_def,
    Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only [σ, p2, p1]
  simp only [binaryPrior_zero, binaryPrior_one]
  norm_num

end CubeCounterexample

end Papers.arxiv_2210_00520

end
