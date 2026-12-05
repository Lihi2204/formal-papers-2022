module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v1),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.Case2Limit

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Case 2 Source-Errata Counterexamples (Pointwise, Almost-Everywhere, and Distributional)

This module formalizes compiling counterexamples on genuine Case 2 Subcase 3 parameters
`a = 0 < c = 1/2 < b = 1 < d = 10`, `u_a = 1 > 0`, `u_b = 1 > 0`, `ρ_c = 1`, `ρ_d = 1`
(`case2_errata_data_valid`) for the three switching-time discrepancies in Case 2 of Abhishek Das's
paper `arXiv:2209.07142v1`:

1. `γ_a` (`case2PaperGammaA`, writing `(d - a)^2` instead of `(b - a)^2` in `t_{a,2}`): both
   pointwise at `(x, t) = (5, 5)` (`case2_erratum_gammaA_counterexample`) and globally in Lebesgue
   measure (`∀ᵐ x`) at `t = 5` (`case2_erratum_gammaA_ae_counterexample`), `viscousVelocity` does
   not converge to the Case 2 velocity profile `case2PaperVelocity` defined with `case2PaperGammaA`.
2. `γ_c` (`case2PaperGammaC`, writing `(d - a)^2` instead of `(b - a)^2` in `t_{c,3}`): pointwise
   for `viscousPotentialR` at `(x, t) = (5, 5)` (`case2_erratum_gammaC_counterexample`),
   distributionally for `viscousDensity` against a `C_c^∞` test function supported in `ℝ × (0, ∞)`
   (`case2_erratum_gammaC_dist_counterexample`), and in `𝓓'(upperHalfPlane, ℝ)` against a bundled
   test function `φ : 𝓓(upperHalfPlane, ℝ)`
   (`case2_erratum_gammaC_dist_upperHalfPlane_counterexample`), convergence fails for
   `case2PaperGammaC` (paired with either `case2GammaD` or `case2PaperGammaDSub3`).
3. Subcase 3 `γ_d` (`case2PaperGammaDSub3`, writing `(d - b)^2 / (2 u_b)` instead of
   `(d - a)^2 / (2 (u_a + u_b))` in `t_d`): pointwise for `viscousPotentialR` at
   `(x, t) = (10.5, 30)` (`case2_erratum_gammaDSub3_counterexample`), distributionally for
   `viscousDensity` against a `C_c^∞` test function supported in `ℝ × (0, ∞)`
   (`case2_erratum_gammaDSub3_dist_counterexample`), and in `𝓓'(upperHalfPlane, ℝ)` against a
   bundled test function `φ : 𝓓(upperHalfPlane, ℝ)`
   (`case2_erratum_gammaDSub3_dist_upperHalfPlane_counterexample`), convergence fails for
   `case2PaperGammaDSub3` (paired with either `case2GammaC` or `case2PaperGammaC`).

## Main declarations

* `Papers.arxiv_2209_07142.case2PaperVelocity`: Case 2 velocity profile using `case2PaperGammaA`.
* `Papers.arxiv_2209_07142.measurable_case2PaperGammaC`,
  `Papers.arxiv_2209_07142.measurable_case2PaperGammaDSub3`: measurability of the unrepaired
  Case 2 density curves.
* `Papers.arxiv_2209_07142.case2_errata_data_valid`: Case 2 Subcase 3 validity of
  `(0, 1/2, 1, 10, 1, 1)`.
* `Papers.arxiv_2209_07142.case2_erratum_gammaA_counterexample`,
  `Papers.arxiv_2209_07142.case2_erratum_gammaA_ae_counterexample`: pointwise and `∀ᵐ x`
  velocity counterexamples for `case2PaperGammaA`.
* `Papers.arxiv_2209_07142.case2_erratum_gammaC_counterexample`,
  `Papers.arxiv_2209_07142.case2_erratum_gammaC_dist_counterexample`,
  `Papers.arxiv_2209_07142.case2_erratum_gammaC_dist_upperHalfPlane_counterexample`: pointwise
  potential, `C_c^∞`, and `𝓓'(upperHalfPlane, ℝ)` counterexamples for `case2PaperGammaC`.
* `Papers.arxiv_2209_07142.case2_erratum_gammaDSub3_counterexample`,
  `Papers.arxiv_2209_07142.case2_erratum_gammaDSub3_dist_counterexample`,
  `Papers.arxiv_2209_07142.case2_erratum_gammaDSub3_dist_upperHalfPlane_counterexample`:
  pointwise potential, `C_c^∞`, and `𝓓'(upperHalfPlane, ℝ)` counterexamples for
  `case2PaperGammaDSub3`.

## Source correspondence

* `Interaction_between_two_delta_waves.tex` (`arXiv:2209.07142v1`):
  Section 2, Case 2 theorem statement (lines 358–391 and 431–452) and Case 2 proof (lines
  1540–1575 and 1655–1672).

## Formalization Notes

Documents and refutes the three switching-time discrepancies recorded in
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Distributions Topology

namespace Papers.arxiv_2209_07142

section SourceErrata

private lemma ite_pos' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun h ↦ (h hc).elim

private lemma ite_neg' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : ¬ c) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun h ↦ (hc h).elim

private lemma tendsto_fst_of_prod {f g : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ}
    (h : Tendsto (fun ε ↦ (f ε, g ε)) l (𝓝 (a, b))) : Tendsto f l (𝓝 a) :=
  (continuous_fst.tendsto (a, b)).comp h

private lemma tendsto_snd_of_prod {f g : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ}
    (h : Tendsto (fun ε ↦ (f ε, g ε)) l (𝓝 (a, b))) : Tendsto g l (𝓝 b) :=
  (continuous_snd.tendsto (a, b)).comp h

private lemma sqrt_lt_of_lt_sq {p q : ℝ} (h : p < q ^ 2) (hq : 0 ≤ q) (hp : 0 ≤ p) :
    Real.sqrt p < q := by
  rw [← Real.sqrt_sq hq]; exact Real.sqrt_lt_sqrt hp h

/-- Unrepaired Case 2 velocity profile using `case2PaperGammaA` in place of `case2GammaA`. -/
def case2PaperVelocity (a b d u_a u_b x t : ℝ) : ℝ :=
  if a < x ∧ x < case2PaperGammaA a b d u_a u_b t then (x - a) / t
  else if case2GammaB1 a b u_a u_b t < x ∧ x < case2GammaB2 a b u_a u_b t then (x - b) / t
  else 0

/-- Unfolding lemma for `case2PaperVelocity`. -/
theorem case2PaperVelocity_def (a b d u_a u_b x t : ℝ) :
    case2PaperVelocity a b d u_a u_b x t =
      if a < x ∧ x < case2PaperGammaA a b d u_a u_b t then (x - a) / t
      else if case2GammaB1 a b u_a u_b t < x ∧ x < case2GammaB2 a b u_a u_b t then (x - b) / t
      else 0 := by
  rfl

private lemma case2_errata_bounds :
    case2TStar 0 1 1 1 < 4 ∧
      (31 : ℝ) < (10 - 0) ^ 2 / (2 * (Real.sqrt (1 + 1) - Real.sqrt 1) ^ 2) := by
  have hs2_lo : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_hi : Real.sqrt 2 < (3 / 2 : ℝ) :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hd : (2 / 5 : ℝ) < Real.sqrt (1 + 1) - Real.sqrt 1 ∧
      Real.sqrt (1 + 1) - Real.sqrt 1 < (1 / 2 : ℝ) := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.sqrt_one]; exact ⟨by linarith, by linarith⟩
  have hd_pos : 0 < Real.sqrt (1 + 1) - Real.sqrt 1 := lt_trans (by norm_num) hd.1
  have hsq_hi := pow_lt_pow_left₀ hd.2 hd_pos.le (by norm_num : 2 ≠ 0)
  have hc1 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 8 / 25)
    (by nlinarith [hd.1] : (8 / 25 : ℝ) < 2 * (Real.sqrt (1 + 1) - Real.sqrt 1) ^ 2)
  have hc2 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 100) (by positivity)
    (by linarith : 2 * (Real.sqrt (1 + 1) - Real.sqrt 1) ^ 2 < (1 / 2 : ℝ))
  exact ⟨by rw [case2TStar_def]; linarith, by linarith⟩

private lemma case2_errata_five_five_limit :
    Tendsto (fun ε ↦ (viscousVelocity 0 1 1 1 ε 5 5,
        viscousPotentialR 0 (1 / 2) 1 10 1 1 1 1 ε 5 5)) (𝓝[>] 0) (𝓝 ((0 : ℝ), 1)) := by
  have hpa : (0 : ℝ) + Real.sqrt (2 * (1 + 1) * 5) < 5 := by
    linarith [sqrt_lt_of_lt_sq (p := 2 * (1 + 1) * 5) (q := 5)
      (by norm_num) (by norm_num) (by norm_num)]
  have hpb : (1 : ℝ) + Real.sqrt (2 * 1 * 5) < 5 := by
    linarith [sqrt_lt_of_lt_sq (p := 2 * 1 * 5) (q := 4)
      (by norm_num) (by norm_num) (by norm_num)]
  have hlim := case2_limit_region4 (a := 0) (c := 1 / 2) (b := 1) (d := 10)
    (u_a := 1) (u_b := 1) (ρ_c := 1) (ρ_d := 1) (x := 5) (t := 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hpa.ne' hpb.ne' (by norm_num)
  dsimp only at hlim; rwa [ite_pos' (max_lt hpa hpb)] at hlim

/-- Standing Case 2 Subcase 3 validity for `a = 0, c = 1/2, b = 1, d = 10, u_a = 1, u_b = 1`. -/
theorem case2_errata_data_valid :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 10 ∧ (0 : ℝ) < 1 ∧
      case2XStar 0 1 1 1 < 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [case2XStar_def, Real.sqrt_one]
  have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hd_lo : (2 / 5 : ℝ) < Real.sqrt (1 + 1) - 1 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num]; linarith
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < (1 - 0) * 1)
    (by norm_num : (0 : ℝ) < 2 / 5) hd_lo]

private lemma case2_errata_curves_at_five :
    case2PaperGammaA 0 1 10 1 1 5 = 11 / 2 ∧
      case2GammaA 0 1 1 1 5 = Real.sqrt 20 ∧
      case2GammaB2 0 1 1 1 5 = Real.sqrt 20 ∧
      case2PaperGammaC 0 (1 / 2) 1 10 1 1 5 = 11 / 2 ∧
      case2GammaC 0 (1 / 2) 1 1 1 5 = Real.sqrt 20 := by
  have htc1 : ¬ (5 : ℝ) ≤ (1 / 2 - 0) ^ 2 / (2 * 1) := by norm_num
  have hta1 : ¬ (5 : ℝ) ≤ case2Ta1 0 1 1 := by rw [case2Ta1_def]; norm_num
  have hts : ¬ (5 : ℝ) ≤ case2TStar 0 1 1 1 :=
    not_le.mpr (case2_errata_bounds.1.trans (by norm_num))
  have htd : (5 : ℝ) ≤ (10 - 0) ^ 2 / (2 * (Real.sqrt (1 + 1) - Real.sqrt 1) ^ 2) :=
    (lt_trans (by norm_num) case2_errata_bounds.2).le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [case2PaperGammaA_def, ite_neg' hta1, ite_pos' htd]; norm_num
  · rw [case2GammaA_def, ite_neg' hta1, ite_neg' hts]; norm_num
  · rw [case2GammaB2_def, ite_neg' hts]; norm_num
  · rw [case2PaperGammaC_def, ite_neg' htc1, ite_neg' hta1, ite_pos' htd]; norm_num
  · rw [case2GammaC_def, ite_neg' htc1, ite_neg' hta1, ite_neg' hts]; norm_num

/-- Pointwise counterexample refuting `case2PaperGammaA` at `(0, 1/2, 1, 10, 1, 1)` and
`(x, t) = (5, 5)`. -/
theorem case2_erratum_gammaA_counterexample :
    case2PaperGammaA 0 1 10 1 1 5 ≠ case2GammaA 0 1 1 1 5 ∧
      (5 : ℝ) < case2PaperGammaA 0 1 10 1 1 5 ∧
      case2PaperVelocity 0 1 10 1 1 5 5 = 1 ∧
      Tendsto (fun ε ↦ viscousVelocity 0 1 1 1 ε 5 5) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hpaper, hrep, -, -, -⟩ := case2_errata_curves_at_five
  have hsqrt20 : Real.sqrt 20 < 5 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hpv : case2PaperVelocity 0 1 10 1 1 5 5 = 1 := by
    rw [case2PaperVelocity_def, hpaper, ite_pos' ⟨by norm_num, by norm_num⟩]; norm_num
  exact ⟨by rw [hpaper, hrep]; linarith, by rw [hpaper]; norm_num, hpv,
    tendsto_fst_of_prod case2_errata_five_five_limit⟩

/-- Global Lebesgue almost-everywhere counterexample refuting `case2PaperVelocity` at `t = 5`
for `(0, 1/2, 1, 10, 1, 1)`. -/
theorem case2_erratum_gammaA_ae_counterexample :
    ¬ ∀ᵐ x : ℝ, Tendsto (fun ε ↦ viscousVelocity 0 1 1 1 ε x 5) (𝓝[>] 0)
        (𝓝 (case2PaperVelocity 0 1 10 1 1 x 5)) := by
  intro hbad
  have htrue := case2_tendsto_velocity_ae (a := 0) (b := 1) (u_a := 1) (u_b := 1)
    zero_lt_one zero_lt_one zero_lt_one 5 (by norm_num)
  have heq_ae : ∀ᵐ x : ℝ, case2Velocity 0 1 1 1 x 5 = case2PaperVelocity 0 1 10 1 1 x 5 := by
    filter_upwards [htrue, hbad] with x hx1 hx2
    exact tendsto_nhds_unique hx1 hx2
  obtain ⟨hpaper, hga, hgb2, -, -⟩ := case2_errata_curves_at_five
  have h20 : Real.sqrt 20 < 9 / 2 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hdisj : Ioo (9 / 2 : ℝ) (11 / 2) ⊆
      {x : ℝ | case2Velocity 0 1 1 1 x 5 ≠ case2PaperVelocity 0 1 10 1 1 x 5} := by
    intro x hx
    have hv0 : case2Velocity 0 1 1 1 x 5 = 0 := by
      rw [case2Velocity_def, hga, hgb2,
        ite_neg' (fun h ↦ not_lt_of_gt (h20.trans hx.1) h.2),
        ite_neg' (fun h ↦ not_lt_of_gt (h20.trans hx.1) h.2)]
    have hvp : case2PaperVelocity 0 1 10 1 1 x 5 = (x - 0) / 5 := by
      rw [case2PaperVelocity_def, hpaper, ite_pos' ⟨by linarith [hx.1], hx.2⟩]
    rw [Set.mem_ofPred_eq, hv0, hvp]
    linarith [hx.1]
  have hvol0 : volume (Ioo (9 / 2 : ℝ) (11 / 2)) = 0 :=
    measure_mono_null hdisj (ae_iff.mp heq_ae)
  rw [Real.volume_Ioo] at hvol0
  norm_num at hvol0

/-- Pointwise counterexample refuting `case2PaperGammaC` at `(0, 1/2, 1, 10, 1, 1)` and
`(x, t) = (5, 5)`. -/
theorem case2_erratum_gammaC_counterexample :
    case2PaperGammaC 0 (1 / 2) 1 10 1 1 5 ≠ case2GammaC 0 (1 / 2) 1 1 1 5 ∧
      (5 : ℝ) < case2PaperGammaC 0 (1 / 2) 1 10 1 1 5 ∧
      Tendsto (fun ε ↦ viscousPotentialR 0 (1 / 2) 1 10 1 1 1 1 ε 5 5) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨-, -, -, hpaper, hrep⟩ := case2_errata_curves_at_five
  have hsqrt20 : Real.sqrt 20 < 5 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by rw [hpaper, hrep]; linarith, by rw [hpaper]; norm_num,
    tendsto_snd_of_prod case2_errata_five_five_limit⟩

/-- Pointwise counterexample refuting `case2PaperGammaDSub3` at `(0, 1/2, 1, 10, 1, 1)` and
`(x, t) = (10.5, 30)`. -/
theorem case2_erratum_gammaDSub3_counterexample :
    case2PaperGammaDSub3 0 1 10 1 1 30 ≠ case2GammaDSub3 0 10 1 1 30 ∧
      case2PaperGammaDSub3 0 1 10 1 1 30 < (10.5 : ℝ) ∧
      Tendsto (fun ε ↦ viscousPotentialR 0 (1 / 2) 1 10 1 1 1 1 ε 10.5 30) (𝓝[>] 0) (𝓝 0) := by
  have hpaper : case2PaperGammaDSub3 0 1 10 1 1 30 = 10 := by
    rw [case2PaperGammaDSub3_def, ite_pos' (by norm_num)]
  have hrep : case2GammaDSub3 0 10 1 1 30 = Real.sqrt 120 := by
    rw [case2GammaDSub3_def, ite_neg' (by norm_num)]; norm_num
  have hgt_pa : (10.5 : ℝ) < 0 + Real.sqrt (2 * (1 + 1) * 30) := by
    rw [zero_add, show (2 : ℝ) * (1 + 1) * 30 = 120 by norm_num]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpb_lt : (1 : ℝ) + Real.sqrt (2 * 1 * 30) < 10.5 := by
    have h60 : Real.sqrt 60 < 8 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
    rw [show (2 : ℝ) * 1 * 30 = 60 by norm_num]; linarith
  have hl_gt : (10.5 : ℝ) < (0 + 1) / 2 + (1 / (1 - 0)) * 30 := by norm_num
  have hlim := case2_limit_region5 (a := 0) (c := 1 / 2) (b := 1) (d := 10)
    (u_a := 1) (u_b := 1) (ρ_c := 1) (ρ_d := 1) (x := 10.5) (t := 30) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hgt_pa.ne hpb_lt.ne' hl_gt.ne
  dsimp only at hlim
  have h1 : ¬ max ((0 : ℝ) + Real.sqrt (2 * (1 + 1) * 30))
      ((1 : ℝ) + Real.sqrt (2 * 1 * 30)) < 10.5 :=
    not_lt_of_gt (hgt_pa.trans_le (le_max_left _ _))
  have h2 : ¬ (((0 : ℝ) + Real.sqrt (2 * (1 + 1) * 30) < 10.5 ∧
      10.5 < (1 : ℝ) + Real.sqrt (2 * 1 * 30)) ∨
      ((0 + 1) / 2 + (1 / (1 - 0)) * 30 < (10.5 : ℝ) ∧
        10.5 < min ((0 : ℝ) + Real.sqrt (2 * (1 + 1) * 30))
          ((1 : ℝ) + Real.sqrt (2 * 1 * 30)))) :=
    fun h ↦ h.elim (fun hc ↦ not_lt_of_gt hgt_pa hc.1) (fun hc ↦ not_lt_of_gt hl_gt hc.1)
  rw [ite_neg' h1, ite_neg' h2] at hlim
  exact ⟨by rw [hpaper, hrep]; linarith, by rw [hpaper]; norm_num, tendsto_snd_of_prod hlim⟩

private def bump1D (c : ℝ) : ContDiffBump c where
  rIn := 1 / 10
  rOut := 2 / 5
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def bump2D (x₀ t₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  bump1D x₀ p.1 * bump1D t₀ p.2

private lemma bump1D_zero_of_outside {c y : ℝ} (h : 2 / 5 ≤ |y - c|) : bump1D c y = 0 := by
  by_contra hne
  have hmem : y ∈ Function.support (bump1D c) := Function.mem_support.mpr hne
  rw [ContDiffBump.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  exact not_lt_of_ge h hmem

private lemma bump2D_zero_of_outside {x₀ t₀ x t : ℝ}
    (h : 2 / 5 ≤ |x - x₀| ∨ 2 / 5 ≤ |t - t₀|) :
    bump2D x₀ t₀ (x, t) = 0 := by
  rcases h with hx | ht
  · simp [bump2D, bump1D_zero_of_outside hx]
  · simp [bump2D, bump1D_zero_of_outside ht]

private lemma bump2D_one_of_inside {x₀ t₀ x t : ℝ}
    (hx : |x - x₀| ≤ 1 / 10) (ht : |t - t₀| ≤ 1 / 10) :
    bump2D x₀ t₀ (x, t) = 1 := by
  have hx1 : bump1D x₀ x = 1 :=
    (bump1D x₀).one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq])
  have ht1 : bump1D t₀ t = 1 :=
    (bump1D t₀).one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq])
  simp [bump2D, hx1, ht1]

private lemma bump2D_nonneg {x₀ t₀ : ℝ} (p : ℝ × ℝ) : 0 ≤ bump2D x₀ t₀ p :=
  mul_nonneg (bump1D x₀).nonneg (bump1D t₀).nonneg

private lemma bump2D_le_one {x₀ t₀ : ℝ} (p : ℝ × ℝ) : bump2D x₀ t₀ p ≤ 1 := by
  dsimp only [bump2D]
  nlinarith [(bump1D x₀).le_one (x := p.1), (bump1D t₀).nonneg (x := p.2),
    (bump1D t₀).le_one (x := p.2)]

/-- Measurability of the unrepaired Case 2 curve `case2PaperGammaC`. -/
theorem measurable_case2PaperGammaC (a c b d u_a u_b : ℝ) :
    Measurable (case2PaperGammaC a c b d u_a u_b) := by
  rw [show case2PaperGammaC a c b d u_a u_b = _ from
    funext (case2PaperGammaC_def a c b d u_a u_b)]
  exact measurable_pw3 measurable_const (measurable_const.add (measurable_sqrt_mul_const _))
    (measurable_const.add (measurable_const.mul measurable_id))
    (measurable_const.add (measurable_sqrt_mul_const _))

/-- Measurability of the unrepaired Case 2 Subcase 3 curve `case2PaperGammaDSub3`. -/
theorem measurable_case2PaperGammaDSub3 (a b d u_a u_b : ℝ) :
    Measurable (case2PaperGammaDSub3 a b d u_a u_b) := by
  rw [show case2PaperGammaDSub3 a b d u_a u_b = _ from
    funext (case2PaperGammaDSub3_def a b d u_a u_b)]
  exact measurable_pw1 measurable_const (measurable_const.add (measurable_sqrt_mul_const _))

private lemma contDiff_bump2D {n : ℕ∞} (x₀ t₀ : ℝ) : ContDiff ℝ n (bump2D x₀ t₀) :=
  ((bump1D x₀).contDiff.comp contDiff_fst).mul ((bump1D t₀).contDiff.comp contDiff_snd)

private lemma support_bump2D_subset (x₀ t₀ : ℝ) :
    Function.support (bump2D x₀ t₀) ⊆
      Icc (x₀ - 2 / 5) (x₀ + 2 / 5) ×ˢ Icc (t₀ - 2 / 5) (t₀ + 2 / 5) := by
  rintro ⟨x, t⟩ hmem
  rw [Function.mem_support] at hmem
  refine ⟨?_, ?_⟩
  · by_contra hx
    have habs : 2 / 5 ≤ |x - x₀| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hmem (bump2D_zero_of_outside (Or.inl habs))
  · by_contra ht
    have habs : 2 / 5 ≤ |t - t₀| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hmem (bump2D_zero_of_outside (Or.inr habs))

private lemma hasCompactSupport_bump2D (x₀ t₀ : ℝ) : HasCompactSupport (bump2D x₀ t₀) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
    (support_bump2D_subset x₀ t₀)

private def bump2DCompacts (x₀ t₀ : ℝ) : TopologicalSpace.Compacts (ℝ × ℝ) :=
  ⟨Icc (x₀ - 2 / 5) (x₀ + 2 / 5) ×ˢ Icc (t₀ - 2 / 5) (t₀ + 2 / 5),
    isCompact_Icc.prod isCompact_Icc⟩

private def bump2DTestFun (x₀ t₀ : ℝ) (ht₀ : 1 ≤ t₀) : 𝓓(upperHalfPlane, ℝ) :=
  TestFunction.ofSupportedIn (K := bump2DCompacts x₀ t₀)
    (by
      rintro ⟨_, t⟩ ⟨_, ht⟩
      rw [coe_upperHalfPlane]
      exact ⟨trivial, by rw [mem_Ioi]; linarith [ht.1]⟩)
    (ContDiffMapSupportedIn.of_support_subset
      (contDiff_bump2D (n := ⊤) x₀ t₀) (support_bump2D_subset x₀ t₀))

private lemma coe_bump2DTestFun (x₀ t₀ : ℝ) (ht₀ : 1 ≤ t₀) (x t : ℝ) :
    bump2DTestFun x₀ t₀ ht₀ (x, t) = bump2D x₀ t₀ (x, t) :=
  rfl

private lemma spacetimeDiracPairing_bump2D_pos (x₀ t₀ : ℝ) {γ : ℝ → ℝ}
    (hγ : Measurable γ) (ht₀ : 1 ≤ t₀)
    (hin : ∀ t ∈ Ioc (t₀ - 1 / 20) (t₀ + 1 / 20), |γ t - x₀| ≤ 1 / 10) :
    0 < spacetimeDiracPairing γ (fun x t ↦ bump2D x₀ t₀ (x, t)) := by
  let b := bump2D x₀ t₀
  have hb_cont : Continuous b := (contDiff_bump2D (n := 0) x₀ t₀).continuous
  set R := t₀ + 1
  have hint_all : IntegrableOn (fun t : ℝ ↦ b (γ t, t)) (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (Ioc 0 R).indicator (fun _ ↦ (1 : ℝ)) t) (Ioi 0) :=
      ((integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator
        measurableSet_Ioc).integrableOn
    refine hdom.mono' (hb_cont.measurable.comp (hγ.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_of_nonneg (bump2D_nonneg _)]
    by_cases htR : t ≤ R
    · rw [indicator_of_mem (⟨ht, htR⟩ : t ∈ Ioc 0 R)]; exact bump2D_le_one _
    · rw [indicator_of_notMem (fun h : t ∈ Ioc 0 R ↦ htR h.2)]
      have hgt : 2 / 5 ≤ |t - t₀| := by
        have : t₀ + 1 < t := not_le.mp htR
        rw [abs_of_pos (by linarith)]; linarith
      exact (bump2D_zero_of_outside (Or.inr hgt)).le
  have hsub : Ioc (t₀ - 1 / 20) (t₀ + 1 / 20) ⊆ Ioi 0 := fun t ht ↦ by
    rw [mem_Ioi]; linarith [ht.1]
  have hle : ∫ t in Ioc (t₀ - 1 / 20) (t₀ + 1 / 20), (1 : ℝ) ≤
      ∫ t in Ioi (0 : ℝ), b (γ t, t) := by
    have heq : ∫ t in Ioc (t₀ - 1 / 20) (t₀ + 1 / 20), (1 : ℝ) =
        ∫ t in Ioc (t₀ - 1 / 20) (t₀ + 1 / 20), b (γ t, t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have habs_t : |t - t₀| ≤ 1 / 10 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (bump2D_one_of_inside (hin t ht) habs_t).symm
    rw [heq]
    exact setIntegral_mono_set hint_all (ae_of_all _ fun _ ↦ bump2D_nonneg _) hsub.eventuallySubset
  have hpos : 0 < ∫ _ in Ioc (t₀ - 1 / 20) (t₀ + 1 / 20), (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    linarith
  rw [spacetimeDiracPairing_def]
  exact hpos.trans_le hle

private lemma case2_errata_pairings_five_half_five :
    let φ : ℝ → ℝ → ℝ := fun x t ↦ bump2D (11 / 2) 5 (x, t)
    spacetimeDiracPairing (case2GammaC 0 (1 / 2) 1 1 1) φ = 0 ∧
      spacetimeDiracPairing (case2GammaD 0 1 10 1 1) φ = 0 ∧
      spacetimeDiracPairing (case2PaperGammaDSub3 0 1 10 1 1) φ = 0 ∧
      0 < spacetimeDiracPairing (case2PaperGammaC 0 (1 / 2) 1 10 1 1) φ := by
  intro φ
  have hgc0 : spacetimeDiracPairing (case2GammaC 0 (1 / 2) 1 1 1) φ = 0 := by
    rw [spacetimeDiracPairing_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    by_cases ht : |t - 5| < 2 / 5
    · have ht_lo : 23 / 5 < t := (abs_lt.mp ht).1 |> fun h ↦ by linarith
      have ht_hi : t < 27 / 5 := (abs_lt.mp ht).2 |> fun h ↦ by linarith
      have htc1 : ¬ t ≤ (1 / 2 - 0) ^ 2 / (2 * 1) := by linarith
      have hta1 : ¬ t ≤ case2Ta1 0 1 1 := by rw [case2Ta1_def]; linarith
      have hts : ¬ t ≤ case2TStar 0 1 1 1 :=
        not_le.mpr (case2_errata_bounds.1.trans (by linarith))
      have hval : case2GammaC 0 (1 / 2) 1 1 1 t = Real.sqrt (4 * t) := by
        rw [case2GammaC_def, ite_neg' htc1, ite_neg' hta1, ite_neg' hts]; ring_nf
      have hlt5 : Real.sqrt (4 * t) < 5 :=
        sqrt_lt_of_lt_sq (by linarith) (by norm_num) (by linarith)
      exact bump2D_zero_of_outside (Or.inl (by rw [hval, abs_of_neg (by linarith)]; linarith))
    · exact bump2D_zero_of_outside (Or.inr (not_lt.mp ht))
  have hgd0 : spacetimeDiracPairing (case2GammaD 0 1 10 1 1) φ = 0 := by
    rw [spacetimeDiracPairing_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    by_cases ht : |t - 5| < 2 / 5
    · have ht_hi : t < 27 / 5 := (abs_lt.mp ht).2 |> fun h ↦ by linarith
      have hval : case2GammaD 0 1 10 1 1 t = 10 := by
        rw [case2GammaD_of_gt case2_errata_data_valid.2.2.2.2, case2GammaDSub3_def,
          ite_pos' (by linarith)]
      exact bump2D_zero_of_outside (Or.inl (by rw [hval]; norm_num))
    · exact bump2D_zero_of_outside (Or.inr (not_lt.mp ht))
  have hgdp0 : spacetimeDiracPairing (case2PaperGammaDSub3 0 1 10 1 1) φ = 0 := by
    rw [spacetimeDiracPairing_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    by_cases ht : |t - 5| < 2 / 5
    · have ht_hi : t < 27 / 5 := (abs_lt.mp ht).2 |> fun h ↦ by linarith
      have hval : case2PaperGammaDSub3 0 1 10 1 1 t = 10 := by
        rw [case2PaperGammaDSub3_def, ite_pos' (by linarith)]
      exact bump2D_zero_of_outside (Or.inl (by rw [hval]; norm_num))
    · exact bump2D_zero_of_outside (Or.inr (not_lt.mp ht))
  have hpc_pos : 0 < spacetimeDiracPairing (case2PaperGammaC 0 (1 / 2) 1 10 1 1) φ := by
    refine spacetimeDiracPairing_bump2D_pos (11 / 2) 5
      (measurable_case2PaperGammaC 0 (1 / 2) 1 10 1 1) (by norm_num) fun t ht ↦ ?_
    have htc1 : ¬ t ≤ (1 / 2 - 0) ^ 2 / (2 * 1) := by linarith [ht.1]
    have hta1 : ¬ t ≤ case2Ta1 0 1 1 := by rw [case2Ta1_def]; linarith [ht.1]
    have htd : t ≤ (10 - 0) ^ 2 / (2 * (Real.sqrt (1 + 1) - Real.sqrt 1) ^ 2) :=
      (lt_trans (by linarith [ht.2]) case2_errata_bounds.2).le
    have hval : case2PaperGammaC 0 (1 / 2) 1 10 1 1 t = 1 / 2 + t := by
      rw [case2PaperGammaC_def, ite_neg' htc1, ite_neg' hta1, ite_pos' htd]; ring
    rw [hval]
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨hgc0, hgd0, hgdp0, hpc_pos⟩

private lemma case2_errata_pairings_ten_thirty :
    let φ : ℝ → ℝ → ℝ := fun x t ↦ bump2D 10 30 (x, t)
    spacetimeDiracPairing (case2GammaC 0 (1 / 2) 1 1 1) φ = 0 ∧
      spacetimeDiracPairing (case2PaperGammaC 0 (1 / 2) 1 10 1 1) φ = 0 ∧
      spacetimeDiracPairing (case2GammaD 0 1 10 1 1) φ = 0 ∧
      0 < spacetimeDiracPairing (case2PaperGammaDSub3 0 1 10 1 1) φ := by
  intro φ
  have hgc0 : spacetimeDiracPairing (case2GammaC 0 (1 / 2) 1 1 1) φ = 0 := by
    rw [spacetimeDiracPairing_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    by_cases ht : |t - 30| < 2 / 5
    · have ht_lo : 148 / 5 < t := (abs_lt.mp ht).1 |> fun h ↦ by linarith
      have htc1 : ¬ t ≤ (1 / 2 - 0) ^ 2 / (2 * 1) := by linarith
      have hta1 : ¬ t ≤ case2Ta1 0 1 1 := by rw [case2Ta1_def]; linarith
      have hts : ¬ t ≤ case2TStar 0 1 1 1 :=
        not_le.mpr (case2_errata_bounds.1.trans (by linarith))
      have hval : case2GammaC 0 (1 / 2) 1 1 1 t = Real.sqrt (4 * t) := by
        rw [case2GammaC_def, ite_neg' htc1, ite_neg' hta1, ite_neg' hts]; ring_nf
      have hgt : (21 / 2 : ℝ) < Real.sqrt (4 * t) := Real.lt_sqrt_of_sq_lt (by linarith)
      exact bump2D_zero_of_outside (Or.inl (by rw [hval, abs_of_pos (by linarith)]; linarith))
    · exact bump2D_zero_of_outside (Or.inr (not_lt.mp ht))
  have hgcp0 : spacetimeDiracPairing (case2PaperGammaC 0 (1 / 2) 1 10 1 1) φ = 0 := by
    rw [spacetimeDiracPairing_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    by_cases ht : |t - 30| < 2 / 5
    · have ht_lo : 148 / 5 < t := (abs_lt.mp ht).1 |> fun h ↦ by linarith
      have ht_hi : t < 152 / 5 := (abs_lt.mp ht).2 |> fun h ↦ by linarith
      have htc1 : ¬ t ≤ (1 / 2 - 0) ^ 2 / (2 * 1) := by linarith
      have hta1 : ¬ t ≤ case2Ta1 0 1 1 := by rw [case2Ta1_def]; linarith
      have htd : t ≤ (10 - 0) ^ 2 / (2 * (Real.sqrt (1 + 1) - Real.sqrt 1) ^ 2) :=
        (lt_trans (by linarith) case2_errata_bounds.2).le
      have hval : case2PaperGammaC 0 (1 / 2) 1 10 1 1 t = 1 / 2 + t := by
        rw [case2PaperGammaC_def, ite_neg' htc1, ite_neg' hta1, ite_pos' htd]; ring
      exact bump2D_zero_of_outside (Or.inl (by rw [hval, abs_of_pos (by linarith)]; linarith))
    · exact bump2D_zero_of_outside (Or.inr (not_lt.mp ht))
  have hgd0 : spacetimeDiracPairing (case2GammaD 0 1 10 1 1) φ = 0 := by
    rw [spacetimeDiracPairing_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    by_cases ht : |t - 30| < 2 / 5
    · have ht_lo : 148 / 5 < t := (abs_lt.mp ht).1 |> fun h ↦ by linarith
      have hval : case2GammaD 0 1 10 1 1 t = Real.sqrt (4 * t) := by
        rw [case2GammaD_of_gt case2_errata_data_valid.2.2.2.2, case2GammaDSub3_def,
          ite_neg' (by linarith)]; ring_nf
      have hgt : (21 / 2 : ℝ) < Real.sqrt (4 * t) := Real.lt_sqrt_of_sq_lt (by linarith)
      exact bump2D_zero_of_outside (Or.inl (by rw [hval, abs_of_pos (by linarith)]; linarith))
    · exact bump2D_zero_of_outside (Or.inr (not_lt.mp ht))
  have hpd_pos : 0 < spacetimeDiracPairing (case2PaperGammaDSub3 0 1 10 1 1) φ := by
    refine spacetimeDiracPairing_bump2D_pos 10 30
      (measurable_case2PaperGammaDSub3 0 1 10 1 1) (by norm_num) fun t ht ↦ ?_
    have hval : case2PaperGammaDSub3 0 1 10 1 1 t = 10 := by
      rw [case2PaperGammaDSub3_def, ite_pos' (by linarith [ht.2])]
    rw [hval]; norm_num
  exact ⟨hgc0, hgcp0, hgd0, hpd_pos⟩

/-- Smooth `C_c^∞` spacetime distributional counterexample refuting `case2PaperGammaC` on
`(0, 1/2, 1, 10, 1, 1, 1, 1)` against an explicit `C^∞` compactly supported test function
supported in `ℝ × (0, ∞)` (both with `case2GammaD` and with `case2PaperGammaDSub3`). -/
theorem case2_erratum_gammaC_dist_counterexample :
    ∃ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry φ) ∧
      HasCompactSupport (Function.uncurry φ) ∧ (∀ x t, t ≤ 0 → φ x t = 0) ∧
      ¬ Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ),
          ∫ x : ℝ, viscousDensity 0 (1 / 2) 1 10 1 1 1 1 ε x t * φ x t) (𝓝[>] 0)
        (𝓝 (twoDeltaDensityPairing 1 1
          (case2PaperGammaC 0 (1 / 2) 1 10 1 1) (case2GammaD 0 1 10 1 1) φ)) ∧
      ¬ Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ),
          ∫ x : ℝ, viscousDensity 0 (1 / 2) 1 10 1 1 1 1 ε x t * φ x t) (𝓝[>] 0)
        (𝓝 (twoDeltaDensityPairing 1 1
          (case2PaperGammaC 0 (1 / 2) 1 10 1 1) (case2PaperGammaDSub3 0 1 10 1 1) φ)) := by
  let φ : ℝ → ℝ → ℝ := fun x t ↦ bump2D (11 / 2) 5 (x, t)
  have huncurry : Function.uncurry φ = bump2D (11 / 2) 5 := by ext ⟨x, t⟩; rfl
  have hφ_cd : ContDiff ℝ ∞ (Function.uncurry φ) := by
    rw [huncurry]; exact contDiff_bump2D (11 / 2) 5
  have hφ_supp : HasCompactSupport (Function.uncurry φ) := by
    rw [huncurry]; exact hasCompactSupport_bump2D (11 / 2) 5
  have hφ_t0 : ∀ x t, t ≤ 0 → φ x t = 0 := fun x t ht ↦
    bump2D_zero_of_outside (Or.inr (by rw [abs_of_neg (by linarith)]; linarith))
  obtain ⟨hgc0, hgd0, hgdp0, hpc_pos⟩ := case2_errata_pairings_five_half_five
  have htrue := case2_tendsto_twoDeltaDensityPairing (ρ_c := 1) (ρ_d := 1)
    case2_errata_data_valid.1 case2_errata_data_valid.2.1 case2_errata_data_valid.2.2.1
    zero_lt_one zero_lt_one (hφ_cd.of_le (by simp)) hφ_supp
  rw [twoDeltaDensityPairing_def, hgc0, hgd0] at htrue
  norm_num at htrue
  refine ⟨φ, hφ_cd, hφ_supp, hφ_t0, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have heq := tendsto_nhds_unique htrue h1
    rw [twoDeltaDensityPairing_def, hgd0] at heq; linarith
  · have heq := tendsto_nhds_unique htrue h2
    rw [twoDeltaDensityPairing_def, hgdp0] at heq; linarith

/-- Bundled `𝓓'(upperHalfPlane, ℝ)` distributional counterexample refuting `case2PaperGammaC` on
`(0, 1/2, 1, 10, 1, 1, 1, 1)` against an explicit test function `φ : 𝓓(upperHalfPlane, ℝ)` (both
with `case2GammaD` and with `case2PaperGammaDSub3`). -/
theorem case2_erratum_gammaC_dist_upperHalfPlane_counterexample :
    ∃ φ : 𝓓(upperHalfPlane, ℝ),
      ¬ Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 (1 / 2) 1 10 1 1 1 1 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDist 1 1 (case2PaperGammaC 0 (1 / 2) 1 10 1 1)
          (case2GammaD 0 1 10 1 1) (measurable_case2PaperGammaC 0 (1 / 2) 1 10 1 1)
          (measurable_case2GammaD 0 1 10 1 1) φ)) ∧
      ¬ Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 (1 / 2) 1 10 1 1 1 1 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDist 1 1 (case2PaperGammaC 0 (1 / 2) 1 10 1 1)
          (case2PaperGammaDSub3 0 1 10 1 1) (measurable_case2PaperGammaC 0 (1 / 2) 1 10 1 1)
          (measurable_case2PaperGammaDSub3 0 1 10 1 1) φ)) := by
  let φ : 𝓓(upperHalfPlane, ℝ) := bump2DTestFun (11 / 2) 5 (by norm_num)
  have hcoe : (fun x t ↦ φ (x, t)) = fun x t ↦ bump2D (11 / 2) 5 (x, t) := by
    ext x t; exact coe_bump2DTestFun (11 / 2) 5 (by norm_num) x t
  obtain ⟨hgc0, hgd0, hgdp0, hpc_pos⟩ := case2_errata_pairings_five_half_five
  have htrue := case2_tendsto_twoDeltaDensityDist (ρ_c := 1) (ρ_d := 1)
    case2_errata_data_valid.1 case2_errata_data_valid.2.1 case2_errata_data_valid.2.2.1
    zero_lt_one zero_lt_one φ
  rw [twoDeltaDensityDist_apply, hcoe, twoDeltaDensityPairing_def, hgc0, hgd0] at htrue
  norm_num at htrue
  refine ⟨φ, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have heq := tendsto_nhds_unique htrue h1
    rw [twoDeltaDensityDist_apply, hcoe, twoDeltaDensityPairing_def, hgd0] at heq; linarith
  · have heq := tendsto_nhds_unique htrue h2
    rw [twoDeltaDensityDist_apply, hcoe, twoDeltaDensityPairing_def, hgdp0] at heq; linarith

/-- Smooth `C_c^∞` spacetime distributional counterexample refuting `case2PaperGammaDSub3` on
`(0, 1/2, 1, 10, 1, 1, 1, 1)` against an explicit `C^∞` compactly supported test function
supported in `ℝ × (0, ∞)` (both with `case2GammaC` and with `case2PaperGammaC`). -/
theorem case2_erratum_gammaDSub3_dist_counterexample :
    ∃ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry φ) ∧
      HasCompactSupport (Function.uncurry φ) ∧ (∀ x t, t ≤ 0 → φ x t = 0) ∧
      ¬ Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ),
          ∫ x : ℝ, viscousDensity 0 (1 / 2) 1 10 1 1 1 1 ε x t * φ x t) (𝓝[>] 0)
        (𝓝 (twoDeltaDensityPairing 1 1
          (case2GammaC 0 (1 / 2) 1 1 1) (case2PaperGammaDSub3 0 1 10 1 1) φ)) ∧
      ¬ Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ),
          ∫ x : ℝ, viscousDensity 0 (1 / 2) 1 10 1 1 1 1 ε x t * φ x t) (𝓝[>] 0)
        (𝓝 (twoDeltaDensityPairing 1 1
          (case2PaperGammaC 0 (1 / 2) 1 10 1 1) (case2PaperGammaDSub3 0 1 10 1 1) φ)) := by
  let φ : ℝ → ℝ → ℝ := fun x t ↦ bump2D 10 30 (x, t)
  have huncurry : Function.uncurry φ = bump2D 10 30 := by ext ⟨x, t⟩; rfl
  have hφ_cd : ContDiff ℝ ∞ (Function.uncurry φ) := by
    rw [huncurry]; exact contDiff_bump2D 10 30
  have hφ_supp : HasCompactSupport (Function.uncurry φ) := by
    rw [huncurry]; exact hasCompactSupport_bump2D 10 30
  have hφ_t0 : ∀ x t, t ≤ 0 → φ x t = 0 := fun x t ht ↦
    bump2D_zero_of_outside (Or.inr (by rw [abs_of_neg (by linarith)]; linarith))
  obtain ⟨hgc0, hgcp0, hgd0, hpd_pos⟩ := case2_errata_pairings_ten_thirty
  have htrue := case2_tendsto_twoDeltaDensityPairing (ρ_c := 1) (ρ_d := 1)
    case2_errata_data_valid.1 case2_errata_data_valid.2.1 case2_errata_data_valid.2.2.1
    zero_lt_one zero_lt_one (hφ_cd.of_le (by simp)) hφ_supp
  rw [twoDeltaDensityPairing_def, hgc0, hgd0] at htrue
  norm_num at htrue
  refine ⟨φ, hφ_cd, hφ_supp, hφ_t0, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have heq := tendsto_nhds_unique htrue h1
    rw [twoDeltaDensityPairing_def, hgc0] at heq; linarith
  · have heq := tendsto_nhds_unique htrue h2
    rw [twoDeltaDensityPairing_def, hgcp0] at heq; linarith

/-- Bundled `𝓓'(upperHalfPlane, ℝ)` distributional counterexample refuting `case2PaperGammaDSub3`
on `(0, 1/2, 1, 10, 1, 1, 1, 1)` against an explicit test function `φ : 𝓓(upperHalfPlane, ℝ)`
(both with `case2GammaC` and with `case2PaperGammaC`). -/
theorem case2_erratum_gammaDSub3_dist_upperHalfPlane_counterexample :
    ∃ φ : 𝓓(upperHalfPlane, ℝ),
      ¬ Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 (1 / 2) 1 10 1 1 1 1 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDist 1 1 (case2GammaC 0 (1 / 2) 1 1 1)
          (case2PaperGammaDSub3 0 1 10 1 1) (measurable_case2GammaC 0 (1 / 2) 1 1 1)
          (measurable_case2PaperGammaDSub3 0 1 10 1 1) φ)) ∧
      ¬ Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 (1 / 2) 1 10 1 1 1 1 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDist 1 1 (case2PaperGammaC 0 (1 / 2) 1 10 1 1)
          (case2PaperGammaDSub3 0 1 10 1 1) (measurable_case2PaperGammaC 0 (1 / 2) 1 10 1 1)
          (measurable_case2PaperGammaDSub3 0 1 10 1 1) φ)) := by
  let φ : 𝓓(upperHalfPlane, ℝ) := bump2DTestFun 10 30 (by norm_num)
  have hcoe : (fun x t ↦ φ (x, t)) = fun x t ↦ bump2D 10 30 (x, t) := by
    ext x t; exact coe_bump2DTestFun 10 30 (by norm_num) x t
  obtain ⟨hgc0, hgcp0, hgd0, hpd_pos⟩ := case2_errata_pairings_ten_thirty
  have htrue := case2_tendsto_twoDeltaDensityDist (ρ_c := 1) (ρ_d := 1)
    case2_errata_data_valid.1 case2_errata_data_valid.2.1 case2_errata_data_valid.2.2.1
    zero_lt_one zero_lt_one φ
  rw [twoDeltaDensityDist_apply, hcoe, twoDeltaDensityPairing_def, hgc0, hgd0] at htrue
  norm_num at htrue
  refine ⟨φ, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have heq := tendsto_nhds_unique htrue h1
    rw [twoDeltaDensityDist_apply, hcoe, twoDeltaDensityPairing_def, hgc0] at heq; linarith
  · have heq := tendsto_nhds_unique htrue h2
    rw [twoDeltaDensityDist_apply, hcoe, twoDeltaDensityPairing_def, hgcp0] at heq; linarith

end SourceErrata

end Papers.arxiv_2209_07142

end
