module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Bai, Saurabh Amin, Xudong Wang, Li
   Jin, "Securing Signal-free Intersections against Strategic Jamming Attacks: A Macroscopic
   Approach", arXiv:2204.08187, https://arxiv.org/abs/2204.08187v2. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2204_08187.SaturationEquilibrium
public import Papers.arxiv_2204_08187.RecoveryEquilibrium

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FinCases

/-!
# Markov Semigroup Bridge, Complete Regime Dichotomy, and Boundary Witnesses

This module completes the regime analysis under standard Lean axioms for the macroscopic jamming
security games formalized in `Model`, `SaturationEquilibrium`, and `RecoveryEquilibrium`:

- **Canonical CTMC generator and semigroup stationarity**: links `modeRateMatrix` and
  `stationaryModeProb` to `Matrix.IsMarkovGenerator`,
  `ProbabilityTheory.IsMatrixTransitionSemigroup`, `ProbabilityTheory.IsProbDist`, and invariance
  under the matrix-exponential transition semigroup $t \mapsto \exp(t Q)$.
- **High attacker-budget non-existence**: proves that in both the saturation-rate game (across all
  three demand regimes $r < \eta \bar{f}$, $r = \eta \bar{f}$, and $\eta \bar{f} < r$) and the
  recovery-rate game (whenever $f' < r$), sufficiently large attacking budgets $\bar{\lambda}$
  preclude any pure-strategy Nash equilibrium.
- **Complete small-$c_2$ dichotomy**: complements
  `not_exists_isSaturationNashEquilibrium_of_small_tech_cost` ($r < \eta \bar{f}$) with
  small-$c_2$ non-existence in the boundary demand regime $r = \eta \bar{f}$, small-$c_2$
  non-existence in the high-demand regime $\eta \bar{f} < r$ above the ceiling threshold
  $B(\bar{f})$, and universal-in-$c_2$ equilibrium existence when $c_1 \le B(\bar{f})$.
- **Closed-right-endpoint stationary-point non-existence and concrete witnesses**: extends
  low-$c_2$ stationary-point non-existence to the half-closed interval $(f_{\min}, \bar{f}]$,
  supplies the boundary-demand equilibrium benchmark ($r = \eta \bar{f} = 2 / 5$), and exhibits a
  non-degenerate joint witness for microscopic trajectory coordination, positive saturation
  capacity, and strict capacity discounting $0 < \eta < 1$.

## Main declarations

- `Papers.arxiv_2204_08187.isMarkovGenerator_modeRateMatrix`,
  `Papers.arxiv_2204_08187.isMatrixTransitionSemigroup_exp_modeRateMatrix`,
  `Papers.arxiv_2204_08187.isProbDist_stationaryModeProb`,
  `Papers.arxiv_2204_08187.vecMul_stationaryModeProb_exp_modeRateMatrix`.
- `Papers.arxiv_2204_08187.exists_lamBar_not_exists_isSaturationNashEquilibrium`,
  `Papers.arxiv_2204_08187.exists_lamBar_not_exists_isRecoveryNashEquilibrium`.
- `Papers.arxiv_2204_08187.exists_c₂_bound_not_exists_isSaturationNashEquilibrium_of_eq`,
  `Papers.arxiv_2204_08187.exists_c₂_bound_not_exists_isSaturationNashEquilibrium_of_lt`,
  `Papers.arxiv_2204_08187.exists_isSaturationNashEquilibrium_forall_c₂_of_le_ceiling`.
- `Papers.arxiv_2204_08187.not_hasDerivAt_operatorSaturationFinite_zero_Ioc_of_le_threshold`,
  `Papers.arxiv_2204_08187.not_exists_stationary_point_Ioc_benchmark_low_tech_cost`,
  `Papers.arxiv_2204_08187.optimalSaturation_benchmark_boundary_demand`,
  `Papers.arxiv_2204_08187.isSaturationNashEquilibrium_benchmark_boundary_demand`,
  `Papers.arxiv_2204_08187.exists_nontrivial_kinematics_and_discountRatio`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2204.08187v2`):

- Section II-A (lines 111–161): `exists_nontrivial_kinematics_and_discountRatio`.
- Section II-B (lines 165–170): `isMarkovGenerator_modeRateMatrix` through
  `vecMul_stationaryModeProb_exp_modeRateMatrix`.
- Introduction (line 91): `exists_lamBar_not_exists_isSaturationNashEquilibrium`,
  `exists_lamBar_not_exists_isRecoveryNashEquilibrium`.
- Section III-B, item 3 and Table I (lines 250–289):
  `exists_c₂_bound_not_exists_isSaturationNashEquilibrium_of_eq` through
  `isSaturationNashEquilibrium_benchmark_boundary_demand`.
-/

public section

namespace Papers.arxiv_2204_08187

/-! ### Canonical CTMC Generator and Semigroup Stationarity Bridge -/

/-- The two-state mode rate matrix `modeRateMatrix lam mu` is a finite-state Markov generator
whenever $\lambda \ge 0$ and $\mu \ge 0$. -/
theorem isMarkovGenerator_modeRateMatrix {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    (modeRateMatrix lam mu).IsMarkovGenerator := by
  refine Matrix.isMarkovGenerator_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_,
    modeRateMatrix_row_sum_eq_zero lam mu⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- The matrix exponential $t \mapsto \exp(t \cdot \mathrm{modeRateMatrix}(\lambda, \mu))$ forms a
canonical continuous-time Markov transition semigroup whenever $\lambda \ge 0$ and $\mu \ge 0$. -/
theorem isMatrixTransitionSemigroup_exp_modeRateMatrix {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 ≤ mu) :
    ProbabilityTheory.IsMatrixTransitionSemigroup
      (fun t : NNReal ↦ NormedSpace.exp ((t : ℝ) • modeRateMatrix lam mu)) :=
  (isMarkovGenerator_modeRateMatrix hlam hmu).isMatrixTransitionSemigroup_exp_smul

/-- `stationaryModeProb lam mu` is a canonical finite probability distribution on `Fin 2` whenever
$\lambda \ge 0$, $\mu \ge 0$, and $\lambda + \mu > 0$. -/
theorem isProbDist_stationaryModeProb {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hpos : 0 < lam + mu) : ProbabilityTheory.IsProbDist (stationaryModeProb lam mu) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨stationaryModeProb_nonneg hlam hmu, stationaryModeProb_sum_eq_one hpos.ne'⟩

/-- `stationaryModeProb lam mu` is invariant under the full continuous-time transition semigroup:
$\pi \exp(t Q) = \pi$ for every $t \in \mathbb{R}$. -/
theorem vecMul_stationaryModeProb_exp_modeRateMatrix (lam mu t : ℝ) :
    Matrix.vecMul (stationaryModeProb lam mu) (NormedSpace.exp (t • modeRateMatrix lam mu)) =
      stationaryModeProb lam mu :=
  Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero
    (vecMul_stationaryModeProb_modeRateMatrix lam mu) t

/-! ### Private Helpers for Boundary-Demand and Monotonicity Estimates -/

private theorem strictAntiOn_meanQueueFormula_capacity_local {r lam mu eta : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (heta₀ : 0 < eta) (heta₁ : eta < 1) :
    StrictAntiOn (fun f ↦ meanQueueFormula r lam mu f (eta * f))
      (Set.Ioi (minStableSaturation lam mu r eta)) := by
  have heta_den : 0 < eta * lam + mu := by positivity
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) ?_ fun x hx ↦ ?_
  · intro x hx
    rw [Set.mem_Ioi, minStableSaturation_def] at hx
    exact (hasDerivAt_meanQueueFormula_capacity hmu.ne' heta_den.ne'
      hx.ne').continuousAt.continuousWithinAt
  · rw [interior_Ioi, Set.mem_Ioi, minStableSaturation_def] at hx
    rw [(hasDerivAt_meanQueueFormula_capacity hmu.ne' heta_den.ne' hx.ne').deriv]
    exact deriv_meanQueueFormula_capacity_neg hlam hmu heta₀ heta₁ hx

private theorem sq_c₁_lt_of_isSaturationNashEquilibrium_of_eq
    {c₀ c₁ c₂ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlamBar : 0 < lamBar) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (heq : r = eta * fBar)
    (hNE : ∃ lamStar fStar,
      IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar) :
    c₁ ^ 2 < c₀ * c₂ / (mu ^ 2 * lamBar) := by
  obtain ⟨hstab, -, hc₁_le⟩ :=
    (exists_isSaturationNashEquilibrium_iff hc₀ hc₁ hc₂ hlamBar hmu hr heta₀ heta₁).mp hNE
  let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
  let fMin := minStableSaturation lamBar mu r eta
  have hfHat := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  have hfMin_pos : 0 < fMin := minStableSaturation_pos hlamBar.le hmu hr heta₀.le
  have hfHat_pos : 0 < fHat := hfMin_pos.trans hfHat.1
  have hsub_min : 0 < fHat - fMin := sub_pos.mpr hfHat.1
  have hsub_bar : 0 < fBar - fHat := sub_pos.mpr hfHat.2
  have heta_sub : 0 < 1 - eta := sub_pos.mpr heta₁
  have heta_den : 0 < eta * lamBar + mu := by positivity
  have hsum_pos : 0 < lamBar + mu := add_pos hlamBar hmu
  have hderiv0 := operatorSaturationDeriv_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  rw [operatorSaturationDeriv_def] at hderiv0
  have hpos_second : 0 < c₀ * (lamBar * eta * (1 - eta) / (mu * (eta * lamBar + mu))) := by
    positivity
  have hterm1_lt : c₀ * (lamBar * (lamBar + mu) * (1 - eta) ^ 2 * r ^ 2 /
      ((eta * lamBar + mu) ^ 3 * (fHat - fMin) ^ 2)) < c₂ / (fBar - fHat) ^ 2 := by
    change c₀ * (lamBar * (lamBar + mu) * (1 - eta) ^ 2 * r ^ 2 /
      ((eta * lamBar + mu) ^ 3 * (fHat - fMin) ^ 2) +
      lamBar * eta * (1 - eta) / (mu * (eta * lamBar + mu))) - c₂ / (fBar - fHat) ^ 2 = 0
      at hderiv0
    linarith
  have hratio_lt :
      ((1 - eta) * r * (fBar - fHat) / ((eta * lamBar + mu) * (fHat - fMin))) ^ 2 <
        c₂ * (eta * lamBar + mu) / (c₀ * lamBar * (lamBar + mu)) := by
    have hfac : 0 < c₀ * lamBar * (lamBar + mu) / (eta * lamBar + mu) := by positivity
    have hmul := mul_lt_mul_of_pos_right hterm1_lt (sq_pos_of_pos hsub_bar)
    have hmul2 := mul_lt_mul_of_pos_right hmul (inv_pos.mpr hfac)
    have hlhs : c₀ * (lamBar * (lamBar + mu) * (1 - eta) ^ 2 * r ^ 2 /
          ((eta * lamBar + mu) ^ 3 * (fHat - fMin) ^ 2)) * (fBar - fHat) ^ 2 *
          (c₀ * lamBar * (lamBar + mu) / (eta * lamBar + mu))⁻¹ =
        ((1 - eta) * r * (fBar - fHat) / ((eta * lamBar + mu) * (fHat - fMin))) ^ 2 := by
      field_simp [hc₀.ne', hlamBar.ne', hsum_pos.ne', heta_den.ne', hsub_min.ne']
    have hrhs : c₂ / (fBar - fHat) ^ 2 * (fBar - fHat) ^ 2 *
          (c₀ * lamBar * (lamBar + mu) / (eta * lamBar + mu))⁻¹ =
        c₂ * (eta * lamBar + mu) / (c₀ * lamBar * (lamBar + mu)) := by
      field_simp [hc₀.ne', hlamBar.ne', hsum_pos.ne', heta_den.ne', hsub_bar.ne']
    rwa [hlhs, hrhs] at hmul2
  have hfMin_eq : (eta * lamBar + mu) * fMin = (lamBar + mu) * r := by
    dsimp only [fMin]; rw [minStableSaturation_def, div_mul_eq_mul_div,
      mul_div_cancel₀ _ heta_den.ne']
  have hden_eq : lamBar * (r - eta * fHat) + mu * (r - fHat) =
    -(eta * lamBar + mu) * (fHat - fMin) := by
    linear_combination -hfMin_eq
  have hB_eq : c₀ * (eta * fHat - fHat) * (r - eta * fHat) /
        (mu * (lamBar * (r - eta * fHat) + mu * (r - fHat))) =
      c₀ * (1 - eta) * (eta * fHat) * (fBar - fHat) / (mu * (eta * lamBar +
        mu) * (fHat - fMin)) := by
    rw [hden_eq, heq]
    have h1 : mu * (-(eta * lamBar + mu) * (fHat - fMin)) =
        -(mu * (eta * lamBar + mu) * (fHat - fMin)) := by ring
    have h2 : c₀ * (eta * fHat - fHat) * (eta * fBar - eta * fHat) =
        -(c₀ * (1 - eta) * (eta * fHat) * (fBar - fHat)) := by ring
    rw [h1, h2, neg_div_neg_eq]
  have hB_lt : c₀ * (eta * fHat - fHat) * (r - eta * fHat) /
        (mu * (lamBar * (r - eta * fHat) + mu * (r - fHat))) <
      (c₀ / mu) * ((1 - eta) * r * (fBar - fHat) / ((eta * lamBar + mu) * (fHat - fMin))) := by
    rw [hB_eq]
    have hcore : 0 < c₀ * (1 - eta) * (fBar - fHat) / (mu * (eta * lamBar +
      mu) * (fHat - fMin)) := by
      positivity
    have heta_lt : eta * fHat < r := by rw [heq]; exact mul_lt_mul_of_pos_left hfHat.2 heta₀
    have hmul := mul_lt_mul_of_pos_right heta_lt hcore
    have hL : eta * fHat *
          (c₀ * (1 - eta) * (fBar - fHat) / (mu * (eta * lamBar + mu) * (fHat - fMin))) =
        c₀ * (1 - eta) * (eta * fHat) * (fBar - fHat) /
          (mu * (eta * lamBar + mu) * (fHat - fMin)) := by ring
    have hR : r * (c₀ * (1 - eta) * (fBar - fHat) / (mu * (eta * lamBar + mu) * (fHat - fMin))) =
        (c₀ / mu) * ((1 - eta) * r * (fBar - fHat) / ((eta * lamBar + mu) * (fHat - fMin))) := by
      field_simp [hmu.ne', heta_den.ne', hsub_min.ne']
    rwa [hL, hR] at hmul
  have hc₁_lt : c₁ < (c₀ / mu) *
      ((1 - eta) * r * (fBar - fHat) / ((eta * lamBar + mu) * (fHat - fMin))) :=
    lt_of_le_of_lt hc₁_le hB_lt
  have hsq_lt : c₁ ^ 2 < ((c₀ / mu) *
      ((1 - eta) * r * (fBar - fHat) / ((eta * lamBar + mu) * (fHat - fMin)))) ^ 2 :=
    pow_lt_pow_left₀ hc₁_lt hc₁.le (by norm_num)
  have hstep2 : ((c₀ / mu) *
      ((1 - eta) * r * (fBar - fHat) / ((eta * lamBar + mu) * (fHat - fMin)))) ^ 2 <
      (c₀ / mu) ^ 2 * (c₂ * (eta * lamBar + mu) / (c₀ * lamBar * (lamBar + mu))) := by
    rw [mul_pow]; exact mul_lt_mul_of_pos_left hratio_lt (sq_pos_of_pos (div_pos hc₀ hmu))
  have hfrac_lt : (eta * lamBar + mu) / (lamBar + mu) < 1 :=
    (div_lt_one hsum_pos).mpr (by nlinarith)
  have hstep3 : (c₀ / mu) ^ 2 * (c₂ * (eta * lamBar + mu) / (c₀ * lamBar * (lamBar + mu))) <
      c₀ * c₂ / (mu ^ 2 * lamBar) := by
    have hid : (c₀ / mu) ^ 2 * (c₂ * (eta * lamBar + mu) / (c₀ * lamBar * (lamBar + mu))) =
        (c₀ * c₂ / (mu ^ 2 * lamBar)) * ((eta * lamBar + mu) / (lamBar + mu)) := by
      field_simp [hc₀.ne', hmu.ne', hlamBar.ne', hsum_pos.ne']
    rw [hid]
    exact mul_lt_of_lt_one_right (by positivity) hfrac_lt
  exact hsq_lt.trans (hstep2.trans hstep3)

/-! ### High Attacker Budget Non-Existence -/

/-- In the saturation-rate security game, for any positive model parameters and $0 < \eta < 1$,
there exists a threshold $\lambda_{\max} > 0$ such that no pure-strategy Nash equilibrium exists
whenever $\bar{\lambda} \ge \lambda_{\max}$. -/
theorem exists_lamBar_not_exists_isSaturationNashEquilibrium {c₀ c₁ c₂ mu fBar r eta : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta)
    (heta₁ : eta < 1) :
    ∃ lamMax > 0, ∀ lamBar ≥ lamMax,
      ¬ ∃ lamStar fStar,
        IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar := by
  rcases lt_trichotomy r (eta * fBar) with hrlt | heq | hlt
  · have hdiv_lt : r / eta < fBar := (div_lt_iff₀ heta₀).mpr (by linarith)
    have hsub_pos : 0 < fBar - r / eta := sub_pos.mpr hdiv_lt
    let lamMax := max 1 (c₂ * mu ^ 2 / (c₀ * eta * (fBar - r / eta) ^ 2))
    refine ⟨lamMax, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun lamBar hlamBar ↦ ?_⟩
    have hlamBar_pos : 0 < lamBar := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans_le hlamBar
    have hge : c₂ * mu ^ 2 / (c₀ * eta * (fBar - r / eta) ^ 2) ≤ lamBar :=
      (le_max_right _ _).trans hlamBar
    have hden_pos : 0 < c₀ * eta * (fBar - r / eta) ^ 2 := by positivity
    have hmul : c₂ * mu ^ 2 ≤ lamBar * (c₀ * eta * (fBar - r / eta) ^ 2) :=
      (div_le_iff₀ hden_pos).mp hge
    have hc₂_le : c₂ ≤ c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 := by
      have hdiv := (le_div_iff₀ (sq_pos_of_pos hmu)).mpr hmul
      linarith [show lamBar * (c₀ * eta * (fBar - r / eta) ^ 2) / mu ^ 2 =
          c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2 by ring]
    exact not_exists_isSaturationNashEquilibrium_of_small_tech_cost hc₀ hc₁ hc₂ hlamBar_pos hmu hr
      heta₀ heta₁ hrlt hc₂_le
  · let lamMax := max 1 (c₀ * c₂ / (mu ^ 2 * c₁ ^ 2))
    refine ⟨lamMax, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun lamBar hlamBar hNE ↦ ?_⟩
    have hlamBar_pos : 0 < lamBar := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans_le hlamBar
    have hge : c₀ * c₂ / (mu ^ 2 * c₁ ^ 2) ≤ lamBar := (le_max_right _ _).trans hlamBar
    have hmul : c₀ * c₂ ≤ lamBar * (mu ^ 2 * c₁ ^ 2) :=
      (div_le_iff₀ (by positivity)).mp hge
    have hle : c₀ * c₂ / (mu ^ 2 * lamBar) ≤ c₁ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact not_lt_of_ge hle
      (sq_c₁_lt_of_isSaturationNashEquilibrium_of_eq hc₀ hc₁ hc₂ hlamBar_pos hmu hr heta₀ heta₁
        heq hNE)
  · let lamMax := max 1 (mu * (fBar - r) / (r - eta * fBar))
    refine ⟨lamMax, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun lamBar hlamBar hNE ↦ ?_⟩
    have hlamBar_pos : 0 < lamBar := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans_le hlamBar
    have hge : mu * (fBar - r) / (r - eta * fBar) ≤ lamBar := (le_max_right _ _).trans hlamBar
    have hmul : mu * (fBar - r) ≤ lamBar * (r - eta * fBar) :=
      (div_le_iff₀ (sub_pos.mpr hlt)).mp hge
    have hstab := ((exists_isSaturationNashEquilibrium_iff hc₀ hc₁ hc₂ hlamBar_pos hmu hr heta₀
      heta₁).mp hNE).1
    linarith

/-- In the recovery-rate security game, whenever jamming degrades capacity below inflow ($f' < r$),
there exists a threshold $\lambda_{\max} > 0$ such that no pure-strategy Nash equilibrium exists
whenever $\bar{\lambda} \ge \lambda_{\max}$. -/
theorem exists_lamBar_not_exists_isRecoveryNashEquilibrium {c₀ c₁ c₂' muBar r f f' : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂' : 0 < c₂') (hmuBar : 0 < muBar) (hr0 : 0 ≤ r)
    (hf'r : f' < r) :
    ∃ lamMax > 0, ∀ lamBar ≥ lamMax,
      ¬ ∃ lamStar muStar,
        IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar := by
  rcases le_or_gt f r with hfr | hrf
  · refine ⟨1, zero_lt_one, fun lamBar hlamBar hNE ↦ ?_⟩
    have hlamBar_pos : 0 < lamBar := zero_lt_one.trans_le hlamBar
    rcases (exists_isRecoveryNashEquilibrium_iff hc₀ hc₁ hc₂' hlamBar_pos hmuBar hr0).mp hNE with
      hu | hred | hexh
    · exact not_lt_of_ge hu.2 hf'r
    · exact not_lt_of_ge hfr hred.2.1
    · exact not_lt_of_ge hfr hexh.2.1
  · let lamMax := max 1 (muBar * (f - r) / (r - f'))
    refine ⟨lamMax, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun lamBar hlamBar hNE ↦ ?_⟩
    have hlamBar_pos : 0 < lamBar := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans_le hlamBar
    have hge : muBar * (f - r) / (r - f') ≤ lamBar := (le_max_right _ _).trans hlamBar
    have heq_quot : muBar * (r - f) / -(r - f') = muBar * (f - r) / (r - f') := by
      have hnum : muBar * (r - f) = -(muBar * (f - r)) := by ring
      rw [hnum, neg_div_neg_eq]
    rcases (exists_isRecoveryNashEquilibrium_iff hc₀ hc₁ hc₂' hlamBar_pos hmuBar hr0).mp hNE with
      hu | hred | hexh
    · exact not_lt_of_ge hu.2 hf'r
    · exact not_lt_of_ge (heq_quot ▸ hge) hred.2.2.1
    · exact not_lt_of_ge (heq_quot ▸ hge) hexh.2.2.1

/-! ### Complete Small-$c_2$ Dichotomy in Boundary and High-Demand Regimes -/

/-- In the boundary demand regime $r = \eta \bar{f}$, for any fixed attacking cost $c_1 > 0$,
there exists $c_{2,\max} > 0$ such that no pure-strategy Nash equilibrium exists whenever
$0 < c_2 < c_{2,\max}$. -/
theorem exists_c₂_bound_not_exists_isSaturationNashEquilibrium_of_eq
    {c₀ c₁ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlamBar : 0 < lamBar)
    (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1) (heq : r = eta * fBar) :
    ∃ c₂Max > 0, ∀ c₂, 0 < c₂ → c₂ < c₂Max →
      ¬ ∃ lamStar fStar,
        IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar := by
  let c₂Max := mu ^ 2 * lamBar * c₁ ^ 2 / c₀
  refine ⟨c₂Max, by positivity, fun c₂ hc₂ hc₂_lt hNE ↦ ?_⟩
  have hmul : c₀ * c₂ < mu ^ 2 * lamBar * c₁ ^ 2 := by
    have := (lt_div_iff₀ hc₀).mp hc₂_lt; linarith
  have hdiv : c₀ * c₂ / (mu ^ 2 * lamBar) < c₁ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  exact not_lt_of_ge hdiv.le
    (sq_c₁_lt_of_isSaturationNashEquilibrium_of_eq hc₀ hc₁ hc₂ hlamBar hmu hr heta₀ heta₁ heq hNE)

/-- In the high-demand regime $\eta \bar{f} < r$ under peak-attack stability, if the attacking
cost $c_1$ strictly exceeds the ceiling threshold $B(\bar{f})$, then there exists
$c_{2,\max} > 0$ such that no pure-strategy Nash equilibrium exists for $0 < c_2 < c_{2,\max}$. -/
theorem exists_c₂_bound_not_exists_isSaturationNashEquilibrium_of_lt
    {c₀ c₁ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀) (hlamBar : 0 < lamBar) (hmu : 0 < mu)
    (hfBar : 0 < fBar) (heta₀ : 0 < eta) (heta₁ : eta < 1) (hlt : eta * fBar < r)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hc₁_gt : c₀ * (eta * fBar - fBar) * (r - eta * fBar) /
      (mu * (lamBar * (r - eta * fBar) + mu * (r - fBar))) < c₁) :
    ∃ c₂Max > 0, ∀ c₂, 0 < c₂ → c₂ < c₂Max →
      ¬ ∃ lamStar fStar,
        IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar := by
  have hr : 0 < r := (mul_pos heta₀ hfBar).trans hlt
  let fMin := minStableSaturation lamBar mu r eta
  have hfMin_lt : fMin < fBar :=
    (minStableSaturation_lt_iff_stable hlamBar.le hmu heta₀.le).mpr hstab
  have heta_den : 0 < eta * lamBar + mu := by positivity
  have heta_sub : 0 < 1 - eta := sub_pos.mpr heta₁
  let B : ℝ → ℝ := fun f ↦ c₀ * meanQueueFormula r lamBar mu f (eta * f) / lamBar
  have hB_eq : ∀ f, c₀ * (eta * f - f) * (r - eta * f) /
      (mu * (lamBar * (r - eta * f) + mu * (r - f))) = B f := fun f ↦ by
    dsimp only [B]
    rw [eq_div_iff hlamBar.ne', meanQueueFormula_def, div_mul_div_comm, mul_div_assoc',
      ← mul_div_right_comm]
    congr 1; ring
  have hc₁_pos : 0 < c₁ := by
    have hB_pos : 0 < B fBar :=
      div_pos (mul_pos hc₀ (meanQueueFormula_pos hlamBar hmu hlt hstab)) hlamBar
    exact hB_pos.trans (by rwa [← hB_eq fBar])
  have hcont_q : ContinuousAt (fun f ↦ meanQueueFormula r lamBar mu f (eta * f)) fBar :=
    (hasDerivAt_meanQueueFormula_capacity hmu.ne' heta_den.ne'
      (by simpa [fMin, minStableSaturation_def] using hfMin_lt.ne')).continuousAt
  have hcont_B : ContinuousAt B fBar := (continuousAt_const.mul hcont_q).div_const lamBar
  have hB_bar_lt : B fBar < c₁ := by rwa [← hB_eq fBar]
  obtain ⟨f₁, hf₁_B, hf₁_Ioo⟩ :=
    ((hcont_B.continuousWithinAt.eventually (Iio_mem_nhds hB_bar_lt)).and
      (Ioo_mem_nhdsLT hfMin_lt)).exists
  have hsub_min : 0 < f₁ - fMin := sub_pos.mpr hf₁_Ioo.1
  have hsub_bar : 0 < fBar - f₁ := sub_pos.mpr hf₁_Ioo.2
  let Q₁ := c₀ * (lamBar * (lamBar + mu) * (1 - eta) ^ 2 * r ^ 2 /
      ((eta * lamBar + mu) ^ 3 * (f₁ - fMin) ^ 2) +
    lamBar * eta * (1 - eta) / (mu * (eta * lamBar + mu)))
  have hQ₁_pos : 0 < Q₁ := by positivity
  let c₂Max := Q₁ * (fBar - f₁) ^ 2
  refine ⟨c₂Max, mul_pos hQ₁_pos (sq_pos_of_pos hsub_bar), fun c₂ hc₂ hc₂_lt hNE ↦ ?_⟩
  let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
  have hfHat := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  have hd_f₁_pos : 0 < operatorSaturationDeriv c₀ c₂ r eta mu fBar lamBar f₁ := by
    rw [operatorSaturationDeriv_def]
    change 0 < Q₁ - c₂ / (fBar - f₁) ^ 2
    rwa [sub_pos, div_lt_iff₀ (sq_pos_of_pos hsub_bar)]
  have hf₁_lt_fHat : f₁ < fHat := by
    have hanti := strictAntiOn_operatorSaturationDeriv (c₀ := c₀) (c₂ := c₂) (r := r) (fBar := fBar)
      hc₀.le hc₂ hlamBar.le hmu heta₀.le
    have hz := operatorSaturationDeriv_optimalSaturation hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
    by_contra hge
    linarith [hanti.antitoneOn hfHat hf₁_Ioo (not_lt.mp hge)]
  have hq_lt := strictAntiOn_meanQueueFormula_capacity_local (r := r) hlamBar hmu heta₀ heta₁
    hf₁_Ioo.1 hfHat.1 hf₁_lt_fHat
  have hB_fHat_lt : B fHat < c₁ := by
    have hB_lt : B fHat < B f₁ :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hq_lt hc₀) hlamBar
    exact hB_lt.trans hf₁_B
  have hc₁_le := ((exists_isSaturationNashEquilibrium_iff hc₀ hc₁_pos hc₂ hlamBar hmu hr heta₀
    heta₁).mp hNE).2.2
  rw [hB_eq fHat] at hc₁_le
  exact not_lt_of_ge hc₁_le hB_fHat_lt

/-- In the high-demand regime $\eta \bar{f} < r$ under peak-attack stability, if $c_1$ does not
exceed the ceiling threshold $B(\bar{f})$, then a pure-strategy Nash equilibrium exists for every
technological cost $c_2 > 0$. -/
theorem exists_isSaturationNashEquilibrium_forall_c₂_of_le_ceiling
    {c₀ c₁ lamBar mu fBar r eta : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlamBar : 0 < lamBar)
    (hmu : 0 < mu) (hfBar : 0 < fBar) (heta₀ : 0 < eta) (heta₁ : eta < 1) (hlt : eta * fBar < r)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar))
    (hc₁_le : c₁ ≤ c₀ * (eta * fBar - fBar) * (r - eta * fBar) /
      (mu * (lamBar * (r - eta * fBar) + mu * (r - fBar)))) :
    ∀ c₂ > 0, ∃ lamStar fStar,
      IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar := by
  intro c₂ hc₂
  have hr : 0 < r := (mul_pos heta₀ hfBar).trans hlt
  let fHat := optimalSaturation c₀ c₂ lamBar mu fBar r eta
  have hfHat := optimalSaturation_mem_Ioo hc₀ hc₂ hlamBar hmu hr heta₀ heta₁ hstab
  have hfMin_lt := (minStableSaturation_lt_iff_stable hlamBar.le hmu heta₀.le).mpr hstab
  have hq_gt := strictAntiOn_meanQueueFormula_capacity_local (r := r) hlamBar hmu heta₀ heta₁
    hfHat.1 hfMin_lt hfHat.2
  have hc₁_q := (saturationAttackThreshold_iff_meanQueueFormula hlamBar).mp hc₁_le
  refine (exists_isSaturationNashEquilibrium_iff hc₀ hc₁ hc₂ hlamBar hmu hr heta₀ heta₁).mpr
    ⟨hstab, fun hgt ↦ absurd hgt (not_lt.mpr hlt.le),
      (saturationAttackThreshold_iff_meanQueueFormula hlamBar).mpr
        (hc₁_q.trans (mul_lt_mul_of_pos_left hq_gt hc₀).le)⟩

/-! ### Closed-Right-Endpoint Stationary-Point Non-Existence and Concrete Witnesses -/

/-- Absence of stationary points of `operatorSaturationFinite` across the half-closed interval
$(\mathrm{minStableSaturation}, \bar{f}]$ when $r < \eta \bar{f}$ and $c_2$ is at or below the
kink threshold. -/
theorem not_hasDerivAt_operatorSaturationFinite_zero_Ioc_of_le_threshold
    {c₀ c₂ lamBar mu fBar r eta f : ℝ} (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) (hlamBar : 0 < lamBar)
    (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) (hrlt : r < eta * fBar)
    (hc₂_le : c₂ ≤ c₀ * lamBar * eta / mu ^ 2 * (fBar - r / eta) ^ 2)
    (hf : f ∈ Set.Ioc (minStableSaturation lamBar mu r eta) fBar) :
    ¬ HasDerivAt (operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar) 0 f := by
  rcases eq_or_lt_of_le hf.2 with hEq | hf_lt
  · rw [hEq]
    intro hd
    let g := operatorSaturationFinite c₀ c₂ r eta mu fBar lamBar
    have hdiv_lt : r / eta < fBar := (div_lt_iff₀ heta₀).mpr (by linarith)
    have hgt_ev : ∀ᶠ x in nhdsWithin fBar (Set.Iio fBar), g fBar - 1 < g x :=
      hd.continuousAt.continuousWithinAt.eventually (Ioi_mem_nhds (by linarith))
    let K := max 1 (2 - g fBar)
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let δ := min (fBar - r / eta) (c₂ / K)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hdiv_lt) (div_pos hc₂ hK)
    obtain ⟨x, hx_gt, hx_Ioo⟩ :=
      (hgt_ev.and (Ioo_mem_nhdsLT (by linarith : fBar - δ < fBar))).exists
    have hx_gt_div : r / eta < x := by
      have := (by linarith [hx_Ioo.1] : fBar - x < δ).trans_le (min_le_left _ _); linarith
    have hx_sub_lt : fBar - x < c₂ / K :=
      (by linarith [hx_Ioo.1] : fBar - x < δ).trans_le (min_le_right _ _)
    have hcost_gt : K < c₂ / (fBar - x) := by
      rw [lt_div_iff₀ (sub_pos.mpr hx_Ioo.2)]; linarith [(lt_div_iff₀ hK).mp hx_sub_lt]
    have hgx_eq : g x = -(c₂ / (fBar - x)) := by
      dsimp only [g]
      rw [operatorSaturationFinite_of_ge (by linarith [(div_lt_iff₀ heta₀).mp hx_gt_div]), neg_div]
    linarith [le_max_right 1 (2 - g fBar)]
  · exact not_hasDerivAt_operatorSaturationFinite_zero_of_le_threshold hc₀ hc₂ hlamBar hmu hr
      heta₀ heta₁ hstab hrlt hc₂_le ⟨hf.1, hf_lt⟩

/-- Concrete low-$c_2$ benchmark witness on the half-closed interval $(3 / 8, 1]$ confirming no
stationary point exists anywhere in $(f_{\min}, \bar{f}]$. -/
theorem not_exists_stationary_point_Ioc_benchmark_low_tech_cost :
    ¬ ∃ f ∈ Set.Ioc (3 / 8 : ℝ) 1,
      HasDerivAt (operatorSaturationFinite 1 (1 / 32) (3 / 10) (2 / 5) (1 / 5) 1 (1 / 10)) 0 f := by
  rintro ⟨f, hf, hd⟩
  have hfMin : minStableSaturation (1 / 10) (1 / 5) (3 / 10) (2 / 5) = 3 / 8 := by
    rw [minStableSaturation_def]; norm_num
  rw [← hfMin] at hf
  exact not_hasDerivAt_operatorSaturationFinite_zero_Ioc_of_le_threshold (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf hd

/-- Exact stationary saturation capacity `optimalSaturation 1 (5/32) (1/10) (1/5) 1 (2/5) (2/5) =
3/4` in the boundary demand regime $r = \eta \bar{f} = 2 / 5$. -/
theorem optimalSaturation_benchmark_boundary_demand :
    optimalSaturation 1 (5 / 32) (1 / 10) (1 / 5) 1 (2 / 5) (2 / 5) = 3 / 4 := by
  have hmem : (3 / 4 : ℝ) ∈ Set.Ioo (minStableSaturation (1 / 10) (1 / 5) (2 / 5) (2 / 5)) 1 := by
    rw [minStableSaturation_def]; constructor <;> norm_num
  have hderiv : deriv (operatorSaturationReal 1 (5 / 32) (2 / 5) (2 / 5) (1 / 5) 1 (1 / 10))
      (3 / 4) = 0 := by
    rw [deriv_operatorSaturationReal (by norm_num) (by norm_num) hmem.1.ne' hmem.2.ne,
      operatorSaturationDeriv_def, minStableSaturation_def]; norm_num
  exact (eq_optimalSaturation_of_deriv_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmem hderiv).symm

/-- Concrete boundary-demand benchmark ($r = \eta \bar{f} = 2 / 5$, $c_2 = 5 / 32$, $c_1 = 1$):
the quotient denominator $-(r - \eta \bar{f})$ vanishes so the literal quotient inequality fails,
yet $(1 / 10, 3 / 4)$ is the unique pure-strategy Nash equilibrium. -/
theorem isSaturationNashEquilibrium_benchmark_boundary_demand :
    ((2 / 5 : ℝ) * 1 = 2 / 5) ∧ (-(2 / 5 - (2 / 5 : ℝ) * 1) = 0) ∧
    ¬ ((1 / 10 : ℝ) < (1 / 5) * (2 / 5 - 1) / -(2 / 5 - (2 / 5) * 1)) ∧
    IsSaturationNashEquilibrium 1 1 (5 / 32) (1 / 10) (1 / 5) 1 (2 / 5) (2 / 5) (1 / 10) (3 / 4) ∧
    (∀ lamStar fStar,
      IsSaturationNashEquilibrium 1 1 (5 / 32) (1 / 10) (1 / 5) 1 (2 / 5) (2 / 5) lamStar fStar ↔
        lamStar = 1 / 10 ∧ fStar = 3 / 4) := by
  have hchar : ∀ lamStar fStar,
      IsSaturationNashEquilibrium 1 1 (5 / 32) (1 / 10) (1 / 5) 1 (2 / 5) (2 / 5) lamStar fStar ↔
        lamStar = 1 / 10 ∧ fStar = 3 / 4 := fun lamStar fStar ↦ by
    rw [isSaturationNashEquilibrium_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    dsimp only; rw [optimalSaturation_benchmark_boundary_demand]
    exact ⟨fun h ↦ h.2.2.2,
      fun ⟨hl, hf⟩ ↦ ⟨by norm_num, fun hlt ↦ by norm_num at hlt, by norm_num, hl, hf⟩⟩
  exact ⟨by norm_num, by norm_num, by norm_num, (hchar (1 / 10) (3 / 4)).mpr ⟨rfl, rfl⟩, hchar⟩

/-- Concrete non-degenerate positive witness jointly satisfying two-step closed-loop safety spacing
(`isSafeSpacing_of_ref_headway`), strictly positive saturation capacity, and strict capacity
discounting $0 < \eta < 1$. -/
theorem exists_nontrivial_kinematics_and_discountRatio :
    ∃ (vBar ε δ δ' d β sRefPrev sPrev vPrev wPrev sRefCurr sCurr vCurr wCurr vCurrTwo : ℝ),
      0 < vBar ∧ 0 < ε ∧ 0 < δ ∧ δ < δ' ∧ 0 < d ∧ 0 < β ∧ 0 < vCurrTwo ∧
      |wPrev| ≤ ε ∧ |wCurr| ≤ ε ∧ vCurrTwo ≤ vBar ∧
      2 * ε * δ + d + β * vBar ≤ sRefPrev - sRefCurr ∧
      IsSafeSpacing d β
        (nextPosition (nextPosition sPrev vPrev δ)
          (nextVelocity vPrev (trackingControl sRefPrev sPrev vPrev δ) δ wPrev) δ)
        (nextPosition (nextPosition sCurr vCurr δ)
          (nextVelocity vCurr (trackingControl sRefCurr sCurr vCurr δ) δ wCurr) δ)
        vCurrTwo ∧
      0 < saturationCapacity vBar ε δ d β ∧
      0 < discountRatio vBar ε δ δ' d β ∧ discountRatio vBar ε δ δ' d β < 1 := by
  refine ⟨10, 1 / 2, 1, 2, 5, 1, 30, 15, 8, 1 / 4, 10, 0, 9, -(1 / 4), 9,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact isSafeSpacing_of_ref_headway (vBar := 10) (ε := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact saturationCapacity_pos (by norm_num) (by norm_num)
  · exact discountRatio_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact discountRatio_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end Papers.arxiv_2204_08187
