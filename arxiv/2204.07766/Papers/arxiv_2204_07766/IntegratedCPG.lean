module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proof translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_07766.BoundedOutputOscillatorDynamics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Integrated Central Pattern Generator & Multi-DOF Validations (`arXiv:2204.07766v1`, Sec. 7–8)

This module formalizes Section 7 and Section 8 of `arXiv:2204.07766v1`, together with an
intended-domain $n = 2$ joint
non-vacuity theorem for the programmable oscillator, bounded-output oscillator, and integrated CPG.

## Main declarations

* Section 7 (`sec:integratedCPG`):
  * `sat`, `sat_def`, `sat_eq_max_min`, `abs_sat_le_one`, `sat_eq_self_of_abs_le`,
    `sat_eq_one_of_one_le`, `sat_eq_neg_one_of_le_neg_one`: unit saturation function $\sat(x)$.
  * `hatSat`, `hatSat_def`, `hatSat_zero`, `hatSat_neg`, `abs_hatSat_lt_one`,
    `abs_hatSat_le_abs`, `strictMono_hatSat`, `continuous_hatSat`, `contDiffAt_hatSat_of_ne_zero`,
    `tendsto_hatSat_atTop`: smooth saturation approximation $\hat{\sat}(x, p) =
    x / (1 + |x|^p)^{1/p}$ and pointwise convergence $\lim_{p \to \infty} \hat{\sat}(x, p) =
    \sat(x)$.
  * `vecHatSat`, `icpgPsi`, `icpgPsi_wellDefined`, `tendsto_icpgPsi_atTop`,
    `icpg_feasible_outside_bmdvo_region_witness`: unconstrained well-posedness of the modified
    $\boldsymbol{\psi}$ map for any curve $\boldsymbol{f} \in \mathcal{Q}$ without requiring
    Eq. (17), together with an explicit $n = 1$ curve outside the Eq. (17) region where
    `icpgPsi` remains globally well-defined.
* Section 8.1 (Tempo Scaling & 7-DOF Kuka iiwa Parameters):
  * `timeScaledTraj`, `hasDerivAt_timeScaledTraj`, `timeScaledTraj_deriv`,
    `timeScaledTraj_secondDeriv`, `timeScaledTraj_preserves_constraints`,
    `timeScaledTraj_preserves_constraints_of_lt_div`: tempo-scaled reference trajectory
    $\boldsymbol{f}(\varphi) = \boldsymbol{f}_n(T\varphi / 10)$ and period bound preserving
    $\mathcal{Q}$.
  * `kukaB`, `kukaK`, `kukaD`, `kukaGamma`, `kukaYMin`, `kukaYMax`, `kukaDyMax`,
    `kuka_params_satisfy_A3`: 7-DOF Kuka iiwa rehabilitation parameters and verification of A3.
* Section 8.2 (Multi-Link ZMP, Constant-COM-Height Reduction & 7-Link Biped Parameters):
  * `totalMass`, `comPos`, `zmpX`, `hasDerivAt_comPos`, `secondDeriv_comPos`,
    `zmpX_exact_decomposition`, `zmpX_eq_linear_inverted_pendulum`: multi-link Zero Moment Point
    formula, exact vertical-acceleration and height-variation residual decomposition, and reduction
    to $g \, zmp_x = g \overline{x} - h \ddot{\overline{x}}$ at constant COM height.
  * `bipedLinkLengths`, `bipedLinkMasses`, `biped_totalMass_eq`, `bipedB`, `bipedK`, `bipedD`,
    `bipedGamma`, `bipedThetaMin`, `bipedThetaMax`, `bipedDThetaMax`, `biped_params_satisfy_A3`:
    7-link bipedal walking parameters from Table II and verification of A3.
* Intended-domain $n = 2$ non-vacuity:
  * `intended_domain_nonvacuity_oscillators`: explicit $n = 2$ planar circle with non-scalar
    diagonal gain matrices simultaneously satisfying A1.1–A1.3, A3.1–A3.3 (including strict
    Eq. (17)), regularity ($\boldsymbol{f}'(\varphi) \neq \mathbf{0}$), and `icpgPsi`
    well-posedness.

## Source correspondence

* Section 7, Eqs. (21)–(22): `sat`, `hatSat`, `vecHatSat`, `icpgPsi`,
  `icpgPsi_wellDefined`, `tendsto_icpgPsi_atTop`, `icpg_feasible_outside_bmdvo_region_witness`.
* Section 8.1, Eq. (23) & Kuka iiwa experiment: `timeScaledTraj`, `timeScaledTraj_deriv`,
  `timeScaledTraj_secondDeriv`, `timeScaledTraj_preserves_constraints_of_lt_div`, `kukaB`, `kukaK`,
  `kukaD`, `kukaGamma`, `kukaYMin`, `kukaYMax`, `kukaDyMax`, `kuka_params_satisfy_A3`.
* Section 8.2, Table II & Eqs. (24)–(25): `totalMass`, `comPos`, `zmpX`,
  `zmpX_exact_decomposition`, `zmpX_eq_linear_inverted_pendulum`, `bipedLinkLengths`,
  `bipedLinkMasses`, `biped_totalMass_eq`, `bipedB`, `bipedK`, `bipedD`, `bipedGamma`,
  `bipedThetaMin`, `bipedThetaMax`, `bipedDThetaMax`, `biped_params_satisfy_A3`.

## Formalization Notes

None in Sections 7–8. All results in this module are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

section IntegratedCPGSaturation

/-- Standard scalar unit saturation function $\sat(x) \in [-1, 1]$. -/
noncomputable def sat (x : ℝ) : ℝ :=
  if |x| ≤ 1 then x else if 0 ≤ x then 1 else -1

/-- Definitional equation for `sat`. -/
lemma sat_def (x : ℝ) :
    sat x = if |x| ≤ 1 then x else if 0 ≤ x then 1 else -1 := (rfl)

/-- Min-max characterization $\sat(x) = \max(-1, \min(1, x))$. -/
theorem sat_eq_max_min (x : ℝ) : sat x = max (-1) (min 1 x) := by
  rw [sat_def]
  split_ifs with h1 h2
  · obtain ⟨hlo, hhi⟩ := abs_le.mp h1
    rw [min_eq_right hhi, max_eq_right hlo]
  · have hx : 1 ≤ x := by
      by_contra hlt
      push Not at hlt
      exact h1 (abs_le.mpr ⟨by linarith, hlt.le⟩)
    rw [min_eq_left hx, max_eq_right (by norm_num)]
  · push Not at h2
    have hx : x ≤ -1 := by
      by_contra hgt
      push Not at hgt
      exact h1 (abs_le.mpr ⟨hgt.le, by linarith⟩)
    rw [min_eq_right (by linarith), max_eq_left hx]

/-- Unit bound $|\sat(x)| \le 1$ for all $x \in \mathbb{R}$. -/
theorem abs_sat_le_one (x : ℝ) : |sat x| ≤ 1 := by
  rw [sat_def]
  split_ifs with h1 h2
  · exact h1
  · norm_num
  · norm_num

/-- Identity $\sat(x) = x$ on $[-1, 1]$. -/
theorem sat_eq_self_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : sat x = x := by
  rw [sat_def, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]

/-- Upper saturation $\sat(x) = 1$ for $x \ge 1$. -/
theorem sat_eq_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : sat x = 1 := by
  rw [sat_eq_max_min, min_eq_left hx, max_eq_right (by norm_num)]

/-- Lower saturation $\sat(x) = -1$ for $x \le -1$. -/
theorem sat_eq_neg_one_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : sat x = -1 := by
  rw [sat_eq_max_min, min_eq_right (by linarith), max_eq_left hx]

private lemma one_add_abs_rpow_pos (x p : ℝ) : 0 < 1 + |x| ^ p := by
  have h : 0 ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
  linarith

/-- Smooth saturation approximation $\hat{\sat}(x, p) = x / (1 + |x|^p)^{1/p}$ (Eq. (22)). -/
noncomputable def hatSat (x p : ℝ) : ℝ :=
  x / (1 + |x| ^ p) ^ (1 / p)

/-- Definitional equation for `hatSat`. -/
lemma hatSat_def (x p : ℝ) : hatSat x p = x / (1 + |x| ^ p) ^ (1 / p) := (rfl)

@[simp]
lemma hatSat_zero (p : ℝ) : hatSat 0 p = 0 := by
  rw [hatSat_def, zero_div]

@[simp]
lemma hatSat_neg (x p : ℝ) : hatSat (-x) p = -hatSat x p := by
  rw [hatSat_def, hatSat_def, abs_neg, neg_div]

/-- Strict unit bound $|\hat{\sat}(x, p)| < 1$ for every $x \in \mathbb{R}$ and $p > 0$. -/
theorem abs_hatSat_lt_one (x : ℝ) {p : ℝ} (hp : 0 < p) : |hatSat x p| < 1 := by
  have hden_pos : 0 < (1 + |x| ^ p) ^ (1 / p) :=
    Real.rpow_pos_of_pos (one_add_abs_rpow_pos x p) (1 / p)
  rw [hatSat_def, abs_div, abs_of_pos hden_pos, div_lt_one hden_pos, one_div]
  conv_lhs => rw [← Real.rpow_rpow_inv (abs_nonneg x) hp.ne']
  exact Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg x) p)
    (lt_one_add (|x| ^ p)) (inv_pos.mpr hp)

/-- Magnitude bound $|\hat{\sat}(x, p)| \le |x|$ for every $x \in \mathbb{R}$ and $p > 0$. -/
theorem abs_hatSat_le_abs (x : ℝ) {p : ℝ} (hp : 0 < p) : |hatSat x p| ≤ |x| := by
  have hden_pos : 0 < (1 + |x| ^ p) ^ (1 / p) :=
    Real.rpow_pos_of_pos (one_add_abs_rpow_pos x p) (1 / p)
  have hden_ge : 1 ≤ (1 + |x| ^ p) ^ (1 / p) :=
    Real.one_le_rpow (by linarith [Real.rpow_nonneg (abs_nonneg x) p]) (by positivity)
  rw [hatSat_def, abs_div, abs_of_pos hden_pos]
  exact div_le_self (abs_nonneg x) hden_ge

private lemma hatSat_eq_rpow_of_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) :
    hatSat x p = (x ^ p / (1 + x ^ p)) ^ (1 / p) := by
  have h1 : 0 ≤ x ^ p := Real.rpow_nonneg hx p
  have h2 : 0 ≤ 1 + x ^ p := by linarith
  rw [hatSat_def, abs_of_nonneg hx, one_div]
  conv_lhs => arg 1; rw [← Real.rpow_rpow_inv hx hp]
  rw [← Real.div_rpow h1 h2 p⁻¹]

private lemma hatSat_strictMono_nonneg {p : ℝ} (hp : 0 < p) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) : hatSat x p < hatSat y p := by
  have hy : 0 ≤ y := hx.trans hxy.le
  rw [hatSat_eq_rpow_of_nonneg hx hp.ne', hatSat_eq_rpow_of_nonneg hy hp.ne']
  have hpow : x ^ p < y ^ p := Real.rpow_lt_rpow hx hxy hp
  have hx1 : 0 < 1 + x ^ p := by linarith [Real.rpow_nonneg hx p]
  have hy1 : 0 < 1 + y ^ p := by linarith [Real.rpow_nonneg hy p]
  have hfrac : x ^ p / (1 + x ^ p) < y ^ p / (1 + y ^ p) := by
    rw [← sub_pos, div_sub_div _ _ hy1.ne' hx1.ne']
    have hnum : y ^ p * (1 + x ^ p) - (1 + y ^ p) * x ^ p = y ^ p - x ^ p := by ring
    rw [hnum]
    exact div_pos (sub_pos.mpr hpow) (mul_pos hy1 hx1)
  exact Real.rpow_lt_rpow (div_nonneg (Real.rpow_nonneg hx p) hx1.le)
    hfrac (one_div_pos.mpr hp)

/-- Strict monotonicity of $x \mapsto \hat{\sat}(x, p)$ on $\mathbb{R}$ for every $p > 0$. -/
theorem strictMono_hatSat {p : ℝ} (hp : 0 < p) : StrictMono (fun x ↦ hatSat x p) := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · exact hatSat_strictMono_nonneg hp hx hxy
  · push Not at hx
    by_cases hy : 0 ≤ y
    · have hneg : hatSat x p < 0 := by
        rw [hatSat_def]
        exact div_neg_of_neg_of_pos hx
          (Real.rpow_pos_of_pos (one_add_abs_rpow_pos x p) (1 / p))
      have hnonneg : 0 ≤ hatSat y p := by
        rw [hatSat_def]
        exact div_nonneg hy
          (Real.rpow_pos_of_pos (one_add_abs_rpow_pos y p) (1 / p)).le
      linarith
    · push Not at hy
      have hlt := hatSat_strictMono_nonneg hp (by linarith : 0 ≤ -y) (by linarith : -y < -x)
      rw [hatSat_neg, hatSat_neg] at hlt
      linarith

/-- Continuity of $x \mapsto \hat{\sat}(x, p)$ on $\mathbb{R}$ for every $p > 0$. -/
@[continuity, fun_prop]
theorem continuous_hatSat {p : ℝ} (hp : 0 < p) : Continuous (fun x ↦ hatSat x p) := by
  simp_rw [hatSat_def]
  refine continuous_id.div
    ((continuous_const.add (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le)).rpow_const
      fun x ↦ Or.inl (one_add_abs_rpow_pos x p).ne')
    fun x ↦ (Real.rpow_pos_of_pos (one_add_abs_rpow_pos x p) (1 / p)).ne'

private lemma contDiffAt_hatSat_of_pos {p : ℝ} {x : ℝ} (hx : 0 < x) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (fun y ↦ hatSat y p) x := by
  let g : ℝ → ℝ := fun y ↦ y / Real.exp (Real.log (1 + Real.exp (Real.log y * p)) * (1 / p))
  have hg : ContDiffAt ℝ k g x := by
    have hlog1 : ContDiffAt ℝ k (fun y ↦ Real.log y) x :=
      (Real.contDiffAt_log (x := x)).mpr hx.ne'
    have hexp1 : ContDiffAt ℝ k (fun y ↦ 1 + Real.exp (Real.log y * p)) x :=
      contDiffAt_const.add (Real.contDiff_exp.contDiffAt.comp x (hlog1.mul contDiffAt_const))
    have hpos1 : 0 < 1 + Real.exp (Real.log x * p) := by positivity
    have hlog2 : ContDiffAt ℝ k (fun y ↦ Real.log (1 + Real.exp (Real.log y * p))) x :=
      hexp1.log hpos1.ne'
    have hexp2 : ContDiffAt ℝ k
        (fun y ↦ Real.exp (Real.log (1 + Real.exp (Real.log y * p)) * (1 / p))) x :=
      Real.contDiff_exp.contDiffAt.comp x (hlog2.mul contDiffAt_const)
    exact contDiffAt_id.div hexp2 (Real.exp_pos _).ne'
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have hy_pos : 0 < y := hy
  have h1 : 0 < 1 + y ^ p := by positivity
  simp only [g, hatSat_def, abs_of_pos hy_pos]
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos hy_pos]

/-- Smoothness ($\mathcal{C}^k$ for arbitrary $k \in \mathbb{N}_\infty^\omega$) of
$y \mapsto \hat{\sat}(y, p)$ away from $0$. -/
theorem contDiffAt_hatSat_of_ne_zero {p : ℝ} {x : ℝ} (hx : x ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (fun y ↦ hatSat y p) x := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hpos : ContDiffAt ℝ k (fun y ↦ hatSat y p) (-x) :=
      contDiffAt_hatSat_of_pos (neg_pos.mpr hx_neg)
    have heq : (fun y ↦ -hatSat (-y) p) = fun y ↦ hatSat y p := by
      ext y
      rw [hatSat_neg, neg_neg]
    rw [← heq]
    exact (hpos.comp x contDiffAt_id.neg).neg
  · exact contDiffAt_hatSat_of_pos hx_pos

private lemma tendsto_two_rpow_one_div :
    Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ (1 / p)) atTop (𝓝 1) := by
  have heq : (fun p : ℝ ↦ (2 : ℝ) ^ (1 / p)) =
      fun p : ℝ ↦ Real.exp (Real.log 2 * (1 / p)) := by
    ext p
    exact Real.rpow_def_of_pos zero_lt_two (1 / p)
  rw [heq, ← Real.exp_zero]
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  have hzero : (0 : ℝ) = Real.log 2 * 0 := by ring
  rw [hzero]
  exact (tendsto_const_nhds.div_atTop tendsto_id).const_mul (Real.log 2)

private lemma tendsto_one_add_rpow_one_div {u : ℝ → ℝ}
    (hu_nn : ∀ᶠ p in atTop, 0 ≤ u p) (hu_lim : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun p : ℝ ↦ (1 + u p) ^ (1 / p)) atTop (𝓝 1) := by
  have hu_le : ∀ᶠ p in atTop, u p ≤ 1 := hu_lim.eventually (ge_mem_nhds zero_lt_one)
  have hp_pos : ∀ᶠ p : ℝ in atTop, 0 < p := eventually_gt_atTop 0
  have hlo : ∀ᶠ p : ℝ in atTop, (1 : ℝ) ≤ (1 + u p) ^ (1 / p) := by
    filter_upwards [hu_nn, hp_pos] with p hnn hp
    exact Real.one_le_rpow (by linarith) (by positivity)
  have hhi : ∀ᶠ p : ℝ in atTop, (1 + u p) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p) := by
    filter_upwards [hu_nn, hu_le, hp_pos] with p hnn hle hp
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds tendsto_two_rpow_one_div hlo hhi

/-- Pointwise limit $\lim_{p \to \infty} \hat{\sat}(x, p) = \sat(x)$ for every
$x \in \mathbb{R}$. -/
theorem tendsto_hatSat_atTop (x : ℝ) :
    Tendsto (fun p : ℝ ↦ hatSat x p) atTop (𝓝 (sat x)) := by
  simp_rw [hatSat_def]
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · rw [sat_eq_self_of_abs_le hlt.le]
    have hpow_lim : Tendsto (fun p : ℝ ↦ |x| ^ p) atTop (𝓝 0) :=
      tendsto_rpow_atTop_of_base_lt_one |x| (by linarith [abs_nonneg x]) hlt
    have hden_lim : Tendsto (fun p : ℝ ↦ (1 + |x| ^ p) ^ (1 / p)) atTop (𝓝 1) :=
      tendsto_one_add_rpow_one_div
        (Eventually.of_forall fun p ↦ Real.rpow_nonneg (abs_nonneg x) p) hpow_lim
    have hlim := tendsto_const_nhds (x := x).div hden_lim one_ne_zero
    simpa only [Pi.div_def, div_one] using hlim
  · rw [sat_eq_self_of_abs_le heq.le]
    have hden_eq : (fun p : ℝ ↦ x / (1 + |x| ^ p) ^ (1 / p)) =
        fun p : ℝ ↦ x / (2 : ℝ) ^ (1 / p) := by
      ext p
      rw [heq, Real.one_rpow]
      norm_num
    rw [hden_eq]
    have hlim := tendsto_const_nhds (x := x).div tendsto_two_rpow_one_div one_ne_zero
    simpa only [Pi.div_def, div_one] using hlim
  · have hx_pos : 0 < |x| := by linarith
    have hx_ne : x ≠ 0 := abs_pos.mp hx_pos
    have hinv_pos : 0 < |x|⁻¹ := inv_pos.mpr hx_pos
    have hinv_lt : |x|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hpow_lim : Tendsto (fun p : ℝ ↦ |x| ^ (-p)) atTop (𝓝 0) := by
      have heq : (fun p : ℝ ↦ |x| ^ (-p)) = fun p : ℝ ↦ (|x|⁻¹) ^ p := by
        ext p
        rw [Real.rpow_neg (abs_nonneg x), ← Real.inv_rpow (abs_nonneg x)]
      rw [heq]
      exact tendsto_rpow_atTop_of_base_lt_one |x|⁻¹ (by linarith) hinv_lt
    have hsub_lim : Tendsto (fun p : ℝ ↦ (1 + |x| ^ (-p)) ^ (1 / p)) atTop (𝓝 1) :=
      tendsto_one_add_rpow_one_div
        (Eventually.of_forall fun p ↦ Real.rpow_nonneg (abs_nonneg x) (-p)) hpow_lim
    have hev : ∀ᶠ p : ℝ in atTop,
        (x / |x|) / (1 + |x| ^ (-p)) ^ (1 / p) = x / (1 + |x| ^ p) ^ (1 / p) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      have hfac : 1 + |x| ^ p = |x| ^ p * (1 + |x| ^ (-p)) := by
        rw [mul_add, mul_one, ← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero, add_comm]
      exact (by
        rw [hfac, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg x) p)
          (by linarith [Real.rpow_nonneg (abs_nonneg x) (-p)]), one_div,
          Real.rpow_rpow_inv (abs_nonneg x) hp.ne', div_mul_eq_div_div] :
        x / (1 + |x| ^ p) ^ (1 / p) = (x / |x|) / (1 + |x| ^ (-p)) ^ (1 / p)).symm
    have hlim_div : Tendsto (fun p : ℝ ↦ x / (1 + |x| ^ p) ^ (1 / p)) atTop (𝓝 (x / |x|)) := by
      refine Filter.Tendsto.congr' hev ?_
      have hlim := tendsto_const_nhds (x := x / |x|).div hsub_lim one_ne_zero
      simpa only [Pi.div_def, div_one] using hlim
    have hsat_eq : x / |x| = sat x := by
      rw [sat_def]
      split_ifs with h1 h0
      · exact (hgt.not_ge h1).elim
      · rw [abs_of_nonneg h0, div_self hx_ne]
      · push Not at h0
        rw [abs_of_neg h0, div_neg, div_self hx_ne]
    rwa [hsat_eq] at hlim_div

/-- Componentwise smooth saturation $\hat{\sat}(\boldsymbol{q}, p) \in \mathbb{R}^n$. -/
noncomputable def vecHatSat {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ hatSat (q i) p)

/-- Definitional equation for `vecHatSat`. -/
lemma vecHatSat_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    vecHatSat q p = WithLp.toLp 2 (fun i ↦ hatSat (q i) p) := (rfl)

@[simp]
lemma vecHatSat_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (p : ℝ) (i : Fin n) :
    vecHatSat q p i = hatSat (q i) p := (rfl)

/-- Integrated CPG auxiliary state target $\boldsymbol{\psi}(\boldsymbol{s}_1, \varphi) =
\tanh^{-1}\!\left(\hat{\sat}\!\left(J_{\boldsymbol{s}_1} J_{\boldsymbol{g}_p}^{-1}
\tanh(\boldsymbol{g}_v), p\right)\right)$ (Eq. (21)). -/
noncomputable def icpgPsi {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (p : ℝ) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  vecArtanh (vecHatSat (bmdvoPsiArg yMin yMax dyMax f s₁ φ) p)

/-- Definitional equation for `icpgPsi`. -/
lemma icpgPsi_def {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (p : ℝ) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    icpgPsi yMin yMax dyMax f p s₁ φ =
      vecArtanh (vecHatSat (bmdvoPsiArg yMin yMax dyMax f s₁ φ) p) := (rfl)

@[simp]
lemma icpgPsi_apply {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (p : ℝ) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
    (i : Fin n) :
    icpgPsi yMin yMax dyMax f p s₁ φ i =
      Real.artanh (hatSat (bmdvoPsiArg yMin yMax dyMax f s₁ φ i) p) := (rfl)

/-- Global well-posedness of `icpgPsi` for any curve $\boldsymbol{f} \in \mathcal{Q}$ (without
requiring Eq. (17)) and any $p > 0$: the $\tanh^{-1}$ argument lies strictly inside $(-1, 1)^n$,
$\tanh(\boldsymbol{\psi}) = \hat{\sat}(J_{\boldsymbol{s}_1} J_{\boldsymbol{g}_p}^{-1}
\tanh(\boldsymbol{g}_v), p)$, and $J_{\boldsymbol{\psi}}$ is positive definite everywhere. -/
theorem icpgPsi_wellDefined {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hfQ : IsCurveInQ yMin yMax dyMax f)
    {p : ℝ} (hp : 0 < p) :
    (∀ s₁ φ i, |vecHatSat (bmdvoPsiArg yMin yMax dyMax f s₁ φ) p i| < 1) ∧
      (∀ s₁ φ,
        vecTanh (icpgPsi yMin yMax dyMax f p s₁ φ) =
          vecHatSat (bmdvoPsiArg yMin yMax dyMax f s₁ φ) p) ∧
      (∀ s₁ φ, (bmdvoJacDiag dyMax (icpgPsi yMin yMax dyMax f p s₁ φ)).PosDef) := by
  have h1 : ∀ s₁ φ i, |vecHatSat (bmdvoPsiArg yMin yMax dyMax f s₁ φ) p i| < 1 :=
    fun s₁ φ i ↦ abs_hatSat_lt_one _ hp
  have h2 : ∀ s₁ φ,
      vecTanh (icpgPsi yMin yMax dyMax f p s₁ φ) =
        vecHatSat (bmdvoPsiArg yMin yMax dyMax f s₁ φ) p := fun s₁ φ ↦ by
    have hmat := bmdvoPsiArg_eq_matrix hy hdy hfQ s₁ φ
    rw [icpgPsi_def, hmat]
    exact vecTanh_vecArtanh fun i ↦ by
      rw [← hmat]
      exact h1 s₁ φ i
  refine ⟨h1, h2, fun s₁ φ ↦ bmdvoJacDiag_posDef hdy _⟩

/-- Convergence of the integrated CPG target map $\boldsymbol{\psi}(\boldsymbol{s}_1, \varphi)$
to `bmdvoPsi` as $p \to \infty$ whenever the argument lies strictly inside $(-1, 1)^n$. -/
theorem tendsto_icpgPsi_atTop {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
    (harg : ∀ i, |bmdvoPsiArg yMin yMax dyMax f s₁ φ i| < 1) :
    Tendsto (fun p : ℝ ↦ icpgPsi yMin yMax dyMax f p s₁ φ) atTop
      (𝓝 (bmdvoPsi yMin yMax dyMax f s₁ φ)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  change Tendsto
    (fun p : ℝ ↦ e (fun i ↦ Real.artanh (hatSat (bmdvoPsiArg yMin yMax dyMax f s₁ φ i) p)))
    atTop (𝓝 (e (fun i ↦ Real.artanh (bmdvoPsiArg yMin yMax dyMax f s₁ φ i))))
  refine e.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
  have hi := harg i
  have hcont : ContinuousAt Real.artanh (bmdvoPsiArg yMin yMax dyMax f s₁ φ i) :=
    ((hasDerivAt_id _).artanh (abs_lt.mp hi)).continuousAt
  have hsat : sat (bmdvoPsiArg yMin yMax dyMax f s₁ φ i) =
      bmdvoPsiArg yMin yMax dyMax f s₁ φ i :=
    sat_eq_self_of_abs_le hi.le
  have hlim := tendsto_hatSat_atTop (bmdvoPsiArg yMin yMax dyMax f s₁ φ i)
  rw [hsat] at hlim
  exact hcont.tendsto.comp hlim

/-- Explicit $n = 1$ curve $f(\varphi) = \frac{9}{10} \sin \varphi$ on $y_{\min} = -1,
y_{\max} = 1, \delta_{\dot{y}} = 1$ proving that `IsCurveInQ` holds globally and Eq. (17) fails
at $\varphi = \pi / 4$, while `icpgPsi` remains well-defined with positive-definite Jacobian
$J_{\boldsymbol{\psi}}$ for all $p > 0$, $s_1 \in \mathbb{R}^1$, and $\varphi \in \mathbb{R}$. -/
theorem icpg_feasible_outside_bmdvo_region_witness :
    ∃ (yMin yMax dyMax : EuclideanSpace ℝ (Fin 1)) (f : ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ i, yMin i < yMax i) ∧ (∀ i, 0 < dyMax i) ∧
        ContDiff ℝ ⊤ f ∧
        IsCurveInQ yMin yMax dyMax f ∧
        ¬ (bmdvoDeltaY yMin yMax 0 ^ 2 * |deriv f (Real.pi / 4) 0| ≤
            |bmdvoDeltaY yMin yMax 0 ^ 2 -
              (f (Real.pi / 4) 0 - bmdvoYAvg yMin yMax 0) ^ 2| * dyMax 0) ∧
        (∀ {p : ℝ}, 0 < p → ∀ (s₁ : EuclideanSpace ℝ (Fin 1)) (φ : ℝ),
          vecTanh (icpgPsi yMin yMax dyMax f p s₁ φ) =
            vecHatSat (bmdvoPsiArg yMin yMax dyMax f s₁ φ) p ∧
          (bmdvoJacDiag dyMax (icpgPsi yMin yMax dyMax f p s₁ φ)).PosDef) := by
  let yMin : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -1)
  let yMax : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let dyMax : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let f : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun φ ↦ WithLp.toLp 2 (fun _ ↦ (9 / 10 : ℝ) * Real.sin φ)
  have hy : ∀ i : Fin 1, yMin i < yMax i := fun _ ↦ by norm_num [yMin, yMax]
  have hdy : ∀ i : Fin 1, 0 < dyMax i := fun _ ↦ by norm_num [dyMax]
  have hderiv : ∀ φ : ℝ, deriv f φ = WithLp.toLp 2 (fun _ ↦ (9 / 10 : ℝ) * Real.cos φ) := by
    intro φ
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
    have hcoord : ∀ _ : Fin 1, HasDerivAt (fun u ↦ (9 / 10 : ℝ) * Real.sin u)
        ((9 / 10 : ℝ) * Real.cos φ) φ :=
      fun _ ↦ (Real.hasDerivAt_sin φ).const_mul (9 / 10 : ℝ)
    have hpi : HasDerivAt (fun u (_ : Fin 1) ↦ (9 / 10 : ℝ) * Real.sin u)
        (fun _ : Fin 1 ↦ (9 / 10 : ℝ) * Real.cos φ) φ := by
      rw [hasDerivAt_iff_tendsto_slope]
      exact tendsto_pi_nhds.mpr fun i ↦
        (hasDerivAt_iff_tendsto_slope.mp (hcoord i)).congr fun _ ↦ rfl
    exact (e.hasFDerivAt.comp_hasDerivAt φ hpi).deriv
  have hf_smooth : ContDiff ℝ ⊤ f := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
    change ContDiff ℝ ⊤ (fun φ ↦ e (fun _ : Fin 1 ↦ (9 / 10 : ℝ) * Real.sin φ))
    exact e.contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_const.mul Real.contDiff_sin)
  have hfQ : IsCurveInQ yMin yMax dyMax f := fun φ ↦ by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have habs : |(9 / 10 : ℝ) * Real.sin φ| < 1 := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        have h1 : (9 / 10 : ℝ) * |Real.sin φ| ≤ 9 / 10 :=
          mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one φ)
        linarith
      exact abs_lt.mp habs
    · rw [hderiv φ]
      change |(9 / 10 : ℝ) * Real.cos φ| < 1
      rw [abs_mul, abs_of_pos (by norm_num)]
      have h1 : (9 / 10 : ℝ) * |Real.cos φ| ≤ 9 / 10 :=
        mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one φ)
      linarith
  have hnot17 : ¬ (bmdvoDeltaY yMin yMax 0 ^ 2 * |deriv f (Real.pi / 4) 0| ≤
      |bmdvoDeltaY yMin yMax 0 ^ 2 -
        (f (Real.pi / 4) 0 - bmdvoYAvg yMin yMax 0) ^ 2| * dyMax 0) := by
    simp only [bmdvoDeltaY_apply, bmdvoYAvg_apply, yMin, yMax, dyMax, f, hderiv]
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrhs_eq : (1 / 2 * (1 - (-1 : ℝ))) ^ 2 -
        (9 / 10 * (Real.sqrt 2 / 2) - 1 / 2 * (1 + (-1 : ℝ))) ^ 2 = 119 / 200 := by
      have h1 : (9 / 10 * (Real.sqrt 2 / 2) - 1 / 2 * (1 + (-1 : ℝ))) ^ 2 = 81 / 200 := by
        calc (9 / 10 * (Real.sqrt 2 / 2) - 1 / 2 * (1 + (-1 : ℝ))) ^ 2
            = (81 / 400 : ℝ) * Real.sqrt 2 ^ 2 := by ring
          _ = 81 / 200 := by rw [hsqrt2_sq]; norm_num
      linarith
    rw [hrhs_eq, abs_of_pos (by norm_num), abs_of_pos (by positivity)]
    intro hle
    have hlhs_eq : (1 / 2 * (1 - (-1 : ℝ))) ^ 2 * (9 / 10 * (Real.sqrt 2 / 2)) =
        (9 / 20 : ℝ) * Real.sqrt 2 := by ring
    rw [hlhs_eq] at hle
    have hgt_sqrt : 119 / 90 < Real.sqrt 2 :=
      Real.lt_sqrt_of_sq_lt (by norm_num : (119 / 90 : ℝ) ^ 2 < 2)
    linarith
  refine ⟨yMin, yMax, dyMax, f, hy, hdy, hf_smooth, hfQ, hnot17, fun hp s₁ φ ↦ ?_⟩
  obtain ⟨_, h2, h3⟩ := icpgPsi_wellDefined hy hdy hfQ hp
  exact ⟨h2 s₁ φ, h3 s₁ φ⟩

end IntegratedCPGSaturation

section TempoScalingAndKuka

/-- Tempo-scaled desired trajectory $\boldsymbol{f}(\varphi) = \boldsymbol{f}_n(T\varphi / 10)$
for online period modulation from nominal period $10\,\mathrm{s}$ (Section 8.1, Eq. (23)). -/
noncomputable def timeScaledTraj {n : ℕ} (fₙ : ℝ → EuclideanSpace ℝ (Fin n)) (T φ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  fₙ (T * φ / 10)

/-- Definitional equation for `timeScaledTraj`. -/
lemma timeScaledTraj_def {n : ℕ} (fₙ : ℝ → EuclideanSpace ℝ (Fin n)) (T φ : ℝ) :
    timeScaledTraj fₙ T φ = fₙ (T * φ / 10) := (rfl)

@[simp]
lemma timeScaledTraj_apply {n : ℕ} (fₙ : ℝ → EuclideanSpace ℝ (Fin n)) (T φ : ℝ) (i : Fin n) :
    timeScaledTraj fₙ T φ i = fₙ (T * φ / 10) i := (rfl)

/-- Chain rule for `timeScaledTraj` at $\varphi$. -/
theorem hasDerivAt_timeScaledTraj {n : ℕ} {fₙ : ℝ → EuclideanSpace ℝ (Fin n)} {T φ : ℝ}
    (hfₙ : DifferentiableAt ℝ fₙ (T * φ / 10)) :
    HasDerivAt (timeScaledTraj fₙ T) ((T / 10) • deriv fₙ (T * φ / 10)) φ := by
  have hlin : HasDerivAt (fun u : ℝ ↦ T * u / 10) (T / 10) φ :=
    (((hasDerivAt_id φ).const_mul T).div_const 10).congr_deriv (by simp)
  exact hfₙ.hasDerivAt.scomp φ hlin

/-- First derivative $\boldsymbol{f}'(\varphi) = (T/10)\boldsymbol{f}_n'(T\varphi/10)$
(Eq. (23), second line). -/
theorem timeScaledTraj_deriv {n : ℕ} {fₙ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfₙ : Differentiable ℝ fₙ) (T φ : ℝ) :
    deriv (timeScaledTraj fₙ T) φ = (T / 10) • deriv fₙ (T * φ / 10) :=
  (hasDerivAt_timeScaledTraj (hfₙ (T * φ / 10))).deriv

/-- Second derivative $\boldsymbol{f}''(\varphi) = (T/10)^2 \boldsymbol{f}_n''(T\varphi/10)$
(Eq. (23), third line). -/
theorem timeScaledTraj_secondDeriv {n : ℕ} {fₙ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfₙ : ContDiff ℝ 2 fₙ) (T φ : ℝ) :
    deriv (deriv (timeScaledTraj fₙ T)) φ = (T / 10) ^ 2 • deriv (deriv fₙ) (T * φ / 10) := by
  have hf1 : Differentiable ℝ fₙ := hfₙ.differentiable (by decide)
  have hf2 : Differentiable ℝ (deriv fₙ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hfₙ).2.2.differentiable (by decide)
  have heq : deriv (timeScaledTraj fₙ T) = fun u ↦ (T / 10) • deriv fₙ (T * u / 10) :=
    funext fun u ↦ timeScaledTraj_deriv hf1 T u
  rw [heq]
  have hlin : HasDerivAt (fun u : ℝ ↦ T * u / 10) (T / 10) φ :=
    (((hasDerivAt_id φ).const_mul T).div_const 10).congr_deriv (by simp)
  have hd : HasDerivAt (fun u ↦ (T / 10) • deriv fₙ (T * u / 10))
      ((T / 10) • ((T / 10) • deriv (deriv fₙ) (T * φ / 10))) φ :=
    ((hf2 (T * φ / 10)).hasDerivAt.scomp φ hlin).const_smul (T / 10)
  rw [hd.deriv, smul_smul, ← sq]

/-- Pointwise velocity-bound criterion ensuring `IsCurveInQ` for `timeScaledTraj`. -/
theorem timeScaledTraj_preserves_constraints {n : ℕ}
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    {fₙ : ℝ → EuclideanSpace ℝ (Fin n)} (hfₙ : Differentiable ℝ fₙ)
    {T : ℝ} (hT : 0 < T)
    (hy_bd : ∀ τ i, yMin i < fₙ τ i ∧ fₙ τ i < yMax i)
    (hdy_bd : ∀ τ i, (T / 10) * |deriv fₙ τ i| < dyMax i) :
    IsCurveInQ yMin yMax dyMax (timeScaledTraj fₙ T) := by
  intro φ
  refine ⟨fun i ↦ hy_bd (T * φ / 10) i, fun i ↦ ?_⟩
  rw [timeScaledTraj_deriv hfₙ T φ, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (div_pos hT (by norm_num))]
  exact hdy_bd (T * φ / 10) i

/-- Period bound $T < \frac{10\,\delta_{\dot{y},\min}}{M_{\mathrm{vel}}}$ ensuring
`IsCurveInQ yMin yMax dyMax (timeScaledTraj fₙ T)` (Section 8.1). -/
theorem timeScaledTraj_preserves_constraints_of_lt_div {n : ℕ}
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    {fₙ : ℝ → EuclideanSpace ℝ (Fin n)} (hfₙ : Differentiable ℝ fₙ)
    (hy_bd : ∀ τ i, yMin i < fₙ τ i ∧ fₙ τ i < yMax i)
    {M_vel dyMin T : ℝ}
    (hvel : ∀ τ i, |deriv fₙ τ i| ≤ M_vel)
    (hdy_min : ∀ i, dyMin ≤ dyMax i)
    (hT : 0 < T) (hM : 0 < M_vel) (hT_lt : T < 10 * dyMin / M_vel) :
    IsCurveInQ yMin yMax dyMax (timeScaledTraj fₙ T) := by
  refine timeScaledTraj_preserves_constraints hfₙ hT hy_bd fun τ i ↦ ?_
  have hTM : T * M_vel < 10 * dyMin := (lt_div_iff₀ hM).mp hT_lt
  have h1 : (T / 10) * |deriv fₙ τ i| ≤ (T / 10) * M_vel :=
    mul_le_mul_of_nonneg_left (hvel τ i) (div_pos hT (by norm_num)).le
  have h2 : (T / 10) * M_vel < dyMin := by linarith
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (hdy_min i))

private lemma smul_one_isDiag {n : ℕ} (c : ℝ) :
    ((c : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsDiag := by
  intro i j hij
  simp [hij]

private lemma smul_one_posDef {n : ℕ} {c : ℝ} (hc : 0 < c) :
    ((c : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have heq : (c : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      diagVec (WithLp.toLp 2 fun _ ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [heq]
  exact diagVec_posDef fun _ ↦ hc

private lemma smul_one_inv {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    ((c : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (c⁻¹ : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul]

/-- Kuka iiwa damping gain matrix $B = 15 I_7$ (Section 8.1). -/
noncomputable def kukaB : Matrix (Fin 7) (Fin 7) ℝ := (15 : ℝ) • 1

/-- Definitional equation for `kukaB`. -/
lemma kukaB_def : kukaB = (15 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := (rfl)

@[simp]
lemma kukaB_apply (i j : Fin 7) : kukaB i j = if i = j then 15 else 0 := by
  rw [kukaB_def]
  by_cases hij : i = j <;> simp [hij]

/-- Kuka iiwa stiffness gain matrix $K = 10 I_7$ (Section 8.1). -/
noncomputable def kukaK : Matrix (Fin 7) (Fin 7) ℝ := (10 : ℝ) • 1

/-- Definitional equation for `kukaK`. -/
lemma kukaK_def : kukaK = (10 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := (rfl)

@[simp]
lemma kukaK_apply (i j : Fin 7) : kukaK i j = if i = j then 10 else 0 := by
  rw [kukaK_def]
  by_cases hij : i = j <;> simp [hij]

/-- Kuka iiwa velocity-feedback gain matrix $D = 25 I_7$ (Section 8.1). -/
noncomputable def kukaD : Matrix (Fin 7) (Fin 7) ℝ := (25 : ℝ) • 1

/-- Definitional equation for `kukaD`. -/
lemma kukaD_def : kukaD = (25 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := (rfl)

@[simp]
lemma kukaD_apply (i j : Fin 7) : kukaD i j = if i = j then 25 else 0 := by
  rw [kukaD_def]
  by_cases hij : i = j <;> simp [hij]

/-- Kuka iiwa phase-coupling gain $\gamma = 10$ (Section 8.1). -/
def kukaGamma : ℝ := 10

/-- Definitional equation for `kukaGamma`. -/
lemma kukaGamma_def : kukaGamma = 10 := (rfl)

/-- Kuka iiwa joint position lower limits in radians: $-170^\circ$ for joints $1, 3, 5, 7$
(indices $0, 2, 4, 6$) and $-120^\circ$ for joints $2, 4, 6$ (indices $1, 3, 5$). -/
noncomputable def kukaYMin : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 (fun i : Fin 7 ↦
    if i.1 % 2 = 0 then -(170 * Real.pi / 180) else -(120 * Real.pi / 180))

/-- Definitional equation for `kukaYMin`. -/
lemma kukaYMin_def :
    kukaYMin = WithLp.toLp 2 (fun i : Fin 7 ↦
      if i.1 % 2 = 0 then -(170 * Real.pi / 180) else -(120 * Real.pi / 180)) := (rfl)

@[simp]
lemma kukaYMin_apply (i : Fin 7) :
    kukaYMin i = if i.1 % 2 = 0 then -(170 * Real.pi / 180) else -(120 * Real.pi / 180) := (rfl)

/-- Kuka iiwa joint position upper limits in radians: $+170^\circ$ for joints $1, 3, 5, 7$
(indices $0, 2, 4, 6$) and $+120^\circ$ for joints $2, 4, 6$ (indices $1, 3, 5$). -/
noncomputable def kukaYMax : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 (fun i : Fin 7 ↦
    if i.1 % 2 = 0 then 170 * Real.pi / 180 else 120 * Real.pi / 180)

/-- Definitional equation for `kukaYMax`. -/
lemma kukaYMax_def :
    kukaYMax = WithLp.toLp 2 (fun i : Fin 7 ↦
      if i.1 % 2 = 0 then 170 * Real.pi / 180 else 120 * Real.pi / 180) := (rfl)

@[simp]
lemma kukaYMax_apply (i : Fin 7) :
    kukaYMax i = if i.1 % 2 = 0 then 170 * Real.pi / 180 else 120 * Real.pi / 180 := (rfl)

/-- Kuka iiwa joint velocity limits $40^\circ/\mathrm{s}$ in radians/s (Section 8.1). -/
noncomputable def kukaDyMax : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 (fun _ : Fin 7 ↦ 40 * Real.pi / 180)

/-- Definitional equation for `kukaDyMax`. -/
lemma kukaDyMax_def :
    kukaDyMax = WithLp.toLp 2 (fun _ : Fin 7 ↦ 40 * Real.pi / 180) := (rfl)

@[simp]
lemma kukaDyMax_apply (i : Fin 7) : kukaDyMax i = 40 * Real.pi / 180 := (rfl)

/-- Verification that the 7-DOF Kuka iiwa gain matrices and joint limits satisfy all
parameter assumptions of A3 (`PosDef`, `IsDiag`, $K B^{-1} D - B \succ 0$, $\gamma \ge 0$,
and strict box positivity). -/
theorem kuka_params_satisfy_A3 :
    kukaB.PosDef ∧ kukaK.PosDef ∧ kukaD.PosDef ∧
      kukaB.IsDiag ∧ kukaK.IsDiag ∧ kukaD.IsDiag ∧
      (kukaK * kukaB⁻¹ * kukaD - kukaB).PosDef ∧
      0 ≤ kukaGamma ∧
      (∀ i, kukaYMin i < kukaYMax i) ∧
      (∀ i, 0 < kukaDyMax i) := by
  have hB_pd : kukaB.PosDef := smul_one_posDef (by norm_num)
  have hK_pd : kukaK.PosDef := smul_one_posDef (by norm_num)
  have hD_pd : kukaD.PosDef := smul_one_posDef (by norm_num)
  have hB_diag : kukaB.IsDiag := smul_one_isDiag 15
  have hK_diag : kukaK.IsDiag := smul_one_isDiag 10
  have hD_diag : kukaD.IsDiag := smul_one_isDiag 25
  have hschur_eq : kukaK * kukaB⁻¹ * kukaD - kukaB =
      (5 / 3 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
    rw [kukaK_def, kukaB_def, kukaD_def, smul_one_inv (by norm_num)]
    ext i j
    by_cases hij : i = j <;> simp [hij]
    norm_num
  have hschur_pd : (kukaK * kukaB⁻¹ * kukaD - kukaB).PosDef := by
    rw [hschur_eq]
    exact smul_one_posDef (by norm_num)
  have hγ : 0 ≤ kukaGamma := by rw [kukaGamma_def]; norm_num
  have hy : ∀ i : Fin 7, kukaYMin i < kukaYMax i := fun i ↦ by
    simp only [kukaYMin_apply, kukaYMax_apply]
    split_ifs <;> linarith [Real.pi_pos]
  have hdy : ∀ i : Fin 7, 0 < kukaDyMax i := fun i ↦ by
    simp only [kukaDyMax_apply]
    positivity
  exact ⟨hB_pd, hK_pd, hD_pd, hB_diag, hK_diag, hD_diag, hschur_pd, hγ, hy, hdy⟩

end TempoScalingAndKuka

section ZMPAndSevenLinkBiped

/-- Total mass $M = \sum_{i=1}^N m_i$ of an $N$-link multibody system. -/
def totalMass {N : ℕ} (m : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, m i

/-- Definitional equation for `totalMass`. -/
lemma totalMass_def {N : ℕ} (m : Fin N → ℝ) : totalMass m = ∑ i : Fin N, m i := (rfl)

/-- Center-of-mass coordinate $\overline{q}(t) = \frac{1}{M} \sum_{i=1}^N m_i q_i(t)$. -/
noncomputable def comPos {N : ℕ} (m : Fin N → ℝ) (coord : ℝ → Fin N → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin N, m i * coord t i) / totalMass m

/-- Definitional equation for `comPos`. -/
lemma comPos_def {N : ℕ} (m : Fin N → ℝ) (coord : ℝ → Fin N → ℝ) (t : ℝ) :
    comPos m coord t = (∑ i : Fin N, m i * coord t i) / totalMass m := (rfl)

/-- Multi-link Zero Moment Point in the sagittal walking direction (Section 8.2, Eq. (24)):
$$zmp_x(t) = \frac{\sum_{i=1}^N m_i \left((\ddot{\overline{y}}_i(t) + g)\overline{x}_i(t) -
\ddot{\overline{x}}_i(t)\overline{y}_i(t)\right)}{\sum_{i=1}^N m_i (\ddot{\overline{y}}_i(t) +
g)}.$$ -/
noncomputable def zmpX {N : ℕ} (m : Fin N → ℝ) (x y : ℝ → Fin N → ℝ) (g t : ℝ) : ℝ :=
  (∑ i : Fin N, m i *
    ((deriv (deriv (fun u ↦ y u i)) t + g) * x t i -
      deriv (deriv (fun u ↦ x u i)) t * y t i)) /
    (∑ i : Fin N, m i * (deriv (deriv (fun u ↦ y u i)) t + g))

/-- Definitional equation for `zmpX`. -/
lemma zmpX_def {N : ℕ} (m : Fin N → ℝ) (x y : ℝ → Fin N → ℝ) (g t : ℝ) :
    zmpX m x y g t =
      (∑ i : Fin N, m i *
        ((deriv (deriv (fun u ↦ y u i)) t + g) * x t i -
          deriv (deriv (fun u ↦ x u i)) t * y t i)) /
        (∑ i : Fin N, m i * (deriv (deriv (fun u ↦ y u i)) t + g)) := (rfl)

/-- First time derivative of the center-of-mass coordinate `comPos`. -/
theorem hasDerivAt_comPos {N : ℕ} (m : Fin N → ℝ) (coord : ℝ → Fin N → ℝ) {t : ℝ}
    (hcoord : ∀ i : Fin N, DifferentiableAt ℝ (fun u ↦ coord u i) t) :
    HasDerivAt (comPos m coord)
      ((∑ i : Fin N, m i * deriv (fun u ↦ coord u i) t) / totalMass m) t := by
  have hsum : HasDerivAt (fun u ↦ ∑ i : Fin N, m i * coord u i)
      (∑ i : Fin N, m i * deriv (fun u ↦ coord u i) t) t := by
    have hfun : (fun u ↦ ∑ i : Fin N, m i * coord u i) =
        ∑ i : Fin N, (fun u ↦ m i * coord u i) := by
      ext u
      simp
    rw [hfun]
    exact HasDerivAt.sum fun i _ ↦ (hcoord i).hasDerivAt.const_mul (m i)
  have heq : comPos m coord = fun u ↦ (∑ i : Fin N, m i * coord u i) / totalMass m :=
    funext (comPos_def m coord)
  rw [heq]
  exact hsum.div_const (totalMass m)

/-- Second time derivative $\ddot{\overline{q}}(t) =
\frac{1}{M}\sum_{i=1}^N m_i \ddot{q}_i(t)$ of the center-of-mass coordinate. -/
theorem secondDeriv_comPos {N : ℕ} (m : Fin N → ℝ) (coord : ℝ → Fin N → ℝ)
    (hcoord : ∀ i : Fin N, ContDiff ℝ 2 (fun u ↦ coord u i)) (t : ℝ) :
    deriv (deriv (comPos m coord)) t =
      (∑ i : Fin N, m i * deriv (deriv (fun u ↦ coord u i)) t) / totalMass m := by
  have hd1 : ∀ u i, DifferentiableAt ℝ (fun r ↦ coord r i) u :=
    fun u i ↦ (hcoord i).differentiable (by decide) u
  have hd2 : ∀ i, DifferentiableAt ℝ (fun u ↦ deriv (fun r ↦ coord r i) u) t :=
    fun i ↦ ((contDiff_succ_iff_deriv (n := 1)).mp (hcoord i)).2.2.differentiable (by decide) t
  have heq : deriv (comPos m coord) =
      fun u ↦ (∑ i : Fin N, m i * deriv (fun r ↦ coord r i) u) / totalMass m :=
    funext fun u ↦ (hasDerivAt_comPos m coord (hd1 u)).deriv
  rw [heq]
  have hsum : HasDerivAt (fun u ↦ ∑ i : Fin N, m i * deriv (fun r ↦ coord r i) u)
      (∑ i : Fin N, m i * deriv (deriv (fun r ↦ coord r i)) t) t := by
    have hfun : (fun u ↦ ∑ i : Fin N, m i * deriv (fun r ↦ coord r i) u) =
        ∑ i : Fin N, (fun u ↦ m i * deriv (fun r ↦ coord r i) u) := by
      ext u
      simp
    rw [hfun]
    exact HasDerivAt.sum fun i _ ↦ (hd2 i).hasDerivAt.const_mul (m i)
  exact (hsum.div_const (totalMass m)).deriv

/-- Exact multi-link ZMP decomposition when the total COM height $\overline{y}(t) = h$ is
constant in time:
$$g \, zmp_x(t) = g\overline{x}(t) - h\ddot{\overline{x}}(t) +
\frac{1}{M}\sum_{i=1}^N m_i \left(\ddot{\overline{y}}_i(t)\overline{x}_i(t) -
\ddot{\overline{x}}_i(t)(\overline{y}_i(t) - h)\right),$$
exposing the exact vertical-acceleration and height-variation residual. -/
theorem zmpX_exact_decomposition {N : ℕ} (m : Fin N → ℝ) (x y : ℝ → Fin N → ℝ)
    (g h : ℝ) (hm : totalMass m ≠ 0) (hg : g ≠ 0)
    (hx : ∀ i : Fin N, ContDiff ℝ 2 (fun u ↦ x u i))
    (hy : ∀ i : Fin N, ContDiff ℝ 2 (fun u ↦ y u i))
    (hcomY : ∀ u, comPos m y u = h) (t : ℝ) :
    g * zmpX m x y g t =
      g * comPos m x t - h * deriv (deriv (comPos m x)) t +
        (∑ i : Fin N, m i *
          (deriv (deriv (fun u ↦ y u i)) t * x t i -
            deriv (deriv (fun u ↦ x u i)) t * (y t i - h))) / totalMass m := by
  have hy_sec : (∑ i : Fin N, m i * deriv (deriv (fun u ↦ y u i)) t) = 0 := by
    have h2 := secondDeriv_comPos m y hy t
    have hconst : deriv (deriv (comPos m y)) t = 0 := by
      have heq : comPos m y = fun _ ↦ h := funext hcomY
      rw [heq]
      simp
    rw [hconst] at h2
    exact (div_eq_zero_iff.mp h2.symm).resolve_right hm
  have hden : (∑ i : Fin N, m i * (deriv (deriv (fun u ↦ y u i)) t + g)) =
      g * totalMass m := by
    calc (∑ i : Fin N, m i * (deriv (deriv (fun u ↦ y u i)) t + g))
        = (∑ i : Fin N, m i * deriv (deriv (fun u ↦ y u i)) t) +
            (∑ i : Fin N, m i) * g := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ = g * totalMass m := by rw [hy_sec, totalMass_def]; ring
  have hx_sum : (∑ i : Fin N, m i * x t i) = totalMass m * comPos m x t := by
    rw [comPos_def, mul_div_cancel₀ _ hm]
  have hx_sec : (∑ i : Fin N, m i * deriv (deriv (fun u ↦ x u i)) t) =
      totalMass m * deriv (deriv (comPos m x)) t := by
    rw [secondDeriv_comPos m x hx t, mul_div_cancel₀ _ hm]
  have hnum : (∑ i : Fin N, m i *
      ((deriv (deriv (fun u ↦ y u i)) t + g) * x t i -
        deriv (deriv (fun u ↦ x u i)) t * y t i)) =
      totalMass m * (g * comPos m x t - h * deriv (deriv (comPos m x)) t) +
        (∑ i : Fin N, m i *
          (deriv (deriv (fun u ↦ y u i)) t * x t i -
            deriv (deriv (fun u ↦ x u i)) t * (y t i - h))) := by
    have hsplit : ∀ i : Fin N,
        m i * ((deriv (deriv (fun u ↦ y u i)) t + g) * x t i -
          deriv (deriv (fun u ↦ x u i)) t * y t i) =
        g * (m i * x t i) - h * (m i * deriv (deriv (fun u ↦ x u i)) t) +
          m i * (deriv (deriv (fun u ↦ y u i)) t * x t i -
            deriv (deriv (fun u ↦ x u i)) t * (y t i - h)) := fun i ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hx_sum, hx_sec]
    ring
  rw [zmpX_def, hnum, hden]
  field_simp [hm, hg]

/-- Constant-COM-height Linear Inverted Pendulum Model (LIPM) reduction: when all link COM
heights satisfy $\overline{y}_i(t) = h$, Eq. (24) reduces to the exact identity
$g \, zmp_x(t) = g \overline{x}(t) - h \ddot{\overline{x}}(t)$ (Section 8.2, Eq. (25)). -/
theorem zmpX_eq_linear_inverted_pendulum {N : ℕ} (m : Fin N → ℝ) (x y : ℝ → Fin N → ℝ)
    (g h : ℝ) (hm : totalMass m ≠ 0) (hg : g ≠ 0)
    (hx : ∀ i : Fin N, ContDiff ℝ 2 (fun u ↦ x u i))
    (hy : ∀ u i, y u i = h) (t : ℝ) :
    g * zmpX m x y g t = g * comPos m x t - h * deriv (deriv (comPos m x)) t := by
  have hy_smooth : ∀ i : Fin N, ContDiff ℝ 2 (fun u ↦ y u i) := fun i ↦ by
    have heq : (fun u ↦ y u i) = fun _ ↦ h := funext fun u ↦ hy u i
    rw [heq]
    exact contDiff_const
  have hcomY : ∀ u, comPos m y u = h := fun u ↦ by
    rw [comPos_def]
    simp_rw [hy u, ← Finset.sum_mul, ← totalMass_def, mul_div_cancel_left₀ h hm]
  have hdecomp := zmpX_exact_decomposition m x y g h hm hg hx hy_smooth hcomY t
  have hres : (∑ i : Fin N, m i *
      (deriv (deriv (fun u ↦ y u i)) t * x t i -
        deriv (deriv (fun u ↦ x u i)) t * (y t i - h))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have heq : (fun u ↦ y u i) = fun _ ↦ h := funext fun u ↦ hy u i
    rw [heq, hy t i]
    simp
  rw [hdecomp, hres, zero_div, add_zero]

/-- Physical link lengths (in cm) of the 7-link biped from Table II
($l_1, l_2, l_3, l_4, l_0, b_1 + b_2$). -/
noncomputable def bipedLinkLengths (i : Fin 6) : ℝ :=
  ![44.28, 44.1, 44.28, 44.1, 84.6, 30.5] i

/-- Definitional equation for `bipedLinkLengths`. -/
lemma bipedLinkLengths_def (i : Fin 6) :
    bipedLinkLengths i = ![44.28, 44.1, 44.28, 44.1, 84.6, 30.5] i := (rfl)

@[simp]
lemma bipedLinkLengths_apply (i : Fin 6) :
    bipedLinkLengths i = ![44.28, 44.1, 44.28, 44.1, 84.6, 30.5] i := (rfl)

/-- Physical link masses (in kg) of the 7-link biped from Table II
($l_1, l_2, l_3, l_4, l_0, b_1 + b_2$). -/
noncomputable def bipedLinkMasses (i : Fin 6) : ℝ :=
  ![3.72, 8.0, 3.72, 8.0, 46.24, 1.16] i

/-- Definitional equation for `bipedLinkMasses`. -/
lemma bipedLinkMasses_def (i : Fin 6) :
    bipedLinkMasses i = ![3.72, 8.0, 3.72, 8.0, 46.24, 1.16] i := (rfl)

@[simp]
lemma bipedLinkMasses_apply (i : Fin 6) :
    bipedLinkMasses i = ![3.72, 8.0, 3.72, 8.0, 46.24, 1.16] i := (rfl)

/-- Sum of Table II link masses: $3.72 + 8.0 + 3.72 + 8.0 + 46.24 + 1.16 = 70.84\,\mathrm{kg}$. -/
theorem biped_totalMass_eq : totalMass bipedLinkMasses = 70.84 := by
  rw [totalMass_def, Fin.sum_univ_six]
  simp only [bipedLinkMasses_apply]
  norm_num

/-- Biped damping gain matrix $B = 40 I_7$ (Section 8.2). -/
noncomputable def bipedB : Matrix (Fin 7) (Fin 7) ℝ := (40 : ℝ) • 1

/-- Definitional equation for `bipedB`. -/
lemma bipedB_def : bipedB = (40 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := (rfl)

@[simp]
lemma bipedB_apply (i j : Fin 7) : bipedB i j = if i = j then 40 else 0 := by
  rw [bipedB_def]
  by_cases hij : i = j <;> simp [hij]

/-- Biped stiffness gain matrix $K = 30 I_7$ (Section 8.2). -/
noncomputable def bipedK : Matrix (Fin 7) (Fin 7) ℝ := (30 : ℝ) • 1

/-- Definitional equation for `bipedK`. -/
lemma bipedK_def : bipedK = (30 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := (rfl)

@[simp]
lemma bipedK_apply (i j : Fin 7) : bipedK i j = if i = j then 30 else 0 := by
  rw [bipedK_def]
  by_cases hij : i = j <;> simp [hij]

/-- Biped velocity-feedback gain matrix $D = 60 I_7$ (Section 8.2). -/
noncomputable def bipedD : Matrix (Fin 7) (Fin 7) ℝ := (60 : ℝ) • 1

/-- Definitional equation for `bipedD`. -/
lemma bipedD_def : bipedD = (60 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := (rfl)

@[simp]
lemma bipedD_apply (i j : Fin 7) : bipedD i j = if i = j then 60 else 0 := by
  rw [bipedD_def]
  by_cases hij : i = j <;> simp [hij]

/-- Biped phase-coupling gain $\gamma = 10$ (Section 8.2). -/
def bipedGamma : ℝ := 10

/-- Definitional equation for `bipedGamma`. -/
lemma bipedGamma_def : bipedGamma = 10 := (rfl)

/-- Biped lower joint bounds $[0, 0, 90, 180, 0, 60]^\circ$ in radians for
$[\theta_1, \theta_2, \theta_3, \theta_4, \theta_5, \theta_0]$. -/
noncomputable def bipedThetaMin : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (fun i : Fin 6 ↦ ![0, 0, 90, 180, 0, 60] i * (Real.pi / 180))

/-- Definitional equation for `bipedThetaMin`. -/
lemma bipedThetaMin_def :
    bipedThetaMin =
      WithLp.toLp 2 (fun i : Fin 6 ↦ ![0, 0, 90, 180, 0, 60] i * (Real.pi / 180)) := (rfl)

@[simp]
lemma bipedThetaMin_apply (i : Fin 6) :
    bipedThetaMin i = ![0, 0, 90, 180, 0, 60] i * (Real.pi / 180) := (rfl)

/-- Biped upper joint bounds $[180, 180, 270, 360, 180, 120]^\circ$ in radians for
$[\theta_1, \theta_2, \theta_3, \theta_4, \theta_5, \theta_0]$. -/
noncomputable def bipedThetaMax : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (fun i : Fin 6 ↦ ![180, 180, 270, 360, 180, 120] i * (Real.pi / 180))

/-- Definitional equation for `bipedThetaMax`. -/
lemma bipedThetaMax_def :
    bipedThetaMax =
      WithLp.toLp 2 (fun i : Fin 6 ↦ ![180, 180, 270, 360, 180, 120] i * (Real.pi / 180)) := (rfl)

@[simp]
lemma bipedThetaMax_apply (i : Fin 6) :
    bipedThetaMax i = ![180, 180, 270, 360, 180, 120] i * (Real.pi / 180) := (rfl)

/-- Biped maximum joint angular speed $180^\circ/\mathrm{s}$ in radians/s (Section 8.2). -/
noncomputable def bipedDThetaMax : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (fun _ : Fin 6 ↦ 180 * (Real.pi / 180))

/-- Definitional equation for `bipedDThetaMax`. -/
lemma bipedDThetaMax_def :
    bipedDThetaMax = WithLp.toLp 2 (fun _ : Fin 6 ↦ 180 * (Real.pi / 180)) := (rfl)

@[simp]
lemma bipedDThetaMax_apply (i : Fin 6) : bipedDThetaMax i = 180 * (Real.pi / 180) := (rfl)

private lemma forall_fin_six (P : Fin 6 → Prop) :
    (∀ i : Fin 6, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  rfl

/-- Verification that the 7-link biped gain matrices and joint limits satisfy all parameter
assumptions of A3 (`PosDef`, `IsDiag`, $K B^{-1} D - B \succ 0$, $\gamma \ge 0$, and strict
box positivity). -/
theorem biped_params_satisfy_A3 :
    bipedB.PosDef ∧ bipedK.PosDef ∧ bipedD.PosDef ∧
      bipedB.IsDiag ∧ bipedK.IsDiag ∧ bipedD.IsDiag ∧
      (bipedK * bipedB⁻¹ * bipedD - bipedB).PosDef ∧
      0 ≤ bipedGamma ∧
      (∀ i, bipedThetaMin i < bipedThetaMax i) ∧
      (∀ i, 0 < bipedDThetaMax i) := by
  have hB_pd : bipedB.PosDef := smul_one_posDef (by norm_num)
  have hK_pd : bipedK.PosDef := smul_one_posDef (by norm_num)
  have hD_pd : bipedD.PosDef := smul_one_posDef (by norm_num)
  have hB_diag : bipedB.IsDiag := smul_one_isDiag 40
  have hK_diag : bipedK.IsDiag := smul_one_isDiag 30
  have hD_diag : bipedD.IsDiag := smul_one_isDiag 60
  have hschur_eq : bipedK * bipedB⁻¹ * bipedD - bipedB =
      (5 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
    rw [bipedK_def, bipedB_def, bipedD_def, smul_one_inv (by norm_num)]
    ext i j
    by_cases hij : i = j <;> simp [hij]
    norm_num
  have hschur_pd : (bipedK * bipedB⁻¹ * bipedD - bipedB).PosDef := by
    rw [hschur_eq]
    exact smul_one_posDef (by norm_num)
  have hγ : 0 ≤ bipedGamma := by rw [bipedGamma_def]; norm_num
  have hy : ∀ i : Fin 6, bipedThetaMin i < bipedThetaMax i := by
    rw [forall_fin_six]
    simp only [bipedThetaMin_apply, bipedThetaMax_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [Real.pi_pos]
  have hdy : ∀ i : Fin 6, 0 < bipedDThetaMax i := fun i ↦ by
    simp only [bipedDThetaMax_apply]
    positivity
  exact ⟨hB_pd, hK_pd, hD_pd, hB_diag, hK_diag, hD_diag, hschur_pd, hγ, hy, hdy⟩

end ZMPAndSevenLinkBiped

section IntendedDomainNonVacuity

private lemma diagVec_inv_of_ne_zero {n : ℕ} {d : EuclideanSpace ℝ (Fin n)}
    (hd : ∀ i, d i ≠ 0) :
    (diagVec d)⁻¹ = diagVec (WithLp.toLp 2 fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagVec_def, diagVec_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hd i]
  · simp [hij]

/-- Intended-domain $n = 2$ joint non-vacuity check: the planar circle
$\boldsymbol{f}(\varphi) = \left(\frac{1}{4}\cos\varphi, \frac{1}{4}\sin\varphi\right)$ of
period $T = 2\pi$ on $y_{\min} = (-1, -1)$, $y_{\max} = (1, 1)$, $\delta_{\dot{y}} = (1, 1)$
with non-scalar positive-definite diagonal matrices $B = \mathrm{diag}(2, 3)$,
$K = \mathrm{diag}(3, 4)$, $D = \mathrm{diag}(5, 6)$ and $\gamma = 1$ simultaneously satisfies
all assumptions A1.1–A1.3, A3.1–A3.3 (including strict Eq. (17)), regularity
($\boldsymbol{f}'(\varphi) \neq \mathbf{0}$ for all $\varphi \in \mathbb{R}$), and global
`icpgPsi` well-posedness for all $p > 0$. -/
theorem intended_domain_nonvacuity_oscillators :
    ∃ (B K D : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ)
      (yMin yMax dyMax : EuclideanSpace ℝ (Fin 2))
      (f : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ),
      B.PosDef ∧ K.PosDef ∧ D.PosDef ∧
        B.IsDiag ∧ K.IsDiag ∧ D.IsDiag ∧
        B 0 0 ≠ B 1 1 ∧ K 0 0 ≠ K 1 1 ∧ D 0 0 ≠ D 1 1 ∧
        (K * B⁻¹ * D - B).PosDef ∧
        0 ≤ γ ∧
        (∀ i, yMin i < yMax i) ∧ (∀ i, 0 < dyMax i) ∧
        0 < T ∧ Function.Periodic f T ∧ ContDiff ℝ 3 f ∧
        (∀ φ : ℝ, deriv f φ ≠ 0) ∧
        IsCurveInQ yMin yMax dyMax f ∧
        (∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i) ∧
        (∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
          bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
            |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) ∧
        (∀ {p : ℝ}, 0 < p → ∀ (s₁ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ),
          vecTanh (icpgPsi yMin yMax dyMax f p s₁ φ) =
            vecHatSat (bmdvoPsiArg yMin yMax dyMax f s₁ φ) p ∧
          (bmdvoJacDiag dyMax (icpgPsi yMin yMax dyMax f p s₁ φ)).PosDef) := by
  let bVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ ![2, 3] i)
  let kVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ ![3, 4] i)
  let dVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ ![5, 6] i)
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagVec bVec
  let K : Matrix (Fin 2) (Fin 2) ℝ := diagVec kVec
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagVec dVec
  let γ : ℝ := 1
  let yMin : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ -1)
  let yMax : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  let dyMax : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun φ ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i.1 = 0 then (1 / 4 : ℝ) * Real.cos φ else
      (1 / 4 : ℝ) * Real.sin φ)
  let T : ℝ := 2 * Real.pi
  have hB_pd : B.PosDef := diagVec_posDef fun i ↦ by fin_cases i <;> simp [bVec]
  have hK_pd : K.PosDef := diagVec_posDef fun i ↦ by fin_cases i <;> simp [kVec]
  have hD_pd : D.PosDef := diagVec_posDef fun i ↦ by fin_cases i <;> simp [dVec]
  have hB_diag : B.IsDiag := fun i j hij ↦ by simp [B, hij]
  have hK_diag : K.IsDiag := fun i j hij ↦ by simp [K, hij]
  have hD_diag : D.IsDiag := fun i j hij ↦ by simp [D, hij]
  have hB_nonscalar : B 0 0 ≠ B 1 1 := by simp [B, bVec]
  have hK_nonscalar : K 0 0 ≠ K 1 1 := by simp [K, kVec]
  have hD_nonscalar : D 0 0 ≠ D 1 1 := by simp [D, dVec]
  have hschur_pd : (K * B⁻¹ * D - B).PosDef := by
    have hb_ne : ∀ i : Fin 2, bVec i ≠ 0 := fun i ↦ by fin_cases i <;> simp [bVec]
    have heq : K * B⁻¹ * D - B =
        diagVec (WithLp.toLp 2 fun i : Fin 2 ↦ kVec i * (bVec i)⁻¹ * dVec i - bVec i) := by
      dsimp only [B, K, D]
      rw [diagVec_inv_of_ne_zero hb_ne]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [diagVec_def]
      · simp [diagVec_def, hij]
    rw [heq]
    refine diagVec_posDef fun i ↦ ?_
    fin_cases i <;> simp only [kVec, bVec, dVec] <;> norm_num
  have hderiv : ∀ φ : ℝ, deriv f φ =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i.1 = 0 then -(1 / 4 : ℝ) * Real.sin φ else
        (1 / 4 : ℝ) * Real.cos φ) := by
    intro φ
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
    have hcoord : ∀ i : Fin 2, HasDerivAt
        (fun u ↦ if i.1 = 0 then (1 / 4 : ℝ) * Real.cos u else (1 / 4 : ℝ) * Real.sin u)
        (if i.1 = 0 then -(1 / 4 : ℝ) * Real.sin φ else (1 / 4 : ℝ) * Real.cos φ) φ := by
      intro i
      fin_cases i
      · simpa using ((Real.hasDerivAt_cos φ).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
      · simpa using (Real.hasDerivAt_sin φ).const_mul (1 / 4 : ℝ)
    have hpi : HasDerivAt
        (fun u (i : Fin 2) ↦
          if i.1 = 0 then (1 / 4 : ℝ) * Real.cos u else (1 / 4 : ℝ) * Real.sin u)
        (fun i : Fin 2 ↦
          if i.1 = 0 then -(1 / 4 : ℝ) * Real.sin φ else (1 / 4 : ℝ) * Real.cos φ) φ := by
      rw [hasDerivAt_iff_tendsto_slope]
      exact tendsto_pi_nhds.mpr fun i ↦
        (hasDerivAt_iff_tendsto_slope.mp (hcoord i)).congr fun _ ↦ rfl
    exact (e.hasFDerivAt.comp_hasDerivAt φ hpi).deriv
  have hf_per : Function.Periodic f T := fun φ ↦ by
    ext i
    fin_cases i <;> simp [f, T, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hf_smooth : ContDiff ℝ 3 f := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
    change ContDiff ℝ 3 (fun φ ↦ e (fun i : Fin 2 ↦
      if i.1 = 0 then (1 / 4 : ℝ) * Real.cos φ else (1 / 4 : ℝ) * Real.sin φ))
    refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · simpa using (contDiff_const.mul Real.contDiff_cos : ContDiff ℝ 3 _)
    · simpa using (contDiff_const.mul Real.contDiff_sin : ContDiff ℝ 3 _)
  have hf_reg : ∀ φ : ℝ, deriv f φ ≠ 0 := fun φ h0 ↦ by
    have h0' := congr_arg (fun u ↦ u 0) h0
    have h1' := congr_arg (fun u ↦ u 1) h0
    rw [hderiv φ] at h0' h1'
    change -(1 / 4 : ℝ) * Real.sin φ = 0 at h0'
    change (1 / 4 : ℝ) * Real.cos φ = 0 at h1'
    have hsin : Real.sin φ = 0 := by linarith
    have hcos : Real.cos φ = 0 := by linarith
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have hf_abs : ∀ φ : ℝ, ∀ i : Fin 2, |f φ i| ≤ 1 / 4 := fun φ i ↦ by
    fin_cases i
    · change |(1 / 4 : ℝ) * Real.cos φ| ≤ 1 / 4
      rw [abs_mul, abs_of_pos (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one φ)
    · change |(1 / 4 : ℝ) * Real.sin φ| ≤ 1 / 4
      rw [abs_mul, abs_of_pos (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one φ)
  have hf_pos : ∀ φ : ℝ, ∀ i : Fin 2, yMin i < f φ i ∧ f φ i < yMax i := fun φ i ↦ by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hf_abs φ i)
    exact ⟨by simp only [yMin]; linarith, by simp only [yMax]; linarith⟩
  have hf_vel : ∀ φ : ℝ, ∀ i : Fin 2, |deriv f φ i| ≤ 1 / 4 := fun φ i ↦ by
    rw [hderiv φ]
    fin_cases i
    · change |-(1 / 4 : ℝ) * Real.sin φ| ≤ 1 / 4
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one φ)
    · change |(1 / 4 : ℝ) * Real.cos φ| ≤ 1 / 4
      rw [abs_mul, abs_of_pos (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one φ)
  have hfQ : IsCurveInQ yMin yMax dyMax f := fun φ ↦
    ⟨hf_pos φ, fun i ↦ lt_of_le_of_lt (hf_vel φ i) (by simp only [dyMax]; norm_num)⟩
  have hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i : Fin 2,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i := by
    intro φ _ i
    have hδ : bmdvoDeltaY yMin yMax i = 1 := by simp [bmdvoDeltaY_apply, yMin, yMax]; norm_num
    have havg : bmdvoYAvg yMin yMax i = 0 := by simp [bmdvoYAvg_apply, yMin, yMax]
    have hdyi : dyMax i = 1 := by simp [dyMax]
    rw [hδ, havg, hdyi, one_pow, one_mul, sub_zero, mul_one]
    have hf_sq : f φ i ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]
      nlinarith [hf_abs φ i, abs_nonneg (f φ i)]
    have hpos : 0 < 1 - f φ i ^ 2 := by linarith
    rw [abs_of_pos hpos]
    linarith [hf_vel φ i]
  have hy_lt : ∀ i : Fin 2, yMin i < yMax i := fun _ ↦ by norm_num [yMin, yMax]
  have hdy_pos : ∀ i : Fin 2, 0 < dyMax i := fun _ ↦ by norm_num [dyMax]
  refine ⟨B, K, D, γ, yMin, yMax, dyMax, f, T, hB_pd, hK_pd, hD_pd,
    hB_diag, hK_diag, hD_diag, hB_nonscalar, hK_nonscalar, hD_nonscalar,
    hschur_pd, by norm_num, hy_lt, hdy_pos, Real.two_pi_pos, hf_per, hf_smooth,
    hf_reg, hfQ, fun φ _ ↦ hf_pos φ, hstrict, fun hp s₁ φ ↦ ?_⟩
  obtain ⟨_, h2, h3⟩ := icpgPsi_wellDefined hy_lt hdy_pos hfQ hp
  exact ⟨h2 s₁ φ, h3 s₁ φ⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2204_07766

end
