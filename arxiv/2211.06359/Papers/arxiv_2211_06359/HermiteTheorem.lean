module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06359.Defs
public import Papers.arxiv_2211_06359.HermiteBasic

import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.Basic
import Papers.arxiv_2211_06359.General
import Papers.arxiv_2211_06359.HermiteKernels
import Papers.arxiv_2211_06359.HermitePoisson
import Papers.arxiv_2211_06359.LocalAdmissibility
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pointwise Convergence of Fractional Powers of Hermite Operators

This file proves the main theorem for the Hermite-type operators `L = -Δ + ‖x‖² + m` (`m ≥ -d`)
on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`):

* two-sided optimal bounds on the subordinated Poisson kernel `poissonKernel` in terms of
  `hermiteWeight` (`Lemma 2.1`),
* regular positive eigenfunction admissibility and strict `2 σ`-smoothness of the Hermite ground
  state `ψ(x) = exp(-‖x‖² / 2)`,
* global `L^σ`-admissibility and pointwise convergence of the Stinga–Torrea boundary derivative
  `-c_σ t^{1 - 2 σ} ∂_t P^σ_t f(x₀) → L^σ f(x₀)` as `t → 0⁺` for every `f ∈ L¹(Φ_σ) ∩ 𝒟_st^{2σ}(x₀)`
  (`Theorem 1.1`), as well as the strengthened result at `x₀ = 0` under `f ∈ L¹(Φ_σ) ∩ 𝒟^{2σ}(0)`
  (`Remark 3.9`).

## Main declarations

* `Papers.«arxiv-2211.06359».exists_bounds_hermitePoissonKernel`: two-sided optimal decay of the
  Hermite Poisson kernel `p^σ_t(x, y)` in terms of `hermiteWeight`.
* `Papers.«arxiv-2211.06359».integrable_hermiteWeight`: global integrability of `hermiteWeight`
  for `m ≥ -d` and `σ ≥ 0`.
* `Papers.«arxiv-2211.06359».isRegularPositiveEigenfunction_hermiteGroundState`,
  `Papers.«arxiv-2211.06359».isFractionalAdmissible_hermiteGroundState`,
  `Papers.«arxiv-2211.06359».isStrictlyAlphaSmoothAt_hermiteGroundState`: eigenfunction
  admissibility and local smoothness of the Hermite ground state.
* `Papers.«arxiv-2211.06359».isFractionalAdmissible_hermite`,
  `Papers.«arxiv-2211.06359».hermite_fractionalPower_eq_stingaTorrea`: main pointwise
  convergence theorem for fractional powers of Hermite operators (`Theorem 1.1`).
* `Papers.«arxiv-2211.06359».isFractionalAdmissible_hermite_zero`,
  `Papers.«arxiv-2211.06359».hermite_fractionalPower_eq_stingaTorrea_zero`: pointwise convergence
  at the origin `x₀ = 0` under `f ∈ L¹(Φ_σ) ∩ 𝒟^{2σ}(0)`.

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`):
  * Lemma 2.1 / `\label{L1}` / `\eqref{pk1}` —
    `Papers.«arxiv-2211.06359».exists_bounds_hermitePoissonKernel`.
  * Section `\ref{S_4.2}` & Lemma 3.7 / `\label{L_psi}` —
    `Papers.«arxiv-2211.06359».isRegularPositiveEigenfunction_hermiteGroundState`,
    `Papers.«arxiv-2211.06359».isFractionalAdmissible_hermiteGroundState`.
  * Theorem 1.1 / `\label{th1}` (Section `\ref{S_4.3}`) —
    `Papers.«arxiv-2211.06359».isFractionalAdmissible_hermite`,
    `Papers.«arxiv-2211.06359».hermite_fractionalPower_eq_stingaTorrea`.
  * Remark 3.9 —
    `Papers.«arxiv-2211.06359».isFractionalAdmissible_hermite_zero`,
    `Papers.«arxiv-2211.06359».hermite_fractionalPower_eq_stingaTorrea_zero`.

-/

public section

noncomputable section

namespace Papers.arxiv_2211_06359

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace

/-! ### Part 1: Poisson kernel bounds, weight integrability, and ground-state properties -/

section GroundStateAndWeight

private lemma aestronglyMeasurable_of_mul_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f Φ : α → ℝ} (hfΦ : AEStronglyMeasurable (fun x ↦ f x * Φ x) μ)
    (hΦ_meas : Measurable Φ) (hΦ_pos : ∀ x, 0 < Φ x) : AEStronglyMeasurable f μ := by
  refine (hfΦ.mul hΦ_meas.inv.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.mul_apply, Pi.inv_apply]
  rw [mul_assoc, mul_inv_cancel₀ (hΦ_pos x).ne', mul_one]

/-- Two-sided optimal decay of the Hermite subordinated Poisson kernel (`Lemma 2.1`):
for `m ≥ -d`, `σ ∈ (0, 1)`, `t > 0`, and `x ∈ ℝ^d`, there exist `c₁ > 0` and `c₂ > 0` such that
`c₁ * hermiteWeight d m σ y ≤ poissonKernel (hermiteHeatKernel d m) σ t x y ≤
c₂ * hermiteWeight d m σ y` for all `y ∈ ℝ^d`. -/
theorem exists_bounds_hermitePoissonKernel {d : ℕ} {m σ t : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      c₁ * hermiteWeight d m σ y ≤ poissonKernel (hermiteHeatKernel d m) σ t x y ∧
        poissonKernel (hermiteHeatKernel d m) σ t x y ≤ c₂ * hermiteWeight d m σ y := by
  obtain ⟨c₁', hc₁', c₂', hc₂', hbounds⟩ :=
    exists_bounds_hermitePoissonIntegral hm hσ0 hσ1 ht x
  set K : ℝ := (t / 2) ^ (2 * σ) / Real.Gamma σ
  have hK : 0 < K := div_pos (Real.rpow_pos_of_pos (half_pos ht) _) (Real.Gamma_pos_of_pos hσ0)
  refine ⟨K * c₁', mul_pos hK hc₁', K * c₂', mul_pos hK hc₂', fun y ↦ ?_⟩
  obtain ⟨_, hlo, hhi⟩ := hbounds y
  rw [poissonKernel_def]
  exact ⟨by calc (K * c₁') * hermiteWeight d m σ y = K * (c₁' * hermiteWeight d m σ y) := by ring
      _ ≤ K * _ := mul_le_mul_of_nonneg_left hlo hK.le,
    by calc K * _ ≤ K * (c₂' * hermiteWeight d m σ y) := mul_le_mul_of_nonneg_left hhi hK.le
      _ = (K * c₂') * hermiteWeight d m σ y := by ring⟩

/-- Global integrability of the optimal Hermite weight `hermiteWeight d m σ` whenever `m ≥ -d`
and `0 ≤ σ`. -/
theorem integrable_hermiteWeight {d : ℕ} {m σ : ℝ} (hm : -(d : ℝ) ≤ m) (hσ : 0 ≤ σ) :
    Integrable (hermiteWeight d m σ) := by
  have hg : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(1 / 2) * ‖y‖ ^ 2)) :=
    TauCeti.PDE.integrable_exp_neg_mul_norm_sq (by norm_num : (0 : ℝ) < 1 / 2)
  refine hg.mono' (measurable_hermiteWeight d m σ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (hermiteWeight_nonneg d m σ y), hermiteWeight_def]
  have hlog1 : 1 ≤ Real.log (Real.exp 1 + ‖y‖) := one_le_log_exp_add_norm y
  have h1y : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have hexp_eq : Real.exp (-(‖y‖ ^ 2 / 2)) = Real.exp (-(1 / 2) * ‖y‖ ^ 2) := by congr 1; ring
  rw [hexp_eq]
  split_ifs
  · exact div_le_self (Real.exp_pos _).le (Real.one_le_rpow hlog1 hσ)
  · have hden : 1 ≤ (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) *
        (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + σ) :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow h1y (by linarith)) (Real.one_le_rpow hlog1 (by linarith))
    exact div_le_self (Real.exp_pos _).le hden

/-- The Hermite ground state `ψ(x) = exp(-‖x‖² / 2)` is a regular positive eigenfunction of the
Hermite heat semigroup with eigenvalue `m + d ≥ 0`. -/
theorem isRegularPositiveEigenfunction_hermiteGroundState {d : ℕ} {m : ℝ} (hm : -(d : ℝ) ≤ m) :
    IsRegularPositiveEigenfunction (hermiteHeatKernel d m) (hermiteGroundState d)
      (m + (d : ℝ)) := by
  rw [isRegularPositiveEigenfunction_def]
  refine ⟨contDiff_hermiteGroundState d, hermiteGroundState_pos d, by linarith, fun t ht x ↦ ?_⟩
  rw [heatSemigroup_def]
  exact integral_hermiteHeatKernel_mul_hermiteGroundState ht x

/-- The Hermite ground state `ψ(x) = exp(-‖x‖² / 2)` is globally `L^σ`-admissible at every point
`x ∈ ℝ^d` for `m ≥ -d` and `σ ∈ (0, 1)`. -/
theorem isFractionalAdmissible_hermiteGroundState {d : ℕ} {m σ : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (x : EuclideanSpace ℝ (Fin d)) :
    IsFractionalAdmissible (hermiteHeatKernel d m) σ (hermiteGroundState d) x :=
  isFractionalAdmissible_of_isRegularPositiveEigenfunction hσ0 hσ1
    (isRegularPositiveEigenfunction_hermiteGroundState hm) x

private lemma exp_add_exp_neg_sub_two_le {v : ℝ} :
    0 ≤ Real.exp (-v) + Real.exp v - 2 ∧
      Real.exp (-v) + Real.exp v - 2 ≤ 2 * v ^ 2 * Real.exp |v| := by
  have hge : 0 ≤ Real.exp (-v) + Real.exp v - 2 := by
    have h1 := Real.add_one_le_exp (-v)
    have h2 := Real.add_one_le_exp v
    linarith
  refine ⟨hge, ?_⟩
  have hnonneg : ∀ w : ℝ, 0 ≤ w → Real.exp (-w) + Real.exp w - 2 ≤ 2 * w ^ 2 * Real.exp w := by
    intro w hw
    have hd_all : ∀ s : ℝ,
        HasDerivAt (fun t : ℝ ↦ Real.exp (-t) + Real.exp t) (-Real.exp (-s) + Real.exp s) s := by
      intro s
      have hd := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).fun_add
        (Real.hasDerivAt_exp s)
      have heq : Real.exp (-s) * (-1) + Real.exp s = -Real.exp (-s) + Real.exp s := by ring
      simpa only [Function.comp_def, heq] using hd
    have hderiv_le : ∀ s ∈ interior (Set.Icc (0 : ℝ) w),
        deriv (fun t : ℝ ↦ Real.exp (-t) + Real.exp t) s ≤ 2 * w * Real.exp w := by
      intro s hs
      rw [interior_Icc] at hs
      rw [(hd_all s).deriv]
      have h1 : 1 - Real.exp (-2 * s) ≤ 2 * s := by linarith [Real.add_one_le_exp (-2 * s)]
      have h2 : Real.exp s - Real.exp (-s) ≤ 2 * s * Real.exp s := by
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos s).le
        have hexp_prod : (1 - Real.exp (-2 * s)) * Real.exp s = Real.exp s - Real.exp (-s) := by
          rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
        linarith
      have h3 : 2 * s * Real.exp s ≤ 2 * w * Real.exp w := by
        have hs0 : 0 ≤ s := hs.1.le
        have hsw : s ≤ w := hs.2.le
        have hexp_sw : Real.exp s ≤ Real.exp w := Real.exp_le_exp.mpr hsw
        nlinarith [Real.exp_pos s]
      linarith
    have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0 : ℝ) w)
      ((Real.continuous_exp.comp continuous_neg).add Real.continuous_exp).continuousOn
      (fun s _ ↦ (hd_all s).differentiableAt.differentiableWithinAt)
      hderiv_le 0 (by simp [hw]) w (by simp [hw]) hw
    dsimp [Function.comp_def] at hmvt
    simp only [neg_zero, Real.exp_zero, sub_zero] at hmvt
    nlinarith
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]; exact hnonneg v hv
  · rw [abs_of_nonpos hv]
    have h := hnonneg (-v) (neg_nonneg.mpr hv)
    simpa [neg_neg, add_comm] using h

/-- For `σ ∈ (0, 1)`, the Hermite ground state `ψ(x) = exp(-‖x‖² / 2)` belongs to the strict
local `2 σ`-smoothness class `𝒟_st^{2σ}(x₀)` at every `x₀ ∈ ℝ^d`. -/
theorem isStrictlyAlphaSmoothAt_hermiteGroundState {d : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsStrictlyAlphaSmoothAt (2 * σ) (hermiteGroundState d) x₀ := by
  have hloc : LocallyIntegrable (hermiteGroundState d) volume :=
    (contDiff_hermiteGroundState d).continuous.locallyIntegrable
  have hα : IsAlphaSmoothAt (2 * σ) (hermiteGroundState d) x₀ := by
    rw [isAlphaSmoothAt_iff_ball]
    refine ⟨hloc, 1, zero_lt_one, ?_⟩
    set C₂ : ℝ := Real.exp (-(‖x₀‖ ^ 2 / 2)) * (2 * ‖x₀‖ ^ 2 * Real.exp ‖x₀‖ + 1)
    have hC₂ : 0 ≤ C₂ := by positivity
    have hdom : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        C₂ * ‖h‖ ^ (2 - ((d : ℝ) + 2 * σ))) (Metric.ball 0 1) volume := by
      refine (TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin d)) ?_).const_mul C₂
      rw [finrank_euclideanSpace_fin]; linarith
    have hmeas : AEStronglyMeasurable
        (fun h : EuclideanSpace ℝ (Fin d) ↦
          secondSymmDiff (hermiteGroundState d) x₀ h / ‖h‖ ^ ((d : ℝ) + 2 * σ))
        (volume.restrict (Metric.ball 0 1)) := by
      have hc : Continuous (fun h : EuclideanSpace ℝ (Fin d) ↦
          secondSymmDiff (hermiteGroundState d) x₀ h) := by
        have hfun : (fun h : EuclideanSpace ℝ (Fin d) ↦
            secondSymmDiff (hermiteGroundState d) x₀ h) =
            fun h ↦ hermiteGroundState d (x₀ + h) + hermiteGroundState d (x₀ - h) -
              2 * hermiteGroundState d x₀ := funext (secondSymmDiff_def _ x₀)
        rw [hfun]
        have hcont := (contDiff_hermiteGroundState d).continuous
        exact ((hcont.comp (continuous_const.add continuous_id)).add
          (hcont.comp (continuous_const.sub continuous_id))).sub continuous_const
      exact (hc.measurable.div (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
    refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_ball).mpr
      (Filter.Eventually.of_forall fun h (hh : h ∈ Metric.ball 0 1) ↦ ?_))
    have hh1 : ‖h‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hh; exact hh.le
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    have h2 : |secondSymmDiff (hermiteGroundState d) x₀ h| ≤ C₂ * ‖h‖ ^ 2 := by
      rw [secondSymmDiff_def, hermiteGroundState_def, hermiteGroundState_def,
        hermiteGroundState_def]
      set u : ℝ := ‖x₀‖ ^ 2 / 2
      set v : ℝ := ⟪x₀, h⟫
      set w : ℝ := ‖h‖ ^ 2 / 2
      have hp : -(‖x₀ + h‖ ^ 2 / 2) = -u + (-w + -v) := by
        rw [norm_add_sq_real]; dsimp only [u, v, w]; ring
      have hm : -(‖x₀ - h‖ ^ 2 / 2) = -u + (-w + v) := by
        rw [norm_sub_sq_real]; dsimp only [u, v, w]; ring
      have hfac : Real.exp (-(‖x₀ + h‖ ^ 2 / 2)) + Real.exp (-(‖x₀ - h‖ ^ 2 / 2)) -
          2 * Real.exp (-(‖x₀‖ ^ 2 / 2)) =
          Real.exp (-u) * (Real.exp (-w) * (Real.exp (-v) + Real.exp v) - 2) := by
        rw [hp, hm, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
      have hw0 : 0 ≤ w := by positivity
      have hw_le : |Real.exp (-w) - 1| ≤ w := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
        linarith [Real.add_one_le_exp (-w)]
      have hv_abs : |v| ≤ ‖x₀‖ := by
        calc |⟪x₀, h⟫| ≤ ‖x₀‖ * ‖h‖ := abs_real_inner_le_norm x₀ h
          _ ≤ ‖x₀‖ * 1 := mul_le_mul_of_nonneg_left hh1 (norm_nonneg x₀)
          _ = ‖x₀‖ := mul_one _
      have hv_sq : v ^ 2 ≤ ‖x₀‖ ^ 2 * ‖h‖ ^ 2 := by
        have h1 : |v| ≤ ‖x₀‖ * ‖h‖ := abs_real_inner_le_norm x₀ h
        calc v ^ 2 = |v| ^ 2 := (sq_abs v).symm
          _ ≤ (‖x₀‖ * ‖h‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = ‖x₀‖ ^ 2 * ‖h‖ ^ 2 := mul_pow _ _ _
      obtain ⟨hv0, hv_ub⟩ := exp_add_exp_neg_sub_two_le (v := v)
      have htri : |Real.exp (-w) * (Real.exp (-v) + Real.exp v) - 2| ≤
          Real.exp (-w) * |Real.exp (-v) + Real.exp v - 2| + 2 * |Real.exp (-w) - 1| := by
        have hid : Real.exp (-w) * (Real.exp (-v) + Real.exp v) - 2 =
            Real.exp (-w) * (Real.exp (-v) + Real.exp v - 2) + 2 * (Real.exp (-w) - 1) := by ring
        rw [hid]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hterm1 : Real.exp (-w) * |Real.exp (-v) + Real.exp v - 2| ≤
          (2 * ‖x₀‖ ^ 2 * Real.exp ‖x₀‖) * ‖h‖ ^ 2 := by
        rw [abs_of_nonneg hv0]
        have hexpw : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hexpv : Real.exp |v| ≤ Real.exp ‖x₀‖ := Real.exp_le_exp.mpr hv_abs
        calc Real.exp (-w) * (Real.exp (-v) + Real.exp v - 2)
            ≤ 1 * (2 * v ^ 2 * Real.exp |v|) := by gcongr
          _ ≤ 1 * (2 * (‖x₀‖ ^ 2 * ‖h‖ ^ 2) * Real.exp ‖x₀‖) := by gcongr
          _ = (2 * ‖x₀‖ ^ 2 * Real.exp ‖x₀‖) * ‖h‖ ^ 2 := by ring
      rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-u) * |Real.exp (-w) * (Real.exp (-v) + Real.exp v) - 2|
          ≤ Real.exp (-u) * ((2 * ‖x₀‖ ^ 2 * Real.exp ‖x₀‖) * ‖h‖ ^ 2 + 2 * w) := by
            gcongr; linarith
        _ = C₂ * ‖h‖ ^ 2 := by dsimp only [C₂, u, w]; ring
    by_cases hh0 : h = 0
    · subst hh0
      have hzero : secondSymmDiff (hermiteGroundState d) x₀ 0 = 0 := by
        rw [secondSymmDiff_def]; simp; ring
      rw [hzero, abs_zero, zero_div]
      exact mul_nonneg hC₂ (Real.rpow_nonneg (norm_nonneg _) _)
    · have hn0 : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      calc |secondSymmDiff (hermiteGroundState d) x₀ h| / ‖h‖ ^ ((d : ℝ) + 2 * σ)
          ≤ (C₂ * ‖h‖ ^ 2) / ‖h‖ ^ ((d : ℝ) + 2 * σ) :=
            div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hn0.le _)
        _ = C₂ * ‖h‖ ^ (2 - ((d : ℝ) + 2 * σ)) := by
            rw [mul_div_assoc, ← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_sub hn0]; push_cast; ring
  rw [isStrictlyAlphaSmoothAt_iff_ball]
  refine ⟨hα, 1, zero_lt_one, ?_⟩
  have hmeas1 : AEStronglyMeasurable
      (fun h : EuclideanSpace ℝ (Fin d) ↦
        firstSymmDiff (hermiteGroundState d) x₀ h / ‖h‖ ^ ((d : ℝ) + 2 * σ - 3))
      (volume.restrict (Metric.ball 0 1)) := by
    have hc : Continuous (fun h : EuclideanSpace ℝ (Fin d) ↦
        firstSymmDiff (hermiteGroundState d) x₀ h) := by
      have hfun : (fun h : EuclideanSpace ℝ (Fin d) ↦
          firstSymmDiff (hermiteGroundState d) x₀ h) =
          fun h ↦ hermiteGroundState d (x₀ + h) - hermiteGroundState d (x₀ - h) :=
        funext (firstSymmDiff_def _ x₀)
      rw [hfun]
      have hcont := (contDiff_hermiteGroundState d).continuous
      exact (hcont.comp (continuous_const.add continuous_id)).sub
        (hcont.comp (continuous_const.sub continuous_id))
    exact (hc.measurable.div (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
  have h1_le2 : ∀ h : EuclideanSpace ℝ (Fin d),
      |firstSymmDiff (hermiteGroundState d) x₀ h| ≤ 2 := by
    intro h
    rw [firstSymmDiff_def, hermiteGroundState_def, hermiteGroundState_def]
    have ha : Real.exp (-(‖x₀ + h‖ ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hb : Real.exp (-(‖x₀ - h‖ ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hap := Real.exp_pos (-(‖x₀ + h‖ ^ 2 / 2))
    have hbp := Real.exp_pos (-(‖x₀ - h‖ ^ 2 / 2))
    rw [abs_le]; constructor <;> linarith
  rcases le_or_gt ((d : ℝ) + 2 * σ - 3) 0 with hle | hgt
  · have hconst2 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ))
        (Metric.ball 0 1) volume :=
      integrableOn_const (by simp [measure_ball_lt_top.ne])
    refine hconst2.mono' hmeas1 ((ae_restrict_iff' measurableSet_ball).mpr
      (Filter.Eventually.of_forall fun h (hh : h ∈ Metric.ball 0 1) ↦ ?_))
    have hh1 : ‖h‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hh; exact hh.le
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    by_cases hh0 : h = 0
    · subst hh0
      have hzero : firstSymmDiff (hermiteGroundState d) x₀ 0 = 0 := by
        rw [firstSymmDiff_def]; simp
      rw [hzero, abs_zero, zero_div]
      norm_num
    · have hn0 : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hden1 : 1 ≤ ‖h‖ ^ ((d : ℝ) + 2 * σ - 3) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hn0 hh1 hle
      exact (div_le_self (abs_nonneg _) hden1).trans (h1_le2 h)
  · have hdom : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        (2 : ℝ) * ‖h‖ ^ (-((d : ℝ) + 2 * σ - 3))) (Metric.ball 0 1) volume := by
      refine (TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin d)) ?_).const_mul 2
      rw [finrank_euclideanSpace_fin]; linarith
    refine hdom.mono' hmeas1 ((ae_restrict_iff' measurableSet_ball).mpr
      (Filter.Eventually.of_forall fun h (hh : h ∈ Metric.ball 0 1) ↦ ?_))
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    by_cases hh0 : h = 0
    · subst hh0
      have hzero : firstSymmDiff (hermiteGroundState d) x₀ 0 = 0 := by
        rw [firstSymmDiff_def]; simp
      rw [hzero, abs_zero, zero_div]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hn0 : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      calc |firstSymmDiff (hermiteGroundState d) x₀ h| / ‖h‖ ^ ((d : ℝ) + 2 * σ - 3)
          ≤ 2 / ‖h‖ ^ ((d : ℝ) + 2 * σ - 3) :=
            div_le_div_of_nonneg_right (h1_le2 h) (Real.rpow_nonneg hn0.le _)
        _ = 2 * ‖h‖ ^ (-((d : ℝ) + 2 * σ - 3)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hn0.le]

end GroundStateAndWeight

/-! ### Part 2: Short-time integrability and Theorem 1.1 (`th1`) -/

section MainHermiteTheorem

private lemma integrableOn_Ioo_far_hermiteHeatKernel_sub {d : ℕ} {m σ : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (x₀ : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_w : weightedL1 (hermiteWeight d m σ) g) :
    IntegrableOn (fun t : ℝ ↦
        (∫ y in (Metric.ball x₀ (11 * max ‖x₀‖ 1))ᶜ,
          hermiteHeatKernel d m t x₀ y * (g y - g x₀)) / t ^ (1 + σ))
      (Set.Ioo 0 hermiteCutoffA) volume := by
  set δ : ℝ := 11 * max ‖x₀‖ 1
  set S_far : Set (EuclideanSpace ℝ (Fin d)) := (Metric.ball x₀ δ)ᶜ
  have hS_far : MeasurableSet S_far := measurableSet_ball.compl
  obtain ⟨c_g, hc_g, γ, hγ, h_gauss⟩ := exists_hermiteTruncKernel_gaussian_decay (d := d) hm hσ0
  obtain ⟨C_e, hC_e, h_expw⟩ := exists_exp_neg_le_hermiteWeight (d := d) hγ m σ
  have hg_int : Integrable (fun y ↦ g y * hermiteWeight d m σ y) :=
    (weightedL1_def _ _).mp hg_w
  have h_abs_int : Integrable (fun y ↦ (|g y| + |g x₀|) * hermiteWeight d m σ y) := by
    have h1 : Integrable (fun y ↦ |g y| * hermiteWeight d m σ y) := by
      refine hg_int.norm.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hermiteWeight_nonneg d m σ y)]
    have h2 : Integrable (fun y ↦ |g x₀| * hermiteWeight d m σ y) :=
      (integrable_hermiteWeight hm hσ0.le).const_mul |g x₀|
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)
  let G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    hermiteHeatKernel d m q.1 x₀ q.2 * (g q.2 - g x₀) / q.1 ^ (1 + σ)
  have hg_meas : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_mul_pos hg_int.aestronglyMeasurable
      (measurable_hermiteWeight d m σ) (hermiteWeight_pos d m σ)
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Set.Ioo 0 hermiteCutoffA)).prod (volume.restrict S_far)) := by
    have hk_m : AEStronglyMeasurable
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ hermiteHeatKernel d m q.1 x₀ q.2)
        ((volume.restrict (Set.Ioo 0 hermiteCutoffA)).prod (volume.restrict S_far)) :=
      (measurable_hermiteHeatKernel_uncurry d m x₀).aestronglyMeasurable
    have hg_m : AEStronglyMeasurable
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ g q.2 - g x₀)
        ((volume.restrict (Set.Ioo 0 hermiteCutoffA)).prod (volume.restrict S_far)) :=
      ((hg_meas.mono_measure Measure.restrict_le_self).sub aestronglyMeasurable_const).comp_snd
    have hp_m : AEStronglyMeasurable
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (q.1 ^ (1 + σ))⁻¹)
        ((volume.restrict (Set.Ioo 0 hermiteCutoffA)).prod (volume.restrict S_far)) :=
      (measurable_fst.pow_const _).inv.aestronglyMeasurable
    exact ((hk_m.mul hg_m).mul hp_m).congr (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [G, Pi.mul_apply, Pi.sub_apply, Function.comp_def]
      rw [div_eq_mul_inv])
  have hfar_norm : ∀ y ∈ S_far, 10 * max ‖x₀‖ 1 ≤ ‖y‖ := by
    intro y hy
    have h1 : δ ≤ dist y x₀ := le_of_not_gt (by simpa [S_far, Metric.mem_ball] using hy)
    rw [dist_eq_norm] at h1
    have htri : ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := by
      simpa [sub_eq_add_neg] using norm_add_le y (-x₀)
    have hx₀_le : ‖x₀‖ ≤ max ‖x₀‖ 1 := le_max_left _ _
    dsimp only [δ] at h1
    linarith
  have hG_int : Integrable G
      ((volume.restrict (Set.Ioo 0 hermiteCutoffA)).prod (volume.restrict S_far)) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨(ae_restrict_iff' hS_far).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_), ?_⟩
    · have hk_int := (h_gauss x₀ y (hfar_norm y hy)).1
      exact (hk_int.const_mul (g y - g x₀)).congr
        (Filter.Eventually.of_forall fun t ↦ by dsimp only [G]; ring)
    · have hdom_far : IntegrableOn
          (fun y ↦ (c_g * C_e) * ((|g y| + |g x₀|) * hermiteWeight d m σ y)) S_far volume :=
        (h_abs_int.const_mul (c_g * C_e)).integrableOn.mono_set (Set.subset_univ S_far)
      refine hdom_far.mono' hG_meas.norm.prod_swap.integral_prod_right'
        ((ae_restrict_iff' hS_far).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_))
      have hk := h_gauss x₀ y (hfar_norm y hy)
      have heq : (∫ t in Set.Ioo 0 hermiteCutoffA, ‖G (t, y)‖) =
          |g y - g x₀| * hermiteTruncKernel d m σ x₀ y := by
        rw [hermiteTruncKernel_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [G]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht.1 _), abs_mul,
          abs_of_nonneg (hermiteHeatKernel_nonneg ht.1 x₀ y)]
        ring
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _), heq]
      have hdiff_le : |g y - g x₀| ≤ |g y| + |g x₀| := by
        simpa [sub_eq_add_neg] using abs_add_le (g y) (-g x₀)
      have htrunc_nn : 0 ≤ hermiteTruncKernel d m σ x₀ y := by
        rw [hermiteTruncKernel_def]
        exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
          div_nonneg (hermiteHeatKernel_nonneg ht.1 x₀ y) (Real.rpow_nonneg ht.1.le _)
      calc |g y - g x₀| * hermiteTruncKernel d m σ x₀ y
          ≤ (|g y| + |g x₀|) * (c_g * Real.exp (-(1 / 2 + γ) * ‖y‖ ^ 2)) :=
            mul_le_mul hdiff_le hk.2 htrunc_nn (by positivity)
        _ ≤ (|g y| + |g x₀|) * (c_g * (C_e * hermiteWeight d m σ y)) := by
            gcongr; exact h_expw y
        _ = (c_g * C_e) * ((|g y| + |g x₀|) * hermiteWeight d m σ y) := by ring
  refine IntegrableOn.congr_fun hG_int.integral_prod_left (fun t _ ↦ ?_) measurableSet_Ioo
  rw [show (fun y ↦ G (t, y)) = fun y ↦
      (t ^ (1 + σ))⁻¹ * (hermiteHeatKernel d m t x₀ y * (g y - g x₀)) by
    ext y; dsimp only [G]; ring, integral_const_mul, div_eq_inv_mul]

private lemma integrableOn_Ioo_hermiteHeatKernel_sub_aux {d : ℕ} {m σ : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (x₀ : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_w : weightedL1 (hermiteWeight d m σ) g)
    (h_loc : IntegrableOn (fun t : ℝ ↦
        localHeatDiffIntegral (hermiteHeatKernel d m) (11 * max ‖x₀‖ 1) g x₀ t / t ^ (1 + σ))
      (Set.Ioo 0 hermiteCutoffA) volume) :
    IntegrableOn (fun t : ℝ ↦
        (∫ y, hermiteHeatKernel d m t x₀ y * (g y - g x₀)) / t ^ (1 + σ))
      (Set.Ioo 0 hermiteCutoffA) volume := by
  have hfar := integrableOn_Ioo_far_hermiteHeatKernel_sub hm hσ0 x₀ hg_w
  refine IntegrableOn.congr_fun (h_loc.add hfar)
    (fun t (ht : t ∈ Set.Ioo 0 hermiteCutoffA) ↦ ?_) measurableSet_Ioo
  obtain ⟨C_w, _, hCw⟩ := exists_hermiteHeatKernel_le_hermiteWeight (d := d) hm σ ht.1 x₀
  have hg_int := (weightedL1_def _ _).mp hg_w
  have hm_k : Measurable (fun y ↦ hermiteHeatKernel d m t x₀ y) :=
    (measurable_hermiteHeatKernel_uncurry d m x₀).comp (measurable_const.prodMk measurable_id)
  have hg_meas : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_mul_pos hg_int.aestronglyMeasurable
      (measurable_hermiteWeight d m σ) (hermiteWeight_pos d m σ)
  have hint1 : Integrable (fun y ↦ hermiteHeatKernel d m t x₀ y * g y) := by
    refine ((hg_int.norm.const_mul C_w).mono' (hm_k.aestronglyMeasurable.mul hg_meas)
      (Filter.Eventually.of_forall fun y ↦ ?_))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (hermiteHeatKernel_nonneg ht.1 x₀ y),
      abs_of_nonneg (hermiteWeight_nonneg d m σ y)]
    calc hermiteHeatKernel d m t x₀ y * |g y|
        ≤ (C_w * hermiteWeight d m σ y) * |g y| := by gcongr; exact hCw y
      _ = C_w * (|g y| * hermiteWeight d m σ y) := by ring
  have hint2 : Integrable (fun y ↦ hermiteHeatKernel d m t x₀ y * g x₀) := by
    refine (((integrable_hermiteWeight hm hσ0.le).const_mul (C_w * |g x₀|)).mono'
      (hm_k.aestronglyMeasurable.mul aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun y ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hermiteHeatKernel_nonneg ht.1 x₀ y)]
    calc hermiteHeatKernel d m t x₀ y * |g x₀|
        ≤ (C_w * hermiteWeight d m σ y) * |g x₀| := by gcongr; exact hCw y
      _ = C_w * |g x₀| * hermiteWeight d m σ y := by ring
  have hint_tot : Integrable (fun y ↦ hermiteHeatKernel d m t x₀ y * (g y - g x₀)) :=
    (hint1.sub hint2).congr (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  have hsplit := integral_add_compl
    (measurableSet_ball : MeasurableSet (Metric.ball x₀ (11 * max ‖x₀‖ 1))) hint_tot
  dsimp only [Pi.add_apply]
  rw [localHeatDiffIntegral_def, ← add_div, hsplit]

private lemma integrableOn_Ioo_hermiteHeatKernel_sub_of_strict {d : ℕ} {m σ : ℝ}
    (hm : -(d : ℝ) ≤ m) (hσ0 : 0 < σ) (x₀ : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_w : weightedL1 (hermiteWeight d m σ) g)
    (hg_sm : IsStrictlyAlphaSmoothAt (2 * σ) g x₀) :
    IntegrableOn (fun t : ℝ ↦
        (∫ y, hermiteHeatKernel d m t x₀ y * (g y - g x₀)) / t ^ (1 + σ))
      (Set.Ioo 0 hermiteCutoffA) volume := by
  set δ : ℝ := 11 * max ‖x₀‖ 1
  have hδ : 0 < δ := by positivity [le_max_right ‖x₀‖ 1]
  obtain ⟨C_k, _, hCk⟩ := exists_hermiteHeatKernel_le (d := d) hm
  obtain ⟨c_sz, hc_sz, h_sz⟩ := exists_hermiteTruncKernel_le (d := d) hm hσ0
  obtain ⟨c_sm, hc_sm, h_sm⟩ :=
    exists_integral_abs_hermiteHeatKernel_sub_le_of_radius (d := d) hm hσ0 hδ x₀
  have h_loc := integrableOn_localHeatDiffIntegral_of_isStrictlyAlphaSmoothAt hδ
    measurableSet_Ioo (fun _ ht ↦ ht.1) (measurable_hermiteHeatKernel_uncurry d m x₀)
    (fun _ ht y ↦ hermiteHeatKernel_nonneg ht.1 x₀ y)
    (fun t ht ↦ ⟨C_k * (1 + t ^ (-(d : ℝ) / 2)), fun y _ ↦ hCk t ht.1 x₀ y⟩)
    ⟨c_sz, hc_sz, fun y _ hy0 ↦ by
      have hxp : x₀ ≠ x₀ + y := fun h ↦ hy0 (by simpa using h.symm)
      have hnp : ‖x₀ - (x₀ + y)‖ = ‖y‖ := by rw [show x₀ - (x₀ + y) = -y by abel, norm_neg]
      obtain ⟨hint, hle⟩ := h_sz x₀ (x₀ + y) hxp
      rw [hermiteTruncKernel_def, hnp] at hle
      exact ⟨hint, hle⟩⟩
    ⟨c_sm, hc_sm, fun y hyδ hy0 ↦ h_sm y hyδ hy0⟩
    hg_sm
  exact integrableOn_Ioo_hermiteHeatKernel_sub_aux hm hσ0 x₀ hg_w h_loc

private lemma isFractionalAdmissible_hermite_of_Ioo_sub {d : ℕ} {m σ : ℝ}
    (hm : -(d : ℝ) ≤ m) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf_w : weightedL1 (hermiteWeight d m σ) f)
    (hf_sub : IntegrableOn (fun t : ℝ ↦
        (∫ y, hermiteHeatKernel d m t x₀ y * (f y - f x₀)) / t ^ (1 + σ))
      (Set.Ioo 0 hermiteCutoffA) volume) :
    IsFractionalAdmissible (hermiteHeatKernel d m) σ f x₀ := by
  obtain ⟨C_k, hC_k, hCk⟩ := exists_hermiteHeatKernel_le (d := d) hm
  obtain ⟨_, _, c₂, hc₂, hpk1⟩ :=
    exists_bounds_hermitePoissonKernel hm hσ0 hσ1 zero_lt_one x₀
  have hIoi := integrableOn_Ioi_heatSemigroup_sub hσ0 hermiteCutoffA_pos
    (measurable_hermiteHeatKernel_uncurry d m x₀)
    (fun s hs y ↦ hermiteHeatKernel_nonneg hs x₀ y)
    ⟨C_k, hC_k, fun s hs y ↦ hCk s hs x₀ y⟩
    (measurable_hermiteWeight d m σ) (hermiteWeight_pos d m σ)
    ⟨c₂, hc₂, fun y ↦ (hpk1 y).2⟩ hf_w
  have hψ_w : weightedL1 (hermiteWeight d m σ) (hermiteGroundState d) :=
    (weightedL1_def _ _).mpr (integrable_hermiteGroundState_mul_hermiteWeight d m σ)
  have hψ_sub := integrableOn_Ioo_hermiteHeatKernel_sub_of_strict hm hσ0 x₀ hψ_w
    (isStrictlyAlphaSmoothAt_hermiteGroundState hσ0 hσ1 x₀)
  have hψ_adm := (isFractionalAdmissible_def _ _ _ _).mp
    (isFractionalAdmissible_hermiteGroundState hm hσ0 hσ1 x₀)
  have hψ_Ioo : IntegrableOn (fun t : ℝ ↦
      (heatSemigroup (hermiteHeatKernel d m) t (hermiteGroundState d) x₀ -
        hermiteGroundState d x₀) / t ^ (1 + σ))
      (Set.Ioo 0 hermiteCutoffA) volume :=
    hψ_adm.mono_set Set.Ioo_subset_Ioi_self
  have hψ0 : hermiteGroundState d x₀ ≠ 0 := (hermiteGroundState_pos d x₀).ne'
  have hIoo : IntegrableOn (fun t : ℝ ↦
      (heatSemigroup (hermiteHeatKernel d m) t f x₀ - f x₀) / t ^ (1 + σ))
      (Set.Ioo 0 hermiteCutoffA) volume := by
    have hcomb := ((hf_sub.const_mul (hermiteGroundState d x₀)).sub
      (hψ_sub.const_mul (f x₀))).add (hψ_Ioo.const_mul (f x₀))
    have hcomb_scaled : IntegrableOn
        (fun t ↦ (hermiteGroundState d x₀)⁻¹ *
          ((hermiteGroundState d x₀ *
              ((∫ y, hermiteHeatKernel d m t x₀ y * (f y - f x₀)) / t ^ (1 + σ)) -
            f x₀ *
              ((∫ y, hermiteHeatKernel d m t x₀ y *
                  (hermiteGroundState d y - hermiteGroundState d x₀)) / t ^ (1 + σ))) +
           f x₀ *
              ((heatSemigroup (hermiteHeatKernel d m) t (hermiteGroundState d) x₀ -
                hermiteGroundState d x₀) / t ^ (1 + σ))))
        (Set.Ioo 0 hermiteCutoffA) volume :=
      hcomb.const_mul (hermiteGroundState d x₀)⁻¹
    refine IntegrableOn.congr_fun hcomb_scaled
      (fun t (ht : t ∈ Set.Ioo 0 hermiteCutoffA) ↦ ?_) measurableSet_Ioo
    obtain ⟨C_w, _, hCw⟩ := exists_hermiteHeatKernel_le_hermiteWeight (d := d) hm σ ht.1 x₀
    have hm_k : Measurable (fun y ↦ hermiteHeatKernel d m t x₀ y) :=
      (measurable_hermiteHeatKernel_uncurry d m x₀).comp (measurable_const.prodMk measurable_id)
    have hint_k : Integrable (fun y ↦ hermiteHeatKernel d m t x₀ y) := by
      refine ((integrable_hermiteWeight hm hσ0.le).const_mul C_w).mono'
        hm_k.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (hermiteHeatKernel_nonneg ht.1 x₀ y)]
      exact hCw y
    have h_int_f : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        weightedL1 (hermiteWeight d m σ) g →
        ∫ y, hermiteHeatKernel d m t x₀ y * (g y - g x₀) =
          heatSemigroup (hermiteHeatKernel d m) t g x₀ -
            g x₀ * ∫ y, hermiteHeatKernel d m t x₀ y := by
      intro g hg
      have hg_int := (weightedL1_def _ _).mp hg
      have hg_meas : AEStronglyMeasurable g volume :=
        aestronglyMeasurable_of_mul_pos hg_int.aestronglyMeasurable
          (measurable_hermiteWeight d m σ) (hermiteWeight_pos d m σ)
      have hint1 : Integrable (fun y ↦ hermiteHeatKernel d m t x₀ y * g y) := by
        refine ((hg_int.norm.const_mul C_w).mono' (hm_k.aestronglyMeasurable.mul hg_meas)
          (Filter.Eventually.of_forall fun y ↦ ?_))
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (hermiteHeatKernel_nonneg ht.1 x₀ y),
          abs_of_nonneg (hermiteWeight_nonneg d m σ y)]
        calc hermiteHeatKernel d m t x₀ y * |g y|
            ≤ (C_w * hermiteWeight d m σ y) * |g y| := by gcongr; exact hCw y
          _ = C_w * (|g y| * hermiteWeight d m σ y) := by ring
      have hint2 : Integrable (fun y ↦ hermiteHeatKernel d m t x₀ y * g x₀) :=
        hint_k.mul_const (g x₀)
      rw [show (fun y ↦ hermiteHeatKernel d m t x₀ y * (g y - g x₀)) =
          fun y ↦ hermiteHeatKernel d m t x₀ y * g y - hermiteHeatKernel d m t x₀ y * g x₀ by
        ext y; ring, integral_sub hint1 hint2, heatSemigroup_def, integral_mul_const]
      ring
    rw [h_int_f f hf_w, h_int_f (hermiteGroundState d) hψ_w]
    field_simp
    ring
  exact isFractionalAdmissible_of_integrableOn_Ioo hermiteCutoffA_pos hIoo hIoi

/-- Global `L^σ`-admissibility for the Hermite operator `L = -Δ + ‖x‖² + m` (`m ≥ -d`,
`σ ∈ (0, 1)`): every `f ∈ L¹(Φ_σ) ∩ 𝒟_st^{2σ}(x₀)` is globally `L^σ`-admissible at `x₀`. -/
theorem isFractionalAdmissible_hermite {d : ℕ} {m σ : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf_w : weightedL1 (hermiteWeight d m σ) f)
    (hf_sm : IsStrictlyAlphaSmoothAt (2 * σ) f x₀) :
    IsFractionalAdmissible (hermiteHeatKernel d m) σ f x₀ :=
  isFractionalAdmissible_hermite_of_Ioo_sub hm hσ0 hσ1 hf_w
    (integrableOn_Ioo_hermiteHeatKernel_sub_of_strict hm hσ0 x₀ hf_w hf_sm)

/-- **Pointwise convergence for fractional powers of Hermite operators (`Theorem 1.1`)**:
for `L = -Δ + ‖x‖² + m` with `m ≥ -d`, `σ ∈ (0, 1)`, and `f ∈ L¹(Φ_σ) ∩ 𝒟_st^{2σ}(x₀)`,
`L^σ f(x₀)` is well-defined as an absolutely convergent Bochner integral (`IsFractionalAdmissible`)
and equals the Stinga–Torrea boundary derivative limit
`-c_σ lim_{t → 0⁺} t^{1 - 2 σ} ∂_t P^σ_t f(x₀)`. -/
theorem hermite_fractionalPower_eq_stingaTorrea {d : ℕ} {m σ : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hf_w : weightedL1 (hermiteWeight d m σ) f)
    (hf_sm : IsStrictlyAlphaSmoothAt (2 * σ) f x₀) :
    IsFractionalAdmissible (hermiteHeatKernel d m) σ f x₀ ∧
      Tendsto (fun t : ℝ ↦ -stingaTorreaConst σ * t ^ (1 - 2 * σ) *
          deriv (fun τ ↦ poissonSemigroup (hermiteHeatKernel d m) σ τ f x₀) t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fractionalPower (hermiteHeatKernel d m) σ f x₀)) := by
  have hadm := isFractionalAdmissible_hermite hm hσ0 hσ1 hf_w hf_sm
  obtain ⟨C_k, hC_k, hCk⟩ := exists_hermiteHeatKernel_le (d := d) hm
  refine ⟨hadm, tendsto_stingaTorrea_poissonSemigroup hσ0 hσ1
    (measurable_hermiteHeatKernel_uncurry d m x₀)
    (fun s hs y ↦ hermiteHeatKernel_nonneg hs x₀ y)
    ⟨C_k, hC_k, fun s hs y ↦ hCk s hs x₀ y⟩
    (measurable_hermiteWeight d m σ) (hermiteWeight_pos d m σ)
    (fun τ hτ ↦ by
      obtain ⟨_, _, c₂, hc₂, hpk⟩ := exists_bounds_hermitePoissonKernel hm hσ0 hσ1 hτ x₀
      exact ⟨c₂, hc₂, fun y ↦ (hpk y).2⟩)
    hf_w hadm⟩

/-- Global `L^σ`-admissibility at the origin `x₀ = 0` under the weaker smoothness hypothesis
`f ∈ L¹(Φ_σ) ∩ 𝒟^{2σ}(0)` (`Remark 3.9`). -/
theorem isFractionalAdmissible_hermite_zero {d : ℕ} {m σ : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_w : weightedL1 (hermiteWeight d m σ) f)
    (hf_sm : IsAlphaSmoothAt (2 * σ) f 0) :
    IsFractionalAdmissible (hermiteHeatKernel d m) σ f 0 := by
  set δ : ℝ := 11 * max ‖(0 : EuclideanSpace ℝ (Fin d))‖ 1
  have hδ : 0 < δ := by positivity [le_max_right ‖(0 : EuclideanSpace ℝ (Fin d))‖ 1]
  obtain ⟨C_k, _, hCk⟩ := exists_hermiteHeatKernel_le (d := d) hm
  obtain ⟨c_sz, hc_sz, h_sz⟩ := exists_hermiteTruncKernel_le (d := d) hm hσ0
  have h_loc := integrableOn_localHeatDiffIntegral_of_radial_isAlphaSmoothAt hδ
    measurableSet_Ioo (fun _ ht ↦ ht.1) (measurable_hermiteHeatKernel_uncurry d m 0)
    (fun _ ht y ↦ hermiteHeatKernel_nonneg ht.1 0 y)
    (fun s _ z ↦ by simpa using (hermiteHeatKernel_zero_neg d m s z).symm)
    (fun t ht ↦ ⟨C_k * (1 + t ^ (-(d : ℝ) / 2)), fun y _ ↦ hCk t ht.1 0 y⟩)
    ⟨c_sz, hc_sz, fun y _ hy0 ↦ by
      have hxp : (0 : EuclideanSpace ℝ (Fin d)) ≠ 0 + y := fun h ↦ hy0 (by simpa using h.symm)
      have hnp : ‖(0 : EuclideanSpace ℝ (Fin d)) - (0 + y)‖ = ‖y‖ := by simp
      obtain ⟨hint, hle⟩ := h_sz 0 (0 + y) hxp
      rw [hermiteTruncKernel_def, hnp] at hle
      exact ⟨hint, hle⟩⟩
    hf_sm
  exact isFractionalAdmissible_hermite_of_Ioo_sub hm hσ0 hσ1 hf_w
    (integrableOn_Ioo_hermiteHeatKernel_sub_aux hm hσ0 0 hf_w h_loc)

/-- **Pointwise convergence at the origin `x₀ = 0` (`Remark 3.9`)**:
when `x₀ = 0`, `Theorem 1.1` holds under the weaker smoothness assumption
`f ∈ L¹(Φ_σ) ∩ 𝒟^{2σ}(0)`. -/
theorem hermite_fractionalPower_eq_stingaTorrea_zero {d : ℕ} {m σ : ℝ} (hm : -(d : ℝ) ≤ m)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_w : weightedL1 (hermiteWeight d m σ) f)
    (hf_sm : IsAlphaSmoothAt (2 * σ) f 0) :
    IsFractionalAdmissible (hermiteHeatKernel d m) σ f 0 ∧
      Tendsto (fun t : ℝ ↦ -stingaTorreaConst σ * t ^ (1 - 2 * σ) *
          deriv (fun τ ↦ poissonSemigroup (hermiteHeatKernel d m) σ τ f 0) t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fractionalPower (hermiteHeatKernel d m) σ f 0)) := by
  have hadm := isFractionalAdmissible_hermite_zero hm hσ0 hσ1 hf_w hf_sm
  obtain ⟨C_k, hC_k, hCk⟩ := exists_hermiteHeatKernel_le (d := d) hm
  refine ⟨hadm, tendsto_stingaTorrea_poissonSemigroup hσ0 hσ1
    (measurable_hermiteHeatKernel_uncurry d m 0)
    (fun s hs y ↦ hermiteHeatKernel_nonneg hs 0 y)
    ⟨C_k, hC_k, fun s hs y ↦ hCk s hs 0 y⟩
    (measurable_hermiteWeight d m σ) (hermiteWeight_pos d m σ)
    (fun τ hτ ↦ by
      obtain ⟨_, _, c₂, hc₂, hpk⟩ := exists_bounds_hermitePoissonKernel hm hσ0 hσ1 hτ 0
      exact ⟨c₂, hc₂, fun y ↦ (hpk y).2⟩)
    hf_w hadm⟩

end MainHermiteTheorem

end Papers.arxiv_2211_06359

end
