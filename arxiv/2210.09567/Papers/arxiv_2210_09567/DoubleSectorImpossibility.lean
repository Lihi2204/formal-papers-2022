module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2210_09567.Domains

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2210_09567.DoubleSectorHarmonicBounds
import Papers.arxiv_2210_09567.DoubleSectorPositive
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Impossibility of Interior Geometric Convergence on Wide Double Sectors

Proof of Lemma 2 (`\label{EstimPol}`) and the impossibility half ($\alpha > 1 - \alpha$) of
Theorem 2 (`\label{AngleDom}`) in `arXiv:2210.09567v1`, together with the combined
near-best dichotomy `doubleSector_nearBest_dichotomy` and a non-vacuity witness for
`rightSectorId` at $\alpha = 2/3$, $R = 1$.

## Main declarations

* `Papers.«arxiv-2210.09567».exists_doubleSector_poly_exp_bound`: Lemma 2 (`\label{EstimPol}`),
  estimating $|Q(z)|$ near $0$ by $C \exp(-c' n |z|^{1/\widetilde{\alpha}} + c'' n |z|^{1/\beta})$
  when $\beta = 1 - \alpha < \widetilde{\alpha} < \alpha$.
* `Papers.«arxiv-2210.09567».not_exists_nearBestPolySeq_doubleSector_gt`: Theorem 2
  (`\label{AngleDom}`), case $\alpha > 1 - \alpha$: no near-best polynomial sequence can
  converge geometrically on every compact subset of $\mathrm{int}(K)$ when $f \in A(K)$ is not
  analytic at $0$.
* `Papers.«arxiv-2210.09567».doubleSector_nearBest_dichotomy`: full iff characterization
  of Theorem 2 (`\label{AngleDom}`) across $0 < \alpha < 1$.
* `Papers.«arxiv-2210.09567».not_exists_nearBestPolySeq_rightSectorId_two_thirds`: concrete
  non-vacuity instantiation at $\alpha = 2/3$, $R = 1$, $f = \mathrm{rightSectorId}$.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`):
* Section 1, lines 96--102 (`\label{AngleDom}`) and Section 4, lines 349--456 (`\label{EstimPol}`).

-/

public section

namespace Papers.arxiv_2210_09567

open Complex Filter InnerProductSpace Metric Polynomial Real Set TauCeti Topology
open scoped Real

/-! ### 1. Shifted-Cone Harmonic Barrier and Lemma 2 (`\label{EstimPol}`) -/

private lemma poly_eval_eq_zero_of_mem_open {Q : ℂ[X]} {U : Set ℂ} (hU : IsOpen U)
    (hUne : U.Nonempty) (hQ : ∀ z ∈ U, Q.eval z = 0) : ∀ z : ℂ, Q.eval z = 0 := by
  obtain ⟨z₀, hz₀⟩ := hUne
  have hana : AnalyticOnNhd ℂ (fun z ↦ Q.eval z) univ :=
    (analyticOnNhd_iff_differentiableOn isOpen_univ).mpr Q.differentiableOn
  have hev : (fun z ↦ Q.eval z) =ᶠ[𝓝 z₀] 0 :=
    Filter.Eventually.mono (hU.mem_nhds hz₀) hQ
  intro z
  exact hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z₀) hev
    (mem_univ z)

private lemma tan_abs_arg_eq_div_re {ζ : ℂ} (hre : 0 < ζ.re) :
    Real.tan |ζ.arg| = |ζ.im| / ζ.re := by
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hre
  have harg_lt : |ζ.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan_arg : Real.tan ζ.arg = ζ.im / ζ.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hζ_ne,
      div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hζ_ne)]
  rcases le_total 0 ζ.arg with h0 | h0
  · have him_nn : 0 ≤ ζ.im := by
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [(abs_lt.mp harg_lt).2, Real.pi_pos])
      have := (div_eq_iff (norm_ne_zero_iff.mpr hζ_ne)).mp (Complex.sin_arg ζ).symm
      nlinarith [norm_nonneg ζ]
    rw [abs_of_nonneg h0, abs_of_nonneg him_nn, htan_arg]
  · have him_np : ζ.im ≤ 0 := by
      have hsin : Real.sin ζ.arg ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
          (by linarith [(abs_lt.mp harg_lt).1, Real.pi_pos])
        rwa [Real.sin_neg, Left.nonneg_neg_iff] at this
      have := (div_eq_iff (norm_ne_zero_iff.mpr hζ_ne)).mp (Complex.sin_arg ζ).symm
      nlinarith [norm_nonneg ζ]
    rw [abs_of_nonpos h0, Real.tan_neg, htan_arg, abs_of_nonpos him_np, neg_div]

private lemma abs_arg_le_of_pos_re_abs_im_le {ζ : ℂ} (hre : 0 < ζ.re) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (him : |ζ.im| ≤ ζ.re * Real.tan θ) :
    |ζ.arg| ≤ θ := by
  have harg_lt : |ζ.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hmono := Real.strictMonoOn_tan.le_iff_le
    ⟨by linarith [abs_nonneg ζ.arg, Real.pi_pos], harg_lt⟩
    ⟨by linarith [hθ₀, Real.pi_pos], hθ₁⟩
  rw [← hmono, tan_abs_arg_eq_div_re hre, div_le_iff₀ hre, mul_comm]
  exact him

private lemma abs_arg_eq_of_pos_re_abs_im_eq {ζ : ℂ} (hre : 0 < ζ.re) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (him : |ζ.im| = ζ.re * Real.tan θ) :
    |ζ.arg| = θ := by
  have harg_lt : |ζ.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan : Real.tan |ζ.arg| = Real.tan θ := by
    rw [tan_abs_arg_eq_div_re hre, him, mul_div_cancel_left₀ _ hre.ne']
  exact Real.strictMonoOn_tan.injOn
    ⟨by linarith [abs_nonneg ζ.arg, Real.pi_pos], harg_lt⟩
    ⟨by linarith [hθ₀, Real.pi_pos], hθ₁⟩ htan

private lemma exists_doubleSector_poly_exp_bound_right {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hα_gt : 1 - α < α) (hR : 0 < R) {V : Set ℂ} (hV_open : IsOpen V)
    (hV_pos : (V ∩ doubleSectorRightInterior α R).Nonempty) {c tildeα : ℝ} (hc : 0 < c)
    (htildeα_gt : 1 - α < tildeα) (htildeα_lt : tildeα < α) :
    ∃ c' c'' ε : ℝ, 0 < c' ∧ 0 < c'' ∧ 0 < ε ∧
      ∀ (n : ℕ) (Q : ℂ[X]), 1 ≤ n → Q.natDegree ≤ n → ∀ C : ℝ, 0 ≤ C →
        (∀ z ∈ doubleSectorSet α R, ‖Q.eval z‖ ≤ C) →
        (∀ z ∈ closure V, ‖Q.eval z‖ ≤ C * Real.exp (-c * n)) →
        ∀ z : ℂ, ‖z‖ ≤ ε →
          ‖Q.eval z‖ ≤ C * Real.exp (-c' * n * ‖z‖ ^ (1 / tildeα) +
            c'' * n * ‖z‖ ^ (1 / (1 - α))) := by
  set β : ℝ := 1 - α
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have htildeα₀ : 0 < tildeα := hβ_pos.trans htildeα_gt
  obtain ⟨r₀, w₀, c₁, hr₀_pos, hr₀_le, hw₀_pos, hw₀_le, hc₁_pos, -, harc_decay⟩ :=
    exists_doubleSector_arcBox_poly_decay hα₀ hα₁ hR hV_open hV_pos hc htildeα₀ htildeα_lt
  set M_ext : ℝ := 32 * Real.log 3 * R ^ (-(1 / β))
  have hM_ext : 0 < M_ext := by
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  set t₁ : ℝ := Real.tan (tildeα * Real.pi / 2)
  set t₂ : ℝ := Real.tan (α * Real.pi / 2)
  have ht₁_ioo : tildeα * Real.pi / 2 ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have ht₂_ioo : α * Real.pi / 2 ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have ht₁_pos : 0 < t₁ := Real.tan_pos_of_pos_of_lt_pi_div_two ht₁_ioo.1 ht₁_ioo.2
  have ht₂_pos : 0 < t₂ := Real.tan_pos_of_pos_of_lt_pi_div_two ht₂_ioo.1 ht₂_ioo.2
  have ht₁_lt_t₂ : t₁ < t₂ :=
    Real.strictMonoOn_tan ⟨by linarith [ht₁_ioo.1, Real.pi_pos], ht₁_ioo.2⟩
      ⟨by linarith [ht₂_ioo.1, Real.pi_pos], ht₂_ioo.2⟩ (by nlinarith [Real.pi_pos])
  set tan_diff : ℝ := t₂ - t₁
  have htan_diff : 0 < tan_diff := sub_pos.mpr ht₁_lt_t₂
  set t_third : ℝ := Real.tan (tildeα * Real.pi / 3)
  have ht_third_ioo : tildeα * Real.pi / 3 ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have ht_third_pos : 0 < t_third :=
    Real.tan_pos_of_pos_of_lt_pi_div_two ht_third_ioo.1 ht_third_ioo.2
  have ht_third_lt : t_third < t₁ :=
    Real.strictMonoOn_tan ⟨by linarith [ht_third_ioo.1, Real.pi_pos], ht_third_ioo.2⟩
      ⟨by linarith [ht₁_ioo.1, Real.pi_pos], ht₁_ioo.2⟩ (by nlinarith [Real.pi_pos])
  set C_sh : ℝ := 1 + 2 / t_third
  have hC_sh_gt : 1 < C_sh := by dsimp [C_sh]; linarith [div_pos zero_lt_two ht_third_pos]
  have hC_sh_pos : 0 < C_sh := by linarith
  set c_tilde : ℝ := 1 + t₂ * (1 + t₁) / tan_diff
  have hc_tilde_pos : 0 < c_tilde := by positivity
  set c' : ℝ := c₁ * (1 / 2) * ((C_sh - 1) / r₀) ^ (1 / tildeα)
  have hc'_pos : 0 < c' := by
    have : 0 < (C_sh - 1) / r₀ := div_pos (sub_pos.mpr hC_sh_gt) hr₀_pos
    positivity
  set c'' : ℝ := M_ext * (c_tilde * C_sh) ^ (1 / β)
  have hc''_pos : 0 < c'' := by positivity
  set ε : ℝ := min (w₀ / C_sh) (min (r₀ / (2 * (1 + C_sh)))
    ((R * (1 / 2 : ℝ) ^ β) / (c_tilde * C_sh)))
  have hε_pos : 0 < ε := by
    have : 0 < (R * (1 / 2 : ℝ) ^ β) / (c_tilde * C_sh) := by positivity
    exact lt_min (div_pos hw₀_pos hC_sh_pos) (lt_min (div_pos hr₀_pos (by positivity)) this)
  refine ⟨c', c'', ε, hc'_pos, hc''_pos, hε_pos, ?_⟩
  intro n Q h1n hdeg C hC_nn hK hV z hz_ball
  rcases eq_or_lt_of_le hC_nn with rfl | hC
  · have hQ_zero : ∀ y : ℂ, Q.eval y = 0 := by
      have hopen : IsOpen (V ∩ doubleSectorRightInterior α R) := by
        rw [doubleSectorRightInterior_def]
        exact hV_open.inter
          (isOpen_interior.inter (isOpen_lt continuous_const Complex.continuous_re))
      refine poly_eval_eq_zero_of_mem_open hopen hV_pos fun y hy ↦ ?_
      have hle := hK y (interior_subset (mem_doubleSectorRightInterior_iff.mp hy.2).1)
      rw [norm_le_zero_iff] at hle
      exact hle
    simp [hQ_zero z]
  rcases eq_or_ne z 0 with rfl | hz_ne
  · have h0K : (0 : ℂ) ∈ doubleSectorSet α R := zero_mem_doubleSectorSet α hR.le
    have h01 : (0 : ℝ) ^ (1 / tildeα) = 0 := Real.zero_rpow (one_div_ne_zero htildeα₀.ne')
    have h02 : (0 : ℝ) ^ (1 / (1 - α)) = 0 := Real.zero_rpow (one_div_ne_zero hβ_pos.ne')
    rw [norm_zero, h01, h02]
    simpa using hK 0 h0K
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  set w : ℝ := C_sh * ‖z‖
  have hw_pos : 0 < w := mul_pos hC_sh_pos hz_norm_pos
  have hw_le_w₀ : w ≤ w₀ := by
    have hz1 : ‖z‖ ≤ w₀ / C_sh := hz_ball.trans (min_le_left _ _)
    exact (le_div_iff₀' hC_sh_pos).mp hz1
  have hsh_le_r₀ : (1 + C_sh) * ‖z‖ ≤ r₀ / 2 := by
    have hz2 : ‖z‖ ≤ r₀ / (2 * (1 + C_sh)) :=
      hz_ball.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc (1 + C_sh) * ‖z‖ ≤ (1 + C_sh) * (r₀ / (2 * (1 + C_sh))) :=
          mul_le_mul_of_nonneg_left hz2 (by positivity)
      _ = r₀ / 2 := by field_simp [(by positivity : 1 + C_sh ≠ 0)]
  have hctilde_w_le : c_tilde * w ≤ R * (1 / 2 : ℝ) ^ β := by
    have hz3 : ‖z‖ ≤ (R * (1 / 2 : ℝ) ^ β) / (c_tilde * C_sh) :=
      hz_ball.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc c_tilde * w = (c_tilde * C_sh) * ‖z‖ := by dsimp [w]; ring
      _ ≤ (c_tilde * C_sh) * ((R * (1 / 2 : ℝ) ^ β) / (c_tilde * C_sh)) :=
          mul_le_mul_of_nonneg_left hz3 (by positivity)
      _ = R * (1 / 2 : ℝ) ^ β := mul_div_cancel₀ _ (by positivity)
  let M' : Set ℂ :=
    {y : ℂ | ‖y + (w : ℂ)‖ < r₀ ∧ |(y + (w : ℂ)).im| < (y + (w : ℂ)).re * t₁}
  have hM'_open : IsOpen M' :=
    (isOpen_lt (continuous_id.add continuous_const).norm continuous_const).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp
        (continuous_id.add continuous_const)))
        ((Complex.continuous_re.comp (continuous_id.add continuous_const)).mul continuous_const))
  have hM'_bdd : Bornology.IsBounded M' := by
    refine (isBounded_ball (x := (0 : ℂ)) (r := r₀ + w + 1)).subset fun y hy ↦ ?_
    rw [mem_ball_zero_iff]
    calc ‖y‖ = ‖(y + (w : ℂ)) - (w : ℂ)‖ := by ring_nf
      _ ≤ ‖y + (w : ℂ)‖ + ‖(w : ℂ)‖ := norm_sub_le _ _
      _ = ‖y + (w : ℂ)‖ + w := by rw [Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
      _ < r₀ + w + 1 := by linarith [hy.1]
  have hM'_cl : closure M' ⊆
      {y : ℂ | ‖y + (w : ℂ)‖ ≤ r₀ ∧ |(y + (w : ℂ)).im| ≤ (y + (w : ℂ)).re * t₁} :=
    closure_minimal (fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩)
      ((isClosed_le (continuous_id.add continuous_const).norm continuous_const).inter
        (isClosed_le (continuous_abs.comp (Complex.continuous_im.comp
          (continuous_id.add continuous_const)))
          ((Complex.continuous_re.comp (continuous_id.add continuous_const)).mul continuous_const)))
  let h : ℂ → ℝ := fun y ↦ (((y + (w : ℂ)) / (r₀ : ℂ)) ^ ((1 / tildeα : ℝ) : ℂ)).re
  have hh_harm : HarmonicOnNhd h M' := fun y hy ↦ by
    have hre_pos : 0 < (y + (w : ℂ)).re := by
      have : 0 < (y + (w : ℂ)).re * t₁ := lt_of_le_of_lt (abs_nonneg _) hy.2
      exact pos_of_mul_pos_left this ht₁_pos.le
    have hslit : (y + (w : ℂ)) / (r₀ : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      refine Or.inl ?_
      rw [Complex.div_ofReal_re]
      exact div_pos hre_pos hr₀_pos
    have hana : AnalyticAt ℂ
        (fun x ↦ ((x + (w : ℂ)) / (r₀ : ℂ)) ^ ((1 / tildeα : ℝ) : ℂ)) y :=
      (((analyticAt_id.add analyticAt_const).div_const).cpow analyticAt_const hslit)
    exact hana.harmonicAt_re
  have hzero_cpow : (0 : ℂ) ^ ((1 / tildeα : ℝ) : ℂ) = 0 :=
    Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (one_div_ne_zero htildeα₀.ne'))
  have hh_cont : ContinuousOn h (closure M') := fun y hy ↦ by
    have hcl := hM'_cl hy
    rcases eq_or_ne (y + (w : ℂ)) 0 with hyw | hyw
    · have hy_eq : y = -(w : ℂ) := eq_neg_of_add_eq_zero_left hyw
      have hh_val : h y = 0 := by
        dsimp [h]
        rw [hyw, zero_div, hzero_cpow, Complex.zero_re]
      rw [ContinuousWithinAt, hh_val, Metric.tendsto_nhds]
      intro η hη
      have hpos : 0 < r₀ * η ^ tildeα := mul_pos hr₀_pos (Real.rpow_pos_of_pos hη _)
      refine eventually_nhdsWithin_of_eventually_nhds
        (Filter.Eventually.mono (Metric.ball_mem_nhds y hpos) fun x hx ↦ ?_)
      rw [Real.dist_eq, sub_zero]
      have hdist_lt : ‖x + (w : ℂ)‖ < r₀ * η ^ tildeα := by
        simpa [dist_eq_norm, hy_eq, sub_neg_eq_add] using hx
      have hdiv_lt : ‖x + (w : ℂ)‖ / r₀ < η ^ tildeα := (div_lt_iff₀' hr₀_pos).mpr hdist_lt
      have hnorm_h : |h x| ≤ (‖x + (w : ℂ)‖ / r₀) ^ (1 / tildeα) := by
        refine (Complex.abs_re_le_norm _).trans_eq ?_
        rw [Complex.norm_cpow_real, norm_div, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      have hpow_lt : (‖x + (w : ℂ)‖ / r₀) ^ (1 / tildeα) < (η ^ tildeα) ^ (1 / tildeα) :=
        Real.rpow_lt_rpow (div_nonneg (norm_nonneg _) hr₀_pos.le) hdiv_lt (one_div_pos.mpr htildeα₀)
      rw [← Real.rpow_mul hη.le, mul_one_div_cancel htildeα₀.ne', Real.rpow_one] at hpow_lt
      exact hnorm_h.trans_lt hpow_lt
    · have hre_pos : 0 < (y + (w : ℂ)).re := by
        have hre_nn : 0 ≤ (y + (w : ℂ)).re := by
          by_contra! hneg
          have : (y + (w : ℂ)).re * t₁ < 0 := mul_neg_of_neg_of_pos hneg ht₁_pos
          linarith [abs_nonneg (y + (w : ℂ)).im, hcl.2]
        rcases eq_or_lt_of_le hre_nn with h0 | hgt
        · exfalso
          have him0 : |(y + (w : ℂ)).im| ≤ 0 := by
            have := hcl.2; rw [← h0, zero_mul] at this; exact this
          exact hyw (Complex.ext h0.symm (abs_nonpos_iff.mp him0))
        · exact hgt
      have hslit : (y + (w : ℂ)) / (r₀ : ℂ) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        refine Or.inl ?_
        rw [Complex.div_ofReal_re]
        exact div_pos hre_pos hr₀_pos
      have hana : AnalyticAt ℂ
          (fun x ↦ ((x + (w : ℂ)) / (r₀ : ℂ)) ^ ((1 / tildeα : ℝ) : ℂ)) y :=
        ((analyticAt_id.add analyticAt_const).div_const).cpow analyticAt_const hslit
      exact (Complex.continuous_re.continuousAt.comp hana.continuousAt).continuousWithinAt
  let C_arc : ℝ := M_ext * (n : ℝ) * (c_tilde * w) ^ (1 / β)
  have hC_arc_nn : 0 ≤ C_arc := by positivity
  let W : ℂ → ℝ := fun y ↦ C_arc - (c₁ * (n : ℝ)) * h y
  have hW_harm : HarmonicOnNhd W M' := fun y hy ↦
    (harmonicAt_const C_arc).sub (hh_harm y hy).const_smul
  have hW_cont : ContinuousOn W (closure M') :=
    continuousOn_const.sub (continuousOn_const.mul hh_cont)
  let u : ℂ → ℝ := fun y ↦ Real.log (max (‖Q.eval y‖ / C) (Real.exp (-c₁ * n)))
  have hu_sub : SubharmonicOn u M' :=
    subharmonicOn_log_max_norm hM'_open Q.differentiableOn hC (-c₁ * n)
  have hu_cont : ContinuousOn u (closure M') :=
    continuousOn_log_max_norm Q.continuous.continuousOn C (-c₁ * n)
  have hfr_le : ∀ y ∈ frontier M', u y ≤ W y := by
    intro y hy
    rw [hM'_open.frontier_eq, Set.mem_sdiff] at hy
    have hcl := hM'_cl hy.1
    have hnot : ¬ (‖y + (w : ℂ)‖ < r₀ ∧ |(y + (w : ℂ)).im| < (y + (w : ℂ)).re * t₁) := hy.2
    rw [not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hnorm_ge | him_ge
    · have hnorm_eq : ‖y + (w : ℂ)‖ = r₀ := le_antisymm hcl.1 hnorm_ge
      have hyw_ne : y + (w : ℂ) ≠ 0 := fun h0 ↦ by
        simp [h0] at hnorm_eq; linarith
      have hre_pos : 0 < (y + (w : ℂ)).re := by
        have hre_nn : 0 ≤ (y + (w : ℂ)).re := by
          by_contra! hneg
          have : (y + (w : ℂ)).re * t₁ < 0 := mul_neg_of_neg_of_pos hneg ht₁_pos
          linarith [abs_nonneg (y + (w : ℂ)).im, hcl.2]
        rcases eq_or_lt_of_le hre_nn with h0 | hgt
        · exfalso
          have him0 : |(y + (w : ℂ)).im| ≤ 0 := by
            have := hcl.2; rw [← h0, zero_mul] at this; exact this
          exact hyw_ne (Complex.ext h0.symm (abs_nonpos_iff.mp him0))
        · exact hgt
      set φ : ℝ := (y + (w : ℂ)).arg
      have hφ_abs : |φ| ≤ tildeα * Real.pi / 2 :=
        abs_arg_le_of_pos_re_abs_im_le hre_pos ht₁_ioo.1 ht₁_ioo.2 hcl.2
      have hφ_mem : φ ∈ Icc (-tildeα * Real.pi / 2) (tildeα * Real.pi / 2) := by
        have h := abs_le.mp hφ_abs
        exact ⟨by linarith [h.1], h.2⟩
      have hy_box : y ∈ doubleSectorArcBox r₀ w₀ tildeα := by
        rw [mem_doubleSectorArcBox_iff]
        refine ⟨w, ⟨hw_pos.le, hw_le_w₀⟩, φ, hφ_mem, ?_⟩
        have hpolar := Complex.norm_mul_exp_arg_mul_I (y + (w : ℂ))
        rw [hnorm_eq] at hpolar
        change -(w : ℂ) + (r₀ : ℂ) * Complex.exp ((φ : ℂ) * I) = y
        rw [hpolar]; ring
      have hQ_arc : ‖Q.eval y‖ ≤ C * Real.exp (-c₁ * n) :=
        harc_decay n Q h1n hdeg C hC hK hV y hy_box
      have hu_le : u y ≤ -c₁ * n := by
        have hdiv : ‖Q.eval y‖ / C ≤ Real.exp (-c₁ * n) :=
          (div_le_iff₀ hC).mpr (by linarith)
        dsimp [u]
        rw [max_eq_right hdiv, Real.log_exp]
      have hh_le_one : h y ≤ 1 := by
        refine (Complex.re_le_norm _).trans_eq ?_
        rw [Complex.norm_cpow_real, norm_div, hnorm_eq, Complex.norm_real,
          Real.norm_of_nonneg hr₀_pos.le, div_self hr₀_pos.ne', Real.one_rpow]
      have hW_ge : -c₁ * n ≤ W y := by
        have hc₁n_nn : 0 ≤ c₁ * (n : ℝ) := by positivity
        have hmul : c₁ * (n : ℝ) * h y ≤ c₁ * (n : ℝ) := by
          simpa using mul_le_mul_of_nonneg_left hh_le_one hc₁n_nn
        dsimp [W]
        linarith
      exact hu_le.trans hW_ge
    · have him_eq : |(y + (w : ℂ)).im| = (y + (w : ℂ)).re * t₁ := le_antisymm hcl.2 him_ge
      have hy_norm_lt_R : ‖y‖ < R := by
        calc ‖y‖ = ‖(y + (w : ℂ)) - (w : ℂ)‖ := by ring_nf
          _ ≤ ‖y + (w : ℂ)‖ + ‖(w : ℂ)‖ := norm_sub_le _ _
          _ = ‖y + (w : ℂ)‖ + w := by rw [Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
          _ ≤ r₀ + r₀ / 4 := add_le_add hcl.1 (hw_le_w₀.trans hw₀_le)
          _ < R := by linarith [hr₀_le]
      have hh_zero : h y = 0 := by
        rcases eq_or_ne (y + (w : ℂ)) 0 with hyw0 | hyw_ne
        · dsimp [h]
          rw [hyw0, zero_div, hzero_cpow, Complex.zero_re]
        · have hre_pos : 0 < (y + (w : ℂ)).re := by
            have hre_nn : 0 ≤ (y + (w : ℂ)).re := by
              have : 0 ≤ (y + (w : ℂ)).re * t₁ := him_eq ▸ abs_nonneg _
              exact nonneg_of_mul_nonneg_left this ht₁_pos
            rcases eq_or_lt_of_le hre_nn with h0 | hgt
            · exfalso
              have him0 : (y + (w : ℂ)).im = 0 := by
                have := him_eq; rw [← h0, zero_mul, abs_eq_zero] at this; exact this
              exact hyw_ne (Complex.ext h0.symm him0)
            · exact hgt
          have harg_eq : |(y + (w : ℂ)).arg| = tildeα * Real.pi / 2 :=
            abs_arg_eq_of_pos_re_abs_im_eq hre_pos ht₁_ioo.1 ht₁_ioo.2 him_eq
          have hdiv_arg : ((y + (w : ℂ)) / (r₀ : ℂ)).arg = (y + (w : ℂ)).arg := by
            rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv]
            exact Complex.arg_real_mul (y + (w : ℂ)) (inv_pos.mpr hr₀_pos)
          have hcos_zero : Real.cos (((y + (w : ℂ)) / (r₀ : ℂ)).arg * (1 / tildeα)) = 0 := by
            rw [hdiv_arg, ← Real.cos_abs]
            have habs_eq : |(y + (w : ℂ)).arg * (1 / tildeα)| = Real.pi / 2 := by
              rw [abs_mul, abs_of_pos (one_div_pos.mpr htildeα₀), harg_eq]
              field_simp [htildeα₀.ne']
            rw [habs_eq, Real.cos_pi_div_two]
          dsimp [h]
          rw [Complex.cpow_ofReal_re, hcos_zero, mul_zero]
      have hW_eq : W y = C_arc := by dsimp [W]; rw [hh_zero, mul_zero, sub_zero]
      rw [hW_eq]
      by_cases hyK : y ∈ doubleSectorSet α R
      · have hdiv : ‖Q.eval y‖ / C ≤ 1 := (div_le_one hC).mpr (hK y hyK)
        have hexp : Real.exp (-c₁ * n) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₁_pos.le)
            n.cast_nonneg)
        have hmax_pos : 0 < max (‖Q.eval y‖ / C) (Real.exp (-c₁ * n)) :=
          lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
        have hu_le0 : u y ≤ 0 := by
          calc u y ≤ Real.log 1 := Real.log_le_log hmax_pos (max_le hdiv hexp)
            _ = 0 := Real.log_one
        exact hu_le0.trans hC_arc_nn
      · have him_gt : |y.re| * t₂ < |y.im| := by
          by_contra! hle
          exact hyK ((mem_doubleSectorSet_iff_abs_im_le hα₀ hα₁ R y).mpr ⟨hy_norm_lt_R.le, hle⟩)
        set x : ℝ := (y + (w : ℂ)).re
        have hx_nn : 0 ≤ x := by
          have : 0 ≤ x * t₁ := him_eq ▸ abs_nonneg _
          exact nonneg_of_mul_nonneg_left this ht₁_pos
        have hy_re_eq : y.re = x - w := by simp [x]
        have hy_im_eq : |y.im| = x * t₁ := by simpa using him_eq
        have hx_ineq : (x - w) * t₂ < x * t₁ := by
          calc (x - w) * t₂ ≤ |y.re| * t₂ := by
                rw [← hy_re_eq]; exact mul_le_mul_of_nonneg_right (le_abs_self _) ht₂_pos.le
            _ < |y.im| := him_gt
            _ = x * t₁ := hy_im_eq
        have hx_lt : x < w * t₂ / tan_diff := by
          rw [lt_div_iff₀ htan_diff]
          dsimp [tan_diff]
          linarith
        have hyw_norm : ‖y + (w : ℂ)‖ ≤ x * (1 + t₁) := by
          calc ‖y + (w : ℂ)‖ = ‖((y + (w : ℂ)).re : ℂ) + ((y + (w : ℂ)).im : ℂ) * I‖ := by
                rw [Complex.re_add_im]
            _ ≤ ‖((y + (w : ℂ)).re : ℂ)‖ + ‖((y + (w : ℂ)).im : ℂ) * I‖ := norm_add_le _ _
            _ = |x| + |(y + (w : ℂ)).im| := by
                rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                  Real.norm_eq_abs, Real.norm_eq_abs]
            _ = x + x * t₁ := by rw [abs_of_nonneg hx_nn, him_eq]
            _ = x * (1 + t₁) := by ring
        have hy_norm_le : ‖y‖ ≤ c_tilde * w := by
          calc ‖y‖ = ‖(y + (w : ℂ)) - (w : ℂ)‖ := by ring_nf
            _ ≤ ‖y + (w : ℂ)‖ + ‖(w : ℂ)‖ := norm_sub_le _ _
            _ = ‖y + (w : ℂ)‖ + w := by rw [Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
            _ ≤ x * (1 + t₁) + w := add_le_add hyw_norm le_rfl
            _ ≤ (w * t₂ / tan_diff) * (1 + t₁) + w :=
                add_le_add (mul_le_mul_of_nonneg_right hx_lt.le (by positivity)) le_rfl
            _ = c_tilde * w := by dsimp [c_tilde]; ring
        have hy_mem_ext :
            y ∈ (doubleSectorSet α R)ᶜ ∩ closedBall (0 : ℂ) (R * (1 / 2 : ℝ) ^ β) :=
          ⟨hyK, mem_closedBall_zero_iff.mpr (hy_norm_le.trans hctilde_w_le)⟩
        have hQ_ext := norm_eval_le_exp_compl_doubleSector hα₀ hα₁ hα_gt hR hdeg hC hK y hy_mem_ext
        have hpow_le : ‖y‖ ^ (1 / β) ≤ (c_tilde * w) ^ (1 / β) :=
          Real.rpow_le_rpow (norm_nonneg y) hy_norm_le (one_div_pos.mpr hβ_pos).le
        have hQ_le_arc : ‖Q.eval y‖ ≤ C * Real.exp C_arc := by
          refine hQ_ext.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
          dsimp [C_arc, M_ext]
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        have hdiv : ‖Q.eval y‖ / C ≤ Real.exp C_arc :=
          (div_le_iff₀ hC).mpr (by linarith)
        have hexp_le : Real.exp (-c₁ * n) ≤ Real.exp C_arc :=
          Real.exp_le_exp.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₁_pos.le)
            n.cast_nonneg) hC_arc_nn)
        have hmax_pos : 0 < max (‖Q.eval y‖ / C) (Real.exp (-c₁ * n)) :=
          lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
        calc u y ≤ Real.log (Real.exp C_arc) := Real.log_le_log hmax_pos (max_le hdiv hexp_le)
          _ = C_arc := Real.log_exp _
  have hzw_re_ge : (C_sh - 1) * ‖z‖ ≤ (z + (w : ℂ)).re := by
    have hz_re : -‖z‖ ≤ z.re := by linarith [neg_le_abs z.re, Complex.abs_re_le_norm z]
    simp only [Complex.add_re, Complex.ofReal_re]
    dsimp [w]
    linarith
  have hzw_re_pos : 0 < (z + (w : ℂ)).re :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hC_sh_gt) hz_norm_pos) hzw_re_ge
  have hzw_im_le : |(z + (w : ℂ)).im| ≤ (z + (w : ℂ)).re * t_third := by
    have him_le : |(z + (w : ℂ)).im| ≤ ‖z‖ := by
      simpa using Complex.abs_im_le_norm z
    have hmul_eq : (C_sh - 1) * ‖z‖ * t_third = 2 * ‖z‖ := by
      dsimp [C_sh]
      field_simp [ht_third_pos.ne']
      ring
    calc |(z + (w : ℂ)).im| ≤ ‖z‖ := him_le
      _ ≤ 2 * ‖z‖ := by linarith [hz_norm_pos]
      _ = ((C_sh - 1) * ‖z‖) * t_third := hmul_eq.symm
      _ ≤ (z + (w : ℂ)).re * t_third := mul_le_mul_of_nonneg_right hzw_re_ge ht_third_pos.le
  have hz_mem_M' : z ∈ M' := by
    refine ⟨?_, ?_⟩
    · calc ‖z + (w : ℂ)‖ ≤ ‖z‖ + ‖(w : ℂ)‖ := norm_add_le _ _
        _ = (1 + C_sh) * ‖z‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hw_pos.le]; dsimp [w]; ring
        _ ≤ r₀ / 2 := hsh_le_r₀
        _ < r₀ := half_lt_self hr₀_pos
    · exact hzw_im_le.trans_lt (mul_lt_mul_of_pos_left ht_third_lt hzw_re_pos)
  have hzw_arg_le : |(z + (w : ℂ)).arg| ≤ tildeα * Real.pi / 3 :=
    abs_arg_le_of_pos_re_abs_im_le hzw_re_pos ht_third_ioo.1 ht_third_ioo.2 hzw_im_le
  have h_z_ge : (1 / 2 : ℝ) * ((C_sh - 1) / r₀) ^ (1 / tildeα) * ‖z‖ ^ (1 / tildeα) ≤ h z := by
    have hdiv_arg : ((z + (w : ℂ)) / (r₀ : ℂ)).arg = (z + (w : ℂ)).arg := by
      rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv]
      exact Complex.arg_real_mul (z + (w : ℂ)) (inv_pos.mpr hr₀_pos)
    have hcos_ge : 1 / 2 ≤ Real.cos (((z + (w : ℂ)) / (r₀ : ℂ)).arg * (1 / tildeα)) := by
      rw [hdiv_arg, ← Real.cos_abs, ← Real.cos_pi_div_three]
      have habs_le : |(z + (w : ℂ)).arg * (1 / tildeα)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr htildeα₀)]
        calc |(z + (w : ℂ)).arg| * (1 / tildeα)
            ≤ (tildeα * Real.pi / 3) * (1 / tildeα) :=
              mul_le_mul_of_nonneg_right hzw_arg_le (one_div_pos.mpr htildeα₀).le
          _ = Real.pi / 3 := by field_simp [htildeα₀.ne']
      refine Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs_le.trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ habs_le
    have hnorm_ge : ((C_sh - 1) / r₀) * ‖z‖ ≤ ‖(z + (w : ℂ)) / (r₀ : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      calc ((C_sh - 1) / r₀) * ‖z‖ = ((C_sh - 1) * ‖z‖) / r₀ := by ring
        _ ≤ (z + (w : ℂ)).re / r₀ := div_le_div_of_nonneg_right hzw_re_ge hr₀_pos.le
        _ ≤ ‖z + (w : ℂ)‖ / r₀ :=
            div_le_div_of_nonneg_right (Complex.re_le_norm _) hr₀_pos.le
    have hpow_ge :
        ((C_sh - 1) / r₀) ^ (1 / tildeα) * ‖z‖ ^ (1 / tildeα) ≤
          ‖(z + (w : ℂ)) / (r₀ : ℂ)‖ ^ (1 / tildeα) := by
      rw [← Real.mul_rpow (div_nonneg (sub_pos.mpr hC_sh_gt).le hr₀_pos.le) (norm_nonneg z)]
      exact Real.rpow_le_rpow (by positivity) hnorm_ge (one_div_pos.mpr htildeα₀).le
    rw [show h z = ‖(z + (w : ℂ)) / (r₀ : ℂ)‖ ^ (1 / tildeα) *
        Real.cos (((z + (w : ℂ)) / (r₀ : ℂ)).arg * (1 / tildeα)) from
      Complex.cpow_ofReal_re _ _]
    have hmul := mul_le_mul hpow_ge hcos_ge (by positivity) (by positivity)
    linarith [show (1 / 2 : ℝ) * ((C_sh - 1) / r₀) ^ (1 / tildeα) * ‖z‖ ^ (1 / tildeα) =
        ((C_sh - 1) / r₀) ^ (1 / tildeα) * ‖z‖ ^ (1 / tildeα) * (1 / 2) by ring]
  have huz_le : u z ≤ W z :=
    hu_sub.le_of_le_frontier hM'_open hM'_bdd hu_cont hW_harm hW_cont hfr_le z
      (subset_closure hz_mem_M')
  refine norm_le_mul_exp_of_log_max_le (f := fun y ↦ Q.eval y) hC (a := -c₁ * n) ?_
  have hCarc_eq : C_arc = c'' * (n : ℝ) * ‖z‖ ^ (1 / β) := by
    dsimp [C_arc, c'', w]
    rw [show c_tilde * (C_sh * ‖z‖) = (c_tilde * C_sh) * ‖z‖ by ring,
      Real.mul_rpow (by positivity) (norm_nonneg z)]
    ring
  have hterm : c' * (n : ℝ) * ‖z‖ ^ (1 / tildeα) ≤ c₁ * (n : ℝ) * h z := by
    calc c' * (n : ℝ) * ‖z‖ ^ (1 / tildeα)
        = (c₁ * (n : ℝ)) *
            ((1 / 2 : ℝ) * ((C_sh - 1) / r₀) ^ (1 / tildeα) * ‖z‖ ^ (1 / tildeα)) := by
          dsimp [c']; ring
      _ ≤ (c₁ * (n : ℝ)) * h z := mul_le_mul_of_nonneg_left h_z_ge (by positivity)
  calc u z ≤ W z := huz_le
    _ = C_arc - c₁ * (n : ℝ) * h z := rfl
    _ ≤ c'' * (n : ℝ) * ‖z‖ ^ (1 / β) - c' * (n : ℝ) * ‖z‖ ^ (1 / tildeα) := by
        rw [hCarc_eq]; linarith
    _ = -c' * (n : ℝ) * ‖z‖ ^ (1 / tildeα) + c'' * (n : ℝ) * ‖z‖ ^ (1 / β) := by ring

/-- **Lemma 2 (`\label{EstimPol}` in `arXiv:2210.09567v1`)**: if a polynomial $Q$ of degree
$\le n$ satisfies $\|Q\|_K \le C$ on $K = \mathrm{doubleSectorSet}\,\alpha\,R$ (with
$1 - \alpha < \alpha$) and $\|Q\|_{\overline{V}} \le C e^{-c n}$ on an open nonempty subset
$V \subseteq \mathrm{int}(K)$, then for any $\widetilde{\alpha} \in (1 - \alpha, \alpha)$ there
exist constants $c', c'', \varepsilon > 0$ depending only on $\alpha, R, V, c, \widetilde{\alpha}$
such that $\|Q(z)\| \le C \exp(-c' n \|z\|^{1/\widetilde{\alpha}} + c'' n \|z\|^{1/(1-\alpha)})$
for all $\|z\| \le \varepsilon$. -/
theorem exists_doubleSector_poly_exp_bound {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hα_gt : 1 - α < α) (hR : 0 < R) {V : Set ℂ} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hV_sub : V ⊆ interior (doubleSectorSet α R)) {c tildeα : ℝ} (hc : 0 < c)
    (htildeα_gt : 1 - α < tildeα) (htildeα_lt : tildeα < α) :
    ∃ c' c'' ε : ℝ, 0 < c' ∧ 0 < c'' ∧ 0 < ε ∧
      ∀ (n : ℕ) (Q : ℂ[X]), 1 ≤ n → Q.natDegree ≤ n → ∀ C : ℝ, 0 ≤ C →
        (∀ z ∈ doubleSectorSet α R, ‖Q.eval z‖ ≤ C) →
        (∀ z ∈ closure V, ‖Q.eval z‖ ≤ C * Real.exp (-c * n)) →
        ∀ z : ℂ, ‖z‖ ≤ ε →
          ‖Q.eval z‖ ≤ C * Real.exp (-c' * n * ‖z‖ ^ (1 / tildeα) +
            c'' * n * ‖z‖ ^ (1 / (1 - α))) := by
  by_cases hV_pos : (V ∩ doubleSectorRightInterior α R).Nonempty
  · exact exists_doubleSector_poly_exp_bound_right hα₀ hα₁ hα_gt hR hV_open hV_pos hc
      htildeα_gt htildeα_lt
  · let V' : Set ℂ := Neg.neg ⁻¹' V
    have hV'_open : IsOpen V' := continuous_neg.isOpen_preimage V hV_open
    have hV'_pos : (V' ∩ doubleSectorRightInterior α R).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hV_ne
      have hz₀_int := hV_sub hz₀
      rw [interior_doubleSectorSet_eq hα₀ hα₁ hR] at hz₀_int
      have hz₀_re_ne : z₀.re ≠ 0 := fun h0 ↦ by
        have := hz₀_int.2
        rw [h0, abs_zero, zero_mul] at this
        linarith [abs_nonneg z₀.im]
      have hz₀_re_neg : z₀.re < 0 := by
        rcases lt_or_gt_of_ne hz₀_re_ne with hneg | hpos
        · exact hneg
        · exfalso
          exact hV_pos ⟨z₀, hz₀, mem_doubleSectorRightInterior_iff.mpr ⟨hV_sub hz₀, hpos⟩⟩
      refine ⟨-z₀, ?_, ?_⟩
      · simpa [V'] using hz₀
      · rw [mem_doubleSectorRightInterior_iff, interior_doubleSectorSet_eq hα₀ hα₁ hR]
        exact ⟨⟨by simpa using hz₀_int.1, by simpa using hz₀_int.2⟩, by simp [hz₀_re_neg]⟩
    obtain ⟨c', c'', ε, hc', hc'', hε, hbd⟩ :=
      exists_doubleSector_poly_exp_bound_right hα₀ hα₁ hα_gt hR hV'_open hV'_pos hc
        htildeα_gt htildeα_lt
    refine ⟨c', c'', ε, hc', hc'', hε, fun n Q h1n hdeg C hC hK hV z hz ↦ ?_⟩
    let Qneg : ℂ[X] := Q.comp (-Polynomial.X)
    have hQneg_deg : Qneg.natDegree ≤ n :=
      (Polynomial.natDegree_comp_le.trans (by simp)).trans hdeg
    have hQneg_K : ∀ w ∈ doubleSectorSet α R, ‖Qneg.eval w‖ ≤ C := fun w hw ↦ by
      simpa [Qneg, Polynomial.eval_comp] using hK (-w) ((neg_mem_doubleSectorSet_iff α R w).mpr hw)
    have hQneg_V : ∀ w ∈ closure V', ‖Qneg.eval w‖ ≤ C * Real.exp (-c * n) := fun w hw ↦ by
      have hcl_eq : closure V' = Neg.neg ⁻¹' (closure V) := by
        simpa [V'] using ((Homeomorph.neg ℂ).preimage_closure V).symm
      rw [hcl_eq] at hw
      simpa [Qneg, Polynomial.eval_comp] using hV (-w) hw
    have hres := hbd n Qneg h1n hQneg_deg C hC hQneg_K hQneg_V (-z) (by simpa using hz)
    simpa [Qneg, Polynomial.eval_comp] using hres

/-! ### 2. Theorem 2 Case `α > 1 - α` (`\label{AngleDom}`) and Non-Vacuity Witness -/

/-- **Theorem 2 (`\label{AngleDom}` in `arXiv:2210.09567v1`), impossibility case
$\alpha > 1 - \alpha$**: if $f \in A(\mathrm{doubleSectorSet}\,\alpha\,R)$ is not analytic at
$0$ on $\mathrm{doubleSectorSet}\,\alpha\,R$, then no sequence of near-best polynomial
approximants $\{p_n\}$ on $\mathrm{doubleSectorSet}\,\alpha\,R$ can converge at a geometric rate
on every compact subset $E \subseteq \mathrm{int}(\mathrm{doubleSectorSet}\,\alpha\,R)$. -/
theorem not_exists_nearBestPolySeq_doubleSector_gt {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hα_gt : 1 - α < α) (hR : 0 < R)
    {f : ℂ → ℂ} (hf : MemDiskAlgebraOn (doubleSectorSet α R) f)
    (hf_na : ¬ IsAnalyticAtOriginOn (doubleSectorSet α R) f) :
    ¬ ∃ p : ℕ → ℂ[X], IsNearBestPolySeq (doubleSectorSet α R) f p ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ interior (doubleSectorSet α R) →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.supNormOn E (fun z ↦ f z - (p n).eval z) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  rintro ⟨p, hp_nb, hp_geom⟩
  set K : Set ℂ := doubleSectorSet α R
  set β : ℝ := 1 - α
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  set tildeα : ℝ := (α + β) / 2
  have htildeα_gt : 1 - α < tildeα := by dsimp [tildeα, β]; linarith
  have htildeα_lt : tildeα < α := by dsimp [tildeα, β]; linarith
  have htildeα₀ : 0 < tildeα := hβ_pos.trans htildeα_gt
  set z₀ : ℂ := ((R / 2 : ℝ) : ℂ)
  set t : ℝ := Real.tan (α * Real.pi / 2)
  have ht_pos : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by positivity) (by nlinarith [Real.pi_pos])
  set r_V : ℝ := (R / 4) * min 1 (t / (1 + t))
  have hr_V_pos : 0 < r_V := by
    have : 0 < min 1 (t / (1 + t)) := lt_min zero_lt_one (div_pos ht_pos (by linarith))
    positivity
  have hr_V_le : r_V ≤ R / 4 := by
    calc r_V ≤ (R / 4) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = R / 4 := mul_one _
  have hr_V_tan : r_V ≤ (R / 4) * (t / (1 + t)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  let E : Set ℂ := closedBall z₀ r_V
  let V : Set ℂ := ball z₀ r_V
  have hE_sub : E ⊆ interior K := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [interior_doubleSectorSet_eq hα₀ hα₁ hR]
    have hnorm_lt : ‖y‖ < R := by
      calc ‖y‖ = ‖(y - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ r_V + R / 2 := by
            rw [show ‖z₀‖ = R / 2 by
              dsimp [z₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
            exact add_le_add hy (le_rfl)
        _ ≤ R / 4 + R / 2 := by linarith
        _ < R := by linarith
    have hy_re_ge : R / 4 ≤ y.re := by
      have hsub_le : |y.re - R / 2| ≤ r_V := by
        calc |y.re - R / 2| = |(y - z₀).re| := by simp [z₀]
          _ ≤ ‖y - z₀‖ := Complex.abs_re_le_norm _
          _ ≤ r_V := hy
      linarith [(abs_le.mp hsub_le).1]
    have hy_re_pos : 0 < y.re := by linarith
    have hy_im_le : |y.im| ≤ r_V := by
      calc |y.im| = |(y - z₀).im| := by simp [z₀]
        _ ≤ ‖y - z₀‖ := Complex.abs_im_le_norm _
        _ ≤ r_V := hy
    have hr_lt : r_V < (R / 4) * t := by
      have hlt : t / (1 + t) < t := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      exact hr_V_tan.trans_lt (mul_lt_mul_of_pos_left hlt (by positivity))
    refine ⟨hnorm_lt, ?_⟩
    rw [abs_of_pos hy_re_pos]
    calc |y.im| ≤ r_V := hy_im_le
      _ < (R / 4) * t := hr_lt
      _ ≤ y.re * t := mul_le_mul_of_nonneg_right hy_re_ge ht_pos.le
  have hV_sub : V ⊆ interior K := ball_subset_closedBall.trans hE_sub
  have hV_cl : closure V = E := closure_ball z₀ hr_V_pos.ne'
  obtain ⟨c, hc_pos, hlim⟩ := hp_geom E (isCompact_closedBall z₀ r_V) hE_sub
  have htend_E :
      Tendsto (fun n : ℕ ↦ Complex.supNormOn E (fun z ↦ f z - (p n).eval z) * Real.exp (c * n))
        atTop (𝓝 0) := by
    refine (ereal_limsup_eq_zero_iff_tendsto_zero ?_).mp hlim
    exact Filter.Eventually.of_forall fun n ↦
      mul_nonneg (Complex.supNormOn_nonneg E _) (Real.exp_pos _).le
  have hN₁_ex : ∃ N₁ : ℕ, ∀ n ≥ N₁,
      Complex.supNormOn E (fun z ↦ f z - (p n).eval z) ≤ Real.exp (-c * n) := by
    obtain ⟨N₁, hlt⟩ := (Metric.tendsto_atTop.mp htend_E) 1 zero_lt_one
    refine ⟨N₁, fun n hn ↦ ?_⟩
    have hnd := hlt n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Complex.supNormOn_nonneg E _)
      (Real.exp_pos _).le)] at hnd
    calc Complex.supNormOn E (fun z ↦ f z - (p n).eval z)
        = (Complex.supNormOn E (fun z ↦ f z - (p n).eval z) * Real.exp (c * n)) *
            Real.exp (-c * n) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
      _ ≤ 1 * Real.exp (-c * n) := mul_le_mul_of_nonneg_right hnd.le (Real.exp_pos _).le
      _ = Real.exp (-c * n) := one_mul _
  obtain ⟨N₁, hN₁⟩ := hN₁_ex
  obtain ⟨hp_deg, C_nb, hC_nb, hp_err⟩ := isNearBestPolySeq_iff.mp hp_nb
  have htend_best := tendsto_bestPolyApproxError_zero (isCompact_doubleSectorSet hα₀ hα₁ R)
    (isConnected_compl_doubleSectorSet hα₀ hα₁ hR) hf
  have hN₂_ex : ∃ N₂ : ℕ, ∀ n ≥ N₂, Complex.polyBestError K n f ≤ 1 := by
    obtain ⟨N₂, hlt⟩ := (Metric.tendsto_atTop.mp htend_best) 1 zero_lt_one
    refine ⟨N₂, fun n hn ↦ ?_⟩
    have hnd := hlt n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Complex.polyBestError_nonneg K n f)] at hnd
    exact hnd.le
  obtain ⟨N₂, hN₂⟩ := hN₂_ex
  set N₀ : ℕ := max 1 (max N₁ N₂) + 1
  have hN₀_ge1 : 1 ≤ N₀ := by omega
  set C₀ : ℝ := max (2 * C_nb) (1 + Real.exp c)
  have hC₀_pos : 0 < C₀ := lt_max_iff.mpr (Or.inr (by positivity))
  obtain ⟨c', c'', ε, hc', hc'', hε, hLemma2⟩ :=
    exists_doubleSector_poly_exp_bound hα₀ hα₁ hα_gt hR isOpen_ball ⟨z₀, mem_ball_self hr_V_pos⟩
      hV_sub hc_pos htildeα_gt htildeα_lt
  have hexp_diff_pos : 0 < 1 / β - 1 / tildeα := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt hβ_pos htildeα_gt
  set ε' : ℝ := min ε (min 1 ((c' / (2 * c'')) ^ (1 / (1 / β - 1 / tildeα))))
  have hε'_pos : 0 < ε' := by
    have : 0 < (c' / (2 * c'')) ^ (1 / (1 / β - 1 / tildeα)) :=
      Real.rpow_pos_of_pos (div_pos hc' (by positivity)) _
    exact lt_min hε (lt_min zero_lt_one this)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_rpow : c'' * ε' ^ (1 / β - 1 / tildeα) ≤ c' / 2 := by
    have hle : ε' ≤ (c' / (2 * c'')) ^ (1 / (1 / β - 1 / tildeα)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hpow : ε' ^ (1 / β - 1 / tildeα) ≤
        ((c' / (2 * c'')) ^ (1 / (1 / β - 1 / tildeα))) ^ (1 / β - 1 / tildeα) :=
      Real.rpow_le_rpow hε'_pos.le hle hexp_diff_pos.le
    rw [← Real.rpow_mul (div_pos hc' (by positivity)).le,
      one_div_mul_cancel hexp_diff_pos.ne', Real.rpow_one] at hpow
    calc c'' * ε' ^ (1 / β - 1 / tildeα) ≤ c'' * (c' / (2 * c'')) :=
          mul_le_mul_of_nonneg_left hpow hc''.le
      _ = c' / 2 := by field_simp [hc''.ne']
  set c₃ : ℝ := (c' / 2) * ε' ^ (1 / tildeα)
  have hc₃_pos : 0 < c₃ := mul_pos (half_pos hc') (Real.rpow_pos_of_pos hε'_pos _)
  have hdiff_ball : ∀ n : ℕ, N₀ ≤ n → ∀ z ∈ closedBall (0 : ℂ) ε',
      ‖(p n - p (n - 1)).eval z‖ ≤ C₀ * Real.exp (-c₃ * n) := by
    intro n hn z hz
    let Q : ℂ[X] := p n - p (n - 1)
    have h1n : 1 ≤ n := by omega
    have hn1_ge1 : 1 ≤ n - 1 := by omega
    have hn1_geN₁ : N₁ ≤ n - 1 := by omega
    have hn1_geN₂ : N₂ ≤ n - 1 := by omega
    have hn_geN₁ : N₁ ≤ n := by omega
    have hn_geN₂ : N₂ ≤ n := by omega
    have hQ_deg : Q.natDegree ≤ n :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (hp_deg n h1n) ((hp_deg (n - 1) hn1_ge1).trans (Nat.sub_le n 1)))
    have hQ_K : ∀ w ∈ K, ‖Q.eval w‖ ≤ C₀ := fun w hw ↦ by
      have h1 : ‖f w - (p n).eval w‖ ≤ C_nb := by
        have hcont : ContinuousOn (fun z ↦ f z - (p n).eval z) K :=
          hf.continuousOn.sub (p n).continuousOn
        have hsup := Complex.norm_le_supNormOn (isCompact_doubleSectorSet hα₀ hα₁ R) hcont hw
        have hnb := (hp_err n h1n).trans (mul_le_mul_of_nonneg_left (hN₂ n hn_geN₂) (by linarith))
        rw [mul_one] at hnb
        exact hsup.trans hnb
      have h2 : ‖f w - (p (n - 1)).eval w‖ ≤ C_nb := by
        have hcont : ContinuousOn (fun z ↦ f z - (p (n - 1)).eval z) K :=
          hf.continuousOn.sub (p (n - 1)).continuousOn
        have hsup := Complex.norm_le_supNormOn (isCompact_doubleSectorSet hα₀ hα₁ R) hcont hw
        have hnb := (hp_err (n - 1) hn1_ge1).trans
          (mul_le_mul_of_nonneg_left (hN₂ (n - 1) hn1_geN₂) (by linarith))
        rw [mul_one] at hnb
        exact hsup.trans hnb
      have hsub_eq : Q.eval w = (f w - (p (n - 1)).eval w) - (f w - (p n).eval w) := by
        simp only [Q, Polynomial.eval_sub]; ring
      calc ‖Q.eval w‖ ≤ ‖f w - (p (n - 1)).eval w‖ + ‖f w - (p n).eval w‖ := by
            rw [hsub_eq]; exact norm_sub_le _ _
        _ ≤ C_nb + C_nb := add_le_add h2 h1
        _ = 2 * C_nb := by ring
        _ ≤ C₀ := le_max_left _ _
    have hQ_V : ∀ w ∈ closure V, ‖Q.eval w‖ ≤ C₀ * Real.exp (-c * n) := fun w hw ↦ by
      rw [hV_cl] at hw
      have h1 : ‖f w - (p n).eval w‖ ≤ Real.exp (-c * n) := by
        have hcont : ContinuousOn (fun z ↦ f z - (p n).eval z) E :=
          (hf.continuousOn.mono (hE_sub.trans interior_subset)).sub (p n).continuousOn
        have hsup := Complex.norm_le_supNormOn (isCompact_closedBall z₀ r_V) hcont hw
        exact hsup.trans (hN₁ n hn_geN₁)
      have h2 : ‖f w - (p (n - 1)).eval w‖ ≤ Real.exp (-c * ((n - 1 : ℕ) : ℝ)) := by
        have hcont : ContinuousOn (fun z ↦ f z - (p (n - 1)).eval z) E :=
          (hf.continuousOn.mono (hE_sub.trans interior_subset)).sub (p (n - 1)).continuousOn
        have hsup := Complex.norm_le_supNormOn (isCompact_closedBall z₀ r_V) hcont hw
        exact hsup.trans (hN₁ (n - 1) hn1_geN₁)
      have hsub_eq : Q.eval w = (f w - (p (n - 1)).eval w) - (f w - (p n).eval w) := by
        simp only [Q, Polynomial.eval_sub]; ring
      have hexp_eq : Real.exp (-c * ((n - 1 : ℕ) : ℝ)) = Real.exp c * Real.exp (-c * n) := by
        rw [Nat.cast_sub h1n, Nat.cast_one, ← Real.exp_add]
        congr 1; ring
      calc ‖Q.eval w‖ ≤ ‖f w - (p (n - 1)).eval w‖ + ‖f w - (p n).eval w‖ := by
            rw [hsub_eq]; exact norm_sub_le _ _
        _ ≤ Real.exp c * Real.exp (-c * n) + Real.exp (-c * n) := by
            linarith [h1, h2, hexp_eq]
        _ = (1 + Real.exp c) * Real.exp (-c * n) := by ring
        _ ≤ C₀ * Real.exp (-c * n) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    have hfr : ∀ w ∈ frontier (ball (0 : ℂ) ε'), ‖Q.eval w‖ ≤ C₀ * Real.exp (-c₃ * n) := by
      intro w hw
      rw [frontier_ball (0 : ℂ) hε'_pos.ne', mem_sphere_zero_iff_norm] at hw
      have hbd := hLemma2 n Q h1n hQ_deg C₀ hC₀_pos.le hQ_K hQ_V w (hw.le.trans hε'_le)
      rw [hw] at hbd
      have hpow_split : ε' ^ (1 / β) = ε' ^ (1 / tildeα) * ε' ^ (1 / β - 1 / tildeα) := by
        rw [← Real.rpow_add hε'_pos]
        congr 1; ring
      have hexp_le : -c' * n * ε' ^ (1 / tildeα) + c'' * n * ε' ^ (1 / β) ≤ -c₃ * n := by
        rw [hpow_split]
        have hcalc : -c' * (n : ℝ) * ε' ^ (1 / tildeα) +
              c'' * (n : ℝ) * (ε' ^ (1 / tildeα) * ε' ^ (1 / β - 1 / tildeα)) =
            (n : ℝ) * ε' ^ (1 / tildeα) * (-c' + c'' * ε' ^ (1 / β - 1 / tildeα)) := by ring
        rw [hcalc]
        have hneg : -c' + c'' * ε' ^ (1 / β - 1 / tildeα) ≤ -(c' / 2) := by linarith [hε'_rpow]
        calc (n : ℝ) * ε' ^ (1 / tildeα) * (-c' + c'' * ε' ^ (1 / β - 1 / tildeα))
            ≤ (n : ℝ) * ε' ^ (1 / tildeα) * (-(c' / 2)) :=
              mul_le_mul_of_nonneg_left hneg (by positivity)
          _ = -c₃ * (n : ℝ) := by dsimp [c₃]; ring
      exact hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC₀_pos.le)
    rw [← closure_ball (0 : ℂ) hε'_pos.ne'] at hz
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      Q.differentiableOn.diffContOnCl hfr hz
  let term : ℕ → ℂ → ℂ := fun k z ↦ (p (N₀ + k + 1) - p (N₀ + k)).eval z
  let u_sum : ℕ → ℝ := fun k ↦ C₀ * (Real.exp (-c₃)) ^ k
  have hu_summable : Summable u_sum :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C₀
  have hterm_le : ∀ k : ℕ, ∀ w : ℂ, w ∈ ball (0 : ℂ) ε' → ‖term k w‖ ≤ u_sum k := by
    intro k w hw
    have hbd := hdiff_ball (N₀ + k + 1) (by omega) w (ball_subset_closedBall hw)
    have hsub_eq : N₀ + k + 1 - 1 = N₀ + k := by omega
    have hpow_le : Real.exp (-c₃ * ((N₀ + k + 1 : ℕ) : ℝ)) ≤ (Real.exp (-c₃)) ^ k := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hk_le : (k : ℝ) ≤ ((N₀ + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ N₀ + k + 1)
      nlinarith
    calc ‖term k w‖ = ‖(p (N₀ + k + 1) - p (N₀ + k + 1 - 1)).eval w‖ := by rw [hsub_eq]
      _ ≤ C₀ * Real.exp (-c₃ * ((N₀ + k + 1 : ℕ) : ℝ)) := hbd
      _ ≤ C₀ * (Real.exp (-c₃)) ^ k := mul_le_mul_of_nonneg_left hpow_le hC₀_pos.le
  let F : ℂ → ℂ := fun z ↦ (p N₀).eval z + ∑' k : ℕ, term k z
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) ε') :=
    (p N₀).differentiableOn.add
      (Complex.differentiableOn_tsum_of_summable_norm hu_summable
        (fun k ↦ (p (N₀ + k + 1) - p (N₀ + k)).differentiableOn) isOpen_ball hterm_le)
  have hF_eq : EqOn F f (ball (0 : ℂ) ε' ∩ K) := by
    intro z ⟨hz_ball, hz_K⟩
    have htend_p : Tendsto (fun n : ℕ ↦ (p n).eval z) atTop (𝓝 (f z)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend_best) (δ / C_nb) (div_pos hδ (by linarith))
      refine ⟨max 1 M, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_left 1 M).trans hn
      have hnM : M ≤ n := (le_max_right 1 M).trans hn
      have hcont : ContinuousOn (fun z ↦ f z - (p n).eval z) K :=
        hf.continuousOn.sub (p n).continuousOn
      have hsup := Complex.norm_le_supNormOn (isCompact_doubleSectorSet hα₀ hα₁ R) hcont hz_K
      have hnb_lt : C_nb * Complex.polyBestError K n f < δ := by
        have hM_lt := hM n hnM
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Complex.polyBestError_nonneg K n f)] at hM_lt
        calc C_nb * Complex.polyBestError K n f < C_nb * (δ / C_nb) :=
              mul_lt_mul_of_pos_left hM_lt (by linarith)
          _ = δ := mul_div_cancel₀ _ (by linarith)
      rw [dist_comm, dist_eq_norm]
      exact hsup.trans_lt ((hp_err n hn1).trans_lt hnb_lt)
    have htend_shift : Tendsto (fun m : ℕ ↦ (p (N₀ + m)).eval z) atTop (𝓝 (f z)) :=
      (htend_p.comp (tendsto_add_atTop_nat N₀)).congr (fun m ↦ by dsimp; rw [Nat.add_comm])
    have hsum_z : Summable (fun k : ℕ ↦ term k z) :=
      Summable.of_norm_bounded hu_summable fun k ↦ hterm_le k z hz_ball
    have htend_partial :
        Tendsto (fun m : ℕ ↦ (p N₀).eval z + ∑ k ∈ Finset.range m, term k z) atTop (𝓝 (F z)) :=
      tendsto_const_nhds.add hsum_z.hasSum.tendsto_sum_nat
    have htele : ∀ m : ℕ, (p N₀).eval z + ∑ k ∈ Finset.range m, term k z = (p (N₀ + m)).eval z := by
      intro m
      have hsub : ∑ k ∈ Finset.range m, ((p (N₀ + (k + 1))).eval z - (p (N₀ + k)).eval z) =
          (p (N₀ + m)).eval z - (p (N₀ + 0)).eval z :=
        Finset.sum_range_sub (fun k ↦ (p (N₀ + k)).eval z) m
      have hterm_eq : ∀ k : ℕ, term k z = (p (N₀ + (k + 1))).eval z - (p (N₀ + k)).eval z := by
        intro k
        simp only [term, Polynomial.eval_sub, add_assoc]
      simp_rw [hterm_eq]
      rw [hsub, add_zero]
      ring
    have htend_F : Tendsto (fun m : ℕ ↦ (p (N₀ + m)).eval z) atTop (𝓝 (F z)) := by
      simpa only [htele] using htend_partial
    exact tendsto_nhds_unique htend_F htend_shift
  exact hf_na (isAnalyticAtOriginOn_iff.mpr
    ⟨ball (0 : ℂ) ε', isOpen_ball, mem_ball_self hε'_pos, F, hF_diff, hF_eq⟩)

/-- Concrete non-vacuity witness for `not_exists_nearBestPolySeq_doubleSector_gt`: at
$\alpha = 2/3$ and $R = 1$ (so $\alpha > 1 - \alpha = 1/3$), `rightSectorId` admits no
near-best polynomial sequence with geometric interior convergence. -/
theorem not_exists_nearBestPolySeq_rightSectorId_two_thirds :
    ¬ ∃ p : ℕ → ℂ[X], IsNearBestPolySeq (doubleSectorSet (2 / 3) 1) rightSectorId p ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ interior (doubleSectorSet (2 / 3) 1) →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.supNormOn E (fun z ↦ rightSectorId z - (p n).eval z) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 :=
  not_exists_nearBestPolySeq_doubleSector_gt (α := 2 / 3) (R := 1) (by norm_num) (by norm_num)
    (by norm_num) one_pos (memDiskAlgebraOn_rightSectorId (by norm_num) (by norm_num) one_pos)
    (not_isAnalyticAtOriginOn_rightSectorId (by norm_num) (by norm_num) one_pos)

/-- **Double-sector near-best polynomial approximation dichotomy**: for $0 < \alpha < 1$,
$0 < R$, and $f \in A(\mathrm{doubleSectorSet}\,\alpha\,R)$ not analytic at $0$, a near-best
polynomial sequence converging geometrically on every compact subset of the interior exists
if and only if $\alpha \le 1 - \alpha$. -/
theorem doubleSector_nearBest_dichotomy {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {f : ℂ → ℂ} (hf : MemDiskAlgebraOn (doubleSectorSet α R) f)
    (hf_na : ¬ IsAnalyticAtOriginOn (doubleSectorSet α R) f) :
    (∃ p : ℕ → ℂ[X], IsNearBestPolySeq (doubleSectorSet α R) f p ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ interior (doubleSectorSet α R) →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.supNormOn E (fun z ↦ f z - (p n).eval z) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0) ↔ α ≤ 1 - α :=
  ⟨fun hex ↦ le_of_not_gt fun hgt ↦
      not_exists_nearBestPolySeq_doubleSector_gt hα₀ hα₁ hgt hR hf hf_na hex,
   fun hle ↦ exists_nearBestPolySeq_doubleSector_le hα₀ hle hR hf⟩

end Papers.arxiv_2210_09567
