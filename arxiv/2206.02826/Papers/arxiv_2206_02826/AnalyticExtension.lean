module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thais de Lima Silva, Lucas Borges, Leandro
   Aolita, "Fourier-based quantum signal processing", arXiv:2206.02826,
   https://arxiv.org/abs/2206.02826. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Analytic-Extension Fourier Series Filter (Section 3.4)

This module formalizes Section 3.4 (`sec:periodicExt`, `main.tex:335-386`) of de Lima Silva,
Borges, and Aolita, *"Fourier-based quantum signal processing"* (`arXiv:2206.02826`):

- The smoothed step-function filter
  $b(\lambda, L, \chi) = \frac{1}{2}(\mathrm{erf}[L(\lambda + \chi)] -
  \mathrm{erf}[L(\lambda - \chi)])$
  (Eq. `eq:func_filter`, `main.tex:341`), using `TauCeti.Real.erf` and `TauCeti.Real.erfc`.
- Exact complementary identity
  $1 - b(\lambda, L, \chi) = \frac{1}{2}(\mathrm{erfc}[L(\chi + \lambda)] +
  \mathrm{erfc}[L(\chi - \lambda)])$, Komatsu-type upper bound on $\mathrm{erfc}$, and sharp
  proofs of Eqs. `eq:L_bound` (final line, `main.tex:349`), `eq:func_filtered_bound`
  (`main.tex:360`), and `eq:extension_approx` (`main.tex:383`).
- Public compiling counterexample demonstrating that the two intermediate lines in
  Eq. `eq:L_bound` (`main.tex:347-348`) fail verbatim (while the final bound
  Eq. `eq:func_filtered_bound` holds unconditionally).
-/

public section

namespace Papers.arxiv_2206_02826

open scoped Topology
open Filter

/-- The smoothed step-function filter
$$b(\lambda, L, \chi) = \frac{1}{2}(\mathrm{erf}[L(\lambda + \chi)] -
\mathrm{erf}[L(\lambda - \chi)])$$
from Eq. `eq:func_filter` (`main.tex:341`), using `TauCeti.Real.erf`. -/
noncomputable def erfFilter (lam L χ : ℝ) : ℝ :=
  (TauCeti.Real.erf (L * (lam + χ)) - TauCeti.Real.erf (L * (lam - χ))) / 2

/-- Exact complementary identity for `erfFilter`:
$1 - b(\lambda, L, \chi) = \frac{1}{2}(\mathrm{erfc}[L(\chi + \lambda)] +
\mathrm{erfc}[L(\chi - \lambda)])$. -/
theorem one_sub_erfFilter (lam L χ : ℝ) :
    1 - erfFilter lam L χ =
      (TauCeti.Real.erfc (L * (χ + lam)) + TauCeti.Real.erfc (L * (χ - lam))) / 2 := by
  unfold erfFilter
  rw [TauCeti.Real.erfc_def, TauCeti.Real.erfc_def]
  have h1 : L * (lam + χ) = L * (χ + lam) := by ring
  have h2 : L * (lam - χ) = -(L * (χ - lam)) := by ring
  rw [h1, h2, TauCeti.Real.erf_neg]
  ring

/-- `erfFilter` lies strictly in $(0, 1)$ whenever $L > 0$ and $\chi > 0$. -/
theorem erfFilter_mem_Ioo {L χ : ℝ} (hL : 0 < L) (hχ : 0 < χ) (lam : ℝ) :
    erfFilter lam L χ ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · unfold erfFilter
    have hlt : L * (lam - χ) < L * (lam + χ) := by nlinarith
    have := TauCeti.Real.strictMono_erf hlt
    linarith
  · have h1 := one_sub_erfFilter lam L χ
    have hp1 := TauCeti.Real.erfc_pos (L * (χ + lam))
    have hp2 := TauCeti.Real.erfc_pos (L * (χ - lam))
    linarith

/-- Komatsu-type upper bound on the complementary error function for all $u \ge 0$:
$$\mathrm{erfc}(u) < \frac{2}{\sqrt{\pi}} \frac{e^{-u^2}}{u + \sqrt{u^2 + 1}}.$$ -/
theorem erfc_lt_komatsu {u : ℝ} (hu : 0 ≤ u) :
    TauCeti.Real.erfc u <
      (2 / Real.sqrt Real.pi) * (Real.exp (-(u ^ 2)) / (u + Real.sqrt (u ^ 2 + 1))) := by
  have hrad : ∀ t : ℝ, 0 < t ^ 2 + 1 := fun t ↦ by positivity
  have hrat : ∀ t : ℝ, 1 / (t + Real.sqrt (t ^ 2 + 1)) = Real.sqrt (t ^ 2 + 1) - t := by
    intro t
    have hpos : 0 < t + Real.sqrt (t ^ 2 + 1) := by
      have hgt : |t| < Real.sqrt (t ^ 2 + 1) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
      linarith [neg_abs_le t]
    rw [div_eq_iff (ne_of_gt hpos)]
    have hsq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (le_of_lt (hrad t))
    nlinarith
  let ψ : ℝ → ℝ := fun t ↦
    (2 / Real.sqrt Real.pi) * ((Real.sqrt (t ^ 2 + 1) - t) * Real.exp (-(t ^ 2))) -
      TauCeti.Real.erfc t
  have hderiv : ∀ t : ℝ,
      HasDerivAt ψ
        ((2 / Real.sqrt Real.pi) * (t * Real.exp (-(t ^ 2)) / Real.sqrt (t ^ 2 + 1)) *
          (2 * t * Real.sqrt (t ^ 2 + 1) - (2 * t ^ 2 + 1))) t := by
    intro t
    have hsqrt_ne : Real.sqrt (t ^ 2 + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hrad t))
    have hsq_deriv : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
    have hroot_deriv : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1))
        (t / Real.sqrt (t ^ 2 + 1)) t := by
      have h := hsq_deriv.sqrt (ne_of_gt (hrad t))
      refine h.congr_deriv ?_
      field_simp [hsqrt_ne]
    have hfac_deriv : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1) - s)
        (t / Real.sqrt (t ^ 2 + 1) - 1) t := hroot_deriv.sub (hasDerivAt_id t)
    have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2)))
        (-(2 * t) * Real.exp (-(t ^ 2))) t := by
      have hneg : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * t)) t := by
        have hmul := (hasDerivAt_pow 2 t).const_mul (-1 : ℝ)
        simpa [neg_one_mul] using hmul
      have h := (Real.hasDerivAt_exp (-(t ^ 2))).comp t hneg
      refine h.congr_deriv ?_
      ring
    have hprod_deriv := (hfac_deriv.mul hexp_deriv).const_mul (2 / Real.sqrt Real.pi)
    have herfc_deriv := TauCeti.Real.hasDerivAt_erfc t
    have hsub := hprod_deriv.sub herfc_deriv
    refine hsub.congr_deriv ?_
    have hsq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (le_of_lt (hrad t))
    field_simp [hsqrt_ne]
    linear_combination -2 * t * hsq
  have hanti : StrictAntiOn ψ (Set.Ici (0 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    have hneg : 2 * t * Real.sqrt (t ^ 2 + 1) < 2 * t ^ 2 + 1 := by
      have hsq1 : (2 * t * Real.sqrt (t ^ 2 + 1)) ^ 2 = 4 * t ^ 2 * (t ^ 2 + 1) := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (hrad t))]; ring
      have hsq2 : (2 * t ^ 2 + 1) ^ 2 = 4 * t ^ 2 * (t ^ 2 + 1) + 1 := by ring
      have hlt : (2 * t * Real.sqrt (t ^ 2 + 1)) ^ 2 < (2 * t ^ 2 + 1) ^ 2 := by linarith
      nlinarith [Real.sqrt_nonneg (t ^ 2 + 1), ht]
    have hpos1 :
        0 < (2 / Real.sqrt Real.pi) * (t * Real.exp (-(t ^ 2)) / Real.sqrt (t ^ 2 + 1)) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have ht_pos : 0 < t := ht
      positivity
    exact mul_neg_of_pos_of_neg hpos1 (by linarith)
  have htend : Tendsto ψ atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun t : ℝ ↦
        (2 / Real.sqrt Real.pi) * ((Real.sqrt (t ^ 2 + 1) - t) * Real.exp (-(t ^ 2))))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ (2 / Real.sqrt Real.pi) * Real.exp (-(t ^ 2)))
        ?_ (by simpa using hexp.const_mul (2 / Real.sqrt Real.pi))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 2 / Real.sqrt Real.pi), abs_of_pos (Real.exp_pos _)]
      have hdiff_nn : 0 ≤ Real.sqrt (t ^ 2 + 1) - t := by
        rw [← hrat t]
        positivity
      have hdiff_le : Real.sqrt (t ^ 2 + 1) - t ≤ 1 := by
        rw [← hrat t, div_le_one (by positivity)]
        have hge : 1 ≤ Real.sqrt (t ^ 2 + 1) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (t ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith)
        linarith
      rw [abs_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_left
        (by simpa using mul_le_mul_of_nonneg_right hdiff_le (le_of_lt (Real.exp_pos (-(t ^ 2)))))
        (by positivity)
    simpa using hterm1.sub TauCeti.Real.tendsto_erfc_atTop
  have hψ_pos : 0 < ψ u := by
    have hu_mem : u ∈ Set.Ici (0 : ℝ) := hu
    have hu1_mem : u + 1 ∈ Set.Ici (0 : ℝ) := by change (0 : ℝ) ≤ u + 1; linarith
    have hgt : ψ (u + 1) < ψ u := hanti hu_mem hu1_mem (by linarith)
    have hge0 : 0 ≤ ψ (u + 1) := by
      refine le_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop (u + 1)] with t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact le_rfl
      · have ht_mem : t ∈ Set.Ici (0 : ℝ) := by change (0 : ℝ) ≤ t; linarith
        exact le_of_lt (hanti hu1_mem ht_mem hlt)
    linarith
  have hrew : (Real.sqrt (u ^ 2 + 1) - u) * Real.exp (-(u ^ 2)) =
      Real.exp (-(u ^ 2)) / (u + Real.sqrt (u ^ 2 + 1)) := by
    rw [← hrat u]; ring
  dsimp only [ψ] at hψ_pos
  rw [hrew] at hψ_pos
  linarith

/-- Even symmetry + monotonicity on $[0, 1]$: for $L > 0$, $\chi > 1$, and $\lambda \in [-1, 1]$,
$1 - b(\lambda, L, \chi) \le 1 - b(1, L, \chi) = \frac{1}{2}(\mathrm{erfc}[L(\chi - 1)] +
\mathrm{erfc}[L(\chi + 1)])$. -/
theorem one_sub_erfFilter_le_boundary {L χ lam : ℝ} (hL : 0 < L) (hχ : 1 < χ)
    (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) :
    1 - erfFilter lam L χ ≤
      (TauCeti.Real.erfc (L * (χ - 1)) + TauCeti.Real.erfc (L * (χ + 1))) / 2 := by
  let h : ℝ → ℝ := fun s ↦ TauCeti.Real.erfc (L * (χ + s)) + TauCeti.Real.erfc (L * (χ - s))
  have heven : ∀ s : ℝ, h (-s) = h s := fun s ↦ by
    dsimp only [h]; ring_nf
  have hderiv : ∀ s : ℝ, HasDerivAt h
      (L * (2 / Real.sqrt Real.pi) *
        (Real.exp (-(L * (χ - s)) ^ 2) - Real.exp (-(L * (χ + s)) ^ 2))) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ ↦ L * (χ + t)) L s := by
      simpa using ((hasDerivAt_id s).const_add χ).const_mul L
    have h2 : HasDerivAt (fun t : ℝ ↦ L * (χ - t)) (-L) s := by
      simpa using ((hasDerivAt_id s).const_sub χ).const_mul L
    have hd1 : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erfc (L * (χ + t)))
        (-(2 / Real.sqrt Real.pi * Real.exp (-(L * (χ + s)) ^ 2)) * L) s :=
      (TauCeti.Real.hasDerivAt_erfc (L * (χ + s))).comp s h1
    have hd2 : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erfc (L * (χ - t)))
        (-(2 / Real.sqrt Real.pi * Real.exp (-(L * (χ - s)) ^ 2)) * (-L)) s :=
      (TauCeti.Real.hasDerivAt_erfc (L * (χ - s))).comp s h2
    refine (hd1.add hd2).congr_deriv ?_
    ring
  have hmono : MonotoneOn h (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hderiv s).deriv]
    have hsq_lt : (L * (χ - s)) ^ 2 < (L * (χ + s)) ^ 2 := by
      have h1 : 0 < L * (χ - s) := mul_pos hL (by linarith [hs.2])
      have h2 : L * (χ - s) < L * (χ + s) := by nlinarith [hs.1]
      nlinarith
    have hexp_ge : 0 ≤ Real.exp (-(L * (χ - s)) ^ 2) - Real.exp (-(L * (χ + s)) ^ 2) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    have hpi : 0 < Real.pi := Real.pi_pos
    exact mul_nonneg (by positivity) hexp_ge
  have habs : |lam| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg lam, abs_le.mpr hlam⟩
  have hle : h |lam| ≤ h 1 := hmono habs ⟨zero_le_one, le_rfl⟩ habs.2
  have heq : h lam = h |lam| := by
    rcases le_or_gt 0 lam with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, heven]
  rw [one_sub_erfFilter]
  have hgoal : h lam / 2 ≤ h 1 / 2 := by linarith
  simpa only [h, add_comm] using hgoal

private lemma erfc_boundary_sum_lt_exp {u v : ℝ} (hu_pos : 0 < u) (hu2 : (1 / 3 : ℝ) < u ^ 2)
    (hvu : (5 / 3 : ℝ) * u < v) :
    TauCeti.Real.erfc u + TauCeti.Real.erfc v < Real.exp (-(u ^ 2)) := by
  have hsqrt_pi : Real.sqrt 3 < Real.sqrt Real.pi :=
    Real.sqrt_lt_sqrt (by norm_num) Real.pi_gt_three
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu_lb : 1 / Real.sqrt 3 < u := by
    have hsq : (1 / Real.sqrt 3) ^ 2 < u ^ 2 := by rw [div_pow, one_pow, hsq3]; exact hu2
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hsqrt3_pos]
  have herfc_u : TauCeti.Real.erfc u < (2 / 3) * Real.exp (-(u ^ 2)) := by
    have hu_kom := erfc_lt_komatsu (le_of_lt hu_pos)
    have hrad_lb : 2 / Real.sqrt 3 < Real.sqrt (u ^ 2 + 1) := by
      have hsq : (2 / Real.sqrt 3) ^ 2 < u ^ 2 + 1 := by rw [div_pow, hsq3]; linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / Real.sqrt 3)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    have hsum : 1 / Real.sqrt 3 + 2 / Real.sqrt 3 = Real.sqrt 3 := by
      field_simp [ne_of_gt hsqrt3_pos]; linarith
    have hdenom : Real.sqrt 3 < u + Real.sqrt (u ^ 2 + 1) := by linarith
    have hprod : 3 < Real.sqrt Real.pi * (u + Real.sqrt (u ^ 2 + 1)) := by
      nlinarith [Real.sqrt_pos.mpr Real.pi_pos]
    have hfrac : (2 / Real.sqrt Real.pi) * (Real.exp (-(u ^ 2)) / (u + Real.sqrt (u ^ 2 + 1))) <
        (2 / 3) * Real.exp (-(u ^ 2)) := by
      rw [div_mul_div_comm, mul_div_right_comm]
      exact mul_lt_mul_of_pos_right
        (div_lt_div_of_pos_left (by norm_num) (by norm_num) hprod) (Real.exp_pos _)
    exact lt_trans hu_kom hfrac
  have hv_pos : 0 < v := by linarith
  have herfc_v : TauCeti.Real.erfc v < (1 / 3) * Real.exp (-(u ^ 2)) := by
    have hv_kom := erfc_lt_komatsu (le_of_lt hv_pos)
    have hv_lb : 5 / (3 * Real.sqrt 3) < v := by
      have : (5 / 3 : ℝ) * (1 / Real.sqrt 3) = 5 / (3 * Real.sqrt 3) := by ring
      nlinarith
    have hrad_lb : 7 / (3 * Real.sqrt 3) < Real.sqrt (v ^ 2 + 1) := by
      have hpos5 : (0 : ℝ) < 5 / (3 * Real.sqrt 3) := by positivity
      have hv2 : (5 / (3 * Real.sqrt 3)) ^ 2 < v ^ 2 := by nlinarith
      have h1 : (5 / (3 * Real.sqrt 3)) ^ 2 = 25 / 27 := by
        rw [div_pow, mul_pow, hsq3]; norm_num
      have h2 : (7 / (3 * Real.sqrt 3)) ^ 2 = 49 / 27 := by
        rw [div_pow, mul_pow, hsq3]; norm_num
      have hsq : (7 / (3 * Real.sqrt 3)) ^ 2 < v ^ 2 + 1 := by linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 7 / (3 * Real.sqrt 3))]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    have hsum : 5 / (3 * Real.sqrt 3) + 7 / (3 * Real.sqrt 3) = 4 / Real.sqrt 3 := by
      field_simp [ne_of_gt hsqrt3_pos]; ring
    have hdenom_v : 4 / Real.sqrt 3 < v + Real.sqrt (v ^ 2 + 1) := by linarith
    have hprod_v : 4 < Real.sqrt Real.pi * (v + Real.sqrt (v ^ 2 + 1)) := by
      have h4 : Real.sqrt 3 * (4 / Real.sqrt 3) = 4 := by field_simp [ne_of_gt hsqrt3_pos]
      nlinarith [Real.sqrt_pos.mpr Real.pi_pos, div_pos (by norm_num : (0 : ℝ) < 4) hsqrt3_pos]
    have hfrac_v : (2 / Real.sqrt Real.pi) * (Real.exp (-(v ^ 2)) / (v + Real.sqrt (v ^ 2 + 1))) <
        (1 / 2) * Real.exp (-(v ^ 2)) := by
      have hrhs : (1 / 2 : ℝ) * Real.exp (-(v ^ 2)) = (2 * Real.exp (-(v ^ 2))) / 4 := by ring
      rw [hrhs, div_mul_div_comm]
      exact div_lt_div_of_pos_left (by positivity) (by norm_num) hprod_v
    have hdiff_v : (1 / 2 : ℝ) < v ^ 2 - u ^ 2 := by
      have hv2 : (25 / 9 : ℝ) * u ^ 2 < v ^ 2 := by nlinarith
      linarith
    have hexp_ratio : Real.exp (-(v ^ 2)) < (2 / 3) * Real.exp (-(u ^ 2)) := by
      have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
        have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
      have h2 : Real.exp (1 / 2) < Real.exp (v ^ 2 - u ^ 2) := Real.exp_lt_exp.mpr hdiff_v
      have h3 : (3 / 2 : ℝ) < Real.exp (v ^ 2 - u ^ 2) := lt_of_le_of_lt h1 h2
      have h4 : Real.exp (-(v ^ 2)) * Real.exp (v ^ 2 - u ^ 2) = Real.exp (-(u ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (-(v ^ 2))]
    linarith only [hv_kom, hfrac_v, hexp_ratio]
  linarith only [herfc_u, herfc_v]

/-- **Sharp filtered approximation bound** (Eqs. `eq:L_bound` final line, `eq:L_bound_final`, and
`eq:func_filtered_bound`, `main.tex:349-361`):
For any $1 < \chi < \pi$, $\varepsilon \in (0, 1)$, $L \ge \frac{1}{\chi - 1}\sqrt{\ln\left(
\frac{3}{2\varepsilon}\right)}$, and $f : \mathbb{R} \to \mathbb{C}$ satisfying $|f(\lambda)| \le 1$
on $[-1, 1]$, the filtered function $g(\lambda) = f(\lambda) b(\lambda, L, \chi)$ satisfies
$$|f(\lambda) - g(\lambda)| < \frac{1}{2} e^{-L^2(\chi - 1)^2} \le \frac{\varepsilon}{3}$$
for all $\lambda \in [-1, 1]$. -/
theorem analyticExtension_filter_bound {χ ε L : ℝ} (hχ1 : 1 < χ) (hχπ : χ < Real.pi)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL : (1 / (χ - 1)) * Real.sqrt (Real.log (3 / (2 * ε))) ≤ L)
    (f : ℝ → ℂ) (hf : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ‖f lam‖ ≤ 1) :
    ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      ‖f lam - f lam * (erfFilter lam L χ : ℂ)‖ <
        (1 / 2) * Real.exp (-(L ^ 2 * (χ - 1) ^ 2)) ∧
      (1 / 2) * Real.exp (-(L ^ 2 * (χ - 1) ^ 2)) ≤ ε / 3 := by
  have hχ_pos : 0 < χ - 1 := by linarith
  have h32_lt : (3 / 2 : ℝ) < 3 / (2 * ε) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hlog_gt : (1 / 3 : ℝ) < Real.log (3 / (2 * ε)) := by
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
      have := Real.add_one_le_exp (-1 / 3 : ℝ)
      linarith
    have h2 : Real.exp (1 / 3) ≤ 3 / 2 := by
      have hinv : (Real.exp (1 / 3))⁻¹ = Real.exp (-1 / 3) := by
        rw [← Real.exp_neg]; ring_nf
      rw [← hinv] at h1
      have hexp_pos : 0 < Real.exp (1 / 3) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
      rw [mul_inv_cancel₀ (ne_of_gt hexp_pos)] at hmul
      linarith
    rw [← Real.log_exp (1 / 3)]
    exact Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt h2 h32_lt)
  have hlog_pos : 0 < Real.log (3 / (2 * ε)) := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  set u : ℝ := L * (χ - 1)
  have hu_ge_sqrt : Real.sqrt (Real.log (3 / (2 * ε))) ≤ u := by
    have := mul_le_mul_of_nonneg_right hL (le_of_lt hχ_pos)
    have hcancel : (1 / (χ - 1)) * Real.sqrt (Real.log (3 / (2 * ε))) * (χ - 1) =
        Real.sqrt (Real.log (3 / (2 * ε))) := by field_simp [ne_of_gt hχ_pos]
    linarith
  have hu_pos : 0 < u := mul_pos hL_pos hχ_pos
  have hu2_ge : Real.log (3 / (2 * ε)) ≤ u ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu_ge_sqrt 2
    rwa [Real.sq_sqrt (le_of_lt hlog_pos)] at this
  have hu2_gt : (1 / 3 : ℝ) < u ^ 2 := lt_of_lt_of_le hlog_gt hu2_ge
  have hexp_le : (1 / 2) * Real.exp (-(L ^ 2 * (χ - 1) ^ 2)) ≤ ε / 3 := by
    have heq : L ^ 2 * (χ - 1) ^ 2 = u ^ 2 := by dsimp only [u]; ring
    rw [heq]
    have h1 : Real.exp (-(u ^ 2)) ≤ Real.exp (-Real.log (3 / (2 * ε))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.log (3 / (2 * ε))) = 2 * ε / 3 := by
      rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 3 / (2 * ε))]
      field_simp [ne_of_gt hε0]
    linarith only [h1, h2]
  have hvu : (5 / 3 : ℝ) * u < L * (χ + 1) := by
    have hχ4 : χ < 4 := lt_trans hχπ Real.pi_lt_four
    have : (5 / 3 : ℝ) * (χ - 1) < χ + 1 := by linarith
    dsimp only [u]
    nlinarith
  have hsum_erfc := erfc_boundary_sum_lt_exp hu_pos hu2_gt hvu
  intro lam hlam
  refine ⟨?_, hexp_le⟩
  have h1 :
      f lam - f lam * (erfFilter lam L χ : ℂ) = f lam * ((1 - erfFilter lam L χ : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hb_mem := erfFilter_mem_Ioo hL_pos (χ := χ) (by linarith) lam
  rw [abs_of_pos (sub_pos.mpr hb_mem.2)]
  have hbd := one_sub_erfFilter_le_boundary hL_pos hχ1 hlam
  have hlt_exp : 1 - erfFilter lam L χ < (1 / 2) * Real.exp (-(L ^ 2 * (χ - 1) ^ 2)) := by
    have heq : L ^ 2 * (χ - 1) ^ 2 = u ^ 2 := by dsimp only [u]; ring
    rw [heq]
    linarith only [hbd, hsum_erfc]
  calc ‖f lam‖ * (1 - erfFilter lam L χ)
      ≤ 1 * (1 - erfFilter lam L χ) :=
        mul_le_mul_of_nonneg_right (hf lam hlam) (sub_nonneg.mpr (le_of_lt hb_mem.2))
    _ = 1 - erfFilter lam L χ := one_mul _
    _ < (1 / 2) * Real.exp (-(L ^ 2 * (χ - 1) ^ 2)) := hlt_exp

/-- **End-to-end analytic-extension approximation** (Eq. `eq:extension_approx`, `main.tex:380-385`):
combining `analyticExtension_filter_bound` with a truncated Fourier expansion $\tilde{g}_q$
approximating $g(\lambda) = f(\lambda) b(\lambda, L, \chi)$ within $\varepsilon / 3$ yields
$|\tilde{g}_q(\lambda) - f(\lambda)| < \varepsilon$ on $[-1, 1]$ and
$|\tilde{g}_q(\lambda)| \le 1 + \varepsilon$ on $[-\pi, \pi]$ (under Eq. `eq:chi_definition`). -/
theorem analyticExtension_fourier_approx {χ ε L : ℝ} (hχ1 : 1 < χ) (hχπ : χ < Real.pi)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL : (1 / (χ - 1)) * Real.sqrt (Real.log (3 / (2 * ε))) ≤ L)
    (f gFour : ℝ → ℂ)
    (hf : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ‖f lam‖ ≤ 1)
    (hg_all : ∀ lam ∈ Set.Icc (-Real.pi) Real.pi,
      ‖f lam * (erfFilter lam L χ : ℂ)‖ ≤ 1 + ε / 3)
    (hfour_err : ∀ lam ∈ Set.Icc (-Real.pi) Real.pi,
      ‖gFour lam - f lam * (erfFilter lam L χ : ℂ)‖ ≤ ε / 3) :
    (∀ lam ∈ Set.Icc (-1 : ℝ) 1, ‖gFour lam - f lam‖ < ε) ∧
    (∀ lam ∈ Set.Icc (-Real.pi) Real.pi, ‖gFour lam‖ ≤ 1 + ε) := by
  refine ⟨fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hfilt := analyticExtension_filter_bound hχ1 hχπ hε0 hε1 hL f hf lam hlam
    have hlam_pi : lam ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨by linarith [hlam.1, Real.pi_gt_three], by linarith [hlam.2, Real.pi_gt_three]⟩
    have h1 := hfour_err lam hlam_pi
    have htri := norm_sub_le_norm_sub_add_norm_sub (gFour lam) (f lam * (erfFilter lam L χ : ℂ))
      (f lam)
    rw [norm_sub_rev (f lam * (erfFilter lam L χ : ℂ)) (f lam)] at htri
    linarith only [hfilt.1, hfilt.2, h1, htri, hε0]
  · have htri := norm_sub_le_norm_sub_add_norm_sub (gFour lam) (f lam * (erfFilter lam L χ : ℂ)) 0
    simp only [sub_zero] at htri
    linarith only [hfour_err lam hlam, hg_all lam hlam, htri, hε0]

/-- **Counterexample to the intermediate lines in Eq. `eq:L_bound`** (`main.tex:347-348`):
For $f \equiv 1$ (which satisfies $|f(\lambda)| \le 1$ on $[-1, 1]$), $\lambda = 1$, and ANY
$L > 0$, $\chi > 1$:
1. Line 347's RHS $\frac{1}{2}(\mathrm{erf}[L(\lambda+\chi)] - 1)$ is strictly negative, so
   $|f(1) - g(1)| < \frac{1}{2}(\mathrm{erf}[L(1+\chi)] - 1)$ is false.
2. Line 348's RHS $\frac{1}{2}\mathrm{erfc}[L(\chi - 1)]$ is strictly *smaller* than
   $|f(1) - g(1)| = \frac{1}{2}\mathrm{erfc}[L(\chi - 1)] + \frac{1}{2}\mathrm{erfc}[L(\chi + 1)]$,
   so $|f(1) - g(1)| < \frac{1}{2}\mathrm{erfc}[L(\chi - 1)]$ is also false.
Meanwhile, the final bound Eq. `eq:func_filtered_bound` (`main.tex:349, 360`) holds unconditionally
(proved in `analyticExtension_filter_bound`). -/
theorem eq_L_bound_intermediate_counterexample {L χ : ℝ} (hL : 0 < L) (hχ : 1 < χ) :
    let f : ℝ → ℂ := fun _ ↦ 1
    let g : ℝ → ℂ := fun lam ↦ f lam * (erfFilter lam L χ : ℂ)
    (∀ lam ∈ Set.Icc (-1 : ℝ) 1, ‖f lam‖ ≤ 1) ∧
    ¬(‖f 1 - g 1‖ < (1 / 2) * (TauCeti.Real.erf (L * (1 + χ)) - 1)) ∧
    ¬(‖f 1 - g 1‖ < (1 / 2) * TauCeti.Real.erfc (L * (χ - 1))) := by
  intro f g
  have hb := erfFilter_mem_Ioo hL (by linarith) 1
  have hval : ‖f 1 - g 1‖ =
      (TauCeti.Real.erfc (L * (χ + 1)) + TauCeti.Real.erfc (L * (χ - 1))) / 2 := by
    dsimp only [f, g]
    rw [one_mul, show (1 : ℂ) - (erfFilter 1 L χ : ℂ) = ((1 - erfFilter 1 L χ : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hb.2),
      one_sub_erfFilter]
  refine ⟨fun _ _ ↦ by simp [f], ?_, ?_⟩
  · have herf_lt : TauCeti.Real.erf (L * (1 + χ)) < 1 := TauCeti.Real.erf_lt_one _
    have hnn : 0 ≤ ‖f 1 - g 1‖ := norm_nonneg _
    linarith
  · rw [hval]
    have hpos : 0 < TauCeti.Real.erfc (L * (χ + 1)) := TauCeti.Real.erfc_pos _
    linarith

end Papers.arxiv_2206_02826
