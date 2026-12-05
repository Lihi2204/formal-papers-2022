module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanz Martin Cheng, Jan ten Thije Boonkkamp,
   "Complete flux scheme for variable velocity fields: coupling between the advection-diffusion
   equation and the Poisson equation for the velocity field", arXiv:2204.03425,
   https://arxiv.org/abs/2204.03425. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03425.PiecewiseLinearFlux1D
import Mathlib.Analysis.Calculus.LHopital

/-!
# Asymptotic Equivalence of 1D Piecewise-Linear Discrete Inhomogeneous Fluxes

This module formalizes Lemma 3.4 (`lines 371–387`) of Cheng and ten Thije Boonkkamp
(`arXiv:2204.03425`), proving that as $\Delta x \to 0^+$, all four source-term coefficients in
the integration-by-parts discrete inhomogeneous fluxes `\eqref{eq:IF_mod_IBPpos}` (in its
sign-repaired form `inhomFluxIbpPos1DCorrected`) and `\eqref{eq:IF_mod_IBPneg}`
(`inhomFluxIbpNeg1D`) are asymptotically equivalent (ratio $\to 1$) to the corresponding
coefficients in the asymptotic upwind-adjusted fluxes `\eqref{eq:IF_IBP_pos_asymp}` and
`\eqref{eq:IF_IBP_neg_asymp}`.

All four limits hold unconditionally whenever $\mu \ne 0$, $D > 0$, and $V_{j+1/2} \ne 0$, for all
$V_{x,j+1/2}, \alpha_j \in \mathbb{R}$: when the leading $\Delta x^2$ coefficient vanishes, both
the trapezoidal-rule and asymptotic numerators vanish to order $\Delta x^2$ and share the exact
same nonzero $\Delta x^3$ leading coefficient.

## Main declarations
- `tendsto_inhomFlux_pos_sj_coeff_ratio`
- `tendsto_inhomFlux_pos_sj1_coeff_ratio`
- `tendsto_inhomFlux_neg_sj_coeff_ratio`
- `tendsto_inhomFlux_neg_sj1_coeff_ratio`
- `tendsto_inhomFlux_pos_sj_ratio`
- `tendsto_inhomFlux_pos_sj1_ratio`
- `tendsto_inhomFlux_neg_sj_ratio`
- `tendsto_inhomFlux_neg_sj1_ratio`

## Source correspondence
- `CF_vel_final.tex` Section 3.3.2: Lemma 3.4 (lines 371–387) and Eqs. `(23a)`–`(24b)`
-/

@[expose] public section

namespace Papers.arxiv_2204_03425

open Filter

private lemma tendsto_nhdsWithin_Ioi_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
  (hf.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma hasDerivAt_sq (h : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * h) h := by
  simpa [sq] using ((hasDerivAt_id' h).fun_mul (hasDerivAt_id' h)).congr_deriv (by simp; ring)

private lemma hasDerivAt_cube (h : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * h ^ 2) h := by
  have hfn : (fun s : ℝ ↦ s ^ 3) = fun s : ℝ ↦ s * s * s := funext fun s ↦ by ring
  rw [hfn]
  exact (((hasDerivAt_id' h).fun_mul (hasDerivAt_id' h)).fun_mul (hasDerivAt_id' h)).congr_deriv
    (by simp; ring)

private lemma hasDerivAt_exp_linear_quad (a b h : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s + b * s ^ 2))
      ((a + 2 * b * h) * Real.exp (a * h + b * h ^ 2)) h := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a h := by simpa using (hasDerivAt_id' h).const_mul a
  have h2 : HasDerivAt (fun s : ℝ ↦ b * s ^ 2) (2 * b * h) h :=
    ((hasDerivAt_sq h).const_mul b).congr_deriv (by ring)
  exact ((h1.fun_add h2).exp).congr_deriv (by ring)

private lemma tendsto_exp_linear_quad_div_self (a b : ℝ) :
    Tendsto (fun h : ℝ ↦ (Real.exp (a * h + b * h ^ 2) - 1) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  have hf : HasDerivAt (fun h : ℝ ↦ Real.exp (a * h + b * h ^ 2)) a 0 := by
    simpa using hasDerivAt_exp_linear_quad a b 0
  refine hf.tendsto_slope_zero_right.congr fun h ↦ ?_
  simp [smul_eq_mul, inv_mul_eq_div]

private lemma tendsto_exp_linear_quad_taylor2 (a b : ℝ) :
    Tendsto (fun h : ℝ ↦ (Real.exp (a * h + b * h ^ 2) - 1 - a * h) / h ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (b + a ^ 2 / 2)) := by
  refine HasDerivAt.lhopital_zero_right_on_Ioo (by norm_num : (0 : ℝ) < 1)
    (f' := fun h : ℝ ↦ (a + 2 * b * h) * Real.exp (a * h + b * h ^ 2) - a)
    (g' := fun h : ℝ ↦ 2 * h) ?_ (fun h _ ↦ hasDerivAt_sq h)
    (fun h hh ↦ mul_ne_zero two_ne_zero hh.1.ne') ?_ ?_ ?_
  · intro h _
    exact ((hasDerivAt_exp_linear_quad a b h).sub_const 1).sub
      (by simpa using (hasDerivAt_id' h).const_mul a)
  · simpa using tendsto_nhdsWithin_Ioi_of_continuous (by fun_prop : Continuous
      (fun h : ℝ ↦ Real.exp (a * h + b * h ^ 2) - 1 - a * h))
  · simpa using tendsto_nhdsWithin_Ioi_of_continuous (by fun_prop : Continuous (fun h : ℝ ↦ h ^ 2))
  · have heq :
        (fun h : ℝ ↦ ((a + 2 * b * h) * Real.exp (a * h + b * h ^ 2) - a) / (2 * h)) =ᶠ[
          nhdsWithin 0 (Set.Ioi 0)]
        fun h : ℝ ↦
          (a / 2) * ((Real.exp (a * h + b * h ^ 2) - 1) / h) +
            b * Real.exp (a * h + b * h ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      field_simp [(Set.mem_Ioi.mp hh).ne']; ring
    rw [tendsto_congr' heq]
    have h1 := (tendsto_exp_linear_quad_div_self a b).const_mul (a / 2)
    have h2 := tendsto_nhdsWithin_Ioi_of_continuous
      (by fun_prop : Continuous (fun h : ℝ ↦ b * Real.exp (a * h + b * h ^ 2)))
    convert h1.add h2 using 2; simp; ring

private lemma tendsto_exp_linear_quad_taylor3 (a b : ℝ) :
    Tendsto
      (fun h : ℝ ↦
        (Real.exp (a * h + b * h ^ 2) - 1 - a * h - (b + a ^ 2 / 2) * h ^ 2) / h ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a * b + a ^ 3 / 6)) := by
  refine HasDerivAt.lhopital_zero_right_on_Ioo (by norm_num : (0 : ℝ) < 1)
    (f' := fun h : ℝ ↦
      (a + 2 * b * h) * Real.exp (a * h + b * h ^ 2) - a - 2 * (b + a ^ 2 / 2) * h)
    (g' := fun h : ℝ ↦ 3 * h ^ 2) ?_ (fun h _ ↦ hasDerivAt_cube h)
    (fun h hh ↦ mul_ne_zero three_ne_zero (pow_ne_zero 2 hh.1.ne')) ?_ ?_ ?_
  · intro h _
    exact (((hasDerivAt_exp_linear_quad a b h).sub_const 1).sub
      (by simpa using (hasDerivAt_id' h).const_mul a)).sub
      (((hasDerivAt_sq h).const_mul (b + a ^ 2 / 2)).congr_deriv (by ring))
  · simpa using tendsto_nhdsWithin_Ioi_of_continuous (by fun_prop : Continuous (fun h : ℝ ↦
      Real.exp (a * h + b * h ^ 2) - 1 - a * h - (b + a ^ 2 / 2) * h ^ 2))
  · simpa using tendsto_nhdsWithin_Ioi_of_continuous (by fun_prop : Continuous (fun h : ℝ ↦ h ^ 3))
  · have heq :
        (fun h : ℝ ↦
          ((a + 2 * b * h) * Real.exp (a * h + b * h ^ 2) - a - 2 * (b + a ^ 2 / 2) * h) /
            (3 * h ^ 2)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun h : ℝ ↦
          (a / 3) * ((Real.exp (a * h + b * h ^ 2) - 1 - a * h) / h ^ 2) +
            (2 * b / 3) * ((Real.exp (a * h + b * h ^ 2) - 1) / h) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      field_simp [(Set.mem_Ioi.mp hh).ne']; ring
    rw [tendsto_congr' heq]
    have h1 := (tendsto_exp_linear_quad_taylor2 a b).const_mul (a / 3)
    have h2 := (tendsto_exp_linear_quad_div_self a b).const_mul (2 * b / 3)
    convert h1.add h2 using 2; ring

private lemma tendsto_denom_prod_div_sq {f g : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun h ↦ f h / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hg : Tendsto (fun h ↦ g h / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    Tendsto (fun h ↦ (f h * g h) / h ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L ^ 2)) := by
  have heq : (fun h ↦ (f h * g h) / h ^ 2) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun h ↦ (f h / h) * (g h / h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    field_simp [(Set.mem_Ioi.mp hh).ne']
  rw [tendsto_congr' heq]
  convert hf.mul hg using 2; ring

private lemma tendsto_pecletUpwind_div_self {μ D V_half Vx_half α s : ℝ} :
    Tendsto
      (fun Δx : ℝ ↦ (pecletStd μ D Δx V_half + s * α * velGradParam μ D Δx Vx_half) / Δx)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((μ / D) * V_half)) := by
  have heq :
      (fun Δx : ℝ ↦ (pecletStd μ D Δx V_half + s * α * velGradParam μ D Δx Vx_half) / Δx) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
      fun Δx : ℝ ↦ (μ / D) * V_half + (s * α * ((μ / D) * Vx_half / 2)) * Δx := by
    filter_upwards [self_mem_nhdsWithin] with Δx hΔx
    rw [pecletStd_def, velGradParam_def]; field_simp [(Set.mem_Ioi.mp hΔx).ne']
  rw [tendsto_congr' heq]
  simpa using tendsto_nhdsWithin_Ioi_of_continuous (by fun_prop : Continuous
    (fun Δx : ℝ ↦ (μ / D) * V_half + (s * α * ((μ / D) * Vx_half / 2)) * Δx))

private lemma tendsto_linear_quad_mul_exp_sub_one_div_sq (a b : ℝ) :
    Tendsto (fun h : ℝ ↦ ((a * h + b * h ^ 2) * (Real.exp (a * h + b * h ^ 2) - 1)) / h ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a ^ 2)) := by
  refine tendsto_denom_prod_div_sq ?_ (tendsto_exp_linear_quad_div_self a b)
  have heq : (fun h : ℝ ↦ (a * h + b * h ^ 2) / h) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun h : ℝ ↦ a + b * h := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    field_simp [(Set.mem_Ioi.mp hh).ne']
  rw [tendsto_congr' heq]
  simpa using tendsto_nhdsWithin_Ioi_of_continuous (by fun_prop : Continuous (fun h : ℝ ↦ a +
    b * h))

private lemma tendsto_inhomFlux_denom_div_sq {μ D V_half Vx_half α s : ℝ}
    (hD : 0 < D) (hs : s ^ 2 = 1) :
    Tendsto
      (fun Δx : ℝ ↦
        let Pe := pecletStd μ D Δx V_half
        let Q := velGradParam μ D Δx Vx_half
        ((Pe + s * α * Q) * (s * ((1 + α * Q) * Real.exp (s * Pe) - 1))) / Δx ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((μ / D) * V_half) ^ 2)) := by
  set p : ℝ := (μ / D) * V_half; set q : ℝ := (μ / D) * Vx_half / 2
  refine tendsto_denom_prod_div_sq
    (tendsto_pecletUpwind_div_self (μ := μ) (D := D) (V_half := V_half)
      (Vx_half := Vx_half) (α := α) (s := s)) ?_
  have heq2 :
      (fun Δx : ℝ ↦
        (s * ((1 + α * velGradParam μ D Δx Vx_half) *
          Real.exp (s * pecletStd μ D Δx V_half) - 1)) / Δx) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun Δx : ℝ ↦
        s * ((Real.exp ((s * p) * Δx + 0 * Δx ^ 2) - 1) / Δx) +
          (s * α * q * Δx) * Real.exp ((s * p) * Δx) := by
    filter_upwards [self_mem_nhdsWithin] with Δx hΔx
    rw [pecletStd_def, velGradParam_def]; dsimp only [p, q]; simp only [zero_mul, add_zero]
    field_simp [(Set.mem_Ioi.mp hΔx).ne', hD.ne']; ring
  rw [tendsto_congr' heq2]
  have h1 := (tendsto_exp_linear_quad_div_self (s * p) 0).const_mul s
  have h2 := tendsto_nhdsWithin_Ioi_of_continuous
    (by fun_prop : Continuous (fun Δx : ℝ ↦ (s * α * q * Δx) * Real.exp ((s * p) * Δx)))
  convert h1.add h2 using 2; simp only [mul_zero, zero_mul, add_zero]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

private lemma eventually_pecletUpwind_ne_zero {μ D V_half Vx_half α s : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    ∀ᶠ Δx : ℝ in nhdsWithin 0 (Set.Ioi 0),
      pecletStd μ D Δx V_half + s * α * velGradParam μ D Δx Vx_half ≠ 0 := by
  set p : ℝ := (μ / D) * V_half; set q : ℝ := (μ / D) * Vx_half / 2
  have hp : p ≠ 0 := mul_ne_zero (div_ne_zero hμ hD.ne') hV
  have hnhds : ∀ᶠ Δx : ℝ in nhds 0, p + s * α * q * Δx ≠ 0 :=
    (by fun_prop : Continuous (fun Δx : ℝ ↦ p + s * α * q * Δx)).continuousAt.eventually_ne
      (by simpa using hp)
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with Δx hne hΔx
  rw [pecletStd_def, velGradParam_def]
  intro hzero; apply hne; dsimp only [p, q]
  have hprod : Δx * ((μ / D) * V_half + s * α * ((μ / D) * Vx_half / 2) * Δx) = 0 := by
    linarith
  exact (mul_eq_zero.mp hprod).resolve_left (Set.mem_Ioi.mp hΔx).ne'

private lemma div_pow_sq_ratio_cancel {A B C D r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    ((A / r) / (B / s)) / ((C / r) / (D / s)) = (A / B) / (C / D) := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  calc
    A * r⁻¹ * (B⁻¹ * s) * (C⁻¹ * r * (D * s⁻¹)) =
        (A * B⁻¹ * (C⁻¹ * D)) * (r * r⁻¹) * (s * s⁻¹) := by
      ring
    _ = (A * B⁻¹ * (C⁻¹ * D)) * 1 * 1 := by rw [mul_inv_cancel₀ hr, mul_inv_cancel₀ hs]
    _ = A * B⁻¹ * (C⁻¹ * D) := by ring

private lemma tendsto_coeff_ratio_of_weightWTilde_pow (k : ℕ)
    {f_num f_den peU q_arg : ℝ → ℝ} {L p2 s_sign : ℝ}
    (hL : L ≠ 0) (hp2 : p2 ≠ 0) (hs_ne : s_sign ≠ 0)
    (hpe : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), peU h ≠ 0)
    (hfn : Tendsto (fun h ↦ f_num h / h ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hfd : Tendsto (fun h ↦ f_den h / h ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds p2))
    (hgn : Tendsto (fun h ↦
      (s_sign * (Real.exp ((s_sign * peU h) / 2 + q_arg h) - 1 - (s_sign * peU h) / 2)) / h ^ k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hgd : Tendsto (fun h ↦ ((s_sign * peU h) * (Real.exp (s_sign * peU h) - 1)) / h ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds p2)) :
    Tendsto (fun h ↦ (f_num h / f_den h) / (s_sign * weightWTilde (s_sign * peU h) (q_arg h)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h1 := hfn.div hfd hp2
  have h2 := hgn.div hgd hp2
  have hlim : (L / p2) / (L / p2) = 1 := div_self (div_ne_zero hL hp2)
  have htot := h1.div h2 (div_ne_zero hL hp2)
  rw [hlim] at htot
  refine htot.congr' ?_
  filter_upwards [hpe, self_mem_nhdsWithin] with h hne hh
  rw [Set.mem_Ioi] at hh
  simp only [Pi.div_apply]
  rw [weightWTilde_of_ne_zero (mul_ne_zero hs_ne hne),
    div_pow_sq_ratio_cancel (pow_ne_zero k hh.ne') (pow_ne_zero 2 hh.ne')]
  ring

private lemma tendsto_weightWTilde_num_div_sq {μ D V_half Vx_half α s_u s_sign c_q : ℝ}
    (hs : s_sign ^ 2 = 1) :
    Tendsto
      (fun Δx : ℝ ↦
        let PeU := pecletStd μ D Δx V_half + s_u * α * velGradParam μ D Δx Vx_half
        (Real.exp ((s_sign * PeU) / 2 + c_q * α * velGradParam μ D Δx Vx_half) - 1 -
          (s_sign * PeU) / 2) / Δx ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (c_q * α * ((μ / D) * Vx_half / 2) + ((μ / D) * V_half) ^ 2 / 8)) := by
  set p : ℝ := (μ / D) * V_half; set q : ℝ := (μ / D) * Vx_half / 2
  set a : ℝ := (s_sign / 2) * p; set b₁ : ℝ := (s_sign * s_u / 2 + c_q) * α * q
  set b₂ : ℝ := (s_sign * s_u / 2) * α * q
  have heq :
      (fun Δx : ℝ ↦
        let PeU := pecletStd μ D Δx V_half + s_u * α * velGradParam μ D Δx Vx_half
        (Real.exp ((s_sign * PeU) / 2 + c_q * α * velGradParam μ D Δx Vx_half) - 1 -
          (s_sign * PeU) / 2) / Δx ^ 2) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun Δx : ℝ ↦ (Real.exp (a * Δx + b₁ * Δx ^ 2) - 1 - a * Δx) / Δx ^ 2 - b₂ := by
    filter_upwards [self_mem_nhdsWithin] with Δx hΔx
    rw [Set.mem_Ioi] at hΔx
    dsimp only; rw [pecletStd_def, velGradParam_def]; dsimp only [p, q, a, b₁, b₂]
    have harg1 :
        (s_sign * ((μ / D) * V_half * Δx + s_u * α * ((μ / D) * Vx_half * (Δx ^ 2 / 2)))) / 2 +
          c_q * α * ((μ / D) * Vx_half * (Δx ^ 2 / 2)) =
        s_sign / 2 * (μ / D * V_half) * Δx +
          (s_sign * s_u / 2 + c_q) * α * (μ / D * Vx_half / 2) * Δx ^ 2 := by
      ring
    rw [harg1]; field_simp [hΔx.ne']; ring
  rw [tendsto_congr' heq]
  convert (tendsto_exp_linear_quad_taylor2 a b₁).sub tendsto_const_nhds using 2
  dsimp only [a, b₁, b₂]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

private lemma tendsto_weightWTilde_num_div_cube {μ D V_half Vx_half α s_u s_sign c_q : ℝ}
    (hs : s_sign ^ 2 = 1)
    (hL2 : c_q * α * ((μ / D) * Vx_half / 2) + ((μ / D) * V_half) ^ 2 / 8 = 0) :
    Tendsto
      (fun Δx : ℝ ↦
        let PeU := pecletStd μ D Δx V_half + s_u * α * velGradParam μ D Δx Vx_half
        (Real.exp ((s_sign * PeU) / 2 + c_q * α * velGradParam μ D Δx Vx_half) - 1 -
          (s_sign * PeU) / 2) / Δx ^ 3)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((s_u / 4) * α * ((μ / D) * Vx_half / 2) -
        (s_sign / 24) * ((μ / D) * V_half) ^ 2) * ((μ / D) * V_half))) := by
  set p : ℝ := (μ / D) * V_half; set q : ℝ := (μ / D) * Vx_half / 2
  set a : ℝ := (s_sign / 2) * p; set b₁ : ℝ := (s_sign * s_u / 2 + c_q) * α * q
  have hb2 : (s_sign * s_u / 2) * α * q = b₁ + a ^ 2 / 2 := by
    dsimp only [a, b₁]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith
  have heq :
      (fun Δx : ℝ ↦
        let PeU := pecletStd μ D Δx V_half + s_u * α * velGradParam μ D Δx Vx_half
        (Real.exp ((s_sign * PeU) / 2 + c_q * α * velGradParam μ D Δx Vx_half) - 1 -
          (s_sign * PeU) / 2) / Δx ^ 3) =
      fun Δx : ℝ ↦
        (Real.exp (a * Δx + b₁ * Δx ^ 2) - 1 - a * Δx - (b₁ + a ^ 2 / 2) * Δx ^ 2) / Δx ^ 3 := by
    ext Δx; dsimp only; rw [pecletStd_def, velGradParam_def]
    have h1 :
        (s_sign * ((μ / D) * V_half * Δx + s_u * α * ((μ / D) * Vx_half * (Δx ^ 2 / 2)))) / 2 +
          c_q * α * ((μ / D) * Vx_half * (Δx ^ 2 / 2)) =
        a * Δx + b₁ * Δx ^ 2 := by
      dsimp only [p, q, a, b₁]; ring
    have h2 :
        (s_sign * ((μ / D) * V_half * Δx + s_u * α * ((μ / D) * Vx_half * (Δx ^ 2 / 2)))) / 2 =
        a * Δx + (b₁ + a ^ 2 / 2) * Δx ^ 2 := by
      rw [← hb2]; dsimp only [p, q, a]; ring
    rw [h1, h2]; ring
  rw [heq]
  have hlim : a * b₁ + a ^ 3 / 6 = ((s_u / 4) * α * q - (s_sign / 24) * p ^ 2) * p := by
    dsimp only [a, b₁]
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · linear_combination (1 / 2 * p) * hL2
    · linear_combination -(1 / 2 * p) * hL2
  rw [← hlim]
  exact tendsto_exp_linear_quad_taylor3 a b₁

private lemma tendsto_coeff_ratio_upwind {μ D V_half Vx_half α s_u s_sign c_q L₃ : ℝ}
    {f_num f_den : ℝ → ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) (hs : s_sign ^ 2 = 1)
    (hL3 : c_q * α * ((μ / D) * Vx_half / 2) + ((μ / D) * V_half) ^ 2 / 8 = 0 →
      L₃ ≠ 0 ∧ L₃ = ((s_sign * s_u / 4) * α * ((μ / D) * Vx_half / 2) -
        ((1 : ℝ) / 24) * ((μ / D) * V_half) ^ 2) * ((μ / D) * V_half))
    (hfn2 : Tendsto (fun Δx ↦ f_num Δx / Δx ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (s_sign * (c_q * α * ((μ / D) * Vx_half / 2) + ((μ / D) * V_half) ^ 2 / 8))))
    (hfn3 : c_q * α * ((μ / D) * Vx_half / 2) + ((μ / D) * V_half) ^ 2 / 8 = 0 →
      Tendsto (fun Δx ↦ f_num Δx / Δx ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds L₃))
    (hfd : Tendsto (fun Δx ↦ f_den Δx / Δx ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((μ / D) * V_half) ^ 2))) :
    Tendsto
      (fun Δx : ℝ ↦
        let PeU := pecletStd μ D Δx V_half + s_u * α * velGradParam μ D Δx Vx_half
        (f_num Δx / f_den Δx) /
          (s_sign * weightWTilde (s_sign * PeU) (c_q * α * velGradParam μ D Δx Vx_half)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  set p : ℝ := (μ / D) * V_half; set q : ℝ := (μ / D) * Vx_half / 2
  set L₂ : ℝ := c_q * α * q + p ^ 2 / 8
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (div_ne_zero hμ hD.ne') hV)
  have hs_ne : s_sign ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
  have hpe := eventually_pecletUpwind_ne_zero (Vx_half := Vx_half) (α := α) (s := s_u) hμ hD hV
  have hgd : Tendsto
      (fun Δx : ℝ ↦
        let PeU := pecletStd μ D Δx V_half + s_u * α * velGradParam μ D Δx Vx_half
        ((s_sign * PeU) * (Real.exp (s_sign * PeU) - 1)) / Δx ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p ^ 2)) := by
    convert tendsto_linear_quad_mul_exp_sub_one_div_sq (s_sign * p) (s_sign * s_u * α * q)
      using 2 with Δx
    · rw [pecletStd_def, velGradParam_def]; dsimp only [p, q]; congr 2 <;> ring
    · rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
  by_cases hlead : L₂ = 0
  · obtain ⟨hL3_ne, hL3_eq⟩ := hL3 hlead
    refine tendsto_coeff_ratio_of_weightWTilde_pow 3 hL3_ne hp2 hs_ne hpe (hfn3 hlead) hfd ?_ hgd
    convert (tendsto_weightWTilde_num_div_cube (μ := μ) (D := D) (V_half := V_half)
      (Vx_half := Vx_half) (α := α) (s_u := s_u) (s_sign := s_sign) (c_q := c_q)
      hs hlead).const_mul s_sign using 2 with Δx
    · ring
    · rw [hL3_eq]; dsimp only [p, q]; rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
  · refine tendsto_coeff_ratio_of_weightWTilde_pow 2 (mul_ne_zero hs_ne hlead) hp2 hs_ne hpe hfn2
      hfd ?_ hgd
    convert (tendsto_weightWTilde_num_div_sq (μ := μ) (D := D) (V_half := V_half)
      (Vx_half := Vx_half) (α := α) (s_u := s_u) (s_sign := s_sign) (c_q := c_q)
      hs).const_mul s_sign using 2 with Δx
    ring

private lemma tendsto_singleExp_num_div_sq (a b r : ℝ) :
    Tendsto
      (fun h : ℝ ↦
        ((1 + (r / 2) * h ^ 2) * Real.exp (a * h + b * h ^ 2) -
          (1 + a * h + (r / 2) * h ^ 2)) / h ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (b + a ^ 2 / 2)) := by
  have heq :
      (fun h : ℝ ↦
        ((1 + (r / 2) * h ^ 2) * Real.exp (a * h + b * h ^ 2) -
          (1 + a * h + (r / 2) * h ^ 2)) / h ^ 2) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun h : ℝ ↦
        (Real.exp (a * h + b * h ^ 2) - 1 - a * h) / h ^ 2 +
          (r / 2) * (Real.exp (a * h + b * h ^ 2) - 1) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    field_simp [(Set.mem_Ioi.mp hh).ne']; ring
  rw [tendsto_congr' heq]
  convert (tendsto_exp_linear_quad_taylor2 a b).add (tendsto_nhdsWithin_Ioi_of_continuous
    (by fun_prop : Continuous (fun h : ℝ ↦ (r / 2) * (Real.exp (a * h + b * h ^ 2) - 1))))
    using 2; simp

private lemma tendsto_singleExp_num_div_cube (a b r : ℝ) (h0 : b + a ^ 2 / 2 = 0) :
    Tendsto
      (fun h : ℝ ↦
        ((1 + (r / 2) * h ^ 2) * Real.exp (a * h + b * h ^ 2) -
          (1 + a * h + (r / 2) * h ^ 2)) / h ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a * b + a ^ 3 / 6 + (r / 2) * a)) := by
  have heq :
      (fun h : ℝ ↦
        ((1 + (r / 2) * h ^ 2) * Real.exp (a * h + b * h ^ 2) -
          (1 + a * h + (r / 2) * h ^ 2)) / h ^ 3) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun h : ℝ ↦
        (Real.exp (a * h + b * h ^ 2) - 1 - a * h - (b + a ^ 2 / 2) * h ^ 2) / h ^ 3 +
          (r / 2) * ((Real.exp (a * h + b * h ^ 2) - 1) / h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [h0]; field_simp [(Set.mem_Ioi.mp hh).ne']; ring
  rw [tendsto_congr' heq]
  exact (tendsto_exp_linear_quad_taylor3 a b).add
    ((tendsto_exp_linear_quad_div_self a b).const_mul (r / 2))

private lemma tendsto_twoExp_num_div_sq (b c r : ℝ) :
    Tendsto
      (fun h : ℝ ↦
        ((1 - (r / 2) * h ^ 2) * Real.exp ((c / 2) * h + b * h ^ 2) -
          (1 - (c / 2) * h - (r / 2) * h ^ 2) * (1 + r * h ^ 2) * Real.exp (c * h)) / h ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (b - r + c ^ 2 / 8)) := by
  have heq :
      (fun h : ℝ ↦
        ((1 - (r / 2) * h ^ 2) * Real.exp ((c / 2) * h + b * h ^ 2) -
          (1 - (c / 2) * h - (r / 2) * h ^ 2) * (1 + r * h ^ 2) * Real.exp (c * h)) / h ^ 2) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
      fun h : ℝ ↦
        (Real.exp ((c / 2) * h + b * h ^ 2) - 1 - (c / 2) * h) / h ^ 2 -
          (Real.exp (c * h + 0 * h ^ 2) - 1 - c * h) / h ^ 2 +
          (c / 2) * ((Real.exp (c * h + 0 * h ^ 2) - 1) / h) -
          (r / 2) * Real.exp ((c / 2) * h + b * h ^ 2) -
          (r / 2 - r ^ 2 / 2 * h ^ 2) * Real.exp (c * h) +
          (r * c / 2 * h) * Real.exp (c * h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [zero_mul, add_zero]; field_simp [(Set.mem_Ioi.mp hh).ne']; ring
  rw [tendsto_congr' heq]
  convert (((((tendsto_exp_linear_quad_taylor2 (c / 2) b).sub
    (tendsto_exp_linear_quad_taylor2 c 0)).add
    ((tendsto_exp_linear_quad_div_self c 0).const_mul (c / 2))).sub
    (tendsto_nhdsWithin_Ioi_of_continuous (by fun_prop : Continuous
      (fun h : ℝ ↦ (r / 2) * Real.exp ((c / 2) * h + b * h ^ 2))))).sub
    (tendsto_nhdsWithin_Ioi_of_continuous (by fun_prop : Continuous
      (fun h : ℝ ↦ (r / 2 - r ^ 2 / 2 * h ^ 2) * Real.exp (c * h))))).add
    (tendsto_nhdsWithin_Ioi_of_continuous (by fun_prop : Continuous
      (fun h : ℝ ↦ (r * c / 2 * h) * Real.exp (c * h)))) using 2; simp; ring

private lemma tendsto_twoExp_num_div_cube (b c r : ℝ) (h0 : b - r + c ^ 2 / 8 = 0) :
    Tendsto
      (fun h : ℝ ↦
        ((1 - (r / 2) * h ^ 2) * Real.exp ((c / 2) * h + b * h ^ 2) -
          (1 - (c / 2) * h - (r / 2) * h ^ 2) * (1 + r * h ^ 2) * Real.exp (c * h)) / h ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((c / 2) * b + (5 / 48) * c ^ 3 - (1 / 4) * r * c)) := by
  have heq :
      (fun h : ℝ ↦
        ((1 - (r / 2) * h ^ 2) * Real.exp ((c / 2) * h + b * h ^ 2) -
          (1 - (c / 2) * h - (r / 2) * h ^ 2) * (1 + r * h ^ 2) * Real.exp (c * h)) / h ^ 3) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
      fun h : ℝ ↦
        (Real.exp ((c / 2) * h + b * h ^ 2) - 1 - (c / 2) * h -
          (b + (c / 2) ^ 2 / 2) * h ^ 2) / h ^ 3 -
          (Real.exp (c * h + 0 * h ^ 2) - 1 - c * h - (0 + c ^ 2 / 2) * h ^ 2) / h ^ 3 +
          (c / 2) * ((Real.exp (c * h + 0 * h ^ 2) - 1 - c * h) / h ^ 2) -
          (r / 2) * ((Real.exp ((c / 2) * h + b * h ^ 2) - 1) / h) -
          (r / 2) * ((Real.exp (c * h + 0 * h ^ 2) - 1) / h) +
          (r * c / 2) * Real.exp (c * h) +
          (r ^ 2 / 2 * h) * Real.exp (c * h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [zero_mul, add_zero]
    have hnum :
        (1 - (r / 2) * h ^ 2) * Real.exp ((c / 2) * h + b * h ^ 2) -
          (1 - (c / 2) * h - (r / 2) * h ^ 2) * (1 + r * h ^ 2) * Real.exp (c * h) =
        (Real.exp ((c / 2) * h + b * h ^ 2) - 1 - (c / 2) * h -
          (b + (c / 2) ^ 2 / 2) * h ^ 2) -
          (Real.exp (c * h) - 1 - c * h - (c ^ 2 / 2) * h ^ 2) +
          (c / 2) * h * (Real.exp (c * h) - 1 - c * h) -
          (r / 2) * h ^ 2 * (Real.exp ((c / 2) * h + b * h ^ 2) - 1) -
          (r / 2) * h ^ 2 * (Real.exp (c * h) - 1) +
          (r * c / 2) * h ^ 3 * Real.exp (c * h) +
          (r ^ 2 / 2) * h ^ 4 * Real.exp (c * h) := by
      linear_combination h ^ 2 * h0
    rw [hnum]; field_simp [(Set.mem_Ioi.mp hh).ne']; ring
  rw [tendsto_congr' heq]
  convert ((((((tendsto_exp_linear_quad_taylor3 (c / 2) b).sub
    (tendsto_exp_linear_quad_taylor3 c 0)).add
    ((tendsto_exp_linear_quad_taylor2 c 0).const_mul (c / 2))).sub
    ((tendsto_exp_linear_quad_div_self (c / 2) b).const_mul (r / 2))).sub
    ((tendsto_exp_linear_quad_div_self c 0).const_mul (r / 2))).add
    (tendsto_nhdsWithin_Ioi_of_continuous (by fun_prop : Continuous
      (fun h : ℝ ↦ (r * c / 2) * Real.exp (c * h))))).add
    (tendsto_nhdsWithin_Ioi_of_continuous (by fun_prop : Continuous
      (fun h : ℝ ↦ (r ^ 2 / 2 * h) * Real.exp (c * h)))) using 2; simp; ring

private lemma tendsto_inhomFlux_singleExp_coeff_ratio {μ D V_half Vx_half α s : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) (hs : s ^ 2 = 1) :
    Tendsto
      (fun Δx : ℝ ↦
        let Pe := pecletStd μ D Δx V_half;
        let Q := velGradParam μ D Δx Vx_half;
        let PeU := Pe + s * α * Q;
        let P := (1 / 2) * Pe - (1 / 4) * α * Q;
        (s * ((1 + α * (Q / 2)) * Real.exp (s * P) - (1 + (s * PeU) / 2)) /
          (PeU * (s * ((1 + α * Q) * Real.exp (s * Pe) - 1)))) /
          (s * weightWTilde (s * PeU) (-(s / 4) * α * Q)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  set p : ℝ := (μ / D) * V_half; set q : ℝ := (μ / D) * Vx_half / 2
  have hp : p ≠ 0 := mul_ne_zero (div_ne_zero hμ hD.ne') hV
  set fn : ℝ → ℝ := fun Δx ↦
    s * ((1 + α * (velGradParam μ D Δx Vx_half / 2)) *
        Real.exp (s * ((1 / 2) * pecletStd μ D Δx V_half -
          (1 / 4) * α * velGradParam μ D Δx Vx_half)) -
      (1 + (s * (pecletStd μ D Δx V_half + s * α * velGradParam μ D Δx Vx_half)) / 2))
  have heq : ∀ Δx : ℝ, fn Δx =
      s * ((1 + (α * q / 2) * Δx ^ 2) *
          Real.exp (((s / 2) * p) * Δx + (-(s / 4) * α * q) * Δx ^ 2) -
        (1 + ((s / 2) * p) * Δx + (α * q / 2) * Δx ^ 2)) := by
    intro Δx; dsimp only [fn]; rw [pecletStd_def, velGradParam_def]
    have hexp :
        s * ((1 / 2) * (μ / D * V_half * Δx) - (1 / 4) * α * (μ / D * Vx_half * (Δx ^ 2 / 2))) =
        ((s / 2) * p) * Δx + (-(s / 4) * α * q) * Δx ^ 2 := by
      dsimp only [p, q]; ring
    rw [hexp]; dsimp only [p, q]; rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
  have hnum2 : Tendsto (fun Δx ↦ fn Δx / Δx ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (s * (-(s / 4) * α * q + p ^ 2 / 8))) := by
    have hlim2 : s * (-(s / 4) * α * q + ((s / 2) * p) ^ 2 / 2) =
        s * (-(s / 4) * α * q + p ^ 2 / 8) := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
    rw [← hlim2]
    refine ((tendsto_singleExp_num_div_sq ((s / 2) * p) (-(s / 4) * α * q)
      (α * q)).const_mul s).congr fun Δx ↦ ?_
    rw [heq Δx]; exact (mul_div_assoc _ _ _).symm
  have hnum3 : -(s / 4) * α * q + p ^ 2 / 8 = 0 →
      Tendsto (fun Δx ↦ fn Δx / Δx ^ 3) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((s / 8 - 1 / 24) * p ^ 3)) := by
    intro h0
    have h0' : -(s / 4) * α * q + ((s / 2) * p) ^ 2 / 2 = 0 := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith
    have hlim : s * (((s / 2) * p) * (-(s / 4) * α * q) + ((s / 2) * p) ^ 3 / 6 +
        (α * q / 2) * ((s / 2) * p)) = (s / 8 - 1 / 24) * p ^ 3 := by
      dsimp only [p, q] at h0 ⊢
      rcases sq_eq_one_iff.mp hs with rfl | rfl
      · linear_combination -(1 / 2 * ((μ / D) * V_half)) * h0
      · linear_combination (3 / 2 * ((μ / D) * V_half)) * h0
    rw [← hlim]
    refine ((tendsto_singleExp_num_div_cube ((s / 2) * p) (-(s / 4) * α * q) (α * q)
      h0').const_mul s).congr fun Δx ↦ ?_
    rw [heq Δx]; exact (mul_div_assoc _ _ _).symm
  have hL3 : -(s / 4) * α * q + p ^ 2 / 8 = 0 →
      (s / 8 - 1 / 24) * p ^ 3 ≠ 0 ∧
        (s / 8 - 1 / 24) * p ^ 3 = ((s * s / 4) * α * q - (1 / 24) * p ^ 2) * p := by
    intro h0
    refine ⟨mul_ne_zero (by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num)
      (pow_ne_zero 3 hp), ?_⟩
    dsimp only [p, q] at h0 ⊢
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · linear_combination ((μ / D) * V_half) * h0
    · linear_combination -((μ / D) * V_half) * h0
  simpa only [fn] using tendsto_coeff_ratio_upwind (f_num := fn) (s_u := s) (s_sign := s)
    (c_q := -(s / 4)) (L₃ := (s / 8 - 1 / 24) * p ^ 3) hμ hD hV hs hL3 hnum2 hnum3
    (tendsto_inhomFlux_denom_div_sq (Vx_half := Vx_half) (α := α) (s := s) hD hs)

private lemma tendsto_inhomFlux_twoExp_coeff_ratio {μ D V_half Vx_half α s : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) (hs : s ^ 2 = 1) :
    Tendsto
      (fun Δx : ℝ ↦
        let Pe := pecletStd μ D Δx V_half;
        let Q := velGradParam μ D Δx Vx_half;
        let PeU := Pe + s * α * Q;
        let P := (1 / 2) * Pe - (1 / 4) * α * Q;
        (s * ((1 - (1 / 2) * (s * PeU)) * (1 + α * Q) * Real.exp (s * Pe) -
          (1 - α * (Q / 2)) * Real.exp (s * P)) /
          (PeU * (s * ((1 + α * Q) * Real.exp (s * Pe) - 1)))) /
          ((-s) * weightWTilde ((-s) * PeU) ((-1 - s / 4) * α * Q)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  set p : ℝ := (μ / D) * V_half; set q : ℝ := (μ / D) * Vx_half / 2
  have hp : p ≠ 0 := mul_ne_zero (div_ne_zero hμ hD.ne') hV
  set fn : ℝ → ℝ := fun Δx ↦
    s * ((1 - (1 / 2) * (s * (pecletStd μ D Δx V_half + s * α * velGradParam μ D Δx Vx_half))) *
        (1 + α * velGradParam μ D Δx Vx_half) * Real.exp (s * pecletStd μ D Δx V_half) -
      (1 - α * (velGradParam μ D Δx Vx_half / 2)) *
        Real.exp (s * ((1 / 2) * pecletStd μ D Δx V_half -
          (1 / 4) * α * velGradParam μ D Δx Vx_half)))
  have heq : ∀ Δx : ℝ, fn Δx =
      (-s) * ((1 - (α * q / 2) * Δx ^ 2) *
          Real.exp (((s * p) / 2) * Δx + (-(s / 4) * α * q) * Δx ^ 2) -
        (1 - ((s * p) / 2) * Δx - (α * q / 2) * Δx ^ 2) * (1 + (α * q) * Δx ^ 2) *
          Real.exp ((s * p) * Δx)) := by
    intro Δx; dsimp only [fn]; rw [pecletStd_def, velGradParam_def]
    have hexp1 :
        s * ((1 / 2) * (μ / D * V_half * Δx) - (1 / 4) * α * (μ / D * Vx_half * (Δx ^ 2 / 2))) =
        ((s * p) / 2) * Δx + (-(s / 4) * α * q) * Δx ^ 2 := by
      dsimp only [p, q]; ring
    have hexp2 : s * (μ / D * V_half * Δx) = (s * p) * Δx := by dsimp only [p]; ring
    rw [hexp1, hexp2]; dsimp only [p, q]; rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
  have hnum2 : Tendsto (fun Δx ↦ fn Δx / Δx ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((-s) * ((-1 - s / 4) * α * q + p ^ 2 / 8))) := by
    have hlim2 : (-s) * (-(s / 4) * α * q - α * q + (s * p) ^ 2 / 8) =
        (-s) * ((-1 - s / 4) * α * q + p ^ 2 / 8) := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
    rw [← hlim2]
    refine ((tendsto_twoExp_num_div_sq (-(s / 4) * α * q) (s * p)
      (α * q)).const_mul (-s)).congr fun Δx ↦ ?_
    rw [heq Δx]; exact (mul_div_assoc _ _ _).symm
  have hnum3 : (-1 - s / 4) * α * q + p ^ 2 / 8 = 0 →
      Tendsto (fun Δx ↦ fn Δx / Δx ^ 3) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((s - 9) / 120) * p ^ 3)) := by
    intro h0
    have h0' : -(s / 4) * α * q - α * q + (s * p) ^ 2 / 8 = 0 := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linarith
    have hlim : (-s) * (((s * p) / 2) * (-(s / 4) * α * q) + (5 / 48) * (s * p) ^ 3 -
        (1 / 4) * (α * q) * (s * p)) = ((s - 9) / 120) * p ^ 3 := by
      dsimp only [p, q] at h0 ⊢
      rcases sq_eq_one_iff.mp hs with rfl | rfl
      · linear_combination -(3 / 10 * ((μ / D) * V_half)) * h0
      · linear_combination -(1 / 6 * ((μ / D) * V_half)) * h0
    rw [← hlim]
    refine ((tendsto_twoExp_num_div_cube (-(s / 4) * α * q) (s * p) (α * q)
      h0').const_mul (-s)).congr fun Δx ↦ ?_
    rw [heq Δx]; exact (mul_div_assoc _ _ _).symm
  have hL3 : (-1 - s / 4) * α * q + p ^ 2 / 8 = 0 →
      ((s - 9) / 120) * p ^ 3 ≠ 0 ∧
        ((s - 9) / 120) * p ^ 3 = (((-s) * s / 4) * α * q - (1 / 24) * p ^ 2) * p := by
    intro h0
    refine ⟨mul_ne_zero (by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num)
      (pow_ne_zero 3 hp), ?_⟩
    dsimp only [p, q] at h0 ⊢
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · linear_combination -(1 / 5 * ((μ / D) * V_half)) * h0
    · linear_combination -(1 / 3 * ((μ / D) * V_half)) * h0
  simpa only [fn] using tendsto_coeff_ratio_upwind (f_num := fn) (s_u := s) (s_sign := -s)
    (c_q := -1 - s / 4) (L₃ := ((s - 9) / 120) * p ^ 3) hμ hD hV (by rw [neg_sq, hs])
    hL3 hnum2 hnum3 (tendsto_inhomFlux_denom_div_sq (Vx_half := Vx_half) (α := α) (s := s) hD hs)

/-- Asymptotic equivalence of the sign-repaired discrete inhomogeneous fluxes (`lines 371–387`,
positive velocity case, $s_j$ coefficient): as $\Delta x \to 0^+$, unconditionally for
$\mu \ne 0$, $0 < D$, $V_{j+1/2} \ne 0$, and all $V_{x,j+1/2}, \alpha_j \in \mathbb{R}$, the ratio
of the $s_j$ coefficients between `inhomFluxIbpPos1DCorrected` and `\eqref{eq:IF_IBP_pos_asymp}`
converges to $1$. -/
theorem tendsto_inhomFlux_pos_sj_coeff_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        let Pe := pecletStd μ D Δx V_half; let Q := velGradParam μ D Δx Vx_half;
        let PePos := pecletUpwindPos Pe Q α; let P := (1 / 2) * Pe - (1 / 4) * α * Q;
        ((1 - (1 / 2) * PePos - (1 + α * (Q / 2)) * Real.exp (-P)) /
          (PePos * (1 - (1 + α * Q) * Real.exp (-Pe)))) /
          (-weightWTilde (-PePos) ((1 / 4) * α * Q)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine (tendsto_inhomFlux_singleExp_coeff_ratio (Vx_half := Vx_half) (α := α) (s := -1)
    hμ hD hV (by norm_num)).congr fun Δx ↦ ?_
  dsimp only; rw [pecletUpwindPos_def]
  simp only [neg_mul, one_mul, mul_neg, neg_div, neg_neg]; ring

/-- Asymptotic equivalence of the sign-repaired discrete inhomogeneous fluxes (`lines 371–387`,
positive velocity case, $s_{j+1}$ coefficient): as $\Delta x \to 0^+$, unconditionally for
$\mu \ne 0$, $0 < D$, $V_{j+1/2} \ne 0$, and all $V_{x,j+1/2}, \alpha_j \in \mathbb{R}$, the ratio
of the $s_{j+1}$ coefficients between `inhomFluxIbpPos1DCorrected` and `\eqref{eq:IF_IBP_pos_asymp}`
converges to $1$. -/
theorem tendsto_inhomFlux_pos_sj1_coeff_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        let Pe := pecletStd μ D Δx V_half; let Q := velGradParam μ D Δx Vx_half;
        let PePos := pecletUpwindPos Pe Q α; let P := (1 / 2) * Pe - (1 / 4) * α * Q;
        (-(((1 + PePos / 2) * (1 + α * Q) * Real.exp (-Pe) -
          (1 - α * (Q / 2)) * Real.exp (-P)) /
          (PePos * (1 - (1 + α * Q) * Real.exp (-Pe))))) /
          weightWTilde PePos (-(3 / 4) * α * Q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine (tendsto_inhomFlux_twoExp_coeff_ratio (Vx_half := Vx_half) (α := α) (s := -1)
    hμ hD hV (by norm_num)).congr fun Δx ↦ ?_
  dsimp only; rw [pecletUpwindPos_def]
  have hq : ((-1 : ℝ) - (-1) / 4) = -(3 / 4) := by norm_num
  rw [hq]; simp only [neg_mul, one_mul, mul_neg, neg_neg, ← sub_eq_add_neg]; ring

/-- Asymptotic equivalence of the discrete inhomogeneous fluxes (`lines 371–387`, negative
velocity case, $s_j$ coefficient): as $\Delta x \to 0^+$, unconditionally for $\mu \ne 0$,
$0 < D$, $V_{j+1/2} \ne 0$, and all $V_{x,j+1/2}, \alpha_j \in \mathbb{R}$, the ratio of the
$s_j$ coefficients between `inhomFluxIbpNeg1D` and `\eqref{eq:IF_IBP_neg_asymp}` converges to
$1$. -/
theorem tendsto_inhomFlux_neg_sj_coeff_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        let Pe := pecletStd μ D Δx V_half; let Q := velGradParam μ D Δx Vx_half;
        let PeNeg := pecletUpwindNeg Pe Q α; let P := (1 / 2) * Pe - (1 / 4) * α * Q;
        (((1 - (1 / 2) * PeNeg) * (1 + α * Q) * Real.exp Pe -
          (1 - α * (Q / 2)) * Real.exp P) /
          (PeNeg * ((1 + α * Q) * Real.exp Pe - 1))) /
          (-weightWTilde (-PeNeg) (-(5 / 4) * α * Q)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine (tendsto_inhomFlux_twoExp_coeff_ratio (Vx_half := Vx_half) (α := α) (s := 1)
    hμ hD hV (by norm_num)).congr fun Δx ↦ ?_
  dsimp only; rw [pecletUpwindNeg_def]
  have hq : (-1 - (1 : ℝ) / 4) = -(5 / 4) := by norm_num
  rw [hq]; simp only [one_mul, neg_mul]

/-- Asymptotic equivalence of the discrete inhomogeneous fluxes (`lines 371–387`, negative
velocity case, $s_{j+1}$ coefficient): as $\Delta x \to 0^+$, unconditionally for $\mu \ne 0$,
$0 < D$, $V_{j+1/2} \ne 0$, and all $V_{x,j+1/2}, \alpha_j \in \mathbb{R}$, the ratio of the
$s_{j+1}$ coefficients between `inhomFluxIbpNeg1D` and `\eqref{eq:IF_IBP_neg_asymp}` converges to
$1$. -/
theorem tendsto_inhomFlux_neg_sj1_coeff_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        let Pe := pecletStd μ D Δx V_half; let Q := velGradParam μ D Δx Vx_half;
        let PeNeg := pecletUpwindNeg Pe Q α; let P := (1 / 2) * Pe - (1 / 4) * α * Q;
        (((1 + α * (Q / 2)) * Real.exp P - (1 + PeNeg / 2)) /
          (PeNeg * ((1 + α * Q) * Real.exp Pe - 1))) /
          weightWTilde PeNeg (-(1 / 4) * α * Q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine (tendsto_inhomFlux_singleExp_coeff_ratio (Vx_half := Vx_half) (α := α) (s := 1)
    hμ hD hV (by norm_num)).congr fun Δx ↦ ?_
  dsimp only; rw [pecletUpwindNeg_def]
  simp only [one_mul]

/-- Lemma 3.4 (`lines 371–387`) wired directly to the positive-velocity $s_j$ inhomogeneous flux
functions: `inhomFluxIbpPos1DCorrected / inhomFluxPwlPos1D` at $(s_j, s_{j+1}) = (1, 0)$ converges
to $1$ as $\Delta x \to 0^+$. -/
theorem tendsto_inhomFlux_pos_sj_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        inhomFluxIbpPos1DCorrected Δx (pecletStd μ D Δx V_half)
          (velGradParam μ D Δx Vx_half) α 1 0 /
        inhomFluxPwlPos1D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 1 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine (tendsto_inhomFlux_pos_sj_coeff_ratio (Vx_half := Vx_half) (α := α) hμ hD hV).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δx hΔx
  simp only [inhomFluxIbpPos1DCorrected_def, inhomFluxPwlPos1D_def, mul_one, mul_zero, sub_zero,
    zero_sub]
  exact (mul_div_mul_left _ _ (neg_ne_zero.mpr (Set.mem_Ioi.mp hΔx).ne')).symm

/-- Lemma 3.4 (`lines 371–387`) wired directly to the positive-velocity $s_{j+1}$ inhomogeneous
flux functions: `inhomFluxIbpPos1DCorrected / inhomFluxPwlPos1D` at $(s_j, s_{j+1}) = (0, 1)$
converges to $1$ as $\Delta x \to 0^+$. -/
theorem tendsto_inhomFlux_pos_sj1_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        inhomFluxIbpPos1DCorrected Δx (pecletStd μ D Δx V_half)
          (velGradParam μ D Δx Vx_half) α 0 1 /
        inhomFluxPwlPos1D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 0 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine (tendsto_inhomFlux_pos_sj1_coeff_ratio (Vx_half := Vx_half) (α := α) hμ hD hV).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δx hΔx
  simp only [inhomFluxIbpPos1DCorrected_def, inhomFluxPwlPos1D_def, mul_one, mul_zero, zero_sub,
    sub_zero]
  exact (mul_div_mul_left _ _ (neg_ne_zero.mpr (Set.mem_Ioi.mp hΔx).ne')).symm

/-- Lemma 3.4 (`lines 371–387`) wired directly to the negative-velocity $s_j$ inhomogeneous flux
functions: `inhomFluxIbpNeg1D / inhomFluxPwlNeg1D` at $(s_j, s_{j+1}) = (1, 0)$ converges to $1$
as $\Delta x \to 0^+$. -/
theorem tendsto_inhomFlux_neg_sj_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        inhomFluxIbpNeg1D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 1 0 /
        inhomFluxPwlNeg1D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 1 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine (tendsto_inhomFlux_neg_sj_coeff_ratio (Vx_half := Vx_half) (α := α) hμ hD hV).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δx hΔx
  simp only [inhomFluxIbpNeg1D_def, inhomFluxPwlNeg1D_def, mul_one, mul_zero, add_zero, zero_sub]
  exact (mul_div_mul_left _ _ (neg_ne_zero.mpr (Set.mem_Ioi.mp hΔx).ne')).symm

/-- Lemma 3.4 (`lines 371–387`) wired directly to the negative-velocity $s_{j+1}$ inhomogeneous
flux functions: `inhomFluxIbpNeg1D / inhomFluxPwlNeg1D` at $(s_j, s_{j+1}) = (0, 1)$ converges
to $1$ as $\Delta x \to 0^+$. -/
theorem tendsto_inhomFlux_neg_sj1_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        inhomFluxIbpNeg1D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 0 1 /
        inhomFluxPwlNeg1D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 0 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine (tendsto_inhomFlux_neg_sj1_coeff_ratio (Vx_half := Vx_half) (α := α) hμ hD hV).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δx hΔx
  simp only [inhomFluxIbpNeg1D_def, inhomFluxPwlNeg1D_def, mul_one, mul_zero, zero_add, sub_zero]
  exact (mul_div_mul_left _ _ (neg_ne_zero.mpr (Set.mem_Ioi.mp hΔx).ne')).symm

end Papers.arxiv_2204_03425
