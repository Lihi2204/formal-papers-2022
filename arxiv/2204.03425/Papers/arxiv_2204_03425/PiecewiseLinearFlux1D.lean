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

public import Papers.arxiv_2204_03425.PiecewiseLinear1D

/-!
# Piecewise-Linear Discrete Fluxes, Asymptotic Limits, and Monotonicity

This module formalizes Sections 3.3.1 and 3.3.2 of Cheng and ten Thije Boonkkamp
(`arXiv:2204.03425`):
- the trapezoidal-rule and asymptotic upwind-adjusted homogeneous fluxes
  (`\eqref{eq:HF_mod_IBP_ctr}`–`\eqref{eq:HF_IBP_neg_asymp}`),
- asymptotic equivalence of the homogeneous flux coefficients as $\Delta x \to 0^+$
  (Lemma `\ref{lem:fluxes_IBP_HF_asymp}`),
- exact upwind-to-downwind coefficient ratio and monotonicity comparisons relative to the
  piecewise-constant scheme (`lines 345–349`),
- the modified inhomogeneous weight $\widetilde{W}(z, q)$ (`line 382`) and discrete inhomogeneous
  fluxes (`\eqref{eq:IF_mod_IBPpos}`–`\eqref{eq:IF_IBP_neg_asymp}`), including the sign-erratum
  counterexample for `\eqref{eq:IF_mod_IBPpos}` (`line 359`) and its repaired form (see
  `PiecewiseLinearAsymptotics1D` for the four $\Delta x \to 0^+$ inhomogeneous coefficient limits
  of Lemma 3.4).

## Main declarations
- `homFluxIbpCtr1D`, `homFluxIbpPos1D`, `homFluxIbpNeg1D`, `homFluxPwlPos1D`, `homFluxPwlNeg1D`
- `homFluxIbpCtr1D_of_mul_eq_zero`, `homFluxIbpPos1D_of_mul_eq_zero`,
  `homFluxIbpNeg1D_of_mul_eq_zero`
- `tendsto_homFlux_pos_coeff_ratio`, `tendsto_homFlux_neg_coeff_ratio`,
  `tendsto_homFlux_pos_cj_ratio`, `tendsto_homFlux_pos_cj1_ratio`,
  `tendsto_homFlux_neg_cj_ratio`, `tendsto_homFlux_neg_cj1_ratio`
- `homFluxPwlPos_coeff_ratio`, `homFluxPwlPos_upwind_lt_std_of_pos`,
  `homFluxPwlPos_std_lt_upwind_of_neg`, `homFluxPwlNeg_coeff_ratio`,
  `homFluxPwlNeg_upwind_lt_std_of_pos`, `homFluxPwlNeg_std_lt_upwind_of_neg`
- `weightWTilde`, `tendsto_abs_weightWTilde_atTop_of_ne_zero`, `inhomFluxIbpPos1D`,
  `inhomFluxIbpPos1DCorrected`, `inhomFluxIbpNeg1D`, `inhomFluxPwlPos1D`, `inhomFluxPwlNeg1D`
- `inhomFluxIbpPos1D_sign_counterexample`, `inhomFluxIbpPos1DCorrected_of_mul_eq_zero`,
  `inhomFluxIbpNeg1D_of_mul_eq_zero`

## Source correspondence
- `CF_vel_final.tex` Section 3.3.1: Eqs. `(21a)`–`(22b)`, line 281,
  Lemma 3.3 (`lem:fluxes_IBP_HF_asymp`), and lines 345–349
- `CF_vel_final.tex` Section 3.3.2: Eqs. `(23a)`–`(24b)` and lines 350–388

## Formalization notes
- `CF_vel_final.tex` line 359 (Eq. `(23a)`): the denominator is printed as
  $\mathrm{Pe}_{j+1/2}^+((1+\alpha_j Q_{j+1/2})e^{-\mathrm{Pe}_{j+1/2}} - 1)$ instead of
  $\mathrm{Pe}_{j+1/2}^+(1 - (1+\alpha_j Q_{j+1/2})e^{-\mathrm{Pe}_{j+1/2}})$ (cf. Eq. `(21b)`,
  line 294), negating the flux relative to Eq. `(8b)` when $Q = 0$ (line 369) and relative to
  Eq. `(24a)` as $\Delta x \to 0^+$. See `inhomFluxIbpPos1D_sign_counterexample` and
  `inhomFluxIbpPos1DCorrected`.
-/

@[expose] public section

namespace Papers.arxiv_2204_03425

open Filter MeasureTheory intervalIntegral

/-! ### Discrete Homogeneous Fluxes (`\eqref{eq:HF_mod_IBP_ctr}`–`\eqref{eq:HF_IBP_neg_asymp}`) -/

/-- Trapezoidal-rule homogeneous flux centered at $\eta = 1/2$ (`\eqref{eq:HF_mod_IBP_ctr}`). -/
noncomputable def homFluxIbpCtr1D (D Δx Pe Q α c_j c_j1 : ℝ) : ℝ :=
  -(D / Δx) * (1 / (1 + (α / 2) * Q)) * (bernoulliB Pe * c_j1 - bernoulliB (-Pe) * c_j)

/-- Trapezoidal-rule homogeneous flux centered at $\eta = 0$ (`\eqref{eq:HF_mod_IBP_pos}`). -/
noncomputable def homFluxIbpPos1D (D Δx Pe Q α c_j c_j1 : ℝ) : ℝ :=
  let PePos := pecletUpwindPos Pe Q α;
  let denom := 1 - (1 + α * Q) * Real.exp (-Pe);
  -(D / Δx) * ((Real.exp (-Pe) * PePos / denom) * c_j1 - (PePos / denom) * c_j)

/-- Trapezoidal-rule homogeneous flux centered at $\eta = 1$ (`\eqref{eq:HF_mod_IBP_neg}`). -/
noncomputable def homFluxIbpNeg1D (D Δx Pe Q α c_j c_j1 : ℝ) : ℝ :=
  let PeNeg := pecletUpwindNeg Pe Q α;
  let denom := (1 + α * Q) * Real.exp Pe - 1;
  -(D / Δx) * ((PeNeg / denom) * c_j1 - (Real.exp Pe * PeNeg / denom) * c_j)

/-- Asymptotic upwind-adjusted homogeneous flux for $V_{j+1/2} > 0$
(`\eqref{eq:HF_IBP_pos_asymp}`). -/
noncomputable def homFluxPwlPos1D (D Δx Pe Q α c_j c_j1 : ℝ) : ℝ :=
  -(D / Δx) * (Real.exp (-α * Q) * bernoulliB (pecletUpwindPos Pe Q α) * c_j1 -
    bernoulliB (-pecletUpwindPos Pe Q α) * c_j)

theorem homFluxPwlPos1D_def (D Δx Pe Q α c_j c_j1 : ℝ) :
    homFluxPwlPos1D D Δx Pe Q α c_j c_j1 =
      -(D / Δx) * (Real.exp (-α * Q) * bernoulliB (pecletUpwindPos Pe Q α) * c_j1 -
        bernoulliB (-pecletUpwindPos Pe Q α) * c_j) :=
  rfl

/-- Asymptotic upwind-adjusted homogeneous flux for $V_{j+1/2} < 0$
(`\eqref{eq:HF_IBP_neg_asymp}`). -/
noncomputable def homFluxPwlNeg1D (D Δx Pe Q α c_j c_j1 : ℝ) : ℝ :=
  -(D / Δx) * (bernoulliB (pecletUpwindNeg Pe Q α) * c_j1 -
    Real.exp (-α * Q) * bernoulliB (-pecletUpwindNeg Pe Q α) * c_j)

theorem homFluxPwlNeg1D_def (D Δx Pe Q α c_j c_j1 : ℝ) :
    homFluxPwlNeg1D D Δx Pe Q α c_j c_j1 =
      -(D / Δx) * (bernoulliB (pecletUpwindNeg Pe Q α) * c_j1 -
        Real.exp (-α * Q) * bernoulliB (-pecletUpwindNeg Pe Q α) * c_j) :=
  rfl

/-- Reduction to piecewise-constant homogeneous flux when $\alpha_j Q_{j+1/2} = 0$. -/
@[simp]
theorem homFluxPwlPos1D_of_mul_eq_zero {D Δx Pe Q α c_j c_j1 : ℝ} (h : α * Q = 0) :
    homFluxPwlPos1D D Δx Pe Q α c_j c_j1 = homFluxStd1D D Δx Pe c_j c_j1 := by
  simp [homFluxPwlPos1D_def, homFluxStd1D_def, pecletUpwindPos_def, h]

/-- Reduction to piecewise-constant homogeneous flux when $\alpha_j Q_{j+1/2} = 0$. -/
@[simp]
theorem homFluxPwlNeg1D_of_mul_eq_zero {D Δx Pe Q α c_j c_j1 : ℝ} (h : α * Q = 0) :
    homFluxPwlNeg1D D Δx Pe Q α c_j c_j1 = homFluxStd1D D Δx Pe c_j c_j1 := by
  simp [homFluxPwlNeg1D_def, homFluxStd1D_def, pecletUpwindNeg_def, h]

/-- Reduction of the centered integration-by-parts homogeneous flux `\eqref{eq:HF_mod_IBP_ctr}`
to `\eqref{eq:HF_std}` when $\alpha_j Q_{j+1/2} = 0$ (`line 281`). -/
theorem homFluxIbpCtr1D_of_mul_eq_zero {D Δx Pe Q α c_j c_j1 : ℝ} (h : α * Q = 0) :
    homFluxIbpCtr1D D Δx Pe Q α c_j c_j1 = homFluxStd1D D Δx Pe c_j c_j1 := by
  have h2 : (α / 2) * Q = 0 := by
    calc (α / 2) * Q = (α * Q) / 2 := by ring
      _ = 0 := by rw [h, zero_div]
  simp [homFluxIbpCtr1D, homFluxStd1D_def, h2]

/-- Reduction of the positive-velocity integration-by-parts homogeneous flux
`\eqref{eq:HF_mod_IBP_pos}` to `\eqref{eq:HF_std}` when $\alpha_j Q_{j+1/2} = 0$ (`line 281`). -/
theorem homFluxIbpPos1D_of_mul_eq_zero {D Δx Pe Q α c_j c_j1 : ℝ}
    (hPe : Pe ≠ 0) (h : α * Q = 0) :
    homFluxIbpPos1D D Δx Pe Q α c_j c_j1 = homFluxStd1D D Δx Pe c_j c_j1 := by
  rw [homFluxIbpPos1D, homFluxStd1D_def, pecletUpwindPos_def,
    bernoulliB_of_ne_zero hPe, bernoulliB_of_ne_zero (neg_ne_zero.mpr hPe)]
  simp only [h, sub_zero, add_zero, one_mul]
  have hden1 : 1 - Real.exp (-Pe) ≠ 0 := by
    intro h0
    exact neg_ne_zero.mpr hPe (Real.exp_injective (by linarith [Real.exp_zero]))
  have hden2 : Real.exp Pe - 1 ≠ 0 := by
    intro h0
    exact hPe (Real.exp_injective (by linarith [Real.exp_zero]))
  have hc1 : Real.exp (-Pe) * Pe / (1 - Real.exp (-Pe)) = Pe / (Real.exp Pe - 1) := by
    rw [div_eq_div_iff hden1 hden2]
    have hexp : Real.exp (-Pe) * Real.exp Pe = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination Pe * hexp
  have hc0 : Pe / (1 - Real.exp (-Pe)) = -Pe / (Real.exp (-Pe) - 1) := by
    rw [div_eq_div_iff hden1 (by intro h0; exact hden1 (by linarith))]
    ring
  rw [hc1, hc0]

/-- Reduction of the negative-velocity integration-by-parts homogeneous flux
`\eqref{eq:HF_mod_IBP_neg}` to `\eqref{eq:HF_std}` when $\alpha_j Q_{j+1/2} = 0$ (`line 281`). -/
theorem homFluxIbpNeg1D_of_mul_eq_zero {D Δx Pe Q α c_j c_j1 : ℝ}
    (hPe : Pe ≠ 0) (h : α * Q = 0) :
    homFluxIbpNeg1D D Δx Pe Q α c_j c_j1 = homFluxStd1D D Δx Pe c_j c_j1 := by
  rw [homFluxIbpNeg1D, homFluxStd1D_def, pecletUpwindNeg_def,
    bernoulliB_neg_eq_exp_mul, bernoulliB_of_ne_zero hPe]
  simp only [h, add_zero, one_mul]
  ring

/-! ### Derivative-at-Zero Slope Limits and Lemma `\ref{lem:fluxes_IBP_HF_asymp}` -/

private lemma tendsto_exp_linear_quad_div_self {a b : ℝ} :
    Tendsto (fun h : ℝ ↦ (Real.exp (a * h + b * h ^ 2) - 1) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  have h1 : HasDerivAt (fun h : ℝ ↦ a * h) a 0 := by
    simpa [id_def] using (hasDerivAt_id (0 : ℝ)).const_mul a
  have h2 : HasDerivAt (fun h : ℝ ↦ b * (h * h)) 0 0 := by
    simpa [id_def] using ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul b
  have hf : HasDerivAt (fun h : ℝ ↦ Real.exp (a * h + b * (h * h))) a 0 := by
    simpa using (h1.add h2).exp
  refine hf.tendsto_slope_zero_right.congr fun h ↦ ?_
  simp only [zero_add, mul_zero, add_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div, sq]

private lemma tendsto_ibp_linear_factor_div_self {a b : ℝ} :
    Tendsto (fun h : ℝ ↦ ((1 + b * h ^ 2) * Real.exp (a * h) - 1) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  have h1 : HasDerivAt (fun h : ℝ ↦ a * h) a 0 := by
    simpa [id_def] using (hasDerivAt_id (0 : ℝ)).const_mul a
  have h2 : HasDerivAt (fun h : ℝ ↦ 1 + b * (h * h)) 0 0 := by
    simpa [id_def] using
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul b).const_add 1
  have hg : HasDerivAt (fun h : ℝ ↦ (1 + b * (h * h)) * Real.exp (a * h)) a 0 := by
    simpa using h2.fun_mul h1.exp
  refine hg.tendsto_slope_zero_right.congr fun h ↦ ?_
  simp only [zero_add, mul_zero, add_zero, Real.exp_zero, mul_one, smul_eq_mul, inv_mul_eq_div, sq]

/-- Lemma `\ref{lem:fluxes_IBP_HF_asymp}` (positive velocity case, lines 312–341):
as $\Delta x \to 0^+$, the ratios of both the $c_j$ and $c_{j+1}$ coefficients between the
integration-by-parts homogeneous flux `\eqref{eq:HF_mod_IBP_pos}` and the asymptotic
exponential flux `\eqref{eq:HF_IBP_pos_asymp}` converge to $1$. -/
theorem tendsto_homFlux_pos_coeff_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        let Pe := pecletStd μ D Δx V_half
        let Q := velGradParam μ D Δx Vx_half
        ((1 + α * Q) * Real.exp (-Pe) - 1) / (Real.exp (α * Q) * Real.exp (-Pe) - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  set p : ℝ := (μ / D) * V_half
  set q : ℝ := (μ / D) * Vx_half / 2
  have hp : p ≠ 0 := mul_ne_zero (div_ne_zero hμ hD.ne') hV
  have hnum : Tendsto
      (fun Δx : ℝ ↦
        ((1 + α * velGradParam μ D Δx Vx_half) * Real.exp (-pecletStd μ D Δx V_half) - 1) / Δx)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-p)) := by
    refine (tendsto_ibp_linear_factor_div_self (a := -p) (b := α * q)).congr fun Δx ↦ ?_
    rw [pecletStd_def, velGradParam_def]
    dsimp only [p, q]
    ring_nf
  have hden : Tendsto
      (fun Δx : ℝ ↦
        (Real.exp (α * velGradParam μ D Δx Vx_half) *
          Real.exp (-pecletStd μ D Δx V_half) - 1) / Δx)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-p)) := by
    refine (tendsto_exp_linear_quad_div_self (a := -p) (b := α * q)).congr fun Δx ↦ ?_
    rw [pecletStd_def, velGradParam_def, ← Real.exp_add]
    dsimp only [p, q]
    ring_nf
  have hdiv := hnum.div hden (neg_ne_zero.mpr hp)
  rw [div_self (neg_ne_zero.mpr hp)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δx hΔx
  rw [Set.mem_Ioi] at hΔx
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hΔx.ne']

/-- Lemma `\ref{lem:fluxes_IBP_HF_asymp}` (negative velocity case, line 340):
as $\Delta x \to 0^+$, the ratio of coefficients between `\eqref{eq:HF_mod_IBP_neg}` and
`\eqref{eq:HF_IBP_neg_asymp}` converges to $1$. -/
theorem tendsto_homFlux_neg_coeff_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        let Pe := pecletStd μ D Δx V_half
        let Q := velGradParam μ D Δx Vx_half
        (Real.exp (α * Q) * Real.exp Pe - 1) / ((1 + α * Q) * Real.exp Pe - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  set p : ℝ := (μ / D) * V_half
  set q : ℝ := (μ / D) * Vx_half / 2
  have hp : p ≠ 0 := mul_ne_zero (div_ne_zero hμ hD.ne') hV
  have hnum : Tendsto
      (fun Δx : ℝ ↦
        (Real.exp (α * velGradParam μ D Δx Vx_half) *
          Real.exp (pecletStd μ D Δx V_half) - 1) / Δx)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds p) := by
    refine (tendsto_exp_linear_quad_div_self (a := p) (b := α * q)).congr fun Δx ↦ ?_
    rw [pecletStd_def, velGradParam_def, ← Real.exp_add]
    dsimp only [p, q]
    ring_nf
  have hden : Tendsto
      (fun Δx : ℝ ↦
        ((1 + α * velGradParam μ D Δx Vx_half) * Real.exp (pecletStd μ D Δx V_half) - 1) / Δx)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds p) := by
    refine (tendsto_ibp_linear_factor_div_self (a := p) (b := α * q)).congr fun Δx ↦ ?_
    rw [pecletStd_def, velGradParam_def]
    dsimp only [p, q]
    ring_nf
  have hdiv := hnum.div hden hp
  rw [div_self hp] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δx hΔx
  rw [Set.mem_Ioi] at hΔx
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hΔx.ne']

/-- Lemma `\ref{lem:fluxes_IBP_HF_asymp}` wired directly to the positive-velocity $c_j$ flux
functions: the ratio `homFluxPwlPos1D / homFluxIbpPos1D` at $(c_j, c_{j+1}) = (1, 0)$ converges
to $1$ as $\Delta x \to 0^+$. -/
theorem tendsto_homFlux_pos_cj_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        homFluxPwlPos1D D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 1 0 /
          homFluxIbpPos1D D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 1 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  set p : ℝ := (μ / D) * V_half
  set q : ℝ := (μ / D) * Vx_half / 2
  have hp : p ≠ 0 := mul_ne_zero (div_ne_zero hμ hD.ne') hV
  have hlin_ne : ∀ᶠ Δx in nhdsWithin 0 (Set.Ioi 0), p - α * q * Δx ≠ 0 := by
    have hcont : Continuous (fun Δx : ℝ ↦ p - α * q * Δx) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    exact (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds :
      Tendsto (fun Δx : ℝ ↦ p - α * q * Δx) (nhdsWithin 0 (Set.Ioi 0)) (nhds p)).eventually_ne hp
  have hden_ne : ∀ᶠ Δx in nhdsWithin 0 (Set.Ioi 0),
      ((1 + α * q * Δx ^ 2) * Real.exp (-p * Δx) - 1) / Δx ≠ 0 :=
    (tendsto_ibp_linear_factor_div_self (a := -p) (b := α * q)).eventually_ne (neg_ne_zero.mpr hp)
  refine (tendsto_homFlux_pos_coeff_ratio (Vx_half := Vx_half) (α := α) hμ hD hV).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hlin_ne, hden_ne] with Δx hΔx hlin hden
  rw [Set.mem_Ioi] at hΔx
  set Pe := pecletStd μ D Δx V_half
  set Q := velGradParam μ D Δx Vx_half
  have hPePos : pecletUpwindPos Pe Q α ≠ 0 := by
    have hfac : pecletUpwindPos Pe Q α = Δx * (p - α * q * Δx) := by
      dsimp only [Pe, Q, p, q]
      rw [pecletUpwindPos_def, pecletStd_def, velGradParam_def]
      ring
    rw [hfac]
    exact mul_ne_zero hΔx.ne' hlin
  have hexp_eq : Real.exp (-pecletUpwindPos Pe Q α) = Real.exp (α * Q) * Real.exp (-Pe) := by
    rw [← Real.exp_add, pecletUpwindPos_def]
    ring_nf
  have hexp_sub : Real.exp (α * Q) * Real.exp (-Pe) - 1 ≠ 0 := by
    rw [← hexp_eq]
    intro h0
    exact neg_ne_zero.mpr hPePos (Real.exp_injective (by linarith [Real.exp_zero]))
  have h1sub : 1 - (1 + α * Q) * Real.exp (-Pe) ≠ 0 := by
    intro h0
    apply hden
    have harg : (1 + α * q * Δx ^ 2) * Real.exp (-p * Δx) - 1 =
        -((1 - (1 + α * Q) * Real.exp (-Pe))) := by
      dsimp only [Pe, Q, p, q]
      rw [pecletStd_def, velGradParam_def]
      ring_nf
    rw [harg, h0, neg_zero, zero_div]
  rw [homFluxPwlPos1D_def, homFluxIbpPos1D, bernoulliB_of_ne_zero (neg_ne_zero.mpr hPePos),
    hexp_eq]
  field_simp [hD.ne', hΔx.ne', hPePos, h1sub, hexp_sub]
  ring

/-- Lemma `\ref{lem:fluxes_IBP_HF_asymp}` wired directly to the positive-velocity $c_{j+1}$ flux
functions: the ratio `homFluxPwlPos1D / homFluxIbpPos1D` at $(c_j, c_{j+1}) = (0, 1)$ converges
to $1$ as $\Delta x \to 0^+$. -/
theorem tendsto_homFlux_pos_cj1_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        homFluxPwlPos1D D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 0 1 /
          homFluxIbpPos1D D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 0 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine (tendsto_homFlux_pos_cj_ratio (Vx_half := Vx_half) (α := α) hμ hD hV).congr fun Δx ↦ ?_
  set Pe := pecletStd μ D Δx V_half
  set Q := velGradParam μ D Δx Vx_half
  have hpwl : homFluxPwlPos1D D Δx Pe Q α 0 1 =
      -Real.exp (-Pe) * homFluxPwlPos1D D Δx Pe Q α 1 0 := by
    rw [homFluxPwlPos1D_def, homFluxPwlPos1D_def]
    have hB : Real.exp (-α * Q) * bernoulliB (pecletUpwindPos Pe Q α) =
        Real.exp (-Pe) * bernoulliB (-pecletUpwindPos Pe Q α) := by
      rw [bernoulliB_neg_eq_exp_mul, ← mul_assoc, ← Real.exp_add]
      congr 2
      rw [pecletUpwindPos_def]
      ring
    rw [hB]
    ring
  have hibp : homFluxIbpPos1D D Δx Pe Q α 0 1 =
      -Real.exp (-Pe) * homFluxIbpPos1D D Δx Pe Q α 1 0 := by
    rw [homFluxIbpPos1D, homFluxIbpPos1D]
    ring
  rw [hpwl, hibp, mul_div_mul_left _ _ (neg_ne_zero.mpr (Real.exp_ne_zero _))]

/-- Lemma `\ref{lem:fluxes_IBP_HF_asymp}` wired directly to the negative-velocity $c_{j+1}$ flux
functions: the ratio `homFluxPwlNeg1D / homFluxIbpNeg1D` at $(c_j, c_{j+1}) = (0, 1)$ converges
to $1$ as $\Delta x \to 0^+$. -/
theorem tendsto_homFlux_neg_cj1_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        homFluxPwlNeg1D D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 0 1 /
          homFluxIbpNeg1D D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 0 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  set p : ℝ := (μ / D) * V_half
  set q : ℝ := (μ / D) * Vx_half / 2
  have hp : p ≠ 0 := mul_ne_zero (div_ne_zero hμ hD.ne') hV
  have hlin_ne : ∀ᶠ Δx in nhdsWithin 0 (Set.Ioi 0), p + α * q * Δx ≠ 0 := by
    have hcont : Continuous (fun Δx : ℝ ↦ p + α * q * Δx) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds :
      Tendsto (fun Δx : ℝ ↦ p + α * q * Δx) (nhdsWithin 0 (Set.Ioi 0)) (nhds p)).eventually_ne hp
  have hden_ne : ∀ᶠ Δx in nhdsWithin 0 (Set.Ioi 0),
      ((1 + α * q * Δx ^ 2) * Real.exp (p * Δx) - 1) / Δx ≠ 0 :=
    (tendsto_ibp_linear_factor_div_self (a := p) (b := α * q)).eventually_ne hp
  have hinv := (tendsto_homFlux_neg_coeff_ratio (Vx_half := Vx_half) (α := α) hμ hD hV).inv₀
    one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hlin_ne, hden_ne] with Δx hΔx hlin hden
  rw [Set.mem_Ioi] at hΔx
  set Pe := pecletStd μ D Δx V_half
  set Q := velGradParam μ D Δx Vx_half
  have hPeNeg : pecletUpwindNeg Pe Q α ≠ 0 := by
    have hfac : pecletUpwindNeg Pe Q α = Δx * (p + α * q * Δx) := by
      dsimp only [Pe, Q, p, q]
      rw [pecletUpwindNeg_def, pecletStd_def, velGradParam_def]
      ring
    rw [hfac]
    exact mul_ne_zero hΔx.ne' hlin
  have hexp_eq : Real.exp (pecletUpwindNeg Pe Q α) = Real.exp (α * Q) * Real.exp Pe := by
    rw [← Real.exp_add, pecletUpwindNeg_def]
    ring_nf
  have hexp_sub : Real.exp (α * Q) * Real.exp Pe - 1 ≠ 0 := by
    rw [← hexp_eq]
    intro h0
    exact hPeNeg (Real.exp_injective (by linarith [Real.exp_zero]))
  have hden' : (1 + α * Q) * Real.exp Pe - 1 ≠ 0 := by
    intro h0
    apply hden
    have harg : (1 + α * q * Δx ^ 2) * Real.exp (p * Δx) - 1 =
        (1 + α * Q) * Real.exp Pe - 1 := by
      dsimp only [Pe, Q, p, q]
      rw [pecletStd_def, velGradParam_def]
      ring_nf
    rw [harg, h0, zero_div]
  simp only [inv_div]
  rw [homFluxPwlNeg1D_def, homFluxIbpNeg1D, bernoulliB_of_ne_zero hPeNeg, hexp_eq]
  field_simp [hD.ne', hΔx.ne', hPeNeg, hden', hexp_sub]
  ring

/-- Lemma `\ref{lem:fluxes_IBP_HF_asymp}` wired directly to the negative-velocity $c_j$ flux
functions: the ratio `homFluxPwlNeg1D / homFluxIbpNeg1D` at $(c_j, c_{j+1}) = (1, 0)$ converges
to $1$ as $\Delta x \to 0^+$. -/
theorem tendsto_homFlux_neg_cj_ratio {μ D V_half Vx_half α : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hV : V_half ≠ 0) :
    Tendsto
      (fun Δx : ℝ ↦
        homFluxPwlNeg1D D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 1 0 /
          homFluxIbpNeg1D D Δx (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α 1 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine (tendsto_homFlux_neg_cj1_ratio (Vx_half := Vx_half) (α := α) hμ hD hV).congr fun Δx ↦ ?_
  set Pe := pecletStd μ D Δx V_half
  set Q := velGradParam μ D Δx Vx_half
  have hpwl : homFluxPwlNeg1D D Δx Pe Q α 1 0 =
      -Real.exp Pe * homFluxPwlNeg1D D Δx Pe Q α 0 1 := by
    rw [homFluxPwlNeg1D_def, homFluxPwlNeg1D_def]
    have hB : Real.exp (-α * Q) * bernoulliB (-pecletUpwindNeg Pe Q α) =
        Real.exp Pe * bernoulliB (pecletUpwindNeg Pe Q α) := by
      rw [bernoulliB_neg_eq_exp_mul, ← mul_assoc, ← Real.exp_add]
      congr 2
      rw [pecletUpwindNeg_def]
      ring
    rw [hB]
    ring
  have hibp : homFluxIbpNeg1D D Δx Pe Q α 1 0 =
      -Real.exp Pe * homFluxIbpNeg1D D Δx Pe Q α 0 1 := by
    rw [homFluxIbpNeg1D, homFluxIbpNeg1D]
    ring
  rw [hpwl, hibp, mul_div_mul_left _ _ (neg_ne_zero.mpr (Real.exp_ne_zero _))]

/-! ### Upwind-to-Downwind Ratio and Monotonicity Comparison (Lines 345–349) -/

/-- Exact upwind-to-downwind coefficient ratio (`line 347`):
$\frac{B(-\mathrm{Pe}_{j+1/2}^+)}{e^{-\alpha_j Q_{j+1/2}} B(\mathrm{Pe}_{j+1/2}^+)}
= e^{\mathrm{Pe}_{j+1/2}} = \frac{B(-\mathrm{Pe}_{j+1/2})}{B(\mathrm{Pe}_{j+1/2})}$. -/
theorem homFluxPwlPos_coeff_ratio (Pe Q α : ℝ) :
    bernoulliB (-pecletUpwindPos Pe Q α) /
        (Real.exp (-α * Q) * bernoulliB (pecletUpwindPos Pe Q α)) =
      Real.exp Pe := by
  rw [bernoulliB_neg_eq_exp_mul, mul_div_mul_right _ _ (bernoulliB_pos _).ne',
    ← Real.exp_sub, pecletUpwindPos_def]
  congr 1
  ring

/-- When $\alpha_j Q_{j+1/2} > 0$, $\mathrm{Pe}_{j+1/2}^+ < \mathrm{Pe}_{j+1/2}$, so the upwind
coefficient $B(-\mathrm{Pe}_{j+1/2}^+)$ is strictly smaller than $B(-\mathrm{Pe}_{j+1/2})$
(`line 348`). -/
theorem homFluxPwlPos_upwind_lt_std_of_pos {Pe Q α : ℝ} (hαQ : 0 < α * Q) :
    bernoulliB (-pecletUpwindPos Pe Q α) < bernoulliB (-Pe) ∧
      Real.exp (-α * Q) * bernoulliB (pecletUpwindPos Pe Q α) < bernoulliB Pe := by
  have h1 : bernoulliB (-pecletUpwindPos Pe Q α) < bernoulliB (-Pe) :=
    strictAnti_bernoulliB (by rw [pecletUpwindPos_def]; linarith)
  refine ⟨h1, ?_⟩
  have h1' : Real.exp Pe * (Real.exp (-α * Q) * bernoulliB (pecletUpwindPos Pe Q α)) =
      bernoulliB (-pecletUpwindPos Pe Q α) := by
    rw [← homFluxPwlPos_coeff_ratio Pe Q α,
      div_mul_cancel₀ _ (mul_ne_zero (Real.exp_pos _).ne' (bernoulliB_pos _).ne')]
  have h2' : Real.exp Pe * bernoulliB Pe = bernoulliB (-Pe) := (bernoulliB_neg_eq_exp_mul Pe).symm
  nlinarith [Real.exp_pos Pe]

/-- When $\alpha_j Q_{j+1/2} < 0$, $\mathrm{Pe}_{j+1/2}^+ > \mathrm{Pe}_{j+1/2}$, so the upwind
coefficients are strictly larger than their piecewise-constant counterparts (`line 349`). -/
theorem homFluxPwlPos_std_lt_upwind_of_neg {Pe Q α : ℝ} (hαQ : α * Q < 0) :
    bernoulliB (-Pe) < bernoulliB (-pecletUpwindPos Pe Q α) ∧
      bernoulliB Pe < Real.exp (-α * Q) * bernoulliB (pecletUpwindPos Pe Q α) := by
  have h1 : bernoulliB (-Pe) < bernoulliB (-pecletUpwindPos Pe Q α) :=
    strictAnti_bernoulliB (by rw [pecletUpwindPos_def]; linarith)
  refine ⟨h1, ?_⟩
  have h1' : Real.exp Pe * (Real.exp (-α * Q) * bernoulliB (pecletUpwindPos Pe Q α)) =
      bernoulliB (-pecletUpwindPos Pe Q α) := by
    rw [← homFluxPwlPos_coeff_ratio Pe Q α,
      div_mul_cancel₀ _ (mul_ne_zero (Real.exp_pos _).ne' (bernoulliB_pos _).ne')]
  have h2' : Real.exp Pe * bernoulliB Pe = bernoulliB (-Pe) := (bernoulliB_neg_eq_exp_mul Pe).symm
  nlinarith [Real.exp_pos Pe]

/-- Negative-velocity counterpart of the exact coefficient ratio (`line 349`):
$\frac{e^{-\alpha_j Q_{j+1/2}} B(-\mathrm{Pe}_{j+1/2}^-)}{B(\mathrm{Pe}_{j+1/2}^-)}
= e^{\mathrm{Pe}_{j+1/2}}$. -/
theorem homFluxPwlNeg_coeff_ratio (Pe Q α : ℝ) :
    (Real.exp (-α * Q) * bernoulliB (-pecletUpwindNeg Pe Q α)) /
        bernoulliB (pecletUpwindNeg Pe Q α) =
      Real.exp Pe := by
  rw [bernoulliB_neg_eq_exp_mul, ← mul_assoc, ← Real.exp_add,
    mul_div_cancel_right₀ _ (bernoulliB_pos _).ne', pecletUpwindNeg_def]
  congr 1
  ring

/-- Negative-velocity monotonicity comparison for $\alpha_j Q_{j+1/2} > 0$ (`line 349`):
$\mathrm{Pe}_{j+1/2}^- > \mathrm{Pe}_{j+1/2}$, so both coefficients in `\eqref{eq:HF_IBP_neg_asymp}`
are strictly smaller than their piecewise-constant counterparts. -/
theorem homFluxPwlNeg_upwind_lt_std_of_pos {Pe Q α : ℝ} (hαQ : 0 < α * Q) :
    bernoulliB (pecletUpwindNeg Pe Q α) < bernoulliB Pe ∧
      Real.exp (-α * Q) * bernoulliB (-pecletUpwindNeg Pe Q α) < bernoulliB (-Pe) := by
  have hPe_gt : Pe < pecletUpwindNeg Pe Q α := by
    rw [pecletUpwindNeg_def]
    linarith
  have h1 : bernoulliB (pecletUpwindNeg Pe Q α) < bernoulliB Pe := strictAnti_bernoulliB hPe_gt
  refine ⟨h1, ?_⟩
  have h1' : Real.exp Pe * bernoulliB (pecletUpwindNeg Pe Q α) =
      Real.exp (-α * Q) * bernoulliB (-pecletUpwindNeg Pe Q α) := by
    rw [← homFluxPwlNeg_coeff_ratio Pe Q α, div_mul_cancel₀ _ (bernoulliB_pos _).ne']
  have h2' : Real.exp Pe * bernoulliB Pe = bernoulliB (-Pe) := (bernoulliB_neg_eq_exp_mul Pe).symm
  have hexp_pos : 0 < Real.exp Pe := Real.exp_pos _
  nlinarith

/-- Negative-velocity monotonicity comparison for $\alpha_j Q_{j+1/2} < 0$ (`line 349`):
$\mathrm{Pe}_{j+1/2}^- < \mathrm{Pe}_{j+1/2}$, so both coefficients in `\eqref{eq:HF_IBP_neg_asymp}`
are strictly larger than their piecewise-constant counterparts. -/
theorem homFluxPwlNeg_std_lt_upwind_of_neg {Pe Q α : ℝ} (hαQ : α * Q < 0) :
    bernoulliB Pe < bernoulliB (pecletUpwindNeg Pe Q α) ∧
      bernoulliB (-Pe) < Real.exp (-α * Q) * bernoulliB (-pecletUpwindNeg Pe Q α) := by
  have hPe_lt : pecletUpwindNeg Pe Q α < Pe := by
    rw [pecletUpwindNeg_def]
    linarith
  have h1 : bernoulliB Pe < bernoulliB (pecletUpwindNeg Pe Q α) := strictAnti_bernoulliB hPe_lt
  refine ⟨h1, ?_⟩
  have h1' : Real.exp Pe * bernoulliB (pecletUpwindNeg Pe Q α) =
      Real.exp (-α * Q) * bernoulliB (-pecletUpwindNeg Pe Q α) := by
    rw [← homFluxPwlNeg_coeff_ratio Pe Q α, div_mul_cancel₀ _ (bernoulliB_pos _).ne']
  have h2' : Real.exp Pe * bernoulliB Pe = bernoulliB (-Pe) := (bernoulliB_neg_eq_exp_mul Pe).symm
  have hexp_pos : 0 < Real.exp Pe := Real.exp_pos _
  nlinarith

/-! ### Modified Inhomogeneous Weight $\widetilde{W}(z, q)$ and Inhomogeneous Fluxes -/

/-- Modified inhomogeneous weight function (`line 382`):
$\widetilde{W}(z, q) = \frac{e^{\frac{z}{2} + q} - 1 - \frac{1}{2}z}{z(e^z - 1)}$. -/
noncomputable def weightWTilde (z q : ℝ) : ℝ :=
  if z = 0 then (if q = 0 then 1 / 8 else 0)
  else (Real.exp (z / 2 + q) - 1 - z / 2) / (z * (Real.exp z - 1))

theorem weightWTilde_def (z q : ℝ) :
    weightWTilde z q =
      if z = 0 then (if q = 0 then 1 / 8 else 0)
      else (Real.exp (z / 2 + q) - 1 - z / 2) / (z * (Real.exp z - 1)) :=
  rfl

@[simp]
theorem weightWTilde_zero_right (z : ℝ) :
    weightWTilde z 0 = weightW z := by
  by_cases hz : z = 0
  · subst hz
    simp [weightWTilde_def]
  · simp [weightWTilde_def, hz]

@[simp]
theorem weightWTilde_of_ne_zero {z : ℝ} (hz : z ≠ 0) (q : ℝ) :
    weightWTilde z q = (Real.exp (z / 2 + q) - 1 - z / 2) / (z * (Real.exp z - 1)) := by
  simp [weightWTilde_def, hz]

/-- When $q \neq 0$, the modified inhomogeneous weight $\widetilde{W}(z, q)$ diverges in
magnitude as $z \to 0$ (`line 388`). -/
theorem tendsto_abs_weightWTilde_atTop_of_ne_zero {q : ℝ} (hq : q ≠ 0) :
    Tendsto (fun z : ℝ ↦ |weightWTilde z q|) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) atTop := by
  have heq : (fun z : ℝ ↦ |weightWTilde z q|) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set ℝ)]
      fun z : ℝ ↦ |Real.exp (z / 2 + q) - 1 - z / 2| * (|z * (Real.exp z - 1)|)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    rw [weightWTilde_of_ne_zero hz, abs_div, div_eq_mul_inv]
  rw [tendsto_congr' heq]
  have hnum : Tendsto (fun z : ℝ ↦ |Real.exp (z / 2 + q) - 1 - z / 2|)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds |Real.exp q - 1|) := by
    have hcont : Continuous (fun z : ℝ ↦ |Real.exp (z / 2 + q) - 1 - z / 2|) :=
      ((Real.continuous_exp.comp ((continuous_id.div_const 2).add continuous_const)).sub
        continuous_const |>.sub (continuous_id.div_const 2)).abs
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : 0 < |Real.exp q - 1| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦
    hq (Real.exp_injective (by simpa [Real.exp_zero] using h)))
  have hden0 : Tendsto (fun z : ℝ ↦ |z * (Real.exp z - 1)|)
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun z : ℝ ↦ |z * (Real.exp z - 1)|) :=
        (continuous_id.mul (Real.continuous_exp.sub continuous_const)).abs
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
      exact Set.mem_Ioi.mpr (abs_pos.mpr (mul_ne_zero hz (sub_ne_zero.mpr fun h ↦
        hz (Real.exp_injective (by simpa [Real.exp_zero] using h)))))
  exact hnum.pos_mul_atTop hpos (tendsto_inv_nhdsGT_zero.comp hden0)

/-- Integration-by-parts + trapezoidal-rule discrete inhomogeneous flux centered at $\eta = 0$
as printed in `\eqref{eq:IF_mod_IBPpos}` (`line 359`). -/
noncomputable def inhomFluxIbpPos1D (Δx Pe Q α s_j s_j1 : ℝ) : ℝ :=
  let PePos := pecletUpwindPos Pe Q α;
  let P := (1 / 2) * Pe - (1 / 4) * α * Q;
  let denom := PePos * ((1 + α * Q) * Real.exp (-Pe) - 1);
  let c_j := (1 - (1 / 2) * PePos - (1 + α * (Q / 2)) * Real.exp (-P)) / denom;
  let c_j1 := ((1 + PePos / 2) * (1 + α * Q) * Real.exp (-Pe) -
    (1 - α * (Q / 2)) * Real.exp (-P)) / denom;
  -Δx * (c_j * s_j - c_j1 * s_j1)

/-- Sign-repaired integration-by-parts + trapezoidal-rule discrete inhomogeneous flux centered at
$\eta = 0$, replacing the denominator $(1 + \alpha Q) e^{-\mathrm{Pe}} - 1$ of
`\eqref{eq:IF_mod_IBPpos}` with $1 - (1 + \alpha Q) e^{-\mathrm{Pe}}$ (matching
`\eqref{eq:HF_mod_IBP_pos}` on line 294). -/
noncomputable def inhomFluxIbpPos1DCorrected (Δx Pe Q α s_j s_j1 : ℝ) : ℝ :=
  let PePos := pecletUpwindPos Pe Q α;
  let P := (1 / 2) * Pe - (1 / 4) * α * Q;
  let denom := PePos * (1 - (1 + α * Q) * Real.exp (-Pe));
  let c_j := (1 - (1 / 2) * PePos - (1 + α * (Q / 2)) * Real.exp (-P)) / denom;
  let c_j1 := ((1 + PePos / 2) * (1 + α * Q) * Real.exp (-Pe) -
    (1 - α * (Q / 2)) * Real.exp (-P)) / denom;
  -Δx * (c_j * s_j - c_j1 * s_j1)

theorem inhomFluxIbpPos1DCorrected_def (Δx Pe Q α s_j s_j1 : ℝ) :
    inhomFluxIbpPos1DCorrected Δx Pe Q α s_j s_j1 =
      let PePos := pecletUpwindPos Pe Q α;
      let P := (1 / 2) * Pe - (1 / 4) * α * Q;
      let denom := PePos * (1 - (1 + α * Q) * Real.exp (-Pe));
      let c_j := (1 - (1 / 2) * PePos - (1 + α * (Q / 2)) * Real.exp (-P)) / denom;
      let c_j1 := ((1 + PePos / 2) * (1 + α * Q) * Real.exp (-Pe) -
        (1 - α * (Q / 2)) * Real.exp (-P)) / denom;
      -Δx * (c_j * s_j - c_j1 * s_j1) :=
  rfl

/-- Integration-by-parts + trapezoidal-rule discrete inhomogeneous flux centered at $\eta = 1$
(`\eqref{eq:IF_mod_IBPneg}`). -/
noncomputable def inhomFluxIbpNeg1D (Δx Pe Q α s_j s_j1 : ℝ) : ℝ :=
  let PeNeg := pecletUpwindNeg Pe Q α;
  let P := (1 / 2) * Pe - (1 / 4) * α * Q;
  let denom := PeNeg * ((1 + α * Q) * Real.exp Pe - 1);
  let c_j := ((1 - (1 / 2) * PeNeg) * (1 + α * Q) * Real.exp Pe -
    (1 - α * (Q / 2)) * Real.exp P) / denom;
  let c_j1 := ((1 + α * (Q / 2)) * Real.exp P - (1 + PeNeg / 2)) / denom;
  -Δx * (c_j * s_j + c_j1 * s_j1)

theorem inhomFluxIbpNeg1D_def (Δx Pe Q α s_j s_j1 : ℝ) :
    inhomFluxIbpNeg1D Δx Pe Q α s_j s_j1 =
      let PeNeg := pecletUpwindNeg Pe Q α;
      let P := (1 / 2) * Pe - (1 / 4) * α * Q;
      let denom := PeNeg * ((1 + α * Q) * Real.exp Pe - 1);
      let c_j := ((1 - (1 / 2) * PeNeg) * (1 + α * Q) * Real.exp Pe -
        (1 - α * (Q / 2)) * Real.exp P) / denom;
      let c_j1 := ((1 + α * (Q / 2)) * Real.exp P - (1 + PeNeg / 2)) / denom;
      -Δx * (c_j * s_j + c_j1 * s_j1) :=
  rfl

/-- Asymptotic upwind-adjusted inhomogeneous flux for $V_{j+1/2} > 0$
(`\eqref{eq:IF_IBP_pos_asymp}`). -/
noncomputable def inhomFluxPwlPos1D (Δx Pe Q α s_j s_j1 : ℝ) : ℝ :=
  -Δx * (weightWTilde (pecletUpwindPos Pe Q α) (-(3 / 4) * α * Q) * s_j1 -
    weightWTilde (-pecletUpwindPos Pe Q α) ((1 / 4) * α * Q) * s_j)

theorem inhomFluxPwlPos1D_def (Δx Pe Q α s_j s_j1 : ℝ) :
    inhomFluxPwlPos1D Δx Pe Q α s_j s_j1 =
      -Δx * (weightWTilde (pecletUpwindPos Pe Q α) (-(3 / 4) * α * Q) * s_j1 -
        weightWTilde (-pecletUpwindPos Pe Q α) ((1 / 4) * α * Q) * s_j) :=
  rfl

/-- Asymptotic upwind-adjusted inhomogeneous flux for $V_{j+1/2} < 0$
(`\eqref{eq:IF_IBP_neg_asymp}`). -/
noncomputable def inhomFluxPwlNeg1D (Δx Pe Q α s_j s_j1 : ℝ) : ℝ :=
  -Δx * (weightWTilde (pecletUpwindNeg Pe Q α) (-(1 / 4) * α * Q) * s_j1 -
    weightWTilde (-pecletUpwindNeg Pe Q α) (-(5 / 4) * α * Q) * s_j)

theorem inhomFluxPwlNeg1D_def (Δx Pe Q α s_j s_j1 : ℝ) :
    inhomFluxPwlNeg1D Δx Pe Q α s_j s_j1 =
      -Δx * (weightWTilde (pecletUpwindNeg Pe Q α) (-(1 / 4) * α * Q) * s_j1 -
        weightWTilde (-pecletUpwindNeg Pe Q α) (-(5 / 4) * α * Q) * s_j) :=
  rfl

/-- Counterexample showing that the literal sign of `\eqref{eq:IF_mod_IBPpos}` (`line 359`) is
negated relative to `\eqref{eq:IF_std}` (`line 184`) when $V_{x, j+1/2} = 0$ ($Q = 0$):
for $\Delta x = 1, \mathrm{Pe} = 1, Q = 0, \alpha = 1, s_j = 1, s_{j+1} = 0$,
`inhomFluxIbpPos1D` equals `-inhomFluxStd1D` and differs from `inhomFluxStd1D` since
$W(-1) > 0$. -/
theorem inhomFluxIbpPos1D_sign_counterexample :
    inhomFluxIbpPos1D 1 1 0 1 1 0 = -inhomFluxStd1D 1 1 1 0 ∧
      inhomFluxIbpPos1D 1 1 0 1 1 0 ≠ inhomFluxStd1D 1 1 1 0 := by
  have h1 : inhomFluxIbpPos1D 1 1 0 1 1 0 = -weightW (-1) := by
    rw [inhomFluxIbpPos1D, pecletUpwindPos_def, weightW_of_ne_zero (by norm_num)]
    have hden1 : Real.exp (-1) - 1 ≠ 0 := by
      intro h
      have hlt : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.exp_zero] at hlt
      linarith
    simp only [mul_zero, sub_zero, add_zero, zero_div, mul_one, one_mul, neg_one_mul]
    congr 1
    rw [div_eq_div_iff hden1 (neg_ne_zero.mpr hden1)]
    have h12 : -(1 / 2 : ℝ) = -1 / 2 := by ring
    rw [h12]
    ring
  have h2 : inhomFluxStd1D 1 1 1 0 = weightW (-1) := by
    rw [inhomFluxStd1D_def]
    ring
  rw [h1, h2]
  have hpos : 0 < weightW (-1) := weightW_pos (-1)
  exact ⟨rfl, by linarith⟩

/-- Reduction of the sign-repaired flux `inhomFluxIbpPos1DCorrected` to `\eqref{eq:IF_std}` when
$\alpha_j Q_{j+1/2} = 0$ (`line 369`). -/
theorem inhomFluxIbpPos1DCorrected_of_mul_eq_zero {Δx Pe Q α s_j s_j1 : ℝ}
    (hPe : Pe ≠ 0) (h : α * Q = 0) :
    inhomFluxIbpPos1DCorrected Δx Pe Q α s_j s_j1 = inhomFluxStd1D Δx Pe s_j s_j1 := by
  rw [inhomFluxIbpPos1DCorrected, inhomFluxStd1D_def, pecletUpwindPos_def,
    weightW_of_ne_zero hPe, weightW_of_ne_zero (neg_ne_zero.mpr hPe)]
  have hQ2 : α * (Q / 2) = 0 := by linear_combination (1 / 2 : ℝ) * h
  have hQ4 : (1 / 4) * α * Q = 0 := by linear_combination (1 / 4 : ℝ) * h
  simp only [h, hQ2, hQ4, sub_zero, add_zero, one_mul, mul_one]
  have hden1 : 1 - Real.exp (-Pe) ≠ 0 := fun h0 ↦
    neg_ne_zero.mpr hPe (Real.exp_injective (by linarith [Real.exp_zero]))
  have hden2 : Real.exp Pe - 1 ≠ 0 := fun h0 ↦
    hPe (Real.exp_injective (by linarith [Real.exp_zero]))
  have hc_j : (1 - 1 / 2 * Pe - Real.exp (-(1 / 2 * Pe))) / (Pe * (1 - Real.exp (-Pe))) =
      -((Real.exp (-Pe / 2) - 1 - -Pe / 2) / (-Pe * (Real.exp (-Pe) - 1))) := by
    have h12 : -(1 / 2 * Pe) = -Pe / 2 := by ring
    rw [h12, ← neg_div]
    congr 1 <;> ring
  have hc_j1 : ((1 + Pe / 2) * Real.exp (-Pe) - Real.exp (-(1 / 2 * Pe))) /
      (Pe * (1 - Real.exp (-Pe))) =
      -((Real.exp (Pe / 2) - 1 - Pe / 2) / (Pe * (Real.exp Pe - 1))) := by
    rw [← neg_div, div_eq_div_iff (mul_ne_zero hPe hden1) (mul_ne_zero hPe hden2)]
    have h12 : -(1 / 2 * Pe) = -(Pe / 2) := by ring
    have hexp_full : Real.exp Pe * Real.exp (-Pe) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_h1 : Real.exp (-(Pe / 2)) * Real.exp Pe = Real.exp (Pe / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_h2 : Real.exp (Pe / 2) * Real.exp (-Pe) = Real.exp (-(Pe / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h12]
    linear_combination (Pe * (1 + Pe / 2)) * hexp_full - Pe * hexp_h1 - Pe * hexp_h2
  rw [hc_j, hc_j1]
  ring

/-- Reduction of the negative-velocity integration-by-parts inhomogeneous flux
`\eqref{eq:IF_mod_IBPneg}` to `\eqref{eq:IF_std}` when $\alpha_j Q_{j+1/2} = 0$ (`line 369`). -/
theorem inhomFluxIbpNeg1D_of_mul_eq_zero {Δx Pe Q α s_j s_j1 : ℝ}
    (hPe : Pe ≠ 0) (h : α * Q = 0) :
    inhomFluxIbpNeg1D Δx Pe Q α s_j s_j1 = inhomFluxStd1D Δx Pe s_j s_j1 := by
  rw [inhomFluxIbpNeg1D, inhomFluxStd1D_def, pecletUpwindNeg_def,
    weightW_of_ne_zero hPe, weightW_of_ne_zero (neg_ne_zero.mpr hPe)]
  have hQ2 : α * (Q / 2) = 0 := by linear_combination (1 / 2 : ℝ) * h
  have hQ4 : (1 / 4) * α * Q = 0 := by linear_combination (1 / 4 : ℝ) * h
  simp only [h, hQ2, hQ4, sub_zero, add_zero, one_mul, mul_one]
  have hden1 : Real.exp Pe - 1 ≠ 0 := fun h0 ↦
    hPe (Real.exp_injective (by linarith [Real.exp_zero]))
  have hden2 : Real.exp (-Pe) - 1 ≠ 0 := fun h0 ↦
    neg_ne_zero.mpr hPe (Real.exp_injective (by linarith [Real.exp_zero]))
  have hc_j1 : (Real.exp (1 / 2 * Pe) - (1 + Pe / 2)) / (Pe * (Real.exp Pe - 1)) =
      (Real.exp (Pe / 2) - 1 - Pe / 2) / (Pe * (Real.exp Pe - 1)) := by
    have h12 : (1 / 2 : ℝ) * Pe = Pe / 2 := by ring
    rw [h12]
    ring
  have hc_j : ((1 - 1 / 2 * Pe) * Real.exp Pe - Real.exp (1 / 2 * Pe)) /
      (Pe * (Real.exp Pe - 1)) =
      -((Real.exp (-Pe / 2) - 1 - -Pe / 2) / (-Pe * (Real.exp (-Pe) - 1))) := by
    rw [← neg_div,
      div_eq_div_iff (mul_ne_zero hPe hden1) (mul_ne_zero (neg_ne_zero.mpr hPe) hden2)]
    have h12 : (1 / 2 : ℝ) * Pe = Pe / 2 := by ring
    have hexp_full : Real.exp Pe * Real.exp (-Pe) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_h1 : Real.exp (Pe / 2) * Real.exp (-Pe) = Real.exp (-Pe / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_h2 : Real.exp (-Pe / 2) * Real.exp Pe = Real.exp (Pe / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h12]
    linear_combination
      -(Pe * (1 - 1 / 2 * Pe)) * hexp_full + Pe * hexp_h1 + Pe * hexp_h2
  rw [hc_j, hc_j1]
  ring

/-- Reduction to piecewise-constant inhomogeneous flux when $\alpha_j Q_{j+1/2} = 0$. -/
@[simp]
theorem inhomFluxPwlPos1D_of_mul_eq_zero {Δx Pe Q α s_j s_j1 : ℝ} (h : α * Q = 0) :
    inhomFluxPwlPos1D Δx Pe Q α s_j s_j1 = inhomFluxStd1D Δx Pe s_j s_j1 := by
  have h1 : -(3 / 4) * α * Q = 0 := by linear_combination -(3 / 4 : ℝ) * h
  have h2 : (1 / 4) * α * Q = 0 := by linear_combination (1 / 4 : ℝ) * h
  rw [inhomFluxPwlPos1D_def, inhomFluxStd1D_def, pecletUpwindPos_def, h, sub_zero, h1, h2,
    weightWTilde_zero_right, weightWTilde_zero_right]

/-- Reduction to piecewise-constant inhomogeneous flux when $\alpha_j Q_{j+1/2} = 0$. -/
@[simp]
theorem inhomFluxPwlNeg1D_of_mul_eq_zero {Δx Pe Q α s_j s_j1 : ℝ} (h : α * Q = 0) :
    inhomFluxPwlNeg1D Δx Pe Q α s_j s_j1 = inhomFluxStd1D Δx Pe s_j s_j1 := by
  have h1 : -(1 / 4) * α * Q = 0 := by linear_combination -(1 / 4 : ℝ) * h
  have h2 : -(5 / 4) * α * Q = 0 := by linear_combination -(5 / 4 : ℝ) * h
  rw [inhomFluxPwlNeg1D_def, inhomFluxStd1D_def, pecletUpwindNeg_def, h, add_zero, h1, h2,
    weightWTilde_zero_right, weightWTilde_zero_right]

end Papers.arxiv_2204_03425
