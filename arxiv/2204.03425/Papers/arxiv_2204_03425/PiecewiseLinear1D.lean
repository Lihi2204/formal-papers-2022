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

public import Papers.arxiv_2204_03425.PiecewiseConstant1D

/-!
# Piecewise-Linear Velocity Approximation and Upwind-Adjusted Péclet Numbers

This module formalizes the first half of Section 3.3 of Cheng and ten Thije Boonkkamp
(`arXiv:2204.03425`), introducing:
- the piecewise-linear velocity approximation $V(\eta)$ (`\eqref{eq:V_pcwise_lin}`),
- the velocity-gradient correction parameter $Q_{j+1/2}$ (`\eqref{eq:Q}`),
- the quadratic local Péclet polynomial $\Lambda(\eta)$ (`line 221`),
- the upwind-adjusted Péclet numbers $\mathrm{Pe}_{j+1/2}^{\pm}$
  (`\eqref{eq:Peclet_pos}`–`\eqref{eq:Peclet_neg}`),
- the slope-limiter and mesh-size sign-preservation conditions
  (`\eqref{eq:parameter_restriction}`–`\eqref{eq:alpha_val}`), together with a counterexample to
  the literal single-sided biconditional and its sharp repaired equivalence, and
- the three integration-by-parts identities centered at $\eta = 1/2$, $\eta = 0$, and $\eta = 1$.

## Main declarations
- `velocityPwl`, `velGradParam`, `pecletQuad`, `localPeclet_velocityPwl`
- `pecletUpwindPos`, `pecletUpwindNeg`, `slopeLimiterDefault`, `slopeLimiterDefault_weak_sign`
- `pecletUpwind_strict_sign_of_lt`, `pecletUpwind_weak_sign_of_le`,
  `pecletUpwind_both_strict_sign_iff`, `pecletUpwind_both_weak_sign_iff`,
  `pecletUpwind_literal_iff_counterexample`, `pecletUpwind_literal_iff_disproof`,
  `pecletUpwind_literal_weak_iff_disproof`, `mesh_size_restriction_iff`
- `pecletQuad_centered_zero`, `pecletQuad_centered_one`, `exactHomFlux1D_pecletQuad_eq_centered`
- `ibp_centered_half`, `ibp_centered_zero`, `ibp_centered_one`

## Source correspondence
- `CF_vel_final.tex` Section 3.3 (`sec:pwl`): Eqs. `(12)`–`(19)`, Definition 3.1 (`(14a)`–`(14b)`),
  Lemma 3.2 (`(15)`–`(16)`), and lines 260–278

## Formalization notes
- `CF_vel_final.tex` lines 234–238 (Lemma 3.2, Eq. `(15)`): see
  `pecletUpwind_literal_iff_counterexample`, `pecletUpwind_literal_iff_disproof`,
  `pecletUpwind_literal_weak_iff_disproof`, `pecletUpwind_both_strict_sign_iff`, and
  `pecletUpwind_both_weak_sign_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2204_03425

open MeasureTheory intervalIntegral

/-! ### Piecewise-Linear Velocity and Quadratic Local Péclet Polynomial -/

/-- Piecewise-linear velocity approximation on $(0, 1)$ (`\eqref{eq:V_pcwise_lin}`):
$V(\eta) = V_{j+1/2} + \alpha_j V_{x,j+1/2} \Delta x (\eta - 1/2)$. -/
noncomputable def velocityPwl (V_half Vx_half Δx α η : ℝ) : ℝ :=
  V_half + α * Vx_half * Δx * (η - 1 / 2)

theorem velocityPwl_def (V_half Vx_half Δx α η : ℝ) :
    velocityPwl V_half Vx_half Δx α η = V_half + α * Vx_half * Δx * (η - 1 / 2) :=
  rfl

/-- Velocity-gradient correction parameter
$Q_{j+1/2} = \frac{\mu}{D} V_{x,j+1/2} \frac{\Delta x^2}{2}$ (`\eqref{eq:Q}`). -/
noncomputable def velGradParam (μ D Δx Vx_half : ℝ) : ℝ :=
  (μ / D) * Vx_half * (Δx ^ 2 / 2)

theorem velGradParam_def (μ D Δx Vx_half : ℝ) :
    velGradParam μ D Δx Vx_half = (μ / D) * Vx_half * (Δx ^ 2 / 2) :=
  rfl

/-- Quadratic local Péclet polynomial centered at $\eta = 1/2$ (`line 221`):
$\Lambda(\eta) = \mathrm{Pe}_{j+1/2}(\eta - 1/2) + \alpha_j Q_{j+1/2}(\eta - 1/2)^2$. -/
noncomputable def pecletQuad (Pe Q α η : ℝ) : ℝ :=
  Pe * (η - 1 / 2) + α * Q * (η - 1 / 2) ^ 2

theorem pecletQuad_def (Pe Q α η : ℝ) :
    pecletQuad Pe Q α η = Pe * (η - 1 / 2) + α * Q * (η - 1 / 2) ^ 2 :=
  rfl

/-- Exact evaluation of the local Péclet integral for the piecewise-linear velocity
`\eqref{eq:V_pcwise_lin}`: $\Lambda(\eta) = \mathrm{Pe}(\eta - 1/2) + \alpha Q(\eta - 1/2)^2$. -/
theorem localPeclet_velocityPwl (μ D Δx V_half Vx_half α η : ℝ) :
    localPeclet μ D Δx (velocityPwl V_half Vx_half Δx α) η =
      pecletQuad (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α η := by
  rw [localPeclet_def, pecletQuad_def, pecletStd_def, velGradParam_def]
  have hderiv : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) η,
      HasDerivAt
        (fun s ↦ (μ / D) *
          (V_half * (s - 1 / 2) + α * Vx_half * Δx * ((s - 1 / 2) * (s - 1 / 2)) / 2))
        ((μ / D) * velocityPwl V_half Vx_half Δx α t) t := by
    intro t _
    have hsub : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t := by
      simpa [id_def] using (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) * (s - 1 / 2)) (2 * (t - 1 / 2)) t := by
      refine (hsub.mul hsub).congr_deriv ?_
      ring
    have hlin : HasDerivAt (fun s : ℝ ↦ V_half * (s - 1 / 2)) V_half t := by
      simpa using hsub.const_mul V_half
    have hquad : HasDerivAt
        (fun s : ℝ ↦ α * Vx_half * Δx * ((s - 1 / 2) * (s - 1 / 2)) / 2)
        (α * Vx_half * Δx * (t - 1 / 2)) t := by
      refine ((hsq.const_mul (α * Vx_half * Δx)).div_const 2).congr_deriv ?_
      ring
    refine ((hlin.add hquad).const_mul (μ / D)).congr_deriv ?_
    rw [velocityPwl_def]
  have hint : IntervalIntegrable (fun ζ ↦ (μ / D) * velocityPwl V_half Vx_half Δx α ζ)
      volume (1 / 2) η := by
    have hcont : Continuous (fun ζ ↦ (μ / D) * velocityPwl V_half Vx_half Δx α ζ) :=
      continuous_const.mul (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const)))
    exact hcont.intervalIntegrable (1 / 2) η
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-! ### Upwind-Adjusted Péclet Numbers and Slope Limiter Conditions -/

/-- Upwind-adjusted Péclet number for positive velocity (`\eqref{eq:Peclet_pos}`):
$\mathrm{Pe}_{j+1/2}^+ = \mathrm{Pe}_{j+1/2} - \alpha_j Q_{j+1/2}$. -/
noncomputable def pecletUpwindPos (Pe Q α : ℝ) : ℝ :=
  Pe - α * Q

theorem pecletUpwindPos_def (Pe Q α : ℝ) :
    pecletUpwindPos Pe Q α = Pe - α * Q :=
  rfl

/-- Upwind-adjusted Péclet number for negative velocity (`\eqref{eq:Peclet_neg}`):
$\mathrm{Pe}_{j+1/2}^- = \mathrm{Pe}_{j+1/2} + \alpha_j Q_{j+1/2}$. -/
noncomputable def pecletUpwindNeg (Pe Q α : ℝ) : ℝ :=
  Pe + α * Q

theorem pecletUpwindNeg_def (Pe Q α : ℝ) :
    pecletUpwindNeg Pe Q α = Pe + α * Q :=
  rfl

/-- $\mathrm{Pe}_{j+1/2}^+ = \frac{\mu}{D} V(0) \Delta x$ (`\eqref{eq:Peclet_pos}`). -/
theorem pecletUpwindPos_eq_velocityPwl_zero (μ D Δx V_half Vx_half α : ℝ) :
    pecletUpwindPos (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α =
      (μ / D) * velocityPwl V_half Vx_half Δx α 0 * Δx := by
  rw [pecletUpwindPos_def, pecletStd_def, velGradParam_def, velocityPwl_def]
  ring

/-- $\mathrm{Pe}_{j+1/2}^- = \frac{\mu}{D} V(1) \Delta x$ (`\eqref{eq:Peclet_neg}`). -/
theorem pecletUpwindNeg_eq_velocityPwl_one (μ D Δx V_half Vx_half α : ℝ) :
    pecletUpwindNeg (pecletStd μ D Δx V_half) (velGradParam μ D Δx Vx_half) α =
      (μ / D) * velocityPwl V_half Vx_half Δx α 1 * Δx := by
  rw [pecletUpwindNeg_def, pecletStd_def, velGradParam_def, velocityPwl_def]
  ring

/-- Sufficient strict sign preservation (`\eqref{eq:parameter_restriction}`):
if $0 \le \alpha$, $Q \ne 0$, and $\alpha < |\mathrm{Pe} / Q|$, then
$\mathrm{Pe} > 0 \implies \mathrm{Pe}^+ > 0$ and $\mathrm{Pe} < 0 \implies \mathrm{Pe}^- < 0$. -/
theorem pecletUpwind_strict_sign_of_lt {Pe Q α : ℝ} (hα0 : 0 ≤ α) (hQ : Q ≠ 0)
    (hα : α < |Pe / Q|) :
    (0 < Pe → 0 < pecletUpwindPos Pe Q α) ∧ (Pe < 0 → pecletUpwindNeg Pe Q α < 0) := by
  have hQabs : 0 < |Q| := abs_pos.mpr hQ
  have hbound : α * |Q| < |Pe| := by
    rw [abs_div, lt_div_iff₀ hQabs] at hα
    exact hα
  have hmul_abs : |α * Q| < |Pe| := by
    rw [abs_mul, abs_of_nonneg hα0]
    exact hbound
  have hpair := abs_lt.mp hmul_abs
  constructor
  · intro hPe
    rw [abs_of_pos hPe] at hpair
    rw [pecletUpwindPos_def]
    linarith
  · intro hPe
    rw [abs_of_neg hPe] at hpair
    rw [pecletUpwindNeg_def]
    linarith

/-- Sufficient weak sign preservation (`\eqref{eq:parameter_restriction}`):
if $0 \le \alpha$, $Q \ne 0$, and $\alpha \le |\mathrm{Pe} / Q|$, then
$\mathrm{Pe} \ge 0 \implies \mathrm{Pe}^+ \ge 0$ and
$\mathrm{Pe} \le 0 \implies \mathrm{Pe}^- \le 0$. -/
theorem pecletUpwind_weak_sign_of_le {Pe Q α : ℝ} (hα0 : 0 ≤ α) (hQ : Q ≠ 0)
    (hα : α ≤ |Pe / Q|) :
    (0 ≤ Pe → 0 ≤ pecletUpwindPos Pe Q α) ∧ (Pe ≤ 0 → pecletUpwindNeg Pe Q α ≤ 0) := by
  have hQabs : 0 < |Q| := abs_pos.mpr hQ
  have hbound : α * |Q| ≤ |Pe| := by
    rw [abs_div, le_div_iff₀ hQabs] at hα
    exact hα
  have hmul_abs : |α * Q| ≤ |Pe| := by
    rw [abs_mul, abs_of_nonneg hα0]
    exact hbound
  have hpair := abs_le.mp hmul_abs
  constructor
  · intro hPe
    rw [abs_of_nonneg hPe] at hpair
    rw [pecletUpwindPos_def]
    linarith
  · intro hPe
    rw [abs_of_nonpos hPe] at hpair
    rw [pecletUpwindNeg_def]
    linarith

/-- Sharp repaired biconditional for `\eqref{eq:parameter_restriction}`:
for $\alpha \ge 0$ and $Q \ne 0$, both $\mathrm{Pe}^+$ and $\mathrm{Pe}^-$ share the strict
sign of $\mathrm{Pe} \ne 0$ if and only if $\alpha < |\mathrm{Pe} / Q|$. -/
theorem pecletUpwind_both_strict_sign_iff {Pe Q α : ℝ} (hα0 : 0 ≤ α) (hQ : Q ≠ 0) (hPe : Pe ≠ 0) :
    ((0 < Pe → 0 < pecletUpwindPos Pe Q α ∧ 0 < pecletUpwindNeg Pe Q α) ∧
      (Pe < 0 → pecletUpwindPos Pe Q α < 0 ∧ pecletUpwindNeg Pe Q α < 0)) ↔
      α < |Pe / Q| := by
  have hQabs : 0 < |Q| := abs_pos.mpr hQ
  have hmul_lt : |α * Q| < |Pe| ↔ α * |Q| < |Pe| := by
    rw [abs_mul, abs_of_nonneg hα0]
  rw [abs_div, lt_div_iff₀ hQabs, ← hmul_lt, abs_lt]
  constructor
  · intro h
    rcases lt_or_gt_of_ne hPe with hneg | hpos
    · obtain ⟨h1, h2⟩ := h.2 hneg
      rw [pecletUpwindPos_def] at h1
      rw [pecletUpwindNeg_def] at h2
      rw [abs_of_neg hneg]
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := h.1 hpos
      rw [pecletUpwindPos_def] at h1
      rw [pecletUpwindNeg_def] at h2
      rw [abs_of_pos hpos]
      constructor <;> linarith
  · intro hpair
    constructor
    · intro hpos
      rw [abs_of_pos hpos] at hpair
      rw [pecletUpwindPos_def, pecletUpwindNeg_def]
      constructor <;> linarith
    · intro hneg
      rw [abs_of_neg hneg] at hpair
      rw [pecletUpwindPos_def, pecletUpwindNeg_def]
      constructor <;> linarith

/-- Weak-inequality biconditional for simultaneous sign preservation of $\mathrm{Pe}^+$ and
$\mathrm{Pe}^-$: for $\alpha \ge 0$, $Q \ne 0$, and arbitrary $\mathrm{Pe} \in \mathbb{R}$, both
upwind-adjusted Péclet numbers share the weak sign of $\mathrm{Pe}$ if and only if
$\alpha \le |\mathrm{Pe} / Q|$. -/
theorem pecletUpwind_both_weak_sign_iff {Pe Q α : ℝ} (hα0 : 0 ≤ α) (hQ : Q ≠ 0) :
    ((0 ≤ Pe → 0 ≤ pecletUpwindPos Pe Q α ∧ 0 ≤ pecletUpwindNeg Pe Q α) ∧
      (Pe ≤ 0 → pecletUpwindPos Pe Q α ≤ 0 ∧ pecletUpwindNeg Pe Q α ≤ 0)) ↔
      α ≤ |Pe / Q| := by
  have hQabs : 0 < |Q| := abs_pos.mpr hQ
  have hmul_le : |α * Q| ≤ |Pe| ↔ α * |Q| ≤ |Pe| := by
    rw [abs_mul, abs_of_nonneg hα0]
  rw [abs_div, le_div_iff₀ hQabs, ← hmul_le, abs_le]
  constructor
  · intro h
    rcases le_total 0 Pe with hnonneg | hnonpos
    · obtain ⟨h1, h2⟩ := h.1 hnonneg
      rw [pecletUpwindPos_def] at h1
      rw [pecletUpwindNeg_def] at h2
      rw [abs_of_nonneg hnonneg]
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := h.2 hnonpos
      rw [pecletUpwindPos_def] at h1
      rw [pecletUpwindNeg_def] at h2
      rw [abs_of_nonpos hnonpos]
      constructor <;> linarith
  · intro hpair
    constructor
    · intro hnonneg
      rw [abs_of_nonneg hnonneg] at hpair
      rw [pecletUpwindPos_def, pecletUpwindNeg_def]
      constructor <;> linarith
    · intro hnonpos
      rw [abs_of_nonpos hnonpos] at hpair
      rw [pecletUpwindPos_def, pecletUpwindNeg_def]
      constructor <;> linarith

/-- Counterexample showing that the literal single-sided biconditional on lines 234–238 of
`CF_vel_final.tex` fails when $\mathrm{Pe}_{j+1/2}$ and $Q_{j+1/2}$ have opposite signs:
for $\mu = 1, D = 1, \Delta x = 1, V_{j+1/2} = 1 > 0, V_{x,j+1/2} = -4, \alpha_j = 1$,
$\mathrm{Pe}_{j+1/2} = 1 > 0$ and $\mathrm{Pe}_{j+1/2}^+ = 3 > 0$, yet
$\alpha_j = 1 > 1/2 = |\mathrm{Pe}_{j+1/2} / Q_{j+1/2}|$. -/
theorem pecletUpwind_literal_iff_counterexample :
    let Pe := pecletStd 1 1 1 1
    let Q := velGradParam 1 1 1 (-4)
    let α : ℝ := 1
    α ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < Pe ∧ Q ≠ 0 ∧ 0 < pecletUpwindPos Pe Q α ∧ ¬(α ≤ |Pe / Q|) := by
  dsimp only
  rw [pecletStd_def, velGradParam_def, pecletUpwindPos_def]
  norm_num

/-- Universal disproof of the literal single-sided strict-inequality biconditional
($0 < \mathrm{Pe}^+ \iff \alpha \le |\mathrm{Pe} / Q|$). -/
theorem pecletUpwind_literal_iff_disproof :
    ¬ ∀ (Pe Q α : ℝ), α ∈ Set.Icc 0 1 → 0 < Pe → Q ≠ 0 →
      (0 < pecletUpwindPos Pe Q α ↔ α ≤ |Pe / Q|) := by
  intro h
  obtain ⟨hα, hPe, hQ, hpos, hnot⟩ := pecletUpwind_literal_iff_counterexample
  exact hnot ((h _ _ _ hα hPe hQ).mp hpos)

/-- Universal disproof of the literal single-sided weak-inequality biconditional
($0 \le \mathrm{Pe}^+ \iff \alpha \le |\mathrm{Pe} / Q|$). -/
theorem pecletUpwind_literal_weak_iff_disproof :
    ¬ ∀ (Pe Q α : ℝ), α ∈ Set.Icc 0 1 → 0 ≤ Pe → Q ≠ 0 →
      (0 ≤ pecletUpwindPos Pe Q α ↔ α ≤ |Pe / Q|) := by
  intro h
  obtain ⟨hα, hPe, hQ, hpos, hnot⟩ := pecletUpwind_literal_iff_counterexample
  exact hnot ((h _ _ _ hα hPe.le hQ).mp hpos.le)

/-- Mesh-size restriction (`\eqref{eq:mesh_size}`): when $\alpha_j = 1$ (with $\mu \ne 0$,
$D > 0$, $\Delta x > 0$, $V_{x,j+1/2} \ne 0$), $1 \le |\mathrm{Pe}_{j+1/2} / Q_{j+1/2}|$ is
equivalent to $\Delta x \le 2 |V_{j+1/2} / V_{x,j+1/2}|$. -/
theorem mesh_size_restriction_iff {μ D Δx V_half Vx_half : ℝ}
    (hμ : μ ≠ 0) (hD : 0 < D) (hΔx : 0 < Δx) (hVx : Vx_half ≠ 0) :
    1 ≤ |pecletStd μ D Δx V_half / velGradParam μ D Δx Vx_half| ↔
      Δx ≤ 2 * |V_half / Vx_half| := by
  rw [pecletStd_def, velGradParam_def]
  have hμD : μ / D ≠ 0 := div_ne_zero hμ hD.ne'
  have hratio : ((μ / D) * V_half * Δx) / ((μ / D) * Vx_half * (Δx ^ 2 / 2)) =
      (2 * (V_half / Vx_half)) / Δx := by
    field_simp
  rw [hratio, abs_div, abs_of_pos hΔx, one_le_div hΔx, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Default slope limiter $\alpha_j = \min(1, |\mathrm{Pe}_{j+1/2} / Q_{j+1/2}|)$
(`\eqref{eq:alpha_val}`). -/
noncomputable def slopeLimiterDefault (Pe Q : ℝ) : ℝ :=
  min 1 |Pe / Q|

theorem slopeLimiterDefault_mem_Icc (Pe Q : ℝ) :
    slopeLimiterDefault Pe Q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [slopeLimiterDefault, Set.mem_Icc]
  exact ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩

theorem slopeLimiterDefault_le (Pe Q : ℝ) :
    slopeLimiterDefault Pe Q ≤ |Pe / Q| :=
  min_le_right _ _

/-- The default slope limiter preserves the weak sign of $\mathrm{Pe}$ in the upwind-adjusted
Péclet numbers whenever $Q \ne 0$. -/
theorem slopeLimiterDefault_weak_sign {Pe Q : ℝ} (hQ : Q ≠ 0) :
    (0 ≤ Pe → 0 ≤ pecletUpwindPos Pe Q (slopeLimiterDefault Pe Q)) ∧
      (Pe ≤ 0 → pecletUpwindNeg Pe Q (slopeLimiterDefault Pe Q) ≤ 0) :=
  pecletUpwind_weak_sign_of_le (slopeLimiterDefault_mem_Icc Pe Q).1 hQ
    (slopeLimiterDefault_le Pe Q)

/-! ### Polynomial Re-Centering and Integration-by-Parts Identities -/

/-- Re-centering of $\Lambda(\eta)$ at $\eta = 0$ (`line 260`). -/
theorem pecletQuad_centered_zero (Pe Q α η : ℝ) :
    pecletQuad Pe Q α η =
      -(1 / 2) * pecletUpwindPos Pe Q α - (1 / 4) * α * Q +
        pecletUpwindPos Pe Q α * η + α * Q * η ^ 2 := by
  rw [pecletQuad_def, pecletUpwindPos_def]
  ring

/-- Re-centering of $\Lambda(\eta)$ at $\eta = 1$ (`line 261`). -/
theorem pecletQuad_centered_one (Pe Q α η : ℝ) :
    pecletQuad Pe Q α η =
      (1 / 2) * pecletUpwindNeg Pe Q α - (1 / 4) * α * Q +
        pecletUpwindNeg Pe Q α * (η - 1) + α * Q * (η - 1) ^ 2 := by
  rw [pecletQuad_def, pecletUpwindNeg_def]
  ring

/-- Endpoint difference $\Lambda(1) - \Lambda(0) = \mathrm{Pe}_{j+1/2}$, yielding the re-normalized
homogeneous flux representation `\eqref{eq:HF_modP}`. -/
theorem exactHomFlux1D_pecletQuad_eq_centered (D Δx Pe Q α c_j c_j1 : ℝ) :
    exactHomFlux1D D Δx (pecletQuad Pe Q α) c_j c_j1 =
      -(D / Δx) * ((c_j1 * Real.exp (-Pe) - c_j) /
        ∫ η in (0 : ℝ)..1, Real.exp (pecletQuad Pe Q α 0 - pecletQuad Pe Q α η)) := by
  rw [exactHomFlux1D_def]
  have hΛ0 : pecletQuad Pe Q α 0 = -(1 / 2) * Pe + (1 / 4) * α * Q := by
    rw [pecletQuad_def]
    ring
  have hΛ1 : pecletQuad Pe Q α 1 = (1 / 2) * Pe + (1 / 4) * α * Q := by
    rw [pecletQuad_def]
    ring
  have hexp1 : Real.exp (-pecletQuad Pe Q α 1) =
      Real.exp (-Pe) * Real.exp (-pecletQuad Pe Q α 0) := by
    rw [hΛ0, hΛ1, ← Real.exp_add]
    congr 1
    ring
  have hnum : c_j1 * Real.exp (-pecletQuad Pe Q α 1) - c_j * Real.exp (-pecletQuad Pe Q α 0) =
      (c_j1 * Real.exp (-Pe) - c_j) * Real.exp (-pecletQuad Pe Q α 0) := by
    rw [hexp1]
    ring
  have hden : (∫ η in (0 : ℝ)..1, Real.exp (pecletQuad Pe Q α 0 - pecletQuad Pe Q α η)) =
      (∫ η in (0 : ℝ)..1, Real.exp (-pecletQuad Pe Q α η)) * Real.exp (pecletQuad Pe Q α 0) := by
    rw [← intervalIntegral.integral_mul_const]
    refine integral_congr fun η _ ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  have hexp_cancel : Real.exp (-pecletQuad Pe Q α 0) * Real.exp (pecletQuad Pe Q α 0) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hnum, hden]
  congr 1
  set I : ℝ := ∫ η in (0 : ℝ)..1, Real.exp (-pecletQuad Pe Q α η)
  have hexp_pos : Real.exp (pecletQuad Pe Q α 0) ≠ 0 := Real.exp_ne_zero _
  calc
    (c_j1 * Real.exp (-Pe) - c_j) * Real.exp (-pecletQuad Pe Q α 0) / I =
        ((c_j1 * Real.exp (-Pe) - c_j) * Real.exp (-pecletQuad Pe Q α 0) *
          Real.exp (pecletQuad Pe Q α 0)) / (I * Real.exp (pecletQuad Pe Q α 0)) :=
      (mul_div_mul_right _ I hexp_pos).symm
    _ = ((c_j1 * Real.exp (-Pe) - c_j) *
          (Real.exp (-pecletQuad Pe Q α 0) * Real.exp (pecletQuad Pe Q α 0))) /
          (I * Real.exp (pecletQuad Pe Q α 0)) := by ring
    _ = (c_j1 * Real.exp (-Pe) - c_j) / (I * Real.exp (pecletQuad Pe Q α 0)) := by
      rw [hexp_cancel, mul_one]

/-- First integration-by-parts identity centered at $\eta = 1/2$ (`lines 273–274`). -/
theorem ibp_centered_half {Pe Q α : ℝ} (hPe : Pe ≠ 0) :
    (∫ η in (0 : ℝ)..1, Real.exp (pecletQuad Pe Q α 0 - pecletQuad Pe Q α η)) =
      (1 - Real.exp (-Pe)) / Pe -
        (2 * α * Q / Pe) * Real.exp (pecletQuad Pe Q α 0) *
          ∫ η in (0 : ℝ)..1, (η - 1 / 2) *
            Real.exp (-Pe * (η - 1 / 2) - α * Q * (η - 1 / 2) ^ 2) := by
  have hderiv : ∀ η ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun t ↦ -(Real.exp (pecletQuad Pe Q α 0) / Pe) *
          Real.exp (-Pe * (t - 1 / 2) - α * Q * (t - 1 / 2) * (t - 1 / 2)))
        (Real.exp (pecletQuad Pe Q α 0 - pecletQuad Pe Q α η) +
          (2 * α * Q / Pe) * Real.exp (pecletQuad Pe Q α 0) *
            ((η - 1 / 2) * Real.exp (-Pe * (η - 1 / 2) - α * Q * (η - 1 / 2) ^ 2))) η := by
    intro η _
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 η := by
      simpa [id_def] using (hasDerivAt_id η).sub_const (1 / 2 : ℝ)
    have hsq : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) * (t - 1 / 2)) (2 * (η - 1 / 2)) η := by
      refine (hsub.mul hsub).congr_deriv ?_
      ring
    have hexp_arg : HasDerivAt
        (fun t ↦ -Pe * (t - 1 / 2) - α * Q * (t - 1 / 2) * (t - 1 / 2))
        (-Pe - 2 * α * Q * (η - 1 / 2)) η := by
      have h1 : HasDerivAt (fun t ↦ -Pe * (t - 1 / 2)) (-Pe) η := by
        simpa using hsub.const_mul (-Pe)
      have h2 : HasDerivAt (fun t ↦ α * Q * (t - 1 / 2) * (t - 1 / 2))
          (2 * α * Q * (η - 1 / 2)) η := by
        convert hsq.const_mul (α * Q) using 1
        · ext t; ring
        · ring
      exact h1.sub h2
    have hexp : HasDerivAt
        (fun t ↦ Real.exp (-Pe * (t - 1 / 2) - α * Q * (t - 1 / 2) * (t - 1 / 2)))
        (Real.exp (-Pe * (η - 1 / 2) - α * Q * (η - 1 / 2) * (η - 1 / 2)) *
          (-Pe - 2 * α * Q * (η - 1 / 2))) η :=
      (Real.hasDerivAt_exp _).comp η hexp_arg
    refine (hexp.const_mul (-(Real.exp (pecletQuad Pe Q α 0) / Pe))).congr_deriv ?_
    have hexp_split : Real.exp (pecletQuad Pe Q α 0 - pecletQuad Pe Q α η) =
        Real.exp (pecletQuad Pe Q α 0) *
          Real.exp (-Pe * (η - 1 / 2) - α * Q * (η - 1 / 2) * (η - 1 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      rw [pecletQuad_def, pecletQuad_def]
      ring
    rw [hexp_split]
    have hsq_eq : (η - 1 / 2) ^ 2 = (η - 1 / 2) * (η - 1 / 2) := sq (η - 1 / 2)
    rw [hsq_eq]
    field_simp
    ring
  have hint1 : IntervalIntegrable
      (fun η ↦ Real.exp (pecletQuad Pe Q α 0 - pecletQuad Pe Q α η)) volume 0 1 := by
    have hcont : Continuous (fun η ↦ Real.exp (pecletQuad Pe Q α 0 - pecletQuad Pe Q α η)) := by
      refine Real.continuous_exp.comp (continuous_const.sub ?_)
      rw [funext (pecletQuad_def Pe Q α)]
      exact (continuous_const.mul (continuous_id.sub continuous_const)).add
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
    exact hcont.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun η ↦ (2 * α * Q / Pe) * Real.exp (pecletQuad Pe Q α 0) *
        ((η - 1 / 2) * Real.exp (-Pe * (η - 1 / 2) - α * Q * (η - 1 / 2) ^ 2))) volume 0 1 := by
    have hcont : Continuous (fun η ↦ (2 * α * Q / Pe) * Real.exp (pecletQuad Pe Q α 0) *
        ((η - 1 / 2) * Real.exp (-Pe * (η - 1 / 2) - α * Q * (η - 1 / 2) ^ 2))) :=
      continuous_const.mul ((continuous_id.sub continuous_const).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).sub
          (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))))
    exact hcont.intervalIntegrable 0 1
  have hftc := integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hΛ0 : pecletQuad Pe Q α 0 = -(1 / 2) * Pe + (1 / 4) * α * Q := by
    rw [pecletQuad_def]
    ring
  have hend1 : Real.exp (pecletQuad Pe Q α 0) *
      Real.exp (-Pe * (1 - 1 / 2) - α * Q * (1 - 1 / 2) * (1 - 1 / 2)) = Real.exp (-Pe) := by
    rw [← Real.exp_add, hΛ0]
    congr 1
    ring
  have hend0 : Real.exp (pecletQuad Pe Q α 0) *
      Real.exp (-Pe * (0 - 1 / 2) - α * Q * (0 - 1 / 2) * (0 - 1 / 2)) = 1 := by
    rw [← Real.exp_add, hΛ0]
    have hzero : -(1 / 2) * Pe + 1 / 4 * α * Q +
        (-Pe * (0 - 1 / 2) - α * Q * (0 - 1 / 2) * (0 - 1 / 2)) = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hrhs : -(Real.exp (pecletQuad Pe Q α 0) / Pe) *
      Real.exp (-Pe * (1 - 1 / 2) - α * Q * (1 - 1 / 2) * (1 - 1 / 2)) -
      -(Real.exp (pecletQuad Pe Q α 0) / Pe) *
        Real.exp (-Pe * (0 - 1 / 2) - α * Q * (0 - 1 / 2) * (0 - 1 / 2)) =
      (1 - Real.exp (-Pe)) / Pe := by
    calc
      -(Real.exp (pecletQuad Pe Q α 0) / Pe) *
          Real.exp (-Pe * (1 - 1 / 2) - α * Q * (1 - 1 / 2) * (1 - 1 / 2)) -
        -(Real.exp (pecletQuad Pe Q α 0) / Pe) *
          Real.exp (-Pe * (0 - 1 / 2) - α * Q * (0 - 1 / 2) * (0 - 1 / 2)) =
          -(Real.exp (pecletQuad Pe Q α 0) *
            Real.exp (-Pe * (1 - 1 / 2) - α * Q * (1 - 1 / 2) * (1 - 1 / 2))) / Pe +
            (Real.exp (pecletQuad Pe Q α 0) *
              Real.exp (-Pe * (0 - 1 / 2) - α * Q * (0 - 1 / 2) * (0 - 1 / 2))) / Pe := by
        ring
      _ = -Real.exp (-Pe) / Pe + 1 / Pe := by rw [hend1, hend0]
      _ = (1 - Real.exp (-Pe)) / Pe := by ring
  linarith

/-- Second integration-by-parts identity centered at $\eta = 0$ (`lines 275–276`). -/
theorem ibp_centered_zero {Pe Q α : ℝ} (hPePos : pecletUpwindPos Pe Q α ≠ 0) :
    (∫ η in (0 : ℝ)..1, Real.exp (pecletQuad Pe Q α 0 - pecletQuad Pe Q α η)) =
      (1 - Real.exp (-Pe)) / pecletUpwindPos Pe Q α -
        (2 * α * Q / pecletUpwindPos Pe Q α) *
          ∫ η in (0 : ℝ)..1, η * Real.exp (-pecletUpwindPos Pe Q α * η - α * Q * η ^ 2) := by
  set P := pecletUpwindPos Pe Q α
  have hquad_zero : ∀ η : ℝ, pecletQuad Pe Q α 0 - pecletQuad Pe Q α η =
      -P * η - α * Q * η ^ 2 := by
    intro η
    rw [pecletQuad_centered_zero Pe Q α 0, pecletQuad_centered_zero Pe Q α η]
    dsimp only [P]
    ring
  have hderiv : ∀ η ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun t ↦ -(1 / P) * Real.exp (-P * t - α * Q * (t * t)))
        (Real.exp (-P * η - α * Q * η ^ 2) +
          (2 * α * Q / P) * (η * Real.exp (-P * η - α * Q * η ^ 2))) η := by
    intro η _
    have h1 : HasDerivAt (fun t : ℝ ↦ -P * t) (-P) η := by
      simpa [id_def] using (hasDerivAt_id η).const_mul (-P)
    have hsq : HasDerivAt (fun t : ℝ ↦ t * t) (2 * η) η := by
      refine ((hasDerivAt_id η).mul (hasDerivAt_id η)).congr_deriv ?_
      simp
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ α * Q * (t * t)) (2 * α * Q * η) η := by
      refine (hsq.const_mul (α * Q)).congr_deriv ?_
      ring
    have harg : HasDerivAt (fun t ↦ -P * t - α * Q * (t * t)) (-P - 2 * α * Q * η) η :=
      h1.sub h2
    have hexp : HasDerivAt (fun t ↦ Real.exp (-P * t - α * Q * (t * t)))
        (Real.exp (-P * η - α * Q * η ^ 2) * (-P - 2 * α * Q * η)) η := by
      refine ((Real.hasDerivAt_exp _).comp η harg).congr_deriv ?_
      ring_nf
    refine (hexp.const_mul (-(1 / P))).congr_deriv ?_
    field_simp
    ring
  have hint1 : IntervalIntegrable (fun η ↦ Real.exp (-P * η - α * Q * η ^ 2)) volume 0 1 := by
    have hcont : Continuous (fun η ↦ Real.exp (-P * η - α * Q * η ^ 2)) :=
      Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_id.pow 2)))
    exact hcont.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun η ↦ (2 * α * Q / P) * (η * Real.exp (-P * η - α * Q * η ^ 2))) volume 0 1 := by
    have hcont : Continuous
        (fun η ↦ (2 * α * Q / P) * (η * Real.exp (-P * η - α * Q * η ^ 2))) :=
      continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_id.pow 2)))))
    exact hcont.intervalIntegrable 0 1
  have hftc := integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hcongr : (∫ η in (0 : ℝ)..1, Real.exp (pecletQuad Pe Q α 0 - pecletQuad Pe Q α η)) =
      ∫ η in (0 : ℝ)..1, Real.exp (-P * η - α * Q * η ^ 2) :=
    integral_congr fun η _ ↦ by rw [hquad_zero η]
  rw [hcongr]
  have hend1 : -P * 1 - α * Q * (1 * 1) = -Pe := by
    dsimp only [P]
    rw [pecletUpwindPos_def]
    ring
  have hend0 : -P * 0 - α * Q * (0 * 0) = 0 := by ring
  rw [hend1, hend0, Real.exp_zero] at hftc
  have hrhs : -(1 / P) * Real.exp (-Pe) - -(1 / P) * 1 = (1 - Real.exp (-Pe)) / P := by ring
  linarith

/-- Third integration-by-parts identity centered at $\eta = 1$ (`lines 277–278`). -/
theorem ibp_centered_one {Pe Q α : ℝ} (hPeNeg : pecletUpwindNeg Pe Q α ≠ 0) :
    (∫ η in (0 : ℝ)..1, Real.exp (pecletQuad Pe Q α 0 - pecletQuad Pe Q α η)) =
      (1 - Real.exp (-Pe)) / pecletUpwindNeg Pe Q α -
        (2 * α * Q / pecletUpwindNeg Pe Q α) * Real.exp (-Pe) *
          ∫ η in (0 : ℝ)..1, (η - 1) *
            Real.exp (-pecletUpwindNeg Pe Q α * (η - 1) - α * Q * (η - 1) ^ 2) := by
  set M := pecletUpwindNeg Pe Q α
  have hquad_one : ∀ η : ℝ, pecletQuad Pe Q α 0 - pecletQuad Pe Q α η =
      -Pe - M * (η - 1) - α * Q * (η - 1) ^ 2 := by
    intro η
    rw [pecletQuad_centered_one Pe Q α 0, pecletQuad_centered_one Pe Q α η]
    dsimp only [M]
    rw [pecletUpwindNeg_def]
    ring
  have hderiv : ∀ η ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun t ↦ -(Real.exp (-Pe) / M) *
          Real.exp (-M * (t - 1) - α * Q * ((t - 1) * (t - 1))))
        (Real.exp (-Pe - M * (η - 1) - α * Q * (η - 1) ^ 2) +
          (2 * α * Q / M) * Real.exp (-Pe) *
            ((η - 1) * Real.exp (-M * (η - 1) - α * Q * (η - 1) ^ 2))) η := by
    intro η _
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 η := by
      simpa [id_def] using (hasDerivAt_id η).sub_const (1 : ℝ)
    have hsq : HasDerivAt (fun t : ℝ ↦ (t - 1) * (t - 1)) (2 * (η - 1)) η := by
      refine (hsub.mul hsub).congr_deriv ?_
      ring
    have h1 : HasDerivAt (fun t ↦ -M * (t - 1)) (-M) η := by
      simpa using hsub.const_mul (-M)
    have h2 : HasDerivAt (fun t ↦ α * Q * ((t - 1) * (t - 1))) (2 * α * Q * (η - 1)) η := by
      refine (hsq.const_mul (α * Q)).congr_deriv ?_
      ring
    have harg : HasDerivAt (fun t ↦ -M * (t - 1) - α * Q * ((t - 1) * (t - 1)))
        (-M - 2 * α * Q * (η - 1)) η :=
      h1.sub h2
    have hexp : HasDerivAt (fun t ↦ Real.exp (-M * (t - 1) - α * Q * ((t - 1) * (t - 1))))
        (Real.exp (-M * (η - 1) - α * Q * (η - 1) ^ 2) * (-M - 2 * α * Q * (η - 1))) η := by
      refine ((Real.hasDerivAt_exp _).comp η harg).congr_deriv ?_
      ring_nf
    refine (hexp.const_mul (-(Real.exp (-Pe) / M))).congr_deriv ?_
    have hexp_split : Real.exp (-Pe - M * (η - 1) - α * Q * (η - 1) ^ 2) =
        Real.exp (-Pe) * Real.exp (-M * (η - 1) - α * Q * (η - 1) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split]
    field_simp
    ring
  have hint1 : IntervalIntegrable
      (fun η ↦ Real.exp (-Pe - M * (η - 1) - α * Q * (η - 1) ^ 2)) volume 0 1 := by
    have hcont : Continuous (fun η ↦ Real.exp (-Pe - M * (η - 1) - α * Q * (η - 1) ^ 2)) :=
      Real.continuous_exp.comp
        ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).sub
          (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))
    exact hcont.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun η ↦ (2 * α * Q / M) * Real.exp (-Pe) *
        ((η - 1) * Real.exp (-M * (η - 1) - α * Q * (η - 1) ^ 2))) volume 0 1 := by
    have hcont : Continuous (fun η ↦ (2 * α * Q / M) * Real.exp (-Pe) *
        ((η - 1) * Real.exp (-M * (η - 1) - α * Q * (η - 1) ^ 2))) :=
      continuous_const.mul ((continuous_id.sub continuous_const).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).sub
          (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))))
    exact hcont.intervalIntegrable 0 1
  have hftc := integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hcongr : (∫ η in (0 : ℝ)..1, Real.exp (pecletQuad Pe Q α 0 - pecletQuad Pe Q α η)) =
      ∫ η in (0 : ℝ)..1, Real.exp (-Pe - M * (η - 1) - α * Q * (η - 1) ^ 2) :=
    integral_congr fun η _ ↦ by rw [hquad_one η]
  rw [hcongr]
  have hend1 : -M * (1 - 1) - α * Q * ((1 - 1) * (1 - 1)) = 0 := by ring
  have hend0 : Real.exp (-Pe) *
      Real.exp (-M * (0 - 1) - α * Q * ((0 - 1) * (0 - 1))) = 1 := by
    rw [← Real.exp_add]
    have hzero : -Pe + (-M * (0 - 1) - α * Q * ((0 - 1) * (0 - 1))) = 0 := by
      dsimp only [M]
      rw [pecletUpwindNeg_def]
      ring
    rw [hzero, Real.exp_zero]
  rw [hend1, Real.exp_zero] at hftc
  have hrhs : -(Real.exp (-Pe) / M) * 1 -
      -(Real.exp (-Pe) / M) * Real.exp (-M * (0 - 1) - α * Q * ((0 - 1) * (0 - 1))) =
      (1 - Real.exp (-Pe)) / M := by
    calc
      -(Real.exp (-Pe) / M) * 1 -
        -(Real.exp (-Pe) / M) * Real.exp (-M * (0 - 1) - α * Q * ((0 - 1) * (0 - 1))) =
          -Real.exp (-Pe) / M +
            (Real.exp (-Pe) * Real.exp (-M * (0 - 1) - α * Q * ((0 - 1) * (0 - 1)))) / M := by
        ring
      _ = -Real.exp (-Pe) / M + 1 / M := by rw [hend0]
      _ = (1 - Real.exp (-Pe)) / M := by ring
  linarith

end Papers.arxiv_2204_03425
