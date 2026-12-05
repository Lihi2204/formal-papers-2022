module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01055.BlowupBootstrap
public import Papers.arxiv_2205_01055.VTypeBlowup
public import Papers.arxiv_2205_01055.WaveDuhamel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# M-Type Finite-Time Blowup for $\beta > 0$ and Unified $(\alpha > 0, \beta \ge 0)$ Instability

Finite-time M-type blowup for the normalized $(1 + 1)$-dimensional nonlinear wave equation
$$u_{tt} - u_{xx} = u_x^2$$
and its rescaled cosmological effective-field-theory counterpart
$$v_{tt} = \alpha v_x^2 + \beta v_{xx} \qquad (\alpha > 0,\; \beta > 0),$$
together with finite-speed boundary-arrival bounds on $[-\pi, \pi]$ and concrete
$C_c^\infty(\mathbb{R})$ Cauchy-data witnesses unifying the $\beta = 0$ V-type and $\beta > 0$
M-type blowup regimes across all $\alpha > 0$ and $\beta \ge 0$.

## Main declarations

- **Moving-slice functional and differential inequalities**:
  `Papers.arxiv_2205_01055.edgeSliceIntegral`,
  `Papers.arxiv_2205_01055.edgeSliceIntegral_def`,
  `Papers.arxiv_2205_01055.edgeSliceIntegral_apply`,
  `Papers.arxiv_2205_01055.mTypeFunctional`,
  `Papers.arxiv_2205_01055.mTypeFunctional_def`,
  `Papers.arxiv_2205_01055.mTypeFunctional_apply`,
  `Papers.arxiv_2205_01055.mTypeFunctional_at_start`,
  `Papers.arxiv_2205_01055.hasDerivAt_mTypeFunctional`,
  `Papers.arxiv_2205_01055.edgeSliceIntegral_eq_eps_add_half_waveNonlinearSlice`,
  `Papers.arxiv_2205_01055.weighted_deriv_integral_eq_neg_mTypeFunctional`,
  `Papers.arxiv_2205_01055.quad_lower_bound_edgeSliceIntegral`.
- **Normalized ($\alpha = \beta = 1$) finite-time M-type blowup**:
  `Papers.arxiv_2205_01055.lifespan_lt_mTypeBlowupHorizon`,
  `Papers.arxiv_2205_01055.lifespan_le_mTypeBlowupHorizon`,
  `Papers.arxiv_2205_01055.not_isGlobalCosmologicalWaveSol_normalized_of_pos_edgeWaveMoment`,
  `Papers.arxiv_2205_01055.exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol`,
  `Papers.arxiv_2205_01055.exists_le_mTypeBlowupHorizon_of_isConeLifespanWaveSol`.
- **General ($\alpha > 0, \beta > 0$) rescaled M-type blowup and boundary arrival**:
  `Papers.arxiv_2205_01055.generalEdgeWaveMoment`,
  `Papers.arxiv_2205_01055.generalEdgeWaveMoment_def`,
  `Papers.arxiv_2205_01055.generalEdgeWaveMoment_apply`,
  `Papers.arxiv_2205_01055.generalEdgeWaveMoment_one`,
  `Papers.arxiv_2205_01055.lifespan_lt_mTypeBlowupHorizon_general`,
  `Papers.arxiv_2205_01055.lifespan_le_mTypeBlowupHorizon_general`,
  `Papers.arxiv_2205_01055.not_isGlobalCosmologicalWaveSol_of_pos_generalEdgeWaveMoment`,
  `Papers.arxiv_2205_01055.exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol_general`,
  `Papers.arxiv_2205_01055.exists_le_mTypeBlowupHorizon_of_isConeLifespanWaveSol_general`,
  `Papers.arxiv_2205_01055.eq_zero_outside_wave_cone_general`,
  `Papers.arxiv_2205_01055.eq_zero_at_periodic_boundary_before_arrival`.
- **Unified $(\alpha > 0, \beta \ge 0)$ blowup and intended-domain $C_c^\infty(\mathbb{R})$
  witnesses**:
  `Papers.arxiv_2205_01055.not_isGlobalCosmologicalWaveSol_compactGaussianBump`,
  `Papers.arxiv_2205_01055.not_isGlobalCosmologicalWaveSol_compactGaussianBump_all_nonneg_beta`,
  `Papers.arxiv_2205_01055.vType_blowup_neg_compactGaussianBump`,
  `Papers.arxiv_2205_01055.twoPeakCosmologicalVel`,
  `Papers.arxiv_2205_01055.twoPeakCosmologicalVel_def`,
  `Papers.arxiv_2205_01055.contDiff_twoPeakCosmologicalVel`,
  `Papers.arxiv_2205_01055.twoPeakCosmologicalVel_eq_zero_of_five_le_abs`,
  `Papers.arxiv_2205_01055.multi_extrema_blowup_twoPeakCosmologicalVel`,
  `Papers.arxiv_2205_01055.exists_quadratic_blowup_sol_of_pos_vel`,
  `Papers.arxiv_2205_01055.exists_quadratic_turning_and_blowup_sol_of_neg_vel_ne_zero`,
  `Papers.arxiv_2205_01055.exists_quadratic_blowup_sol_of_zero_vel`.

## Source correspondence

`main.tex` (`arXiv:2205.01055`):
- Lines 803–892: `edgeSliceIntegral`, `mTypeFunctional`, `hasDerivAt_mTypeFunctional`,
  `edgeSliceIntegral_eq_eps_add_half_waveNonlinearSlice`,
  `weighted_deriv_integral_eq_neg_mTypeFunctional`, `quad_lower_bound_edgeSliceIntegral`.
- `\label{thm:t1}` (lines 774–783) and the global vs cone-lifespan dichotomy (lines 311–317,
  754–766): `lifespan_lt_mTypeBlowupHorizon`, `lifespan_le_mTypeBlowupHorizon`,
  `not_isGlobalCosmologicalWaveSol_normalized_of_pos_edgeWaveMoment`,
  `exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol`,
  `exists_le_mTypeBlowupHorizon_of_isConeLifespanWaveSol`.
- Abstract, Section 1 (lines 348–355), Section 3 (lines 511, 550–552), and Appendix B rescaling
  (lines 725–733): `generalEdgeWaveMoment`, `lifespan_lt_mTypeBlowupHorizon_general`,
  `lifespan_le_mTypeBlowupHorizon_general`,
  `not_isGlobalCosmologicalWaveSol_of_pos_generalEdgeWaveMoment`,
  `exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol_general`,
  `exists_le_mTypeBlowupHorizon_of_isConeLifespanWaveSol_general`.
- Appendix C (`\label{a:numerics}`, lines 1079–1094, boundary arrival at $\pm \pi$ at speed
  $\sqrt{\beta}$; note that the `\begin{conjecture}` environment on lines 1088–1094 is physical
  commentary attributing numerical stabilization at large $\beta$ to finite-domain boundary stopping
  prior to M-type blowup): `eq_zero_outside_wave_cone_general`,
  `eq_zero_at_periodic_boundary_before_arrival`.
- Figures 1, 3, 4, 5 (`\label{fig:u}` line 294, `\label{fig:smallbeta}` line 487) and Section 2
  multi-extrema remark (lines 446–452): `not_isGlobalCosmologicalWaveSol_compactGaussianBump`,
  `not_isGlobalCosmologicalWaveSol_compactGaussianBump_all_nonneg_beta`,
  `vType_blowup_neg_compactGaussianBump`, `twoPeakCosmologicalVel`,
  `multi_extrema_blowup_twoPeakCosmologicalVel`.
- Proposition 2.1(i), (ii) ($c \ne 0$), and (iii) (`\label{prop:peteralpha}`, lines 405–431,
  678–717, quadratic attainment and sharpness witnesses):
  `exists_quadratic_blowup_sol_of_pos_vel`,
  `exists_quadratic_turning_and_blowup_sol_of_neg_vel_ne_zero`,
  `exists_quadratic_blowup_sol_of_zero_vel`.

## Formalization notes

In the proof of `\label{thm:t1}` (`main.tex` lines 829, 839, 858, 862–875, 890), the display
$H''(t) = G_0(t) + G_1(t)$ omits the factor $1/2$ from `\label{eq:uxt}`, the lower $\tau$-limit in
$F(t)$ and $J(t)$ is written as $0$ rather than $X_1 = (X - X_0)/2$ (needed for $F(t) = -H(t)$),
and `\label{eq:7}` drops the factor $(t + X)^{-1}$ from `\label{eq:lem2}`. Restricting the
Cauchy–Schwarz domain to $\tau \in [X_1, t]$ yields $F_1(t) = -H(t)$, $J_1(t) = X_1^2 (t - X_1)^2$,
and $H''(t) \ge H(t)^2 / (2 X_1^2 (t - X_1)^2 (t + X))$, establishing `\label{thm:t1}` without any
added hypothesis (and generalizing it by dropping the redundant pointwise condition $M(x) \ge 0$ on
$(X_0, X)$).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set TauCeti.PDE intervalIntegral
open scoped ContDiff Topology

/-! ### 1. Moving-Slice Functional and Differential Inequalities -/

section MovingSliceFunctional

/-- Moving spatial slice integral $\int_{\tau + X_0}^{\tau + X} u(\tau, \xi)\,\mathrm{d}\xi$
representing $H''(\tau)$ along the advancing forward wave front. -/
def edgeSliceIntegral (u : ℝ → ℝ → ℝ) (X₀ X τ : ℝ) : ℝ :=
  ∫ ξ in (τ + X₀)..(τ + X), u τ ξ

/-- Definitional formula for `edgeSliceIntegral`. -/
theorem edgeSliceIntegral_def (u : ℝ → ℝ → ℝ) (X₀ X τ : ℝ) :
    edgeSliceIntegral u X₀ X τ = ∫ ξ in (τ + X₀)..(τ + X), u τ ξ := by rfl

@[simp, grind =] theorem edgeSliceIntegral_apply (u : ℝ → ℝ → ℝ) (X₀ X τ : ℝ) :
    edgeSliceIntegral u X₀ X τ = ∫ ξ in (τ + X₀)..(τ + X), u τ ξ := by rfl

/-- Moving-slice test functional
$H(t) = \int_{(X - X_0)/2}^t (t - \tau) \int_{\tau + X_0}^{\tau + X} u(\tau, \xi)\,
\mathrm{d}\xi\,\mathrm{d}\tau$ used to establish finite-time M-type blowup. -/
def mTypeFunctional (u : ℝ → ℝ → ℝ) (X₀ X t : ℝ) : ℝ :=
  ∫ τ in ((X - X₀) / 2)..t, (t - τ) * edgeSliceIntegral u X₀ X τ

/-- Definitional formula for `mTypeFunctional`. -/
theorem mTypeFunctional_def (u : ℝ → ℝ → ℝ) (X₀ X t : ℝ) :
    mTypeFunctional u X₀ X t =
      ∫ τ in ((X - X₀) / 2)..t, (t - τ) * edgeSliceIntegral u X₀ X τ := by rfl

@[simp, grind =] theorem mTypeFunctional_apply (u : ℝ → ℝ → ℝ) (X₀ X t : ℝ) :
    mTypeFunctional u X₀ X t =
      ∫ τ in ((X - X₀) / 2)..t, (t - τ) * edgeSliceIntegral u X₀ X τ := by rfl

/-- `mTypeFunctional` vanishes at its initial slice time $(X - X_0) / 2$. -/
theorem mTypeFunctional_at_start (u : ℝ → ℝ → ℝ) (X₀ X : ℝ) :
    mTypeFunctional u X₀ X ((X - X₀) / 2) = 0 := by simp

private lemma continuousOn_moving_intervalIntegral {T : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (uncurry F) (Ico 0 T ×ˢ univ)) {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    ContinuousOn (fun τ ↦ ∫ ξ in a τ..b τ, F τ ξ) (Ico 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let G : ↥(Ico 0 T) → ℝ → ℝ := fun τ ξ ↦ F τ.1 ξ
  have hG : Continuous (uncurry G) := by
    have hmap : Continuous (fun p : ↥(Ico 0 T) × ℝ ↦ (p.1.1, p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact hF.comp_continuous hmap fun p ↦ ⟨p.1.2, trivial⟩
  have h1 : Continuous (fun τ : ↥(Ico 0 T) ↦ ∫ ξ in (0 : ℝ)..b τ.1, G τ ξ) :=
    continuous_parametric_intervalIntegral_of_continuous hG (hb.comp continuous_subtype_val)
  have h2 : Continuous (fun τ : ↥(Ico 0 T) ↦ ∫ ξ in (0 : ℝ)..a τ.1, G τ ξ) :=
    continuous_parametric_intervalIntegral_of_continuous hG (ha.comp continuous_subtype_val)
  refine (h1.sub h2).congr fun τ ↦ ?_
  have hGτ : Continuous (G τ) := hG.comp (continuous_const.prodMk continuous_id)
  change (∫ ξ in (0 : ℝ)..b τ.1, G τ ξ) - (∫ ξ in (0 : ℝ)..a τ.1, G τ ξ) =
    ∫ ξ in a τ.1..b τ.1, G τ ξ
  exact integral_interval_sub_left (hGτ.intervalIntegrable (μ := volume) 0 (b τ.1))
    (hGτ.intervalIntegrable (μ := volume) 0 (a τ.1))

private lemma continuousOn_edgeSliceIntegral {α β T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α β T f g u) (X₀ X : ℝ) :
    ContinuousOn (edgeSliceIntegral u X₀ X) (Ico 0 T) :=
  continuousOn_moving_intervalIntegral (isCosmologicalWaveSolBefore_iff.1 hsol).2.1.continuousOn
    (continuous_id.add continuous_const) (continuous_id.add continuous_const)

/-- First and second time derivatives of `mTypeFunctional u X₀ X` on the interior $(0, T)$ when
$0 < (X - X_0) / 2 < T$: $H'(t) = \int_{X_1}^t \mathrm{edgeSliceIntegral}\,u\,X_0\,X\,\tau\,
\mathrm{d}\tau$ and $H''(t) = \mathrm{edgeSliceIntegral}\,u\,X_0\,X\,t$. -/
theorem hasDerivAt_mTypeFunctional {α β T X₀ X : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCosmologicalWaveSolBefore α β T f g u) (hX : X₀ < X)
    (hTX₁ : (X - X₀) / 2 < T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (mTypeFunctional u X₀ X)
        (∫ τ in ((X - X₀) / 2)..t, edgeSliceIntegral u X₀ X τ) t ∧
      HasDerivAt (fun r ↦ ∫ τ in ((X - X₀) / 2)..r, edgeSliceIntegral u X₀ X τ)
        (edgeSliceIntegral u X₀ X t) t := by
  let X₁ : ℝ := (X - X₀) / 2
  have hX₁_mem : X₁ ∈ Ioo 0 T := ⟨by dsimp [X₁]; linarith, hTX₁⟩
  let s : ℝ → ℝ := edgeSliceIntegral u X₀ X
  have hs_cont : ContinuousOn s (Ico 0 T) := continuousOn_edgeSliceIntegral hsol X₀ X
  have huIcc_sub : ∀ r ∈ Ioo 0 T, uIcc X₁ r ⊆ Ico 0 T := fun r hr x hx ↦
    ⟨(le_min hX₁_mem.1.le hr.1.le).trans hx.1,
      hx.2.trans_lt (max_lt hX₁_mem.2 hr.2)⟩
  have hs_int : ∀ r ∈ Ioo 0 T, IntervalIntegrable s volume X₁ r := fun r hr ↦
    (hs_cont.mono (huIcc_sub r hr)).intervalIntegrable
  have hτs_cont : ContinuousOn (fun τ ↦ τ * s τ) (Ico 0 T) := continuousOn_id.mul hs_cont
  have hτs_int : ∀ r ∈ Ioo 0 T, IntervalIntegrable (fun τ ↦ τ * s τ) volume X₁ r := fun r hr ↦
    (hτs_cont.mono (huIcc_sub r hr)).intervalIntegrable
  have hs_at : ContinuousAt s t := hs_cont.continuousAt (Ico_mem_nhds ht.1 ht.2)
  have hτs_at : ContinuousAt (fun τ ↦ τ * s τ) t := hτs_cont.continuousAt (Ico_mem_nhds ht.1 ht.2)
  have hs_meas :=
    (hs_cont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo t ht
  have hτs_meas :=
    (hτs_cont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo t ht
  have hd_H' : HasDerivAt (fun r ↦ ∫ τ in X₁..r, s τ) (s t) t :=
    (integral_hasStrictDerivAt_right (hs_int t ht) hs_meas hs_at).hasDerivAt
  have hd_mom : HasDerivAt (fun r ↦ ∫ τ in X₁..r, τ * s τ) (t * s t) t :=
    (integral_hasStrictDerivAt_right (hτs_int t ht) hτs_meas hτs_at).hasDerivAt
  have heq : mTypeFunctional u X₀ X =ᶠ[𝓝 t]
      fun r ↦ r * (∫ τ in X₁..r, s τ) - ∫ τ in X₁..r, τ * s τ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    dsimp [mTypeFunctional, s, X₁]
    have hcongr : (fun τ ↦ (r - τ) * edgeSliceIntegral u X₀ X τ) =
        fun τ ↦ r * edgeSliceIntegral u X₀ X τ - τ * edgeSliceIntegral u X₀ X τ := by
      ext τ; ring
    rw [hcongr, integral_sub ((hs_int r hr).const_mul r) (hτs_int r hr),
      intervalIntegral.integral_const_mul]
  have hd_H : HasDerivAt (mTypeFunctional u X₀ X) (∫ τ in X₁..t, s τ) t := by
    have hd_rhs := ((hasDerivAt_id' t).fun_mul hd_H').fun_sub hd_mom
    refine (hd_rhs.congr_of_eventuallyEq heq).congr_deriv ?_
    ring
  exact ⟨hd_H, hd_H'⟩

/-- Duhamel decomposition of `edgeSliceIntegral u X₀ X t` for a classical solution of the
normalized equation $u_{tt} - u_{xx} = u_x^2$ with data supported in $[-X, X]$: for all
$t \in [(X - X_0)/2, T)$,
$$\mathrm{edgeSliceIntegral}\,u\,X_0\,X\,t =
  \int_{X_0}^X \mathrm{edgeWaveMoment}\,f\,g\,X\,\xi\,\mathrm{d}\xi +
  \frac{1}{2}\,\mathrm{waveNonlinearSlice}\,u\,X_0\,X\,t.$$ -/
theorem edgeSliceIntegral_eq_eps_add_half_waveNonlinearSlice
    {T X₀ X t : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hsol : IsCosmologicalWaveSolBefore 1 1 T f g u)
    (ht : t ∈ Ico ((X - X₀) / 2) T) :
    edgeSliceIntegral u X₀ X t =
      (∫ ξ in X₀..X, edgeWaveMoment f g X ξ) + (1 / 2) * waveNonlinearSlice u X₀ X t := by
  have ht0 : t ∈ Ico 0 T := ⟨by linarith [ht.1], ht.2⟩
  have hf_cont : Continuous f :=
    (contDiff_one_initial_disp_of_isCosmologicalWaveSolBefore hsol).continuous
  have hg_cont : Continuous g := continuous_initial_vel_of_isCosmologicalWaveSolBefore hsol
  have hu_cont : Continuous (u t) := continuousOn_univ.1 <|
    (isCosmologicalWaveSolBefore_iff.1 hsol).2.1.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨ht0, trivial⟩
  have hdA_cont : Continuous (dAlembert f g t) := by
    have hP : Continuous (fun z ↦ ∫ y in (0 : ℝ)..z, g y) := continuous_iff_continuousAt.2 fun z ↦
      (hg_cont.integral_hasStrictDerivAt 0 z).hasDerivAt.continuousAt
    have hdA_eq : dAlembert f g t = fun x ↦ (1 / 2) * (f (x + t) + f (x - t)) +
        (1 / 2) * ((∫ y in (0 : ℝ)..(x + t), g y) - ∫ y in (0 : ℝ)..(x - t), g y) := by
      ext x
      rw [dAlembert_def, integral_interval_sub_left (hg_cont.intervalIntegrable _ _)
        (hg_cont.intervalIntegrable _ _)]
      simp only [smul_eq_mul]; norm_num
    rw [hdA_eq]
    exact (continuous_const.mul ((hf_cont.comp (continuous_id.add continuous_const)).add
      (hf_cont.comp (continuous_id.sub continuous_const)))).add
      (continuous_const.mul ((hP.comp (continuous_id.add continuous_const)).sub
        (hP.comp (continuous_id.sub continuous_const))))
  let D : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..t, ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2
  have hduhamel : ∀ x, u t x = dAlembert f g t x + (1 / 2) * D x := fun x ↦
    eq_dAlembert_add_half_duhamel_of_normalized hsol ht0 x
  have hD_eq : (fun x ↦ (1 / 2) * D x) = fun x ↦ u t x - dAlembert f g t x := by
    ext x; linarith [hduhamel x]
  have hD_int : IntervalIntegrable (fun x ↦ (1 / 2) * D x) volume (t + X₀) (t + X) := by
    rw [hD_eq]; exact (hu_cont.sub hdA_cont).intervalIntegrable _ _
  rw [edgeSliceIntegral_def, show (u t) = fun x ↦ dAlembert f g t x + (1 / 2) * D x from
    funext hduhamel, integral_add (hdA_cont.intervalIntegrable _ _) hD_int,
    integral_dAlembert_eq_integral_edgeWaveMoment hX₀ hX hf_cont hg_cont hf_supp hg_supp ht.1,
    intervalIntegral.integral_const_mul, waveNonlinearSlice_def]

/-- Spatial integration by parts along the moving slice: for $t \in [(X - X_0)/2, T)$,
$$\int_{X_1}^t \int_{\tau + X_0}^{\tau + X} (t - \tau)(\xi - \tau - X_0) \partial_x u(\tau, \xi)\,
  \mathrm{d}\xi\,\mathrm{d}\tau = -\mathrm{mTypeFunctional}\,u\,X_0\,X\,t.$$ -/
theorem weighted_deriv_integral_eq_neg_mTypeFunctional
    {α T X₀ X t : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hsol : IsCosmologicalWaveSolBefore α 1 T f g u)
    (ht : t ∈ Ico ((X - X₀) / 2) T) :
    (∫ τ in ((X - X₀) / 2)..t, ∫ ξ in (τ + X₀)..(τ + X),
        (t - τ) * (ξ - τ - X₀) * deriv (u τ) ξ) =
      -mTypeFunctional u X₀ X t := by
  let X₁ : ℝ := (X - X₀) / 2
  have hX₁_pos : 0 < X₁ := by dsimp [X₁]; linarith
  have hc1 := (isCosmologicalWaveSolBefore_iff.1 hsol).2.1
  have hux_cont := continuousOn_deriv_space_of_isCosmologicalWaveSolBefore hsol
  have hinner : ∀ τ ∈ uIcc X₁ t,
      (∫ ξ in (τ + X₀)..(τ + X), (t - τ) * (ξ - τ - X₀) * deriv (u τ) ξ) =
        -((t - τ) * edgeSliceIntegral u X₀ X τ) := by
    intro τ hτ
    rw [uIcc_of_le ht.1] at hτ
    have hτ_mem : τ ∈ Ico 0 T := ⟨by linarith [hτ.1], hτ.2.trans_lt ht.2⟩
    have huτ_diff : ∀ ξ : ℝ, HasDerivAt (u τ) (deriv (u τ) ξ) ξ := fun ξ ↦ by
      have hU := (hc1.differentiableOn one_ne_zero (τ, ξ) ⟨hτ_mem, trivial⟩).hasFDerivWithinAt
      have hline : HasDerivWithinAt (fun y : ℝ ↦ (τ, y)) (0, 1) univ ξ :=
        (TauCeti.hasDerivAt_prodMk_right τ ξ).hasDerivWithinAt
      have hc := hasDerivWithinAt_univ.1 (hU.comp_hasDerivWithinAt ξ hline
        fun y _ ↦ ⟨hτ_mem, trivial⟩)
      exact hc.deriv ▸ hc
    have huτ_cont : Continuous (u τ) := continuous_iff_continuousAt.2
      fun ξ ↦ (huτ_diff ξ).continuousAt
    have huxτ_cont : Continuous (deriv (u τ)) := continuousOn_univ.1 <|
      hux_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨hτ_mem, trivial⟩
    let P : ℝ → ℝ := fun ξ ↦ (ξ - τ - X₀) * u τ ξ
    have hP_deriv : ∀ ξ ∈ uIcc (τ + X₀) (τ + X),
        HasDerivAt P (u τ ξ + (ξ - τ - X₀) * deriv (u τ) ξ) ξ := by
      intro ξ _
      have hd1 : HasDerivAt (fun y : ℝ ↦ y - τ - X₀) 1 ξ :=
        ((hasDerivAt_id' ξ).sub_const τ).sub_const X₀
      simpa [P, one_mul] using hd1.fun_mul (huτ_diff ξ)
    have hlin_c : Continuous (fun ξ ↦ (ξ - τ - X₀) * deriv (u τ) ξ) :=
      ((continuous_id.sub continuous_const).sub continuous_const).mul huxτ_cont
    have h_ftc : ∫ ξ in (τ + X₀)..(τ + X), (u τ ξ + (ξ - τ - X₀) * deriv (u τ) ξ) =
        P (τ + X) - P (τ + X₀) :=
      integral_eq_sub_of_hasDerivAt hP_deriv
        ((huτ_cont.add hlin_c).intervalIntegrable _ _)
    have hP_right : P (τ + X) = 0 := by
      have hτX_pos : 0 < τ + X := by linarith [hτ_mem.1]
      have hu_zero : u τ (τ + X) = 0 :=
        (eq_zero_and_deriv_eq_zero_of_isCosmologicalWaveSolBefore hsol hf_supp hg_supp hτ_mem
          (by rw [abs_of_pos hτX_pos])).1
      simp [P, hu_zero]
    have hP_left : P (τ + X₀) = 0 := by simp [P]
    have h_sum_zero : (∫ ξ in (τ + X₀)..(τ + X), u τ ξ) +
        ∫ ξ in (τ + X₀)..(τ + X), (ξ - τ - X₀) * deriv (u τ) ξ = 0 := by
      rw [← integral_add (huτ_cont.intervalIntegrable _ _) (hlin_c.intervalIntegrable _ _),
        h_ftc, hP_right, hP_left, sub_self]
    have h_ibp : ∫ ξ in (τ + X₀)..(τ + X), (ξ - τ - X₀) * deriv (u τ) ξ =
        -edgeSliceIntegral u X₀ X τ := by
      rw [edgeSliceIntegral_def]; linarith
    have hfactor : (fun ξ ↦ (t - τ) * (ξ - τ - X₀) * deriv (u τ) ξ) =
        fun ξ ↦ (t - τ) * ((ξ - τ - X₀) * deriv (u τ) ξ) := by ext ξ; ring
    rw [hfactor, intervalIntegral.integral_const_mul, h_ibp]
    ring
  rw [integral_congr hinner, intervalIntegral.integral_neg, mTypeFunctional_def]

private lemma weight_double_integral_eq {X₀ X t : ℝ} :
    (∫ τ in ((X - X₀) / 2)..t, ∫ ξ in (τ + X₀)..(τ + X), (t - τ) * (ξ - τ - X₀)) =
      ((X - X₀) / 2) ^ 2 * (t - (X - X₀) / 2) ^ 2 := by
  have hinner : ∀ τ : ℝ,
      (∫ ξ in (τ + X₀)..(τ + X), (t - τ) * (ξ - τ - X₀)) =
        (t - τ) * ((X - X₀) ^ 2 / 2) := by
    intro τ
    have hd : ∀ ξ ∈ uIcc (τ + X₀) (τ + X),
        HasDerivAt (fun y ↦ (t - τ) * ((y - τ - X₀) ^ 2 / 2))
          ((t - τ) * (ξ - τ - X₀)) ξ := by
      intro ξ _
      have hd1 : HasDerivAt (fun y : ℝ ↦ y - τ - X₀) 1 ξ :=
        ((hasDerivAt_id' ξ).sub_const τ).sub_const X₀
      convert ((hd1.pow 2).div_const 2).const_mul (t - τ) using 1
      ring
    rw [integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul ((continuous_id.sub continuous_const).sub
        continuous_const)).intervalIntegrable _ _)]
    ring
  simp_rw [hinner]
  have hd_out : ∀ τ ∈ uIcc ((X - X₀) / 2) t,
      HasDerivAt (fun s ↦ -((t - s) ^ 2 / 2) * ((X - X₀) ^ 2 / 2))
        ((t - τ) * ((X - X₀) ^ 2 / 2)) τ := by
    intro τ _
    have hd1 : HasDerivAt (fun s : ℝ ↦ t - s) (-1) τ := by
      simpa using (hasDerivAt_const τ t).fun_sub (hasDerivAt_id' τ)
    convert (((hd1.pow 2).div_const 2).neg).mul_const ((X - X₀) ^ 2 / 2) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hd_out
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _)]
  ring

/-- Quadratic Cauchy–Schwarz lower bound on `edgeSliceIntegral u X₀ X t`: if
$\varepsilon = \int_{X_0}^X \mathrm{edgeWaveMoment}\,f\,g\,X\,\xi\,\mathrm{d}\xi \ge 0$, then for
every $t \in ((X - X_0)/2, T)$,
$$\frac{(\mathrm{mTypeFunctional}\,u\,X_0\,X\,t)^2}{2 ((X - X_0)/2)^2 (t - (X - X_0)/2)^2 (t + X)}
  \le \mathrm{edgeSliceIntegral}\,u\,X_0\,X\,t.$$ -/
theorem quad_lower_bound_edgeSliceIntegral
    {T X₀ X t : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hε_nn : 0 ≤ ∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
    (hsol : IsCosmologicalWaveSolBefore 1 1 T f g u)
    (ht : t ∈ Ioo ((X - X₀) / 2) T) :
    (mTypeFunctional u X₀ X t) ^ 2 /
        (2 * ((X - X₀) / 2) ^ 2 * (t - (X - X₀) / 2) ^ 2 * (t + X)) ≤
      edgeSliceIntegral u X₀ X t := by
  let X₁ : ℝ := (X - X₀) / 2
  have hX₁_pos : 0 < X₁ := by dsimp [X₁]; linarith
  have ht_gt : X₁ < t := ht.1
  have ht_Ico : t ∈ Ico X₁ T := ⟨ht_gt.le, ht.2⟩
  have hux_cont := continuousOn_deriv_space_of_isCosmologicalWaveSolBefore hsol
  let φ : ℝ → ℝ → ℝ := fun τ ξ ↦ (t - τ) * (ξ - τ - X₀)
  have hφ_cont : ContinuousOn (uncurry φ) (Ico 0 T ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).mul
      ((continuousOn_snd.sub continuousOn_fst).sub continuousOn_const)
  have hQ_cont : ContinuousOn
      (fun τ ↦ ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * (deriv (u τ) ξ) ^ 2) (Ico 0 T) :=
    continuousOn_moving_intervalIntegral (F := fun τ ξ ↦ φ τ ξ * (deriv (u τ) ξ) ^ 2)
      ((hφ_cont.mul (hux_cont.pow 2)).congr fun _ _ ↦ rfl)
      (continuous_id.add continuous_const) (continuous_id.add continuous_const)
  have hF_cont : ContinuousOn
      (fun τ ↦ ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * deriv (u τ) ξ) (Ico 0 T) :=
    continuousOn_moving_intervalIntegral (F := fun τ ξ ↦ φ τ ξ * deriv (u τ) ξ)
      ((hφ_cont.mul hux_cont).congr fun _ _ ↦ rfl)
      (continuous_id.add continuous_const) (continuous_id.add continuous_const)
  have hJ_cont : ContinuousOn
      (fun τ ↦ ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ) (Ico 0 T) :=
    continuousOn_moving_intervalIntegral hφ_cont
      (continuous_id.add continuous_const) (continuous_id.add continuous_const)
  let Q₁ : ℝ := ∫ τ in X₁..t, ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * (deriv (u τ) ξ) ^ 2
  let F₁ : ℝ := ∫ τ in X₁..t, ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * deriv (u τ) ξ
  let J₁ : ℝ := ∫ τ in X₁..t, ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ
  have hF₁_eq : F₁ = -mTypeFunctional u X₀ X t :=
    weighted_deriv_integral_eq_neg_mTypeFunctional hX₀ hX hf_supp hg_supp hsol ht_Ico
  have hJ₁_eq : J₁ = X₁ ^ 2 * (t - X₁) ^ 2 := weight_double_integral_eq
  have hJ₁_pos : 0 < J₁ := by
    rw [hJ₁_eq]; exact mul_pos (sq_pos_of_pos hX₁_pos) (sq_pos_of_pos (sub_pos.2 ht_gt))
  let μ : ℝ := -F₁ / J₁
  have hquad_nn : 0 ≤ Q₁ + 2 * μ * F₁ + μ ^ 2 * J₁ := by
    have hsub : Icc X₁ t ⊆ Ico 0 T := fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩
    have hQ_int := (hQ_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht_gt.le
    have hF_int := (hF_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht_gt.le
    have hJ_int := (hJ_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht_gt.le
    have hlin : Q₁ + 2 * μ * F₁ + μ ^ 2 * J₁ =
        ∫ τ in X₁..t, ((∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * (deriv (u τ) ξ) ^ 2) +
          2 * μ * (∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * deriv (u τ) ξ) +
          μ ^ 2 * (∫ ξ in (τ + X₀)..(τ + X), φ τ ξ)) := by
      dsimp [Q₁, F₁, J₁]
      rw [integral_add (hQ_int.add (hF_int.const_mul (2 * μ))) (hJ_int.const_mul (μ ^ 2)),
        integral_add hQ_int (hF_int.const_mul (2 * μ)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hlin]
    refine integral_nonneg ht_gt.le fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Ico 0 T := ⟨by linarith [hτ.1], hτ.2.trans_lt ht.2⟩
    have huxτ : Continuous (deriv (u τ)) := continuousOn_univ.1 <|
      hux_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨hτ_mem, trivial⟩
    have hφτ : Continuous (φ τ) :=
      continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const)
    have h1 : IntervalIntegrable (fun ξ ↦ φ τ ξ * (deriv (u τ) ξ) ^ 2)
        volume (τ + X₀) (τ + X) :=
      ((hφτ.mul (huxτ.pow 2)).congr fun _ ↦ rfl).intervalIntegrable (μ := volume) (τ + X₀) (τ + X)
    have h2 : IntervalIntegrable (fun ξ ↦ φ τ ξ * deriv (u τ) ξ)
        volume (τ + X₀) (τ + X) :=
      ((hφτ.mul huxτ).congr fun _ ↦ rfl).intervalIntegrable (μ := volume) (τ + X₀) (τ + X)
    have h3 := hφτ.intervalIntegrable (μ := volume) (τ + X₀) (τ + X)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← integral_add h1 (h2.const_mul (2 * μ)),
      ← integral_add (h1.add (h2.const_mul (2 * μ))) (h3.const_mul (μ ^ 2))]
    refine integral_nonneg (by linarith) fun ξ hξ ↦ ?_
    have hφ_nn : 0 ≤ φ τ ξ := mul_nonneg (by linarith [hτ.2]) (by linarith [hξ.1])
    have hsq_id : φ τ ξ * (deriv (u τ) ξ) ^ 2 + 2 * μ * (φ τ ξ * deriv (u τ) ξ) +
        μ ^ 2 * φ τ ξ = φ τ ξ * (deriv (u τ) ξ + μ) ^ 2 := by ring
    rw [hsq_id]
    exact mul_nonneg hφ_nn (sq_nonneg _)
  have hcs : (mTypeFunctional u X₀ X t) ^ 2 / J₁ ≤ Q₁ := by
    have hJ_ne : J₁ ≠ 0 := hJ₁_pos.ne'
    have hsimp : Q₁ + 2 * μ * F₁ + μ ^ 2 * J₁ = Q₁ - F₁ ^ 2 / J₁ := by
      dsimp [μ]; field_simp; ring
    have hF_sq : F₁ ^ 2 = (mTypeFunctional u X₀ X t) ^ 2 := by rw [hF₁_eq, neg_sq]
    rw [hsimp, hF_sq] at hquad_nn
    linarith
  have hQ₁_le_Q : Q₁ ≤ ∫ τ in (0 : ℝ)..t,
      ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * (deriv (u τ) ξ) ^ 2 := by
    have hsub0 : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have h0X₁ : 0 ≤ ∫ τ in (0 : ℝ)..X₁,
        ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * (deriv (u τ) ξ) ^ 2 := by
      refine integral_nonneg hX₁_pos.le fun τ hτ ↦ integral_nonneg (by linarith) fun ξ hξ ↦ ?_
      have hφ_nn : 0 ≤ φ τ ξ := mul_nonneg (by linarith [hτ.2, ht_gt]) (by linarith [hξ.1])
      exact mul_nonneg hφ_nn (sq_nonneg _)
    have hadj := integral_add_adjacent_intervals
      ((hQ_cont.mono (Icc_subset_Icc_right ht_gt.le |>.trans hsub0)).intervalIntegrable_of_Icc
        (μ := volume) hX₁_pos.le)
      ((hQ_cont.mono (Icc_subset_Icc_left hX₁_pos.le |>.trans hsub0)).intervalIntegrable_of_Icc
        (μ := volume) ht_gt.le)
    dsimp [Q₁]; linarith
  have hslice := le_waveNonlinearSlice_of_isCosmologicalWaveSolBefore hX₀ hX hsol ht_Ico
  have htX_pos : 0 < t + X := by linarith [hX₀, hX, hX₁_pos, ht_gt]
  have hG1_lb : (1 / (t + X)) * ((mTypeFunctional u X₀ X t) ^ 2 / J₁) ≤
      waveNonlinearSlice u X₀ X t :=
    (mul_le_mul_of_nonneg_left (hcs.trans hQ₁_le_Q) (by positivity)).trans hslice
  have hdecomp := edgeSliceIntegral_eq_eps_add_half_waveNonlinearSlice hX₀ hX hf_supp hg_supp
    hsol ht_Ico
  have hlhs_eq : (mTypeFunctional u X₀ X t) ^ 2 / (2 * X₁ ^ 2 * (t - X₁) ^ 2 * (t + X)) =
      (1 / 2) * ((1 / (t + X)) * ((mTypeFunctional u X₀ X t) ^ 2 / J₁)) := by
    rw [hJ₁_eq]; field_simp
  rw [hlhs_eq, hdecomp]
  linarith

end MovingSliceFunctional

/-! ### 2. Normalized ($\alpha = \beta = 1$) Finite-Time M-Type Blowup -/

section NormalizedMTypeBlowup

/-- **Strict finite-time M-type blowup bound for the normalized wave equation.** If $0 < X_0 < X$,
$(f, g)$ vanish for $|x| \ge X$, and $\varepsilon = \int_{X_0}^X \mathrm{edgeWaveMoment}\,f\,g\,X\,
\xi\,\mathrm{d}\xi > 0$, then every classical solution of $u_{tt} - u_{xx} = u_x^2$ on
$[0, T) \times \mathbb{R}$ satisfies $T < \mathrm{mTypeBlowupHorizon}\,X_0\,X\,\varepsilon$. -/
theorem lifespan_lt_mTypeBlowupHorizon
    {T X₀ X : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hε : 0 < ∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
    (hsol : IsCosmologicalWaveSolBefore 1 1 T f g u) :
    T < mTypeBlowupHorizon X₀ X (∫ ξ in X₀..X, edgeWaveMoment f g X ξ) := by
  by_cases hTX₁ : (X - X₀) / 2 < T
  · have hX₁_pos : 0 < (X - X₀) / 2 := by linarith
    refine lt_mTypeBlowupHorizon_of_second_order_ineq hX₀ hX hε hTX₁
      (mTypeFunctional_at_start u X₀ X) (by simp)
      (fun t ht ↦ (hasDerivAt_mTypeFunctional hsol hX hTX₁ ⟨hX₁_pos.trans_le ht.1, ht.2⟩).1)
      (fun t ht ↦ (hasDerivAt_mTypeFunctional hsol hX hTX₁ ⟨hX₁_pos.trans_le ht.1, ht.2⟩).2)
      (fun t ht ↦ ?_)
      (fun t ht ↦ quad_lower_bound_edgeSliceIntegral hX₀ hX hf_supp hg_supp hε.le hsol ht)
    have hdecomp := edgeSliceIntegral_eq_eps_add_half_waveNonlinearSlice hX₀ hX hf_supp hg_supp
      hsol ht
    have hslice := le_waveNonlinearSlice_of_isCosmologicalWaveSolBefore hX₀ hX hsol ht
    have hnn_lhs : 0 ≤ (1 / (t + X)) * ∫ τ in (0 : ℝ)..t, ∫ ξ in (τ + X₀)..(τ + X),
        (t - τ) * (ξ - τ - X₀) * (deriv (u τ) ξ) ^ 2 := by
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have htX_pos : 0 < t + X := by linarith
      refine mul_nonneg (by positivity) (integral_nonneg ht0 fun τ hτ ↦
        integral_nonneg (by linarith) fun ξ hξ ↦ ?_)
      exact mul_nonneg (mul_nonneg (by linarith [hτ.2]) (by linarith [hξ.1])) (sq_nonneg _)
    linarith
  · exact (not_lt.1 hTX₁).trans_lt (half_sub_lt_mTypeBlowupHorizon hX₀ hX hε)

/-- Non-strict lifespan upper bound corollary of `lifespan_lt_mTypeBlowupHorizon`. -/
theorem lifespan_le_mTypeBlowupHorizon
    {T X₀ X : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hε : 0 < ∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
    (hsol : IsCosmologicalWaveSolBefore 1 1 T f g u) :
    T ≤ mTypeBlowupHorizon X₀ X (∫ ξ in X₀..X, edgeWaveMoment f g X ξ) :=
  (lifespan_lt_mTypeBlowupHorizon hX₀ hX hf_supp hg_supp hε hsol).le

/-- **Non-existence of global forward-time solutions for the normalized wave equation.** Under
compact support in $[-X, X]$ and positive integrated `edgeWaveMoment` on $[X_0, X]$, no global
classical forward-time solution of $u_{tt} - u_{xx} = u_x^2$ exists. -/
theorem not_isGlobalCosmologicalWaveSol_normalized_of_pos_edgeWaveMoment
    {X₀ X : ℝ} {f g : ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hε : 0 < ∫ ξ in X₀..X, edgeWaveMoment f g X ξ) :
    ¬ ∃ u : ℝ → ℝ → ℝ, IsGlobalCosmologicalWaveSol 1 1 f g u := by
  rintro ⟨u, hu⟩
  let TStar := mTypeBlowupHorizon X₀ X (∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
  have hT_pos : 0 < TStar := mTypeBlowupHorizon_pos hX₀ hX hε
  exact lt_irrefl TStar (lifespan_lt_mTypeBlowupHorizon hX₀ hX hf_supp hg_supp hε
    (hu.toBefore hT_pos))

/-- **Finite local blowup time for cone-lifespan solutions of the normalized wave equation.** Under
compact support in $[-X, X]$ and positive integrated `edgeWaveMoment` on $[X_0, X]$, every
cone-lifespan classical solution on `lifespanDomain T` has a point $x \in \mathbb{R}$ where
$T(x) < \mathrm{mTypeBlowupHorizon}\,X_0\,X\,\varepsilon$. -/
theorem exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol
    {X₀ X : ℝ} {T f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hε : 0 < ∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
    (hcone : IsConeLifespanWaveSol 1 1 T f g u) :
    ∃ x : ℝ, T x < mTypeBlowupHorizon X₀ X (∫ ξ in X₀..X, edgeWaveMoment f g X ξ) := by
  by_contra! hge
  let TStar := mTypeBlowupHorizon X₀ X (∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
  have hT_pos : 0 < TStar := mTypeBlowupHorizon_pos hX₀ hX hε
  have hsol : IsCosmologicalWaveSolBefore 1 1 TStar f g u := hcone.toBefore_of_le hT_pos hge
  exact lt_irrefl TStar (lifespan_lt_mTypeBlowupHorizon hX₀ hX hf_supp hg_supp hε hsol)

/-- Non-strict local blowup-time corollary of
`exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol`. -/
theorem exists_le_mTypeBlowupHorizon_of_isConeLifespanWaveSol
    {X₀ X : ℝ} {T f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hε : 0 < ∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
    (hcone : IsConeLifespanWaveSol 1 1 T f g u) :
    ∃ x : ℝ, T x ≤ mTypeBlowupHorizon X₀ X (∫ ξ in X₀..X, edgeWaveMoment f g X ξ) :=
  let ⟨x, hx⟩ := exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol hX₀ hX hf_supp hg_supp
    hε hcone
  ⟨x, hx.le⟩

end NormalizedMTypeBlowup

/-! ### 3. General ($\alpha > 0, \beta > 0$) Rescaled M-Type Blowup and Boundary Arrival -/

section GeneralMTypeBlowup

/-- Speed-$\sqrt{\beta}$ edge-wave moment functional
$M_\beta(y) = \frac{1}{2} f(y) + \frac{1}{2\sqrt{\beta}} \int_y^Y g(\eta)\,\mathrm{d}\eta$
governing finite-time M-type blowup for $v_{tt} = \alpha v_y^2 + \beta v_{yy}$ ($\beta > 0$). -/
def generalEdgeWaveMoment (β : ℝ) (f g : ℝ → ℝ) (Y y : ℝ) : ℝ :=
  (1 / 2) * f y + (1 / (2 * Real.sqrt β)) * ∫ η in y..Y, g η

/-- Definitional formula for `generalEdgeWaveMoment`. -/
theorem generalEdgeWaveMoment_def (β : ℝ) (f g : ℝ → ℝ) (Y y : ℝ) :
    generalEdgeWaveMoment β f g Y y =
      (1 / 2) * f y + (1 / (2 * Real.sqrt β)) * ∫ η in y..Y, g η := by rfl

@[simp, grind =] theorem generalEdgeWaveMoment_apply (β : ℝ) (f g : ℝ → ℝ) (Y y : ℝ) :
    generalEdgeWaveMoment β f g Y y =
      (1 / 2) * f y + (1 / (2 * Real.sqrt β)) * ∫ η in y..Y, g η := by rfl

/-- At unit wave speed $\beta = 1$, `generalEdgeWaveMoment` reduces to `edgeWaveMoment`. -/
theorem generalEdgeWaveMoment_one (f g : ℝ → ℝ) (X x : ℝ) :
    generalEdgeWaveMoment 1 f g X x = edgeWaveMoment f g X x := by simp

private lemma integral_edgeWaveMoment_rescaled {α β Y₀ Y : ℝ} {f g : ℝ → ℝ} (hβ : 0 < β) :
    (∫ x in (Y₀ / Real.sqrt β)..(Y / Real.sqrt β),
        edgeWaveMoment (fun x ↦ (α / β) * f (Real.sqrt β * x))
          (fun x ↦ (α / β) * g (Real.sqrt β * x)) (Y / Real.sqrt β) x) =
      (α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hs : Real.sqrt β ≠ 0 := hs_pos.ne'
  have hpt : ∀ x : ℝ,
      edgeWaveMoment (fun x ↦ (α / β) * f (Real.sqrt β * x))
          (fun x ↦ (α / β) * g (Real.sqrt β * x)) (Y / Real.sqrt β) x =
        (α / β) * generalEdgeWaveMoment β f g Y (Real.sqrt β * x) := by
    intro x
    rw [edgeWaveMoment_def, generalEdgeWaveMoment_def, intervalIntegral.integral_const_mul,
      integral_comp_mul_left (fun y ↦ g y) hs, mul_div_cancel₀ Y hs, smul_eq_mul]
    field_simp
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_mul_left (fun y ↦ generalEdgeWaveMoment β f g Y y) hs,
    mul_div_cancel₀ Y₀ hs, mul_div_cancel₀ Y hs, smul_eq_mul]
  ring

private lemma rescaled_support_of_supp {β Y : ℝ} {h : ℝ → ℝ} (hβ : 0 < β)
    (hh : ∀ y, Y ≤ |y| → h y = 0) (α : ℝ) :
    ∀ x, Y / Real.sqrt β ≤ |x| → (α / β) * h (Real.sqrt β * x) = 0 := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  intro x hx
  have hy : Y ≤ |Real.sqrt β * x| := by
    rw [abs_mul, abs_of_pos hs_pos]
    exact (div_le_iff₀' hs_pos).1 hx
  rw [hh _ hy, mul_zero]

/-- **Strict finite-time M-type blowup bound for all $\alpha > 0$ and $\beta > 0$.** Even
arbitrarily large $\beta > 0$ only shifts the blowup horizon rather than regularizing
$v_{tt} = \alpha v_y^2 + \beta v_{yy}$: if $0 < Y_0 < Y$, $(f, g)$ vanish for $|y| \ge Y$, and
$I = \int_{Y_0}^Y \mathrm{generalEdgeWaveMoment}\,\beta\,f\,g\,Y\,y\,\mathrm{d}y > 0$, then every
classical slab solution on $[0, T) \times \mathbb{R}$ satisfies
$$T < \mathrm{mTypeBlowupHorizon}\,(Y_0 / \sqrt{\beta})\,(Y / \sqrt{\beta})\,
  \Bigl(\frac{\alpha}{\beta \sqrt{\beta}}\, I\Bigr).$$ -/
theorem lifespan_lt_mTypeBlowupHorizon_general
    {α β T Y₀ Y : ℝ} {f g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hY₀ : 0 < Y₀) (hY : Y₀ < Y)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    (hI : 0 < ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
    (hsol : IsCosmologicalWaveSolBefore α β T f g v) :
    T < mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
      ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hX₀ : 0 < Y₀ / Real.sqrt β := div_pos hY₀ hs_pos
  have hX : Y₀ / Real.sqrt β < Y / Real.sqrt β := div_lt_div_of_pos_right hY hs_pos
  have hsol_norm := (isCosmologicalWaveSolBefore_rescale_iff hα hβ).2 hsol
  have hε : 0 < ∫ x in (Y₀ / Real.sqrt β)..(Y / Real.sqrt β),
      edgeWaveMoment (fun x ↦ (α / β) * f (Real.sqrt β * x))
        (fun x ↦ (α / β) * g (Real.sqrt β * x)) (Y / Real.sqrt β) x := by
    rw [integral_edgeWaveMoment_rescaled hβ]; positivity
  have hlt := lifespan_lt_mTypeBlowupHorizon hX₀ hX
    (rescaled_support_of_supp hβ hf_supp α) (rescaled_support_of_supp hβ hg_supp α) hε hsol_norm
  rwa [integral_edgeWaveMoment_rescaled hβ] at hlt

/-- Non-strict lifespan upper bound corollary of `lifespan_lt_mTypeBlowupHorizon_general`. -/
theorem lifespan_le_mTypeBlowupHorizon_general
    {α β T Y₀ Y : ℝ} {f g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hY₀ : 0 < Y₀) (hY : Y₀ < Y)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    (hI : 0 < ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
    (hsol : IsCosmologicalWaveSolBefore α β T f g v) :
    T ≤ mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
      ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) :=
  (lifespan_lt_mTypeBlowupHorizon_general hα hβ hY₀ hY hf_supp hg_supp hI hsol).le

/-- **Non-existence of global forward-time solutions for all $\alpha > 0$ and $\beta > 0$.** Under
compact support in $[-Y, Y]$ and positive integrated `generalEdgeWaveMoment` on $[Y_0, Y]$, no
global classical forward-time solution of $v_{tt} = \alpha v_y^2 + \beta v_{yy}$ exists. -/
theorem not_isGlobalCosmologicalWaveSol_of_pos_generalEdgeWaveMoment
    {α β Y₀ Y : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hY₀ : 0 < Y₀) (hY : Y₀ < Y)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    (hI : 0 < ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) :
    ¬ ∃ v : ℝ → ℝ → ℝ, IsGlobalCosmologicalWaveSol α β f g v := by
  rintro ⟨v, hv⟩
  let TStar := mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
    ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hT_pos : 0 < TStar := mTypeBlowupHorizon_pos (div_pos hY₀ hs_pos)
    (div_lt_div_of_pos_right hY hs_pos) (by positivity)
  exact lt_irrefl TStar (lifespan_lt_mTypeBlowupHorizon_general hα hβ hY₀ hY hf_supp hg_supp hI
    (hv.toBefore hT_pos))

/-- **Finite local blowup time for cone-lifespan solutions for all $\alpha > 0$ and $\beta > 0$.**
Every cone-lifespan classical solution of $v_{tt} = \alpha v_y^2 + \beta v_{yy}$ has a point
$y \in \mathbb{R}$ where $T(y)$ lies strictly below the rescaled `mTypeBlowupHorizon`. -/
theorem exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol_general
    {α β Y₀ Y : ℝ} {T f g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hY₀ : 0 < Y₀) (hY : Y₀ < Y)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    (hI : 0 < ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
    (hcone : IsConeLifespanWaveSol α β T f g v) :
    ∃ y : ℝ, T y < mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
      ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hX₀ : 0 < Y₀ / Real.sqrt β := div_pos hY₀ hs_pos
  have hX : Y₀ / Real.sqrt β < Y / Real.sqrt β := div_lt_div_of_pos_right hY hs_pos
  have hcone_norm := (isConeLifespanWaveSol_rescale_iff hα hβ).2 hcone
  have hε : 0 < ∫ x in (Y₀ / Real.sqrt β)..(Y / Real.sqrt β),
      edgeWaveMoment (fun x ↦ (α / β) * f (Real.sqrt β * x))
        (fun x ↦ (α / β) * g (Real.sqrt β * x)) (Y / Real.sqrt β) x := by
    rw [integral_edgeWaveMoment_rescaled hβ]; positivity
  obtain ⟨x, hx⟩ := exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol hX₀ hX
    (rescaled_support_of_supp hβ hf_supp α) (rescaled_support_of_supp hβ hg_supp α) hε hcone_norm
  rw [integral_edgeWaveMoment_rescaled hβ] at hx
  exact ⟨Real.sqrt β * x, hx⟩

/-- Non-strict local blowup-time corollary of
`exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol_general`. -/
theorem exists_le_mTypeBlowupHorizon_of_isConeLifespanWaveSol_general
    {α β Y₀ Y : ℝ} {T f g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hY₀ : 0 < Y₀) (hY : Y₀ < Y)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    (hI : 0 < ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
    (hcone : IsConeLifespanWaveSol α β T f g v) :
    ∃ y : ℝ, T y ≤ mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
      ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) :=
  let ⟨y, hy⟩ := exists_lt_mTypeBlowupHorizon_of_isConeLifespanWaveSol_general hα hβ hY₀ hY
    hf_supp hg_supp hI hcone
  ⟨y, hy.le⟩

/-- **Speed-$\sqrt{\beta}$ finite speed of propagation.** For $\alpha > 0$, $\beta > 0$, and initial
data $(f, g)$ supported in $[-Y, Y]$, every classical slab solution $v$ of
$v_{tt} = \alpha v_y^2 + \beta v_{yy}$ vanishes whenever $|y| \ge \sqrt{\beta}\, t + Y$. -/
theorem eq_zero_outside_wave_cone_general
    {α β T Y : ℝ} {f g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hsol : IsCosmologicalWaveSolBefore α β T f g v)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) {y : ℝ} (hy : Real.sqrt β * t + Y ≤ |y|) :
    v t y = 0 := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hs : Real.sqrt β ≠ 0 := hs_pos.ne'
  have hsol_norm := (isCosmologicalWaveSolBefore_rescale_iff hα hβ).2 hsol
  have hx : t + Y / Real.sqrt β ≤ |y / Real.sqrt β| := by
    rw [abs_div, abs_of_pos hs_pos]
    refine (le_div_iff₀' hs_pos).2 ?_
    calc Real.sqrt β * (t + Y / Real.sqrt β)
        = Real.sqrt β * t + Real.sqrt β * (Y / Real.sqrt β) := mul_add _ _ _
      _ = Real.sqrt β * t + Y := by rw [mul_div_cancel₀ Y hs]
      _ ≤ |y| := hy
  have hu_zero := (eq_zero_and_deriv_eq_zero_of_isCosmologicalWaveSolBefore hsol_norm
    (rescaled_support_of_supp hβ hf_supp α) (rescaled_support_of_supp hβ hg_supp α) ht hx).1
  rw [rescaleCosmologicalWave_apply, mul_div_cancel₀ y hs] at hu_zero
  exact (mul_eq_zero.1 hu_zero).resolve_left (div_ne_zero hα.ne' hβ.ne')

/-- **Boundary-vanishing before wave arrival on $[-\pi, \pi]$.** For $\alpha > 0$, $\beta > 0$, and
initial data $(f, g)$ supported in $[-Y, Y]$, any classical slab solution $v$ on
$[0, T) \times \mathbb{R}$ satisfies $v(t, \pi) = 0$ and $v(t, -\pi) = 0$ for all $t \in [0, T)$
with $t \le (\pi - Y) / \sqrt{\beta}$. -/
theorem eq_zero_at_periodic_boundary_before_arrival
    {α β T Y : ℝ} {f g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hsol : IsCosmologicalWaveSolBefore α β T f g v)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) (ht_arr : t ≤ (Real.pi - Y) / Real.sqrt β) :
    v t Real.pi = 0 ∧ v t (-Real.pi) = 0 := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hcone : Real.sqrt β * t + Y ≤ Real.pi := by
    have := (le_div_iff₀' hs_pos).1 ht_arr; linarith
  have hπ_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨eq_zero_outside_wave_cone_general hα hβ hsol hf_supp hg_supp ht
    (by rwa [abs_of_pos hπ_pos]),
    eq_zero_outside_wave_cone_general hα hβ hsol hf_supp hg_supp ht
      (by rwa [abs_neg, abs_of_pos hπ_pos])⟩

end GeneralMTypeBlowup

/-! ### 4. Unified $(\alpha > 0, \beta \ge 0)$ Blowup and Intended-Domain Witnesses -/

section IntendedDomainWitnesses

/-- **Concrete $C_c^\infty((-1, 1))$ M-type blowup for all $\alpha > 0$ and $\beta > 0$.** The
smooth compactly supported positive Gaussian-cutoff initial velocity `compactGaussianBump` satisfies
all hypotheses of the M-type blowup theorem on $(1/8, 1)$ (including pointwise nonnegativity of
`generalEdgeWaveMoment` and strictly positive slice integral), so no global classical solution
exists for any $\alpha > 0$ and $\beta > 0$. -/
theorem not_isGlobalCosmologicalWaveSol_compactGaussianBump
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∀ y ∈ Ioo (1 / 8 : ℝ) 1, 0 ≤ generalEdgeWaveMoment β 0 compactGaussianBump 1 y) ∧
      (0 < ∫ y in (1 / 8 : ℝ)..1, generalEdgeWaveMoment β 0 compactGaussianBump 1 y) ∧
      ¬ ∃ v : ℝ → ℝ → ℝ, IsGlobalCosmologicalWaveSol α β 0 compactGaussianBump v := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hrel : ∀ y : ℝ, generalEdgeWaveMoment β 0 compactGaussianBump 1 y =
      (1 / Real.sqrt β) * edgeWaveMoment 0 compactGaussianBump 1 y := by
    intro y
    rw [generalEdgeWaveMoment_def, edgeWaveMoment_def]
    simp only [Pi.zero_apply, mul_zero, zero_add]
    ring
  have hnn : ∀ y ∈ Ioo (1 / 8 : ℝ) 1,
      0 ≤ generalEdgeWaveMoment β 0 compactGaussianBump 1 y := fun y hy ↦ by
    rw [hrel y]
    exact mul_nonneg (by positivity) (edgeWaveMoment_zero_compactGaussianBump_nonneg y hy)
  have hpos : 0 < ∫ y in (1 / 8 : ℝ)..1, generalEdgeWaveMoment β 0 compactGaussianBump 1 y := by
    simp_rw [hrel]
    rw [intervalIntegral.integral_const_mul]
    exact mul_pos (by positivity) integral_edgeWaveMoment_zero_compactGaussianBump_pos
  exact ⟨hnn, hpos, not_isGlobalCosmologicalWaveSol_of_pos_generalEdgeWaveMoment hα hβ
    (by norm_num) (by norm_num) (fun _ _ ↦ rfl) compactGaussianBump_eq_zero_of_one_le_abs hpos⟩

/-- **Unified finite-time blowup across all $\alpha > 0$ and $\beta \ge 0$ on a fixed
$C_c^\infty((-1, 1))$ initial perturbation.** For $(f, g) = (0, \mathrm{compactGaussianBump})$, no
global $C^3$ classical solution of $v_{tt} = \alpha v_x^2 + \beta v_{xx}$ exists for any
$\alpha > 0$ and any $\beta \ge 0$ (combining turning-point V-type curvature blowup at $\beta = 0$
with M-type characteristic-slice blowup for all $\beta > 0$). -/
theorem not_isGlobalCosmologicalWaveSol_compactGaussianBump_all_nonneg_beta
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ¬ ∃ v : ℝ → ℝ → ℝ,
      IsGlobalCosmologicalWaveSol α β 0 compactGaussianBump v ∧
        ContDiffOn ℝ 3 (uncurry v) (Ici 0 ×ˢ univ) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hf' : deriv (0 : ℝ → ℝ) 0 = 0 := by simp
    have hg'' : deriv (deriv compactGaussianBump) 0 < 0 := by
      rw [deriv_deriv_compactGaussianBump_zero]; norm_num
    exact (curvature_turning_and_blowup_of_neg_vel_ne_zero hα hf'
      deriv_compactGaussianBump_zero hg'' vTypeEnergy_zero_compactGaussianBump_ne_zero).2.2.2.1
  · rintro ⟨v, hv, _⟩
    exact (not_isGlobalCosmologicalWaveSol_compactGaussianBump hα hβ_pos).2.2 ⟨v, hv⟩

/-- **Concrete $C_c^\infty((-1, 1))$ V-type blowup and scaling witness.** For the negative
Gaussian-cutoff initial velocity $g(x) = -\mathrm{compactGaussianBump}(x)$ and $f = 0$, every $C^3$
classical solution of $u_{tt} = \alpha u_x^2$ ($\alpha > 0$) has lifespan bounded by
$\mathrm{vTypeScalingConst} / (\alpha^{1/3} \cdot 2^{1/3})$, and no global $C^3$ solution exists. -/
theorem vType_blowup_neg_compactGaussianBump {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ ∞ (fun x ↦ -compactGaussianBump x) ∧
      (∀ x, 1 ≤ |x| → -compactGaussianBump x = 0) ∧
      (∀ T u, IsCosmologicalWaveSolBefore α 0 T 0 (fun x ↦ -compactGaussianBump x) u →
        ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) →
        T ≤ vTypeScalingConst / (α ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3))) ∧
      ¬ ∃ u : ℝ → ℝ → ℝ,
        IsGlobalCosmologicalWaveSol α 0 0 (fun x ↦ -compactGaussianBump x) u ∧
          ContDiffOn ℝ 3 (uncurry u) (Ici 0 ×ˢ univ) := by
  have hf' : deriv (0 : ℝ → ℝ) 0 = 0 := by simp
  have hf'' : deriv (deriv (0 : ℝ → ℝ)) 0 = 0 := by simp
  have hg'' : 0 < deriv (deriv fun x ↦ -compactGaussianBump x) 0 := by
    rw [deriv_deriv_neg_compactGaussianBump_zero]; norm_num
  have hscal := lifespan_le_scaling_of_zero_disp_curvature hα hf'
    deriv_neg_compactGaussianBump_zero hf'' hg''
  rw [deriv_deriv_neg_compactGaussianBump_zero] at hscal
  exact ⟨contDiff_compactGaussianBump.neg,
    fun x hx ↦ neg_eq_zero.2 (compactGaussianBump_eq_zero_of_one_le_abs x hx),
    hscal.1, hscal.2.1⟩

/-- Smooth compactly supported two-peak cosmological initial velocity
$g(x) = -\mathrm{compactGaussianBump}(x) - \frac{1}{2}\mathrm{compactGaussianBump}(x - 4)$
exhibiting two well-separated local minima at $x = 0$ and $x = 4$ with distinct positive curvatures
$g''(0) = 2 > 1 = g''(4) > 0$. -/
def twoPeakCosmologicalVel (x : ℝ) : ℝ :=
  -compactGaussianBump x - (1 / 2) * compactGaussianBump (x - 4)

/-- Definitional formula for `twoPeakCosmologicalVel`. -/
theorem twoPeakCosmologicalVel_def (x : ℝ) :
    twoPeakCosmologicalVel x =
      -compactGaussianBump x - (1 / 2) * compactGaussianBump (x - 4) := by rfl

/-- `twoPeakCosmologicalVel` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_twoPeakCosmologicalVel : ContDiff ℝ ∞ twoPeakCosmologicalVel :=
  contDiff_compactGaussianBump.neg.sub
    (contDiff_const.mul (contDiff_compactGaussianBump.comp (contDiff_id.sub contDiff_const)))

/-- `twoPeakCosmologicalVel` is compactly supported in $(-5, 5)$. -/
theorem twoPeakCosmologicalVel_eq_zero_of_five_le_abs (x : ℝ) (hx : 5 ≤ |x|) :
    twoPeakCosmologicalVel x = 0 := by
  have hx1 : 1 ≤ |x| := by linarith
  have hx4 : 1 ≤ |x - 4| := by
    have htri : |x| - |4| ≤ |x - 4| := abs_sub_abs_le_abs_sub x 4
    norm_num at htri
    linarith
  rw [twoPeakCosmologicalVel_def, compactGaussianBump_eq_zero_of_one_le_abs x hx1,
    compactGaussianBump_eq_zero_of_one_le_abs (x - 4) hx4]
  ring

/-- **Multi-extrema intended-domain non-vacuity witness.** On the two-point critical set
$S = \{0, 4\}$, `twoPeakCosmologicalVel` satisfies $g'(0) = g'(4) = 0$, $g''(0) = 2$, and
$g''(4) = 1$, so the sharper critical point $x_0 = 0$ strictly dominates $x = 4$ and bounds the
lifespan of every $C^3$ solution of $u_{tt} = \alpha u_x^2$ by
$\mathrm{vTypeScalingConst} / (2 \alpha)^{1/3} < \mathrm{vTypeBlowupTime}\,\alpha\,0\,1$. -/
theorem multi_extrema_blowup_twoPeakCosmologicalVel {α : ℝ} (hα : 0 < α) :
    deriv twoPeakCosmologicalVel 0 = 0 ∧
      deriv twoPeakCosmologicalVel 4 = 0 ∧
      deriv (deriv twoPeakCosmologicalVel) 0 = 2 ∧
      deriv (deriv twoPeakCosmologicalVel) 4 = 1 ∧
      vTypeScalingConst / (2 * α) ^ ((1 : ℝ) / 3) < vTypeBlowupTime α 0 1 ∧
      (∀ T u, IsCosmologicalWaveSolBefore α 0 T 0 twoPeakCosmologicalVel u →
        ContDiffOn ℝ 3 (uncurry u) (Ico 0 T ×ˢ univ) →
        T ≤ vTypeScalingConst / (2 * α) ^ ((1 : ℝ) / 3)) ∧
      ¬ ∃ u : ℝ → ℝ → ℝ,
        IsGlobalCosmologicalWaveSol α 0 0 twoPeakCosmologicalVel u ∧
          ContDiffOn ℝ 3 (uncurry u) (Ici 0 ×ˢ univ) := by
  have heq0 : twoPeakCosmologicalVel =ᶠ[𝓝 0] fun x ↦ -compactGaussianBump x := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      (by norm_num : |(0 : ℝ)| < 1)] with x (hx : |x| < 1)
    have hx4 : 1 ≤ |x - 4| := by
      rcases abs_lt.1 hx with ⟨h1, h2⟩
      rw [abs_of_neg (by linarith)]; linarith
    rw [twoPeakCosmologicalVel_def, compactGaussianBump_eq_zero_of_one_le_abs (x - 4) hx4]
    ring
  have heq4 : twoPeakCosmologicalVel =ᶠ[𝓝 4]
      fun x ↦ -(1 / 2 : ℝ) * compactGaussianBump (x - 4) := by
    filter_upwards [(isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).mem_nhds (by norm_num : |(4 : ℝ) - 4| < 1)] with x (hx : |x - 4| < 1)
    have hx1 : 1 ≤ |x| := by
      rcases abs_lt.1 hx with ⟨h1, _⟩
      rw [abs_of_pos (by linarith)]; linarith
    rw [twoPeakCosmologicalVel_def, compactGaussianBump_eq_zero_of_one_le_abs x hx1]
    ring
  have hd0 : deriv twoPeakCosmologicalVel 0 = 0 :=
    heq0.deriv_eq.trans deriv_neg_compactGaussianBump_zero
  have hdd0 : deriv (deriv twoPeakCosmologicalVel) 0 = 2 :=
    heq0.deriv.deriv_eq.trans deriv_deriv_neg_compactGaussianBump_zero
  have hd_shift1 : deriv (fun x : ℝ ↦ -(1 / 2 : ℝ) * compactGaussianBump (x - 4)) =
      fun x ↦ -(1 / 2 : ℝ) * deriv compactGaussianBump (x - 4) := by
    ext x; rw [deriv_const_mul_field, deriv_comp_sub_const]
  have hd4 : deriv twoPeakCosmologicalVel 4 = 0 := by
    rw [heq4.deriv_eq, hd_shift1]; simp [deriv_compactGaussianBump_zero]
  have hdd4 : deriv (deriv twoPeakCosmologicalVel) 4 = 1 := by
    rw [heq4.deriv.deriv_eq, hd_shift1, deriv_const_mul_field, deriv_comp_sub_const]
    norm_num [deriv_deriv_compactGaussianBump_zero]
  let S : Set ℝ := {0, 4}
  have hcrit : ∀ x ∈ S, deriv twoPeakCosmologicalVel x = 0 := by
    rintro x (rfl | rfl); exacts [hd0, hd4]
  have hmax : ∀ x ∈ S, α * deriv (deriv twoPeakCosmologicalVel) x ≤
      α * deriv (deriv twoPeakCosmologicalVel) 0 := by
    rintro x (rfl | rfl)
    · exact le_rfl
    · rw [hdd0, hdd4]; linarith
  have hdom := lifespan_le_of_max_critical_point (S := S) (x₀ := 0) hα (by simp [S]) hcrit
    (by rw [hdd0]; norm_num) hmax
  rw [hdd0, mul_comm α 2] at hdom
  have hlt_t4 : vTypeScalingConst / (2 * α) ^ ((1 : ℝ) / 3) < vTypeBlowupTime α 0 1 := by
    rw [vTypeBlowupTime_zero_left_eq_scaling hα one_pos, Real.one_rpow, mul_one]
    have hpow_lt : α ^ ((1 : ℝ) / 3) < (2 * α) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hα.le (by linarith) (by norm_num)
    exact div_lt_div_of_pos_left vTypeScalingConst_pos (Real.rpow_pos_of_pos hα _) hpow_lt
  exact ⟨hd0, hd4, hdd0, hdd4, hlt_t4, hdom.1, hdom.2.2⟩

/-- **Quadratic attainment witness for finite-time curvature blowup (`g₂ > 0`).** For $\alpha > 0$,
$g_2 > 0$, and arbitrary $f_0, g_0, f_2 \in \mathbb{R}$, there exists a $C^\infty$ classical
solution $u(t, x) = f_0 + g_0 t + \frac{1}{2} B(t) x^2$ of
$\partial_t^2 u = \alpha (\partial_x u)^2$ on $[0, t_+) \times \mathbb{R}$
($t_+ = \mathrm{vTypeBlowupTime}\,\alpha\,f_2\,g_2$) attaining initial data
$f(x) = f_0 + \frac{1}{2} f_2 x^2$, $g(x) = g_0 + \frac{1}{2} g_2 x^2$ and diverging as
$\partial_x^2 u(t, 0) \to +\infty$ as $t \to t_+^-$. -/
theorem exists_quadratic_blowup_sol_of_pos_vel {α f₀ g₀ f₂ g₂ : ℝ} (hα : 0 < α) (hg₂ : 0 < g₂) :
    let tₚ := vTypeBlowupTime α f₂ g₂
    ∃ u : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (uncurry u) (Ico 0 tₚ ×ˢ univ) ∧
        IsCosmologicalWaveSolBefore α 0 tₚ
          (fun x ↦ f₀ + (1 / 2) * f₂ * x ^ 2) (fun x ↦ g₀ + (1 / 2) * g₂ * x ^ 2) u ∧
        Tendsto (fun t ↦ deriv (deriv (u t)) 0) (𝓝[<] tₚ) atTop := by
  intro tₚ
  have htₚ_pos : 0 < tₚ := vTypeBlowupTime_pos hα (Or.inl hg₂.ne')
  obtain ⟨δ, hδ, B, hB_smooth, hB0, hBd0, hB_ode, _, hB_top⟩ :=
    exists_smooth_curvature_pos_vel hα hg₂
  let u : ℝ → ℝ → ℝ := fun t x ↦ f₀ + g₀ * t + (1 / 2) * B t * x ^ 2
  obtain ⟨hu_smooth, hsol, hcurv⟩ := isCosmologicalWaveSolBefore_quadratic_profile
    (f₀ := f₀) (g₀ := g₀) htₚ_pos hδ hB_smooth hB0 hBd0 hB_ode
  exact ⟨u, hu_smooth, hsol, (funext hcurv) ▸ hB_top⟩

/-- **Quadratic attainment witness for turning and finite-time curvature blowup (`g₂ < 0`,
`c ≠ 0`).** For $\alpha > 0$, $g_2 < 0$, and $c = \mathrm{vTypeEnergy}\,\alpha\,f_2\,g_2 \ne 0$,
there exists a $C^\infty$ classical solution $u(t, x) = f_0 + g_0 t + \frac{1}{2} B(t) x^2$ of
$\partial_t^2 u = \alpha (\partial_x u)^2$ on $[0, t_- + t_+) \times \mathbb{R}$ attaining
$f(x) = f_0 + \frac{1}{2} f_2 x^2$ and $g(x) = g_0 + \frac{1}{2} g_2 x^2$, reaching the turning
curvature $\partial_x^2 u(t_-, 0) = b_*$ with $\partial_t \partial_x^2 u(t_-, 0) = 0$ at $t_-$,
and diverging as $\partial_x^2 u(t, 0) \to +\infty$ as $t \to (t_- + t_+)^-$. -/
theorem exists_quadratic_turning_and_blowup_sol_of_neg_vel_ne_zero
    {α f₀ g₀ f₂ g₂ : ℝ} (hα : 0 < α) (hg₂ : g₂ < 0) (hc : vTypeEnergy α f₂ g₂ ≠ 0) :
    let bStar := vTypeTurningCurvature α (vTypeEnergy α f₂ g₂)
    let tₘ := vTypeTurningTime α f₂ g₂
    let tₚ := vTypeBlowupTime α bStar 0
    ∃ u : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (uncurry u) (Ico 0 (tₘ + tₚ) ×ˢ univ) ∧
        IsCosmologicalWaveSolBefore α 0 (tₘ + tₚ)
          (fun x ↦ f₀ + (1 / 2) * f₂ * x ^ 2) (fun x ↦ g₀ + (1 / 2) * g₂ * x ^ 2) u ∧
        deriv (deriv (u tₘ)) 0 = bStar ∧
        HasDerivAt (fun t ↦ deriv (deriv (u t)) 0) 0 tₘ ∧
        Tendsto (fun t ↦ deriv (deriv (u t)) 0) (𝓝[<] (tₘ + tₚ)) atTop := by
  intro bStar tₘ tₚ
  have htₘ_pos : 0 < tₘ := vTypeTurningTime_pos hα hg₂ hc
  have hb_ne : bStar ≠ 0 := fun h0 ↦ hc ((vTypeTurningCurvature_eq_zero_iff hα.ne').1 h0)
  have htₚ_pos : 0 < tₚ := vTypeBlowupTime_pos hα (Or.inr hb_ne)
  obtain ⟨δ, hδ, B, hB_smooth, hB0, hBd0, hB_ode, _, hBtₘ, hBdtₘ, _, hB_top⟩ :=
    exists_smooth_curvature_neg_vel_ne_zero hα hg₂ hc
  let u : ℝ → ℝ → ℝ := fun t x ↦ f₀ + g₀ * t + (1 / 2) * B t * x ^ 2
  obtain ⟨hu_smooth, hsol, hcurv⟩ := isCosmologicalWaveSolBefore_quadratic_profile
    (f₀ := f₀) (g₀ := g₀) (add_pos htₘ_pos htₚ_pos) hδ hB_smooth hB0 hBd0 hB_ode
  have hcurv_eq : (fun t ↦ deriv (deriv (u t)) 0) = B := funext hcurv
  exact ⟨u, hu_smooth, hsol, hcurv tₘ ▸ hBtₘ, hcurv_eq ▸ hBdtₘ, hcurv_eq ▸ hB_top⟩

/-- **Quadratic attainment witness for finite-time curvature blowup (`g₂ = 0`, `f₂ ≠ 0`).** For
$\alpha > 0$, $f_2 \ne 0$, and arbitrary $f_0, g_0 \in \mathbb{R}$, there exists a $C^\infty$
classical solution $u(t, x) = f_0 + g_0 t + \frac{1}{2} B(t) x^2$ of
$\partial_t^2 u = \alpha (\partial_x u)^2$ on $[0, t_+) \times \mathbb{R}$
($t_+ = \mathrm{vTypeBlowupTime}\,\alpha\,f_2\,0$) attaining initial data
$f(x) = f_0 + \frac{1}{2} f_2 x^2$, $g(x) = g_0$ and diverging as
$\partial_x^2 u(t, 0) \to +\infty$ as $t \to t_+^-$. -/
theorem exists_quadratic_blowup_sol_of_zero_vel {α f₀ g₀ f₂ : ℝ} (hα : 0 < α) (hf₂ : f₂ ≠ 0) :
    let tₚ := vTypeBlowupTime α f₂ 0
    ∃ u : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (uncurry u) (Ico 0 tₚ ×ˢ univ) ∧
        IsCosmologicalWaveSolBefore α 0 tₚ
          (fun x ↦ f₀ + (1 / 2) * f₂ * x ^ 2) (fun _ ↦ g₀) u ∧
        Tendsto (fun t ↦ deriv (deriv (u t)) 0) (𝓝[<] tₚ) atTop := by
  intro tₚ
  have htₚ_pos : 0 < tₚ := vTypeBlowupTime_pos hα (Or.inr hf₂)
  obtain ⟨B, hB_smooth, hB0, hBd0, hB_ode, _, _, hB_top⟩ :=
    exists_smooth_curvature_zero_vel hα hf₂
  let u : ℝ → ℝ → ℝ := fun t x ↦ f₀ + g₀ * t + (1 / 2) * B t * x ^ 2
  obtain ⟨hu_smooth, hsol, hcurv⟩ := isCosmologicalWaveSolBefore_quadratic_profile
    (f₀ := f₀) (g₀ := g₀) htₚ_pos htₚ_pos hB_smooth hB0 hBd0 hB_ode
  have hg_eq : (fun x : ℝ ↦ g₀ + (1 / 2) * (0 : ℝ) * x ^ 2) = fun _ ↦ g₀ := by ext x; ring
  rw [hg_eq] at hsol
  exact ⟨u, hu_smooth, hsol, (funext hcurv) ▸ hB_top⟩

end IntendedDomainWitnesses

end Papers.arxiv_2205_01055
