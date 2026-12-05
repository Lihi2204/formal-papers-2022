module

/- Source paper attribution (adapted work):
   Title: Mathematical analysis and numerical simulation of the Guyer–Krumhansl heat equation
   Creators: A. J. A. Ramos, R. Kovács, M. M. Freitas, and D. S. Almeida Júnior
   Source: arXiv:2207.05716 (2022-07-12), https://arxiv.org/abs/2207.05716
   Copyright: Copyright © 2022 A. J. A. Ramos, R. Kovács, M. M. Freitas, D. S. Almeida Júnior
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import Papers.arxiv_2207_05716.WellPosedness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Uniform Exponential Stabilization and the Fourier Limit

Formalization of Section 4 of A. J. A. Ramos, R. Kovács, M. M. Freitas, and D. S. Almeida Júnior,
*Mathematical analysis and numerical simulation of the Guyer–Krumhansl heat equation*
(`arXiv:2207.05716`, `2022-07-12`):

1. **Tail-primitive multiplier identity and boundary term `C_T(t)`**:
   proof of –, conservation of the total thermal content
   `∫_0^l T(x, t) dx` along every semigroup orbit, and continuity/uniform `L^∞` boundedness of
   `C_T(t) = (μ² q_x(0, t) - k T(0, t)) ∫_0^l T(s, t) ds` via the explicit 1D Sobolev embedding
   `H¹(0, l) ↪ C([0, l])`.
2. **Lyapunov functional `ℒ(t)` (–)**:
   exact derivative identity `(d/dt) F(t) = -k ‖T‖² + (τ_q / (ρ c)) ‖q‖² - C_T(t)` (repaired sign
   for the boundary term), two-sided equivalence `(l² + μ²) E(t) ≤ ℒ(t) ≤ (3 l² + 3 μ² +
   2 τ_q k / (ρ c)) E(t)`, and differential inequality `(d/dt) ℒ(t) ≤ -ω ℒ(t) + |C_T(t)|`.
3. **Theorem **:
   uniform exponential decay with respect to `(τ_q, μ²) → (0, 0)` for `(i)` general initial data
   `T₀ ∉ L_*²(0, l)` and `(ii)` zero-mean initial data `T₀ ∈ L_*²(0, l)`.

## Main declarations

* `Papers.arxiv_2207_05716.meanIntegral_gkOrbit_eq`,
  `Papers.arxiv_2207_05716.gkBoundaryTerm`,
  `Papers.arxiv_2207_05716.continuousOn_gkBoundaryTerm`,
  `Papers.arxiv_2207_05716.bddAbove_abs_gkBoundaryTerm`,
  `Papers.arxiv_2207_05716.gkBoundaryTermSup`,
  `Papers.arxiv_2207_05716.gkBoundaryTermSup_le`,
  `Papers.arxiv_2207_05716.gkBoundaryTermSup_uniform_bound_muSq`.
* `Papers.arxiv_2207_05716.gkLyapunovF`, `Papers.arxiv_2207_05716.gkLyapunov`,
  `Papers.arxiv_2207_05716.gkLyapunov_lower`, `Papers.arxiv_2207_05716.gkLyapunov_upper`,
  `Papers.arxiv_2207_05716.hasDerivWithinAt_gkLyapunovF`.
* `Papers.arxiv_2207_05716.gkStabilizationM0`, `Papers.arxiv_2207_05716.gkStabilizationM1`,
  `Papers.arxiv_2207_05716.gkStabilizationOmega`,
  `Papers.arxiv_2207_05716.gk_uniform_exponential_decay`,
  `Papers.arxiv_2207_05716.gk_uniform_exponential_decay_zeroMean`,
  `Papers.arxiv_2207_05716.gk_stabilization_constants_tendsto_fourier`,
  `Papers.arxiv_2207_05716.exists_nondegenerate_gk_stabilization_witnesses`.

## Source correspondence

Anchored to `GK_model_V10.tex`:
* Section 4 (`lines 350–473`): Theorem , ,
  , , , , , ,
  , and .
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2207_05716

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasure_gkInterval_stab (l : ℝ) :
    IsFiniteMeasure (volume.restrict (gkInterval l : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 l

/-! ### 1. Tail Primitive Calculus, Thermal Conservation, and Boundary Term `C_T(t)` -/

/-- Exact integration-by-parts identity for the tail primitive of a gradient in `H₀¹(0, l)`:
`Φ(v_x) = -v` in `L²(0, l)` (using zero endpoint traces of `v ∈ H₀¹(0, l)`). -/
theorem tailPrimitiveValueCLM_gradientL {l : ℝ} (hl : 0 < l) (v : H10On l) :
    tailPrimitiveValueCLM hl (TauCeti.W1p0.gradientL v) = -TauCeti.W1p0.valueL v := by
  rw [tailPrimitiveValueCLM_apply]
  apply Lp.ext
  have htr : TauCeti.W1p.intervalTraceL hl (v : H1On l) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl v.2
  have hright :
      TauCeti.W1p.intervalRepresentativeL hl (v : H1On l) ⟨l, right_mem_Icc.mpr hl.le⟩ = 0 := by
    simpa [TauCeti.W1p.intervalTraceL_apply] using congrArg Prod.snd htr
  filter_upwards [value_tailPrimitive_ae hl (TauCeti.W1p0.gradientL v),
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hl (v : H1On l),
    Lp.coeFn_neg (TauCeti.W1p0.valueL v),
    ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxneg hxIoo
  have hxIcc : x ∈ Icc 0 l := Ioo_subset_Icc_self hxIoo
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hl (v : H1On l)
    ⟨x, hxIcc⟩ ⟨l, right_mem_Icc.mpr hl.le⟩
  rw [hright, zero_sub] at hftc
  rw [hx1, hxneg, Pi.neg_apply, TauCeti.W1p0.valueL_apply, hx2,
    projIcc_of_mem hl.le hxIcc, TauCeti.W1p0.gradientL_apply, hftc]

/-- Total thermal energy conservation for classical solutions:
`∫_0^l u_t(s, t) ds = 0` for `U ∈ D(𝒜)`. -/
theorem meanIntegralCLM_gkOperator_eq_zero {p : GKParams} (U : (gkOperator p).domain) :
    meanIntegralCLM p.l (gkOperator p U).temp = 0 := by
  rw [gkOperator_apply_temp, map_smul, meanIntegralCLM_apply]
  have h0 : ∫ x in (0 : ℝ)..p.l, TauCeti.W1p0.gradientL (gkDomainFlux U) x = 0 := by
    rw [TauCeti.W1p0.gradientL_apply]
    exact TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule p.l_pos.le
      (gkDomainFlux U).2
  rw [intervalIntegral.integral_of_le p.l_pos.le, integral_Ioc_eq_integral_Ioo] at h0
  rw [h0, smul_zero]

/-- Conservation of total thermal content `∫_0^l T(s, t) ds = ∫_0^l T₀(s) ds` along every
Guyer–Krumhansl mild orbit `U₀ ∈ ℋ` (and in particular every classical orbit). -/
theorem meanIntegral_gkOrbit_eq (p : GKParams) (U₀ : PhaseSpace p) (t : ℝ) :
    meanIntegralCLM p.l (gkOrbit p U₀ t).temp = meanIntegralCLM p.l U₀.temp := by
  let F : PhaseSpace p →L[ℝ] ℝ := (meanIntegralCLM p.l).comp (PhaseSpace.tempL p)
  have hdom : ∀ U : (gkOperator p).domain, F (gkOperator p U) = 0 := fun U ↦ by
    change meanIntegralCLM p.l (gkOperator p U).temp = 0
    exact meanIntegralCLM_gkOperator_eq_zero U
  have hclassical : ∀ W₀ : (gkOperator p).domain, ∀ s : ℝ, 0 ≤ s →
      F (gkOrbit p (W₀ : PhaseSpace p) s) = F (W₀ : PhaseSpace p) := by
    intro W₀ s hs
    have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ F (gkOrbit p (W₀ : PhaseSpace p) τ))
        0 (Ici 0) r := by
      intro r hr
      have hrw := F.hasFDerivAt.comp_hasDerivWithinAt r (hasDerivWithinAt_gkOrbit W₀ hr)
      refine hrw.congr_deriv ?_
      change F (gkOperator p ⟨gkOrbit p (W₀ : PhaseSpace p) r, gkOrbit_mem_domain W₀.2 r⟩) = 0
      exact hdom _
    have hcont : ContinuousOn (fun τ ↦ F (gkOrbit p (W₀ : PhaseSpace p) τ)) (Ici 0) :=
      F.continuous.comp_continuousOn (gk_wellPosed_classical p W₀).1.continuousOn
    have hmono : MonotoneOn (fun τ ↦ F (gkOrbit p (W₀ : PhaseSpace p) τ)) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
        (fun r hr ↦ (hd r (interior_subset hr)).mono interior_subset)
        (fun _ _ ↦ le_rfl)
    have hanti : AntitoneOn (fun τ ↦ F (gkOrbit p (W₀ : PhaseSpace p) τ)) (Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
        (fun r hr ↦ (hd r (interior_subset hr)).mono interior_subset)
        (fun _ _ ↦ le_rfl)
    have h1 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
    have h2 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
    simpa [gkOrbit_zero] using le_antisymm h2 h1
  rcases le_or_gt 0 t with ht | ht
  · let G : PhaseSpace p → ℝ := fun W ↦ F (gkOrbit p W t) - F W
    have hG_cont : Continuous G := by
      have hop := ((gkSemigroup p).toStronglyContinuousSemigroup.realOperator t).continuous
      exact (F.continuous.comp hop).sub F.continuous
    have hG_zero : ∀ W ∈ ((gkOperator p).domain : Set (PhaseSpace p)), G W = 0 := by
      rintro W hW
      dsimp only [G]
      exact sub_eq_zero.mpr (hclassical ⟨W, hW⟩ t ht)
    have hG_all : G U₀ = 0 :=
      (dense_gkDomain p).closure_eq ▸
        IsClosed.closure_subset_iff (isClosed_eq hG_cont continuous_const) |>.mpr hG_zero
        (Set.mem_univ U₀)
    exact sub_eq_zero.mp hG_all
  · have ht0 : gkOrbit p U₀ t = U₀ := by
      rw [gkOrbit_def]
      exact congrArg (· U₀)
        ((gkSemigroup p).toStronglyContinuousSemigroup.realOperator_of_nonpos ht.le)
    rw [ht0]

/-- Tail primitive time-derivative equation:
`(d/dt) Φ(T(t)) = (ρ c)⁻¹ q(t)` in `L²(0, l)` for every `U₀ ∈ D(𝒜)` and `t ≥ 0`. -/
theorem hasDerivWithinAt_tailPrimitiveValue_gkOrbit {p : GKParams} (U₀ : (gkOperator p).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ tailPrimitiveValueCLM p.l_pos (gkOrbit p (U₀ : PhaseSpace p) s).temp)
      ((p.ρ * p.c)⁻¹ • (gkOrbit p (U₀ : PhaseSpace p) t).flux) (Ici 0) t := by
  let L : PhaseSpace p →L[ℝ] L2On p.l := (tailPrimitiveValueCLM p.l_pos).comp (PhaseSpace.tempL p)
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_gkOrbit U₀ ht)
  refine hd.congr_deriv ?_
  let Ut : (gkOperator p).domain :=
    ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩
  have htemp := gkOperator_apply_temp Ut
  change tailPrimitiveValueCLM p.l_pos (gkOperator p Ut).temp = _
  rw [htemp, map_smul, tailPrimitiveValueCLM_gradientL, smul_neg, neg_smul, neg_neg]
  exact congrArg ((p.ρ * p.c)⁻¹ • ·) (valueL_gkDomainFlux Ut)

/-- The continuous boundary trace `C_T(t) = (μ² q_x(0, t) - k T(0, t)) ∫_0^l T(s, t) ds`
along an orbit starting in `D(𝒜)` ( and ). -/
def gkBoundaryTerm (p : GKParams) (U₀ : (gkOperator p).domain) (t : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL p.l_pos
      (gkDomainStress ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩)
      ⟨0, left_mem_Icc.mpr p.l_pos.le⟩ *
    meanIntegralCLM p.l (gkOrbit p (U₀ : PhaseSpace p) t).temp

theorem gkBoundaryTerm_def (p : GKParams) (U₀ : (gkOperator p).domain) (t : ℝ) :
    gkBoundaryTerm p U₀ t =
      TauCeti.W1p.intervalRepresentativeL p.l_pos
          (gkDomainStress ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩)
          ⟨0, left_mem_Icc.mpr p.l_pos.le⟩ *
        meanIntegralCLM p.l (gkOrbit p (U₀ : PhaseSpace p) t).temp := rfl

/-- Zero-mean invariance cancels `C_T(t)`: if `T₀ ∈ L_*²(0, l)` then `C_T(t) = 0` for all `t`. -/
theorem gkBoundaryTerm_eq_zero_of_mem_zeroMean {p : GKParams} (U₀ : (gkOperator p).domain)
    (hmean : (U₀ : PhaseSpace p).temp ∈ zeroMeanL2Submodule p.l) (t : ℝ) :
    gkBoundaryTerm p U₀ t = 0 := by
  rw [gkBoundaryTerm_def, meanIntegral_gkOrbit_eq]
  have h0 : meanIntegralCLM p.l (U₀ : PhaseSpace p).temp = 0 := by
    rw [meanIntegralCLM_apply]
    exact (mem_zeroMeanL2Submodule_iff _).mp hmean
  rw [h0, mul_zero]

private lemma gkBoundaryTerm_eq_orbit_repr {p : GKParams} (U₀ : (gkOperator p).domain) (t : ℝ) :
    gkBoundaryTerm p U₀ t =
      TauCeti.W1p.intervalRepresentativeL p.l_pos
          (gkDomainStress ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩)
          ⟨0, left_mem_Icc.mpr p.l_pos.le⟩ *
        meanIntegralCLM p.l (U₀ : PhaseSpace p).temp := by
  rw [gkBoundaryTerm_def, meanIntegral_gkOrbit_eq]

private lemma norm_gkDomainStress_le {p : GKParams} (U : (gkOperator p).domain) :
    ‖gkDomainStress (U : gkDomainSubmodule p)‖ ^ 2 =
      ‖p.muSq • TauCeti.W1p0.gradientL (gkDomainFlux (U : gkDomainSubmodule p)) -
          p.k • (U : PhaseSpace p).temp‖ ^ 2 +
        ‖(U : PhaseSpace p).flux + p.tauQ • (gkOperator p U).flux‖ ^ 2 := by
  let Ud : gkDomainSubmodule p := U
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, value_gkDomainStress Ud]
  congr 1
  have hgrad : TauCeti.W1p.gradient (gkDomainStress Ud) =
      (U : PhaseSpace p).flux + p.tauQ • (gkOperator p U).flux := by
    have htau : p.tauQ ≠ 0 := p.tauQ_pos.ne'
    have h1 := congrArg (p.tauQ • ·) (gkOperator_apply_flux U)
    rw [smul_smul, mul_inv_cancel₀ htau, one_smul] at h1
    have h1' : p.tauQ • (gkOperator p U).flux =
        -(U : PhaseSpace p).flux + TauCeti.W1p.gradient (gkDomainStress Ud) := h1
    rw [h1']
    abel
  rw [hgrad]

private lemma norm_gkDomainFlux_grad_le {p : GKParams} (U : (gkOperator p).domain) :
    ‖TauCeti.W1p0.gradientL (gkDomainFlux U)‖ ≤
      Real.sqrt ((p.k / p.muSq) * ‖gkOperator p U‖ * ‖(U : PhaseSpace p)‖) := by
  have hinner := inner_gkOperator_self U
  have hterm1 : 0 ≤ (1 / p.k) * ‖(U : PhaseSpace p).flux‖ ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr p.k_pos.le) (sq_nonneg _)
  have hmu_k : 0 < p.muSq / p.k := div_pos p.muSq_pos p.k_pos
  have hle1 : (p.muSq / p.k) * ‖TauCeti.W1p0.gradientL (gkDomainFlux U)‖ ^ 2 ≤
      -⟪gkOperator p U, (U : PhaseSpace p)⟫_ℝ := by linarith
  have hcs : -⟪gkOperator p U, (U : PhaseSpace p)⟫_ℝ ≤
      ‖gkOperator p U‖ * ‖(U : PhaseSpace p)‖ := by
    calc -⟪gkOperator p U, (U : PhaseSpace p)⟫_ℝ
        ≤ |-⟪gkOperator p U, (U : PhaseSpace p)⟫_ℝ| := le_abs_self _
      _ = |⟪gkOperator p U, (U : PhaseSpace p)⟫_ℝ| := abs_neg _
      _ ≤ ‖gkOperator p U‖ * ‖(U : PhaseSpace p)‖ := abs_real_inner_le_norm _ _
  have hsq : ‖TauCeti.W1p0.gradientL (gkDomainFlux U)‖ ^ 2 ≤
      (p.k / p.muSq) * ‖gkOperator p U‖ * ‖(U : PhaseSpace p)‖ := by
    have hk_mu : 0 ≤ p.k / p.muSq := (div_pos p.k_pos p.muSq_pos).le
    have hmul := mul_le_mul_of_nonneg_left (hle1.trans hcs) hk_mu
    have hcancel : (p.k / p.muSq) * (p.muSq / p.k) = 1 := by
      have hk : p.k ≠ 0 := p.k_pos.ne'
      have hmu : p.muSq ≠ 0 := p.muSq_pos.ne'
      field_simp [hk, hmu]
    have hL : (p.k / p.muSq) * ((p.muSq / p.k) * ‖TauCeti.W1p0.gradientL (gkDomainFlux U)‖ ^ 2) =
        ‖TauCeti.W1p0.gradientL (gkDomainFlux U)‖ ^ 2 := by
      rw [← mul_assoc, hcancel, one_mul]
    have hR : (p.k / p.muSq) * (‖gkOperator p U‖ * ‖(U : PhaseSpace p)‖) =
        (p.k / p.muSq) * ‖gkOperator p U‖ * ‖(U : PhaseSpace p)‖ := by ring
    linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma norm_temp_flux_le_phaseSpace {p : GKParams} (W : PhaseSpace p) :
    ‖W.temp‖ ≤ (1 / Real.sqrt (p.ρ * p.c)) * ‖W‖ ∧
      ‖W.flux‖ ≤ (1 / Real.sqrt (p.tauQ / p.k)) * ‖W‖ := by
  constructor
  · have h1 : p.ρ * p.c * ‖W.temp‖ ^ 2 ≤ ‖W‖ ^ 2 := by
      rw [PhaseSpace.norm_sq_eq]
      nlinarith [mul_nonneg p.tauQ_div_k_pos.le (sq_nonneg ‖W.flux‖)]
    have h2 : ‖W.temp‖ ^ 2 ≤ ((1 / Real.sqrt (p.ρ * p.c)) * ‖W‖) ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt p.rho_mul_c_pos.le,
        div_mul_eq_mul_div, one_mul]
      exact (le_div_iff₀ p.rho_mul_c_pos).mpr (by linarith)
    exact le_of_sq_le_sq h2 (mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))
  · have h1 : (p.tauQ / p.k) * ‖W.flux‖ ^ 2 ≤ ‖W‖ ^ 2 := by
      rw [PhaseSpace.norm_sq_eq]
      nlinarith [mul_nonneg p.rho_mul_c_pos.le (sq_nonneg ‖W.temp‖)]
    have h2 : ‖W.flux‖ ^ 2 ≤ ((1 / Real.sqrt (p.tauQ / p.k)) * ‖W‖) ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt p.tauQ_div_k_pos.le,
        div_mul_eq_mul_div, one_mul]
      exact (le_div_iff₀ p.tauQ_div_k_pos).mpr (by linarith)
    exact le_of_sq_le_sq h2 (mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))

private lemma norm_gkDomainStress_orbit_le (p : GKParams) (U₀ : (gkOperator p).domain) (t : ℝ) :
    ‖gkDomainStress ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩‖ ≤
      Real.sqrt (p.muSq * p.k * ‖gkOperator p U₀‖ * ‖(U₀ : PhaseSpace p)‖) +
        p.k * ((1 / Real.sqrt (p.ρ * p.c)) * ‖(U₀ : PhaseSpace p)‖) +
        (1 / Real.sqrt (p.tauQ / p.k)) *
          (‖(U₀ : PhaseSpace p)‖ + p.tauQ * ‖gkOperator p U₀‖) := by
  let U := (U₀ : PhaseSpace p)
  let AU := gkOperator p U₀
  let B₁ : ℝ := Real.sqrt (p.muSq * p.k * ‖AU‖ * ‖U‖) +
    p.k * ((1 / Real.sqrt (p.ρ * p.c)) * ‖U‖)
  let B₂ : ℝ := (1 / Real.sqrt (p.tauQ / p.k)) * (‖U‖ + p.tauQ * ‖AU‖)
  have hB1 : 0 ≤ B₁ := by have := p.k_pos.le; positivity
  have hB2 : 0 ≤ B₂ := by have := p.tauQ_pos.le; positivity
  let Ut : (gkOperator p).domain := ⟨gkOrbit p U t, gkOrbit_mem_domain U₀.2 t⟩
  have hU_t : ‖(Ut : PhaseSpace p)‖ ≤ ‖U‖ := norm_gkOrbit_le p U t
  have hAU_t : ‖gkOperator p Ut‖ ≤ ‖AU‖ := by rw [gkOperator_gkOrbit]; exact norm_gkOrbit_le p AU t
  have htf_U := norm_temp_flux_le_phaseSpace (Ut : PhaseSpace p)
  have htf_AU := norm_temp_flux_le_phaseSpace (gkOperator p Ut)
  have hmu_vx_sq : ‖p.muSq • TauCeti.W1p0.gradientL (gkDomainFlux Ut)‖ ^ 2 ≤
      p.muSq * p.k * ‖AU‖ * ‖U‖ := by
    rw [norm_smul, Real.norm_of_nonneg p.muSq_pos.le, mul_pow]
    have hgrad_sq : ‖TauCeti.W1p0.gradientL (gkDomainFlux Ut)‖ ^ 2 ≤
        (p.k / p.muSq) * ‖gkOperator p Ut‖ * ‖(Ut : PhaseSpace p)‖ := by
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (norm_gkDomainFlux_grad_le Ut) 2
      have hnn : 0 ≤ (p.k / p.muSq) * ‖gkOperator p Ut‖ * ‖(Ut : PhaseSpace p)‖ :=
        mul_nonneg (mul_nonneg (div_pos p.k_pos p.muSq_pos).le (norm_nonneg _)) (norm_nonneg _)
      rwa [Real.sq_sqrt hnn] at h0
    have hprod := mul_le_mul hAU_t hU_t (norm_nonneg _) (norm_nonneg _)
    have hstep : (p.k / p.muSq) * ‖gkOperator p Ut‖ * ‖(Ut : PhaseSpace p)‖ ≤
        (p.k / p.muSq) * ‖AU‖ * ‖U‖ := by
      have := mul_le_mul_of_nonneg_left hprod (div_pos p.k_pos p.muSq_pos).le
      linarith
    have hmul := mul_le_mul_of_nonneg_left (hgrad_sq.trans hstep) (sq_nonneg p.muSq)
    have heq : p.muSq ^ 2 * ((p.k / p.muSq) * ‖AU‖ * ‖U‖) = p.muSq * p.k * ‖AU‖ * ‖U‖ := by
      have hmu : p.muSq ≠ 0 := p.muSq_pos.ne'; field_simp [hmu]
    linarith
  have h1 : ‖p.muSq • TauCeti.W1p0.gradientL (gkDomainFlux Ut) -
      p.k • (Ut : PhaseSpace p).temp‖ ≤ B₁ := by
    have ha := Real.le_sqrt_of_sq_le hmu_vx_sq
    have hb : ‖p.k • (Ut : PhaseSpace p).temp‖ ≤ p.k * ((1 / Real.sqrt (p.ρ * p.c)) * ‖U‖) := by
      rw [norm_smul, Real.norm_of_nonneg p.k_pos.le]
      exact mul_le_mul_of_nonneg_left (htf_U.1.trans (mul_le_mul_of_nonneg_left hU_t
        (one_div_nonneg.mpr (Real.sqrt_nonneg _)))) p.k_pos.le
    exact (norm_sub_le _ _).trans (add_le_add ha hb)
  have h2 : ‖(Ut : PhaseSpace p).flux + p.tauQ • (gkOperator p Ut).flux‖ ≤ B₂ := by
    have hsq_nn : 0 ≤ 1 / Real.sqrt (p.tauQ / p.k) := one_div_nonneg.mpr (Real.sqrt_nonneg _)
    have ha : ‖(Ut : PhaseSpace p).flux‖ ≤ (1 / Real.sqrt (p.tauQ / p.k)) * ‖U‖ :=
      htf_U.2.trans (mul_le_mul_of_nonneg_left hU_t hsq_nn)
    have hb : ‖p.tauQ • (gkOperator p Ut).flux‖ ≤
        p.tauQ * ((1 / Real.sqrt (p.tauQ / p.k)) * ‖AU‖) := by
      rw [norm_smul, Real.norm_of_nonneg p.tauQ_pos.le]
      exact mul_le_mul_of_nonneg_left (htf_AU.2.trans (mul_le_mul_of_nonneg_left hAU_t hsq_nn))
        p.tauQ_pos.le
    exact (norm_add_le _ _).trans (by dsimp only [B₂]; linarith)
  have hsq : ‖gkDomainStress Ut‖ ^ 2 ≤ (B₁ + B₂) ^ 2 := by
    rw [norm_gkDomainStress_le Ut]
    nlinarith [norm_nonneg (p.muSq • TauCeti.W1p0.gradientL (gkDomainFlux Ut) -
        p.k • (Ut : PhaseSpace p).temp),
      norm_nonneg ((Ut : PhaseSpace p).flux + p.tauQ • (gkOperator p Ut).flux), hB1, hB2]
  exact le_of_sq_le_sq hsq (add_nonneg hB1 hB2)

private lemma abs_gkBoundaryTerm_le (p : GKParams) (U₀ : (gkOperator p).domain) (t : ℝ) :
    |gkBoundaryTerm p U₀ t| ≤
      TauCeti.sobolevIntervalConst p.l *
        (Real.sqrt (p.muSq * p.k * ‖gkOperator p U₀‖ * ‖(U₀ : PhaseSpace p)‖) +
          p.k * ((1 / Real.sqrt (p.ρ * p.c)) * ‖(U₀ : PhaseSpace p)‖) +
          (1 / Real.sqrt (p.tauQ / p.k)) *
            (‖(U₀ : PhaseSpace p)‖ + p.tauQ * ‖gkOperator p U₀‖)) *
        |meanIntegralCLM p.l (U₀ : PhaseSpace p).temp| := by
  rw [gkBoundaryTerm_eq_orbit_repr, abs_mul]
  have hpt : |TauCeti.W1p.intervalRepresentativeL p.l_pos
      (gkDomainStress ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩)
      ⟨0, left_mem_Icc.mpr p.l_pos.le⟩| ≤ TauCeti.sobolevIntervalConst p.l *
      ‖gkDomainStress ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩‖ := by
    simpa only [sub_zero] using TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst
      p.l_pos (gkDomainStress ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩)
      ⟨0, left_mem_Icc.mpr p.l_pos.le⟩
  exact mul_le_mul_of_nonneg_right (hpt.trans (mul_le_mul_of_nonneg_left
    (norm_gkDomainStress_orbit_le p U₀ t) (TauCeti.sobolevIntervalConst_nonneg _))) (abs_nonneg _)

/-- Uniform boundedness of `|C_T(t)|` for `t ∈ ℝ` (`\|C_T\|_∞ < ∞`, Theorem
). -/
theorem bddAbove_abs_gkBoundaryTerm (p : GKParams) (U₀ : (gkOperator p).domain) :
    BddAbove (Set.range fun t : ℝ ↦ |gkBoundaryTerm p U₀ t|) :=
  ⟨_, by rintro _ ⟨t, rfl⟩; exact abs_gkBoundaryTerm_le p U₀ t⟩

/-- Supremum norm `\|C_T\|_∞ := sup_{t ≥ 0} |C_T(t)|`. -/
def gkBoundaryTermSup (p : GKParams) (U₀ : (gkOperator p).domain) : ℝ :=
  ⨆ t : Ici (0 : ℝ), |gkBoundaryTerm p U₀ t|

theorem gkBoundaryTermSup_def (p : GKParams) (U₀ : (gkOperator p).domain) :
    gkBoundaryTermSup p U₀ = ⨆ t : Ici (0 : ℝ), |gkBoundaryTerm p U₀ t| := rfl

theorem abs_gkBoundaryTerm_le_sup {p : GKParams} (U₀ : (gkOperator p).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    |gkBoundaryTerm p U₀ t| ≤ gkBoundaryTermSup p U₀ := by
  have hbdd : BddAbove (Set.range fun s : Ici (0 : ℝ) ↦ |gkBoundaryTerm p U₀ s|) := by
    obtain ⟨M, hM⟩ := bddAbove_abs_gkBoundaryTerm p U₀
    exact ⟨M, by rintro y ⟨s, rfl⟩; exact hM ⟨s.1, rfl⟩⟩
  exact le_ciSup hbdd ⟨t, ht⟩

theorem gkBoundaryTermSup_nonneg (p : GKParams) (U₀ : (gkOperator p).domain) :
    0 ≤ gkBoundaryTermSup p U₀ :=
  (abs_nonneg (gkBoundaryTerm p U₀ 0)).trans (abs_gkBoundaryTerm_le_sup U₀ le_rfl)

/-- Explicit uniform upper bound on `\|C_T\|_∞` in terms of `‖U₀‖` and `‖𝒜 U₀‖`. -/
theorem gkBoundaryTermSup_le (p : GKParams) (U₀ : (gkOperator p).domain) :
    gkBoundaryTermSup p U₀ ≤
      TauCeti.sobolevIntervalConst p.l *
        (Real.sqrt (p.muSq * p.k * ‖gkOperator p U₀‖ * ‖(U₀ : PhaseSpace p)‖) +
          p.k * ((1 / Real.sqrt (p.ρ * p.c)) * ‖(U₀ : PhaseSpace p)‖) +
          (1 / Real.sqrt (p.tauQ / p.k)) *
            (‖(U₀ : PhaseSpace p)‖ + p.tauQ * ‖gkOperator p U₀‖)) *
        |meanIntegralCLM p.l (U₀ : PhaseSpace p).temp| :=
  ciSup_le fun t ↦ abs_gkBoundaryTerm_le p U₀ t

/-- Uniform boundedness of `\|C_T\|_∞` as `μ² → 0⁺` for fixed smooth-enough initial data
`(u₀, v₀)` with `u₀ ∈ H¹(0, l)`, `v₀ ∈ H₀¹(0, l)`, and `v₀' ∈ H¹(0, l)` (Theorem
, part `(i)`). -/
theorem gkBoundaryTermSup_uniform_bound_muSq (b : BaseThermalParams) {tauQ muMax : ℝ}
    (hτ : 0 < tauQ) (hμMax : 0 < muMax) (u₀ : H1On b.l) (v₀ : H10On b.l) (dv₀ : H1On b.l)
    (hdv₀ : TauCeti.W1p.value dv₀ = TauCeti.W1p0.gradientL v₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {muSq : ℝ} (hμ : 0 < muSq), muSq ≤ muMax →
      ∀ (hdom : (⟨TauCeti.W1p.value u₀, TauCeti.W1p0.valueL v₀⟩ :
          PhaseSpace (b.withNonFourier hτ hμ)) ∈
        (gkOperator (b.withNonFourier hτ hμ)).domain),
      gkBoundaryTermSup (b.withNonFourier hτ hμ)
        ⟨⟨TauCeti.W1p.value u₀, TauCeti.W1p0.valueL v₀⟩, hdom⟩ ≤ K := by
  let U_norm : ℝ := Real.sqrt (b.ρ * b.c * ‖TauCeti.W1p.value u₀‖ ^ 2 +
    (tauQ / b.k) * ‖TauCeti.W1p0.valueL v₀‖ ^ 2)
  let F_max : ℝ := tauQ⁻¹ * (‖TauCeti.W1p0.valueL v₀‖ +
    muMax * ‖TauCeti.W1p.gradient dv₀‖ + b.k * ‖TauCeti.W1p.gradient u₀‖)
  let A_max : ℝ := Real.sqrt (b.ρ * b.c *
    ‖(-(b.ρ * b.c)⁻¹) • TauCeti.W1p0.gradientL v₀‖ ^ 2 + (tauQ / b.k) * F_max ^ 2)
  let K : ℝ := TauCeti.sobolevIntervalConst b.l *
    (Real.sqrt (muMax * b.k * A_max * U_norm) +
      b.k * ((1 / Real.sqrt (b.ρ * b.c)) * U_norm) +
      (1 / Real.sqrt (tauQ / b.k)) * (U_norm + tauQ * A_max)) *
    |meanIntegralCLM b.l (TauCeti.W1p.value u₀)|
  have hK : 0 ≤ K := by
    have : 0 ≤ TauCeti.sobolevIntervalConst b.l := TauCeti.sobolevIntervalConst_nonneg _
    have : 0 ≤ b.k := b.k_pos.le
    positivity
  refine ⟨K, hK, fun {muSq} hμ hμ_le hdom ↦ ?_⟩
  let U : PhaseSpace (b.withNonFourier hτ hμ) := ⟨TauCeti.W1p.value u₀, TauCeti.W1p0.valueL v₀⟩
  let Ud : (gkOperator (b.withNonFourier hτ hμ)).domain := ⟨U, hdom⟩
  have hU_norm : ‖U‖ = U_norm :=
    (Real.sqrt_sq (norm_nonneg U)).symm.trans (congrArg Real.sqrt (PhaseSpace.norm_sq_eq U))
  have hflux : gkDomainFlux (p := b.withNonFourier hτ hμ) Ud = v₀ :=
    gkDomainFlux_eq_of_valueL Ud rfl
  have hstress : gkDomainStress (p := b.withNonFourier hτ hμ) Ud = muSq • dv₀ - b.k • u₀ := by
    refine gkDomainStress_eq_of_value Ud ?_
    have hval : TauCeti.W1p.value (muSq • dv₀ - b.k • u₀) =
        muSq • TauCeti.W1p0.gradientL v₀ - b.k • TauCeti.W1p.value u₀ := by
      rw [← TauCeti.W1p.valueL_apply, map_sub, map_smul, map_smul, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, hdv₀]
    rw [hflux]
    exact hval
  have hgrad : TauCeti.W1p.gradient (muSq • dv₀ - b.k • u₀) =
      muSq • TauCeti.W1p.gradient dv₀ - b.k • TauCeti.W1p.gradient u₀ := by
    rw [← TauCeti.W1p.gradientL_apply, map_sub, map_smul, map_smul,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  have hflux_le : ‖(gkOperator (b.withNonFourier hτ hμ) Ud).flux‖ ≤ F_max := by
    have hfeq : (gkOperator (b.withNonFourier hτ hμ) Ud).flux =
        tauQ⁻¹ • (-TauCeti.W1p0.valueL v₀ +
          (muSq • TauCeti.W1p.gradient dv₀ - b.k • TauCeti.W1p.gradient u₀)) := by
      rw [gkOperator_apply_flux, hstress]
      exact congrArg (tauQ⁻¹ • (-TauCeti.W1p0.valueL v₀ + ·)) hgrad
    have hneq : ‖(gkOperator (b.withNonFourier hτ hμ) Ud).flux‖ =
        ‖(tauQ⁻¹ • (-TauCeti.W1p0.valueL v₀ +
          (muSq • TauCeti.W1p.gradient dv₀ - b.k • TauCeti.W1p.gradient u₀)) : L2On b.l)‖ :=
      congrArg (‖·‖) hfeq
    rw [hneq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
    have htri := (norm_add_le (-TauCeti.W1p0.valueL v₀) _).trans
      (add_le_add le_rfl (norm_sub_le (muSq • TauCeti.W1p.gradient dv₀)
        (b.k • TauCeti.W1p.gradient u₀)))
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hμ.le,
      Real.norm_of_nonneg b.k_pos.le, ← add_assoc] at htri
    exact mul_le_mul_of_nonneg_left
      (htri.trans (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hμ_le (norm_nonneg _))) le_rfl))
      (inv_nonneg.mpr hτ.le)
  have hA_le : ‖gkOperator (b.withNonFourier hτ hμ) Ud‖ ≤ A_max := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [PhaseSpace.norm_sq_eq, gkOperator_apply_temp, hflux]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hflux_le 2) (div_pos hτ b.k_pos).le)
  refine (gkBoundaryTermSup_le (b.withNonFourier hτ hμ) Ud).trans ?_
  have hsqrt : Real.sqrt (muSq * b.k * ‖gkOperator (b.withNonFourier hτ hμ) Ud‖ * U_norm) ≤
      Real.sqrt (muMax * b.k * A_max * U_norm) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hμ_le b.k_pos.le) hA_le
        (norm_nonneg _) (mul_nonneg hμMax.le b.k_pos.le)) (Real.sqrt_nonneg _))
  have htail : (1 / Real.sqrt (tauQ / b.k)) *
      (U_norm + tauQ * ‖gkOperator (b.withNonFourier hτ hμ) Ud‖) ≤
      (1 / Real.sqrt (tauQ / b.k)) * (U_norm + tauQ * A_max) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA_le hτ.le))
      (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (TauCeti.sobolevIntervalConst_nonneg _)) (abs_nonneg _)
  change Real.sqrt (muSq * b.k * ‖gkOperator (b.withNonFourier hτ hμ) Ud‖ * ‖U‖) +
      b.k * ((1 / Real.sqrt (b.ρ * b.c)) * ‖U‖) +
      (1 / Real.sqrt (tauQ / b.k)) * (‖U‖ + tauQ * ‖gkOperator (b.withNonFourier hτ hμ) Ud‖) ≤ _
  rw [hU_norm]
  exact add_le_add (add_le_add hsqrt le_rfl) htail

theorem gkBoundaryTermSup_eq_zero_of_mem_zeroMean {p : GKParams} (U₀ : (gkOperator p).domain)
    (hmean : (U₀ : PhaseSpace p).temp ∈ zeroMeanL2Submodule p.l) :
    gkBoundaryTermSup p U₀ = 0 := by
  refine le_antisymm ?_ (gkBoundaryTermSup_nonneg p U₀)
  rw [gkBoundaryTermSup_def]
  exact ciSup_le fun s ↦ by rw [gkBoundaryTerm_eq_zero_of_mem_zeroMean U₀ hmean, abs_zero]

private lemma continuousOn_gkOrbit_domain_stress (p : GKParams) (U₀ : (gkOperator p).domain) :
    ContinuousOn (fun t ↦
      gkDomainStress ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩) (Ici 0) := by
  have hU_cont : ContinuousOn (fun t ↦ (gkOrbit p (U₀ : PhaseSpace p) t)) (Ici 0) :=
    (gk_wellPosed_classical p U₀).1.continuousOn
  have hAU_cont : ContinuousOn (fun t ↦
      gkOperator p ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩) (Ici 0) := by
    have hcont_au : ContinuousOn (fun t ↦ gkOrbit p (gkOperator p U₀) t) (Ici 0) :=
      (gk_wellPosed_mild p (gkOperator p U₀)).1.continuousOn
    refine hcont_au.congr fun t _ ↦ ?_
    exact gkOperator_gkOrbit U₀ t
  let U := fun t ↦ gkOrbit p (U₀ : PhaseSpace p) t
  let AU := fun t ↦ gkOperator p ⟨U t, gkOrbit_mem_domain U₀.2 t⟩
  have hval_cont : ContinuousOn (fun t ↦
      TauCeti.W1p.value (gkDomainStress ⟨U t, gkOrbit_mem_domain U₀.2 t⟩)) (Ici 0) := by
    have hfun : (fun t ↦ TauCeti.W1p.value (gkDomainStress ⟨U t, gkOrbit_mem_domain U₀.2 t⟩)) =
        fun t ↦ (-(p.muSq * p.ρ * p.c)) • (AU t).temp - p.k • (U t).temp := by
      ext t
      let Ut : gkDomainSubmodule p := ⟨U t, gkOrbit_mem_domain U₀.2 t⟩
      rw [value_gkDomainStress Ut]
      have hg : TauCeti.W1p0.gradientL (gkDomainFlux Ut) =
          (-(p.ρ * p.c)) • (AU t).temp := by
        have hrc : p.ρ * p.c ≠ 0 := p.rho_mul_c_pos.ne'
        have h1 := gkOperator_apply_temp Ut
        have h2 := congrArg ((-(p.ρ * p.c)) • ·) h1
        rw [smul_smul, neg_mul, mul_neg, neg_neg, mul_inv_cancel₀ hrc, one_smul] at h2
        exact h2.symm
      rw [hg, smul_smul, show p.muSq * -(p.ρ * p.c) = -(p.muSq * p.ρ * p.c) by ring]
    rw [hfun]
    exact (((PhaseSpace.tempL p).continuous.comp_continuousOn hAU_cont).const_smul
      (-(p.muSq * p.ρ * p.c))).sub
      (((PhaseSpace.tempL p).continuous.comp_continuousOn hU_cont).const_smul p.k)
  have hgrad_cont : ContinuousOn (fun t ↦
      TauCeti.W1p.gradient (gkDomainStress ⟨U t, gkOrbit_mem_domain U₀.2 t⟩)) (Ici 0) := by
    have hfun : (fun t ↦ TauCeti.W1p.gradient (gkDomainStress ⟨U t, gkOrbit_mem_domain U₀.2 t⟩)) =
        fun t ↦ (U t).flux + p.tauQ • (AU t).flux := by
      funext t
      let Ut : (gkOperator p).domain := ⟨U t, gkOrbit_mem_domain U₀.2 t⟩
      let Ud : gkDomainSubmodule p := Ut
      have htau : p.tauQ ≠ 0 := p.tauQ_pos.ne'
      have h1 : p.tauQ • (gkOperator p Ut).flux =
          -(Ut : PhaseSpace p).flux + TauCeti.W1p.gradient (gkDomainStress Ud) := by
        have h0 := congrArg (p.tauQ • ·) (gkOperator_apply_flux Ut)
        rwa [smul_smul, mul_inv_cancel₀ htau, one_smul] at h0
      change TauCeti.W1p.gradient (gkDomainStress Ud) =
          (Ut : PhaseSpace p).flux + p.tauQ • (gkOperator p Ut).flux
      rw [h1]
      abel
    rw [hfun]
    exact ((PhaseSpace.fluxL p).continuous.comp_continuousOn hU_cont).add
      (((PhaseSpace.fluxL p).continuous.comp_continuousOn hAU_cont).const_smul p.tauQ)
  rw [continuousOn_iff_continuous_domRestrict] at hval_cont hgrad_cont ⊢
  refine Metric.continuous_iff.mpr fun t ε hε ↦ ?_
  have h1 := Metric.continuous_iff.mp hval_cont t (ε / 2) (half_pos hε)
  have h2 := Metric.continuous_iff.mp hgrad_cont t (ε / 2) (half_pos hε)
  rcases h1 with ⟨δ₁, hδ₁, hs1⟩
  rcases h2 with ⟨δ₂, hδ₂, hs2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs_dist ↦ ?_⟩
  have h1s : ‖TauCeti.W1p.value (gkDomainStress ⟨U s.1, gkOrbit_mem_domain U₀.2 s.1⟩) -
      TauCeti.W1p.value (gkDomainStress ⟨U t.1, gkOrbit_mem_domain U₀.2 t.1⟩)‖ < ε / 2 := by
    simpa only [dist_eq_norm, Set.domRestrict_apply] using
      hs1 s (lt_of_lt_of_le hs_dist (min_le_left _ _))
  have h2s : ‖TauCeti.W1p.gradient (gkDomainStress ⟨U s.1, gkOrbit_mem_domain U₀.2 s.1⟩) -
      TauCeti.W1p.gradient (gkDomainStress ⟨U t.1, gkOrbit_mem_domain U₀.2 t.1⟩)‖ < ε / 2 := by
    simpa only [dist_eq_norm, Set.domRestrict_apply] using
      hs2 s (lt_of_lt_of_le hs_dist (min_le_right _ _))
  rw [dist_eq_norm]
  change ‖gkDomainStress ⟨U s.1, gkOrbit_mem_domain U₀.2 s.1⟩ -
      gkDomainStress ⟨U t.1, gkOrbit_mem_domain U₀.2 t.1⟩‖ < ε
  have hsq : ‖gkDomainStress ⟨U s.1, gkOrbit_mem_domain U₀.2 s.1⟩ -
      gkDomainStress ⟨U t.1, gkOrbit_mem_domain U₀.2 t.1⟩‖ ^ 2 ≤
      (‖TauCeti.W1p.value (gkDomainStress ⟨U s.1, gkOrbit_mem_domain U₀.2 s.1⟩) -
        TauCeti.W1p.value (gkDomainStress ⟨U t.1, gkOrbit_mem_domain U₀.2 t.1⟩)‖ +
      ‖TauCeti.W1p.gradient (gkDomainStress ⟨U s.1, gkOrbit_mem_domain U₀.2 s.1⟩) -
        TauCeti.W1p.gradient (gkDomainStress ⟨U t.1, gkOrbit_mem_domain U₀.2 t.1⟩)‖) ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
      ← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradientL_apply]
    have hv_nn : 0 ≤ ‖TauCeti.W1p.value (gkDomainStress ⟨U s.1, gkOrbit_mem_domain U₀.2 s.1⟩) -
        TauCeti.W1p.value (gkDomainStress ⟨U t.1, gkOrbit_mem_domain U₀.2 t.1⟩)‖ := norm_nonneg _
    have hg_nn : 0 ≤ ‖TauCeti.W1p.gradient (gkDomainStress ⟨U s.1, gkOrbit_mem_domain U₀.2 s.1⟩) -
        TauCeti.W1p.gradient (gkDomainStress ⟨U t.1, gkOrbit_mem_domain U₀.2 t.1⟩)‖ := norm_nonneg _
    nlinarith
  have hle : ‖gkDomainStress ⟨U s.1, gkOrbit_mem_domain U₀.2 s.1⟩ -
      gkDomainStress ⟨U t.1, gkOrbit_mem_domain U₀.2 t.1⟩‖ ≤
      ‖TauCeti.W1p.value (gkDomainStress ⟨U s.1, gkOrbit_mem_domain U₀.2 s.1⟩) -
        TauCeti.W1p.value (gkDomainStress ⟨U t.1, gkOrbit_mem_domain U₀.2 t.1⟩)‖ +
      ‖TauCeti.W1p.gradient (gkDomainStress ⟨U s.1, gkOrbit_mem_domain U₀.2 s.1⟩) -
        TauCeti.W1p.gradient (gkDomainStress ⟨U t.1, gkOrbit_mem_domain U₀.2 t.1⟩)‖ :=
    le_of_sq_le_sq hsq (add_nonneg (norm_nonneg _) (norm_nonneg _))
  linarith

/-- Continuity of `t ↦ gkBoundaryTerm p U₀ t` on `[0, ∞)`. -/
theorem continuousOn_gkBoundaryTerm (p : GKParams) (U₀ : (gkOperator p).domain) :
    ContinuousOn (gkBoundaryTerm p U₀) (Ici 0) := by
  have hev : ContinuousOn (fun t ↦ TauCeti.W1p.intervalRepresentativeL p.l_pos
      (gkDomainStress ⟨gkOrbit p (U₀ : PhaseSpace p) t, gkOrbit_mem_domain U₀.2 t⟩)
      ⟨0, left_mem_Icc.mpr p.l_pos.le⟩) (Ici 0) := by
    let ev0 : H1On p.l →L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.mpr p.l_pos.le⟩ : Icc 0 p.l)).comp
        (TauCeti.W1p.intervalRepresentativeL p.l_pos)
    exact ev0.continuous.comp_continuousOn (continuousOn_gkOrbit_domain_stress p U₀)
  have hconst : ContinuousOn (fun _ : ℝ ↦ meanIntegralCLM p.l (U₀ : PhaseSpace p).temp) (Ici 0) :=
    continuousOn_const
  refine (hev.mul hconst).congr fun t _ ↦ ?_
  exact gkBoundaryTerm_eq_orbit_repr U₀ t

/-- Continuity of `t ↦ |C_T(t)|` on `[0, ∞)` (hence interval integrability on `[0, t]`). -/
theorem continuousOn_abs_gkBoundaryTerm (p : GKParams) (U₀ : (gkOperator p).domain) :
    ContinuousOn (fun t ↦ |gkBoundaryTerm p U₀ t|) (Ici 0) :=
  (continuousOn_gkBoundaryTerm p U₀).abs

/-! ### 2. Lyapunov Functional `ℒ(t)` and Differential Inequality -/

/-- Auxiliary functional `F(U)` (, line 407):
`F(u, v) = (ρ c / 2) ‖∫_x^l u(s) ds‖² + (ρ c / 2) μ² ‖u‖² + τ_q ⟪v, ∫_x^l u(s) ds⟫`. -/
def gkLyapunovF (p : GKParams) (U : PhaseSpace p) : ℝ :=
  (p.ρ * p.c / 2) * ‖tailPrimitiveValueCLM p.l_pos U.temp‖ ^ 2 +
    (p.ρ * p.c / 2) * p.muSq * ‖U.temp‖ ^ 2 +
    p.tauQ * ⟪U.flux, tailPrimitiveValueCLM p.l_pos U.temp⟫_ℝ

theorem gkLyapunovF_def (p : GKParams) (U : PhaseSpace p) :
    gkLyapunovF p U =
      (p.ρ * p.c / 2) * ‖tailPrimitiveValueCLM p.l_pos U.temp‖ ^ 2 +
        (p.ρ * p.c / 2) * p.muSq * ‖U.temp‖ ^ 2 +
        p.tauQ * ⟪U.flux, tailPrimitiveValueCLM p.l_pos U.temp⟫_ℝ := rfl

/-- Total Lyapunov functional `ℒ(U)` (–, line 413):
`ℒ(U) := (2 l² + 2 μ² + τ_q k / (ρ c)) E(U) + F(U)`. -/
def gkLyapunov (p : GKParams) (U : PhaseSpace p) : ℝ :=
  (2 * p.l ^ 2 + 2 * p.muSq + p.tauQ * p.k / (p.ρ * p.c)) * functionalEnergy p U +
    gkLyapunovF p U

theorem gkLyapunov_def (p : GKParams) (U : PhaseSpace p) :
    gkLyapunov p U =
      (2 * p.l ^ 2 + 2 * p.muSq + p.tauQ * p.k / (p.ρ * p.c)) * functionalEnergy p U +
        gkLyapunovF p U := rfl

/-- Two-sided bound `|ℒ(U) - (2 l² + 2 μ² + τ_q k / (ρ c)) E(U)| ≤ (l² + μ² + τ_q k / (ρ c)) E(U)`
(lines 417–432). -/
theorem abs_gkLyapunovF_le (p : GKParams) (U : PhaseSpace p) :
    |gkLyapunovF p U| ≤
      (p.l ^ 2 + p.muSq + p.tauQ * p.k / (p.ρ * p.c)) * functionalEnergy p U := by
  let Φu := tailPrimitiveValueCLM p.l_pos U.temp
  have hΦ : ‖Φu‖ ^ 2 ≤ p.l ^ 2 * ‖U.temp‖ ^ 2 := by
    have heq : Φu = TauCeti.W1p.value (tailPrimitive p.l_pos U.temp) :=
      tailPrimitiveValueCLM_apply p.l_pos U.temp
    rw [heq]
    exact norm_value_tailPrimitive_sq_le p.l_pos U.temp
  let eps : ℝ := p.k / (2 * p.l ^ 2)
  have heps : 0 < eps := div_pos p.k_pos (mul_pos (by norm_num) (sq_pos_of_pos p.l_pos))
  have hcs : |⟪U.flux, Φu⟫_ℝ| ≤ ‖U.flux‖ * ‖Φu‖ := abs_real_inner_le_norm U.flux Φu
  have hyoung : ‖U.flux‖ * ‖Φu‖ ≤ (1 / (4 * eps)) * ‖U.flux‖ ^ 2 + eps * ‖Φu‖ ^ 2 := by
    have hsq : 0 ≤ (1 / (2 * Real.sqrt eps) * ‖U.flux‖ - Real.sqrt eps * ‖Φu‖) ^ 2 := sq_nonneg _
    have hid : (1 / (2 * Real.sqrt eps) * ‖U.flux‖ - Real.sqrt eps * ‖Φu‖) ^ 2 =
        (1 / (4 * eps)) * ‖U.flux‖ ^ 2 + eps * ‖Φu‖ ^ 2 - ‖U.flux‖ * ‖Φu‖ := by
      have hsq_e : Real.sqrt eps ^ 2 = eps := Real.sq_sqrt heps.le
      have hne_e : Real.sqrt eps ≠ 0 := (Real.sqrt_pos.mpr heps).ne'
      field_simp [hne_e]
      rw [hsq_e]
      ring
    linarith
  have htau_young : p.tauQ * |⟪U.flux, Φu⟫_ℝ| ≤
      (p.tauQ * p.l ^ 2 / (2 * p.k)) * ‖U.flux‖ ^ 2 +
        (p.tauQ * p.k / (2 * p.l ^ 2)) * ‖Φu‖ ^ 2 := by
    have h1 : 1 / (4 * eps) = p.l ^ 2 / (2 * p.k) := by
      have hl : p.l ≠ 0 := p.l_pos.ne'
      have hk : p.k ≠ 0 := p.k_pos.ne'
      dsimp only [eps]
      field_simp [hl, hk]
      ring
    have h2 := mul_le_mul_of_nonneg_left (hcs.trans hyoung) p.tauQ_pos.le
    rw [mul_add, ← mul_assoc, ← mul_assoc, h1] at h2
    have h3 : p.tauQ * eps = p.tauQ * p.k / (2 * p.l ^ 2) := by
      dsimp only [eps]
      ring
    have h4 : p.tauQ * (p.l ^ 2 / (2 * p.k)) = p.tauQ * p.l ^ 2 / (2 * p.k) := by ring
    rwa [h3, h4] at h2
  have hPhi_coeff : (p.ρ * p.c / 2 + p.tauQ * p.k / (2 * p.l ^ 2)) * ‖Φu‖ ^ 2 ≤
      (p.ρ * p.c * p.l ^ 2 / 2 + p.tauQ * p.k / 2) * ‖U.temp‖ ^ 2 := by
    have hnn : 0 ≤ p.ρ * p.c / 2 + p.tauQ * p.k / (2 * p.l ^ 2) :=
      add_nonneg (div_nonneg p.rho_mul_c_pos.le (by norm_num))
        (div_nonneg (mul_nonneg p.tauQ_pos.le p.k_pos.le) (mul_nonneg (by norm_num) (sq_nonneg _)))
    have hmul := mul_le_mul_of_nonneg_left hΦ hnn
    have hl : p.l ≠ 0 := p.l_pos.ne'
    have hL : (p.ρ * p.c / 2 + p.tauQ * p.k / (2 * p.l ^ 2)) * (p.l ^ 2 * ‖U.temp‖ ^ 2) =
        (p.ρ * p.c * p.l ^ 2 / 2 + p.tauQ * p.k / 2) * ‖U.temp‖ ^ 2 := by
      field_simp [hl]
    linarith
  have htri : |gkLyapunovF p U| ≤
      (p.ρ * p.c / 2) * ‖Φu‖ ^ 2 + (p.ρ * p.c / 2) * p.muSq * ‖U.temp‖ ^ 2 +
        p.tauQ * |⟪U.flux, Φu⟫_ℝ| := by
    rw [gkLyapunovF_def]
    have hnn1 : 0 ≤ (p.ρ * p.c / 2) * ‖Φu‖ ^ 2 + (p.ρ * p.c / 2) * p.muSq * ‖U.temp‖ ^ 2 :=
      add_nonneg (mul_nonneg (div_nonneg p.rho_mul_c_pos.le (by norm_num)) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (div_nonneg p.rho_mul_c_pos.le (by norm_num)) p.muSq_pos.le)
          (sq_nonneg _))
    calc |(p.ρ * p.c / 2) * ‖Φu‖ ^ 2 + (p.ρ * p.c / 2) * p.muSq * ‖U.temp‖ ^ 2 +
          p.tauQ * ⟪U.flux, Φu⟫_ℝ|
        ≤ |(p.ρ * p.c / 2) * ‖Φu‖ ^ 2 + (p.ρ * p.c / 2) * p.muSq * ‖U.temp‖ ^ 2| +
            |p.tauQ * ⟪U.flux, Φu⟫_ℝ| := abs_add_le _ _
      _ = (p.ρ * p.c / 2) * ‖Φu‖ ^ 2 + (p.ρ * p.c / 2) * p.muSq * ‖U.temp‖ ^ 2 +
            p.tauQ * |⟪U.flux, Φu⟫_ℝ| := by
          rw [abs_of_nonneg hnn1, abs_mul, abs_of_nonneg p.tauQ_pos.le]
  rw [functionalEnergy_eq]
  have hp : p.ρ ≠ 0 := p.rho_pos.ne'
  have hc : p.c ≠ 0 := p.c_pos.ne'
  have hrhs : (p.l ^ 2 + p.muSq + p.tauQ * p.k / (p.ρ * p.c)) *
      ((p.ρ * p.c / 2) * ‖U.temp‖ ^ 2 + (p.tauQ / (2 * p.k)) * ‖U.flux‖ ^ 2) =
      (p.ρ * p.c * p.l ^ 2 / 2 + (p.ρ * p.c / 2) * p.muSq + p.tauQ * p.k / 2) * ‖U.temp‖ ^ 2 +
        (p.tauQ * p.l ^ 2 / (2 * p.k)) * ‖U.flux‖ ^ 2 +
        ((p.muSq + p.tauQ * p.k / (p.ρ * p.c)) * (p.tauQ / (2 * p.k))) * ‖U.flux‖ ^ 2 := by
    have hk : p.k ≠ 0 := p.k_pos.ne'
    field_simp [hp, hc, hk]
    ring
  have hrem : 0 ≤ ((p.muSq + p.tauQ * p.k / (p.ρ * p.c)) * (p.tauQ / (2 * p.k))) * ‖U.flux‖ ^ 2 :=
    mul_nonneg (mul_nonneg
      (add_nonneg p.muSq_pos.le (div_nonneg (mul_nonneg p.tauQ_pos.le p.k_pos.le)
        p.rho_mul_c_pos.le))
      (div_nonneg p.tauQ_pos.le (mul_nonneg (by norm_num) p.k_pos.le))) (sq_nonneg _)
  linarith [htri, htau_young, hPhi_coeff, hrhs, hrem]

/-- Lower equivalence bound for `ℒ`: `(l² + μ²) E(U) ≤ ℒ(U)`. -/
theorem gkLyapunov_lower (p : GKParams) (U : PhaseSpace p) :
    (p.l ^ 2 + p.muSq) * functionalEnergy p U ≤ gkLyapunov p U := by
  have h := (abs_le.mp (abs_gkLyapunovF_le p U)).1
  rw [gkLyapunov_def]
  linarith

/-- Upper equivalence bound for `ℒ`:
`ℒ(U) ≤ (3 l² + 3 μ² + 2 τ_q k / (ρ c)) E(U)`. -/
theorem gkLyapunov_upper (p : GKParams) (U : PhaseSpace p) :
    gkLyapunov p U ≤ (3 * p.l ^ 2 + 3 * p.muSq + 2 * (p.tauQ * p.k / (p.ρ * p.c))) *
      functionalEnergy p U := by
  have h := (abs_le.mp (abs_gkLyapunovF_le p U)).2
  rw [gkLyapunov_def]
  linarith

private lemma inner_stressGradient_tailPrimitive {p : GKParams}
    (w : H1On p.l) (u : L2On p.l) :
    ⟪TauCeti.W1p.gradient w, tailPrimitiveValueCLM p.l_pos u⟫_ℝ =
      ⟪TauCeti.W1p.value w, u⟫_ℝ -
        TauCeti.W1p.intervalRepresentativeL p.l_pos w ⟨0, left_mem_Icc.mpr p.l_pos.le⟩ *
          meanIntegralCLM p.l u := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub p.l_pos
    w (tailPrimitive p.l_pos u)
  rw [gradient_tailPrimitive] at hibp
  have hleft : TauCeti.W1p.intervalRepresentativeL p.l_pos (tailPrimitive p.l_pos u)
      ⟨0, left_mem_Icc.mpr p.l_pos.le⟩ = meanIntegralCLM p.l u := by
    rw [intervalRepresentativeL_tailPrimitive_left, meanIntegralCLM_apply]
  have hright : TauCeti.W1p.intervalRepresentativeL p.l_pos (tailPrimitive p.l_pos u)
      ⟨p.l, right_mem_Icc.mpr p.l_pos.le⟩ = 0 :=
    intervalRepresentativeL_tailPrimitive_right p.l_pos u
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply, hleft, hright,
    mul_zero, zero_sub] at hibp
  have hLHS : ⟪TauCeti.W1p.gradient w, tailPrimitiveValueCLM p.l_pos u⟫_ℝ =
      ∫ x in (0 : ℝ)..p.l, TauCeti.W1p.gradient w x *
        TauCeti.W1p.intervalRepresentativeL p.l_pos (tailPrimitive p.l_pos u)
          (projIcc 0 p.l p.l_pos.le x) := by
    rw [tailPrimitiveValueCLM_apply, L2.inner_def, intervalIntegral.integral_of_le p.l_pos.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL p.l_pos
      (tailPrimitive p.l_pos u)] with x hx
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hx, mul_comm]
  have hRHS : ⟪TauCeti.W1p.value w, u⟫_ℝ =
      -∫ x in (0 : ℝ)..p.l, TauCeti.W1p.intervalRepresentativeL p.l_pos w
          (projIcc 0 p.l p.l_pos.le x) * (-u x) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le p.l_pos.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL p.l_pos w] with x hx
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hx]
    ring
  have hneg_u : ∫ x in (0 : ℝ)..p.l, TauCeti.W1p.intervalRepresentativeL p.l_pos w
        (projIcc 0 p.l p.l_pos.le x) * (-u : L2On p.l) x =
      ∫ x in (0 : ℝ)..p.l, TauCeti.W1p.intervalRepresentativeL p.l_pos w
        (projIcc 0 p.l p.l_pos.le x) * (-u x) := by
    rw [intervalIntegral.integral_of_le p.l_pos.le, intervalIntegral.integral_of_le p.l_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg u] with x hx
    rw [hx, Pi.neg_apply]
  rw [hneg_u] at hibp
  rw [hLHS, hRHS, hibp]
  ring

/-- Exact derivative of `F(t)` along a classical Guyer–Krumhansl orbit (, line 403
with repaired sign `- C_T(t)`):
`(d/dt) F(e^{t 𝒜} U₀) = -k ‖u(t)‖² + (τ_q / (ρ c)) ‖v(t)‖² - C_T(t)`. -/
theorem hasDerivWithinAt_gkLyapunovF {p : GKParams} (U₀ : (gkOperator p).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ gkLyapunovF p (gkOrbit p (U₀ : PhaseSpace p) s))
      (-p.k * ‖(gkOrbit p (U₀ : PhaseSpace p) t).temp‖ ^ 2 +
        (p.tauQ / (p.ρ * p.c)) * ‖(gkOrbit p (U₀ : PhaseSpace p) t).flux‖ ^ 2 -
        gkBoundaryTerm p U₀ t) (Ici 0) t := by
  let S : ℝ → PhaseSpace p := gkOrbit p (U₀ : PhaseSpace p)
  let ΦS : ℝ → L2On p.l := fun s ↦ tailPrimitiveValueCLM p.l_pos (S s).temp
  let Ut : (gkOperator p).domain := ⟨S t, gkOrbit_mem_domain U₀.2 t⟩
  let u := (S t).temp
  let v := (S t).flux
  let vf := gkDomainFlux Ut
  let ws := gkDomainStress Ut
  have hd_S : HasDerivWithinAt S (gkOperator p Ut) (Ici 0) t := hasDerivWithinAt_gkOrbit U₀ ht
  have hd_temp : HasDerivWithinAt (fun s ↦ (S s).temp) (gkOperator p Ut).temp (Ici 0) t :=
    (PhaseSpace.tempL p).hasFDerivAt.comp_hasDerivWithinAt t hd_S
  have hd_flux : HasDerivWithinAt (fun s ↦ (S s).flux) (gkOperator p Ut).flux (Ici 0) t :=
    (PhaseSpace.fluxL p).hasFDerivAt.comp_hasDerivWithinAt t hd_S
  have hd_Phi : HasDerivWithinAt ΦS ((p.ρ * p.c)⁻¹ • v) (Ici 0) t :=
    hasDerivWithinAt_tailPrimitiveValue_gkOrbit U₀ ht
  have hd_term1 : HasDerivWithinAt (fun s ↦ (p.ρ * p.c / 2) * ‖ΦS s‖ ^ 2)
      ((p.ρ * p.c) * ⟪(p.ρ * p.c)⁻¹ • v, ΦS t⟫_ℝ) (Ici 0) t := by
    have hnorm : (fun s ↦ (p.ρ * p.c / 2) * ‖ΦS s‖ ^ 2) =
        fun s ↦ (p.ρ * p.c / 2) * ⟪ΦS s, ΦS s⟫_ℝ := by
      ext s
      rw [real_inner_self_eq_norm_sq]
    rw [hnorm]
    refine ((hd_Phi.inner ℝ hd_Phi).const_mul (p.ρ * p.c / 2)).congr_deriv ?_
    rw [real_inner_comm (ΦS t), ← two_mul, ← mul_assoc]
    ring
  have hd_term2 : HasDerivWithinAt (fun s ↦ (p.ρ * p.c / 2) * p.muSq * ‖(S s).temp‖ ^ 2)
      ((p.ρ * p.c * p.muSq) * ⟪(gkOperator p Ut).temp, u⟫_ℝ) (Ici 0) t := by
    have hnorm : (fun s ↦ (p.ρ * p.c / 2) * p.muSq * ‖(S s).temp‖ ^ 2) =
        fun s ↦ (p.ρ * p.c / 2) * p.muSq * ⟪(S s).temp, (S s).temp⟫_ℝ := by
      ext s
      rw [real_inner_self_eq_norm_sq]
    rw [hnorm]
    refine ((hd_temp.inner ℝ hd_temp).const_mul ((p.ρ * p.c / 2) * p.muSq)).congr_deriv ?_
    rw [real_inner_comm u, ← two_mul, ← mul_assoc]
    ring
  have hd_term3 : HasDerivWithinAt (fun s ↦ p.tauQ * ⟪(S s).flux, ΦS s⟫_ℝ)
      (p.tauQ * (⟪v, (p.ρ * p.c)⁻¹ • v⟫_ℝ + ⟪(gkOperator p Ut).flux, ΦS t⟫_ℝ)) (Ici 0) t := by
    refine (hd_flux.inner ℝ hd_Phi).const_mul p.tauQ |>.congr_deriv ?_
    rfl
  have hsum : HasDerivWithinAt (fun s ↦ gkLyapunovF p (S s))
      ((p.ρ * p.c) * ⟪(p.ρ * p.c)⁻¹ • v, ΦS t⟫_ℝ +
        (p.ρ * p.c * p.muSq) * ⟪(gkOperator p Ut).temp, u⟫_ℝ +
        p.tauQ * (⟪v, (p.ρ * p.c)⁻¹ • v⟫_ℝ + ⟪(gkOperator p Ut).flux, ΦS t⟫_ℝ)) (Ici 0) t :=
    (hd_term1.add hd_term2).add hd_term3
  refine hsum.congr_deriv ?_
  have hp : p.ρ ≠ 0 := p.rho_pos.ne'
  have hc : p.c ≠ 0 := p.c_pos.ne'
  have hrc : p.ρ * p.c ≠ 0 := p.rho_mul_c_pos.ne'
  have htau : p.tauQ ≠ 0 := p.tauQ_pos.ne'
  have ht1 : (p.ρ * p.c) * ⟪(p.ρ * p.c)⁻¹ • v, ΦS t⟫_ℝ = ⟪v, ΦS t⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real, ← mul_assoc, mul_inv_cancel₀ hrc, one_mul]
  have ht2 : (p.ρ * p.c * p.muSq) * ⟪(gkOperator p Ut).temp, u⟫_ℝ =
      -p.muSq * ⟪TauCeti.W1p0.gradientL vf, u⟫_ℝ := by
    rw [gkOperator_apply_temp, inner_smul_left, RCLike.conj_to_real]
    have hcoeff : p.ρ * p.c * p.muSq * -(p.ρ * p.c)⁻¹ = -p.muSq := by
      field_simp [hp, hc]
    rw [← mul_assoc, hcoeff]
  have ht3a : p.tauQ * ⟪v, (p.ρ * p.c)⁻¹ • v⟫_ℝ = (p.tauQ / (p.ρ * p.c)) * ‖v‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hibp := inner_stressGradient_tailPrimitive ws u
  have hws_inner : ⟪TauCeti.W1p.value ws, u⟫_ℝ =
      p.muSq * ⟪TauCeti.W1p0.gradientL vf, u⟫_ℝ - p.k * ‖u‖ ^ 2 := by
    rw [value_gkDomainStress Ut, inner_sub_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have ht3b : p.tauQ * ⟪(gkOperator p Ut).flux, ΦS t⟫_ℝ =
      -⟪v, ΦS t⟫_ℝ + p.muSq * ⟪TauCeti.W1p0.gradientL vf, u⟫_ℝ - p.k * ‖u‖ ^ 2 -
        gkBoundaryTerm p U₀ t := by
    rw [gkOperator_apply_flux, inner_smul_left, RCLike.conj_to_real, ← mul_assoc,
      mul_inv_cancel₀ htau, one_mul, inner_add_left, inner_neg_left, hibp, hws_inner]
    change -⟪v, ΦS t⟫_ℝ + (p.muSq * ⟪TauCeti.W1p0.gradientL vf, u⟫_ℝ - p.k * ‖u‖ ^ 2 -
        gkBoundaryTerm p U₀ t) = _
    ring
  rw [mul_add, ht1, ht2, ht3a, ht3b]
  ring

private lemma deriv_gkLyapunov_aux (p : GKParams) (U₀ : (gkOperator p).domain) {t : ℝ}
    (ht : 0 ≤ t) :
    let U_t := gkOrbit p (U₀ : PhaseSpace p) t
    let vf := gkDomainFlux ⟨U_t, gkOrbit_mem_domain U₀.2 t⟩
    let c₀ := 2 * p.l ^ 2 + 2 * p.muSq + p.tauQ * p.k / (p.ρ * p.c)
    HasDerivWithinAt (fun s ↦ gkLyapunov p (gkOrbit p (U₀ : PhaseSpace p) s))
      (c₀ * (-(1 / p.k) * ‖U_t.flux‖ ^ 2 - (p.muSq / p.k) * ‖TauCeti.W1p0.gradientL vf‖ ^ 2) +
        (-p.k * ‖U_t.temp‖ ^ 2 + (p.tauQ / (p.ρ * p.c)) * ‖U_t.flux‖ ^ 2 -
          gkBoundaryTerm p U₀ t)) (Ici 0) t := by
  let c₀ := 2 * p.l ^ 2 + 2 * p.muSq + p.tauQ * p.k / (p.ρ * p.c)
  have hdE := (hasDerivWithinAt_functionalEnergy_gkOrbit U₀ ht).const_mul c₀
  have hdF := hasDerivWithinAt_gkLyapunovF U₀ ht
  exact hdE.add hdF

/-- Uniform decay constant `β = min(2 k / (ρ c), 4 (l² + μ²) / τ_q)` (`line 442`). -/
def gkDecayBeta (p : GKParams) : ℝ :=
  min (2 * p.k / (p.ρ * p.c)) (4 * (p.l ^ 2 + p.muSq) / p.tauQ)

theorem gkDecayBeta_def (p : GKParams) :
    gkDecayBeta p = min (2 * p.k / (p.ρ * p.c)) (4 * (p.l ^ 2 + p.muSq) / p.tauQ) := rfl

theorem gkDecayBeta_pos (p : GKParams) : 0 < gkDecayBeta p := by
  rw [gkDecayBeta_def]
  exact lt_min (div_pos (mul_pos (by norm_num) p.k_pos) p.rho_mul_c_pos)
    (div_pos (mul_pos (by norm_num) (add_pos (sq_pos_of_pos p.l_pos) p.muSq_pos)) p.tauQ_pos)

/-- Exponential decay rate `ω = β / (3 l² + 3 μ² + 2 τ_q k / (ρ c)) > 0`. -/
def gkStabilizationOmega (p : GKParams) : ℝ :=
  gkDecayBeta p / (3 * p.l ^ 2 + 3 * p.muSq + 2 * (p.tauQ * p.k / (p.ρ * p.c)))

theorem gkStabilizationOmega_def (p : GKParams) :
    gkStabilizationOmega p =
      gkDecayBeta p / (3 * p.l ^ 2 + 3 * p.muSq + 2 * (p.tauQ * p.k / (p.ρ * p.c))) := rfl

theorem gkStabilizationOmega_pos (p : GKParams) : 0 < gkStabilizationOmega p := by
  rw [gkStabilizationOmega_def]
  have hden : 0 < 3 * p.l ^ 2 + 3 * p.muSq + 2 * (p.tauQ * p.k / (p.ρ * p.c)) :=
    add_pos_of_pos_of_nonneg
      (add_pos (mul_pos (by norm_num) (sq_pos_of_pos p.l_pos)) (mul_pos (by norm_num) p.muSq_pos))
      (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg p.tauQ_pos.le p.k_pos.le)
        p.rho_mul_c_pos.le))
  exact div_pos (gkDecayBeta_pos p) hden

/-- Pre-exponential constant `M₀ := (3 l² + 3 μ² + 2 τ_q k / (ρ c)) / (l² + μ²) > 1`
(`line 461`). -/
def gkStabilizationM0 (p : GKParams) : ℝ :=
  (3 * p.l ^ 2 + 3 * p.muSq + 2 * (p.tauQ * p.k / (p.ρ * p.c))) / (p.l ^ 2 + p.muSq)

theorem gkStabilizationM0_def (p : GKParams) :
    gkStabilizationM0 p =
      (3 * p.l ^ 2 + 3 * p.muSq + 2 * (p.tauQ * p.k / (p.ρ * p.c))) / (p.l ^ 2 + p.muSq) := rfl

theorem one_lt_gkStabilizationM0 (p : GKParams) : 1 < gkStabilizationM0 p := by
  rw [gkStabilizationM0_def, one_lt_div (add_pos (sq_pos_of_pos p.l_pos) p.muSq_pos)]
  have hl : 0 < p.l ^ 2 := sq_pos_of_pos p.l_pos
  have hrem : 0 ≤ 2 * (p.tauQ * p.k / (p.ρ * p.c)) :=
    mul_nonneg (by norm_num) (div_nonneg (mul_nonneg p.tauQ_pos.le p.k_pos.le) p.rho_mul_c_pos.le)
  linarith [p.muSq_pos]

/-- Boundary-term coefficient `M₁ := 1 / ((l² + μ²) ω)`. -/
def gkStabilizationM1 (p : GKParams) : ℝ :=
  1 / ((p.l ^ 2 + p.muSq) * gkStabilizationOmega p)

theorem gkStabilizationM1_def (p : GKParams) :
    gkStabilizationM1 p = 1 / ((p.l ^ 2 + p.muSq) * gkStabilizationOmega p) := rfl

theorem gkStabilizationM1_pos (p : GKParams) : 0 < gkStabilizationM1 p := by
  rw [gkStabilizationM1_def]
  exact one_div_pos.mpr (mul_pos (add_pos (sq_pos_of_pos p.l_pos) p.muSq_pos)
    (gkStabilizationOmega_pos p))

private lemma gkLyapunov_deriv_le_neg_omega (p : GKParams) (U₀ : (gkOperator p).domain)
    {t : ℝ} (_ht : 0 ≤ t) :
    let U_t := gkOrbit p (U₀ : PhaseSpace p) t
    let vf := gkDomainFlux ⟨U_t, gkOrbit_mem_domain U₀.2 t⟩
    let c₀ := 2 * p.l ^ 2 + 2 * p.muSq + p.tauQ * p.k / (p.ρ * p.c)
    c₀ * (-(1 / p.k) * ‖U_t.flux‖ ^ 2 - (p.muSq / p.k) * ‖TauCeti.W1p0.gradientL vf‖ ^ 2) +
      (-p.k * ‖U_t.temp‖ ^ 2 + (p.tauQ / (p.ρ * p.c)) * ‖U_t.flux‖ ^ 2 -
        gkBoundaryTerm p U₀ t) ≤
      -gkStabilizationOmega p * gkLyapunov p U_t + |gkBoundaryTerm p U₀ t| := by
  intro U_t vf c₀
  have hp : p.ρ ≠ 0 := p.rho_pos.ne'
  have hc : p.c ≠ 0 := p.c_pos.ne'
  have hk : p.k ≠ 0 := p.k_pos.ne'
  have hL : c₀ * (-(1 / p.k) * ‖U_t.flux‖ ^ 2 - (p.muSq / p.k) * ‖TauCeti.W1p0.gradientL vf‖ ^ 2) +
      (-p.k * ‖U_t.temp‖ ^ 2 + (p.tauQ / (p.ρ * p.c)) * ‖U_t.flux‖ ^ 2) =
      -p.k * ‖U_t.temp‖ ^ 2 - (2 * (p.l ^ 2 + p.muSq) / p.k) * ‖U_t.flux‖ ^ 2 -
        c₀ * (p.muSq / p.k) * ‖TauCeti.W1p0.gradientL vf‖ ^ 2 := by
    dsimp only [c₀]
    field_simp [hp, hc, hk]
    ring
  have hc₀_nn : 0 ≤ c₀ := add_nonneg
    (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) p.muSq_pos.le))
    (div_nonneg (mul_nonneg p.tauQ_pos.le p.k_pos.le) p.rho_mul_c_pos.le)
  have hgrad_nonneg : 0 ≤ c₀ * (p.muSq / p.k) * ‖TauCeti.W1p0.gradientL vf‖ ^ 2 :=
    mul_nonneg (mul_nonneg hc₀_nn (div_nonneg p.muSq_pos.le p.k_pos.le)) (sq_nonneg _)
  have hbeta1 : gkDecayBeta p * (p.ρ * p.c / 2) ≤ p.k := by
    have h1 : gkDecayBeta p ≤ 2 * p.k / (p.ρ * p.c) := min_le_left _ _
    have hnn : 0 ≤ p.ρ * p.c / 2 := div_nonneg p.rho_mul_c_pos.le (by norm_num : (0 : ℝ) ≤ 2)
    have hmul := mul_le_mul_of_nonneg_right h1 hnn
    have hsimp : (2 * p.k / (p.ρ * p.c)) * (p.ρ * p.c / 2) = p.k := by
      field_simp [hp, hc]
    linarith
  have hbeta2 : gkDecayBeta p * (p.tauQ / (2 * p.k)) ≤ 2 * (p.l ^ 2 + p.muSq) / p.k := by
    have h2 : gkDecayBeta p ≤ 4 * (p.l ^ 2 + p.muSq) / p.tauQ := min_le_right _ _
    have hnn : 0 ≤ p.tauQ / (2 * p.k) :=
      div_nonneg p.tauQ_pos.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) p.k_pos.le)
    have hmul := mul_le_mul_of_nonneg_right h2 hnn
    have htau : p.tauQ ≠ 0 := p.tauQ_pos.ne'
    have hsimp : (4 * (p.l ^ 2 + p.muSq) / p.tauQ) * (p.tauQ / (2 * p.k)) =
        2 * (p.l ^ 2 + p.muSq) / p.k := by
      field_simp [htau, hk]
      ring
    linarith
  have hbeta_E : gkDecayBeta p * functionalEnergy p U_t ≤
      p.k * ‖U_t.temp‖ ^ 2 + (2 * (p.l ^ 2 + p.muSq) / p.k) * ‖U_t.flux‖ ^ 2 := by
    rw [functionalEnergy_eq, mul_add]
    have ht1 : gkDecayBeta p * ((p.ρ * p.c / 2) * ‖U_t.temp‖ ^ 2) ≤ p.k * ‖U_t.temp‖ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbeta1 (sq_nonneg _)
    have ht2 : gkDecayBeta p * ((p.tauQ / (2 * p.k)) * ‖U_t.flux‖ ^ 2) ≤
        (2 * (p.l ^ 2 + p.muSq) / p.k) * ‖U_t.flux‖ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbeta2 (sq_nonneg _)
    linarith
  have hupper := gkLyapunov_upper p U_t
  have hC_pos : 0 < 3 * p.l ^ 2 + 3 * p.muSq + 2 * (p.tauQ * p.k / (p.ρ * p.c)) :=
    add_pos_of_pos_of_nonneg
      (add_pos (mul_pos (by norm_num) (sq_pos_of_pos p.l_pos)) (mul_pos (by norm_num) p.muSq_pos))
      (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg p.tauQ_pos.le p.k_pos.le)
        p.rho_mul_c_pos.le))
  have homega_L : gkStabilizationOmega p * gkLyapunov p U_t ≤
      gkDecayBeta p * functionalEnergy p U_t := by
    rw [gkStabilizationOmega_def, div_mul_eq_mul_div, div_le_iff₀ hC_pos]
    have hmul := mul_le_mul_of_nonneg_left hupper (gkDecayBeta_pos p).le
    linarith
  have hct : -gkBoundaryTerm p U₀ t ≤ |gkBoundaryTerm p U₀ t| := neg_le_abs _
  linarith [hL, hgrad_nonneg, hbeta_E, homega_L, hct]

/-! ### 3. Theorem : Uniform Stabilization -/

/-- **Theorem , Integral Estimate**:
for every `U₀ ∈ D(𝒜)` and `t ≥ 0`,
`E(t) ≤ M₀ E(0) e^{-ω t} + (l² + μ²)⁻¹ ∫_0^t |C_T(r)| e^{-ω(t - r)} dr`. -/
theorem functionalEnergy_gkOrbit_le_integral (p : GKParams) (U₀ : (gkOperator p).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    functionalEnergy p (gkOrbit p (U₀ : PhaseSpace p) t) ≤
      gkStabilizationM0 p * functionalEnergy p (U₀ : PhaseSpace p) *
          Real.exp (-gkStabilizationOmega p * t) +
        (p.l ^ 2 + p.muSq)⁻¹ *
          ∫ r in (0 : ℝ)..t, |gkBoundaryTerm p U₀ r| *
            Real.exp (-gkStabilizationOmega p * (t - r)) := by
  let omegaVal : ℝ := gkStabilizationOmega p
  let L : ℝ → ℝ := fun s ↦ gkLyapunov p (gkOrbit p (U₀ : PhaseSpace p) s)
  let g : ℝ → ℝ := fun s ↦ |gkBoundaryTerm p U₀ (max s 0)| * Real.exp (omegaVal * s)
  have hg_cont : Continuous g := by
    have hcont_c : ContinuousOn (fun s ↦ |gkBoundaryTerm p U₀ s|) (Ici 0) :=
      continuousOn_abs_gkBoundaryTerm p U₀
    have hcont_max : Continuous fun s : ℝ ↦ |gkBoundaryTerm p U₀ (max s 0)| :=
      hcont_c.comp_continuous (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)
    exact hcont_max.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  let H : ℝ → ℝ := fun s ↦ L s * Real.exp (omegaVal * s) - ∫ r in (0 : ℝ)..s, g r
  have hH_cont : ContinuousOn H (Ici 0) := by
    have hS : ContinuousOn (fun s ↦ gkOrbit p (U₀ : PhaseSpace p) s) (Ici 0) :=
      (gk_wellPosed_classical p U₀).1.continuousOn
    have hL_cont : ContinuousOn L (Ici 0) := by
      let ΦL : PhaseSpace p →L[ℝ] L2On p.l :=
        (tailPrimitiveValueCLM p.l_pos).comp (PhaseSpace.tempL p)
      have hΦ_cont : ContinuousOn (fun s ↦ ΦL (gkOrbit p (U₀ : PhaseSpace p) s)) (Ici 0) :=
        ΦL.continuous.comp_continuousOn hS
      have hT_cont : ContinuousOn (fun s ↦ (gkOrbit p (U₀ : PhaseSpace p) s).temp) (Ici 0) :=
        (PhaseSpace.tempL p).continuous.comp_continuousOn hS
      have hQ_cont : ContinuousOn (fun s ↦ (gkOrbit p (U₀ : PhaseSpace p) s).flux) (Ici 0) :=
        (PhaseSpace.fluxL p).continuous.comp_continuousOn hS
      have hE_cont : ContinuousOn (fun s ↦ functionalEnergy p (gkOrbit p (U₀ : PhaseSpace p) s))
          (Ici 0) :=
        (continuousOn_const.mul (hS.norm.pow 2)).congr fun _ _ ↦ functionalEnergy_def _ _
      have hF_cont : ContinuousOn (fun s ↦ gkLyapunovF p (gkOrbit p (U₀ : PhaseSpace p) s))
          (Ici 0) :=
        ((continuousOn_const.mul (hΦ_cont.norm.pow 2)).add
          (continuousOn_const.mul (hT_cont.norm.pow 2))).add
            (continuousOn_const.mul (hQ_cont.inner hΦ_cont))
      exact (continuousOn_const.mul hE_cont).add hF_cont
    have hI_cont : Continuous fun s ↦ ∫ r in (0 : ℝ)..s, g r :=
      intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0
    exact (hL_cont.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn).sub hI_cont.continuousOn
  have hH_deriv : ∀ s ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt H
      (((2 * p.l ^ 2 + 2 * p.muSq + p.tauQ * p.k / (p.ρ * p.c)) *
          (-(1 / p.k) * ‖(gkOrbit p (U₀ : PhaseSpace p) s).flux‖ ^ 2 -
            (p.muSq / p.k) * ‖TauCeti.W1p0.gradientL
              (gkDomainFlux ⟨gkOrbit p (U₀ : PhaseSpace p) s, gkOrbit_mem_domain U₀.2 s⟩)‖ ^ 2) +
          (-p.k * ‖(gkOrbit p (U₀ : PhaseSpace p) s).temp‖ ^ 2 +
            (p.tauQ / (p.ρ * p.c)) * ‖(gkOrbit p (U₀ : PhaseSpace p) s).flux‖ ^ 2 -
            gkBoundaryTerm p U₀ s) + omegaVal * L s) * Real.exp (omegaVal * s) - g s)
      (interior (Ici (0 : ℝ))) s := by
    intro s hs
    have hs0 : 0 ≤ s := (interior_subset hs : 0 ≤ s)
    have hdL_int := (deriv_gkLyapunov_aux p U₀ hs0).mono interior_subset
    have hdexp : HasDerivWithinAt (fun x ↦ Real.exp (omegaVal * x))
        (omegaVal * Real.exp (omegaVal * s)) (interior (Ici (0 : ℝ))) s := by
      have h1 := ((hasDerivAt_id s).const_mul omegaVal).exp
      simpa [mul_comm (Real.exp (omegaVal * s)) omegaVal] using h1.hasDerivWithinAt
    have hdI : HasDerivWithinAt (fun x ↦ ∫ r in (0 : ℝ)..x, g r) (g s)
        (interior (Ici (0 : ℝ))) s :=
      (intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 s) (hg_cont.stronglyMeasurableAtFilter volume (𝓝 s))
        hg_cont.continuousAt).hasDerivWithinAt
    refine ((hdL_int.mul hdexp).sub hdI).congr_deriv ?_
    ring
  have hH_nonpos : ∀ s ∈ interior (Ici (0 : ℝ)),
      (((2 * p.l ^ 2 + 2 * p.muSq + p.tauQ * p.k / (p.ρ * p.c)) *
          (-(1 / p.k) * ‖(gkOrbit p (U₀ : PhaseSpace p) s).flux‖ ^ 2 -
            (p.muSq / p.k) * ‖TauCeti.W1p0.gradientL
              (gkDomainFlux ⟨gkOrbit p (U₀ : PhaseSpace p) s, gkOrbit_mem_domain U₀.2 s⟩)‖ ^ 2) +
          (-p.k * ‖(gkOrbit p (U₀ : PhaseSpace p) s).temp‖ ^ 2 +
            (p.tauQ / (p.ρ * p.c)) * ‖(gkOrbit p (U₀ : PhaseSpace p) s).flux‖ ^ 2 -
            gkBoundaryTerm p U₀ s) + omegaVal * L s) * Real.exp (omegaVal * s) - g s) ≤ 0 := by
    intro s hs
    have hs0 : 0 ≤ s := (interior_subset hs : 0 ≤ s)
    have hder_le := gkLyapunov_deriv_le_neg_omega p U₀ hs0
    dsimp only at hder_le
    have hmax : max s 0 = s := max_eq_left hs0
    have hle_exp : (2 * p.l ^ 2 + 2 * p.muSq + p.tauQ * p.k / (p.ρ * p.c)) *
        (-(1 / p.k) * ‖(gkOrbit p (U₀ : PhaseSpace p) s).flux‖ ^ 2 -
          (p.muSq / p.k) * ‖TauCeti.W1p0.gradientL
            (gkDomainFlux ⟨gkOrbit p (U₀ : PhaseSpace p) s, gkOrbit_mem_domain U₀.2 s⟩)‖ ^ 2) +
        (-p.k * ‖(gkOrbit p (U₀ : PhaseSpace p) s).temp‖ ^ 2 +
          (p.tauQ / (p.ρ * p.c)) * ‖(gkOrbit p (U₀ : PhaseSpace p) s).flux‖ ^ 2 -
          gkBoundaryTerm p U₀ s) + omegaVal * L s ≤ |gkBoundaryTerm p U₀ s| := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos (omegaVal * s)).le
    simpa [g, hmax] using sub_nonpos.mpr hmul
  have hH_anti : AntitoneOn H (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hH_cont hH_deriv hH_nonpos
  have hHt := hH_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hH0 : H 0 = L 0 := by simp [H]
  have hL_le : L t * Real.exp (omegaVal * t) ≤ L 0 + ∫ r in (0 : ℝ)..t, g r := by
    linarith [hHt, hH0]
  have hLt_exp : L t ≤ L 0 * Real.exp (-omegaVal * t) +
      (∫ r in (0 : ℝ)..t, g r) * Real.exp (-omegaVal * t) := by
    have hmul := mul_le_mul_of_nonneg_right hL_le (Real.exp_pos (-omegaVal * t)).le
    have hcancel : Real.exp (omegaVal * t) * Real.exp (-omegaVal * t) = 1 := by
      rw [← Real.exp_add, show omegaVal * t + -omegaVal * t = 0 by ring, Real.exp_zero]
    rw [mul_assoc, hcancel, mul_one, add_mul] at hmul
    exact hmul
  have hint_eq : (∫ r in (0 : ℝ)..t, g r) * Real.exp (-omegaVal * t) =
      ∫ r in (0 : ℝ)..t, |gkBoundaryTerm p U₀ r| * Real.exp (-omegaVal * (t - r)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht] at hr
    dsimp only [g]
    rw [max_eq_left hr.1, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hlow := gkLyapunov_lower p (gkOrbit p (U₀ : PhaseSpace p) t)
  have hupp0 := gkLyapunov_upper p (U₀ : PhaseSpace p)
  have hlmu : 0 < p.l ^ 2 + p.muSq := add_pos (sq_pos_of_pos p.l_pos) p.muSq_pos
  have hE_le : functionalEnergy p (gkOrbit p (U₀ : PhaseSpace p) t) ≤
      (p.l ^ 2 + p.muSq)⁻¹ * L t := by
    have := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hlmu.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hlmu.ne', one_mul] at this
  have hcomb := hE_le.trans (mul_le_mul_of_nonneg_left (hLt_exp.trans_eq (by rw [hint_eq]))
    (inv_nonneg.mpr hlmu.le))
  have hM0_upp : (p.l ^ 2 + p.muSq)⁻¹ * (L 0 * Real.exp (-omegaVal * t)) ≤
      gkStabilizationM0 p * functionalEnergy p (U₀ : PhaseSpace p) * Real.exp (-omegaVal * t) := by
    have h1 : (p.l ^ 2 + p.muSq)⁻¹ * L 0 ≤
        gkStabilizationM0 p * functionalEnergy p (U₀ : PhaseSpace p) := by
      have h2 := mul_le_mul_of_nonneg_left hupp0 (inv_nonneg.mpr hlmu.le)
      have h3 : (p.l ^ 2 + p.muSq)⁻¹ *
          ((3 * p.l ^ 2 + 3 * p.muSq + 2 * (p.tauQ * p.k / (p.ρ * p.c))) *
            functionalEnergy p (U₀ : PhaseSpace p)) =
          gkStabilizationM0 p * functionalEnergy p (U₀ : PhaseSpace p) := by
        rw [gkStabilizationM0_def]
        ring
      simpa [L, gkOrbit_zero, h3] using h2
    calc (p.l ^ 2 + p.muSq)⁻¹ * (L 0 * Real.exp (-omegaVal * t))
        = ((p.l ^ 2 + p.muSq)⁻¹ * L 0) * Real.exp (-omegaVal * t) := by ring
      _ ≤ (gkStabilizationM0 p * functionalEnergy p (U₀ : PhaseSpace p)) *
          Real.exp (-omegaVal * t) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hlin : (p.l ^ 2 + p.muSq)⁻¹ *
      (L 0 * Real.exp (-omegaVal * t) +
        ∫ r in (0 : ℝ)..t, |gkBoundaryTerm p U₀ r| * Real.exp (-omegaVal * (t - r))) =
      (p.l ^ 2 + p.muSq)⁻¹ * (L 0 * Real.exp (-omegaVal * t)) +
        (p.l ^ 2 + p.muSq)⁻¹ *
          ∫ r in (0 : ℝ)..t, |gkBoundaryTerm p U₀ r| * Real.exp (-omegaVal * (t - r)) := by ring
  linarith [hcomb, hM0_upp, hlin]

/-- **Theorem , Part `(i)`**:
for every `U₀ ∈ D(𝒜)` and every `t ≥ 0`,
`E(t) ≤ M₀ E(0) e^{-ω t} + M₁ ‖C_T‖_∞`. -/
theorem gk_uniform_exponential_decay (p : GKParams) (U₀ : (gkOperator p).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    functionalEnergy p (gkOrbit p (U₀ : PhaseSpace p) t) ≤
      gkStabilizationM0 p * functionalEnergy p (U₀ : PhaseSpace p) *
          Real.exp (-gkStabilizationOmega p * t) +
        gkStabilizationM1 p * gkBoundaryTermSup p U₀ := by
  have hbase := functionalEnergy_gkOrbit_le_integral p U₀ ht
  let omegaVal : ℝ := gkStabilizationOmega p
  have hω : 0 < omegaVal := gkStabilizationOmega_pos p
  have hcont_c : ContinuousOn (fun r ↦ |gkBoundaryTerm p U₀ r|) (Ici 0) :=
    continuousOn_abs_gkBoundaryTerm p U₀
  let expKer : ℝ → ℝ := fun r ↦ Real.exp (-omegaVal * (t - r))
  have hexp_cont : Continuous expKer :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hcont_int : ContinuousOn (fun r ↦ |gkBoundaryTerm p U₀ r| * expKer r) (uIcc 0 t) :=
    (hcont_c.mono ((uIcc_of_le ht).symm ▸ Icc_subset_Ici_self)).mul hexp_cont.continuousOn
  have hcont_rhs : ContinuousOn (fun r ↦ gkBoundaryTermSup p U₀ * expKer r) (uIcc 0 t) :=
    continuousOn_const.mul hexp_cont.continuousOn
  have hint_le : ∫ r in (0 : ℝ)..t, |gkBoundaryTerm p U₀ r| * Real.exp (-omegaVal * (t - r)) ≤
      ∫ r in (0 : ℝ)..t, gkBoundaryTermSup p U₀ * Real.exp (-omegaVal * (t - r)) := by
    refine intervalIntegral.integral_mono_on ht hcont_int.intervalIntegrable
      hcont_rhs.intervalIntegrable fun r hr ↦ ?_
    exact mul_le_mul_of_nonneg_right (abs_gkBoundaryTerm_le_sup U₀ hr.1) (Real.exp_pos _).le
  have hint_eval : ∫ r in (0 : ℝ)..t, gkBoundaryTermSup p U₀ * Real.exp (-omegaVal * (t - r)) =
      gkBoundaryTermSup p U₀ * ((1 - Real.exp (-omegaVal * t)) / omegaVal) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hcomp : ∀ r : ℝ,
        HasDerivAt (fun x ↦ Real.exp (-omegaVal * (t - x)) / omegaVal)
          (Real.exp (-omegaVal * (t - r))) r := by
      intro r
      have h1 : HasDerivAt (fun x ↦ -omegaVal * (t - x)) omegaVal r := by
        simpa using ((hasDerivAt_const r t).sub (hasDerivAt_id r)).const_mul (-omegaVal)
      have h2 := h1.exp.div_const omegaVal
      refine h2.congr_deriv ?_
      have hωne : omegaVal ≠ 0 := hω.ne'
      field_simp [hωne]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hcomp r)
      (hexp_cont.intervalIntegrable 0 t)
    rw [hftc, sub_self, mul_zero, Real.exp_zero, sub_zero]
    ring
  have hexp_le : (1 - Real.exp (-omegaVal * t)) / omegaVal ≤ 1 / omegaVal := by
    have h0 : 0 < Real.exp (-omegaVal * t) := Real.exp_pos _
    exact div_le_div_of_nonneg_right (by linarith) hω.le
  have hlmu : 0 < p.l ^ 2 + p.muSq := add_pos (sq_pos_of_pos p.l_pos) p.muSq_pos
  have h1 : (p.l ^ 2 + p.muSq)⁻¹ *
      ∫ r in (0 : ℝ)..t, |gkBoundaryTerm p U₀ r| * Real.exp (-omegaVal * (t - r)) ≤
      gkStabilizationM1 p * gkBoundaryTermSup p U₀ := by
    calc (p.l ^ 2 + p.muSq)⁻¹ *
          ∫ r in (0 : ℝ)..t, |gkBoundaryTerm p U₀ r| * Real.exp (-omegaVal * (t - r))
        ≤ (p.l ^ 2 + p.muSq)⁻¹ *
            (gkBoundaryTermSup p U₀ * ((1 - Real.exp (-omegaVal * t)) / omegaVal)) := by
          exact mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_eval) (inv_nonneg.mpr hlmu.le)
      _ ≤ (p.l ^ 2 + p.muSq)⁻¹ * (gkBoundaryTermSup p U₀ * (1 / omegaVal)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_le (gkBoundaryTermSup_nonneg p U₀))
            (inv_nonneg.mpr hlmu.le)
      _ = gkStabilizationM1 p * gkBoundaryTermSup p U₀ := by
          rw [gkStabilizationM1_def]
          dsimp only [omegaVal]
          field_simp [hlmu.ne', hω.ne']
  linarith [hbase, h1]

/-- **Theorem , Part `(ii)`**:
if `U₀ ∈ D(𝒜)` satisfies `T₀ ∈ L_*²(0, l)` (zero total thermal integral), then `C_T(t) = 0` and
`E(t) ≤ M₀ E(0) e^{-ω t}` for all `t ≥ 0`. -/
theorem gk_uniform_exponential_decay_zeroMean (p : GKParams) (U₀ : (gkOperator p).domain)
    (hmean : (U₀ : PhaseSpace p).temp ∈ zeroMeanL2Submodule p.l) {t : ℝ} (ht : 0 ≤ t) :
    functionalEnergy p (gkOrbit p (U₀ : PhaseSpace p) t) ≤
      gkStabilizationM0 p * functionalEnergy p (U₀ : PhaseSpace p) *
        Real.exp (-gkStabilizationOmega p * t) := by
  have h := gk_uniform_exponential_decay p U₀ ht
  rw [gkBoundaryTermSup_eq_zero_of_mem_zeroMean U₀ hmean, mul_zero, add_zero] at h
  exact h

/-- Uniform convergence and boundedness of `(M₀, ω, M₁)` as `(τ_q, μ²) → (0⁺, 0⁺)`
(Theorem , lines 358–364). -/
theorem gk_stabilization_constants_tendsto_fourier (b : BaseThermalParams) :
    let P : Set (ℝ × ℝ) := { q | 0 < q.1 ∧ 0 < q.2 }
    Tendsto (fun q : ℝ × ℝ ↦
        (3 * b.l ^ 2 + 3 * q.2 + 2 * (q.1 * b.k / (b.ρ * b.c))) / (b.l ^ 2 + q.2))
      (𝓝[P] ((0 : ℝ), (0 : ℝ))) (𝓝 3) ∧
    Tendsto (fun q : ℝ × ℝ ↦
        (min (2 * b.k / (b.ρ * b.c)) (4 * (b.l ^ 2 + q.2) / q.1)) /
          (3 * b.l ^ 2 + 3 * q.2 + 2 * (q.1 * b.k / (b.ρ * b.c))))
      (𝓝[P] ((0 : ℝ), (0 : ℝ))) (𝓝 ((2 * b.k / (b.ρ * b.c)) / (3 * b.l ^ 2))) ∧
    Tendsto (fun q : ℝ × ℝ ↦
        1 / ((b.l ^ 2 + q.2) *
          ((min (2 * b.k / (b.ρ * b.c)) (4 * (b.l ^ 2 + q.2) / q.1)) /
            (3 * b.l ^ 2 + 3 * q.2 + 2 * (q.1 * b.k / (b.ρ * b.c))))))
      (𝓝[P] ((0 : ℝ), (0 : ℝ))) (𝓝 ((3 * b.ρ * b.c) / (2 * b.k))) := by
  intro P
  have hl : b.l ^ 2 ≠ 0 := (sq_pos_of_pos b.l_pos).ne'
  have hrc : b.ρ * b.c ≠ 0 := b.rho_mul_c_pos.ne'
  have hk : b.k ≠ 0 := b.k_pos.ne'
  have hnum_tend : Tendsto (fun q : ℝ × ℝ ↦
        3 * b.l ^ 2 + 3 * q.2 + 2 * (q.1 * b.k / (b.ρ * b.c)))
      (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (3 * b.l ^ 2)) := by
    have h1 : Tendsto (fun q : ℝ × ℝ ↦ (3 : ℝ) * q.2) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul
        (continuous_snd.continuousAt : ContinuousAt Prod.snd ((0 : ℝ), (0 : ℝ)))
    have h2 : Tendsto (fun q : ℝ × ℝ ↦ (2 : ℝ) * (q.1 * b.k / (b.ρ * b.c)))
        (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
      have hf : ContinuousAt Prod.fst ((0 : ℝ), (0 : ℝ)) := continuous_fst.continuousAt
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((hf.mul (tendsto_const_nhds (x := b.k))).div_const (b.ρ * b.c))
    simpa using ((tendsto_const_nhds (x := 3 * b.l ^ 2)).add h1).add h2
  have hden_tend : Tendsto (fun q : ℝ × ℝ ↦ b.l ^ 2 + q.2)
      (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (b.l ^ 2)) := by
    simpa using (tendsto_const_nhds (x := b.l ^ 2)).add
      (continuous_snd.continuousAt : ContinuousAt Prod.snd ((0 : ℝ), (0 : ℝ)))
  have hM0_tend : Tendsto (fun q : ℝ × ℝ ↦
        (3 * b.l ^ 2 + 3 * q.2 + 2 * (q.1 * b.k / (b.ρ * b.c))) / (b.l ^ 2 + q.2))
      (𝓝[P] ((0 : ℝ), (0 : ℝ))) (𝓝 3) := by
    have hdiv := (hnum_tend.div hden_tend hl).mono_left (nhdsWithin_le_nhds (s := P))
    have heq : (3 * b.l ^ 2) / b.l ^ 2 = 3 := mul_div_cancel_right₀ 3 hl
    rwa [heq] at hdiv
  let τ₀ : ℝ := 2 * b.l ^ 2 * b.ρ * b.c / b.k
  have hτ₀ : 0 < τ₀ := div_pos
    (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos b.l_pos)) b.rho_pos) b.c_pos) b.k_pos
  have hev_beta : ∀ᶠ q in 𝓝[P] ((0 : ℝ), (0 : ℝ)),
      min (2 * b.k / (b.ρ * b.c)) (4 * (b.l ^ 2 + q.2) / q.1) = 2 * b.k / (b.ρ * b.c) := by
    have hball : Iio τ₀ ×ˢ Set.univ ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hτ₀, trivial⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] with q hq1 hqP
    rcases hqP with ⟨hq_tau, hq_mu⟩
    have hq_lt : q.1 < τ₀ := hq1.1
    rw [min_eq_left]
    rw [le_div_iff₀ hq_tau]
    have hmul : (2 * b.k / (b.ρ * b.c)) * q.1 ≤ 4 * b.l ^ 2 := by
      have h1 : q.1 ≤ 2 * b.l ^ 2 * b.ρ * b.c / b.k := hq_lt.le
      have hcoeff_nn : 0 ≤ 2 * b.k / (b.ρ * b.c) :=
        div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) b.k_pos.le) b.rho_mul_c_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 hcoeff_nn
      have hp : b.ρ ≠ 0 := b.rho_pos.ne'
      have hc : b.c ≠ 0 := b.c_pos.ne'
      have h3 : (2 * b.k / (b.ρ * b.c)) * (2 * b.l ^ 2 * b.ρ * b.c / b.k) = 4 * b.l ^ 2 := by
        field_simp [hp, hc, hk]
        ring
      linarith
    linarith [hq_mu]
  have hbeta_tend : Tendsto (fun q : ℝ × ℝ ↦
        min (2 * b.k / (b.ρ * b.c)) (4 * (b.l ^ 2 + q.2) / q.1))
      (𝓝[P] ((0 : ℝ), (0 : ℝ))) (𝓝 (2 * b.k / (b.ρ * b.c))) :=
    tendsto_const_nhds.congr' (hev_beta.mono fun _ h ↦ h.symm)
  have hω_tend : Tendsto (fun q : ℝ × ℝ ↦
        (min (2 * b.k / (b.ρ * b.c)) (4 * (b.l ^ 2 + q.2) / q.1)) /
          (3 * b.l ^ 2 + 3 * q.2 + 2 * (q.1 * b.k / (b.ρ * b.c))))
      (𝓝[P] ((0 : ℝ), (0 : ℝ))) (𝓝 ((2 * b.k / (b.ρ * b.c)) / (3 * b.l ^ 2))) :=
    hbeta_tend.div (hnum_tend.mono_left (nhdsWithin_le_nhds (s := P)))
      (mul_ne_zero (by norm_num) hl)
  have hω0_ne : (2 * b.k / (b.ρ * b.c)) / (3 * b.l ^ 2) ≠ 0 :=
    div_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hk) hrc) (mul_ne_zero (by norm_num) hl)
  have hM1_tend : Tendsto (fun q : ℝ × ℝ ↦
        1 / ((b.l ^ 2 + q.2) *
          ((min (2 * b.k / (b.ρ * b.c)) (4 * (b.l ^ 2 + q.2) / q.1)) /
            (3 * b.l ^ 2 + 3 * q.2 + 2 * (q.1 * b.k / (b.ρ * b.c))))))
      (𝓝[P] ((0 : ℝ), (0 : ℝ))) (𝓝 ((3 * b.ρ * b.c) / (2 * b.k))) := by
    have hprod := (hden_tend.mono_left (nhdsWithin_le_nhds (s := P))).mul hω_tend
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hprod (mul_ne_zero hl hω0_ne)
    have hp : b.ρ ≠ 0 := b.rho_pos.ne'
    have hc : b.c ≠ 0 := b.c_pos.ne'
    have hl1 : b.l ≠ 0 := b.l_pos.ne'
    have hid : (1 : ℝ) / (b.l ^ 2 * ((2 * b.k / (b.ρ * b.c)) / (3 * b.l ^ 2))) =
        (3 * b.ρ * b.c) / (2 * b.k) := by
      field_simp [hl1, hp, hc, hk]
    rwa [hid] at hdiv
  exact ⟨hM0_tend, hω_tend, hM1_tend⟩

/-- Uniform lower/upper bounds on `(M₀, ω, M₁)` for all Guyer–Krumhansl parameters satisfying
`0 < τ_q ≤ 2 l² ρ c / k` and `0 < μ² ≤ l²` (used in Theorem
for uniform boundedness as `(τ_q, μ²) → (0, 0)`). -/
theorem gk_stabilization_constants_uniform_bound (p : GKParams)
    (hτ : p.tauQ ≤ 2 * p.l ^ 2 * p.ρ * p.c / p.k) (hμ : p.muSq ≤ p.l ^ 2) :
    gkStabilizationM0 p ≤ 7 ∧
      gkStabilizationOmega p ≥ (2 * p.k / (p.ρ * p.c)) / (10 * p.l ^ 2) ∧
      gkStabilizationM1 p ≤ (5 * p.ρ * p.c) / p.k := by
  have hl : 0 < p.l ^ 2 := sq_pos_of_pos p.l_pos
  have hp : p.ρ ≠ 0 := p.rho_pos.ne'
  have hc : p.c ≠ 0 := p.c_pos.ne'
  have hk : p.k ≠ 0 := p.k_pos.ne'
  have htau_k : p.tauQ * p.k / (p.ρ * p.c) ≤ 2 * p.l ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hτ (div_nonneg p.k_pos.le p.rho_mul_c_pos.le)
    have h2 : (2 * p.l ^ 2 * p.ρ * p.c / p.k) * (p.k / (p.ρ * p.c)) = 2 * p.l ^ 2 := by
      field_simp [hp, hc, hk]
    have h3 : p.tauQ * p.k / (p.ρ * p.c) = p.tauQ * (p.k / (p.ρ * p.c)) := by ring
    linarith [h1, h2, h3]
  have hnum_le : 3 * p.l ^ 2 + 3 * p.muSq + 2 * (p.tauQ * p.k / (p.ρ * p.c)) ≤ 10 * p.l ^ 2 := by
    linarith
  have hM0 : gkStabilizationM0 p ≤ 7 := by
    rw [gkStabilizationM0_def, div_le_iff₀ (add_pos hl p.muSq_pos)]
    linarith [p.muSq_pos, htau_k]
  have hcoeff_nn : 0 ≤ 2 * p.k / (p.ρ * p.c) :=
    div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) p.k_pos.le) p.rho_mul_c_pos.le
  have hbeta : gkDecayBeta p = 2 * p.k / (p.ρ * p.c) := by
    rw [gkDecayBeta_def, min_eq_left]
    rw [le_div_iff₀ p.tauQ_pos]
    have h1 : (2 * p.k / (p.ρ * p.c)) * p.tauQ ≤ 4 * p.l ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hτ hcoeff_nn
      have h2 : (2 * p.k / (p.ρ * p.c)) * (2 * p.l ^ 2 * p.ρ * p.c / p.k) = 4 * p.l ^ 2 := by
        field_simp [hp, hc, hk]
        ring
      linarith
    linarith [p.muSq_pos]
  have hnum_pos : 0 < 3 * p.l ^ 2 + 3 * p.muSq + 2 * (p.tauQ * p.k / (p.ρ * p.c)) :=
    add_pos_of_pos_of_nonneg
      (add_pos (mul_pos (by norm_num) hl) (mul_pos (by norm_num) p.muSq_pos))
      (mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg p.tauQ_pos.le p.k_pos.le) p.rho_mul_c_pos.le))
  have hω : (2 * p.k / (p.ρ * p.c)) / (10 * p.l ^ 2) ≤ gkStabilizationOmega p := by
    rw [gkStabilizationOmega_def, hbeta]
    exact div_le_div_of_nonneg_left hcoeff_nn hnum_pos hnum_le
  have hM1 : gkStabilizationM1 p ≤ (5 * p.ρ * p.c) / p.k := by
    rw [gkStabilizationM1_def, div_le_iff₀ (mul_pos (add_pos hl p.muSq_pos)
      (gkStabilizationOmega_pos p))]
    have h1 : p.l ^ 2 ≤ p.l ^ 2 + p.muSq := by linarith [p.muSq_pos]
    have hω0_nn : 0 ≤ (2 * p.k / (p.ρ * p.c)) / (10 * p.l ^ 2) :=
      div_nonneg hcoeff_nn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hl.le)
    have h2 : (p.l ^ 2 + p.muSq) * gkStabilizationOmega p ≥
        p.l ^ 2 * ((2 * p.k / (p.ρ * p.c)) / (10 * p.l ^ 2)) :=
      mul_le_mul h1 hω hω0_nn (add_pos hl p.muSq_pos).le
    have h3 : p.l ^ 2 * ((2 * p.k / (p.ρ * p.c)) / (10 * p.l ^ 2)) * ((5 * p.ρ * p.c) / p.k) =
        1 := by
      have hl1 : p.l ≠ 0 := p.l_pos.ne'
      field_simp [hl1, hp, hc, hk]
      norm_num
    have h5nn : 0 ≤ (5 * p.ρ * p.c) / p.k :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) p.rho_pos.le) p.c_pos.le)
        p.k_pos.le
    nlinarith [mul_le_mul_of_nonneg_right h2 h5nn]
  exact ⟨hM0, hω, hM1⟩

/-- Unconditional non-degenerate intended-domain witnesses for both cases `(i)` (`T₀ ∉ L_*²`)
and `(ii)` (`T₀ ∈ L_*²`) of Theorem  on the benchmark
parameter set `GKParams.section6`. -/
theorem exists_nondegenerate_gk_stabilization_witnesses :
    let p := GKParams.section6
    (∃ U₁ : (gkOperator p).domain,
      (U₁ : PhaseSpace p).temp ∉ zeroMeanL2Submodule p.l ∧
      0 < functionalEnergy p (U₁ : PhaseSpace p) ∧
      ∀ t ≥ 0, functionalEnergy p (gkOrbit p (U₁ : PhaseSpace p) t) ≤
        gkStabilizationM0 p * functionalEnergy p (U₁ : PhaseSpace p) *
          Real.exp (-gkStabilizationOmega p * t) +
        gkStabilizationM1 p * gkBoundaryTermSup p U₁) ∧
    (∃ U₂ : (gkOperator p).domain,
      (U₂ : PhaseSpace p).temp ∈ zeroMeanL2Submodule p.l ∧
      0 < functionalEnergy p (U₂ : PhaseSpace p) ∧
      ∀ t ≥ 0, functionalEnergy p (gkOrbit p (U₂ : PhaseSpace p) t) ≤
        gkStabilizationM0 p * functionalEnergy p (U₂ : PhaseSpace p) *
          Real.exp (-gkStabilizationOmega p * t)) := by
  intro p
  have hmem (u : H1On p.l) : (⟨TauCeti.W1p.value u, 0⟩ : PhaseSpace p) ∈ (gkOperator p).domain :=
    ⟨0, (-p.k) • u, map_zero _, by
      rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, map_zero, smul_zero,
        zero_sub, neg_smul]⟩
  have hpos {u : H1On p.l} (hu : TauCeti.W1p.value u ≠ 0) :
      0 < functionalEnergy p ⟨TauCeti.W1p.value u, 0⟩ := by
    rw [functionalEnergy_eq]
    have h1 := mul_pos (div_pos p.rho_mul_c_pos two_pos) (sq_pos_of_pos (norm_pos_iff.mpr hu))
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    exact h1
  let u₁ : H1On p.l := TauCeti.W1p.const 15
  have hnot₁ : TauCeti.W1p.value u₁ ∉ zeroMeanL2Submodule p.l := by
    rw [mem_zeroMeanL2Submodule_iff]
    have hae : (TauCeti.W1p.value u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 p.l)] fun _ ↦ (15 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (gkInterval p.l : Set ℝ)) (15 : ℝ)] with x h
      rw [TauCeti.W1p.value_const, h, Function.const_apply]
    rw [MeasureTheory.integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr p.l_pos.le), sub_zero]
    exact mul_ne_zero p.l_pos.ne' (by norm_num)
  have hne₁ : TauCeti.W1p.value u₁ ≠ 0 := fun h ↦ hnot₁ (by
    rw [mem_zeroMeanL2Submodule_iff, h, ← meanIntegralCLM_apply, map_zero])
  let u₂ : H1On p.l := TauCeti.W1p.intervalCoord - TauCeti.W1p.const (p.l / 2)
  have hmem₂ : TauCeti.W1p.value u₂ ∈ zeroMeanL2Submodule p.l := by
    rw [mem_zeroMeanL2Submodule_iff]
    have hae : (TauCeti.W1p.value u₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 p.l)]
        fun x ↦ x - p.l / 2 := by
      filter_upwards [TauCeti.W1p.value_sub_ae (TauCeti.W1p.intervalCoord (a := 0) (b := p.l)
          (p := 2)) (TauCeti.W1p.const (p.l / 2)),
        TauCeti.W1p.value_intervalCoord (a := 0) (b := p.l) (p := 2),
        Lp.coeFn_const 2 (volume.restrict (gkInterval p.l : Set ℝ)) (p.l / 2)] with x hs hi hc
      rw [hs, Pi.sub_apply, hi, TauCeti.W1p.value_const, hc, Function.const_apply]
    have hd (x : ℝ) : HasDerivAt (fun t ↦ t ^ 2 / 2 - p.l / 2 * t) (x - p.l / 2) x :=
      (((hasDerivAt_pow 2 x).div_const 2).sub
        ((hasDerivAt_id x).const_mul (p.l / 2))).congr_deriv (by norm_num)
    rw [MeasureTheory.integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le p.l_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        (Continuous.intervalIntegrable (by fun_prop) 0 p.l)]
    ring
  have hne₂ : TauCeti.W1p.value u₂ ≠ 0 := fun h ↦ by
    have hu0 : u₂ = 0 := H1On.ext_value (h.trans (by rw [← TauCeti.W1p.valueL_apply, map_zero]))
    have h0 := congrArg (fun f : H1On p.l ↦
      TauCeti.W1p.intervalRepresentativeL p.l_pos f ⟨0, left_mem_Icc.mpr p.l_pos.le⟩) hu0
    simp only [u₂, map_sub, map_zero, ContinuousMap.coe_sub, ContinuousMap.coe_zero, Pi.sub_apply,
      Pi.zero_apply, TauCeti.W1p.intervalRepresentativeL_intervalCoord,
      TauCeti.W1p.intervalRepresentativeL_const, ContinuousMap.const_apply] at h0
    linarith [p.l_pos]
  exact ⟨⟨⟨_, hmem u₁⟩, hnot₁, hpos hne₁, fun _ ht ↦ gk_uniform_exponential_decay p _ ht⟩,
    ⟨⟨_, hmem u₂⟩, hmem₂, hpos hne₂,
      fun _ ht ↦ gk_uniform_exponential_decay_zeroMean p _ hmem₂ ht⟩⟩

end Papers.arxiv_2207_05716
