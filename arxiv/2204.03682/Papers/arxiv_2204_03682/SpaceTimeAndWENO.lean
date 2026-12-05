module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Nakao, Jiajie Chen, Jingmei Qiu, "An
   Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for solving convection and
   convection-diffusion equations", arXiv:2204.03682v1, https://arxiv.org/abs/2204.03682v1, DOI:
   https://doi.org/10.1016/j.jcp.2022.111589. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03682.Defs
public import PaperLib.NumericalAnalysis.FiniteVolume.WENO
public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Space-Time Formulation, WENO-AO(5,3) Remapping, Pullback, and Five-Point Laplacian

Formalization of Sections 2.1–2.4 and 3.1 of Nakao–Chen–Qiu (`ELRKFV_paper.tex:117-277, 415-453`):

1. **Space-time Reynolds transport, semi-discrete equations, and Remark 1**:
   moving-boundary Leibniz differentiation (`hasDerivAt_movingIntervalIntegral`,
   `hasDerivWithinAt_movingIntervalIntegral`), semi-discrete pure convection
   (`\eqref{semidiscrete1}` and `\eqref{semidiscrete0}`) and convection-diffusion
   (`\eqref{semidiscrete3}`), zero-speed reduction to Eulerian RK-FV (Remark 1), and periodic
   Rankine–Hugoniot partition length.
2. **WENO-AO(5,3) spatial reconstruction and Algorithm 1**:
   fifth-order central polynomial `weno5CentralPoly` with exact cell-average interpolation,
   interface flux evaluation, and second-derivative cell average (`\eqref{5stencil}`);
   adaptive-order CWENO polynomial `wenoAO53Poly` preserving cell averages and constants;
   piecewise-polynomial remapping `wenoAOIntegralRemap` / `wenoAOIntegralRemapPeriodic`
   (Algorithm 1, `\eqref{WENOAO}`), equivalence to cell-wise overlap sums, and exact
   arbitrary-CFL periodic mass conservation.
3. **Nonuniform-to-uniform pullback (Section 2.3)**:
   endpoint interpolation, strict monotonicity, bijectivity, Jacobian, and exact equality of the
   auxiliary uniform cell averages `auxiliaryUniformAvg` and traceback cell averages
   `tracebackCellAvg` (`\eqref{eq: transform}`).
4. **Five-point cell-average Laplacian (Section 3.1, `\eqref{5stencil}`)**:
   exactness on cell averages of degree-`≤ 5` polynomials, `O(Δx⁴)` Taylor accuracy for `C⁶`
   profiles, zero periodic sum, matrix `fivePointLaplacianMatrix` (`D₄`), exact sum-of-squares
   dissipation identity, positive definiteness of `I - α • D₄` (`α ≥ 0`), and unique solvability
   of the implicit Algorithm 5 linear system.
-/

public section

namespace Papers.arxiv_2204_03682

open MeasureTheory Filter Set Topology Polynomial
open NumericalAnalysis NumericalAnalysis.FiniteVolume
open scoped Matrix

/-! ### 1. Space-Time Reynolds Transport, Semi-Discrete Formulations, and Remark 1 -/

section SpaceTimeTransport

/-- Moving-boundary Leibniz rule on `[t₁, t₂] × [A, B]` for `u : ℝ → ℝ → ℝ` (`u t x`). -/
theorem hasDerivWithinAt_movingIntervalIntegral {u ut : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    {A B t₁ t₂ t₀ νa νb : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc t₁ t₂ ×ˢ Icc A B))
    (hut : ContinuousOn (Function.uncurry ut) (Icc t₁ t₂ ×ˢ Icc A B))
    (hderiv : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc A B,
      HasDerivWithinAt (fun τ ↦ u τ x) (ut t x) (Icc t₁ t₂) t)
    (ht₀ : t₀ ∈ Icc t₁ t₂)
    (ha_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, a t ∈ Icc A B)
    (hb_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, b t ∈ Icc A B)
    (ha : HasDerivWithinAt a νa (Icc t₁ t₂) t₀)
    (hb : HasDerivWithinAt b νb (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in a t..b t, u t x)
      ((∫ x in a t₀..b t₀, ut t₀ x) + νb * u t₀ (b t₀) - νa * u t₀ (a t₀))
      (Icc t₁ t₂) t₀ := by
  have hmap : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (Icc A B ×ˢ Icc t₁ t₂) (Icc t₁ t₂ ×ˢ Icc A B) := fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hF : ContinuousOn (Function.uncurry fun x t ↦ u t x) (Icc A B ×ˢ Icc t₁ t₂) :=
    hu.comp continuous_swap.continuousOn hmap
  have hFt : ContinuousOn (Function.uncurry fun x t ↦ ut t x) (Icc A B ×ˢ Icc t₁ t₂) :=
    hut.comp continuous_swap.continuousOn hmap
  exact (intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hF hFt
    (fun x hx t ht ↦ hderiv t ht x hx) ht₀ ha_mem hb_mem ha hb).congr_deriv (by ring)

/-- Two-sided moving-boundary Leibniz differentiation rule for `u : ℝ → ℝ → ℝ` (`u t x`) on
`[t₀ - δ, t₀ + δ] × [A, B]` (`δ > 0`). -/
theorem hasDerivAt_movingIntervalIntegral {u ut : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    {A B δ t₀ νa νb : ℝ} (hδ : 0 < δ)
    (hu : ContinuousOn (Function.uncurry u) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (hut : ContinuousOn (Function.uncurry ut) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (hderiv : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Icc A B,
      HasDerivAt (fun τ ↦ u τ x) (ut t x) t)
    (ha_mem : ∀ᶠ t in 𝓝 t₀, a t ∈ Icc A B)
    (hb_mem : ∀ᶠ t in 𝓝 t₀, b t ∈ Icc A B)
    (ha : HasDerivAt a νa t₀) (hb : HasDerivAt b νb t₀) :
    HasDerivAt (fun t ↦ ∫ x in a t..b t, u t x)
      ((∫ x in a t₀..b t₀, ut t₀ x) + νb * u t₀ (b t₀) - νa * u t₀ (a t₀)) t₀ := by
  have hmap : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B) :=
    fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hF : ContinuousOn (Function.uncurry fun x t ↦ u t x)
      (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)) := hu.comp continuous_swap.continuousOn hmap
  have hFt : ContinuousOn (Function.uncurry fun x t ↦ ut t x)
      (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)) := hut.comp continuous_swap.continuousOn hmap
  exact (intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hF hFt
    (fun x hx t ht ↦ hderiv t ht x hx) ha_mem hb_mem ha hb).congr_deriv (by ring)

private theorem integral_neg_deriv_comp {u ux ut f f' : ℝ → ℝ} {a b : ℝ}
    (hut_int : IntervalIntegrable ut volume a b)
    (hux : ∀ x ∈ uIcc a b, HasDerivAt u (ux x) x)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' (u x)) (u x))
    (hpde : ∀ x ∈ uIcc a b, ut x + f' (u x) * ux x = 0) :
    ∫ x in a..b, ut x = -(f (u b) - f (u a)) := by
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun ξ ↦ f (u ξ)) (-ut x) x := fun x hx ↦ by
    have heq : f' (u x) * ux x = -ut x := by linarith [hpde x hx]
    simpa [Function.comp_def, heq] using (hf x hx).comp x (hux x hx)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hut_int.neg
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Semi-discrete pure-convection conservation identity along characteristic tracelines. -/
theorem hasDerivAt_semidiscrete_pureConvection {u ut : ℝ → ℝ → ℝ} {ux : ℝ → ℝ}
    {f f' : ℝ → ℝ} {xL0 xR0 νL νR tn dt A B δ t₀ : ℝ} (hδ : 0 < δ)
    (hu : ContinuousOn (Function.uncurry u) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (hut : ContinuousOn (Function.uncurry ut) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (hderiv_t : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Icc A B,
      HasDerivAt (fun τ ↦ u τ x) (ut t x) t)
    (hxL_mem : ∀ᶠ t in 𝓝 t₀, charTraceline xL0 νL tn dt t ∈ Icc A B)
    (hxR_mem : ∀ᶠ t in 𝓝 t₀, charTraceline xR0 νR tn dt t ∈ Icc A B)
    (hux : ∀ x ∈ uIcc (charTraceline xL0 νL tn dt t₀) (charTraceline xR0 νR tn dt t₀),
      HasDerivAt (fun ξ ↦ u t₀ ξ) (ux x) x)
    (hf : ∀ x ∈ uIcc (charTraceline xL0 νL tn dt t₀) (charTraceline xR0 νR tn dt t₀),
      HasDerivAt f (f' (u t₀ x)) (u t₀ x))
    (hpde : ∀ x ∈ uIcc (charTraceline xL0 νL tn dt t₀) (charTraceline xR0 νR tn dt t₀),
      ut t₀ x + f' (u t₀ x) * ux x = 0) :
    HasDerivAt (fun t ↦ ∫ x in charTraceline xL0 νL tn dt t..charTraceline xR0 νR tn dt t, u t x)
      (-(modifiedFlux f νR (u t₀ (charTraceline xR0 νR tn dt t₀)) -
        modifiedFlux f νL (u t₀ (charTraceline xL0 νL tn dt t₀)))) t₀ := by
  have ht0 : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hut_slice : ContinuousOn (ut t₀) (Icc A B) :=
    hut.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht0, hx⟩
  have hut_int : IntervalIntegrable (ut t₀) volume
      (charTraceline xL0 νL tn dt t₀) (charTraceline xR0 νR tn dt t₀) :=
    (hut_slice.mono (uIcc_subset_Icc hxL_mem.self_of_nhds
      hxR_mem.self_of_nhds)).intervalIntegrable
  have hint_ut := integral_neg_deriv_comp hut_int hux hf hpde
  refine (hasDerivAt_movingIntervalIntegral hδ hu hut hderiv_t hxL_mem hxR_mem
    (hasDerivAt_charTraceline xL0 νL tn dt t₀)
    (hasDerivAt_charTraceline xR0 νR tn dt t₀)).congr_deriv ?_
  rw [hint_ut, modifiedFlux_apply, modifiedFlux_apply]
  ring

/-- Integral space-time divergence identity for pure convection on `[tn, tn + dt]` (`0 ≤ dt`). -/
theorem semidiscrete_integral_pureConvection {u ut ux : ℝ → ℝ → ℝ}
    {f f' : ℝ → ℝ} {xL0 xR0 νL νR tn dt A B : ℝ} (hdt : 0 ≤ dt)
    (hu : ContinuousOn (Function.uncurry u) (Icc tn (tn + dt) ×ˢ Icc A B))
    (hut : ContinuousOn (Function.uncurry ut) (Icc tn (tn + dt) ×ˢ Icc A B))
    (hderiv_t : ∀ t ∈ Icc tn (tn + dt), ∀ x ∈ Icc A B,
      HasDerivWithinAt (fun τ ↦ u τ x) (ut t x) (Icc tn (tn + dt)) t)
    (hxL_mem : ∀ t ∈ Icc tn (tn + dt), charTraceline xL0 νL tn dt t ∈ Icc A B)
    (hxR_mem : ∀ t ∈ Icc tn (tn + dt), charTraceline xR0 νR tn dt t ∈ Icc A B)
    (hf_cont : Continuous f)
    (hux : ∀ t ∈ Ioo tn (tn + dt),
      ∀ x ∈ uIcc (charTraceline xL0 νL tn dt t) (charTraceline xR0 νR tn dt t),
        HasDerivAt (fun ξ ↦ u t ξ) (ux t x) x)
    (hf : ∀ t ∈ Ioo tn (tn + dt),
      ∀ x ∈ uIcc (charTraceline xL0 νL tn dt t) (charTraceline xR0 νR tn dt t),
        HasDerivAt f (f' (u t x)) (u t x))
    (hpde : ∀ t ∈ Ioo tn (tn + dt),
      ∀ x ∈ uIcc (charTraceline xL0 νL tn dt t) (charTraceline xR0 νR tn dt t),
        ut t x + f' (u t x) * ux t x = 0) :
    (∫ x in xL0..xR0, u (tn + dt) x) -
      (∫ x in (tracebackFace xL0 νL dt)..(tracebackFace xR0 νR dt), u tn x) =
      -((∫ t in tn..(tn + dt), modifiedFlux f νR (u t (charTraceline xR0 νR tn dt t))) -
        (∫ t in tn..(tn + dt), modifiedFlux f νL (u t (charTraceline xL0 νL tn dt t)))) := by
  let xL : ℝ → ℝ := charTraceline xL0 νL tn dt
  let xR : ℝ → ℝ := charTraceline xR0 νR tn dt
  let Φ : ℝ → ℝ := fun t ↦ ∫ x in xL t..xR t, u t x
  let FR : ℝ → ℝ := fun t ↦ modifiedFlux f νR (u t (xR t))
  let FL : ℝ → ℝ := fun t ↦ modifiedFlux f νL (u t (xL t))
  have hxL_cont : Continuous xL := by
    have : xL = fun t ↦ tracebackFace xL0 νL dt + νL * (t - tn) :=
      funext (charTraceline_apply xL0 νL tn dt)
    rw [this]; fun_prop
  have hxR_cont : Continuous xR := by
    have : xR = fun t ↦ tracebackFace xR0 νR dt + νR * (t - tn) :=
      funext (charTraceline_apply xR0 νR tn dt)
    rw [this]; fun_prop
  have hΦ_cont : ContinuousOn Φ (Icc tn (tn + dt)) :=
    intervalIntegral.continuousOn_integral_of_continuousOn
      (hu.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)
      hxL_cont.continuousOn hxR_cont.continuousOn hxL_mem hxR_mem
  have hFL_int : IntervalIntegrable FL volume tn (tn + dt) := by
    have hcont : ContinuousOn FL (Icc tn (tn + dt)) := by
      have huL : ContinuousOn (fun t ↦ u t (xL t)) (Icc tn (tn + dt)) :=
        hu.comp (continuousOn_id.prodMk hxL_cont.continuousOn) fun t ht ↦ ⟨ht, hxL_mem t ht⟩
      have : FL = fun t ↦ f (u t (xL t)) - νL * u t (xL t) :=
        funext fun t ↦ modifiedFlux_apply f νL _
      rw [this]; exact (hf_cont.comp_continuousOn huL).sub (continuousOn_const.mul huL)
    exact (hcont.mono (uIcc_of_le (le_add_of_nonneg_right hdt) ▸ Subset.rfl)).intervalIntegrable
  have hFR_int : IntervalIntegrable FR volume tn (tn + dt) := by
    have hcont : ContinuousOn FR (Icc tn (tn + dt)) := by
      have huR : ContinuousOn (fun t ↦ u t (xR t)) (Icc tn (tn + dt)) :=
        hu.comp (continuousOn_id.prodMk hxR_cont.continuousOn) fun t ht ↦ ⟨ht, hxR_mem t ht⟩
      have : FR = fun t ↦ f (u t (xR t)) - νR * u t (xR t) :=
        funext fun t ↦ modifiedFlux_apply f νR _
      rw [this]; exact (hf_cont.comp_continuousOn huR).sub (continuousOn_const.mul huR)
    exact (hcont.mono (uIcc_of_le (le_add_of_nonneg_right hdt) ▸ Subset.rfl)).intervalIntegrable
  have hΦ_deriv : ∀ t ∈ Ioo tn (tn + dt),
      HasDerivWithinAt Φ (-(FR t - FL t)) (Ioi t) t := fun t ht ↦ by
    have ht_icc : t ∈ Icc tn (tn + dt) := Ioo_subset_Icc_self ht
    have hut_slice : ContinuousOn (ut t) (Icc A B) :=
      hut.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht_icc, hx⟩
    have hut_int : IntervalIntegrable (ut t) volume (xL t) (xR t) :=
      (hut_slice.mono (uIcc_subset_Icc (hxL_mem t ht_icc) (hxR_mem t ht_icc))).intervalIntegrable
    have hint_ut := integral_neg_deriv_comp hut_int (hux t ht) (hf t ht) (hpde t ht)
    have hleib := hasDerivWithinAt_movingIntervalIntegral hu hut hderiv_t ht_icc
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ hxL_mem τ hτ)
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ hxR_mem τ hτ)
      (hasDerivAt_charTraceline xL0 νL tn dt t).hasDerivWithinAt
      (hasDerivAt_charTraceline xR0 νR tn dt t).hasDerivWithinAt
    have hleib' : HasDerivWithinAt Φ (-(FR t - FL t)) (Icc tn (tn + dt)) t := by
      refine hleib.congr_deriv ?_
      rw [hint_ut]; simp only [FR, FL, modifiedFlux_apply]; ring
    exact (hleib'.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (le_add_of_nonneg_right hdt) hΦ_cont hΦ_deriv (hFR_int.sub hFL_int).neg
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_sub hFR_int hFL_int] at hftc
  have hΦ_r : Φ (tn + dt) = ∫ x in xL0..xR0, u (tn + dt) x := by
    simp only [Φ, xL, xR, charTraceline_right]
  have hΦ_l : Φ tn = ∫ x in (tracebackFace xL0 νL dt)..(tracebackFace xR0 νR dt), u tn x := by
    simp only [Φ, xL, xR, charTraceline_left]
  rw [hΦ_r, hΦ_l] at hftc
  exact hftc.symm

/-- Semi-discrete convection-diffusion conservation identity along characteristic tracelines. -/
theorem hasDerivAt_semidiscrete_convDiff {u ut uxx g : ℝ → ℝ → ℝ} {ux : ℝ → ℝ}
    {f f' : ℝ → ℝ} {ε xL0 xR0 νL νR tn dt A B δ t₀ : ℝ} (hδ : 0 < δ)
    (hu : ContinuousOn (Function.uncurry u) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (hut : ContinuousOn (Function.uncurry ut) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
    (hderiv_t : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Icc A B,
      HasDerivAt (fun τ ↦ u τ x) (ut t x) t)
    (hxL_mem : ∀ᶠ t in 𝓝 t₀, charTraceline xL0 νL tn dt t ∈ Icc A B)
    (hxR_mem : ∀ᶠ t in 𝓝 t₀, charTraceline xR0 νR tn dt t ∈ Icc A B)
    (huxx_cont : ContinuousOn (uxx t₀) (Icc A B))
    (hg_cont : ContinuousOn (g t₀) (Icc A B))
    (hux : ∀ x ∈ uIcc (charTraceline xL0 νL tn dt t₀) (charTraceline xR0 νR tn dt t₀),
      HasDerivAt (fun ξ ↦ u t₀ ξ) (ux x) x)
    (hf : ∀ x ∈ uIcc (charTraceline xL0 νL tn dt t₀) (charTraceline xR0 νR tn dt t₀),
      HasDerivAt f (f' (u t₀ x)) (u t₀ x))
    (hpde : ∀ x ∈ uIcc (charTraceline xL0 νL tn dt t₀) (charTraceline xR0 νR tn dt t₀),
      ut t₀ x + f' (u t₀ x) * ux x = ε * uxx t₀ x + g t₀ x) :
    HasDerivAt (fun t ↦ ∫ x in charTraceline xL0 νL tn dt t..charTraceline xR0 νR tn dt t, u t x)
      (-(modifiedFlux f νR (u t₀ (charTraceline xR0 νR tn dt t₀)) -
          modifiedFlux f νL (u t₀ (charTraceline xL0 νL tn dt t₀))) +
        ε * (∫ x in charTraceline xL0 νL tn dt t₀..charTraceline xR0 νR tn dt t₀, uxx t₀ x) +
        ∫ x in charTraceline xL0 νL tn dt t₀..charTraceline xR0 νR tn dt t₀, g t₀ x) t₀ := by
  let xL0t := charTraceline xL0 νL tn dt t₀
  let xR0t := charTraceline xR0 νR tn dt t₀
  have hsub := uIcc_subset_Icc hxL_mem.self_of_nhds hxR_mem.self_of_nhds
  have ht0 : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hut_slice : ContinuousOn (ut t₀) (Icc A B) :=
    hut.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht0, hx⟩
  have hut_int : IntervalIntegrable (ut t₀) volume xL0t xR0t :=
    (hut_slice.mono hsub).intervalIntegrable
  have huxx_int : IntervalIntegrable (uxx t₀) volume xL0t xR0t :=
    (huxx_cont.mono hsub).intervalIntegrable
  have hg_int : IntervalIntegrable (g t₀) volume xL0t xR0t :=
    (hg_cont.mono hsub).intervalIntegrable
  have hderiv_fx : ∀ x ∈ uIcc xL0t xR0t,
      HasDerivAt (fun ξ ↦ f (u t₀ ξ)) (ε * uxx t₀ x + g t₀ x - ut t₀ x) x := fun x hx ↦ by
    have heq : f' (u t₀ x) * ux x = ε * uxx t₀ x + g t₀ x - ut t₀ x := by linarith [hpde x hx]
    simpa [Function.comp_def, heq] using (hf x hx).comp x (hux x hx)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_fx
    (((huxx_int.const_mul ε).add hg_int).sub hut_int)
  rw [intervalIntegral.integral_sub ((huxx_int.const_mul ε).add hg_int) hut_int,
    intervalIntegral.integral_add (huxx_int.const_mul ε) hg_int,
    intervalIntegral.integral_const_mul] at hftc
  have hint_ut : ∫ x in xL0t..xR0t, ut t₀ x =
      -(f (u t₀ xR0t) - f (u t₀ xL0t)) +
        ε * (∫ x in xL0t..xR0t, uxx t₀ x) + ∫ x in xL0t..xR0t, g t₀ x := by linarith
  refine (hasDerivAt_movingIntervalIntegral hδ hu hut hderiv_t hxL_mem hxR_mem
    (hasDerivAt_charTraceline xL0 νL tn dt t₀)
    (hasDerivAt_charTraceline xR0 νR tn dt t₀)).congr_deriv ?_
  change (∫ x in xL0t..xR0t, ut t₀ x) + νR * u t₀ xR0t - νL * u t₀ xL0t = _
  rw [hint_ut, modifiedFlux_apply, modifiedFlux_apply]
  ring

/-! #### Remark 1: Reduction to Standard Eulerian RK-FV at Zero Speed -/

theorem tracebackFace_zero_speed (x dt : ℝ) : tracebackFace x 0 dt = x := by
  simp [tracebackFace_apply]

theorem charTraceline_zero_speed (x tn dt t : ℝ) :
    charTraceline x 0 tn dt t = x := by
  simp [charTraceline_apply, tracebackFace_apply]

theorem modifiedFlux_zero_speed (f : ℝ → ℝ) (uVal : ℝ) :
    modifiedFlux f 0 uVal = f uVal := by
  simp [modifiedFlux_apply]

@[simp] theorem laxFriedrichsModifiedFlux_zero_speed (f : ℝ → ℝ) (α uL uR : ℝ) :
    laxFriedrichsModifiedFlux f 0 α uL uR = laxFriedrichsFlux f α uL uR := by
  have hf0 : modifiedFlux f 0 = f := funext (modifiedFlux_zero_speed f)
  rw [laxFriedrichsModifiedFlux_def, hf0]

/-- If cell averages `ū : ℤ → ℝ` are `N`-periodic, then the Rankine–Hugoniot interface speeds are
also `N`-periodic. -/
theorem rankineHugoniotSpeed_periodic (f : ℝ → ℝ) {uBar : ℤ → ℝ} {N : ℕ}
    (hu : ∀ j : ℤ, uBar (j + (N : ℤ)) = uBar j) (j : ℤ) :
    rankineHugoniotSpeed f (uBar (j + (N : ℤ))) (uBar (j + (N : ℤ) + 1)) =
      rankineHugoniotSpeed f (uBar j) (uBar (j + 1)) := by
  have h1 : uBar (j + (N : ℤ) + 1) = uBar (j + 1) := by
    rw [show j + (N : ℤ) + 1 = (j + 1) + (N : ℤ) by omega, hu]
  rw [hu j, h1]

/-- Exact total length of the periodic traceback cells over `j = 1, ..., N`:
`∑ j ∈ Icc 1 N, Δx̃_j(t^n) = N * Δx` whenever the interface speeds `ν` are `N`-periodic. -/
theorem sum_tracebackWidth_periodic (a dx dt : ℝ) {ν : ℤ → ℝ} {N : ℕ}
    (hν : ∀ j : ℤ, ν (j + (N : ℤ)) = ν j) :
    ∑ j ∈ Finset.Icc 1 (N : ℤ),
        tracebackWidth
          (tracebackFace (gridFace a dx (j - 1)) (ν (j - 1)) dt)
          (tracebackFace (gridFace a dx j) (ν j) dt) =
      (N : ℝ) * dx := by
  by_cases hN : N = 0
  · subst hN; simp
  · let F : ℤ → ℝ := fun j ↦ tracebackFace (gridFace a dx j) (ν j) dt
    have hsum :
        ∑ j ∈ Finset.Icc 1 (N : ℤ), tracebackWidth (F (j - 1)) (F j) = F (N : ℤ) - F 0 := by
      simp only [tracebackWidth_apply]; exact sum_Icc_sub_pred_int F (by omega)
    have hνN : ν (N : ℤ) = ν 0 := by simpa using hν 0
    rw [hsum]
    simp only [F, tracebackFace_apply, gridFace_apply, hνN, Int.cast_natCast, Int.cast_zero,
      zero_mul, add_zero]
    ring

/-- Corollary of `sum_tracebackWidth_periodic` for Rankine–Hugoniot speeds induced by `N`-periodic
cell averages `ū : ℤ → ℝ`. -/
theorem sum_tracebackWidth_rankineHugoniot_periodic (f : ℝ → ℝ) (a dx dt : ℝ) {uBar : ℤ → ℝ}
    {N : ℕ} (hu : ∀ j : ℤ, uBar (j + (N : ℤ)) = uBar j) :
    ∑ j ∈ Finset.Icc 1 (N : ℤ),
        tracebackWidth
          (tracebackFace (gridFace a dx (j - 1))
            (rankineHugoniotSpeed f (uBar (j - 1)) (uBar j)) dt)
          (tracebackFace (gridFace a dx j)
            (rankineHugoniotSpeed f (uBar j) (uBar (j + 1))) dt) =
      (N : ℝ) * dx := by
  let ν : ℤ → ℝ := fun j ↦ rankineHugoniotSpeed f (uBar j) (uBar (j + 1))
  have hν : ∀ j : ℤ, ν (j + (N : ℤ)) = ν j := fun j ↦ rankineHugoniotSpeed_periodic f hu j
  simpa only [ν, show ∀ j : ℤ, j - 1 + 1 = j by intro j; omega] using
    sum_tracebackWidth_periodic a dx dt hν

end SpaceTimeTransport

/-! ### 2. WENO-AO(5,3) Spatial Reconstruction and Algorithm 1 -/

section WENOAO53

/-- Unique degree-`≤ 4` polynomial interpolating the five uniform cell averages `v 0, ..., v 4` on
`[-5/2, -3/2], ..., [3/2, 5/2]` in normalized coordinate `η = (x - x_j) / Δx`. -/
noncomputable def weno5CentralPoly (v : Fin 5 → ℝ) : Polynomial ℝ :=
  let c0 : ℝ := (9 * v 0 - 116 * v 1 + 2134 * v 2 - 116 * v 3 + 9 * v 4) / 1920
  let c1 : ℝ := (5 * v 0 - 34 * v 1 + 34 * v 3 - 5 * v 4) / 48
  let c2 : ℝ := -(v 0 - 12 * v 1 + 22 * v 2 - 12 * v 3 + v 4) / 16
  let c3 : ℝ := -(v 0 - 2 * v 1 + 2 * v 3 - v 4) / 12
  let c4 : ℝ := (v 0 - 4 * v 1 + 6 * v 2 - 4 * v 3 + v 4) / 24
  C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4

theorem weno5CentralPoly_def (v : Fin 5 → ℝ) :
    weno5CentralPoly v =
      C ((9 * v 0 - 116 * v 1 + 2134 * v 2 - 116 * v 3 + 9 * v 4) / 1920) +
        C ((5 * v 0 - 34 * v 1 + 34 * v 3 - 5 * v 4) / 48) * X +
        C (-(v 0 - 12 * v 1 + 22 * v 2 - 12 * v 3 + v 4) / 16) * X ^ 2 +
        C (-(v 0 - 2 * v 1 + 2 * v 3 - v 4) / 12) * X ^ 3 +
        C ((v 0 - 4 * v 1 + 6 * v 2 - 4 * v 3 + v 4) / 24) * X ^ 4 := by rfl

private theorem integral_quartic_eval (c₀ c₁ c₂ c₃ c₄ a b : ℝ) :
    ∫ η in a..b, (c₀ + c₁ * η + c₂ * η ^ 2 + c₃ * η ^ 3 + c₄ * η ^ 4) =
      c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) + c₂ * ((b ^ 3 - a ^ 3) / 3) +
        c₃ * ((b ^ 4 - a ^ 4) / 4) + c₄ * ((b ^ 5 - a ^ 5) / 5) := by
  have hi : ∀ k : ℕ, ∀ c : ℝ,
      IntervalIntegrable (fun η : ℝ ↦ c * η ^ k) volume a b := fun k c ↦
    (continuous_const.mul (continuous_pow k)).intervalIntegrable a b
  have hsum_fn : (fun η : ℝ ↦ c₀ + c₁ * η + c₂ * η ^ 2 + c₃ * η ^ 3 + c₄ * η ^ 4) =
      fun η ↦ c₀ + c₁ * η ^ 1 + c₂ * η ^ 2 + c₃ * η ^ 3 + c₄ * η ^ 4 := by ext η; ring
  rw [hsum_fn,
    intervalIntegral.integral_add
      ((((intervalIntegrable_const.add (hi 1 c₁)).add (hi 2 c₂)).add (hi 3 c₃))) (hi 4 c₄),
    intervalIntegral.integral_add
      (((intervalIntegrable_const.add (hi 1 c₁)).add (hi 2 c₂))) (hi 3 c₃),
    intervalIntegral.integral_add (intervalIntegrable_const.add (hi 1 c₁)) (hi 2 c₂),
    intervalIntegral.integral_add intervalIntegrable_const (hi 1 c₁),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num; ring

/-- Exact cell-average interpolation of `weno5CentralPoly` on all five stencil cells `m : Fin 5`.
-/
theorem intervalIntegral_weno5CentralPoly (m : Fin 5) (v : Fin 5 → ℝ) :
    ∫ η in (((m : ℝ) - 2) - 1 / 2)..(((m : ℝ) - 2) + 1 / 2),
      (weno5CentralPoly v).eval η = v m := by
  fin_cases m <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, weno5CentralPoly_def,
      eval_add, eval_mul, eval_C, eval_X, eval_pow] <;>
    rw [integral_quartic_eval] <;>
    exact by ring_nf; rfl

/-- Evaluating `weno5CentralPoly v` at `η = 1 / 2` yields `weno5LinearFlux v`. -/
theorem weno5CentralPoly_eval_half (v : Fin 5 → ℝ) :
    (weno5CentralPoly v).eval (1 / 2) = weno5LinearFlux v := by
  rw [weno5CentralPoly_def, weno5LinearFlux_def]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- Constant reproduction of `weno5CentralPoly`. -/
@[simp] theorem weno5CentralPoly_const (c : ℝ) :
    weno5CentralPoly (fun _ ↦ c) = C c := by
  rw [weno5CentralPoly_def]
  rw [show (9 * c - 116 * c + 2134 * c - 116 * c + 9 * c) / 1920 = c by ring,
    show (5 * c - 34 * c + 34 * c - 5 * c) / 48 = 0 by ring,
    show -(c - 12 * c + 22 * c - 12 * c + c) / 16 = 0 by ring,
    show -(c - 2 * c + 2 * c - c) / 12 = 0 by ring,
    show (c - 4 * c + 6 * c - 4 * c + c) / 24 = 0 by ring]
  simp

/-- Exact cell-average second-derivative formula for `weno5CentralPoly`. -/
theorem intervalIntegral_derivative_two_weno5CentralPoly (v : Fin 5 → ℝ) :
    ∫ η in (-1 / 2 : ℝ)..(1 / 2), (Polynomial.derivative^[2] (weno5CentralPoly v)).eval η =
      -(1 / 12 : ℝ) * v 0 + (4 / 3 : ℝ) * v 1 - (5 / 2 : ℝ) * v 2 +
        (4 / 3 : ℝ) * v 3 - (1 / 12 : ℝ) * v 4 := by
  have hd2 : ∀ η : ℝ,
      (Polynomial.derivative^[2] (weno5CentralPoly v)).eval η =
        (-(v 0 - 12 * v 1 + 22 * v 2 - 12 * v 3 + v 4) / 8) +
        (-(v 0 - 2 * v 1 + 2 * v 3 - v 4) / 2) * η +
        ((v 0 - 4 * v 1 + 6 * v 2 - 4 * v 3 + v 4) / 2) * η ^ 2 +
        (0 : ℝ) * η ^ 3 + (0 : ℝ) * η ^ 4 := fun η ↦ by
    rw [weno5CentralPoly_def]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
      map_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
      derivative_X_pow, mul_one, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    norm_num; ring
  simp_rw [hd2]
  rw [integral_quartic_eval]
  ring

/-- WENO-AO(5,3) reconstruction polynomial in normalized coordinate `η ∈ [-1/2, 1/2]`. -/
noncomputable def wenoAO53Poly (ε : ℝ) (lam si : Fin 4 → ℝ) (v : Fin 5 → ℝ) : Polynomial ℝ :=
  cwenoRecon ε (wenoZTau si) lam si (weno5CentralPoly v) (fun k ↦ weno5SubPoly k v)

theorem wenoAO53Poly_def (ε : ℝ) (lam si : Fin 4 → ℝ) (v : Fin 5 → ℝ) :
    wenoAO53Poly ε lam si v =
      cwenoRecon ε (wenoZTau si) lam si (weno5CentralPoly v) (fun k ↦ weno5SubPoly k v) := by
  rfl

private noncomputable def centerCellAvgMap : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ η in (-1 / 2 : ℝ)..(1 / 2), p.eval η
  map_add' p q := by
    simp only [eval_add]
    exact intervalIntegral.integral_add
      (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)
  map_smul' c p := by
    have hev : (fun η : ℝ ↦ (c • p).eval η) = fun η ↦ c * p.eval η := by
      ext η; simp [smul_eq_C_mul]
    simp only [RingHom.id_apply, smul_eq_mul, hev]
    exact intervalIntegral.integral_const_mul c _

/-- Exact central cell-average conservation of `wenoAO53Poly` via `cwenoRecon_map_linear`. -/
theorem intervalIntegral_wenoAO53Poly_center {ε : ℝ} {lam si : Fin 4 → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1) (hlam0 : lam 0 ≠ 0)
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (v : Fin 5 → ℝ) :
    ∫ η in (-1 / 2 : ℝ)..(1 / 2), (wenoAO53Poly ε lam si v).eval η = v 2 := by
  have hOpt : centerCellAvgMap (weno5CentralPoly v) = v 2 := by
    have h := intervalIntegral_weno5CentralPoly 2 v
    rwa [show ((2 : Fin 5) : ℝ) - 2 - 1 / 2 = -1 / 2 by norm_num,
      show ((2 : Fin 5) : ℝ) - 2 + 1 / 2 = 1 / 2 by norm_num] at h
  have hDir : ∀ k : Fin 3, centerCellAvgMap (weno5SubPoly k v) = v 2 := fun k ↦ by
    let m : Fin 3 := ⟨2 - k.1, by omega⟩
    have hsub := intervalIntegral_weno5SubPoly k m v
    have hlo : ((k : ℝ) + (m : ℝ) - 2) - 1 / 2 = -1 / 2 := by fin_cases k <;> norm_num [m]
    have hhi : ((k : ℝ) + (m : ℝ) - 2) + 1 / 2 = 1 / 2 := by fin_cases k <;> norm_num [m]
    have hidx : (⟨k.1 + m.1, by omega⟩ : Fin 5) = 2 := by fin_cases k <;> rfl
    rwa [hlo, hhi, hidx] at hsub
  rw [wenoAO53Poly_def]
  exact cwenoRecon_map_linear centerCellAvgMap hlam hsum hlam0
    (wenoZTau_nonneg si) hε hsi hOpt hDir

/-- Constant reproduction of `wenoAO53Poly`. -/
theorem wenoAO53Poly_const {ε : ℝ} {lam si : Fin 4 → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1) (hlam0 : lam 0 ≠ 0)
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (c : ℝ) :
    wenoAO53Poly ε lam si (fun _ ↦ c) = C c := by
  have hsub : (fun k : Fin 3 ↦ weno5SubPoly k (fun _ ↦ c)) = fun _ ↦ C c := by
    funext k
    fin_cases k
    · change weno5SubPoly 0 (fun _ ↦ c) = C c
      rw [weno5SubPoly_zero_def, show -c + 2 * c + 23 * c = 24 * c by ring,
        show c - 4 * c + 3 * c = 0 by ring, show c - 2 * c + c = 0 by ring]
      simp only [mul_zero, map_zero, zero_mul, add_zero, ← C_mul]
      congr 1; ring
    · change weno5SubPoly 1 (fun _ ↦ c) = C c
      rw [weno5SubPoly_one_def, show -c + 26 * c - c = 24 * c by ring,
        show c - c = 0 by ring, show c - 2 * c + c = 0 by ring]
      simp only [mul_zero, map_zero, zero_mul, add_zero, ← C_mul]
      congr 1; ring
    · change weno5SubPoly 2 (fun _ ↦ c) = C c
      rw [weno5SubPoly_two_def, show 23 * c + 2 * c - c = 24 * c by ring,
        show -3 * c + 4 * c - c = 0 by ring, show c - 2 * c + c = 0 by ring]
      simp only [mul_zero, map_zero, zero_mul, add_zero, ← C_mul]
      congr 1; ring
  rw [wenoAO53Poly_def, weno5CentralPoly_const, hsub]
  exact cwenoRecon_const hlam hsum hlam0 (wenoZTau_nonneg si) hε hsi (C c)

/-- Ideal fifth-order polynomial recovery when `wenoZTau si = 0`. -/
theorem wenoAO53Poly_of_tau_zero {ε : ℝ} {lam si : Fin 4 → ℝ}
    (hsum : ∑ l : Fin 4, lam l = 1) (hlam0 : lam 0 ≠ 0)
    (htau : wenoZTau si = 0) (v : Fin 5 → ℝ) :
    wenoAO53Poly ε lam si v = weno5CentralPoly v := by
  rw [wenoAO53Poly_def, htau]
  exact cwenoRecon_eq_pOpt_of_tau_zero hsum hlam0 _ _

/-! #### Algorithm 1: Cell-Wise Remapping and Exact Periodic Mass Conservation -/

/-- Index `k` of the uniform background cell `I_k = [gridFace a dx (k - 1), gridFace a dx k)`
containing `x`, defined via `NumericalAnalysis.FiniteVolume.cellIndex`. -/
noncomputable def gridCellIndex (a dx x : ℝ) : ℤ :=
  cellIndex dx (x - (a - dx / 2))

theorem gridCellIndex_def (a dx x : ℝ) :
    gridCellIndex a dx x = cellIndex dx (x - (a - dx / 2)) := by rfl

/-- When `0 < dx`, `x ∈ [gridFace a dx (k - 1), gridFace a dx k)` for `k = gridCellIndex a dx x`.
-/
theorem gridFace_sub_one_le_of_gridCellIndex {a dx x : ℝ} (hdx : 0 < dx) :
    gridFace a dx (gridCellIndex a dx x - 1) ≤ x ∧
      x < gridFace a dx (gridCellIndex a dx x) := by
  have hc := isCellIndex_cellIndex hdx (x - (a - dx / 2))
  rw [isCellIndex_iff, ← gridCellIndex_def] at hc
  rw [gridFace_sub_one_eq_cellLeftEdge_add, gridFace_eq_cellRightEdge_add]
  constructor <;> linarith

/-- Uniqueness of the background cell index containing `x` in
`[gridFace a dx (k - 1), gridFace a dx k)` for `0 < dx`. -/
theorem gridCellIndex_eq_of_mem_Ico {a dx x : ℝ} (hdx : 0 < dx) {k : ℤ}
    (hlo : gridFace a dx (k - 1) ≤ x) (hhi : x < gridFace a dx k) :
    gridCellIndex a dx x = k := by
  rw [gridFace_sub_one_eq_cellLeftEdge_add] at hlo
  rw [gridFace_eq_cellRightEdge_add] at hhi
  have hc : IsCellIndex dx (x - (a - dx / 2)) k := by
    rw [isCellIndex_iff]; constructor <;> linarith
  exact (eq_cellIndex_of_isCellIndex hdx hc).symm

/-- Monotonicity of `gridCellIndex a dx` for `0 < dx`. -/
theorem gridCellIndex_mono {a dx x y : ℝ} (hdx : 0 < dx) (hxy : x ≤ y) :
    gridCellIndex a dx x ≤ gridCellIndex a dx y := by
  have hx := gridFace_sub_one_le_of_gridCellIndex (a := a) hdx (x := x)
  have hy := gridFace_sub_one_le_of_gridCellIndex (a := a) hdx (x := y)
  have hlt : gridFace a dx (gridCellIndex a dx x - 1) < gridFace a dx (gridCellIndex a dx y) := by
    linarith
  rw [gridFace_apply, gridFace_apply] at hlt
  have hcast : ((gridCellIndex a dx x - 1 : ℤ) : ℝ) < ((gridCellIndex a dx y : ℤ) : ℝ) :=
    lt_of_mul_lt_mul_right (by linarith) hdx.le
  have hint := Int.cast_lt.mp hcast
  omega

/-- Period shift `gridCellIndex a dx (x + N * dx) = gridCellIndex a dx x + N` for `0 < dx`. -/
theorem gridCellIndex_add_nat_mul {a dx : ℝ} (hdx : 0 < dx) (x : ℝ) (N : ℕ) :
    gridCellIndex a dx (x + (N : ℝ) * dx) = gridCellIndex a dx x + (N : ℤ) := by
  have hx := gridFace_sub_one_le_of_gridCellIndex (a := a) hdx (x := x)
  refine gridCellIndex_eq_of_mem_Ico hdx ?_ ?_
  · rw [show gridCellIndex a dx x + (N : ℤ) - 1 = (gridCellIndex a dx x - 1) + (N : ℤ) by omega,
      gridFace_add_nat]
    linarith
  · rw [gridFace_add_nat]
    linarith

/-- Five-point stencil of uniform cell averages centered at integer cell `k : ℤ`. -/
def cellStencil5 (uBar : ℤ → ℝ) (k : ℤ) : Fin 5 → ℝ :=
  ![uBar (k - 2), uBar (k - 1), uBar k, uBar (k + 1), uBar (k + 2)]

lemma cellStencil5_def (uBar : ℤ → ℝ) (k : ℤ) :
    cellStencil5 uBar k = ![uBar (k - 2), uBar (k - 1), uBar k, uBar (k + 1), uBar (k + 2)] := by
  rfl

@[simp, grind =] lemma cellStencil5_two (uBar : ℤ → ℝ) (k : ℤ) :
    cellStencil5 uBar k 2 = uBar k := by rfl

/-- WENO-AO(5,3) normalized polynomial attached to cell `k : ℤ`. -/
noncomputable def wenoAOCellPoly (ε : ℝ) (lam : Fin 4 → ℝ) (si : ℤ → Fin 4 → ℝ)
    (uBar : ℤ → ℝ) (k : ℤ) : Polynomial ℝ :=
  wenoAO53Poly ε lam (si k) (cellStencil5 uBar k)

lemma wenoAOCellPoly_def (ε : ℝ) (lam : Fin 4 → ℝ) (si : ℤ → Fin 4 → ℝ)
    (uBar : ℤ → ℝ) (k : ℤ) :
    wenoAOCellPoly ε lam si uBar k = wenoAO53Poly ε lam (si k) (cellStencil5 uBar k) := by rfl

/-- Physical-coordinate evaluation `R_k(x) = P_k((x - x_k) / Δx)` on cell `I_k`. -/
noncomputable def reconCellEval (a dx : ℝ) (P : ℤ → Polynomial ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  (P k).eval ((x - gridCellCenter a dx k) / dx)

lemma reconCellEval_def (a dx : ℝ) (P : ℤ → Polynomial ℝ) (k : ℤ) (x : ℝ) :
    reconCellEval a dx P k x = (P k).eval ((x - gridCellCenter a dx k) / dx) := by rfl

@[simp, grind =] lemma reconCellEval_apply (a dx : ℝ) (P : ℤ → Polynomial ℝ) (k : ℤ) (x : ℝ) :
    reconCellEval a dx P k x = (P k).eval ((x - gridCellCenter a dx k) / dx) := by rfl

/-- Global piecewise-polynomial reconstruction `R(x) = R_{k(x)}(x)` induced by cell polynomials
`P : ℤ → Polynomial ℝ`. -/
noncomputable def piecewiseCellRecon (a dx : ℝ) (P : ℤ → Polynomial ℝ) (x : ℝ) : ℝ :=
  reconCellEval a dx P (gridCellIndex a dx x) x

lemma piecewiseCellRecon_def (a dx : ℝ) (P : ℤ → Polynomial ℝ) (x : ℝ) :
    piecewiseCellRecon a dx P x = reconCellEval a dx P (gridCellIndex a dx x) x := by rfl

/-- Integrating `reconCellEval a dx P k` over cell `I_k` equals `dx` times the normalized
cell-average integral of `P k` over `[-1/2, 1/2]`. -/
theorem integral_reconCellEval_cell (a : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (P : ℤ → Polynomial ℝ) (k : ℤ) :
    ∫ x in gridFace a dx (k - 1)..gridFace a dx k, reconCellEval a dx P k x =
      dx * ∫ η in (-1 / 2 : ℝ)..(1 / 2), (P k).eval η := by
  have hfn : (fun x ↦ reconCellEval a dx P k x) =
      fun x ↦ (P k).eval (x / dx - gridCellCenter a dx k / dx) := by
    ext x; rw [reconCellEval_apply]; ring_nf
  rw [hfn, intervalIntegral.integral_comp_div_sub (fun η ↦ (P k).eval η) hdx, smul_eq_mul]
  have hlo : gridFace a dx (k - 1) / dx - gridCellCenter a dx k / dx = -1 / 2 := by
    rw [gridFace_apply, gridCellCenter_eq, Int.cast_sub, Int.cast_one]; field_simp [hdx]; ring
  have hhi : gridFace a dx k / dx - gridCellCenter a dx k / dx = 1 / 2 := by
    rw [gridFace_apply, gridCellCenter_eq]; field_simp [hdx]; ring
  rw [hlo, hhi]

/-- Algorithm 1 remapped integral over `[xL, xR]` using uniform cell averages `uBar`. -/
noncomputable def wenoAOIntegralRemap (a dx : ℝ) (P : ℤ → Polynomial ℝ) (uBar : ℤ → ℝ)
    (xL xR : ℝ) : ℝ :=
  let l := gridCellIndex a dx xL
  let r := gridCellIndex a dx xR
  if l = r then
    ∫ x in xL..xR, reconCellEval a dx P l x
  else
    (∫ x in xL..gridFace a dx l, reconCellEval a dx P l x) +
      dx * ∑ i ∈ Finset.Icc (l + 1) (r - 1), uBar i +
      ∫ x in gridFace a dx (r - 1)..xR, reconCellEval a dx P r x

theorem wenoAOIntegralRemap_def (a dx : ℝ) (P : ℤ → Polynomial ℝ) (uBar : ℤ → ℝ)
    (xL xR : ℝ) :
    wenoAOIntegralRemap a dx P uBar xL xR =
      let l := gridCellIndex a dx xL
      let r := gridCellIndex a dx xR
      if l = r then
        ∫ x in xL..xR, reconCellEval a dx P l x
      else
        (∫ x in xL..gridFace a dx l, reconCellEval a dx P l x) +
          dx * ∑ i ∈ Finset.Icc (l + 1) (r - 1), uBar i +
          ∫ x in gridFace a dx (r - 1)..xR, reconCellEval a dx P r x := by rfl

/-- Periodic Algorithm 1 WENO-AO(5,3) integral remapping from `N`-periodic uniform cell averages
`ū : ZMod N → ℝ`. -/
noncomputable def wenoAOIntegralRemapPeriodic {N : ℕ} (a dx ε : ℝ) (lam : Fin 4 → ℝ)
    (si : ZMod N → Fin 4 → ℝ) (uBar : ZMod N → ℝ) (xL xR : ℝ) : ℝ :=
  wenoAOIntegralRemap a dx
    (wenoAOCellPoly ε lam (fun k : ℤ ↦ si (k : ZMod N)) (fun k : ℤ ↦ uBar (k : ZMod N)))
    (fun k : ℤ ↦ uBar (k : ZMod N)) xL xR

theorem wenoAOIntegralRemapPeriodic_def {N : ℕ} (a dx ε : ℝ) (lam : Fin 4 → ℝ)
    (si : ZMod N → Fin 4 → ℝ) (uBar : ZMod N → ℝ) (xL xR : ℝ) :
    wenoAOIntegralRemapPeriodic a dx ε lam si uBar xL xR =
      wenoAOIntegralRemap a dx
        (wenoAOCellPoly ε lam (fun k : ℤ ↦ si (k : ZMod N)) (fun k : ℤ ↦ uBar (k : ZMod N)))
        (fun k : ℤ ↦ uBar (k : ZMod N)) xL xR := by rfl

private theorem reconCellEval_continuous (a dx : ℝ) (P : ℤ → Polynomial ℝ) (k : ℤ) :
    Continuous (reconCellEval a dx P k) := by
  have hfn : reconCellEval a dx P k = fun x ↦ (P k).eval ((x - gridCellCenter a dx k) / dx) :=
    funext (reconCellEval_apply a dx P k)
  rw [hfn]
  exact (P k).continuous.comp ((continuous_id.sub continuous_const).div_const dx)

private theorem piecewiseCellRecon_cell_eq {a dx : ℝ} (hdx : 0 < dx) (P : ℤ → Polynomial ℝ)
    (k : ℤ) {x y : ℝ} (hx : x ∈ Icc (gridFace a dx (k - 1)) (gridFace a dx k))
    (hy : y ∈ Icc (gridFace a dx (k - 1)) (gridFace a dx k)) :
    IntervalIntegrable (piecewiseCellRecon a dx P) volume x y ∧
      ∫ z in x..y, piecewiseCellRecon a dx P z = ∫ z in x..y, reconCellEval a dx P k z := by
  have hcont : IntervalIntegrable (reconCellEval a dx P k) volume x y :=
    (reconCellEval_continuous a dx P k).intervalIntegrable x y
  have hae : ∀ᵐ z ∂volume.restrict (uIoc x y),
      reconCellEval a dx P k z = piecewiseCellRecon a dx P z := by
    have hne : ∀ᵐ z ∂volume.restrict (uIoc x y), z ≠ gridFace a dx k := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      have hsing : ∀ᵐ z ∂volume, z ≠ gridFace a dx k :=
        ae_iff.mpr (by simp)
      filter_upwards [hsing] with z hz _; exact hz
    filter_upwards [ae_restrict_mem measurableSet_uIoc, hne] with z hz hzne
    have hz_icc := (uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy)) hz
    rw [piecewiseCellRecon_def,
      gridCellIndex_eq_of_mem_Ico hdx hz_icc.1 (lt_of_le_of_ne hz_icc.2 hzne)]
  refine ⟨hcont.congr_ae hae, ?_⟩
  exact intervalIntegral.integral_congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mp (hae.mono fun _ h ↦ h.symm))

private theorem sum_Icc_integral_adjacent (f : ℝ → ℝ)
    (hf : ∀ x y, IntervalIntegrable f volume x y) (b : ℤ → ℝ) (k0 : ℤ) (m : ℕ) :
    ∑ j ∈ Finset.Icc (k0 + 1) (k0 + (m : ℤ)), ∫ x in b (j - 1)..b j, f x =
      ∫ x in b k0..b (k0 + (m : ℤ)), f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc (k0 + 1) (k0 + ((m + 1 : ℕ) : ℤ)) =
        insert (k0 + (m : ℤ) + 1) (Finset.Icc (k0 + 1) (k0 + (m : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k0 + (m : ℤ) + 1 ∉ Finset.Icc (k0 + 1) (k0 + (m : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, ih, add_comm,
      show k0 + (m : ℤ) + 1 - 1 = k0 + (m : ℤ) by omega,
      show k0 + ((m + 1 : ℕ) : ℤ) = k0 + (m : ℤ) + 1 by omega]
    exact intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _)

/-- Every `piecewiseCellRecon` is interval-integrable on every `[x, y]` when `0 < dx`. -/
theorem intervalIntegrable_piecewiseCellRecon (a : ℝ) {dx : ℝ} (hdx : 0 < dx)
    (P : ℤ → Polynomial ℝ) (x y : ℝ) :
    IntervalIntegrable (piecewiseCellRecon a dx P) volume x y := by
  wlog hxy : x ≤ y with hw
  · exact (hw a hdx P y x (le_of_not_ge hxy)).symm
  let l := gridCellIndex a dx x
  let r := gridCellIndex a dx y
  have hlr : l ≤ r := gridCellIndex_mono hdx hxy
  have hx := gridFace_sub_one_le_of_gridCellIndex (a := a) hdx (x := x)
  have hy := gridFace_sub_one_le_of_gridCellIndex (a := a) hdx (x := y)
  have hcell : ∀ k : ℤ,
      IntervalIntegrable (piecewiseCellRecon a dx P) volume
        (gridFace a dx (k - 1)) (gridFace a dx k) := fun k ↦
    (piecewiseCellRecon_cell_eq hdx P k
      ⟨le_rfl, by linarith [gridFace_sub_pred a dx k]⟩
      ⟨by linarith [gridFace_sub_pred a dx k], le_rfl⟩).1
  have hchain : ∀ m : ℕ,
      IntervalIntegrable (piecewiseCellRecon a dx P) volume
        (gridFace a dx l) (gridFace a dx (l + (m : ℤ))) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show l + ((m + 1 : ℕ) : ℤ) = l + (m : ℤ) + 1 by omega]
      have hstep := hcell (l + (m : ℤ) + 1)
      rw [show l + (m : ℤ) + 1 - 1 = l + (m : ℤ) by omega] at hstep
      exact ih.trans hstep
  by_cases hlr_eq : l = r
  · exact (piecewiseCellRecon_cell_eq hdx P l ⟨hx.1, hx.2.le⟩
      ⟨hlr_eq ▸ hy.1, hlr_eq ▸ hy.2.le⟩).1
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r - 1 - l)
    have hr1 : r - 1 = l + (m : ℤ) := by omega
    have hhead := (piecewiseCellRecon_cell_eq hdx P l ⟨hx.1, hx.2.le⟩
      ⟨by linarith [gridFace_sub_pred a dx l], le_rfl⟩).1
    have htail := (piecewiseCellRecon_cell_eq hdx P r
      ⟨le_rfl, by linarith [gridFace_sub_pred a dx r]⟩ ⟨hy.1, hy.2.le⟩).1
    exact (hhead.trans (hr1 ▸ hchain m)).trans htail

/-- Algorithm 1 equivalence to the exact integral of `piecewiseCellRecon` over `[xL, xR]`. -/
theorem integral_piecewiseCellRecon_eq_wenoAOIntegralRemap (a : ℝ) {dx : ℝ} (hdx : 0 < dx)
    (P : ℤ → Polynomial ℝ) (uBar : ℤ → ℝ) {xL xR : ℝ} (hxLR : xL ≤ xR)
    (hcons : ∀ k ∈ Finset.Icc (gridCellIndex a dx xL + 1) (gridCellIndex a dx xR - 1),
      ∫ η in (-1 / 2 : ℝ)..(1 / 2), (P k).eval η = uBar k) :
    ∫ x in xL..xR, piecewiseCellRecon a dx P x = wenoAOIntegralRemap a dx P uBar xL xR := by
  let l := gridCellIndex a dx xL
  let r := gridCellIndex a dx xR
  have hlr : l ≤ r := gridCellIndex_mono hdx hxLR
  have hx := gridFace_sub_one_le_of_gridCellIndex (a := a) hdx (x := xL)
  have hy := gridFace_sub_one_le_of_gridCellIndex (a := a) hdx (x := xR)
  have hint : ∀ x y, IntervalIntegrable (piecewiseCellRecon a dx P) volume x y :=
    intervalIntegrable_piecewiseCellRecon a hdx P
  rw [wenoAOIntegralRemap_def]
  change _ = if l = r then _ else _
  by_cases hlr_eq : l = r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlr_eq h)]
    exact (piecewiseCellRecon_cell_eq hdx P l ⟨hx.1, hx.2.le⟩
      ⟨hlr_eq ▸ hy.1, hlr_eq ▸ hy.2.le⟩).2
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlr_eq)]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r - 1 - l)
    have hr1 : r - 1 = l + (m : ℤ) := by omega
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint xL (gridFace a dx l)) (hint (gridFace a dx l) xR)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint (gridFace a dx l) (gridFace a dx (r - 1))) (hint (gridFace a dx (r - 1)) xR)
    have hhead := (piecewiseCellRecon_cell_eq hdx P l ⟨hx.1, hx.2.le⟩
      ⟨by linarith [gridFace_sub_pred a dx l], le_rfl⟩).2
    have htail := (piecewiseCellRecon_cell_eq hdx P r
      ⟨le_rfl, by linarith [gridFace_sub_pred a dx r]⟩ ⟨hy.1, hy.2.le⟩).2
    have hmid_adj := hr1 ▸ sum_Icc_integral_adjacent (piecewiseCellRecon a dx P) hint
      (gridFace a dx) l m
    have hmid_eq : ∑ k ∈ Finset.Icc (l + 1) (r - 1),
        ∫ x in gridFace a dx (k - 1)..gridFace a dx k, piecewiseCellRecon a dx P x =
        dx * ∑ k ∈ Finset.Icc (l + 1) (r - 1), uBar k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hce := (piecewiseCellRecon_cell_eq hdx P k
        ⟨le_rfl, by linarith [gridFace_sub_pred a dx k]⟩
        ⟨by linarith [gridFace_sub_pred a dx k], le_rfl⟩).2
      rw [hce, integral_reconCellEval_cell a hdx.ne' P k, hcons k hk]
    rw [← hsplit1, ← hsplit2, hhead, htail, ← hmid_adj, hmid_eq]
    ring

/-- Algorithm 1 equivalence to the general cell-wise overlap sum over `k ∈ Finset.Icc ℓ r`. -/
theorem wenoAOIntegralRemap_eq_overlapSum (a : ℝ) {dx : ℝ} (hdx : 0 < dx)
    (P : ℤ → Polynomial ℝ) (uBar : ℤ → ℝ) {xL xR : ℝ} (hxLR : xL ≤ xR)
    (hcons : ∀ k ∈ Finset.Icc (gridCellIndex a dx xL + 1) (gridCellIndex a dx xR - 1),
      ∫ η in (-1 / 2 : ℝ)..(1 / 2), (P k).eval η = uBar k) :
    wenoAOIntegralRemap a dx P uBar xL xR =
      ∑ k ∈ Finset.Icc (gridCellIndex a dx xL) (gridCellIndex a dx xR),
        ∫ x in max xL (gridFace a dx (k - 1))..min xR (gridFace a dx k),
          reconCellEval a dx P k x := by
  let l := gridCellIndex a dx xL
  let r := gridCellIndex a dx xR
  have hx := gridFace_sub_one_le_of_gridCellIndex (a := a) hdx (x := xL)
  have hy := gridFace_sub_one_le_of_gridCellIndex (a := a) hdx (x := xR)
  have hlr : l ≤ r := gridCellIndex_mono hdx hxLR
  have hface_mono : ∀ ⦃i j : ℤ⦄, i ≤ j → gridFace a dx i ≤ gridFace a dx j := fun i j hij ↦ by
    rw [gridFace_apply, gridFace_apply]
    nlinarith [show ((i : ℤ) : ℝ) ≤ (j : ℝ) from Int.cast_le.mpr hij]
  rw [wenoAOIntegralRemap_def]
  change (if l = r then _ else _) = ∑ k ∈ Finset.Icc l r, _
  by_cases hlr_eq : l = r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlr_eq h), ← hlr_eq,
      Finset.Icc_self, Finset.sum_singleton,
      max_eq_left hx.1, min_eq_left (hlr_eq ▸ hy.2.le)]
  · have hlt : l < r := lt_of_le_of_ne hlr hlr_eq
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlr_eq)]
    have hsplit_top : Finset.Icc l r = insert r (Finset.Icc l (r - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit_bot : Finset.Icc l (r - 1) = insert l (Finset.Icc (l + 1) (r - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit_top, Finset.sum_insert (by simp [Finset.mem_Icc]),
      hsplit_bot, Finset.sum_insert (by simp [Finset.mem_Icc])]
    rw [max_eq_left hx.1, min_eq_right ((hface_mono (by omega : l ≤ r - 1)).trans hy.1),
      max_eq_right (hx.2.le.trans (hface_mono (by omega : l ≤ r - 1))), min_eq_left hy.2.le]
    have hmid : ∑ k ∈ Finset.Icc (l + 1) (r - 1),
        ∫ x in max xL (gridFace a dx (k - 1))..min xR (gridFace a dx k),
          reconCellEval a dx P k x =
        dx * ∑ i ∈ Finset.Icc (l + 1) (r - 1), uBar i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      rw [max_eq_right (hx.2.le.trans (hface_mono (by omega : l ≤ k - 1))),
        min_eq_right ((hface_mono (by omega : k ≤ r - 1)).trans hy.1),
        integral_reconCellEval_cell a hdx.ne' P k, hcons k hk]
    rw [hmid]; ring

/-- Periodicity of `piecewiseCellRecon` under an `N`-periodic family of cell polynomials `P`. -/
theorem piecewiseCellRecon_periodic (a : ℝ) {dx : ℝ} (hdx : 0 < dx)
    {P : ℤ → Polynomial ℝ} {N : ℕ} (hP : ∀ k : ℤ, P (k + (N : ℤ)) = P k) :
    Function.Periodic (piecewiseCellRecon a dx P) ((N : ℝ) * dx) := fun x ↦ by
  rw [piecewiseCellRecon_def, piecewiseCellRecon_def, gridCellIndex_add_nat_mul hdx,
    reconCellEval_apply, reconCellEval_apply, hP]
  congr 1
  rw [gridCellCenter_eq, gridCellCenter_eq, Int.cast_add, Int.cast_natCast]
  ring

/-- Exact arbitrary-CFL periodic mass conservation of Algorithm 1: summing `wenoAOIntegralRemap`
over `j = 1, ..., N` along any monotone `N`-periodic traceback grid recovers
`dx * ∑ j ∈ Finset.Icc 1 N, ū j`. -/
theorem sum_wenoAOIntegralRemap_eq (a : ℝ) {dx : ℝ} (hdx : 0 < dx)
    {P : ℤ → Polynomial ℝ} {uBar : ℤ → ℝ} {xTilde : ℤ → ℝ} {N : ℕ}
    (hP : ∀ k : ℤ, P (k + (N : ℤ)) = P k)
    (hcons : ∀ k : ℤ, ∫ η in (-1 / 2 : ℝ)..(1 / 2), (P k).eval η = uBar k)
    (hx_mono : ∀ j : ℤ, xTilde (j - 1) ≤ xTilde j)
    (hx_per : ∀ j : ℤ, xTilde (j + (N : ℤ)) = xTilde j + (N : ℝ) * dx) :
    ∑ j ∈ Finset.Icc 1 (N : ℤ),
        wenoAOIntegralRemap a dx P uBar (xTilde (j - 1)) (xTilde j) =
      dx * ∑ j ∈ Finset.Icc 1 (N : ℤ), uBar j := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hint : ∀ x y, IntervalIntegrable (piecewiseCellRecon a dx P) volume x y :=
      intervalIntegrable_piecewiseCellRecon a hdx P
    have hsum_eq :
        ∑ j ∈ Finset.Icc 1 (N : ℤ),
          wenoAOIntegralRemap a dx P uBar (xTilde (j - 1)) (xTilde j) =
          ∑ j ∈ Finset.Icc 1 (N : ℤ),
            ∫ x in xTilde (j - 1)..xTilde j, piecewiseCellRecon a dx P x :=
      Finset.sum_congr rfl fun j _ ↦
        (integral_piecewiseCellRecon_eq_wenoAOIntegralRemap a hdx P uBar (hx_mono j)
          (fun k _ ↦ hcons k)).symm
    have ht1 := sum_Icc_integral_adjacent (piecewiseCellRecon a dx P) hint xTilde 0 N
    have ht2 := sum_Icc_integral_adjacent (piecewiseCellRecon a dx P) hint (gridFace a dx) 0 N
    simp only [zero_add] at ht1 ht2
    have hxN : xTilde (N : ℤ) = xTilde 0 + (N : ℝ) * dx := by simpa using hx_per 0
    have hper_int := (piecewiseCellRecon_periodic a hdx hP).intervalIntegral_add_eq (xTilde 0) a
    have hgrid0 : gridFace a dx 0 = a := gridFace_zero a dx
    have hgridN : gridFace a dx (N : ℤ) = a + (N : ℝ) * dx := by
      rw [gridFace_apply, Int.cast_natCast]
    have hcell_sum :
        ∑ j ∈ Finset.Icc 1 (N : ℤ),
          ∫ x in gridFace a dx (j - 1)..gridFace a dx j, piecewiseCellRecon a dx P x =
          dx * ∑ j ∈ Finset.Icc 1 (N : ℤ), uBar j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hce := (piecewiseCellRecon_cell_eq hdx P j
        ⟨le_rfl, by linarith [gridFace_sub_pred a dx j]⟩
        ⟨by linarith [gridFace_sub_pred a dx j], le_rfl⟩).2
      rw [hce, integral_reconCellEval_cell a hdx.ne' P j, hcons j]
    have hdom : ∫ x in a..a + (N : ℝ) * dx, piecewiseCellRecon a dx P x =
        ∫ x in gridFace a dx 0..gridFace a dx (N : ℤ), piecewiseCellRecon a dx P x := by
      rw [hgrid0, hgridN]
    rw [hsum_eq, ht1, hxN, hper_int, hdom, ← ht2, hcell_sum]

/-- Exact arbitrary-CFL periodic mass conservation for `wenoAOIntegralRemapPeriodic` on
`ū : ZMod N → ℝ`. -/
theorem sum_wenoAOIntegralRemapPeriodic_eq {N : ℕ} (a : ℝ) {dx ε : ℝ} (hdx : 0 < dx)
    {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1)
    (hlam0 : lam 0 ≠ 0) (hε : 0 < ε) {si : ZMod N → Fin 4 → ℝ}
    (hsi : ∀ j l, 0 ≤ si j l) (uBar : ZMod N → ℝ) {xTilde : ℤ → ℝ}
    (hx_mono : ∀ j : ℤ, xTilde (j - 1) ≤ xTilde j)
    (hx_per : ∀ j : ℤ, xTilde (j + (N : ℤ)) = xTilde j + (N : ℝ) * dx) :
    ∑ j ∈ Finset.Icc 1 (N : ℤ),
        wenoAOIntegralRemapPeriodic a dx ε lam si uBar (xTilde (j - 1)) (xTilde j) =
      dx * ∑ j ∈ Finset.Icc 1 (N : ℤ), uBar (j : ZMod N) := by
  let uZ : ℤ → ℝ := fun k ↦ uBar (k : ZMod N)
  let siZ : ℤ → Fin 4 → ℝ := fun k ↦ si (k : ZMod N)
  let P := wenoAOCellPoly ε lam siZ uZ
  have hcast : ∀ k : ℤ, ((k + (N : ℤ) : ℤ) : ZMod N) = (k : ZMod N) := fun k ↦ by
    push_cast; simp
  have hcast_off : ∀ (k c : ℤ), ((k + (N : ℤ) + c : ℤ) : ZMod N) = ((k + c : ℤ) : ZMod N) :=
    fun k c ↦ by rw [show k + (N : ℤ) + c = (k + c) + (N : ℤ) by omega, hcast]
  have hP : ∀ k : ℤ, P (k + (N : ℤ)) = P k := fun k ↦ by
    have hsi_eq : siZ (k + (N : ℤ)) = siZ k := by simp only [siZ, hcast]
    have hst_eq : cellStencil5 uZ (k + (N : ℤ)) = cellStencil5 uZ k := by
      ext i
      fin_cases i <;> dsimp [cellStencil5, uZ]
      · exact congrArg uBar (hcast_off k (-2))
      · exact congrArg uBar (hcast_off k (-1))
      · exact congrArg uBar (hcast k)
      · exact congrArg uBar (hcast_off k 1)
      · exact congrArg uBar (hcast_off k 2)
    simp only [P, wenoAOCellPoly_def, hsi_eq, hst_eq]
  have hcons : ∀ k : ℤ, ∫ η in (-1 / 2 : ℝ)..(1 / 2), (P k).eval η = uZ k := fun k ↦ by
    simpa [P, wenoAOCellPoly_def, cellStencil5_two] using
      intervalIntegral_wenoAO53Poly_center hlam hsum hlam0 hε (hsi _) (cellStencil5 uZ k)
  simpa only [wenoAOIntegralRemapPeriodic_def] using
    sum_wenoAOIntegralRemap_eq a hdx hP hcons hx_mono hx_per

end WENOAO53

/-! ### 3. Nonuniform-to-Uniform Pullback (Section 2.3) -/

section NonuniformToUniformPullback

/-- `affineInterpCorrected` maps the left uniform endpoint `xL` to `xTildeL` when `xL ≠ xR`. -/
theorem affineInterpCorrected_left {xL xR : ℝ} (hne : xL ≠ xR) (xTildeL xTildeR : ℝ) :
    affineInterpCorrected xL xR xTildeL xTildeR xL = xTildeL := by
  have hsub : xR - xL ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [affineInterpCorrected_apply]; field_simp [hsub]; ring

/-- `affineInterpCorrected` maps the right uniform endpoint `xR` to `xTildeR` when `xL ≠ xR`. -/
theorem affineInterpCorrected_right {xL xR : ℝ} (hne : xL ≠ xR) (xTildeL xTildeR : ℝ) :
    affineInterpCorrected xL xR xTildeL xTildeR xR = xTildeR := by
  have hsub : xR - xL ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [affineInterpCorrected_apply]; field_simp [hsub]; ring

/-- Strict monotonicity of `affineInterpCorrected` when `xL < xR` and `xTildeL < xTildeR`. -/
theorem affineInterpCorrected_strictMono {xL xR xTildeL xTildeR : ℝ}
    (hx : xL < xR) (hxTilde : xTildeL < xTildeR) :
    StrictMono (affineInterpCorrected xL xR xTildeL xTildeR) := by
  intro ξ₁ ξ₂ hξ
  have hJ : 0 < (xTildeR - xTildeL) / (xR - xL) :=
    div_pos (sub_pos.mpr hxTilde) (sub_pos.mpr hx)
  rw [affineInterpCorrected_apply, affineInterpCorrected_apply]
  linarith [mul_lt_mul_of_pos_left hξ hJ]

/-- Interval mapping `[xL, xR] → [xTildeL, xTildeR]` for `affineInterpCorrected`. -/
theorem affineInterpCorrected_mapsTo {xL xR xTildeL xTildeR : ℝ}
    (hx : xL < xR) (hxTilde : xTildeL ≤ xTildeR) :
    MapsTo (affineInterpCorrected xL xR xTildeL xTildeR) (Icc xL xR) (Icc xTildeL xTildeR) := by
  intro ξ hξ
  have hJ : 0 ≤ (xTildeR - xTildeL) / (xR - xL) :=
    div_nonneg (sub_nonneg.mpr hxTilde) (sub_pos.mpr hx).le
  have hmono : ∀ ⦃a b : ℝ⦄, a ≤ b →
      affineInterpCorrected xL xR xTildeL xTildeR a ≤
        affineInterpCorrected xL xR xTildeL xTildeR b := fun a b hab ↦ by
    rw [affineInterpCorrected_apply, affineInterpCorrected_apply]; nlinarith
  refine ⟨?_, ?_⟩
  · calc xTildeL = affineInterpCorrected xL xR xTildeL xTildeR xL :=
          (affineInterpCorrected_left hx.ne xTildeL xTildeR).symm
      _ ≤ affineInterpCorrected xL xR xTildeL xTildeR ξ := hmono hξ.1
  · calc affineInterpCorrected xL xR xTildeL xTildeR ξ
        ≤ affineInterpCorrected xL xR xTildeL xTildeR xR := hmono hξ.2
      _ = xTildeR := affineInterpCorrected_right hx.ne xTildeL xTildeR

/-- Bijection `Icc xL xR → Icc xTildeL xTildeR` for `affineInterpCorrected`. -/
theorem affineInterpCorrected_bijOn {xL xR xTildeL xTildeR : ℝ}
    (hx : xL < xR) (hxTilde : xTildeL < xTildeR) :
    BijOn (affineInterpCorrected xL xR xTildeL xTildeR) (Icc xL xR) (Icc xTildeL xTildeR) := by
  refine ⟨affineInterpCorrected_mapsTo hx hxTilde.le,
    (affineInterpCorrected_strictMono hx hxTilde).injective.injOn, fun y hy ↦ ?_⟩
  let ξ := affineInterpCorrected xTildeL xTildeR xL xR y
  have hne₁ : xR - xL ≠ 0 := (sub_pos.mpr hx).ne'
  have hne₂ : xTildeR - xTildeL ≠ 0 := (sub_pos.mpr hxTilde).ne'
  refine ⟨ξ, affineInterpCorrected_mapsTo hxTilde hx.le hy, ?_⟩
  simp only [ξ, affineInterpCorrected_apply]; field_simp [hne₁, hne₂]; ring

/-- Constant Jacobian derivative `HasDerivAt` of `affineInterpCorrected`. -/
theorem affineInterpCorrected_hasDerivAt (xL xR xTildeL xTildeR ξ : ℝ) :
    HasDerivAt (affineInterpCorrected xL xR xTildeL xTildeR)
      ((xTildeR - xTildeL) / (xR - xL)) ξ := by
  have hfun : affineInterpCorrected xL xR xTildeL xTildeR =
      fun s ↦ ((xTildeR - xTildeL) / (xR - xL)) * s +
        (xR * xTildeL - xL * xTildeR) / (xR - xL) :=
    funext (affineInterpCorrected_apply xL xR xTildeL xTildeR)
  rw [hfun]
  simpa using (((hasDerivAt_id' ξ).const_mul ((xTildeR - xTildeL) / (xR - xL))).add_const
    ((xR * xTildeL - xL * xTildeR) / (xR - xL)))

/-- Exact equality between the auxiliary uniform cell average and the traceback cell average. -/
theorem auxiliaryUniformAvg_eq_tracebackCellAvg {xL xR xTildeL xTildeR : ℝ}
    (hx : xL < xR) (hxTilde : xTildeL < xTildeR) (u : ℝ → ℝ) :
    auxiliaryUniformAvg xL xR xTildeL xTildeR u = tracebackCellAvg xTildeL xTildeR u := by
  let J := (xTildeR - xTildeL) / (xR - xL)
  let c := (xR * xTildeL - xL * xTildeR) / (xR - xL)
  have hJ_ne : J ≠ 0 := (div_pos (sub_pos.mpr hxTilde) (sub_pos.mpr hx)).ne'
  have hdx_ne : xR - xL ≠ 0 := (sub_pos.mpr hx).ne'
  have hfun : (fun ξ ↦ u (affineInterpCorrected xL xR xTildeL xTildeR ξ)) =
      fun ξ ↦ u (J * ξ + c) := funext fun ξ ↦ by rw [affineInterpCorrected_apply]
  rw [auxiliaryUniformAvg_apply, tracebackCellAvg_apply, tracebackWidth_apply, hfun,
    intervalIntegral.integral_comp_mul_add u hJ_ne c, smul_eq_mul]
  rw [show J * xL + c = xTildeL by dsimp [J, c]; field_simp [hdx_ne]; ring,
    show J * xR + c = xTildeR by dsimp [J, c]; field_simp [hdx_ne]; ring, ← mul_assoc]
  congr 1; dsimp [J]; field_simp [hdx_ne]

end NonuniformToUniformPullback

/-! ### 4. Five-Point Cell-Average Laplacian (Section 3.1, `\eqref{5stencil}`) -/

section FivePointCellLaplacian

private theorem weno5CellAvg_eval_poly5 (p : Polynomial ℝ) (hp : p.natDegree ≤ 5) (z dx : ℝ)
    (hdx : dx ≠ 0) :
    weno5CellAvg (fun y ↦ p.eval y) z dx =
      p.coeff 0 + p.coeff 1 * z + p.coeff 2 * (z ^ 2 + dx ^ 2 / 12) +
        p.coeff 3 * (z ^ 3 + z * dx ^ 2 / 4) +
        p.coeff 4 * (z ^ 4 + z ^ 2 * dx ^ 2 / 2 + dx ^ 4 / 80) +
        p.coeff 5 * (z ^ 5 + 5 * z ^ 3 * dx ^ 2 / 6 + z * dx ^ 4 / 16) := by
  have hp_eq : p = ∑ i ∈ Finset.range 6, C (p.coeff i) * X ^ i :=
    p.as_sum_range_C_mul_X_pow' (by omega)
  have hpeval : (fun y : ℝ ↦ p.eval y) = fun y ↦
      p.coeff 0 + p.coeff 1 * y ^ 1 + p.coeff 2 * y ^ 2 + p.coeff 3 * y ^ 3 +
        p.coeff 4 * y ^ 4 + p.coeff 5 * y ^ 5 := by
    ext y; conv_lhs => rw [hp_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring
  have hi : ∀ k : ℕ, ∀ c : ℝ,
      IntervalIntegrable (fun y : ℝ ↦ c * y ^ k) volume (z - dx / 2) (z + dx / 2) :=
    fun k c ↦ (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ p.coeff 0) volume (z - dx / 2) (z + dx / 2) :=
    intervalIntegrable_const
  rw [weno5CellAvg_def, hpeval,
    intervalIntegral.integral_add
      ((((h0.add (hi 1 _)).add (hi 2 _)).add (hi 3 _)).add (hi 4 _)) (hi 5 _),
    intervalIntegral.integral_add (((h0.add (hi 1 _)).add (hi 2 _)).add (hi 3 _)) (hi 4 _),
    intervalIntegral.integral_add ((h0.add (hi 1 _)).add (hi 2 _)) (hi 3 _),
    intervalIntegral.integral_add (h0.add (hi 1 _)) (hi 2 _),
    intervalIntegral.integral_add h0 (hi 1 _),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_pow]
  field_simp [hdx]; ring

/-- Exactness of `fivePointCellLaplacian` on cell averages (`weno5CellAvg`) of any polynomial
`p : Polynomial ℝ` of degree `≤ 5` (`dx ≠ 0`). -/
theorem fivePointCellLaplacian_cellAvg_poly {p : Polynomial ℝ} (hp : p.natDegree ≤ 5)
    (x : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) :
    fivePointCellLaplacian dx (fun k ↦ weno5CellAvg (fun y ↦ p.eval y) (x + (k : ℝ) * dx) dx) j =
      weno5CellAvg (fun y ↦ (Polynomial.derivative^[2] p).eval y) (x + (j : ℝ) * dx) dx := by
  have hd1 : p.derivative.natDegree ≤ 4 :=
    le_trans (Polynomial.natDegree_derivative_le p) (by omega)
  have hd2_deg : (Polynomial.derivative^[2] p).natDegree ≤ 5 := by
    have hd2 : p.derivative.derivative.natDegree ≤ 3 :=
      le_trans (Polynomial.natDegree_derivative_le p.derivative) (by omega)
    simpa [Function.iterate_succ_apply, Function.iterate_zero, id_eq] using
      le_trans hd2 (by omega)
  have hcoeff : ∀ k : ℕ, (Polynomial.derivative^[2] p).coeff k =
      ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * p.coeff (k + 2) := fun k ↦ by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
      Polynomial.coeff_derivative]
    push_cast; ring
  have h6 : p.coeff 6 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have h7 : p.coeff 7 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hc0 : (Polynomial.derivative^[2] p).coeff 0 = 2 * p.coeff 2 := by
    rw [hcoeff 0]; norm_num
  have hc1 : (Polynomial.derivative^[2] p).coeff 1 = 6 * p.coeff 3 := by
    rw [hcoeff 1]; norm_num
  have hc2 : (Polynomial.derivative^[2] p).coeff 2 = 12 * p.coeff 4 := by
    rw [hcoeff 2]; norm_num
  have hc3 : (Polynomial.derivative^[2] p).coeff 3 = 20 * p.coeff 5 := by
    rw [hcoeff 3]; norm_num
  have hc4 : (Polynomial.derivative^[2] p).coeff 4 = 0 := by rw [hcoeff 4, h6]; ring
  have hc5 : (Polynomial.derivative^[2] p).coeff 5 = 0 := by rw [hcoeff 5, h7]; ring
  rw [fivePointCellLaplacian_apply,
    weno5CellAvg_eval_poly5 p hp _ dx hdx, weno5CellAvg_eval_poly5 p hp _ dx hdx,
    weno5CellAvg_eval_poly5 p hp _ dx hdx, weno5CellAvg_eval_poly5 p hp _ dx hdx,
    weno5CellAvg_eval_poly5 p hp _ dx hdx,
    weno5CellAvg_eval_poly5 (Polynomial.derivative^[2] p) hd2_deg _ dx hdx,
    hc0, hc1, hc2, hc3, hc4, hc5]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_ofNat, Int.cast_one]
  field_simp [hdx]; ring

private theorem contDiffAt_iteratedDeriv_of_contDiffAt {g : ℝ → ℝ} {x : ℝ} (m k : ℕ)
    (hg : ContDiffAt ℝ ((m + k : ℕ) : WithTop ℕ∞) g x) :
    ContDiffAt ℝ m (iteratedDeriv k g) x := by
  induction k generalizing g m with
  | zero => simpa using hg
  | succ k ih =>
    rw [iteratedDeriv_succ']
    exact ih m (hg.derivWithin (by norm_cast))

private theorem isBigO_div_sq_of_pow_six {φ : ℝ → ℝ}
    (hφ : φ =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6)) :
    (fun h : ℝ ↦ φ h / h ^ 2) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4) := by
  rw [Asymptotics.isBigO_iff] at hφ ⊢
  obtain ⟨C, hC⟩ := hφ
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with h hh hne
  have hne' : h ≠ 0 := hne
  simp only [Real.norm_eq_abs, abs_div, abs_pow] at hh ⊢
  rw [div_le_iff₀ (pow_pos (abs_pos.mpr hne') 2)]
  calc |φ h| ≤ C * |h| ^ 6 := hh
    _ = C * |h| ^ 4 * |h| ^ 2 := by ring

/-- Explicit fourth-order Taylor expansion of `fivePointCellLaplacian` on cell averages of a `C^6`
function `g`: it approximates `g''(x) + (1 / 24) g^{(4)}(x) Δx²` to `O(Δx⁴)`. -/
theorem fivePointCellLaplacian_cellAvg_taylor_isBigO {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 6 g x) :
    (fun dx : ℝ ↦
        fivePointCellLaplacian dx (fun k : ℤ ↦ weno5CellAvg g (x + (k : ℝ) * dx) dx) 0 -
          (iteratedDeriv 2 g x + (1 / 24 : ℝ) * iteratedDeriv 4 g x * dx ^ 2))
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 4) := by
  have hnum : (fun dx : ℝ ↦
        (-(1 / 12 : ℝ) * weno5CellAvg g (x + (-2 : ℝ) * dx) dx +
          (4 / 3 : ℝ) * weno5CellAvg g (x + (-1 : ℝ) * dx) dx -
          (5 / 2 : ℝ) * weno5CellAvg g (x + (0 : ℝ) * dx) dx +
          (4 / 3 : ℝ) * weno5CellAvg g (x + (1 : ℝ) * dx) dx -
          (1 / 12 : ℝ) * weno5CellAvg g (x + (2 : ℝ) * dx) dx) -
          (iteratedDeriv 2 g x * dx ^ 2 + (1 / 24 : ℝ) * iteratedDeriv 4 g x * dx ^ 4))
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 6) := by
    refine ((((((taylor_cellAvg_isBigO hg (-2)).const_mul_left (-(1 / 12 : ℝ))).add
      ((taylor_cellAvg_isBigO hg (-1)).const_mul_left (4 / 3 : ℝ))).add
      ((taylor_cellAvg_isBigO hg 0).const_mul_left (-(5 / 2 : ℝ)))).add
      ((taylor_cellAvg_isBigO hg 1).const_mul_left (4 / 3 : ℝ))).add
      ((taylor_cellAvg_isBigO hg 2).const_mul_left (-(1 / 12 : ℝ)))).congr_left fun dx ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_mul, Nat.cast_one]
    ring
  refine (isBigO_div_sq_of_pow_six hnum).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with dx hne
  have hne' : dx ≠ 0 := hne
  rw [fivePointCellLaplacian_apply]
  simp only [zero_sub, zero_add, Int.reduceNeg, Int.cast_neg, Int.cast_ofNat, Int.cast_one,
    Int.cast_zero]
  field_simp [hne']

/-- Fourth-order accuracy (`O(Δx⁴)`) of `fivePointCellLaplacian` on cell averages (`weno5CellAvg`)
relative to `weno5CellAvg (iteratedDeriv 2 g) x dx`. -/
theorem fivePointCellLaplacian_cellAvg_isBigO {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 6 g x) :
    (fun dx : ℝ ↦
        fivePointCellLaplacian dx (fun k : ℤ ↦ weno5CellAvg g (x + (k : ℝ) * dx) dx) 0 -
          weno5CellAvg (iteratedDeriv 2 g) x dx)
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 4) := by
  have hg2 : ContDiffAt ℝ 4 (iteratedDeriv 2 g) x :=
    contDiffAt_iteratedDeriv_of_contDiffAt 4 2 (by simpa using hg)
  have hiter : ∀ m : ℕ,
      iteratedDeriv m (iteratedDeriv 2 g) = iteratedDeriv (m + 2) g := fun m ↦ by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]
  have hcell2 : (fun dx : ℝ ↦
        weno5CellAvg (iteratedDeriv 2 g) x dx -
          (iteratedDeriv 2 g x + (1 / 24 : ℝ) * iteratedDeriv 4 g x * dx ^ 2))
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 4) := by
    refine (taylor_cellAvg_isBigO hg2 0).congr_left fun dx ↦ ?_
    simp only [zero_mul, add_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedDeriv_zero, Nat.factorial, Nat.cast_mul, Nat.cast_one, hiter 1, hiter 2, hiter 3]
    ring
  exact ((fivePointCellLaplacian_cellAvg_taylor_isBigO hg).sub hcell2).congr_left
    fun dx ↦ by ring

/-- Exact zero sum of the periodic five-point cell-average Laplacian over `ZMod N` (`[NeZero N]`).
-/
theorem sum_fivePointCellLaplacianZMod_eq_zero {N : ℕ} [NeZero N] (dx : ℝ) (u : ZMod N → ℝ) :
    ∑ j : ZMod N, fivePointCellLaplacianZMod dx u j = 0 := by
  simp_rw [fivePointCellLaplacianZMod_apply]
  rw [← Finset.mul_sum]
  have hshift : ∀ c : ZMod N, ∑ j : ZMod N, u (j + c) = ∑ j : ZMod N, u j := fun c ↦
    Fintype.sum_equiv (Equiv.addRight c) (fun j ↦ u (j + c)) u (fun _ ↦ rfl)
  have hm2 : ∑ j : ZMod N, u (j - 2) = ∑ j : ZMod N, u j := by
    simpa only [sub_eq_add_neg] using hshift (-2)
  have hm1 : ∑ j : ZMod N, u (j - 1) = ∑ j : ZMod N, u j := by
    simpa only [sub_eq_add_neg] using hshift (-1)
  have hexp : ∑ j : ZMod N,
      (-(1 / 12 : ℝ) * u (j - 2) + (4 / 3 : ℝ) * u (j - 1) - (5 / 2 : ℝ) * u j +
        (4 / 3 : ℝ) * u (j + 1) - (1 / 12 : ℝ) * u (j + 2)) =
      -(1 / 12 : ℝ) * (∑ j : ZMod N, u (j - 2)) + (4 / 3 : ℝ) * (∑ j : ZMod N, u (j - 1)) -
        (5 / 2 : ℝ) * (∑ j : ZMod N, u j) + (4 / 3 : ℝ) * (∑ j : ZMod N, u (j + 1)) -
        (1 / 12 : ℝ) * (∑ j : ZMod N, u (j + 2)) := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hexp, hm2, hm1, hshift 1, hshift 2]
  ring

/-- Matrix `D₄ : Matrix (ZMod N) (ZMod N) ℝ` representing the periodic five-point cell-average
Laplacian stencil `[-1/12, 4/3, -5/2, 4/3, -1/12]` (Algorithm 5, Section 3.1). -/
noncomputable def fivePointLaplacianMatrix (N : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  fun i k ↦
    (if k = i - 2 then -(1 / 12 : ℝ) else 0) +
    (if k = i - 1 then (4 / 3 : ℝ) else 0) +
    (if k = i then -(5 / 2 : ℝ) else 0) +
    (if k = i + 1 then (4 / 3 : ℝ) else 0) +
    (if k = i + 2 then -(1 / 12 : ℝ) else 0)

theorem fivePointLaplacianMatrix_def (N : ℕ) (i k : ZMod N) :
    fivePointLaplacianMatrix N i k =
      (if k = i - 2 then -(1 / 12 : ℝ) else 0) +
      (if k = i - 1 then (4 / 3 : ℝ) else 0) +
      (if k = i then -(5 / 2 : ℝ) else 0) +
      (if k = i + 1 then (4 / 3 : ℝ) else 0) +
      (if k = i + 2 then -(1 / 12 : ℝ) else 0) := by rfl

/-- Symmetry (`IsHermitian`) of `fivePointLaplacianMatrix N` for every `N : ℕ`. -/
theorem fivePointLaplacianMatrix_isHermitian (N : ℕ) :
    (fivePointLaplacianMatrix N).IsHermitian := by
  ext i k
  simp only [Matrix.conjTranspose_apply, star_trivial, fivePointLaplacianMatrix_def]
  simp only [
    show (i = k - 2) ↔ (k = i + 2) from ⟨fun h ↦ by subst h; ring, fun h ↦ by subst h; ring⟩,
    show (i = k - 1) ↔ (k = i + 1) from ⟨fun h ↦ by subst h; ring, fun h ↦ by subst h; ring⟩,
    show (i = k) ↔ (k = i) from eq_comm,
    show (i = k + 1) ↔ (k = i - 1) from ⟨fun h ↦ by subst h; ring, fun h ↦ by subst h; ring⟩,
    show (i = k + 2) ↔ (k = i - 2) from ⟨fun h ↦ by subst h; ring, fun h ↦ by subst h; ring⟩]
  ring

/-- Matrix-vector action of `(dx ^ 2)⁻¹ • fivePointLaplacianMatrix N` coincides with
`fivePointCellLaplacianZMod dx u`. -/
theorem fivePointLaplacianMatrix_mulVec_eq {N : ℕ} [NeZero N] (dx : ℝ) (u : ZMod N → ℝ) :
    (dx ^ 2)⁻¹ • (fivePointLaplacianMatrix N *ᵥ u) = fivePointCellLaplacianZMod dx u := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul, fivePointCellLaplacianZMod_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, fivePointLaplacianMatrix_def, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Exact sum-of-squares energy identity for `-D₄`:
`-(u ⬝ᵥ (D₄ *ᵥ u))` equals
`∑ j, (u (j + 1) - u j)^2 + (1 / 12) ∑ j, (u (j + 1) - 2 * u j + u (j - 1))^2`,
valid for every `[NeZero N]`. -/
theorem neg_dotProduct_fivePointLaplacianMatrix_mulVec {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    -(u ⬝ᵥ (fivePointLaplacianMatrix N *ᵥ u)) =
      (∑ j : ZMod N, (u (j + 1) - u j) ^ 2) +
        (1 / 12 : ℝ) * ∑ j : ZMod N, (u (j + 1) - 2 * u j + u (j - 1)) ^ 2 := by
  have hmul : ∀ i : ZMod N, (fivePointLaplacianMatrix N *ᵥ u) i =
      -(1 / 12 : ℝ) * u (i - 2) + (4 / 3 : ℝ) * u (i - 1) -
        (5 / 2 : ℝ) * u i + (4 / 3 : ℝ) * u (i + 1) - (1 / 12 : ℝ) * u (i + 2) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, fivePointLaplacianMatrix_def, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hshift : ∀ (f : ZMod N → ℝ) (c : ZMod N),
      ∑ j : ZMod N, f (j + c) = ∑ j : ZMod N, f j := fun f c ↦
    Fintype.sum_equiv (Equiv.addRight c) (fun j ↦ f (j + c)) f (fun _ ↦ rfl)
  set S0 : ℝ := ∑ j : ZMod N, u j ^ 2
  set S1 : ℝ := ∑ j : ZMod N, u j * u (j + 1)
  set S2 : ℝ := ∑ j : ZMod N, u j * u (j + 2)
  have hu_p1_sq : ∑ j : ZMod N, u (j + 1) ^ 2 = S0 := hshift (fun j ↦ u j ^ 2) 1
  have hu_m1_sq : ∑ j : ZMod N, u (j - 1) ^ 2 = S0 := by
    simpa only [sub_eq_add_neg] using hshift (fun j ↦ u j ^ 2) (-1)
  have hp1_cross : ∑ j : ZMod N, u (j + 1) * u j = S1 :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hm1_cross : ∑ j : ZMod N, u j * u (j - 1) = S1 := by
    simpa [sub_add_cancel, mul_comm] using (hshift (fun j ↦ u j * u (j - 1)) 1).symm
  have hm2_cross : ∑ j : ZMod N, u j * u (j - 2) = S2 := by
    simpa [sub_add_cancel, mul_comm] using (hshift (fun j ↦ u j * u (j - 2)) 2).symm
  have hp1_m1_cross : ∑ j : ZMod N, u (j + 1) * u (j - 1) = S2 := by
    have heq := hshift (fun j ↦ u (j + 1) * u (j - 1)) 1
    have hfun : (fun j : ZMod N ↦ u (j + 1 + 1) * u (j + 1 - 1)) =
        fun j ↦ u j * u (j + 2) := by
      ext j; rw [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring, mul_comm]
    exact (hfun ▸ heq).symm
  have hlhs : -(u ⬝ᵥ (fivePointLaplacianMatrix N *ᵥ u)) =
      (5 / 2 : ℝ) * S0 - (8 / 3 : ℝ) * S1 + (1 / 6 : ℝ) * S2 := by
    have hexp : u ⬝ᵥ (fivePointLaplacianMatrix N *ᵥ u) =
        ∑ j : ZMod N, (-(1 / 12 : ℝ) * (u j * u (j - 2)) + (4 / 3 : ℝ) * (u j * u (j - 1)) -
          (5 / 2 : ℝ) * u j ^ 2 + (4 / 3 : ℝ) * (u j * u (j + 1)) -
          (1 / 12 : ℝ) * (u j * u (j + 2))) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hmul j]; ring
    rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hm2_cross, hm1_cross]
    change -(-(1 / 12 : ℝ) * S2 + (4 / 3 : ℝ) * S1 - (5 / 2 : ℝ) * S0 +
        (4 / 3 : ℝ) * S1 - (1 / 12 : ℝ) * S2) = _
    ring
  have hrhs1 : ∑ j : ZMod N, (u (j + 1) - u j) ^ 2 = 2 * S0 - 2 * S1 := by
    have hexp : ∑ j : ZMod N, (u (j + 1) - u j) ^ 2 =
        ∑ j : ZMod N, (u (j + 1) ^ 2 - 2 * (u (j + 1) * u j) + u j ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hu_p1_sq, hp1_cross]
    change S0 - 2 * S1 + S0 = _
    ring
  have hrhs2 : ∑ j : ZMod N, (u (j + 1) - 2 * u j + u (j - 1)) ^ 2 =
      6 * S0 - 8 * S1 + 2 * S2 := by
    have hexp : ∑ j : ZMod N, (u (j + 1) - 2 * u j + u (j - 1)) ^ 2 =
        ∑ j : ZMod N, (u (j + 1) ^ 2 + 4 * u j ^ 2 + u (j - 1) ^ 2 -
          4 * (u (j + 1) * u j) - 4 * (u j * u (j - 1)) + 2 * (u (j + 1) * u (j - 1))) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hu_p1_sq, hu_m1_sq, hp1_cross, hm1_cross, hp1_m1_cross]
    change S0 + 4 * S0 + S0 - 4 * S1 - 4 * S1 + 2 * S2 = _
    ring
  rw [hlhs, hrhs1, hrhs2]; ring

/-- Nonnegativity of `-(u ⬝ᵥ (fivePointLaplacianMatrix N *ᵥ u))` for every `u : ZMod N → ℝ`. -/
theorem neg_dotProduct_fivePointLaplacianMatrix_mulVec_nonneg {N : ℕ} [NeZero N]
    (u : ZMod N → ℝ) :
    0 ≤ -(u ⬝ᵥ (fivePointLaplacianMatrix N *ᵥ u)) := by
  rw [neg_dotProduct_fivePointLaplacianMatrix_mulVec]
  positivity

/-- Positive definiteness of the implicit Algorithm 5 operator `I - α • D₄` whenever `0 ≤ α` and
`[NeZero N]`. -/
theorem posDef_one_sub_smul_fivePointLaplacianMatrix {N : ℕ} [NeZero N]
    {α : ℝ} (hα : 0 ≤ α) :
    ((1 : Matrix (ZMod N) (ZMod N) ℝ) - α • fivePointLaplacianMatrix N).PosDef := by
  have hsym :
      ((1 : Matrix (ZMod N) (ZMod N) ℝ) - α • fivePointLaplacianMatrix N).IsHermitian := by
    ext i k
    have hD := congrFun (congrFun (fivePointLaplacianMatrix_isHermitian N) i) k
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul] at hD ⊢
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik, hD]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun u hu ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hpos_uu : 0 < u ⬝ᵥ u := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
    have hle : u j₀ ^ 2 ≤ ∑ j : ZMod N, u j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ j₀)
    have hsq : (∑ j : ZMod N, u j ^ 2) = u ⬝ᵥ u :=
      Finset.sum_congr rfl fun j _ ↦ sq (u j)
    linarith [sq_pos_of_ne_zero hj₀]
  have hquad := neg_dotProduct_fivePointLaplacianMatrix_mulVec_nonneg u
  linarith [mul_nonneg hα hquad]

/-- Bijectivity of `(1 - α • fivePointLaplacianMatrix N).mulVec` for `0 ≤ α` and `[NeZero N]`. -/
theorem bijective_one_sub_smul_fivePointLaplacianMatrix_mulVec {N : ℕ} [NeZero N]
    {α : ℝ} (hα : 0 ≤ α) :
    Function.Bijective ((1 - α • fivePointLaplacianMatrix N).mulVec) := by
  have hpd := posDef_one_sub_smul_fivePointLaplacianMatrix (N := N) hα
  exact ⟨hpd.mulVec_injective, Matrix.mulVec_surjective_iff_isUnit.mpr hpd.isUnit⟩

/-- Unique solvability of the Algorithm 5 implicit linear system `(I - α • D₄) u = b`
whenever `0 ≤ α` and `[NeZero N]`. -/
theorem existsUnique_one_sub_smul_fivePointLaplacianMatrix_mulVec {N : ℕ} [NeZero N]
    {α : ℝ} (hα : 0 ≤ α) (b : ZMod N → ℝ) :
    ∃! u : ZMod N → ℝ, (1 - α • fivePointLaplacianMatrix N) *ᵥ u = b :=
  (bijective_one_sub_smul_fivePointLaplacianMatrix_mulVec hα).existsUnique b

end FivePointCellLaplacian

end Papers.arxiv_2204_03682
