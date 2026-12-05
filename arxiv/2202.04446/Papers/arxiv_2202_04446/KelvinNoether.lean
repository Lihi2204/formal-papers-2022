module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darryl D. Holm, Ruiao Hu, Oliver D. Street,
   "Coupling of waves to sea surface currents via horizontal density gradients",
   arXiv:2202.04446 (v1), https://arxiv.org/abs/2202.04446, DOI:
   https://doi.org/10.1007/978-3-031-18988-3_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04446.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Calculus.DifferentialForm.Flow
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Kelvin–Noether Circulation Theorems for Thermal Wave-Current Coupling

Formalizes Sections 2.1–2.2 (`\eqref{HP-WCI-A}`--`\eqref{KNthm-current}`) of Holm–Hu–Street
(`arXiv:2202.04446v1`): Lagrangian densities, flow-line oscillator ODEs, $\delta\zeta$ first
variation, diamond pairing on $[0, 1]^2$, moving-loop differentiation, Euler–Poincaré reduction,
Theorem 1, Corollary 2, Remarks 2.1–2.2, and the incompressible Euler momentum equation.

## Formalization Notes

* In `\eqref{var-derivs}`, the $\delta\zeta$ Euler–Lagrange equation prints
  $-D\zeta\rho_{\mathrm{ref}}/Fr^2 = 0$ instead of $+D\zeta\rho_{\mathrm{ref}}/Fr^2 = 0$;
  `comLagrangianDensity_delta_zeta_integrand` confirms the exact first variation of
  `\eqref{HP-WCI}`, while `kelvinNoether_current` holds under the consistent `+` sign.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04446

open ContinuousAlternatingMap MeasureTheory Set TauCeti TauCeti.PDE
open scoped Gradient InnerProductSpace Interval Topology

/-! ### Private Calculus, Divergence, and Eulerian Form Helpers -/

private def clmToOneForm : (PlanarVec →L[ℝ] ℝ) →L[ℝ] (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap

private def oneFormToCLM : (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (PlanarVec →L[ℝ] ℝ) :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma oneFormToCLM_apply (α : PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) (u : PlanarVec) :
    oneFormToCLM α u = α (fun _ ↦ u) := by
  conv_rhs =>
    rw [← (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ) (0 : Fin 1)).apply_symm_apply α]
  rfl

private lemma sharpOneForm_eq_clm (v : PlanarVec → PlanarVec) :
    sharpOneForm v = fun y ↦ clmToOneForm (innerSL ℝ (v y)) :=
  funext fun y ↦ by rw [sharpOneForm_def]; rfl

private lemma spatialDiff_eq_clm (f : PlanarVec → ℝ) :
    spatialDiff f = fun y ↦ clmToOneForm (fderiv ℝ f y) :=
  funext fun y ↦ ContinuousAlternatingMap.ext fun ξ ↦ by
    simp [spatialDiff_apply, clmToOneForm, ofSubsingletonLIE_apply]

private lemma isLagrangianFlow_singleton {φ v : ℝ → PlanarVec → PlanarVec} {I : Set ℝ} {t₀ : ℝ}
    (hflow : IsLagrangianFlow φ v I) (ht₀ : t₀ ∈ I) : IsLagrangianFlow φ v {t₀} :=
  isLagrangianFlow_iff.mpr fun _ ht r₀ ↦ by
    rw [mem_singleton_iff.mp ht]; exact (isLagrangianFlow_iff.mp hflow) t₀ ht₀ r₀

private lemma halfNormSq_eq_inner (v : PlanarVec → PlanarVec) :
    (fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2) = fun y ↦ (1 / 2 : ℝ) * ⟪v y, v y⟫_ℝ :=
  funext fun y ↦ by rw [real_inner_self_eq_norm_sq]

private lemma partialTime_fderiv_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → PlanarVec → G} {t : ℝ} {r : PlanarVec}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, r)) (w : PlanarVec) :
    DifferentiableAt ℝ (fun s ↦ fderiv ℝ (F s) r) t ∧
      deriv (fun s ↦ fderiv ℝ (F s) r w) t = fderiv ℝ (fun y ↦ partialTime F t y) r w := by
  let U := Function.uncurry F
  have hsp : HasDerivAt (spatialFDeriv (𝕜 := ℝ) U r) (fderiv ℝ (timeFDeriv U t) r) t :=
    hasDerivAt_spatialFDeriv (by simpa using hF)
  have hU_ev : ∀ᶠ p in 𝓝 (t, r), DifferentiableAt ℝ U p :=
    (hF.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hs_ev : (fun s ↦ fderiv ℝ (F s) r) =ᶠ[𝓝 t] spatialFDeriv (𝕜 := ℝ) U r :=
    ((continuousAt_id.prodMk continuousAt_const).eventually hU_ev).mono
      fun s (hs : DifferentiableAt ℝ U (s, r)) ↦ fderiv_timeSlice (F := U) hs
  have hds := hsp.congr_of_eventuallyEq hs_ev
  have hpt_ev : (fun y ↦ partialTime F t y) =ᶠ[𝓝 r] timeFDeriv U t :=
    (hF.of_le one_le_two).deriv_parameterCurve_eventuallyEq_timeFDeriv.mono fun y hy ↦ by
      dsimp only; rw [partialTime_apply]; exact hy
  have hdw := ((ContinuousLinearMap.apply ℝ G w).hasFDerivAt.comp_hasDerivAt t hds).deriv
  change deriv (fun s ↦ fderiv ℝ (F s) r w) t = fderiv ℝ (timeFDeriv U t) r w at hdw
  exact ⟨hds.differentiableAt, hdw.trans (by rw [hpt_ev.fderiv_eq])⟩

private lemma differentiableAt_sharpOneForm {v : PlanarVec → PlanarVec} {r : PlanarVec}
    (hv : DifferentiableAt ℝ v r) : DifferentiableAt ℝ (sharpOneForm v) r := by
  rw [sharpOneForm_eq_clm]
  exact clmToOneForm.differentiableAt.comp r ((innerSL ℝ).differentiableAt.comp r hv)

private lemma differentiableAt_spatialDiff {f : PlanarVec → ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 f r) : DifferentiableAt ℝ (spatialDiff f) r := by
  rw [spatialDiff_eq_clm]
  exact clmToOneForm.differentiableAt.comp r
    ((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero)

private lemma differentiableAt_spatialDiff_time {f : ℝ → PlanarVec → ℝ}
    {t : ℝ} {r : PlanarVec} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, r)) :
    DifferentiableAt ℝ (fun s ↦ spatialDiff (f s) r) t := by
  simp_rw [spatialDiff_eq_clm]
  exact clmToOneForm.differentiableAt.comp t (partialTime_fderiv_eq hf 0).1

private lemma continuous_spatialDiff {f : PlanarVec → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (spatialDiff f) := by
  rw [spatialDiff_eq_clm]; exact clmToOneForm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma continuous_oneForm_eval {α : PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ}
    {loop : ℝ → PlanarVec} (hα : Continuous α) (hloop : ContDiff ℝ 1 loop) :
    Continuous (fun s ↦ α (loop s) (fun _ ↦ deriv loop s)) := by
  have hde : deriv loop = fun s ↦ fderiv ℝ loop s 1 := by ext s; rw [fderiv_eq_smul_deriv]; simp
  have hdc : Continuous (deriv loop) := hde ▸
    (ContinuousLinearMap.apply ℝ PlanarVec (1 : ℝ)).continuous.comp
      (hloop.continuous_fderiv one_ne_zero)
  have heq : (fun s ↦ α (loop s) (fun _ ↦ deriv loop s)) =
      fun s ↦ oneFormToCLM (α (loop s)) (deriv loop s) :=
    funext fun s ↦ (oneFormToCLM_apply _ _).symm
  rw [heq]; exact (oneFormToCLM.continuous.comp (hα.comp hloop.continuous)).clm_apply hdc

private lemma spatialDiff_add {f g : PlanarVec → ℝ} {r : PlanarVec}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    spatialDiff (fun y ↦ f y + g y) r = spatialDiff f r + spatialDiff g r := by
  ext ξ; simp [spatialDiff_apply, fderiv_fun_add hf hg]

private lemma spatialDiff_sub {f g : PlanarVec → ℝ} {r : PlanarVec}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    spatialDiff (fun y ↦ f y - g y) r = spatialDiff f r - spatialDiff g r := by
  ext ξ; simp [spatialDiff_apply, fderiv_fun_sub hf hg]

private lemma spatialDiff_const_mul (c : ℝ) {f : PlanarVec → ℝ} {r : PlanarVec}
    (hf : DifferentiableAt ℝ f r) : spatialDiff (fun y ↦ c * f y) r = c • spatialDiff f r := by
  ext ξ; simp [spatialDiff_apply, fderiv_const_mul hf]

private lemma spatialDiff_mul {f g : PlanarVec → ℝ} {r : PlanarVec}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    spatialDiff (fun y ↦ f y * g y) r = f r • spatialDiff g r + g r • spatialDiff f r := by
  ext ξ
  simp only [spatialDiff_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, fderiv_fun_mul hf hg,
    _root_.add_apply, _root_.smul_apply]

private lemma pointwiseDiv_smul {f : PlanarVec → ℝ} {F : PlanarVec → PlanarVec} {r : PlanarVec}
    (hf : DifferentiableAt ℝ f r) (hF : DifferentiableAt ℝ F r) :
    pointwiseDiv (fun y ↦ f y • F y) r = f r * pointwiseDiv F r + ⟪F r, gradient f r⟫_ℝ := by
  rw [pointwiseDiv_euclideanFinTwo_eq, pointwiseDiv_euclideanFinTwo_eq]
  have hfd := (hf.hasFDerivAt.smul hF.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ f y • F y) r = _ at hfd
  rw [hfd]
  simp only [_root_.add_apply, _root_.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  rw [inner_planarVec_eq, gradient_coord f r 0, gradient_coord f r 1,
    partialSpace_apply, partialSpace_apply]
  ring

private lemma div_flux_plus_partialTime {v : ℝ → PlanarVec → PlanarVec}
    {f g : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hft : DifferentiableAt ℝ (fun s ↦ f s r) t) (hgt : DifferentiableAt ℝ (fun s ↦ g s r) t)
    (hfx : DifferentiableAt ℝ (f t) r) (hgx : DifferentiableAt ℝ (g t) r)
    (hvx : DifferentiableAt ℝ (v t) r) :
    partialTime (fun s y ↦ f s y * g s y) t r +
      pointwiseDiv (fun y ↦ (f t y * g t y) • v t y) r =
      f t r * materialDeriv v g t r +
        g t r * (partialTime f t r + pointwiseDiv (fun y ↦ f t y • v t y) r) := by
  have hpt : partialTime (fun s y ↦ f s y * g s y) t r =
      f t r * partialTime g t r + g t r * partialTime f t r := by
    simp only [partialTime_apply, deriv_fun_mul hft hgt]; ring
  have hgrad : gradient (fun y ↦ f t y * g t y) r =
      f t r • gradient (g t) r + g t r • gradient (f t) r := by
    apply (InnerProductSpace.toDual ℝ PlanarVec).injective
    simp only [toDual_gradient, map_add, map_smul, fderiv_fun_mul hfx hgx]
  rw [hpt, pointwiseDiv_smul (hfx.fun_mul hgx) hvx, hgrad, inner_add_right,
    inner_smul_right, inner_smul_right, pointwiseDiv_smul hfx hvx, materialDeriv_apply]
  ring

private lemma eulerianFormDeriv_smul {v : ℝ → PlanarVec → PlanarVec}
    {f : ℝ → PlanarVec → ℝ} {ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ}
    {t : ℝ} {r : PlanarVec}
    (hft : DifferentiableAt ℝ (fun s ↦ f s r) t) (hωt : DifferentiableAt ℝ (fun s ↦ ω s r) t)
    (hfx : DifferentiableAt ℝ (f t) r) (hωx : DifferentiableAt ℝ (ω t) r) :
    eulerianFormDeriv v (fun s y ↦ f s y • ω s y) t r =
      materialDeriv v f t r • ω t r + f t r • eulerianFormDeriv v ω t r := by
  have hpt : partialTimeForm (fun s y ↦ f s y • ω s y) t r =
      partialTime f t r • ω t r + f t r • partialTimeForm ω t r := by
    rw [partialTimeForm_def, partialTimeForm_def, partialTime_apply, deriv_fun_smul hft hωt,
      add_comm]
  have hlie : lieDerivForm (v t) (fun y ↦ f t y • ω t y) r =
      ⟪v t r, gradient (f t) r⟫_ℝ • ω t r + f t r • lieDerivForm (v t) (ω t) r := by
    rw [lieDerivForm_def, lieDerivForm_def, fderiv_fun_smul hfx hωx]
    have hg : (fderiv ℝ (f t) r) (v t r) = ⟪v t r, gradient (f t) r⟫_ℝ :=
      inner_gradient_left.symm.trans (real_inner_comm _ _)
    ext ξ
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, fderivCompContinuousLinearMap_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, hg]
    ring
  rw [eulerianFormDeriv_def, hpt, hlie, eulerianFormDeriv_def, materialDeriv_apply,
    add_smul, smul_add]
  abel

private lemma eulerianFormDeriv_spatialDiff {v : ℝ → PlanarVec → PlanarVec}
    {f : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, r)) (hft : ContDiffAt ℝ 2 (f t) r)
    (hv : DifferentiableAt ℝ (v t) r) :
    eulerianFormDeriv v (fun s y ↦ spatialDiff (f s) y) t r =
      spatialDiff (materialDeriv v f t) r := by
  have hpt : partialTimeForm (fun s y ↦ spatialDiff (f s) y) t r =
      spatialDiff (partialTime f t) r := by
    ext ξ
    have hev : ξ = fun _ ↦ ξ 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hev, partialTimeForm_apply (differentiableAt_spatialDiff_time hf) (ξ 0)]
    simp only [spatialDiff_apply_const]; exact (partialTime_fderiv_eq hf (ξ 0)).2
  have hlie : lieDerivForm (v t) (spatialDiff (f t)) r =
      spatialDiff (fun y ↦ ⟪v t y, gradient (f t) y⟫_ℝ) r := by
    rw [lieDerivForm_eq_curryLeft_extDeriv_add (differentiableAt_spatialDiff hft) hv,
      extDeriv_spatialDiff_eq_zero hft]
    have hzero : ((0 : PlanarVec [⋀^Fin 2]→L[ℝ] ℝ).curryLeft (v t r)) = 0 := by ext ξ; simp
    have hcur : (fun y ↦ (spatialDiff (f t) y).curryLeft (v t y)) =
        fun y ↦ constOfIsEmpty ℝ PlanarVec (Fin 0) ⟪v t y, gradient (f t) y⟫_ℝ :=
      funext fun y ↦ ContinuousAlternatingMap.ext fun _ ↦ by
        simp [ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [hzero, zero_add, hcur, spatialDiff_def, differentialOneForm_eq_extDeriv]
  have hdiff_pt : DifferentiableAt ℝ (partialTime f t) r := by
    have hpt_ev : (fun y ↦ partialTime f t y) =ᶠ[𝓝 r] timeFDeriv (Function.uncurry f) t :=
      (hf.of_le one_le_two).deriv_parameterCurve_eventuallyEq_timeFDeriv.mono fun y hy ↦ by
        dsimp only; rw [partialTime_apply]; exact hy
    exact hf.differentiableAt_timeFDeriv.congr_of_eventuallyEq hpt_ev
  have hdiff_adv : DifferentiableAt ℝ (fun y ↦ ⟪v t y, gradient (f t) y⟫_ℝ) r :=
    hv.inner ℝ ((InnerProductSpace.toDual ℝ PlanarVec).symm.toContinuousLinearMap.differentiableAt
      |>.comp r ((hft.fderiv_right (by norm_num)).differentiableAt one_ne_zero))
  rw [eulerianFormDeriv_def, hpt, hlie, ← spatialDiff_add hdiff_pt hdiff_adv]
  congr 1; funext y; rw [materialDeriv_apply]

private lemma loopCirculation_add_spatialDiff_eq
    {α : PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ} {g : PlanarVec → ℝ}
    {loop : ℝ → PlanarVec} {a b : ℝ} (hα : Continuous α) (hg : ContDiff ℝ 1 g)
    (hloop : ContDiff ℝ 1 loop) (hclosed : loop a = loop b) :
    loopCirculation (fun y ↦ α y + spatialDiff g y) loop a b = loopCirculation α loop a b := by
  have hα_int : IntervalIntegrable (fun s ↦ α (loop s) (fun _ ↦ deriv loop s)) volume a b :=
    (continuous_oneForm_eval hα hloop).intervalIntegrable a b
  have hg_int : IntervalIntegrable
      (fun s ↦ spatialDiff g (loop s) (fun _ ↦ deriv loop s)) volume a b :=
    (continuous_oneForm_eval (continuous_spatialDiff hg) hloop).intervalIntegrable a b
  rw [loopCirculation_eq_integral, loopCirculation_eq_integral]
  simp only [ContinuousAlternatingMap.add_apply]
  rw [intervalIntegral.integral_add hα_int hg_int, ← loopCirculation_eq_integral (ω := α),
    ← loopCirculation_eq_integral (ω := spatialDiff g),
    loopCirculation_spatialDiff_eq_zero hg hloop hclosed, add_zero]

private lemma contDiffOn_sharpOneForm {v : ℝ → PlanarVec → PlanarVec} {I : Set ℝ}
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ)) :
    ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ sharpOneForm (v s) y) (I ×ˢ univ) := by
  have heq : (Function.uncurry fun s y ↦ sharpOneForm (v s) y) = fun q ↦
      (clmToOneForm.comp (innerSL ℝ)) (Function.uncurry v q) :=
    funext fun ⟨_, _⟩ ↦ by dsimp only [Function.uncurry]; rw [sharpOneForm_eq_clm]; rfl
  rw [heq]; exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hv

private lemma contDiffOn_spatialDiff {f : ℝ → PlanarVec → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (I ×ˢ univ)) :
    ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ spatialDiff (f s) y) (I ×ˢ univ) := by
  let Φ : PlanarVec × ℝ → ℝ := fun p ↦ f p.2 p.1
  have hΦ : ContDiffOn ℝ ((1 : ℕ∞) + 1) Φ (univ ×ˢ I) := by
    have hc : Φ = Function.uncurry f ∘ ContinuousLinearEquiv.prodComm ℝ PlanarVec ℝ := rfl
    rw [hc]
    exact hf.comp (ContinuousLinearEquiv.prodComm ℝ PlanarVec ℝ).contDiff.contDiffOn
      fun _ hp ↦ ⟨hp.2, mem_univ _⟩
  have hfd : ContDiffOn ℝ (1 : ℕ∞) (fun q : ℝ × PlanarVec ↦ fderiv ℝ (f q.1) q.2) (I ×ˢ univ) :=
    (hΦ.fderiv_partial_of_isOpen (isOpen_univ.prod hI)).comp
      (ContinuousLinearEquiv.prodComm ℝ ℝ PlanarVec).contDiff.contDiffOn
      fun q (hq : q ∈ I ×ˢ (univ : Set PlanarVec)) ↦ ⟨mem_univ _, hq.1⟩
  have heq : (Function.uncurry fun s y ↦ spatialDiff (f s) y) = fun q ↦
      clmToOneForm (fderiv ℝ (f q.1) q.2) :=
    funext fun ⟨_, _⟩ ↦ by rw [Function.uncurry_apply_pair, spatialDiff_eq_clm]
  rw [heq]; exact clmToOneForm.contDiff.comp_contDiffOn hfd

private lemma massMomentum_div_plus_partialTime {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {wHat D ρ : ℝ → PlanarVec → ℝ} {I : Set ℝ}
    (hadv : SatisfiesAdvectionLaws v D ρ I) {t : ℝ} (ht : t ∈ I) {r : PlanarVec}
    (hwt : DifferentiableAt ℝ (fun s ↦ wHat s r) t) (hwx : DifferentiableAt ℝ (wHat t) r) :
    partialTime (fun s y ↦ P.sigma ^ 2 * D s y * ρ s y * wHat s y) t r +
      pointwiseDiv (fun y ↦ (P.sigma ^ 2 * D t y * ρ t y * wHat t y) • v t y) r =
      P.sigma ^ 2 * ρ t r * materialDeriv v wHat t r := by
  have ha := satisfiesAdvectionLaws_iff.mp hadv t ht r
  have hD_all : ∀ y, D t y = 1 := fun y ↦ (satisfiesAdvectionLaws_iff.mp hadv t ht y).2.2.2.2.2.1
  have hptD : partialTime D t r = 0 := by
    have hD1 : (fun y ↦ D t y • v t y) = v t := funext fun y ↦ by rw [hD_all y, one_smul]
    have h0 := ha.2.2.2.2.2.2.2.1
    rw [hD1, ha.2.2.2.2.2.2.1, add_zero] at h0; exact h0
  have h1 := div_flux_plus_partialTime (v := v) (f := fun s y ↦ (P.sigma ^ 2 * D s y) * ρ s y)
    (g := wHat) ((ha.2.2.2.1.const_mul _).fun_mul ha.2.2.2.2.1) hwt
    ((ha.2.1.const_mul _).fun_mul ha.2.2.1) hwx ha.1
  have h2 := div_flux_plus_partialTime (v := v) (f := fun s y ↦ P.sigma ^ 2 * D s y) (g := ρ)
    (ha.2.2.2.1.const_mul _) ha.2.2.2.2.1 (ha.2.1.const_mul _) ha.2.2.1 ha.1
  have hpt_const : partialTime (fun s y ↦ P.sigma ^ 2 * D s y) t r = 0 := by
    rw [partialTime_apply, deriv_const_mul _ ha.2.2.2.1, ← partialTime_apply, hptD, mul_zero]
  have hdiv_D : pointwiseDiv (fun y ↦ (P.sigma ^ 2 * D t y) • v t y) r = 0 := by
    have hDv : (fun y ↦ (P.sigma ^ 2 * D t y) • v t y) = fun y ↦ P.sigma ^ 2 • v t y :=
      funext fun y ↦ by rw [hD_all y, mul_one]
    have hg0 : gradient (fun _ : PlanarVec ↦ P.sigma ^ 2) r = 0 := by simp [gradient]
    rw [hDv, pointwiseDiv_smul (differentiableAt_const _) ha.1, ha.2.2.2.2.2.2.1, mul_zero,
      zero_add, hg0, inner_zero_right]
  change _ = (P.sigma ^ 2 * D t r * ρ t r) * materialDeriv v wHat t r +
      wHat t r * (partialTime (fun s y ↦ P.sigma ^ 2 * D s y * ρ s y) t r +
        pointwiseDiv (fun y ↦ (P.sigma ^ 2 * D t y * ρ t y) • v t y) r) at h1
  rw [h1, h2, ha.2.2.2.2.2.2.2.2, mul_zero, zero_add, hpt_const, hdiv_D, add_zero,
    mul_zero, mul_zero, add_zero, ha.2.2.2.2.2.1, mul_one]

/-! ### Section 1: §2.1 Kinematics, Lagrangians, Oscillator Flow-Lines, and Diamond Pairing -/

/-- Chain rule along a horizontal Lagrangian flow line $r(s) = \phi_s(r_0)$:
$\frac{d}{ds}\big|_{s=t} f(s, \phi_s(r_0)) = (\partial_t + \hat{\mathbf{v}}\cdot\nabla)
f(t, \phi_t(r_0))$. -/
theorem hasDerivAt_comp_lagrangianFlow {φ v : ℝ → PlanarVec → PlanarVec}
    {f : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t : ℝ} {r₀ : PlanarVec}
    (hflow : IsLagrangianFlow φ v I) (ht : t ∈ I)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, φ t r₀)) :
    HasDerivAt (fun s ↦ f s (φ s r₀)) (materialDeriv v f t (φ t r₀)) t := by
  have hcomp := TauCeti.hasDerivAt_comp_prodMk hf ((isLagrangianFlow_iff.mp hflow) t ht r₀).1
  have ht_deriv := (hasDerivAt_parameterCurve_uncurry hf).deriv
  have hsp : spatialFDeriv (𝕜 := ℝ) (Function.uncurry f) (φ t r₀) t (v t (φ t r₀)) =
      ⟪v t (φ t r₀), gradient (f t) (φ t r₀)⟫_ℝ := by
    rw [← fderiv_timeSlice (F := Function.uncurry f) hf]
    exact inner_gradient_left.symm.trans (real_inner_comm _ _)
  rwa [timeFDeriv_apply, ← ht_deriv, hsp, ← partialTime_apply, ← materialDeriv_apply] at hcomp

private lemma flowLine_deriv_eq_wHat {φ v : ℝ → PlanarVec → PlanarVec}
    {ζ wHat : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t : ℝ} {r₀ : PlanarVec}
    (hflow : IsLagrangianFlow φ v I) (ht : t ∈ interior I)
    (hζ_cd : ContDiffAt ℝ 1 (Function.uncurry ζ) (t, φ t r₀))
    (hw : ∀ s ∈ I, wHat s (φ s r₀) = materialDeriv v ζ s (φ s r₀)) :
    ∀ᶠ s in 𝓝 t, deriv (fun u ↦ ζ u (φ u r₀)) s = wHat s (φ s r₀) := by
  have hζ_ev : ∀ᶠ p in 𝓝 (t, φ t r₀), DifferentiableAt ℝ (Function.uncurry ζ) p :=
    (hζ_cd.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hφ_c := ((isLagrangianFlow_iff.mp hflow) t (interior_subset ht) r₀).1.continuousAt
  filter_upwards [mem_interior_iff_mem_nhds.mp ht,
    (continuousAt_id.prodMk hφ_c).eventually hζ_ev] with s hsI hsζ
  rw [hw s hsI, (hasDerivAt_comp_lagrangianFlow hflow hsI hsζ).deriv]

/-- Preliminary Hamilton's principle Lagrangian density (`\eqref{HP-WCI-A}`) before buoyancy
de-synchronisation of the gravitational potential energy. -/
def prelimComLagrangianDensity (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (ζ D ρ p : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) : ℝ :=
  ((1 / 2 : ℝ) * (‖v t r‖ ^ 2 + P.sigma ^ 2 * materialDeriv v ζ t r ^ 2) -
    ζ t r ^ 2 / (2 * P.froude ^ 2)) * (D t r * ρ t r) - p t r * (D t r - 1)

lemma prelimComLagrangianDensity_def (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (ζ D ρ p : ℝ → PlanarVec → ℝ) :
    prelimComLagrangianDensity P v ζ D ρ p = fun t r ↦
      ((1 / 2 : ℝ) * (‖v t r‖ ^ 2 + P.sigma ^ 2 * materialDeriv v ζ t r ^ 2) -
        ζ t r ^ 2 / (2 * P.froude ^ 2)) * (D t r * ρ t r) - p t r * (D t r - 1) := (rfl)

@[simp, grind =] lemma prelimComLagrangianDensity_apply (P : ComParams)
    (v : ℝ → PlanarVec → PlanarVec) (ζ D ρ p : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) :
    prelimComLagrangianDensity P v ζ D ρ p t r =
      ((1 / 2 : ℝ) * (‖v t r‖ ^ 2 + P.sigma ^ 2 * materialDeriv v ζ t r ^ 2) -
        ζ t r ^ 2 / (2 * P.froude ^ 2)) * (D t r * ρ t r) - p t r * (D t r - 1) := (rfl)

/-- Buoyancy-modulated C$\circ$M Hamilton's principle Lagrangian density (`\eqref{HP-WCI}`) using
the constant reference density ratio $\rho_{\mathrm{ref}} / \rho$ (`\eqref{rho-term}`). -/
def comLagrangianDensity (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (ζ D ρ p : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) : ℝ :=
  ((1 / 2 : ℝ) * (‖v t r‖ ^ 2 + P.sigma ^ 2 * materialDeriv v ζ t r ^ 2) -
    (P.rhoRef / ρ t r) * (ζ t r ^ 2 / (2 * P.froude ^ 2))) * (D t r * ρ t r) -
    p t r * (D t r - 1)

lemma comLagrangianDensity_def (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (ζ D ρ p : ℝ → PlanarVec → ℝ) :
    comLagrangianDensity P v ζ D ρ p = fun t r ↦
      ((1 / 2 : ℝ) * (‖v t r‖ ^ 2 + P.sigma ^ 2 * materialDeriv v ζ t r ^ 2) -
        (P.rhoRef / ρ t r) * (ζ t r ^ 2 / (2 * P.froude ^ 2))) * (D t r * ρ t r) -
        p t r * (D t r - 1) := (rfl)

@[simp, grind =] lemma comLagrangianDensity_apply (P : ComParams)
    (v : ℝ → PlanarVec → PlanarVec) (ζ D ρ p : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) :
    comLagrangianDensity P v ζ D ρ p t r =
      ((1 / 2 : ℝ) * (‖v t r‖ ^ 2 + P.sigma ^ 2 * materialDeriv v ζ t r ^ 2) -
        (P.rhoRef / ρ t r) * (ζ t r ^ 2 / (2 * P.froude ^ 2))) * (D t r * ρ t r) -
        p t r * (D t r - 1) := (rfl)

/-- From the Euler–Lagrange equation of `prelimComLagrangianDensity`, buoyancy cancels so a flow
line $z(t) = \zeta(t, \phi_t(r_0))$ executes harmonic oscillations $\sigma^2 \ddot{z}(t) =
-z(t)/Fr^2$ independently of $\rho_0(r_0)$ (`\eqref{Osc-eqn1}`). -/
theorem prelim_oscillator_flowLine {P : ComParams} {v φ : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t : ℝ} {r₀ : PlanarVec}
    (hadv : SatisfiesAdvectionLaws v D ρ I) (hflow : IsLagrangianFlow φ v I)
    (ht : t ∈ interior I) (hρ : ρ t (φ t r₀) ≠ 0)
    (hwHat_eq : ∀ s ∈ I, ∀ r, wHat s r = materialDeriv v ζ s r)
    (hζ_cd : ContDiffAt ℝ 1 (Function.uncurry ζ) (t, φ t r₀))
    (hwHat_joint : DifferentiableAt ℝ (Function.uncurry wHat) (t, φ t r₀))
    (hEL : partialTime (fun s y ↦ P.sigma ^ 2 * D s y * ρ s y * wHat s y) t (φ t r₀) +
      pointwiseDiv (fun y ↦ (P.sigma ^ 2 * D t y * ρ t y * wHat t y) • v t y) (φ t r₀) +
      D t (φ t r₀) * ρ t (φ t r₀) * (ζ t (φ t r₀) / P.froude ^ 2) = 0) :
    HasDerivAt (fun s ↦ wHat s (φ s r₀)) (-(ζ t (φ t r₀) / (P.sigma ^ 2 * P.froude ^ 2))) t ∧
      P.sigma ^ 2 * deriv (deriv (fun s ↦ ζ s (φ s r₀))) t = -(ζ t (φ t r₀) / P.froude ^ 2) := by
  have htI : t ∈ I := interior_subset ht
  have ha := satisfiesAdvectionLaws_iff.mp hadv t htI (φ t r₀)
  have hwt : DifferentiableAt ℝ (fun s ↦ wHat s (φ t r₀)) t := by
    change DifferentiableAt ℝ (Function.uncurry wHat ∘ fun s ↦ (s, φ t r₀)) t
    exact hwHat_joint.comp t (differentiableAt_id.prodMk (differentiableAt_const _))
  have hwx : DifferentiableAt ℝ (wHat t) (φ t r₀) := by
    change DifferentiableAt ℝ (Function.uncurry wHat ∘ fun y ↦ (t, y)) (φ t r₀)
    exact hwHat_joint.comp (φ t r₀) ((differentiableAt_const _).prodMk differentiableAt_id)
  rw [massMomentum_div_plus_partialTime (P := P) hadv htI hwt hwx, ha.2.2.2.2.2.1, one_mul] at hEL
  have hmw : materialDeriv v wHat t (φ t r₀) =
      -(ζ t (φ t r₀) / (P.sigma ^ 2 * P.froude ^ 2)) := by
    have hsum := (mul_eq_zero.mp (show ρ t (φ t r₀) *
        (P.sigma ^ 2 * materialDeriv v wHat t (φ t r₀) + ζ t (φ t r₀) / P.froude ^ 2) = 0 by
      linarith)).resolve_left hρ
    field_simp [P.hsigma]; linarith
  have hdw := hasDerivAt_comp_lagrangianFlow hflow htI hwHat_joint
  rw [hmw] at hdw
  have hev := flowLine_deriv_eq_wHat hflow ht hζ_cd fun s hsI ↦ hwHat_eq s hsI (φ s r₀)
  refine ⟨hdw, ?_⟩
  rw [(hdw.congr_of_eventuallyEq hev).deriv]; field_simp [P.hsigma]

/-- Exact first-variation integrand of `comLagrangianDensity` (`\eqref{HP-WCI}`) under
$\zeta \mapsto \zeta + \varepsilon \eta$, confirming the `+` sign vs the `-` typo in
`\eqref{var-derivs}`. -/
theorem comLagrangianDensity_delta_zeta_integrand {P : ComParams}
    {v : ℝ → PlanarVec → PlanarVec} {ζ η D ρ p : ℝ → PlanarVec → ℝ}
    {t : ℝ} {r : PlanarVec} (hρ : ρ t r ≠ 0)
    (hζ_t : DifferentiableAt ℝ (fun s ↦ ζ s r) t) (hη_t : DifferentiableAt ℝ (fun s ↦ η s r) t)
    (hζ_x : DifferentiableAt ℝ (ζ t) r) (hη_x : DifferentiableAt ℝ (η t) r)
    (hv_x : DifferentiableAt ℝ (v t) r)
    (hM_t : DifferentiableAt ℝ (fun s ↦ P.sigma ^ 2 * D s r * ρ s r * materialDeriv v ζ s r) t)
    (hM_x : DifferentiableAt ℝ (fun y ↦ P.sigma ^ 2 * D t y * ρ t y * materialDeriv v ζ t y) r) :
    let M : ℝ → PlanarVec → ℝ := fun s y ↦ P.sigma ^ 2 * D s y * ρ s y * materialDeriv v ζ s y
    HasDerivAt (fun ε ↦ comLagrangianDensity P v (fun s y ↦ ζ s y + ε * η s y) D ρ p t r)
      ((partialTime (fun s y ↦ M s y * η s y) t r +
          pointwiseDiv (fun y ↦ (M t y * η t y) • v t y) r) -
        η t r * (partialTime M t r + pointwiseDiv (fun y ↦ M t y • v t y) r +
          D t r * (ζ t r * P.rhoRef / P.froude ^ 2))) 0 := by
  intro M
  have hmat : ∀ ε : ℝ, materialDeriv v (fun s y ↦ ζ s y + ε * η s y) t r =
      materialDeriv v ζ t r + ε * materialDeriv v η t r := fun ε ↦ by
    have hpt : partialTime (fun s y ↦ ζ s y + ε * η s y) t r =
        partialTime ζ t r + ε * partialTime η t r := by
      simp only [partialTime_apply, deriv_fun_add hζ_t (hη_t.const_mul ε), deriv_const_mul_field']
    have hgr : gradient (fun y ↦ ζ t y + ε * η t y) r =
        gradient (ζ t) r + ε • gradient (η t) r := by
      rw [show (fun y ↦ ζ t y + ε * η t y) = ζ t + ε • η t from rfl,
        TauCeti.gradient_add hζ_x (hη_x.const_smul ε), TauCeti.gradient_const_smul]; simp
    simp only [materialDeriv_apply, hpt, hgr, inner_add_right, inner_smul_right]; ring
  have hL : ∀ ε : ℝ, comLagrangianDensity P v (fun s y ↦ ζ s y + ε * η s y) D ρ p t r =
      ((1 / 2 : ℝ) * (‖v t r‖ ^ 2 + P.sigma ^ 2 * (materialDeriv v ζ t r +
          ε * materialDeriv v η t r) ^ 2)) * (D t r * ρ t r) -
        D t r * P.rhoRef * (ζ t r + ε * η t r) ^ 2 / (2 * P.froude ^ 2) -
        p t r * (D t r - 1) := fun ε ↦ by
    rw [comLagrangianDensity_apply, hmat ε]; field_simp [hρ]
  have hkin : HasDerivAt (fun ε : ℝ ↦ ((1 / 2 : ℝ) * (‖v t r‖ ^ 2 + P.sigma ^ 2 *
      (materialDeriv v ζ t r + ε * materialDeriv v η t r) ^ 2)) * (D t r * ρ t r))
      (M t r * materialDeriv v η t r) 0 := by
    have hlin : HasDerivAt (fun ε ↦ materialDeriv v ζ t r + ε * materialDeriv v η t r)
        (materialDeriv v η t r) 0 := by
      simpa using ((hasDerivAt_id 0).mul_const (materialDeriv v η t r)).const_add
        (materialDeriv v ζ t r)
    convert ((((hlin.pow 2).const_mul (P.sigma ^ 2)).const_add (‖v t r‖ ^ 2)).const_mul
      (1 / 2 : ℝ)).mul_const (D t r * ρ t r) using 1
    simp only [M, zero_mul, add_zero]; ring
  have hpot : HasDerivAt (fun ε : ℝ ↦ D t r * P.rhoRef * (ζ t r + ε * η t r) ^ 2 /
      (2 * P.froude ^ 2)) (η t r * (D t r * (ζ t r * P.rhoRef / P.froude ^ 2))) 0 := by
    have hlin : HasDerivAt (fun ε ↦ ζ t r + ε * η t r) (η t r) 0 := by
      simpa using ((hasDerivAt_id 0).mul_const (η t r)).const_add (ζ t r)
    convert (((hlin.pow 2).const_mul (D t r * P.rhoRef)).div_const (2 * P.froude ^ 2)) using 1
    simp only [zero_mul, add_zero]; ring
  refine ((hkin.sub hpot).sub_const (p t r * (D t r - 1))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hL) |>.congr_deriv ?_
  rw [div_flux_plus_partialTime hM_t hη_t hM_x hη_x hv_x]; ring

/-- First-variation integrand of `comLagrangianDensity` (`\eqref{HP-WCI}`) under
$\hat{\mathbf{v}} \mapsto \hat{\mathbf{v}} + \varepsilon \eta$, matching the $\delta
\hat{\mathbf{v}}$ equation in `\eqref{var-derivs}`. -/
theorem comLagrangianDensity_delta_v_integrand {P : ComParams}
    {v η : ℝ → PlanarVec → PlanarVec} {ζ D ρ p : ℝ → PlanarVec → ℝ}
    {t : ℝ} {r : PlanarVec} :
    HasDerivAt (fun ε : ℝ ↦ comLagrangianDensity P (fun s y ↦ v s y + ε • η s y) ζ D ρ p t r)
      ((D t r * ρ t r) *
        (⟪v t r, η t r⟫_ℝ +
          P.sigma ^ 2 * materialDeriv v ζ t r * ⟪gradient (ζ t) r, η t r⟫_ℝ)) 0 := by
  have hv_lin : HasDerivAt (fun ε : ℝ ↦ v t r + ε • η t r) (η t r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (η t r)).const_add (v t r)
  have hnorm : HasDerivAt (fun ε : ℝ ↦ ‖v t r + ε • η t r‖ ^ 2) (2 * ⟪v t r, η t r⟫_ℝ) 0 :=
    ((hv_lin.inner ℝ hv_lin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ (real_inner_self_eq_norm_sq _).symm)).congr_deriv
      (by simp only [zero_smul, add_zero, real_inner_comm (η t r) (v t r)]; ring)
  have hmat_eq : ∀ ε : ℝ, materialDeriv (fun s y ↦ v s y + ε • η s y) ζ t r =
      materialDeriv v ζ t r + ε * ⟪gradient (ζ t) r, η t r⟫_ℝ := fun ε ↦ by
    simp only [materialDeriv_apply, inner_add_left, real_inner_smul_left,
      real_inner_comm (η t r) (gradient (ζ t) r)]
    ring
  have hmat_d : HasDerivAt (fun ε : ℝ ↦ materialDeriv v ζ t r +
      ε * ⟪gradient (ζ t) r, η t r⟫_ℝ) ⟪gradient (ζ t) r, η t r⟫_ℝ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪gradient (ζ t) r, η t r⟫_ℝ).const_add
      (materialDeriv v ζ t r)
  have hpot := (((hnorm.fun_add ((hmat_d.fun_pow 2).const_mul (P.sigma ^ 2))).const_mul
    (1 / 2 : ℝ)).sub_const ((P.rhoRef / ρ t r) * (ζ t r ^ 2 / (2 * P.froude ^ 2)))).mul_const
    (D t r * ρ t r) |>.sub_const (p t r * (D t r - 1))
  refine (hpot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
  · rw [comLagrangianDensity_apply, hmat_eq ε]
  · simp only [zero_mul, add_zero]; norm_num; ring

/-- First-variation integrand of `comLagrangianDensity` (`\eqref{HP-WCI}`) under
$D \mapsto D + \varepsilon\,\delta D$, matching the $\delta D$ equation in `\eqref{var-derivs}`.
-/
theorem comLagrangianDensity_delta_D_integrand {P : ComParams}
    {v : ℝ → PlanarVec → PlanarVec} {ζ D δD ρ p : ℝ → PlanarVec → ℝ}
    {t : ℝ} {r : PlanarVec} (hρ : ρ t r ≠ 0) :
    HasDerivAt (fun ε ↦ comLagrangianDensity P v ζ (fun s y ↦ D s y + ε * δD s y) ρ p t r)
      (δD t r * (ρ t r * specificKineticEnergy P v (materialDeriv v ζ) t r -
        modifiedPressure P p ζ t r)) 0 := by
  have hD_lin : HasDerivAt (fun ε : ℝ ↦ D t r + ε * δD t r) (δD t r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δD t r)).const_add (D t r)
  have h1 := ((hD_lin.mul_const (ρ t r)).const_mul
    (specificKineticEnergy P v (materialDeriv v ζ) t r -
      (P.rhoRef / ρ t r) * (ζ t r ^ 2 / (2 * P.froude ^ 2)))).sub
    ((hD_lin.sub_const 1).const_mul (p t r))
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
  · simp [comLagrangianDensity_apply, specificKineticEnergy_apply]
  · simp only [specificKineticEnergy_apply, modifiedPressure_apply]
    field_simp [hρ]; ring

/-- First-variation integrand of `comLagrangianDensity` (`\eqref{HP-WCI}`) under
$\rho \mapsto \rho + \varepsilon\,\delta \rho$, matching the $\delta \rho$ equation in
`\eqref{var-derivs}`. -/
theorem comLagrangianDensity_delta_rho_integrand {P : ComParams}
    {v : ℝ → PlanarVec → PlanarVec} {ζ D ρ δρ p : ℝ → PlanarVec → ℝ}
    {t : ℝ} {r : PlanarVec} (hρ : ρ t r ≠ 0) :
    HasDerivAt (fun ε ↦ comLagrangianDensity P v ζ D (fun s y ↦ ρ s y + ε * δρ s y) p t r)
      (δρ t r * (D t r * specificKineticEnergy P v (materialDeriv v ζ) t r)) 0 := by
  have hρ_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ρ t r + ε * δρ t r ≠ 0 :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually_ne
      (by simpa using hρ)
  have hρ_lin : HasDerivAt (fun ε : ℝ ↦ ρ t r + ε * δρ t r) (δρ t r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δρ t r)).const_add (ρ t r)
  have h1 := (((hρ_lin.const_mul (D t r)).const_mul
    (specificKineticEnergy P v (materialDeriv v ζ) t r)).sub_const
    (D t r * P.rhoRef * (ζ t r ^ 2 / (2 * P.froude ^ 2)))).sub_const (p t r * (D t r - 1))
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [hρ_ev] with ε hε
  simp only [comLagrangianDensity_apply, specificKineticEnergy_apply]
  field_simp [hε]

/-- First-variation integrand of `comLagrangianDensity` (`\eqref{HP-WCI}`) under
$p \mapsto p + \varepsilon\,\delta p$, matching the $\delta p$ equation in `\eqref{var-derivs}`.
-/
theorem comLagrangianDensity_delta_p_integrand {P : ComParams}
    {v : ℝ → PlanarVec → PlanarVec} {ζ D ρ p δp : ℝ → PlanarVec → ℝ}
    {t : ℝ} {r : PlanarVec} :
    HasDerivAt (fun ε ↦ comLagrangianDensity P v ζ D ρ (fun s y ↦ p s y + ε * δp s y) t r)
      (-(δp t r * (D t r - 1))) 0 := by
  have hp_lin : HasDerivAt (fun ε : ℝ ↦ p t r + ε * δp t r) (δp t r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δp t r)).const_add (p t r)
  have h1 := (hp_lin.mul_const (D t r - 1)).const_sub
    (((1 / 2 : ℝ) * (‖v t r‖ ^ 2 + P.sigma ^ 2 * materialDeriv v ζ t r ^ 2) -
      (P.rhoRef / ρ t r) * (ζ t r ^ 2 / (2 * P.froude ^ 2))) * (D t r * ρ t r))
  exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by
    rw [comLagrangianDensity_apply])).congr_deriv (by ring)

/-- Integration-by-parts identity for the diamond pairing (`\eqref{EPeqn}`) on $[0, 1]^2$ for
fields $1$-periodic in $x$ with $X(x, 0) = X(x, 1) = 0$. -/
theorem diamond_pairing_boxIntegral {dldD dldρ D ρ : PlanarVec → ℝ} {X : PlanarVec → PlanarVec}
    (hdldD : ContDiff ℝ 1 dldD) (hdldρ : Continuous dldρ)
    (hD : ContDiff ℝ 1 D) (hρ : ContDiff ℝ 1 ρ) (hX : ContDiff ℝ 1 X)
    (hper_dldD : ∀ y, dldD (WithLp.toLp 2 ![1, y]) = dldD (WithLp.toLp 2 ![0, y]))
    (hper_D : ∀ y, D (WithLp.toLp 2 ![1, y]) = D (WithLp.toLp 2 ![0, y]))
    (hper_X : ∀ y, X (WithLp.toLp 2 ![1, y]) = X (WithLp.toLp 2 ![0, y]))
    (hbot_X : ∀ x, X (WithLp.toLp 2 ![x, 0]) = 0)
    (htop_X : ∀ x, X (WithLp.toLp 2 ![x, 1]) = 0) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      (-dldD (WithLp.toLp 2 ![x, y]) *
          pointwiseDiv (fun r ↦ D r • X r) (WithLp.toLp 2 ![x, y]) -
        dldρ (WithLp.toLp 2 ![x, y]) *
          ⟪X (WithLp.toLp 2 ![x, y]), gradient ρ (WithLp.toLp 2 ![x, y])⟫_ℝ)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        ⟪D (WithLp.toLp 2 ![x, y]) • gradient dldD (WithLp.toLp 2 ![x, y]) -
          dldρ (WithLp.toLp 2 ![x, y]) • gradient ρ (WithLp.toLp 2 ![x, y]),
          X (WithLp.toLp 2 ![x, y])⟫_ℝ := by
  let ptCLM : ℝ × ℝ →L[ℝ] PlanarVec :=
    { toFun := fun q ↦ WithLp.toLp 2 ![q.1, q.2]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp
      cont := by fun_prop }
  let p0 : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let F : PlanarVec → PlanarVec := fun r ↦ (-dldD r * D r) • X r
  let f : ℝ × ℝ → ℝ := fun q ↦ F (ptCLM q) 0
  let g : ℝ × ℝ → ℝ := fun q ↦ F (ptCLM q) 1
  have hF_cd : ContDiff ℝ 1 F := (hdldD.neg.mul hD).smul hX
  have hf_cd : ContDiff ℝ 1 f := p0.contDiff.comp (hF_cd.comp ptCLM.contDiff)
  have hg_cd : ContDiff ℝ 1 g := p1.contDiff.comp (hF_cd.comp ptCLM.contDiff)
  have hpt10 : ptCLM (1, 0) = planarBasis 0 := by
    ext i; fin_cases i <;> simp [ptCLM, planarBasis_def]
  have hpt01 : ptCLM (0, 1) = planarBasis 1 := by
    ext i; fin_cases i <;> simp [ptCLM, planarBasis_def]
  have hdivF : ∀ q : ℝ × ℝ, fderiv ℝ f q (1, 0) + fderiv ℝ g q (0, 1) =
      pointwiseDiv F (ptCLM q) := fun q ↦ by
    have hdf := (p0.hasFDerivAt.comp (ptCLM q)
      (hF_cd.differentiable one_ne_zero (ptCLM q)).hasFDerivAt).comp q ptCLM.hasFDerivAt
    have hdg := (p1.hasFDerivAt.comp (ptCLM q)
      (hF_cd.differentiable one_ne_zero (ptCLM q)).hasFDerivAt).comp q ptCLM.hasFDerivAt
    rw [show f = (p0 ∘ F) ∘ ptCLM from rfl, show g = (p1 ∘ F) ∘ ptCLM from rfl,
      hdf.fderiv, hdg.fderiv, pointwiseDiv_euclideanFinTwo_eq]
    simp only [ContinuousLinearMap.comp_apply, hpt10, hpt01, p0, p1, EuclideanSpace.proj,
      PiLp.proj_apply, planarBasis_def]
  have hi : IntegrableOn (fun q ↦ fderiv ℝ f q (1, 0) + fderiv ℝ g q (0, 1))
      (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1) :=
    (((hf_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hg_cd.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have hdiv_thm := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g) 0 0 1 1
    hf_cd.continuous.continuousOn hg_cd.continuous.continuousOn
    (fun q _ ↦ (hf_cd.differentiable one_ne_zero q).hasFDerivAt)
    (fun q _ ↦ (hg_cd.differentiable one_ne_zero q).hasFDerivAt) hi
  have hbdry_0 : (∫ y in (0 : ℝ)..1, f (1, y)) - ∫ y in (0 : ℝ)..1, f (0, y) = 0 := by
    have heq : ∀ y : ℝ, f (1, y) = f (0, y) := fun y ↦ by
      simp [f, F, ptCLM, hper_dldD y, hper_D y, hper_X y]
    simp_rw [heq, sub_self]
  have hbdry_1 : (∫ x in (0 : ℝ)..1, g (x, 1)) - ∫ x in (0 : ℝ)..1, g (x, 0) = 0 := by
    have h1 : ∀ x : ℝ, g (x, 1) = 0 := fun x ↦ by simp [g, F, ptCLM, htop_X x]
    have h0 : ∀ x : ℝ, g (x, 0) = 0 := fun x ↦ by simp [g, F, ptCLM, hbot_X x]
    simp_rw [h1, h0, intervalIntegral.integral_zero, sub_self]
  have hdiv_zero : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, pointwiseDiv F (ptCLM (x, y))) = 0 := by
    simp_rw [← hdivF, hdiv_thm, hbdry_1, zero_add, hbdry_0]
  have hpt_id : ∀ r : PlanarVec,
      (-dldD r * pointwiseDiv (fun y ↦ D y • X y) r - dldρ r * ⟪X r, gradient ρ r⟫_ℝ) -
        ⟪D r • gradient dldD r - dldρ r • gradient ρ r, X r⟫_ℝ = pointwiseDiv F r := fun r ↦ by
    have hF_eq : F = fun y ↦ (-dldD y) • (D y • X y) := funext fun y ↦ by simp [F, smul_smul]
    have hDX : DifferentiableAt ℝ (fun y ↦ D y • X y) r :=
      (hD.differentiable one_ne_zero r).fun_smul (hX.differentiable one_ne_zero r)
    rw [hF_eq, pointwiseDiv_smul (f := fun y ↦ -dldD y)
      ((hdldD.differentiable one_ne_zero r).neg) hDX]
    have hgn : gradient (fun y ↦ -dldD y) r = -gradient dldD r := TauCeti.gradient_neg
    rw [hgn]
    simp only [inner_neg_right, inner_sub_left, real_inner_smul_left]
    rw [real_inner_comm (gradient ρ r) (X r), real_inner_comm (X r) (gradient dldD r)]
    ring
  have hgrad_cont : ∀ {ψ : PlanarVec → ℝ}, ContDiff ℝ 1 ψ → Continuous (gradient ψ) := fun hψ ↦
    (InnerProductSpace.toDual ℝ PlanarVec).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
  have hdivDX_cont : Continuous (fun r ↦ pointwiseDiv (fun y ↦ D y • X y) r) := by
    have heq : (fun r ↦ pointwiseDiv (fun y ↦ D y • X y) r) = fun r ↦
        p0 (fderiv ℝ (fun y ↦ D y • X y) r (EuclideanSpace.single 0 1)) +
          p1 (fderiv ℝ (fun y ↦ D y • X y) r (EuclideanSpace.single 1 1)) :=
      funext fun r ↦ pointwiseDiv_euclideanFinTwo_eq _ r
    rw [heq]; have hDf := (hD.smul hX).continuous_fderiv one_ne_zero
    exact (p0.continuous.comp (hDf.clm_apply continuous_const)).add
      (p1.continuous.comp (hDf.clm_apply continuous_const))
  let LHS : ℝ → ℝ → ℝ := fun x y ↦ -dldD (ptCLM (x, y)) *
    pointwiseDiv (fun r ↦ D r • X r) (ptCLM (x, y)) -
    dldρ (ptCLM (x, y)) * ⟪X (ptCLM (x, y)), gradient ρ (ptCLM (x, y))⟫_ℝ
  let RHS : ℝ → ℝ → ℝ := fun x y ↦ ⟪D (ptCLM (x, y)) • gradient dldD (ptCLM (x, y)) -
    dldρ (ptCLM (x, y)) • gradient ρ (ptCLM (x, y)), X (ptCLM (x, y))⟫_ℝ
  have hL_cont : Continuous (Function.uncurry LHS) :=
    ((hdldD.continuous.comp ptCLM.continuous).neg.mul (hdivDX_cont.comp ptCLM.continuous)).sub
      ((hdldρ.comp ptCLM.continuous).mul ((hX.continuous.comp ptCLM.continuous).inner
        ((hgrad_cont hρ).comp ptCLM.continuous)))
  have hR_cont : Continuous (Function.uncurry RHS) :=
    (((hD.continuous.comp ptCLM.continuous).smul ((hgrad_cont hdldD).comp ptCLM.continuous)).sub
      ((hdldρ.comp ptCLM.continuous).smul ((hgrad_cont hρ).comp ptCLM.continuous))).inner
      (hX.continuous.comp ptCLM.continuous)
  have hLx := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hL_cont 0 1
  have hRx := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hR_cont 0 1
  refine sub_eq_zero.mp ?_
  change (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, LHS x y) -
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, RHS x y) = 0
  rw [← intervalIntegral.integral_sub (hLx.intervalIntegrable 0 1) (hRx.intervalIntegrable 0 1)]
  have hsub_x : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, LHS x y) - (∫ y in (0 : ℝ)..1, RHS x y) =
      ∫ y in (0 : ℝ)..1, pointwiseDiv F (ptCLM (x, y)) := fun x ↦ by
    have hLx_int : IntervalIntegrable (LHS x) volume 0 1 :=
      (hL_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable 0 1
    have hRx_int : IntervalIntegrable (RHS x) volume 0 1 :=
      (hR_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hLx_int hRx_int]
    exact intervalIntegral.integral_congr fun y _ ↦ hpt_id (ptCLM (x, y))
  rw [intervalIntegral.integral_congr fun x _ ↦ hsub_x x, hdiv_zero]

/-! ### Section 2: §2.2 Moving-Loop Formula, Euler–Poincaré, and Theorem 1 -/

/-- Differentiating the circulation of a time-dependent flat `1`-form $\omega_t$ along a moving
curve $s \mapsto \phi_t(\gamma(s))$ transported by $\hat{\mathbf{v}}_t$ (`\eqref{EPeqn-Kel}`). -/
theorem hasDerivAt_loopCirculation_flow
    {ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ}
    {φ v : ℝ → PlanarVec → PlanarVec} {γ : ℝ → PlanarVec}
    {t₀ a b : ℝ} {U : Set (ℝ × PlanarVec)} (hU : IsOpen U)
    (hflow_cont : ContDiff ℝ 2 (Function.uncurry φ))
    (hω_cont : ContDiffOn ℝ 1 (Function.uncurry ω) U)
    (hγ_cont : ContDiff ℝ 2 γ) (hsub : ∀ s ∈ uIcc a b, (t₀, φ t₀ (γ s)) ∈ U)
    (hflow : IsLagrangianFlow φ v {t₀}) :
    HasDerivAt
      (fun t ↦ loopCirculation (ω t) (fun s ↦ φ t (γ s)) a b)
      (loopCirculation (eulerianFormDeriv v ω t₀) (fun s ↦ φ t₀ (γ s)) a b) t₀ := by
  let pullbackEval : ℝ × ℝ → ℝ := fun p ↦
    (oneFormToCLM (ω p.1 (φ p.1 (γ p.2)))) ((fderiv ℝ (φ p.1) (γ p.2)) (deriv γ p.2))
  have hderiv_φ : ∀ t s, deriv (fun u ↦ φ t (γ u)) s = fderiv ℝ (φ t) (γ s) (deriv γ s) :=
    fun t s ↦ (((hflow_cont.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable
      (by norm_num) (γ s)).hasFDerivAt.comp_hasDerivAt s
        ((hγ_cont.differentiable (by norm_num) s).hasDerivAt)).deriv
  have hcirc : ∀ t, loopCirculation (ω t) (fun s ↦ φ t (γ s)) a b =
      ∫ s in a..b, pullbackEval (t, s) := fun t ↦ by
    rw [loopCirculation_eq_integral]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [hderiv_φ]; dsimp only [pullbackEval]; rw [oneFormToCLM_apply]
  let V : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (p.1, φ p.1 (γ p.2))) ⁻¹' U
  have hV_open : IsOpen V := hU.preimage (continuous_fst.prodMk (hflow_cont.continuous.comp
    (continuous_fst.prodMk (hγ_cont.continuous.comp continuous_snd))))
  have hV_sub : {t₀} ×ˢ uIcc a b ⊆ V := fun ⟨t, s⟩ ⟨ht, hs⟩ ↦ by
    rw [mem_singleton_iff] at ht; subst ht; exact hsub s hs
  have hEval_cd : ContDiffOn ℝ 1 pullbackEval V := by
    have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1, φ p.1 (γ p.2))) :=
      contDiff_fst.prodMk ((hflow_cont.of_le (by norm_num)).comp
        (contDiff_fst.prodMk ((hγ_cont.of_le (by norm_num)).comp contDiff_snd)))
    have hslice : (fun p : ℝ × ℝ ↦ fderiv ℝ (φ p.1) (γ p.2)) = fun p : ℝ × ℝ ↦
        (fderiv ℝ (Function.uncurry φ) (p.1, γ p.2)).comp
          (ContinuousLinearMap.inr ℝ ℝ PlanarVec) := by
      ext p w i
      have hd_pair := (hflow_cont.differentiable (by norm_num) (p.1, γ p.2)).hasFDerivAt
      have hinr : HasFDerivAt (fun x : PlanarVec ↦ (p.1, x))
          (ContinuousLinearMap.inr ℝ ℝ PlanarVec) (γ p.2) :=
        (hasFDerivAt_const p.1 (γ p.2)).prodMk (hasFDerivAt_id (γ p.2))
      change (fderiv ℝ (Function.uncurry φ ∘ fun x ↦ (p.1, x)) (γ p.2) w) i =
        (fderiv ℝ (Function.uncurry φ) (p.1, γ p.2) (0, w)) i
      rw [(hd_pair.comp (γ p.2) hinr).fderiv]; rfl
    have hDφ_comp : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (φ p.1) (γ p.2)) := by
      rw [hslice]
      exact ((ContinuousLinearMap.compL ℝ PlanarVec (ℝ × PlanarVec) PlanarVec).flip
        (ContinuousLinearMap.inr ℝ ℝ PlanarVec)).contDiff.comp
        ((hflow_cont.fderiv_right (m := 1) (by norm_num)).comp
          (contDiff_fst.prodMk ((hγ_cont.of_le (m := 1) (by norm_num)).comp contDiff_snd)))
    have hγ'_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv γ p.2) := by
      have hde : deriv γ = fun s ↦ fderiv ℝ γ s 1 := by ext s; rw [fderiv_eq_smul_deriv]; simp
      rw [hde]
      exact ((ContinuousLinearMap.apply ℝ PlanarVec (1 : ℝ)).contDiff.comp
        (hγ_cont.fderiv_right (m := 1) (by norm_num))).comp contDiff_snd
    exact (oneFormToCLM.contDiff.contDiffOn.comp (hω_cont.comp hm.contDiffOn fun _ hp ↦ hp)
      (mapsTo_univ _ _)).clm_apply (hDφ_comp.contDiffOn.clm_apply hγ'_cd.contDiffOn)
  have hparam := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hV_open hEval_cd hV_sub).2
  have hderiv_eq : ∀ s ∈ uIcc a b, fderiv ℝ pullbackEval (t₀, s) (1, 0) =
      eulerianFormDeriv v ω t₀ (φ t₀ (γ s)) (fun _ ↦ deriv (fun u ↦ φ t₀ (γ u)) s) := by
    intro s hs
    have hω_ev := (hω_cont.differentiableOn one_ne_zero (t₀, φ t₀ (γ s))
      (hsub s hs)).differentiableAt (hU.mem_nhds (hsub s hs))
    rcases (isLagrangianFlow_iff.mp hflow) t₀ (mem_singleton t₀) (γ s) with ⟨hφ_s, hDφ_s⟩
    have heval := (ContinuousAlternatingMap.apply ℝ PlanarVec ℝ
      (fun _ ↦ deriv γ s)).hasFDerivAt.comp_hasDerivAt t₀
      (hasDerivAt_compContinuousLinearMap_fderiv hω_ev hφ_s hDφ_s)
    have hEval_diff := (hEval_cd.differentiableOn one_ne_zero (t₀, s)
      (hV_sub ⟨rfl, hs⟩)).differentiableAt (hV_open.mem_nhds (hV_sub ⟨rfl, hs⟩))
    have h10 : HasDerivAt (fun t ↦ ((ω t (φ t (γ s))).compContinuousLinearMap
        (fderiv ℝ (φ t) (γ s))) (fun _ ↦ deriv γ s))
        (fderiv ℝ pullbackEval (t₀, s) (1, 0)) t₀ := by
      have hg := hEval_diff.hasFDerivAt.comp_hasDerivAt t₀
        ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ s))
      convert hg using 1; ext t; simp only [pullbackEval, oneFormToCLM_apply]; rfl
    rw [h10.unique heval, hderiv_φ t₀ s]
    simp only [ContinuousAlternatingMap.apply_apply, eulerianFormDeriv_def, partialTimeForm_def]
    rfl
  have hRHS : (∫ s in a..b, fderiv ℝ pullbackEval (t₀, s) (1, 0)) =
      loopCirculation (eulerianFormDeriv v ω t₀) (fun s ↦ φ t₀ (γ s)) a b := by
    rw [loopCirculation_eq_integral]; exact intervalIntegral.integral_congr hderiv_eq
  simp_rw [← hcirc] at hparam; rwa [hRHS] at hparam

private lemma eulerPoincare_reduced_oneForm_aux {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {ζ wHat ρ p : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hρ_ne : ρ t r ≠ 0) (hρ_diff : DifferentiableAt ℝ (ρ t) r)
    (hv_cd : ContDiffAt ℝ 2 (v t) r) (hζ_cd : ContDiffAt ℝ 2 (ζ t) r)
    (hw_cd : ContDiffAt ℝ 2 (wHat t) r) (hp_diff : DifferentiableAt ℝ (p t) r)
    (hEP : eulerianFormDeriv v (fun s y ↦
        sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r =
      (1 / ρ t r) • spatialDiff (fun y ↦ ρ t y * specificKineticEnergy P v wHat t y -
        modifiedPressure P p ζ t y) r -
      (specificKineticEnergy P v wHat t r / ρ t r) • spatialDiff (ρ t) r) :
    eulerianFormDeriv v (fun s y ↦
        sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r =
      -(1 / ρ t r) • spatialDiff (modifiedPressure P p ζ t) r +
        spatialDiff (specificKineticEnergy P v wHat t) r := by
  have hkin_diff : DifferentiableAt ℝ (specificKineticEnergy P v wHat t) r := by
    have heq : specificKineticEnergy P v wHat t =
        fun y ↦ (1 / 2 : ℝ) * ⟪v t y, v t y⟫_ℝ + (1 / 2 * P.sigma ^ 2) * wHat t y ^ 2 :=
      funext fun y ↦ by simp only [specificKineticEnergy_apply, real_inner_self_eq_norm_sq]; ring
    rw [heq]
    exact ((hv_cd.differentiableAt (by norm_num)).inner ℝ
      (hv_cd.differentiableAt (by norm_num))).const_mul (1 / 2 : ℝ) |>.add
      (((hw_cd.differentiableAt (by norm_num)).pow 2).const_mul _)
  have hmp_diff : DifferentiableAt ℝ (modifiedPressure P p ζ t) r := by
    have heq : modifiedPressure P p ζ t =
        fun y ↦ p t y + (P.rhoRef / (2 * P.froude ^ 2)) * ζ t y ^ 2 :=
      funext fun y ↦ by simp only [modifiedPressure_apply]; ring
    rw [heq]; exact hp_diff.add (((hζ_cd.differentiableAt (by norm_num)).pow 2).const_mul _)
  rw [hEP, spatialDiff_sub (hρ_diff.fun_mul hkin_diff) hmp_diff,
    spatialDiff_mul hρ_diff hkin_diff, smul_sub, smul_add, smul_smul, smul_smul,
    one_div_mul_cancel hρ_ne, one_smul]
  ext ξ
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  field_simp [hρ_ne]; ring

/-- Euler–Poincaré `1`-form reduction (`\eqref{EPeqn-simp1}`) from `SatisfiesComVariations`:
$(\partial_t + \mathcal{L}_{\hat{\mathbf{v}}})(\hat{\mathbf{v}}\cdot d\mathbf{r} +
\sigma^2 \widehat{w}\,d\zeta) = -\rho^{-1}\,d\widetilde{p} + d\widetilde{\varpi}$. -/
theorem eulerPoincare_reduced_oneForm {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ}
    (hvar : SatisfiesComVariations P v ζ wHat D ρ p I) {t : ℝ} (ht : t ∈ I) (r : PlanarVec) :
    eulerianFormDeriv v (fun s y ↦
        sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r =
      -(1 / ρ t r) • spatialDiff (modifiedPressure P p ζ t) r +
        spatialDiff (specificKineticEnergy P v wHat t) r := by
  have ha := satisfiesAdvectionLaws_iff.mp (satisfiesComVariations_iff.mp hvar).1 t ht r
  have hs := (satisfiesComVariations_iff.mp hvar).2 t ht r
  exact eulerPoincare_reduced_oneForm_aux hs.1 ha.2.2.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2

/-- Euler–Poincaré `1`-form reduction (`\eqref{EPeqn-simp1}`) from `SatisfiesComEulerLagrange`. -/
theorem eulerPoincare_reduced_oneForm_of_eulerLagrange {P : ComParams}
    {v : ℝ → PlanarVec → PlanarVec} {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ}
    (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I) {t : ℝ} (ht : t ∈ I) (r : PlanarVec) :
    eulerianFormDeriv v (fun s y ↦
        sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r =
      -(1 / ρ t r) • spatialDiff (modifiedPressure P p ζ t) r +
        spatialDiff (specificKineticEnergy P v wHat t) r := by
  have ha := satisfiesAdvectionLaws_iff.mp (satisfiesComEulerLagrange_iff.mp hEL).1 t ht r
  have hs := (satisfiesComEulerLagrange_iff.mp hEL).2 t ht r
  exact eulerPoincare_reduced_oneForm_aux hs.1 ha.2.2.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2

private lemma kelvinNoether_full_aux {P : ComParams} {v φ : ℝ → PlanarVec → PlanarVec}
    {ζ wHat ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ a b : ℝ} {γ : ℝ → PlanarVec}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hρ_ne : ∀ r, ρ t₀ r ≠ 0) (hρ_diff : ∀ r, DifferentiableAt ℝ (ρ t₀) r)
    (hv_cd : ∀ r, ContDiffAt ℝ 2 (v t₀) r) (hζ_cd : ∀ r, ContDiffAt ℝ 2 (ζ t₀) r)
    (hw_cd : ∀ r, ContDiffAt ℝ 2 (wHat t₀) r)
    (hv_reg : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 1 (Function.uncurry wHat) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hp_reg : ContDiff ℝ 1 (p t₀)) (hφ_reg : ContDiff ℝ 2 (Function.uncurry φ))
    (hflow : IsLagrangianFlow φ v I) (hγ : ContDiff ℝ 2 γ) (hclosed : γ a = γ b)
    (hred : ∀ r, eulerianFormDeriv v (fun s y ↦
        sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t₀ r =
      -(1 / ρ t₀ r) • spatialDiff (modifiedPressure P p ζ t₀) r +
        spatialDiff (specificKineticEnergy P v wHat t₀) r) :
    HasDerivAt
      (fun t ↦ loopCirculation (fun y ↦
        sharpOneForm (v t) y + (P.sigma ^ 2 * wHat t y) • spatialDiff (ζ t) y)
        (fun s ↦ φ t (γ s)) a b)
      (-loopCirculation (fun y ↦ (1 / ρ t₀ y) • spatialDiff (modifiedPressure P p ζ t₀) y)
        (fun s ↦ φ t₀ (γ s)) a b) t₀ := by
  let ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ :=
    fun s y ↦ sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y
  have hω_cd : ContDiffOn ℝ 1 (Function.uncurry ω) (I ×ˢ univ) :=
    (contDiffOn_sharpOneForm hv_reg).add
      ((contDiffOn_const.mul hw_reg).smul (contDiffOn_spatialDiff hI hζ_reg))
  have hderiv := hasDerivAt_loopCirculation_flow (a := a) (b := b) (U := I ×ˢ univ)
    (hI.prod isOpen_univ) hφ_reg hω_cd hγ (fun s _ ↦ ⟨ht₀, mem_univ _⟩)
    (isLagrangianFlow_singleton hflow ht₀)
  have hloop_cd : ContDiff ℝ 1 (fun s ↦ φ t₀ (γ s)) :=
    (hφ_reg.of_le (by norm_num)).comp (contDiff_const.prodMk (hγ.of_le (by norm_num)))
  have hmp_cd : ContDiff ℝ 1 (modifiedPressure P p ζ t₀) := by
    have hζ_t0 : ContDiff ℝ 1 (ζ t₀) := (contDiff_iff_contDiffAt.mpr hζ_cd).of_le (by norm_num)
    have heq : modifiedPressure P p ζ t₀ =
        fun y ↦ p t₀ y + (P.rhoRef / (2 * P.froude ^ 2)) * ζ t₀ y ^ 2 :=
      funext fun y ↦ by simp only [modifiedPressure_apply]; ring
    rw [heq]; exact hp_reg.add (contDiff_const.mul (hζ_t0.pow 2))
  have hkin_cd : ContDiff ℝ 1 (specificKineticEnergy P v wHat t₀) := by
    have hv_t0 : ContDiff ℝ 1 (v t₀) := (contDiff_iff_contDiffAt.mpr hv_cd).of_le (by norm_num)
    have hw_t0 : ContDiff ℝ 1 (wHat t₀) := (contDiff_iff_contDiffAt.mpr hw_cd).of_le (by norm_num)
    have heq : specificKineticEnergy P v wHat t₀ =
        fun y ↦ (1 / 2 : ℝ) * ⟪v t₀ y, v t₀ y⟫_ℝ + (1 / 2 * P.sigma ^ 2) * wHat t₀ y ^ 2 :=
      funext fun y ↦ by simp only [specificKineticEnergy_apply, real_inner_self_eq_norm_sq]; ring
    rw [heq]; exact ((hv_t0.inner ℝ hv_t0).const_smul (1 / 2 : ℝ)).add
      (contDiff_const.mul (hw_t0.pow 2))
  have hα_cont : Continuous (fun y ↦
      -((1 / ρ t₀ y) • spatialDiff (modifiedPressure P p ζ t₀) y)) :=
    ((continuous_const.div (continuous_iff_continuousAt.mpr fun r ↦ (hρ_diff r).continuousAt)
      hρ_ne).smul (continuous_spatialDiff hmp_cd)).neg
  have hred' : eulerianFormDeriv v ω t₀ = fun y ↦
      -((1 / ρ t₀ y) • spatialDiff (modifiedPressure P p ζ t₀) y) +
        spatialDiff (specificKineticEnergy P v wHat t₀) y :=
    funext fun y ↦ by rw [hred y, neg_smul]
  have hneg : loopCirculation
      (fun y ↦ -((1 / ρ t₀ y) • spatialDiff (modifiedPressure P p ζ t₀) y))
      (fun s ↦ φ t₀ (γ s)) a b =
      -loopCirculation (fun y ↦ (1 / ρ t₀ y) • spatialDiff (modifiedPressure P p ζ t₀) y)
        (fun s ↦ φ t₀ (γ s)) a b := by
    rw [loopCirculation_eq_integral, loopCirculation_eq_integral]
    simp_rw [ContinuousAlternatingMap.neg_apply]; exact intervalIntegral.integral_neg
  rw [hred', loopCirculation_add_spatialDiff_eq hα_cont hkin_cd hloop_cd
    (congrArg (φ t₀) hclosed), hneg] at hderiv
  exact hderiv

/-- **Theorem 1 (Kelvin–Noether circulation theorem)** (, `\eqref{KNthm}`):
along a $C^2$ Lagrangian flow $\phi_t$ and closed $C^2$ loop $\gamma$,
$\frac{d}{dt}\oint_{\phi_t \circ \gamma} (\hat{\mathbf{v}}\cdot d\mathbf{r} +
\sigma^2\widehat{w}\,d\zeta) = -\oint_{\phi_{t_0}\circ\gamma}\frac{1}{\rho}\,d\widetilde{p}$. -/
theorem kelvinNoether_full {P : ComParams} {v φ : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ a b : ℝ} {γ : ℝ → PlanarVec}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hvar : SatisfiesComVariations P v ζ wHat D ρ p I)
    (hv_reg : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 1 (Function.uncurry wHat) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hp_reg : ContDiff ℝ 1 (p t₀)) (hφ_reg : ContDiff ℝ 2 (Function.uncurry φ))
    (hflow : IsLagrangianFlow φ v I) (hγ : ContDiff ℝ 2 γ) (hclosed : γ a = γ b) :
    HasDerivAt
      (fun t ↦ loopCirculation (fun y ↦
        sharpOneForm (v t) y + (P.sigma ^ 2 * wHat t y) • spatialDiff (ζ t) y)
        (fun s ↦ φ t (γ s)) a b)
      (-loopCirculation (fun y ↦ (1 / ρ t₀ y) • spatialDiff (modifiedPressure P p ζ t₀) y)
        (fun s ↦ φ t₀ (γ s)) a b) t₀ :=
  kelvinNoether_full_aux hI ht₀
    (fun r ↦ ((satisfiesComVariations_iff.mp hvar).2 t₀ ht₀ r).1)
    (fun r ↦
      (satisfiesAdvectionLaws_iff.mp (satisfiesComVariations_iff.mp hvar).1 t₀ ht₀ r).2.2.1)
    (fun r ↦ ((satisfiesComVariations_iff.mp hvar).2 t₀ ht₀ r).2.1)
    (fun r ↦ ((satisfiesComVariations_iff.mp hvar).2 t₀ ht₀ r).2.2.1)
    (fun r ↦ ((satisfiesComVariations_iff.mp hvar).2 t₀ ht₀ r).2.2.2.1)
    hv_reg hw_reg hζ_reg hp_reg hφ_reg hflow hγ hclosed (eulerPoincare_reduced_oneForm hvar ht₀)

/-- **Theorem 1** (, `\eqref{KNthm}`) from `SatisfiesComEulerLagrange`. -/
theorem kelvinNoether_full_of_eulerLagrange {P : ComParams} {v φ : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ a b : ℝ} {γ : ℝ → PlanarVec}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I)
    (hv_reg : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 1 (Function.uncurry wHat) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hp_reg : ContDiff ℝ 1 (p t₀)) (hφ_reg : ContDiff ℝ 2 (Function.uncurry φ))
    (hflow : IsLagrangianFlow φ v I) (hγ : ContDiff ℝ 2 γ) (hclosed : γ a = γ b) :
    HasDerivAt
      (fun t ↦ loopCirculation (fun y ↦
        sharpOneForm (v t) y + (P.sigma ^ 2 * wHat t y) • spatialDiff (ζ t) y)
        (fun s ↦ φ t (γ s)) a b)
      (-loopCirculation (fun y ↦ (1 / ρ t₀ y) • spatialDiff (modifiedPressure P p ζ t₀) y)
        (fun s ↦ φ t₀ (γ s)) a b) t₀ :=
  kelvinNoether_full_aux hI ht₀
    (fun r ↦ ((satisfiesComEulerLagrange_iff.mp hEL).2 t₀ ht₀ r).1)
    (fun r ↦ (satisfiesAdvectionLaws_iff.mp
      (satisfiesComEulerLagrange_iff.mp hEL).1 t₀ ht₀ r).2.2.1)
    (fun r ↦ ((satisfiesComEulerLagrange_iff.mp hEL).2 t₀ ht₀ r).2.1)
    (fun r ↦ ((satisfiesComEulerLagrange_iff.mp hEL).2 t₀ ht₀ r).2.2.1)
    (fun r ↦ ((satisfiesComEulerLagrange_iff.mp hEL).2 t₀ ht₀ r).2.2.2.1)
    hv_reg hw_reg hζ_reg hp_reg hφ_reg hflow hγ hclosed
    (eulerPoincare_reduced_oneForm_of_eulerLagrange hEL ht₀)

/-! ### Section 3: §2.2 Wave Equations, Corollary 2, Remarks 2.1–2.2, and Euler Equation -/

/-- Wave elevation and vertical velocity material equations (`\eqref{wave-eqns}`):
$(\partial_t + \hat{\mathbf{v}}\cdot\nabla)\widehat{w} = -\frac{\rho_{\mathrm{ref}}}{\sigma^2
Fr^2 \rho}\zeta$ and $(\partial_t + \hat{\mathbf{v}}\cdot\nabla)\zeta = \widehat{w}$. -/
theorem wave_verticalVelocity_materialDeriv {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ}
    (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I) {t : ℝ} (ht : t ∈ I) (r : PlanarVec) :
    materialDeriv v wHat t r = -(P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 * ρ t r)) * ζ t r ∧
      materialDeriv v ζ t r = wHat t r := by
  have ha := satisfiesAdvectionLaws_iff.mp (satisfiesComEulerLagrange_iff.mp hEL).1 t ht r
  have hs := (satisfiesComEulerLagrange_iff.mp hEL).2 t ht r
  have hmass := massMomentum_div_plus_partialTime (P := P)
    (satisfiesComEulerLagrange_iff.mp hEL).1 ht hs.2.2.2.2.2.2.2.1
    (hs.2.2.2.1.differentiableAt (by norm_num))
  have heq := hs.2.2.2.2.2.2.2.2.2.1
  rw [hmass, ha.2.2.2.2.2.1, one_mul] at heq
  refine ⟨?_, hs.2.2.2.2.2.2.2.2.1⟩
  have hsig : P.sigma ^ 2 * ρ t r ≠ 0 := mul_ne_zero (pow_ne_zero 2 P.hsigma) hs.1
  have hlin : P.sigma ^ 2 * ρ t r * materialDeriv v wHat t r =
      -(ζ t r * P.rhoRef / P.froude ^ 2) := by linarith
  calc materialDeriv v wHat t r
      = (-(ζ t r * P.rhoRef / P.froude ^ 2)) / (P.sigma ^ 2 * ρ t r) := by
          rw [← hlin, mul_div_cancel_left₀ _ hsig]
    _ = -(P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 * ρ t r)) * ζ t r := by
          field_simp [P.hsigma, P.hfroude, hs.1]

/-- Material vertical velocity along a Lagrangian flow line (`\eqref{Osc-eqn2}`): using
$\rho(t, \phi_t(r_0)) = \rho(0, \phi_0(r_0))$, $\frac{d}{ds}\big|_{s=t}\widehat{w}(s, \phi_s(r_0))
= -\frac{\rho_{\mathrm{ref}}}{\rho_0 Fr^2 \sigma^2}\zeta(t, \phi_t(r_0))$. -/
theorem wave_flowLine_secondDeriv {P : ComParams} {v φ : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t : ℝ} {r₀ : PlanarVec}
    (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I) (hflow : IsLagrangianFlow φ v I)
    (huIcc : uIcc 0 t ⊆ I)
    (hρ_joint : ∀ s ∈ uIcc 0 t, DifferentiableAt ℝ (Function.uncurry ρ) (s, φ s r₀))
    (hw_joint : DifferentiableAt ℝ (Function.uncurry wHat) (t, φ t r₀)) :
    HasDerivAt (fun s ↦ wHat s (φ s r₀))
      (-(P.rhoRef / (ρ 0 (φ 0 r₀) * P.froude ^ 2 * P.sigma ^ 2)) * ζ t (φ t r₀)) t := by
  have hρ_const : ρ t (φ t r₀) = ρ 0 (φ 0 r₀) := by
    have hf : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u ↦ ρ u (φ u r₀)) 0 s := fun s hs ↦ by
      have hd := hasDerivAt_comp_lagrangianFlow hflow (huIcc hs) (hρ_joint s hs)
      rwa [(satisfiesAdvectionLaws_iff.mp
        (satisfiesComEulerLagrange_iff.mp hEL).1 s (huIcc hs) (φ s r₀)).2.2.2.2.2.2.2.2] at hd
    rcases le_total 0 t with ht | ht
    · exact constant_of_has_deriv_right_zero
        (fun s hs ↦ (hf s (uIcc_of_le ht ▸ hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hf s (uIcc_of_le ht ▸ Ico_subset_Icc_self hs)).hasDerivWithinAt)
        t ⟨ht, le_rfl⟩
    · exact (constant_of_has_deriv_right_zero
        (fun s hs ↦ (hf s (uIcc_of_ge ht ▸ hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hf s (uIcc_of_ge ht ▸ Ico_subset_Icc_self hs)).hasDerivWithinAt)
        0 ⟨ht, le_rfl⟩).symm
  have htI : t ∈ I := huIcc right_mem_uIcc
  have hdw := hasDerivAt_comp_lagrangianFlow hflow htI hw_joint
  rw [(wave_verticalVelocity_materialDeriv hEL htI (φ t r₀)).1, hρ_const] at hdw
  convert hdw using 2; ring

/-- Second-order harmonic oscillator ODE along a flow line (`\eqref{Osc-eqn2}`):
$\sigma^2 \frac{d^2}{dt^2}\zeta(t, \phi_t(r_0)) =
-\frac{\rho_{\mathrm{ref}}}{\rho(0, \phi_0(r_0))}
\frac{\zeta(t, \phi_t(r_0))}{Fr^2}$. -/
theorem wave_flowLine_oscillator_ode {P : ComParams} {v φ : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t : ℝ} {r₀ : PlanarVec}
    (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I) (hflow : IsLagrangianFlow φ v I)
    (ht : t ∈ interior I) (huIcc : uIcc 0 t ⊆ I)
    (hρ_joint : ∀ s ∈ uIcc 0 t, DifferentiableAt ℝ (Function.uncurry ρ) (s, φ s r₀))
    (hζ_cd : ContDiffAt ℝ 1 (Function.uncurry ζ) (t, φ t r₀))
    (hw_joint : DifferentiableAt ℝ (Function.uncurry wHat) (t, φ t r₀)) :
    P.sigma ^ 2 * deriv (deriv (fun s ↦ ζ s (φ s r₀))) t =
      -(P.rhoRef / ρ 0 (φ 0 r₀)) * (ζ t (φ t r₀) / P.froude ^ 2) := by
  have hdw := wave_flowLine_secondDeriv hEL hflow huIcc hρ_joint hw_joint
  have hev := flowLine_deriv_eq_wHat hflow ht hζ_cd fun s hsI ↦
    (((satisfiesComEulerLagrange_iff.mp hEL).2 s hsI (φ s r₀)).2.2.2.2.2.2.2.2.1).symm
  rw [(hdw.congr_of_eventuallyEq hev).deriv]
  have hρ0 := ((satisfiesComEulerLagrange_iff.mp hEL).2 0 (huIcc left_mem_uIcc) (φ 0 r₀)).1
  field_simp [P.hsigma, P.hfroude, hρ0]

private lemma waveForm_convectedDeriv {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ}
    (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I) {t : ℝ} (ht : t ∈ I) {r : PlanarVec}
    (hζ_joint : ContDiffAt ℝ 2 (Function.uncurry ζ) (t, r)) :
    eulerianFormDeriv v (fun s y ↦ (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r =
      -((P.rhoRef / (P.froude ^ 2 * ρ t r)) * ζ t r) • spatialDiff (ζ t) r +
        (P.sigma ^ 2 * wHat t r) • spatialDiff (wHat t) r := by
  have ha := satisfiesAdvectionLaws_iff.mp (satisfiesComEulerLagrange_iff.mp hEL).1 t ht r
  have hs := (satisfiesComEulerLagrange_iff.mp hEL).2 t ht r
  have hfx : DifferentiableAt ℝ (fun y ↦ P.sigma ^ 2 * wHat t y) r :=
    (hs.2.2.2.1.differentiableAt (by norm_num)).const_mul (P.sigma ^ 2)
  have hsm := eulerianFormDeriv_smul (v := v) (f := fun s y ↦ P.sigma ^ 2 * wHat s y)
    (hs.2.2.2.2.2.2.2.1.const_mul _) (differentiableAt_spatialDiff_time hζ_joint) hfx
    (differentiableAt_spatialDiff hs.2.2.1)
  have hmat_f : materialDeriv v (fun s y ↦ P.sigma ^ 2 * wHat s y) t r =
      P.sigma ^ 2 * materialDeriv v wHat t r := by
    have hpt : partialTime (fun s y ↦ P.sigma ^ 2 * wHat s y) t r =
        P.sigma ^ 2 * partialTime wHat t r := by
      simp only [partialTime_apply]
      exact deriv_const_mul (P.sigma ^ 2) hs.2.2.2.2.2.2.2.1
    have hgr : gradient (fun y ↦ P.sigma ^ 2 * wHat t y) r =
        P.sigma ^ 2 • gradient (wHat t) r := by
      rw [show (fun y ↦ P.sigma ^ 2 * wHat t y) = P.sigma ^ 2 • wHat t from rfl,
        TauCeti.gradient_const_smul]; simp
    simp only [materialDeriv_apply, hpt, hgr, inner_smul_right]; ring
  have hmatζ : materialDeriv v ζ t = wHat t := funext fun y ↦
    ((satisfiesComEulerLagrange_iff.mp hEL).2 t ht y).2.2.2.2.2.2.2.2.1
  rw [hsm, hmat_f, (wave_verticalVelocity_materialDeriv hEL ht r).1,
    eulerianFormDeriv_spatialDiff hζ_joint hs.2.2.1 ha.1, hmatζ]
  have hcoeff : P.sigma ^ 2 * (-(P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 * ρ t r)) * ζ t r) =
      -((P.rhoRef / (P.froude ^ 2 * ρ t r)) * ζ t r) := by
    field_simp [P.hsigma, P.hfroude, hs.1]
  rw [hcoeff]

/-- Eulerian convected derivative of the current momentum `1`-form $\hat{\mathbf{v}}\cdot
d\mathbf{r}$ (`\eqref{KNthm-current}`, `\eqref{Eul-eqn}`):
$(\partial_t + \mathcal{L}_{\hat{\mathbf{v}}})(\hat{\mathbf{v}}\cdot d\mathbf{r}) =
-\big(\frac{1}{\rho}\,dp - d\frac{|\hat{\mathbf{v}}|^2}{2}\big)$. -/
theorem currentMomentum_convectedDeriv {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ}
    (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I) {t : ℝ} (ht : t ∈ I) {r : PlanarVec}
    (hζ_joint : ContDiffAt ℝ 2 (Function.uncurry ζ) (t, r)) :
    eulerianFormDeriv v (fun s y ↦ sharpOneForm (v s) y) t r =
      -((1 / ρ t r) • spatialDiff (p t) r -
        spatialDiff (fun y ↦ (1 / 2 : ℝ) * ‖v t y‖ ^ 2) r) := by
  have hs := (satisfiesComEulerLagrange_iff.mp hEL).2 t ht r
  have ha := satisfiesAdvectionLaws_iff.mp (satisfiesComEulerLagrange_iff.mp hEL).1 t ht r
  have htot := eulerPoincare_reduced_oneForm_of_eulerLagrange hEL ht r
  have hadd : eulerianFormDeriv v (fun s y ↦
        sharpOneForm (v s) y + (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r =
      eulerianFormDeriv v (fun s y ↦ sharpOneForm (v s) y) t r +
        eulerianFormDeriv v (fun s y ↦ (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t r := by
    have h1t : DifferentiableAt ℝ (fun s ↦ sharpOneForm (v s) r) t := by
      simp_rw [sharpOneForm_eq_clm]
      exact clmToOneForm.differentiableAt.comp t
        ((innerSL ℝ).differentiableAt.comp t hs.2.2.2.2.2.1)
    have h2t : DifferentiableAt ℝ (fun s ↦ (P.sigma ^ 2 * wHat s r) • spatialDiff (ζ s) r) t :=
      (hs.2.2.2.2.2.2.2.1.const_mul _).fun_smul (differentiableAt_spatialDiff_time hζ_joint)
    have h2x : DifferentiableAt ℝ (fun y ↦ (P.sigma ^ 2 * wHat t y) • spatialDiff (ζ t) y) r :=
      ((hs.2.2.2.1.differentiableAt (by norm_num)).const_mul _).smul
        (differentiableAt_spatialDiff hs.2.2.1)
    rw [eulerianFormDeriv_def, eulerianFormDeriv_def, eulerianFormDeriv_def, partialTimeForm_def,
      partialTimeForm_def, partialTimeForm_def, deriv_fun_add h1t h2t]
    change _ + lieDerivForm (v t) (sharpOneForm (v t) +
        fun y ↦ (P.sigma ^ 2 * wHat t y) • spatialDiff (ζ t) y) r = _
    rw [lieDerivForm_add (differentiableAt_sharpOneForm ha.1) h2x]; abel
  rw [hadd, waveForm_convectedDeriv hEL ht hζ_joint] at htot
  have hζ_diff := hs.2.2.1.differentiableAt (by norm_num)
  have hw_diff := hs.2.2.2.1.differentiableAt (by norm_num)
  have hmp_exp : spatialDiff (modifiedPressure P p ζ t) r =
      spatialDiff (p t) r + (P.rhoRef * ζ t r / P.froude ^ 2) • spatialDiff (ζ t) r := by
    have hmp : modifiedPressure P p ζ t =
        fun y ↦ p t y + (P.rhoRef / (2 * P.froude ^ 2)) * (ζ t y * ζ t y) :=
      funext fun y ↦ by simp only [modifiedPressure_apply]; ring
    rw [hmp, spatialDiff_add hs.2.2.2.2.1 ((hζ_diff.fun_mul hζ_diff).const_mul _),
      spatialDiff_const_mul _ (hζ_diff.fun_mul hζ_diff), spatialDiff_mul hζ_diff hζ_diff]
    ext ξ; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]; ring
  have hkin_exp : spatialDiff (specificKineticEnergy P v wHat t) r =
      spatialDiff (fun y ↦ (1 / 2 : ℝ) * ‖v t y‖ ^ 2) r +
        (P.sigma ^ 2 * wHat t r) • spatialDiff (wHat t) r := by
    have hke : specificKineticEnergy P v wHat t =
        fun y ↦ (1 / 2 : ℝ) * ‖v t y‖ ^ 2 + (1 / 2 * P.sigma ^ 2) * (wHat t y * wHat t y) :=
      funext fun y ↦ by simp only [specificKineticEnergy_apply]; ring
    have hvn : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖v t y‖ ^ 2) r := by
      rw [halfNormSq_eq_inner]; exact (ha.1.inner ℝ ha.1).const_mul (1 / 2 : ℝ)
    rw [hke, spatialDiff_add hvn ((hw_diff.fun_mul hw_diff).const_mul _),
      spatialDiff_const_mul _ (hw_diff.fun_mul hw_diff), spatialDiff_mul hw_diff hw_diff]
    ext ξ; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]; ring
  rw [eq_sub_of_add_eq htot, hmp_exp, hkin_exp]
  ext ξ
  simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-- **Corollary 2 (Kelvin–Noether circulation theorem for the current)**
(, `\eqref{KNthm-current}`):
$\frac{d}{dt}\oint_{\phi_t \circ \gamma} \hat{\mathbf{v}}\cdot d\mathbf{r} =
-\oint_{\phi_{t_0}\circ\gamma}\big(\frac{1}{\rho}\,dp - d\frac{|\hat{\mathbf{v}}|^2}{2}\big)
= -\oint_{\phi_{t_0}\circ\gamma}\frac{1}{\rho}\,dp$. -/
theorem kelvinNoether_current {P : ComParams} {v φ : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ a b : ℝ} {γ : ℝ → PlanarVec}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I)
    (hv_reg : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hp_reg : ContDiff ℝ 1 (p t₀)) (hφ_reg : ContDiff ℝ 2 (Function.uncurry φ))
    (hflow : IsLagrangianFlow φ v I) (hγ : ContDiff ℝ 2 γ) (hclosed : γ a = γ b) :
    HasDerivAt
      (fun t ↦ loopCirculation (sharpOneForm (v t)) (fun s ↦ φ t (γ s)) a b)
      (-loopCirculation (fun y ↦
        (1 / ρ t₀ y) • spatialDiff (p t₀) y -
          spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v t₀ z‖ ^ 2) y)
        (fun s ↦ φ t₀ (γ s)) a b) t₀ ∧
      (-loopCirculation (fun y ↦
        (1 / ρ t₀ y) • spatialDiff (p t₀) y -
          spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v t₀ z‖ ^ 2) y)
        (fun s ↦ φ t₀ (γ s)) a b =
        -loopCirculation (fun y ↦ (1 / ρ t₀ y) • spatialDiff (p t₀) y)
          (fun s ↦ φ t₀ (γ s)) a b) := by
  have hderiv := hasDerivAt_loopCirculation_flow (a := a) (b := b) (U := I ×ˢ univ)
    (hI.prod isOpen_univ) hφ_reg (contDiffOn_sharpOneForm hv_reg) hγ (fun s _ ↦ ⟨ht₀, mem_univ _⟩)
    (isLagrangianFlow_singleton hflow ht₀)
  have heul : eulerianFormDeriv v (fun s y ↦ sharpOneForm (v s) y) t₀ = fun y ↦
      -((1 / ρ t₀ y) • spatialDiff (p t₀) y -
        spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v t₀ z‖ ^ 2) y) :=
    funext fun y ↦ currentMomentum_convectedDeriv hEL ht₀
      ((hζ_reg.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ _⟩)).of_le le_rfl)
  have hneg : loopCirculation (fun y ↦ -((1 / ρ t₀ y) • spatialDiff (p t₀) y -
        spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v t₀ z‖ ^ 2) y)) (fun s ↦ φ t₀ (γ s)) a b =
      -loopCirculation (fun y ↦ (1 / ρ t₀ y) • spatialDiff (p t₀) y -
        spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v t₀ z‖ ^ 2) y) (fun s ↦ φ t₀ (γ s)) a b := by
    rw [loopCirculation_eq_integral, loopCirculation_eq_integral]
    simp_rw [ContinuousAlternatingMap.neg_apply]; exact intervalIntegral.integral_neg
  rw [heul, hneg] at hderiv
  refine ⟨hderiv, ?_⟩
  have hv_t0 : ContDiff ℝ 1 (v t₀) :=
    (contDiff_iff_contDiffAt.mpr fun r ↦
      ((satisfiesComEulerLagrange_iff.mp hEL).2 t₀ ht₀ r).2.1).of_le (by norm_num)
  have hkin_cd : ContDiff ℝ 1 (fun y ↦ (1 / 2 : ℝ) * ‖v t₀ y‖ ^ 2) := by
    rw [halfNormSq_eq_inner]; exact (hv_t0.inner ℝ hv_t0).const_smul (1 / 2 : ℝ)
  have hloop_cd : ContDiff ℝ 1 (fun s ↦ φ t₀ (γ s)) :=
    (hφ_reg.of_le (by norm_num)).comp (contDiff_const.prodMk (hγ.of_le (by norm_num)))
  have hρ_cont : Continuous (ρ t₀) := continuous_iff_continuousAt.mpr fun r ↦
    (satisfiesAdvectionLaws_iff.mp
      (satisfiesComEulerLagrange_iff.mp hEL).1 t₀ ht₀ r).2.2.1.continuousAt
  have hp_cont : Continuous (fun y ↦ (1 / ρ t₀ y) • spatialDiff (p t₀) y) :=
    (continuous_const.div hρ_cont fun s ↦
      ((satisfiesComEulerLagrange_iff.mp hEL).2 t₀ ht₀ s).1).smul (continuous_spatialDiff hp_reg)
  have hsub_eq : (fun y ↦ (1 / ρ t₀ y) • spatialDiff (p t₀) y -
        spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v t₀ z‖ ^ 2) y) =
      fun y ↦ (1 / ρ t₀ y) • spatialDiff (p t₀) y +
        spatialDiff (fun z ↦ -((1 / 2 : ℝ) * ‖v t₀ z‖ ^ 2)) y :=
    funext fun y ↦ ContinuousAlternatingMap.ext fun ξ ↦ by
      simp [spatialDiff_apply, sub_eq_add_neg]
  rw [hsub_eq, loopCirculation_add_spatialDiff_eq hp_cont hkin_cd.neg hloop_cd
    (congrArg (φ t₀) hclosed)]

/-- **Remark 2.1**: decoupled wave circulation derivative
formula along a moving Lagrangian loop $\phi_t \circ \gamma$:
$\frac{d}{dt}\oint_{\phi_t \circ \gamma} \sigma^2 \widehat{w}\,d\zeta =
\oint_{\phi_{t_0}\circ\gamma} \big(-\frac{\rho_{\mathrm{ref}}}{Fr^2 \rho}\zeta\,d\zeta +
\sigma^2 \widehat{w}\,d\widehat{w}\big)$. -/
theorem waveCirculation_hasDerivAt {P : ComParams} {v φ : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ a b : ℝ} {γ : ℝ → PlanarVec}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I)
    (hw_reg : ContDiffOn ℝ 1 (Function.uncurry wHat) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hφ_reg : ContDiff ℝ 2 (Function.uncurry φ))
    (hflow : IsLagrangianFlow φ v I) (hγ : ContDiff ℝ 2 γ) :
    HasDerivAt
      (fun t ↦ loopCirculation (fun y ↦ (P.sigma ^ 2 * wHat t y) • spatialDiff (ζ t) y)
        (fun s ↦ φ t (γ s)) a b)
      (loopCirculation (fun y ↦
        -((P.rhoRef / (P.froude ^ 2 * ρ t₀ y)) * ζ t₀ y) • spatialDiff (ζ t₀) y +
          (P.sigma ^ 2 * wHat t₀ y) • spatialDiff (wHat t₀) y)
        (fun s ↦ φ t₀ (γ s)) a b) t₀ := by
  have hω_cd : ContDiffOn ℝ 1 (Function.uncurry
      fun s y ↦ (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) (I ×ˢ univ) :=
    (contDiffOn_const.mul hw_reg).smul (contDiffOn_spatialDiff hI hζ_reg)
  have hderiv := hasDerivAt_loopCirculation_flow (a := a) (b := b) (U := I ×ˢ univ)
    (hI.prod isOpen_univ) hφ_reg hω_cd hγ (fun s _ ↦ ⟨ht₀, mem_univ _⟩)
    (isLagrangianFlow_singleton hflow ht₀)
  have heul : eulerianFormDeriv v (fun s y ↦ (P.sigma ^ 2 * wHat s y) • spatialDiff (ζ s) y) t₀ =
      fun y ↦ -((P.rhoRef / (P.froude ^ 2 * ρ t₀ y)) * ζ t₀ y) • spatialDiff (ζ t₀) y +
        (P.sigma ^ 2 * wHat t₀ y) • spatialDiff (wHat t₀) y :=
    funext fun y ↦ waveForm_convectedDeriv hEL ht₀
      ((hζ_reg.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ _⟩)).of_le le_rfl)
  rwa [heul] at hderiv

/-- Incompressible Euler fluid momentum and divergence-free equations (`\eqref{Eul-eqn}`) implied
by `SatisfiesComEulerLagrange`: $\partial_t\hat{\mathbf{v}} + (\hat{\mathbf{v}}\cdot\nabla)
\hat{\mathbf{v}} = -\frac{1}{\rho}\nabla p$ and $\nabla\cdot\hat{\mathbf{v}} = 0$. -/
theorem eulerEquation_sharpOneForm {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ}
    (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I) {t : ℝ} (ht : t ∈ I) {r : PlanarVec}
    (hζ_joint : ContDiffAt ℝ 2 (Function.uncurry ζ) (t, r)) :
    partialTime v t r + directionalConvection (v t) (v t) r = -(1 / ρ t r) • gradient (p t) r ∧
      pointwiseDiv (v t) r = 0 := by
  have ha := satisfiesAdvectionLaws_iff.mp (satisfiesComEulerLagrange_iff.mp hEL).1 t ht r
  have hs := (satisfiesComEulerLagrange_iff.mp hEL).2 t ht r
  refine ⟨?_, ha.2.2.2.2.2.2.1⟩
  have hid : eulerianFormDeriv v (fun s y ↦ sharpOneForm (v s) y) t r =
      sharpOneForm (fun y ↦ partialTime v t y + directionalConvection (v t) (v t) y) r +
        spatialDiff (fun y ↦ (1 / 2 : ℝ) * ‖v t y‖ ^ 2) r := by
    ext ξ
    have hev : ξ = fun _ ↦ ξ 0 := funext fun i ↦ by fin_cases i; rfl
    have h1t : DifferentiableAt ℝ (fun s ↦ sharpOneForm (v s) r) t := by
      simp_rw [sharpOneForm_eq_clm]
      exact clmToOneForm.differentiableAt.comp t
        ((innerSL ℝ).differentiableAt.comp t hs.2.2.2.2.2.1)
    rw [hev, eulerianFormDeriv_apply_const, partialTimeForm_apply h1t (ξ 0)]
    have hpt : deriv (fun s ↦ sharpOneForm (v s) r (fun _ ↦ ξ 0)) t =
        ⟪partialTime v t r, ξ 0⟫_ℝ := by
      have hd := ((innerSL ℝ (ξ 0)).hasFDerivAt.comp_hasDerivAt t hs.2.2.2.2.2.1.hasDerivAt).deriv
      have hfn : (fun s ↦ sharpOneForm (v s) r (fun _ ↦ ξ 0)) =
          ⇑(innerSL ℝ (ξ 0)) ∘ fun s ↦ v s r :=
        funext fun s ↦ by rw [sharpOneForm_apply_const, real_inner_comm]; rfl
      rw [hfn, hd, real_inner_comm, partialTime_apply]; rfl
    have hlie : lieDerivForm (v t) (sharpOneForm (v t)) r (fun _ ↦ ξ 0) =
        ⟪directionalConvection (v t) (v t) r, ξ 0⟫_ℝ +
          ⟪v t r, fderiv ℝ (v t) r (ξ 0)⟫_ℝ := by
      rw [lieDerivForm_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hfd := fderiv_continuousAlternatingMap_apply_const_apply
        (differentiableAt_sharpOneForm ha.1) (fun _ ↦ ξ 0) (v t r)
      have hfd' : (fderiv ℝ (fun y ↦ ⟪v t y, ξ 0⟫_ℝ) r) (v t r) =
          (fderiv ℝ (sharpOneForm (v t)) r (v t r)) fun _ ↦ ξ 0 := by
        simpa [sharpOneForm_apply] using hfd
      have hdv : fderiv ℝ (fun y ↦ ⟪v t y, ξ 0⟫_ℝ) r (v t r) =
          ⟪directionalConvection (v t) (v t) r, ξ 0⟫_ℝ := by
        have hd := ((innerSL ℝ (ξ 0)).hasFDerivAt.comp r ha.1.hasFDerivAt).fderiv
        simpa [Function.comp_def, real_inner_comm, directionalConvection_apply] using
          congrArg (fun L : PlanarVec →L[ℝ] ℝ ↦ L (v t r)) hd
      rw [hfd'] at hdv
      simp only [sharpOneForm_apply, Function.update_self]
      rw [hdv]
    have hsp : spatialDiff (fun y ↦ (1 / 2 : ℝ) * ‖v t y‖ ^ 2) r (fun _ ↦ ξ 0) =
        ⟪v t r, fderiv ℝ (v t) r (ξ 0)⟫_ℝ := by
      rw [halfNormSq_eq_inner, spatialDiff_apply_const]
      have hd : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ⟪v t y, v t y⟫_ℝ)
          ((1 / 2 : ℝ) • ((innerSL ℝ (v t r)).comp (fderiv ℝ (v t) r) +
            (innerSL ℝ (v t r)).comp (fderiv ℝ (v t) r))) r := by
        refine ((ha.1.hasFDerivAt.inner ℝ ha.1.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
        ext w; simp [real_inner_comm]; ring
      rw [hd.fderiv]
      simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, smul_eq_mul]; ring
    simp only [ContinuousAlternatingMap.add_apply]
    change deriv (fun s ↦ sharpOneForm (v s) r (fun _ ↦ ξ 0)) t +
        lieDerivForm (v t) (sharpOneForm (v t)) r (fun _ ↦ ξ 0) =
      sharpOneForm (fun y ↦ partialTime v t y + directionalConvection (v t) (v t) y) r
        (fun _ ↦ ξ 0) + spatialDiff (fun y ↦ (1 / 2 : ℝ) * ‖v t y‖ ^ 2) r (fun _ ↦ ξ 0)
    rw [hpt, hlie, hsp, sharpOneForm_apply_const, inner_add_left]
    ring
  have hcur := currentMomentum_convectedDeriv hEL ht hζ_joint
  rw [hid] at hcur
  have hdiff : sharpOneForm (fun y ↦ partialTime v t y + directionalConvection (v t) (v t) y) r =
      -((1 / ρ t r) • spatialDiff (p t) r) := by rw [eq_sub_of_add_eq hcur]; abel
  apply ext_inner_right ℝ; intro ξ
  have hev := congrArg (fun α : PlanarVec [⋀^Fin 1]→L[ℝ] ℝ ↦ α (fun _ ↦ ξ)) hdiff
  simpa [sharpOneForm_apply_const, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, spatialDiff_eq_sharpOneForm_gradient,
    inner_smul_left, inner_neg_left] using hev

/-- **Remark 2.2** (baroclinic curl of the current circulation source):
$d\big(-\frac{1}{\rho}\,dp + d\frac{|\hat{\mathbf{v}}|^2}{2}\big)(e_0, e_1) =
\frac{J(\rho, p)}{\rho^2}$. -/
theorem areaFormCoeff_extDeriv_currentMomentum_source
    {ρ₀ p₀ : PlanarVec → ℝ} {v₀ : PlanarVec → PlanarVec} {r : PlanarVec}
    (hρ_ne : ρ₀ r ≠ 0) (hρ : DifferentiableAt ℝ ρ₀ r)
    (hp : ContDiffAt ℝ 2 p₀ r) (hv : ContDiffAt ℝ 2 v₀ r) :
    areaFormCoeff (extDeriv (fun y ↦ -((1 / ρ₀ y) • spatialDiff p₀ y) +
        spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v₀ z‖ ^ 2) y)) r =
      jacobian2D ρ₀ p₀ r / ρ₀ r ^ 2 := by
  have hkin_cd : ContDiffAt ℝ 2 (fun z ↦ (1 / 2 : ℝ) * ‖v₀ z‖ ^ 2) r := by
    rw [halfNormSq_eq_inner]; exact (hv.inner ℝ hv).const_smul (1 / 2 : ℝ)
  have hkin_diff := differentiableAt_spatialDiff hkin_cd
  have hp_diff := differentiableAt_spatialDiff hp
  let c : PlanarVec → ℝ := fun y ↦ -(1 / ρ₀ y)
  have hc_fderiv : HasFDerivAt c ((1 / ρ₀ r ^ 2) • fderiv ℝ ρ₀ r) r := by
    have hc_eq : c = fun y ↦ -(ρ₀ y)⁻¹ := funext fun y ↦ by simp [c]
    rw [hc_eq]
    refine ((hasDerivAt_inv hρ_ne).comp_hasFDerivAt r hρ.hasFDerivAt).neg.congr_fderiv ?_
    ext w; simp [smul_eq_mul]
  have hc_diff : DifferentiableAt ℝ c r := hc_fderiv.differentiableAt
  have hform : (fun y ↦ -((1 / ρ₀ y) • spatialDiff p₀ y) +
        spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v₀ z‖ ^ 2) y) =
      c • spatialDiff p₀ + spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v₀ z‖ ^ 2) :=
    funext fun y ↦ by
      change -((1 / ρ₀ y) • spatialDiff p₀ y) + _ = c y • spatialDiff p₀ y + _
      rw [neg_smul]
  rw [areaFormCoeff_apply, hform, extDeriv_add (hc_diff.smul hp_diff) hkin_diff,
    extDeriv_spatialDiff_eq_zero hkin_cd, add_zero,
    TauCeti.extDeriv_function_smul hc_diff hp_diff, extDeriv_spatialDiff_eq_zero hp,
    smul_zero, zero_add, alternatizeUncurryFin_apply_pair, hc_fderiv.fderiv,
    jacobian2D_eq_partials]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.smul_apply, spatialDiff_apply_const, ← partialSpace_def]
  ring

/-- The baroclinic source `2`-form coefficient vanishes iff $\nabla\rho \times \nabla p = 0$. -/
theorem areaFormCoeff_extDeriv_currentMomentum_source_eq_zero_iff
    {ρ₀ p₀ : PlanarVec → ℝ} {v₀ : PlanarVec → PlanarVec} {r : PlanarVec}
    (hρ_ne : ρ₀ r ≠ 0) (hρ : DifferentiableAt ℝ ρ₀ r)
    (hp : ContDiffAt ℝ 2 p₀ r) (hv : ContDiffAt ℝ 2 v₀ r) :
    areaFormCoeff (extDeriv (fun y ↦ -((1 / ρ₀ y) • spatialDiff p₀ y) +
        spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v₀ z‖ ^ 2) y)) r = 0 ↔
      jacobian2D ρ₀ p₀ r = 0 := by
  rw [areaFormCoeff_extDeriv_currentMomentum_source hρ_ne hρ hp hv, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 hρ_ne)]

/-- **Remark 2.2** (constant buoyancy): when $\rho_0$ is spatially constant on a closed $C^1$
loop, the baroclinic circulation source $-\oint_{\gamma} \frac{1}{\rho_0}\,dp_0$ vanishes. -/
theorem baroclinic_circulation_source_eq_zero_of_const_rho {ρ₀ p₀ : PlanarVec → ℝ} {c : ℝ}
    (hρ_const : ∀ y, ρ₀ y = c) (hp : ContDiff ℝ 1 p₀) {loop : ℝ → PlanarVec}
    (hloop : ContDiff ℝ 1 loop) {a b : ℝ} (hclosed : loop a = loop b) :
    -loopCirculation (fun y ↦ (1 / ρ₀ y) • spatialDiff p₀ y) loop a b = 0 := by
  have heq : (fun y ↦ (1 / ρ₀ y) • spatialDiff p₀ y) = spatialDiff (fun z ↦ (1 / c) * p₀ z) := by
    funext y; ext ξ
    simp [hρ_const y, spatialDiff_apply, fderiv_const_mul (hp.differentiable one_ne_zero y)]
  rw [heq, loopCirculation_spatialDiff_eq_zero (contDiff_const.mul hp) hloop hclosed, neg_zero]

/-- **Remark 2.2** combined with Corollary 2: when $\rho(t_0, \cdot)$ is spatially constant, the
current circulation has zero instantaneous rate of change along $\phi_t \circ \gamma$. -/
theorem kelvinNoether_current_eq_zero_of_const_rho {P : ComParams}
    {v φ : ℝ → PlanarVec → PlanarVec}
    {ζ wHat D ρ p : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ a b c : ℝ} {γ : ℝ → PlanarVec}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hEL : SatisfiesComEulerLagrange P v ζ wHat D ρ p I)
    (hρ_const : ∀ y, ρ t₀ y = c)
    (hv_reg : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hp_reg : ContDiff ℝ 1 (p t₀)) (hφ_reg : ContDiff ℝ 2 (Function.uncurry φ))
    (hflow : IsLagrangianFlow φ v I) (hγ : ContDiff ℝ 2 γ) (hclosed : γ a = γ b) :
    HasDerivAt (fun t ↦ loopCirculation (sharpOneForm (v t)) (fun s ↦ φ t (γ s)) a b) 0 t₀ := by
  have hkc := kelvinNoether_current hI ht₀ hEL hv_reg hζ_reg hp_reg hφ_reg hflow hγ hclosed
  have hloop_cd : ContDiff ℝ 1 (fun s ↦ φ t₀ (γ s)) :=
    (hφ_reg.of_le (by norm_num)).comp (contDiff_const.prodMk (hγ.of_le (by norm_num)))
  have hc := hkc.1
  rwa [hkc.2, baroclinic_circulation_source_eq_zero_of_const_rho hρ_const hp_reg hloop_cd
    (congrArg (φ t₀) hclosed)] at hc

end Papers.arxiv_2202_04446
