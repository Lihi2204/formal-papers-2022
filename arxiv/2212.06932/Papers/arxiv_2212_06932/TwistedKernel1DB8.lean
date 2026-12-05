module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06932.TwistedKernel1DFourier
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Analytic Continuation of the 1D Twisted Kernel to `ℂ \ 2ℤ` (Proposition B.8)

Proves Proposition B.8 in 1D from Appendix B of Klyuev and Raman,
*Multiplication Kernels for the Analytic Langlands Program in Genus Zero*, `arXiv:2212.06932`:
* Intertwining differential operators `twistedDiffOp1` / `twistedDualDiffOp` (`D_1(a)` / `D_m^*(a)`)
  and `laplacian_quadExpEC_mul_fourier` / `integral_twistedDualDiffOp_mul`.
* `twistedKernelRep1D` and `twistedKernel1D`: smooth representative of
  `complexBilinFourierDistC (twistedQuadDistC a s)` for `a ≠ 0` and all `s ∈ ℂ \ 2ℤ`.
* `propB8_fourier_1D`, `twistedKernelRep1D_eq_any_m`, `propB8_smooth_y_1D`,
  `propB8_polyGrowth_1D`, `propB8_smooth_a_1D`, `propB8_holo_s_1D`, and
  `hasDistIntegral_twistedQuadDistC`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_06932

open MeasureTheory Filter Topology SchwartzMap TemperedDistribution
open scoped Real InnerProductSpace FourierTransform ComplexConjugate ENNReal ContDiff LineDeriv

private lemma funLaplacian_apply (f : ℂ → ℂ) (x : ℂ) :
    funLaplacian f x =
      TauCeti.iteratedFDerivAlong ℝ [(1 : ℂ), (1 : ℂ)] f x +
        TauCeti.iteratedFDerivAlong ℝ [Complex.I, Complex.I] f x := by
  rw [funLaplacian_def]

section PropB8_1D

private lemma hasTemperateGrowth_lin1 (a : ℂ) :
    (fun w : ℂ => ((a.re * w.im - a.im * w.re : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop

private lemma hasTemperateGrowth_lin2 (a : ℂ) :
    (fun w : ℂ => ((a.re * w.re + a.im * w.im : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop

private lemma hasTemperateGrowth_normSq :
    (fun w : ℂ => ((‖w‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
  have heq : (fun w : ℂ => ((‖w‖ ^ 2 : ℝ) : ℂ)) =
      fun w => ((w.re * w.re + w.im * w.im : ℝ) : ℂ) :=
    funext fun w => by simp [Complex.sq_norm, Complex.normSq_apply]
  rw [heq]; fun_prop

/-- Intertwining differential operator `D_1(a)` on `𝓢(ℂ, ℂ)` satisfying
`Δ(E(a, ·) * 𝓕_bilin h) = E(a, ·) * 𝓕_bilin (D_1(a) h)`. -/
noncomputable def twistedDiffOp1 (a : ℂ) : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  (((‖a‖ ^ 2 : ℝ) : ℂ) • planarLaplacianCLM) -
    (8 * Complex.I) •
      ((SchwartzMap.smulLeftCLM ℂ (fun w : ℂ => ((a.re * w.im - a.im * w.re : ℝ) : ℂ))).comp
          (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) (1 : ℂ)) +
        (SchwartzMap.smulLeftCLM ℂ (fun w : ℂ => ((a.re * w.re + a.im * w.im : ℝ) : ℂ))).comp
          (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) Complex.I)) -
    (16 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun w : ℂ => ((‖w‖ ^ 2 : ℝ) : ℂ))

theorem twistedDiffOp1_apply (a : ℂ) (h : 𝓢(ℂ, ℂ)) (w : ℂ) :
    twistedDiffOp1 a h w =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * planarLaplacian h w -
        8 * Complex.I * (((a.re * w.im - a.im * w.re : ℝ) : ℂ) * (∂_{(1 : ℂ)} h) w +
          ((a.re * w.re + a.im * w.im : ℝ) : ℂ) * (∂_{Complex.I} h) w) -
        16 * ((‖w‖ ^ 2 : ℝ) : ℂ) * h w := by
  simp only [twistedDiffOp1, sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, planarLaplacianCLM_apply, LineDeriv.lineDerivOpCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_lin1 a),
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_lin2 a),
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_normSq]
  ring

/-- Formal transpose `D_1^*(a)` acting on smooth functions `g : ℂ → ℂ`. -/
noncomputable def twistedDualDiffOp1 (a : ℂ) (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  ((‖a‖ ^ 2 : ℝ) : ℂ) * funLaplacian g w +
    8 * Complex.I * (((a.re * w.im - a.im * w.re : ℝ) : ℂ) * fderiv ℝ g w 1 +
      ((a.re * w.re + a.im * w.im : ℝ) : ℂ) * fderiv ℝ g w Complex.I) -
    16 * ((‖w‖ ^ 2 : ℝ) : ℂ) * g w

/-- Iterated formal transpose `D_m^*(a) = (D_1^*(a))^m` acting on smooth functions `g : ℂ → ℂ`. -/
noncomputable def twistedDualDiffOp (a : ℂ) (m : ℕ) (g : ℂ → ℂ) : ℂ → ℂ :=
  (twistedDualDiffOp1 a)^[m] g

private lemma complexBilinFourierSchwartzC_lineDerivOp (h : 𝓢(ℂ, ℂ)) (m z : ℂ) :
    complexBilinFourierSchwartzC (∂_{m} h) z =
      (-4 * Complex.I) * ((m * z).im : ℂ) * complexBilinFourierSchwartzC h z := by
  rw [complexBilinFourierSchwartzC_eq_paperFourierSchwartz, paperFourierSchwartz_lineDerivOp,
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    complexBilinFourierSchwartzC_eq_paperFourierSchwartz, inner_smul_left, real_inner_comm,
    inner_swapReIm]
  simp only [RCLike.conj_to_real, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]; ring

private lemma lineDerivOp_complexBilinFourierSchwartzC (h : 𝓢(ℂ, ℂ)) (m : ℂ) :
    ∂_{m} (complexBilinFourierSchwartzC h) =
      complexBilinFourierSchwartzC
        (SchwartzMap.smulLeftCLM ℂ (fun w : ℂ => (4 * Complex.I) * ((w * m).im : ℂ)) h) := by
  ext z
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.equivOfInverse
    ((4 : ℝ) • ContinuousLinearMap.id ℝ ℂ) ((4 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℂ)
    (fun w => by simp) (fun w => by simp)
  let B : ℂ ≃L[ℝ] ℂ := swapReIm.toContinuousLinearEquiv.trans e
  have hcomp : complexBilinFourierSchwartzC h =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B (paperFourierSchwartz h) := by
    ext w
    rw [complexBilinFourierSchwartzC_eq_paperFourierSchwartz,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    rfl
  have htg1 : (fun w : ℂ => (4 * Complex.I) * ((w * m).im : ℂ)).HasTemperateGrowth := by fun_prop
  have htg2 : (fun w : ℂ => (⟪w, B m⟫_ℝ : ℂ)).HasTemperateGrowth := by fun_prop
  rw [hcomp, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    lineDerivOp_paperFourierSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, complexBilinFourierSchwartzC_eq_paperFourierSchwartz]
  have hBz : B z = (4 : ℝ) • swapReIm z := rfl
  rw [hBz]
  congr 1; congr 1; ext w
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg2,
    SchwartzMap.smulLeftCLM_apply_apply htg1]
  have hBm : B m = (4 : ℝ) • swapReIm m := rfl
  rw [hBm, inner_smul_right, inner_swapReIm]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]; ring

private lemma fderiv_quadExpEC_apply (a z d : ℂ) :
    fderiv ℝ (quadExpEC a) z d =
      4 * Complex.I * ((a * z * d).im : ℂ) * quadExpEC a z := by
  have hfn : quadExpEC a = fun w => Complex.exp (((2 * (a * w ^ 2).im : ℝ) : ℂ) * Complex.I) :=
    funext fun w => by
      rw [quadExpEC_apply, Complex.sub_conj]
  have hd_sq : HasFDerivAt (fun w : ℂ => a * w ^ 2)
      ((2 * a * z) • ContinuousLinearMap.id ℂ ℂ |>.restrictScalars ℝ) z := by
    have h1 := ((hasDerivAt_pow 2 z).const_mul a).hasFDerivAt.restrictScalars ℝ
    convert h1 using 1; ext w; simp; ring
  have hd_im : HasFDerivAt (fun w : ℂ => (a * w ^ 2).im)
      (Complex.imCLM.comp ((2 * a * z) • ContinuousLinearMap.id ℂ ℂ |>.restrictScalars ℝ)) z :=
    Complex.imCLM.hasFDerivAt.comp z hd_sq
  have hd_ph : HasFDerivAt (fun w : ℂ => ((2 * (a * w ^ 2).im : ℝ) : ℂ) * Complex.I)
      (((2 * Complex.I) • Complex.ofRealCLM).comp (Complex.imCLM.comp
        ((2 * a * z) • ContinuousLinearMap.id ℂ ℂ |>.restrictScalars ℝ))) z := by
    have h1 := (((2 * Complex.I) • Complex.ofRealCLM).hasFDerivAt.comp z hd_im)
    convert h1 using 1; funext w; simp [Complex.ofReal_mul]; ring
  have hfd : HasFDerivAt (fun w => Complex.exp (((2 * (a * w ^ 2).im : ℝ) : ℂ) * Complex.I)) _ z :=
    (Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ |>.comp z hd_ph
  rw [hfn, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.imCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  have him : (2 * a * z * d).im = 2 * (a * z * d).im := by
    rw [show 2 * a * z * d = ((2 : ℝ) : ℂ) * (a * z * d) by push_cast; ring, Complex.im_ofReal_mul]
  rw [him]; push_cast; ring

private lemma funLaplacian_quadExpEC_mul (a : ℂ) {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (z : ℂ) :
    funLaplacian (fun u => quadExpEC a u * F u) z =
      quadExpEC a z * (funLaplacian F z +
        8 * Complex.I * (((a * z).im : ℂ) * fderiv ℝ F z 1 +
          ((a * z).re : ℂ) * fderiv ℝ F z Complex.I) -
        16 * ((‖a‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * F z) := by
  have hE : ContDiff ℝ ∞ (quadExpEC a) := (hasTemperateGrowth_quadExpEC a).1
  have hstep1 : ∀ d : ℂ, (fun w => fderiv ℝ (fun u => quadExpEC a u * F u) w d) =
      fun w => quadExpEC a w * (4 * Complex.I * ((a * w * d).im : ℂ) * F w + fderiv ℝ F w d) :=
    fun d => funext fun w => by
      have hfd : HasFDerivAt (fun u => quadExpEC a u * F u) _ w :=
        (hE.differentiable (by simp) w).hasFDerivAt.mul (hF.differentiable (by simp) w).hasFDerivAt
      rw [hfd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, fderiv_quadExpEC_apply]; ring
  have hdd : ∀ d : ℂ, TauCeti.iteratedFDerivAlong ℝ [d, d] (fun u => quadExpEC a u * F u) z =
      quadExpEC a z * (TauCeti.iteratedFDerivAlong ℝ [d, d] F z +
        8 * Complex.I * ((a * z * d).im : ℂ) * fderiv ℝ F z d +
        (4 * Complex.I * ((a * d * d).im : ℂ) -
          16 * (((a * z * d).im : ℂ) ^ 2)) * F z) := fun d => by
    rw [TauCeti.iteratedFDerivAlong_cons_apply,
      show TauCeti.iteratedFDerivAlong ℝ [d] (fun u => quadExpEC a u * F u) =
        fun w => fderiv ℝ (fun u => quadExpEC a u * F u) w d from
          funext fun w => by simp [TauCeti.iteratedFDerivAlong_cons_apply], hstep1 d]
    let Lc : ℂ →L[ℝ] ℂ := (4 * Complex.I) • (Complex.ofRealCLM.comp (Complex.imCLM.comp
      (((a * d) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)))
    have hcoeff : HasFDerivAt (fun w : ℂ => 4 * Complex.I * ((a * w * d).im : ℂ)) Lc z := by
      have h1 : (fun w : ℂ => 4 * Complex.I * ((a * w * d).im : ℂ)) = ⇑Lc :=
        funext fun w => by
          simp only [Lc, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.id_apply,
            Complex.imCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul]
          rw [mul_right_comm a w d]
      rw [h1]; exact Lc.hasFDerivAt
    have hF' : DifferentiableAt ℝ (fun w => fderiv ℝ F w d) z :=
      ((hF.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
        contDiff_const).differentiable (by simp) z
    have hG_fd := ((hcoeff.mul (hF.differentiable (by simp) z).hasFDerivAt).add
      hF'.hasFDerivAt)
    have hmul_fd : HasFDerivAt (fun w => quadExpEC a w *
        (4 * Complex.I * ((a * w * d).im : ℂ) * F w + fderiv ℝ F w d)) _ z :=
      (hE.differentiable (by simp) z).hasFDerivAt.mul hG_fd
    have heqF : fderiv ℝ (fun w => fderiv ℝ F w d) z d =
        TauCeti.iteratedFDerivAlong ℝ [d, d] F z := by
      rw [TauCeti.iteratedFDerivAlong_cons_apply]; congr 2; funext u
      simp [TauCeti.iteratedFDerivAlong_cons_apply]
    rw [hmul_fd.fderiv]
    simp only [Lc, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.id_apply,
      Complex.imCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul, fderiv_quadExpEC_apply, heqF]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination 16 * quadExpEC a z * (((a * z * d).im : ℂ) ^ 2) * F z * hI2
  rw [funLaplacian_apply, hdd 1, hdd Complex.I, funLaplacian_apply]
  have h1 : (a * z * 1).im = (a * z).im := by simp
  have h2 : (a * z * Complex.I).im = (a * z).re := by simp
  have h3 : (a * 1 * 1).im + (a * Complex.I * Complex.I).im = 0 := by simp
  have h4 : (a * z).im ^ 2 + (a * z).re ^ 2 = ‖a‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [add_comm, sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, norm_mul, mul_pow]
  rw [h1, h2]
  have h3c : ((a * 1 * 1).im : ℂ) + ((a * Complex.I * Complex.I).im : ℂ) = 0 := by exact_mod_cast h3
  have h4c : (((a * z).im : ℂ) ^ 2 + ((a * z).re : ℂ) ^ 2) = ((‖a‖ ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast h4
  linear_combination 4 * Complex.I * quadExpEC a z * F z * h3c -
    16 * quadExpEC a z * F z * h4c

/-- Laplacian–Fourier intertwining (Prop. B.8):
`Δ(E(a, ·) * 𝓕_bilin h) = E(a, ·) * 𝓕_bilin (D_1(a) h)`. -/
theorem laplacian_quadExpEC_mul_fourier (a : ℂ) (h : 𝓢(ℂ, ℂ)) :
    planarLaplacian (SchwartzMap.smulLeftCLM ℂ (quadExpEC a) (complexBilinFourierSchwartzC h)) =
      SchwartzMap.smulLeftCLM ℂ (quadExpEC a)
        (complexBilinFourierSchwartzC (twistedDiffOp1 a h)) := by
  ext z
  have hlap1 : ∀ φ : 𝓢(ℂ, ℂ), funLaplacian (φ : ℂ → ℂ) z = (planarLaplacian φ) z := fun φ =>
    congrFun (funLaplacian_iterate_schwartz 1 φ) z
  rw [← hlap1,
    show (SchwartzMap.smulLeftCLM ℂ (quadExpEC a) (complexBilinFourierSchwartzC h) : ℂ → ℂ) =
      fun u => quadExpEC a u * (complexBilinFourierSchwartzC h : ℂ → ℂ) u from funext fun u =>
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadExpEC a) _ u,
    funLaplacian_quadExpEC_mul a (F := (complexBilinFourierSchwartzC h : ℂ → ℂ))
      (complexBilinFourierSchwartzC h).smooth' z,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadExpEC a)]
  congr 1
  have htg_w1 : (fun w : ℂ => (4 * Complex.I) * ((w * (1 : ℂ)).im : ℂ)).HasTemperateGrowth := by
    fun_prop
  have htg_wI : (fun w : ℂ => (4 * Complex.I) * ((w * Complex.I).im : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hlapF : funLaplacian (complexBilinFourierSchwartzC h) z =
      complexBilinFourierSchwartzC
        ((-16 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun w : ℂ => ((‖w‖ ^ 2 : ℝ) : ℂ)) h) z := by
    rw [hlap1, planarLaplacian_def]; dsimp only; rw [add_apply]
    simp only [lineDerivOp_complexBilinFourierSchwartzC]
    rw [← add_apply, ← map_add]; congr 2; ext w
    simp only [add_apply, smul_apply, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply htg_w1, SchwartzMap.smulLeftCLM_apply_apply htg_wI,
      SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_normSq]
    simp only [mul_one, Complex.mul_I_im]
    have hns : ((w.im : ℂ) ^ 2 + (w.re : ℂ) ^ 2) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast (by rw [add_comm, sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm] :
        w.im ^ 2 + w.re ^ 2 = ‖w‖ ^ 2)
    linear_combination -16 * h w * hns + 16 * ((w.im : ℂ) ^ 2 + (w.re : ℂ) ^ 2) * h w * Complex.I_sq
  have hF_lap : complexBilinFourierSchwartzC (planarLaplacian h) z =
      (-16 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) * complexBilinFourierSchwartzC h z := by
    rw [planarLaplacian_def]; dsimp only
    rw [map_add, add_apply, complexBilinFourierSchwartzC_lineDerivOp,
      complexBilinFourierSchwartzC_lineDerivOp, complexBilinFourierSchwartzC_lineDerivOp,
      complexBilinFourierSchwartzC_lineDerivOp]
    simp only [one_mul, Complex.I_mul_im]
    have hns : ((z.im : ℂ) ^ 2 + (z.re : ℂ) ^ 2) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast (by rw [add_comm, sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm] :
        z.im ^ 2 + z.re ^ 2 = ‖z‖ ^ 2)
    linear_combination -16 * complexBilinFourierSchwartzC h z * hns +
      16 * ((z.im : ℂ) ^ 2 + (z.re : ℂ) ^ 2) * complexBilinFourierSchwartzC h z * Complex.I_sq
  let lin1 : ℂ → ℂ := fun w => ((a.re * w.im - a.im * w.re : ℝ) : ℂ)
  let lin2 : ℂ → ℂ := fun w => ((a.re * w.re + a.im * w.im : ℝ) : ℂ)
  have hmix : 8 * Complex.I * (((a * z).im : ℂ) * fderiv ℝ (complexBilinFourierSchwartzC h) z 1 +
      ((a * z).re : ℂ) * fderiv ℝ (complexBilinFourierSchwartzC h) z Complex.I) =
      complexBilinFourierSchwartzC ((-8 * Complex.I) •
        (SchwartzMap.smulLeftCLM ℂ lin1 (∂_{(1 : ℂ)} h) +
          SchwartzMap.smulLeftCLM ℂ lin2 (∂_{Complex.I} h))) z := by
    have hfd1 : fderiv ℝ (complexBilinFourierSchwartzC h) z 1 =
        (∂_{(1 : ℂ)} (complexBilinFourierSchwartzC h)) z := rfl
    have hfdI : fderiv ℝ (complexBilinFourierSchwartzC h) z Complex.I =
        (∂_{Complex.I} (complexBilinFourierSchwartzC h)) z := rfl
    rw [hfd1, hfdI, lineDerivOp_complexBilinFourierSchwartzC,
      lineDerivOp_complexBilinFourierSchwartzC]
    have hstep : ∀ (d m : ℂ),
        ((d * z).im : ℂ) * complexBilinFourierSchwartzC
            (SchwartzMap.smulLeftCLM ℂ (fun w : ℂ => (4 * Complex.I) * ((w * m).im : ℂ)) h) z =
          complexBilinFourierSchwartzC
            (SchwartzMap.smulLeftCLM ℂ (fun _ : ℂ => -((d * m).im : ℂ)) h +
              SchwartzMap.smulLeftCLM ℂ
                (fun w : ℂ => -((w * m).im : ℂ)) (∂_{d} h)) z := fun d m => by
      have htg1 : (fun w : ℂ => (4 * Complex.I) * ((w * m).im : ℂ)).HasTemperateGrowth := by
        fun_prop
      have htg2 : (fun _ : ℂ => -((d * m).im : ℂ)).HasTemperateGrowth := by fun_prop
      have htg3 : (fun w : ℂ => -((w * m).im : ℂ)).HasTemperateGrowth := by fun_prop
      have hderiv : (Complex.I / 4) • ∂_{d} (SchwartzMap.smulLeftCLM ℂ
            (fun w : ℂ => (4 * Complex.I) * ((w * m).im : ℂ)) h) =
          SchwartzMap.smulLeftCLM ℂ (fun _ : ℂ => -((d * m).im : ℂ)) h +
            SchwartzMap.smulLeftCLM ℂ (fun w : ℂ => -((w * m).im : ℂ)) (∂_{d} h) := by
        ext w
        let Lm : ℂ →L[ℝ] ℂ := (4 * Complex.I) • (Complex.ofRealCLM.comp (Complex.imCLM.comp
          ((m • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)))
        have hLm : (fun u : ℂ => (4 * Complex.I) * ((u * m).im : ℂ)) = ⇑Lm := funext fun u => by
          simp only [Lm, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.id_apply,
            Complex.imCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul, mul_comm u m]
        have hg_eq : ⇑(SchwartzMap.smulLeftCLM ℂ
              (fun u : ℂ => (4 * Complex.I) * ((u * m).im : ℂ)) h) =
            (⇑Lm) * (⇑h) := funext fun u => by
          rw [SchwartzMap.smulLeftCLM_apply_apply htg1 h u, Pi.mul_apply, ← hLm]; rfl
        have hh_fd : HasFDerivAt (⇑h) (fderiv ℝ (⇑h) w) w :=
          (h.smooth'.differentiable (by simp) w).hasFDerivAt
        rw [smul_apply, smul_eq_mul, add_apply, SchwartzMap.smulLeftCLM_apply_apply htg2 h w,
          SchwartzMap.smulLeftCLM_apply_apply htg3 (∂_{d} h) w]
        change (Complex.I / 4) * fderiv ℝ ⇑(SchwartzMap.smulLeftCLM ℂ _ h) w d = _
        rw [hg_eq, (Lm.hasFDerivAt.mul hh_fd).fderiv, add_apply, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul]
        simp only [Lm, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.id_apply,
          Complex.imCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul]
        change _ = -((d * m).im : ℂ) * h w + -((w * m).im : ℂ) * fderiv ℝ (⇑h) w d
        rw [mul_comm m d, mul_comm m w]
        linear_combination
          (((d * m).im : ℂ) * h w + ((w * m).im : ℂ) * fderiv ℝ (⇑h) w d) * Complex.I_sq
      rw [← hderiv, map_smul, smul_apply, smul_eq_mul, complexBilinFourierSchwartzC_lineDerivOp]
      linear_combination (((d * z).im : ℂ) * complexBilinFourierSchwartzC
        (SchwartzMap.smulLeftCLM ℂ (fun w : ℂ => (4 * Complex.I) * ((w * m).im : ℂ)) h) z) *
          Complex.I_sq
    have hre_az : ((a * z).re : ℂ) = (a.re : ℂ) * ((Complex.I * z).im : ℂ) -
        (a.im : ℂ) * (((1 : ℂ) * z).im : ℂ) := by simp [Complex.mul_re]
    have him_az : ((a * z).im : ℂ) = (a.re : ℂ) * (((1 : ℂ) * z).im : ℂ) +
        (a.im : ℂ) * ((Complex.I * z).im : ℂ) := by simp [Complex.mul_im]
    rw [hre_az, him_az]
    let F1 : ℂ := complexBilinFourierSchwartzC
      (SchwartzMap.smulLeftCLM ℂ (fun w : ℂ => (4 * Complex.I) * ((w * 1).im : ℂ)) h) z
    let FI : ℂ := complexBilinFourierSchwartzC
      (SchwartzMap.smulLeftCLM ℂ (fun w : ℂ => (4 * Complex.I) * ((w * Complex.I).im : ℂ)) h) z
    have hexp : 8 * Complex.I *
          (((a.re : ℂ) * ((1 * z).im : ℂ) + (a.im : ℂ) * ((Complex.I * z).im : ℂ)) * F1 +
            ((a.re : ℂ) * ((Complex.I * z).im : ℂ) - (a.im : ℂ) * ((1 * z).im : ℂ)) * FI) =
        (8 * Complex.I * (a.re : ℂ)) * (((1 * z).im : ℂ) * F1) +
        (8 * Complex.I * (a.im : ℂ)) * (((Complex.I * z).im : ℂ) * F1) +
        (8 * Complex.I * (a.re : ℂ)) * (((Complex.I * z).im : ℂ) * FI) -
        (8 * Complex.I * (a.im : ℂ)) * (((1 * z).im : ℂ) * FI) := by ring
    change 8 * Complex.I *
      (((a.re : ℂ) * ((1 * z).im : ℂ) + (a.im : ℂ) * ((Complex.I * z).im : ℂ)) * F1 +
        ((a.re : ℂ) * ((Complex.I * z).im : ℂ) - (a.im : ℂ) * ((1 * z).im : ℂ)) * FI) = _
    rw [hexp]
    dsimp only [F1, FI]
    rw [hstep 1 1, hstep Complex.I 1, hstep Complex.I Complex.I, hstep 1 Complex.I]
    have hcomb : ∀ (c₁ c₂ c₃ c₄ : ℂ) (φ₁ φ₂ φ₃ φ₄ : 𝓢(ℂ, ℂ)),
        c₁ * complexBilinFourierSchwartzC φ₁ z + c₂ * complexBilinFourierSchwartzC φ₂ z +
          c₃ * complexBilinFourierSchwartzC φ₃ z - c₄ * complexBilinFourierSchwartzC φ₄ z =
        complexBilinFourierSchwartzC (c₁ • φ₁ + c₂ • φ₂ + c₃ • φ₃ - c₄ • φ₄) z := by
      intros; simp [map_add, map_sub, map_smul]
    rw [hcomb]; congr 2; ext w
    have htg_w1 : (fun w : ℂ => -((w * 1).im : ℂ)).HasTemperateGrowth := by fun_prop
    have htg_wI : (fun w : ℂ => -((w * Complex.I).im : ℂ)).HasTemperateGrowth := by fun_prop
    have htg_c : ∀ c : ℂ, (fun _ : ℂ => c).HasTemperateGrowth := fun _ => by fun_prop
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, lin1, lin2,
      SchwartzMap.smulLeftCLM_apply_apply htg_w1, SchwartzMap.smulLeftCLM_apply_apply htg_wI,
      SchwartzMap.smulLeftCLM_apply_apply (htg_c _),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_lin1 a),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_lin2 a)]
    simp only [mul_one, Complex.mul_I_im, Complex.I_im, Complex.one_im, Complex.one_re,
      Complex.I_mul_I, Complex.neg_im, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    push_cast; ring
  have htw_eq : twistedDiffOp1 a h =
      ((‖a‖ ^ 2 : ℝ) : ℂ) • planarLaplacian h +
        (-8 * Complex.I) •
          (SchwartzMap.smulLeftCLM ℂ lin1 (∂_{(1 : ℂ)} h) +
            SchwartzMap.smulLeftCLM ℂ lin2 (∂_{Complex.I} h)) +
        (-16 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun w : ℂ => ((‖w‖ ^ 2 : ℝ) : ℂ)) h := by
    ext w; rw [twistedDiffOp1_apply]
    simp only [add_apply, smul_apply, smul_eq_mul, lin1, lin2,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_lin1 a),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_lin2 a),
      SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_normSq]; ring
  rw [htw_eq, map_add, map_add, map_smul, add_apply, add_apply, smul_apply, smul_eq_mul,
    hF_lap, ← hmix, ← hlapF]; push_cast; ring

private lemma rieszDistC_iterate_step (s : ℂ) (m : ℕ) (f : 𝓢(ℂ, ℂ)) :
    rieszDistC s f =
      rieszShiftCoeff s m * rieszDistC (s + 2 * (m : ℂ)) (planarLaplacian^[m] f) := by
  induction m generalizing s f with
  | zero => simp
  | succ m ih =>
    rw [rieszDistC_step, ih (s + 2) (planarLaplacian f), rieszShiftCoeff_succ, mul_assoc,
      Function.iterate_succ_apply,
      show s + 2 + 2 * (m : ℂ) = s + 2 * ((m + 1 : ℕ) : ℂ) by push_cast; ring]

private lemma laplacian_iterate_quadExpEC_mul_fourier (a : ℂ) (m : ℕ) (h : 𝓢(ℂ, ℂ)) :
    planarLaplacian^[m] (SchwartzMap.smulLeftCLM ℂ (quadExpEC a) (complexBilinFourierSchwartzC h)) =
      SchwartzMap.smulLeftCLM ℂ (quadExpEC a)
        (complexBilinFourierSchwartzC ((twistedDiffOp1 a)^[m] h)) := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      laplacian_quadExpEC_mul_fourier, ih]

private lemma hasTemperateGrowth_fderiv_apply {g : ℂ → ℂ} (hg : g.HasTemperateGrowth) (d : ℂ) :
    (fun w => fderiv ℝ g w d).HasTemperateGrowth :=
  (ContinuousLinearMap.apply ℝ ℂ d).hasTemperateGrowth.comp hg.fderiv

private lemma hasTemperateGrowth_funLaplacian {g : ℂ → ℂ} (hg : g.HasTemperateGrowth) :
    (funLaplacian g).HasTemperateGrowth := by
  have hdd : ∀ d : ℂ, TauCeti.iteratedFDerivAlong ℝ [d, d] g =
      fun w => fderiv ℝ (fun u => fderiv ℝ g u d) w d := fun d => funext fun w => by
    rw [TauCeti.iteratedFDerivAlong_cons_apply]
    congr 2; funext u; simp [TauCeti.iteratedFDerivAlong_cons_apply]
  have heq : funLaplacian g =
      (fun w => fderiv ℝ (fun u => fderiv ℝ g u 1) w 1) +
        (fun w => fderiv ℝ (fun u => fderiv ℝ g u Complex.I) w Complex.I) :=
    funext fun w => by rw [funLaplacian_apply, hdd 1, hdd Complex.I]; rfl
  rw [heq]
  exact (hasTemperateGrowth_fderiv_apply (hasTemperateGrowth_fderiv_apply hg 1) 1).add
    (hasTemperateGrowth_fderiv_apply (hasTemperateGrowth_fderiv_apply hg Complex.I) Complex.I)

private lemma hasTemperateGrowth_twistedDualDiffOp1 (a : ℂ) {g : ℂ → ℂ}
    (hg : g.HasTemperateGrowth) : (twistedDualDiffOp1 a g).HasTemperateGrowth :=
  (((Function.HasTemperateGrowth.const (((‖a‖ ^ 2 : ℝ) : ℂ))).mul
      (hasTemperateGrowth_funLaplacian hg)).add
    ((Function.HasTemperateGrowth.const (8 * Complex.I)).mul
      (((hasTemperateGrowth_lin1 a).mul (hasTemperateGrowth_fderiv_apply hg 1)).add
        ((hasTemperateGrowth_lin2 a).mul (hasTemperateGrowth_fderiv_apply hg Complex.I))))).sub
    (((Function.HasTemperateGrowth.const (16 : ℂ)).mul hasTemperateGrowth_normSq).mul hg)

private lemma hasTemperateGrowth_twistedDualDiffOp (a : ℂ) (m : ℕ) {g : ℂ → ℂ}
    (hg : g.HasTemperateGrowth) : (twistedDualDiffOp a m g).HasTemperateGrowth := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    rw [twistedDualDiffOp, Function.iterate_succ_apply']
    exact hasTemperateGrowth_twistedDualDiffOp1 a ih

private lemma norm_iteratedFDeriv_le_sum_basis (n : ℕ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (y : ℂ) :
    ‖iteratedFDeriv ℝ n f y‖ ≤
      ∑ σ : Fin n → Bool,
        ‖TauCeti.iteratedFDerivAlong ℝ
          (List.ofFn fun i : Fin n => if σ i then (1 : ℂ) else Complex.I) f y‖ := by
  let L := iteratedFDeriv ℝ n f y
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun w => ?_
  have hw : w = fun i => ∑ b : Bool, (if b then (w i).re else (w i).im) •
      (if b then (1 : ℂ) else Complex.I) := funext fun i => by
    simp [Complex.re_add_im]
  have hmap : L w = ∑ σ : Fin n → Bool,
      (∏ i : Fin n, if σ i then (w i).re else (w i).im) •
        L (fun i => if σ i then (1 : ℂ) else Complex.I) := by
    conv_lhs => rw [hw]
    rw [L.map_sum_finset]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [L.map_smul_univ]
  rw [hmap]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
  have hprod : (∏ i : Fin n, |if σ i then (w i).re else (w i).im|) ≤ ∏ i : Fin n, ‖w i‖ := by
    have hle : ∀ i : Fin n, |if σ i then (w i).re else (w i).im| ≤ ‖w i‖ := fun i => by
      cases σ i <;> simp [Complex.abs_re_le_norm, Complex.abs_im_le_norm]
    have : ∀ s : Finset (Fin n),
        (∏ i ∈ s, |if σ i then (w i).re else (w i).im|) ≤ ∏ i ∈ s, ‖w i‖ := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hle a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _)
    exact this Finset.univ
  have heq : ‖L (fun i => if σ i then (1 : ℂ) else Complex.I)‖ =
      ‖TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i : Fin n => if σ i then (1 : ℂ) else Complex.I)
        f y‖ := by
    rw [iteratedFDerivAlong_eq_iteratedFDeriv_of_contDiffAt _ (hf.contDiffAt.of_le (by simp))]
    have hL : ∀ (m : ℕ) (h : m = n) (u : Fin m → ℂ),
        (∀ i, u i = if σ (Fin.cast h i) then (1 : ℂ) else Complex.I) →
        ‖iteratedFDeriv ℝ m f y u‖ = ‖L (fun i => if σ i then 1 else Complex.I)‖ := by
      rintro _ rfl u hu; congr 2; funext i; exact hu i
    exact (hL _ (by simp) _ fun i => by simp; rfl).symm
  rw [← heq, mul_comm]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

private lemma hasTemperateGrowth_twistedKernelRepPos1D {a s : ℂ} (ha : a ≠ 0) (hs_re : 0 < s.re)
    (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) : (twistedKernelRepPos1D a s).HasTemperateGrowth := by
  refine ⟨propDefineg_smooth_y_1D hs_re hs, fun n => ?_⟩
  have hterm : ∀ σ : Fin n → Bool, ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ y : ℂ,
      ‖TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i : Fin n => if σ i then (1 : ℂ) else Complex.I)
        (twistedKernelRepPos1D a s) y‖ ≤ C * (1 + ‖y‖) ^ N := fun σ => by
    obtain ⟨_, C, N, hC0, hC⟩ := twistedKernelRepPos1D_deriv_a_reg_and_polyGrowth (k := 0)
      ha hs_re hs (List.ofFn fun i : Fin n => if σ i then (1 : ℂ) else Complex.I)
      (by simpa using hs_re)
    exact ⟨C, N, hC0, fun y => by
      simpa [norm_iteratedFDeriv_zero] using
        hC a (Metric.mem_ball_self (half_pos (norm_pos_iff.mpr ha))) 0 le_rfl y⟩
  choose C N hC0 hC using hterm
  refine ⟨Finset.univ.sup N, ∑ σ : Fin n → Bool, C σ, fun y => ?_⟩
  refine (norm_iteratedFDeriv_le_sum_basis n (propDefineg_smooth_y_1D hs_re hs) y).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ => (hC σ y).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [norm_nonneg y]) (Finset.le_sup (f := N) (Finset.mem_univ σ)))
    (hC0 σ))

private lemma integrable_tg_mul_schwartz {g : ℂ → ℂ} (hg : g.HasTemperateGrowth) (h : 𝓢(ℂ, ℂ)) :
    Integrable (fun y : ℂ => g y * h y) volume := by
  obtain ⟨N, C, hC⟩ := hg.2 0
  exact integrable_poly_mul_schwartz (C := max C 0) (N := N) hg.1.continuous.aestronglyMeasurable
    (fun y => by
      have := hC y; simp only [norm_iteratedFDeriv_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) h

private lemma integral_mul_lineDeriv_of_tg {g : ℂ → ℂ} (hg : g.HasTemperateGrowth) (d : ℂ)
    (h : 𝓢(ℂ, ℂ)) :
    ∫ y : ℂ, g y * (∂_{d} h) y = -(∫ y : ℂ, fderiv ℝ g y d * h y) := by
  let gh : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ g h
  have hzero : ∫ y : ℂ, (∂_{d} gh) y = 0 := by
    have h0 := complexBilinFourierSchwartzC_lineDerivOp gh d 0
    rw [complexBilinFourierSchwartzC_zero_apply] at h0
    simpa [mul_zero] using h0
  have hgh_eq : (⇑gh : ℂ → ℂ) = g * ⇑h :=
    funext fun u => SchwartzMap.smulLeftCLM_apply_apply hg h u
  have hderiv : ∀ y : ℂ, (∂_{d} gh) y = fderiv ℝ g y d * h y + g y * (∂_{d} h) y := fun y => by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hgh_eq]
    have hg_fd : HasFDerivAt g (fderiv ℝ g y) y := (hg.1.differentiable (by simp) y).hasFDerivAt
    have hh_fd : HasFDerivAt (⇑h) (fderiv ℝ (⇑h) y) y :=
      (h.smooth'.differentiable (by simp) y).hasFDerivAt
    have hmul := (hg_fd.mul hh_fd).fderiv
    have hev := congrArg (fun L : ℂ →L[ℝ] ℂ => L d) hmul
    simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_comm, add_comm] using hev
  have hsum0 : (∫ y : ℂ, fderiv ℝ g y d * h y) + ∫ y : ℂ, g y * (∂_{d} h) y = 0 := by
    rw [← integral_add (integrable_tg_mul_schwartz (hasTemperateGrowth_fderiv_apply hg d) h)
      (integrable_tg_mul_schwartz hg (∂_{d} h))]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun y => (hderiv y).symm)).trans hzero
  exact eq_neg_of_add_eq_zero_right hsum0

/-- Integration by parts for `twistedDiffOp1` / `twistedDualDiffOp` (Prop. B.8). -/
theorem integral_twistedDualDiffOp_mul (a : ℂ) (m : ℕ) {g : ℂ → ℂ} (hg : g.HasTemperateGrowth)
    (h : 𝓢(ℂ, ℂ)) :
    ∫ y : ℂ, g y * ((twistedDiffOp1 a)^[m] h) y =
      ∫ y : ℂ, twistedDualDiffOp a m g y * h y := by
  have h1 : ∀ {f : ℂ → ℂ}, f.HasTemperateGrowth → ∀ φ : 𝓢(ℂ, ℂ),
      ∫ y : ℂ, f y * twistedDiffOp1 a φ y = ∫ y : ℂ, twistedDualDiffOp1 a f y * φ y := by
    intro f hf φ
    have hlap_ibp : ∀ d : ℂ, ∫ y : ℂ, f y * (∂_{d} (∂_{d} φ)) y =
        ∫ y : ℂ, fderiv ℝ (fun u => fderiv ℝ f u d) y d * φ y := fun d => by
      rw [integral_mul_lineDeriv_of_tg hf d (∂_{d} φ),
        integral_mul_lineDeriv_of_tg (hasTemperateGrowth_fderiv_apply hf d) d φ, neg_neg]
    have hlap : ∫ y : ℂ, f y * planarLaplacian φ y = ∫ y : ℂ, funLaplacian f y * φ y := by
      have heq : (fun y => f y * planarLaplacian φ y) =
          fun y => f y * (∂_{(1 : ℂ)} (∂_{(1 : ℂ)} φ)) y +
            f y * (∂_{Complex.I} (∂_{Complex.I} φ)) y := funext fun y => by
        rw [planarLaplacian_def]; dsimp only; rw [add_apply]; ring
      have heq2 : (fun y => funLaplacian f y * φ y) =
          fun y => fderiv ℝ (fun u => fderiv ℝ f u 1) y 1 * φ y +
            fderiv ℝ (fun u => fderiv ℝ f u Complex.I) y Complex.I * φ y := funext fun y => by
        have hdd : ∀ d : ℂ, TauCeti.iteratedFDerivAlong ℝ [d, d] f y =
            fderiv ℝ (fun u => fderiv ℝ f u d) y d := fun d => by
          rw [TauCeti.iteratedFDerivAlong_cons_apply]; congr 2; funext u
          simp [TauCeti.iteratedFDerivAlong_cons_apply]
        simp [funLaplacian_apply, hdd]; ring
      rw [heq, integral_add (integrable_tg_mul_schwartz hf _) (integrable_tg_mul_schwartz hf _),
        hlap_ibp 1, hlap_ibp Complex.I, heq2,
        integral_add (integrable_tg_mul_schwartz
          (hasTemperateGrowth_fderiv_apply (hasTemperateGrowth_fderiv_apply hf 1) 1) φ)
          (integrable_tg_mul_schwartz
            (hasTemperateGrowth_fderiv_apply
              (hasTemperateGrowth_fderiv_apply hf Complex.I) Complex.I) φ)]
    let v₁ : ℂ → ℂ := fun w => ((a.re * w.im - a.im * w.re : ℝ) : ℂ)
    let v₂ : ℂ → ℂ := fun w => ((a.re * w.re + a.im * w.im : ℝ) : ℂ)
    have hv1_fd : ∀ w : ℂ, fderiv ℝ v₁ w 1 = ((-a.im : ℝ) : ℂ) := fun w => by
      have hfd : HasFDerivAt v₁ (Complex.ofRealCLM.comp
          ((a.re • Complex.imCLM) - (a.im • Complex.reCLM))) w := by
        have : v₁ = Complex.ofRealCLM.comp ((a.re • Complex.imCLM) - (a.im • Complex.reCLM)) :=
          funext fun u => by simp [v₁]
        rw [this]; exact ContinuousLinearMap.hasFDerivAt _
      rw [hfd.fderiv]; simp
    have hv2_fd : ∀ w : ℂ, fderiv ℝ v₂ w Complex.I = ((a.im : ℝ) : ℂ) := fun w => by
      have hfd : HasFDerivAt v₂ (Complex.ofRealCLM.comp
          ((a.re • Complex.reCLM) + (a.im • Complex.imCLM))) w := by
        have : v₂ = Complex.ofRealCLM.comp ((a.re • Complex.reCLM) + (a.im • Complex.imCLM)) :=
          funext fun u => by simp [v₂]
        rw [this]; exact ContinuousLinearMap.hasFDerivAt _
      rw [hfd.fderiv]; simp
    have hdiv_ibp : ∫ y : ℂ, f y * (v₁ y * (∂_{(1 : ℂ)} φ) y + v₂ y * (∂_{Complex.I} φ) y) =
        -(∫ y : ℂ, (v₁ y * fderiv ℝ f y 1 + v₂ y * fderiv ℝ f y Complex.I) * φ y) := by
      have hsplit : (fun y => f y * (v₁ y * (∂_{(1 : ℂ)} φ) y + v₂ y * (∂_{Complex.I} φ) y)) =
          fun y => (v₁ * f) y * (∂_{(1 : ℂ)} φ) y + (v₂ * f) y * (∂_{Complex.I} φ) y :=
        funext fun y => by simp only [Pi.mul_apply]; ring
      rw [hsplit, integral_add (integrable_tg_mul_schwartz ((hasTemperateGrowth_lin1 a).mul hf) _)
          (integrable_tg_mul_schwartz ((hasTemperateGrowth_lin2 a).mul hf) _),
        integral_mul_lineDeriv_of_tg ((hasTemperateGrowth_lin1 a).mul hf) 1 φ,
        integral_mul_lineDeriv_of_tg ((hasTemperateGrowth_lin2 a).mul hf) Complex.I φ,
        ← neg_add, ← integral_add
          (integrable_tg_mul_schwartz
            (hasTemperateGrowth_fderiv_apply ((hasTemperateGrowth_lin1 a).mul hf) 1) φ)
          (integrable_tg_mul_schwartz
            (hasTemperateGrowth_fderiv_apply ((hasTemperateGrowth_lin2 a).mul hf) Complex.I) φ)]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have hfd1 : fderiv ℝ (v₁ * f) y 1 =
          ((-a.im : ℝ) : ℂ) * f y + v₁ y * fderiv ℝ f y 1 := by
        have h := ((hasTemperateGrowth_lin1 a).1.differentiable (by simp) y).hasFDerivAt.mul
          (hf.1.differentiable (by simp) y).hasFDerivAt
        rw [h.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        change v₁ y * fderiv ℝ f y 1 + f y * fderiv ℝ v₁ y 1 = _
        rw [hv1_fd]; ring
      have hfd2 : fderiv ℝ (v₂ * f) y Complex.I =
          ((a.im : ℝ) : ℂ) * f y + v₂ y * fderiv ℝ f y Complex.I := by
        have h := ((hasTemperateGrowth_lin2 a).1.differentiable (by simp) y).hasFDerivAt.mul
          (hf.1.differentiable (by simp) y).hasFDerivAt
        rw [h.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        change v₂ y * fderiv ℝ f y Complex.I + f y * fderiv ℝ v₂ y Complex.I = _
        rw [hv2_fd]; ring
      dsimp only; rw [hfd1, hfd2]; push_cast; ring
    have hsplit_all : (fun y => f y * twistedDiffOp1 a φ y) =
        fun y => (((‖a‖ ^ 2 : ℝ) : ℂ) * (f y * planarLaplacian φ y) -
          (8 * Complex.I) * (f y * (v₁ y * (∂_{(1 : ℂ)} φ) y + v₂ y * (∂_{Complex.I} φ) y))) -
          (16 : ℂ) * ((((‖y‖ ^ 2 : ℝ) : ℂ) * f y) * φ y) := funext fun y => by
      rw [twistedDiffOp1_apply]; dsimp only [v₁, v₂]; ring
    have hi1 : Integrable (fun y => ((‖a‖ ^ 2 : ℝ) : ℂ) * (f y * planarLaplacian φ y)) volume :=
      (integrable_tg_mul_schwartz hf (planarLaplacian φ)).const_mul _
    have hi2 : Integrable (fun y => (8 * Complex.I) *
        (f y * (v₁ y * (∂_{(1 : ℂ)} φ) y + v₂ y * (∂_{Complex.I} φ) y))) volume := by
      have h :=
        ((integrable_tg_mul_schwartz ((hasTemperateGrowth_lin1 a).mul hf) (∂_{(1 : ℂ)} φ)).add
          (integrable_tg_mul_schwartz
            ((hasTemperateGrowth_lin2 a).mul hf) (∂_{Complex.I} φ))).const_mul (8 * Complex.I)
      exact h.congr (Filter.Eventually.of_forall fun y => by
        dsimp only [Pi.add_apply, Pi.mul_apply, v₁, v₂]; ring)
    have hi3 : Integrable (fun y => (16 : ℂ) * ((((‖y‖ ^ 2 : ℝ) : ℂ) * f y) * φ y)) volume :=
      (integrable_tg_mul_schwartz (hasTemperateGrowth_normSq.mul hf) φ).const_mul _
    have hi12 : Integrable (fun y => ((‖a‖ ^ 2 : ℝ) : ℂ) * (f y * planarLaplacian φ y) -
        (8 * Complex.I) * (f y * (v₁ y * (∂_{(1 : ℂ)} φ) y + v₂ y * (∂_{Complex.I} φ) y))) volume :=
      hi1.sub hi2
    rw [hsplit_all, integral_sub hi12 hi3, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, hlap, hdiv_ibp]
    have hj1 : Integrable (fun y => ((‖a‖ ^ 2 : ℝ) : ℂ) * (funLaplacian f y * φ y)) volume :=
      (integrable_tg_mul_schwartz (hasTemperateGrowth_funLaplacian hf) φ).const_mul _
    have hj2 : Integrable (fun y => (8 * Complex.I) *
        ((v₁ y * fderiv ℝ f y 1 + v₂ y * fderiv ℝ f y Complex.I) * φ y)) volume := by
      have h := ((integrable_tg_mul_schwartz
          ((hasTemperateGrowth_lin1 a).mul (hasTemperateGrowth_fderiv_apply hf 1)) φ).add
        (integrable_tg_mul_schwartz
          ((hasTemperateGrowth_lin2 a).mul (hasTemperateGrowth_fderiv_apply hf Complex.I)) φ)
        ).const_mul (8 * Complex.I)
      exact h.congr (Filter.Eventually.of_forall fun y => by
        dsimp only [Pi.add_apply, Pi.mul_apply, v₁, v₂]; ring)
    have hj12 : Integrable (fun y => ((‖a‖ ^ 2 : ℝ) : ℂ) * (funLaplacian f y * φ y) +
        (8 * Complex.I) * ((v₁ y * fderiv ℝ f y 1 + v₂ y * fderiv ℝ f y Complex.I) * φ y)) volume :=
      hj1.add hj2
    rw [mul_neg, sub_neg_eq_add, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hj1 hj2, ← integral_sub hj12 hi3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [twistedDualDiffOp1, v₁, v₂]; ring
  induction m generalizing g h with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', h1 hg, ih (hasTemperateGrowth_twistedDualDiffOp1 a hg)]
    simp only [twistedDualDiffOp, Function.iterate_succ_apply]

/-- Explicit `m`-step representative for Proposition B.8 in 1D. -/
noncomputable def twistedKernelRep1DWith (a s : ℂ) (m : ℕ) (y : ℂ) : ℂ :=
  rieszShiftCoeff s m * (((Real.pi / 2 : ℝ) * ‖a‖ : ℝ) : ℂ)⁻¹ *
    rieszFourierConstBilin (s + 2 * (m : ℂ)) *
    twistedDualDiffOp a m (twistedKernelRepPos1D a (s + 2 * (m : ℂ))) y

/-- Canonical smooth representative `g(a, s, y)` of
`complexBilinFourierDistC (twistedQuadDistC a s)` for `a ≠ 0` and all `s ∈ ℂ \ 2ℤ`
(Proposition B.8 in 1D). -/
noncomputable def twistedKernelRep1D (a s y : ℂ) : ℂ :=
  twistedKernelRep1DWith a s (Nat.floor (max (-s.re / 2) 0) + 1) y

private lemma propB8_fourier_1D_any_m {a s : ℂ} (ha : a ≠ 0) (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ))
    {m : ℕ} (hm : 0 < s.re + 2 * (m : ℝ)) :
    IsRepresentedBy (complexBilinFourierDistC (twistedQuadDistC a s))
      (twistedKernelRep1DWith a s m) := by
  have hs_m_re : 0 < (s + 2 * (m : ℂ)).re := by simpa using hm
  have hs_m : ∀ k : ℤ, s + 2 * (m : ℂ) ≠ 2 * (k : ℂ) := fun k hk =>
    hs (k - (m : ℤ)) (by push_cast; linear_combination hk)
  have hg_tg : (twistedKernelRepPos1D a (s + 2 * (m : ℂ))).HasTemperateGrowth :=
    hasTemperateGrowth_twistedKernelRepPos1D ha hs_m_re hs_m
  have hrep_tg : (twistedKernelRep1DWith a s m).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_twistedDualDiffOp a m hg_tg)
  rw [isRepresentedBy_iff]
  refine ⟨hrep_tg.1.continuous.locallyIntegrable, fun h =>
    ⟨integrable_tg_mul_schwartz hrep_tg h, ?_⟩⟩
  rw [complexBilinFourierDistC_apply, twistedQuadDistC_apply, rieszDistC_iterate_step s m,
    laplacian_iterate_quadExpEC_mul_fourier, ← twistedQuadDistC_apply,
    ← complexBilinFourierDistC_apply,
    (propDefineg_fourier_1D ha hs_m_re hs_m).apply_eq ((twistedDiffOp1 a)^[m] h)]
  have hpull : (∫ y : ℂ, (((Real.pi / 2 : ℝ) * ‖a‖ : ℝ) : ℂ)⁻¹ *
      rieszFourierConstBilin (s + 2 * (m : ℂ)) *
      twistedKernelRepPos1D a (s + 2 * (m : ℂ)) y * ((twistedDiffOp1 a)^[m] h) y) =
      (((Real.pi / 2 : ℝ) * ‖a‖ : ℝ) : ℂ)⁻¹ * rieszFourierConstBilin (s + 2 * (m : ℂ)) *
        ∫ y : ℂ, twistedKernelRepPos1D a (s + 2 * (m : ℂ)) y * ((twistedDiffOp1 a)^[m] h) y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; ring)
  rw [hpull, integral_twistedDualDiffOp_mul a m hg_tg h, ← mul_assoc, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    dsimp only [twistedKernelRep1DWith]; ring)

/-- Proposition B.8, Fourier representation in 1D: for `a ≠ 0` and `s ∈ ℂ \ 2ℤ`,
`complexBilinFourierDistC (twistedQuadDistC a s)` is represented by `twistedKernelRep1D a s`. -/
theorem propB8_fourier_1D {a s : ℂ} (ha : a ≠ 0) (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    IsRepresentedBy (complexBilinFourierDistC (twistedQuadDistC a s)) (twistedKernelRep1D a s) :=
  propB8_fourier_1D_any_m ha hs <| by
    have h1 := Nat.lt_floor_add_one (max (-s.re / 2) 0)
    have h2 : -s.re / 2 ≤ max (-s.re / 2) 0 := le_max_left _ _
    push_cast; linarith

/-- Independence of `m` in Proposition B.8: for any `m : ℕ` with `0 < s.re + 2 * m`,
`twistedKernelRep1D a s y = twistedKernelRep1DWith a s m y`. -/
theorem twistedKernelRep1D_eq_any_m {a s : ℂ} (ha : a ≠ 0) (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ))
    {m : ℕ} (hm : 0 < s.re + 2 * (m : ℝ)) (y : ℂ) :
    twistedKernelRep1D a s y = twistedKernelRep1DWith a s m y := by
  have hcont : ∀ k : ℕ, 0 < s.re + 2 * (k : ℝ) → Continuous (twistedKernelRep1DWith a s k) :=
    fun k hk => by
      have hsk : ∀ j : ℤ, s + 2 * (k : ℂ) ≠ 2 * (j : ℂ) := fun j hj =>
        hs (j - (k : ℤ)) (by push_cast; linear_combination hj)
      exact ((Function.HasTemperateGrowth.const _).mul
        (hasTemperateGrowth_twistedDualDiffOp a k
          (hasTemperateGrowth_twistedKernelRepPos1D ha (by simpa using hk) hsk))).1.continuous
  have hm0 : 0 < s.re + 2 * ((Nat.floor (max (-s.re / 2) 0) + 1 : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one (max (-s.re / 2) 0)
    have h2 : -s.re / 2 ≤ max (-s.re / 2) 0 := le_max_left _ _
    push_cast; linarith
  exact (propB8_fourier_1D ha hs).eq_at_of_continuousAt (propB8_fourier_1D_any_m ha hs hm)
    (hcont _ hm0).continuousAt (hcont m hm).continuousAt

/-- Proposition B.8, smoothness in `y : ℂ` (for fixed `a ≠ 0`, `s ∈ ℂ \ 2ℤ`). -/
theorem propB8_smooth_y_1D {a s : ℂ} (ha : a ≠ 0) (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    ContDiff ℝ ∞ (fun y : ℂ => twistedKernelRep1D a s y) := by
  let m : ℕ := Nat.floor (max (-s.re / 2) 0) + 1
  have hm0 : 0 < s.re + 2 * (m : ℝ) := by
    have h1 := Nat.lt_floor_add_one (max (-s.re / 2) 0)
    have h2 : -s.re / 2 ≤ max (-s.re / 2) 0 := le_max_left _ _
    dsimp [m]; push_cast; linarith
  have hsm : ∀ j : ℤ, s + 2 * (m : ℂ) ≠ 2 * (j : ℂ) := fun j hj =>
    hs (j - (m : ℤ)) (by push_cast; linear_combination hj)
  exact ((Function.HasTemperateGrowth.const _).mul
    (hasTemperateGrowth_twistedDualDiffOp a m
      (hasTemperateGrowth_twistedKernelRepPos1D ha (by simpa using hm0) hsm))).1

/-- Proposition B.8, polynomial growth in `y : ℂ` (for fixed `a ≠ 0`, `s ∈ ℂ \ 2ℤ`). -/
theorem propB8_polyGrowth_1D {a s : ℂ} (ha : a ≠ 0) (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ y : ℂ, ‖twistedKernelRep1D a s y‖ ≤ C * (1 + ‖y‖) ^ N := by
  let m : ℕ := Nat.floor (max (-s.re / 2) 0) + 1
  have hm0 : 0 < s.re + 2 * (m : ℝ) := by
    have h1 := Nat.lt_floor_add_one (max (-s.re / 2) 0)
    have h2 : -s.re / 2 ≤ max (-s.re / 2) 0 := le_max_left _ _
    dsimp [m]; push_cast; linarith
  have hsm : ∀ j : ℤ, s + 2 * (m : ℂ) ≠ 2 * (j : ℂ) := fun j hj =>
    hs (j - (m : ℤ)) (by push_cast; linear_combination hj)
  obtain ⟨N, C, hC⟩ := ((Function.HasTemperateGrowth.const _).mul
    (hasTemperateGrowth_twistedDualDiffOp a m
      (hasTemperateGrowth_twistedKernelRepPos1D ha (by simpa using hm0) hsm))).2 0
  refine ⟨max C 0, N, le_max_right _ _, fun y => ?_⟩
  have := hC y; simp only [norm_iteratedFDeriv_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma iteratedFDerivAlong_add (ds : List ℂ) {f g : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : ℂ) :
    TauCeti.iteratedFDerivAlong ℝ ds (fun w => f w + g w) y =
      TauCeti.iteratedFDerivAlong ℝ ds f y + TauCeti.iteratedFDerivAlong ℝ ds g y := by
  induction ds generalizing y with
  | nil => simp
  | cons e es ih =>
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
      TauCeti.iteratedFDerivAlong_cons_apply,
      show TauCeti.iteratedFDerivAlong ℝ es (fun w => f w + g w) =
        fun w => TauCeti.iteratedFDerivAlong ℝ es f w + TauCeti.iteratedFDerivAlong ℝ es g w from
          funext ih]
    have hf' : ContDiff ℝ ∞ (TauCeti.iteratedFDerivAlong ℝ es f) :=
      hf.iteratedFDerivAlong es (by simp)
    have hg' : ContDiff ℝ ∞ (TauCeti.iteratedFDerivAlong ℝ es g) :=
      hg.iteratedFDerivAlong es (by simp)
    have h1 := (hf'.differentiable (by simp) y).hasFDerivAt
    have h2 := (hg'.differentiable (by simp) y).hasFDerivAt
    change fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ es f +
      TauCeti.iteratedFDerivAlong ℝ es g) y e = _
    rw [(h1.add h2).fderiv]; simp

private lemma twistedDualDiffOp_eq_sum (m : ℕ) :
    ∃ L : List ((ℂ → ℂ) × (ℂ → ℂ) × List ℂ),
      (∀ t ∈ L, ContDiff ℝ ∞ t.1 ∧ t.2.1.HasTemperateGrowth) ∧
      ∀ (a : ℂ) {g : ℂ → ℂ}, ContDiff ℝ ∞ g → ∀ y : ℂ,
        twistedDualDiffOp a m g y =
          (L.map fun t => t.1 a * t.2.1 y * TauCeti.iteratedFDerivAlong ℝ t.2.2 g y).sum := by
  have hd_mul : ∀ {p q : ℂ → ℂ} (_ : ContDiff ℝ ∞ p) (_ : ContDiff ℝ ∞ q) (d w : ℂ),
      fderiv ℝ (fun u => p u * q u) w d =
        TauCeti.iteratedFDerivAlong ℝ [d] p w * q w + p w * fderiv ℝ q w d :=
    fun {p q} hp hq d w => by
    have h := (hp.differentiable (by simp) w).hasFDerivAt.mul
      (hq.differentiable (by simp) w).hasFDerivAt
    change fderiv ℝ (p * q) w d = _
    rw [h.fderiv]; simp [TauCeti.iteratedFDerivAlong_cons_apply]; ring
  have hdd_mul : ∀ {p q : ℂ → ℂ} (_ : ContDiff ℝ ∞ p) (_ : ContDiff ℝ ∞ q) (d w : ℂ),
      TauCeti.iteratedFDerivAlong ℝ [d, d] (fun u => p u * q u) w =
        TauCeti.iteratedFDerivAlong ℝ [d, d] p w * q w +
          2 * TauCeti.iteratedFDerivAlong ℝ [d] p w * fderiv ℝ q w d +
          p w * TauCeti.iteratedFDerivAlong ℝ [d, d] q w := fun {p q} hp hq d w => by
    rw [TauCeti.iteratedFDerivAlong_cons_apply,
      show TauCeti.iteratedFDerivAlong ℝ [d] (fun u => p u * q u) =
        fun u => TauCeti.iteratedFDerivAlong ℝ [d] p u * q u + p u * fderiv ℝ q u d from
          funext fun u => by rw [TauCeti.iteratedFDerivAlong_cons_apply,
            TauCeti.iteratedFDerivAlong_nil, hd_mul hp hq d u]]
    have hp1 : ContDiff ℝ ∞ (TauCeti.iteratedFDerivAlong ℝ [d] p) :=
      hp.iteratedFDerivAlong [d] (by simp)
    have hq1_aux : ContDiff ℝ ∞ (TauCeti.iteratedFDerivAlong ℝ [d] q) :=
      hq.iteratedFDerivAlong [d] (by simp)
    have hq1 : ContDiff ℝ ∞ (fun u => fderiv ℝ q u d) := by
      convert hq1_aux using 1; funext u; simp [TauCeti.iteratedFDerivAlong_cons_apply]
    have h1 := ((hp1.mul hq).differentiable (by simp) w).hasFDerivAt
    have h2 := ((hp.mul hq1).differentiable (by simp) w).hasFDerivAt
    change fderiv ℝ ((fun u => TauCeti.iteratedFDerivAlong ℝ [d] p u * q u) +
      (fun u => p u * fderiv ℝ q u d)) w d = _
    rw [(h1.add h2).fderiv, add_apply, hd_mul hp1 hq d w, hd_mul hp hq1 d w]
    simp only [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
    have heq : fderiv ℝ (fun u => fderiv ℝ q u d) w d =
        fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ [d] q) w d := by
      congr 2; funext u; simp [TauCeti.iteratedFDerivAlong_cons_apply]
    rw [heq]; ring
  have h1_add : ∀ (a : ℂ) {f₁ f₂ : ℂ → ℂ}, ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ → ∀ y : ℂ,
      twistedDualDiffOp1 a (fun w => f₁ w + f₂ w) y =
        twistedDualDiffOp1 a f₁ y + twistedDualDiffOp1 a f₂ y := fun a {f₁ f₂} hf₁ hf₂ y => by
    have hfd : ∀ d : ℂ, fderiv ℝ (fun w => f₁ w + f₂ w) y d =
        fderiv ℝ f₁ y d + fderiv ℝ f₂ y d := fun d => by
      change fderiv ℝ (f₁ + f₂) y d = _
      rw [((hf₁.differentiable (by simp) y).hasFDerivAt.add
        (hf₂.differentiable (by simp) y).hasFDerivAt).fderiv]; simp
    simp only [twistedDualDiffOp1, funLaplacian_apply, iteratedFDerivAlong_add [1, 1] hf₁ hf₂,
      iteratedFDerivAlong_add [Complex.I, Complex.I] hf₁ hf₂, hfd]; ring
  have h1_zero : ∀ (a y : ℂ), twistedDualDiffOp1 a (fun _ => 0) y = 0 := fun a y => by
    simp [twistedDualDiffOp1, funLaplacian_apply, TauCeti.iteratedFDerivAlong_cons_apply]
  have hlist_sm : ∀ (fs : List (ℂ → ℂ)), (∀ f ∈ fs, ContDiff ℝ ∞ f) →
      ContDiff ℝ ∞ (fun w => (fs.map fun f => f w).sum) := fun fs => by
    induction fs with
    | nil => intro _; exact contDiff_const
    | cons h hs ihs =>
      intro hfs
      exact (hfs h (by simp)).add (ihs fun k hk => hfs k (List.mem_cons_of_mem h hk))
  have h1_sum : ∀ (a : ℂ) (fs : List (ℂ → ℂ)), (∀ f ∈ fs, ContDiff ℝ ∞ f) → ∀ y : ℂ,
      twistedDualDiffOp1 a (fun w => (fs.map fun f => f w).sum) y =
        (fs.map fun f => twistedDualDiffOp1 a f y).sum := fun a fs => by
    induction fs with
    | nil => intro _ y; simpa using h1_zero a y
    | cons f fs ih =>
      intro hfs y
      simpa using (h1_add a (hfs f (by simp))
        (hlist_sm fs fun k hk => hfs k (List.mem_cons_of_mem f hk)) y).trans
        (congrArg _ (ih (fun k hk => hfs k (List.mem_cons_of_mem f hk)) y))
  have hre_tg : (fun z : ℂ => (z.re : ℂ)).HasTemperateGrowth := by fun_prop
  have him_tg : (fun z : ℂ => (z.im : ℂ)).HasTemperateGrowth := by fun_prop
  have hre : ContDiff ℝ ∞ (fun z : ℂ => (z.re : ℂ)) := hre_tg.1
  have him : ContDiff ℝ ∞ (fun z : ℂ => (z.im : ℂ)) := him_tg.1
  have htg_along : ∀ {p : ℂ → ℂ}, p.HasTemperateGrowth → ∀ ds : List ℂ,
      (TauCeti.iteratedFDerivAlong ℝ ds p).HasTemperateGrowth := fun {p} hp ds => by
    induction ds with
    | nil => simpa using hp
    | cons d ds ih =>
      have heq : TauCeti.iteratedFDerivAlong ℝ (d :: ds) p =
          fun w => fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ ds p) w d :=
        funext fun w => TauCeti.iteratedFDerivAlong_cons_apply d ds p w
      rw [heq]; exact hasTemperateGrowth_fderiv_apply ih d
  let step : (ℂ → ℂ) × (ℂ → ℂ) × List ℂ → List ((ℂ → ℂ) × (ℂ → ℂ) × List ℂ) := fun ⟨c, p, ds⟩ =>
    [ (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ) * c a, TauCeti.iteratedFDerivAlong ℝ [1, 1] p, ds),
      (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ) * c a,
        fun w => 2 * TauCeti.iteratedFDerivAlong ℝ [1] p w, 1 :: ds),
      (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ) * c a, p, 1 :: 1 :: ds),
      (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ) * c a,
        TauCeti.iteratedFDerivAlong ℝ [Complex.I, Complex.I] p, ds),
      (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ) * c a,
        fun w => 2 * TauCeti.iteratedFDerivAlong ℝ [Complex.I] p w, Complex.I :: ds),
      (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ) * c a, p, Complex.I :: Complex.I :: ds),
      (fun a => 8 * Complex.I * (a.re : ℂ) * c a,
        fun w => (w.im : ℂ) * TauCeti.iteratedFDerivAlong ℝ [1] p w, ds),
      (fun a => 8 * Complex.I * (a.re : ℂ) * c a, fun w => (w.im : ℂ) * p w, 1 :: ds),
      (fun a => -(8 * Complex.I * (a.im : ℂ)) * c a,
        fun w => (w.re : ℂ) * TauCeti.iteratedFDerivAlong ℝ [1] p w, ds),
      (fun a => -(8 * Complex.I * (a.im : ℂ)) * c a, fun w => (w.re : ℂ) * p w, 1 :: ds),
      (fun a => 8 * Complex.I * (a.re : ℂ) * c a,
        fun w => (w.re : ℂ) * TauCeti.iteratedFDerivAlong ℝ [Complex.I] p w, ds),
      (fun a => 8 * Complex.I * (a.re : ℂ) * c a, fun w => (w.re : ℂ) * p w, Complex.I :: ds),
      (fun a => 8 * Complex.I * (a.im : ℂ) * c a,
        fun w => (w.im : ℂ) * TauCeti.iteratedFDerivAlong ℝ [Complex.I] p w, ds),
      (fun a => 8 * Complex.I * (a.im : ℂ) * c a, fun w => (w.im : ℂ) * p w, Complex.I :: ds),
      (fun a => -16 * c a, fun w => ((‖w‖ ^ 2 : ℝ) : ℂ) * p w, ds) ]
  induction m with
  | zero =>
    exact ⟨[(fun _ => 1, fun _ => 1, [])],
      by simp [contDiff_const, Function.HasTemperateGrowth.const],
      fun _ _ _ _ => by simp [twistedDualDiffOp]⟩
  | succ m ih =>
    obtain ⟨L, hL_sm, hL_eq⟩ := ih
    refine ⟨L.flatMap step, fun t ht => ?_, fun a g hg y => ?_⟩
    · rw [List.mem_flatMap] at ht; obtain ⟨⟨c, p, ds⟩, hmem, ht⟩ := ht
      obtain ⟨hc, hp⟩ := hL_sm _ hmem
      have hns := hasTemperateGrowth_normSq
      have hns1 := hasTemperateGrowth_normSq.1
      simp only [step, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by fun_prop, by
          first
          | exact htg_along hp _
          | exact (Function.HasTemperateGrowth.const 2).mul (htg_along hp _)
          | exact hp
          | exact him_tg.mul (htg_along hp _)
          | exact him_tg.mul hp
          | exact hre_tg.mul (htg_along hp _)
          | exact hre_tg.mul hp
          | exact hns.mul hp⟩
    · have hsum_fm : ∀ (M : List ((ℂ → ℂ) × (ℂ → ℂ) × List ℂ))
          (F : (ℂ → ℂ) × (ℂ → ℂ) × List ℂ → ℂ),
          ((M.flatMap step).map F).sum = (M.map fun x => ((step x).map F).sum).sum := fun M F => by
        induction M with
        | nil => simp
        | cons x xs ihM => simp [ihM]
      rw [twistedDualDiffOp, Function.iterate_succ_apply',
        show (twistedDualDiffOp1 a)^[m] g = fun w =>
          ((L.map fun t => fun u => t.1 a * t.2.1 u * TauCeti.iteratedFDerivAlong ℝ t.2.2 g u).map
            fun f => f w).sum from funext fun w => by
              rw [← twistedDualDiffOp, hL_eq a hg w, List.map_map]; rfl,
        h1_sum a _ (fun f hf => by
          rw [List.mem_map] at hf; obtain ⟨t, ht, rfl⟩ := hf
          exact (contDiff_const.mul (hL_sm t ht).2.1).mul (hg.iteratedFDerivAlong t.2.2 (by simp)))
          y,
        List.map_map, hsum_fm]
      congr 1; refine List.map_congr_left fun ⟨c, p, ds⟩ hmem => ?_
      have hp : ContDiff ℝ ∞ p := (hL_sm _ hmem).2.1
      have hq : ContDiff ℝ ∞ (TauCeti.iteratedFDerivAlong ℝ ds g) :=
        hg.iteratedFDerivAlong ds (by simp)
      have hsc_f : (fun u => c a * p u * TauCeti.iteratedFDerivAlong ℝ ds g u) =
          fun u => c a * (p u * TauCeti.iteratedFDerivAlong ℝ ds g u) :=
        funext fun _ => mul_assoc _ _ _
      have hfd : ∀ d : ℂ,
          fderiv ℝ (fun u => c a * (p u * TauCeti.iteratedFDerivAlong ℝ ds g u)) y d =
          c a * (TauCeti.iteratedFDerivAlong ℝ [d] p y * TauCeti.iteratedFDerivAlong ℝ ds g y +
            p y * TauCeti.iteratedFDerivAlong ℝ (d :: ds) g y) := fun d => by
        rw [fderiv_const_mul ((hp.mul hq).differentiable (by simp) y), smul_apply, smul_eq_mul,
          hd_mul hp hq d y, ← TauCeti.iteratedFDerivAlong_cons_apply]
      have hdd : ∀ d : ℂ, TauCeti.iteratedFDerivAlong ℝ [d, d]
          (fun u => c a * (p u * TauCeti.iteratedFDerivAlong ℝ ds g u)) y =
          c a * (TauCeti.iteratedFDerivAlong ℝ [d, d] p y * TauCeti.iteratedFDerivAlong ℝ ds g y +
            2 * TauCeti.iteratedFDerivAlong ℝ [d] p y *
              TauCeti.iteratedFDerivAlong ℝ (d :: ds) g y +
            p y * TauCeti.iteratedFDerivAlong ℝ (d :: d :: ds) g y) := fun d => by
        rw [iteratedFDerivAlong_const_mul [d, d] (c a) ((hp.mul hq).contDiffAt.of_le (by simp)),
          hdd_mul hp hq d y, ← TauCeti.iteratedFDerivAlong_cons_apply]
        congr 2; congr 1
        rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply]
        congr 2; funext u
        rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil,
          ← TauCeti.iteratedFDerivAlong_cons_apply]
      rw [Function.comp_apply, hsc_f, twistedDualDiffOp1, funLaplacian_apply, hdd 1, hdd Complex.I,
        hfd 1, hfd Complex.I]
      simp only [step, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring

/-- Proposition B.8, full smoothness in `a ≠ 0` (for fixed `s ∈ ℂ \ 2ℤ`, `y : ℂ`). -/
theorem propB8_smooth_a_1D {a s : ℂ} (ha : a ≠ 0) (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (y : ℂ) :
    ContDiffAt ℝ ∞ (fun a' : ℂ => twistedKernelRep1D a' s y) a := by
  rw [contDiffAt_infty]; intro k
  let m : ℕ := Nat.floor (max (k - s.re / 2) 0) + 1
  have hm_k : 2 * (k : ℝ) < s.re + 2 * (m : ℝ) := by
    have h1 := Nat.lt_floor_add_one (max ((k : ℝ) - s.re / 2) 0)
    have h2 : (k : ℝ) - s.re / 2 ≤ max ((k : ℝ) - s.re / 2) 0 := le_max_left _ _
    dsimp [m]; push_cast; linarith
  have hm_pos : 0 < s.re + 2 * (m : ℝ) := lt_of_le_of_lt (by positivity) hm_k
  have hs_m_re : 0 < (s + 2 * (m : ℂ)).re := by simpa using hm_pos
  have hs_m : ∀ j : ℤ, s + 2 * (m : ℂ) ≠ 2 * (j : ℂ) := fun j hj =>
    hs (j - (m : ℤ)) (by push_cast; linear_combination hj)
  obtain ⟨L, hL_sm, hL_eq⟩ := twistedDualDiffOp_eq_sum m
  have hdu : ContDiffAt ℝ k (fun a' =>
      twistedDualDiffOp a' m (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y) a := by
    have hsum_cd : ∀ (M : List ((ℂ → ℂ) × (ℂ → ℂ) × List ℂ)),
        (∀ t ∈ M, ContDiff ℝ ∞ t.1 ∧ t.2.1.HasTemperateGrowth) →
        ContDiffAt ℝ k (fun a' => (M.map fun t => t.1 a' * t.2.1 y *
          TauCeti.iteratedFDerivAlong ℝ t.2.2
            (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y).sum) a := by
      intro M; induction M with
      | nil => intro _; exact contDiffAt_const
      | cons t ts ih =>
        intro hM
        have hmem_b : Metric.ball a (‖a‖ / 2) ∈ 𝓝 a :=
          Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos (norm_pos_iff.mpr ha)))
        have ht : ContDiffAt ℝ k (fun a' => t.1 a' * t.2.1 y *
            TauCeti.iteratedFDerivAlong ℝ t.2.2
              (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y) a :=
          (((hM t (by simp)).1.contDiffAt.of_le (by simp)).mul contDiffAt_const).mul
            (((twistedKernelRepPos1D_deriv_a_reg_and_polyGrowth ha hs_m_re hs_m t.2.2
              (by simpa using hm_k)).1 y).contDiffAt hmem_b)
        simpa using ht.add (ih fun u hu => hM u (List.mem_cons_of_mem t hu))
    exact (hsum_cd L hL_sm).congr_of_eventuallyEq (Filter.Eventually.of_forall fun a' =>
      hL_eq a' (propDefineg_smooth_y_1D hs_m_re hs_m) y)
  have hca_cd : ContDiffAt ℝ k (fun a' : ℂ => (((Real.pi / 2 : ℝ) * ‖a'‖ : ℝ) : ℂ)⁻¹) a := by
    have hnorm : ContDiffAt ℝ k (fun a' : ℂ => ‖a'‖) a := (contDiffAt_norm ℝ ha).of_le le_top
    have hof : ContDiffAt ℝ k (fun a' : ℂ => (((Real.pi / 2 : ℝ) * ‖a'‖ : ℝ) : ℂ)) a :=
      (Complex.ofRealCLM.contDiff.contDiffAt.of_le le_top).comp a (contDiffAt_const.mul hnorm)
    exact hof.inv (by exact_mod_cast (mul_pos (half_pos Real.pi_pos) (norm_pos_iff.mpr ha)).ne')
  exact (((contDiffAt_const.mul hca_cd).mul contDiffAt_const).mul hdu).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ne.mem_nhds ha) fun a' ha' =>
      twistedKernelRep1D_eq_any_m ha' hs hm_pos y)

/-- Proposition B.8, locally uniform polynomial-in-`y` growth of `a`-derivatives of
`twistedKernelRep1D` of arbitrary order `j ≤ k` near any `a₀ ≠ 0`. -/
theorem propB8_iteratedFDeriv_a_polyGrowth_1D {a₀ s : ℂ} (ha₀ : a₀ ≠ 0)
    (hs : ∀ j : ℤ, s ≠ 2 * (j : ℂ)) (k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a ∈ Metric.ball a₀ (‖a₀‖ / 2), ∀ j ≤ k, ∀ y : ℂ,
      ‖iteratedFDeriv ℝ j (fun a' : ℂ => twistedKernelRep1D a' s y) a‖ ≤ C * (1 + ‖y‖) ^ N := by
  let m : ℕ := Nat.floor (max (k - s.re / 2) 0) + 1
  have hm_k : 2 * (k : ℝ) < s.re + 2 * (m : ℝ) := by
    have h1 := Nat.lt_floor_add_one (max ((k : ℝ) - s.re / 2) 0)
    have h2 : (k : ℝ) - s.re / 2 ≤ max ((k : ℝ) - s.re / 2) 0 := le_max_left _ _
    dsimp [m]; push_cast; linarith
  have hm_pos : 0 < s.re + 2 * (m : ℝ) := lt_of_le_of_lt (by positivity) hm_k
  have hs_m_re : 0 < (s + 2 * (m : ℂ)).re := by simpa using hm_pos
  have hs_m : ∀ j : ℤ, s + 2 * (m : ℂ) ≠ 2 * (j : ℂ) := fun j hj =>
    hs (j - (m : ℤ)) (by push_cast; linear_combination hj)
  let B : Set ℂ := Metric.ball a₀ (‖a₀‖ / 2)
  let K : Set ℂ := Metric.closedBall a₀ (‖a₀‖ / 2)
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_ne : ∀ a ∈ K, a ≠ 0 := fun a ha h0 => by
    have h1 : ‖a - a₀‖ ≤ ‖a₀‖ / 2 := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using ha
    rw [h0, zero_sub, norm_neg] at h1; linarith [norm_pos_iff.mpr ha₀]
  let pref : ℂ → ℂ := fun a' =>
    rieszShiftCoeff s m * (((Real.pi / 2 : ℝ) * ‖a'‖ : ℝ) : ℂ)⁻¹ *
      rieszFourierConstBilin (s + 2 * (m : ℂ))
  have hpref_cd : ContDiffOn ℝ ∞ pref K := by
    have hnorm : ContDiffOn ℝ ∞ (fun a' : ℂ => ‖a'‖) K := fun a ha =>
      (contDiffAt_norm ℝ (hB_ne a ha)).contDiffWithinAt
    have hof : ContDiffOn ℝ ∞ (fun a' : ℂ => (((Real.pi / 2 : ℝ) * ‖a'‖ : ℝ) : ℂ)) K :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hnorm)
    have hinv : ContDiffOn ℝ ∞ (fun a' : ℂ => (((Real.pi / 2 : ℝ) * ‖a'‖ : ℝ) : ℂ)⁻¹) K :=
      hof.inv fun a ha => by
        exact_mod_cast (mul_pos (half_pos Real.pi_pos) (norm_pos_iff.mpr (hB_ne a ha))).ne'
    exact (contDiffOn_const.mul hinv).mul contDiffOn_const
  obtain ⟨L, hL_sm, hL_eq⟩ := twistedDualDiffOp_eq_sum m
  have hterm : ∀ (M : List ((ℂ → ℂ) × (ℂ → ℂ) × List ℂ)),
      (∀ t ∈ M, ContDiff ℝ ∞ t.1 ∧ t.2.1.HasTemperateGrowth) →
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a ∈ B, ∀ j ≤ k, ∀ y : ℂ,
        ‖iteratedFDeriv ℝ j (fun a' => (M.map fun t => (pref a' * t.1 a') * t.2.1 y *
          TauCeti.iteratedFDerivAlong ℝ t.2.2
            (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y).sum) a‖ ≤ C * (1 + ‖y‖) ^ N := by
    intro M; induction M with
    | nil =>
      intro _; refine ⟨0, 0, le_rfl, fun a _ j _ _ => ?_⟩
      cases j <;> simp
    | cons t ts ih =>
      intro hM
      obtain ⟨ht1, ht2⟩ := hM t (by simp)
      obtain ⟨Cts, Nts, hCts0, hCts⟩ := ih fun u hu => hM u (List.mem_cons_of_mem t hu)
      obtain ⟨hcd_g, Cg, Ng, hCg0, hCg⟩ :=
        twistedKernelRepPos1D_deriv_a_reg_and_polyGrowth ha₀ hs_m_re hs_m t.2.2
          (by simpa using hm_k)
      obtain ⟨Np, Cp, hCp⟩ := ht2.2 0
      let f₁ : ℂ → ℂ := fun a' => pref a' * t.1 a'
      have hf₁_K : ContDiffOn ℝ ∞ f₁ K := hpref_cd.mul ht1.contDiffOn
      have hf₁_B : ContDiffOn ℝ (k : WithTop ℕ∞) f₁ B :=
        (hf₁_K.mono Metric.ball_subset_closedBall).of_le (by simp)
      have hf₁_bd : ∀ i ≤ k, ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ a ∈ B, ‖iteratedFDeriv ℝ i f₁ a‖ ≤ Mi :=
        fun i _ => by
        have hcont : ContinuousOn (fun a => ‖iteratedFDeriv ℝ i f₁ a‖) K := by
          refine ContinuousOn.norm ?_
          intro a ha
          have hf1_at : ContDiffAt ℝ ∞ f₁ a := by
            have hinv_at : ContDiffAt ℝ ∞ pref a := by
              have h1 : ContDiffAt ℝ ∞ (fun a' : ℂ => (((Real.pi / 2 : ℝ) * ‖a'‖ : ℝ) : ℂ)) a :=
                Complex.ofRealCLM.contDiff.contDiffAt.comp a
                  (contDiffAt_const.mul (contDiffAt_norm ℝ (hB_ne a ha)))
              exact (contDiffAt_const.mul (h1.inv (by
                exact_mod_cast (mul_pos (half_pos Real.pi_pos)
                  (norm_pos_iff.mpr (hB_ne a ha))).ne'))).mul contDiffAt_const
            exact hinv_at.mul ht1.contDiffAt
          exact (hf1_at.continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
        obtain ⟨Mi, hMi⟩ := (isCompact_closedBall a₀ (‖a₀‖ / 2)).exists_bound_of_continuousOn hcont
        refine ⟨max Mi 0, le_max_right _ _, fun a ha => ?_⟩
        have h1 : ‖iteratedFDeriv ℝ i f₁ a‖ ≤ Mi := by
          simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
            hMi a (Metric.ball_subset_closedBall ha)
        exact h1.trans (le_max_left _ _)
      choose Mf hMf0 hMf using fun i : Fin (k + 1) => hf₁_bd i (Nat.lt_succ_iff.mp i.2)
      let Mmax : ℝ := (Finset.univ : Finset (Fin (k + 1))).sup' ⟨⟨0, Nat.zero_lt_succ k⟩,
        Finset.mem_univ _⟩ Mf
      have hMmax0 : 0 ≤ Mmax := (hMf0 ⟨0, Nat.zero_lt_succ k⟩).trans
        (Finset.le_sup' Mf (Finset.mem_univ ⟨0, Nat.zero_lt_succ k⟩))
      let Ct : ℝ := (2 : ℝ) ^ k * Mmax * max Cp 0 * Cg
      refine ⟨Ct + Cts, max (Np + Ng) Nts, by positivity, fun a ha j hj y => ?_⟩
      have hB_nhds : B ∈ 𝓝 a := hB_open.mem_nhds ha
      have hcd_head : ContDiffAt ℝ j (fun a' => f₁ a' * (t.2.1 y *
          TauCeti.iteratedFDerivAlong ℝ t.2.2
            (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y)) a :=
        ((hf₁_B.of_le (by exact_mod_cast hj)).contDiffAt hB_nhds).mul
          (contDiffAt_const.mul (((hcd_g y).of_le (by exact_mod_cast hj)).contDiffAt hB_nhds))
      have hcd_tail : ContDiffAt ℝ j (fun a' => (ts.map fun u => (pref a' * u.1 a') * u.2.1 y *
          TauCeti.iteratedFDerivAlong ℝ u.2.2
            (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y).sum) a := by
        have haux : ∀ (R : List ((ℂ → ℂ) × (ℂ → ℂ) × List ℂ)),
            (∀ u ∈ R, ContDiff ℝ ∞ u.1 ∧ u.2.1.HasTemperateGrowth) →
            ContDiffAt ℝ j (fun a' => (R.map fun u => (pref a' * u.1 a') * u.2.1 y *
              TauCeti.iteratedFDerivAlong ℝ u.2.2
                (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y).sum) a := by
          intro R; induction R with
          | nil => intro _; exact contDiffAt_const
          | cons u us ihu =>
            intro hR
            have hu1 : ContDiffOn ℝ (k : WithTop ℕ∞) (fun a' => pref a' * u.1 a') B :=
              ((hpref_cd.mul (hR u (by simp)).1.contDiffOn).mono
                Metric.ball_subset_closedBall).of_le (by simp)
            have hu2 := (twistedKernelRepPos1D_deriv_a_reg_and_polyGrowth ha₀ hs_m_re hs_m u.2.2
              (by simpa using hm_k)).1 y
            have hu : ContDiffAt ℝ j (fun a' => (pref a' * u.1 a') * u.2.1 y *
                TauCeti.iteratedFDerivAlong ℝ u.2.2
                  (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y) a :=
              (((hu1.of_le (by exact_mod_cast hj)).contDiffAt hB_nhds).mul contDiffAt_const).mul
                ((hu2.of_le (by exact_mod_cast hj)).contDiffAt hB_nhds)
            simpa using hu.add (ihu fun v hv => hR v (List.mem_cons_of_mem u hv))
        exact haux ts fun u hu => hM u (List.mem_cons_of_mem t hu)
      have hfn_eq : (fun a' => ((t :: ts).map fun u => (pref a' * u.1 a') * u.2.1 y *
          TauCeti.iteratedFDerivAlong ℝ u.2.2
            (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y).sum) =
          (fun a' => f₁ a' * (t.2.1 y * TauCeti.iteratedFDerivAlong ℝ t.2.2
            (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y)) +
          (fun a' => (ts.map fun u => (pref a' * u.1 a') * u.2.1 y *
            TauCeti.iteratedFDerivAlong ℝ u.2.2
              (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y).sum) :=
        funext fun a' => by simp [f₁, mul_assoc]
      rw [hfn_eq, iteratedFDeriv_add_apply hcd_head hcd_tail]
      refine (norm_add_le _ _).trans ?_
      have hhead : ‖iteratedFDeriv ℝ j (fun a' => f₁ a' * (t.2.1 y *
          TauCeti.iteratedFDerivAlong ℝ t.2.2
            (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y)) a‖ ≤
          Ct * (1 + ‖y‖) ^ (Np + Ng) := by
        rw [← iteratedFDerivWithin_of_isOpen j hB_open ha]
        have hle := norm_iteratedFDerivWithin_mul_le hf₁_B
          ((contDiffOn_const (c := t.2.1 y)).mul (hcd_g y))
          hB_open.uniqueDiffOn ha (n := j) (by exact_mod_cast hj)
        refine hle.trans ?_
        have hterm_i : ∀ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f₁ B a‖ *
              ‖iteratedFDerivWithin ℝ (j - i) (fun a' => t.2.1 y *
                TauCeti.iteratedFDerivAlong ℝ t.2.2
                  (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y) B a‖ ≤
            (j.choose i : ℝ) * (Mmax * max Cp 0 * Cg * (1 + ‖y‖) ^ (Np + Ng)) := fun i hi => by
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedFDerivWithin_of_isOpen i hB_open ha,
            iteratedFDerivWithin_of_isOpen (j - i) hB_open ha]
          have h1 : ‖iteratedFDeriv ℝ i f₁ a‖ ≤ Mmax :=
            (hMf ⟨i, Nat.lt_succ_of_le (hij.trans hj)⟩ a ha).trans
              (Finset.le_sup' Mf (Finset.mem_univ ⟨i, Nat.lt_succ_of_le (hij.trans hj)⟩))
          have h2 : ‖iteratedFDeriv ℝ (j - i) (fun a' => t.2.1 y *
              TauCeti.iteratedFDerivAlong ℝ t.2.2
                (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y) a‖ ≤
              max Cp 0 * Cg * (1 + ‖y‖) ^ (Np + Ng) := by
            have hcd_ji : ContDiffAt ℝ ((j - i : ℕ) : WithTop ℕ∞)
                (fun a' => TauCeti.iteratedFDerivAlong ℝ t.2.2
                  (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y) a :=
              ((hcd_g y).of_le (by exact_mod_cast (Nat.sub_le j i).trans hj)).contDiffAt hB_nhds
            have hmul_const : ‖iteratedFDeriv ℝ (j - i) (fun a' => t.2.1 y *
                TauCeti.iteratedFDerivAlong ℝ t.2.2
                  (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y) a‖ ≤
                ‖t.2.1 y‖ * ‖iteratedFDeriv ℝ (j - i) (fun a' =>
                  TauCeti.iteratedFDerivAlong ℝ t.2.2
                    (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y) a‖ := by
              have heq_smul : (fun a' => t.2.1 y * TauCeti.iteratedFDerivAlong ℝ t.2.2
                  (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y) =
                  t.2.1 y • fun a' => TauCeti.iteratedFDerivAlong ℝ t.2.2
                    (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y := rfl
              rw [heq_smul, iteratedFDeriv_const_smul_apply hcd_ji, norm_smul]
            have hp_y : ‖t.2.1 y‖ ≤ max Cp 0 * (1 + ‖y‖) ^ Np := by
              have := hCp y; simp only [norm_iteratedFDeriv_zero] at this
              exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            have hg_y := hCg a ha (j - i) ((Nat.sub_le j i).trans hj) y
            refine hmul_const.trans ((mul_le_mul hp_y hg_y (norm_nonneg _) (by positivity)).trans_eq
              ?_)
            rw [pow_add]; ring
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul h1 h2 (norm_nonneg _) hMmax0).trans_eq (by ring)) (by positivity)
        refine (Finset.sum_le_sum hterm_i).trans ?_
        rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j by
          exact_mod_cast Nat.sum_range_choose j]
        have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hj
        exact (mul_le_mul_of_nonneg_right h2j (by positivity)).trans_eq (by dsimp [Ct]; ring)
      have h1y : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
      have h1 := hhead.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1y (le_max_left (Np + Ng) Nts)) (by positivity))
      have h2 := (hCts a ha j hj y).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1y (le_max_right (Np + Ng) Nts)) hCts0)
      linarith
  obtain ⟨C, N, hC0, hC⟩ := hterm L hL_sm
  refine ⟨C, N, hC0, fun a ha j hj y => ?_⟩
  have heq : (fun a' : ℂ => twistedKernelRep1D a' s y) =ᶠ[𝓝 a]
      fun a' => (L.map fun t => (pref a' * t.1 a') * t.2.1 y *
        TauCeti.iteratedFDerivAlong ℝ t.2.2
          (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y).sum := by
    filter_upwards [hB_open.mem_nhds ha] with a' ha'
    rw [twistedKernelRep1D_eq_any_m (hB_ne a' (Metric.ball_subset_closedBall ha')) hs hm_pos y,
      twistedKernelRep1DWith, hL_eq a' (propDefineg_smooth_y_1D hs_m_re hs_m) y]
    change pref a' * (L.map fun t => t.1 a' * t.2.1 y *
      TauCeti.iteratedFDerivAlong ℝ t.2.2 (twistedKernelRepPos1D a' (s + 2 * (m : ℂ))) y).sum = _
    have hmul_sum : ∀ (c : ℂ) (xs : List ℂ), c * xs.sum = (xs.map (c * ·)).sum := fun c xs => by
      induction xs <;> simp [mul_add, *]
    rw [hmul_sum, List.map_map]
    congr 1; refine List.map_congr_left fun t _ => ?_; dsimp only [Function.comp_apply]; ring
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heq j).eq_of_nhds]
  exact hC a ha j hj y

/-- Proposition B.8, holomorphy in `s ∈ ℂ \ 2ℤ` (for fixed `a ≠ 0`, `y : ℂ`). -/
theorem propB8_holo_s_1D {a : ℂ} (ha : a ≠ 0) (y : ℂ) :
    DifferentiableOn ℂ (fun s : ℂ => twistedKernelRep1D a s y)
      {s : ℂ | ∀ k : ℤ, s ≠ 2 * (k : ℂ)} := fun s₀ hs₀ => by
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := exists_closedBall_compl_evenInt hs₀
  let m : ℕ := Nat.floor (max ((r₁ - s₀.re) / 2) 0) + 1
  have hm_ball : ∀ s ∈ Metric.ball s₀ r₁, 0 < s.re + 2 * (m : ℝ) := fun s hs => by
    have h1 := (Complex.abs_re_le_norm (s - s₀)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hs : ‖s - s₀‖ < r₁)
    rw [Complex.sub_re] at h1
    have h2 := Nat.lt_floor_add_one (max ((r₁ - s₀.re) / 2) 0)
    have h3 : (r₁ - s₀.re) / 2 ≤ max ((r₁ - s₀.re) / 2) 0 := le_max_left _ _
    dsimp [m]; push_cast; linarith [(abs_lt.mp h1).1]
  have hshift_d : DifferentiableAt ℂ (fun s => rieszShiftCoeff s m) s₀ := by
    rw [rieszShiftCoeff_def]
    exact (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => ∏ j ∈ Finset.range m,
      (s + 2 * ((j : ℂ) + 1)) ^ 2) s₀).inv (Finset.prod_ne_zero_iff.mpr fun j _ =>
        pow_ne_zero 2 fun h0 => hs₀ (-((j : ℤ) + 1)) (by push_cast; linear_combination h0))
  have hfc_d : DifferentiableAt ℂ (fun s => rieszFourierConstBilin (s + 2 * (m : ℂ))) s₀ := by
    rw [rieszFourierConstBilin_def]
    have h2 : DifferentiableAt ℂ (fun s : ℂ => (2 : ℂ) ^ (-(s + 2 * (m : ℂ)) - 2)) s₀ :=
      (((differentiableAt_id.add (differentiableAt_const _)).neg.sub
        (differentiableAt_const _)).const_cpow (Or.inl two_ne_zero))
    have hg1 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma ((s + 2 * (m : ℂ) + 2) / 2)) s₀ :=
      (Complex.differentiableAt_Gamma _ fun k hk => hs₀ (-((m : ℤ) + 1 + (k : ℤ)))
        (by push_cast; linear_combination 2 * hk)).comp s₀
        (((differentiableAt_id.add (differentiableAt_const _)).add
          (differentiableAt_const _)).div_const 2)
    have hg2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (-(s + 2 * (m : ℂ)) / 2)) s₀ :=
      (Complex.differentiableAt_Gamma _ fun k hk => hs₀ ((k : ℤ) - (m : ℤ))
        (by push_cast; linear_combination -2 * hk)).comp s₀
        (((differentiableAt_id.add (differentiableAt_const _)).neg).div_const 2)
    exact ((h2.mul (differentiableAt_const _)).mul hg1).div hg2
      (Complex.Gamma_ne_zero fun k hk => hs₀ ((k : ℤ) - (m : ℤ))
        (by push_cast; linear_combination -2 * hk))
  have hU_open : IsOpen {z : ℂ | 0 < z.re ∧ ∀ k : ℤ, z ≠ 2 * (k : ℂ)} := by
    rw [isOpen_iff_mem_nhds]; intro z hz
    obtain ⟨rz, hrz, hrz_sub⟩ := exists_closedBall_compl_evenInt hz.2
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (lt_min (half_pos hz.1) hrz))) fun w hw => ?_
    have h1 := (Complex.abs_re_le_norm (w - z)).trans_lt
      ((by simpa [Metric.mem_ball, dist_eq_norm] using hw : ‖w - z‖ < min (z.re / 2) rz).trans_le
        (min_le_left _ _))
    rw [Complex.sub_re] at h1
    exact ⟨by linarith [(abs_lt.mp h1).1, hz.1], hrz_sub (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (min_le_right _ _) hw))⟩
  have hmem : s₀ + 2 * (m : ℂ) ∈ {z : ℂ | 0 < z.re ∧ ∀ k : ℤ, z ≠ 2 * (k : ℂ)} :=
    ⟨by simpa using hm_ball s₀ (Metric.mem_ball_self hr₁), fun k hk =>
      hs₀ (k - (m : ℤ)) (by push_cast; linear_combination hk)⟩
  obtain ⟨L, _, hL_eq⟩ := twistedDualDiffOp_eq_sum m
  have hdu : DifferentiableAt ℂ (fun s =>
      twistedDualDiffOp a m (twistedKernelRepPos1D a (s + 2 * (m : ℂ))) y) s₀ := by
    have hsum_d : ∀ M : List ((ℂ → ℂ) × (ℂ → ℂ) × List ℂ),
        DifferentiableAt ℂ (fun s => (M.map fun t => t.1 a * t.2.1 y *
          TauCeti.iteratedFDerivAlong ℝ t.2.2
            (twistedKernelRepPos1D a (s + 2 * (m : ℂ))) y).sum) s₀ := by
      intro M; induction M with
      | nil => exact differentiableAt_const _
      | cons t ts ih =>
        have ht : DifferentiableAt ℂ (fun s => t.1 a * t.2.1 y *
            TauCeti.iteratedFDerivAlong ℝ t.2.2
              (twistedKernelRepPos1D a (s + 2 * (m : ℂ))) y) s₀ :=
          (((twistedKernelRepPos1D_deriv_holo_s_1D a t.2.2 y).differentiableAt
            (hU_open.mem_nhds hmem)).comp s₀
              (differentiableAt_id.add (differentiableAt_const _))).const_mul _
        exact ht.fun_add ih
    exact (hsum_d L).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)) fun s hs =>
        hL_eq a (propDefineg_smooth_y_1D (by simpa using hm_ball s hs) fun k hk =>
          hr₁_sub (Metric.ball_subset_closedBall hs) (k - (m : ℤ))
            (by push_cast; linear_combination hk)) y)
  exact ((((hshift_d.mul (differentiableAt_const _)).mul hfc_d).mul hdu).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)) fun s hs =>
      twistedKernelRep1D_eq_any_m ha (hr₁_sub (Metric.ball_subset_closedBall hs))
        (hm_ball s hs) y)).differentiableWithinAt

/-- The 1D twisted kernel at `y = 0`, representing the distributional integral of
`E(a, x) |x|^s`. -/
noncomputable def twistedKernel1D (a s : ℂ) : ℂ := twistedKernelRep1D a s 0

theorem twistedKernel1D_def (a s : ℂ) : twistedKernel1D a s = twistedKernelRep1D a s 0 := by rfl

/-- Proposition B.8, distributional integral evaluation in 1D: for `a ≠ 0` and `s ∈ ℂ \ 2ℤ`,
`twistedQuadDistC a s` has distributional integral `twistedKernel1D a s`. -/
theorem hasDistIntegral_twistedQuadDistC {a s : ℂ} (ha : a ≠ 0)
    (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    HasDistIntegral (twistedQuadDistC a s) (twistedKernel1D a s) :=
  (hasDistIntegral_iff_complexBilinC _ _).mpr
    ⟨twistedKernelRep1D a s, propB8_fourier_1D ha hs,
      (propB8_smooth_y_1D ha hs).continuous.continuousAt, rfl⟩

end PropB8_1D

end Papers.arxiv_2212_06932
