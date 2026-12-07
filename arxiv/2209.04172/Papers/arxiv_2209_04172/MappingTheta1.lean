module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cuevas, Javier Álvarez-Vizoso,
   Carlos Beltrán, Ignacio Santamaría, Vít Tuček, and Gunnar Peters, "Constellations on the Sphere
   with Efficient Encoding-Decoding for Noncoherent Communications", arXiv:2209.04172 (v1),
   https://arxiv.org/abs/2209.04172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2209_04172.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Grass-Lattice Component Mapping $\vartheta_1$ (Inverse Transform Gaussian Sampling)

This module formalizes the first component map $\vartheta_1 : \mathcal{I} \to \mathbb{C}^{T-1}$
of the Grass-Lattice constellation under standard Lean axioms:

1. **Scalar Gaussian CDF $F$ and quantile $F^{-1}$**: closed-form identification with the error
   function, strict monotonicity, global left/right inverse laws on $\mathbb{R}$ and $(0, 1)$,
   $C^\infty$ smoothness, and inverse-transform sampling from $\mathcal{U}(0, 1)$ to
   $\mathcal{N}(0, 1/2)$.
2. **Componentwise map $\vartheta_1$**: $C^\infty$ diffeomorphism between the open unit hypercube
   $\mathcal{I} = (0, 1)^{2(T-1)}$ and $\mathbb{C}^{T-1}$, pushforward of the uniform hypercube
   measure to the standard proper complex Gaussian measure $\mathcal{CN}(\mathbf{0},
   \mathbf{I}_{T-1})$, and componentwise/vector random-variable independence.

## Main declarations

* `gaussianHalfCdf_eq_one_add_erf_div_two`, `gaussianHalfCdf_eq_cdf`,
  `gaussianHalfInv_eq_erfInv`, `gaussianHalfCdf_mem_Ioo`, `strictMono_gaussianHalfCdf`,
  `gaussianHalfInv_gaussianHalfCdf`, `gaussianHalfCdf_gaussianHalfInv`,
  `strictMonoOn_gaussianHalfInv`, `measurable_gaussianHalfInv`, `hasDerivAt_gaussianHalfCdf`,
  `contDiff_gaussianHalfCdf`, `contDiffOn_gaussianHalfInv`, `hasDerivAt_gaussianHalfInv`,
  `map_gaussianHalfInv_volume_Ioo`, `map_gaussianHalfInv_uniformMeasure`.
* `vartheta1_mapsTo`, `vartheta1Inv_mem_hypercubeOpen`, `vartheta1Inv_vartheta1`,
  `vartheta1_vartheta1Inv`, `measurable_vartheta1`, `measurable_vartheta1Inv`,
  `contDiffOn_vartheta1`, `contDiff_vartheta1Inv`, `map_splitComplexEquiv_pi_gaussianReal`,
  `map_vartheta1_hypercubeMeasure`, `measurePreserving_vartheta1`,
  `hasLaw_gaussianHalfInv_uniformMeasure`, `hasLaw_gaussianHalfInv_volume_Ioo`,
  `indepFun_gaussianHalfInv`, `lemma_twofold_component`, `lemma_twofold`.

## Source correspondence

* Section 3.2 (Mapping $\vartheta_1$): `lemma_twofold_component`, `lemma_twofold`,
  `map_vartheta1_hypercubeMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Module Filter Real
open scoped Topology ENNReal NNReal ComplexOrder

namespace Papers.arxiv_2209_04172

/-! ### 1. Smooth 1D Left-Inverse Helper -/

private theorem contDiffOn_leftInv_of_contDiffOn {s s₀ t : Set ℝ} (hs : IsOpen s)
    (hs₀ : s₀ ⊆ s) {f g : ℝ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s)
    (hgf : ∀ x ∈ s₀, g (f x) = x) (hfg : ∀ y ∈ t, f (g y) = y)
    (hmaps : MapsTo g t s₀) (hback : ∀ x ∈ s, f x ∈ t → x ∈ s₀)
    (hderiv : ∀ x ∈ s, deriv f x ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) g t := by
  intro y₀ hy₀
  set x₀ := g y₀
  have hx₀s₀ : x₀ ∈ s₀ := hmaps hy₀
  have hx₀s : x₀ ∈ s := hs₀ hx₀s₀
  have hfx₀ : f x₀ = y₀ := hfg y₀ hy₀
  have hd₀ : deriv f x₀ ≠ 0 := hderiv x₀ hx₀s
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f x₀) hd₀)
  have hd_at : HasDerivAt f (deriv f x₀) x₀ :=
    ((hf.differentiableOn (by simp) x₀ hx₀s).differentiableAt (hs.mem_nhds hx₀s)).hasDerivAt
  have hf_at : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) x₀ := by
    convert hd_at.hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun u => by simp [e, smul_eq_mul]
  obtain ⟨Θ, hΘ, hx₀Θ, hΘs, hΘc⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hf hs hx₀s (by simp) hf_at.fderiv.symm
  have hy₀Θ : y₀ ∈ Θ.target := by rw [← hfx₀, ← hΘ]; exact Θ.map_source hx₀Θ
  refine (hΘc.contDiffAt (Θ.open_target.mem_nhds hy₀Θ)).contDiffWithinAt.congr_of_eventuallyEq
    ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (Θ.open_target.mem_nhds hy₀Θ),
      self_mem_nhdsWithin] with y hyΘ hyt
    have hfys : f (Θ.symm y) = y := by rw [← hΘ]; exact Θ.right_inv hyΘ
    have hmem : Θ.symm y ∈ s₀ := hback _ (hΘs (Θ.map_target hyΘ)) (hfys.symm ▸ hyt)
    exact (congrArg g hfys.symm).trans (hgf _ hmem)
  · exact (Θ.left_inv hx₀Θ).symm.trans (congrArg Θ.symm (by rw [hΘ, hfx₀]))

/-! ### 2. Scalar Gaussian CDF $F$ and Quantile $F^{-1}$ -/

/-- Closed-form expression for `gaussianHalfCdf` in terms of `TauCeti.Real.erf`:
$F(t) = \frac{1 + \mathrm{erf}(t)}{2}$. -/
theorem gaussianHalfCdf_eq_one_add_erf_div_two (t : ℝ) :
    gaussianHalfCdf t = (1 + TauCeti.Real.erf t) / 2 := by
  rw [gaussianHalfCdf_def]
  have hv : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hsqrt : √(2 * ((1 / 2 : ℝ≥0) : ℝ)) = 1 := by rw [hv]; norm_num
  have hpi : √(2 * Real.pi * ((1 / 2 : ℝ≥0) : ℝ)) = √Real.pi := by
    rw [hv]; congr 1; ring
  have hpdf : ∀ s : ℝ, gaussianPDFReal 0 (1 / 2) s = (1 / √Real.pi) * Real.exp (-s ^ 2) :=
    fun s => by rw [gaussianPDFReal_def, hpi, hv]; ring_nf
  have hint :=
    TauCeti.Probability.integral_Iic_gaussianPDFReal 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) t
  simp_rw [hpdf, integral_const_mul, sub_zero, hsqrt, div_one] at hint
  exact hint

/-- `gaussianHalfCdf` is the cumulative distribution function of `gaussianReal 0 (1 / 2)`. -/
theorem gaussianHalfCdf_eq_cdf (t : ℝ) :
    gaussianHalfCdf t = cdf (gaussianReal 0 (1 / 2)) t := by
  rw [gaussianHalfCdf_eq_one_add_erf_div_two,
    TauCeti.Probability.cdf_gaussianReal_eq 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) t]
  have hv : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hv]; norm_num

/-- On $(0, 1)$, `gaussianHalfInv` equals $\mathrm{erf}^{-1}(2u - 1)$. -/
theorem gaussianHalfInv_eq_erfInv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    gaussianHalfInv u = Real.erfInv (2 * u - 1) := by
  rw [gaussianHalfInv_def, TauCeti.Probability.quantile_gaussianReal 0 (1 / 2) hu]
  have hv : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hv]; norm_num

/-- Every value of `gaussianHalfCdf` lies strictly between `0` and `1`. -/
theorem gaussianHalfCdf_mem_Ioo (t : ℝ) : gaussianHalfCdf t ∈ Ioo (0 : ℝ) 1 := by
  rw [gaussianHalfCdf_eq_cdf]
  exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) t,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) t⟩

/-- `gaussianHalfCdf` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_gaussianHalfCdf : StrictMono gaussianHalfCdf := by
  simpa only [funext gaussianHalfCdf_eq_cdf] using
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)

/-- `gaussianHalfInv` is a left inverse to `gaussianHalfCdf` on all of $\mathbb{R}$. -/
@[simp]
theorem gaussianHalfInv_gaussianHalfCdf (t : ℝ) :
    gaussianHalfInv (gaussianHalfCdf t) = t := by
  rw [gaussianHalfInv_eq_erfInv (gaussianHalfCdf_mem_Ioo t),
    gaussianHalfCdf_eq_one_add_erf_div_two]
  have h : 2 * ((1 + TauCeti.Real.erf t) / 2) - 1 = TauCeti.Real.erf t := by ring
  rw [h, Real.erfInv_erf]

/-- `gaussianHalfInv` is a right inverse to `gaussianHalfCdf` on $(0, 1)$. -/
@[simp]
theorem gaussianHalfCdf_gaussianHalfInv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    gaussianHalfCdf (gaussianHalfInv u) = u := by
  rw [gaussianHalfInv_eq_erfInv hu, gaussianHalfCdf_eq_one_add_erf_div_two,
    Real.erf_erfInv ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  ring

/-- `gaussianHalfInv` is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_gaussianHalfInv : StrictMonoOn gaussianHalfInv (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  rw [gaussianHalfInv_eq_erfInv hu, gaussianHalfInv_eq_erfInv hv]
  exact Real.strictMonoOn_erfInv ⟨by linarith [hu.1], by linarith [hu.2]⟩
    ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by linarith)

/-- `gaussianHalfInv` is measurable on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_gaussianHalfInv : Measurable gaussianHalfInv := by
  rw [funext gaussianHalfInv_def]
  exact Measure.measurable_quantile _

/-- `gaussianHalfCdf` is differentiable everywhere on $\mathbb{R}$ with derivative
$\frac{1}{\sqrt{\pi}} e^{-t^2}$. -/
theorem hasDerivAt_gaussianHalfCdf (t : ℝ) :
    HasDerivAt gaussianHalfCdf ((1 / √Real.pi) * Real.exp (-t ^ 2)) t := by
  rw [funext gaussianHalfCdf_eq_one_add_erf_div_two]
  convert ((hasDerivAt_const t (1 : ℝ)).add (TauCeti.Real.hasDerivAt_erf t)).div_const 2 using 1
  ring

/-- `gaussianHalfCdf` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_gaussianHalfCdf : ContDiff ℝ (⊤ : ℕ∞) gaussianHalfCdf := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_gaussianHalfCdf t).differentiableAt, ?_⟩
  have hderiv : deriv gaussianHalfCdf = fun t : ℝ => (1 / √Real.pi) * Real.exp (-t ^ 2) :=
    funext fun t => (hasDerivAt_gaussianHalfCdf t).deriv
  rw [hderiv]
  fun_prop

/-- `gaussianHalfInv` is smooth ($C^\infty$) on the open interval $(0, 1)$. -/
theorem contDiffOn_gaussianHalfInv : ContDiffOn ℝ (⊤ : ℕ∞) gaussianHalfInv (Ioo (0 : ℝ) 1) := by
  refine contDiffOn_leftInv_of_contDiffOn isOpen_univ (subset_univ _)
    contDiff_gaussianHalfCdf.contDiffOn (fun x _ => gaussianHalfInv_gaussianHalfCdf x)
    (fun _ hy => gaussianHalfCdf_gaussianHalfInv hy) (fun x _ => mem_univ _)
    (fun _ _ _ => mem_univ _) (fun x _ => ?_)
  rw [(hasDerivAt_gaussianHalfCdf x).deriv]
  positivity

/-- For `u ∈ Ioo 0 1`, `gaussianHalfInv` has derivative $\sqrt{\pi} e^{F^{-1}(u)^2}$. -/
theorem hasDerivAt_gaussianHalfInv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt gaussianHalfInv (√Real.pi * Real.exp (gaussianHalfInv u ^ 2)) u := by
  have hdiff : DifferentiableAt ℝ gaussianHalfInv u :=
    (contDiffOn_gaussianHalfInv.differentiableOn (by simp) u hu).differentiableAt
      (isOpen_Ioo.mem_nhds hu)
  have hcomp := (hasDerivAt_gaussianHalfCdf (gaussianHalfInv u)).comp u hdiff.hasDerivAt
  have hev : (gaussianHalfCdf ∘ gaussianHalfInv) =ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
    exact gaussianHalfCdf_gaussianHalfInv hy
  have hid := (hasDerivAt_id u).congr_of_eventuallyEq hev
  have hmul := hcomp.unique hid
  have hne : (1 / √Real.pi) * Real.exp (-gaussianHalfInv u ^ 2) ≠ 0 := by positivity
  have hderiv : deriv gaussianHalfInv u = √Real.pi * Real.exp (gaussianHalfInv u ^ 2) := by
    refine mul_left_cancel₀ hne ?_
    calc ((1 / √Real.pi) * Real.exp (-gaussianHalfInv u ^ 2)) * deriv gaussianHalfInv u
        = 1 := hmul
      _ = ((1 / √Real.pi) * Real.exp (-gaussianHalfInv u ^ 2)) *
            (√Real.pi * Real.exp (gaussianHalfInv u ^ 2)) := by
          have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          rw [mul_mul_mul_comm, one_div_mul_cancel hpi, one_mul, ← Real.exp_add, neg_add_cancel,
            Real.exp_zero]
  rw [← hderiv]
  exact hdiff.hasDerivAt

/-- Pushing Lebesgue measure restricted to $(0, 1)$ forward by `gaussianHalfInv` gives
$\mathcal{N}(0, 1/2)$. -/
theorem map_gaussianHalfInv_volume_Ioo :
    (volume.restrict (Ioo (0 : ℝ) 1)).map gaussianHalfInv = gaussianReal 0 (1 / 2) := by
  rw [funext gaussianHalfInv_def]
  exact Measure.map_quantile_volume_Ioo (gaussianReal 0 (1 / 2))

private theorem uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm

/-- Pushing `TauCeti.Probability.uniformMeasure 0 1` forward by `gaussianHalfInv` gives
$\mathcal{N}(0, 1/2)$. -/
theorem map_gaussianHalfInv_uniformMeasure :
    (TauCeti.Probability.uniformMeasure 0 1).map gaussianHalfInv = gaussianReal 0 (1 / 2) := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  exact map_gaussianHalfInv_volume_Ioo

/-! ### 3. Componentwise Gaussian Map $\vartheta_1$ (Lemma 1) -/

/-- `vartheta1 T` maps the open unit hypercube $\mathcal{I} = (0, 1)^{2(T-1)}$ into
$\mathbb{C}^{T-1}$. -/
theorem vartheta1_mapsTo (T : ℕ) : MapsTo (vartheta1 T) (hypercubeOpen T) Set.univ :=
  mapsTo_univ _ _

/-- `vartheta1Inv T` maps every vector in $\mathbb{C}^{T-1}$ into the open unit hypercube
$\mathcal{I} = (0, 1)^{2(T-1)}$. -/
theorem vartheta1Inv_mem_hypercubeOpen {T : ℕ} (z : Fin (T - 1) → ℂ) :
    vartheta1Inv T z ∈ hypercubeOpen T := by
  rw [mem_hypercubeOpen_iff, vartheta1Inv_apply]
  exact ⟨fun k => gaussianHalfCdf_mem_Ioo _, fun k => gaussianHalfCdf_mem_Ioo _⟩

/-- `vartheta1Inv T` is a left inverse to `vartheta1 T` on $\mathcal{I}$. -/
theorem vartheta1Inv_vartheta1 {T : ℕ} {p : HypercubePoint T} (hp : p ∈ hypercubeOpen T) :
    vartheta1Inv T (vartheta1 T p) = p := by
  rw [mem_hypercubeOpen_iff] at hp
  ext k
  · simp [vartheta1Inv_apply, vartheta1_apply, gaussianHalfCdf_gaussianHalfInv (hp.1 k)]
  · simp [vartheta1Inv_apply, vartheta1_apply, gaussianHalfCdf_gaussianHalfInv (hp.2 k)]

/-- `vartheta1Inv T` is a global right inverse to `vartheta1 T` on $\mathbb{C}^{T-1}$. -/
theorem vartheta1_vartheta1Inv {T : ℕ} (z : Fin (T - 1) → ℂ) :
    vartheta1 T (vartheta1Inv T z) = z := by
  ext k
  simp [vartheta1_apply, vartheta1Inv_apply]

/-- `vartheta1 T` is measurable. -/
@[fun_prop]
theorem measurable_vartheta1 (T : ℕ) : Measurable (vartheta1 T) := by
  refine Measurable.of_eval fun k => ?_
  have heq : (fun p : HypercubePoint T => vartheta1 T p k) =
      fun p => (gaussianHalfInv (p.1 k) : ℂ) + (gaussianHalfInv (p.2 k) : ℂ) * Complex.I := by
    funext p
    exact Complex.ext_iff.2 ⟨by simp [vartheta1_apply], by simp [vartheta1_apply]⟩
  rw [heq]
  exact (Complex.continuous_ofReal.measurable.comp
      (measurable_gaussianHalfInv.comp ((measurable_pi_apply k).comp measurable_fst))).add
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_gaussianHalfInv.comp ((measurable_pi_apply k).comp measurable_snd))).mul_const
      Complex.I)

/-- `vartheta1Inv T` is measurable. -/
@[fun_prop]
theorem measurable_vartheta1Inv (T : ℕ) : Measurable (vartheta1Inv T) :=
  (Measurable.of_eval fun k => contDiff_gaussianHalfCdf.continuous.measurable.comp
      (Complex.continuous_re.measurable.comp (measurable_pi_apply k))).prodMk
    (Measurable.of_eval fun k => contDiff_gaussianHalfCdf.continuous.measurable.comp
      (Complex.continuous_im.measurable.comp (measurable_pi_apply k)))

/-- `vartheta1 T` is smooth ($C^\infty$) on the open unit hypercube $\mathcal{I}$. -/
theorem contDiffOn_vartheta1 (T : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (vartheta1 T) (hypercubeOpen T) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : HypercubePoint T => fun k => gaussianHalfInv (p.1 k))
      (hypercubeOpen T) :=
    contDiffOn_pi.2 fun k => contDiffOn_gaussianHalfInv.comp
      (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (T - 1)) (φ := fun _ => ℝ) k).contDiff
        (n := (⊤ : ℕ∞))).comp contDiff_fst).contDiffOn
      (fun p hp => (mem_hypercubeOpen_iff p).1 hp |>.1 k)
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : HypercubePoint T => fun k => gaussianHalfInv (p.2 k))
      (hypercubeOpen T) :=
    contDiffOn_pi.2 fun k => contDiffOn_gaussianHalfInv.comp
      (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (T - 1)) (φ := fun _ => ℝ) k).contDiff
        (n := (⊤ : ℕ∞))).comp contDiff_snd).contDiffOn
      (fun p hp => (mem_hypercubeOpen_iff p).1 hp |>.2 k)
  have hcomp : vartheta1 T = fun p => splitComplexEquiv (T - 1)
      (fun k => gaussianHalfInv (p.1 k), fun k => gaussianHalfInv (p.2 k)) := by
    funext p; ext k; rfl
  rw [hcomp]
  exact ((splitComplexEquiv (T - 1)).contDiff (n := (⊤ : ℕ∞))).comp_contDiffOn (h1.prodMk h2)

/-- `vartheta1Inv T` is smooth ($C^\infty$) on $\mathbb{C}^{T-1}$. -/
theorem contDiff_vartheta1Inv (T : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (vartheta1Inv T) := by
  have hre : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Fin (T - 1) → ℂ => fun k => Complex.reCLM (z k)) :=
    contDiff_pi.2 fun k =>
      (Complex.reCLM.contDiff (n := (⊤ : ℕ∞))).comp
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (T - 1)) (φ := fun _ => ℂ) k).contDiff
          (n := (⊤ : ℕ∞)))
  have him : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Fin (T - 1) → ℂ => fun k => Complex.imCLM (z k)) :=
    contDiff_pi.2 fun k =>
      (Complex.imCLM.contDiff (n := (⊤ : ℕ∞))).comp
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (T - 1)) (φ := fun _ => ℂ) k).contDiff
          (n := (⊤ : ℕ∞)))
  exact (contDiff_pi.2 fun k =>
    contDiff_gaussianHalfCdf.comp
      (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (T - 1)) (φ := fun _ => ℝ) k).contDiff
        (n := (⊤ : ℕ∞))).comp hre)).prodMk
    (contDiff_pi.2 fun k =>
      contDiff_gaussianHalfCdf.comp
        (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (T - 1)) (φ := fun _ => ℝ) k).contDiff
          (n := (⊤ : ℕ∞))).comp him))

private def splitComplexMeasEquiv (d : ℕ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) ≃ᵐ (Fin d → ℂ) :=
  ((MeasurableEquiv.piCongrRight fun _ : Fin d => Complex.measurableEquivRealProd).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d))).symm

private theorem measurePreserving_splitComplexMeasEquiv (d : ℕ) :
    MeasurePreserving (splitComplexMeasEquiv d) volume volume :=
  ((volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)).comp
    (volume_preserving_pi fun _ : Fin d => Complex.volume_preserving_equiv_real_prod)).symm _

/-- Pushing the product of two $d$-dimensional $\mathcal{N}(0, 1/2)$ product measures forward
along `splitComplexEquiv d` yields the standard proper complex Gaussian measure
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_d)$. -/
theorem map_splitComplexEquiv_pi_gaussianReal (d : ℕ) :
    ((Measure.pi fun _ : Fin d => gaussianReal 0 (1 / 2)).prod
      (Measure.pi fun _ : Fin d => gaussianReal 0 (1 / 2))).map (splitComplexEquiv d) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin d → ℂ) 1 := by
  have hpos : (1 : Matrix (Fin d) (Fin d) ℂ).PosDef := Matrix.PosDef.one
  rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hpos]
  have hpi : (Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) (1 / 2)) =
      volume.withDensity (fun u : Fin d → ℝ => ∏ k : Fin d, gaussianPDF 0 (1 / 2) (u k)) := by
    have hg : volume.withDensity (gaussianPDF (0 : ℝ) (1 / 2)) = gaussianReal 0 (1 / 2) := by
      rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)]
    have : IsProbabilityMeasure (volume.withDensity (gaussianPDF (0 : ℝ) (1 / 2))) := by
      rw [hg]; infer_instance
    have hfam : (fun _ : Fin d => gaussianReal (0 : ℝ) (1 / 2)) =
        fun _ : Fin d => volume.withDensity (gaussianPDF (0 : ℝ) (1 / 2)) :=
      funext fun _ => hg.symm
    have hvol : Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) = volume := volume_pi.symm
    rw [hfam, TauCeti.pi_withDensity (fun _ : Fin d => (volume : Measure ℝ))
      (fun _ => measurable_gaussianPDF 0 (1 / 2)), hvol]
  have hprod_meas : Measurable (fun u : Fin d → ℝ => ∏ k : Fin d, gaussianPDF 0 (1 / 2) (u k)) :=
    Finset.measurable_prod Finset.univ fun k _ =>
      (measurable_gaussianPDF 0 (1 / 2)).comp (measurable_pi_apply k)
  have hprod : ((Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) (1 / 2)).prod
      (Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) (1 / 2))) =
      volume.withDensity (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        (∏ k : Fin d, gaussianPDF 0 (1 / 2) (p.1 k)) *
        (∏ k : Fin d, gaussianPDF 0 (1 / 2) (p.2 k))) := by
    rw [hpi, prod_withDensity hprod_meas hprod_meas, ← Measure.volume_eq_prod]
  let e := splitComplexMeasEquiv d
  have hmp : MeasurePreserving e volume volume := measurePreserving_splitComplexMeasEquiv d
  have hcoe : (splitComplexEquiv d : ((Fin d → ℝ) × (Fin d → ℝ)) → (Fin d → ℂ)) = e := by
    funext p; ext k; rfl
  rw [hprod, hcoe, e.map_withDensity, hmp.map_eq]
  refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  have hesymm : e.symm z = (fun k => (z k).re, fun k => (z k).im) := rfl
  have hv : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hpi_sqrt : √(2 * Real.pi * ((1 / 2 : ℝ≥0) : ℝ)) = √Real.pi := by
    rw [hv]; congr 1; ring
  have hpdf : ∀ x : ℝ, gaussianPDF 0 (1 / 2) x =
      ENNReal.ofReal ((1 / √Real.pi) * Real.exp (-x ^ 2)) := fun x => by
    rw [gaussianPDF_def, gaussianPDFReal_def, hpi_sqrt, hv]; ring_nf
  have hnonneg : ∀ x : ℝ, 0 ≤ (1 / √Real.pi) * Real.exp (-x ^ 2) := fun x => by positivity
  rw [hesymm]
  simp_rw [hpdf]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => hnonneg _),
    ← ENNReal.ofReal_prod_of_nonneg (fun k _ => hnonneg _),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => hnonneg _),
    TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
  dsimp only
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z hpos]
  congr 1
  simp only [sub_zero, inv_one, Matrix.one_mulVec, Matrix.det_one, Complex.one_re, mul_one,
    Pi.star_apply, Complex.star_def, dotProduct]
  have hterm : ∀ k : Fin d,
      ((1 / √Real.pi) * Real.exp (-(z k).re ^ 2)) *
        ((1 / √Real.pi) * Real.exp (-(z k).im ^ 2)) =
      Real.pi⁻¹ * Real.exp (-((z k).re ^ 2 + (z k).im ^ 2)) := fun k => by
    have hsq : (1 / √Real.pi) * (1 / √Real.pi) = Real.pi⁻¹ := by
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt Real.pi_pos.le, one_div Real.pi]
    rw [mul_mul_mul_comm, hsq, ← Real.exp_add]; ring_nf
  rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hsum_neg : (∑ k : Fin d, -((z k).re ^ 2 + (z k).im ^ 2)) =
      -∑ k : Fin d, ((z k).re ^ 2 + (z k).im ^ 2) :=
    Finset.sum_neg_distrib fun k => (z k).re ^ 2 + (z k).im ^ 2
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow, ← Real.exp_sum, hsum_neg, div_eq_mul_inv, mul_comm (Real.exp _), Complex.re_sum]
  congr 3
  refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private theorem hypercubeMeasure_eq_prod_pi (T : ℕ) :
    hypercubeMeasure T =
      (Measure.pi fun _ : Fin (T - 1) => volume.restrict (Ioo (0 : ℝ) 1)).prod
        (Measure.pi fun _ : Fin (T - 1) => volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [hypercubeMeasure_def]
  have hset : hypercubeOpen T =
      (Set.pi Set.univ fun _ : Fin (T - 1) => Ioo (0 : ℝ) 1) ×ˢ
      (Set.pi Set.univ fun _ : Fin (T - 1) => Ioo (0 : ℝ) 1) := by
    ext p
    rw [mem_hypercubeOpen_iff]
    simp
  rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict, volume_pi, Measure.restrict_pi_pi]

/-- Pushing `hypercubeMeasure T` forward along `vartheta1 T` yields the standard proper complex
Gaussian measure $\mathcal{CN}(\mathbf{0}, \mathbf{I}_{T-1})$. -/
theorem map_vartheta1_hypercubeMeasure (T : ℕ) :
    (hypercubeMeasure T).map (vartheta1 T) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (T - 1) → ℂ) 1 := by
  let U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let U_pi : Measure (Fin (T - 1) → ℝ) := Measure.pi (fun _ : Fin (T - 1) => U)
  have hU : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hU_pi : IsProbabilityMeasure U_pi := Measure.pi.instIsProbabilityMeasure fun _ => U
  let g : (Fin (T - 1) → ℝ) → (Fin (T - 1) → ℝ) := fun u k => gaussianHalfInv (u k)
  have hg_meas : Measurable g :=
    Measurable.of_eval fun k => measurable_gaussianHalfInv.comp (measurable_pi_apply k)
  have hmp_g : MeasurePreserving g U_pi
      (Measure.pi (fun _ : Fin (T - 1) => gaussianReal 0 (1 / 2))) :=
    measurePreserving_pi _ _ fun _ =>
      ⟨measurable_gaussianHalfInv, map_gaussianHalfInv_volume_Ioo⟩
  have hcomp : vartheta1 T = (splitComplexEquiv (T - 1)) ∘ Prod.map g g := by
    funext p; ext k; rfl
  rw [hypercubeMeasure_eq_prod_pi T]
  change (U_pi.prod U_pi).map (vartheta1 T) = _
  rw [hcomp, ← Measure.map_map (splitComplexEquiv (T - 1)).continuous.measurable
    (hg_meas.prodMap hg_meas), ← Measure.map_prod_map U_pi U_pi hg_meas hg_meas, hmp_g.map_eq]
  exact map_splitComplexEquiv_pi_gaussianReal (T - 1)

/-- `vartheta1 T` is measure-preserving from `hypercubeMeasure T` to the standard proper complex
Gaussian measure $\mathcal{CN}(\mathbf{0}, \mathbf{I}_{T-1})$. -/
theorem measurePreserving_vartheta1 (T : ℕ) :
    MeasurePreserving (vartheta1 T) (hypercubeMeasure T)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (T - 1) → ℂ) 1) :=
  ⟨measurable_vartheta1 T, map_vartheta1_hypercubeMeasure T⟩

/-- **Inverse transform sampling for $\mathcal{N}(0, 1/2)$**: if $a \sim \mathcal{U}(0, 1)$,
then $F^{-1}(a) \sim \mathcal{N}(0, 1/2)$. -/
theorem hasLaw_gaussianHalfInv_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → ℝ} (ha : HasLaw a (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω => gaussianHalfInv (a ω)) (gaussianReal 0 (1 / 2)) P :=
  (HasLaw.mk measurable_gaussianHalfInv.aemeasurable map_gaussianHalfInv_uniformMeasure).fun_comp ha

/-- **Inverse transform sampling for $\mathcal{N}(0, 1/2)$ on $(0, 1)$**: if
$a \sim \mathrm{vol}|_{(0,1)}$, then $F^{-1}(a) \sim \mathcal{N}(0, 1/2)$. -/
theorem hasLaw_gaussianHalfInv_volume_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → ℝ} (ha : HasLaw a (volume.restrict (Ioo (0 : ℝ) 1)) P) :
    HasLaw (fun ω => gaussianHalfInv (a ω)) (gaussianReal 0 (1 / 2)) P := by
  rw [← uniformMeasure_zero_one_eq_restrict_Ioo] at ha
  exact hasLaw_gaussianHalfInv_uniformMeasure ha

/-- Independence of $F^{-1}(a)$ and $F^{-1}(b)$ from independence of $a$ and $b$. -/
theorem indepFun_gaussianHalfInv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : Ω → ℝ} (hab : IndepFun a b P) :
    IndepFun (fun ω => gaussianHalfInv (a ω)) (fun ω => gaussianHalfInv (b ω)) P :=
  hab.comp measurable_gaussianHalfInv measurable_gaussianHalfInv

/-- **Lemma 1 (Componentwise)**: if $a_k, b_k \sim \mathcal{U}(0, 1)$ are independent, then
$\Re(z_k) = F^{-1}(a_k)$ and $\Im(z_k) = F^{-1}(b_k)$ are independent $\mathcal{N}(0, 1/2)$
random variables, and $z_k = F^{-1}(a_k) + j F^{-1}(b_k) \sim \mathcal{CN}(0, 1)$. -/
theorem lemma_twofold_component {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : Ω → ℝ} (ha : HasLaw a (TauCeti.Probability.uniformMeasure 0 1) P)
    (hb : HasLaw b (TauCeti.Probability.uniformMeasure 0 1) P) (hab : IndepFun a b P) :
    let z : Ω → ℂ := fun ω => ⟨gaussianHalfInv (a ω), gaussianHalfInv (b ω)⟩
    HasLaw (fun ω => (z ω).re) (gaussianReal 0 (1 / 2)) P ∧
      HasLaw (fun ω => (z ω).im) (gaussianReal 0 (1 / 2)) P ∧
      IndepFun (fun ω => (z ω).re) (fun ω => (z ω).im) P ∧
      HasLaw (fun ω (_ : Fin 1) => z ω)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) P := by
  intro z
  refine ⟨hasLaw_gaussianHalfInv_uniformMeasure ha, hasLaw_gaussianHalfInv_uniformMeasure hb,
    indepFun_gaussianHalfInv hab, ?_⟩
  let _ : IsProbabilityMeasure P := ha.isProbabilityMeasure
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hab_prod : HasLaw (fun ω => (a ω, b ω))
      ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)) P := hab.hasLaw_prod ha hb
  let φ : ℝ × ℝ → HypercubePoint 2 := fun q => (fun _ => q.1, fun _ => q.2)
  have hφ_meas : Measurable φ :=
    (Measurable.of_eval fun _ => measurable_fst).prodMk
      (Measurable.of_eval fun _ => measurable_snd)
  have hφ_map : ((TauCeti.Probability.uniformMeasure 0 1).prod
      (TauCeti.Probability.uniformMeasure 0 1)).map φ = hypercubeMeasure 2 := by
    let U := volume.restrict (Ioo (0 : ℝ) 1)
    have hU : IsProbabilityMeasure U := ⟨by simp [U]⟩
    have hmp := (measurePreserving_funUnique U (Fin 1)).symm
    have hprod_mp := hmp.prod hmp
    rw [uniformMeasure_zero_one_eq_restrict_Ioo, hypercubeMeasure_eq_prod_pi 2]
    exact hprod_mp.map_eq
  have hcube_law : HasLaw (fun ω => φ (a ω, b ω)) (hypercubeMeasure 2) P :=
    (HasLaw.mk hφ_meas.aemeasurable hφ_map).fun_comp hab_prod
  have hz_eq : (fun ω (_ : Fin 1) => z ω) = vartheta1 2 ∘ (fun ω => φ (a ω, b ω)) := rfl
  rw [hz_eq]
  exact (HasLaw.mk (measurable_vartheta1 2).aemeasurable
    (map_vartheta1_hypercubeMeasure 2)).fun_comp hcube_law

/-- **Lemma 1 (Vector form)**: if $a_1, \ldots, a_{T-1}, b_1, \ldots, b_{T-1}$ are independent
$\mathcal{U}(0, 1)$ random variables, then $\mathbf{z} = \vartheta_1(\mathbf{a}, \mathbf{b})$ has
independent $\mathcal{N}(0, 1/2)$ real and imaginary parts at every coordinate and joint law
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_{T-1})$. -/
theorem lemma_twofold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (T : ℕ)
    {a b : Fin (T - 1) → Ω → ℝ} (hindep : iIndepFun (Sum.elim a b) P)
    (ha : ∀ k, HasLaw (a k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hb : ∀ k, HasLaw (b k) (TauCeti.Probability.uniformMeasure 0 1) P) :
    let Z : Ω → Fin (T - 1) → ℂ := fun ω => vartheta1 T (fun k => a k ω, fun k => b k ω)
    (∀ k, HasLaw (fun ω => (Z ω k).re) (gaussianReal 0 (1 / 2)) P) ∧
      (∀ k, HasLaw (fun ω => (Z ω k).im) (gaussianReal 0 (1 / 2)) P) ∧
      (∀ k, IndepFun (fun ω => (Z ω k).re) (fun ω => (Z ω k).im) P) ∧
      (∀ k, HasLaw (fun ω (_ : Fin 1) => Z ω k)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) P) ∧
      HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin (T - 1) → ℂ) 1) P := by
  intro Z
  have hcomp := fun k => lemma_twofold_component (ha k) (hb k) (hindep.indepFun Sum.inl_ne_inr)
  refine ⟨fun k => (hcomp k).1, fun k => (hcomp k).2.1, fun k => (hcomp k).2.2.1,
    fun k => (hcomp k).2.2.2, ?_⟩
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let U := volume.restrict (Ioo (0 : ℝ) 1)
  have hU : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hpi_law : HasLaw (fun ω (i : Fin (T - 1) ⊕ Fin (T - 1)) => Sum.elim a b i ω)
      (Measure.pi fun _ : Fin (T - 1) ⊕ Fin (T - 1) => U) P := by
    refine hindep.hasLaw_pi fun i => ?_
    rcases i with k | k
    · simpa [uniformMeasure_zero_one_eq_restrict_Ioo] using ha k
    · simpa [uniformMeasure_zero_one_eq_restrict_Ioo] using hb k
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (T - 1) ⊕ Fin (T - 1) => ℝ)
  have he_mp : MeasurePreserving e
      (Measure.pi fun _ : Fin (T - 1) ⊕ Fin (T - 1) => U)
      ((Measure.pi fun _ : Fin (T - 1) => U).prod (Measure.pi fun _ : Fin (T - 1) => U)) :=
    measurePreserving_sumPiEquivProdPi fun _ => U
  have hpair_law : HasLaw (fun ω => (fun k => a k ω, fun k => b k ω)) (hypercubeMeasure T) P := by
    have h1 : HasLaw (fun ω => e (fun i => Sum.elim a b i ω)) (hypercubeMeasure T) P :=
      (HasLaw.mk e.measurable.aemeasurable
        (he_mp.map_eq.trans (hypercubeMeasure_eq_prod_pi T).symm)).fun_comp hpi_law
    have hfun : (fun ω => e (fun i => Sum.elim a b i ω)) =
        fun ω => (fun k => a k ω, fun k => b k ω) := by
      funext ω
      dsimp [e]
      rw [MeasurableEquiv.coe_sumPiEquivProdPi]
      exact Prod.ext (funext fun k => rfl) (funext fun k => rfl)
    rwa [hfun] at h1
  exact (HasLaw.mk (measurable_vartheta1 T).aemeasurable
    (map_vartheta1_hypercubeMeasure T)).fun_comp hpair_law

end Papers.arxiv_2209_04172
