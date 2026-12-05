module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Meerson, G. Oshanin, "Geometrical optics
   of large deviations of fractional Brownian motion", arXiv:2204.01112 (v1),
   https://arxiv.org/abs/2204.01112, DOI: https://doi.org/10.1103/PhysRevE.105.064137. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.Schilder.LDP
public import PaperLib.Probability.LargeDeviations.Schilder.RKHS
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import PaperLib.Analysis.InnerProductSpace.HalfSpaceProjection
public import PaperLib.Probability.StochasticProcess.ScaledFbm
public import PaperLib.Probability.StochasticProcess.ScaledFbmRKHS
public import TauCeti.Probability.LargeDeviations.Basic

import PaperLib.Probability.LargeDeviations.Schilder.Dyadic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance

/-!
# Action Functional and Schilder Large-Deviation Bridge for Two-Sided fBM

This module formalizes the geometrical-optics action functional `fbmAction` on the two-sided
fractional Brownian motion Cameron--Martin space `ScaledFbmRKHS D H` (`arXiv:2204.01112v1`, Sec. 2,
Eqs. (1)--(5)), its one-sided counterpart `oneSidedFbmAction` (Sec. 5, Eqs. (51)--(52)), the
isometric embedding between the restricted interval RKHS `KernelRKHSOn` and `ScaledFbmRKHS D H`,
self-similarity scaling and Gaussian path-law equality on compact intervals, and the Schilder
large-deviation sandwich principle used throughout the paper.

## Main declarations

- `Papers.«arxiv-2204.01112».fbmAction`, `Papers.«arxiv-2204.01112».oneSidedFbmAction`:
  geometrical-optics quadratic action functional `S[f] = (1 / 2) * ‖f‖ ^ 2`.
- `Papers.«arxiv-2204.01112».fbmKernelRKHSOnToFbmRKHS`: canonical linear isometry embedding
  `KernelRKHSOn (scaledTwoSidedFbmCov D H) _ a b` into `ScaledFbmRKHS D H`.
- `Papers.«arxiv-2204.01112».schilderRate_restrictToIcc_eq_of_mem_range`,
  `Papers.«arxiv-2204.01112».schilderRate_ge_of_fbmAction_le`: exact Schilder rate evaluation
  for optimal paths and lower-bound transfer from `ScaledFbmRKHS D H` to `C(Icc a b, ℝ)`.
- `Papers.«arxiv-2204.01112».isTwoSidedFBM_scale_time`,
  `Papers.«arxiv-2204.01112».isTwoSidedFBM_scale_space`,
  `Papers.«arxiv-2204.01112».map_restrictToIcc_eq_of_isGaussianProcess`,
  `Papers.«arxiv-2204.01112».fbm_schilder_hasLDP`,
  `Papers.«arxiv-2204.01112».tendsto_real_mul_log_prob_of_sandwich_kernel`,
  `Papers.«arxiv-2204.01112».tendsto_real_mul_log_prob_of_sandwich`: self-similarity, path-law
  invariance, and Schilder logarithmic tail asymptotics for continuous Gaussian processes and
  two-sided fractional Brownian motion.

## Source correspondence (`arXiv:2204.01112v1`, `MO_resubmission1.tex`)

- Section 2 (`\label{fBmoptics}`), Eqs. (`\ref{kappa}`)--(`\ref{Pgeneral}`): `fbmAction`,
  `fbmKernelRKHSOnToFbmRKHS`, `schilderRate_restrictToIcc_eq_of_mem_range`,
  `schilderRate_ge_of_fbmAction_le`, `fbm_schilder_hasLDP`,
  `tendsto_real_mul_log_prob_of_sandwich`.
- Section 5 (`\label{discussion}`), Eqs. (`\ref{actiongeneral1}`)--(`\ref{inverse1}`):
  `oneSidedFbmAction`, `fbmAction_oneSidedToTwoSidedRKHS`.
-/

public section

namespace Papers.arxiv_2204_01112

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory.Schilder

section ActionFunctional

/-- The geometrical-optics action functional `S[f] = (1 / 2) * ‖f‖ ^ 2` on the two-sided
fractional Brownian motion Cameron--Martin space `ScaledFbmRKHS D H`. -/
@[expose] noncomputable def fbmAction (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (f : ScaledFbmRKHS D H) : ℝ :=
  (1 / 2 : ℝ) * ‖f‖ ^ 2

/-- Definitional expansion of `fbmAction`. -/
theorem fbmAction_def (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (f : ScaledFbmRKHS D H) :
    fbmAction D H f = (1 / 2 : ℝ) * ‖f‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `fbmAction`. -/
@[simp, grind =]
theorem fbmAction_apply (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (f : ScaledFbmRKHS D H) :
    fbmAction D H f = (1 / 2 : ℝ) * ‖f‖ ^ 2 := rfl

/-- Nonnegativity of `fbmAction`. -/
theorem fbmAction_nonneg (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (f : ScaledFbmRKHS D H) :
    0 ≤ fbmAction D H f := by
  rw [fbmAction_apply]; positivity

/-- `fbmAction` vanishes if and only if `f = 0`. -/
theorem fbmAction_eq_zero_iff (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (f : ScaledFbmRKHS D H) :
    fbmAction D H f = 0 ↔ f = 0 := by
  rw [fbmAction_apply]
  simp

/-- Quadratic scaling of `fbmAction` under scalar multiplication. -/
theorem fbmAction_smul (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (c : ℝ) (f : ScaledFbmRKHS D H) :
    fbmAction D H (c • f) = c ^ 2 * fbmAction D H f := by
  simp only [fbmAction_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Orthogonal expansion of `fbmAction D H f` around any reference element `g : ScaledFbmRKHS D
H`. -/
theorem fbmAction_sub_eq (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (f g : ScaledFbmRKHS D H) :
    fbmAction D H f = fbmAction D H g + ⟪g, f - g⟫ + fbmAction D H (f - g) := by
  have hnorm : ‖f‖ ^ 2 = ‖g‖ ^ 2 + 2 * ⟪g, f - g⟫ + ‖f - g‖ ^ 2 := by
    conv_lhs => rw [show f = g + (f - g) by abel]
    rw [norm_add_sq_real]
  simp only [fbmAction_apply, hnorm]
  ring

/-- Invariance of `fbmAction` under unitary time-reversal `scaledFbmRevIso`. -/
theorem fbmAction_fbmRevIso (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (t₀ : ℝ) (f : ScaledFbmRKHS D H) :
    fbmAction D H (scaledFbmRevIso D H hH t₀ f) = fbmAction D H f := by
  simp [fbmAction_apply]

/-- Invariance of `fbmAction` under unitary time-shift `scaledFbmShiftIso`. -/
theorem fbmAction_fbmShiftIso (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (t₀ : ℝ) (f : ScaledFbmRKHS D H) :
    fbmAction D H (scaledFbmShiftIso D H hH t₀ f) = fbmAction D H f := by
  simp [fbmAction_apply]

/-- The one-sided geometrical-optics action functional `S[f] = (1 / 2) * ‖f‖ ^ 2` on
`ScaledOneSidedFbmRKHS D H`. -/
@[expose] noncomputable def oneSidedFbmAction (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef] (f : ScaledOneSidedFbmRKHS D H) : ℝ :=
  (1 / 2 : ℝ) * ‖f‖ ^ 2

/-- Definitional expansion of `oneSidedFbmAction`. -/
theorem oneSidedFbmAction_def (D H : ℝ) [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    (f : ScaledOneSidedFbmRKHS D H) :
    oneSidedFbmAction D H f = (1 / 2 : ℝ) * ‖f‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `oneSidedFbmAction`. -/
@[simp, grind =]
theorem oneSidedFbmAction_apply (D H : ℝ) [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    (f : ScaledOneSidedFbmRKHS D H) :
    oneSidedFbmAction D H f = (1 / 2 : ℝ) * ‖f‖ ^ 2 := rfl

/-- Nonnegativity of `oneSidedFbmAction`. -/
theorem oneSidedFbmAction_nonneg (D H : ℝ) [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    (f : ScaledOneSidedFbmRKHS D H) :
    0 ≤ oneSidedFbmAction D H f := by
  rw [oneSidedFbmAction_apply]; positivity

/-- `oneSidedFbmAction` vanishes if and only if `f = 0`. -/
theorem oneSidedFbmAction_eq_zero_iff (D H : ℝ) [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
    (f : ScaledOneSidedFbmRKHS D H) :
    oneSidedFbmAction D H f = 0 ↔ f = 0 := by
  rw [oneSidedFbmAction_apply]
  simp

/-- Preservation of action under the canonical isometric embedding `scaledOneSidedToTwoSidedRKHS`.
-/
theorem fbmAction_oneSidedToTwoSidedRKHS (D H : ℝ)
    [Fact (scaledOneSidedFbmOpKernel D H).PosSemidef]
      [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (g : ScaledOneSidedFbmRKHS D H) :
    fbmAction D H (scaledOneSidedToTwoSidedRKHS D H g) = oneSidedFbmAction D H g := by
  simp [fbmAction_apply, oneSidedFbmAction_apply]

end ActionFunctional

section IntervalRKHSBridge

private lemma dense_span_kernelRKHSOn {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ) (a b : ℝ) :
    (Submodule.span ℝ (Set.range fun t : Icc a b ↦
      RKHS.kerFun (KernelRKHSOn κ hκ a b) t 1)).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.dense_iff_topologicalClosure_eq_top]
  refine top_unique ((RKHS.kerFun_dense (KernelRKHSOn κ hκ a b)) ▸
    Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
  rintro _ ⟨t, v, rfl⟩
  rw [show RKHS.kerFun (KernelRKHSOn κ hκ a b) t v =
      v • RKHS.kerFun (KernelRKHSOn κ hκ a b) t 1 by
    simpa using map_smul (RKHS.kerFun (KernelRKHSOn κ hκ a b) t) v 1]
  exact Submodule.smul_mem _ v (Submodule.subset_span ⟨t, rfl⟩)

private lemma posSemidef_twoSidedFbmCov_Icc {D H : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1)
    (a b : ℝ) :
    Matrix.PosSemidef (fun s t : Icc a b ↦ scaledTwoSidedFbmCov D H (s : ℝ) (t : ℝ)) := by
  have hκ := isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1
  refine ⟨Matrix.IsHermitian.ext fun s t ↦ by simpa using scaledTwoSidedFbmCov_symm D H t.1 s.1,
    fun c ↦ ?_⟩
  let I : Finset (Icc a b) := c.support
  rw [show (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * scaledTwoSidedFbmCov D H (i : ℝ)
    (j : ℝ) * cj) =
      star (fun i : I ↦ c i) ⬝ᵥ
        Matrix.mulVec (Matrix.of fun i j : I ↦ scaledTwoSidedFbmCov D H (i.1 : ℝ) (j.1 : ℝ))
          (fun i : I ↦ c i) from by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finsupp.sum]
    rw [← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort I, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact ((isCovarianceKernel_iff.1 (hκ.comp Subtype.val)) I).dotProduct_mulVec_nonneg
    (fun i : I ↦ c i)

/-- Canonical linear isometry embedding `KernelRKHSOn (scaledTwoSidedFbmCov D H) _ a b` into
`ScaledFbmRKHS D H` by extending `RKHS.kerFun t 1 ↦ scaledFbmKer D H t.1`. -/
noncomputable def fbmKernelRKHSOnToFbmRKHS (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1) (a b : ℝ) :
    KernelRKHSOn (scaledTwoSidedFbmCov D H)
      (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1) a b →ₗᵢ[ℝ]
      ScaledFbmRKHS D H :=
  let hκ := isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1
  let hK := posSemidef_twoSidedFbmCov_Icc hD hH0 hH1 a b
  let eqv := Matrix.PosSemidef.kolmogorovEquiv hK
    (fun t : Icc a b ↦ RKHS.kerFun (KernelRKHSOn (scaledTwoSidedFbmCov D H) hκ a b) t 1)
    (fun s t ↦ by rw [inner_kerFun_kernelRKHSOn, scaledTwoSidedFbmCov_symm])
    (dense_span_kernelRKHSOn hκ a b)
  let iso := Matrix.PosSemidef.kolmogorovIsometry hK (fun t : Icc a b ↦ scaledFbmKer D H (t : ℝ))
    (fun s t ↦ by rw [inner_scaledFbmKer_scaledFbmKer, scaledTwoSidedFbmCov_symm])
  iso.comp eqv.symm.toLinearIsometry

/-- Action of `fbmKernelRKHSOnToFbmRKHS` on reproducing kernel elements `RKHS.kerFun t 1`. -/
@[simp]
theorem fbmKernelRKHSOnToFbmRKHS_kerFun (D H : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1) (a b : ℝ) (t : Icc a b) :
    fbmKernelRKHSOnToFbmRKHS D H hD hH0 hH1 a b
        (RKHS.kerFun (KernelRKHSOn (scaledTwoSidedFbmCov D H)
          (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1) a b) t 1) =
      scaledFbmKer D H (t : ℝ) := by
  let hκ := isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1
  let hK := posSemidef_twoSidedFbmCov_Icc hD hH0 hH1 a b
  dsimp only [fbmKernelRKHSOnToFbmRKHS, LinearIsometry.comp_apply, LinearIsometryEquiv.coe_coe]
  have h1 : (Matrix.PosSemidef.kolmogorovEquiv hK
      (fun s : Icc a b ↦ RKHS.kerFun (KernelRKHSOn (scaledTwoSidedFbmCov D H) hκ a b) s 1)
      (fun s u ↦ by rw [inner_kerFun_kernelRKHSOn, scaledTwoSidedFbmCov_symm])
      (dense_span_kernelRKHSOn hκ a b)).symm
      (RKHS.kerFun (KernelRKHSOn (scaledTwoSidedFbmCov D H) hκ a b) t 1) =
      Matrix.PosSemidef.kolmogorovFeature hK t := by
    rw [LinearIsometryEquiv.symm_apply_eq, Matrix.PosSemidef.kolmogorovEquiv_apply]
  exact (congrArg _ h1).trans (Matrix.PosSemidef.kolmogorovIsometry_apply hK _ _ t)

/-- Pointwise evaluation agreement on `Icc a b` between `kernelRKHSOnEmb` and
`fbmKernelRKHSOnToFbmRKHS`. -/
theorem kernelRKHSOnEmb_fbmKernelRKHSOnToFbmRKHS_apply (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1) (a b : ℝ)
    (h : KernelRKHSOn (scaledTwoSidedFbmCov D H)
      (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1) a b)
    (t : Icc a b) :
    kernelRKHSOnEmb (scaledTwoSidedFbmCov D H) (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1)
      (continuous_scaledTwoSidedFbmCov D hH0) a b h t =
      (fbmKernelRKHSOnToFbmRKHS D H hD hH0 hH1 a b h) (t : ℝ) := by
  rw [kernelRKHSOnEmb_apply, ← scaledFbmKer_inner D H (t : ℝ),
    ← fbmKernelRKHSOnToFbmRKHS_kerFun D H hD hH0 hH1 a b t,
    (fbmKernelRKHSOnToFbmRKHS D H hD hH0 hH1 a b).inner_map_map, RKHS.kerFun_inner]
  simp

/-- Every `scaledFbmKer D H t` with `t ∈ Icc a b` lies in the range of `fbmKernelRKHSOnToFbmRKHS`.
-/
theorem scaledFbmKer_mem_range_fbmKernelRKHSOnToFbmRKHS (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1) (a b : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    scaledFbmKer D H t ∈
      LinearMap.range (fbmKernelRKHSOnToFbmRKHS D H hD hH0 hH1 a b).toLinearMap :=
  ⟨RKHS.kerFun (KernelRKHSOn (scaledTwoSidedFbmCov D H)
    (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1) a b) ⟨t, ht⟩ 1,
    fbmKernelRKHSOnToFbmRKHS_kerFun D H hD hH0 hH1 a b ⟨t, ht⟩⟩

/-- Every `scaledFbmAreaKer D H c d` with `Icc c d ⊆ Icc a b` lies in the range of
`fbmKernelRKHSOnToFbmRKHS`. -/
theorem scaledFbmAreaKer_mem_range_fbmKernelRKHSOnToFbmRKHS (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1) (a b : ℝ) {c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    scaledFbmAreaKer D H c d ∈
      LinearMap.range (fbmKernelRKHSOnToFbmRKHS D H hD hH0 hH1 a b).toLinearMap := by
  have hab : a ≤ b := hc.1.trans hc.2
  let hκ := isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1
  let ι := fbmKernelRKHSOnToFbmRKHS D H hD hH0 hH1 a b
  let g : ℝ → KernelRKHSOn (scaledTwoSidedFbmCov D H) hκ a b := fun t ↦
    RKHS.kerFun (KernelRKHSOn (scaledTwoSidedFbmCov D H) hκ a b) (Set.projIcc a b hab t) 1
  have hg_cont : Continuous g :=
    (((RKHS.continuous_kernel_iff_continuous_kerFun _).mp
      (continuous_kernel_kernelRKHSOn hκ (continuous_scaledTwoSidedFbmCov D hH0) a b)).clm_apply
      continuous_const).comp continuous_projIcc
  have hg_eq : EqOn (fun t ↦ ι.toContinuousLinearMap (g t)) (scaledFbmKer D H) (uIcc c d) :=
    fun t ht ↦ by
    have ht_ab : t ∈ Icc a b := uIcc_subset_Icc hc hd ht
    simp only [g, ι, LinearIsometry.coe_toContinuousLinearMap,
      fbmKernelRKHSOnToFbmRKHS_kerFun, Set.projIcc_of_mem hab ht_ab]
  refine ⟨∫ t in c..d, g t, ?_⟩
  rw [LinearIsometry.coe_toLinearMap,
    ← LinearIsometry.coe_toContinuousLinearMap,
    ← ContinuousLinearMap.intervalIntegral_comp_comm ι.toContinuousLinearMap
      hg_cont.continuousOn.intervalIntegrable,
    intervalIntegral.integral_congr hg_eq, ← scaledFbmAreaKer_def]

/-- Exact Schilder rate formula for any `f : ScaledFbmRKHS D H` in the range of
`fbmKernelRKHSOnToFbmRKHS D H hD hH0 hH1 a b`. -/
theorem schilderRate_restrictToIcc_eq_of_mem_range (D H : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1) (a b : ℝ) {f : ScaledFbmRKHS D H}
    (hf : f ∈ LinearMap.range (fbmKernelRKHSOnToFbmRKHS D H hD hH0 hH1 a b).toLinearMap) :
    schilderRate (scaledTwoSidedFbmCov D H) (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1)
      (continuous_scaledTwoSidedFbmCov D hH0) a b
      (restrictToIcc a b f (continuous_of_mem_scaledFbmRKHS hH0 f)) =
      ENNReal.ofReal (fbmAction D H f) := by
  obtain ⟨h, hh⟩ := hf
  subst hh
  dsimp only [LinearIsometry.coe_toLinearMap]
  have heq : restrictToIcc a b (fbmKernelRKHSOnToFbmRKHS D H hD hH0 hH1 a b h)
      (continuous_of_mem_scaledFbmRKHS hH0 _) =
      kernelRKHSOnEmb (scaledTwoSidedFbmCov D H)
        (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1)
        (continuous_scaledTwoSidedFbmCov D hH0) a b h := by
    ext t
    rw [restrictToIcc_apply, kernelRKHSOnEmb_fbmKernelRKHSOnToFbmRKHS_apply]
  rw [heq, schilderRate_apply_rkhs, fbmAction_apply,
    (fbmKernelRKHSOnToFbmRKHS D H hD hH0 hH1 a b).norm_map]
  congr 1; ring

/-- General lower-bound transfer from `ScaledFbmRKHS D H` to `schilderRate`: if every `f :
ScaledFbmRKHS D H`
agreeing with `g` on `Icc a b` satisfies `c ≤ fbmAction D H f`, then
`ENNReal.ofReal c ≤ schilderRate (scaledTwoSidedFbmCov D H) ... a b g`. -/
theorem schilderRate_ge_of_fbmAction_le (D H : ℝ) (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1)
    (a b : ℝ) (g : C(Icc a b, ℝ)) (c : ℝ)
    (hc : ∀ [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (f : ScaledFbmRKHS D H),
      (∀ t : Icc a b, f t.1 = g t) → c ≤ fbmAction D H f) :
    ENNReal.ofReal c ≤
      schilderRate (scaledTwoSidedFbmCov D H) (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1)
        (continuous_scaledTwoSidedFbmCov D hH0) a b g := by
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD hH0 hH1⟩
  let hκ := isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1
  let hκ_cont := continuous_scaledTwoSidedFbmCov D hH0
  by_cases hmem : g ∈ Set.range (kernelRKHSOnEmb (scaledTwoSidedFbmCov D H) hκ hκ_cont a b)
  · obtain ⟨h, rfl⟩ := hmem
    rw [schilderRate_apply_rkhs]
    let f := fbmKernelRKHSOnToFbmRKHS D H hD hH0 hH1 a b h
    have hf_eq : ∀ t : Icc a b, f t.1 =
        kernelRKHSOnEmb (scaledTwoSidedFbmCov D H) hκ hκ_cont a b h t := fun t ↦
      (kernelRKHSOnEmb_fbmKernelRKHSOnToFbmRKHS_apply D H hD hH0 hH1 a b h t).symm
    have hact : c ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
      simpa [f, fbmAction_apply, (fbmKernelRKHSOnToFbmRKHS D H hD hH0 hH1 a b).norm_map] using
        hc f hf_eq
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [schilderRate_eq_top_of_not_mem_range (scaledTwoSidedFbmCov D H) hκ hκ_cont a b hmem]
    exact le_top

end IntervalRKHSBridge

section ScalingAndSchilderLDP

/-- Time-rescaling self-similarity of two-sided fBM: if `X` is a two-sided fBM with scale `D`
and Hurst parameter `H`, then for every `α > 0`, `t ↦ X (α * t)` is a two-sided fBM with
scale `α ^ (2 * H) * D` and Hurst parameter `H`. -/
theorem isTwoSidedFBM_scale_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P)
    {α : ℝ} (hα : 0 < α) :
    IsScaledTwoSidedFBM (α ^ (2 * H) * D) H (fun t ω ↦ X (α * t) ω) P where
  isGaussianProcess := ⟨fun I ↦ by
    have hg := hX.isGaussianProcess.hasGaussianLaw (I.image (fun t : ℝ ↦ α * t))
    let f : ((I.image (fun t : ℝ ↦ α * t)) → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun := fun v t ↦ v ⟨α * t.1, Finset.mem_image_of_mem _ t.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun t ↦ continuous_apply _ }
    exact hg.map f⟩
  integral_eval t := hX.integral_eval (α * t)
  covariance_eval s t := by
    rw [hX.covariance_eval (α * s) (α * t), scaledTwoSidedFbmCov_scale, abs_of_pos hα]
    simp only [scaledTwoSidedFbmCov_apply]
    ring
  ae_continuous := by
    filter_upwards [hX.ae_continuous] with ω hω
    exact hω.comp (continuous_const.mul continuous_id)

/-- Space-rescaling of two-sided fBM: if `X` is a two-sided fBM with scale `D` and Hurst
parameter `H`, then for every `c : ℝ`, `t ↦ c * X t` is a two-sided fBM with scale `c ^ 2 * D`
and Hurst parameter `H`. -/
theorem isTwoSidedFBM_scale_space {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P) (c : ℝ) :
    IsScaledTwoSidedFBM (c ^ 2 * D) H (fun t ω ↦ c * X t ω) P where
  isGaussianProcess := ⟨fun I ↦ by
    have hg := hX.isGaussianProcess.hasGaussianLaw I
    let f : (I → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun := fun v t ↦ c * v t
        map_add' := fun _ _ ↦ by ext t; simp [mul_add]
        map_smul' := fun _ _ ↦ by ext t; simp [mul_left_comm]
        cont := continuous_pi fun t ↦ continuous_const.mul (continuous_apply t) }
    exact hg.map f⟩
  integral_eval t := by
    rw [integral_const_mul, hX.integral_eval t, mul_zero]
  covariance_eval s t := by
    change cov[c • X s, c • X t; P] = _
    rw [covariance_smul_left, covariance_smul_right, hX.covariance_eval s t,
      scaledTwoSidedFbmCov_apply, scaledTwoSidedFbmCov_apply]
    ring
  ae_continuous := by
    filter_upwards [hX.ae_continuous] with ω hω
    exact continuous_const.mul hω

private lemma exists_measurable_continuous_modification {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : ℝ → Ω → ℝ}
    (hX₀_meas : ∀ t, AEMeasurable (X₀ t) P) (hX₀_cont : ∀ ω, Continuous (X₀ · ω)) :
    ∃ (N : Set Ω) (X : ℝ → Ω → ℝ),
      MeasurableSet N ∧ P N = 0 ∧
      (∀ t, Measurable (X t)) ∧ (∀ ω, Continuous (X · ω)) ∧
      (∀ ω ∉ N, ∀ t, X t ω = X₀ t ω) := by
  classical
  let Y : ℚ → Ω → ℝ := fun q ↦ (hX₀_meas (q : ℝ)).mk (X₀ (q : ℝ))
  have hY_meas : ∀ q : ℚ, Measurable (Y q) := fun q ↦ (hX₀_meas (q : ℝ)).measurable_mk
  have hN_ex : ∀ q : ℚ, ∃ Nq : Set Ω,
      {ω | X₀ (q : ℝ) ω = Y q ω}ᶜ ⊆ Nq ∧ MeasurableSet Nq ∧ P Nq = 0 := fun q ↦
    exists_measurable_superset_of_null (ae_iff.mp (hX₀_meas (q : ℝ)).ae_eq_mk)
  choose Nq hNq_sub hNq_meas hNq_zero using hN_ex
  let N : Set Ω := ⋃ q : ℚ, Nq q
  have hN_meas : MeasurableSet N := MeasurableSet.iUnion hNq_meas
  have hN_zero : P N = 0 := measure_iUnion_null hNq_zero
  let X : ℝ → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else X₀ t ω
  refine ⟨N, X, hN_meas, hN_zero, fun t ↦ ?_, fun ω ↦ ?_, fun ω hω t ↦ ite_eq_right hω⟩
  · have hrat : ∀ n : ℕ, ∃ q : ℚ, dist t (q : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦
      Rat.denseRange_cast.exists_dist_lt t (one_div_pos.mpr (Nat.cast_add_one_pos n))
    choose q hq using hrat
    have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 t) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun _ ↦ dist_nonneg)
        (fun n ↦ ?_) ?_
      · rw [dist_comm]; exact (hq n).le
      · have h_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simp only [one_div]
        exact tendsto_inv_atTop_zero.comp h_atTop
    let Z : ℕ → Ω → ℝ := fun n ω ↦ if ω ∈ N then 0 else Y (q n) ω
    have hZ_meas : ∀ n : ℕ, Measurable (Z n) := fun n ↦
      Measurable.ite hN_meas measurable_const (hY_meas (q n))
    have hZ_lim : Tendsto Z atTop (𝓝 (X t)) := by
      rw [tendsto_pi_nhds]
      intro ω
      by_cases hω : ω ∈ N
      · simp [Z, X, hω]
      · have h_eq : ∀ n : ℕ, Z n ω = X₀ (q n : ℝ) ω := fun n ↦ by
          have hmem : X₀ (q n : ℝ) ω = Y (q n) ω := by
            by_contra hne
            exact hω (Set.mem_iUnion.mpr ⟨q n, hNq_sub (q n) hne⟩)
          simp [Z, hω, hmem]
        simp_rw [h_eq, X, ite_eq_right hω]
        exact (hX₀_cont ω).continuousAt.tendsto.comp hq_lim
    exact measurable_of_tendsto_metrizable hZ_meas hZ_lim
  · by_cases hω : ω ∈ N
    · simpa [X, hω] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
    · simpa [X, hω] using hX₀_cont ω

private lemma covariance_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ g₁ g₂ : Ω → ℝ} (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  exact integral_congr_ae (hf.mp (hg.mono fun ω hωg hωf ↦ by dsimp only; rw [hωf, hωg]))

private lemma map_restrictToIcc_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℝ → Ω → ℝ} (hXY : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω)
    (hX_cont : ∀ ω, Continuous (X · ω)) (hY_cont : ∀ ω, Continuous (Y · ω))
    (a b : ℝ) (ε : ℝ) :
    P.map (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω)) =
      P.map (fun ω ↦ √ε • restrictToIcc a b (Y · ω) (hY_cont ω)) := by
  refine Measure.map_congr ?_
  filter_upwards [hXY] with ω hω
  congr 1
  ext t
  exact hω t.1

/-- **Schilder's Large Deviation Principle for general continuous centered Gaussian processes** on
`C(Icc a b, ℝ)` with continuous covariance kernel `κ`. -/
theorem kernel_schilder_hasLDP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2))
    {a b : ℝ} (hab : a < b) {X : ℝ → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hm : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hcov : ∀ s t, cov[X s, X t; P] = κ s t) (hX_cont : ∀ ω, Continuous (X · ω)) :
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal
      (fun ε : ℝ ↦ P.map (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω)))
      (schilderRate κ hκ hκ_cont a b) := by
  obtain ⟨N, X', _, hN_zero, hX'_meas, hX'_cont, hX'_eq⟩ :=
    exists_measurable_continuous_modification (fun t ↦ hX.aemeasurable t) hX_cont
  have hN_ae : ∀ᵐ ω ∂P, ω ∉ N := compl_mem_ae_iff.mpr hN_zero
  have hmod : IsModification P X X' :=
    isModification_iff.mpr fun t ↦ hN_ae.mono fun ω hω ↦ (hX'_eq ω hω t).symm
  have hX' : IsGaussianProcess X' P := hX.congr hmod
  have hm' : ∀ t, ∫ ω, X' t ω ∂P = 0 := fun t ↦ by
    rw [← integral_congr_ae (hmod t), hm t]
  have hcov' : ∀ s t, cov[X' s, X' t; P] = κ s t := fun s t ↦ by
    rw [← covariance_eq_of_ae_eq (hmod s) (hmod t), hcov s t]
  have hmap : (fun ε : ℝ ↦ P.map (fun ω ↦ √ε • restrictToIcc a b (X' · ω) (hX'_cont ω))) =
      (fun ε : ℝ ↦ P.map (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω))) :=
    funext fun ε ↦ map_restrictToIcc_eq_of_ae_eq (hN_ae.mono hX'_eq) hX'_cont hX_cont a b ε
  rw [← hmap]
  exact schilder_hasLDP hκ hκ_cont hab hX'_meas hX' hm' hcov' hX'_cont

/-- **Schilder's Large Deviation Principle for continuous two-sided fBM** on `C(Icc a b, ℝ)`. -/
theorem fbm_schilder_hasLDP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1)
    {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P)
    (hX_cont : ∀ ω, Continuous (X · ω)) {a b : ℝ} (hab : a < b) :
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal
      (fun ε : ℝ ↦ P.map (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω)))
      (schilderRate (scaledTwoSidedFbmCov D H) (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1)
        (continuous_scaledTwoSidedFbmCov D hH0) a b) :=
  kernel_schilder_hasLDP (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1)
    (continuous_scaledTwoSidedFbmCov D hH0) hab hX.isGaussianProcess
    hX.integral_eval hX.covariance_eval hX_cont

/-- Sandwich logarithmic tail asymptotic for any small-noise family of events `E ε` under a
general continuous centered Gaussian process `X` with continuous covariance kernel `κ`. -/
theorem tendsto_real_mul_log_prob_of_sandwich_kernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2))
    {a b : ℝ} (hab : a < b) {X : ℝ → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hm : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hcov : ∀ s t, cov[X s, X t; P] = κ s t) (hX_cont : ∀ ω, Continuous (X · ω))
    (E : ℝ → Set Ω) (S_star : ℝ) (hS : 0 ≤ S_star)
    (F : Set C(Icc a b, ℝ)) (hF_closed : IsClosed F)
    (hF_sub : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      E ε ⊆ (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω)) ⁻¹' F)
    (hF_rate : ∀ y ∈ F, ENNReal.ofReal S_star ≤ schilderRate κ hκ hκ_cont a b y)
    (hG_open : ∀ δ > 0, ∃ G : Set C(Icc a b, ℝ), IsOpen G ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0,
        (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω)) ⁻¹' G ⊆ E ε) ∧
      (∃ y ∈ G, schilderRate κ hκ hκ_cont a b y ≤ ENNReal.ofReal (S_star + δ))) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real (E ε))) (𝓝[>] 0) (𝓝 (-S_star)) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨N, X', _, hN_zero, hX'_meas, hX'_cont, hX'_eq⟩ :=
    exists_measurable_continuous_modification (fun t ↦ hX.aemeasurable t) hX_cont
  have hN_ae : ∀ᵐ ω ∂P, ω ∉ N := compl_mem_ae_iff.mpr hN_zero
  have hmod : IsModification P X X' :=
    isModification_iff.mpr fun t ↦ hN_ae.mono fun ω hω ↦ (hX'_eq ω hω t).symm
  have hX' : IsGaussianProcess X' P := hX.congr hmod
  have hm' : ∀ t, ∫ ω, X' t ω ∂P = 0 := fun t ↦ by
    rw [← integral_congr_ae (hmod t), hm t]
  have hcov' : ∀ s t, cov[X' s, X' t; P] = κ s t := fun s t ↦ by
    rw [← covariance_eq_of_ae_eq (hmod s) (hmod t), hcov s t]
  let rate := schilderRate κ hκ hκ_cont a b
  let Z : ℝ → Ω → C(Icc a b, ℝ) := fun ε ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω)
  let Z' : ℝ → Ω → C(Icc a b, ℝ) := fun ε ω ↦ √ε • restrictToIcc a b (X' · ω) (hX'_cont ω)
  have hZZ' : ∀ ε : ℝ, Z ε =ᵐ[P] Z' ε := fun ε ↦
    hN_ae.mono fun ω hω ↦ by simp only [Z, Z']; congr 2; ext t; exact (hX'_eq ω hω t).symm
  have hZ'_meas : ∀ ε : ℝ, Measurable (Z' ε) := fun ε ↦
    (continuous_const_smul (√ε)).measurable.comp
      (measurable_restrictToIcc_process hX'_meas hX'_cont a b)
  have hLDP := schilder_hasLDP hκ hκ_cont hab hX'_meas hX' hm' hcov' hX'_cont
  have hup_ereal :
      limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log (P (E ε))) (𝓝[>] 0) ≤
        ((-S_star : ℝ) : EReal) := by
    have h1 : limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log (P (E ε)))
        (𝓝[>] 0) ≤
        limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log (P (Z' ε ⁻¹' F)))
        (𝓝[>] 0) := by
      refine limsup_le_limsup ?_
      filter_upwards [hF_sub] with ε hsub
      have hpre_eq : P (Z ε ⁻¹' F) = P (Z' ε ⁻¹' F) :=
        measure_congr ((hZZ' ε).mono fun ω hω ↦ by simp only [Set.mem_preimage, hω])
      exact mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone ((measure_mono hsub).trans_eq hpre_eq))
        (EReal.coe_nonneg.2 (Real.toNNReal ε).2)
    have h2 : limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) *
        ENNReal.log (P (Z' ε ⁻¹' F))) (𝓝[>] 0) ≤ -((⨅ y ∈ F, rate y : ℝ≥0∞) : EReal) :=
      limsup_mul_log_prob_isClosed_of_hasLDP hZ'_meas hLDP hF_closed
    have h3 : ENNReal.ofReal S_star ≤ ⨅ y ∈ F, rate y := le_iInf₂ hF_rate
    have h4 : -((⨅ y ∈ F, rate y : ℝ≥0∞) : EReal) ≤ ((-S_star : ℝ) : EReal) := by
      calc -((⨅ y ∈ F, rate y : ℝ≥0∞) : EReal)
        _ ≤ -((ENNReal.ofReal S_star : ℝ≥0∞) : EReal) :=
            EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h3)
        _ = -((S_star : ℝ) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hS]
        _ = ((-S_star : ℝ) : EReal) := (EReal.coe_neg S_star).symm
    exact h1.trans (h2.trans h4)
  have hlow_ereal :
      ((-S_star : ℝ) : EReal) ≤
        liminf (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log (P (E ε)))
          (𝓝[>] 0) := by
    set L := liminf (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log (P (E ε)))
      (𝓝[>] 0)
    have hlt_add : ∀ δ : ℝ, 0 < δ → ((-S_star : ℝ) : EReal) < L + (δ : EReal) := by
      intro δ hδ
      obtain ⟨G, hG_isOpen, hG_sub, y₀, hy₀_mem, hy₀_le⟩ := hG_open (δ / 2) (half_pos hδ)
      have hinf_le : (⨅ y ∈ G, rate y) ≤ ENNReal.ofReal (S_star + δ / 2) :=
        (biInf_le rate hy₀_mem).trans hy₀_le
      have hlow_G : -((⨅ y ∈ G, rate y : ℝ≥0∞) : EReal) ≤
          liminf (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log (P (Z' ε ⁻¹' G)))
            (𝓝[>] 0) :=
        liminf_mul_log_prob_isOpen_of_hasLDP hZ'_meas hLDP hG_isOpen
      have hlow_E : liminf (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) *
          ENNReal.log (P (Z' ε ⁻¹' G))) (𝓝[>] 0) ≤ L := by
        refine liminf_le_liminf ?_
        filter_upwards [hG_sub] with ε hsub
        have hpre_eq : P (Z' ε ⁻¹' G) = P (Z ε ⁻¹' G) :=
          measure_congr ((hZZ' ε).mono fun ω hω ↦ by simp only [Set.mem_preimage, hω])
        exact mul_le_mul_of_nonneg_left
          (ENNReal.log_monotone (hpre_eq.trans_le (measure_mono hsub)))
          (EReal.coe_nonneg.2 (Real.toNNReal ε).2)
      have h5 : ((-S_star : ℝ) : EReal) <
          ((-(S_star + δ / 2) : ℝ) : EReal) + (δ : EReal) := by
        rw [← EReal.coe_add (-(S_star + δ / 2)) δ]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      have h6 : ((-(S_star + δ / 2) : ℝ) : EReal) ≤ -((⨅ y ∈ G, rate y : ℝ≥0∞) : EReal) := by
        calc ((-(S_star + δ / 2) : ℝ) : EReal)
          _ = -(((S_star + δ / 2 : ℝ) : EReal)) := EReal.coe_neg (S_star + δ / 2)
          _ = -((ENNReal.ofReal (S_star + δ / 2) : ℝ≥0∞) : EReal) := by
              rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith)]
          _ ≤ -((⨅ y ∈ G, rate y : ℝ≥0∞) : EReal) :=
              EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hinf_le)
      exact h5.trans_le (add_le_add_left (h6.trans (hlow_G.trans hlow_E)) (δ : EReal))
    cases hL : L using EReal.rec with
    | bot =>
      have hbot := hlt_add 1 zero_lt_one
      rw [hL, EReal.bot_add] at hbot
      exact absurd hbot (not_lt_of_ge bot_le)
    | top => exact le_top
    | coe r =>
      refine EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
      have hlt := hlt_add δ hδ
      rw [hL, ← EReal.coe_add r δ, EReal.coe_lt_coe_iff] at hlt
      exact hlt.le
  have hlim_ereal :
      Tendsto (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) * ENNReal.log (P (E ε)))
        (𝓝[>] 0) (𝓝 ((-S_star : ℝ) : EReal)) :=
    tendsto_order.2
      ⟨fun _ ha ↦ eventually_lt_of_lt_liminf (ha.trans_le hlow_ereal),
       fun _ hb ↦ eventually_lt_of_limsup_lt (hup_ereal.trans_lt hb)⟩
  rw [← EReal.tendsto_coe]
  refine hlim_ereal.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    hlim_ereal.eventually (Ioi_mem_nhds (EReal.bot_lt_coe (-S_star)))]
    with ε (hε : 0 < ε) hgt
  have hPE0 : P (E ε) ≠ 0 := by
    intro h0
    rw [h0, ENNReal.log_zero,
      EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 (Real.toNNReal_pos.2 hε)))]
      at hgt
    exact absurd hgt (lt_irrefl ⊥)
  rw [Real.coe_toNNReal ε hε.le, ENNReal.log_pos_real hPE0 (measure_ne_top P _),
    ← EReal.coe_mul]
  rfl

/-- Sandwich logarithmic tail asymptotic for any small-noise family of events `E ε` under a
continuous two-sided fractional Brownian motion `X`. -/
theorem tendsto_real_mul_log_prob_of_sandwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1)
    {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P)
    (hX_cont : ∀ ω, Continuous (X · ω)) {a b : ℝ} (hab : a < b)
    (E : ℝ → Set Ω) (S_star : ℝ) (hS : 0 ≤ S_star)
    (F : Set C(Icc a b, ℝ)) (hF_closed : IsClosed F)
    (hF_sub : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      E ε ⊆ (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω)) ⁻¹' F)
    (hF_rate : ∀ y ∈ F, ENNReal.ofReal S_star ≤
      schilderRate (scaledTwoSidedFbmCov D H) (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1)
        (continuous_scaledTwoSidedFbmCov D hH0) a b y)
    (hG_open : ∀ δ > 0, ∃ G : Set C(Icc a b, ℝ), IsOpen G ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0,
        (fun ω ↦ √ε • restrictToIcc a b (X · ω) (hX_cont ω)) ⁻¹' G ⊆ E ε) ∧
      (∃ y ∈ G, schilderRate (scaledTwoSidedFbmCov D H)
        (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1)
        (continuous_scaledTwoSidedFbmCov D hH0) a b y ≤ ENNReal.ofReal (S_star + δ))) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real (E ε))) (𝓝[>] 0) (𝓝 (-S_star)) :=
  tendsto_real_mul_log_prob_of_sandwich_kernel (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1)
    (continuous_scaledTwoSidedFbmCov D hH0) hab hX.isGaussianProcess hX.integral_eval
    hX.covariance_eval hX_cont E S_star hS F hF_closed hF_sub hF_rate hG_open

/-- Any two continuous centered Gaussian processes `U, V : ℝ → Ω → ℝ` on `(Ω, P)` with the same
covariance kernel induce the exact same Borel path measure on `C(Icc a b, ℝ)`. -/
theorem map_restrictToIcc_eq_of_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {κ : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {U V : ℝ → Ω → ℝ}
    (hU : IsGaussianProcess U P) (hmU : ∀ t, ∫ ω, U t ω ∂P = 0)
    (hcovU : ∀ s t, cov[U s, U t; P] = κ s t) (hU_cont : ∀ ω, Continuous (U · ω))
    (hV : IsGaussianProcess V P) (hmV : ∀ t, ∫ ω, V t ω ∂P = 0)
    (hcovV : ∀ s t, cov[V s, V t; P] = κ s t) (hV_cont : ∀ ω, Continuous (V · ω)) :
    P.map (fun ω ↦ restrictToIcc a b (U · ω) (hU_cont ω)) =
      P.map (fun ω ↦ restrictToIcc a b (V · ω) (hV_cont ω)) := by
  have hP : IsProbabilityMeasure P := hU.isProbabilityMeasure
  obtain ⟨NU, U', _, hNU_zero, hU'_meas, hU'_cont, hU'_eq⟩ :=
    exists_measurable_continuous_modification (fun t ↦ hU.aemeasurable t) hU_cont
  obtain ⟨NV, V', _, hNV_zero, hV'_meas, hV'_cont, hV'_eq⟩ :=
    exists_measurable_continuous_modification (fun t ↦ hV.aemeasurable t) hV_cont
  have hNU_ae : ∀ᵐ ω ∂P, ω ∉ NU := compl_mem_ae_iff.mpr hNU_zero
  have hNV_ae : ∀ᵐ ω ∂P, ω ∉ NV := compl_mem_ae_iff.mpr hNV_zero
  have hmodU : IsModification P U U' :=
    isModification_iff.mpr fun t ↦ hNU_ae.mono fun ω hω ↦ (hU'_eq ω hω t).symm
  have hmodV : IsModification P V V' :=
    isModification_iff.mpr fun t ↦ hNV_ae.mono fun ω hω ↦ (hV'_eq ω hω t).symm
  have hU' : IsGaussianProcess U' P := hU.congr hmodU
  have hV' : IsGaussianProcess V' P := hV.congr hmodV
  have hmU' : ∀ t, ∫ ω, U' t ω ∂P = 0 := fun t ↦ by rw [← integral_congr_ae (hmodU t), hmU t]
  have hmV' : ∀ t, ∫ ω, V' t ω ∂P = 0 := fun t ↦ by rw [← integral_congr_ae (hmodV t), hmV t]
  have hcovU' : ∀ s t, cov[U' s, U' t; P] = κ s t := fun s t ↦ by
    rw [← covariance_eq_of_ae_eq (hmodU s) (hmodU t), hcovU s t]
  have hcovV' : ∀ s t, cov[V' s, V' t; P] = κ s t := fun s t ↦ by
    rw [← covariance_eq_of_ae_eq (hmodV s) (hmodV t), hcovV s t]
  let ΦU : Ω → C(Icc a b, ℝ) := fun ω ↦ restrictToIcc a b (U' · ω) (hU'_cont ω)
  let ΦV : Ω → C(Icc a b, ℝ) := fun ω ↦ restrictToIcc a b (V' · ω) (hV'_cont ω)
  have hΦU_meas : Measurable ΦU := measurable_restrictToIcc_process hU'_meas hU'_cont a b
  have hΦV_meas : Measurable ΦV := measurable_restrictToIcc_process hV'_meas hV'_cont a b
  have hmapU : P.map (fun ω ↦ restrictToIcc a b (U · ω) (hU_cont ω)) = P.map ΦU := by
    have h1 := (map_restrictToIcc_eq_of_ae_eq (hNU_ae.mono hU'_eq) hU'_cont hU_cont a b 1).symm
    simpa [ΦU] using h1
  have hmapV : P.map (fun ω ↦ restrictToIcc a b (V · ω) (hV_cont ω)) = P.map ΦV := by
    have h1 := (map_restrictToIcc_eq_of_ae_eq (hNV_ae.mono hV'_eq) hV'_cont hV_cont a b 1).symm
    simpa [ΦV] using h1
  rw [hmapU, hmapV]
  have : IsFiniteMeasure (P.map ΦU) := Measure.isFiniteMeasure_map P ΦU
  have : IsFiniteMeasure (P.map ΦV) := Measure.isFiniteMeasure_map P ΦV
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  have hcharU : charFunDual (P.map ΦU) L =
      ∫ ω, Complex.exp ((L (ΦU ω) : ℝ) * Complex.I) ∂P := by
    rw [charFunDual_apply]
    exact integral_map hΦU_meas.aemeasurable (by fun_prop)
  have hcharV : charFunDual (P.map ΦV) L =
      ∫ ω, Complex.exp ((L (ΦV ω) : ℝ) * Complex.I) ∂P := by
    rw [charFunDual_apply]
    exact integral_map hΦV_meas.aemeasurable (by fun_prop)
  have happrox_eq : ∀ m : ℕ,
      (∫ ω, Complex.exp ((L (dyadicPiecewiseLinear a b m (ΦU ω)) : ℝ) * Complex.I) ∂P) =
        ∫ ω, Complex.exp ((L (dyadicPiecewiseLinear a b m (ΦV ω)) : ℝ) * Complex.I) ∂P := by
    intro m
    let d : ℕ := 2 ^ m + 1
    let c : Fin d → ℝ := fun k ↦ L (dyadicHatFun a b m k)
    let t : Fin d → ℝ := dyadicGridNode a b m
    let I : Finset ℝ := Finset.univ.image t
    let lin : (I → ℝ) →L[ℝ] ℝ :=
      ∑ k : Fin d, c k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
        ⟨t k, Finset.mem_image_of_mem t (Finset.mem_univ k)⟩
    have hgauss_sum : ∀ {W : ℝ → Ω → ℝ}, IsGaussianProcess W P → (∀ s, Measurable (W s)) →
        (∀ s, ∫ ω, W s ω ∂P = 0) → (∀ s₁ s₂, cov[W s₁, W s₂; P] = κ s₁ s₂) →
        (∫ ω, Complex.exp ((∑ k : Fin d, c k * W (t k) ω : ℝ) * Complex.I) ∂P) =
          Complex.exp (-((∑ j : Fin d, ∑ k : Fin d, c j * c k * κ (t j) (t k) : ℝ) : ℂ) / 2) := by
      intro W hW hW_meas hmW hcovW
      let S : Ω → ℝ := fun ω ↦ ∑ k : Fin d, c k * W (t k) ω
      have hS_meas : Measurable S :=
        Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hW_meas (t k))
      have hg := hW.hasGaussianLaw I
      have hcomp : S = lin ∘ (fun ω ↦ I.restrict (W · ω)) := funext fun ω ↦ by
        simp [S, lin, mul_comm]
      have hS_gauss : HasGaussianLaw S P :=
        hcomp ▸ ProbabilityTheory.HasGaussianLaw.map hg lin
      have hmean : ∫ ω, S ω ∂P = 0 := by
        dsimp only [S]
        have hsum_int : ∀ s : Finset (Fin d),
            Integrable (fun ω ↦ ∑ k ∈ s, c k * W (t k) ω) P ∧
            (∫ ω, ∑ k ∈ s, c k * W (t k) ω ∂P) = ∑ k ∈ s, ∫ ω, c k * W (t k) ω ∂P := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            have ha_int : Integrable (fun ω ↦ c a * W (t a) ω) P :=
              (hW.hasGaussianLaw_eval (t a)).integrable.const_mul (c a)
            exact ⟨ha_int.add ih.1, (integral_add ha_int ih.1).trans (by rw [ih.2])⟩
        rw [(hsum_int Finset.univ).2]
        simp [integral_const_mul, hmW]
      have hvar : Var[S; P] = ∑ j : Fin d, ∑ k : Fin d, c j * c k * κ (t j) (t k) := by
        have hint : ∀ k : Fin d, MemLp (fun ω ↦ c k * W (t k) ω) 2 P := fun k ↦
          ((hW.hasGaussianLaw_eval (t k)).memLp_two).const_mul (c k)
        have hsum_memLp : ∀ s : Finset (Fin d), MemLp (fun ω ↦ ∑ k ∈ s, c k * W (t k) ω) 2 P := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact (hint a).add ih
        rw [← covariance_self hS_meas.aemeasurable]
        dsimp only [S]
        rw [covariance_fun_sum_left hint (hsum_memLp Finset.univ)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [covariance_fun_sum_right hint (hint j)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change cov[c j • W (t j), c k • W (t k); P] = _
        rw [covariance_smul_left, covariance_smul_right, hcovW (t j) (t k)]
        ring
      have hcf_lhs : charFun (P.map S) (1 : ℝ) =
          ∫ ω, Complex.exp ((S ω : ℝ) * Complex.I) ∂P := by
        rw [charFun_apply_real]
        simp only [Complex.ofReal_one, one_mul]
        exact integral_map hS_meas.aemeasurable (by fun_prop)
      have hcf : charFun (P.map S) (1 : ℝ) =
          Complex.exp (-((∑ j : Fin d, ∑ k : Fin d, c j * c k * κ (t j) (t k) : ℝ) : ℂ) / 2) := by
        rw [hS_gauss.map_eq_gaussianReal, charFun_gaussianReal, hmean,
          Real.coe_toNNReal _ (variance_nonneg S P), hvar]
        congr 1
        simp only [Complex.ofReal_zero, Complex.ofReal_one]
        ring
      exact hcf_lhs.symm.trans hcf
    have hLU : (fun ω ↦ L (dyadicPiecewiseLinear a b m (ΦU ω))) =
        fun ω ↦ ∑ k : Fin d, c k * U' (t k) ω := by
      ext ω
      rw [dyadicPiecewiseLinear_eq_hatSum hab m, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    have hLV : (fun ω ↦ L (dyadicPiecewiseLinear a b m (ΦV ω))) =
        fun ω ↦ ∑ k : Fin d, c k * V' (t k) ω := by
      ext ω
      rw [dyadicPiecewiseLinear_eq_hatSum hab m, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    simp_rw [congrFun hLU, congrFun hLV]
    rw [hgauss_sum hU' hU'_meas hmU' hcovU', hgauss_sum hV' hV'_meas hmV' hcovV']
  have hcont_exp : Continuous fun y : C(Icc a b, ℝ) ↦ Complex.exp ((L y : ℝ) * Complex.I) :=
    by fun_prop
  have htendU :
      Tendsto (fun m : ℕ ↦
        ∫ ω, Complex.exp ((L (dyadicPiecewiseLinear a b m (ΦU ω)) : ℝ) * Complex.I) ∂P)
        atTop (𝓝 (charFunDual (P.map ΦU) L)) := by
    rw [hcharU]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ hcont_exp.aestronglyMeasurable.comp_measurable
        ((dyadicPiecewiseLinear a b m).continuous.measurable.comp hΦU_meas))
      (integrable_const 1) (fun m ↦ .of_forall fun ω ↦ by
        rw [Complex.norm_exp_ofReal_mul_I]) (.of_forall fun ω ↦ ?_)
    exact (hcont_exp.continuousAt.tendsto).comp (tendsto_dyadicPiecewiseLinear a b (ΦU ω))
  have htendV :
      Tendsto (fun m : ℕ ↦
        ∫ ω, Complex.exp ((L (dyadicPiecewiseLinear a b m (ΦV ω)) : ℝ) * Complex.I) ∂P)
        atTop (𝓝 (charFunDual (P.map ΦV) L)) := by
    rw [hcharV]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ hcont_exp.aestronglyMeasurable.comp_measurable
        ((dyadicPiecewiseLinear a b m).continuous.measurable.comp hΦV_meas))
      (integrable_const 1) (fun m ↦ .of_forall fun ω ↦ by
        rw [Complex.norm_exp_ofReal_mul_I]) (.of_forall fun ω ↦ ?_)
    exact (hcont_exp.continuousAt.tendsto).comp (tendsto_dyadicPiecewiseLinear a b (ΦV ω))
  simp_rw [happrox_eq] at htendU
  exact tendsto_nhds_unique htendU htendV

end ScalingAndSchilderLDP

end Papers.arxiv_2204_01112
