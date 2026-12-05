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

public import Papers.arxiv_2204_01112.ActionAndSchilder

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Algebra.Order.Field

/-!
# Distribution of the Maximum of Fractional Brownian Bridge and Excursion

This module formalizes Section 3.3 of `arXiv:2204.01112v1`, deriving the geometrical-optics
optimal path, minimum action, and Schilder large-deviation tail asymptotics for the maximum `M`
of fractional Brownian bridge (fBb) and fractional Brownian excursion (fBe) on `[0, T]`.

## Main declarations

- `Papers.«arxiv-2204.01112».fbmBridge`, `Papers.«arxiv-2204.01112».fbmBridgeCov`,
  `Papers.«arxiv-2204.01112».isCovarianceKernel_fbmBridgeCov`,
  `Papers.«arxiv-2204.01112».isGaussianProcess_fbmBridge`,
  `Papers.«arxiv-2204.01112».integral_fbmBridge`, `Papers.«arxiv-2204.01112».covariance_fbmBridge`,
  `Papers.«arxiv-2204.01112».fbmBridge_schilder_hasLDP`,
  `Papers.«arxiv-2204.01112».schilderRate_fbmBridgeCov_eq`: fractional Brownian bridge process,
  Schur-complement covariance kernel, Schilder LDP, and pinned Schilder rate agreement.
- `Papers.«arxiv-2204.01112».bridgeMaxAction`,
  `Papers.«arxiv-2204.01112».bridgeMaxAction_le_threePointAction_bridge`,
  `Papers.«arxiv-2204.01112».bridgeMaxAction_le_fbmAction`: minimum action
  `M ^ 2 / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H))`, unique peak time `T / 2`, and global
  Cameron--Martin lower bound.
- `Papers.«arxiv-2204.01112».bridgeMaxLambda`, `Papers.«arxiv-2204.01112».bridgeMaxMu`,
  `Papers.«arxiv-2204.01112».bridgeMaxOptimalPath`,
  `Papers.«arxiv-2204.01112».fbmAction_bridgeMaxOptimalPath`,
  `Papers.«arxiv-2204.01112».bridgeMaxOptimalPath_symm`,
  `Papers.«arxiv-2204.01112».bridgeMaxOptimalPath_pos_on_Ioo`,
  `Papers.«arxiv-2204.01112».bridgeMaxOptimalPath_le_M`: Lagrange multipliers, optimal path `x_*`,
  midpoint symmetry, strict positivity on `(0, T)`, and global maximum `M` on `[0, T]`.
- `Papers.«arxiv-2204.01112».bridgeMaxAction_half`,
  `Papers.«arxiv-2204.01112».bridgeMaxOptimalPath_half`,
  `Papers.«arxiv-2204.01112».tendsto_bridgeMaxAction_zero`,
  `Papers.«arxiv-2204.01112».tendsto_bridgeMaxAction_one`: Brownian (`H = 1 / 2`) tent
  specialization and Hurst boundary limits `H → 0⁺` and `H → 1⁻`.
- `Papers.«arxiv-2204.01112».tendsto_fbmBridge_max_tail`,
  `Papers.«arxiv-2204.01112».tendsto_fbmBridge_max_tail_large_M`,
  `Papers.«arxiv-2204.01112».fbmBridge_pos_prob_pos`,
  `Papers.«arxiv-2204.01112».tendsto_fbmExcursion_max_tail`,
  `Papers.«arxiv-2204.01112».tendsto_fbmExcursion_max_tail_large_M`: Schilder large-deviation
  exponential tail asymptotics for the maximum of fBb and fBe.

## Source correspondence (`arXiv:2204.01112v1`, `MO_resubmission1.tex`)

- Section 3.3 (`\label{distmax}`), lines 253--289, Eqs. (`\ref{maximum}`), (`\ref{lmM}`),
  (`\ref{maximum05}`), and Fig. `\ref{max}`.
-/

public section

namespace Papers.arxiv_2204_01112

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory.Schilder

section FractionalBrownianBridge

/-- Fractional Brownian bridge process on `ℝ` pinned to `0` at time `T` via Gaussian orthogonal
projection of `X` onto `{X T}ᗮ`. -/
@[expose] noncomputable def fbmBridge {Ω : Type*} (D H T : ℝ) (X : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    ℝ :=
  X t ω - (scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T) * X T ω

/-- Definitional expansion of `fbmBridge`. -/
theorem fbmBridge_def {Ω : Type*} (D H T : ℝ) (X : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    fbmBridge D H T X t ω =
      X t ω - (scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T) * X T ω := rfl

@[grind =]
theorem fbmBridge_apply {Ω : Type*} (D H T : ℝ) (X : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    fbmBridge D H T X t ω =
      X t ω - (scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T) * X T ω := rfl

/-- At `t = 0` (`H ≠ 0`), the bridge adjustment vanishes so `fbmBridge` equals `X 0`. -/
theorem fbmBridge_eval_zero {Ω : Type*} (D : ℝ) {H : ℝ} (hH : H ≠ 0) (T : ℝ)
    (X : ℝ → Ω → ℝ) (ω : Ω) : fbmBridge D H T X 0 ω = X 0 ω := by
  simp [fbmBridge_apply, scaledTwoSidedFbmCov_zero_left D hH]

/-- Pointwise vanishing of `fbmBridge` at `t = 0` whenever `H ≠ 0` and `X 0 ω = 0`. -/
theorem fbmBridge_zero {Ω : Type*} {D H T : ℝ} {X : ℝ → Ω → ℝ} {ω : Ω}
    (hH : H ≠ 0) (hX0 : X 0 ω = 0) : fbmBridge D H T X 0 ω = 0 := by
  rw [fbmBridge_eval_zero D hH, hX0]

/-- Almost-sure vanishing of `fbmBridge` at `t = 0` for a two-sided fBM (`0 < H`). -/
theorem fbmBridge_zero_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} (hH : 0 < H) (T : ℝ) {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P) :
    ∀ᵐ ω ∂P, fbmBridge D H T X 0 ω = 0 :=
  (hX.eval_zero_ae_eq_zero hH).mono fun _ hω ↦ fbmBridge_zero hH.ne' hω

/-- Exact pinning of `fbmBridge` at `t = T` (`0 < D`, `0 < H`, `0 < T`). -/
theorem fbmBridge_self {Ω : Type*} {D H T : ℝ} (hD : 0 < D) (hH : 0 < H) (hT : 0 < T)
    (X : ℝ → Ω → ℝ) (ω : Ω) : fbmBridge D H T X T ω = 0 := by
  rw [fbmBridge_apply, div_self]
  · ring
  · rw [scaledTwoSidedFbmCov_self D hH.ne', abs_of_pos hT]; positivity

/-- Sample-path continuity of `fbmBridge` whenever `0 < H` and `t ↦ X t ω` is continuous. -/
theorem continuous_fbmBridge {Ω : Type*} (D : ℝ) {H : ℝ} (hH : 0 < H) (T : ℝ)
    {X : ℝ → Ω → ℝ} {ω : Ω} (hX : Continuous (X · ω)) :
    Continuous (fbmBridge D H T X · ω) := by
  simp only [fbmBridge_apply]
  have hcov : Continuous fun t : ℝ ↦ scaledTwoSidedFbmCov D H t T :=
    (continuous_scaledTwoSidedFbmCov D hH).comp (continuous_id.prodMk continuous_const)
  exact hX.sub ((hcov.div_const _).mul continuous_const)

/-- Schur-complement covariance kernel of the fractional Brownian bridge pinned at `T`. -/
@[expose] noncomputable def fbmBridgeCov (D H T s t : ℝ) : ℝ :=
  scaledTwoSidedFbmCov D H s t -
    scaledTwoSidedFbmCov D H s T * scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T

/-- Definitional expansion of `fbmBridgeCov`. -/
theorem fbmBridgeCov_def (D H T : ℝ) : fbmBridgeCov D H T = fun s t : ℝ ↦
    scaledTwoSidedFbmCov D H s t -
      scaledTwoSidedFbmCov D H s T * scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T :=
        rfl

@[grind =]
theorem fbmBridgeCov_apply (D H T s t : ℝ) : fbmBridgeCov D H T s t =
    scaledTwoSidedFbmCov D H s t -
      scaledTwoSidedFbmCov D H s T * scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T :=
        rfl

/-- Symmetry of `fbmBridgeCov`. -/
theorem fbmBridgeCov_symm (D H T s t : ℝ) :
    fbmBridgeCov D H T s t = fbmBridgeCov D H T t s := by
  rw [fbmBridgeCov_apply, fbmBridgeCov_apply, scaledTwoSidedFbmCov_symm D H s t]; ring

/-- Left boundary vanishing of `fbmBridgeCov` at `s = 0` (`H ≠ 0`). -/
@[simp]
theorem fbmBridgeCov_zero_left (D : ℝ) {H : ℝ} (hH : H ≠ 0) (T t : ℝ) :
    fbmBridgeCov D H T 0 t = 0 := by simp [fbmBridgeCov_apply, scaledTwoSidedFbmCov_zero_left D hH]

/-- Right boundary vanishing of `fbmBridgeCov` at `t = 0` (`H ≠ 0`). -/
@[simp]
theorem fbmBridgeCov_zero_right (D : ℝ) {H : ℝ} (hH : H ≠ 0) (T s : ℝ) :
    fbmBridgeCov D H T s 0 = 0 := by rw [fbmBridgeCov_symm, fbmBridgeCov_zero_left D hH]

/-- Left pinning of `fbmBridgeCov` at `s = T` (`0 < D`, `0 < H`, `0 < T`). -/
theorem fbmBridgeCov_self_left {D H T : ℝ} (hD : 0 < D) (hH : 0 < H) (hT : 0 < T) (t : ℝ) :
    fbmBridgeCov D H T T t = 0 := by
  have hc : scaledTwoSidedFbmCov D H T T ≠ 0 := by
    rw [scaledTwoSidedFbmCov_self D hH.ne', abs_of_pos hT]; positivity
  rw [fbmBridgeCov_apply, scaledTwoSidedFbmCov_symm D H T t, mul_div_cancel_left₀ _ hc, sub_self]

/-- Right pinning of `fbmBridgeCov` at `t = T` (`0 < D`, `0 < H`, `0 < T`). -/
theorem fbmBridgeCov_self_right {D H T : ℝ} (hD : 0 < D) (hH : 0 < H) (hT : 0 < T) (s : ℝ) :
    fbmBridgeCov D H T s T = 0 := by rw [fbmBridgeCov_symm, fbmBridgeCov_self_left hD hH hT]

/-- Joint continuity of `fbmBridgeCov D H T` on `ℝ × ℝ` for `0 < H`. -/
theorem continuous_fbmBridgeCov (D : ℝ) {H : ℝ} (hH : 0 < H) (T : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ fbmBridgeCov D H T p.1 p.2) := by
  simp only [fbmBridgeCov_apply]
  have hc1 : Continuous fun p : ℝ × ℝ ↦ scaledTwoSidedFbmCov D H p.1 T :=
    (continuous_scaledTwoSidedFbmCov D hH).comp (continuous_fst.prodMk continuous_const)
  have hc2 : Continuous fun p : ℝ × ℝ ↦ scaledTwoSidedFbmCov D H p.2 T :=
    (continuous_scaledTwoSidedFbmCov D hH).comp (continuous_snd.prodMk continuous_const)
  exact (continuous_scaledTwoSidedFbmCov D hH).sub ((hc1.mul hc2).div_const _)

private noncomputable def fbmBridgeFeature (D H T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (t : ℝ) : ScaledFbmRKHS D H :=
  scaledFbmKer D H t -
    (scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T) • scaledFbmKer D H T

private lemma inner_fbmBridgeFeature (D H T : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (s t : ℝ) :
    ⟪fbmBridgeFeature D H T s, fbmBridgeFeature D H T t⟫ = fbmBridgeCov D H T s t := by
  simp only [fbmBridgeFeature, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, inner_scaledFbmKer_scaledFbmKer, fbmBridgeCov_apply]
  rw [scaledTwoSidedFbmCov_symm D H T t]
  by_cases hc : scaledTwoSidedFbmCov D H T T = 0
  · simp [hc]
  · field_simp [hc]; ring

/-- **Positive semidefiniteness of `fbmBridgeCov`** for `0 ≤ D`, `0 < H ≤ 1`, and every `T : ℝ`. -/
theorem isCovarianceKernel_fbmBridgeCov {D H : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1)
    (T : ℝ) :
    IsCovarianceKernel (fbmBridgeCov D H T) := by
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD hH0 hH1⟩
  have heq : fbmBridgeCov D H T = fun s t : ℝ ↦
      ⟪fbmBridgeFeature D H T s, fbmBridgeFeature D H T t⟫ :=
    funext fun s ↦ funext fun t ↦ (inner_fbmBridgeFeature D H T s t).symm
  exact heq ▸ isCovarianceKernel_inner (fbmBridgeFeature D H T)

/-- If `X` is a Gaussian process under `P`, then `fbmBridge D H T X` is a Gaussian process under
`P`. -/
theorem isGaussianProcess_fbmBridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (D H T : ℝ) {X : ℝ → Ω → ℝ} (hX : IsGaussianProcess X P) :
    IsGaussianProcess (fbmBridge D H T X) P := ⟨fun I ↦ by
  classical
  let J : Finset ℝ := insert T I
  have hg := hX.hasGaussianLaw J
  let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
    { toFun := fun v t ↦
        v ⟨t.1, Finset.mem_insert_of_mem t.2⟩ -
          (scaledTwoSidedFbmCov D H t.1 T / scaledTwoSidedFbmCov D H T T) *
            v ⟨T, Finset.mem_insert_self T I⟩
      map_add' := fun u v ↦ by ext t; simp; ring
      map_smul' := fun r u ↦ by ext t; simp; ring
      cont := continuous_pi fun t ↦
        (continuous_apply _).sub (continuous_const.mul (continuous_apply _)) }
  exact hg.map L⟩

/-- Zero expectation of `fbmBridge D H T X t` under `P` for any two-sided fBM `X`. -/
theorem integral_fbmBridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P) (T t : ℝ) :
    ∫ ω, fbmBridge D H T X t ω ∂P = 0 := by
  simp_rw [fbmBridge_apply]
  rw [integral_sub (hX.integrable_eval t) ((hX.integrable_eval T).const_mul _),
    integral_const_mul, hX.integral_eval t, hX.integral_eval T]
  ring

/-- Covariance of `fbmBridge D H T X` equals `fbmBridgeCov D H T`. -/
theorem covariance_fbmBridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P) (T s t : ℝ) :
    cov[fbmBridge D H T X s, fbmBridge D H T X t; P] = fbmBridgeCov D H T s t := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let cs : ℝ := scaledTwoSidedFbmCov D H s T / scaledTwoSidedFbmCov D H T T
  let ct : ℝ := scaledTwoSidedFbmCov D H t T / scaledTwoSidedFbmCov D H T T
  have hm (u : ℝ) : MemLp (X u) 2 P := (hX.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  change cov[X s - cs • X T, X t - ct • X T; P] = fbmBridgeCov D H T s t
  rw [covariance_sub_sub (hm s) ((hm T).const_smul cs) (hm t) ((hm T).const_smul ct),
    covariance_smul_right, covariance_smul_left, covariance_smul_left, covariance_smul_right,
    hX.covariance_eval s t, hX.covariance_eval s T, hX.covariance_eval T t,
    hX.covariance_eval T T, scaledTwoSidedFbmCov_symm D H T t, fbmBridgeCov_apply]
  dsimp only [cs, ct]
  by_cases hc : scaledTwoSidedFbmCov D H T T = 0
  · simp [hc]
  · field_simp [hc]; ring

/-- **Schilder's Large Deviation Principle for the fractional Brownian bridge** on `C(Icc a b, ℝ)`.
-/
theorem fbmBridge_schilder_hasLDP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H : ℝ} (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1) (T : ℝ)
    {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P) (hX_cont : ∀ ω, Continuous (X · ω))
    {a b : ℝ} (hab : a < b) :
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal
      (fun ε : ℝ ↦ P.map (fun ω ↦ √ε •
        restrictToIcc a b (fbmBridge D H T X · ω) (continuous_fbmBridge D hH0 T (hX_cont ω))))
      (schilderRate (fbmBridgeCov D H T) (isCovarianceKernel_fbmBridgeCov hD hH0 hH1 T)
        (continuous_fbmBridgeCov D hH0 T) a b) :=
  kernel_schilder_hasLDP (isCovarianceKernel_fbmBridgeCov hD hH0 hH1 T)
    (continuous_fbmBridgeCov D hH0 T) hab (isGaussianProcess_fbmBridge D H T hX.isGaussianProcess)
    (integral_fbmBridge hX T) (covariance_fbmBridge hX T)
    (fun ω ↦ continuous_fbmBridge D hH0 T (hX_cont ω))

private lemma dense_span_kernelRKHSOn_bridge {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (a b : ℝ) :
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

private lemma posSemidef_cov_Icc {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ) (a b : ℝ) :
    Matrix.PosSemidef (fun s t : Icc a b ↦ κ (s : ℝ) (t : ℝ)) := by
  refine ⟨Matrix.IsHermitian.ext fun s t ↦ by simpa using hκ.symm t.1 s.1, fun c ↦ ?_⟩
  let I : Finset (Icc a b) := c.support
  rw [show (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * κ (i : ℝ) (j : ℝ) * cj) =
      star (fun i : I ↦ c i) ⬝ᵥ
        Matrix.mulVec (Matrix.of fun i j : I ↦ κ (i.1 : ℝ) (j.1 : ℝ)) (fun i : I ↦ c i) from by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finsupp.sum]
    rw [← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort I, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact ((isCovarianceKernel_iff.1 (hκ.comp Subtype.val)) I).dotProduct_mulVec_nonneg
    (fun i : I ↦ c i)

private noncomputable def bridgeFeatureOn (D H T : ℝ)
    (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1) (hT : 0 < T) (t : Icc (0 : ℝ) T) :
    KernelRKHSOn (scaledTwoSidedFbmCov D H)
      (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1) 0 T :=
  let hκ := isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1
  RKHS.kerFun (KernelRKHSOn (scaledTwoSidedFbmCov D H) hκ 0 T) t 1 -
    (scaledTwoSidedFbmCov D H t.1 T / scaledTwoSidedFbmCov D H T T) •
      RKHS.kerFun (KernelRKHSOn (scaledTwoSidedFbmCov D H) hκ 0 T) ⟨T, hT.le, le_rfl⟩ 1

private noncomputable def bridgeRKHSOnToFbmRKHSOn (D H T : ℝ)
    (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1) (hT : 0 < T) :
    KernelRKHSOn (fbmBridgeCov D H T) (isCovarianceKernel_fbmBridgeCov hD hH0 hH1 T) 0 T →ₗᵢ[ℝ]
      KernelRKHSOn (scaledTwoSidedFbmCov D H)
        (isCovarianceKernel_scaledTwoSidedFbmCov hD hH0 hH1) 0 T :=
  let hκB := isCovarianceKernel_fbmBridgeCov hD hH0 hH1 T
  let hKB := posSemidef_cov_Icc hκB 0 T
  have hψ : ∀ s t : Icc (0 : ℝ) T,
      ⟪bridgeFeatureOn D H T hD hH0 hH1 hT s, bridgeFeatureOn D H T hD hH0 hH1 hT t⟫ =
        fbmBridgeCov D H T s.1 t.1 := fun s t ↦ by
    simp only [bridgeFeatureOn, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, inner_kerFun_kernelRKHSOn, fbmBridgeCov_apply]
    rw [scaledTwoSidedFbmCov_symm D H T t.1]
    by_cases hc : scaledTwoSidedFbmCov D H T T = 0
    · simp [hc]
    · field_simp [hc]; ring
  let eqv := Matrix.PosSemidef.kolmogorovEquiv hKB
    (fun t : Icc (0 : ℝ) T ↦ RKHS.kerFun (KernelRKHSOn (fbmBridgeCov D H T) hκB 0 T) t 1)
    (fun s t ↦ by rw [inner_kerFun_kernelRKHSOn, fbmBridgeCov_symm])
    (dense_span_kernelRKHSOn_bridge hκB 0 T)
  (Matrix.PosSemidef.kolmogorovIsometry hKB (bridgeFeatureOn D H T hD hH0 hH1 hT) hψ).comp
    eqv.symm.toLinearIsometry

private lemma bridgeRKHSOnToFbmRKHSOn_kerFun (D H T : ℝ)
    (hD : 0 ≤ D) (hH0 : 0 < H) (hH1 : H ≤ 1) (hT : 0 < T) (t : Icc (0 : ℝ) T) :
    bridgeRKHSOnToFbmRKHSOn D H T hD hH0 hH1 hT
        (RKHS.kerFun (KernelRKHSOn (fbmBridgeCov D H T)
          (isCovarianceKernel_fbmBridgeCov hD hH0 hH1 T) 0 T) t 1) =
      bridgeFeatureOn D H T hD hH0 hH1 hT t := by
  let hκB := isCovarianceKernel_fbmBridgeCov hD hH0 hH1 T
  let hKB := posSemidef_cov_Icc hκB 0 T
  dsimp only [bridgeRKHSOnToFbmRKHSOn, LinearIsometry.comp_apply, LinearIsometryEquiv.coe_coe]
  have h1 : (Matrix.PosSemidef.kolmogorovEquiv hKB
      (fun s : Icc (0 : ℝ) T ↦ RKHS.kerFun (KernelRKHSOn (fbmBridgeCov D H T) hκB 0 T) s 1)
      (fun s u ↦ by rw [inner_kerFun_kernelRKHSOn, fbmBridgeCov_symm])
      (dense_span_kernelRKHSOn_bridge hκB 0 T)).symm
      (RKHS.kerFun (KernelRKHSOn (fbmBridgeCov D H T) hκB 0 T) t 1) =
      Matrix.PosSemidef.kolmogorovFeature hKB t := by
    rw [LinearIsometryEquiv.symm_apply_eq, Matrix.PosSemidef.kolmogorovEquiv_apply]
  exact (congrArg _ h1).trans
    (Matrix.PosSemidef.kolmogorovIsometry_apply hKB (bridgeFeatureOn D H T hD hH0 hH1 hT) _ t)

private lemma bridgeRKHSOnToFbmRKHSOn_inner_T_eq_zero {D H T : ℝ}
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H ≤ 1) (hT : 0 < T)
    (hB : KernelRKHSOn (fbmBridgeCov D H T)
      (isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1 T) 0 T) :
    ⟪RKHS.kerFun (KernelRKHSOn (scaledTwoSidedFbmCov D H)
        (isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1) 0 T) ⟨T, hT.le, le_rfl⟩ 1,
      bridgeRKHSOnToFbmRKHSOn D H T hD.le hH0 hH1 hT hB⟫ = 0 := by
  let hκB := isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1 T
  let hκ := isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1
  let kT := RKHS.kerFun (KernelRKHSOn (scaledTwoSidedFbmCov D H) hκ 0 T) ⟨T, hT.le, le_rfl⟩ 1
  let J := bridgeRKHSOnToFbmRKHSOn D H T hD.le hH0 hH1 hT
  have hc : scaledTwoSidedFbmCov D H T T ≠ 0 := by
    rw [scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos hT]; positivity
  have hdense := Submodule.dense_iff_topologicalClosure_eq_top.2
    (dense_span_kernelRKHSOn_bridge hκB 0 T)
  refine closure_minimal (fun y (hy : y ∈ Submodule.span ℝ (Set.range fun t : Icc (0 : ℝ) T ↦
      RKHS.kerFun (KernelRKHSOn (fbmBridgeCov D H T) hκB 0 T) t 1)) ↦ ?_)
    (isClosed_eq ((innerSL ℝ kT).continuous.comp J.continuous) continuous_const)
    (hdense.closure_eq ▸ Set.mem_univ hB)
  change ⟪kT, J y⟫ = 0
  induction hy using Submodule.span_induction with
  | mem _ hz =>
    rcases hz with ⟨t, rfl⟩
    dsimp only [J, kT]
    rw [bridgeRKHSOnToFbmRKHSOn_kerFun, bridgeFeatureOn, inner_sub_right, inner_smul_right,
      inner_kerFun_kernelRKHSOn, inner_kerFun_kernelRKHSOn, scaledTwoSidedFbmCov_symm D H T t.1,
      div_mul_cancel₀ _ hc, sub_self]
  | zero => simp
  | add _ _ _ _ hu hv => rw [map_add, inner_add_right, hu, hv, add_zero]
  | smul _ _ _ hu => rw [map_smul, inner_smul_right, hu, mul_zero]

private lemma kernelRKHSOnEmb_bridgeRKHSOnToFbmRKHSOn {D H T : ℝ}
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H ≤ 1) (hT : 0 < T)
    (hB : KernelRKHSOn (fbmBridgeCov D H T)
      (isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1 T) 0 T) :
    kernelRKHSOnEmb (scaledTwoSidedFbmCov D H)
      (isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1)
        (continuous_scaledTwoSidedFbmCov D hH0) 0 T
        (bridgeRKHSOnToFbmRKHSOn D H T hD.le hH0 hH1 hT hB) =
      kernelRKHSOnEmb (fbmBridgeCov D H T) (isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1 T)
        (continuous_fbmBridgeCov D hH0 T) 0 T hB := by
  let hκB := isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1 T
  let hκ := isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1
  let J := bridgeRKHSOnToFbmRKHSOn D H T hD.le hH0 hH1 hT
  ext t
  have happ1 : (J hB) t =
      ⟪RKHS.kerFun (KernelRKHSOn (scaledTwoSidedFbmCov D H) hκ 0 T) t 1, J hB⟫ := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  have happ2 : hB t =
      ⟪RKHS.kerFun (KernelRKHSOn (fbmBridgeCov D H T) hκB 0 T) t 1, hB⟫ := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rw [kernelRKHSOnEmb_apply, kernelRKHSOnEmb_apply, happ1, happ2,
    ← J.inner_map_map (RKHS.kerFun (KernelRKHSOn (fbmBridgeCov D H T) hκB 0 T) t 1) hB]
  dsimp only [J]
  rw [bridgeRKHSOnToFbmRKHSOn_kerFun, bridgeFeatureOn, inner_sub_left, inner_smul_left,
    conj_trivial, bridgeRKHSOnToFbmRKHSOn_inner_T_eq_zero hD hH0 hH1 hT hB, mul_zero, sub_zero]

private lemma mem_range_bridgeRKHSOnToFbmRKHSOn_of_apply_T_eq_zero {D H T : ℝ}
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H ≤ 1) (hT : 0 < T)
    {h : KernelRKHSOn (scaledTwoSidedFbmCov D H)
      (isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1) 0 T}
    (hhT : h ⟨T, hT.le, le_rfl⟩ = 0) :
    h ∈ Set.range (bridgeRKHSOnToFbmRKHSOn D H T hD.le hH0 hH1 hT) := by
  let hκB := isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1 T
  let hκ := isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1
  let H_fbm := KernelRKHSOn (scaledTwoSidedFbmCov D H) hκ 0 T
  let kT : H_fbm := RKHS.kerFun H_fbm ⟨T, hT.le, le_rfl⟩ 1
  let J := bridgeRKHSOnToFbmRKHSOn D H T hD.le hH0 hH1 hT
  let Q : H_fbm →ₗ[ℝ] H_fbm :=
    LinearMap.id - ((1 / scaledTwoSidedFbmCov D H T T) • (innerSL ℝ kT).toLinearMap).smulRight kT
  have hQ_apply (x : H_fbm) : Q x = x - (⟪kT, x⟫ / scaledTwoSidedFbmCov D H T T) • kT := by
    simp only [Q, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    rw [smul_eq_mul, one_div_mul_eq_div]
  have hQ_cont : Continuous Q := by
    rw [show (Q : H_fbm → H_fbm) = fun x ↦ x - (⟪kT, x⟫ / scaledTwoSidedFbmCov D H T T) • kT
      from funext hQ_apply]
    exact continuous_id.sub ((((innerSL ℝ kT).continuous).div_const _).smul continuous_const)
  have hJ_closed : IsClosed (Set.range J) :=
    J.isometry.isUniformInducing.isComplete_range.isClosed
  have hdense := Submodule.dense_iff_topologicalClosure_eq_top.2
    (dense_span_kernelRKHSOn_bridge hκ 0 T)
  have hQ_mem : ∀ x : H_fbm, Q x ∈ Set.range J := fun x ↦ by
    refine closure_minimal (fun y (hy : y ∈ Submodule.span ℝ (Set.range fun t : Icc (0 : ℝ) T ↦
        RKHS.kerFun H_fbm t 1)) ↦ ?_)
      (hJ_closed.preimage hQ_cont) (hdense.closure_eq ▸ Set.mem_univ x)
    change Q y ∈ (LinearMap.range J.toLinearMap : Set H_fbm)
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨t, rfl⟩
      refine ⟨RKHS.kerFun (KernelRKHSOn (fbmBridgeCov D H T) hκB 0 T) t 1, ?_⟩
      change J _ = Q (RKHS.kerFun H_fbm t 1)
      rw [hQ_apply]
      dsimp only [J, kT, H_fbm]
      rw [bridgeRKHSOnToFbmRKHSOn_kerFun, bridgeFeatureOn, inner_kerFun_kernelRKHSOn,
        scaledTwoSidedFbmCov_symm D H T t.1]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu
  have h_inner_zero : ⟪kT, h⟫ = 0 := by
    dsimp only [kT]; rw [RKHS.kerFun_inner, hhT, inner_zero_right]
  have hQh : Q h = h := by
    rw [hQ_apply, h_inner_zero, zero_div, zero_smul, sub_zero]
  exact hQh ▸ hQ_mem h

/-- Outside the pinned subspace `{g | g T = 0}`, the bridge Schilder rate is `⊤`. -/
theorem schilderRate_fbmBridgeCov_eq_top_of_apply_T_ne_zero {D H T : ℝ}
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H ≤ 1) (hT : 0 < T)
    {g : C(Icc 0 T, ℝ)} (hg : g ⟨T, hT.le, le_rfl⟩ ≠ 0) :
    schilderRate (fbmBridgeCov D H T) (isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1 T)
      (continuous_fbmBridgeCov D hH0 T) 0 T g = ⊤ :=
  schilderRate_eq_top_of_kernel_diag_zero_of_apply_ne_zero
    (isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1 T) (continuous_fbmBridgeCov D hH0 T) 0 T
    (t₀ := ⟨T, hT.le, le_rfl⟩) (fbmBridgeCov_self_left hD hH0 hT T) hg

/-- **Bridge Schilder Rate Identity**: for `0 < D`, `0 < H ≤ 1`, `0 < T`, and any continuous path
`g : C(Icc 0 T, ℝ)` satisfying the bridge endpoint condition `g T = 0`, the Schilder rate of the
fractional Brownian bridge agrees identically with the two-sided fBM Schilder rate. -/
theorem schilderRate_fbmBridgeCov_eq {D H T : ℝ}
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H ≤ 1) (hT : 0 < T)
    {g : C(Icc 0 T, ℝ)} (hg : g ⟨T, hT.le, le_rfl⟩ = 0) :
    schilderRate (fbmBridgeCov D H T) (isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1 T)
      (continuous_fbmBridgeCov D hH0 T) 0 T g =
    schilderRate (scaledTwoSidedFbmCov D H) (isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1)
      (continuous_scaledTwoSidedFbmCov D hH0) 0 T g := by
  let hκB := isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1 T
  let hκB_cont := continuous_fbmBridgeCov D hH0 T
  let hκ := isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1
  let hκ_cont := continuous_scaledTwoSidedFbmCov D hH0
  let J := bridgeRKHSOnToFbmRKHSOn D H T hD.le hH0 hH1 hT
  by_cases hmemB : g ∈ Set.range (kernelRKHSOnEmb (fbmBridgeCov D H T) hκB hκB_cont 0 T)
  · obtain ⟨hB, rfl⟩ := hmemB
    rw [schilderRate_apply_rkhs, ← kernelRKHSOnEmb_bridgeRKHSOnToFbmRKHSOn hD hH0 hH1 hT hB,
      schilderRate_apply_rkhs, J.norm_map]
  · have hmem : g ∉ Set.range (kernelRKHSOnEmb (scaledTwoSidedFbmCov D H) hκ hκ_cont 0 T) := by
      rintro ⟨h, rfl⟩
      obtain ⟨hB, rfl⟩ := mem_range_bridgeRKHSOnToFbmRKHSOn_of_apply_T_eq_zero hD hH0 hH1 hT hg
      exact hmemB ⟨hB, (kernelRKHSOnEmb_bridgeRKHSOnToFbmRKHSOn hD hH0 hH1 hT hB).symm⟩
    rw [schilderRate_eq_top_of_not_mem_range _ hκB hκB_cont 0 T hmemB,
      schilderRate_eq_top_of_not_mem_range _ hκ hκ_cont 0 T hmem]

end FractionalBrownianBridge

section MinimumActionAndPeakUniqueness

/-- Minimum geometrical-optics action `M ^ 2 / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H))` for a
fractional Brownian bridge or excursion reaching height `M` on `[0, T]`. -/
@[expose] noncomputable def bridgeMaxAction (D H M T : ℝ) : ℝ :=
  M ^ 2 / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H))

/-- Definitional expansion of `bridgeMaxAction`. -/
theorem bridgeMaxAction_def (D H M T : ℝ) :
    bridgeMaxAction D H M T = M ^ 2 / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H)) := rfl

@[grind =]
theorem bridgeMaxAction_apply (D H M T : ℝ) :
    bridgeMaxAction D H M T = M ^ 2 / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H)) := rfl

private lemma four_rpow_one_sub_gt_one {H : ℝ} (hH1 : H < 1) : (1 : ℝ) < (4 : ℝ) ^ (1 - H) := by
  simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4)
    (by linarith : (0 : ℝ) < 1 - H)

private lemma four_rpow_one_sub_sub_one_pos {H : ℝ} (hH1 : H < 1) : 0 < (4 : ℝ) ^ (1 - H) - 1 :=
  sub_pos.mpr (four_rpow_one_sub_gt_one hH1)

private lemma four_rpow_one_sub_eq (H : ℝ) : (4 : ℝ) ^ (1 - H) = 4 / (4 : ℝ) ^ H := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one]

private lemma two_rpow_two_mul_eq_four_rpow (H : ℝ) : (2 : ℝ) ^ (2 * H) = (4 : ℝ) ^ H := by
  rw [Real.rpow_mul zero_le_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]

/-- Nonnegativity of `bridgeMaxAction` for `0 ≤ D`, `H < 1`, and `0 ≤ T`. -/
theorem bridgeMaxAction_nonneg {D H : ℝ} (hD : 0 ≤ D) (hH1 : H < 1) (M : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ bridgeMaxAction D H M T :=
  div_nonneg (sq_nonneg M)
    (mul_nonneg (mul_nonneg (four_rpow_one_sub_sub_one_pos hH1).le hD) (Real.rpow_nonneg hT _))

/-- Strict positivity of `bridgeMaxAction` for `0 < D`, `H < 1`, `M ≠ 0`, and `0 < T`. -/
theorem bridgeMaxAction_pos {D H M T : ℝ} (hD : 0 < D) (hH1 : H < 1) (hM : M ≠ 0) (hT : 0 < T) :
    0 < bridgeMaxAction D H M T :=
  div_pos (sq_pos_of_ne_zero hM)
    (mul_pos (mul_pos (four_rpow_one_sub_sub_one_pos hH1) hD) (Real.rpow_pos_of_pos hT _))

private lemma bridge_gram_factor_bounds {H s : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < 4 * s ^ (2 * H) - (s ^ (2 * H) + 1 - (1 - s) ^ (2 * H)) ^ 2 ∧
      4 * s ^ (2 * H) - (s ^ (2 * H) + 1 - (1 - s) ^ (2 * H)) ^ 2 ≤ (4 : ℝ) ^ (1 - H) - 1 ∧
      (4 * s ^ (2 * H) - (s ^ (2 * H) + 1 - (1 - s) ^ (2 * H)) ^ 2 = (4 : ℝ) ^ (1 - H) - 1 ↔
        s = 1 / 2) := by
  let a := s ^ H
  let b := (1 - s) ^ H
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have h1s0 : 0 < 1 - s := sub_pos.mpr hs1
  have ha2 : a ^ 2 = s ^ (2 * H) := by
    dsimp only [a]; rw [← Real.rpow_two, ← Real.rpow_mul hs0.le, mul_comm]
  have hb2 : b ^ 2 = (1 - s) ^ (2 * H) := by
    dsimp only [b]; rw [← Real.rpow_two, ← Real.rpow_mul h1s0.le, mul_comm]
  have hident : ((a + b) ^ 2 - 1) * (1 - (a - b) ^ 2) =
      4 * s ^ (2 * H) - (s ^ (2 * H) + 1 - (1 - s) ^ (2 * H)) ^ 2 := by rw [← ha2, ← hb2]; ring
  have ha_gt : s < a := by simpa [a] using Real.rpow_lt_rpow_of_exponent_gt hs0 hs1 hH1
  have hb_gt : 1 - s < b := by
    simpa [b] using Real.rpow_lt_rpow_of_exponent_gt h1s0 (by linarith : 1 - s < 1) hH1
  have ha_lt1 : a < 1 := by simpa [a] using Real.rpow_lt_rpow hs0.le hs1 hH0
  have hb_lt1 : b < 1 := by
    simpa [b] using Real.rpow_lt_rpow h1s0.le (by linarith : 1 - s < 1) hH0
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hs0 H
  have hb_pos : 0 < b := Real.rpow_pos_of_pos h1s0 H
  have hf1_pos : 0 < (a + b) ^ 2 - 1 := by nlinarith
  have hf2_pos : 0 < 1 - (a - b) ^ 2 := by nlinarith
  have hconc : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b ≤ (1 / 2 : ℝ) ^ H := by
    have hc := (Real.concaveOn_rpow hH0.le hH1.le).2 (mem_Ici.mpr hs0.le) (mem_Ici.mpr h1s0.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • (1 - s) = 1 / 2 := by simp [smul_eq_mul]; ring
    rw [hmid] at hc; simpa only [a, b, smul_eq_mul] using hc
  have h2pow : (2 : ℝ) * (1 / 2 : ℝ) ^ H = (2 : ℝ) ^ (1 - H) := by
    rw [one_div, Real.inv_rpow zero_le_two, ← div_eq_mul_inv,
      Real.rpow_sub two_pos, Real.rpow_one]
  have hab_le : a + b ≤ (2 : ℝ) ^ (1 - H) := by linarith
  have h2sq : ((2 : ℝ) ^ (1 - H)) ^ 2 = (4 : ℝ) ^ (1 - H) := by
    rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two,
      show (1 - H) * 2 = 2 * (1 - H) by ring, Real.rpow_mul zero_le_two,
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  have hf1_le : (a + b) ^ 2 - 1 ≤ (4 : ℝ) ^ (1 - H) - 1 := by
    have hsq : (a + b) ^ 2 ≤ ((2 : ℝ) ^ (1 - H)) ^ 2 := sq_le_sq' (by linarith) hab_le
    linarith [h2sq]
  have hf2_le : 1 - (a - b) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a - b)]
  have hprod_le : ((a + b) ^ 2 - 1) * (1 - (a - b) ^ 2) ≤ (4 : ℝ) ^ (1 - H) - 1 :=
    (mul_le_mul hf1_le hf2_le hf2_pos.le (four_rpow_one_sub_sub_one_pos hH1).le).trans_eq
      (mul_one _)
  refine ⟨hident ▸ mul_pos hf1_pos hf2_pos, hident ▸ hprod_le, ?_⟩
  rw [← hident]
  constructor
  · intro heq
    have hab_eq : a = b := by
      by_contra hne
      have hf2_lt : 1 - (a - b) ^ 2 < 1 := by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
      linarith [mul_lt_mul_of_pos_left hf2_lt hf1_pos]
    have hs_eq := (Real.strictMonoOn_rpow_Ici_of_exponent_pos hH0).injOn
      (mem_Ici.mpr hs0.le) (mem_Ici.mpr h1s0.le) hab_eq
    linarith
  · rintro rfl
    have hb_half : b = (1 / 2 : ℝ) ^ H := by dsimp only [b]; ring_nf
    rw [show a = (1 / 2 : ℝ) ^ H from rfl, hb_half,
      show ((1 / 2 : ℝ) ^ H - (1 / 2 : ℝ) ^ H) ^ 2 = 0 by ring, sub_zero, mul_one,
      show (1 / 2 : ℝ) ^ H + (1 / 2 : ℝ) ^ H = 2 * (1 / 2 : ℝ) ^ H by ring, h2pow, h2sq]

private lemma fbmBridgeCov_diag_eq_scaled {D H T u : ℝ} (hH0 : 0 < H) (hT : 0 < T)
    (hu : u ∈ Ioo 0 T) :
    let s := u / T
    fbmBridgeCov D H T u u =
      (D * T ^ (2 * H) / 2) *
        (4 * s ^ (2 * H) - (s ^ (2 * H) + 1 - (1 - s) ^ (2 * H)) ^ 2) := by
  intro s
  have hs0 : 0 < s := div_pos hu.1 hT
  have h1s0 : 0 < 1 - s := by dsimp only [s]; rw [sub_pos, div_lt_one hT]; exact hu.2
  have hu_eq : u = s * T := (div_mul_cancel₀ u hT.ne').symm
  have hTu_eq : T - u = (1 - s) * T := by rw [hu_eq]; ring
  have hcov_uu : scaledTwoSidedFbmCov D H u u = 2 * D * T ^ (2 * H) * s ^ (2 * H) := by
    rw [scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos hu.1, hu_eq,
      Real.mul_rpow hs0.le hT.le]; ring
  have hcov_TT : scaledTwoSidedFbmCov D H T T = 2 * D * T ^ (2 * H) := by
    rw [scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos hT]
  have hcov_uT : scaledTwoSidedFbmCov D H u T =
      D * T ^ (2 * H) * (s ^ (2 * H) + 1 - (1 - s) ^ (2 * H)) := by
    rw [scaledTwoSidedFbmCov_apply, abs_of_pos hu.1, abs_of_pos hT, abs_of_pos (sub_pos.mpr hu.2),
      hTu_eq, hu_eq, Real.mul_rpow hs0.le hT.le, Real.mul_rpow h1s0.le hT.le]
    ring
  rw [fbmBridgeCov_apply, hcov_uu, hcov_uT, hcov_TT]
  by_cases hD0 : D = 0
  · simp [hD0]
  · have hTpow : T ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
    field_simp [hD0, hTpow]; ring

/-- Strict positivity of the bridge variance `fbmBridgeCov D H T u u` on `u ∈ (0, T)` for
`0 < D`, `0 < H < 1`, and `0 < T`. -/
theorem fbmBridgeCov_diag_pos {D H T u : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (hT : 0 < T) (hu : u ∈ Ioo 0 T) :
    0 < fbmBridgeCov D H T u u := by
  have hs : u / T ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hu.1 hT, (div_lt_one hT).mpr hu.2⟩
  rw [fbmBridgeCov_diag_eq_scaled hH0 hT hu]
  exact mul_pos (div_pos (mul_pos hD (Real.rpow_pos_of_pos hT _)) two_pos)
    (bridge_gram_factor_bounds hH0 hH1 hs).1

/-- Sharp upper bound on the bridge variance `fbmBridgeCov D H T u u` over `u ∈ (0, T)` with
unique maximum at `u = T / 2`. -/
theorem fbmBridgeCov_diag_le_quarter {D H T u : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (hT : 0 < T) (hu : u ∈ Ioo 0 T) :
    fbmBridgeCov D H T u u ≤ (1 / 2 : ℝ) * (4 ^ (1 - H) - 1) * D * T ^ (2 * H) ∧
      (fbmBridgeCov D H T u u = (1 / 2 : ℝ) * (4 ^ (1 - H) - 1) * D * T ^ (2 * H) ↔
        u = T / 2) := by
  have hs : u / T ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hu.1 hT, (div_lt_one hT).mpr hu.2⟩
  obtain ⟨_, hle, heq_iff⟩ := bridge_gram_factor_bounds hH0 hH1 hs
  have hc_pos : 0 < D * T ^ (2 * H) / 2 :=
    div_pos (mul_pos hD (Real.rpow_pos_of_pos hT _)) two_pos
  rw [fbmBridgeCov_diag_eq_scaled hH0 hT hu,
    show (1 / 2 : ℝ) * (4 ^ (1 - H) - 1) * D * T ^ (2 * H) =
      (D * T ^ (2 * H) / 2) * (4 ^ (1 - H) - 1) by ring]
  refine ⟨mul_le_mul_of_nonneg_left hle hc_pos.le, ?_⟩
  rw [mul_right_inj' hc_pos.ne', heq_iff]
  exact ⟨fun h ↦ by rw [div_eq_iff hT.ne'] at h; linarith, fun h ↦ by subst h; field_simp [hT.ne']⟩

/-- **Minimization of Two-Constraint Bridge Action over Peak Time `u ∈ (0, T)`**: for `0 < D`,
`0 < H < 1`, `0 < M`, `0 < T`, and every `u ∈ (0, T)`, the minimum action among paths satisfying
`x(u) = M` and `x(T) = 0` is at least `bridgeMaxAction D H M T`, with equality if and only if
`u = T / 2`. -/
theorem bridgeMaxAction_le_threePointAction_bridge {D H M T u : ℝ}
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hM : 0 < M) (hT : 0 < T) (hu : u ∈ Ioo 0 T) :
    bridgeMaxAction D H M T ≤
      (1 / 2 : ℝ) * (M ^ 2 * scaledTwoSidedFbmCov D H T T /
        (scaledTwoSidedFbmCov D H u u * scaledTwoSidedFbmCov D H T T -
          scaledTwoSidedFbmCov D H u T ^ 2)) ∧
    ((1 / 2 : ℝ) * (M ^ 2 * scaledTwoSidedFbmCov D H T T /
        (scaledTwoSidedFbmCov D H u u * scaledTwoSidedFbmCov D H T T -
          scaledTwoSidedFbmCov D H u T ^ 2)) =
      bridgeMaxAction D H M T ↔ u = T / 2) := by
  have hcT : 0 < scaledTwoSidedFbmCov D H T T := by
    rw [scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos hT]; positivity
  have hdiag_pos := fbmBridgeCov_diag_pos hD hH0 hH1 hT hu
  obtain ⟨hdiag_le, hdiag_eq⟩ := fbmBridgeCov_diag_le_quarter hD hH0 hH1 hT hu
  have hdet_eq : scaledTwoSidedFbmCov D H u u * scaledTwoSidedFbmCov D H T T -
    scaledTwoSidedFbmCov D H u T ^ 2 =
      fbmBridgeCov D H T u u * scaledTwoSidedFbmCov D H T T := by
    rw [fbmBridgeCov_apply]; field_simp [hcT.ne']
  have hact_eq : (1 / 2 : ℝ) * (M ^ 2 * scaledTwoSidedFbmCov D H T T /
      (scaledTwoSidedFbmCov D H u u * scaledTwoSidedFbmCov D H T T -
        scaledTwoSidedFbmCov D H u T ^ 2)) =
      M ^ 2 / (2 * fbmBridgeCov D H T u u) := by
    rw [hdet_eq]; field_simp [hcT.ne', hdiag_pos.ne']
  have hmax_eq : bridgeMaxAction D H M T =
      M ^ 2 / (2 * ((1 / 2 : ℝ) * (4 ^ (1 - H) - 1) * D * T ^ (2 * H))) := by
    rw [bridgeMaxAction_apply]; congr 1; ring
  rw [hact_eq, hmax_eq]
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM
  have h2diag_pos : 0 < 2 * fbmBridgeCov D H T u u := by positivity
  have h2q_pos : 0 < 2 * ((1 / 2 : ℝ) * (4 ^ (1 - H) - 1) * D * T ^ (2 * H)) := by linarith
  refine ⟨div_le_div_of_nonneg_left hM2_pos.le h2diag_pos (by linarith), ?_⟩
  rw [div_eq_div_iff h2diag_pos.ne' h2q_pos.ne', mul_left_cancel_iff_of_pos hM2_pos]
  exact ⟨fun h ↦ hdiag_eq.mp (by linarith), fun h ↦ by rw [hdiag_eq.mpr h]⟩

/-- **Global Cameron--Martin Variational Lower Bound for Bridge Maximum**: for `0 < D`,
`0 < H < 1`, `0 ≤ M`, `0 < T`, and every `f : ScaledFbmRKHS D H` pinned at `f T = 0` that reaches at
least `M` somewhere on `[0, T]`, its action satisfies `bridgeMaxAction D H M T ≤ fbmAction D H f`.
-/
theorem bridgeMaxAction_le_fbmAction {D H M T : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hM : 0 ≤ M) (hT : 0 < T)
    {f : ScaledFbmRKHS D H} (hfT : f T = 0) (hfM : ∃ u ∈ Icc 0 T, M ≤ f u) :
    bridgeMaxAction D H M T ≤ fbmAction D H f := by
  rcases hM.eq_or_lt with rfl | hM_pos
  · rw [bridgeMaxAction_apply, zero_pow two_ne_zero, zero_div]; exact fbmAction_nonneg D H f
  · obtain ⟨u, hu_Icc, hMu⟩ := hfM
    have hu0 : u ≠ 0 :=
      fun h0 ↦ by subst h0; rw [scaledFbmRKHS_apply_zero hH0.ne' f] at hMu; linarith
    have huT : u ≠ T := fun hTu ↦ by subst hTu; linarith
    have hu : u ∈ Ioo 0 T := ⟨lt_of_le_of_ne hu_Icc.1 (Ne.symm hu0),
      lt_of_le_of_ne hu_Icc.2 huT⟩
    let v : ScaledFbmRKHS D H := fbmBridgeFeature D H T u
    have hinner : M ≤ ⟪v, f⟫ := by
      dsimp only [v, fbmBridgeFeature]
      rw [inner_sub_left, inner_smul_left, conj_trivial, scaledFbmKer_inner, scaledFbmKer_inner,
        hfT,
        mul_zero, sub_zero]
      exact hMu
    have hnorm := RealInnerProductSpace.sq_norm_ge_of_le_inner hinner hM_pos.le
    rw [← real_inner_self_eq_norm_sq, inner_fbmBridgeFeature D H T u u] at hnorm
    have hdiag_pos := fbmBridgeCov_diag_pos hD hH0 hH1 hT hu
    obtain ⟨hdiag_le, _⟩ := fbmBridgeCov_diag_le_quarter hD hH0 hH1 hT hu
    have hden_ne : ((4 : ℝ) ^ (1 - H) - 1) ≠ 0 := (four_rpow_one_sub_sub_one_pos hH1).ne'
    have hTpow_ne : T ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
    calc bridgeMaxAction D H M T
        = (1 / 2 : ℝ) *
            (M ^ 2 / ((1 / 2 : ℝ) * (4 ^ (1 - H) - 1) * D * T ^ (2 * H))) := by
            rw [bridgeMaxAction_apply]; field_simp [hden_ne, hD.ne', hTpow_ne]
      _ ≤ (1 / 2 : ℝ) * (M ^ 2 / fbmBridgeCov D H T u u) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (sq_nonneg M) hdiag_pos hdiag_le) (by positivity)
      _ ≤ (1 / 2 : ℝ) * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = fbmAction D H f := (fbmAction_apply D H f).symm

end MinimumActionAndPeakUniqueness

section OptimalPathAndPositivity

/-- First Lagrange multiplier `λ = 4 M / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H))` for the optimal
bridge/excursion maximum path. -/
@[expose] noncomputable def bridgeMaxLambda (D H M T : ℝ) : ℝ :=
  4 * M / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H))

/-- Definitional expansion of `bridgeMaxLambda`. -/
theorem bridgeMaxLambda_def (D H M T : ℝ) :
    bridgeMaxLambda D H M T = 4 * M / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H)) := rfl

@[grind =]
theorem bridgeMaxLambda_apply (D H M T : ℝ) :
    bridgeMaxLambda D H M T = 4 * M / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H)) := rfl

/-- Second Lagrange multiplier `μ = -2 M / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H))` for the optimal
bridge/excursion maximum path. -/
@[expose] noncomputable def bridgeMaxMu (D H M T : ℝ) : ℝ :=
  -2 * M / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H))

/-- Definitional expansion of `bridgeMaxMu`. -/
theorem bridgeMaxMu_def (D H M T : ℝ) :
    bridgeMaxMu D H M T = -2 * M / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H)) := rfl

@[grind =]
theorem bridgeMaxMu_apply (D H M T : ℝ) :
    bridgeMaxMu D H M T = -2 * M / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H)) := rfl

/-- Geometrical-optics optimal path `x_*(t) = (λ / 2) κ(T / 2, t) + (μ / 2) κ(T, t)` in
`ScaledFbmRKHS D H` dominating the maximum `M` of fractional Brownian bridge and excursion on `[0,
T]`.
-/
@[expose] noncomputable def bridgeMaxOptimalPath (D H M T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] : ScaledFbmRKHS D H :=
  (bridgeMaxLambda D H M T / 2) • scaledFbmKer D H (T / 2) +
    (bridgeMaxMu D H M T / 2) • scaledFbmKer D H T

/-- Definitional expansion of `bridgeMaxOptimalPath`. -/
theorem bridgeMaxOptimalPath_def (D H M T : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    bridgeMaxOptimalPath D H M T =
      (bridgeMaxLambda D H M T / 2) • scaledFbmKer D H (T / 2) +
        (bridgeMaxMu D H M T / 2) • scaledFbmKer D H T := rfl

/-- Pointwise evaluation formula for `bridgeMaxOptimalPath`. -/
@[grind =]
theorem bridgeMaxOptimalPath_apply (D H M T : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (t : ℝ) :
    bridgeMaxOptimalPath D H M T t =
      (bridgeMaxLambda D H M T / 2) * scaledTwoSidedFbmCov D H t (T / 2) +
        (bridgeMaxMu D H M T / 2) * scaledTwoSidedFbmCov D H t T := by
  simp [bridgeMaxOptimalPath]

private lemma scaledTwoSidedFbmCov_T_half_T (D H T : ℝ) :
    scaledTwoSidedFbmCov D H T (T / 2) = D * |T| ^ (2 * H) := by
  rw [scaledTwoSidedFbmCov_apply, show T / 2 - T = -(T / 2) by ring, abs_neg]; ring

private lemma scaledTwoSidedFbmCov_half_T_T (D H T : ℝ) :
    scaledTwoSidedFbmCov D H (T / 2) T = D * |T| ^ (2 * H) := by
  rw [scaledTwoSidedFbmCov_symm, scaledTwoSidedFbmCov_T_half_T]

/-- `bridgeMaxOptimalPath` vanishes at `t = 0` (`H ≠ 0`). -/
theorem bridgeMaxOptimalPath_zero (D : ℝ) {H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (M T : ℝ) :
    bridgeMaxOptimalPath D H M T 0 = 0 :=
  scaledFbmRKHS_apply_zero hH _

/-- `bridgeMaxOptimalPath` vanishes at the bridge endpoint `t = T` (`H ≠ 0`). -/
theorem bridgeMaxOptimalPath_T (D : ℝ) {H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (M T : ℝ) :
    bridgeMaxOptimalPath D H M T T = 0 := by
  rw [bridgeMaxOptimalPath_apply, scaledTwoSidedFbmCov_T_half_T, scaledTwoSidedFbmCov_self D hH,
    bridgeMaxLambda_apply, bridgeMaxMu_apply]
  ring

/-- `bridgeMaxOptimalPath` attains the target peak `M` at the midpoint `t = T / 2` (`0 < D`,
`0 < H < 1`, `0 < T`). -/
theorem bridgeMaxOptimalPath_half_T {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (M : ℝ) {T : ℝ} (hT : 0 < T) :
    bridgeMaxOptimalPath D H M T (T / 2) = M := by
  have h4H_pos : 0 < (4 : ℝ) ^ H := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) H
  have hT_pos : 0 < T ^ (2 * H) := Real.rpow_pos_of_pos hT _
  have h4sub : (4 : ℝ) - (4 : ℝ) ^ H ≠ 0 := by
    have hlt : (4 : ℝ) ^ H < 4 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4) hH1
    linarith
  have hcov_half : scaledTwoSidedFbmCov D H (T / 2) (T / 2) =
      2 * D * T ^ (2 * H) / (4 : ℝ) ^ H := by
    rw [scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos (half_pos hT),
      Real.div_rpow hT.le zero_le_two, two_rpow_two_mul_eq_four_rpow]
    ring
  rw [bridgeMaxOptimalPath_apply, hcov_half, scaledTwoSidedFbmCov_half_T_T, abs_of_pos hT,
    bridgeMaxLambda_apply, bridgeMaxMu_apply, four_rpow_one_sub_eq]
  field_simp [h4H_pos.ne', hD.ne', hT_pos.ne', h4sub]
  ring

/-- Exact action of `bridgeMaxOptimalPath`: `fbmAction D H (bridgeMaxOptimalPath D H M T) =
bridgeMaxAction D H M T` for `0 < D`, `0 < H < 1`, and `0 < T`. -/
theorem fbmAction_bridgeMaxOptimalPath {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (M : ℝ) {T : ℝ} (hT : 0 < T) :
    fbmAction D H (bridgeMaxOptimalPath D H M T) = bridgeMaxAction D H M T := by
  set f := bridgeMaxOptimalPath D H M T
  have hf_inner : ⟪f, f⟫ = ⟪(bridgeMaxLambda D H M T / 2) • scaledFbmKer D H (T / 2) +
      (bridgeMaxMu D H M T / 2) • scaledFbmKer D H T, f⟫ := rfl
  have hf_norm : ‖f‖ ^ 2 = (bridgeMaxLambda D H M T / 2) * f (T / 2) +
      (bridgeMaxMu D H M T / 2) * f T := by
    rw [← real_inner_self_eq_norm_sq, hf_inner, inner_add_left, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial, scaledFbmKer_inner, scaledFbmKer_inner]
  rw [fbmAction_apply, hf_norm, bridgeMaxOptimalPath_half_T hD hH0 hH1 M hT,
    bridgeMaxOptimalPath_T D hH0.ne' M T, bridgeMaxLambda_apply, bridgeMaxAction_apply]
  ring

/-- Time-reflection symmetry of `bridgeMaxOptimalPath` around the midpoint `T / 2`:
`x_*(T - t) = x_*(t)` for all `t : ℝ`. -/
theorem bridgeMaxOptimalPath_symm (D H M T : ℝ) [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (t : ℝ) :
    bridgeMaxOptimalPath D H M T (T - t) = bridgeMaxOptimalPath D H M T t := by
  simp only [bridgeMaxOptimalPath_apply, bridgeMaxLambda_apply, bridgeMaxMu_apply,
    scaledTwoSidedFbmCov_apply]
  rw [show T / 2 - (T - t) = -(T / 2 - t) by ring, abs_neg, show T - (T - t) = t by ring]
  by_cases hden : ((4 : ℝ) ^ (1 - H) - 1) * D * T ^ (2 * H) = 0
  · simp [hden]
  · field_simp [hden]; ring

private lemma rpow_add_lt_of_lt_one {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq1 : q < 1) :
    (a + b) ^ q < a ^ q + b ^ q := by
  have hab : 0 < a + b := add_pos ha hb
  have h1 : a / (a + b) < (a / (a + b)) ^ q := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (div_pos ha hab)
      ((div_lt_one hab).mpr (by linarith)) hq1
  have h2 : b / (a + b) < (b / (a + b)) ^ q := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (div_pos hb hab)
      ((div_lt_one hab).mpr (by linarith)) hq1
  have hsum : 1 < (a / (a + b)) ^ q + (b / (a + b)) ^ q := by
    have h_eq : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
    linarith
  have hmul := mul_lt_mul_of_pos_right hsum (Real.rpow_pos_of_pos hab q)
  rwa [one_mul, add_mul, ← Real.mul_rpow (div_nonneg ha.le hab.le) hab.le,
    ← Real.mul_rpow (div_nonneg hb.le hab.le) hab.le, div_mul_cancel₀ a hab.ne',
    div_mul_cancel₀ b hab.ne'] at hmul

private lemma strictMonoOn_bridgeProfile {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    StrictMonoOn
      (fun u : ℝ ↦ u ^ (2 * H) + (2 - u) ^ (2 * H) - 2 * (1 - u) ^ (2 * H) + 2 - (2 : ℝ) ^ (2 * H))
      (Icc 0 1) := by
  set p : ℝ := 2 * H
  have hp0 : 0 < p := by positivity
  let g : ℝ → ℝ := fun u ↦ u ^ p + (2 - u) ^ p - 2 * (1 - u) ^ p + 2 - (2 : ℝ) ^ p
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have heq : EqOn g (fun u : ℝ ↦
        |u| ^ p + |2 - u| ^ p - 2 * |1 - u| ^ p + 2 - (2 : ℝ) ^ p) (Icc 0 1) :=
      fun u hu ↦ by
        dsimp only [g]
        rw [abs_of_nonneg hu.1, abs_of_nonneg (by linarith [hu.2]),
          abs_of_nonneg (by linarith [hu.2])]
    refine (Continuous.continuousOn ?_).congr heq
    fun_prop (disch := exact hp0.le)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hg_cont fun u hu ↦ ?_
  rw [interior_Icc] at hu
  have hu0 : 0 < u := hu.1
  have h1u0 : 0 < 1 - u := sub_pos.mpr hu.2
  have h2u0 : 0 < 2 - u := by linarith [hu.2]
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * u ^ (p - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
  have hd2 : HasDerivAt (fun x : ℝ ↦ (2 - x) ^ p) (p * (2 - u) ^ (p - 1) * (0 - 1)) u :=
    (Real.hasDerivAt_rpow_const (x := 2 - u) (p := p) (Or.inl h2u0.ne')).comp u
      ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u))
  have hd3 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ p) (p * (1 - u) ^ (p - 1) * (0 - 1)) u :=
    (Real.hasDerivAt_rpow_const (x := 1 - u) (p := p) (Or.inl h1u0.ne')).comp u
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
  have hdg : HasDerivAt g
      (p * (u ^ (p - 1) + 2 * (1 - u) ^ (p - 1) - (2 - u) ^ (p - 1))) u := by
    convert (((hd1.add hd2).sub (hd3.const_mul 2)).add (hasDerivAt_const u (2 : ℝ))).sub
      (hasDerivAt_const u ((2 : ℝ) ^ p)) using 1
    ring
  rw [hdg.deriv]
  refine mul_pos hp0 ?_
  rcases le_or_gt (p - 1) 0 with hq_le | hq_pos
  · linarith [Real.rpow_le_rpow_of_nonpos hu0 (by linarith : u ≤ 2 - u) hq_le,
      mul_pos two_pos (Real.rpow_pos_of_pos h1u0 (p - 1))]
  · have hq_lt1 : p - 1 < 1 := by dsimp only [p]; linarith
    have hsub1 := rpow_add_lt_of_lt_one hu0 h1u0 hq_lt1
    rw [add_sub_cancel, Real.one_rpow] at hsub1
    have hsub2 := rpow_add_lt_of_lt_one zero_lt_one h1u0 hq_lt1
    rw [show (1 : ℝ) + (1 - u) = 2 - u by ring, Real.one_rpow] at hsub2
    linarith

private lemma bridgeMaxOptimalPath_eq_profile {D H M T t : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (ht0 : 0 ≤ t) (ht_half : t ≤ T / 2) :
    let u := 2 * t / T
    bridgeMaxOptimalPath D H M T t =
      (M / (((4 : ℝ) ^ (1 - H) - 1) * (4 : ℝ) ^ H)) *
        (u ^ (2 * H) + (2 - u) ^ (2 * H) - 2 * (1 - u) ^ (2 * H) + 2 - (2 : ℝ) ^ (2 * H)) := by
  intro u
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hT.le
  have hu1 : u ≤ 1 := (div_le_one hT).mpr (by linarith)
  have ht_eq : t = u * (T / 2) := by dsimp only [u]; field_simp [hT.ne']
  have hTt_eq : T - t = (2 - u) * (T / 2) := by rw [ht_eq]; ring
  have hThalf_t_eq : T / 2 - t = (1 - u) * (T / 2) := by rw [ht_eq]; ring
  have hhalf_pow : (T / 2) ^ (2 * H) = T ^ (2 * H) / (4 : ℝ) ^ H := by
    rw [Real.div_rpow hT.le zero_le_two, two_rpow_two_mul_eq_four_rpow]
  have hcov1 : scaledTwoSidedFbmCov D H t (T / 2) =
      D * (T / 2) ^ (2 * H) * (u ^ (2 * H) + 1 - (1 - u) ^ (2 * H)) := by
    rw [scaledTwoSidedFbmCov_apply, abs_of_nonneg ht0, abs_of_pos (half_pos hT),
      abs_of_nonneg (sub_nonneg.mpr ht_half), hThalf_t_eq, ht_eq,
      Real.mul_rpow hu0 (half_pos hT).le, Real.mul_rpow (sub_nonneg.mpr hu1) (half_pos hT).le]
    ring
  have hT_pow2 : T ^ (2 * H) = (2 : ℝ) ^ (2 * H) * (T / 2) ^ (2 * H) := by
    rw [← Real.mul_rpow zero_le_two (half_pos hT).le, show 2 * (T / 2) = T by ring]
  have hcov2 : scaledTwoSidedFbmCov D H t T =
      D * (T / 2) ^ (2 * H) * (u ^ (2 * H) + (2 : ℝ) ^ (2 * H) - (2 - u) ^ (2 * H)) := by
    rw [scaledTwoSidedFbmCov_apply, abs_of_nonneg ht0, abs_of_pos hT,
      abs_of_nonneg (by linarith : 0 ≤ T - t), hTt_eq, ht_eq, hT_pow2,
      Real.mul_rpow hu0 (half_pos hT).le, Real.mul_rpow (by linarith : 0 ≤ 2 - u) (half_pos hT).le]
    ring
  have h4H_pos : 0 < (4 : ℝ) ^ H := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) H
  have hT_pos : 0 < T ^ (2 * H) := Real.rpow_pos_of_pos hT _
  have hsub_pos : 0 < (4 : ℝ) ^ (1 - H) - 1 := four_rpow_one_sub_sub_one_pos hH1
  rw [bridgeMaxOptimalPath_apply, hcov1, hcov2, hhalf_pow, bridgeMaxLambda_apply,
    bridgeMaxMu_apply]
  field_simp [hD.ne', h4H_pos.ne', hT_pos.ne', hsub_pos.ne']; ring

/-- **Strict Positivity of `bridgeMaxOptimalPath` on `(0, T)`**: for `0 < D`, `0 < H < 1`, `0 < M`,
and `0 < T`, the optimal path `x_*(t)` stays strictly positive on the entire open interval
`(0, T)`, and is therefore shared by both fractional Brownian bridge and fractional Brownian
excursion. -/
theorem bridgeMaxOptimalPath_pos_on_Ioo {D H M T : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hM : 0 < M) (hT : 0 < T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 < bridgeMaxOptimalPath D H M T t := by
  have hpos_half : ∀ {s : ℝ}, 0 < s → s ≤ T / 2 → 0 < bridgeMaxOptimalPath D H M T s := by
    intro s hs0 hs_half
    rw [bridgeMaxOptimalPath_eq_profile hD hH0 hH1 hT hs0.le hs_half]
    have hu_pos : 0 < 2 * s / T := div_pos (by linarith) hT
    have hu_le1 : 2 * s / T ≤ 1 := (div_le_one hT).mpr (by linarith)
    have hprof := strictMonoOn_bridgeProfile hH0 hH1 ⟨le_rfl, zero_le_one⟩ ⟨hu_pos.le, hu_le1⟩
      hu_pos
    simp only [Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne'), sub_zero, Real.one_rpow,
      mul_one] at hprof
    rw [show (0 : ℝ) + (2 : ℝ) ^ (2 * H) - 2 + 2 - (2 : ℝ) ^ (2 * H) = 0 by ring] at hprof
    exact mul_pos (div_pos hM (mul_pos (four_rpow_one_sub_sub_one_pos hH1)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) H))) hprof
  rcases le_total t (T / 2) with hle | hge
  · exact hpos_half ht.1 hle
  · rw [← bridgeMaxOptimalPath_symm D H M T t]
    exact hpos_half (sub_pos.mpr ht.2) (by linarith)

/-- **Global Maximum `M` of `bridgeMaxOptimalPath` on `[0, T]`**: for `0 < D`, `0 < H < 1`,
`0 ≤ M`, and `0 < T`, `bridgeMaxOptimalPath D H M T t ≤ M` for every `t ∈ [0, T]`. -/
theorem bridgeMaxOptimalPath_le_M {D H M T : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hM : 0 ≤ M) (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    bridgeMaxOptimalPath D H M T t ≤ M := by
  have hle_half : ∀ {s : ℝ}, 0 ≤ s → s ≤ T / 2 → bridgeMaxOptimalPath D H M T s ≤ M := by
    intro s hs0 hs_half
    rw [bridgeMaxOptimalPath_eq_profile hD hH0 hH1 hT hs0 hs_half]
    conv_rhs =>
      rw [← bridgeMaxOptimalPath_half_T hD hH0 hH1 M hT,
        bridgeMaxOptimalPath_eq_profile hD hH0 hH1 hT (half_pos hT).le le_rfl]
    have hu0 : 0 ≤ 2 * s / T := div_nonneg (by linarith) hT.le
    have hu1 : 2 * s / T ≤ 1 := (div_le_one hT).mpr (by linarith)
    rw [show 2 * (T / 2) / T = 1 by field_simp [hT.ne']]
    have hmono := (strictMonoOn_bridgeProfile hH0 hH1).monotoneOn ⟨hu0, hu1⟩
      ⟨zero_le_one, le_rfl⟩ hu1
    exact mul_le_mul_of_nonneg_left hmono
      (div_nonneg hM (mul_pos (four_rpow_one_sub_sub_one_pos hH1)
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) H)).le)
  rcases le_total t (T / 2) with hle | hge
  · exact hle_half ht.1 hle
  · rw [← bridgeMaxOptimalPath_symm D H M T t]
    exact hle_half (sub_nonneg.mpr ht.2) (by linarith)

end OptimalPathAndPositivity

section BrownianAndBoundaryLimits

private lemma sqrt_four_eq_two : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- Standard Brownian (`H = 1 / 2`) specialization of `bridgeMaxAction`:
`bridgeMaxAction D (1 / 2) M T = M ^ 2 / (D * T)`. -/
theorem bridgeMaxAction_half (D M T : ℝ) :
    bridgeMaxAction D (1 / 2) M T = M ^ 2 / (D * T) := by
  rw [bridgeMaxAction_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, sqrt_four_eq_two, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  ring

/-- Standard Brownian (`H = 1 / 2`) tent-function specialization of `bridgeMaxOptimalPath` for
`0 < D` and `0 < T`. -/
theorem bridgeMaxOptimalPath_half {D M T : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D (1 / 2)).PosSemidef]
    (hD : 0 < D) (hT : 0 < T) (t : ℝ) :
    bridgeMaxOptimalPath D (1 / 2) M T t =
      if t ≤ 0 then 0
      else if t ≤ T / 2 then 2 * M * t / T
      else if t ≤ T then 2 * M * (1 - t / T)
      else 0 := by
  rw [bridgeMaxOptimalPath_apply, bridgeMaxLambda_apply, bridgeMaxMu_apply,
    scaledTwoSidedFbmCov_apply, scaledTwoSidedFbmCov_apply,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, sqrt_four_eq_two,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  simp only [Real.rpow_one, abs_of_pos (half_pos hT), abs_of_pos hT]
  split_ifs with h1 h2 h3
  · rw [abs_of_nonpos h1, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    field_simp [hD.ne', hT.ne']; ring
  · push Not at h1
    rw [abs_of_pos h1, abs_of_nonneg (sub_nonneg.mpr h2), abs_of_pos (by linarith)]
    field_simp [hD.ne', hT.ne']; ring
  · push Not at h1 h2
    rw [abs_of_pos h1, abs_of_neg (sub_neg.mpr h2), abs_of_nonneg (sub_nonneg.mpr h3)]
    field_simp [hD.ne', hT.ne']; ring
  · push Not at h1 h2 h3
    rw [abs_of_pos h1, abs_of_neg (sub_neg.mpr h2), abs_of_neg (sub_neg.mpr h3)]
    field_simp [hD.ne', hT.ne']; ring

/-- **Boundary Limit `H → 0⁺` of `bridgeMaxAction`**: as `H → 0⁺`,
`bridgeMaxAction D H M T → M ^ 2 / (3 * D)`. -/
theorem tendsto_bridgeMaxAction_zero {D M T : ℝ} (hD : 0 < D) (hT : 0 < T) :
    Tendsto (fun H : ℝ ↦ bridgeMaxAction D H M T) (𝓝[>] 0) (𝓝 (M ^ 2 / (3 * D))) := by
  have hden : ContinuousAt (fun H : ℝ ↦ ((4 : ℝ) ^ (1 - H) - 1) * D * T ^ (2 * H)) 0 := by
    have hc1 : ContinuousAt (fun H : ℝ ↦ (4 : ℝ) ^ (1 - H)) 0 :=
      (Real.continuousAt_const_rpow (by norm_num : (4 : ℝ) ≠ 0)).comp
        (continuousAt_const.sub continuousAt_id)
    have hc2 : ContinuousAt (fun H : ℝ ↦ T ^ (2 * H)) 0 :=
      (Real.continuousAt_const_rpow hT.ne').comp (continuousAt_const.mul continuousAt_id)
    exact ((hc1.sub continuousAt_const).mul continuousAt_const).mul hc2
  have hval : ((4 : ℝ) ^ (1 - (0 : ℝ)) - 1) * D * T ^ (2 * (0 : ℝ)) = 3 * D := by norm_num
  have hlim : ContinuousAt (fun H : ℝ ↦ bridgeMaxAction D H M T) 0 := by
    simp only [bridgeMaxAction_apply]
    exact continuousAt_const.div hden (by rw [hval]; positivity)
  have htend := hlim.continuousWithinAt (s := Ioi 0) |>.tendsto
  rwa [bridgeMaxAction_apply, hval] at htend

private lemma tendsto_bridgeMaxDenom_one_nhdsGT {D T : ℝ} (hD : 0 < D) (hT : 0 < T) :
    Tendsto (fun H : ℝ ↦ ((4 : ℝ) ^ (1 - H) - 1) * D * T ^ (2 * H)) (𝓝[<] 1) (𝓝[>] 0) := by
  have hcont : ContinuousAt (fun H : ℝ ↦ ((4 : ℝ) ^ (1 - H) - 1) * D * T ^ (2 * H)) 1 := by
    have hc1 : ContinuousAt (fun H : ℝ ↦ (4 : ℝ) ^ (1 - H)) 1 :=
      (Real.continuousAt_const_rpow (by norm_num : (4 : ℝ) ≠ 0)).comp
        (continuousAt_const.sub continuousAt_id)
    have hc2 : ContinuousAt (fun H : ℝ ↦ T ^ (2 * H)) 1 :=
      (Real.continuousAt_const_rpow hT.ne').comp (continuousAt_const.mul continuousAt_id)
    exact ((hc1.sub continuousAt_const).mul continuousAt_const).mul hc2
  have hval : ((4 : ℝ) ^ (1 - (1 : ℝ)) - 1) * D * T ^ (2 * (1 : ℝ)) = 0 := by norm_num
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have htend := hcont.continuousWithinAt (s := Iio 1) |>.tendsto
    rwa [hval] at htend
  · filter_upwards [self_mem_nhdsWithin] with H (hH : H < 1)
    exact mul_pos (mul_pos (four_rpow_one_sub_sub_one_pos hH) hD) (Real.rpow_pos_of_pos hT _)

/-- **Boundary Divergence `H → 1⁻` of `bridgeMaxAction`**: for `0 < D`, `M ≠ 0`, and `0 < T`,
`bridgeMaxAction D H M T → +∞` as `H → 1⁻`. -/
theorem tendsto_bridgeMaxAction_one {D M T : ℝ} (hD : 0 < D) (hM : M ≠ 0) (hT : 0 < T) :
    Tendsto (fun H : ℝ ↦ bridgeMaxAction D H M T) (𝓝[<] 1) atTop := by
  have hinv := tendsto_inv_nhdsGT_zero.comp (tendsto_bridgeMaxDenom_one_nhdsGT hD hT)
  have hmul := Filter.Tendsto.const_mul_atTop (sq_pos_of_ne_zero hM) hinv
  simpa only [bridgeMaxAction_apply, Function.comp_def, div_eq_mul_inv] using hmul

/-- Divergence `bridgeMaxLambda D H M T → +∞` as `H → 1⁻` for `0 < D`, `0 < M`, and `0 < T`. -/
theorem tendsto_bridgeMaxLambda_one {D M T : ℝ} (hD : 0 < D) (hM : 0 < M) (hT : 0 < T) :
    Tendsto (fun H : ℝ ↦ bridgeMaxLambda D H M T) (𝓝[<] 1) atTop := by
  have hinv := tendsto_inv_nhdsGT_zero.comp (tendsto_bridgeMaxDenom_one_nhdsGT hD hT)
  have hmul := Filter.Tendsto.const_mul_atTop (by positivity : 0 < 4 * M) hinv
  simpa only [bridgeMaxLambda_apply, Function.comp_def, div_eq_mul_inv] using hmul

/-- Divergence `bridgeMaxMu D H M T → -∞` as `H → 1⁻` for `0 < D`, `0 < M`, and `0 < T`. -/
theorem tendsto_bridgeMaxMu_one {D M T : ℝ} (hD : 0 < D) (hM : 0 < M) (hT : 0 < T) :
    Tendsto (fun H : ℝ ↦ bridgeMaxMu D H M T) (𝓝[<] 1) atBot := by
  have hinv := tendsto_inv_nhdsGT_zero.comp (tendsto_bridgeMaxDenom_one_nhdsGT hD hT)
  have hmul := Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * M) hinv
  exact (tendsto_neg_atTop_atBot.comp hmul).congr fun H ↦ by
    simp only [Function.comp_apply, bridgeMaxMu_apply]; ring

end BrownianAndBoundaryLimits

section SchilderMaximumTails

private noncomputable def supIccMap (a b : ℝ) : C(Icc a b, ℝ) → ℝ :=
  fun y ↦ ⨆ t : Icc a b, y t

private lemma continuous_supIccMap {a b : ℝ} (hab : a ≤ b) :
    Continuous (supIccMap a b) := by
  have hne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have hbdd (y : C(Icc a b, ℝ)) : BddAbove (Set.range fun t : Icc a b ↦ y t) :=
    (isCompact_range y.continuous).bddAbove
  refine ⟨?_, ?_⟩
  · have hle : supIccMap a b y₂ ≤ supIccMap a b y₁ + dist y₁ y₂ := by
      refine ciSup_le fun t ↦ ?_
      have ht : |y₁ t - y₂ t| ≤ dist y₁ y₂ := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using (y₁ - y₂).norm_coe_le_norm t
      have hy₁ : y₁ t ≤ supIccMap a b y₁ := le_ciSup (hbdd y₁) t
      linarith [(abs_le.mp ht).1]
    linarith
  · have hle : supIccMap a b y₁ ≤ supIccMap a b y₂ + dist y₁ y₂ := by
      refine ciSup_le fun t ↦ ?_
      have ht : |y₁ t - y₂ t| ≤ dist y₁ y₂ := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using (y₁ - y₂).norm_coe_le_norm t
      have hy₂ : y₂ t ≤ supIccMap a b y₂ := le_ciSup (hbdd y₂) t
      linarith [(abs_le.mp ht).2]
    linarith

private lemma le_supIcc_iff_exists {a b M : ℝ} (hab : a ≤ b) {g : Icc a b → ℝ}
    (hg : Continuous g) :
    M ≤ (⨆ t : Icc a b, g t) ↔ ∃ t : Icc a b, M ≤ g t := by
  have hne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  have hbdd : BddAbove (Set.range g) := (isCompact_range hg).bddAbove
  refine ⟨fun hM ↦ ?_, fun ⟨t₀, ht₀⟩ ↦ ht₀.trans (le_ciSup hbdd t₀)⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn
    ⟨⟨a, left_mem_Icc.mpr hab⟩, Set.mem_univ _⟩ hg.continuousOn
  exact ⟨t₀, hM.trans (ciSup_le fun t ↦ ht₀ (Set.mem_univ t))⟩

private lemma schilderRate_scaled_bridgeMaxOptimalPath {D H M T c : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) :
    let f₀ : ScaledFbmRKHS D H := c • bridgeMaxOptimalPath D H M T
    schilderRate (fbmBridgeCov D H T) (isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1.le T)
      (continuous_fbmBridgeCov D hH0 T) 0 T
      (restrictToIcc 0 T f₀ (continuous_of_mem_scaledFbmRKHS hH0 f₀)) =
    ENNReal.ofReal (c ^ 2 * bridgeMaxAction D H M T) := by
  intro f₀
  let S := LinearMap.range (fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1.le 0 T).toLinearMap
  have h1 : scaledFbmKer D H (T / 2) ∈ S :=
    scaledFbmKer_mem_range_fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1.le 0 T ⟨by linarith,
      by linarith⟩
  have h2 : scaledFbmKer D H T ∈ S :=
    scaledFbmKer_mem_range_fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1.le 0 T ⟨hT.le, le_rfl⟩
  have hf₀_mem : f₀ ∈ S := S.smul_mem c (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h2))
  have hy₀_T : restrictToIcc 0 T f₀ (continuous_of_mem_scaledFbmRKHS hH0 f₀) ⟨T, hT.le, le_rfl⟩ =
    0 := by
    simp [f₀, bridgeMaxOptimalPath_T D hH0.ne' M T]
  rw [schilderRate_fbmBridgeCov_eq hD hH0 hH1.le hT hy₀_T,
    schilderRate_restrictToIcc_eq_of_mem_range D H hD.le hH0 hH1.le 0 T hf₀_mem,
    fbmAction_smul, fbmAction_bridgeMaxOptimalPath hD hH0 hH1 M hT]

private lemma schilderRate_fbmBridgeCov_ge_bridgeMaxAction {D H M T : ℝ}
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hM : 0 ≤ M) (hT : 0 < T)
    {y : C(Icc 0 T, ℝ)} (hy : M ≤ ⨆ t : Icc 0 T, y t) :
    ENNReal.ofReal (bridgeMaxAction D H M T) ≤
      schilderRate (fbmBridgeCov D H T) (isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1.le T)
        (continuous_fbmBridgeCov D hH0 T) 0 T y := by
  by_cases hyT : y ⟨T, hT.le, le_rfl⟩ = 0
  · rw [schilderRate_fbmBridgeCov_eq hD hH0 hH1.le hT hyT]
    refine schilderRate_ge_of_fbmAction_le D H hD.le hH0 hH1.le 0 T y
      (bridgeMaxAction D H M T) fun f hf ↦ ?_
    obtain ⟨t₀, ht₀⟩ := (le_supIcc_iff_exists hT.le y.continuous).mp hy
    refine bridgeMaxAction_le_fbmAction hD hH0 hH1 hM hT ?_ ⟨t₀.1, t₀.2, ?_⟩
    · rw [hf ⟨T, hT.le, le_rfl⟩, hyT]
    · rwa [hf t₀]
  · rw [schilderRate_fbmBridgeCov_eq_top_of_apply_T_ne_zero hD hH0 hH1.le hT hyT]
    exact le_top

/-- **Small-Noise Schilder Tail Asymptotic for the Maximum of Fractional Brownian Bridge**: for
`0 < D`, `0 < H < 1`, `0 < M`, and `0 < T`,
`ε * log P(sup_{t ∈ [0, T]} √ε B_t ≥ M) → -bridgeMaxAction D H M T` as `ε → 0⁺`. -/
theorem tendsto_fbmBridge_max_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H M T : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hM : 0 < M) (hT : 0 < T)
    {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P) (hX_cont : ∀ ω, Continuous (X · ω)) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real
      {ω | M ≤ ⨆ t : Icc 0 T, √ε * fbmBridge D H T X t.1 ω}))
      (𝓝[>] 0) (𝓝 (-bridgeMaxAction D H M T)) := by
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD.le hH0 hH1.le⟩
  let S_star := bridgeMaxAction D H M T
  have hS_pos : 0 < S_star := bridgeMaxAction_pos hD hH1 hM.ne' hT
  refine tendsto_real_mul_log_prob_of_sandwich_kernel
    (isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1.le T) (continuous_fbmBridgeCov D hH0 T) hT
    (isGaussianProcess_fbmBridge D H T hX.isGaussianProcess)
    (integral_fbmBridge hX T) (covariance_fbmBridge hX T)
    (fun ω ↦ continuous_fbmBridge D hH0 T (hX_cont ω))
    (fun ε ↦ {ω | M ≤ ⨆ t : Icc 0 T, √ε * fbmBridge D H T X t.1 ω})
    S_star hS_pos.le {y | M ≤ supIccMap 0 T y}
    (isClosed_Ici.preimage (continuous_supIccMap hT.le))
    (Eventually.of_forall fun _ _ hω ↦ hω)
    (fun _ hy ↦ schilderRate_fbmBridgeCov_ge_bridgeMaxAction hD hH0 hH1 hM.le hT hy)
    fun δ hδ ↦ ?_
  let c : ℝ := √(1 + δ / S_star)
  have hc_gt1 : 1 < c := Real.lt_sqrt_of_sq_lt (by linarith [div_pos hδ hS_pos])
  let f₀ : ScaledFbmRKHS D H := c • bridgeMaxOptimalPath D H M T
  let y₀ : C(Icc 0 T, ℝ) := restrictToIcc 0 T f₀ (continuous_of_mem_scaledFbmRKHS hH0 f₀)
  refine ⟨{y | M < supIccMap 0 T y}, isOpen_Ioi.preimage (continuous_supIccMap hT.le),
    Eventually.of_forall fun _ _ (hω : M < _) ↦ hω.le, y₀, ?_, ?_⟩
  · change M < ⨆ t : Icc 0 T, y₀ t
    let t_half : Icc (0 : ℝ) T := ⟨T / 2, by linarith, by linarith⟩
    have hy₀_half : y₀ t_half = c * M := by
      simp [y₀, f₀, t_half, bridgeMaxOptimalPath_half_T hD hH0 hH1 M hT]
    exact (by nlinarith : M < c * M).trans_le
      (hy₀_half ▸ le_ciSup (isCompact_range y₀.continuous).bddAbove t_half)
  · rw [schilderRate_scaled_bridgeMaxOptimalPath hD hH0 hH1 hT]
    have hc_sq : c ^ 2 * S_star = S_star + δ := by
      dsimp only [c]; rw [Real.sq_sqrt (by positivity)]; field_simp [hS_pos.ne']
    exact le_of_eq (congrArg ENNReal.ofReal hc_sq)

private lemma one_le_supIcc_inv_sq_iff {T M : ℝ} (hT : 0 ≤ T) (hM : 0 < M)
    {g : Icc 0 T → ℝ} (hg : Continuous g) :
    (1 : ℝ) ≤ (⨆ t : Icc 0 T, √(M ^ (-2 : ℝ)) * g t) ↔ M ≤ ⨆ t : Icc 0 T, g t := by
  have hsqrt : √(M ^ (-2 : ℝ)) = M⁻¹ := by
    rw [show M ^ (-2 : ℝ) = (M⁻¹) ^ 2 by rw [Real.rpow_neg hM.le, Real.rpow_two, inv_pow],
      Real.sqrt_sq (inv_nonneg.mpr hM.le)]
  rw [hsqrt, le_supIcc_iff_exists hT (g := fun t : Icc 0 T ↦ M⁻¹ * g t) (continuous_const.mul hg),
    le_supIcc_iff_exists hT hg]
  exact exists_congr fun _ ↦ by rw [← div_eq_inv_mul, le_div_iff₀ hM, one_mul]

private lemma tendsto_rpow_neg_two_nhdsGT :
    Tendsto (fun M : ℝ ↦ M ^ (-2 : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2),
    (eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ Real.rpow_pos_of_pos hM (-2)⟩

/-- **Large-`M` Tail Asymptotic for the Maximum of Fractional Brownian Bridge**: for `0 < D`,
`0 < H < 1`, and `0 < T`,
`M ^ (-2) * log P(sup_{t ∈ [0, T]} B_t ≥ M) → -1 / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H))`
as `M → +∞`. -/
theorem tendsto_fbmBridge_max_tail_large_M {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H T : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P) (hX_cont : ∀ ω, Continuous (X · ω)) :
    Tendsto (fun M : ℝ ↦ M ^ (-2 : ℝ) * Real.log (P.real
      {ω | M ≤ ⨆ t : Icc 0 T, fbmBridge D H T X t.1 ω}))
      atTop (𝓝 (-(1 / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H))))) := by
  have hsmall := tendsto_fbmBridge_max_tail hD hH0 hH1 zero_lt_one hT hX hX_cont
  rw [bridgeMaxAction_apply, one_pow] at hsmall
  refine (hsmall.comp tendsto_rpow_neg_two_nhdsGT).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  dsimp only [Function.comp_apply]; congr 3; ext ω; simp only [mem_ofPred_eq]
  exact one_le_supIcc_inv_sq_iff hT.le hM
    ((continuous_fbmBridge D hH0 T (hX_cont ω)).comp continuous_subtype_val)

private lemma tendsto_fbmExcursion_max_joint_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H M T η : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hM : 0 < M) (hT : 0 < T)
    (hη : η ∈ Ioo 0 (T / 2)) {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P)
    (hX_cont : ∀ ω, Continuous (X · ω)) :
    let E_pos : Set Ω := {ω | ∀ t ∈ Icc η (T - η), 0 < fbmBridge D H T X t ω}
    Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real
      ({ω | M ≤ ⨆ t : Icc 0 T, √ε * fbmBridge D H T X t.1 ω} ∩ E_pos)))
      (𝓝[>] 0) (𝓝 (-bridgeMaxAction D H M T)) := by
  intro E_pos
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD.le hH0 hH1.le⟩
  have hB_cont : ∀ ω, Continuous (fbmBridge D H T X · ω) :=
    fun ω ↦ continuous_fbmBridge D hH0 T (hX_cont ω)
  let S_star := bridgeMaxAction D H M T
  have hS_pos : 0 < S_star := bridgeMaxAction_pos hD hH1 hM.ne' hT
  refine tendsto_real_mul_log_prob_of_sandwich_kernel
    (isCovarianceKernel_fbmBridgeCov hD.le hH0 hH1.le T) (continuous_fbmBridgeCov D hH0 T) hT
    (isGaussianProcess_fbmBridge D H T hX.isGaussianProcess)
    (integral_fbmBridge hX T) (covariance_fbmBridge hX T) hB_cont
    (fun ε ↦ {ω | M ≤ ⨆ t : Icc 0 T, √ε * fbmBridge D H T X t.1 ω} ∩ E_pos)
    S_star hS_pos.le {y | M ≤ supIccMap 0 T y}
    (isClosed_Ici.preimage (continuous_supIccMap hT.le))
    (Eventually.of_forall fun _ _ hω ↦ hω.1)
    (fun _ hy ↦ schilderRate_fbmBridgeCov_ge_bridgeMaxAction hD hH0 hH1 hM.le hT hy)
    fun δ hδ ↦ ?_
  let c : ℝ := √(1 + δ / S_star)
  have hc_gt1 : 1 < c := Real.lt_sqrt_of_sq_lt (by linarith [div_pos hδ hS_pos])
  let f₀ : ScaledFbmRKHS D H := c • bridgeMaxOptimalPath D H M T
  let y₀ : C(Icc 0 T, ℝ) := restrictToIcc 0 T f₀ (continuous_of_mem_scaledFbmRKHS hH0 f₀)
  let K_η : Set (Icc (0 : ℝ) T) := Subtype.val ⁻¹' Icc η (T - η)
  have hK_compact : IsCompact K_η := (isClosed_Icc.preimage continuous_subtype_val).isCompact
  have hK_ne : K_η.Nonempty :=
    ⟨⟨T / 2, by linarith [hη.1], by linarith [hη.2]⟩, by linarith [hη.2], by linarith [hη.2]⟩
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ :=
    hK_compact.exists_isMinOn hK_ne y₀.continuous.continuousOn
  have ht_min_Ioo : t_min.1 ∈ Ioo 0 T :=
    ⟨lt_of_lt_of_le hη.1 ht_min_mem.1, lt_of_le_of_lt ht_min_mem.2 (by linarith [hη.1])⟩
  have hm₀_pos : 0 < y₀ t_min := by
    simp only [y₀, f₀, restrictToIcc_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (zero_lt_one.trans hc_gt1)
      (bridgeMaxOptimalPath_pos_on_Ioo hD hH0 hH1 hM hT ht_min_Ioo)
  let r : ℝ := min (y₀ t_min / 2) ((c - 1) * M / 2)
  have hr_pos : 0 < r := lt_min (half_pos hm₀_pos)
    (div_pos (mul_pos (sub_pos.mpr hc_gt1) hM) two_pos)
  refine ⟨Metric.ball y₀ r, Metric.isOpen_ball, ?_, y₀, Metric.mem_ball_self hr_pos, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε) ω hω
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hω
    let Zω : C(Icc 0 T, ℝ) := √ε • restrictToIcc 0 T (fbmBridge D H T X · ω) (hB_cont ω)
    refine ⟨?_, fun t ht ↦ ?_⟩
    · let t_half : Icc (0 : ℝ) T := ⟨T / 2, by linarith, by linarith⟩
      have hdiff : |Zω t_half - y₀ t_half| < (c - 1) * M / 2 :=
        ((by simpa [Real.norm_eq_abs] using (Zω - y₀).norm_coe_le_norm t_half :
          |Zω t_half - y₀ t_half| ≤ ‖Zω - y₀‖)).trans_lt (hω.trans_le (min_le_right _ _))
      have hy₀_half : y₀ t_half = c * M := by
        simp [y₀, f₀, t_half, bridgeMaxOptimalPath_half_T hD hH0 hH1 M hT]
      have hZ_gt : M ≤ Zω t_half := by nlinarith [(abs_lt.mp hdiff).1, hy₀_half]
      exact hZ_gt.trans (le_ciSup (isCompact_range Zω.continuous).bddAbove t_half)
    · let t' : Icc (0 : ℝ) T := ⟨t, by linarith [hη.1, ht.1], by linarith [hη.1, ht.2]⟩
      have hmin_le : y₀ t_min ≤ y₀ t' := ht_min_le ht
      have hdiff : |Zω t' - y₀ t'| < y₀ t_min / 2 :=
        ((by simpa [Real.norm_eq_abs] using (Zω - y₀).norm_coe_le_norm t' :
          |Zω t' - y₀ t'| ≤ ‖Zω - y₀‖)).trans_lt (hω.trans_le (min_le_left _ _))
      have hZ_pos : 0 < √ε * fbmBridge D H T X t ω := by
        change 0 < Zω t'; linarith [(abs_lt.mp hdiff).1]
      exact pos_of_mul_pos_right hZ_pos (Real.sqrt_nonneg ε)
  · rw [schilderRate_scaled_bridgeMaxOptimalPath hD hH0 hH1 hT]
    have hc_sq : c ^ 2 * S_star = S_star + δ := by
      dsimp only [c]; rw [Real.sq_sqrt (by positivity)]; field_simp [hS_pos.ne']
    exact le_of_eq (congrArg ENNReal.ofReal hc_sq)

/-- **Strict Positivity of the Excursion Conditioning Probability**: for `0 < D`, `0 < H < 1`,
`0 < T`, and any interior positivity margin `η ∈ (0, T / 2)`, the event that `fbmBridge D H T X`
remains strictly positive on `[η, T - η]` has strictly positive probability. -/
theorem fbmBridge_pos_prob_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H T η : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    (hη : η ∈ Ioo 0 (T / 2)) {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P)
    (hX_cont : ∀ ω, Continuous (X · ω)) :
    0 < P.real {ω | ∀ t ∈ Icc η (T - η), 0 < fbmBridge D H T X t ω} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let E_pos : Set Ω := {ω | ∀ t ∈ Icc η (T - η), 0 < fbmBridge D H T X t ω}
  have hlim := tendsto_fbmExcursion_max_joint_tail hD hH0 hH1 zero_lt_one hT hη hX hX_cont
  have hneg : -bridgeMaxAction D H 1 T < 0 :=
    neg_lt_zero.mpr (bridgeMaxAction_pos hD hH1 one_ne_zero hT)
  obtain ⟨ε₀, hlt⟩ := (hlim.eventually (Iio_mem_nhds hneg)).exists
  have hne0 :
      P.real ({ω | (1 : ℝ) ≤ ⨆ t : Icc 0 T, √ε₀ * fbmBridge D H T X t.1 ω} ∩ E_pos) ≠ 0 := by
    intro h0; rw [h0, Real.log_zero, mul_zero] at hlt; exact lt_irrefl (0 : ℝ) hlt
  have hpos_inter :
      0 < P.real ({ω | (1 : ℝ) ≤ ⨆ t : Icc 0 T, √ε₀ * fbmBridge D H T X t.1 ω} ∩ E_pos) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hne0)
  exact hpos_inter.trans_le (measureReal_mono inter_subset_right (measure_ne_top P E_pos))

/-- **Small-Noise Schilder Tail Asymptotic for the Maximum of Fractional Brownian Excursion**: for
`0 < D`, `0 < H < 1`, `0 < M`, `0 < T`, and any interior positivity margin `η ∈ (0, T / 2)`,
conditioning the fractional Brownian bridge on staying strictly positive over `[η, T - η]` yields
the exact same exponential tail rate `-bridgeMaxAction D H M T` as the unconditioned bridge. -/
theorem tendsto_fbmExcursion_max_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H M T η : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hM : 0 < M) (hT : 0 < T)
    (hη : η ∈ Ioo 0 (T / 2)) {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P)
    (hX_cont : ∀ ω, Continuous (X · ω)) :
    let E_pos : Set Ω := {ω | ∀ t ∈ Icc η (T - η), 0 < fbmBridge D H T X t ω}
    Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real
      ({ω | M ≤ ⨆ t : Icc 0 T, √ε * fbmBridge D H T X t.1 ω} ∩ E_pos) / P.real E_pos))
      (𝓝[>] 0) (𝓝 (-bridgeMaxAction D H M T)) := by
  intro E_pos
  have hjoint := tendsto_fbmExcursion_max_joint_tail hD hH0 hH1 hM hT hη hX hX_cont
  have hE_pos : 0 < P.real E_pos := fbmBridge_pos_prob_pos hD hH0 hH1 hT hη hX hX_cont
  have hneg : -bridgeMaxAction D H M T < 0 :=
    neg_lt_zero.mpr (bridgeMaxAction_pos hD hH1 hM.ne' hT)
  have hden_lim : Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real E_pos)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_id.continuousWithinAt (x := (0 : ℝ)) (s := Ioi (0 : ℝ))).tendsto
      |>.mul_const (Real.log (P.real E_pos))
  have hdiff := hjoint.sub hden_lim
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [hjoint.eventually (Iio_mem_nhds hneg)] with ε hlt
  have hnum_ne : P.real ({ω | M ≤ ⨆ t : Icc 0 T, √ε * fbmBridge D H T X t.1 ω} ∩ E_pos) ≠ 0 := by
    intro h0; rw [h0, Real.log_zero, mul_zero] at hlt; exact lt_irrefl (0 : ℝ) hlt
  rw [Real.log_div hnum_ne hE_pos.ne', mul_sub]

/-- **Large-`M` Conditional Tail Asymptotic for the Maximum of Fractional Brownian Excursion**: for
`0 < D`, `0 < H < 1`, `0 < T`, and any interior positivity margin `η ∈ (0, T / 2)`,
`M ^ (-2) * log P(sup_{t ∈ [0, T]} B_t ≥ M | ∀ t ∈ [η, T - η], B_t > 0) →
-1 / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H))` as `M → +∞`. -/
theorem tendsto_fbmExcursion_max_tail_large_M {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H T η : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    (hη : η ∈ Ioo 0 (T / 2)) {X : ℝ → Ω → ℝ} (hX : IsScaledTwoSidedFBM D H X P)
    (hX_cont : ∀ ω, Continuous (X · ω)) :
    let E_pos : Set Ω := {ω | ∀ t ∈ Icc η (T - η), 0 < fbmBridge D H T X t ω}
    Tendsto (fun M : ℝ ↦ M ^ (-2 : ℝ) * Real.log (P.real
      ({ω | M ≤ ⨆ t : Icc 0 T, fbmBridge D H T X t.1 ω} ∩ E_pos) / P.real E_pos))
      atTop (𝓝 (-(1 / ((4 ^ (1 - H) - 1) * D * T ^ (2 * H))))) := by
  intro E_pos
  have hsmall := tendsto_fbmExcursion_max_tail hD hH0 hH1 zero_lt_one hT hη hX hX_cont
  rw [bridgeMaxAction_apply, one_pow] at hsmall
  refine (hsmall.comp tendsto_rpow_neg_two_nhdsGT).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  dsimp only [Function.comp_apply, E_pos]; congr 4; ext ω
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact and_congr_left fun _ ↦ one_le_supIcc_inv_sq_iff hT.le hM
    ((continuous_fbmBridge D hH0 T (hX_cont ω)).comp continuous_subtype_val)

end SchilderMaximumTails

end Papers.arxiv_2204_01112
