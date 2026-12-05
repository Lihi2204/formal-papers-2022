module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Parvaz, "Poissonian Blurred Image
   Deconvolution by Framelet based Local Minimal Prior", arXiv:2206.05283 (v1),
   https://arxiv.org/abs/2206.05283. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2206_05283.FrameletPrior
public import Papers.arxiv_2206_05283.NonBlindDeconv

import Mathlib.Tactic

/-!
# Blind Poissonian Image Deconvolution, Quantitative Evaluation Metrics, and 2D Synthesis

This module formalizes Section 3.3 ("Blind deconvolution problem", including Algorithm 2) and
Section 4 ("Experiment results": relative Frobenius error, MSE, PSNR, SSIM, and simulation
parameter grid) of Reza Parvaz, *"Poissonian Blurred Image Deconvolution by Framelet based Local
Minimal Prior"*, arXiv:2206.05283 (v1), under standard Lean axioms, and synthesizes the
two-dimensional framelet and fractional-gradient operators with the non-blind and blind ADMM
variational models.

## Main declarations

* **Section 3.3 — PSF Simplex, 2D Variational Objectives, Kernel Updates, and Algorithm 2**:
  - `PSFSimplex`, `mem_PSFSimplex_iff`, `mem_PSFSimplex_iff_isNormalizedPSF`,
    `convex_PSFSimplex`, `avgKernel`, `avgKernel_mem_PSFSimplex`: The point spread function
    simplex $\omega = \{k \mid k \ge 0, \sum k = 1\}$, its convexity, equivalence with
    `IsNormalizedPSF`, and the uniform average kernel $k^0$.
  - `grayToColor`, `fpmp2D`, `glGradVec`, `l1Norm_glGradVec`, `l0Norm_glGradVec`,
    `l2NormSq_glGradVec`, `nonBlindObjective2D`, `blindObjective`, `blindObjective2D`,
    `blindKernelSubproblemObj`, `blindObjective_sub_blindKernelSubproblemObj_indep_of_k`,
    `blindObjective_le_iff_blindKernelSubproblemObj_le`: Concrete 2D coupling of the 9-subband
    B-spline framelet local minimal prior and Grünwald–Letnikov fractional gradient with the
    non-blind and blind deconvolution objectives, and equivalence of $k$-minimization with the
    kernel subproblem.
  - `rlCorrelationRatio`, `blindKernelRawUpdate`, `blindKernelRawUpdate_nonneg`,
    `blindKernelNormalize`, `blindKernelNormalize_mem_PSFSimplex`,
    `blindKernelNormalize_eq_self_of_mem_PSFSimplex`, `blindKernelNormalize_smul`,
    `blindKernelUpdate`, `BlindDeconvState`, `initBlindDeconvState`, `blindDeconvStep`,
    `blindDeconvStep_k_mem_PSFSimplex`: Multiplicative Richardson–Lucy–TV kernel update,
    simplex normalization properties, and Algorithm 2 alternating iteration.
* **Section 4 — Quantitative Restoration Metrics (Frobenius Error, MSE, PSNR, SSIM)**:
  - `frobNorm`, `frobNorm_nonneg`, `frobNorm_eq_zero_iff`, `relFrobError`, `relFrobError_nonneg`,
    `relFrobError_eq_zero_iff`: Frobenius norm and relative error stopping criterion.
  - `mse`, `mse_nonneg`, `mse_comm`, `mse_self`, `mse_eq_zero_iff`, `psnr`, `psnr_comm`,
    `psnr_lt_psnr_of_mse_lt`: Mean squared error and peak signal-to-noise ratio with strict
    anti-monotonicity in MSE.
  - `imgMean`, `imgCov`, `imgVar`, `imgCov_comm`, `imgVar_nonneg`,
    `two_mul_imgCov_le_add_imgVar`, `ssimPaper`, `ssimStandard`, `ssimPaper_comm`,
    `ssimStandard_comm`, `ssimStandard_self`, `ssimStandard_le_one`, `ssimPaper_self_lt_one`,
    `exists_ssimPaper_self_ne_one`: Image mean, covariance, variance, standard SSIM, verbatim
    paper SSIM, and self-similarity discrepancy analysis.
* **Intended-Domain 2D Synthesis**:
  - `intended_domain_nonblind_and_blind_nonvacuity`: Joint non-vacuity and simultaneous
    satisfaction of the framelet tight-frame reconstruction, fractional gradient, ADMM subproblem
    optimality, blind kernel simplex preservation, and metric properties on a concrete $4 \times 4$
    2D image deconvolution instance with simulation parameters from Section 4.

## Source correspondence

Source file: `parvaz.tex` (arXiv:2206.05283v1):
* Section 3.1, Eq. (3.1) (`\eqref{e4}`, line 262) and Section 3.3 (lines 438–455):
  `PSFSimplex`, `avgKernel`, `fpmp2D`, `glGradVec`, `nonBlindObjective2D`, `blindObjective`,
  `blindObjective2D`, `blindKernelSubproblemObj`,
  `blindObjective_sub_blindKernelSubproblemObj_indep_of_k`,
  `blindObjective_le_iff_blindKernelSubproblemObj_le`.
* Section 3.3, Eq. (3.20)–(3.21) (`\eqref{aw0}`–`\eqref{aw1}`, lines 458–462) and Algorithm 2
  (lines 471–491): `rlCorrelationRatio`, `blindKernelRawUpdate`, `blindKernelNormalize`,
  `blindKernelUpdate`, `BlindDeconvState`, `initBlindDeconvState`, `blindDeconvStep`.
* Section 4, stopping criterion, PSNR, SSIM, and simulation parameters (lines 501–529):
  `frobNorm`, `relFrobError`, `mse`, `psnr`, `imgMean`, `imgCov`, `imgVar`, `ssimPaper`,
  `ssimStandard`, `intended_domain_nonblind_and_blind_nonvacuity`.

## Formalization Notes

* Section 4, line 518 displays the SSIM formula as
  $\mathrm{SSIM} = \frac{(\mu_o \mu_r + C_1)(2\sigma_{or} + C_2)}
  {(\mu_o^2 + \mu_r^2 + C_1)(\sigma_o + \sigma_r + C_2)}$, omitting the factor of $2$ before
  $\mu_o \mu_r$ in the luminance numerator (and writing $\sigma_o, \sigma_r$ for the variances).
  With the omitted factor of $2$, comparing an image $o$ with itself yields
  $\mathrm{ssimPaper}(C_1, C_2, o, o) = \frac{\mu_o^2 + C_1}{2\mu_o^2 + C_1} < 1$ whenever
  $\mu_o \ne 0$ and $C_1, C_2 > 0$ (`ssimPaper_self_lt_one`, `exists_ssimPaper_self_ne_one`),
  whereas the standard SSIM formula `ssimStandard` with $2\mu_o\mu_r + C_1$ satisfies
  $\mathrm{ssimStandard}(C_1, C_2, o, o) = 1$ and $\mathrm{ssimStandard}(C_1, C_2, o, r) \le 1$
  (`ssimStandard_self`, `ssimStandard_le_one`). See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_05283

/-! ### Section 3.3: PSF Simplex $\omega$ and Uniform Average Kernel -/

/-- The point spread function (PSF) probability simplex
$\omega = \{k : \kappa \to \mathbb{R} \mid (\forall i, k_i \ge 0) \wedge \sum_i k_i = 1\}$
over a finite kernel support domain $\kappa$. -/
def PSFSimplex (κ : Type*) [Fintype κ] : Set (κ → ℝ) :=
  {k | (∀ i, 0 ≤ k i) ∧ ∑ i : κ, k i = 1}

/-- Definitional expansion of `PSFSimplex`. -/
theorem PSFSimplex_def (κ : Type*) [Fintype κ] :
    PSFSimplex κ = {k | (∀ i, 0 ≤ k i) ∧ ∑ i : κ, k i = 1} := by rfl

/-- Characterization of membership in `PSFSimplex`. -/
@[simp, grind =] theorem mem_PSFSimplex_iff {κ : Type*} [Fintype κ] (k : κ → ℝ) :
    k ∈ PSFSimplex κ ↔ (∀ i, 0 ≤ k i) ∧ ∑ i : κ, k i = 1 := Iff.rfl

/-- Every kernel in `PSFSimplex` is pointwise non-negative. -/
theorem mem_PSFSimplex_nonneg {κ : Type*} [Fintype κ] {k : κ → ℝ}
    (hk : k ∈ PSFSimplex κ) (i : κ) : 0 ≤ k i := hk.1 i

/-- Every kernel in `PSFSimplex` has total sum equal to $1$. -/
theorem mem_PSFSimplex_sum_eq_one {κ : Type*} [Fintype κ] {k : κ → ℝ}
    (hk : k ∈ PSFSimplex κ) : ∑ i : κ, k i = 1 := hk.2

/-- Every coordinate of a kernel in `PSFSimplex` is bounded above by $1$. -/
theorem mem_PSFSimplex_le_one {κ : Type*} [Fintype κ] {k : κ → ℝ}
    (hk : k ∈ PSFSimplex κ) (i : κ) : k i ≤ 1 := by
  rw [← hk.2]
  exact Finset.single_le_sum (fun j _ ↦ hk.1 j) (Finset.mem_univ i)

/-- Equivalence between `PSFSimplex (ZMod m × ZMod n)` and `IsNormalizedPSF` on 2D images. -/
theorem mem_PSFSimplex_iff_isNormalizedPSF {m n : ℕ} [NeZero m] [NeZero n]
    (k : Image2D m n) : k ∈ PSFSimplex (ZMod m × ZMod n) ↔ IsNormalizedPSF k := by
  rw [mem_PSFSimplex_iff, IsNormalizedPSF_def]

/-- The 2D Dirac delta impulse kernel `delta2D` belongs to `PSFSimplex`. -/
theorem delta2D_mem_PSFSimplex {m n : ℕ} [NeZero m] [NeZero n] :
    (delta2D : Image2D m n) ∈ PSFSimplex (ZMod m × ZMod n) :=
  (mem_PSFSimplex_iff_isNormalizedPSF delta2D).mpr isNormalizedPSF_delta2D

/-- The PSF simplex $\omega$ is a convex subset of $\kappa \to \mathbb{R}$. -/
theorem convex_PSFSimplex (κ : Type*) [Fintype κ] : Convex ℝ (PSFSimplex κ) := by
  intro k₁ hk₁ k₂ hk₂ a b ha hb hab
  rw [mem_PSFSimplex_iff] at hk₁ hk₂ ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hk₁.1 i)) (mul_nonneg hb (hk₂.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hk₁.2, hk₂.2, mul_one, hab]

/-- The uniform average kernel $k^0_i = 1 / |\kappa|$ used to initialize Algorithm 2. -/
noncomputable def avgKernel (κ : Type*) [Fintype κ] : κ → ℝ :=
  fun _ ↦ 1 / (Fintype.card κ : ℝ)

/-- Definitional expansion of `avgKernel`. -/
theorem avgKernel_def (κ : Type*) [Fintype κ] :
    avgKernel κ = fun _ ↦ 1 / (Fintype.card κ : ℝ) := by rfl

/-- Pointwise evaluation of `avgKernel`. -/
@[simp, grind =] theorem avgKernel_apply (κ : Type*) [Fintype κ] (i : κ) :
    avgKernel κ i = 1 / (Fintype.card κ : ℝ) := by rfl

/-- The uniform average kernel is pointwise non-negative. -/
theorem avgKernel_nonneg (κ : Type*) [Fintype κ] (i : κ) : 0 ≤ avgKernel κ i := by
  rw [avgKernel_apply]
  positivity

/-- On a nonempty kernel domain $\kappa$, the uniform average kernel is strictly positive at
every coordinate. -/
theorem avgKernel_pos (κ : Type*) [Fintype κ] [Nonempty κ] (i : κ) :
    0 < avgKernel κ i := by
  rw [avgKernel_apply]
  exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- On any finite nonempty domain $\kappa$, the uniform average kernel belongs to `PSFSimplex κ`. -/
theorem avgKernel_mem_PSFSimplex {κ : Type*} [Fintype κ] [Nonempty κ] :
    avgKernel κ ∈ PSFSimplex κ := by
  rw [mem_PSFSimplex_iff]
  refine ⟨avgKernel_nonneg κ, ?_⟩
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avgKernel_apply, hcard]

/-- On an $m \times n$ 2D domain, `avgKernel` satisfies `IsNormalizedPSF`. -/
theorem isNormalizedPSF_avgKernel {m n : ℕ} [NeZero m] [NeZero n] :
    IsNormalizedPSF (avgKernel (ZMod m × ZMod n)) :=
  (mem_PSFSimplex_iff_isNormalizedPSF _).mp avgKernel_mem_PSFSimplex

/-! ### 2D Spatial Specializations of Non-Blind and Blind Deconvolution Objectives -/

/-- Embedding of a single-channel 2D grayscale image `Image2D m n` into a 1-channel color image
`ColorImage2D m n (Fin 1)`. -/
def grayToColor {m n : ℕ} (x : Image2D m n) : ColorImage2D m n (Fin 1) :=
  fun p _ ↦ x p

/-- Definitional expansion of `grayToColor`. -/
theorem grayToColor_def {m n : ℕ} (x : Image2D m n) :
    grayToColor x = fun p _ ↦ x p := by rfl

/-- Pointwise evaluation of `grayToColor`. -/
@[simp, grind =] theorem grayToColor_apply {m n : ℕ}
    (x : Image2D m n) (p : ZMod m × ZMod n) (c : Fin 1) :
    grayToColor x p c = x p := by rfl

/-- Channelwise 2D convolution on `grayToColor x` agrees with single-channel `conv2D`. -/
@[simp, grind =] theorem conv2DColor_grayToColor {m n : ℕ} [NeZero m] [NeZero n]
    (k x : Image2D m n) : conv2DColor k (grayToColor x) = grayToColor (conv2D k x) := by
  ext p c
  simp [conv2DColor_apply, grayToColor_apply]

/-- Multi-channel 2D framelet transform on `grayToColor x` agrees with `framelet2D`. -/
@[simp, grind =] theorem framelet2DColor_grayToColor {m n : ℕ}
    (ab : Fin 3 × Fin 3) (x : Image2D m n) :
    framelet2DColor ab (grayToColor x) = grayToColor (framelet2D ab x) := by
  ext p c
  simp [framelet2DColor_apply, grayToColor_apply]

/-- For a single-channel image embedded via `grayToColor`, the channel minimum of subband $W_{ab}$
at pixel $p$ equals $(W_{ab} x)(p)$. -/
@[simp, grind =] theorem channelMinFramelet_grayToColor {m n : ℕ}
    (ab : Fin 3 × Fin 3) (x : Image2D m n) (p : ZMod m × ZMod n) :
    channelMinFramelet ab (grayToColor x) p = framelet2D ab x p := by
  apply le_antisymm
  · simpa [framelet2DColor_apply, grayToColor_apply] using
      channelMinFramelet_le ab (grayToColor x) p (0 : Fin 1)
  · rw [le_channelMinFramelet_iff]
    intro c
    simp [framelet2DColor_apply, grayToColor_apply]

/-- Flattened 2D Framelet Patch-Wise Minimal Pixels (FPMP) operator
$P_w : \mathrm{Image2D}\, m\, n \to ((\mathrm{Fin}\, 3 \times \mathrm{Fin}\, 3) \times \iota_P \to
\mathbb{R})$ on single-channel 2D images. -/
noncomputable def fpmp2D {m n : ℕ} {ι_P : Type*}
    (Ω : ι_P → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (x : Image2D m n) : (Fin 3 × Fin 3) × ι_P → ℝ :=
  fun abi ↦ fpmp Ω hΩ (grayToColor x) abi.1 abi.2

/-- Definitional expansion of `fpmp2D`. -/
theorem fpmp2D_def {m n : ℕ} {ι_P : Type*}
    (Ω : ι_P → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (x : Image2D m n) :
    fpmp2D Ω hΩ x = fun abi ↦ fpmp Ω hΩ (grayToColor x) abi.1 abi.2 := by rfl

/-- Pointwise evaluation of `fpmp2D`. -/
@[simp, grind =] theorem fpmp2D_apply {m n : ℕ} {ι_P : Type*}
    (Ω : ι_P → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (x : Image2D m n) (abi : (Fin 3 × Fin 3) × ι_P) :
    fpmp2D Ω hΩ x abi = fpmp Ω hΩ (grayToColor x) abi.1 abi.2 := by rfl

/-- Direct patch-infimum formula for `fpmp2D` in terms of `framelet2D`:
$P_w(x)(ab, i) = \min_{p \in \Omega_i} (W_{ab} x)(p)$. -/
theorem fpmp2D_eq_inf'_framelet2D {m n : ℕ} {ι_P : Type*}
    (Ω : ι_P → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (x : Image2D m n) (ab : Fin 3 × Fin 3) (i : ι_P) :
    fpmp2D Ω hΩ x (ab, i) = (Ω i).inf' (hΩ i) (fun p ↦ framelet2D ab x p) := by
  rw [fpmp2D_apply, fpmp_def, patchMinSubband_eq_inf'_channelMinFramelet]
  refine Finset.inf'_congr (hΩ i) rfl (fun p _ ↦ ?_)
  exact channelMinFramelet_grayToColor ab x p

/-- Flattened 2D Grünwald–Letnikov fractional gradient vector
$\nabla^\alpha x : \mathrm{Bool} \times (\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}) \to
\mathbb{R}$, stacking the horizontal derivative `glDerivH α L x` (`true`) and vertical derivative
`glDerivV α L x` (`false`). -/
noncomputable def glGradVec {m n : ℕ} (α : ℝ) (L : ℕ) (x : Image2D m n) :
    Bool × (ZMod m × ZMod n) → ℝ :=
  fun bp ↦ if bp.1 then glDerivH α L x bp.2 else glDerivV α L x bp.2

/-- Definitional expansion of `glGradVec`. -/
theorem glGradVec_def {m n : ℕ} (α : ℝ) (L : ℕ) (x : Image2D m n) :
    glGradVec α L x =
      fun bp ↦ if bp.1 then glDerivH α L x bp.2 else glDerivV α L x bp.2 := by rfl

/-- Pointwise evaluation of `glGradVec`. -/
@[simp, grind =] theorem glGradVec_apply {m n : ℕ} (α : ℝ) (L : ℕ) (x : Image2D m n)
    (bp : Bool × (ZMod m × ZMod n)) :
    glGradVec α L x bp =
      if bp.1 then glDerivH α L x bp.2 else glDerivV α L x bp.2 := by rfl

/-- Horizontal (`true`) component of `glGradVec` equals `(glGrad α L x).1`. -/
theorem glGradVec_true {m n : ℕ} (α : ℝ) (L : ℕ) (x : Image2D m n)
    (p : ZMod m × ZMod n) : glGradVec α L x (true, p) = (glGrad α L x).1 p := by
  rw [glGradVec_apply, glGrad_fst]; rfl

/-- Vertical (`false`) component of `glGradVec` equals `(glGrad α L x).2`. -/
theorem glGradVec_false {m n : ℕ} (α : ℝ) (L : ℕ) (x : Image2D m n)
    (p : ZMod m × ZMod n) : glGradVec α L x (false, p) = (glGrad α L x).2 p := by
  rw [glGradVec_apply, glGrad_snd]; rfl

/-- Additivity of `glGradVec`. -/
theorem glGradVec_add {m n : ℕ} (α : ℝ) (L : ℕ) (u v : Image2D m n) :
    glGradVec α L (u + v) = glGradVec α L u + glGradVec α L v := by
  ext ⟨b, p⟩
  cases b
  · change glDerivV α L (u + v) p = glDerivV α L u p + glDerivV α L v p
    rw [glDerivV_add]; rfl
  · change glDerivH α L (u + v) p = glDerivH α L u p + glDerivH α L v p
    rw [glDerivH_add]; rfl

/-- Scalar homogeneity of `glGradVec`. -/
theorem glGradVec_smul {m n : ℕ} (α : ℝ) (L : ℕ) (c : ℝ) (u : Image2D m n) :
    glGradVec α L (c • u) = c • glGradVec α L u := by
  ext ⟨b, p⟩
  cases b
  · change glDerivV α L (c • u) p = c * glDerivV α L u p
    rw [glDerivV_smul]; rfl
  · change glDerivH α L (c • u) p = c * glDerivH α L u p
    rw [glDerivH_smul]; rfl

/-- Subtraction linearity of `glGradVec`. -/
theorem glGradVec_sub {m n : ℕ} (α : ℝ) (L : ℕ) (u v : Image2D m n) :
    glGradVec α L (u - v) = glGradVec α L u - glGradVec α L v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, glGradVec_add, glGradVec_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- The $\ell_1$ norm of `glGradVec α L x` decomposes into the sum of horizontal and vertical
fractional derivative $\ell_1$ norms:
$\|\nabla^\alpha x\|_1 = \|\nabla_h^\alpha x\|_1 + \|\nabla_v^\alpha x\|_1$. -/
@[simp] theorem l1Norm_glGradVec {m n : ℕ} [NeZero m] [NeZero n]
    (α : ℝ) (L : ℕ) (x : Image2D m n) :
    l1Norm (glGradVec α L x) = l1Norm (glDerivH α L x) + l1Norm (glDerivV α L x) := by
  change (∑ bp : Bool × (ZMod m × ZMod n), |glGradVec α L x bp|) =
    (∑ p : ZMod m × ZMod n, |glDerivH α L x p|) +
      (∑ p : ZMod m × ZMod n, |glDerivV α L x p|)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [glGradVec_apply, ↓reduceIte, Bool.false_eq_true]

/-- The $\ell_0$ counting norm of `glGradVec α L x` decomposes into the sum of horizontal and
vertical fractional derivative $\ell_0$ norms:
$\|\nabla^\alpha x\|_0 = \|\nabla_h^\alpha x\|_0 + \|\nabla_v^\alpha x\|_0$. -/
@[simp] theorem l0Norm_glGradVec {m n : ℕ} [NeZero m] [NeZero n]
    (α : ℝ) (L : ℕ) (x : Image2D m n) :
    l0Norm (glGradVec α L x) = l0Norm (glDerivH α L x) + l0Norm (glDerivV α L x) := by
  change (∑ bp : Bool × (ZMod m × ZMod n), if glGradVec α L x bp = 0 then (0 : ℝ) else 1) =
    (∑ p : ZMod m × ZMod n, if glDerivH α L x p = 0 then (0 : ℝ) else 1) +
      (∑ p : ZMod m × ZMod n, if glDerivV α L x p = 0 then (0 : ℝ) else 1)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [glGradVec_apply, ↓reduceIte, Bool.false_eq_true]

/-- The squared $\ell_2$ norm of `glGradVec α L x` decomposes into the sum of horizontal and
vertical fractional derivative squared $\ell_2$ norms:
$\|\nabla^\alpha x\|_2^2 = \|\nabla_h^\alpha x\|_2^2 + \|\nabla_v^\alpha x\|_2^2$. -/
@[simp] theorem l2NormSq_glGradVec {m n : ℕ} [NeZero m] [NeZero n]
    (α : ℝ) (L : ℕ) (x : Image2D m n) :
    l2NormSq (glGradVec α L x) = l2NormSq (glDerivH α L x) + l2NormSq (glDerivV α L x) := by
  change (∑ bp : Bool × (ZMod m × ZMod n), (glGradVec α L x bp) ^ 2) =
    (∑ p : ZMod m × ZMod n, (glDerivH α L x p) ^ 2) +
      (∑ p : ZMod m × ZMod n, (glDerivV α L x p) ^ 2)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [glGradVec_apply, ↓reduceIte, Bool.false_eq_true]

/-- Concrete 2D primal non-blind deconvolution objective
$\mu \langle 1, k \circledast x - y \log(k \circledast x) \rangle + \lambda \|P_w(x)\|_0 +
\|\nabla^\alpha x\|_l + \delta_{\mathbb{R}_+^N}(x)$
coupling `conv2D`, `fpmp2D`, and `glGradVec` with `nonBlindObjective`. -/
noncomputable def nonBlindObjective2D {m n : ℕ} [NeZero m] [NeZero n]
    {ι_P : Type*} [Fintype ι_P]
    (μ lam : ℝ) (l : ℕ) (α : ℝ) (L : ℕ)
    (Ω : ι_P → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (y k x : Image2D m n) : ℝ :=
  nonBlindObjective μ lam l y (conv2D k) (fpmp2D Ω hΩ) (glGradVec α L) x

/-- Definitional expansion of `nonBlindObjective2D`. -/
theorem nonBlindObjective2D_def {m n : ℕ} [NeZero m] [NeZero n]
    {ι_P : Type*} [Fintype ι_P]
    (μ lam : ℝ) (l : ℕ) (α : ℝ) (L : ℕ)
    (Ω : ι_P → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (y k x : Image2D m n) :
    nonBlindObjective2D μ lam l α L Ω hΩ y k x =
      nonBlindObjective μ lam l y (conv2D k) (fpmp2D Ω hΩ) (glGradVec α L) x := by rfl

/-- Joint blind Poissonian deconvolution objective:
$\mu \langle 1, kx - y \log(kx) \rangle + \lambda \|P_w(x)\|_0 + \|\nabla^\alpha x\|_1 +
\varrho \|\nabla k\|_1 + \delta_{\mathbb{R}_+^N}(x)$. -/
noncomputable def blindObjective {ι ι_k ω_P κ_x κ_k : Type*}
    [Fintype ι] [Fintype ω_P] [Fintype κ_x] [Fintype κ_k]
    (μ lam ϱ : ℝ) (y : ι → ℝ) (convOp : (ι_k → ℝ) → (ι → ℝ) → (ι → ℝ))
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (Dx : (ι → ℝ) → (κ_x → ℝ))
    (Dk : (ι_k → ℝ) → (κ_k → ℝ)) (x : ι → ℝ) (k : ι_k → ℝ) : ℝ :=
  nonBlindObjective μ lam 1 y (convOp k) Pw Dx x + ϱ * l1Norm (Dk k)

/-- Definitional expansion of `blindObjective`. -/
theorem blindObjective_def {ι ι_k ω_P κ_x κ_k : Type*}
    [Fintype ι] [Fintype ω_P] [Fintype κ_x] [Fintype κ_k]
    (μ lam ϱ : ℝ) (y : ι → ℝ) (convOp : (ι_k → ℝ) → (ι → ℝ) → (ι → ℝ))
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (Dx : (ι → ℝ) → (κ_x → ℝ))
    (Dk : (ι_k → ℝ) → (κ_k → ℝ)) (x : ι → ℝ) (k : ι_k → ℝ) :
    blindObjective μ lam ϱ y convOp Pw Dx Dk x k =
      nonBlindObjective μ lam 1 y (convOp k) Pw Dx x + ϱ * l1Norm (Dk k) := by rfl

/-- Explicit five-term decomposition of `blindObjective`. -/
theorem blindObjective_eq {ι ι_k ω_P κ_x κ_k : Type*}
    [Fintype ι] [Fintype ω_P] [Fintype κ_x] [Fintype κ_k]
    (μ lam ϱ : ℝ) (y : ι → ℝ) (convOp : (ι_k → ℝ) → (ι → ℝ) → (ι → ℝ))
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (Dx : (ι → ℝ) → (κ_x → ℝ))
    (Dk : (ι_k → ℝ) → (κ_k → ℝ)) (x : ι → ℝ) (k : ι_k → ℝ) :
    blindObjective μ lam ϱ y convOp Pw Dx Dk x k =
      μ * poissonDataFidelity y (convOp k x) + lam * l0Norm (Pw x) +
        l1Norm (Dx x) + nonnegIndicator x + ϱ * l1Norm (Dk k) := by rfl

/-- Concrete 2D joint blind deconvolution objective specializing `blindObjective` to 2D circular
convolution `conv2D`, 2D B-spline framelet prior `fpmp2D Ω hΩ`, fractional image gradient
`glGradVec α L`, and first-order kernel TV gradient `glGradVec 1 2`. -/
noncomputable def blindObjective2D {m n : ℕ} [NeZero m] [NeZero n]
    {ι_P : Type*} [Fintype ι_P]
    (μ lam ϱ α : ℝ) (L : ℕ)
    (Ω : ι_P → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (y x k : Image2D m n) : ℝ :=
  blindObjective μ lam ϱ y conv2D (fpmp2D Ω hΩ) (glGradVec α L) (glGradVec 1 2) x k

/-- Definitional expansion of `blindObjective2D`. -/
theorem blindObjective2D_def {m n : ℕ} [NeZero m] [NeZero n]
    {ι_P : Type*} [Fintype ι_P]
    (μ lam ϱ α : ℝ) (L : ℕ)
    (Ω : ι_P → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (y x k : Image2D m n) :
    blindObjective2D μ lam ϱ α L Ω hΩ y x k =
      blindObjective μ lam ϱ y conv2D (fpmp2D Ω hΩ) (glGradVec α L) (glGradVec 1 2) x k := by rfl

/-- `blindObjective2D` decomposes into `nonBlindObjective2D` with $l = 1$ plus the anisotropic
total variation $\varrho (\|\nabla_h^1 k\|_1 + \|\nabla_v^1 k\|_1)$ of the blur kernel $k$. -/
theorem blindObjective2D_eq_nonBlindObjective2D_add {m n : ℕ} [NeZero m] [NeZero n]
    {ι_P : Type*} [Fintype ι_P]
    (μ lam ϱ α : ℝ) (L : ℕ)
    (Ω : ι_P → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (y x k : Image2D m n) :
    blindObjective2D μ lam ϱ α L Ω hΩ y x k =
      nonBlindObjective2D μ lam 1 α L Ω hΩ y k x +
        ϱ * (l1Norm (glDerivH 1 2 k) + l1Norm (glDerivV 1 2 k)) := by
  rw [blindObjective2D_def, blindObjective_def, nonBlindObjective2D_def, l1Norm_glGradVec]

/-- Kernel estimation subproblem objective:
$\mu \langle 1, kx - y \log(kx) \rangle + \varrho \|\nabla k\|_1$. -/
noncomputable def blindKernelSubproblemObj {ι ι_k κ_k : Type*}
    [Fintype ι] [Fintype κ_k]
    (μ ϱ : ℝ) (y : ι → ℝ) (X : (ι_k → ℝ) → (ι → ℝ))
    (Dk : (ι_k → ℝ) → (κ_k → ℝ)) (k : ι_k → ℝ) : ℝ :=
  μ * poissonDataFidelity y (X k) + ϱ * l1Norm (Dk k)

/-- Definitional expansion of `blindKernelSubproblemObj`. -/
theorem blindKernelSubproblemObj_def {ι ι_k κ_k : Type*}
    [Fintype ι] [Fintype κ_k]
    (μ ϱ : ℝ) (y : ι → ℝ) (X : (ι_k → ℝ) → (ι → ℝ))
    (Dk : (ι_k → ℝ) → (κ_k → ℝ)) (k : ι_k → ℝ) :
    blindKernelSubproblemObj μ ϱ y X Dk k =
      μ * poissonDataFidelity y (X k) + ϱ * l1Norm (Dk k) := by rfl

/-- The difference between the full blind objective and `blindKernelSubproblemObj` depends only on
the image $x$ and is independent of the kernel $k$. -/
theorem blindObjective_sub_blindKernelSubproblemObj_indep_of_k
    {ι ι_k ω_P κ_x κ_k : Type*}
    [Fintype ι] [Fintype ω_P] [Fintype κ_x] [Fintype κ_k]
    (μ lam ϱ : ℝ) (y : ι → ℝ) (convOp : (ι_k → ℝ) → (ι → ℝ) → (ι → ℝ))
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (Dx : (ι → ℝ) → (κ_x → ℝ))
    (Dk : (ι_k → ℝ) → (κ_k → ℝ)) (x : ι → ℝ) (k : ι_k → ℝ) :
    blindObjective μ lam ϱ y convOp Pw Dx Dk x k -
        blindKernelSubproblemObj μ ϱ y (fun k' ↦ convOp k' x) Dk k =
      lam * l0Norm (Pw x) + l1Norm (Dx x) + nonnegIndicator x := by
  rw [blindObjective_eq, blindKernelSubproblemObj_def]
  ring

/-- For any fixed image $x$, comparing two candidate kernels $k_1, k_2$ under `blindObjective` is
equivalent to comparing them under `blindKernelSubproblemObj`. -/
theorem blindObjective_le_iff_blindKernelSubproblemObj_le
    {ι ι_k ω_P κ_x κ_k : Type*}
    [Fintype ι] [Fintype ω_P] [Fintype κ_x] [Fintype κ_k]
    (μ lam ϱ : ℝ) (y : ι → ℝ) (convOp : (ι_k → ℝ) → (ι → ℝ) → (ι → ℝ))
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (Dx : (ι → ℝ) → (κ_x → ℝ))
    (Dk : (ι_k → ℝ) → (κ_k → ℝ)) (x : ι → ℝ) (k₁ k₂ : ι_k → ℝ) :
    blindObjective μ lam ϱ y convOp Pw Dx Dk x k₁ ≤
        blindObjective μ lam ϱ y convOp Pw Dx Dk x k₂ ↔
      blindKernelSubproblemObj μ ϱ y (fun k' ↦ convOp k' x) Dk k₁ ≤
        blindKernelSubproblemObj μ ϱ y (fun k' ↦ convOp k' x) Dk k₂ := by
  have h1 := blindObjective_sub_blindKernelSubproblemObj_indep_of_k
    μ lam ϱ y convOp Pw Dx Dk x k₁
  have h2 := blindObjective_sub_blindKernelSubproblemObj_indep_of_k
    μ lam ϱ y convOp Pw Dx Dk x k₂
  constructor <;> intro h <;> linarith

/-! ### Multiplicative Kernel Update and Algorithm 2 (Blind Image Restoration) -/

/-- Richardson–Lucy transpose correlation ratio $(X^j)^T [y / (X^j k^j)]$. -/
noncomputable def rlCorrelationRatio {ι κ : Type*}
    (X : (κ → ℝ) → (ι → ℝ)) (XT : (ι → ℝ) → (κ → ℝ))
    (y : ι → ℝ) (k : κ → ℝ) : κ → ℝ :=
  XT (fun p ↦ y p / X k p)

/-- Definitional expansion of `rlCorrelationRatio`. -/
theorem rlCorrelationRatio_def {ι κ : Type*}
    (X : (κ → ℝ) → (ι → ℝ)) (XT : (ι → ℝ) → (κ → ℝ))
    (y : ι → ℝ) (k : κ → ℝ) :
    rlCorrelationRatio X XT y k = XT (fun p ↦ y p / X k p) := by rfl

/-- Pointwise evaluation of `rlCorrelationRatio`. -/
@[simp, grind =] theorem rlCorrelationRatio_apply {ι κ : Type*}
    (X : (κ → ℝ) → (ι → ℝ)) (XT : (ι → ℝ) → (κ → ℝ))
    (y : ι → ℝ) (k : κ → ℝ) (i : κ) :
    rlCorrelationRatio X XT y k i = XT (fun p ↦ y p / X k p) i := by rfl

/-- Non-negativity of `rlCorrelationRatio` when $y \ge 0$, $X k \ge 0$, and $X^T$ preserves
non-negativity. -/
theorem rlCorrelationRatio_nonneg {ι κ : Type*}
    (X : (κ → ℝ) → (ι → ℝ)) (XT : (ι → ℝ) → (κ → ℝ))
    (y : ι → ℝ) (k : κ → ℝ)
    (hy : ∀ p, 0 ≤ y p) (hXk : ∀ p, 0 ≤ X k p)
    (hXT : ∀ u : ι → ℝ, (∀ p, 0 ≤ u p) → ∀ i, 0 ≤ XT u i) (i : κ) :
    0 ≤ rlCorrelationRatio X XT y k i :=
  hXT (fun p ↦ y p / X k p) (fun p ↦ div_nonneg (hy p) (hXk p)) i

/-- In 2D spatial convolution, the adjoint correlation operator `conv2D (reflect2D x)` of a
non-negative image $x \ge 0$ preserves pointwise non-negativity. -/
theorem conv2D_reflect2D_nonneg {m n : ℕ} [NeZero m] [NeZero n]
    {x u : Image2D m n} (hx : ∀ p, 0 ≤ x p) (hu : ∀ p, 0 ≤ u p)
    (q : ZMod m × ZMod n) : 0 ≤ conv2D (reflect2D x) u q := by
  rw [conv2D_apply]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  rw [reflect2D_apply]
  exact mul_nonneg (hx _) (hu _)

/-- Raw unnormalized multiplicative Richardson–Lucy–TV kernel update:
$k_{t, i}^{j+1} = \frac{k_i^j}{1 - \frac{\varrho}{\mu} \mathrm{div}_i(k^j)}
\cdot \left((X^j)^T \left[\frac{y}{X^j k^j}\right]\right)_i$. -/
noncomputable def blindKernelRawUpdate {ι κ : Type*}
    (μ ϱ : ℝ) (X : (κ → ℝ) → (ι → ℝ)) (XT : (ι → ℝ) → (κ → ℝ))
    (divOp : (κ → ℝ) → (κ → ℝ)) (y : ι → ℝ) (k : κ → ℝ) : κ → ℝ :=
  fun i ↦ (k i / (1 - (ϱ / μ) * divOp k i)) * rlCorrelationRatio X XT y k i

/-- Definitional expansion of `blindKernelRawUpdate`. -/
theorem blindKernelRawUpdate_def {ι κ : Type*}
    (μ ϱ : ℝ) (X : (κ → ℝ) → (ι → ℝ)) (XT : (ι → ℝ) → (κ → ℝ))
    (divOp : (κ → ℝ) → (κ → ℝ)) (y : ι → ℝ) (k : κ → ℝ) :
    blindKernelRawUpdate μ ϱ X XT divOp y k =
      fun i ↦ (k i / (1 - (ϱ / μ) * divOp k i)) * rlCorrelationRatio X XT y k i := by rfl

/-- Pointwise evaluation of `blindKernelRawUpdate`. -/
@[simp, grind =] theorem blindKernelRawUpdate_apply {ι κ : Type*}
    (μ ϱ : ℝ) (X : (κ → ℝ) → (ι → ℝ)) (XT : (ι → ℝ) → (κ → ℝ))
    (divOp : (κ → ℝ) → (κ → ℝ)) (y : ι → ℝ) (k : κ → ℝ) (i : κ) :
    blindKernelRawUpdate μ ϱ X XT divOp y k i =
      (k i / (1 - (ϱ / μ) * divOp k i)) * rlCorrelationRatio X XT y k i := by rfl

/-- Non-negativity of `blindKernelRawUpdate` when $k \ge 0$, the TV denominator
$1 - \frac{\varrho}{\mu} \mathrm{div}_i(k) > 0$, $y \ge 0$, $X k \ge 0$, and $X^T$ preserves
non-negativity. -/
theorem blindKernelRawUpdate_nonneg {ι κ : Type*}
    (μ ϱ : ℝ) (X : (κ → ℝ) → (ι → ℝ)) (XT : (ι → ℝ) → (κ → ℝ))
    (divOp : (κ → ℝ) → (κ → ℝ)) (y : ι → ℝ) (k : κ → ℝ)
    (hk : ∀ i, 0 ≤ k i)
    (hdenom : ∀ i, 0 < 1 - (ϱ / μ) * divOp k i)
    (hy : ∀ p, 0 ≤ y p) (hXk : ∀ p, 0 ≤ X k p)
    (hXT : ∀ u : ι → ℝ, (∀ p, 0 ≤ u p) → ∀ i, 0 ≤ XT u i) (i : κ) :
    0 ≤ blindKernelRawUpdate μ ϱ X XT divOp y k i := by
  rw [blindKernelRawUpdate_apply]
  exact mul_nonneg (div_nonneg (hk i) (hdenom i).le)
    (rlCorrelationRatio_nonneg X XT y k hy hXk hXT i)

/-- Strict positivity of `blindKernelRawUpdate` at coordinate `i` when $k_i > 0$,
$1 - \frac{\varrho}{\mu} \mathrm{div}_i(k) > 0$, and the correlation ratio at `i` is strictly
positive. -/
theorem blindKernelRawUpdate_pos_of_pos {ι κ : Type*}
    (μ ϱ : ℝ) (X : (κ → ℝ) → (ι → ℝ)) (XT : (ι → ℝ) → (κ → ℝ))
    (divOp : (κ → ℝ) → (κ → ℝ)) (y : ι → ℝ) (k : κ → ℝ) {i : κ}
    (hki : 0 < k i) (hdenom : 0 < 1 - (ϱ / μ) * divOp k i)
    (hrl : 0 < rlCorrelationRatio X XT y k i) :
    0 < blindKernelRawUpdate μ ϱ X XT divOp y k i := by
  rw [blindKernelRawUpdate_apply]
  exact mul_pos (div_pos hki hdenom) hrl

/-- Simplex normalization step $k_i^{j+1} = k_{t, i}^{j+1} / \sum_m k_{t, m}^{j+1}$. -/
noncomputable def blindKernelNormalize {κ : Type*} [Fintype κ] (kt : κ → ℝ) : κ → ℝ :=
  fun i ↦ kt i / ∑ j : κ, kt j

/-- Definitional expansion of `blindKernelNormalize`. -/
theorem blindKernelNormalize_def {κ : Type*} [Fintype κ] (kt : κ → ℝ) :
    blindKernelNormalize kt = fun i ↦ kt i / ∑ j : κ, kt j := by rfl

/-- Pointwise evaluation of `blindKernelNormalize`. -/
@[simp, grind =] theorem blindKernelNormalize_apply {κ : Type*} [Fintype κ]
    (kt : κ → ℝ) (i : κ) :
    blindKernelNormalize kt i = kt i / ∑ j : κ, kt j := by rfl

/-- Simplex preservation of `blindKernelNormalize`: for any non-negative kernel $k_t \ge 0$ with
positive sum $\sum_j k_{t, j} > 0$, the normalized kernel belongs to `PSFSimplex κ`. -/
theorem blindKernelNormalize_mem_PSFSimplex {κ : Type*} [Fintype κ] {kt : κ → ℝ}
    (hnonneg : ∀ i, 0 ≤ kt i) (hsum : 0 < ∑ j : κ, kt j) :
    blindKernelNormalize kt ∈ PSFSimplex κ := by
  rw [mem_PSFSimplex_iff]
  refine ⟨fun i ↦ div_nonneg (hnonneg i) hsum.le, ?_⟩
  simp only [blindKernelNormalize_apply, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- Simplex preservation of `blindKernelNormalize` whenever $k_t \ge 0$ has at least one strictly
positive coordinate. -/
theorem blindKernelNormalize_mem_PSFSimplex_of_exists_pos {κ : Type*} [Fintype κ] {kt : κ → ℝ}
    (hnonneg : ∀ i, 0 ≤ kt i) (hpos : ∃ i, 0 < kt i) :
    blindKernelNormalize kt ∈ PSFSimplex κ := by
  rcases hpos with ⟨i₀, hi₀⟩
  refine blindKernelNormalize_mem_PSFSimplex hnonneg ?_
  exact lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i₀))

/-- Idempotence of `blindKernelNormalize` on `PSFSimplex`: any already-normalized kernel in
$\omega$ is fixed by `blindKernelNormalize`. -/
@[simp] theorem blindKernelNormalize_eq_self_of_mem_PSFSimplex {κ : Type*} [Fintype κ]
    {k : κ → ℝ} (hk : k ∈ PSFSimplex κ) :
    blindKernelNormalize k = k := by
  ext i
  rw [blindKernelNormalize_apply, hk.2, div_one]

/-- Scale invariance of `blindKernelNormalize` under any nonzero scalar $c \ne 0$. -/
theorem blindKernelNormalize_smul {κ : Type*} [Fintype κ] {c : ℝ} (hc : c ≠ 0) (kt : κ → ℝ) :
    blindKernelNormalize (c • kt) = blindKernelNormalize kt := by
  ext i
  simp only [blindKernelNormalize_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_div_mul_left (kt i) (∑ j : κ, kt j) hc

/-- Combined one-step multiplicative kernel update followed by simplex normalization. -/
noncomputable def blindKernelUpdate {ι κ : Type*} [Fintype κ]
    (μ ϱ : ℝ) (X : (κ → ℝ) → (ι → ℝ)) (XT : (ι → ℝ) → (κ → ℝ))
    (divOp : (κ → ℝ) → (κ → ℝ)) (y : ι → ℝ) (k : κ → ℝ) : κ → ℝ :=
  blindKernelNormalize (blindKernelRawUpdate μ ϱ X XT divOp y k)

/-- Definitional expansion of `blindKernelUpdate`. -/
theorem blindKernelUpdate_def {ι κ : Type*} [Fintype κ]
    (μ ϱ : ℝ) (X : (κ → ℝ) → (ι → ℝ)) (XT : (ι → ℝ) → (κ → ℝ))
    (divOp : (κ → ℝ) → (κ → ℝ)) (y : ι → ℝ) (k : κ → ℝ) :
    blindKernelUpdate μ ϱ X XT divOp y k =
      blindKernelNormalize (blindKernelRawUpdate μ ϱ X XT divOp y k) := by rfl

/-- `blindKernelUpdate` produces a kernel in `PSFSimplex κ` whenever the raw update is
non-negative and has positive sum. -/
theorem blindKernelUpdate_mem_PSFSimplex {ι κ : Type*} [Fintype κ]
    (μ ϱ : ℝ) (X : (κ → ℝ) → (ι → ℝ)) (XT : (ι → ℝ) → (κ → ℝ))
    (divOp : (κ → ℝ) → (κ → ℝ)) (y : ι → ℝ) (k : κ → ℝ)
    (hnonneg : ∀ i, 0 ≤ blindKernelRawUpdate μ ϱ X XT divOp y k i)
    (hsum : 0 < ∑ j : κ, blindKernelRawUpdate μ ϱ X XT divOp y k j) :
    blindKernelUpdate μ ϱ X XT divOp y k ∈ PSFSimplex κ :=
  blindKernelNormalize_mem_PSFSimplex hnonneg hsum

/-- Combined iteration state of Algorithm 2 (blind Poissonian image restoration), pairing the
Algorithm 1 ADMM state $(x^j, v^j, m^j, n^j, z^j, p_1^j, p_2^j, p_3^j)$ with the current PSF
kernel estimate $k^j$. -/
structure BlindDeconvState (ι ω_P κ_x κ_k : Type*) where
  /-- Non-blind ADMM state for image estimation. -/
  admm : NonBlindADMMState ι ω_P κ_x
  /-- Current point spread function estimate $k^j$. -/
  k : κ_k → ℝ

/-- Initialization of Algorithm 2: `admm` initialized via `initNonBlindADMMState y Pw` and
initial kernel $k^0 = \mathrm{avgKernel}\, \kappa_k$. -/
noncomputable def initBlindDeconvState {ι ω_P κ_x κ_k : Type*} [Fintype κ_k]
    (y : ι → ℝ) (Pw : (ι → ℝ) → (ω_P → ℝ)) : BlindDeconvState ι ω_P κ_x κ_k :=
  { admm := initNonBlindADMMState y Pw
    k := avgKernel κ_k }

/-- The initial kernel of `initBlindDeconvState` is `avgKernel κ_k`. -/
@[simp, grind =] theorem initBlindDeconvState_k {ι ω_P κ_x κ_k : Type*} [Fintype κ_k]
    (y : ι → ℝ) (Pw : (ι → ℝ) → (ω_P → ℝ)) :
    (initBlindDeconvState y Pw : BlindDeconvState ι ω_P κ_x κ_k).k = avgKernel κ_k := by rfl

/-- The initial kernel of Algorithm 2 belongs to `PSFSimplex κ_k` on any nonempty kernel domain. -/
theorem initBlindDeconvState_k_mem_PSFSimplex {ι ω_P κ_x κ_k : Type*}
    [Fintype κ_k] [Nonempty κ_k] (y : ι → ℝ) (Pw : (ι → ℝ) → (ω_P → ℝ)) :
    (initBlindDeconvState y Pw : BlindDeconvState ι ω_P κ_x κ_k).k ∈ PSFSimplex κ_k :=
  avgKernel_mem_PSFSimplex

/-- One outer alternating step of Algorithm 2: updates the image ADMM state via Algorithm 1
(`nonBlindADMMStep`) using the current kernel $k^j$, then updates the kernel $k^{j+1}$ via
`blindKernelUpdate` using the updated image $x^{j+1}$. -/
noncomputable def blindDeconvStep {ι ω_W ω_P κ_x κ_k : Type*} [Fintype κ_k]
    (params : NonBlindADMMParams) (ϱ : ℝ) (y : ι → ℝ)
    (convOp convAdjointK : (κ_k → ℝ) → (ι → ℝ) → (ι → ℝ))
    (convAdjointX : (ι → ℝ) → (ι → ℝ) → (κ_k → ℝ))
    (W : (ι → ℝ) → (ω_W → ℝ)) (WT : (ω_W → ℝ) → (ι → ℝ)) (M : ω_W → ℝ)
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (PwT : (ω_P → ℝ) → (ω_W → ℝ))
    (D : (ι → ℝ) → (κ_x → ℝ)) (DT : (κ_x → ℝ) → (ι → ℝ))
    (F Finv : (ι → ℝ) → (ι → ℝ)) (fkSqOf : (κ_k → ℝ) → (ι → ℝ)) (fdSq : ι → ℝ)
    (divOp : (κ_k → ℝ) → (κ_k → ℝ))
    (st : BlindDeconvState ι ω_P κ_x κ_k) : BlindDeconvState ι ω_P κ_x κ_k :=
  let admmNext := nonBlindADMMStep params y (convOp st.k) (convAdjointK st.k)
    W WT M Pw PwT D DT F Finv (fkSqOf st.k) fdSq st.admm
  let kNext := blindKernelUpdate params.μ ϱ
    (fun k' ↦ convOp k' admmNext.x) (convAdjointX admmNext.x) divOp y st.k
  { admm := admmNext, k := kNext }

/-- Every iteration of Algorithm 2 maintains $k^{j+1} \in \mathrm{PSFSimplex}\, \kappa_k$ whenever
the raw kernel update is non-negative and has positive sum. -/
theorem blindDeconvStep_k_mem_PSFSimplex {ι ω_W ω_P κ_x κ_k : Type*} [Fintype κ_k]
    (params : NonBlindADMMParams) (ϱ : ℝ) (y : ι → ℝ)
    (convOp convAdjointK : (κ_k → ℝ) → (ι → ℝ) → (ι → ℝ))
    (convAdjointX : (ι → ℝ) → (ι → ℝ) → (κ_k → ℝ))
    (W : (ι → ℝ) → (ω_W → ℝ)) (WT : (ω_W → ℝ) → (ι → ℝ)) (M : ω_W → ℝ)
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (PwT : (ω_P → ℝ) → (ω_W → ℝ))
    (D : (ι → ℝ) → (κ_x → ℝ)) (DT : (κ_x → ℝ) → (ι → ℝ))
    (F Finv : (ι → ℝ) → (ι → ℝ)) (fkSqOf : (κ_k → ℝ) → (ι → ℝ)) (fdSq : ι → ℝ)
    (divOp : (κ_k → ℝ) → (κ_k → ℝ))
    (st : BlindDeconvState ι ω_P κ_x κ_k)
    (hnonneg : ∀ i, 0 ≤ blindKernelRawUpdate params.μ ϱ
      (fun k' ↦ convOp k' (nonBlindADMMStep params y (convOp st.k) (convAdjointK st.k)
        W WT M Pw PwT D DT F Finv (fkSqOf st.k) fdSq st.admm).x)
      (convAdjointX (nonBlindADMMStep params y (convOp st.k) (convAdjointK st.k)
        W WT M Pw PwT D DT F Finv (fkSqOf st.k) fdSq st.admm).x)
      divOp y st.k i)
    (hsum : 0 < ∑ j : κ_k, blindKernelRawUpdate params.μ ϱ
      (fun k' ↦ convOp k' (nonBlindADMMStep params y (convOp st.k) (convAdjointK st.k)
        W WT M Pw PwT D DT F Finv (fkSqOf st.k) fdSq st.admm).x)
      (convAdjointX (nonBlindADMMStep params y (convOp st.k) (convAdjointK st.k)
        W WT M Pw PwT D DT F Finv (fkSqOf st.k) fdSq st.admm).x)
      divOp y st.k j) :
    (blindDeconvStep params ϱ y convOp convAdjointK convAdjointX
      W WT M Pw PwT D DT F Finv fkSqOf fdSq divOp st).k ∈ PSFSimplex κ_k :=
  blindKernelUpdate_mem_PSFSimplex _ _ _ _ _ _ _ hnonneg hsum

/-- Every iteration of Algorithm 2 maintains $v^{j+1} > 0$ and $m^{j+1} \ge 0$ when $\mu > 0$,
$\gamma > 0$, and $y > 0$. -/
theorem blindDeconvStep_v_pos_and_m_nonneg {ι ω_W ω_P κ_x κ_k : Type*} [Fintype κ_k]
    (params : NonBlindADMMParams) (ϱ : ℝ) (y : ι → ℝ)
    (convOp convAdjointK : (κ_k → ℝ) → (ι → ℝ) → (ι → ℝ))
    (convAdjointX : (ι → ℝ) → (ι → ℝ) → (κ_k → ℝ))
    (W : (ι → ℝ) → (ω_W → ℝ)) (WT : (ω_W → ℝ) → (ι → ℝ)) (M : ω_W → ℝ)
    (Pw : (ι → ℝ) → (ω_P → ℝ)) (PwT : (ω_P → ℝ) → (ω_W → ℝ))
    (D : (ι → ℝ) → (κ_x → ℝ)) (DT : (κ_x → ℝ) → (ι → ℝ))
    (F Finv : (ι → ℝ) → (ι → ℝ)) (fkSqOf : (κ_k → ℝ) → (ι → ℝ)) (fdSq : ι → ℝ)
    (divOp : (κ_k → ℝ) → (κ_k → ℝ))
    (st : BlindDeconvState ι ω_P κ_x κ_k)
    (hμ : 0 < params.μ) (hγ : 0 < params.γ) (hy : ∀ i, 0 < y i) :
    (∀ i, 0 < (blindDeconvStep params ϱ y convOp convAdjointK convAdjointX
      W WT M Pw PwT D DT F Finv fkSqOf fdSq divOp st).admm.v i) ∧
    IsNonnegVec (blindDeconvStep params ϱ y convOp convAdjointK convAdjointX
      W WT M Pw PwT D DT F Finv fkSqOf fdSq divOp st).admm.m :=
  ⟨fun i ↦ nonBlindADMMStep_v_pos params y (convOp st.k) (convAdjointK st.k)
      W WT M Pw PwT D DT F Finv (fkSqOf st.k) fdSq st.admm hμ hγ hy i,
   nonBlindADMMStep_m_nonneg params y (convOp st.k) (convAdjointK st.k)
      W WT M Pw PwT D DT F Finv (fkSqOf st.k) fdSq st.admm⟩

/-! ### Section 4: Experimental Evaluation Metrics — Frobenius Error, MSE, PSNR, and SSIM -/

/-- Frobenius (Euclidean $\ell_2$) norm $\|x\|_F = \sqrt{\sum_i x_i^2}$ of an image array. -/
noncomputable def frobNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  Real.sqrt (l2NormSq x)

/-- Definitional expansion of `frobNorm`. -/
theorem frobNorm_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    frobNorm x = Real.sqrt (l2NormSq x) := by rfl

/-- Non-negativity of `frobNorm`. -/
theorem frobNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ frobNorm x :=
  Real.sqrt_nonneg (l2NormSq x)

/-- Squaring `frobNorm x` recovers `l2NormSq x`. -/
@[simp, grind =] theorem frobNorm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (frobNorm x) ^ 2 = l2NormSq x :=
  Real.sq_sqrt (l2NormSq_nonneg x)

/-- The Frobenius norm of the zero vector is $0$. -/
@[simp, grind =] theorem frobNorm_zero {ι : Type*} [Fintype ι] :
    frobNorm (0 : ι → ℝ) = 0 := by
  rw [frobNorm_def, l2NormSq_zero, Real.sqrt_zero]

/-- The Frobenius norm vanishes if and only if the image vector is identically zero. -/
theorem frobNorm_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    frobNorm x = 0 ↔ x = 0 := by
  rw [frobNorm_def, Real.sqrt_eq_zero (l2NormSq_nonneg x), l2NormSq_eq_zero_iff]

/-- The Frobenius norm is strictly positive if and only if the image vector is nonzero. -/
theorem frobNorm_pos_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 < frobNorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (frobNorm_nonneg x), ne_comm, Ne, frobNorm_eq_zero_iff]

/-- Symmetry of the Frobenius distance: $\|u - U\|_F = \|U - u\|_F$. -/
theorem frobNorm_sub_comm {ι : Type*} [Fintype ι] (u U : ι → ℝ) :
    frobNorm (u - U) = frobNorm (U - u) := by
  rw [frobNorm_def, frobNorm_def]
  congr 1
  change (∑ i : ι, (u i - U i) ^ 2) = ∑ i : ι, (U i - u i) ^ 2
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Relative Frobenius error $\mathrm{Error} = \|x^{j+1} - x^j\|_F / \|x^j\|_F$ used in the
stopping criterion $\mathrm{Error} \le \mathrm{tol}$ of Section 4. -/
noncomputable def relFrobError {ι : Type*} [Fintype ι] (xNext xCurr : ι → ℝ) : ℝ :=
  frobNorm (xNext - xCurr) / frobNorm xCurr

/-- Definitional expansion of `relFrobError`. -/
theorem relFrobError_def {ι : Type*} [Fintype ι] (xNext xCurr : ι → ℝ) :
    relFrobError xNext xCurr = frobNorm (xNext - xCurr) / frobNorm xCurr := by rfl

/-- Non-negativity of `relFrobError`. -/
theorem relFrobError_nonneg {ι : Type*} [Fintype ι] (xNext xCurr : ι → ℝ) :
    0 ≤ relFrobError xNext xCurr :=
  div_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)

/-- The relative Frobenius error between identical iterates vanishes. -/
@[simp, grind =] theorem relFrobError_self {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    relFrobError x x = 0 := by
  rw [relFrobError_def, sub_self, frobNorm_zero, zero_div]

/-- For a nonzero current iterate $x^j \ne 0$, the relative Frobenius error vanishes if and only
if $x^{j+1} = x^j$. -/
theorem relFrobError_eq_zero_iff {ι : Type*} [Fintype ι] {xNext xCurr : ι → ℝ}
    (hx : xCurr ≠ 0) : relFrobError xNext xCurr = 0 ↔ xNext = xCurr := by
  have hnorm : frobNorm xCurr ≠ 0 := (frobNorm_eq_zero_iff xCurr).not.mpr hx
  rw [relFrobError_def, div_eq_zero_iff, or_iff_left hnorm,
    frobNorm_eq_zero_iff, sub_eq_zero]

/-- Mean Squared Error $\mathrm{MSE}(u, U) = \frac{1}{|\iota|} \sum_{i \in \iota} (u_i - U_i)^2$
between an original image $u$ and a restored image $U$. -/
noncomputable def mse {ι : Type*} [Fintype ι] (u U : ι → ℝ) : ℝ :=
  l2NormSq (u - U) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `mse`. -/
theorem mse_def {ι : Type*} [Fintype ι] (u U : ι → ℝ) :
    mse u U = l2NormSq (u - U) / (Fintype.card ι : ℝ) := by rfl

/-- Non-negativity of `mse`. -/
theorem mse_nonneg {ι : Type*} [Fintype ι] (u U : ι → ℝ) : 0 ≤ mse u U :=
  div_nonneg (l2NormSq_nonneg _) (Nat.cast_nonneg _)

/-- Symmetry of `mse`: $\mathrm{MSE}(u, U) = \mathrm{MSE}(U, u)$. -/
theorem mse_comm {ι : Type*} [Fintype ι] (u U : ι → ℝ) : mse u U = mse U u := by
  rw [mse_def, mse_def, ← frobNorm_sq, ← frobNorm_sq, frobNorm_sub_comm]

/-- The MSE between an image and itself is zero. -/
@[simp, grind =] theorem mse_self {ι : Type*} [Fintype ι] (u : ι → ℝ) : mse u u = 0 := by
  rw [mse_def, sub_self, l2NormSq_zero, zero_div]

/-- On a nonempty image domain, $\mathrm{MSE}(u, U) = 0$ holds if and only if $u = U$. -/
theorem mse_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (u U : ι → ℝ) :
    mse u U = 0 ↔ u = U := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mse_def, div_eq_zero_iff, or_iff_left hcard, l2NormSq_eq_zero_iff, sub_eq_zero]

/-- On a nonempty image domain, $\mathrm{MSE}(u, U) > 0$ holds if and only if $u \ne U$. -/
theorem mse_pos_iff {ι : Type*} [Fintype ι] [Nonempty ι] (u U : ι → ℝ) :
    0 < mse u U ↔ u ≠ U := by
  rw [lt_iff_le_and_ne, and_iff_right (mse_nonneg u U), ne_comm, Ne, mse_eq_zero_iff]

/-- Peak Signal-to-Noise Ratio $\mathrm{PSNR} = 10 \log_{10} \frac{p^2}{\mathrm{MSE}(u, U)}$ for
peak intensity $p$, original image $u$, and restored image $U$. -/
noncomputable def psnr {ι : Type*} [Fintype ι] (p : ℝ) (u U : ι → ℝ) : ℝ :=
  10 * Real.logb 10 (p ^ 2 / mse u U)

/-- Definitional expansion of `psnr`. -/
theorem psnr_def {ι : Type*} [Fintype ι] (p : ℝ) (u U : ι → ℝ) :
    psnr p u U = 10 * Real.logb 10 (p ^ 2 / mse u U) := by rfl

/-- Symmetry of `psnr`: $\mathrm{PSNR}(p, u, U) = \mathrm{PSNR}(p, U, u)$. -/
theorem psnr_comm {ι : Type*} [Fintype ι] (p : ℝ) (u U : ι → ℝ) :
    psnr p u U = psnr p U u := by
  rw [psnr_def, psnr_def, mse_comm]

/-- Strict anti-monotonicity of PSNR with respect to MSE: for peak $p > 0$ and
$0 < \mathrm{MSE}(u_1, U_1) < \mathrm{MSE}(u_2, U_2)$,
$\mathrm{PSNR}(p, u_2, U_2) < \mathrm{PSNR}(p, u_1, U_1)$. -/
theorem psnr_lt_psnr_of_mse_lt {ι : Type*} [Fintype ι] {p : ℝ} {u₁ U₁ u₂ U₂ : ι → ℝ}
    (hp : 0 < p) (hmse₁ : 0 < mse u₁ U₁) (h : mse u₁ U₁ < mse u₂ U₂) :
    psnr p u₂ U₂ < psnr p u₁ U₁ := by
  rw [psnr_def, psnr_def, Real.logb, Real.logb]
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp
  have hmse₂ : 0 < mse u₂ U₂ := hmse₁.trans h
  have hdiv : p ^ 2 / mse u₂ U₂ < p ^ 2 / mse u₁ U₁ :=
    div_lt_div_of_pos_left hp2 hmse₁ h
  have hlog10 : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
  have hlog : Real.log (p ^ 2 / mse u₂ U₂) < Real.log (p ^ 2 / mse u₁ U₁) :=
    Real.log_lt_log (div_pos hp2 hmse₂) hdiv
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlog hlog10) (by norm_num)

/-! #### Structural Similarity Index (SSIM) and Luminance Numerator Analysis -/

/-- Sample mean $\mu_u = \frac{1}{|\iota|} \sum_{i \in \iota} u_i$ of an image $u$. -/
noncomputable def imgMean {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  (∑ i : ι, u i) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `imgMean`. -/
theorem imgMean_def {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    imgMean u = (∑ i : ι, u i) / (Fintype.card ι : ℝ) := by rfl

/-- The mean of a constant image on a nonempty domain equals that constant. -/
@[simp] theorem imgMean_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    imgMean (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [imgMean_def, hcard]

/-- If every pixel of an image on a nonempty domain is strictly positive, its sample mean is
strictly positive. -/
theorem imgMean_pos {ι : Type*} [Fintype ι] [Nonempty ι] {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    0 < imgMean u := by
  rw [imgMean_def]
  refine div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos)
  exact Finset.sum_pos (fun i _ ↦ hu i) Finset.univ_nonempty

/-- Sample covariance $\sigma_{u U} = \frac{1}{|\iota|} \sum_{i \in \iota}
(u_i - \mu_u)(U_i - \mu_U)$ between two images $u$ and $U$. -/
noncomputable def imgCov {ι : Type*} [Fintype ι] (u U : ι → ℝ) : ℝ :=
  (∑ i : ι, (u i - imgMean u) * (U i - imgMean U)) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `imgCov`. -/
theorem imgCov_def {ι : Type*} [Fintype ι] (u U : ι → ℝ) :
    imgCov u U = (∑ i : ι, (u i - imgMean u) * (U i - imgMean U)) / (Fintype.card ι : ℝ) := by
  rfl

/-- Symmetry of `imgCov`: $\sigma_{u U} = \sigma_{U u}$. -/
theorem imgCov_comm {ι : Type*} [Fintype ι] (u U : ι → ℝ) : imgCov u U = imgCov U u := by
  simp only [imgCov_def, mul_comm]

/-- Sample variance $\sigma_u = \mathrm{imgCov}(u, u) =
\frac{1}{|\iota|} \sum_{i \in \iota} (u_i - \mu_u)^2$ of an image $u$. -/
noncomputable def imgVar {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  imgCov u u

/-- Definitional expansion of `imgVar`. -/
theorem imgVar_def {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    imgVar u = imgCov u u := by rfl

/-- `imgVar` expressed as the average of squared deviations from the mean. -/
theorem imgVar_eq_sum_sq_div {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    imgVar u = (∑ i : ι, (u i - imgMean u) ^ 2) / (Fintype.card ι : ℝ) := by
  rw [imgVar_def, imgCov_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (sq (u i - imgMean u)).symm

/-- Non-negativity of `imgVar`. -/
theorem imgVar_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ imgVar u := by
  rw [imgVar_eq_sum_sq_div]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Exact sum-of-squares identity for $\mathrm{imgVar}(u) + \mathrm{imgVar}(U) -
2\,\mathrm{imgCov}(u, U)$. -/
theorem imgVar_add_imgVar_sub_two_mul_imgCov {ι : Type*} [Fintype ι] (u U : ι → ℝ) :
    imgVar u + imgVar U - 2 * imgCov u U =
      (∑ i : ι, ((u i - imgMean u) - (U i - imgMean U)) ^ 2) / (Fintype.card ι : ℝ) := by
  rw [imgVar_eq_sum_sq_div, imgVar_eq_sum_sq_div, imgCov_def]
  rw [← add_div, ← mul_div_assoc, Finset.mul_sum, ← sub_div,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact sum-of-squares identity for $\mathrm{imgVar}(u) + \mathrm{imgVar}(U) +
2\,\mathrm{imgCov}(u, U)$. -/
theorem imgVar_add_imgVar_add_two_mul_imgCov {ι : Type*} [Fintype ι] (u U : ι → ℝ) :
    imgVar u + imgVar U + 2 * imgCov u U =
      (∑ i : ι, ((u i - imgMean u) + (U i - imgMean U)) ^ 2) / (Fintype.card ι : ℝ) := by
  rw [imgVar_eq_sum_sq_div, imgVar_eq_sum_sq_div, imgCov_def]
  rw [← add_div, ← mul_div_assoc, Finset.mul_sum, ← add_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Variance-covariance upper bound: $2 \sigma_{u U} \le \sigma_u + \sigma_U$. -/
theorem two_mul_imgCov_le_add_imgVar {ι : Type*} [Fintype ι] (u U : ι → ℝ) :
    2 * imgCov u U ≤ imgVar u + imgVar U := by
  have hnonneg :
      0 ≤ (∑ i : ι, ((u i - imgMean u) - (U i - imgMean U)) ^ 2) / (Fintype.card ι : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  linarith [imgVar_add_imgVar_sub_two_mul_imgCov u U]

/-- Variance-covariance lower bound: $-(\sigma_u + \sigma_U) \le 2 \sigma_{u U}$. -/
theorem neg_add_imgVar_le_two_mul_imgCov {ι : Type*} [Fintype ι] (u U : ι → ℝ) :
    -(imgVar u + imgVar U) ≤ 2 * imgCov u U := by
  have hnonneg :
      0 ≤ (∑ i : ι, ((u i - imgMean u) + (U i - imgMean U)) ^ 2) / (Fintype.card ι : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  linarith [imgVar_add_imgVar_add_two_mul_imgCov u U]

/-- Characterization of equality in $2 \sigma_{u U} \le \sigma_u + \sigma_U$ on a nonempty domain:
equality holds if and only if $u - \mu_u = U - \mu_U$ pointwise. -/
theorem two_mul_imgCov_eq_add_imgVar_iff {ι : Type*} [Fintype ι] [Nonempty ι] (u U : ι → ℝ) :
    2 * imgCov u U = imgVar u + imgVar U ↔ ∀ i : ι, u i - imgMean u = U i - imgMean U := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsub : 2 * imgCov u U = imgVar u + imgVar U ↔
      imgVar u + imgVar U - 2 * imgCov u U = 0 := by
    constructor <;> intro h <;> linarith
  rw [hsub, imgVar_add_imgVar_sub_two_mul_imgCov, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Verbatim Structural Similarity Index formula from Section 4 of the source text:
$\mathrm{SSIM}_{\mathrm{paper}}(o, r) =
\frac{(\mu_o \mu_r + C_1)(2 \sigma_{or} + C_2)}
{(\mu_o^2 + \mu_r^2 + C_1)(\sigma_o + \sigma_r + C_2)}$. -/
noncomputable def ssimPaper {ι : Type*} [Fintype ι] (C₁ C₂ : ℝ) (o r : ι → ℝ) : ℝ :=
  ((imgMean o * imgMean r + C₁) * (2 * imgCov o r + C₂)) /
    (((imgMean o) ^ 2 + (imgMean r) ^ 2 + C₁) * (imgVar o + imgVar r + C₂))

/-- Definitional expansion of `ssimPaper`. -/
theorem ssimPaper_def {ι : Type*} [Fintype ι] (C₁ C₂ : ℝ) (o r : ι → ℝ) :
    ssimPaper C₁ C₂ o r =
      ((imgMean o * imgMean r + C₁) * (2 * imgCov o r + C₂)) /
        (((imgMean o) ^ 2 + (imgMean r) ^ 2 + C₁) * (imgVar o + imgVar r + C₂)) := by rfl

/-- Standard Wang–Bovik–Sheikh–Simoncelli Structural Similarity Index formula with the factor of
$2$ in the luminance numerator $2 \mu_o \mu_r + C_1$:
$\mathrm{SSIM}(o, r) =
\frac{(2 \mu_o \mu_r + C_1)(2 \sigma_{or} + C_2)}
{(\mu_o^2 + \mu_r^2 + C_1)(\sigma_o + \sigma_r + C_2)}$. -/
noncomputable def ssimStandard {ι : Type*} [Fintype ι] (C₁ C₂ : ℝ) (o r : ι → ℝ) : ℝ :=
  ((2 * imgMean o * imgMean r + C₁) * (2 * imgCov o r + C₂)) /
    (((imgMean o) ^ 2 + (imgMean r) ^ 2 + C₁) * (imgVar o + imgVar r + C₂))

/-- Definitional expansion of `ssimStandard`. -/
theorem ssimStandard_def {ι : Type*} [Fintype ι] (C₁ C₂ : ℝ) (o r : ι → ℝ) :
    ssimStandard C₁ C₂ o r =
      ((2 * imgMean o * imgMean r + C₁) * (2 * imgCov o r + C₂)) /
        (((imgMean o) ^ 2 + (imgMean r) ^ 2 + C₁) * (imgVar o + imgVar r + C₂)) := by rfl

/-- Symmetry of `ssimPaper`: $\mathrm{ssimPaper}(C_1, C_2, o, r) =
\mathrm{ssimPaper}(C_1, C_2, r, o)$. -/
theorem ssimPaper_comm {ι : Type*} [Fintype ι] (C₁ C₂ : ℝ) (o r : ι → ℝ) :
    ssimPaper C₁ C₂ o r = ssimPaper C₁ C₂ r o := by
  rw [ssimPaper_def, ssimPaper_def, imgCov_comm o r]
  ring

/-- Symmetry of `ssimStandard`: $\mathrm{ssimStandard}(C_1, C_2, o, r) =
\mathrm{ssimStandard}(C_1, C_2, r, o)$. -/
theorem ssimStandard_comm {ι : Type*} [Fintype ι] (C₁ C₂ : ℝ) (o r : ι → ℝ) :
    ssimStandard C₁ C₂ o r = ssimStandard C₁ C₂ r o := by
  rw [ssimStandard_def, ssimStandard_def, imgCov_comm o r]
  ring

/-- Self-similarity normalization of `ssimStandard`: for any $C_1 > 0$, $C_2 > 0$, and image $o$,
$\mathrm{ssimStandard}(C_1, C_2, o, o) = 1$. -/
@[simp] theorem ssimStandard_self {ι : Type*} [Fintype ι] {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (o : ι → ℝ) :
    ssimStandard C₁ C₂ o o = 1 := by
  rw [ssimStandard_def, ← imgVar_def]
  have h1 : 2 * imgMean o * imgMean o + C₁ = (imgMean o) ^ 2 + (imgMean o) ^ 2 + C₁ := by ring
  have h2 : 2 * imgVar o + C₂ = imgVar o + imgVar o + C₂ := by ring
  have hdenom₁ : 0 < (imgMean o) ^ 2 + (imgMean o) ^ 2 + C₁ := by
    linarith [sq_nonneg (imgMean o)]
  have hdenom₂ : 0 < imgVar o + imgVar o + C₂ := by
    linarith [imgVar_nonneg o]
  rw [h1, h2]
  exact div_self (mul_ne_zero hdenom₁.ne' hdenom₂.ne')

/-- Upper bound $\mathrm{ssimStandard}(C_1, C_2, o, r) \le 1$ for all images $o, r$ and stabilizing
constants $C_1 > 0, C_2 > 0$. -/
theorem ssimStandard_le_one {ι : Type*} [Fintype ι] {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (o r : ι → ℝ) :
    ssimStandard C₁ C₂ o r ≤ 1 := by
  rw [ssimStandard_def]
  have hB₁ : 0 < (imgMean o) ^ 2 + (imgMean r) ^ 2 + C₁ := by
    linarith [sq_nonneg (imgMean o), sq_nonneg (imgMean r)]
  have hB₂ : 0 < imgVar o + imgVar r + C₂ := by
    linarith [imgVar_nonneg o, imgVar_nonneg r]
  rw [div_le_one (mul_pos hB₁ hB₂)]
  have habs₁ : |2 * imgMean o * imgMean r + C₁| ≤ (imgMean o) ^ 2 + (imgMean r) ^ 2 + C₁ := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [sq_nonneg (imgMean o + imgMean r)]
    · linarith [sq_nonneg (imgMean o - imgMean r)]
  have habs₂ : |2 * imgCov o r + C₂| ≤ imgVar o + imgVar r + C₂ := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_add_imgVar_le_two_mul_imgCov o r]
    · linarith [two_mul_imgCov_le_add_imgVar o r]
  calc
    (2 * imgMean o * imgMean r + C₁) * (2 * imgCov o r + C₂)
      ≤ |(2 * imgMean o * imgMean r + C₁) * (2 * imgCov o r + C₂)| := le_abs_self _
    _ = |2 * imgMean o * imgMean r + C₁| * |2 * imgCov o r + C₂| := abs_mul _ _
    _ ≤ ((imgMean o) ^ 2 + (imgMean r) ^ 2 + C₁) * (imgVar o + imgVar r + C₂) :=
        mul_le_mul habs₁ habs₂ (abs_nonneg _) hB₁.le

/-- Exact value of the verbatim paper formula `ssimPaper` when comparing an image $o$ with itself:
$\mathrm{ssimPaper}(C_1, C_2, o, o) = \frac{\mu_o^2 + C_1}{2\mu_o^2 + C_1}$. -/
theorem ssimPaper_self {ι : Type*} [Fintype ι] {C₁ C₂ : ℝ}
    (hC₂ : 0 < C₂) (o : ι → ℝ) :
    ssimPaper C₁ C₂ o o = ((imgMean o) ^ 2 + C₁) / (2 * (imgMean o) ^ 2 + C₁) := by
  rw [ssimPaper_def, ← imgVar_def]
  have h1 : imgMean o * imgMean o + C₁ = (imgMean o) ^ 2 + C₁ := by ring
  have h2 : (imgMean o) ^ 2 + (imgMean o) ^ 2 + C₁ = 2 * (imgMean o) ^ 2 + C₁ := by ring
  have h3 : 2 * imgVar o + C₂ = imgVar o + imgVar o + C₂ := by ring
  have hdenom₂ : imgVar o + imgVar o + C₂ ≠ 0 := by linarith [imgVar_nonneg o]
  rw [h1, h2, h3]
  exact mul_div_mul_right ((imgMean o) ^ 2 + C₁) (2 * (imgMean o) ^ 2 + C₁) hdenom₂

/-- For any $C_1 > 0$, $C_2 > 0$, and any image $o$ with nonzero sample mean $\mu_o \ne 0$, the
verbatim formula `ssimPaper` satisfies $\mathrm{ssimPaper}(C_1, C_2, o, o) < 1$ due to the omitted
factor of $2$ before $\mu_o \mu_r$ in the luminance numerator. -/
theorem ssimPaper_self_lt_one {ι : Type*} [Fintype ι] {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) {o : ι → ℝ} (ho : imgMean o ≠ 0) :
    ssimPaper C₁ C₂ o o < 1 := by
  rw [ssimPaper_self hC₂]
  have hsq : 0 < (imgMean o) ^ 2 := sq_pos_of_ne_zero ho
  have hdenom : 0 < 2 * (imgMean o) ^ 2 + C₁ := by linarith
  rw [div_lt_one hdenom]
  linarith

/-- Concrete 2D counterexample on `Image2D 4 4` showing that for a strictly positive image
$o > 0$ and stabilizing constants $C_1, C_2 > 0$, `ssimPaper C₁ C₂ o o < 1` while
`ssimStandard C₁ C₂ o o = 1`. -/
theorem exists_ssimPaper_self_ne_one :
    ∃ (C₁ C₂ : ℝ) (o : Image2D 4 4),
      0 < C₁ ∧ 0 < C₂ ∧ (∀ p, 0 < o p) ∧
      ssimPaper C₁ C₂ o o < 1 ∧ ssimStandard C₁ C₂ o o = 1 := by
  refine ⟨1, 1, fun _ ↦ 1, zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one, ?_,
    ssimStandard_self zero_lt_one zero_lt_one _⟩
  refine ssimPaper_self_lt_one zero_lt_one zero_lt_one ?_
  rw [imgMean_const]
  exact one_ne_zero

/-! ### Joint Intended-Domain Non-Vacuity on Concrete $4 \times 4$ 2D Images -/

/-- Concrete parameters from Section 4's simulation grid:
$\mu = 100 \in \{5, 100, 200, 300\}$,
$\lambda = 1, \rho = 1, \eta = 1 \in \{0.25, 0.5, 1, 2, 4\}$,
$\beta = 1/10, \gamma = 1/10 \in \{10^{-i} \mid i = 1, \dots, 5\}$, and $l = 1$. -/
noncomputable def benchmarkADMMParams : NonBlindADMMParams :=
  { μ := 100
    lam := 1
    γ := 1 / 10
    η := 1
    β := 1 / 10
    ρ := 1
    l := 1 }

/-- Concrete non-Dirac 2-tap horizontal blur PSF on `Image2D 4 4`:
$k(0, 0) = 1/2$, $k(1, 0) = 1/2$, and $k(q) = 0$ elsewhere. -/
noncomputable def benchmarkPSF : Image2D 4 4 :=
  fun q ↦ (if q = (0, 0) then 1 / 2 else 0) + (if q = (1, 0) then 1 / 2 else 0)

/-- `benchmarkPSF` belongs to `PSFSimplex (ZMod 4 × ZMod 4)` and is distinct from `delta2D`. -/
theorem benchmarkPSF_mem_PSFSimplex_and_ne_delta2D :
    benchmarkPSF ∈ PSFSimplex (ZMod 4 × ZMod 4) ∧ benchmarkPSF ≠ delta2D := by
  refine ⟨?_, ?_⟩
  · rw [mem_PSFSimplex_iff]
    refine ⟨fun q ↦ ?_, ?_⟩
    · simp only [benchmarkPSF]
      refine add_nonneg ?_ ?_ <;> (split_ifs <;> norm_num)
    · simp only [benchmarkPSF, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      norm_num
  · intro h
    have h0 := congr_fun h (1, 0)
    have h10 : ((1 : ZMod 4), (0 : ZMod 4)) ≠ (0, 0) := by decide
    simp only [benchmarkPSF, delta2D_apply, h10, ↓reduceIte] at h0
    norm_num at h0

/-- Concrete non-constant strictly positive $4 \times 4$ 2D observed image
$y : \mathrm{Image2D}\, 4\, 4$ taking intensity $2$ at $(0, 0)$ and $1$ elsewhere. -/
def benchmarkObservedImage : Image2D 4 4 :=
  fun p ↦ if p = (0, 0) then 2 else 1

/-- Every pixel of `benchmarkObservedImage` is at least $1$, hence strictly positive. -/
theorem benchmarkObservedImage_ge_one (p : ZMod 4 × ZMod 4) :
    1 ≤ benchmarkObservedImage p := by
  simp only [benchmarkObservedImage]
  split_ifs <;> norm_num

/-- Every pixel of `benchmarkObservedImage` is strictly positive. -/
theorem benchmarkObservedImage_pos (p : ZMod 4 × ZMod 4) :
    0 < benchmarkObservedImage p :=
  lt_of_lt_of_le zero_lt_one (benchmarkObservedImage_ge_one p)

/-- Four nonoverlapping $2 \times 2$ spatial patches partitioning the $4 \times 4$ image domain. -/
def benchmarkPatches (ij : Fin 2 × Fin 2) : Finset (ZMod 4 × ZMod 4) :=
  {((2 * ij.1.val : ZMod 4), (2 * ij.2.val : ZMod 4)),
   ((2 * ij.1.val + 1 : ZMod 4), (2 * ij.2.val : ZMod 4)),
   ((2 * ij.1.val : ZMod 4), (2 * ij.2.val + 1 : ZMod 4)),
   ((2 * ij.1.val + 1 : ZMod 4), (2 * ij.2.val + 1 : ZMod 4))}

/-- Every $2 \times 2$ patch in `benchmarkPatches` is nonempty. -/
theorem benchmarkPatches_nonempty (ij : Fin 2 × Fin 2) :
    (benchmarkPatches ij).Nonempty := by
  simp [benchmarkPatches]

/-- Joint intended-domain non-vacuity and synthesis theorem on concrete $4 \times 4$ 2D images
(`Image2D 4 4`) with simulation parameters from Section 4 ($\alpha = 1/2$, $L = 2$,
$\mu = 100$, $\lambda = 1$, $\gamma = 1/10$, $\eta = 1$, $\beta = 1/10$, $\rho = 1$,
$\varrho = 10$):
1. The non-Dirac 2-tap blur kernel `benchmarkPSF` and the uniform average kernel `avgKernel` both
   belong to `PSFSimplex (ZMod 4 × ZMod 4)` (`IsNormalizedPSF`), and the blurred observation
   `conv2D benchmarkPSF benchmarkObservedImage` is strictly positive at every pixel.
2. The 9-subband 2D B-spline tight frame `framelet2D` satisfies exact reconstruction
   $W^T W y = y$, the 2D Parseval energy identity, and exact commutativity with `conv2D`.
3. The discrete Grünwald–Letnikov fractional gradient `glGradVec (1/2) 2` has first-order
   coefficient $w_1^{(1/2)} = -1/2$ and decomposes in $\ell_1$, $\ell_0$, and $\ell_2^2$ norms.
4. At the concrete 2D ADMM state on `Image2D 4 4`, the closed-form subproblem solvers `vUpdate`,
   `nUpdate`, `zUpdateL1`, `zUpdateL0`, and `mUpdate` are globally optimal for their respective
   2D subproblems, and the blind raw kernel update with $\varrho = 10$ ($\varrho / \mu = 0.1$) is
   strictly positive and normalizes into `PSFSimplex (ZMod 4 × ZMod 4)`.
5. On the concrete 2D images, `mse` and `relFrobError` distinguish `benchmarkObservedImage` from its
   blurred version, while `ssimStandard` achieves self-similarity $1$ and `ssimPaper` exhibits the
   strict self-similarity drop $< 1$. -/
theorem intended_domain_nonblind_and_blind_nonvacuity :
    let y := benchmarkObservedImage
    let k := benchmarkPSF
    let ky := conv2D k y
    let Pw := fpmp2D benchmarkPatches benchmarkPatches_nonempty
    let D := glGradVec (1 / 2 : ℝ) 2
    let P := benchmarkADMMParams
    -- (1) PSF simplex membership, non-degeneracy, and positivity of 2D convolution:
    (k ∈ PSFSimplex (ZMod 4 × ZMod 4) ∧ IsNormalizedPSF k ∧ k ≠ delta2D ∧
      avgKernel (ZMod 4 × ZMod 4) ∈ PSFSimplex (ZMod 4 × ZMod 4) ∧
      ∀ p, 1 ≤ ky p) ∧
    -- (2) 2D 9-subband B-spline tight-frame reconstruction, Parseval identity, and conv2D
    --     commutativity:
    (framelet2DSynthesis (fun ab ↦ framelet2D ab y) = y ∧
      ∑ ab : Fin 3 × Fin 3, inner2D (framelet2D ab y) (framelet2D ab ky) = inner2D y ky ∧
      ∀ ab : Fin 3 × Fin 3, framelet2D ab ky = conv2D k (framelet2D ab y)) ∧
    -- (3) Fractional gradient coefficient w_1^(1/2) = -1/2 and 2D norm decompositions:
    (glCoeff (1 / 2 : ℝ) 1 = -(1 / 2 : ℝ) ∧
      l1Norm (D y) = l1Norm (glDerivH (1 / 2 : ℝ) 2 y) + l1Norm (glDerivV (1 / 2 : ℝ) 2 y) ∧
      l0Norm (D y) = l0Norm (glDerivH (1 / 2 : ℝ) 2 y) + l0Norm (glDerivV (1 / 2 : ℝ) 2 y) ∧
      l2NormSq (D y) =
        l2NormSq (glDerivH (1 / 2 : ℝ) 2 y) + l2NormSq (glDerivV (1 / 2 : ℝ) 2 y)) ∧
    -- (4) Simultaneous 2D ADMM subproblem optimality (v, n, z_L1, z_L0, m) and blind kernel
    --     simplex update:
    ((∀ u : Image2D 4 4, (∀ p, 0 < u p) →
        vSubproblemObj P.μ P.γ y ky 0 (vUpdate P.μ P.γ y ky 0) +
          (P.γ / 2) * l2NormSq (fun p ↦ u p - vUpdate P.μ P.γ y ky 0 p) ≤
          vSubproblemObj P.μ P.γ y ky 0 u) ∧
      (∀ n : (Fin 3 × Fin 3) × (Fin 2 × Fin 2) → ℝ,
        P.lam * l0Norm (nUpdate P.lam P.ρ (Pw y)) +
          (P.ρ / 2) * l2NormSq (fun i ↦ nUpdate P.lam P.ρ (Pw y) i - Pw y i) ≤
          P.lam * l0Norm n + (P.ρ / 2) * l2NormSq (fun i ↦ n i - Pw y i)) ∧
      (∀ z : Bool × (ZMod 4 × ZMod 4) → ℝ,
        zSubproblemObj 1 P.β (D y) 0 (zUpdateL1 P.β (D y) 0) +
          (P.β / 2) * l2NormSq (fun i ↦ z i - zUpdateL1 P.β (D y) 0 i) ≤
          zSubproblemObj 1 P.β (D y) 0 z) ∧
      (∀ z : Bool × (ZMod 4 × ZMod 4) → ℝ,
        zSubproblemObj 0 P.β (D y) 0 (zUpdateL0 P.β (D y) 0) ≤
          zSubproblemObj 0 P.β (D y) 0 z) ∧
      (∀ m : Image2D 4 4, IsNonnegVec m →
        (P.η / 2) * l2NormSq (fun p ↦ y p - mUpdate P.η y 0 p + P.η⁻¹ * (0 : Image2D 4 4) p) +
          (P.η / 2) * l2NormSq (fun p ↦ m p - mUpdate P.η y 0 p) ≤
          (P.η / 2) * l2NormSq (fun p ↦ y p - m p + P.η⁻¹ * (0 : Image2D 4 4) p)) ∧
      blindKernelUpdate P.μ 10 (fun k' ↦ conv2D k' y) (conv2D (reflect2D y))
        (fun _ ↦ 0) y (avgKernel (ZMod 4 × ZMod 4)) ∈ PSFSimplex (ZMod 4 × ZMod 4)) ∧
    -- (5) Evaluation metrics on the concrete 2D instance:
    (0 < mse y ky ∧ 0 < relFrobError ky y ∧
      ssimStandard 1 1 y y = 1 ∧ ssimPaper 1 1 y y < 1) := by
  intro y k ky Pw D P
  have hk_mem : k ∈ PSFSimplex (ZMod 4 × ZMod 4) := benchmarkPSF_mem_PSFSimplex_and_ne_delta2D.1
  have hk_norm : IsNormalizedPSF k := (mem_PSFSimplex_iff_isNormalizedPSF k).mp hk_mem
  have hk_ne : k ≠ delta2D := benchmarkPSF_mem_PSFSimplex_and_ne_delta2D.2
  have hky_ge_one : ∀ p, 1 ≤ ky p := fun p ↦
    le_conv2D_of_isNormalizedPSF hk_norm (fun q _ ↦ benchmarkObservedImage_ge_one _)
  have hky_pos : ∀ p, 0 < ky p := fun p ↦ lt_of_lt_of_le zero_lt_one (hky_ge_one p)
  have hy_ne_ky : y ≠ ky := by
    intro h
    have h0 := congr_fun h (0, 0)
    have hy0 : y (0, 0) = 2 := by simp [y, benchmarkObservedImage]
    have hky0 : ky (0, 0) = 3 / 2 := by
      change conv2D benchmarkPSF benchmarkObservedImage (0, 0) = 3 / 2
      rw [conv2D_apply]
      simp only [benchmarkPSF, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_zero, benchmarkObservedImage]
      have hne : ((0 : ZMod 4) - 1, (0 : ZMod 4)) ≠ (0, 0) := by decide
      simp only [hne, ↓reduceIte]
      norm_num
    linarith
  refine ⟨⟨hk_mem, hk_norm, hk_ne, avgKernel_mem_PSFSimplex, hky_ge_one⟩,
    ⟨framelet2DSynthesis_framelet2D y, sum_inner2D_framelet2D y ky,
      fun ab ↦ framelet2D_conv2D ab k y⟩,
    ⟨glCoeff_one (by norm_num), l1Norm_glGradVec _ _ y, l0Norm_glGradVec _ _ y,
      l2NormSq_glGradVec _ _ y⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · intro u hu
    refine vSubproblemObj_min_of_vUpdate (by norm_num [P, benchmarkADMMParams])
      (by norm_num [P, benchmarkADMMParams])
      (fun p ↦ (benchmarkObservedImage_pos p).le) hu (fun p ↦ ?_)
    exact vUpdateCoord_pos (by norm_num [P, benchmarkADMMParams])
      (by norm_num [P, benchmarkADMMParams]) (benchmarkObservedImage_pos p)
  · intro n
    exact nSubproblem_min_of_nUpdate (by norm_num [P, benchmarkADMMParams])
      (by norm_num [P, benchmarkADMMParams]) (Pw y) n
  · intro z
    exact zSubproblemL1_min_of_zUpdateL1 (by norm_num [P, benchmarkADMMParams]) (D y) 0 z
  · intro z
    exact zSubproblemL0_min_of_zUpdateL0 (by norm_num [P, benchmarkADMMParams]) (D y) 0 z
  · intro m hm
    exact mSubproblem_min_of_mUpdate (by norm_num [P, benchmarkADMMParams]) y 0 m hm
  · have havg_norm : IsNormalizedPSF (avgKernel (ZMod 4 × ZMod 4)) := isNormalizedPSF_avgKernel
    have havg_conv_ge_one : ∀ p, 1 ≤ conv2D (avgKernel (ZMod 4 × ZMod 4)) y p := fun p ↦
      le_conv2D_of_isNormalizedPSF havg_norm (fun q _ ↦ benchmarkObservedImage_ge_one _)
    have havg_conv_pos : ∀ p, 0 < conv2D (avgKernel (ZMod 4 × ZMod 4)) y p := fun p ↦
      lt_of_lt_of_le zero_lt_one (havg_conv_ge_one p)
    have hraw_nonneg : ∀ i, 0 ≤ blindKernelRawUpdate P.μ 10
        (fun k' ↦ conv2D k' y) (conv2D (reflect2D y)) (fun _ ↦ 0) y
        (avgKernel (ZMod 4 × ZMod 4)) i := by
      intro i
      refine blindKernelRawUpdate_nonneg P.μ 10
        (fun k' ↦ conv2D k' y) (conv2D (reflect2D y)) (fun _ ↦ 0) y
        (avgKernel (ZMod 4 × ZMod 4))
        (avgKernel_nonneg _) (fun _ ↦ by norm_num)
        (fun p ↦ (benchmarkObservedImage_pos p).le)
        (fun p ↦ (havg_conv_pos p).le)
        (fun u hu q ↦ conv2D_reflect2D_nonneg
          (fun p ↦ (benchmarkObservedImage_pos p).le) hu q) i
    refine blindKernelNormalize_mem_PSFSimplex_of_exists_pos hraw_nonneg ⟨(0, 0), ?_⟩
    refine blindKernelRawUpdate_pos_of_pos P.μ 10
      (fun k' ↦ conv2D k' y) (conv2D (reflect2D y)) (fun _ ↦ 0) y
      (avgKernel (ZMod 4 × ZMod 4)) (avgKernel_pos _ (0, 0)) (by norm_num) ?_
    rw [rlCorrelationRatio_apply, conv2D_apply]
    refine Finset.sum_pos' (fun q _ ↦ ?_) ⟨(0, 0), Finset.mem_univ _, ?_⟩
    · rw [reflect2D_apply]
      exact mul_nonneg (benchmarkObservedImage_pos _).le
        (div_nonneg (benchmarkObservedImage_pos _).le (havg_conv_pos _).le)
    · rw [reflect2D_apply]
      exact mul_pos (benchmarkObservedImage_pos _)
        (div_pos (benchmarkObservedImage_pos _) (havg_conv_pos _))
  · exact (mse_pos_iff y ky).mpr hy_ne_ky
  · have hy_ne_zero : y ≠ 0 := by
      intro h
      have h0 : benchmarkObservedImage (0, 0) = 0 := congr_fun h (0, 0)
      linarith [benchmarkObservedImage_pos (0, 0)]
    have hpos_iff : 0 < relFrobError ky y ↔ ky ≠ y := by
      rw [lt_iff_le_and_ne, and_iff_right (relFrobError_nonneg ky y),
        ne_comm, Ne, relFrobError_eq_zero_iff hy_ne_zero]
    exact hpos_iff.mpr hy_ne_ky.symm
  · exact ssimStandard_self zero_lt_one zero_lt_one y
  · exact ssimPaper_self_lt_one zero_lt_one zero_lt_one (imgMean_pos benchmarkObservedImage_pos).ne'

end Papers.arxiv_2206_05283

end
