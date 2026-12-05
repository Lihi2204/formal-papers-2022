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

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic

/-!
# Framelet Theory, Fractional Gradient, and Framelet Local Minimal Prior

This module formalizes Sections 1 and 2 of Reza Parvaz, *"Poissonian Blurred Image Deconvolution
by Framelet based Local Minimal Prior"*, arXiv:2206.05283 (v1), under standard Lean axioms.

We develop:
1. **Two-dimensional periodic images and spatial circular convolution**:
   Single-channel images `Image2D m n := ZMod m × ZMod n → ℝ`, multi-channel color images
   `ColorImage2D m n C := ZMod m × ZMod n → C → ℝ` with concrete RGB channel index
   `RGBChannel := Fin 3`, 2D circular convolution `conv2D` and channelwise convolution
   `conv2DColor`, commutativity, associativity, bilinearity, the Dirac delta kernel `delta2D`,
   the standard 2D inner product `inner2D`, spatial reflection `reflect2D`, and the adjoint
   identity `inner2D (conv2D k u) v = inner2D u (conv2D (reflect2D k) v)`.
2. **Tight frames, piecewise linear B-spline framelets, and Grünwald–Letnikov fractional gradient**:
   Hilbert-space tight frames `IsTightFrame` and Parseval identities, wavelet system elements
   `waveletSystemElem`, the Fourier refinement relation `SatisfiesRefinementEq`, the 1D piecewise
   linear B-spline framelet filters `bSplineH0`, `bSplineH1`, `bSplineH2` (`bSplineFilter`),
   Unitary Extension Principle (UEP) spatial autocorrelation and frequency-domain partition-of-unity
   identities, 1D and 2D 9-subband analysis and synthesis operators (`framelet1D`,
   `framelet1DSynthesis`, `framelet2D`, `framelet2DSynthesis`), exact tight-frame reconstruction
   $W^T W u = u$, 1D and 2D Parseval energy identities, commutativity of `framelet2D` with `conv2D`,
   and the discrete Grünwald–Letnikov fractional gradient `glGrad = (glDerivH, glDerivV)` with
   coefficient relation `glCoeff_eq_neg_one_pow_mul_gammaChoose` and classical $\alpha = 1, L = 2$
   finite-difference specialization.
3. **Framelet Patch-Wise Minimal Pixels (FPMP) and Framelet Dark Channel (FDC)**:
   Multi-channel 2D framelet transform `framelet2DColor`, patch-wise minimal pixel functional
   `patchMinSubband`, `fpmp` ($P_w(I)$) with dimension formula
   $9 \lceil m / r \rceil \lceil n / r \rceil$, `fdc` ($D_w(I)$) with total dimension
   $9 m n = (3m)(3n)$, normalized non-negative PSF kernels `IsNormalizedPSF`, repaired monotonicity
   theorems for `fpmp` and `fdc` under blur, unconditional padded-patch lower bounds, and concrete
   $4 \times 4$ RGB boundary-halo counterexamples demonstrating that the unpadded inequalities
   $P_w(B) \ge P_w(I)$ and $D_w(B) \ge D_w(I)$ can fail when a smaller framelet coefficient
   outside a patch blurs across the patch boundary.

## Main declarations

* `Papers.arxiv_2206_05283.Image2D`, `Papers.arxiv_2206_05283.ColorImage2D`,
  `Papers.arxiv_2206_05283.RGBChannel`
* `Papers.arxiv_2206_05283.conv2D`, `Papers.arxiv_2206_05283.conv2DColor`,
  `Papers.arxiv_2206_05283.delta2D`, `Papers.arxiv_2206_05283.inner2D`,
  `Papers.arxiv_2206_05283.reflect2D`, `Papers.arxiv_2206_05283.inner2D_conv2D_eq`
* `Papers.arxiv_2206_05283.IsTightFrame`,
  `Papers.arxiv_2206_05283.IsTightFrame.sum_inner_mul_inner`,
  `Papers.arxiv_2206_05283.IsTightFrame.sum_inner_sq_eq_norm_sq`,
  `Papers.arxiv_2206_05283.waveletSystemElem`,
  `Papers.arxiv_2206_05283.SatisfiesRefinementEq`
* `Papers.arxiv_2206_05283.bSplineH0`, `Papers.arxiv_2206_05283.bSplineH1`,
  `Papers.arxiv_2206_05283.bSplineH2`, `Papers.arxiv_2206_05283.bSplineFilter`,
  `Papers.arxiv_2206_05283.sum_bSplineFilter_sq`,
  `Papers.arxiv_2206_05283.sum_bSplineFilter_lag1`,
  `Papers.arxiv_2206_05283.sum_bSplineFilter_lag2`,
  `Papers.arxiv_2206_05283.bSplineSymbol_sum_sq`
* `Papers.arxiv_2206_05283.framelet1D`, `Papers.arxiv_2206_05283.framelet1DSynthesis`,
  `Papers.arxiv_2206_05283.framelet1DSynthesis_framelet1D`,
  `Papers.arxiv_2206_05283.sum_framelet1D_mul_framelet1D`,
  `Papers.arxiv_2206_05283.framelet2D`, `Papers.arxiv_2206_05283.framelet2DSynthesis`,
  `Papers.arxiv_2206_05283.framelet2DSynthesis_framelet2D`,
  `Papers.arxiv_2206_05283.sum_inner2D_framelet2D`,
  `Papers.arxiv_2206_05283.framelet2D_conv2D`
* `Papers.arxiv_2206_05283.glCoeff`,
  `Papers.arxiv_2206_05283.glCoeff_eq_neg_one_pow_mul_gammaChoose`,
  `Papers.arxiv_2206_05283.glDerivH`, `Papers.arxiv_2206_05283.glDerivV`,
  `Papers.arxiv_2206_05283.glGrad`, `Papers.arxiv_2206_05283.glDerivH_conv2D`,
  `Papers.arxiv_2206_05283.glDerivV_conv2D`, `Papers.arxiv_2206_05283.glDerivH_one_two`,
  `Papers.arxiv_2206_05283.glDerivV_one_two`
* `Papers.arxiv_2206_05283.framelet2DColor`, `Papers.arxiv_2206_05283.patchMinSubband`,
  `Papers.arxiv_2206_05283.fpmp`, `Papers.arxiv_2206_05283.fpmpPatchCount`,
  `Papers.arxiv_2206_05283.fpmpTotalDim`, `Papers.arxiv_2206_05283.fdc`,
  `Papers.arxiv_2206_05283.fdcTotalDim_eq`, `Papers.arxiv_2206_05283.IsNormalizedPSF`,
  `Papers.arxiv_2206_05283.fpmp_conv2DColor_ge_of_halo_le`,
  `Papers.arxiv_2206_05283.fdc_conv2DColor_ge_of_halo_le`,
  `Papers.arxiv_2206_05283.fpmp_conv2DColor_ge_padded`,
  `Papers.arxiv_2206_05283.fdc_conv2DColor_ge_padded`,
  `Papers.arxiv_2206_05283.exists_fpmp_conv2DColor_lt`,
  `Papers.arxiv_2206_05283.exists_fdc_conv2DColor_lt`

## Source correspondence

Source file: `parvaz.tex` (arXiv:2206.05283v1):
* Section 1, Equations (1.1)–(1.2) (`\eqref{e1}`, `\eqref{e2}`, lines 81–96) and Notation
  (lines 133–139): `Image2D`, `ColorImage2D`, `RGBChannel`, `conv2D`, `conv2DColor`,
  `conv2D_eq_sum_kernel_matrix`, `inner2D`, `reflect2D`, `inner2D_conv2D_eq`.
* Section 2.1, Tight frames and wavelet systems (lines 145–165): `IsTightFrame`,
  `IsTightFrame.sum_inner_mul_inner`, `IsTightFrame.sum_inner_sq_eq_norm_sq`,
  `waveletSystemElem`, `SatisfiesRefinementEq`, `bSplineH0`, `bSplineH1`, `bSplineH2`,
  `bSplineFilter`, `framelet1D`, `framelet1DSynthesis`, `framelet1DSynthesis_framelet1D`,
  `framelet2D`, `framelet2DSynthesis`, `framelet2DSynthesis_framelet2D`,
  `sum_inner2D_framelet2D`, `framelet2D_conv2D`.
* Section 2.1, Discrete Grünwald–Letnikov fractional gradient (lines 173–182): `glCoeff`,
  `glCoeff_eq_neg_one_pow_mul_gammaChoose`, `glDerivH`, `glDerivV`, `glGrad`,
  `glDerivH_conv2D`, `glDerivV_conv2D`, `glDerivH_one_two`, `glDerivV_one_two`.
* Section 2.2, Framelet Patch-Wise Minimal Pixels (FPMP) and Framelet Dark Channel (FDC)
  (lines 183–202): `framelet2DColor`, `patchMinSubband`, `fpmp`, `fpmpPatchCount`,
  `fpmpTotalDim`, `fdc`, `fdcTotalDim_eq`.
* Section 2.2, Property 2.1 and Property 2.2 (lines 205–218):
  `fpmp_conv2DColor_ge_of_halo_le`, `fdc_conv2DColor_ge_of_halo_le`,
  `fpmp_conv2DColor_ge_padded`, `fdc_conv2DColor_ge_padded`,
  `exists_fpmp_conv2DColor_lt`, `exists_fdc_conv2DColor_lt`.

## Formalization Notes

* Section 2.2, Property 2.1 (lines 205–211) and Property 2.2 (lines 212–218) state unconditionally
  that $P_w(B) \ge P_w(I)$ and $D_w(B) \ge D_w(I)$ for a blurred image $B = k \circledast I$ and
  clear image $I$. Because convolution at a pixel $p \in \Omega$ averages values from shifted
  positions $p - q$ across the support of $k$, a smaller framelet coefficient outside $\Omega$ can
  migrate into $\Omega$ across the patch boundary. We formalize concrete $4 \times 4$ RGB
  counterexamples (`exists_fpmp_conv2DColor_lt` and `exists_fdc_conv2DColor_lt`) with a
  non-negative image $I \ge 0$ and normalized non-negative PSF $k$, together with the sharp
  repaired theorems (`fpmp_conv2DColor_ge_of_halo_le`, `fdc_conv2DColor_ge_of_halo_le`,
  `fpmp_conv2DColor_ge_padded`, `fdc_conv2DColor_ge_padded`).
  See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_05283

/-! ### Section 1: 2D Periodic Images, Spatial Convolution, and Adjoint Operator -/

/-- A 2D periodic single-channel discrete image of size $m \times n$ on
$\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$. -/
abbrev Image2D (m n : ℕ) : Type := ZMod m × ZMod n → ℝ

/-- A 2D periodic multi-channel image of size $m \times n$ with channel index `C`. -/
abbrev ColorImage2D (m n : ℕ) (C : Type*) : Type _ := ZMod m × ZMod n → C → ℝ

/-- The three-element RGB color channel index $\{r, g, b\}$. -/
abbrev RGBChannel : Type := Fin 3

/-- Two-dimensional periodic spatial convolution $k \circledast u$ on an $m \times n$ image domain:
$(k \circledast u)(p_1, p_2) = \sum_{q_1, q_2} k(q_1, q_2)\, u(p_1 - q_1, p_2 - q_2)$. -/
def conv2D {m n : ℕ} [NeZero m] [NeZero n] (k u : Image2D m n) : Image2D m n :=
  fun p ↦ ∑ q : ZMod m × ZMod n, k q * u (p.1 - q.1, p.2 - q.2)

/-- Definitional expansion of `conv2D`. -/
theorem conv2D_def {m n : ℕ} [NeZero m] [NeZero n] (k u : Image2D m n) :
    conv2D k u = fun p ↦ ∑ q : ZMod m × ZMod n, k q * u (p.1 - q.1, p.2 - q.2) := by rfl

/-- Pointwise evaluation of `conv2D`. -/
@[simp, grind =] theorem conv2D_apply {m n : ℕ} [NeZero m] [NeZero n]
    (k u : Image2D m n) (p : ZMod m × ZMod n) :
    conv2D k u p = ∑ q : ZMod m × ZMod n, k q * u (p.1 - q.1, p.2 - q.2) := by rfl

/-- Channelwise 2D circular convolution of a multi-channel image `I` by a PSF `k`. -/
def conv2DColor {m n : ℕ} {C : Type*} [NeZero m] [NeZero n]
    (k : Image2D m n) (I : ColorImage2D m n C) : ColorImage2D m n C :=
  fun p c ↦ conv2D k (fun q ↦ I q c) p

/-- Definitional expansion of `conv2DColor`. -/
theorem conv2DColor_def {m n : ℕ} {C : Type*} [NeZero m] [NeZero n]
    (k : Image2D m n) (I : ColorImage2D m n C) :
    conv2DColor k I = fun p c ↦ conv2D k (fun q ↦ I q c) p := by rfl

/-- Pointwise evaluation of `conv2DColor`. -/
@[simp, grind =] theorem conv2DColor_apply {m n : ℕ} {C : Type*} [NeZero m] [NeZero n]
    (k : Image2D m n) (I : ColorImage2D m n C) (p : ZMod m × ZMod n) (c : C) :
    conv2DColor k I p c = conv2D k (fun q ↦ I q c) p := by rfl

/-- Matrix-vector form of 2D periodic convolution: $(k \circledast u)(p) = \sum_q k(p - q) u(q)$. -/
theorem conv2D_eq_sum_kernel_matrix {m n : ℕ} [NeZero m] [NeZero n]
    (k u : Image2D m n) (p : ZMod m × ZMod n) :
    conv2D k u p = ∑ q : ZMod m × ZMod n, k (p.1 - q.1, p.2 - q.2) * u q := by
  rw [conv2D_apply]
  refine Fintype.sum_equiv (Equiv.subLeft p) _ _ (fun q ↦ ?_)
  change k q * u (p - q) = k (p - (p - q)) * u (p - q)
  rw [sub_sub_cancel]

/-- Two-dimensional circular convolution is commutative: $k \circledast u = u \circledast k$. -/
theorem conv2D_comm {m n : ℕ} [NeZero m] [NeZero n] (k u : Image2D m n) :
    conv2D k u = conv2D u k := by
  ext p
  rw [conv2D_eq_sum_kernel_matrix, conv2D_apply]
  exact Finset.sum_congr rfl (fun q _ ↦ by ring)

/-- Two-dimensional circular convolution is associative:
$(k_1 \circledast k_2) \circledast u = k_1 \circledast (k_2 \circledast u)$. -/
theorem conv2D_assoc {m n : ℕ} [NeZero m] [NeZero n] (k₁ k₂ u : Image2D m n) :
    conv2D (conv2D k₁ k₂) u = conv2D k₁ (conv2D k₂ u) := by
  ext p
  simp only [conv2D_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ ↦ ?_)
  refine Fintype.sum_equiv (Equiv.subRight r) _ _ (fun q ↦ ?_)
  change k₁ r * k₂ (q.1 - r.1, q.2 - r.2) * u (p.1 - q.1, p.2 - q.2) =
    k₁ r * (k₂ (q.1 - r.1, q.2 - r.2) *
      u (p.1 - r.1 - (q.1 - r.1), p.2 - r.2 - (q.2 - r.2)))
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, mul_assoc]

/-- Left additivity of `conv2D`. -/
theorem conv2D_add_left {m n : ℕ} [NeZero m] [NeZero n] (k₁ k₂ u : Image2D m n) :
    conv2D (k₁ + k₂) u = conv2D k₁ u + conv2D k₂ u := by
  ext p; simp only [conv2D_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `conv2D`. -/
theorem conv2D_add_right {m n : ℕ} [NeZero m] [NeZero n] (k u₁ u₂ : Image2D m n) :
    conv2D k (u₁ + u₂) = conv2D k u₁ + conv2D k u₂ := by
  ext p; simp only [conv2D_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `conv2D`. -/
theorem conv2D_smul_left {m n : ℕ} [NeZero m] [NeZero n] (c : ℝ) (k u : Image2D m n) :
    conv2D (c • k) u = c • conv2D k u := by
  ext p; simp only [conv2D_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Right scalar homogeneity of `conv2D`. -/
theorem conv2D_smul_right {m n : ℕ} [NeZero m] [NeZero n] (c : ℝ) (k u : Image2D m n) :
    conv2D k (c • u) = c • conv2D k u := by
  ext p; simp only [conv2D_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]

/-- Left zero law for `conv2D`. -/
@[simp, grind =] theorem conv2D_zero_left {m n : ℕ} [NeZero m] [NeZero n] (u : Image2D m n) :
    conv2D 0 u = 0 := by ext p; simp [conv2D_apply]

/-- Right zero law for `conv2D`. -/
@[simp, grind =] theorem conv2D_zero_right {m n : ℕ} [NeZero m] [NeZero n] (k : Image2D m n) :
    conv2D k 0 = 0 := by ext p; simp [conv2D_apply]

/-- Right subtraction law for `conv2D`. -/
theorem conv2D_sub_right {m n : ℕ} [NeZero m] [NeZero n] (k u₁ u₂ : Image2D m n) :
    conv2D k (u₁ - u₂) = conv2D k u₁ - conv2D k u₂ := by
  ext p; simp only [conv2D_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Left subtraction law for `conv2D`. -/
theorem conv2D_sub_left {m n : ℕ} [NeZero m] [NeZero n] (k₁ k₂ u : Image2D m n) :
    conv2D (k₁ - k₂) u = conv2D k₁ u - conv2D k₂ u := by
  ext p; simp only [conv2D_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The 2D discrete Dirac delta impulse kernel centered at $(0, 0)$. -/
def delta2D {m n : ℕ} : Image2D m n :=
  fun p ↦ if p = (0, 0) then 1 else 0

/-- Definitional expansion of `delta2D`. -/
theorem delta2D_def {m n : ℕ} :
    (delta2D : Image2D m n) = fun p ↦ if p = (0, 0) then 1 else 0 := by rfl

/-- Pointwise evaluation of `delta2D`. -/
@[simp, grind =] theorem delta2D_apply {m n : ℕ} (p : ZMod m × ZMod n) :
    delta2D p = if p = (0, 0) then 1 else 0 := by rfl

/-- Left convolution identity for `delta2D`: $\delta \circledast u = u$. -/
@[simp, grind =] theorem conv2D_delta2D_left {m n : ℕ} [NeZero m] [NeZero n] (u : Image2D m n) :
    conv2D delta2D u = u := by ext ⟨p₁, p₂⟩; simp [conv2D_apply, delta2D_apply]

/-- Right convolution identity for `delta2D`: $u \circledast \delta = u$. -/
@[simp, grind =] theorem conv2D_delta2D_right {m n : ℕ} [NeZero m] [NeZero n] (u : Image2D m n) :
    conv2D u delta2D = u := by rw [conv2D_comm, conv2D_delta2D_left]

/-- The standard Euclidean inner product $\langle u, v \rangle = \sum_p u(p) v(p)$ on 2D images. -/
def inner2D {m n : ℕ} [NeZero m] [NeZero n] (u v : Image2D m n) : ℝ :=
  ∑ p : ZMod m × ZMod n, u p * v p

/-- Definitional expansion of `inner2D`. -/
theorem inner2D_def {m n : ℕ} [NeZero m] [NeZero n] (u v : Image2D m n) :
    inner2D u v = ∑ p : ZMod m × ZMod n, u p * v p := by rfl

/-- Symmetry of `inner2D`. -/
theorem inner2D_comm {m n : ℕ} [NeZero m] [NeZero n] (u v : Image2D m n) :
    inner2D u v = inner2D v u := by simp only [inner2D_def, mul_comm]

/-- Left additivity of `inner2D`. -/
theorem inner2D_add_left {m n : ℕ} [NeZero m] [NeZero n] (u₁ u₂ v : Image2D m n) :
    inner2D (u₁ + u₂) v = inner2D u₁ v + inner2D u₂ v := by
  simp only [inner2D_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `inner2D`. -/
theorem inner2D_add_right {m n : ℕ} [NeZero m] [NeZero n] (u v₁ v₂ : Image2D m n) :
    inner2D u (v₁ + v₂) = inner2D u v₁ + inner2D u v₂ := by
  simp only [inner2D_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `inner2D`. -/
theorem inner2D_smul_left {m n : ℕ} [NeZero m] [NeZero n] (c : ℝ) (u v : Image2D m n) :
    inner2D (c • u) v = c * inner2D u v := by
  simp only [inner2D_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Right scalar homogeneity of `inner2D`. -/
theorem inner2D_smul_right {m n : ℕ} [NeZero m] [NeZero n] (c : ℝ) (u v : Image2D m n) :
    inner2D u (c • v) = c * inner2D u v := by
  simp only [inner2D_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]

/-- Non-negativity of the self inner product $\langle u, u \rangle \ge 0$. -/
theorem inner2D_self_nonneg {m n : ℕ} [NeZero m] [NeZero n] (u : Image2D m n) :
    0 ≤ inner2D u u :=
  Finset.sum_nonneg (fun p _ ↦ mul_self_nonneg (u p))

/-- Spatial reflection (correlation adjoint kernel) $\tilde{k}(p) = k(-p)$. -/
def reflect2D {m n : ℕ} (k : Image2D m n) : Image2D m n :=
  fun p ↦ k (-p.1, -p.2)

/-- Definitional expansion of `reflect2D`. -/
theorem reflect2D_def {m n : ℕ} (k : Image2D m n) :
    reflect2D k = fun p ↦ k (-p.1, -p.2) := by rfl

/-- Pointwise evaluation of `reflect2D`. -/
@[simp, grind =] theorem reflect2D_apply {m n : ℕ}
    (k : Image2D m n) (p : ZMod m × ZMod n) : reflect2D k p = k (-p.1, -p.2) := by rfl

/-- Spatial reflection is an involution. -/
@[simp, grind =] theorem reflect2D_reflect2D {m n : ℕ} (k : Image2D m n) :
    reflect2D (reflect2D k) = k := by ext ⟨p₁, p₂⟩; simp [reflect2D_apply]

/-- Adjoint identity for 2D spatial convolution:
$\langle k \circledast u, v \rangle = \langle u, \tilde{k} \circledast v \rangle$. -/
theorem inner2D_conv2D_eq {m n : ℕ} [NeZero m] [NeZero n] (k u v : Image2D m n) :
    inner2D (conv2D k u) v = inner2D u (conv2D (reflect2D k) v) := by
  calc
    inner2D (conv2D k u) v
      = ∑ q : ZMod m × ZMod n, ∑ p : ZMod m × ZMod n,
          k q * u (p.1 - q.1, p.2 - q.2) * v p := by
          simp only [inner2D_def, conv2D_apply, Finset.sum_mul]
          exact Finset.sum_comm
    _ = ∑ q : ZMod m × ZMod n, ∑ p : ZMod m × ZMod n,
          u p * (k q * v (p.1 + q.1, p.2 + q.2)) := by
          refine Finset.sum_congr rfl (fun q _ ↦ ?_)
          refine Fintype.sum_equiv (Equiv.subRight q) _ _ (fun p ↦ ?_)
          change k q * u (p.1 - q.1, p.2 - q.2) * v p =
            u (p.1 - q.1, p.2 - q.2) * (k q * v (p.1 - q.1 + q.1, p.2 - q.2 + q.2))
          rw [sub_add_cancel, sub_add_cancel]
          ring
    _ = ∑ p : ZMod m × ZMod n, ∑ q : ZMod m × ZMod n,
          u p * (k q * v (p.1 + q.1, p.2 + q.2)) := Finset.sum_comm
    _ = inner2D u (conv2D (reflect2D k) v) := by
          simp only [inner2D_def, conv2D_apply, reflect2D_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ ↦ ?_)
          refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun q ↦ ?_)
          change u p * (k q * v (p.1 + q.1, p.2 + q.2)) =
            u p * (k (-(-q.1), -(-q.2)) * v (p.1 - -q.1, p.2 - -q.2))
          rw [neg_neg, neg_neg, sub_neg_eq_add, sub_neg_eq_add]

/-! ### Section 2.1: Tight Frames, Piecewise Linear B-Spline Framelets, and Fractional Gradient -/

/-- A family of vectors $\psi : \iota \to H$ in a real inner product space $H$ forms a tight frame
if $f = \sum_{i \in \iota} \langle f, \psi_i \rangle \psi_i$ holds for every $f \in H$. -/
def IsTightFrame {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] (ψ : ι → H) : Prop :=
  ∀ f : H, ∑ i : ι, inner ℝ f (ψ i) • ψ i = f

/-- Definitional expansion of `IsTightFrame`. -/
theorem IsTightFrame_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] (ψ : ι → H) :
    IsTightFrame ψ ↔ ∀ f : H, ∑ i : ι, inner ℝ f (ψ i) • ψ i = f := Iff.rfl

/-- Reconstruction formula for a tight frame. -/
theorem IsTightFrame.sum_smul_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] {ψ : ι → H} (hψ : IsTightFrame ψ) (f : H) :
    ∑ i : ι, inner ℝ f (ψ i) • ψ i = f := hψ f

/-- Polarized Parseval identity for a tight frame:
$\sum_i \langle f, \psi_i \rangle \langle g, \psi_i \rangle = \langle f, g \rangle$. -/
theorem IsTightFrame.sum_inner_mul_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] {ψ : ι → H} (hψ : IsTightFrame ψ) (f g : H) :
    ∑ i : ι, inner ℝ f (ψ i) * inner ℝ g (ψ i) = inner ℝ f g := by
  calc
    ∑ i : ι, inner ℝ f (ψ i) * inner ℝ g (ψ i)
      = ∑ i : ι, inner ℝ (inner ℝ f (ψ i) • ψ i) g := by
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          rw [real_inner_smul_left, real_inner_comm (ψ i) g]
    _ = inner ℝ (∑ i : ι, inner ℝ f (ψ i) • ψ i) g := by rw [sum_inner]
    _ = inner ℝ f g := by rw [hψ f]

/-- Parseval energy identity for a tight frame: $\sum_i \langle f, \psi_i \rangle^2 = \|f\|^2$. -/
theorem IsTightFrame.sum_inner_sq_eq_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι] {ψ : ι → H}
    (hψ : IsTightFrame ψ) (f : H) : ∑ i : ι, (inner ℝ f (ψ i)) ^ 2 = ‖f‖ ^ 2 := by
  simpa [sq, real_inner_self_eq_norm_mul_norm] using hψ.sum_inner_mul_inner f f

/-- A dilated and translated wavelet system element
$\psi_{j, t}(x) = 2^{j/2} \psi(2^j x - t)$ for scale $j \in \mathbb{Z}$ and shift
$t \in \mathbb{Z}$. -/
noncomputable def waveletSystemElem (ψ : ℝ → ℝ) (j t : ℤ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ ((j : ℝ) / 2) * ψ ((2 : ℝ) ^ j * x - (t : ℝ))

/-- Definitional expansion of `waveletSystemElem`. -/
theorem waveletSystemElem_def (ψ : ℝ → ℝ) (j t : ℤ) :
    waveletSystemElem ψ j t =
      fun x ↦ (2 : ℝ) ^ ((j : ℝ) / 2) * ψ ((2 : ℝ) ^ j * x - (t : ℝ)) := by rfl

/-- Pointwise evaluation of `waveletSystemElem`. -/
@[simp, grind =] theorem waveletSystemElem_apply (ψ : ℝ → ℝ) (j t : ℤ) (x : ℝ) :
    waveletSystemElem ψ j t x =
      (2 : ℝ) ^ ((j : ℝ) / 2) * ψ ((2 : ℝ) ^ j * x - (t : ℝ)) := by rfl

/-- At base scale $j = 0$ and shift $t = 0$, the wavelet system element equals $\psi$. -/
theorem waveletSystemElem_zero_zero (ψ : ℝ → ℝ) (x : ℝ) :
    waveletSystemElem ψ 0 0 x = ψ x := by simp [waveletSystemElem_apply]

/-- The Fourier-domain two-scale refinement relation
$F(\phi_i)(2\omega) = F(h_i)(\omega)\, F(\phi)(\omega)$. -/
def SatisfiesRefinementEq (F_phi F_phi_i F_hi : ℝ → ℂ) : Prop :=
  ∀ ω : ℝ, F_phi_i (2 * ω) = F_hi ω * F_phi ω

/-- Definitional expansion of `SatisfiesRefinementEq`. -/
theorem SatisfiesRefinementEq_def (F_phi F_phi_i F_hi : ℝ → ℂ) :
    SatisfiesRefinementEq F_phi F_phi_i F_hi ↔
      ∀ ω : ℝ, F_phi_i (2 * ω) = F_hi ω * F_phi ω := Iff.rfl

/-- Pointwise application of `SatisfiesRefinementEq`. -/
theorem SatisfiesRefinementEq.apply {F_phi F_phi_i F_hi : ℝ → ℂ}
    (h : SatisfiesRefinementEq F_phi F_phi_i F_hi) (ω : ℝ) :
    F_phi_i (2 * ω) = F_hi ω * F_phi ω := h ω

/-- The piecewise linear B-spline low-pass framelet filter $h_0 = \frac{1}{4}[1, 2, 1]$. -/
noncomputable def bSplineH0 : Fin 3 → ℝ := ![1 / 4, 2 / 4, 1 / 4]

/-- The piecewise linear B-spline first high-pass filter $h_1 = \frac{\sqrt{2}}{4}[1, 0, -1]$. -/
noncomputable def bSplineH1 : Fin 3 → ℝ := ![Real.sqrt 2 / 4, 0, -(Real.sqrt 2 / 4)]

/-- The piecewise linear B-spline second high-pass filter $h_2 = \frac{1}{4}[-1, 2, -1]$. -/
noncomputable def bSplineH2 : Fin 3 → ℝ := ![-1 / 4, 2 / 4, -1 / 4]

/-- The bundled family of three 1D piecewise linear B-spline framelet filters $(h_0, h_1, h_2)$. -/
noncomputable def bSplineFilter : Fin 3 → Fin 3 → ℝ := ![bSplineH0, bSplineH1, bSplineH2]

/-- Definitional expansion of `bSplineFilter`. -/
theorem bSplineFilter_def : bSplineFilter = ![bSplineH0, bSplineH1, bSplineH2] := by rfl

@[simp, grind =] theorem bSplineFilter_zero : bSplineFilter 0 = bSplineH0 := by rfl
@[simp, grind =] theorem bSplineFilter_one : bSplineFilter 1 = bSplineH1 := by rfl
@[simp, grind =] theorem bSplineFilter_two : bSplineFilter 2 = bSplineH2 := by rfl

@[simp, grind =] theorem bSplineH0_zero : bSplineH0 0 = 1 / 4 := by rfl
@[simp, grind =] theorem bSplineH0_one : bSplineH0 1 = 2 / 4 := by rfl
@[simp, grind =] theorem bSplineH0_two : bSplineH0 2 = 1 / 4 := by rfl

@[simp, grind =] theorem bSplineH1_zero : bSplineH1 0 = Real.sqrt 2 / 4 := by rfl
@[simp, grind =] theorem bSplineH1_one : bSplineH1 1 = 0 := by rfl
@[simp, grind =] theorem bSplineH1_two : bSplineH1 2 = -(Real.sqrt 2 / 4) := by rfl

@[simp, grind =] theorem bSplineH2_zero : bSplineH2 0 = -1 / 4 := by rfl
@[simp, grind =] theorem bSplineH2_one : bSplineH2 1 = 2 / 4 := by rfl
@[simp, grind =] theorem bSplineH2_two : bSplineH2 2 = -1 / 4 := by rfl

/-- Sum of squares of the left tap ($d = 0$) across the three B-spline filters equals $1/4$. -/
theorem sum_bSplineFilter_zero_sq : ∑ a : Fin 3, (bSplineFilter a 0) ^ 2 = 1 / 4 := by
  rw [Fin.sum_univ_three]
  simp only [bSplineFilter_zero, bSplineFilter_one, bSplineFilter_two,
    bSplineH0_zero, bSplineH1_zero, bSplineH2_zero]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 16 : ℝ) * hsq

/-- Sum of squares of the center tap ($d = 1$) across the three B-spline filters equals $1/2$. -/
theorem sum_bSplineFilter_one_sq : ∑ a : Fin 3, (bSplineFilter a 1) ^ 2 = 1 / 2 := by
  rw [Fin.sum_univ_three]
  simp only [bSplineFilter_zero, bSplineFilter_one, bSplineFilter_two,
    bSplineH0_one, bSplineH1_one, bSplineH2_one]
  norm_num

/-- Sum of squares of the right tap ($d = 2$) across the three B-spline filters equals $1/4$. -/
theorem sum_bSplineFilter_two_sq : ∑ a : Fin 3, (bSplineFilter a 2) ^ 2 = 1 / 4 := by
  rw [Fin.sum_univ_three]
  simp only [bSplineFilter_zero, bSplineFilter_one, bSplineFilter_two,
    bSplineH0_two, bSplineH1_two, bSplineH2_two]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 16 : ℝ) * hsq

/-- Orthogonality between the left ($d = 0$) and center ($d = 1$) taps across the B-spline
filters. -/
theorem sum_bSplineFilter_zero_mul_one :
    ∑ a : Fin 3, bSplineFilter a 0 * bSplineFilter a 1 = 0 := by
  rw [Fin.sum_univ_three]
  simp only [bSplineFilter_zero, bSplineFilter_one, bSplineFilter_two,
    bSplineH0_zero, bSplineH0_one, bSplineH1_zero, bSplineH1_one, bSplineH2_zero, bSplineH2_one]
  ring

/-- Orthogonality between the center ($d = 1$) and right ($d = 2$) taps across the B-spline
filters. -/
theorem sum_bSplineFilter_one_mul_two :
    ∑ a : Fin 3, bSplineFilter a 1 * bSplineFilter a 2 = 0 := by
  rw [Fin.sum_univ_three]
  simp only [bSplineFilter_zero, bSplineFilter_one, bSplineFilter_two,
    bSplineH0_one, bSplineH0_two, bSplineH1_one, bSplineH1_two, bSplineH2_one, bSplineH2_two]
  ring

/-- Unitary Extension Principle (UEP) lag-0 energy identity: the total squared $\ell^2$ norm of the
three piecewise linear B-spline filters equals $1$. -/
theorem sum_bSplineFilter_sq : ∑ a : Fin 3, ∑ d : Fin 3, (bSplineFilter a d) ^ 2 = 1 := by
  rw [Finset.sum_comm, Fin.sum_univ_three,
    sum_bSplineFilter_zero_sq, sum_bSplineFilter_one_sq, sum_bSplineFilter_two_sq]
  norm_num

/-- Unitary Extension Principle (UEP) lag-1 spatial autocorrelation identity:
$\sum_{a=0}^2 (h_a(0) h_a(1) + h_a(1) h_a(2)) = 0$. -/
theorem sum_bSplineFilter_lag1 :
    ∑ a : Fin 3,
      (bSplineFilter a 0 * bSplineFilter a 1 + bSplineFilter a 1 * bSplineFilter a 2) = 0 := by
  rw [Finset.sum_add_distrib, sum_bSplineFilter_zero_mul_one, sum_bSplineFilter_one_mul_two,
    add_zero]

/-- Unitary Extension Principle (UEP) lag-2 spatial autocorrelation identity:
$\sum_{a=0}^2 h_a(0) h_a(2) = 0$. -/
theorem sum_bSplineFilter_lag2 : ∑ a : Fin 3, bSplineFilter a 0 * bSplineFilter a 2 = 0 := by
  rw [Fin.sum_univ_three]
  simp only [bSplineFilter_zero, bSplineFilter_one, bSplineFilter_two,
    bSplineH0_zero, bSplineH0_two, bSplineH1_zero, bSplineH1_two, bSplineH2_zero, bSplineH2_two]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination -(1 / 16 : ℝ) * hsq

/-- Trigonometric Fourier symbol $H_0(\omega) = \frac{1 + \cos \omega}{2}$ of $h_0$. -/
noncomputable def bSplineSymbol0 (ω : ℝ) : ℝ := (1 + Real.cos ω) / 2

/-- Trigonometric Fourier symbol $H_1(\omega) = \frac{\sqrt{2}}{2} \sin \omega$ of $h_1$. -/
noncomputable def bSplineSymbol1 (ω : ℝ) : ℝ := (Real.sqrt 2 / 2) * Real.sin ω

/-- Trigonometric Fourier symbol $H_2(\omega) = \frac{1 - \cos \omega}{2}$ of $h_2$. -/
noncomputable def bSplineSymbol2 (ω : ℝ) : ℝ := (1 - Real.cos ω) / 2

/-- Frequency-domain UEP partition of unity for the piecewise linear B-spline framelet symbols:
$H_0(\omega)^2 + H_1(\omega)^2 + H_2(\omega)^2 = 1$ for all $\omega \in \mathbb{R}$. -/
theorem bSplineSymbol_sum_sq (ω : ℝ) :
    (bSplineSymbol0 ω) ^ 2 + (bSplineSymbol1 ω) ^ 2 + (bSplineSymbol2 ω) ^ 2 = 1 := by
  simp only [bSplineSymbol0, bSplineSymbol1, bSplineSymbol2]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htrig : Real.cos ω ^ 2 + Real.sin ω ^ 2 = 1 := Real.cos_sq_add_sin_sq ω
  linear_combination (1 / 4 : ℝ) * Real.sin ω ^ 2 * hsq + (1 / 2 : ℝ) * htrig

/-- One-dimensional periodic B-spline framelet subband analysis operator $W_a$ ($a \in \{0, 1, 2\}$)
on $\mathbb{Z}/m\mathbb{Z} \to \mathbb{R}$:
$(W_a u)(i) = h_a(0) u(i + 1) + h_a(1) u(i) + h_a(2) u(i - 1)$. -/
noncomputable def framelet1D {m : ℕ} (a : Fin 3) (u : ZMod m → ℝ) (i : ZMod m) : ℝ :=
  bSplineFilter a 0 * u (i + 1) + bSplineFilter a 1 * u i + bSplineFilter a 2 * u (i - 1)

/-- Definitional expansion of `framelet1D`. -/
theorem framelet1D_def {m : ℕ} (a : Fin 3) (u : ZMod m → ℝ) (i : ZMod m) :
    framelet1D a u i =
      bSplineFilter a 0 * u (i + 1) + bSplineFilter a 1 * u i + bSplineFilter a 2 * u (i - 1) := by
  rfl

/-- One-dimensional periodic B-spline framelet synthesis (adjoint) operator $W^T$:
$(W^T w)(i) = \sum_{a=0}^2 (h_a(0) w_a(i - 1) + h_a(1) w_a(i) + h_a(2) w_a(i + 1))$. -/
noncomputable def framelet1DSynthesis {m : ℕ}
    (w : Fin 3 → ZMod m → ℝ) (i : ZMod m) : ℝ :=
  ∑ a : Fin 3,
    (bSplineFilter a 0 * w a (i - 1) + bSplineFilter a 1 * w a i + bSplineFilter a 2 * w a (i + 1))

/-- Definitional expansion of `framelet1DSynthesis`. -/
theorem framelet1DSynthesis_def {m : ℕ} (w : Fin 3 → ZMod m → ℝ) (i : ZMod m) :
    framelet1DSynthesis w i =
      ∑ a : Fin 3,
        (bSplineFilter a 0 * w a (i - 1) + bSplineFilter a 1 * w a i +
          bSplineFilter a 2 * w a (i + 1)) := by rfl

/-- Pointwise 1D B-spline tight-frame reconstruction identity:
$W^T (W u)(i) = u(i)$ for every $i \in \mathbb{Z}/m\mathbb{Z}$. -/
@[simp] theorem framelet1DSynthesis_framelet1D_apply {m : ℕ}
    (u : ZMod m → ℝ) (i : ZMod m) : framelet1DSynthesis (fun a ↦ framelet1D a u) i = u i := by
  simp only [framelet1DSynthesis_def, framelet1D_def, sub_add_cancel, add_sub_cancel_right]
  rw [Fin.sum_univ_three]
  simp only [bSplineFilter_zero, bSplineFilter_one, bSplineFilter_two,
    bSplineH0_zero, bSplineH0_one, bSplineH0_two, bSplineH1_zero, bSplineH1_one, bSplineH1_two,
    bSplineH2_zero, bSplineH2_one, bSplineH2_two]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (1 / 16 : ℝ) * (2 * u i - u (i - 1 - 1) - u (i + 1 + 1)) * hsq

/-- Exact 1D B-spline tight-frame reconstruction theorem: $W^T W u = u$. -/
@[simp] theorem framelet1DSynthesis_framelet1D {m : ℕ} (u : ZMod m → ℝ) :
    framelet1DSynthesis (fun a ↦ framelet1D a u) = u := by
  ext i; exact framelet1DSynthesis_framelet1D_apply u i

/-- Adjoint duality between `framelet1D` and `framelet1DSynthesis`:
$\sum_{a=0}^2 \sum_{i} (W_a u)(i)\, w_a(i) = \sum_{i} u(i)\, (W^T w)(i)$. -/
theorem sum_framelet1D_mul_eq_sum_mul_framelet1DSynthesis {m : ℕ} [NeZero m]
    (u : ZMod m → ℝ) (w : Fin 3 → ZMod m → ℝ) :
    ∑ a : Fin 3, ∑ i : ZMod m, framelet1D a u i * w a i =
      ∑ i : ZMod m, u i * framelet1DSynthesis w i := by
  have hrhs :
      ∑ i : ZMod m, u i * framelet1DSynthesis w i =
        ∑ a : Fin 3, ∑ i : ZMod m,
          u i * (bSplineFilter a 0 * w a (i - 1) + bSplineFilter a 1 * w a i +
            bSplineFilter a 2 * w a (i + 1)) := by
    simp only [framelet1DSynthesis_def, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  simp only [framelet1D_def, add_mul, mul_add, Finset.sum_add_distrib]
  have h1 :
      ∑ i : ZMod m, bSplineFilter a 0 * u (i + 1) * w a i =
        ∑ i : ZMod m, u i * (bSplineFilter a 0 * w a (i - 1)) := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ (fun i ↦ ?_)
    change bSplineFilter a 0 * u (i + 1) * w a i =
      u (i + 1) * (bSplineFilter a 0 * w a (i + 1 - 1))
    rw [add_sub_cancel_right]; ring
  have h2 :
      ∑ i : ZMod m, bSplineFilter a 1 * u i * w a i =
        ∑ i : ZMod m, u i * (bSplineFilter a 1 * w a i) :=
    Finset.sum_congr rfl (fun i _ ↦ by ring)
  have h3 :
      ∑ i : ZMod m, bSplineFilter a 2 * u (i - 1) * w a i =
        ∑ i : ZMod m, u i * (bSplineFilter a 2 * w a (i + 1)) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod m)) _ _ (fun i ↦ ?_)
    change bSplineFilter a 2 * u (i - 1) * w a i =
      u (i - 1) * (bSplineFilter a 2 * w a (i - 1 + 1))
    rw [sub_add_cancel]; ring
  rw [h1, h2, h3]

/-- One-dimensional Parseval identity for `framelet1D`:
$\sum_{a=0}^2 \sum_{i} (W_a u)(i)\, (W_a v)(i) = \sum_{i} u(i)\, v(i)$. -/
theorem sum_framelet1D_mul_framelet1D {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) :
    ∑ a : Fin 3, ∑ i : ZMod m, framelet1D a u i * framelet1D a v i = ∑ i : ZMod m, u i * v i := by
  rw [sum_framelet1D_mul_eq_sum_mul_framelet1DSynthesis, framelet1DSynthesis_framelet1D]

/-- Two-dimensional 9-subband B-spline framelet analysis operator $W_{a, b}$
($ab = (a, b) \in \mathrm{Fin}\, 3 \times \mathrm{Fin}\, 3$), applying `framelet1D ab.1` along rows
and `framelet1D ab.2` along columns. -/
noncomputable def framelet2D {m n : ℕ}
    (ab : Fin 3 × Fin 3) (u : Image2D m n) : Image2D m n :=
  fun p ↦ framelet1D ab.1 (fun i ↦ framelet1D ab.2 (fun j ↦ u (i, j)) p.2) p.1

/-- Definitional expansion of `framelet2D`. -/
theorem framelet2D_def {m n : ℕ} (ab : Fin 3 × Fin 3) (u : Image2D m n) :
    framelet2D ab u =
      fun p ↦ framelet1D ab.1 (fun i ↦ framelet1D ab.2 (fun j ↦ u (i, j)) p.2) p.1 := by rfl

/-- Pointwise evaluation of `framelet2D`. -/
@[simp, grind =] theorem framelet2D_apply {m n : ℕ}
    (ab : Fin 3 × Fin 3) (u : Image2D m n) (p : ZMod m × ZMod n) :
    framelet2D ab u p =
      framelet1D ab.1 (fun i ↦ framelet1D ab.2 (fun j ↦ u (i, j)) p.2) p.1 := by rfl

/-- Row and column 1D B-spline framelet operators commute on a 2D image. -/
theorem framelet2D_comm_axes {m n : ℕ}
    (ab : Fin 3 × Fin 3) (u : Image2D m n) (p : ZMod m × ZMod n) :
    framelet2D ab u p = framelet1D ab.2 (fun j ↦ framelet1D ab.1 (fun i ↦ u (i, j)) p.1) p.2 := by
  simp only [framelet2D_apply, framelet1D_def]; ring

/-- Additivity of `framelet2D`. -/
theorem framelet2D_add {m n : ℕ} (ab : Fin 3 × Fin 3) (u v : Image2D m n) :
    framelet2D ab (u + v) = framelet2D ab u + framelet2D ab v := by
  ext p; simp only [framelet2D_apply, framelet1D_def, Pi.add_apply]; ring

/-- Scalar homogeneity of `framelet2D`. -/
theorem framelet2D_smul {m n : ℕ}
    (ab : Fin 3 × Fin 3) (c : ℝ) (u : Image2D m n) :
    framelet2D ab (c • u) = c • framelet2D ab u := by
  ext p; simp only [framelet2D_apply, framelet1D_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Zero preservation of `framelet2D`. -/
@[simp, grind =] theorem framelet2D_zero {m n : ℕ} (ab : Fin 3 × Fin 3) :
    framelet2D ab (0 : Image2D m n) = 0 := by ext p; simp [framelet2D_apply, framelet1D_def]

/-- Two-dimensional 9-subband B-spline framelet synthesis (adjoint) operator $W^T$. -/
noncomputable def framelet2DSynthesis {m n : ℕ}
    (w : Fin 3 × Fin 3 → Image2D m n) : Image2D m n :=
  fun p ↦ framelet1DSynthesis (fun a i ↦ framelet1DSynthesis (fun b j ↦ w (a, b) (i, j)) p.2) p.1

/-- Definitional expansion of `framelet2DSynthesis`. -/
theorem framelet2DSynthesis_def {m n : ℕ} (w : Fin 3 × Fin 3 → Image2D m n) :
    framelet2DSynthesis w =
      fun p ↦ framelet1DSynthesis
        (fun a i ↦ framelet1DSynthesis (fun b j ↦ w (a, b) (i, j)) p.2) p.1 := by rfl

/-- Pointwise evaluation of `framelet2DSynthesis`. -/
@[simp, grind =] theorem framelet2DSynthesis_apply {m n : ℕ}
    (w : Fin 3 × Fin 3 → Image2D m n) (p : ZMod m × ZMod n) :
    framelet2DSynthesis w p =
      framelet1DSynthesis
        (fun a i ↦ framelet1DSynthesis (fun b j ↦ w (a, b) (i, j)) p.2) p.1 := by rfl

/-- Row and column 1D synthesis operators commute on a 9-subband family. -/
theorem framelet2DSynthesis_comm_axes {m n : ℕ}
    (w : Fin 3 × Fin 3 → Image2D m n) (p : ZMod m × ZMod n) :
    framelet2DSynthesis w p =
      framelet1DSynthesis
        (fun b j ↦ framelet1DSynthesis (fun a i ↦ w (a, b) (i, j)) p.1) p.2 := by
  simp only [framelet2DSynthesis_apply, framelet1DSynthesis_def, Fin.sum_univ_three]; ring

/-- Exact 2D 9-subband B-spline tight-frame reconstruction theorem:
$W^T (W u) = u$ for every 2D periodic image $u$. -/
@[simp] theorem framelet2DSynthesis_framelet2D {m n : ℕ} (u : Image2D m n) :
    framelet2DSynthesis (fun ab ↦ framelet2D ab u) = u := by
  ext ⟨p₁, p₂⟩
  rw [framelet2DSynthesis_apply]
  have hinner :
      (fun a i ↦ framelet1DSynthesis (fun b j ↦ framelet2D (a, b) u (i, j)) p₂) =
        (fun a ↦ framelet1D a (fun i ↦ u (i, p₂))) := by
    ext a i
    have hcomm :
        (fun b j ↦ framelet2D (a, b) u (i, j)) =
          (fun b ↦ framelet1D b (fun j ↦ framelet1D a (fun i' ↦ u (i', j)) i)) := by
      ext b j; exact framelet2D_comm_axes (a, b) u (i, j)
    rw [hcomm, framelet1DSynthesis_framelet1D_apply]
  rw [hinner, framelet1DSynthesis_framelet1D_apply]

/-- Adjoint duality between `framelet2D` and `framelet2DSynthesis`:
$\sum_{ab} \langle W_{ab} u, w_{ab} \rangle = \langle u, W^T w \rangle$. -/
theorem sum_inner2D_framelet2D_eq_inner2D_framelet2DSynthesis {m n : ℕ} [NeZero m] [NeZero n]
    (u : Image2D m n) (w : Fin 3 × Fin 3 → Image2D m n) :
    ∑ ab : Fin 3 × Fin 3, inner2D (framelet2D ab u) (w ab) = inner2D u (framelet2DSynthesis w) := by
  rw [Fintype.sum_prod_type]
  have hstep1 (a b : Fin 3) :
      inner2D (framelet2D (a, b) u) (w (a, b)) =
        ∑ j : ZMod n, ∑ i : ZMod m,
          framelet1D a (fun i' ↦ framelet1D b (fun j' ↦ u (i', j')) j) i * w (a, b) (i, j) := by
    rw [inner2D_def, Fintype.sum_prod_type_right]; rfl
  simp only [hstep1]
  have hstep2 (b : Fin 3) :
      ∑ a : Fin 3, ∑ j : ZMod n, ∑ i : ZMod m,
          framelet1D a (fun i' ↦ framelet1D b (fun j' ↦ u (i', j')) j) i * w (a, b) (i, j) =
        ∑ i : ZMod m, ∑ j : ZMod n,
          framelet1D b (fun j' ↦ u (i, j')) j *
            framelet1DSynthesis (fun a i' ↦ w (a, b) (i', j)) i := by
    rw [Finset.sum_comm]
    have hinner (j : ZMod n) :
        ∑ a : Fin 3, ∑ i : ZMod m,
            framelet1D a (fun i' ↦ framelet1D b (fun j' ↦ u (i', j')) j) i * w (a, b) (i, j) =
          ∑ i : ZMod m,
            framelet1D b (fun j' ↦ u (i, j')) j *
              framelet1DSynthesis (fun a i' ↦ w (a, b) (i', j)) i :=
      sum_framelet1D_mul_eq_sum_mul_framelet1DSynthesis
        (fun i' ↦ framelet1D b (fun j' ↦ u (i', j')) j)
        (fun a i' ↦ w (a, b) (i', j))
    simp only [hinner]
    exact Finset.sum_comm
  rw [Finset.sum_comm]
  simp only [hstep2]
  rw [Finset.sum_comm]
  have hstep3 (i : ZMod m) :
      ∑ b : Fin 3, ∑ j : ZMod n,
          framelet1D b (fun j' ↦ u (i, j')) j *
            framelet1DSynthesis (fun a i' ↦ w (a, b) (i', j)) i =
        ∑ j : ZMod n, u (i, j) * framelet2DSynthesis w (i, j) := by
    rw [sum_framelet1D_mul_eq_sum_mul_framelet1DSynthesis
      (fun j' ↦ u (i, j'))
      (fun b j' ↦ framelet1DSynthesis (fun a i' ↦ w (a, b) (i', j')) i)]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [framelet2DSynthesis_comm_axes]
  simp only [hstep3]
  rw [inner2D_def, Fintype.sum_prod_type]

/-- Two-dimensional 9-subband Parseval energy identity for `framelet2D`:
$\sum_{ab \in \mathrm{Fin}\,3 \times \mathrm{Fin}\,3} \langle W_{ab} u, W_{ab} v \rangle =
\langle u, v \rangle$. -/
theorem sum_inner2D_framelet2D {m n : ℕ} [NeZero m] [NeZero n] (u v : Image2D m n) :
    ∑ ab : Fin 3 × Fin 3, inner2D (framelet2D ab u) (framelet2D ab v) = inner2D u v := by
  rw [sum_inner2D_framelet2D_eq_inner2D_framelet2DSynthesis, framelet2DSynthesis_framelet2D]

/-- The 2D 9-subband B-spline framelet analysis operator commutes with 2D spatial convolution:
$W_{ab}(k \circledast u) = k \circledast (W_{ab} u)$. -/
theorem framelet2D_conv2D {m n : ℕ} [NeZero m] [NeZero n]
    (ab : Fin 3 × Fin 3) (k u : Image2D m n) :
    framelet2D ab (conv2D k u) = conv2D k (framelet2D ab u) := by
  ext ⟨p₁, p₂⟩
  simp only [framelet2D_apply, framelet1D_def, conv2D_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ⟨q₁, q₂⟩ _ ↦ ?_)
  have hi1 : p₁ + 1 - q₁ = p₁ - q₁ + 1 := by abel
  have hi2 : p₁ - 1 - q₁ = p₁ - q₁ - 1 := by abel
  have hj1 : p₂ + 1 - q₂ = p₂ - q₂ + 1 := by abel
  have hj2 : p₂ - 1 - q₂ = p₂ - q₂ - 1 := by abel
  rw [hi1, hi2, hj1, hj2]; ring

/-! #### Discrete Grünwald–Letnikov Fractional Gradient -/

/-- The $l$-th Grünwald–Letnikov fractional binomial weight of order $\alpha \in \mathbb{R}$:
$w_l^{(\alpha)} = \frac{(-1)^l \Gamma(\alpha + 1)}{\Gamma(l + 1)\Gamma(\alpha - l + 1)}$. -/
noncomputable def glCoeff (α : ℝ) (l : ℕ) : ℝ :=
  (-1 : ℝ) ^ l * Real.Gamma (α + 1) / (Real.Gamma ((l : ℝ) + 1) * Real.Gamma (α - (l : ℝ) + 1))

/-- Definitional expansion of `glCoeff`. -/
theorem glCoeff_def (α : ℝ) (l : ℕ) :
    glCoeff α l =
      (-1 : ℝ) ^ l * Real.Gamma (α + 1) /
        (Real.Gamma ((l : ℝ) + 1) * Real.Gamma (α - (l : ℝ) + 1)) := by rfl

/-- Connection between `glCoeff` and `Real.gammaChoose`:
$w_l^{(\alpha)} = (-1)^l \binom{\alpha}{l}_\Gamma$. -/
theorem glCoeff_eq_neg_one_pow_mul_gammaChoose (α : ℝ) (l : ℕ) :
    glCoeff α l = (-1 : ℝ) ^ l * Real.gammaChoose α (l : ℝ) := by
  rw [glCoeff_def, Real.gammaChoose_def, mul_div_assoc]

/-- For $\alpha > -1$, the leading Grünwald–Letnikov coefficient $w_0^{(\alpha)}$ equals $1$. -/
@[simp, grind =] theorem glCoeff_zero {α : ℝ} (hα : -1 < α) : glCoeff α 0 = 1 := by
  rw [glCoeff_eq_neg_one_pow_mul_gammaChoose, pow_zero, Nat.cast_zero,
    Real.gammaChoose_zero_right_of_lt hα, mul_one]

/-- For $\alpha \ge 0$, the first Grünwald–Letnikov coefficient $w_1^{(\alpha)}$ equals
$-\alpha$. -/
@[simp, grind =] theorem glCoeff_one {α : ℝ} (hα : 0 ≤ α) : glCoeff α 1 = -α := by
  rw [glCoeff_eq_neg_one_pow_mul_gammaChoose, pow_one, Nat.cast_one,
    Real.gammaChoose_one_right_of_nonneg hα, neg_one_mul]

/-- For non-negative integer order $\alpha = n \in \mathbb{N}$,
$w_l^{(n)} = (-1)^l \binom{n}{l}$. -/
theorem glCoeff_natCast (n l : ℕ) : glCoeff (n : ℝ) l = (-1 : ℝ) ^ l * (n.choose l : ℝ) := by
  rw [glCoeff_eq_neg_one_pow_mul_gammaChoose, Real.gammaChoose_natCast]

/-- Discrete horizontal Grünwald–Letnikov fractional derivative $\nabla_h^\alpha u$ of memory
length $L$: $\nabla_h^\alpha u(i, j) = \sum_{l=0}^{L-1} w_l^{(\alpha)}\, u(i - l, j)$. -/
noncomputable def glDerivH {m n : ℕ}
    (α : ℝ) (L : ℕ) (u : Image2D m n) : Image2D m n :=
  fun p ↦ ∑ l ∈ Finset.range L, glCoeff α l * u (p.1 - (l : ZMod m), p.2)

/-- Definitional expansion of `glDerivH`. -/
theorem glDerivH_def {m n : ℕ} (α : ℝ) (L : ℕ) (u : Image2D m n) :
    glDerivH α L u =
      fun p ↦ ∑ l ∈ Finset.range L, glCoeff α l * u (p.1 - (l : ZMod m), p.2) := by rfl

/-- Pointwise evaluation of `glDerivH`. -/
@[simp, grind =] theorem glDerivH_apply {m n : ℕ}
    (α : ℝ) (L : ℕ) (u : Image2D m n) (p : ZMod m × ZMod n) :
    glDerivH α L u p = ∑ l ∈ Finset.range L, glCoeff α l * u (p.1 - (l : ZMod m), p.2) := by rfl

/-- Discrete vertical Grünwald–Letnikov fractional derivative $\nabla_v^\alpha u$ of memory
length $L$: $\nabla_v^\alpha u(i, j) = \sum_{l=0}^{L-1} w_l^{(\alpha)}\, u(i, j - l)$. -/
noncomputable def glDerivV {m n : ℕ}
    (α : ℝ) (L : ℕ) (u : Image2D m n) : Image2D m n :=
  fun p ↦ ∑ l ∈ Finset.range L, glCoeff α l * u (p.1, p.2 - (l : ZMod n))

/-- Definitional expansion of `glDerivV`. -/
theorem glDerivV_def {m n : ℕ} (α : ℝ) (L : ℕ) (u : Image2D m n) :
    glDerivV α L u =
      fun p ↦ ∑ l ∈ Finset.range L, glCoeff α l * u (p.1, p.2 - (l : ZMod n)) := by rfl

/-- Pointwise evaluation of `glDerivV`. -/
@[simp, grind =] theorem glDerivV_apply {m n : ℕ}
    (α : ℝ) (L : ℕ) (u : Image2D m n) (p : ZMod m × ZMod n) :
    glDerivV α L u p = ∑ l ∈ Finset.range L, glCoeff α l * u (p.1, p.2 - (l : ZMod n)) := by rfl

/-- Discrete Grünwald–Letnikov fractional gradient
$\nabla^\alpha u = (\nabla_h^\alpha u, \nabla_v^\alpha u)$. -/
noncomputable def glGrad {m n : ℕ}
    (α : ℝ) (L : ℕ) (u : Image2D m n) : Image2D m n × Image2D m n :=
  (glDerivH α L u, glDerivV α L u)

/-- Definitional expansion of `glGrad`. -/
theorem glGrad_def {m n : ℕ} (α : ℝ) (L : ℕ) (u : Image2D m n) :
    glGrad α L u = (glDerivH α L u, glDerivV α L u) := by rfl

/-- First component of `glGrad`. -/
@[simp, grind =] theorem glGrad_fst {m n : ℕ}
    (α : ℝ) (L : ℕ) (u : Image2D m n) : (glGrad α L u).1 = glDerivH α L u := by rfl

/-- Second component of `glGrad`. -/
@[simp, grind =] theorem glGrad_snd {m n : ℕ}
    (α : ℝ) (L : ℕ) (u : Image2D m n) : (glGrad α L u).2 = glDerivV α L u := by rfl

/-- Additivity of `glDerivH`. -/
theorem glDerivH_add {m n : ℕ} (α : ℝ) (L : ℕ) (u v : Image2D m n) :
    glDerivH α L (u + v) = glDerivH α L u + glDerivH α L v := by
  ext p; simp only [glDerivH_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `glDerivH`. -/
theorem glDerivH_smul {m n : ℕ} (α : ℝ) (L : ℕ) (c : ℝ) (u : Image2D m n) :
    glDerivH α L (c • u) = c • glDerivH α L u := by
  ext p; simp only [glDerivH_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]

/-- Additivity of `glDerivV`. -/
theorem glDerivV_add {m n : ℕ} (α : ℝ) (L : ℕ) (u v : Image2D m n) :
    glDerivV α L (u + v) = glDerivV α L u + glDerivV α L v := by
  ext p; simp only [glDerivV_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `glDerivV`. -/
theorem glDerivV_smul {m n : ℕ} (α : ℝ) (L : ℕ) (c : ℝ) (u : Image2D m n) :
    glDerivV α L (c • u) = c • glDerivV α L u := by
  ext p; simp only [glDerivV_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]

/-- Horizontal Grünwald–Letnikov fractional derivative commutes with 2D spatial convolution:
$\nabla_h^\alpha (k \circledast u) = k \circledast (\nabla_h^\alpha u)$. -/
theorem glDerivH_conv2D {m n : ℕ} [NeZero m] [NeZero n]
    (α : ℝ) (L : ℕ) (k u : Image2D m n) :
    glDerivH α L (conv2D k u) = conv2D k (glDerivH α L u) := by
  ext ⟨p₁, p₂⟩
  simp only [glDerivH_apply, conv2D_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ⟨q₁, q₂⟩ _ ↦ Finset.sum_congr rfl (fun l _ ↦ ?_))
  rw [sub_right_comm p₁ (l : ZMod m) q₁]; ring

/-- Vertical Grünwald–Letnikov fractional derivative commutes with 2D spatial convolution:
$\nabla_v^\alpha (k \circledast u) = k \circledast (\nabla_v^\alpha u)$. -/
theorem glDerivV_conv2D {m n : ℕ} [NeZero m] [NeZero n]
    (α : ℝ) (L : ℕ) (k u : Image2D m n) :
    glDerivV α L (conv2D k u) = conv2D k (glDerivV α L u) := by
  ext ⟨p₁, p₂⟩
  simp only [glDerivV_apply, conv2D_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ⟨q₁, q₂⟩ _ ↦ Finset.sum_congr rfl (fun l _ ↦ ?_))
  rw [sub_right_comm p₂ (l : ZMod n) q₂]; ring

/-- At order $\alpha = 1$ and memory length $L = 2$, `glDerivH` recovers the classical backward
horizontal difference $\nabla_h^1 u(i, j) = u(i, j) - u(i - 1, j)$. -/
theorem glDerivH_one_two {m n : ℕ} (u : Image2D m n) (p : ZMod m × ZMod n) :
    glDerivH 1 2 u p = u p - u (p.1 - 1, p.2) := by
  rw [glDerivH_apply, Finset.sum_range_succ, Finset.sum_range_one,
    glCoeff_zero (by norm_num), glCoeff_one (by norm_num)]
  simp only [Nat.cast_zero, sub_zero, Prod.mk.eta, one_mul, Nat.cast_one, neg_one_mul]; ring

/-- At order $\alpha = 1$ and memory length $L = 2$, `glDerivV` recovers the classical backward
vertical difference $\nabla_v^1 u(i, j) = u(i, j) - u(i, j - 1)$. -/
theorem glDerivV_one_two {m n : ℕ} (u : Image2D m n) (p : ZMod m × ZMod n) :
    glDerivV 1 2 u p = u p - u (p.1, p.2 - 1) := by
  rw [glDerivV_apply, Finset.sum_range_succ, Finset.sum_range_one,
    glCoeff_zero (by norm_num), glCoeff_one (by norm_num)]
  simp only [Nat.cast_zero, sub_zero, Prod.mk.eta, one_mul, Nat.cast_one, neg_one_mul]; ring

/-! ### Section 2.2: Framelet Patch-Wise Minimal Pixels (FPMP) and Framelet Dark Channel (FDC) -/

/-- Multi-channel 2D 9-subband B-spline framelet analysis operator $W_{ab} I$, applying
`framelet2D ab` independently to each color channel $c \in C$. -/
noncomputable def framelet2DColor {m n : ℕ} {C : Type*}
    (ab : Fin 3 × Fin 3) (I : ColorImage2D m n C) : ColorImage2D m n C :=
  fun p c ↦ framelet2D ab (fun q ↦ I q c) p

/-- Definitional expansion of `framelet2DColor`. -/
theorem framelet2DColor_def {m n : ℕ} {C : Type*}
    (ab : Fin 3 × Fin 3) (I : ColorImage2D m n C) :
    framelet2DColor ab I = fun p c ↦ framelet2D ab (fun q ↦ I q c) p := by rfl

/-- Pointwise evaluation of `framelet2DColor`. -/
@[simp, grind =] theorem framelet2DColor_apply {m n : ℕ} {C : Type*}
    (ab : Fin 3 × Fin 3) (I : ColorImage2D m n C) (p : ZMod m × ZMod n) (c : C) :
    framelet2DColor ab I p c = framelet2D ab (fun q ↦ I q c) p := by rfl

/-- Multi-channel framelet transform commutes with channelwise 2D circular convolution:
$W_{ab}(k \circledast I)(p, c) = (k \circledast W_{ab} I)(p, c)$. -/
theorem framelet2DColor_conv2DColor {m n : ℕ} {C : Type*} [NeZero m] [NeZero n]
    (ab : Fin 3 × Fin 3) (k : Image2D m n) (I : ColorImage2D m n C) :
    framelet2DColor ab (conv2DColor k I) = conv2DColor k (framelet2DColor ab I) := by
  ext p c
  simp only [framelet2DColor_apply, conv2DColor_apply]
  exact congr_fun (framelet2D_conv2D ab k (fun q ↦ I q c)) p

/-- The minimal pixel across all color channels $c \in C$ of subband $W_{ab} I$ at pixel $p$. -/
noncomputable def channelMinFramelet {m n : ℕ} {C : Type*}
    [Fintype C] [Nonempty C]
    (ab : Fin 3 × Fin 3) (I : ColorImage2D m n C) (p : ZMod m × ZMod n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun c ↦ framelet2DColor ab I p c)

/-- Definitional expansion of `channelMinFramelet`. -/
theorem channelMinFramelet_def {m n : ℕ} {C : Type*}
    [Fintype C] [Nonempty C]
    (ab : Fin 3 × Fin 3) (I : ColorImage2D m n C) (p : ZMod m × ZMod n) :
    channelMinFramelet ab I p =
      Finset.univ.inf' Finset.univ_nonempty (fun c ↦ framelet2DColor ab I p c) := by rfl

/-- `channelMinFramelet` bounds every channel coefficient from below. -/
theorem channelMinFramelet_le {m n : ℕ} {C : Type*}
    [Fintype C] [Nonempty C]
    (ab : Fin 3 × Fin 3) (I : ColorImage2D m n C) (p : ZMod m × ZMod n) (c : C) :
    channelMinFramelet ab I p ≤ framelet2DColor ab I p c :=
  Finset.inf'_le _ (Finset.mem_univ c)

/-- A lower bound on all channels at pixel $p$ is a lower bound on `channelMinFramelet`. -/
theorem le_channelMinFramelet_iff {m n : ℕ} {C : Type*}
    [Fintype C] [Nonempty C]
    {b : ℝ} {ab : Fin 3 × Fin 3} {I : ColorImage2D m n C} {p : ZMod m × ZMod n} :
    b ≤ channelMinFramelet ab I p ↔ ∀ c : C, b ≤ framelet2DColor ab I p c := by
  rw [channelMinFramelet_def, Finset.le_inf'_iff]; simp

/-- The local minimal pixel over a nonempty spatial patch $\Omega$ and all channels $c \in C$
on framelet subband $ab$: $\min_{p \in \Omega} \min_{c \in C} (W_{ab} I)(p, c)$. -/
noncomputable def patchMinSubband {m n : ℕ} {C : Type*}
    [Fintype C] [Nonempty C] (Ω : Finset (ZMod m × ZMod n)) (hΩ : Ω.Nonempty)
    (ab : Fin 3 × Fin 3) (I : ColorImage2D m n C) : ℝ :=
  Ω.inf' hΩ (fun p ↦ Finset.univ.inf' Finset.univ_nonempty (fun c ↦ framelet2DColor ab I p c))

/-- Definitional expansion of `patchMinSubband`. -/
theorem patchMinSubband_def {m n : ℕ} {C : Type*}
    [Fintype C] [Nonempty C] (Ω : Finset (ZMod m × ZMod n)) (hΩ : Ω.Nonempty)
    (ab : Fin 3 × Fin 3) (I : ColorImage2D m n C) :
    patchMinSubband Ω hΩ ab I =
      Ω.inf' hΩ
        (fun p ↦ Finset.univ.inf' Finset.univ_nonempty (fun c ↦ framelet2DColor ab I p c)) := by
  rfl

/-- `patchMinSubband` expressed as the patch minimum of `channelMinFramelet`. -/
theorem patchMinSubband_eq_inf'_channelMinFramelet {m n : ℕ} {C : Type*}
    [Fintype C] [Nonempty C] (Ω : Finset (ZMod m × ZMod n)) (hΩ : Ω.Nonempty)
    (ab : Fin 3 × Fin 3) (I : ColorImage2D m n C) :
    patchMinSubband Ω hΩ ab I = Ω.inf' hΩ (channelMinFramelet ab I) := by rfl

/-- `patchMinSubband` is at most the channel minimum at any pixel $p \in \Omega$. -/
theorem patchMinSubband_le_channelMinFramelet {m n : ℕ} {C : Type*}
    [Fintype C] [Nonempty C] {Ω : Finset (ZMod m × ZMod n)} (hΩ : Ω.Nonempty)
    (ab : Fin 3 × Fin 3) (I : ColorImage2D m n C) {p : ZMod m × ZMod n} (hp : p ∈ Ω) :
    patchMinSubband Ω hΩ ab I ≤ channelMinFramelet ab I p :=
  Finset.inf'_le _ hp

/-- `patchMinSubband` is at most $(W_{ab} I)(p, c)$ for every $p \in \Omega$ and $c \in C$. -/
theorem patchMinSubband_le {m n : ℕ} {C : Type*}
    [Fintype C] [Nonempty C] {Ω : Finset (ZMod m × ZMod n)} (hΩ : Ω.Nonempty)
    (ab : Fin 3 × Fin 3) (I : ColorImage2D m n C) {p : ZMod m × ZMod n} (hp : p ∈ Ω) (c : C) :
    patchMinSubband Ω hΩ ab I ≤ framelet2DColor ab I p c :=
  (patchMinSubband_le_channelMinFramelet hΩ ab I hp).trans (channelMinFramelet_le ab I p c)

/-- Characterization of lower bounds on `patchMinSubband`. -/
theorem le_patchMinSubband_iff {m n : ℕ} {C : Type*}
    [Fintype C] [Nonempty C] {b : ℝ} {Ω : Finset (ZMod m × ZMod n)} {hΩ : Ω.Nonempty}
    {ab : Fin 3 × Fin 3} {I : ColorImage2D m n C} :
    b ≤ patchMinSubband Ω hΩ ab I ↔ ∀ p ∈ Ω, ∀ c : C, b ≤ framelet2DColor ab I p c := by
  rw [patchMinSubband_eq_inf'_channelMinFramelet, Finset.le_inf'_iff]
  simp only [le_channelMinFramelet_iff]

/-- Framelet Patch-Wise Minimal Pixels (FPMP) $P_w(I)(ab, i)$ over an indexed family of
nonempty patches $\Omega$:
$P_w(I)(ab, i) = \min_{p \in \Omega_i} \min_{c \in C} (W_{ab} I)(p, c)$. -/
noncomputable def fpmp {m n : ℕ} {C ι : Type*} [Fintype C] [Nonempty C]
    (Ω : ι → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (I : ColorImage2D m n C) (ab : Fin 3 × Fin 3) (i : ι) : ℝ :=
  patchMinSubband (Ω i) (hΩ i) ab I

/-- Definitional expansion of `fpmp`. -/
theorem fpmp_def {m n : ℕ} {C ι : Type*} [Fintype C] [Nonempty C]
    (Ω : ι → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (I : ColorImage2D m n C) (ab : Fin 3 × Fin 3) (i : ι) :
    fpmp Ω hΩ I ab i = patchMinSubband (Ω i) (hΩ i) ab I := by rfl

/-- Pointwise evaluation of `fpmp`. -/
@[simp, grind =] theorem fpmp_apply {m n : ℕ} {C ι : Type*}
    [Fintype C] [Nonempty C] (Ω : ι → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (I : ColorImage2D m n C) (ab : Fin 3 × Fin 3) (i : ι) :
    fpmp Ω hΩ I ab i =
      (Ω i).inf' (hΩ i)
        (fun p ↦ Finset.univ.inf' Finset.univ_nonempty (fun c ↦ framelet2DColor ab I p c)) := by
  rfl

/-- Number of nonoverlapping $r \times r$ patches covering an $m \times n$ image:
$\varpi = \lceil m / r \rceil \cdot \lceil n / r \rceil$. -/
def fpmpPatchCount (m n r : ℕ) : ℕ := ((m + r - 1) / r) * ((n + r - 1) / r)

/-- Total vector dimension of the FPMP across all $9$ B-spline framelet subbands:
$9 \varpi = 9 \lceil m / r \rceil \lceil n / r \rceil$. -/
def fpmpTotalDim (m n r : ℕ) : ℕ := Fintype.card (Fin 3 × Fin 3) * fpmpPatchCount m n r

/-- The total FPMP dimension equals $9 \cdot \mathrm{fpmpPatchCount}(m, n, r)$. -/
@[simp, grind =] theorem fpmpTotalDim_eq (m n r : ℕ) :
    fpmpTotalDim m n r = 9 * fpmpPatchCount m n r := by simp [fpmpTotalDim]

/-- Framelet Dark Channel (FDC) $D_w(I)(ab, p)$ over a family of pixel-centered patches $\Omega$:
$D_w(I)(ab, p) = \min_{q \in \Omega_p} \min_{c \in C} (W_{ab} I)(q, c)$. -/
noncomputable def fdc {m n : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    (Ω : ZMod m × ZMod n → Finset (ZMod m × ZMod n)) (hΩ : ∀ p, (Ω p).Nonempty)
    (I : ColorImage2D m n C) (ab : Fin 3 × Fin 3) (p : ZMod m × ZMod n) : ℝ :=
  patchMinSubband (Ω p) (hΩ p) ab I

/-- Definitional expansion of `fdc`. -/
theorem fdc_def {m n : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    (Ω : ZMod m × ZMod n → Finset (ZMod m × ZMod n)) (hΩ : ∀ p, (Ω p).Nonempty)
    (I : ColorImage2D m n C) (ab : Fin 3 × Fin 3) (p : ZMod m × ZMod n) :
    fdc Ω hΩ I ab p = patchMinSubband (Ω p) (hΩ p) ab I := by rfl

/-- Pointwise evaluation of `fdc`. -/
@[simp, grind =] theorem fdc_apply {m n : ℕ} {C : Type*}
    [Fintype C] [Nonempty C]
    (Ω : ZMod m × ZMod n → Finset (ZMod m × ZMod n)) (hΩ : ∀ p, (Ω p).Nonempty)
    (I : ColorImage2D m n C) (ab : Fin 3 × Fin 3) (p : ZMod m × ZMod n) :
    fdc Ω hΩ I ab p =
      (Ω p).inf' (hΩ p)
        (fun q ↦ Finset.univ.inf' Finset.univ_nonempty (fun c ↦ framelet2DColor ab I q c)) := by
  rfl

/-- Total index cardinality of the Framelet Dark Channel across all $9$ subbands and $m \times n$
spatial locations equals $(3m)(3n) = 9mn$ ($D_w(I) \in \mathbb{R}^{3m \times 3n}$). -/
theorem fdcTotalDim_eq (m n : ℕ) [NeZero m] [NeZero n] :
    Fintype.card ((Fin 3 × Fin 3) × (ZMod m × ZMod n)) = (3 * m) * (3 * n) := by
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]; ring

/-! #### Normalized PSF Kernels, Repaired Monotonicity Theorems, and Halo Counterexamples -/

/-- A point spread function (PSF) $k$ is normalized and non-negative if $k(q) \ge 0$ for all $q$
and $\sum_q k(q) = 1$. -/
def IsNormalizedPSF {m n : ℕ} [NeZero m] [NeZero n] (k : Image2D m n) : Prop :=
  (∀ q, 0 ≤ k q) ∧ ∑ q : ZMod m × ZMod n, k q = 1

/-- Definitional expansion of `IsNormalizedPSF`. -/
theorem IsNormalizedPSF_def {m n : ℕ} [NeZero m] [NeZero n] (k : Image2D m n) :
    IsNormalizedPSF k ↔ (∀ q, 0 ≤ k q) ∧ ∑ q : ZMod m × ZMod n, k q = 1 := Iff.rfl

/-- The delta kernel `delta2D` is a normalized non-negative PSF. -/
theorem isNormalizedPSF_delta2D {m n : ℕ} [NeZero m] [NeZero n] :
    IsNormalizedPSF (delta2D : Image2D m n) := by
  refine ⟨fun q ↦ ?_, ?_⟩
  · simp only [delta2D_apply]; split_ifs <;> norm_num
  · simp [delta2D_apply]

/-- Convex-combination lower bound for 2D convolution with a normalized non-negative PSF:
if $u(p - q) \ge b$ for every $q$ with $k(q) \ne 0$, then $(k \circledast u)(p) \ge b$. -/
theorem le_conv2D_of_isNormalizedPSF {m n : ℕ} [NeZero m] [NeZero n]
    {k u : Image2D m n} (hk : IsNormalizedPSF k) {p : ZMod m × ZMod n} {b : ℝ}
    (hb : ∀ q : ZMod m × ZMod n, k q ≠ 0 → b ≤ u (p.1 - q.1, p.2 - q.2)) :
    b ≤ conv2D k u p := by
  calc
    b = b * 1 := (mul_one b).symm
    _ = b * ∑ q : ZMod m × ZMod n, k q := by rw [hk.2]
    _ = ∑ q : ZMod m × ZMod n, k q * b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun q _ ↦ mul_comm b (k q))
    _ ≤ ∑ q : ZMod m × ZMod n, k q * u (p.1 - q.1, p.2 - q.2) := by
          refine Finset.sum_le_sum (fun q _ ↦ ?_)
          by_cases hkq : k q = 0
          · simp [hkq]
          · exact mul_le_mul_of_nonneg_left (hb q hkq) (hk.1 q)
    _ = conv2D k u p := by rfl

/-- Repaired local patch minimal pixel monotonicity under blurring:
for a normalized non-negative PSF $k$, if every shifted pixel $(p_1 - q_1, p_2 - q_2)$ contributing
to $\Omega$ ($p \in \Omega$, $k(q) \ne 0$) has channel-minimum framelet value at least the patch
minimum $\mathrm{patchMinSubband}(\Omega, I)$, then blurring with $k$ does not decrease the patch
minimum. -/
theorem patchMinSubband_conv2DColor_ge_of_halo_le {m n : ℕ} {C : Type*} [NeZero m] [NeZero n]
    [Fintype C] [Nonempty C] {k : Image2D m n} (hk : IsNormalizedPSF k)
    (Ω : Finset (ZMod m × ZMod n)) (hΩ : Ω.Nonempty)
    (ab : Fin 3 × Fin 3) (I : ColorImage2D m n C)
    (hhalo : ∀ p ∈ Ω, ∀ q : ZMod m × ZMod n, k q ≠ 0 →
      patchMinSubband Ω hΩ ab I ≤ channelMinFramelet ab I (p.1 - q.1, p.2 - q.2)) :
    patchMinSubband Ω hΩ ab I ≤ patchMinSubband Ω hΩ ab (conv2DColor k I) := by
  rw [le_patchMinSubband_iff]
  intro p hp c
  rw [framelet2DColor_conv2DColor, conv2DColor_apply]
  refine le_conv2D_of_isNormalizedPSF hk (fun q hkq ↦ ?_)
  exact (hhalo p hp q hkq).trans (channelMinFramelet_le ab I (p.1 - q.1, p.2 - q.2) c)

/-- Repaired FPMP monotonicity under blurring:
if a patch $\Omega_i$ attains the minimum of its PSF-halo neighborhood (so no smaller framelet
value from outside $\Omega_i$ blurs across $\partial \Omega_i$), then
$P_w(k \circledast I)(ab, i) \ge P_w(I)(ab, i)$. -/
theorem fpmp_conv2DColor_ge_of_halo_le {m n : ℕ} {C ι : Type*} [NeZero m] [NeZero n]
    [Fintype C] [Nonempty C] {k : Image2D m n} (hk : IsNormalizedPSF k)
    (Ω : ι → Finset (ZMod m × ZMod n)) (hΩ : ∀ i, (Ω i).Nonempty)
    (I : ColorImage2D m n C) (ab : Fin 3 × Fin 3) (i : ι)
    (hhalo : ∀ p ∈ Ω i, ∀ q : ZMod m × ZMod n, k q ≠ 0 →
      fpmp Ω hΩ I ab i ≤ channelMinFramelet ab I (p.1 - q.1, p.2 - q.2)) :
    fpmp Ω hΩ I ab i ≤ fpmp Ω hΩ (conv2DColor k I) ab i :=
  patchMinSubband_conv2DColor_ge_of_halo_le hk (Ω i) (hΩ i) ab I hhalo

/-- Repaired FDC monotonicity under blurring:
if a pixel-centered patch $\Omega_p$ attains the minimum of its PSF-halo neighborhood, then
$D_w(k \circledast I)(ab, p) \ge D_w(I)(ab, p)$. -/
theorem fdc_conv2DColor_ge_of_halo_le {m n : ℕ} {C : Type*} [NeZero m] [NeZero n]
    [Fintype C] [Nonempty C] {k : Image2D m n} (hk : IsNormalizedPSF k)
    (Ω : ZMod m × ZMod n → Finset (ZMod m × ZMod n)) (hΩ : ∀ p, (Ω p).Nonempty)
    (I : ColorImage2D m n C) (ab : Fin 3 × Fin 3) (p : ZMod m × ZMod n)
    (hhalo : ∀ p' ∈ Ω p, ∀ q : ZMod m × ZMod n, k q ≠ 0 →
      fdc Ω hΩ I ab p ≤ channelMinFramelet ab I (p'.1 - q.1, p'.2 - q.2)) :
    fdc Ω hΩ I ab p ≤ fdc Ω hΩ (conv2DColor k I) ab p :=
  patchMinSubband_conv2DColor_ge_of_halo_le hk (Ω p) (hΩ p) ab I hhalo

/-- Unconditional padded-patch FPMP lower bound: if $\Omega_i \subseteq \Omega_i^+$ where
$\Omega_i^+$ contains $(p_1 - q_1, p_2 - q_2)$ for all $p \in \Omega_i$ and
$q \in \mathrm{supp}(k)$, then $P_w^{\Omega}(k \circledast I)(ab, i) \ge P_w^{\Omega^+}(I)(ab, i)$
holds unconditionally. -/
theorem fpmp_conv2DColor_ge_padded {m n : ℕ} {C ι : Type*} [NeZero m] [NeZero n]
    [Fintype C] [Nonempty C] {k : Image2D m n} (hk : IsNormalizedPSF k)
    (Ω Ωpad : ι → Finset (ZMod m × ZMod n))
    (hΩ : ∀ i, (Ω i).Nonempty) (hΩpad : ∀ i, (Ωpad i).Nonempty)
    (I : ColorImage2D m n C) (ab : Fin 3 × Fin 3) (i : ι)
    (hpad : ∀ p ∈ Ω i, ∀ q : ZMod m × ZMod n, k q ≠ 0 → (p.1 - q.1, p.2 - q.2) ∈ Ωpad i) :
    fpmp Ωpad hΩpad I ab i ≤ fpmp Ω hΩ (conv2DColor k I) ab i := by
  rw [fpmp_def Ω, le_patchMinSubband_iff]
  intro p hp c
  rw [framelet2DColor_conv2DColor, conv2DColor_apply]
  refine le_conv2D_of_isNormalizedPSF hk (fun q hkq ↦ ?_)
  exact patchMinSubband_le (hΩpad i) ab I (hpad p hp q hkq) c

/-- Unconditional padded-patch FDC lower bound: if $\Omega_p^+$ contains $(p'_1 - q_1, p'_2 - q_2)$
for all $p' \in \Omega_p$ and $q \in \mathrm{supp}(k)$, then
$D_w^{\Omega}(k \circledast I)(ab, p) \ge D_w^{\Omega^+}(I)(ab, p)$ holds unconditionally. -/
theorem fdc_conv2DColor_ge_padded {m n : ℕ} {C : Type*} [NeZero m] [NeZero n]
    [Fintype C] [Nonempty C] {k : Image2D m n} (hk : IsNormalizedPSF k)
    (Ω Ωpad : ZMod m × ZMod n → Finset (ZMod m × ZMod n))
    (hΩ : ∀ p, (Ω p).Nonempty) (hΩpad : ∀ p, (Ωpad p).Nonempty)
    (I : ColorImage2D m n C) (ab : Fin 3 × Fin 3) (p : ZMod m × ZMod n)
    (hpad : ∀ p' ∈ Ω p, ∀ q : ZMod m × ZMod n, k q ≠ 0 → (p'.1 - q.1, p'.2 - q.2) ∈ Ωpad p) :
    fdc Ωpad hΩpad I ab p ≤ fdc Ω hΩ (conv2DColor k I) ab p := by
  rw [fdc_def Ω, le_patchMinSubband_iff]
  intro p' hp' c
  rw [framelet2DColor_conv2DColor, conv2DColor_apply]
  refine le_conv2D_of_isNormalizedPSF hk (fun q hkq ↦ ?_)
  exact patchMinSubband_le (hΩpad p) ab I (hpad p' hp' q hkq) c

/-! #### Concrete $4 \times 4$ RGB Boundary-Halo Counterexamples -/

/-- A concrete non-negative $4 \times 4$ RGB clear image $I \ge 0$ used to witness boundary-halo
violation of unpadded FPMP and FDC monotonicity: $I(p, c) = 0$ on the column $p_1 = 2$ and $4$
on columns $p_1 \in \{0, 1, 3\}$. -/
private def haloCounterexampleImage : ColorImage2D 4 4 RGBChannel :=
  fun p _ ↦ if p.1 = 2 then 0 else 4

/-- Every pixel of `haloCounterexampleImage` is non-negative. -/
private theorem haloCounterexampleImage_nonneg (p : ZMod 4 × ZMod 4) (c : RGBChannel) :
    0 ≤ haloCounterexampleImage p c := by
  simp only [haloCounterexampleImage]; split_ifs <;> norm_num

/-- A concrete 2-tap horizontal averaging PSF kernel on
$\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$:
$k(0, 0) = 1/2$, $k(2, 0) = 1/2$, and $k(q) = 0$ elsewhere. -/
private noncomputable def haloCounterexamplePSF : Image2D 4 4 :=
  fun q ↦ (if q = (0, 0) then 1 / 2 else 0) + (if q = (2, 0) then 1 / 2 else 0)

/-- `haloCounterexamplePSF` is a normalized non-negative PSF. -/
private theorem isNormalizedPSF_haloCounterexamplePSF :
    IsNormalizedPSF haloCounterexamplePSF := by
  refine ⟨fun q ↦ ?_, ?_⟩
  · simp only [haloCounterexamplePSF]
    refine add_nonneg ?_ ?_ <;> (split_ifs <;> norm_num)
  · simp only [haloCounterexamplePSF, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    norm_num

/-- On `haloCounterexampleImage`, the low-pass subband $W_{(0,0)} I$ at any pixel $(0, j)$ in
column $0$ equals $4$. -/
private theorem framelet2DColor_haloCounterexampleImage_zero
    (j : ZMod 4) (c : RGBChannel) :
    framelet2DColor (0, 0) haloCounterexampleImage (0, j) c = 4 := by
  simp only [framelet2DColor_apply, framelet2D_apply, framelet1D_def,
    bSplineFilter_zero, bSplineH0_zero, bSplineH0_one, bSplineH0_two,
    haloCounterexampleImage]
  have h01 : ((0 : ZMod 4) + 1 = 2) ↔ False := by decide
  have h00 : ((0 : ZMod 4) = 2) ↔ False := by decide
  have h03 : ((0 : ZMod 4) - 1 = 2) ↔ False := by decide
  simp only [h01, h00, h03, ↓reduceIte]; norm_num

/-- On `haloCounterexampleImage`, the low-pass subband $W_{(0,0)} I$ at $(2, 0)$ equals $2$. -/
private theorem framelet2DColor_haloCounterexampleImage_two_zero (c : RGBChannel) :
    framelet2DColor (0, 0) haloCounterexampleImage (2, 0) c = 2 := by
  simp only [framelet2DColor_apply, framelet2D_apply, framelet1D_def,
    bSplineFilter_zero, bSplineH0_zero, bSplineH0_one, bSplineH0_two,
    haloCounterexampleImage]
  have h21 : ((2 : ZMod 4) + 1 = 2) ↔ False := by decide
  have h23 : ((2 : ZMod 4) - 1 = 2) ↔ False := by decide
  simp only [h21, h23, ↓reduceIte]; norm_num

/-- After blurring `haloCounterexampleImage` by `haloCounterexamplePSF`, the low-pass subband
$W_{(0,0)} (k \circledast I)$ at $(0, 0)$ drops from $4$ to $3$. -/
private theorem framelet2DColor_conv2DColor_haloCounterexample_zero_zero (c : RGBChannel) :
    framelet2DColor (0, 0)
      (conv2DColor haloCounterexamplePSF haloCounterexampleImage) (0, 0) c = 3 := by
  rw [framelet2DColor_conv2DColor, conv2DColor_apply, conv2D_apply]
  simp only [haloCounterexamplePSF, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_zero]
  have h2 : ((0 : ZMod 4) - 2) = (2 : ZMod 4) := by decide
  rw [h2, framelet2DColor_haloCounterexampleImage_zero,
    framelet2DColor_haloCounterexampleImage_two_zero]
  norm_num

/-- A concrete 2-pixel patch $\Omega_0 = \{(0, 0), (0, 1)\}$ in column $0$ of the $4 \times 4$
torus. -/
private def haloCounterexamplePatch : Finset (ZMod 4 × ZMod 4) := {(0, 0), (0, 1)}

private theorem haloCounterexamplePatch_nonempty : haloCounterexamplePatch.Nonempty := by
  simp [haloCounterexamplePatch]

/-- Counterexample to the unpadded statement of FPMP blur monotonicity: there exist a
non-negative $4 \times 4$ RGB image $I \ge 0$, a normalized non-negative PSF $k$, and a family of
nonempty patches $\Omega$ such that $P_w(k \circledast I)((0, 0), i) < P_w(I)((0, 0), i)$. -/
theorem exists_fpmp_conv2DColor_lt :
    ∃ (I : ColorImage2D 4 4 RGBChannel) (k : Image2D 4 4)
      (Ω : Unit → Finset (ZMod 4 × ZMod 4)) (hΩ : ∀ i, (Ω i).Nonempty),
      (∀ p c, 0 ≤ I p c) ∧
      IsNormalizedPSF k ∧
      fpmp Ω hΩ (conv2DColor k I) (0, 0) () < fpmp Ω hΩ I (0, 0) () := by
  refine ⟨haloCounterexampleImage, haloCounterexamplePSF,
    fun _ ↦ haloCounterexamplePatch, fun _ ↦ haloCounterexamplePatch_nonempty,
    haloCounterexampleImage_nonneg, isNormalizedPSF_haloCounterexamplePSF, ?_⟩
  have hclear :
      4 ≤ fpmp (fun _ : Unit ↦ haloCounterexamplePatch)
        (fun _ ↦ haloCounterexamplePatch_nonempty) haloCounterexampleImage (0, 0) () := by
    rw [fpmp_def, le_patchMinSubband_iff]
    intro p hp c
    simp only [haloCounterexamplePatch, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> rw [framelet2DColor_haloCounterexampleImage_zero]
  have hblur :
      fpmp (fun _ : Unit ↦ haloCounterexamplePatch)
        (fun _ ↦ haloCounterexamplePatch_nonempty)
        (conv2DColor haloCounterexamplePSF haloCounterexampleImage) (0, 0) () ≤ 3 := by
    have hmem : ((0 : ZMod 4), (0 : ZMod 4)) ∈ haloCounterexamplePatch := by
      simp [haloCounterexamplePatch]
    have hle :=
      patchMinSubband_le haloCounterexamplePatch_nonempty (0, 0)
        (conv2DColor haloCounterexamplePSF haloCounterexampleImage) hmem (0 : RGBChannel)
    rw [framelet2DColor_conv2DColor_haloCounterexample_zero_zero] at hle
    exact hle
  linarith

/-- Counterexample to the unpadded statement of FDC blur monotonicity: there exist a
non-negative $4 \times 4$ RGB image $I \ge 0$, a normalized non-negative PSF $k$, and a family of
pixel-centered patches $\Omega_p$ (with $p \in \Omega_p$ for every $p$) such that
$D_w(k \circledast I)((0, 0), (0, 0)) < D_w(I)((0, 0), (0, 0))$. -/
theorem exists_fdc_conv2DColor_lt :
    ∃ (I : ColorImage2D 4 4 RGBChannel) (k : Image2D 4 4)
      (Ω : ZMod 4 × ZMod 4 → Finset (ZMod 4 × ZMod 4)) (hΩ : ∀ p, (Ω p).Nonempty),
      (∀ p, p ∈ Ω p) ∧
      (∀ p c, 0 ≤ I p c) ∧
      IsNormalizedPSF k ∧
      fdc Ω hΩ (conv2DColor k I) (0, 0) (0, 0) < fdc Ω hΩ I (0, 0) (0, 0) := by
  let Ω : ZMod 4 × ZMod 4 → Finset (ZMod 4 × ZMod 4) := fun p ↦ {(p.1, p.2), (p.1, p.2 + 1)}
  have hΩ : ∀ p, (Ω p).Nonempty := fun p ↦ by simp [Ω]
  refine ⟨haloCounterexampleImage, haloCounterexamplePSF, Ω, hΩ, fun p ↦ by simp [Ω],
    haloCounterexampleImage_nonneg, isNormalizedPSF_haloCounterexamplePSF, ?_⟩
  have hclear : 4 ≤ fdc Ω hΩ haloCounterexampleImage (0, 0) (0, 0) := by
    rw [fdc_def, le_patchMinSubband_iff]
    intro p hp c
    simp only [Ω, zero_add, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> rw [framelet2DColor_haloCounterexampleImage_zero]
  have hblur :
      fdc Ω hΩ (conv2DColor haloCounterexamplePSF haloCounterexampleImage) (0, 0) (0, 0) ≤ 3 := by
    have hmem : ((0 : ZMod 4), (0 : ZMod 4)) ∈ Ω (0, 0) := by simp [Ω]
    have hle :=
      patchMinSubband_le (hΩ (0, 0)) (0, 0)
        (conv2DColor haloCounterexamplePSF haloCounterexampleImage) hmem (0 : RGBChannel)
    rw [framelet2DColor_conv2DColor_haloCounterexample_zero_zero] at hle
    exact hle
  linarith

end Papers.arxiv_2206_05283

end
