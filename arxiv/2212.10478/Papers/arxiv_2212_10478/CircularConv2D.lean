module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Xuan, Kris T. Delaney, Hector D.
   Ceniceros, Glenn H. Fredrickson, "Machine Learning and Polymer Self-Consistent Field Theory
   in Two Spatial Dimensions", arXiv:2212.10478 (v1), https://arxiv.org/abs/2212.10478, DOI:
   https://doi.org/10.1063/5.0142608. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin

import Mathlib.Tactic.Abel

/-!
# Circular-Padded 2D Convolution, Pooling Layers, and Translation Equivariance

This module formalizes the two-dimensional periodic grid operators and translation-equivariance
lemmas of Xuan, Delaney, Ceniceros, and Fredrickson (`arXiv:2212.10478v1`, Section 3.1):

1. **2D periodic grids, feature maps, and spatial translations**: `Grid2D H W = Matrix (Fin H)
   (Fin W) ℝ`, `FeatureMap2D`, `shiftGrid2D` (defined via the canonical `Matrix.circShift2D`
   action on `Fin H × Fin W → ℝ`), and `shiftFeatureMap2D`, together with their additive
   group-action laws on `Fin H × Fin W` (`[NeZero H] [NeZero W]`).
2. **Circular padding and sliding-window neighborhoods**: `circPadSize` (`p(k) = k / 2`, matching
   `(k - 1) / 2` for odd `k` and `k / 2` for even `k`), `circPatch`, and the patch-shift
   commutation theorem `circPatch_shiftGrid2D`.
3. **CNN building blocks and Lemma 1**: circular-padded 2D convolution
   (`Conv2dCircLayer.eval`), circular-padded average pooling (`avgPool2dCirc`), circular-padded
   max pooling (`maxPool2dCirc`), elementwise activation (`actFeatureMap2D`), global average
   pooling (`globalAvgPool2D`), and global max pooling (`globalMaxPool2D`), proving translation
   equivariance for the first four operators and translation invariance for the last two with
   full `[NeZero H]`, `[NeZero W]`, and `[NeZero kSize]` denominator guards.
4. **Zero-padding contrast and Figure 3 benchmarks**: `conv2dZeroSingle`, a formal counterexample
   `zeroPad_not_shiftEquivariant` showing zero-padded convolution fails translation equivariance,
   and numerical verification on the `6 × 6` grid benchmark of Figure 3 (`89` vs. `9`).

## Main declarations

- `Papers.arxiv_2212_10478.Grid2D`, `Papers.arxiv_2212_10478.FeatureMap2D`
- `Papers.arxiv_2212_10478.shiftGrid2D`, `Papers.arxiv_2212_10478.shiftFeatureMap2D`
- `Papers.arxiv_2212_10478.circPadSize`, `Papers.arxiv_2212_10478.circPatch`,
  `Papers.arxiv_2212_10478.circPatch_shiftGrid2D`
- `Papers.arxiv_2212_10478.Conv2dCircLayer`, `Papers.arxiv_2212_10478.Conv2dCircLayer.eval`,
  `Papers.arxiv_2212_10478.avgPool2dCirc`, `Papers.arxiv_2212_10478.maxPool2dCirc`,
  `Papers.arxiv_2212_10478.actFeatureMap2D`, `Papers.arxiv_2212_10478.globalAvgPool2D`,
  `Papers.arxiv_2212_10478.globalMaxPool2D`
- `Papers.arxiv_2212_10478.lemma_blocks`
- `Papers.arxiv_2212_10478.zeroPad_not_shiftEquivariant`,
  `Papers.arxiv_2212_10478.circConv_fig3b_example`

## Source correspondence

From `XDCF2020_v3.tex` (`arXiv:2212.10478v1`, Section 3.1,
):

- Section 3.1, Eq. (4) (line 239) & padding definition (lines 245–246): `shiftGrid2D`,
  `shiftFeatureMap2D`, `circPadSize`, `circPadSize_of_odd`, `circPadSize_of_even`, `circPatch`,
  `Conv2dCircLayer.eval`, `avgPool2dCirc`, `maxPool2dCirc`, `actFeatureMap2D`,
  `globalAvgPool2D`, `globalMaxPool2D`.
- Lemma 1 (, lines 268–275): `Conv2dCircLayer.eval_shiftFeatureMap2D`,
  `avgPool2dCirc_shiftFeatureMap2D`, `maxPool2dCirc_shiftFeatureMap2D`,
  `actFeatureMap2D_shiftFeatureMap2D`, `globalAvgPool2D_shiftFeatureMap2D`,
  `globalMaxPool2D_shiftFeatureMap2D`, `lemma_blocks`.
- Figure 3 (, , lines 247–266): `conv2dZeroSingle`,
  `zeroPad_not_shiftEquivariant`, `circConv_fig3b_example`.

## Formalization notes

None in this module (see `## Formalization Notes` in `Papers/arxiv_2212_10478/README.md` for the
cell-area formula in Section 3).
-/

public section

namespace Papers.arxiv_2212_10478

/-! ### 2D Periodic Grids, Feature Maps, and Spatial Translations -/

section GridAndShift

/-- A single-channel real-valued field discretized as an `H × W` real matrix. -/
abbrev Grid2D (H W : ℕ) : Type :=
  Matrix (Fin H) (Fin W) ℝ

/-- A multi-channel 2D feature map with `C` channels on an `H × W` periodic grid. -/
abbrev FeatureMap2D (C H W : ℕ) : Type :=
  Fin C → Grid2D H W

/-- Periodic spatial translation `𝒯_s` on `Grid2D H W = Matrix (Fin H) (Fin W) ℝ` induced by
the canonical 2D circular shift `Matrix.circShift2D` on `Fin H × Fin W → ℝ`. -/
def shiftGrid2D {H W : ℕ} (s : Fin H × Fin W) (X : Grid2D H W) : Grid2D H W :=
  Matrix.of fun r c ↦ Matrix.circShift2D s (Function.uncurry X) (r, c)

lemma shiftGrid2D_def {H W : ℕ} (s : Fin H × Fin W) (X : Grid2D H W) :
    shiftGrid2D s X = Matrix.of fun r c ↦ Matrix.circShift2D s (Function.uncurry X) (r, c) := by
  rfl

/-- Uncurrying `shiftGrid2D s X` coincides identically with `Matrix.circShift2D s`. -/
theorem uncurry_shiftGrid2D {H W : ℕ} (s : Fin H × Fin W) (X : Grid2D H W) :
    Function.uncurry (shiftGrid2D s X) = Matrix.circShift2D s (Function.uncurry X) := by
  ext ⟨r, c⟩
  rfl

@[simp]
lemma shiftGrid2D_apply {H W : ℕ} (s : Fin H × Fin W) (X : Grid2D H W)
    (r : Fin H) (c : Fin W) :
    shiftGrid2D s X r c = X (r - s.1) (c - s.2) := by
  simp [shiftGrid2D_def, Matrix.circShift2D_apply, Function.uncurry]

@[simp]
lemma shiftGrid2D_zero {H W : ℕ} [NeZero H] [NeZero W] (X : Grid2D H W) :
    shiftGrid2D (0 : Fin H × Fin W) X = X := by
  ext r c
  simp

@[simp]
lemma shiftGrid2D_add {H W : ℕ} [NeZero H] [NeZero W] (s t : Fin H × Fin W) (X : Grid2D H W) :
    shiftGrid2D (s + t) X = shiftGrid2D s (shiftGrid2D t X) := by
  ext r c
  simp [sub_sub]

@[simp]
lemma shiftGrid2D_neg_shiftGrid2D {H W : ℕ} [NeZero H] [NeZero W] (s : Fin H × Fin W)
    (X : Grid2D H W) :
    shiftGrid2D (-s) (shiftGrid2D s X) = X := by
  rw [← shiftGrid2D_add, neg_add_cancel, shiftGrid2D_zero]

lemma shiftGrid2D_injective {H W : ℕ} [NeZero H] [NeZero W] (s : Fin H × Fin W) :
    Function.Injective (shiftGrid2D s (H := H) (W := W)) := by
  intro X Y h
  have h' := congrArg (shiftGrid2D (-s)) h
  simpa using h'

/-- Channelwise periodic spatial translation `𝒯_s` on a `C`-channel `H × W` feature map. -/
def shiftFeatureMap2D {C H W : ℕ} (s : Fin H × Fin W)
    (X : FeatureMap2D C H W) : FeatureMap2D C H W :=
  fun ch ↦ shiftGrid2D s (X ch)

lemma shiftFeatureMap2D_def {C H W : ℕ} (s : Fin H × Fin W)
    (X : FeatureMap2D C H W) :
    shiftFeatureMap2D s X = fun ch ↦ shiftGrid2D s (X ch) := by
  rfl

@[simp]
lemma shiftFeatureMap2D_apply_channel {C H W : ℕ} (s : Fin H × Fin W)
    (X : FeatureMap2D C H W) (ch : Fin C) :
    shiftFeatureMap2D s X ch = shiftGrid2D s (X ch) := by
  rfl

lemma shiftFeatureMap2D_apply {C H W : ℕ} (s : Fin H × Fin W)
    (X : FeatureMap2D C H W) (ch : Fin C) (r : Fin H) (c : Fin W) :
    shiftFeatureMap2D s X ch r c = X ch (r - s.1) (c - s.2) := by
  simp

@[simp]
lemma shiftFeatureMap2D_zero {C H W : ℕ} [NeZero H] [NeZero W] (X : FeatureMap2D C H W) :
    shiftFeatureMap2D (0 : Fin H × Fin W) X = X := by
  ext ch r c
  simp

@[simp]
lemma shiftFeatureMap2D_add {C H W : ℕ} [NeZero H] [NeZero W] (s t : Fin H × Fin W)
    (X : FeatureMap2D C H W) :
    shiftFeatureMap2D (s + t) X = shiftFeatureMap2D s (shiftFeatureMap2D t X) := by
  ext ch r c
  simp [sub_sub]

@[simp]
lemma shiftFeatureMap2D_neg_shiftFeatureMap2D {C H W : ℕ} [NeZero H] [NeZero W]
    (s : Fin H × Fin W) (X : FeatureMap2D C H W) :
    shiftFeatureMap2D (-s) (shiftFeatureMap2D s X) = X := by
  rw [← shiftFeatureMap2D_add, neg_add_cancel, shiftFeatureMap2D_zero]

lemma shiftFeatureMap2D_injective {C H W : ℕ} [NeZero H] [NeZero W] (s : Fin H × Fin W) :
    Function.Injective (shiftFeatureMap2D s (C := C) (H := H) (W := W)) := by
  intro X Y h
  have h' := congrArg (shiftFeatureMap2D (-s)) h
  simpa using h'

end GridAndShift

/-! ### Circular Padding and Sliding-Window Patches -/

section CircularPatch

/-- Circular padding radius `p(k) = k / 2` for a kernel of size `k`, matching `(k - 1) / 2`
for odd `k` and `k / 2` for even `k`. -/
def circPadSize (k : ℕ) : ℕ :=
  k / 2

lemma circPadSize_def (k : ℕ) : circPadSize k = k / 2 := by
  rfl

lemma circPadSize_of_odd {k : ℕ} (hk : Odd k) : circPadSize k = (k - 1) / 2 := by
  rcases hk with ⟨m, rfl⟩
  simp only [circPadSize]
  omega

lemma circPadSize_of_even {k : ℕ} (hk : Even k) : circPadSize k = k / 2 := by
  rcases hk with ⟨m, rfl⟩
  rfl

/-- Circularly-padded `kSize × kSize` neighborhood patch centered at grid coordinate `(r, c)`. -/
def circPatch {H W : ℕ} [NeZero H] [NeZero W] (kSize : ℕ)
    (X : Grid2D H W) (r : Fin H) (c : Fin W) : Fin kSize → Fin kSize → ℝ :=
  fun u v ↦
    X (r + Fin.ofNat H u.val - Fin.ofNat H (circPadSize kSize))
      (c + Fin.ofNat W v.val - Fin.ofNat W (circPadSize kSize))

lemma circPatch_def {H W : ℕ} [NeZero H] [NeZero W] (kSize : ℕ)
    (X : Grid2D H W) (r : Fin H) (c : Fin W) :
    circPatch kSize X r c = fun u v ↦
      X (r + Fin.ofNat H u.val - Fin.ofNat H (circPadSize kSize))
        (c + Fin.ofNat W v.val - Fin.ofNat W (circPadSize kSize)) := by
  rfl

@[simp]
lemma circPatch_apply {H W : ℕ} [NeZero H] [NeZero W] (kSize : ℕ)
    (X : Grid2D H W) (r : Fin H) (c : Fin W) (u v : Fin kSize) :
    circPatch kSize X r c u v =
      X (r + Fin.ofNat H u.val - Fin.ofNat H (circPadSize kSize))
        (c + Fin.ofNat W v.val - Fin.ofNat W (circPadSize kSize)) := by
  rfl

/-- Shifting a 2D periodic grid by `s` shifts every circularly-padded `kSize × kSize` patch
by `s` without altering its entries. -/
theorem circPatch_shiftGrid2D {H W : ℕ} [NeZero H] [NeZero W] (kSize : ℕ)
    (s : Fin H × Fin W) (X : Grid2D H W) (r : Fin H) (c : Fin W) :
    circPatch kSize (shiftGrid2D s X) r c = circPatch kSize X (r - s.1) (c - s.2) := by
  ext u v
  simp only [circPatch_apply, shiftGrid2D_apply]
  congr 1 <;> abel

end CircularPatch

/-! ### Circular-Padded Convolution, Pooling, Activation, and Global Pooling Layers -/

section LayerOperators

/-- A 2D convolutional layer with `inChannels` input channels, `outChannels` output channels,
and `kSize × kSize` filter bank `weight` and bias vector `bias`. -/
@[ext]
structure Conv2dCircLayer (inChannels outChannels kSize : ℕ) where
  /-- Convolutional filter bank `W[cout, cin, u, v]`. -/
  weight : Fin outChannels → Fin inChannels → Fin kSize → Fin kSize → ℝ
  /-- Per-output-channel bias `b[cout]`. -/
  bias : Fin outChannels → ℝ

namespace Conv2dCircLayer

/-- Stride-1 circular-padded 2D convolution `Conv^c_{k,1,p(k)}`. -/
def eval {inChannels outChannels kSize H W : ℕ} [NeZero H] [NeZero W]
    (L : Conv2dCircLayer inChannels outChannels kSize) (X : FeatureMap2D inChannels H W) :
    FeatureMap2D outChannels H W :=
  fun cout ↦ Matrix.of fun r c ↦
    L.bias cout +
      ∑ cin : Fin inChannels, ∑ u : Fin kSize, ∑ v : Fin kSize,
        L.weight cout cin u v * circPatch kSize (X cin) r c u v

lemma eval_def {inChannels outChannels kSize H W : ℕ} [NeZero H] [NeZero W]
    (L : Conv2dCircLayer inChannels outChannels kSize) (X : FeatureMap2D inChannels H W) :
    L.eval X = fun cout ↦ Matrix.of fun r c ↦
      L.bias cout +
        ∑ cin : Fin inChannels, ∑ u : Fin kSize, ∑ v : Fin kSize,
          L.weight cout cin u v * circPatch kSize (X cin) r c u v := by
  rfl

@[simp]
lemma eval_apply {inChannels outChannels kSize H W : ℕ} [NeZero H] [NeZero W]
    (L : Conv2dCircLayer inChannels outChannels kSize) (X : FeatureMap2D inChannels H W)
    (cout : Fin outChannels) (r : Fin H) (c : Fin W) :
    L.eval X cout r c =
      L.bias cout +
        ∑ cin : Fin inChannels, ∑ u : Fin kSize, ∑ v : Fin kSize,
          L.weight cout cin u v * circPatch kSize (X cin) r c u v := by
  rfl

/-- `Conv^c_{k,1,p(k)}` commutes with periodic spatial translation `𝒯_s` (Lemma 1). -/
theorem eval_shiftFeatureMap2D {inChannels outChannels kSize H W : ℕ}
    [NeZero H] [NeZero W]
    (L : Conv2dCircLayer inChannels outChannels kSize)
    (s : Fin H × Fin W) (X : FeatureMap2D inChannels H W) :
    L.eval (shiftFeatureMap2D s X) = shiftFeatureMap2D s (L.eval X) := by
  ext cout r c
  simp only [eval_apply, shiftFeatureMap2D_apply_channel, shiftGrid2D_apply, circPatch_shiftGrid2D]

end Conv2dCircLayer

/-- Positive natural denominator `(n : ℝ)` strictly guarded by `[NeZero n]`. -/
def posDenom (n : ℕ) [NeZero n] : ℝ :=
  if h : n = 0 then False.elim ((NeZero.ne n) h) else (n : ℝ)

@[simp]
lemma posDenom_eq (n : ℕ) [NeZero n] : posDenom n = (n : ℝ) := by
  simp [posDenom, NeZero.ne n]

/-- Stride-1 circular-padded average pooling layer `AvgP^c_{k,1,p(k)}` with positive kernel
width `kSize ≠ 0` (guarding division by `kSize * kSize > 0`). -/
noncomputable def avgPool2dCirc {C H W : ℕ} [NeZero H] [NeZero W] (kSize : ℕ) [NeZero kSize]
    (X : FeatureMap2D C H W) : FeatureMap2D C H W :=
  fun ch ↦ Matrix.of fun r c ↦
    (1 / (posDenom kSize * posDenom kSize)) *
      ∑ u : Fin kSize, ∑ v : Fin kSize, circPatch kSize (X ch) r c u v

lemma avgPool2dCirc_def {C H W : ℕ} [NeZero H] [NeZero W] (kSize : ℕ) [NeZero kSize]
    (X : FeatureMap2D C H W) :
    avgPool2dCirc kSize X = fun ch ↦ Matrix.of fun r c ↦
      (1 / ((kSize * kSize : ℕ) : ℝ)) *
        ∑ u : Fin kSize, ∑ v : Fin kSize, circPatch kSize (X ch) r c u v := by
  ext ch r c
  simp [avgPool2dCirc]

@[simp]
lemma avgPool2dCirc_apply {C H W : ℕ} [NeZero H] [NeZero W] (kSize : ℕ) [NeZero kSize]
    (X : FeatureMap2D C H W) (ch : Fin C) (r : Fin H) (c : Fin W) :
    avgPool2dCirc kSize X ch r c =
      (1 / ((kSize * kSize : ℕ) : ℝ)) *
        ∑ u : Fin kSize, ∑ v : Fin kSize, circPatch kSize (X ch) r c u v := by
  simp [avgPool2dCirc]

/-- `AvgP^c_{k,1,p(k)}` commutes with periodic spatial translation `𝒯_s` (Lemma 1). -/
theorem avgPool2dCirc_shiftFeatureMap2D {C H W : ℕ} [NeZero H] [NeZero W]
    (kSize : ℕ) [NeZero kSize] (s : Fin H × Fin W) (X : FeatureMap2D C H W) :
    avgPool2dCirc kSize (shiftFeatureMap2D s X) = shiftFeatureMap2D s (avgPool2dCirc kSize X) := by
  ext ch r c
  simp only [avgPool2dCirc_apply, shiftFeatureMap2D_apply_channel, shiftGrid2D_apply,
    circPatch_shiftGrid2D]

/-- Stride-1 circular-padded max pooling layer `MaxP^c_{k,1,p(k)}`. -/
def maxPool2dCirc {C H W : ℕ} [NeZero H] [NeZero W] (kSize : ℕ) [NeZero kSize]
    (X : FeatureMap2D C H W) : FeatureMap2D C H W :=
  fun ch ↦ Matrix.of fun r c ↦
    Finset.univ.sup' Finset.univ_nonempty
      (fun uv : Fin kSize × Fin kSize ↦ circPatch kSize (X ch) r c uv.1 uv.2)

lemma maxPool2dCirc_def {C H W : ℕ} [NeZero H] [NeZero W] (kSize : ℕ) [NeZero kSize]
    (X : FeatureMap2D C H W) :
    maxPool2dCirc kSize X = fun ch ↦ Matrix.of fun r c ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun uv : Fin kSize × Fin kSize ↦ circPatch kSize (X ch) r c uv.1 uv.2) := by
  rfl

@[simp]
lemma maxPool2dCirc_apply {C H W : ℕ} [NeZero H] [NeZero W] (kSize : ℕ) [NeZero kSize]
    (X : FeatureMap2D C H W) (ch : Fin C) (r : Fin H) (c : Fin W) :
    maxPool2dCirc kSize X ch r c =
      Finset.univ.sup' Finset.univ_nonempty
        (fun uv : Fin kSize × Fin kSize ↦ circPatch kSize (X ch) r c uv.1 uv.2) := by
  rfl

/-- `MaxP^c_{k,1,p(k)}` commutes with periodic spatial translation `𝒯_s` (Lemma 1). -/
theorem maxPool2dCirc_shiftFeatureMap2D {C H W : ℕ} [NeZero H] [NeZero W]
    (kSize : ℕ) [NeZero kSize] (s : Fin H × Fin W) (X : FeatureMap2D C H W) :
    maxPool2dCirc kSize (shiftFeatureMap2D s X) = shiftFeatureMap2D s (maxPool2dCirc kSize X) := by
  ext ch r c
  simp only [maxPool2dCirc_apply, shiftFeatureMap2D_apply_channel, shiftGrid2D_apply,
    circPatch_shiftGrid2D]

/-- Elementwise activation layer `AcF` applied pointwise across all channels and spatial sites. -/
def actFeatureMap2D {C H W : ℕ} (σ : ℝ → ℝ) (X : FeatureMap2D C H W) : FeatureMap2D C H W :=
  fun ch ↦ Matrix.of fun r c ↦ σ (X ch r c)

lemma actFeatureMap2D_def {C H W : ℕ} (σ : ℝ → ℝ) (X : FeatureMap2D C H W) :
    actFeatureMap2D σ X = fun ch ↦ Matrix.of fun r c ↦ σ (X ch r c) := by
  rfl

@[simp]
lemma actFeatureMap2D_apply {C H W : ℕ} (σ : ℝ → ℝ) (X : FeatureMap2D C H W)
    (ch : Fin C) (r : Fin H) (c : Fin W) :
    actFeatureMap2D σ X ch r c = σ (X ch r c) := by
  rfl

/-- Elementwise activation `AcF` commutes with periodic spatial translation `𝒯_s` (Lemma 1). -/
theorem actFeatureMap2D_shiftFeatureMap2D {C H W : ℕ}
    (σ : ℝ → ℝ) (s : Fin H × Fin W) (X : FeatureMap2D C H W) :
    actFeatureMap2D σ (shiftFeatureMap2D s X) = shiftFeatureMap2D s (actFeatureMap2D σ X) := by
  ext ch r c
  simp only [actFeatureMap2D_apply, shiftFeatureMap2D_apply_channel, shiftGrid2D_apply]

/-- Channelwise global average pooling layer `GlA` on a nonempty `H × W` grid
(guarding division by `H * W > 0`). -/
noncomputable def globalAvgPool2D {C H W : ℕ} [NeZero H] [NeZero W]
    (X : FeatureMap2D C H W) : Fin C → ℝ :=
  fun ch ↦ (1 / (posDenom H * posDenom W)) * ∑ r : Fin H, ∑ c : Fin W, X ch r c

lemma globalAvgPool2D_def {C H W : ℕ} [NeZero H] [NeZero W] (X : FeatureMap2D C H W) :
    globalAvgPool2D X = fun ch ↦ (1 / ((H * W : ℕ) : ℝ)) * ∑ r : Fin H, ∑ c : Fin W, X ch r c := by
  ext ch
  simp [globalAvgPool2D]

@[simp]
lemma globalAvgPool2D_apply {C H W : ℕ} [NeZero H] [NeZero W] (X : FeatureMap2D C H W)
    (ch : Fin C) :
    globalAvgPool2D X ch = (1 / ((H * W : ℕ) : ℝ)) * ∑ r : Fin H, ∑ c : Fin W, X ch r c := by
  simp [globalAvgPool2D]

/-- Global average pooling `GlA` is invariant under periodic spatial translation `𝒯_s`
(Lemma 1). -/
theorem globalAvgPool2D_shiftFeatureMap2D {C H W : ℕ} [NeZero H] [NeZero W]
    (s : Fin H × Fin W) (X : FeatureMap2D C H W) :
    globalAvgPool2D (shiftFeatureMap2D s X) = globalAvgPool2D X := by
  ext ch
  simp only [globalAvgPool2D_apply, shiftFeatureMap2D_apply_channel, shiftGrid2D_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight s.1)
    (fun r : Fin H ↦ ∑ c : Fin W, X ch (r - s.1) (c - s.2))
    (fun r : Fin H ↦ ∑ c : Fin W, X ch r c) fun r ↦
    Fintype.sum_equiv (Equiv.subRight s.2)
      (fun c : Fin W ↦ X ch (r - s.1) (c - s.2))
      (fun c : Fin W ↦ X ch (r - s.1) c) (fun _ ↦ rfl)

/-- Channelwise global max pooling layer `GlM`. -/
def globalMaxPool2D {C H W : ℕ} [NeZero H] [NeZero W] (X : FeatureMap2D C H W) : Fin C → ℝ :=
  fun ch ↦ Finset.univ.sup' Finset.univ_nonempty (fun rc : Fin H × Fin W ↦ X ch rc.1 rc.2)

lemma globalMaxPool2D_def {C H W : ℕ} [NeZero H] [NeZero W] (X : FeatureMap2D C H W) :
    globalMaxPool2D X = fun ch ↦
      Finset.univ.sup' Finset.univ_nonempty (fun rc : Fin H × Fin W ↦ X ch rc.1 rc.2) := by
  rfl

@[simp]
lemma globalMaxPool2D_apply {C H W : ℕ} [NeZero H] [NeZero W] (X : FeatureMap2D C H W)
    (ch : Fin C) :
    globalMaxPool2D X ch =
      Finset.univ.sup' Finset.univ_nonempty (fun rc : Fin H × Fin W ↦ X ch rc.1 rc.2) := by
  rfl

/-- Global max pooling `GlM` is invariant under periodic spatial translation `𝒯_s` (Lemma 1). -/
theorem globalMaxPool2D_shiftFeatureMap2D {C H W : ℕ} [NeZero H] [NeZero W]
    (s : Fin H × Fin W) (X : FeatureMap2D C H W) :
    globalMaxPool2D (shiftFeatureMap2D s X) = globalMaxPool2D X := by
  ext ch
  simp only [globalMaxPool2D_apply, shiftFeatureMap2D_apply_channel, shiftGrid2D_apply]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun rc _ ↦ ?_
    exact Finset.le_sup' (fun p : Fin H × Fin W ↦ X ch p.1 p.2) (Finset.mem_univ (rc - s))
  · refine Finset.sup'_le _ _ fun rc _ ↦ ?_
    have hmem : (rc + s) ∈ (Finset.univ : Finset (Fin H × Fin W)) := Finset.mem_univ _
    have hle := Finset.le_sup'
      (fun p : Fin H × Fin W ↦ X ch (p.1 - s.1) (p.2 - s.2)) hmem
    have hEq : X ch ((rc + s).1 - s.1) ((rc + s).2 - s.2) = X ch rc.1 rc.2 := by
      simp [add_sub_cancel_right]
    rwa [hEq] at hle

/-- **Lemma 1**: `Conv^c_{k,1,p(k)}`, `AvgP^c_{k,1,p(k)}`,
`MaxP^c_{k,1,p(k)}`, and `AcF` all commute with periodic spatial translation `𝒯_s`, while
`GlM` and `GlA` are invariant under `𝒯_s`. -/
theorem lemma_blocks {inChannels outChannels kSize H W : ℕ}
    [NeZero H] [NeZero W] [NeZero kSize]
    (L : Conv2dCircLayer inChannels outChannels kSize) (σ : ℝ → ℝ)
    (s : Fin H × Fin W) (X : FeatureMap2D inChannels H W) :
    L.eval (shiftFeatureMap2D s X) = shiftFeatureMap2D s (L.eval X) ∧
    avgPool2dCirc kSize (shiftFeatureMap2D s X) = shiftFeatureMap2D s (avgPool2dCirc kSize X) ∧
    maxPool2dCirc kSize (shiftFeatureMap2D s X) = shiftFeatureMap2D s (maxPool2dCirc kSize X) ∧
    actFeatureMap2D σ (shiftFeatureMap2D s X) = shiftFeatureMap2D s (actFeatureMap2D σ X) ∧
    globalMaxPool2D (shiftFeatureMap2D s X) = globalMaxPool2D X ∧
    globalAvgPool2D (shiftFeatureMap2D s X) = globalAvgPool2D X :=
  ⟨L.eval_shiftFeatureMap2D s X,
   avgPool2dCirc_shiftFeatureMap2D kSize s X,
   maxPool2dCirc_shiftFeatureMap2D kSize s X,
   actFeatureMap2D_shiftFeatureMap2D σ s X,
   globalMaxPool2D_shiftFeatureMap2D s X,
   globalAvgPool2D_shiftFeatureMap2D s X⟩

end LayerOperators

/-! ### Zero-Padding Contrast and Figure 3 Benchmarks -/

section ZeroPaddingContrast

/-- Zero-padded `3 × 3` single-channel convolution with padding `1` (Figure 3a), treating entries
outside `[0, H) × [0, W)` as `0`. -/
def conv2dZeroSingle {H W : ℕ} (K : Fin 3 → Fin 3 → ℝ) (X : Grid2D H W) : Grid2D H W :=
  Matrix.of fun r c ↦
    ∑ u : Fin 3, ∑ v : Fin 3,
      K u v *
        if hr : 1 ≤ r.1 + u.1 ∧ r.1 + u.1 < H + 1 then
          if hc : 1 ≤ c.1 + v.1 ∧ c.1 + v.1 < W + 1 then
            X ⟨r.1 + u.1 - 1, by omega⟩ ⟨c.1 + v.1 - 1, by omega⟩
          else 0
        else 0

/-- **Zero padding breaks translation equivariance (Figure 3a vs. 3b)**: on a `2 × 2` grid with
a top-row `3 × 3` kernel, zero-padded convolution does not commute with periodic spatial
translation `s = (1, 0)`. -/
theorem zeroPad_not_shiftEquivariant :
    ∃ (K : Fin 3 → Fin 3 → ℝ) (s : Fin 2 × Fin 2) (X : Grid2D 2 2),
      conv2dZeroSingle K (shiftGrid2D s X) ≠ shiftGrid2D s (conv2dZeroSingle K X) := by
  let K : Fin 3 → Fin 3 → ℝ := fun u _ ↦ if u = 0 then 1 else 0
  let s : Fin 2 × Fin 2 := (1, 0)
  let X : Grid2D 2 2 := Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
  refine ⟨K, s, X, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  norm_num [conv2dZeroSingle, shiftGrid2D_apply, K, s, X, Fin.sum_univ_three] at h00

/-- **Figure 3 benchmark**: on the `6 × 6` grid
with row-major entries `1, 2, …, 36` and the `3 × 3` kernel `[[1, 0, 1], [0, 1, 0], [1, 0, 1]]`,
the top-left `(0, 0)` output is `89` under circular padding (`circPatch`) and `9` under zero
padding (`conv2dZeroSingle`). -/
theorem circConv_fig3b_example :
    let grid6 : Grid2D 6 6 := Matrix.of fun r c ↦ ((6 * r.1 + c.1 + 1 : ℕ) : ℝ)
    let kernel3 : Fin 3 → Fin 3 → ℝ :=
      fun u v ↦ if (u.1 + v.1) % 2 = 0 then 1 else 0
    (∑ u : Fin 3, ∑ v : Fin 3, kernel3 u v * circPatch 3 grid6 0 0 u v) = 89 ∧
      conv2dZeroSingle kernel3 grid6 0 0 = 9 := by
  intro grid6 kernel3
  constructor
  · norm_num [grid6, kernel3, circPatch_apply, circPadSize_def, Fin.sum_univ_three]
    exact_mod_cast (by decide :
      6 * ((-1 : Fin 6) : ℕ) + ((-1 : Fin 6) : ℕ) + 1 +
        (6 * ((-1 : Fin 6) : ℕ) + ((2 - 1 : Fin 6) : ℕ) + 1) + 1 +
        (6 * ((2 - 1 : Fin 6) : ℕ) + ((-1 : Fin 6) : ℕ) + 1 +
          (6 * ((2 - 1 : Fin 6) : ℕ) + ((2 - 1 : Fin 6) : ℕ) + 1)) = 89)
  · norm_num [grid6, kernel3, conv2dZeroSingle, Fin.sum_univ_three]

end ZeroPaddingContrast

end Papers.arxiv_2212_10478
