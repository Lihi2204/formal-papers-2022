module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Phaseless
   sampling on square-root lattices", arXiv:2209.11127, https://arxiv.org/abs/2209.11127, DOI:
   https://doi.org/10.1007/s10208-024-09640-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Ambiguity
public import Papers.arxiv_2209_11127.UniquenessSets

import PaperLib.Analysis.SeveralComplexVariables.HolomorphicIntegral
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# Holomorphic Extension of the Spectrogram and Continuum Phaseless Uniqueness

This module formalizes Section 3 (`\label{sec:3}`, "Injectivity on $\mathbb{R}^{2d}$ and analyticity
of the spectrogram") of Philipp Grohs and Lukas Liehr, *Phaseless sampling on square-root lattices*
(`arXiv:2209.11127`), establishing:
1. The unitary bridge between $L^2(\mathrm{Fin}\,d \to \mathbb{R}, \mathbb{C})$ and
   $L^2(\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d), \mathbb{C})$ and the embedding of
   $\mathcal{O}_a^b(\mathbb{C}^d)$ for $a > 0$.
2. Multivariate Schwarz reflection $F^\#(z) = \overline{F(\overline{z})}$ and the entire shifted
   tensor-product family $f_\omega(t) = f(t - \omega)\overline{f(\overline{t})}$ on $\mathbb{C}^d$.
3. The holomorphic STFT extension `stftEntire` and spectrogram extension `spectrogramEntire` on
   $\mathbb{C}^{2d}$, proving `spectrogramEntire φ f ∈ MemQuadraticEntire (2b, 2π² / a)`.
4. The Janssen--Moyal Fourier formula for $|V_g f|^2$, almost-everywhere non-vanishing of $V_\varphi
   \varphi$, and continuum spectrogram uniqueness up to global phase, with witnesses.

## Main declarations

- **Euclidean $L^2(\mathbb{R}^d)$ bridge**:
  `Papers.«arxiv-2209.11127».piToEuclideanLpEquiv`,
  `Papers.«arxiv-2209.11127».anisotropicEntireToEuclideanLp`,
  `Papers.«arxiv-2209.11127».coeFn_anisotropicEntireToEuclideanLp`,
  `Papers.«arxiv-2209.11127».anisotropicEntireToEuclideanLp_congr`,
  `Papers.«arxiv-2209.11127».injective_anisotropicEntireToEuclideanLp`,
  `Papers.«arxiv-2209.11127».dense_range_anisotropicEntireToEuclideanLp`.
- **Schwarz reflection and tensor products**:
  `Papers.«arxiv-2209.11127».schwarzReflect`,
  `Papers.«arxiv-2209.11127».differentiable_schwarzReflect`,
  `Papers.«arxiv-2209.11127».realRestriction_schwarzReflect`,
  `Papers.«arxiv-2209.11127».MemAnisotropicEntire.schwarzReflect`,
  `Papers.«arxiv-2209.11127».MemQuadraticEntire.schwarzReflect`,
  `Papers.«arxiv-2209.11127».tensorProductEntire`,
  `Papers.«arxiv-2209.11127».differentiable_tensorProductEntire_left`,
  `Papers.«arxiv-2209.11127».differentiable_tensorProductEntire_right`,
  `Papers.«arxiv-2209.11127».realRestriction_tensorProductEntire`,
  `Papers.«arxiv-2209.11127».MemAnisotropicEntire.tensorProductEntire_realToComplex`.
- **Holomorphic STFT and spectrogram**:
  `Papers.«arxiv-2209.11127».fstComplexPhase`,
  `Papers.«arxiv-2209.11127».sndComplexPhase`,
  `Papers.«arxiv-2209.11127».stftEntire`,
  `Papers.«arxiv-2209.11127».integrable_stftEntire_integrand`,
  `Papers.«arxiv-2209.11127».differentiable_stftEntire`,
  `Papers.«arxiv-2209.11127».realRestriction_stftEntire`,
  `Papers.«arxiv-2209.11127».spectrogramEntire`,
  `Papers.«arxiv-2209.11127».differentiable_spectrogramEntire`,
  `Papers.«arxiv-2209.11127».realRestriction_spectrogramEntire`,
  `Papers.«arxiv-2209.11127».eq_spectrogramEntire_of_differentiable_of_realRestriction`,
  `Papers.«arxiv-2209.11127».memQuadraticEntire_spectrogramEntire`.
- **Continuum uniqueness and witnesses**:
  `Papers.«arxiv-2209.11127».integrable_norm_stft_sq_fourier`,
  `Papers.«arxiv-2209.11127».integral_norm_stft_sq_fourier`,
  `Papers.«arxiv-2209.11127».ae_stft_self_ne_zero_of_memAnisotropicEntire`,
  `Papers.«arxiv-2209.11127».lpPhaseEquiv_of_norm_stft_eq_of_memAnisotropicEntire`,
  `Papers.«arxiv-2209.11127».norm_stft_eq_iff_lpPhaseEquiv_of_memAnisotropicEntire`,
  `Papers.«arxiv-2209.11127».memQuadraticEntire_spectrogramEntire_anisotropicGaussian`,
  `Papers.«arxiv-2209.11127».exists_ne_norm_stft_anisotropicGaussian_eq_and_lpPhaseEquiv`,
  `Papers.«arxiv-2209.11127».exists_memAnisotropicEntire_zero_norm_stft_eq_not_lpPhaseEquiv`.

## Source correspondence

In `main.tex` (Section 3, `\label{sec:3}`, lines 519–672):
- Schwarz reflection and entire tensor products (lines 539–546, 582–594, 607): `schwarzReflect`,
  `tensorProductEntire`, `MemAnisotropicEntire.tensorProductEntire_realToComplex`.
- `\label{lemma:tensor_equality}` (lines 550–552): `Gabor.Euclidean.stft_self_eq_iff_lpPhaseEquiv`.
- `\label{lma:holomorphic_integral}` (lines 556–567): `Complex.differentiable_integral_of_norm_le`.
- `\label{cor}` (lines 571–617): `integral_norm_stft_sq_fourier`,
  `ae_stft_self_ne_zero_of_memAnisotropicEntire`,
  `lpPhaseEquiv_of_norm_stft_eq_of_memAnisotropicEntire`,
  `norm_stft_eq_iff_lpPhaseEquiv_of_memAnisotropicEntire`.
- `\label{lma:stft_inclusion}` (lines 621–672): `stftEntire`, `spectrogramEntire`,
  `realRestriction_spectrogramEntire`, `memQuadraticEntire_spectrogramEntire`.

-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2209_11127

/-! ### 1. Euclidean $L^2(\mathbb{R}^d)$ Realization of Anisotropic Entire Windows -/

section EuclideanBridge

/-- Canonical unitary equivalence between $L^2(\mathrm{Fin}\,d \to \mathbb{R}, \mathbb{C})$ and
$L^2(\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d), \mathbb{C})$. -/
def piToEuclideanLpEquiv (d : ℕ) :
    Lp ℂ 2 (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (PiLp.volume_preserving_ofLp (ι := Fin d))
    (PiLp.volume_preserving_toLp (ι := Fin d)) (.of_eq rfl)

/-- Definitional formula for `piToEuclideanLpEquiv`. -/
theorem piToEuclideanLpEquiv_def (d : ℕ) :
    piToEuclideanLpEquiv d = Lp.compMeasurePreservingₗᵢEquiv ℂ
      (PiLp.volume_preserving_ofLp (ι := Fin d))
      (PiLp.volume_preserving_toLp (ι := Fin d)) (.of_eq rfl) := rfl

/-- Almost-everywhere evaluation of `piToEuclideanLpEquiv d f` via `WithLp.ofLp`. -/
theorem coeFn_piToEuclideanLpEquiv {d : ℕ} (f : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) :
    ⇑(piToEuclideanLpEquiv d f) =ᵐ[volume] fun x : EuclideanSpace ℝ (Fin d) ↦ f x.ofLp := by
  rw [piToEuclideanLpEquiv_def]; exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ f

/-- Almost-everywhere evaluation of `(piToEuclideanLpEquiv d).symm f` via `WithLp.toLp 2`. -/
theorem coeFn_piToEuclideanLpEquiv_symm {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⇑((piToEuclideanLpEquiv d).symm f) =ᵐ[volume] fun x : Fin d → ℝ ↦ f (WithLp.toLp 2 x) := by
  rw [piToEuclideanLpEquiv_def]; exact Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ _ _ _ f

/-- The `ℂ`-linear restriction map sending $F \in \mathcal{O}_a^b(\mathbb{C}^d)$ (`∀ j, 0 < a j`)
to its class in $L^2(\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d), \mathbb{C})$. -/
def anisotropicEntireToEuclideanLp {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j) :
    anisotropicEntireSubmodule a b →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (piToEuclideanLpEquiv d).toLinearMap.comp (anisotropicEntireToLp ha)

/-- Definitional formula for `anisotropicEntireToEuclideanLp`. -/
theorem anisotropicEntireToEuclideanLp_def {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j)
    (F : anisotropicEntireSubmodule a b) :
    anisotropicEntireToEuclideanLp ha F = piToEuclideanLpEquiv d (anisotropicEntireToLp ha F) := rfl

/-- Almost-everywhere representative of `anisotropicEntireToEuclideanLp ha F` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem coeFn_anisotropicEntireToEuclideanLp {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j)
    (F : anisotropicEntireSubmodule a b) :
    ⇑(anisotropicEntireToEuclideanLp ha F) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦ realRestriction F.1 x.ofLp :=
  (coeFn_piToEuclideanLpEquiv (anisotropicEntireToLp ha F)).trans
    ((PiLp.volume_preserving_ofLp (ι := Fin d)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_anisotropicEntireToLp ha F))

/-- Weight-independence of `anisotropicEntireToEuclideanLp` for equal underlying entire functions.
-/
theorem anisotropicEntireToEuclideanLp_congr {d : ℕ} {a₁ b₁ a₂ b₂ : Fin d → ℝ}
    (ha₁ : ∀ j, 0 < a₁ j) (ha₂ : ∀ j, 0 < a₂ j)
    {F₁ : anisotropicEntireSubmodule a₁ b₁} {F₂ : anisotropicEntireSubmodule a₂ b₂}
    (hF : (F₁ : (Fin d → ℂ) → ℂ) = F₂) :
    anisotropicEntireToEuclideanLp ha₁ F₁ = anisotropicEntireToEuclideanLp ha₂ F₂ :=
  Lp.ext <| (coeFn_anisotropicEntireToEuclideanLp ha₁ F₁).trans <| Filter.EventuallyEq.trans
    (Filter.Eventually.of_forall fun x : EuclideanSpace ℝ (Fin d) ↦
      congrArg (fun G : (Fin d → ℂ) → ℂ ↦ realRestriction G x.ofLp) hF)
    (coeFn_anisotropicEntireToEuclideanLp ha₂ F₂).symm

/-- Injectivity of `anisotropicEntireToEuclideanLp ha` on $\mathcal{O}_a^b(\mathbb{C}^d)$. -/
theorem injective_anisotropicEntireToEuclideanLp {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j) :
    Function.Injective (anisotropicEntireToEuclideanLp (b := b) ha) :=
  (piToEuclideanLpEquiv d).injective.comp (injective_anisotropicEntireToLp ha)

@[simp, grind =]
theorem anisotropicEntireToEuclideanLp_eq_zero_iff {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j)
    (F : anisotropicEntireSubmodule a b) :
    anisotropicEntireToEuclideanLp ha F = 0 ↔ (F : (Fin d → ℂ) → ℂ) = 0 := by
  rw [← map_zero (anisotropicEntireToEuclideanLp ha),
    (injective_anisotropicEntireToEuclideanLp ha).eq_iff, Subtype.ext_iff, Submodule.coe_zero]

/-- Norm density of $\mathcal{O}_a^b(\mathbb{C}^d)$ in
$L^2(\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d), \mathbb{C})$ when `0 < a j < b j`
coordinatewise. -/
theorem dense_range_anisotropicEntireToEuclideanLp {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) :
    Dense (Set.range (anisotropicEntireToEuclideanLp (b := b) ha)) := by
  have hrng : Set.range (anisotropicEntireToEuclideanLp (b := b) ha) =
      piToEuclideanLpEquiv d '' Set.range (anisotropicEntireToLp (b := b) ha) := by
    rw [← Set.range_comp]; ext g; simp [anisotropicEntireToEuclideanLp_def]
  rw [hrng]
  exact (piToEuclideanLpEquiv d).surjective.denseRange.dense_image
    (piToEuclideanLpEquiv d).continuous (dense_range_anisotropicEntireToLp ha hab)

end EuclideanBridge

/-! ### 2. Multivariate Schwarz Reflection and Entire Tensor-Product Family -/

section SchwarzAndTensor

/-- Multivariate Schwarz reflection $F^\#(z) = \overline{F(\overline{z})}$ on $\mathbb{C}^n$. -/
def schwarzReflect {n : ℕ} (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  star (F (star z))

/-- Definitional formula for `schwarzReflect`. -/
theorem schwarzReflect_def {n : ℕ} (F : (Fin n → ℂ) → ℂ) :
    schwarzReflect F = fun z ↦ star (F (star z)) := rfl

@[simp, grind =]
theorem schwarzReflect_apply {n : ℕ} (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    schwarzReflect F z = star (F (star z)) := rfl

/-- Applying `schwarzReflect` twice returns the original function. -/
@[simp]
theorem schwarzReflect_schwarzReflect {n : ℕ} (F : (Fin n → ℂ) → ℂ) :
    schwarzReflect (schwarzReflect F) = F := by ext z; simp [schwarzReflect_apply]

/-- If $F : \mathbb{C}^n \to \mathbb{C}$ is entire, then its Schwarz reflection `schwarzReflect F`
is also entire. -/
theorem differentiable_schwarzReflect {n : ℕ} {F : (Fin n → ℂ) → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (schwarzReflect F) := fun z ↦ by
  simpa only [schwarzReflect_def, Function.comp_def, star_star] using (hF (star z)).star_star

/-- Function-level conjugation identity
`realRestriction (schwarzReflect F) = star (realRestriction F)` on $\mathbb{R}^n$. -/
@[simp]
theorem realRestriction_schwarzReflect_eq {n : ℕ} (F : (Fin n → ℂ) → ℂ) :
    realRestriction (schwarzReflect F) = star (realRestriction F) := by
  ext x
  rw [realRestriction_apply, Pi.star_apply, schwarzReflect_apply, realRestriction_apply]
  congr 2; ext j; simp

/-- Pointwise on $\mathbb{R}^n$, `realRestriction (schwarzReflect F) x` equals the complex conjugate
`star (realRestriction F x)`. -/
@[grind =]
theorem realRestriction_schwarzReflect {n : ℕ} (F : (Fin n → ℂ) → ℂ) (x : Fin n → ℝ) :
    realRestriction (schwarzReflect F) x = star (realRestriction F x) :=
  congrFun (realRestriction_schwarzReflect_eq F) x

/-- Closure of `MemAnisotropicEntire a b` under `schwarzReflect`. -/
theorem MemAnisotropicEntire.schwarzReflect {d : ℕ} {a b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ}
    (hF : MemAnisotropicEntire a b F) :
    MemAnisotropicEntire a b (Papers.arxiv_2209_11127.schwarzReflect F) := by
  rcases (memAnisotropicEntire_def a b F).mp hF with ⟨hd, C, hC, hbound⟩
  refine (memAnisotropicEntire_def a b _).mpr
    ⟨differentiable_schwarzReflect hd, C, hC, fun x y ↦ ?_⟩
  have hstar : star (fun j : Fin d ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) =
      fun j ↦ (x j : ℂ) + ((-y) j : ℂ) * Complex.I := by ext j; simp
  rw [schwarzReflect_apply, norm_star, hstar]
  simpa only [Pi.neg_apply, even_two.neg_pow] using hbound x (-y)

/-- Invariance of `MemAnisotropicEntire a b` under `schwarzReflect`. -/
theorem memAnisotropicEntire_schwarzReflect_iff {d : ℕ} {a b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ} :
    MemAnisotropicEntire a b (schwarzReflect F) ↔ MemAnisotropicEntire a b F :=
  ⟨fun h ↦ by simpa using h.schwarzReflect, fun h ↦ h.schwarzReflect⟩

/-- Closure of `MemQuadraticEntire b` under `schwarzReflect`. -/
theorem MemQuadraticEntire.schwarzReflect {d : ℕ} {b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ}
    (hF : MemQuadraticEntire b F) :
    MemQuadraticEntire b (Papers.arxiv_2209_11127.schwarzReflect F) := by
  rw [memQuadraticEntire_iff_memAnisotropicEntire] at hF ⊢; exact hF.schwarzReflect

/-- Invariance of `MemQuadraticEntire b` under `schwarzReflect`. -/
theorem memQuadraticEntire_schwarzReflect_iff {d : ℕ} {b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ} :
    MemQuadraticEntire b (schwarzReflect F) ↔ MemQuadraticEntire b F :=
  ⟨fun h ↦ by simpa using h.schwarzReflect, fun h ↦ h.schwarzReflect⟩

/-- The shifted holomorphic tensor-product function
$f_\omega(t) = f(t - \omega)\overline{f(\overline{t})}$ on $\mathbb{C}^d \times \mathbb{C}^d$. -/
def tensorProductEntire {d : ℕ} (f : (Fin d → ℂ) → ℂ) (ω t : Fin d → ℂ) : ℂ :=
  f (t - ω) * star (f (star t))

/-- Definitional formula for `tensorProductEntire`. -/
theorem tensorProductEntire_def {d : ℕ} (f : (Fin d → ℂ) → ℂ) (ω t : Fin d → ℂ) :
    tensorProductEntire f ω t = f (t - ω) * star (f (star t)) := rfl

@[simp, grind =]
theorem tensorProductEntire_apply {d : ℕ} (f : (Fin d → ℂ) → ℂ) (ω t : Fin d → ℂ) :
    tensorProductEntire f ω t = f (t - ω) * star (f (star t)) := rfl

/-- Factorization of `tensorProductEntire f ω t` via `schwarzReflect f`. -/
theorem tensorProductEntire_eq_mul_schwarzReflect {d : ℕ} (f : (Fin d → ℂ) → ℂ)
    (ω t : Fin d → ℂ) :
    tensorProductEntire f ω t = f (t - ω) * schwarzReflect f t := rfl

/-- For every entire $f : \mathbb{C}^d \to \mathbb{C}$ and fixed $t \in \mathbb{C}^d$, the shift map
$\omega \mapsto f_\omega(t)$ is entire on $\mathbb{C}^d$. -/
theorem differentiable_tensorProductEntire_left {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (t : Fin d → ℂ) :
    Differentiable ℂ (fun ω ↦ tensorProductEntire f ω t) :=
  (hf.comp ((differentiable_const t).sub differentiable_id)).mul (differentiable_const _)

/-- For every entire $f : \mathbb{C}^d \to \mathbb{C}$ and fixed $\omega \in \mathbb{C}^d$, the
function $t \mapsto f_\omega(t)$ is entire on $\mathbb{C}^d$. -/
theorem differentiable_tensorProductEntire_right {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (ω : Fin d → ℂ) :
    Differentiable ℂ (tensorProductEntire f ω) := by
  change Differentiable ℂ (fun t ↦ f (t - ω) * schwarzReflect f t)
  exact (hf.comp (differentiable_id.sub (differentiable_const ω))).mul
    (differentiable_schwarzReflect hf)

/-- On real vectors $s, y \in \mathbb{R}^d$,
`realRestriction (tensorProductEntire f (realToComplex s)) y` coincides with
$f(y - s)\overline{f(y)}$. -/
@[grind =]
theorem realRestriction_tensorProductEntire {d : ℕ} (f : (Fin d → ℂ) → ℂ) (s y : Fin d → ℝ) :
    realRestriction (tensorProductEntire f (realToComplex s)) y =
      realRestriction f (y - s) * star (realRestriction f y) := by
  rw [realRestriction_apply, tensorProductEntire_apply, realRestriction_apply,
    realRestriction_apply]
  congr 1
  · congr 1; ext j; simp [Pi.sub_apply, realToComplex_apply]
  · congr 2; ext j; simp

/-- For nonnegative real-decay weights `∀ j, 0 ≤ a j`, any `φ ∈ MemAnisotropicEntire a b`, and any
real shift `s : Fin d → ℝ`, `tensorProductEntire φ (realToComplex s)` belongs to
`MemAnisotropicEntire a (2 • b)`. -/
theorem MemAnisotropicEntire.tensorProductEntire_realToComplex {d : ℕ} {a b : Fin d → ℝ}
    {φ : (Fin d → ℂ) → ℂ} (ha : ∀ j, 0 ≤ a j) (hφ : MemAnisotropicEntire a b φ) (s : Fin d → ℝ) :
    MemAnisotropicEntire a (2 • b) (tensorProductEntire φ (realToComplex s)) := by
  rcases (memAnisotropicEntire_def a b φ).mp hφ with ⟨hd, C, hC, hbound⟩
  refine (memAnisotropicEntire_def a (2 • b) _).mpr
    ⟨differentiable_tensorProductEntire_right hd (realToComplex s), C ^ 2, sq_pos_of_pos hC,
      fun x y ↦ ?_⟩
  have hsub : (fun j : Fin d ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) - realToComplex s =
      fun j ↦ ((x - s) j : ℂ) + (y j : ℂ) * Complex.I := by
    ext j; simp [Pi.sub_apply, realToComplex_apply]; ring
  have hstar : star (fun j : Fin d ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) =
      fun j ↦ (x j : ℂ) + ((-y) j : ℂ) * Complex.I := by ext j; simp
  rw [tensorProductEntire_apply, norm_mul, norm_star, hsub, hstar]
  calc ‖φ (fun j ↦ ((x - s) j : ℂ) + (y j : ℂ) * Complex.I)‖ *
        ‖φ (fun j ↦ (x j : ℂ) + ((-y) j : ℂ) * Complex.I)‖
      ≤ (C * Real.exp (∑ j, (-a j * (x - s) j ^ 2 + b j * y j ^ 2))) *
          (C * Real.exp (∑ j, (-a j * x j ^ 2 + b j * (-y) j ^ 2))) :=
        mul_le_mul (hbound (x - s) y) (hbound x (-y)) (norm_nonneg _) (by positivity)
    _ = C ^ 2 * Real.exp (∑ j, (-a j * (x - s) j ^ 2 + -a j * x j ^ 2 + (2 • b) j * y j ^ 2)) := by
        rw [mul_mul_mul_comm, ← sq, ← Real.exp_add, ← Finset.sum_add_distrib]
        congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.neg_apply, even_two.neg_pow, Pi.smul_apply]; ring
    _ ≤ C ^ 2 * Real.exp (∑ j, (-a j * x j ^ 2 + (2 • b) j * y j ^ 2)) := by
        gcongr with j; nlinarith [ha j, sq_nonneg ((x - s) j)]

end SchwarzAndTensor

/-! ### 3. Holomorphic Extension of the STFT and Spectrogram -/

section SpectrogramAnalyticity

/-- First $d$-coordinate projection of a complex phase-space vector `w : Fin (2 * d) → ℂ`. -/
def fstComplexPhase {d : ℕ} (w : Fin (2 * d) → ℂ) : Fin d → ℂ :=
  fun j ↦ w (Fin.cast (two_mul d).symm (Fin.castAdd d j))

/-- Definitional formula for `fstComplexPhase`. -/
theorem fstComplexPhase_def {d : ℕ} (w : Fin (2 * d) → ℂ) :
    fstComplexPhase w = fun j ↦ w (Fin.cast (two_mul d).symm (Fin.castAdd d j)) := rfl

@[simp, grind =]
theorem fstComplexPhase_apply {d : ℕ} (w : Fin (2 * d) → ℂ) (j : Fin d) :
    fstComplexPhase w j = w (Fin.cast (two_mul d).symm (Fin.castAdd d j)) := rfl

/-- Second $d$-coordinate projection of a complex phase-space vector `w : Fin (2 * d) → ℂ`. -/
def sndComplexPhase {d : ℕ} (w : Fin (2 * d) → ℂ) : Fin d → ℂ :=
  fun j ↦ w (Fin.cast (two_mul d).symm (Fin.natAdd d j))

/-- Definitional formula for `sndComplexPhase`. -/
theorem sndComplexPhase_def {d : ℕ} (w : Fin (2 * d) → ℂ) :
    sndComplexPhase w = fun j ↦ w (Fin.cast (two_mul d).symm (Fin.natAdd d j)) := rfl

@[simp, grind =]
theorem sndComplexPhase_apply {d : ℕ} (w : Fin (2 * d) → ℂ) (j : Fin d) :
    sndComplexPhase w j = w (Fin.cast (two_mul d).symm (Fin.natAdd d j)) := rfl

@[simp]
theorem fstComplexPhase_realToComplex_phaseSpace {d : ℕ} (x ω : Fin d → ℝ) :
    fstComplexPhase (realToComplex (phaseSpaceLinearEquiv d (x, ω))) = realToComplex x := by
  ext j
  rw [fstComplexPhase_apply, realToComplex_apply, phaseSpaceLinearEquiv_apply, Fin.cast_cast,
    Fin.cast_eq_self, Fin.append_left, realToComplex_apply]

@[simp]
theorem sndComplexPhase_realToComplex_phaseSpace {d : ℕ} (x ω : Fin d → ℝ) :
    sndComplexPhase (realToComplex (phaseSpaceLinearEquiv d (x, ω))) = realToComplex ω := by
  ext j
  rw [sndComplexPhase_apply, realToComplex_apply, phaseSpaceLinearEquiv_apply, Fin.cast_cast,
    Fin.cast_eq_self, Fin.append_right, realToComplex_apply]

@[simp]
theorem star_fstComplexPhase {d : ℕ} (w : Fin (2 * d) → ℂ) :
    star (fstComplexPhase w) = fstComplexPhase (star w) := rfl

@[simp]
theorem star_sndComplexPhase {d : ℕ} (w : Fin (2 * d) → ℂ) :
    star (sndComplexPhase w) = sndComplexPhase (star w) := rfl

private lemma sum_phaseDiagVec_norm_sq {d : ℕ} (c₁ c₂ : Fin d → ℝ) (w : Fin (2 * d) → ℂ) :
    (∑ j : Fin d, c₁ j * ‖fstComplexPhase w j‖ ^ 2) +
        (∑ j : Fin d, c₂ j * ‖sndComplexPhase w j‖ ^ 2) =
      ∑ i : Fin (2 * d), phaseDiagVec c₁ c₂ i * ‖w i‖ ^ 2 := by
  let e : Fin (d + d) ≃ Fin (2 * d) := finCongr (two_mul d).symm
  rw [← e.sum_comp (fun i ↦ phaseDiagVec c₁ c₂ i * ‖w i‖ ^ 2), Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · dsimp only [e]; rw [finCongr_apply, phaseDiagVec_apply, Fin.cast_cast, Fin.cast_eq_self,
      Fin.append_left, fstComplexPhase_apply]
  · dsimp only [e]; rw [finCongr_apply, phaseDiagVec_apply, Fin.cast_cast, Fin.cast_eq_self,
      Fin.append_right, sndComplexPhase_apply]

/-- Entire extension of the short-time Fourier transform $V_\varphi f$ to $\mathbb{C}^{2d}$,
defined for $\varphi : \mathbb{C}^d \to \mathbb{C}$ and $f \in L^2(\mathbb{R}^d)$ at
$w = (z, z') \in \mathbb{C}^{2d}$ by
$\int_{\mathbb{R}^d} f(u)\,\varphi^\#(u - z)\,e^{-2\pi i u \cdot z'}\,du$. -/
def stftEntire {d : ℕ} (φ : (Fin d → ℂ) → ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (w : Fin (2 * d) → ℂ) : ℂ :=
  ∫ u : Fin d → ℝ, (f (WithLp.toLp 2 u) : ℂ) *
    schwarzReflect φ (realToComplex u - fstComplexPhase w) *
    Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (u j : ℂ) * sndComplexPhase w j)

/-- Definitional formula for `stftEntire`. -/
theorem stftEntire_def {d : ℕ} (φ : (Fin d → ℂ) → ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (w : Fin (2 * d) → ℂ) :
    stftEntire φ f w = ∫ u : Fin d → ℝ, (f (WithLp.toLp 2 u) : ℂ) *
      schwarzReflect φ (realToComplex u - fstComplexPhase w) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (u j : ℂ) * sndComplexPhase w j) := rfl

@[simp, grind =]
theorem stftEntire_apply {d : ℕ} (φ : (Fin d → ℂ) → ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (w : Fin (2 * d) → ℂ) :
    stftEntire φ f w = ∫ u : Fin d → ℝ, (f (WithLp.toLp 2 u) : ℂ) *
      schwarzReflect φ (realToComplex u - fstComplexPhase w) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (u j : ℂ) * sndComplexPhase w j) := rfl

private lemma stftEntire_integrand_bound {d : ℕ} {a b : Fin d → ℝ} {φ : (Fin d → ℂ) → ℂ}
    (ha : ∀ j, 0 < a j) (hφ_diff : Differentiable ℂ φ) (C : ℝ) (hC : 0 < C)
    (hφ_bound : ∀ x y : Fin d → ℝ,
      ‖φ (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ ≤
        C * Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (w : Fin (2 * d) → ℂ) :
    Integrable (fun u : Fin d → ℝ ↦ (f (WithLp.toLp 2 u) : ℂ) *
        schwarzReflect φ (realToComplex u - fstComplexPhase w) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (u j : ℂ) * sndComplexPhase w j)) volume ∧
      (∫ u : Fin d → ℝ, ‖(f (WithLp.toLp 2 u) : ℂ) *
          schwarzReflect φ (realToComplex u - fstComplexPhase w) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (u j : ℂ) * sndComplexPhase w j)‖) ≤
        ‖f‖ * C * (∏ j, Real.sqrt (Real.pi / (2 * a j))) ^ (1 / 2 : ℝ) *
          Real.exp (∑ j, (b j * (fstComplexPhase w j).im ^ 2 +
            Real.pi ^ 2 / a j * (sndComplexPhase w j).im ^ 2 +
            2 * Real.pi * (fstComplexPhase w j).re * (sndComplexPhase w j).im)) := by
  let x : Fin d → ℝ := fun j ↦ (fstComplexPhase w j).re
  let ρ : Fin d → ℝ := fun j ↦ (fstComplexPhase w j).im
  let δ : Fin d → ℝ := fun j ↦ (sndComplexPhase w j).im
  let K : (Fin d → ℝ) → ℂ := fun u ↦ schwarzReflect φ (realToComplex u - fstComplexPhase w) *
    Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (u j : ℂ) * sndComplexPhase w j)
  let E_w : ℝ := ∑ j, (b j * ρ j ^ 2 + Real.pi ^ 2 / a j * δ j ^ 2 + 2 * Real.pi * x j * δ j)
  have hK_pt (u : Fin d → ℝ) : ‖K u‖ ≤ C * Real.exp E_w *
      Real.exp (∑ j, -a j * (u j - (x j + Real.pi * δ j / a j)) ^ 2) := by
    dsimp only [K]
    rw [norm_mul, schwarzReflect_apply, norm_star, Complex.norm_exp]
    have harg : star (realToComplex u - fstComplexPhase w) =
        fun j ↦ ((u j - x j : ℝ) : ℂ) + (ρ j : ℂ) * Complex.I := by
      ext j; apply Complex.ext <;> simp [realToComplex_apply, x, ρ]
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * ∑ j, (u j : ℂ) * sndComplexPhase w j).re =
        ∑ j, 2 * Real.pi * u j * δ j := by
      rw [Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_re, Complex.mul_im, δ]; ring
    rw [harg, hre]
    calc ‖φ (fun j ↦ ((u j - x j : ℝ) : ℂ) + (ρ j : ℂ) * Complex.I)‖ *
          Real.exp (∑ j, 2 * Real.pi * u j * δ j)
        ≤ C * Real.exp (∑ j, (-a j * (u j - x j) ^ 2 + b j * ρ j ^ 2)) *
            Real.exp (∑ j, 2 * Real.pi * u j * δ j) :=
          mul_le_mul_of_nonneg_right (hφ_bound _ _) (Real.exp_nonneg _)
      _ = C * Real.exp E_w *
            Real.exp (∑ j, -a j * (u j - (x j + Real.pi * δ j / a j)) ^ 2) := by
          dsimp [E_w]
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          congr 2; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [(ha j).ne']; ring
  have hK_cont : Continuous K := by
    have := (differentiable_schwarzReflect hφ_diff).continuous
    dsimp only [K, realToComplex_def, sndComplexPhase_def]
    fun_prop
  let factor : Fin d → ℝ → ℝ := fun j t ↦
    Real.exp (-(2 * a j) * (t - (x j + Real.pi * δ j / a j)) ^ 2)
  let envSq : (Fin d → ℝ) → ℝ := fun u ↦ (C * Real.exp E_w) ^ 2 * ∏ j, factor j (u j)
  have henvSq_int : Integrable envSq (volume : Measure (Fin d → ℝ)) :=
    (Integrable.fintype_prod (f := factor) (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) fun j ↦
      (integrable_exp_neg_mul_sq (by linarith [ha j] : 0 < 2 * a j)).comp_sub_right _).const_mul _
  have hK_sq_le (u : Fin d → ℝ) : ‖K u‖ ^ (2 : ℝ) ≤ envSq u := by
    rw [Real.rpow_two]
    calc ‖K u‖ ^ 2 ≤ (C * Real.exp E_w *
          Real.exp (∑ j, -a j * (u j - (x j + Real.pi * δ j / a j)) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hK_pt u) 2
      _ = envSq u := by
          dsimp [envSq, factor]; rw [mul_pow]; congr 1
          rw [← Real.exp_nat_mul, Nat.cast_two, Finset.mul_sum, Real.exp_sum]
          exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  have hK_mem : MemLp K 2 volume := by
    rw [← integrable_norm_rpow_iff hK_cont.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top]
    refine henvSq_int.mono'
      (hK_cont.norm.rpow_const fun _ ↦ Or.inr zero_le_two).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hK_sq_le u
  let f_pi : (Fin d → ℝ) → ℂ := fun u ↦ f (WithLp.toLp 2 u)
  have hf_mem : MemLp f_pi 2 volume :=
    (Lp.memLp f).comp_measurePreserving (PiLp.volume_preserving_toLp (ι := Fin d))
  have hint_eq : (fun u : Fin d → ℝ ↦ (f (WithLp.toLp 2 u) : ℂ) *
      schwarzReflect φ (realToComplex u - fstComplexPhase w) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (u j : ℂ) * sndComplexPhase w j)) =
      fun u ↦ f_pi u * K u := by ext u; dsimp [f_pi, K]; ring
  refine ⟨hint_eq ▸ hf_mem.integrable_mul hK_mem, ?_⟩
  simp_rw [congrFun hint_eq]
  have h2eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (h2eq ▸ hf_mem) (h2eq ▸ hK_mem)
  have hf_sq : (∫ u : Fin d → ℝ, ‖f_pi u‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖f‖ := by
    have hmp : (∫ u : Fin d → ℝ, ‖f_pi u‖ ^ (2 : ℝ)) =
        ∫ y : EuclideanSpace ℝ (Fin d), ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) y‖ ^ 2 := by
      simp_rw [Real.rpow_two]
      exact (PiLp.volume_preserving_toLp (Fin d)).integral_comp
        (MeasurableEquiv.toLp 2 _).measurableEmbedding
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) y‖ ^ 2)
    have hinner := L2.inner_def (𝕜 := ℂ) f f
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have heq_f : (∫ y : EuclideanSpace ℝ (Fin d), ⟪(f : EuclideanSpace ℝ (Fin d) → ℂ) y,
        (f : EuclideanSpace ℝ (Fin d) → ℂ) y⟫_ℂ) =
        (((∫ y : EuclideanSpace ℝ (Fin d),
          ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) y‖ ^ 2) : ℝ) : ℂ) := by
      refine Eq.trans ?_ integral_ofReal
      congr 1 with y; rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [heq_f] at hinner
    have hnorm_sq : (∫ y : EuclideanSpace ℝ (Fin d),
        ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) y‖ ^ 2) = ‖f‖ ^ 2 :=
      Complex.ofReal_injective (by simpa using hinner.symm)
    rw [hmp, hnorm_sq, ← Real.rpow_natCast ‖f‖ 2, ← Real.rpow_mul (norm_nonneg f)]; norm_num
  have hK_int_le : (∫ u : Fin d → ℝ, ‖K u‖ ^ (2 : ℝ)) ≤
      (C * Real.exp E_w) ^ 2 * ∏ j, Real.sqrt (Real.pi / (2 * a j)) := by
    have hint_K2 : Integrable (fun u : Fin d → ℝ ↦ ‖K u‖ ^ (2 : ℝ)) volume := by
      have hm := (integrable_norm_rpow_iff hK_cont.aestronglyMeasurable
        two_ne_zero ENNReal.ofNat_ne_top).mpr hK_mem
      rwa [ENNReal.toReal_ofNat] at hm
    refine (integral_mono hint_K2 henvSq_int hK_sq_le).trans_eq ?_
    dsimp [envSq]; rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (f := factor)]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp [factor]; rw [integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-(2 * a j) * t ^ 2))]
    simpa [neg_mul] using integral_gaussian (2 * a j)
  have hK_rpow_le : (∫ u : Fin d → ℝ, ‖K u‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      C * (∏ j, Real.sqrt (Real.pi / (2 * a j))) ^ (1 / 2 : ℝ) * Real.exp E_w := by
    calc (∫ u : Fin d → ℝ, ‖K u‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ ((C * Real.exp E_w) ^ 2 * ∏ j, Real.sqrt (Real.pi / (2 * a j))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hK_int_le (by positivity)
      _ = C * (∏ j, Real.sqrt (Real.pi / (2 * a j))) ^ (1 / 2 : ℝ) * Real.exp E_w := by
          rw [Real.mul_rpow (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _),
            ← Real.rpow_natCast (C * Real.exp E_w) 2, ← Real.rpow_mul (by positivity)]
          norm_num; ring
  calc (∫ u : Fin d → ℝ, ‖f_pi u * K u‖)
      = ∫ u : Fin d → ℝ, ‖f_pi u‖ * ‖K u‖ := by simp_rw [norm_mul]
    _ ≤ (∫ u : Fin d → ℝ, ‖f_pi u‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫ u : Fin d → ℝ, ‖K u‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
    _ ≤ ‖f‖ * (C * (∏ j, Real.sqrt (Real.pi / (2 * a j))) ^ (1 / 2 : ℝ) * Real.exp E_w) := by
        rw [hf_sq]; exact mul_le_mul_of_nonneg_left hK_rpow_le (norm_nonneg f)
    _ = ‖f‖ * C * (∏ j, Real.sqrt (Real.pi / (2 * a j))) ^ (1 / 2 : ℝ) * Real.exp E_w := by ring

/-- For `∀ j, 0 < a j`, $\varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$, $f \in L^2(\mathbb{R}^d)$, and
every $w \in \mathbb{C}^{2d}$, the integrand defining `stftEntire φ f w` is Lebesgue-integrable on
$\mathbb{R}^d$. -/
theorem integrable_stftEntire_integrand {d : ℕ} {a b : Fin d → ℝ} {φ : (Fin d → ℂ) → ℂ}
    (ha : ∀ j, 0 < a j) (hφ : MemAnisotropicEntire a b φ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (w : Fin (2 * d) → ℂ) :
    Integrable (fun u : Fin d → ℝ ↦ (f (WithLp.toLp 2 u) : ℂ) *
      schwarzReflect φ (realToComplex u - fstComplexPhase w) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (u j : ℂ) * sndComplexPhase w j)) volume := by
  rcases (memAnisotropicEntire_def a b φ).mp hφ with ⟨hφ_diff, C, hC, hφ_bound⟩
  exact (stftEntire_integrand_bound ha hφ_diff C hC hφ_bound f w).1

/-- For $\varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$ with `∀ j, 0 < a j` and any
$f \in L^2(\mathbb{R}^d)$, `stftEntire φ f` is an entire function on $\mathbb{C}^{2d}$. -/
theorem differentiable_stftEntire {d : ℕ} {a b : Fin d → ℝ} {φ : (Fin d → ℂ) → ℂ}
    (ha : ∀ j, 0 < a j) (hφ : MemAnisotropicEntire a b φ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Differentiable ℂ (stftEntire φ f) := by
  rcases (memAnisotropicEntire_def a b φ).mp hφ with ⟨hφ_diff, C, hC, hφ_bound⟩
  let F : (Fin d → ℝ) → (Fin (2 * d) → ℂ) → ℂ := fun u w ↦
    (f (WithLp.toLp 2 u) : ℂ) * schwarzReflect φ (realToComplex u - fstComplexPhase w) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ j, (u j : ℂ) * sndComplexPhase w j)
  have hfn : stftEntire φ f = fun w ↦ ∫ u : Fin d → ℝ, F u w := by ext w; rw [stftEntire_apply]
  rw [hfn]
  refine Complex.differentiable_integral_of_norm_le
    (fun w ↦ (stftEntire_integrand_bound ha hφ_diff C hC hφ_bound f w).1)
    (Eventually.of_forall fun u ↦ ?_) (fun w₀ ↦ ?_)
  · dsimp [F]
    refine ((differentiable_const _).mul ?_).mul ?_
    · exact (differentiable_schwarzReflect hφ_diff).comp
        ((differentiable_const _).sub (differentiable_pi.mpr fun j ↦ differentiable_apply _))
    · exact Complex.differentiable_exp.comp ((differentiable_const _).mul
        (Differentiable.fun_sum fun j _ ↦ (differentiable_const _).mul (differentiable_apply _)))
  · let boundFun : (Fin (2 * d) → ℂ) → ℝ := fun w ↦
      ‖f‖ * C * (∏ j, Real.sqrt (Real.pi / (2 * a j))) ^ (1 / 2 : ℝ) *
        Real.exp (∑ j, (b j * (fstComplexPhase w j).im ^ 2 +
          Real.pi ^ 2 / a j * (sndComplexPhase w j).im ^ 2 +
          2 * Real.pi * (fstComplexPhase w j).re * (sndComplexPhase w j).im))
    have hcont : Continuous boundFun := by
      dsimp [boundFun, fstComplexPhase_def, sndComplexPhase_def]; fun_prop
    obtain ⟨M, hM⟩ := (isCompact_closedBall w₀ 1).exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨1, one_pos, M, fun w hw ↦
      (stftEntire_integrand_bound ha hφ_diff C hC hφ_bound f w).2.trans
        ((le_abs_self _).trans (hM w hw))⟩

/-- On real phase space, `realRestriction (stftEntire φ f)` agrees with `Gabor.Euclidean.stft` of
`anisotropicEntireToEuclideanLp ha ⟨φ, _⟩` and `f`. -/
theorem realRestriction_stftEntire {d : ℕ} {a b : Fin d → ℝ} {φ : (Fin d → ℂ) → ℂ}
    (ha : ∀ j, 0 < a j) (hφ : MemAnisotropicEntire a b φ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (x ω : Fin d → ℝ) :
    realRestriction (stftEntire φ f) (phaseSpaceLinearEquiv d (x, ω)) =
      Gabor.Euclidean.stft
        (anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩)
        f (WithLp.toLp 2 x) (WithLp.toLp 2 ω) := by
  let φSub : anisotropicEntireSubmodule a b := ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩
  let φLp := anisotropicEntireToEuclideanLp ha φSub
  have hrl : realRestriction (stftEntire φ f) (phaseSpaceLinearEquiv d (x, ω)) =
      stftEntire φ f (realToComplex (phaseSpaceLinearEquiv d (x, ω))) := by
    rw [realRestriction_apply, realToComplex_def]
  rw [hrl, Gabor.Euclidean.stft_eq_integral,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding
      (fun t : EuclideanSpace ℝ (Fin d) ↦ (f t : ℂ) * star (φLp (t - WithLp.toLp 2 x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, WithLp.toLp 2 ω⟫_ℝ : ℂ))),
    stftEntire_apply, fstComplexPhase_realToComplex_phaseSpace,
    sndComplexPhase_realToComplex_phaseSpace]
  have hae_shift : ∀ᵐ u : Fin d → ℝ ∂volume,
      (φLp (WithLp.toLp 2 u - WithLp.toLp 2 x) : ℂ) = realRestriction φ (u - x) :=
    ((measurePreserving_sub_right volume (WithLp.toLp 2 x)).comp
      (PiLp.volume_preserving_toLp (ι := Fin d))).quasiMeasurePreserving.ae_eq_comp
      (coeFn_anisotropicEntireToEuclideanLp ha φSub)
  refine integral_congr_ae (hae_shift.mono fun u hu ↦ ?_)
  dsimp only [Function.comp_def]
  have hdiff_rc : realToComplex u - realToComplex x = realToComplex (u - x) := by
    ext j; simp [realToComplex_apply]
  have hinner : (⟪WithLp.toLp 2 u, WithLp.toLp 2 ω⟫_ℝ : ℂ) =
      ∑ j, (u j : ℂ) * realToComplex ω j := by
    rw [PiLp.inner_apply]; push_cast
    exact Finset.sum_congr rfl fun j _ ↦ by simp [realToComplex_apply, mul_comm]
  have hsr : schwarzReflect φ (realToComplex (u - x)) =
      realRestriction (schwarzReflect φ) (u - x) := by rw [realRestriction_apply, realToComplex_def]
  rw [hdiff_rc, hsr, realRestriction_schwarzReflect, hu, hinner]

/-- Holomorphic extension $I(w) = I_1(w)\,I_1^\#(w)$ of the spectrogram $|V_\varphi f|^2$ to
$\mathbb{C}^{2d}$. -/
def spectrogramEntire {d : ℕ} (φ : (Fin d → ℂ) → ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (w : Fin (2 * d) → ℂ) : ℂ :=
  stftEntire φ f w * schwarzReflect (stftEntire φ f) w

/-- Definitional formula for `spectrogramEntire`. -/
theorem spectrogramEntire_def {d : ℕ} (φ : (Fin d → ℂ) → ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (w : Fin (2 * d) → ℂ) :
    spectrogramEntire φ f w = stftEntire φ f w * schwarzReflect (stftEntire φ f) w := rfl

@[simp, grind =]
theorem spectrogramEntire_apply {d : ℕ} (φ : (Fin d → ℂ) → ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (w : Fin (2 * d) → ℂ) :
    spectrogramEntire φ f w = stftEntire φ f w * schwarzReflect (stftEntire φ f) w := rfl

/-- Holomorphy of `spectrogramEntire φ f` on $\mathbb{C}^{2d}$ for
$\varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$ with `∀ j, 0 < a j`. -/
theorem differentiable_spectrogramEntire {d : ℕ} {a b : Fin d → ℝ} {φ : (Fin d → ℂ) → ℂ}
    (ha : ∀ j, 0 < a j) (hφ : MemAnisotropicEntire a b φ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Differentiable ℂ (spectrogramEntire φ f) :=
  (differentiable_stftEntire ha hφ f).mul
    (differentiable_schwarzReflect (differentiable_stftEntire ha hφ f))

/-- On real phase space, `realRestriction (spectrogramEntire φ f)` equals the squared STFT modulus
`((‖stft φLp f (toLp 2 x) (toLp 2 ω)‖ ^ 2 : ℝ) : ℂ)`. -/
theorem realRestriction_spectrogramEntire {d : ℕ} {a b : Fin d → ℝ} {φ : (Fin d → ℂ) → ℂ}
    (ha : ∀ j, 0 < a j) (hφ : MemAnisotropicEntire a b φ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (x ω : Fin d → ℝ) :
    realRestriction (spectrogramEntire φ f) (phaseSpaceLinearEquiv d (x, ω)) =
      ((‖Gabor.Euclidean.stft
          (anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩)
          f (WithLp.toLp 2 x) (WithLp.toLp 2 ω)‖ ^ 2 : ℝ) : ℂ) := by
  let v := phaseSpaceLinearEquiv d (x, ω)
  have h1 : stftEntire φ f (realToComplex v) = realRestriction (stftEntire φ f) v := by
    rw [realRestriction_apply, realToComplex_def]
  have h2 : schwarzReflect (stftEntire φ f) (realToComplex v) =
      realRestriction (schwarzReflect (stftEntire φ f)) v := by
    rw [realRestriction_apply, realToComplex_def]
  rw [realRestriction_apply, ← realToComplex_def, spectrogramEntire_apply, h1, h2,
    realRestriction_schwarzReflect, realRestriction_stftEntire ha hφ f x ω,
    mul_comm, Complex.star_def, RCLike.conj_mul]; norm_cast

/-- Canonical uniqueness of the holomorphic spectrogram extension: any entire function
$F : \mathbb{C}^{2d} \to \mathbb{C}$ whose real restriction agrees on $\mathbb{R}^{2d}$ with
$|V_\varphi f|^2$ equals `spectrogramEntire φ f` everywhere on $\mathbb{C}^{2d}$. -/
theorem eq_spectrogramEntire_of_differentiable_of_realRestriction {d : ℕ} {a b : Fin d → ℝ}
    {φ : (Fin d → ℂ) → ℂ} (ha : ∀ j, 0 < a j) (hφ : MemAnisotropicEntire a b φ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) {F : (Fin (2 * d) → ℂ) → ℂ}
    (hF : Differentiable ℂ F)
    (hreal : ∀ x ω : Fin d → ℝ,
      realRestriction F (phaseSpaceLinearEquiv d (x, ω)) =
        ((‖Gabor.Euclidean.stft
            (anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩)
            f (WithLp.toLp 2 x) (WithLp.toLp 2 ω)‖ ^ 2 : ℝ) : ℂ)) :
    F = spectrogramEntire φ f := by
  rw [← sub_eq_zero]
  refine eq_zero_of_differentiable_of_realRestriction_eq_zero
    (hF.sub (differentiable_spectrogramEntire ha hφ f)) ?_
  ext v; obtain ⟨⟨x, ω⟩, rfl⟩ := (phaseSpaceLinearEquiv d).surjective v
  rw [realRestriction_sub, Pi.sub_apply, Pi.zero_apply, hreal x ω,
    realRestriction_spectrogramEntire ha hφ f x ω, sub_self]

/-- **Holomorphic spectrogram growth inclusion**: if `∀ j, 0 < a j`, `∀ j, 0 < b j`, and
$\varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$, then for every $f \in L^2(\mathbb{R}^d)$,
`spectrogramEntire φ f` belongs to $\mathcal{O}^{(2 b, 2 \pi^2 / a)}(\mathbb{C}^{2d})$. -/
theorem memQuadraticEntire_spectrogramEntire {d : ℕ} {a b : Fin d → ℝ} {φ : (Fin d → ℂ) → ℂ}
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hφ : MemAnisotropicEntire a b φ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemQuadraticEntire (phaseDiagVec (fun j ↦ 2 * b j) (fun j ↦ 2 * Real.pi ^ 2 / a j))
      (spectrogramEntire φ f) := by
  rw [memQuadraticEntire_iff]
  rcases (memAnisotropicEntire_def a b φ).mp hφ with ⟨hφ_diff, C, hC, hφ_bound⟩
  let K₀ : ℝ := ‖f‖ * C * (∏ j, Real.sqrt (Real.pi / (2 * a j))) ^ (1 / 2 : ℝ)
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg (mul_nonneg (norm_nonneg f) hC.le)
    (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _) _)
  refine ⟨differentiable_spectrogramEntire ha hφ f, max (K₀ ^ 2) 1, by positivity, fun w ↦ ?_⟩
  have hb1 := (norm_integral_le_integral_norm _).trans
    (stftEntire_integrand_bound ha hφ_diff C hC hφ_bound f w).2
  have hb2 : ‖schwarzReflect (stftEntire φ f) w‖ ≤ K₀ * Real.exp (∑ j,
      (b j * (fstComplexPhase (star w) j).im ^ 2 +
        Real.pi ^ 2 / a j * (sndComplexPhase (star w) j).im ^ 2 +
        2 * Real.pi * (fstComplexPhase (star w) j).re * (sndComplexPhase (star w) j).im)) := by
    rw [schwarzReflect_apply, norm_star]
    exact (norm_integral_le_integral_norm _).trans
      (stftEntire_integrand_bound ha hφ_diff C hC hφ_bound f (star w)).2
  have hcancel : (∑ j, (b j * (fstComplexPhase w j).im ^ 2 +
        Real.pi ^ 2 / a j * (sndComplexPhase w j).im ^ 2 +
        2 * Real.pi * (fstComplexPhase w j).re * (sndComplexPhase w j).im)) +
      (∑ j, (b j * (fstComplexPhase (star w) j).im ^ 2 +
        Real.pi ^ 2 / a j * (sndComplexPhase (star w) j).im ^ 2 +
        2 * Real.pi * (fstComplexPhase (star w) j).re * (sndComplexPhase (star w) j).im)) =
      ∑ j, (2 * b j * (fstComplexPhase w j).im ^ 2 +
        (2 * Real.pi ^ 2 / a j) * (sndComplexPhase w j).im ^ 2) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [fstComplexPhase_apply, sndComplexPhase_apply, Pi.star_apply, Complex.star_def,
        Complex.conj_re, Complex.conj_im]; ring
  have him_le : (∑ j, (2 * b j * (fstComplexPhase w j).im ^ 2 +
        (2 * Real.pi ^ 2 / a j) * (sndComplexPhase w j).im ^ 2)) ≤
      ∑ i : Fin (2 * d),
        phaseDiagVec (fun j ↦ 2 * b j) (fun j ↦ 2 * Real.pi ^ 2 / a j) i * ‖w i‖ ^ 2 := by
    rw [Finset.sum_add_distrib, ← sum_phaseDiagVec_norm_sq]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
    · refine mul_le_mul_of_nonneg_left ?_ (by linarith [hb j])
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) (ha j).le)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  calc ‖spectrogramEntire φ f w‖
      = ‖stftEntire φ f w‖ * ‖schwarzReflect (stftEntire φ f) w‖ := norm_mul _ _
    _ ≤ (K₀ * Real.exp _) * (K₀ * Real.exp _) :=
        mul_le_mul hb1 hb2 (norm_nonneg _) (mul_nonneg hK₀_nn (Real.exp_nonneg _))
    _ = K₀ ^ 2 * Real.exp (∑ j, (2 * b j * (fstComplexPhase w j).im ^ 2 +
          (2 * Real.pi ^ 2 / a j) * (sndComplexPhase w j).im ^ 2)) := by
        rw [mul_mul_mul_comm, ← sq, ← Real.exp_add, hcancel]
    _ ≤ max (K₀ ^ 2) 1 * Real.exp (∑ i : Fin (2 * d),
          phaseDiagVec (fun j ↦ 2 * b j) (fun j ↦ 2 * Real.pi ^ 2 / a j) i * ‖w i‖ ^ 2) :=
        mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr him_le) (Real.exp_nonneg _)
          (by positivity)

end SpectrogramAnalyticity

/-! ### 4. Continuum Spectrogram Uniqueness on $L^2(\mathbb{R}^d)$ -/

section ContinuumUniqueness

private lemma norm_stft_sq_mul_exp_eq_stft_mul_star {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g f : Lp ℂ 2 (volume : Measure E)) (ξ η x ω : E) :
    ((‖Gabor.Euclidean.stft g f x ω‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((⟪x, ξ⟫_ℝ : ℂ) + (⟪ω, η⟫_ℝ : ℂ))) =
      Gabor.Euclidean.stft g f x ω *
        star (Gabor.Euclidean.stft (Gabor.Euclidean.timeFreqShiftLp (-η) ξ g)
          (Gabor.Euclidean.timeFreqShiftLp (-η) ξ f) x ω) := by
  have hshift : Gabor.Euclidean.stft (Gabor.Euclidean.timeFreqShiftLp (-η) ξ g)
        (Gabor.Euclidean.timeFreqShiftLp (-η) ξ f) x ω =
      Complex.exp (2 * Real.pi * Complex.I * ((⟪x, ξ⟫_ℝ : ℂ) + (⟪ω, η⟫_ℝ : ℂ))) *
        Gabor.Euclidean.stft g f x ω := by
    rw [Gabor.Euclidean.stft_timeFreqShiftLp_left, Gabor.Euclidean.stft_timeFreqShiftLp_right]
    have hx : x + -η - -η = x := by abel
    have hω : ω + ξ - ξ = ω := by abel
    rw [hx, hω, ← mul_assoc, ← Complex.exp_add]; congr 2
    rw [inner_neg_left, real_inner_comm η ω]; push_cast; ring
  rw [hshift, star_mul']
  have hconj : star (Complex.exp (2 * Real.pi * Complex.I * ((⟪x, ξ⟫_ℝ : ℂ) + (⟪ω, η⟫_ℝ : ℂ)))) =
      Complex.exp (-2 * Real.pi * Complex.I * ((⟪x, ξ⟫_ℝ : ℂ) + (⟪ω, η⟫_ℝ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  have hnorm_sq : Gabor.Euclidean.stft g f x ω * star (Gabor.Euclidean.stft g f x ω) =
      ((‖Gabor.Euclidean.stft g f x ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, RCLike.conj_mul]; norm_cast
  rw [hconj, ← hnorm_sq]; ring

/-- Integrability of the Fourier-modulated spectrogram
$p \mapsto |V_g f(p_1, p_2)|^2 e^{-2\pi i (\langle p_1, \xi\rangle + \langle p_2, \eta\rangle)}$
over $E \times E$ for any finite-dimensional real inner product space $E$ and $g, f \in L^2(E)$. -/
theorem integrable_norm_stft_sq_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g f : Lp ℂ 2 (volume : Measure E)) (ξ η : E) :
    Integrable (fun p : E × E ↦ ((‖Gabor.Euclidean.stft g f p.1 p.2‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((⟪p.1, ξ⟫_ℝ : ℂ) + (⟪p.2, η⟫_ℝ : ℂ))))
      (volume : Measure (E × E)) := by
  simp_rw [norm_stft_sq_mul_exp_eq_stft_mul_star]
  exact Gabor.Euclidean.integrable_stft_mul_star g f _ _

/-- **Janssen--Moyal spectrogram Fourier transform formula**: on any finite-dimensional real inner
product space $E$, for $g, f \in L^2(E)$ and $\xi, \eta \in E$, the Fourier integral of
$|V_g f(x, \omega)|^2$ against $e^{-2\pi i (\langle x, \xi\rangle + \langle \omega, \eta\rangle)}$
equals $V_f f(-\eta, \xi)\,\overline{V_g g(-\eta, \xi)}$. -/
theorem integral_norm_stft_sq_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g f : Lp ℂ 2 (volume : Measure E)) (ξ η : E) :
    (∫ p : E × E, ((‖Gabor.Euclidean.stft g f p.1 p.2‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((⟪p.1, ξ⟫_ℝ : ℂ) + (⟪p.2, η⟫_ℝ : ℂ)))) =
      Gabor.Euclidean.stft f f (-η) ξ * star (Gabor.Euclidean.stft g g (-η) ξ) := by
  simp_rw [norm_stft_sq_mul_exp_eq_stft_mul_star]
  rw [Gabor.Euclidean.integral_stft_mul_star, ← Gabor.Euclidean.stft_apply,
    ← inner_conj_symm, starRingEnd_apply, ← Gabor.Euclidean.stft_apply]

private lemma measurePreserving_phaseSpaceLinearEquiv (d : ℕ) :
    MeasurePreserving (phaseSpaceLinearEquiv d) volume volume := by
  let σ : Fin d ⊕ Fin d ≃ Fin (2 * d) := finSumFinEquiv.trans (finCongr (two_mul d).symm)
  let eMeas : ((Fin d → ℝ) × (Fin d → ℝ)) ≃ᵐ (Fin (2 * d) → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ)
  have heq_e : (phaseSpaceLinearEquiv d : ((Fin d → ℝ) × (Fin d → ℝ)) → (Fin (2 * d) → ℝ)) =
      eMeas := by
    ext ⟨x, ω⟩ i
    have hσ_symm (s : Fin d ⊕ Fin d) : eMeas (x, ω) (σ s) = Sum.elim x ω s := by
      simp [eMeas, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eq_rec_constant,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]
      cases s <;> rfl
    obtain ⟨s, rfl⟩ := σ.surjective i
    rw [hσ_symm s, phaseSpaceLinearEquiv_apply]
    cases s with
    | inl j => dsimp [σ]; rw [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]
    | inr j => dsimp [σ]; rw [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]
  rw [heq_e, Measure.volume_eq_prod]
  exact (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin d ⊕ Fin d ↦ (volume : Measure ℝ))).trans
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) σ)

private lemma spectrogramEntire_self_ne_zero {d : ℕ} {a b : Fin d → ℝ} {φ : (Fin d → ℂ) → ℂ}
    (ha : ∀ j, 0 < a j) (hφ : MemAnisotropicEntire a b φ) (hφ_ne : φ ≠ 0) :
    spectrogramEntire φ
        (anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩) ≠ 0 := by
  let φLp := anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩
  have hφLp_ne : φLp ≠ 0 := mt (anisotropicEntireToEuclideanLp_eq_zero_iff ha _).mp hφ_ne
  intro hzero
  have h0 := realRestriction_spectrogramEntire ha hφ φLp 0 0
  have htoLp0 : WithLp.toLp 2 (0 : Fin d → ℝ) = (0 : EuclideanSpace ℝ (Fin d)) := rfl
  rw [hzero, realRestriction_zero, Pi.zero_apply, htoLp0, Gabor.Euclidean.stft_zero_zero] at h0
  exact hφLp_ne (inner_self_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp h0.symm))))

/-- **Almost-everywhere non-vanishing of the auto-STFT**: for any nonzero
$\varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$ with `∀ j, 0 < a j` and its $L^2(\mathbb{R}^d)$
restriction `φLp`, `stft φLp φLp p.1 p.2 ≠ 0` holds for almost every $p \in \mathbb{R}^{2d}$. -/
theorem ae_stft_self_ne_zero_of_memAnisotropicEntire {d : ℕ} {a b : Fin d → ℝ}
    {φ : (Fin d → ℂ) → ℂ} (ha : ∀ j, 0 < a j) (hφ : MemAnisotropicEntire a b φ)
    (hφ_ne : φ ≠ 0) :
    let φLp := anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
      Gabor.Euclidean.stft φLp φLp p.1 p.2 ≠ 0 := by
  intro φLp
  have hae_flat := Complex.ae_real_ne_zero_of_ne_zero (differentiable_spectrogramEntire ha hφ φLp)
    (spectrogramEntire_self_ne_zero ha hφ hφ_ne)
  have hmp_ofLp : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1.ofLp, p.2.ofLp))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (PiLp.volume_preserving_ofLp (ι := Fin d)).prod (PiLp.volume_preserving_ofLp (ι := Fin d))
  refine (((measurePreserving_phaseSpaceLinearEquiv d).comp hmp_ofLp).quasiMeasurePreserving.ae
    hae_flat).mono fun p hp hstft0 ↦ hp ?_
  dsimp only [Function.comp_def]
  rw [← realRestriction_apply (spectrogramEntire φ φLp),
    realRestriction_spectrogramEntire ha hφ φLp p.1.ofLp p.2.ofLp]
  have hto1 : WithLp.toLp 2 p.1.ofLp = p.1 := rfl
  have hto2 : WithLp.toLp 2 p.2.ofLp = p.2 := rfl
  rw [hto1, hto2, hstft0, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero]

/-- **Continuum spectrogram injectivity up to global phase**: if `∀ j, 0 < a j` and
$\varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$ is nonzero, then any $f, h \in L^2(\mathbb{R}^d)$ with
`‖stft φLp f x ω‖ = ‖stft φLp h x ω‖` for all $x, \omega \in \mathbb{R}^d$ satisfy
`Gabor.LpPhaseEquiv f h`. -/
theorem lpPhaseEquiv_of_norm_stft_eq_of_memAnisotropicEntire {d : ℕ} {a b : Fin d → ℝ}
    {φ : (Fin d → ℂ) → ℂ} (ha : ∀ j, 0 < a j) (hφ : MemAnisotropicEntire a b φ)
    (hφ_ne : φ ≠ 0) {f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (heq : ∀ x ω : EuclideanSpace ℝ (Fin d),
      ‖Gabor.Euclidean.stft
          (anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩) f x ω‖ =
        ‖Gabor.Euclidean.stft
          (anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩) h x ω‖) :
    Gabor.LpPhaseEquiv f h := by
  let φLp := anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩
  have hmul (u v : EuclideanSpace ℝ (Fin d)) :
      Gabor.Euclidean.stft f f u v * star (Gabor.Euclidean.stft φLp φLp u v) =
        Gabor.Euclidean.stft h h u v * star (Gabor.Euclidean.stft φLp φLp u v) := by
    have hf_four := integral_norm_stft_sq_fourier φLp f v (-u)
    have hh_four := integral_norm_stft_sq_fourier φLp h v (-u)
    rw [neg_neg] at hf_four hh_four
    rw [← hf_four, ← hh_four]; congr 1 with p; dsimp only [φLp]; rw [heq p.1 p.2]
  have hae_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Gabor.Euclidean.stft f f p.1 p.2) =ᵐ[volume]
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Gabor.Euclidean.stft h h p.1 p.2) :=
    (ae_stft_self_ne_zero_of_memAnisotropicEntire ha hφ hφ_ne).mono fun p hp ↦
      mul_right_cancel₀ (star_ne_zero.mpr hp) (hmul p.1 p.2)
  have hcont_eq := ((Gabor.Euclidean.continuous_stft f f).ae_eq_iff_eq volume
    (Gabor.Euclidean.continuous_stft h h)).mp hae_eq
  exact (Gabor.Euclidean.stft_self_eq_iff_lpPhaseEquiv f h).mp
    (funext fun u ↦ funext fun v ↦ congrFun hcont_eq (u, v))

/-- **Continuum phaseless STFT characterization**: for any nonzero window
$\varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$ with `∀ j, 0 < a j` and any
$f, h \in L^2(\mathbb{R}^d)$, equality of spectrogram moduli everywhere on $\mathbb{R}^{2d}$ is
equivalent to `Gabor.LpPhaseEquiv f h`. -/
theorem norm_stft_eq_iff_lpPhaseEquiv_of_memAnisotropicEntire {d : ℕ} {a b : Fin d → ℝ}
    {φ : (Fin d → ℂ) → ℂ} (ha : ∀ j, 0 < a j) (hφ : MemAnisotropicEntire a b φ)
    (hφ_ne : φ ≠ 0) (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∀ x ω : EuclideanSpace ℝ (Fin d),
      ‖Gabor.Euclidean.stft
          (anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩) f x ω‖ =
        ‖Gabor.Euclidean.stft
          (anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩) h x ω‖) ↔
      Gabor.LpPhaseEquiv f h :=
  ⟨lpPhaseEquiv_of_norm_stft_eq_of_memAnisotropicEntire ha hφ hφ_ne,
    fun hph x ω ↦ Gabor.Euclidean.norm_stft_of_lpPhaseEquiv _ hph x ω⟩

end ContinuumUniqueness

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness for holomorphic spectrogram extension**: for weights `a, b : Fin d → ℝ`
satisfying `0 < a j ≤ b j` coordinatewise, `anisotropicGaussian a` belongs to
`MemAnisotropicEntire a b`, is nonzero, and its auto-spectrogram extension
`spectrogramEntire (anisotropicGaussian a) φLp` is a nonzero element of
$\mathcal{O}^{(2b, 2\pi^2 / a)}(\mathbb{C}^{2d})$. -/
theorem memQuadraticEntire_spectrogramEntire_anisotropicGaussian {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j ≤ b j) :
    MemAnisotropicEntire a b (anisotropicGaussian a) ∧
      anisotropicGaussian a ≠ 0 ∧
      (let hφ := (memAnisotropicEntire_anisotropicGaussian a).mono (fun _ ↦ le_rfl) hab
       let φLp := anisotropicEntireToEuclideanLp ha ⟨anisotropicGaussian a,
         mem_anisotropicEntireSubmodule.mpr hφ⟩
       MemQuadraticEntire (phaseDiagVec (fun j ↦ 2 * b j) (fun j ↦ 2 * Real.pi ^ 2 / a j))
         (spectrogramEntire (anisotropicGaussian a) φLp) ∧
         spectrogramEntire (anisotropicGaussian a) φLp ≠ 0) := by
  have hφ := (memAnisotropicEntire_anisotropicGaussian a).mono (fun _ ↦ le_rfl) hab
  exact ⟨hφ, anisotropicGaussian_ne_zero a,
    memQuadraticEntire_spectrogramEntire ha (fun j ↦ (ha j).trans_le (hab j)) hφ _,
    spectrogramEntire_self_ne_zero ha hφ (anisotropicGaussian_ne_zero a)⟩

/-- **Positive phase-retrieval witness for `anisotropicGaussian`**: for `0 < a j ≤ b j`
coordinatewise, there exist distinct nonzero signals $f \neq h$ in $L^2(\mathbb{R}^d)$ whose STFT
moduli with window `anisotropicGaussian a` agree everywhere on $\mathbb{R}^{2d}$ and which satisfy
`Gabor.LpPhaseEquiv f h`. -/
theorem exists_ne_norm_stft_anisotropicGaussian_eq_and_lpPhaseEquiv {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j ≤ b j) :
    let hφ := (memAnisotropicEntire_anisotropicGaussian a).mono (fun _ ↦ le_rfl) hab
    let φLp := anisotropicEntireToEuclideanLp ha ⟨anisotropicGaussian a,
      mem_anisotropicEntireSubmodule.mpr hφ⟩
    ∃ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      f ≠ h ∧
        (∀ x ω : EuclideanSpace ℝ (Fin d),
          ‖Gabor.Euclidean.stft φLp f x ω‖ = ‖Gabor.Euclidean.stft φLp h x ω‖) ∧
        Gabor.LpPhaseEquiv f h := by
  intro hφ φLp
  have hφLp_ne : φLp ≠ 0 :=
    mt (anisotropicEntireToEuclideanLp_eq_zero_iff ha _).mp (anisotropicGaussian_ne_zero a)
  have hph : Gabor.LpPhaseEquiv (Complex.I • φLp) φLp := by
    refine Gabor.lpPhaseEquiv_iff.mpr ⟨Real.pi / 2, ?_⟩
    have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    rw [hexp]
  refine ⟨Complex.I • φLp, φLp, ?_, (norm_stft_eq_iff_lpPhaseEquiv_of_memAnisotropicEntire ha hφ
    (anisotropicGaussian_ne_zero a) (Complex.I • φLp) φLp).mpr hph, hph⟩
  intro heq
  rcases smul_eq_zero.mp (show (Complex.I - 1) • φLp = 0 by
    rw [sub_smul, one_smul, heq, sub_self]) with hI | hzero
  · have him := congrArg Complex.im hI; simp at him
  · exact hφLp_ne hzero

/-- **Sharpness of `φ ≠ 0` in continuum spectrogram uniqueness**: the zero function `φ = 0`
satisfies `MemAnisotropicEntire a b 0`, yet for `f = gaussianWindowLp (EuclideanSpace ℝ (Fin d))`
and `h = 0`, the STFT moduli with window `0` agree identically (`0 = 0`) while
`¬ Gabor.LpPhaseEquiv f h`. -/
theorem exists_memAnisotropicEntire_zero_norm_stft_eq_not_lpPhaseEquiv {d : ℕ}
    {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j) :
    ∃ φ : (Fin d → ℂ) → ℂ, ∃ hφ : MemAnisotropicEntire a b φ,
      ∃ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        (∀ x ω : EuclideanSpace ℝ (Fin d),
          ‖Gabor.Euclidean.stft
              (anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩)
              f x ω‖ =
            ‖Gabor.Euclidean.stft
              (anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩)
              h x ω‖) ∧
          ¬ Gabor.LpPhaseEquiv f h := by
  let hφ0 : MemAnisotropicEntire a b (0 : (Fin d → ℂ) → ℂ) := memAnisotropicEntire_zero a b
  refine ⟨0, hφ0, Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin d)), 0,
    fun x ω ↦ ?_, fun hph ↦ ?_⟩
  · rw [show (⟨0, mem_anisotropicEntireSubmodule.mpr hφ0⟩ : anisotropicEntireSubmodule a b) = 0 from
      rfl, map_zero, Gabor.Euclidean.stft_zero_left, Gabor.Euclidean.stft_zero_left]
  · obtain ⟨θ, hθ⟩ := Gabor.lpPhaseEquiv_iff.mp hph
    rw [smul_zero] at hθ; exact Gabor.Euclidean.gaussianWindowLp_ne_zero hθ

end Witnesses

end Papers.arxiv_2209_11127
