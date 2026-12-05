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

public import Papers.arxiv_2209_11127.MainResults
public import Papers.arxiv_2209_11127.MetaplecticCovariance

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Planar Chirped Gaussians and Deformed $\mathrm{SL}_2(\mathbb{R})$ Square-Root Lattices

This module formalizes the planar chirped-Gaussian foundation and the general
$\mathrm{SL}_2(\mathbb{R})$-deformed square-root lattice uniqueness theorems of Section 4
(`\label{sec4}`, lines 713–770) of Philipp Grohs and Lukas Liehr, *Phaseless sampling on
square-root lattices* (`arXiv:2209.11127`), establishing:
1. Planar chirped Gaussian entire and $L^2(\mathbb{R})$ windows
   $t \mapsto (2\,\mathrm{Re}\,\gamma)^{1/4} e^{-\pi \gamma t_0^2}$, weighted Young's inequality
   membership in $\mathcal{O}_a^b(\mathbb{C})$, closed-form auto-ambiguity, and exact forward and
   pullback metaplectic actions of $\mathrm{SL}_2(\mathbb{R})$ on the canonical Gaussian window
   without generator case-splitting.
2. Phaseless STFT sampling uniqueness on $\mathrm{SL}_2(\mathbb{R})$-deformed planar square-root
   lattices $\alpha S(\sqrt{\mathbb{Z}})^2$, including the sharp repaired invariant formulation,
   the column-norm $\ge 1$ paper-invariant corollary, and an unconditional theorem valid for every
   $S \in \mathrm{SL}_2(\mathbb{R})$ via weighted Young's inequality.

## Main declarations

- **Planar chirped Gaussians and metaplectic action**:
  `Papers.«arxiv-2209.11127».chirpGaussianOneEntire`,
  `Papers.«arxiv-2209.11127».memAnisotropicEntire_chirpGaussianOneEntire_of_pos`,
  `Papers.«arxiv-2209.11127».memAnisotropicEntire_chirpGaussianOneEntire`,
  `Papers.«arxiv-2209.11127».chirpGaussianOneFun`, `Papers.«arxiv-2209.11127».chirpGaussianOneLp`,
  `Papers.«arxiv-2209.11127».norm_chirpGaussianOneLp`,
  `Papers.«arxiv-2209.11127».chirpGaussianOneLp_eq_smul_anisotropicEntireToEuclideanLp`,
  `Papers.«arxiv-2209.11127».ambiguity_chirpGaussianOneLp`,
  `Papers.«arxiv-2209.11127».sl2ForwardChirp`, `Papers.«arxiv-2209.11127».sl2PullbackChirp`,
  `Papers.«arxiv-2209.11127».lpPhaseEquiv_isMetaplecticLift_sl2_gaussianWindowLp`,
  `Papers.«arxiv-2209.11127».lpPhaseEquiv_symm_isMetaplecticLift_sl2_gaussianWindowLp`,
  `Papers.«arxiv-2209.11127».lpPhaseEquiv_metaplecticLift_sl2_inv_gaussianWindowLp`.
- **Deformed `SL(2, ℝ)` square-root lattice uniqueness**:
  `Papers.«arxiv-2209.11127».sl2PullbackWidth`, `Papers.«arxiv-2209.11127».sl2PullbackShear`,
  `Papers.«arxiv-2209.11127».norm_stft_eqOn_sl2SquareRootLattice_iff_lpPhaseEquiv`,
  `Papers.«arxiv-2209.11127».norm_stft_eqOn_smul_gaussian_sl2SquareRootLattice_iff_lpPhaseEquiv`,
  `Papers.«arxiv-2209.11127».sl2UnconditionalStepBound`,
  `Papers.«arxiv-2209.11127».norm_stft_eqOn_sl2SquareRootLattice_unconditional_iff_lpPhaseEquiv`,
  and the unnormalized-Gaussian and column-norm `≥ 1` specializations
  (`norm_stft_eqOn_unnormalizedGaussian_sl2SquareRootLattice_iff_lpPhaseEquiv`,
  `norm_stft_eqOn_sl2SquareRootLattice_of_colNorm_ge_one_iff_lpPhaseEquiv`).

## Source correspondence

In `main.tex` (Section 4, `\label{sec4}`, lines 725–770):
- `\label{gen}` and `\eqref{bound_cond}` (lines 727–770, citing de Gosson Proposition 252):
  `chirpGaussianOneEntire`, `chirpGaussianOneLp`, `ambiguity_chirpGaussianOneLp`,
  `lpPhaseEquiv_isMetaplecticLift_sl2_gaussianWindowLp`,
  `lpPhaseEquiv_symm_isMetaplecticLift_sl2_gaussianWindowLp`,
  `sl2PullbackWidth`, `sl2PullbackShear`,
  `norm_stft_eqOn_sl2SquareRootLattice_iff_lpPhaseEquiv`,
  `norm_stft_eqOn_sl2SquareRootLattice_of_colNorm_ge_one_iff_lpPhaseEquiv`,
  `norm_stft_eqOn_sl2SquareRootLattice_unconditional_iff_lpPhaseEquiv`.

## Formalization notes

In `main.tex` (lines 727–770, `\label{gen}` and
`\eqref{bound_cond}`), pulling back sampling on $\alpha S(\sqrt{\mathbb{Z}})^2$ uses the inverse
metaplectic lift $U^{-1}$, yielding pullback chirp $(b^2 + d^2)^{-1}(1 + i(ab + cd))$ rather than
$(a^2 + b^2)^{-1}(1 + i(ac + bd))$, with cross-term weight $p |ab + cd|$ rather than $|ac + bd|$
and step bound $\min\{1/\sqrt{p + q}, \sqrt{p - q}\}$ rather than
$\min\{1/\sqrt{p - q}, \sqrt{p + q}\}$ (explicitly refuted in `ShearedLattices`).
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate NNReal Matrix

namespace Papers.arxiv_2209_11127

/-! ### 1. Planar Chirped Gaussians and Exact Metaplectic Action -/

section ChirpGaussian

/-- Planar chirped Gaussian entire function $z \mapsto \exp(-\pi \gamma z_0^2)$ on
$\mathbb{C}^1$. -/
def chirpGaussianOneEntire (γ : ℂ) (z : Fin 1 → ℂ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * γ * z 0 ^ 2)

/-- Definitional formula for `chirpGaussianOneEntire`. -/
theorem chirpGaussianOneEntire_def (γ : ℂ) :
    chirpGaussianOneEntire γ = fun z ↦ Complex.exp (-(Real.pi : ℂ) * γ * z 0 ^ 2) := rfl

@[simp, grind =]
theorem chirpGaussianOneEntire_apply (γ : ℂ) (z : Fin 1 → ℂ) :
    chirpGaussianOneEntire γ z = Complex.exp (-(Real.pi : ℂ) * γ * z 0 ^ 2) := rfl

/-- Every `chirpGaussianOneEntire γ` is entire on $\mathbb{C}^1$. -/
theorem differentiable_chirpGaussianOneEntire (γ : ℂ) :
    Differentiable ℂ (chirpGaussianOneEntire γ) := by
  rw [chirpGaussianOneEntire_def]
  fun_prop

/-- Every `chirpGaussianOneEntire γ` is nonzero on $\mathbb{C}^1$. -/
theorem chirpGaussianOneEntire_ne_zero (γ : ℂ) :
    chirpGaussianOneEntire γ ≠ 0 := by
  intro h0
  have hz := congrFun h0 0
  simp [chirpGaussianOneEntire_apply] at hz

/-- **Weighted Young's inequality membership for planar chirped Gaussians**: for every `γ : ℂ` and
`0 < η`, `chirpGaussianOneEntire γ` belongs to `MemAnisotropicEntire` with real-decay weight
`Real.pi * (γ.re - η * |γ.im|)` and imaginary-growth weight `Real.pi * (γ.re + |γ.im| / η)`. -/
theorem memAnisotropicEntire_chirpGaussianOneEntire_of_pos (γ : ℂ) {η : ℝ} (hη : 0 < η) :
    MemAnisotropicEntire
      (fun _ ↦ Real.pi * (γ.re - η * |γ.im|))
      (fun _ ↦ Real.pi * (γ.re + |γ.im| / η))
      (chirpGaussianOneEntire γ) := by
  refine memAnisotropicEntire_iff.mpr ⟨differentiable_chirpGaussianOneEntire γ, 1, one_pos,
    fun x y ↦ ?_⟩
  rw [one_mul, chirpGaussianOneEntire_apply, Complex.norm_exp, Fin.sum_univ_one]
  refine Real.exp_le_exp.mpr ?_
  set u := x 0
  set v := y 0
  have hsq_re : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 2).re = u ^ 2 - v ^ 2 := by
    simp [sq, Complex.mul_re]
  have hsq_im : (((u : ℂ) + (v : ℂ) * Complex.I) ^ 2).im = 2 * u * v := by
    simp [sq, Complex.mul_im]; ring
  have hexp_re : (-(Real.pi : ℂ) * γ * ((u : ℂ) + (v : ℂ) * Complex.I) ^ 2).re =
      -Real.pi * γ.re * u ^ 2 + Real.pi * γ.re * v ^ 2 + 2 * Real.pi * (γ.im * (u * v)) := by
    rw [mul_assoc, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_re, hsq_re, hsq_im]
    ring
  rw [hexp_re]
  have hyoung : 2 * (|u| * |v|) ≤ η * u ^ 2 + v ^ 2 / η := by
    have hnn : 0 ≤ (η * |u| - |v|) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
    have hid : (η * u ^ 2 + v ^ 2 / η) - 2 * (|u| * |v|) = (η * |u| - |v|) ^ 2 / η := by
      have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
      field_simp [hη.ne']
      linear_combination -η ^ 2 * hu2 - hv2
    linarith
  have cross_le : 2 * (γ.im * (u * v)) ≤ |γ.im| * (η * u ^ 2 + v ^ 2 / η) := by
    have habs : γ.im * (u * v) ≤ |γ.im| * (|u| * |v|) := by
      rw [← abs_mul, ← abs_mul]
      exact le_abs_self _
    calc 2 * (γ.im * (u * v))
        ≤ 2 * (|γ.im| * (|u| * |v|)) := by linarith
      _ = |γ.im| * (2 * (|u| * |v|)) := by ring
      _ ≤ |γ.im| * (η * u ^ 2 + v ^ 2 / η) :=
          mul_le_mul_of_nonneg_left hyoung (abs_nonneg _)
  have hpi_cross := mul_le_mul_of_nonneg_left cross_le Real.pi_pos.le
  have hexpand : -(Real.pi * (γ.re - η * |γ.im|)) * u ^ 2 +
      Real.pi * (γ.re + |γ.im| / η) * v ^ 2 =
      -Real.pi * γ.re * u ^ 2 + Real.pi * γ.re * v ^ 2 +
        Real.pi * (|γ.im| * (η * u ^ 2 + v ^ 2 / η)) := by ring
  rw [hexpand]
  linarith

/-- Unweighted Young's inequality membership (`η = 1`) for `chirpGaussianOneEntire γ`. -/
theorem memAnisotropicEntire_chirpGaussianOneEntire (γ : ℂ) :
    MemAnisotropicEntire
      (fun _ ↦ Real.pi * (γ.re - |γ.im|))
      (fun _ ↦ Real.pi * (γ.re + |γ.im|))
      (chirpGaussianOneEntire γ) := by
  simpa using memAnisotropicEntire_chirpGaussianOneEntire_of_pos γ one_pos

/-- Pointwise unit-$L^2$-normalized planar chirped Gaussian
$t \mapsto (2\,\mathrm{Re}\,\gamma)^{1/4} \exp(-\pi \gamma t_0^2)$ on
`EuclideanSpace ℝ (Fin 1)`. -/
def chirpGaussianOneFun (γ : ℂ) (t : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * γ * (t.ofLp 0 : ℂ) ^ 2)

/-- Definitional formula for `chirpGaussianOneFun`. -/
theorem chirpGaussianOneFun_def (γ : ℂ) (t : EuclideanSpace ℝ (Fin 1)) :
    chirpGaussianOneFun γ t =
      (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * γ * (t.ofLp 0 : ℂ) ^ 2) := rfl

@[simp, grind =]
theorem chirpGaussianOneFun_apply (γ : ℂ) (t : EuclideanSpace ℝ (Fin 1)) :
    chirpGaussianOneFun γ t =
      (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * γ * (t.ofLp 0 : ℂ) ^ 2) := rfl

private lemma measurePreserving_ofLp_zero :
    MeasurePreserving (fun t : EuclideanSpace ℝ (Fin 1) ↦ t.ofLp 0) volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 1))

/-- Continuity of `chirpGaussianOneFun γ` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem continuous_chirpGaussianOneFun (γ : ℂ) :
    Continuous (chirpGaussianOneFun γ) := by
  have hcoord : Continuous (fun t : EuclideanSpace ℝ (Fin 1) ↦ t.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))
  change Continuous fun t : EuclideanSpace ℝ (Fin 1) ↦
    (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * γ * (t.ofLp 0 : ℂ) ^ 2)
  fun_prop

/-- Square-integrability of `chirpGaussianOneFun γ` when `0 < γ.re`. -/
theorem memLp_chirpGaussianOneFun {γ : ℂ} (hγ : 0 < γ.re) :
    MemLp (chirpGaussianOneFun γ) 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  let g₁ : ℝ → ℂ := fun s ↦
    (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * γ * (s : ℂ) ^ 2)
  have hg₁_cont : Continuous g₁ := by dsimp [g₁]; fun_prop
  have hg₁_mem : MemLp g₁ 2 (volume : Measure ℝ) := by
    rw [← integrable_norm_rpow_iff hg₁_cont.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top]
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi * γ.re)).const_mul
        (((2 * γ.re) ^ (1 / 4 : ℝ)) ^ 2)).mono'
      (hg₁_cont.norm.rpow_const fun _ ↦ Or.inr zero_le_two).aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_two]
    dsimp [g₁]
    rw [norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Complex.norm_exp,
      ← Real.exp_nat_mul, Nat.cast_two]
    refine mul_le_mul_of_nonneg_left (le_of_eq (congrArg Real.exp ?_)) (sq_nonneg _)
    have hsq : (s : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsq, mul_assoc, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  exact hg₁_mem.comp_measurePreserving measurePreserving_ofLp_zero

/-- Unit-$L^2$-norm planar chirped Gaussian in
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))` for `0 < γ.re`. -/
def chirpGaussianOneLp {γ : ℂ} (hγ : 0 < γ.re) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  (memLp_chirpGaussianOneFun hγ).toLp (chirpGaussianOneFun γ)

/-- Definitional formula for `chirpGaussianOneLp`. -/
theorem chirpGaussianOneLp_def {γ : ℂ} (hγ : 0 < γ.re) :
    chirpGaussianOneLp hγ = (memLp_chirpGaussianOneFun hγ).toLp (chirpGaussianOneFun γ) := rfl

/-- Almost-everywhere evaluation of `chirpGaussianOneLp hγ`. -/
theorem coeFn_chirpGaussianOneLp {γ : ℂ} (hγ : 0 < γ.re) :
    ⇑(chirpGaussianOneLp hγ) =ᵐ[volume]
      fun t : EuclideanSpace ℝ (Fin 1) ↦
        (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * γ * (t.ofLp 0 : ℂ) ^ 2) :=
  (memLp_chirpGaussianOneFun hγ).coeFn_toLp

private lemma rpow_quarter_sq {r : ℝ} (hr : 0 ≤ r) :
    (r ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt r := by
  rw [← Real.rpow_natCast, Nat.cast_two, ← Real.rpow_mul hr,
    show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

/-- Exact unit $L^2$ norm of `chirpGaussianOneLp hγ`. -/
@[simp, grind =]
theorem norm_chirpGaussianOneLp {γ : ℂ} (hγ : 0 < γ.re) :
    ‖chirpGaussianOneLp hγ‖ = 1 := by
  have hsq : ‖chirpGaussianOneLp hγ‖ ^ 2 = 1 ^ 2 := by
    have hinner := L2.inner_def (𝕜 := ℂ) (chirpGaussianOneLp hγ) (chirpGaussianOneLp hγ)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at hinner
    have hae : (fun t : EuclideanSpace ℝ (Fin 1) ↦
        ⟪(chirpGaussianOneLp hγ : EuclideanSpace ℝ (Fin 1) → ℂ) t,
          (chirpGaussianOneLp hγ : EuclideanSpace ℝ (Fin 1) → ℂ) t⟫_ℂ) =ᵐ[volume]
        fun t : EuclideanSpace ℝ (Fin 1) ↦
          ((Real.sqrt (2 * γ.re) *
            Real.exp (-(2 * Real.pi * γ.re) * (t.ofLp 0) ^ 2) : ℝ) : ℂ) := by
      filter_upwards [coeFn_chirpGaussianOneLp hγ] with t ht
      rw [ht, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
      refine congrArg Complex.ofReal ?_
      rw [norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        rpow_quarter_sq (by positivity), Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_two]
      congr 1; congr 1
      have htsq : (t.ofLp 0 : ℂ) ^ 2 = (((t.ofLp 0) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [htsq, mul_assoc, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hint_ofReal : (∫ t : EuclideanSpace ℝ (Fin 1),
        ((Real.sqrt (2 * γ.re) *
          Real.exp (-(2 * Real.pi * γ.re) * (t.ofLp 0) ^ 2) : ℝ) : ℂ)) =
        (((∫ t : EuclideanSpace ℝ (Fin 1),
          Real.sqrt (2 * γ.re) *
            Real.exp (-(2 * Real.pi * γ.re) * (t.ofLp 0) ^ 2)) : ℝ) : ℂ) :=
      integral_ofReal
    rw [integral_congr_ae hae, hint_ofReal] at hinner
    let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have hmp := (show MeasurePreserving e1 volume volume from
      measurePreserving_ofLp_zero).integral_comp e1.measurableEmbedding
      (fun s : ℝ ↦ Real.sqrt (2 * γ.re) * Real.exp (-(2 * Real.pi * γ.re) * s ^ 2))
    have hint : (∫ t : EuclideanSpace ℝ (Fin 1),
        Real.sqrt (2 * γ.re) * Real.exp (-(2 * Real.pi * γ.re) * (t.ofLp 0) ^ 2)) = 1 := by
      change (∫ t : EuclideanSpace ℝ (Fin 1),
        Real.sqrt (2 * γ.re) * Real.exp (-(2 * Real.pi * γ.re) * (e1 t) ^ 2)) = 1
      rw [hmp, integral_const_mul, integral_gaussian (2 * Real.pi * γ.re)]
      have hdiv : Real.pi / (2 * Real.pi * γ.re) = (2 * γ.re)⁻¹ := by
        field_simp [Real.pi_ne_zero, hγ.ne']
      rw [hdiv, ← Real.sqrt_mul (by positivity), mul_inv_cancel₀ (by positivity), Real.sqrt_one]
    rw [hint, Complex.ofReal_one, ← Complex.ofReal_pow] at hinner
    simpa using Complex.ofReal_injective hinner
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Non-vanishing of `chirpGaussianOneLp hγ` in $L^2(\mathbb{R})$. -/
theorem chirpGaussianOneLp_ne_zero {γ : ℂ} (hγ : 0 < γ.re) :
    chirpGaussianOneLp hγ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_chirpGaussianOneLp]; exact one_ne_zero)

/-- Bridge expressing `chirpGaussianOneLp hγ` as a nonzero scalar multiple of
`anisotropicEntireToEuclideanLp` applied to `chirpGaussianOneEntire γ` whenever `0 < η` and
`η * |γ.im| < γ.re`. -/
theorem chirpGaussianOneLp_eq_smul_anisotropicEntireToEuclideanLp {γ : ℂ} (hγ : 0 < γ.re)
    {η : ℝ} (hη : 0 < η) (hη_lt : η * |γ.im| < γ.re) :
    chirpGaussianOneLp hγ =
      (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) •
        anisotropicEntireToEuclideanLp
          (fun _ : Fin 1 ↦ mul_pos Real.pi_pos (sub_pos.mpr hη_lt))
          ⟨chirpGaussianOneEntire γ,
            mem_anisotropicEntireSubmodule.mpr
              (memAnisotropicEntire_chirpGaussianOneEntire_of_pos γ hη)⟩ := by
  let ha : ∀ _ : Fin 1, 0 < Real.pi * (γ.re - η * |γ.im|) :=
    fun _ ↦ mul_pos Real.pi_pos (sub_pos.mpr hη_lt)
  let F : anisotropicEntireSubmodule
      (fun _ ↦ Real.pi * (γ.re - η * |γ.im|)) (fun _ ↦ Real.pi * (γ.re + |γ.im| / η)) :=
    ⟨chirpGaussianOneEntire γ,
      mem_anisotropicEntireSubmodule.mpr (memAnisotropicEntire_chirpGaussianOneEntire_of_pos γ hη)⟩
  apply Lp.ext
  filter_upwards [coeFn_chirpGaussianOneLp hγ,
    Lp.coeFn_smul (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) (anisotropicEntireToEuclideanLp ha F),
    coeFn_anisotropicEntireToEuclideanLp ha F] with t ht1 ht2 ht3
  rw [ht1, ht2, Pi.smul_apply, smul_eq_mul, ht3, realRestriction_apply]
  rfl

/-- **Closed-form auto-ambiguity of `chirpGaussianOneLp`**:
`A(g_γ, g_γ)(x, ω) = exp (-(π / 2) * (γ.re * x₀² + (ω₀ + γ.im * x₀)² / γ.re))`. -/
theorem ambiguity_chirpGaussianOneLp {γ : ℂ} (hγ : 0 < γ.re)
    (x ω : EuclideanSpace ℝ (Fin 1)) :
    Gabor.Euclidean.ambiguity (chirpGaussianOneLp hγ) (chirpGaussianOneLp hγ) x ω =
      Complex.exp (-((Real.pi / 2) *
        (γ.re * (x.ofLp 0) ^ 2 + (ω.ofLp 0 + γ.im * x.ofLp 0) ^ 2 / γ.re) : ℝ)) := by
  rw [chirpGaussianOneLp_def,
    Gabor.Euclidean.ambiguity_toLp_eq_ambiguityFun (memLp_chirpGaussianOneFun hγ)
      (memLp_chirpGaussianOneFun hγ),
    Gabor.Euclidean.ambiguityFun_apply]
  set u := x.ofLp 0
  set v := ω.ofLp 0
  let bq : ℂ := -2 * (Real.pi : ℂ) * (γ.re : ℂ)
  let cq : ℂ := -2 * (Real.pi : ℂ) * Complex.I * ((v : ℂ) + (γ.im : ℂ) * (u : ℂ))
  let dq : ℂ := -(Real.pi : ℂ) / 2 * (γ.re : ℂ) * (u : ℂ) ^ 2
  have hbq_re : bq.re < 0 := by
    have hb : bq = ((-2 * Real.pi * γ.re : ℝ) : ℂ) := by dsimp [bq]; push_cast; ring
    rw [hb, Complex.ofReal_re]
    nlinarith [Real.pi_pos]
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hint_eq : (∫ t : EuclideanSpace ℝ (Fin 1),
      chirpGaussianOneFun γ (t + (1 / 2 : ℝ) • x) *
        star (chirpGaussianOneFun γ (t - (1 / 2 : ℝ) • x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ))) =
      ((Real.sqrt (2 * γ.re) : ℝ) : ℂ) *
        ∫ t : EuclideanSpace ℝ (Fin 1),
          Complex.exp (bq * (e1 t : ℂ) ^ 2 + cq * (e1 t : ℂ) + dq) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have he1 : e1 t = t.ofLp 0 := rfl
    have hadd0 : (t + (1 / 2 : ℝ) • x).ofLp 0 = e1 t + u / 2 := by
      simp [he1, u]; ring
    have hsub0 : (t - (1 / 2 : ℝ) • x).ofLp 0 = e1 t - u / 2 := by
      simp [he1, u]; ring
    have hinner : (⟪t, ω⟫_ℝ : ℂ) = (e1 t : ℂ) * (v : ℂ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [he1, v, mul_comm]
    have hstar : star (chirpGaussianOneFun γ (t - (1 / 2 : ℝ) • x)) =
        (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * conj γ * ((e1 t : ℂ) - (u : ℂ) / 2) ^ 2) := by
      rw [chirpGaussianOneFun_apply, hsub0, star_mul', Complex.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj]
      congr 2
      have hreal : ((e1 t - u / 2 : ℝ) : ℂ) = (e1 t : ℂ) - (u : ℂ) / 2 := by push_cast; rfl
      rw [hreal]
      simp only [map_mul, map_neg, map_pow, map_sub, map_div₀, Complex.conj_ofReal,
        Complex.conj_ofNat]
    have hpref : (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
        ((Real.sqrt (2 * γ.re) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, rpow_quarter_sq (by positivity)]
    have hsum_γ : γ + conj γ = 2 * (γ.re : ℂ) := by simpa using Complex.add_conj γ
    have hsub_γ : γ - conj γ = 2 * (γ.im : ℂ) * Complex.I := by simpa using Complex.sub_conj γ
    dsimp only
    rw [chirpGaussianOneFun_apply, hadd0, hstar, hinner]
    calc ((((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * γ * ((e1 t + u / 2 : ℝ) : ℂ) ^ 2) *
          ((((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * conj γ * ((e1 t : ℂ) - (u : ℂ) / 2) ^ 2)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((e1 t : ℂ) * (v : ℂ))))
        = ((((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (-(Real.pi : ℂ) * γ * ((e1 t + u / 2 : ℝ) : ℂ) ^ 2) *
            Complex.exp (-(Real.pi : ℂ) * conj γ * ((e1 t : ℂ) - (u : ℂ) / 2) ^ 2) *
            Complex.exp (-2 * Real.pi * Complex.I * ((e1 t : ℂ) * (v : ℂ)))) := by ring
      _ = _ := by
          rw [hpref, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; congr 1
          dsimp [bq, cq, dq]
          push_cast
          linear_combination
            (-(Real.pi : ℂ) * ((e1 t : ℂ) ^ 2 + (u : ℂ) ^ 2 / 4)) * hsum_γ +
            (-(Real.pi : ℂ) * (e1 t : ℂ) * (u : ℂ)) * hsub_γ
  rw [hint_eq, (show MeasurePreserving e1 volume volume from
      measurePreserving_ofLp_zero).integral_comp e1.measurableEmbedding
      (fun s : ℝ ↦ Complex.exp (bq * (s : ℂ) ^ 2 + cq * (s : ℂ) + dq)),
    integral_cexp_quadratic hbq_re cq dq]
  have hnbq : (Real.pi : ℂ) / -bq = (((2 * γ.re)⁻¹ : ℝ) : ℂ) := by
    dsimp [bq]
    push_cast
    field_simp [Real.pi_ne_zero, hγ.ne']
  have hcpow : ((Real.sqrt (2 * γ.re) : ℝ) : ℂ) * (((Real.pi : ℂ) / -bq) ^ (1 / 2 : ℂ)) = 1 := by
    rw [hnbq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (by positivity), mul_inv_cancel₀ (by positivity), Real.sqrt_one,
      Complex.ofReal_one]
  rw [← mul_assoc, hcpow, one_mul]
  congr 1
  dsimp [bq, cq, dq]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hγ_ne : (γ.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  push_cast
  field_simp [hpi_ne, hγ_ne]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma sl2_row_sq_pos (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    0 < S 0 0 ^ 2 + S 0 1 ^ 2 := by
  by_contra hle
  push Not at hle
  have h00 : S 0 0 = 0 := by nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
  have h01 : S 0 1 = 0 := by nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
  have hdet := S.prop
  rw [Matrix.det_fin_two, h00, h01] at hdet
  norm_num at hdet

private lemma sl2_col_sq_pos (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    0 < S 0 1 ^ 2 + S 1 1 ^ 2 := by
  by_contra hle
  push Not at hle
  have h01 : S 0 1 = 0 := by nlinarith [sq_nonneg (S 0 1), sq_nonneg (S 1 1)]
  have h11 : S 1 1 = 0 := by nlinarith [sq_nonneg (S 0 1), sq_nonneg (S 1 1)]
  have hdet := S.prop
  rw [Matrix.det_fin_two, h01, h11] at hdet
  norm_num at hdet

/-- Forward de Gosson chirp parameter
$\gamma_{\mathrm{fwd}}(S) = (1 - i (a c + b d)) / (a^2 + b^2)$ for
$S = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$. -/
def sl2ForwardChirp (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  ((1 : ℂ) - Complex.I * ((S 0 0 * S 1 0 + S 0 1 * S 1 1 : ℝ) : ℂ)) /
    ((S 0 0 ^ 2 + S 0 1 ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `sl2ForwardChirp`. -/
theorem sl2ForwardChirp_def (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2ForwardChirp S =
      ((1 : ℂ) - Complex.I * ((S 0 0 * S 1 0 + S 0 1 * S 1 1 : ℝ) : ℂ)) /
        ((S 0 0 ^ 2 + S 0 1 ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem re_sl2ForwardChirp (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (sl2ForwardChirp S).re = (S 0 0 ^ 2 + S 0 1 ^ 2)⁻¹ := by
  rw [sl2ForwardChirp_def, Complex.div_ofReal_re]
  simp [one_div]

@[simp, grind =]
theorem im_sl2ForwardChirp (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (sl2ForwardChirp S).im = -(S 0 0 * S 1 0 + S 0 1 * S 1 1) / (S 0 0 ^ 2 + S 0 1 ^ 2) := by
  rw [sl2ForwardChirp_def, Complex.div_ofReal_im]
  simp

/-- Positivity of `(sl2ForwardChirp S).re` for every `S : Matrix.SpecialLinearGroup (Fin 2) ℝ`. -/
theorem re_sl2ForwardChirp_pos (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    0 < (sl2ForwardChirp S).re := by
  rw [re_sl2ForwardChirp]
  exact inv_pos.mpr (sl2_row_sq_pos S)

/-- Pullback chirp parameter $\gamma_{\mathrm{pb}}(S) = (1 + i (a b + c d)) / (b^2 + d^2)$
describing the inverse metaplectic action $U^{-1} g_0$ for
$S = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$. -/
def sl2PullbackChirp (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  ((1 : ℂ) + Complex.I * ((S 0 0 * S 0 1 + S 1 0 * S 1 1 : ℝ) : ℂ)) /
    ((S 0 1 ^ 2 + S 1 1 ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `sl2PullbackChirp`. -/
theorem sl2PullbackChirp_def (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2PullbackChirp S =
      ((1 : ℂ) + Complex.I * ((S 0 0 * S 0 1 + S 1 0 * S 1 1 : ℝ) : ℂ)) /
        ((S 0 1 ^ 2 + S 1 1 ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem re_sl2PullbackChirp (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (sl2PullbackChirp S).re = (S 0 1 ^ 2 + S 1 1 ^ 2)⁻¹ := by
  rw [sl2PullbackChirp_def, Complex.div_ofReal_re]
  simp [one_div]

@[simp, grind =]
theorem im_sl2PullbackChirp (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (sl2PullbackChirp S).im = (S 0 0 * S 0 1 + S 1 0 * S 1 1) / (S 0 1 ^ 2 + S 1 1 ^ 2) := by
  rw [sl2PullbackChirp_def, Complex.div_ofReal_im]
  simp

/-- Positivity of `(sl2PullbackChirp S).re` for every `S : Matrix.SpecialLinearGroup (Fin 2) ℝ`. -/
theorem re_sl2PullbackChirp_pos (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    0 < (sl2PullbackChirp S).re := by
  rw [re_sl2PullbackChirp]
  exact inv_pos.mpr (sl2_col_sq_pos S)

private lemma norm_sq_euclideanSpace_one (y : EuclideanSpace ℝ (Fin 1)) :
    ‖y‖ ^ 2 = (y.ofLp 0) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

/-- **Forward metaplectic action on the canonical Gaussian window**:
for every `S : Matrix.SpecialLinearGroup (Fin 2) ℝ` and any unitary metaplectic lift `U` of
`sl2MulEquivSymplecticGroupOne S`, `U g₀` equals `chirpGaussianOneLp (re_sl2ForwardChirp_pos S)` up
to a global unimodular phase factor. -/
theorem lpPhaseEquiv_isMetaplecticLift_sl2_gaussianWindowLp
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))}
    (hU : IsMetaplecticLift
      (sl2MulEquivSymplecticGroupOne S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) U) :
    Gabor.LpPhaseEquiv
      (U (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))))
      (chirpGaussianOneLp (re_sl2ForwardChirp_pos S)) := by
  let g₀ := Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))
  rw [← Gabor.Euclidean.ambiguity_self_eq_iff_lpPhaseEquiv]
  funext x ω
  set a := S 0 0; set b := S 0 1; set c := S 1 0; set d := S 1 1
  set u := x.ofLp 0; set v := ω.ofLp 0
  have hdet : a * d - b * c = 1 := by
    have hp := S.prop
    rwa [Matrix.det_fin_two] at hp
  let w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (WithLp.toLp 2 (fun _ ↦ d * u - b * v), WithLp.toLp 2 (fun _ ↦ -c * u + a * v))
  have hSw : symplecticAction
      (sl2MulEquivSymplecticGroupOne S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) w = (x, ω) := by
    rw [symplecticAction_sl2MulEquivSymplecticGroupOne]
    ext j <;> fin_cases j
    · simp only [sl2PhaseAction_fst, w]
      change a * (d * u - b * v) + b * (-c * u + a * v) = u
      linear_combination u * hdet
    · simp only [sl2PhaseAction_snd, w]
      change c * (d * u - b * v) + d * (-c * u + a * v) = v
      linear_combination v * hdet
  calc Gabor.Euclidean.ambiguity (U g₀) (U g₀) x ω
      = Gabor.Euclidean.ambiguity (U g₀) (U g₀)
          (symplecticAction
            (sl2MulEquivSymplecticGroupOne S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) w).1
          (symplecticAction
            (sl2MulEquivSymplecticGroupOne S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) w).2 := by
        rw [hSw]
    _ = Gabor.Euclidean.ambiguity g₀ g₀ w.1 w.2 := hU.ambiguity_symplecticAction g₀ g₀ w
    _ = Gabor.Euclidean.ambiguity (chirpGaussianOneLp (re_sl2ForwardChirp_pos S))
          (chirpGaussianOneLp (re_sl2ForwardChirp_pos S)) x ω := by
        rw [Gabor.Euclidean.ambiguity_gaussianWindowLp, ambiguity_chirpGaussianOneLp,
          norm_sq_euclideanSpace_one, norm_sq_euclideanSpace_one,
          re_sl2ForwardChirp, im_sl2ForwardChirp]
        congr 1; congr 1; congr 1; congr 1
        have hD : a ^ 2 + b ^ 2 ≠ 0 := (sl2_row_sq_pos S).ne'
        change (d * u - b * v) ^ 2 + (-c * u + a * v) ^ 2 =
          (a ^ 2 + b ^ 2)⁻¹ * u ^ 2 +
            (v + -(a * c + b * d) / (a ^ 2 + b ^ 2) * u) ^ 2 / (a ^ 2 + b ^ 2)⁻¹
        rw [div_inv_eq_mul, inv_eq_one_div]
        field_simp [hD]
        have h1 : (a * d - b * c) ^ 2 = 1 := by rw [hdet, one_pow]
        linear_combination u ^ 2 * h1

/-- **Pullback metaplectic action on the canonical Gaussian window**: for every
`S : Matrix.SpecialLinearGroup (Fin 2) ℝ` and any unitary metaplectic lift `U` of
`sl2MulEquivSymplecticGroupOne S`, `U.symm g₀` equals
`chirpGaussianOneLp (re_sl2PullbackChirp_pos S)` up to a global unimodular phase factor. -/
theorem lpPhaseEquiv_symm_isMetaplecticLift_sl2_gaussianWindowLp
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))}
    (hU : IsMetaplecticLift
      (sl2MulEquivSymplecticGroupOne S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) U) :
    Gabor.LpPhaseEquiv
      (U.symm (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))))
      (chirpGaussianOneLp (re_sl2PullbackChirp_pos S)) := by
  let g₀ := Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))
  rw [← Gabor.Euclidean.ambiguity_self_eq_iff_lpPhaseEquiv]
  funext x ω
  set a := S 0 0; set b := S 0 1; set c := S 1 0; set d := S 1 1
  set u := x.ofLp 0; set v := ω.ofLp 0
  have hdet : a * d - b * c = 1 := by
    have hp := S.prop
    rwa [Matrix.det_fin_two] at hp
  have hamb := hU.ambiguity_symplecticAction (U.symm g₀) (U.symm g₀) (x, ω)
  rw [LinearIsometryEquiv.apply_symm_apply] at hamb
  rw [← hamb, symplecticAction_sl2MulEquivSymplecticGroupOne,
    Gabor.Euclidean.ambiguity_gaussianWindowLp, ambiguity_chirpGaussianOneLp,
    norm_sq_euclideanSpace_one, norm_sq_euclideanSpace_one,
    re_sl2PullbackChirp, im_sl2PullbackChirp]
  congr 1; congr 1; congr 1; congr 1
  have hD : b ^ 2 + d ^ 2 ≠ 0 := (sl2_col_sq_pos S).ne'
  change (a * u + b * v) ^ 2 + (c * u + d * v) ^ 2 =
    (b ^ 2 + d ^ 2)⁻¹ * u ^ 2 +
      (v + (a * b + c * d) / (b ^ 2 + d ^ 2) * u) ^ 2 / (b ^ 2 + d ^ 2)⁻¹
  rw [div_inv_eq_mul, inv_eq_one_div]
  field_simp [hD]
  have h1 : (a * d - b * c) ^ 2 = 1 := by rw [hdet, one_pow]
  linear_combination u ^ 2 * h1

/-- Pullback metaplectic action via `metaplecticLift (sl2MulEquivSymplecticGroupOne S)⁻¹` on the
canonical Gaussian window. -/
theorem lpPhaseEquiv_metaplecticLift_sl2_inv_gaussianWindowLp
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    Gabor.LpPhaseEquiv
      (metaplecticLift (sl2MulEquivSymplecticGroupOne S)⁻¹
        (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))))
      (chirpGaussianOneLp (re_sl2PullbackChirp_pos S)) := by
  let MS := sl2MulEquivSymplecticGroupOne S
  have hmul : ((MS⁻¹ : Matrix.symplecticGroup (Fin 1) ℝ) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *
      (MS : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel MS)
  exact lpPhaseEquiv_symm_isMetaplecticLift_sl2_gaussianWindowLp S
    ((isMetaplecticLift_metaplecticLift MS⁻¹).symm_of_mul_eq_one hmul)

end ChirpGaussian

/-! ### 2. Deformed `SL(2, ℝ)` Square-Root Lattice Phaseless Sampling -/

section SL2DeformedSampling

/-- Pullback Gaussian width invariant $p(S) = (b^2 + d^2)^{-1}$ of
$S = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$. -/
def sl2PullbackWidth (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℝ :=
  (S 0 1 ^ 2 + S 1 1 ^ 2)⁻¹

/-- Definitional formula for `sl2PullbackWidth`. -/
theorem sl2PullbackWidth_def (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2PullbackWidth S = (S 0 1 ^ 2 + S 1 1 ^ 2)⁻¹ := rfl

/-- Evaluation formula for `sl2PullbackWidth`. -/
@[grind =]
theorem sl2PullbackWidth_apply (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2PullbackWidth S = (S 0 1 ^ 2 + S 1 1 ^ 2)⁻¹ := rfl

/-- Strict positivity of `sl2PullbackWidth S` for every
`S : Matrix.SpecialLinearGroup (Fin 2) ℝ`. -/
theorem sl2PullbackWidth_pos (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    0 < sl2PullbackWidth S :=
  inv_pos.mpr (sl2_col_sq_pos S)

/-- Pullback chirp shear invariant $q(S) = (b^2 + d^2)^{-1} |a b + c d|$ of
$S = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$. -/
def sl2PullbackShear (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℝ :=
  sl2PullbackWidth S * |S 0 0 * S 0 1 + S 1 0 * S 1 1|

/-- Definitional formula for `sl2PullbackShear`. -/
theorem sl2PullbackShear_def (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2PullbackShear S = sl2PullbackWidth S * |S 0 0 * S 0 1 + S 1 0 * S 1 1| := rfl

/-- Evaluation formula for `sl2PullbackShear`. -/
@[grind =]
theorem sl2PullbackShear_apply (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2PullbackShear S = (S 0 1 ^ 2 + S 1 1 ^ 2)⁻¹ * |S 0 0 * S 0 1 + S 1 0 * S 1 1| := rfl

/-- Nonnegativity of `sl2PullbackShear S`. -/
theorem sl2PullbackShear_nonneg (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    0 ≤ sl2PullbackShear S :=
  mul_nonneg (sl2PullbackWidth_pos S).le (abs_nonneg _)

/-- Exact characterization `0 < sl2PullbackWidth S - sl2PullbackShear S ↔ |a b + c d| < 1`. -/
theorem sl2PullbackWidth_sub_sl2PullbackShear_pos_iff
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    0 < sl2PullbackWidth S - sl2PullbackShear S ↔
      |S 0 0 * S 0 1 + S 1 0 * S 1 1| < 1 := by
  rw [sl2PullbackShear_def,
    show sl2PullbackWidth S - sl2PullbackWidth S * |S 0 0 * S 0 1 + S 1 0 * S 1 1| =
      sl2PullbackWidth S * (1 - |S 0 0 * S 0 1 + S 1 0 * S 1 1|) by ring,
    mul_pos_iff_of_pos_left (sl2PullbackWidth_pos S), sub_pos]

/-- Equality of STFT magnitudes for global phase-equivalent left windows. -/
theorem norm_stft_of_lpPhaseEquiv_left {d : ℕ}
    {g₁ g₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg : Gabor.LpPhaseEquiv g₁ g₂)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x ω : EuclideanSpace ℝ (Fin d)) :
    ‖Gabor.Euclidean.stft g₁ f x ω‖ = ‖Gabor.Euclidean.stft g₂ f x ω‖ := by
  obtain ⟨θ, rfl⟩ := Gabor.lpPhaseEquiv_iff.mp hg
  rw [Gabor.Euclidean.stft_smul_left, norm_mul, norm_star, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma mem_phaseIsoSquareRootLattice_one_iff {α : ℝ} {q : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    q ∈ phaseIsoSquareRootLattice 1 α ↔ (q.1 0, q.2 0) ∈ sl2SquareRootLattice α 1 := by
  rw [mem_phaseIsoSquareRootLattice_iff, sl2SquareRootLattice_one, Set.mem_prod]
  exact and_congr Unique.forall_iff Unique.forall_iff

/-- Symplectic pullback equivalence of STFT magnitude agreement from `sl2SquareRootLattice α S`
to `phaseIsoSquareRootLattice 1 α`. -/
theorem norm_stft_eqOn_sl2SquareRootLattice_iff_pullback (α : ℝ)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))}
    (hU : IsMetaplecticLift
      (sl2MulEquivSymplecticGroupOne S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) U)
    (g f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α S,
      ‖Gabor.Euclidean.stft g f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft g h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
    (∀ q ∈ phaseIsoSquareRootLattice 1 α,
      ‖Gabor.Euclidean.stft (U.symm g) (U.symm f) (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖ =
        ‖Gabor.Euclidean.stft (U.symm g) (U.symm h) (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖) := by
  rw [← image_sl2PhaseAction_sl2SquareRootLattice_one α S]
  constructor
  · intro heq q hq
    have hw : (q.1 0, q.2 0) ∈ sl2SquareRootLattice α 1 :=
      mem_phaseIsoSquareRootLattice_one_iff.mp hq
    have hz := heq (sl2PhaseAction S (q.1 0, q.2 0)) ⟨(q.1 0, q.2 0), hw, rfl⟩
    have hact : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (sl2PhaseAction S (q.1 0, q.2 0)).1),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (sl2PhaseAction S (q.1 0, q.2 0)).2)) =
        symplecticAction
          (sl2MulEquivSymplecticGroupOne S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
          (WithLp.toLp 2 q.1, WithLp.toLp 2 q.2) := by
      rw [symplecticAction_sl2MulEquivSymplecticGroupOne]
    have hf := hU.norm_stft_symm g f (WithLp.toLp 2 q.1, WithLp.toLp 2 q.2)
    have hh := hU.norm_stft_symm g h (WithLp.toLp 2 q.1, WithLp.toLp 2 q.2)
    rw [← hact] at hf hh
    exact hf.symm.trans (hz.trans hh)
  · rintro heq _ ⟨w, hw, rfl⟩
    let q : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ w.1, fun _ ↦ w.2)
    have hq : q ∈ phaseIsoSquareRootLattice 1 α :=
      mem_phaseIsoSquareRootLattice_one_iff.mpr hw
    have hact : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (sl2PhaseAction S w).1),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (sl2PhaseAction S w).2)) =
        symplecticAction
          (sl2MulEquivSymplecticGroupOne S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
          (WithLp.toLp 2 q.1, WithLp.toLp 2 q.2) := by
      rw [symplecticAction_sl2MulEquivSymplecticGroupOne]
    have hf := hU.norm_stft_symm g f (WithLp.toLp 2 q.1, WithLp.toLp 2 q.2)
    have hh := hU.norm_stft_symm g h (WithLp.toLp 2 q.1, WithLp.toLp 2 q.2)
    rw [← hact] at hf hh
    exact hf.trans ((heq q hq).trans hh.symm)

private lemma norm_stft_eqOn_sl2_of_pos_eta (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {η α : ℝ} (hη : 0 < η) (hη_lt : η * sl2PullbackShear S < sl2PullbackWidth S) (hα : 0 < α)
    (hα_b : α < (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
      (1 / Real.sqrt (sl2PullbackWidth S + sl2PullbackShear S / η)))
    (hα_a : α < (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
      Real.sqrt (sl2PullbackWidth S - η * sl2PullbackShear S))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α S,
      ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h := by
  let g₀ := Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))
  let MS := sl2MulEquivSymplecticGroupOne S
  let U := metaplecticLift MS
  have hU := isMetaplecticLift_metaplecticLift MS
  let γ := sl2PullbackChirp S
  have hγ_re : γ.re = sl2PullbackWidth S := re_sl2PullbackChirp S
  have hγ_im : |γ.im| = sl2PullbackShear S := by
    rw [im_sl2PullbackChirp, abs_div, abs_of_pos (sl2_col_sq_pos S), sl2PullbackShear_apply,
      div_eq_inv_mul]
  have hη_γ : η * |γ.im| < γ.re := by rwa [hγ_re, hγ_im]
  have hph_g := lpPhaseEquiv_symm_isMetaplecticLift_sl2_gaussianWindowLp S hU
  rw [norm_stft_eqOn_sl2SquareRootLattice_iff_pullback α S hU g₀ f h,
    ← lpPhaseEquiv_linearIsometryEquiv_iff U.symm]
  have hcongr_g : (∀ q ∈ phaseIsoSquareRootLattice 1 α,
      ‖Gabor.Euclidean.stft (U.symm g₀) (U.symm f) (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖ =
        ‖Gabor.Euclidean.stft (U.symm g₀) (U.symm h) (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖) ↔
      (∀ q ∈ phaseRectSquareRootLattice (fun _ : Fin 1 ↦ α) (fun _ ↦ α),
        ‖Gabor.Euclidean.stft (chirpGaussianOneLp (re_sl2PullbackChirp_pos S)) (U.symm f)
            (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖ =
          ‖Gabor.Euclidean.stft (chirpGaussianOneLp (re_sl2PullbackChirp_pos S)) (U.symm h)
            (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖) := by
    rw [phaseIsoSquareRootLattice_def]
    refine forall₂_congr fun q _ ↦ ?_
    rw [norm_stft_of_lpPhaseEquiv_left hph_g, norm_stft_of_lpPhaseEquiv_left hph_g]
  rw [hcongr_g]
  let ha : ∀ _ : Fin 1, 0 < Real.pi * (γ.re - η * |γ.im|) :=
    fun _ ↦ mul_pos Real.pi_pos (sub_pos.mpr hη_γ)
  have hb_pos : ∀ _ : Fin 1, 0 < Real.pi * (γ.re + |γ.im| / η) := fun _ ↦ by
    have hpos : 0 < γ.re + |γ.im| / η :=
      add_pos_of_pos_of_nonneg (re_sl2PullbackChirp_pos S) (div_nonneg (abs_nonneg _) hη.le)
    exact mul_pos Real.pi_pos hpos
  let F : anisotropicEntireSubmodule
      (fun _ ↦ Real.pi * (γ.re - η * |γ.im|)) (fun _ ↦ Real.pi * (γ.re + |γ.im| / η)) :=
    ⟨chirpGaussianOneEntire γ,
      mem_anisotropicEntireSubmodule.mpr (memAnisotropicEntire_chirpGaussianOneEntire_of_pos γ hη)⟩
  let c_γ : ℂ := (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
  have hc_ne : ‖c_γ‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (mul_pos two_pos (re_sl2PullbackChirp_pos S)) _).ne')
  have hbridge := chirpGaussianOneLp_eq_smul_anisotropicEntireToEuclideanLp
    (re_sl2PullbackChirp_pos S) hη hη_γ
  have hcancel : (∀ q ∈ phaseRectSquareRootLattice (fun _ : Fin 1 ↦ α) (fun _ ↦ α),
      ‖Gabor.Euclidean.stft (chirpGaussianOneLp (re_sl2PullbackChirp_pos S)) (U.symm f)
          (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖ =
        ‖Gabor.Euclidean.stft (chirpGaussianOneLp (re_sl2PullbackChirp_pos S)) (U.symm h)
          (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖) ↔
      (∀ q ∈ phaseRectSquareRootLattice (fun _ : Fin 1 ↦ α) (fun _ ↦ α),
        ‖Gabor.Euclidean.stft (anisotropicEntireToEuclideanLp ha F) (U.symm f)
            (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖ =
          ‖Gabor.Euclidean.stft (anisotropicEntireToEuclideanLp ha F) (U.symm h)
            (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖) := by
    refine forall₂_congr fun q _ ↦ ?_
    rw [hbridge, Gabor.Euclidean.stft_smul_left, Gabor.Euclidean.stft_smul_left,
      norm_mul, norm_mul, norm_star]
    exact mul_right_inj' hc_ne
  rw [hcancel]
  refine norm_stft_eqOn_phaseRectSquareRootLattice_iff_lpPhaseEquiv ha hb_pos
    (mem_anisotropicEntireSubmodule.mp F.prop) (chirpGaussianOneEntire_ne_zero γ)
    (fun _ ↦ hα) (fun _ ↦ hα) (fun _ ↦ ?_) (fun _ ↦ ?_) (U.symm f) (U.symm h)
  · have hpos_pq : 0 < sl2PullbackWidth S + sl2PullbackShear S / η :=
      add_pos_of_pos_of_nonneg (sl2PullbackWidth_pos S)
        (div_nonneg (sl2PullbackShear_nonneg S) hη.le)
    have hsqrt_eq : (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
        (1 / Real.sqrt (sl2PullbackWidth S + sl2PullbackShear S / η)) =
        Real.sqrt (1 / (2 * (Real.pi * (γ.re + |γ.im| / η)) * Real.exp 1)) := by
      rw [hγ_re, hγ_im, one_div, one_div, ← Real.sqrt_inv, ← Real.sqrt_inv,
        ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne', hpos_pq.ne']
    rwa [← hsqrt_eq]
  · have hpos_sub : 0 < sl2PullbackWidth S - η * sl2PullbackShear S := sub_pos.mpr hη_lt
    have hsqrt_eq : (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
        Real.sqrt (sl2PullbackWidth S - η * sl2PullbackShear S) =
        Real.sqrt (Real.pi * (γ.re - η * |γ.im|) / (2 * Real.pi ^ 2 * Real.exp 1)) := by
      rw [hγ_re, hγ_im, one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne']
    rwa [← hsqrt_eq]

/-- **Deformed $\mathrm{SL}_2(\mathbb{R})$ square-root lattice phaseless sampling uniqueness**:
for `S : Matrix.SpecialLinearGroup (Fin 2) ℝ` satisfying
`0 < sl2PullbackWidth S - sl2PullbackShear S` (equivalently `|a b + c d| < 1`) and step size
`0 < α < (1 / √(2πe)) * min (1 / √(p + q)) (√(p - q))`, two signals `f, h ∈ L²(ℝ)` have equal
Gaussian STFT magnitudes on `sl2SquareRootLattice α S` if and only if `Gabor.LpPhaseEquiv f h`. -/
theorem norm_stft_eqOn_sl2SquareRootLattice_iff_lpPhaseEquiv
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hpq : 0 < sl2PullbackWidth S - sl2PullbackShear S) {α : ℝ} (hα : 0 < α)
    (hα_lt : α < (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
      min (1 / Real.sqrt (sl2PullbackWidth S + sl2PullbackShear S))
        (Real.sqrt (sl2PullbackWidth S - sl2PullbackShear S)))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α S,
      ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h := by
  have hc_pos : 0 < 1 / Real.sqrt (2 * Real.pi * Real.exp 1) := by positivity
  rw [mul_min_of_nonneg _ _ hc_pos.le, lt_min_iff] at hα_lt
  exact norm_stft_eqOn_sl2_of_pos_eta S one_pos (by linarith) hα
    (by simpa using hα_lt.1) (by simpa using hα_lt.2) f h

/-- Nonzero-rescaled Gaussian window corollary of
`norm_stft_eqOn_sl2SquareRootLattice_iff_lpPhaseEquiv` for `c₀ • g₀` (`c₀ ≠ 0`). -/
theorem norm_stft_eqOn_smul_gaussian_sl2SquareRootLattice_iff_lpPhaseEquiv
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hpq : 0 < sl2PullbackWidth S - sl2PullbackShear S)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {α : ℝ} (hα : 0 < α)
    (hα_lt : α < (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
      min (1 / Real.sqrt (sl2PullbackWidth S + sl2PullbackShear S))
        (Real.sqrt (sl2PullbackWidth S - sl2PullbackShear S)))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α S,
      ‖Gabor.Euclidean.stft
          (c₀ • Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft
          (c₀ • Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h := by
  have hc_norm : ‖c₀‖ ≠ 0 := norm_ne_zero_iff.mpr hc₀
  have hcongr : (∀ z ∈ sl2SquareRootLattice α S,
      ‖Gabor.Euclidean.stft
          (c₀ • Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft
          (c₀ • Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      (∀ z ∈ sl2SquareRootLattice α S,
        ‖Gabor.Euclidean.stft
            (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
            (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
          ‖Gabor.Euclidean.stft
            (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
            (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) := by
    refine forall₂_congr fun z _ ↦ ?_
    rw [Gabor.Euclidean.stft_smul_left, Gabor.Euclidean.stft_smul_left, norm_mul, norm_mul,
      norm_star]
    exact mul_right_inj' hc_norm
  rw [hcongr]
  exact norm_stft_eqOn_sl2SquareRootLattice_iff_lpPhaseEquiv S hpq hα hα_lt f h

private lemma unnormalizedGaussian_eq_smul_gaussianWindowLp :
    anisotropicEntireToEuclideanLp (fun _ : Fin 1 ↦ Real.pi_pos)
      ⟨anisotropicGaussian (fun _ ↦ Real.pi),
        anisotropicGaussian_mem_anisotropicEntireSubmodule (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)⟩ =
      ((((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ : ℝ) : ℂ) •
        Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1)) := by
  let F : anisotropicEntireSubmodule (fun _ : Fin 1 ↦ Real.pi) (fun _ ↦ Real.pi) :=
    ⟨anisotropicGaussian (fun _ ↦ Real.pi),
      anisotropicGaussian_mem_anisotropicEntireSubmodule (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)⟩
  let c₀ : ℂ := ((((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ : ℝ) : ℂ)
  apply Lp.ext
  filter_upwards [coeFn_anisotropicEntireToEuclideanLp (fun _ : Fin 1 ↦ Real.pi_pos) F,
    Lp.coeFn_smul c₀ (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))),
    Gabor.Euclidean.coeFn_gaussianWindowLp (E := EuclideanSpace ℝ (Fin 1))] with t ht1 ht2 ht3
  rw [ht1, ht2, Pi.smul_apply, smul_eq_mul, ht3, Gabor.Euclidean.gaussianWindow_apply,
    realRestriction_anisotropicGaussian, Fin.sum_univ_one, norm_sq_euclideanSpace_one,
    finrank_euclideanSpace, Fintype.card_fin, Nat.cast_one]
  dsimp [c₀]
  have h2_ne : ((2 : ℝ) ^ (1 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h2_ne, Complex.ofReal_one, one_mul,
    Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Unnormalized Gaussian window ($t \mapsto e^{-\pi t^2}$) specialization of
`norm_stft_eqOn_sl2SquareRootLattice_iff_lpPhaseEquiv`. -/
theorem norm_stft_eqOn_unnormalizedGaussian_sl2SquareRootLattice_iff_lpPhaseEquiv
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hpq : 0 < sl2PullbackWidth S - sl2PullbackShear S) {α : ℝ} (hα : 0 < α)
    (hα_lt : α < (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
      min (1 / Real.sqrt (sl2PullbackWidth S + sl2PullbackShear S))
        (Real.sqrt (sl2PullbackWidth S - sl2PullbackShear S)))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α S,
      ‖Gabor.Euclidean.stft
          (anisotropicEntireToEuclideanLp (fun _ : Fin 1 ↦ Real.pi_pos)
            ⟨anisotropicGaussian (fun _ ↦ Real.pi),
              anisotropicGaussian_mem_anisotropicEntireSubmodule
                (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)⟩) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft
          (anisotropicEntireToEuclideanLp (fun _ : Fin 1 ↦ Real.pi_pos)
            ⟨anisotropicGaussian (fun _ ↦ Real.pi),
              anisotropicGaussian_mem_anisotropicEntireSubmodule
                (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)⟩) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h := by
  rw [unnormalizedGaussian_eq_smul_gaussianWindowLp]
  refine norm_stft_eqOn_smul_gaussian_sl2SquareRootLattice_iff_lpPhaseEquiv S hpq ?_ hα hα_lt f h
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.rpow_pos_of_pos two_pos _).ne')

/-- **Column-norm $\ge 1$ corollary**: when `1 ≤ S 0 1 ^ 2 + S 1 1 ^ 2` (so `p₀ = (b² + d²)⁻¹ ≤ 1`),
the unrescaled shear parameter `q₀ = |a b + c d|` dominates `sl2PullbackShear S` and yields
uniqueness on `sl2SquareRootLattice α S` whenever `0 < p₀ - q₀` and
`0 < α < (1 / √(2πe)) * min (1 / √(p₀ + q₀)) (√(p₀ - q₀))`. -/
theorem norm_stft_eqOn_sl2SquareRootLattice_of_colNorm_ge_one_iff_lpPhaseEquiv
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcol : 1 ≤ S 0 1 ^ 2 + S 1 1 ^ 2)
    (hpq₀ : 0 < (S 0 1 ^ 2 + S 1 1 ^ 2)⁻¹ - |S 0 0 * S 0 1 + S 1 0 * S 1 1|)
    {α : ℝ} (hα : 0 < α)
    (hα_lt : α < (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
      min (1 / Real.sqrt ((S 0 1 ^ 2 + S 1 1 ^ 2)⁻¹ + |S 0 0 * S 0 1 + S 1 0 * S 1 1|))
        (Real.sqrt ((S 0 1 ^ 2 + S 1 1 ^ 2)⁻¹ - |S 0 0 * S 0 1 + S 1 0 * S 1 1|)))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α S,
      ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h := by
  have hp_le_one : sl2PullbackWidth S ≤ 1 := inv_le_one_of_one_le₀ hcol
  have hq_le : sl2PullbackShear S ≤ |S 0 0 * S 0 1 + S 1 0 * S 1 1| := by
    rw [sl2PullbackShear_def]
    exact mul_le_of_le_one_left (abs_nonneg _) hp_le_one
  have hpq : 0 < sl2PullbackWidth S - sl2PullbackShear S := by
    rw [sl2PullbackWidth_apply]
    linarith
  refine norm_stft_eqOn_sl2SquareRootLattice_iff_lpPhaseEquiv S hpq hα (hα_lt.trans_le ?_) f h
  refine mul_le_mul_of_nonneg_left (min_le_min ?_ ?_) (by positivity)
  · have hpos_sum : 0 < sl2PullbackWidth S + sl2PullbackShear S :=
      add_pos_of_pos_of_nonneg (sl2PullbackWidth_pos S) (sl2PullbackShear_nonneg S)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos_sum)
      (Real.sqrt_le_sqrt (by rw [sl2PullbackWidth_apply]; linarith))
  · exact Real.sqrt_le_sqrt (by rw [sl2PullbackWidth_apply]; linarith)

/-- Unconditional positive step-size threshold for arbitrary $S \in \mathrm{SL}_2(\mathbb{R})$,
obtained from weighted Young's inequality with $\eta = (1 + 2 |a b + c d|)^{-1}$. -/
def sl2UnconditionalStepBound (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
    min
      (1 / Real.sqrt (sl2PullbackWidth S *
        (1 + |S 0 0 * S 0 1 + S 1 0 * S 1 1| * (1 + 2 * |S 0 0 * S 0 1 + S 1 0 * S 1 1|))))
      (Real.sqrt (sl2PullbackWidth S *
        ((1 + |S 0 0 * S 0 1 + S 1 0 * S 1 1|) / (1 + 2 * |S 0 0 * S 0 1 + S 1 0 * S 1 1|))))

/-- Definitional formula for `sl2UnconditionalStepBound`. -/
theorem sl2UnconditionalStepBound_def (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2UnconditionalStepBound S =
      (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
        min
          (1 / Real.sqrt (sl2PullbackWidth S *
            (1 + |S 0 0 * S 0 1 + S 1 0 * S 1 1| * (1 + 2 * |S 0 0 * S 0 1 + S 1 0 * S 1 1|))))
          (Real.sqrt (sl2PullbackWidth S *
            ((1 + |S 0 0 * S 0 1 + S 1 0 * S 1 1|) /
              (1 + 2 * |S 0 0 * S 0 1 + S 1 0 * S 1 1|)))) := rfl

/-- Evaluation formula for `sl2UnconditionalStepBound`. -/
@[grind =]
theorem sl2UnconditionalStepBound_apply (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2UnconditionalStepBound S =
      (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
        min
          (1 / Real.sqrt (sl2PullbackWidth S *
            (1 + |S 0 0 * S 0 1 + S 1 0 * S 1 1| * (1 + 2 * |S 0 0 * S 0 1 + S 1 0 * S 1 1|))))
          (Real.sqrt (sl2PullbackWidth S *
            ((1 + |S 0 0 * S 0 1 + S 1 0 * S 1 1|) /
              (1 + 2 * |S 0 0 * S 0 1 + S 1 0 * S 1 1|)))) := rfl

/-- Strict positivity of `sl2UnconditionalStepBound S` for every
`S : Matrix.SpecialLinearGroup (Fin 2) ℝ`. -/
theorem sl2UnconditionalStepBound_pos (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    0 < sl2UnconditionalStepBound S := by
  rw [sl2UnconditionalStepBound_def]
  have hp := sl2PullbackWidth_pos S
  have hm : 0 ≤ |S 0 0 * S 0 1 + S 1 0 * S 1 1| := abs_nonneg _
  refine mul_pos (by positivity) (lt_min ?_ ?_)
  · exact one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hp (by positivity)))
  · exact Real.sqrt_pos.mpr (mul_pos hp (div_pos (by positivity) (by positivity)))

/-- **Unconditional $\mathrm{SL}_2(\mathbb{R})$ square-root lattice phaseless sampling uniqueness**:
for *every* `S : Matrix.SpecialLinearGroup (Fin 2) ℝ` (with no restriction on `|a b + c d|`) and
every `0 < α < sl2UnconditionalStepBound S`, Gaussian STFT magnitudes on
`sl2SquareRootLattice α S` determine signals in `L²(ℝ)` up to global phase. -/
theorem norm_stft_eqOn_sl2SquareRootLattice_unconditional_iff_lpPhaseEquiv
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) {α : ℝ} (hα : 0 < α)
    (hα_lt : α < sl2UnconditionalStepBound S)
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α S,
      ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h := by
  set m := |S 0 0 * S 0 1 + S 1 0 * S 1 1|
  have hm_nn : 0 ≤ m := abs_nonneg _
  have hd_pos : 0 < 1 + 2 * m := by positivity
  let η : ℝ := (1 + 2 * m)⁻¹
  have hη : 0 < η := inv_pos.mpr hd_pos
  have hsub_eq : sl2PullbackWidth S - η * sl2PullbackShear S =
      sl2PullbackWidth S * ((1 + m) / (1 + 2 * m)) := by
    rw [sl2PullbackShear_def]
    dsimp [η, m]
    rw [inv_eq_one_div]
    field_simp [hd_pos.ne']
    ring
  have hadd_eq : sl2PullbackWidth S + sl2PullbackShear S / η =
      sl2PullbackWidth S * (1 + m * (1 + 2 * m)) := by
    rw [sl2PullbackShear_def]
    dsimp [η, m]
    rw [div_inv_eq_mul]
    ring
  have hη_lt : η * sl2PullbackShear S < sl2PullbackWidth S := by
    rw [← sub_pos, hsub_eq]
    exact mul_pos (sl2PullbackWidth_pos S) (div_pos (by positivity) hd_pos)
  have hc_pos : 0 < 1 / Real.sqrt (2 * Real.pi * Real.exp 1) := by positivity
  rw [sl2UnconditionalStepBound_def, mul_min_of_nonneg _ _ hc_pos.le, lt_min_iff] at hα_lt
  refine norm_stft_eqOn_sl2_of_pos_eta S hη hη_lt hα ?_ ?_ f h
  · rw [hadd_eq]; exact hα_lt.1
  · rw [hsub_eq]; exact hα_lt.2

end SL2DeformedSampling

end Papers.arxiv_2209_11127
