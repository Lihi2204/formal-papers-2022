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

public import Papers.arxiv_2209_11127.ChirpGaussianDeformed

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Rotated Square-Root Lattices and Fractional Fourier Hermite Eigenfunctions

This module formalizes the rotated square-root lattice results of Section 4 (`\label{sec4}`,
lines 774–788) of Philipp Grohs and Lukas Liehr, *Phaseless sampling on square-root lattices*
(`arXiv:2209.11127`) on top of `Papers.«arxiv-2209.11127».ChirpGaussianDeformed`, establishing:
1. Counterclockwise rotation matrices $R_\theta \in \mathrm{SL}_2(\mathbb{R})$
   (`\label{eq:rotationmatrix}`), their group-homomorphism laws, symplectic orthogonality, and
   phaseless sampling uniqueness on $\alpha R_\theta(\sqrt{\mathbb{Z}})^2$ with Gaussian window.
2. Exact closed-form cross-ambiguity between the canonical Gaussian window $g_0$ and arbitrary
   $2\pi$-normalized Hermite functions $h_n$ (`n : ℕ`), proved via creation-operator integration by
   parts.
3. Unimodular eigenvalue invariance of every $2\pi$-normalized Hermite function $h_n$ under
   unitary metaplectic lifts of $R_\theta$ (fractional Fourier transform of order $\theta$),
   yielding rotated square-root lattice phaseless sampling uniqueness for arbitrary unit-norm and
   nonzero-rescaled Hermite basis windows.

## Main declarations

- `Papers.«arxiv-2209.11127».sl2Rotation`, `Papers.«arxiv-2209.11127».sl2Rotation_def`,
  `Papers.«arxiv-2209.11127».sl2Rotation_zero`, `Papers.«arxiv-2209.11127».sl2Rotation_add`,
  `Papers.«arxiv-2209.11127».sl2Rotation_neg`,
  `Papers.«arxiv-2209.11127».sl2PullbackWidth_sl2Rotation`,
  `Papers.«arxiv-2209.11127».sl2PullbackShear_sl2Rotation`,
  `Papers.«arxiv-2209.11127».sl2MulEquivSymplecticGroupOne_sl2Rotation_mem_orthogonalGroup`.
- `Papers.«arxiv-2209.11127».norm_stft_eqOn_sl2Rotation_gaussian_iff_lpPhaseEquiv`.
- `Papers.«arxiv-2209.11127».ambiguity_gaussianWindowLp_twoPiHermiteEuclideanLp`.
- `Papers.«arxiv-2209.11127».exists_unit_eigenvalue_sl2Rotation_twoPiHermiteEuclideanLp`,
  `Papers.«arxiv-2209.11127».lpPhaseEquiv_isMetaplecticLift_sl2Rotation_twoPiHermiteEuclideanLp`,
  `Papers.«arxiv-2209.11127».norm_stft_eqOn_sl2Rotation_twoPiHermite_iff_lpPhaseEquiv`,
  `Papers.«arxiv-2209.11127».norm_stft_eqOn_sl2Rotation_smul_twoPiHermite_iff_lpPhaseEquiv`.

## Source correspondence

In `main.tex` (Section 4, `\label{sec4}`, lines 774–788):
- `\label{eq:rotationmatrix}` and rotated Gaussian uniqueness (lines 774–786):
  `sl2Rotation`, `sl2MulEquivSymplecticGroupOne_sl2Rotation_mem_orthogonalGroup`,
  `norm_stft_eqOn_sl2Rotation_gaussian_iff_lpPhaseEquiv`.
- Fractional Fourier Hermite eigenfunction invariance and rotated Hermite uniqueness (lines
  787–788): `ambiguity_gaussianWindowLp_twoPiHermiteEuclideanLp`,
  `exists_unit_eigenvalue_sl2Rotation_twoPiHermiteEuclideanLp`,
  `lpPhaseEquiv_isMetaplecticLift_sl2Rotation_twoPiHermiteEuclideanLp`,
  `norm_stft_eqOn_sl2Rotation_twoPiHermite_iff_lpPhaseEquiv`,
  `norm_stft_eqOn_sl2Rotation_smul_twoPiHermite_iff_lpPhaseEquiv`.

-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate NNReal Matrix

namespace Papers.arxiv_2209_11127

/-! ### 1. Rotated Square-Root Lattices and Fractional Fourier Hermite Eigenfunctions -/

section RotatedLattices

/-- Planar counterclockwise rotation matrix
$R_\theta = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}
\in \mathrm{SL}_2(\mathbb{R})$. -/
def sl2Rotation (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]], by
    rw [Matrix.det_fin_two]
    simpa [sq] using Real.cos_sq_add_sin_sq θ⟩

/-- Definitional formula for `sl2Rotation`. -/
theorem sl2Rotation_def (θ : ℝ) :
    (sl2Rotation θ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := rfl

@[simp, grind =]
theorem sl2Rotation_zero : sl2Rotation 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Rotation_def]

@[simp, grind =]
theorem sl2Rotation_add (θ₁ θ₂ : ℝ) :
    sl2Rotation (θ₁ + θ₂) = sl2Rotation θ₁ * sl2Rotation θ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2Rotation_def, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
    ring

@[simp, grind =]
theorem sl2Rotation_neg (θ : ℝ) : sl2Rotation (-θ) = (sl2Rotation θ)⁻¹ := by
  refine mul_eq_one_iff_eq_inv.mp ?_
  rw [← sl2Rotation_add, neg_add_cancel, sl2Rotation_zero]

@[simp, grind =]
theorem sl2PullbackWidth_sl2Rotation (θ : ℝ) :
    sl2PullbackWidth (sl2Rotation θ) = 1 := by
  rw [sl2PullbackWidth_def]
  have h01 : sl2Rotation θ 0 1 = -Real.sin θ := rfl
  have h11 : sl2Rotation θ 1 1 = Real.cos θ := rfl
  rw [h01, h11, neg_sq, Real.sin_sq_add_cos_sq, inv_one]

@[simp, grind =]
theorem sl2PullbackShear_sl2Rotation (θ : ℝ) :
    sl2PullbackShear (sl2Rotation θ) = 0 := by
  rw [sl2PullbackShear_def]
  have h00 : sl2Rotation θ 0 0 = Real.cos θ := rfl
  have h01 : sl2Rotation θ 0 1 = -Real.sin θ := rfl
  have h10 : sl2Rotation θ 1 0 = Real.sin θ := rfl
  have h11 : sl2Rotation θ 1 1 = Real.cos θ := rfl
  rw [h00, h01, h10, h11]; simp [mul_comm]

/-- Membership of `(sl2MulEquivSymplecticGroupOne (sl2Rotation θ) : Matrix ...)` in
`Matrix.orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ`. -/
theorem sl2MulEquivSymplecticGroupOne_sl2Rotation_mem_orthogonalGroup (θ : ℝ) :
    (sl2MulEquivSymplecticGroupOne (sl2Rotation θ) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∈
      Matrix.orthogonalGroup (Fin 1 ⊕ Fin 1) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, coe_sl2MulEquivSymplecticGroupOne_eq_fromBlocks]
  have h00 : sl2Rotation θ 0 0 = Real.cos θ := rfl
  have h01 : sl2Rotation θ 0 1 = -Real.sin θ := rfl
  have h10 : sl2Rotation θ 1 0 = Real.sin θ := rfl
  have h11 : sl2Rotation θ 1 1 = Real.cos θ := rfl
  rw [h00, h01, h10, h11, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> fin_cases i <;> rcases j with j | j <;> fin_cases j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, not_false_eq_true, reduceCtorEq]
  · simpa [sq] using Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · simpa [sq] using Real.sin_sq_add_cos_sq θ

/-- **Rotated square-root lattice phaseless sampling with Gaussian window**:
for every `θ : ℝ` and `0 < α < √(1 / (2πe))`, Gaussian STFT magnitudes on
`sl2SquareRootLattice α (sl2Rotation θ)` determine signals in `L²(ℝ)` up to global phase. -/
theorem norm_stft_eqOn_sl2Rotation_gaussian_iff_lpPhaseEquiv (θ : ℝ) {α : ℝ} (hα : 0 < α)
    (hα_lt : α < Real.sqrt (1 / (2 * Real.pi * Real.exp 1)))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α (sl2Rotation θ),
      ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h := by
  refine norm_stft_eqOn_sl2SquareRootLattice_iff_lpPhaseEquiv (sl2Rotation θ)
    (by rw [sl2PullbackWidth_sl2Rotation, sl2PullbackShear_sl2Rotation, sub_zero]; exact one_pos)
    hα ?_ f h
  rw [sl2PullbackWidth_sl2Rotation, sl2PullbackShear_sl2Rotation, add_zero, sub_zero,
    Real.sqrt_one, div_one, min_self, mul_one, one_div]
  rwa [← Real.sqrt_inv, ← one_div]

private lemma twoPiHermiteFunction_succ_mul (n : ℕ) (t : ℝ) :
    TauCeti.twoPiHermiteFunction (n + 1) t =
      (Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ *
        (Real.sqrt (2 * Real.pi) * (t * TauCeti.twoPiHermiteFunction n t) -
          (Real.sqrt (2 * Real.pi))⁻¹ * deriv (TauCeti.twoPiHermiteFunction n) t) := by
  have h1 := TauCeti.mul_twoPiHermiteFunction n t
  have h2 := TauCeti.deriv_twoPiHermiteFunction n t
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hsqrt_pos : 0 < Real.sqrt (((n : ℝ) + 1) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq2 : Real.sqrt (2 * ((n : ℝ) + 1)) = 2 * Real.sqrt (((n : ℝ) + 1) / 2) := by
    rw [show 2 * ((n : ℝ) + 1) = 4 * (((n : ℝ) + 1) / 2) by ring,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h1' : Real.sqrt (2 * Real.pi) * (t * TauCeti.twoPiHermiteFunction n t) =
      Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.twoPiHermiteFunction (n + 1) t +
        Real.sqrt ((n : ℝ) / 2) * TauCeti.twoPiHermiteFunction (n - 1) t := by
    rw [h1]; field_simp [h2pi_pos.ne']
  have h2' : (Real.sqrt (2 * Real.pi))⁻¹ * deriv (TauCeti.twoPiHermiteFunction n) t =
      Real.sqrt ((n : ℝ) / 2) * TauCeti.twoPiHermiteFunction (n - 1) t -
        Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.twoPiHermiteFunction (n + 1) t := by
    rw [h2]; field_simp [h2pi_pos.ne']
  rw [h1', h2', hsq2]
  field_simp [hsqrt_pos.ne']
  ring

private lemma integrable_twoPiHermiteFunction_mul_exp_quadratic (n : ℕ) (c d : ℂ) :
    Integrable (fun s : ℝ ↦ (TauCeti.twoPiHermiteFunction n s : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + c * (s : ℂ) + d)) volume := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + c * (s : ℂ) + d)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hmem : MemLp g 2 (volume : Measure ℝ) := by
    rw [← integrable_norm_rpow_iff hg.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top]
    refine ((integrable_exp_neg_mul_sq Real.pi_pos).const_mul
        (Real.exp (2 * (c.re ^ 2 / (2 * Real.pi) + d.re)))).mono'
      (hg.norm.rpow_const fun _ ↦ Or.inr zero_le_two).aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_two]
    dsimp [g]
    rw [Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_two, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + c * (s : ℂ) + d).re =
        -Real.pi * s ^ 2 + c.re * s + d.re := by
      have hsq : (s : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.add_re, Complex.add_re, hsq, neg_mul, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
      change -(Real.pi * s ^ 2 - 0 * 0) + (c.re * s - c.im * 0) + d.re = _
      ring
    rw [hre]
    have hsq_nn : 0 ≤ (Real.sqrt (Real.pi / 2) * s - c.re / Real.sqrt (2 * Real.pi)) ^ 2 :=
      sq_nonneg _
    have hpi_sq1 : Real.sqrt (Real.pi / 2) ^ 2 = Real.pi / 2 :=
      Real.sq_sqrt (div_nonneg Real.pi_pos.le zero_le_two)
    have hpi_sq2 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
      Real.sq_sqrt (mul_nonneg zero_le_two Real.pi_pos.le)
    have hsqrt_prod : Real.sqrt (Real.pi / 2) * Real.sqrt (2 * Real.pi) = Real.pi := by
      rw [← Real.sqrt_mul (div_nonneg Real.pi_pos.le zero_le_two),
        show (Real.pi / 2) * (2 * Real.pi) = Real.pi ^ 2 by ring, Real.sqrt_sq Real.pi_pos.le]
    have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
    have hsqrt_id : (Real.sqrt (Real.pi / 2) * s - c.re / Real.sqrt (2 * Real.pi)) ^ 2 =
        Real.pi / 2 * s ^ 2 - c.re * s + c.re ^ 2 / (2 * Real.pi) := by
      rw [sub_sq, mul_pow, div_pow, hpi_sq1, hpi_sq2]
      calc Real.pi / 2 * s ^ 2 -
              2 * (Real.sqrt (Real.pi / 2) * s) * (c.re / Real.sqrt (2 * Real.pi)) +
            c.re ^ 2 / (2 * Real.pi)
          = Real.pi / 2 * s ^ 2 -
              2 * s * c.re * (Real.sqrt (Real.pi / 2) / Real.sqrt (2 * Real.pi)) +
            c.re ^ 2 / (2 * Real.pi) := by ring
        _ = Real.pi / 2 * s ^ 2 -
              2 * s * c.re * ((Real.sqrt (Real.pi / 2) * Real.sqrt (2 * Real.pi)) /
                Real.sqrt (2 * Real.pi) ^ 2) +
            c.re ^ 2 / (2 * Real.pi) := by field_simp [hsq_ne]
        _ = _ := by rw [hsqrt_prod, hpi_sq2]; field_simp [Real.pi_ne_zero]
    nlinarith [hsq_nn, hsqrt_id]
  exact (TauCeti.memLp_two_algebraMap_twoPiHermiteFunction (𝕜 := ℂ) n).integrable_mul hmem

private lemma integrable_mul_twoPiHermiteFunction_mul_exp_quadratic (n : ℕ) (c d : ℂ) :
    Integrable (fun s : ℝ ↦ (s : ℂ) * (TauCeti.twoPiHermiteFunction n s : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + c * (s : ℂ) + d)) volume := by
  have hfun : (fun s : ℝ ↦ (s : ℂ) * (TauCeti.twoPiHermiteFunction n s : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + c * (s : ℂ) + d)) =
      fun s : ℝ ↦
        ((Real.sqrt (((n : ℝ) + 1) / 2) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ((TauCeti.twoPiHermiteFunction (n + 1) s : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + c * (s : ℂ) + d)) +
        ((Real.sqrt ((n : ℝ) / 2) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ((TauCeti.twoPiHermiteFunction (n - 1) s : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + c * (s : ℂ) + d)) := by
    funext s
    have hmul := congrArg (fun r : ℝ ↦ (r : ℂ)) (TauCeti.mul_twoPiHermiteFunction n s)
    push_cast at hmul
    rw [hmul]; push_cast; ring
  rw [hfun]
  exact ((integrable_twoPiHermiteFunction_mul_exp_quadratic (n + 1) c d).const_mul _).add
    ((integrable_twoPiHermiteFunction_mul_exp_quadratic (n - 1) c d).const_mul _)

private lemma integrable_deriv_twoPiHermiteFunction_mul_exp_quadratic (n : ℕ) (c d : ℂ) :
    Integrable (fun s : ℝ ↦ ((deriv (TauCeti.twoPiHermiteFunction n) s : ℝ) : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + c * (s : ℂ) + d)) volume := by
  have hfun : (fun s : ℝ ↦ ((deriv (TauCeti.twoPiHermiteFunction n) s : ℝ) : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + c * (s : ℂ) + d)) =
      fun s : ℝ ↦
        ((Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ) *
          ((TauCeti.twoPiHermiteFunction (n - 1) s : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + c * (s : ℂ) + d)) -
        ((Real.sqrt (2 * Real.pi) * Real.sqrt (((n : ℝ) + 1) / 2) : ℝ) : ℂ) *
          ((TauCeti.twoPiHermiteFunction (n + 1) s : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + c * (s : ℂ) + d)) := by
    funext s
    rw [TauCeti.deriv_twoPiHermiteFunction]
    push_cast
    ring
  rw [hfun]
  exact ((integrable_twoPiHermiteFunction_mul_exp_quadratic (n - 1) c d).const_mul _).sub
    ((integrable_twoPiHermiteFunction_mul_exp_quadratic (n + 1) c d).const_mul _)

private lemma integral_mul_twoPiHermiteFunction_mul_exp_quadratic (n : ℕ) (w z : ℂ) :
    (∫ s : ℝ, (s : ℂ) * (TauCeti.twoPiHermiteFunction n s : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + w * (s : ℂ) + z)) =
      (w / (2 * Real.pi)) *
        (∫ s : ℝ, (TauCeti.twoPiHermiteFunction n s : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + w * (s : ℂ) + z)) +
        (2 * Real.pi : ℂ)⁻¹ *
          (∫ s : ℝ, ((deriv (TauCeti.twoPiHermiteFunction n) s : ℝ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + w * (s : ℂ) + z)) := by
  let u : ℝ → ℂ := fun s ↦ (TauCeti.twoPiHermiteFunction n s : ℂ)
  let u' : ℝ → ℂ := fun s ↦ ((deriv (TauCeti.twoPiHermiteFunction n) s : ℝ) : ℂ)
  let v : ℝ → ℂ := fun s ↦ Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + w * (s : ℂ) + z)
  let v' : ℝ → ℂ := fun s ↦ (-2 * (Real.pi : ℂ) * (s : ℂ) + w) * v s
  have hu : ∀ s ∈ tsupport v, HasDerivAt u (u' s) s := fun s _ ↦ by
    simpa only [u', TauCeti.deriv_twoPiHermiteFunction] using
      (TauCeti.hasDerivAt_twoPiHermiteFunction n s).ofReal_comp
  have hv : ∀ s ∈ tsupport u, HasDerivAt v (v' s) s := fun s _ ↦ by
    have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have harg : HasDerivAt (fun t : ℝ ↦ -(Real.pi : ℂ) * (t : ℂ) ^ 2 + w * (t : ℂ) + z)
        (-2 * (Real.pi : ℂ) * (s : ℂ) + w) s := by
      convert (((hid.pow 2).const_mul (-(Real.pi : ℂ))).add (hid.const_mul w)).add_const z
        using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
    simpa [v, v', mul_comm] using harg.cexp
  have huv' : Integrable (u * v') volume := by
    have heq : u * v' = fun s : ℝ ↦ (-2 * (Real.pi : ℂ)) * ((s : ℂ) * u s * v s) +
        w * (u s * v s) := by funext s; simp only [Pi.mul_apply, v']; ring
    rw [heq]
    exact ((integrable_mul_twoPiHermiteFunction_mul_exp_quadratic n w z).const_mul _).add
      ((integrable_twoPiHermiteFunction_mul_exp_quadratic n w z).const_mul _)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv'
    (integrable_deriv_twoPiHermiteFunction_mul_exp_quadratic n w z)
    (integrable_twoPiHermiteFunction_mul_exp_quadratic n w z)
  have huv'_eq : (∫ s : ℝ, u s * v' s) =
      (-2 * (Real.pi : ℂ)) * (∫ s : ℝ, (s : ℂ) * u s * v s) + w * (∫ s : ℝ, u s * v s) := by
    have hfun : (fun s : ℝ ↦ u s * v' s) = fun s : ℝ ↦
        (-2 * (Real.pi : ℂ)) * ((s : ℂ) * u s * v s) + w * (u s * v s) := by
      funext s; simp only [v']; ring
    rw [hfun, integral_add
        ((integrable_mul_twoPiHermiteFunction_mul_exp_quadratic n w z).const_mul _)
        ((integrable_twoPiHermiteFunction_mul_exp_quadratic n w z).const_mul _),
      integral_const_mul, integral_const_mul]
  have h1 : (-2 * (Real.pi : ℂ)) * (∫ s : ℝ, (s : ℂ) * u s * v s) +
      w * (∫ s : ℝ, u s * v s) = - ∫ s : ℝ, u' s * v s := by
    simpa [Pi.mul_apply, huv'_eq] using hibp
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hneg2pi : (-2 * (Real.pi : ℂ)) ≠ 0 := by
    rw [neg_mul]; exact neg_ne_zero.mpr h2pi
  calc (∫ s : ℝ, (s : ℂ) * u s * v s)
      = (-2 * (Real.pi : ℂ))⁻¹ *
          ((-2 * (Real.pi : ℂ)) * (∫ s : ℝ, (s : ℂ) * u s * v s)) :=
          (inv_mul_cancel_left₀ hneg2pi _).symm
    _ = (-2 * (Real.pi : ℂ))⁻¹ *
          ((- ∫ s : ℝ, u' s * v s) - w * (∫ s : ℝ, u s * v s)) := by
          rw [← eq_sub_of_add_eq h1]
    _ = _ := by ring

private lemma integral_twoPiHermiteFunction_mul_exp_quadratic (n : ℕ) (w z : ℂ) :
    (∫ s : ℝ, (TauCeti.twoPiHermiteFunction n s : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + w * (s : ℂ) + z)) =
      ((Real.sqrt (Real.sqrt (2 * Real.pi)) /
        (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt 2) : ℝ) : ℂ) *
        (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ * (w / (2 * Real.sqrt Real.pi : ℝ)) ^ n *
        Complex.exp (w ^ 2 / (8 * Real.pi) + z) := by
  induction n generalizing w z with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, mul_one, pow_zero]
    have hfun : (fun s : ℝ ↦ (TauCeti.twoPiHermiteFunction 0 s : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + w * (s : ℂ) + z)) =
        fun s : ℝ ↦
          ((Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
            Complex.exp ((-2 * (Real.pi : ℂ)) * (s : ℂ) ^ 2 + w * (s : ℂ) + z) := by
      funext s
      rw [TauCeti.twoPiHermiteFunction_zero, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfun, integral_const_mul,
      integral_cexp_quadratic (b := -2 * (Real.pi : ℂ))
        (by simp [Complex.neg_re, Real.pi_pos]) w z]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hhalf : (Real.pi : ℂ) / -(-2 * (Real.pi : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hpi_ne]
    rw [hhalf, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one,
      Real.sqrt_one, one_div]
    have hexp_eq : z - w ^ 2 / (4 * (-2 * (Real.pi : ℂ))) = w ^ 2 / (8 * Real.pi) + z := by
      field_simp [hpi_ne]; ring
    rw [hexp_eq]
    have hpref_c : ((Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
        ((Real.sqrt 2)⁻¹ : ℝ) =
        ((Real.sqrt (Real.sqrt (2 * Real.pi)) /
          (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [← mul_assoc, hpref_c]
    simp
  | succ n ih =>
    let u : ℝ → ℂ := fun s ↦ (TauCeti.twoPiHermiteFunction n s : ℂ)
    let u' : ℝ → ℂ := fun s ↦ ((deriv (TauCeti.twoPiHermiteFunction n) s : ℝ) : ℂ)
    let v : ℝ → ℂ := fun s ↦ Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + w * (s : ℂ) + z)
    have hrec : (fun s : ℝ ↦ (TauCeti.twoPiHermiteFunction (n + 1) s : ℂ) * v s) =
        fun s : ℝ ↦
          ((Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ : ℂ) *
            ((Real.sqrt (2 * Real.pi) : ℂ) * ((s : ℂ) * u s * v s) -
              ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (u' s * v s)) := by
      funext s
      have hs := congrArg (fun r : ℝ ↦ (r : ℂ)) (twoPiHermiteFunction_succ_mul n s)
      push_cast at hs; rw [hs]; dsimp [u, u']; ring
    have hsolve : (∫ s : ℝ, (s : ℂ) * u s * v s) =
        (w / (2 * Real.pi)) * (∫ s : ℝ, u s * v s) +
          ((2 * Real.pi : ℂ)⁻¹) * (∫ s : ℝ, u' s * v s) :=
      integral_mul_twoPiHermiteFunction_mul_exp_quadratic n w z
    rw [hrec, integral_const_mul,
      integral_sub ((integrable_mul_twoPiHermiteFunction_mul_exp_quadratic n w z).const_mul _)
        ((integrable_deriv_twoPiHermiteFunction_mul_exp_quadratic n w z).const_mul _),
      integral_const_mul, integral_const_mul, hsolve]
    have hsqrt2pi_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
    have hsq2 : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = (2 * Real.pi : ℂ) := by
      exact_mod_cast Real.sq_sqrt (mul_pos two_pos Real.pi_pos).le
    have hz : (Real.sqrt (2 * Real.pi) : ℂ) * (2 * Real.pi : ℂ)⁻¹ -
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) = 0 := by
      rw [← hsq2]; field_simp [hsqrt2pi_ne]; ring
    have hcancel_deriv :
        (Real.sqrt (2 * Real.pi) : ℂ) *
            ((w / (2 * Real.pi)) * (∫ s : ℝ, u s * v s) +
              (2 * Real.pi : ℂ)⁻¹ * (∫ s : ℝ, u' s * v s)) -
          ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (∫ s : ℝ, u' s * v s) =
        ((Real.sqrt (2 * Real.pi) : ℂ) * (w / (2 * Real.pi))) * (∫ s : ℝ, u s * v s) := by
      calc (Real.sqrt (2 * Real.pi) : ℂ) *
              ((w / (2 * Real.pi)) * (∫ s : ℝ, u s * v s) +
                (2 * Real.pi : ℂ)⁻¹ * (∫ s : ℝ, u' s * v s)) -
            ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (∫ s : ℝ, u' s * v s)
          = ((Real.sqrt (2 * Real.pi) : ℂ) * (w / (2 * Real.pi))) * (∫ s : ℝ, u s * v s) +
              ((Real.sqrt (2 * Real.pi) : ℂ) * (2 * Real.pi : ℂ)⁻¹ -
                ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)) * (∫ s : ℝ, u' s * v s) := by ring
        _ = _ := by rw [hz, zero_mul, add_zero]
    change ((Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ : ℂ) *
        ((Real.sqrt (2 * Real.pi) : ℂ) *
            ((w / (2 * Real.pi)) * (∫ s : ℝ, u s * v s) +
              (2 * Real.pi : ℂ)⁻¹ * (∫ s : ℝ, u' s * v s)) -
          ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (∫ s : ℝ, u' s * v s)) = _
    rw [hcancel_deriv]
    have ih_val := ih w z
    change (∫ s : ℝ, u s * v s) = _ at ih_val
    rw [ih_val]
    have hfac : (Real.sqrt (Nat.factorial (n + 1) : ℝ) : ℂ)⁻¹ =
        (Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹ * (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_inv]
    have hsqrt_rel : ((Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ : ℂ) *
        ((Real.sqrt (2 * Real.pi) : ℂ) * (w / (2 * Real.pi))) =
        (Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹ * (w / (2 * Real.sqrt Real.pi : ℝ)) := by
      have h2pi_sqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
        Real.sqrt_mul zero_le_two Real.pi
      have h2n_sqrt : Real.sqrt (2 * ((n : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) :=
        Real.sqrt_mul zero_le_two ((n : ℝ) + 1)
      have h2pi_eq : (2 * Real.pi : ℂ) = 2 * (Real.sqrt Real.pi : ℂ) ^ 2 := by
        exact_mod_cast (by rw [Real.sq_sqrt Real.pi_pos.le])
      have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
      have hsqpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsqn_ne : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [h2pi_sqrt, h2n_sqrt, Complex.ofReal_mul, Complex.ofReal_mul, mul_inv, h2pi_eq]
      push_cast; field_simp [hsq2_ne, hsqpi_ne, hsqn_ne]
    rw [pow_succ]
    calc ((Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ : ℂ) *
          (((Real.sqrt (2 * Real.pi) : ℂ) * (w / (2 * Real.pi))) *
            (((Real.sqrt (Real.sqrt (2 * Real.pi)) /
              (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt 2) : ℝ) : ℂ) *
              (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ *
              (w / (2 * Real.sqrt Real.pi : ℝ)) ^ n *
              Complex.exp (w ^ 2 / (8 * Real.pi) + z)))
        = (((Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ : ℂ) *
            ((Real.sqrt (2 * Real.pi) : ℂ) * (w / (2 * Real.pi)))) *
          (((Real.sqrt (Real.sqrt (2 * Real.pi)) /
            (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt 2) : ℝ) : ℂ) *
            (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ *
            (w / (2 * Real.sqrt Real.pi : ℝ)) ^ n *
            Complex.exp (w ^ 2 / (8 * Real.pi) + z)) := by ring
      _ = ((Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹ * (w / (2 * Real.sqrt Real.pi : ℝ))) *
          (((Real.sqrt (Real.sqrt (2 * Real.pi)) /
            (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt 2) : ℝ) : ℂ) *
            (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ *
            (w / (2 * Real.sqrt Real.pi : ℝ)) ^ n *
            Complex.exp (w ^ 2 / (8 * Real.pi) + z)) := by rw [hsqrt_rel]
      _ = ((Real.sqrt (Real.sqrt (2 * Real.pi)) /
            (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt 2) : ℝ) : ℂ) *
          (Real.sqrt (Nat.factorial (n + 1) : ℝ) : ℂ)⁻¹ *
          ((w / (2 * Real.sqrt Real.pi : ℝ)) ^ n * (w / (2 * Real.sqrt Real.pi : ℝ))) *
          Complex.exp (w ^ 2 / (8 * Real.pi) + z) := by rw [hfac]; ring

/-- **Exact closed-form cross-ambiguity between the canonical Gaussian `g₀` and the `n`-th
`2π`-normalized Hermite function `hₙ`** on `EuclideanSpace ℝ (Fin 1)`. -/
theorem ambiguity_gaussianWindowLp_twoPiHermiteEuclideanLp (n : ℕ)
    (x ω : EuclideanSpace ℝ (Fin 1)) :
    Gabor.Euclidean.ambiguity
        (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1)))
        (twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)) x ω =
      ((Real.sqrt (Real.sqrt (2 * Real.pi)) /
        (Real.sqrt (Real.sqrt Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) *
        (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt Real.pi : ℂ) * ((x.ofLp 0 : ℂ) - Complex.I * (ω.ofLp 0 : ℂ))) ^ n *
        Complex.exp (-((Real.pi / 2) * ((x.ofLp 0) ^ 2 + (ω.ofLp 0) ^ 2) : ℝ)) := by
  let k : Fin 1 → ℕ := fun _ ↦ n
  have hmp0 : MeasurePreserving (fun t : EuclideanSpace ℝ (Fin 1) ↦ t.ofLp 0) volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 1))
  have hg_mem := Gabor.Euclidean.memLp_two_gaussianWindow (E := EuclideanSpace ℝ (Fin 1))
  have hh_mem : MemLp (fun t : EuclideanSpace ℝ (Fin 1) ↦
      ((TauCeti.twoPiHermiteFunction n (t.ofLp 0) : ℝ) : ℂ)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    (TauCeti.memLp_two_algebraMap_twoPiHermiteFunction (𝕜 := ℂ) n).comp_measurePreserving hmp0
  have hh_eq : twoPiHermiteEuclideanLp k =
      hh_mem.toLp (fun t : EuclideanSpace ℝ (Fin 1) ↦
        ((TauCeti.twoPiHermiteFunction n (t.ofLp 0) : ℝ) : ℂ)) := by
    apply Lp.ext
    filter_upwards [coeFn_twoPiHermiteEuclideanLp k, hh_mem.coeFn_toLp] with t ht1 ht2
    rw [ht1, Fin.prod_univ_one, ht2]
  rw [hh_eq, Gabor.Euclidean.gaussianWindowLp_def,
    Gabor.Euclidean.ambiguity_toLp_eq_ambiguityFun hg_mem hh_mem,
    Gabor.Euclidean.ambiguityFun_apply,
    ← integral_sub_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1)))) _
      ((1 / 2 : ℝ) • x)]
  set u := x.ofLp 0
  set v := ω.ofLp 0
  let w : ℂ := 2 * (Real.pi : ℂ) * ((u : ℂ) - Complex.I * (v : ℂ))
  let z : ℂ := -(Real.pi : ℂ) * (u : ℂ) ^ 2 + (Real.pi : ℂ) * Complex.I * (u : ℂ) * (v : ℂ)
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hint_eq : (∫ t : EuclideanSpace ℝ (Fin 1),
      ((TauCeti.twoPiHermiteFunction n ((t - (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x).ofLp 0) : ℝ) : ℂ) *
        star (Gabor.Euclidean.gaussianWindow (t - (1 / 2 : ℝ) • x - (1 / 2 : ℝ) • x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t - (1 / 2 : ℝ) • x, ω⟫_ℝ : ℂ))) =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        ∫ t : EuclideanSpace ℝ (Fin 1),
          ((TauCeti.twoPiHermiteFunction n (e1 t) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * (e1 t : ℂ) ^ 2 + w * (e1 t : ℂ) + z) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have he1 : e1 t = t.ofLp 0 := rfl
    have h1 : t - (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = t := sub_add_cancel _ _
    have h2 : t - (1 / 2 : ℝ) • x - (1 / 2 : ℝ) • x = t - x := by
      rw [sub_sub, ← add_smul]; norm_num
    have hsub0 : (t - x).ofLp 0 = e1 t - u := rfl
    have hnorm_sub : ‖t - x‖ ^ 2 = (e1 t - u) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, hsub0]
    have hinner : (⟪t - (1 / 2 : ℝ) • x, ω⟫_ℝ : ℂ) = ((e1 t : ℂ) - (u : ℂ) / 2) * (v : ℂ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      have h0 : (t - (1 / 2 : ℝ) • x).ofLp 0 = e1 t - u / 2 := by simp [he1, u]; ring
      rw [RCLike.inner_apply, conj_trivial, h0]
      change (((ω.ofLp 0 * (e1 t - u / 2) : ℝ) : ℂ)) = _
      push_cast; dsimp [v]; ring
    dsimp only
    rw [h1, h2, Gabor.Euclidean.star_gaussianWindow, Gabor.Euclidean.gaussianWindow_apply,
      finrank_euclideanSpace, Fintype.card_fin, Nat.cast_one, hnorm_sub, hinner]
    calc ((TauCeti.twoPiHermiteFunction n (e1 t) : ℝ) : ℂ) *
          ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi * (e1 t - u) ^ 2 : ℝ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (((e1 t : ℂ) - (u : ℂ) / 2) * (v : ℂ)))
        = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            (((TauCeti.twoPiHermiteFunction n (e1 t) : ℝ) : ℂ) *
              (Complex.exp (-(Real.pi * (e1 t - u) ^ 2 : ℝ)) *
                Complex.exp
                  (-2 * Real.pi * Complex.I * (((e1 t : ℂ) - (u : ℂ) / 2) * (v : ℂ))))) := by
          ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; congr 1; dsimp [w, z]; push_cast; ring
  rw [hint_eq, (show MeasurePreserving e1 volume volume from hmp0).integral_comp
      e1.measurableEmbedding
      (fun s : ℝ ↦ ((TauCeti.twoPiHermiteFunction n s : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (s : ℂ) ^ 2 + w * (s : ℂ) + z)),
    integral_twoPiHermiteFunction_mul_exp_quadratic n w z]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq2_eq : ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) / Real.sqrt 2 = ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub two_pos]; norm_num; rw [Real.rpow_neg zero_le_two]
  have hpref : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (Real.sqrt (2 * Real.pi)) /
        (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt 2) : ℝ) : ℂ) =
      ((Real.sqrt (Real.sqrt (2 * Real.pi)) /
        (Real.sqrt (Real.sqrt Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    calc _ = (Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt (Real.sqrt Real.pi)) *
            ((2 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2) := by ring
      _ = _ := by rw [hsq2_eq]; ring
  have hw_eq : w / (2 * Real.sqrt Real.pi : ℝ) =
      (Real.sqrt Real.pi : ℂ) * ((u : ℂ) - Complex.I * (v : ℂ)) := by
    dsimp [w]
    have hpi_sq : (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) ^ 2 := by
      exact_mod_cast (Real.sq_sqrt Real.pi_pos.le).symm
    push_cast; rw [hpi_sq]; field_simp [hsqpi_ne]
  have hexp_eq : w ^ 2 / (8 * Real.pi) + z = -(((Real.pi / 2) * (u ^ 2 + v ^ 2) : ℝ) : ℂ) := by
    dsimp [w, z]
    calc (2 * (Real.pi : ℂ) * ((u : ℂ) - Complex.I * (v : ℂ))) ^ 2 / (8 * Real.pi) +
          (-(Real.pi : ℂ) * (u : ℂ) ^ 2 + (Real.pi : ℂ) * Complex.I * (u : ℂ) * (v : ℂ))
        = (Real.pi : ℂ) / 2 * ((u : ℂ) ^ 2 - 2 * Complex.I * (u : ℂ) * (v : ℂ) +
            Complex.I ^ 2 * (v : ℂ) ^ 2) -
            (Real.pi : ℂ) * (u : ℂ) ^ 2 + (Real.pi : ℂ) * Complex.I * (u : ℂ) * (v : ℂ) := by
            field_simp [hpi_ne]; ring
      _ = (Real.pi : ℂ) / 2 * ((u : ℂ) ^ 2 - 2 * Complex.I * (u : ℂ) * (v : ℂ) - (v : ℂ) ^ 2) -
            (Real.pi : ℂ) * (u : ℂ) ^ 2 + (Real.pi : ℂ) * Complex.I * (u : ℂ) * (v : ℂ) := by
            rw [Complex.I_sq]; ring
      _ = -(((Real.pi / 2) * (u ^ 2 + v ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hw_eq, hexp_eq, ← mul_assoc, ← mul_assoc, ← mul_assoc, hpref]

/-- **Fractional Fourier eigenvalue invariance of all $2\pi$-normalized Hermite functions**:
every unitary metaplectic lift `U` of `sl2MulEquivSymplecticGroupOne (sl2Rotation θ)` maps
`twoPiHermiteEuclideanLp (fun _ ↦ n)` to a unimodular multiple of itself. -/
theorem exists_unit_eigenvalue_sl2Rotation_twoPiHermiteEuclideanLp (θ : ℝ) (n : ℕ)
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))}
    (hU : IsMetaplecticLift
      (sl2MulEquivSymplecticGroupOne (sl2Rotation θ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) U) :
    ∃ ν : ℂ, ‖ν‖ = 1 ∧
      U (twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)) =
        ν • twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n) := by
  let g₀ := Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))
  let hₙ := twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)
  have hO := sl2MulEquivSymplecticGroupOne_sl2Rotation_mem_orthogonalGroup θ
  obtain ⟨φ₀, hUg₀⟩ := Gabor.lpPhaseEquiv_iff.mp
    (lpPhaseEquiv_gaussianWindowLp_of_orthogonal (sl2MulEquivSymplecticGroupOne (sl2Rotation θ))
      hO hU)
  let ν : ℂ := Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp (Complex.I * ((n : ℝ) * θ : ℂ))
  have hν_norm : ‖ν‖ = 1 := by
    dsimp [ν]
    have hntheta : Complex.I * (((n : ℕ) : ℂ) * (θ : ℂ)) =
        (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, mul_comm Complex.I (φ₀ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul,
      hntheta, Complex.norm_exp_ofReal_mul_I]
  refine ⟨ν, hν_norm, ?_⟩
  have hamb_eq : ∀ x ω : EuclideanSpace ℝ (Fin 1),
      Gabor.Euclidean.ambiguity g₀ (U hₙ) x ω = Gabor.Euclidean.ambiguity g₀ (ν • hₙ) x ω := by
    intro x ω
    let w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      (WithLp.toLp 2 (fun _ ↦ Real.cos θ * x.ofLp 0 + Real.sin θ * ω.ofLp 0),
       WithLp.toLp 2 (fun _ ↦ -Real.sin θ * x.ofLp 0 + Real.cos θ * ω.ofLp 0))
    have hSw : symplecticAction
        (sl2MulEquivSymplecticGroupOne (sl2Rotation θ) :
          Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) w = (x, ω) := by
      rw [symplecticAction_sl2MulEquivSymplecticGroupOne]
      have h00 : sl2Rotation θ 0 0 = Real.cos θ := rfl
      have h01 : sl2Rotation θ 0 1 = -Real.sin θ := rfl
      have h10 : sl2Rotation θ 1 0 = Real.sin θ := rfl
      have h11 : sl2Rotation θ 1 1 = Real.cos θ := rfl
      ext j <;> fin_cases j
      · simp only [sl2PhaseAction_fst, w, h00, h01]
        have hid := Real.cos_sq_add_sin_sq θ
        change Real.cos θ * (Real.cos θ * x.ofLp 0 + Real.sin θ * ω.ofLp 0) +
            (-Real.sin θ) * (-Real.sin θ * x.ofLp 0 + Real.cos θ * ω.ofLp 0) = x.ofLp 0
        linear_combination x.ofLp 0 * hid
      · simp only [sl2PhaseAction_snd, w, h10, h11]
        have hid := Real.cos_sq_add_sin_sq θ
        change Real.sin θ * (Real.cos θ * x.ofLp 0 + Real.sin θ * ω.ofLp 0) +
            Real.cos θ * (-Real.sin θ * x.ofLp 0 + Real.cos θ * ω.ofLp 0) = ω.ofLp 0
        linear_combination ω.ofLp 0 * hid
    have hamb_U := hU.ambiguity_symplecticAction g₀ hₙ w
    change Gabor.Euclidean.ambiguity (U g₀) (U hₙ)
      (symplecticAction (sl2MulEquivSymplecticGroupOne (sl2Rotation θ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) w).1
      (symplecticAction (sl2MulEquivSymplecticGroupOne (sl2Rotation θ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) w).2 =
      Gabor.Euclidean.ambiguity g₀ hₙ w.1 w.2 at hamb_U
    rw [hSw, hUg₀, Gabor.Euclidean.ambiguity_smul_left] at hamb_U
    have hw_rot : ((w.1.ofLp 0 : ℂ) - Complex.I * (w.2.ofLp 0 : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) * ((x.ofLp 0 : ℂ) - Complex.I * (ω.ofLp 0 : ℂ)) := by
      simp only [w]
      have hI : Complex.exp (Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [hI]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hnorm_w : w.1.ofLp 0 ^ 2 + w.2.ofLp 0 ^ 2 = x.ofLp 0 ^ 2 + ω.ofLp 0 ^ 2 := by
      simp only [w]; linear_combination (x.ofLp 0 ^ 2 + ω.ofLp 0 ^ 2) * Real.cos_sq_add_sin_sq θ
    have hamb_w : Gabor.Euclidean.ambiguity g₀ hₙ w.1 w.2 =
        Complex.exp (Complex.I * ((n : ℝ) * θ : ℂ)) * Gabor.Euclidean.ambiguity g₀ hₙ x ω := by
      rw [ambiguity_gaussianWindowLp_twoPiHermiteEuclideanLp,
        ambiguity_gaussianWindowLp_twoPiHermiteEuclideanLp, hw_rot, hnorm_w, mul_left_comm,
        mul_pow, ← Complex.exp_nat_mul]
      have hpow : (n : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * ((n : ℝ) * θ : ℂ) := by
        push_cast; ring
      rw [hpow]; ring
    calc Gabor.Euclidean.ambiguity g₀ (U hₙ) x ω
        = Complex.exp (Complex.I * (φ₀ : ℂ)) *
            (star (Complex.exp (Complex.I * (φ₀ : ℂ))) *
              Gabor.Euclidean.ambiguity g₀ (U hₙ) x ω) := by
            have hconj : Complex.exp (Complex.I * (φ₀ : ℂ)) *
                star (Complex.exp (Complex.I * (φ₀ : ℂ))) = 1 := by
              rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
            rw [← mul_assoc, hconj, one_mul]
      _ = Complex.exp (Complex.I * (φ₀ : ℂ)) * Gabor.Euclidean.ambiguity g₀ hₙ w.1 w.2 := by
            rw [hamb_U]
      _ = ν * Gabor.Euclidean.ambiguity g₀ hₙ x ω := by rw [hamb_w, ← mul_assoc]
      _ = Gabor.Euclidean.ambiguity g₀ (ν • hₙ) x ω := by
            rw [Gabor.Euclidean.ambiguity_smul_right]
  have hstft_eq : Gabor.Euclidean.stft g₀ (U hₙ) = Gabor.Euclidean.stft g₀ (ν • hₙ) := by
    funext x ω
    have hpt := hamb_eq x ω
    rw [Gabor.Euclidean.ambiguity_apply, Gabor.Euclidean.ambiguity_apply] at hpt
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hpt
  have hclm : Gabor.Euclidean.stftCLM g₀ (U hₙ) = Gabor.Euclidean.stftCLM g₀ (ν • hₙ) :=
    Lp.ext (by
      filter_upwards [Gabor.Euclidean.coeFn_stftCLM g₀ (U hₙ),
        Gabor.Euclidean.coeFn_stftCLM g₀ (ν • hₙ)] with p hp1 hp2
      rw [hp1, hp2, hstft_eq])
  have hsyn := congrArg (Gabor.Euclidean.stftSynthesis g₀) hclm
  rw [Gabor.Euclidean.stftSynthesis_stftCLM_apply, Gabor.Euclidean.stftSynthesis_stftCLM_apply,
    inner_self_eq_norm_sq_to_K, Gabor.Euclidean.norm_gaussianWindowLp] at hsyn
  simpa using hsyn

/-- Phase-equivalence form of `exists_unit_eigenvalue_sl2Rotation_twoPiHermiteEuclideanLp`:
`Gabor.LpPhaseEquiv (U (twoPiHermiteEuclideanLp (fun _ ↦ n))) (twoPiHermiteEuclideanLp _)`. -/
theorem lpPhaseEquiv_isMetaplecticLift_sl2Rotation_twoPiHermiteEuclideanLp (θ : ℝ) (n : ℕ)
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))}
    (hU : IsMetaplecticLift
      (sl2MulEquivSymplecticGroupOne (sl2Rotation θ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) U) :
    Gabor.LpPhaseEquiv
      (U (twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)))
      (twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)) := by
  obtain ⟨ν, hν, hU_eq⟩ := exists_unit_eigenvalue_sl2Rotation_twoPiHermiteEuclideanLp θ n hU
  rw [Gabor.lpPhaseEquiv_iff]
  refine ⟨Complex.arg ν, ?_⟩
  have hpolar : Complex.exp (Complex.I * (Complex.arg ν : ℂ)) = ν := by
    have hp := Complex.norm_mul_exp_arg_mul_I ν
    rw [hν, Complex.ofReal_one, one_mul, mul_comm] at hp
    exact hp
  rw [hpolar, hU_eq]

/-- **Rotated square-root lattice phaseless sampling with arbitrary Hermite basis window**:
for every `n : ℕ`, `θ : ℝ`, and `0 < α < √(1 / (2πe))`, STFT magnitudes with window
`twoPiHermiteEuclideanLp (fun _ ↦ n)` on `sl2SquareRootLattice α (sl2Rotation θ)` determine
signals in `L²(ℝ)` up to global phase. -/
theorem norm_stft_eqOn_sl2Rotation_twoPiHermite_iff_lpPhaseEquiv (θ : ℝ) (n : ℕ)
    {α : ℝ} (hα : 0 < α) (hα_lt : α < Real.sqrt (1 / (2 * Real.pi * Real.exp 1)))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α (sl2Rotation θ),
      ‖Gabor.Euclidean.stft (twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft (twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h := by
  let hₙ := twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)
  let MS := sl2MulEquivSymplecticGroupOne (sl2Rotation θ)
  let U := metaplecticLift MS
  have hU := isMetaplecticLift_metaplecticLift MS
  have hinv_sym : (sl2MulEquivSymplecticGroupOne (sl2Rotation (-θ)) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      ((MS⁻¹ : Matrix.symplecticGroup (Fin 1) ℝ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    rw [sl2Rotation_neg, map_inv]
  have hmul : (MS : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *
      ((MS⁻¹ : Matrix.symplecticGroup (Fin 1) ℝ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel MS)
  have hU_symm : IsMetaplecticLift
      (sl2MulEquivSymplecticGroupOne (sl2Rotation (-θ)) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) U.symm := by
    rw [hinv_sym]
    exact hU.symm_of_mul_eq_one hmul
  have hph_h := lpPhaseEquiv_isMetaplecticLift_sl2Rotation_twoPiHermiteEuclideanLp (-θ) n hU_symm
  rw [norm_stft_eqOn_sl2SquareRootLattice_iff_pullback α (sl2Rotation θ) hU hₙ f h,
    ← lpPhaseEquiv_linearIsometryEquiv_iff U.symm]
  have hcongr : (∀ q ∈ phaseIsoSquareRootLattice 1 α,
      ‖Gabor.Euclidean.stft (U.symm hₙ) (U.symm f) (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖ =
        ‖Gabor.Euclidean.stft (U.symm hₙ) (U.symm h) (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖) ↔
      (∀ q ∈ phaseIsoSquareRootLattice 1 α,
        ‖Gabor.Euclidean.stft hₙ (U.symm f) (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖ =
          ‖Gabor.Euclidean.stft hₙ (U.symm h) (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖) := by
    refine forall₂_congr fun q _ ↦ ?_
    rw [norm_stft_of_lpPhaseEquiv_left hph_h, norm_stft_of_lpPhaseEquiv_left hph_h]
  rw [hcongr]
  exact norm_stft_eqOn_twoPiHermite_phaseIsoSquareRootLattice_iff_lpPhaseEquiv
    (fun _ : Fin 1 ↦ n) hα hα_lt (U.symm f) (U.symm h)

/-- Scalar-rescaled rotated Hermite window uniqueness for `c₀ • twoPiHermiteEuclideanLp (fun _ ↦ n)`
with `c₀ ≠ 0`. -/
theorem norm_stft_eqOn_sl2Rotation_smul_twoPiHermite_iff_lpPhaseEquiv (θ : ℝ) (n : ℕ)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {α : ℝ} (hα : 0 < α)
    (hα_lt : α < Real.sqrt (1 / (2 * Real.pi * Real.exp 1)))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α (sl2Rotation θ),
      ‖Gabor.Euclidean.stft (c₀ • twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft (c₀ • twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h := by
  have hc_norm : ‖c₀‖ ≠ 0 := norm_ne_zero_iff.mpr hc₀
  have hcongr : (∀ z ∈ sl2SquareRootLattice α (sl2Rotation θ),
      ‖Gabor.Euclidean.stft (c₀ • twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft (c₀ • twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      (∀ z ∈ sl2SquareRootLattice α (sl2Rotation θ),
        ‖Gabor.Euclidean.stft (twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)) f
            (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
          ‖Gabor.Euclidean.stft (twoPiHermiteEuclideanLp (fun _ : Fin 1 ↦ n)) h
            (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) := by
    refine forall₂_congr fun z _ ↦ ?_
    rw [Gabor.Euclidean.stft_smul_left, Gabor.Euclidean.stft_smul_left, norm_mul, norm_mul,
      norm_star]
    exact mul_right_inj' hc_norm
  rw [hcongr]
  exact norm_stft_eqOn_sl2Rotation_twoPiHermite_iff_lpPhaseEquiv θ n hα hα_lt f h

end RotatedLattices

end Papers.arxiv_2209_11127
