module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Dorostkar, Ahmad Sabihi, "Fourier
   Series in Fractional Dimensional Space", arXiv:2212.00049 (v1),
   https://arxiv.org/abs/2212.00049. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2212_00049.Basis

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Real Fractional Fourier Series, Rotation Transformations, and Coefficient Projections

Formalization of Section 2 (Definitions 3–4, Fig. 1 geometric rotation, and Theorem 1) of
Ali Dorostkar and Ahmad Sabihi, *Fourier Series in Fractional Dimensional Space*
(`arXiv:2212.00049v1`).

## Main declarations

- `classicalFourierSeries`, `fractionalFourierSeries`: classical real Fourier series (Eq. (1))
  and fractional-order real Fourier series $f(t; \alpha)$ (Definition 3, Eq. (8)).
- `fractionalFourierSeries_eq_trig_expansion`, `fractionalFourierSeries_half`: trigonometric
  expansion into classical harmonics (Eq. (9)) and $\alpha = 1/2$ specialization (Eq. (10)).
- `clockwiseRotationMatrix`, `fracCoeffRotationMatrix`: clockwise rotation matrix
  $R(-\pi\alpha/2) \in \mathrm{SO}(2)$ (Definition 4, Eqs. (11)–(12a), Fig. 1), with determinant,
  orthogonality, inverse, basis-vector rotation, and coefficient transformation identities.
- `ffsToClassicalA₀`, `ffsToClassicalA`, `ffsToClassicalB`, `classicalToFfsA`,
  `classicalToFfsB`: forward and inverse coefficient transformations (Eqs. (13), (20)).
- `fractionalFourierSeries_eq_classicalFourierSeries`, `integral_fractionalFourierSeries_eq`,
  `integral_fractionalFourierSeries_mul_cos_eq`, `integral_fractionalFourierSeries_mul_sin_eq`,
  `integral_fractionalFourierSeries_mul_fracBasisCos_eq`,
  `integral_fractionalFourierSeries_mul_fracBasisSin_eq`,
  `fourierCoeff_fractionalFourierSeries_zero`: Theorem 1 establishing the equivalence between
  fractional and classical Fourier expansions and the $L^2([-T/2, T/2])$ integral formulas for
  all coefficients.

## Source correspondence

- `FFD.tex`, Section 2, Eqs. (8)–(20),
  Definitions 3–4, Fig. 1, and Theorem 1 (lines 172–272).

## Formalization Notes

- In Theorem 1, Eq. (15), first sub-equation (line 230 of `FFD.tex`), the authors write
  $a_0\cos(\pi\alpha/2) = \frac{2}{T}\int_{-T/2}^{T/2} f(t;\alpha)\,dt$, omitting a factor of $1/2$
  (in contrast to Eq. (16), line 239, which correctly states
  $A_0 = \frac{2}{T}\int_{-T/2}^{T/2} f(t;\alpha)\,dt = 2a_0\cos(\pi\alpha/2)$).
  `integral_fractionalFourierSeries_eq` formalizes both the exact identity
  $a_0\cos(\pi\alpha/2) = \frac{1}{T}\int_{-T/2}^{T/2} f(t;\alpha)\,dt$ and
  $A_0 = \frac{2}{T}\int_{-T/2}^{T/2} f(t;\alpha)\,dt$; see `README.md#formalization-notes` for
  a formal counterexample to the printed formula.
-/

@[expose] public section

namespace Papers.arxiv_2212_00049

open scoped Real Matrix
open Filter MeasureTheory intervalIntegral

/-! ### Classical and Fractional Real Fourier Series (Definition 3) -/

/-- Classical real Fourier series
$\frac{A_0}{2} + \sum_{n=1}^{\infty} A_n \cos(n\omega t) + \sum_{n=1}^{\infty} B_n \sin(n\omega t)$
(Eq. (1)). -/
noncomputable def classicalFourierSeries (A₀ : ℝ) (A B : ℕ → ℝ) (ω t : ℝ) : ℝ :=
  A₀ / 2 + (∑' n : ℕ, A (n + 1) * classicalBasisCos (n + 1) ω t) +
    (∑' n : ℕ, B (n + 1) * classicalBasisSin (n + 1) ω t)

/-- Real fractional Fourier series of order $\alpha$ (Definition 3, Eq. (8)):
$f(t; \alpha) = a_0 \cos(\pi\alpha/2) + \sum_{n=1}^{\infty} a_n \cos(n\omega t + \pi\alpha/2) +
\sum_{n=1}^{\infty} b_n \sin(n\omega t + \pi\alpha/2)$. -/
noncomputable def fractionalFourierSeries (α a₀ : ℝ) (a b : ℕ → ℝ) (ω t : ℝ) : ℝ :=
  a₀ * fracBasisZero α t + (∑' n : ℕ, a (n + 1) * fracBasisCos α (n + 1) ω t) +
    (∑' n : ℕ, b (n + 1) * fracBasisSin α (n + 1) ω t)

theorem classicalFourierSeries_def (A₀ : ℝ) (A B : ℕ → ℝ) (ω t : ℝ) :
    classicalFourierSeries A₀ A B ω t =
      A₀ / 2 + (∑' n : ℕ, A (n + 1) * classicalBasisCos (n + 1) ω t) +
        (∑' n : ℕ, B (n + 1) * classicalBasisSin (n + 1) ω t) := rfl

theorem fractionalFourierSeries_def (α a₀ : ℝ) (a b : ℕ → ℝ) (ω t : ℝ) :
    fractionalFourierSeries α a₀ a b ω t =
      a₀ * fracBasisZero α t + (∑' n : ℕ, a (n + 1) * fracBasisCos α (n + 1) ω t) +
        (∑' n : ℕ, b (n + 1) * fracBasisSin α (n + 1) ω t) := rfl

/-- Setting $\alpha = 0$ reduces the fractional Fourier series to the classical Fourier series
with $A_0 = 2a_0$, $A_n = a_n$, and $B_n = b_n$. -/
@[simp]
theorem fractionalFourierSeries_zero (a₀ : ℝ) (a b : ℕ → ℝ) (ω t : ℝ) :
    fractionalFourierSeries 0 a₀ a b ω t = classicalFourierSeries (2 * a₀) a b ω t := by
  simp [fractionalFourierSeries_def, classicalFourierSeries_def]

/-! ### Coefficient Transformations and Clockwise Rotation Matrix (Definition 4) -/

/-- Forward transformation for the zeroth coefficient: $A_0 = 2 a_0 \cos(\pi\alpha/2)$. -/
noncomputable def ffsToClassicalA₀ (α a₀ : ℝ) : ℝ :=
  2 * a₀ * Real.cos (Real.pi * α / 2)

/-- Forward transformation for cosine coefficients (Eq. (13)):
$A_k = a_k \cos(\pi\alpha/2) + b_k \sin(\pi\alpha/2)$. -/
noncomputable def ffsToClassicalA (α : ℝ) (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  a k * Real.cos (Real.pi * α / 2) + b k * Real.sin (Real.pi * α / 2)

/-- Forward transformation for sine coefficients (Eq. (13)):
$B_k = b_k \cos(\pi\alpha/2) - a_k \sin(\pi\alpha/2)$. -/
noncomputable def ffsToClassicalB (α : ℝ) (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  b k * Real.cos (Real.pi * α / 2) - a k * Real.sin (Real.pi * α / 2)

/-- Inverse transformation for fractional cosine coefficients (Eq. (20)):
$a_k = A_k \cos(\pi\alpha/2) - B_k \sin(\pi\alpha/2)$. -/
noncomputable def classicalToFfsA (α : ℝ) (A B : ℕ → ℝ) (k : ℕ) : ℝ :=
  A k * Real.cos (Real.pi * α / 2) - B k * Real.sin (Real.pi * α / 2)

/-- Inverse transformation for fractional sine coefficients (Eq. (20)):
$b_k = A_k \sin(\pi\alpha/2) + B_k \cos(\pi\alpha/2)$. -/
noncomputable def classicalToFfsB (α : ℝ) (A B : ℕ → ℝ) (k : ℕ) : ℝ :=
  A k * Real.sin (Real.pi * α / 2) + B k * Real.cos (Real.pi * α / 2)

theorem ffsToClassicalA₀_def (α a₀ : ℝ) :
    ffsToClassicalA₀ α a₀ = 2 * a₀ * Real.cos (Real.pi * α / 2) := rfl

theorem ffsToClassicalA_def (α : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    ffsToClassicalA α a b k =
      a k * Real.cos (Real.pi * α / 2) + b k * Real.sin (Real.pi * α / 2) := rfl

theorem ffsToClassicalB_def (α : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    ffsToClassicalB α a b k =
      b k * Real.cos (Real.pi * α / 2) - a k * Real.sin (Real.pi * α / 2) := rfl

theorem classicalToFfsA_def (α : ℝ) (A B : ℕ → ℝ) (k : ℕ) :
    classicalToFfsA α A B k =
      A k * Real.cos (Real.pi * α / 2) - B k * Real.sin (Real.pi * α / 2) := rfl

theorem classicalToFfsB_def (α : ℝ) (A B : ℕ → ℝ) (k : ℕ) :
    classicalToFfsB α A B k =
      A k * Real.sin (Real.pi * α / 2) + B k * Real.cos (Real.pi * α / 2) := rfl

/-- The $2 \times 2$ clockwise rotation matrix by angle $\theta$,
$R(-\theta) = \begin{pmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta \end{pmatrix}$.
-/
noncomputable def clockwiseRotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => Real.sin θ
    | 1, 0 => -Real.sin θ
    | 1, 1 => Real.cos θ

/-- The fractional coefficient rotation matrix $R(-\pi\alpha/2)$ (Definition 4, Eq. (12a)). -/
noncomputable def fracCoeffRotationMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  clockwiseRotationMatrix (Real.pi * α / 2)

theorem clockwiseRotationMatrix_apply (θ : ℝ) (i j : Fin 2) :
    clockwiseRotationMatrix θ i j =
      match i, j with
      | 0, 0 => Real.cos θ
      | 0, 1 => Real.sin θ
      | 1, 0 => -Real.sin θ
      | 1, 1 => Real.cos θ := rfl

theorem fracCoeffRotationMatrix_def (α : ℝ) :
    fracCoeffRotationMatrix α = clockwiseRotationMatrix (Real.pi * α / 2) := rfl

/-- $\det R(-\theta) = \cos^2\theta + \sin^2\theta = 1$. -/
@[simp]
theorem det_clockwiseRotationMatrix (θ : ℝ) :
    (clockwiseRotationMatrix θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [clockwiseRotationMatrix_apply]
  nlinarith [Real.cos_sq_add_sin_sq θ]

@[simp]
theorem det_fracCoeffRotationMatrix (α : ℝ) :
    (fracCoeffRotationMatrix α).det = 1 :=
  det_clockwiseRotationMatrix (Real.pi * α / 2)

/-- $R(-\theta)^T = R(\theta)$. -/
theorem transpose_clockwiseRotationMatrix (θ : ℝ) :
    (clockwiseRotationMatrix θ)ᵀ = clockwiseRotationMatrix (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clockwiseRotationMatrix_apply, Real.cos_neg, Real.sin_neg]

/-- Group law $R(-\theta_1) R(-\theta_2) = R(-(\theta_1 + \theta_2))$. -/
theorem clockwiseRotationMatrix_mul (θ₁ θ₂ : ℝ) :
    clockwiseRotationMatrix θ₁ * clockwiseRotationMatrix θ₂ =
      clockwiseRotationMatrix (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, clockwiseRotationMatrix_apply,
      Real.cos_add, Real.sin_add] <;>
    ring

@[simp]
theorem clockwiseRotationMatrix_zero : clockwiseRotationMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clockwiseRotationMatrix_apply]

/-- Orthogonality $R(-\theta) R(-\theta)^T = I_2$. -/
@[simp]
theorem clockwiseRotationMatrix_mul_transpose (θ : ℝ) :
    clockwiseRotationMatrix θ * (clockwiseRotationMatrix θ)ᵀ = 1 := by
  rw [transpose_clockwiseRotationMatrix, clockwiseRotationMatrix_mul, add_neg_cancel,
    clockwiseRotationMatrix_zero]

/-- Orthogonality $R(-\theta)^T R(-\theta) = I_2$. -/
@[simp]
theorem transpose_mul_clockwiseRotationMatrix (θ : ℝ) :
    (clockwiseRotationMatrix θ)ᵀ * clockwiseRotationMatrix θ = 1 := by
  rw [transpose_clockwiseRotationMatrix, clockwiseRotationMatrix_mul, neg_add_cancel,
    clockwiseRotationMatrix_zero]

theorem isUnit_fracCoeffRotationMatrix (α : ℝ) : IsUnit (fracCoeffRotationMatrix α) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_fracCoeffRotationMatrix]
  exact isUnit_one

/-- $R(-\pi\alpha/2)^{-1} = R(\pi\alpha/2) = R(-\pi\alpha/2)^T$. -/
theorem inv_fracCoeffRotationMatrix (α : ℝ) :
    (fracCoeffRotationMatrix α)⁻¹ = clockwiseRotationMatrix (-Real.pi * α / 2) := by
  have hring : -(Real.pi * α / 2) = -Real.pi * α / 2 := by ring
  rw [← hring, ← transpose_clockwiseRotationMatrix, ← fracCoeffRotationMatrix_def]
  exact Matrix.inv_eq_right_inv (clockwiseRotationMatrix_mul_transpose (Real.pi * α / 2))

/-- Geometric rotation of standard basis vectors in $\mathbb{R}^2$ (Fig. 1):
rotating $e_1 = (1, 0)^T$ clockwise by $\theta = \pi\alpha/2$ yields
$\varphi_1^\alpha = (\cos(\pi\alpha/2), -\sin(\pi\alpha/2))^T$. -/
theorem fracCoeffRotationMatrix_mulVec_basis0 (α : ℝ) :
    fracCoeffRotationMatrix α *ᵥ ![1, 0] =
      ![Real.cos (Real.pi * α / 2), -Real.sin (Real.pi * α / 2)] := by
  ext i
  fin_cases i <;>
    simp [fracCoeffRotationMatrix_def, clockwiseRotationMatrix_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

/-- Geometric rotation of standard basis vectors in $\mathbb{R}^2$ (Fig. 1):
rotating $e_2 = (0, 1)^T$ clockwise by $\theta = \pi\alpha/2$ yields
$\varphi_2^\alpha = (\sin(\pi\alpha/2), \cos(\pi\alpha/2))^T$. -/
theorem fracCoeffRotationMatrix_mulVec_basis1 (α : ℝ) :
    fracCoeffRotationMatrix α *ᵥ ![0, 1] =
      ![Real.sin (Real.pi * α / 2), Real.cos (Real.pi * α / 2)] := by
  ext i
  fin_cases i <;>
    simp [fracCoeffRotationMatrix_def, clockwiseRotationMatrix_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

/-- Definition 4, Eq. (11): $(A_k, B_k)^T = R(-\pi\alpha/2)(a_k, b_k)^T$. -/
theorem fracCoeffRotationMatrix_mulVec_coeff (α : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    fracCoeffRotationMatrix α *ᵥ ![a k, b k] =
      ![ffsToClassicalA α a b k, ffsToClassicalB α a b k] := by
  ext i
  fin_cases i <;>
    simp [fracCoeffRotationMatrix_def, clockwiseRotationMatrix_apply, ffsToClassicalA_def,
      ffsToClassicalB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- Theorem 1, Eq. (20): $(a_k, b_k)^T = R(-\pi\alpha/2)^{-1}(A_k, B_k)^T$. -/
theorem inv_fracCoeffRotationMatrix_mulVec_coeff (α : ℝ) (A B : ℕ → ℝ) (k : ℕ) :
    (fracCoeffRotationMatrix α)⁻¹ *ᵥ ![A k, B k] =
      ![classicalToFfsA α A B k, classicalToFfsB α A B k] := by
  have hneg : -Real.pi * α / 2 = -(Real.pi * α / 2) := by ring
  rw [inv_fracCoeffRotationMatrix, hneg]
  ext i
  fin_cases i <;>
    simp [clockwiseRotationMatrix_apply, classicalToFfsA_def, classicalToFfsB_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg] <;>
    ring

@[simp]
theorem classicalToFfsA_ffsToClassical (α : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    classicalToFfsA α (ffsToClassicalA α a b) (ffsToClassicalB α a b) k = a k := by
  rw [classicalToFfsA_def, ffsToClassicalA_def, ffsToClassicalB_def]
  have h1 : (a k * Real.cos (Real.pi * α / 2) + b k * Real.sin (Real.pi * α / 2)) *
      Real.cos (Real.pi * α / 2) -
      (b k * Real.cos (Real.pi * α / 2) - a k * Real.sin (Real.pi * α / 2)) *
      Real.sin (Real.pi * α / 2) =
      a k * (Real.cos (Real.pi * α / 2) ^ 2 + Real.sin (Real.pi * α / 2) ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one]

@[simp]
theorem classicalToFfsB_ffsToClassical (α : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    classicalToFfsB α (ffsToClassicalA α a b) (ffsToClassicalB α a b) k = b k := by
  rw [classicalToFfsB_def, ffsToClassicalA_def, ffsToClassicalB_def]
  have h1 : (a k * Real.cos (Real.pi * α / 2) + b k * Real.sin (Real.pi * α / 2)) *
      Real.sin (Real.pi * α / 2) +
      (b k * Real.cos (Real.pi * α / 2) - a k * Real.sin (Real.pi * α / 2)) *
      Real.cos (Real.pi * α / 2) =
      b k * (Real.cos (Real.pi * α / 2) ^ 2 + Real.sin (Real.pi * α / 2) ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one]

/-! ### Summability and Trigonometric Expansion of Fractional Fourier Series -/

private lemma summable_shift_one {f : ℕ → ℝ} (hf : Summable (fun n ↦ |f n|)) :
    Summable (fun n ↦ |f (n + 1)|) :=
  (summable_nat_add_iff 1).mpr hf

private lemma summable_fracCos_term (α : ℝ) {a : ℕ → ℝ} (ha : Summable (fun n ↦ |a n|))
    (ω t : ℝ) :
    Summable (fun n ↦ a (n + 1) * fracBasisCos α (n + 1) ω t) := by
  refine Summable.of_norm_bounded (summable_shift_one ha) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, fracBasisCos_apply]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma summable_fracSin_term (α : ℝ) {b : ℕ → ℝ} (hb : Summable (fun n ↦ |b n|))
    (ω t : ℝ) :
    Summable (fun n ↦ b (n + 1) * fracBasisSin α (n + 1) ω t) := by
  refine Summable.of_norm_bounded (summable_shift_one hb) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, fracBasisSin_apply]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma summable_classicalCos_term {A : ℕ → ℝ} (hA : Summable (fun n ↦ |A n|))
    (ω t : ℝ) :
    Summable (fun n ↦ A (n + 1) * classicalBasisCos (n + 1) ω t) := by
  simpa using summable_fracCos_term 0 hA ω t

private lemma summable_classicalSin_term {B : ℕ → ℝ} (hB : Summable (fun n ↦ |B n|))
    (ω t : ℝ) :
    Summable (fun n ↦ B (n + 1) * classicalBasisSin (n + 1) ω t) := by
  simpa using summable_fracSin_term 0 hB ω t

private lemma summable_abs_ffsToClassicalA (α : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|)) :
    Summable (fun n ↦ |ffsToClassicalA α a b n|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (ha.add hb)
  rw [ffsToClassicalA_def]
  calc |a n * Real.cos (Real.pi * α / 2) + b n * Real.sin (Real.pi * α / 2)|
      ≤ |a n * Real.cos (Real.pi * α / 2)| + |b n * Real.sin (Real.pi * α / 2)| := abs_add_le _ _
    _ = |a n| * |Real.cos (Real.pi * α / 2)| + |b n| * |Real.sin (Real.pi * α / 2)| := by
        rw [abs_mul, abs_mul]
    _ ≤ |a n| * 1 + |b n| * 1 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_sin_le_one _
    _ = |a n| + |b n| := by ring

private lemma summable_abs_ffsToClassicalB (α : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|)) :
    Summable (fun n ↦ |ffsToClassicalB α a b n|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (hb.add ha)
  rw [ffsToClassicalB_def]
  calc |b n * Real.cos (Real.pi * α / 2) - a n * Real.sin (Real.pi * α / 2)|
      ≤ |b n * Real.cos (Real.pi * α / 2)| + |a n * Real.sin (Real.pi * α / 2)| := abs_sub _ _
    _ = |b n| * |Real.cos (Real.pi * α / 2)| + |a n| * |Real.sin (Real.pi * α / 2)| := by
        rw [abs_mul, abs_mul]
    _ ≤ |b n| * 1 + |a n| * 1 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_sin_le_one _
    _ = |b n| + |a n| := by ring

/-- Definition 3, Eq. (9) and Theorem 1, Eqs. (12)–(13): expanding the shifted trigonometric
basis functions expresses $f(t; \alpha)$ as a classical Fourier series with rotated coefficients
$A_0 = 2a_0\cos(\pi\alpha/2)$, $A_n = a_n\cos(\pi\alpha/2) + b_n\sin(\pi\alpha/2)$, and
$B_n = b_n\cos(\pi\alpha/2) - a_n\sin(\pi\alpha/2)$. -/
theorem fractionalFourierSeries_eq_classicalFourierSeries (α a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|)) (ω t : ℝ) :
    fractionalFourierSeries α a₀ a b ω t =
      classicalFourierSeries (ffsToClassicalA₀ α a₀)
        (ffsToClassicalA α a b) (ffsToClassicalB α a b) ω t := by
  rw [fractionalFourierSeries_def, classicalFourierSeries_def, fracBasisZero_apply,
    ffsToClassicalA₀_def]
  have hzero : 2 * a₀ * Real.cos (Real.pi * α / 2) / 2 = a₀ * Real.cos (Real.pi * α / 2) := by
    ring
  rw [hzero]
  have hcos_expand : (fun n : ℕ ↦ a (n + 1) * fracBasisCos α (n + 1) ω t) =
      (fun n : ℕ ↦
        (a (n + 1) * Real.cos (Real.pi * α / 2)) * classicalBasisCos (n + 1) ω t +
        (-a (n + 1) * Real.sin (Real.pi * α / 2)) * classicalBasisSin (n + 1) ω t) := by
    ext n
    simp only [fracBasisCos_apply, classicalBasisCos_apply, classicalBasisSin_apply, Real.cos_add]
    ring
  have hsin_expand : (fun n : ℕ ↦ b (n + 1) * fracBasisSin α (n + 1) ω t) =
      (fun n : ℕ ↦
        (b (n + 1) * Real.sin (Real.pi * α / 2)) * classicalBasisCos (n + 1) ω t +
        (b (n + 1) * Real.cos (Real.pi * α / 2)) * classicalBasisSin (n + 1) ω t) := by
    ext n
    simp only [fracBasisSin_apply, classicalBasisCos_apply, classicalBasisSin_apply, Real.sin_add]
    ring
  have hs1 : Summable (fun n : ℕ ↦
      (a (n + 1) * Real.cos (Real.pi * α / 2)) * classicalBasisCos (n + 1) ω t) := by
    refine Summable.of_norm_bounded (summable_shift_one ha) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |a (n + 1)| * |Real.cos (Real.pi * α / 2)| * |classicalBasisCos (n + 1) ω t|
        ≤ |a (n + 1)| * 1 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = |a (n + 1)| := by ring
  have hs2 : Summable (fun n : ℕ ↦
      (-a (n + 1) * Real.sin (Real.pi * α / 2)) * classicalBasisSin (n + 1) ω t) := by
    refine Summable.of_norm_bounded (summable_shift_one ha) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    calc |a (n + 1)| * |Real.sin (Real.pi * α / 2)| * |classicalBasisSin (n + 1) ω t|
        ≤ |a (n + 1)| * 1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_sin_le_one _
      _ = |a (n + 1)| := by ring
  have hs3 : Summable (fun n : ℕ ↦
      (b (n + 1) * Real.sin (Real.pi * α / 2)) * classicalBasisCos (n + 1) ω t) := by
    refine Summable.of_norm_bounded (summable_shift_one hb) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |b (n + 1)| * |Real.sin (Real.pi * α / 2)| * |classicalBasisCos (n + 1) ω t|
        ≤ |b (n + 1)| * 1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ = |b (n + 1)| := by ring
  have hs4 : Summable (fun n : ℕ ↦
      (b (n + 1) * Real.cos (Real.pi * α / 2)) * classicalBasisSin (n + 1) ω t) := by
    refine Summable.of_norm_bounded (summable_shift_one hb) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |b (n + 1)| * |Real.cos (Real.pi * α / 2)| * |classicalBasisSin (n + 1) ω t|
        ≤ |b (n + 1)| * 1 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = |b (n + 1)| := by ring
  rw [hcos_expand, hsin_expand, hs1.tsum_add hs2, hs3.tsum_add hs4]
  have hA : (fun n : ℕ ↦ ffsToClassicalA α a b (n + 1) * classicalBasisCos (n + 1) ω t) =
      (fun n : ℕ ↦
        (a (n + 1) * Real.cos (Real.pi * α / 2)) * classicalBasisCos (n + 1) ω t +
        (b (n + 1) * Real.sin (Real.pi * α / 2)) * classicalBasisCos (n + 1) ω t) := by
    ext n; simp [ffsToClassicalA_def]; ring
  have hB : (fun n : ℕ ↦ ffsToClassicalB α a b (n + 1) * classicalBasisSin (n + 1) ω t) =
      (fun n : ℕ ↦
        (-a (n + 1) * Real.sin (Real.pi * α / 2)) * classicalBasisSin (n + 1) ω t +
        (b (n + 1) * Real.cos (Real.pi * α / 2)) * classicalBasisSin (n + 1) ω t) := by
    ext n; simp [ffsToClassicalB_def]; ring
  rw [hA, hB, hs1.tsum_add hs3, hs2.tsum_add hs4]
  ring

/-- Definition 3, Eq. (10): specialization of the fractional Fourier series expansion at
$\alpha = 1/2$, using $\cos(\pi/4) = \sin(\pi/4) = \sqrt{2}/2$. -/
theorem fractionalFourierSeries_half (a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|)) (ω t : ℝ) :
    fractionalFourierSeries (1 / 2) a₀ a b ω t =
      (Real.sqrt 2 / 2) * a₀ +
        (Real.sqrt 2 / 2) *
          (∑' n : ℕ, (a (n + 1) + b (n + 1)) * classicalBasisCos (n + 1) ω t) +
        (Real.sqrt 2 / 2) *
          (∑' n : ℕ, (-a (n + 1) + b (n + 1)) * classicalBasisSin (n + 1) ω t) := by
  rw [fractionalFourierSeries_eq_classicalFourierSeries (1 / 2) a₀ ha hb ω t,
    classicalFourierSeries_def, ffsToClassicalA₀_def]
  have hpi4 : Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 := by ring
  rw [hpi4, Real.cos_pi_div_four]
  have hA : (fun n : ℕ ↦ ffsToClassicalA (1 / 2) a b (n + 1) * classicalBasisCos (n + 1) ω t) =
      (fun n : ℕ ↦ (Real.sqrt 2 / 2) *
        ((a (n + 1) + b (n + 1)) * classicalBasisCos (n + 1) ω t)) := by
    ext n
    rw [ffsToClassicalA_def, hpi4, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hB : (fun n : ℕ ↦ ffsToClassicalB (1 / 2) a b (n + 1) * classicalBasisSin (n + 1) ω t) =
      (fun n : ℕ ↦ (Real.sqrt 2 / 2) *
        ((-a (n + 1) + b (n + 1)) * classicalBasisSin (n + 1) ω t)) := by
    ext n
    rw [ffsToClassicalB_def, hpi4, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  rw [hA, hB, tsum_mul_left, tsum_mul_left]
  ring

/-! ### Integral Projection Formulas for Theorem 1 (Eqs. (14)–(19)) -/

private lemma continuous_fractionalFourierSeries (α a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|)) (ω : ℝ) :
    Continuous (fractionalFourierSeries α a₀ a b ω) := by
  rw [funext fun t ↦ fractionalFourierSeries_eq_classicalFourierSeries α a₀ ha hb ω t]
  refine (continuous_const.add ?_).add ?_
  · exact continuous_tsum
      (fun n ↦ continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      (summable_shift_one (summable_abs_ffsToClassicalA α ha hb))
      (fun n t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  · exact continuous_tsum
      (fun n ↦ continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
      (summable_shift_one (summable_abs_ffsToClassicalB α ha hb))
      (fun n t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

private lemma hasSum_intervalIntegral_weighted {F : ℕ → ℝ → ℝ} {B : ℕ → ℝ} (a b : ℝ)
    (hB : Summable B)
    (hF_cont : ∀ n, Continuous (F n))
    (hF_bound : ∀ n t, ‖F n t‖ ≤ B n) :
    HasSum (fun n ↦ ∫ t in a..b, F n t) (∫ t in a..b, ∑' n, F n t) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ ↦ B n)
    (fun n ↦ (hF_cont n).aestronglyMeasurable)
    (fun n ↦ Filter.Eventually.of_forall fun t _ ↦ hF_bound n t)
    (Filter.Eventually.of_forall fun _ _ ↦ hB)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ ↦
      (Summable.of_norm_bounded hB (fun n ↦ hF_bound n t)).hasSum)

private lemma intervalIntegrable_tsum_weighted {F : ℕ → ℝ → ℝ} {B : ℕ → ℝ} (a b : ℝ)
    (hB : Summable B)
    (hF_cont : ∀ n, Continuous (F n))
    (hF_bound : ∀ n t, ‖F n t‖ ≤ B n) :
    IntervalIntegrable (fun t ↦ ∑' n, F n t) volume a b := by
  have hcont : Continuous (fun t ↦ ∑' n, F n t) :=
    continuous_tsum hF_cont hB (fun n t ↦ hF_bound n t)
  exact hcont.intervalIntegrable a b

private lemma integral_fractionalFourierSeries_weighted {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_bound : ∀ t, |w t| ≤ 1) (α a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|)) (ω T : ℝ) :
    ∫ t in (-T / 2)..(T / 2), fractionalFourierSeries α a₀ a b ω t * w t =
      a₀ * Real.cos (Real.pi * α / 2) * (∫ t in (-T / 2)..(T / 2), w t) +
        (∑' n : ℕ, a (n + 1) *
          (∫ t in (-T / 2)..(T / 2), fracBasisCos α (n + 1) ω t * w t)) +
        (∑' n : ℕ, b (n + 1) *
          (∫ t in (-T / 2)..(T / 2), fracBasisSin α (n + 1) ω t * w t)) := by
  let Fc : ℕ → ℝ → ℝ := fun n t ↦ a (n + 1) * fracBasisCos α (n + 1) ω t * w t
  let Fs : ℕ → ℝ → ℝ := fun n t ↦ b (n + 1) * fracBasisSin α (n + 1) ω t * w t
  have hFc_cont : ∀ n, Continuous (Fc n) := fun n ↦
    ((continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))).mul hw_cont)
  have hFs_cont : ∀ n, Continuous (Fs n) := fun n ↦
    ((continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).add continuous_const))).mul hw_cont)
  have hFc_bound : ∀ n t, ‖Fc n t‖ ≤ |a (n + 1)| := fun n t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, fracBasisCos_apply]
    calc |a (n + 1)| * |Real.cos (↑(n + 1) * ω * t + Real.pi * α / 2)| * |w t|
        ≤ |a (n + 1)| * 1 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact hw_bound t
      _ = |a (n + 1)| := by ring
  have hFs_bound : ∀ n t, ‖Fs n t‖ ≤ |b (n + 1)| := fun n t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, fracBasisSin_apply]
    calc |b (n + 1)| * |Real.sin (↑(n + 1) * ω * t + Real.pi * α / 2)| * |w t|
        ≤ |b (n + 1)| * 1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact hw_bound t
      _ = |b (n + 1)| := by ring
  have hprod : (fun t ↦ fractionalFourierSeries α a₀ a b ω t * w t) =
      (fun t ↦ a₀ * Real.cos (Real.pi * α / 2) * w t + (∑' n, Fc n t) + (∑' n, Fs n t)) := by
    ext t
    rw [fractionalFourierSeries_def, fracBasisZero_apply, add_mul, add_mul,
      ← tsum_mul_right, ← tsum_mul_right]
  have hi0 : IntervalIntegrable (fun t ↦ a₀ * Real.cos (Real.pi * α / 2) * w t)
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul hw_cont).intervalIntegrable _ _
  have hic : IntervalIntegrable (fun t ↦ ∑' n, Fc n t) volume (-T / 2) (T / 2) :=
    intervalIntegrable_tsum_weighted (-T / 2) (T / 2) (summable_shift_one ha) hFc_cont hFc_bound
  have his : IntervalIntegrable (fun t ↦ ∑' n, Fs n t) volume (-T / 2) (T / 2) :=
    intervalIntegrable_tsum_weighted (-T / 2) (T / 2) (summable_shift_one hb) hFs_cont hFs_bound
  rw [hprod, integral_add (hi0.add hic) his, integral_add hi0 hic,
    intervalIntegral.integral_const_mul,
    ← (hasSum_intervalIntegral_weighted (-T / 2) (T / 2)
      (summable_shift_one ha) hFc_cont hFc_bound).tsum_eq,
    ← (hasSum_intervalIntegral_weighted (-T / 2) (T / 2)
      (summable_shift_one hb) hFs_cont hFs_bound).tsum_eq]
  congr 1
  · congr 1
    · congr 1
      ext n
      simp [Fc, mul_assoc]
  · congr 1
    ext n
    simp [Fs, mul_assoc]

/-- Theorem 1, Eq. (15) and corrected Eq. (14):
$\frac{1}{T}\int_{-T/2}^{T/2} f(t; \alpha)\,dt = a_0\cos(\pi\alpha/2)$ and
$A_0 = \frac{2}{T}\int_{-T/2}^{T/2} f(t; \alpha)\,dt = 2a_0\cos(\pi\alpha/2)$. -/
theorem integral_fractionalFourierSeries_eq (α a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|))
    {T : ℝ} (hT : 0 < T) :
    (1 / T) * ∫ t in (-T / 2)..(T / 2),
        fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t =
      a₀ * Real.cos (Real.pi * α / 2) := by
  have h1 : (fun t ↦ fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t) =
      (fun t ↦ fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t * 1) := by
    ext t; ring
  rw [h1, integral_fractionalFourierSeries_weighted continuous_const (fun _ ↦ by norm_num)
    α a₀ ha hb (2 * Real.pi / T) T]
  have hconst : ∫ _t in (-T / 2)..(T / 2), (1 : ℝ) = T := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hcos0 : ∀ n : ℕ,
      ∫ t in (-T / 2)..(T / 2), fracBasisCos α (n + 1) (2 * Real.pi / T) t * 1 = 0 := fun n ↦ by
    simpa [fracBasisCos_apply] using
      integral_cos_nat_freq_shift_period hT (Nat.succ_pos n) (Real.pi * α / 2)
  have hsin0 : ∀ n : ℕ,
      ∫ t in (-T / 2)..(T / 2), fracBasisSin α (n + 1) (2 * Real.pi / T) t * 1 = 0 := fun n ↦ by
    simpa [fracBasisSin_apply] using
      integral_sin_nat_freq_shift_period hT (Nat.succ_pos n) (Real.pi * α / 2)
  simp only [hconst, hcos0, hsin0, mul_zero, tsum_zero, add_zero]
  field_simp [hT.ne']

/-- Theorem 1, Eq. (15): $A_0 = \frac{2}{T}\int_{-T/2}^{T/2} f(t; \alpha)\,dt$. -/
theorem two_div_period_integral_fractionalFourierSeries_eq (α a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|))
    {T : ℝ} (hT : 0 < T) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t =
      ffsToClassicalA₀ α a₀ := by
  have h := integral_fractionalFourierSeries_eq α a₀ ha hb hT
  rw [ffsToClassicalA₀_def]
  calc (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t
      = 2 * ((1 / T) * ∫ t in (-T / 2)..(T / 2),
          fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t) := by ring
    _ = 2 * (a₀ * Real.cos (Real.pi * α / 2)) := by rw [h]
    _ = 2 * a₀ * Real.cos (Real.pi * α / 2) := by ring

/-- Theorem 1, Eqs. (16)–(17): for $k \ge 1$,
$A_k = \frac{2}{T}\int_{-T/2}^{T/2} f(t; \alpha)\cos(k\omega t)\,dt =
a_k\cos(\pi\alpha/2) + b_k\sin(\pi\alpha/2)$. -/
theorem integral_fractionalFourierSeries_mul_cos_eq (α a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|))
    {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
          classicalBasisCos k (2 * Real.pi / T) t =
      ffsToClassicalA α a b k := by
  have hw_cont : Continuous (classicalBasisCos k (2 * Real.pi / T)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hw_bound : ∀ t, |classicalBasisCos k (2 * Real.pi / T) t| ≤ 1 := fun _ ↦
    Real.abs_cos_le_one _
  rw [integral_fractionalFourierSeries_weighted hw_cont hw_bound α a₀ ha hb (2 * Real.pi / T) T]
  have h0 : ∫ t in (-T / 2)..(T / 2), classicalBasisCos k (2 * Real.pi / T) t = 0 := by
    simpa [classicalBasisCos_apply] using integral_cos_nat_freq_shift_period hT hk 0
  rw [h0, mul_zero, zero_add, mul_add]
  have hc_term : (fun n : ℕ ↦ a (n + 1) *
      ∫ t in (-T / 2)..(T / 2),
        fracBasisCos α (n + 1) (2 * Real.pi / T) t * classicalBasisCos k (2 * Real.pi / T) t) =
      (fun n : ℕ ↦ (T / 2) *
        (if n + 1 = k then a k * Real.cos (Real.pi * α / 2) else 0)) := by
    ext n
    have hi := integral_fracBasisCos_mul_cos α hT (Nat.succ_pos n) hk
    split_ifs at hi ⊢ with hnk
    · subst hnk
      have hi' : ∫ t in (-T / 2)..(T / 2),
          fracBasisCos α (n + 1) (2 * Real.pi / T) t *
            classicalBasisCos (n + 1) (2 * Real.pi / T) t =
          (T / 2) * Real.cos (Real.pi * α / 2) := by
        calc ∫ t in (-T / 2)..(T / 2),
              fracBasisCos α (n + 1) (2 * Real.pi / T) t *
                classicalBasisCos (n + 1) (2 * Real.pi / T) t
            = (T / 2) * ((2 / T) * ∫ t in (-T / 2)..(T / 2),
                fracBasisCos α (n + 1) (2 * Real.pi / T) t *
                  classicalBasisCos (n + 1) (2 * Real.pi / T) t) := by
              field_simp [hT.ne']
          _ = (T / 2) * Real.cos (Real.pi * α / 2) := by rw [hi]
      rw [hi']
      ring
    · have hi' : ∫ t in (-T / 2)..(T / 2),
          fracBasisCos α (n + 1) (2 * Real.pi / T) t *
            classicalBasisCos k (2 * Real.pi / T) t = 0 := by
        have h2T : (2 / T) ≠ 0 := div_ne_zero two_ne_zero hT.ne'
        exact (mul_eq_zero.mp hi).resolve_left h2T
      rw [hi', mul_zero, mul_zero]
  have hs_term : (fun n : ℕ ↦ b (n + 1) *
      ∫ t in (-T / 2)..(T / 2),
        fracBasisSin α (n + 1) (2 * Real.pi / T) t * classicalBasisCos k (2 * Real.pi / T) t) =
      (fun n : ℕ ↦ (T / 2) *
        (if n + 1 = k then b k * Real.sin (Real.pi * α / 2) else 0)) := by
    ext n
    have hi := integral_fracBasisSin_mul_cos α hT (Nat.succ_pos n) hk
    split_ifs at hi ⊢ with hnk
    · subst hnk
      have hi' : ∫ t in (-T / 2)..(T / 2),
          fracBasisSin α (n + 1) (2 * Real.pi / T) t *
            classicalBasisCos (n + 1) (2 * Real.pi / T) t =
          (T / 2) * Real.sin (Real.pi * α / 2) := by
        calc ∫ t in (-T / 2)..(T / 2),
              fracBasisSin α (n + 1) (2 * Real.pi / T) t *
                classicalBasisCos (n + 1) (2 * Real.pi / T) t
            = (T / 2) * ((2 / T) * ∫ t in (-T / 2)..(T / 2),
                fracBasisSin α (n + 1) (2 * Real.pi / T) t *
                  classicalBasisCos (n + 1) (2 * Real.pi / T) t) := by
              field_simp [hT.ne']
          _ = (T / 2) * Real.sin (Real.pi * α / 2) := by rw [hi]
      rw [hi']
      ring
    · have hi' : ∫ t in (-T / 2)..(T / 2),
          fracBasisSin α (n + 1) (2 * Real.pi / T) t *
            classicalBasisCos k (2 * Real.pi / T) t = 0 := by
        have h2T : (2 / T) ≠ 0 := div_ne_zero two_ne_zero hT.ne'
        exact (mul_eq_zero.mp hi).resolve_left h2T
      rw [hi', mul_zero, mul_zero]
  obtain ⟨k', rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))
  rw [hc_term, hs_term, tsum_mul_left, tsum_mul_left]
  have hsum_c :
      ∑' n : ℕ, (if n + 1 = k' + 1 then a (k' + 1) * Real.cos (Real.pi * α / 2) else 0) =
      a (k' + 1) * Real.cos (Real.pi * α / 2) := by
    convert tsum_ite_eq k' (fun _ ↦ a (k' + 1) * Real.cos (Real.pi * α / 2)) using 2 with n
    simp
  have hsum_s :
      ∑' n : ℕ, (if n + 1 = k' + 1 then b (k' + 1) * Real.sin (Real.pi * α / 2) else 0) =
      b (k' + 1) * Real.sin (Real.pi * α / 2) := by
    convert tsum_ite_eq k' (fun _ ↦ b (k' + 1) * Real.sin (Real.pi * α / 2)) using 2 with n
    simp
  rw [hsum_c, hsum_s, ffsToClassicalA_def]
  field_simp [hT.ne']

/-- Theorem 1, Eqs. (18)–(19): for $k \ge 1$,
$B_k = \frac{2}{T}\int_{-T/2}^{T/2} f(t; \alpha)\sin(k\omega t)\,dt =
b_k\cos(\pi\alpha/2) - a_k\sin(\pi\alpha/2)$. -/
theorem integral_fractionalFourierSeries_mul_sin_eq (α a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|))
    {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
          classicalBasisSin k (2 * Real.pi / T) t =
      ffsToClassicalB α a b k := by
  have hw_cont : Continuous (classicalBasisSin k (2 * Real.pi / T)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hw_bound : ∀ t, |classicalBasisSin k (2 * Real.pi / T) t| ≤ 1 := fun _ ↦
    Real.abs_sin_le_one _
  rw [integral_fractionalFourierSeries_weighted hw_cont hw_bound α a₀ ha hb (2 * Real.pi / T) T]
  have h0 : ∫ t in (-T / 2)..(T / 2), classicalBasisSin k (2 * Real.pi / T) t = 0 := by
    simpa [classicalBasisSin_apply] using integral_sin_nat_freq_shift_period hT hk 0
  rw [h0, mul_zero, zero_add, mul_add]
  have hc_term : (fun n : ℕ ↦ a (n + 1) *
      ∫ t in (-T / 2)..(T / 2),
        fracBasisCos α (n + 1) (2 * Real.pi / T) t * classicalBasisSin k (2 * Real.pi / T) t) =
      (fun n : ℕ ↦ (T / 2) *
        (if n + 1 = k then -a k * Real.sin (Real.pi * α / 2) else 0)) := by
    ext n
    have hi := integral_fracBasisCos_mul_sin α hT (Nat.succ_pos n) hk
    split_ifs at hi ⊢ with hnk
    · subst hnk
      have hi' : ∫ t in (-T / 2)..(T / 2),
          fracBasisCos α (n + 1) (2 * Real.pi / T) t *
            classicalBasisSin (n + 1) (2 * Real.pi / T) t =
          (T / 2) * (-Real.sin (Real.pi * α / 2)) := by
        calc ∫ t in (-T / 2)..(T / 2),
              fracBasisCos α (n + 1) (2 * Real.pi / T) t *
                classicalBasisSin (n + 1) (2 * Real.pi / T) t
            = (T / 2) * ((2 / T) * ∫ t in (-T / 2)..(T / 2),
                fracBasisCos α (n + 1) (2 * Real.pi / T) t *
                  classicalBasisSin (n + 1) (2 * Real.pi / T) t) := by
              field_simp [hT.ne']
          _ = (T / 2) * (-Real.sin (Real.pi * α / 2)) := by rw [hi]
      rw [hi']
      ring
    · have hi' : ∫ t in (-T / 2)..(T / 2),
          fracBasisCos α (n + 1) (2 * Real.pi / T) t *
            classicalBasisSin k (2 * Real.pi / T) t = 0 := by
        have h2T : (2 / T) ≠ 0 := div_ne_zero two_ne_zero hT.ne'
        exact (mul_eq_zero.mp hi).resolve_left h2T
      rw [hi', mul_zero, mul_zero]
  have hs_term : (fun n : ℕ ↦ b (n + 1) *
      ∫ t in (-T / 2)..(T / 2),
        fracBasisSin α (n + 1) (2 * Real.pi / T) t * classicalBasisSin k (2 * Real.pi / T) t) =
      (fun n : ℕ ↦ (T / 2) *
        (if n + 1 = k then b k * Real.cos (Real.pi * α / 2) else 0)) := by
    ext n
    have hi := integral_fracBasisSin_mul_sin α hT (Nat.succ_pos n) hk
    split_ifs at hi ⊢ with hnk
    · subst hnk
      have hi' : ∫ t in (-T / 2)..(T / 2),
          fracBasisSin α (n + 1) (2 * Real.pi / T) t *
            classicalBasisSin (n + 1) (2 * Real.pi / T) t =
          (T / 2) * Real.cos (Real.pi * α / 2) := by
        calc ∫ t in (-T / 2)..(T / 2),
              fracBasisSin α (n + 1) (2 * Real.pi / T) t *
                classicalBasisSin (n + 1) (2 * Real.pi / T) t
            = (T / 2) * ((2 / T) * ∫ t in (-T / 2)..(T / 2),
                fracBasisSin α (n + 1) (2 * Real.pi / T) t *
                  classicalBasisSin (n + 1) (2 * Real.pi / T) t) := by
              field_simp [hT.ne']
          _ = (T / 2) * Real.cos (Real.pi * α / 2) := by rw [hi]
      rw [hi']
      ring
    · have hi' : ∫ t in (-T / 2)..(T / 2),
          fracBasisSin α (n + 1) (2 * Real.pi / T) t *
            classicalBasisSin k (2 * Real.pi / T) t = 0 := by
        have h2T : (2 / T) ≠ 0 := div_ne_zero two_ne_zero hT.ne'
        exact (mul_eq_zero.mp hi).resolve_left h2T
      rw [hi', mul_zero, mul_zero]
  obtain ⟨k', rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))
  rw [hc_term, hs_term, tsum_mul_left, tsum_mul_left]
  have hsum_c :
      ∑' n : ℕ, (if n + 1 = k' + 1 then -a (k' + 1) * Real.sin (Real.pi * α / 2) else 0) =
      -a (k' + 1) * Real.sin (Real.pi * α / 2) := by
    convert tsum_ite_eq k' (fun _ ↦ -a (k' + 1) * Real.sin (Real.pi * α / 2)) using 2 with n
    simp
  have hsum_s :
      ∑' n : ℕ, (if n + 1 = k' + 1 then b (k' + 1) * Real.cos (Real.pi * α / 2) else 0) =
      b (k' + 1) * Real.cos (Real.pi * α / 2) := by
    convert tsum_ite_eq k' (fun _ ↦ b (k' + 1) * Real.cos (Real.pi * α / 2)) using 2 with n
    simp
  rw [hsum_c, hsum_s, ffsToClassicalB_def]
  field_simp [hT.ne']
  ring

/-- Theorem 1, Eq. (14b): direct extraction of fractional cosine coefficients by projecting onto
$\varphi_{1,k}^\alpha(t) = \cos(k\omega t + \pi\alpha/2)$:
$a_k = \frac{2}{T}\int_{-T/2}^{T/2} f(t; \alpha)\cos(k\omega t + \pi\alpha/2)\,dt$. -/
theorem integral_fractionalFourierSeries_mul_fracBasisCos_eq (α a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|))
    {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
          fracBasisCos α k (2 * Real.pi / T) t =
      a k := by
  have hlin : (fun t ↦ fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
        fracBasisCos α k (2 * Real.pi / T) t) =
      (fun t ↦ Real.cos (Real.pi * α / 2) *
          (fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
            classicalBasisCos k (2 * Real.pi / T) t) -
        Real.sin (Real.pi * α / 2) *
          (fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
            classicalBasisSin k (2 * Real.pi / T) t)) := by
    ext t
    simp only [fracBasisCos_apply, classicalBasisCos_apply, classicalBasisSin_apply, Real.cos_add]
    ring
  have hf_cont := continuous_fractionalFourierSeries α a₀ ha hb (2 * Real.pi / T)
  have hic : IntervalIntegrable
      (fun t ↦ Real.cos (Real.pi * α / 2) *
        (fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
          classicalBasisCos k (2 * Real.pi / T) t))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (hf_cont.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have his : IntervalIntegrable
      (fun t ↦ Real.sin (Real.pi * α / 2) *
        (fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
          classicalBasisSin k (2 * Real.pi / T) t))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (hf_cont.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [hlin, integral_sub hic his,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcalc : (2 / T) *
      (Real.cos (Real.pi * α / 2) *
          (∫ t in (-T / 2)..(T / 2),
            fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
              classicalBasisCos k (2 * Real.pi / T) t) -
        Real.sin (Real.pi * α / 2) *
          (∫ t in (-T / 2)..(T / 2),
            fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
              classicalBasisSin k (2 * Real.pi / T) t)) =
      classicalToFfsA α (ffsToClassicalA α a b) (ffsToClassicalB α a b) k := by
    rw [classicalToFfsA_def,
      ← integral_fractionalFourierSeries_mul_cos_eq α a₀ ha hb hT hk,
      ← integral_fractionalFourierSeries_mul_sin_eq α a₀ ha hb hT hk]
    ring
  rw [hcalc, classicalToFfsA_ffsToClassical]

/-- Theorem 1, Eq. (14c): direct extraction of fractional sine coefficients by projecting onto
$\varphi_{2,k}^\alpha(t) = \sin(k\omega t + \pi\alpha/2)$:
$b_k = \frac{2}{T}\int_{-T/2}^{T/2} f(t; \alpha)\sin(k\omega t + \pi\alpha/2)\,dt$. -/
theorem integral_fractionalFourierSeries_mul_fracBasisSin_eq (α a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|))
    {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    (2 / T) * ∫ t in (-T / 2)..(T / 2),
        fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
          fracBasisSin α k (2 * Real.pi / T) t =
      b k := by
  have hlin : (fun t ↦ fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
        fracBasisSin α k (2 * Real.pi / T) t) =
      (fun t ↦ Real.sin (Real.pi * α / 2) *
          (fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
            classicalBasisCos k (2 * Real.pi / T) t) +
        Real.cos (Real.pi * α / 2) *
          (fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
            classicalBasisSin k (2 * Real.pi / T) t)) := by
    ext t
    simp only [fracBasisSin_apply, classicalBasisCos_apply, classicalBasisSin_apply, Real.sin_add]
    ring
  have hf_cont := continuous_fractionalFourierSeries α a₀ ha hb (2 * Real.pi / T)
  have hic : IntervalIntegrable
      (fun t ↦ Real.sin (Real.pi * α / 2) *
        (fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
          classicalBasisCos k (2 * Real.pi / T) t))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (hf_cont.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have his : IntervalIntegrable
      (fun t ↦ Real.cos (Real.pi * α / 2) *
        (fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
          classicalBasisSin k (2 * Real.pi / T) t))
      volume (-T / 2) (T / 2) :=
    (continuous_const.mul (hf_cont.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [hlin, integral_add hic his,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcalc : (2 / T) *
      (Real.sin (Real.pi * α / 2) *
          (∫ t in (-T / 2)..(T / 2),
            fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
              classicalBasisCos k (2 * Real.pi / T) t) +
        Real.cos (Real.pi * α / 2) *
          (∫ t in (-T / 2)..(T / 2),
            fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t *
              classicalBasisSin k (2 * Real.pi / T) t)) =
      classicalToFfsB α (ffsToClassicalA α a b) (ffsToClassicalB α a b) k := by
    rw [classicalToFfsB_def,
      ← integral_fractionalFourierSeries_mul_cos_eq α a₀ ha hb hT hk,
      ← integral_fractionalFourierSeries_mul_sin_eq α a₀ ha hb hT hk]
    ring
  rw [hcalc, classicalToFfsB_ffsToClassical]

/-- Bridge to Mathlib's canonical `AddCircle.fourierCoeff`: for any $T$-periodic function
$f : \mathrm{AddCircle}\ T \to \mathbb{C}$ agreeing on $[-T/2, T/2]$ with the fractional Fourier
series $f(t; \alpha)$, its $0$-th Mathlib Fourier coefficient equals $a_0 \cos(\pi\alpha/2)$. -/
theorem fourierCoeff_fractionalFourierSeries_zero (α a₀ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n|)) (hb : Summable (fun n ↦ |b n|))
    {T : ℝ} [hT : Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : ∀ t : ℝ, f (t : AddCircle T) =
      (fractionalFourierSeries α a₀ a b (2 * Real.pi / T) t : ℂ)) :
    fourierCoeff f 0 = (a₀ * Real.cos (Real.pi * α / 2) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral f 0 (-T / 2)]
  have hsub : -T / 2 + T = T / 2 := by ring
  rw [hsub]
  have hfun : (fun x : ℝ ↦ @fourier T (-0) x • f x) =
      (fun x : ℝ ↦ (fractionalFourierSeries α a₀ a b (2 * Real.pi / T) x : ℂ)) := by
    ext x
    simp [hf x]
  rw [hfun, intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul,
    integral_fractionalFourierSeries_eq α a₀ ha hb hT.out, Complex.ofReal_mul]

end Papers.arxiv_2212_00049

end
