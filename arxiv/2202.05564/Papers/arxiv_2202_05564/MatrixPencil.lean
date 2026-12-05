module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziao Qin, Haifan Yin, Yandi Cao, Weidong
   Li, David Gesbert, "A Partial Reciprocity-based Channel Prediction Framework for FDD Massive
   MIMO with High Mobility", arXiv:2202.05564 (v1), https://arxiv.org/abs/2202.05564, DOI:
   https://doi.org/10.1109/TWC.2022.3178499. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2202_05564.AngleDelayDFT
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Matrix Pencil Doppler Estimation and Noisy MDL/SVD Analysis

Formalizes Sections 3.2 and 3.3 of `arXiv:2202.05564v1`, covering Assumption 1 (CSI-delay
quasi-stationarity), the Hankel-like Matrix Pencil (MP) matrices `P₀`, `P₁`, `Z₀`, `Z₁`, `A_u`,
`Z₂`, their Vandermonde factorizations, a concrete counterexample to the literal statement of
Lemma 1 together with the sharp Hua–Sarkar repair, Algorithm 1 (`alg1`) end-to-end support and
Doppler recovery, and Case-1 defect/repair analyses for the Section 3.3 minimum description
length (MDL) criterion and truncated SVD submatrices.

All theorems are proved under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2202_05564.mpMatrixP0`, `Papers.arxiv_2202_05564.mpMatrixP1`,
  `Papers.arxiv_2202_05564.mpPoleDiag`, `Papers.arxiv_2202_05564.mpLeftVandermonde`,
  `Papers.arxiv_2202_05564.mpAmpDiag`, `Papers.arxiv_2202_05564.mpRightVandermonde`,
  `Papers.arxiv_2202_05564.mpMatrixP0_eq_mul`, and
  `Papers.arxiv_2202_05564.mpMatrixP1_eq_mul`.
- `Papers.arxiv_2202_05564.assumption1_exact_extrapolation` and
  `Papers.arxiv_2202_05564.assumption1_drift_bound`.
- `Papers.arxiv_2202_05564.lemma1_literal_eigenvalue_eq_pole_false`,
  `Papers.arxiv_2202_05564.rank_mpLeftVandermonde_mul_ampDiag`,
  `Papers.arxiv_2202_05564.rank_mpRightVandermonde`,
  `Papers.arxiv_2202_05564.mpPencil_pinv_mul_eq`,
  `Papers.arxiv_2202_05564.lemma1_pole_is_eigenvalue`,
  `Papers.arxiv_2202_05564.lemma1_nonzero_eigenvalue_eq_pole`, and
  `Papers.arxiv_2202_05564.lemma1_square_eigenvalue_eq_pole`.
- `Papers.arxiv_2202_05564.alg1ProjSamples`, `Papers.arxiv_2202_05564.alg1MatrixP0`,
  `Papers.arxiv_2202_05564.alg1MatrixP1`, `Papers.arxiv_2202_05564.alg1DopplerFromPole`,
  `Papers.arxiv_2202_05564.alg1_support_and_pole_recovery`, and
  `Papers.arxiv_2202_05564.alg1_exact_channel_pipeline`.
- `Papers.arxiv_2202_05564.paperMdlObjective`,
  `Papers.arxiv_2202_05564.paperMdlObjective_nonneg`,
  `Papers.arxiv_2202_05564.paperMdlObjective_last_eq_zero`, and
  `Papers.arxiv_2202_05564.waxKailathMdl`.
- `Papers.arxiv_2202_05564.augmentedPencilMatrix`,
  `Papers.arxiv_2202_05564.augmentedPencilMatrix_eq_mul`,
  `Papers.arxiv_2202_05564.rank_augmentedPencilMatrix_le`,
  `Papers.arxiv_2202_05564.truncatedSVD_augmentedPencilMatrix_eq_self`,
  `Papers.arxiv_2202_05564.eq560_truncatedSVD_pole_recovery`,
  `Papers.arxiv_2202_05564.eq565_svd_submatrix_defect`, and
  `Papers.arxiv_2202_05564.eq565_svd_submatrix_repair`.

## Source correspondence

- Assumption 1 (`assumption csi delay time`, `bare_jrnl.tex`, lines 448–450):
  `assumption1_exact_extrapolation`, `assumption1_drift_bound`.
- Eq. `\eqref{mp prediction second matrix}`, `\eqref{mp prediction first matrix}` (lines 454–471):
  `mpMatrixP1`, `mpMatrixP0`.
- Eqs. `\eqref{mp prediction eigenvalue}`–`\eqref{mp prediction solve first}` (lines 473–505):
  `mpPoleDiag`, `mpLeftVandermonde`, `mpRightVandermonde`, `mpAmpDiag`, `mpMatrixP0_eq_mul`,
  `mpMatrixP1_eq_mul`.
- Lemma 1 (`lemma MPP proof`, `\eqref{mp eigenvalue}`, lines 508–514):
  `lemma1_literal_eigenvalue_eq_pole_false`, `mpPencil_pinv_mul_eq`, `lemma1_pole_is_eigenvalue`,
  `lemma1_nonzero_eigenvalue_eq_pole`, `lemma1_square_eigenvalue_eq_pole`.
- Algorithm 1 (`alg1`, lines 517–536): `alg1ProjSamples`, `alg1MatrixP0`, `alg1MatrixP1`,
  `alg1DopplerFromPole`, `alg1_support_and_pole_recovery`, `alg1_exact_channel_pipeline`.
- Section 3.3 Eq. `\eqref{mdl M value}`–`\eqref{mdl truncated prediction matrix}` (lines 541–569):
  `paperMdlObjective`, `waxKailathMdl`, `augmentedPencilMatrix`, `augmentedPencilMatrix_eq_mul`,
  `rank_augmentedPencilMatrix_le`, `truncatedSVD_augmentedPencilMatrix_eq_self`,
  `eq560_truncatedSVD_pole_recovery`, `eq565_svd_submatrix_defect`, `eq565_svd_submatrix_repair`.

## Formalization Notes

- Case-1 typo in Eq. `\eqref{mp prediction second eigenvalue matrix}` (`bare_jrnl.tex`, lines
  489–490): the `(1, 2)` entry of `Z₂` is printed as `z₁(i)^{L-1}` instead of `z₁(i)^{L-2}`
  and the `(2, 1)` entry is printed as `z₁(i)^{L-1}` instead of `z₂(i)^{L-1}`
  (`eq489_rightVandermonde_typo_counterexample`).
- Case-1 overstatement in Lemma 1 (`bare_jrnl.tex`, lines 508–514): the literal claim that every
  eigenvalue of `P₀† P₁` equals a pole `z_m` fails when `L > M` because `0` is always an
  eigenvalue (`lemma1_literal_eigenvalue_eq_pole_false`), and distinct poles `Function.Injective z`
  plus nonzero amplitudes `∀ m, a m ≠ 0` are needed for the Hua–Sarkar theorem
  (`lemma1_nonzero_eigenvalue_eq_pole`, `lemma1_square_eigenvalue_eq_pole`).
- Case-1 missing penalty in Eq. `\eqref{mdl M value}` (`bare_jrnl.tex`, lines 541–547): the
  Wax–Kailath penalty term `x (2 L - x) / 2 * log N_L` is omitted, so `paperMdlObjective ≥ 0`
  everywhere and attains `0` at `x = L - 1` independently of `M` and the singular values.
- Case-1 indexing defect in Eq. `\eqref{mdl truncated prediction matrix}` (`bare_jrnl.tex`, lines
  564–568): slicing `V_M` to rows `1:M-1` and `2:M` yields `M - 1` columns of rank `< M` (and `0`
  columns when `M = 1`), instead of rows `2:L+1` and `1:L` (`eq565_svd_submatrix_defect`,
  `eq565_svd_submatrix_repair`).
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2202_05564

/-! ### 1. Matrix Pencil Matrices and Vandermonde Factorizations -/

/-- Hankel-like prediction matrix `P₀` of size `(N_L - L) × L` formed from time samples
`g : Fin N_L → ℂ`, with `(r, c)` entry `g(r + L - 1 - c)`. -/
def mpMatrixP0 (L N_L : ℕ) (g : Fin N_L → ℂ) : Matrix (Fin (N_L - L)) (Fin L) ℂ :=
  fun r c ↦ if h : r.1 + (L - 1 - c.1) < N_L then g ⟨r.1 + (L - 1 - c.1), h⟩ else 0

/-- Definitional expansion of `mpMatrixP0`. -/
theorem mpMatrixP0_def (L N_L : ℕ) (g : Fin N_L → ℂ) :
    mpMatrixP0 L N_L g =
      fun r c ↦ if h : r.1 + (L - 1 - c.1) < N_L then g ⟨r.1 + (L - 1 - c.1), h⟩ else 0 := by
  rfl

/-- Entrywise evaluation of `mpMatrixP0`. -/
@[simp, grind =]
theorem mpMatrixP0_apply (L N_L : ℕ) (g : Fin N_L → ℂ)
    (r : Fin (N_L - L)) (c : Fin L) :
    mpMatrixP0 L N_L g r c =
      if h : r.1 + (L - 1 - c.1) < N_L then g ⟨r.1 + (L - 1 - c.1), h⟩ else 0 := by rfl

/-- Simplified entrywise evaluation of `mpMatrixP0` when `L ≤ N_L`. -/
theorem mpMatrixP0_apply_of_le {L N_L : ℕ} (hLN : L ≤ N_L) (g : Fin N_L → ℂ)
    (r : Fin (N_L - L)) (c : Fin L) :
    mpMatrixP0 L N_L g r c = g ⟨r.1 + (L - 1 - c.1), by omega⟩ := by
  have h : r.1 + (L - 1 - c.1) < N_L := by omega
  rw [mpMatrixP0_apply, dite_eq_left h]

/-- Shifted Hankel-like prediction matrix `P₁` of size `(N_L - L) × L` formed from time samples
`g : Fin N_L → ℂ`, with `(r, c)` entry `g(r + L - c)`. -/
def mpMatrixP1 (L N_L : ℕ) (g : Fin N_L → ℂ) : Matrix (Fin (N_L - L)) (Fin L) ℂ :=
  fun r c ↦ if h : r.1 + (L - c.1) < N_L then g ⟨r.1 + (L - c.1), h⟩ else 0

/-- Definitional expansion of `mpMatrixP1`. -/
theorem mpMatrixP1_def (L N_L : ℕ) (g : Fin N_L → ℂ) :
    mpMatrixP1 L N_L g =
      fun r c ↦ if h : r.1 + (L - c.1) < N_L then g ⟨r.1 + (L - c.1), h⟩ else 0 := by rfl

/-- Entrywise evaluation of `mpMatrixP1`. -/
@[simp, grind =]
theorem mpMatrixP1_apply (L N_L : ℕ) (g : Fin N_L → ℂ)
    (r : Fin (N_L - L)) (c : Fin L) :
    mpMatrixP1 L N_L g r c =
      if h : r.1 + (L - c.1) < N_L then g ⟨r.1 + (L - c.1), h⟩ else 0 := by rfl

/-- Simplified entrywise evaluation of `mpMatrixP1` when `L ≤ N_L`. -/
theorem mpMatrixP1_apply_of_le {L N_L : ℕ} (hLN : L ≤ N_L) (g : Fin N_L → ℂ)
    (r : Fin (N_L - L)) (c : Fin L) :
    mpMatrixP1 L N_L g r c = g ⟨r.1 + (L - c.1), by omega⟩ := by
  have h : r.1 + (L - c.1) < N_L := by omega
  rw [mpMatrixP1_apply, dite_eq_left h]

/-- Diagonal pole matrix `Z₀ = diag(z₁, ..., z_M)`. -/
def mpPoleDiag (M : ℕ) (z : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal z

/-- Definitional expansion of `mpPoleDiag`. -/
theorem mpPoleDiag_def (M : ℕ) (z : Fin M → ℂ) :
    mpPoleDiag M z = Matrix.diagonal z := by rfl

/-- Entrywise evaluation of `mpPoleDiag`. -/
@[simp, grind =]
theorem mpPoleDiag_apply (M : ℕ) (z : Fin M → ℂ) (i j : Fin M) :
    mpPoleDiag M z i j = if i = j then z i else 0 := by rfl

/-- Left Vandermonde factor `Z₁` of size `K × M` with `(r, m)` entry `z m ^ r`. -/
def mpLeftVandermonde (M K : ℕ) (z : Fin M → ℂ) : Matrix (Fin K) (Fin M) ℂ :=
  fun r m ↦ z m ^ r.1

/-- Definitional expansion of `mpLeftVandermonde`. -/
theorem mpLeftVandermonde_def (M K : ℕ) (z : Fin M → ℂ) :
    mpLeftVandermonde M K z = fun r m ↦ z m ^ r.1 := by rfl

/-- Entrywise evaluation of `mpLeftVandermonde`. -/
@[simp, grind =]
theorem mpLeftVandermonde_apply (M K : ℕ) (z : Fin M → ℂ) (r : Fin K) (m : Fin M) :
    mpLeftVandermonde M K z r m = z m ^ r.1 := by rfl

/-- Diagonal amplitude matrix `A_u = diag(a₁, ..., a_M)`. -/
def mpAmpDiag (M : ℕ) (a : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal a

/-- Definitional expansion of `mpAmpDiag`. -/
theorem mpAmpDiag_def (M : ℕ) (a : Fin M → ℂ) :
    mpAmpDiag M a = Matrix.diagonal a := by rfl

/-- Entrywise evaluation of `mpAmpDiag`. -/
@[simp, grind =]
theorem mpAmpDiag_apply (M : ℕ) (a : Fin M → ℂ) (i j : Fin M) :
    mpAmpDiag M a i j = if i = j then a i else 0 := by rfl

/-- Right Vandermonde factor `Z₂` of size `M × L` with `(m, c)` entry `z m ^ (L - 1 - c)`. -/
def mpRightVandermonde (M L : ℕ) (z : Fin M → ℂ) : Matrix (Fin M) (Fin L) ℂ :=
  fun m c ↦ z m ^ (L - 1 - c.1)

/-- Definitional expansion of `mpRightVandermonde`. -/
theorem mpRightVandermonde_def (M L : ℕ) (z : Fin M → ℂ) :
    mpRightVandermonde M L z = fun m c ↦ z m ^ (L - 1 - c.1) := by rfl

/-- Entrywise evaluation of `mpRightVandermonde`. -/
@[simp, grind =]
theorem mpRightVandermonde_apply (M L : ℕ) (z : Fin M → ℂ) (m : Fin M) (c : Fin L) :
    mpRightVandermonde M L z m c = z m ^ (L - 1 - c.1) := by rfl

/-- Vandermonde factorization `P₀ = Z₁ * A_u * Z₂` for a pure `M`-pole exponential sum
`g(t) = ∑ m, a m * z m ^ t` whenever `L ≤ N_L`. -/
theorem mpMatrixP0_eq_mul {M L N_L : ℕ} (hLN : L ≤ N_L)
    (a z : Fin M → ℂ) (g : Fin N_L → ℂ)
    (hg : ∀ t : Fin N_L, g t = ∑ m : Fin M, a m * z m ^ t.1) :
    mpMatrixP0 L N_L g =
      mpLeftVandermonde M (N_L - L) z * mpAmpDiag M a * mpRightVandermonde M L z := by
  ext r c
  rw [mpMatrixP0_apply_of_le hLN g r c, hg, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mpAmpDiag_def, Matrix.mul_diagonal, mpLeftVandermonde_apply, mpRightVandermonde_apply,
    pow_add]
  ring

/-- Shifted Vandermonde factorization `P₁ = Z₁ * A_u * Z₀ * Z₂` for a pure `M`-pole exponential
sum `g(t) = ∑ m, a m * z m ^ t` whenever `L ≤ N_L`. -/
theorem mpMatrixP1_eq_mul {M L N_L : ℕ} (hLN : L ≤ N_L)
    (a z : Fin M → ℂ) (g : Fin N_L → ℂ)
    (hg : ∀ t : Fin N_L, g t = ∑ m : Fin M, a m * z m ^ t.1) :
    mpMatrixP1 L N_L g =
      mpLeftVandermonde M (N_L - L) z * mpAmpDiag M a * mpPoleDiag M z *
        mpRightVandermonde M L z := by
  ext r c
  rw [mpMatrixP1_apply_of_le hLN g r c, hg, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mpPoleDiag_def, Matrix.mul_diagonal, mpAmpDiag_def, Matrix.mul_diagonal,
    mpLeftVandermonde_apply, mpRightVandermonde_apply]
  have hpow : r.1 + (L - c.1) = r.1 + (1 + (L - 1 - c.1)) := by omega
  change a m * z m ^ (r.1 + (L - c.1)) = z m ^ r.1 * a m * z m * z m ^ (L - 1 - c.1)
  rw [hpow, pow_add, pow_add, pow_one]
  ring

/-- Case-1 typo counterexample for the `(1, 2)` and `(2, 1)` entries printed in
`bare_jrnl.tex` lines 489–490 (`Z₂`): substituting `z 0 ^ (L - 1)` in the `(1, 2)` entry `(0, 1)`
breaks the factorization `P₀ = Z₁ * A_u * Z₂` already at `M = 2, L = 3, N_L = 5`. -/
theorem eq489_rightVandermonde_typo_counterexample :
    let M := 2
    let L := 3
    let N_L := 5
    let a : Fin M → ℂ := ![1, 1]
    let z : Fin M → ℂ := ![2, 3]
    let g : Fin N_L → ℂ := fun t ↦ ∑ m : Fin M, a m * z m ^ t.1
    let Z₂typo : Matrix (Fin M) (Fin L) ℂ := fun m c ↦
      if m = 0 ∧ c = 1 then z 0 ^ (L - 1)
      else if m = 1 ∧ c = 0 then z 0 ^ (L - 1)
      else mpRightVandermonde M L z m c
    mpMatrixP0 L N_L g ≠ mpLeftVandermonde M (N_L - L) z * mpAmpDiag M a * Z₂typo := by
  intro M L N_L a z g Z₂typo h
  have h01 := congr_fun₂ h ⟨0, by decide⟩ ⟨1, by decide⟩
  rw [mpMatrixP0_apply_of_le (by omega : L ≤ N_L), Matrix.mul_apply] at h01
  simp only [mpAmpDiag_def, Matrix.mul_diagonal, mpLeftVandermonde_apply] at h01
  dsimp only [M, L, N_L, g, a, z, Z₂typo] at h01
  simp only [Fin.sum_univ_two, mpRightVandermonde_apply, Fin.ext_iff] at h01
  norm_num at h01

/-! ### 2. Assumption 1: CSI-Delay Extrapolation and Perturbation Bound -/

private lemma norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) *
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

private lemma steerVec_eq_exp_I (N_h N_v : ℕ) (lh lv freq c θ φ : ℝ) (ij : Fin N_h × Fin N_v) :
    steerVec N_h N_v lh lv freq c θ φ ij =
      Complex.exp (Complex.I *
        ((2 * Real.pi * (lh * freq / c) * (ij.1 : ℝ) * Real.cos θ * Real.cos φ +
          2 * Real.pi * (lv * freq / c) * (ij.2 : ℝ) * Real.cos θ : ℝ) : ℂ)) := by
  rw [steerVec_apply, steerHoriz_apply, steerVert_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Under exact stationarity across the CSI delay `T_d` (Assumption 1), each path component of
the downlink channel `dlPathChannel` advances by the pure Doppler-delay phase factor
`exp(j * w_p^d * T_d)`. -/
theorem assumption1_exact_extrapolation (N_h N_v P : ℕ) (lh lv fU fD c : ℝ)
    (ch : MultipathChannel P) (t Td freq : ℝ) (ij : Fin N_h × Fin N_v) :
    dlPathChannel N_h N_v P lh lv fU fD c ch (t + Td) freq ij =
      ∑ p : Fin P,
        (ch.dlGain p * steerVec N_h N_v lh lv fD c (ch.zenith p) (ch.azimuth p) ij *
          Complex.exp (Complex.I * ((-2 * Real.pi * freq * ch.delay p -
            2 * Real.pi * (fD - fU) * ch.delay p +
            dopplerShift ch.velocity (ch.speedAngleCos p) fD c * t : ℝ) : ℂ))) *
          Complex.exp (Complex.I *
            ((dopplerShift ch.velocity (ch.speedAngleCos p) fD c * Td : ℝ) : ℂ)) := by
  rw [dlPathChannel_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_assoc (ch.dlGain p * steerVec N_h N_v lh lv fD c (ch.zenith p) (ch.azimuth p) ij),
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Quantitative channel norm error bound for `dlPathChannel` at time `t + T_d` when the
multipath parameters drift from `ch₁` to `ch₂` during the CSI delay `T_d` (Assumption 1). -/
theorem assumption1_drift_bound (N_h N_v P : ℕ) (lh lv fU fD c : ℝ)
    (ch₁ ch₂ : MultipathChannel P) (t Td freq : ℝ) :
    ‖dlPathChannel N_h N_v P lh lv fU fD c ch₂ (t + Td) freq -
        dlPathChannel N_h N_v P lh lv fU fD c ch₁ (t + Td) freq‖ ≤
      ∑ p : Fin P,
        (‖ch₂.dlGain p - ch₁.dlGain p‖ +
          ‖ch₁.dlGain p‖ *
            (2 * Real.pi * |lh * fD / c| * (N_h : ℝ) *
                (|ch₂.zenith p - ch₁.zenith p| + |ch₂.azimuth p - ch₁.azimuth p|) +
              2 * Real.pi * |lv * fD / c| * (N_v : ℝ) * |ch₂.zenith p - ch₁.zenith p| +
              2 * Real.pi * |freq + (fD - fU)| * |ch₂.delay p - ch₁.delay p| +
              |dopplerShift ch₂.velocity (ch₂.speedAngleCos p) fD c -
                dopplerShift ch₁.velocity (ch₁.speedAngleCos p) fD c| * |t + Td|)) := by
  have hrhs_nonneg : 0 ≤ ∑ p : Fin P,
      (‖ch₂.dlGain p - ch₁.dlGain p‖ +
        ‖ch₁.dlGain p‖ *
          (2 * Real.pi * |lh * fD / c| * (N_h : ℝ) *
              (|ch₂.zenith p - ch₁.zenith p| + |ch₂.azimuth p - ch₁.azimuth p|) +
            2 * Real.pi * |lv * fD / c| * (N_v : ℝ) * |ch₂.zenith p - ch₁.zenith p| +
            2 * Real.pi * |freq + (fD - fU)| * |ch₂.delay p - ch₁.delay p| +
            |dopplerShift ch₂.velocity (ch₂.speedAngleCos p) fD c -
              dopplerShift ch₁.velocity (ch₁.speedAngleCos p) fD c| * |t + Td|)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine (pi_norm_le_iff_of_nonneg hrhs_nonneg).mpr fun ij ↦ ?_
  rw [Pi.sub_apply, dlPathChannel_apply, dlPathChannel_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  set α₁ := steerVec N_h N_v lh lv fD c (ch₁.zenith p) (ch₁.azimuth p) ij
  set α₂ := steerVec N_h N_v lh lv fD c (ch₂.zenith p) (ch₂.azimuth p) ij
  set θ₁ := -2 * Real.pi * freq * ch₁.delay p - 2 * Real.pi * (fD - fU) * ch₁.delay p +
    dopplerShift ch₁.velocity (ch₁.speedAngleCos p) fD c * (t + Td)
  set θ₂ := -2 * Real.pi * freq * ch₂.delay p - 2 * Real.pi * (fD - fU) * ch₂.delay p +
    dopplerShift ch₂.velocity (ch₂.speedAngleCos p) fD c * (t + Td)
  set e₁ := Complex.exp (Complex.I * (θ₁ : ℂ))
  set e₂ := Complex.exp (Complex.I * (θ₂ : ℂ))
  have hα₁ : ‖α₁‖ = 1 := norm_steerVec N_h N_v lh lv fD c _ _ ij
  have hα₂ : ‖α₂‖ = 1 := norm_steerVec N_h N_v lh lv fD c _ _ ij
  have he₁ : ‖e₁‖ = 1 := by
    dsimp only [e₁]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ₁
  have he₂ : ‖e₂‖ = 1 := by
    dsimp only [e₂]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ₂
  have hdecomp : ch₂.dlGain p * α₂ * e₂ - ch₁.dlGain p * α₁ * e₁ =
      (ch₂.dlGain p - ch₁.dlGain p) * α₂ * e₂ +
        ch₁.dlGain p * (α₂ - α₁) * e₂ + ch₁.dlGain p * α₁ * (e₂ - e₁) := by ring
  have htri : ‖ch₂.dlGain p * α₂ * e₂ - ch₁.dlGain p * α₁ * e₁‖ ≤
      ‖ch₂.dlGain p - ch₁.dlGain p‖ + ‖ch₁.dlGain p‖ * (‖α₂ - α₁‖ + ‖e₂ - e₁‖) := by
    rw [hdecomp]
    calc ‖(ch₂.dlGain p - ch₁.dlGain p) * α₂ * e₂ + ch₁.dlGain p * (α₂ - α₁) * e₂ +
          ch₁.dlGain p * α₁ * (e₂ - e₁)‖
        ≤ ‖(ch₂.dlGain p - ch₁.dlGain p) * α₂ * e₂‖ + ‖ch₁.dlGain p * (α₂ - α₁) * e₂‖ +
            ‖ch₁.dlGain p * α₁ * (e₂ - e₁)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖ch₂.dlGain p - ch₁.dlGain p‖ +
            ‖ch₁.dlGain p‖ * (‖α₂ - α₁‖ + ‖e₂ - e₁‖) := by
          simp only [norm_mul, hα₁, hα₂, he₂, mul_one]; ring
  have hα_bd : ‖α₂ - α₁‖ ≤
      2 * Real.pi * |lh * fD / c| * (N_h : ℝ) *
          (|ch₂.zenith p - ch₁.zenith p| + |ch₂.azimuth p - ch₁.azimuth p|) +
        2 * Real.pi * |lv * fD / c| * (N_v : ℝ) * |ch₂.zenith p - ch₁.zenith p| := by
    rw [show α₂ = steerVec N_h N_v lh lv fD c (ch₂.zenith p) (ch₂.azimuth p) ij from rfl,
      show α₁ = steerVec N_h N_v lh lv fD c (ch₁.zenith p) (ch₁.azimuth p) ij from rfl,
      steerVec_eq_exp_I, steerVec_eq_exp_I]
    refine (norm_exp_I_mul_sub_le _ _).trans ?_
    have hcos_prod : |Real.cos (ch₂.zenith p) * Real.cos (ch₂.azimuth p) -
        Real.cos (ch₁.zenith p) * Real.cos (ch₁.azimuth p)| ≤
        |ch₂.zenith p - ch₁.zenith p| + |ch₂.azimuth p - ch₁.azimuth p| := by
      have hid : Real.cos (ch₂.zenith p) * Real.cos (ch₂.azimuth p) -
          Real.cos (ch₁.zenith p) * Real.cos (ch₁.azimuth p) =
          (Real.cos (ch₂.zenith p) - Real.cos (ch₁.zenith p)) * Real.cos (ch₂.azimuth p) +
            Real.cos (ch₁.zenith p) * (Real.cos (ch₂.azimuth p) - Real.cos (ch₁.azimuth p)) := by
        ring
      rw [hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        calc |Real.cos (ch₂.zenith p) - Real.cos (ch₁.zenith p)| * |Real.cos (ch₂.azimuth p)|
            ≤ |ch₂.zenith p - ch₁.zenith p| * 1 :=
              mul_le_mul (Real.abs_cos_sub_cos_le _ _) (Real.abs_cos_le_one _)
                (abs_nonneg _) (abs_nonneg _)
          _ = |ch₂.zenith p - ch₁.zenith p| := mul_one _
      · rw [abs_mul]
        calc |Real.cos (ch₁.zenith p)| * |Real.cos (ch₂.azimuth p) - Real.cos (ch₁.azimuth p)|
            ≤ 1 * |ch₂.azimuth p - ch₁.azimuth p| :=
              mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_sub_cos_le _ _)
                (abs_nonneg _) zero_le_one
          _ = |ch₂.azimuth p - ch₁.azimuth p| := one_mul _
    have hphase :
        (2 * Real.pi * (lh * fD / c) * (ij.1 : ℝ) *
            Real.cos (ch₂.zenith p) * Real.cos (ch₂.azimuth p) +
          2 * Real.pi * (lv * fD / c) * (ij.2 : ℝ) * Real.cos (ch₂.zenith p)) -
        (2 * Real.pi * (lh * fD / c) * (ij.1 : ℝ) *
            Real.cos (ch₁.zenith p) * Real.cos (ch₁.azimuth p) +
          2 * Real.pi * (lv * fD / c) * (ij.2 : ℝ) * Real.cos (ch₁.zenith p)) =
        2 * Real.pi * (lh * fD / c) * (ij.1 : ℝ) *
            (Real.cos (ch₂.zenith p) * Real.cos (ch₂.azimuth p) -
              Real.cos (ch₁.zenith p) * Real.cos (ch₁.azimuth p)) +
          2 * Real.pi * (lv * fD / c) * (ij.2 : ℝ) *
            (Real.cos (ch₂.zenith p) - Real.cos (ch₁.zenith p)) := by ring
    rw [hphase]
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hij1 : (ij.1 : ℝ) ≤ N_h := Nat.cast_le.mpr ij.1.isLt.le
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h2pi,
        abs_of_nonneg (a := (ij.1 : ℝ)) (Nat.cast_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hij1 (by positivity)) hcos_prod
        (abs_nonneg _) (by positivity)
    · have hij2 : (ij.2 : ℝ) ≤ N_v := Nat.cast_le.mpr ij.2.isLt.le
      have hcos : |Real.cos (ch₂.zenith p) - Real.cos (ch₁.zenith p)| ≤
          |ch₂.zenith p - ch₁.zenith p| := Real.abs_cos_sub_cos_le _ _
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h2pi,
        abs_of_nonneg (a := (ij.2 : ℝ)) (Nat.cast_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hij2 (by positivity)) hcos
        (abs_nonneg _) (by positivity)
  have he_bd : ‖e₂ - e₁‖ ≤
      2 * Real.pi * |freq + (fD - fU)| * |ch₂.delay p - ch₁.delay p| +
        |dopplerShift ch₂.velocity (ch₂.speedAngleCos p) fD c -
          dopplerShift ch₁.velocity (ch₁.speedAngleCos p) fD c| * |t + Td| := by
    refine (norm_exp_I_mul_sub_le θ₂ θ₁).trans ?_
    have hθ : θ₂ - θ₁ =
        (-(2 * Real.pi * (freq + (fD - fU))) * (ch₂.delay p - ch₁.delay p)) +
          (dopplerShift ch₂.velocity (ch₂.speedAngleCos p) fD c -
            dopplerShift ch₁.velocity (ch₁.speedAngleCos p) fD c) * (t + Td) := by
      dsimp only [θ₂, θ₁]; ring
    rw [hθ]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
    · rw [abs_mul]
  have hsum : ‖α₂ - α₁‖ + ‖e₂ - e₁‖ ≤
      2 * Real.pi * |lh * fD / c| * (N_h : ℝ) *
          (|ch₂.zenith p - ch₁.zenith p| + |ch₂.azimuth p - ch₁.azimuth p|) +
        2 * Real.pi * |lv * fD / c| * (N_v : ℝ) * |ch₂.zenith p - ch₁.zenith p| +
        2 * Real.pi * |freq + (fD - fU)| * |ch₂.delay p - ch₁.delay p| +
        |dopplerShift ch₂.velocity (ch₂.speedAngleCos p) fD c -
          dopplerShift ch₁.velocity (ch₁.speedAngleCos p) fD c| * |t + Td| := by
    linarith [hα_bd, he_bd]
  exact htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)))

/-! ### 3. Lemma 1: Literal Counterexample and Sharp Hua–Sarkar Repair -/

/-- Counterexample to the literal statement of Lemma 1 (`bare_jrnl.tex`, lines 508–514):
for `M = 1`, `L = 2`, `N_L = 4`, `a = ![1]`, `z = ![1]` (satisfying `M ≤ L ≤ N_L - M`,
injective nonzero poles, and nonzero amplitudes), the nonzero vector `v = ![1, -1]` satisfies
`(P₀† P₁) v = 0 • v`, even though `0 ≠ z 0`. -/
theorem lemma1_literal_eigenvalue_eq_pole_false :
    let M : ℕ := 1
    let L : ℕ := 2
    let N_L : ℕ := 4
    let a : Fin M → ℂ := ![1]
    let z : Fin M → ℂ := ![1]
    let g : Fin N_L → ℂ := fun t ↦ ∑ m : Fin M, a m * z m ^ t.1
    let v : Fin L → ℂ := ![1, -1]
    M ≤ L ∧ L ≤ N_L - M ∧ Function.Injective z ∧ (∀ m, a m ≠ 0) ∧ (∀ m, z m ≠ 0) ∧
      v ≠ 0 ∧ ((mpMatrixP0 L N_L g).pinv * mpMatrixP1 L N_L g) *ᵥ v = (0 : ℂ) • v ∧
      ∀ m : Fin M, (0 : ℂ) ≠ z m := by
  intro M L N_L a z g v
  refine ⟨by omega, by omega, fun i j _ ↦ Subsingleton.elim i j,
    fun m ↦ by fin_cases m; simp [a], fun m ↦ by fin_cases m; simp [z], ?_, ?_, ?_⟩
  · intro hv0
    have h0 := congr_fun hv0 0
    simp [v] at h0
  · have hP1v : mpMatrixP1 L N_L g *ᵥ v = 0 := by
      ext r
      change (mpMatrixP1 2 4 g *ᵥ v) r = 0
      simp only [Matrix.mulVec, dotProduct, mpMatrixP1_apply_of_le (by decide : 2 ≤ 4), g, a, z,
        v, M, L, N_L, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_pow, mul_one]
      ring
    rw [← Matrix.mulVec_mulVec, hP1v, Matrix.mulVec_zero, zero_smul]
  · intro m
    fin_cases m
    simp [z]

/-- Full column rank of `Z₁` whenever `M ≤ N_L - L` and the poles `z` are pairwise distinct. -/
theorem rank_mpLeftVandermonde {M K : ℕ} {z : Fin M → ℂ} (hMK : M ≤ K)
    (hz : Function.Injective z) :
    (mpLeftVandermonde M K z).rank = M := by
  refine ((Matrix.rank_eq_card_iff_mulVec_injective _).mpr ?_).trans (Fintype.card_fin M)
  intro u w huw
  suffices h : u - w = 0 from sub_eq_zero.mp h
  have hv : mpLeftVandermonde M K z *ᵥ (u - w) = 0 := by
    rw [Matrix.mulVec_sub, huw, sub_self]
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz fun i ↦ ?_
  have hrow := congr_fun hv ⟨i.1, Nat.lt_of_lt_of_le i.isLt hMK⟩
  simpa only [Matrix.mulVec, dotProduct, mpLeftVandermonde_apply, mul_comm ((u - w) _),
    Pi.zero_apply] using hrow

/-- Full column rank of `Z₁ * A_u` whenever `M ≤ L ≤ N_L - M`, the poles `z` are pairwise
distinct, and every amplitude `a m` is nonzero. -/
theorem rank_mpLeftVandermonde_mul_ampDiag {M L N_L : ℕ} {a z : Fin M → ℂ}
    (hML : M ≤ L) (hLN : L ≤ N_L - M) (hz : Function.Injective z) (ha : ∀ m, a m ≠ 0) :
    (mpLeftVandermonde M (N_L - L) z * mpAmpDiag M a).rank = M := by
  have hMK : M ≤ N_L - L := by omega
  have hZ1 : Function.Injective (mpLeftVandermonde M (N_L - L) z).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mp
      ((rank_mpLeftVandermonde hMK hz).trans (Fintype.card_fin M).symm)
  refine ((Matrix.rank_eq_card_iff_mulVec_injective _).mpr ?_).trans (Fintype.card_fin M)
  intro u w huw
  suffices h : u - w = 0 from sub_eq_zero.mp h
  have hv : (mpLeftVandermonde M (N_L - L) z * mpAmpDiag M a) *ᵥ (u - w) = 0 := by
    rw [Matrix.mulVec_sub, huw, sub_self]
  rw [← Matrix.mulVec_mulVec] at hv
  have hav : mpAmpDiag M a *ᵥ (u - w) = 0 := hZ1 (hv.trans (Matrix.mulVec_zero _).symm)
  ext m
  have hm := congr_fun hav m
  rw [mpAmpDiag_def, Matrix.mulVec_diagonal, Pi.zero_apply] at hm
  exact (mul_eq_zero.mp hm).resolve_left (ha m)

/-- Full row rank of `Z₂` whenever `M ≤ L` and the poles `z` are pairwise distinct. -/
theorem rank_mpRightVandermonde {M L : ℕ} {z : Fin M → ℂ} (hML : M ≤ L)
    (hz : Function.Injective z) :
    (mpRightVandermonde M L z).rank = M := by
  refine ((Matrix.rank_eq_card_iff_vecMul_injective _).mpr ?_).trans (Fintype.card_fin M)
  intro u w huw
  suffices h : u - w = 0 from sub_eq_zero.mp h
  have hv : (u - w) ᵥ* mpRightVandermonde M L z = 0 := by
    ext c
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      Pi.zero_apply]
    exact sub_eq_zero.mpr (congr_fun huw c)
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz fun i ↦ ?_
  have hcol := congr_fun hv ⟨L - 1 - i.1, by omega⟩
  have hexp : L - 1 - (L - 1 - i.1) = i.1 := by omega
  simpa only [Matrix.vecMul, dotProduct, mpRightVandermonde_apply, hexp, Pi.zero_apply] using hcol

private lemma mpRightVandermonde_mul_pinv {M L : ℕ} {z : Fin M → ℂ}
    (hML : M ≤ L) (hz : Function.Injective z) :
    mpRightVandermonde M L z * (mpRightVandermonde M L z).pinv = 1 := by
  have hrank : (mpRightVandermonde M L z).rank = Fintype.card (Fin M) :=
    (rank_mpRightVandermonde hML hz).trans (Fintype.card_fin M).symm
  have hinj : Function.Injective (mpRightVandermonde M L z).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective _).mp hrank
  have hunit : IsUnit ((mpRightVandermonde M L z * (mpRightVandermonde M L z)ᴴ).det) :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective _).mpr hinj)
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hunit]

/-- Exact pseudoinverse matrix-pencil factorization `P₀† P₁ = Z₂† Z₀ Z₂` under the Hua–Sarkar
conditions `M ≤ L ≤ N_L - M`, pairwise distinct poles `z`, and nonzero amplitudes `a`. -/
theorem mpPencil_pinv_mul_eq {M L N_L : ℕ} {a z : Fin M → ℂ} {g : Fin N_L → ℂ}
    (hML : M ≤ L) (hLN : L ≤ N_L - M) (hz : Function.Injective z) (ha : ∀ m, a m ≠ 0)
    (hg : ∀ t : Fin N_L, g t = ∑ m : Fin M, a m * z m ^ t.1) :
    (mpMatrixP0 L N_L g).pinv * mpMatrixP1 L N_L g =
      (mpRightVandermonde M L z).pinv * mpPoleDiag M z * mpRightVandermonde M L z := by
  have hLN' : L ≤ N_L := le_trans hLN (Nat.sub_le N_L M)
  let L₀ := mpLeftVandermonde M (N_L - L) z * mpAmpDiag M a
  let R₀ := mpRightVandermonde M L z
  have hP0 : mpMatrixP0 L N_L g = L₀ * R₀ := mpMatrixP0_eq_mul hLN' a z g hg
  have hP1 : mpMatrixP1 L N_L g = L₀ * mpPoleDiag M z * R₀ := mpMatrixP1_eq_mul hLN' a z g hg
  have hL₀ : L₀.rank = Fintype.card (Fin M) :=
    (rank_mpLeftVandermonde_mul_ampDiag hML hLN hz ha).trans (Fintype.card_fin M).symm
  have hR₀ : R₀.rank = Fintype.card (Fin M) :=
    (rank_mpRightVandermonde hML hz).trans (Fintype.card_fin M).symm
  have hP0_pinv : (mpMatrixP0 L N_L g).pinv =
      R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (L₀ᴴ * L₀)⁻¹ * L₀ᴴ :=
    (Matrix.isMoorePenroseInverse_of_full_rank_mul hP0 hL₀ hR₀).eq_pinv.symm
  have hLgram : IsUnit (L₀ᴴ * L₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card L₀).mpr hL₀)
  have hRinj : Function.Injective R₀.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective R₀).mp hR₀
  have hR_pinv : R₀.pinv = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ :=
    Matrix.pinv_eq_of_vecMul_injective hRinj
  calc (mpMatrixP0 L N_L g).pinv * mpMatrixP1 L N_L g
      = (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (L₀ᴴ * L₀)⁻¹ * L₀ᴴ) * (L₀ * mpPoleDiag M z * R₀) := by
          rw [hP0_pinv, hP1]
    _ = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * ((L₀ᴴ * L₀)⁻¹ * (L₀ᴴ * L₀)) * mpPoleDiag M z * R₀ := by
          simp only [Matrix.mul_assoc]
    _ = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * mpPoleDiag M z * R₀ := by
          rw [Matrix.nonsing_inv_mul _ hLgram, Matrix.mul_one]
    _ = R₀.pinv * mpPoleDiag M z * R₀ := by rw [hR_pinv]

/-- Every pole `z m` is an eigenvalue of `P₀† P₁` with explicit eigenvector `Z₂† e_m` under
the Hua–Sarkar hypotheses. -/
theorem lemma1_pole_is_eigenvalue {M L N_L : ℕ} {a z : Fin M → ℂ} {g : Fin N_L → ℂ}
    (hML : M ≤ L) (hLN : L ≤ N_L - M) (hz : Function.Injective z) (ha : ∀ m, a m ≠ 0)
    (hg : ∀ t : Fin N_L, g t = ∑ m : Fin M, a m * z m ^ t.1) (m : Fin M) :
    let v : Fin L → ℂ := (mpRightVandermonde M L z).pinv *ᵥ Pi.single m (1 : ℂ)
    v ≠ 0 ∧ ((mpMatrixP0 L N_L g).pinv * mpMatrixP1 L N_L g) *ᵥ v = z m • v := by
  intro v
  have hZ2 : mpRightVandermonde M L z * (mpRightVandermonde M L z).pinv = 1 :=
    mpRightVandermonde_mul_pinv hML hz
  have hZ2v : mpRightVandermonde M L z *ᵥ v = Pi.single m (1 : ℂ) := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, hZ2, Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · intro hv0
    have hm := congr_fun hZ2v m
    rw [hv0, Matrix.mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at hm
    exact one_ne_zero hm.symm
  · rw [mpPencil_pinv_mul_eq hML hLN hz ha hg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hZ2v]
    have hdiag : mpPoleDiag M z *ᵥ Pi.single m (1 : ℂ) = z m • Pi.single m 1 := by
      ext k
      rw [mpPoleDiag_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with hkm
      · subst hkm; simp
      · simp
    rw [hdiag, Matrix.mulVec_smul]

/-- Sharp Hua–Sarkar repair of Lemma 1 (`bare_jrnl.tex`, lines 508–514) for `M ≤ L ≤ N_L - M`:
every nonzero eigenvalue of `P₀† P₁` equals one of the poles `z m`. -/
theorem lemma1_nonzero_eigenvalue_eq_pole {M L N_L : ℕ} {a z : Fin M → ℂ} {g : Fin N_L → ℂ}
    (hML : M ≤ L) (hLN : L ≤ N_L - M) (hz : Function.Injective z) (ha : ∀ m, a m ≠ 0)
    (hg : ∀ t : Fin N_L, g t = ∑ m : Fin M, a m * z m ^ t.1)
    {lam : ℂ} {v : Fin L → ℂ} (hv : v ≠ 0) (hlam : lam ≠ 0)
    (heig : ((mpMatrixP0 L N_L g).pinv * mpMatrixP1 L N_L g) *ᵥ v = lam • v) :
    ∃ m : Fin M, lam = z m := by
  rw [mpPencil_pinv_mul_eq hML hLN hz ha hg] at heig
  have hZ2 : mpRightVandermonde M L z * (mpRightVandermonde M L z).pinv = 1 :=
    mpRightVandermonde_mul_pinv hML hz
  let u : Fin M → ℂ := mpRightVandermonde M L z *ᵥ v
  have hu0 : u ≠ 0 := by
    intro hu
    have hlv : lam • v = 0 := by
      rw [← heig, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change (mpRightVandermonde M L z).pinv *ᵥ (mpPoleDiag M z *ᵥ u) = 0
      rw [hu, Matrix.mulVec_zero, Matrix.mulVec_zero]
    exact hv ((smul_eq_zero.mp hlv).resolve_left hlam)
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hu0
  rw [Pi.zero_apply] at hm
  refine ⟨m, ?_⟩
  have hmul : (mpRightVandermonde M L z *
      ((mpRightVandermonde M L z).pinv * mpPoleDiag M z * mpRightVandermonde M L z)) *ᵥ v =
      lam • (mpRightVandermonde M L z *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hZ2, Matrix.one_mul, ← Matrix.mulVec_mulVec] at hmul
  have hcoord := congr_fun hmul m
  rw [mpPoleDiag_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
  exact mul_right_cancel₀ hm hcoord.symm

/-- Sharp Hua–Sarkar repair of Lemma 1 in the square case `L = M` (`L ≤ N_L - M`):
every eigenvalue (including `0`) of `P₀† P₁` equals one of the poles `z m`. -/
theorem lemma1_square_eigenvalue_eq_pole {M L N_L : ℕ} {a z : Fin M → ℂ} {g : Fin N_L → ℂ}
    (hLM : L = M) (hLN : L ≤ N_L - M) (hz : Function.Injective z) (ha : ∀ m, a m ≠ 0)
    (hg : ∀ t : Fin N_L, g t = ∑ m : Fin M, a m * z m ^ t.1)
    {lam : ℂ} {v : Fin L → ℂ} (hv : v ≠ 0)
    (heig : ((mpMatrixP0 L N_L g).pinv * mpMatrixP1 L N_L g) *ᵥ v = lam • v) :
    ∃ m : Fin M, lam = z m := by
  subst hLM
  rw [mpPencil_pinv_mul_eq le_rfl hLN hz ha hg] at heig
  have hZ2 : mpRightVandermonde L L z * (mpRightVandermonde L L z).pinv = 1 :=
    mpRightVandermonde_mul_pinv le_rfl hz
  have hZ2_inj : Function.Injective (mpRightVandermonde L L z).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mp
      ((rank_mpRightVandermonde le_rfl hz).trans (Fintype.card_fin L).symm)
  let u : Fin L → ℂ := mpRightVandermonde L L z *ᵥ v
  have hu0 : u ≠ 0 := fun hu ↦
    hv (hZ2_inj (hu.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hu0
  rw [Pi.zero_apply] at hm
  refine ⟨m, ?_⟩
  have hmul : (mpRightVandermonde L L z *
      ((mpRightVandermonde L L z).pinv * mpPoleDiag L z * mpRightVandermonde L L z)) *ᵥ v =
      lam • (mpRightVandermonde L L z *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hZ2, Matrix.one_mul, ← Matrix.mulVec_mulVec] at hmul
  have hcoord := congr_fun hmul m
  rw [mpPoleDiag_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
  exact mul_right_cancel₀ hm hcoord.symm

/-! ### 3b. Algorithm 1: Matrix Pencil Based UL Angle-Delay Support & Doppler Estimation -/

/-- Step 2 of Algorithm 1 (, `bare_jrnl.tex`, lines 517–536): per-bin angle-delay
DFT projection sequence `t ↦ ĝ_i^u(t)` extracted from uplink snapshots `samples`. -/
noncomputable def alg1ProjSamples (N_f N_h N_v N_L : ℕ)
    (samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    (i : Fin N_f × (Fin N_h × Fin N_v)) (t : Fin N_L) : ℂ :=
  angleDelayProj N_f N_h N_v (samples t) i

/-- Definitional expansion of `alg1ProjSamples`. -/
theorem alg1ProjSamples_def (N_f N_h N_v N_L : ℕ)
    (samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    (i : Fin N_f × (Fin N_h × Fin N_v)) :
    alg1ProjSamples N_f N_h N_v N_L samples i =
      fun t ↦ angleDelayProj N_f N_h N_v (samples t) i := by rfl

/-- Entrywise evaluation of `alg1ProjSamples`. -/
@[simp, grind =]
theorem alg1ProjSamples_apply (N_f N_h N_v N_L : ℕ)
    (samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    (i : Fin N_f × (Fin N_h × Fin N_v)) (t : Fin N_L) :
    alg1ProjSamples N_f N_h N_v N_L samples i t =
      angleDelayProj N_f N_h N_v (samples t) i := by rfl

/-- Step 7 of Algorithm 1: Matrix Pencil matrix `P₀(i)` formed from the
projected time series `alg1ProjSamples` at support index `i`. -/
noncomputable def alg1MatrixP0 (N_f N_h N_v L N_L : ℕ)
    (samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    (i : Fin N_f × (Fin N_h × Fin N_v)) : Matrix (Fin (N_L - L)) (Fin L) ℂ :=
  mpMatrixP0 L N_L (alg1ProjSamples N_f N_h N_v N_L samples i)

/-- Definitional expansion of `alg1MatrixP0`. -/
theorem alg1MatrixP0_def (N_f N_h N_v L N_L : ℕ)
    (samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    (i : Fin N_f × (Fin N_h × Fin N_v)) :
    alg1MatrixP0 N_f N_h N_v L N_L samples i =
      mpMatrixP0 L N_L (alg1ProjSamples N_f N_h N_v N_L samples i) := by rfl

/-- Step 7 of Algorithm 1: shifted Matrix Pencil matrix `P₁(i)` formed from
`alg1ProjSamples` at support index `i`. -/
noncomputable def alg1MatrixP1 (N_f N_h N_v L N_L : ℕ)
    (samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    (i : Fin N_f × (Fin N_h × Fin N_v)) : Matrix (Fin (N_L - L)) (Fin L) ℂ :=
  mpMatrixP1 L N_L (alg1ProjSamples N_f N_h N_v N_L samples i)

/-- Definitional expansion of `alg1MatrixP1`. -/
theorem alg1MatrixP1_def (N_f N_h N_v L N_L : ℕ)
    (samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    (i : Fin N_f × (Fin N_h × Fin N_v)) :
    alg1MatrixP1 N_f N_h N_v L N_L samples i =
      mpMatrixP1 L N_L (alg1ProjSamples N_f N_h N_v N_L samples i) := by rfl

/-- Step 8–12 of Algorithm 1: UL Doppler phase shift recovered from an extracted
unit-circle pole `z` via the signed principal argument `Complex.arg z`. -/
noncomputable def alg1DopplerFromPole (z : ℂ) : ℝ :=
  Complex.arg z

/-- Definitional expansion of `alg1DopplerFromPole`. -/
theorem alg1DopplerFromPole_def (z : ℂ) :
    alg1DopplerFromPole z = Complex.arg z := by rfl

/-- End-to-end correctness of Algorithm 1 (, `bare_jrnl.tex`, lines 517–536):
given snapshots `samples` and energy threshold `η ≤ 1`:
1. A minimum-cardinality `IsThresholdSupport` set exists, and any support `S` satisfying
   `IsThresholdSupport` achieves residual truncation energy `≤ (1 - η)` of total energy.
2. Under the per-bin `M`-exponential model `ĝ_i^u(t) = ∑_m a_m(i) z_m(i)^t` for `i ∈ S` with
   distinct poles `z_m(i) = exp(j w_m^u(i))` (`w_m^u(i) ∈ (-π, π]`), nonzero amplitudes
   `a_m(i) ≠ 0`, and `M ≤ L ≤ N_L - M`, for every `i ∈ S`:
   - `(P₀(i)† P₁(i)) = Z₂(i)† Z₀(i) Z₂(i)`,
   - every true pole `z_m(i)` is an eigenvalue of `P₀(i)† P₁(i)`,
   - every nonzero eigenvalue (and every eigenvalue when `L = M`) equals some pole `z_m(i)`, and
   - `alg1DopplerFromPole` and `signedArgDlPoleFromUl` recover exact UL/DL Doppler phases. -/
theorem alg1_support_and_pole_recovery (N_f N_h N_v M L N_L : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v]
    (samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ)
    {η : ℝ} (hη : η ≤ 1)
    {S : Finset (Fin N_f × (Fin N_h × Fin N_v))}
    (hS : IsThresholdSupport N_f N_h N_v samples η S)
    {a : (Fin N_f × (Fin N_h × Fin N_v)) → Fin M → ℂ}
    {wU : (Fin N_f × (Fin N_h × Fin N_v)) → Fin M → ℝ}
    (hML : M ≤ L) (hLN : L ≤ N_L - M)
    (hw_gt : ∀ i ∈ S, ∀ m, -Real.pi < wU i m)
    (hw_le : ∀ i ∈ S, ∀ m, wU i m ≤ Real.pi)
    (hz_inj : ∀ i ∈ S,
      Function.Injective (fun m ↦ Complex.exp (Complex.I * ((wU i m : ℝ) : ℂ))))
    (ha : ∀ i ∈ S, ∀ m, a i m ≠ 0)
    (hg : ∀ i ∈ S, ∀ t : Fin N_L,
      alg1ProjSamples N_f N_h N_v N_L samples i t =
        ulExponAmp (a i) (fun m ↦ Complex.exp (Complex.I * ((wU i m : ℝ) : ℂ))) t.1) :
    (∃ S_min : Finset (Fin N_f × (Fin N_h × Fin N_v)),
      IsThresholdSupport N_f N_h N_v samples η S_min ∧
      ∀ S', IsThresholdSupport N_f N_h N_v samples η S' → S_min.card ≤ S'.card) ∧
    (∑ l : Fin N_L, ∑ r : Fin N_f × (Fin N_h × Fin N_v),
        ‖samples l r - (∑ i ∈ S,
          angleDelayProj N_f N_h N_v (samples l) i • angleDelayCol N_f N_h N_v i) r‖ ^ 2 ≤
      (1 - η) * ∑ l : Fin N_L, ∑ r : Fin N_f × (Fin N_h × Fin N_v), ‖samples l r‖ ^ 2) ∧
    ∀ i ∈ S,
      let z : Fin M → ℂ := fun m ↦ Complex.exp (Complex.I * ((wU i m : ℝ) : ℂ))
      let P0 := alg1MatrixP0 N_f N_h N_v L N_L samples i
      let P1 := alg1MatrixP1 N_f N_h N_v L N_L samples i
      P0.pinv * P1 = (mpRightVandermonde M L z).pinv * mpPoleDiag M z * mpRightVandermonde M L z ∧
      (∀ m : Fin M, ∃ v : Fin L → ℂ, v ≠ 0 ∧ (P0.pinv * P1) *ᵥ v = z m • v) ∧
      (∀ {lam : ℂ} {v : Fin L → ℂ},
        v ≠ 0 → lam ≠ 0 → (P0.pinv * P1) *ᵥ v = lam • v → ∃ m : Fin M, lam = z m) ∧
      (L = M → ∀ {lam : ℂ} {v : Fin L → ℂ},
        v ≠ 0 → (P0.pinv * P1) *ᵥ v = lam • v → ∃ m : Fin M, lam = z m) ∧
      ∀ (fU fD : ℝ) (m : Fin M),
        alg1DopplerFromPole (z m) = wU i m ∧
        signedArgDlPoleFromUl fU fD (z m) =
          Complex.exp (Complex.I * ((wU i m * fD / fU : ℝ) : ℂ)) := by
  refine ⟨exists_minCard_thresholdSupport N_f N_h N_v samples hη,
    residual_energy_le_of_isThresholdSupport N_f N_h N_v hS, fun i hiS ↦ ?_⟩
  dsimp only
  let z : Fin M → ℂ := fun m ↦ Complex.exp (Complex.I * ((wU i m : ℝ) : ℂ))
  have hg_i : ∀ t : Fin N_L,
      alg1ProjSamples N_f N_h N_v N_L samples i t = ∑ m : Fin M, a i m * z m ^ t.1 := by
    intro t
    simpa only [ulExponAmp_apply] using hg i hiS t
  refine ⟨mpPencil_pinv_mul_eq hML hLN (hz_inj i hiS) (ha i hiS) hg_i,
    fun m ↦ ⟨_, lemma1_pole_is_eigenvalue hML hLN (hz_inj i hiS) (ha i hiS) hg_i m⟩,
    fun {lam v} hv hlam heig ↦
      lemma1_nonzero_eigenvalue_eq_pole hML hLN (hz_inj i hiS) (ha i hiS) hg_i hv hlam heig,
    fun hLM {lam v} hv heig ↦
      lemma1_square_eigenvalue_eq_pole hLM hLN (hz_inj i hiS) (ha i hiS) hg_i hv heig,
    fun fU fD m ↦ ⟨?_, ?_⟩⟩
  · rw [alg1DopplerFromPole_def]
    exact show Complex.arg (Complex.exp (Complex.I * ((wU i m : ℝ) : ℂ))) = wU i m by
      rw [mul_comm Complex.I _, Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨hw_gt i hiS m, hw_le i hiS m⟩
  · exact signedArgDlPoleFromUl_recovers (hw_gt i hiS m) (hw_le i hiS m)

/-- End-to-end exact Algorithm 1 pipeline on a sparse angle-delay channel
`samples t = ulDftApproxChannel N_f N_h N_v M S₀ a z t`: by unitarity of `angleDelayMatrix`,
`alg1ProjSamples` recovers `ulExponAmp (a i) (z i)` exactly on `S₀` (with `0` outside `S₀`),
`S₀` is an exact `η = 1` threshold support, and Algorithm 1 recovers all poles and UL/DL Doppler
shifts for every `i ∈ S₀`. -/
theorem alg1_exact_channel_pipeline (N_f N_h N_v M L N_L : ℕ)
    [NeZero N_f] [NeZero N_h] [NeZero N_v]
    (S₀ : Finset (Fin N_f × (Fin N_h × Fin N_v)))
    (a : (Fin N_f × (Fin N_h × Fin N_v)) → Fin M → ℂ)
    (wU : (Fin N_f × (Fin N_h × Fin N_v)) → Fin M → ℝ)
    (hML : M ≤ L) (hLN : L ≤ N_L - M)
    (hw_gt : ∀ i ∈ S₀, ∀ m, -Real.pi < wU i m)
    (hw_le : ∀ i ∈ S₀, ∀ m, wU i m ≤ Real.pi)
    (hz_inj : ∀ i ∈ S₀,
      Function.Injective (fun m ↦ Complex.exp (Complex.I * ((wU i m : ℝ) : ℂ))))
    (ha : ∀ i ∈ S₀, ∀ m, a i m ≠ 0) :
    let z : (Fin N_f × (Fin N_h × Fin N_v)) → Fin M → ℂ :=
      fun i m ↦ Complex.exp (Complex.I * ((wU i m : ℝ) : ℂ))
    let samples : Fin N_L → Fin N_f × (Fin N_h × Fin N_v) → ℂ :=
      fun t ↦ ulDftApproxChannel N_f N_h N_v M S₀ a z t.1
    (∀ i (t : Fin N_L),
      alg1ProjSamples N_f N_h N_v N_L samples i t =
        if i ∈ S₀ then ulExponAmp (a i) (z i) t.1 else 0) ∧
    IsThresholdSupport N_f N_h N_v samples 1 S₀ ∧
    ∀ i ∈ S₀,
      let P0 := alg1MatrixP0 N_f N_h N_v L N_L samples i
      let P1 := alg1MatrixP1 N_f N_h N_v L N_L samples i
      P0.pinv * P1 =
        (mpRightVandermonde M L (z i)).pinv * mpPoleDiag M (z i) * mpRightVandermonde M L (z i) ∧
      (∀ m : Fin M, ∃ v : Fin L → ℂ, v ≠ 0 ∧ (P0.pinv * P1) *ᵥ v = z i m • v) ∧
      (∀ {lam : ℂ} {v : Fin L → ℂ},
        v ≠ 0 → lam ≠ 0 → (P0.pinv * P1) *ᵥ v = lam • v → ∃ m : Fin M, lam = z i m) ∧
      ∀ (fU fD : ℝ) (m : Fin M),
        alg1DopplerFromPole (z i m) = wU i m ∧
        signedArgDlPoleFromUl fU fD (z i m) =
          Complex.exp (Complex.I * ((wU i m * fD / fU : ℝ) : ℂ)) := by
  intro z samples
  have hproj : ∀ i (t : Fin N_L),
      alg1ProjSamples N_f N_h N_v N_L samples i t =
        if i ∈ S₀ then ulExponAmp (a i) (z i) t.1 else 0 := by
    intro i t
    let c : Fin N_f × (Fin N_h × Fin N_v) → ℂ :=
      fun k ↦ if k ∈ S₀ then ulExponAmp (a k) (z k) t.1 else 0
    have hmul : samples t = angleDelayMatrix N_f N_h N_v *ᵥ c := by
      ext r
      rw [Matrix.mulVec, dotProduct]
      change ulDftApproxChannel N_f N_h N_v M S₀ a z t.1 r =
        ∑ i, angleDelayMatrix N_f N_h N_v r i * c i
      rw [ulDftApproxChannel_apply, Finset.sum_apply]
      simp_rw [Pi.smul_apply, smul_eq_mul, angleDelayCol_apply, c, mul_ite, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [alg1ProjSamples_apply, angleDelayProj_apply, hmul, Matrix.mulVec_mulVec,
      conjTranspose_mul_angleDelayMatrix, Matrix.one_mulVec]
  have hS : IsThresholdSupport N_f N_h N_v samples 1 S₀ := by
    rw [isThresholdSupport_iff, one_mul]
    refine le_of_eq (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [← Finset.sum_add_sum_compl S₀
      (fun i ↦ ‖angleDelayProj N_f N_h N_v (samples t) i‖ ^ 2)]
    have hcomp : ∑ i ∈ S₀ᶜ, ‖angleDelayProj N_f N_h N_v (samples t) i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hni : i ∉ S₀ := Finset.mem_compl.mp hi
        have hp : angleDelayProj N_f N_h N_v (samples t) i = 0 := by
          simpa [alg1ProjSamples_apply, hni] using hproj i t
        simp [hp]
    rw [hcomp, add_zero]
  have hrec := alg1_support_and_pole_recovery N_f N_h N_v M L N_L samples le_rfl hS
    hML hLN hw_gt hw_le hz_inj ha fun i hi t ↦ by
      simp only [hproj i t, hi, ↓reduceIte]
      rfl
  refine ⟨hproj, hS, fun i hi ↦ ?_⟩
  rcases hrec.2.2 i hi with ⟨hmp, heig, hnz, _, hdop⟩
  exact ⟨hmp, heig, hnz, hdop⟩

/-! ### 4. Section 3.3 MDL Criterion Eq. (542) and Truncated SVD Submatrices Eq. (565) -/

/-- Literal MDL objective function from Eq. `\eqref{mdl M value}` (`bare_jrnl.tex`, lines
541–547), which omits the Wax–Kailath complexity penalty. -/
noncomputable def paperMdlObjective (L N_L : ℕ) (s : Fin L → ℝ) (x : ℕ) (_hx : x < L) : ℝ :=
  Real.log (((∏ m ∈ Finset.univ.filter (fun m : Fin L ↦ x ≤ m.1),
      (s m) ^ (1 / ((L - x : ℕ) : ℝ))) /
      (((L - x : ℕ) : ℝ)⁻¹ *
        ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ x ≤ m.1), s m)) ^
    (-((N_L * (L - x) : ℕ) : ℝ)))

/-- Definitional expansion of `paperMdlObjective`. -/
theorem paperMdlObjective_def (L N_L : ℕ) (s : Fin L → ℝ) (x : ℕ) (hx : x < L) :
    paperMdlObjective L N_L s x hx =
      Real.log (((∏ m ∈ Finset.univ.filter (fun m : Fin L ↦ x ≤ m.1),
          (s m) ^ (1 / ((L - x : ℕ) : ℝ))) /
          (((L - x : ℕ) : ℝ)⁻¹ *
            ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ x ≤ m.1), s m)) ^
        (-((N_L * (L - x) : ℕ) : ℝ))) := by rfl

/-- Pointwise evaluation of `paperMdlObjective`. -/
@[simp, grind =]
theorem paperMdlObjective_apply (L N_L : ℕ) (s : Fin L → ℝ) (x : ℕ) (hx : x < L) :
    paperMdlObjective L N_L s x hx =
      Real.log (((∏ m ∈ Finset.univ.filter (fun m : Fin L ↦ x ≤ m.1),
          (s m) ^ (1 / ((L - x : ℕ) : ℝ))) /
          (((L - x : ℕ) : ℝ)⁻¹ *
            ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ x ≤ m.1), s m)) ^
        (-((N_L * (L - x) : ℕ) : ℝ))) := by rfl

private lemma card_filter_le_fin {L x : ℕ} (hx : x ≤ L) :
    (Finset.univ.filter (fun m : Fin L ↦ x ≤ m.1)).card = L - x := by
  have himg : Finset.univ.filter (fun m : Fin L ↦ x ≤ m.1) =
      (Finset.univ : Finset (Fin (L - x))).image
        (fun k : Fin (L - x) ↦ ⟨x + k.1, by omega⟩) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    exact ⟨fun hm ↦ ⟨⟨m.1 - x, by omega⟩, by dsimp; omega⟩, fun ⟨_, hk⟩ ↦ by omega⟩
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    ext
    simp only [Fin.mk.injEq] at hab
    omega

private lemma filter_last_fin {L : ℕ} (hL : 0 < L) :
    Finset.univ.filter (fun m : Fin L ↦ L - 1 ≤ m.1) =
      {⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩} := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- By the AM–GM inequality, the literal MDL objective `paperMdlObjective` of Eq. (542) is
nonnegative for all `x < L` whenever all singular values `s m` are strictly positive. -/
theorem paperMdlObjective_nonneg {L N_L : ℕ} (hL : 0 < L) (s : Fin L → ℝ)
    (hs : ∀ m, 0 < s m) (x : ℕ) (hx : x < L) :
    0 ≤ paperMdlObjective L N_L s x hx := by
  have hn_pos : (0 : ℝ) < ((L - x : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hx)
  let T : Finset (Fin L) := Finset.univ.filter (fun m : Fin L ↦ x ≤ m.1)
  have hcard : T.card = L - x := card_filter_le_fin hx.le
  let w : Fin L → ℝ := fun _ ↦ ((L - x : ℕ) : ℝ)⁻¹
  have hw_nonneg : ∀ m ∈ T, 0 ≤ w m := fun _ _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_sum : ∑ m ∈ T, w m = 1 := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hz_nonneg : ∀ m ∈ T, 0 ≤ s m := fun m _ ↦ (hs m).le
  have hamgm : ∏ m ∈ T, (s m) ^ (1 / ((L - x : ℕ) : ℝ)) ≤
      ((L - x : ℕ) : ℝ)⁻¹ * ∑ m ∈ T, s m := by
    simpa only [w, one_div, Finset.mul_sum] using
      Real.geom_mean_le_arith_mean_weighted T w s hw_nonneg hw_sum hz_nonneg
  have hTne : T.Nonempty :=
    ⟨⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
  have hG_pos : 0 < ∏ m ∈ T, (s m) ^ (1 / ((L - x : ℕ) : ℝ)) :=
    Finset.prod_pos fun m _ ↦ Real.rpow_pos_of_pos (hs m) _
  have hA_pos : 0 < ((L - x : ℕ) : ℝ)⁻¹ * ∑ m ∈ T, s m :=
    mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun m _ ↦ hs m) hTne)
  have hratio_pos : 0 < (∏ m ∈ T, (s m) ^ (1 / ((L - x : ℕ) : ℝ))) /
      (((L - x : ℕ) : ℝ)⁻¹ * ∑ m ∈ T, s m) := div_pos hG_pos hA_pos
  have hratio_le : (∏ m ∈ T, (s m) ^ (1 / ((L - x : ℕ) : ℝ))) /
      (((L - x : ℕ) : ℝ)⁻¹ * ∑ m ∈ T, s m) ≤ 1 := (div_le_one hA_pos).mpr hamgm
  have hexp_nonneg : (0 : ℝ) ≤ ((N_L * (L - x) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpow_le : ((∏ m ∈ T, (s m) ^ (1 / ((L - x : ℕ) : ℝ))) /
      (((L - x : ℕ) : ℝ)⁻¹ * ∑ m ∈ T, s m)) ^ ((N_L * (L - x) : ℕ) : ℝ) ≤ 1 :=
    Real.rpow_le_one hratio_pos.le hratio_le hexp_nonneg
  have hpow_pos : 0 < ((∏ m ∈ T, (s m) ^ (1 / ((L - x : ℕ) : ℝ))) /
      (((L - x : ℕ) : ℝ)⁻¹ * ∑ m ∈ T, s m)) ^ ((N_L * (L - x) : ℕ) : ℝ) :=
    Real.rpow_pos_of_pos hratio_pos _
  rw [paperMdlObjective_apply, Real.rpow_neg hratio_pos.le]
  exact Real.log_nonneg ((one_le_inv₀ hpow_pos).mpr hpow_le)

/-- Because the Wax–Kailath penalty is missing in Eq. (542), `paperMdlObjective` always attains
its global minimum value `0` at `x = L - 1` regardless of the true signal rank `M` or `s`. -/
theorem paperMdlObjective_last_eq_zero {L N_L : ℕ} (hL : 0 < L) (s : Fin L → ℝ)
    (hs : 0 < s ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) :
    paperMdlObjective L N_L s (L - 1) (Nat.sub_lt hL Nat.one_pos) = 0 := by
  have hdiff : L - (L - 1) = 1 := by omega
  rw [paperMdlObjective_apply, filter_last_fin hL, hdiff]
  simp only [Nat.cast_one, one_div, inv_one, Real.rpow_one, Finset.prod_singleton,
    Finset.sum_singleton, one_mul, div_self hs.ne', Real.one_rpow, Real.log_one]

/-- Repaired Wax–Kailath MDL objective adding the penalty `(x (2 L - x) / 2) * log N_L`. -/
noncomputable def waxKailathMdl (L N_L : ℕ) (s : Fin L → ℝ) (x : ℕ) (hx : x < L) : ℝ :=
  paperMdlObjective L N_L s x hx + ((x * (2 * L - x) : ℕ) : ℝ) / 2 * Real.log (N_L : ℝ)

/-- Definitional expansion of `waxKailathMdl`. -/
theorem waxKailathMdl_def (L N_L : ℕ) (s : Fin L → ℝ) (x : ℕ) (hx : x < L) :
    waxKailathMdl L N_L s x hx =
      paperMdlObjective L N_L s x hx +
        ((x * (2 * L - x) : ℕ) : ℝ) / 2 * Real.log (N_L : ℝ) := by rfl

/-- Pointwise evaluation of `waxKailathMdl`. -/
@[simp, grind =]
theorem waxKailathMdl_apply (L N_L : ℕ) (s : Fin L → ℝ) (x : ℕ) (hx : x < L) :
    waxKailathMdl L N_L s x hx =
      paperMdlObjective L N_L s x hx +
        ((x * (2 * L - x) : ℕ) : ℝ) / 2 * Real.log (N_L : ℝ) := by rfl

/-- Under `waxKailathMdl`, if the tail singular values `{m | k ≤ m}` equal a common positive
constant `c` and `1 < N_L`, then `k` strictly beats every larger candidate `x > k`. -/
theorem waxKailathMdl_lt_of_const_tail {L N_L : ℕ} (hL : 0 < L) (hN : 1 < N_L)
    (s : Fin L → ℝ) (hs : ∀ m, 0 < s m) {k x : ℕ} (hkx : k < x) (hx : x < L)
    {c : ℝ} (hconst : ∀ m : Fin L, k ≤ m.1 → s m = c) :
    waxKailathMdl L N_L s k (lt_trans hkx hx) < waxKailathMdl L N_L s x hx := by
  have hkL : k < L := lt_trans hkx hx
  have hn_pos : (0 : ℝ) < ((L - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkL)
  let T : Finset (Fin L) := Finset.univ.filter (fun m : Fin L ↦ k ≤ m.1)
  have hcard : T.card = L - k := card_filter_le_fin hkL.le
  let w : Fin L → ℝ := fun _ ↦ ((L - k : ℕ) : ℝ)⁻¹
  have hw_nonneg : ∀ m ∈ T, 0 ≤ w m := fun _ _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_sum : ∑ m ∈ T, w m = 1 := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have heq_mean : ∏ m ∈ T, (s m) ^ (1 / ((L - k : ℕ) : ℝ)) =
      ((L - k : ℕ) : ℝ)⁻¹ * ∑ m ∈ T, s m := by
    simpa only [w, one_div, Finset.mul_sum] using
      Real.geom_mean_eq_arith_mean_weighted_of_constant T w s c hw_nonneg hw_sum
        (fun m _ ↦ (hs m).le) fun m hm _ ↦ hconst m (Finset.mem_filter.mp hm).2
  have hTne : T.Nonempty :=
    ⟨⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
  have hA_pos : 0 < ((L - k : ℕ) : ℝ)⁻¹ * ∑ m ∈ T, s m :=
    mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun m _ ↦ hs m) hTne)
  have hk_zero : paperMdlObjective L N_L s k hkL = 0 := by
    rw [paperMdlObjective_apply]
    change Real.log (((∏ m ∈ T, (s m) ^ (1 / ((L - k : ℕ) : ℝ))) /
      (((L - k : ℕ) : ℝ)⁻¹ * ∑ m ∈ T, s m)) ^ (-((N_L * (L - k) : ℕ) : ℝ))) = 0
    rw [heq_mean, div_self hA_pos.ne', Real.one_rpow, Real.log_one]
  have hx_nonneg : 0 ≤ paperMdlObjective L N_L s x hx :=
    paperMdlObjective_nonneg hL s hs x hx
  have hpen_nat : k * (2 * L - k) < x * (2 * L - x) := by
    have hk2 : k ≤ 2 * L := by omega
    have hx2 : x ≤ 2 * L := by omega
    have hzx : (k : ℤ) * (2 * L - k) < (x : ℤ) * (2 * L - x) := by
      have hdiff : (x : ℤ) * (2 * L - x) - (k : ℤ) * (2 * L - k) =
          ((x : ℤ) - k) * (2 * L - x - k) := by ring
      have hpos : (0 : ℤ) < ((x : ℤ) - k) * (2 * L - x - k) :=
        mul_pos (by omega) (by omega)
      omega
    zify [hk2, hx2]
    exact hzx
  have hpen_real : ((k * (2 * L - k) : ℕ) : ℝ) < ((x * (2 * L - x) : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hpen_nat
  have hlog : 0 < Real.log (N_L : ℝ) := Real.log_pos (by exact_mod_cast hN)
  rw [waxKailathMdl_apply, waxKailathMdl_apply, hk_zero, zero_add]
  have hpen_lt : ((k * (2 * L - k) : ℕ) : ℝ) / 2 * Real.log (N_L : ℝ) <
      ((x * (2 * L - x) : ℕ) : ℝ) / 2 * Real.log (N_L : ℝ) := by gcongr
  linarith

/-- Augmented prediction matrix `P_{1,0} = [p(t_{L+1}) | P₀]` of size `(N_L - L) × (L + 1)`
from Eq. `\eqref{mdl new prediction matrix}` (`bare_jrnl.tex`, line 550). -/
def augmentedPencilMatrix (L N_L : ℕ) (g : Fin N_L → ℂ) :
    Matrix (Fin (N_L - L)) (Fin (L + 1)) ℂ :=
  fun r c ↦ if h : r.1 + (L - c.1) < N_L then g ⟨r.1 + (L - c.1), h⟩ else 0

/-- Definitional expansion of `augmentedPencilMatrix`. -/
theorem augmentedPencilMatrix_def (L N_L : ℕ) (g : Fin N_L → ℂ) :
    augmentedPencilMatrix L N_L g =
      fun r c ↦ if h : r.1 + (L - c.1) < N_L then g ⟨r.1 + (L - c.1), h⟩ else 0 := by rfl

/-- Entrywise evaluation of `augmentedPencilMatrix`. -/
@[simp, grind =]
theorem augmentedPencilMatrix_apply (L N_L : ℕ) (g : Fin N_L → ℂ)
    (r : Fin (N_L - L)) (c : Fin (L + 1)) :
    augmentedPencilMatrix L N_L g r c =
      if h : r.1 + (L - c.1) < N_L then g ⟨r.1 + (L - c.1), h⟩ else 0 := by rfl

/-- Dropping the first column (`p(t_{L+1})`) of `augmentedPencilMatrix` yields `mpMatrixP0`. -/
theorem augmentedPencilMatrix_submatrix_succ (L N_L : ℕ) (g : Fin N_L → ℂ) :
    (augmentedPencilMatrix L N_L g).submatrix id Fin.succ = mpMatrixP0 L N_L g := by
  ext r c
  simp only [Matrix.submatrix_apply, id_eq, augmentedPencilMatrix_apply, mpMatrixP0_apply,
    Fin.val_succ, show L - (c.1 + 1) = L - 1 - c.1 by omega]

/-- Dropping the last column (`p(t_1)`) of `augmentedPencilMatrix` yields `mpMatrixP1`. -/
theorem augmentedPencilMatrix_submatrix_castSucc (L N_L : ℕ) (g : Fin N_L → ℂ) :
    (augmentedPencilMatrix L N_L g).submatrix id Fin.castSucc = mpMatrixP1 L N_L g := by
  ext r c
  simp only [Matrix.submatrix_apply, id_eq, augmentedPencilMatrix_apply, mpMatrixP1_apply,
    Fin.val_castSucc]

/-- The rank-`M` truncated SVD `Matrix.truncatedSVD` of `augmentedPencilMatrix` has rank at most
`M`. -/
theorem augmentedPencilMatrix_truncatedSVD_rank_le (L N_L M : ℕ) (g : Fin N_L → ℂ) :
    ((augmentedPencilMatrix L N_L g).truncatedSVD M).rank ≤ M :=
  Matrix.rank_truncatedSVD_le _ M

/-- Case-1 index defect in Eqs. `\eqref{mdl truncated prediction matrix}` (lines 565–566):
slicing `V_M : Matrix (Fin (L + 1)) (Fin M) ℂ` to rows `0..M-2` (`1:M-1`) and `1..M-1` (`2:M`)
and taking conjugate transposes gives matrices with `M - 1` columns whose ranks are strictly less
than `M` whenever `1 ≤ M` (and collapses to `0` columns when `M = 1`), contradicting rank-`M`
Matrix Pencil estimation. -/
theorem eq565_svd_submatrix_defect {L M N_L : ℕ} (hM : 1 ≤ M) (hML : M ≤ L + 1)
    (U_M : Matrix (Fin (N_L - L)) (Fin M) ℂ) (Λ_M : Matrix (Fin M) (Fin M) ℂ)
    (V_M : Matrix (Fin (L + 1)) (Fin M) ℂ) :
    let V₀ : Matrix (Fin (M - 1)) (Fin M) ℂ :=
      V_M.submatrix (Fin.castLE (by omega) : Fin (M - 1) → Fin (L + 1)) id
    let V₁ : Matrix (Fin (M - 1)) (Fin M) ℂ :=
      V_M.submatrix (fun i : Fin (M - 1) ↦ ⟨i.1 + 1, by omega⟩) id
    let P₀M := U_M * Λ_M * V₀ᴴ
    let P₁M := U_M * Λ_M * V₁ᴴ
    V₀ᴴ.rank ≤ M - 1 ∧ V₁ᴴ.rank ≤ M - 1 ∧
      P₀M.rank < M ∧ P₁M.rank < M ∧ (P₀M.pinv * P₁M).rank < M := by
  intro V₀ V₁ P₀M P₁M
  have hV₀ : V₀ᴴ.rank ≤ M - 1 := by
    simpa only [Fintype.card_fin] using V₀ᴴ.rank_le_card_width
  have hV₁ : V₁ᴴ.rank ≤ M - 1 := by
    simpa only [Fintype.card_fin] using V₁ᴴ.rank_le_card_width
  have hP₀M : P₀M.rank < M := by
    have hle : P₀M.rank ≤ V₀ᴴ.rank := Matrix.rank_mul_le_right (U_M * Λ_M) V₀ᴴ
    omega
  have hP₁M : P₁M.rank < M := by
    have hle : P₁M.rank ≤ V₁ᴴ.rank := Matrix.rank_mul_le_right (U_M * Λ_M) V₁ᴴ
    omega
  have hprod : (P₀M.pinv * P₁M).rank < M :=
    (Matrix.rank_mul_le_right P₀M.pinv P₁M).trans_lt hP₁M
  exact ⟨hV₀, hV₁, hP₀M, hP₁M, hprod⟩

/-- When `M = 1`, the row-sliced factors `V₀ᴴ` and `V₁ᴴ` in Eq. (565)–(566) have `0` columns, so
`P₀M.pinv * P₁M = 0`. -/
theorem eq565_svd_submatrix_defect_eq_one {L N_L : ℕ}
    (U₁ : Matrix (Fin (N_L - L)) (Fin 1) ℂ) (Λ₁ : Matrix (Fin 1) (Fin 1) ℂ)
    (V₁ : Matrix (Fin (L + 1)) (Fin 1) ℂ) :
    let V₀_sub : Matrix (Fin 0) (Fin 1) ℂ :=
      V₁.submatrix (Fin.castLE (Nat.zero_le _) : Fin 0 → Fin (L + 1)) id
    let V₁_sub : Matrix (Fin 0) (Fin 1) ℂ :=
      V₁.submatrix (fun i : Fin 0 ↦ i.elim0) id
    (U₁ * Λ₁ * V₀_subᴴ).pinv * (U₁ * Λ₁ * V₁_subᴴ) = 0 := by
  intro V₀_sub V₁_sub
  ext i j
  exact j.elim0

/-- Sharp Case-1 index repair for Eq. (565)–(566): given any rank-`M` factorization
`A = U_M * Λ_M * V_Mᴴ` of an `(N_L - L) × (L + 1)` matrix `A`, slicing rows `2:L+1`
(`Fin.succ`) and `1:L` (`Fin.castSucc`) of `V_M` recovers the `L`-column submatrices
`A.submatrix id Fin.succ` (`P₀`) and `A.submatrix id Fin.castSucc` (`P₁`). -/
theorem eq565_svd_submatrix_repair {L M N_L : ℕ}
    (A : Matrix (Fin (N_L - L)) (Fin (L + 1)) ℂ)
    (U_M : Matrix (Fin (N_L - L)) (Fin M) ℂ) (Λ_M : Matrix (Fin M) (Fin M) ℂ)
    (V_M : Matrix (Fin (L + 1)) (Fin M) ℂ) (hA : A = U_M * Λ_M * V_Mᴴ) :
    A.submatrix id Fin.succ = U_M * Λ_M * (V_M.submatrix Fin.succ id)ᴴ ∧
      A.submatrix id Fin.castSucc = U_M * Λ_M * (V_M.submatrix Fin.castSucc id)ᴴ := by
  constructor
  · ext r k
    simp only [hA, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · ext r k
    simp only [hA, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Vandermonde factorization `P_{1,0} = Z₁ * A_u * Z₂` of the augmented prediction matrix for a
pure `M`-pole exponential sum `g(t) = ∑ m, a m * z m ^ t` whenever `L + 1 ≤ N_L`. -/
theorem augmentedPencilMatrix_eq_mul {M L N_L : ℕ} (hLN : L + 1 ≤ N_L)
    (a z : Fin M → ℂ) (g : Fin N_L → ℂ)
    (hg : ∀ t : Fin N_L, g t = ∑ m : Fin M, a m * z m ^ t.1) :
    augmentedPencilMatrix L N_L g =
      mpLeftVandermonde M (N_L - L) z * mpAmpDiag M a * mpRightVandermonde M (L + 1) z := by
  ext r c
  have hlt : r.1 + (L - c.1) < N_L := by omega
  rw [augmentedPencilMatrix_apply, dite_eq_left hlt, hg, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mpAmpDiag_def, Matrix.mul_diagonal, mpLeftVandermonde_apply, mpRightVandermonde_apply,
    Nat.add_sub_cancel, pow_add]
  ring

/-- Rank bound `(augmentedPencilMatrix L N_L g).rank ≤ M` for any pure `M`-pole exponential sum
whenever `L + 1 ≤ N_L`. -/
theorem rank_augmentedPencilMatrix_le {M L N_L : ℕ} (hLN : L + 1 ≤ N_L)
    (a z : Fin M → ℂ) (g : Fin N_L → ℂ)
    (hg : ∀ t : Fin N_L, g t = ∑ m : Fin M, a m * z m ^ t.1) :
    (augmentedPencilMatrix L N_L g).rank ≤ M := by
  rw [augmentedPencilMatrix_eq_mul hLN a z g hg]
  calc (mpLeftVandermonde M (N_L - L) z * mpAmpDiag M a * mpRightVandermonde M (L + 1) z).rank
      ≤ (mpLeftVandermonde M (N_L - L) z * mpAmpDiag M a).rank :=
        Matrix.rank_mul_le_left _ _
    _ ≤ (mpAmpDiag M a).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin M) := (mpAmpDiag M a).rank_le_card_width
    _ = M := Fintype.card_fin M

/-- On a noiseless `M`-pole exponential sum with `L + 1 ≤ N_L`, the rank-`M` truncated SVD
`Matrix.truncatedSVD` of `augmentedPencilMatrix L N_L g` reproduces `augmentedPencilMatrix L N_L g`
exactly. -/
theorem truncatedSVD_augmentedPencilMatrix_eq_self {M L N_L : ℕ} (hLN : L + 1 ≤ N_L)
    (a z : Fin M → ℂ) (g : Fin N_L → ℂ)
    (hg : ∀ t : Fin N_L, g t = ∑ m : Fin M, a m * z m ^ t.1) :
    (augmentedPencilMatrix L N_L g).truncatedSVD M = augmentedPencilMatrix L N_L g := by
  let A := augmentedPencilMatrix L N_L g
  have hrank : A.rank ≤ M := rank_augmentedPencilMatrix_le hLN a z g hg
  open scoped Matrix.Norms.Frobenius in
  have hzero : A - A.truncatedSVD M = 0 := by
    have hsq_le : ‖A - A.truncatedSVD M‖ ^ 2 ≤ 0 := by
      rw [Matrix.frobenius_norm_sub_truncatedSVD_sq A M]
      have hle :=
        Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A (B := A) hrank
      simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        using hle
    have hsq0 : ‖A - A.truncatedSVD M‖ ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  exact (sub_eq_zero.mp hzero).symm

/-- End-to-end truncated-SVD Matrix Pencil pole recovery: for a noiseless `M`-pole exponential sum
with `M ≤ L`, `L ≤ N_L - M`, `L + 1 ≤ N_L`, pairwise distinct poles `z`, and nonzero amplitudes `a`,
the submatrices `P₀M` and `P₁M` of `A_M := (augmentedPencilMatrix L N_L g).truncatedSVD M` coincide
with `P₀` and `P₁`, every pole `z m` is an eigenvalue of `P₀M† P₁M`, and every nonzero eigenvalue
(and every eigenvalue when `L = M`) equals some pole `z m`. -/
theorem eq560_truncatedSVD_pole_recovery {M L N_L : ℕ} {a z : Fin M → ℂ} {g : Fin N_L → ℂ}
    (hML : M ≤ L) (hLN_sub : L ≤ N_L - M) (hLN_succ : L + 1 ≤ N_L)
    (hz : Function.Injective z) (ha : ∀ m, a m ≠ 0)
    (hg : ∀ t : Fin N_L, g t = ∑ m : Fin M, a m * z m ^ t.1) :
    let A_M := (augmentedPencilMatrix L N_L g).truncatedSVD M
    let P₀M := A_M.submatrix id Fin.succ
    let P₁M := A_M.submatrix id Fin.castSucc
    P₀M = mpMatrixP0 L N_L g ∧
      P₁M = mpMatrixP1 L N_L g ∧
      (∀ m : Fin M, ∃ v : Fin L → ℂ, v ≠ 0 ∧ (P₀M.pinv * P₁M) *ᵥ v = z m • v) ∧
      (∀ {lam : ℂ} {v : Fin L → ℂ},
        v ≠ 0 → lam ≠ 0 → (P₀M.pinv * P₁M) *ᵥ v = lam • v → ∃ m : Fin M, lam = z m) ∧
      (L = M → ∀ {lam : ℂ} {v : Fin L → ℂ},
        v ≠ 0 → (P₀M.pinv * P₁M) *ᵥ v = lam • v → ∃ m : Fin M, lam = z m) := by
  intro A_M P₀M P₁M
  have hAM : A_M = augmentedPencilMatrix L N_L g :=
    truncatedSVD_augmentedPencilMatrix_eq_self hLN_succ a z g hg
  have hP0 : P₀M = mpMatrixP0 L N_L g := by
    dsimp only [P₀M]
    rw [hAM, augmentedPencilMatrix_submatrix_succ]
  have hP1 : P₁M = mpMatrixP1 L N_L g := by
    dsimp only [P₁M]
    rw [hAM, augmentedPencilMatrix_submatrix_castSucc]
  refine ⟨hP0, hP1, fun m ↦ ?_, fun hv hlam heig ↦ ?_, fun hLM {lam v} hv heig ↦ ?_⟩
  · rw [hP0, hP1]
    exact ⟨_, lemma1_pole_is_eigenvalue hML hLN_sub hz ha hg m⟩
  · rw [hP0, hP1] at heig
    exact lemma1_nonzero_eigenvalue_eq_pole hML hLN_sub hz ha hg hv hlam heig
  · rw [hP0, hP1] at heig
    exact lemma1_square_eigenvalue_eq_pole hLM hLN_sub hz ha hg hv heig

end Papers.arxiv_2202_05564
