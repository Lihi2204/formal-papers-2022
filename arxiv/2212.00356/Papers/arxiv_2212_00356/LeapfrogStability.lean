module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, Rune Mittet,
   "Controlled-source electromagnetic modelling using high order finite-difference time-domain
   method on a nonuniform grid", arXiv:2212.00356, https://arxiv.org/abs/2212.00356, DOI:
   https://doi.org/10.1190/geo2022-0134.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Leap-Frog Amplification Matrix and Quadratic Stability Criterion (`arXiv:2212.00356`)

Formalizes the source-free leap-frog finite-difference time-domain (FDTD) update step, its
block amplification matrix, direct eigenpair elimination without normality or diagonalizability
assumptions, the characteristic quadratic equation satisfied by every amplification eigenvalue
with a nonzero magnetic eigenmode, and the sharp unit-circle stability criterion `0 ≤ α ≤ 4`.

## Main declarations

* `Papers.arxiv_2212_00356.fdtdLeapfrogStep`: One source-free leap-frog FDTD update step.
* `Papers.arxiv_2212_00356.fdtdAmplificationMatrix`: Block amplification matrix for the
  leap-frog update.
* `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_mulVec_elim`: Exact identification of the
  block amplification matrix action with `fdtdLeapfrogStep`.
* `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_eigen_components`: Coupled eigenvector
  equations for the block amplification matrix.
* `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_eigen_elim`: Elimination of the electric field
  component in the eigenvalue problem.
* `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_eigen_quadratic`: Characteristic quadratic
  equation satisfied by every amplification eigenvalue with a nonzero magnetic eigenmode.
* `Papers.arxiv_2212_00356.fdtdQuadraticRootPos`,
  `Papers.arxiv_2212_00356.fdtdQuadraticRootNeg`,
  `Papers.arxiv_2212_00356.fdtdQuadratic_all_roots_norm_le_one_iff`: explicit complex roots and
  sharp characterization `0 ≤ α ≤ 4` for all roots of `z ^ 2 - (2 - α) * z + 1 = 0` to lie on
  or inside the unit circle.

## Source correspondence

Formalizes Section 2.2 (*Stability condition*), equations (15)–(19) of `HFD_CSEM_NUgrid.tex`
(`arXiv:2212.00356`, lines 579–646).

## Formalization Notes

* In Section 2.2 (`arXiv:2212.00356`, line 622), the first block component of the eigenvalue
  equation writes an extra factor `\mu^{-1}` in
  `\Delta t \epsilon^{-1} \mu^{-1} \nabla \times V_H = V_E (\Lambda - I)`; the top row of the
  block amplification matrix (lines 593, 609) has `\Delta t \epsilon^{-1} \nabla \times`, which
  directly yields the subsequent elimination equation (line 628) without `\mu^{-1}`.
* In Section 2.2 (lines 603–605), the amplification matrix is assumed unitarily/orthogonally
  diagonalizable, whereas the eigenvalue elimination holds directly for any eigenpair without
  assuming normality or diagonalizability. See `Papers/arxiv_2212_00356/ErrataCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2212_00356

open Matrix
open scoped BigOperators

section LeapfrogStep

variable {n : Type*} [Fintype n]

/-- One source-free leap-frog FDTD update step advancing electric field `E` and magnetic field `H`
over time step `dt` with permittivity `ε`, permeability `μ`, and discrete forward/backward curl
matrices `C_fwd`, `C_bwd`. -/
noncomputable def fdtdLeapfrogStep (dt ε μ : ℝ) (C_fwd C_bwd : Matrix n n ℂ) (E H : n → ℂ) :
    (n → ℂ) × (n → ℂ) :=
  let E' := E + ((dt / ε : ℝ) : ℂ) • (C_bwd *ᵥ H)
  (E', H - ((dt / μ : ℝ) : ℂ) • (C_fwd *ᵥ E'))

theorem fdtdLeapfrogStep_def (dt ε μ : ℝ) (C_fwd C_bwd : Matrix n n ℂ) (E H : n → ℂ) :
    fdtdLeapfrogStep dt ε μ C_fwd C_bwd E H =
      (E + ((dt / ε : ℝ) : ℂ) • (C_bwd *ᵥ H),
        H - ((dt / μ : ℝ) : ℂ) • (C_fwd *ᵥ (E + ((dt / ε : ℝ) : ℂ) • (C_bwd *ᵥ H)))) :=
  rfl

@[simp, grind =]
theorem fdtdLeapfrogStep_fst (dt ε μ : ℝ) (C_fwd C_bwd : Matrix n n ℂ) (E H : n → ℂ) :
    (fdtdLeapfrogStep dt ε μ C_fwd C_bwd E H).1 = E + ((dt / ε : ℝ) : ℂ) • (C_bwd *ᵥ H) :=
  rfl

@[simp, grind =]
theorem fdtdLeapfrogStep_snd (dt ε μ : ℝ) (C_fwd C_bwd : Matrix n n ℂ) (E H : n → ℂ) :
    (fdtdLeapfrogStep dt ε μ C_fwd C_bwd E H).2 =
      H - ((dt / μ : ℝ) : ℂ) • (C_fwd *ᵥ (E + ((dt / ε : ℝ) : ℂ) • (C_bwd *ᵥ H))) :=
  rfl

end LeapfrogStep

section AmplificationMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Block amplification matrix for the source-free leap-frog FDTD update with time step `dt`,
permittivity `ε`, permeability `μ`, and discrete curl matrices `C_fwd`, `C_bwd`. -/
noncomputable def fdtdAmplificationMatrix (dt ε μ : ℝ) (C_fwd C_bwd : Matrix n n ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks 1 (((dt / ε : ℝ) : ℂ) • C_bwd) (-((dt / μ : ℝ) : ℂ) • C_fwd)
    (1 - ((dt ^ 2 / (ε * μ) : ℝ) : ℂ) • (C_fwd * C_bwd))

theorem fdtdAmplificationMatrix_def (dt ε μ : ℝ) (C_fwd C_bwd : Matrix n n ℂ) :
    fdtdAmplificationMatrix dt ε μ C_fwd C_bwd =
      Matrix.fromBlocks 1 (((dt / ε : ℝ) : ℂ) • C_bwd) (-((dt / μ : ℝ) : ℂ) • C_fwd)
        (1 - ((dt ^ 2 / (ε * μ) : ℝ) : ℂ) • (C_fwd * C_bwd)) :=
  rfl

@[simp, grind =]
theorem fdtdAmplificationMatrix_toBlocks₁₁ (dt ε μ : ℝ) (C_fwd C_bwd : Matrix n n ℂ) :
    (fdtdAmplificationMatrix dt ε μ C_fwd C_bwd).toBlocks₁₁ = 1 :=
  rfl

@[simp, grind =]
theorem fdtdAmplificationMatrix_toBlocks₁₂ (dt ε μ : ℝ) (C_fwd C_bwd : Matrix n n ℂ) :
    (fdtdAmplificationMatrix dt ε μ C_fwd C_bwd).toBlocks₁₂ =
      ((dt / ε : ℝ) : ℂ) • C_bwd :=
  rfl

@[simp, grind =]
theorem fdtdAmplificationMatrix_toBlocks₂₁ (dt ε μ : ℝ) (C_fwd C_bwd : Matrix n n ℂ) :
    (fdtdAmplificationMatrix dt ε μ C_fwd C_bwd).toBlocks₂₁ =
      -((dt / μ : ℝ) : ℂ) • C_fwd :=
  rfl

@[simp, grind =]
theorem fdtdAmplificationMatrix_toBlocks₂₂ (dt ε μ : ℝ) (C_fwd C_bwd : Matrix n n ℂ) :
    (fdtdAmplificationMatrix dt ε μ C_fwd C_bwd).toBlocks₂₂ =
      1 - ((dt ^ 2 / (ε * μ) : ℝ) : ℂ) • (C_fwd * C_bwd) :=
  rfl

/-- Applying the block amplification matrix to `Sum.elim E H` reproduces the source-free leap-frog
FDTD update step `(E', H')`. -/
theorem fdtdAmplificationMatrix_mulVec_elim (dt ε μ : ℝ) (C_fwd C_bwd : Matrix n n ℂ)
    (E H : n → ℂ) :
    fdtdAmplificationMatrix dt ε μ C_fwd C_bwd *ᵥ Sum.elim E H =
      Sum.elim (fdtdLeapfrogStep dt ε μ C_fwd C_bwd E H).1
        (fdtdLeapfrogStep dt ε μ C_fwd C_bwd E H).2 := by
  rw [fdtdAmplificationMatrix_def, fromBlocks_mulVec]
  congr 1
  · simp [fdtdLeapfrogStep_fst, smul_mulVec]
  · have hscale :
        ((dt / μ : ℝ) : ℂ) * ((dt / ε : ℝ) : ℂ) = ((dt ^ 2 / (ε * μ) : ℝ) : ℂ) := by
      exact_mod_cast (by ring : (dt / μ) * (dt / ε) = dt ^ 2 / (ε * μ))
    simp only [fdtdLeapfrogStep_snd, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_smul, neg_mulVec,
      smul_mulVec, sub_mulVec, one_mulVec, mulVec_add, mulVec_smul, smul_add, smul_smul, hscale,
      mulVec_mulVec]
    abel

/-- Block component equations of an eigenpair `(lam, Sum.elim vE vH)` of the leap-frog
amplification matrix. -/
theorem fdtdAmplificationMatrix_eigen_components {dt ε μ : ℝ} {C_fwd C_bwd : Matrix n n ℂ}
    {vE vH : n → ℂ} {lam : ℂ}
    (h : fdtdAmplificationMatrix dt ε μ C_fwd C_bwd *ᵥ Sum.elim vE vH = lam • Sum.elim vE vH) :
    ((dt / ε : ℝ) : ℂ) • (C_bwd *ᵥ vH) = (lam - 1) • vE ∧
      -((dt / μ : ℝ) : ℂ) • (C_fwd *ᵥ vE) -
        ((dt ^ 2 / (ε * μ) : ℝ) : ℂ) • ((C_fwd * C_bwd) *ᵥ vH) = (lam - 1) • vH := by
  rw [fdtdAmplificationMatrix_def, fromBlocks_mulVec] at h
  have h1 : (1 : Matrix n n ℂ) *ᵥ vE + (((dt / ε : ℝ) : ℂ) • C_bwd) *ᵥ vH = lam • vE := by
    funext i
    simpa only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.smul_apply] using
      congr_fun h (Sum.inl i)
  have h2 : (-((dt / μ : ℝ) : ℂ) • C_fwd) *ᵥ vE +
      (1 - ((dt ^ 2 / (ε * μ) : ℝ) : ℂ) • (C_fwd * C_bwd)) *ᵥ vH = lam • vH := by
    funext i
    simpa only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.smul_apply] using
      congr_fun h (Sum.inr i)
  simp only [one_mulVec, smul_mulVec, neg_smul, neg_mulVec, sub_mulVec] at h1 h2
  constructor
  · rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq' h1
  · rw [sub_smul, one_smul]
    funext i
    have hi := congr_fun h2 i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi

/-- Eliminating `vE` from the block eigenvalue system yields the second-order eigenvalue relation
`((lam - 1) ^ 2) • vH = -((dt ^ 2 / (ε * μ)) * lam) • ((C_fwd * C_bwd) *ᵥ vH)` without requiring
diagonalizability or unitarity of eigenvectors. -/
theorem fdtdAmplificationMatrix_eigen_elim {dt ε μ : ℝ} {C_fwd C_bwd : Matrix n n ℂ}
    {vE vH : n → ℂ} {lam : ℂ}
    (h : fdtdAmplificationMatrix dt ε μ C_fwd C_bwd *ᵥ Sum.elim vE vH = lam • Sum.elim vE vH) :
    ((lam - 1) ^ 2) • vH =
      -(((dt ^ 2 / (ε * μ) : ℝ) : ℂ) * lam) • ((C_fwd * C_bwd) *ᵥ vH) := by
  obtain ⟨h1, h2⟩ := fdtdAmplificationMatrix_eigen_components h
  have hscale :
      ((dt / μ : ℝ) : ℂ) * ((dt / ε : ℝ) : ℂ) = ((dt ^ 2 / (ε * μ) : ℝ) : ℂ) := by
    exact_mod_cast (by ring : (dt / μ) * (dt / ε) = dt ^ 2 / (ε * μ))
  have h1' : ((dt ^ 2 / (ε * μ) : ℝ) : ℂ) • ((C_fwd * C_bwd) *ᵥ vH) =
      (lam - 1) • (((dt / μ : ℝ) : ℂ) • (C_fwd *ᵥ vE)) := by
    have hmul := congr_arg (fun w ↦ ((dt / μ : ℝ) : ℂ) • (C_fwd *ᵥ w)) h1
    simpa only [mulVec_smul, smul_smul, hscale, mulVec_mulVec, mul_comm (lam - 1)] using hmul
  have h2' := congr_arg (fun w ↦ (lam - 1) • w) h2
  funext i
  have hi1 := congr_fun h1' i
  have hi2 := congr_fun h2' i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
  linear_combination -hi2 + hi1

/-- If `(lam, (vE, vH))` is an eigenpair of the amplification matrix with `vH ≠ 0` and
`(C_fwd * C_bwd) *ᵥ vH = κ • vH`, then `lam` satisfies the characteristic quadratic
`lam ^ 2 - (2 - (dt ^ 2 / (ε * μ)) * κ) * lam + 1 = 0`. -/
theorem fdtdAmplificationMatrix_eigen_quadratic {dt ε μ : ℝ} {C_fwd C_bwd : Matrix n n ℂ}
    {vE vH : n → ℂ} {lam κ : ℂ}
    (h : fdtdAmplificationMatrix dt ε μ C_fwd C_bwd *ᵥ Sum.elim vE vH = lam • Sum.elim vE vH)
    (hκ : (C_fwd * C_bwd) *ᵥ vH = κ • vH) (hvH : vH ≠ 0) :
    lam ^ 2 - (2 - ((dt ^ 2 / (ε * μ) : ℝ) : ℂ) * κ) * lam + 1 = 0 := by
  have helim := fdtdAmplificationMatrix_eigen_elim h
  rw [hκ, smul_smul] at helim
  have hcoeff :
      (lam ^ 2 - (2 - ((dt ^ 2 / (ε * μ) : ℝ) : ℂ) * κ) * lam + 1) • vH = 0 := by
    funext i
    have hi := congr_fun helim i
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have ⟨i, hi⟩ : ∃ i, vH i ≠ 0 := Function.ne_iff.mp hvH
  have hzero := congr_fun hcoeff i
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at hzero
  exact hzero.resolve_right hi

end AmplificationMatrix

section QuadraticCriterion

/-- Explicit positive-branch root `1 - α / 2 + (I / 2) * √(α (4 - α))` of the FDTD stability
quadratic `z ^ 2 - (2 - α) * z + 1 = 0`. -/
noncomputable def fdtdQuadraticRootPos (α : ℝ) : ℂ :=
  (1 - α / 2 : ℝ) + (Complex.I / 2) * (Real.sqrt (α * (4 - α)) : ℝ)

theorem fdtdQuadraticRootPos_def (α : ℝ) :
    fdtdQuadraticRootPos α =
      (1 - α / 2 : ℝ) + (Complex.I / 2) * (Real.sqrt (α * (4 - α)) : ℝ) :=
  rfl

/-- Explicit negative-branch root `1 - α / 2 - (I / 2) * √(α (4 - α))` of the FDTD stability
quadratic `z ^ 2 - (2 - α) * z + 1 = 0`. -/
noncomputable def fdtdQuadraticRootNeg (α : ℝ) : ℂ :=
  (1 - α / 2 : ℝ) - (Complex.I / 2) * (Real.sqrt (α * (4 - α)) : ℝ)

theorem fdtdQuadraticRootNeg_def (α : ℝ) :
    fdtdQuadraticRootNeg α =
      (1 - α / 2 : ℝ) - (Complex.I / 2) * (Real.sqrt (α * (4 - α)) : ℝ) :=
  rfl

/-- The positive-branch explicit root satisfies the FDTD stability quadratic when `0 ≤ α ≤ 4`. -/
theorem fdtdQuadraticRootPos_isRoot {α : ℝ} (h0 : 0 ≤ α) (h4 : α ≤ 4) :
    fdtdQuadraticRootPos α ^ 2 - (2 - (α : ℂ)) * fdtdQuadraticRootPos α + 1 = 0 := by
  have hdisc : 0 ≤ α * (4 - α) := by nlinarith
  have hsq : ((Real.sqrt (α * (4 - α)) : ℝ) : ℂ) ^ 2 = ((α * (4 - α) : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hdisc
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [fdtdQuadraticRootPos_def]
  push_cast at hsq ⊢
  linear_combination (1 / 4 : ℂ) * ((Real.sqrt (α * (4 - α)) : ℝ) : ℂ) ^ 2 * hI -
    (1 / 4 : ℂ) * hsq

/-- The negative-branch explicit root satisfies the FDTD stability quadratic when `0 ≤ α ≤ 4`. -/
theorem fdtdQuadraticRootNeg_isRoot {α : ℝ} (h0 : 0 ≤ α) (h4 : α ≤ 4) :
    fdtdQuadraticRootNeg α ^ 2 - (2 - (α : ℂ)) * fdtdQuadraticRootNeg α + 1 = 0 := by
  have hdisc : 0 ≤ α * (4 - α) := by nlinarith
  have hsq : ((Real.sqrt (α * (4 - α)) : ℝ) : ℂ) ^ 2 = ((α * (4 - α) : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hdisc
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [fdtdQuadraticRootNeg_def]
  push_cast at hsq ⊢
  linear_combination (1 / 4 : ℂ) * ((Real.sqrt (α * (4 - α)) : ℝ) : ℂ) ^ 2 * hI -
    (1 / 4 : ℂ) * hsq

/-- When `0 ≤ α ≤ 4`, every complex root of `z ^ 2 - (2 - α) * z + 1 = 0` has unit modulus. -/
theorem fdtdQuadratic_roots_norm_eq_one {α : ℝ} (h0 : 0 ≤ α) (h4 : α ≤ 4) {lam : ℂ}
    (hroot : lam ^ 2 - (2 - (α : ℂ)) * lam + 1 = 0) : ‖lam‖ = 1 := by
  have hdisc : 0 ≤ α * (4 - α) := by nlinarith
  have hsq : ((Real.sqrt (α * (4 - α)) : ℝ) : ℂ) ^ 2 = ((α * (4 - α) : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hdisc
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hfac :
      (lam - fdtdQuadraticRootPos α) * (lam - fdtdQuadraticRootNeg α) = 0 := by
    rw [fdtdQuadraticRootPos_def, fdtdQuadraticRootNeg_def]
    push_cast at hsq ⊢
    linear_combination hroot -
      (1 / 4 : ℂ) * ((Real.sqrt (α * (4 - α)) : ℝ) : ℂ) ^ 2 * hI + (1 / 4 : ℂ) * hsq
  have hcases : lam = fdtdQuadraticRootPos α ∨ lam = fdtdQuadraticRootNeg α := by
    rcases mul_eq_zero.mp hfac with hL | hR
    · exact Or.inl (sub_eq_zero.mp hL)
    · exact Or.inr (sub_eq_zero.mp hR)
  have hnormSq : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖((1 - α / 2 : ℝ) : ℂ) + s * ((Complex.I / 2) * (Real.sqrt (α * (4 - α)) : ℝ))‖ = 1 := by
    intro s hs
    have hre :
        (((1 - α / 2 : ℝ) : ℂ) +
          s * ((Complex.I / 2) * (Real.sqrt (α * (4 - α)) : ℝ))).re = 1 - α / 2 := by
      simp
    have him :
        (((1 - α / 2 : ℝ) : ℂ) +
          s * ((Complex.I / 2) * (Real.sqrt (α * (4 - α)) : ℝ))).im =
          s * (Real.sqrt (α * (4 - α)) / 2) := by
      simp [div_eq_inv_mul]
    have hnorm_sq :
        ‖((1 - α / 2 : ℝ) : ℂ) +
          s * ((Complex.I / 2) * (Real.sqrt (α * (4 - α)) : ℝ))‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hr2 : Real.sqrt (α * (4 - α)) ^ 2 = α * (4 - α) := Real.sq_sqrt hdisc
      nlinarith
    nlinarith [norm_nonneg
      (((1 - α / 2 : ℝ) : ℂ) + s * ((Complex.I / 2) * (Real.sqrt (α * (4 - α)) : ℝ)))]
  rcases hcases with rfl | rfl
  · simpa [fdtdQuadraticRootPos_def] using hnormSq 1 (Or.inl rfl)
  · simpa [fdtdQuadraticRootNeg_def, sub_eq_add_neg] using hnormSq (-1) (Or.inr rfl)

/-- When `α < 0` or `4 < α`, the FDTD stability quadratic admits a complex root with modulus
strictly greater than `1`. -/
theorem fdtdQuadratic_exists_norm_gt_one {α : ℝ} (h : α < 0 ∨ 4 < α) :
    ∃ lam : ℂ, lam ^ 2 - (2 - (α : ℂ)) * lam + 1 = 0 ∧ 1 < ‖lam‖ := by
  have hdisc_pos : 0 < α * (α - 4) := by
    rcases h with hlt | hgt <;> nlinarith
  have hsqrt_pos : 0 < Real.sqrt (α * (α - 4)) := Real.sqrt_pos.mpr hdisc_pos
  have hsq : Real.sqrt (α * (α - 4)) ^ 2 = α * (α - 4) := Real.sq_sqrt hdisc_pos.le
  rcases h with hlt | hgt
  · refine ⟨(((1 - α / 2) + Real.sqrt (α * (α - 4)) / 2 : ℝ) : ℂ), ?_, ?_⟩
    · have hreal :
          ((1 - α / 2) + Real.sqrt (α * (α - 4)) / 2) ^ 2 -
            (2 - α) * ((1 - α / 2) + Real.sqrt (α * (α - 4)) / 2) + 1 = 0 := by
        nlinarith
      exact_mod_cast hreal
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  · refine ⟨(((1 - α / 2) - Real.sqrt (α * (α - 4)) / 2 : ℝ) : ℂ), ?_, ?_⟩
    · have hreal :
          ((1 - α / 2) - Real.sqrt (α * (α - 4)) / 2) ^ 2 -
            (2 - α) * ((1 - α / 2) - Real.sqrt (α * (α - 4)) / 2) + 1 = 0 := by
        nlinarith
      exact_mod_cast hreal
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith

/-- All complex roots of `z ^ 2 - (2 - α) * z + 1 = 0` satisfy `‖z‖ ≤ 1` if and only if
`0 ≤ α ≤ 4`. -/
theorem fdtdQuadratic_all_roots_norm_le_one_iff (α : ℝ) :
    (∀ lam : ℂ, lam ^ 2 - (2 - (α : ℂ)) * lam + 1 = 0 → ‖lam‖ ≤ 1) ↔ 0 ≤ α ∧ α ≤ 4 := by
  constructor
  · intro h
    by_contra hnot
    have hout : α < 0 ∨ 4 < α := by
      by_cases h0 : 0 ≤ α
      · right
        by_contra hle
        exact hnot ⟨h0, not_lt.mp hle⟩
      · exact Or.inl (lt_of_not_ge h0)
    obtain ⟨lam, hroot, hgt⟩ := fdtdQuadratic_exists_norm_gt_one hout
    exact not_lt_of_ge (h lam hroot) hgt
  · rintro ⟨h0, h4⟩ lam hroot
    exact (fdtdQuadratic_roots_norm_eq_one h0 h4 hroot).le

end QuadraticCriterion

end Papers.arxiv_2212_00356
