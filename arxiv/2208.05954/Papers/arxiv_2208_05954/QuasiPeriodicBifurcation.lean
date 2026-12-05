module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Wilkening, Xinyu Zhao, "Spatially
   quasi-periodic bifurcations from periodic traveling water waves and a method for detecting
   bifurcations using signed singular values", arXiv:2208.05954 (v2),
   https://arxiv.org/abs/2208.05954v2, DOI: https://doi.org/10.1016/j.jcp.2023.111954. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2208_05954.DiscreteFourierAndModes
public import Papers.arxiv_2208_05954.SignedSvdMethod
public import Papers.arxiv_2208_05954.TrigonometricSubspaces

import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Quasi-Periodic Bifurcation Detection, Null-Vector Reconstruction, and Cutoff Stabilization

This module formalizes the finite-dimensional Galerkin truncation `\mathcal{J}^{\mathrm{qua}}` of
the quasi-periodic linearized water-wave operator on `\mathcal{X}_\sigma^{(1)}`, the signed
smallest singular value bifurcation test function `\chi`, null-vector reconstruction and initial
branch-continuation Fourier mode tables, the optimal `L^2(\mathbb{T}^2)` direction-scaling
projection, and the zero-amplitude diagonalization, cutoff sign stabilization, and critical
surface-tension characterization from Sections 3.2 and 4 of Wilkening and Zhao
(`arXiv:2208.05954v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.zigzagMode`, `zigzagModeEquiv`: bijection `(0, 1, -1, 2, -2, ...)`
  from `Fin (2 * N + 1)` onto `{j : ℤ // |j| ≤ N}` ordering the cosine basis `\varphi_{l_1, 1}`.
* `Papers.arxiv_2208_05954.quasiBifMatrix`, `quasiChi`,
  `trigCosCoeff_linResidualCLM_reconstructQuasiEta`, `exists_nullVector_of_quasiChi_eq_zero`:
  the `(2N + 1) × (2N + 1)` real Galerkin Jacobian matrix `\mathcal{J}^{\mathrm{qua}}`, its exact
  cosine-mode operator-matrix identity on `\mathcal{X}_{\sigma_1}^{(1)}`, the signed singular value
  test function `\chi`, and unit null-vector extraction at `\chi = 0`.
* `Papers.arxiv_2208_05954.reconstructQuasiCoeffs`, `reconstructQuasiEta`,
  `coeff_reconstructQuasiGuess`, `norm_sq_real_smul_sub_eq`: null-vector Fourier reconstruction,
  real/even and `\alpha_2 + \pi` shift symmetries, 2D Fourier mode table of the continuation
  initial guess, Euclidean-to-`L^2` norm normalization, and unique optimal `L^2` scaling scalar.
* `Papers.arxiv_2208_05954.zeroPeriodicCoeffStrip`, `blochModeUCoeff_zero_amp`,
  `quasiBifMatrix_zero_amp_eq_diagonal`, `sign_det_quasiBifMatrix_zero_amp_succ`,
  `signedMinSingularValue_fromBlocks_eq`, `quasiChi_zero_amp_succ_eq`,
  `quasiChi_zero_amp_eq_zero_iff_criticalSurfaceTension`: zero-amplitude diagonalization, factored
  dispersion entries, determinant-sign and `\chi` cutoff stabilization as `N \mapsto N + 1`, and
  exact characterization of the four critical surface tensions `\tau > 1 / 2` at `k = 1 / \sqrt{2}`.

## Source correspondence

* `bifurcation.tex` lines 1767–1797, `eq:J:qua`: `zigzagMode`, `zigzagMode_injective`,
  `abs_zigzagMode_le`, `zigzagModeEquiv`, `quasiBifMatrix`, `coe_quasiBifMatrix_apply`,
  `trigCosCoeff_linResidualCLM_reconstructQuasiEta`.
* `bifurcation.tex` `eq:J:svd`, `eq:sigma:ord`, `eq:chi`, `eq:q:qua:from:v` (lines 1803–1927):
  `quasiChi`, `quasiChi_eq_zero_iff_det_eq_zero`, `quasiChi_eq_sign_det_mul_of_isFullSVD`,
  `reconstructQuasiCoeffs`, `reconstructQuasiEta`, `reconstructQuasiEta_eq_zero_add_sum_Icc`,
  `reconstructQuasiEta_eq_sum_Icc_int`, `norm_sq_reconstructQuasiEta_zero`,
  `nullVector_of_isFullSVD_of_quasiChi_eq_zero`, `exists_nullVector_of_quasiChi_eq_zero`.
* `bifurcation.tex` `eq:q:guess`, `eq:eta:hat:guess` (lines 2577–2607) and `eq:C:dir`
  (lines 2818–2838): `coeff_reconstructQuasiEta_one`, `coeff_reconstructQuasiEta_neg_one`,
  `coeff_reconstructQuasiEta_of_ne`, `coeff_reconstructQuasiGuess`,
  `evalR_reconstructQuasiEta_add_pi_snd`, `norm_sq_real_smul_sub_eq`.
* `bifurcation.tex` `rmk:chi`, `eq:uhat:zro:amp` (lines 1934–1986) and `eq:tau:crit`
  (lines 3372–3392): `zeroPeriodicCoeffStrip`, `blochModeUCoeff_zero_amp`,
  `quasiBifMatrix_zero_amp_eq_diagonal`, `zero_amp_dispersion_factor`,
  `quasiBifMatrix_zero_amp_last_two`, `sign_det_quasiBifMatrix_zero_amp_succ`,
  `signedMinSingularValue_fromBlocks_eq`, `quasiChi_zero_amp_succ_eq`,
  `quasiChi_zero_amp_eq_zero_iff_criticalSurfaceTension`.

## Formalization Notes

None.
-/

public section

open Complex Matrix MeasureTheory
open scoped ComplexInnerProductSpace InnerProductSpace Real

namespace Papers.arxiv_2208_05954

/-! ### Section 1: Zigzag Mode Ordering `(0, 1, -1, 2, -2, ..., N, -N)` -/

/-- Zigzag integer mode enumeration `(0, 1, -1, 2, -2, ...)` mapping `0 ↦ 0`,
`2 * m + 1 ↦ m + 1`, and `2 * m + 2 ↦ -(m + 1)`. -/
def zigzagMode (r : ℕ) : ℤ :=
  if r % 2 = 1 then (((r + 1) / 2 : ℕ) : ℤ) else -(((r / 2 : ℕ) : ℤ))

/-- Definitional expansion of `zigzagMode`. -/
theorem zigzagMode_def (r : ℕ) :
    zigzagMode r = if r % 2 = 1 then (((r + 1) / 2 : ℕ) : ℤ) else -(((r / 2 : ℕ) : ℤ)) := by
  rw [zigzagMode]

/-- `zigzagMode` maps index `0` to mode `0`. -/
@[simp] theorem zigzagMode_zero : zigzagMode 0 = 0 := by decide

/-- `zigzagMode` maps odd index `2 * m + 1` to positive mode `m + 1`. -/
@[simp] theorem zigzagMode_two_mul_add_one (m : ℕ) :
    zigzagMode (2 * m + 1) = (m : ℤ) + 1 := by
  rw [zigzagMode_def]; omega

/-- `zigzagMode` maps positive even index `2 * m + 2` to negative mode `-(m + 1)`. -/
@[simp] theorem zigzagMode_two_mul_add_two (m : ℕ) :
    zigzagMode (2 * m + 2) = -((m : ℤ) + 1) := by
  rw [zigzagMode_def]; omega

/-- For `1 ≤ j`, `zigzagMode (2 * j - 1) = j`. -/
theorem zigzagMode_two_mul_sub_one {j : ℕ} (hj : 1 ≤ j) :
    zigzagMode (2 * j - 1) = (j : ℤ) := by
  rw [zigzagMode_def]; omega

/-- For any `j : ℕ`, `zigzagMode (2 * j) = -j`. -/
theorem zigzagMode_two_mul (j : ℕ) : zigzagMode (2 * j) = -(j : ℤ) := by
  rw [zigzagMode_def]; omega

private def zigzagIndex (j : ℤ) : ℕ :=
  if 0 < j then 2 * j.natAbs - 1 else 2 * j.natAbs

private theorem zigzagIndex_zigzagMode (r : ℕ) : zigzagIndex (zigzagMode r) = r := by
  rw [zigzagIndex, zigzagMode_def]; split_ifs <;> omega

private theorem zigzagMode_zigzagIndex (j : ℤ) : zigzagMode (zigzagIndex j) = j := by
  rw [zigzagMode_def, zigzagIndex]; split_ifs <;> omega

/-- `zigzagMode : ℕ → ℤ` is injective. -/
theorem zigzagMode_injective : Function.Injective zigzagMode :=
  Function.LeftInverse.injective zigzagIndex_zigzagMode

/-- Cutoff characterization: `r < 2 * N + 1` if and only if `|zigzagMode r| ≤ N`. -/
theorem abs_zigzagMode_le {r N : ℕ} :
    r < 2 * N + 1 ↔ |zigzagMode r| ≤ (N : ℤ) := by
  rw [zigzagMode_def, abs_le]; split_ifs <;> omega

private theorem zigzagIndex_lt {j : ℤ} {N : ℕ} (hj : |j| ≤ (N : ℤ)) :
    zigzagIndex j < 2 * N + 1 := by
  rw [abs_le] at hj
  rw [zigzagIndex]; split_ifs <;> omega

/-- Bijection between `Fin (2 * N + 1)` and the truncated integer mode interval
`{j : ℤ // |j| ≤ N}` induced by `zigzagMode`. -/
def zigzagModeEquiv (N : ℕ) : Fin (2 * N + 1) ≃ {j : ℤ // |j| ≤ (N : ℤ)} where
  toFun r := ⟨zigzagMode r.1, abs_zigzagMode_le.mp r.2⟩
  invFun j := ⟨zigzagIndex j.1, zigzagIndex_lt j.2⟩
  left_inv r := Fin.ext (zigzagIndex_zigzagMode r.1)
  right_inv j := Subtype.ext (zigzagMode_zigzagIndex j.1)

/-- Evaluation of `zigzagModeEquiv N` agrees with `zigzagMode`. -/
@[simp] theorem zigzagModeEquiv_apply (N : ℕ) (r : Fin (2 * N + 1)) :
    (zigzagModeEquiv N r).1 = zigzagMode r.1 := by
  simp [zigzagModeEquiv]

/-! ### Section 2: Galerkin Jacobian Matrix, Null-Vector Reconstruction & Optimal `L^2` Scaling -/

/-- Truncated `(2N + 1) × (2N + 1)` real Galerkin matrix representing the restriction of the
linearized water-wave operator about a periodic wave to the `l_2 = 1` cosine slice in the
`zigzagMode`-ordered basis `\varphi_{l_1, 1}`. -/
noncomputable def quasiBifMatrix {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun r c ↦
    (blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ (zigzagMode c.1) 1 (zigzagMode r.1)).re

/-- Definitional expansion of `quasiBifMatrix`. -/
theorem quasiBifMatrix_def {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) :
    quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N =
      Matrix.of fun r c ↦
        (blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ (zigzagMode c.1) 1 (zigzagMode r.1)).re := by
  rw [quasiBifMatrix]

/-- Entrywise evaluation of `quasiBifMatrix`. -/
@[simp] theorem quasiBifMatrix_apply {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) (r c : Fin (2 * N + 1)) :
    quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N r c =
      (blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ (zigzagMode c.1) 1 (zigzagMode r.1)).re := by
  simp [quasiBifMatrix]

/-- For a real-valued and even periodic wave profile `η`, every entry of `quasiBifMatrix` casts
in `ℂ` to the exact Bloch Fourier coefficient `\hat{u}^{(l_1, 1)}_j` without imaginary part loss. -/
theorem coe_quasiBifMatrix_apply {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (hσ : 0 < σ) (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (N : ℕ) (r c : Fin (2 * N + 1)) :
    ((quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N r c : ℝ) : ℂ) =
      blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ (zigzagMode c.1) 1 (zigzagMode r.1) := by
  apply Complex.ext
  · simp
  · exact (blochModeUCoeff_im_eq_zero d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven _ _ _).symm

/-- Integer-indexed cosine coefficient sequence `a_{j, 1}` unpacked from a vector
`v : Fin (2 * N + 1) → ℝ` via `zigzagModeEquiv` and zero-padded for `|j| > N`. -/
def reconstructQuasiCoeffs (N : ℕ) (v : Fin (2 * N + 1) → ℝ) (j : ℤ) : ℝ :=
  if hj : |j| ≤ (N : ℤ) then v ((zigzagModeEquiv N).symm ⟨j, hj⟩) else 0

/-- Definitional expansion of `reconstructQuasiCoeffs`. -/
theorem reconstructQuasiCoeffs_def (N : ℕ) (v : Fin (2 * N + 1) → ℝ) (j : ℤ) :
    reconstructQuasiCoeffs N v j =
      if hj : |j| ≤ (N : ℤ) then v ((zigzagModeEquiv N).symm ⟨j, hj⟩) else 0 := by
  rw [reconstructQuasiCoeffs]

/-- `reconstructQuasiCoeffs` vanishes outside `[-N, N]`. -/
theorem reconstructQuasiCoeffs_of_gt {N : ℕ} {v : Fin (2 * N + 1) → ℝ} {j : ℤ}
    (hj : (N : ℤ) < |j|) : reconstructQuasiCoeffs N v j = 0 := by
  rw [reconstructQuasiCoeffs_def]
  split_ifs with h
  · exact absurd h (not_le.mpr hj)
  · rfl

/-- Evaluating `reconstructQuasiCoeffs` at `zigzagMode r.1` recovers `v r`. -/
@[simp] theorem reconstructQuasiCoeffs_zigzagMode (N : ℕ) (v : Fin (2 * N + 1) → ℝ)
    (r : Fin (2 * N + 1)) :
    reconstructQuasiCoeffs N v (zigzagMode r.1) = v r := by
  rw [reconstructQuasiCoeffs_def]
  split_ifs with hj
  · have heq : (⟨zigzagMode r.1, hj⟩ : {j : ℤ // |j| ≤ (N : ℤ)}) = zigzagModeEquiv N r :=
      Subtype.ext (zigzagModeEquiv_apply N r).symm
    rw [heq, Equiv.symm_apply_apply]
  · exact absurd (abs_zigzagMode_le.mp r.2) hj

/-- Zero-mode entry `a_{0, 1} = v 0`. -/
@[simp] theorem reconstructQuasiCoeffs_zero (N : ℕ) (v : Fin (2 * N + 1) → ℝ) :
    reconstructQuasiCoeffs N v 0 = v ⟨0, Nat.succ_pos _⟩ := by
  simpa using reconstructQuasiCoeffs_zigzagMode N v ⟨0, Nat.succ_pos _⟩

/-- Positive-mode entry `a_{j, 1} = v ⟨2 * j - 1, _⟩` for `1 ≤ j ≤ N`. -/
theorem reconstructQuasiCoeffs_pos {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N)
    (v : Fin (2 * N + 1) → ℝ) :
    reconstructQuasiCoeffs N v (j : ℤ) = v ⟨2 * j - 1, by omega⟩ := by
  rw [← zigzagMode_two_mul_sub_one hj1]
  exact reconstructQuasiCoeffs_zigzagMode N v ⟨2 * j - 1, by omega⟩

/-- Negative-mode entry `a_{-j, 1} = v ⟨2 * j, _⟩` for `j ≤ N`. -/
theorem reconstructQuasiCoeffs_neg {N j : ℕ} (hjN : j ≤ N)
    (v : Fin (2 * N + 1) → ℝ) :
    reconstructQuasiCoeffs N v (-(j : ℤ)) = v ⟨2 * j, by omega⟩ := by
  rw [← zigzagMode_two_mul j]
  exact reconstructQuasiCoeffs_zigzagMode N v ⟨2 * j, by omega⟩

/-- Quasi-periodic surface-elevation perturbation `\dot{\eta}^{\mathrm{qua}}` reconstructed in
`\mathcal{V}_{\sigma_1}` from a singular vector `v : Fin (2 * N + 1) → ℝ`. -/
noncomputable def reconstructQuasiEta (σ₁ : ℝ) (N : ℕ) (v : Fin (2 * N + 1) → ℝ) :
    AnalyticTorusFn σ₁ :=
  ∑ c : Fin (2 * N + 1), ((v c : ℝ) : ℂ) • varphiMode σ₁ (zigzagMode c.1, 1)

/-- Definitional expansion of `reconstructQuasiEta`. -/
theorem reconstructQuasiEta_def (σ₁ : ℝ) (N : ℕ) (v : Fin (2 * N + 1) → ℝ) :
    reconstructQuasiEta σ₁ N v =
      ∑ c : Fin (2 * N + 1), ((v c : ℝ) : ℂ) • varphiMode σ₁ (zigzagMode c.1, 1) := by
  rw [reconstructQuasiEta]

/-- Integer-interval cosine sum identity `\dot{\eta}^{\mathrm{qua}} = \sum_{j=-N}^N a_{j,1}
\varphi_{j,1}`. -/
theorem reconstructQuasiEta_eq_sum_Icc_int (σ₁ : ℝ) (N : ℕ) (v : Fin (2 * N + 1) → ℝ) :
    reconstructQuasiEta σ₁ N v =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((reconstructQuasiCoeffs N v j : ℝ) : ℂ) • varphiMode σ₁ (j, 1) := by
  rw [reconstructQuasiEta_def]
  refine Finset.sum_bij (fun c _ ↦ zigzagMode c.1) ?_ ?_ ?_ ?_
  · intro c _
    exact Finset.mem_Icc.mpr (abs_le.mp (abs_zigzagMode_le.mp c.2))
  · intro a _ b _ hab
    exact Fin.ext (zigzagMode_injective hab)
  · intro j hj
    have hj_abs : |j| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hj)
    refine ⟨(zigzagModeEquiv N).symm ⟨j, hj_abs⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val ((zigzagModeEquiv N).apply_symm_apply ⟨j, hj_abs⟩)
  · intro c _
    rw [reconstructQuasiCoeffs_zigzagMode]

private theorem sum_Icc_neg_to_pos_eq {M : Type*} [AddCommMonoid M] (g : ℤ → M) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g k =
      g 0 + ∑ j ∈ Finset.Icc 1 N, (g (j : ℤ) + g (-(j : ℤ))) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hicc_nat : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_nat : m + 1 ∉ Finset.Icc 1 m := by simp
    have hicc_int :
        Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert ((m + 1 : ℕ) : ℤ)
            (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
    have hnot1 :
        ((m + 1 : ℕ) : ℤ) ∉ insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hnot2 : -((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    rw [hicc_int, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, hicc_nat,
      Finset.sum_insert hnot_nat]
    abel

/-- Paired positive/negative mode expansion of `reconstructQuasiEta` over `1 ≤ j ≤ N`. -/
theorem reconstructQuasiEta_eq_zero_add_sum_Icc (σ₁ : ℝ) (N : ℕ) (v : Fin (2 * N + 1) → ℝ) :
    reconstructQuasiEta σ₁ N v =
      ((v ⟨0, Nat.succ_pos _⟩ : ℝ) : ℂ) • varphiMode σ₁ (0, 1) +
        ∑ j ∈ (Finset.Icc 1 N).attach,
          (((v ⟨2 * j.1 - 1, by have := Finset.mem_Icc.mp j.2; omega⟩ : ℝ) : ℂ) •
              varphiMode σ₁ ((j.1 : ℤ), 1) +
            ((v ⟨2 * j.1, by have := Finset.mem_Icc.mp j.2; omega⟩ : ℝ) : ℂ) •
              varphiMode σ₁ (-(j.1 : ℤ), 1)) := by
  let g (k : ℤ) : AnalyticTorusFn σ₁ :=
    ((reconstructQuasiCoeffs N v k : ℝ) : ℂ) • varphiMode σ₁ (k, 1)
  rw [reconstructQuasiEta_eq_sum_Icc_int, sum_Icc_neg_to_pos_eq g N]
  have h0 : g 0 = ((v ⟨0, Nat.succ_pos _⟩ : ℝ) : ℂ) • varphiMode σ₁ (0, 1) := by
    simp [g]
  have hsum :
      (∑ j ∈ Finset.Icc 1 N, (g (j : ℤ) + g (-(j : ℤ)))) =
        ∑ j ∈ (Finset.Icc 1 N).attach,
          (((v ⟨2 * j.1 - 1, by have := Finset.mem_Icc.mp j.2; omega⟩ : ℝ) : ℂ) •
              varphiMode σ₁ ((j.1 : ℤ), 1) +
            ((v ⟨2 * j.1, by have := Finset.mem_Icc.mp j.2; omega⟩ : ℝ) : ℂ) •
              varphiMode σ₁ (-(j.1 : ℤ), 1)) := by
    rw [← Finset.sum_attach (Finset.Icc 1 N) (fun j : ℕ ↦ g (j : ℤ) + g (-(j : ℤ)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp j.2
    simp only [g, reconstructQuasiCoeffs_pos hj1 hjN v, reconstructQuasiCoeffs_neg hjN v]
  rw [h0, hsum]

/-- `reconstructQuasiEta` belongs to the even `l_2 = 1` quasi-periodic slice subspace
`\mathcal{X}_{\sigma_1}^{(1)}`. -/
theorem reconstructQuasiEta_mem_evenQuasiSliceSubspace (σ₁ : ℝ) (N : ℕ)
    (v : Fin (2 * N + 1) → ℝ) :
    reconstructQuasiEta σ₁ N v ∈ evenQuasiSliceSubspace σ₁ 1 := by
  rw [reconstructQuasiEta_def]
  exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _
    (varphiMode_mem_evenQuasiSliceSubspace σ₁ (zigzagMode c.1) zero_lt_one)

/-- `reconstructQuasiEta` belongs to `\mathcal{X}_{\sigma_1}^{\mathrm{qua}}`. -/
theorem reconstructQuasiEta_mem_evenQuasiSubspace (σ₁ : ℝ) (N : ℕ) (v : Fin (2 * N + 1) → ℝ) :
    reconstructQuasiEta σ₁ N v ∈ evenQuasiSubspace σ₁ := by
  have h := mem_evenQuasiSliceSubspace_iff.mp
    (reconstructQuasiEta_mem_evenQuasiSliceSubspace σ₁ N v)
  exact mem_evenQuasiSubspace_iff.mpr
    ⟨mem_quasiPeriodicSubspace_iff.mpr fun j₁ ↦ h.1 j₁ 0 ⟨by decide, by decide⟩, h.2⟩

/-- Fourier coefficients of `reconstructQuasiEta` along the horizontal slice `j_2 = 1`. -/
@[simp] theorem coeff_reconstructQuasiEta_one (σ₁ : ℝ) (N : ℕ) (v : Fin (2 * N + 1) → ℝ)
    (j : ℤ) :
    (reconstructQuasiEta σ₁ N v).coeff (j, 1) = ((reconstructQuasiCoeffs N v j : ℝ) : ℂ) := by
  rw [reconstructQuasiEta_eq_sum_Icc_int]
  have hcoeff :
      (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((reconstructQuasiCoeffs N v m : ℝ) : ℂ) • varphiMode σ₁ (m, 1)).coeff (j, 1) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((reconstructQuasiCoeffs N v m : ℝ) : ℂ) * (varphiMode σ₁ (m, 1)).coeff (j, 1) := by
    induction (Finset.Icc (-(N : ℤ)) (N : ℤ)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AnalyticTorusFn.coeff_add,
        AnalyticTorusFn.coeff_smul, ih]
  rw [hcoeff]
  have hterm (m : ℤ) :
      ((reconstructQuasiCoeffs N v m : ℝ) : ℂ) * (varphiMode σ₁ (m, 1)).coeff (j, 1) =
        if m = j then ((reconstructQuasiCoeffs N v m : ℝ) : ℂ) else 0 := by
    have hne0 : (m, (1 : ℤ)) ≠ (0, 0) := by simp
    have hne_neg : (j, (1 : ℤ)) ≠ -((m, (1 : ℤ))) := fun h ↦ by
      have := (Prod.ext_iff.mp h).2; norm_num at this
    rw [coeff_varphiMode]
    simp only [hne0, hne_neg, ↓reduceIte, add_zero]
    by_cases hmj : m = j
    · subst hmj; simp
    · have hne_mj : (j, (1 : ℤ)) ≠ (m, 1) := fun h ↦ hmj (Prod.ext_iff.mp h).1.symm
      simp [hmj, hne_mj]
  simp_rw [hterm, Finset.sum_ite_eq']
  by_cases hj : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · simp [hj]
  · have hgt : (N : ℤ) < |j| := not_le.mp fun hle ↦ hj (Finset.mem_Icc.mpr (abs_le.mp hle))
    simp [hj, reconstructQuasiCoeffs_of_gt hgt]

/-- Fourier coefficients of `reconstructQuasiEta` along the conjugate slice `j_2 = -1`. -/
@[simp] theorem coeff_reconstructQuasiEta_neg_one (σ₁ : ℝ) (N : ℕ) (v : Fin (2 * N + 1) → ℝ)
    (j : ℤ) :
    (reconstructQuasiEta σ₁ N v).coeff (j, -1) =
      ((reconstructQuasiCoeffs N v (-j) : ℝ) : ℂ) := by
  have heven := (mem_evenQuasiSliceSubspace_iff.mp
    (reconstructQuasiEta_mem_evenQuasiSliceSubspace σ₁ N v)).2 (-j, 1)
  simpa [Prod.neg_mk] using heven.trans (coeff_reconstructQuasiEta_one σ₁ N v (-j))

/-- Fourier coefficients of `reconstructQuasiEta` vanish on all slices `j_2 ∉ {1, -1}`. -/
theorem coeff_reconstructQuasiEta_of_ne (σ₁ : ℝ) (N : ℕ) (v : Fin (2 * N + 1) → ℝ)
    (j₁ : ℤ) {j₂ : ℤ} (hj₂ : j₂ ≠ 1 ∧ j₂ ≠ -1) :
    (reconstructQuasiEta σ₁ N v).coeff (j₁, j₂) = 0 :=
  (mem_evenQuasiSliceSubspace_iff.mp
    (reconstructQuasiEta_mem_evenQuasiSliceSubspace σ₁ N v)).1 j₁ j₂ hj₂

/-- Complete 2D Fourier coefficient table of the branch-continuation initial guess
`\eta^{\mathrm{guess}} = \eta_A + (\theta / a_{0,1}) \dot{\eta}^{\mathrm{qua}}` about a periodic
profile `\eta_A`. -/
theorem coeff_reconstructQuasiGuess {σ₁ : ℝ} {ηA : AnalyticTorusFn σ₁}
    (hηA : ηA ∈ periodicSubspace σ₁) (N : ℕ) (v : Fin (2 * N + 1) → ℝ) (θ : ℝ)
    (ha0 : reconstructQuasiCoeffs N v 0 ≠ 0) :
    let ε : ℝ := θ / reconstructQuasiCoeffs N v 0
    let ηGuess : AnalyticTorusFn σ₁ := ηA + (ε : ℂ) • reconstructQuasiEta σ₁ N v
    ηGuess.coeff (0, 1) = (θ : ℂ) ∧
      (∀ j₁ : ℤ, ηGuess.coeff (j₁, 0) = ηA.coeff (j₁, 0)) ∧
      (∀ j₁ : ℤ, ηGuess.coeff (j₁, 1) = ((ε * reconstructQuasiCoeffs N v j₁ : ℝ) : ℂ)) ∧
      (∀ j₁ : ℤ, ηGuess.coeff (j₁, -1) = ((ε * reconstructQuasiCoeffs N v (-j₁) : ℝ) : ℂ)) ∧
      (∀ (j₁ j₂ : ℤ), j₂ ≠ 0 → j₂ ≠ 1 → j₂ ≠ -1 → ηGuess.coeff (j₁, j₂) = 0) := by
  intro ε ηGuess
  have h1 : ∀ j₁ : ℤ, ηGuess.coeff (j₁, 1) = ((ε * reconstructQuasiCoeffs N v j₁ : ℝ) : ℂ) := by
    intro j₁
    simp [ηGuess, hηA j₁ 1 one_ne_zero, Complex.ofReal_mul]
  refine ⟨?_, ?_, h1, ?_, ?_⟩
  · rw [h1 0]
    congr 1
    exact div_mul_cancel₀ θ ha0
  · intro j₁
    simp [ηGuess, coeff_reconstructQuasiEta_of_ne σ₁ N v j₁ (j₂ := 0) ⟨by decide, by decide⟩]
  · intro j₁
    simp [ηGuess, hηA j₁ (-1) (by decide), Complex.ofReal_mul]
  · intro j₁ j₂ hj0 hj1 hjm1
    simp [ηGuess, hηA j₁ j₂ hj0, coeff_reconstructQuasiEta_of_ne σ₁ N v j₁ ⟨hj1, hjm1⟩]

/-- `reconstructQuasiEta` is real-valued at every point of `ℝ × ℝ`. -/
theorem evalR_reconstructQuasiEta_im_eq_zero (σ₁ : ℝ) (N : ℕ) (v : Fin (2 * N + 1) → ℝ)
    (α : ℝ × ℝ) :
    ((reconstructQuasiEta σ₁ N v).evalR α).im = 0 := by
  refine AnalyticTorusFn.evalR_im_eq_zero_of_coeff_neg_eq_conj _ (fun ⟨j₁, j₂⟩ ↦ ?_) α
  have heven := (mem_evenQuasiSliceSubspace_iff.mp
    (reconstructQuasiEta_mem_evenQuasiSliceSubspace σ₁ N v)).2 (j₁, j₂)
  rw [Prod.neg_mk] at heven
  change (reconstructQuasiEta σ₁ N v).coeff (-j₁, -j₂) =
    starRingEnd ℂ ((reconstructQuasiEta σ₁ N v).coeff (j₁, j₂))
  rw [heven]
  by_cases h1 : j₂ = 1
  · subst h1; simp
  · by_cases hm1 : j₂ = -1
    · subst hm1; simp
    · simp [coeff_reconstructQuasiEta_of_ne σ₁ N v j₁ ⟨h1, hm1⟩]

/-- `reconstructQuasiEta` is spatially even on `ℝ × ℝ`. -/
theorem evalR_reconstructQuasiEta_neg (σ₁ : ℝ) (N : ℕ) (v : Fin (2 * N + 1) → ℝ) (α : ℝ × ℝ) :
    (reconstructQuasiEta σ₁ N v).evalR (-α) = (reconstructQuasiEta σ₁ N v).evalR α := by
  rw [← evalR_reflectFn]
  exact congrArg (fun g : AnalyticTorusFn σ₁ ↦ g.evalR α)
    (AnalyticTorusFn.ext_coeff fun j ↦
      (coeff_reflectFn _ j).trans
        ((mem_evenQuasiSliceSubspace_iff.mp
          (reconstructQuasiEta_mem_evenQuasiSliceSubspace σ₁ N v)).2 j))

/-- Half-period shift antisymmetry in `\alpha_2`: advancing `\alpha_2` by `\pi` negates
`reconstructQuasiEta`. -/
theorem evalR_reconstructQuasiEta_add_pi_snd (σ₁ : ℝ) (N : ℕ) (v : Fin (2 * N + 1) → ℝ)
    (α₁ α₂ : ℝ) :
    (reconstructQuasiEta σ₁ N v).evalR (α₁, α₂ + π) =
      -(reconstructQuasiEta σ₁ N v).evalR (α₁, α₂) := by
  rw [AnalyticTorusFn.evalR_eq_tsum, AnalyticTorusFn.evalR_eq_tsum, ← tsum_neg]
  refine tsum_congr fun ⟨j₁, j₂⟩ ↦ ?_
  by_cases h1 : j₂ = 1
  · subst h1
    have hexp : Complex.I * ((j₁ : ℂ) * (α₁ : ℂ) + ((1 : ℤ) : ℂ) * ((α₂ + π : ℝ) : ℂ)) =
        Complex.I * ((j₁ : ℂ) * (α₁ : ℂ) + ((1 : ℤ) : ℂ) * (α₂ : ℂ)) + π * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  · by_cases hm1 : j₂ = -1
    · subst hm1
      have hexp : Complex.I * ((j₁ : ℂ) * (α₁ : ℂ) + ((-1 : ℤ) : ℂ) * ((α₂ + π : ℝ) : ℂ)) =
          Complex.I * ((j₁ : ℂ) * (α₁ : ℂ) + ((-1 : ℤ) : ℂ) * (α₂ : ℂ)) - π * Complex.I := by
        push_cast; ring
      have hexp_neg_pi : Complex.exp (-(π * Complex.I)) = -1 := by
        rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hexp, sub_eq_add_neg, Complex.exp_add, hexp_neg_pi]
      ring
    · simp [coeff_reconstructQuasiEta_of_ne σ₁ N v j₁ ⟨h1, hm1⟩]

/-- Parseval sum of squares of `reconstructQuasiCoeffs` over `[-N, N]` equals `dotProduct v v`. -/
theorem sum_sq_reconstructQuasiCoeffs (N : ℕ) (v : Fin (2 * N + 1) → ℝ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (reconstructQuasiCoeffs N v j) ^ 2 = dotProduct v v := by
  symm
  rw [dotProduct]
  refine Finset.sum_bij (fun c _ ↦ zigzagMode c.1) ?_ ?_ ?_ ?_
  · intro c _
    exact Finset.mem_Icc.mpr (abs_le.mp (abs_zigzagMode_le.mp c.2))
  · intro a _ b _ hab
    exact Fin.ext (zigzagMode_injective hab)
  · intro j hj
    have hj_abs : |j| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hj)
    refine ⟨(zigzagModeEquiv N).symm ⟨j, hj_abs⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val ((zigzagModeEquiv N).apply_symm_apply ⟨j, hj_abs⟩)
  · intro c _
    rw [reconstructQuasiCoeffs_zigzagMode, sq]

/-- On `AnalyticTorusFn 0` (`L^2(\mathbb{T}^2)` Fourier normalization), the squared norm of
`reconstructQuasiEta 0 N v` equals `2 * dotProduct v v`. -/
theorem norm_sq_reconstructQuasiEta_zero (N : ℕ) (v : Fin (2 * N + 1) → ℝ) :
    ‖reconstructQuasiEta 0 N v‖ ^ 2 = 2 * dotProduct v v := by
  let S : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ ({1, -1} : Finset ℤ)
  rw [AnalyticTorusFn.norm_sq_eq_tsum, tsum_eq_sum (s := S)]
  · rw [Finset.sum_product]
    have hinner (j₁ : ℤ) :
        ∑ j₂ ∈ ({1, -1} : Finset ℤ),
            ‖(reconstructQuasiEta 0 N v).coeff (j₁, j₂)‖ ^ 2 *
              Real.exp (2 * 0 * (|(j₁ : ℝ)| + |(j₂ : ℝ)|)) =
          (reconstructQuasiCoeffs N v j₁) ^ 2 + (reconstructQuasiCoeffs N v (-j₁)) ^ 2 := by
      rw [Finset.sum_pair (by decide)]
      simp [Complex.norm_real, sq_abs]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hneg_sum :
        ∑ x ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (reconstructQuasiCoeffs N v (-x)) ^ 2 =
          ∑ x ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (reconstructQuasiCoeffs N v x) ^ 2 := by
      refine Finset.sum_bij (fun x _ ↦ -x) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
      · intro a _ b _ h; exact neg_injective h
      · intro b hb; refine ⟨-b, ?_, neg_neg b⟩; rw [Finset.mem_Icc] at hb ⊢; omega
      · intro _ _; rfl
    rw [hneg_sum, sum_sq_reconstructQuasiCoeffs]
    ring
  · intro ⟨j₁, j₂⟩ hj
    simp only [S, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton] at hj
    by_cases hj₂ : j₂ = 1 ∨ j₂ = -1
    · have hj₁_not : ¬ (-(N : ℤ) ≤ j₁ ∧ j₁ ≤ (N : ℤ)) := fun h ↦ hj ⟨h, hj₂⟩
      have hgt : (N : ℤ) < |j₁| := not_le.mp (fun hle ↦ hj₁_not (abs_le.mp hle))
      rcases hj₂ with rfl | rfl
      · simp [reconstructQuasiCoeffs_of_gt hgt]
      · have hgt' : (N : ℤ) < |-j₁| := by rwa [abs_neg]
        simp [reconstructQuasiCoeffs_of_gt hgt']
    · push Not at hj₂
      simp [coeff_reconstructQuasiEta_of_ne 0 N v j₁ hj₂]

/-- Any unit vector `v` (`dotProduct v v = 1`) reconstructs a non-zero perturbation in
`AnalyticTorusFn σ₁`. -/
theorem reconstructQuasiEta_ne_zero_of_dotProduct_eq_one (σ₁ : ℝ) {N : ℕ}
    {v : Fin (2 * N + 1) → ℝ} (hv : dotProduct v v = 1) :
    reconstructQuasiEta σ₁ N v ≠ 0 := by
  intro h0
  have hv0 : ∀ c : Fin (2 * N + 1), v c = 0 := fun c ↦ by
    have hc := congrArg (fun f : AnalyticTorusFn σ₁ ↦ f.coeff (zigzagMode c.1, 1)) h0
    simpa using hc
  have hd : dotProduct v v = 0 := by simp [dotProduct, hv0]
  linarith

private theorem trigCosCoeff_add {σ : ℝ} (f g : AnalyticTorusFn σ) (l : ℤ × ℤ) :
    trigCosCoeff (f + g) l = trigCosCoeff f l + trigCosCoeff g l := by
  rw [trigCosCoeff_def, trigCosCoeff_def, trigCosCoeff_def, AnalyticTorusFn.coeff_add,
    AnalyticTorusFn.coeff_add]
  ring

private theorem trigCosCoeff_smul {σ : ℝ} (c : ℂ) (f : AnalyticTorusFn σ) (l : ℤ × ℤ) :
    trigCosCoeff (c • f) l = c * trigCosCoeff f l := by
  rw [trigCosCoeff_def, trigCosCoeff_def, AnalyticTorusFn.coeff_smul, AnalyticTorusFn.coeff_smul]
  ring

private theorem trigCosCoeff_sum {σ : ℝ} {ι : Type*} (s : Finset ι) (f : ι → AnalyticTorusFn σ)
    (l : ℤ × ℤ) :
    trigCosCoeff (∑ i ∈ s, f i) l = ∑ i ∈ s, trigCosCoeff (f i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trigCosCoeff_def]
  | insert a s ha ih => rw [Finset.sum_insert ha, trigCosCoeff_add, ih, Finset.sum_insert ha]

private theorem trigCosCoeff_linResidualCLM_varphiMode_one {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ}
    {b : ℝ} (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (hσ : 0 < σ) (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (l₁ m : ℤ) :
    trigCosCoeff (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (varphiMode σ₁ (l₁, 1), 0, 0))
        (m, 1) =
      blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ 1 m := by
  have hl0 : (l₁, (1 : ℤ)) ≠ (0, 0) := by simp
  have hsplit : (varphiMode σ₁ (l₁, 1), (0 : ℂ), (0 : ℂ)) =
      (AnalyticTorusFn.singleMode σ₁ (l₁, 1) 1, 0, 0) +
        (AnalyticTorusFn.singleMode σ₁ (-l₁, -1) 1, 0, 0) := by
    ext <;> simp [varphiMode_def, hl0]
  rw [hsplit, map_add, ← blochModeFn_def, ← blochModeFn_def, trigCosCoeff_def,
    AnalyticTorusFn.coeff_add, AnalyticTorusFn.coeff_add, Prod.neg_mk]
  have hu_neg : (blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ 1).coeff (-m, -1) = 0 :=
    blochModeFn_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ 1 (-m) (-1) (by decide)
  have hu'_pos : (blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ (-l₁) (-1)).coeff (m, 1) = 0 :=
    blochModeFn_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ (-l₁) (-1) m 1 (by decide)
  rw [hu_neg, hu'_pos, ← blochModeUCoeff_def, ← blochModeUCoeff_def,
    blochModeUCoeff_neg_eq d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven]
  ring

/-- Exact Galerkin operator-matrix identity: for any real-valued, even periodic wave `η` (`0 < σ`)
and any coefficient vector `v : Fin (2 * N + 1) → ℝ`, the `(zigzagMode r.1, 1)` cosine coordinate
of `linResidualCLM` at `(reconstructQuasiEta σ₁ N v, 0, 0)` equals row `r` of
`(quasiBifMatrix ... N).mulVec v`. -/
theorem trigCosCoeff_linResidualCLM_reconstructQuasiEta {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ}
    {b : ℝ} (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (hσ : 0 < σ) (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (N : ℕ) (v : Fin (2 * N + 1) → ℝ)
    (r : Fin (2 * N + 1)) :
    trigCosCoeff
        (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (reconstructQuasiEta σ₁ N v, 0, 0))
        (zigzagMode r.1, 1) =
      (((quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).mulVec v r : ℝ) : ℂ) := by
  have hq : (reconstructQuasiEta σ₁ N v, (0 : ℂ), (0 : ℂ)) =
      ∑ c : Fin (2 * N + 1),
        ((v c : ℝ) : ℂ) • (varphiMode σ₁ (zigzagMode c.1, 1), (0 : ℂ), (0 : ℂ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [reconstructQuasiEta_def, Prod.fst_sum]
    · simp [Prod.snd_sum]
    · simp [Prod.snd_sum]
  rw [hq, map_sum, trigCosCoeff_sum, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, trigCosCoeff_smul,
    trigCosCoeff_linResidualCLM_varphiMode_one d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven,
    ← coe_quasiBifMatrix_apply d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven, Complex.ofReal_mul,
    mul_comm]

/-- Signed smallest singular value test function `\chi` of `quasiBifMatrix` at cutoff `N`. -/
noncomputable def quasiChi {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) : ℝ :=
  signedMinSingularValue (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N)

/-- Definitional expansion of `quasiChi`. -/
theorem quasiChi_def {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) :
    quasiChi d hρ_pos hρ_lt hρ_σ₁ k g τ N =
      signedMinSingularValue (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N) := by
  rw [quasiChi]

/-- Bifurcation zero criterion: `quasiChi ... N = 0` iff `(quasiBifMatrix ... N).det = 0`. -/
theorem quasiChi_eq_zero_iff_det_eq_zero {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) :
    quasiChi d hρ_pos hρ_lt hρ_σ₁ k g τ N = 0 ↔
      (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).det = 0 :=
  signedMinSingularValue_eq_zero_iff_det_eq_zero (Nat.succ_pos (2 * N)) _

/-- Full-SVD determinant-product formula `(det U)(det V) σ_min` for `quasiChi`. -/
theorem quasiChi_eq_det_mul_of_isFullSVD {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ)
    {U V : unitaryGroup (Fin (2 * N + 1)) ℝ} {s : Fin (min (2 * N + 1) (2 * N + 1)) → ℝ}
    (hD : Matrix.IsUnitaryFullSVD (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N) U s V) :
    quasiChi d hρ_pos hρ_lt hρ_σ₁ k g τ N =
      (U : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ).det *
        (V : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ).det *
        (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).minSingularValue :=
  signedMinSingularValue_eq_det_mul_minSingularValue_of_isFullSVD hD

/-- Sign-rounded full-SVD formula `\mathrm{sgn}(\det U)\,\mathrm{sgn}(\det V)\,\sigma_{\min}` for
`quasiChi`. -/
theorem quasiChi_eq_sign_det_mul_of_isFullSVD {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ)
    {U V : unitaryGroup (Fin (2 * N + 1)) ℝ} {s : Fin (min (2 * N + 1) (2 * N + 1)) → ℝ}
    (hD : Matrix.IsUnitaryFullSVD (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N) U s V) :
    quasiChi d hρ_pos hρ_lt hρ_σ₁ k g τ N =
      Real.sign (U : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ).det *
        Real.sign (V : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ).det *
        (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).minSingularValue :=
  signedMinSingularValue_eq_sign_det_mul_of_isFullSVD hD

/-- Explicit right-singular null-vector extraction at `quasiChi ... N = 0` from any full SVD
of `quasiBifMatrix`, producing a unit vector `v` whose reconstructed perturbation is non-zero and
annihilates all `(2N + 1)` Galerkin cosine modes of `linResidualCLM`. -/
theorem nullVector_of_isFullSVD_of_quasiChi_eq_zero {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (hσ : 0 < σ) (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (N : ℕ)
    {U V : unitaryGroup (Fin (2 * N + 1)) ℝ} {s : Fin (min (2 * N + 1) (2 * N + 1)) → ℝ}
    (hD : Matrix.IsUnitaryFullSVD (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N) U s V)
    (hχ : quasiChi d hρ_pos hρ_lt hρ_σ₁ k g τ N = 0) :
    let v : Fin (2 * N + 1) → ℝ :=
      fun i ↦ (V : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) i (Fin.last (2 * N))
    dotProduct v v = 1 ∧
      (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).mulVec v = 0 ∧
      reconstructQuasiEta σ₁ N v ≠ 0 ∧
      (∀ r : Fin (2 * N + 1),
        trigCosCoeff
          (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (reconstructQuasiEta σ₁ N v, 0, 0))
          (zigzagMode r.1, 1) = 0) := by
  intro v
  obtain ⟨hdot, hmv⟩ := nullVector_of_isFullSVD_of_signedMinSingularValue_eq_zero hD hχ
  refine ⟨hdot, hmv, reconstructQuasiEta_ne_zero_of_dotProduct_eq_one σ₁ hdot, fun r ↦ ?_⟩
  rw [trigCosCoeff_linResidualCLM_reconstructQuasiEta d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven,
    hmv]
  simp

/-- Existence of a normalized Galerkin null vector at any zero of `quasiChi`. -/
theorem exists_nullVector_of_quasiChi_eq_zero {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (hσ : 0 < σ) (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (N : ℕ)
    (hχ : quasiChi d hρ_pos hρ_lt hρ_σ₁ k g τ N = 0) :
    ∃ v : Fin (2 * N + 1) → ℝ,
      dotProduct v v = 1 ∧
        (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).mulVec v = 0 ∧
        reconstructQuasiEta σ₁ N v ≠ 0 ∧
        (∀ r : Fin (2 * N + 1),
          trigCosCoeff
            (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (reconstructQuasiEta σ₁ N v, 0, 0))
            (zigzagMode r.1, 1) = 0) := by
  obtain ⟨U, V, s, hD, _⟩ :=
    Matrix.exists_unitary_full_svd (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N)
  exact ⟨fun i ↦ (V : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ) i (Fin.last (2 * N)),
    nullVector_of_isFullSVD_of_quasiChi_eq_zero d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven N hD hχ⟩

/-- Hermitian-symmetric functions in `AnalyticTorusFn σ` have real-valued inner product. -/
theorem im_inner_eq_zero_of_coeff_neg_eq_conj {σ : ℝ} {u w : AnalyticTorusFn σ}
    (hu : ∀ j : ℤ × ℤ, u.coeff (-j) = starRingEnd ℂ (u.coeff j))
    (hw : ∀ j : ℤ × ℤ, w.coeff (-j) = starRingEnd ℂ (w.coeff j)) :
    (⟪u, w⟫_ℂ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← (AnalyticTorusFn.hasSum_inner_coeff u w).tsum_eq,
    Complex.conj_tsum, ← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.neg_apply, hu j, hw j, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, abs_neg,
    map_mul, starRingEnd_self_apply, Complex.conj_ofReal]

/-- Orthogonal decomposition and unique global minimization of `c ↦ ‖(c : ℂ) • u - w‖ ^ 2` over
`c : ℝ` at `C₀ = (⟪u, w⟫_ℂ).re / ‖u‖ ^ 2` (specializing at `σ = 0` to `L^2(\mathbb{T}^2)`). -/
theorem norm_sq_real_smul_sub_eq {σ : ℝ} {u : AnalyticTorusFn σ} (hu : u ≠ 0)
    (w : AnalyticTorusFn σ) :
    let C₀ : ℝ := (⟪u, w⟫_ℂ).re / ‖u‖ ^ 2
    (∀ c : ℝ, ‖(c : ℂ) • u - w‖ ^ 2 = ‖(C₀ : ℂ) • u - w‖ ^ 2 + (c - C₀) ^ 2 * ‖u‖ ^ 2) ∧
      (∀ c : ℝ, ‖(C₀ : ℂ) • u - w‖ ^ 2 ≤ ‖(c : ℂ) • u - w‖ ^ 2) ∧
      (∀ c : ℝ, ‖(c : ℂ) • u - w‖ ^ 2 = ‖(C₀ : ℂ) • u - w‖ ^ 2 ↔ c = C₀) := by
  intro C₀
  have hu_norm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hu_norm_ne : ‖u‖ ^ 2 ≠ 0 := hu_norm_pos.ne'
  have hexp (a : ℝ) :
      ‖(a : ℂ) • u - w‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 - 2 * a * (⟪u, w⟫_ℂ).re + ‖w‖ ^ 2 := by
    have h1 := norm_sub_sq (𝕜 := ℂ) ((a : ℂ) • u) w
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left] at h1
    simpa [Complex.conj_ofReal, Complex.mul_re, mul_assoc] using h1
  have hid : ∀ c : ℝ,
      ‖(c : ℂ) • u - w‖ ^ 2 = ‖(C₀ : ℂ) • u - w‖ ^ 2 + (c - C₀) ^ 2 * ‖u‖ ^ 2 := fun c ↦ by
    rw [hexp c, hexp C₀]
    dsimp only [C₀]
    field_simp
    ring
  refine ⟨hid, fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [hid c]
    nlinarith [sq_nonneg (c - C₀)]
  · rw [hid c]
    constructor
    · intro heq
      have h0 : (c - C₀) ^ 2 * ‖u‖ ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right hu_norm_ne))
    · rintro rfl; simp

/-! ### Section 3: Zero-Amplitude Diagonalization, Cutoff Sign Stabilization & Critical `\tau` -/

private theorem symbolEvalC_zero_fn {σ : ℝ} (m : ℤ × ℤ → ℂ) (z : ℂ × ℂ) :
    AnalyticTorusFn.symbolEvalC (0 : AnalyticTorusFn σ) m z = 0 := by
  simp [AnalyticTorusFn.symbolEvalC_def]

private theorem arclengthSq1DC_zero (σ : ℝ) (z : ℂ) :
    arclengthSq1DC (0 : AnalyticTorusFn σ) z = 1 := by
  simp [arclengthSq1DC_def, hd1Eta1DC_def, d1Eta1DC_def, symbolEvalC_zero_fn]

private theorem invArclengthPow321DC_zero (σ : ℝ) (z : ℂ) :
    invArclengthPow321DC (0 : AnalyticTorusFn σ) z = 1 := by
  rw [invArclengthPow321DC_def, arclengthSq1DC_zero, Complex.log_one, mul_zero, Complex.exp_zero]

private theorem curvature1DC_zero (σ : ℝ) (z : ℂ) :
    curvature1DC (0 : AnalyticTorusFn σ) z = 0 := by
  simp [curvature1DC_def, hd1Eta1DC_def, d1Eta1DC_def, d2Eta1DC_def, hd2Eta1DC_def,
    symbolEvalC_zero_fn]

/-- Explicit strip-coefficient bundle for the zero-amplitude periodic wave `η = 0` (`0 < σ`) at
squared wave speed `b`, with strip width `ρ₁ = σ / 2`. -/
noncomputable def zeroPeriodicCoeffStrip (σ : ℝ) (hσ : 0 < σ) (b : ℝ) :
    PeriodicCoeffStrip (0 : AnalyticTorusFn σ) b where
  ρ₁ := σ / 2
  C := max 1 (|b| / 2)
  hρ₁_pos := half_pos hσ
  hρ₁_lt := half_lt_self hσ
  hC_nonneg := by positivity
  hJ_re_pos _ _ := by simp [arclengthSq1DC_zero]
  coeff i j :=
    if j = 0 then
      match i.1 with
      | 0 => 1 / 2
      | 2 => (b : ℂ) / 2
      | 3 => 1
      | 6 => 1
      | _ => 0
    else 0
  hbound i j := by
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one]
      fin_cases i
      · norm_num
      · simp
      · simp [Complex.norm_real]
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
    · simp only [hj, ↓reduceIte, norm_zero]
      positivity
  heval i α := by
    rw [tsum_eq_single 0 (fun j hj ↦ by simp [hj])]
    simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    fin_cases i <;>
      simp [arclengthSq1DC_zero, curvature1DC_zero, invArclengthPow321DC_zero,
        hd1Eta1DC_def, d1Eta1DC_def, d2Eta1DC_def, hd2Eta1DC_def, symbolEvalC_zero_fn]

/-- Strip radius of `zeroPeriodicCoeffStrip` is `σ / 2`. -/
@[simp] theorem zeroPeriodicCoeffStrip_ρ₁ (σ : ℝ) (hσ : 0 < σ) (b : ℝ) :
    (zeroPeriodicCoeffStrip σ hσ b).ρ₁ = σ / 2 := by
  simp [zeroPeriodicCoeffStrip]

private theorem blochA4_zero_amp {σ : ℝ} (k g τ b : ℝ) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA4 k g τ b (0 : AnalyticTorusFn σ) l₁ l₂ α =
      ((-b * |(l₁ : ℝ) + k * (l₂ : ℝ)| + g + τ * ((l₁ : ℝ) + k * (l₂ : ℝ)) ^ 2 : ℝ) : ℂ) := by
  simp only [blochA4_def, blochA3_def, blochA2_def, blochA1_def, arclengthSq1DC_zero,
    curvature1DC_zero, invArclengthPow321DC_zero, hd1Eta1DC_def, d1Eta1DC_def, d2Eta1DC_def,
    hd2Eta1DC_def, symbolEvalC_zero_fn]
  push_cast
  ring

/-- Zero-amplitude Bloch Fourier coefficients: for any `(l₁, l₂) ≠ (0, 0)` and any strip witness
`d` for `η = 0` (in particular `zeroPeriodicCoeffStrip σ hσ b`), `\hat{u}^{(l_1, l_2)}_j` equals
`-b |l_1 + k l_2| + g + τ (l_1 + k l_2)^2` when `j = l₁` and `0` otherwise. -/
theorem blochModeUCoeff_zero_amp {σ σ₁ ρ b : ℝ} (d : PeriodicCoeffStrip (0 : AnalyticTorusFn σ) b)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁) (k g τ : ℝ) {l₁ l₂ : ℤ}
    (hl : (l₁, l₂) ≠ (0, 0)) (j : ℤ) :
    blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j =
      if j = l₁ then
        ((-b * |(l₁ : ℝ) + k * (l₂ : ℝ)| + g + τ * ((l₁ : ℝ) + k * (l₂ : ℝ)) ^ 2 : ℝ) : ℂ)
      else 0 := by
  set c : ℂ :=
    ((-b * |(l₁ : ℝ) + k * (l₂ : ℝ)| + g + τ * ((l₁ : ℝ) + k * (l₂ : ℝ)) ^ 2 : ℝ) : ℂ)
  have hunproj :
      linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ
          (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1, 0, 0) =
        AnalyticTorusFn.singleMode ρ (l₁, l₂) c := by
    refine AnalyticTorusFn.evalR_injective hρ_pos (funext fun ⟨α₁, α₂⟩ ↦ ?_)
    rw [evalR_linResidualUnprojCLM, linResidualUnprojPointwise_singleMode, blochA4_zero_amp,
      AnalyticTorusFn.evalR_singleMode]
  rw [blochModeUCoeff_def, blochModeFn_def, linResidualCLM_apply, hunproj, coeff_projCLM,
    AnalyticTorusFn.coeff_singleMode]
  by_cases hjl : j = l₁
  · subst hjl
    simp [hl]
  · have hpair : (j, l₂) ≠ (l₁, l₂) := fun h ↦ hjl (Prod.ext_iff.mp h).1
    simp [hjl, hpair]

/-- At zero wave amplitude `η = 0`, `quasiBifMatrix` is strictly diagonal with `(r, r)` entry
`-b |zigzagMode r + k| + g + τ (zigzagMode r + k)^2`. -/
theorem quasiBifMatrix_zero_amp_eq_diagonal {σ σ₁ ρ b : ℝ}
    (d : PeriodicCoeffStrip (0 : AnalyticTorusFn σ) b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁)
    (hρ_σ₁ : ρ < σ₁) (k g τ : ℝ) (N : ℕ) :
    quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N =
      Matrix.diagonal (fun r : Fin (2 * N + 1) ↦
        -b * |(zigzagMode r.1 : ℝ) + k| + g + τ * ((zigzagMode r.1 : ℝ) + k) ^ 2) := by
  ext r c
  rw [quasiBifMatrix_apply,
    blochModeUCoeff_zero_amp d hρ_pos hρ_lt hρ_σ₁ k g τ
      (by simp : (zigzagMode c.1, (1 : ℤ)) ≠ (0, 0)),
    Matrix.diagonal_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte, Int.cast_one, mul_one, Complex.ofReal_re]
  · have hne : zigzagMode r.1 ≠ zigzagMode c.1 := fun h ↦ hrc (Fin.ext (zigzagMode_injective h))
    simp [hrc, hne]

/-- Factored zero-amplitude dispersion identity at `g = 1` and `b = 1 + τ`:
`-(1 + τ) |ω| + 1 + τ ω^2 = (1 - τ |ω|)(1 - |ω|)`. -/
theorem zero_amp_dispersion_factor (τ ω : ℝ) :
    -(1 + τ) * |ω| + 1 + τ * ω ^ 2 = (1 - τ * |ω|) * (1 - |ω|) := by
  rw [← sq_abs ω]
  ring

/-- Evaluation of the last two diagonal entries of `quasiBifMatrix` (modes `N` and `-N`) for
`1 ≤ N` in the zero-amplitude linearization at `g = 1`, `b = 1 + τ`. -/
theorem quasiBifMatrix_zero_amp_last_two {σ σ₁ ρ : ℝ} (k τ : ℝ)
    (d : PeriodicCoeffStrip (0 : AnalyticTorusFn σ) (1 + τ)) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁)
    (hρ_σ₁ : ρ < σ₁) {N : ℕ} (hN : 1 ≤ N) :
    quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k 1 τ N ⟨2 * N - 1, by omega⟩ ⟨2 * N - 1, by omega⟩ =
        (1 - τ * |(N : ℝ) + k|) * (1 - |(N : ℝ) + k|) ∧
      quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k 1 τ N ⟨2 * N, by omega⟩ ⟨2 * N, by omega⟩ =
        (1 - τ * |-(N : ℝ) + k|) * (1 - |-(N : ℝ) + k|) := by
  rw [quasiBifMatrix_zero_amp_eq_diagonal]
  simp only [Matrix.diagonal_apply_eq, zigzagMode_two_mul_sub_one hN, zigzagMode_two_mul,
    Int.cast_natCast, Int.cast_neg]
  exact ⟨zero_amp_dispersion_factor τ ((N : ℝ) + k), zero_amp_dispersion_factor τ (-(N : ℝ) + k)⟩

private theorem zero_amp_tail_entries_neg_of_tau_eq_zero {k M : ℝ} (hk : 0 < k) (hM : k + 1 < M) :
    1 - |M + k| < 0 ∧ 1 - |-M + k| < 0 ∧ (1 - |M + k|) * (1 - |-M + k|) > 0 := by
  have h1 : 1 - |M + k| < 0 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have h2 : 1 - |-M + k| < 0 := by
    rw [abs_of_neg (by linarith)]
    linarith
  exact ⟨h1, h2, mul_pos_of_neg_of_neg h1 h2⟩

private theorem zero_amp_tail_entries_pos_of_tau_pos {k τ M : ℝ} (hk : 0 < k) (hM : k + 1 < M)
    (hτ : 0 < τ) (hτM : τ * k + 1 < τ * M) :
    (1 - τ * |M + k|) * (1 - |M + k|) > 0 ∧
      (1 - τ * |-M + k|) * (1 - |-M + k|) > 0 ∧
      ((1 - τ * |M + k|) * (1 - |M + k|)) * ((1 - τ * |-M + k|) * (1 - |-M + k|)) > 0 := by
  obtain ⟨h1, h2, _⟩ := zero_amp_tail_entries_neg_of_tau_eq_zero hk hM
  have hτ_pos_mode : 1 - τ * |M + k| < 0 := by
    rw [abs_of_pos (by linarith)]
    nlinarith
  have hτ_neg_mode : 1 - τ * |-M + k| < 0 := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hp1 : 0 < (1 - τ * |M + k|) * (1 - |M + k|) := mul_pos_of_neg_of_neg hτ_pos_mode h1
  have hp2 : 0 < (1 - τ * |-M + k|) * (1 - |-M + k|) := mul_pos_of_neg_of_neg hτ_neg_mode h2
  exact ⟨hp1, hp2, mul_pos hp1 hp2⟩

private theorem zero_amp_tail_prod_pos {k τ M : ℝ} (hk : 0 < k) (hM : k + 1 < M) (hτ : 0 ≤ τ)
    (hτM : 0 < τ → τ * k + 1 < τ * M) :
    0 < ((1 - τ * |M + k|) * (1 - |M + k|)) * ((1 - τ * |-M + k|) * (1 - |-M + k|)) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simpa using (zero_amp_tail_entries_neg_of_tau_eq_zero hk hM).2.2
  · exact (zero_amp_tail_entries_pos_of_tau_pos hk hM hτ_pos (hτM hτ_pos)).2.2

private theorem sign_mul_of_pos_right (x : ℝ) {p : ℝ} (hp : 0 < p) :
    Real.sign (x * p) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hp), Real.sign_of_neg hx]
  · simp
  · rw [Real.sign_of_pos (mul_pos hx hp), Real.sign_of_pos hx]

/-- Determinant-sign cutoff stabilization at zero amplitude (`g = 1`, `b = 1 + τ`): once
`k + 1 < N + 1` (and `τ * k + 1 < τ * (N + 1)` when `0 < τ`), increasing the cutoff `N ↦ N + 1`
leaves `Real.sign (quasiBifMatrix ...).det` invariant. -/
theorem sign_det_quasiBifMatrix_zero_amp_succ {σ σ₁ ρ : ℝ} {k τ : ℝ}
    (d : PeriodicCoeffStrip (0 : AnalyticTorusFn σ) (1 + τ)) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁)
    (hρ_σ₁ : ρ < σ₁) {N : ℕ} (hk : 0 < k) (hN : k + 1 < (N + 1 : ℝ)) (hτ : 0 ≤ τ)
    (hτN : 0 < τ → τ * k + 1 < τ * (N + 1 : ℝ)) :
    Real.sign (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k 1 τ (N + 1)).det =
      Real.sign (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k 1 τ N).det := by
  let diagFn (r : ℕ) : ℝ :=
    -(1 + τ) * |(zigzagMode r : ℝ) + k| + 1 + τ * ((zigzagMode r : ℝ) + k) ^ 2
  have hdet (M : ℕ) :
      (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k 1 τ M).det =
        ∏ r : Fin (2 * M + 1), diagFn r.1 := by
    rw [quasiBifMatrix_zero_amp_eq_diagonal, Matrix.det_diagonal]
  rw [hdet (N + 1), hdet N]
  have hcast : 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 := by omega
  have hprod_cast :
      (∏ r : Fin (2 * (N + 1) + 1), diagFn r.1) =
        ∏ r : Fin ((2 * N + 1) + 1 + 1), diagFn r.1 :=
    Fintype.prod_equiv (finCongr hcast) _ _ fun _ ↦ rfl
  rw [hprod_cast, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, mul_assoc]
  have htail : diagFn (2 * N + 1) * diagFn (2 * N + 1 + 1) =
      ((1 - τ * |(N + 1 : ℝ) + k|) * (1 - |(N + 1 : ℝ) + k|)) *
        ((1 - τ * |-(N + 1 : ℝ) + k|) * (1 - |-(N + 1 : ℝ) + k|)) := by
    dsimp only [diagFn]
    have h1 : zigzagMode (2 * N + 1) = (N : ℤ) + 1 := zigzagMode_two_mul_add_one N
    have h2 : zigzagMode (2 * N + 1 + 1) = -((N : ℤ) + 1) := zigzagMode_two_mul_add_two N
    rw [h1, h2]
    push_cast
    rw [zero_amp_dispersion_factor, zero_amp_dispersion_factor]
  rw [htail, sign_mul_of_pos_right _ (zero_amp_tail_prod_pos hk hN hτ hτN)]

private theorem toEuclideanLin_coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (A.toEuclideanLin x).ofLp i = ∑ j : Fin n, A i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem exists_unit_norm_eq_minSingularValue {n : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ‖C.toEuclideanLin x‖ = C.minSingularValue := by
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨n - 1, by simp [finrank_euclideanSpace]; omega⟩
  let x : EuclideanSpace ℝ (Fin n) := C.toEuclideanLin.rightSingularBasis idx
  refine ⟨x, C.toEuclideanLin.rightSingularBasis.orthonormal.1 idx, ?_⟩
  rw [LinearMap.norm_apply_rightSingularBasis, Matrix.minSingularValue_def]
  simp [idx]

/-- General block-diagonal stabilization of `signedMinSingularValue`: appending a diagonal block `B`
with positive determinant (`0 < B.det`) and smallest singular value at least `A.minSingularValue`
leaves `signedMinSingularValue` unchanged. -/
theorem signedMinSingularValue_fromBlocks_eq {m k' : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin k') (Fin k') ℝ)
    (hB_det : 0 < B.det) (hle : A.minSingularValue ≤ B.minSingularValue) :
    signedMinSingularValue
        ((Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv) =
      signedMinSingularValue A := by
  set M : Matrix (Fin (m + k')) (Fin (m + k')) ℝ :=
    (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv
  have hdetM : M.det = A.det * B.det := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have hsgn : Real.sign M.det = Real.sign A.det := by
    rw [hdetM, sign_mul_of_pos_right _ hB_det]
  have hnorm_split (z : EuclideanSpace ℝ (Fin (m + k'))) :
      let x : EuclideanSpace ℝ (Fin m) :=
        WithLp.toLp 2 (fun i ↦ z.ofLp (finSumFinEquiv (Sum.inl i)))
      let y : EuclideanSpace ℝ (Fin k') :=
        WithLp.toLp 2 (fun j ↦ z.ofLp (finSumFinEquiv (Sum.inr j)))
      ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧
        ‖M.toEuclideanLin z‖ ^ 2 = ‖A.toEuclideanLin x‖ ^ 2 + ‖B.toEuclideanLin y‖ ^ 2 := by
    intro x y
    have hnorm_z : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hMz_inl (i : Fin m) :
        (M.toEuclideanLin z).ofLp (finSumFinEquiv (Sum.inl i)) = (A.toEuclideanLin x).ofLp i := by
      rw [toEuclideanLin_coord, toEuclideanLin_coord, ← finSumFinEquiv.sum_comp,
        Fintype.sum_sum_type]
      simp [M, x]
    have hMz_inr (j : Fin k') :
        (M.toEuclideanLin z).ofLp (finSumFinEquiv (Sum.inr j)) = (B.toEuclideanLin y).ofLp j := by
      rw [toEuclideanLin_coord, toEuclideanLin_coord, ← finSumFinEquiv.sum_comp,
        Fintype.sum_sum_type]
      simp [M, y]
    have hnorm_Mz : ‖M.toEuclideanLin z‖ ^ 2 =
        ‖A.toEuclideanLin x‖ ^ 2 + ‖B.toEuclideanLin y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [hMz_inl, hMz_inr]
    exact ⟨hnorm_z, hnorm_Mz⟩
  have hmsv : M.minSingularValue = A.minSingularValue := by
    refine le_antisymm ?_ ?_
    · obtain ⟨x₀, hx₀_norm, hx₀_Ax⟩ := exists_unit_norm_eq_minSingularValue hm A
      let z₀ : EuclideanSpace ℝ (Fin (m + k')) :=
        WithLp.toLp 2 (fun idx ↦ match finSumFinEquiv.symm idx with
          | Sum.inl i => x₀.ofLp i
          | Sum.inr _ => 0)
      obtain ⟨hz₀_sq, hMz₀_sq⟩ := hnorm_split z₀
      have hx_eq : WithLp.toLp 2 (fun i ↦ z₀.ofLp (finSumFinEquiv (Sum.inl i))) = x₀ := by
        ext i; simp [z₀]
      have hy_eq : WithLp.toLp 2 (fun j ↦ z₀.ofLp (finSumFinEquiv (Sum.inr j))) =
          (0 : EuclideanSpace ℝ (Fin k')) := by
        ext j; simp [z₀]
      rw [hx_eq, hy_eq, hx₀_norm, norm_zero] at hz₀_sq
      rw [hx_eq, hy_eq, hx₀_Ax, map_zero, norm_zero] at hMz₀_sq
      have hz₀_norm : ‖z₀‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
      have hMz₀ : ‖M.toEuclideanLin z₀‖ = A.minSingularValue :=
        (sq_eq_sq₀ (norm_nonneg _) A.minSingularValue_nonneg).mp (by linarith)
      have hle_z₀ := M.minSingularValue_mul_norm_le z₀
      rwa [hz₀_norm, mul_one, hMz₀] at hle_z₀
    · obtain ⟨z, hz_norm, hMz⟩ := exists_unit_norm_eq_minSingularValue (by omega) M
      obtain ⟨hz_sq, hMz_sq⟩ := hnorm_split z
      set x : EuclideanSpace ℝ (Fin m) :=
        WithLp.toLp 2 (fun i ↦ z.ofLp (finSumFinEquiv (Sum.inl i)))
      set y : EuclideanSpace ℝ (Fin k') :=
        WithLp.toLp 2 (fun j ↦ z.ofLp (finSumFinEquiv (Sum.inr j)))
      have hAx_ge := A.sq_minSingularValue_mul_norm_sq_le x
      have hBy_ge : A.minSingularValue ^ 2 * ‖y‖ ^ 2 ≤ ‖B.toEuclideanLin y‖ ^ 2 := by
        cases k' with
        | zero =>
          have hy0 : y = 0 := Subsingleton.elim _ _
          simp [hy0]
        | succ _ =>
          exact (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ A.minSingularValue_nonneg hle 2) (sq_nonneg ‖y‖)).trans
            (B.sq_minSingularValue_mul_norm_sq_le y)
      have hsq : A.minSingularValue ^ 2 ≤ M.minSingularValue ^ 2 := by
        calc A.minSingularValue ^ 2
            = A.minSingularValue ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
                rw [← hz_sq, hz_norm, one_pow, mul_one]
          _ = A.minSingularValue ^ 2 * ‖x‖ ^ 2 + A.minSingularValue ^ 2 * ‖y‖ ^ 2 := by ring
          _ ≤ ‖A.toEuclideanLin x‖ ^ 2 + ‖B.toEuclideanLin y‖ ^ 2 := add_le_add hAx_ge hBy_ge
          _ = M.minSingularValue ^ 2 := by rw [← hMz_sq, hMz]
      exact (sq_le_sq₀ A.minSingularValue_nonneg M.minSingularValue_nonneg).mp hsq
  rw [signedMinSingularValue_def, signedMinSingularValue_def, hsgn, hmsv]

private theorem signedMinSingularValue_reindex_self {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (A : Matrix (Fin n₁) (Fin n₁) ℝ) :
    signedMinSingularValue (A.reindex e e) = signedMinSingularValue A := by
  cases n₁ with
  | zero =>
    have hn₂ : n₂ = 0 := by simpa using Fintype.card_eq.mpr ⟨e.symm⟩
    subst hn₂
    simp
  | succ m =>
    have hdet : (A.reindex e e).det = A.det := Matrix.det_reindex_self e A
    have hnorm (z : EuclideanSpace ℝ (Fin n₂)) :
        let x : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun i ↦ z.ofLp (e i))
        ‖z‖ = ‖x‖ ∧ ‖(A.reindex e e).toEuclideanLin z‖ = ‖A.toEuclideanLin x‖ := by
      intro x
      have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        rw [← e.sum_comp]
      have hAz : ‖(A.reindex e e).toEuclideanLin z‖ ^ 2 = ‖A.toEuclideanLin x‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
        rw [toEuclideanLin_coord, toEuclideanLin_coord, ← e.sum_comp]
        simp [x]
      exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hz,
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hAz⟩
    have hn₂_pos : 1 ≤ n₂ := by
      have hc : m + 1 = n₂ := by simpa using Fintype.card_eq.mpr ⟨e⟩
      omega
    have hmsv : (A.reindex e e).minSingularValue = A.minSingularValue := by
      refine le_antisymm ?_ ?_
      · obtain ⟨x, hx_norm, hAx⟩ := exists_unit_norm_eq_minSingularValue (Nat.succ_pos m) A
        let z : EuclideanSpace ℝ (Fin n₂) := WithLp.toLp 2 (fun j ↦ x.ofLp (e.symm j))
        obtain ⟨hz_eq, hAz_eq⟩ := hnorm z
        have hx' : WithLp.toLp 2 (fun i ↦ z.ofLp (e i)) = x := by ext i; simp [z]
        rw [hx', hx_norm] at hz_eq
        rw [hx', hAx] at hAz_eq
        have hle := (A.reindex e e).minSingularValue_mul_norm_le z
        rwa [hz_eq, mul_one, hAz_eq] at hle
      · obtain ⟨z, hz_norm, hAz⟩ := exists_unit_norm_eq_minSingularValue hn₂_pos (A.reindex e e)
        obtain ⟨hz_eq, hAz_eq⟩ := hnorm z
        have hle := A.minSingularValue_mul_norm_le (WithLp.toLp 2 (fun i ↦ z.ofLp (e i)))
        rwa [← hz_eq, hz_norm, mul_one, ← hAz_eq, hAz] at hle
    rw [signedMinSingularValue_def, signedMinSingularValue_def, hdet, hmsv]

/-- Exact cutoff stabilization `quasiChi ... (N + 1) = quasiChi ... N` at zero amplitude
(`g = 1`, `b = 1 + τ`) once `N + 1 > k + 1` (and `τ (N + 1) > τ k + 1` for `τ > 0`) and the two
newly appended high-frequency diagonal entries dominate `minSingularValue` at cutoff `N`. -/
theorem quasiChi_zero_amp_succ_eq {σ σ₁ ρ : ℝ} {k τ : ℝ}
    (d : PeriodicCoeffStrip (0 : AnalyticTorusFn σ) (1 + τ)) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁)
    (hρ_σ₁ : ρ < σ₁) {N : ℕ} (hk : 0 < k) (hN : k + 1 < (N + 1 : ℝ)) (hτ : 0 ≤ τ)
    (hτN : 0 < τ → τ * k + 1 < τ * (N + 1 : ℝ))
    (hle_pos : (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k 1 τ N).minSingularValue ≤
      |(1 - τ * |(N + 1 : ℝ) + k|) * (1 - |(N + 1 : ℝ) + k|)|)
    (hle_neg : (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k 1 τ N).minSingularValue ≤
      |(1 - τ * |-(N + 1 : ℝ) + k|) * (1 - |-(N + 1 : ℝ) + k|)|) :
    quasiChi d hρ_pos hρ_lt hρ_σ₁ k 1 τ (N + 1) =
      quasiChi d hρ_pos hρ_lt hρ_σ₁ k 1 τ N := by
  set d₁ : ℝ := (1 - τ * |(N + 1 : ℝ) + k|) * (1 - |(N + 1 : ℝ) + k|)
  set d₂ : ℝ := (1 - τ * |-(N + 1 : ℝ) + k|) * (1 - |-(N + 1 : ℝ) + k|)
  let A := quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k 1 τ N
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d₁, d₂]
  have hB_det : 0 < B.det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact zero_amp_tail_prod_pos hk hN hτ hτN
  have hB_msv : A.minSingularValue ≤ B.minSingularValue := by
    by_cases h12 : |d₂| ≤ |d₁|
    · have hmin : ∀ i : Fin 2, |(![d₁, d₂] : Fin 2 → ℝ) (Fin.last 1)| ≤
          |(![d₁, d₂] : Fin 2 → ℝ) i| := by
        intro i; fin_cases i <;> [exact h12; exact le_rfl]
      have hB_eq : B.minSingularValue = |d₂| :=
        minSingularValue_eq_abs_last_of_signedSVD (one_mem _) (one_mem _) (by simp [B]) hmin
      rwa [hB_eq]
    · have h21 : |d₁| ≤ |d₂| := le_of_not_ge h12
      let P : Matrix (Fin 2) (Fin 2) ℝ := Equiv.Perm.permMatrix ℝ (Equiv.swap 0 1)
      have hP : P ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
        Matrix.permMatrix_mem_orthogonalGroup ℝ (Equiv.swap 0 1)
      have hB_swap : B = P * Matrix.diagonal ![d₂, d₁] * Pᵀ := by
        refine Matrix.ext_of_mulVec_single fun j ↦ ?_
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec]
        ext i
        fin_cases i <;> fin_cases j <;> simp [B, Matrix.mulVec_diagonal]
      have hmin : ∀ i : Fin 2, |(![d₂, d₁] : Fin 2 → ℝ) (Fin.last 1)| ≤
          |(![d₂, d₁] : Fin 2 → ℝ) i| := by
        intro i; fin_cases i <;> [exact h21; exact le_rfl]
      have hB_eq : B.minSingularValue = |d₁| :=
        minSingularValue_eq_abs_last_of_signedSVD hP hP hB_swap hmin
      rwa [hB_eq]
  have hcast : (2 * N + 1) + 2 = 2 * (N + 1) + 1 := by omega
  let e : Fin ((2 * N + 1) + 2) ≃ Fin (2 * (N + 1) + 1) := finCongr hcast
  have hmat : quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k 1 τ (N + 1) =
      ((Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv).reindex e e := by
    simp only [A, B, quasiBifMatrix_zero_amp_eq_diagonal, Matrix.fromBlocks_diagonal,
      Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
    congr 1
    funext r
    simp only [Function.comp_apply]
    rcases hsr : finSumFinEquiv.symm (e.symm r) with ir | jr
    · have hr_eq := congrArg finSumFinEquiv hsr
      simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at hr_eq
      have hr_val : r.1 = ir.1 := by
        have h := congrArg Fin.val hr_eq
        simpa only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd] using h
      simp [hr_val]
    · have hr_eq := congrArg finSumFinEquiv hsr
      simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right] at hr_eq
      have hr_val : r.1 = (2 * N + 1) + jr.1 := by
        have h := congrArg Fin.val hr_eq
        simpa only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd] using h
      fin_cases jr
      · dsimp at hr_val
        have hzig : zigzagMode r.1 = ((N + 1 : ℕ) : ℤ) := by
          rw [hr_val, zigzagMode_two_mul_add_one]
          push_cast; ring
        rw [hzig]
        push_cast
        simpa [d₁] using zero_amp_dispersion_factor τ ((N + 1 : ℝ) + k)
      · dsimp at hr_val
        have hzig : zigzagMode r.1 = -((N + 1 : ℕ) : ℤ) := by
          rw [hr_val, show (2 * N + 1) + 1 = 2 * N + 2 by omega,
            zigzagMode_two_mul_add_two]
          push_cast; ring
        rw [hzig]
        push_cast
        simpa [d₂] using zero_amp_dispersion_factor τ (-(N + 1 : ℝ) + k)
  rw [quasiChi_def, quasiChi_def, hmat, signedMinSingularValue_reindex_self]
  exact signedMinSingularValue_fromBlocks_eq (Nat.succ_pos (2 * N)) A B hB_det hB_msv

/-- Exact characterization of the zeros of `quasiChi` on the zero-amplitude branch (`η = 0`,
`g = 1`, `b = 1 + τ`, `k = 1 / √2`, `τ > 1 / 2`) for every cutoff `N ≥ 2`: `quasiChi` vanishes
if and only if `τ` belongs to the four critical Wilton/quasi-periodic coexistence values
`{1 / (1 - k), 1 / k, 1 / (2 - k), 1 / (1 + k)}`. -/
theorem quasiChi_zero_amp_eq_zero_iff_criticalSurfaceTension {σ σ₁ ρ τ : ℝ}
    (d : PeriodicCoeffStrip (0 : AnalyticTorusFn σ) (1 + τ)) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁)
    (hρ_σ₁ : ρ < σ₁) (hτ : 1 / 2 < τ) {N : ℕ} (hN : 2 ≤ N) :
    quasiChi d hρ_pos hρ_lt hρ_σ₁ (1 / Real.sqrt 2) 1 τ N = 0 ↔
      τ ∈ ({1 / (1 - 1 / Real.sqrt 2), 1 / (1 / Real.sqrt 2),
        1 / (2 - 1 / Real.sqrt 2), 1 / (1 + 1 / Real.sqrt 2)} : Set ℝ) := by
  set k : ℝ := 1 / Real.sqrt 2
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hk_pos : 0 < k := by positivity
  have hk_lt_one : k < 1 := by
    rw [show k = 1 / Real.sqrt 2 from rfl, div_lt_one hsqrt_pos]
    nlinarith
  have hk_irr : Irrational k := irrational_inv_sqrt_two
  have hne_one (m : ℤ) : 1 - |(m : ℝ) + k| ≠ 0 := by
    intro h0
    have habs : |(m : ℝ) + k| = 1 := by linarith
    rcases abs_cases ((m : ℝ) + k) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact hk_irr.ne_int (1 - m) (by push_cast; linarith)
    · exact hk_irr.ne_int (-1 - m) (by push_cast; linarith)
  have hne_zero (m : ℤ) : |(m : ℝ) + k| ≠ 0 := by
    rw [ne_eq, abs_eq_zero]
    intro h0
    exact hk_irr.ne_int (-m) (by push_cast; linarith)
  rw [quasiChi_eq_zero_iff_det_eq_zero, quasiBifMatrix_zero_amp_eq_diagonal, Matrix.det_diagonal,
    Finset.prod_eq_zero_iff]
  have hcrit := criticalSurfaceTension_iff τ
  have hk_inv : (Real.sqrt 2)⁻¹ = k := by simp [k]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, one_div, hk_inv] at hcrit ⊢
  rw [← hcrit]
  constructor
  · rintro ⟨r, _, hr0⟩
    rw [zero_amp_dispersion_factor] at hr0
    have hτ_abs : 1 - τ * |(zigzagMode r.1 : ℝ) + k| = 0 :=
      (mul_eq_zero.mp hr0).resolve_right (hne_one (zigzagMode r.1))
    set m : ℤ := zigzagMode r.1
    set ω : ℝ := |(m : ℝ) + k|
    have hω_pos : 0 < ω := lt_of_le_of_ne (abs_nonneg _) (hne_zero m).symm
    have hτω : τ * ω = 1 := by linarith
    refine ⟨by linarith, ?_⟩
    rcases lt_or_gt_of_ne (abs_pos.mp hω_pos) with hneg | hpos
    · have hω_eq : ω = ((-m : ℤ) : ℝ) + k * ((-1 : ℤ) : ℝ) := by
        simp [ω, abs_of_neg hneg]; ring
      refine ⟨-m, -1, Real.sqrt (1 + τ), Or.inr rfl, hω_eq ▸ hω_pos, ?_, ?_⟩
      · rw [satisfiesDispersionRel_iff, Real.sq_sqrt (by linarith)]; ring
      · rw [satisfiesDispersionRel_iff, Real.sq_sqrt (by linarith), ← hω_eq]
        field_simp [hω_pos.ne']
        linarith
    · have hω_eq : ω = (m : ℤ) + k * ((1 : ℤ) : ℝ) := by simp [ω, abs_of_pos hpos]
      refine ⟨m, 1, Real.sqrt (1 + τ), Or.inl rfl, hω_eq ▸ hω_pos, ?_, ?_⟩
      · rw [satisfiesDispersionRel_iff, Real.sq_sqrt (by linarith)]; ring
      · rw [satisfiesDispersionRel_iff, Real.sq_sqrt (by linarith), ← hω_eq]
        field_simp [hω_pos.ne']
        linarith
  · intro h_ex
    have hcases := hcrit.mp h_ex
    have hwit (m : ℤ) (hm : |m| ≤ (N : ℤ)) (hω : 1 - τ * |(m : ℝ) + k| = 0) :
        ∃ r ∈ (Finset.univ : Finset (Fin (2 * N + 1))),
          -(1 + τ) * |(zigzagMode r.1 : ℝ) + k| + 1 + τ * ((zigzagMode r.1 : ℝ) + k) ^ 2 = 0 := by
      let r : Fin (2 * N + 1) := (zigzagModeEquiv N).symm ⟨m, hm⟩
      have hrm : zigzagMode r.1 = m :=
        congrArg Subtype.val ((zigzagModeEquiv N).apply_symm_apply ⟨m, hm⟩)
      refine ⟨r, Finset.mem_univ r, ?_⟩
      rw [hrm, zero_amp_dispersion_factor, hω, zero_mul]
    rcases hcases with h | h | h | h
    · refine hwit (-1) (by rw [abs_le]; omega) ?_
      have habs : |((-1 : ℤ) : ℝ) + k| = 1 - k := by
        rw [Int.cast_neg, Int.cast_one, abs_of_neg (by linarith)]; ring
      have h1k : 1 - k ≠ 0 := by linarith
      rw [habs, h, inv_mul_cancel₀ h1k, sub_self]
    · refine hwit 0 (by rw [abs_le]; omega) ?_
      have habs : |((0 : ℤ) : ℝ) + k| = k := by simp [abs_of_pos hk_pos]
      have hk_ne : k ≠ 0 := hk_pos.ne'
      rw [habs, h, inv_mul_cancel₀ hk_ne, sub_self]
    · refine hwit (-2) (by rw [abs_le]; omega) ?_
      have habs : |((-2 : ℤ) : ℝ) + k| = 2 - k := by
        rw [Int.cast_neg, Int.cast_ofNat, abs_of_neg (by linarith)]; ring
      have h2k : 2 - k ≠ 0 := by linarith
      rw [habs, h, inv_mul_cancel₀ h2k, sub_self]
    · refine hwit 1 (by rw [abs_le]; omega) ?_
      have habs : |((1 : ℤ) : ℝ) + k| = 1 + k := by
        rw [Int.cast_one, abs_of_pos (by linarith)]
      have h1k : 1 + k ≠ 0 := by linarith
      rw [habs, h, inv_mul_cancel₀ h1k, sub_self]

end Papers.arxiv_2208_05954
