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

public import Papers.arxiv_2208_05954.QuasiPeriodicBifurcation

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exponential Basis Rescaling of the Quasi-Periodic Galerkin Jacobian

This module formalizes the orthonormal trigonometric basis and exponential matrix-rescaling
analysis from Remark `rmk:J:unweighted` in Section 3.2 of Wilkening and Zhao
(`arXiv:2208.05954v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* The orthonormal cosine basis `\{2^{-1/2} e^{-\sigma(|l_1|+1)} \varphi_{l_1, 1}\}_{l_1 \in
  \mathbb{Z}}` on `\mathcal{X}_\sigma^{(1)}`;
* Exact orthonormal-basis matrix element of `D_q \mathcal{R}[q^{\mathrm{per}}]` from
  `\mathcal{X}_{\sigma_1}^{(1)}` to `\mathcal{X}_\rho^{(1)}` and its relation to the rescaled
  matrix `D_\rho \mathcal{J}^{\mathrm{qua}} D_{-\sigma_1}` (explicitly documenting the uniform
  positive factor `e^{\rho - \sigma_1}`);
* Exact null-vector correspondence `v_j \mapsto C e^{\sigma_1 |j|} v_j`, determinant scaling,
  determinant-sign and singularity invariance, high-frequency compression
  `e^{(\rho - \sigma_1) n} \to 0`, and the `\sigma, \rho \to 0^+` limit.

## Main declarations

* `Papers.arxiv_2208_05954.orthonormalVarphiSlice`,
  `Papers.arxiv_2208_05954.orthonormalVarphiSlice_mem_evenQuasiSliceSubspace`,
  `Papers.arxiv_2208_05954.inner_orthonormalVarphiSlice`,
  `Papers.arxiv_2208_05954.orthonormal_orthonormalVarphiSlice`,
  `Papers.arxiv_2208_05954.inner_orthonormalVarphiSlice_linResidualCLM`:
  orthonormal slice basis and exact weighted matrix element.
* `Papers.arxiv_2208_05954.expWeightDiag`,
  `Papers.arxiv_2208_05954.rescaledQuasiBifMatrix`,
  `Papers.arxiv_2208_05954.onb_matrix_entry_eq_exp_sub_mul_rescaled`,
  `Papers.arxiv_2208_05954.rescaledQuasiBifMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2208_05954.det_rescaledQuasiBifMatrix`,
  `Papers.arxiv_2208_05954.sign_det_rescaledQuasiBifMatrix`,
  `Papers.arxiv_2208_05954.sign_det_exp_smul_rescaledQuasiBifMatrix`,
  `Papers.arxiv_2208_05954.det_rescaledQuasiBifMatrix_eq_zero_iff`,
  `Papers.arxiv_2208_05954.tendsto_rescaledWeight_high_freq`,
  `Papers.arxiv_2208_05954.tendsto_rescaledWeight_zero`:
  rescaled Galerkin matrix, null-vector/determinant invariants, and asymptotic limits.

## Source correspondence

* `bifurcation.tex` lines 2091–2138, `rmk:J:unweighted`: `orthonormalVarphiSlice`,
  `orthonormal_orthonormalVarphiSlice`, `inner_orthonormalVarphiSlice_linResidualCLM`,
  `expWeightDiag`, `rescaledQuasiBifMatrix`, `onb_matrix_entry_eq_exp_sub_mul_rescaled`,
  `rescaledQuasiBifMatrix_mulVec_eq_zero_iff`, `det_rescaledQuasiBifMatrix`,
  `sign_det_rescaledQuasiBifMatrix`, `sign_det_exp_smul_rescaledQuasiBifMatrix`,
  `det_rescaledQuasiBifMatrix_eq_zero_iff`, `tendsto_rescaledWeight_high_freq`,
  `tendsto_rescaledWeight_zero`.

## Formalization Notes

None.
-/

public section

open Complex Matrix
open scoped ComplexInnerProductSpace InnerProductSpace Real

namespace Papers.arxiv_2208_05954

/-! ### Orthonormal Basis on `\mathcal{X}_\sigma^{(1)}` and Matrix Rescaling (`rmk:J:unweighted`) -/

/-- Normalized cosine basis element `2^{-1/2} e^{-\sigma (|l_1| + 1)} \varphi_{l_1, 1}` on the
even `l_2 = 1` quasi-periodic slice `\mathcal{X}_\sigma^{(1)}`. -/
noncomputable def orthonormalVarphiSlice (σ : ℝ) (l₁ : ℤ) : AnalyticTorusFn σ :=
  (((Real.sqrt 2)⁻¹ * Real.exp (-σ * (|(l₁ : ℝ)| + 1)) : ℝ) : ℂ) • varphiMode σ (l₁, 1)

/-- Definitional expansion of `orthonormalVarphiSlice`. -/
theorem orthonormalVarphiSlice_def (σ : ℝ) (l₁ : ℤ) :
    orthonormalVarphiSlice σ l₁ =
      (((Real.sqrt 2)⁻¹ * Real.exp (-σ * (|(l₁ : ℝ)| + 1)) : ℝ) : ℂ) •
        varphiMode σ (l₁, 1) := by
  rw [orthonormalVarphiSlice]

/-- Fourier coefficients of `orthonormalVarphiSlice`. -/
@[simp] theorem coeff_orthonormalVarphiSlice (σ : ℝ) (l₁ : ℤ) (j : ℤ × ℤ) :
    (orthonormalVarphiSlice σ l₁).coeff j =
      (((Real.sqrt 2)⁻¹ * Real.exp (-σ * (|(l₁ : ℝ)| + 1)) : ℝ) : ℂ) *
        ((if j = (l₁, 1) then 1 else 0) + (if j = (-l₁, -1) then 1 else 0)) := by
  have hne : (l₁, (1 : ℤ)) ≠ (0, 0) := by simp
  simp [orthonormalVarphiSlice_def, hne, Prod.neg_mk]

/-- Every `orthonormalVarphiSlice \sigma l_1` belongs to `\mathcal{X}_\sigma^{(1)}`. -/
theorem orthonormalVarphiSlice_mem_evenQuasiSliceSubspace (σ : ℝ) (l₁ : ℤ) :
    orthonormalVarphiSlice σ l₁ ∈ evenQuasiSliceSubspace σ 1 :=
  Submodule.smul_mem _ _ (varphiMode_mem_evenQuasiSliceSubspace σ l₁ zero_lt_one)

/-- Orthonormality relation for `{orthonormalVarphiSlice \sigma l_1}_{l_1 \in \mathbb{Z}}` in
`AnalyticTorusFn \sigma`. -/
theorem inner_orthonormalVarphiSlice (σ : ℝ) (j₁ l₁ : ℤ) :
    ⟪orthonormalVarphiSlice σ j₁, orthonormalVarphiSlice σ l₁⟫_ℂ =
      if j₁ = l₁ then 1 else 0 := by
  have hsum := AnalyticTorusFn.hasSum_inner_coeff
    (orthonormalVarphiSlice σ j₁) (orthonormalVarphiSlice σ l₁)
  by_cases hjl : j₁ = l₁
  · subst hjl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← hsum.tsum_eq]
    let S : Finset (ℤ × ℤ) := {(j₁, 1), (-j₁, -1)}
    have hpair : ((j₁, (1 : ℤ)) : ℤ × ℤ) ≠ (-j₁, -1) := fun h ↦ by
      have := (Prod.ext_iff.mp h).2; omega
    rw [tsum_eq_sum (s := S)]
    · rw [Finset.sum_pair hpair]
      have hneg1 : ((-j₁, (-1 : ℤ)) : ℤ × ℤ) ≠ (j₁, 1) := hpair.symm
      simp only [coeff_orthonormalVarphiSlice, hpair, hneg1, ↓reduceIte, add_zero, zero_add,
        mul_one, Complex.conj_ofReal, Int.cast_neg, Int.cast_one, abs_one, abs_neg]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hexp :
          Real.exp (-σ * (|(j₁ : ℝ)| + 1)) * Real.exp (-σ * (|(j₁ : ℝ)| + 1)) *
            Real.exp (2 * σ * (|(j₁ : ℝ)| + 1)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have hz : -σ * (|(j₁ : ℝ)| + 1) + -σ * (|(j₁ : ℝ)| + 1) + 2 * σ * (|(j₁ : ℝ)| + 1) =
            0 := by ring
        rw [hz, Real.exp_zero]
      exact_mod_cast
        calc ((Real.sqrt 2)⁻¹ * Real.exp (-σ * (|(j₁ : ℝ)| + 1))) *
                ((Real.sqrt 2)⁻¹ * Real.exp (-σ * (|(j₁ : ℝ)| + 1))) *
                Real.exp (2 * σ * (|(j₁ : ℝ)| + 1)) +
              ((Real.sqrt 2)⁻¹ * Real.exp (-σ * (|(j₁ : ℝ)| + 1))) *
                ((Real.sqrt 2)⁻¹ * Real.exp (-σ * (|(j₁ : ℝ)| + 1))) *
                Real.exp (2 * σ * (|(j₁ : ℝ)| + 1))
            = (2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹)) *
                (Real.exp (-σ * (|(j₁ : ℝ)| + 1)) * Real.exp (-σ * (|(j₁ : ℝ)| + 1)) *
                  Real.exp (2 * σ * (|(j₁ : ℝ)| + 1))) := by ring
          _ = (2 * (Real.sqrt 2 * Real.sqrt 2)⁻¹) * 1 := by rw [hexp, mul_inv]
          _ = 1 := by rw [hs2]; norm_num
    · intro m hm
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [hm.1, hm.2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjl]
    refine hsum.unique (hasSum_zero.congr_fun fun ⟨m₁, m₂⟩ ↦ ?_)
    have h1 : (m₁, m₂) ≠ (j₁, 1) ∨ (m₁, m₂) ≠ (l₁, 1) := by
      by_cases hm : (m₁, m₂) = (j₁, 1)
      · right; intro hm'; apply hjl; exact (Prod.ext_iff.mp (hm.symm.trans hm')).1
      · exact Or.inl hm
    have h2 : (m₁, m₂) ≠ (-j₁, -1) ∨ (m₁, m₂) ≠ (-l₁, -1) := by
      by_cases hm : (m₁, m₂) = (-j₁, -1)
      · right; intro hm'; apply hjl; exact neg_injective (Prod.ext_iff.mp (hm.symm.trans hm')).1
      · exact Or.inl hm
    by_cases hm2 : m₂ = 1
    · subst hm2
      have hne1 : (m₁, (1 : ℤ)) ≠ (-j₁, -1) := fun h ↦ by have := (Prod.ext_iff.mp h).2; omega
      have hne2 : (m₁, (1 : ℤ)) ≠ (-l₁, -1) := fun h ↦ by have := (Prod.ext_iff.mp h).2; omega
      rcases h1 with hne | hne
      · simp [hne, hne1]
      · simp [hne, hne2]
    · by_cases hm2' : m₂ = -1
      · subst hm2'
        have hne1 : (m₁, (-1 : ℤ)) ≠ (j₁, 1) := fun h ↦ by have := (Prod.ext_iff.mp h).2; omega
        have hne2 : (m₁, (-1 : ℤ)) ≠ (l₁, 1) := fun h ↦ by have := (Prod.ext_iff.mp h).2; omega
        rcases h2 with hne | hne
        · simp [hne, hne1]
        · simp [hne, hne2]
      · simp [Prod.ext_iff, hm2, hm2']

/-- `{orthonormalVarphiSlice \sigma l_1}_{l_1 \in \mathbb{Z}}` is an orthonormal family in
`AnalyticTorusFn \sigma` (`\mathcal{X}_\sigma^{(1)}`). -/
theorem orthonormal_orthonormalVarphiSlice (σ : ℝ) :
    Orthonormal ℂ (orthonormalVarphiSlice σ) :=
  orthonormal_iff_ite.mpr (inner_orthonormalVarphiSlice σ)

/-- Exact orthonormal-basis matrix element of `D_q \mathcal{R}[q^{\mathrm{per}}]` from
`\mathcal{X}_{\sigma_1}^{(1)}` to `\mathcal{X}_\rho^{(1)}` for real, even periodic waves `η`:
`⟪e^{(1)}_{\rho, j_1}, D_q \mathcal{R}(e^{(1)}_{\sigma_1, l_1}, 0, 0)⟫ =
e^{\rho - \sigma_1} e^{-\sigma_1 |l_1|} e^{\rho |j_1|} \hat{u}^{(l_1, 1)}_{j_1}`. -/
theorem inner_orthonormalVarphiSlice_linResidualCLM {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ}
    {b : ℝ} (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁)
    (hρ_σ₁ : ρ < σ₁) (k g τ : ℝ) (hσ : 0 < σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (j₁ l₁ : ℤ) :
    ⟪orthonormalVarphiSlice ρ j₁,
        linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (orthonormalVarphiSlice σ₁ l₁, 0, 0)⟫_ℂ =
      ((Real.exp (ρ - σ₁) * Real.exp (-σ₁ * |(l₁ : ℝ)|) *
        Real.exp (ρ * |(j₁ : ℝ)|) : ℝ) : ℂ) *
        blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ 1 j₁ := by
  let c₁ : ℝ := (Real.sqrt 2)⁻¹ * Real.exp (-σ₁ * (|(l₁ : ℝ)| + 1))
  let c₂ : ℝ := (Real.sqrt 2)⁻¹ * Real.exp (-ρ * (|(j₁ : ℝ)| + 1))
  let w : AnalyticTorusFn ρ :=
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (varphiMode σ₁ (l₁, 1), 0, 0)
  have hl0 : (l₁, (1 : ℤ)) ≠ (0, 0) := by simp
  have hw_split :
      w = blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ 1 +
        blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ (-l₁) (-1) := by
    have hsplit : (varphiMode σ₁ (l₁, 1), (0 : ℂ), (0 : ℂ)) =
        (AnalyticTorusFn.singleMode σ₁ (l₁, 1) 1, 0, 0) +
          (AnalyticTorusFn.singleMode σ₁ (-l₁, -1) 1, 0, 0) := by
      ext <;> simp [varphiMode_def, hl0]
    rw [show w = linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (varphiMode σ₁ (l₁, 1), 0, 0) from rfl,
      hsplit, map_add, blochModeFn_def, blochModeFn_def]
  have hw_pos : w.coeff (j₁, 1) = blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ 1 j₁ := by
    rw [hw_split, AnalyticTorusFn.coeff_add, ← blochModeUCoeff_def,
      blochModeFn_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ (-l₁) (-1) j₁ 1 (by decide),
      add_zero]
  have hw_neg : w.coeff (-j₁, -1) = blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ 1 j₁ := by
    rw [hw_split, AnalyticTorusFn.coeff_add,
      blochModeFn_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ 1 (-j₁) (-1) (by decide),
      zero_add, ← blochModeUCoeff_def,
      blochModeUCoeff_neg_eq d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven]
  have hq_smul : (orthonormalVarphiSlice σ₁ l₁, (0 : ℂ), (0 : ℂ)) =
      (c₁ : ℂ) • (varphiMode σ₁ (l₁, 1), (0 : ℂ), (0 : ℂ)) :=
    Prod.ext rfl (Prod.ext (by simp) (by simp))
  have hinner_base :
      ⟪varphiMode ρ (j₁, 1), w⟫_ℂ =
        ((2 * Real.exp (2 * ρ * (|(j₁ : ℝ)| + 1)) : ℝ) : ℂ) *
          blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ 1 j₁ := by
    have hsum := AnalyticTorusFn.hasSum_inner_coeff (varphiMode ρ (j₁, 1)) w
    let S : Finset (ℤ × ℤ) := {(j₁, 1), (-j₁, -1)}
    have hpair : ((j₁, (1 : ℤ)) : ℤ × ℤ) ≠ (-j₁, -1) := fun h ↦ by
      have := (Prod.ext_iff.mp h).2; omega
    have hj0 : (j₁, (1 : ℤ)) ≠ (0, 0) := by simp
    rw [← hsum.tsum_eq, tsum_eq_sum (s := S)]
    · rw [Finset.sum_pair hpair]
      have hneg1 : ((-j₁, (-1 : ℤ)) : ℤ × ℤ) ≠ (j₁, 1) := hpair.symm
      simp only [coeff_varphiMode, hj0, hpair, hneg1, Prod.neg_mk, ↓reduceIte, add_zero, zero_add,
        map_one, one_mul, hw_pos, hw_neg, Int.cast_neg, abs_neg, Int.cast_one, abs_one]
      push_cast; ring
    · intro m hm
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [coeff_varphiMode, hj0, Prod.neg_mk, hm.1, hm.2]
  rw [orthonormalVarphiSlice_def ρ j₁, hq_smul, map_smul, inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal]
  change (c₂ : ℂ) * ((c₁ : ℂ) * ⟪varphiMode ρ (j₁, 1), w⟫_ℂ) = _
  rw [hinner_base]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hscalar : c₂ * c₁ * (2 * Real.exp (2 * ρ * (|(j₁ : ℝ)| + 1))) =
      Real.exp (ρ - σ₁) * Real.exp (-σ₁ * |(l₁ : ℝ)|) * Real.exp (ρ * |(j₁ : ℝ)|) := by
    dsimp only [c₁, c₂]
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
      rw [← mul_inv, hs2, inv_mul_cancel₀ (by norm_num)]
    have hexp : Real.exp (-ρ * (|(j₁ : ℝ)| + 1)) * Real.exp (-σ₁ * (|(l₁ : ℝ)| + 1)) *
        Real.exp (2 * ρ * (|(j₁ : ℝ)| + 1)) =
        Real.exp (ρ - σ₁) * Real.exp (-σ₁ * |(l₁ : ℝ)|) * Real.exp (ρ * |(j₁ : ℝ)|) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc ((Real.sqrt 2)⁻¹ * Real.exp (-ρ * (|(j₁ : ℝ)| + 1))) *
          ((Real.sqrt 2)⁻¹ * Real.exp (-σ₁ * (|(l₁ : ℝ)| + 1))) *
          (2 * Real.exp (2 * ρ * (|(j₁ : ℝ)| + 1)))
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2) *
            (Real.exp (-ρ * (|(j₁ : ℝ)| + 1)) * Real.exp (-σ₁ * (|(l₁ : ℝ)| + 1)) *
              Real.exp (2 * ρ * (|(j₁ : ℝ)| + 1))) := by ring
      _ = Real.exp (ρ - σ₁) * Real.exp (-σ₁ * |(l₁ : ℝ)|) * Real.exp (ρ * |(j₁ : ℝ)|) := by
          rw [h2, one_mul, hexp]
  calc (c₂ : ℂ) * ((c₁ : ℂ) * (((2 * Real.exp (2 * ρ * (|(j₁ : ℝ)| + 1)) : ℝ) : ℂ) *
          blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ 1 j₁))
      = ((c₂ * c₁ * (2 * Real.exp (2 * ρ * (|(j₁ : ℝ)| + 1))) : ℝ) : ℂ) *
          blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ 1 j₁ := by push_cast; ring
    _ = _ := by rw [hscalar]

/-- Diagonal exponential weight matrix `\mathrm{diag}(e^{w |z_r|})_{r = 0}^{2N}` in `zigzagMode`
order. -/
noncomputable def expWeightDiag (w : ℝ) (N : ℕ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.diagonal fun r ↦ Real.exp (w * |(zigzagMode r.1 : ℝ)|)

/-- Definitional expansion of `expWeightDiag`. -/
theorem expWeightDiag_def (w : ℝ) (N : ℕ) :
    expWeightDiag w N = Matrix.diagonal fun r ↦ Real.exp (w * |(zigzagMode r.1 : ℝ)|) := by
  rw [expWeightDiag]

/-- Entrywise evaluation of `expWeightDiag`. -/
@[simp] theorem expWeightDiag_apply (w : ℝ) (N : ℕ) (r c : Fin (2 * N + 1)) :
    expWeightDiag w N r c = if r = c then Real.exp (w * |(zigzagMode r.1 : ℝ)|) else 0 := by
  rw [expWeightDiag_def, Matrix.diagonal_apply]

/-- Exponentially rescaled `(2N + 1) × (2N + 1)` Galerkin Jacobian matrix
`D_\rho \, \mathcal{J}^{\mathrm{qua}} \, D_{-\sigma_1}` with `(r, c)` entry
`e^{-\sigma_1 |l_1|} e^{\rho |j_1|} \mathrm{Re}\,\hat{u}^{(l_1, 1)}_{j_1}`. -/
noncomputable def rescaledQuasiBifMatrix {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  expWeightDiag ρ N * quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N * expWeightDiag (-σ₁) N

/-- Definitional expansion of `rescaledQuasiBifMatrix`. -/
theorem rescaledQuasiBifMatrix_def {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) :
    rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N =
      expWeightDiag ρ N * quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N *
        expWeightDiag (-σ₁) N := by
  rw [rescaledQuasiBifMatrix]

/-- Entrywise evaluation of `rescaledQuasiBifMatrix`. -/
@[simp] theorem rescaledQuasiBifMatrix_apply {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) (r c : Fin (2 * N + 1)) :
    rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N r c =
      Real.exp (-σ₁ * |(zigzagMode c.1 : ℝ)|) * Real.exp (ρ * |(zigzagMode r.1 : ℝ)|) *
        quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N r c := by
  rw [rescaledQuasiBifMatrix_def, expWeightDiag_def, expWeightDiag_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  ring

/-- Exact relation between the orthonormal-basis inner product on `\mathcal{X}_{\sigma_1}^{(1)}
\to \mathcal{X}_\rho^{(1)}` and `rescaledQuasiBifMatrix`, documenting the uniform positive scalar
factor `e^{\rho - \sigma_1}`. -/
theorem onb_matrix_entry_eq_exp_sub_mul_rescaled {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ}
    {b : ℝ} (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁)
    (hρ_σ₁ : ρ < σ₁) (k g τ : ℝ) (hσ : 0 < σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (N : ℕ) (r c : Fin (2 * N + 1)) :
    (⟪orthonormalVarphiSlice ρ (zigzagMode r.1),
        linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ
          (orthonormalVarphiSlice σ₁ (zigzagMode c.1), 0, 0)⟫_ℂ).re =
      Real.exp (ρ - σ₁) * rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N r c := by
  rw [inner_orthonormalVarphiSlice_linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven,
    Complex.re_ofReal_mul, ← quasiBifMatrix_apply d hρ_pos hρ_lt hρ_σ₁ k g τ N r c,
    rescaledQuasiBifMatrix_apply]
  ring

/-- Exact null-vector correspondence `v_j \mapsto C e^{\sigma_1 |j|} v_j` (`C \ne 0`) between
`quasiBifMatrix` and `rescaledQuasiBifMatrix`. -/
theorem rescaledQuasiBifMatrix_mulVec_eq_zero_iff {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ}
    {b : ℝ} (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁)
    (hρ_σ₁ : ρ < σ₁) (k g τ : ℝ) (N : ℕ) {C : ℝ} (hC : C ≠ 0)
    (v : Fin (2 * N + 1) → ℝ) :
    let w : Fin (2 * N + 1) → ℝ :=
      fun r ↦ C * Real.exp (σ₁ * |(zigzagMode r.1 : ℝ)|) * v r
    (rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).mulVec w = 0 ↔
      (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).mulVec v = 0 := by
  intro w
  have hrow (r : Fin (2 * N + 1)) :
      (rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).mulVec w r =
        (C * Real.exp (ρ * |(zigzagMode r.1 : ℝ)|)) *
          (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).mulVec v r := by
    simp only [Matrix.mulVec, dotProduct, rescaledQuasiBifMatrix_apply, w]
    calc ∑ c : Fin (2 * N + 1),
          (Real.exp (-σ₁ * |(zigzagMode c.1 : ℝ)|) * Real.exp (ρ * |(zigzagMode r.1 : ℝ)|) *
            quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N r c) *
            (C * Real.exp (σ₁ * |(zigzagMode c.1 : ℝ)|) * v c)
        = ∑ c : Fin (2 * N + 1),
            (C * Real.exp (ρ * |(zigzagMode r.1 : ℝ)|)) *
              (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N r c * v c) *
              (Real.exp (-σ₁ * |(zigzagMode c.1 : ℝ)|) *
                Real.exp (σ₁ * |(zigzagMode c.1 : ℝ)|)) :=
            Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ c : Fin (2 * N + 1),
            (C * Real.exp (ρ * |(zigzagMode r.1 : ℝ)|)) *
              (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N r c * v c) :=
            Finset.sum_congr rfl fun c _ ↦ by
              rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      _ = (C * Real.exp (ρ * |(zigzagMode r.1 : ℝ)|)) *
            ∑ c : Fin (2 * N + 1),
              quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N r c * v c := by
            rw [← Finset.mul_sum]
  simp only [funext_iff, Pi.zero_apply, hrow]
  refine forall_congr' fun r ↦ ?_
  exact mul_eq_zero_iff_left (mul_ne_zero hC (Real.exp_pos _).ne')

/-- Exact determinant identity relating `rescaledQuasiBifMatrix` and `quasiBifMatrix`. -/
theorem det_rescaledQuasiBifMatrix {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) :
    (rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).det =
      (∏ r : Fin (2 * N + 1), Real.exp ((ρ - σ₁) * |(zigzagMode r.1 : ℝ)|)) *
        (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).det := by
  rw [rescaledQuasiBifMatrix_def, Matrix.det_mul, Matrix.det_mul, expWeightDiag_def,
    expWeightDiag_def, Matrix.det_diagonal, Matrix.det_diagonal, mul_right_comm,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← Real.exp_add]; congr 1; ring

/-- Determinant-sign invariance under exponential rescaling:
`sgn(det rescaledQuasiBifMatrix) = sgn(det quasiBifMatrix)`. -/
theorem sign_det_rescaledQuasiBifMatrix {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) :
    Real.sign (rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).det =
      Real.sign (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).det := by
  rw [det_rescaledQuasiBifMatrix]
  have hpos : 0 < ∏ r : Fin (2 * N + 1), Real.exp ((ρ - σ₁) * |(zigzagMode r.1 : ℝ)|) :=
    Finset.prod_pos fun r _ ↦ Real.exp_pos _
  rcases lt_trichotomy (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).det 0 with h | h | h
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hpos h), Real.sign_of_neg h]
  · rw [h, mul_zero, Real.sign_zero]
  · rw [Real.sign_of_pos (mul_pos hpos h), Real.sign_of_pos h]

/-- Determinant-sign invariance including the uniform positive scalar factor `e^{\rho - \sigma_1}`
from the exact orthonormal-basis representation. -/
theorem sign_det_exp_smul_rescaledQuasiBifMatrix {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) :
    Real.sign (Real.exp (ρ - σ₁) • rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).det =
      Real.sign (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).det := by
  rw [Matrix.det_smul]
  have hpos : 0 < Real.exp (ρ - σ₁) ^ Fintype.card (Fin (2 * N + 1)) :=
    pow_pos (Real.exp_pos _) _
  rcases lt_trichotomy (rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).det 0 with h | h | h
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hpos h),
      ← sign_det_rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N, Real.sign_of_neg h]
  · rw [h, mul_zero, Real.sign_zero,
      ← sign_det_rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N, h, Real.sign_zero]
  · rw [Real.sign_of_pos (mul_pos hpos h),
      ← sign_det_rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N, Real.sign_of_pos h]

/-- Bifurcation-zero equivalence: `rescaledQuasiBifMatrix` is singular if and only if
`quasiBifMatrix` is singular. -/
theorem det_rescaledQuasiBifMatrix_eq_zero_iff {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (N : ℕ) :
    (rescaledQuasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).det = 0 ↔
      (quasiBifMatrix d hρ_pos hρ_lt hρ_σ₁ k g τ N).det = 0 := by
  rw [det_rescaledQuasiBifMatrix]
  exact mul_eq_zero_iff_left (Finset.prod_pos fun r _ ↦ Real.exp_pos _).ne'

/-- High-frequency compression in Remark `rmk:J:unweighted`: when `\rho < \sigma_1`, the diagonal
rescaling factor `e^{-\sigma_1 n} e^{\rho n} = e^{(\rho - \sigma_1) n}` tends to `0` as
`n \to \infty`. -/
theorem tendsto_rescaledWeight_high_freq {ρ σ₁ : ℝ} (h : ρ < σ₁) :
    Filter.Tendsto (fun n : ℕ ↦ Real.exp (-σ₁ * (n : ℝ)) * Real.exp (ρ * (n : ℝ)))
      Filter.atTop (nhds 0) := by
  have heq : (fun n : ℕ ↦ Real.exp (-σ₁ * (n : ℝ)) * Real.exp (ρ * (n : ℝ))) =
      fun n : ℕ ↦ (Real.exp (-(σ₁ - ρ))) ^ n := by
    funext n
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1; ring
  rw [heq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sub_pos.mpr h)))

/-- Zero-radius limit in Remark `rmk:J:unweighted`: for fixed `(j_1, l_1)`,
`e^{-\sigma |l_1|} e^{\rho |j_1|} \to 1` as `(\sigma, \rho) \to (0, 0)`. -/
theorem tendsto_rescaledWeight_zero (j₁ l₁ : ℤ) :
    Filter.Tendsto
      (fun p : ℝ × ℝ ↦ Real.exp (-p.1 * |(l₁ : ℝ)|) * Real.exp (p.2 * |(j₁ : ℝ)|))
      (nhds (0, 0)) (nhds 1) := by
  have hcont : Continuous fun p : ℝ × ℝ ↦
      Real.exp (-p.1 * |(l₁ : ℝ)|) * Real.exp (p.2 * |(j₁ : ℝ)|) := by
    fun_prop
  simpa using hcont.tendsto (0, 0)

end Papers.arxiv_2208_05954
