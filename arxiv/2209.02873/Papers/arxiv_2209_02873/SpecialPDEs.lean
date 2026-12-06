module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v1),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2209_02873.Defs

import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
import Papers.arxiv_2209_02873.SchemeMatrixEquiv

/-!
# Constant-Coefficient and Numerical Benchmark PDE Instantiations

Concrete `CompactConvDiffPDE` instances for the constant-coefficient convection–diffusion problem
(`a(z) = b(z) = c > 0`) from Section 3 and the variable-coefficient
benchmark problem (`a(z) = z + 1`, `b(z) = (z + 1)^2` on `[0, 1]`) from Section 5, together with
exact coefficient formulas, tridiagonal matrices, and
strict row diagonal dominance / invertibility results.

## Main declarations

* `Papers.arxiv_2209_02873.constCoeffPDE`, `Papers.arxiv_2209_02873.constCoeffPDE_dz`,
  `Papers.arxiv_2209_02873.constCoeffPDE_gammaCoeff`,
  `Papers.arxiv_2209_02873.constCoeffPDE_zetaCoeff`,
  `Papers.arxiv_2209_02873.constCoeffPDE_alphaCoeff`.
* `Papers.arxiv_2209_02873.constC1`, `Papers.arxiv_2209_02873.constC2`,
  `Papers.arxiv_2209_02873.constC3`, `Papers.arxiv_2209_02873.constY1`,
  `Papers.arxiv_2209_02873.constY2`, `Papers.arxiv_2209_02873.constY3`.
* `Papers.arxiv_2209_02873.constCompactMatX`,
  `Papers.arxiv_2209_02873.constCompactMatY`,
  `Papers.arxiv_2209_02873.constCompactMatW`,
  `Papers.arxiv_2209_02873.constCompactMatYTilde`,
  `Papers.arxiv_2209_02873.constCompactMatWTilde`,
  `Papers.arxiv_2209_02873.constCompactMatX_isStrictlyRowDiagDominant`.
* `Papers.arxiv_2209_02873.paperBenchmarkPDE`,
  `Papers.arxiv_2209_02873.paperBenchmarkPDE_dz`,
  `Papers.arxiv_2209_02873.paperBenchmarkPDE_gridPoint`,
  `Papers.arxiv_2209_02873.paperBenchmarkPDE_gammaCoeff`,
  `Papers.arxiv_2209_02873.paperBenchmarkPDE_compactMatX_isStrictlyRowDiagDominant`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`):
  Section 3 (Eqs. (39)–(43), Remark 9, lines 503–505)
  and Section 5 (`a(z) = z + 1`, `b(z) = (z + 1)^2` on `[0, 1]`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_02873

open scoped Matrix

/-! ### 1. Constant-coefficient and benchmark PDE instantiations -/

/-- Constant-coefficient convection–diffusion PDE `a(z) = c`, `b(z) = c` (`c > 0`) on
`[zLeft, zRight]`. -/
noncomputable def constCoeffPDE (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ) (hz : zLeft < zRight) :
    CompactConvDiffPDE where
  a := fun _ ↦ c
  b := fun _ ↦ c
  zLeft := zLeft
  zRight := zRight
  eps := c / 2
  hz := hz
  heps := half_pos hc
  hb_pos := fun _ _ ↦ half_lt_self hc
  ha_c2 := contDiffOn_const
  hb_c2 := contDiffOn_const

/-- Spatial step `dz` for `constCoeffPDE c hc zLeft zRight hz`. -/
theorem constCoeffPDE_dz (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ) (hz : zLeft < zRight)
    (N : ℕ) : (constCoeffPDE c hc zLeft zRight hz).dz N = (zRight - zLeft) / N := by
  rw [CompactConvDiffPDE.dz_def]; rfl

/-- For `constCoeffPDE c hc zLeft zRight hz`, `γ_i = 1` at every grid index `i`. -/
theorem constCoeffPDE_gammaCoeff (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N i : ℕ) :
    (constCoeffPDE c hc zLeft zRight hz).gammaCoeff N i = 1 := by
  rw [CompactConvDiffPDE.gammaCoeff_def]; simp [constCoeffPDE, hc.ne']

/-- For `constCoeffPDE c hc zLeft zRight hz`, `ζ_i = c` at every grid index `i`. -/
theorem constCoeffPDE_zetaCoeff (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N i : ℕ) :
    (constCoeffPDE c hc zLeft zRight hz).zetaCoeff N i = c := by
  rw [CompactConvDiffPDE.zetaCoeff_def]
  simp only [constCoeffPDE, centralDiff1_const, centralDiff2_const]; ring

/-- For `constCoeffPDE c hc zLeft zRight hz`, `α_i = c * (1 + δz ^ 2 / 12)`. -/
theorem constCoeffPDE_alphaCoeff (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N i : ℕ) :
    (constCoeffPDE c hc zLeft zRight hz).alphaCoeff N i =
      c * (1 + (constCoeffPDE c hc zLeft zRight hz).dz N ^ 2 / 12) := by
  rw [CompactConvDiffPDE.alphaCoeff_def]
  simp only [constCoeffPDE, centralDiff1_const, centralDiff2_const]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp; ring

/-- Constant-coefficient subdiagonal entry `c₁ = (2 + δz) / (24 * δv)` of `X₁`. -/
noncomputable def constC1 (dz dv : ℝ) : ℝ := (2 + dz) / (24 * dv)
theorem constC1_def (dz dv : ℝ) : constC1 dz dv = (2 + dz) / (24 * dv) := by rfl

/-- Constant-coefficient diagonal entry `c₂ = 5 / (6 * δv)` of `X₁`. -/
noncomputable def constC2 (dv : ℝ) : ℝ := 5 / (6 * dv)
theorem constC2_def (dv : ℝ) : constC2 dv = 5 / (6 * dv) := by rfl

/-- Constant-coefficient superdiagonal entry `c₃ = (2 - δz) / (24 * δv)` of `X₁`. -/
noncomputable def constC3 (dz dv : ℝ) : ℝ := (2 - dz) / (24 * dv)
theorem constC3_def (dz dv : ℝ) : constC3 dz dv = (2 - dz) / (24 * dv) := by rfl

/-- Constant-coefficient subdiagonal entry `y₁ = -c / (2 * δz) - (c + c * δz ^ 2 / 12) / δz ^ 2`
of `Y₁`. -/
noncomputable def constY1 (c dz : ℝ) : ℝ := -c / (2 * dz) - (c + c * dz ^ 2 / 12) / dz ^ 2
theorem constY1_def (c dz : ℝ) :
    constY1 c dz = -c / (2 * dz) - (c + c * dz ^ 2 / 12) / dz ^ 2 := by rfl

/-- Constant-coefficient diagonal entry `y₂ = 2 * (c + c * δz ^ 2 / 12) / δz ^ 2` of `Y₁`. -/
noncomputable def constY2 (c dz : ℝ) : ℝ := 2 * (c + c * dz ^ 2 / 12) / dz ^ 2
theorem constY2_def (c dz : ℝ) : constY2 c dz = 2 * (c + c * dz ^ 2 / 12) / dz ^ 2 := by rfl

/-- Constant-coefficient superdiagonal entry `y₃ = c / (2 * δz) - (c + c * δz ^ 2 / 12) / δz ^ 2`
of `Y₁`. -/
noncomputable def constY3 (c dz : ℝ) : ℝ := c / (2 * dz) - (c + c * dz ^ 2 / 12) / dz ^ 2
theorem constY3_def (c dz : ℝ) :
    constY3 c dz = c / (2 * dz) - (c + c * dz ^ 2 / 12) / dz ^ 2 := by rfl

/-- Specialization of `pCoeff` for `constCoeffPDE` equals `constC1`. -/
theorem constCoeffPDE_pCoeff (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N : ℕ) (dv : ℝ) (i : ℕ) :
    (constCoeffPDE c hc zLeft zRight hz).pCoeff N dv i =
      constC1 ((constCoeffPDE c hc zLeft zRight hz).dz N) dv := by
  rw [CompactConvDiffPDE.pCoeff_def, constCoeffPDE_gammaCoeff, mul_one, constC1_def]

/-- Specialization of `qCoeff` for `constCoeffPDE` equals `constC2`. -/
theorem constCoeffPDE_qCoeff (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N : ℕ) (dv : ℝ) (i : ℕ) :
    (constCoeffPDE c hc zLeft zRight hz).qCoeff N dv i = constC2 dv := by
  rw [CompactConvDiffPDE.qCoeff_def, constC2_def]

/-- Specialization of `rCoeff` for `constCoeffPDE` equals `constC3`. -/
theorem constCoeffPDE_rCoeff (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N : ℕ) (dv : ℝ) (i : ℕ) :
    (constCoeffPDE c hc zLeft zRight hz).rCoeff N dv i =
      constC3 ((constCoeffPDE c hc zLeft zRight hz).dz N) dv := by
  rw [CompactConvDiffPDE.rCoeff_def, constCoeffPDE_gammaCoeff, mul_one, constC3_def]

/-- Specialization of `lCoeff` for `constCoeffPDE` equals `constY1`. -/
theorem constCoeffPDE_lCoeff (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N i : ℕ) :
    (constCoeffPDE c hc zLeft zRight hz).lCoeff N i =
      constY1 c ((constCoeffPDE c hc zLeft zRight hz).dz N) := by
  rw [CompactConvDiffPDE.lCoeff_def, constCoeffPDE_zetaCoeff, constCoeffPDE_alphaCoeff,
    constY1_def]
  ring

/-- Specialization of `mCoeff` for `constCoeffPDE` equals `constY2`. -/
theorem constCoeffPDE_mCoeff (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N i : ℕ) :
    (constCoeffPDE c hc zLeft zRight hz).mCoeff N i =
      constY2 c ((constCoeffPDE c hc zLeft zRight hz).dz N) := by
  rw [CompactConvDiffPDE.mCoeff_def, constCoeffPDE_alphaCoeff, constY2_def]; ring

/-- Specialization of `nCoeff` for `constCoeffPDE` equals `constY3`. -/
theorem constCoeffPDE_nCoeff (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N i : ℕ) :
    (constCoeffPDE c hc zLeft zRight hz).nCoeff N i =
      constY3 c ((constCoeffPDE c hc zLeft zRight hz).dz N) := by
  rw [CompactConvDiffPDE.nCoeff_def, constCoeffPDE_zetaCoeff, constCoeffPDE_alphaCoeff,
    constY3_def]
  ring

/-- Constant-coefficient `(N - 1) × (N - 1)` tridiagonal matrix `X₁` with entries `c₁, c₂, c₃`. -/
noncomputable def constCompactMatX (N : ℕ) (dz dv : ℝ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.tridiagonalMatrix (fun _ ↦ constC1 dz dv) (fun _ ↦ constC2 dv) (fun _ ↦ constC3 dz dv)
    (N - 1)
theorem constCompactMatX_def (N : ℕ) (dz dv : ℝ) :
    constCompactMatX N dz dv = Matrix.tridiagonalMatrix (fun _ ↦ constC1 dz dv)
      (fun _ ↦ constC2 dv) (fun _ ↦ constC3 dz dv) (N - 1) := by rfl
@[simp, grind =] theorem constCompactMatX_apply (N : ℕ) (dz dv : ℝ) (i j : Fin (N - 1)) :
    constCompactMatX N dz dv i j =
      if (i : ℕ) = j then constC2 dv
      else if (i : ℕ) + 1 = j then constC3 dz dv
      else if (i : ℕ) = (j : ℕ) + 1 then constC1 dz dv
      else 0 := by rw [constCompactMatX_def, Matrix.tridiagonalMatrix_apply]

/-- Constant-coefficient `(N - 1) × (N - 1)` tridiagonal matrix `Y₁` with entries `y₁, y₂, y₃`. -/
noncomputable def constCompactMatY (N : ℕ) (c dz : ℝ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.tridiagonalMatrix (fun _ ↦ constY1 c dz) (fun _ ↦ constY2 c dz) (fun _ ↦ constY3 c dz)
    (N - 1)
theorem constCompactMatY_def (N : ℕ) (c dz : ℝ) :
    constCompactMatY N c dz = Matrix.tridiagonalMatrix (fun _ ↦ constY1 c dz)
      (fun _ ↦ constY2 c dz) (fun _ ↦ constY3 c dz) (N - 1) := by rfl
@[simp, grind =] theorem constCompactMatY_apply (N : ℕ) (c dz : ℝ) (i j : Fin (N - 1)) :
    constCompactMatY N c dz i j =
      if (i : ℕ) = j then constY2 c dz
      else if (i : ℕ) + 1 = j then constY3 c dz
      else if (i : ℕ) = (j : ℕ) + 1 then constY1 c dz
      else 0 := by rw [constCompactMatY_def, Matrix.tridiagonalMatrix_apply]

/-- Constant-coefficient amplification matrix `W₁ = X₁⁻¹ * Y₁`. -/
noncomputable def constCompactMatW (N : ℕ) (c dz dv : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (constCompactMatX N dz dv)⁻¹ * constCompactMatY N c dz
theorem constCompactMatW_def (N : ℕ) (c dz dv : ℝ) :
    constCompactMatW N c dz dv = (constCompactMatX N dz dv)⁻¹ * constCompactMatY N c dz := by rfl

/-- Constant-coefficient Crank–Nicolson spatial matrix `Ỹ₁ = (1 / 2) • Y₁`. -/
noncomputable def constCompactMatYTilde (N : ℕ) (c dz : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (1 / 2 : ℝ) • constCompactMatY N c dz
theorem constCompactMatYTilde_def (N : ℕ) (c dz : ℝ) :
    constCompactMatYTilde N c dz = (1 / 2 : ℝ) • constCompactMatY N c dz := by rfl

/-- Constant-coefficient Crank–Nicolson matrix `W̃₁ = X₁⁻¹ * Ỹ₁`. -/
noncomputable def constCompactMatWTilde (N : ℕ) (c dz dv : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (constCompactMatX N dz dv)⁻¹ * constCompactMatYTilde N c dz
theorem constCompactMatWTilde_def (N : ℕ) (c dz dv : ℝ) :
    constCompactMatWTilde N c dz dv =
      (constCompactMatX N dz dv)⁻¹ * constCompactMatYTilde N c dz := by rfl

/-- Identity `W̃₁ = (1 / 2) • W₁` for the constant-coefficient Crank–Nicolson matrix. -/
theorem constCompactMatWTilde_eq_half_mul (N : ℕ) (c dz dv : ℝ) :
    constCompactMatWTilde N c dz dv = (1 / 2 : ℝ) • constCompactMatW N c dz dv := by
  rw [constCompactMatWTilde_def, constCompactMatYTilde_def, constCompactMatW_def, Matrix.mul_smul]

/-- `compactMatX` of `constCoeffPDE` equals `constCompactMatX`. -/
theorem constCoeffPDE_compactMatX (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N : ℕ) (dv : ℝ) :
    (constCoeffPDE c hc zLeft zRight hz).compactMatX N dv =
      constCompactMatX N ((constCoeffPDE c hc zLeft zRight hz).dz N) dv := by
  rw [CompactConvDiffPDE.compactMatX_def, constCompactMatX_def]
  simp_rw [constCoeffPDE_pCoeff, constCoeffPDE_qCoeff, constCoeffPDE_rCoeff]

/-- `compactMatY` of `constCoeffPDE` equals `constCompactMatY`. -/
theorem constCoeffPDE_compactMatY (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N : ℕ) (dv : ℝ) :
    (constCoeffPDE c hc zLeft zRight hz).compactMatY N dv =
      constCompactMatY N c ((constCoeffPDE c hc zLeft zRight hz).dz N) := by
  rw [CompactConvDiffPDE.compactMatY_def, constCompactMatY_def]
  simp_rw [constCoeffPDE_lCoeff, constCoeffPDE_mCoeff, constCoeffPDE_nCoeff]

/-- `compactMatW` of `constCoeffPDE` equals `constCompactMatW`. -/
theorem constCoeffPDE_compactMatW (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N : ℕ) (dv : ℝ) :
    (constCoeffPDE c hc zLeft zRight hz).compactMatW N dv =
      constCompactMatW N c ((constCoeffPDE c hc zLeft zRight hz).dz N) dv := by
  rw [CompactConvDiffPDE.compactMatW_def, constCompactMatW_def, constCoeffPDE_compactMatX,
    constCoeffPDE_compactMatY]

/-- `compactMatYTilde` of `constCoeffPDE` equals `constCompactMatYTilde`. -/
theorem constCoeffPDE_compactMatYTilde (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N : ℕ) (dv : ℝ) :
    (constCoeffPDE c hc zLeft zRight hz).compactMatYTilde N dv =
      constCompactMatYTilde N c ((constCoeffPDE c hc zLeft zRight hz).dz N) := by
  rw [CompactConvDiffPDE.compactMatYTilde_def, constCompactMatYTilde_def,
    constCoeffPDE_compactMatY]

/-- `compactMatWTilde` of `constCoeffPDE` equals `constCompactMatWTilde`. -/
theorem constCoeffPDE_compactMatWTilde (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N : ℕ) (dv : ℝ) :
    (constCoeffPDE c hc zLeft zRight hz).compactMatWTilde N dv =
      constCompactMatWTilde N c ((constCoeffPDE c hc zLeft zRight hz).dz N) dv := by
  rw [CompactConvDiffPDE.compactMatWTilde_def, constCompactMatWTilde_def,
    constCoeffPDE_compactMatX, constCoeffPDE_compactMatYTilde]

/-- `constCompactMatX N dz dv` is strictly row diagonally dominant and a unit for `|dz| < 2` and
`0 < dv`. -/
theorem constCompactMatX_isStrictlyRowDiagDominant (N : ℕ) {dz dv : ℝ}
    (hdz : |dz| < 2) (hdv : 0 < dv) :
    (constCompactMatX N dz dv).IsStrictlyRowDiagDominant ∧ IsUnit (constCompactMatX N dz dv) := by
  have hc1_pos : 0 < constC1 dz dv := by
    rw [constC1]; exact div_pos (by linarith [(abs_lt.mp hdz).1]) (by positivity)
  have hc3_pos : 0 < constC3 dz dv := by
    rw [constC3]; exact div_pos (by linarith [(abs_lt.mp hdz).2]) (by positivity)
  have hdom : (constCompactMatX N dz dv).IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff]
    intro k
    rw [constCompactMatX]
    have hoff := offDiagRowSum_tridiagonalMatrix_le (fun _ ↦ constC1 dz dv)
      (fun _ ↦ constC2 dv) (fun _ ↦ constC3 dz dv) (N - 1) k
    have hc1_le : (if 0 < k.1 then |constC1 dz dv| else 0) ≤ constC1 dz dv := by
      split_ifs <;> [exact (abs_of_pos hc1_pos).le; exact hc1_pos.le]
    have hc3_le : (if k.1 + 1 < N - 1 then |constC3 dz dv| else 0) ≤ constC3 dz dv := by
      split_ifs <;> [exact (abs_of_pos hc3_pos).le; exact hc3_pos.le]
    have hdiag : ‖Matrix.tridiagonalMatrix (fun _ ↦ constC1 dz dv) (fun _ ↦ constC2 dv)
        (fun _ ↦ constC3 dz dv) (N - 1) k k‖ = 5 / (6 * dv) := by
      rw [Matrix.tridiagonalMatrix_apply]
      simp only [↓reduceIte, constC2, Real.norm_eq_abs]
      exact abs_of_pos (by positivity)
    rw [hdiag]
    have hsum : constC1 dz dv + constC3 dz dv = 1 / (6 * dv) := by rw [constC1, constC3]; ring
    linarith [hoff.trans (add_le_add hc1_le hc3_le),
      show (1 : ℝ) / (6 * dv) < 5 / (6 * dv) from
        div_lt_div_of_pos_right (by norm_num) (by positivity)]
  exact ⟨hdom, hdom.isUnit⟩

/-- Variable-coefficient benchmark convection–diffusion PDE `a(z) = z + 1`, `b(z) = (z + 1) ^ 2`
on `[0, 1]`. -/
noncomputable def paperBenchmarkPDE : CompactConvDiffPDE where
  a := fun z ↦ z + 1
  b := fun z ↦ (z + 1) ^ 2
  zLeft := 0
  zRight := 1
  eps := 1 / 2
  hz := by norm_num
  heps := by norm_num
  hb_pos := fun z hz ↦ by nlinarith [hz.1]
  ha_c2 := (contDiff_id.add contDiff_const).contDiffOn
  hb_c2 := ((contDiff_id.add contDiff_const).pow 2).contDiffOn

/-- Coefficient `a(z) = z + 1` of `paperBenchmarkPDE`. -/
theorem paperBenchmarkPDE_a : paperBenchmarkPDE.a = fun z ↦ z + 1 := by rfl

/-- Coefficient `b(z) = (z + 1) ^ 2` of `paperBenchmarkPDE`. -/
theorem paperBenchmarkPDE_b : paperBenchmarkPDE.b = fun z ↦ (z + 1) ^ 2 := by rfl

@[simp, grind =] theorem paperBenchmarkPDE_dz (N : ℕ) : paperBenchmarkPDE.dz N = 1 / N := by
  rw [CompactConvDiffPDE.dz_def]; dsimp [paperBenchmarkPDE]; ring

@[simp, grind =] theorem paperBenchmarkPDE_gridPoint (N i : ℕ) :
    paperBenchmarkPDE.gridPoint N i = (i : ℝ) / N := by
  rw [CompactConvDiffPDE.gridPoint_def, paperBenchmarkPDE_dz]; dsimp [paperBenchmarkPDE]; ring

/-- Exact value `γ_i = 5 / (i / N + 1)` for `paperBenchmarkPDE` when `0 < N` and `1 ≤ i`. -/
theorem paperBenchmarkPDE_gammaCoeff {N i : ℕ} (hN : 0 < N) (hi : 1 ≤ i) :
    paperBenchmarkPDE.gammaCoeff N i = 5 / ((i : ℝ) / N + 1) := by
  have hdz : paperBenchmarkPDE.dz N ≠ 0 := paperBenchmarkPDE.dz_ne_zero hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [CompactConvDiffPDE.gammaCoeff_def, centralDiff1_apply]
  have ha : paperBenchmarkPDE.a = fun z ↦ z + 1 := rfl
  have hb : paperBenchmarkPDE.b = fun z ↦ (z + 1) ^ 2 := rfl
  rw [ha, hb]
  simp only [paperBenchmarkPDE_gridPoint, paperBenchmarkPDE_dz]
  have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := Nat.cast_pred hi
  rw [hcast]
  have hpos : (0 : ℝ) < (i : ℝ) / N + 1 := by positivity
  push_cast; field_simp; ring

/-- For `paperBenchmarkPDE`, `paperBenchmarkPDE.compactMatX N dv` is strictly row diagonally
dominant and a unit for all `N ≥ 2` and `dv > 0`. -/
theorem paperBenchmarkPDE_compactMatX_isStrictlyRowDiagDominant {N : ℕ} (hN : 2 ≤ N)
    {dv : ℝ} (hdv : 0 < dv) :
    (paperBenchmarkPDE.compactMatX N dv).IsStrictlyRowDiagDominant ∧
      IsUnit (paperBenchmarkPDE.compactMatX N dv) := by
  have hNpos : 0 < N := by omega
  have hγ : ∀ k : Fin (N - 1),
      |paperBenchmarkPDE.dz N * paperBenchmarkPDE.gammaCoeff N (k.1 + 1)| < 2 := by
    intro k
    rw [paperBenchmarkPDE_dz, paperBenchmarkPDE_gammaCoeff hNpos (Nat.succ_pos k.1)]
    have hval : 0 < (1 : ℝ) / N * (5 / (((k.1 + 1 : ℕ) : ℝ) / N + 1)) := by positivity
    rw [abs_of_pos hval]
    have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hk : (1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k.1
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hrew : (1 : ℝ) / N * (5 / (((k.1 + 1 : ℕ) : ℝ) / N + 1)) =
        5 / (((k.1 + 1 : ℕ) : ℝ) + N) := by field_simp
    rw [hrew, div_lt_iff₀ (by positivity)]
    linarith
  have hdom := paperBenchmarkPDE.compactMatX_isStrictlyRowDiagDominant_of_abs_mul_gamma_lt_two
    hdv hγ
  exact ⟨hdom, hdom.isUnit⟩


end Papers.arxiv_2209_02873
