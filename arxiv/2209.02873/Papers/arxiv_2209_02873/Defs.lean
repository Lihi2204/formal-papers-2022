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

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Compact Scheme PDE Carriers, Operators, Matrices, and Path-Index Set

Foundational definitions, grid and finite-difference operators, tridiagonal matrix realizations,
eigenvalue polynomials `A_j, B_j, C_j`, and the symbolic path-index set `\mathscr{A}_N` for
fourth-order compact schemes applied to 1D variable-coefficient convection–diffusion equations.

## Main declarations

* `Papers.arxiv_2209_02873.CompactConvDiffPDE`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.dz`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.gridPoint`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.gridPoint_mem_Icc`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.bddAbove_abs_a_Icc`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.bddAbove_abs_b_Icc`.
* `Papers.arxiv_2209_02873.centralDiff1`, `Papers.arxiv_2209_02873.centralDiff2`,
  `Papers.arxiv_2209_02873.forwardTimeDiff`.
* `Papers.arxiv_2209_02873.CompactConvDiffPDE.gammaCoeff`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.zetaCoeff`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.alphaCoeff`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.pCoeff`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.qCoeff`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.rCoeff`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.lCoeff`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.mCoeff`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.nCoeff`.
* `Papers.arxiv_2209_02873.CompactConvDiffPDE.compactMatX`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.compactMatY`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.compactMatW`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.compactMatYTilde`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.compactMatWTilde`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.compactMatWTilde_eq_half_mul`.
* `Papers.arxiv_2209_02873.CompactConvDiffPDE.compactPolyA`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.compactPolyB`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.compactPolyC`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.compactMatY_sub_smul_compactMatX_eq_tridiagonal`,
  `Papers.arxiv_2209_02873.CompactConvDiffPDE.map_compactMatY_sub_smul_compactMatX`.
* `Papers.arxiv_2209_02873.CompactBranchTag`,
  `Papers.arxiv_2209_02873.compactPathWeight`,
  `Papers.arxiv_2209_02873.compactS0`,
  `Papers.arxiv_2209_02873.compactPathSet`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 2: Eq. (1), Eqs. (26)–(27).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_02873

open scoped Matrix Polynomial

/-! ### 1. Standing PDE and grid carriers -/

/-- A 1D variable-coefficient convection–diffusion PDE
`∂_v u + a(z) ∂_z u - b(z) ∂_{zz} u = 0` on a finite interval `[zLeft, zRight]`, where `a` and
`b` are `C^2` on `[zLeft, zRight]` (hence bounded on `[zLeft, zRight]`) and `b(z) > eps > 0`. -/
@[ext]
structure CompactConvDiffPDE where
  /-- Convection coefficient function `a(z)`. -/
  a : ℝ → ℝ
  /-- Diffusion coefficient function `b(z)`. -/
  b : ℝ → ℝ
  /-- Left endpoint `z_l` of the spatial domain. -/
  zLeft : ℝ
  /-- Right endpoint `z_r` of the spatial domain. -/
  zRight : ℝ
  /-- Positive uniform lower bound `ε` for the diffusion coefficient. -/
  eps : ℝ
  /-- Nondegeneracy of the spatial interval `z_l < z_r`. -/
  hz : zLeft < zRight
  /-- Strict positivity `0 < ε` of the diffusion lower bound. -/
  heps : 0 < eps
  /-- Uniform ellipticity `ε < b(z)` on `[z_l, z_r]`. -/
  hb_pos : ∀ z ∈ Set.Icc zLeft zRight, eps < b z
  /-- Twice continuous differentiability of `a` on `[z_l, z_r]`. -/
  ha_c2 : ContDiffOn ℝ 2 a (Set.Icc zLeft zRight)
  /-- Twice continuous differentiability of `b` on `[z_l, z_r]`. -/
  hb_c2 : ContDiffOn ℝ 2 b (Set.Icc zLeft zRight)

namespace CompactConvDiffPDE

/-- On `[zLeft, zRight]`, the diffusion coefficient `P.b z` is strictly positive. -/
theorem b_pos_of_mem_Icc (P : CompactConvDiffPDE) {z : ℝ}
    (hz : z ∈ Set.Icc P.zLeft P.zRight) : 0 < P.b z :=
  P.heps.trans (P.hb_pos z hz)

/-- Boundedness of `|P.a z|` on the compact domain `[zLeft, zRight]`. -/
theorem bddAbove_abs_a_Icc (P : CompactConvDiffPDE) :
    BddAbove ((fun z ↦ |P.a z|) '' Set.Icc P.zLeft P.zRight) :=
  isCompact_Icc.bddAbove_image P.ha_c2.continuousOn.abs

/-- Boundedness of `|P.b z|` on the compact domain `[zLeft, zRight]`. -/
theorem bddAbove_abs_b_Icc (P : CompactConvDiffPDE) :
    BddAbove ((fun z ↦ |P.b z|) '' Set.Icc P.zLeft P.zRight) :=
  isCompact_Icc.bddAbove_image P.hb_c2.continuousOn.abs

/-- Uniform spatial mesh step `δz = (zRight - zLeft) / N`. -/
noncomputable def dz (P : CompactConvDiffPDE) (N : ℕ) : ℝ := (P.zRight - P.zLeft) / N
theorem dz_def (P : CompactConvDiffPDE) (N : ℕ) : P.dz N = (P.zRight - P.zLeft) / N := by rfl

/-- Positivity of `P.dz N` when `0 < N`. -/
theorem dz_pos (P : CompactConvDiffPDE) {N : ℕ} (hN : 0 < N) : 0 < P.dz N :=
  div_pos (sub_pos.mpr P.hz) (Nat.cast_pos.mpr hN)

/-- Nonvanishing of `P.dz N` when `0 < N`. -/
theorem dz_ne_zero (P : CompactConvDiffPDE) {N : ℕ} (hN : 0 < N) : P.dz N ≠ 0 :=
  (P.dz_pos hN).ne'

/-- Nonnegativity of `P.dz N` for any `N : ℕ`. -/
theorem dz_nonneg (P : CompactConvDiffPDE) (N : ℕ) : 0 ≤ P.dz N :=
  div_nonneg (sub_nonneg.mpr P.hz.le) (Nat.cast_nonneg N)

/-- Uniform grid point `z_i = zLeft + i * dz`. -/
noncomputable def gridPoint (P : CompactConvDiffPDE) (N i : ℕ) : ℝ := P.zLeft + i * P.dz N
theorem gridPoint_def (P : CompactConvDiffPDE) (N i : ℕ) :
    P.gridPoint N i = P.zLeft + i * P.dz N := by rfl
@[simp, grind =] theorem gridPoint_zero (P : CompactConvDiffPDE) (N : ℕ) :
    P.gridPoint N 0 = P.zLeft := by simp [gridPoint_def]

/-- At `i = N` with `0 < N`, `P.gridPoint N N = P.zRight`. -/
theorem gridPoint_last (P : CompactConvDiffPDE) {N : ℕ} (hN : 0 < N) :
    P.gridPoint N N = P.zRight := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [gridPoint_def, dz_def, mul_div_cancel₀ _ hN0]; ring

/-- Every grid node `0 ≤ i ≤ N` (for `0 < N`) lies in `[zLeft, zRight]`. -/
theorem gridPoint_mem_Icc (P : CompactConvDiffPDE) {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    P.gridPoint N i ∈ Set.Icc P.zLeft P.zRight := by
  have hdz := P.dz_pos hN
  refine ⟨?_, ?_⟩
  · rw [gridPoint_def]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hdz.le)
  · rw [← P.gridPoint_last hN, gridPoint_def, gridPoint_def]; gcongr

end CompactConvDiffPDE

/-! ### 2. Difference operators and compact scheme coefficients -/

/-- First-order central spatial difference `(f (i + 1) - f (i - 1)) / (2 * dz)`. -/
noncomputable def centralDiff1 (dz : ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  (f (i + 1) - f (i - 1)) / (2 * dz)
theorem centralDiff1_def (dz : ℝ) (f : ℕ → ℝ) :
    centralDiff1 dz f = fun i ↦ (f (i + 1) - f (i - 1)) / (2 * dz) := by rfl
@[simp, grind =] theorem centralDiff1_apply (dz : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    centralDiff1 dz f i = (f (i + 1) - f (i - 1)) / (2 * dz) := by rfl
/-- First-order central difference of a constant grid function vanishes. -/
theorem centralDiff1_const (dz c : ℝ) (i : ℕ) : centralDiff1 dz (fun _ ↦ c) i = 0 := by simp

/-- Second-order central spatial difference `(f (i + 1) - 2 * f i + f (i - 1)) / dz ^ 2`. -/
noncomputable def centralDiff2 (dz : ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  (f (i + 1) - 2 * f i + f (i - 1)) / dz ^ 2
theorem centralDiff2_def (dz : ℝ) (f : ℕ → ℝ) :
    centralDiff2 dz f = fun i ↦ (f (i + 1) - 2 * f i + f (i - 1)) / dz ^ 2 := by rfl
@[simp, grind =] theorem centralDiff2_apply (dz : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    centralDiff2 dz f i = (f (i + 1) - 2 * f i + f (i - 1)) / dz ^ 2 := by rfl
/-- Second-order central difference of a constant grid function vanishes. -/
theorem centralDiff2_const (dz c : ℝ) (i : ℕ) : centralDiff2 dz (fun _ ↦ c) i = 0 := by
  rw [centralDiff2_apply, show c - 2 * c + c = 0 by ring, zero_div]

/-- Forward temporal difference `(u (m + 1) i - u m i) / dv`. -/
noncomputable def forwardTimeDiff (dv : ℝ) (u : ℕ → ℕ → ℝ) (m i : ℕ) : ℝ :=
  (u (m + 1) i - u m i) / dv
theorem forwardTimeDiff_def (dv : ℝ) (u : ℕ → ℕ → ℝ) :
    forwardTimeDiff dv u = fun m i ↦ (u (m + 1) i - u m i) / dv := by rfl
@[simp, grind =] theorem forwardTimeDiff_apply (dv : ℝ) (u : ℕ → ℕ → ℝ) (m i : ℕ) :
    forwardTimeDiff dv u m i = (u (m + 1) i - u m i) / dv := by rfl

namespace CompactConvDiffPDE

/-- Compact scheme auxiliary coefficient `γ_i = a(z_i) / b(z_i) + 2 * Δ_z b(z_i) / b(z_i)`. -/
noncomputable def gammaCoeff (P : CompactConvDiffPDE) (N i : ℕ) : ℝ :=
  P.a (P.gridPoint N i) / P.b (P.gridPoint N i) +
    2 * centralDiff1 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i / P.b (P.gridPoint N i)
theorem gammaCoeff_def (P : CompactConvDiffPDE) (N i : ℕ) :
    P.gammaCoeff N i = P.a (P.gridPoint N i) / P.b (P.gridPoint N i) +
      2 * centralDiff1 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i / P.b (P.gridPoint N i) := by rfl

/-- Product `δz * γ_i` simplifies to `δz * (a_i / b_i) + (b_{i+1} - b_{i-1}) / b_i` for `0 < N`. -/
theorem dz_mul_gammaCoeff (P : CompactConvDiffPDE) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    P.dz N * P.gammaCoeff N i =
      P.dz N * (P.a (P.gridPoint N i) / P.b (P.gridPoint N i)) +
        (P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1))) / P.b (P.gridPoint N i) := by
  have hdz : P.dz N ≠ 0 := P.dz_ne_zero hN
  rw [gammaCoeff_def, centralDiff1_apply]; field_simp

/-- Fourth-order effective convection coefficient `ζ_i`. -/
noncomputable def zetaCoeff (P : CompactConvDiffPDE) (N i : ℕ) : ℝ :=
  let dz := P.dz N
  let ai := P.a (P.gridPoint N i)
  let bi := P.b (P.gridPoint N i)
  let da := centralDiff1 dz (fun k ↦ P.a (P.gridPoint N k)) i
  let dda := centralDiff2 dz (fun k ↦ P.a (P.gridPoint N k)) i
  let db := centralDiff1 dz (fun k ↦ P.b (P.gridPoint N k)) i
  ai - dz ^ 2 / 12 * (ai / bi * da + 2 / bi * da * db - dda)
theorem zetaCoeff_def (P : CompactConvDiffPDE) (N i : ℕ) :
    P.zetaCoeff N i = P.a (P.gridPoint N i) - P.dz N ^ 2 / 12 *
      (P.a (P.gridPoint N i) / P.b (P.gridPoint N i) *
          centralDiff1 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i +
        2 / P.b (P.gridPoint N i) *
          centralDiff1 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i *
          centralDiff1 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i -
        centralDiff2 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i) := by rfl

/-- Fourth-order effective diffusion coefficient `α_i`. -/
noncomputable def alphaCoeff (P : CompactConvDiffPDE) (N i : ℕ) : ℝ :=
  let dz := P.dz N
  let ai := P.a (P.gridPoint N i)
  let bi := P.b (P.gridPoint N i)
  let da := centralDiff1 dz (fun k ↦ P.a (P.gridPoint N k)) i
  let db := centralDiff1 dz (fun k ↦ P.b (P.gridPoint N k)) i
  let ddb := centralDiff2 dz (fun k ↦ P.b (P.gridPoint N k)) i
  bi + dz ^ 2 / 12 * (ai / bi * db - 2 * da + ddb - 2 / bi * db ^ 2 + ai ^ 2 / bi)
theorem alphaCoeff_def (P : CompactConvDiffPDE) (N i : ℕ) :
    P.alphaCoeff N i = P.b (P.gridPoint N i) + P.dz N ^ 2 / 12 *
      (P.a (P.gridPoint N i) / P.b (P.gridPoint N i) *
          centralDiff1 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i -
        2 * centralDiff1 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i +
        centralDiff2 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i -
        2 / P.b (P.gridPoint N i) *
          centralDiff1 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i ^ 2 +
        P.a (P.gridPoint N i) ^ 2 / P.b (P.gridPoint N i)) := by rfl

/-- Subdiagonal weight `p_i = (2 + δz * γ_i) / (24 * δv)` of `X`. -/
noncomputable def pCoeff (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (i : ℕ) : ℝ :=
  (2 + P.dz N * P.gammaCoeff N i) / (24 * dv)
theorem pCoeff_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (i : ℕ) :
    P.pCoeff N dv i = (2 + P.dz N * P.gammaCoeff N i) / (24 * dv) := by rfl

/-- Diagonal weight `q_i = 5 / (6 * δv)` of `X`. -/
noncomputable def qCoeff (_P : CompactConvDiffPDE) (_N : ℕ) (dv : ℝ) (_i : ℕ) : ℝ := 5 / (6 * dv)
theorem qCoeff_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (i : ℕ) :
    P.qCoeff N dv i = 5 / (6 * dv) := by rfl

/-- Superdiagonal weight `r_i = (2 - δz * γ_i) / (24 * δv)` of `X`. -/
noncomputable def rCoeff (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (i : ℕ) : ℝ :=
  (2 - P.dz N * P.gammaCoeff N i) / (24 * dv)
theorem rCoeff_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (i : ℕ) :
    P.rCoeff N dv i = (2 - P.dz N * P.gammaCoeff N i) / (24 * dv) := by rfl

/-- Subdiagonal weight `l_i = -ζ_i / (2 * δz) - α_i / δz ^ 2` of `Y`. -/
noncomputable def lCoeff (P : CompactConvDiffPDE) (N i : ℕ) : ℝ :=
  -P.zetaCoeff N i / (2 * P.dz N) - P.alphaCoeff N i / P.dz N ^ 2
theorem lCoeff_def (P : CompactConvDiffPDE) (N i : ℕ) :
    P.lCoeff N i = -P.zetaCoeff N i / (2 * P.dz N) - P.alphaCoeff N i / P.dz N ^ 2 := by rfl

/-- Diagonal weight `m_i = 2 * α_i / δz ^ 2` of `Y`. -/
noncomputable def mCoeff (P : CompactConvDiffPDE) (N i : ℕ) : ℝ :=
  2 * P.alphaCoeff N i / P.dz N ^ 2
theorem mCoeff_def (P : CompactConvDiffPDE) (N i : ℕ) :
    P.mCoeff N i = 2 * P.alphaCoeff N i / P.dz N ^ 2 := by rfl

/-- Superdiagonal weight `n_i = ζ_i / (2 * δz) - α_i / δz ^ 2` of `Y`. -/
noncomputable def nCoeff (P : CompactConvDiffPDE) (N i : ℕ) : ℝ :=
  P.zetaCoeff N i / (2 * P.dz N) - P.alphaCoeff N i / P.dz N ^ 2
theorem nCoeff_def (P : CompactConvDiffPDE) (N i : ℕ) :
    P.nCoeff N i = P.zetaCoeff N i / (2 * P.dz N) - P.alphaCoeff N i / P.dz N ^ 2 := by rfl

/-- Sum identity `p_i + r_i = 1 / (6 * dv)`. -/
theorem pCoeff_add_rCoeff (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (i : ℕ) :
    P.pCoeff N dv i + P.rCoeff N dv i = 1 / (6 * dv) := by rw [pCoeff_def, rCoeff_def]; ring

/-- Row sum identity `p_i + q_i + r_i = 1 / dv`. -/
theorem pCoeff_add_qCoeff_add_rCoeff (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (i : ℕ) :
    P.pCoeff N dv i + P.qCoeff N dv i + P.rCoeff N dv i = 1 / dv := by
  rw [pCoeff_def, qCoeff_def, rCoeff_def]; ring

/-- Row sum identity `l_i + m_i + n_i = 0`. -/
theorem lCoeff_add_mCoeff_add_nCoeff (P : CompactConvDiffPDE) (N i : ℕ) :
    P.lCoeff N i + P.mCoeff N i + P.nCoeff N i = 0 := by
  rw [lCoeff_def, mCoeff_def, nCoeff_def]; ring

/-- Positivity of `p_i` when `0 < dv` and `|δz * γ_i| < 2`. -/
theorem pCoeff_pos (P : CompactConvDiffPDE) {N : ℕ} {dv : ℝ} {i : ℕ} (hdv : 0 < dv)
    (hγ : |P.dz N * P.gammaCoeff N i| < 2) : 0 < P.pCoeff N dv i := by
  rw [pCoeff_def]; exact div_pos (by linarith [(abs_lt.mp hγ).1]) (by linarith)

/-- Positivity of `r_i` when `0 < dv` and `|δz * γ_i| < 2`. -/
theorem rCoeff_pos (P : CompactConvDiffPDE) {N : ℕ} {dv : ℝ} {i : ℕ} (hdv : 0 < dv)
    (hγ : |P.dz N * P.gammaCoeff N i| < 2) : 0 < P.rCoeff N dv i := by
  rw [rCoeff_def]; exact div_pos (by linarith [(abs_lt.mp hγ).2]) (by linarith)

/-! ### 3. Tridiagonal matrices and eigenvalue polynomials -/

/-- The `(N - 1) × (N - 1)` tridiagonal matrix `X` (`p_{j+2}`, `q_{k+1}`, `r_{k+1}`). -/
noncomputable def compactMatX (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.tridiagonalMatrix (fun j ↦ P.pCoeff N dv (j + 2)) (fun k ↦ P.qCoeff N dv (k + 1))
    (fun k ↦ P.rCoeff N dv (k + 1)) (N - 1)
theorem compactMatX_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    P.compactMatX N dv = Matrix.tridiagonalMatrix (fun j ↦ P.pCoeff N dv (j + 2))
      (fun k ↦ P.qCoeff N dv (k + 1)) (fun k ↦ P.rCoeff N dv (k + 1)) (N - 1) := by rfl
@[simp, grind =]
theorem compactMatX_apply (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (i j : Fin (N - 1)) :
    P.compactMatX N dv i j =
      if (i : ℕ) = j then P.qCoeff N dv (i + 1)
      else if (i : ℕ) + 1 = j then P.rCoeff N dv (i + 1)
      else if (i : ℕ) = (j : ℕ) + 1 then P.pCoeff N dv (j + 2)
      else 0 := by rw [compactMatX_def, Matrix.tridiagonalMatrix_apply]

/-- The `(N - 1) × (N - 1)` tridiagonal matrix `Y` (`l_{j+2}`, `m_{k+1}`, `n_{k+1}`). -/
noncomputable def compactMatY (P : CompactConvDiffPDE) (N : ℕ) (_dv : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.tridiagonalMatrix (fun j ↦ P.lCoeff N (j + 2)) (fun k ↦ P.mCoeff N (k + 1))
    (fun k ↦ P.nCoeff N (k + 1)) (N - 1)
theorem compactMatY_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    P.compactMatY N dv = Matrix.tridiagonalMatrix (fun j ↦ P.lCoeff N (j + 2))
      (fun k ↦ P.mCoeff N (k + 1)) (fun k ↦ P.nCoeff N (k + 1)) (N - 1) := by rfl
@[simp, grind =]
theorem compactMatY_apply (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (i j : Fin (N - 1)) :
    P.compactMatY N dv i j =
      if (i : ℕ) = j then P.mCoeff N (i + 1)
      else if (i : ℕ) + 1 = j then P.nCoeff N (i + 1)
      else if (i : ℕ) = (j : ℕ) + 1 then P.lCoeff N (j + 2)
      else 0 := by rw [compactMatY_def, Matrix.tridiagonalMatrix_apply]

/-- Matrix `W = X⁻¹ * Y` governing Backward Euler stability. -/
noncomputable def compactMatW (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (P.compactMatX N dv)⁻¹ * P.compactMatY N dv
theorem compactMatW_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    P.compactMatW N dv = (P.compactMatX N dv)⁻¹ * P.compactMatY N dv := by rfl

/-- Half-scaled spatial matrix `Ỹ = (1 / 2) • Y` for the Crank–Nicolson compact scheme. -/
noncomputable def compactMatYTilde (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (1 / 2 : ℝ) • P.compactMatY N dv
theorem compactMatYTilde_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    P.compactMatYTilde N dv = (1 / 2 : ℝ) • P.compactMatY N dv := by rfl

/-- Crank–Nicolson amplification matrix `W̃ = X⁻¹ * Ỹ`. -/
noncomputable def compactMatWTilde (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (P.compactMatX N dv)⁻¹ * P.compactMatYTilde N dv
theorem compactMatWTilde_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    P.compactMatWTilde N dv = (P.compactMatX N dv)⁻¹ * P.compactMatYTilde N dv := by rfl

/-- Identity `W̃ = (1 / 2) • W`. -/
theorem compactMatWTilde_eq_half_mul (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    P.compactMatWTilde N dv = (1 / 2 : ℝ) • P.compactMatW N dv := by
  rw [compactMatWTilde_def, compactMatYTilde_def, compactMatW_def, Matrix.mul_smul]

private lemma natDegree_C_sub_C_mul_X_le (a b : ℝ) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans <| max_le
    (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)
    ((Polynomial.natDegree_C_mul_le b Polynomial.X).trans Polynomial.natDegree_X_le)

/-- Degree-at-most-1 polynomial `A_j(λ) = n_j - r_j λ` in the eigenvalue recurrence. -/
noncomputable def compactPolyA (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ) : ℝ[X] :=
  Polynomial.C (P.nCoeff N j) - Polynomial.C (P.rCoeff N dv j) * Polynomial.X
theorem compactPolyA_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ) :
    P.compactPolyA N dv j =
      Polynomial.C (P.nCoeff N j) - Polynomial.C (P.rCoeff N dv j) * Polynomial.X := by rfl
@[simp, grind =] theorem compactPolyA_eval (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ)
    (lam : ℝ) : (P.compactPolyA N dv j).eval lam = P.nCoeff N j - P.rCoeff N dv j * lam := by
  simp [compactPolyA_def]
@[simp] theorem compactPolyA_aeval (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ) (lam : ℂ) :
    Polynomial.aeval lam (P.compactPolyA N dv j) =
      (P.nCoeff N j : ℂ) - (P.rCoeff N dv j : ℂ) * lam := by simp [compactPolyA_def]
/-- Degree bound `(P.compactPolyA N dv j).natDegree ≤ 1`. -/
theorem compactPolyA_natDegree_le (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ) :
    (P.compactPolyA N dv j).natDegree ≤ 1 := natDegree_C_sub_C_mul_X_le _ _

/-- Degree-at-most-1 polynomial `B_j(λ) = m_j - q_j λ` in the eigenvalue recurrence. -/
noncomputable def compactPolyB (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ) : ℝ[X] :=
  Polynomial.C (P.mCoeff N j) - Polynomial.C (P.qCoeff N dv j) * Polynomial.X
theorem compactPolyB_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ) :
    P.compactPolyB N dv j =
      Polynomial.C (P.mCoeff N j) - Polynomial.C (P.qCoeff N dv j) * Polynomial.X := by rfl
@[simp, grind =] theorem compactPolyB_eval (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ)
    (lam : ℝ) : (P.compactPolyB N dv j).eval lam = P.mCoeff N j - P.qCoeff N dv j * lam := by
  simp [compactPolyB_def]
@[simp] theorem compactPolyB_aeval (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ) (lam : ℂ) :
    Polynomial.aeval lam (P.compactPolyB N dv j) =
      (P.mCoeff N j : ℂ) - (P.qCoeff N dv j : ℂ) * lam := by simp [compactPolyB_def]
/-- Degree bound `(P.compactPolyB N dv j).natDegree ≤ 1`. -/
theorem compactPolyB_natDegree_le (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ) :
    (P.compactPolyB N dv j).natDegree ≤ 1 := natDegree_C_sub_C_mul_X_le _ _

/-- Degree-at-most-1 polynomial `C_j(λ) = l_j - p_j λ` in the eigenvalue recurrence. -/
noncomputable def compactPolyC (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ) : ℝ[X] :=
  Polynomial.C (P.lCoeff N j) - Polynomial.C (P.pCoeff N dv j) * Polynomial.X
theorem compactPolyC_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ) :
    P.compactPolyC N dv j =
      Polynomial.C (P.lCoeff N j) - Polynomial.C (P.pCoeff N dv j) * Polynomial.X := by rfl
@[simp, grind =] theorem compactPolyC_eval (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ)
    (lam : ℝ) : (P.compactPolyC N dv j).eval lam = P.lCoeff N j - P.pCoeff N dv j * lam := by
  simp [compactPolyC_def]
@[simp] theorem compactPolyC_aeval (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ) (lam : ℂ) :
    Polynomial.aeval lam (P.compactPolyC N dv j) =
      (P.lCoeff N j : ℂ) - (P.pCoeff N dv j : ℂ) * lam := by simp [compactPolyC_def]
/-- Degree bound `(P.compactPolyC N dv j).natDegree ≤ 1`. -/
theorem compactPolyC_natDegree_le (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) (j : ℕ) :
    (P.compactPolyC N dv j).natDegree ≤ 1 := natDegree_C_sub_C_mul_X_le _ _

/-- Real matrix pencil `Y - λ X` expressed via `Matrix.tridiagonalMatrix` and
`compactPolyC / B / A`. -/
theorem compactMatY_sub_smul_compactMatX_eq_tridiagonal (P : CompactConvDiffPDE) (N : ℕ)
    (dv lam : ℝ) :
    P.compactMatY N dv - lam • P.compactMatX N dv =
      Matrix.tridiagonalMatrix (fun j ↦ (P.compactPolyC N dv (j + 2)).eval lam)
        (fun k ↦ (P.compactPolyB N dv (k + 1)).eval lam)
        (fun k ↦ (P.compactPolyA N dv (k + 1)).eval lam) (N - 1) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, compactMatY_apply, compactMatX_apply,
    Matrix.tridiagonalMatrix_apply]
  split_ifs <;> simp [sub_eq_add_neg, mul_comm]

/-- Complex matrix pencil `Y - λ X` expressed via `Matrix.tridiagonalMatrix` and
`compactPolyC / B / A`. -/
theorem map_compactMatY_sub_smul_compactMatX (P : CompactConvDiffPDE) (N : ℕ)
    (dv : ℝ) (lam : ℂ) :
    (P.compactMatY N dv).map Complex.ofReal - lam • (P.compactMatX N dv).map Complex.ofReal =
      Matrix.tridiagonalMatrix (fun j ↦ Polynomial.aeval lam (P.compactPolyC N dv (j + 2)))
        (fun k ↦ Polynomial.aeval lam (P.compactPolyB N dv (k + 1)))
        (fun k ↦ Polynomial.aeval lam (P.compactPolyA N dv (k + 1))) (N - 1) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, smul_eq_mul,
    compactMatY_apply, compactMatX_apply, Matrix.tridiagonalMatrix_apply]
  split_ifs <;> simp [sub_eq_add_neg, mul_comm]

end CompactConvDiffPDE

/-! ### 4. Symbolic Branch Tags and the Path Set `\mathscr{A}_N` -/

/-- Symbolic branch tags for the three recurrence coefficients in `\mathscr{A}_N`:
`tagA` represents `A_j`, `tagNegB` represents `-B_j`, and `tagNegC` represents `-C_j`. -/
inductive CompactBranchTag where
  | tagA
  | tagNegB
  | tagNegC
  deriving DecidableEq, Repr

/-- Finite enumeration of the three symbolic branch tags. -/
instance instFintypeCompactBranchTag : Fintype CompactBranchTag where
  elems := {.tagA, .tagNegB, .tagNegC}
  complete t := by cases t <;> simp

/-- Weight assigned to a symbolic branch tag `t` at index `j`: `A j` for `tagA`, `-B j` for
`tagNegB`, and `-C j` for `tagNegC`. -/
def compactPathWeight {R : Type*} [Neg R] (A B C : ℕ → R) (j : ℕ) : CompactBranchTag → R
  | .tagA => A j
  | .tagNegB => -B j
  | .tagNegC => -C j

/-- Definitional equation for `compactPathWeight`. -/
theorem compactPathWeight_def {R : Type*} [Neg R] (A B C : ℕ → R) (j : ℕ)
    (t : CompactBranchTag) :
    compactPathWeight A B C j t =
      match t with | .tagA => A j | .tagNegB => -B j | .tagNegC => -C j := by
  cases t <;> rfl

/-- Evaluation of `compactPathWeight` on `CompactBranchTag.tagA`. -/
@[simp, grind =]
theorem compactPathWeight_tagA {R : Type*} [Neg R] (A B C : ℕ → R) (j : ℕ) :
    compactPathWeight A B C j .tagA = A j := by rfl

/-- Evaluation of `compactPathWeight` on `CompactBranchTag.tagNegB`. -/
@[simp, grind =]
theorem compactPathWeight_tagNegB {R : Type*} [Neg R] (A B C : ℕ → R) (j : ℕ) :
    compactPathWeight A B C j .tagNegB = -B j := by rfl

/-- Evaluation of `compactPathWeight` on `CompactBranchTag.tagNegC`. -/
@[simp, grind =]
theorem compactPathWeight_tagNegC {R : Type*} [Neg R] (A B C : ℕ → R) (j : ℕ) :
    compactPathWeight A B C j .tagNegC = -C j := by rfl

/-- Ring-homomorphism naturality of `compactPathWeight`. -/
@[simp, grind =]
theorem map_compactPathWeight {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (A B C : ℕ → R) (j : ℕ) (t : CompactBranchTag) :
    f (compactPathWeight A B C j t) =
      compactPathWeight (fun k ↦ f (A k)) (fun k ↦ f (B k)) (fun k ↦ f (C k)) j t := by
  cases t <;> simp

/-- Initial factor `s_0(s_1, x_1)` of a symbolic recurrence path: `1` when the first tag is
`tagNegC`, and `x₁` otherwise (`tagA` or `tagNegB`). -/
def compactS0 {R : Type*} [One R] (x₁ : R) (t : CompactBranchTag) : R :=
  if t = .tagNegC then 1 else x₁

/-- Definitional equation for `compactS0`. -/
theorem compactS0_def {R : Type*} [One R] (x₁ : R) (t : CompactBranchTag) :
    compactS0 x₁ t = if t = .tagNegC then 1 else x₁ := by rfl

/-- Evaluation of `compactS0` on `CompactBranchTag.tagA`. -/
@[simp, grind =]
theorem compactS0_tagA {R : Type*} [One R] (x₁ : R) : compactS0 x₁ .tagA = x₁ := by rfl

/-- Evaluation of `compactS0` on `CompactBranchTag.tagNegB`. -/
@[simp, grind =]
theorem compactS0_tagNegB {R : Type*} [One R] (x₁ : R) : compactS0 x₁ .tagNegB = x₁ := by rfl

/-- Evaluation of `compactS0` on `CompactBranchTag.tagNegC`. -/
@[simp, grind =]
theorem compactS0_tagNegC {R : Type*} [One R] (x₁ : R) : compactS0 x₁ .tagNegC = 1 := by rfl

/-- The symbolic path index set `\mathscr{A}_N`, consisting of tag sequences
`s : Fin (N - 1) → CompactBranchTag` satisfying `s (N - 2) ∈ {.tagNegB, .tagNegC}` when `N ≥ 2`
and, for `j + 1 < N - 1`, `s j = .tagA` when `s (j + 1) = .tagNegC` and
`s j ∈ {.tagNegB, .tagNegC}` otherwise. -/
def compactPathSet (N : ℕ) : Finset (Fin (N - 1) → CompactBranchTag) :=
  Finset.univ.filter fun s ↦
    (if h : 2 ≤ N then
      s ⟨N - 2, by omega⟩ = .tagNegB ∨ s ⟨N - 2, by omega⟩ = .tagNegC
    else True) ∧
    (∀ j : Fin (N - 1), if hj : j.1 + 1 < N - 1 then
      if s ⟨j.1 + 1, hj⟩ = .tagNegC then s j = .tagA
      else s j = .tagNegB ∨ s j = .tagNegC
    else True)

/-- Definitional equation for `compactPathSet`. -/
theorem compactPathSet_def (N : ℕ) :
    compactPathSet N =
      Finset.univ.filter fun s ↦
        (if h : 2 ≤ N then
          s ⟨N - 2, by omega⟩ = .tagNegB ∨ s ⟨N - 2, by omega⟩ = .tagNegC
        else True) ∧
        (∀ j : Fin (N - 1), if hj : j.1 + 1 < N - 1 then
          if s ⟨j.1 + 1, hj⟩ = .tagNegC then s j = .tagA
          else s j = .tagNegB ∨ s j = .tagNegC
        else True) := by rfl

/-- Membership characterization for `compactPathSet`. -/
@[grind =]
theorem mem_compactPathSet_iff {N : ℕ} {s : Fin (N - 1) → CompactBranchTag} :
    s ∈ compactPathSet N ↔
      (∀ h : 2 ≤ N,
        s ⟨N - 2, by omega⟩ = .tagNegB ∨ s ⟨N - 2, by omega⟩ = .tagNegC) ∧
      (∀ j : Fin (N - 1), ∀ hj : j.1 + 1 < N - 1,
        if s ⟨j.1 + 1, hj⟩ = .tagNegC then s j = .tagA
        else s j = .tagNegB ∨ s j = .tagNegC) := by
  rw [compactPathSet_def, Finset.mem_filter]; simp


end Papers.arxiv_2209_02873
