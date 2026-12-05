module

/- Source paper attribution (adapted work):
   Adapted from: Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, "Numerical Approximations
   for the Null Controllers of Structurally Damped Plate Dynamics", arXiv:2209.08486 (v1),
   https://arxiv.org/abs/2209.08486.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Structurally Damped Plate Block Matrices and Modal Semigroup Theory

Unified finite-dimensional matrix theory for structurally damped plate generators
`dampedPlateGenerator D rho = fromBlocks 0 D (-D) (-rho • D)` (for real symmetric `D` and `rho > 0`)
and the $2 \times 2$ scalar modal matrix `modalPlateMatrix lam rho`:

1. **$2 \times 2$ Modal Matrix & Uniform Lyapunov Decay**: dissipativity, explicit Lyapunov
   exponential decay `‖exp (s • M(lam, rho))‖₂ ≤ C_rho exp (-γ_rho lam s)`, and analyticity
   `‖M(lam, rho)^j exp (t • M(lam, rho))‖₂ ≤ E_{rho,j} / t^j`.
2. **Exact Modal Diagonalization (`rho > 2`)**: eigenvalues, similarity matrices, determinant,
   inverses, diagonalization, and closed-form exponential formula.
3. **Abstract Block Generator & Kalman Matrix**: Kalman invertibility, full rank `2 |ι|`, sharp
   inverse norm bound `‖K⁻¹‖₂ ≤ √(rho^2 + 1 + ‖D⁻¹‖₂^2)`, and spectral inverse bound
   `‖D⁻¹‖₂ ≤ lam₀⁻¹`.
4. **Dissipativity, Maximality, Contraction, Energy & IBP**: dissipativity, forward contraction
   `‖exp (t A)‖₂ ≤ 1` (`t ≥ 0`), negative-time non-contraction (`t < 0`), maximality
   (`IsUnit (lam • 1 - A)`), energy dissipation identity, and repaired IBP identity.
5. **Spectral Orthogonal Reduction**: orthogonal decoupling via `IsHermitian.eigenvectorUnitary`,
   uniform-in-`D` analyticity `(A3)`, and uniform exponential decay from eigenvalue lower bounds.
6. **Backward-Euler Implicit Block Matrix & Schur Complement**: unconditional `PosDef` Schur
   complement, explicit block inverse, and unique solvability for every `dt > 0`.

## Main declarations

- `Papers.arxiv_2209_08486.modalPlateMatrix`, `_def`, `_eq_smul`,
  `isDissipative_modalPlateMatrix`.
- `Papers.arxiv_2209_08486.modalDecayRate`, `modalDecayConst`, `modalAnalyticConst`,
  `l2_opNorm_exp_modalPlateMatrix_le`, `l2_opNorm_pow_mul_exp_modalPlateMatrix_le`.
- `Papers.arxiv_2209_08486.modalEigenvalue₁`, `modalEigenvalue₂`,
  `modalSimilarityMatrix`, `modalSimilarityMatrixInv`, `det_modalSimilarityMatrix`,
  `modalSimilarityMatrix_mul_inv`, `modalSimilarityMatrixInv_mul`,
  `modalPlateMatrix_mul_modalSimilarityMatrix`,
  `modalSimilarityMatrixInv_mul_modalPlateMatrix_mul`, `exp_smul_modalPlateMatrix_eq`.
- `Papers.arxiv_2209_08486.dampedPlateGenerator`, `dampedPlateInput`,
  `dampedPlateKalman`, `dampedPlateKalmanInv`, `finTwoProdEquivSum`,
  `dampedPlateKalman_mul_inv`, `dampedPlateKalmanInv_mul`, `dampedPlateKalman_inv`,
  `isUnit_dampedPlateKalman`, `rank_dampedPlateKalman`, `l2_opNorm_dampedPlateKalmanInv_le`,
  `l2_opNorm_inv_le_of_posDef_lower`.
- `Papers.arxiv_2209_08486.dotProduct_dampedPlateGenerator_self`,
  `inner_dampedPlateGenerator_self`, `isDissipative_dampedPlateGenerator`,
  `l2_opNorm_exp_dampedPlateGenerator_le_one`, `posDef_maximalityPoly`,
  `isUnit_smul_one_sub_dampedPlateGenerator`,
  `one_lt_l2_opNorm_exp_dampedPlateGenerator_of_neg`, `dampedPlate_energy_identity`,
  `dampedPlate_ibp_identity`.
- `Papers.arxiv_2209_08486.l2_opNorm_pow_mul_exp_dampedPlateGenerator_le`,
  `l2_opNorm_exp_dampedPlateGenerator_le_exp_decay`.
- `Papers.arxiv_2209_08486.backwardEulerBlockMatrix`, `backwardEulerSchur`,
  `posDef_backwardEulerSchur`, `isUnit_backwardEulerSchur`, `isUnit_backwardEulerBlockMatrix`,
  `existsUnique_backwardEuler_step`.

## Source correspondence

Sections 2–4 & 7 of `main.tex` (`arXiv:2209.08486v1`):
–, , , ,
, , , , ,
.

## Formalization Notes

1. Section 3 Step 1 (lines 681–682): `‖ρ x₁ + x₂‖² ≤ max(1, ρ) (‖x₁‖² + ‖x₂‖²)` omits the
   Cauchy–Schwarz factor and square on `ρ`; repaired to `(ρ² + 1)(‖x₁‖² + ‖x₂‖²)` in
   `l2_opNorm_dampedPlateKalmanInv_le`.
2. Section 3 Step 2a (line 715): `-ρ ‖D_N^{1/2} g‖` omits the square;
   `inner_dampedPlateGenerator_self` gives `-ρ * ‖(CFC.sqrt D) g‖ ^ 2`.
3. Section 3 Step 2b (lines 766–771): describes `{exp(t A_{FD,N})}` as a "group of contractions"
   over `t ∈ ℝ`; `l2_opNorm_exp_dampedPlateGenerator_le_one` handles `t ≥ 0` and
   `one_lt_l2_opNorm_exp_dampedPlateGenerator_of_neg` shows `1 < ‖exp(t A)‖` for `t < 0`.
4. Section 3 Step 2 (line 933): IBP of `-∫ ⟨z_t, v⟩` omits `+∫ ⟨z, v_t⟩ = +∫ ⟨D z, z⟩`; restored
   in `dampedPlate_ibp_identity`.
5. Section 4.1 (line 1076): states unique backward-Euler solvability only under `Δt < 1 / ρ`;
   `isUnit_backwardEulerBlockMatrix` and `existsUnique_backwardEuler_step` hold for all `Δt > 0`.
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2209_08486

/-! ### 1. The $2 \times 2$ Modal Plate Matrix and Uniform Lyapunov Decay -/

section ModalMatrix
/-- The $2 \times 2$ structurally damped plate modal matrix `[[0, lam], [-lam, -rho * lam]]`. -/
def modalPlateMatrix (lam rho : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, lam], ![-lam, -rho * lam]]
/-- Defining formula for `modalPlateMatrix`. -/
theorem modalPlateMatrix_def (lam rho : ℝ) :
    modalPlateMatrix lam rho = Matrix.of ![![0, lam], ![-lam, -rho * lam]] := rfl
@[simp, grind =] theorem modalPlateMatrix_zero_zero (lam rho : ℝ) :
    modalPlateMatrix lam rho 0 0 = 0 := rfl
@[simp, grind =] theorem modalPlateMatrix_zero_one (lam rho : ℝ) :
    modalPlateMatrix lam rho 0 1 = lam := rfl
@[simp, grind =] theorem modalPlateMatrix_one_zero (lam rho : ℝ) :
    modalPlateMatrix lam rho 1 0 = -lam := rfl
@[simp, grind =] theorem modalPlateMatrix_one_one (lam rho : ℝ) :
    modalPlateMatrix lam rho 1 1 = -rho * lam := rfl

/-- Scaling homogeneity of `modalPlateMatrix` in `lam`. -/
theorem modalPlateMatrix_eq_smul (lam rho : ℝ) :
    modalPlateMatrix lam rho = lam • modalPlateMatrix 1 rho := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]; ring
/-- Dissipativity of `modalPlateMatrix lam rho` for `0 ≤ lam` and `0 ≤ rho`. -/
theorem isDissipative_modalPlateMatrix {lam rho : ℝ} (hlam : 0 ≤ lam) (hrho : 0 ≤ rho) :
    (modalPlateMatrix lam rho).IsDissipative := by
  rw [Matrix.isDissipative_iff_dotProduct]
  intro v
  have h : v ⬝ᵥ modalPlateMatrix lam rho *ᵥ v = -rho * lam * v 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, modalPlateMatrix_zero_zero,
      modalPlateMatrix_zero_one, modalPlateMatrix_one_zero, modalPlateMatrix_one_one]
    ring
  rw [h]
  nlinarith [mul_nonneg hrho hlam, sq_nonneg (v 1)]
/-- Uniform exponential decay rate for `modalPlateMatrix 1 rho`. -/
def modalDecayRate (rho : ℝ) : ℝ := min (rho / 2) (1 / 2) / (2 + rho)
/-- Defining formula for `modalDecayRate`. -/
theorem modalDecayRate_def (rho : ℝ) :
    modalDecayRate rho = min (rho / 2) (1 / 2) / (2 + rho) := rfl
/-- Positivity of `modalDecayRate` for `rho > 0`. -/
theorem modalDecayRate_pos {rho : ℝ} (hrho : 0 < rho) : 0 < modalDecayRate rho :=
  div_pos (lt_min (half_pos hrho) (by norm_num)) (by linarith)
/-- Uniform exponential decay prefactor for `modalPlateMatrix 1 rho`. -/
def modalDecayConst (rho : ℝ) : ℝ := Real.sqrt (2 * (2 + rho))
/-- Defining formula for `modalDecayConst`. -/
theorem modalDecayConst_def (rho : ℝ) : modalDecayConst rho = Real.sqrt (2 * (2 + rho)) := rfl
/-- Positivity of `modalDecayConst` for `rho > 0`. -/
theorem modalDecayConst_pos {rho : ℝ} (hrho : 0 < rho) : 0 < modalDecayConst rho :=
  Real.sqrt_pos.mpr (by linarith)
/-- Uniform analyticity constant `E_{rho, j}` for `modalPlateMatrix`. -/
def modalAnalyticConst (rho : ℝ) (j : ℕ) : ℝ :=
  ‖modalPlateMatrix 1 rho‖ ^ j * modalDecayConst rho *
    ((j.factorial : ℝ) / modalDecayRate rho ^ j)
/-- Defining formula for `modalAnalyticConst`. -/
theorem modalAnalyticConst_def (rho : ℝ) (j : ℕ) :
    modalAnalyticConst rho j =
      ‖modalPlateMatrix 1 rho‖ ^ j * modalDecayConst rho *
        ((j.factorial : ℝ) / modalDecayRate rho ^ j) := rfl
private lemma l2_opNorm_modalPlateMatrix_one_pos (rho : ℝ) :
    0 < ‖modalPlateMatrix 1 rho‖ := by
  have h1 : (1 : ℝ) ≤ ‖modalPlateMatrix 1 rho‖ := by
    simpa [modalPlateMatrix_zero_one] using
      Matrix.norm_apply_le_l2_opNorm (modalPlateMatrix 1 rho) 0 1
  linarith
/-- Positivity of `modalAnalyticConst` for `rho > 0` and `j : ℕ`. -/
theorem modalAnalyticConst_pos {rho : ℝ} (hrho : 0 < rho) (j : ℕ) :
    0 < modalAnalyticConst rho j :=
  mul_pos
    (mul_pos (pow_pos (l2_opNorm_modalPlateMatrix_one_pos rho) j) (modalDecayConst_pos hrho))
    (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) (pow_pos (modalDecayRate_pos hrho) j))

private lemma hasDerivAt_exp_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) *ᵥ v))
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) t := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hd : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L) x)
      (L (NormedSpace.exp (t • L) x)) t := by
    have h1 := (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t x)
    rw [ContinuousLinearMap.mul_def] at h1
    simpa [ContinuousLinearMap.comp_apply] using h1
  let e : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv
  have hcomp := e.hasFDerivAt.comp_hasDerivAt t hd
  have hfn1 : (⇑e ∘ fun s : ℝ ↦ NormedSpace.exp (s • L) x) =
      fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v := funext fun s ↦ by
    change (NormedSpace.exp (s • L) x).ofLp = NormedSpace.exp (s • A) *ᵥ v
    rw [← Matrix.toEuclideanCLM_exp_smul]; rfl
  have hfn2 : e (L (NormedSpace.exp (t • L) x)) = A *ᵥ (NormedSpace.exp (t • A) *ᵥ v) := by
    change (L (NormedSpace.exp (t • L) x)).ofLp = A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)
    rw [← Matrix.toEuclideanCLM_exp_smul]; rfl
  rwa [hfn1, hfn2] at hcomp

private lemma hasDerivAt_exp_smul_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A) *ᵥ v) i)
      ((A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) i) t :=
  (hasDerivAt_pi.mp (hasDerivAt_exp_smul_mulVec A v t)) i

private lemma lyapunov_modal_unit_decay {rho s : ℝ} (hrho : 0 < rho) (hs : 0 ≤ s)
    (v₀ : Fin 2 → ℝ) :
    (NormedSpace.exp (s • modalPlateMatrix 1 rho) *ᵥ v₀) 0 ^ 2 +
      (NormedSpace.exp (s • modalPlateMatrix 1 rho) *ᵥ v₀) 1 ^ 2 ≤
      (2 * (2 + rho)) * Real.exp (-2 * modalDecayRate rho * s) * (v₀ 0 ^ 2 + v₀ 1 ^ 2) := by
  let M := modalPlateMatrix 1 rho
  let x : ℝ → ℝ := fun u ↦ (NormedSpace.exp (u • M) *ᵥ v₀) 0
  let y : ℝ → ℝ := fun u ↦ (NormedSpace.exp (u • M) *ᵥ v₀) 1
  let c : ℝ := min (rho / 2) (1 / 2)
  let V : ℝ → ℝ := fun u ↦ (1 + c * rho) * x u ^ 2 + 2 * c * x u * y u + y u ^ 2
  have hc_pos : 0 < c := lt_min (half_pos hrho) (by norm_num)
  have hc_le_half : c ≤ 1 / 2 := min_le_right _ _
  have hc_le_rho_half : c ≤ rho / 2 := min_le_left _ _
  have hdx : ∀ u : ℝ, HasDerivAt x (y u) u := fun u ↦ by
    refine (hasDerivAt_exp_smul_mulVec_apply M v₀ 0 u).congr_deriv ?_
    simp [M, mulVec, dotProduct, Fin.sum_univ_two, y]
  have hdy : ∀ u : ℝ, HasDerivAt y (-x u - rho * y u) u := fun u ↦ by
    refine (hasDerivAt_exp_smul_mulVec_apply M v₀ 1 u).congr_deriv ?_
    simp [M, mulVec, dotProduct, Fin.sum_univ_two, x, y]; ring
  have hdV : ∀ u : ℝ, HasDerivAt V (-2 * c * x u ^ 2 - 2 * (rho - c) * y u ^ 2) u := fun u ↦ by
    have h1 : HasDerivAt (fun u ↦ (1 + c * rho) * x u ^ 2)
        ((1 + c * rho) * ((2 : ℕ) * x u ^ 1 * y u)) u := ((hdx u).pow 2).const_mul (1 + c * rho)
    have h2 : HasDerivAt (fun u ↦ 2 * c * (x u * y u))
        (2 * c * (y u * y u + x u * (-x u - rho * y u))) u :=
      ((hdx u).mul (hdy u)).const_mul (2 * c)
    have h3 : HasDerivAt (fun u ↦ y u ^ 2) ((2 : ℕ) * y u ^ 1 * (-x u - rho * y u)) u :=
      (hdy u).pow 2
    have hsum : HasDerivAt (fun u ↦ (1 + c * rho) * x u ^ 2 + 2 * c * (x u * y u) + y u ^ 2)
        (-2 * c * x u ^ 2 - 2 * (rho - c) * y u ^ 2) u :=
      ((h1.add h2).add h3).congr_deriv (by ring)
    have hfun : (fun u ↦ (1 + c * rho) * x u ^ 2 + 2 * c * (x u * y u) + y u ^ 2) = V := by
      funext u; dsimp only [V]; ring
    rwa [hfun] at hsum
  have hV_lower : ∀ u : ℝ, (1 / 2 : ℝ) * (x u ^ 2 + y u ^ 2) ≤ V u := fun u ↦ by
    have hdiff : V u - (1 / 2 : ℝ) * (x u ^ 2 + y u ^ 2) =
        c * (x u + y u) ^ 2 + (1 / 2 + c * rho - c) * x u ^ 2 + (1 / 2 - c) * y u ^ 2 := by
      dsimp only [V]; ring
    have ha : 0 ≤ c * (x u + y u) ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
    have hb : 0 ≤ (1 / 2 + c * rho - c) * x u ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
    have hd' : 0 ≤ (1 / 2 - c) * y u ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hV_upper : ∀ u : ℝ, V u ≤ (2 + rho) * (x u ^ 2 + y u ^ 2) := fun u ↦ by
    have h2xy : 2 * c * x u * y u ≤ c * (x u ^ 2 + y u ^ 2) := by
      nlinarith [sq_nonneg (x u - y u)]
    have hcrho : c * rho ≤ (1 / 2 : ℝ) * rho := by nlinarith
    dsimp only [V]; nlinarith [sq_nonneg (x u), sq_nonneg (y u)]
  let α : ℝ := 2 * modalDecayRate rho
  have hα_mul : α * (2 + rho) = 2 * c := by
    dsimp only [α, c]; rw [modalDecayRate_def]
    field_simp [show (2 + rho : ℝ) ≠ 0 by linarith]
  have hrate : ∀ u : ℝ, -2 * c * x u ^ 2 - 2 * (rho - c) * y u ^ 2 ≤ -α * V u := fun u ↦ by
    have h1 : α * V u ≤ 2 * c * (x u ^ 2 + y u ^ 2) := by
      have hα0 : 0 ≤ α := mul_nonneg zero_le_two (modalDecayRate_pos hrho).le
      calc α * V u ≤ α * ((2 + rho) * (x u ^ 2 + y u ^ 2)) :=
            mul_le_mul_of_nonneg_left (hV_upper u) hα0
        _ = (α * (2 + rho)) * (x u ^ 2 + y u ^ 2) := by ring
        _ = 2 * c * (x u ^ 2 + y u ^ 2) := by rw [hα_mul]
    nlinarith [sq_nonneg (y u)]
  let G : ℝ → ℝ := fun u ↦ Real.exp (α * u) * V u
  have hdG : ∀ u : ℝ, HasDerivAt G
      (Real.exp (α * u) * (α * V u + (-2 * c * x u ^ 2 - 2 * (rho - c) * y u ^ 2))) u :=
    fun u ↦ by
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (α * u)) (Real.exp (α * u) * α) u := by
        have hcomp := (Real.hasDerivAt_exp (α * u)).comp u ((hasDerivAt_id u).const_mul α)
        exact hcomp.congr_deriv (by ring)
      exact (hexp.mul (hdV u)).congr_deriv (by ring)
  have hG_anti : G s ≤ G 0 :=
    antitone_of_deriv_nonpos (fun u ↦ (hdG u).differentiableAt) (fun u ↦ by
      rw [(hdG u).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hrate u])) hs
  have hVs_le : V s ≤ Real.exp (-α * s) * V 0 := by
    rw [show G 0 = V 0 by simp [G]] at hG_anti
    have hcancel : Real.exp (-α * s) * Real.exp (α * s) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc V s = (Real.exp (-α * s) * Real.exp (α * s)) * V s := by rw [hcancel, one_mul]
      _ = Real.exp (-α * s) * (Real.exp (α * s) * V s) := by ring
      _ ≤ Real.exp (-α * s) * V 0 := mul_le_mul_of_nonneg_left hG_anti (Real.exp_pos _).le
  have hV0_le : V 0 ≤ (2 + rho) * (v₀ 0 ^ 2 + v₀ 1 ^ 2) := by
    simpa only [show x 0 = v₀ 0 by simp [x], show y 0 = v₀ 1 by simp [y]] using hV_upper 0
  have hexp_eq : Real.exp (-α * s) = Real.exp (-2 * modalDecayRate rho * s) := by
    congr 1; dsimp only [α]; ring
  rw [hexp_eq] at hVs_le
  have hmain : (1 / 2 : ℝ) * (x s ^ 2 + y s ^ 2) ≤
      Real.exp (-2 * modalDecayRate rho * s) * ((2 + rho) * (v₀ 0 ^ 2 + v₀ 1 ^ 2)) :=
    (hV_lower s).trans (hVs_le.trans (mul_le_mul_of_nonneg_left hV0_le (Real.exp_pos _).le))
  change x s ^ 2 + y s ^ 2 ≤ _; linarith

/-- Uniform-for-all-`rho > 0` exponential decay of the $2 \times 2$ modal semigroup. -/
theorem l2_opNorm_exp_modalPlateMatrix_le {lam rho s : ℝ}
    (hlam : 0 ≤ lam) (hrho : 0 < rho) (hs : 0 ≤ s) :
    ‖NormedSpace.exp (s • modalPlateMatrix lam rho)‖ ≤
      modalDecayConst rho * Real.exp (-modalDecayRate rho * lam * s) := by
  rw [modalPlateMatrix_eq_smul, smul_smul, ← Matrix.l2_opNorm_toEuclideanCLM]
  have hC : 0 ≤ modalDecayConst rho * Real.exp (-modalDecayRate rho * lam * s) :=
    mul_nonneg (modalDecayConst_pos hrho).le (Real.exp_pos _).le
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg v))).mp ?_
  have hvec : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (NormedSpace.exp ((s * lam) • modalPlateMatrix 1 rho)) v‖ ^ 2 =
      (NormedSpace.exp ((s * lam) • modalPlateMatrix 1 rho) *ᵥ v.ofLp) 0 ^ 2 +
        (NormedSpace.exp ((s * lam) • modalPlateMatrix 1 rho) *ᵥ v.ofLp) 1 ^ 2 := by
    rw [Matrix.toEuclideanCLM_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Matrix.toLpLin_apply]
  have hnormv : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hsqC : (modalDecayConst rho * Real.exp (-modalDecayRate rho * lam * s)) ^ 2 =
      (2 * (2 + rho)) * Real.exp (-2 * modalDecayRate rho * (s * lam)) := by
    rw [mul_pow, modalDecayConst_def, Real.sq_sqrt (by linarith : 0 ≤ 2 * (2 + rho)),
      sq, ← Real.exp_add]
    congr 2; ring
  rw [hvec, mul_pow, hsqC, hnormv]
  exact lyapunov_modal_unit_decay hrho (mul_nonneg hs hlam) v.ofLp

/-- Uniform-in-`lam` analyticity estimate for all derivative orders `j : ℕ`. -/
theorem l2_opNorm_pow_mul_exp_modalPlateMatrix_le {lam rho t : ℝ}
    (hlam : 0 < lam) (hrho : 0 < rho) (ht : 0 < t) (j : ℕ) :
    ‖modalPlateMatrix lam rho ^ j * NormedSpace.exp (t • modalPlateMatrix lam rho)‖ ≤
      modalAnalyticConst rho j / t ^ j := by
  have hpow : ‖modalPlateMatrix lam rho ^ j‖ ≤ lam ^ j * ‖modalPlateMatrix 1 rho‖ ^ j := by
    rw [modalPlateMatrix_eq_smul, smul_pow, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hlam.le j)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam.le j)
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_pow]
    induction j with
    | zero => simp only [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      have hmul' :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (modalPlateMatrix 1 rho) ^ k).opNorm_comp_le
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (modalPlateMatrix 1 rho))
      rw [← ContinuousLinearMap.mul_def] at hmul'
      exact hmul'.trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have hexp := l2_opNorm_exp_modalPlateMatrix_le hlam.le hrho ht.le
  set γ := modalDecayRate rho
  have hγ : 0 < γ := modalDecayRate_pos hrho
  set u := γ * lam * t
  have hu : 0 ≤ u := by positivity
  have hpoly : u ^ j * Real.exp (-u) ≤ (j.factorial : ℝ) := by
    have hfac : u ^ j / (j.factorial : ℝ) ≤ Real.exp u := by
      simpa [Real.exp_eq_exp_ℝ] using Real.pow_div_factorial_le_exp (x := u) hu j
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    rw [div_le_iff₀ hfac_pos] at hfac
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
    linarith
  have hkey : lam ^ j * Real.exp (-γ * lam * t) ≤ ((j.factorial : ℝ) / γ ^ j) / t ^ j := by
    rw [div_div, le_div_iff₀ (mul_pos (pow_pos hγ j) (pow_pos ht j))]
    have hlhs : lam ^ j * Real.exp (-γ * lam * t) * (γ ^ j * t ^ j) = u ^ j * Real.exp (-u) := by
      have h1 : u ^ j = γ ^ j * lam ^ j * t ^ j := by dsimp only [u]; rw [mul_pow, mul_pow]
      rw [h1, show -γ * lam * t = -u by dsimp only [u]; ring]; ring
    rw [hlhs]; exact hpoly
  calc ‖modalPlateMatrix lam rho ^ j * NormedSpace.exp (t • modalPlateMatrix lam rho)‖
      ≤ ‖modalPlateMatrix lam rho ^ j‖ * ‖NormedSpace.exp (t • modalPlateMatrix lam rho)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (lam ^ j * ‖modalPlateMatrix 1 rho‖ ^ j) *
          (modalDecayConst rho * Real.exp (-γ * lam * t)) :=
        mul_le_mul hpow hexp (norm_nonneg _)
          (mul_nonneg (pow_nonneg hlam.le j) (pow_nonneg (norm_nonneg _) j))
    _ = ‖modalPlateMatrix 1 rho‖ ^ j * modalDecayConst rho *
          (lam ^ j * Real.exp (-γ * lam * t)) := by ring
    _ ≤ ‖modalPlateMatrix 1 rho‖ ^ j * modalDecayConst rho *
          (((j.factorial : ℝ) / γ ^ j) / t ^ j) :=
        mul_le_mul_of_nonneg_left hkey
          (mul_nonneg (pow_nonneg (norm_nonneg _) j) (modalDecayConst_pos hrho).le)
    _ = modalAnalyticConst rho j / t ^ j := by rw [modalAnalyticConst_def]; ring

end ModalMatrix

/-! ### 2. Exact Overdamped Modal Diagonalization (`ρ > 2`) -/

section ModalDiagonalization
/-- First overdamped eigenvalue `-(lam / 2) * (rho + sqrt (rho^2 - 4))`. -/
def modalEigenvalue₁ (lam rho : ℝ) : ℝ := -(lam / 2) * (rho + Real.sqrt (rho ^ 2 - 4))
private lemma modalEigenvalue₁_def (lam rho : ℝ) :
    modalEigenvalue₁ lam rho = -(lam / 2) * (rho + Real.sqrt (rho ^ 2 - 4)) := rfl
/-- Second overdamped eigenvalue `-(lam / 2) * (rho - sqrt (rho^2 - 4))`. -/
def modalEigenvalue₂ (lam rho : ℝ) : ℝ := -(lam / 2) * (rho - Real.sqrt (rho ^ 2 - 4))
private lemma modalEigenvalue₂_def (lam rho : ℝ) :
    modalEigenvalue₂ lam rho = -(lam / 2) * (rho - Real.sqrt (rho ^ 2 - 4)) := rfl
/-- Eigenvector similarity matrix `S` for `modalPlateMatrix lam rho` (`rho > 2`). -/
def modalSimilarityMatrix (rho : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![
    ![-(rho / 2) + Real.sqrt (rho ^ 2 - 4) / 2, -(rho / 2) - Real.sqrt (rho ^ 2 - 4) / 2],
    ![1, 1]]
/-- Defining formula for `modalSimilarityMatrix`. -/
theorem modalSimilarityMatrix_def (rho : ℝ) :
    modalSimilarityMatrix rho = Matrix.of ![
      ![-(rho / 2) + Real.sqrt (rho ^ 2 - 4) / 2, -(rho / 2) - Real.sqrt (rho ^ 2 - 4) / 2],
      ![1, 1]] := rfl
@[simp, grind =] theorem modalSimilarityMatrix_zero_zero (rho : ℝ) :
    modalSimilarityMatrix rho 0 0 = -(rho / 2) + Real.sqrt (rho ^ 2 - 4) / 2 := rfl
@[simp, grind =] theorem modalSimilarityMatrix_zero_one (rho : ℝ) :
    modalSimilarityMatrix rho 0 1 = -(rho / 2) - Real.sqrt (rho ^ 2 - 4) / 2 := rfl
@[simp, grind =] theorem modalSimilarityMatrix_one_zero (rho : ℝ) :
    modalSimilarityMatrix rho 1 0 = 1 := rfl
@[simp, grind =] theorem modalSimilarityMatrix_one_one (rho : ℝ) :
    modalSimilarityMatrix rho 1 1 = 1 := rfl
/-- Explicit inverse `S⁻¹` of `modalSimilarityMatrix rho` (`rho > 2`). -/
def modalSimilarityMatrixInv (rho : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (rho ^ 2 - 4))⁻¹ • Matrix.of ![
    ![1, (rho + Real.sqrt (rho ^ 2 - 4)) / 2],
    ![-1, -(rho - Real.sqrt (rho ^ 2 - 4)) / 2]]
/-- Defining formula for `modalSimilarityMatrixInv`. -/
theorem modalSimilarityMatrixInv_def (rho : ℝ) :
    modalSimilarityMatrixInv rho = (Real.sqrt (rho ^ 2 - 4))⁻¹ • Matrix.of ![
      ![1, (rho + Real.sqrt (rho ^ 2 - 4)) / 2],
      ![-1, -(rho - Real.sqrt (rho ^ 2 - 4)) / 2]] := rfl
@[simp, grind =] theorem modalSimilarityMatrixInv_zero_zero (rho : ℝ) :
    modalSimilarityMatrixInv rho 0 0 = (Real.sqrt (rho ^ 2 - 4))⁻¹ := by
  simp [modalSimilarityMatrixInv_def]
@[simp, grind =] theorem modalSimilarityMatrixInv_zero_one (rho : ℝ) :
    modalSimilarityMatrixInv rho 0 1 =
      (Real.sqrt (rho ^ 2 - 4))⁻¹ * ((rho + Real.sqrt (rho ^ 2 - 4)) / 2) := by
  simp [modalSimilarityMatrixInv_def]
@[simp, grind =] theorem modalSimilarityMatrixInv_one_zero (rho : ℝ) :
    modalSimilarityMatrixInv rho 1 0 = -(Real.sqrt (rho ^ 2 - 4))⁻¹ := by
  simp [modalSimilarityMatrixInv_def]
@[simp, grind =] theorem modalSimilarityMatrixInv_one_one (rho : ℝ) :
    modalSimilarityMatrixInv rho 1 1 =
      (Real.sqrt (rho ^ 2 - 4))⁻¹ * (-(rho - Real.sqrt (rho ^ 2 - 4)) / 2) := by
  simp [modalSimilarityMatrixInv_def]
/-- The determinant of `modalSimilarityMatrix rho` equals `√(rho² - 4)`. -/
theorem det_modalSimilarityMatrix (rho : ℝ) :
    (modalSimilarityMatrix rho).det = Real.sqrt (rho ^ 2 - 4) := by
  rw [Matrix.det_fin_two]
  simp only [modalSimilarityMatrix_zero_zero, modalSimilarityMatrix_zero_one,
    modalSimilarityMatrix_one_zero, modalSimilarityMatrix_one_one]; ring

/-- Right inverse identity `S * S⁻¹ = 1` for `rho > 2`. -/
theorem modalSimilarityMatrix_mul_inv {rho : ℝ} (hrho : 2 < rho) :
    modalSimilarityMatrix rho * modalSimilarityMatrixInv rho = 1 := by
  have hne : Real.sqrt (rho ^ 2 - 4) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hsq : Real.sqrt (rho ^ 2 - 4) ^ 2 = rho ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      modalSimilarityMatrix_zero_zero, modalSimilarityMatrix_zero_one,
      modalSimilarityMatrix_one_zero, modalSimilarityMatrix_one_one,
      modalSimilarityMatrixInv_zero_zero, modalSimilarityMatrixInv_zero_one,
      modalSimilarityMatrixInv_one_zero, modalSimilarityMatrixInv_one_one] <;>
    (field_simp [hne]; nlinarith [hsq])

/-- Left inverse identity `S⁻¹ * S = 1` for `rho > 2`. -/
theorem modalSimilarityMatrixInv_mul {rho : ℝ} (hrho : 2 < rho) :
    modalSimilarityMatrixInv rho * modalSimilarityMatrix rho = 1 := by
  have hne : Real.sqrt (rho ^ 2 - 4) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hsq : Real.sqrt (rho ^ 2 - 4) ^ 2 = rho ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      modalSimilarityMatrix_zero_zero, modalSimilarityMatrix_zero_one,
      modalSimilarityMatrix_one_zero, modalSimilarityMatrix_one_one,
      modalSimilarityMatrixInv_zero_zero, modalSimilarityMatrixInv_zero_one,
      modalSimilarityMatrixInv_one_zero, modalSimilarityMatrixInv_one_one] <;>
    (field_simp [hne]; nlinarith [hsq])

/-- Eigenpair identity `M(lam, rho) * S = S * diag(eta₁, eta₂)` for `rho > 2`. -/
theorem modalPlateMatrix_mul_modalSimilarityMatrix {rho : ℝ} (hrho : 2 < rho) (lam : ℝ) :
    modalPlateMatrix lam rho * modalSimilarityMatrix rho =
      modalSimilarityMatrix rho *
        Matrix.diagonal ![modalEigenvalue₁ lam rho, modalEigenvalue₂ lam rho] := by
  have hsq : Real.sqrt (-4 + rho ^ 2) ^ 2 = rho ^ 2 - 4 := by
    rw [show (-4 + rho ^ 2 : ℝ) = rho ^ 2 - 4 by ring]
    exact Real.sq_sqrt (by nlinarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      modalPlateMatrix_zero_zero, modalPlateMatrix_zero_one,
      modalPlateMatrix_one_zero, modalPlateMatrix_one_one,
      modalSimilarityMatrix_zero_zero, modalSimilarityMatrix_zero_one,
      modalSimilarityMatrix_one_zero, modalSimilarityMatrix_one_one,
      modalEigenvalue₁_def, modalEigenvalue₂_def]
  · ring_nf; rw [hsq]; ring
  · ring_nf; rw [hsq]; ring
  · ring
  · ring

/-- Similarity diagonalization `S⁻¹ * M(lam, rho) * S = diag(eta₁, eta₂)` for `rho > 2`. -/
theorem modalSimilarityMatrixInv_mul_modalPlateMatrix_mul {rho : ℝ} (hrho : 2 < rho) (lam : ℝ) :
    modalSimilarityMatrixInv rho * modalPlateMatrix lam rho * modalSimilarityMatrix rho =
      Matrix.diagonal ![modalEigenvalue₁ lam rho, modalEigenvalue₂ lam rho] := by
  rw [Matrix.mul_assoc, modalPlateMatrix_mul_modalSimilarityMatrix hrho lam,
    ← Matrix.mul_assoc, modalSimilarityMatrixInv_mul hrho, Matrix.one_mul]

/-- Closed-form matrix exponential of `t • modalPlateMatrix lam rho` for `rho > 2`. -/
theorem exp_smul_modalPlateMatrix_eq {rho : ℝ} (hrho : 2 < rho) (lam t : ℝ) :
    NormedSpace.exp (t • modalPlateMatrix lam rho) =
      modalSimilarityMatrix rho *
        Matrix.diagonal ![Real.exp (modalEigenvalue₁ lam rho * t),
          Real.exp (modalEigenvalue₂ lam rho * t)] *
        modalSimilarityMatrixInv rho := by
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    ⟨modalSimilarityMatrix rho, modalSimilarityMatrixInv rho,
      modalSimilarityMatrix_mul_inv hrho, modalSimilarityMatrixInv_mul hrho⟩
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![modalEigenvalue₁ lam rho, modalEigenvalue₂ lam rho]
  have hM : modalPlateMatrix lam rho =
      (u : Matrix (Fin 2) (Fin 2) ℝ) * D * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
    change modalPlateMatrix lam rho = modalSimilarityMatrix rho * D * modalSimilarityMatrixInv rho
    dsimp only [D]
    rw [← modalSimilarityMatrixInv_mul_modalPlateMatrix_mul hrho lam]
    simp only [Matrix.mul_assoc, modalSimilarityMatrix_mul_inv hrho, Matrix.mul_one]
    rw [← Matrix.mul_assoc, modalSimilarityMatrix_mul_inv hrho, Matrix.one_mul]
  have hconj : t • modalPlateMatrix lam rho =
      (u : Matrix (Fin 2) (Fin 2) ℝ) * (t • D) * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hM, Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, Matrix.exp_units_conj]
  change modalSimilarityMatrix rho * NormedSpace.exp (t • D) * modalSimilarityMatrixInv rho = _
  congr 2
  have hsmul : t • D =
      Matrix.diagonal ![modalEigenvalue₁ lam rho * t, modalEigenvalue₂ lam rho * t] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, mul_comm]
  rw [hsmul, Matrix.exp_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]

end ModalDiagonalization

/-! ### 3. Abstract Block Damped Plate Generator, Kalman Matrix, and Norm Bounds -/

section AbstractPlateGenerator

/-- The structurally damped plate block generator `[[0, D], [-D, -rho • D]]`. -/
def dampedPlateGenerator {ι : Type*} (D : Matrix ι ι ℝ) (rho : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 D (-D) (-rho • D)

/-- Defining formula for `dampedPlateGenerator`. -/
theorem dampedPlateGenerator_def {ι : Type*} (D : Matrix ι ι ℝ) (rho : ℝ) :
    dampedPlateGenerator D rho = Matrix.fromBlocks 0 D (-D) (-rho • D) := rfl

/-- The control input matrix `[0; I]` for the damped plate system. -/
def dampedPlateInput (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) ι ℝ := Matrix.fromRows 0 1

/-- Defining formula for `dampedPlateInput`. -/
theorem dampedPlateInput_def (ι : Type*) [DecidableEq ι] :
    dampedPlateInput ι = Matrix.fromRows 0 1 := rfl

/-- The $2 \times 2$ block Kalman matrix `[[0, D], [I, -rho • D]]` for index `k = 1`. -/
def dampedPlateKalman {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) (rho : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 D 1 (-rho • D)

/-- Defining formula for `dampedPlateKalman`. -/
theorem dampedPlateKalman_def {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) (rho : ℝ) :
    dampedPlateKalman D rho = Matrix.fromBlocks 0 D 1 (-rho • D) := rfl

/-- Explicit inverse `[[rho • I, I], [D⁻¹, 0]]` of `dampedPlateKalman D rho`. -/
def dampedPlateKalmanInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (rho : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (rho • 1) 1 D⁻¹ 0

/-- Defining formula for `dampedPlateKalmanInv`. -/
theorem dampedPlateKalmanInv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (rho : ℝ) :
    dampedPlateKalmanInv D rho = Matrix.fromBlocks (rho • 1) 1 D⁻¹ 0 := rfl

/-- Canonical equivalence `Fin 2 × ι ≃ ι ⊕ ι` identifying `k = 1` Kalman columns with block
sum indices. -/
def finTwoProdEquivSum (ι : Type*) : Fin 2 × ι ≃ ι ⊕ ι where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun s := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i)) s
  left_inv p := by rcases p with ⟨k, i⟩; fin_cases k <;> rfl
  right_inv s := by cases s <;> rfl

/-- Defining formula for `finTwoProdEquivSum`. -/
theorem finTwoProdEquivSum_def (ι : Type*) (p : Fin 2 × ι) :
    finTwoProdEquivSum ι p = if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2 := rfl

@[simp, grind =] theorem finTwoProdEquivSum_zero (ι : Type*) (i : ι) :
    finTwoProdEquivSum ι (0, i) = Sum.inl i := rfl

@[simp, grind =] theorem finTwoProdEquivSum_one (ι : Type*) (i : ι) :
    finTwoProdEquivSum ι (1, i) = Sum.inr i := rfl

@[simp, grind =] theorem finTwoProdEquivSum_symm_inl (ι : Type*) (i : ι) :
    (finTwoProdEquivSum ι).symm (Sum.inl i) = (0, i) := rfl

@[simp, grind =] theorem finTwoProdEquivSum_symm_inr (ι : Type*) (i : ι) :
    (finTwoProdEquivSum ι).symm (Sum.inr i) = (1, i) := rfl

section KalmanAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product `A(D, rho) * B` equals the second block column `[D; -rho • D]` of the Kalman matrix. -/
theorem dampedPlateGenerator_mul_dampedPlateInput (D : Matrix ι ι ℝ) (rho : ℝ) :
    dampedPlateGenerator D rho * dampedPlateInput ι = Matrix.fromRows D (-rho • D) := by
  ext r c; cases r with
  | inl i =>
    simp [dampedPlateGenerator_def, dampedPlateInput_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks, Matrix.fromRows_apply_inl, Matrix.one_apply]
  | inr i =>
    simp [dampedPlateGenerator_def, dampedPlateInput_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks, Matrix.fromRows_apply_inr, Matrix.one_apply]

/-- Right inverse identity `K * K⁻¹ = 1` whenever `IsUnit D`. -/
theorem dampedPlateKalman_mul_inv {D : Matrix ι ι ℝ} (hD : IsUnit D) (rho : ℝ) :
    dampedPlateKalman D rho * dampedPlateKalmanInv D rho = 1 := by
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (Matrix.isUnit_iff_isUnit_det D |>.mp hD)
  rw [dampedPlateKalman_def, dampedPlateKalmanInv_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  congr 1 <;> simp [hDDinv]

/-- Left inverse identity `K⁻¹ * K = 1` whenever `IsUnit D`. -/
theorem dampedPlateKalmanInv_mul {D : Matrix ι ι ℝ} (hD : IsUnit D) (rho : ℝ) :
    dampedPlateKalmanInv D rho * dampedPlateKalman D rho = 1 := by
  have hDinvD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D (Matrix.isUnit_iff_isUnit_det D |>.mp hD)
  rw [dampedPlateKalmanInv_def, dampedPlateKalman_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  congr 1 <;> simp [hDinvD]

/-- Invertibility of `dampedPlateKalman D rho` whenever `IsUnit D`. -/
theorem isUnit_dampedPlateKalman {D : Matrix ι ι ℝ} (hD : IsUnit D) (rho : ℝ) :
    IsUnit (dampedPlateKalman D rho) :=
  ⟨⟨dampedPlateKalman D rho, dampedPlateKalmanInv D rho,
    dampedPlateKalman_mul_inv hD rho, dampedPlateKalmanInv_mul hD rho⟩, rfl⟩

/-- The inverse of `dampedPlateKalman D rho` equals `dampedPlateKalmanInv D rho`. -/
theorem dampedPlateKalman_inv {D : Matrix ι ι ℝ} (hD : IsUnit D) (rho : ℝ) :
    (dampedPlateKalman D rho)⁻¹ = dampedPlateKalmanInv D rho :=
  Matrix.inv_eq_right_inv (dampedPlateKalman_mul_inv hD rho)

/-- Full Kalman rank `(dampedPlateKalman D rho).rank = 2 * Fintype.card ι` whenever `IsUnit D`. -/
theorem rank_dampedPlateKalman {D : Matrix ι ι ℝ} (hD : IsUnit D) (rho : ℝ) :
    (dampedPlateKalman D rho).rank = 2 * Fintype.card ι := by
  rw [Matrix.rank_of_isUnit _ (isUnit_dampedPlateKalman hD rho), Fintype.card_sum, two_mul]

/-- Sharp operator-norm bound `‖K⁻¹‖₂ ≤ √(rho² + 1 + ‖D⁻¹‖₂²)`. -/
theorem l2_opNorm_dampedPlateKalmanInv_le (D : Matrix ι ι ℝ) (rho : ℝ) :
    ‖dampedPlateKalmanInv D rho‖ ≤ Real.sqrt (rho ^ 2 + 1 + ‖D⁻¹‖ ^ 2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
  let x₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ x (Sum.inl i))
  let x₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ x (Sum.inr i))
  have hx_sq : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
  have hAx_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (dampedPlateKalmanInv D rho) x‖ ^ 2 =
      ‖rho • x₁ + x₂‖ ^ 2 + ‖(D⁻¹).toEuclideanLin x₁‖ ^ 2 := by
    rw [Matrix.toEuclideanCLM_apply, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show ((dampedPlateKalmanInv D rho).toEuclideanLin x) (Sum.inl i) = (rho • x₁ + x₂) i by
        simp [dampedPlateKalmanInv_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply, x₁, x₂]]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show ((dampedPlateKalmanInv D rho).toEuclideanLin x) (Sum.inr i) =
          ((D⁻¹).toEuclideanLin x₁) i by
        simp [dampedPlateKalmanInv_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Matrix.fromBlocks, x₁]]
  have h1 : ‖rho • x₁ + x₂‖ ^ 2 ≤ (rho ^ 2 + 1) * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
    have htri : ‖rho • x₁ + x₂‖ ≤ |rho| * ‖x₁‖ + ‖x₂‖ := by
      calc ‖rho • x₁ + x₂‖ ≤ ‖rho • x₁‖ + ‖x₂‖ := norm_add_le _ _
        _ = |rho| * ‖x₁‖ + ‖x₂‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hcs : (|rho| * ‖x₁‖ + ‖x₂‖) ^ 2 ≤ (rho ^ 2 + 1) * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x₁‖ - |rho| * ‖x₂‖), sq_abs rho]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have h2 : ‖(D⁻¹).toEuclideanLin x₁‖ ^ 2 ≤ ‖D⁻¹‖ ^ 2 * ‖x₁‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec D⁻¹ x₁) 2
    rw [mul_pow] at hsq; simpa [Matrix.toLpLin_apply] using hsq
  have h3 : ‖D⁻¹‖ ^ 2 * ‖x₁‖ ^ 2 ≤ ‖D⁻¹‖ ^ 2 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  rw [hAx_sq, mul_pow, Real.sq_sqrt (by positivity), hx_sq]; linarith

/-- Spectral coercivity inverse norm bound: `lam₀ * ‖x‖² ≤ ⟪x, D x⟫` implies `‖D⁻¹‖₂ ≤ lam₀⁻¹`. -/
theorem l2_opNorm_inv_le_of_posDef_lower {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hlow : ∀ x : EuclideanSpace ℝ ι, lam₀ * ‖x‖ ^ 2 ≤ ⟪x, D.toEuclideanLin x⟫_ℝ) :
    ‖D⁻¹‖ ≤ lam₀⁻¹ := by
  have hDDinv : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D (Matrix.isUnit_iff_isUnit_det D |>.mp hD.isUnit)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam₀.le) fun y ↦ ?_
  let x : EuclideanSpace ℝ ι := (D⁻¹).toEuclideanLin y
  have hDx : D.toEuclideanLin x = y := by
    have hmul : (D * D⁻¹).toEuclideanLin y = y := by rw [hDDinv]; simp [Matrix.toEuclideanLin]
    simpa [x, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hmul
  have h1 : lam₀ * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ :=
    (hlow x).trans (by rw [hDx]; exact real_inner_le_norm x y)
  by_cases hx : ‖x‖ = 0
  · change ‖x‖ ≤ lam₀⁻¹ * ‖y‖
    rw [hx]; exact mul_nonneg (inv_nonneg.mpr hlam₀.le) (norm_nonneg y)
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have h2 : lam₀ * ‖x‖ ≤ ‖y‖ := by nlinarith
    change ‖x‖ ≤ lam₀⁻¹ * ‖y‖; rw [inv_mul_eq_div, le_div_iff₀ hlam₀]; linarith

end KalmanAlgebra

/-! ### 4. Dissipativity, Maximality, Contraction, Energy and IBP Identities -/

section DissipativityAndMaximality

variable {ι : Type*} [Fintype ι]

/-- Quadratic form of `dampedPlateGenerator D rho` for symmetric `D`. -/
theorem dotProduct_dampedPlateGenerator_self {D : Matrix ι ι ℝ} (hD : D.IsSymm) (rho : ℝ)
    (f g : ι → ℝ) :
    Sum.elim f g ⬝ᵥ dampedPlateGenerator D rho *ᵥ Sum.elim f g = -rho * (g ⬝ᵥ D *ᵥ g) := by
  have hsym : f ⬝ᵥ D *ᵥ g = g ⬝ᵥ D *ᵥ f := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hD.eq, dotProduct_comm]
  have hexp : Sum.elim f g ⬝ᵥ dampedPlateGenerator D rho *ᵥ Sum.elim f g =
      f ⬝ᵥ D *ᵥ g - g ⬝ᵥ D *ᵥ f - rho * (g ⬝ᵥ D *ᵥ g) := by
    rw [dampedPlateGenerator_def, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, zero_add, Matrix.neg_mulVec, Matrix.smul_mulVec,
      dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    have hs1 : ∑ x : ι, f x * (D *ᵥ Sum.elim f g ∘ Sum.inr) x = f ⬝ᵥ D *ᵥ g := rfl
    have hs2 : ∑ x : ι, g x * (D *ᵥ Sum.elim f g ∘ Sum.inl) x = g ⬝ᵥ D *ᵥ f := rfl
    have hmul : ∀ x : ι, g x * (-rho * (D *ᵥ Sum.elim f g ∘ Sum.inr) x) =
        -rho * (g x * (D *ᵥ g) x) := fun x ↦ by
      change g x * (-rho * (D *ᵥ g) x) = -rho * (g x * (D *ᵥ g) x); ring
    have hs3 : ∑ x : ι, g x * (-rho * (D *ᵥ Sum.elim f g ∘ Sum.inr) x) =
        -rho * (g ⬝ᵥ D *ᵥ g) := by simp_rw [hmul, ← Finset.mul_sum]; rfl
    rw [hs1, hs2, hs3]
    simp only [dotProduct]
    ring
  rw [hexp, hsym]; ring

variable [DecidableEq ι]

/-- Inner-product dissipativity identity using `CFC.sqrt D` for positive-semidefinite `D`. -/
theorem inner_dampedPlateGenerator_self {D : Matrix ι ι ℝ} (hD : D.PosSemidef) (rho : ℝ)
    (f g : ι → ℝ) :
    ⟪WithLp.toLp 2 (Sum.elim f g),
        (dampedPlateGenerator D rho).toEuclideanLin (WithLp.toLp 2 (Sum.elim f g))⟫_ℝ =
      -rho * ‖(CFC.sqrt D).toEuclideanLin (WithLp.toLp 2 g)‖ ^ 2 := by
  have hsym : D.IsSymm := hD.isHermitian
  have hinner : ⟪WithLp.toLp 2 (Sum.elim f g),
      (dampedPlateGenerator D rho).toEuclideanLin (WithLp.toLp 2 (Sum.elim f g))⟫_ℝ =
      Sum.elim f g ⬝ᵥ dampedPlateGenerator D rho *ᵥ Sum.elim f g := by
    simpa only [Matrix.toEuclideanCLM_apply] using
      Matrix.inner_toEuclideanCLM (dampedPlateGenerator D rho)
        (WithLp.toLp 2 (Sum.elim f g)) (WithLp.toLp 2 (Sum.elim f g))
  rw [hinner, dotProduct_dampedPlateGenerator_self hsym rho f g]
  congr 1
  let gx : EuclideanSpace ℝ ι := WithLp.toLp 2 g
  have hsq : ‖(CFC.sqrt D).toEuclideanLin gx‖ ^ 2 = g ⬝ᵥ D *ᵥ g := by
    rw [← real_inner_self_eq_norm_sq]
    have h1 := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin D (1 : Matrix ι ι ℝ) gx
    simp only [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, Matrix.mul_one, CFC.sqrt_mul_sqrt_self D hD.nonneg] at h1
    have h2 : (Matrix.toLpLin 2 2 (1 : Matrix ι ι ℝ)) ((Matrix.toLpLin 2 2 (CFC.sqrt D)) gx) =
        (Matrix.toLpLin 2 2 (CFC.sqrt D)) gx := by simp
    have h3 : ⟪(CFC.sqrt D).toEuclideanLin gx, (CFC.sqrt D).toEuclideanLin gx⟫_ℝ =
        ⟪gx, D.toEuclideanLin gx⟫_ℝ := by simpa [Matrix.toEuclideanLin, h2] using h1
    rw [h3]; simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM D gx gx
  exact hsq.symm

/-- `dampedPlateGenerator D rho` is dissipative whenever `D.PosSemidef` and `0 ≤ rho`. -/
theorem isDissipative_dampedPlateGenerator {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    {rho : ℝ} (hrho : 0 ≤ rho) :
    (dampedPlateGenerator D rho).IsDissipative := by
  rw [Matrix.isDissipative_iff_dotProduct]
  intro v
  have hsym : D.IsSymm := hD.isHermitian
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext x; cases x <;> rfl
  rw [hv, dotProduct_dampedPlateGenerator_self hsym rho]
  have hnonneg : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
    simpa [star_trivial] using hD.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
  nlinarith

/-- Forward-time contraction bound `‖exp (t • A(D, rho))‖₂ ≤ 1` for `t ≥ 0`. -/
theorem l2_opNorm_exp_dampedPlateGenerator_le_one {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    {rho : ℝ} (hrho : 0 ≤ rho) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • dampedPlateGenerator D rho)‖ ≤ 1 :=
  Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mp
    (isDissipative_dampedPlateGenerator hD hrho) t ht

/-- Positive definiteness of `lam² • 1 + D² + (rho * lam) • D` for `D.PosDef` and `rho, lam > 0`. -/
theorem posDef_maximalityPoly {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {rho lam : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) :
    (lam ^ 2 • (1 : Matrix ι ι ℝ) + D ^ 2 + (rho * lam) • D).PosDef := by
  have h1 : (lam ^ 2 • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hlam)
  have h2 : (D ^ 2).PosSemidef := by
    rw [sq]
    have hpos := Matrix.posSemidef_conjTranspose_mul_self D
    rwa [hD.isHermitian.eq] at hpos
  exact (h1.add_posSemidef h2).add (hD.smul (mul_pos hrho hlam))

/-- Maximality: `lam • 1 - dampedPlateGenerator D rho` is invertible for `D.PosDef`, `rho > 0`,
`lam > 0`. -/
theorem isUnit_smul_one_sub_dampedPlateGenerator {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {rho lam : ℝ} (hrho : 0 < rho) (hlam : 0 < lam) :
    IsUnit (lam • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) - dampedPlateGenerator D rho) := by
  let P : Matrix ι ι ℝ := lam ^ 2 • (1 : Matrix ι ι ℝ) + D ^ 2 + (rho * lam) • D
  have hPunit : IsUnit P := (posDef_maximalityPoly hD hrho hlam).isUnit
  have hPPinv : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P (Matrix.isUnit_iff_isUnit_det P |>.mp hPunit)
  let M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    lam • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) - dampedPlateGenerator D rho
  have hM : M = Matrix.fromBlocks (lam • 1) (-D) D (lam • 1 + rho • D) := by
    ext a b; cases a <;> cases b <;>
      simp [M, dampedPlateGenerator_def, Matrix.fromBlocks, Matrix.one_apply]
  let Minv : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    Matrix.fromBlocks (lam⁻¹ • (1 - D ^ 2 * P⁻¹)) (D * P⁻¹) (-(D * P⁻¹)) (lam • P⁻¹)
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hleft : M * Minv = 1 := by
    rw [hM]; dsimp only [Minv]; rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hlam_ne,
        one_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, ← sq]; abel
    · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, ← Matrix.smul_mul]; simp
    · have hsub : D * (lam⁻¹ • (1 - D ^ 2 * P⁻¹)) + (lam • 1 + rho • D) * (-(D * P⁻¹)) =
          lam⁻¹ • (D * (1 - (D ^ 2 + lam ^ 2 • (1 : Matrix ι ι ℝ) + (rho * lam) • D) * P⁻¹)) := by
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, Matrix.mul_neg, smul_sub, smul_add, smul_smul,
          sq, Matrix.mul_assoc]
        rw [show lam⁻¹ * (lam * lam) = lam by field_simp [hlam_ne],
          show lam⁻¹ * (rho * lam) = rho by field_simp [hlam_ne]]; abel
      rw [hsub, show D ^ 2 + lam ^ 2 • (1 : Matrix ι ι ℝ) + (rho * lam) • D = P by
        dsimp only [P]; abel, hPPinv, sub_self, Matrix.mul_zero, smul_zero]
    · have hcalc : D * (D * P⁻¹) + (lam • 1 + rho • D) * (lam • P⁻¹) =
          (lam ^ 2 • (1 : Matrix ι ι ℝ) + D ^ 2 + (rho * lam) • D) * P⁻¹ := by
        simp only [Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
          sq, Matrix.mul_assoc]
        have hs1 : lam • (lam • P⁻¹) = (lam * lam) • P⁻¹ := by rw [smul_smul]
        have hs2 : lam • (rho • (D * P⁻¹)) = (rho * lam) • (D * P⁻¹) := by
          rw [smul_smul, mul_comm]
        rw [smul_add, hs1, hs2]; abel
      rw [hcalc]; exact hPPinv
  exact ⟨⟨M, Minv, hleft, mul_eq_one_comm.mp hleft⟩, rfl⟩

/-- Negative-time non-contraction: `1 < ‖exp (t • A(D, rho))‖₂` for `t < 0` when `[Nonempty ι]`,
`D.PosDef`, and `rho > 0`. -/
theorem one_lt_l2_opNorm_exp_dampedPlateGenerator_of_neg [Nonempty ι]
    {D : Matrix ι ι ℝ} (hD : D.PosDef) {rho t : ℝ} (hrho : 0 < rho) (ht : t < 0) :
    1 < ‖NormedSpace.exp (t • dampedPlateGenerator D rho)‖ := by
  let A := dampedPlateGenerator D rho
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let v : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (Sum.elim 0 (Pi.single i₀ 1))
  have hv_norm : ‖v‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp [v, Pi.single_apply]
  let f : ℝ → ℝ := fun s ↦ ‖(NormedSpace.exp (s • A)).toEuclideanLin v‖ ^ 2
  have hsym : D.IsSymm := hD.isHermitian
  have hderiv : ∀ s : ℝ, HasDerivAt f
      (2 * ⟪(NormedSpace.exp (s • A)).toEuclideanLin v,
        A.toEuclideanLin ((NormedSpace.exp (s • A)).toEuclideanLin v)⟫_ℝ) s :=
    fun s ↦ Matrix.hasDerivAt_norm_sq_exp_smul A v s
  have hderiv_nonpos : ∀ s : ℝ, deriv f s ≤ 0 := fun s ↦ by
    rw [(hderiv s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (Matrix.isDissipative_iff.mp (isDissipative_dampedPlateGenerator hD.posSemidef hrho.le) _)
  have hderiv0_neg : deriv f 0 < 0 := by
    rw [(hderiv 0).deriv, show (NormedSpace.exp ((0 : ℝ) • A)).toEuclideanLin v = v by
      simp [Matrix.toEuclideanLin]]
    have hinner : ⟪v, A.toEuclideanLin v⟫_ℝ = -rho * D i₀ i₀ := by
      have h1 : ⟪v, A.toEuclideanLin v⟫_ℝ =
          Sum.elim 0 (Pi.single i₀ (1 : ℝ)) ⬝ᵥ A *ᵥ Sum.elim 0 (Pi.single i₀ 1) := by
        simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM A v v
      rw [h1, dotProduct_dampedPlateGenerator_self hsym rho]; simp [Matrix.mulVec_single]
    rw [hinner]; nlinarith [hD.diag_pos (i := i₀)]
  have hf_cont_deriv : Continuous (deriv f) := by
    rw [show deriv f = fun s ↦ 2 * ⟪(NormedSpace.exp (s • A)).toEuclideanLin v,
        A.toEuclideanLin ((NormedSpace.exp (s • A)).toEuclideanLin v)⟫_ℝ from
      funext fun s ↦ (hderiv s).deriv]
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    have hpath : Continuous (fun s : ℝ ↦ (NormedSpace.exp (s • A)).toEuclideanLin v) := by
      rw [show (fun s : ℝ ↦ (NormedSpace.exp (s • A)).toEuclideanLin v) =
          fun s : ℝ ↦ NormedSpace.exp (s • L) v from funext fun s ↦ by
        change Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • A)) v = _
        rw [Matrix.toEuclideanCLM_exp_smul]]
      exact (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_exp_smul_const L s).continuousAt).clm_apply continuous_const
    exact continuous_const.mul (hpath.inner (L.continuous.comp hpath))
  have hftc : ∫ s in t..(0 : ℝ), deriv f s = f 0 - f t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hderiv s).deriv ▸ hderiv s)
      (hf_cont_deriv.intervalIntegrable t 0)
  have hint_neg : ∫ s in t..(0 : ℝ), deriv f s < 0 := by
    have hneg_pos : 0 < ∫ s in t..(0 : ℝ), -(deriv f s) :=
      intervalIntegral.integral_pos ht hf_cont_deriv.neg.continuousOn
        (fun s _ ↦ neg_nonneg.mpr (hderiv_nonpos s))
        ⟨0, Set.right_mem_Icc.mpr ht.le, neg_pos.mpr hderiv0_neg⟩
    rw [intervalIntegral.integral_neg] at hneg_pos; linarith
  have hf0 : f 0 = 1 := by simp [f, Matrix.toEuclideanLin, hv_norm]
  have hnorm_gt : 1 < ‖(NormedSpace.exp (t • A)).toEuclideanLin v‖ := by
    nlinarith [norm_nonneg ((NormedSpace.exp (t • A)).toEuclideanLin v)]
  have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A))).le_opNorm v
  rw [Matrix.l2_opNorm_toEuclideanCLM, hv_norm, mul_one, Matrix.toEuclideanCLM_apply] at hop
  exact hnorm_gt.trans_le hop

/-- Energy dissipation identity for homogeneous damped plate trajectories. -/
theorem dampedPlate_energy_identity {D : Matrix ι ι ℝ} (hD : D.IsSymm) (rho : ℝ)
    (v₀ z₀ : ι → ℝ) (t : ℝ) :
    let sol := fun s : ℝ ↦ NormedSpace.exp (s • dampedPlateGenerator D rho) *ᵥ Sum.elim v₀ z₀
    let v := fun s : ℝ ↦ sol s ∘ Sum.inl
    let z := fun s : ℝ ↦ sol s ∘ Sum.inr
    (1 / 2 : ℝ) * (v t ⬝ᵥ v t + z t ⬝ᵥ z t) + rho * ∫ s in (0 : ℝ)..t, z s ⬝ᵥ D *ᵥ z s =
      (1 / 2 : ℝ) * (v₀ ⬝ᵥ v₀ + z₀ ⬝ᵥ z₀) := by
  intro sol v z
  let A := dampedPlateGenerator D rho
  let x₀ : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (Sum.elim v₀ z₀)
  let E : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖(NormedSpace.exp (s • A)).toEuclideanLin x₀‖ ^ 2
  have hE_eq : ∀ s : ℝ, E s = (1 / 2 : ℝ) * (v s ⬝ᵥ v s + z s ⬝ᵥ z s) := fun s ↦ by
    dsimp only [E]; congr 1
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp only [Real.norm_eq_abs, sq_abs, dotProduct]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · change ((NormedSpace.exp (s • A)).toEuclideanLin x₀).ofLp (Sum.inl i) ^ 2 = v s i * v s i
      rw [sq]; rfl
    · change ((NormedSpace.exp (s • A)).toEuclideanLin x₀).ofLp (Sum.inr i) ^ 2 = z s i * z s i
      rw [sq]; rfl
  have hdE : ∀ s : ℝ, HasDerivAt E (-rho * (z s ⬝ᵥ D *ᵥ z s)) s := fun s ↦ by
    refine ((Matrix.hasDerivAt_norm_sq_exp_smul A x₀ s).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hinner : ⟪(NormedSpace.exp (s • A)).toEuclideanLin x₀,
        A.toEuclideanLin ((NormedSpace.exp (s • A)).toEuclideanLin x₀)⟫_ℝ =
        ((NormedSpace.exp (s • A)).toEuclideanLin x₀).ofLp ⬝ᵥ
          A *ᵥ ((NormedSpace.exp (s • A)).toEuclideanLin x₀).ofLp := by
      simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM A
        ((NormedSpace.exp (s • A)).toEuclideanLin x₀) ((NormedSpace.exp (s • A)).toEuclideanLin x₀)
    have hsol : ((NormedSpace.exp (s • A)).toEuclideanLin x₀).ofLp = Sum.elim (v s) (z s) := by
      ext k; cases k <;> rfl
    rw [hinner, hsol, dotProduct_dampedPlateGenerator_self hD rho]; ring
  have hsol_cont : Continuous sol := by
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    let e : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] (ι ⊕ ι → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (ι ⊕ ι → ℝ)).toContinuousLinearEquiv
    rw [show sol = fun s ↦ e (NormedSpace.exp (s • L) x₀) from funext fun s ↦ by
      change (NormedSpace.exp (s • A) *ᵥ Sum.elim v₀ z₀) = _
      rw [← Matrix.toEuclideanCLM_exp_smul]; rfl]
    exact e.continuous.comp ((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_exp_smul_const L s).continuousAt).clm_apply continuous_const)
  have hz_cont : Continuous (fun s : ℝ ↦ z s ⬝ᵥ D *ᵥ z s) := by
    have hz1 : Continuous z := continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp hsol_cont
    exact continuous_finsetSum Finset.univ fun i _ ↦ ((continuous_apply i).comp hz1).mul
      (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp hz1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
    (fun s _ ↦ hdE s) ((continuous_const.mul hz_cont).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul, hE_eq t, hE_eq 0,
    show v 0 = v₀ by ext i; simp [v, sol], show z 0 = z₀ by ext i; simp [z, sol]] at hftc
  linarith

/-- Repaired integration-by-parts identity restoring the `+ ∫ z ⬝ᵥ D *ᵥ z` term. -/
theorem dampedPlate_ibp_identity {D : Matrix ι ι ℝ} (hD : D.IsSymm) (rho : ℝ)
    (v₀ z₀ : ι → ℝ) (t : ℝ) :
    let sol := fun s : ℝ ↦ NormedSpace.exp (s • dampedPlateGenerator D rho) *ᵥ Sum.elim v₀ z₀
    let v := fun s : ℝ ↦ sol s ∘ Sum.inl
    let z := fun s : ℝ ↦ sol s ∘ Sum.inr
    ∫ s in (0 : ℝ)..t, v s ⬝ᵥ D *ᵥ v s =
      -(z t ⬝ᵥ v t - z₀ ⬝ᵥ v₀) + (∫ s in (0 : ℝ)..t, z s ⬝ᵥ D *ᵥ z s) -
        rho * ∫ s in (0 : ℝ)..t, z s ⬝ᵥ D *ᵥ v s := by
  intro sol v z
  let A := dampedPlateGenerator D rho
  have hsol_eq : ∀ s : ℝ, sol s = Sum.elim (v s) (z s) := fun s ↦ by ext k; cases k <;> rfl
  have hdv : ∀ s : ℝ, ∀ i : ι, HasDerivAt (fun u ↦ v u i) ((D *ᵥ z s) i) s := fun s i ↦ by
    refine (hasDerivAt_exp_smul_mulVec_apply A (Sum.elim v₀ z₀) (Sum.inl i) s).congr_deriv ?_
    change (A *ᵥ sol s) (Sum.inl i) = (D *ᵥ z s) i
    rw [hsol_eq s]; dsimp only [A]; rw [dampedPlateGenerator_def, Matrix.fromBlocks_mulVec]; simp
  have hdz : ∀ s : ℝ, ∀ i : ι,
      HasDerivAt (fun u ↦ z u i) ((-(D *ᵥ v s) - rho • (D *ᵥ z s)) i) s := fun s i ↦ by
    refine (hasDerivAt_exp_smul_mulVec_apply A (Sum.elim v₀ z₀) (Sum.inr i) s).congr_deriv ?_
    change (A *ᵥ sol s) (Sum.inr i) = _
    rw [hsol_eq s]; dsimp only [A]; rw [dampedPlateGenerator_def, Matrix.fromBlocks_mulVec]
    simp [Matrix.neg_mulVec, Matrix.smul_mulVec, sub_eq_add_neg]
  have hd_zv : ∀ s : ℝ, HasDerivAt (fun u ↦ z u ⬝ᵥ v u)
      (-(v s ⬝ᵥ D *ᵥ v s) - rho * (z s ⬝ᵥ D *ᵥ v s) + z s ⬝ᵥ D *ᵥ z s) s := fun s ↦ by
    refine (HasDerivAt.fun_sum fun i _ ↦ (hdz s i).mul (hdv s i)).congr_deriv ?_
    have hsym : D *ᵥ z s ⬝ᵥ v s = z s ⬝ᵥ D *ᵥ v s := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hD.eq, dotProduct_comm]
    have h1 : ∑ i : ι, ((-(D *ᵥ v s) - rho • (D *ᵥ z s)) i * v s i + z s i * (D *ᵥ z s) i) =
        -(D *ᵥ v s ⬝ᵥ v s) - rho * (D *ᵥ z s ⬝ᵥ v s) + z s ⬝ᵥ D *ᵥ z s := by
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Finset.mul_sum, sub_mul, neg_mul, mul_assoc]
    rw [h1, dotProduct_comm (D *ᵥ v s), hsym]
  have hsol_cont : Continuous sol := by
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    let x₀ : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (Sum.elim v₀ z₀)
    let e : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] (ι ⊕ ι → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (ι ⊕ ι → ℝ)).toContinuousLinearEquiv
    rw [show sol = fun s ↦ e (NormedSpace.exp (s • L) x₀) from funext fun s ↦ by
      change (NormedSpace.exp (s • A) *ᵥ Sum.elim v₀ z₀) = _
      rw [← Matrix.toEuclideanCLM_exp_smul]; rfl]
    exact e.continuous.comp ((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_exp_smul_const L s).continuousAt).clm_apply continuous_const)
  have hv_cont : Continuous v := continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).comp hsol_cont
  have hz_cont : Continuous z := continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp hsol_cont
  have hbilin : ∀ {p q : ℝ → ι → ℝ}, Continuous p → Continuous q →
      Continuous (fun s ↦ p s ⬝ᵥ D *ᵥ q s) := fun hp hq ↦
    continuous_finsetSum Finset.univ fun i _ ↦ ((continuous_apply i).comp hp).mul
      (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp hq))
  have hc1 := hbilin hv_cont hv_cont
  have hc2 := hbilin hz_cont hv_cont
  have hc3 := hbilin hz_cont hz_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
    (fun s _ ↦ hd_zv s)
    (((hc1.neg.sub (continuous_const.mul hc2)).add hc3).intervalIntegrable 0 t)
  rw [show v 0 = v₀ by ext i; simp [v, sol], show z 0 = z₀ by ext i; simp [z, sol]] at hftc
  have h1 : IntervalIntegrable (fun s ↦ -(v s ⬝ᵥ D *ᵥ v s)) MeasureTheory.volume 0 t :=
    hc1.neg.intervalIntegrable 0 t
  have h2 : IntervalIntegrable (fun s ↦ rho * (z s ⬝ᵥ D *ᵥ v s)) MeasureTheory.volume 0 t :=
    (continuous_const.mul hc2).intervalIntegrable 0 t
  have h3 : IntervalIntegrable (fun s ↦ z s ⬝ᵥ D *ᵥ z s) MeasureTheory.volume 0 t :=
    hc3.intervalIntegrable 0 t
  rw [intervalIntegral.integral_add (h1.sub h2) h3,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at hftc
  linarith

end DissipativityAndMaximality

/-! ### 5. Spectral Orthogonal Reduction, Uniform Analyticity, and Exponential Decay -/

section SpectralReduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def modalBlockDiag (lam : ι → ℝ) (rho : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  dampedPlateGenerator (Matrix.diagonal lam) rho

private lemma pow_modalBlockDiag (lam : ι → ℝ) (rho : ℝ) (j : ℕ) :
    ∀ a b : ι ⊕ ι,
      (modalBlockDiag lam rho ^ j) a b =
        match a, b with
        | Sum.inl i, Sum.inl k => if i = k then (modalPlateMatrix (lam i) rho ^ j) 0 0 else 0
        | Sum.inl i, Sum.inr k => if i = k then (modalPlateMatrix (lam i) rho ^ j) 0 1 else 0
        | Sum.inr i, Sum.inl k => if i = k then (modalPlateMatrix (lam i) rho ^ j) 1 0 else 0
        | Sum.inr i, Sum.inr k => if i = k then (modalPlateMatrix (lam i) rho ^ j) 1 1 else 0 := by
  induction j with
  | zero => intro a b; cases a <;> cases b <;> simp [Matrix.one_apply]
  | succ k ih =>
    intro a b; rw [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type]
    have h00 : ∀ x y : ι, modalBlockDiag lam rho (Sum.inl x) (Sum.inl y) = 0 := fun _ _ ↦ by
      simp [modalBlockDiag, dampedPlateGenerator_def, Matrix.fromBlocks]
    have h01 : ∀ x y : ι, modalBlockDiag lam rho (Sum.inl x) (Sum.inr y) =
        if x = y then lam x else 0 := fun x y ↦ by
      simp [modalBlockDiag, dampedPlateGenerator_def, Matrix.fromBlocks, Matrix.diagonal_apply]
    have h10 : ∀ x y : ι, modalBlockDiag lam rho (Sum.inr x) (Sum.inl y) =
        if x = y then -lam x else 0 := fun x y ↦ by
      simp only [modalBlockDiag, dampedPlateGenerator_def, Matrix.fromBlocks_apply₂₁,
        Matrix.neg_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    have h11 : ∀ x y : ι, modalBlockDiag lam rho (Sum.inr x) (Sum.inr y) =
        if x = y then -rho * lam x else 0 := fun x y ↦ by
      simp only [modalBlockDiag, dampedPlateGenerator_def, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, neg_mul]
      split_ifs <;> simp
    have hzero : ∀ (i m : ι) (f g : ι → ℝ), i ≠ m →
        ∑ x : ι, (if i = x then f i else 0) * (if x = m then g x else 0) = 0 := fun i m f g him ↦
      Finset.sum_eq_zero fun x _ ↦ by
        by_cases hix : i = x
        · subst hix; simp [him]
        · simp [hix]
    cases a <;> cases b <;> rename_i i m
    · simp only [ih, h00, h10, mul_zero, Finset.sum_const_zero, zero_add]
      by_cases him : i = m
      · subst him
        rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx.symm])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [him, ↓reduceIte]
        exact hzero i m (fun i ↦ (modalPlateMatrix (lam i) rho ^ k) 0 1) (fun x ↦ -lam x) him
    · simp only [ih, h01, h11]
      by_cases him : i = m
      · subst him; simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [him, ↓reduceIte]
        rw [hzero i m (fun i ↦ (modalPlateMatrix (lam i) rho ^ k) 0 0) lam him,
          hzero i m (fun i ↦ (modalPlateMatrix (lam i) rho ^ k) 0 1) (fun x ↦ -rho * lam x) him,
          add_zero]
    · simp only [ih, h00, h10, mul_zero, Finset.sum_const_zero, zero_add]
      by_cases him : i = m
      · subst him; simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [him, ↓reduceIte]
        exact hzero i m (fun i ↦ (modalPlateMatrix (lam i) rho ^ k) 1 1) (fun x ↦ -lam x) him
    · simp only [ih, h01, h11]
      by_cases him : i = m
      · subst him; simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [him, ↓reduceIte]
        rw [hzero i m (fun i ↦ (modalPlateMatrix (lam i) rho ^ k) 1 0) lam him,
          hzero i m (fun i ↦ (modalPlateMatrix (lam i) rho ^ k) 1 1) (fun x ↦ -rho * lam x) him,
          add_zero]

private lemma exp_smul_modalBlockDiag (lam : ι → ℝ) (rho t : ℝ) :
    ∀ a b : ι ⊕ ι,
      NormedSpace.exp (t • modalBlockDiag lam rho) a b =
        match a, b with
        | Sum.inl i, Sum.inl k =>
            if i = k then NormedSpace.exp (t • modalPlateMatrix (lam i) rho) 0 0 else 0
        | Sum.inl i, Sum.inr k =>
            if i = k then NormedSpace.exp (t • modalPlateMatrix (lam i) rho) 0 1 else 0
        | Sum.inr i, Sum.inl k =>
            if i = k then NormedSpace.exp (t • modalPlateMatrix (lam i) rho) 1 0 else 0
        | Sum.inr i, Sum.inr k =>
            if i = k then NormedSpace.exp (t • modalPlateMatrix (lam i) rho) 1 1 else 0 := by
  have hpow : ∀ n : ℕ, ∀ a b : ι ⊕ ι,
      ((t • modalBlockDiag lam rho) ^ n) a b =
        match a, b with
        | Sum.inl i, Sum.inl k =>
            if i = k then ((t • modalPlateMatrix (lam i) rho) ^ n) 0 0 else 0
        | Sum.inl i, Sum.inr k =>
            if i = k then ((t • modalPlateMatrix (lam i) rho) ^ n) 0 1 else 0
        | Sum.inr i, Sum.inl k =>
            if i = k then ((t • modalPlateMatrix (lam i) rho) ^ n) 1 0 else 0
        | Sum.inr i, Sum.inr k =>
            if i = k then ((t • modalPlateMatrix (lam i) rho) ^ n) 1 1 else 0 := by
    intro n a b; rw [smul_pow, Matrix.smul_apply, pow_modalBlockDiag]
    cases a <;> cases b <;> dsimp only <;> split_ifs <;> simp [smul_pow, Matrix.smul_apply]
  intro a b
  have hexp_eq : ∀ (r c : Fin 2) (i : ι),
      (∀ n : ℕ, ((t • modalBlockDiag lam rho) ^ n)
        (if r = 0 then Sum.inl i else Sum.inr i)
        (if c = 0 then Sum.inl i else Sum.inr i) =
          ((t • modalPlateMatrix (lam i) rho) ^ n) r c) →
      NormedSpace.exp (t • modalBlockDiag lam rho)
        (if r = 0 then Sum.inl i else Sum.inr i)
        (if c = 0 then Sum.inl i else Sum.inr i) =
          NormedSpace.exp (t • modalPlateMatrix (lam i) rho) r c :=
    fun r c i h ↦ Matrix.exp_apply_eq_of_forall_pow_apply_eq _ _ _ _ r c h
  have hexp_zero : ∀ u v : ι ⊕ ι,
      (∀ n : ℕ, ((t • modalBlockDiag lam rho) ^ n) u v = 0) →
      NormedSpace.exp (t • modalBlockDiag lam rho) u v = 0 := fun u v h ↦ by
    refine (Matrix.exp_series_hasSum_exp_apply (t • modalBlockDiag lam rho) u v).unique ?_
    rw [show (fun n : ℕ ↦ (n.factorial⁻¹ : ℚ) • ((t • modalBlockDiag lam rho) ^ n) u v) =
        fun _ ↦ 0 from funext fun n ↦ by simp [h n]]
    exact hasSum_zero
  cases a <;> cases b <;> rename_i i k
  · by_cases hik : i = k
    · subst hik; simpa using hexp_eq 0 0 i fun n ↦ by simpa using hpow n (Sum.inl i) (Sum.inl i)
    · simpa [hik] using hexp_zero (Sum.inl i) (Sum.inl k) fun n ↦ by simp [hpow n, hik]
  · by_cases hik : i = k
    · subst hik; simpa using hexp_eq 0 1 i fun n ↦ by simpa using hpow n (Sum.inl i) (Sum.inr i)
    · simpa [hik] using hexp_zero (Sum.inl i) (Sum.inr k) fun n ↦ by simp [hpow n, hik]
  · by_cases hik : i = k
    · subst hik; simpa using hexp_eq 1 0 i fun n ↦ by simpa using hpow n (Sum.inr i) (Sum.inl i)
    · simpa [hik] using hexp_zero (Sum.inr i) (Sum.inl k) fun n ↦ by simp [hpow n, hik]
  · by_cases hik : i = k
    · subst hik; simpa using hexp_eq 1 1 i fun n ↦ by simpa using hpow n (Sum.inr i) (Sum.inr i)
    · simpa [hik] using hexp_zero (Sum.inr i) (Sum.inr k) fun n ↦ by simp [hpow n, hik]

private lemma l2_opNorm_blockModal_le (B : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (hM : ∀ a b : ι ⊕ ι, M a b =
      match a, b with
      | Sum.inl i, Sum.inl k => if i = k then B i 0 0 else 0
      | Sum.inl i, Sum.inr k => if i = k then B i 0 1 else 0
      | Sum.inr i, Sum.inl k => if i = k then B i 1 0 else 0
      | Sum.inr i, Sum.inr k => if i = k then B i 1 1 else 0)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ i : ι, ‖B i‖ ≤ C) :
    ‖M‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp ?_
  rw [Matrix.toEuclideanCLM_apply, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, mul_pow,
    EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let xi : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x (Sum.inl i), x (Sum.inr i)]
  have h1 : (M.toEuclideanLin x) (Sum.inl i) = ((B i).toEuclideanLin xi) 0 := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hM,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, xi,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : (M.toEuclideanLin x) (Sum.inr i) = ((B i).toEuclideanLin xi) 1 := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hM,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, xi,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hnorm_lhs : ‖(M.toEuclideanLin x) (Sum.inl i)‖ ^ 2 +
      ‖(M.toEuclideanLin x) (Sum.inr i)‖ ^ 2 = ‖(B i).toEuclideanLin xi‖ ^ 2 := by
    rw [h1, h2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hnorm_xi : ‖xi‖ ^ 2 = ‖x (Sum.inl i)‖ ^ 2 + ‖x (Sum.inr i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [xi]
  have hBi_sq : ‖(B i).toEuclideanLin xi‖ ^ 2 ≤ C ^ 2 * ‖xi‖ ^ 2 := by
    have hle : ‖(B i).toEuclideanLin xi‖ ≤ C * ‖xi‖ := by
      have hsub : ‖(B i).toEuclideanLin xi‖ ≤ ‖B i‖ * ‖xi‖ := by
        simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec (B i) xi
      exact hsub.trans (mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _))
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [hnorm_lhs, ← hnorm_xi]; exact hBi_sq

private lemma dampedPlateGenerator_spectral_conj {D : Matrix ι ι ℝ} (hD : D.IsHermitian)
    (rho : ℝ) :
    let U : Matrix ι ι ℝ := hD.eigenvectorUnitary
    let Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks U 0 0 U
    Q ∈ Matrix.unitaryGroup (ι ⊕ ι) ℝ ∧
      dampedPlateGenerator D rho = Q * modalBlockDiag hD.eigenvalues rho * star Q := by
  let U : Matrix ι ι ℝ := hD.eigenvectorUnitary
  let Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks U 0 0 U
  have hUstar : star U * U = 1 := Unitary.coe_star_mul_self hD.eigenvectorUnitary
  have hQstar : star Q = Matrix.fromBlocks (star U) 0 0 (star U) := by
    change Qᵀ = Matrix.fromBlocks Uᵀ 0 0 Uᵀ; rw [Matrix.fromBlocks_transpose]; simp
  have hQmem : Q ∈ Matrix.unitaryGroup (ι ⊕ ι) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', hQstar, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> simp [hUstar]
  refine ⟨hQmem, ?_⟩
  have hDspec : D = U * Matrix.diagonal hD.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hD.spectral_theorem
  rw [dampedPlateGenerator_def, modalBlockDiag, dampedPlateGenerator_def, hQstar,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  change Matrix.fromBlocks 0 D (-D) (-rho • D) =
    Matrix.fromBlocks (-0) ((U * Matrix.diagonal hD.eigenvalues + -rho • 0) * star U)
      (-(U * Matrix.diagonal hD.eigenvalues * star U))
      (-rho • (U * Matrix.diagonal hD.eigenvalues * star U))
  simp [← hDspec]

private lemma l2_opNorm_unitary_conj {Q M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (ι ⊕ ι) ℝ) :
    ‖Q * M * star Q‖ = ‖M‖ := by
  have hQ1 : ‖Q‖ ≤ 1 := by
    have hsq : ‖Q‖ * ‖Q‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
        Unitary.star_mul_self_of_mem hQ]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg Q]
  have hQs1 : ‖star Q‖ ≤ 1 := by
    rwa [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
  refine le_antisymm ?_ ?_
  · calc ‖Q * M * star Q‖ ≤ ‖Q * M‖ * ‖star Q‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Q‖ * ‖M‖) * ‖star Q‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖M‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hQ1 (norm_nonneg _)) hQs1 (norm_nonneg _)
            (by positivity)
      _ = ‖M‖ := by ring
  · have hback : M = star Q * (Q * M * star Q) * Q := by
      calc M = 1 * M * 1 := by simp
        _ = (star Q * Q) * M * (star Q * Q) := by rw [Unitary.star_mul_self_of_mem hQ]
        _ = star Q * (Q * M * star Q) * Q := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hback]
    calc ‖star Q * (Q * M * star Q) * Q‖ ≤ ‖star Q * (Q * M * star Q)‖ * ‖Q‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖star Q‖ * ‖Q * M * star Q‖) * ‖Q‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Q * M * star Q‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hQs1 (norm_nonneg _)) hQ1 (norm_nonneg _)
            (by positivity)
      _ = ‖Q * M * star Q‖ := by ring

private lemma modalBlockDiag_mul_exp_apply (lam : ι → ℝ) (rho t : ℝ) (j : ℕ) :
    ∀ a b : ι ⊕ ι,
      (modalBlockDiag lam rho ^ j * NormedSpace.exp (t • modalBlockDiag lam rho)) a b =
        match a, b with
        | Sum.inl i, Sum.inl k =>
            if i = k then (modalPlateMatrix (lam i) rho ^ j *
              NormedSpace.exp (t • modalPlateMatrix (lam i) rho)) 0 0 else 0
        | Sum.inl i, Sum.inr k =>
            if i = k then (modalPlateMatrix (lam i) rho ^ j *
              NormedSpace.exp (t • modalPlateMatrix (lam i) rho)) 0 1 else 0
        | Sum.inr i, Sum.inl k =>
            if i = k then (modalPlateMatrix (lam i) rho ^ j *
              NormedSpace.exp (t • modalPlateMatrix (lam i) rho)) 1 0 else 0
        | Sum.inr i, Sum.inr k =>
            if i = k then (modalPlateMatrix (lam i) rho ^ j *
              NormedSpace.exp (t • modalPlateMatrix (lam i) rho)) 1 1 else 0 := by
  intro a b; rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [pow_modalBlockDiag, exp_smul_modalBlockDiag]
  have hzero : ∀ (i k : ι) (f₁ f₂ g₁ g₂ : ι → ℝ), i ≠ k →
      (∑ x : ι, (if i = x then f₁ i else 0) * (if x = k then g₁ x else 0)) +
      (∑ x : ι, (if i = x then f₂ i else 0) * (if x = k then g₂ x else 0)) = 0 := by
    intro i k f₁ f₂ g₁ g₂ hik
    have h1 : ∑ x : ι, (if i = x then f₁ i else 0) * (if x = k then g₁ x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        by_cases h : i = x
        · subst h; simp [hik]
        · simp [h]
    have h2 : ∑ x : ι, (if i = x then f₂ i else 0) * (if x = k then g₂ x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        by_cases h : i = x
        · subst h; simp [hik]
        · simp [h]
    rw [h1, h2, add_zero]
  cases a <;> cases b <;> rename_i i k
  · by_cases hik : i = k
    · subst hik; simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [hik, ↓reduceIte]
      exact hzero i k
        (fun i ↦ (modalPlateMatrix (lam i) rho ^ j) 0 0)
        (fun i ↦ (modalPlateMatrix (lam i) rho ^ j) 0 1)
        (fun x ↦ NormedSpace.exp (t • modalPlateMatrix (lam x) rho) 0 0)
        (fun x ↦ NormedSpace.exp (t • modalPlateMatrix (lam x) rho) 1 0) hik
  · by_cases hik : i = k
    · subst hik; simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [hik, ↓reduceIte]
      exact hzero i k
        (fun i ↦ (modalPlateMatrix (lam i) rho ^ j) 0 0)
        (fun i ↦ (modalPlateMatrix (lam i) rho ^ j) 0 1)
        (fun x ↦ NormedSpace.exp (t • modalPlateMatrix (lam x) rho) 0 1)
        (fun x ↦ NormedSpace.exp (t • modalPlateMatrix (lam x) rho) 1 1) hik
  · by_cases hik : i = k
    · subst hik; simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [hik, ↓reduceIte]
      exact hzero i k
        (fun i ↦ (modalPlateMatrix (lam i) rho ^ j) 1 0)
        (fun i ↦ (modalPlateMatrix (lam i) rho ^ j) 1 1)
        (fun x ↦ NormedSpace.exp (t • modalPlateMatrix (lam x) rho) 0 0)
        (fun x ↦ NormedSpace.exp (t • modalPlateMatrix (lam x) rho) 1 0) hik
  · by_cases hik : i = k
    · subst hik; simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [hik, ↓reduceIte]
      exact hzero i k
        (fun i ↦ (modalPlateMatrix (lam i) rho ^ j) 1 0)
        (fun i ↦ (modalPlateMatrix (lam i) rho ^ j) 1 1)
        (fun x ↦ NormedSpace.exp (t • modalPlateMatrix (lam x) rho) 0 1)
        (fun x ↦ NormedSpace.exp (t • modalPlateMatrix (lam x) rho) 1 1) hik

/-- Uniform-in-`D` analyticity estimate `(A3)` for all `j : ℕ`, `D.PosDef`, `rho > 0`, `t > 0`. -/
theorem l2_opNorm_pow_mul_exp_dampedPlateGenerator_le {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {rho t : ℝ} (hrho : 0 < rho) (ht : 0 < t) (j : ℕ) :
    ‖dampedPlateGenerator D rho ^ j * NormedSpace.exp (t • dampedPlateGenerator D rho)‖ ≤
      modalAnalyticConst rho j / t ^ j := by
  obtain ⟨hQmem, hconj⟩ := dampedPlateGenerator_spectral_conj hD.isHermitian rho
  let U : Matrix ι ι ℝ := hD.isHermitian.eigenvectorUnitary
  let Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks U 0 0 U
  let Qu : (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)ˣ := Unitary.toUnits ⟨Q, hQmem⟩
  let M0 := modalBlockDiag hD.isHermitian.eigenvalues rho
  have hpow_conj : dampedPlateGenerator D rho ^ j = Q * M0 ^ j * star Q := by
    rw [hconj]; induction j with
    | zero => simp only [pow_zero, Matrix.mul_one]; exact (Unitary.mul_star_self_of_mem hQmem).symm
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star Q) Q, Unitary.star_mul_self_of_mem hQmem, Matrix.one_mul]
  have hexp_conj : NormedSpace.exp (t • dampedPlateGenerator D rho) =
      Q * NormedSpace.exp (t • M0) * star Q := by
    have hsmul : t • dampedPlateGenerator D rho = (Qu : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
        (t • M0) * (↑Qu⁻¹ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
      rw [hconj, Matrix.mul_smul, Matrix.smul_mul]; rfl
    rw [hsmul, Matrix.exp_units_conj]; rfl
  have hprod : dampedPlateGenerator D rho ^ j * NormedSpace.exp (t • dampedPlateGenerator D rho) =
      Q * (M0 ^ j * NormedSpace.exp (t • M0)) * star Q := by
    rw [hpow_conj, hexp_conj]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star Q) Q, Unitary.star_mul_self_of_mem hQmem, Matrix.one_mul]
  rw [hprod, l2_opNorm_unitary_conj hQmem]
  exact l2_opNorm_blockModal_le
    (fun i ↦ modalPlateMatrix (hD.isHermitian.eigenvalues i) rho ^ j *
      NormedSpace.exp (t • modalPlateMatrix (hD.isHermitian.eigenvalues i) rho))
    (M0 ^ j * NormedSpace.exp (t • M0))
    (modalBlockDiag_mul_exp_apply hD.isHermitian.eigenvalues rho t j)
    (div_nonneg (modalAnalyticConst_pos hrho j).le (pow_nonneg ht.le j))
    (fun i ↦ l2_opNorm_pow_mul_exp_modalPlateMatrix_le (hD.eigenvalues_pos i) hrho ht j)

/-- Uniform exponential decay of `exp (t • A(D, rho))` from an eigenvalue lower bound `lam₀`. -/
theorem l2_opNorm_exp_dampedPlateGenerator_le_exp_decay {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {lam₀ : ℝ} (hlow : ∀ i : ι, lam₀ ≤ hD.isHermitian.eigenvalues i)
    {rho t : ℝ} (hrho : 0 < rho) (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • dampedPlateGenerator D rho)‖ ≤
      modalDecayConst rho * Real.exp (-modalDecayRate rho * lam₀ * t) := by
  obtain ⟨hQmem, hconj⟩ := dampedPlateGenerator_spectral_conj hD.isHermitian rho
  let U : Matrix ι ι ℝ := hD.isHermitian.eigenvectorUnitary
  let Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks U 0 0 U
  let Qu : (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)ˣ := Unitary.toUnits ⟨Q, hQmem⟩
  let M0 := modalBlockDiag hD.isHermitian.eigenvalues rho
  have hexp_conj : NormedSpace.exp (t • dampedPlateGenerator D rho) =
      Q * NormedSpace.exp (t • M0) * star Q := by
    have hsmul : t • dampedPlateGenerator D rho = (Qu : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *
        (t • M0) * (↑Qu⁻¹ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
      rw [hconj, Matrix.mul_smul, Matrix.smul_mul]; rfl
    rw [hsmul, Matrix.exp_units_conj]; rfl
  rw [hexp_conj, l2_opNorm_unitary_conj hQmem]
  refine l2_opNorm_blockModal_le
    (fun i ↦ NormedSpace.exp (t • modalPlateMatrix (hD.isHermitian.eigenvalues i) rho))
    (NormedSpace.exp (t • M0)) (exp_smul_modalBlockDiag hD.isHermitian.eigenvalues rho t)
    (mul_nonneg (modalDecayConst_pos hrho).le (Real.exp_pos _).le) fun i ↦ ?_
  refine (l2_opNorm_exp_modalPlateMatrix_le (hD.eigenvalues_pos i).le hrho ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (modalDecayConst_pos hrho).le)
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hlow i) (modalDecayRate_pos hrho).le) ht
  linarith

end SpectralReduction

/-! ### 6. Backward-Euler Implicit Block Matrix and Schur Complement -/

section BackwardEuler
/-- Implicit backward-Euler $2 \times 2$ block matrix
`[[I, -dt • D], [dt • D, I + (rho * dt) • D]]`. -/
def backwardEulerBlockMatrix {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) (rho dt : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 1 (-dt • D) (dt • D) (1 + (rho * dt) • D)
/-- Defining formula for `backwardEulerBlockMatrix`. -/
theorem backwardEulerBlockMatrix_def {ι : Type*} [DecidableEq ι]
    (D : Matrix ι ι ℝ) (rho dt : ℝ) :
    backwardEulerBlockMatrix D rho dt =
      Matrix.fromBlocks 1 (-dt • D) (dt • D) (1 + (rho * dt) • D) := rfl
/-- Schur complement `1 + (rho * dt) • D + (dt • D)^2` of `backwardEulerBlockMatrix D rho dt`. -/
def backwardEulerSchur {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (rho dt : ℝ) : Matrix ι ι ℝ :=
  1 + (rho * dt) • D + (dt • D) ^ 2
/-- Defining formula for `backwardEulerSchur`. -/
theorem backwardEulerSchur_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (rho dt : ℝ) :
    backwardEulerSchur D rho dt = 1 + (rho * dt) • D + (dt • D) ^ 2 := rfl
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Positive definiteness of `backwardEulerSchur` for `D.PosDef`, `rho > 0`, `dt > 0`. -/
theorem posDef_backwardEulerSchur {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {rho dt : ℝ} (hrho : 0 < rho) (hdt : 0 < dt) :
    (backwardEulerSchur D rho dt).PosDef := by
  rw [backwardEulerSchur_def]
  have h3 : ((dt • D) ^ 2).PosSemidef := by
    rw [sq]
    have hsym : (dt • D)ᴴ = dt • D := by
      rw [Matrix.conjTranspose_smul, star_trivial, hD.isHermitian.eq]
    have hpos := Matrix.posSemidef_conjTranspose_mul_self (dt • D)
    rwa [hsym] at hpos
  exact (Matrix.PosDef.one.add (hD.smul (mul_pos hrho hdt))).add_posSemidef h3
/-- Invertibility of `backwardEulerSchur` for `D.PosDef`, `rho > 0`, `dt > 0`. -/
theorem isUnit_backwardEulerSchur {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {rho dt : ℝ} (hrho : 0 < rho) (hdt : 0 < dt) :
    IsUnit (backwardEulerSchur D rho dt) :=
  (posDef_backwardEulerSchur hD hrho hdt).isUnit

/-- Explicit block inverse of `backwardEulerBlockMatrix D rho dt`. -/
def backwardEulerBlockMatrixInv (D : Matrix ι ι ℝ) (rho dt : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  let Sinv := (backwardEulerSchur D rho dt)⁻¹
  Matrix.fromBlocks (1 - (dt • D) ^ 2 * Sinv) ((dt • D) * Sinv) (-(dt • D) * Sinv) Sinv

/-- Defining formula for `backwardEulerBlockMatrixInv`. -/
theorem backwardEulerBlockMatrixInv_def (D : Matrix ι ι ℝ) (rho dt : ℝ) :
    backwardEulerBlockMatrixInv D rho dt =
      Matrix.fromBlocks (1 - (dt • D) ^ 2 * (backwardEulerSchur D rho dt)⁻¹)
        ((dt • D) * (backwardEulerSchur D rho dt)⁻¹)
        (-(dt • D) * (backwardEulerSchur D rho dt)⁻¹)
        (backwardEulerSchur D rho dt)⁻¹ := rfl

/-- Right inverse identity for `backwardEulerBlockMatrix D rho dt`. -/
theorem backwardEulerBlockMatrix_mul_inv {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {rho dt : ℝ} (hrho : 0 < rho) (hdt : 0 < dt) :
    backwardEulerBlockMatrix D rho dt * backwardEulerBlockMatrixInv D rho dt = 1 := by
  let S := backwardEulerSchur D rho dt
  let B := dt • D
  have hSSinv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S (Matrix.isUnit_iff_isUnit_det S |>.mp
      (isUnit_backwardEulerSchur hD hrho hdt))
  rw [backwardEulerBlockMatrix_def, backwardEulerBlockMatrixInv_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  congr 1
  · simp [sub_eq_add_neg, neg_smul, smul_smul, sq, Matrix.mul_assoc]
  · simp
  · have hcomm : (1 + (rho * dt) • D) * B = B * (1 + (rho * dt) • D) := by
      simp only [B, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, mul_comm (rho * dt) dt]
    have hcalc : B * (1 - B ^ 2 * S⁻¹) + (1 + (rho * dt) • D) * (-B * S⁻¹) =
        B * (1 - S * S⁻¹) := by
      have hsub : (1 + (rho * dt) • D) * (-B * S⁻¹) = -(B * (1 + (rho * dt) • D) * S⁻¹) := by
        rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hcomm]
      rw [Matrix.mul_sub, Matrix.mul_one, hsub, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
      have hS : S = 1 + (rho * dt) • D + B ^ 2 := rfl
      have hexp : S * S⁻¹ = S⁻¹ + (rho * dt) • D * S⁻¹ + B ^ 2 * S⁻¹ := by
        rw [hS, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul]
      rw [hexp, Matrix.mul_add, Matrix.mul_add]
      have hsub' : B - B * (B ^ 2 * S⁻¹) - B * ((1 + (rho * dt) • D) * S⁻¹) =
          B - (B * S⁻¹ + B * ((rho * dt) • D * S⁻¹) + B * (B ^ 2 * S⁻¹)) := by
        rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add]; abel
      simpa [sub_eq_add_neg] using hsub'
    exact hcalc.trans (by rw [hSSinv, sub_self, Matrix.mul_zero])
  · rw [← Matrix.mul_assoc, ← sq, ← Matrix.add_mul,
      show B ^ 2 + (1 + (rho * dt) • D) = S by dsimp only [S, backwardEulerSchur, B]; abel]
    exact hSSinv
/-- Left inverse identity for `backwardEulerBlockMatrix D rho dt`. -/
theorem backwardEulerBlockMatrixInv_mul {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {rho dt : ℝ} (hrho : 0 < rho) (hdt : 0 < dt) :
    backwardEulerBlockMatrixInv D rho dt * backwardEulerBlockMatrix D rho dt = 1 :=
  mul_eq_one_comm.mp (backwardEulerBlockMatrix_mul_inv hD hrho hdt)
/-- Unconditional invertibility of `backwardEulerBlockMatrix D rho dt` for all `D > 0`, `rho > 0`,
and `dt > 0`. -/
theorem isUnit_backwardEulerBlockMatrix {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {rho dt : ℝ} (hrho : 0 < rho) (hdt : 0 < dt) :
    IsUnit (backwardEulerBlockMatrix D rho dt) :=
  ⟨⟨backwardEulerBlockMatrix D rho dt, backwardEulerBlockMatrixInv D rho dt,
    backwardEulerBlockMatrix_mul_inv hD hrho hdt,
    backwardEulerBlockMatrixInv_mul hD hrho hdt⟩, rfl⟩
/-- Unique solvability of each backward-Euler step for all `D > 0`, `rho > 0`, and `dt > 0`. -/
theorem existsUnique_backwardEuler_step {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {rho dt : ℝ} (hrho : 0 < rho) (hdt : 0 < dt) (b : ι ⊕ ι → ℝ) :
    ∃! x : ι ⊕ ι → ℝ, backwardEulerBlockMatrix D rho dt *ᵥ x = b := by
  refine ⟨backwardEulerBlockMatrixInv D rho dt *ᵥ b, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, backwardEulerBlockMatrix_mul_inv hD hrho hdt, Matrix.one_mulVec]
  · calc y = (backwardEulerBlockMatrixInv D rho dt * backwardEulerBlockMatrix D rho dt) *ᵥ y := by
          rw [backwardEulerBlockMatrixInv_mul hD hrho hdt, Matrix.one_mulVec]
      _ = backwardEulerBlockMatrixInv D rho dt *ᵥ (backwardEulerBlockMatrix D rho dt *ᵥ y) := by
          rw [Matrix.mulVec_mulVec]
      _ = backwardEulerBlockMatrixInv D rho dt *ᵥ b := by rw [hy]
end BackwardEuler
end AbstractPlateGenerator
end Papers.arxiv_2209_08486
