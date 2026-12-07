module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v2), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12895.EllipticSolutions
public import Papers.arxiv_2211_12895.OrthogonalGauge

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Orthogonal Rotation of the Elliptic `(dn, cn)` Solution

Formalizes the concrete Section 4 rotation `T_1(\varphi)` (`manres.tex:972–987, 1002–1017`) in
`arXiv:2211.12895v2` under standard Lean axioms: its unitarity/orthogonality and involution
preservation `T_1 S T_1^\dag = S`, the explicit non-diagonal stationary matrix `\widetilde{C}_1`
and constants `\widetilde{c}_2, \widetilde{c}_3, \widetilde{c}_4, \widetilde{c}_5`, the repaired
two-phase rotated elliptic solution `\eqref{sol.wtp}` satisfying `IsKunduEckhausSolution`,
`IsDiagonalReduction (-1) (-1)`, `IsManakovSolution` (`\alpha = 0`), linear independence of its
components, and monodromy spectral curve invariance, together with a disproof of the single-phase
formula printed in `\eqref{sol.wtp}` (`manres.tex:984–985`).

## Main declarations

* `Papers.«arxiv-2211.12895».orthoRotMat`: rotation matrix `T_1(\varphi)`.
* `Papers.«arxiv-2211.12895».orthoRotMat_det`, `orthoRotMat_inv`,
  `orthoRotMat_conjTranspose_mul_diag`: algebraic properties `\det T_1 = 1`, `T_1^{-1} = T_1^t`,
  `T_1 S T_1^\dag = S`.
* `Papers.«arxiv-2211.12895».orthoEllipticSol1P`, `orthoEllipticSol1Q`: repaired two-phase
  rotated `(dn, cn)` elliptic family.
* `Papers.«arxiv-2211.12895».isKunduEckhausSolution_orthoEllipticSol1`,
  `isDiagonalReduction_orthoEllipticSol1`, `isManakovSolution_orthoEllipticSol1`,
  `orthoEllipticSol1_linear_independent`, `charpoly_monodromyMatrix_orthoEllipticSol1`: PDE,
  involution, linear independence, and spectral-curve invariance theorems.
* `Papers.«arxiv-2211.12895».orthoPrintedSol1P`, `orthoPrintedSol1Q`,
  `orthoEllipticSol1_printed_singlePhase_counterexample`: printed single-phase formula
  `\eqref{sol.wtp}` and counterexample for every rotation angle `\varphi \in \mathbb{R}`.
* `Papers.«arxiv-2211.12895».matrixCn_orthoRotMat_eq`, `orthoTransformC_orthoRotMat_eq`,
  `orthoEllipticSol1_stationary_consts`: exact double-angle formulas for `\widetilde{C}_1` and
  `\widetilde{c}_2, \widetilde{c}_3, \widetilde{c}_4, \widetilde{c}_5`.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`), Section 4
  (`\label{sec.transorm}`, lines 972–987, 1002–1025): `orthoRotMat`, `orthoEllipticSol1P`,
  `orthoEllipticSol1Q`, `matrixCn_orthoRotMat_eq`, `orthoTransformC_orthoRotMat_eq`,
  `charpoly_monodromyMatrix_orthoEllipticSol1`.

## Formalization notes

* In `arXiv:2211.12895v2` (Section 4, `\label{sol.wtp}`, lines 982–987), both elliptic modes are
  multiplied by a single common phase `e^{i\theta}` inherited from `\eqref{sol.1}`, instead of
  combining `\mathrm{dn}\cdot e^{i\theta_1}` and `k\,\mathrm{cn}\cdot e^{i\theta_2}` where
  `\theta_1` and `\theta_2` differ by `(1 - k^2) z_1`
  (`orthoEllipticSol1_printed_singlePhase_counterexample`).
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix TauCeti.Real

private lemma fin2_cases_one {α : Fin 2 → Sort*} (a : α 0) (f : ∀ i : Fin 1, α i.succ) :
    @Fin.cases 1 α a f (1 : Fin 2) = f 0 := rfl

private lemma conj_cos_ofReal (φ : ℝ) :
    (starRingEnd ℂ) (Complex.cos (φ : ℂ)) = Complex.cos (φ : ℂ) := by
  rw [← Complex.ofReal_cos, Complex.conj_ofReal]

private lemma conj_sin_ofReal (φ : ℝ) :
    (starRingEnd ℂ) (Complex.sin (φ : ℂ)) = Complex.sin (φ : ℂ) := by
  rw [← Complex.ofReal_sin, Complex.conj_ofReal]

/-! ### Rotation matrix `T_1(\varphi)` and `\widetilde{C}_1` formulas -/

/-- Orthogonal rotation matrix
`T_1(\varphi) = [[\cos\varphi, \sin\varphi]; [-\sin\varphi, \cos\varphi]]`. -/
noncomputable def orthoRotMat (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos φ : ℂ), (Real.sin φ : ℂ); -(Real.sin φ : ℂ), (Real.cos φ : ℂ)]

theorem orthoRotMat_def (φ : ℝ) :
    orthoRotMat φ =
      !![(Real.cos φ : ℂ), (Real.sin φ : ℂ); -(Real.sin φ : ℂ), (Real.cos φ : ℂ)] := by rfl

@[simp, grind =]
theorem orthoRotMat_apply (φ : ℝ) (i j : Fin 2) :
    orthoRotMat φ i j =
      if i = 0 then if j = 0 then (Real.cos φ : ℂ) else (Real.sin φ : ℂ)
      else if j = 0 then -(Real.sin φ : ℂ) else (Real.cos φ : ℂ) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Unit determinant `\det(T_1(\varphi)) = 1`. -/
@[simp]
theorem orthoRotMat_det (φ : ℝ) : (orthoRotMat φ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [orthoRotMat_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_neg, sub_neg_eq_add]
  norm_cast
  simpa only [sq] using Real.cos_sq_add_sin_sq φ

/-- Invertibility `\det(T_1(\varphi)) \neq 0`. -/
theorem orthoRotMat_det_ne_zero (φ : ℝ) : (orthoRotMat φ).det ≠ 0 := by
  rw [orthoRotMat_det]; exact one_ne_zero

/-- Orthogonality `T_1(\varphi)^t T_1(\varphi) = I`. -/
theorem orthoRotMat_transpose_mul (φ : ℝ) : (orthoRotMat φ)ᵀ * orthoRotMat φ = 1 := by
  have htrig : Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, transpose_apply,
      orthoRotMat_apply, ↓reduceIte, ofReal_cos, ofReal_sin, mul_ite, ite_mul, neg_mul, mul_neg,
      Fin.sum_univ_two, one_ne_zero, zero_ne_one, neg_neg, one_apply_eq, Matrix.one_apply_ne,
      ne_eq, not_false_eq_true]
  all_goals first | linear_combination htrig | ring

/-- Orthogonality `T_1(\varphi) T_1(\varphi)^t = I`. -/
theorem orthoRotMat_mul_transpose (φ : ℝ) : orthoRotMat φ * (orthoRotMat φ)ᵀ = 1 := by
  have htrig : Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, orthoRotMat_apply,
      ↓reduceIte, ofReal_cos, ofReal_sin, transpose_apply, mul_ite, ite_mul, Fin.sum_univ_two,
      one_ne_zero, zero_ne_one, one_apply_eq, Matrix.one_apply_ne, ne_eq, not_false_eq_true]
  all_goals first | linear_combination htrig | ring

/-- Matrix inverse `T_1(\varphi)^{-1} = T_1(\varphi)^t`. -/
theorem orthoRotMat_inv (φ : ℝ) : (orthoRotMat φ)⁻¹ = (orthoRotMat φ)ᵀ :=
  Matrix.inv_eq_right_inv (orthoRotMat_mul_transpose φ)

/-- Inverse of transpose `(T_1(\varphi)^t)^{-1} = T_1(\varphi)`. -/
@[simp]
theorem orthoRotMat_transpose_inv (φ : ℝ) : ((orthoRotMat φ)ᵀ)⁻¹ = orthoRotMat φ :=
  Matrix.inv_eq_right_inv (orthoRotMat_transpose_mul φ)

/-- Involution-compatibility `T_1(\varphi) S T_1(\varphi)^\dag = S` for scalar diagonal
`S = \mathrm{diag}(\sigma, \sigma)`. -/
theorem orthoRotMat_conjTranspose_mul_diag (σ φ : ℝ) :
    orthoRotMat φ * diagMatrix2 σ σ * (orthoRotMat φ)ᴴ = diagMatrix2 σ σ := by
  have hconj : (orthoRotMat φ)ᴴ = (orthoRotMat φ)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, orthoRotMat_apply,
        conj_cos_ofReal, conj_sin_ofReal]
  have hcomm : orthoRotMat φ * diagMatrix2 σ σ = diagMatrix2 σ σ * orthoRotMat φ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, diagMatrix2_apply, fin2_cases_one,
        orthoRotMat_apply]
    all_goals ring
  rw [hconj, hcomm, Matrix.mul_assoc, orthoRotMat_mul_transpose, Matrix.mul_one]

/-- Explicit action `orthoTransformP (orthoRotMat φ) p = orthoRotMat φ *ᵥ p`. -/
@[simp]
theorem orthoTransformP_orthoRotMat (φ : ℝ) (p : Fin 2 → ℂ) :
    orthoTransformP (orthoRotMat φ) p = orthoRotMat φ *ᵥ p := by
  rw [orthoTransformP_def, orthoRotMat_transpose_inv]

/-- Explicit matrix `\widetilde{C}_1 = T_1(\varphi) C_1 T_1(\varphi)^{-1}` (`manres.tex:1005–1008`)
when `C_1` is diagonal (`c 4 = 0`, `c 5 = 0`). -/
theorem matrixCn_orthoRotMat_eq (φ : ℝ) {c : ℕ → ℂ} (hc4 : c 4 = 0) (hc5 : c 5 = 0) :
    orthoRotMat φ * matrixCn 1 c * (orthoRotMat φ)⁻¹ =
      (1 / 2 : ℂ) •
        !![3 * (c 3 + c 2) - (c 3 - c 2) * (Real.cos (2 * φ) : ℂ),
           (c 3 - c 2) * (Real.sin (2 * φ) : ℂ);
           (c 3 - c 2) * (Real.sin (2 * φ) : ℂ),
           3 * (c 3 + c 2) + (c 3 - c 2) * (Real.cos (2 * φ) : ℂ)] := by
  have hcos : (Real.cos (2 * φ) : ℂ) =
      (Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2 := by
    norm_cast; exact Real.cos_two_mul' φ
  have hsin : (Real.sin (2 * φ) : ℂ) =
      2 * (Real.sin φ : ℂ) * (Real.cos φ : ℂ) := by
    norm_cast; exact Real.sin_two_mul φ
  have htrig : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    norm_cast; exact Real.cos_sq_add_sin_sq φ
  rw [orthoRotMat_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
        orthoRotMat_apply, matrixCn_apply, Fin.cases_zero, fin2_cases_one, hc4, hc5,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, ite_true,
        ite_false, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceAdd, hcos,
        hsin]
      first
      | linear_combination (3 * (c 3 + c 2) / 2) * htrig
      | ring

/-- Explicit rotated constants `\widetilde{c}_2, \widetilde{c}_3, \widetilde{c}_4, \widetilde{c}_5`
(`manres.tex:1014–1017`) when `c 4 = 0`, `c 5 = 0`. -/
theorem orthoTransformC_orthoRotMat_eq (φ : ℝ) {c : ℕ → ℂ} (hc4 : c 4 = 0) (hc5 : c 5 = 0) :
    orthoTransformC 1 (orthoRotMat φ) c 2 =
      (1 / 2 : ℂ) * (c 3 + c 2) - (1 / 2 : ℂ) * (c 3 - c 2) * (Real.cos (2 * φ) : ℂ) ∧
    orthoTransformC 1 (orthoRotMat φ) c 3 =
      (1 / 2 : ℂ) * (c 3 + c 2) + (1 / 2 : ℂ) * (c 3 - c 2) * (Real.cos (2 * φ) : ℂ) ∧
    orthoTransformC 1 (orthoRotMat φ) c 4 =
      (1 / 2 : ℂ) * (c 3 - c 2) * (Real.sin (2 * φ) : ℂ) ∧
    orthoTransformC 1 (orthoRotMat φ) c 5 =
      (1 / 2 : ℂ) * (c 3 - c 2) * (Real.sin (2 * φ) : ℂ) := by
  have hmat := matrixCn_orthoRotMat_eq φ hc4 hc5
  have h00 := congr_fun (congr_fun hmat 0) 0
  have h01 := congr_fun (congr_fun hmat 0) 1
  have h10 := congr_fun (congr_fun hmat 1) 0
  have h11 := congr_fun (congr_fun hmat 1) 1
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul] at h00 h01 h10 h11
  simp only [orthoTransformC_apply, Nat.reduceEqDiff, ↓reduceIte, h00, h01, h10, h11]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### Repaired two-phase rotated elliptic solution and printed single-phase counterexample -/

/-- Repaired two-phase rotated `(dn, cn)` vector potential `\widetilde{\mathbf{p}}(t, z_1)`
obtained by applying `T_1(\varphi)` to `(ellipticSol1P k c₁ α)`. -/
noncomputable def orthoEllipticSol1P (k c₁ α φ t z₁ : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos φ : ℂ) * ellipticAmpDn k (t - c₁ * z₁) *
        Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ)) +
      (Real.sin φ : ℂ) * ellipticAmpCn k (t - c₁ * z₁) *
        Complex.exp (Complex.I * (ellipticSol1Phase2 k c₁ α t z₁ : ℂ)),
    -(Real.sin φ : ℂ) * ellipticAmpDn k (t - c₁ * z₁) *
        Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ)) +
      (Real.cos φ : ℂ) * ellipticAmpCn k (t - c₁ * z₁) *
        Complex.exp (Complex.I * (ellipticSol1Phase2 k c₁ α t z₁ : ℂ))]

/-- Repaired two-phase rotated `(dn, cn)` conjugate potential `\widetilde{\mathbf{q}} =
-\widetilde{\mathbf{p}}^*`. -/
noncomputable def orthoEllipticSol1Q (k c₁ α φ t z₁ : ℝ) : Fin 2 → ℂ :=
  fun j ↦ -star (orthoEllipticSol1P k c₁ α φ t z₁ j)

theorem orthoEllipticSol1P_def (k c₁ α φ t z₁ : ℝ) :
    orthoEllipticSol1P k c₁ α φ t z₁ =
      ![(Real.cos φ : ℂ) * ellipticAmpDn k (t - c₁ * z₁) *
            Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ)) +
          (Real.sin φ : ℂ) * ellipticAmpCn k (t - c₁ * z₁) *
            Complex.exp (Complex.I * (ellipticSol1Phase2 k c₁ α t z₁ : ℂ)),
        -(Real.sin φ : ℂ) * ellipticAmpDn k (t - c₁ * z₁) *
            Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ)) +
          (Real.cos φ : ℂ) * ellipticAmpCn k (t - c₁ * z₁) *
            Complex.exp (Complex.I * (ellipticSol1Phase2 k c₁ α t z₁ : ℂ))] := by rfl

@[simp, grind =]
theorem orthoEllipticSol1P_apply (k c₁ α φ t z₁ : ℝ) (j : Fin 2) :
    orthoEllipticSol1P k c₁ α φ t z₁ j =
      if j = 0 then
        (Real.cos φ : ℂ) * ellipticAmpDn k (t - c₁ * z₁) *
            Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ)) +
          (Real.sin φ : ℂ) * ellipticAmpCn k (t - c₁ * z₁) *
            Complex.exp (Complex.I * (ellipticSol1Phase2 k c₁ α t z₁ : ℂ))
      else
        -(Real.sin φ : ℂ) * ellipticAmpDn k (t - c₁ * z₁) *
            Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ)) +
          (Real.cos φ : ℂ) * ellipticAmpCn k (t - c₁ * z₁) *
            Complex.exp (Complex.I * (ellipticSol1Phase2 k c₁ α t z₁ : ℂ)) := by
  fin_cases j <;> rfl

theorem orthoEllipticSol1Q_def (k c₁ α φ t z₁ : ℝ) :
    orthoEllipticSol1Q k c₁ α φ t z₁ = fun j ↦ -star (orthoEllipticSol1P k c₁ α φ t z₁ j) := by
  rfl

@[simp, grind =]
theorem orthoEllipticSol1Q_apply (k c₁ α φ t z₁ : ℝ) (j : Fin 2) :
    orthoEllipticSol1Q k c₁ α φ t z₁ j = -star (orthoEllipticSol1P k c₁ α φ t z₁ j) := by rfl

/-- Identification of `(orthoEllipticSol1P, orthoEllipticSol1Q)` with the `T_1(\varphi)` gauge
transform of `(ellipticSol1P, ellipticSol1Q)`. -/
theorem orthoEllipticSol1_eq_orthoTransform (k c₁ α φ t z₁ : ℝ) :
    orthoEllipticSol1P k c₁ α φ t z₁ =
      orthoTransformP (orthoRotMat φ) (ellipticSol1P k c₁ α t z₁) ∧
    orthoEllipticSol1Q k c₁ α φ t z₁ =
      orthoTransformQ (orthoRotMat φ) (ellipticSol1Q k c₁ α t z₁) := by
  constructor
  · rw [orthoTransformP_orthoRotMat]
    ext j; fin_cases j <;>
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, orthoRotMat_apply,
          orthoEllipticSol1P_apply, ellipticSol1P_apply]; ring
  · ext j; fin_cases j <;>
      · simp [orthoTransformQ_apply, orthoEllipticSol1Q_apply, orthoEllipticSol1P_apply,
          ellipticSol1Q_apply, ellipticSol1P_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          orthoRotMat_apply, conj_cos_ofReal, conj_sin_ofReal]; ring

/-- For `k ^ 2 < 1`, `(orthoEllipticSol1P, orthoEllipticSol1Q)` solves
`IsKunduEckhausSolution (α : ℂ)`. -/
theorem isKunduEckhausSolution_orthoEllipticSol1 {k : ℝ} (hk : k ^ 2 < 1) (c₁ α φ : ℝ) :
    IsKunduEckhausSolution (α : ℂ) (orthoEllipticSol1P k c₁ α φ)
      (orthoEllipticSol1Q k c₁ α φ) := by
  have hp : orthoEllipticSol1P k c₁ α φ =
      fun t z₁ ↦ orthoTransformP (orthoRotMat φ) (ellipticSol1P k c₁ α t z₁) :=
    funext₂ fun t z₁ ↦ (orthoEllipticSol1_eq_orthoTransform k c₁ α φ t z₁).1
  have hq : orthoEllipticSol1Q k c₁ α φ =
      fun t z₁ ↦ orthoTransformQ (orthoRotMat φ) (ellipticSol1Q k c₁ α t z₁) :=
    funext₂ fun t z₁ ↦ (orthoEllipticSol1_eq_orthoTransform k c₁ α φ t z₁).2
  rw [hp, hq, isKunduEckhausSolution_orthoTransform (α : ℂ) (orthoRotMat_det_ne_zero φ)]
  exact isKunduEckhausSolution_ellipticSol1 hk c₁ α

/-- `(orthoEllipticSol1P, orthoEllipticSol1Q)` satisfies `IsDiagonalReduction (-1) (-1)`. -/
theorem isDiagonalReduction_orthoEllipticSol1 (k c₁ α φ : ℝ) :
    IsDiagonalReduction (-1) (-1) (orthoEllipticSol1P k c₁ α φ)
      (orthoEllipticSol1Q k c₁ α φ) := by
  rw [isDiagonalReduction_def]; intro t z; simp

/-- At `\alpha = 0` and `k ^ 2 < 1`, `(orthoEllipticSol1P, orthoEllipticSol1Q)` solves
`IsManakovSolution`. -/
theorem isManakovSolution_orthoEllipticSol1 {k : ℝ} (hk : k ^ 2 < 1) (c₁ φ : ℝ) :
    IsManakovSolution (orthoEllipticSol1P k c₁ 0 φ) (orthoEllipticSol1Q k c₁ 0 φ) := by
  rw [isManakovSolution_def]; simpa using isKunduEckhausSolution_orthoEllipticSol1 hk c₁ 0 φ

/-- For `k \neq 0` and `k ^ 2 < 1`, the two components of `orthoEllipticSol1P k c₁ α φ · z₁`
remain `\mathbb{C}`-linearly independent for every rotation angle `\varphi \in \mathbb{R}`. -/
theorem orthoEllipticSol1_linear_independent {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1)
    (c₁ α φ z₁ : ℝ) (a b : ℂ)
    (hlin : ∀ t : ℝ, a * orthoEllipticSol1P k c₁ α φ t z₁ 0 +
      b * orthoEllipticSol1P k c₁ α φ t z₁ 1 = 0) : a = 0 ∧ b = 0 := by
  let v : Fin 2 → ℂ := (orthoRotMat φ)ᵀ *ᵥ ![a, b]
  have hlin' : ∀ t : ℝ, v 0 * ellipticSol1P k c₁ α t z₁ 0 +
      v 1 * ellipticSol1P k c₁ α t z₁ 1 = 0 := fun t ↦ by
    have h := hlin t
    simp only [orthoEllipticSol1P_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
    simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      orthoRotMat_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, ellipticSol1P_apply]
    linear_combination h
  obtain ⟨hv0, hv1⟩ := ellipticSol1_linear_independent hk0 hk c₁ α z₁ (v 0) (v 1) hlin'
  have hv_zero : v = 0 := by ext i; fin_cases i <;> simp [hv0, hv1]
  have hab : ![a, b] = 0 := by
    calc ![a, b] = ((orthoRotMat φ)ᵀ)⁻¹ *ᵥ ((orthoRotMat φ)ᵀ *ᵥ ![a, b]) := by
          rw [Matrix.mulVec_mulVec, orthoRotMat_transpose_inv,
            orthoRotMat_mul_transpose φ, Matrix.one_mulVec]
      _ = ((orthoRotMat φ)ᵀ)⁻¹ *ᵥ 0 := by simp [v, hv_zero]
      _ = 0 := Matrix.mulVec_zero _
  exact ⟨by simpa using congr_fun hab 0, by simpa using congr_fun hab 1⟩

/-- Monodromy spectral curve invariance between `(orthoEllipticSol1P, orthoEllipticSol1Q)` and
`(ellipticSol1P, ellipticSol1Q)` (`\det(\mu I - \widetilde{M}) = \det(\mu I - M)`). -/
theorem charpoly_monodromyMatrix_orthoEllipticSol1 (k c₁ α φ z₁ : ℝ)
    (r : ℝ → ℂ) (c : ℕ → ℂ) (lam : ℂ) (τ : ℝ) :
    let p := fun s ↦ ellipticSol1P k c₁ α s z₁
    let q := fun s ↦ ellipticSol1Q k c₁ α s z₁
    let p' := fun s ↦ orthoEllipticSol1P k c₁ α φ s z₁
    let q' := fun s ↦ orthoEllipticSol1Q k c₁ α φ s z₁
    (monodromyMatrix p' q' (canonicalH p' q' r) (canonicalG p' q' r) (canonicalF p' q' r)
        1 (orthoTransformC 1 (orthoRotMat φ) c) lam τ).charpoly =
      (monodromyMatrix p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r)
        1 c lam τ).charpoly := by
  intro p q p' q'
  have hp' : p' = fun s ↦ orthoTransformP (orthoRotMat φ) (p s) :=
    funext fun s ↦ (orthoEllipticSol1_eq_orthoTransform k c₁ α φ s z₁).1
  have hq' : q' = fun s ↦ orthoTransformQ (orthoRotMat φ) (q s) :=
    funext fun s ↦ (orthoEllipticSol1_eq_orthoTransform k c₁ α φ s z₁).2
  rw [hp', hq']
  have hH : canonicalH (fun s ↦ orthoTransformP (orthoRotMat φ) (p s))
      (fun s ↦ orthoTransformQ (orthoRotMat φ) (q s)) r =
      fun m s ↦ orthoTransformP (orthoRotMat φ) (canonicalH p q r m s) :=
    funext₂ fun m s ↦ canonicalH_orthoTransform (orthoRotMat_det_ne_zero φ) p q r m s
  have hG : canonicalG (fun s ↦ orthoTransformP (orthoRotMat φ) (p s))
      (fun s ↦ orthoTransformQ (orthoRotMat φ) (q s)) r =
      fun m s ↦ orthoTransformQ (orthoRotMat φ) (canonicalG p q r m s) :=
    funext₂ fun m s ↦ canonicalG_orthoTransform (orthoRotMat_det_ne_zero φ) p q r m s
  have hF : canonicalF (fun s ↦ orthoTransformP (orthoRotMat φ) (p s))
      (fun s ↦ orthoTransformQ (orthoRotMat φ) (q s)) r =
      fun m s ↦ orthoRotMat φ * canonicalF p q r m s * (orthoRotMat φ)⁻¹ :=
    funext₂ fun m s ↦ canonicalF_orthoTransform (orthoRotMat_det_ne_zero φ) p q r m s
  rw [hH, hG, hF]
  exact charpoly_monodromyMatrix_orthoTransform (orthoRotMat_det_ne_zero φ) p q
    (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) 1 c lam τ

/-- Instantiated `\widetilde{c}_2, \dots, \widetilde{c}_5` for the rotated elliptic `(dn, cn)`
branch with `(c_2, c_3) = (ellipticSol1C2 k c₁, ellipticSol1C3 k c₁)` (`c_4 = c_5 = 0`). -/
theorem orthoEllipticSol1_stationary_consts (k c₁ φ : ℝ) :
    let c : ℕ → ℂ := fun m ↦
      if m = 2 then ellipticSol1C2 k c₁ else if m = 3 then ellipticSol1C3 k c₁ else 0
    orthoTransformC 1 (orthoRotMat φ) c 2 =
      (1 / 2 : ℂ) * (ellipticSol1C3 k c₁ + ellipticSol1C2 k c₁) -
        (1 / 2 : ℂ) * (ellipticSol1C3 k c₁ - ellipticSol1C2 k c₁) * (Real.cos (2 * φ) : ℂ) ∧
    orthoTransformC 1 (orthoRotMat φ) c 3 =
      (1 / 2 : ℂ) * (ellipticSol1C3 k c₁ + ellipticSol1C2 k c₁) +
        (1 / 2 : ℂ) * (ellipticSol1C3 k c₁ - ellipticSol1C2 k c₁) * (Real.cos (2 * φ) : ℂ) ∧
    orthoTransformC 1 (orthoRotMat φ) c 4 =
      (1 / 2 : ℂ) * (ellipticSol1C3 k c₁ - ellipticSol1C2 k c₁) * (Real.sin (2 * φ) : ℂ) ∧
    orthoTransformC 1 (orthoRotMat φ) c 5 =
      (1 / 2 : ℂ) * (ellipticSol1C3 k c₁ - ellipticSol1C2 k c₁) * (Real.sin (2 * φ) : ℂ) := by
  intro c
  simpa [c] using orthoTransformC_orthoRotMat_eq φ (c := c) (by simp [c]) (by simp [c])

/-- Literal single-phase formula printed in `\eqref{sol.wtp}` (`manres.tex:984–985`) with a single
common phase `ellipticSol1Phase1 k c₁ α t z₁`. -/
noncomputable def orthoPrintedSol1P (k c₁ α φ t z₁ : ℝ) : Fin 2 → ℂ :=
  let E := Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ))
  ![(Complex.I / (Real.sqrt 2 : ℂ)) *
        ((Real.cos φ : ℂ) * (jacobiDn k (t - c₁ * z₁) : ℂ) +
          (k : ℂ) * (Real.sin φ : ℂ) * (jacobiCn k (t - c₁ * z₁) : ℂ)) * E,
    -(Complex.I / (Real.sqrt 2 : ℂ)) *
        ((Real.sin φ : ℂ) * (jacobiDn k (t - c₁ * z₁) : ℂ) -
          (k : ℂ) * (Real.cos φ : ℂ) * (jacobiCn k (t - c₁ * z₁) : ℂ)) * E]

/-- Conjugate potential `\widetilde{\mathbf{q}} = -\widetilde{\mathbf{p}}^*` for
`orthoPrintedSol1P`. -/
noncomputable def orthoPrintedSol1Q (k c₁ α φ t z₁ : ℝ) : Fin 2 → ℂ :=
  fun j ↦ -star (orthoPrintedSol1P k c₁ α φ t z₁ j)

theorem orthoPrintedSol1P_def (k c₁ α φ t z₁ : ℝ) :
    orthoPrintedSol1P k c₁ α φ t z₁ =
      let E := Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ))
      ![(Complex.I / (Real.sqrt 2 : ℂ)) *
            ((Real.cos φ : ℂ) * (jacobiDn k (t - c₁ * z₁) : ℂ) +
              (k : ℂ) * (Real.sin φ : ℂ) * (jacobiCn k (t - c₁ * z₁) : ℂ)) * E,
        -(Complex.I / (Real.sqrt 2 : ℂ)) *
            ((Real.sin φ : ℂ) * (jacobiDn k (t - c₁ * z₁) : ℂ) -
              (k : ℂ) * (Real.cos φ : ℂ) * (jacobiCn k (t - c₁ * z₁) : ℂ)) * E] := by rfl

@[simp, grind =]
theorem orthoPrintedSol1P_apply (k c₁ α φ t z₁ : ℝ) (j : Fin 2) :
    orthoPrintedSol1P k c₁ α φ t z₁ j =
      let E := Complex.exp (Complex.I * (ellipticSol1Phase1 k c₁ α t z₁ : ℂ))
      if j = 0 then
        (Complex.I / (Real.sqrt 2 : ℂ)) *
          ((Real.cos φ : ℂ) * (jacobiDn k (t - c₁ * z₁) : ℂ) +
            (k : ℂ) * (Real.sin φ : ℂ) * (jacobiCn k (t - c₁ * z₁) : ℂ)) * E
      else
        -(Complex.I / (Real.sqrt 2 : ℂ)) *
          ((Real.sin φ : ℂ) * (jacobiDn k (t - c₁ * z₁) : ℂ) -
            (k : ℂ) * (Real.cos φ : ℂ) * (jacobiCn k (t - c₁ * z₁) : ℂ)) * E := by
  fin_cases j <;> rfl

theorem orthoPrintedSol1Q_def (k c₁ α φ t z₁ : ℝ) :
    orthoPrintedSol1Q k c₁ α φ t z₁ = fun j ↦ -star (orthoPrintedSol1P k c₁ α φ t z₁ j) := by rfl

@[simp, grind =]
theorem orthoPrintedSol1Q_apply (k c₁ α φ t z₁ : ℝ) (j : Fin 2) :
    orthoPrintedSol1Q k c₁ α φ t z₁ j = -star (orthoPrintedSol1P k c₁ α φ t z₁ j) := by rfl

/-- Counterexample showing that for every rotation angle `\varphi \in \mathbb{R}` (e.g.
`\varphi = \pi / 4`), the single-phase formula printed in `\eqref{sol.wtp}` (`manres.tex:984–985`)
does not solve the vector Kundu–Eckhaus / Manakov PDE at `k = 7 / 10`, `c₁ = 1`, `α = 0`. -/
theorem orthoEllipticSol1_printed_singlePhase_counterexample (φ : ℝ) :
    ¬ IsKunduEckhausSolution 0 (orthoPrintedSol1P (7 / 10) 1 0 φ)
      (orthoPrintedSol1Q (7 / 10) 1 0 φ) := by
  have hp : orthoPrintedSol1P (7 / 10) 1 0 φ =
      fun t z₁ ↦ orthoTransformP (orthoRotMat φ) (ellipticPrintedSol1P (7 / 10) 1 0 t z₁) := by
    ext t z₁ j; fin_cases j <;>
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, orthoRotMat_apply,
          orthoPrintedSol1P_apply, ellipticPrintedSol1P_apply, ellipticAmpDn_apply,
          ellipticAmpCn_apply]; ring
  have hq : orthoPrintedSol1Q (7 / 10) 1 0 φ =
      fun t z₁ ↦ orthoTransformQ (orthoRotMat φ) (ellipticPrintedSol1Q (7 / 10) 1 0 t z₁) := by
    have hstar7 : (starRingEnd ℂ) 7 = 7 := map_ofNat _ 7
    have hstar10 : (starRingEnd ℂ) 10 = 10 := map_ofNat _ 10
    ext t z₁ j; fin_cases j <;>
      · simp [orthoTransformQ_apply, orthoPrintedSol1Q_apply, orthoPrintedSol1P_apply,
          ellipticPrintedSol1Q_apply, ellipticPrintedSol1P_apply, ellipticAmpDn_apply,
          ellipticAmpCn_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, orthoRotMat_apply,
          conj_cos_ofReal, conj_sin_ofReal, hstar7, hstar10]
        ring
  rw [hp, hq, isKunduEckhausSolution_orthoTransform 0 (orthoRotMat_det_ne_zero φ)]
  exact ellipticSol1_printed_singlePhase_counterexample

end Papers.arxiv_2211_12895
