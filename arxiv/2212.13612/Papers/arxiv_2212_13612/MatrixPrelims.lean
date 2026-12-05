module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary M. Pisano, "Conjugate Bayesian
   analysis of compound-symmetric Gaussian models", arXiv:2212.13612 (v1),
   https://arxiv.org/abs/2212.13612. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13612.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Matrix and Cone Preliminaries for Compound-Symmetric Models

Formalizes the geometric and matrix-algebraic preliminaries from Section 2.1 and Appendix B of
`arXiv:2212.13612v1`: the isomorphism between the compound-symmetric cone $\mathcal{C}_d$ and
rectangle $\mathcal{R}_d$, the linear cone isomorphism $\mathbf{C}_d : \mathbb{R}_{>0}^2 \to
\mathcal{C}_d$, the positive-definite trace inequality, optimal Frobenius projection onto
compound-symmetric matrices, trace-product invariance, determinant and Sherman--Morrison inverse
formulas, and the half-precision/variance-covariance bijection on $\mathcal{C}_d$.

## Main declarations

* **Cone and rectangle equivalence**: `csConeToRect_mem_csRectangle`,
  `csRectToCone_mem_csCone`, `csRectToCone_csConeToRect`, `csConeToRect_csRectToCone`,
  `csConeEquivRect`.
* **Linear cone isomorphism**: `csLinTrans_eq_mulVec`, `csLinTransMat_mul_inv`,
  `det_csLinTransMat`, `csLinTrans_mem_csCone`, `csLinTransInv_mem_quadrantPos`,
  `csLinTransInv_csLinTrans`, `csLinTrans_csLinTransInv`, `quadrantPosEquivCsCone`.
* **Positive-definite and compound-symmetric matrix results**: `csMatrix_posDef_iff`,
  `csMatrix_trace_inequality`, `csMatrix_trace_bounds_consequence`, `optimalCsMatrix`,
  `optimalCsMatrix_posDef`, `frobenius_norm_sq_sub_optimalCsMatrix_le`, `cs_trace_lemma`,
  `mat_det_lem`, `cs_inverse_entries`.
* **Half-precision / covariance bijection**: `csHalfPrecToCov_mem_csCone`,
  `csCovToHalfPrec_mem_csCone`, `csCovToHalfPrec_csHalfPrecToCov`,
  `csHalfPrecToCov_csCovToHalfPrec`, `csMatrix_csHalfPrecToCov_eq_half_inv`,
  `csMatrix_csCovToHalfPrec_eq_half_inv`.

## Source correspondence

* `main.tex` (`arXiv:2212.13612v1`):
  * Section 2.1: `csLinTrans_eq_mulVec`, `csLinTransMat_mul_inv`,
    `det_csLinTransMat`, `csLinTrans_mem_csCone`, `csLinTransInv_mem_quadrantPos`,
    `quadrantPosEquivCsCone`.
  * Appendix B: `csConeEquivRect`, `csMatrix_posDef_iff`.
  * Appendix B, Lemma `\label{trace_inequality}`: `csMatrix_trace_inequality`,
    `csMatrix_trace_bounds_consequence`.
  * Appendix B, Lemma `\label{optimal_CS_mat}`: `optimalCsMatrix`, `optimalCsMatrix_posDef`,
    `frobenius_norm_sq_sub_optimalCsMatrix_le`.
  * Appendix B, Lemma `\label{cs_trace_lemma}`: `cs_trace_lemma`.
  * Appendix B, Lemma `\label{mat_det_lem}`: `mat_det_lem`.
  * Appendix B, Lemma `\label{cs_inverse_entries}`: `cs_inverse_entries`.

## Formalization Notes

None in Section 2.1 or Appendix B.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2212_13612

/-! ### 1. Cone and Rectangle Equivalence -/

section ConeAndRectangle

/-- The projection $(x, y) \mapsto (x, y / x)$ maps $\mathcal{C}_d$ into $\mathcal{R}_d$. -/
theorem csConeToRect_mem_csRectangle {d : ℕ} {p : ℝ × ℝ} (hp : p ∈ csCone d) :
    csConeToRect p ∈ csRectangle d := by
  obtain ⟨hp1, hlow, hhigh⟩ := (mem_csCone_iff d p).mp hp
  rw [mem_csRectangle_iff, csConeToRect_apply]
  refine ⟨hp1, ?_, (div_lt_one hp1).mpr hhigh⟩
  rw [lt_div_iff₀ hp1]
  have hmul : -1 / ((d : ℝ) - 1) * p.1 = -p.1 / ((d : ℝ) - 1) := by ring
  linarith

/-- The inverse map $(x, y) \mapsto (x, x y)$ maps $\mathcal{R}_d$ into $\mathcal{C}_d$. -/
theorem csRectToCone_mem_csCone {d : ℕ} {p : ℝ × ℝ} (hp : p ∈ csRectangle d) :
    csRectToCone p ∈ csCone d := by
  obtain ⟨hp1, hlow, hhigh⟩ := (mem_csRectangle_iff d p).mp hp
  rw [mem_csCone_iff, csRectToCone_apply]
  refine ⟨hp1, ?_, mul_lt_of_lt_one_right hp1 hhigh⟩
  have hmul : p.1 * (-1 / ((d : ℝ) - 1)) = -p.1 / ((d : ℝ) - 1) := by ring
  linarith [mul_lt_mul_of_pos_left hlow hp1]

/-- Left inverse identity `csRectToCone (csConeToRect p) = p` when `p.1 ≠ 0`. -/
theorem csRectToCone_csConeToRect {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    csRectToCone (csConeToRect p) = p := by
  ext <;> simp [mul_div_cancel₀ _ hp]

/-- Right inverse identity `csConeToRect (csRectToCone p) = p` when `p.1 ≠ 0`. -/
theorem csConeToRect_csRectToCone {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    csConeToRect (csRectToCone p) = p := by
  ext <;> simp [mul_div_cancel_left₀ _ hp]

/-- Explicit bijection between the compound-symmetric cone $\mathcal{C}_d$ and rectangle
$\mathcal{R}_d$. -/
def csConeEquivRect (d : ℕ) : csCone d ≃ csRectangle d where
  toFun p := ⟨csConeToRect p.1, csConeToRect_mem_csRectangle p.2⟩
  invFun p := ⟨csRectToCone p.1, csRectToCone_mem_csCone p.2⟩
  left_inv p := Subtype.ext (csRectToCone_csConeToRect ((mem_csCone_iff d p.1).mp p.2).1.ne')
  right_inv p :=
    Subtype.ext (csConeToRect_csRectToCone ((mem_csRectangle_iff d p.1).mp p.2).1.ne')

/-- Definitional unfolding of `csConeEquivRect`. -/
theorem csConeEquivRect_def (d : ℕ) :
    csConeEquivRect d =
      { toFun := fun p ↦ ⟨csConeToRect p.1, csConeToRect_mem_csRectangle p.2⟩
        invFun := fun p ↦ ⟨csRectToCone p.1, csRectToCone_mem_csCone p.2⟩
        left_inv := fun p ↦
          Subtype.ext (csRectToCone_csConeToRect ((mem_csCone_iff d p.1).mp p.2).1.ne')
        right_inv := fun p ↦
          Subtype.ext
            (csConeToRect_csRectToCone ((mem_csRectangle_iff d p.1).mp p.2).1.ne') } := by
  rfl

/-- Forward coordinate evaluation of `csConeEquivRect`. -/
@[simp, grind =]
theorem csConeEquivRect_apply (d : ℕ) (p : csCone d) :
    (csConeEquivRect d p : ℝ × ℝ) = (p.1.1, p.1.2 / p.1.1) := by
  change csConeToRect p.1 = _
  exact csConeToRect_apply p.1

/-- Inverse coordinate evaluation of `csConeEquivRect`. -/
@[simp, grind =]
theorem csConeEquivRect_symm_apply (d : ℕ) (p : csRectangle d) :
    ((csConeEquivRect d).symm p : ℝ × ℝ) = (p.1.1, p.1.1 * p.1.2) := by
  change csRectToCone p.1 = _
  exact csRectToCone_apply p.1

end ConeAndRectangle

/-! ### 2. Linear Cone Isomorphism $\mathbf{C}_d : \mathbb{R}_{>0}^2 \to \mathcal{C}_d$ -/

section LinearConeIsomorphism

/-- `csLinTrans d y` agrees with matrix-vector multiplication `csLinTransMat d *ᵥ ![y.1, y.2]`. -/
theorem csLinTrans_eq_mulVec (d : ℕ) (y : ℝ × ℝ) :
    (csLinTrans d y).1 = (csLinTransMat d *ᵥ ![y.1, y.2]) 0 ∧
      (csLinTrans d y).2 = (csLinTransMat d *ᵥ ![y.1, y.2]) 1 := by
  simp [csLinTrans_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- For `2 ≤ d`, `csLinTransMat d` and `csLinTransInvMat d` are two-sided matrix inverses. -/
theorem csLinTransMat_mul_inv {d : ℕ} (hd : 2 ≤ d) :
    csLinTransMat d * csLinTransInvMat d = 1 ∧ csLinTransInvMat d * csLinTransMat d = 1 := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [hd0, hd1] <;>
        ring

/-- For `2 ≤ d`, `det (csLinTransMat d) = -d / (d - 1)` and
`|det (csLinTransMat d)| = d / (d - 1)`. -/
theorem det_csLinTransMat {d : ℕ} (hd : 2 ≤ d) :
    (csLinTransMat d).det = -(d : ℝ) / ((d : ℝ) - 1) ∧
      |(csLinTransMat d).det| = (d : ℝ) / ((d : ℝ) - 1) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hdet : (csLinTransMat d).det = -(d : ℝ) / ((d : ℝ) - 1) := by
    rw [Matrix.det_fin_two]
    simp only [csLinTransMat_apply, one_ne_zero, ↓reduceIte]
    field_simp [hd1.ne']
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet, abs_div, abs_neg, abs_of_pos hd0, abs_of_pos hd1]

/-- For `2 ≤ d`, `csLinTrans d` maps the positive quadrant $\mathbb{R}_{>0}^2$ into
$\mathcal{C}_d$. -/
theorem csLinTrans_mem_csCone {d : ℕ} (hd : 2 ≤ d) {y : ℝ × ℝ}
    (hy : y ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :
    csLinTrans d y ∈ csCone d := by
  obtain ⟨hy1, hy2⟩ := hy
  rw [Set.mem_Ioi] at hy1 hy2
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [mem_csCone_iff_sub_pos hd, csLinTrans_apply]
  refine ⟨?_, ?_⟩
  · have hsub : (y.1 + y.2) - (y.1 - y.2 / ((d : ℝ) - 1)) =
        y.2 * (1 + 1 / ((d : ℝ) - 1)) := by ring
    rw [hsub]
    exact mul_pos hy2 (by positivity)
  · have hsum : (y.1 + y.2) + ((d : ℝ) - 1) * (y.1 - y.2 / ((d : ℝ) - 1)) =
        (d : ℝ) * y.1 := by
      field_simp [hd1.ne']
      ring
    rw [hsum]
    exact mul_pos hd0 hy1

/-- For `2 ≤ d`, `csLinTransInv d` maps $\mathcal{C}_d$ into the positive quadrant
$\mathbb{R}_{>0}^2$. -/
theorem csLinTransInv_mem_quadrantPos {d : ℕ} (hd : 2 ≤ d) {η : ℝ × ℝ} (hη : η ∈ csCone d) :
    csLinTransInv d η ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd η).mp hη
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [Set.mem_prod, Set.mem_Ioi, Set.mem_Ioi, csLinTransInv_apply]
  exact ⟨div_pos hsum hd0, mul_pos (div_pos hd1 hd0) hsub⟩

/-- Left inverse identity `csLinTransInv d (csLinTrans d y) = y` for `2 ≤ d`. -/
theorem csLinTransInv_csLinTrans {d : ℕ} (hd : 2 ≤ d) (y : ℝ × ℝ) :
    csLinTransInv d (csLinTrans d y) = y := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  ext <;> simp only [csLinTransInv_apply, csLinTrans_apply] <;> field_simp [hd0, hd1] <;> ring

/-- Right inverse identity `csLinTrans d (csLinTransInv d η) = η` for `2 ≤ d`. -/
theorem csLinTrans_csLinTransInv {d : ℕ} (hd : 2 ≤ d) (η : ℝ × ℝ) :
    csLinTrans d (csLinTransInv d η) = η := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  ext <;> simp only [csLinTransInv_apply, csLinTrans_apply] <;> field_simp [hd0, hd1] <;> ring

/-- Explicit bijection between the positive quadrant $\mathbb{R}_{>0}^2$ and the
compound-symmetric cone $\mathcal{C}_d$ for `2 ≤ d`. -/
def quadrantPosEquivCsCone {d : ℕ} (hd : 2 ≤ d) :
    Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ≃ csCone d where
  toFun y := ⟨csLinTrans d y.1, csLinTrans_mem_csCone hd y.2⟩
  invFun η := ⟨csLinTransInv d η.1, csLinTransInv_mem_quadrantPos hd η.2⟩
  left_inv y := Subtype.ext (csLinTransInv_csLinTrans hd y.1)
  right_inv η := Subtype.ext (csLinTrans_csLinTransInv hd η.1)

/-- Definitional unfolding of `quadrantPosEquivCsCone`. -/
theorem quadrantPosEquivCsCone_def {d : ℕ} (hd : 2 ≤ d) :
    quadrantPosEquivCsCone hd =
      { toFun := fun y ↦ ⟨csLinTrans d y.1, csLinTrans_mem_csCone hd y.2⟩
        invFun := fun η ↦ ⟨csLinTransInv d η.1, csLinTransInv_mem_quadrantPos hd η.2⟩
        left_inv := fun y ↦ Subtype.ext (csLinTransInv_csLinTrans hd y.1)
        right_inv := fun η ↦ Subtype.ext (csLinTrans_csLinTransInv hd η.1) } := by
  rfl

/-- Forward coordinate evaluation of `quadrantPosEquivCsCone`. -/
@[simp, grind =]
theorem quadrantPosEquivCsCone_apply {d : ℕ} (hd : 2 ≤ d)
    (y : Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :
    (quadrantPosEquivCsCone hd y : ℝ × ℝ) =
      (y.1.1 + y.1.2, y.1.1 - y.1.2 / ((d : ℝ) - 1)) := by
  change csLinTrans d y.1 = _
  exact csLinTrans_apply d y.1

/-- Inverse coordinate evaluation of `quadrantPosEquivCsCone`. -/
@[simp, grind =]
theorem quadrantPosEquivCsCone_symm_apply {d : ℕ} (hd : 2 ≤ d) (η : csCone d) :
    ((quadrantPosEquivCsCone hd).symm η : ℝ × ℝ) =
      ((η.1.1 + ((d : ℝ) - 1) * η.1.2) / (d : ℝ),
        (((d : ℝ) - 1) / (d : ℝ)) * (η.1.1 - η.1.2)) := by
  change csLinTransInv d η.1 = _
  exact csLinTransInv_apply d η.1

end LinearConeIsomorphism

/-! ### 3. Appendix B Matrix Theorems -/

section AppendixBMatrices

/-- Positive-definiteness criterion for `csMatrix d η₁ η₂` when `2 ≤ d`:
`(csMatrix d η₁ η₂).PosDef ↔ (η₁, η₂) ∈ csCone d`. -/
theorem csMatrix_posDef_iff {d : ℕ} (hd : 2 ≤ d) (η₁ η₂ : ℝ) :
    (csMatrix d η₁ η₂).PosDef ↔ (η₁, η₂) ∈ csCone d := by
  have hd' : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  rw [csMatrix_def, Matrix.posDef_compoundSymmetric_iff hd', mem_csCone_iff]
  simp

/-- Eigenvalue-factor form of positive definiteness for `csMatrix d η₁ η₂` when `2 ≤ d`. -/
theorem csMatrix_posDef_iff_sub_pos {d : ℕ} (hd : 2 ≤ d) (η₁ η₂ : ℝ) :
    (csMatrix d η₁ η₂).PosDef ↔ 0 < η₁ - η₂ ∧ 0 < η₁ + ((d : ℝ) - 1) * η₂ := by
  rw [csMatrix_posDef_iff hd, mem_csCone_iff_sub_pos hd]

/-- **Positive-definite trace inequality** (Appendix B, Lemma `\label{trace_inequality}`):
for any positive-definite `B : Matrix (Fin d) (Fin d) ℝ` with `2 ≤ d`,
`-tr(B) / (d(d - 1)) < (1ᵀ B 1 - tr(B)) / (d(d - 1)) < tr(B) / d`. -/
theorem csMatrix_trace_inequality {d : ℕ} (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) :
    -B.trace / ((d : ℝ) * ((d : ℝ) - 1)) <
        (onesDotMulVecOne B - B.trace) / ((d : ℝ) * ((d : ℝ) - 1)) ∧
      (onesDotMulVecOne B - B.trace) / ((d : ℝ) * ((d : ℝ) - 1)) <
        B.trace / (d : ℝ) := by
  have hd' : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  simpa [onesDotMulVecOne_def] using hB.trace_inequality hd'

/-- Immediate trace-bound consequence (Appendix B, equation following `\label{trace_inequality}`):
`-tr(B) < 1ᵀ B 1 - tr(B) < (d - 1) tr(B)`. -/
theorem csMatrix_trace_bounds_consequence {d : ℕ} (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) :
    -B.trace < onesDotMulVecOne B - B.trace ∧
      onesDotMulVecOne B - B.trace < ((d : ℝ) - 1) * B.trace := by
  have hd' : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  have : Nonempty (Fin d) := Fintype.card_pos_iff.mp (by omega)
  have hpos : 0 < onesDotMulVecOne B := by
    simpa [onesDotMulVecOne_def] using hB.sum_pos
  have hlt : onesDotMulVecOne B < (d : ℝ) * B.trace := by
    simpa [onesDotMulVecOne_def] using hB.sum_lt_card_mul_trace hd'
  exact ⟨by linarith, by linarith⟩

/-- Optimal compound-symmetric matrix approximation $\hat{\mathbf{B}}$ (orthogonal Frobenius
projection) of a real $d \times d$ matrix `B`. -/
def optimalCsMatrix {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.optimalCompoundSymmetric B

/-- Definitional unfolding of `optimalCsMatrix`. -/
theorem optimalCsMatrix_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    optimalCsMatrix B = Matrix.optimalCompoundSymmetric B := by rfl

/-- Entry evaluation of `optimalCsMatrix`. -/
@[simp, grind =]
theorem optimalCsMatrix_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    optimalCsMatrix B i j =
      if i = j then B.trace / (d : ℝ)
      else ((∑ k : Fin d, ∑ l : Fin d, B k l) - B.trace) / ((d : ℝ) * ((d : ℝ) - 1)) := by
  rw [optimalCsMatrix_def, Matrix.optimalCompoundSymmetric_apply]
  simp

/-- Expansion of `optimalCsMatrix B` as `csMatrix d b̂₁ b̂₂`. -/
theorem optimalCsMatrix_eq_csMatrix {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    optimalCsMatrix B =
      csMatrix d (B.trace / (d : ℝ))
        ((onesDotMulVecOne B - B.trace) / ((d : ℝ) * ((d : ℝ) - 1))) := by
  rw [optimalCsMatrix_def, Matrix.optimalCompoundSymmetric_def, csMatrix_def,
    onesDotMulVecOne_def]
  simp

/-- Positive definiteness of `optimalCsMatrix B` when `B.PosDef` and `2 ≤ d`
(Appendix B, Lemma `\label{optimal_CS_mat}`). -/
theorem optimalCsMatrix_posDef {d : ℕ} (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) :
    (optimalCsMatrix B).PosDef := by
  rw [optimalCsMatrix_def]
  exact Matrix.optimalCompoundSymmetric_posDef hB (by simpa using hd)

/-- Frobenius-norm optimality of `optimalCsMatrix B` among all compound-symmetric matrices
(Appendix B, Lemma `\label{optimal_CS_mat}`). -/
theorem frobenius_norm_sq_sub_optimalCsMatrix_le {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (b₁ b₂ : ℝ) :
    ‖B - optimalCsMatrix B‖ ^ 2 ≤ ‖B - csMatrix d b₁ b₂‖ ^ 2 := by
  rw [optimalCsMatrix_def, csMatrix_def]
  exact Matrix.frobenius_norm_sq_sub_optimalCompoundSymmetric_le B b₁ b₂

/-- Trace-product invariance `tr(A B) = tr(A B̂)` for any compound-symmetric matrix `A`
(Appendix B, Lemma `\label{cs_trace_lemma}`). -/
theorem cs_trace_lemma {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (a₁ a₂ : ℝ) :
    (csMatrix d a₁ a₂ * B).trace = (csMatrix d a₁ a₂ * optimalCsMatrix B).trace := by
  rw [csMatrix_def, optimalCsMatrix_def]
  exact Matrix.trace_mul_optimalCompoundSymmetric B
    (Matrix.isCompoundSymmetric_compoundSymmetric a₁ a₂)

/-- Determinant of a compound-symmetric matrix `(csMatrix d b₁ b₂).det` for `1 ≤ d`
(Appendix B, Lemma `\label{mat_det_lem}`). -/
theorem mat_det_lem {d : ℕ} (hd : 1 ≤ d) (b₁ b₂ : ℝ) :
    (csMatrix d b₁ b₂).det = (b₁ - b₂) ^ (d - 1) * (b₁ + ((d : ℝ) - 1) * b₂) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  rw [csMatrix_def, Matrix.det_compoundSymmetric]
  simp

/-- Closed-form Sherman--Morrison inverse of a positive-definite compound-symmetric matrix
`(b₁, b₂) ∈ csCone d` and membership of the inverse entries in `csCone d`
(Appendix B, Lemma `\label{cs_inverse_entries}`). -/
theorem cs_inverse_entries {d : ℕ} (hd : 2 ≤ d) {b₁ b₂ : ℝ} (hb : (b₁, b₂) ∈ csCone d) :
    let b₁' := (b₁ + ((d : ℝ) - 2) * b₂) / ((b₁ - b₂) * (b₁ + ((d : ℝ) - 1) * b₂))
    let b₂' := -b₂ / ((b₁ - b₂) * (b₁ + ((d : ℝ) - 1) * b₂))
    (csMatrix d b₁ b₂)⁻¹ = csMatrix d b₁' b₂' ∧ (b₁', b₂') ∈ csCone d := by
  intro b₁' b₂'
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (b₁, b₂)).mp hb
  dsimp only at hsub hsum
  have hsum' : b₁ + ((Fintype.card (Fin d) : ℝ) - 1) * b₂ ≠ 0 := by simpa using hsum.ne'
  have hD : (b₁ - b₂) * (b₁ + ((d : ℝ) - 1) * b₂) ≠ 0 := mul_ne_zero hsub.ne' hsum.ne'
  refine ⟨?_, ?_⟩
  · rw [csMatrix_def, Matrix.inv_compoundSymmetric (ι := Fin d) hsub.ne' hsum', csMatrix_def]
    simp [b₁', b₂']
  · rw [mem_csCone_iff_sub_pos hd]
    refine ⟨?_, ?_⟩
    · have heq : b₁' - b₂' = (b₁ - b₂)⁻¹ := by
        simp only [b₁', b₂', ← sub_div]
        rw [div_eq_iff hD]
        calc (b₁ + ((d : ℝ) - 2) * b₂) - -b₂
            = b₁ + ((d : ℝ) - 1) * b₂ := by ring
          _ = (b₁ - b₂)⁻¹ * ((b₁ - b₂) * (b₁ + ((d : ℝ) - 1) * b₂)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hsub.ne', one_mul]
      rw [heq]
      exact inv_pos.mpr hsub
    · have heq : b₁' + ((d : ℝ) - 1) * b₂' = (b₁ + ((d : ℝ) - 1) * b₂)⁻¹ := by
        simp only [b₁', b₂', mul_div_assoc', ← add_div]
        rw [div_eq_iff hD]
        calc (b₁ + ((d : ℝ) - 2) * b₂) + ((d : ℝ) - 1) * -b₂
            = b₁ - b₂ := by ring
          _ = (b₁ + ((d : ℝ) - 1) * b₂)⁻¹ * ((b₁ - b₂) * (b₁ + ((d : ℝ) - 1) * b₂)) := by
            rw [mul_left_comm, inv_mul_cancel₀ hsum.ne', mul_one]
      rw [heq]
      exact inv_pos.mpr hsum

end AppendixBMatrices

/-! ### 4. Half-Precision / Covariance Bijection -/

section HalfPrecisionCovarianceBijection

private lemma csCovToHalfPrec_eq_csHalfPrecToCov (d : ℕ) (x y : ℝ) :
    csCovToHalfPrec d x y = csHalfPrecToCov d x y := by
  rw [csCovToHalfPrec_apply, csHalfPrecToCov_apply]

private lemma csHalfPrecToCov_sub {d : ℕ} (hd : 2 ≤ d) {η₁ η₂ : ℝ} (hη : (η₁, η₂) ∈ csCone d) :
    (csHalfPrecToCov d η₁ η₂).1 - (csHalfPrecToCov d η₁ η₂).2 = (2 * (η₁ - η₂))⁻¹ := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub hsum
  have hD : 2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsub.ne') hsum.ne'
  simp only [csHalfPrecToCov_apply, ← sub_div]
  rw [div_eq_iff hD]
  calc (η₁ + ((d : ℝ) - 2) * η₂) - -η₂
      = η₁ + ((d : ℝ) - 1) * η₂ := by ring
    _ = (2 * (η₁ - η₂))⁻¹ * (2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂)) := by
      rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hsub.ne'), one_mul]

private lemma csHalfPrecToCov_sum {d : ℕ} (hd : 2 ≤ d) {η₁ η₂ : ℝ} (hη : (η₁, η₂) ∈ csCone d) :
    (csHalfPrecToCov d η₁ η₂).1 + ((d : ℝ) - 1) * (csHalfPrecToCov d η₁ η₂).2 =
      (2 * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹ := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub hsum
  have hD : 2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsub.ne') hsum.ne'
  simp only [csHalfPrecToCov_apply, mul_div_assoc', ← add_div]
  rw [div_eq_iff hD]
  calc (η₁ + ((d : ℝ) - 2) * η₂) + ((d : ℝ) - 1) * -η₂
      = η₁ - η₂ := by ring
    _ = (2 * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹ * (2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂)) := by
      have hreorder : 2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂) =
          (2 * (η₁ + ((d : ℝ) - 1) * η₂)) * (η₁ - η₂) := by ring
      rw [hreorder, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hsum.ne'), one_mul]

/-- For `2 ≤ d`, `csHalfPrecToCov d` maps $\mathcal{C}_d$ into $\mathcal{C}_d$. -/
theorem csHalfPrecToCov_mem_csCone {d : ℕ} (hd : 2 ≤ d) {η₁ η₂ : ℝ} (hη : (η₁, η₂) ∈ csCone d) :
    csHalfPrecToCov d η₁ η₂ ∈ csCone d := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub hsum
  rw [mem_csCone_iff_sub_pos hd, csHalfPrecToCov_sub hd hη, csHalfPrecToCov_sum hd hη]
  exact ⟨by positivity, by positivity⟩

/-- For `2 ≤ d`, `csCovToHalfPrec d` maps $\mathcal{C}_d$ into $\mathcal{C}_d$. -/
theorem csCovToHalfPrec_mem_csCone {d : ℕ} (hd : 2 ≤ d) {σ₁ σ₂ : ℝ} (hσ : (σ₁, σ₂) ∈ csCone d) :
    csCovToHalfPrec d σ₁ σ₂ ∈ csCone d := by
  rw [csCovToHalfPrec_eq_csHalfPrecToCov]
  exact csHalfPrecToCov_mem_csCone hd hσ

/-- Left inverse identity `csCovToHalfPrec d (csHalfPrecToCov d η₁ η₂) = (η₁, η₂)` on
$\mathcal{C}_d$ when `2 ≤ d`. -/
theorem csCovToHalfPrec_csHalfPrecToCov {d : ℕ} (hd : 2 ≤ d) {η₁ η₂ : ℝ}
    (hη : (η₁, η₂) ∈ csCone d) :
    csCovToHalfPrec d (csHalfPrecToCov d η₁ η₂).1 (csHalfPrecToCov d η₁ η₂).2 = (η₁, η₂) := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (η₁, η₂)).mp hη
  dsimp only at hsub hsum
  have hD : 2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsub.ne') hsum.ne'
  have hden : 2 * ((csHalfPrecToCov d η₁ η₂).1 - (csHalfPrecToCov d η₁ η₂).2) *
      ((csHalfPrecToCov d η₁ η₂).1 + ((d : ℝ) - 1) * (csHalfPrecToCov d η₁ η₂).2) =
      (2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂))⁻¹ := by
    rw [csHalfPrecToCov_sub hd hη, csHalfPrecToCov_sum hd hη]
    field_simp [hsub.ne', hsum.ne']
  rw [csCovToHalfPrec_apply, hden]
  ext
  · dsimp only
    rw [div_inv_eq_mul, csHalfPrecToCov_apply]
    dsimp only
    have hnum : (η₁ + ((d : ℝ) - 2) * η₂) / (2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂)) +
        ((d : ℝ) - 2) * (-η₂ / (2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂))) =
        η₁ / (2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂)) := by
      rw [mul_div_assoc', ← add_div]
      congr 1
      ring
    rw [hnum, div_mul_cancel₀ _ hD]
  · dsimp only
    rw [div_inv_eq_mul, csHalfPrecToCov_apply]
    dsimp only
    rw [neg_div, neg_neg, div_mul_cancel₀ _ hD]

/-- Right inverse identity `csHalfPrecToCov d (csCovToHalfPrec d σ₁ σ₂) = (σ₁, σ₂)` on
$\mathcal{C}_d$ when `2 ≤ d`. -/
theorem csHalfPrecToCov_csCovToHalfPrec {d : ℕ} (hd : 2 ≤ d) {σ₁ σ₂ : ℝ}
    (hσ : (σ₁, σ₂) ∈ csCone d) :
    csHalfPrecToCov d (csCovToHalfPrec d σ₁ σ₂).1 (csCovToHalfPrec d σ₁ σ₂).2 = (σ₁, σ₂) := by
  rw [csCovToHalfPrec_eq_csHalfPrecToCov, ← csCovToHalfPrec_eq_csHalfPrecToCov d]
  exact csCovToHalfPrec_csHalfPrecToCov hd hσ

/-- Matrix identity $\boldsymbol{\Sigma} = \frac{1}{2}\boldsymbol{\mathcal{H}}^{-1}$ for
`(η₁, η₂) ∈ csCone d` when `2 ≤ d`. -/
theorem csMatrix_csHalfPrecToCov_eq_half_inv {d : ℕ} (hd : 2 ≤ d) {η₁ η₂ : ℝ}
    (hη : (η₁, η₂) ∈ csCone d) :
    csMatrix d (csHalfPrecToCov d η₁ η₂).1 (csHalfPrecToCov d η₁ η₂).2 =
      (2 : ℝ)⁻¹ • (csMatrix d η₁ η₂)⁻¹ := by
  rw [(cs_inverse_entries hd hη).1, csMatrix_def, csMatrix_def, Matrix.compoundSymmetric_smul]
  congr 1 <;> simp only [csHalfPrecToCov_apply] <;>
    · rw [show 2 * (η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂) =
          2 * ((η₁ - η₂) * (η₁ + ((d : ℝ) - 1) * η₂)) by ring, div_eq_mul_inv, mul_inv]
      ring

/-- Matrix identity $\boldsymbol{\mathcal{H}} = \frac{1}{2}\boldsymbol{\Sigma}^{-1}$ for
`(σ₁, σ₂) ∈ csCone d` when `2 ≤ d`. -/
theorem csMatrix_csCovToHalfPrec_eq_half_inv {d : ℕ} (hd : 2 ≤ d) {σ₁ σ₂ : ℝ}
    (hσ : (σ₁, σ₂) ∈ csCone d) :
    csMatrix d (csCovToHalfPrec d σ₁ σ₂).1 (csCovToHalfPrec d σ₁ σ₂).2 =
      (2 : ℝ)⁻¹ • (csMatrix d σ₁ σ₂)⁻¹ := by
  rw [(cs_inverse_entries hd hσ).1, csMatrix_def, csMatrix_def, Matrix.compoundSymmetric_smul]
  congr 1 <;> simp only [csCovToHalfPrec_apply] <;>
    · rw [show 2 * (σ₁ - σ₂) * (σ₁ + ((d : ℝ) - 1) * σ₂) =
          2 * ((σ₁ - σ₂) * (σ₁ + ((d : ℝ) - 1) * σ₂)) by ring, div_eq_mul_inv, mul_inv]
      ring

end HalfPrecisionCovarianceBijection

end Papers.arxiv_2212_13612

end
