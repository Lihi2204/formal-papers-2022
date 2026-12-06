module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Tekriwal, Joshua Miller,
   Jean-Baptiste Jeannin, "Formalization of Asymptotic Convergence for Stationary Iterative
   Methods", arXiv:2202.05587v3, https://arxiv.org/abs/2202.05587v3. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2202_05587.IterativeConvergence

/-!
# Gauss–Seidel Iteration, Reich's Theorem, and 1D Dirichlet Laplacian Application

This module formalizes Sections 5 and 6.1 of Tekriwal, Miller, and Jeannin (`arXiv:2202.05587v3`),
developing the Gauss–Seidel matrix splitting `A = A1 + A2`, complex positive definiteness
(`isPositiveDefinite`), Reich's sufficiency theorem for Gauss–Seidel eigenvalues, the asymptotic
convergence theorem for Gauss–Seidel iteration, and the application to the 1D finite-difference
Dirichlet Laplacian.

## Main declarations

- **Complex positive definiteness**: `isPositiveDefinite`, `isPositiveDefinite_def`,
  `isPositiveDefinite_iff_forall_re_dotProduct_pos`, `isPositiveDefinite_iff_posDef`,
  `isPositiveDefinite_iff_real_posDef`.
- **Gauss–Seidel splitting**: `gsA1`, `gsA1_def`, `gsA1_apply`, `gsA2`, `gsA2_def`, `gsA2_apply`,
  `gsA1_add_gsA2`, `gsA1_eq_diagPart_sub_strictLowerNegPart`, `gsA2_eq_neg_strictUpperNegPart`,
  `gsA1_isUnit`, `gsA1_isUnit_of_pos`, `gsIterMatrix_eq_gaussSeidelMatrix`,
  `neg_gsA1_inv_mul_gsA2_eq_gaussSeidelMatrix`, `gsA1_transpose`.
- **Reich's algebraic identities and sufficiency**: `reich_2_identity`, `reich_3_identity`,
  `reich_4_identity`, `reich_6_repaired`, `reich_algebraic_identity`, `reich_6_counterexample`,
  `reich_sufficiency`, `ostrowski_reich_gaussSeidel_iff`, `reich_sufficiency_spectralRadius`,
  `reich_sufficiency_lambda`, `gauss_seidel_converges`.
- **1D finite-difference Dirichlet Laplacian application**: `ahMat`, `ahMat_def`, `ahMat_apply`,
  `ahMat_isSymm`, `ahMat_diag_pos`, `ahMat_isUnit`, `ah_pd_general`, `ah_pd`,
  `gauss_seidel_ah_converges_general`, `gauss_seidel_ah_converges`,
  `gauss_seidel_ah_nonvacuous_witness`.

## Source correspondence

- `arXiv:2202.05587v3`, Sections 5 and 6.1 (`samplepaper.tex:737-946`):
  - Eq. (24) (`Ah`, `samplepaper.tex:901-927`): `ahMat`, instantiated via
    `Matrix.dirichletLaplacian1D`.
  - Gauss–Seidel splitting `(M_G, N_G)` (`samplepaper.tex:108, 213`): `gsA1`, `gsA2`, with
    `gsIterMatrix_eq_gaussSeidelMatrix` bridging `-(gsA1 A)⁻¹ * gsA2 A` to
    `Matrix.gaussSeidelMatrix A`.
  - Reich proof intermediate steps Eq. (14)–(19) (`samplepaper.tex:758-786`), repaired Eq. (20)
    (`samplepaper.tex:788-794`), and Eq. (22) (`samplepaper.tex:802-804`): `reich_2_identity`,
    `reich_3_identity`, `reich_4_identity`, `gsA1_transpose`, `reich_6_repaired`,
    `reich_algebraic_identity`, with counterexample `reich_6_counterexample`.
  - `is_positive_definite` (`samplepaper.tex:825`): `isPositiveDefinite` (bridged to
    `Matrix.PosDef` via `isPositiveDefinite_iff_posDef` and `isPositiveDefinite_iff_real_posDef`).
  - Theorem 2 (Reich's theorem, `samplepaper.tex:745-747`; `Reich_sufficiency`,
    `samplepaper.tex:818-823`): `reich_sufficiency`, `reich_sufficiency_lambda`,
    `reich_sufficiency_spectralRadius`, and Ostrowski–Reich equivalence
    `ostrowski_reich_gaussSeidel_iff`.
  - `Gauss_Seidel_converges` (`samplepaper.tex:845-853`): `gauss_seidel_converges`.
  - Example 1 (`example_pd`, `samplepaper.tex:856-879`), `Ah_pd` (`samplepaper.tex:935`), and
    `Gauss_seidel_Ah_converges` (`samplepaper.tex:940-943`): `ah_pd` / `ah_pd_general` and
    `gauss_seidel_ah_converges` / `gauss_seidel_ah_converges_general`.
-/

public section

namespace Papers.arxiv_2202_05587

open Filter
open scoped ComplexOrder Matrix Topology ENNReal

/-! ### 1. Complex Positive Definiteness -/

section PositiveDefinite

/-- Complex positive definiteness of a real matrix `A`: for every nonzero complex column vector
`x`, the quadratic form `(xᴴ * (RtoCMat A * x)) 0 0` has strictly positive real part. -/
def isPositiveDefinite {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  ∀ x : Fin (n + 1) → ℂ, x ≠ 0 →
    0 < ((conjugateTransposeC (Matrix.replicateCol (Fin 1) x) *
      (RtoCMat A * Matrix.replicateCol (Fin 1) x)) 0 0).re

/-- Definitional unfolding of `isPositiveDefinite`. -/
theorem isPositiveDefinite_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    isPositiveDefinite A ↔
      ∀ x : Fin (n + 1) → ℂ, x ≠ 0 →
        0 < ((conjugateTransposeC (Matrix.replicateCol (Fin 1) x) *
          (RtoCMat A * Matrix.replicateCol (Fin 1) x)) 0 0).re :=
  Iff.rfl

/-- Dot-product form of `isPositiveDefinite`: `isPositiveDefinite A` holds iff
`0 < (star x ⬝ᵥ (RtoCMat A *ᵥ x)).re` for every nonzero `x : Fin (n + 1) → ℂ`. -/
theorem isPositiveDefinite_iff_forall_re_dotProduct_pos {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    isPositiveDefinite A ↔
      ∀ x : Fin (n + 1) → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (RtoCMat A *ᵥ x)).re := by
  simp_rw [isPositiveDefinite_def, conjugateTransposeC_replicateCol_mul_mulVec]

/-- Bridge equating `isPositiveDefinite A` with `(RtoCMat A).PosDef` when `A` is symmetric. -/
@[simp, grind =]
theorem isPositiveDefinite_iff_posDef {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) : isPositiveDefinite A ↔ (RtoCMat A).PosDef := by
  have hH : (RtoCMat A).IsHermitian := RtoCMat_isHermitian hA
  rw [isPositiveDefinite_iff_forall_re_dotProduct_pos, Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro hpd
    refine ⟨hH, fun x hx ↦ ?_⟩
    exact RCLike.pos_iff.mpr
      ⟨hpd x hx, RCLike.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm x x)⟩
  · rintro ⟨_, hpd⟩ x hx
    exact (RCLike.pos_iff.mp (hpd hx)).1

/-- Bridge equating `isPositiveDefinite A` with real `Matrix.PosDef A` when `A` is symmetric. -/
theorem isPositiveDefinite_iff_real_posDef {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) : isPositiveDefinite A ↔ A.PosDef := by
  rw [isPositiveDefinite_iff_posDef hA]
  constructor
  · intro hC
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hA)
      fun x hx ↦ ?_
    rw [star_trivial]
    let xc : Fin (n + 1) → ℂ := RtoCVec x
    have hxc : xc ≠ 0 := by simpa [xc, RtoCVec_eq_zero_iff] using hx
    have hre : (star xc ⬝ᵥ (RtoCMat A *ᵥ xc)).re = x ⬝ᵥ (A *ᵥ x) := by
      rw [← RtoCVec_mulVec]
      simp only [xc, dotProduct, Pi.star_apply, RtoCVec_apply, Complex.star_def,
        Complex.conj_ofReal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← hre]
    exact (RCLike.pos_iff.mp (hC.dotProduct_mulVec_pos hxc)).1
  · intro hR
    rw [← isPositiveDefinite_iff_posDef hA, isPositiveDefinite_iff_forall_re_dotProduct_pos]
    intro x hx
    let u : Fin (n + 1) → ℝ := fun i ↦ (x i).re
    let v : Fin (n + 1) → ℝ := fun i ↦ (x i).im
    have hre : (star x ⬝ᵥ (RtoCMat A *ᵥ x)).re = u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (A *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, RtoCMat_apply, Pi.star_apply, Complex.re_sum,
        Finset.mul_sum, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero,
        neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]
      dsimp only [u, v]
    have hu_nn : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
      simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg u
    have hv_nn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
      simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg v
    rw [hre]
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv0
        apply hx
        exact funext fun i ↦ Complex.ext
          (by simpa [u] using congr_fun hu i) (by simpa [v] using congr_fun hv0 i)
      have hv_pos : 0 < v ⬝ᵥ (A *ᵥ v) := by
        simpa only [star_trivial] using hR.dotProduct_mulVec_pos hv
      linarith
    · have hu_pos : 0 < u ⬝ᵥ (A *ᵥ u) := by
        simpa only [star_trivial] using hR.dotProduct_mulVec_pos hu
      linarith

end PositiveDefinite

/-! ### 2. Gauss–Seidel Splitting -/

section GaussSeidelSplitting

/-- Lower-triangular Gauss–Seidel matrix `gsA1 A`, keeping entries `(i, j)` with `j ≤ i`. -/
def gsA1 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j : Fin (n + 1) ↦ if (j : ℕ) ≤ (i : ℕ) then A i j else 0

/-- Definitional formula for `gsA1`. -/
theorem gsA1_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    gsA1 A = Matrix.of fun i j : Fin (n + 1) ↦ if (j : ℕ) ≤ (i : ℕ) then A i j else 0 := by
  rfl

/-- Entrywise formula for `gsA1`. -/
@[simp, grind =]
theorem gsA1_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin (n + 1)) :
    gsA1 A i j = if (j : ℕ) ≤ (i : ℕ) then A i j else 0 := by rfl

/-- Strictly upper-triangular Gauss–Seidel remainder `gsA2 A`, keeping entries with `i < j`. -/
def gsA2 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j : Fin (n + 1) ↦ if (i : ℕ) < (j : ℕ) then A i j else 0

/-- Definitional formula for `gsA2`. -/
theorem gsA2_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    gsA2 A = Matrix.of fun i j : Fin (n + 1) ↦ if (i : ℕ) < (j : ℕ) then A i j else 0 := by
  rfl

/-- Entrywise formula for `gsA2`. -/
@[simp, grind =]
theorem gsA2_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin (n + 1)) :
    gsA2 A i j = if (i : ℕ) < (j : ℕ) then A i j else 0 := by rfl

/-- Additive Gauss–Seidel decomposition `gsA1 A + gsA2 A = A`. -/
theorem gsA1_add_gsA2 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    gsA1 A + gsA2 A = A := by
  ext i j
  simp only [Matrix.add_apply, gsA1_apply, gsA2_apply]
  split_ifs with h1 h2
  · omega
  · ring
  · ring
  · omega

/-- Identification of `gsA1 A` with `A.diagPart - A.strictLowerNegPart`. -/
theorem gsA1_eq_diagPart_sub_strictLowerNegPart {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    gsA1 A = A.diagPart - A.strictLowerNegPart := by
  ext i j
  rw [Matrix.sub_apply, gsA1_apply, A.strictLowerNegPart_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij_nat : (i : ℕ) < (j : ℕ) := hij
    have hnot : ¬ (j : ℕ) ≤ (i : ℕ) := by omega
    rw [A.diagPart_apply_ne hij.ne]
    simp [hij.not_gt, hnot]
  · simp
  · have hji_nat : (j : ℕ) < (i : ℕ) := hji
    have hle : (j : ℕ) ≤ (i : ℕ) := hji_nat.le
    rw [A.diagPart_apply_ne hji.ne']
    simp [hji, hle]

/-- Identification of `gsA2 A` with `-A.strictUpperNegPart`. -/
theorem gsA2_eq_neg_strictUpperNegPart {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    gsA2 A = -A.strictUpperNegPart := by
  ext i j
  rw [Matrix.neg_apply, gsA2_apply, A.strictUpperNegPart_apply]
  by_cases hij : i < j
  · have hij_nat : (i : ℕ) < (j : ℕ) := hij
    simp [hij, hij_nat]
  · have hnot : ¬ (i : ℕ) < (j : ℕ) := hij
    simp [hij, hnot]

/-- `gsA1 A` is a unit whenever all diagonal entries of `A` are nonzero. -/
theorem gsA1_isUnit {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hdiag : ∀ i : Fin (n + 1), A i i ≠ 0) : IsUnit (gsA1 A) := by
  rw [gsA1_eq_diagPart_sub_strictLowerNegPart]
  exact (Matrix.isMatrixSplitting_gaussSeidel hdiag).isUnit

/-- `gsA1 A` is a unit whenever all diagonal entries of `A` are strictly positive. -/
theorem gsA1_isUnit_of_pos {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hdiag : ∀ i : Fin (n + 1), 0 < A i i) : IsUnit (gsA1 A) :=
  gsA1_isUnit fun i ↦ (hdiag i).ne'

/-- Equivalence between `-(gsA1 A)⁻¹ * gsA2 A` and `A.gaussSeidelMatrix`. -/
theorem gsIterMatrix_eq_gaussSeidelMatrix {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    -(gsA1 A)⁻¹ * gsA2 A = A.gaussSeidelMatrix := by
  rw [Matrix.neg_mul, ← Matrix.mul_neg, gsA1_eq_diagPart_sub_strictLowerNegPart,
    gsA2_eq_neg_strictUpperNegPart, neg_neg, A.gaussSeidelMatrix_def]

/-- Equivalence between `-((gsA1 A)⁻¹ * gsA2 A)` and `A.gaussSeidelMatrix`. -/
theorem neg_gsA1_inv_mul_gsA2_eq_gaussSeidelMatrix {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    -((gsA1 A)⁻¹ * gsA2 A) = A.gaussSeidelMatrix := by
  rw [← Matrix.neg_mul, gsIterMatrix_eq_gaussSeidelMatrix]

/-- Transpose identity for symmetric `A`: `(gsA1 A)ᵀ = A.diagPart + gsA2 A`. -/
theorem gsA1_transpose {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hsymm : A.IsSymm) :
    (gsA1 A)ᵀ = A.diagPart + gsA2 A := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.add_apply, gsA1_apply, gsA2_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij_nat : (i : ℕ) < (j : ℕ) := hij
    have hle : (i : ℕ) ≤ (j : ℕ) := hij_nat.le
    rw [A.diagPart_apply_ne hij.ne, hsymm.apply j i]
    simp [hle, hij_nat]
  · simp
  · have hji_nat : (j : ℕ) < (i : ℕ) := hji
    have hnot_le : ¬ (i : ℕ) ≤ (j : ℕ) := by omega
    have hnot_lt : ¬ (i : ℕ) < (j : ℕ) := by omega
    rw [A.diagPart_apply_ne hji.ne']
    simp [hnot_le, hnot_lt]

end GaussSeidelSplitting

/-! ### 3. Reich Algebraic Identities, Eq. (20) Counterexample, and Sufficiency -/

section ReichTheorem

/-- First Reich eigenpair identity: `star z ⬝ᵥ (RtoCMat (gsA2 A) *ᵥ z) = -μ * (star z ⬝ᵥ
(RtoCMat (gsA1 A) *ᵥ z))` for an eigenpair `(μ, z)` of `-(gsA1 A)⁻¹ * gsA2 A`. -/
theorem reich_2_identity {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : ∀ i : Fin (n + 1), A i i ≠ 0) {μ : ℂ} {z : Fin (n + 1) → ℂ}
    (heig : RtoCMat (-(gsA1 A)⁻¹ * gsA2 A) *ᵥ z = μ • z) :
    star z ⬝ᵥ (RtoCMat (gsA2 A) *ᵥ z) = -μ * (star z ⬝ᵥ (RtoCMat (gsA1 A) *ᵥ z)) := by
  have hunit : IsUnit (gsA1 A) := gsA1_isUnit hdiag
  have hdet : IsUnit (gsA1 A).det := (gsA1 A).isUnit_iff_isUnit_det.mp hunit
  have hmul : RtoCMat (gsA1 A) * RtoCMat (-(gsA1 A)⁻¹ * gsA2 A) = -RtoCMat (gsA2 A) := by
    rw [← RtoCMat_mul, ← RtoCMat_neg, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (gsA1 A) hdet, Matrix.one_mul]
  have hvec : RtoCMat (gsA2 A) *ᵥ z = (-μ) • (RtoCMat (gsA1 A) *ᵥ z) := by
    have h1 := congr_arg (fun v ↦ -(RtoCMat (gsA1 A) *ᵥ v)) heig
    simp only [Matrix.mulVec_mulVec, hmul, Matrix.neg_mulVec, neg_neg, Matrix.mulVec_smul,
      ← neg_smul] at h1
    exact h1
  rw [hvec, dotProduct_smul, smul_eq_mul]

/-- Second Reich eigenpair identity:
`star z ⬝ᵥ (RtoCMat A *ᵥ z) = (1 - μ) * (star z ⬝ᵥ (RtoCMat (gsA1 A) *ᵥ z))`. -/
theorem reich_3_identity {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : ∀ i : Fin (n + 1), A i i ≠ 0) {μ : ℂ} {z : Fin (n + 1) → ℂ}
    (heig : RtoCMat (-(gsA1 A)⁻¹ * gsA2 A) *ᵥ z = μ • z) :
    star z ⬝ᵥ (RtoCMat A *ᵥ z) = (1 - μ) * (star z ⬝ᵥ (RtoCMat (gsA1 A) *ᵥ z)) := by
  have hsplit : RtoCMat A = RtoCMat (gsA1 A) + RtoCMat (gsA2 A) := by
    rw [← RtoCMat_add, gsA1_add_gsA2]
  rw [hsplit, Matrix.add_mulVec, dotProduct_add, reich_2_identity A hdiag heig]
  ring

private lemma star_dotProduct_RtoCMat_mulVec {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (z : Fin (n + 1) → ℂ) :
    star (star z ⬝ᵥ (RtoCMat M *ᵥ z)) = star z ⬝ᵥ (RtoCMat Mᵀ *ᵥ z) := by
  have h1 : star (star z ⬝ᵥ (RtoCMat M *ᵥ z)) = star (RtoCMat M *ᵥ z) ⬝ᵥ z := by
    simp [dotProduct, mul_comm]
  rw [h1, Matrix.star_mulVec, ← RtoCMat_conjTranspose, Matrix.dotProduct_mulVec]

/-- Third Reich eigenpair identity for symmetric `A`:
`star z ⬝ᵥ (RtoCMat A *ᵥ z) = (1 - star μ) * (star z ⬝ᵥ (RtoCMat (gsA1 A)ᵀ *ᵥ z))`. -/
theorem reich_4_identity {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : ∀ i : Fin (n + 1), A i i ≠ 0) (hsymm : A.IsSymm)
    {μ : ℂ} {z : Fin (n + 1) → ℂ}
    (heig : RtoCMat (-(gsA1 A)⁻¹ * gsA2 A) *ᵥ z = μ • z) :
    star z ⬝ᵥ (RtoCMat A *ᵥ z) = (1 - star μ) * (star z ⬝ᵥ (RtoCMat (gsA1 A)ᵀ *ᵥ z)) := by
  have h := congr_arg star (reich_3_identity A hdiag heig)
  rw [star_dotProduct_RtoCMat_mulVec, hsymm.eq, star_mul, star_sub, star_one,
    star_dotProduct_RtoCMat_mulVec, mul_comm _ (1 - star μ)] at h
  exact h

/-- Repaired fourth Reich eigenpair identity with the missing `-μ` factor restored on the second
term when `μ ≠ 1`. -/
theorem reich_6_repaired {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : ∀ i : Fin (n + 1), A i i ≠ 0) (hsymm : A.IsSymm)
    {μ : ℂ} {z : Fin (n + 1) → ℂ}
    (heig : RtoCMat (-(gsA1 A)⁻¹ * gsA2 A) *ᵥ z = μ • z) (hμ : μ ≠ 1) :
    star z ⬝ᵥ (RtoCMat A *ᵥ z) =
      (1 - star μ) * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)) +
        ((-μ * (1 - star μ)) / (1 - μ)) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) := by
  have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hsplit_t : RtoCMat (gsA1 A)ᵀ = RtoCMat A.diagPart + RtoCMat (gsA2 A) := by
    rw [gsA1_transpose hsymm, RtoCMat_add]
  have h4 := reich_4_identity A hdiag hsymm heig
  rw [hsplit_t, Matrix.add_mulVec, dotProduct_add, mul_add,
    reich_2_identity A hdiag heig] at h4
  have h3 := reich_3_identity A hdiag heig
  have hquot : star z ⬝ᵥ (RtoCMat (gsA1 A) *ᵥ z) =
      (star z ⬝ᵥ (RtoCMat A *ᵥ z)) / (1 - μ) :=
    eq_div_of_mul_eq h1μ (by rw [mul_comm, ← h3])
  rw [hquot] at h4
  conv_lhs => rw [h4]
  field_simp [h1μ]

/-- Division-free Reich algebraic identity for any symmetric `A` with nonzero diagonal and any
eigenpair `(μ, z)` of `-(gsA1 A)⁻¹ * gsA2 A`:
`(1 - cMod μ ^ 2) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) = cMod (1 - μ) ^ 2 * (star z ⬝ᵥ
(RtoCMat A.diagPart *ᵥ z))`. -/
theorem reich_algebraic_identity {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : ∀ i : Fin (n + 1), A i i ≠ 0) (hsymm : A.IsSymm)
    {μ : ℂ} {z : Fin (n + 1) → ℂ}
    (heig : RtoCMat (-(gsA1 A)⁻¹ * gsA2 A) *ᵥ z = μ • z) :
    ((1 - cMod μ ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) =
      ((cMod (1 - μ) ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)) := by
  have hsplit_t : RtoCMat (gsA1 A)ᵀ = RtoCMat A.diagPart + RtoCMat (gsA2 A) := by
    rw [gsA1_transpose hsymm, RtoCMat_add]
  have h4 := reich_4_identity A hdiag hsymm heig
  rw [hsplit_t, Matrix.add_mulVec, dotProduct_add, mul_add,
    reich_2_identity A hdiag heig] at h4
  have h3 := reich_3_identity A hdiag heig
  have hstep : (1 - μ) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) =
      (1 - star μ) * (1 - μ) * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)) -
        μ * (1 - star μ) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) := by
    calc
      (1 - μ) * (star z ⬝ᵥ (RtoCMat A *ᵥ z))
          = (1 - μ) * ((1 - star μ) * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)) +
              (1 - star μ) * (-μ * (star z ⬝ᵥ (RtoCMat (gsA1 A) *ᵥ z)))) := by
            rw [← h4]
      _ = (1 - star μ) * (1 - μ) * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)) -
            μ * (1 - star μ) * ((1 - μ) * (star z ⬝ᵥ (RtoCMat (gsA1 A) *ᵥ z))) := by
            ring
      _ = (1 - star μ) * (1 - μ) * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)) -
            μ * (1 - star μ) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) := by
            rw [← h3]
  have hcomb : (1 - star μ * μ) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) =
      (1 - star μ) * (1 - μ) * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)) := by
    have hadd := congr_arg (fun w ↦ w + μ * (1 - star μ) * (star z ⬝ᵥ (RtoCMat A *ᵥ z))) hstep
    simp only [sub_add_cancel] at hadd
    calc
      (1 - star μ * μ) * (star z ⬝ᵥ (RtoCMat A *ᵥ z))
          = (1 - μ) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) +
              μ * (1 - star μ) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) := by ring
      _ = (1 - star μ) * (1 - μ) * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)) := hadd
  have hnorm_μ : star μ * μ = ((cMod μ ^ 2 : ℝ) : ℂ) := by
    rw [← conjc_eq_star, conjc_mul_self]
  have hstar_sub : star (1 - μ) = 1 - star μ := by simp
  have hnorm_sub : (1 - star μ) * (1 - μ) = ((cMod (1 - μ) ^ 2 : ℝ) : ℂ) := by
    rw [← hstar_sub, ← conjc_eq_star, conjc_mul_self]
  rw [← hnorm_sub, ← hcomb, hnorm_μ, Complex.ofReal_sub, Complex.ofReal_one]

/-- Counterexample demonstrating that omitting the `-μ` factor in substituting
`(1 - star μ) * (star z ⬝ᵥ (RtoCMat (gsA2 A) *ᵥ z))` breaks both the intermediate substitution
and the resulting quadratic identity on the genuine `2 × 2` symmetric positive definite matrix
`Matrix.poissonTridiag 2` with Gauss–Seidel eigenpair `μ = 1 / 4` and `z = ![2, 1]`. -/
theorem reich_6_counterexample :
    let A := Matrix.poissonTridiag 2
    let μ : ℂ := 1 / 4
    let z : Fin 2 → ℂ := ![2, 1]
    IsUnit A ∧
      (∀ i : Fin 2, 0 < A i i) ∧
      A.IsSymm ∧
      isPositiveDefinite A ∧
      z ≠ 0 ∧
      RtoCMat (-(gsA1 A)⁻¹ * gsA2 A) *ᵥ z = μ • z ∧
      1 - μ ≠ 0 ∧
      (1 - star μ) * (star z ⬝ᵥ (RtoCMat (gsA2 A) *ᵥ z)) ≠
        ((1 - star μ) / (1 - μ)) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) ∧
      star z ⬝ᵥ (RtoCMat A *ᵥ z) ≠
        (1 - star μ) * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)) +
          ((1 - star μ) / (1 - μ)) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) := by
  intro A μ z
  have hpd_real : A.PosDef := Matrix.posDef_poissonTridiag 2
  have hsymm : A.IsSymm := Matrix.isSymm_poissonTridiag 2
  have hunit : IsUnit A := hpd_real.isUnit
  have hdiag : ∀ i : Fin 2, 0 < A i i := fun i ↦ by
    fin_cases i <;> simp [A, Matrix.poissonTridiag_apply]
  have hpd : isPositiveDefinite A := (isPositiveDefinite_iff_real_posDef hsymm).mpr hpd_real
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h1 := congr_fun hz0 1
    simp [z] at h1
  have hinv_A1 : (gsA1 A)⁻¹ =
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (1 / 2 : ℝ) else 0)
        else (if j = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ))) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, gsA1_apply, Matrix.poissonTridiag_apply]
    norm_num
  have heig : RtoCMat (-(gsA1 A)⁻¹ * gsA2 A) *ᵥ z = μ • z := by
    ext i
    rw [Matrix.neg_mul, RtoCMat_neg, RtoCMat_mul, hinv_A1]
    fin_cases i <;>
      simp [A, μ, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, gsA2_apply,
        Matrix.poissonTridiag_apply]
    norm_num
  have h1μ : 1 - μ ≠ 0 := by norm_num [μ]
  have hsub_ne : (1 - star μ) * (star z ⬝ᵥ (RtoCMat (gsA2 A) *ᵥ z)) ≠
      ((1 - star μ) / (1 - μ)) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) := by
    have hlhs : (1 - star μ) * (star z ⬝ᵥ (RtoCMat (gsA2 A) *ᵥ z)) = (-3 / 2 : ℂ) := by
      simp [A, μ, z, dotProduct, Matrix.mulVec, Fin.sum_univ_two, gsA2_apply,
        Matrix.poissonTridiag_apply, map_ofNat]
      norm_num
    have hrhs : ((1 - star μ) / (1 - μ)) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) = (6 : ℂ) := by
      simp [A, μ, z, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.poissonTridiag_apply,
        map_ofNat]
      norm_num
    rw [hlhs, hrhs]
    norm_num
  have hfull_ne : star z ⬝ᵥ (RtoCMat A *ᵥ z) ≠
      (1 - star μ) * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)) +
        ((1 - star μ) / (1 - μ)) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)) := by
    have hA_val : star z ⬝ᵥ (RtoCMat A *ᵥ z) = (6 : ℂ) := by
      simp [A, z, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.poissonTridiag_apply,
        map_ofNat]
      norm_num
    have hD_val : star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z) = (10 : ℂ) := by
      simp [A, z, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagPart_apply_eq,
        Matrix.diagPart_apply_ne, Matrix.poissonTridiag_apply, map_ofNat]
      norm_num
    rw [hA_val, hD_val]
    have hstar : star μ = (1 / 4 : ℂ) := by norm_num [μ]
    rw [hstar]
    norm_num [μ]
  exact ⟨hunit, hdiag, hsymm, hpd, hz_ne, heig, h1μ, hsub_ne, hfull_ne⟩

private lemma re_dotProduct_diagPart_pos {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hdiag : ∀ i : Fin (n + 1), 0 < A i i) {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)).re := by
  have hdiag_mat : RtoCMat A.diagPart = Matrix.diagonal fun i : Fin (n + 1) ↦ (A i i : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hre : (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)).re =
      ∑ i : Fin (n + 1), A i i * cMod (z i) ^ 2 := by
    rw [hdiag_mat]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : star (z i) * ((A i i : ℂ) * z i) =
        ((A i i * cMod (z i) ^ 2 : ℝ) : ℂ) := by
      calc
        star (z i) * ((A i i : ℂ) * z i) = (A i i : ℂ) * (star (z i) * z i) := by ring
        _ = (A i i : ℂ) * ((cMod (z i) ^ 2 : ℝ) : ℂ) := by
          rw [← conjc_eq_star, conjc_mul_self]
        _ = ((A i i * cMod (z i) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hterm, Complex.ofReal_re]
  rw [hre]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
  have hterm_pos : 0 < A i₀ i₀ * cMod (z i₀) ^ 2 :=
    mul_pos (hdiag i₀) (pow_pos (cMod_pos_of_ne_zero hi₀) 2)
  have hterm_le : A i₀ i₀ * cMod (z i₀) ^ 2 ≤
      ∑ i : Fin (n + 1), A i i * cMod (z i) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hdiag i).le (sq_nonneg (cMod (z i))))
      (Finset.mem_univ i₀)
  exact hterm_pos.trans_le hterm_le

/-- **Reich's sufficiency theorem**: if `A` is a real symmetric matrix with strictly positive
diagonal entries and `isPositiveDefinite A`, then every complex eigenvalue `μ` of the Gauss–Seidel
iteration matrix `-(gsA1 A)⁻¹ * gsA2 A` satisfies `cMod μ < 1`. -/
theorem reich_sufficiency {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : ∀ i : Fin (n + 1), 0 < A i i)
    (hsymm : ∀ i j : Fin (n + 1), A i j = A j i)
    (hpd : isPositiveDefinite A) :
    let S_mat := RtoCMat (-(gsA1 A)⁻¹ * gsA2 A)
    ∀ μ : ℂ, Module.End.HasEigenvalue S_mat.mulVecLin μ → cMod μ < 1 := by
  intro S_mat μ hμ
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  have hz_ne : z ≠ 0 := hz.2
  have heig : S_mat *ᵥ z = μ • z := by
    simpa [Matrix.mulVecLin_apply] using hz.apply_eq_smul
  have hsymm_mat : A.IsSymm := Matrix.IsSymm.ext fun i j ↦ hsymm j i
  have hdiag_ne : ∀ i : Fin (n + 1), A i i ≠ 0 := fun i ↦ (hdiag i).ne'
  have hAz_pos : 0 < (star z ⬝ᵥ (RtoCMat A *ᵥ z)).re :=
    (isPositiveDefinite_iff_forall_re_dotProduct_pos A).mp hpd z hz_ne
  have hμ1 : μ ≠ 1 := by
    intro h1
    have h3 := reich_3_identity A hdiag_ne heig
    rw [h1, sub_self, zero_mul] at h3
    rw [h3, Complex.zero_re] at hAz_pos
    exact lt_irrefl 0 hAz_pos
  have hid := congr_arg Complex.re (reich_algebraic_identity A hdiag_ne hsymm_mat heig)
  have hre_l : (((1 - cMod μ ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ (RtoCMat A *ᵥ z))).re =
      (1 - cMod μ ^ 2) * (star z ⬝ᵥ (RtoCMat A *ᵥ z)).re :=
    Complex.re_ofReal_mul (1 - cMod μ ^ 2) (star z ⬝ᵥ (RtoCMat A *ᵥ z))
  have hre_r : (((cMod (1 - μ) ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z))).re =
      cMod (1 - μ) ^ 2 * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)).re :=
    Complex.re_ofReal_mul (cMod (1 - μ) ^ 2) (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z))
  rw [hre_l, hre_r] at hid
  have hDz_pos : 0 < (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)).re :=
    re_dotProduct_diagPart_pos hdiag hz_ne
  have h1μ_pos : 0 < cMod (1 - μ) ^ 2 :=
    pow_pos (cMod_pos_of_ne_zero (sub_ne_zero.mpr hμ1.symm)) 2
  have hrhs_pos : 0 < cMod (1 - μ) ^ 2 * (star z ⬝ᵥ (RtoCMat A.diagPart *ᵥ z)).re :=
    mul_pos h1μ_pos hDz_pos
  rw [← hid] at hrhs_pos
  have h1_sub_pos : 0 < 1 - cMod μ ^ 2 := pos_of_mul_pos_left hrhs_pos hAz_pos.le
  nlinarith [cMod_nonneg μ]

private lemma RtoCMat_diagPart {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    RtoCMat A.diagPart = (RtoCMat A).diagPart := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma RtoCMat_strictLowerNegPart {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    RtoCMat A.strictLowerNegPart = (RtoCMat A).strictLowerNegPart := by
  ext i j
  by_cases hij : j < i <;> simp [hij]

private lemma RtoCMat_strictUpperNegPart {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    RtoCMat A.strictUpperNegPart = (RtoCMat A).strictUpperNegPart := by
  ext i j
  by_cases hij : i < j <;> simp [hij]

private lemma RtoCMat_gaussSeidelMatrix {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    RtoCMat A.gaussSeidelMatrix = (RtoCMat A).gaussSeidelMatrix := by
  rw [A.gaussSeidelMatrix_def, (RtoCMat A).gaussSeidelMatrix_def, RtoCMat_mul, RtoCMat_inv,
    RtoCMat_sub, RtoCMat_diagPart, RtoCMat_strictLowerNegPart, RtoCMat_strictUpperNegPart]

/-- Full Ostrowski–Reich equivalence via
`Matrix.IsHermitian.spectralRadius_gaussSeidelMatrix_lt_one_iff_posDef`: for symmetric `A` with
strictly positive diagonal entries,
`spectralRadius ℂ (RtoCMat (-(gsA1 A)⁻¹ * gsA2 A)) < 1 ↔ isPositiveDefinite A`. -/
theorem ostrowski_reich_gaussSeidel_iff {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hdiag : ∀ i : Fin (n + 1), 0 < A i i) (hsymm : A.IsSymm) :
    spectralRadius ℂ (RtoCMat (-(gsA1 A)⁻¹ * gsA2 A)) < 1 ↔ isPositiveDefinite A := by
  have hH : (RtoCMat A).IsHermitian := RtoCMat_isHermitian hsymm
  have hdiagC : ∀ i : Fin (n + 1), 0 < RtoCMat A i i := fun i ↦
    RCLike.pos_iff.mpr ⟨by simpa using hdiag i, by simp⟩
  rw [gsIterMatrix_eq_gaussSeidelMatrix, RtoCMat_gaussSeidelMatrix,
    hH.spectralRadius_gaussSeidelMatrix_lt_one_iff_posDef hdiagC,
    isPositiveDefinite_iff_posDef hsymm]

/-- Spectral-radius form of Reich's sufficiency theorem. -/
theorem reich_sufficiency_spectralRadius {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : ∀ i : Fin (n + 1), 0 < A i i)
    (hsymm : ∀ i j : Fin (n + 1), A i j = A j i)
    (hpd : isPositiveDefinite A) :
    spectralRadius ℂ (RtoCMat (-(gsA1 A)⁻¹ * gsA2 A)) < 1 :=
  (spectralRadius_lt_one_iff_forall_hasEigenvalue _).mpr
    (reich_sufficiency A hdiag hsymm hpd)

/-- Jordan-diagonal indexed form of Reich's sufficiency theorem matching the Coq statement in
`samplepaper.tex:818-823`: every diagonal entry `lambda S_G i` of the Jordan normal form of
`S_G = RtoCMat (-(gsA1 A)⁻¹ * gsA2 A)` satisfies `cMod (lambda S_G i) < 1`. -/
theorem reich_sufficiency_lambda {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : ∀ i : Fin (n + 1), 0 < A i i)
    (hsymm : ∀ i j : Fin (n + 1), A i j = A j i)
    (hpd : isPositiveDefinite A) :
    let S_G := RtoCMat (-(gsA1 A)⁻¹ * gsA2 A)
    ∀ i : Fin (n + 1), cMod (lambda S_G i) < 1 :=
  (forall_cMod_lambda_lt_one_iff _).mpr (reich_sufficiency A hdiag hsymm hpd)

/-- **Asymptotic convergence of Gauss–Seidel iteration**: for an invertible real symmetric
matrix `A` with strictly positive diagonal entries and `isPositiveDefinite A`, the Gauss–Seidel
iteration `iterSeq (m + 1) x0 b (gsA1 A) (gsA2 A)` converges to `A⁻¹ *ᵥ b` for every initial
guess `x0`. -/
theorem gauss_seidel_converges {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ)
    (hA : IsUnit A)
    (hdiag : ∀ i : Fin (n + 1), 0 < A i i)
    (hsymm : ∀ i j : Fin (n + 1), A i j = A j i)
    (hpd : isPositiveDefinite A) :
    let x := A⁻¹ *ᵥ b
    ∀ x0 : Fin (n + 1) → ℝ,
      Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b (gsA1 A) (gsA2 A) - x))
        atTop (nhds 0) := by
  have hA1 : IsUnit (gsA1 A) := gsA1_isUnit_of_pos hdiag
  have hsplit : A = gsA1 A + gsA2 A := (gsA1_add_gsA2 A).symm
  have heig : ∀ μ : ℂ,
      Module.End.HasEigenvalue (RtoCMat (-((gsA1 A)⁻¹ * gsA2 A))).mulVecLin μ →
        cMod μ < 1 := by
    intro μ hμ
    rw [← Matrix.neg_mul] at hμ
    exact reich_sufficiency A hdiag hsymm hpd μ hμ
  exact (iter_convergence A b (gsA1 A) (gsA2 A) hA hA1 hsplit).mp heig

end ReichTheorem

/-! ### 4. Application to the 1D Finite-Difference Dirichlet Laplacian -/

section DirichletLaplacianApplication

/-- The `(n + 1) × (n + 1)` 1D finite-difference Dirichlet Laplacian coefficient matrix `ahMat n h`
with grid spacing `h`, instantiated via `Matrix.dirichletLaplacian1D (n + 1) h`. -/
noncomputable def ahMat (n : ℕ) (h : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.dirichletLaplacian1D (n + 1) h

/-- Definitional formula for `ahMat`. -/
theorem ahMat_def (n : ℕ) (h : ℝ) :
    ahMat n h = Matrix.dirichletLaplacian1D (n + 1) h := by rfl

/-- Entrywise formula for `ahMat`. -/
@[simp, grind =]
theorem ahMat_apply (n : ℕ) (h : ℝ) (i j : Fin (n + 1)) :
    ahMat n h i j = (1 / h ^ 2) * Matrix.poissonTridiag (n + 1) i j := by
  rw [ahMat_def, Matrix.dirichletLaplacian1D_apply]

/-- `ahMat n h` is symmetric for every `n` and `h`. -/
theorem ahMat_isSymm (n : ℕ) (h : ℝ) : (ahMat n h).IsSymm :=
  Matrix.isSymm_dirichletLaplacian1D (n + 1) h

/-- Every diagonal entry of `ahMat n h` is strictly positive whenever `0 < h`. -/
theorem ahMat_diag_pos {n : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin (n + 1)) :
    0 < ahMat n h i i := by
  rw [ahMat_apply, Matrix.poissonTridiag_apply]
  simp only [↓reduceIte]
  positivity

/-- `ahMat n h` is invertible whenever `h ≠ 0`. -/
theorem ahMat_isUnit {n : ℕ} {h : ℝ} (hh : h ≠ 0) : IsUnit (ahMat n h) :=
  (Matrix.posDef_dirichletLaplacian1D (n + 1) hh).isUnit

/-- Positive definiteness of `ahMat n h` for arbitrary dimension `n + 1` and step size `0 < h`. -/
theorem ah_pd_general {n : ℕ} (h : ℝ) (hh : 0 < h) : isPositiveDefinite (ahMat n h) :=
  (isPositiveDefinite_iff_real_posDef (ahMat_isSymm n h)).mpr
    (Matrix.posDef_dirichletLaplacian1D (n + 1) hh.ne')

/-- Positive definiteness of the `3 × 3` finite-difference matrix `ahMat 2 h` for `0 < h`. -/
theorem ah_pd (h : ℝ) (hh : 0 < h) : isPositiveDefinite (ahMat 2 h) :=
  ah_pd_general h hh

/-- Gauss–Seidel convergence for the `(n + 1) × (n + 1)` 1D finite-difference Dirichlet Laplacian
system `ahMat n h *ᵥ x = b` with any `0 < h` and right-hand side `b`. -/
theorem gauss_seidel_ah_converges_general {n : ℕ} (b : Fin (n + 1) → ℝ) (h : ℝ) (hh : 0 < h) :
    let A := ahMat n h
    let x := A⁻¹ *ᵥ b
    ∀ x0 : Fin (n + 1) → ℝ,
      Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b (gsA1 A) (gsA2 A) - x))
        atTop (nhds 0) :=
  gauss_seidel_converges (ahMat n h) b (ahMat_isUnit hh.ne') (ahMat_diag_pos hh)
    (fun i j ↦ (ahMat_isSymm n h).apply j i) (ah_pd_general h hh)

/-- Gauss–Seidel convergence for the `3 × 3` 1D finite-difference Dirichlet Laplacian system
`ahMat 2 h *ᵥ x = b` with any `0 < h` and right-hand side `b`. -/
theorem gauss_seidel_ah_converges (b : Fin 3 → ℝ) (h : ℝ) (hh : 0 < h) :
    let A := ahMat 2 h
    let x := A⁻¹ *ᵥ b
    ∀ x0 : Fin 3 → ℝ,
      Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b (gsA1 A) (gsA2 A) - x))
        atTop (nhds 0) :=
  gauss_seidel_ah_converges_general b h hh

/-- Concrete non-vacuity check on `Fin 3` (`h = 1 / 4`, `b = fun _ ↦ -1`): all hypotheses of
`gauss_seidel_converges` hold simultaneously, `x = ![-(3 / 32), -(1 / 8), -(3 / 32)]` is the
exact inverse solution `A⁻¹ *ᵥ b`, and the Gauss–Seidel iterates from `x0 = 0` converge to `x`. -/
theorem gauss_seidel_ah_nonvacuous_witness :
    let A := ahMat 2 (1 / 4)
    let b : Fin 3 → ℝ := fun _ ↦ -1
    let x : Fin 3 → ℝ := ![-(3 / 32), -(1 / 8), -(3 / 32)]
    IsUnit A ∧
      (∀ i : Fin 3, 0 < A i i) ∧
      (∀ i j : Fin 3, A i j = A j i) ∧
      isPositiveDefinite A ∧
      A⁻¹ *ᵥ b = x ∧
      Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) 0 b (gsA1 A) (gsA2 A) - x))
        atTop (nhds 0) := by
  intro A b x
  have hh : (0 : ℝ) < 1 / 4 := by norm_num
  have hunit : IsUnit A := ahMat_isUnit hh.ne'
  have hdiag : ∀ i : Fin 3, 0 < A i i := ahMat_diag_pos hh
  have hsymm : ∀ i j : Fin 3, A i j = A j i := fun i j ↦ (ahMat_isSymm 2 (1 / 4)).apply j i
  have hpd : isPositiveDefinite A := ah_pd (1 / 4) hh
  have hAx : A *ᵥ x = b := by
    ext i
    fin_cases i <;>
      simp [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ahMat_apply,
        Matrix.poissonTridiag_apply] <;>
      norm_num
  have hinv : A⁻¹ *ᵥ b = x := by
    have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hunit
    calc
      A⁻¹ *ᵥ b = A⁻¹ *ᵥ (A *ᵥ x) := by rw [hAx]
      _ = (A⁻¹ * A) *ᵥ x := by rw [Matrix.mulVec_mulVec]
      _ = x := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  have hconv : Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) 0 b (gsA1 A) (gsA2 A) - x))
      atTop (nhds 0) := by
    dsimp only [A] at hinv
    dsimp only [A]
    rw [← hinv]
    exact gauss_seidel_ah_converges b (1 / 4) hh 0
  exact ⟨hunit, hdiag, hsymm, hpd, hinv, hconv⟩

end DirichletLaplacianApplication

end Papers.arxiv_2202_05587
