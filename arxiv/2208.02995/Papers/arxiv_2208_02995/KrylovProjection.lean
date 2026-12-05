module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Janna, Andrea Franceschini,
   Jacob B. Schroder, and Luke Olson, "Parallel Energy-Minimization Prolongation for Algebraic
   Multigrid", arXiv:2208.02995, https://arxiv.org/abs/2208.02995 (SIAM J. Sci. Comput.,
   2023-09-26, DOI: https://doi.org/10.1137/22m1513794). Original paper copyright (c) 2022-2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning
public import Papers.arxiv_2208_02995.ClassicalAMG
public import Papers.arxiv_2208_02995.ConstrainedMinimization

/-!
# Krylov Subspace Projection, Nullspace Equivalence, and CG Energy Monitoring

Formalization of Sections 3.1 (`\label{sect:min}`) and 3.3 and the orthogonal projector `\Pi_B`
from `EMIN.tex` (`arXiv:2208.02995`):

1. **Orthogonal projector (`Papers.«arxiv-2208.02995».orthoProjB`, $\Pi_B$)**:
   `Bᵀ.nullSpaceProj` is symmetric, idempotent, PSD, annihilates `B`/`Bᵀ`, projects onto
   `ker Bᵀ`, vanishes on `range B`, and equals `1 - B * (Bᵀ * B)⁻¹ * Bᵀ`, `1 - Q * Qᵀ`, and
   `Z * Zᵀ` (with existence of `Z`).
2. **Shifted tentative prolongation & trace expansion (`\eqref{eq:trInc}`, repaired
   `\eqref{eqn:mindeltaw}`)**: shifts `w = w₀ + δw` and `W = W₀ + ΔW`, exact trace splitting around
   `W₀`, and equivalence with `δw ⬝ᵥ (K *ᵥ δw) + 2 * (w₀ ⬝ᵥ (K *ᵥ δw)) - 2 * (f ⬝ᵥ δw)`.
3. **Projected system, nullspace equivalence, & Krylov subspace (`\eqref{eq:projSys}` repaired,
   `\eqref{K_m}`)**: four-way `List.TFAE` between KKT solvability, `projEnergyOp K B *ᵥ δw =
   orthoProjB B *ᵥ (f - K *ᵥ w₀)`, quadratic minimization over `{δ | Bᵀ *ᵥ δ = 0}`, and
   `(Zᵀ * K * Z) *ᵥ u = Zᵀ *ᵥ (f - K *ᵥ w₀)`; Krylov intertwining and `Matrix.cgIterate`
   optimality and finite termination.
4. **CG energy monitoring (`\eqref{eq:CG_a}`–`\eqref{relRed}`)**: line-search optimality of
   `cgStepAlpha`, exact signed drop `cgEnergyDiff A b x p = -((p ⬝ᵥ r)^2 / (p ⬝ᵥ (A *ᵥ p))) < 0`,
   and sign cancellation in `\eqref{relRed}`.
5. **Errata 1 & 3 witnesses**: explicit SPD counterexamples refuting the misprinted signs in
   `\eqref{eqn:mindeltaw}`/`\eqref{eq:projSys}` and `\eqref{eq:CG_dEa}`.

## Main declarations

- `Papers.«arxiv-2208.02995».orthoProjB`, `orthoProjB_def`, `orthoProjB_zero`, `orthoProjB_isSymm`,
  `orthoProjB_transpose`, `orthoProjB_mul_self`, `posSemidef_orthoProjB`,
  `transpose_mul_orthoProjB`, `orthoProjB_mul`, `orthoProjB_mulVec_eq_self_iff`,
  `range_mulVecLin_orthoProjB`, `ker_mulVecLin_orthoProjB`,
  `toEuclideanLin_orthoProjB_eq_starProjection_ker`, `orthoProjB_eq_one_sub_gram`,
  `orthoProjB_eq_one_sub_gram_of_hasFullRowRank`, `orthoProjB_eq_one_sub_mul_transpose`,
  `orthoProjB_eq_Z_mul_transpose`, `orthoProjB_eq_Z_mul_transpose_of_add`,
  `exists_orthonormalBasis_ker_transpose`.
- `Papers.«arxiv-2208.02995».prolongationMat_eq_prolongation`, `transpose_mulVec_add_eq_iff`,
  `add_mul_eq_iff_of_mul_eq`, `transpose_constraintMatrix_mulVec_add_eq_iff`,
  `trace_prolongation_add_eq`, `trace_prolongation_increment_eq_quad`,
  `trace_prolongation_add_eq_quad`.
- `Papers.«arxiv-2208.02995».projEnergyOp`, `projEnergyOp_def`, `isSymm_projEnergyOp`,
  `posSemidef_projEnergyOp`, `posDef_reducedEnergyOp`, `projSys_tfae`,
  `existsUnique_nullspace_of_kkt`, `saddlePoint_sol_eq_add_nullspace`,
  `trace_prolongation_add_isLeast_of_projSys`, `projEnergyOp_pow_mul_orthoProjB`,
  `projEnergyOp_pow_mulVec_orthoProjB`, `map_krylovSubspace_reducedEnergyOp`,
  `cgIterate_nullspace_optimality`.
- `Papers.«arxiv-2208.02995».cgAlphaNum`, `cgAlphaDen`, `cgStepAlpha`, `cgErrorEnergy`,
  `cgEnergyDiff`, `cgAlphaDen_pos`, `cgErrorEnergy_eq_sub_mulVec`, `cgErrorEnergy_add_smul_eq`,
  `isLeast_cgErrorEnergy_lineSearch`, `cgEnergyDiff_eq`, `cgEnergyDiff_eq_neg_div`,
  `cgEnergyDiff_neg`, `relRed_iff_neg_div_neg`, `cgRelRed_iff`.
- `Papers.«arxiv-2208.02995».erratum_projSys_sign_fin_two`,
  `Papers.«arxiv-2208.02995».erratum_cg_energy_diff_sign_fin_two`.

## Source correspondence

- `EMIN.tex`:
  - `EMIN.tex:189, 259-277`: `orthoProjB`, `orthoProjB_eq_one_sub_gram`,
    `orthoProjB_eq_one_sub_mul_transpose`, `orthoProjB_eq_Z_mul_transpose`.
  - Section 3.1 (`EMIN.tex:198-288`): `\eqref{eq:vec_tent_constraint}`, `\eqref{eq:trInc}`,
    `\eqref{eqn:mindeltaw}` (repaired), `\eqref{eq:projSys}` (repaired), and `\eqref{K_m}`.
  - Section 3.3 (`EMIN.tex:520-581`): `\eqref{eq:CG_a}`–`\eqref{relRed}`.

## Formalization notes

- **Sign on `f` in (3.18) and (3.21) (`EMIN.tex:245, 268`)**:
  Since `energyRhs` defines `f` via `-A_fc`, `tr(A_fcᵀ * ΔW) = -(f ⬝ᵥ δw)`, so
  (3.18) has `- 2 fᵀ δw` rather than `+ 2 fᵀ δw`, and (3.21) has
  RHS `Π_B (f - K w_0)` rather than `-Π_B (f + K w_0)`. Witnessed by
  `Papers.arxiv_2208_02995.erratum_projSys_sign_fin_two`.
- **Sign on CG energy increment in (3.35) (`EMIN.tex:568`)**:
  `ΔE_{k+1} = -α_num² / α_den < 0` (as in (3.34)),
  not `+α_num² / α_den`. Witnessed by
  `Papers.arxiv_2208_02995.erratum_cg_energy_diff_sign_fin_two`.
-/

@[expose] public section

namespace Papers.arxiv_2208_02995

open Matrix
open scoped InnerProductSpace

private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) : (B *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Bᵀ *ᵥ y) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]

private lemma sum_subtype_eq_sum_univ_real {α : Type*} [Fintype α] {p : α → Prop}
    [DecidablePred p] (f : α → ℝ) (hf : ∀ a : α, ¬ p a → f a = 0) :
    (∑ a : {a : α // p a}, f a.1) = ∑ a : α, f a := by
  have h := Fintype.sum_subtype_add_sum_subtype p f
  have hzero : (∑ a : {a : α // ¬ p a}, f a.1) = 0 := Finset.sum_eq_zero fun a _ ↦ hf a.1 a.2
  linarith

private lemma sum_rowPartition_of_mem_real {F C : Type*} [Fintype F] [Fintype C]
    {pat : Finset (F × C)} (g : F → C → ℝ) (hg : ∀ i c, (i, c) ∉ pat → g i c = 0) :
    (∑ e : PatternIdx pat, g e.1.1 e.1.2) = ∑ i : F, ∑ c : C, g i c := by
  classical
  rw [Fintype.sum_equiv (rowPartitionEquiv pat) (fun e : PatternIdx pat ↦ g e.1.1 e.1.2)
    (fun x ↦ g x.1 x.2.1) (fun _ ↦ rfl), Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦
    sum_subtype_eq_sum_univ_real (fun c ↦ g i c) (fun c hc ↦ hg i c hc)

private lemma matrix_eq_of_mulVec_eq {m k : Type*} [Fintype k] (M₁ M₂ : Matrix m k ℝ)
    (h : ∀ x : k → ℝ, M₁ *ᵥ x = M₂ *ᵥ x) : M₁ = M₂ := by
  classical
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (h (Pi.single j 1)) i

/-! ### 1. Orthogonal Null-Space Projector `orthoProjB` ($\Pi_B$) -/

section OrthoProjB

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- Orthogonal projector `orthoProjB B = Bᵀ.nullSpaceProj : Matrix m m ℝ` onto `ker Bᵀ`. -/
noncomputable def orthoProjB (B : Matrix m n ℝ) : Matrix m m ℝ := Bᵀ.nullSpaceProj

/-- Definitional expansion of `Papers.«arxiv-2208.02995».orthoProjB`. -/
theorem orthoProjB_def (B : Matrix m n ℝ) : orthoProjB B = Bᵀ.nullSpaceProj := rfl

@[simp, grind =] theorem orthoProjB_zero : orthoProjB (0 : Matrix m n ℝ) = 1 := by
  rw [orthoProjB_def, Matrix.transpose_zero, Matrix.nullSpaceProj_zero]

/-- `orthoProjB B` is symmetric. -/
theorem orthoProjB_isSymm (B : Matrix m n ℝ) : (orthoProjB B).IsSymm :=
  orthoProjB_def B ▸ (Matrix.isHermitian_nullSpaceProj Bᵀ).isSymm

@[simp, grind =] theorem orthoProjB_transpose (B : Matrix m n ℝ) :
    (orthoProjB B)ᵀ = orthoProjB B := (orthoProjB_isSymm B).eq

@[simp, grind =] theorem orthoProjB_mul_self (B : Matrix m n ℝ) :
    orthoProjB B * orthoProjB B = orthoProjB B := by
  rw [orthoProjB_def, Matrix.nullSpaceProj_mul_self]

/-- `orthoProjB B` is positive semidefinite. -/
theorem posSemidef_orthoProjB (B : Matrix m n ℝ) : (orthoProjB B).PosSemidef :=
  orthoProjB_def B ▸ Matrix.posSemidef_nullSpaceProj Bᵀ

@[simp, grind =] theorem transpose_mul_orthoProjB (B : Matrix m n ℝ) : Bᵀ * orthoProjB B = 0 := by
  rw [orthoProjB_def, Matrix.mul_nullSpaceProj_eq_zero]

@[simp, grind =] theorem orthoProjB_mul (B : Matrix m n ℝ) : orthoProjB B * B = 0 := by
  rw [orthoProjB_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    Matrix.nullSpaceProj_mul_conjTranspose Bᵀ

/-- `orthoProjB B *ᵥ x = x` if and only if `Bᵀ *ᵥ x = 0`. -/
theorem orthoProjB_mulVec_eq_self_iff (B : Matrix m n ℝ) (x : m → ℝ) :
    orthoProjB B *ᵥ x = x ↔ Bᵀ *ᵥ x = 0 := by
  rw [orthoProjB_def, Matrix.nullSpaceProj_mulVec_eq_self_iff]

/-- The range of `(orthoProjB B).mulVecLin` is `LinearMap.ker Bᵀ.mulVecLin`. -/
theorem range_mulVecLin_orthoProjB (B : Matrix m n ℝ) :
    LinearMap.range (orthoProjB B).mulVecLin = LinearMap.ker Bᵀ.mulVecLin := by
  rw [orthoProjB_def, Matrix.range_mulVecLin_nullSpaceProj]

/-- The kernel of `(orthoProjB B).mulVecLin` is `LinearMap.range B.mulVecLin`. -/
theorem ker_mulVecLin_orthoProjB (B : Matrix m n ℝ) :
    LinearMap.ker (orthoProjB B).mulVecLin = LinearMap.range B.mulVecLin := by
  ext y; simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun hy ↦ ⟨B.pinv *ᵥ y, ?_⟩, fun ⟨lam, h⟩ ↦ ?_⟩
  · have hsymm : (Bᵀ.pinv * Bᵀ)ᵀ = Bᵀ.pinv * Bᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isHermitian_pinv_mul Bᵀ).eq
    have hBt_pinv : Bᵀ.pinv = B.pinvᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose B
    have hproj_eq : Bᵀ.pinv * Bᵀ = B * B.pinv := by
      rw [← hsymm, Matrix.transpose_mul, Matrix.transpose_transpose, hBt_pinv,
        Matrix.transpose_transpose]
    rw [orthoProjB_def, Matrix.nullSpaceProj_def, hproj_eq, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, sub_eq_zero] at hy
    exact hy.symm
  · rw [← h, Matrix.mulVec_mulVec, orthoProjB_mul, Matrix.zero_mulVec]

/-- On `EuclideanSpace ℝ m`, `(orthoProjB B).toEuclideanLin` equals orthogonal projection onto
`LinearMap.ker Bᵀ.toEuclideanLin`. -/
theorem toEuclideanLin_orthoProjB_eq_starProjection_ker (B : Matrix m n ℝ) :
    (orthoProjB B).toEuclideanLin =
      (LinearMap.ker Bᵀ.toEuclideanLin).starProjection.toLinearMap :=
  orthoProjB_def B ▸ Matrix.toEuclideanLin_nullSpaceProj_eq_starProjection_ker Bᵀ

/-- When `B.mulVec` is injective, `orthoProjB B = 1 - B * (Bᵀ * B)⁻¹ * Bᵀ`. -/
theorem orthoProjB_eq_one_sub_gram [DecidableEq n] {B : Matrix m n ℝ}
    (hB : Function.Injective B.mulVec) : orthoProjB B = 1 - B * (Bᵀ * B)⁻¹ * Bᵀ := by
  have hBpinv : B.pinv = (Bᵀ * B)⁻¹ * Bᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hB
  have hsymm : (Bᵀ * B)ᵀ = Bᵀ * B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_conjTranspose_mul_self B).eq
  have hBt : Bᵀ.pinv = B * (Bᵀ * B)⁻¹ := calc
    Bᵀ.pinv = B.pinvᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose B
    _ = B * ((Bᵀ * B)⁻¹)ᵀ := by rw [hBpinv, Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = B * (Bᵀ * B)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsymm]
  rw [orthoProjB_def, Matrix.nullSpaceProj_def, hBt, Matrix.mul_assoc]

/-- Full-row-rank `Bᵀ` variant of `orthoProjB_eq_one_sub_gram`. -/
theorem orthoProjB_eq_one_sub_gram_of_hasFullRowRank [DecidableEq n] {B : Matrix m n ℝ}
    (hB : Bᵀ.HasFullRowRank) : orthoProjB B = 1 - B * (Bᵀ * B)⁻¹ * Bᵀ :=
  orthoProjB_eq_one_sub_gram (by
    simpa only [Matrix.transpose_transpose] using
      Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mp hB)

/-- QR-range representation: if `Q.IsUnitaryCols` and `range Q.mulVecLin = range B.mulVecLin`,
then `orthoProjB B = 1 - Q * Qᵀ`. -/
theorem orthoProjB_eq_one_sub_mul_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix m n ℝ} {Q : Matrix m k ℝ} (hQ : Q.IsUnitaryCols)
    (hQR : LinearMap.range Q.mulVecLin = LinearMap.range B.mulVecLin) :
    orthoProjB B = 1 - Q * Qᵀ := by
  classical
  have hQQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ
  refine matrix_eq_of_mulVec_eq _ _ fun x ↦ ?_
  have hQ_ker : Qᵀ *ᵥ ((1 - Q * Qᵀ) *ᵥ x) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQQ,
      Matrix.one_mul, sub_self, Matrix.zero_mulVec]
  have hB_ker : Bᵀ *ᵥ ((1 - Q * Qᵀ) *ᵥ x) = 0 := by
    ext j
    obtain ⟨v, hv⟩ := hQR ▸ LinearMap.mem_range_self B.mulVecLin (Pi.single j 1)
    have h1 : (Bᵀ *ᵥ ((1 - Q * Qᵀ) *ᵥ x)) j = (B.mulVecLin (Pi.single j 1)) ⬝ᵥ
        ((1 - Q * Qᵀ) *ᵥ x) := by
      rw [Matrix.mulVecLin_apply, mulVec_dotProduct_eq, dotProduct_comm, dotProduct_single, mul_one]
    rw [h1, ← hv, Matrix.mulVecLin_apply, mulVec_dotProduct_eq, hQ_ker, dotProduct_zero,
      Pi.zero_apply]
  have hkeep := (orthoProjB_mulVec_eq_self_iff B ((1 - Q * Qᵀ) *ᵥ x)).mpr hB_ker
  have hkill : orthoProjB B *ᵥ ((Q * Qᵀ) *ᵥ x) = 0 := by
    obtain ⟨u, hu⟩ := hQR ▸ LinearMap.mem_range_self Q.mulVecLin (Qᵀ *ᵥ x)
    rw [← Matrix.mulVec_mulVec]
    change orthoProjB B *ᵥ Q.mulVecLin (Qᵀ *ᵥ x) = 0
    rw [← hu, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, orthoProjB_mul, Matrix.zero_mulVec]
  rw [← hkeep, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, hkill, sub_zero]

/-- Nullspace-basis representation: if `Z.IsUnitaryCols` and
`LinearMap.range Z.mulVecLin = LinearMap.ker Bᵀ.mulVecLin`, then `orthoProjB B = Z * Zᵀ`. -/
theorem orthoProjB_eq_Z_mul_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix m n ℝ} {Z : Matrix m k ℝ} (hZ : Z.IsUnitaryCols)
    (hZR : LinearMap.range Z.mulVecLin = LinearMap.ker Bᵀ.mulVecLin) :
    orthoProjB B = Z * Zᵀ := by
  have hZZ : Zᵀ * Z = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hZ
  refine matrix_eq_of_mulVec_eq _ _ fun x ↦ ?_
  have hkeep : orthoProjB B *ᵥ ((Z * Zᵀ) *ᵥ x) = (Z * Zᵀ) *ᵥ x := by
    rw [orthoProjB_mulVec_eq_self_iff]
    change (Z * Zᵀ) *ᵥ x ∈ LinearMap.ker Bᵀ.mulVecLin
    rw [← hZR]; exact ⟨Zᵀ *ᵥ x, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  have hkill : orthoProjB B *ᵥ (x - (Z * Zᵀ) *ᵥ x) = 0 := by
    set y := x - (Z * Zᵀ) *ᵥ x
    have hZy : Zᵀ *ᵥ y = 0 := by
      dsimp only [y]; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hZZ,
        Matrix.one_mul, sub_self]
    obtain ⟨u, hu⟩ := show orthoProjB B *ᵥ y ∈ LinearMap.range Z.mulVecLin by
      rw [hZR, ← range_mulVecLin_orthoProjB B]; exact LinearMap.mem_range_self _ y
    have hZu_fix : orthoProjB B *ᵥ (Z *ᵥ u) = Z *ᵥ u := by
      rw [orthoProjB_mulVec_eq_self_iff]
      change Z *ᵥ u ∈ LinearMap.ker Bᵀ.mulVecLin
      rw [← hZR]; exact LinearMap.mem_range_self _ u
    have hdot : (Z *ᵥ u) ⬝ᵥ (Z *ᵥ u) = 0 := calc
      (Z *ᵥ u) ⬝ᵥ (Z *ᵥ u) = (Z *ᵥ u) ⬝ᵥ (orthoProjB B *ᵥ y) := by rw [← hu]; rfl
      _ = (orthoProjB B *ᵥ (Z *ᵥ u)) ⬝ᵥ y := by
          rw [dotProduct_comm, mulVec_dotProduct_eq, orthoProjB_transpose, dotProduct_comm]
      _ = u ⬝ᵥ (Zᵀ *ᵥ y) := by rw [hZu_fix, mulVec_dotProduct_eq]
      _ = 0 := by rw [hZy, dotProduct_zero]
    have hZu0 : Z *ᵥ u = 0 :=
      dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using hdot)
    exact hu.symm.trans hZu0
  calc orthoProjB B *ᵥ x
      = orthoProjB B *ᵥ ((Z * Zᵀ) *ᵥ x + (x - (Z * Zᵀ) *ᵥ x)) := by rw [add_sub_cancel]
    _ = (Z * Zᵀ) *ᵥ x := by rw [Matrix.mulVec_add, hkeep, hkill, add_zero]

/-- Complementary orthogonal-basis representation from `Q * Qᵀ + Z * Zᵀ = 1`. -/
theorem orthoProjB_eq_Z_mul_transpose_of_add {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    [DecidableEq k₁] {B : Matrix m n ℝ} {Q : Matrix m k₁ ℝ} {Z : Matrix m k₂ ℝ}
    (hQ : Q.IsUnitaryCols) (hQR : LinearMap.range Q.mulVecLin = LinearMap.range B.mulVecLin)
    (hadd : Q * Qᵀ + Z * Zᵀ = 1) : orthoProjB B = Z * Zᵀ := by
  rw [orthoProjB_eq_one_sub_mul_transpose hQ hQR, ← hadd, add_sub_cancel_left]

/-- Every matrix `B : Matrix m n ℝ` admits an orthonormal basis matrix `Z : Matrix m (Fin k) ℝ`
for `ker Bᵀ`, satisfying `Z.IsUnitaryCols`, `range Z.mulVecLin = ker Bᵀ.mulVecLin`, and
`Z * Zᵀ = orthoProjB B`. -/
theorem exists_orthonormalBasis_ker_transpose (B : Matrix m n ℝ) :
    ∃ (k : ℕ) (Z : Matrix m (Fin k) ℝ),
      Z.IsUnitaryCols ∧ LinearMap.range Z.mulVecLin = LinearMap.ker Bᵀ.mulVecLin ∧
        Z * Zᵀ = orthoProjB B := by
  let S : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.ker Bᵀ.toEuclideanLin
  let k := Module.finrank ℝ S
  let b : OrthonormalBasis (Fin k) ℝ S := stdOrthonormalBasis ℝ S
  let Z : Matrix m (Fin k) ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ m) i
  have hZ : Z.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext j₁ j₂
    have hinner : ∑ i : m, (b j₁ : EuclideanSpace ℝ m) i * (b j₂ : EuclideanSpace ℝ m) i =
        ⟪b j₁, b j₂⟫_ℝ := by
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [dotProduct]
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, star_trivial, Z, Matrix.of_apply]
    rw [hinner]; exact orthonormal_iff_ite.mp b.orthonormal j₁ j₂
  have hZR : LinearMap.range Z.mulVecLin = LinearMap.ker Bᵀ.mulVecLin := by
    ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hx ↦ ?_⟩
    · subst hu
      have hx_mem : WithLp.toLp 2 (Z *ᵥ u) ∈ S := by
        have hsum : WithLp.toLp 2 (Z *ᵥ u) = ∑ j : Fin k, u j • (b j : EuclideanSpace ℝ m) := by
          apply WithLp.ofLp_injective 2; ext i; simp [Z, Matrix.mulVec, dotProduct, mul_comm]
        rw [hsum]; exact Submodule.sum_mem S fun j _ ↦ Submodule.smul_mem S _ (b j).2
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp (LinearMap.mem_ker.mp hx_mem)
    · have hxS : WithLp.toLp 2 x ∈ S := by
        rw [LinearMap.mem_ker]; apply WithLp.ofLp_injective 2; simpa [Matrix.toLpLin_apply] using hx
      refine ⟨fun j ↦ b.repr ⟨WithLp.toLp 2 x, hxS⟩ j, ?_⟩
      have hcoe := congrArg (fun s : S ↦ (s : EuclideanSpace ℝ m))
        (b.sum_repr ⟨WithLp.toLp 2 x, hxS⟩)
      ext i
      have hcoord : (∑ j : Fin k, (b.repr ⟨WithLp.toLp 2 x, hxS⟩ j •
          (b j : EuclideanSpace ℝ m))).ofLp i =
          ∑ j : Fin k, Z i j * b.repr ⟨WithLp.toLp 2 x, hxS⟩ j := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
      rw [Matrix.mulVec, dotProduct, ← hcoord]
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrFun (congrArg WithLp.ofLp hcoe) i
  exact ⟨k, Z, hZ, hZR, (orthoProjB_eq_Z_mul_transpose hZ hZR).symm⟩

end OrthoProjB

/-! ### 2. Shifted Tentative Variable and Exact Trace Expansion -/

section ShiftedTentativeAndTrace

/-- `prolongationMat` coincides with `prolongation`. -/
theorem prolongationMat_eq_prolongation {F C : Type*} [DecidableEq C] (W : Matrix F C ℝ) :
    prolongationMat W = prolongation W := by rw [prolongationMat_def, prolongation_def]

/-- Linear constraint shift: if `Bᵀ *ᵥ w₀ = g`, then `Bᵀ *ᵥ (w₀ + δw) = g ↔ Bᵀ *ᵥ δw = 0`. -/
theorem transpose_mulVec_add_eq_iff {m n R : Type*} [Fintype m] [Ring R] {B : Matrix m n R}
    {w₀ : m → R} {g : n → R} (hw₀ : Bᵀ *ᵥ w₀ = g) (δw : m → R) :
    Bᵀ *ᵥ (w₀ + δw) = g ↔ Bᵀ *ᵥ δw = 0 := by rw [Matrix.mulVec_add, hw₀, add_eq_left]

/-- Matrix constraint shift: if `W₀ * V_c = V_f`, then `(W₀ + ΔW) * V_c = V_f ↔ ΔW * V_c = 0`. -/
theorem add_mul_eq_iff_of_mul_eq {F C K R : Type*} [Fintype C] [Ring R] {W₀ : Matrix F C R}
    {V_c : Matrix C K R} {V_f : Matrix F K R} (hW₀ : W₀ * V_c = V_f) (ΔW : Matrix F C R) :
    (W₀ + ΔW) * V_c = V_f ↔ ΔW * V_c = 0 := by rw [Matrix.add_mul, hW₀, add_eq_left]

/-- Vectorized sparsity-pattern constraint shift for `W₀ ∈ Matrix.sparsitySubmodule ℝ pat`
with `W₀ * V_c = V_f`. -/
theorem transpose_constraintMatrix_mulVec_add_eq_iff {F C K : Type*} [Fintype C] [DecidableEq F]
    (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) {pat : Finset (F × C)} {W₀ : Matrix F C ℝ}
    (hW₀_mem : W₀ ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) (hW₀ : W₀ * V_c = V_f)
    (ΔW : Matrix F C ℝ) :
    (constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat (W₀ + ΔW) = constraintRhs V_f ↔
      (constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat ΔW = 0 := by
  rw [vecOfWeight_add]
  exact transpose_mulVec_add_eq_iff
    ((transpose_constraintMatrix_mulVec_eq_iff V_c V_f hW₀_mem).mpr hW₀) _

/-- **Exact prolongation trace expansion**: for `P₀ = prolongation W₀`,
`ΔP = Matrix.fromRows ΔW 0`, and symmetric `A_ff`, `tr((P₀ + ΔP)ᵀ A (P₀ + ΔP))` splits into
`ΔW`-dependent and `ΔW`-independent trace terms. -/
theorem trace_prolongation_add_eq {F C : Type*} [Fintype F] [Fintype C] [DecidableEq C]
    {A_ff : Matrix F F ℝ} (hff : A_ff.IsSymm) (A_fc : Matrix F C ℝ) (A_cc : Matrix C C ℝ)
    (W₀ ΔW : Matrix F C ℝ) :
    let P₀ := prolongation W₀
    let ΔP := Matrix.fromRows ΔW (0 : Matrix C C ℝ)
    let A := cfBlockMatrix A_ff A_fc A_cc
    ((P₀ + ΔP)ᵀ * A * (P₀ + ΔP)).trace =
      ((ΔWᵀ * A_ff * ΔW).trace + 2 * (W₀ᵀ * A_ff * ΔW).trace + 2 * (A_fcᵀ * ΔW).trace) +
        ((W₀ᵀ * A_ff * W₀).trace + 2 * (W₀ᵀ * A_fc).trace + A_cc.trace) := by
  intro P₀ ΔP A
  have hsum : P₀ + ΔP = prolongation (W₀ + ΔW) := by
    dsimp [P₀, ΔP]; rw [prolongation_def]; ext (f | c) c' <;> simp
  have hprod : ∀ W : Matrix F C ℝ,
      (prolongation W)ᵀ * A * prolongation W = Wᵀ * A_ff * W + Wᵀ * A_fc + A_fcᵀ * W + A_cc := by
    intro W; dsimp only [A]
    rw [prolongation_def, cfBlockMatrix_def, Matrix.transpose_fromRows, Matrix.transpose_one,
      Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one,
      Matrix.fromCols_mul_fromRows, Matrix.one_mul]
    simp only [Matrix.mul_add, Matrix.mul_assoc, add_assoc]
  have htr_fc : ∀ W : Matrix F C ℝ, (A_fcᵀ * W).trace = (Wᵀ * A_fc).trace := fun W ↦ by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have htr_cross : (ΔWᵀ * A_ff * W₀).trace = (W₀ᵀ * A_ff * ΔW).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hff.eq, Matrix.mul_assoc]
  have hquad_exp : (W₀ + ΔW)ᵀ * A_ff * (W₀ + ΔW) =
      W₀ᵀ * A_ff * W₀ + W₀ᵀ * A_ff * ΔW + ΔWᵀ * A_ff * W₀ + ΔWᵀ * A_ff * ΔW := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  rw [hsum, hprod (W₀ + ΔW), hquad_exp, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  simp only [Matrix.trace_add]
  rw [htr_fc W₀, htr_fc ΔW, htr_cross]; ring

private lemma trace_transpose_mul_mul_eq_dotProduct_of_mem {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq C] (A_ff : Matrix F F ℝ) {pat : Finset (F × C)} {W₀ ΔW : Matrix F C ℝ}
    (hW₀ : W₀ ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)))
    (hΔW : ΔW ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) :
    (W₀ᵀ * A_ff * ΔW).trace =
      vecOfWeight pat W₀ ⬝ᵥ (energyMatrix A_ff pat *ᵥ vecOfWeight pat ΔW) := by
  rw [dotProduct]
  have hterm : (∑ e : PatternIdx pat,
        vecOfWeight pat W₀ e * (energyMatrix A_ff pat *ᵥ vecOfWeight pat ΔW) e) =
      ∑ i : F, ∑ c : C, W₀ i c * (A_ff * ΔW) i c := by
    calc (∑ e : PatternIdx pat,
          vecOfWeight pat W₀ e * (energyMatrix A_ff pat *ᵥ vecOfWeight pat ΔW) e)
        = ∑ e : PatternIdx pat, W₀ e.1.1 e.1.2 * (A_ff * ΔW) e.1.1 e.1.2 :=
            Finset.sum_congr rfl fun e _ ↦ by
              rw [vecOfWeight_apply, energyMatrix_mulVec_of_mem A_ff hΔW e]
      _ = ∑ i : F, ∑ c : C, W₀ i c * (A_ff * ΔW) i c :=
            sum_rowPartition_of_mem_real (fun i c ↦ W₀ i c * (A_ff * ΔW) i c) fun i c hc ↦ by
              rw [(Matrix.mem_sparsitySubmodule_iff.mp hW₀) i c (by simpa using hc), zero_mul]
  rw [hterm, Finset.sum_comm, Matrix.trace]
  exact Finset.sum_congr rfl fun c _ ↦ by
    simp [Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply]

private lemma trace_transpose_fc_mul_eq_neg_dotProduct {F C : Type*} [Fintype F] [Fintype C]
    (A_fc : Matrix F C ℝ) {pat : Finset (F × C)} {ΔW : Matrix F C ℝ}
    (hΔW : ΔW ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) :
    (A_fcᵀ * ΔW).trace = -(energyRhs A_fc pat ⬝ᵥ vecOfWeight pat ΔW) := by
  rw [dotProduct, ← Finset.sum_neg_distrib]
  have hterm : (∑ e : PatternIdx pat, -(energyRhs A_fc pat e * vecOfWeight pat ΔW e)) =
      ∑ i : F, ∑ c : C, A_fc i c * ΔW i c := by
    calc (∑ e : PatternIdx pat, -(energyRhs A_fc pat e * vecOfWeight pat ΔW e))
        = ∑ e : PatternIdx pat, A_fc e.1.1 e.1.2 * ΔW e.1.1 e.1.2 :=
            Finset.sum_congr rfl fun e _ ↦ by simp [energyRhs_apply, vecOfWeight_apply]
      _ = ∑ i : F, ∑ c : C, A_fc i c * ΔW i c :=
            sum_rowPartition_of_mem_real (fun i c ↦ A_fc i c * ΔW i c) fun i c hc ↦ by
              rw [(Matrix.mem_sparsitySubmodule_iff.mp hΔW) i c (by simpa using hc), mul_zero]
  rw [hterm, Finset.sum_comm, Matrix.trace]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [Matrix.diag_apply, Matrix.mul_apply]

/-- **Repaired reduced quadratic objective equivalence**: for
`W₀, ΔW ∈ Matrix.sparsitySubmodule ℝ pat`, the `ΔW`-dependent trace increment equals
`δw ⬝ᵥ (K *ᵥ δw) + 2 * (w₀ ⬝ᵥ (K *ᵥ δw)) - 2 * (f ⬝ᵥ δw)` with `- 2 (f ⬝ᵥ δw)` matching
`f = energyRhs A_fc pat`. -/
theorem trace_prolongation_increment_eq_quad {F C : Type*} [Fintype F] [Fintype C] [DecidableEq C]
    (A_ff : Matrix F F ℝ) (A_fc : Matrix F C ℝ) {pat : Finset (F × C)} {W₀ ΔW : Matrix F C ℝ}
    (hW₀ : W₀ ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)))
    (hΔW : ΔW ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) :
    let w₀ := vecOfWeight pat W₀; let δw := vecOfWeight pat ΔW
    let K := energyMatrix A_ff pat; let f := energyRhs A_fc pat
    (ΔWᵀ * A_ff * ΔW).trace + 2 * (W₀ᵀ * A_ff * ΔW).trace + 2 * (A_fcᵀ * ΔW).trace =
      δw ⬝ᵥ (K *ᵥ δw) + 2 * (w₀ ⬝ᵥ (K *ᵥ δw)) - 2 * (f ⬝ᵥ δw) := by
  rw [trace_transpose_mul_mul_eq_dotProduct_of_mem A_ff hΔW hΔW,
    trace_transpose_mul_mul_eq_dotProduct_of_mem A_ff hW₀ hΔW,
    trace_transpose_fc_mul_eq_neg_dotProduct A_fc hΔW]
  ring

/-- Combined shifted trace formula expressing `((P₀ + ΔP)ᵀ * A * (P₀ + ΔP)).trace` as the sum of
the reduced quadratic objective in `δw` and `(P₀ᵀ * A * P₀).trace` when `A_ff.IsSymm`. -/
theorem trace_prolongation_add_eq_quad {F C : Type*} [Fintype F] [Fintype C] [DecidableEq C]
    {A_ff : Matrix F F ℝ} (hff : A_ff.IsSymm) (A_fc : Matrix F C ℝ) (A_cc : Matrix C C ℝ)
    {pat : Finset (F × C)} {W₀ ΔW : Matrix F C ℝ}
    (hW₀ : W₀ ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)))
    (hΔW : ΔW ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) :
    let P₀ := prolongation W₀; let ΔP := Matrix.fromRows ΔW (0 : Matrix C C ℝ)
    let A := cfBlockMatrix A_ff A_fc A_cc
    let w₀ := vecOfWeight pat W₀; let δw := vecOfWeight pat ΔW
    let K := energyMatrix A_ff pat; let f := energyRhs A_fc pat
    ((P₀ + ΔP)ᵀ * A * (P₀ + ΔP)).trace =
      (δw ⬝ᵥ (K *ᵥ δw) + 2 * (w₀ ⬝ᵥ (K *ᵥ δw)) - 2 * (f ⬝ᵥ δw)) + (P₀ᵀ * A * P₀).trace := by
  dsimp only
  rw [trace_prolongation_add_eq hff A_fc A_cc W₀ ΔW,
    trace_prolongation_increment_eq_quad A_ff A_fc hW₀ hΔW]
  have hP₀ : ((prolongation W₀)ᵀ * cfBlockMatrix A_ff A_fc A_cc * prolongation W₀).trace =
      (W₀ᵀ * A_ff * W₀).trace + 2 * (W₀ᵀ * A_fc).trace + A_cc.trace := by
    have h0 := trace_prolongation_add_eq hff A_fc A_cc W₀ 0; dsimp only at h0
    have hΔ0 : Matrix.fromRows (0 : Matrix F C ℝ) (0 : Matrix C C ℝ) = 0 := by ext (i | j) c <;> rfl
    simpa only [hΔ0, add_zero, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.trace_zero, mul_zero, zero_add] using h0
  rw [hP₀]

end ShiftedTentativeAndTrace

/-! ### 3. Projected System, Nullspace Equivalence, and Krylov Subspace -/

section ProjectedSystem

variable {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- Null-space projected energy operator $K_\Pi = \Pi_B K \Pi_B$. -/
noncomputable def projEnergyOp (K : Matrix m m ℝ) (B : Matrix m n ℝ) : Matrix m m ℝ :=
  orthoProjB B * K * orthoProjB B

/-- Definitional formula for `Papers.«arxiv-2208.02995».projEnergyOp`. -/
theorem projEnergyOp_def (K : Matrix m m ℝ) (B : Matrix m n ℝ) :
    projEnergyOp K B = orthoProjB B * K * orthoProjB B := rfl

/-- Symmetry of `projEnergyOp K B` when `K` is symmetric. -/
theorem isSymm_projEnergyOp {K : Matrix m m ℝ} (hK : K.IsSymm) (B : Matrix m n ℝ) :
    (projEnergyOp K B).IsSymm := by
  rw [projEnergyOp_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    orthoProjB_transpose, hK.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `projEnergyOp K B` when `K` is positive semidefinite. -/
theorem posSemidef_projEnergyOp {K : Matrix m m ℝ} (hK : K.PosSemidef) (B : Matrix m n ℝ) :
    (projEnergyOp K B).PosSemidef := by
  have h : projEnergyOp K B = (orthoProjB B)ᵀ * K * orthoProjB B := by
    rw [projEnergyOp_def, orthoProjB_transpose]
  rw [h]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hK.conjTranspose_mul_mul_same (orthoProjB B)

omit [Fintype n] [DecidableEq m] in
/-- Positive definiteness of `Zᵀ * K * Z` whenever `K.PosDef` and `Z.IsUnitaryCols`. -/
theorem posDef_reducedEnergyOp [Finite k] [DecidableEq k] {K : Matrix m m ℝ} (hK : K.PosDef)
    {Z : Matrix m k ℝ} (hZ : Z.IsUnitaryCols) : (Zᵀ * K * Z).PosDef := by
  have _ := Fintype.ofFinite k
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hK.conjTranspose_mul_mul_same hZ.mulVec_injective

private lemma transpose_mul_eq_zero_of_isUnitaryCols [Fintype k] [DecidableEq k]
    (B : Matrix m n ℝ) {Z : Matrix m k ℝ} (hZ : Z.IsUnitaryCols)
    (hZZ : Z * Zᵀ = orthoProjB B) : Bᵀ * Z = 0 := by
  have hZtZ : Zᵀ * Z = (1 : Matrix k k ℝ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hZ
  calc Bᵀ * Z = Bᵀ * (Z * (1 : Matrix k k ℝ)) := by rw [Matrix.mul_one]
    _ = Bᵀ * (Z * (Zᵀ * Z)) := by rw [hZtZ]
    _ = (Bᵀ * orthoProjB B) * Z := by rw [← Matrix.mul_assoc Z Zᵀ Z, hZZ, Matrix.mul_assoc]
    _ = 0 := by rw [transpose_mul_orthoProjB, Matrix.zero_mul]

private lemma projSys_eq_iff_orthog (B : Matrix m n ℝ) (K : Matrix m m ℝ)
    (w₀ f δw : m → ℝ) (hδw : Bᵀ *ᵥ δw = 0) :
    projEnergyOp K B *ᵥ δw = orthoProjB B *ᵥ (f - K *ᵥ w₀) ↔
      ∀ δ : m → ℝ, Bᵀ *ᵥ δ = 0 → (δ - δw) ⬝ᵥ (K *ᵥ δw - (f - K *ᵥ w₀)) = 0 := by
  have hfix : orthoProjB B *ᵥ δw = δw := (orthoProjB_mulVec_eq_self_iff B δw).mpr hδw
  have hproj_eq : projEnergyOp K B *ᵥ δw = orthoProjB B *ᵥ (f - K *ᵥ w₀) ↔
      orthoProjB B *ᵥ (K *ᵥ δw - (f - K *ᵥ w₀)) = 0 := by
    rw [projEnergyOp_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfix,
      ← sub_eq_zero, ← Matrix.mulVec_sub]
  rw [hproj_eq]; set r := K *ᵥ δw - (f - K *ᵥ w₀)
  refine ⟨fun hr0 δ hδ ↦ ?_, fun horth ↦ ?_⟩
  · have hdiff_fix : orthoProjB B *ᵥ (δ - δw) = δ - δw :=
      (orthoProjB_mulVec_eq_self_iff B (δ - δw)).mpr (by rw [Matrix.mulVec_sub, hδ, hδw, sub_self])
    calc (δ - δw) ⬝ᵥ r = (orthoProjB B *ᵥ (δ - δw)) ⬝ᵥ r := by rw [hdiff_fix]
      _ = (δ - δw) ⬝ᵥ (orthoProjB B *ᵥ r) := by rw [mulVec_dotProduct_eq, orthoProjB_transpose]
      _ = 0 := by rw [hr0, dotProduct_zero]
  · set v := orthoProjB B *ᵥ r
    have hv_ker : Bᵀ *ᵥ v = 0 := by
      rw [← orthoProjB_mulVec_eq_self_iff, Matrix.mulVec_mulVec, orthoProjB_mul_self]
    have hv_dot : v ⬝ᵥ v = 0 := by
      have h1 := horth (δw + v) (by rw [Matrix.mulVec_add, hδw, hv_ker, add_zero])
      rw [add_sub_cancel_left] at h1
      calc v ⬝ᵥ v = r ⬝ᵥ (orthoProjB B *ᵥ v) := by
            rw [show v = orthoProjB B *ᵥ r from rfl, mulVec_dotProduct_eq, orthoProjB_transpose]
        _ = v ⬝ᵥ r := by rw [(orthoProjB_mulVec_eq_self_iff B v).mpr hv_ker, dotProduct_comm]
        _ = 0 := h1
    exact dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using hv_dot)

omit [Fintype n] [DecidableEq m] in
private lemma quadObj_sub_eq {K : Matrix m m ℝ} (hK : K.IsSymm) (w₀ f δw δ : m → ℝ) :
    (δ ⬝ᵥ (K *ᵥ δ) + 2 * (w₀ ⬝ᵥ (K *ᵥ δ)) - 2 * (f ⬝ᵥ δ)) -
        (δw ⬝ᵥ (K *ᵥ δw) + 2 * (w₀ ⬝ᵥ (K *ᵥ δw)) - 2 * (f ⬝ᵥ δw)) =
      (δ - δw) ⬝ᵥ (K *ᵥ (δ - δw)) + 2 * ((δ - δw) ⬝ᵥ (K *ᵥ δw - (f - K *ᵥ w₀))) := by
  have hsymm : ∀ a b : m → ℝ, a ⬝ᵥ (K *ᵥ b) = b ⬝ᵥ (K *ᵥ a) := fun a b ↦ by
    rw [dotProduct_comm, mulVec_dotProduct_eq, hK.eq]
  have h1 : (δ - δw) ⬝ᵥ (K *ᵥ (δ - δw)) =
      δ ⬝ᵥ (K *ᵥ δ) - 2 * (δw ⬝ᵥ (K *ᵥ δ)) + δw ⬝ᵥ (K *ᵥ δw) := by
    rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, hsymm δ δw]; ring
  have h2 : (δ - δw) ⬝ᵥ (K *ᵥ δw - (f - K *ᵥ w₀)) =
      δ ⬝ᵥ (K *ᵥ δw) - δw ⬝ᵥ (K *ᵥ δw) - (f ⬝ᵥ δ - f ⬝ᵥ δw) +
        (w₀ ⬝ᵥ (K *ᵥ δ) - w₀ ⬝ᵥ (K *ᵥ δw)) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_sub, dotProduct_sub,
      hsymm δ w₀, hsymm δw w₀, dotProduct_comm f δ, dotProduct_comm f δw]; ring
  rw [h1, h2, hsymm δw δ]; ring

/-- **Four-way TFAE equivalence for the repaired projected energy system**: when `K.PosDef`,
`Bᵀ *ᵥ w₀ = g`, and `Z` is an orthonormal basis of `ker Bᵀ` (`Z.IsUnitaryCols`,
`Z * Zᵀ = orthoProjB B`), KKT solvability, `projEnergyOp K B *ᵥ δw = orthoProjB B *ᵥ (f - K *ᵥ w₀)`,
constrained quadratic minimization, and `(Zᵀ * K * Z) *ᵥ u = Zᵀ *ᵥ (f - K *ᵥ w₀)` are
equivalent. -/
theorem projSys_tfae [Fintype k] [DecidableEq k] {K : Matrix m m ℝ} (hK : K.PosDef)
    (B : Matrix m n ℝ) {Z : Matrix m k ℝ} (hZ : Z.IsUnitaryCols) (hZZ : Z * Zᵀ = orthoProjB B)
    {w₀ : m → ℝ} {g : n → ℝ} (hw₀ : Bᵀ *ᵥ w₀ = g) (f δw : m → ℝ) :
    List.TFAE [
      ∃ lam : n → ℝ,
        Matrix.fromBlocks K B Bᵀ (0 : Matrix n n ℝ) *ᵥ Sum.elim (w₀ + δw) lam = Sum.elim f g,
      Bᵀ *ᵥ δw = 0 ∧ projEnergyOp K B *ᵥ δw = orthoProjB B *ᵥ (f - K *ᵥ w₀),
      Bᵀ *ᵥ δw = 0 ∧ IsLeast ((fun δ : m → ℝ ↦
            δ ⬝ᵥ (K *ᵥ δ) + 2 * (w₀ ⬝ᵥ (K *ᵥ δ)) - 2 * (f ⬝ᵥ δ)) '' {δ | Bᵀ *ᵥ δ = 0})
          (δw ⬝ᵥ (K *ᵥ δw) + 2 * (w₀ ⬝ᵥ (K *ᵥ δw)) - 2 * (f ⬝ᵥ δw)),
      ∃ u : k → ℝ, δw = Z *ᵥ u ∧ (Zᵀ * K * Z) *ᵥ u = Zᵀ *ᵥ (f - K *ᵥ w₀)
    ] := by
  have hK_symm : K.IsSymm := hK.isHermitian.isSymm
  have hZtZ : Zᵀ * Z = (1 : Matrix k k ℝ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hZ
  have hBtZ : Bᵀ * Z = 0 := transpose_mul_eq_zero_of_isUnitaryCols B hZ hZZ
  tfae_have 1 ↔ 2 := by
    constructor
    · rintro ⟨lam, hlam⟩
      rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero] at hlam
      have htop : K *ᵥ (w₀ + δw) + B *ᵥ lam = f := by
        simpa using congrArg (fun fn ↦ fn ∘ Sum.inl) hlam
      have hδw : Bᵀ *ᵥ δw = 0 :=
        (transpose_mulVec_add_eq_iff hw₀ δw).mp (by simpa using congrArg (· ∘ Sum.inr) hlam)
      refine ⟨hδw, ?_⟩
      have hdiff : (f - K *ᵥ w₀) - K *ᵥ δw = B *ᵥ lam := by
        rw [Matrix.mulVec_add] at htop; rw [← htop]; abel
      have hproj_diff : orthoProjB B *ᵥ ((f - K *ᵥ w₀) - K *ᵥ δw) = 0 := by
        rw [hdiff, Matrix.mulVec_mulVec, orthoProjB_mul, Matrix.zero_mulVec]
      rw [projEnergyOp_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        (orthoProjB_mulVec_eq_self_iff B δw).mpr hδw]
      exact (sub_eq_zero.mp (by rwa [Matrix.mulVec_sub] at hproj_diff)).symm
    · rintro ⟨hδw, hproj⟩
      have hdiff_ker : (f - K *ᵥ w₀) - K *ᵥ δw ∈ LinearMap.ker (orthoProjB B).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero, ← hproj,
          projEnergyOp_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          (orthoProjB_mulVec_eq_self_iff B δw).mpr hδw]
      rw [ker_mulVecLin_orthoProjB] at hdiff_ker
      obtain ⟨lam, hlam⟩ := hdiff_ker
      have htop : K *ᵥ (w₀ + δw) + B *ᵥ lam = f := by
        rw [Matrix.mulVec_add]; change K *ᵥ w₀ + K *ᵥ δw + B.mulVecLin lam = f; rw [hlam]; abel
      refine ⟨lam, ?_⟩
      rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
      ext (i | j)
      · simp only [Function.comp_def, Sum.elim_inl]; exact congrFun htop i
      · simp only [Function.comp_def, Sum.elim_inr]
        exact congrFun ((transpose_mulVec_add_eq_iff hw₀ δw).mpr hδw) j
  tfae_have 2 ↔ 3 := by
    refine and_congr_right fun hδw ↦ ?_
    rw [projSys_eq_iff_orthog B K w₀ f δw hδw]
    let q : (m → ℝ) → ℝ := fun δ ↦ δ ⬝ᵥ (K *ᵥ δ) + 2 * (w₀ ⬝ᵥ (K *ᵥ δ)) - 2 * (f ⬝ᵥ δ)
    change (∀ δ : m → ℝ, Bᵀ *ᵥ δ = 0 → (δ - δw) ⬝ᵥ (K *ᵥ δw - (f - K *ᵥ w₀)) = 0) ↔
      IsLeast (q '' {δ | Bᵀ *ᵥ δ = 0}) (q δw)
    refine ⟨fun horth ↦ ⟨⟨δw, hδw, rfl⟩, ?_⟩, fun ⟨_, hmin⟩ δ hδ ↦ ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      have hsub : q δ - q δw = (δ - δw) ⬝ᵥ (K *ᵥ (δ - δw)) := by
        dsimp only [q]; rw [quadObj_sub_eq hK_symm w₀ f δw δ, horth δ hδ, mul_zero, add_zero]
      have hnn : 0 ≤ (δ - δw) ⬝ᵥ (K *ᵥ (δ - δw)) := by
        simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg (δ - δw)
      linarith
    · by_cases hzero : δ - δw = 0
      · rw [hzero, zero_dotProduct]
      · set d := δ - δw; set r := K *ᵥ δw - (f - K *ᵥ w₀)
        have hd_pos : 0 < d ⬝ᵥ (K *ᵥ d) := by
          simpa only [star_trivial] using hK.dotProduct_mulVec_pos hzero
        set t : ℝ := -(d ⬝ᵥ r) / (d ⬝ᵥ (K *ᵥ d))
        have hle := hmin ⟨δw + t • d, by
          change Bᵀ *ᵥ (δw + t • d) = 0
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hδw, Matrix.mulVec_sub, hδ, hδw, sub_self,
            smul_zero, add_zero], rfl⟩
        have hsub : q (δw + t • d) - q δw = t ^ 2 * (d ⬝ᵥ (K *ᵥ d)) + 2 * t * (d ⬝ᵥ r) := by
          dsimp only [q]
          rw [quadObj_sub_eq hK_symm w₀ f δw (δw + t • d), add_sub_cancel_left,
            Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct]
          simp only [smul_eq_mul]; ring
        have hval : t ^ 2 * (d ⬝ᵥ (K *ᵥ d)) + 2 * t * (d ⬝ᵥ r) =
            -((d ⬝ᵥ r) ^ 2 / (d ⬝ᵥ (K *ᵥ d))) := by dsimp only [t]; field_simp [hd_pos.ne']; ring
        have hsq0 : (d ⬝ᵥ r) ^ 2 / (d ⬝ᵥ (K *ᵥ d)) = 0 :=
          le_antisymm (by linarith) (div_nonneg (sq_nonneg _) hd_pos.le)
        exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hsq0).resolve_right hd_pos.ne')
  tfae_have 2 ↔ 4 := by
    constructor
    · rintro ⟨hδw, hproj⟩
      have hfix : (Z * Zᵀ) *ᵥ δw = δw := hZZ ▸ (orthoProjB_mulVec_eq_self_iff B δw).mpr hδw
      refine ⟨Zᵀ *ᵥ δw, by rw [Matrix.mulVec_mulVec, hfix], ?_⟩
      have h1 : Zᵀ *ᵥ (projEnergyOp K B *ᵥ δw) = (Zᵀ * K * Z) *ᵥ (Zᵀ *ᵥ δw) := by
        rw [projEnergyOp_def, ← hZZ]
        calc Zᵀ *ᵥ ((Z * Zᵀ * K * (Z * Zᵀ)) *ᵥ δw)
            = (Zᵀ * (Z * Zᵀ * K * (Z * Zᵀ))) *ᵥ δw := by rw [Matrix.mulVec_mulVec]
          _ = ((Zᵀ * Z) * Zᵀ * K * Z * Zᵀ) *ᵥ δw := by simp only [Matrix.mul_assoc]
          _ = ((Zᵀ * K * Z) * Zᵀ) *ᵥ δw := by rw [hZtZ, Matrix.one_mul]
          _ = (Zᵀ * K * Z) *ᵥ (Zᵀ *ᵥ δw) := by rw [← Matrix.mulVec_mulVec]
      have h2 : Zᵀ *ᵥ (orthoProjB B *ᵥ (f - K *ᵥ w₀)) = Zᵀ *ᵥ (f - K *ᵥ w₀) := by
        rw [← hZZ, Matrix.mulVec_mulVec, ← Matrix.mul_assoc Zᵀ Z Zᵀ, hZtZ, Matrix.one_mul]
      exact h1.symm.trans ((congrArg (Zᵀ *ᵥ ·) hproj).trans h2)
    · rintro ⟨u, rfl, hu⟩
      refine ⟨by rw [Matrix.mulVec_mulVec, hBtZ, Matrix.zero_mulVec], ?_⟩
      rw [projEnergyOp_def, ← hZZ]
      calc (Z * Zᵀ * K * (Z * Zᵀ)) *ᵥ (Z *ᵥ u)
          = (Z * (Zᵀ * K * Z) * (Zᵀ * Z)) *ᵥ u := by
              rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
        _ = Z *ᵥ ((Zᵀ * K * Z) *ᵥ u) := by rw [hZtZ, Matrix.mul_one, ← Matrix.mulVec_mulVec]
        _ = (Z * Zᵀ) *ᵥ (f - K *ᵥ w₀) := by rw [hu, Matrix.mulVec_mulVec]
  tfae_finish

private lemma nullspace_witness_of_basis [Fintype k] [DecidableEq k] {K : Matrix m m ℝ}
    (hK : K.PosDef) (B : Matrix m n ℝ) {Z : Matrix m k ℝ} (hZ : Z.IsUnitaryCols)
    (hZZ : Z * Zᵀ = orthoProjB B) {w₀ : m → ℝ} {g : n → ℝ} (hw₀ : Bᵀ *ᵥ w₀ = g)
    (f : m → ℝ) :
    let δw := Z *ᵥ ((Zᵀ * K * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (f - K *ᵥ w₀)))
    (Zᵀ * K * Z).PosDef ∧ Bᵀ *ᵥ δw = 0 ∧
      projEnergyOp K B *ᵥ δw = orthoProjB B *ᵥ (f - K *ᵥ w₀) ∧
      (∃ lam : n → ℝ,
        Matrix.fromBlocks K B Bᵀ (0 : Matrix n n ℝ) *ᵥ Sum.elim (w₀ + δw) lam = Sum.elim f g) ∧
      IsLeast ((fun δ : m → ℝ ↦
          δ ⬝ᵥ (K *ᵥ δ) + 2 * (w₀ ⬝ᵥ (K *ᵥ δ)) - 2 * (f ⬝ᵥ δ)) '' {δ | Bᵀ *ᵥ δ = 0})
        (δw ⬝ᵥ (K *ᵥ δw) + 2 * (w₀ ⬝ᵥ (K *ᵥ δw)) - 2 * (f ⬝ᵥ δw)) := by
  intro δw
  have hKZ : (Zᵀ * K * Z).PosDef := posDef_reducedEnergyOp hK hZ
  have hdet : IsUnit (Zᵀ * K * Z).det := ((Zᵀ * K * Z).isUnit_iff_isUnit_det).mp hKZ.isUnit
  have hsol : (Zᵀ * K * Z) *ᵥ ((Zᵀ * K * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (f - K *ᵥ w₀))) =
      Zᵀ *ᵥ (f - K *ᵥ w₀) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have htfae := projSys_tfae hK B hZ hZZ hw₀ f δw
  have h4 : ∃ u : k → ℝ, δw = Z *ᵥ u ∧ (Zᵀ * K * Z) *ᵥ u = Zᵀ *ᵥ (f - K *ᵥ w₀) := ⟨_, rfl, hsol⟩
  have h42 : _ ↔ _ := htfae.out 4 2
  have h41 : _ ↔ _ := htfae.out 4 1
  have h43 : _ ↔ _ := htfae.out 4 3
  exact ⟨hKZ, (h42.mp h4).1, (h42.mp h4).2, h41.mp h4, (h43.mp h4).2⟩

/-- **Existence, uniqueness, and optimality of the nullspace/projected solution** for `K.PosDef`
and `Bᵀ *ᵥ w₀ = g`. -/
theorem existsUnique_nullspace_of_kkt {K : Matrix m m ℝ} (hK : K.PosDef) (B : Matrix m n ℝ)
    {w₀ : m → ℝ} {g : n → ℝ} (hw₀ : Bᵀ *ᵥ w₀ = g) (f : m → ℝ) :
    (∃! δw : m → ℝ,
        Bᵀ *ᵥ δw = 0 ∧ projEnergyOp K B *ᵥ δw = orthoProjB B *ᵥ (f - K *ᵥ w₀)) ∧
      ∀ {k : Type*} [Fintype k] [DecidableEq k] {Z : Matrix m k ℝ},
        Z.IsUnitaryCols → Z * Zᵀ = orthoProjB B →
          let δw := Z *ᵥ ((Zᵀ * K * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (f - K *ᵥ w₀)))
          (Zᵀ * K * Z).PosDef ∧ Bᵀ *ᵥ δw = 0 ∧
            projEnergyOp K B *ᵥ δw = orthoProjB B *ᵥ (f - K *ᵥ w₀) ∧
            (∃ lam : n → ℝ, Matrix.fromBlocks K B Bᵀ (0 : Matrix n n ℝ) *ᵥ
              Sum.elim (w₀ + δw) lam = Sum.elim f g) ∧
            IsLeast ((fun δ : m → ℝ ↦
              δ ⬝ᵥ (K *ᵥ δ) + 2 * (w₀ ⬝ᵥ (K *ᵥ δ)) - 2 * (f ⬝ᵥ δ)) '' {δ | Bᵀ *ᵥ δ = 0})
              (δw ⬝ᵥ (K *ᵥ δw) + 2 * (w₀ ⬝ᵥ (K *ᵥ δw)) - 2 * (f ⬝ᵥ δw)) := by
  refine ⟨?_, fun hZ hZZ ↦ nullspace_witness_of_basis hK B hZ hZZ hw₀ f⟩
  obtain ⟨k₀, Z₀, hZ₀, _, hZZ₀⟩ := exists_orthonormalBasis_ker_transpose B
  obtain ⟨_, hδ₀_ker, hδ₀_eq, _, _⟩ := nullspace_witness_of_basis hK B hZ₀ hZZ₀ hw₀ f
  set δ₀ := Z₀ *ᵥ ((Z₀ᵀ * K * Z₀)⁻¹ *ᵥ (Z₀ᵀ *ᵥ (f - K *ᵥ w₀)))
  refine ⟨δ₀, ⟨hδ₀_ker, hδ₀_eq⟩, fun δ ⟨hδ_ker, hδ_eq⟩ ↦ ?_⟩
  have hdiff_fix : orthoProjB B *ᵥ (δ - δ₀) = δ - δ₀ :=
    (orthoProjB_mulVec_eq_self_iff B _).mpr (by rw [Matrix.mulVec_sub, hδ_ker, hδ₀_ker, sub_self])
  have hdiff_proj : projEnergyOp K B *ᵥ (δ - δ₀) = 0 := by
    rw [Matrix.mulVec_sub, hδ_eq, hδ₀_eq, sub_self]
  have hdot : (δ - δ₀) ⬝ᵥ (K *ᵥ (δ - δ₀)) = 0 := by
    calc (δ - δ₀) ⬝ᵥ (K *ᵥ (δ - δ₀))
        = (orthoProjB B *ᵥ (δ - δ₀)) ⬝ᵥ (K *ᵥ (orthoProjB B *ᵥ (δ - δ₀))) := by rw [hdiff_fix]
      _ = (δ - δ₀) ⬝ᵥ (projEnergyOp K B *ᵥ (δ - δ₀)) := by
          rw [projEnergyOp_def, mulVec_dotProduct_eq, orthoProjB_transpose,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hdiff_proj, dotProduct_zero]
  by_contra hne
  exact (show 0 < (δ - δ₀) ⬝ᵥ (K *ᵥ (δ - δ₀)) by
    simpa only [star_trivial] using hK.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)).ne' hdot

/-- Any KKT primal solution `w` equals `w₀ + Z *ᵥ ((Zᵀ * K * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (f - K *ᵥ w₀)))`. -/
theorem saddlePoint_sol_eq_add_nullspace [Fintype k] [DecidableEq k]
    {K : Matrix m m ℝ} (hK : K.PosDef) (B : Matrix m n ℝ)
    {Z : Matrix m k ℝ} (hZ : Z.IsUnitaryCols) (hZZ : Z * Zᵀ = orthoProjB B)
    {w₀ : m → ℝ} {g : n → ℝ} (hw₀ : Bᵀ *ᵥ w₀ = g) (f : m → ℝ)
    {w : m → ℝ} {lam : n → ℝ}
    (hkkt : Matrix.fromBlocks K B Bᵀ (0 : Matrix n n ℝ) *ᵥ Sum.elim w lam = Sum.elim f g) :
    w = w₀ + Z *ᵥ ((Zᵀ * K * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (f - K *ᵥ w₀))) := by
  have hkkt' : Matrix.fromBlocks K B Bᵀ (0 : Matrix n n ℝ) *ᵥ Sum.elim (w₀ + (w - w₀)) lam =
      Sum.elim f g := by simpa only [add_sub_cancel] using hkkt
  have h12 : _ ↔ _ := (projSys_tfae hK B hZ hZZ hw₀ f (w - w₀)).out 1 2
  have h2 := h12.mp ⟨lam, hkkt'⟩
  obtain ⟨⟨δ₀, _, huniq⟩, hforZ⟩ := existsUnique_nullspace_of_kkt hK B hw₀ f
  obtain ⟨_, hZ_ker, hZ_eq, _, _⟩ := hforZ hZ hZZ
  exact eq_add_of_sub_eq' ((huniq (w - w₀) h2).trans (huniq _ ⟨hZ_ker, hZ_eq⟩).symm)

omit [Fintype m] [Fintype n] [DecidableEq m] in
/-- **Trace-minimization optimality from the projected system**: when `A_ff.PosDef`, `W₀` is
feasible (`W₀ ∈ sparsitySubmodule ℝ pat`, `W₀ * V_c = V_f`), and `δw` solves the repaired projected
system for `K = energyMatrix A_ff pat`, `B = constraintMatrix V_c pat`, and
`f = energyRhs A_fc pat`, `ΔW* = weightOfVec pat δw` uniquely minimizes the shifted prolongation
trace `((prolongation (W₀ + ΔW))ᵀ * cfBlockMatrix A_ff A_fc A_cc * prolongation (W₀ + ΔW)).trace`
over `{ΔW ∈ sparsitySubmodule ℝ pat | (W₀ + ΔW) * V_c = V_f}`. -/
theorem trace_prolongation_add_isLeast_of_projSys {F C K : Type*} [Fintype F] [Fintype C]
    [Fintype K] [DecidableEq F] [DecidableEq C] {A_ff : Matrix F F ℝ} (hA_ff : A_ff.PosDef)
    (A_fc : Matrix F C ℝ) (A_cc : Matrix C C ℝ) (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat : Finset (F × C)) {W₀ : Matrix F C ℝ}
    (hW₀_mem : W₀ ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C))) (hW₀_mul : W₀ * V_c = V_f)
    {δw : PatternIdx pat → ℝ} (hδw_ker : (constraintMatrix V_c pat)ᵀ *ᵥ δw = 0)
    (hproj : projEnergyOp (energyMatrix A_ff pat) (constraintMatrix V_c pat) *ᵥ δw =
      orthoProjB (constraintMatrix V_c pat) *ᵥ
        (energyRhs A_fc pat - energyMatrix A_ff pat *ᵥ vecOfWeight pat W₀)) :
    let A := cfBlockMatrix A_ff A_fc A_cc
    let ΔWStar := weightOfVec pat δw
    let traceObj : Matrix F C ℝ → ℝ :=
      fun ΔW ↦ ((prolongation (W₀ + ΔW))ᵀ * A * prolongation (W₀ + ΔW)).trace
    let feasInc : Set (Matrix F C ℝ) :=
      {ΔW | ΔW ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)) ∧ (W₀ + ΔW) * V_c = V_f}
    ΔWStar ∈ feasInc ∧ IsLeast (traceObj '' feasInc) (traceObj ΔWStar) ∧
      ∀ ΔW ∈ feasInc, traceObj ΔW = traceObj ΔWStar ↔ ΔW = ΔWStar := by
  intro A ΔWStar traceObj feasInc
  have hK : (energyMatrix A_ff pat).PosDef := posDef_energyMatrix hA_ff pat
  have hw₀_dual : (constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat W₀ = constraintRhs V_f :=
    (transpose_constraintMatrix_mulVec_eq_iff V_c V_f hW₀_mem).mpr hW₀_mul
  obtain ⟨k₀, Z₀, hZ₀, _, hZZ₀⟩ := exists_orthonormalBasis_ker_transpose (constraintMatrix V_c pat)
  have h12 : _ ↔ _ :=
    (projSys_tfae hK (constraintMatrix V_c pat) hZ₀ hZZ₀ hw₀_dual (energyRhs A_fc pat) δw).out 1 2
  obtain ⟨lam, hlam⟩ := h12.mpr ⟨hδw_ker, hproj⟩
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero] at hlam
  have hkkt_primal : energyMatrix A_ff pat *ᵥ (vecOfWeight pat W₀ + δw) +
      constraintMatrix V_c pat *ᵥ lam = energyRhs A_fc pat := by
    simpa using congrArg (fun fn ↦ fn ∘ Sum.inl) hlam
  have hkkt_dual : (constraintMatrix V_c pat)ᵀ *ᵥ (vecOfWeight pat W₀ + δw) =
      constraintRhs V_f := by
    simpa using congrArg (fun fn ↦ fn ∘ Sum.inr) hlam
  obtain ⟨hWStar_feas, hWStar_least, hWStar_uniq⟩ :=
    isLeast_energyTrace_of_saddlePoint hA_ff A_fc A_cc V_c V_f pat hkkt_primal hkkt_dual
  have hW_eq : weightOfVec pat (vecOfWeight pat W₀ + δw) = W₀ + ΔWStar := by
    ext i c
    by_cases hic : (i, c) ∈ pat
    · simp [ΔWStar, weightOfVec_apply, vecOfWeight_apply, hic]
    · have h0 : W₀ i c = 0 := (Matrix.mem_sparsitySubmodule_iff.mp hW₀_mem) i c (by simpa using hic)
      simp [ΔWStar, weightOfVec_apply, hic, h0]
  rw [hW_eq] at hWStar_feas hWStar_least hWStar_uniq
  have hobj_eq : ∀ ΔW : Matrix F C ℝ, traceObj ΔW =
      ((prolongationMat (W₀ + ΔW))ᵀ * Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc *
        prolongationMat (W₀ + ΔW)).trace := fun ΔW ↦ by
    dsimp only [traceObj, A]
    rw [prolongationMat_eq_prolongation, cfBlockMatrix_def]
  refine ⟨⟨weightOfVec_mem_sparsitySubmodule pat δw, hWStar_feas.2⟩,
    ⟨⟨ΔWStar, ⟨weightOfVec_mem_sparsitySubmodule pat δw, hWStar_feas.2⟩, rfl⟩, ?_⟩,
    fun ΔW ⟨hΔW_mem, hΔW_mul⟩ ↦ ?_⟩
  · rintro _ ⟨ΔW, ⟨hΔW_mem, hΔW_mul⟩, rfl⟩
    rw [hobj_eq ΔW, hobj_eq ΔWStar]
    exact hWStar_least.2 ⟨W₀ + ΔW, ⟨Submodule.add_mem _ hW₀_mem hΔW_mem, hΔW_mul⟩, rfl⟩
  · rw [hobj_eq ΔW, hobj_eq ΔWStar,
      hWStar_uniq (W₀ + ΔW) ⟨Submodule.add_mem _ hW₀_mem hΔW_mem, hΔW_mul⟩, add_right_inj]

/-! #### Krylov Subspace Equivalence and CG Optimality -/

/-- Matrix power intertwining: `(projEnergyOp K B ^ j) * orthoProjB B = Z * (Zᵀ * K * Z) ^ j * Zᵀ`.
-/
theorem projEnergyOp_pow_mul_orthoProjB [Fintype k] [DecidableEq k] (K : Matrix m m ℝ)
    (B : Matrix m n ℝ) {Z : Matrix m k ℝ} (hZ : Z.IsUnitaryCols) (hZZ : Z * Zᵀ = orthoProjB B)
    (j : ℕ) :
    projEnergyOp K B ^ j * orthoProjB B = Z * (Zᵀ * K * Z) ^ j * Zᵀ := by
  have hZtZ : Zᵀ * Z = (1 : Matrix k k ℝ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hZ
  have hKpi : projEnergyOp K B = Z * (Zᵀ * K * Z) * Zᵀ := by
    rw [projEnergyOp_def, ← hZZ]; simp only [Matrix.mul_assoc]
  induction j with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one, hZZ]
  | succ j ih =>
    rw [pow_succ', pow_succ', Matrix.mul_assoc (projEnergyOp K B), ih, hKpi]
    calc (Z * (Zᵀ * K * Z) * Zᵀ) * (Z * (Zᵀ * K * Z) ^ j * Zᵀ)
        = Z * (Zᵀ * K * Z) * (Zᵀ * Z) * (Zᵀ * K * Z) ^ j * Zᵀ := by simp only [Matrix.mul_assoc]
      _ = Z * ((Zᵀ * K * Z) * (Zᵀ * K * Z) ^ j) * Zᵀ := by
          rw [hZtZ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Vector power intertwining:
`(projEnergyOp K B ^ j) *ᵥ (orthoProjB B *ᵥ v) = Z *ᵥ (((Zᵀ * K * Z) ^ j) *ᵥ (Zᵀ *ᵥ v))`. -/
theorem projEnergyOp_pow_mulVec_orthoProjB [Fintype k] [DecidableEq k] (K : Matrix m m ℝ)
    (B : Matrix m n ℝ) {Z : Matrix m k ℝ} (hZ : Z.IsUnitaryCols) (hZZ : Z * Zᵀ = orthoProjB B)
    (j : ℕ) (v : m → ℝ) :
    (projEnergyOp K B ^ j) *ᵥ (orthoProjB B *ᵥ v) = Z *ᵥ (((Zᵀ * K * Z) ^ j) *ᵥ (Zᵀ *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec, projEnergyOp_pow_mul_orthoProjB K B hZ hZZ j,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma toEuclideanLin_pow_toLp {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (j : ℕ) (v : I → ℝ) :
    ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ j) (WithLp.toLp 2 v) =
      WithLp.toLp 2 ((A ^ j) *ᵥ v) := by
  have hpow : (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ j = (A ^ j).toEuclideanLin :=
    by simpa only [map_pow, Polynomial.aeval_X] using
      Matrix.aeval_toEuclideanLin_eq A (Polynomial.X ^ j)
  rw [hpow]; rfl

/-- **Krylov subspace equivalence**: mapping the order-`d` Krylov subspace of `Zᵀ * K * Z`
generated by `Zᵀ *ᵥ f_bar` under `Z.toEuclideanLin` yields the order-`d` Krylov subspace of
`projEnergyOp K B` generated by `orthoProjB B *ᵥ f_bar`. -/
theorem map_krylovSubspace_reducedEnergyOp [Fintype k] [DecidableEq k] (K : Matrix m m ℝ)
    (B : Matrix m n ℝ) {Z : Matrix m k ℝ} (hZ : Z.IsUnitaryCols) (hZZ : Z * Zᵀ = orthoProjB B)
    (f_bar : m → ℝ) (d : ℕ) :
    (Module.End.krylovSubspace (Zᵀ * K * Z).toEuclideanLin
        (WithLp.toLp 2 (Zᵀ *ᵥ f_bar)) d).map Z.toEuclideanLin =
      Module.End.krylovSubspace (projEnergyOp K B).toEuclideanLin
        (WithLp.toLp 2 (orthoProjB B *ᵥ f_bar)) d := by
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span,
    ← Set.image_comp]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
  have hstep : ∀ j : ℕ,
      Z.toEuclideanLin (((Zᵀ * K * Z).toEuclideanLin ^ j) (WithLp.toLp 2 (Zᵀ *ᵥ f_bar))) =
        ((projEnergyOp K B).toEuclideanLin ^ j) (WithLp.toLp 2 (orthoProjB B *ᵥ f_bar)) := by
    intro j; rw [toEuclideanLin_pow_toLp, toEuclideanLin_pow_toLp]
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply] using
      (projEnergyOp_pow_mulVec_orthoProjB K B hZ hZZ j f_bar).symm
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (hstep j).symm.trans hx⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (hstep j).trans hx⟩⟩

private lemma energyNorm_toLp_sq {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (hA : A.PosSemidef) (v : I → ℝ) : A.energyNorm (WithLp.toLp 2 v) ^ 2 = v ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.energyNorm_def]
  have hinner : RCLike.re ⟪WithLp.toLp 2 v, A.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ =
      v ⬝ᵥ (A *ᵥ v) := by
    rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [Matrix.toLpLin_apply]
  rw [hinner, Real.sq_sqrt (by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v)]

private lemma energyNorm_Z_mulVec_eq {k : Type*} [Fintype k] [DecidableEq k]
    {K : Matrix m m ℝ} (hK : K.PosSemidef) (Z : Matrix m k ℝ) (v : k → ℝ) :
    K.energyNorm (WithLp.toLp 2 (Z *ᵥ v)) = (Zᵀ * K * Z).energyNorm (WithLp.toLp 2 v) := by
  have hKZ : (Zᵀ * K * Z).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same Z
  refine (sq_eq_sq₀ (Matrix.energyNorm_nonneg _ _) (Matrix.energyNorm_nonneg _ _)).mp ?_
  rw [energyNorm_toLp_sq hK, energyNorm_toLp_sq hKZ, mulVec_dotProduct_eq, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **CG nullspace optimality and finite termination (`Matrix.cgIterate`)**:
the CG iterate `u_d` of `Zᵀ * K * Z` lifts to `δw_d = Z *ᵥ u_d.ofLp` satisfying `Bᵀ *ᵥ δw_d = 0`,
membership in the projected Krylov subspace, `(Zᵀ * K * Z)`- and `K`-energy error optimality over
the Krylov subspace, and finite termination for `Fintype.card k ≤ d`. -/
theorem cgIterate_nullspace_optimality [Fintype k] [DecidableEq k] {K : Matrix m m ℝ}
    (hK : K.PosDef) (B : Matrix m n ℝ) {Z : Matrix m k ℝ} (hZ : Z.IsUnitaryCols)
    (hZZ : Z * Zᵀ = orthoProjB B) (w₀ f : m → ℝ) (d : ℕ) :
    let f_bar := f - K *ᵥ w₀; let K_Z := Zᵀ * K * Z
    let b_Z : EuclideanSpace ℝ k := WithLp.toLp 2 (Zᵀ *ᵥ f_bar)
    let u_d := K_Z.cgIterate b_Z 0 d; let δw_d := Z *ᵥ u_d.ofLp
    let δwStar := Z *ᵥ (K_Z⁻¹ *ᵥ (Zᵀ *ᵥ f_bar)); let wStar := w₀ + δwStar
    Bᵀ *ᵥ δw_d = 0 ∧
      WithLp.toLp 2 δw_d ∈ Module.End.krylovSubspace (projEnergyOp K B).toEuclideanLin
          (WithLp.toLp 2 (orthoProjB B *ᵥ f_bar)) d ∧
      (∀ y ∈ Module.End.krylovSubspace K_Z.toEuclideanLin b_Z d,
        K_Z.energyNorm (u_d - K_Z⁻¹.toEuclideanLin b_Z) ≤
          K_Z.energyNorm (y - K_Z⁻¹.toEuclideanLin b_Z)) ∧
      (∀ δ ∈ Module.End.krylovSubspace (projEnergyOp K B).toEuclideanLin
          (WithLp.toLp 2 (orthoProjB B *ᵥ f_bar)) d,
        K.energyNorm (WithLp.toLp 2 (w₀ + δw_d - wStar)) ≤
          K.energyNorm (WithLp.toLp 2 (w₀ + δ.ofLp - wStar))) ∧
      (Fintype.card k ≤ d →
        u_d = K_Z⁻¹.toEuclideanLin b_Z ∧ δw_d = δwStar ∧ w₀ + δw_d = wStar) := by
  intro f_bar K_Z b_Z u_d δw_d δwStar wStar
  have hKZ : K_Z.PosDef := posDef_reducedEnergyOp hK hZ
  have hBtZ : Bᵀ * Z = 0 := transpose_mul_eq_zero_of_isUnitaryCols B hZ hZZ
  have hu_mem : u_d ∈ Module.End.krylovSubspace K_Z.toEuclideanLin b_Z d := by
    simpa only [sub_zero, map_zero] using Matrix.cgIterate_sub_mem_krylovSubspace hKZ b_Z 0 d
  have hmin_KZ : ∀ y ∈ Module.End.krylovSubspace K_Z.toEuclideanLin b_Z d,
      K_Z.energyNorm (u_d - K_Z⁻¹.toEuclideanLin b_Z) ≤
        K_Z.energyNorm (y - K_Z⁻¹.toEuclideanLin b_Z) := fun y hy ↦ by
    have hu_sub : u_d - 0 ∈ Module.End.krylovSubspace K_Z.toEuclideanLin
        (b_Z - K_Z.toEuclideanLin 0) d :=
      Matrix.cgIterate_sub_mem_krylovSubspace hKZ b_Z 0 d
    exact (((Matrix.existsUnique_cgIterate_orthog hKZ b_Z 0 d).2 u_d hu_sub).1.mpr
      ((((Matrix.existsUnique_cgIterate_orthog hKZ b_Z 0 d).2 u_d hu_sub).2).mpr rfl))
        y (by simpa only [sub_zero, map_zero] using hy)
  have huStar_ofLp : (K_Z⁻¹.toEuclideanLin b_Z).ofLp = K_Z⁻¹ *ᵥ (Zᵀ *ᵥ f_bar) := rfl
  refine ⟨?_, ?_, hmin_KZ, ?_, fun hcard ↦ ?_⟩
  · rw [show δw_d = Z *ᵥ u_d.ofLp from rfl, Matrix.mulVec_mulVec, hBtZ, Matrix.zero_mulVec]
  · rw [← map_krylovSubspace_reducedEnergyOp K B hZ hZZ f_bar d]
    exact Submodule.mem_map.mpr ⟨u_d, hu_mem, rfl⟩
  · intro δ hδ
    rw [← map_krylovSubspace_reducedEnergyOp K B hZ hZZ f_bar d, Submodule.mem_map] at hδ
    obtain ⟨y, hy, hy_eq⟩ := hδ
    have hδ_ofLp : δ.ofLp = Z *ᵥ y.ofLp := by
      simpa [Matrix.toLpLin_apply] using (congrArg WithLp.ofLp hy_eq).symm
    have hdiff_d : w₀ + δw_d - wStar = Z *ᵥ (u_d - K_Z⁻¹.toEuclideanLin b_Z).ofLp := by
      dsimp only [wStar, δwStar, δw_d]
      rw [WithLp.ofLp_sub, huStar_ofLp, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]
    have hdiff_y : w₀ + δ.ofLp - wStar = Z *ᵥ (y - K_Z⁻¹.toEuclideanLin b_Z).ofLp := by
      dsimp only [wStar, δwStar]
      rw [hδ_ofLp, WithLp.ofLp_sub, huStar_ofLp, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]
    rw [hdiff_d, hdiff_y, energyNorm_Z_mulVec_eq hK.posSemidef Z,
      energyNorm_Z_mulVec_eq hK.posSemidef Z]
    exact hmin_KZ y hy
  · have hterm : u_d = K_Z⁻¹.toEuclideanLin b_Z := Matrix.cgIterate_eq_of_card_le hKZ b_Z 0 hcard
    have hδ_eq : δw_d = δwStar := by dsimp only [δw_d, δwStar]; rw [hterm, huStar_ofLp]
    exact ⟨hterm, hδ_eq, by rw [hδ_eq]⟩

end ProjectedSystem

/-! ### 4. CG Energy Monitoring and Stopping Criterion -/

section CGEnergyMonitoring

variable {n : Type*} [Fintype n]

/-- Conjugate gradient step-size numerator $\alpha_{\mathrm{num}} = p^T r = p \cdot (b - A x)$. -/
def cgAlphaNum (A : Matrix n n ℝ) (b x p : n → ℝ) : ℝ := p ⬝ᵥ (b - A *ᵥ x)

/-- Definitional formula for `Papers.«arxiv-2208.02995».cgAlphaNum`. -/
theorem cgAlphaNum_def (A : Matrix n n ℝ) (b x p : n → ℝ) :
    cgAlphaNum A b x p = p ⬝ᵥ (b - A *ᵥ x) := rfl

/-- Conjugate gradient step-size denominator $\alpha_{\mathrm{den}} = p^T A p$. -/
def cgAlphaDen (A : Matrix n n ℝ) (p : n → ℝ) : ℝ := p ⬝ᵥ (A *ᵥ p)

/-- Definitional formula for `Papers.«arxiv-2208.02995».cgAlphaDen`. -/
theorem cgAlphaDen_def (A : Matrix n n ℝ) (p : n → ℝ) : cgAlphaDen A p = p ⬝ᵥ (A *ᵥ p) := rfl

/-- Positivity of `cgAlphaDen A p` when `A.PosDef` and `p ≠ 0`. -/
theorem cgAlphaDen_pos {A : Matrix n n ℝ} (hA : A.PosDef) {p : n → ℝ} (hp : p ≠ 0) :
    0 < cgAlphaDen A p := by
  rw [cgAlphaDen_def]; simpa only [star_trivial] using hA.dotProduct_mulVec_pos hp

/-- Exact conjugate gradient line-search step size $\alpha = (p^T r) / (p^T A p)$. -/
noncomputable def cgStepAlpha (A : Matrix n n ℝ) (b x p : n → ℝ) : ℝ :=
  cgAlphaNum A b x p / cgAlphaDen A p

/-- Definitional formula for `Papers.«arxiv-2208.02995».cgStepAlpha`. -/
theorem cgStepAlpha_def (A : Matrix n n ℝ) (b x p : n → ℝ) :
    cgStepAlpha A b x p = cgAlphaNum A b x p / cgAlphaDen A p := rfl

/-- Squared error energy $E(x) = (x - A^{-1} b)^T A (x - A^{-1} b)$. -/
noncomputable def cgErrorEnergy [DecidableEq n] (A : Matrix n n ℝ) (b x : n → ℝ) : ℝ :=
  (x - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (x - A⁻¹ *ᵥ b))

/-- Definitional formula for `Papers.«arxiv-2208.02995».cgErrorEnergy`. -/
theorem cgErrorEnergy_def [DecidableEq n] (A : Matrix n n ℝ) (b x : n → ℝ) :
    cgErrorEnergy A b x = (x - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (x - A⁻¹ *ᵥ b)) := rfl

/-- Whenever `IsUnit A` and `A *ᵥ h = b`, `cgErrorEnergy A b x = (x - h) ⬝ᵥ (A *ᵥ (x - h))`. -/
theorem cgErrorEnergy_eq_sub_mulVec [DecidableEq n] {A : Matrix n n ℝ} (hA : IsUnit A)
    {b h : n → ℝ} (hh : A *ᵥ h = b) (x : n → ℝ) :
    cgErrorEnergy A b x = (x - h) ⬝ᵥ (A *ᵥ (x - h)) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hinv : A⁻¹ *ᵥ b = h := by
    rw [← hh, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  rw [cgErrorEnergy_def, hinv]

/-- Single-step error-energy difference $\Delta E = E(x + \alpha p) - E(x)$. -/
noncomputable def cgEnergyDiff [DecidableEq n] (A : Matrix n n ℝ) (b x p : n → ℝ) : ℝ :=
  cgErrorEnergy A b (x + cgStepAlpha A b x p • p) - cgErrorEnergy A b x

/-- Definitional formula for `Papers.«arxiv-2208.02995».cgEnergyDiff`. -/
theorem cgEnergyDiff_def [DecidableEq n] (A : Matrix n n ℝ) (b x p : n → ℝ) :
    cgEnergyDiff A b x p =
      cgErrorEnergy A b (x + cgStepAlpha A b x p • p) - cgErrorEnergy A b x := rfl

/-- Exact quadratic completion-of-the-square along the search line `t ↦ x + t • p`. -/
theorem cgErrorEnergy_add_smul_eq [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef)
    (b x : n → ℝ) {p : n → ℝ} (hp : p ≠ 0) (t : ℝ) :
    cgErrorEnergy A b (x + t • p) =
      cgErrorEnergy A b x - cgAlphaNum A b x p ^ 2 / cgAlphaDen A p +
        cgAlphaDen A p * (t - cgStepAlpha A b x p) ^ 2 := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hsymm : Aᵀ = A := hA.isHermitian.isSymm.eq
  have hAh : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hden_pos : 0 < cgAlphaDen A p := cgAlphaDen_pos hA hp
  have hcross : (x - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ p) = -(cgAlphaNum A b x p) := by
    rw [dotProduct_comm, mulVec_dotProduct_eq, hsymm, Matrix.mulVec_sub, hAh, cgAlphaNum_def]
    simp [dotProduct_sub]
  have hquad : cgErrorEnergy A b (x + t • p) =
      cgErrorEnergy A b x - 2 * t * cgAlphaNum A b x p + t ^ 2 * cgAlphaDen A p := by
    rw [cgErrorEnergy_def, cgErrorEnergy_def, cgAlphaDen_def,
      show x + t • p - A⁻¹ *ᵥ b = (x - A⁻¹ *ᵥ b) + t • p by abel,
      Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct]
    have hsymm_cross : p ⬝ᵥ (A *ᵥ (x - A⁻¹ *ᵥ b)) = (x - A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ p) := by
      rw [dotProduct_comm, mulVec_dotProduct_eq, hsymm]
    rw [hsymm_cross, hcross]; simp only [smul_eq_mul]; ring
  rw [hquad, cgStepAlpha_def]; field_simp [hden_pos.ne']; ring

/-- **Line-search optimality**: when `A.PosDef` and `p ≠ 0`, `t = cgStepAlpha A b x p` is the
unique global minimizer of `t ↦ cgErrorEnergy A b (x + t • p)` over `ℝ`. -/
theorem isLeast_cgErrorEnergy_lineSearch [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef)
    (b x : n → ℝ) {p : n → ℝ} (hp : p ≠ 0) :
    IsLeast (Set.range fun t : ℝ ↦ cgErrorEnergy A b (x + t • p))
        (cgErrorEnergy A b (x + cgStepAlpha A b x p • p)) ∧
      ∀ t : ℝ, cgErrorEnergy A b (x + t • p) = cgErrorEnergy A b (x + cgStepAlpha A b x p • p) ↔
        t = cgStepAlpha A b x p := by
  have hden_pos : 0 < cgAlphaDen A p := cgAlphaDen_pos hA hp
  have hα : cgErrorEnergy A b (x + cgStepAlpha A b x p • p) =
      cgErrorEnergy A b x - cgAlphaNum A b x p ^ 2 / cgAlphaDen A p := by
    rw [cgErrorEnergy_add_smul_eq hA b x hp (cgStepAlpha A b x p), sub_self, zero_pow two_ne_zero,
      mul_zero, add_zero]
  refine ⟨⟨⟨cgStepAlpha A b x p, rfl⟩, ?_⟩, fun t ↦ ?_⟩
  · rintro _ ⟨t, rfl⟩; dsimp only; rw [cgErrorEnergy_add_smul_eq hA b x hp t, hα]
    exact le_add_of_nonneg_right (mul_nonneg hden_pos.le (sq_nonneg _))
  · rw [cgErrorEnergy_add_smul_eq hA b x hp t, hα, add_eq_left, mul_eq_zero,
      or_iff_right hden_pos.ne', sq_eq_zero_iff, sub_eq_zero]

/-- **Exact CG energy-difference identity**: for `A.PosDef` and `p ≠ 0`,
`E(x + α p) - E(x) = -((p ⬝ᵥ r)^2 / (p ⬝ᵥ (A *ᵥ p)))` where `r = b - A *ᵥ x`. -/
theorem cgEnergyDiff_eq [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) (b x : n → ℝ)
    {p : n → ℝ} (hp : p ≠ 0) :
    let r := b - A *ᵥ x
    cgErrorEnergy A b (x + cgStepAlpha A b x p • p) - cgErrorEnergy A b x =
      -((p ⬝ᵥ r) ^ 2 / (p ⬝ᵥ (A *ᵥ p))) := by
  rw [cgErrorEnergy_add_smul_eq hA b x hp (cgStepAlpha A b x p), sub_self, zero_pow two_ne_zero,
    mul_zero, add_zero, cgAlphaNum_def, cgAlphaDen_def]; ring

/-- `cgEnergyDiff` expressed in terms of `cgAlphaNum` and `cgAlphaDen`. -/
theorem cgEnergyDiff_eq_neg_div [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) (b x : n → ℝ)
    {p : n → ℝ} (hp : p ≠ 0) :
    cgEnergyDiff A b x p = -(cgAlphaNum A b x p ^ 2 / cgAlphaDen A p) := by
  rw [cgEnergyDiff_def, cgEnergyDiff_eq hA b x hp, cgAlphaNum_def, cgAlphaDen_def]

/-- Strict energy decrease: when `A.PosDef`, `p ≠ 0`, and `p ⬝ᵥ (b - A *ᵥ x) ≠ 0`,
`cgEnergyDiff A b x p < 0`. -/
theorem cgEnergyDiff_neg [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) (b x : n → ℝ)
    {p : n → ℝ} (hp : p ≠ 0) (hr : p ⬝ᵥ (b - A *ᵥ x) ≠ 0) : cgEnergyDiff A b x p < 0 := by
  rw [cgEnergyDiff_eq_neg_div hA b x hp, neg_lt_zero]
  exact div_pos (sq_pos_iff.mpr (by simpa only [cgAlphaNum_def] using hr)) (cgAlphaDen_pos hA hp)

/-- Sign-cancellation equivalence for relative energy-drop ratios when `ΔE₁ < 0`. -/
theorem relRed_iff_neg_div_neg {ΔE₁ ΔE_k τ : ℝ} (h1 : ΔE₁ < 0) :
    (ΔE_k / ΔE₁ ≤ τ ↔ (-ΔE_k) / (-ΔE₁) ≤ τ) ∧ (ΔE_k / ΔE₁ ≤ τ ↔ (-ΔE_k) ≤ τ * (-ΔE₁)) := by
  refine ⟨by rw [neg_div_neg_eq], ?_⟩; rw [← neg_div_neg_eq ΔE_k ΔE₁, div_le_iff₀ (neg_pos.mpr h1)]

/-- **Relative energy-reduction stopping criterion**: when `ΔE₁ < 0`, the signed ratio
`ΔE_k / ΔE₁ ≤ τ` agrees with the unsigned ratio of `cgAlphaNum^2 / cgAlphaDen`. -/
theorem cgRelRed_iff [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) (b x₁ p₁ x_k p_k : n → ℝ)
    (hp₁ : p₁ ≠ 0) (hr₁ : p₁ ⬝ᵥ (b - A *ᵥ x₁) ≠ 0) (hp_k : p_k ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    let ΔE₁ := cgEnergyDiff A b x₁ p₁; let ΔE_k := cgEnergyDiff A b x_k p_k
    ΔE₁ < 0 ∧ (ΔE_k / ΔE₁ ≤ τ ↔ (-ΔE_k) / (-ΔE₁) ≤ τ) ∧
      (ΔE_k / ΔE₁ ≤ τ ↔ (cgAlphaNum A b x_k p_k ^ 2 / cgAlphaDen A p_k) /
        (cgAlphaNum A b x₁ p₁ ^ 2 / cgAlphaDen A p₁) ≤ τ) ∧
      (ΔE_k = 0 → ΔE_k / ΔE₁ ≤ τ) := by
  intro ΔE₁ ΔE_k
  have hΔE₁_neg : ΔE₁ < 0 := cgEnergyDiff_neg hA b x₁ hp₁ hr₁
  have hneg1 : -ΔE₁ = cgAlphaNum A b x₁ p₁ ^ 2 / cgAlphaDen A p₁ := by
    dsimp only [ΔE₁]; rw [cgEnergyDiff_eq_neg_div hA b x₁ hp₁, neg_neg]
  have hnegk : -ΔE_k = cgAlphaNum A b x_k p_k ^ 2 / cgAlphaDen A p_k := by
    dsimp only [ΔE_k]; rw [cgEnergyDiff_eq_neg_div hA b x_k hp_k, neg_neg]
  refine ⟨hΔE₁_neg, (relRed_iff_neg_div_neg hΔE₁_neg).1, ?_, fun hk0 ↦ ?_⟩
  · rw [← hneg1, ← hnegk]; exact (relRed_iff_neg_div_neg hΔE₁_neg).1
  · rw [hk0, zero_div]; exact hτ

end CGEnergyMonitoring

/-! ### 5. Explicit Counterexamples for Errata 1 & 3 -/

section ErrataWitnesses

private def patFin2Equiv : PatternIdx (Finset.univ : Finset (Fin 1 × Fin 2)) ≃ Fin 2 where
  toFun e := e.1.2
  invFun c := ⟨(0, c), Finset.mem_univ _⟩
  left_inv e := by
    rcases e with ⟨⟨i, c⟩, _⟩
    exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv _ := rfl

private lemma sum_pat_fin2 (g : PatternIdx (Finset.univ : Finset (Fin 1 × Fin 2)) → ℝ) :
    (∑ e, g e) = g ⟨(0, 0), Finset.mem_univ _⟩ + g ⟨(0, 1), Finset.mem_univ _⟩ := by
  rw [Fintype.sum_equiv patFin2Equiv g (fun c ↦ g ⟨(0, c), Finset.mem_univ _⟩)
    fun e ↦ by rcases e with ⟨⟨i, c⟩, _⟩; obtain rfl := Subsingleton.elim i 0; rfl,
    Fin.sum_univ_two]

private lemma threeNode_posDef :
    let A_ff : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![4]]
    let A_fc : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-2, -1]]
    let A_cc : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (cfBlockMatrix A_ff A_fc A_cc).PosDef := by
  intro A_ff A_fc A_cc
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isSymm_cfBlockMatrix A_fc
    (by ext i j; fin_cases i; fin_cases j; rfl)
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A_cc])) fun x hx ↦ ?_
  have hq : star x ⬝ᵥ (cfBlockMatrix A_ff A_fc A_cc *ᵥ x) =
      2 * (x (Sum.inl 0) - x (Sum.inr 0)) ^ 2 + 2 * (x (Sum.inr 0)) ^ 2 +
        (x (Sum.inl 0) - x (Sum.inr 1)) ^ 2 + 3 * (x (Sum.inr 1)) ^ 2 + (x (Sum.inl 0)) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two,
      star_trivial, cfBlockMatrix_apply₁₁, cfBlockMatrix_apply₁₂, cfBlockMatrix_apply₂₁,
      cfBlockMatrix_apply₂₂, A_ff, A_fc, A_cc, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]; norm_num; ring
  rw [hq]
  refine lt_of_le_of_ne (by positivity) fun h0 ↦ hx ?_
  have ⟨h1234, h5⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).mp h0.symm
  have ⟨h123, h4⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h1234
  have ⟨h12, _⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).mp h123
  have ⟨_, h2⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h12
  have hf0 : x (Sum.inl 0) = 0 := sq_eq_zero_iff.mp h5
  have hc0 : x (Sum.inr 0) = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x (Sum.inr 0))])
  have hc1 : x (Sum.inr 1) = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x (Sum.inr 1))])
  exact funext fun | Sum.inl i => by fin_cases i; exact hf0
                   | Sum.inr j => by fin_cases j <;> assumption

/-- **Counterexample to the `+ 2 (f ⬝ᵥ δw)` / `-(orthoProjB B *ᵥ (f + K *ᵥ w₀))` sign**: on the
3-node SPD system `A_ff = ![![4]]`, `A_fc = ![![-2, -1]]`, `A_cc = 4 • 1`, `V_c = ![![1], ![1]]`,
`V_f = ![![1]]`, `W₀ = ![![5 / 8, 3 / 8]]` already solves KKT (trace `55 / 8`), yet
`-(orthoProjB B *ᵥ (f + K *ᵥ w₀))` is nonzero and yields `W_err = ![![3 / 8, 5 / 8]]` minimizing
the `+ 2 (f ⬝ᵥ δ)` functional with strictly larger prolongation energy trace `59 / 8`. -/
theorem erratum_projSys_sign_fin_two :
    let A_ff : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![4]]
    let A_fc : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-2, -1]]
    let A_cc : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let A := cfBlockMatrix A_ff A_fc A_cc
    let V_c : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let V_f : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let pat : Finset (Fin 1 × Fin 2) := Finset.univ
    let K := energyMatrix A_ff pat; let f := energyRhs A_fc pat
    let B := constraintMatrix V_c pat; let g := constraintRhs V_f
    let W₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![5 / 8, 3 / 8]]
    let w₀ := vecOfWeight pat W₀; let lam₀ : (Fin 1 × Fin 1) → ℝ := fun _ ↦ -(1 / 2)
    let δw_err : PatternIdx pat → ℝ := fun e ↦ if e.1.2 = 0 then -(1 / 4) else 1 / 4
    let W_err := W₀ + weightOfVec pat δw_err
    A.PosDef ∧ A_ff.PosDef ∧ Function.Injective B.mulVec ∧ Bᵀ *ᵥ w₀ = g ∧
      Matrix.fromBlocks K B Bᵀ (0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) *ᵥ
        Sum.elim w₀ lam₀ = Sum.elim f g ∧
      -(orthoProjB B *ᵥ (f + K *ᵥ w₀)) ≠ 0 ∧ Bᵀ *ᵥ δw_err = 0 ∧
      projEnergyOp K B *ᵥ δw_err = -(orthoProjB B *ᵥ (f + K *ᵥ w₀)) ∧
      W_err ∈ Matrix.sparsitySubmodule ℝ (pat : Set (Fin 1 × Fin 2)) ∧ W_err * V_c = V_f ∧
      IsLeast ((fun δ : PatternIdx pat → ℝ ↦
          δ ⬝ᵥ (K *ᵥ δ) + 2 * (w₀ ⬝ᵥ (K *ᵥ δ)) + 2 * (f ⬝ᵥ δ)) '' {δ | Bᵀ *ᵥ δ = 0})
        (δw_err ⬝ᵥ (K *ᵥ δw_err) + 2 * (w₀ ⬝ᵥ (K *ᵥ δw_err)) + 2 * (f ⬝ᵥ δw_err)) ∧
      ((prolongation W₀)ᵀ * A * prolongation W₀).trace <
        ((prolongation W_err)ᵀ * A * prolongation W_err).trace := by
  intro A_ff A_fc A_cc A V_c V_f pat K f B g W₀ w₀ lam₀ δw_err W_err
  have hA : A.PosDef := threeNode_posDef
  have hAff : A_ff.PosDef := posDef_ff_of_cfBlockMatrix hA
  have hK : K.PosDef := posDef_energyMatrix hAff pat
  have hB_inj : Function.Injective B.mulVec := by
    rw [constraintMatrix_mulVec_injective_iff]; intro i x y hxy; fin_cases i; ext k; fin_cases k
    simpa [localConstraintBlock_apply, Matrix.mulVec, dotProduct, V_c] using
      congrFun hxy ⟨0, Finset.mem_univ _⟩
  have hW₀_mem : W₀ ∈ Matrix.sparsitySubmodule ℝ (pat : Set (Fin 1 × Fin 2)) :=
    fun i c hc ↦ (hc (Finset.mem_univ (i, c))).elim
  have hW_err_mem : W_err ∈ Matrix.sparsitySubmodule ℝ (pat : Set (Fin 1 × Fin 2)) :=
    Submodule.add_mem _ hW₀_mem (weightOfVec_mem_sparsitySubmodule pat δw_err)
  have hw₀_dual : Bᵀ *ᵥ w₀ = g := by
    rw [show w₀ = vecOfWeight pat W₀ from rfl, show B = constraintMatrix V_c pat from rfl,
      show g = constraintRhs V_f from rfl, transpose_constraintMatrix_mulVec_eq_iff V_c V_f hW₀_mem]
    ext i k; fin_cases i; fin_cases k
    simp [W₀, V_c, V_f, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hW_err_mul : W_err * V_c = V_f := by
    ext i k; fin_cases i; fin_cases k
    simp [W_err, W₀, δw_err, V_c, V_f, weightOfVec_apply, Matrix.mul_apply, Fin.sum_univ_two, pat]
    norm_num
  have hK_mul_w₀ : K *ᵥ w₀ = fun e ↦ if e.1.2 = 0 then (5 / 2 : ℝ) else 3 / 2 := by
    ext ⟨⟨i, c⟩, _⟩; fin_cases i
    rw [show K *ᵥ w₀ = energyMatrix A_ff pat *ᵥ vecOfWeight pat W₀ from rfl,
      energyMatrix_mulVec_of_mem A_ff hW₀_mem]
    fin_cases c <;> simp [A_ff, W₀, Matrix.mul_apply] <;> norm_num
  have hkkt : Matrix.fromBlocks K B Bᵀ (0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) *ᵥ
      Sum.elim w₀ lam₀ = Sum.elim f g := by
    rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
    ext (⟨⟨i, c⟩, hc⟩ | ⟨i, k⟩)
    · simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
      have hBi : (B *ᵥ lam₀) ⟨(i, c), hc⟩ = -(1 / 2 : ℝ) := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
        fin_cases i; fin_cases c <;> simp [B, constraintMatrix_apply, V_c, lam₀]
      rw [congrFun hK_mul_w₀ ⟨(i, c), hc⟩, hBi]
      fin_cases i; fin_cases c <;> simp [f, energyRhs_apply, A_fc] <;> norm_num
    · exact congrFun hw₀_dual (i, k)
  have hBtB_inv : (Bᵀ * B)⁻¹ = Matrix.of fun (_ _ : Fin 1 × Fin 1) ↦ (1 / 2 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; fin_cases i₁; fin_cases k₁; fin_cases i₂; fin_cases k₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one,
      Matrix.mul_apply, Matrix.one_apply_eq, Matrix.of_apply, sum_pat_fin2]
    simp [B, constraintMatrix_apply, V_c]; norm_num
  have hortho : orthoProjB B =
      Matrix.of fun e₁ e₂ : PatternIdx pat ↦ if e₁.1.2 = e₂.1.2 then (1 / 2 : ℝ) else -(1 / 2) := by
    rw [orthoProjB_eq_one_sub_gram hB_inj, hBtB_inv]
    ext ⟨⟨i₁, c₁⟩, _⟩ ⟨⟨i₂, c₂⟩, _⟩
    obtain rfl := Subsingleton.elim i₁ 0; obtain rfl := Subsingleton.elim i₂ 0
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_one, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_one]
    fin_cases c₁ <;> fin_cases c₂ <;> simp [B, constraintMatrix_apply, V_c] <;> norm_num
  have hrhs_err : -(orthoProjB B *ᵥ (f + K *ᵥ w₀)) =
      fun e : PatternIdx pat ↦ if e.1.2 = 0 then (-1 : ℝ) else 1 := by
    rw [hortho]; ext ⟨⟨i, c⟩, _⟩; obtain rfl := Subsingleton.elim i 0
    rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_pat_fin2, hK_mul_w₀]
    fin_cases c <;> simp [f, energyRhs_apply, A_fc] <;> norm_num
  have hrhs_ne : -(orthoProjB B *ᵥ (f + K *ᵥ w₀)) ≠ 0 := fun h0 ↦ by
    have hv := congrFun h0 ⟨(0, 0), Finset.mem_univ _⟩; rw [hrhs_err] at hv; norm_num at hv
  have hδw_ker : Bᵀ *ᵥ δw_err = 0 := by
    ext ⟨i, k⟩; fin_cases i; fin_cases k
    rw [Matrix.mulVec, dotProduct, sum_pat_fin2]; simp [B, constraintMatrix_apply, V_c, δw_err]
  have hK_mul_δw : K *ᵥ δw_err = (4 : ℝ) • δw_err := by
    ext ⟨⟨i, c⟩, _⟩; obtain rfl := Subsingleton.elim i 0
    rw [Matrix.mulVec, dotProduct, sum_pat_fin2, Pi.smul_apply, smul_eq_mul]
    fin_cases c <;> simp [K, energyMatrix_apply, A_ff, δw_err]
  have hproj_err : projEnergyOp K B *ᵥ δw_err = -(orthoProjB B *ᵥ (f + K *ᵥ w₀)) := by
    rw [projEnergyOp_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      (orthoProjB_mulVec_eq_self_iff B δw_err).mpr hδw_ker, hK_mul_δw, Matrix.mulVec_smul,
      (orthoProjB_mulVec_eq_self_iff B δw_err).mpr hδw_ker, hrhs_err]
    ext ⟨⟨i, c⟩, _⟩; fin_cases c <;> simp [δw_err]
  have hmin_err : IsLeast ((fun δ : PatternIdx pat → ℝ ↦
        δ ⬝ᵥ (K *ᵥ δ) + 2 * (w₀ ⬝ᵥ (K *ᵥ δ)) + 2 * (f ⬝ᵥ δ)) '' {δ | Bᵀ *ᵥ δ = 0})
      (δw_err ⬝ᵥ (K *ᵥ δw_err) + 2 * (w₀ ⬝ᵥ (K *ᵥ δw_err)) + 2 * (f ⬝ᵥ δw_err)) := by
    obtain ⟨k₀, Z₀, hZ₀, _, hZZ₀⟩ := exists_orthonormalBasis_ker_transpose B
    have hproj_neg : projEnergyOp K B *ᵥ δw_err = orthoProjB B *ᵥ (-f - K *ᵥ w₀) := by
      rw [hproj_err, show -f - K *ᵥ w₀ = -(f + K *ᵥ w₀) by abel, Matrix.mulVec_neg]
    have h23 : _ ↔ _ := (projSys_tfae hK B hZ₀ hZZ₀ hw₀_dual (-f) δw_err).out 2 3
    have h3 := h23.mp ⟨hδw_ker, hproj_neg⟩
    simpa only [neg_dotProduct, mul_neg, sub_neg_eq_add] using h3.2
  have htr_W₀ : ((prolongation W₀)ᵀ * A * prolongation W₀).trace = 55 / 8 := by
    rw [← prolongationMat_eq_prolongation, show A = cfBlockMatrix A_ff A_fc A_cc from rfl,
      cfBlockMatrix_def, energy_trace_eq A_ff A_fc A_cc hW₀_mem]
    have h1 : vecOfWeight pat W₀ ⬝ᵥ (energyMatrix A_ff pat *ᵥ vecOfWeight pat W₀) = 17 / 8 := by
      rw [dotProduct, show vecOfWeight pat W₀ = w₀ from rfl,
        show energyMatrix A_ff pat = K from rfl, hK_mul_w₀, sum_pat_fin2]
      simp [w₀, vecOfWeight_apply, W₀]; norm_num
    have h2 : energyRhs A_fc pat ⬝ᵥ vecOfWeight pat W₀ = 13 / 8 := by
      rw [dotProduct, sum_pat_fin2]; simp [energyRhs_apply, vecOfWeight_apply, A_fc, W₀]; norm_num
    have h3 : A_cc.trace = 8 := by simp [A_cc, Matrix.trace]; norm_num
    rw [h1, h2, h3]; norm_num
  have htr_W_err : ((prolongation W_err)ᵀ * A * prolongation W_err).trace = 59 / 8 := by
    rw [← prolongationMat_eq_prolongation, show A = cfBlockMatrix A_ff A_fc A_cc from rfl,
      cfBlockMatrix_def, energy_trace_eq A_ff A_fc A_cc hW_err_mem]
    have h1 : vecOfWeight pat W_err ⬝ᵥ
        (energyMatrix A_ff pat *ᵥ vecOfWeight pat W_err) = 17 / 8 := by
      rw [dotProduct, sum_pat_fin2, energyMatrix_mulVec_of_mem A_ff hW_err_mem,
        energyMatrix_mulVec_of_mem A_ff hW_err_mem]
      simp [vecOfWeight_apply, W_err, W₀, δw_err, weightOfVec_apply, A_ff, Matrix.mul_apply, pat]
      norm_num
    have h2 : energyRhs A_fc pat ⬝ᵥ vecOfWeight pat W_err = 11 / 8 := by
      rw [dotProduct, sum_pat_fin2]
      simp [energyRhs_apply, vecOfWeight_apply, A_fc, W_err, W₀, δw_err, weightOfVec_apply, pat]
      norm_num
    have h3 : A_cc.trace = 8 := by simp [A_cc, Matrix.trace]; norm_num
    rw [h1, h2, h3]; norm_num
  exact ⟨hA, hAff, hB_inj, hw₀_dual, hkkt, hrhs_ne, hδw_ker, hproj_err, hW_err_mem, hW_err_mul,
    hmin_err, by rw [htr_W₀, htr_W_err]; norm_num⟩

/-- **Counterexample to the unsigned `+ cgAlphaNum^2 / cgAlphaDen` energy-difference formula**:
on `A = Matrix.diagonal ![(2 : ℝ), 1]`, `b = ![2, 1]`, `x₀ = 0`, `p₀ = ![1, 1]`,
`cgErrorEnergy A b (x₀ + α • p₀) - cgErrorEnergy A b x₀ = -3 < 0`, whereas
`cgAlphaNum A b x₀ p₀ ^ 2 / cgAlphaDen A p₀ = 3 > 0`. -/
theorem erratum_cg_energy_diff_sign_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 1]
    let b : Fin 2 → ℝ := ![2, 1]; let x₀ : Fin 2 → ℝ := 0; let p₀ : Fin 2 → ℝ := ![1, 1]
    let α := cgStepAlpha A b x₀ p₀
    A.PosDef ∧ cgErrorEnergy A b (x₀ + α • p₀) - cgErrorEnergy A b x₀ = -3 ∧
      cgErrorEnergy A b (x₀ + α • p₀) - cgErrorEnergy A b x₀ < 0 ∧
      cgAlphaNum A b x₀ p₀ ^ 2 / cgAlphaDen A p₀ = 3 ∧
      0 < cgAlphaNum A b x₀ p₀ ^ 2 / cgAlphaDen A p₀ ∧
      cgErrorEnergy A b (x₀ + α • p₀) - cgErrorEnergy A b x₀ ≠
        cgAlphaNum A b x₀ p₀ ^ 2 / cgAlphaDen A p₀ := by
  intro A b x₀ p₀ α
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hp₀ : p₀ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [p₀] at h0
  have hnum : cgAlphaNum A b x₀ p₀ = 3 := by
    simp [cgAlphaNum_def, A, b, x₀, p₀, dotProduct, Fin.sum_univ_two]; norm_num
  have hden : cgAlphaDen A p₀ = 3 := by
    simp [cgAlphaDen_def, A, p₀, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; norm_num
  have hdiff : cgErrorEnergy A b (x₀ + α • p₀) - cgErrorEnergy A b x₀ = -3 := by
    change cgEnergyDiff A b x₀ p₀ = -3
    rw [cgEnergyDiff_eq_neg_div hA b x₀ hp₀, hnum, hden]; norm_num
  have hpos : cgAlphaNum A b x₀ p₀ ^ 2 / cgAlphaDen A p₀ = 3 := by rw [hnum, hden]; norm_num
  exact ⟨hA, hdiff, by rw [hdiff]; norm_num, hpos, by rw [hpos]; norm_num,
    by rw [hdiff, hpos]; norm_num⟩

end ErrataWitnesses

end Papers.arxiv_2208_02995
