module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Alexander Gasnikov,
   and Martin Takáč, "Effects of momentum scaling for SGD", arXiv:2210.11869 (v1),
   https://arxiv.org/abs/2210.11869. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Analysis.Matrix.PosDef

/-!
# Preconditioned Norms, Loewner Order, and Momentum-Scaled SGD Operators

Core matrix-order, preconditioned Euclidean geometry, and algorithmic operator definitions for the
formalization of Dmitry A. Pasechnyuk, Alexander Gasnikov, and Martin Takáč,
*"Effects of momentum scaling for SGD"* (`arXiv:2210.11869v1`).

To avoid typeclass diamonds between the entrywise `Pi` partial order and `MatrixOrder` on
`Matrix ι ι ℝ`, the Loewner semidefinite order $A \preccurlyeq B$ is formalized explicitly as the
predicate `LoewnerLE A B := (B - A).PosSemidef`, equipped with its quadratic-form
characterization, non-commuting positive-definite order inversion, and spectral equivalence with
the paper's eigenvalue bound $\lambda_{\max}(H P^{-1}) \le b$. On `EuclideanSpace ℝ (Fin n)`, this
file develops the primal and dual preconditioned norms $\|x\|_P = \langle P x, x \rangle^{1/2}$ and
$\|g\|_P^* = \langle P^{-1} g, g \rangle^{1/2}$, Cauchy–Schwarz and Fenchel–Young inequalities,
dual-norm supremum duality, the Scaled SGD step and polarization identity, the momentum
preconditioner update, coordinate Hessian and diagonal Hessian operators, diagonal curvature ratios
$\kappa_t$ and $\chi_t$, finite-sum objectives, and the harmonic average $\overline{L}$ of local
smoothness constants.

## Main declarations

* `LoewnerLE`: Loewner positive-semidefinite order `(B - A).PosSemidef` on real matrices,
  with `loewnerLE_iff_dotProduct_mulVec_le`, `LoewnerLE.inv_of_posDef`,
  `loewnerLE_inv_smul_of_posDef`, `loewnerLE_smul_one_iff_maxEigenvalue_le`, and
  `loewnerLE_smul_iff_forall_eigenvalue_mul_inv_le`.
* `precondQuad`, `precondNorm`, `precondDualNorm`:
  preconditioned quadratic form $\langle x, P x \rangle$, primal norm $\|x\|_P$, and dual norm
  $\|g\|_P^*$, together with Loewner monotonicity, Cauchy–Schwarz, Fenchel–Young, triangle
  inequalities, `sSup_inner_eq_precondDualNorm`, and
  `neg_mul_inner_toLp_inv_mulVec`.
* `scaledSgdStep`, `momentumPrecondStep`: Scaled SGD iterate update
  $x - \eta P^{-1} g$ and convex-combination preconditioner update $\beta P + (1 - \beta) d$.
* `hessianMatrix`, `hessianDiag`: coordinate Hessian matrix $\nabla^2 f$
  and its diagonal extraction $\mathrm{diag}(\nabla^2 f)$, linked to
  `Optimization.iteratedDirectionalDeriv` and `Optimization.highOrderTaylorPoly`.
* `diagMax`, `diagMin`, `precondKappa`,
  `precondChi`: extremal diagonal entries and nonnegative curvature ratios $\kappa_t$
  and $\chi_t$, including `precondChi_lt_one`.
* `finiteSumObj`, `harmonicAvg`: finite-sum objective
  $\frac{1}{m} \sum_{i=1}^m f_i(x)$ with gradient linearity `gradient_finiteSumObj`,
  and harmonic average $\overline{L} = T / \sum_{t=1}^T (1 / L_t)$ with minimum-domination and
  harmonic–arithmetic mean bounds.

## Source correspondence

Formalizes the foundational definitions and algebraic/spectral identities from `arXiv:2210.11869v1`:

* `short_sections/onestep.tex` (lines 3, 14–16, 32–41) & `short_sections/omitted_proofs.tex`
  (lines 34, 60, 73, 98–101): `LoewnerLE`, `LoewnerLE.inv_of_posDef`,
  `loewnerLE_smul_one_iff_maxEigenvalue_le`,
  `loewnerLE_smul_iff_forall_eigenvalue_mul_inv_le`, `precondQuad`,
  `precondNorm`, `precondDualNorm`,
  `abs_inner_le_precondDualNorm_mul_precondNorm`,
  `inner_le_fenchel_young`, `two_mul_inner_le_fenchel_young`,
  `neg_mul_inner_toLp_inv_mulVec`, `scaledSgdStep`.
* `short_sections/onestep.tex` (`\label{momentum}`, lines 47–54, 72–73):
  `momentumPrecondStep`, `posDef_momentumPrecondStep`,
  `hessianMatrix`, `hessianDiag`, `diagMax`,
  `diagMin`, `precondKappa`, `precondChi`,
  `precondChi_lt_one`.
* `short_sections/cumulative.tex` (lines 1, 12, 14, 43):
  `finiteSumObj`, `gradient_finiteSumObj`, `harmonicAvg`,
  `inf_le_harmonicAvg`, `harmonicAvg_le_card_mul_inf`,
  `harmonicAvg_le_arithMean`.

## Formalization notes

None.
-/

@[expose] public section

open InnerProductSpace
open scoped Matrix

namespace Papers.arxiv_2210_11869

open Matrix

/-! ### Loewner Semidefinite Order and Spectral Comparison -/

section LoewnerBasic

variable {ι : Type*}

/-- The **Loewner positive-semidefinite order** on real square matrices:
`LoewnerLE A B` ($A \preccurlyeq B$) holds when `B - A` is positive semidefinite. -/
def LoewnerLE (A B : Matrix ι ι ℝ) : Prop :=
  (B - A).PosSemidef

theorem loewnerLE_def (A B : Matrix ι ι ℝ) : LoewnerLE A B = (B - A).PosSemidef := rfl

@[simp, grind =]
theorem loewnerLE_iff {A B : Matrix ι ι ℝ} : LoewnerLE A B ↔ (B - A).PosSemidef := Iff.rfl

/-- Reflexivity of the Loewner order `LoewnerLE`. -/
theorem LoewnerLE.refl (A : Matrix ι ι ℝ) : LoewnerLE A A := by
  rw [loewnerLE_iff, sub_self]
  exact PosSemidef.zero

/-- Transitivity of the Loewner order `LoewnerLE`. -/
theorem LoewnerLE.trans {A B C : Matrix ι ι ℝ}
    (h₁ : LoewnerLE A B) (h₂ : LoewnerLE B C) : LoewnerLE A C := by
  rw [loewnerLE_iff] at h₁ h₂ ⊢
  rw [show C - A = (C - B) + (B - A) by abel]
  exact h₂.add h₁

/-- Antisymmetry of the Loewner order `LoewnerLE`: if both `B - A` and `A - B` are positive
semidefinite, then `A = B`. -/
theorem LoewnerLE.antisymm {A B : Matrix ι ι ℝ}
    (h₁ : LoewnerLE A B) (h₂ : LoewnerLE B A) : A = B := by
  rw [loewnerLE_iff] at h₁ h₂
  have hsymm : (B - A).IsSymm := isHermitian_iff_isSymm.mp h₁.isHermitian
  have hneg : ∀ i j, (A - B) i j = -((B - A) i j) := fun i j ↦ by
    change A i j - B i j = -(B i j - A i j)
    ring
  have hdiag : ∀ i, (B - A) i i = 0 := fun i ↦ by
    have hlo : 0 ≤ (B - A) i i := h₁.diag_nonneg
    have hhi : 0 ≤ (A - B) i i := h₂.diag_nonneg
    rw [hneg i i] at hhi
    linarith
  ext i j
  have hsub₁ := (h₁.submatrix ![i, j]).dotProduct_mulVec_nonneg ![1, 1]
  have hsub₂ := (h₂.submatrix ![i, j]).dotProduct_mulVec_nonneg ![1, 1]
  simp only [star_trivial, dotProduct, mulVec, submatrix_apply, Fin.sum_univ_two,
    cons_val_zero, cons_val_one, one_mul, mul_one] at hsub₁ hsub₂
  rw [hneg i i, hneg i j, hneg j i, hneg j j] at hsub₂
  rw [hsymm.apply i j, hdiag i, hdiag j] at hsub₁ hsub₂
  have hij0 : B i j - A i j = 0 := by
    change (B - A) i j = 0
    linarith
  exact (sub_eq_zero.mp hij0).symm

/-- Addition preserves the Loewner order `LoewnerLE`. -/
theorem LoewnerLE.add {A₁ B₁ A₂ B₂ : Matrix ι ι ℝ}
    (h₁ : LoewnerLE A₁ B₁) (h₂ : LoewnerLE A₂ B₂) :
    LoewnerLE (A₁ + A₂) (B₁ + B₂) := by
  rw [loewnerLE_iff] at h₁ h₂ ⊢
  rw [show (B₁ + B₂) - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) by abel]
  exact h₁.add h₂

/-- Nonnegative scalar multiplication preserves the Loewner order `LoewnerLE`. -/
theorem LoewnerLE.smul {A B : Matrix ι ι ℝ} (h : LoewnerLE A B) {c : ℝ} (hc : 0 ≤ c) :
    LoewnerLE (c • A) (c • B) := by
  rw [loewnerLE_iff] at h ⊢
  rw [← smul_sub]
  exact h.smul hc

/-- Diagonal matrices satisfy `LoewnerLE (diagonal d₁) (diagonal d₂)` if and only if `d₁ ≤ d₂`
coordinatewise. -/
theorem loewnerLE_diagonal_iff [DecidableEq ι] {d₁ d₂ : ι → ℝ} :
    LoewnerLE (diagonal d₁) (diagonal d₂) ↔ ∀ i, d₁ i ≤ d₂ i := by
  rw [loewnerLE_iff, diagonal_sub, posSemidef_diagonal_iff]
  exact forall_congr' fun _ ↦ sub_nonneg

end LoewnerBasic

section LoewnerFinite

variable {ι : Type*} [Fintype ι]

/-- Quadratic-form characterization of the Loewner order for real symmetric matrices:
`LoewnerLE A B` holds if and only if `v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)` for every
`v : ι → ℝ`. -/
theorem loewnerLE_iff_dotProduct_mulVec_le {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    LoewnerLE A B ↔ ∀ v : ι → ℝ, dotProduct v (A *ᵥ v) ≤ dotProduct v (B *ᵥ v) := by
  rw [loewnerLE_iff, posSemidef_iff_dotProduct_mulVec]
  have hBA : (B - A).IsHermitian := isHermitian_iff_isSymm.mpr (hB.sub hA)
  refine ⟨fun ⟨_, hq⟩ v ↦ ?_, fun hq ↦ ⟨hBA, fun v ↦ ?_⟩⟩
  · have hv := hq v
    rwa [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at hv
  · rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
    exact hq v

private noncomputable def spectralFun [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (φ : ℝ → ℝ) : Matrix ι ι ℝ :=
  (hP.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (φ ∘ hP.eigenvalues) *
    star (hP.eigenvectorUnitary : Matrix ι ι ℝ)

private lemma isSymm_spectralFun [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (φ : ℝ → ℝ) : (spectralFun hP φ).IsSymm := by
  apply isHermitian_iff_isSymm.mp
  change star (spectralFun hP φ) = spectralFun hP φ
  have hdiag : star (diagonal (φ ∘ hP.eigenvalues)) = diagonal (φ ∘ hP.eigenvalues) := by
    ext i j
    by_cases hij : i = j <;> simp [diagonal, hij, eq_comm]
  simp only [spectralFun, star_mul, star_star, hdiag, mul_assoc]

private lemma spectralFun_mul [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (φ ψ : ℝ → ℝ) :
    spectralFun hP φ * spectralFun hP ψ = spectralFun hP (fun x ↦ φ x * ψ x) := by
  let U : Matrix ι ι ℝ := hP.eigenvectorUnitary
  have hU_star : star U * U = 1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  calc spectralFun hP φ * spectralFun hP ψ
      = U * (diagonal (φ ∘ hP.eigenvalues) * ((star U * U) *
          diagonal (ψ ∘ hP.eigenvalues))) * star U := by
        simp only [spectralFun, U, mul_assoc]
    _ = U * (diagonal (φ ∘ hP.eigenvalues) * diagonal (ψ ∘ hP.eigenvalues)) * star U := by
        rw [hU_star, one_mul]
    _ = spectralFun hP (fun x ↦ φ x * ψ x) := by
        simp only [spectralFun, U, diagonal_mul_diagonal, Function.comp_def]

private lemma exists_symm_mul_self_of_posSemidef {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    ∃ R : Matrix ι ι ℝ, R.IsSymm ∧ R * R = P := by
  classical
  refine ⟨spectralFun hP.isHermitian Real.sqrt, isSymm_spectralFun hP.isHermitian Real.sqrt, ?_⟩
  rw [spectralFun_mul]
  have hdiag : (fun x ↦ √x * √x) ∘ hP.isHermitian.eigenvalues =
      RCLike.ofReal ∘ hP.isHermitian.eigenvalues := by
    ext i
    simp [Real.mul_self_sqrt (hP.eigenvalues_nonneg i)]
  have hspec := hP.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  dsimp only [spectralFun]
  rw [hdiag]
  exact hspec.symm

section DecidableEq

variable [DecidableEq ι]

private lemma exists_symm_sqrt_and_inv_sqrt_of_posDef {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ R S : Matrix ι ι ℝ,
      R.IsSymm ∧ S.IsSymm ∧ R * R = P ∧ S * S = P⁻¹ ∧ R * S = 1 ∧ S * R = 1 := by
  let hPH := hP.isHermitian
  let R := spectralFun hPH Real.sqrt
  let S := spectralFun hPH (fun x ↦ (√x)⁻¹)
  have hRR : R * R = P := by
    rw [spectralFun_mul]
    have hdiag : (fun x ↦ √x * √x) ∘ hPH.eigenvalues = RCLike.ofReal ∘ hPH.eigenvalues := by
      ext i
      simp [Real.mul_self_sqrt (hP.eigenvalues_pos i).le]
    have hspec := hPH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    dsimp only [spectralFun]
    rw [hdiag]
    exact hspec.symm
  have h1 : spectralFun hPH (fun _ ↦ 1) = 1 := by
    rw [spectralFun]
    simp only [Function.comp_def, diagonal_one, mul_one]
    exact Unitary.coe_mul_star_self hPH.eigenvectorUnitary
  have hRS : R * S = 1 := by
    rw [spectralFun_mul, ← h1]
    dsimp only [spectralFun]
    congr 2
    exact congr_arg diagonal (funext fun i ↦
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hP.eigenvalues_pos i)).ne')
  have hSR : S * R = 1 := by
    rw [spectralFun_mul, ← h1]
    dsimp only [spectralFun]
    congr 2
    exact congr_arg diagonal (funext fun i ↦
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hP.eigenvalues_pos i)).ne')
  have hSS : S * S = P⁻¹ := by
    symm
    refine inv_eq_left_inv ?_
    calc S * S * P = S * (S * (R * R)) := by rw [hRR, mul_assoc]
      _ = S * ((S * R) * R) := by rw [mul_assoc]
      _ = 1 := by rw [hSR, one_mul, hSR]
  exact ⟨R, S, isSymm_spectralFun hPH _, isSymm_spectralFun hPH _, hRR, hSS, hRS, hSR⟩

/-- **Loewner order inversion** for real symmetric positive-definite matrices (without any
commutativity assumption): if `A` and `B` are positive definite and `LoewnerLE A B`, then
`LoewnerLE B⁻¹ A⁻¹`. -/
theorem LoewnerLE.inv_of_posDef {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : LoewnerLE A B) :
    LoewnerLE B⁻¹ A⁻¹ := by
  rw [loewnerLE_iff_dotProduct_mulVec_le hB.inv.isHermitian.isSymm hA.inv.isHermitian.isSymm]
  intro s
  let u : ι → ℝ := B⁻¹ *ᵥ s
  let w : ι → ℝ := A⁻¹ *ᵥ s
  have hBu : B *ᵥ u = s := by
    rw [mulVec_mulVec, mul_nonsing_inv B (IsUnit.mk0 _ hB.det_pos.ne'), one_mulVec]
  have hAw : A *ᵥ w = s := by
    rw [mulVec_mulVec, mul_nonsing_inv A (IsUnit.mk0 _ hA.det_pos.ne'), one_mulVec]
  have hle_u : dotProduct u (A *ᵥ u) ≤ dotProduct s u := by
    have h1 := (loewnerLE_iff_dotProduct_mulVec_le
      hA.isHermitian.isSymm hB.isHermitian.isSymm).mp hle u
    rwa [hBu, dotProduct_comm u s] at h1
  have hdiff : 0 ≤ dotProduct (u - w) (A *ᵥ (u - w)) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (u - w)
  have hsymm_uw : dotProduct w (A *ᵥ u) = dotProduct s u := by
    rw [← hA.isHermitian.isSymm.dotProduct_mulVec_comm, dotProduct_comm, hAw, dotProduct_comm]
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hAw, hsymm_uw,
    dotProduct_comm u s, dotProduct_comm w s] at hdiff
  linarith

/-- Scaled Loewner order inversion for positive-definite matrices: if `0 < c`, `A` and `B` are
positive definite, and `LoewnerLE (c • A) B`, then `LoewnerLE B⁻¹ (c⁻¹ • A⁻¹)`. -/
theorem loewnerLE_inv_smul_of_posDef {A B : Matrix ι ι ℝ} {c : ℝ}
    (hc : 0 < c) (hA : A.PosDef) (hB : B.PosDef) (hle : LoewnerLE (c • A) B) :
    LoewnerLE B⁻¹ (c⁻¹ • A⁻¹) := by
  have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne',
      mul_nonsing_inv A (IsUnit.mk0 _ hA.det_pos.ne'), one_smul]
  simpa only [hinv] using LoewnerLE.inv_of_posDef (hA.smul hc) hB hle

/-- Any real eigenvalue `μ` of `H * P⁻¹` (with nonzero eigenvector `v`) is bounded above by `b`
whenever `H` is symmetric, `P` is positive definite, and `LoewnerLE H (b • P)`. -/
theorem eigenvalue_mul_inv_le_of_loewnerLE {H P : Matrix ι ι ℝ} {b : ℝ}
    (hH : H.IsSymm) (hP : P.PosDef) (hle : LoewnerLE H (b • P))
    {μ : ℝ} {v : ι → ℝ} (hv : v ≠ 0) (heig : (H * P⁻¹) *ᵥ v = μ • v) :
    μ ≤ b := by
  let w : ι → ℝ := P⁻¹ *ᵥ v
  have hPw : P *ᵥ w = v := by
    rw [mulVec_mulVec, mul_nonsing_inv P (IsUnit.mk0 _ hP.det_pos.ne'), one_mulVec]
  have hHw : H *ᵥ w = μ • v := by simpa only [w, mulVec_mulVec] using heig
  have hvw_pos : 0 < dotProduct v w := by
    simpa only [star_trivial, w] using hP.inv.dotProduct_mulVec_pos hv
  have hquad := (loewnerLE_iff_dotProduct_mulVec_le hH (hP.isHermitian.isSymm.smul b)).mp hle w
  rw [hHw, smul_mulVec, hPw, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm w v] at hquad
  exact le_of_mul_le_mul_right hquad hvw_pos

/-- On a nonempty finite index type, a real symmetric matrix `A` satisfies `LoewnerLE A
(b • 1)`
if and only if its largest eigenvalue satisfies `hA.maxEigenvalue ≤ b`. -/
theorem loewnerLE_smul_one_iff_maxEigenvalue_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (b : ℝ) :
    LoewnerLE A (b • 1) ↔ hA.maxEigenvalue ≤ b := by
  rw [loewnerLE_iff_dotProduct_mulVec_le hA (isSymm_one.smul b)]
  refine ⟨fun h ↦ hA.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_, fun h v ↦ ?_⟩
  · simpa only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using h c
  · rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have hv_nonneg : 0 ≤ dotProduct v v := by
      simpa only [star_trivial] using dotProduct_self_star_nonneg v
    exact (hA.dotProduct_mulVec_le_maxEigenvalue_mul v).trans
      (mul_le_mul_of_nonneg_right h hv_nonneg)

/-- Equivalence between the Loewner bound `LoewnerLE H (b • P)` and the spectral upper bound
`μ ≤ b` on all real eigenvalues of the non-symmetric operator `H * P⁻¹` when `H` is symmetric and
`P` is positive definite on a nonempty finite index type. -/
theorem loewnerLE_smul_iff_forall_eigenvalue_mul_inv_le [Nonempty ι] {H P : Matrix ι ι ℝ}
    (hH : H.IsSymm) (hP : P.PosDef) (b : ℝ) :
    LoewnerLE H (b • P) ↔ ∀ (μ : ℝ) (v : ι → ℝ), v ≠ 0 → (H * P⁻¹) *ᵥ v = μ • v → μ ≤ b := by
  refine ⟨fun hle μ v hv heig ↦ eigenvalue_mul_inv_le_of_loewnerLE hH hP hle hv heig, fun hall ↦ ?_⟩
  obtain ⟨R, S, hR_symm, hS_symm, hRR, hSS, hRS, hSR⟩ := exists_symm_sqrt_and_inv_sqrt_of_posDef hP
  have hM_symm : (S * H * S).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hS_symm.eq, hH.eq, ← mul_assoc]
  obtain ⟨u, hu1, heig_M⟩ := hM_symm.exists_unit_eigenvector_maxEigenvalue
  have hray : ∀ c : ι → ℝ,
      dotProduct c ((S * H * S) *ᵥ c) ≤ hM_symm.maxEigenvalue * dotProduct c c :=
    hM_symm.dotProduct_mulVec_le_maxEigenvalue_mul
  generalize hM_symm.maxEigenvalue = μ at heig_M hray
  have hSv : S *ᵥ (R *ᵥ u) = u := by rw [mulVec_mulVec, hSR, one_mulVec]
  have hv_ne : R *ᵥ u ≠ 0 := fun hv0 ↦ by
    have hu0 : u = 0 := by rw [← hSv, hv0, mulVec_zero]
    simp [hu0] at hu1
  have heig_HP : (H * P⁻¹) *ᵥ (R *ᵥ u) = μ • (R *ᵥ u) := by
    calc (H * P⁻¹) *ᵥ (R *ᵥ u)
        = H *ᵥ (S *ᵥ (S *ᵥ (R *ᵥ u))) := by
          rw [← hSS, ← mulVec_mulVec (R *ᵥ u) H (S * S), ← mulVec_mulVec (R *ᵥ u) S S]
      _ = H *ᵥ (S *ᵥ u) := by rw [hSv]
      _ = (R * S) *ᵥ (H *ᵥ (S *ᵥ u)) := by rw [hRS, one_mulVec]
      _ = R *ᵥ ((S * H * S) *ᵥ u) := by
          rw [← mulVec_mulVec (H *ᵥ (S *ᵥ u)) R S, mulVec_mulVec (S *ᵥ u) S H,
            mulVec_mulVec u (S * H) S]
      _ = μ • (R *ᵥ u) := by rw [heig_M, mulVec_smul]
  have hmax_le : μ ≤ b := hall μ (R *ᵥ u) hv_ne heig_HP
  rw [loewnerLE_iff_dotProduct_mulVec_le hH (hP.isHermitian.isSymm.smul b)]
  intro w
  have hSz : S *ᵥ (R *ᵥ w) = w := by rw [mulVec_mulVec, hSR, one_mulVec]
  have hquad_M : dotProduct w (H *ᵥ w) = dotProduct (R *ᵥ w) ((S * H * S) *ᵥ (R *ᵥ w)) := by
    calc dotProduct w (H *ᵥ w)
        = dotProduct (S *ᵥ (R *ᵥ w)) (H *ᵥ (S *ᵥ (R *ᵥ w))) := by rw [hSz]
      _ = dotProduct (R *ᵥ w) (S *ᵥ (H *ᵥ (S *ᵥ (R *ᵥ w)))) := by
          rw [dotProduct_comm, hS_symm.dotProduct_mulVec_comm]
      _ = dotProduct (R *ᵥ w) ((S * H * S) *ᵥ (R *ᵥ w)) := by
          rw [mulVec_mulVec (S *ᵥ (R *ᵥ w)) S H, mulVec_mulVec (R *ᵥ w) (S * H) S]
  have hquad_P : dotProduct (R *ᵥ w) (R *ᵥ w) = dotProduct w (P *ᵥ w) := by
    rw [hR_symm.dotProduct_mulVec_comm, mulVec_mulVec, hRR]
  have hz_nonneg : 0 ≤ dotProduct (R *ᵥ w) (R *ᵥ w) := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg (R *ᵥ w)
  calc dotProduct w (H *ᵥ w)
      = dotProduct (R *ᵥ w) ((S * H * S) *ᵥ (R *ᵥ w)) := hquad_M
    _ ≤ μ * dotProduct (R *ᵥ w) (R *ᵥ w) := hray (R *ᵥ w)
    _ ≤ b * dotProduct (R *ᵥ w) (R *ᵥ w) := mul_le_mul_of_nonneg_right hmax_le hz_nonneg
    _ = dotProduct w ((b • P) *ᵥ w) := by rw [hquad_P, smul_mulVec, dotProduct_smul, smul_eq_mul]

end DecidableEq

end LoewnerFinite

open Optimization

/-! ### Preconditioned Primal and Dual Euclidean Norms -/

section PrecondNorms

variable {n : ℕ}

/-- The quadratic form $\langle x, P x \rangle$ on `EuclideanSpace ℝ (Fin n)` associated with a
matrix `P : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def precondQuad (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct x.ofLp (P *ᵥ x.ofLp)

theorem precondQuad_def (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    precondQuad P x = dotProduct x.ofLp (P *ᵥ x.ofLp) := rfl

/-- Representation of `precondQuad` via the Euclidean inner product. -/
theorem precondQuad_eq_inner (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    precondQuad P x = ⟪x, WithLp.toLp 2 (P *ᵥ x.ofLp)⟫_ℝ := by
  rw [precondQuad_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

@[simp, grind =]
theorem precondQuad_zero (P : Matrix (Fin n) (Fin n) ℝ) : precondQuad P 0 = 0 := by
  simp [precondQuad_def]

@[simp]
theorem precondQuad_zero_left (x : EuclideanSpace ℝ (Fin n)) : precondQuad 0 x = 0 := by
  simp [precondQuad_def]

@[simp, grind =]
theorem precondQuad_neg (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    precondQuad P (-x) = precondQuad P x := by
  simp [precondQuad_def, Matrix.mulVec_neg]

@[simp]
theorem precondQuad_smul (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    precondQuad P (c • x) = c ^ 2 * precondQuad P x := by
  simp only [precondQuad_def, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

@[simp]
theorem precondQuad_smul_left (c : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    precondQuad (c • P) x = c * precondQuad P x := by
  simp [precondQuad_def, Matrix.smul_mulVec]

/-- For the identity matrix `1`, `precondQuad 1 x` equals the squared Euclidean norm `‖x‖ ^ 2`. -/
@[simp]
theorem precondQuad_one_eq_norm_sq (x : EuclideanSpace ℝ (Fin n)) :
    precondQuad 1 x = ‖x‖ ^ 2 := by
  rw [precondQuad_eq_inner, Matrix.one_mulVec, WithLp.toLp_ofLp, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `precondQuad P x` when `P` is positive semidefinite. -/
theorem precondQuad_nonneg {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ precondQuad P x := by
  simpa only [precondQuad_def, star_trivial] using hP.dotProduct_mulVec_nonneg x.ofLp

/-- Strict positivity of `precondQuad P x` for `x ≠ 0` when `P` is positive definite. -/
theorem precondQuad_pos {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < precondQuad P x := by
  have hx_lp : x.ofLp ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr hx
  simpa only [precondQuad_def, star_trivial] using hP.dotProduct_mulVec_pos hx_lp

/-- Polarization identity for `precondQuad P (x - y)` when `P` is symmetric. -/
theorem precondQuad_sub_eq {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    precondQuad P (x - y) =
      precondQuad P x - 2 * ⟪x, WithLp.toLp 2 (P *ᵥ y.ofLp)⟫_ℝ + precondQuad P y := by
  simp only [precondQuad_def, WithLp.ofLp_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hsymm : dotProduct y.ofLp (P *ᵥ x.ofLp) = dotProduct (P *ᵥ y.ofLp) x.ofLp := by
    rw [← hP.dotProduct_mulVec_comm, dotProduct_comm]
  have hcomm : dotProduct x.ofLp (P *ᵥ y.ofLp) = dotProduct (P *ᵥ y.ofLp) x.ofLp :=
    dotProduct_comm _ _
  linarith

/-- Monotonicity of `precondQuad` with respect to `LoewnerLE` on symmetric matrices. -/
theorem precondQuad_le_of_loewnerLE {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (hle : LoewnerLE P Q) (x : EuclideanSpace ℝ (Fin n)) :
    precondQuad P x ≤ precondQuad Q x :=
  (loewnerLE_iff_dotProduct_mulVec_le hP hQ).mp hle x.ofLp

/-- The **preconditioned primal norm** $\|x\|_P = \sqrt{\langle x, P x \rangle}$ on
`EuclideanSpace ℝ (Fin n)` associated with a matrix `P : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def precondNorm (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(precondQuad P x)

theorem precondNorm_def (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    precondNorm P x = √(precondQuad P x) := rfl

/-- The **preconditioned dual norm** $\|g\|_P^* = \sqrt{\langle g, P^{-1} g \rangle}$ on
`EuclideanSpace ℝ (Fin n)` associated with a matrix `P : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def precondDualNorm (P : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(precondQuad P⁻¹ g)

theorem precondDualNorm_def (P : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    precondDualNorm P g = √(precondQuad P⁻¹ g) := rfl

/-- The dual norm `precondDualNorm P g` equals the primal norm `precondNorm P⁻¹ g`. -/
theorem precondDualNorm_eq_precondNorm_inv (P : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    precondDualNorm P g = precondNorm P⁻¹ g := rfl

@[simp, grind =]
theorem precondNorm_zero (P : Matrix (Fin n) (Fin n) ℝ) : precondNorm P 0 = 0 := by
  simp [precondNorm_def]

@[simp, grind =]
theorem precondDualNorm_zero (P : Matrix (Fin n) (Fin n) ℝ) : precondDualNorm P 0 = 0 := by
  simp [precondDualNorm_def]

@[simp, grind =]
theorem precondNorm_neg (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    precondNorm P (-x) = precondNorm P x := by
  simp [precondNorm_def]

@[simp, grind =]
theorem precondDualNorm_neg (P : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    precondDualNorm P (-g) = precondDualNorm P g := by
  simp [precondDualNorm_def]

@[simp]
theorem precondNorm_nonneg (P : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ precondNorm P x := Real.sqrt_nonneg _

@[simp]
theorem precondDualNorm_nonneg (P : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    0 ≤ precondDualNorm P g := Real.sqrt_nonneg _

@[simp]
theorem precondNorm_smul (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    precondNorm P (c • x) = |c| * precondNorm P x := by
  rw [precondNorm_def, precondQuad_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    precondNorm_def]

@[simp]
theorem precondDualNorm_smul (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    precondDualNorm P (c • g) = |c| * precondDualNorm P g :=
  precondNorm_smul P⁻¹ c g

/-- Squared primal norm identity `precondNorm P x ^ 2 = precondQuad P x` for positive-semidefinite
`P`. -/
theorem sq_precondNorm {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    precondNorm P x ^ 2 = precondQuad P x :=
  Real.sq_sqrt (precondQuad_nonneg hP x)

/-- Squared dual norm identity `precondDualNorm P g ^ 2 = precondQuad P⁻¹ g` for positive-definite
`P`. -/
theorem sq_precondDualNorm {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (g : EuclideanSpace ℝ (Fin n)) :
    precondDualNorm P g ^ 2 = precondQuad P⁻¹ g :=
  sq_precondNorm hP.inv.posSemidef g

/-- Definiteness of `precondNorm P`: for positive-definite `P`, `precondNorm P x = 0 ↔ x = 0`. -/
theorem precondNorm_eq_zero_iff {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} :
    precondNorm P x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hx
  rw [precondNorm_def] at h0
  linarith [Real.sqrt_pos.mpr (precondQuad_pos hP hx)]

/-- Definiteness of `precondDualNorm P`: for positive-definite `P`,
`precondDualNorm P g = 0 ↔ g = 0`. -/
theorem precondDualNorm_eq_zero_iff {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {g : EuclideanSpace ℝ (Fin n)} :
    precondDualNorm P g = 0 ↔ g = 0 :=
  precondNorm_eq_zero_iff hP.inv

/-- For the identity matrix `1`, `precondNorm 1 x` recovers the Euclidean norm `‖x‖`. -/
@[simp]
theorem precondNorm_one (x : EuclideanSpace ℝ (Fin n)) : precondNorm 1 x = ‖x‖ := by
  rw [precondNorm_def, precondQuad_one_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]

/-- For the identity matrix `1`, `precondDualNorm 1 g` recovers the Euclidean norm `‖g‖`. -/
@[simp]
theorem precondDualNorm_one (g : EuclideanSpace ℝ (Fin n)) : precondDualNorm 1 g = ‖g‖ := by
  rw [precondDualNorm_eq_precondNorm_inv, inv_one, precondNorm_one]

/-- Evaluating `precondQuad P` on `P⁻¹ *ᵥ g` yields `precondDualNorm P g ^ 2` when `P` is positive
definite. -/
theorem precondQuad_toLp_inv_mulVec {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (g : EuclideanSpace ℝ (Fin n)) :
    precondQuad P (WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)) = precondDualNorm P g ^ 2 := by
  rw [sq_precondDualNorm hP, precondQuad_def, precondQuad_def, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P (IsUnit.mk0 _ hP.det_pos.ne'),
    Matrix.one_mulVec, dotProduct_comm]

/-- Evaluating `precondNorm P` on `P⁻¹ *ᵥ g` yields `precondDualNorm P g` when `P` is positive
definite. -/
theorem precondNorm_toLp_inv_mulVec {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (g : EuclideanSpace ℝ (Fin n)) :
    precondNorm P (WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)) = precondDualNorm P g := by
  rw [precondNorm_def, precondQuad_toLp_inv_mulVec hP, Real.sqrt_sq (precondDualNorm_nonneg P g)]

/-- Monotonicity of `precondNorm` under `LoewnerLE` on symmetric matrices. -/
theorem precondNorm_le_of_loewnerLE {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (hle : LoewnerLE P Q) (x : EuclideanSpace ℝ (Fin n)) :
    precondNorm P x ≤ precondNorm Q x :=
  Real.sqrt_le_sqrt (precondQuad_le_of_loewnerLE hP hQ hle x)

/-- Contravariant Loewner monotonicity of the squared dual norm: if `0 < c`, `P` and `Q` are
positive definite, and `LoewnerLE (c • P) Q`, then
`precondDualNorm Q g ^ 2 ≤ c⁻¹ * precondDualNorm P g ^ 2`. -/
theorem precondDualNorm_sq_le_of_loewnerLE {P Q : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 < c) (hP : P.PosDef) (hQ : Q.PosDef) (hle : LoewnerLE (c • P) Q)
    (g : EuclideanSpace ℝ (Fin n)) :
    precondDualNorm Q g ^ 2 ≤ c⁻¹ * precondDualNorm P g ^ 2 := by
  have hinv := loewnerLE_inv_smul_of_posDef hc hP hQ hle
  rw [sq_precondDualNorm hQ, sq_precondDualNorm hP, ← precondQuad_smul_left]
  exact precondQuad_le_of_loewnerLE hQ.inv.isHermitian.isSymm
    (hP.inv.isHermitian.isSymm.smul c⁻¹) hinv g

/-- **Cauchy–Schwarz inequality** for the dual pairing between `precondDualNorm P` and
`precondNorm P` when `P` is positive definite:
`|⟪g, x⟫_ℝ| ≤ precondDualNorm P g * precondNorm P x`. -/
theorem abs_inner_le_precondDualNorm_mul_precondNorm {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (g x : EuclideanSpace ℝ (Fin n)) :
    |⟪g, x⟫_ℝ| ≤ precondDualNorm P g * precondNorm P x := by
  obtain ⟨R, S, hR_symm, hS_symm, hRR, hSS, _, hSR⟩ :=
    exists_symm_sqrt_and_inv_sqrt_of_posDef hP
  let sg : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (S *ᵥ g.ofLp)
  let rx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (R *ᵥ x.ofLp)
  have hinner : ⟪g, x⟫_ℝ = ⟪sg, rx⟫_ℝ := by
    simp only [sg, rx, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm, hS_symm.dotProduct_mulVec_comm, Matrix.mulVec_mulVec, hSR,
      Matrix.one_mulVec, dotProduct_comm]
  have hnorm_rx : ‖rx‖ = precondNorm P x := by
    have hsq : ‖rx‖ ^ 2 = precondQuad P x := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [rx, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, precondQuad_def]
      rw [hR_symm.dotProduct_mulVec_comm, Matrix.mulVec_mulVec, hRR]
    rw [precondNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg rx)]
  have hnorm_sg : ‖sg‖ = precondDualNorm P g := by
    have hsq : ‖sg‖ ^ 2 = precondQuad P⁻¹ g := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [sg, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, precondQuad_def]
      rw [hS_symm.dotProduct_mulVec_comm, Matrix.mulVec_mulVec, hSS]
    rw [precondDualNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg sg)]
  rw [hinner, ← hnorm_sg, ← hnorm_rx]
  exact abs_real_inner_le_norm sg rx

/-- **Fenchel–Young inequality** for `precondNorm P` and `precondDualNorm P` (`0 < b`):
`⟪g, x⟫_ℝ ≤ (1 / (2 * b)) * precondDualNorm P g ^ 2 + (b / 2) * precondNorm P x ^ 2`. -/
theorem inner_le_fenchel_young {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (g x : EuclideanSpace ℝ (Fin n)) {b : ℝ} (hb : 0 < b) :
    ⟪g, x⟫_ℝ ≤ (1 / (2 * b)) * precondDualNorm P g ^ 2 + (b / 2) * precondNorm P x ^ 2 := by
  have hcs : ⟪g, x⟫_ℝ ≤ precondDualNorm P g * precondNorm P x :=
    (le_abs_self _).trans (abs_inner_le_precondDualNorm_mul_precondNorm hP g x)
  have hsq : 0 ≤ (precondDualNorm P g - b * precondNorm P x) ^ 2 := sq_nonneg _
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * b)
  have hrhs : (2 * b) * ((1 / (2 * b)) * precondDualNorm P g ^ 2 +
      (b / 2) * precondNorm P x ^ 2) =
      precondDualNorm P g ^ 2 + b ^ 2 * precondNorm P x ^ 2 := by
    field_simp [hb.ne']
  rw [hrhs]
  nlinarith

/-- Scaled **Fenchel–Young inequality** for `precondNorm P` and `precondDualNorm P` (`0 < b`):
`2 * ⟪g, x⟫_ℝ ≤ (1 / b) * precondDualNorm P g ^ 2 + b * precondNorm P x ^ 2`. -/
theorem two_mul_inner_le_fenchel_young {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (g x : EuclideanSpace ℝ (Fin n)) {b : ℝ} (hb : 0 < b) :
    2 * ⟪g, x⟫_ℝ ≤ (1 / b) * precondDualNorm P g ^ 2 + b * precondNorm P x ^ 2 := by
  have hfy := inner_le_fenchel_young hP g x hb
  have hrhs : 2 * ((1 / (2 * b)) * precondDualNorm P g ^ 2 + (b / 2) * precondNorm P x ^ 2) =
      (1 / b) * precondDualNorm P g ^ 2 + b * precondNorm P x ^ 2 := by
    field_simp [hb.ne']
  linarith

/-- **Triangle inequality** for `precondNorm` with respect to a positive-semidefinite
matrix `P`. -/
theorem precondNorm_add_le {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (x y : EuclideanSpace ℝ (Fin n)) :
    precondNorm P (x + y) ≤ precondNorm P x + precondNorm P y := by
  obtain ⟨R, hR_symm, hRR⟩ := exists_symm_mul_self_of_posSemidef hP
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin n),
      precondNorm P v = ‖(WithLp.toLp 2 (R *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin n))‖ := fun v ↦ by
    have hsq : ‖(WithLp.toLp 2 (R *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        precondQuad P v := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        WithLp.ofLp_toLp, hR_symm.dotProduct_mulVec_comm, Matrix.mulVec_mulVec, hRR,
        precondQuad_def]
    rw [precondNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm (x + y), hnorm x, hnorm y]
  have hadd : (WithLp.toLp 2 (R *ᵥ (x + y).ofLp) : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (R *ᵥ x.ofLp) + WithLp.toLp 2 (R *ᵥ y.ofLp) := by
    rw [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
  rw [hadd]
  exact norm_add_le _ _

/-- **Triangle inequality** for `precondDualNorm` with respect to a positive-definite
matrix `P`. -/
theorem precondDualNorm_add_le {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (g₁ g₂ : EuclideanSpace ℝ (Fin n)) :
    precondDualNorm P (g₁ + g₂) ≤ precondDualNorm P g₁ + precondDualNorm P g₂ :=
  precondNorm_add_le hP.inv.posSemidef g₁ g₂

/-- **Dual-norm supremum characterization**: for positive-definite `P`, `precondDualNorm P g` is
the supremum of `⟪g, x⟫_ℝ` over the primal unit ball `{x | precondNorm P x ≤ 1}`. -/
theorem sSup_inner_eq_precondDualNorm {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (g : EuclideanSpace ℝ (Fin n)) :
    sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), precondNorm P x ≤ 1 ∧ r = ⟪g, x⟫_ℝ} =
      precondDualNorm P g := by
  let S : Set ℝ := {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), precondNorm P x ≤ 1 ∧ r = ⟪g, x⟫_ℝ}
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, by simp, by simp⟩
  have h_ub : ∀ r ∈ S, r ≤ precondDualNorm P g := by
    rintro r ⟨x, hx, rfl⟩
    calc ⟪g, x⟫_ℝ ≤ |⟪g, x⟫_ℝ| := le_abs_self _
      _ ≤ precondDualNorm P g * precondNorm P x :=
          abs_inner_le_precondDualNorm_mul_precondNorm hP g x
      _ ≤ precondDualNorm P g * 1 :=
          mul_le_mul_of_nonneg_left hx (precondDualNorm_nonneg P g)
      _ = precondDualNorm P g := mul_one _
  have h_bdd : BddAbove S := ⟨precondDualNorm P g, h_ub⟩
  refine le_antisymm (csSup_le ⟨0, h0_mem⟩ h_ub) ?_
  by_cases hg : precondDualNorm P g = 0
  · rw [hg]
    exact le_csSup h_bdd h0_mem
  · have hg_pos : 0 < precondDualNorm P g :=
      lt_of_le_of_ne (precondDualNorm_nonneg P g) (Ne.symm hg)
    let x : EuclideanSpace ℝ (Fin n) :=
      (precondDualNorm P g)⁻¹ • WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)
    have hx_norm : precondNorm P x ≤ 1 := by
      rw [precondNorm_smul, precondNorm_toLp_inv_mulVec hP, abs_of_pos (inv_pos.mpr hg_pos),
        inv_mul_cancel₀ hg_pos.ne']
    have hx_inner : ⟪g, x⟫_ℝ = precondDualNorm P g := by
      rw [real_inner_smul_right, ← precondQuad_eq_inner, ← sq_precondDualNorm hP, sq,
        inv_mul_cancel_left₀ hg_pos.ne']
    exact le_csSup h_bdd ⟨x, hx_norm, hx_inner.symm⟩

/-- **Scaled-SGD inner-product polarization identity**: for positive-definite `P`, vectors
`gradF g : EuclideanSpace ℝ (Fin n)`, and step size `η : ℝ`,
`-η * ⟪gradF, P⁻¹ g⟫ = -(η / 2) ‖gradF‖_P^{*2} - (η / 2) ‖g‖_P^{*2} + (η / 2) ‖g - gradF‖_P^{*2}`.
-/
theorem neg_mul_inner_toLp_inv_mulVec {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (gradF g : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    -η * ⟪gradF, WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)⟫_ℝ =
      -(η / 2) * precondDualNorm P gradF ^ 2 - (η / 2) * precondDualNorm P g ^ 2 +
        (η / 2) * precondDualNorm P (g - gradF) ^ 2 := by
  have hpol := precondQuad_sub_eq hP.inv.isHermitian.isSymm gradF g
  have hneg_sub : precondQuad P⁻¹ (gradF - g) = precondQuad P⁻¹ (g - gradF) := by
    rw [← neg_sub g gradF, precondQuad_neg]
  rw [hneg_sub, ← sq_precondDualNorm hP (g - gradF), ← sq_precondDualNorm hP gradF,
    ← sq_precondDualNorm hP g] at hpol
  have hinner : ⟪gradF, WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)⟫_ℝ =
      (precondDualNorm P gradF ^ 2 + precondDualNorm P g ^ 2 -
        precondDualNorm P (g - gradF) ^ 2) / 2 := by
    linarith
  rw [hinner]
  ring

end PrecondNorms

/-! ### Scaled SGD Step and Momentum Preconditioner Update -/

section ScaledSgdAndMomentum

variable {n : ℕ}

/-- One step of **Scaled SGD** on `EuclideanSpace ℝ (Fin n)` with step size `η`, preconditioner
`P`, and stochastic gradient estimator `g`: $x_{t+1} = x_t - \eta_t P_t^{-1} g_t$. -/
noncomputable def scaledSgdStep (x : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - η • WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)

theorem scaledSgdStep_def (x : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    scaledSgdStep x η P g = x - η • WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp) := rfl

@[simp, grind =]
theorem scaledSgdStep_sub_eq (x : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    scaledSgdStep x η P g - x = -(η • WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)) :=
  sub_sub_cancel_left x _

/-- Preconditioned primal norm of the Scaled SGD displacement:
`precondNorm P (scaledSgdStep x η P g - x) = |η| * precondDualNorm P g` for positive-definite `P`.
-/
theorem precondNorm_scaledSgdStep_sub {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) (η : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    precondNorm P (scaledSgdStep x η P g - x) = |η| * precondDualNorm P g := by
  rw [scaledSgdStep_sub_eq, precondNorm_neg, precondNorm_smul, precondNorm_toLp_inv_mulVec hP]

/-- Squared preconditioned primal norm of the Scaled SGD displacement:
`precondNorm P (scaledSgdStep x η P g - x) ^ 2 = η ^ 2 * precondDualNorm P g ^ 2` for
positive-definite `P`. -/
theorem sq_precondNorm_scaledSgdStep_sub {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) (η : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    precondNorm P (scaledSgdStep x η P g - x) ^ 2 = η ^ 2 * precondDualNorm P g ^ 2 := by
  rw [precondNorm_scaledSgdStep_sub hP, mul_pow, sq_abs]

/-- **Momentum preconditioner update** $P_{t+1} = \beta P + (1 - \beta) d$ combining the previous
preconditioner `P` and curvature estimate `d` with momentum parameter `β`. -/
noncomputable def momentumPrecondStep (β : ℝ) (P d : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  β • P + (1 - β) • d

theorem momentumPrecondStep_def (β : ℝ) (P d : Matrix (Fin n) (Fin n) ℝ) :
    momentumPrecondStep β P d = β • P + (1 - β) • d := rfl

@[simp, grind =]
theorem momentumPrecondStep_apply (β : ℝ) (P d : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    momentumPrecondStep β P d i j = β * P i j + (1 - β) * d i j := by
  simp [momentumPrecondStep_def]

/-- Diagonal specialization of `momentumPrecondStep`. -/
theorem momentumPrecondStep_diagonal (β : ℝ) (p q : Fin n → ℝ) :
    momentumPrecondStep β (Matrix.diagonal p) (Matrix.diagonal q) =
      Matrix.diagonal fun i ↦ β * p i + (1 - β) * q i := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Symmetry preservation for `momentumPrecondStep`. -/
theorem isSymm_momentumPrecondStep (β : ℝ) {P d : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (hd : d.IsSymm) :
    (momentumPrecondStep β P d).IsSymm :=
  (hP.smul β).add (hd.smul (1 - β))

/-- Diagonal structure preservation for `momentumPrecondStep`. -/
theorem isDiag_momentumPrecondStep (β : ℝ) {P d : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsDiag) (hd : d.IsDiag) :
    (momentumPrecondStep β P d).IsDiag :=
  (hP.smul β).add (hd.smul (1 - β))

/-- Positive-semidefinite preservation for `momentumPrecondStep` when `β ∈ [0, 1]`. -/
theorem posSemidef_momentumPrecondStep {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {P d : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hd : d.PosSemidef) :
    (momentumPrecondStep β P d).PosSemidef :=
  (hP.smul hβ0).add (hd.smul (sub_nonneg.mpr hβ1))

/-- Positive definiteness of `momentumPrecondStep β P d` when `0 ≤ β < 1`, `P` is positive
semidefinite, and `d` is positive definite. -/
theorem posDef_momentumPrecondStep_of_lt_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {P d : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hd : d.PosDef) :
    (momentumPrecondStep β P d).PosDef :=
  Matrix.PosDef.posSemidef_add (hP.smul hβ0) (hd.smul (sub_pos.mpr hβ1))

/-- Positive definiteness of `momentumPrecondStep β P d` when `0 < β ≤ 1`, `P` is positive
definite, and `d` is positive semidefinite. -/
theorem posDef_momentumPrecondStep_of_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {P d : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hd : d.PosSemidef) :
    (momentumPrecondStep β P d).PosDef :=
  (hP.smul hβ0).add_posSemidef (hd.smul (sub_nonneg.mpr hβ1))

/-- Positive definiteness of `momentumPrecondStep β P d` for any `β ∈ [0, 1]` when both `P` and
`d` are positive definite. -/
theorem posDef_momentumPrecondStep {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {P d : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hd : d.PosDef) :
    (momentumPrecondStep β P d).PosDef := by
  rcases eq_or_lt_of_le hβ0 with rfl | hpos
  · exact posDef_momentumPrecondStep_of_lt_one le_rfl zero_lt_one hP.posSemidef hd
  · exact posDef_momentumPrecondStep_of_pos hpos hβ1 hP hd.posSemidef

end ScaledSgdAndMomentum

/-! ### Coordinate Hessian Matrix and Diagonal Hessian Operator -/

section Hessian

variable {n : ℕ}

/-- The coordinate **Hessian matrix** $\nabla^2 f(x)$ of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`,
with entries $(\nabla^2 f(x))_{ij} = D^2 f(x)[e_i, e_j]$. -/
noncomputable def hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

theorem hessianMatrix_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x = Matrix.of fun i j ↦
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := rfl

@[simp, grind =]
theorem hessianMatrix_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    hessianMatrix f x i j =
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := rfl

/-- The **diagonal Hessian matrix** $\mathrm{diag}(\nabla^2 f(x))$ extracting the main diagonal of
`hessianMatrix f x`. -/
noncomputable def hessianDiag (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ hessianMatrix f x i i

theorem hessianDiag_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianDiag f x = Matrix.diagonal fun i ↦ hessianMatrix f x i i := rfl

@[simp]
theorem hessianDiag_apply_self (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    hessianDiag f x i i = hessianMatrix f x i i :=
  Matrix.diagonal_apply_eq _ i

/-- `hessianDiag f x` is a diagonal matrix. -/
theorem isDiag_hessianDiag (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (hessianDiag f x).IsDiag :=
  Matrix.isDiag_diagonal _

/-- `hessianDiag f x` is symmetric. -/
theorem isSymm_hessianDiag (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (hessianDiag f x).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Schwarz symmetry of `hessianMatrix f x` when `f` is $C^2$ at `x`. -/
theorem isSymm_hessianMatrix {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [hessianMatrix_apply, hessianMatrix_apply]
  have hswap : (![EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single i 1] :
      Fin 2 → EuclideanSpace ℝ (Fin n)) =
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] ∘ Equiv.swap 0 1 := by
    ext k
    fin_cases k <;> rfl
  rw [hswap]
  exact iteratedFDeriv_perm_eq hf (Equiv.swap 0 1) _

/-- The quadratic form `precondQuad (hessianMatrix f x) h` coincides with the second-order
directional derivative `iteratedDirectionalDeriv f 2 x h`. -/
theorem precondQuad_hessianMatrix_eq_iteratedDirectionalDeriv
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x h : EuclideanSpace ℝ (Fin n)) :
    precondQuad (hessianMatrix f x) h = iteratedDirectionalDeriv f 2 x h := by
  rw [iteratedDirectionalDeriv_euclideanSpace_eq_sum, precondQuad_def]
  simp only [Matrix.mulVec, dotProduct, hessianMatrix_apply, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun idx ↦ (idx 0, idx 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun idx ↦ by ext r; fin_cases r <;> rfl }
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  rw [iteratedPartialDeriv_def, Fin.prod_univ_two]
  have hfn : (fun r : Fin 2 ↦ EuclideanSpace.single (e p r) (1 : ℝ)) =
      ![EuclideanSpace.single p.1 1, EuclideanSpace.single p.2 1] := by
    ext r
    fin_cases r <;> rfl
  rw [hfn]
  have hp0 : e p 0 = p.1 := rfl
  have hp1 : e p 1 = p.2 := rfl
  rw [hp0, hp1]
  ring

/-- Second-order Taylor polynomial expansion on `EuclideanSpace ℝ (Fin n)` in terms of `gradient`
and `hessianMatrix`. -/
theorem highOrderTaylorPoly_two_eq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    highOrderTaylorPoly f 2 x y =
      f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2) * precondQuad (hessianMatrix f x) (y - x) := by
  rw [highOrderTaylorPoly_succ, highOrderTaylorPoly_succ, highOrderTaylorPoly_zero,
    iteratedDirectionalDeriv_one, ← precondQuad_hessianMatrix_eq_iteratedDirectionalDeriv]
  have hgrad : fderiv ℝ f x (y - x) = ⟪gradient f x, y - x⟫_ℝ := by
    rw [← toDual_gradient (𝕜 := ℝ) (f := f) (x := x), toDual_apply_apply]
  rw [hgrad]
  norm_num [Nat.factorial]

end Hessian

/-! ### Diagonal Extrema and Preconditioner Curvature Ratios -/

section CurvatureRatios

variable {n : ℕ} [NeZero n]

/-- Largest diagonal entry $\max_i M_{ii}$ of `M : Matrix (Fin n) (Fin n) ℝ` (`n ≠ 0`). -/
def diagMax (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i

theorem diagMax_def (M : Matrix (Fin n) (Fin n) ℝ) :
    diagMax M = Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i := rfl

/-- Every diagonal entry `M i i` is bounded above by `diagMax M`. -/
theorem le_diagMax (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : M i i ≤ diagMax M :=
  Finset.le_sup' (fun j ↦ M j j) (Finset.mem_univ i)

theorem diagMax_le_iff {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} :
    diagMax M ≤ c ↔ ∀ i, M i i ≤ c := by simp [diagMax_def]

/-- Attainment of `diagMax M` at some coordinate `i : Fin n`. -/
theorem exists_eq_diagMax (M : Matrix (Fin n) (Fin n) ℝ) : ∃ i : Fin n, M i i = diagMax M := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ M j j)
  exact ⟨i, hi.symm⟩

/-- Smallest diagonal entry $\min_i M_{ii}$ of `M : Matrix (Fin n) (Fin n) ℝ` (`n ≠ 0`). -/
def diagMin (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ M i i

theorem diagMin_def (M : Matrix (Fin n) (Fin n) ℝ) :
    diagMin M = Finset.univ.inf' Finset.univ_nonempty fun i ↦ M i i := rfl

/-- `diagMin M` is a lower bound on every diagonal entry `M i i`. -/
theorem diagMin_le (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : diagMin M ≤ M i i :=
  Finset.inf'_le (fun j ↦ M j j) (Finset.mem_univ i)

theorem le_diagMin_iff {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} :
    c ≤ diagMin M ↔ ∀ i, c ≤ M i i := by simp [diagMin_def]

/-- Attainment of `diagMin M` at some coordinate `i : Fin n`. -/
theorem exists_eq_diagMin (M : Matrix (Fin n) (Fin n) ℝ) : ∃ i : Fin n, M i i = diagMin M := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ M j j)
  exact ⟨i, hi.symm⟩

/-- For `n ≠ 0`, `diagMin M ≤ diagMax M`. -/
theorem diagMin_le_diagMax (M : Matrix (Fin n) (Fin n) ℝ) : diagMin M ≤ diagMax M :=
  (diagMin_le M 0).trans (le_diagMax M 0)

/-- Strict positivity of `diagMin M` when all diagonal entries of `M` are strictly positive. -/
theorem diagMin_pos {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i, 0 < M i i) : 0 < diagMin M := by
  obtain ⟨i, hi⟩ := exists_eq_diagMin M
  exact hi ▸ hM i

/-- Strict positivity of `diagMax M` when all diagonal entries of `M` are strictly positive. -/
theorem diagMax_pos {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i, 0 < M i i) : 0 < diagMax M :=
  (diagMin_pos hM).trans_le (diagMin_le_diagMax M)

/-- Upper preconditioner curvature ratio
$\kappa_t = \max\left(\frac{\max_i [P_{t-1}]_{ii}}{\min_i [d_t]_{ii}} - 1, 0\right)$. -/
noncomputable def precondKappa (Pprev d : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  max (diagMax Pprev / diagMin d - 1) 0

theorem precondKappa_def (Pprev d : Matrix (Fin n) (Fin n) ℝ) :
    precondKappa Pprev d = max (diagMax Pprev / diagMin d - 1) 0 := rfl

@[simp]
theorem precondKappa_nonneg (Pprev d : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ precondKappa Pprev d :=
  le_max_right _ _

/-- Lower bound `diagMax Pprev / diagMin d - 1 ≤ precondKappa Pprev d`. -/
theorem div_sub_one_le_precondKappa (Pprev d : Matrix (Fin n) (Fin n) ℝ) :
    diagMax Pprev / diagMin d - 1 ≤ precondKappa Pprev d :=
  le_max_left _ _

/-- Lower preconditioner curvature ratio
$\chi_t = \max\left(1 - \frac{\min_i [P_{t-1}]_{ii}}{\max_i [d_t]_{ii}}, 0\right)$. -/
noncomputable def precondChi (Pprev d : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  max (1 - diagMin Pprev / diagMax d) 0

theorem precondChi_def (Pprev d : Matrix (Fin n) (Fin n) ℝ) :
    precondChi Pprev d = max (1 - diagMin Pprev / diagMax d) 0 := rfl

@[simp]
theorem precondChi_nonneg (Pprev d : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ precondChi Pprev d :=
  le_max_right _ _

/-- Lower bound `1 - diagMin Pprev / diagMax d ≤ precondChi Pprev d`. -/
theorem one_sub_div_le_precondChi (Pprev d : Matrix (Fin n) (Fin n) ℝ) :
    1 - diagMin Pprev / diagMax d ≤ precondChi Pprev d :=
  le_max_left _ _

/-- Strict upper bound `precondChi Pprev d < 1` whenever both `Pprev` and `d` have strictly
positive diagonal entries. -/
theorem precondChi_lt_one {Pprev d : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i, 0 < Pprev i i) (hd : ∀ i, 0 < d i i) :
    precondChi Pprev d < 1 := by
  rw [precondChi_def, max_lt_iff]
  exact ⟨sub_lt_self 1 (div_pos (diagMin_pos hP) (diagMax_pos hd)), zero_lt_one⟩

end CurvatureRatios

/-! ### Finite-Sum Objective and Harmonic Average of Local Smoothness Constants -/

section FiniteSumAndHarmonic

/-- Empirical **finite-sum objective** $f(x) = \frac{1}{m} \sum_{i=1}^m f_i(x)$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def finiteSumObj {m n : ℕ}
    (f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, f_comp i x

theorem finiteSumObj_def {m n : ℕ}
    (f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    finiteSumObj f_comp x = (1 / (m : ℝ)) * ∑ i : Fin m, f_comp i x := rfl

/-- Gradient of `finiteSumObj f_comp` at a point `x` where every component `f_comp i` is
differentiable: $\nabla f(x) = \frac{1}{m} \sum_{i=1}^m \nabla f_i(x)$. -/
theorem gradient_finiteSumObj {m n : ℕ}
    {f_comp : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i, DifferentiableAt ℝ (f_comp i) x) :
    gradient (finiteSumObj f_comp) x = (1 / (m : ℝ)) • ∑ i : Fin m, gradient (f_comp i) x := by
  apply (toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin m, f_comp i y)
      (∑ i : Fin m, fderiv ℝ (f_comp i) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hf i).hasFDerivAt
  have hfd : HasFDerivAt (finiteSumObj f_comp)
      ((1 / (m : ℝ)) • ∑ i : Fin m, fderiv ℝ (f_comp i) x) x :=
    hsum.fun_const_smul (1 / (m : ℝ))
  rw [toDual_gradient, hfd.fderiv, map_smulₛₗ, starRingEnd_apply, star_trivial, map_sum]
  simp only [toDual_gradient]

/-- **Harmonic average** $\overline{L} = \frac{T}{\sum_{t=1}^T (1 / L_t)}$ of a sequence
`L : Fin T → ℝ` of local Lipschitz smoothness constants. -/
noncomputable def harmonicAvg {T : ℕ} (L : Fin T → ℝ) : ℝ :=
  (T : ℝ) / ∑ t : Fin T, (1 / L t)

theorem harmonicAvg_def {T : ℕ} (L : Fin T → ℝ) :
    harmonicAvg L = (T : ℝ) / ∑ t : Fin T, (1 / L t) := rfl

/-- Strict positivity of `harmonicAvg L` when `T ≠ 0` and `0 < L t` for all `t`. -/
theorem harmonicAvg_pos {T : ℕ} [NeZero T] {L : Fin T → ℝ} (hL : ∀ t, 0 < L t) :
    0 < harmonicAvg L :=
  div_pos (Nat.cast_pos.mpr (NeZero.pos T))
    (Finset.sum_pos (fun t _ ↦ one_div_pos.mpr (hL t)) Finset.univ_nonempty)

/-- Identity expressing `1 / ∑ t, (1 / L t)` as `harmonicAvg L / T` when `T ≠ 0`. -/
theorem one_div_sum_one_div_eq_harmonicAvg_div {T : ℕ} [NeZero T] (L : Fin T → ℝ) :
    1 / (∑ t : Fin T, (1 / L t)) = harmonicAvg L / (T : ℝ) := by
  have hT : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  rw [harmonicAvg_def, div_right_comm, div_self hT]

/-- On a nonempty horizon `T ≠ 0`, the harmonic average of a nonzero constant `c` equals `c`. -/
theorem harmonicAvg_const {T : ℕ} [NeZero T] {c : ℝ} (hc : c ≠ 0) :
    harmonicAvg (fun _ : Fin T ↦ c) = c := by
  have hT : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  rw [harmonicAvg_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hT, hc]

/-- Lower bound `min_t L_t ≤ harmonicAvg L` for positive `L : Fin T → ℝ` (`T ≠ 0`). -/
theorem inf_le_harmonicAvg {T : ℕ} [NeZero T] {L : Fin T → ℝ} (hL : ∀ t, 0 < L t) :
    Finset.univ.inf' Finset.univ_nonempty L ≤ harmonicAvg L := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty L
  obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty L
  have hm_pos : 0 < m := by
    change 0 < Finset.univ.inf' Finset.univ_nonempty L
    rw [ht₀]
    exact hL t₀
  have hsum_pos : 0 < ∑ t : Fin T, (1 / L t) :=
    Finset.sum_pos (fun t _ ↦ one_div_pos.mpr (hL t)) Finset.univ_nonempty
  rw [harmonicAvg_def, le_div_iff₀ hsum_pos]
  have hsum_le : ∑ t : Fin T, (1 / L t) ≤ ∑ _ : Fin T, (1 / m) :=
    Finset.sum_le_sum fun t _ ↦
      one_div_le_one_div_of_le hm_pos (Finset.inf'_le L (Finset.mem_univ t))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  calc m * ∑ t : Fin T, (1 / L t)
      ≤ m * ((T : ℝ) * (1 / m)) := mul_le_mul_of_nonneg_left hsum_le hm_pos.le
    _ = (T : ℝ) := by field_simp [hm_pos.ne']

/-- **Minimum-domination** of the harmonic average: for positive `L : Fin T → ℝ` (`T ≠ 0`),
`harmonicAvg L ≤ T * min_t L_t`. -/
theorem harmonicAvg_le_card_mul_inf {T : ℕ} [NeZero T] {L : Fin T → ℝ} (hL : ∀ t, 0 < L t) :
    harmonicAvg L ≤ (T : ℝ) * Finset.univ.inf' Finset.univ_nonempty L := by
  obtain ⟨t₀, ht₀_mem, ht₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty L
  have hsingle : 1 / L t₀ ≤ ∑ t : Fin T, (1 / L t) :=
    Finset.single_le_sum (fun t _ ↦ one_div_nonneg.mpr (hL t).le) ht₀_mem
  rw [harmonicAvg_def, ht₀]
  calc (T : ℝ) / ∑ t : Fin T, (1 / L t)
      ≤ (T : ℝ) / (1 / L t₀) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg T) (one_div_pos.mpr (hL t₀)) hsingle
    _ = (T : ℝ) * L t₀ := by rw [div_div_eq_mul_div, div_one]

/-- **Harmonic–arithmetic mean inequality**: for positive `L : Fin T → ℝ` (`T ≠ 0`),
`harmonicAvg L ≤ (1 / T) * ∑ t, L t`. -/
theorem harmonicAvg_le_arithMean {T : ℕ} [NeZero T] {L : Fin T → ℝ} (hL : ∀ t, 0 < L t) :
    harmonicAvg L ≤ (1 / (T : ℝ)) * ∑ t : Fin T, L t := by
  let u : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 fun t ↦ √(L t)
  let v : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 fun t ↦ 1 / √(L t)
  have hu_sq : ‖u‖ ^ 2 = ∑ t : Fin T, L t := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (hL t).le
  have hv_sq : ‖v‖ ^ 2 = ∑ t : Fin T, (1 / L t) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change (1 / √(L t)) ^ 2 = 1 / L t
    rw [div_pow, one_pow, Real.sq_sqrt (hL t).le]
  have huv : ⟪u, v⟫_ℝ = (T : ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [u, v, dotProduct]
    have h1 : ∀ t : Fin T, 1 / √(L t) * √(L t) = 1 := fun t ↦
      one_div_mul_cancel (Real.sqrt_pos.mpr (hL t)).ne'
    simp_rw [h1]
    simp
  have hcs : (T : ℝ) ≤ ‖u‖ * ‖v‖ := huv ▸ real_inner_le_norm u v
  have hsq : (T : ℝ) ^ 2 ≤ (∑ t : Fin T, L t) * ∑ t : Fin T, (1 / L t) := by
    calc (T : ℝ) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg T) hcs 2
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
      _ = (∑ t : Fin T, L t) * ∑ t : Fin T, (1 / L t) := by rw [hu_sq, hv_sq]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hsum_pos : 0 < ∑ t : Fin T, (1 / L t) :=
    Finset.sum_pos (fun t _ ↦ one_div_pos.mpr (hL t)) Finset.univ_nonempty
  rw [harmonicAvg_def, div_le_iff₀ hsum_pos]
  calc (T : ℝ) = (1 / (T : ℝ)) * (T : ℝ) ^ 2 := by field_simp [hT_pos.ne']
    _ ≤ (1 / (T : ℝ)) * ((∑ t : Fin T, L t) * ∑ t : Fin T, (1 / L t)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (1 / (T : ℝ)) * (∑ t : Fin T, L t) * ∑ t : Fin T, (1 / L t) := (mul_assoc _ _ _).symm

end FiniteSumAndHarmonic

end Papers.arxiv_2210_11869
