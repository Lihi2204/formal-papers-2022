module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jörg Liesen, Petr Tichý, "On
   the Forsythe conjecture", arXiv:2209.14579, https://arxiv.org/abs/2209.14579, DOI:
   https://doi.org/10.1007/s10543-023-00991-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14579.ArnoldiCrossIteration
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Orthogonal $\mathrm{ACI}(1)$ Rayleigh Quotients and Limit Identities

Formalization of the general orthogonal $\mathrm{ACI}(1)$ identities from Section 4.3
(, lines 624–658 of `arXiv:2209.14579v1`):

- Rayleigh quotients $\alpha_k = v_k^T A v_k$ and $\beta_k = w_k^T A w_k = w_k^T A^T w_k$
  (`\eqref{eqn:ACI1a}`–`\eqref{eqn:ACI1b}`).
- Residual norm identities $\|\widetilde{w}_k\|^2 = 1 - \alpha_k^2$ (`\eqref{eqn:norw}`) and
  $\|\widetilde{v}_{k+1}\|^2 = 1 - \beta_k^2$ (`\eqref{eqn:norv}`).
- Open-interval bounds $\alpha_k, \beta_k \in (-1, 1)$, interlacing
  $|\alpha_{k+1}| \le |\beta_k| \le |\alpha_k|$ (`\eqref{eqn:betalpha}`), and convergence
  $\alpha_k \to \alpha$, $\beta_k \to \beta$ with $|\alpha| = |\beta| < 1$
  (`\eqref{eqn:alpha-lim}`).
- Fixed-point equation $(1 - \alpha^2) v_* = (A^T - \alpha I)(A - \alpha I) v_*$ for limit
  vectors $v_* \in \Sigma_*^A$ and unitary/isometric equivariance of $\mathrm{ACI}(1)$.

All proofs run under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_14579.orthAlpha`, `Papers.arxiv_2209_14579.orthBeta`: Rayleigh
  quotients $\alpha_k$ and $\beta_k$ for orthogonal $\mathrm{ACI}(1)$.
- `Papers.arxiv_2209_14579.norm_aciWTilde_one_sq`,
  `Papers.arxiv_2209_14579.norm_aciVTilde_one_succ_sq`: residual norm formulas
  $1 - \alpha_k^2$ and $1 - \beta_k^2$.
- `Papers.arxiv_2209_14579.orthAlpha_mem_Ioo`, `Papers.arxiv_2209_14579.orthBeta_mem_Ioo`,
  `Papers.arxiv_2209_14579.abs_orthBeta_le_abs_orthAlpha`,
  `Papers.arxiv_2209_14579.abs_orthAlpha_succ_le_abs_orthBeta`,
  `Papers.arxiv_2209_14579.exists_tendsto_orthAlpha_orthBeta`: interval bounds, interlacing,
  and convergence of $(\alpha_k, \beta_k)$.

## Source correspondence

- `FabLieTic22_arXiv.tex` (`arXiv:2209.14579v1`), Section 4.3
  (, lines 624–658):
  - `\eqref{eqn:ACI1a}`–`\eqref{eqn:ACI1b}`: `orthAlpha`, `orthBeta`, `orthBeta_eq_inner_transpose`.
  - `\eqref{eqn:norw}`–`\eqref{eqn:norv}`: `norm_aciWTilde_one_sq`, `norm_aciVTilde_one_succ_sq`.
  - `\eqref{eqn:betalpha}`–`\eqref{eqn:alpha-lim}`: `orthAlpha_mem_Ioo`, `orthBeta_mem_Ioo`,
    `abs_orthBeta_le_abs_orthAlpha`, `abs_orthAlpha_succ_le_abs_orthBeta`,
    `exists_tendsto_orthAlpha_orthBeta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_14579

open Polynomial Matrix Filter
open scoped InnerProductSpace Topology

section OrthogonalACIIdentities

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- If $d(A, v_0) \ge 2$, then the minimal polynomial of $A$ has degree strictly greater
than $1$. -/
theorem one_lt_natDegree_minpoly_of_two_le_krylovGrade (A : Matrix I I ℝ)
    {v₀ : EuclideanSpace ℝ I}
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    1 < (minpoly ℝ A).natDegree := by
  have h1 := Module.End.krylovGrade_le_natDegree_minpoly
    (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀
  have hdvd : minpoly ℝ (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ∣
      minpoly ℝ A :=
    minpoly.dvd ℝ _ (by rw [Matrix.aeval_toEuclideanLin_eq, minpoly.aeval, map_zero])
  have h2 := Polynomial.natDegree_le_of_dvd hdvd
    (minpoly.monic (IsIntegral.of_finite ℝ A)).ne_zero
  omega

/-- Every iterate $v_k$ of $\mathrm{ACI}(1)$ has unit Euclidean norm. -/
theorem aciV_one_norm_eq_one (A : Matrix I I ℝ) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    ‖aciV A 1 v₀ k‖ = 1 := by
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hwd := aci_wellDefined A le_rfl hsd hv₀_norm hv₀_grade
  cases k with | zero => simpa using hv₀_norm | succ k => exact hwd.2.2.2.2.1 k

private lemma orthogonal_transpose_mem {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) : Aᵀ ∈ Matrix.orthogonalGroup I ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hA ⊢; exact mul_eq_one_comm.mp hA

private lemma transpose_toEuclideanLin_eq_adjoint (A : Matrix I I ℝ) :
    Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
  have hconj : A.conjTranspose = Aᵀ := by ext i j; simp
  rw [← hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- An orthogonal matrix induces an isometry on `EuclideanSpace ℝ I`. -/
theorem norm_toEuclideanLin_of_orthogonal {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) (x : EuclideanSpace ℝ I) :
    ‖A.toEuclideanLin x‖ = ‖x‖ := by
  have hATA : Aᵀ * A = 1 := by
    have h := orthogonal_transpose_mem hA; rw [Matrix.mem_orthogonalGroup_iff] at h; exact h
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫_ℝ = ⟪x, x⟫_ℝ
    rw [← LinearMap.adjoint_inner_left, ← transpose_toEuclideanLin_eq_adjoint]
    have hcomp : Aᵀ.toEuclideanLin (A.toEuclideanLin x) = (Aᵀ * A).toEuclideanLin x := by
      simp [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    rw [hcomp, hATA, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pythagoras identity $\|A u - \langle u, A u\rangle u\|^2 = 1 - \langle u, A u\rangle^2$ for
orthogonal $A$ and unit vector $u$. -/
theorem rayleigh_residual_norm_sq {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) {u : EuclideanSpace ℝ I} (hu : ‖u‖ = 1) :
    ‖A.toEuclideanLin u - ⟪u, A.toEuclideanLin u⟫_ℝ • u‖ ^ 2 =
      1 - ⟪u, A.toEuclideanLin u⟫_ℝ ^ 2 := by
  rw [norm_sub_sq_real, norm_toEuclideanLin_of_orthogonal hA u, hu, norm_smul,
    Real.norm_eq_abs, hu, mul_one, inner_smul_right, real_inner_comm, sq_abs]; ring

/-- The $k$-th Rayleigh quotient $\alpha_k = v_k^T A v_k$ in orthogonal $\mathrm{ACI}(1)$. -/
@[expose] noncomputable def orthAlpha (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  ⟪aciV A 1 v₀ k, A.toEuclideanLin (aciV A 1 v₀ k)⟫_ℝ

/-- Definitional expansion of `orthAlpha`. -/
theorem orthAlpha_def (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    orthAlpha A v₀ k = ⟪aciV A 1 v₀ k, A.toEuclideanLin (aciV A 1 v₀ k)⟫_ℝ := rfl

/-- The $k$-th Rayleigh quotient $\beta_k = w_k^T A w_k$ in orthogonal $\mathrm{ACI}(1)$. -/
@[expose] noncomputable def orthBeta (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  ⟪aciW A 1 v₀ k, A.toEuclideanLin (aciW A 1 v₀ k)⟫_ℝ

/-- Definitional expansion of `orthBeta`. -/
theorem orthBeta_def (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    orthBeta A v₀ k = ⟪aciW A 1 v₀ k, A.toEuclideanLin (aciW A 1 v₀ k)⟫_ℝ := rfl

/-- Transpose symmetry of the Rayleigh quotient $\beta_k = w_k^T A^T w_k = w_k^T A w_k$. -/
theorem orthBeta_eq_inner_transpose (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    orthBeta A v₀ k = ⟪aciW A 1 v₀ k, Aᵀ.toEuclideanLin (aciW A 1 v₀ k)⟫_ℝ := by
  rw [orthBeta_def, transpose_toEuclideanLin_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_comm]

private lemma aciWTilde_one_eq (A : Matrix I I ℝ) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    aciWTilde A 1 v₀ k =
      A.toEuclideanLin (aciV A 1 v₀ k) - orthAlpha A v₀ k • aciV A 1 v₀ k := by
  have hvk_norm := aciV_one_norm_eq_one A hv₀_norm hv₀_grade k
  have hvk_ne : aciV A 1 v₀ k ≠ 0 := by intro h0; simp [h0] at hvk_norm
  rw [aciWTilde_def, A.arnoldiProj_one_eq_sub_rayleigh hvk_ne, real_inner_self_eq_norm_sq,
    hvk_norm, one_pow, div_one, orthAlpha_def]

private lemma aciVTilde_one_succ_eq (A : Matrix I I ℝ) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    aciVTilde A 1 v₀ (k + 1) =
      Aᵀ.toEuclideanLin (aciW A 1 v₀ k) - orthBeta A v₀ k • aciW A 1 v₀ k := by
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hwd := aci_wellDefined A le_rfl hsd hv₀_norm hv₀_grade
  have hwk_ne : aciW A 1 v₀ k ≠ 0 := by intro h0; have := hwd.2.1 k; simp [h0] at this
  rw [aciVTilde_succ, Aᵀ.arnoldiProj_one_eq_sub_rayleigh hwk_ne, real_inner_self_eq_norm_sq,
    hwd.2.1 k, one_pow, div_one, orthBeta_eq_inner_transpose]

/-- Expansion of $(A^T - \beta I)(A - \alpha I) v$. -/
theorem matrix_step_toEuclideanLin (A : Matrix I I ℝ) (α β : ℝ)
    (v : EuclideanSpace ℝ I) :
    (((Aᵀ - β • 1) * (A - α • 1)).toEuclideanLin v) =
      Aᵀ.toEuclideanLin (A.toEuclideanLin v) - α • Aᵀ.toEuclideanLin v -
        β • (A.toEuclideanLin v - α • v) := by
  ext i
  simp [toEuclideanLin, toLpLin_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.mulVec_mulVec]; ring

/-- Matrix formula $v_{k+1} = (\|\widetilde{w}_k\|\|\widetilde{v}_{k+1}\|)^{-1}
(A^T - \beta_k I)(A - \alpha_k I) v_k$ for one full $\mathrm{ACI}(1)$ cycle. -/
theorem aciV_one_succ_eq_matrix (A : Matrix I I ℝ) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    aciV A 1 v₀ (k + 1) =
      (‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖)⁻¹ •
        (((Aᵀ - orthBeta A v₀ k • 1) * (A - orthAlpha A v₀ k • 1)).toEuclideanLin
          (aciV A 1 v₀ k)) := by
  rw [aciV_succ, aciVTilde_one_succ_eq A hv₀_norm hv₀_grade k, aciW_def,
    aciWTilde_one_eq A hv₀_norm hv₀_grade k, matrix_step_toEuclideanLin]
  simp only [map_sub, map_smul, smul_sub, smul_smul, _root_.mul_inv_rev]; ring_nf

/-- Residual norm identity $\|\widetilde{w}_k\|^2 = 1 - \alpha_k^2$ (`\eqref{eqn:norw}`). -/
theorem norm_aciWTilde_one_sq {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    ‖aciWTilde A 1 v₀ k‖ ^ 2 = 1 - orthAlpha A v₀ k ^ 2 := by
  rw [aciWTilde_one_eq A hv₀_norm hv₀_grade k, orthAlpha_def]
  exact rayleigh_residual_norm_sq hA (aciV_one_norm_eq_one A hv₀_norm hv₀_grade k)

/-- Residual norm identity $\|\widetilde{v}_{k+1}\|^2 = 1 - \beta_k^2$ (`\eqref{eqn:norv}`). -/
theorem norm_aciVTilde_one_succ_sq {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    ‖aciVTilde A 1 v₀ (k + 1)‖ ^ 2 = 1 - orthBeta A v₀ k ^ 2 := by
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hwd := aci_wellDefined A le_rfl hsd hv₀_norm hv₀_grade
  rw [aciVTilde_one_succ_eq A hv₀_norm hv₀_grade k, orthBeta_eq_inner_transpose]
  exact rayleigh_residual_norm_sq (orthogonal_transpose_mem hA) (hwd.2.1 k)

/-- Strict open-interval bound $\alpha_k \in (-1, 1)$ for orthogonal $\mathrm{ACI}(1)$. -/
theorem orthAlpha_mem_Ioo {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    orthAlpha A v₀ k ∈ Set.Ioo (-1) 1 := by
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hwd := aci_wellDefined A le_rfl hsd hv₀_norm hv₀_grade
  have hpos : 0 < ‖aciWTilde A 1 v₀ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hwd.1 k))
  rw [norm_aciWTilde_one_sq hA hv₀_norm hv₀_grade k] at hpos
  exact ⟨by nlinarith only [hpos], by nlinarith only [hpos]⟩

/-- Strict open-interval bound $\beta_k \in (-1, 1)$ for orthogonal $\mathrm{ACI}(1)$. -/
theorem orthBeta_mem_Ioo {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    orthBeta A v₀ k ∈ Set.Ioo (-1) 1 := by
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hwd := aci_wellDefined A le_rfl hsd hv₀_norm hv₀_grade
  have hpos : 0 < ‖aciVTilde A 1 v₀ (k + 1)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (hwd.2.2.2.1 k))
  rw [norm_aciVTilde_one_succ_sq hA hv₀_norm hv₀_grade k] at hpos
  exact ⟨by nlinarith only [hpos], by nlinarith only [hpos]⟩

/-- Monotone bound $|\beta_k| \le |\alpha_k|$ (`\eqref{eqn:betalpha}`). -/
theorem abs_orthBeta_le_abs_orthAlpha {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    |orthBeta A v₀ k| ≤ |orthAlpha A v₀ k| := by
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hint := (aci_monotone_interlace A le_rfl hsd hv₀_norm hv₀_grade).1 k
  have hsq : ‖aciWTilde A 1 v₀ k‖ ^ 2 ≤ ‖aciVTilde A 1 v₀ (k + 1)‖ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  rw [norm_aciWTilde_one_sq hA hv₀_norm hv₀_grade k,
    norm_aciVTilde_one_succ_sq hA hv₀_norm hv₀_grade k] at hsq
  exact sq_le_sq.mp (by linarith only [hsq])

/-- Interlacing bound $|\alpha_{k+1}| \le |\beta_k|$ for orthogonal $\mathrm{ACI}(1)$. -/
theorem abs_orthAlpha_succ_le_abs_orthBeta {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    |orthAlpha A v₀ (k + 1)| ≤ |orthBeta A v₀ k| := by
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hint := (aci_monotone_interlace A le_rfl hsd hv₀_norm hv₀_grade).2.1 k
  have hsq : ‖aciVTilde A 1 v₀ (k + 1)‖ ^ 2 ≤ ‖aciWTilde A 1 v₀ (k + 1)‖ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  rw [norm_aciVTilde_one_succ_sq hA hv₀_norm hv₀_grade k,
    norm_aciWTilde_one_sq hA hv₀_norm hv₀_grade (k + 1)] at hsq
  exact sq_le_sq.mp (by linarith only [hsq])

private lemma rayleigh_diff_le_two_norm_sub {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) {x y : EuclideanSpace ℝ I}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |⟪y, A.toEuclideanLin y⟫_ℝ - ⟪x, A.toEuclideanLin x⟫_ℝ| ≤ 2 * ‖y - x‖ := by
  have hsplit : ⟪y, A.toEuclideanLin y⟫_ℝ - ⟪x, A.toEuclideanLin x⟫_ℝ =
      ⟪y - x, A.toEuclideanLin y⟫_ℝ + ⟪x, A.toEuclideanLin (y - x)⟫_ℝ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  rw [hsplit]
  calc |⟪y - x, A.toEuclideanLin y⟫_ℝ + ⟪x, A.toEuclideanLin (y - x)⟫_ℝ|
    _ ≤ |⟪y - x, A.toEuclideanLin y⟫_ℝ| + |⟪x, A.toEuclideanLin (y - x)⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖y - x‖ * ‖A.toEuclideanLin y‖ + ‖x‖ * ‖A.toEuclideanLin (y - x)‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ = 2 * ‖y - x‖ := by
        rw [norm_toEuclideanLin_of_orthogonal hA y,
          norm_toEuclideanLin_of_orthogonal hA (y - x), hy, hx]; ring

private lemma tendsto_of_tendsto_abs_of_tendsto_diff {f : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (habs : Filter.Tendsto (fun k ↦ |f k|) Filter.atTop (𝓝 γ))
    (hdiff : Filter.Tendsto (fun k ↦ |f (k + 1) - f k|) Filter.atTop (𝓝 0)) :
    ∃ L : ℝ, |L| = γ ∧ Filter.Tendsto f Filter.atTop (𝓝 L) := by
  rcases Metric.tendsto_atTop.mp habs (γ / 2) (half_pos hγ) with ⟨K₁, hK₁⟩
  rcases Metric.tendsto_atTop.mp hdiff γ hγ with ⟨K₂, hK₂⟩
  let K := max K₁ K₂
  have hgt : ∀ k ≥ K, γ / 2 < |f k| := fun k hk ↦ by
    have h := hK₁ k (le_trans (le_max_left _ _) hk)
    rw [Real.dist_eq, abs_lt] at h; linarith only [h.1]
  have hstep : ∀ k ≥ K, |f (k + 1) - f k| < γ := fun k hk ↦ by
    simpa [Real.dist_eq, abs_abs] using hK₂ k (le_trans (le_max_right _ _) hk)
  have hsame : ∀ k ≥ K, (0 < f k ↔ 0 < f (k + 1)) := fun k hk ↦ by
    have ha := hgt k hk; have hb := hgt (k + 1) (by omega); have hd := hstep k hk
    rw [abs_lt] at hd
    refine ⟨fun hpos ↦ ?_, fun hpos ↦ ?_⟩
    · by_contra hle; push Not at hle
      rw [abs_of_pos hpos] at ha; rw [abs_of_nonpos hle] at hb; linarith only [ha, hb, hd.1]
    · by_contra hle; push Not at hle
      rw [abs_of_nonpos hle] at ha; rw [abs_of_pos hpos] at hb; linarith only [ha, hb, hd.2]
  have hall : ∀ m : ℕ, (0 < f K ↔ 0 < f (K + m)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => exact ih.trans (by simpa [Nat.add_assoc] using hsame (K + m) (by omega))
  by_cases hK_pos : 0 < f K
  · refine ⟨γ, abs_of_pos hγ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    rcases Metric.tendsto_atTop.mp habs ε hε with ⟨N, hN⟩
    refine ⟨max K N, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left _ _) hk)
    simpa [abs_of_pos ((hall m).mp hK_pos)] using hN (K + m) (le_trans (le_max_right _ _) hk)
  · push Not at hK_pos
    refine ⟨-γ, by simp [abs_of_pos hγ], Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    rcases Metric.tendsto_atTop.mp habs ε hε with ⟨N, hN⟩
    refine ⟨max K N, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left _ _) hk)
    have hk_neg : f (K + m) < 0 := by
      by_contra hge; push Not at hge
      have hpos : 0 < f (K + m) := lt_of_le_of_ne hge fun h0 ↦ by
        have hgtK := hgt (K + m) (by omega); rw [← h0, abs_zero] at hgtK; linarith only [hgtK, hγ]
      linarith only [hK_pos, (hall m).mpr hpos]
    have h := hN (K + m) (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, abs_of_neg hk_neg] at h
    have habs_eq : |-f (K + m) - γ| = |f (K + m) - -γ| := by
      rw [← abs_neg (-f (K + m) - γ)]; congr 1; ring
    rw [Real.dist_eq, ← habs_eq]; exact h

/-- Convergence of the orthogonal $\mathrm{ACI}(1)$ Rayleigh sequences
$\alpha_k \to \alpha \in (-1, 1)$ and $\beta_k \to \beta \in (-1, 1)$ with $|\alpha| = |\beta|$
(`\eqref{eqn:alpha-lim}`). -/
theorem exists_tendsto_orthAlpha_orthBeta {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    ∃ α ∈ Set.Ioo (-1 : ℝ) 1, ∃ β ∈ Set.Ioo (-1 : ℝ) 1,
      |α| = |β| ∧
      Filter.Tendsto (orthAlpha A v₀) Filter.atTop (𝓝 α) ∧
      Filter.Tendsto (orthBeta A v₀) Filter.atTop (𝓝 β) := by
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hwd := aci_wellDefined A le_rfl hsd hv₀_norm hv₀_grade
  have hanti : Antitone (fun k ↦ |orthAlpha A v₀ k|) :=
    antitone_nat_of_succ_le fun k ↦
      (abs_orthAlpha_succ_le_abs_orthBeta hA hv₀_norm hv₀_grade k).trans
        (abs_orthBeta_le_abs_orthAlpha hA hv₀_norm hv₀_grade k)
  have hbdd : BddBelow (Set.range fun k ↦ |orthAlpha A v₀ k|) :=
    ⟨0, fun _ ⟨k, heq⟩ ↦ heq ▸ abs_nonneg _⟩
  let γ := ⨅ k, |orthAlpha A v₀ k|
  have habs_α : Filter.Tendsto (fun k ↦ |orthAlpha A v₀ k|) Filter.atTop (𝓝 γ) :=
    tendsto_atTop_ciInf hanti hbdd
  have habs_β : Filter.Tendsto (fun k ↦ |orthBeta A v₀ k|) Filter.atTop (𝓝 γ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (habs_α.comp (Filter.tendsto_add_atTop_nat 1)) habs_α
      (abs_orthAlpha_succ_le_abs_orthBeta hA hv₀_norm hv₀_grade)
      (abs_orthBeta_le_abs_orthAlpha hA hv₀_norm hv₀_grade)
  have hγ_nonneg : 0 ≤ γ := le_ciInf fun k ↦ abs_nonneg _
  have hγ_lt_one : γ < 1 :=
    (ciInf_le hbdd 0).trans_lt (abs_lt.mpr (orthAlpha_mem_Ioo hA hv₀_norm hv₀_grade 0))
  rcases eq_or_lt_of_le hγ_nonneg with hγ0 | hγ_pos
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩, rfl,
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [hγ0, Real.norm_eq_abs] using habs_α),
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [hγ0, Real.norm_eq_abs] using habs_β)⟩
  · have hdiff_α : Filter.Tendsto (fun k ↦ |orthAlpha A v₀ (k + 1) - orthAlpha A v₀ k|)
        Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_norm_aciV_sub_succ A le_rfl hsd hv₀_norm hv₀_grade).const_mul 2)
        (fun _ ↦ abs_nonneg _) fun k ↦ rayleigh_diff_le_two_norm_sub hA
          (aciV_one_norm_eq_one A hv₀_norm hv₀_grade k) (hwd.2.2.2.2.1 k)
    have hdiff_β : Filter.Tendsto (fun k ↦ |orthBeta A v₀ (k + 1) - orthBeta A v₀ k|)
        Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_norm_aciW_sub_succ A le_rfl hsd hv₀_norm hv₀_grade).const_mul 2)
        (fun _ ↦ abs_nonneg _) fun k ↦
          rayleigh_diff_le_two_norm_sub hA (hwd.2.1 k) (hwd.2.1 (k + 1))
    rcases tendsto_of_tendsto_abs_of_tendsto_diff hγ_pos habs_α hdiff_α with ⟨α, hα_abs, hα_lim⟩
    rcases tendsto_of_tendsto_abs_of_tendsto_diff hγ_pos habs_β hdiff_β with ⟨β, hβ_abs, hβ_lim⟩
    exact ⟨α, Set.mem_Ioo.mpr (abs_lt.mp (hα_abs.trans_lt hγ_lt_one)),
      β, Set.mem_Ioo.mpr (abs_lt.mp (hβ_abs.trans_lt hγ_lt_one)),
      hα_abs.trans hβ_abs.symm, hα_lim, hβ_lim⟩

/-- Every limit point $v_* \in \Sigma_*^A$ satisfies $v_*^T A v_* = \alpha$ and its normalized
image $w_*$ satisfies $w_*^T A w_* = \beta$. -/
theorem orth_limit_pair_rayleigh {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) {v₀ v_star : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀)
    (hv_star : v_star ∈ aciLimitSet A 1 v₀)
    {α β : ℝ} (hα_Ioo : α ∈ Set.Ioo (-1) 1)
    (hα_lim : Filter.Tendsto (orthAlpha A v₀) Filter.atTop (𝓝 α))
    (hβ_lim : Filter.Tendsto (orthBeta A v₀) Filter.atTop (𝓝 β)) :
    ⟪v_star, A.toEuclideanLin v_star⟫_ℝ = α ∧
      ∃ w_star : EuclideanSpace ℝ I, ‖w_star‖ = 1 ∧
        w_star = ‖A.toEuclideanLin v_star - α • v_star‖⁻¹ •
          (A.toEuclideanLin v_star - α • v_star) ∧
        ⟪w_star, A.toEuclideanLin w_star⟫_ℝ = β := by
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hv_dom := aciLimitSet_subset_aciDomain A le_rfl hsd hv₀_norm hv₀_grade hv_star
  rw [mem_aciDomain_iff] at hv_dom; rw [mem_aciLimitSet_iff] at hv_star
  rcases hv_star.tendsto_subseq with ⟨φ, hφ_mono, hφ_lim⟩
  have hcont_ray : Continuous (fun v : EuclideanSpace ℝ I ↦ ⟪v, A.toEuclideanLin v⟫_ℝ) :=
    continuous_id.inner (LinearMap.continuous_of_finiteDimensional _)
  have hα_star : ⟪v_star, A.toEuclideanLin v_star⟫_ℝ = α :=
    tendsto_nhds_unique (hcont_ray.continuousAt.tendsto.comp hφ_lim)
      (hα_lim.comp hφ_mono.tendsto_atTop)
  let wt_star := A.toEuclideanLin v_star - α • v_star
  have hwt_sq : ‖wt_star‖ ^ 2 = 1 - α ^ 2 := by
    change ‖A.toEuclideanLin v_star - α • v_star‖ ^ 2 = 1 - α ^ 2
    rw [← hα_star]; exact rayleigh_residual_norm_sq hA hv_dom.1
  have h1a2 : 0 < 1 - α ^ 2 := by nlinarith only [hα_Ioo.1, hα_Ioo.2]
  have hwt_pos : 0 < ‖wt_star‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖wt_star‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hwt_sq; linarith only [hwt_sq, h1a2]
  let w_star := ‖wt_star‖⁻¹ • wt_star
  have hlin : Continuous (fun v : EuclideanSpace ℝ I ↦
      A.toEuclideanLin v - ⟪v, A.toEuclideanLin v⟫_ℝ • v) :=
    (LinearMap.continuous_of_finiteDimensional _).sub (hcont_ray.smul continuous_id)
  have hat : ContinuousAt (fun v : EuclideanSpace ℝ I ↦
      ‖A.toEuclideanLin v - ⟪v, A.toEuclideanLin v⟫_ℝ • v‖⁻¹ •
        (A.toEuclideanLin v - ⟪v, A.toEuclideanLin v⟫_ℝ • v)) v_star :=
    ((hlin.norm.continuousAt (x := v_star)).inv₀ (by
      change ‖A.toEuclideanLin v_star - ⟪v_star, A.toEuclideanLin v_star⟫_ℝ • v_star‖ ≠ 0
      rw [hα_star]; exact hwt_pos.ne')).smul hlin.continuousAt
  have heq_seq : ∀ i, aciW A 1 v₀ (φ i) =
      ‖A.toEuclideanLin (aciV A 1 v₀ (φ i)) -
        ⟪aciV A 1 v₀ (φ i), A.toEuclideanLin (aciV A 1 v₀ (φ i))⟫_ℝ • aciV A 1 v₀ (φ i)‖⁻¹ •
        (A.toEuclideanLin (aciV A 1 v₀ (φ i)) -
          ⟪aciV A 1 v₀ (φ i), A.toEuclideanLin (aciV A 1 v₀ (φ i))⟫_ℝ • aciV A 1 v₀ (φ i)) :=
    fun i ↦ by rw [aciW_def, aciWTilde_one_eq A hv₀_norm hv₀_grade (φ i), orthAlpha_def]
  have hcomp := hat.tendsto.comp hφ_lim
  rw [Function.comp_def, hα_star] at hcomp
  have hw_lim : Filter.Tendsto (fun i ↦ aciW A 1 v₀ (φ i)) Filter.atTop (𝓝 w_star) := by
    change Filter.Tendsto (fun i ↦ aciW A 1 v₀ (φ i)) Filter.atTop (𝓝 (‖wt_star‖⁻¹ • wt_star))
    simpa only [heq_seq, Function.comp_apply] using hcomp
  exact ⟨hα_star, w_star, norm_smul_inv_norm (norm_pos_iff.mp hwt_pos), rfl,
    tendsto_nhds_unique (hcont_ray.continuousAt.tendsto.comp hw_lim)
      (hβ_lim.comp hφ_mono.tendsto_atTop)⟩

/-- Fixed-point characterization $(1 - \alpha^2) v_* = (A^T - \alpha I)(A - \alpha I) v_*$
(`Lines 698–706`). -/
theorem orth_limit_fixed_eq {A : Matrix I I ℝ}
    (hA : A ∈ Matrix.orthogonalGroup I ℝ) {v₀ v_star : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀)
    (hv_star : v_star ∈ aciLimitSet A 1 v₀)
    {α β : ℝ} (hα_Ioo : α ∈ Set.Ioo (-1) 1) (habs_eq : |α| = |β|)
    (hα_lim : Filter.Tendsto (orthAlpha A v₀) Filter.atTop (𝓝 α))
    (hβ_lim : Filter.Tendsto (orthBeta A v₀) Filter.atTop (𝓝 β))
    (hα_pos : 0 < α) (hβ_pos : 0 < β) :
    α = β ∧
      (1 - α ^ 2) • v_star = (((Aᵀ - α • 1) * (A - α • 1)).toEuclideanLin v_star) := by
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hv_dom := aciLimitSet_subset_aciDomain A le_rfl hsd hv₀_norm hv₀_grade hv_star
  rw [mem_aciDomain_iff] at hv_dom
  have hfix := arnoldiNormalizedMap_comp_eq_self_of_mem_aciLimitSet A le_rfl hsd hv₀_norm
    hv₀_grade hv_star
  rcases orth_limit_pair_rayleigh hA hv₀_norm hv₀_grade hv_star hα_Ioo hα_lim hβ_lim with
    ⟨hα_star, w_star, hw_norm, hw_eq, hβ_star⟩
  have hv_ne : v_star ≠ 0 := by intro h0; simp [h0] at hv_dom
  have hw_ne : w_star ≠ 0 := by intro h0; simp [h0] at hw_norm
  have hαβ : α = β := by rw [abs_of_pos hα_pos, abs_of_pos hβ_pos] at habs_eq; exact habs_eq
  let wt_star := A.toEuclideanLin v_star - α • v_star
  have h1a2 : 0 < 1 - α ^ 2 := by nlinarith only [hα_Ioo.1, hα_Ioo.2]
  have hwt_sq : ‖wt_star‖ ^ 2 = 1 - α ^ 2 := by
    change ‖A.toEuclideanLin v_star - α • v_star‖ ^ 2 = 1 - α ^ 2
    rw [← hα_star]; exact rayleigh_residual_norm_sq hA hv_dom.1
  have hwt_pos : 0 < ‖wt_star‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖wt_star‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hwt_sq; linarith only [hwt_sq, h1a2]
  have hβ_tr : ⟪w_star, Aᵀ.toEuclideanLin w_star⟫_ℝ = α := by
    rw [transpose_toEuclideanLin_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm, hβ_star, ← hαβ]
  let vt_star := Aᵀ.toEuclideanLin w_star - α • w_star
  have hvt_sq : ‖vt_star‖ ^ 2 = 1 - α ^ 2 := by
    change ‖Aᵀ.toEuclideanLin w_star - α • w_star‖ ^ 2 = 1 - α ^ 2
    rw [← hβ_tr]; exact rayleigh_residual_norm_sq (orthogonal_transpose_mem hA) hw_norm
  have hvt_pos : 0 < ‖vt_star‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖vt_star‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hvt_sq; linarith only [hvt_sq, h1a2]
  have hv_eq_vt : v_star = ‖vt_star‖⁻¹ • vt_star := by
    have hw_arn : arnoldiNormalizedMap A 1 v_star = w_star := by
      rw [arnoldiNormalizedMap_def, A.arnoldiProj_one_eq_sub_rayleigh hv_ne,
        real_inner_self_eq_norm_sq, hv_dom.1, one_pow, div_one, hα_star, hw_eq]
    rw [hw_arn, arnoldiNormalizedMap_def, Aᵀ.arnoldiProj_one_eq_sub_rayleigh hw_ne,
      real_inner_self_eq_norm_sq, hw_norm, one_pow, div_one, hβ_tr] at hfix
    exact hfix.symm
  refine ⟨hαβ, ?_⟩
  have hstep1 : (((Aᵀ - α • 1) * (A - α • 1)).toEuclideanLin v_star) =
      Aᵀ.toEuclideanLin wt_star - α • wt_star := by
    rw [matrix_step_toEuclideanLin, map_sub, map_smul]
  have hwt : wt_star = ‖wt_star‖ • w_star := by
    rw [hw_eq]; change wt_star = ‖wt_star‖ • (‖wt_star‖⁻¹ • wt_star)
    rw [smul_smul, mul_inv_cancel₀ hwt_pos.ne', one_smul]
  have hvt : vt_star = ‖vt_star‖ • v_star := by
    rw [hv_eq_vt, smul_smul, mul_inv_cancel₀ hvt_pos.ne', one_smul]
  have hnorm_prod : ‖wt_star‖ * ‖vt_star‖ = 1 - α ^ 2 :=
    (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1a2.le).mp
      (by rw [mul_pow, hwt_sq, hvt_sq]; ring)
  rw [hstep1, hwt, map_smul, smul_smul, mul_comm α ‖wt_star‖, ← smul_smul, ← smul_sub]
  change (1 - α ^ 2) • v_star = ‖wt_star‖ • vt_star; rw [hvt, smul_smul, hnorm_prod]

/-- A vector annihilated by $A^2 - 2 c A + I$ has Krylov grade at most $2$. -/
theorem krylovGrade_le_two_of_quad_eq_zero (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I)
    (c : ℝ) (hq : A.toEuclideanLin (A.toEuclideanLin v) - (2 * c) • A.toEuclideanLin v + v = 0) :
    Module.End.krylovGrade (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v ≤ 2 := by
  refine (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le _ v 2).mp ?_
  let q : ℝ[X] := C (2 * c) * X - 1
  have hq_deg : q.degree < (2 : ℕ) :=
    (degree_sub_le _ _).trans_lt (max_lt ((degree_C_mul_X_le _).trans_lt (by decide))
      (degree_one_le.trans_lt (by decide)))
  have hm2 : (X ^ 2 - q).Monic := monic_X_pow_sub hq_deg
  refine ⟨X ^ 2 - q, hm2, ?_, ?_⟩
  · have hd2 : (X ^ 2 - q).degree = (2 : WithBot ℕ) := by
      rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt
        (by rw [degree_neg, degree_X_pow]; exact hq_deg)]
      exact degree_X_pow 2
    exact WithBot.coe_injective ((degree_eq_natDegree hm2.ne_zero).symm.trans hd2)
  · rw [Matrix.aeval_toEuclideanLin_eq]
    have hpoly : aeval A (X ^ 2 - q) = A ^ 2 - (2 * c) • A + 1 := by
      simp only [q, map_sub, map_pow, map_mul, map_one, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; module
    rw [hpoly]; ext i
    have hi := congr_arg (fun y : EuclideanSpace ℝ I ↦ y.ofLp i) hq
    simpa [sq, toEuclideanLin, toLpLin_apply, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec] using hi

/-- Isometry equivariance of $\mathrm{ACI}(1)$ under orthogonal/isometric similarity. -/
theorem aciV_isometry_equiv {J : Type*} [Fintype J] [DecidableEq J]
    (P : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ J)
    (B : Matrix I I ℝ) (B' : Matrix J J ℝ)
    (hB : ∀ x, P (B.toEuclideanLin x) = B'.toEuclideanLin (P x))
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    P (aciV B 1 v₀ k) = aciV B' 1 (P v₀) k := by
  have hBT : ∀ x, P (Bᵀ.toEuclideanLin x) = B'ᵀ.toEuclideanLin (P x) := fun x ↦ by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [← P.apply_symm_apply y, P.inner_map_map,
      transpose_toEuclideanLin_eq_adjoint, LinearMap.adjoint_inner_left,
      ← P.inner_map_map x _, hB, P.apply_symm_apply,
      transpose_toEuclideanLin_eq_adjoint, ← LinearMap.adjoint_inner_left]
  have hproj : ∀ {M : Matrix I I ℝ} {M' : Matrix J J ℝ},
      (∀ x, P (Matrix.toEuclideanLin M x) = Matrix.toEuclideanLin M' (P x)) →
      ∀ x, P (Matrix.arnoldiProj M 1 x) = Matrix.arnoldiProj M' 1 (P x) := fun {M M'} hM x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have hx' : P x ≠ 0 := fun h ↦ hx (P.injective (h.trans (map_zero P).symm))
      rw [Matrix.arnoldiProj_one_eq_sub_rayleigh (A := M) hx,
        Matrix.arnoldiProj_one_eq_sub_rayleigh (A := M') hx',
        map_sub, map_smul, hM, ← P.inner_map_map x (Matrix.toEuclideanLin M x),
        ← P.inner_map_map x x, hM]
  induction k with
  | zero => rw [aciV_zero, aciV_zero]
  | succ k ih =>
    have hw : P (aciW B 1 v₀ k) = aciW B' 1 (P v₀) k := by
      rw [aciW_def, aciW_def, map_smul, aciWTilde_def, aciWTilde_def,
        ← P.norm_map (B.arnoldiProj 1 (aciV B 1 v₀ k)), hproj hB, ih]
    rw [aciV_succ, aciV_succ, map_smul, aciVTilde_succ, aciVTilde_succ,
      ← P.norm_map (Bᵀ.arnoldiProj 1 (aciW B 1 v₀ k)), hproj hBT, hw]

/-- If $x_0 > 0$, $x_{k+1} = \zeta_k x_k$ with $\zeta_k > 0$, $x_k \le 1$, and $\zeta_k \to L$,
then $L \le 1$. -/
theorem lim_le_one_of_sq_mul_bounded {x ζ : ℕ → ℝ} {L : ℝ}
    (hx0 : 0 < x 0) (hζ_pos : ∀ k, 0 < ζ k) (hbdd : ∀ k, x k ≤ 1)
    (hrec : ∀ k, x (k + 1) = ζ k * x k)
    (hlim : Filter.Tendsto ζ Filter.atTop (𝓝 L)) : L ≤ 1 := by
  by_contra hgt; push Not at hgt
  have hr_gt : 1 < (L + 1) / 2 := by linarith only [hgt]
  have hr_lt : (L + 1) / 2 < L := by linarith only [hgt]
  rcases Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds hr_lt)) with ⟨K, hK⟩
  have hx_pos : ∀ k, 0 < x k := fun k ↦ by
    induction k with | zero => exact hx0 | succ k ih => rw [hrec k]; exact mul_pos (hζ_pos k) ih
  have hgrow : ∀ t : ℕ, ((L + 1) / 2) ^ t * x K ≤ x (K + t) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, hrec (K + t), pow_succ', mul_assoc]
      exact mul_le_mul (le_of_lt (hK (K + t) (Nat.le_add_right K t))) ih
        (mul_nonneg (pow_nonneg (zero_lt_one.trans hr_gt).le _) (hx_pos K).le)
        (hζ_pos (K + t)).le
  rcases Filter.eventually_atTop.mp
    (((tendsto_pow_atTop_atTop_of_one_lt hr_gt).atTop_mul_const (hx_pos K)).eventually_gt_atTop 1)
    with ⟨T, hT⟩
  linarith only [hT T le_rfl, hgrow T, hbdd (K + T)]

end OrthogonalACIIdentities

end Papers.arxiv_2209_14579
