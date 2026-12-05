module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v2),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03810.Consensus
public import Papers.arxiv_2210_03810.Defs
public import Papers.arxiv_2210_03810.SaddleEnvelope
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Decentralized Robust Least Squares and Two-Sided Polyak–Łojasiewicz Geometry

Formalizes the spectral Polyak–Łojasiewicz inequality for symmetric positive semidefinite
quadratic forms, the decentralized soft-constrained Robust Least Squares (RLS) saddle-point
formulation, block Lipschitz smoothness, two-sided Polyak–Łojasiewicz guarantees without full-rank
assumptions, counterexamples for the Section 3 eigenvalue-constant discrepancies, and a concrete
rank-deficient (non-strongly-convex-non-strongly-concave) RLS instance under standard Lean axioms
for Kuruzov–Alkousa–Stonyakin–Gasnikov (`arXiv:2210.03810v2`).

## Main declarations

* **Quadratic PL geometry**: `smallestPosEigenvalue`, `smallestPosEigenvalue_pos`,
  `smallestPosEigenvalue_le_of_pos`, `smallestPosEigenvalue_mul_le_sq`,
  `smallestPosEigenvalue_eq_of_mul_self_eq_smul`, `range_eq_orthogonal_ker`,
  `hasFDerivAt_quadForm`, `isPolyakLojasiewicz_quadForm`.
* **Decentralized RLS (`main.tex` §5)**: `rlsLocalObj`, `rlsLocalGradX`,
  `rlsLocalGradY`, `isBlockSmooth_rlsLocalObj_of_le`, `rlsLipXX`, `rlsLipXY`, `rlsLipYX`,
  `rlsLipYY`, `isLocalBlockSmoothFamily_rlsLocalObj`, `rlsHessX`, `rlsHessY`,
  `posSemidef_rlsHessX`, `posSemidef_rlsHessY`, `isPolyakLojasiewicz_rlsObj_fst`,
  `isPolyakLojasiewicz_neg_rlsObj_snd`.
* **Hessian counterexamples & rank-deficient witness**:
  `erratum4_counterexample_missing_inv_n`, `erratum4_counterexample_lam_vs_alpha`,
  `rlsWitnessA`, `rlsWitnessB`, `rlsWitnessY₀`, `sumSaddle_rlsWitness_eq`,
  `det_rlsHessX_rlsWitness`, `det_rlsHessY_rlsWitness`, `not_strongConvexOn_rlsWitness_fst`,
  `not_strongConcaveOn_rlsWitness_snd`, `smallestPosEigenvalue_rlsWitness`,
  `isLocalBlockSmoothFamily_rlsWitness`, `norm_stackedGradX_rlsWitness_eq_two`,
  `norm_stackedGradY_rlsWitness_eq_two`, `primalEnvelope_rlsWitness_eq`.

## Source correspondence

Read against `main.tex` (Section 5, `arXiv:2210.03810v2`):
* Note on PL eigenvalue matrices: Section 5 writes `A = \sum_{i=1}^n A_i^\top A_i` and
  `B = (\lambda - 1) \sum_{i=1}^n B_i^\top B_i` for the PL eigenvalue matrices. Because
  `\phi = \frac{1}{n} \sum_{i=1}^n \phi_i` uses penalty `\alpha > 1` (while `\lambda \in (0, 1)` is
  the network mixing rate), the true Hessians of `\phi(\cdot, y)` and `-\phi(x, \cdot)` are
  `H_x = \frac{1}{n} \sum_{i=1}^n A_i^\top A_i` and
  `H_y = \frac{\alpha - 1}{n} \sum_{i=1}^n B_i^\top B_i`; see
  `erratum4_counterexample_missing_inv_n` and `erratum4_counterexample_lam_vs_alpha`.
-/

public section

open Finset Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Smallest Positive Eigenvalue and Symmetric PSD Quadratic PL Theorem -/

section QuadraticPL

private lemma inner_toEuclideanLin_transpose {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (u : NodeVec m) (v : NodeVec k) : ⟪Mᵀ.toEuclideanLin u, v⟫ = ⟪u, M.toEuclideanLin v⟫ := by
  have htr : Mᵀ = Mᴴ := by simp
  rw [htr, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma inner_toEuclideanLin_symm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (u v : NodeVec d) :
    ⟪H.toEuclideanLin u, v⟫ = ⟪u, H.toEuclideanLin v⟫ := by
  have htr : Hᵀ = H := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hH.eq]
  simpa [htr] using inner_toEuclideanLin_transpose H u v

private lemma toEuclideanLin_mul_apply {m k l : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (N : Matrix (Fin k) (Fin l) ℝ) (v : NodeVec l) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  ext i; simp [Matrix.mulVec_mulVec]

/-- Smallest strictly positive eigenvalue of a real symmetric (`IsHermitian`) matrix `H`,
defaulting to `1` when `H` has no strictly positive eigenvalues. -/
noncomputable def smallestPosEigenvalue {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : ℝ :=
  if h : (Finset.univ.filter fun i : Fin d ↦ 0 < hH.eigenvalues i).Nonempty then
    (Finset.univ.filter fun i : Fin d ↦ 0 < hH.eigenvalues i).inf' h hH.eigenvalues
  else 1
/-- Defining formula for `smallestPosEigenvalue`. -/
theorem smallestPosEigenvalue_def {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    smallestPosEigenvalue hH =
      if h : (Finset.univ.filter fun i : Fin d ↦ 0 < hH.eigenvalues i).Nonempty then
        (Finset.univ.filter fun i : Fin d ↦ 0 < hH.eigenvalues i).inf' h hH.eigenvalues
      else 1 := by rfl

/-- Strict positivity of `smallestPosEigenvalue` for every real symmetric matrix. -/
theorem smallestPosEigenvalue_pos {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : 0 < smallestPosEigenvalue hH := by
  rw [smallestPosEigenvalue_def]; split_ifs with hne
  · exact (Finset.lt_inf'_iff _).2 fun i hi ↦ (Finset.mem_filter.1 hi).2
  · exact zero_lt_one

/-- `smallestPosEigenvalue hH` lower-bounds every strictly positive eigenvalue of `H`. -/
theorem smallestPosEigenvalue_le_of_pos {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) {i : Fin d} (hi : 0 < hH.eigenvalues i) :
    smallestPosEigenvalue hH ≤ hH.eigenvalues i := by
  have hmem : i ∈ Finset.univ.filter (fun j : Fin d ↦ 0 < hH.eigenvalues j) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
  rw [smallestPosEigenvalue_def]; split_ifs with hne
  · exact Finset.inf'_le hH.eigenvalues hmem
  · exact False.elim (hne ⟨i, hmem⟩)

/-- Spectral PL inequality `μ * λ_i ≤ λ_i ^ 2` for all eigenvalues of a symmetric PSD matrix. -/
theorem smallestPosEigenvalue_mul_le_sq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (i : Fin d) :
    smallestPosEigenvalue hH.isHermitian * hH.isHermitian.eigenvalues i ≤
      hH.isHermitian.eigenvalues i ^ 2 := by
  rcases (hH.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
  · simp [← h0]
  · exact (mul_le_mul_of_nonneg_right (smallestPosEigenvalue_le_of_pos hH.isHermitian hpos)
      hpos.le).trans_eq (sq _).symm

/-- Closed-form evaluation of `smallestPosEigenvalue` when `H ≠ 0` satisfies `H * H = μ • H`
with `0 < μ` (every nonzero eigenvalue of `H` equals `μ`). -/
theorem smallestPosEigenvalue_eq_of_mul_self_eq_smul {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) {μ : ℝ} (hμ : 0 < μ) (hmul : H * H = μ • H) (hne : H ≠ 0) :
    smallestPosEigenvalue hH = μ := by
  have heig : ∀ i : Fin d, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = μ := fun i ↦ by
    let b := hH.eigenvectorBasis
    have hb1 : (H * H).toEuclideanLin (b i) = (hH.eigenvalues i ^ 2) • b i := by
      rw [toEuclideanLin_mul_apply, hH.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id,
        id_eq, map_smul, hH.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
        smul_smul, sq]
    have hb2 : (μ • H).toEuclideanLin (b i) = (μ * hH.eigenvalues i) • b i := by
      rw [map_smul, LinearMap.smul_apply, hH.toEuclideanLin_eigenvectorBasis,
        RCLike.ofReal_real_eq_id, id_eq, smul_smul]
    rw [hmul] at hb1
    have heq := smul_left_injective ℝ (b.orthonormal.ne_zero i) (hb1.symm.trans hb2)
    exact (mul_eq_zero.1 (by linarith : hH.eigenvalues i * (hH.eigenvalues i - μ) = 0)).imp id
      sub_eq_zero.1
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, hH.eigenvalues i = μ := by
    by_contra hno; push Not at hno; apply hne; ext r c
    rw [hH.apply_eq_sum_eigenvalues r c]; simp [fun k ↦ (heig k).resolve_right (hno k)]
  have hmem₀ : i₀ ∈ Finset.univ.filter (fun j : Fin d ↦ 0 < hH.eigenvalues j) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀ ▸ hμ⟩
  rw [smallestPosEigenvalue_def]; split_ifs with hne'
  · refine le_antisymm ((Finset.inf'_le hH.eigenvalues hmem₀).trans_eq hi₀)
      (Finset.le_inf' hne' hH.eigenvalues fun j hj ↦ ?_)
    exact ((heig j).resolve_left (Finset.mem_filter.1 hj).2.ne').ge
  · exact False.elim (hne' ⟨i₀, hmem₀⟩)

/-- Range–kernel orthogonality for a real symmetric matrix: `c ∈ range H.toEuclideanLin` iff
`c` is orthogonal to `ker H.toEuclideanLin`. -/
theorem range_eq_orthogonal_ker {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) {c : NodeVec d} :
    c ∈ LinearMap.range H.toEuclideanLin ↔
      ∀ v : NodeVec d, H.toEuclideanLin v = 0 → ⟪c, v⟫ = 0 := by
  refine ⟨fun ⟨z₀, hz₀⟩ v hv ↦ by rw [← hz₀, inner_toEuclideanLin_symm hH, hv, inner_zero_right],
    fun hc ↦ ?_⟩
  classical
  let b := hH.eigenvectorBasis
  refine ⟨∑ i : Fin d,
    (if hH.eigenvalues i = 0 then (0 : ℝ) else ⟪b i, c⟫ / hH.eigenvalues i) • b i, ?_⟩
  rw [map_sum]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (b.sum_repr c)
  rw [map_smul, hH.toEuclideanLin_eigenvectorBasis, b.repr_apply_apply, RCLike.ofReal_real_eq_id,
    id_eq]
  split_ifs with h0
  · have hbi : H.toEuclideanLin (b i) = 0 := by
      rw [hH.toEuclideanLin_eigenvectorBasis, h0]; simp
    rw [real_inner_comm, hc (b i) hbi]; simp
  · rw [smul_smul, div_mul_cancel₀ _ h0]

/-- Fréchet derivative of `z ↦ (1 / 2) * ⟪z, H z⟫ - ⟪c, z⟫ + d₀` for symmetric `H`. -/
theorem hasFDerivAt_quadForm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (c : NodeVec d) (d₀ : ℝ) (z : NodeVec d) :
    HasFDerivAt (fun u : NodeVec d ↦ (1 / 2 : ℝ) * ⟪u, H.toEuclideanLin u⟫ - ⟪c, u⟫ + d₀)
      (innerSL ℝ (H.toEuclideanLin z - c)) z := by
  let T : NodeVec d →L[ℝ] NodeVec d := H.toEuclideanLin.toContinuousLinearMap
  have hquad := ((hasFDerivAt_id z).inner ℝ (T.hasFDerivAt (x := z))).const_mul (1 / 2 : ℝ)
  refine ((hquad.fun_sub (innerSL ℝ c).hasFDerivAt).add_const d₀).congr_fderiv ?_
  ext w
  have hsym := (inner_toEuclideanLin_symm hH z w).symm
  have hcomm : ⟪w, H.toEuclideanLin z⟫ = ⟪H.toEuclideanLin z, w⟫ := real_inner_comm _ _
  simp only [T, id_eq, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, LinearMap.coe_toContinuousLinearMap',
    innerSL_apply_apply, smul_eq_mul, inner_sub_left]; linarith

/-- **Symmetric PSD Quadratic Polyak–Łojasiewicz Theorem**: for symmetric positive semidefinite `H`
and `c = H.toEuclideanLin z₀`, `q(z) = (1/2) * ⟪z, H z⟫ - ⟪c, z⟫ + d₀` satisfies the PL inequality
with constant `smallestPosEigenvalue hH.isHermitian` and minimum value `q(z₀)`. -/
theorem isPolyakLojasiewicz_quadForm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) {c z₀ : NodeVec d} (hz₀ : H.toEuclideanLin z₀ = c) (d₀ : ℝ) :
    TauCeti.IsPolyakLojasiewicz (smallestPosEigenvalue hH.isHermitian)
      ((1 / 2 : ℝ) * ⟪z₀, H.toEuclideanLin z₀⟫ - ⟪c, z₀⟫ + d₀)
      (fun z : NodeVec d ↦ (1 / 2 : ℝ) * ⟪z, H.toEuclideanLin z⟫ - ⟪c, z⟫ + d₀)
      (fun z : NodeVec d ↦ H.toEuclideanLin z - c) := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨smallestPosEigenvalue_pos hH.isHermitian, fun z ↦ ?_⟩
  let b := hH.isHermitian.eigenvectorBasis; let w : NodeVec d := z - z₀
  let u : Fin d → ℝ := fun i ↦ b.repr w i
  have hdiff : ((1 / 2 : ℝ) * ⟪z, H.toEuclideanLin z⟫ - ⟪c, z⟫ + d₀) -
      ((1 / 2 : ℝ) * ⟪z₀, H.toEuclideanLin z₀⟫ - ⟪c, z₀⟫ + d₀) =
      (1 / 2 : ℝ) * ⟪w, H.toEuclideanLin w⟫ := by
    have hexp : ⟪z₀ + w, H.toEuclideanLin (z₀ + w)⟫ =
        ⟪z₀, H.toEuclideanLin z₀⟫ + 2 * ⟪c, w⟫ + ⟪w, H.toEuclideanLin w⟫ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right,
        ← inner_toEuclideanLin_symm hH.isHermitian z₀ w, hz₀, real_inner_comm w c]; ring
    rw [(add_sub_cancel z₀ z).symm, hexp, inner_add_right c z₀ w]; ring
  have hquad_sum : ⟪w, H.toEuclideanLin w⟫ =
      ∑ i : Fin d, hH.isHermitian.eigenvalues i * u i ^ 2 := by
    rw [← b.sum_repr w, hH.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis u]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u, Real.norm_eq_abs, sq_abs]
  have hgrad_sum : ‖H.toEuclideanLin z - c‖ ^ 2 =
      ∑ i : Fin d, hH.isHermitian.eigenvalues i ^ 2 * u i ^ 2 := by
    have hg : H.toEuclideanLin z - c = H.toEuclideanLin w := by rw [← hz₀, ← map_sub]
    rw [hg, ← b.repr.norm_map (H.toEuclideanLin w), PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : b.repr (H.toEuclideanLin w) i = hH.isHermitian.eigenvalues i * u i := by
      rw [b.repr_apply_apply, ← inner_toEuclideanLin_symm hH.isHermitian,
        hH.isHermitian.toEuclideanLin_eigenvectorBasis, inner_smul_left]
      simp [u, b, OrthonormalBasis.repr_apply_apply]
    rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow]
  have hquad_nn : 0 ≤ ⟪w, H.toEuclideanLin w⟫ := hquad_sum.symm ▸
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hH.eigenvalues_nonneg i) (sq_nonneg _)
  refine ⟨by linarith, ?_⟩; rw [hdiff, hquad_sum, hgrad_sum]
  calc 2 * smallestPosEigenvalue hH.isHermitian *
        (1 / 2 * ∑ i : Fin d, hH.isHermitian.eigenvalues i * u i ^ 2)
      = ∑ i : Fin d,
          (smallestPosEigenvalue hH.isHermitian * hH.isHermitian.eigenvalues i) * u i ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i : Fin d, hH.isHermitian.eigenvalues i ^ 2 * u i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (smallestPosEigenvalue_mul_le_sq hH i) (sq_nonneg _)

end QuadraticPL

/-! ### 2. Decentralized Robust Least Squares, Block Smoothness, and Two-Sided PL -/

section RobustLeastSquares

/-- Local Robust Least Squares saddle-point objective at node `i`:
`(1/2) * ‖A_i x - y_{i,0} - B_i y‖^2 - (α/2) * ‖B_i y‖^2`. -/
noncomputable def rlsLocalObj {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) (α : ℝ) (i : Fin n) (x : NodeVec dx) (y : NodeVec dy) : ℝ :=
  (1 / 2 : ℝ) * ‖(A i).toEuclideanLin x - y₀ i - (B i).toEuclideanLin y‖ ^ 2 -
    (α / 2 : ℝ) * ‖(B i).toEuclideanLin y‖ ^ 2
/-- Defining formula for `rlsLocalObj`. -/
theorem rlsLocalObj_def {n dx dy : ℕ} {d : Fin n → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ)
    (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) (y₀ : ∀ i, NodeVec (d i)) (α : ℝ) :
    rlsLocalObj A B y₀ α = fun i x y ↦
      (1 / 2 : ℝ) * ‖(A i).toEuclideanLin x - y₀ i - (B i).toEuclideanLin y‖ ^ 2 -
        (α / 2 : ℝ) * ‖(B i).toEuclideanLin y‖ ^ 2 := by rfl
/-- Evaluation of `rlsLocalObj`. -/
@[simp, grind =] theorem rlsLocalObj_apply {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) (α : ℝ) (i : Fin n) (x : NodeVec dx) (y : NodeVec dy) :
    rlsLocalObj A B y₀ α i x y =
      (1 / 2 : ℝ) * ‖(A i).toEuclideanLin x - y₀ i - (B i).toEuclideanLin y‖ ^ 2 -
        (α / 2 : ℝ) * ‖(B i).toEuclideanLin y‖ ^ 2 := by rfl

/-- Local `x`-gradient `A_iᵀ (A_i x - y_{i,0} - B_i y)` of `rlsLocalObj` at node `i`. -/
noncomputable def rlsLocalGradX {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) (i : Fin n) (x : NodeVec dx) (y : NodeVec dy) : NodeVec dx :=
  (A i)ᵀ.toEuclideanLin ((A i).toEuclideanLin x - y₀ i - (B i).toEuclideanLin y)
/-- Defining formula for `rlsLocalGradX`. -/
theorem rlsLocalGradX_def {n dx dy : ℕ} {d : Fin n → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ)
    (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) (y₀ : ∀ i, NodeVec (d i)) :
    rlsLocalGradX A B y₀ = fun i x y ↦
      (A i)ᵀ.toEuclideanLin ((A i).toEuclideanLin x - y₀ i - (B i).toEuclideanLin y) := by rfl
/-- Evaluation of `rlsLocalGradX`. -/
@[simp, grind =] theorem rlsLocalGradX_apply {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) (i : Fin n) (x : NodeVec dx) (y : NodeVec dy) :
    rlsLocalGradX A B y₀ i x y =
      (A i)ᵀ.toEuclideanLin ((A i).toEuclideanLin x - y₀ i - (B i).toEuclideanLin y) := by rfl

/-- Local `y`-gradient `-B_iᵀ (A_i x - y_{i,0} - B_i y) - α • (B_iᵀ B_i) y` of `rlsLocalObj`. -/
noncomputable def rlsLocalGradY {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) (α : ℝ) (i : Fin n) (x : NodeVec dx) (y : NodeVec dy) : NodeVec dy :=
  -((B i)ᵀ.toEuclideanLin ((A i).toEuclideanLin x - y₀ i - (B i).toEuclideanLin y)) -
    α • ((B i)ᵀ * B i).toEuclideanLin y
/-- Defining formula for `rlsLocalGradY`. -/
theorem rlsLocalGradY_def {n dx dy : ℕ} {d : Fin n → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ)
    (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) (y₀ : ∀ i, NodeVec (d i)) (α : ℝ) :
    rlsLocalGradY A B y₀ α = fun i x y ↦
      -((B i)ᵀ.toEuclideanLin ((A i).toEuclideanLin x - y₀ i - (B i).toEuclideanLin y)) -
        α • ((B i)ᵀ * B i).toEuclideanLin y := by rfl
/-- Evaluation of `rlsLocalGradY`. -/
@[simp, grind =] theorem rlsLocalGradY_apply {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) (α : ℝ) (i : Fin n) (x : NodeVec dx) (y : NodeVec dy) :
    rlsLocalGradY A B y₀ α i x y =
      -((B i)ᵀ.toEuclideanLin ((A i).toEuclideanLin x - y₀ i - (B i).toEuclideanLin y)) -
        α • ((B i)ᵀ * B i).toEuclideanLin y := by rfl

private lemma isHermitian_transpose_mul_self_real {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    (Mᵀ * M).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma posSemidef_transpose_mul_self_real {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    (Mᵀ * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self M

private lemma rlsLocalObj_eq_quad_x {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) (α : ℝ) (i : Fin n) (x : NodeVec dx) (y : NodeVec dy) :
    rlsLocalObj A B y₀ α i x y =
      (1 / 2 : ℝ) * ⟪x, ((A i)ᵀ * A i).toEuclideanLin x⟫ -
        ⟪(A i)ᵀ.toEuclideanLin (y₀ i + (B i).toEuclideanLin y), x⟫ +
        ((1 / 2 : ℝ) * ‖y₀ i + (B i).toEuclideanLin y‖ ^ 2 -
          (α / 2 : ℝ) * ‖(B i).toEuclideanLin y‖ ^ 2) := by
  rw [rlsLocalObj_apply, sub_sub, norm_sub_sq_real, toEuclideanLin_mul_apply,
    real_inner_comm _ x, inner_toEuclideanLin_transpose, inner_toEuclideanLin_transpose,
    real_inner_self_eq_norm_sq, real_inner_comm _ ((A i).toEuclideanLin x)]; ring

private lemma rlsLocalObj_eq_quad_y {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) (α : ℝ) (i : Fin n) (x : NodeVec dx) (y : NodeVec dy) :
    rlsLocalObj A B y₀ α i x y =
      -((1 / 2 : ℝ) * ⟪y, ((α - 1) • ((B i)ᵀ * B i)).toEuclideanLin y⟫) -
        ⟪(B i)ᵀ.toEuclideanLin ((A i).toEuclideanLin x - y₀ i), y⟫ +
        (1 / 2 : ℝ) * ‖(A i).toEuclideanLin x - y₀ i‖ ^ 2 := by
  rw [rlsLocalObj_apply, norm_sub_sq_real, map_smul, LinearMap.smul_apply, inner_smul_right,
    toEuclideanLin_mul_apply, real_inner_comm _ y, inner_toEuclideanLin_transpose,
    inner_toEuclideanLin_transpose, real_inner_self_eq_norm_sq]; ring

private lemma rlsLocalGradY_eq_linear {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) (α : ℝ) (i : Fin n) (x : NodeVec dx) (y : NodeVec dy) :
    rlsLocalGradY A B y₀ α i x y =
      -((B i)ᵀ.toEuclideanLin ((A i).toEuclideanLin x - y₀ i)) -
        (α - 1) • ((B i)ᵀ * B i).toEuclideanLin y := by
  rw [rlsLocalGradY_apply, map_sub, neg_sub, toEuclideanLin_mul_apply, sub_smul, one_smul]; abel

/-- Block smoothness of `rlsLocalObj A B y₀ α i` from operator bounds on the four block Gram
products `(A i)ᵀ * A i`, `(A i)ᵀ * B i`, `(B i)ᵀ * A i`, and `(α - 1) • ((B i)ᵀ * B i)`. -/
theorem isBlockSmooth_rlsLocalObj_of_le {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) (α : ℝ) (i : Fin n) {Lxx Lxy Lyx Lyy : ℝ}
    (hLxx0 : 0 ≤ Lxx) (hLxy0 : 0 ≤ Lxy) (hLyx0 : 0 ≤ Lyx) (hLyy0 : 0 ≤ Lyy)
    (hXX : ∀ u : NodeVec dx, ‖((A i)ᵀ * A i).toEuclideanLin u‖ ≤ Lxx * ‖u‖)
    (hXY : ∀ v : NodeVec dy, ‖((A i)ᵀ * B i).toEuclideanLin v‖ ≤ Lxy * ‖v‖)
    (hYX : ∀ u : NodeVec dx, ‖((B i)ᵀ * A i).toEuclideanLin u‖ ≤ Lyx * ‖u‖)
    (hYY : ∀ v : NodeVec dy, ‖((α - 1) • ((B i)ᵀ * B i)).toEuclideanLin v‖ ≤ Lyy * ‖v‖) :
    IsBlockSmooth Lxx Lxy Lyx Lyy (rlsLocalObj A B y₀ α i)
      (rlsLocalGradX A B y₀ i) (rlsLocalGradY A B y₀ α i) := by
  rw [isBlockSmooth_iff]
  refine ⟨hLxx0, hLxy0, hLyx0, hLyy0, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x₁ x₂ y₁ y₂ ↦ ?_, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
  · have hfd := hasFDerivAt_quadForm (isHermitian_transpose_mul_self_real (A i))
      ((A i)ᵀ.toEuclideanLin (y₀ i + (B i).toEuclideanLin y))
      ((1 / 2 : ℝ) * ‖y₀ i + (B i).toEuclideanLin y‖ ^ 2 -
        (α / 2 : ℝ) * ‖(B i).toEuclideanLin y‖ ^ 2) x
    have hgrad : ((A i)ᵀ * A i).toEuclideanLin x -
        (A i)ᵀ.toEuclideanLin (y₀ i + (B i).toEuclideanLin y) = rlsLocalGradX A B y₀ i x y := by
      rw [rlsLocalGradX_apply, toEuclideanLin_mul_apply, ← map_sub, sub_sub]
    rwa [funext fun u ↦ rlsLocalObj_eq_quad_x A B y₀ α i u y, ← hgrad]
  · have hsym : (-(α - 1) • ((B i)ᵀ * B i)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
        (isHermitian_transpose_mul_self_real (B i)).eq]; simp
    have hfd := hasFDerivAt_quadForm hsym ((B i)ᵀ.toEuclideanLin ((A i).toEuclideanLin x - y₀ i))
      ((1 / 2 : ℝ) * ‖(A i).toEuclideanLin x - y₀ i‖ ^ 2) y
    have hfun : (fun y' ↦ rlsLocalObj A B y₀ α i x y') = fun u ↦
        (1 / 2 : ℝ) * ⟪u, (-(α - 1) • ((B i)ᵀ * B i)).toEuclideanLin u⟫ -
          ⟪(B i)ᵀ.toEuclideanLin ((A i).toEuclideanLin x - y₀ i), u⟫ +
          (1 / 2 : ℝ) * ‖(A i).toEuclideanLin x - y₀ i‖ ^ 2 := funext fun u ↦ by
      rw [rlsLocalObj_eq_quad_y A B y₀ α i x u, neg_smul, map_neg, LinearMap.neg_apply,
        inner_neg_right, mul_neg]
    have hgrad : (-(α - 1) • ((B i)ᵀ * B i)).toEuclideanLin y -
        (B i)ᵀ.toEuclideanLin ((A i).toEuclideanLin x - y₀ i) = rlsLocalGradY A B y₀ α i x y := by
      rw [rlsLocalGradY_eq_linear, neg_smul, map_neg, LinearMap.neg_apply, map_smul,
        LinearMap.smul_apply]; abel
    rwa [hfun, ← hgrad]
  · have hdiff : rlsLocalGradX A B y₀ i x₁ y₁ - rlsLocalGradX A B y₀ i x₂ y₂ =
        ((A i)ᵀ * A i).toEuclideanLin (x₁ - x₂) - ((A i)ᵀ * B i).toEuclideanLin (y₁ - y₂) := by
      simp only [rlsLocalGradX_apply, toEuclideanLin_mul_apply, map_sub]; abel
    rw [hdiff]; exact (norm_sub_le _ _).trans (add_le_add (hXX (x₁ - x₂)) (hXY (y₁ - y₂)))
  · have hdiff : rlsLocalGradY A B y₀ α i x₁ y₁ - rlsLocalGradY A B y₀ α i x₂ y₂ =
        -(((B i)ᵀ * A i).toEuclideanLin (x₁ - x₂)) -
          ((α - 1) • ((B i)ᵀ * B i)).toEuclideanLin (y₁ - y₂) := by
      rw [rlsLocalGradY_eq_linear, rlsLocalGradY_eq_linear]
      simp only [toEuclideanLin_mul_apply, map_smul, LinearMap.smul_apply, map_sub]; abel
    rw [hdiff]; exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add (hYX _) (hYY _))

/-- Canonical strictly positive `L_{xx,i}` smoothness constant for `rlsLocalObj`. -/
noncomputable def rlsLipXX {n dx : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (i : Fin n) : ℝ :=
  ‖((A i)ᵀ * A i).toEuclideanLin.toContinuousLinearMap‖ + 1
/-- Evaluation of `rlsLipXX`. -/
@[simp, grind =] theorem rlsLipXX_apply {n dx : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (i : Fin n) :
    rlsLipXX A i = ‖((A i)ᵀ * A i).toEuclideanLin.toContinuousLinearMap‖ + 1 := by rfl

/-- Canonical strictly positive `L_{xy,i}` smoothness constant for `rlsLocalObj`. -/
noncomputable def rlsLipXY {n dx dy : ℕ} {d : Fin n → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ)
    (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) (i : Fin n) : ℝ :=
  ‖((A i)ᵀ * B i).toEuclideanLin.toContinuousLinearMap‖ + 1
/-- Evaluation of `rlsLipXY`. -/
@[simp, grind =] theorem rlsLipXY_apply {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) (i : Fin n) :
    rlsLipXY A B i = ‖((A i)ᵀ * B i).toEuclideanLin.toContinuousLinearMap‖ + 1 := by rfl

/-- Canonical strictly positive `L_{yx,i}` smoothness constant for `rlsLocalObj`. -/
noncomputable def rlsLipYX {n dx dy : ℕ} {d : Fin n → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ)
    (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) (i : Fin n) : ℝ :=
  ‖((B i)ᵀ * A i).toEuclideanLin.toContinuousLinearMap‖ + 1
/-- Evaluation of `rlsLipYX`. -/
@[simp, grind =] theorem rlsLipYX_apply {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) (i : Fin n) :
    rlsLipYX A B i = ‖((B i)ᵀ * A i).toEuclideanLin.toContinuousLinearMap‖ + 1 := by rfl

/-- Canonical strictly positive `L_{yy,i}` smoothness constant for `rlsLocalObj` when `1 < α`. -/
noncomputable def rlsLipYY {n dy : ℕ} {d : Fin n → ℕ}
    (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) (α : ℝ) (i : Fin n) : ℝ :=
  (α - 1) * ‖((B i)ᵀ * B i).toEuclideanLin.toContinuousLinearMap‖ + 1
/-- Evaluation of `rlsLipYY`. -/
@[simp, grind =] theorem rlsLipYY_apply {n dy : ℕ} {d : Fin n → ℕ}
    (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) (α : ℝ) (i : Fin n) :
    rlsLipYY B α i = (α - 1) * ‖((B i)ᵀ * B i).toEuclideanLin.toContinuousLinearMap‖ + 1 := by rfl

/-- Every decentralized RLS instance with `1 < α` forms a local block-smooth saddle family. -/
theorem isLocalBlockSmoothFamily_rlsLocalObj {n dx dy : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) {α : ℝ} (hα : 1 < α) :
    IsLocalBlockSmoothFamily (rlsLipXX A) (rlsLipXY A B) (rlsLipYX A B) (rlsLipYY B α)
      (rlsLocalObj A B y₀ α) (rlsLocalGradX A B y₀) (rlsLocalGradY A B y₀ α) := by
  rw [isLocalBlockSmoothFamily_iff]; intro i
  have hα0 : 0 < α - 1 := sub_pos.2 hα
  have h1 : 0 < rlsLipXX A i := by rw [rlsLipXX_apply]; positivity
  have h2 : 0 < rlsLipXY A B i := by rw [rlsLipXY_apply]; positivity
  have h3 : 0 < rlsLipYX A B i := by rw [rlsLipYX_apply]; positivity
  have h4 : 0 < rlsLipYY B α i := by rw [rlsLipYY_apply]; positivity
  refine ⟨h1, h2, h3, h4, isBlockSmooth_rlsLocalObj_of_le A B y₀ α i h1.le h2.le h3.le h4.le
    (fun u ↦ (((A i)ᵀ * A i).toEuclideanLin.toContinuousLinearMap.le_opNorm u).trans
      (by rw [rlsLipXX_apply]; nlinarith [norm_nonneg u]))
    (fun v ↦ (((A i)ᵀ * B i).toEuclideanLin.toContinuousLinearMap.le_opNorm v).trans
      (by rw [rlsLipXY_apply]; nlinarith [norm_nonneg v]))
    (fun u ↦ (((B i)ᵀ * A i).toEuclideanLin.toContinuousLinearMap.le_opNorm u).trans
      (by rw [rlsLipYX_apply]; nlinarith [norm_nonneg u])) (fun v ↦ ?_)⟩
  rw [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hα0.le]
  exact (mul_le_mul_of_nonneg_left
    (((B i)ᵀ * B i).toEuclideanLin.toContinuousLinearMap.le_opNorm v) hα0.le).trans
    (by rw [rlsLipYY_apply]; nlinarith [norm_nonneg v])

/-- Average primal `x`-Hessian `(1 / n) • ∑ i, A_iᵀ A_i` of the decentralized RLS objective. -/
noncomputable def rlsHessX {n dx : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) : Matrix (Fin dx) (Fin dx) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, (A i)ᵀ * A i
/-- Defining formula for `rlsHessX`. -/
theorem rlsHessX_def {n dx : ℕ} {d : Fin n → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) :
    rlsHessX A = (n : ℝ)⁻¹ • ∑ i : Fin n, (A i)ᵀ * A i := by rfl
/-- Entrywise evaluation of `rlsHessX`. -/
@[simp, grind =] theorem rlsHessX_apply {n dx : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (r c : Fin dx) :
    rlsHessX A r c = (n : ℝ)⁻¹ * ∑ i : Fin n, ((A i)ᵀ * A i) r c := by
  simp [rlsHessX_def, Matrix.sum_apply]

/-- Average negated dual `y`-Hessian `((α - 1) / n) • ∑ i, B_iᵀ B_i` of decentralized RLS. -/
noncomputable def rlsHessY {n dy : ℕ} {d : Fin n → ℕ}
    (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) (α : ℝ) : Matrix (Fin dy) (Fin dy) ℝ :=
  ((α - 1) / (n : ℝ)) • ∑ i : Fin n, (B i)ᵀ * B i
/-- Defining formula for `rlsHessY`. -/
theorem rlsHessY_def {n dy : ℕ} {d : Fin n → ℕ}
    (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) (α : ℝ) :
    rlsHessY B α = ((α - 1) / (n : ℝ)) • ∑ i : Fin n, (B i)ᵀ * B i := by rfl
/-- Entrywise evaluation of `rlsHessY`. -/
@[simp, grind =] theorem rlsHessY_apply {n dy : ℕ} {d : Fin n → ℕ}
    (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) (α : ℝ) (r c : Fin dy) :
    rlsHessY B α r c = ((α - 1) / (n : ℝ)) * ∑ i : Fin n, ((B i)ᵀ * B i) r c := by
  simp [rlsHessY_def, Matrix.sum_apply]

/-- `rlsHessX A` is positive semidefinite for every family of node matrices `A`. -/
theorem posSemidef_rlsHessX {n dx : ℕ} {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) : (rlsHessX A).PosSemidef := by
  rw [rlsHessX_def]
  exact (Matrix.posSemidef_sum Finset.univ fun i _ ↦
    posSemidef_transpose_mul_self_real (A i)).smul (inv_nonneg.2 (Nat.cast_nonneg n))

/-- `rlsHessY B α` is positive semidefinite whenever `1 < α`. -/
theorem posSemidef_rlsHessY {n dy : ℕ} {d : Fin n → ℕ}
    (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ) {α : ℝ} (hα : 1 < α) :
    (rlsHessY B α).PosSemidef := by
  rw [rlsHessY_def]
  exact (Matrix.posSemidef_sum Finset.univ fun i _ ↦
    posSemidef_transpose_mul_self_real (B i)).smul
    (div_nonneg (sub_pos.2 hα).le (Nat.cast_nonneg n))

private lemma apply_eq_zero_of_smul_sum_ker {n k : ℕ} {d : Fin n → ℕ}
    (M : ∀ i, Matrix (Fin (d i)) (Fin k) ℝ) {s : ℝ} (hs : 0 < s) {v : NodeVec k}
    (hv : (s • ∑ i : Fin n, (M i)ᵀ * M i).toEuclideanLin v = 0) (i : Fin n) :
    (M i).toEuclideanLin v = 0 := by
  have h0 : ⟪v, (s • ∑ j : Fin n, (M j)ᵀ * M j).toEuclideanLin v⟫ = 0 := by
    rw [hv, inner_zero_right]
  have hexp : ⟪v, (s • ∑ j : Fin n, (M j)ᵀ * M j).toEuclideanLin v⟫ =
      s * ∑ j : Fin n, ‖(M j).toEuclideanLin v‖ ^ 2 := by
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, map_sum, LinearMap.sum_apply, inner_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toEuclideanLin_mul_apply, real_inner_comm _ v, inner_toEuclideanLin_transpose,
      real_inner_self_eq_norm_sq]
  have hsum0 := (mul_eq_zero.1 (hexp ▸ h0)).resolve_left hs.ne'
  exact norm_eq_zero.1 (sq_eq_zero_iff.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum0 i (mem_univ i)))

/-- **First-Variable Polyak–Łojasiewicz Theorem for Decentralized RLS**: for every `y`,
`x ↦ sumSaddle (rlsLocalObj A B y₀ α) x y` satisfies the Polyak–Łojasiewicz condition with
constant `smallestPosEigenvalue (posSemidef_rlsHessX A).isHermitian`, without assuming full rank. -/
theorem isPolyakLojasiewicz_rlsObj_fst {n dx dy : ℕ} [NeZero n] {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) (α : ℝ) (y : NodeVec dy) :
    ∃ m : ℝ, TauCeti.IsPolyakLojasiewicz
      (smallestPosEigenvalue (posSemidef_rlsHessX A).isHermitian) m
      (fun x ↦ sumSaddle (rlsLocalObj A B y₀ α) x y)
      (fun x ↦ sumGradX (rlsLocalGradX A B y₀) x y) := by
  let c : NodeVec dx :=
    (n : ℝ)⁻¹ • ∑ i : Fin n, (A i)ᵀ.toEuclideanLin (y₀ i + (B i).toEuclideanLin y)
  let d₀ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n,
    ((1 / 2 : ℝ) * ‖y₀ i + (B i).toEuclideanLin y‖ ^ 2 -
      (α / 2 : ℝ) * ‖(B i).toEuclideanLin y‖ ^ 2)
  obtain ⟨x₀, hx₀⟩ : c ∈ LinearMap.range (rlsHessX A).toEuclideanLin := by
    rw [range_eq_orthogonal_ker (posSemidef_rlsHessX A).isHermitian]; intro v hv
    have hAi := apply_eq_zero_of_smul_sum_ker A (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos n)))
      (by rwa [← rlsHessX_def])
    simp only [c, inner_smul_left, sum_inner, RCLike.conj_to_real]
    rw [Finset.sum_eq_zero fun i _ ↦ by
      rw [inner_toEuclideanLin_transpose, hAi i, inner_zero_right]]; ring
  have hfun : (fun x ↦ sumSaddle (rlsLocalObj A B y₀ α) x y) = fun z ↦
      (1 / 2 : ℝ) * ⟪z, (rlsHessX A).toEuclideanLin z⟫ - ⟪c, z⟫ + d₀ := funext fun z ↦ by
    rw [sumSaddle_apply]
    simp only [rlsLocalObj_eq_quad_x A B y₀ α _ z y, rlsHessX_def, c, d₀, map_smul,
      LinearMap.smul_apply, inner_smul_right, inner_smul_left, map_sum, LinearMap.sum_apply,
      inner_sum, sum_inner, RCLike.conj_to_real]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgrad : (fun x ↦ sumGradX (rlsLocalGradX A B y₀) x y) =
      fun z ↦ (rlsHessX A).toEuclideanLin z - c := funext fun z ↦ by
    simp only [sumGradX_apply, rlsLocalGradX_apply, rlsHessX_def, c, map_smul,
      LinearMap.smul_apply, map_sum, LinearMap.sum_apply, toEuclideanLin_mul_apply,
      sub_sub, map_sub, Finset.sum_sub_distrib, smul_sub]
  rw [hfun, hgrad]; exact ⟨_, isPolyakLojasiewicz_quadForm (posSemidef_rlsHessX A) hx₀ d₀⟩

/-- **Second-Variable Polyak–Łojasiewicz Theorem for Decentralized RLS**: for `1 < α` and every
`x`, `y ↦ -sumSaddle (rlsLocalObj A B y₀ α) x y` satisfies the Polyak–Łojasiewicz condition with
constant `smallestPosEigenvalue (posSemidef_rlsHessY B hα).isHermitian`. -/
theorem isPolyakLojasiewicz_neg_rlsObj_snd {n dx dy : ℕ} [NeZero n] {d : Fin n → ℕ}
    (A : ∀ i, Matrix (Fin (d i)) (Fin dx) ℝ) (B : ∀ i, Matrix (Fin (d i)) (Fin dy) ℝ)
    (y₀ : ∀ i, NodeVec (d i)) {α : ℝ} (hα : 1 < α) (x : NodeVec dx) :
    ∃ M : ℝ, TauCeti.IsPolyakLojasiewicz
      (smallestPosEigenvalue (posSemidef_rlsHessY B hα).isHermitian) (-M)
      (fun y ↦ -sumSaddle (rlsLocalObj A B y₀ α) x y)
      (fun y ↦ -sumGradY (rlsLocalGradY A B y₀ α) x y) := by
  let c : NodeVec dy :=
    -((n : ℝ)⁻¹ • ∑ i : Fin n, (B i)ᵀ.toEuclideanLin ((A i).toEuclideanLin x - y₀ i))
  let d₀ : ℝ := -((n : ℝ)⁻¹ * ∑ i : Fin n, (1 / 2 : ℝ) * ‖(A i).toEuclideanLin x - y₀ i‖ ^ 2)
  obtain ⟨yStar, hyStar⟩ : c ∈ LinearMap.range (rlsHessY B α).toEuclideanLin := by
    rw [range_eq_orthogonal_ker (posSemidef_rlsHessY B hα).isHermitian]; intro w hw
    have hBi := apply_eq_zero_of_smul_sum_ker B
      (div_pos (sub_pos.2 hα) (Nat.cast_pos.2 (NeZero.pos n))) (by rwa [← rlsHessY_def])
    simp only [c, inner_neg_left, inner_smul_left, sum_inner, RCLike.conj_to_real]
    rw [Finset.sum_eq_zero fun i _ ↦ by
      rw [inner_toEuclideanLin_transpose, hBi i, inner_zero_right]]; ring
  have hfun : (fun y ↦ -sumSaddle (rlsLocalObj A B y₀ α) x y) = fun z ↦
      (1 / 2 : ℝ) * ⟪z, (rlsHessY B α).toEuclideanLin z⟫ - ⟪c, z⟫ + d₀ := funext fun z ↦ by
    rw [sumSaddle_apply]
    simp only [rlsLocalObj_eq_quad_y A B y₀ α _ x z, rlsHessY_def, c, d₀, div_eq_mul_inv,
      map_smul, LinearMap.smul_apply, inner_smul_right, inner_neg_left, inner_smul_left,
      map_sum, LinearMap.sum_apply, inner_sum, sum_inner, RCLike.conj_to_real]
    rw [← neg_mul]; simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgrad : (fun y ↦ -sumGradY (rlsLocalGradY A B y₀ α) x y) =
      fun z ↦ (rlsHessY B α).toEuclideanLin z - c := funext fun z ↦ by
    ext r; simp only [sumGradY_apply, rlsLocalGradY_eq_linear, rlsHessY_def, c, div_eq_mul_inv,
      map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply, WithLp.ofLp_neg,
      WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.neg_apply, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp_rw [← Finset.mul_sum]; ring
  refine ⟨-((1 / 2 : ℝ) * ⟪yStar, (rlsHessY B α).toEuclideanLin yStar⟫ - ⟪c, yStar⟫ + d₀), ?_⟩
  rw [neg_neg, hfun, hgrad]; exact isPolyakLojasiewicz_quadForm (posSemidef_rlsHessY B hα) hyStar d₀

end RobustLeastSquares

/-! ### 3. Section 3 Eigenvalue-Constant Discrepancy Counterexamples (Erratum 4) -/

section Erratum4Counterexamples

private lemma posDef_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ} (h : 0 < M 0 0) : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext r c; fin_cases r; fin_cases c; simp, fun v hv ↦ ?_⟩
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial]
  nlinarith [mul_self_pos.2 hv0]

private lemma smallestPosEigenvalue_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ}
    (hM : M.IsHermitian) (h : 0 < M 0 0) : smallestPosEigenvalue hM = M 0 0 :=
  smallestPosEigenvalue_eq_of_mul_self_eq_smul hM h
    (by ext r c; fin_cases r; fin_cases c; simp [Matrix.mul_apply])
    (fun h0 ↦ h.ne' (by simpa using congr_fun (congr_fun h0 0) 0))

/-- **Counterexample for the missing `1 / n` factor in `H_x`**: for `n = 2`, `dx = dy = 1`,
`A_i = B_i = I_1`, `y_{i,0} = 0`, and `α = 2`, `rlsHessX A = I_1` has smallest positive eigenvalue
`1`, whereas `∑ i, A_iᵀ A_i = 2 I_1` has smallest positive eigenvalue `2`, and `sumSaddle` fails
the PL inequality with constant `2`. -/
theorem erratum4_counterexample_missing_inv_n :
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let y₀ : Fin 2 → NodeVec 1 := 0
    let H_unavg : Matrix (Fin 1) (Fin 1) ℝ := ∑ i : Fin 2, (A i)ᵀ * A i
    ∃ hUnavg : H_unavg.IsHermitian,
      smallestPosEigenvalue (posSemidef_rlsHessX A).isHermitian = 1 ∧
        smallestPosEigenvalue hUnavg = 2 ∧
        TauCeti.IsPolyakLojasiewicz 1 0
          (fun x ↦ sumSaddle (rlsLocalObj A B y₀ 2) x 0)
          (fun x ↦ sumGradX (rlsLocalGradX A B y₀) x 0) ∧
        ¬ ∃ m : ℝ, TauCeti.IsPolyakLojasiewicz 2 m
          (fun x ↦ sumSaddle (rlsLocalObj A B y₀ 2) x 0)
          (fun x ↦ sumGradX (rlsLocalGradX A B y₀) x 0) := by
  intro A B y₀ H_unavg
  have hUnavgPSD : H_unavg.PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun i _ ↦ posSemidef_transpose_mul_self_real (A i)
  have hAx : ∀ (i : Fin 2) (x : NodeVec 1), (A i).toEuclideanLin x = x := fun _ x ↦ by
    ext r; fin_cases r; simp [A, Matrix.mulVec, dotProduct]
  have hf : ∀ x : NodeVec 1, sumSaddle (rlsLocalObj A B y₀ 2) x 0 = (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
    fun x ↦ by simp [sumSaddle_apply, rlsLocalObj_apply, y₀, hAx]
  have hg : ∀ x : NodeVec 1, sumGradX (rlsLocalGradX A B y₀) x 0 = x := fun x ↦ by
    have hAT : ∀ i : Fin 2, (A i)ᵀ = A i := fun _ ↦ by ext r c; fin_cases r; fin_cases c; rfl
    ext r; simp [sumGradX_apply, rlsLocalGradX_apply, y₀, hAT, hAx]
  have h1 : rlsHessX A 0 0 = 1 := by simp [A, Matrix.mul_apply]
  have h2 : H_unavg 0 0 = 2 := by
    dsimp only [H_unavg]; rw [Matrix.sum_apply, Fin.sum_univ_two]
    simp [A, Matrix.mul_apply]; norm_num
  refine ⟨hUnavgPSD.isHermitian,
    (smallestPosEigenvalue_fin_one _ (by linarith)).trans h1,
    (smallestPosEigenvalue_fin_one _ (by linarith)).trans h2,
    TauCeti.isPolyakLojasiewicz_iff.2 ⟨zero_lt_one, fun x ↦ by
      rw [hf x, hg x]; exact ⟨by positivity, by linarith⟩⟩, ?_⟩
  rintro ⟨m, hPL⟩; rw [TauCeti.isPolyakLojasiewicz_iff] at hPL
  have h0 := hPL.2 0; rw [hf 0, hg 0, norm_zero] at h0
  let e₀ : NodeVec 1 := EuclideanSpace.single 0 (1 : ℝ)
  have he := (hPL.2 e₀).2
  rw [hf e₀, hg e₀, (by simp [e₀] : ‖e₀‖ = 1)] at he; nlinarith [h0.1, h0.2, he]

/-- **Counterexample for `(λ - 1)` vs `(α - 1) / n` in `H_y`**: for `n = 2`, `dx = dy = 1`,
`A_i = B_i = I_1`, `y_{i,0} = 0`, `α = 3 > 1`, and mixing rate `lam = 1 / 2 ∈ (0, 1)`, the literal
matrix `(lam - 1) • ∑ i, B_iᵀ B_i = -I_1` is strictly negative definite, whereas `rlsHessY B 3 =
2 I_1` is strictly positive definite with smallest positive eigenvalue `2`. -/
theorem erratum4_counterexample_lam_vs_alpha :
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let y₀ : Fin 2 → NodeVec 1 := 0
    let lam : ℝ := 1 / 2
    let H_lit : Matrix (Fin 1) (Fin 1) ℝ := (lam - 1) • ∑ i : Fin 2, (B i)ᵀ * B i
    lam ∈ Ioo (0 : ℝ) 1 ∧ (1 : ℝ) < 3 ∧ (-H_lit).PosDef ∧ ¬ H_lit.PosSemidef ∧
      (rlsHessY B 3).PosDef ∧
      smallestPosEigenvalue (posSemidef_rlsHessY B (by norm_num : (1 : ℝ) < 3)).isHermitian = 2 ∧
      TauCeti.IsPolyakLojasiewicz 2 0
        (fun y ↦ -sumSaddle (rlsLocalObj A B y₀ 3) 0 y)
        (fun y ↦ -sumGradY (rlsLocalGradY A B y₀ 3) 0 y) := by
  intro A B y₀ lam H_lit
  have hlit0 : H_lit 0 0 = -1 := by
    dsimp only [H_lit]; rw [Matrix.smul_apply, Matrix.sum_apply, Fin.sum_univ_two]
    simp [lam, B, Matrix.mul_apply]; norm_num
  have hY0 : rlsHessY B 3 0 0 = 2 := by simp [B, Matrix.mul_apply]; norm_num
  refine ⟨by norm_num [lam], by norm_num,
    posDef_fin_one (by simp [hlit0]), fun hpsd ↦ ?_, posDef_fin_one (by linarith),
    (smallestPosEigenvalue_fin_one _ (by linarith)).trans hY0,
    TauCeti.isPolyakLojasiewicz_iff.2 ⟨zero_lt_two, fun y ↦ ?_⟩⟩
  · have hnn := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, hlit0] at hnn; linarith
  · have hBy : ∀ (i : Fin 2) (z : NodeVec 1), (B i).toEuclideanLin z = z := fun _ z ↦ by
      ext r; fin_cases r; simp [B, Matrix.mulVec, dotProduct]
    have hBT : ∀ i : Fin 2, (B i)ᵀ = B i := fun _ ↦ by ext r c; fin_cases r; fin_cases c; rfl
    have hf : -sumSaddle (rlsLocalObj A B y₀ 3) 0 y = ‖y‖ ^ 2 := by
      simp [sumSaddle_apply, rlsLocalObj_apply, y₀, hBy]; ring
    have hg : -sumGradY (rlsLocalGradY A B y₀ 3) 0 y = (2 : ℝ) • y := by
      ext r; fin_cases r; simp [sumGradY_apply, rlsLocalGradY_apply, y₀, hBT, hBy]; ring
    rw [hf, hg, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]
    exact ⟨sq_nonneg _, by nlinarith [sq_nonneg ‖y‖]⟩

end Erratum4Counterexamples

/-! ### 4. Rank-Deficient Non-Strongly-Convex-Non-Strongly-Concave RLS Witness -/

section RankDeficientWitness

/-- Primal design matrices `A_i = [[1, 1], [0, 0]]` for the 2-node rank-deficient RLS witness. -/
def rlsWitnessA (_ : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r _ ↦ if r = 0 then 1 else 0
/-- Entrywise evaluation of `rlsWitnessA`. -/
@[simp, grind =] theorem rlsWitnessA_apply (i r c : Fin 2) :
    rlsWitnessA i r c = if r = 0 then 1 else 0 := by rfl

/-- Dual perturbation matrices `B_i = [[1, -1], [0, 0]]` for the 2-node rank-deficient witness. -/
def rlsWitnessB (_ : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if r = 0 then (if c = 0 then 1 else -1) else 0
/-- Entrywise evaluation of `rlsWitnessB`. -/
@[simp, grind =] theorem rlsWitnessB_apply (i r c : Fin 2) :
    rlsWitnessB i r c = if r = 0 then (if c = 0 then 1 else -1) else 0 := by rfl

/-- Heterogeneous node observation vectors `y_{0,0} = (2, 0)` and `y_{1,0} = (0, 0)`. -/
def rlsWitnessY₀ (i : Fin 2) : NodeVec 2 :=
  WithLp.toLp 2 fun r : Fin 2 ↦ if i = 0 ∧ r = 0 then (2 : ℝ) else 0
/-- Coordinate evaluation of `rlsWitnessY₀`. -/
@[simp, grind =] theorem rlsWitnessY₀_apply (i r : Fin 2) :
    rlsWitnessY₀ i r = if i = 0 ∧ r = 0 then 2 else 0 := by rfl

private lemma rlsWitnessA_toEuclideanLin_apply (i : Fin 2) (x : NodeVec 2) (r : Fin 2) :
    (rlsWitnessA i).toEuclideanLin x r = if r = 0 then x 0 + x 1 else 0 := by
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma rlsWitnessB_toEuclideanLin_apply (i : Fin 2) (y : NodeVec 2) (r : Fin 2) :
    (rlsWitnessB i).toEuclideanLin y r = if r = 0 then y 0 - y 1 else 0 := by
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private lemma nodeVec2_norm_sq (v : NodeVec 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma rlsWitness_gradX_coord (i : Fin 2) (x y : NodeVec 2) (c : Fin 2) :
    rlsLocalGradX rlsWitnessA rlsWitnessB rlsWitnessY₀ i x y c =
      (x 0 + x 1) - (if i = 0 then (2 : ℝ) else 0) - (y 0 - y 1) := by
  fin_cases i <;> fin_cases c <;>
    simp [rlsLocalGradX_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma rlsWitness_gradY_coord (i : Fin 2) (x y : NodeVec 2) (c : Fin 2) :
    rlsLocalGradY rlsWitnessA rlsWitnessB rlsWitnessY₀ 2 i x y c =
      (if c = 0 then (1 : ℝ) else -1) *
        (-((x 0 + x 1) - (if i = 0 then (2 : ℝ) else 0) + (y 0 - y 1))) := by
  fin_cases i <;> fin_cases c <;>
    simp [rlsLocalGradY_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma rlsHessX_rlsWitness_eq :
    rlsHessX rlsWitnessA = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply]

private lemma rlsHessY_rlsWitness_eq :
    rlsHessY rlsWitnessB 2 = Matrix.of fun r c : Fin 2 ↦ if r = c then (1 : ℝ) else -1 := by
  ext r c; fin_cases r <;> fin_cases c <;> (simp [Matrix.mul_apply]; norm_num)

/-- Closed-form expression for the average saddle objective of the rank-deficient RLS witness. -/
theorem sumSaddle_rlsWitness_eq (x y : NodeVec 2) :
    sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x y =
      (1 / 2 : ℝ) * (x 0 + x 1 - (y 0 - y 1) - 1) ^ 2 - (y 0 - y 1) ^ 2 + 1 / 2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [sumSaddle_apply, Fin.sum_univ_two, rlsLocalObj_apply, rlsLocalObj_apply, nodeVec2_norm_sq,
    nodeVec2_norm_sq, nodeVec2_norm_sq, nodeVec2_norm_sq]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, rlsWitnessA_toEuclideanLin_apply,
    rlsWitnessB_toEuclideanLin_apply, rlsWitnessY₀_apply, h10, and_self, and_false, false_and,
    ↓reduceIte]; ring

/-- Coordinate formula for `sumGradX` on the rank-deficient RLS witness. -/
theorem sumGradX_rlsWitness_apply (x y : NodeVec 2) (c : Fin 2) :
    sumGradX (rlsLocalGradX rlsWitnessA rlsWitnessB rlsWitnessY₀) x y c =
      x 0 + x 1 - (y 0 - y 1) - 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [sumGradX_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Fin.sum_univ_two, rlsWitness_gradX_coord, rlsWitness_gradX_coord]
  simp only [h10, ↓reduceIte, smul_eq_mul]; ring

/-- Coordinate formula for `sumGradY` on the rank-deficient RLS witness. -/
theorem sumGradY_rlsWitness_apply (x y : NodeVec 2) (c : Fin 2) :
    sumGradY (rlsLocalGradY rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x y c =
      (if c = 0 then (1 : ℝ) else -1) * (-(x 0 + x 1 + (y 0 - y 1) - 1)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [sumGradY_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Fin.sum_univ_two, rlsWitness_gradY_coord, rlsWitness_gradY_coord]
  simp only [h10, ↓reduceIte, smul_eq_mul]; ring

/-- `rlsHessX rlsWitnessA` is singular (`det = 0`), has nontrivial kernel, and is not `PosDef`. -/
theorem det_rlsHessX_rlsWitness :
    (rlsHessX rlsWitnessA).det = 0 ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ rlsHessX rlsWitnessA *ᵥ v = 0) ∧
      ¬ (rlsHessX rlsWitnessA).PosDef := by
  let v : Fin 2 → ℝ := fun c ↦ if c = 0 then 1 else -1
  have hv : v ≠ 0 := fun h0 ↦ by simpa [v] using congr_fun h0 0
  have hmul : rlsHessX rlsWitnessA *ᵥ v = 0 := by
    rw [rlsHessX_rlsWitness_eq]; ext r
    fin_cases r <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨by rw [rlsHessX_rlsWitness_eq, Matrix.det_fin_two]; simp, ⟨v, hv, hmul⟩, fun hpd ↦ ?_⟩
  have hpos := hpd.dotProduct_mulVec_pos hv; rw [hmul, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- `rlsHessY rlsWitnessB 2` is singular (`det = 0`), has nontrivial kernel, and is not `PosDef`. -/
theorem det_rlsHessY_rlsWitness :
    (rlsHessY rlsWitnessB 2).det = 0 ∧
      (∃ w : Fin 2 → ℝ, w ≠ 0 ∧ rlsHessY rlsWitnessB 2 *ᵥ w = 0) ∧
      ¬ (rlsHessY rlsWitnessB 2).PosDef := by
  let w : Fin 2 → ℝ := fun _ ↦ 1
  have hw : w ≠ 0 := fun h0 ↦ by simpa [w] using congr_fun h0 0
  have hmul : rlsHessY rlsWitnessB 2 *ᵥ w = 0 := by
    rw [rlsHessY_rlsWitness_eq]; ext r
    fin_cases r <;> simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨by rw [rlsHessY_rlsWitness_eq, Matrix.det_fin_two]; norm_num, ⟨w, hw, hmul⟩, fun hpd ↦ ?_⟩
  have hpos := hpd.dotProduct_mulVec_pos hw; rw [hmul, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For every `y` and `0 < m`, the primal slice of the rank-deficient RLS witness is not
`m`-strongly convex on `univ`. -/
theorem not_strongConvexOn_rlsWitness_fst (y : NodeVec 2) {m : ℝ} (hm : 0 < m) :
    ¬ StrongConvexOn univ m
      (fun x ↦ sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x y) := by
  intro hsc
  let s : ℝ := y 0 - y 1 + 1
  let xStar : NodeVec 2 := WithLp.toLp 2 ![s, 0]
  let x₁ : NodeVec 2 := WithLp.toLp 2 ![s + 1, -1]
  have hmin : IsMinOn
      (fun x ↦ sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x y) univ xStar := by
    intro x _
    change sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) xStar y ≤
      sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x y
    rw [sumSaddle_rlsWitness_eq, sumSaddle_rlsWitness_eq]
    have h0 : xStar 0 + xStar 1 - (y 0 - y 1) - 1 = 0 := by simp [xStar, s]
    rw [h0]
    nlinarith [sq_nonneg (x 0 + x 1 - (y 0 - y 1) - 1)]
  have hle := hsc.half_mul_norm_sub_sq_le_of_isMin hmin x₁
  have heq : sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x₁ y -
      sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) xStar y = 0 := by
    rw [sumSaddle_rlsWitness_eq, sumSaddle_rlsWitness_eq]; simp [x₁, xStar, s]
  have hnorm : ‖x₁ - xStar‖ ^ 2 = 2 := by
    rw [nodeVec2_norm_sq]; simp [x₁, xStar]; norm_num
  change m / 2 * ‖x₁ - xStar‖ ^ 2 ≤
    sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x₁ y -
      sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) xStar y at hle
  rw [heq, hnorm] at hle; linarith

/-- For every `x` and `0 < m`, the dual slice of the rank-deficient RLS witness is not
`m`-strongly concave on `univ`. -/
theorem not_strongConcaveOn_rlsWitness_snd (x : NodeVec 2) {m : ℝ} (hm : 0 < m) :
    ¬ StrongConcaveOn univ m
      (fun y ↦ sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x y) := by
  rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg]
  intro hsc
  let u : ℝ := 1 - (x 0 + x 1)
  let yStar : NodeVec 2 := WithLp.toLp 2 ![u, 0]
  let y₁ : NodeVec 2 := WithLp.toLp 2 ![u + 1, 1]
  have hcompl : ∀ y : NodeVec 2,
      -sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x y =
        (1 / 2 : ℝ) * (x 0 + x 1 + (y 0 - y 1) - 1) ^ 2 - (x 0 + x 1 - 1) ^ 2 - 1 / 2 := fun y ↦ by
    rw [sumSaddle_rlsWitness_eq]; ring
  have hmin : IsMinOn
      (fun y ↦ -sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x y) univ yStar := by
    intro y _
    change -sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x yStar ≤
      -sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x y
    rw [hcompl yStar, hcompl y]
    have h0 : x 0 + x 1 + (yStar 0 - yStar 1) - 1 = 0 := by simp [yStar, u]
    rw [h0]
    nlinarith [sq_nonneg (x 0 + x 1 + (y 0 - y 1) - 1)]
  have hle := hsc.half_mul_norm_sub_sq_le_of_isMin hmin y₁
  have heq : (-sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x y₁) -
      (-sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x yStar) = 0 := by
    rw [hcompl y₁, hcompl yStar]; simp [y₁, yStar, u]
  have hnorm : ‖y₁ - yStar‖ ^ 2 = 2 := by
    rw [nodeVec2_norm_sq]; simp [y₁, yStar]; norm_num
  change m / 2 * ‖y₁ - yStar‖ ^ 2 ≤
    (-sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x y₁) -
      (-sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x yStar) at hle
  rw [heq, hnorm] at hle; linarith

/-- Both singular Hessians `rlsHessX rlsWitnessA` and `rlsHessY rlsWitnessB 2` have smallest
strictly positive eigenvalue equal to `2`. -/
theorem smallestPosEigenvalue_rlsWitness :
    smallestPosEigenvalue (posSemidef_rlsHessX rlsWitnessA).isHermitian = 2 ∧
      smallestPosEigenvalue
        (posSemidef_rlsHessY rlsWitnessB (by norm_num : (1 : ℝ) < 2)).isHermitian = 2 := by
  refine ⟨smallestPosEigenvalue_eq_of_mul_self_eq_smul _ zero_lt_two ?_ ?_,
    smallestPosEigenvalue_eq_of_mul_self_eq_smul _ zero_lt_two ?_ ?_⟩
  · rw [rlsHessX_rlsWitness_eq]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply]
  · intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [rlsHessX_rlsWitness_eq] at h00; simp at h00
  · rw [rlsHessY_rlsWitness_eq]
    ext r c; fin_cases r <;> fin_cases c <;> (simp [Matrix.mul_apply]; norm_num)
  · intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [rlsHessY_rlsWitness_eq] at h00; simp at h00

/-- Local block smoothness of the 2-node rank-deficient RLS witness (`α = 2 > 1`). -/
theorem isLocalBlockSmoothFamily_rlsWitness :
    IsLocalBlockSmoothFamily (rlsLipXX rlsWitnessA) (rlsLipXY rlsWitnessA rlsWitnessB)
      (rlsLipYX rlsWitnessA rlsWitnessB) (rlsLipYY rlsWitnessB 2)
      (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2)
      (rlsLocalGradX rlsWitnessA rlsWitnessB rlsWitnessY₀)
      (rlsLocalGradY rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) :=
  isLocalBlockSmoothFamily_rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ one_lt_two

/-- The 2-node rank-deficient RLS witness satisfies `IsTwoSidedPL 2 2`. -/
theorem isTwoSidedPL_rlsWitness :
    IsTwoSidedPL 2 2 (sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2))
      (sumGradX (rlsLocalGradX rlsWitnessA rlsWitnessB rlsWitnessY₀))
      (sumGradY (rlsLocalGradY rlsWitnessA rlsWitnessB rlsWitnessY₀ 2)) := by
  rw [isTwoSidedPL_iff]
  obtain ⟨hX, hY⟩ := smallestPosEigenvalue_rlsWitness
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · simpa only [hX] using isPolyakLojasiewicz_rlsObj_fst rlsWitnessA rlsWitnessB rlsWitnessY₀ 2 y
  · simpa only [hY] using
      isPolyakLojasiewicz_neg_rlsObj_snd rlsWitnessA rlsWitnessB rlsWitnessY₀ one_lt_two x

/-- Closed-form primal envelope `(x 0 + x 1 - 1) ^ 2 + 1 / 2` and minimum value `1 / 2` for the
rank-deficient RLS witness. -/
theorem primalEnvelope_rlsWitness_eq (x : NodeVec 2) :
    primalEnvelope (sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2)) x =
      (x 0 + x 1 - 1) ^ 2 + 1 / 2 := by
  let yStar : NodeVec 2 := WithLp.toLp 2 ![1 - (x 0 + x 1), 0]
  have hy : sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) x yStar =
      primalEnvelope (sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2)) x := by
    rw [apply_eq_primalEnvelope_iff_gradY_eq_zero
      isLocalBlockSmoothFamily_rlsWitness.isBlockSmooth_sumSaddle isTwoSidedPL_rlsWitness]
    ext c; rw [sumGradY_rlsWitness_apply]; fin_cases c <;> simp [yStar]
  rw [← hy, sumSaddle_rlsWitness_eq]; simp [yStar]; ring

/-- At every primal optimum `xStar` (`xStar 0 + xStar 1 = 1`) and dual maximizer `yStar` at `xStar`,
the stacked local `x`-gradient has heterogeneous non-zero norm equal to `2`. -/
theorem norm_stackedGradX_rlsWitness_eq_two {xStar yStar : NodeVec 2}
    (hx : primalEnvelope (sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2)) xStar =
      1 / 2)
    (hy : sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) xStar yStar = 1 / 2) :
    ‖stackedGradX (rlsLocalGradX rlsWitnessA rlsWitnessB rlsWitnessY₀)
      (consensusLift 2 xStar) (consensusLift 2 yStar)‖ = 2 := by
  have hx1 : xStar 0 + xStar 1 = 1 := by
    rw [primalEnvelope_rlsWitness_eq] at hx
    have hsq : (xStar 0 + xStar 1 - 1) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.1 hsq]
  have hy0 : yStar 0 - yStar 1 = 0 := by
    rw [sumSaddle_rlsWitness_eq, hx1] at hy
    have hsq : (yStar 0 - yStar 1) ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.1 hsq
  have hsq_norm : ‖stackedGradX (rlsLocalGradX rlsWitnessA rlsWitnessB rlsWitnessY₀)
      (consensusLift 2 xStar) (consensusLift 2 yStar)‖ ^ 2 = 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, nodeVec2_norm_sq, nodeVec2_norm_sq]
    simp only [stackedGradX_apply, consensusLift_apply, rlsWitness_gradX_coord, hx1, hy0,
      Fin.isValue, ↓reduceIte, one_ne_zero]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_two).1 hsq_norm

/-- At every primal optimum `xStar` (`xStar 0 + xStar 1 = 1`) and dual maximizer `yStar` at `xStar`,
the stacked local `y`-gradient has heterogeneous non-zero norm equal to `2`. -/
theorem norm_stackedGradY_rlsWitness_eq_two {xStar yStar : NodeVec 2}
    (hx : primalEnvelope (sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2)) xStar =
      1 / 2)
    (hy : sumSaddle (rlsLocalObj rlsWitnessA rlsWitnessB rlsWitnessY₀ 2) xStar yStar = 1 / 2) :
    ‖stackedGradY (rlsLocalGradY rlsWitnessA rlsWitnessB rlsWitnessY₀ 2)
      (consensusLift 2 xStar) (consensusLift 2 yStar)‖ = 2 := by
  have hx1 : xStar 0 + xStar 1 = 1 := by
    rw [primalEnvelope_rlsWitness_eq] at hx
    have hsq : (xStar 0 + xStar 1 - 1) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.1 hsq]
  have hy0 : yStar 0 - yStar 1 = 0 := by
    rw [sumSaddle_rlsWitness_eq, hx1] at hy
    have hsq : (yStar 0 - yStar 1) ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.1 hsq
  have hsq_norm : ‖stackedGradY (rlsLocalGradY rlsWitnessA rlsWitnessB rlsWitnessY₀ 2)
      (consensusLift 2 xStar) (consensusLift 2 yStar)‖ ^ 2 = 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, nodeVec2_norm_sq, nodeVec2_norm_sq]
    simp only [stackedGradY_apply, consensusLift_apply, rlsWitness_gradY_coord, hx1, hy0,
      Fin.isValue, ↓reduceIte, one_ne_zero]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_two).1 hsq_norm

end RankDeficientWitness

end Papers.arxiv_2210_03810
