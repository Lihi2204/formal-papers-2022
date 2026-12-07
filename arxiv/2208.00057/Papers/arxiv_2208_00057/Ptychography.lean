module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J. Brust, Zichao (Wendy) Di,
   Sven Leyffer, Cosmin G. Petra, "Compact representations of structured BFGS matrices",
   arXiv:2208.00057 (v1), https://arxiv.org/abs/2208.00057, DOI:
   https://doi.org/10.1007/s10589-021-00297-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2208_00057.Algorithms

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ptychographic Phase Retrieval Structured Objective, Wirtinger Calculus, and Block Hessian

This module formalizes under standard Lean axioms the amplitude-based ptychographic phase
retrieval optimization problem and its realified first- and second-order calculus structure from
Experiment V of Brust, Di, Leyffer, and Petra, connecting the complex-domain objective directly to
the structured quasi-Newton secant vectors, the canonical two-dimensional discrete Fourier
transform (`Matrix.unitaryDFT2D` and `Matrix.unitaryDFT2DFlat`), and the known-Hessian block
decomposition.

## Main declarations

* **Realification and known second-derivative matrix**:
  `Papers.arxiv_2208_00057.vecR`, `Papers.arxiv_2208_00057.vecRLinearEquiv`, and
  `Papers.arxiv_2208_00057.ptychographyKnownK`, together with symmetry
  (`isSymm_ptychographyKnownK`), quadratic-form identities (`dotProduct_ptychographyKnownK_mulVec`,
  `dotProduct_ptychographyKnownK_mulVec_of_im_eq_zero`), positive semidefiniteness
  (`posSemidef_ptychographyKnownK`), diagonal `O(n)` specializations for column-orthogonal and
  diagonal illumination probes (`ptychographyKnownK_eq_diagonal_of_colOrtho`,
  `ptychographyKnownK_diagonal`), and structured secant recovery
  (`sbfgsSecantVec_ptychographyKnownK`).
* **Amplitude-based ptychographic objective**:
  `Papers.arxiv_2208_00057.ptychographyResidual` and
  `Papers.arxiv_2208_00057.ptychographyMisfit`, with nonnegativity (`ptychographyMisfit_nonneg`)
  and squared-residual dot-product representation (`ptychographyMisfit_eq_sum_dotProduct`).
* **Wirtinger Jacobian, complex gradient, and realified Fréchet gradient**:
  `Papers.arxiv_2208_00057.ptychographyResidualJac` and
  `Papers.arxiv_2208_00057.ptychographyGrad`, linked by the Wirtinger factor-of-2 identity
  `ptychographyGrad_eq_two_smul_jac_adj`, exact realified Fréchet differentiability
  `hasFDerivAt_ptychographyMisfit`, and structured gradient secant recovery
  `sbfgsSecantVec_ptychographyGrad`.
* **Auxiliary matrices, repaired full block Hessian, and exact second Fréchet derivative**:
  `Papers.arxiv_2208_00057.ptychographyT1`, `Papers.arxiv_2208_00057.ptychographyT2`,
  `Papers.arxiv_2208_00057.ptychographyUnknownH`, and
  `Papers.arxiv_2208_00057.ptychographyHessian`, with Hermitian/complex-symmetric properties
  (`conjTranspose_ptychographyT1`, `transpose_ptychographyT2`), additive known-plus-unknown
  splitting (`ptychographyHessian_eq_knownK_add_unknown`), symmetry (`isSymm_ptychographyHessian`),
  and exact realified second Fréchet derivative (`hasFDerivAt_ptychographyGrad`,
  `hasFDerivAt_ptychographyGrad_diagonal`, `hasFDerivAt_ptychographyGrad_unitaryDFT2D`,
  `hasFDerivAt_ptychographyGrad_unitaryDFT2DFlat`, and
  `hasFDerivAt_ptychographyGrad_unitaryDFT2DFlat_diagonal`).
* **Compiled Hessian display counterexample**:
  `Papers.arxiv_2208_00057.erratum3_ptychography_hessian_display`.

## Source correspondence

* Section 4.5 (`main_coap.tex` lines 2043–2091 and 2155–2171):
  amplitude-based ptychography objective Eq. (24) (`ptychographyResidual`,
  `ptychographyMisfit`), Wirtinger Jacobian and gradient (`ptychographyResidualJac`,
  `ptychographyGrad`, `hasFDerivAt_ptychographyMisfit`), auxiliary matrices $T_{1,j}, T_{2,j}$ and
  block Hessian decomposition $H = K + U(z)$ (`ptychographyT1`, `ptychographyT2`,
  `ptychographyKnownK`, `ptychographyUnknownH`, `ptychographyHessian`,
  `hasFDerivAt_ptychographyGrad`, `hasFDerivAt_ptychographyGrad_unitaryDFT2DFlat`,
  `hasFDerivAt_ptychographyGrad_unitaryDFT2DFlat_diagonal`), and realified S-BFGS secant vectors
  (`vecR`, `sbfgsSecantVec_ptychographyGrad`).

## Formalization notes

* Section 4.5 (`main_coap.tex` line 171 `\newcommand{\hf}{}` and lines 2075–2080): in the displayed
  $2 \times 2$ block Hessian $H$, the empty macro `\hf` omits the scalar factor $1/2$ on the
  $T_{1,j}$ and $T_{2,j}$ blocks, and the $(2, 1)$ block writes $\mathfrak{Im}(T_{1,j}^*) +
  \mathfrak{Im}(T_{2,j}^*)$ with conjugate transpose $*$ rather than real transpose $T$
  ($\mathfrak{Im}(T_{1,j}^T) + \mathfrak{Im}(T_{2,j}^T) = -\mathfrak{Im}(T_{1,j}) +
  \mathfrak{Im}(T_{2,j})$). Because $T_{1,j}$ is Hermitian and $T_{2,j}$ is complex-symmetric,
  using conjugate transposes negates the $(2, 1)$ block and breaks symmetry of the real Hessian.
  The theorem `erratum3_ptychography_hessian_display` demonstrates both discrepancies on the
  canonical row-major vectorized $2 \times 2$ two-dimensional discrete Fourier operator
  `Matrix.unitaryDFT2DFlat 2 2` ($\mathbb{C}^{2^2} \to \mathbb{C}^{2^2}$) and a diagonal
  illumination probe, and `hasFDerivAt_ptychographyGrad` proves the repaired symmetric block
  Hessian formula.
-/

public section

namespace Papers.arxiv_2208_00057

open scoped Matrix ComplexOrder

/-! ### Realification and Known Second-Derivative Matrix -/

section RealificationAndKnownK

/-- Realification map $\mathrm{vecR}(z) = [\mathrm{Re}(z)^T, \mathrm{Im}(z)^T]^T$ on `ν ⊕ ν → ℝ`. -/
@[expose]
def vecR {ν : Type*} (z : ν → ℂ) : ν ⊕ ν → ℝ :=
  Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)

/-- Definitional unfolding of `vecR`. -/
theorem vecR_def {ν : Type*} (z : ν → ℂ) :
    vecR z = Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) := rfl

@[simp, grind =]
theorem vecR_inl {ν : Type*} (z : ν → ℂ) (i : ν) : vecR z (Sum.inl i) = (z i).re := rfl

@[simp, grind =]
theorem vecR_inr {ν : Type*} (z : ν → ℂ) (i : ν) : vecR z (Sum.inr i) = (z i).im := rfl

/-- Real-linear isomorphism `(ν → ℂ) ≃ₗ[ℝ] (ν ⊕ ν → ℝ)` induced by `vecR`. -/
@[expose]
def vecRLinearEquiv {ν : Type*} : (ν → ℂ) ≃ₗ[ℝ] (ν ⊕ ν → ℝ) where
  toFun := vecR
  invFun x := fun i ↦ ⟨x (Sum.inl i), x (Sum.inr i)⟩
  map_add' _ _ := by ext (i | i) <;> simp
  map_smul' _ _ := by ext (i | i) <;> simp
  left_inv _ := by ext _; exact Complex.ext rfl rfl
  right_inv _ := by ext (i | i) <;> rfl

@[simp, grind =]
theorem vecRLinearEquiv_apply {ν : Type*} (z : ν → ℂ) : vecRLinearEquiv z = vecR z := rfl

@[simp, grind =]
theorem vecRLinearEquiv_symm_apply {ν : Type*} (x : ν ⊕ ν → ℝ) (i : ν) :
    vecRLinearEquiv.symm x i = ⟨x (Sum.inl i), x (Sum.inr i)⟩ := rfl

/-- Known constant second-derivative block matrix
$K = \sum_{j \in J}
  \begin{bmatrix} \mathrm{Re}(Q_j^* Q_j) & 0 \\ 0 & \mathrm{Re}(Q_j^* Q_j) \end{bmatrix}$
on `ν ⊕ ν → ℝ` for ptychographic phase retrieval. -/
@[expose]
def ptychographyKnownK {J μ ν : Type*} [Fintype J] [Fintype μ]
    (Q : J → Matrix μ ν ℂ) : Matrix (ν ⊕ ν) (ν ⊕ ν) ℝ :=
  ∑ j : J, Matrix.fromBlocks (((Q j)ᴴ * Q j).map Complex.re) 0 0 (((Q j)ᴴ * Q j).map Complex.re)

/-- Definitional unfolding of `ptychographyKnownK`. -/
theorem ptychographyKnownK_def {J μ ν : Type*} [Fintype J] [Fintype μ]
    (Q : J → Matrix μ ν ℂ) :
    ptychographyKnownK Q =
      ∑ j : J,
        Matrix.fromBlocks (((Q j)ᴴ * Q j).map Complex.re) 0 0 (((Q j)ᴴ * Q j).map Complex.re) :=
  rfl

private lemma isSymm_map_re_conjTranspose_mul {μ ν : Type*} [Fintype μ] (A : Matrix μ ν ℂ) :
    ((Aᴴ * A).map Complex.re).IsSymm := by
  refine Matrix.IsSymm.ext fun i k ↦ ?_
  have hH : (Aᴴ * A)ᴴ = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hik : star ((Aᴴ * A) k i) = (Aᴴ * A) i k := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH i) k
  simpa [Matrix.map_apply] using congr_arg Complex.re hik

private lemma dotProduct_map_re_conjTranspose_mul_real {μ ν : Type*} [Fintype μ] [Fintype ν]
    (A : Matrix μ ν ℂ) (u : ν → ℝ) :
    u ⬝ᵥ (((Aᴴ * A).map Complex.re) *ᵥ u) =
      ∑ a : μ, Complex.normSq ((A *ᵥ fun i ↦ (u i : ℂ)) a) := by
  have hnorm : ∀ a : μ,
      Complex.normSq ((A *ᵥ fun i ↦ (u i : ℂ)) a) =
        ∑ i : ν, ∑ k : ν, u i * (star (A a i) * A a k).re * u k := fun a ↦ by
    have hconj : ∀ w : ℂ, Complex.normSq w = (star w * w).re := fun w ↦ by
      rw [← Complex.ofReal_re (Complex.normSq w), Complex.normSq_eq_conj_mul_self, Complex.star_def]
    have hexp :
        (star ((A *ᵥ fun i ↦ (u i : ℂ)) a) * (A *ᵥ fun i ↦ (u i : ℂ)) a) =
          ∑ i : ν, ∑ k : ν, ((u i * u k : ℝ) : ℂ) * (star (A a i) * A a k) := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Complex.star_def,
        Complex.conj_ofReal, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.ofReal_mul]; ring
    rw [hconj, hexp, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.re_ofReal_mul]; ring
  simp_rw [hnorm]; rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `ptychographyKnownK Q` is symmetric for every family of complex probe matrices `Q`. -/
theorem isSymm_ptychographyKnownK {J μ ν : Type*} [Fintype J] [Fintype μ]
    (Q : J → Matrix μ ν ℂ) : (ptychographyKnownK Q).IsSymm := by
  rw [ptychographyKnownK_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    (isSymm_map_re_conjTranspose_mul (Q j)).eq]

private lemma sum_elim_dotProduct {ν : Type*} [Fintype ν] (u₁ u₂ w₁ w₂ : ν → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim w₁ w₂ = u₁ ⬝ᵥ w₁ + u₂ ⬝ᵥ w₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Quadratic form identity for `ptychographyKnownK Q` on any `x : ν ⊕ ν → ℝ`. -/
theorem dotProduct_ptychographyKnownK_mulVec {J μ ν : Type*}
    [Fintype J] [Fintype μ] [Fintype ν]
    (Q : J → Matrix μ ν ℂ) (x : ν ⊕ ν → ℝ) :
    x ⬝ᵥ (ptychographyKnownK Q *ᵥ x) =
      ∑ j : J, ∑ a : μ,
        (Complex.normSq ((Q j *ᵥ fun i ↦ (x (Sum.inl i) : ℂ)) a) +
          Complex.normSq ((Q j *ᵥ fun i ↦ (x (Sum.inr i) : ℂ)) a)) := by
  set u : ν → ℝ := fun i ↦ x (Sum.inl i)
  set v : ν → ℝ := fun i ↦ x (Sum.inr i)
  have hx : x = Sum.elim u v := by ext (i | i) <;> rfl
  rw [ptychographyKnownK_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set M := ((Q j)ᴴ * Q j).map Complex.re
  have hmul : Matrix.fromBlocks M 0 0 M *ᵥ Sum.elim u v = Sum.elim (M *ᵥ u) (M *ᵥ v) := by
    rw [Matrix.fromBlocks_mulVec]; simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
  conv_lhs => rw [hx]
  rw [hmul, sum_elim_dotProduct, dotProduct_map_re_conjTranspose_mul_real (Q j) u,
    dotProduct_map_re_conjTranspose_mul_real (Q j) v, ← Finset.sum_add_distrib]

/-- **Positive semidefiniteness of `ptychographyKnownK Q`** for any `Q : J → Matrix μ ν ℂ`. -/
theorem posSemidef_ptychographyKnownK {J μ ν : Type*} [Fintype J] [Fintype μ] [Finite ν]
    (Q : J → Matrix μ ν ℂ) : (ptychographyKnownK Q).PosSemidef := by
  cases nonempty_fintype ν
  classical
  have hHerm : (ptychographyKnownK Q).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_ptychographyKnownK Q)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  rw [star_trivial, dotProduct_ptychographyKnownK_mulVec]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- When each `(Q j)ᴴ * Q j` has purely real entries, `x ⬝ᵥ (ptychographyKnownK Q *ᵥ x) =
∑ j, ∑ a, Complex.normSq ((Q j *ᵥ vecRLinearEquiv.symm x) a)`. -/
theorem dotProduct_ptychographyKnownK_mulVec_of_im_eq_zero {J μ ν : Type*}
    [Fintype J] [Fintype μ] [Fintype ν]
    {Q : J → Matrix μ ν ℂ} (him : ∀ j i k, (((Q j)ᴴ * Q j) i k).im = 0)
    (x : ν ⊕ ν → ℝ) :
    x ⬝ᵥ (ptychographyKnownK Q *ᵥ x) =
      ∑ j : J, ∑ a : μ, Complex.normSq ((Q j *ᵥ vecRLinearEquiv.symm x) a) := by
  rw [dotProduct_ptychographyKnownK_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set u : ν → ℝ := fun i ↦ x (Sum.inl i)
  set v : ν → ℝ := fun i ↦ x (Sum.inr i)
  have hz : ∀ a : μ,
      (Q j *ᵥ vecRLinearEquiv.symm x) a =
        (Q j *ᵥ fun i ↦ (u i : ℂ)) a + Complex.I * (Q j *ᵥ fun i ↦ (v i : ℂ)) a := fun a ↦ by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : vecRLinearEquiv.symm x i = (u i : ℂ) + Complex.I * (v i : ℂ) := by
      apply Complex.ext <;> simp [u, v]
    rw [hsplit]; ring
  have hcross :
      ∑ a : μ, ((star ((Q j *ᵥ fun i ↦ (u i : ℂ)) a) * (Q j *ᵥ fun i ↦ (v i : ℂ)) a).im) = 0 := by
    have hexpand : ∀ a : μ,
        (star ((Q j *ᵥ fun i ↦ (u i : ℂ)) a) * (Q j *ᵥ fun i ↦ (v i : ℂ)) a).im =
          ∑ i : ν, ∑ k : ν, u i * (star (Q j a i) * Q j a k).im * v k := fun a ↦ by
      have hexp :
          star ((Q j *ᵥ fun i ↦ (u i : ℂ)) a) * (Q j *ᵥ fun i ↦ (v i : ℂ)) a =
            ∑ i : ν, ∑ k : ν, ((u i * v k : ℝ) : ℂ) * (star (Q j a i) * Q j a k) := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Complex.star_def,
          Complex.conj_ofReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.ofReal_mul]; ring
      rw [hexp, Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.im_ofReal_mul]; ring
    simp_rw [hexpand]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hik : ∑ a : μ, (star (Q j a i) * Q j a k).im = (((Q j)ᴴ * Q j) i k).im := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.im_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hik, him j i k, mul_zero, zero_mul]
  have hpt : ∀ a : μ,
      Complex.normSq ((Q j *ᵥ vecRLinearEquiv.symm x) a) =
        Complex.normSq ((Q j *ᵥ fun i ↦ (u i : ℂ)) a) +
          Complex.normSq ((Q j *ᵥ fun i ↦ (v i : ℂ)) a) -
          2 * (star ((Q j *ᵥ fun i ↦ (u i : ℂ)) a) * (Q j *ᵥ fun i ↦ (v i : ℂ)) a).im := fun a ↦ by
    rw [hz a]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcross, mul_zero, sub_zero]

/-- **Diagonal `O(n)` structure of `ptychographyKnownK` for column-orthogonal probes**: when
`((Q j)ᴴ * Q j) i k = 0` for `i ≠ k`, `ptychographyKnownK Q` is diagonal and satisfies the exact
complex `normSq` quadratic form identity. -/
theorem ptychographyKnownK_eq_diagonal_of_colOrtho {J μ ν : Type*}
    [Fintype J] [Fintype μ] [Fintype ν] [DecidableEq ν]
    {Q : J → Matrix μ ν ℂ} (horth : ∀ j i k, i ≠ k → ((Q j)ᴴ * Q j) i k = 0) :
    let w : ν → ℝ := fun i ↦ ∑ j : J, ∑ a : μ, Complex.normSq (Q j a i)
    ptychographyKnownK Q = Matrix.diagonal (Sum.elim w w) ∧
      ∀ x : ν ⊕ ν → ℝ,
        x ⬝ᵥ (ptychographyKnownK Q *ᵥ x) =
          ∑ j : J, ∑ a : μ, Complex.normSq ((Q j *ᵥ vecRLinearEquiv.symm x) a) := by
  intro w
  have him : ∀ j i k, (((Q j)ᴴ * Q j) i k).im = 0 := fun j i k ↦ by
    by_cases hik : i = k
    · subst hik
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.im_sum,
        ← Complex.normSq_eq_conj_mul_self]
    · rw [horth j i k hik, Complex.zero_im]
  refine ⟨?_, dotProduct_ptychographyKnownK_mulVec_of_im_eq_zero him⟩
  have hdiag_re : ∀ j i, (((Q j)ᴴ * Q j) i i).re = ∑ a : μ, Complex.normSq (Q j a i) := fun j i ↦ by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      ← Complex.normSq_eq_conj_mul_self]
  ext (i | i) (k | k)
  · simp only [ptychographyKnownK_def, Matrix.sum_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.map_apply]
    by_cases hik : i = k
    · subst hik; simp [w, hdiag_re]
    · simp [hik, horth _ i k hik]
  · simp [ptychographyKnownK_def, Matrix.sum_apply]
  · simp [ptychographyKnownK_def, Matrix.sum_apply]
  · simp only [ptychographyKnownK_def, Matrix.sum_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.map_apply]
    by_cases hik : i = k
    · subst hik; simp [w, hdiag_re]
    · simp [hik, horth _ i k hik]

/-- Diagonal specialization when each illumination probe `Q j = Matrix.diagonal (p j)` is diagonal.
-/
theorem ptychographyKnownK_diagonal {J ν : Type*} [Fintype J] [Fintype ν] [DecidableEq ν]
    (p : J → ν → ℂ) :
    let w : ν → ℝ := fun i ↦ ∑ j : J, Complex.normSq (p j i)
    ptychographyKnownK (fun j ↦ Matrix.diagonal (p j)) = Matrix.diagonal (Sum.elim w w) := by
  intro w
  have horth : ∀ j (i k : ν), i ≠ k →
      ((Matrix.diagonal (p j))ᴴ * Matrix.diagonal (p j)) i k = 0 := fun j i k hik ↦ by
    simp [Matrix.mul_apply, Matrix.diagonal_apply, hik]
  rw [(ptychographyKnownK_eq_diagonal_of_colOrtho horth).1]
  congr 1
  ext (i | i) <;>
    · simp only [Sum.elim_inl, Sum.elim_inr, w]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [Matrix.diagonal_apply_ne _ hai])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp

/-- **Structured secant identity for ptychographic phase retrieval**: setting
$\widehat{u}_k = y_k - K s_k$ yields $u_k = \widehat{u}_k + K s_k = y_k$. -/
theorem sbfgsSecantVec_ptychographyKnownK {J μ ν : Type*}
    [Fintype J] [Fintype μ] [Fintype ν]
    (Q : J → Matrix μ ν ℂ) (s y : ν ⊕ ν → ℝ) :
    sbfgsSecantVec (ptychographyKnownK Q) s (y - ptychographyKnownK Q *ᵥ s) = y := by
  rw [sbfgsSecantVec_def, add_sub_cancel]

end RealificationAndKnownK

/-! ### Amplitude-Based Ptychographic Objective -/

section Objective

/-- Amplitude residual vector $r_j(z) = |\mathcal{F} Q_j z| - d_j$ for the $j$-th illumination
probe, where $d_j = \sqrt{\mathbf{d}_j}$ denotes the measured amplitude data. -/
@[expose]
noncomputable def ptychographyResidual {μ ν : Type*} [Fintype μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) : μ → ℝ :=
  fun a ↦ ‖((F * Qj) *ᵥ z) a‖ - dj a

/-- Definitional unfolding of `ptychographyResidual`. -/
theorem ptychographyResidual_def {μ ν : Type*} [Fintype μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) :
    ptychographyResidual F Qj dj z = fun a ↦ ‖((F * Qj) *ᵥ z) a‖ - dj a := rfl

/-- Evaluating `ptychographyResidual` at detector pixel `a`. -/
@[simp, grind =]
theorem ptychographyResidual_apply {μ ν : Type*} [Fintype μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) (a : μ) :
    ptychographyResidual F Qj dj z a = ‖((F * Qj) *ᵥ z) a‖ - dj a := rfl

/-- Amplitude-based ptychographic phase retrieval objective
$f(z) = \frac{1}{2} \sum_{j \in J} \| |\mathcal{F} Q_j z| - d_j \|_2^2$. -/
@[expose]
noncomputable def ptychographyMisfit {J μ ν : Type*} [Fintype J] [Fintype μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : J, ∑ a : μ, (ptychographyResidual F (Q j) (d j) z a) ^ 2

/-- Definitional unfolding of `ptychographyMisfit`. -/
theorem ptychographyMisfit_def {J μ ν : Type*} [Fintype J] [Fintype μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) :
    ptychographyMisfit F Q d z =
      (1 / 2 : ℝ) * ∑ j : J, ∑ a : μ, (ptychographyResidual F (Q j) (d j) z a) ^ 2 := rfl

/-- Nonnegativity of the amplitude-based ptychographic misfit objective. -/
theorem ptychographyMisfit_nonneg {J μ ν : Type*} [Fintype J] [Fintype μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) :
    0 ≤ ptychographyMisfit F Q d z := by
  rw [ptychographyMisfit_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Representation of `ptychographyMisfit` as $\frac{1}{2} \sum_{j \in J} r_j(z)^T r_j(z)$. -/
theorem ptychographyMisfit_eq_sum_dotProduct {J μ ν : Type*}
    [Fintype J] [Fintype μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) :
    ptychographyMisfit F Q d z =
      (1 / 2 : ℝ) *
        ∑ j : J,
          (ptychographyResidual F (Q j) (d j) z ⬝ᵥ ptychographyResidual F (Q j) (d j) z) := by
  rw [ptychographyMisfit_def]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [dotProduct, sq]

end Objective

/-! ### Wirtinger Jacobian, Complex Gradient, and Realified Fréchet Gradient -/

section WirtingerGradient

/-- Wirtinger holomorphic residual Jacobian
$J_j(z) = \frac{1}{2} \overline{\mathrm{diag}(z_j / |z_j|)} \mathcal{F} Q_j$ with
$z_j = \mathcal{F} Q_j z$. -/
@[expose]
noncomputable def ptychographyResidualJac {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (z : ν → ℂ) : Matrix μ ν ℂ :=
  (1 / 2 : ℂ) •
    (Matrix.diagonal (fun a ↦ star (((F * Qj) *ᵥ z) a / (‖((F * Qj) *ᵥ z) a‖ : ℂ))) * F * Qj)

/-- Definitional unfolding of `ptychographyResidualJac`. -/
theorem ptychographyResidualJac_def {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (z : ν → ℂ) :
    ptychographyResidualJac F Qj z =
      (1 / 2 : ℂ) •
        (Matrix.diagonal (fun a ↦ star (((F * Qj) *ᵥ z) a / (‖((F * Qj) *ᵥ z) a‖ : ℂ))) *
          F * Qj) := rfl

/-- Complex Euclidean gradient
$\nabla_z f(z) = \sum_{j \in J} Q_j^* \mathcal{F}^* \mathrm{diag}(z_j / |z_j|) (|z_j| - d_j)$
of `ptychographyMisfit`, normalized so that $\mathrm{vecR}(\nabla_z f(z))$ equals the real Fréchet
gradient of $x \mapsto f(\mathrm{vecR}^{-1}(x))$. -/
@[expose]
noncomputable def ptychographyGrad {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) : ν → ℂ :=
  ∑ j : J,
    ((Q j)ᴴ * Fᴴ *
        Matrix.diagonal (fun a ↦ (((F * Q j) *ᵥ z) a) / (‖((F * Q j) *ᵥ z) a‖ : ℂ))) *ᵥ
      (fun a ↦ (ptychographyResidual F (Q j) (d j) z a : ℂ))

/-- Definitional unfolding of `ptychographyGrad`. -/
theorem ptychographyGrad_def {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) :
    ptychographyGrad F Q d z =
      ∑ j : J,
        ((Q j)ᴴ * Fᴴ *
            Matrix.diagonal (fun a ↦ (((F * Q j) *ᵥ z) a) / (‖((F * Q j) *ᵥ z) a‖ : ℂ))) *ᵥ
          (fun a ↦ (ptychographyResidual F (Q j) (d j) z a : ℂ)) := rfl

/-- Wirtinger gradient identity $\nabla_z f(z) = 2 \sum_{j \in J} J_j(z)^* r_j(z)$ relating the
Euclidean complex gradient `ptychographyGrad` to the conjugate transpose of the
$\mathbb{C}\mathbb{R}$ Wirtinger Jacobian `ptychographyResidualJac`. -/
theorem ptychographyGrad_eq_two_smul_jac_adj {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) :
    ptychographyGrad F Q d z =
      (2 : ℂ) •
        ∑ j : J,
          (ptychographyResidualJac F (Q j) z)ᴴ *ᵥ
            (fun a ↦ (ptychographyResidual F (Q j) (d j) z a : ℂ)) := by
  rw [ptychographyGrad_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hadj :
      (ptychographyResidualJac F (Q j) z)ᴴ =
        (1 / 2 : ℂ) •
          ((Q j)ᴴ * Fᴴ *
            Matrix.diagonal (fun a ↦ (((F * Q j) *ᵥ z) a) / (‖((F * Q j) *ᵥ z) a‖ : ℂ))) := by
    rw [ptychographyResidualJac_def, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
    have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    have hstar :
        star (fun a ↦ star (((F * Q j) *ᵥ z) a / (‖((F * Q j) *ᵥ z) a‖ : ℂ))) =
          fun a ↦ (((F * Q j) *ᵥ z) a) / (‖((F * Q j) *ᵥ z) a‖ : ℂ) := by ext a; simp
    rw [h12, hstar, Matrix.mul_assoc]
  rw [hadj, Matrix.smul_mulVec, smul_smul]; norm_num

private noncomputable def mulVecRowCLM {μ ν : Type*} [Fintype ν]
    (M : Matrix μ ν ℂ) (a : μ) : (ν ⊕ ν → ℝ) →L[ℝ] ℂ :=
  ∑ i : ν,
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ν ⊕ ν ↦ ℝ) (Sum.inl i)).smulRight (M a i) +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ν ⊕ ν ↦ ℝ) (Sum.inr i)).smulRight
        (M a i * Complex.I))

private lemma mulVecRowCLM_apply {μ ν : Type*} [Fintype ν]
    (M : Matrix μ ν ℂ) (a : μ) (x : ν ⊕ ν → ℝ) :
    mulVecRowCLM M a x = (M *ᵥ vecRLinearEquiv.symm x) a := by
  simp only [mulVecRowCLM, sum_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsymm :
      vecRLinearEquiv.symm x i = (x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [Complex.real_smul, Complex.real_smul, hsymm]; ring

private lemma hasFDerivAt_mulVecRow {μ ν : Type*} [Fintype ν]
    (M : Matrix μ ν ℂ) (a : μ) (x₀ : ν ⊕ ν → ℝ) :
    HasFDerivAt (fun x : ν ⊕ ν → ℝ ↦ (M *ᵥ vecRLinearEquiv.symm x) a) (mulVecRowCLM M a) x₀ :=
  ((mulVecRowCLM M a).hasFDerivAt (x := x₀)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (mulVecRowCLM_apply M a x).symm)

private lemma hasFDerivAt_fintype_sum {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {f' : ι → E →L[ℝ] F} {x : E} (hf : ∀ i : ι, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i : ι, f i y) (∑ i : ι, f' i) x :=
  (HasFDerivAt.sum fun i _ ↦ hf i).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [Finset.sum_apply])

private lemma sqrt_re_sq_add_im_sq (w : ℂ) : √(w.re ^ 2 + w.im ^ 2) = ‖w‖ := by
  have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hsq, Real.sqrt_sq (norm_nonneg w)]

private noncomputable def complexNormFDerivCLM (w₀ : ℂ) : ℂ →L[ℝ] ℝ :=
  ‖w₀‖⁻¹ • (w₀.re • Complex.reCLM + w₀.im • Complex.imCLM)

private lemma complexNormFDerivCLM_apply (w₀ h : ℂ) :
    complexNormFDerivCLM w₀ h = (star w₀ * h).re / ‖w₀‖ := by
  simp only [complexNormFDerivCLM, smul_apply, add_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

private lemma hasFDerivAt_complex_norm {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖) (complexNormFDerivCLM w₀) w₀ := by
  have hre := (Complex.reCLM.hasFDerivAt (x := w₀)).pow 2
  have him := (Complex.imCLM.hasFDerivAt (x := w₀)).pow 2
  have hsq_ne : Complex.reCLM w₀ ^ 2 + Complex.imCLM w₀ ^ 2 ≠ 0 := by
    have hsq : w₀.re ^ 2 + w₀.im ^ 2 = ‖w₀‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simpa only [Complex.reCLM_apply, Complex.imCLM_apply, hsq] using
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hw₀)
  refine ((hre.fun_add him).sqrt hsq_ne |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [Complex.reCLM_apply, Complex.imCLM_apply, sqrt_re_sq_add_im_sq]
  · ext h
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, sqrt_re_sq_add_im_sq,
      complexNormFDerivCLM, smul_apply, add_apply, smul_eq_mul, nsmul_eq_mul]
    have hn : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀
    field_simp [hn]; norm_num; ring

private lemma vecR_dotProduct_eq_re_star_dotProduct {ν : Type*} [Fintype ν] (u v : ν → ℂ) :
    vecR u ⬝ᵥ vecR v = (star u ⬝ᵥ v).re := by
  rw [vecR_def, vecR_def, sum_elim_dotProduct]
  simp only [dotProduct, ← Finset.sum_add_distrib, Complex.re_sum, Pi.star_apply,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma re_star_conjTranspose_mulVec_dotProduct {μ ν : Type*} [Fintype μ] [Fintype ν]
    (A : Matrix μ ν ℂ) (w : μ → ℂ) (v : ν → ℂ) :
    (star (Aᴴ *ᵥ w) ⬝ᵥ v).re = (star w ⬝ᵥ (A *ᵥ v)).re := by
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
    star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Realified Fréchet gradient of `ptychographyMisfit`**: whenever every diffracted probe wave
entry $z_{j,a} = (\mathcal{F} Q_j z)_a$ is nonzero,
`x ↦ ptychographyMisfit F Q d (vecRLinearEquiv.symm x)` is Fréchet differentiable at `vecR z` with
gradient vector `vecR (ptychographyGrad F Q d z)`. -/
theorem hasFDerivAt_ptychographyMisfit {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ)
    (hz : ∀ j a, ((F * Q j) *ᵥ z) a ≠ 0) :
    HasFDerivAt (fun x : ν ⊕ ν → ℝ ↦ ptychographyMisfit F Q d (vecRLinearEquiv.symm x))
      (dotProductCLM (vecR (ptychographyGrad F Q d z))) (vecR z) := by
  have hsymm_z : vecRLinearEquiv.symm (vecR z) = z := vecRLinearEquiv.symm_apply_apply z
  have hterm : ∀ (j : J) (a : μ),
      HasFDerivAt
        (fun x : ν ⊕ ν → ℝ ↦ (ptychographyResidual F (Q j) (d j) (vecRLinearEquiv.symm x) a) ^ 2)
        (((2 : ℝ) * ptychographyResidual F (Q j) (d j) z a) •
          (complexNormFDerivCLM (((F * Q j) *ᵥ z) a) ∘L mulVecRowCLM (F * Q j) a))
        (vecR z) := fun j a ↦ by
    have hrow := hasFDerivAt_mulVecRow (F * Q j) a (vecR z)
    have hw₀ : (((F * Q j) *ᵥ vecRLinearEquiv.symm (vecR z)) a) ≠ 0 := by
      simpa only [hsymm_z] using hz j a
    have hnorm : HasFDerivAt (fun x : ν ⊕ ν → ℝ ↦ ‖((F * Q j) *ᵥ vecRLinearEquiv.symm x) a‖)
        (complexNormFDerivCLM (((F * Q j) *ᵥ z) a) ∘L mulVecRowCLM (F * Q j) a) (vecR z) := by
      simpa only [Function.comp_def, hsymm_z] using
        (hasFDerivAt_complex_norm hw₀).comp (vecR z) hrow
    have hres : HasFDerivAt
        (fun x : ν ⊕ ν → ℝ ↦ ptychographyResidual F (Q j) (d j) (vecRLinearEquiv.symm x) a)
        (complexNormFDerivCLM (((F * Q j) *ᵥ z) a) ∘L mulVecRowCLM (F * Q j) a) (vecR z) := by
      simpa only [ptychographyResidual_apply] using hnorm.sub_const (d j a)
    refine (hres.pow 2).congr_fderiv ?_
    ext v; simp only [hsymm_z, smul_apply, smul_eq_mul, nsmul_eq_mul]; ring
  have hmisfit :=
    (hasFDerivAt_fintype_sum fun j : J ↦ hasFDerivAt_fintype_sum fun a : μ ↦ hterm j a).const_mul
      (1 / 2 : ℝ)
  refine (hmisfit.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v; rw [dotProductCLM_apply]
  have hv : vecR (vecRLinearEquiv.symm v) = v := vecRLinearEquiv.apply_symm_apply v
  let gterm (j : J) : ν → ℂ :=
    ((Q j)ᴴ * Fᴴ * Matrix.diagonal (fun a ↦ (((F * Q j) *ᵥ z) a) / (‖((F * Q j) *ᵥ z) a‖ : ℂ))) *ᵥ
      (fun a ↦ (ptychographyResidual F (Q j) (d j) z a : ℂ))
  have hmap_sum : vecR (ptychographyGrad F Q d z) = ∑ j : J, vecR (gterm j) := by
    rw [ptychographyGrad_def, ← vecRLinearEquiv_apply, map_sum]; rfl
  rw [hmap_sum, sum_dotProduct]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    mulVecRowCLM_apply, complexNormFDerivCLM_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set wj : μ → ℂ := fun a ↦
    ((((F * Q j) *ᵥ z) a) / (‖((F * Q j) *ᵥ z) a‖ : ℂ)) *
      (ptychographyResidual F (Q j) (d j) z a : ℂ)
  have hdiag_vec : gterm j = (F * Q j)ᴴ *ᵥ wj := by
    dsimp only [gterm]; rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
    congr 1; ext a; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, wj]
  rw [hdiag_vec, ← hv, vecR_dotProduct_eq_re_star_dotProduct,
    re_star_conjTranspose_mulVec_dotProduct]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hv]
  simp only [wj, div_eq_mul_inv, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Structured BFGS gradient secant identity for ptychography**: for any iterates `z₀, z₁`,
defining `s = vecR z₁ - vecR z₀`, `y = vecR (ptychographyGrad F Q d z₁) -
vecR (ptychographyGrad F Q d z₀)`, and `uHat = y - ptychographyKnownK Q *ᵥ s` yields
`sbfgsSecantVec (ptychographyKnownK Q) s uHat = y`. -/
theorem sbfgsSecantVec_ptychographyGrad {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z₀ z₁ : ν → ℂ) :
    let s := vecR z₁ - vecR z₀
    let y := vecR (ptychographyGrad F Q d z₁) - vecR (ptychographyGrad F Q d z₀)
    let uHat := y - ptychographyKnownK Q *ᵥ s
    sbfgsSecantVec (ptychographyKnownK Q) s uHat =
      vecR (ptychographyGrad F Q d z₁) - vecR (ptychographyGrad F Q d z₀) := by
  intro s y uHat
  exact sbfgsSecantVec_ptychographyKnownK Q s y

end WirtingerGradient

/-! ### Auxiliary Matrices `T₁`, `T₂`, Repaired Full Block Hessian, and Second Derivative -/

section HessianAndSecondDeriv

/-- First ptychographic Hessian auxiliary matrix
$T_{1,j}(z) = Q_j^* \mathcal{F}^* \mathrm{diag}(d_j / |z_j|) \mathcal{F} Q_j$ with
$z_j = \mathcal{F} Q_j z$. -/
@[expose]
noncomputable def ptychographyT1 {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) : Matrix ν ν ℂ :=
  Qjᴴ * Fᴴ * Matrix.diagonal (fun a ↦ ((dj a / ‖((F * Qj) *ᵥ z) a‖ : ℝ) : ℂ)) * F * Qj

/-- Definitional unfolding of `ptychographyT1`. -/
theorem ptychographyT1_def {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) :
    ptychographyT1 F Qj dj z =
      Qjᴴ * Fᴴ * Matrix.diagonal (fun a ↦ ((dj a / ‖((F * Qj) *ᵥ z) a‖ : ℝ) : ℂ)) * F * Qj :=
  rfl

/-- `ptychographyT1` is Hermitian: $(T_{1,j})^* = T_{1,j}$. -/
theorem conjTranspose_ptychographyT1 {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) :
    (ptychographyT1 F Qj dj z)ᴴ = ptychographyT1 F Qj dj z := by
  rw [ptychographyT1_def]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hstar :
      star (fun a ↦ ((dj a / ‖((F * Qj) *ᵥ z) a‖ : ℝ) : ℂ)) =
        fun a ↦ ((dj a / ‖((F * Qj) *ᵥ z) a‖ : ℝ) : ℂ) := by ext a; simp
  rw [hstar]

/-- Because `ptychographyT1` is Hermitian, the imaginary part of its transpose satisfies
$\mathrm{Im}(T_{1,j}^T) = -\mathrm{Im}(T_{1,j})$. -/
theorem transpose_ptychographyT1_map_im {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) :
    ((ptychographyT1 F Qj dj z)ᵀ).map Complex.im = -(ptychographyT1 F Qj dj z).map Complex.im := by
  have hH := conjTranspose_ptychographyT1 F Qj dj z
  ext i k
  have hik : star (ptychographyT1 F Qj dj z k i) = ptychographyT1 F Qj dj z i k := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH i) k
  have him := congr_arg Complex.im hik
  simp only [Complex.star_def, Complex.conj_im] at him
  simp [Matrix.map_apply, Matrix.transpose_apply, neg_eq_iff_eq_neg.mp him]

/-- Second ptychographic Hessian auxiliary matrix
$T_{2,j}(z) = Q_j^* \mathcal{F}^* \mathrm{diag}(d_j \odot z_j^2 / |z_j|^3)
\overline{\mathcal{F}} \overline{Q_j}$ with $z_j = \mathcal{F} Q_j z$. -/
@[expose]
noncomputable def ptychographyT2 {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) : Matrix ν ν ℂ :=
  Qjᴴ * Fᴴ *
    Matrix.diagonal
      (fun a ↦ (dj a : ℂ) * (((F * Qj) *ᵥ z) a) ^ 2 / (‖((F * Qj) *ᵥ z) a‖ : ℂ) ^ 3) *
    F.map star * Qj.map star

/-- Definitional unfolding of `ptychographyT2`. -/
theorem ptychographyT2_def {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) :
    ptychographyT2 F Qj dj z =
      Qjᴴ * Fᴴ *
        Matrix.diagonal
          (fun a ↦ (dj a : ℂ) * (((F * Qj) *ᵥ z) a) ^ 2 / (‖((F * Qj) *ᵥ z) a‖ : ℂ) ^ 3) *
        F.map star * Qj.map star := rfl

private lemma transpose_map_star {α β : Type*} (M : Matrix α β ℂ) : (M.map star)ᵀ = Mᴴ := rfl

private lemma transpose_conjTranspose {α β : Type*} (M : Matrix α β ℂ) : (Mᴴ)ᵀ = M.map star := rfl

/-- `ptychographyT2` is complex-symmetric: $(T_{2,j})^T = T_{2,j}$. -/
theorem transpose_ptychographyT2 {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) :
    (ptychographyT2 F Qj dj z)ᵀ = ptychographyT2 F Qj dj z := by
  rw [ptychographyT2_def]
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, transpose_map_star,
    transpose_conjTranspose, Matrix.mul_assoc]

/-- Because `ptychographyT2` is complex-symmetric, the imaginary part of its transpose satisfies
$\mathrm{Im}(T_{2,j}^T) = \mathrm{Im}(T_{2,j})$. -/
theorem transpose_ptychographyT2_map_im {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) :
    ((ptychographyT2 F Qj dj z)ᵀ).map Complex.im = (ptychographyT2 F Qj dj z).map Complex.im := by
  rw [transpose_ptychographyT2]

/-- Unknown state-dependent second-derivative block matrix $U(z) = H(z) - K$ on `ν ⊕ ν → ℝ` for
amplitude-based ptychographic phase retrieval. -/
@[expose]
noncomputable def ptychographyUnknownH {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) :
    Matrix (ν ⊕ ν) (ν ⊕ ν) ℝ :=
  ∑ j : J,
    let T1 := ptychographyT1 F (Q j) (d j) z
    let T2 := ptychographyT2 F (Q j) (d j) z
    Matrix.fromBlocks
      (-(1 / 2 : ℝ) • T1.map Complex.re + (1 / 2 : ℝ) • T2.map Complex.re)
      ((1 / 2 : ℝ) • T1.map Complex.im + (1 / 2 : ℝ) • T2.map Complex.im)
      ((1 / 2 : ℝ) • (T1ᵀ).map Complex.im + (1 / 2 : ℝ) • (T2ᵀ).map Complex.im)
      (-(1 / 2 : ℝ) • T1.map Complex.re - (1 / 2 : ℝ) • T2.map Complex.re)

/-- Definitional unfolding of `ptychographyUnknownH`. -/
theorem ptychographyUnknownH_def {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) :
    ptychographyUnknownH F Q d z =
      ∑ j : J,
        let T1 := ptychographyT1 F (Q j) (d j) z
        let T2 := ptychographyT2 F (Q j) (d j) z
        Matrix.fromBlocks
          (-(1 / 2 : ℝ) • T1.map Complex.re + (1 / 2 : ℝ) • T2.map Complex.re)
          ((1 / 2 : ℝ) • T1.map Complex.im + (1 / 2 : ℝ) • T2.map Complex.im)
          ((1 / 2 : ℝ) • (T1ᵀ).map Complex.im + (1 / 2 : ℝ) • (T2ᵀ).map Complex.im)
          (-(1 / 2 : ℝ) • T1.map Complex.re - (1 / 2 : ℝ) • T2.map Complex.re) := rfl

/-- Full $2 \times 2$ realified block Hessian matrix $H(z) = K + U(z)$ on `ν ⊕ ν → ℝ` for
amplitude-based ptychographic phase retrieval. -/
@[expose]
noncomputable def ptychographyHessian {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) :
    Matrix (ν ⊕ ν) (ν ⊕ ν) ℝ :=
  ∑ j : J,
    let K0 := ((Q j)ᴴ * Q j).map Complex.re
    let T1 := ptychographyT1 F (Q j) (d j) z
    let T2 := ptychographyT2 F (Q j) (d j) z
    Matrix.fromBlocks
      (K0 - (1 / 2 : ℝ) • T1.map Complex.re + (1 / 2 : ℝ) • T2.map Complex.re)
      ((1 / 2 : ℝ) • T1.map Complex.im + (1 / 2 : ℝ) • T2.map Complex.im)
      ((1 / 2 : ℝ) • (T1ᵀ).map Complex.im + (1 / 2 : ℝ) • (T2ᵀ).map Complex.im)
      (K0 - (1 / 2 : ℝ) • T1.map Complex.re - (1 / 2 : ℝ) • T2.map Complex.re)

/-- Definitional unfolding of `ptychographyHessian`. -/
theorem ptychographyHessian_def {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) :
    ptychographyHessian F Q d z =
      ∑ j : J,
        let K0 := ((Q j)ᴴ * Q j).map Complex.re
        let T1 := ptychographyT1 F (Q j) (d j) z
        let T2 := ptychographyT2 F (Q j) (d j) z
        Matrix.fromBlocks
          (K0 - (1 / 2 : ℝ) • T1.map Complex.re + (1 / 2 : ℝ) • T2.map Complex.re)
          ((1 / 2 : ℝ) • T1.map Complex.im + (1 / 2 : ℝ) • T2.map Complex.im)
          ((1 / 2 : ℝ) • (T1ᵀ).map Complex.im + (1 / 2 : ℝ) • (T2ᵀ).map Complex.im)
          (K0 - (1 / 2 : ℝ) • T1.map Complex.re - (1 / 2 : ℝ) • T2.map Complex.re) := rfl

/-- Additive structured Hessian decomposition $H(z) = K + U(z)$ splitting `ptychographyHessian`
into the constant known part `ptychographyKnownK Q` and `ptychographyUnknownH F Q d z`. -/
theorem ptychographyHessian_eq_knownK_add_unknown {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) :
    ptychographyHessian F Q d z = ptychographyKnownK Q + ptychographyUnknownH F Q d z := by
  rw [ptychographyHessian_def, ptychographyKnownK_def, ptychographyUnknownH_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext (i | i) (k | k) <;> simp [Matrix.fromBlocks] <;> ring

private lemma isSymm_ptychographyT1_map_re {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) :
    ((ptychographyT1 F Qj dj z).map Complex.re).IsSymm := by
  have hH := conjTranspose_ptychographyT1 F Qj dj z
  refine Matrix.IsSymm.ext fun i k ↦ ?_
  have hik : star (ptychographyT1 F Qj dj z k i) = ptychographyT1 F Qj dj z i k := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH i) k
  simpa [Matrix.map_apply] using congr_arg Complex.re hik

private lemma isSymm_ptychographyT2_map_re {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Qj : Matrix μ ν ℂ) (dj : μ → ℝ) (z : ν → ℂ) :
    ((ptychographyT2 F Qj dj z).map Complex.re).IsSymm := by
  have hT := transpose_ptychographyT2 F Qj dj z
  refine Matrix.IsSymm.ext fun i k ↦ ?_
  have hik : ptychographyT2 F Qj dj z k i = ptychographyT2 F Qj dj z i k := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hT i) k
  simpa [Matrix.map_apply] using congr_arg Complex.re hik

/-- Symmetry of the unknown Hessian part `ptychographyUnknownH F Q d z`. -/
theorem isSymm_ptychographyUnknownH {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) :
    (ptychographyUnknownH F Q d z).IsSymm := by
  rw [ptychographyUnknownH_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hT1re := (isSymm_ptychographyT1_map_re F (Q j) (d j) z).eq
  have hT2re := (isSymm_ptychographyT2_map_re F (Q j) (d j) z).eq
  have hmap_tr : ∀ M : Matrix ν ν ℂ, (M.map Complex.im)ᵀ = (Mᵀ).map Complex.im := fun _ ↦ rfl
  dsimp only; rw [Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_transpose, hT1re, hT2re, hmap_tr]

/-- **Symmetry of the repaired full block Hessian `ptychographyHessian F Q d z`**. -/
theorem isSymm_ptychographyHessian {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    (F : Matrix μ μ ℂ) (Q : J → Matrix μ ν ℂ) (d : J → μ → ℝ) (z : ν → ℂ) :
    (ptychographyHessian F Q d z).IsSymm := by
  rw [ptychographyHessian_eq_knownK_add_unknown]
  exact (isSymm_ptychographyKnownK Q).add (isSymm_ptychographyUnknownH F Q d z)

private noncomputable def mulConstCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight c + Complex.imCLM.smulRight (c * Complex.I)

private lemma mulConstCLM_apply (c h : ℂ) : mulConstCLM c h = c * h := by
  simp only [mulConstCLM, add_apply, ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.real_smul]
  calc (h.re : ℂ) * c + (h.im : ℂ) * (c * Complex.I)
      = c * ((h.re : ℂ) + (h.im : ℂ) * Complex.I) := by ring
    _ = c * h := by rw [Complex.re_add_im]

private noncomputable def mulConjCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight c - Complex.imCLM.smulRight (c * Complex.I)

private lemma mulConjCLM_apply (c h : ℂ) : mulConjCLM c h = c * star h := by
  simp only [mulConjCLM, sub_apply, ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.real_smul]
  have hh : (h.re : ℂ) - (h.im : ℂ) * Complex.I = star h := by apply Complex.ext <;> simp
  calc (h.re : ℂ) * c - (h.im : ℂ) * (c * Complex.I)
      = c * ((h.re : ℂ) - (h.im : ℂ) * Complex.I) := by ring
    _ = c * star h := by rw [hh]

private noncomputable def gradScalarFDerivCLM (w₀ : ℂ) (δ : ℝ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ -
    mulConstCLM ((1 / 2 : ℂ) * ((δ / ‖w₀‖ : ℝ) : ℂ)) +
    mulConjCLM ((1 / 2 : ℂ) * ((δ : ℂ) * w₀ ^ 2 / (‖w₀‖ : ℂ) ^ 3))

private lemma gradScalarFDerivCLM_apply (w₀ : ℂ) (δ : ℝ) (h : ℂ) :
    gradScalarFDerivCLM w₀ δ h =
      h - (1 / 2 : ℂ) * ((δ / ‖w₀‖ : ℝ) : ℂ) * h +
        (1 / 2 : ℂ) * ((δ : ℂ) * w₀ ^ 2 / (‖w₀‖ : ℂ) ^ 3) * star h := by
  simp [gradScalarFDerivCLM, mulConstCLM_apply, mulConjCLM_apply, mul_assoc]

private lemma gradScalar_deriv_eq {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (δ : ℝ) (h : ℂ) :
    h - ((δ * ‖w₀‖⁻¹) • h + (δ * (-(‖w₀‖ ^ 2)⁻¹ * ((star w₀ * h).re / ‖w₀‖))) • w₀) =
      h - (1 / 2 : ℂ) * ((δ / ‖w₀‖ : ℝ) : ℂ) * h +
        (1 / 2 : ℂ) * ((δ : ℂ) * w₀ ^ 2 / (‖w₀‖ : ℂ) ^ 3) * star h := by
  have hn : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀
  have hsq : w₀.re ^ 2 + w₀.im ^ 2 = ‖w₀‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hc1 : (1 / 2 : ℂ) * ((δ / ‖w₀‖ : ℝ) : ℂ) * h = ((2⁻¹ * δ * ‖w₀‖⁻¹ : ℝ) : ℂ) * h := by
    rw [div_eq_mul_inv]; push_cast; ring
  have hc2 :
      (1 / 2 : ℂ) * ((δ : ℂ) * w₀ ^ 2 / (‖w₀‖ : ℂ) ^ 3) * star h =
        ((2⁻¹ * δ * (‖w₀‖ ^ 3)⁻¹ : ℝ) : ℂ) * (w₀ ^ 2 * star h) := by
    rw [div_eq_mul_inv]; push_cast; ring
  rw [hc1, hc2]
  apply Complex.ext
  · simp only [sq, Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    field_simp [hn]; linear_combination δ * h.re * hsq
  · simp only [sq, Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    field_simp [hn]; linear_combination δ * h.im * hsq

private lemma hasFDerivAt_gradScalar {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (δ : ℝ) :
    HasFDerivAt (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) * ((‖w‖ - δ : ℝ) : ℂ))
      (gradScalarFDerivCLM w₀ δ) w₀ := by
  have hn : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀
  have hinv := (hasDerivAt_inv hn).comp_hasFDerivAt w₀ (hasFDerivAt_complex_norm hw₀)
  have hsub := (hasFDerivAt_id w₀).sub ((hinv.const_mul δ).smul (hasFDerivAt_id w₀))
  have hev : (fun w : ℂ ↦ w - (δ * ‖w‖⁻¹) • w) =ᶠ[nhds w₀]
      (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) * ((‖w‖ - δ : ℝ) : ℂ)) := by
    refine (eventually_ne_nhds hw₀).mono fun w hw ↦ ?_
    dsimp only; have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub]
    field_simp [hnw]
  refine (hsub.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  ext h; rw [gradScalarFDerivCLM_apply]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, complexNormFDerivCLM_apply, smul_eq_mul]
  simpa only [Function.comp_def, id_eq, Complex.real_smul, mul_assoc] using
    gradScalar_deriv_eq hw₀ δ h

private lemma vecR_realMatrix_mulVec {ν : Type*} [Fintype ν]
    {A : Matrix ν ν ℂ} (hA : ∀ i k, (A i k).im = 0) (v : ν ⊕ ν → ℝ) :
    vecR (A *ᵥ vecRLinearEquiv.symm v) =
      Matrix.fromBlocks (A.map Complex.re) 0 0 (A.map Complex.re) *ᵥ v := by
  have hAeq : ∀ i k, A i k = ((A i k).re : ℂ) := fun i k ↦ by apply Complex.ext <;> simp [hA i k]
  ext (i | i)
  · simp only [vecR_inl, Matrix.mulVec, dotProduct, Complex.re_sum]
    trans ∑ k : ν, (A i k).re * v (Sum.inl k)
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [hAeq i k, Complex.re_ofReal_mul]; rfl
    · simp [Fintype.sum_sum_type]
  · simp only [vecR_inr, Matrix.mulVec, dotProduct, Complex.im_sum]
    trans ∑ k : ν, (A i k).re * v (Sum.inr k)
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [hAeq i k, Complex.im_ofReal_mul]; rfl
    · simp [Fintype.sum_sum_type]

private lemma vecR_complex_linear_mulVec {ν : Type*} [Fintype ν]
    (M : Matrix ν ν ℂ) (v : ν ⊕ ν → ℝ) :
    vecR (M *ᵥ vecRLinearEquiv.symm v) =
      Matrix.fromBlocks (M.map Complex.re) (-M.map Complex.im)
        (M.map Complex.im) (M.map Complex.re) *ᵥ v := by
  ext (i | i)
  · simp only [vecR_inl, Matrix.mulVec, dotProduct, Complex.re_sum, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.map_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.mul_re]; ring
  · simp only [vecR_inr, Matrix.mulVec, dotProduct, Complex.im_sum, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.mul_im]; ring

private lemma vecR_conj_linear_mulVec {ν : Type*} [Fintype ν]
    (M : Matrix ν ν ℂ) (v : ν ⊕ ν → ℝ) :
    vecR (M *ᵥ star (vecRLinearEquiv.symm v)) =
      Matrix.fromBlocks (M.map Complex.re) (M.map Complex.im)
        (M.map Complex.im) (-M.map Complex.re) *ᵥ v := by
  ext (i | i)
  · simp only [vecR_inl, Matrix.mulVec, dotProduct, Complex.re_sum, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.map_apply,
      ← Finset.sum_add_distrib, Pi.star_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.mul_re]
  · simp only [vecR_inr, Matrix.mulVec, dotProduct, Complex.im_sum, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.map_apply,
      ← Finset.sum_add_distrib, Pi.star_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.mul_im]; ring

/-- **Exact realified second Fréchet derivative of `ptychographyMisfit`**: when the discrete
Fourier operator `F` is unitary (`Fᴴ * F = 1`), each Gram matrix `(Q j)ᴴ * Q j` has purely real
entries (which holds automatically for every column-orthogonal or diagonal illumination probe), and
every diffracted probe wave entry `(F * Q j *ᵥ z) a` is nonzero, the realified gradient map
`x ↦ vecR (ptychographyGrad F Q d (vecRLinearEquiv.symm x))` has Fréchet derivative
`mulVecCLM (ptychographyHessian F Q d z)` at `vecR z`. -/
theorem hasFDerivAt_ptychographyGrad {J μ ν : Type*}
    [Fintype J] [Fintype μ] [DecidableEq μ] [Fintype ν]
    {F : Matrix μ μ ℂ} {Q : J → Matrix μ ν ℂ} (d : J → μ → ℝ) {z : ν → ℂ}
    (hF : Fᴴ * F = 1)
    (hQ : ∀ j i k, (((Q j)ᴴ * Q j) i k).im = 0)
    (hz : ∀ j a, ((F * Q j) *ᵥ z) a ≠ 0) :
    HasFDerivAt (fun x : ν ⊕ ν → ℝ ↦ vecR (ptychographyGrad F Q d (vecRLinearEquiv.symm x)))
      (mulVecCLM (ptychographyHessian F Q d z)) (vecR z) := by
  have hsymm_z : vecRLinearEquiv.symm (vecR z) = z := vecRLinearEquiv.symm_apply_apply z
  let wval (j : J) (x : ν ⊕ ν → ℝ) (a : μ) : ℂ := ((F * Q j) *ᵥ vecRLinearEquiv.symm x) a
  let Lcoord : ν → (ν ⊕ ν → ℝ) →L[ℝ] ℂ := fun i ↦
    ∑ j : J, ∑ a : μ,
      mulConstCLM (((Q j)ᴴ * Fᴴ) i a) ∘L
        gradScalarFDerivCLM (((F * Q j) *ᵥ z) a) (d j a) ∘L mulVecRowCLM (F * Q j) a
  have hcoord : ∀ i : ν,
      HasFDerivAt (fun x : ν ⊕ ν → ℝ ↦ ptychographyGrad F Q d (vecRLinearEquiv.symm x) i)
        (Lcoord i) (vecR z) := fun i ↦ by
    have hgrad_coord : ∀ x : ν ⊕ ν → ℝ,
        ptychographyGrad F Q d (vecRLinearEquiv.symm x) i =
          ∑ j : J, ∑ a : μ, (((Q j)ᴴ * Fᴴ) i a) *
            ((wval j x a / (‖wval j x a‖ : ℂ)) * ((‖wval j x a‖ - d j a : ℝ) : ℂ)) := fun x ↦ by
      simp only [ptychographyGrad_def, ptychographyResidual_apply, Finset.sum_apply,
        Matrix.mulVec, dotProduct, wval]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Matrix.mul_diagonal]; ring
    have hsum :
        HasFDerivAt
          (fun x : ν ⊕ ν → ℝ ↦ ∑ j : J, ∑ a : μ, (((Q j)ᴴ * Fᴴ) i a) *
            ((wval j x a / (‖wval j x a‖ : ℂ)) * ((‖wval j x a‖ - d j a : ℝ) : ℂ)))
          (Lcoord i) (vecR z) := by
      refine hasFDerivAt_fintype_sum fun j : J ↦ hasFDerivAt_fintype_sum fun a : μ ↦ ?_
      have hw₀ : wval j (vecR z) a ≠ 0 := by simpa only [wval, hsymm_z] using hz j a
      have hsc :
          HasFDerivAt
            (fun x : ν ⊕ ν → ℝ ↦
              (wval j x a / (‖wval j x a‖ : ℂ)) * ((‖wval j x a‖ - d j a : ℝ) : ℂ))
            (gradScalarFDerivCLM (((F * Q j) *ᵥ z) a) (d j a) ∘L mulVecRowCLM (F * Q j) a)
            (vecR z) := by
        simpa only [Function.comp_def, wval, hsymm_z] using
          (hasFDerivAt_gradScalar hw₀ (d j a)).comp (vecR z)
            (hasFDerivAt_mulVecRow (F * Q j) a (vecR z))
      have hm := (mulConstCLM (((Q j)ᴴ * Fᴴ) i a)).hasFDerivAt.comp (vecR z) hsc
      exact hm.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ (mulConstCLM_apply _ _).symm)
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hgrad_coord)
  let Lfull : (ν ⊕ ν → ℝ) →L[ℝ] (ν ⊕ ν → ℝ) :=
    ContinuousLinearMap.pi fun s : ν ⊕ ν ↦
      match s with
      | Sum.inl i => Complex.reCLM ∘L Lcoord i
      | Sum.inr i => Complex.imCLM ∘L Lcoord i
  have hfull :
      HasFDerivAt (fun x : ν ⊕ ν → ℝ ↦ vecR (ptychographyGrad F Q d (vecRLinearEquiv.symm x)))
        Lfull (vecR z) := by
    rw [hasFDerivAt_pi]
    rintro (i | i)
    · exact Complex.reCLM.hasFDerivAt.comp (vecR z) (hcoord i)
    · exact Complex.imCLM.hasFDerivAt.comp (vecR z) (hcoord i)
  refine hfull.congr_fderiv ?_
  ext v s; rw [mulVecCLM_apply]
  have hLvec :
      (fun i : ν ↦ Lcoord i v) =
        ∑ j : J,
          ((((Q j)ᴴ * Q j) *ᵥ vecRLinearEquiv.symm v) -
            (1 / 2 : ℂ) • (ptychographyT1 F (Q j) (d j) z *ᵥ vecRLinearEquiv.symm v) +
            (1 / 2 : ℂ) • (ptychographyT2 F (Q j) (d j) z *ᵥ star (vecRLinearEquiv.symm v))) := by
    ext i
    simp only [Lcoord, sum_apply, ContinuousLinearMap.comp_apply, mulConstCLM_apply,
      gradScalarFDerivCLM_apply, mulVecRowCLM_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set δz := vecRLinearEquiv.symm v
    set zj := (F * Q j) *ᵥ z
    set hj := (F * Q j) *ᵥ δz
    have hsplit :
        ∑ a : μ, ((Q j)ᴴ * Fᴴ) i a *
            (hj a - (1 / 2 : ℂ) * ((d j a / ‖zj a‖ : ℝ) : ℂ) * hj a +
              (1 / 2 : ℂ) * ((d j a : ℂ) * zj a ^ 2 / (‖zj a‖ : ℂ) ^ 3) * star (hj a)) =
          (((Q j)ᴴ * Fᴴ) *ᵥ hj) i -
            (1 / 2 : ℂ) *
              (((Q j)ᴴ * Fᴴ * Matrix.diagonal (fun a ↦ ((d j a / ‖zj a‖ : ℝ) : ℂ))) *ᵥ hj) i +
            (1 / 2 : ℂ) *
              (((Q j)ᴴ * Fᴴ *
                  Matrix.diagonal (fun a ↦ (d j a : ℂ) * zj a ^ 2 / (‖zj a‖ : ℂ) ^ 3)) *ᵥ
                star hj) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Pi.star_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 : (((Q j)ᴴ * Fᴴ) *ᵥ hj) = ((Q j)ᴴ * Q j) *ᵥ δz := by
      dsimp only [hj]; rw [Matrix.mulVec_mulVec]
      have hmul : (Q j)ᴴ * Fᴴ * (F * Q j) = (Q j)ᴴ * Q j := by
        calc (Q j)ᴴ * Fᴴ * (F * Q j) = (Q j)ᴴ * (Fᴴ * F) * Q j := by simp [Matrix.mul_assoc]
          _ = (Q j)ᴴ * Q j := by rw [hF, Matrix.mul_one]
      rw [hmul]
    have h2 :
        (((Q j)ᴴ * Fᴴ * Matrix.diagonal (fun a ↦ ((d j a / ‖zj a‖ : ℝ) : ℂ))) *ᵥ hj) =
          ptychographyT1 F (Q j) (d j) z *ᵥ δz := by
      dsimp only [hj, zj]; rw [ptychographyT1_def, Matrix.mulVec_mulVec]; simp [Matrix.mul_assoc]
    have hstar_hj : star hj = (F.map star * (Q j).map star) *ᵥ star δz := by
      ext a
      simp only [hj, Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.map_apply, star_sum, star_mul', Finset.sum_mul]
    have h3 :
        (((Q j)ᴴ * Fᴴ * Matrix.diagonal (fun a ↦ (d j a : ℂ) * zj a ^ 2 / (‖zj a‖ : ℂ) ^ 3)) *ᵥ
          star hj) = ptychographyT2 F (Q j) (d j) z *ᵥ star δz := by
      rw [hstar_hj]; dsimp only [zj]
      rw [ptychographyT2_def, Matrix.mulVec_mulVec]; simp [Matrix.mul_assoc]
    rw [hsplit, h1, h2, h3]; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  have hvecR_L : Lfull v = vecR (fun i : ν ↦ Lcoord i v) := by ext (i | i) <;> simp [Lfull]
  have hmap_sum :
      vecR
          (∑ j : J,
            ((((Q j)ᴴ * Q j) *ᵥ vecRLinearEquiv.symm v) -
              (1 / 2 : ℂ) • (ptychographyT1 F (Q j) (d j) z *ᵥ vecRLinearEquiv.symm v) +
              (1 / 2 : ℂ) •
                (ptychographyT2 F (Q j) (d j) z *ᵥ star (vecRLinearEquiv.symm v)))) =
        ∑ j : J,
          (vecR (((Q j)ᴴ * Q j) *ᵥ vecRLinearEquiv.symm v) -
            (1 / 2 : ℝ) • vecR (ptychographyT1 F (Q j) (d j) z *ᵥ vecRLinearEquiv.symm v) +
            (1 / 2 : ℝ) •
              vecR (ptychographyT2 F (Q j) (d j) z *ᵥ star (vecRLinearEquiv.symm v))) := by
    ext (i | i) <;> simp [Finset.sum_apply, Complex.re_sum, Complex.im_sum]
  have hLfull_eq : Lfull v = ptychographyHessian F Q d z *ᵥ v := by
    rw [hvecR_L, hLvec, hmap_sum, ptychographyHessian_def, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [vecR_realMatrix_mulVec (hQ j) v,
      vecR_complex_linear_mulVec (ptychographyT1 F (Q j) (d j) z) v,
      vecR_conj_linear_mulVec (ptychographyT2 F (Q j) (d j) z) v,
      transpose_ptychographyT1_map_im F (Q j) (d j) z,
      transpose_ptychographyT2_map_im F (Q j) (d j) z]
    ext (i | i) <;>
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
          Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact congr_fun hLfull_eq s

/-- **Diagonal-probe specialization of `hasFDerivAt_ptychographyGrad`**: when each illumination
probe `Q j = Matrix.diagonal (p j)` is diagonal and `F` is unitary (`Fᴴ * F = 1`), the real-Gram
condition on `(Q j)ᴴ * Q j` holds automatically and `ptychographyHessian` is the exact Fréchet
derivative of the realified gradient at `vecR z`. -/
theorem hasFDerivAt_ptychographyGrad_diagonal {J ν : Type*}
    [Fintype J] [Fintype ν] [DecidableEq ν]
    {F : Matrix ν ν ℂ} (p : J → ν → ℂ) (d : J → ν → ℝ) {z : ν → ℂ}
    (hF : Fᴴ * F = 1)
    (hz : ∀ j a, ((F * Matrix.diagonal (p j)) *ᵥ z) a ≠ 0) :
    HasFDerivAt
      (fun x : ν ⊕ ν → ℝ ↦
        vecR (ptychographyGrad F (fun j ↦ Matrix.diagonal (p j)) d (vecRLinearEquiv.symm x)))
      (mulVecCLM (ptychographyHessian F (fun j ↦ Matrix.diagonal (p j)) d z)) (vecR z) := by
  refine hasFDerivAt_ptychographyGrad d hF (fun j i k ↦ ?_) hz
  by_cases hik : i = k
  · subst hik; simp [Matrix.mul_apply, Matrix.diagonal_apply, ← Complex.normSq_eq_conj_mul_self]
  · simp [Matrix.mul_apply, Matrix.diagonal_apply, hik]

/-- **Two-dimensional discrete Fourier specialization of `hasFDerivAt_ptychographyGrad` on
`Fin m × Fin m`**: for any `m : ℕ` with `[NeZero m]`, forward operator
`Matrix.unitaryDFT2D m m`, and illumination probes `Q : J → Matrix (Fin m × Fin m) ν ℂ` with real
Gram matrices `(Q j)ᴴ * Q j`, the realified gradient has exact Fréchet derivative
`mulVecCLM (ptychographyHessian (Matrix.unitaryDFT2D m m) Q d z)` at `vecR z` whenever every
diffracted wave entry `((Matrix.unitaryDFT2D m m * Q j) *ᵥ z) a` is nonzero. -/
theorem hasFDerivAt_ptychographyGrad_unitaryDFT2D {J ν : Type*}
    [Fintype J] [Fintype ν] (m : ℕ) [NeZero m]
    {Q : J → Matrix (Fin m × Fin m) ν ℂ} (d : J → Fin m × Fin m → ℝ) {z : ν → ℂ}
    (hQ : ∀ j i k, (((Q j)ᴴ * Q j) i k).im = 0)
    (hz : ∀ j a, ((Matrix.unitaryDFT2D m m * Q j) *ᵥ z) a ≠ 0) :
    HasFDerivAt
      (fun x : ν ⊕ ν → ℝ ↦
        vecR (ptychographyGrad (Matrix.unitaryDFT2D m m) Q d (vecRLinearEquiv.symm x)))
      (mulVecCLM (ptychographyHessian (Matrix.unitaryDFT2D m m) Q d z)) (vecR z) :=
  hasFDerivAt_ptychographyGrad d (Matrix.conjTranspose_mul_unitaryDFT2D m m) hQ hz

/-- **Row-major vectorized 2D discrete Fourier specialization of `hasFDerivAt_ptychographyGrad` on
`Fin (m * m)` and `Fin (n * n)`**: for `[NeZero m]`, vectorized 2D discrete Fourier operator
`Matrix.unitaryDFT2DFlat m m` on $\mathbb{C}^{m^2}$, and illumination probes
`Q : J → Matrix (Fin (m * m)) (Fin (n * n)) ℂ` with real Gram matrices `(Q j)ᴴ * Q j`, the
realified gradient has exact Fréchet derivative
`mulVecCLM (ptychographyHessian (Matrix.unitaryDFT2DFlat m m) Q d z)` at `vecR z` whenever every
diffracted wave entry `((Matrix.unitaryDFT2DFlat m m * Q j) *ᵥ z) a` is nonzero. -/
theorem hasFDerivAt_ptychographyGrad_unitaryDFT2DFlat {J : Type*} [Fintype J]
    (m n : ℕ) [NeZero m]
    {Q : J → Matrix (Fin (m * m)) (Fin (n * n)) ℂ} (d : J → Fin (m * m) → ℝ)
    {z : Fin (n * n) → ℂ}
    (hQ : ∀ j i k, (((Q j)ᴴ * Q j) i k).im = 0)
    (hz : ∀ j a, ((Matrix.unitaryDFT2DFlat m m * Q j) *ᵥ z) a ≠ 0) :
    HasFDerivAt
      (fun x : Fin (n * n) ⊕ Fin (n * n) → ℝ ↦
        vecR (ptychographyGrad (Matrix.unitaryDFT2DFlat m m) Q d (vecRLinearEquiv.symm x)))
      (mulVecCLM (ptychographyHessian (Matrix.unitaryDFT2DFlat m m) Q d z)) (vecR z) :=
  hasFDerivAt_ptychographyGrad d (Matrix.conjTranspose_mul_unitaryDFT2DFlat m m) hQ hz

/-- **Diagonal-probe vectorized 2D discrete Fourier specialization**: when `m = n` with
`[NeZero m]`, `F = Matrix.unitaryDFT2DFlat m m`, and each illumination probe
`Q j = Matrix.diagonal (p j)` is diagonal on `Fin (m * m)`, `ptychographyHessian` is the exact
Fréchet derivative of the realified gradient at `vecR z`. -/
theorem hasFDerivAt_ptychographyGrad_unitaryDFT2DFlat_diagonal {J : Type*} [Fintype J]
    (m : ℕ) [NeZero m] (p : J → Fin (m * m) → ℂ) (d : J → Fin (m * m) → ℝ)
    {z : Fin (m * m) → ℂ}
    (hz : ∀ j a, ((Matrix.unitaryDFT2DFlat m m * Matrix.diagonal (p j)) *ᵥ z) a ≠ 0) :
    HasFDerivAt
      (fun x : Fin (m * m) ⊕ Fin (m * m) → ℝ ↦
        vecR
          (ptychographyGrad (Matrix.unitaryDFT2DFlat m m) (fun j ↦ Matrix.diagonal (p j)) d
            (vecRLinearEquiv.symm x)))
      (mulVecCLM
        (ptychographyHessian (Matrix.unitaryDFT2DFlat m m) (fun j ↦ Matrix.diagonal (p j)) d z))
      (vecR z) :=
  hasFDerivAt_ptychographyGrad_diagonal p d (Matrix.conjTranspose_mul_unitaryDFT2DFlat m m) hz

end HessianAndSecondDeriv

/-! ### Counterexample to the Literal Compiled Block Hessian Display -/

section Erratum3

private lemma unitaryDFT1D_two_apply (k j : Fin 2) :
    Matrix.unitaryDFT1D 2 k j =
      (Real.sqrt 2 : ℂ)⁻¹ * (if k = 1 ∧ j = 1 then -1 else 1) := by
  fin_cases k <;> fin_cases j
  · simp [Matrix.unitaryDFT1D_apply]
  · simp [Matrix.unitaryDFT1D_apply]
  · simp [Matrix.unitaryDFT1D_apply]
  · simp only [Fin.mk_one, and_self, ↓reduceIte, Matrix.unitaryDFT1D_apply, Fin.val_one,
      Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I / 2) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma unitaryDFT2D_two_apply (k j : Fin 2 × Fin 2) :
    Matrix.unitaryDFT2D 2 2 k j =
      (1 / 2 : ℂ) *
        ((if k.1 = 1 ∧ j.1 = 1 then -1 else 1) * (if k.2 = 1 ∧ j.2 = 1 then -1 else 1)) := by
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [Matrix.unitaryDFT2D_apply, unitaryDFT1D_two_apply, unitaryDFT1D_two_apply]
  linear_combination ((if k.1 = 1 ∧ j.1 = 1 then (-1 : ℂ) else 1) *
    (if k.2 = 1 ∧ j.2 = 1 then (-1 : ℂ) else 1)) * hsq

private lemma unitaryDFT2DFlat_two_col_zero (i : Fin (2 * 2)) :
    Matrix.unitaryDFT2DFlat 2 2 i 0 = (1 / 2 : ℂ) := by
  have h0 : finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) := by decide
  rw [Matrix.unitaryDFT2DFlat_apply, h0, unitaryDFT2D_two_apply]; norm_num

/-- **Counterexample to the literal compiled block Hessian display in ptychographic phase
retrieval**: on a single probe (`J = Fin 1`) and vectorized $2 \times 2$ image domain
(`Fin (2 * 2)`, so $m = n = 2$ and $m^2 = n^2 = 4$) with the canonical row-major two-dimensional
unitary discrete Fourier operator `F = Matrix.unitaryDFT2DFlat 2 2` (`Fᴴ * F = 1`, `Fᵀ = F`),
diagonal unit illumination probe `Q 0 = Matrix.diagonal (fun _ ↦ 1)`, strictly positive observed
intensities `d_raw 0 = (15625, 1, 1, 1)` with amplitude vector `d 0 = √(d_raw 0) = (125, 1, 1, 1)`,
and object `z = Fᴴ *ᵥ (3 + 4i, 1, 1, 1)` satisfying `(F * Q 0) *ᵥ z = (3 + 4i, 1, 1, 1)` (nowhere
zero), the realified gradient has exact Fréchet derivative `ptychographyHessian F Q d z`, whereas:
1. the literal compiled display `H_compiled` (with `\hf` expanding to empty, omitting `1 / 2`, and
   with conjugate transposes `T1ᴴ`, `T2ᴴ` in the `(2, 1)` block) is neither symmetric nor equal to
   `ptychographyHessian F Q d z`;
2. `H_half_star` (restoring the `1 / 2` factors while retaining conjugate transposes `T1ᴴ`, `T2ᴴ`
   in the `(2, 1)` block) is likewise neither symmetric nor equal to
   `ptychographyHessian F Q d z`; and
3. `H_no_half_trans` (restoring the matrix transposes `T1ᵀ`, `T2ᵀ` in the `(2, 1)` block while
   retaining empty `\hf`, omitting `1 / 2`) disagrees with `ptychographyHessian F Q d z` and is not
   a Fréchet derivative of the realified gradient at `vecR z`. -/
theorem erratum3_ptychography_hessian_display :
    let F : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := Matrix.unitaryDFT2DFlat 2 2
    let Q : Fin 1 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := fun _ ↦ Matrix.diagonal (fun _ ↦ 1)
    let d_raw : Fin 1 → Fin (2 * 2) → ℝ := fun _ idx ↦ if idx = 0 then 15625 else 1
    let d : Fin 1 → Fin (2 * 2) → ℝ := fun j idx ↦ Real.sqrt (d_raw j idx)
    let z : Fin (2 * 2) → ℂ := Fᴴ *ᵥ (fun idx ↦ if idx = 0 then 3 + 4 * Complex.I else 1)
    let H_compiled : Matrix (Fin (2 * 2) ⊕ Fin (2 * 2)) (Fin (2 * 2) ⊕ Fin (2 * 2)) ℝ :=
      ∑ j : Fin 1,
        let K0 := ((Q j)ᴴ * Q j).map Complex.re
        let T1 := ptychographyT1 F (Q j) (d j) z
        let T2 := ptychographyT2 F (Q j) (d j) z
        Matrix.fromBlocks
          (K0 - T1.map Complex.re + T2.map Complex.re)
          (T1.map Complex.im + T2.map Complex.im)
          ((T1ᴴ).map Complex.im + (T2ᴴ).map Complex.im)
          (K0 - T1.map Complex.re - T2.map Complex.re)
    let H_half_star : Matrix (Fin (2 * 2) ⊕ Fin (2 * 2)) (Fin (2 * 2) ⊕ Fin (2 * 2)) ℝ :=
      ∑ j : Fin 1,
        let K0 := ((Q j)ᴴ * Q j).map Complex.re
        let T1 := ptychographyT1 F (Q j) (d j) z
        let T2 := ptychographyT2 F (Q j) (d j) z
        Matrix.fromBlocks
          (K0 - (1 / 2 : ℝ) • T1.map Complex.re + (1 / 2 : ℝ) • T2.map Complex.re)
          ((1 / 2 : ℝ) • T1.map Complex.im + (1 / 2 : ℝ) • T2.map Complex.im)
          ((1 / 2 : ℝ) • (T1ᴴ).map Complex.im + (1 / 2 : ℝ) • (T2ᴴ).map Complex.im)
          (K0 - (1 / 2 : ℝ) • T1.map Complex.re - (1 / 2 : ℝ) • T2.map Complex.re)
    let H_no_half_trans : Matrix (Fin (2 * 2) ⊕ Fin (2 * 2)) (Fin (2 * 2) ⊕ Fin (2 * 2)) ℝ :=
      ∑ j : Fin 1,
        let K0 := ((Q j)ᴴ * Q j).map Complex.re
        let T1 := ptychographyT1 F (Q j) (d j) z
        let T2 := ptychographyT2 F (Q j) (d j) z
        Matrix.fromBlocks
          (K0 - T1.map Complex.re + T2.map Complex.re)
          (T1.map Complex.im + T2.map Complex.im)
          ((T1ᵀ).map Complex.im + (T2ᵀ).map Complex.im)
          (K0 - T1.map Complex.re - T2.map Complex.re)
    Fᴴ * F = 1 ∧
      Fᵀ = F ∧
      (∀ j a, 0 < d_raw j a) ∧
      (∀ j a, 0 < d j a) ∧
      (∀ j a, ((F * Q j) *ᵥ z) a ≠ 0) ∧
      HasFDerivAt (fun x ↦ vecR (ptychographyGrad F Q d (vecRLinearEquiv.symm x)))
        (mulVecCLM (ptychographyHessian F Q d z)) (vecR z) ∧
      H_compiled ≠ ptychographyHessian F Q d z ∧
      ¬ H_compiled.IsSymm ∧
      H_half_star ≠ ptychographyHessian F Q d z ∧
      ¬ H_half_star.IsSymm ∧
      H_no_half_trans ≠ ptychographyHessian F Q d z ∧
      ¬ HasFDerivAt (fun x ↦ vecR (ptychographyGrad F Q d (vecRLinearEquiv.symm x)))
        (mulVecCLM H_no_half_trans) (vecR z) := by
  intro F Q d_raw d z H_compiled H_half_star H_no_half_trans
  have hF : Fᴴ * F = 1 := Matrix.conjTranspose_mul_unitaryDFT2DFlat 2 2
  have hF_tr : Fᵀ = F := Matrix.unitaryDFT2DFlat_transpose 2 2
  have hd_raw_pos : ∀ j a, 0 < d_raw j a := fun _ a ↦ by
    by_cases ha : a = 0 <;> simp [d_raw, ha]
  have hd_pos : ∀ j a, 0 < d j a := fun j a ↦ Real.sqrt_pos.mpr (hd_raw_pos j a)
  set w : Fin (2 * 2) → ℂ := fun idx ↦ if idx = 0 then 3 + 4 * Complex.I else 1
  have hQ0_one : Q 0 = 1 := Matrix.diagonal_one
  have hFQz : (F * Q 0) *ᵥ z = w := by
    dsimp only [z, F]
    rw [hQ0_one, Matrix.mul_one, Matrix.mulVec_mulVec,
      Matrix.unitaryDFT2DFlat_mul_conjTranspose 2 2, Matrix.one_mulVec]
  have hw0_ne : (3 + 4 * Complex.I : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    norm_num at hre
  have hz : ∀ j a, ((F * Q j) *ᵥ z) a ≠ 0 := fun j a ↦ by
    fin_cases j
    rw [hFQz]
    by_cases ha : a = 0 <;> simp [w, ha, hw0_ne]
  have hfderiv := hasFDerivAt_ptychographyGrad_unitaryDFT2DFlat_diagonal 2 (fun _ _ ↦ (1 : ℂ)) d hz
  have hT1_00 : (ptychographyT1 F (Q 0) (d 0) z 0 0).im = 0 := by
    have hH := congr_fun (congr_fun (conjTranspose_ptychographyT1 F (Q 0) (d 0) z) 0) 0
    have him := congr_arg Complex.im hH
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
    linarith
  have hnorm_w0 : ‖(3 + 4 * Complex.I : ℂ)‖ = 5 := by
    rw [Complex.norm_def]
    have hnsq : Complex.normSq (3 + 4 * Complex.I) = 25 := by
      rw [Complex.normSq_apply]; norm_num
    rw [hnsq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd00 : d 0 0 = 125 := by
    simp only [d, d_raw, ↓reduceIte]
    rw [show (15625 : ℝ) = 125 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd0a : ∀ a : Fin (2 * 2), a ≠ 0 → d 0 a = 1 := fun a ha ↦ by
    simp [d, d_raw, ha]
  have hT2_00 : (ptychographyT2 F (Q 0) (d 0) z 0 0).im = 6 := by
    have hone_star : (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ).map star = 1 := by
      ext i k; by_cases hik : i = k <;> simp [Matrix.one_apply, hik]
    have hT2_simp :
        ptychographyT2 F (Q 0) (d 0) z =
          Fᴴ *
            Matrix.diagonal (fun a ↦ (d 0 a : ℂ) * (w a) ^ 2 / (‖w a‖ : ℂ) ^ 3) *
            F.map star := by
      rw [ptychographyT2_def, hFQz, hQ0_one, Matrix.conjTranspose_one, Matrix.one_mul,
        hone_star, Matrix.mul_one]
    rw [hT2_simp, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    rw [Complex.im_sum]
    have hterm : ∀ a : Fin (2 * 2),
        ((Fᴴ 0 a * ((d 0 a : ℂ) * w a ^ 2 / (‖w a‖ : ℂ) ^ 3)) * F.map star a 0).im =
          if a = 0 then 6 else 0 := fun a ↦ by
      have hFa0 : F a 0 = (1 / 2 : ℂ) := unitaryDFT2DFlat_two_col_zero a
      have hFHa : Fᴴ 0 a = (1 / 2 : ℂ) := by
        rw [Matrix.conjTranspose_apply, hFa0]; norm_num
      have hFmap : F.map star a 0 = (1 / 2 : ℂ) := by
        rw [Matrix.map_apply, hFa0]; norm_num
      rw [hFHa, hFmap]
      by_cases ha : a = 0
      · subst ha
        simp only [↓reduceIte, w, hd00, hnorm_w0]
        norm_num [sq, Complex.mul_im]
      · simp only [ha, ↓reduceIte, w, hd0a a ha, norm_one]
        norm_num
    simp_rw [hterm]
    simp
  have hcomp_not_symm : ¬ H_compiled.IsSymm := fun hsymm ↦ by
    have heq : H_compiled (Sum.inl 0) (Sum.inr 0) = H_compiled (Sum.inr 0) (Sum.inl 0) := by
      simpa [Matrix.transpose_apply] using
        congr_fun (congr_fun hsymm.eq (Sum.inr 0)) (Sum.inl 0)
    simp only [H_compiled, Fintype.sum_unique, Fin.default_eq_zero, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_im, hT1_00, hT2_00] at heq
    linarith
  have hhalf_not_symm : ¬ H_half_star.IsSymm := fun hsymm ↦ by
    have heq : H_half_star (Sum.inl 0) (Sum.inr 0) = H_half_star (Sum.inr 0) (Sum.inl 0) := by
      simpa [Matrix.transpose_apply] using
        congr_fun (congr_fun hsymm.eq (Sum.inr 0)) (Sum.inl 0)
    simp only [H_half_star, Fintype.sum_unique, Fin.default_eq_zero, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im,
      hT1_00, hT2_00] at heq
    linarith
  have hno_half_ne : H_no_half_trans ≠ ptychographyHessian F Q d z := fun heq ↦ by
    have hval := congr_fun (congr_fun heq (Sum.inl 0)) (Sum.inr 0)
    simp only [H_no_half_trans, ptychographyHessian_def, Fintype.sum_unique, Fin.default_eq_zero,
      Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, hT1_00, hT2_00] at hval
    linarith
  have hno_half_not_fderiv :
      ¬ HasFDerivAt (fun x ↦ vecR (ptychographyGrad F Q d (vecRLinearEquiv.symm x)))
          (mulVecCLM H_no_half_trans) (vecR z) := fun hfd ↦ by
    have hclm := hfd.unique hfderiv
    refine hno_half_ne ?_
    ext r c
    have hv := congr_fun (ContinuousLinearMap.ext_iff.mp hclm (Pi.single c 1)) r
    simpa only [mulVecCLM_apply, Matrix.mulVec_single_one, Matrix.col_apply] using hv
  exact ⟨hF, hF_tr, hd_raw_pos, hd_pos, hz, hfderiv,
    fun h ↦ hcomp_not_symm (h ▸ isSymm_ptychographyHessian F Q d z), hcomp_not_symm,
    fun h ↦ hhalf_not_symm (h ▸ isSymm_ptychographyHessian F Q d z), hhalf_not_symm,
    hno_half_ne, hno_half_not_fderiv⟩

end Erratum3

end Papers.arxiv_2208_00057
