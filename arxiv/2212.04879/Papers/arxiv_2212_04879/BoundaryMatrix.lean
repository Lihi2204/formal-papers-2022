module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georges Bastin, Jean-Michel Coron, Amaury
   Hayat, "Diffusion and robustness of boundary feedback stabilization of hyperbolic systems",
   arXiv:2212.04879, https://arxiv.org/abs/2212.04879, DOI:
   https://doi.org/10.1007/s00498-022-00335-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Silkowski Phase Spectral Radius, Diagonal-Scaling Norms, and Boundary Feedback Matrices

This module formalizes the finite-dimensional boundary-matrix spectral analysis from Bastin,
Coron, and Hayat, *Diffusion and robustness of boundary feedback stabilization of hyperbolic
systems* (`arXiv:2212.04879v1`), covering Section 2 (lines 211–240), Section 6 (lines 716–720),
and Appendix A (lines 910–962), proved under standard Lean axioms.

Inside `namespace Papers.arxiv_2212_04879`, we develop two general spectral quantities on finite
real square matrices `K : Matrix n n ℝ`:
1. The **Silkowski phase spectral radius** `phaseSpectralRadius K` ($\bar{\rho}(K)$), defined as
   the supremum of the complex spectral radius of $\mathrm{diag}(e^{-i\theta_j}) K$ over all real
   phase vectors $\theta : n \to \mathbb{R}$, together with unitarity of `unitPhaseDiag`,
   finiteness and boundedness of all `ENNReal` / `sSup` quantities, and the universal eigenvalue
   upper-bound characterization `phaseSpectralRadius_le_iff`.
2. The **diagonal-scaling Euclidean operator norm** `diagScaledL2OpNorm K` ($\rho_2(K)$), defined
   as the infimum of $\|D K D^{-1}\|_2$ over entrywise positive diagonal matrices $D$, its
   characterization via the largest real eigenvalue of $(D K D^{-1})^\top (D K D^{-1})$ on
   nonempty index types, and the universal diagonal-similarity inequality
   `phaseSpectralRadius_le_diagScaledL2OpNorm` ($\bar{\rho}(K) \le \rho_2(K)$).

We then evaluate both invariants in closed form on the $3 \times 3$ closed-loop inviscid boundary
matrix `boundaryMatrix` ($\mathbf{K}(k_1, k_2)$) of Section 2 and Appendix A, establishing
$\bar{\rho}(\mathbf{K}) = \rho_2(\mathbf{K}) = |k_1| + \sqrt{1 + k_1^2 + |k_2|} \ge 1$ for all
$(k_1, k_2) \in \mathbb{R}^2$ (and $\bar{\rho}(\mathbf{K}(0, 1)) = \sqrt{2}$ in the deadbeat
case), as well as on the $2 \times 2$ scalar comparison matrix `scalarBoundaryMatrix` of
Section 6.

## Main declarations

- `unitPhaseDiag`, `unitPhaseDiag_mem_unitaryGroup`, `l2_opNorm_unitPhaseDiag_mul`,
  `l2_opNorm_map_ofReal`.
- `spectralRadius_le_l2_opNNNorm`, `spectralRadius_ne_top`, `spectralRadius_toReal_le_l2_opNorm`.
- `phaseSpectralRadius`, `range_toReal_spectralRadius_unitPhaseDiag_nonempty`,
  `bddAbove_range_toReal_spectralRadius_unitPhaseDiag`, `le_phaseSpectralRadius_of_mem_spectrum`,
  `phaseSpectralRadius_le_iff`.
- `diagScaledL2OpNorm`, `diagScaledL2OpNorm_set_nonempty`, `bddBelow_diagScaledL2OpNorm_set`,
  `isGreatest_spectrum_transpose_mul_self_diagonal_conj`,
  `diagScaledL2OpNorm_eq_sInf_sqrt_sSup_spectrum`, `phaseSpectralRadius_le_diagScaledL2OpNorm`.
- `boundaryMatrix`, `boundaryMatrix_mulVec`, `scaledGramMatrix`, `gramBeta`, `gramGamma`,
  `optimalBoundaryPhase`.
- `transpose_mul_self_diagonal_boundaryMatrix`, `det_smul_one_sub_scaledGramMatrix`,
  `gramBeta_sq_sub_four_mul_gramGamma`, `gramDiscriminant_nonneg`,
  `l2_opNorm_diagonal_boundaryMatrix`, `diagScaledL2OpNorm_boundaryMatrix_eq_sInf`,
  `two_mul_target_sq_le_gramBeta_add_sqrt`, `gramBeta_add_sqrt_eq_min_iff`.
- `phaseSpectralRadius_boundaryMatrix`, `diagScaledL2OpNorm_boundaryMatrix`,
  `phaseSpectralRadius_boundaryMatrix_eq_diagScaledL2OpNorm`,
  `one_le_phaseSpectralRadius_boundaryMatrix`, `phaseSpectralRadius_deadbeat`.
- `scalarBoundaryMatrix`, `scalarBoundaryMatrix_mulVec`,
  `phaseSpectralRadius_scalarBoundaryMatrix`, `diagScaledL2OpNorm_scalarBoundaryMatrix`,
  `one_lt_phaseSpectralRadius_scalarBoundaryMatrix`,
  `phaseSpectralRadius_scalarBoundaryMatrix_ne_sqrt_two`.

## Source correspondence

- `arxiv-2022-12-09.tex`, Section 2
  (`\label{sectioncontrolproblem}`, lines 211–240):
  - Equation `\eqref{closinvisysbc}` (line 211): `boundaryMatrix`, `boundaryMatrix_mulVec`.
  - Equation (line 217): `phaseSpectralRadius_boundaryMatrix`,
    `one_le_phaseSpectralRadius_boundaryMatrix`.
  - Equation (line 221): `unitPhaseDiag`, `phaseSpectralRadius`.
  - Equation (line 237): `phaseSpectralRadius_deadbeat`.
- `arxiv-2022-12-09.tex`, Appendix A (`\label{appendixrho}`,
  lines 910–962):
  - Equation `\eqref{barrhorho2}` (line 918): `phaseSpectralRadius_le_diagScaledL2OpNorm`,
    `phaseSpectralRadius_boundaryMatrix_eq_diagScaledL2OpNorm`.
  - Equations (lines 922–923): `diagScaledL2OpNorm`,
    `isGreatest_spectrum_transpose_mul_self_diagonal_conj`,
    `diagScaledL2OpNorm_eq_sInf_sqrt_sSup_spectrum`.
  - Equation (line 931): `scaledGramMatrix`, `transpose_mul_self_diagonal_boundaryMatrix`.
  - Equations `\eqref{polynomial}`, `\eqref{defbeta}`, `\eqref{defgamma}` (lines 935–941):
    `gramBeta`, `gramGamma`, `det_smul_one_sub_scaledGramMatrix`.
  - Equations (lines 944–952): `gramBeta_sq_sub_four_mul_gramGamma`, `gramDiscriminant_nonneg`,
    `l2_opNorm_diagonal_boundaryMatrix`, `diagScaledL2OpNorm_boundaryMatrix_eq_sInf`.
  - Equations (lines 955–961): `two_mul_target_sq_le_gramBeta_add_sqrt`,
    `gramBeta_add_sqrt_eq_min_iff`, `diagScaledL2OpNorm_boundaryMatrix`.
- `arxiv-2022-12-09.tex`, Section 6 (`\label{sectionscalar}`,
  lines 716–720):
  - Equation `\eqref{scalarsys}` (line 716): `scalarBoundaryMatrix`,
    `scalarBoundaryMatrix_mulVec`.
  - Statement on line 720: `phaseSpectralRadius_scalarBoundaryMatrix`,
    `diagScaledL2OpNorm_scalarBoundaryMatrix`, `one_lt_phaseSpectralRadius_scalarBoundaryMatrix`,
    `phaseSpectralRadius_scalarBoundaryMatrix_ne_sqrt_two`.

## Formalization notes

In `arXiv:2212.04879v1`, Section 6, line 720 states that the $2 \times 2$ scalar comparison
boundary matrix $\mathbf{K} = \bigl(\begin{smallmatrix} 1 & -1 \\ 1 & -1 \end{smallmatrix}\bigr)$
satisfies $\bar{\rho}(\mathbf{K}) = \sqrt{2}$. Under the paper's definition of $\bar{\rho}$ on
line 221, choosing $\theta = (0, \pi)$ yields the product
$\mathrm{diag}(1, -1)\mathbf{K} =
\bigl(\begin{smallmatrix} 1 & -1 \\ -1 & 1 \end{smallmatrix}\bigr)$
with eigenvalue $2$, while $\|\mathbf{K}\|_2 = 2$, so the exact value is
$\bar{\rho}(\mathbf{K}) = \rho_2(\mathbf{K}) = 2 \ne \sqrt{2}$
(`phaseSpectralRadius_scalarBoundaryMatrix`, `diagScaledL2OpNorm_scalarBoundaryMatrix`,
`phaseSpectralRadius_scalarBoundaryMatrix_ne_sqrt_two`). The qualitative conclusion on line 720
that $\bar{\rho}(\mathbf{K}) > 1$ holds a fortiori
(`one_lt_phaseSpectralRadius_scalarBoundaryMatrix`).
-/

public section

namespace Papers.arxiv_2212_04879

open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal

/-! ### Unitary phase diagonal matrices and Euclidean operator norm bounds -/

section UnitPhaseDiag

variable {n : Type*} [DecidableEq n]

/-- The complex diagonal matrix with diagonal entries $e^{-i \theta_j}$ associated with a real
phase vector $\theta : n \to \mathbb{R}$. -/
noncomputable def unitPhaseDiag (θ : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i ↦ Complex.exp (-Complex.I * (θ i : ℂ)))

/-- Definitional expansion of `unitPhaseDiag`. -/
theorem unitPhaseDiag_def (θ : n → ℝ) :
    unitPhaseDiag θ = Matrix.diagonal (fun i ↦ Complex.exp (-Complex.I * (θ i : ℂ))) := by
  rfl

/-- Diagonal entries of `unitPhaseDiag θ` equal $e^{-i \theta_i}$. -/
@[simp, grind =]
theorem unitPhaseDiag_apply_same (θ : n → ℝ) (i : n) :
    unitPhaseDiag θ i i = Complex.exp (-Complex.I * (θ i : ℂ)) := by
  rw [unitPhaseDiag_def, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of `unitPhaseDiag θ` vanish. -/
theorem unitPhaseDiag_apply_of_ne (θ : n → ℝ) {i j : n} (hij : i ≠ j) :
    unitPhaseDiag θ i j = 0 := by
  rw [unitPhaseDiag_def, Matrix.diagonal_apply_ne _ hij]

/-- At the zero phase vector, `unitPhaseDiag` is the identity matrix. -/
@[simp, grind =]
theorem unitPhaseDiag_zero : unitPhaseDiag (0 : n → ℝ) = 1 := by
  simp [unitPhaseDiag_def]

end UnitPhaseDiag

section FintypeNormAndSpectralRadius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complexifying a real square matrix preserves its Euclidean operator norm. -/
theorem l2_opNorm_map_ofReal (K : Matrix n n ℝ) :
    ‖K.map Complex.ofReal‖ = ‖K‖ := by
  classical
  have hnorm_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  set Tℂ := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (K.map Complex.ofReal)
  set Tℝ := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) K
  refine le_antisymm ?_ ?_
  · refine Tℂ.opNorm_le_bound (norm_nonneg Tℝ) fun z ↦ ?_
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ (z.ofLp i).re)
    let y : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ (z.ofLp i).im)
    have hz_norm : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, x, y, Real.norm_eq_abs, sq_abs,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hnorm_sq (z.ofLp i)
    have hTz_re (i : n) : ((Tℂ z).ofLp i).re = (Tℝ x).ofLp i := by
      simp [Tℂ, Tℝ, x, Matrix.mulVec, dotProduct]
    have hTz_im (i : n) : ((Tℂ z).ofLp i).im = (Tℝ y).ofLp i := by
      simp [Tℂ, Tℝ, y, Matrix.mulVec, dotProduct]
    have hTz_norm : ‖Tℂ z‖ ^ 2 = ‖Tℝ x‖ ^ 2 + ‖Tℝ y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hTz_re i, ← hTz_im i]
      exact hnorm_sq ((Tℂ z).ofLp i)
    have hbound : ‖Tℂ z‖ ^ 2 ≤ (‖Tℝ‖ * ‖z‖) ^ 2 := by
      have hx : ‖Tℝ x‖ ^ 2 ≤ (‖Tℝ‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (Tℝ.le_opNorm x) 2
      have hy : ‖Tℝ y‖ ^ 2 ≤ (‖Tℝ‖ * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (Tℝ.le_opNorm y) 2
      calc
        ‖Tℂ z‖ ^ 2 = ‖Tℝ x‖ ^ 2 + ‖Tℝ y‖ ^ 2 := hTz_norm
        _ ≤ (‖Tℝ‖ * ‖x‖) ^ 2 + (‖Tℝ‖ * ‖y‖) ^ 2 := add_le_add hx hy
        _ = ‖Tℝ‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
        _ = ‖Tℝ‖ ^ 2 * ‖z‖ ^ 2 := by rw [hz_norm]
        _ = (‖Tℝ‖ * ‖z‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hbound
  · refine Tℝ.opNorm_le_bound (norm_nonneg Tℂ) fun x ↦ ?_
    let z : EuclideanSpace ℂ n := WithLp.toLp 2 (fun i ↦ (x.ofLp i : ℂ))
    have hz : ‖z‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, z]
    have hTz : ‖Tℂ z‖ = ‖Tℝ x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, Tℂ, Tℝ, z]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hentry : ((K.map Complex.ofReal *ᵥ fun j ↦ (x.ofLp j : ℂ)) i) =
          (((K *ᵥ x.ofLp) i : ℝ) : ℂ) := by
        simp [Matrix.mulVec, dotProduct]
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, hentry, Complex.norm_real]
    rw [← hz, ← hTz]
    exact Tℂ.le_opNorm z

/-- The complex spectral radius of a square complex matrix is bounded above by its Euclidean
operator `nnnorm` coerced to `ℝ≥0∞`. -/
theorem spectralRadius_le_l2_opNNNorm (M : Matrix n n ℂ) :
    spectralRadius ℂ M ≤ (‖M‖₊ : ℝ≥0∞) := by
  exact spectralRadius_le_nnNorm M

/-- Converting the complex spectral radius of `M : Matrix n n ℂ` to `ℝ` yields a quantity bounded
by the Euclidean operator norm `‖M‖`. -/
theorem spectralRadius_toReal_le_l2_opNorm (M : Matrix n n ℂ) :
    (spectralRadius ℂ M).toReal ≤ ‖M‖ := by
  simpa using ENNReal.toReal_mono (ENNReal.coe_ne_top (r := ‖M‖₊))
    (spectralRadius_le_l2_opNNNorm M)

end FintypeNormAndSpectralRadius

/-- The complex spectral radius of a finite square matrix is finite (`≠ ⊤`). -/
theorem spectralRadius_ne_top {m : Type*} [Fintype m] (M : Matrix m m ℂ) :
    spectralRadius ℂ M ≠ ⊤ := by
  classical
  exact ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := ‖M‖₊)) (spectralRadius_le_l2_opNNNorm M)

/-! ### Silkowski phase spectral radius and diagonal-scaling Euclidean operator norm -/

section FiniteMatrixPhaseAndDiagScaling

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every phase diagonal matrix `unitPhaseDiag θ` belongs to the complex unitary group
`Matrix.unitaryGroup n ℂ`. -/
theorem unitPhaseDiag_mem_unitaryGroup (θ : n → ℝ) :
    unitPhaseDiag θ ∈ Matrix.unitaryGroup n ℂ := by
  rw [unitPhaseDiag_def, Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
  intro i
  rw [Unitary.mem_iff_self_mul_star]
  have hstar : star (Complex.exp (-Complex.I * (θ i : ℂ))) =
      Complex.exp (Complex.I * (θ i : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  rw [hstar, ← Complex.exp_add]; simp

/-- Left multiplication by `unitPhaseDiag θ` preserves the Euclidean operator norm on
`Matrix n n ℂ`. -/
@[simp, grind =]
theorem l2_opNorm_unitPhaseDiag_mul (θ : n → ℝ) (M : Matrix n n ℂ) :
    ‖unitPhaseDiag θ * M‖ = ‖M‖ := by
  exact CStarRing.norm_coe_unitary_mul ⟨unitPhaseDiag θ, unitPhaseDiag_mem_unitaryGroup θ⟩ M

/-- The **Silkowski phase spectral radius** $\bar{\rho}(K)$ of a real square matrix
$K \in \mathbb{R}^{n \times n}$, defined as the supremum over all phase vectors
$\theta : n \to \mathbb{R}$ of the complex spectral radius of
$\mathrm{diag}(e^{-i\theta_j}) K$. -/
noncomputable def phaseSpectralRadius (K : Matrix n n ℝ) : ℝ :=
  sSup (Set.range fun θ : n → ℝ ↦
    (spectralRadius ℂ (unitPhaseDiag θ * K.map Complex.ofReal)).toReal)

/-- Definitional expansion of `phaseSpectralRadius`. -/
theorem phaseSpectralRadius_def (K : Matrix n n ℝ) :
    phaseSpectralRadius K = sSup (Set.range fun θ : n → ℝ ↦
      (spectralRadius ℂ (unitPhaseDiag θ * K.map Complex.ofReal)).toReal) := by
  rfl

/-- The range of phase-perturbed spectral radii defining `phaseSpectralRadius` is nonempty. -/
theorem range_toReal_spectralRadius_unitPhaseDiag_nonempty (K : Matrix n n ℝ) :
    (Set.range fun θ : n → ℝ ↦
      (spectralRadius ℂ (unitPhaseDiag θ * K.map Complex.ofReal)).toReal).Nonempty := by
  exact Set.range_nonempty _

/-- Every phase-perturbed spectral radius `(spectralRadius ℂ (unitPhaseDiag θ * K_ℂ)).toReal` is
bounded above by `‖K.map Complex.ofReal‖`. -/
theorem toReal_spectralRadius_unitPhaseDiag_le_norm_map (K : Matrix n n ℝ) (θ : n → ℝ) :
    (spectralRadius ℂ (unitPhaseDiag θ * K.map Complex.ofReal)).toReal ≤
      ‖K.map Complex.ofReal‖ := by
  exact (spectralRadius_toReal_le_l2_opNorm _).trans_eq
    (l2_opNorm_unitPhaseDiag_mul θ (K.map Complex.ofReal))

/-- The range of phase-perturbed spectral radii defining `phaseSpectralRadius` is bounded above by
`‖K.map Complex.ofReal‖`. -/
theorem bddAbove_range_toReal_spectralRadius_unitPhaseDiag (K : Matrix n n ℝ) :
    BddAbove (Set.range fun θ : n → ℝ ↦
      (spectralRadius ℂ (unitPhaseDiag θ * K.map Complex.ofReal)).toReal) := by
  refine ⟨‖K.map Complex.ofReal‖, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact toReal_spectralRadius_unitPhaseDiag_le_norm_map K θ

/-- For every phase vector `θ`, the real spectral radius of
`unitPhaseDiag θ * K.map Complex.ofReal` is at most `phaseSpectralRadius K`. -/
theorem toReal_spectralRadius_unitPhaseDiag_le_phaseSpectralRadius
    (K : Matrix n n ℝ) (θ : n → ℝ) :
    (spectralRadius ℂ (unitPhaseDiag θ * K.map Complex.ofReal)).toReal ≤
      phaseSpectralRadius K := by
  exact le_csSup (bddAbove_range_toReal_spectralRadius_unitPhaseDiag K) (Set.mem_range_self θ)

/-- The Silkowski phase spectral radius `phaseSpectralRadius K` is nonnegative. -/
theorem phaseSpectralRadius_nonneg (K : Matrix n n ℝ) :
    0 ≤ phaseSpectralRadius K := by
  exact ENNReal.toReal_nonneg.trans
    (toReal_spectralRadius_unitPhaseDiag_le_phaseSpectralRadius K 0)

/-- The Silkowski phase spectral radius is bounded above by the Euclidean operator norm `‖K‖`. -/
theorem phaseSpectralRadius_le_l2_opNorm (K : Matrix n n ℝ) :
    phaseSpectralRadius K ≤ ‖K‖ := by
  rw [phaseSpectralRadius_def, ← l2_opNorm_map_ofReal]
  refine csSup_le (range_toReal_spectralRadius_unitPhaseDiag_nonempty K) ?_
  rintro _ ⟨θ, rfl⟩
  exact toReal_spectralRadius_unitPhaseDiag_le_norm_map K θ

/-- Every complex spectral value `μ` of `unitPhaseDiag θ * K.map Complex.ofReal` has norm at most
`phaseSpectralRadius K`. -/
theorem le_phaseSpectralRadius_of_mem_spectrum {K : Matrix n n ℝ} {θ : n → ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (unitPhaseDiag θ * K.map Complex.ofReal)) :
    ‖μ‖ ≤ phaseSpectralRadius K := by
  have hle_sr : (‖μ‖₊ : ℝ≥0∞) ≤
      spectralRadius ℂ (unitPhaseDiag θ * K.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ _) ↦ (‖z‖₊ : ℝ≥0∞)) μ hμ
  have hle_real : ‖μ‖ ≤
      (spectralRadius ℂ (unitPhaseDiag θ * K.map Complex.ofReal)).toReal := by
    simpa using ENNReal.toReal_mono
      (spectralRadius_ne_top (unitPhaseDiag θ * K.map Complex.ofReal)) hle_sr
  exact hle_real.trans (toReal_spectralRadius_unitPhaseDiag_le_phaseSpectralRadius K θ)

/-- For `0 ≤ r`, the Silkowski phase spectral radius of `K` is at most `r` if and only if every
complex spectral value of `unitPhaseDiag θ * K.map Complex.ofReal` has norm at most `r` for all
phase vectors `θ : n → ℝ`. -/
theorem phaseSpectralRadius_le_iff {K : Matrix n n ℝ} {r : ℝ} (hr : 0 ≤ r) :
    phaseSpectralRadius K ≤ r ↔
      ∀ θ : n → ℝ, ∀ μ ∈ spectrum ℂ (unitPhaseDiag θ * K.map Complex.ofReal), ‖μ‖ ≤ r := by
  refine ⟨fun hle θ μ hμ ↦ (le_phaseSpectralRadius_of_mem_spectrum hμ).trans hle, fun h ↦ ?_⟩
  rw [phaseSpectralRadius_def]
  refine csSup_le (range_toReal_spectralRadius_unitPhaseDiag_nonempty K) ?_
  rintro _ ⟨θ, rfl⟩
  have hsr : spectralRadius ℂ (unitPhaseDiag θ * K.map Complex.ofReal) ≤
      ENNReal.ofReal r := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    have hcoe : (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := by
      simpa using (ENNReal.ofReal_toReal (a := (‖μ‖₊ : ℝ≥0∞)) ENNReal.coe_ne_top).symm
    rw [hcoe]
    exact ENNReal.ofReal_le_ofReal (h θ μ hμ)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsr).trans_eq (ENNReal.toReal_ofReal hr)

/-- The **diagonal-scaling Euclidean operator norm** $\rho_2(K)$ of a real square matrix
$K \in \mathbb{R}^{n \times n}$, defined as the infimum of $\|D K D^{-1}\|_2$ over all entrywise
positive diagonal matrices $D = \mathrm{diag}(d_1, \dots, d_n)$ with $d_i > 0$. -/
noncomputable def diagScaledL2OpNorm (K : Matrix n n ℝ) : ℝ :=
  sInf {r : ℝ | ∃ d : n → ℝ, (∀ i, 0 < d i) ∧
    r = ‖Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹)‖}

/-- Definitional expansion of `diagScaledL2OpNorm`. -/
theorem diagScaledL2OpNorm_def (K : Matrix n n ℝ) :
    diagScaledL2OpNorm K = sInf {r : ℝ | ∃ d : n → ℝ, (∀ i, 0 < d i) ∧
      r = ‖Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹)‖} := by
  rfl

/-- The set of positively diagonally scaled Euclidean operator norms of `K` is nonempty, witnessed
by the constant unit scaling `d = fun _ ↦ 1`. -/
theorem diagScaledL2OpNorm_set_nonempty (K : Matrix n n ℝ) :
    {r : ℝ | ∃ d : n → ℝ, (∀ i, 0 < d i) ∧
      r = ‖Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹)‖}.Nonempty := by
  exact ⟨‖Matrix.diagonal (fun _ : n ↦ (1 : ℝ)) * K * Matrix.diagonal (fun _ : n ↦ (1 : ℝ)⁻¹)‖,
    fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩

/-- The set of positively diagonally scaled Euclidean operator norms of `K` is bounded below by
`0`. -/
theorem bddBelow_diagScaledL2OpNorm_set (K : Matrix n n ℝ) :
    BddBelow {r : ℝ | ∃ d : n → ℝ, (∀ i, 0 < d i) ∧
      r = ‖Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹)‖} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, rfl⟩
  exact norm_nonneg _

/-- For any entrywise positive vector `d : n → ℝ`, `diagScaledL2OpNorm K` is bounded above by
`‖diagonal d * K * diagonal d⁻¹‖`. -/
theorem diagScaledL2OpNorm_le_of_pos (K : Matrix n n ℝ) {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    diagScaledL2OpNorm K ≤ ‖Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹)‖ := by
  exact csInf_le (bddBelow_diagScaledL2OpNorm_set K) ⟨d, hd, rfl⟩

/-- The diagonal-scaling Euclidean operator norm `diagScaledL2OpNorm K` is nonnegative. -/
theorem diagScaledL2OpNorm_nonneg (K : Matrix n n ℝ) :
    0 ≤ diagScaledL2OpNorm K := by
  refine le_csInf (diagScaledL2OpNorm_set_nonempty K) ?_
  rintro _ ⟨_, _, rfl⟩
  exact norm_nonneg _

/-- The diagonal-scaling Euclidean operator norm is at most the unscaled Euclidean operator norm
`‖K‖`. -/
theorem diagScaledL2OpNorm_le_l2_opNorm (K : Matrix n n ℝ) :
    diagScaledL2OpNorm K ≤ ‖K‖ := by
  simpa using diagScaledL2OpNorm_le_of_pos K (d := fun _ ↦ 1) (fun _ ↦ zero_lt_one)

/-- **Universal diagonal-scaling inequality** ($\bar{\rho}(K) \le \rho_2(K)$): for every real
square matrix `K : Matrix n n ℝ`, its Silkowski phase spectral radius is bounded above by its
diagonal-scaling Euclidean operator norm. -/
theorem phaseSpectralRadius_le_diagScaledL2OpNorm (K : Matrix n n ℝ) :
    phaseSpectralRadius K ≤ diagScaledL2OpNorm K := by
  rw [diagScaledL2OpNorm_def]
  refine le_csInf (diagScaledL2OpNorm_set_nonempty K) ?_
  rintro _ ⟨d, hd, rfl⟩
  rw [phaseSpectralRadius_def]
  refine csSup_le (range_toReal_spectralRadius_unitPhaseDiag_nonempty K) ?_
  rintro _ ⟨θ, rfl⟩
  dsimp only
  let dc : n → ℂ := fun i ↦ (d i : ℂ)
  let dcinv : n → ℂ := fun i ↦ ((d i)⁻¹ : ℂ)
  have hdc_ne (i : n) : dc i ≠ 0 := Complex.ofReal_ne_zero.mpr (hd i).ne'
  have hmul_inv : Matrix.diagonal dc * Matrix.diagonal dcinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (hdc_ne i)
  have hinv_mul : Matrix.diagonal dcinv * Matrix.diagonal dc = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact inv_mul_cancel₀ (hdc_ne i)
  let u : (Matrix n n ℂ)ˣ := ⟨Matrix.diagonal dc, Matrix.diagonal dcinv, hmul_inv, hinv_mul⟩
  have hcomm : (u : Matrix n n ℂ) * unitPhaseDiag θ =
      unitPhaseDiag θ * (u : Matrix n n ℂ) := by
    change Matrix.diagonal dc * unitPhaseDiag θ = unitPhaseDiag θ * Matrix.diagonal dc
    rw [unitPhaseDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  have hmap_scaled : (u : Matrix n n ℂ) * K.map Complex.ofReal * (↑u⁻¹ : Matrix n n ℂ) =
      (Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹)).map Complex.ofReal := by
    have h1 : Matrix.diagonal dc = (Matrix.diagonal d).map Complex.ofReal := by
      ext i j; by_cases hij : i = j <;> simp [dc, hij]
    have h2 : Matrix.diagonal dcinv =
        (Matrix.diagonal (fun i ↦ (d i)⁻¹)).map Complex.ofReal := by
      ext i j; by_cases hij : i = j <;> simp [dcinv, hij]
    change Matrix.diagonal dc * K.map Complex.ofReal * Matrix.diagonal dcinv = _
    rw [h1, h2]
    change (Complex.ofRealHom.mapMatrix (Matrix.diagonal d)) * (Complex.ofRealHom.mapMatrix K) *
        (Complex.ofRealHom.mapMatrix (Matrix.diagonal (fun i ↦ (d i)⁻¹))) =
      Complex.ofRealHom.mapMatrix (Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹))
    rw [← map_mul, ← map_mul]
  have hconj : (u : Matrix n n ℂ) * (unitPhaseDiag θ * K.map Complex.ofReal) *
      (↑u⁻¹ : Matrix n n ℂ) = unitPhaseDiag θ *
        (Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹)).map Complex.ofReal := by
    calc
      (u : Matrix n n ℂ) * (unitPhaseDiag θ * K.map Complex.ofReal) * (↑u⁻¹ : Matrix n n ℂ)
        = ((u : Matrix n n ℂ) * unitPhaseDiag θ) * K.map Complex.ofReal *
            (↑u⁻¹ : Matrix n n ℂ) := by simp [mul_assoc]
      _ = unitPhaseDiag θ *
            ((u : Matrix n n ℂ) * K.map Complex.ofReal * (↑u⁻¹ : Matrix n n ℂ)) := by
          rw [hcomm]; simp [mul_assoc]
      _ = unitPhaseDiag θ *
            (Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹)).map Complex.ofReal := by
          rw [hmap_scaled]
  have hspec : spectrum ℂ (unitPhaseDiag θ * K.map Complex.ofReal) =
      spectrum ℂ (unitPhaseDiag θ *
        (Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹)).map Complex.ofReal) := by
    rw [← hconj, spectrum.units_conjugate]
  have hsr_eq : spectralRadius ℂ (unitPhaseDiag θ * K.map Complex.ofReal) =
      spectralRadius ℂ (unitPhaseDiag θ *
        (Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹)).map Complex.ofReal) := by
    simp only [spectralRadius_eq_of_unital, hspec]
  rw [hsr_eq]
  refine (spectralRadius_toReal_le_l2_opNorm _).trans_eq ?_
  rw [l2_opNorm_unitPhaseDiag_mul, l2_opNorm_map_ofReal]

end FiniteMatrixPhaseAndDiagScaling

section NonemptyGramCharacterization

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- On a nonempty finite index type, for any diagonal scaling vector `d : n → ℝ`, the squared
Euclidean operator norm of `diagonal d * K * diagonal d⁻¹` is the greatest element of the real
spectrum of `(diagonal d * K * diagonal d⁻¹)ᵀ * (diagonal d * K * diagonal d⁻¹)`. -/
theorem isGreatest_spectrum_transpose_mul_self_diagonal_conj (K : Matrix n n ℝ) (d : n → ℝ) :
    IsGreatest
      (spectrum ℝ
        ((Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹))ᵀ *
          (Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹))))
      (‖Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹)‖ ^ 2) := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isGreatest_spectrum_conjTranspose_mul_self
      (Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹))

/-- On a nonempty finite index type, `diagScaledL2OpNorm K` equals the infimum over entrywise
positive `d : n → ℝ` of the square root of the largest real eigenvalue (`sSup` of `spectrum ℝ`) of
the scaled Gram matrix `(diagonal d * K * diagonal d⁻¹)ᵀ * (diagonal d * K * diagonal d⁻¹)`. -/
theorem diagScaledL2OpNorm_eq_sInf_sqrt_sSup_spectrum (K : Matrix n n ℝ) :
    diagScaledL2OpNorm K = sInf {r : ℝ | ∃ d : n → ℝ, (∀ i, 0 < d i) ∧
      r = Real.sqrt (sSup (spectrum ℝ
        ((Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹))ᵀ *
          (Matrix.diagonal d * K * Matrix.diagonal (fun i ↦ (d i)⁻¹)))))} := by
  rw [diagScaledL2OpNorm_def]
  congr 1
  ext r
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
  rw [(isGreatest_spectrum_transpose_mul_self_diagonal_conj K d).csSup_eq,
    Real.sqrt_sq (norm_nonneg _)]

end NonemptyGramCharacterization

/-! ### Closed-loop $3 \times 3$ inviscid boundary feedback matrix -/

section ThreeByThreeBoundaryMatrix

/-- The $3 \times 3$ closed-loop inviscid boundary coupling matrix $\mathbf{K}(k_1, k_2)$ for the
delayed output-feedback hyperbolic system with control gains $(k_1, k_2) \in \mathbb{R}^2$. -/
def boundaryMatrix (k₁ k₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-2 * k₁, 1, -k₂], ![1, 0, 0], ![1, 0, 0]]

/-- Definitional expansion of `boundaryMatrix`. -/
theorem boundaryMatrix_def (k₁ k₂ : ℝ) :
    boundaryMatrix k₁ k₂ = Matrix.of ![![-2 * k₁, 1, -k₂], ![1, 0, 0], ![1, 0, 0]] := by
  rfl

/-- Action of `boundaryMatrix k₁ k₂` on a three-component boundary vector
$(y_1(t, 1), y_2(t, 1), \hat{y}_2(t, 1))^\top$. -/
@[simp, grind =]
theorem boundaryMatrix_mulVec (k₁ k₂ y₁1 y₂1 yHat₂1 : ℝ) :
    boundaryMatrix k₁ k₂ *ᵥ ![y₁1, y₂1, yHat₂1] =
      ![-2 * k₁ * y₁1 + y₂1 - k₂ * yHat₂1, y₁1, y₁1] := by
  ext i
  fin_cases i <;>
    simp [boundaryMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The symmetric $3 \times 3$ Gram matrix
$\mathcal{M} = (D \mathbf{K} D^{-1})^\top (D \mathbf{K} D^{-1})$ associated with the normalized
diagonal scaling $D = \mathrm{diag}(1, \theta_2, \theta_3)$. -/
noncomputable def scaledGramMatrix (k₁ k₂ θ₂ θ₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![4 * k₁ ^ 2 + θ₂ ^ 2 + θ₃ ^ 2, -2 * k₁ * θ₂⁻¹, 2 * k₁ * k₂ * θ₃⁻¹],
    ![-2 * k₁ * θ₂⁻¹, θ₂⁻¹ ^ 2, -k₂ * θ₂⁻¹ * θ₃⁻¹],
    ![2 * k₁ * k₂ * θ₃⁻¹, -k₂ * θ₂⁻¹ * θ₃⁻¹, k₂ ^ 2 * θ₃⁻¹ ^ 2]]

/-- Definitional expansion of `scaledGramMatrix`. -/
theorem scaledGramMatrix_def (k₁ k₂ θ₂ θ₃ : ℝ) :
    scaledGramMatrix k₁ k₂ θ₂ θ₃ =
      Matrix.of ![![4 * k₁ ^ 2 + θ₂ ^ 2 + θ₃ ^ 2, -2 * k₁ * θ₂⁻¹, 2 * k₁ * k₂ * θ₃⁻¹],
        ![-2 * k₁ * θ₂⁻¹, θ₂⁻¹ ^ 2, -k₂ * θ₂⁻¹ * θ₃⁻¹],
        ![2 * k₁ * k₂ * θ₃⁻¹, -k₂ * θ₂⁻¹ * θ₃⁻¹, k₂ ^ 2 * θ₃⁻¹ ^ 2]] := by
  rfl

/-- The trace coefficient
$\beta = 4k_1^2 + (\theta_2^2 + \theta_2^{-2}) + (\theta_3^2 + k_2^2 \theta_3^{-2})$ of the
nontrivial quadratic factor of $\det(\mu I_3 - \mathcal{M})$. -/
noncomputable def gramBeta (k₁ k₂ θ₂ θ₃ : ℝ) : ℝ :=
  4 * k₁ ^ 2 + (θ₂ ^ 2 + θ₂⁻¹ ^ 2) + (θ₃ ^ 2 + k₂ ^ 2 * θ₃⁻¹ ^ 2)

/-- Definitional expansion of `gramBeta`. -/
theorem gramBeta_def (k₁ k₂ θ₂ θ₃ : ℝ) :
    gramBeta k₁ k₂ θ₂ θ₃ =
      4 * k₁ ^ 2 + (θ₂ ^ 2 + θ₂⁻¹ ^ 2) + (θ₃ ^ 2 + k₂ ^ 2 * θ₃⁻¹ ^ 2) := by
  rfl

/-- The second-minor coefficient
$\gamma = 1 + \theta_2^{-2} \theta_3^2 + k_2^2 + k_2^2 \theta_2^2 \theta_3^{-2}$ of the nontrivial
quadratic factor of $\det(\mu I_3 - \mathcal{M})$. -/
noncomputable def gramGamma (k₂ θ₂ θ₃ : ℝ) : ℝ :=
  1 + θ₂⁻¹ ^ 2 * θ₃ ^ 2 + k₂ ^ 2 + k₂ ^ 2 * θ₂ ^ 2 * θ₃⁻¹ ^ 2

/-- Definitional expansion of `gramGamma`. -/
theorem gramGamma_def (k₂ θ₂ θ₃ : ℝ) :
    gramGamma k₂ θ₂ θ₃ =
      1 + θ₂⁻¹ ^ 2 * θ₃ ^ 2 + k₂ ^ 2 + k₂ ^ 2 * θ₂ ^ 2 * θ₃⁻¹ ^ 2 := by
  rfl

/-- With $D = \mathrm{diag}(1, \theta_2, \theta_3)$ and
$D_{\mathrm{inv}} = \mathrm{diag}(1, \theta_2^{-1}, \theta_3^{-1})$, the Gram matrix
$(D \mathbf{K} D_{\mathrm{inv}})^\top (D \mathbf{K} D_{\mathrm{inv}})$ equals
`scaledGramMatrix k₁ k₂ θ₂ θ₃`. -/
theorem transpose_mul_self_diagonal_boundaryMatrix (k₁ k₂ θ₂ θ₃ : ℝ) :
    (Matrix.diagonal ![1, θ₂, θ₃] * boundaryMatrix k₁ k₂ *
        Matrix.diagonal ![1, θ₂⁻¹, θ₃⁻¹])ᵀ *
      (Matrix.diagonal ![1, θ₂, θ₃] * boundaryMatrix k₁ k₂ *
        Matrix.diagonal ![1, θ₂⁻¹, θ₃⁻¹]) =
      scaledGramMatrix k₁ k₂ θ₂ θ₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boundaryMatrix_def, scaledGramMatrix_def, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.diagonal] <;>
    ring

/-- For $\theta_2 > 0$ and $\theta_3 > 0$, the characteristic determinant of `scaledGramMatrix`
factors as $\det(\mu I_3 - \mathcal{M}) = \mu (\mu^2 - \beta \mu + \gamma)$. -/
theorem det_smul_one_sub_scaledGramMatrix {k₁ k₂ θ₂ θ₃ : ℝ} (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃)
    (μ : ℝ) :
    Matrix.det (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - scaledGramMatrix k₁ k₂ θ₂ θ₃) =
      μ * (μ ^ 2 - gramBeta k₁ k₂ θ₂ θ₃ * μ + gramGamma k₂ θ₂ θ₃) := by
  have h2 : θ₂ ≠ 0 := hθ₂.ne'
  have h3 : θ₃ ≠ 0 := hθ₃.ne'
  rw [Matrix.det_fin_three]
  simp only [scaledGramMatrix_def, gramBeta_def, gramGamma_def, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  field_simp [h2, h3]
  ring

/-- Explicit expansion of the quadratic discriminant $\beta^2 - 4\gamma$ for $\theta_2 > 0$ and
$\theta_3 > 0$. -/
theorem gramBeta_sq_sub_four_mul_gramGamma {k₁ k₂ θ₂ θ₃ : ℝ} (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) :
    gramBeta k₁ k₂ θ₂ θ₃ ^ 2 - 4 * gramGamma k₂ θ₂ θ₃ =
      16 * k₁ ^ 4 + 8 * k₁ ^ 2 * (θ₂ ^ 2 + θ₂⁻¹ ^ 2) +
        8 * k₁ ^ 2 * (θ₃ ^ 2 + k₂ ^ 2 * θ₃⁻¹ ^ 2) +
        (θ₂ ^ 4 + θ₂⁻¹ ^ 4) + (θ₃ ^ 4 + k₂ ^ 4 * θ₃⁻¹ ^ 4) +
        2 * (θ₂ ^ 2 * θ₃ ^ 2 + k₂ ^ 2 * θ₂⁻¹ ^ 2 * θ₃⁻¹ ^ 2) - 2 - 2 * k₂ ^ 2 -
        2 * (θ₂⁻¹ ^ 2 * θ₃ ^ 2 + k₂ ^ 2 * θ₂ ^ 2 * θ₃⁻¹ ^ 2) := by
  have h2 : θ₂ ≠ 0 := hθ₂.ne'
  have h3 : θ₃ ≠ 0 := hθ₃.ne'
  rw [gramBeta_def, gramGamma_def]
  field_simp [h2, h3]
  ring

/-- Sum-of-squares factorization of $\beta^2 - 4\gamma$ when $\theta_2 \ne 0$ and
$\theta_3 \ne 0$. -/
private lemma gramDiscriminant_eq_sum_sq {k₁ k₂ θ₂ θ₃ : ℝ} (hθ₂ : θ₂ ≠ 0) (hθ₃ : θ₃ ≠ 0) :
    gramBeta k₁ k₂ θ₂ θ₃ ^ 2 - 4 * gramGamma k₂ θ₂ θ₃ =
      (θ₂ ^ 2 + θ₃ ^ 2 - θ₂⁻¹ ^ 2 - k₂ ^ 2 * θ₃⁻¹ ^ 2) ^ 2 + 16 * k₁ ^ 4 +
        8 * k₁ ^ 2 * (θ₂ ^ 2 + θ₃ ^ 2 + θ₂⁻¹ ^ 2 + k₂ ^ 2 * θ₃⁻¹ ^ 2) := by
  rw [gramBeta_def, gramGamma_def]
  field_simp [hθ₂, hθ₃]
  ring

/-- For $\theta_2 > 0$, the coefficient `gramBeta k₁ k₂ θ₂ θ₃` is strictly positive. -/
theorem gramBeta_pos {k₁ k₂ θ₂ θ₃ : ℝ} (hθ₂ : 0 < θ₂) :
    0 < gramBeta k₁ k₂ θ₂ θ₃ := by
  rw [gramBeta_def]
  have hsq : 0 < θ₂ ^ 2 := sq_pos_of_pos hθ₂
  positivity

/-- For $\theta_2 > 0$ and $\theta_3 > 0$, the discriminant $\beta^2 - 4\gamma$ is nonnegative. -/
theorem gramDiscriminant_nonneg {k₁ k₂ θ₂ θ₃ : ℝ} (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) :
    0 ≤ gramBeta k₁ k₂ θ₂ θ₃ ^ 2 - 4 * gramGamma k₂ θ₂ θ₃ := by
  rw [gramDiscriminant_eq_sum_sq hθ₂.ne' hθ₃.ne']
  positivity

/-- Over a field, a scalar `μ` belongs to the spectrum of a finite square matrix `A` if and only
if `det (μ • 1 - A) = 0`. -/
private lemma mem_spectrum_matrix_iff_det_eq_zero {𝕜 m : Type*} [Field 𝕜] [Fintype m]
    [DecidableEq m] (A : Matrix m m 𝕜) (μ : 𝕜) :
    μ ∈ spectrum 𝕜 A ↔ Matrix.det (μ • (1 : Matrix m m 𝕜) - A) = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- For $\theta_2 > 0$ and $\theta_3 > 0$, the Euclidean operator norm of the diagonally scaled
boundary matrix $D \mathbf{K} D^{-1}$ with $D = \mathrm{diag}(1, \theta_2, \theta_3)$ equals
$\sqrt{(\beta + \sqrt{\beta^2 - 4\gamma}) / 2}$. -/
theorem l2_opNorm_diagonal_boundaryMatrix {k₁ k₂ θ₂ θ₃ : ℝ} (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) :
    ‖Matrix.diagonal ![1, θ₂, θ₃] * boundaryMatrix k₁ k₂ *
        Matrix.diagonal ![1, θ₂⁻¹, θ₃⁻¹]‖ =
      Real.sqrt ((gramBeta k₁ k₂ θ₂ θ₃ +
        Real.sqrt (gramBeta k₁ k₂ θ₂ θ₃ ^ 2 - 4 * gramGamma k₂ θ₂ θ₃)) / 2) := by
  have hd_inv : (fun i : Fin 3 ↦ (![1, θ₂, θ₃] i)⁻¹) = ![1, θ₂⁻¹, θ₃⁻¹] := by
    ext i; fin_cases i <;> simp
  have hGreatest := isGreatest_spectrum_transpose_mul_self_diagonal_conj
    (boundaryMatrix k₁ k₂) ![1, θ₂, θ₃]
  rw [hd_inv, transpose_mul_self_diagonal_boundaryMatrix] at hGreatest
  set β := gramBeta k₁ k₂ θ₂ θ₃
  set γ := gramGamma k₂ θ₂ θ₃
  set s := Real.sqrt (β ^ 2 - 4 * γ)
  set rPlus := (β + s) / 2
  set rMinus := (β - s) / 2
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = β ^ 2 - 4 * γ := Real.sq_sqrt (gramDiscriminant_nonneg hθ₂ hθ₃)
  have hβ_pos : 0 < β := gramBeta_pos hθ₂
  have hrPlus_nonneg : 0 ≤ rPlus := by positivity
  have hpoly (μ : ℝ) : μ ^ 2 - β * μ + γ = (μ - rPlus) * (μ - rMinus) := by
    have hprod : rPlus * rMinus = γ := by
      dsimp only [rPlus, rMinus]
      calc
        (β + s) / 2 * ((β - s) / 2) = (β ^ 2 - s ^ 2) / 4 := by ring
        _ = (β ^ 2 - (β ^ 2 - 4 * γ)) / 4 := by rw [hs_sq]
        _ = γ := by ring
    have hsum : rPlus + rMinus = β := by dsimp only [rPlus, rMinus]; ring
    calc
      μ ^ 2 - β * μ + γ = μ ^ 2 - (rPlus + rMinus) * μ + rPlus * rMinus := by rw [hsum, hprod]
      _ = (μ - rPlus) * (μ - rMinus) := by ring
  have hGreatest' : IsGreatest (spectrum ℝ (scaledGramMatrix k₁ k₂ θ₂ θ₃)) rPlus := by
    refine ⟨?_, ?_⟩
    · rw [mem_spectrum_matrix_iff_det_eq_zero, det_smul_one_sub_scaledGramMatrix hθ₂ hθ₃]
      change rPlus * (rPlus ^ 2 - β * rPlus + γ) = 0
      rw [hpoly rPlus, sub_self, zero_mul, mul_zero]
    · intro μ hμ
      rw [mem_spectrum_matrix_iff_det_eq_zero, det_smul_one_sub_scaledGramMatrix hθ₂ hθ₃] at hμ
      change μ * (μ ^ 2 - β * μ + γ) = 0 at hμ
      rw [hpoly μ, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
      rcases hμ with rfl | rfl | rfl
      · exact hrPlus_nonneg
      · exact le_rfl
      · dsimp only [rPlus, rMinus]; linarith
  have hsq_eq : ‖Matrix.diagonal ![1, θ₂, θ₃] * boundaryMatrix k₁ k₂ *
      Matrix.diagonal ![1, θ₂⁻¹, θ₃⁻¹]‖ ^ 2 = rPlus :=
    hGreatest.unique hGreatest'
  rw [← hsq_eq, Real.sqrt_sq (norm_nonneg _)]

/-- Reduction of `diagScaledL2OpNorm (boundaryMatrix k₁ k₂)` to the infimum over normalized
positive diagonal scalings $\theta_2 > 0$ and $\theta_3 > 0$ of
$\sqrt{(\beta + \sqrt{\beta^2 - 4\gamma}) / 2}$. -/
theorem diagScaledL2OpNorm_boundaryMatrix_eq_sInf (k₁ k₂ : ℝ) :
    diagScaledL2OpNorm (boundaryMatrix k₁ k₂) =
      sInf {r : ℝ | ∃ θ₂ > 0, ∃ θ₃ > 0,
        r = Real.sqrt ((gramBeta k₁ k₂ θ₂ θ₃ +
          Real.sqrt (gramBeta k₁ k₂ θ₂ θ₃ ^ 2 - 4 * gramGamma k₂ θ₂ θ₃)) / 2)} := by
  rw [diagScaledL2OpNorm_def]
  congr 1
  ext r
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hd0 : d 0 ≠ 0 := (hd 0).ne'
    refine ⟨d 1 / d 0, div_pos (hd 1) (hd 0), d 2 / d 0, div_pos (hd 2) (hd 0), ?_⟩
    have hmat : Matrix.diagonal d * boundaryMatrix k₁ k₂ * Matrix.diagonal (fun i ↦ (d i)⁻¹) =
        Matrix.diagonal ![1, d 1 / d 0, d 2 / d 0] * boundaryMatrix k₁ k₂ *
          Matrix.diagonal ![1, (d 1 / d 0)⁻¹, (d 2 / d 0)⁻¹] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.diagonal] <;>
        field_simp [hd0]
    rw [hmat, l2_opNorm_diagonal_boundaryMatrix (div_pos (hd 1) (hd 0)) (div_pos (hd 2) (hd 0))]
  · rintro ⟨θ₂, hθ₂, θ₃, hθ₃, rfl⟩
    have hd_pos : ∀ i : Fin 3, 0 < (![1, θ₂, θ₃] : Fin 3 → ℝ) i := by
      intro i; fin_cases i <;> simp [hθ₂, hθ₃]
    have hd_inv : (fun i : Fin 3 ↦ (![1, θ₂, θ₃] i)⁻¹) = ![1, θ₂⁻¹, θ₃⁻¹] := by
      ext i; fin_cases i <;> simp
    refine ⟨![1, θ₂, θ₃], hd_pos, ?_⟩
    rw [hd_inv, l2_opNorm_diagonal_boundaryMatrix hθ₂ hθ₃]

/-- Algebraic identity $\big(|k_1| + \sqrt{1 + k_1^2 + |k_2|}\big)^2 =
2 k_1^2 + 1 + |k_2| + 2 |k_1| \sqrt{1 + k_1^2 + |k_2|}$. -/
private lemma target_radius_sq (k₁ k₂ : ℝ) :
    (|k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|)) ^ 2 =
      2 * k₁ ^ 2 + 1 + |k₂| + 2 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|) := by
  have hrad : 0 ≤ 1 + k₁ ^ 2 + |k₂| := by positivity
  calc
    (|k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|)) ^ 2
      = |k₁| ^ 2 + 2 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|) +
          Real.sqrt (1 + k₁ ^ 2 + |k₂|) ^ 2 := by ring
    _ = k₁ ^ 2 + 2 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|) + (1 + k₁ ^ 2 + |k₂|) := by
        rw [sq_abs, Real.sq_sqrt hrad]
    _ = 2 * k₁ ^ 2 + 1 + |k₂| + 2 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|) := by ring

/-- Sum-of-squares decomposition of `gramBeta` when $\theta_2 \ne 0$ and $\theta_3 \ne 0$. -/
private lemma gramBeta_eq_sum_sq {k₁ k₂ θ₂ θ₃ : ℝ} (h2 : θ₂ ≠ 0) (h3 : θ₃ ≠ 0) :
    gramBeta k₁ k₂ θ₂ θ₃ =
      4 * k₁ ^ 2 + 2 + 2 * |k₂| + (θ₂ - θ₂⁻¹) ^ 2 + (θ₃ - |k₂| * θ₃⁻¹) ^ 2 := by
  have hB : θ₃ ^ 2 + k₂ ^ 2 * θ₃⁻¹ ^ 2 = 2 * |k₂| + (θ₃ - |k₂| * θ₃⁻¹) ^ 2 := by
    rw [← sq_abs k₂]; field_simp [h3]; ring
  have hA : θ₂ ^ 2 + θ₂⁻¹ ^ 2 = 2 + (θ₂ - θ₂⁻¹) ^ 2 := by field_simp [h2]; ring
  rw [gramBeta_def, hA, hB]; ring

/-- Pointwise lower bound $\sqrt{\beta^2 - 4\gamma} \ge 4 |k_1| \sqrt{1 + k_1^2 + |k_2|}$ for
$\theta_2 > 0$ and $\theta_3 > 0$. -/
private lemma four_mul_abs_mul_sqrt_le_sqrt_gramDiscriminant {k₁ k₂ θ₂ θ₃ : ℝ}
    (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) :
    4 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|) ≤
      Real.sqrt (gramBeta k₁ k₂ θ₂ θ₃ ^ 2 - 4 * gramGamma k₂ θ₂ θ₃) := by
  have h2 : θ₂ ≠ 0 := hθ₂.ne'
  have h3 : θ₃ ≠ 0 := hθ₃.ne'
  have hsum : θ₂ ^ 2 + θ₃ ^ 2 + θ₂⁻¹ ^ 2 + k₂ ^ 2 * θ₃⁻¹ ^ 2 =
      2 + 2 * |k₂| + (θ₂ - θ₂⁻¹) ^ 2 + (θ₃ - |k₂| * θ₃⁻¹) ^ 2 := by
    linear_combination gramBeta_eq_sum_sq (k₁ := 0) (k₂ := k₂) h2 h3 -
      congrArg (fun x ↦ x) (gramBeta_def 0 k₂ θ₂ θ₃)
  have hrad : 0 ≤ 1 + k₁ ^ 2 + |k₂| := by positivity
  have hlhs : (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|)) ^ 2 =
      16 * k₁ ^ 2 * (1 + k₁ ^ 2 + |k₂|) := by
    calc
      (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|)) ^ 2
        = 16 * |k₁| ^ 2 * Real.sqrt (1 + k₁ ^ 2 + |k₂|) ^ 2 := by ring
      _ = 16 * k₁ ^ 2 * (1 + k₁ ^ 2 + |k₂|) := by rw [sq_abs, Real.sq_sqrt hrad]
  have hdisc_ge : (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|)) ^ 2 ≤
      gramBeta k₁ k₂ θ₂ θ₃ ^ 2 - 4 * gramGamma k₂ θ₂ θ₃ := by
    rw [gramDiscriminant_eq_sum_sq h2 h3, hsum, hlhs]
    have hsq1 : 0 ≤ (θ₂ ^ 2 + θ₃ ^ 2 - θ₂⁻¹ ^ 2 - k₂ ^ 2 * θ₃⁻¹ ^ 2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ 8 * k₁ ^ 2 * ((θ₂ - θ₂⁻¹) ^ 2 + (θ₃ - |k₂| * θ₃⁻¹) ^ 2) := by positivity
    linarith
  exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hdisc_ge)

/-- Pointwise lower bound $\beta + \sqrt{\beta^2 - 4\gamma} \ge
2\big(|k_1| + \sqrt{1 + k_1^2 + |k_2|}\big)^2$ for all $\theta_2 > 0$ and $\theta_3 > 0$. -/
theorem two_mul_target_sq_le_gramBeta_add_sqrt {k₁ k₂ θ₂ θ₃ : ℝ} (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) :
    2 * (|k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|)) ^ 2 ≤
      gramBeta k₁ k₂ θ₂ θ₃ +
        Real.sqrt (gramBeta k₁ k₂ θ₂ θ₃ ^ 2 - 4 * gramGamma k₂ θ₂ θ₃) := by
  have hβ := gramBeta_eq_sum_sq (k₁ := k₁) (k₂ := k₂) hθ₂.ne' hθ₃.ne'
  have hsqrt_ge := four_mul_abs_mul_sqrt_le_sqrt_gramDiscriminant (k₁ := k₁) (k₂ := k₂) hθ₂ hθ₃
  rw [target_radius_sq]
  linarith [hβ, hsqrt_ge, sq_nonneg (θ₂ - θ₂⁻¹), sq_nonneg (θ₃ - |k₂| * θ₃⁻¹)]

/-- For $\theta_2 > 0$ and $\theta_3 > 0$, $\beta + \sqrt{\beta^2 - 4\gamma}$ attains its lower
bound $2\big(|k_1| + \sqrt{1 + k_1^2 + |k_2|}\big)^2$ if and only if $\theta_2^2 = 1$ and
$\theta_3^2 = |k_2|$. -/
theorem gramBeta_add_sqrt_eq_min_iff {k₁ k₂ θ₂ θ₃ : ℝ} (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) :
    gramBeta k₁ k₂ θ₂ θ₃ +
        Real.sqrt (gramBeta k₁ k₂ θ₂ θ₃ ^ 2 - 4 * gramGamma k₂ θ₂ θ₃) =
      2 * (|k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|)) ^ 2 ↔
      θ₂ ^ 2 = 1 ∧ θ₃ ^ 2 = |k₂| := by
  have h2 : θ₂ ≠ 0 := hθ₂.ne'
  have h3 : θ₃ ≠ 0 := hθ₃.ne'
  have hβ := gramBeta_eq_sum_sq (k₁ := k₁) (k₂ := k₂) h2 h3
  constructor
  · intro heq
    have hsqrt_ge := four_mul_abs_mul_sqrt_le_sqrt_gramDiscriminant (k₁ := k₁) (k₂ := k₂) hθ₂ hθ₃
    rw [target_radius_sq] at heq
    have hA_zero : (θ₂ - θ₂⁻¹) ^ 2 = 0 := by
      linarith [heq, hβ, hsqrt_ge, sq_nonneg (θ₂ - θ₂⁻¹), sq_nonneg (θ₃ - |k₂| * θ₃⁻¹)]
    have hB_zero : (θ₃ - |k₂| * θ₃⁻¹) ^ 2 = 0 := by
      linarith [heq, hβ, hsqrt_ge, sq_nonneg (θ₂ - θ₂⁻¹), sq_nonneg (θ₃ - |k₂| * θ₃⁻¹)]
    have hθ₂_diff : θ₂ - θ₂⁻¹ = 0 := sq_eq_zero_iff.mp hA_zero
    have hθ₃_diff : θ₃ - |k₂| * θ₃⁻¹ = 0 := sq_eq_zero_iff.mp hB_zero
    refine ⟨?_, ?_⟩
    · have hmul := congrArg (· * θ₂) hθ₂_diff; field_simp [h2] at hmul; linarith
    · have hmul := congrArg (· * θ₃) hθ₃_diff; field_simp [h3] at hmul; linarith
  · rintro ⟨hθ₂_sq, hθ₃_sq⟩
    have hrad : 0 ≤ 1 + k₁ ^ 2 + |k₂| := by positivity
    have hlhs_sq : (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|)) ^ 2 =
        16 * k₁ ^ 2 * (1 + k₁ ^ 2 + |k₂|) := by
      calc
        (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|)) ^ 2
          = 16 * |k₁| ^ 2 * Real.sqrt (1 + k₁ ^ 2 + |k₂|) ^ 2 := by ring
        _ = 16 * k₁ ^ 2 * (1 + k₁ ^ 2 + |k₂|) := by rw [sq_abs, Real.sq_sqrt hrad]
    have hθ₂_inv_sq : θ₂⁻¹ ^ 2 = 1 := by rw [inv_pow, hθ₂_sq, inv_one]
    have hk₂_inv_sq : k₂ ^ 2 * θ₃⁻¹ ^ 2 = |k₂| := by
      rw [← sq_abs k₂, ← hθ₃_sq, inv_pow]; field_simp [h3]
    have hβ_val : gramBeta k₁ k₂ θ₂ θ₃ = 4 * k₁ ^ 2 + 2 + 2 * |k₂| := by
      rw [gramBeta_def, hθ₂_sq, hθ₂_inv_sq, hk₂_inv_sq, hθ₃_sq]; ring
    have hdisc_val : gramBeta k₁ k₂ θ₂ θ₃ ^ 2 - 4 * gramGamma k₂ θ₂ θ₃ =
        (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|)) ^ 2 := by
      rw [gramDiscriminant_eq_sum_sq h2 h3, hθ₂_sq, hθ₂_inv_sq, hk₂_inv_sq, hθ₃_sq, hlhs_sq]; ring
    rw [hdisc_val, Real.sqrt_sq (by positivity), hβ_val, target_radius_sq]; ring

/-- When $k_2 \ne 0$, evaluating the normalized diagonal scaling at $\theta_2 = 1$ and
$\theta_3 = \sqrt{|k_2|} > 0$ yields
$\|D \mathbf{K} D^{-1}\| = |k_1| + \sqrt{1 + k_1^2 + |k_2|}$. -/
theorem l2_opNorm_diagonal_boundaryMatrix_optimal_of_ne_zero (k₁ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ≠ 0) :
    ‖Matrix.diagonal ![1, 1, Real.sqrt |k₂|] * boundaryMatrix k₁ k₂ *
        Matrix.diagonal ![1, 1⁻¹, (Real.sqrt |k₂|)⁻¹]‖ =
      |k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|) := by
  have hk₂_abs : 0 < |k₂| := abs_pos.mpr hk₂
  have hθ₃ : 0 < Real.sqrt |k₂| := Real.sqrt_pos.mpr hk₂_abs
  rw [l2_opNorm_diagonal_boundaryMatrix zero_lt_one hθ₃]
  have hmin : gramBeta k₁ k₂ 1 (Real.sqrt |k₂|) +
      Real.sqrt (gramBeta k₁ k₂ 1 (Real.sqrt |k₂|) ^ 2 - 4 * gramGamma k₂ 1 (Real.sqrt |k₂|)) =
      2 * (|k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|)) ^ 2 :=
    (gramBeta_add_sqrt_eq_min_iff zero_lt_one hθ₃).mpr ⟨one_pow 2, Real.sq_sqrt hk₂_abs.le⟩
  rw [hmin, mul_div_cancel_left₀ _ two_ne_zero, Real.sqrt_sq (by positivity)]

/-- When $k_2 = 0$, evaluating at $\theta_2 = 1$ and $\theta_3 = \delta > 0$ yields
$\|D_\delta \mathbf{K}(k_1, 0) D_\delta^{-1}\| \le |k_1| + \sqrt{1 + k_1^2} + \delta$. -/
private lemma l2_opNorm_diagonal_boundaryMatrix_zero_le (k₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ‖Matrix.diagonal ![1, 1, δ] * boundaryMatrix k₁ 0 *
        Matrix.diagonal ![1, 1⁻¹, δ⁻¹]‖ ≤
      |k₁| + Real.sqrt (1 + k₁ ^ 2) + δ := by
  rw [l2_opNorm_diagonal_boundaryMatrix zero_lt_one hδ]
  have hβ : gramBeta k₁ 0 1 δ = 4 * k₁ ^ 2 + 2 + δ ^ 2 := by rw [gramBeta_def]; norm_num
  have hdisc_le : gramBeta k₁ 0 1 δ ^ 2 - 4 * gramGamma 0 1 δ ≤
      (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2) + δ ^ 2) ^ 2 := by
    rw [gramDiscriminant_eq_sum_sq one_ne_zero hδ.ne']
    have hk_le : |k₁| ≤ Real.sqrt (1 + k₁ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have hrad : 0 ≤ 1 + k₁ ^ 2 := by positivity
    have hsq_term : (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2)) ^ 2 = 16 * k₁ ^ 2 * (1 + k₁ ^ 2) := by
      calc
        (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2)) ^ 2
          = 16 * |k₁| ^ 2 * Real.sqrt (1 + k₁ ^ 2) ^ 2 := by ring
        _ = 16 * k₁ ^ 2 * (1 + k₁ ^ 2) := by rw [sq_abs, Real.sq_sqrt hrad]
    have hcross : 8 * k₁ ^ 2 * δ ^ 2 ≤ 8 * |k₁| * Real.sqrt (1 + k₁ ^ 2) * δ ^ 2 := by
      have h1 : |k₁| * |k₁| ≤ |k₁| * Real.sqrt (1 + k₁ ^ 2) :=
        mul_le_mul_of_nonneg_left hk_le (abs_nonneg k₁)
      have h2 : k₁ ^ 2 ≤ |k₁| * Real.sqrt (1 + k₁ ^ 2) := by simpa only [← sq, sq_abs] using h1
      nlinarith [sq_nonneg δ]
    calc
      (1 ^ 2 + δ ^ 2 - 1⁻¹ ^ 2 - 0 ^ 2 * δ⁻¹ ^ 2) ^ 2 + 16 * k₁ ^ 4 +
          8 * k₁ ^ 2 * (1 ^ 2 + δ ^ 2 + 1⁻¹ ^ 2 + 0 ^ 2 * δ⁻¹ ^ 2)
        = 16 * k₁ ^ 2 * (1 + k₁ ^ 2) + 8 * k₁ ^ 2 * δ ^ 2 + δ ^ 4 := by ring
      _ ≤ 16 * k₁ ^ 2 * (1 + k₁ ^ 2) + 8 * |k₁| * Real.sqrt (1 + k₁ ^ 2) * δ ^ 2 + δ ^ 4 := by
          linarith
      _ = (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2)) ^ 2 +
            2 * (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2)) * δ ^ 2 + (δ ^ 2) ^ 2 := by
          rw [hsq_term]; ring
      _ = (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2) + δ ^ 2) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (gramBeta k₁ 0 1 δ ^ 2 - 4 * gramGamma 0 1 δ) ≤
      4 * |k₁| * Real.sqrt (1 + k₁ ^ 2) + δ ^ 2 :=
    (Real.sqrt_le_sqrt hdisc_le).trans_eq (Real.sqrt_sq (by positivity))
  have hr₀_sq : (|k₁| + Real.sqrt (1 + k₁ ^ 2)) ^ 2 =
      2 * k₁ ^ 2 + 1 + 2 * |k₁| * Real.sqrt (1 + k₁ ^ 2) := by simpa using target_radius_sq k₁ 0
  have hquot_le : (gramBeta k₁ 0 1 δ +
      Real.sqrt (gramBeta k₁ 0 1 δ ^ 2 - 4 * gramGamma 0 1 δ)) / 2 ≤
      (|k₁| + Real.sqrt (1 + k₁ ^ 2) + δ) ^ 2 := by
    have hr₀_nonneg : 0 ≤ |k₁| + Real.sqrt (1 + k₁ ^ 2) := by positivity
    calc
      (gramBeta k₁ 0 1 δ + Real.sqrt (gramBeta k₁ 0 1 δ ^ 2 - 4 * gramGamma 0 1 δ)) / 2
        ≤ (gramBeta k₁ 0 1 δ + (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2) + δ ^ 2)) / 2 := by linarith
      _ = (4 * k₁ ^ 2 + 2 + δ ^ 2 + (4 * |k₁| * Real.sqrt (1 + k₁ ^ 2) + δ ^ 2)) / 2 := by
          rw [hβ]
      _ = (2 * k₁ ^ 2 + 1 + 2 * |k₁| * Real.sqrt (1 + k₁ ^ 2)) + δ ^ 2 := by ring
      _ = (|k₁| + Real.sqrt (1 + k₁ ^ 2)) ^ 2 + δ ^ 2 := by rw [hr₀_sq]
      _ ≤ (|k₁| + Real.sqrt (1 + k₁ ^ 2) + δ) ^ 2 := by nlinarith
  exact (Real.sqrt_le_sqrt hquot_le).trans_eq (Real.sqrt_sq (by positivity))

/-- Upper bound $\rho_2(\mathbf{K}(k_1, k_2)) \le |k_1| + \sqrt{1 + k_1^2 + |k_2|}$ for all
$(k_1, k_2) \in \mathbb{R}^2$. -/
theorem diagScaledL2OpNorm_boundaryMatrix_le (k₁ k₂ : ℝ) :
    diagScaledL2OpNorm (boundaryMatrix k₁ k₂) ≤ |k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|) := by
  by_cases hk₂ : k₂ = 0
  · subst hk₂
    simp only [abs_zero, add_zero]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hδ : 0 < ε / 2 := half_pos hε
    have hd_pos : ∀ i : Fin 3, 0 < (![1, 1, ε / 2] : Fin 3 → ℝ) i := by
      intro i; fin_cases i <;> simp [hδ]
    have hd_inv : (fun i : Fin 3 ↦ (![1, 1, ε / 2] i)⁻¹) = ![1, 1⁻¹, (ε / 2)⁻¹] := by
      ext i; fin_cases i <;> simp
    have hle := diagScaledL2OpNorm_le_of_pos (boundaryMatrix k₁ 0) hd_pos
    rw [hd_inv] at hle
    have hbound := hle.trans (l2_opNorm_diagonal_boundaryMatrix_zero_le k₁ hδ)
    linarith
  · have hd_pos : ∀ i : Fin 3, 0 < (![1, 1, Real.sqrt |k₂|] : Fin 3 → ℝ) i := by
      intro i; fin_cases i <;> simp [Real.sqrt_pos.mpr (abs_pos.mpr hk₂)]
    have hd_inv : (fun i : Fin 3 ↦ (![1, 1, Real.sqrt |k₂|] i)⁻¹) =
        ![1, 1⁻¹, (Real.sqrt |k₂|)⁻¹] := by
      ext i; fin_cases i <;> simp
    have hle := diagScaledL2OpNorm_le_of_pos (boundaryMatrix k₁ k₂) hd_pos
    rw [hd_inv, l2_opNorm_diagonal_boundaryMatrix_optimal_of_ne_zero k₁ hk₂] at hle
    exact hle

/-- Explicit phase triple $\theta \in \mathbb{R}^3$ at which
$\mathrm{unitPhaseDiag}(\theta)\mathbf{K}(k_1, k_2)$ attains the real positive eigenvalue
$|k_1| + \sqrt{1 + k_1^2 + |k_2|}$. -/
noncomputable def optimalBoundaryPhase (k₁ k₂ : ℝ) : Fin 3 → ℝ :=
  let s₁ := if 0 ≤ k₁ then Real.pi else 0
  let s₂ := if 0 ≤ k₂ then Real.pi else 0
  ![s₁, s₁, s₁ + s₂]

/-- Definitional expansion of `optimalBoundaryPhase`. -/
theorem optimalBoundaryPhase_def (k₁ k₂ : ℝ) :
    optimalBoundaryPhase k₁ k₂ =
      ![if 0 ≤ k₁ then Real.pi else 0,
        if 0 ≤ k₁ then Real.pi else 0,
        (if 0 ≤ k₁ then Real.pi else 0) + (if 0 ≤ k₂ then Real.pi else 0)] := by
  rfl

/-- Evaluation of $e^{-i\pi} = -1$ in $\mathbb{C}$. -/
private lemma exp_neg_I_mul_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
  have h : -Complex.I * (Real.pi : ℂ) = (-(Real.pi : ℂ)) * Complex.I := by ring
  rw [h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi, Complex.sin_pi]
  ring

/-- For the phase choice $s = \pi$ if $0 \le x$ and $0$ otherwise, $e^{-i s} \in \{1, -1\}$
satisfies $-x e^{-i s} = |x|$ and $(e^{-i s})^2 = 1$. -/
private lemma sign_phase_spec (x : ℝ) :
    let s : ℝ := if 0 ≤ x then Real.pi else 0;
    (-(x : ℂ)) * Complex.exp (-Complex.I * (s : ℂ)) = ((|x| : ℝ) : ℂ) ∧
      Complex.exp (-Complex.I * (s : ℂ)) ^ 2 = 1 := by
  dsimp only
  split_ifs with hx
  · rw [exp_neg_I_mul_pi, abs_of_nonneg hx]
    exact ⟨by ring, by ring⟩
  · rw [abs_of_neg (lt_of_not_ge hx)]
    simp

/-- At `θ = optimalBoundaryPhase k₁ k₂`, the positive scalar
$\mu = |k_1| + \sqrt{1 + k_1^2 + |k_2|}$ satisfies
$\det(\mu I_3 - \mathrm{unitPhaseDiag}(\theta)\mathbf{K}_{\mathbb{C}}) = 0$. -/
theorem det_smul_one_sub_unitPhaseDiag_boundaryMatrix (k₁ k₂ : ℝ) :
    let μ : ℂ := ((|k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|) : ℝ) : ℂ);
    Matrix.det (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        unitPhaseDiag (optimalBoundaryPhase k₁ k₂) *
          (boundaryMatrix k₁ k₂).map Complex.ofReal) = 0 := by
  intro μ
  have hr_eq : (|k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|)) ^ 2 =
      2 * |k₁| * (|k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|)) + 1 + |k₂| := by
    rw [target_radius_sq]
    calc
      2 * k₁ ^ 2 + 1 + |k₂| + 2 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|)
        = 2 * |k₁| ^ 2 + 1 + |k₂| + 2 * |k₁| * Real.sqrt (1 + k₁ ^ 2 + |k₂|) := by rw [sq_abs]
      _ = 2 * |k₁| * (|k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|)) + 1 + |k₂| := by ring
  have hr_complex : μ ^ 2 = 2 * ((|k₁| : ℝ) : ℂ) * μ + 1 + ((|k₂| : ℝ) : ℂ) := by
    change (((|k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|) : ℝ) : ℂ) ^ 2) =
      2 * ((|k₁| : ℝ) : ℂ) * ((|k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|) : ℝ) : ℂ) + 1 +
        ((|k₂| : ℝ) : ℂ)
    exact_mod_cast hr_eq
  set s₁ : ℝ := if 0 ≤ k₁ then Real.pi else 0
  set s₂ : ℝ := if 0 ≤ k₂ then Real.pi else 0
  obtain ⟨hk₁_sign, hs₁_sq⟩ := sign_phase_spec k₁
  obtain ⟨hk₂_sign, _⟩ := sign_phase_spec k₂
  change (-(k₁ : ℂ)) * Complex.exp (-Complex.I * (s₁ : ℂ)) = ((|k₁| : ℝ) : ℂ) at hk₁_sign
  change Complex.exp (-Complex.I * (s₁ : ℂ)) ^ 2 = 1 at hs₁_sq
  change (-(k₂ : ℂ)) * Complex.exp (-Complex.I * (s₂ : ℂ)) = ((|k₂| : ℝ) : ℂ) at hk₂_sign
  set z₁ : ℂ := Complex.exp (-Complex.I * (s₁ : ℂ))
  set z₂ : ℂ := Complex.exp (-Complex.I * (s₂ : ℂ))
  have hexp_sum : Complex.exp (-Complex.I * (((s₁ + s₂ : ℝ) : ℂ))) = z₁ * z₂ := by
    push_cast; rw [mul_add, Complex.exp_add]
  have hprod_entry : unitPhaseDiag (optimalBoundaryPhase k₁ k₂) *
      (boundaryMatrix k₁ k₂).map Complex.ofReal =
      Matrix.of ![![-2 * (k₁ : ℂ) * z₁, z₁, -(k₂ : ℂ) * z₁],
        ![z₁, 0, 0], ![z₁ * z₂, 0, 0]] := by
    have hopt : optimalBoundaryPhase k₁ k₂ = ![s₁, s₁, s₁ + s₂] := by
      rw [optimalBoundaryPhase_def]
    have hexp_sum' : Complex.exp (-(Complex.I * ((s₁ : ℂ) + (s₂ : ℂ)))) = z₁ * z₂ := by
      simpa [neg_mul] using hexp_sum
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hopt, boundaryMatrix_def, unitPhaseDiag_def, Matrix.diagonal_mul, z₁, hexp_sum'] <;>
      ring
  rw [hprod_entry, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail]
  norm_num
  calc
    (μ + 2 * (k₁ : ℂ) * z₁) * μ * μ - z₁ * z₁ * μ + (k₂ : ℂ) * z₁ * μ * (z₁ * z₂)
      = μ * (μ ^ 2 - 2 * ((-(k₁ : ℂ)) * z₁) * μ - z₁ ^ 2 - z₁ ^ 2 * ((-(k₂ : ℂ)) * z₂)) := by ring
    _ = μ * (μ ^ 2 - 2 * ((|k₁| : ℝ) : ℂ) * μ - 1 - 1 * ((|k₂| : ℝ) : ℂ)) := by
        rw [hk₁_sign, hs₁_sq, hk₂_sign]
    _ = 0 := by rw [hr_complex]; ring

/-- At `θ = optimalBoundaryPhase k₁ k₂`, the scalar $|k_1| + \sqrt{1 + k_1^2 + |k_2|}$ belongs to
the complex spectrum of $\mathrm{unitPhaseDiag}(\theta)\mathbf{K}_{\mathbb{C}}$. -/
theorem mem_spectrum_unitPhaseDiag_boundaryMatrix (k₁ k₂ : ℝ) :
    ((|k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|) : ℝ) : ℂ) ∈
      spectrum ℂ (unitPhaseDiag (optimalBoundaryPhase k₁ k₂) *
        (boundaryMatrix k₁ k₂).map Complex.ofReal) := by
  rw [mem_spectrum_matrix_iff_det_eq_zero]
  exact det_smul_one_sub_unitPhaseDiag_boundaryMatrix k₁ k₂

/-- Lower bound $|k_1| + \sqrt{1 + k_1^2 + |k_2|} \le \bar{\rho}(\mathbf{K}(k_1, k_2))$ for all
$(k_1, k_2) \in \mathbb{R}^2$. -/
theorem le_phaseSpectralRadius_boundaryMatrix (k₁ k₂ : ℝ) :
    |k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|) ≤ phaseSpectralRadius (boundaryMatrix k₁ k₂) := by
  have hle := le_phaseSpectralRadius_of_mem_spectrum
    (mem_spectrum_unitPhaseDiag_boundaryMatrix k₁ k₂)
  have hnonneg : 0 ≤ |k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|) := by positivity
  rwa [Complex.norm_real, Real.norm_of_nonneg hnonneg] at hle

/-- Closed-form Silkowski phase spectral radius of `boundaryMatrix k₁ k₂`:
$\bar{\rho}(\mathbf{K}(k_1, k_2)) = |k_1| + \sqrt{1 + k_1^2 + |k_2|}$ for all
$(k_1, k_2) \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem phaseSpectralRadius_boundaryMatrix (k₁ k₂ : ℝ) :
    phaseSpectralRadius (boundaryMatrix k₁ k₂) = |k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|) := by
  exact le_antisymm
    ((phaseSpectralRadius_le_diagScaledL2OpNorm (boundaryMatrix k₁ k₂)).trans
      (diagScaledL2OpNorm_boundaryMatrix_le k₁ k₂))
    (le_phaseSpectralRadius_boundaryMatrix k₁ k₂)

/-- Closed-form diagonal-scaling Euclidean operator norm of `boundaryMatrix k₁ k₂`:
$\rho_2(\mathbf{K}(k_1, k_2)) = |k_1| + \sqrt{1 + k_1^2 + |k_2|}$ for all
$(k_1, k_2) \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem diagScaledL2OpNorm_boundaryMatrix (k₁ k₂ : ℝ) :
    diagScaledL2OpNorm (boundaryMatrix k₁ k₂) = |k₁| + Real.sqrt (1 + k₁ ^ 2 + |k₂|) := by
  exact le_antisymm
    (diagScaledL2OpNorm_boundaryMatrix_le k₁ k₂)
    ((le_phaseSpectralRadius_boundaryMatrix k₁ k₂).trans
      (phaseSpectralRadius_le_diagScaledL2OpNorm (boundaryMatrix k₁ k₂)))

/-- Equality $\bar{\rho}(\mathbf{K}(k_1, k_2)) = \rho_2(\mathbf{K}(k_1, k_2))$ between the
Silkowski phase spectral radius and the diagonal-scaling Euclidean operator norm for all
$(k_1, k_2) \in \mathbb{R}^2$. -/
theorem phaseSpectralRadius_boundaryMatrix_eq_diagScaledL2OpNorm (k₁ k₂ : ℝ) :
    phaseSpectralRadius (boundaryMatrix k₁ k₂) = diagScaledL2OpNorm (boundaryMatrix k₁ k₂) := by
  rw [phaseSpectralRadius_boundaryMatrix, diagScaledL2OpNorm_boundaryMatrix]

/-- Universal lower bound $1 \le \bar{\rho}(\mathbf{K}(k_1, k_2))$ for all gains
$(k_1, k_2) \in \mathbb{R}^2$, showing lack of delay-robustness in the inviscid system. -/
theorem one_le_phaseSpectralRadius_boundaryMatrix (k₁ k₂ : ℝ) :
    1 ≤ phaseSpectralRadius (boundaryMatrix k₁ k₂) := by
  rw [phaseSpectralRadius_boundaryMatrix]
  have hsqrt : 1 ≤ Real.sqrt (1 + k₁ ^ 2 + |k₂|) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + k₁ ^ 2 + |k₂|) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg k₁, abs_nonneg k₂])
  linarith [hsqrt, abs_nonneg k₁]

/-- For the deadbeat feedback gains $(k_1, k_2) = (0, 1)$, the Silkowski phase spectral radius of
`boundaryMatrix 0 1` equals $\sqrt{2}$. -/
theorem phaseSpectralRadius_deadbeat :
    phaseSpectralRadius (boundaryMatrix 0 1) = Real.sqrt 2 := by
  rw [phaseSpectralRadius_boundaryMatrix]
  norm_num

end ThreeByThreeBoundaryMatrix

/-! ### Scalar $2 \times 2$ comparison boundary matrix -/

section TwoByTwoScalarComparison

/-- The $2 \times 2$ inviscid boundary coupling matrix
$\mathbf{K} = \bigl(\begin{smallmatrix} 1 & -1 \\ 1 & -1 \end{smallmatrix}\bigr)$ of the
simplified scalar comparison transport system. -/
def scalarBoundaryMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -1], ![1, -1]]

/-- Definitional expansion of `scalarBoundaryMatrix`. -/
theorem scalarBoundaryMatrix_def :
    scalarBoundaryMatrix = Matrix.of ![![1, -1], ![1, -1]] := by
  rfl

/-- Action of `scalarBoundaryMatrix` on a two-component boundary vector
$(y(t, 1), \hat{y}(t, 1))^\top$. -/
@[simp, grind =]
theorem scalarBoundaryMatrix_mulVec (y1 yHat1 : ℝ) :
    scalarBoundaryMatrix *ᵥ ![y1, yHat1] = ![y1 - yHat1, y1 - yHat1] := by
  ext i
  fin_cases i <;>
    simp [scalarBoundaryMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- At the phase vector $\theta = (0, \pi)$, the complex scalar $2$ belongs to the spectrum of
$\mathrm{unitPhaseDiag}(\theta)\mathbf{K}_{\mathbb{C}}$ for `scalarBoundaryMatrix`. -/
theorem two_mem_spectrum_unitPhaseDiag_scalarBoundaryMatrix :
    (2 : ℂ) ∈ spectrum ℂ (unitPhaseDiag ![0, Real.pi] *
      scalarBoundaryMatrix.map Complex.ofReal) := by
  rw [mem_spectrum_matrix_iff_det_eq_zero, Matrix.det_fin_two]
  simp only [scalarBoundaryMatrix_def, unitPhaseDiag_def, Matrix.diagonal_mul,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, Complex.ofReal_one, Complex.ofReal_neg, exp_neg_I_mul_pi]
  norm_num

/-- The unscaled Euclidean operator norm of `scalarBoundaryMatrix` equals $2$. -/
theorem l2_opNorm_scalarBoundaryMatrix :
    ‖scalarBoundaryMatrix‖ = 2 := by
  have hGreatest : IsGreatest
      (spectrum ℝ (scalarBoundaryMatrixᵀ * scalarBoundaryMatrix))
      (‖scalarBoundaryMatrix‖ ^ 2) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isGreatest_spectrum_conjTranspose_mul_self scalarBoundaryMatrix
  have hdet (μ : ℝ) :
      Matrix.det (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        scalarBoundaryMatrixᵀ * scalarBoundaryMatrix) = μ * (μ - 4) := by
    rw [Matrix.det_fin_two]
    simp [scalarBoundaryMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hGreatest' : IsGreatest (spectrum ℝ (scalarBoundaryMatrixᵀ * scalarBoundaryMatrix)) 4 := by
    refine ⟨?_, ?_⟩
    · rw [mem_spectrum_matrix_iff_det_eq_zero, hdet]; norm_num
    · intro μ hμ
      rw [mem_spectrum_matrix_iff_det_eq_zero, hdet, mul_eq_zero, sub_eq_zero] at hμ
      rcases hμ with rfl | rfl <;> norm_num
  have hsq : ‖scalarBoundaryMatrix‖ ^ 2 = 2 ^ 2 := by linarith [hGreatest.unique hGreatest']
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The Silkowski phase spectral radius of `scalarBoundaryMatrix` equals $2$ (attained at the
phase vector $\theta = (0, \pi)$). -/
@[simp, grind =]
theorem phaseSpectralRadius_scalarBoundaryMatrix :
    phaseSpectralRadius scalarBoundaryMatrix = 2 := by
  refine le_antisymm ?_ ?_
  · exact (phaseSpectralRadius_le_l2_opNorm scalarBoundaryMatrix).trans_eq
      l2_opNorm_scalarBoundaryMatrix
  · simpa using le_phaseSpectralRadius_of_mem_spectrum
      two_mem_spectrum_unitPhaseDiag_scalarBoundaryMatrix

/-- The diagonal-scaling Euclidean operator norm of `scalarBoundaryMatrix` equals $2$ (attained at
the unit diagonal scaling $d = (1, 1)$). -/
@[simp, grind =]
theorem diagScaledL2OpNorm_scalarBoundaryMatrix :
    diagScaledL2OpNorm scalarBoundaryMatrix = 2 := by
  refine le_antisymm ?_ ?_
  · exact (diagScaledL2OpNorm_le_l2_opNorm scalarBoundaryMatrix).trans_eq
      l2_opNorm_scalarBoundaryMatrix
  · exact phaseSpectralRadius_scalarBoundaryMatrix.symm.le.trans
      (phaseSpectralRadius_le_diagScaledL2OpNorm scalarBoundaryMatrix)

/-- Strict inequality $1 < \bar{\rho}(\mathbf{K})$ for `scalarBoundaryMatrix`, confirming lack of
robustness against small transport-delay perturbations. -/
theorem one_lt_phaseSpectralRadius_scalarBoundaryMatrix :
    1 < phaseSpectralRadius scalarBoundaryMatrix := by
  rw [phaseSpectralRadius_scalarBoundaryMatrix]; norm_num

/-- The Silkowski phase spectral radius of `scalarBoundaryMatrix` is $2$, and in particular is not
equal to $\sqrt{2}$. -/
theorem phaseSpectralRadius_scalarBoundaryMatrix_ne_sqrt_two :
    phaseSpectralRadius scalarBoundaryMatrix ≠ Real.sqrt 2 := by
  rw [phaseSpectralRadius_scalarBoundaryMatrix]
  intro h
  have hsq : (2 : ℝ) ^ 2 = Real.sqrt 2 ^ 2 := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq

end TwoByTwoScalarComparison

end Papers.arxiv_2212_04879
