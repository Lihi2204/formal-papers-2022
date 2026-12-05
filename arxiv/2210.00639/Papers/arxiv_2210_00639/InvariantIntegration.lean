module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Bavaud, "Exact first moments of
   the RV coefficient by invariant orthogonal integration", arXiv:2210.00639,
   https://arxiv.org/abs/2210.00639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Monotone.Monovary
import TauCeti.Analysis.Convex.DoublyStochasticMatrix
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Invariant Orthogonal Integration, Spectral Moments, and Givens Invariance

This module formalizes the invariant orthogonal integration framework for the CV and RV
coefficients of two weighted Euclidean configurations sharing the same object weights, together with
Givens-rotation invariance identities for orthogonal monomial integrals and spectral moments,
proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2210_00639.cvCoeff`, `Papers.arxiv_2210_00639.overlapMatrix`,
  `Papers.arxiv_2210_00639.cvCoeff_eq_sum_overlap`,
  `Papers.arxiv_2210_00639.joint_orthogonality`,
  `Papers.arxiv_2210_00639.overlapMatrix_sum_left`,
  `Papers.arxiv_2210_00639.overlapMatrix_sum_right`,
  `Papers.arxiv_2210_00639.sum_mul_rev_le_of_doublyStochastic`,
  `Papers.arxiv_2210_00639.le_sum_mul_of_doublyStochastic`,
  `Papers.arxiv_2210_00639.sum_mul_rev_le_cvCoeff`,
  `Papers.arxiv_2210_00639.cvCoeff_le_sum_mul`: CV coefficient, joint orthogonality, doubly
  stochastic overlap matrix, and crude rearrangement bounds.
- `Papers.arxiv_2210_00639.overlapMatrixRot`, `Papers.arxiv_2210_00639.cvCoeffRot`,
  `Papers.arxiv_2210_00639.cvCoeffRot_eq_sum`, `Papers.arxiv_2210_00639.cvCoeffRot_eq_trace`,
  `Papers.arxiv_2210_00639.cvMoment`, `Papers.arxiv_2210_00639.cvMGF`,
  `Papers.arxiv_2210_00639.cvMGF_eq_trace`: invariant orthogonal integration over the orthogonal
  group, moments, and moment generating function.
- `Papers.arxiv_2210_00639.orthHaarIntegral`,
  `Papers.arxiv_2210_00639.cvMoment_eq_sum_orthHaarIntegral`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_symm`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_comp_perm`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_perm_left`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_perm_right`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_eq_zero_of_odd_count`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_four_same_eq`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_four_same_pair`,
  `Papers.arxiv_2210_00639.orthHaarIntegral_four_same_all`: orthogonal monomial integrals,
  multi-index moment expansion, parity/permutation symmetries, and Givens-rotation invariance.
- `Papers.arxiv_2210_00639.spectralMoment`,
  `Papers.arxiv_2210_00639.centeredSpectralMoment`,
  `Papers.arxiv_2210_00639.centeredSpectralMoment_one`,
  `Papers.arxiv_2210_00639.centeredSpectralMoment_two`,
  `Papers.arxiv_2210_00639.centeredSpectralMoment_three`,
  `Papers.arxiv_2210_00639.centeredSpectralMoment_four`,
  `Papers.arxiv_2210_00639.spectralMoment_eq_trace_pow`: spectral moments, centered spectral
  moments, and normalized kernel traces.

## Source correspondence

- `ArXivVersionFirstRvMomentsFB.tex`:
  - Section 3.1 (, lines 249 and 269--275, Eq. (10) / ):
    `cvCoeff`, `spectralMoment`, `centeredSpectralMoment`, `centeredSpectralMoment_one` through
    `centeredSpectralMoment_four`, `spectralMoment_eq_trace_pow`.
  - Section 3.2 (, lines 321--395, Eqs. (17)--(24) /  through
    ): `overlapMatrix`, `cvCoeff_eq_sum_overlap`, `joint_orthogonality`,
    `overlapMatrix_nonneg`, `overlapMatrix_sum_left`, `overlapMatrix_sum_right`,
    `sum_mul_rev_le_of_doublyStochastic`, `le_sum_mul_of_doublyStochastic`,
    `sum_mul_rev_le_cvCoeff`, `cvCoeff_le_sum_mul`, `overlapMatrixRot`, `overlapMatrixRot_apply`,
    `cvCoeffRot`, `cvCoeffRot_eq_sum`, `cvCoeffRot_eq_trace`, `integrable_cvCoeffRot_pow`,
    `integrable_exp_cvCoeffRot`, `cvMoment`, `cvMGF`, `cvMGF_eq_trace`, `orthHaarIntegral`,
    `cvMoment_eq_sum_orthHaarIntegral`.
  - Section 3.3 (, lines 402--433) & Appendix (,
    lines 825--848): `orthHaarIntegral_symm`, `orthHaarIntegral_comp_perm`,
    `orthHaarIntegral_perm_left`, `orthHaarIntegral_perm_right`,
    `orthHaarIntegral_eq_zero_of_odd_count`, and Lemma 1 (, Eqs. (25a)--(25c)
    / , , ): `orthHaarIntegral_four_same_eq`,
    `orthHaarIntegral_four_same_pair`, `orthHaarIntegral_four_same_all`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix

namespace Papers.arxiv_2210_00639

/-! ### 1. CV Coefficient, Joint Orthogonality, and Doubly Stochastic Overlap Matrix -/

section OverlapAndRearrangement

/-- The CV coefficient $\mathrm{CV} = \mathrm{Tr}(\mathbf{K}_X \mathbf{K}_Y)$ of two square
matrices. -/
def cvCoeff {n : ℕ} (KX KY : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (KX * KY)

/-- Definitional unfolding of `cvCoeff`. -/
theorem cvCoeff_def {n : ℕ} (KX KY : Matrix (Fin n) (Fin n) ℝ) :
    cvCoeff KX KY = Matrix.trace (KX * KY) := rfl

/-- The $m \times m$ overlap matrix $P_{\alpha\beta} = (\sum_i U_{i\alpha} V_{i\beta})^2$
between two reduced frames $\mathbf{U}, \mathbf{V} \in \mathbb{R}^{n \times m}$. -/
def overlapMatrix {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun α β ↦ (∑ i : Fin n, U i α * V i β) ^ 2

/-- Definitional unfolding of `overlapMatrix`. -/
theorem overlapMatrix_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) :
    overlapMatrix U V = Matrix.of fun α β ↦ (∑ i : Fin n, U i α * V i β) ^ 2 := rfl

/-- Entrywise evaluation of `overlapMatrix`. -/
@[simp, grind =]
theorem overlapMatrix_apply {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (α β : Fin m) :
    overlapMatrix U V α β = (∑ i : Fin n, U i α * V i β) ^ 2 := rfl

/-- Expansion of the CV coefficient in terms of eigenvalues and the overlap matrix. -/
theorem cvCoeff_eq_sum_overlap {n m : ℕ} {KX KY : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin m) ℝ} {lam μ : Fin m → ℝ}
    (hKX : KX = U * Matrix.diagonal lam * Uᵀ) (hKY : KY = V * Matrix.diagonal μ * Vᵀ) :
    cvCoeff KX KY = ∑ α, ∑ β, lam α * μ β * overlapMatrix U V α β := by
  rw [cvCoeff_def, hKX, hKY]
  have htr : Matrix.trace (U * Matrix.diagonal lam * Uᵀ * (V * Matrix.diagonal μ * Vᵀ)) =
      Matrix.trace (Matrix.diagonal lam * (Uᵀ * V) * Matrix.diagonal μ * (Vᵀ * U)) := by
    rw [show U * Matrix.diagonal lam * Uᵀ * (V * Matrix.diagonal μ * Vᵀ) =
        U * (Matrix.diagonal lam * (Uᵀ * V) * Matrix.diagonal μ * Vᵀ) by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, overlapMatrix_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hsym : (∑ i : Fin n, V i β * U i α) = ∑ i : Fin n, U i α * V i β :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsym]
  ring

/-- Joint orthogonality $\mathbf{V}^\top \mathbf{U} \mathbf{U}^\top \mathbf{V} = \mathbf{I}_m$
for two reduced frames sharing the same weight-square-root vector. -/
theorem joint_orthogonality {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ} {s : Fin n → ℝ}
    (hU : U * Uᵀ = 1 - Matrix.vecMulVec s s) (hV : Vᵀ * V = 1) (hVs : Vᵀ *ᵥ s = 0) :
    Vᵀ * U * Uᵀ * V = 1 := by
  have hkill : Vᵀ * Matrix.vecMulVec s s = 0 := by
    ext α j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hrow : (∑ x : Fin n, Vᵀ α x * (s x * s j)) = (∑ x : Fin n, Vᵀ α x * s x) * s j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    have hα : (∑ x : Fin n, Vᵀ α x * s x) = 0 := by
      simpa [mulVec, dotProduct] using congrFun hVs α
    rw [hrow, hα, zero_mul]
  calc Vᵀ * U * Uᵀ * V
      = Vᵀ * ((U * Uᵀ) * V) := by simp only [Matrix.mul_assoc]
    _ = Vᵀ * ((1 - Matrix.vecMulVec s s) * V) := by rw [hU]
    _ = Vᵀ * (V - Matrix.vecMulVec s s * V) := by rw [Matrix.sub_mul, Matrix.one_mul]
    _ = Vᵀ * V - (Vᵀ * Matrix.vecMulVec s s) * V := by rw [Matrix.mul_sub, Matrix.mul_assoc]
    _ = 1 := by rw [hkill, Matrix.zero_mul, sub_zero, hV]

/-- Every entry of the overlap matrix is nonnegative. -/
theorem overlapMatrix_nonneg {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (α β : Fin m) :
    0 ≤ overlapMatrix U V α β :=
  sq_nonneg _

/-- Each column sum of the overlap matrix equals `1` under joint orthogonality. -/
theorem overlapMatrix_sum_left {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ} {s : Fin n → ℝ}
    (hU : U * Uᵀ = 1 - Matrix.vecMulVec s s) (hV : Vᵀ * V = 1) (hVs : Vᵀ *ᵥ s = 0)
    (β : Fin m) :
    ∑ α, overlapMatrix U V α β = 1 := by
  have hjoint := congrFun (congrFun (joint_orthogonality hU hV hVs) β) β
  simp only [Matrix.one_apply, ↓reduceIte] at hjoint
  rw [← hjoint]
  have hsplit : Vᵀ * U * Uᵀ * V = (Vᵀ * U) * (Uᵀ * V) := by simp only [Matrix.mul_assoc]
  rw [hsplit, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, overlapMatrix_apply]
  have h1 : (∑ i : Fin n, V i β * U i α) = ∑ i : Fin n, U i α * V i β :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1, sq]

/-- Each row sum of the overlap matrix equals `1` under joint orthogonality. -/
theorem overlapMatrix_sum_right {n m : ℕ} {U V : Matrix (Fin n) (Fin m) ℝ} {s : Fin n → ℝ}
    (hV : V * Vᵀ = 1 - Matrix.vecMulVec s s) (hU : Uᵀ * U = 1) (hUs : Uᵀ *ᵥ s = 0)
    (α : Fin m) :
    ∑ β, overlapMatrix U V α β = 1 := by
  have hleft := overlapMatrix_sum_left hV hU hUs α
  rw [← hleft]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [overlapMatrix_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Upper rearrangement bound for a doubly stochastic matrix pairing two antitone sequences. -/
theorem le_sum_mul_of_doublyStochastic {m : ℕ} {lam μ : Fin m → ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} (hlam : Antitone lam) (hμ : Antitone μ)
    (hP0 : ∀ α β, 0 ≤ P α β) (hPcol : ∀ β, ∑ α, P α β = 1)
    (hProw : ∀ α, ∑ β, P α β = 1) :
    ∑ α, ∑ β, lam α * μ β * P α β ≤ ∑ α : Fin m, lam α * μ α := by
  have hmono : Monovary lam μ :=
    fun i j hij ↦ hlam (le_of_lt (not_le.1 fun hle ↦ hij.not_ge (hμ hle)))
  have hP : P ∈ doublyStochastic ℝ (Fin m) :=
    mem_doublyStochastic_iff_sum.2 ⟨hP0, hProw, hPcol⟩
  have hineq := hmono.dotProduct_mulVec_le_of_mem_doublyStochastic hP
  simp only [dotProduct, mulVec] at hineq
  calc ∑ α, ∑ β, lam α * μ β * P α β
      = ∑ α, lam α * ∑ β, P α β * μ β := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        ring
    _ ≤ ∑ α : Fin m, lam α * μ α := hineq

/-- Lower rearrangement bound for a doubly stochastic matrix pairing two antitone sequences. -/
theorem sum_mul_rev_le_of_doublyStochastic {m : ℕ} {lam μ : Fin m → ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} (hlam : Antitone lam) (hμ : Antitone μ)
    (hP0 : ∀ α β, 0 ≤ P α β) (hPcol : ∀ β, ∑ α, P α β = 1)
    (hProw : ∀ α, ∑ β, P α β = 1) :
    ∑ α : Fin m, lam α * μ α.rev ≤ ∑ α, ∑ β, lam α * μ β * P α β := by
  let μ' : Fin m → ℝ := fun β ↦ -μ β.rev
  let P' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun α β ↦ P α β.rev
  have hμ' : Antitone μ' := fun i j hij ↦ neg_le_neg (hμ (Fin.rev_le_rev.2 hij))
  have hP'0 : ∀ α β, 0 ≤ P' α β := fun α β ↦ hP0 α β.rev
  have hP'col : ∀ β, ∑ α, P' α β = 1 := fun β ↦ hPcol β.rev
  have hP'row : ∀ α, ∑ β, P' α β = 1 := by
    intro α
    simp only [P', Matrix.of_apply]
    rw [← hProw α]
    exact Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ fun _ ↦ rfl
  have hup := le_sum_mul_of_doublyStochastic hlam hμ' hP'0 hP'col hP'row
  have hleft : (∑ α, ∑ β, lam α * μ' β * P' α β) = -∑ α, ∑ β, lam α * μ β * P α β := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    have hrev : (∑ β : Fin m, -(lam α * μ β.rev * P α β.rev)) =
        ∑ β : Fin m, -(lam α * μ β * P α β) :=
      Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ fun _ ↦ rfl
    rw [← hrev]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [μ', P', Matrix.of_apply]
    ring
  have hright : (∑ α : Fin m, lam α * μ' α) = -∑ α : Fin m, lam α * μ α.rev := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [μ']
    ring
  linarith

/-- Lower rearrangement bound on the CV coefficient of two standard kernels with decreasingly
ordered eigenvalues. -/
theorem sum_mul_rev_le_cvCoeff {n m : ℕ} {KX KY : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin m) ℝ} {lam μ : Fin m → ℝ} {s : Fin n → ℝ}
    (hKX : KX = U * Matrix.diagonal lam * Uᵀ) (hKY : KY = V * Matrix.diagonal μ * Vᵀ)
    (hU : U * Uᵀ = 1 - Matrix.vecMulVec s s) (hU' : Uᵀ * U = 1) (hUs : Uᵀ *ᵥ s = 0)
    (hV : V * Vᵀ = 1 - Matrix.vecMulVec s s) (hV' : Vᵀ * V = 1) (hVs : Vᵀ *ᵥ s = 0)
    (hlam : Antitone lam) (hμ : Antitone μ) :
    ∑ α : Fin m, lam α * μ α.rev ≤ cvCoeff KX KY := by
  rw [cvCoeff_eq_sum_overlap hKX hKY]
  exact sum_mul_rev_le_of_doublyStochastic hlam hμ (overlapMatrix_nonneg U V)
    (overlapMatrix_sum_left hU hV' hVs) (overlapMatrix_sum_right hV hU' hUs)

/-- Upper rearrangement bound on the CV coefficient of two standard kernels with decreasingly
ordered eigenvalues. -/
theorem cvCoeff_le_sum_mul {n m : ℕ} {KX KY : Matrix (Fin n) (Fin n) ℝ}
    {U V : Matrix (Fin n) (Fin m) ℝ} {lam μ : Fin m → ℝ} {s : Fin n → ℝ}
    (hKX : KX = U * Matrix.diagonal lam * Uᵀ) (hKY : KY = V * Matrix.diagonal μ * Vᵀ)
    (hU : U * Uᵀ = 1 - Matrix.vecMulVec s s) (hU' : Uᵀ * U = 1) (hUs : Uᵀ *ᵥ s = 0)
    (hV : V * Vᵀ = 1 - Matrix.vecMulVec s s) (hV' : Vᵀ * V = 1) (hVs : Vᵀ *ᵥ s = 0)
    (hlam : Antitone lam) (hμ : Antitone μ) :
    cvCoeff KX KY ≤ ∑ α : Fin m, lam α * μ α := by
  rw [cvCoeff_eq_sum_overlap hKX hKY]
  exact le_sum_mul_of_doublyStochastic hlam hμ (overlapMatrix_nonneg U V)
    (overlapMatrix_sum_left hU hV' hVs) (overlapMatrix_sum_right hV hU' hUs)

end OverlapAndRearrangement

/-! ### 2. Invariant Orthogonal Integration, Moments, and Moment Generating Function -/

section InvariantOrthogonalIntegration

/-- Overlap matrix after right-multiplying the first reduced frame by an orthogonal matrix `T`. -/
def overlapMatrixRot {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (T : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  overlapMatrix (U * T.1) V

/-- Definitional unfolding of `overlapMatrixRot`. -/
theorem overlapMatrixRot_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (T : Matrix.orthogonalGroup (Fin m) ℝ) :
    overlapMatrixRot U V T = overlapMatrix (U * T.1) V := rfl

/-- Entrywise expansion of `overlapMatrixRot`. -/
@[simp, grind =]
theorem overlapMatrixRot_apply {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (T : Matrix.orthogonalGroup (Fin m) ℝ) (α β : Fin m) :
    overlapMatrixRot U V T α β =
      ∑ a, ∑ b, T.1 a α * T.1 b α * ∑ i, ∑ j, U i a * U j b * V i β * V j β := by
  simp only [overlapMatrixRot_def, overlapMatrix_apply, Matrix.mul_apply]
  have hswap : (∑ i : Fin n, (∑ a : Fin m, U i a * T.1 a α) * V i β) =
      ∑ a : Fin m, T.1 a α * ∑ i : Fin n, U i a * V i β := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hswap, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [show (T.1 a α * ∑ i : Fin n, U i a * V i β) * (T.1 b α * ∑ j : Fin n, U j b * V j β) =
      T.1 a α * T.1 b α * ((∑ i : Fin n, U i a * V i β) * (∑ j : Fin n, U j b * V j β)) by ring]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Rotated CV coefficient under an orthogonal transformation `T` of the non-trivial eigenspace. -/
def cvCoeffRot {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ)
    (T : Matrix.orthogonalGroup (Fin m) ℝ) : ℝ :=
  Matrix.trace (U * T.1 * Matrix.diagonal lam * T.1ᵀ * Uᵀ * V * Matrix.diagonal μ * Vᵀ)

/-- Definitional unfolding of `cvCoeffRot`. -/
theorem cvCoeffRot_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ)
    (T : Matrix.orthogonalGroup (Fin m) ℝ) :
    cvCoeffRot U V lam μ T =
      Matrix.trace (U * T.1 * Matrix.diagonal lam * T.1ᵀ * Uᵀ * V * Matrix.diagonal μ * Vᵀ) :=
  rfl

/-- Expansion of the rotated CV coefficient via `overlapMatrixRot`. -/
theorem cvCoeffRot_eq_sum {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ)
    (T : Matrix.orthogonalGroup (Fin m) ℝ) :
    cvCoeffRot U V lam μ T = ∑ α, ∑ β, lam α * μ β * overlapMatrixRot U V T α β := by
  have h1 : cvCoeffRot U V lam μ T =
      cvCoeff ((U * T.1) * Matrix.diagonal lam * (U * T.1)ᵀ) (V * Matrix.diagonal μ * Vᵀ) := by
    rw [cvCoeffRot_def, cvCoeff_def, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [h1]
  exact cvCoeff_eq_sum_overlap rfl rfl

/-- Cyclic trace form of the rotated CV coefficient. -/
theorem cvCoeffRot_eq_trace {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ)
    (T : Matrix.orthogonalGroup (Fin m) ℝ) :
    cvCoeffRot U V lam μ T =
      Matrix.trace (T.1 * Matrix.diagonal lam * T.1ᵀ * (Uᵀ * V * Matrix.diagonal μ * Vᵀ * U)) :=
  by
  rw [cvCoeffRot_def]
  rw [show U * T.1 * Matrix.diagonal lam * T.1ᵀ * Uᵀ * V * Matrix.diagonal μ * Vᵀ =
      U * (T.1 * Matrix.diagonal lam * T.1ᵀ * (Uᵀ * V * Matrix.diagonal μ * Vᵀ)) by
    simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc (T.1 * Matrix.diagonal lam * T.1ᵀ)]

/-- Continuity of `T ↦ cvCoeffRot U V lam μ T` on the orthogonal group. -/
@[continuity, fun_prop]
theorem continuous_cvCoeffRot {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ) :
    Continuous (cvCoeffRot U V lam μ) := by
  change Continuous fun T ↦ cvCoeffRot U V lam μ T
  simp_rw [cvCoeffRot_eq_sum, overlapMatrixRot_apply]
  refine continuous_finsetSum _ fun α _ ↦ continuous_finsetSum _ fun β _ ↦
    continuous_const.mul (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      Continuous.mul ?_ continuous_const)
  have ha : Continuous fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦ T.1 a α :=
    (continuous_apply α).comp ((continuous_apply a).comp continuous_subtype_val)
  have hb : Continuous fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦ T.1 b α :=
    (continuous_apply α).comp ((continuous_apply b).comp continuous_subtype_val)
  exact ha.mul hb

/-- Integrability of powers of `cvCoeffRot` under the normalized Haar probability measure. -/
theorem integrable_cvCoeffRot_pow {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (q : ℕ) :
    MeasureTheory.Integrable (fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦
      cvCoeffRot U V lam μ T ^ q) (MeasureTheory.orthogonalHaarProbMeasure m) :=
  ((continuous_cvCoeffRot U V lam μ).pow q).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Integrability of `T ↦ Real.exp (t * cvCoeffRot U V lam μ T)` under the normalized Haar
probability measure. -/
theorem integrable_exp_cvCoeffRot {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (t : ℝ) :
    MeasureTheory.Integrable (fun T : Matrix.orthogonalGroup (Fin m) ℝ ↦
      Real.exp (t * cvCoeffRot U V lam μ T)) (MeasureTheory.orthogonalHaarProbMeasure m) :=
  (Real.continuous_exp.comp
    (continuous_const.mul (continuous_cvCoeffRot U V lam μ))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The `q`-th moment of the rotated CV coefficient under invariant orthogonal integration. -/
noncomputable def cvMoment {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ)
    (q : ℕ) : ℝ :=
  ∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
    cvCoeffRot U V lam μ T ^ q ∂MeasureTheory.orthogonalHaarProbMeasure m

/-- Definitional unfolding of `cvMoment`. -/
theorem cvMoment_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ) (q : ℕ) :
    cvMoment U V lam μ q =
      ∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
        cvCoeffRot U V lam μ T ^ q ∂MeasureTheory.orthogonalHaarProbMeasure m := rfl

/-- The moment generating function of the rotated CV coefficient under invariant orthogonal
integration. -/
noncomputable def cvMGF {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ)
    (t : ℝ) : ℝ :=
  ∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
    Real.exp (t * cvCoeffRot U V lam μ T) ∂MeasureTheory.orthogonalHaarProbMeasure m

/-- Definitional unfolding of `cvMGF`. -/
theorem cvMGF_def {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ) (t : ℝ) :
    cvMGF U V lam μ t =
      ∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
        Real.exp (t * cvCoeffRot U V lam μ T) ∂MeasureTheory.orthogonalHaarProbMeasure m := rfl

/-- Cyclic trace form of the moment generating function `cvMGF`. -/
theorem cvMGF_eq_trace {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ) (lam μ : Fin m → ℝ)
    (t : ℝ) :
    cvMGF U V lam μ t =
      ∫ T : Matrix.orthogonalGroup (Fin m) ℝ,
        Real.exp (t * Matrix.trace
          (T.1 * Matrix.diagonal lam * T.1ᵀ * (Uᵀ * V * Matrix.diagonal μ * Vᵀ * U)))
        ∂MeasureTheory.orthogonalHaarProbMeasure m := by
  rw [cvMGF_def]
  simp_rw [cvCoeffRot_eq_trace]

end InvariantOrthogonalIntegration

/-! ### 3. Orthogonal Monomial Integrals and Givens-Rotation Invariance -/

section OrthogonalCoefficients

/-- Orthogonal monomial integral
$\mathcal{I}_{\mathbf{a}}^{\bm{\omega}} = \int_{\mathbb{O}_d} \prod_{r=1}^k T_{a_r \omega_r}\,
d\mu(T)$ with respect to the normalized Haar probability measure on $\mathbb{O}_d$. -/
noncomputable def orthHaarIntegral (d k : ℕ) (a ω : Fin k → Fin d) : ℝ :=
  ∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
    ∏ r : Fin k, (T : Matrix (Fin d) (Fin d) ℝ) (a r) (ω r)
      ∂MeasureTheory.orthogonalHaarProbMeasure d

/-- Definitional unfolding of `orthHaarIntegral`. -/
theorem orthHaarIntegral_def (d k : ℕ) (a ω : Fin k → Fin d) :
    orthHaarIntegral d k a ω =
      ∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
        ∏ r : Fin k, (T : Matrix (Fin d) (Fin d) ℝ) (a r) (ω r)
          ∂MeasureTheory.orthogonalHaarProbMeasure d := rfl

private lemma continuous_orthHaarProd (d k : ℕ) (a ω : Fin k → Fin d) :
    Continuous fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦
      ∏ r : Fin k, (T : Matrix (Fin d) (Fin d) ℝ) (a r) (ω r) :=
  continuous_finsetProd _ fun r _ ↦
    (continuous_apply (ω r)).comp ((continuous_apply (a r)).comp continuous_subtype_val)

private lemma integrable_orthHaarProd (d k : ℕ) (a ω : Fin k → Fin d) :
    MeasureTheory.Integrable
      (fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦
        ∏ r : Fin k, (T : Matrix (Fin d) (Fin d) ℝ) (a r) (ω r))
      (MeasureTheory.orthogonalHaarProbMeasure d) :=
  (continuous_orthHaarProd d k a ω).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private def pairFinEquiv (q : ℕ) : Fin q × Fin 2 ≃ Fin (2 * q) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun r := (⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨r.1 % 2, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by ext <;> simp <;> omega
  right_inv r := by ext; simp; omega

@[simps]
private def fin2ProdEquiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := rfl

/-- Multi-index expansion of the `q`-th rotated CV moment in terms of orthogonal monomial
integrals. -/
theorem cvMoment_eq_sum_orthHaarIntegral {n m : ℕ} (U V : Matrix (Fin n) (Fin m) ℝ)
    (lam μ : Fin m → ℝ) (q : ℕ) :
    cvMoment U V lam μ q =
      ∑ α : Fin q → Fin m, ∑ β : Fin q → Fin m,
        (∏ s : Fin q, lam (α s)) * (∏ s : Fin q, μ (β s)) *
        ∑ i : Fin (2 * q) → Fin n,
          (∏ r : Fin (2 * q), V (i r) (β ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)) *
          ∑ a : Fin (2 * q) → Fin m,
            orthHaarIntegral m (2 * q) a
              (fun r ↦ α ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩) *
            (∏ r : Fin (2 * q), U (i r) (a r)) := by
  have hsingle : ∀ T : Matrix.orthogonalGroup (Fin m) ℝ,
      cvCoeffRot U V lam μ T =
        ∑ α : Fin m, ∑ β : Fin m, ∑ i : Fin 2 → Fin n, ∑ a : Fin 2 → Fin m,
          (lam α * μ β) * (∏ r : Fin 2, V (i r) β) *
            (∏ r : Fin 2, T.1 (a r) α) * (∏ r : Fin 2, U (i r) (a r)) := by
    intro T
    rw [cvCoeffRot_eq_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [overlapMatrixRot_apply, Finset.mul_sum]
    have hi : (∑ i : Fin 2 → Fin n, ∑ a : Fin 2 → Fin m,
        (lam α * μ β) * (∏ r : Fin 2, V (i r) β) *
          (∏ r : Fin 2, T.1 (a r) α) * (∏ r : Fin 2, U (i r) (a r))) =
        ∑ a : Fin m, lam α * μ β * ∑ b : Fin m, T.1 a α * T.1 b α *
          ∑ i : Fin n, ∑ j : Fin n, U i a * U j b * V i β * V j β := by
      rw [Finset.sum_comm]
      have ha2 : (∑ a : Fin 2 → Fin m, ∑ i : Fin 2 → Fin n,
          (lam α * μ β) * (∏ r : Fin 2, V (i r) β) *
            (∏ r : Fin 2, T.1 (a r) α) * (∏ r : Fin 2, U (i r) (a r))) =
          ∑ p : Fin m × Fin m, ∑ i : Fin 2 → Fin n,
            (lam α * μ β) * (∏ r : Fin 2, V (i r) β) *
              (T.1 p.1 α * T.1 p.2 α) * (U (i 0) p.1 * U (i 1) p.2) := by
        refine (Fintype.sum_equiv (fin2ProdEquiv (Fin m)).symm _ _ fun p ↦ ?_).symm
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Fin.prod_univ_two]
      rw [ha2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hi2 : (∑ i : Fin 2 → Fin n,
          (lam α * μ β) * (∏ r : Fin 2, V (i r) β) *
            (T.1 a α * T.1 b α) * (U (i 0) a * U (i 1) b)) =
          ∑ p : Fin n × Fin n,
            (lam α * μ β) * (V p.1 β * V p.2 β) *
              (T.1 a α * T.1 b α) * (U p.1 a * U p.2 b) := by
        refine (Fintype.sum_equiv (fin2ProdEquiv (Fin n)).symm _ _ fun p ↦ ?_).symm
        simp [Fin.prod_univ_two]
      rw [hi2, Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    exact hi.symm
  have hpow : ∀ T : Matrix.orthogonalGroup (Fin m) ℝ,
      cvCoeffRot U V lam μ T ^ q =
        ∑ α : Fin q → Fin m, ∑ β : Fin q → Fin m,
          (∏ s : Fin q, lam (α s)) * (∏ s : Fin q, μ (β s)) *
          ∑ i : Fin (2 * q) → Fin n,
            (∏ r : Fin (2 * q), V (i r) (β ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)) *
            ∑ a : Fin (2 * q) → Fin m,
              (∏ r : Fin (2 * q), T.1 (a r) (α ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)) *
              (∏ r : Fin (2 * q), U (i r) (a r)) := by
    intro T
    rw [hsingle T, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    have hsplit_i : (∑ x : Fin q → (Fin 2 → Fin n), ∏ s : Fin q, ∑ a : Fin 2 → Fin m,
        (lam (α s) * μ (β s)) * (∏ r : Fin 2, V (x s r) (β s)) *
          (∏ r : Fin 2, T.1 (a r) (α s)) * (∏ r : Fin 2, U (x s r) (a r))) =
        ∑ x : Fin q → (Fin 2 → Fin n), ∑ y : Fin q → (Fin 2 → Fin m),
          (∏ s : Fin q, lam (α s)) * (∏ s : Fin q, μ (β s)) *
          (∏ s : Fin q, ∏ r : Fin 2, V (x s r) (β s)) *
          (∏ s : Fin q, ∏ r : Fin 2, T.1 (y s r) (α s)) *
          (∏ s : Fin q, ∏ r : Fin 2, U (x s r) (y s r)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Finset.prod_mul_distrib]
    rw [hsplit_i]
    let eI : (Fin q → Fin 2 → Fin n) ≃ (Fin (2 * q) → Fin n) :=
      (Equiv.curry (Fin q) (Fin 2) (Fin n)).symm.trans
        (Equiv.piCongrLeft (fun _ ↦ Fin n) (pairFinEquiv q))
    let eA : (Fin q → Fin 2 → Fin m) ≃ (Fin (2 * q) → Fin m) :=
      (Equiv.curry (Fin q) (Fin 2) (Fin m)).symm.trans
        (Equiv.piCongrLeft (fun _ ↦ Fin m) (pairFinEquiv q))
    have heI : ∀ x (s : Fin q) (r : Fin 2), eI x (pairFinEquiv q (s, r)) = x s r := by
      intro x s r
      dsimp only [eI]
      simp
    have heA : ∀ y (s : Fin q) (r : Fin 2), eA y (pairFinEquiv q (s, r)) = y s r := by
      intro y s r
      dsimp only [eA]
      simp
    have hreindex : (∑ x : Fin q → (Fin 2 → Fin n), ∑ y : Fin q → (Fin 2 → Fin m),
        (∏ s : Fin q, lam (α s)) * (∏ s : Fin q, μ (β s)) *
        (∏ s : Fin q, ∏ r : Fin 2, V (x s r) (β s)) *
        (∏ s : Fin q, ∏ r : Fin 2, T.1 (y s r) (α s)) *
        (∏ s : Fin q, ∏ r : Fin 2, U (x s r) (y s r))) =
        ∑ i : Fin (2 * q) → Fin n, ∑ a : Fin (2 * q) → Fin m,
          ((∏ s : Fin q, lam (α s)) * (∏ s : Fin q, μ (β s))) *
          ((∏ r : Fin (2 * q), V (i r) (β ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)) *
          ((∏ r : Fin (2 * q), T.1 (a r) (α ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)) *
          (∏ r : Fin (2 * q), U (i r) (a r)))) := by
      refine Fintype.sum_equiv eI _ _ fun x ↦ Fintype.sum_equiv eA _ _ fun y ↦ ?_
      have hVprod : (∏ s : Fin q, ∏ r : Fin 2, V (x s r) (β s)) =
          ∏ r : Fin (2 * q), V (eI x r) (β ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩) := by
        rw [← Fintype.prod_prod_type']
        refine Fintype.prod_equiv (pairFinEquiv q) _ _ fun ⟨s, r⟩ ↦ ?_
        rw [heI]
        have hdiv : ((pairFinEquiv q (s, r)).1) / 2 = s.1 := by
          simp only [pairFinEquiv, Equiv.coe_fn_mk]
          omega
        simp only [hdiv, Fin.eta]
      have hTprod : (∏ s : Fin q, ∏ r : Fin 2, T.1 (y s r) (α s)) =
          ∏ r : Fin (2 * q), T.1 (eA y r) (α ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩) := by
        rw [← Fintype.prod_prod_type']
        refine Fintype.prod_equiv (pairFinEquiv q) _ _ fun ⟨s, r⟩ ↦ ?_
        rw [heA]
        have hdiv : ((pairFinEquiv q (s, r)).1) / 2 = s.1 := by
          simp only [pairFinEquiv, Equiv.coe_fn_mk]
          omega
        simp only [hdiv, Fin.eta]
      have hUprod : (∏ s : Fin q, ∏ r : Fin 2, U (x s r) (y s r)) =
          ∏ r : Fin (2 * q), U (eI x r) (eA y r) := by
        rw [← Fintype.prod_prod_type']
        refine Fintype.prod_equiv (pairFinEquiv q) _ _ fun ⟨s, r⟩ ↦ ?_
        rw [heI, heA]
      rw [hVprod, hTprod, hUprod]
      ring
    rw [hreindex]
    symm
    simp only [Finset.mul_sum]
  rw [cvMoment_def]
  simp_rw [hpow]
  rw [MeasureTheory.integral_finsetSum _ fun α _ ↦ ?_]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun β _ ↦ ?_]
    · refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ ?_]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MeasureTheory.integral_const_mul]
        congr 1
        rw [MeasureTheory.integral_finsetSum _ fun a _ ↦ ?_]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [MeasureTheory.integral_mul_const, orthHaarIntegral_def]
        · exact (integrable_orthHaarProd m (2 * q) a
            (fun r ↦ α ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)).mul_const _
      · exact MeasureTheory.Integrable.const_mul
          (MeasureTheory.integrable_finsetSum _ fun a _ ↦
            (integrable_orthHaarProd m (2 * q) a
              (fun r ↦ α ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)).mul_const _) _
    · refine MeasureTheory.Integrable.const_mul
        (MeasureTheory.integrable_finsetSum _ fun i _ ↦
          MeasureTheory.Integrable.const_mul
            (MeasureTheory.integrable_finsetSum _ fun a _ ↦
              (integrable_orthHaarProd m (2 * q) a
                (fun r ↦ α ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)).mul_const _) _) _
  · refine MeasureTheory.integrable_finsetSum _ fun β _ ↦
      MeasureTheory.Integrable.const_mul
        (MeasureTheory.integrable_finsetSum _ fun i _ ↦
          MeasureTheory.Integrable.const_mul
            (MeasureTheory.integrable_finsetSum _ fun a _ ↦
              (integrable_orthHaarProd m (2 * q) a
                (fun r ↦ α ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)).mul_const _) _) _

/-- Index-row swap symmetry
$\mathcal{I}_{\mathbf{a}}^{\bm{\omega}} = \mathcal{I}_{\bm{\omega}}^{\mathbf{a}}$
of orthogonal monomial integrals. -/
theorem orthHaarIntegral_symm {d k : ℕ} (a ω : Fin k → Fin d) :
    orthHaarIntegral d k a ω = orthHaarIntegral d k ω a := by
  rw [orthHaarIntegral_def, orthHaarIntegral_def]
  have hinv : (∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
      ∏ r : Fin k, (T⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ).1 (a r) (ω r)
        ∂MeasureTheory.orthogonalHaarProbMeasure d) =
      ∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
        ∏ r : Fin k, T.1 (a r) (ω r) ∂MeasureTheory.orthogonalHaarProbMeasure d :=
    MeasureTheory.integral_inv_eq_self
      (fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦ ∏ r : Fin k, T.1 (a r) (ω r))
      (MeasureTheory.orthogonalHaarProbMeasure d)
  rw [← hinv]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun T ↦ ?_)
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hTinv : (T⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ).1 = T.1ᵀ := by
    change (star T : Matrix.orthogonalGroup (Fin d) ℝ).1 = T.1ᵀ
    rfl
  rw [hTinv, Matrix.transpose_apply]

/-- Simultaneous index permutation invariance of orthogonal monomial integrals. -/
theorem orthHaarIntegral_comp_perm {d k : ℕ} (π : Equiv.Perm (Fin k)) (a ω : Fin k → Fin d) :
    orthHaarIntegral d k (a ∘ π) (ω ∘ π) = orthHaarIntegral d k a ω := by
  rw [orthHaarIntegral_def, orthHaarIntegral_def]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun T ↦ ?_)
  exact Fintype.prod_equiv π _ _ fun r ↦ rfl

/-- Left invariance of orthogonal monomial integrals under permutations of `Fin d`. -/
theorem orthHaarIntegral_perm_left {d k : ℕ} (τ : Equiv.Perm (Fin d)) (a ω : Fin k → Fin d) :
    orthHaarIntegral d k (τ ∘ a) ω = orthHaarIntegral d k a ω := by
  let P : Matrix.orthogonalGroup (Fin d) ℝ :=
    ⟨τ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ τ⟩
  rw [orthHaarIntegral_def, orthHaarIntegral_def]
  have hmul : (∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
      ∏ r : Fin k, (P * T).1 (a r) (ω r) ∂MeasureTheory.orthogonalHaarProbMeasure d) =
      ∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
        ∏ r : Fin k, T.1 (a r) (ω r) ∂MeasureTheory.orthogonalHaarProbMeasure d :=
    MeasureTheory.integral_mul_left_eq_self
      (fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦ ∏ r : Fin k, T.1 (a r) (ω r)) P
  rw [← hmul]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun T ↦ ?_)
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  symm
  change (τ.permMatrix ℝ *ᵥ T.1.col (ω r)) (a r) = T.1 (τ (a r)) (ω r)
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- Right invariance of orthogonal monomial integrals under permutations of `Fin d`. -/
theorem orthHaarIntegral_perm_right {d k : ℕ} (τ : Equiv.Perm (Fin d)) (a ω : Fin k → Fin d) :
    orthHaarIntegral d k a (τ ∘ ω) = orthHaarIntegral d k a ω := by
  rw [orthHaarIntegral_symm, orthHaarIntegral_perm_left, orthHaarIntegral_symm]

private lemma orthHaarIntegral_eq_zero_of_odd_left {d k : ℕ} (a ω : Fin k → Fin d)
    (x : Fin d) (hx : Odd (Finset.univ.filter fun r : Fin k ↦ a r = x).card) :
    orthHaarIntegral d k a ω = 0 := by
  let R := TauCeti.orthogonalDiagonalReflection (n := Fin d) ℝ x
  have hmul : (∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
      ∏ r : Fin k, (R * T).1 (a r) (ω r) ∂MeasureTheory.orthogonalHaarProbMeasure d) =
      orthHaarIntegral d k a ω := by
    rw [orthHaarIntegral_def]
    exact MeasureTheory.integral_mul_left_eq_self
      (fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦ ∏ r : Fin k, T.1 (a r) (ω r)) R
  have hneg : (∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
      ∏ r : Fin k, (R * T).1 (a r) (ω r) ∂MeasureTheory.orthogonalHaarProbMeasure d) =
      -orthHaarIntegral d k a ω := by
    have hpt : ∀ T : Matrix.orthogonalGroup (Fin d) ℝ,
        (∏ r : Fin k, (R * T).1 (a r) (ω r)) = -∏ r : Fin k, T.1 (a r) (ω r) := by
      intro T
      have hsign : ∀ r : Fin k,
          (R * T).1 (a r) (ω r) = (if a r = x then (-1 : ℝ) else 1) * T.1 (a r) (ω r) := by
        intro r
        simp only [R, Submonoid.coe_mul, TauCeti.coe_orthogonalDiagonalReflection,
          Matrix.diagonal_mul]
        by_cases hr : a r = x <;> simp [hr]
      simp_rw [hsign, Finset.prod_mul_distrib]
      have hpow : (∏ r : Fin k, if a r = x then (-1 : ℝ) else 1) =
          (-1 : ℝ) ^ (Finset.univ.filter fun r : Fin k ↦ a r = x).card := by
        rw [← Finset.prod_filter]
        simp
      rw [hpow, hx.neg_one_pow, neg_one_mul]
    simp_rw [hpt, MeasureTheory.integral_neg, orthHaarIntegral_def]
  linarith

/-- Vanishing of orthogonal monomial integrals when any index occurs an odd number of times. -/
theorem orthHaarIntegral_eq_zero_of_odd_count {d k : ℕ} (a ω : Fin k → Fin d)
    (hodd : (∃ x : Fin d, Odd (Finset.univ.filter fun r : Fin k ↦ a r = x).card) ∨
      (∃ y : Fin d, Odd (Finset.univ.filter fun r : Fin k ↦ ω r = y).card)) :
    orthHaarIntegral d k a ω = 0 := by
  rcases hodd with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact orthHaarIntegral_eq_zero_of_odd_left a ω x hx
  · rw [orthHaarIntegral_symm]
    exact orthHaarIntegral_eq_zero_of_odd_left ω a y hy

private noncomputable def givens345Fun {d : ℕ} (α γ i j : Fin d) : ℝ :=
  if i = α ∧ j = α then 3 / 5
  else if i = α ∧ j = γ then 4 / 5
  else if i = γ ∧ j = α then -(4 / 5)
  else if i = γ ∧ j = γ then 3 / 5
  else if i = j then 1
  else 0

private lemma givens345Fun_col_alpha {d : ℕ} {α γ : Fin d} (hαγ : α ≠ γ) (k : Fin d) :
    givens345Fun α γ k α = if k = α then 3 / 5 else if k = γ then -(4 / 5) else 0 := by
  by_cases hkα : k = α <;> by_cases hkγ : k = γ
  · exact (hαγ (hkα.symm.trans hkγ)).elim
  · subst hkα; simp [givens345Fun]
  · subst hkγ; simp [givens345Fun, hαγ.symm]
  · simp [givens345Fun, hkα, hkγ]

private lemma givens345Fun_col_gamma {d : ℕ} {α γ : Fin d} (hαγ : α ≠ γ) (k : Fin d) :
    givens345Fun α γ k γ = if k = α then 4 / 5 else if k = γ then 3 / 5 else 0 := by
  by_cases hkα : k = α <;> by_cases hkγ : k = γ
  · exact (hαγ (hkα.symm.trans hkγ)).elim
  · subst hkα; simp [givens345Fun, hαγ.symm]
  · subst hkγ; simp [givens345Fun, hkα]
  · simp [givens345Fun, hkα, hkγ]

private lemma givens345Fun_col_other {d : ℕ} {α γ β : Fin d}
    (hβα : β ≠ α) (hβγ : β ≠ γ) (k : Fin d) :
    givens345Fun α γ k β = if k = β then 1 else 0 := by
  simp [givens345Fun, hβα, hβγ]

private lemma givens345Fun_orth {d : ℕ} {α γ : Fin d} (hαγ : α ≠ γ) (u v : Fin d) :
    (∑ k : Fin d, givens345Fun α γ k u * givens345Fun α γ k v) =
      if u = v then 1 else 0 := by
  rcases eq_or_ne α v with rfl | hαv
  · simp_rw [givens345Fun_col_alpha hαγ]
    have hsum : (∑ k : Fin d, givens345Fun α γ k u *
        (if k = α then (3 / 5 : ℝ) else if k = γ then -(4 / 5) else 0)) =
        givens345Fun α γ α u * (3 / 5) + givens345Fun α γ γ u * -(4 / 5) := by
      have hterm : ∀ k : Fin d,
          givens345Fun α γ k u *
            (if k = α then (3 / 5 : ℝ) else if k = γ then -(4 / 5) else 0) =
          (if k = α then givens345Fun α γ α u * (3 / 5) else 0) +
            (if k = γ then givens345Fun α γ γ u * -(4 / 5) else 0) := by
        intro k
        by_cases hkα : k = α <;> by_cases hkγ : k = γ
        · exact (hαγ (hkα.symm.trans hkγ)).elim
        · subst hkα; simp [hαγ]
        · subst hkγ; simp [hαγ.symm]
        · simp [hkα, hkγ]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsum]
    rcases eq_or_ne α u with rfl | hαu
    · rw [givens345Fun_col_alpha hαγ, givens345Fun_col_alpha hαγ]
      simp [hαγ.symm]; norm_num
    · rcases eq_or_ne γ u with rfl | hγu
      · rw [givens345Fun_col_gamma hαγ, givens345Fun_col_gamma hαγ]
        simp [hαγ.symm]; norm_num
      · rw [givens345Fun_col_other hαu.symm hγu.symm, givens345Fun_col_other hαu.symm hγu.symm]
        simp [hαu, hγu, hαu.symm]
  · rcases eq_or_ne γ v with rfl | hγv
    · simp_rw [givens345Fun_col_gamma hαγ]
      have hsum : (∑ k : Fin d, givens345Fun α γ k u *
          (if k = α then (4 / 5 : ℝ) else if k = γ then 3 / 5 else 0)) =
          givens345Fun α γ α u * (4 / 5) + givens345Fun α γ γ u * (3 / 5) := by
        have hterm : ∀ k : Fin d,
            givens345Fun α γ k u *
              (if k = α then (4 / 5 : ℝ) else if k = γ then 3 / 5 else 0) =
            (if k = α then givens345Fun α γ α u * (4 / 5) else 0) +
              (if k = γ then givens345Fun α γ γ u * (3 / 5) else 0) := by
          intro k
          by_cases hkα : k = α <;> by_cases hkγ : k = γ
          · exact (hαγ (hkα.symm.trans hkγ)).elim
          · subst hkα; simp [hαγ]
          · subst hkγ; simp [hαγ.symm]
          · simp [hkα, hkγ]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hsum]
      rcases eq_or_ne α u with rfl | hαu
      · rw [givens345Fun_col_alpha hαγ, givens345Fun_col_alpha hαγ]
        simp [hαγ, hαγ.symm]; norm_num
      · rcases eq_or_ne γ u with rfl | hγu
        · rw [givens345Fun_col_gamma hαγ, givens345Fun_col_gamma hαγ]
          simp [hαγ.symm]; norm_num
        · rw [givens345Fun_col_other hαu.symm hγu.symm, givens345Fun_col_other hαu.symm hγu.symm]
          simp [hαu, hγu, hγu.symm]
    · simp_rw [givens345Fun_col_other hαv.symm hγv.symm]
      have hsum : (∑ k : Fin d, givens345Fun α γ k u * (if k = v then (1 : ℝ) else 0)) =
          givens345Fun α γ v u := by simp
      rw [hsum]
      simp only [givens345Fun, hαv.symm, hγv.symm, false_and, ↓reduceIte]
      by_cases huv : u = v <;> simp [huv, Ne.symm]

private noncomputable def givens345 (d : ℕ) (α γ : Fin d) (hαγ : α ≠ γ) :
    Matrix.orthogonalGroup (Fin d) ℝ :=
  ⟨Matrix.of (givens345Fun α γ), by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext u v
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      givens345Fun_orth hαγ u v⟩

private lemma mul_givens345_col_alpha {d : ℕ} (α γ : Fin d) (hαγ : α ≠ γ)
    (T : Matrix.orthogonalGroup (Fin d) ℝ) (a : Fin d) :
    (T * givens345 d α γ hαγ).1 a α = 3 / 5 * T.1 a α - 4 / 5 * T.1 a γ := by
  simp only [Submonoid.coe_mul, Matrix.mul_apply, givens345, Matrix.of_apply,
    givens345Fun_col_alpha hαγ]
  have hterm : ∀ k : Fin d,
      T.1 a k * (if k = α then (3 / 5 : ℝ) else if k = γ then -(4 / 5) else 0) =
        (if k = α then T.1 a α * (3 / 5) else 0) +
          (if k = γ then T.1 a γ * -(4 / 5) else 0) := by
    intro k
    by_cases hkα : k = α <;> by_cases hkγ : k = γ
    · exact (hαγ (hkα.symm.trans hkγ)).elim
    · subst hkα; simp [hαγ]
    · subst hkγ; simp [hαγ.symm]
    · simp [hkα, hkγ]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp
  ring

private lemma mul_givens345_col_gamma {d : ℕ} (α γ : Fin d) (hαγ : α ≠ γ)
    (T : Matrix.orthogonalGroup (Fin d) ℝ) (a : Fin d) :
    (T * givens345 d α γ hαγ).1 a γ = 4 / 5 * T.1 a α + 3 / 5 * T.1 a γ := by
  simp only [Submonoid.coe_mul, Matrix.mul_apply, givens345, Matrix.of_apply,
    givens345Fun_col_gamma hαγ]
  have hterm : ∀ k : Fin d,
      T.1 a k * (if k = α then (4 / 5 : ℝ) else if k = γ then 3 / 5 else 0) =
        (if k = α then T.1 a α * (4 / 5) else 0) +
          (if k = γ then T.1 a γ * (3 / 5) else 0) := by
    intro k
    by_cases hkα : k = α <;> by_cases hkγ : k = γ
    · exact (hαγ (hkα.symm.trans hkγ)).elim
    · subst hkα; simp [hαγ]
    · subst hkγ; simp [hαγ.symm]
    · simp [hkα, hkγ]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp
  ring

private lemma mul_givens345_col_other {d : ℕ} (α γ : Fin d) (hαγ : α ≠ γ)
    (T : Matrix.orthogonalGroup (Fin d) ℝ) (a β : Fin d) (hβα : β ≠ α) (hβγ : β ≠ γ) :
    (T * givens345 d α γ hαγ).1 a β = T.1 a β := by
  simp [Submonoid.coe_mul, Matrix.mul_apply, givens345, Matrix.of_apply,
    givens345Fun_col_other hβα hβγ]

private noncomputable def orth4 {d k : ℕ} (a b c d_idx : Fin d) (e : Fin k → Fin d)
    (ω₁ ω₂ ω₃ ω₄ : Fin d) (ε : Fin k → Fin d) : ℝ :=
  orthHaarIntegral d (k + 4)
    (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d_idx e))))
    (Fin.cases ω₁ (Fin.cases ω₂ (Fin.cases ω₃ (Fin.cases ω₄ ε))))

private lemma orth4_eq_integral {d k : ℕ} (a b c d_idx : Fin d) (e : Fin k → Fin d)
    (ω₁ ω₂ ω₃ ω₄ : Fin d) (ε : Fin k → Fin d) :
    orth4 a b c d_idx e ω₁ ω₂ ω₃ ω₄ ε =
      ∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
        T.1 a ω₁ * T.1 b ω₂ * T.1 c ω₃ * T.1 d_idx ω₄ *
          (∏ r : Fin k, T.1 (e r) (ε r))
        ∂MeasureTheory.orthogonalHaarProbMeasure d := by
  rw [orth4, orthHaarIntegral_def]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun T ↦ ?_)
  simp only [Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
  ring

private lemma orth4_eq_zero_of_odd_alpha {d k : ℕ} {α : Fin d}
    (ε : Fin k → Fin d) (hε : ∀ r, ε r ≠ α)
    (a b c d_idx : Fin d) (e : Fin k → Fin d) (ω₁ ω₂ ω₃ ω₄ : Fin d)
    (hodd : Odd ((if ω₁ = α then 1 else 0) + (if ω₂ = α then 1 else 0) +
      (if ω₃ = α then 1 else 0) + (if ω₄ = α then 1 else 0))) :
    orth4 a b c d_idx e ω₁ ω₂ ω₃ ω₄ ε = 0 := by
  refine orthHaarIntegral_eq_zero_of_odd_count _ _ (Or.inr ⟨α, ?_⟩)
  have hcard : (Finset.univ.filter fun r : Fin (k + 4) ↦
      Fin.cases ω₁ (Fin.cases ω₂ (Fin.cases ω₃ (Fin.cases ω₄ ε))) r = α).card =
      (if ω₁ = α then 1 else 0) + (if ω₂ = α then 1 else 0) +
      (if ω₃ = α then 1 else 0) + (if ω₄ = α then 1 else 0) := by
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    have htail : (∑ i : Fin k,
        if Fin.cases ω₁ (Fin.cases ω₂ (Fin.cases ω₃ (Fin.cases ω₄ ε)))
          i.succ.succ.succ.succ = α then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by simpa using hε r)
    rw [htail]
    simp only [Fin.cases_zero, Fin.cases_succ, add_zero, add_assoc]
    iterate 3 refine congrArg₂ (· + ·) (by congr 1) ?_
    congr 1
  rw [hcard]
  exact hodd

private lemma orth4_swap_upper {d k : ℕ} (α γ : Fin d)
    (ε : Fin k → Fin d) (hε : ∀ r, ε r ≠ α ∧ ε r ≠ γ)
    (a b c d_idx : Fin d) (e : Fin k → Fin d) (ω₁ ω₂ ω₃ ω₄ : Fin d) :
    orth4 a b c d_idx e (Equiv.swap α γ ω₁) (Equiv.swap α γ ω₂)
        (Equiv.swap α γ ω₃) (Equiv.swap α γ ω₄) ε =
      orth4 a b c d_idx e ω₁ ω₂ ω₃ ω₄ ε := by
  have hcomp : Equiv.swap α γ ∘
      Fin.cases ω₁ (Fin.cases ω₂ (Fin.cases ω₃ (Fin.cases ω₄ ε))) =
      Fin.cases (Equiv.swap α γ ω₁) (Fin.cases (Equiv.swap α γ ω₂)
        (Fin.cases (Equiv.swap α γ ω₃) (Fin.cases (Equiv.swap α γ ω₄) ε))) := by
    funext r
    induction r using Fin.cases with
    | zero => rfl
    | succ r =>
      induction r using Fin.cases with
      | zero => rfl
      | succ r =>
        induction r using Fin.cases with
        | zero => rfl
        | succ r =>
          induction r using Fin.cases with
          | zero => rfl
          | succ r =>
            simp only [Function.comp_apply, Fin.cases_succ]
            exact Equiv.swap_apply_of_ne_of_ne (hε r).1 (hε r).2
  rw [orth4, orth4, ← hcomp]
  exact orthHaarIntegral_perm_right (Equiv.swap α γ) _ _

/-- Givens-rotation identity for four equal upper indices:
$\mathcal{I}_{abcd\mathbf{e}}^{\alpha\alpha\alpha\alpha\bm{\varepsilon}} =
\mathcal{I}_{abcd\mathbf{e}}^{\alpha\alpha\gamma\gamma\bm{\varepsilon}} +
\mathcal{I}_{abcd\mathbf{e}}^{\alpha\gamma\alpha\gamma\bm{\varepsilon}} +
\mathcal{I}_{abcd\mathbf{e}}^{\alpha\gamma\gamma\alpha\bm{\varepsilon}}$. -/
theorem orthHaarIntegral_four_same_eq {d k : ℕ} {α γ : Fin d} (hαγ : α ≠ γ)
    (ε : Fin k → Fin d) (hε : ∀ r, ε r ≠ α ∧ ε r ≠ γ)
    (a b c d_idx : Fin d) (e : Fin k → Fin d) :
    orthHaarIntegral d (k + 4)
        (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d_idx e))))
        (Fin.cases α (Fin.cases α (Fin.cases α (Fin.cases α ε)))) =
      orthHaarIntegral d (k + 4)
        (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d_idx e))))
        (Fin.cases α (Fin.cases α (Fin.cases γ (Fin.cases γ ε)))) +
      orthHaarIntegral d (k + 4)
        (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d_idx e))))
        (Fin.cases α (Fin.cases γ (Fin.cases α (Fin.cases γ ε)))) +
      orthHaarIntegral d (k + 4)
        (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d_idx e))))
        (Fin.cases α (Fin.cases γ (Fin.cases γ (Fin.cases α ε)))) := by
  change orth4 a b c d_idx e α α α α ε =
    orth4 a b c d_idx e α α γ γ ε + orth4 a b c d_idx e α γ α γ ε +
      orth4 a b c d_idx e α γ γ α ε
  let G := givens345 d α γ hαγ
  have hright : (∫ T : Matrix.orthogonalGroup (Fin d) ℝ,
      (T * G).1 a α * (T * G).1 b α * (T * G).1 c γ * (T * G).1 d_idx γ *
        (∏ r : Fin k, (T * G).1 (e r) (ε r))
      ∂MeasureTheory.orthogonalHaarProbMeasure d) =
      orth4 a b c d_idx e α α γ γ ε := by
    rw [orth4_eq_integral]
    exact MeasureTheory.integral_mul_right_eq_self
      (fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦
        T.1 a α * T.1 b α * T.1 c γ * T.1 d_idx γ * (∏ r : Fin k, T.1 (e r) (ε r))) G
  let c0 : Bool → ℝ := fun b ↦ if b then 3 / 5 else -(4 / 5)
  let c1 : Bool → ℝ := fun b ↦ if b then 4 / 5 else 3 / 5
  let idx : Bool → Fin d := fun b ↦ if b then α else γ
  have hexpand : ∀ T : Matrix.orthogonalGroup (Fin d) ℝ,
      (T * G).1 a α * (T * G).1 b α * (T * G).1 c γ * (T * G).1 d_idx γ *
        (∏ r : Fin k, (T * G).1 (e r) (ε r)) =
      ∑ p : Bool × Bool × Bool × Bool,
        (c0 p.1 * c0 p.2.1 * c1 p.2.2.1 * c1 p.2.2.2) *
          (T.1 a (idx p.1) * T.1 b (idx p.2.1) * T.1 c (idx p.2.2.1) *
            T.1 d_idx (idx p.2.2.2) * (∏ r : Fin k, T.1 (e r) (ε r))) := by
    intro T
    have htail : (∏ r : Fin k, (T * G).1 (e r) (ε r)) = ∏ r : Fin k, T.1 (e r) (ε r) :=
      Finset.prod_congr rfl fun r _ ↦
        mul_givens345_col_other α γ hαγ T (e r) (ε r) (hε r).1 (hε r).2
    rw [htail, mul_givens345_col_alpha α γ hαγ T a, mul_givens345_col_alpha α γ hαγ T b,
      mul_givens345_col_gamma α γ hαγ T c, mul_givens345_col_gamma α γ hαγ T d_idx]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, c0, c1, idx, ↓reduceIte,
      Bool.false_eq_true]
    ring
  have hint : ∀ ω₁ ω₂ ω₃ ω₄ : Fin d,
      MeasureTheory.Integrable
        (fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦
          T.1 a ω₁ * T.1 b ω₂ * T.1 c ω₃ * T.1 d_idx ω₄ *
            (∏ r : Fin k, T.1 (e r) (ε r)))
        (MeasureTheory.orthogonalHaarProbMeasure d) := by
    intro ω₁ ω₂ ω₃ ω₄
    have h1 : Continuous fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦ T.1 a ω₁ :=
      (continuous_apply ω₁).comp ((continuous_apply a).comp continuous_subtype_val)
    have h2 : Continuous fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦ T.1 b ω₂ :=
      (continuous_apply ω₂).comp ((continuous_apply b).comp continuous_subtype_val)
    have h3 : Continuous fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦ T.1 c ω₃ :=
      (continuous_apply ω₃).comp ((continuous_apply c).comp continuous_subtype_val)
    have h4 : Continuous fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦ T.1 d_idx ω₄ :=
      (continuous_apply ω₄).comp ((continuous_apply d_idx).comp continuous_subtype_val)
    have hcont : Continuous fun T : Matrix.orthogonalGroup (Fin d) ℝ ↦
        T.1 a ω₁ * T.1 b ω₂ * T.1 c ω₃ * T.1 d_idx ω₄ *
          (∏ r : Fin k, T.1 (e r) (ε r)) :=
      (((h1.mul h2).mul h3).mul h4).mul (continuous_orthHaarProd d k e ε)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hexpand] at hright
  rw [MeasureTheory.integral_finsetSum _ fun p _ ↦ (hint _ _ _ _).const_mul _] at hright
  simp_rw [MeasureTheory.integral_const_mul, ← orth4_eq_integral] at hright
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, c0, c1, idx, ↓reduceIte,
    Bool.false_eq_true] at hright
  have hεα : ∀ r, ε r ≠ α := fun r ↦ (hε r).1
  have hαγ' : γ ≠ α := hαγ.symm
  have h01 : orth4 a b c d_idx e α α α γ ε = 0 :=
    orth4_eq_zero_of_odd_alpha ε hεα a b c d_idx e α α α γ
      (by simp only [hαγ', ↓reduceIte, Nat.reduceAdd]; decide)
  have h02 : orth4 a b c d_idx e α α γ α ε = 0 :=
    orth4_eq_zero_of_odd_alpha ε hεα a b c d_idx e α α γ α
      (by simp only [hαγ', ↓reduceIte, Nat.reduceAdd]; decide)
  have h03 : orth4 a b c d_idx e α γ α α ε = 0 :=
    orth4_eq_zero_of_odd_alpha ε hεα a b c d_idx e α γ α α
      (by simp only [hαγ', ↓reduceIte, Nat.reduceAdd]; decide)
  have h04 : orth4 a b c d_idx e α γ γ γ ε = 0 :=
    orth4_eq_zero_of_odd_alpha ε hεα a b c d_idx e α γ γ γ
      (by simp only [hαγ', ↓reduceIte, Nat.reduceAdd]; decide)
  have h05 : orth4 a b c d_idx e γ α α α ε = 0 :=
    orth4_eq_zero_of_odd_alpha ε hεα a b c d_idx e γ α α α
      (by simp only [hαγ', ↓reduceIte, Nat.reduceAdd]; decide)
  have h06 : orth4 a b c d_idx e γ α γ γ ε = 0 :=
    orth4_eq_zero_of_odd_alpha ε hεα a b c d_idx e γ α γ γ
      (by simp only [hαγ', ↓reduceIte, Nat.reduceAdd]; decide)
  have h07 : orth4 a b c d_idx e γ γ α γ ε = 0 :=
    orth4_eq_zero_of_odd_alpha ε hεα a b c d_idx e γ γ α γ
      (by simp only [hαγ', ↓reduceIte, Nat.reduceAdd]; decide)
  have h08 : orth4 a b c d_idx e γ γ γ α ε = 0 :=
    orth4_eq_zero_of_odd_alpha ε hεα a b c d_idx e γ γ γ α
      (by simp only [hαγ', ↓reduceIte, Nat.reduceAdd]; decide)
  have hs1 : orth4 a b c d_idx e γ γ γ γ ε = orth4 a b c d_idx e α α α α ε := by
    simpa using (orth4_swap_upper α γ ε hε a b c d_idx e γ γ γ γ).symm
  have hs2 : orth4 a b c d_idx e γ γ α α ε = orth4 a b c d_idx e α α γ γ ε := by
    simpa using (orth4_swap_upper α γ ε hε a b c d_idx e γ γ α α).symm
  have hs3 : orth4 a b c d_idx e γ α γ α ε = orth4 a b c d_idx e α γ α γ ε := by
    simpa using (orth4_swap_upper α γ ε hε a b c d_idx e γ α γ α).symm
  have hs4 : orth4 a b c d_idx e γ α α γ ε = orth4 a b c d_idx e α γ γ α ε := by
    simpa using (orth4_swap_upper α γ ε hε a b c d_idx e γ α α γ).symm
  rw [h01, h02, h03, h04, h05, h06, h07, h08, hs1, hs2, hs3, hs4] at hright
  linarith

/-- Givens-rotation identity specialized to paired lower indices $(a, a, c, c, \mathbf{e})$. -/
theorem orthHaarIntegral_four_same_pair {d k : ℕ} {α γ : Fin d} (hαγ : α ≠ γ)
    (ε : Fin k → Fin d) (hε : ∀ r, ε r ≠ α ∧ ε r ≠ γ)
    (a c : Fin d) (e : Fin k → Fin d) :
    orthHaarIntegral d (k + 4)
        (Fin.cases a (Fin.cases a (Fin.cases c (Fin.cases c e))))
        (Fin.cases α (Fin.cases α (Fin.cases α (Fin.cases α ε)))) =
      orthHaarIntegral d (k + 4)
        (Fin.cases a (Fin.cases a (Fin.cases c (Fin.cases c e))))
        (Fin.cases α (Fin.cases α (Fin.cases γ (Fin.cases γ ε)))) +
      2 * orthHaarIntegral d (k + 4)
        (Fin.cases a (Fin.cases a (Fin.cases c (Fin.cases c e))))
        (Fin.cases α (Fin.cases γ (Fin.cases α (Fin.cases γ ε)))) := by
  have hfond := orthHaarIntegral_four_same_eq hαγ ε hε a a c c e
  let i2 : Fin (k + 4) := (0 : Fin (k + 2)).succ.succ
  let i3 : Fin (k + 4) := (0 : Fin (k + 1)).succ.succ.succ
  let π : Equiv.Perm (Fin (k + 4)) := Equiv.swap i2 i3
  have hlow : Fin.cases a (Fin.cases a (Fin.cases c (Fin.cases c e))) ∘ π =
      Fin.cases a (Fin.cases a (Fin.cases c (Fin.cases c e))) := by
    funext r
    rcases eq_or_ne r i2 with rfl | hr2
    · simp only [Function.comp_apply, π, Equiv.swap_apply_left]; rfl
    · rcases eq_or_ne r i3 with rfl | hr3
      · simp only [Function.comp_apply, π, Equiv.swap_apply_right]; rfl
      · simp only [Function.comp_apply, π, Equiv.swap_apply_of_ne_of_ne hr2 hr3]
  have hupp : Fin.cases α (Fin.cases γ (Fin.cases α (Fin.cases γ ε))) ∘ π =
      Fin.cases α (Fin.cases γ (Fin.cases γ (Fin.cases α ε))) := by
    funext r
    rcases eq_or_ne r i2 with rfl | hr2
    · simp only [Function.comp_apply, π, Equiv.swap_apply_left]; rfl
    · rcases eq_or_ne r i3 with rfl | hr3
      · simp only [Function.comp_apply, π, Equiv.swap_apply_right]; rfl
      · simp only [Function.comp_apply, π, Equiv.swap_apply_of_ne_of_ne hr2 hr3]
        induction r using Fin.cases with
        | zero => rfl
        | succ r =>
          induction r using Fin.cases with
          | zero => rfl
          | succ r =>
            induction r using Fin.cases with
            | zero => exact (hr2 rfl).elim
            | succ r =>
              induction r using Fin.cases with
              | zero => exact (hr3 rfl).elim
              | succ r => rfl
  have hperm := orthHaarIntegral_comp_perm π
    (Fin.cases a (Fin.cases a (Fin.cases c (Fin.cases c e))))
    (Fin.cases α (Fin.cases γ (Fin.cases α (Fin.cases γ ε))))
  rw [hlow, hupp] at hperm
  linarith

/-- Givens-rotation identity specialized to four equal lower indices $(a, a, a, a, \mathbf{e})$. -/
theorem orthHaarIntegral_four_same_all {d k : ℕ} {α γ : Fin d} (hαγ : α ≠ γ)
    (ε : Fin k → Fin d) (hε : ∀ r, ε r ≠ α ∧ ε r ≠ γ)
    (a : Fin d) (e : Fin k → Fin d) :
    orthHaarIntegral d (k + 4)
        (Fin.cases a (Fin.cases a (Fin.cases a (Fin.cases a e))))
        (Fin.cases α (Fin.cases α (Fin.cases α (Fin.cases α ε)))) =
      3 * orthHaarIntegral d (k + 4)
        (Fin.cases a (Fin.cases a (Fin.cases a (Fin.cases a e))))
        (Fin.cases α (Fin.cases α (Fin.cases γ (Fin.cases γ ε)))) := by
  have hpair := orthHaarIntegral_four_same_pair hαγ ε hε a a e
  let i1 : Fin (k + 4) := (0 : Fin (k + 3)).succ
  let i2 : Fin (k + 4) := (0 : Fin (k + 2)).succ.succ
  let π : Equiv.Perm (Fin (k + 4)) := Equiv.swap i1 i2
  have hlow : Fin.cases a (Fin.cases a (Fin.cases a (Fin.cases a e))) ∘ π =
      Fin.cases a (Fin.cases a (Fin.cases a (Fin.cases a e))) := by
    funext r
    rcases eq_or_ne r i1 with rfl | hr1
    · simp only [Function.comp_apply, π, Equiv.swap_apply_left]; rfl
    · rcases eq_or_ne r i2 with rfl | hr2
      · simp only [Function.comp_apply, π, Equiv.swap_apply_right]; rfl
      · simp only [Function.comp_apply, π, Equiv.swap_apply_of_ne_of_ne hr1 hr2]
  have hupp : Fin.cases α (Fin.cases α (Fin.cases γ (Fin.cases γ ε))) ∘ π =
      Fin.cases α (Fin.cases γ (Fin.cases α (Fin.cases γ ε))) := by
    funext r
    rcases eq_or_ne r i1 with rfl | hr1
    · simp only [Function.comp_apply, π, Equiv.swap_apply_left]; rfl
    · rcases eq_or_ne r i2 with rfl | hr2
      · simp only [Function.comp_apply, π, Equiv.swap_apply_right]; rfl
      · simp only [Function.comp_apply, π, Equiv.swap_apply_of_ne_of_ne hr1 hr2]
        induction r using Fin.cases with
        | zero => rfl
        | succ r =>
          induction r using Fin.cases with
          | zero => exact (hr1 rfl).elim
          | succ r =>
            induction r using Fin.cases with
            | zero => exact (hr2 rfl).elim
            | succ r =>
              induction r using Fin.cases with
              | zero => rfl
              | succ r => rfl
  have hperm := orthHaarIntegral_comp_perm π
    (Fin.cases a (Fin.cases a (Fin.cases a (Fin.cases a e))))
    (Fin.cases α (Fin.cases α (Fin.cases γ (Fin.cases γ ε))))
  rw [hlow, hupp] at hperm
  linarith

end OrthogonalCoefficients

/-! ### 4. Spectral Moments and Centered Spectral Moments -/

section SpectralMoments

/-- The `q`-th spectral moment
$\overline{\bm{\lambda}^q} = \frac{1}{m} \sum_{\alpha=1}^m \lambda_\alpha^q$. -/
noncomputable def spectralMoment {m : ℕ} (lam : Fin m → ℝ) (q : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ q

/-- Definitional unfolding of `spectralMoment`. -/
theorem spectralMoment_def {m : ℕ} (lam : Fin m → ℝ) (q : ℕ) :
    spectralMoment lam q = (m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ q := rfl

/-- The `q`-th centered spectral moment
$\overline{\bm{\lambda}_c^q} = \frac{1}{m} \sum_{\alpha=1}^m
(\lambda_\alpha - \overline{\bm{\lambda}})^q$. -/
noncomputable def centeredSpectralMoment {m : ℕ} (lam : Fin m → ℝ) (q : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ α : Fin m, (lam α - spectralMoment lam 1) ^ q

/-- Definitional unfolding of `centeredSpectralMoment`. -/
theorem centeredSpectralMoment_def {m : ℕ} (lam : Fin m → ℝ) (q : ℕ) :
    centeredSpectralMoment lam q =
      (m : ℝ)⁻¹ * ∑ α : Fin m, (lam α - spectralMoment lam 1) ^ q := rfl

private lemma inv_natCast_mul_natCast {m : ℕ} (hm : 0 < m) : (m : ℝ)⁻¹ * (m : ℝ) = 1 :=
  inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm.ne')

private lemma sum_eq_mul_spectralMoment_one {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) :
    (∑ α : Fin m, lam α) = (m : ℝ) * spectralMoment lam 1 := by
  have hm2 : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne')
  simp only [spectralMoment_def, pow_one, ← mul_assoc, hm2, one_mul]

/-- The first centered spectral moment vanishes when `0 < m`. -/
theorem centeredSpectralMoment_one {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) :
    centeredSpectralMoment lam 1 = 0 := by
  have hm1 := inv_natCast_mul_natCast hm
  simp only [centeredSpectralMoment_def, spectralMoment_def, pow_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
  rw [← mul_assoc, hm1, one_mul, sub_self]

/-- Expansion of the second centered spectral moment in terms of uncentered spectral moments. -/
theorem centeredSpectralMoment_two {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) :
    centeredSpectralMoment lam 2 = spectralMoment lam 2 - spectralMoment lam 1 ^ 2 := by
  have hm1 := inv_natCast_mul_natCast hm
  have hsum1 := sum_eq_mul_spectralMoment_one hm lam
  set μ₁ := spectralMoment lam 1
  change (m : ℝ)⁻¹ * ∑ α : Fin m, (lam α - μ₁) ^ 2 = spectralMoment lam 2 - μ₁ ^ 2
  rw [spectralMoment_def]
  have hterm : (∑ α : Fin m, (lam α - μ₁) ^ 2) =
      (∑ α : Fin m, lam α ^ 2) - 2 * μ₁ * (∑ α : Fin m, lam α) + (m : ℝ) * μ₁ ^ 2 := by
    have h1 : ∀ α : Fin m, (lam α - μ₁) ^ 2 = lam α ^ 2 - 2 * μ₁ * lam α + μ₁ ^ 2 :=
      fun α ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hterm, hsum1]
  calc (m : ℝ)⁻¹ * ((∑ α : Fin m, lam α ^ 2) - 2 * μ₁ * ((m : ℝ) * μ₁) + (m : ℝ) * μ₁ ^ 2)
      = (m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ 2 -
          ((m : ℝ)⁻¹ * (m : ℝ)) * (2 * μ₁ ^ 2) + ((m : ℝ)⁻¹ * (m : ℝ)) * μ₁ ^ 2 := by ring
    _ = (m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ 2 - μ₁ ^ 2 := by rw [hm1]; ring

/-- Expansion of the third centered spectral moment in terms of uncentered spectral moments. -/
theorem centeredSpectralMoment_three {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) :
    centeredSpectralMoment lam 3 =
      spectralMoment lam 3 - 3 * spectralMoment lam 2 * spectralMoment lam 1 +
        2 * spectralMoment lam 1 ^ 3 := by
  have hm1 := inv_natCast_mul_natCast hm
  have hsum1 := sum_eq_mul_spectralMoment_one hm lam
  set μ₁ := spectralMoment lam 1
  change (m : ℝ)⁻¹ * ∑ α : Fin m, (lam α - μ₁) ^ 3 =
    spectralMoment lam 3 - 3 * spectralMoment lam 2 * μ₁ + 2 * μ₁ ^ 3
  rw [spectralMoment_def, spectralMoment_def]
  have hterm : (∑ α : Fin m, (lam α - μ₁) ^ 3) =
      (∑ α : Fin m, lam α ^ 3) - 3 * μ₁ * (∑ α : Fin m, lam α ^ 2) +
        3 * μ₁ ^ 2 * (∑ α : Fin m, lam α) - (m : ℝ) * μ₁ ^ 3 := by
    have h1 : ∀ α : Fin m,
        (lam α - μ₁) ^ 3 = lam α ^ 3 - 3 * μ₁ * lam α ^ 2 + 3 * μ₁ ^ 2 * lam α - μ₁ ^ 3 :=
      fun α ↦ by ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hterm, hsum1]
  calc (m : ℝ)⁻¹ * ((∑ α : Fin m, lam α ^ 3) - 3 * μ₁ * (∑ α : Fin m, lam α ^ 2) +
          3 * μ₁ ^ 2 * ((m : ℝ) * μ₁) - (m : ℝ) * μ₁ ^ 3)
      = (m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ 3 -
          3 * ((m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ 2) * μ₁ +
          ((m : ℝ)⁻¹ * (m : ℝ)) * (2 * μ₁ ^ 3) := by ring
    _ = (m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ 3 -
          3 * ((m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ 2) * μ₁ + 2 * μ₁ ^ 3 := by
      rw [hm1, one_mul]

/-- Expansion of the fourth centered spectral moment in terms of uncentered spectral moments. -/
theorem centeredSpectralMoment_four {m : ℕ} (hm : 0 < m) (lam : Fin m → ℝ) :
    centeredSpectralMoment lam 4 =
      spectralMoment lam 4 - 4 * spectralMoment lam 3 * spectralMoment lam 1 +
        6 * spectralMoment lam 2 * spectralMoment lam 1 ^ 2 - 3 * spectralMoment lam 1 ^ 4 := by
  have hm1 := inv_natCast_mul_natCast hm
  have hsum1 := sum_eq_mul_spectralMoment_one hm lam
  set μ₁ := spectralMoment lam 1
  change (m : ℝ)⁻¹ * ∑ α : Fin m, (lam α - μ₁) ^ 4 =
    spectralMoment lam 4 - 4 * spectralMoment lam 3 * μ₁ +
      6 * spectralMoment lam 2 * μ₁ ^ 2 - 3 * μ₁ ^ 4
  rw [spectralMoment_def, spectralMoment_def, spectralMoment_def]
  have hterm : (∑ α : Fin m, (lam α - μ₁) ^ 4) =
      (∑ α : Fin m, lam α ^ 4) - 4 * μ₁ * (∑ α : Fin m, lam α ^ 3) +
        6 * μ₁ ^ 2 * (∑ α : Fin m, lam α ^ 2) - 4 * μ₁ ^ 3 * (∑ α : Fin m, lam α) +
        (m : ℝ) * μ₁ ^ 4 := by
    have h1 : ∀ α : Fin m,
        (lam α - μ₁) ^ 4 =
          lam α ^ 4 - 4 * μ₁ * lam α ^ 3 + 6 * μ₁ ^ 2 * lam α ^ 2 -
            4 * μ₁ ^ 3 * lam α + μ₁ ^ 4 :=
      fun α ↦ by ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hterm, hsum1]
  calc (m : ℝ)⁻¹ * ((∑ α : Fin m, lam α ^ 4) - 4 * μ₁ * (∑ α : Fin m, lam α ^ 3) +
          6 * μ₁ ^ 2 * (∑ α : Fin m, lam α ^ 2) - 4 * μ₁ ^ 3 * ((m : ℝ) * μ₁) +
          (m : ℝ) * μ₁ ^ 4)
      = (m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ 4 -
          4 * ((m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ 3) * μ₁ +
          6 * ((m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ 2) * μ₁ ^ 2 -
          ((m : ℝ)⁻¹ * (m : ℝ)) * (3 * μ₁ ^ 4) := by ring
    _ = (m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ 4 -
          4 * ((m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ 3) * μ₁ +
          6 * ((m : ℝ)⁻¹ * ∑ α : Fin m, lam α ^ 2) * μ₁ ^ 2 - 3 * μ₁ ^ 4 := by
      rw [hm1, one_mul]

/-- Expression of the `q`-th spectral moment (`1 ≤ q`) as the normalized trace
$m^{-1} \mathrm{Tr}(\mathbf{K}^q)$ when $\mathbf{K} = \mathbf{U}\bm{\Lambda}\mathbf{U}^\top$
and $\mathbf{U}^\top\mathbf{U} = \mathbf{I}_m$. -/
theorem spectralMoment_eq_trace_pow {n m : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin m) ℝ} {lam : Fin m → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hK : K = U * Matrix.diagonal lam * Uᵀ) (hU : Uᵀ * U = 1) :
    spectralMoment lam q = (m : ℝ)⁻¹ * Matrix.trace (K ^ q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hpow : ∀ s : ℕ,
      (U * Matrix.diagonal lam * Uᵀ) ^ (s + 1) =
        U * Matrix.diagonal (fun α ↦ lam α ^ (s + 1)) * Uᵀ := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, ih]
      calc U * Matrix.diagonal (fun α ↦ lam α ^ (s + 1)) * Uᵀ * (U * Matrix.diagonal lam * Uᵀ)
          = U * (Matrix.diagonal (fun α ↦ lam α ^ (s + 1)) * (Uᵀ * U) *
              Matrix.diagonal lam) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun α ↦ lam α ^ (s + 1)) * Matrix.diagonal lam) * Uᵀ := by
          rw [hU, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun α ↦ lam α ^ (s + 2)) * Uᵀ := by
          simp_rw [Matrix.diagonal_mul_diagonal, ← pow_succ]
  rw [hK, hpow k]
  have htr : Matrix.trace (U * Matrix.diagonal (fun α ↦ lam α ^ (k + 1)) * Uᵀ) =
      ∑ α : Fin m, lam α ^ (k + 1) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr, spectralMoment_def]

end SpectralMoments

end Papers.arxiv_2210_00639
