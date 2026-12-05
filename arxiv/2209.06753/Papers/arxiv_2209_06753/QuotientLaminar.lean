module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. Moore, Trevor C. Dale, Thomas E.
   Woolley, "Modelling polarity-driven laminar patterns in bilayer tissues with mixed signalling
   mechanisms", arXiv:2209.06753v1, https://arxiv.org/abs/2209.06753. Original paper copyright (c)
   2022 Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CooperativeMonotone
public import Papers.arxiv_2209_06753.BilayerModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Monotone Kinetics, Equitable Bilayer Quotients, and Laminar Pattern Existence

Formalizes cooperative Type K and strongly monotone ODE flows, competitive sign-pattern
equivalence, equitable bilayer quotients and polarity weight fractions, simultaneous block
upper-triangularization of reduced interwoven operators without commutativity, irreducibility of
interwoven cell-block products, and asymptotic convergence to contrasting laminar steady states.

## Main declarations

* `Papers.«arxiv-2209.06753».isTypeKOn_of_jacobian_isMetzler`, `monotone_flow_of_isTypeKOn`,
  `monotone_flow_Ici_of_jacobian_isMetzler`,
  `strict_monotone_flow_Ioi_of_jacobian_isIrreducibleMetzler`,
  `hasSignPatternS2_altSignDiag_conj_iff`.
* `Papers.«arxiv-2209.06753».isEquitablePartition_bilayerAdjMatrix_of_semiRegular`,
  `polarityFraction_mem_Ioo`, `two_mul_polarityFraction_sub_one_nonpos_iff`,
  `charpoly_reducedBilayerMatrix`, `isRoot_charpoly_laminarEigenvalue`,
  `IOSystem.contrasting_steadyState_lift_reducedBilayerMatrix`.
* `Papers.«arxiv-2209.06753».quotientTriang_conj_reducedInterwovenMatrix_mul`,
  `charpoly_reducedInterwovenMatrix_mul_one_kronecker`,
  `charpoly_neg_one_add_reducedInterwovenMatrix_mul_one_kronecker`,
  `cellBlockDiag`, `isIrreducible_interwovenMatrix_mul_cellBlockDiag`,
  `isIrreducible_reducedInterwovenMatrix_mul_cellBlockDiag`.
* `Papers.«arxiv-2209.06753».auxiliaryJacobian`, `hasFDerivAt_auxiliaryVectorField`,
  `laminarSignSmall_conj_reducedAuxiliaryJacobian`, `offDiag_rowSum_laminarSignSmall_conj_const`,
  `isIrreducibleMetzler_transformedReducedJacobian_pureInterlayer`,
  `isIrreducibleMetzler_transformedReducedJacobian_singleChannel`,
  `exists_pos_eigenvector_of_isIrreducibleMetzler`, `exists_laminar_convergence_reduced`,
  `IOSystem.exists_laminar_convergence_bilayer`.

## Source correspondence

* `arXiv:2209.06753v1`, Sec. 3.1 (lines 513–583, 699–725): Lemma 3.1 (`\label{lemma:type_k}`),
  Lemma 3.2 (`\label{lemma:strongly_monotone}`), (A1), `\label{eqn:reduced_sign_swap_jac}`.
* `arXiv:2209.06753v1`, Sec. 3.2 (lines 584–766): `\label{eqn:quotient_constants}`,
  `\label{eqn:reduced_interweave}`, `\label{eqn:reduce_adj_mat}`, `\label{eqn:a_b_def}`, Lemma 3.3
  (`\label{lemma: sim_upper_triangular}`), Lemma 3.4 (`\label{lemma:irreducible}`), Theorem 3.1
  (`\label{thm: existence_of_laminar}`, `\label{eqn:jaco_reduced}`,
  `\label{eqn:trans_aux_jac_pattern}`).

## Formalization notes

* Lemma 3.1 (lines 533–536): nonnegative off-diagonal row sums equal `Matrix.IsMetzler` on `Fin 2`
  but fail Type K in dimension `≥ 3` (`exists_offDiag_rowSum_pos_not_isTypeKOn_fin_three`).
* Lemma 3.4 (lines 651–669): zero-diagonal bipartite `W, Q` can give reducible `P Q`
  (`exists_reducible_interwovenMatrix_mul_cellBlockDiag`); positive diagonal of `W` or `Q`
  suffices.
* Theorem 3.1 (lines 673–756): for `r ≥ 2` and `a_i > 0`, `J_R` fails `Matrix.IsMetzler`
  (`exists_not_isMetzler_transformedReducedJacobian_fin_two`); `J_R` is irreducible Metzler when
  `r = 1, a_0, b_0 ∈ [0, 1)` or when `a = 0, b = 0, DT_{i i} ≠ 0`.
-/

public section

namespace Papers.arxiv_2209_06753

open Filter Matrix Polynomial Set
open scoped ENNReal Kronecker Matrix NNReal Topology

/-! ### 1. Monotone kinetics and competitive sign-pattern equivalence -/

/-- Pointwise Metzler Jacobians on a convex domain imply Kamke's Type K condition. -/
theorem isTypeKOn_of_jacobian_isMetzler {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z) {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z,
      HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) : ODE.IsTypeKOn g Z :=
  ODE.isTypeKOn_of_forall_isMetzler hZ hg hJ

/-- On `Fin 2`, `Matrix.IsMetzler` is equivalent to nonnegativity of off-diagonal row sums. -/
theorem isMetzler_fin_two_iff_offDiag_rowSum_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ} :
    M.IsMetzler ↔ ∀ i : Fin 2, 0 ≤ ∑ j ∈ Finset.univ.erase i, M i j :=
  ODE.isMetzler_fin_two_iff_offDiag_rowSum_nonneg

/-- Positive off-diagonal row sums in dimension three do not imply Kamke's Type K condition. -/
theorem exists_offDiag_rowSum_pos_not_isTypeKOn_fin_three :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, (∀ i : Fin 3, 0 < ∑ j ∈ Finset.univ.erase i, M i j) ∧
      (Matrix.of fun i j ↦ |M i j|).IsIrreducible ∧
      ¬ ODE.IsTypeKOn (fun z ↦ M *ᵥ z) {z | 0 ≤ z} := by
  obtain ⟨M, _, hrow, hirr, hnotK, _⟩ := ODE.exists_offDiag_rowSum_nonneg_not_isTypeKOn_fin_three
  exact ⟨M, hrow, hirr, hnotK⟩

/-- Kamke flow comparison for Lipschitz Type K vector fields on sup-closed domains. -/
theorem monotone_flow_of_isTypeKOn {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)} (hZ : SupClosed Z)
    {g : (ι → ℝ) → (ι → ℝ)} (hgK : ODE.IsTypeKOn g Z) {K : ℝ≥0} (hgL : LipschitzOnWith K g Z)
    {T : ℝ} {x y : ℝ → (ι → ℝ)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hy_cont : ContinuousOn y (Icc 0 T)) (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Z)
    (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ Z)
    (hx_sol : ∀ t ∈ Ioo 0 T, HasDerivWithinAt x (g (x t)) (Iic t) t)
    (hy_sol : ∀ t ∈ Ioo 0 T, HasDerivWithinAt y (g (y t)) (Iic t) t) (h0 : x 0 ≤ y 0) :
    ∀ t ∈ Icc 0 T, x t ≤ y t :=
  ODE.le_of_isTypeKOn_lipschitzOnWith hZ hgK hgL hx_cont hy_cont
    (fun t ht ↦ hx_mem t (Ioo_subset_Icc_self ht)) (fun t ht ↦ hy_mem t (Ioo_subset_Icc_self ht))
    hx_sol hy_sol (fun t _ _ ↦ by simp) h0

/-- Forward-time flow monotonicity on `[0, ∞)` under continuous Metzler Jacobians. -/
theorem monotone_flow_Ici_of_jacobian_isMetzler {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z) {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z,
      HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) (hJ_cont : ContinuousOn J Z) {x y : ℝ → (ι → ℝ)}
    (hx_mem : ∀ t ∈ Ici (0 : ℝ), x t ∈ Z) (hy_mem : ∀ t ∈ Ici (0 : ℝ), y t ∈ Z)
    (hx_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (g (x t)) (Ici 0) t)
    (hy_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (g (y t)) (Ici 0) t) (h0 : x 0 ≤ y 0) :
    ∀ t ∈ Ici (0 : ℝ), x t ≤ y t :=
  ODE.monotone_sol_Ici_of_forall_isMetzler hZ hg hJ hJ_cont hx_mem hy_mem hx_sol hy_sol h0

/-- Strong forward-time monotonicity on `(0, ∞)` under continuous irreducible Metzler
Jacobians. -/
theorem strict_monotone_flow_Ioi_of_jacobian_isIrreducibleMetzler {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z) {g : (ι → ℝ) → (ι → ℝ)}
    {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z,
      HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsIrreducibleMetzler) (hJ_cont : ContinuousOn J Z) {x y : ℝ → (ι → ℝ)}
    (hx_mem : ∀ t ∈ Ici (0 : ℝ), x t ∈ Z) (hy_mem : ∀ t ∈ Ici (0 : ℝ), y t ∈ Z)
    (hx_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (g (x t)) (Ici 0) t)
    (hy_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (g (y t)) (Ici 0) t)
    (h0_le : x 0 ≤ y 0) (h0_ne : x 0 ≠ y 0) : ∀ t > (0 : ℝ), ∀ i : ι, x t i < y t i :=
  ODE.lt_Ioi_of_forall_isIrreducibleMetzler hZ hg hJ hJ_cont hx_mem hy_mem hx_sol hy_sol h0_le
    h0_ne

/-- The alternating channel sign matrix `altSignDiag r` is symmetric. -/
@[simp] theorem transpose_altSignDiag (r : ℕ) : (altSignDiag r)ᵀ = altSignDiag r := by
  rw [altSignDiag_def, Matrix.diagonal_transpose]

/-- The alternating channel sign matrix `altSignDiag r` is an involution. -/
@[simp] theorem altSignDiag_mul_self (r : ℕ) : altSignDiag r * altSignDiag r = 1 := by
  rw [altSignDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i
  rw [← pow_add, show i.val + 1 + (i.val + 1) = 2 * (i.val + 1) by omega, pow_mul]; norm_num

/-- Entrywise action of conjugation by `altSignDiag r`. -/
@[simp] theorem altSignDiag_conj_apply (r : ℕ) (K : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    (altSignDiag r * K * altSignDiag r) i j = (-1 : ℝ) ^ (i.val + j.val) * K i j := by
  simp only [altSignDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hpow : (-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ (j.val + 1) = (-1 : ℝ) ^ (i.val + j.val) := by
    rw [← pow_add, show i.val + 1 + (j.val + 1) = (i.val + j.val) + 2 by omega, pow_add]; norm_num
  calc (-1 : ℝ) ^ (i.val + 1) * K i j * (-1 : ℝ) ^ (j.val + 1)
      = ((-1 : ℝ) ^ (i.val + 1) * (-1 : ℝ) ^ (j.val + 1)) * K i j := by ring
    _ = (-1 : ℝ) ^ (i.val + j.val) * K i j := by rw [hpow]

/-- Conjugating `K` by `altSignDiag r` converts checkerboard competitive sign structure into
uniformly non-positive competitive sign structure and conversely. -/
theorem hasSignPatternS2_altSignDiag_conj_iff {r : ℕ} {K : Matrix (Fin r) (Fin r) ℝ} :
    HasSignPatternS2 (altSignDiag r * K * altSignDiag r) ↔ HasSignPatternS1 K := by
  rw [hasSignPatternS2_iff, hasSignPatternS1_iff]; simp only [altSignDiag_conj_apply]
  have hmap (hle : ∀ i j : Fin r, (-1 : ℝ) ^ (i.val + j.val) * K i j ≤ 0) :
      -(altSignDiag r * K * altSignDiag r) = K.map abs := by
    ext i j; simp only [Matrix.neg_apply, altSignDiag_conj_apply, Matrix.map_apply]
    rw [← abs_of_nonpos (hle i j), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact ⟨fun ⟨hle, hirr⟩ ↦ ⟨hle, hmap hle ▸ hirr⟩,
    fun ⟨hle, hirr⟩ ↦ ⟨hle, (hmap hle).symm ▸ hirr⟩⟩

/-- Dual equivalence between checkerboard and uniformly non-positive competitive sign patterns. -/
theorem hasSignPatternS1_altSignDiag_conj_iff {r : ℕ} {K : Matrix (Fin r) (Fin r) ℝ} :
    HasSignPatternS1 (altSignDiag r * K * altSignDiag r) ↔ HasSignPatternS2 K := by
  rw [← hasSignPatternS2_altSignDiag_conj_iff]
  have hinv : altSignDiag r * (altSignDiag r * K * altSignDiag r) * altSignDiag r = K := by
    calc altSignDiag r * (altSignDiag r * K * altSignDiag r) * altSignDiag r
        = (altSignDiag r * altSignDiag r) * K * (altSignDiag r * altSignDiag r) := by
          simp only [Matrix.mul_assoc]
      _ = K := by simp
  rw [hinv]

/-! ### 2. Equitable bilayer quotients, polarity fractions, and steady-state lifting -/

/-- When both cell layers are nonempty, `bilayerPartition` is surjective onto `Fin 2`. -/
theorem surjective_bilayerPartition {L₁ L₂ : Type*} [Nonempty L₁] [Nonempty L₂] :
    Function.Surjective (bilayerPartition (L₁ := L₁) (L₂ := L₂)) := by
  obtain ⟨x⟩ := ‹Nonempty L₁›; obtain ⟨y⟩ := ‹Nonempty L₂›; intro c; fin_cases c
  · exact ⟨Sum.inl x, by simp⟩
  · exact ⟨Sum.inr y, by simp⟩

private lemma bilayerLiftMatrix_apply_eq {L₁ L₂ : Type*} (u : L₁ ⊕ L₂) (c : Fin 2) :
    bilayerLiftMatrix L₁ L₂ u c = if bilayerPartition u = c then 1 else 0 := by
  cases u <;> simp [eq_comm]

/-- Layerwise block-row-sum characterization of `Matrix.IsEquitablePartition bilayerPartition`. -/
theorem isEquitablePartition_bilayerPartition_iff {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    {M : Matrix (Fin 2) (Fin 2) ℝ} {W : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ} :
    Matrix.IsEquitablePartition bilayerPartition M W ↔
      (∀ x : L₁, (∑ x' : L₁, W (Sum.inl x) (Sum.inl x')) = M 0 0 ∧
        (∑ y' : L₂, W (Sum.inl x) (Sum.inr y')) = M 0 1) ∧
      (∀ y : L₂, (∑ x' : L₁, W (Sum.inr y) (Sum.inl x')) = M 1 0 ∧
        (∑ y' : L₂, W (Sum.inr y) (Sum.inr y')) = M 1 1) := by
  rw [Matrix.isEquitablePartition_iff]
  have hsum (u : L₁ ⊕ L₂) (b : Fin 2) :
      (∑ v ∈ Finset.univ.filter (fun v : L₁ ⊕ L₂ ↦ bilayerPartition v = b), W u v) =
        if b = 0 then ∑ x' : L₁, W u (Sum.inl x') else ∑ y' : L₂, W u (Sum.inr y') := by
    rw [Finset.sum_filter, Fintype.sum_sum_type]; fin_cases b <;> simp
  refine ⟨fun h ↦ ⟨fun x ↦ ⟨by simpa [hsum] using h (Sum.inl x) 0,
      by simpa [hsum] using h (Sum.inl x) 1⟩,
    fun y ↦ ⟨by simpa [hsum] using h (Sum.inr y) 0,
      by simpa [hsum] using h (Sum.inr y) 1⟩⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ (x | y) b <;> fin_cases b
  · simpa [hsum] using (h₁ x).1
  · simpa [hsum] using (h₁ x).2
  · simpa [hsum] using (h₂ y).1
  · simpa [hsum] using (h₂ y).2

/-- Intertwining characterization `W * L = L * M` of `Matrix.IsEquitablePartition`. -/
theorem mul_bilayerLiftMatrix_iff {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    {W : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ} :
    W * bilayerLiftMatrix L₁ L₂ = bilayerLiftMatrix L₁ L₂ * M ↔
      Matrix.IsEquitablePartition bilayerPartition M W := by
  rw [Matrix.isEquitablePartition_iff]; constructor
  · intro h u b; have hub := congr_fun (congr_fun h u) b
    simp only [Matrix.mul_apply, bilayerLiftMatrix_apply_eq, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul, ← Finset.sum_filter] at hub
    rw [hub]; cases u <;> fin_cases b <;> simp [Finset.sum_filter]
  · intro h; ext u b
    simp only [Matrix.mul_apply, bilayerLiftMatrix_apply_eq, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul, ← Finset.sum_filter, h u b]
    cases u <;> fin_cases b <;> simp [Finset.sum_filter]

private lemma sum_ite_adj_eq_natCard_mul {α : Type*} [Fintype α] (P : α → Prop) (w : ℝ) :
    (∑ a : α, @ite ℝ (P a) (Classical.propDecidable _) w 0) =
      (Nat.card {a : α // P a} : ℝ) * w := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]

/-- Layerwise semi-regular bilayer graphs admit `bilayerPartition` as an equitable partition of
`bilayerAdjMatrix G w₁ w₂` with `reducedBilayerMatrix` quotient. -/
theorem isEquitablePartition_bilayerAdjMatrix_of_semiRegular {L₁ L₂ : Type*} [Fintype L₁]
    [Fintype L₂] (G : SimpleGraph (L₁ ⊕ L₂)) {n₁₁ n₂₁ n₁₂ n₂₂ : ℕ} {w₁ w₂ : ℝ}
    (hn₁₁ : ∀ x : L₁, Nat.card {x' : L₁ // G.Adj (Sum.inl x) (Sum.inl x')} = n₁₁)
    (hn₂₁ : ∀ x : L₁, Nat.card {y' : L₂ // G.Adj (Sum.inl x) (Sum.inr y')} = n₂₁)
    (hn₁₂ : ∀ y : L₂, Nat.card {y' : L₂ // G.Adj (Sum.inr y) (Sum.inr y')} = n₁₂)
    (hn₂₂ : ∀ y : L₂, Nat.card {x' : L₁ // G.Adj (Sum.inr y) (Sum.inl x')} = n₂₂)
    (hd₁ : 0 < (n₁₁ : ℝ) * w₁ + (n₂₁ : ℝ) * w₂) (hd₂ : 0 < (n₁₂ : ℝ) * w₁ + (n₂₂ : ℝ) * w₂) :
    Matrix.IsEquitablePartition bilayerPartition
      (reducedBilayerMatrix (polarityFraction n₁₁ n₂₁ w₁ w₂) (polarityFraction n₁₂ n₂₂ w₁ w₂))
      (bilayerAdjMatrix G w₁ w₂) := by
  rw [isEquitablePartition_bilayerPartition_iff]; refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have h11 : (∑ x' : L₁, rawBilayerMatrix G w₁ w₂ (Sum.inl x) (Sum.inl x')) =
        (n₁₁ : ℝ) * w₁ := by
      simp only [rawBilayerMatrix_def, Matrix.of_apply, Sum.isLeft_inl, ↓reduceIte]
      rw [sum_ite_adj_eq_natCard_mul, hn₁₁ x]
    have h21 : (∑ y' : L₂, rawBilayerMatrix G w₁ w₂ (Sum.inl x) (Sum.inr y')) =
        (n₂₁ : ℝ) * w₂ := by
      simp only [rawBilayerMatrix_def, Matrix.of_apply, Sum.isLeft_inl, Sum.isLeft_inr,
        Bool.true_eq_false, ↓reduceIte]; rw [sum_ite_adj_eq_natCard_mul, hn₂₁ x]
    have htot : (∑ k : L₁ ⊕ L₂, rawBilayerMatrix G w₁ w₂ (Sum.inl x) k) =
        (n₁₁ : ℝ) * w₁ + (n₂₁ : ℝ) * w₂ := by rw [Fintype.sum_sum_type, h11, h21]
    simp only [bilayerAdjMatrix_apply, htot, ← Finset.sum_div, h11, h21,
      reducedBilayerMatrix_zero_zero, reducedBilayerMatrix_zero_one, polarityFraction_def]
    exact ⟨trivial, by field_simp [hd₁.ne']; ring⟩
  · have h12 : (∑ y' : L₂, rawBilayerMatrix G w₁ w₂ (Sum.inr y) (Sum.inr y')) =
        (n₁₂ : ℝ) * w₁ := by
      simp only [rawBilayerMatrix_def, Matrix.of_apply, Sum.isLeft_inr, ↓reduceIte]
      rw [sum_ite_adj_eq_natCard_mul, hn₁₂ y]
    have h22 : (∑ x' : L₁, rawBilayerMatrix G w₁ w₂ (Sum.inr y) (Sum.inl x')) =
        (n₂₂ : ℝ) * w₂ := by
      simp only [rawBilayerMatrix_def, Matrix.of_apply, Sum.isLeft_inr, Sum.isLeft_inl,
        Bool.false_eq_true, ↓reduceIte]; rw [sum_ite_adj_eq_natCard_mul, hn₂₂ y]
    have htot : (∑ k : L₁ ⊕ L₂, rawBilayerMatrix G w₁ w₂ (Sum.inr y) k) =
        (n₁₂ : ℝ) * w₁ + (n₂₂ : ℝ) * w₂ := by rw [Fintype.sum_sum_type, h22, h12, add_comm]
    simp only [bilayerAdjMatrix_apply, htot, ← Finset.sum_div, h22, h12,
      reducedBilayerMatrix_one_zero, reducedBilayerMatrix_one_one, polarityFraction_def]
    exact ⟨by field_simp [hd₂.ne']; ring, trivial⟩

/-- Positive degree counts and weights place `polarityFraction n₁ n₂ w₁ w₂` in `(0, 1)`. -/
theorem polarityFraction_mem_Ioo {n₁ n₂ : ℕ} {w₁ w₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) : polarityFraction n₁ n₂ w₁ w₂ ∈ Ioo (0 : ℝ) 1 := by
  rw [polarityFraction_def]
  have h1 : 0 < (n₁ : ℝ) * w₁ := mul_pos (Nat.cast_pos.mpr hn₁) hw₁
  have h2 : 0 < (n₂ : ℝ) * w₂ := mul_pos (Nat.cast_pos.mpr hn₂) hw₂
  exact ⟨div_pos h1 (add_pos h1 h2), (div_lt_one (add_pos h1 h2)).mpr (by linarith)⟩

/-- Interlayer degree dominance is equivalent to `2 * polarityFraction n₁ n₂ w₁ w₂ - 1 ≤ 0`. -/
theorem two_mul_polarityFraction_sub_one_nonpos_iff {n₁ n₂ : ℕ} {w₁ w₂ : ℝ}
    (hd : 0 < (n₁ : ℝ) * w₁ + (n₂ : ℝ) * w₂) :
    2 * polarityFraction n₁ n₂ w₁ w₂ - 1 ≤ 0 ↔ (n₁ : ℝ) * w₁ ≤ (n₂ : ℝ) * w₂ := by
  rw [polarityFraction_def]
  have hEq : 2 * ((n₁ : ℝ) * w₁ / ((n₁ : ℝ) * w₁ + (n₂ : ℝ) * w₂)) - 1 =
      ((n₁ : ℝ) * w₁ - (n₂ : ℝ) * w₂) / ((n₁ : ℝ) * w₁ + (n₂ : ℝ) * w₂) := by
    field_simp [hd.ne']; ring
  rw [hEq, div_nonpos_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.2]),
    fun h ↦ Or.inr ⟨by linarith, hd.le⟩⟩

/-- Every `reducedBilayerMatrix a b` fixes `1 : Fin 2 → ℝ`. -/
@[simp] theorem reducedBilayerMatrix_mulVec_one (a b : ℝ) :
    reducedBilayerMatrix a b *ᵥ 1 = 1 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Explicit `![1, 1]` eigenvector identity for `reducedBilayerMatrix a b`. -/
@[simp] theorem reducedBilayerMatrix_mulVec_ones (a b : ℝ) :
    reducedBilayerMatrix a b *ᵥ ![1, 1] = ![1, 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- For `a, b ∈ [0, 1]`, `reducedBilayerMatrix a b` is row-stochastic. -/
theorem reducedBilayerMatrix_mem_rowStochastic {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : reducedBilayerMatrix a b ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic]; refine ⟨fun i j ↦ ?_, reducedBilayerMatrix_mulVec_one a b⟩
  fin_cases i <;> fin_cases j <;> simp <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- Characteristic polynomial of `reducedBilayerMatrix a b`. -/
theorem charpoly_reducedBilayerMatrix (a b : ℝ) :
    (reducedBilayerMatrix a b).charpoly = (X - 1) * (X - C (laminarEigenvalue a b)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]; simp [laminarEigenvalue_def]; ring

/-- `laminarEigenvalue a b` is a root of `(reducedBilayerMatrix a b).charpoly`. -/
theorem isRoot_charpoly_reducedBilayerMatrix_laminarEigenvalue (a b : ℝ) :
    (reducedBilayerMatrix a b).charpoly.IsRoot (laminarEigenvalue a b) := by
  rw [IsRoot.def, charpoly_reducedBilayerMatrix]; simp

/-- For `a, b ∈ (0, 1)`, `laminarEigenvalue a b` lies strictly in `(-1, 1)`. -/
theorem laminarEigenvalue_mem_Ioo {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    laminarEigenvalue a b ∈ Ioo (-1 : ℝ) 1 := by
  rw [laminarEigenvalue_def]; exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

/-- Spectral retention under an equitable `bilayerPartition` on nonempty layers. -/
theorem charpoly_reducedBilayerMatrix_dvd {L₁ L₂ : Type*} [Fintype L₁] [DecidableEq L₁]
    [Nonempty L₁] [Fintype L₂] [DecidableEq L₂] [Nonempty L₂] {a b : ℝ}
    {W : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hEq : Matrix.IsEquitablePartition bilayerPartition (reducedBilayerMatrix a b) W) :
    (reducedBilayerMatrix a b).charpoly ∣ W.charpoly :=
  hEq.charpoly_dvd surjective_bilayerPartition

/-- Under an equitable `bilayerPartition`, `laminarEigenvalue a b` is a root of `W.charpoly`. -/
theorem isRoot_charpoly_laminarEigenvalue {L₁ L₂ : Type*} [Fintype L₁] [DecidableEq L₁]
    [Nonempty L₁] [Fintype L₂] [DecidableEq L₂] [Nonempty L₂] {a b : ℝ}
    {W : Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hEq : Matrix.IsEquitablePartition bilayerPartition (reducedBilayerMatrix a b) W) :
    W.charpoly.IsRoot (laminarEigenvalue a b) :=
  hEq.isRoot_charpoly surjective_bilayerPartition
    (isRoot_charpoly_reducedBilayerMatrix_laminarEigenvalue a b)

/-- Intertwining of `IOSystem.vectorField` along an equitable `bilayerPartition`. -/
theorem IOSystem.vectorField_lift_bilayerPartition {L₁ L₂ State Chan : Type*} [Fintype L₁]
    [Fintype L₂] [Fintype Chan] [DecidableEq Chan] (sys : IOSystem State Chan)
    {M : Chan → Matrix (Fin 2) (Fin 2) ℝ} {W : Chan → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hEq : ∀ k, Matrix.IsEquitablePartition bilayerPartition (M k) (W k))
    (x : Fin 2 × State → ℝ) :
    sys.vectorField W (fun p ↦ x (bilayerPartition p.1, p.2)) =
      fun p ↦ sys.vectorField M x (bilayerPartition p.1, p.2) := by
  have hin (u : L₁ ⊕ L₂) (j : Chan) :
      sys.inputVec W (fun p ↦ x (bilayerPartition p.1, p.2)) (u, j) =
        sys.inputVec M x (bilayerPartition u, j) := by
    simpa [IOSystem.inputVec_apply, Matrix.mulVec, dotProduct] using
      congr_fun ((hEq j).mulVec_comp (fun c ↦ sys.h (fun s ↦ x (c, s)) j)) u
  ext ⟨u, s⟩; simp [IOSystem.vectorField_apply, hin]

/-- Steady-state lifting along a simultaneously equitable `bilayerPartition`. -/
theorem IOSystem.isSteadyState_lift_bilayerPartition {L₁ L₂ State Chan : Type*} [Fintype L₁]
    [Fintype L₂] [Fintype Chan] [DecidableEq Chan] (sys : IOSystem State Chan)
    {M : Chan → Matrix (Fin 2) (Fin 2) ℝ} {W : Chan → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hEq : ∀ k, Matrix.IsEquitablePartition bilayerPartition (M k) (W k))
    {x : Fin 2 × State → ℝ} (hx : sys.IsSteadyState M x) :
    sys.IsSteadyState W (fun p ↦ x (bilayerPartition p.1, p.2)) := by
  rw [IOSystem.isSteadyState_iff, sys.vectorField_lift_bilayerPartition hEq]
  rw [IOSystem.isSteadyState_iff] at hx; ext ⟨u, s⟩; exact congr_fun hx (bilayerPartition u, s)

/-- Contrasting laminar steady-state lifting from `Fin 2` to `L₁ ⊕ L₂`. -/
theorem IOSystem.contrasting_steadyState_lift_reducedBilayerMatrix {L₁ L₂ State Chan : Type*}
    [Fintype L₁] [Fintype L₂] [Fintype Chan] [DecidableEq Chan] (sys : IOSystem State Chan)
    {a b : Chan → ℝ} {W : Chan → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hEq : ∀ k, Matrix.IsEquitablePartition bilayerPartition
      (reducedBilayerMatrix (a k) (b k)) (W k))
    {x : Fin 2 × State → ℝ} (hx : sys.IsSteadyState (fun k ↦ reducedBilayerMatrix (a k) (b k)) x)
    (hcontrast : (fun s ↦ x (0, s)) ≠ (fun s ↦ x (1, s))) :
    let xLift : (L₁ ⊕ L₂) × State → ℝ := fun p ↦ x (bilayerPartition p.1, p.2)
    sys.IsSteadyState W xLift ∧
      ∀ (u₁ : L₁) (u₂ : L₂),
        (fun s ↦ xLift (Sum.inl u₁, s)) ≠ (fun s ↦ xLift (Sum.inr u₂, s)) :=
  ⟨sys.isSteadyState_lift_bilayerPartition hEq hx, fun _ _ ↦ by simpa using hcontrast⟩

/-! ### 3. Cell-block products and simultaneous upper-triangularization -/

/-- Cellwise block-diagonal matrix `diag(Q_1, ..., Q_N)` on `Cell × Chan`. -/
def cellBlockDiag {Cell Chan R : Type*} [DecidableEq Cell] [Zero R]
    (Q : Cell → Matrix Chan Chan R) : Matrix (Cell × Chan) (Cell × Chan) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Q p.1 p.2 q.2 else 0

theorem cellBlockDiag_def {Cell Chan R : Type*} [DecidableEq Cell] [Zero R]
    (Q : Cell → Matrix Chan Chan R) :
    cellBlockDiag Q = Matrix.of fun p q ↦ if p.1 = q.1 then Q p.1 p.2 q.2 else 0 := by rfl

@[simp] theorem cellBlockDiag_apply {Cell Chan R : Type*} [DecidableEq Cell] [Zero R]
    (Q : Cell → Matrix Chan Chan R) (p q : Cell × Chan) :
    cellBlockDiag Q p q = if p.1 = q.1 then Q p.1 p.2 q.2 else 0 := by rfl

/-- Constant cell blocks identify `cellBlockDiag (fun _ ↦ M)` with `1 ⊗ₖ M`. -/
@[simp] theorem cellBlockDiag_const {Cell Chan R : Type*} [DecidableEq Cell] [MulZeroOneClass R]
    (M : Matrix Chan Chan R) :
    cellBlockDiag (fun _ : Cell ↦ M) = (1 : Matrix Cell Cell R) ⊗ₖ M := by
  ext ⟨u, i⟩ ⟨v, j⟩; by_cases huv : u = v <;> simp [Matrix.kroneckerMap_apply, huv]

/-- Entrywise product formula for `interwovenMatrix W * cellBlockDiag Q`. -/
@[simp] theorem interwovenMatrix_mul_cellBlockDiag_apply {Cell Chan R : Type*} [Fintype Cell]
    [DecidableEq Cell] [Fintype Chan] [DecidableEq Chan] [Semiring R]
    (W : Chan → Matrix Cell Cell R) (Q : Cell → Matrix Chan Chan R) (p q : Cell × Chan) :
    (interwovenMatrix W * cellBlockDiag Q) p q = W p.2 p.1 q.1 * Q q.1 p.2 q.2 := by
  rw [Matrix.mul_apply, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_eq_single q.1]
  · rw [Finset.sum_eq_single p.2]
    · simp
    · intro k _ hkp; simp [Ne.symm hkp]
    · intro hp; exact False.elim (hp (Finset.mem_univ p.2))
  · intro x _ hxq; exact Finset.sum_eq_zero fun k _ ↦ by simp [hxq]
  · intro hq; exact False.elim (hq (Finset.mem_univ q.1))

/-- Unimodular basis `[[1, 0], [1, 1]]` upper-triangularizing every `reducedBilayerMatrix a b`. -/
def quotientTriangMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
theorem quotientTriangMatrix_def : quotientTriangMatrix = Matrix.of ![![1, 0], ![1, 1]] := by rfl
@[simp] theorem quotientTriangMatrix_zero_zero : quotientTriangMatrix 0 0 = 1 := by rfl
@[simp] theorem quotientTriangMatrix_zero_one : quotientTriangMatrix 0 1 = 0 := by rfl
@[simp] theorem quotientTriangMatrix_one_zero : quotientTriangMatrix 1 0 = 1 := by rfl
@[simp] theorem quotientTriangMatrix_one_one : quotientTriangMatrix 1 1 = 1 := by rfl

/-- Explicit inverse `[[1, 0], [-1, 1]]` of `quotientTriangMatrix`. -/
def quotientTriangInv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 1]]
theorem quotientTriangInv_def : quotientTriangInv = Matrix.of ![![1, 0], ![-1, 1]] := by rfl
@[simp] theorem quotientTriangInv_zero_zero : quotientTriangInv 0 0 = 1 := by rfl
@[simp] theorem quotientTriangInv_zero_one : quotientTriangInv 0 1 = 0 := by rfl
@[simp] theorem quotientTriangInv_one_zero : quotientTriangInv 1 0 = -1 := by rfl
@[simp] theorem quotientTriangInv_one_one : quotientTriangInv 1 1 = 1 := by rfl

/-- Left inverse identity `quotientTriangInv * quotientTriangMatrix = 1`. -/
@[simp] theorem quotientTriangInv_mul_quotientTriangMatrix :
    quotientTriangInv * quotientTriangMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Right inverse identity `quotientTriangMatrix * quotientTriangInv = 1`. -/
@[simp] theorem quotientTriangMatrix_mul_quotientTriangInv :
    quotientTriangMatrix * quotientTriangInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Simultaneous upper-triangularization of `reducedBilayerMatrix a b` for all `a, b : ℝ`. -/
theorem quotientTriangInv_mul_reducedBilayerMatrix_mul (a b : ℝ) :
    quotientTriangInv * reducedBilayerMatrix a b * quotientTriangMatrix =
      Matrix.of ![![1, 1 - a], ![0, laminarEigenvalue a b]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, laminarEigenvalue_def] <;> ring

/-- Canonical index equivalence `Chan ⊕ Chan ≃ Fin 2 × Chan`. -/
def sumChanEquiv (Chan : Type*) : Chan ⊕ Chan ≃ Fin 2 × Chan where
  toFun := fun x ↦ Sum.casesOn x (fun i ↦ (0, i)) (fun i ↦ (1, i))
  invFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv := by rintro (i | i) <;> simp
  right_inv := by rintro ⟨c, i⟩; fin_cases c <;> simp

theorem sumChanEquiv_def (Chan : Type*) : (sumChanEquiv Chan : Chan ⊕ Chan → Fin 2 × Chan) =
    fun x ↦ Sum.casesOn x (fun i ↦ (0, i)) (fun i ↦ (1, i)) := by rfl
@[simp] theorem sumChanEquiv_inl {Chan : Type*} (i : Chan) :
    sumChanEquiv Chan (Sum.inl i) = (0, i) := by rfl
@[simp] theorem sumChanEquiv_inr {Chan : Type*} (i : Chan) :
    sumChanEquiv Chan (Sum.inr i) = (1, i) := by rfl
@[simp] theorem sumChanEquiv_symm_apply {Chan : Type*} (p : Fin 2 × Chan) :
    (sumChanEquiv Chan).symm p = if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2 := by rfl

private lemma kronecker_one_eq_interwovenMatrix {Cell Chan R : Type*} [Fintype Chan]
    [DecidableEq Chan] [Semiring R] (A : Matrix Cell Cell R) :
    A ⊗ₖ (1 : Matrix Chan Chan R) = interwovenMatrix fun _ : Chan ↦ A := by
  ext ⟨u, i⟩ ⟨v, j⟩; by_cases hij : i = j <;> simp [Matrix.kroneckerMap_apply, hij]

/-- Conjugating `reducedInterwovenMatrix a b * (1 ⊗ₖ M)` by `quotientTriangMatrix ⊗ₖ 1` produces a
block upper-triangular matrix with diagonal blocks `M` and `laminarDiag a b * M`. -/
theorem quotientTriang_conj_reducedInterwovenMatrix_mul {Chan : Type*} [Fintype Chan]
    [DecidableEq Chan] (a b : Chan → ℝ) (M : Matrix Chan Chan ℝ) :
    (quotientTriangInv ⊗ₖ (1 : Matrix Chan Chan ℝ)) *
      (reducedInterwovenMatrix a b * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M)) *
      (quotientTriangMatrix ⊗ₖ (1 : Matrix Chan Chan ℝ)) =
      Matrix.reindex (sumChanEquiv Chan) (sumChanEquiv Chan)
        (Matrix.fromBlocks M (Matrix.diagonal (fun k ↦ 1 - a k) * M) 0
          (laminarDiag a b * M)) := by
  have hcomm : ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M) *
      (quotientTriangMatrix ⊗ₖ (1 : Matrix Chan Chan ℝ)) =
      (quotientTriangMatrix ⊗ₖ (1 : Matrix Chan Chan ℝ)) *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  have hprod : (quotientTriangInv ⊗ₖ (1 : Matrix Chan Chan ℝ)) *
      (reducedInterwovenMatrix a b * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M)) *
      (quotientTriangMatrix ⊗ₖ (1 : Matrix Chan Chan ℝ)) =
      interwovenMatrix
        (fun k ↦ quotientTriangInv * reducedBilayerMatrix (a k) (b k) * quotientTriangMatrix) *
        cellBlockDiag (fun _ : Fin 2 ↦ M) := by
    calc _ = ((quotientTriangInv ⊗ₖ 1) * reducedInterwovenMatrix a b *
            (quotientTriangMatrix ⊗ₖ 1)) * (1 ⊗ₖ M) := by
          simp only [Matrix.mul_assoc]; rw [hcomm]
      _ = _ := by
          rw [← cellBlockDiag_const, reducedInterwovenMatrix_def,
            kronecker_one_eq_interwovenMatrix, kronecker_one_eq_interwovenMatrix,
            interwovenMatrix_mul, interwovenMatrix_mul]
  rw [hprod]; ext ⟨c₁, i⟩ ⟨c₂, j⟩
  rw [interwovenMatrix_mul_cellBlockDiag_apply, quotientTriangInv_mul_reducedBilayerMatrix_mul]
  fin_cases c₁ <;> fin_cases c₂ <;>
    simp [Matrix.diagonal_mul, laminarDiag_def, laminarEigenvalue_def]

private lemma charpoly_conj_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (hUV : U * V = 1) (X : Matrix n n ℝ) :
    (V * X * U).charpoly = X.charpoly := by
  rw [Matrix.charpoly_mul_comm (V * X) U, ← Matrix.mul_assoc, hUV, Matrix.one_mul]

private lemma quotientTriangMatrix_kronecker_one_mul_inv {Chan : Type*} [Fintype Chan]
    [DecidableEq Chan] : (quotientTriangMatrix ⊗ₖ (1 : Matrix Chan Chan ℝ)) *
      (quotientTriangInv ⊗ₖ (1 : Matrix Chan Chan ℝ)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, quotientTriangMatrix_mul_quotientTriangInv, Matrix.one_mul,
    Matrix.one_kronecker_one]

private lemma quotientTriangInv_kronecker_one_mul_matrix {Chan : Type*} [Fintype Chan]
    [DecidableEq Chan] : (quotientTriangInv ⊗ₖ (1 : Matrix Chan Chan ℝ)) *
      (quotientTriangMatrix ⊗ₖ (1 : Matrix Chan Chan ℝ)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, quotientTriangInv_mul_quotientTriangMatrix, Matrix.one_mul,
    Matrix.one_kronecker_one]

/-- Characteristic polynomial factorization of `reducedInterwovenMatrix a b * (1 ⊗ₖ M)`. -/
theorem charpoly_reducedInterwovenMatrix_mul_one_kronecker {Chan : Type*} [Fintype Chan]
    [DecidableEq Chan] (a b : Chan → ℝ) (M : Matrix Chan Chan ℝ) :
    (reducedInterwovenMatrix a b * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M)).charpoly =
      M.charpoly * (laminarDiag a b * M).charpoly := by
  rw [← charpoly_conj_of_mul_eq_one quotientTriangMatrix_kronecker_one_mul_inv,
    quotientTriang_conj_reducedInterwovenMatrix_mul, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₂₁]

/-- Real spectrum decomposition of `reducedInterwovenMatrix a b * (1 ⊗ₖ M)`. -/
theorem spectrum_reducedInterwovenMatrix_mul_one_kronecker {Chan : Type*} [Fintype Chan]
    [DecidableEq Chan] (a b : Chan → ℝ) (M : Matrix Chan Chan ℝ) :
    spectrum ℝ (reducedInterwovenMatrix a b * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M)) =
      spectrum ℝ M ∪ spectrum ℝ (laminarDiag a b * M) := by
  ext μ; simp only [Set.mem_union, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_reducedInterwovenMatrix_mul_one_kronecker, Polynomial.eval_mul, mul_eq_zero]

/-- Characteristic polynomial factorization of `-1 + reducedInterwovenMatrix a b * (1 ⊗ₖ M)`. -/
theorem charpoly_neg_one_add_reducedInterwovenMatrix_mul_one_kronecker {Chan : Type*}
    [Fintype Chan] [DecidableEq Chan] (a b : Chan → ℝ) (M : Matrix Chan Chan ℝ) :
    (-1 + reducedInterwovenMatrix a b * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M)).charpoly =
      (-1 + M).charpoly * (-1 + laminarDiag a b * M).charpoly := by
  let U := quotientTriangMatrix ⊗ₖ (1 : Matrix Chan Chan ℝ)
  let V := quotientTriangInv ⊗ₖ (1 : Matrix Chan Chan ℝ)
  let K := reducedInterwovenMatrix a b * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M)
  rw [← charpoly_conj_of_mul_eq_one quotientTriangMatrix_kronecker_one_mul_inv]
  have hconj : V * (-1 + K) * U = Matrix.reindex (sumChanEquiv Chan) (sumChanEquiv Chan)
      (Matrix.fromBlocks (-1 + M) (Matrix.diagonal (fun k ↦ 1 - a k) * M) 0
        (-1 + laminarDiag a b * M)) := by
    have hexp : V * (-1 + K) * U = -(V * U) + V * K * U := by
      simp [Matrix.mul_add, Matrix.add_mul]
    rw [hexp, quotientTriangInv_kronecker_one_mul_matrix]
    dsimp [K]; rw [quotientTriang_conj_reducedInterwovenMatrix_mul]
    ext ⟨c₁, i⟩ ⟨c₂, j⟩; fin_cases c₁ <;> fin_cases c₂ <;> simp [Matrix.one_apply]
  change (V * (-1 + K) * U).charpoly = _
  rw [hconj, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]

/-- Real spectrum decomposition of `-1 + reducedInterwovenMatrix a b * (1 ⊗ₖ M)`. -/
theorem spectrum_neg_one_add_reducedInterwovenMatrix_mul_one_kronecker {Chan : Type*}
    [Fintype Chan] [DecidableEq Chan] (a b : Chan → ℝ) (M : Matrix Chan Chan ℝ) :
    spectrum ℝ (-1 + reducedInterwovenMatrix a b * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M)) =
      spectrum ℝ (-1 + M) ∪ spectrum ℝ (-1 + laminarDiag a b * M) := by
  ext μ; simp only [Set.mem_union, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_neg_one_add_reducedInterwovenMatrix_mul_one_kronecker, Polynomial.eval_mul,
    mul_eq_zero]

/-! ### 4. Irreducibility of interwoven cell-block products -/

private lemma exists_pos_path_of_step {n V : Type*} [Quiver V] {A : Matrix n n ℝ}
    (hA : A.IsIrreducible) (f : n → V) (i j : n)
    (hstep : ∀ {a b : n}, 0 < A a b → ∃ q : Quiver.Path (f a) (f b), 0 < q.length) :
    ∃ q : Quiver.Path (f i) (f j), 0 < q.length := by
  let := Matrix.toQuiver A
  have hwalk : ∀ {k : n} (p : Quiver.Path i k),
      0 < p.length → ∃ q : Quiver.Path (f i) (f k), 0 < q.length := by
    intro k p hlen; induction p with
    | nil => simp at hlen
    | @cons a b rest e ih =>
      obtain ⟨qe, hqe⟩ := hstep e.down
      cases rest with
      | nil => exact ⟨qe, hqe⟩
      | cons _ _ => obtain ⟨qp, hqp⟩ := ih (by simp); exact ⟨qp.comp qe, by simp; omega⟩
  obtain ⟨π, hπ⟩ := hA.connected i j; exact hwalk π hπ

private lemma exists_out_edge_of_isIrreducible {n : Type*} {A : Matrix n n ℝ}
    (hA : A.IsIrreducible) (i : n) : ∃ j : n, 0 < A i j := by
  let := Matrix.toQuiver A; obtain ⟨p, hp⟩ := hA.connected i i
  have hfirst : ∀ {k : n} (q : Quiver.Path i k), 0 < q.length → ∃ j : n, 0 < A i j := by
    intro k q hlen; induction q with
    | nil => simp at hlen
    | @cons a b rest e ih =>
      cases rest with | nil => exact ⟨b, e.down⟩ | cons _ _ => exact ih (by simp)
  exact hfirst p hp

private lemma exists_in_edge_of_isIrreducible {n : Type*} {A : Matrix n n ℝ}
    (hA : A.IsIrreducible) (j : n) : ∃ i : n, 0 < A i j := by
  let := Matrix.toQuiver A; obtain ⟨p, hp⟩ := hA.connected j j
  cases p with | nil => simp at hp | @cons a _ _ e => exact ⟨a, e.down⟩

/-- If every `W c` and every `Q u` is irreducible, and either every `W c` or every `Q u` has
positive diagonal, then `interwovenMatrix W * cellBlockDiag Q` is irreducible. -/
theorem isIrreducible_interwovenMatrix_mul_cellBlockDiag {Cell Chan : Type*} [Fintype Cell]
    [DecidableEq Cell] [Fintype Chan] [DecidableEq Chan] {W : Chan → Matrix Cell Cell ℝ}
    {Q : Cell → Matrix Chan Chan ℝ} (hW : ∀ c, (W c).IsIrreducible)
    (hQ : ∀ u, (Q u).IsIrreducible) (hdiag : (∀ c u, 0 < W c u u) ∨ (∀ u c, 0 < Q u c c)) :
    (interwovenMatrix W * cellBlockDiag Q).IsIrreducible := by
  refine ⟨fun p q ↦ by
    rw [interwovenMatrix_mul_cellBlockDiag_apply]
    exact mul_nonneg ((hW p.2).nonneg p.1 q.1) ((hQ q.1).nonneg p.2 q.2), ?_⟩
  let := Matrix.toQuiver (interwovenMatrix W * cellBlockDiag Q)
  have mkEdge {p q : Cell × Chan} (hw : 0 < W p.2 p.1 q.1) (hq : 0 < Q q.1 p.2 q.2) :
      ∃ γ : Quiver.Path p q, 0 < γ.length :=
    ⟨Quiver.Path.nil.cons (PLift.up (by
      rw [interwovenMatrix_mul_cellBlockDiag_apply]; exact mul_pos hw hq)), by simp⟩
  rw [Quiver.isSStronglyConnected_iff]; rintro ⟨u, i⟩ ⟨v, j⟩
  rcases hdiag with hWdiag | hQdiag
  · have hchan (y : Cell) (c₁ c₂ : Chan) : ∃ γ : Quiver.Path (y, c₁) (y, c₂), 0 < γ.length :=
      exists_pos_path_of_step (hQ y) (fun k ↦ (y, k)) c₁ c₂
        fun {a b} hab ↦ mkEdge (hWdiag a y) hab
    obtain ⟨q₁, hq₁⟩ := exists_pos_path_of_step (hW i) (fun w ↦ (w, i)) u v fun {x y} hxy ↦ by
      obtain ⟨i', hi'⟩ := exists_out_edge_of_isIrreducible (hQ y) i
      obtain ⟨qe, hqe⟩ := mkEdge (p := (x, i)) (q := (y, i')) hxy hi'
      obtain ⟨qc, _⟩ := hchan y i' i; exact ⟨qe.comp qc, by simp; omega⟩
    obtain ⟨q₂, _⟩ := hchan v i j; exact ⟨q₁.comp q₂, by simp; omega⟩
  · have hcell (c : Chan) (x₁ x₂ : Cell) : ∃ γ : Quiver.Path (x₁, c) (x₂, c), 0 < γ.length :=
      exists_pos_path_of_step (hW c) (fun w ↦ (w, c)) x₁ x₂
        fun {x y} hxy ↦ mkEdge hxy (hQdiag y c)
    obtain ⟨q₁, hq₁⟩ := hcell i u v
    obtain ⟨q₂, _⟩ := exists_pos_path_of_step (hQ v) (fun k ↦ (v, k)) i j fun {a b} hab ↦ by
      obtain ⟨x, hx⟩ := exists_in_edge_of_isIrreducible (hW a) v
      obtain ⟨qc, hqc⟩ := hcell a v x
      obtain ⟨qe, _⟩ := mkEdge (p := (x, a)) (q := (v, b)) hx hab
      exact ⟨qc.comp qe, by simp; omega⟩
    exact ⟨q₁.comp q₂, by simp; omega⟩

private lemma isIrreducible_reducedBilayerMatrix_of_mem_Ioo {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) : (reducedBilayerMatrix a b).IsIrreducible := by
  have hpos (i j : Fin 2) : 0 < reducedBilayerMatrix a b i j := by
    fin_cases i <;> fin_cases j <;> simp <;> linarith [ha.1, ha.2, hb.1, hb.2]
  refine ⟨fun i j ↦ (hpos i j).le, ?_⟩
  let := Matrix.toQuiver (reducedBilayerMatrix a b); rw [Quiver.isSStronglyConnected_iff]
  exact fun i j ↦ ⟨Quiver.Path.nil.cons (PLift.up (hpos i j)), by simp⟩

/-- Unconditional irreducibility of `reducedInterwovenMatrix a b * cellBlockDiag Q` when
`a c, b c ∈ (0, 1)` and `Q 0, Q 1` are irreducible. -/
theorem isIrreducible_reducedInterwovenMatrix_mul_cellBlockDiag {Chan : Type*} [Fintype Chan]
    [DecidableEq Chan] {a b : Chan → ℝ} (hab : ∀ c, a c ∈ Ioo (0 : ℝ) 1 ∧ b c ∈ Ioo (0 : ℝ) 1)
    {Q : Fin 2 → Matrix Chan Chan ℝ} (hQ : (Q 0).IsIrreducible ∧ (Q 1).IsIrreducible) :
    (reducedInterwovenMatrix a b * cellBlockDiag Q).IsIrreducible := by
  rw [reducedInterwovenMatrix_def]
  refine isIrreducible_interwovenMatrix_mul_cellBlockDiag
    (fun c ↦ isIrreducible_reducedBilayerMatrix_of_mem_Ioo (hab c).1 (hab c).2)
    (fun u ↦ by fin_cases u; exacts [hQ.1, hQ.2]) (Or.inl fun c u ↦ ?_)
  fin_cases u <;> simp [(hab c).1.1, (hab c).2.1]

private lemma isIrreducible_swap_fin_two :
    (Matrix.of ![![(0 : ℝ), 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducible := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, ?_⟩
  let := Matrix.toQuiver S; rw [Quiver.isSStronglyConnected_iff]
  have h01 : (0 : ℝ) < S 0 1 := by simp [S]
  have h10 : (0 : ℝ) < S 1 0 := by simp [S]
  intro i j; fin_cases i <;> fin_cases j
  · exact ⟨(Quiver.Path.nil.cons (PLift.up h01)).cons (PLift.up h10),
      by rw [Quiver.Path.length_cons]; exact Nat.zero_lt_succ _⟩
  · exact ⟨Quiver.Path.nil.cons (PLift.up h01),
      by rw [Quiver.Path.length_cons]; exact Nat.zero_lt_succ _⟩
  · exact ⟨Quiver.Path.nil.cons (PLift.up h10),
      by rw [Quiver.Path.length_cons]; exact Nat.zero_lt_succ _⟩
  · exact ⟨(Quiver.Path.nil.cons (PLift.up h10)).cons (PLift.up h01),
      by rw [Quiver.Path.length_cons]; exact Nat.zero_lt_succ _⟩

/-- Bipartite zero-diagonal irreducible `W` and `Q` can yield reducible `P * Q`. -/
theorem exists_reducible_interwovenMatrix_mul_cellBlockDiag :
    ∃ (W Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ c, (W c).IsIrreducible) ∧ (∀ u, (Q u).IsIrreducible) ∧
      ¬ (interwovenMatrix W * cellBlockDiag Q).IsIrreducible := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  refine ⟨fun _ ↦ S, fun _ ↦ S, fun _ ↦ isIrreducible_swap_fin_two,
    fun _ ↦ isIrreducible_swap_fin_two, fun hirr ↦ ?_⟩
  let M := interwovenMatrix (fun _ : Fin 2 ↦ S) * cellBlockDiag (fun _ : Fin 2 ↦ S)
  let := Matrix.toQuiver M
  have hclosed : ∀ {q : Fin 2 × Fin 2} (p : Quiver.Path ((0 : Fin 2), (0 : Fin 2)) q),
      q.1 = q.2 := by
    intro q p; induction p with
    | nil => rfl
    | @cons a b _ e ih =>
      have he : 0 < S a.1 b.1 * S a.2 b.2 :=
        (interwovenMatrix_mul_cellBlockDiag_apply (fun _ : Fin 2 ↦ S) (fun _ : Fin 2 ↦ S) a b) ▸
          e.down
      rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩; dsimp at ih he
      subst ih; fin_cases a₁ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp [S] at he ⊢
  obtain ⟨π, _⟩ := hirr.connected (0, 0) (0, 1); exact zero_ne_one (hclosed π)

/-! ### 5. Auxiliary Jacobian conjugations and laminar pattern convergence -/

/-- Jacobian `-1 + P * diag(DT(z_1), ..., DT(z_N))` of `auxiliaryVectorField W T` at `z`. -/
def auxiliaryJacobian {Cell Chan : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Chan]
    [DecidableEq Chan] (W : Chan → Matrix Cell Cell ℝ) (DT : (Chan → ℝ) → Matrix Chan Chan ℝ)
    (z : Cell × Chan → ℝ) : Matrix (Cell × Chan) (Cell × Chan) ℝ :=
  -1 + interwovenMatrix W * cellBlockDiag fun i ↦ DT (fun j ↦ z (i, j))

theorem auxiliaryJacobian_def {Cell Chan : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Chan]
    [DecidableEq Chan] (W : Chan → Matrix Cell Cell ℝ) (DT : (Chan → ℝ) → Matrix Chan Chan ℝ)
    (z : Cell × Chan → ℝ) : auxiliaryJacobian W DT z =
      -1 + interwovenMatrix W * cellBlockDiag fun i ↦ DT (fun j ↦ z (i, j)) := by rfl

@[simp] theorem auxiliaryJacobian_apply {Cell Chan : Type*} [Fintype Cell] [DecidableEq Cell]
    [Fintype Chan] [DecidableEq Chan] (W : Chan → Matrix Cell Cell ℝ)
    (DT : (Chan → ℝ) → Matrix Chan Chan ℝ) (z : Cell × Chan → ℝ) (p q : Cell × Chan) :
    auxiliaryJacobian W DT z p q =
      -(if p = q then 1 else 0) + W p.2 p.1 q.1 * DT (fun j ↦ z (q.1, j)) p.2 q.2 := by
  simp [auxiliaryJacobian_def, Matrix.one_apply]

/-- At `homogeneousVec Cell u₀`, `auxiliaryJacobian` reduces to
`-1 + interwovenMatrix W * (1 ⊗ₖ DT u₀)`. -/
@[simp] theorem auxiliaryJacobian_homogeneousVec {Cell Chan : Type*} [Fintype Cell]
    [DecidableEq Cell] [Fintype Chan] [DecidableEq Chan] (W : Chan → Matrix Cell Cell ℝ)
    (DT : (Chan → ℝ) → Matrix Chan Chan ℝ) (u₀ : Chan → ℝ) :
    auxiliaryJacobian W DT (homogeneousVec Cell u₀) =
      -1 + interwovenMatrix W * ((1 : Matrix Cell Cell ℝ) ⊗ₖ DT u₀) := by
  rw [auxiliaryJacobian_def]; simp

/-- Exact Fréchet derivative of `auxiliaryVectorField W T` at any state `z`. -/
theorem hasFDerivAt_auxiliaryVectorField {Cell Chan : Type*} [Fintype Cell] [DecidableEq Cell]
    [Fintype Chan] [DecidableEq Chan] (W : Chan → Matrix Cell Cell ℝ)
    {T : (Chan → ℝ) → Chan → ℝ} {DT : (Chan → ℝ) → Matrix Chan Chan ℝ} {z : Cell × Chan → ℝ}
    (hT : ∀ i : Cell, HasFDerivAt T
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (DT (fun j ↦ z (i, j)))))
      (fun j ↦ z (i, j))) :
    HasFDerivAt (auxiliaryVectorField W T)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (auxiliaryJacobian W DT z))) z := by
  let Q : Cell → Matrix Chan Chan ℝ := fun i ↦ DT (fun j ↦ z (i, j))
  let L_Q : (Cell × Chan → ℝ) →L[ℝ] (Cell × Chan → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (cellBlockDiag Q))
  have hstack : HasFDerivAt (stackedTransfer Cell T) L_Q z := by
    have hpi : L_Q = ContinuousLinearMap.pi fun p ↦
        (ContinuousLinearMap.proj (R := ℝ) p).comp L_Q := by ext v p; rfl
    rw [hpi]; refine hasFDerivAt_pi.mpr fun ⟨i, j⟩ ↦ ?_
    let sl : (Cell × Chan → ℝ) →L[ℝ] (Chan → ℝ) :=
      ContinuousLinearMap.pi fun c ↦ ContinuousLinearMap.proj (i, c)
    have hcoord := (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp z
      ((hT i).comp z sl.hasFDerivAt)
    refine (hcoord.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [sl])).congr_fderiv
      ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, L_Q,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      cellBlockDiag_apply, sl, ContinuousLinearMap.pi_apply]
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_eq_single i]
    · simp [Q]
    · intro k _ hki; exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  let L_P : (Cell × Chan → ℝ) →L[ℝ] (Cell × Chan → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (interwovenMatrix W))
  have haux : HasFDerivAt (auxiliaryMap W T) (L_P.comp L_Q) z :=
    (L_P.hasFDerivAt.comp z hstack).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [auxiliaryMap_def, L_P, Matrix.toLin'_apply])
  refine ((((hasFDerivAt_id z).neg).add haux).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [auxiliaryVectorField_def])).congr_fderiv ?_
  ext v p; simp [auxiliaryJacobian_def, L_P, L_Q, Q, Matrix.toLin'_apply, Matrix.mulVec_mulVec]

private lemma one_kronecker_diag_conj_auxiliaryJacobian {Cell Chan : Type*} [Fintype Cell]
    [DecidableEq Cell] [Fintype Chan] [DecidableEq Chan] (W : Chan → Matrix Cell Cell ℝ)
    (DT : (Chan → ℝ) → Matrix Chan Chan ℝ) (z : Cell × Chan → ℝ) {s : Chan → ℝ}
    (hs : ∀ i, s i * s i = 1) :
    ((1 : Matrix Cell Cell ℝ) ⊗ₖ Matrix.diagonal s) * auxiliaryJacobian W DT z *
      ((1 : Matrix Cell Cell ℝ) ⊗ₖ Matrix.diagonal s) =
      -1 + interwovenMatrix W *
        cellBlockDiag fun i ↦ Matrix.diagonal s * DT (fun j ↦ z (i, j)) * Matrix.diagonal s := by
  let D := Matrix.diagonal s
  let S := (1 : Matrix Cell Cell ℝ) ⊗ₖ D
  have hDD : D * D = 1 := by
    dsimp [D]; rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext i; exact hs i
  have hSS : S * S = 1 := by
    dsimp [S]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hDD, Matrix.one_kronecker_one]
  have hS_diag : S = Matrix.diagonal fun p : Cell × Chan ↦ s p.2 := by
    ext ⟨u, i⟩ ⟨v, j⟩; by_cases huv : u = v <;> by_cases hij : i = j <;>
      simp [S, D, Matrix.kroneckerMap_apply, Prod.ext_iff, huv, hij]
  have hexp : S * auxiliaryJacobian W DT z * S =
      -(S * S) + S * (interwovenMatrix W * cellBlockDiag fun i ↦ DT (fun j ↦ z (i, j))) * S := by
    simp [auxiliaryJacobian_def, Matrix.mul_add, Matrix.add_mul]
  change S * auxiliaryJacobian W DT z * S = _
  rw [hexp, hSS]; congr 1; ext ⟨u, i⟩ ⟨v, j⟩
  simp only [hS_diag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    interwovenMatrix_mul_cellBlockDiag_apply]
  ring

/-- Conjugating `auxiliaryJacobian W DT z` by `1 ⊗ₖ altSignDiag r` conjugates each block `DT(z_i)`
by `altSignDiag r`. -/
theorem altSignDiag_conj_auxiliaryJacobian {Cell : Type*} [Fintype Cell] [DecidableEq Cell]
    {r : ℕ} (W : Fin r → Matrix Cell Cell ℝ) (DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ)
    (z : Cell × Fin r → ℝ) :
    ((1 : Matrix Cell Cell ℝ) ⊗ₖ altSignDiag r) * auxiliaryJacobian W DT z *
      ((1 : Matrix Cell Cell ℝ) ⊗ₖ altSignDiag r) =
      -1 + interwovenMatrix W *
        cellBlockDiag fun i ↦ altSignDiag r * DT (fun j ↦ z (i, j)) * altSignDiag r := by
  rw [altSignDiag_def]
  refine one_kronecker_diag_conj_auxiliaryJacobian W DT z fun i ↦ ?_
  rw [← pow_add, show i.val + 1 + (i.val + 1) = 2 * (i.val + 1) by omega, pow_mul]; norm_num

/-- `laminarSignSmall` is symmetric. -/
@[simp] theorem transpose_laminarSignSmall : laminarSignSmallᵀ = laminarSignSmall := by
  rw [laminarSignSmall_def, Matrix.diagonal_transpose]

/-- `laminarSignSmall` is an involution. -/
@[simp] theorem laminarSignSmall_mul_self : laminarSignSmall * laminarSignSmall = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Competitive-to-cooperative sign conjugation of `reducedBilayerMatrix a b` by
`laminarSignSmall = diag(-1, 1)`. -/
theorem laminarSignSmall_conj_reducedBilayerMatrix (a b : ℝ) :
    laminarSignSmall * reducedBilayerMatrix a b * laminarSignSmall =
      Matrix.of ![![a, -(1 - a)], ![-(1 - b), b]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Competitive-to-cooperative conjugation of `-1 + reducedInterwovenMatrix a b * cellBlockDiag Q`
by `laminarSignSmall ⊗ₖ 1`. -/
theorem laminarSignSmall_conj_reducedAuxiliaryJacobian {Chan : Type*} [Fintype Chan]
    [DecidableEq Chan] (a b : Chan → ℝ) (Q : Fin 2 → Matrix Chan Chan ℝ) :
    (laminarSignSmall ⊗ₖ (1 : Matrix Chan Chan ℝ)) *
      (-1 + reducedInterwovenMatrix a b * cellBlockDiag Q) *
      (laminarSignSmall ⊗ₖ (1 : Matrix Chan Chan ℝ)) =
      -1 + interwovenMatrix
        (fun k ↦ laminarSignSmall * reducedBilayerMatrix (a k) (b k) * laminarSignSmall) *
        cellBlockDiag Q := by
  let R := laminarSignSmall ⊗ₖ (1 : Matrix Chan Chan ℝ)
  have hRR : R * R = 1 := by
    dsimp [R]; rw [← Matrix.mul_kronecker_mul, laminarSignSmall_mul_self, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hR_diag : R = Matrix.diagonal fun p : Fin 2 × Chan ↦ (![-1, 1] : Fin 2 → ℝ) p.1 := by
    ext ⟨c₁, i⟩ ⟨c₂, j⟩; by_cases hc : c₁ = c₂ <;> by_cases hij : i = j <;>
      simp [R, Matrix.kroneckerMap_apply, Prod.ext_iff, hc, hij]
  have hexp : R * (-1 + reducedInterwovenMatrix a b * cellBlockDiag Q) * R =
      -(R * R) + R * (reducedInterwovenMatrix a b * cellBlockDiag Q) * R := by
    simp [Matrix.mul_add, Matrix.add_mul]
  rw [hexp, hRR]; congr 1; ext ⟨c₁, i⟩ ⟨c₂, j⟩
  simp only [hR_diag, Matrix.diagonal_mul, Matrix.mul_diagonal, reducedInterwovenMatrix_def,
    interwovenMatrix_mul_cellBlockDiag_apply, laminarSignSmall_def]
  ring

/-- Off-diagonal row-sum formula for the `laminarSignSmall ⊗ₖ 1`-conjugated reduced Jacobian at a
homogeneous intracellular block `1 ⊗ₖ K`. -/
theorem offDiag_rowSum_laminarSignSmall_conj_const {Chan : Type*} [Fintype Chan]
    [DecidableEq Chan] (a b : Chan → ℝ) (K : Matrix Chan Chan ℝ) (i : Chan) :
    let J := (laminarSignSmall ⊗ₖ (1 : Matrix Chan Chan ℝ)) *
      (-1 + reducedInterwovenMatrix a b * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ K)) *
      (laminarSignSmall ⊗ₖ (1 : Matrix Chan Chan ℝ))
    (∑ q ∈ Finset.univ.erase (0, i), J (0, i) q =
      -(1 - a i) * K i i + (2 * a i - 1) * ∑ j ∈ Finset.univ.erase i, K i j) ∧
    (∑ q ∈ Finset.univ.erase (1, i), J (1, i) q =
      -(1 - b i) * K i i + (2 * b i - 1) * ∑ j ∈ Finset.univ.erase i, K i j) := by
  intro J
  have hJ : J = -1 + interwovenMatrix
      (fun k ↦ laminarSignSmall * reducedBilayerMatrix (a k) (b k) * laminarSignSmall) *
      cellBlockDiag (fun _ : Fin 2 ↦ K) := by
    dsimp [J]; rw [← cellBlockDiag_const, laminarSignSmall_conj_reducedAuxiliaryJacobian]
  have hrow : ∀ c : Fin 2, ∑ q ∈ Finset.univ.erase (c, i), J (c, i) q =
      (∑ c' : Fin 2, ∑ j : Chan, J (c, i) (c', j)) - J (c, i) (c, i) := fun c ↦ by
    rw [← Finset.sum_product, Finset.univ_product_univ,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (c, i))]; ring
  have hsumK : ∀ x : ℝ, (∑ j : Chan, x * K i j) =
      x * K i i + x * ∑ j ∈ Finset.univ.erase i, K i j := fun x ↦ by
    rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add]
  refine ⟨?_, ?_⟩
  · rw [hrow 0, hJ, Fin.sum_univ_two]
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Prod.mk.injEq, true_and,
      zero_ne_one, false_and, ↓reduceIte, interwovenMatrix_mul_cellBlockDiag_apply,
      laminarSignSmall_conj_reducedBilayerMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, zero_add, neg_zero]
    rw [hsumK (a i), hsumK (-(1 - a i))]; ring
  · rw [hrow 1, hJ, Fin.sum_univ_two]
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Prod.mk.injEq, true_and,
      one_ne_zero, false_and, ↓reduceIte, interwovenMatrix_mul_cellBlockDiag_apply,
      laminarSignSmall_conj_reducedBilayerMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, zero_add, neg_zero]
    rw [hsumK (-(1 - b i)), hsumK (b i)]; ring

/-- When `K` is entrywise non-positive and `a i ≤ 1 / 2`, `b i ≤ 1 / 2` for all `i`, all
off-diagonal row sums of the transformed homogeneous reduced Jacobian are nonnegative. -/
theorem offDiag_rowSum_nonneg_laminarSignSmall_conj_const {Chan : Type*} [Fintype Chan]
    [DecidableEq Chan] {a b : Chan → ℝ} (hab : ∀ i, a i ≤ 1 / 2 ∧ b i ≤ 1 / 2)
    {K : Matrix Chan Chan ℝ} (hK : ∀ i j, K i j ≤ 0) (p : Fin 2 × Chan) :
    0 ≤ ∑ q ∈ Finset.univ.erase p,
      ((laminarSignSmall ⊗ₖ (1 : Matrix Chan Chan ℝ)) *
        (-1 + reducedInterwovenMatrix a b * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ K)) *
        (laminarSignSmall ⊗ₖ (1 : Matrix Chan Chan ℝ))) p q := by
  rcases p with ⟨c, i⟩
  obtain ⟨h0, h1⟩ := offDiag_rowSum_laminarSignSmall_conj_const a b K i
  have hsum_le : ∑ j ∈ Finset.univ.erase i, K i j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hK i j
  have hKii : K i i ≤ 0 := hK i i
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc with rfl | rfl
  · rw [h0]; nlinarith [(hab i).1]
  · rw [h1]; nlinarith [(hab i).2]

/-- Two-channel (`Fin 2`) counterexample showing that even under uniformly negative competitive
`K`, `a k, b k ∈ (0, 1 / 2]`, and `(1 - laminarDiag a b * K).det < 0`, the transformed reduced
Jacobian fails `Matrix.IsMetzler` because intra-cell off-diagonal entries `a_i K_{i j}` are
strictly negative. -/
theorem exists_not_isMetzler_transformedReducedJacobian_fin_two :
    ∃ (a b : Fin 2 → ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k, a k ∈ Ioo (0 : ℝ) 1 ∧ a k ≤ 1 / 2 ∧ b k ∈ Ioo (0 : ℝ) 1 ∧ b k ≤ 1 / 2) ∧
      HasSignPatternS2 K ∧ (1 - laminarDiag a b * K).det < 0 ∧
      ¬ ((laminarSignSmall ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          (-1 + reducedInterwovenMatrix a b * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ K)) *
          (laminarSignSmall ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))).IsMetzler := by
  let a : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-4, -4], ![-4, -4]]
  refine ⟨a, a, K, fun _ ↦ by dsimp [a]; constructor <;> norm_num, ?_, ?_, ?_⟩
  · rw [hasSignPatternS2_iff]; refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [K],
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [K], ?_⟩⟩
    let := Matrix.toQuiver (-K); rw [Quiver.isSStronglyConnected_iff]
    exact fun i j ↦ ⟨Quiver.Path.nil.cons (PLift.up (by
      fin_cases i <;> fin_cases j <;> norm_num [K])),
      by rw [Quiver.Path.length_cons]; exact Nat.zero_lt_succ _⟩
  · rw [Matrix.det_fin_two]; norm_num [a, K, laminarDiag_def, laminarEigenvalue_def]
  · rw [← cellBlockDiag_const, laminarSignSmall_conj_reducedAuxiliaryJacobian]
    intro hM
    have h01 := hM ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) (by decide)
    rw [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
      interwovenMatrix_mul_cellBlockDiag_apply] at h01
    norm_num [laminarSignSmall_conj_reducedBilayerMatrix, a, K] at h01

/-- Pure interlayer polarity (`a = 0, b = 0`): when `Q 0, Q 1` have uniformly non-positive
competitive sign structure and nonzero diagonals, the transformed reduced Jacobian satisfies
`Matrix.IsIrreducibleMetzler`. -/
theorem isIrreducibleMetzler_transformedReducedJacobian_pureInterlayer {Chan : Type*}
    [Fintype Chan] [DecidableEq Chan] {Q : Fin 2 → Matrix Chan Chan ℝ}
    (hQ : ∀ c, HasSignPatternS2 (Q c)) (hdiag : ∀ c i, Q c i i ≠ 0) :
    ((laminarSignSmall ⊗ₖ (1 : Matrix Chan Chan ℝ)) *
      (-1 + reducedInterwovenMatrix 0 0 * cellBlockDiag Q) *
      (laminarSignSmall ⊗ₖ (1 : Matrix Chan Chan ℝ))).IsIrreducibleMetzler := by
  rw [laminarSignSmall_conj_reducedAuxiliaryJacobian,
    Matrix.isIrreducibleMetzler_iff_exists_add_smul_one_isIrreducible]
  refine ⟨1, zero_le_one, ?_⟩
  have hshift : -1 + interwovenMatrix
        (fun k : Chan ↦ laminarSignSmall * reducedBilayerMatrix ((0 : Chan → ℝ) k)
          ((0 : Chan → ℝ) k) * laminarSignSmall) *
        cellBlockDiag Q + (1 : ℝ) • (1 : Matrix (Fin 2 × Chan) (Fin 2 × Chan) ℝ) =
      interwovenMatrix (fun _ : Chan ↦ Matrix.of ![![(0 : ℝ), 1], ![1, 0]]) *
        cellBlockDiag fun c ↦ -Q c := by
    ext ⟨c₁, i⟩ ⟨c₂, j⟩
    simp only [Matrix.add_apply, one_smul, Pi.zero_apply,
      interwovenMatrix_mul_cellBlockDiag_apply, laminarSignSmall_conj_reducedBilayerMatrix,
      sub_zero, Matrix.neg_apply]
    fin_cases c₁ <;> fin_cases c₂ <;> simp
  rw [hshift]
  refine isIrreducible_interwovenMatrix_mul_cellBlockDiag (fun _ ↦ isIrreducible_swap_fin_two)
    (fun c ↦ (hasSignPatternS2_iff.mp (hQ c)).2) (Or.inr fun c i ↦ ?_)
  have hlt : Q c i i < 0 := lt_of_le_of_ne ((hasSignPatternS2_iff.mp (hQ c)).1 i i) (hdiag c i)
  simp [hlt]

/-- Single-channel (`Unique Chan`) polarity: whenever `a k < 1`, `b k < 1`, and `Q c k k < 0`, the
transformed reduced Jacobian satisfies `Matrix.IsIrreducibleMetzler`. -/
theorem isIrreducibleMetzler_transformedReducedJacobian_singleChannel {Chan : Type*}
    [Fintype Chan] [DecidableEq Chan] [Unique Chan] {a b : Chan → ℝ}
    (hab : ∀ k, a k < 1 ∧ b k < 1) {Q : Fin 2 → Matrix Chan Chan ℝ} (hQ : ∀ c k, Q c k k < 0) :
    ((laminarSignSmall ⊗ₖ (1 : Matrix Chan Chan ℝ)) *
      (-1 + reducedInterwovenMatrix a b * cellBlockDiag Q) *
      (laminarSignSmall ⊗ₖ (1 : Matrix Chan Chan ℝ))).IsIrreducibleMetzler := by
  rw [laminarSignSmall_conj_reducedAuxiliaryJacobian]
  let J := -1 + interwovenMatrix
    (fun k ↦ laminarSignSmall * reducedBilayerMatrix (a k) (b k) * laminarSignSmall) *
    cellBlockDiag Q
  have hoff_pos : ∀ p q : Fin 2 × Chan, p ≠ q → 0 < J p q := by
    rintro ⟨c₁, i⟩ ⟨c₂, j⟩ hpq; cases Subsingleton.elim i j
    have hc : c₁ ≠ c₂ := fun h ↦ hpq (Prod.ext h rfl)
    have h1 := (hab i).1; have h2 := (hab i).2; have hq0 := hQ 0 i; have hq1 := hQ 1 i
    fin_cases c₁ <;> fin_cases c₂ <;>
      simp [J, laminarSignSmall_conj_reducedBilayerMatrix] at hc ⊢ <;> nlinarith
  exact Matrix.isIrreducibleMetzler_of_pos_offDiag hoff_pos

/-- Perron–Frobenius unstable cone theorem: every irreducible Metzler matrix on a nonempty finite
index type admitting a positive real characteristic root possesses a strictly positive eigenvector
with a strictly positive real eigenvalue. -/
theorem exists_pos_eigenvector_of_isIrreducibleMetzler {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsIrreducibleMetzler)
    (hμ : ∃ μ > 0, M.charpoly.IsRoot μ) :
    ∃ (ρ : ℝ) (v : ι → ℝ), 0 < ρ ∧ (∀ p, 0 < v p) ∧ M *ᵥ v = ρ • v := by
  obtain ⟨μ, hμ_pos, hμ_root⟩ := hμ
  obtain ⟨c, _, hA_irr⟩ := Matrix.isIrreducibleMetzler_iff_exists_add_smul_one_isIrreducible.mp hM
  let A : Matrix ι ι ℝ := M + c • 1
  obtain ⟨r, hr_pos, v, hv_pos, hAv⟩ := hA_irr.exists_mulVec_eq_smul
  obtain ⟨r₀, _, hspec, w, hw_nn, hw_ne, hAw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg hA_irr.nonneg
  rw [hA_irr.eq_of_mulVec_eq_smul_of_nonneg hv_pos hAv hw_nn hw_ne hAw] at hspec
  have hμA : μ + c ∈ spectrum ℝ A := by
    have hμM : μ ∈ spectrum ℝ M := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ_root
    rw [spectrum.mem_iff] at hμM ⊢; convert hμM using 2
    simp only [A, Algebra.algebraMap_eq_smul_one, add_smul]; abel
  have hrootA : A.charpoly.IsRoot (μ + c) := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμA
  have hrootC : (A.map Complex.ofReal).charpoly.IsRoot ((μ + c : ℝ) : ℂ) := by
    change Polynomial.eval (Complex.ofRealHom (μ + c)) ((A.map Complex.ofRealHom).charpoly) = 0
    rw [Matrix.charpoly_map, Polynomial.eval_map_apply]; simp [Polynomial.IsRoot.def.mp hrootA]
  have hle_spec : (‖((μ + c : ℝ) : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← hspec, spectralRadius_eq_of_unital]
    exact le_biSup (fun z : ℂ ↦ (‖z‖₊ : ℝ≥0∞))
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootC)
  have hnorm : (‖((μ + c : ℝ) : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal |μ + c| := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ENNReal.ofReal_le_ofReal_iff hr_pos.le] at hle_spec
  have hμc_le : μ + c ≤ r := (le_abs_self _).trans hle_spec
  refine ⟨r - c, v, by linarith, hv_pos, ?_⟩
  have hexp : M *ᵥ v + c • v = r • v := by
    simpa [A, Matrix.add_mulVec, Matrix.smul_mulVec] using hAv
  ext p; have hp := congr_fun hexp p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
  linarith

/-- Whenever `(1 - laminarDiag a b * K).det < 0`, `-1 + reducedInterwovenMatrix a b * (1 ⊗ₖ K)`
has a strictly positive real characteristic root. -/
theorem exists_pos_root_charpoly_reducedAuxiliaryJacobian {Chan : Type*} [Fintype Chan]
    [DecidableEq Chan] {a b : Chan → ℝ} {K : Matrix Chan Chan ℝ}
    (hdet : (1 - laminarDiag a b * K).det < 0) :
    ∃ μ > 0,
      (-1 + reducedInterwovenMatrix a b * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ K)).charpoly.IsRoot
        μ := by
  let B := laminarDiag a b * K
  let p := (-1 + B).charpoly
  have hne : Nonempty Chan := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; rw [Matrix.det_isEmpty] at hdet; linarith
  have hp0 : p.eval 0 < 0 := by
    dsimp [p]; rw [Matrix.eval_charpoly]
    have hmat : Matrix.scalar Chan (0 : ℝ) - (-1 + B) = 1 - B := by
      ext i j; simp [sub_eq_add_neg, add_comm]
    rwa [hmat]
  have hmonic : p.Monic := Matrix.charpoly_monic (-1 + B)
  have hdeg : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Nat.cast_pos,
      Matrix.charpoly_natDegree_eq_dim]; exact Fintype.card_pos
  have htend : Tendsto (fun x : ℝ ↦ p.eval x) atTop atTop :=
    p.tendsto_atTop_of_leadingCoeff_nonneg hdeg (by rw [hmonic.leadingCoeff]; norm_num)
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend 1).exists_forall_of_atTop
  let x₁ : ℝ := max N 1
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; positivity
  obtain ⟨μ, hμ_Icc, hμ_eq⟩ := intermediate_value_Icc hx₁_pos.le p.continuousOn
    ⟨hp0.le, by linarith [hN x₁ (le_max_left N 1)]⟩
  have hμ_eval : (-1 + laminarDiag a b * K).charpoly.eval μ = 0 := hμ_eq
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by rw [h0] at hμ_eval; dsimp [p, B] at hp0; linarith
  refine ⟨μ, lt_of_le_of_ne hμ_Icc.1 hμ_ne.symm, ?_⟩
  rw [Polynomial.IsRoot.def, charpoly_neg_one_add_reducedInterwovenMatrix_mul_one_kronecker,
    Polynomial.eval_mul, hμ_eval, mul_zero]

private lemma involutive_monotone_branch {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F G : (ι → ℝ) → (ι → ℝ)} (hFG : ∀ z, F z = -z + G z) (hF_c1 : ContDiff ℝ 1 F)
    {JF : (ι → ℝ) → Matrix ι ι ℝ}
    (hJF : ∀ z, HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' (JF z))) z)
    {zStar : ι → ℝ} (hFz : F zStar = 0) {M : ℝ} (hG_bdd : ∀ z p, |G z p| ≤ M)
    (hzStar_bdd : ∀ p, |zStar p| ≤ M) {S : Matrix ι ι ℝ} (hSS : S * S = 1)
    (hS_abs : ∀ x p, |(S *ᵥ x) p| = |x p|)
    (hJS : ∀ w, (S * JF (S *ᵥ w) * S).IsIrreducibleMetzler) {ρ : ℝ} {v : ι → ℝ}
    (hρ_pos : 0 < ρ) (hv_pos : ∀ p, 0 < v p) (hSv : (S * JF zStar * S) *ᵥ v = ρ • v) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁,
      ∃ (z : ℝ → (ι → ℝ)) (zInf : ι → ℝ),
        z 0 = zStar + ε • (S *ᵥ v) ∧ (∀ t ∈ Ici (0 : ℝ), HasDerivAt z (F (z t)) t) ∧
        (∀ δ : ℝ → (ι → ℝ), δ 0 = zStar + ε • (S *ᵥ v) →
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (F (δ t)) (Ici 0) t) → EqOn δ z (Ici 0)) ∧
        (∀ p, StrictMonoOn (fun t ↦ (S *ᵥ z t) p) (Ici 0)) ∧
        Tendsto z atTop (𝓝 zInf) ∧ F zInf = 0 ∧ ∀ p, (S *ᵥ zStar) p < (S *ᵥ zInf) p := by
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  have hS_inv : ∀ x, S *ᵥ (S *ᵥ x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, hSS, Matrix.one_mulVec]
  let LS : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' S)
  let g : (ι → ℝ) → (ι → ℝ) := fun w ↦ S *ᵥ F (S *ᵥ w)
  have hg_c1 : ContDiff ℝ 1 g := LS.contDiff.comp (hF_c1.comp LS.contDiff)
  have hg_fd : ∀ w, HasFDerivAt g
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (S * JF (S *ᵥ w) * S))) w := fun w ↦
    (LS.hasFDerivAt.comp w ((hJF (S *ᵥ w)).comp w LS.hasFDerivAt)).congr_fderiv
      (by ext u p; simp [LS, Matrix.toLin'_apply, Matrix.mulVec_mulVec])
  let wStar := S *ᵥ zStar
  have hgwStar : g wStar = 0 := by simp [g, wStar, hS_inv, hFz]
  have hslope_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ p : ι, 0 < t⁻¹ * g (wStar + t • v) p := by
    rw [Filter.eventually_all]; intro p
    have hdline : HasDerivAt (fun t : ℝ ↦ wStar + t • v) v 0 :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add wStar).congr_deriv (one_smul ℝ v)
    have hg_at0 : HasFDerivAt g
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (S * JF zStar * S)))
        (wStar + (0 : ℝ) • v) := by simpa [wStar, hS_inv] using hg_fd wStar
    let projP : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj p
    have hcomp1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hg_at0 hdline
    have hcomp2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) projP.hasFDerivAt hcomp1
    have hdg : HasDerivAt (fun t : ℝ ↦ g (wStar + t • v) p) (ρ * v p) 0 :=
      hcomp2.congr_deriv (by
        simp only [projP, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, hSv, Pi.smul_apply, smul_eq_mul])
    filter_upwards [(hasDerivAt_iff_tendsto_slope_zero.mp hdg).eventually
      (Ioi_mem_nhds (mul_pos hρ_pos (hv_pos p)))] with t ht
    simpa [hgwStar, smul_eq_mul] using ht
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hslope_ev)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hzStar_bdd p₀)
  let B : ℝ := 2 * M + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hgb : g (wStar + B • (1 : ι → ℝ)) ≤ 0 := fun p ↦ by
    have hexp : g (wStar + B • 1) p =
        -(wStar + B • (1 : ι → ℝ)) p + (S *ᵥ G (S *ᵥ (wStar + B • 1))) p := by
      dsimp [g]; rw [hFG, Matrix.mulVec_add, Matrix.mulVec_neg, hS_inv]; rfl
    rw [hexp]
    have h1 : -M ≤ wStar p := (abs_le.mp (by rw [hS_abs]; exact hzStar_bdd p)).1
    have h2 : (S *ᵥ G (S *ᵥ (wStar + B • 1))) p ≤ M :=
      (le_abs_self _).trans (by rw [hS_abs]; exact hG_bdd _ p)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply]
    dsimp [B]; linarith
  refine ⟨min δ₁ (B / (1 + ‖v‖)), lt_min hδ₁_pos (div_pos hB_pos (by positivity)), fun ε hε ↦ ?_⟩
  have hε_δ₁ : ε < δ₁ := hε.2.trans_le (min_le_left _ _)
  have hεv_le : ∀ p, ε * v p ≤ B := fun p ↦ by
    have hmul := (lt_div_iff₀ (show (0 : ℝ) < 1 + ‖v‖ by positivity)).mp
      (hε.2.trans_le (min_le_right _ _))
    have hvp : v p ≤ ‖v‖ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_le_pi_norm v p)
    nlinarith [norm_nonneg v, hε.1, mul_le_mul_of_nonneg_left hvp hε.1.le]
  have hg₀ : ∀ p, 0 < g (wStar + ε • v) p := fun p ↦
    pos_of_mul_pos_right
      (hδ₁ (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hε.1]; exact hε_δ₁)
        (Set.mem_compl_singleton_iff.mpr hε.1.ne') p) (inv_nonneg.mpr hε.1.le)
  have hw₀_mem : wStar + ε • v ∈ Icc wStar (wStar + B • (1 : ι → ℝ)) :=
    ⟨fun p ↦ by simp [mul_nonneg hε.1.le (hv_pos p).le], fun p ↦ by simp [hεv_le p]⟩
  obtain ⟨w, hw0, hw_sol, huniq, hsm, wInf, _, htend, hgwInf, hlt_inf⟩ :=
    ODE.existsUnique_globalForward_strict_tendsto_of_isIrreducibleMetzler isOpen_univ convex_univ
      hg_c1.contDiffOn (fun u _ ↦ hg_fd u) (fun u _ ↦ hJS u) (subset_univ _)
      (by rw [hgwStar]) hgb hw₀_mem (fun p ↦ (hg₀ p).le) (fun h0 ↦ (hg₀ p₀).ne' (congr_fun h0 p₀))
  refine ⟨fun t ↦ S *ᵥ w t, S *ᵥ wInf, ?_, ?_, ?_, ?_, (LS.continuous.tendsto wInf).comp htend,
      ?_, ?_⟩
  · dsimp only; rw [hw0, Matrix.mulVec_add, Matrix.mulVec_smul, hS_inv]
  · intro t ht
    exact (LS.hasFDerivAt.comp_hasDerivAt t (hw_sol t ht).2).congr_deriv
      (by simp [LS, Matrix.toLin'_apply, g, hS_inv])
  · intro δ hδ0 hδ t ht
    have hSδ0 : S *ᵥ δ 0 = wStar + ε • v := by
      rw [hδ0, Matrix.mulVec_add, Matrix.mulVec_smul, hS_inv]
    have hEq := huniq (fun s ↦ S *ᵥ δ s) hSδ0 (fun s hs ↦ ⟨trivial,
      (LS.hasFDerivAt.comp_hasDerivWithinAt s (hδ s hs)).congr_deriv
        (by simp [LS, Matrix.toLin'_apply, g, hS_inv])⟩) ht
    simpa [hS_inv] using congrArg (S *ᵥ ·) hEq
  · intro p; simpa [hS_inv] using hsm p
  · simpa [g, hS_inv] using congrArg (S *ᵥ ·) hgwInf
  · intro p; rw [hS_inv]
    have hw0p : w 0 p = wStar p + ε * v p := by simp [hw0]
    exact (lt_add_of_pos_right (wStar p) (mul_pos hε.1 (hv_pos p))).trans
      (hw0p ▸ hlt_inf 0 le_rfl p)

/-- **Existence and monotone convergence to contrasting laminar equilibria in the reduced
auxiliary ODE**: under bounded `C¹` transfer kinetics `T` (`T u₀ = u₀`) with competitive sign
structure, polarity-driven determinant instability `(1 - laminarDiag a b * DT u₀).det < 0`, and
either single-channel polarity (`r = 1`, `a k, b k ∈ [0, 1)`) or pure interlayer polarity
(`a = 0, b = 0`, `DT u i i ≠ 0`), both perturbed initial states `z* ± ε • (L *ᵥ v)` admit unique
global forward solutions on `[0, ∞)` converging monotonically in `L`-coordinates to distinct
laminar equilibria `zInfPos, zInfNeg` with `zInf (0, j) ≠ zInf (1, j)` for every channel `j`. -/
theorem exists_laminar_convergence_reduced {r : ℕ} {T : (Fin r → ℝ) → Fin r → ℝ}
    {DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ} (hT_c1 : ContDiff ℝ 1 T)
    (hDT : ∀ u, HasFDerivAt T (LinearMap.toContinuousLinearMap (Matrix.toLin' (DT u))) u)
    (hT_bdd : ∃ M ≥ 0, ∀ u, ‖T u‖ ≤ M) {u₀ : Fin r → ℝ} (hu₀ : T u₀ = u₀)
    (hcomp : IsCompetitiveTransfer DT Set.univ) {a b : Fin r → ℝ}
    (hinstab : (1 - laminarDiag a b * DT u₀).det < 0)
    (hpol : (r = 1 ∧ ∀ k, a k ∈ Ico (0 : ℝ) 1 ∧ b k ∈ Ico (0 : ℝ) 1) ∨
      (a = 0 ∧ b = 0 ∧ ∀ u i, DT u i i ≠ 0)) :
    let W_red : Fin r → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ reducedBilayerMatrix (a k) (b k)
    let zStar : Fin 2 × Fin r → ℝ := homogeneousVec (Fin 2) u₀
    ∃ (L : Matrix (Fin 2 × Fin r) (Fin 2 × Fin r) ℝ) (v : Fin 2 × Fin r → ℝ) (ε₀ : ℝ),
      L * L = 1 ∧ (∀ p, 0 < v p) ∧ 0 < ε₀ ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        (∃ (zPos : ℝ → (Fin 2 × Fin r → ℝ)) (zInfPos : Fin 2 × Fin r → ℝ),
          zPos 0 = zStar + ε • (L *ᵥ v) ∧
          (∀ t ∈ Ici (0 : ℝ), HasDerivAt zPos (auxiliaryVectorField W_red T (zPos t)) t) ∧
          (∀ δ : ℝ → (Fin 2 × Fin r → ℝ), δ 0 = zStar + ε • (L *ᵥ v) →
            (∀ t ∈ Ici (0 : ℝ),
              HasDerivWithinAt δ (auxiliaryVectorField W_red T (δ t)) (Ici 0) t) →
            EqOn δ zPos (Ici 0)) ∧
          (∀ p, StrictMonoOn (fun t ↦ (L *ᵥ zPos t) p) (Ici 0)) ∧
          Tendsto zPos atTop (𝓝 zInfPos) ∧ auxiliaryMap W_red T zInfPos = zInfPos ∧
          (∀ j : Fin r, zInfPos (0, j) ≠ zInfPos (1, j)) ∧
        ∃ (zNeg : ℝ → (Fin 2 × Fin r → ℝ)) (zInfNeg : Fin 2 × Fin r → ℝ),
          zNeg 0 = zStar - ε • (L *ᵥ v) ∧
          (∀ t ∈ Ici (0 : ℝ), HasDerivAt zNeg (auxiliaryVectorField W_red T (zNeg t)) t) ∧
          (∀ δ : ℝ → (Fin 2 × Fin r → ℝ), δ 0 = zStar - ε • (L *ᵥ v) →
            (∀ t ∈ Ici (0 : ℝ),
              HasDerivWithinAt δ (auxiliaryVectorField W_red T (δ t)) (Ici 0) t) →
            EqOn δ zNeg (Ici 0)) ∧
          (∀ p, StrictAntiOn (fun t ↦ (L *ᵥ zNeg t) p) (Ici 0)) ∧
          Tendsto zNeg atTop (𝓝 zInfNeg) ∧ auxiliaryMap W_red T zInfNeg = zInfNeg ∧
          (∀ j : Fin r, zInfNeg (0, j) ≠ zInfNeg (1, j)) ∧ zInfPos ≠ zInfNeg) := by
  intro W_red zStar
  have hne_r : Nonempty (Fin r) := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; rw [Matrix.det_isEmpty] at hinstab
    linarith
  obtain ⟨s, hs_sq, hDS2⟩ : ∃ s : Fin r → ℝ, (∀ i, s i * s i = 1) ∧
      ∀ u, HasSignPatternS2 (Matrix.diagonal s * DT u * Matrix.diagonal s) := by
    rcases isCompetitiveTransfer_iff.mp hcomp with hS1 | hS2
    · refine ⟨fun i ↦ (-1 : ℝ) ^ (i.val + 1), fun i ↦ ?_, fun u ↦ ?_⟩
      · rw [← pow_add, show i.val + 1 + (i.val + 1) = 2 * (i.val + 1) by omega, pow_mul]; norm_num
      · rw [← altSignDiag_def, hasSignPatternS2_altSignDiag_conj_iff]; exact hS1 u trivial
    · exact ⟨fun _ ↦ 1, fun _ ↦ mul_one 1,
        fun u ↦ by simpa [Matrix.diagonal_one] using hS2 u trivial⟩
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal s
  have hDD : D * D = 1 := by
    dsimp [D]; rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext i; exact hs_sq i
  let L : Matrix (Fin 2 × Fin r) (Fin 2 × Fin r) ℝ := laminarSignSmall ⊗ₖ D
  have hLL : L * L = 1 := by
    dsimp [L]; rw [← Matrix.mul_kronecker_mul, laminarSignSmall_mul_self, hDD,
      Matrix.one_kronecker_one]
  have hL_apply : ∀ (x : Fin 2 × Fin r → ℝ) (c : Fin 2) (j : Fin r),
      (L *ᵥ x) (c, j) = (![-1, 1] : Fin 2 → ℝ) c * s j * x (c, j) := fun x c j ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (c, j)]
    · simp [L, D, Matrix.kroneckerMap_apply, mul_assoc]
    · rintro ⟨c', j'⟩ hne; by_cases hc : c = c'
      · subst hc; have hj : j ≠ j' := fun h ↦ hne (Prod.ext rfl h.symm)
        simp [L, D, Matrix.kroneckerMap_apply, hj]
      · simp [L, Matrix.kroneckerMap_apply, hc]
  have hL_abs : ∀ (x : Fin 2 × Fin r → ℝ) (p : Fin 2 × Fin r), |(L *ᵥ x) p| = |x p| := by
    rintro x ⟨c, j⟩
    have hc_abs : |![(-1 : ℝ), 1] c| = 1 := by fin_cases c <;> norm_num
    have hsj_abs : |s j| = 1 := by
      have hsq : |s j| * |s j| = 1 := by rw [← abs_mul, hs_sq j, abs_one]
      nlinarith [abs_nonneg (s j)]
    rw [hL_apply, abs_mul, abs_mul, hc_abs, hsj_abs, one_mul, one_mul]
  let F := auxiliaryVectorField W_red T
  have hF_c1 : ContDiff ℝ 1 F := by
    have hst : ContDiff ℝ 1 (stackedTransfer (Fin 2) T) := by
      rw [funext (stackedTransfer_def (Fin 2) T)]
      exact contDiff_pi.mpr fun ⟨c, j⟩ ↦
        (contDiff_apply ℝ _ j).comp
          (hT_c1.comp (contDiff_pi.mpr fun l ↦ contDiff_apply ℝ _ (c, l)))
    let LP : (Fin 2 × Fin r → ℝ) →L[ℝ] (Fin 2 × Fin r → ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.toLin' (interwovenMatrix W_red))
    have hvf_eq : F = fun z ↦ -z + LP (stackedTransfer (Fin 2) T z) := by
      ext z p; simp [F, auxiliaryMap_def, LP, Matrix.toLin'_apply]
    rw [hvf_eq]; exact contDiff_id.neg.add (LP.contDiff.comp hst)
  let J_R : (Fin 2 × Fin r → ℝ) → Matrix (Fin 2 × Fin r) (Fin 2 × Fin r) ℝ :=
    fun w ↦ L * auxiliaryJacobian W_red DT (L *ᵥ w) * L
  have hJR_irr : ∀ w, (J_R w).IsIrreducibleMetzler := fun w ↦ by
    have hfac1 : L = (laminarSignSmall ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ D) := by
      dsimp [L]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hfac2 : L = ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ D) *
        (laminarSignSmall ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) := by
      dsimp [L]; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hJR_eq : J_R w = (laminarSignSmall ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *
        (-1 + reducedInterwovenMatrix a b *
          cellBlockDiag fun c ↦ D * DT (fun j ↦ (L *ᵥ w) (c, j)) * D) *
        (laminarSignSmall ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) := by
      calc J_R w
          = (laminarSignSmall ⊗ₖ 1) * (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ D) *
              auxiliaryJacobian W_red DT (L *ᵥ w) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ D)) *
              (laminarSignSmall ⊗ₖ 1) := by
            dsimp [J_R]; nth_rw 1 [hfac1]; nth_rw 2 [hfac2]; simp only [Matrix.mul_assoc]
        _ = _ := by
            dsimp [D]; rw [one_kronecker_diag_conj_auxiliaryJacobian W_red DT (L *ᵥ w) hs_sq,
              reducedInterwovenMatrix_def]
    rw [hJR_eq]
    rcases hpol with ⟨hr1, hab⟩ | ⟨rfl, rfl, hdiag_ne⟩
    · subst hr1
      refine isIrreducibleMetzler_transformedReducedJacobian_singleChannel
        (fun k ↦ ⟨(hab k).1.2, (hab k).2.2⟩) fun c k ↦ ?_
      obtain ⟨j, hj⟩ := exists_out_edge_of_isIrreducible
        (hasSignPatternS2_iff.mp (hDS2 (fun l ↦ (L *ᵥ w) (c, l)))).2 k
      rw [Subsingleton.elim j k, Matrix.neg_apply] at hj; linarith
    · refine isIrreducibleMetzler_transformedReducedJacobian_pureInterlayer
        (fun c ↦ hDS2 _) fun c i ↦ ?_
      simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hsi : s i * DT (fun j ↦ (L *ᵥ w) (c, j)) i i * s i =
          (s i * s i) * DT (fun j ↦ (L *ᵥ w) (c, j)) i i := by ring
      rw [hsi, hs_sq i, one_mul]; exact hdiag_ne _ i
  have hFzStar : F zStar = 0 := by
    simp only [F, zStar, auxiliaryVectorField_def]
    rw [auxiliaryMap_homogeneousVec (fun k ↦ reducedBilayerMatrix_mulVec_one (a k) (b k)), hu₀,
      neg_add_cancel]
  have hL_inv : ∀ x, L *ᵥ (L *ᵥ x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, hLL, Matrix.one_mulVec]
  let wStar := L *ᵥ zStar
  have hJR_wStar : J_R wStar = L * auxiliaryJacobian W_red DT zStar * L := by
    dsimp [J_R, wStar]; rw [hL_inv]
  have hroot_JR : ∃ μ > 0, (L * auxiliaryJacobian W_red DT zStar * L).charpoly.IsRoot μ := by
    obtain ⟨μ, hμ_pos, hμ_root⟩ := exists_pos_root_charpoly_reducedAuxiliaryJacobian hinstab
    refine ⟨μ, hμ_pos, ?_⟩
    rw [charpoly_conj_of_mul_eq_one hLL]
    simpa [zStar, W_red, reducedInterwovenMatrix_def] using hμ_root
  obtain ⟨ρ, v, hρ_pos, hv_pos, hJv⟩ :=
    exists_pos_eigenvector_of_isIrreducibleMetzler (hJR_wStar ▸ hJR_irr wStar) hroot_JR
  obtain ⟨M, _, hM⟩ := hT_bdd
  have hab_Icc : ∀ k : Fin r, a k ∈ Icc (0 : ℝ) 1 ∧ b k ∈ Icc (0 : ℝ) 1 := fun k ↦ by
    rcases hpol with ⟨_, hk⟩ | ⟨rfl, rfl, _⟩
    · exact ⟨⟨(hk k).1.1, (hk k).1.2.le⟩, ⟨(hk k).2.1, (hk k).2.2.le⟩⟩
    · simp
  have haux_bdd : ∀ (z : Fin 2 × Fin r → ℝ) (p : Fin 2 × Fin r),
      |auxiliaryMap W_red T z p| ≤ M := by
    rintro z ⟨c, j⟩
    have hnn := (Matrix.mem_rowStochastic.mp
      (reducedBilayerMatrix_mem_rowStochastic (hab_Icc j).1 (hab_Icc j).2)).1
    have hrow : ∑ k : Fin 2, W_red j c k = 1 := by
      simpa [W_red, Matrix.mulVec, dotProduct] using
        congr_fun (reducedBilayerMatrix_mulVec_one (a j) (b j)) c
    rw [auxiliaryMap_apply]
    calc |∑ k : Fin 2, W_red j c k * T (fun l ↦ z (k, l)) j|
        ≤ ∑ k : Fin 2, |W_red j c k * T (fun l ↦ z (k, l)) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 2, W_red j c k * |T (fun l ↦ z (k, l)) j| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hnn c k)]
      _ ≤ ∑ k : Fin 2, W_red j c k * M := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (T _) j).trans (hM _)) (hnn c k)
      _ = M := by rw [← Finset.sum_mul, hrow, one_mul]
  have hzStar_bdd : ∀ p : Fin 2 × Fin r, |zStar p| ≤ M := fun ⟨_, j⟩ ↦ by
    dsimp [zStar]; rw [homogeneousVec_apply, ← hu₀, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (T u₀) j).trans (hM u₀)
  have hFG : ∀ z, F z = -z + auxiliaryMap W_red T z := fun z ↦ by
    dsimp [F]; rw [auxiliaryVectorField_def]
  have hJF : ∀ z, HasFDerivAt F
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (auxiliaryJacobian W_red DT z))) z :=
    fun z ↦ hasFDerivAt_auxiliaryVectorField W_red fun _ ↦ hDT _
  obtain ⟨ε₁, hε₁_pos, hBranchPos⟩ := involutive_monotone_branch hFG hF_c1 hJF hFzStar haux_bdd
    hzStar_bdd hLL hL_abs hJR_irr hρ_pos hv_pos hJv
  have hnegLL : (-L) * (-L) = 1 := by simp [hLL]
  have hneg_abs : ∀ (x : Fin 2 × Fin r → ℝ) (p : Fin 2 × Fin r), |((-L) *ᵥ x) p| = |x p| :=
    fun x p ↦ by rw [Matrix.neg_mulVec, Pi.neg_apply, abs_neg, hL_abs]
  have hnegJR (u : Fin 2 × Fin r → ℝ) :
      ((-L) * auxiliaryJacobian W_red DT ((-L) *ᵥ u) * (-L)).IsIrreducibleMetzler := by
    have heq : (-L) * auxiliaryJacobian W_red DT ((-L) *ᵥ u) * (-L) = J_R (-u) := by
      dsimp [J_R]; rw [Matrix.neg_mulVec, ← Matrix.mulVec_neg]; simp
    rw [heq]; exact hJR_irr (-u)
  have hnegJv : ((-L) * auxiliaryJacobian W_red DT zStar * (-L)) *ᵥ v = ρ • v := by
    simpa using hJv
  obtain ⟨ε₂, hε₂_pos, hBranchNeg⟩ := involutive_monotone_branch hFG hF_c1 hJF hFzStar haux_bdd
    hzStar_bdd hnegLL hneg_abs hnegJR hρ_pos hv_pos hnegJv
  refine ⟨L, v, min ε₁ ε₂, hLL, hv_pos, lt_min hε₁_pos hε₂_pos, fun ε hε ↦ ?_⟩
  have hcontrast : ∀ z : Fin 2 × Fin r → ℝ,
      ((∀ p, wStar p < (L *ᵥ z) p) ∨ (∀ p, (L *ᵥ z) p < wStar p)) →
      ∀ j : Fin r, z (0, j) ≠ z (1, j) := by
    intro z hz j hEq
    have h0 : wStar (0, j) = -s j * u₀ j := by simp [wStar, zStar, hL_apply]
    have h1 : wStar (1, j) = s j * u₀ j := by simp [wStar, zStar, hL_apply]
    have hz0 : (L *ᵥ z) (0, j) = -s j * z (0, j) := by simp [hL_apply]
    have hz1 : (L *ᵥ z) (1, j) = s j * z (1, j) := by simp [hL_apply]
    rcases hz with hgt | hlt
    · linarith [hgt (0, j), hgt (1, j), congrArg (s j * ·) hEq]
    · linarith [hlt (0, j), hlt (1, j), congrArg (s j * ·) hEq]
  have haux_of_F : ∀ z, F z = 0 → auxiliaryMap W_red T z = z := fun z hz ↦ by
    ext p; have hp := congr_fun hz p; dsimp [F] at hp; rw [auxiliaryVectorField_apply] at hp
    linarith
  obtain ⟨zPos, zInfPos, hzPos0, hzPos_sol, hzPos_uniq, hzPos_sm, hzPos_tend, hFzInfPos,
      hzInfPos_gt⟩ := hBranchPos ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨zNeg, zInfNeg, hzNeg0, hzNeg_sol, hzNeg_uniq, hzNeg_sm, hzNeg_tend, hFzInfNeg,
      hzInfNeg_gt⟩ := hBranchNeg ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  have hzNeg_eq : zStar + ε • ((-L) *ᵥ v) = zStar - ε • (L *ᵥ v) := by
    rw [Matrix.neg_mulVec, smul_neg, sub_eq_add_neg]
  have hzInfNeg_lt : ∀ p, (L *ᵥ zInfNeg) p < wStar p := fun p ↦ by
    have := hzInfNeg_gt p; simp only [Matrix.neg_mulVec, Pi.neg_apply, neg_lt_neg_iff] at this
    exact this
  refine ⟨zPos, zInfPos, hzPos0, hzPos_sol, hzPos_uniq, hzPos_sm, hzPos_tend,
    haux_of_F zInfPos hFzInfPos, hcontrast zInfPos (Or.inl hzInfPos_gt), zNeg, zInfNeg,
    hzNeg_eq ▸ hzNeg0, hzNeg_sol, fun δ hδ0 ↦ hzNeg_uniq δ (hzNeg_eq.symm ▸ hδ0),
    fun p s hs t ht hst ↦
      neg_lt_neg_iff.mp (by simpa [Matrix.neg_mulVec] using hzNeg_sm p hs ht hst),
    hzNeg_tend, haux_of_F zInfNeg hFzInfNeg, hcontrast zInfNeg (Or.inr hzInfNeg_lt), ?_⟩
  intro hEq; obtain ⟨j₀⟩ := hne_r
  linarith [hzInfPos_gt (0, j₀), hzInfNeg_lt (0, j₀), congr_fun (congrArg (L *ᵥ ·) hEq) (0, j₀)]

/-- **Laminar steady-state existence in reduced and equitably partitioned large-scale bilayer IO
systems**: under the hypotheses of `exists_laminar_convergence_reduced` with intracellular root
map `S` (`f(S u, u) = 0`, `T u = h(S u)`) and simultaneously equitable `bilayerPartition` across
all channels, the reduced auxiliary equilibria induce distinct contrasting laminar steady states
in both the two-cell reduced IO system and the `(L₁ ⊕ L₂)` bilayer IO system. -/
theorem IOSystem.exists_laminar_convergence_bilayer {L₁ L₂ State : Type*} [Fintype L₁]
    [Fintype L₂] {r : ℕ} (sys : IOSystem State (Fin r))
    {S : (Fin r → ℝ) → State → ℝ} {T : (Fin r → ℝ) → Fin r → ℝ}
    {DT : (Fin r → ℝ) → Matrix (Fin r) (Fin r) ℝ}
    (hS : ∀ u, sys.f (S u) u = 0) (hT_eq : ∀ u, T u = sys.h (S u)) (hT_c1 : ContDiff ℝ 1 T)
    (hDT : ∀ u, HasFDerivAt T (LinearMap.toContinuousLinearMap (Matrix.toLin' (DT u))) u)
    (hT_bdd : ∃ M ≥ 0, ∀ u, ‖T u‖ ≤ M) {u₀ : Fin r → ℝ} (hu₀ : T u₀ = u₀)
    (hcomp : IsCompetitiveTransfer DT Set.univ) {a b : Fin r → ℝ}
    (hinstab : (1 - laminarDiag a b * DT u₀).det < 0)
    (hpol : (r = 1 ∧ ∀ k, a k ∈ Ico (0 : ℝ) 1 ∧ b k ∈ Ico (0 : ℝ) 1) ∨
      (a = 0 ∧ b = 0 ∧ ∀ u i, DT u i i ≠ 0))
    {W : Fin r → Matrix (L₁ ⊕ L₂) (L₁ ⊕ L₂) ℝ}
    (hEq : ∀ k, Matrix.IsEquitablePartition bilayerPartition
      (reducedBilayerMatrix (a k) (b k)) (W k)) :
    ∃ (xRedPos xRedNeg : Fin 2 × State → ℝ) (xBilPos xBilNeg : (L₁ ⊕ L₂) × State → ℝ),
      xRedPos ≠ xRedNeg ∧
      sys.IsSteadyState (fun k ↦ reducedBilayerMatrix (a k) (b k)) xRedPos ∧
      sys.IsSteadyState (fun k ↦ reducedBilayerMatrix (a k) (b k)) xRedNeg ∧
      (fun s ↦ xRedPos (0, s)) ≠ (fun s ↦ xRedPos (1, s)) ∧
      (fun s ↦ xRedNeg (0, s)) ≠ (fun s ↦ xRedNeg (1, s)) ∧
      xBilPos = (fun p ↦ xRedPos (bilayerPartition p.1, p.2)) ∧
      xBilNeg = (fun p ↦ xRedNeg (bilayerPartition p.1, p.2)) ∧
      sys.IsSteadyState W xBilPos ∧ sys.IsSteadyState W xBilNeg ∧
      (∀ (u₁ : L₁) (u₂ : L₂),
        (fun s ↦ xBilPos (Sum.inl u₁, s)) ≠ (fun s ↦ xBilPos (Sum.inr u₂, s))) ∧
      (∀ (u₁ : L₁) (u₂ : L₂),
        (fun s ↦ xBilNeg (Sum.inl u₁, s)) ≠ (fun s ↦ xBilNeg (Sum.inr u₂, s))) := by
  have hne_r : Nonempty (Fin r) := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; rw [Matrix.det_isEmpty] at hinstab
    linarith
  obtain ⟨j₀⟩ := hne_r
  obtain ⟨_, _, ε₀, _, _, hε₀, hbranch⟩ :=
    exists_laminar_convergence_reduced hT_c1 hDT hT_bdd hu₀ hcomp hinstab hpol
  obtain ⟨_, zInfPos, _, _, _, _, _, hfixPos, hnePos, _, zInfNeg, _, _, _, _, _, hfixNeg, hneNeg,
      hPosNeg⟩ := hbranch (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩
  let W_red : Fin r → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ reducedBilayerMatrix (a k) (b k)
  let xRedPos : Fin 2 × State → ℝ := fun p ↦ S (fun j ↦ zInfPos (p.1, j)) p.2
  let xRedNeg : Fin 2 × State → ℝ := fun p ↦ S (fun j ↦ zInfNeg (p.1, j)) p.2
  have hssPos := sys.isSteadyState_of_auxiliaryMap_eq W_red hS hT_eq hfixPos
  have hssNeg := sys.isSteadyState_of_auxiliaryMap_eq W_red hS hT_eq hfixNeg
  have hRedNe : ∀ {z : Fin 2 × Fin r → ℝ}, auxiliaryMap W_red T z = z →
      (∀ j, z (0, j) ≠ z (1, j)) →
      (fun s ↦ S (fun j ↦ z (0, j)) s) ≠ (fun s ↦ S (fun j ↦ z (1, j)) s) := by
    intro z hz hzne hSeq
    have hTeq : T (fun j ↦ z (0, j)) = T (fun j ↦ z (1, j)) := by
      rw [hT_eq, hT_eq, show S (fun j ↦ z (0, j)) = S (fun j ↦ z (1, j)) from hSeq]
    have hst : stackedTransfer (Fin 2) T z = homogeneousVec (Fin 2) (T (fun j ↦ z (0, j))) := by
      ext ⟨c, j⟩; fin_cases c <;> simp [hTeq]
    have hhom : z = homogeneousVec (Fin 2) (T (fun j ↦ z (0, j))) := by
      conv_lhs => rw [← hz, auxiliaryMap_def, hst, homogeneousVec_def]
      rw [interwovenMatrix_mulVec_const_fst (fun k ↦ reducedBilayerMatrix_mulVec_one (a k) (b k)),
        homogeneousVec_def]
    exact hzne j₀ (by rw [hhom]; simp)
  have hxPosNe : (fun s ↦ xRedPos (0, s)) ≠ (fun s ↦ xRedPos (1, s)) := hRedNe hfixPos hnePos
  have hxNegNe : (fun s ↦ xRedNeg (0, s)) ≠ (fun s ↦ xRedNeg (1, s)) := hRedNe hfixNeg hneNeg
  have hxRedPosNeg : xRedPos ≠ xRedNeg := fun hEq ↦ hPosNeg <| by
    have hstEq : stackedTransfer (Fin 2) T zInfPos = stackedTransfer (Fin 2) T zInfNeg := by
      ext ⟨c, j⟩
      have hc : S (fun l ↦ zInfPos (c, l)) = S (fun l ↦ zInfNeg (c, l)) :=
        funext fun s ↦ congr_fun hEq (c, s)
      simp [stackedTransfer_apply, hT_eq, hc]
    rw [← hfixPos, ← hfixNeg, auxiliaryMap_def, auxiliaryMap_def, hstEq]
  obtain ⟨hBilPos, hBilPosNe⟩ :=
    sys.contrasting_steadyState_lift_reducedBilayerMatrix hEq hssPos hxPosNe
  obtain ⟨hBilNeg, hBilNegNe⟩ :=
    sys.contrasting_steadyState_lift_reducedBilayerMatrix hEq hssNeg hxNegNe
  exact ⟨xRedPos, xRedNeg, _, _, hxRedPosNeg, hssPos, hssNeg, hxPosNe, hxNegNe, rfl, rfl,
    hBilPos, hBilNeg, hBilPosNe, hBilNegNe⟩

end Papers.arxiv_2209_06753
