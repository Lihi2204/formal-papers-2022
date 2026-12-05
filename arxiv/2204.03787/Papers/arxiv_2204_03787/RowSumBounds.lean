module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2204_03787.Spectrum

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Sparsity and Row-Sum Bounds on the Spectral Radius of $RD_\alpha(G)$

This module establishes the You–Shu–Zhang sparsity-weighted column-norm bound for complex
irreducible matrices and Minc's row-sum bounds for nonnegative irreducible matrices, then
specializes both to the generalized reciprocal distance matrix
$RD_\alpha(G) = \alpha RT(G) + (1 - \alpha) RD(G)$ of a connected finite simple graph, together
with sharp equality characterizations and real-carrier counterexamples for boundary and sign
omissions in the source text, under standard Lean axioms.

## Main declarations

- **You–Shu–Zhang complex irreducible bound and graph specialization**:
  `IsComplexIrreducible`, `offDiagNonzeroCard`, `complexSpectralRadius`,
  `complexSpectralRadius_le_max_diag_add_sqrt`,
  `IsComplexIrreducible.diag_add_sqrt_eq_of_complexSpectralRadius_eq`,
  `IsComplexIrreducible.complexSpectralRadius_le_and_eq_imp`,
  `Connected.genReciprocalDistSpectralRadius_le_max_add_sqrt`,
  `Connected.add_sqrt_eq_of_genReciprocalDistSpectralRadius_eq`,
  `genReciprocalDistSpectralRadius_one_pathGraph_three_errata`.
- **Minc row-sum bounds and second reciprocal transmission bounds**:
  `mincCounterexampleMatrix`, `isComplexIrreducible_mincCounterexample_not_le_rowSum`,
  `inf_rowSum_le_realSpectralRadius`, `realSpectralRadius_le_sup_rowSum`,
  `realSpectralRadius_eq_inf_rowSum_iff`, `realSpectralRadius_eq_sup_rowSum_iff`,
  `secondReciprocalTransmission`,
  `Connected.inf_add_secondReciprocalTransmission_le_genReciprocalDistSpectralRadius`,
  `Connected.genReciprocalDistSpectralRadius_le_sup_add_secondReciprocalTransmission`,
  `Connected.genReciprocalDistSpectralRadius_eq_inf_secondReciprocalTransmission_iff`,
  `Connected.genReciprocalDistSpectralRadius_eq_sup_secondReciprocalTransmission_iff`,
  `genReciprocalDistSpectralRadius_one_pathGraph_three_secondTransmission_errata`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 3
(Lines 497–550): Lemma 3.13 (L499–506), Theorem 3.14 (L510–516), Lemma 3.15 (L518–522), and
Theorem 3.16 (L524–550).

## Formalization Notes

1. **Theorem 3.14 (L510–516)**: Equality implication omits $\alpha < 1$; counterexample on $P_3$ at
   $\alpha = 1$ (`genReciprocalDistSpectralRadius_one_pathGraph_three_errata`).
2. **Lemma 3.15 (L518–522)**: Row-sum bounds omit entrywise nonnegativity; counterexample
   $M = \begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}$
   (`isComplexIrreducible_mincCounterexample_not_le_rowSum`).
3. **Theorem 3.16 (L524–550)**: Equality characterization states $1 / 2 \le \alpha \le 1$ instead
   of $1 / 2 \le \alpha < 1$; counterexample on $P_3$ at $\alpha = 1$
   (`genReciprocalDistSpectralRadius_one_pathGraph_three_secondTransmission_errata`).
-/

public section

open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2204_03787

/-! ### 1. Complex Irreducible Matrices and the You–Shu–Zhang Bound -/

section ComplexIrreducibleBound

/-- Strong connectivity of the directed graph of nonzero off-diagonal entries of a square complex
matrix `M`. -/
def IsComplexIrreducible {V : Type*} (M : Matrix V V ℂ) : Prop :=
  ∀ i j : V, Relation.ReflTransGen M.OffDiagAdj i j

theorem isComplexIrreducible_def {V : Type*} (M : Matrix V V ℂ) :
    IsComplexIrreducible M = ∀ i j : V, Relation.ReflTransGen M.OffDiagAdj i j := by rfl

@[simp, grind =] theorem isComplexIrreducible_iff {V : Type*} (M : Matrix V V ℂ) :
    IsComplexIrreducible M ↔ ∀ i j : V, Relation.ReflTransGen M.OffDiagAdj i j := by rfl

/-- The number $l_k$ of nonzero off-diagonal entries in row `k` of `M`. -/
noncomputable def offDiagNonzeroCard {V : Type*} [Fintype V] (M : Matrix V V ℂ) (k : V) : ℕ :=
  (@Finset.filter V (fun j : V ↦ j ≠ k ∧ M k j ≠ 0) (Classical.decPred _) Finset.univ).card

theorem offDiagNonzeroCard_def {V : Type*} [Fintype V] (M : Matrix V V ℂ) (k : V) :
    offDiagNonzeroCard M k =
      (@Finset.filter V (fun j : V ↦ j ≠ k ∧ M k j ≠ 0) (Classical.decPred _) Finset.univ).card :=
  by rfl

/-- Equivalent expression for `offDiagNonzeroCard M k` via filtering `Finset.univ.erase k`. -/
theorem offDiagNonzeroCard_eq_card_filter_erase {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) (k : V) [DecidablePred fun j : V ↦ M k j ≠ 0] :
    offDiagNonzeroCard M k = ((Finset.univ.erase k).filter fun j : V ↦ M k j ≠ 0).card := by
  rw [offDiagNonzeroCard_def]; congr 1; ext j; simp [and_comm]

/-- Real-valued spectral radius $\rho(M) \ge 0$ of a finite complex square matrix `M`. -/
noncomputable def complexSpectralRadius {V : Type*} [Fintype V] (M : Matrix V V ℂ) : ℝ :=
  (spectralRadius ℂ M).toReal

theorem complexSpectralRadius_def {V : Type*} [Fintype V] (M : Matrix V V ℂ) :
    complexSpectralRadius M = (spectralRadius ℂ M).toReal := by rfl

/-- The complex spectral radius of any finite square complex matrix is nonnegative. -/
theorem complexSpectralRadius_nonneg {V : Type*} [Fintype V] (M : Matrix V V ℂ) :
    0 ≤ complexSpectralRadius M := ENNReal.toReal_nonneg

@[simp] theorem complexSpectralRadius_map_ofReal {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    complexSpectralRadius (A.map Complex.ofRealHom) = A.realSpectralRadius := by
  rw [complexSpectralRadius_def, Matrix.realSpectralRadius_def]

private noncomputable def incomingSet {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) (i : V) : Finset V :=
  @Finset.filter V (fun k ↦ M k i ≠ 0) (Classical.decPred _) (Finset.univ.erase i)

private lemma exists_left_eigenvector_complexSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    (M : Matrix V V ℂ) :
    ∃ (μ : ℂ) (x : V → ℂ), x ≠ 0 ∧ Mᵀ *ᵥ x = μ • x ∧ ‖μ‖ = complexSpectralRadius M := by
  classical
  have hdeg : Mᵀ.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic Mᵀ).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨μ₀, hμ₀⟩ := IsAlgClosed.exists_root Mᵀ.charpoly hdeg
  have hne : (spectrum ℂ Mᵀ).Nonempty := ⟨μ₀, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ₀⟩
  open scoped Matrix.Norms.Operator in
  obtain ⟨μ, hμ_mem, hμ_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty hne
  obtain ⟨x, hx0, hMx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_mem
  refine ⟨μ, x, hx0, hMx, ?_⟩
  rw [complexSpectralRadius_def, ← Matrix.spectralRadius_transpose, ← hμ_rad]; simp [coe_nnNorm]

private lemma one_le_offDiagNonzeroCard_of_mem {V : Type*} [Fintype V] {M : Matrix V V ℂ}
    {i k : V} (hki : i ≠ k) (hMki : M k i ≠ 0) : 1 ≤ offDiagNonzeroCard M k := by
  rw [offDiagNonzeroCard_def]; exact Finset.card_pos.mpr ⟨i, by simp [hki, hMki]⟩

private lemma one_le_offDiagNonzeroCard_of_isComplexIrreducible {V : Type*} [Fintype V]
    [Nontrivial V] {M : Matrix V V ℂ} (hIrr : IsComplexIrreducible M) (k : V) :
    1 ≤ offDiagNonzeroCard M k := by
  obtain ⟨j, hjk⟩ := exists_ne k
  rcases Relation.ReflTransGen.cases_head (hIrr k j) with rfl | ⟨w, hkw, -⟩
  · exact absurd rfl hjk
  · exact one_le_offDiagNonzeroCard_of_mem hkw.ne.symm hkw.apply_ne_zero

private lemma exists_offDiagAdj_incoming {V : Type*} [Nontrivial V] {M : Matrix V V ℂ}
    (hIrr : IsComplexIrreducible M) (i : V) : ∃ k : V, M.OffDiagAdj k i := by
  obtain ⟨k₀, hk₀⟩ := exists_ne i
  rcases hIrr k₀ i with _ | ⟨_, hki⟩
  · exact absurd rfl hk₀
  · exact ⟨_, hki⟩

private lemma cauchy_schwarz_col_bound {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) {μ : ℂ} {x : V → ℂ} (hMx : Mᵀ *ᵥ x = μ • x) (i : V) :
    ‖μ - M i i‖ ^ 2 * ‖x i‖ ^ 2 ≤
      (∑ k ∈ incomingSet M i, ‖x k‖ ^ 2 / (offDiagNonzeroCard M k : ℝ)) *
      (∑ k ∈ Finset.univ.erase i, (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2) := by
  let instP : DecidablePred (fun k : V ↦ M k i ≠ 0) := Classical.decPred _
  have hrow : μ * x i = ∑ k : V, M k i * x k := by
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using (congrFun hMx i).symm
  have hsub : (μ - M i i) * x i = ∑ k ∈ incomingSet M i, M k i * x k := by
    rw [sub_mul, hrow, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    symm
    refine Finset.sum_subset (@Finset.filter_subset V _ instP (Finset.univ.erase i))
      fun k hk hnot ↦ ?_
    have hk0 : M k i = 0 := by
      by_contra hne
      exact hnot ((@Finset.mem_filter V _ instP _ k).mpr ⟨hk, hne⟩)
    rw [hk0, zero_mul]
  have hnorm_le : ‖(μ - M i i) * x i‖ ≤
      ∑ k ∈ incomingSet M i, (‖x k‖ / Real.sqrt (offDiagNonzeroCard M k : ℝ)) *
        (Real.sqrt (offDiagNonzeroCard M k : ℝ) * ‖M k i‖) := by
    rw [hsub]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hmem := (@Finset.mem_filter V _ instP _ k).mp hk
    have hpos : 0 < (offDiagNonzeroCard M k : ℝ) :=
      Nat.cast_pos.mpr
        (one_le_offDiagNonzeroCard_of_mem (Finset.mem_erase.mp hmem.1).1.symm hmem.2)
    have hsqrt : Real.sqrt (offDiagNonzeroCard M k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [norm_mul]; exact le_of_eq (by field_simp [hsqrt])
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq (incomingSet M i) _ _)
  have hS1 : ∑ k ∈ incomingSet M i, (‖x k‖ / Real.sqrt (offDiagNonzeroCard M k : ℝ)) ^ 2 =
      ∑ k ∈ incomingSet M i, ‖x k‖ ^ 2 / (offDiagNonzeroCard M k : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hS2 : ∑ k ∈ incomingSet M i, (Real.sqrt (offDiagNonzeroCard M k : ℝ) * ‖M k i‖) ^ 2 =
      ∑ k ∈ Finset.univ.erase i, (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]]
    refine Finset.sum_subset (@Finset.filter_subset V _ instP (Finset.univ.erase i))
      fun k hk hnot ↦ ?_
    have hk0 : M k i = 0 := by
      by_contra hne
      exact hnot ((@Finset.mem_filter V _ instP _ k).mpr ⟨hk, hne⟩)
    simp [hk0]
  rw [norm_mul, mul_pow] at hsq; rwa [hS1, hS2] at hsq

private lemma sum_weighted_norm_sq_swap {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) (x : V → ℂ) :
    (∑ i : V, ∑ k ∈ incomingSet M i, ‖x k‖ ^ 2 / (offDiagNonzeroCard M k : ℝ)) =
      ∑ k : V, (offDiagNonzeroCard M k : ℝ) * (‖x k‖ ^ 2 / (offDiagNonzeroCard M k : ℝ)) := by
  classical
  have h1 : ∀ i : V, (∑ k ∈ incomingSet M i, ‖x k‖ ^ 2 / (offDiagNonzeroCard M k : ℝ)) =
      ∑ k : V, if i ≠ k ∧ M k i ≠ 0 then ‖x k‖ ^ 2 / (offDiagNonzeroCard M k : ℝ) else 0 :=
    fun i ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp [incomingSet, Finset.mem_erase, ne_comm]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcard : (Finset.univ.filter fun i : V ↦ i ≠ k ∧ M k i ≠ 0).card =
      offDiagNonzeroCard M k := by
    rw [offDiagNonzeroCard_def]; congr 1; ext i; simp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]

/-- Upper bound on the spectral radius of a finite complex matrix in terms of its diagonal moduli
and row-sparsity-weighted column Euclidean norms. -/
theorem complexSpectralRadius_le_max_diag_add_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (M : Matrix V V ℂ) :
    complexSpectralRadius M ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
        ‖M i i‖ + Real.sqrt (∑ k ∈ Finset.univ.erase i,
          (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2) := by
  obtain ⟨μ, x, hx0, hMx, hμ_norm⟩ := exists_left_eigenvector_complexSpectralRadius M
  set R : V → ℝ := fun i ↦
    Real.sqrt (∑ k ∈ Finset.univ.erase i, (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2)
  set B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ ‖M i i‖ + R i
  set Q : V → ℝ := fun i ↦ ∑ k ∈ incomingSet M i, ‖x k‖ ^ 2 / (offDiagNonzeroCard M k : ℝ)
  by_contra! hlt
  rw [← hμ_norm] at hlt
  have hR_sq : ∀ i : V,
      R i ^ 2 = ∑ k ∈ Finset.univ.erase i, (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2 := fun i ↦
    Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hQ_nn : ∀ i : V, 0 ≤ Q i := fun i ↦
    Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hpt : ∀ i : V, ‖x i‖ ^ 2 ≤ Q i ∧ (x i ≠ 0 → ‖x i‖ ^ 2 < Q i) := fun i ↦ by
    have hiB : ‖M i i‖ + R i ≤ B :=
      Finset.le_sup' (f := fun j : V ↦ ‖M j j‖ + R j) (Finset.mem_univ i)
    have hdiff_lt : R i < ‖μ - M i i‖ := by
      linarith [norm_sub_norm_le μ (M i i), Real.sqrt_nonneg
        (∑ k ∈ Finset.univ.erase i, (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2)]
    have hcs := cauchy_schwarz_col_bound M hMx i
    rw [← hR_sq i] at hcs
    by_cases hxi : x i = 0
    · simp [hxi, hQ_nn i]
    · have hxi_pos : 0 < ‖x i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxi)
      have hsq_lt : R i ^ 2 < ‖μ - M i i‖ ^ 2 :=
        pow_lt_pow_left₀ hdiff_lt (Real.sqrt_nonneg _) two_ne_zero
      have hlt_Q : ‖x i‖ ^ 2 < Q i := by
        by_contra! hle_Q; nlinarith [mul_le_mul_of_nonneg_right hle_Q (sq_nonneg (R i))]
      exact ⟨hlt_Q.le, fun _ ↦ hlt_Q⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
  have hsum_lt : ∑ i : V, ‖x i‖ ^ 2 < ∑ i : V, Q i :=
    Finset.sum_lt_sum (fun i _ ↦ (hpt i).1) ⟨i₀, Finset.mem_univ i₀, (hpt i₀).2 hi₀⟩
  have hsum_le : ∑ i : V, Q i ≤ ∑ k : V, ‖x k‖ ^ 2 := by
    rw [sum_weighted_norm_sq_swap]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : offDiagNonzeroCard M k = 0
    · simp [hk]
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]
  linarith

/-- Equality implication in the You–Shu–Zhang spectral radius bound for complex irreducible
matrices. -/
theorem IsComplexIrreducible.diag_add_sqrt_eq_of_complexSpectralRadius_eq {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {M : Matrix V V ℂ} (hIrr : IsComplexIrreducible M)
    (heq : complexSpectralRadius M =
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
        ‖M i i‖ + Real.sqrt (∑ k ∈ Finset.univ.erase i,
          (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2))
    (i j : V) :
    ‖M i i‖ + Real.sqrt (∑ k ∈ Finset.univ.erase i, (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2) =
      ‖M j j‖ +
        Real.sqrt (∑ k ∈ Finset.univ.erase j, (offDiagNonzeroCard M k : ℝ) * ‖M k j‖ ^ 2) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [Subsingleton.elim i j]
  · obtain ⟨μ, x, hx0, hMx, hμ_norm⟩ := exists_left_eigenvector_complexSpectralRadius M
    set R : V → ℝ := fun u ↦
      Real.sqrt (∑ k ∈ Finset.univ.erase u, (offDiagNonzeroCard M k : ℝ) * ‖M k u‖ ^ 2)
    set B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun u : V ↦ ‖M u u‖ + R u
    set Q : V → ℝ := fun u ↦ ∑ k ∈ incomingSet M u, ‖x k‖ ^ 2 / (offDiagNonzeroCard M k : ℝ)
    have hμB : ‖μ‖ = B := hμ_norm.trans heq
    have hR_sq : ∀ u : V,
        R u ^ 2 = ∑ k ∈ Finset.univ.erase u, (offDiagNonzeroCard M k : ℝ) * ‖M k u‖ ^ 2 := fun u ↦
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    have hR_pos : ∀ u : V, 0 < R u := fun u ↦ by
      obtain ⟨k, hku⟩ := exists_offDiagAdj_incoming hIrr u
      have hlk : 0 < (offDiagNonzeroCard M k : ℝ) :=
        Nat.cast_pos.mpr (one_le_offDiagNonzeroCard_of_isComplexIrreducible hIrr k)
      have hterm : 0 < (offDiagNonzeroCard M k : ℝ) * ‖M k u‖ ^ 2 :=
        mul_pos hlk (sq_pos_of_pos (norm_pos_iff.mpr hku.apply_ne_zero))
      exact Real.sqrt_pos.mpr (lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun m ↦ (offDiagNonzeroCard M m : ℝ) * ‖M m u‖ ^ 2)
          (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (Finset.mem_erase.mpr ⟨hku.ne, Finset.mem_univ k⟩)))
    have hmid_le : ∀ u : V,
        ‖x u‖ ^ 2 ≤ ((B - ‖M u u‖) / R u) ^ 2 * ‖x u‖ ^ 2 ∧
          ((B - ‖M u u‖) / R u) ^ 2 * ‖x u‖ ^ 2 ≤ Q u := fun u ↦ by
      have huB : ‖M u u‖ + R u ≤ B :=
        Finset.le_sup' (f := fun w : V ↦ ‖M w w‖ + R w) (Finset.mem_univ u)
      have hRu := hR_pos u
      have h1 : 1 ≤ (B - ‖M u u‖) / R u := (one_le_div hRu).mpr (by linarith)
      have h1_sq : 1 ≤ ((B - ‖M u u‖) / R u) ^ 2 := by nlinarith
      have hsq_le : (B - ‖M u u‖) ^ 2 ≤ ‖μ - M u u‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [norm_sub_norm_le μ (M u u)]) 2
      have hcs := cauchy_schwarz_col_bound M hMx u
      rw [← hR_sq u] at hcs
      have hmul : (B - ‖M u u‖) ^ 2 * ‖x u‖ ^ 2 ≤ Q u * R u ^ 2 :=
        (mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)).trans hcs
      refine ⟨by nlinarith [sq_nonneg ‖x u‖], ?_⟩
      rwa [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hRu)]
    have hsum_Q : ∑ u : V, Q u = ∑ u : V, ‖x u‖ ^ 2 := by
      rw [sum_weighted_norm_sq_swap]
      refine Finset.sum_congr rfl fun k _ ↦ mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr
        (Nat.pos_iff_ne_zero.mp (one_le_offDiagNonzeroCard_of_isComplexIrreducible hIrr k)))
    have hsum_mid_eq :
        ∑ u : V, (((B - ‖M u u‖) / R u) ^ 2 * ‖x u‖ ^ 2 - ‖x u‖ ^ 2) = 0 := by
      have hle1 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ (hmid_le u).1
      have hle2 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ (hmid_le u).2
      rw [Finset.sum_sub_distrib]; linarith
    have hsum_Q_eq : ∑ u : V, (Q u - ‖x u‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_Q, sub_self]
    have hxu_eq_Q : ∀ u : V, Q u = ‖x u‖ ^ 2 := fun u ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        sub_nonneg.mpr ((hmid_le w).1.trans (hmid_le w).2)).mp hsum_Q_eq u (Finset.mem_univ u)
      linarith
    have hxu_eq_mid : ∀ u : V, ((B - ‖M u u‖) / R u) ^ 2 * ‖x u‖ ^ 2 = ‖x u‖ ^ 2 := fun u ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        sub_nonneg.mpr (hmid_le w).1).mp hsum_mid_eq u (Finset.mem_univ u)
      linarith
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx0
    have hx_ne : ∀ u : V, x u ≠ 0 := fun u ↦ by
      induction hIrr u₀ u with
      | refl => exact hu₀
      | @tail b c _ hbc ih =>
        intro hxc
        have hQc : Q c = 0 := by rw [hxu_eq_Q c, hxc, norm_zero, zero_pow two_ne_zero]
        have hmem : b ∈ incomingSet M c :=
          (@Finset.mem_filter V (fun k ↦ M k c ≠ 0) (Classical.decPred _) _ b).mpr
            ⟨Finset.mem_erase.mpr ⟨hbc.ne, Finset.mem_univ b⟩, hbc.apply_ne_zero⟩
        have hlb : ‖x b‖ ^ 2 / (offDiagNonzeroCard M b : ℝ) ≤ Q c :=
          Finset.single_le_sum (f := fun m ↦ ‖x m‖ ^ 2 / (offDiagNonzeroCard M m : ℝ))
            (fun _ _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hmem
        have hpos : 0 < ‖x b‖ ^ 2 / (offDiagNonzeroCard M b : ℝ) :=
          div_pos (sq_pos_of_pos (norm_pos_iff.mpr ih))
            (Nat.cast_pos.mpr (one_le_offDiagNonzeroCard_of_isComplexIrreducible hIrr b))
        linarith
    have hall_eq_B : ∀ u : V, ‖M u u‖ + R u = B := fun u ↦ by
      have huB : ‖M u u‖ + R u ≤ B :=
        Finset.le_sup' (f := fun w : V ↦ ‖M w w‖ + R w) (Finset.mem_univ u)
      have hRu := hR_pos u
      have hx_pos : 0 < ‖x u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hx_ne u))
      have hsq1 : ((B - ‖M u u‖) / R u) ^ 2 = 1 := by nlinarith [hxu_eq_mid u]
      have h1 : (B - ‖M u u‖) / R u = 1 := by
        nlinarith [div_nonneg (by linarith : 0 ≤ B - ‖M u u‖) hRu.le]
      linarith [(div_eq_one_iff_eq hRu.ne').mp h1]
    exact (hall_eq_B i).trans (hall_eq_B j).symm

/-- Combined You–Shu–Zhang spectral radius upper bound and equality implication for complex
irreducible matrices. -/
theorem IsComplexIrreducible.complexSpectralRadius_le_and_eq_imp {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {M : Matrix V V ℂ} (hIrr : IsComplexIrreducible M) :
    (complexSpectralRadius M ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
        ‖M i i‖ + Real.sqrt (∑ k ∈ Finset.univ.erase i,
          (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2)) ∧
    (complexSpectralRadius M =
      (Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
        ‖M i i‖ + Real.sqrt (∑ k ∈ Finset.univ.erase i,
          (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2)) →
      ∀ i j : V,
        ‖M i i‖ + Real.sqrt (∑ k ∈ Finset.univ.erase i,
            (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2) =
          ‖M j j‖ + Real.sqrt (∑ k ∈ Finset.univ.erase j,
            (offDiagNonzeroCard M k : ℝ) * ‖M k j‖ ^ 2)) :=
  ⟨complexSpectralRadius_le_max_diag_add_sqrt M,
    fun heq i j ↦ hIrr.diag_add_sqrt_eq_of_complexSpectralRadius_eq heq i j⟩

end ComplexIrreducibleBound

/-! ### 2. Degree-Like Norm Bound on $\rho(RD_\alpha(G))$ and $\alpha = 1$ Counterexample -/

section PathGraphThreeCalculations

private lemma connected_pathGraph_three : (SimpleGraph.pathGraph 3).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hadj01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by decide
  have hadj12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by decide
  fin_cases u <;> fin_cases v
  · exact .refl _
  · exact hadj01.reachable
  · exact hadj01.reachable.trans hadj12.reachable
  · exact hadj01.symm.reachable
  · exact .refl _
  · exact hadj12.reachable
  · exact hadj12.symm.reachable.trans hadj01.symm.reachable
  · exact hadj12.symm.reachable
  · exact .refl _

private lemma dist_pathGraph_three_zero_one : (SimpleGraph.pathGraph 3).dist 0 1 = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)

private lemma dist_pathGraph_three_one_two : (SimpleGraph.pathGraph 3).dist 1 2 = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)

private lemma dist_pathGraph_three_zero_two : (SimpleGraph.pathGraph 3).dist 0 2 = 2 := by
  have hpos : 0 < (SimpleGraph.pathGraph 3).dist 0 2 :=
    connected_pathGraph_three.pos_dist_of_ne (by decide)
  have hne1 : (SimpleGraph.pathGraph 3).dist 0 2 ≠ 1 := fun h1 ↦ by
    have hadj := SimpleGraph.dist_eq_one_iff_adj.mp h1; revert hadj; decide
  let w : (SimpleGraph.pathGraph 3).Walk 0 2 :=
    SimpleGraph.Walk.cons (by decide : (SimpleGraph.pathGraph 3).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.pathGraph 3).Adj 1 2) SimpleGraph.Walk.nil)
  have hle2 : (SimpleGraph.pathGraph 3).dist 0 2 ≤ 2 := SimpleGraph.dist_le w
  omega

private lemma reciprocalTransmission_pathGraph_three_zero :
    reciprocalTransmission (SimpleGraph.pathGraph 3) 0 = 3 / 2 := by
  rw [reciprocalTransmission_def, Fin.sum_univ_three]
  simp only [reciprocalDistMatrix_apply, SimpleGraph.dist_self, Nat.cast_zero, inv_zero,
    dist_pathGraph_three_zero_one, Nat.cast_one, inv_one, dist_pathGraph_three_zero_two,
    Nat.cast_ofNat]
  norm_num

private lemma reciprocalTransmission_pathGraph_three_one :
    reciprocalTransmission (SimpleGraph.pathGraph 3) 1 = 2 := by
  rw [reciprocalTransmission_def, Fin.sum_univ_three]
  have h10 : (SimpleGraph.pathGraph 3).dist 1 0 = 1 := by
    rw [SimpleGraph.dist_comm, dist_pathGraph_three_zero_one]
  simp only [reciprocalDistMatrix_apply, h10, SimpleGraph.dist_self, dist_pathGraph_three_one_two,
    Nat.cast_zero, Nat.cast_one, inv_zero, inv_one]
  norm_num

/-- The path graph $P_3$ on three vertices is not reciprocal transmission regular. -/
theorem not_isReciprocalTransmissionRegularGraph_pathGraph_three :
    ¬ IsReciprocalTransmissionRegularGraph (SimpleGraph.pathGraph 3) := by
  rw [isReciprocalTransmissionRegularGraph_iff_forall_eq]
  intro hall
  have h01 := hall 0 1
  rw [reciprocalTransmission_pathGraph_three_zero,
    reciprocalTransmission_pathGraph_three_one] at h01
  norm_num at h01

end PathGraphThreeCalculations

section YouShuZhangGraphBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma complexBoundTerm_genReciprocalDistMatrix [Nonempty V] {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i : V) :
    let M : Matrix V V ℂ := (genReciprocalDistMatrix α G).map Complex.ofRealHom
    ‖M i i‖ + Real.sqrt (∑ k ∈ Finset.univ.erase i, (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2) =
      α * reciprocalTransmission G i +
        (1 - α) * Real.sqrt (((Fintype.card V : ℝ) - 1) *
          ∑ k ∈ Finset.univ.erase i, (1 / (G.dist k i : ℝ)) ^ 2) := by
  intro M
  have hdiag : ‖M i i‖ = α * reciprocalTransmission G i := by
    change ‖((genReciprocalDistMatrix α G i i : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, genReciprocalDistMatrix_apply_self]
    exact abs_of_nonneg (mul_nonneg hα0 (reciprocalTransmission_nonneg G i))
  have hcard : ∀ k : V, (offDiagNonzeroCard M k : ℝ) = (Fintype.card V : ℝ) - 1 := fun k ↦ by
    have hfilt : (@Finset.filter V (fun j : V ↦ j ≠ k ∧ M k j ≠ 0)
        (Classical.decPred _) Finset.univ) = Finset.univ.erase k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      refine ⟨And.left, fun hjk ↦ ⟨hjk, ?_⟩⟩
      change ((genReciprocalDistMatrix α G k j : ℝ) : ℂ) ≠ 0
      rw [Complex.ofReal_ne_zero, genReciprocalDistMatrix_apply_ne α G hjk.symm]
      exact (mul_pos (sub_pos.mpr hα1) (Connected.reciprocalDistMatrix_pos_of_ne hG hjk.symm)).ne'
    rw [offDiagNonzeroCard_def, hfilt, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hsum : (∑ k ∈ Finset.univ.erase i, (offDiagNonzeroCard M k : ℝ) * ‖M k i‖ ^ 2) =
      (1 - α) ^ 2 * (((Fintype.card V : ℝ) - 1) *
        ∑ k ∈ Finset.univ.erase i, (1 / (G.dist k i : ℝ)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hnorm : ‖M k i‖ = (1 - α) * (1 / (G.dist k i : ℝ)) := by
      change ‖((genReciprocalDistMatrix α G k i : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, genReciprocalDistMatrix_apply_ne α G hki,
        reciprocalDistMatrix_apply, ← one_div]
      exact abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hα1.le)
        (div_nonneg zero_le_one (Nat.cast_nonneg _)))
    rw [hcard k, hnorm]; ring
  rw [hdiag, hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hα1.le)]

private lemma isComplexIrreducible_genReciprocalDistMatrix {G : SimpleGraph V} (hG : G.Connected)
    {α : ℝ} (hα1 : α < 1) :
    IsComplexIrreducible ((genReciprocalDistMatrix α G).map Complex.ofRealHom) := by
  intro i j
  by_cases hij : i = j
  · subst hij; exact .refl
  · refine Relation.ReflTransGen.single ⟨hij, ?_⟩
    change ((genReciprocalDistMatrix α G i j : ℝ) : ℂ) ≠ 0
    rw [Complex.ofReal_ne_zero, genReciprocalDistMatrix_apply_ne α G hij]
    exact (mul_pos (sub_pos.mpr hα1) (Connected.reciprocalDistMatrix_pos_of_ne hG hij)).ne'

/-- Upper bound on `genReciprocalDistSpectralRadius α G` for any connected finite simple graph `G`
and `0 ≤ α ≤ 1` in terms of `RTr_G(i)` and the off-diagonal squared reciprocal distances. -/
theorem Connected.genReciprocalDistSpectralRadius_le_max_add_sqrt [Nonempty V] {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistSpectralRadius α G ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
        α * reciprocalTransmission G i +
          (1 - α) * Real.sqrt (((Fintype.card V : ℝ) - 1) *
            ∑ k ∈ Finset.univ.erase i, (1 / (G.dist k i : ℝ)) ^ 2) := by
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · rw [genReciprocalDistSpectralRadius_one, maxReciprocalTransmission_def]
    exact (Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ by simp).le
  · let M : Matrix V V ℂ := (genReciprocalDistMatrix α G).map Complex.ofRealHom
    have hrad : genReciprocalDistSpectralRadius α G = complexSpectralRadius M := by
      rw [complexSpectralRadius_map_ofReal, genReciprocalDistSpectralRadius_def]
    rw [hrad]
    exact (complexSpectralRadius_le_max_diag_add_sqrt M).trans_eq
      (Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦
        complexBoundTerm_genReciprocalDistMatrix hG hα0 hlt i)

/-- Repaired equality implication for `0 ≤ α < 1`: if equality holds in
`Connected.genReciprocalDistSpectralRadius_le_max_add_sqrt` on a connected graph `G`, then all
vertex expressions are equal. -/
theorem Connected.add_sqrt_eq_of_genReciprocalDistSpectralRadius_eq [Nonempty V] {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (heq : genReciprocalDistSpectralRadius α G =
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
        α * reciprocalTransmission G i +
          (1 - α) * Real.sqrt (((Fintype.card V : ℝ) - 1) *
            ∑ k ∈ Finset.univ.erase i, (1 / (G.dist k i : ℝ)) ^ 2))
    (i j : V) :
    α * reciprocalTransmission G i +
        (1 - α) * Real.sqrt (((Fintype.card V : ℝ) - 1) *
          ∑ k ∈ Finset.univ.erase i, (1 / (G.dist k i : ℝ)) ^ 2) =
      α * reciprocalTransmission G j +
        (1 - α) * Real.sqrt (((Fintype.card V : ℝ) - 1) *
          ∑ k ∈ Finset.univ.erase j, (1 / (G.dist k j : ℝ)) ^ 2) := by
  let M : Matrix V V ℂ := (genReciprocalDistMatrix α G).map Complex.ofRealHom
  have hIrr := isComplexIrreducible_genReciprocalDistMatrix hG hα1
  have heqM : complexSpectralRadius M =
      Finset.univ.sup' Finset.univ_nonempty fun u : V ↦
        ‖M u u‖ + Real.sqrt (∑ k ∈ Finset.univ.erase u,
          (offDiagNonzeroCard M k : ℝ) * ‖M k u‖ ^ 2) := by
    rw [complexSpectralRadius_map_ofReal, ← genReciprocalDistSpectralRadius_def, heq]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun u _ ↦
      (complexBoundTerm_genReciprocalDistMatrix hG hα0 hα1 u).symm
  have hij := hIrr.diag_add_sqrt_eq_of_complexSpectralRadius_eq heqM i j
  rwa [complexBoundTerm_genReciprocalDistMatrix hG hα0 hα1 i,
    complexBoundTerm_genReciprocalDistMatrix hG hα0 hα1 j] at hij

/-- **Source discrepancy counterexample** at `α = 1`: on the connected path graph $P_3$
(`SimpleGraph.pathGraph 3`), equality holds in the degree-like spectral radius upper bound at
`α = 1`, yet the vertex expressions at `0` (`3 / 2`) and `1` (`2`) are unequal. -/
theorem genReciprocalDistSpectralRadius_one_pathGraph_three_errata :
    let G := SimpleGraph.pathGraph 3
    let f : Fin 3 → ℝ := fun i ↦
      (1 : ℝ) * reciprocalTransmission G i +
        (1 - (1 : ℝ)) * Real.sqrt (((Fintype.card (Fin 3) : ℝ) - 1) *
          ∑ k ∈ Finset.univ.erase i, (1 / (G.dist k i : ℝ)) ^ 2)
    G.Connected ∧
      genReciprocalDistSpectralRadius 1 G = Finset.univ.sup' Finset.univ_nonempty f ∧
      f 0 ≠ f 1 := by
  intro G f
  have hf : ∀ i : Fin 3, f i = reciprocalTransmission G i := fun i ↦ by simp [f]
  refine ⟨connected_pathGraph_three, ?_, ?_⟩
  · rw [genReciprocalDistSpectralRadius_one, maxReciprocalTransmission_def]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ (hf i).symm
  · rw [hf 0, hf 1, reciprocalTransmission_pathGraph_three_zero,
      reciprocalTransmission_pathGraph_three_one]; norm_num

end YouShuZhangGraphBound

/-! ### 3. Minc Row-Sum Bounds and Complex/Signed Counterexample -/

section MincRowSumBounds

/-- Real `2 × 2` negative-adjacency matrix with `0` on the diagonal and `-1` off the diagonal,
disproving Minc's row-sum bounds when entrywise nonnegativity is omitted. -/
def mincCounterexampleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else -1

theorem mincCounterexampleMatrix_def :
    mincCounterexampleMatrix = Matrix.of fun i j ↦ if i = j then 0 else -1 := by rfl

@[simp, grind =] theorem mincCounterexampleMatrix_apply (i j : Fin 2) :
    mincCounterexampleMatrix i j = if i = j then 0 else -1 := by rfl

/-- **Source discrepancy counterexample**: `mincCounterexampleMatrix` is complex-irreducible
with every
row sum equal to `-1`, yet its spectral radius is `1`, violating `ρ(M) ≤ max_i ∑_j M_{i,j}`. -/
theorem isComplexIrreducible_mincCounterexample_not_le_rowSum :
    IsComplexIrreducible (mincCounterexampleMatrix.map Complex.ofRealHom) ∧
      (∀ i : Fin 2, ∑ j : Fin 2, mincCounterexampleMatrix i j = -1) ∧
      complexSpectralRadius (mincCounterexampleMatrix.map Complex.ofRealHom) = 1 ∧
      ¬ (complexSpectralRadius (mincCounterexampleMatrix.map Complex.ofRealHom) ≤
          Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
            ∑ j : Fin 2, mincCounterexampleMatrix i j) := by
  have hirr : IsComplexIrreducible (mincCounterexampleMatrix.map Complex.ofRealHom) := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single ⟨by decide, by simp⟩
    · exact .single ⟨by decide, by simp⟩
    · exact .refl
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, mincCounterexampleMatrix i j = -1 := fun i ↦ by
    fin_cases i <;> simp [Fin.sum_univ_two]
  have hsymm : mincCounterexampleMatrix.IsSymm := by
    ext i j; simp [Matrix.transpose_apply, eq_comm]
  have hrad : mincCounterexampleMatrix.realSpectralRadius = 1 := by
    refine le_antisymm ?_ ?_
    · rw [hsymm.realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue]
      have hmax : hsymm.maxEigenvalue ≤ 1 :=
        hsymm.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ by
          have hdot : x ⬝ᵥ (mincCounterexampleMatrix *ᵥ x) = -(2 * (x 0 * x 1)) := by
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mincCounterexampleMatrix_apply,
              ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
            ring
          have hxx : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by
            simp only [dotProduct, Fin.sum_univ_two, Fin.isValue]; ring
          rw [hdot, hxx]; nlinarith [sq_nonneg (x 0 + x 1)]
      have hmin : -1 ≤ hsymm.minEigenvalue :=
        hsymm.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ by
          have hdot : x ⬝ᵥ (mincCounterexampleMatrix *ᵥ x) = -(2 * (x 0 * x 1)) := by
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mincCounterexampleMatrix_apply,
              ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
            ring
          have hxx : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by
            simp only [dotProduct, Fin.sum_univ_two, Fin.isValue]; ring
          rw [hdot, hxx]; nlinarith [sq_nonneg (x 0 - x 1)]
      exact max_le hmax (by linarith)
    · let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
      have hv0 : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
      have hMv : mincCounterexampleMatrix *ᵥ v = (1 : ℝ) • v := by
        ext i; fin_cases i <;>
          simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simpa using Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv0 hMv
  have hcrad : complexSpectralRadius (mincCounterexampleMatrix.map Complex.ofRealHom) = 1 := by
    rw [complexSpectralRadius_map_ofReal, hrad]
  refine ⟨hirr, hrow, hcrad, ?_⟩
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
      ∑ j : Fin 2, mincCounterexampleMatrix i j) = -1 := by simp_rw [hrow]; simp
  rw [hcrad, hsup]; norm_num

private lemma exists_pos_left_perron {V : Type*} [Fintype V] [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsIrreducible) :
    ∃ y : V → ℝ, (∀ i, 0 < y i) ∧
      ∑ i : V, y i * ((∑ j : V, M i j) - M.realSpectralRadius) = 0 := by
  obtain ⟨r, -, y, hy_pos, hMy⟩ := hM.transpose.exists_mulVec_eq_smul
  have hr_eq : M.realSpectralRadius = r := by
    rw [← M.realSpectralRadius_transpose]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hM.transpose.nonneg hy_pos hMy
  refine ⟨y, hy_pos, ?_⟩
  rw [hr_eq]
  have h1 : (∑ i : V, y i * ∑ j : V, M i j) = r * ∑ j : V, y j := by
    calc
      (∑ i : V, y i * ∑ j : V, M i j) = ∑ i : V, ∑ j : V, y i * M i j := by
        simp_rw [Finset.mul_sum]
      _ = ∑ j : V, ∑ i : V, Mᵀ j i * y i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [Matrix.transpose_apply, mul_comm]
      _ = ∑ j : V, (Mᵀ *ᵥ y) j := rfl
      _ = ∑ j : V, r * y j := by simp_rw [hMy, Pi.smul_apply, smul_eq_mul]
      _ = r * ∑ j : V, y j := (Finset.mul_sum _ _ _).symm
  have h2 : (∑ i : V, y i * ((∑ j : V, M i j) - r)) =
      (∑ i : V, y i * ∑ j : V, M i j) - r * ∑ i : V, y i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Minc lower bound: for any nonnegative irreducible real matrix `M`, the minimum row sum is at
most `M.realSpectralRadius`. -/
theorem inf_rowSum_le_realSpectralRadius {V : Type*} [Fintype V] [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsIrreducible) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : V ↦ ∑ j : V, M i j) ≤
      M.realSpectralRadius := by
  obtain ⟨y, hy_pos, hsum0⟩ := exists_pos_left_perron hM
  set lo := Finset.univ.inf' Finset.univ_nonempty fun i : V ↦ ∑ j : V, M i j
  have hy_sum_pos : 0 < ∑ i : V, y i :=
    Finset.sum_pos (fun i _ ↦ hy_pos i) Finset.univ_nonempty
  have hle : (lo - M.realSpectralRadius) * ∑ i : V, y i ≤
      ∑ i : V, y i * ((∑ j : V, M i j) - M.realSpectralRadius) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hilo := Finset.inf'_le (f := fun k : V ↦ ∑ j : V, M k j) (Finset.mem_univ i)
    nlinarith [hy_pos i]
  rw [hsum0] at hle
  linarith [nonpos_of_mul_nonpos_left hle hy_sum_pos]

/-- Minc upper bound: for any nonnegative irreducible real matrix `M`, `M.realSpectralRadius` is at
most the maximum row sum. -/
theorem realSpectralRadius_le_sup_rowSum {V : Type*} [Fintype V] [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsIrreducible) :
    M.realSpectralRadius ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ ∑ j : V, M i j := by
  obtain ⟨y, hy_pos, hsum0⟩ := exists_pos_left_perron hM
  set hi := Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ ∑ j : V, M i j
  have hy_sum_pos : 0 < ∑ i : V, y i :=
    Finset.sum_pos (fun i _ ↦ hy_pos i) Finset.univ_nonempty
  have hge : ∑ i : V, y i * ((∑ j : V, M i j) - M.realSpectralRadius) ≤
      (hi - M.realSpectralRadius) * ∑ i : V, y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hihi := Finset.le_sup' (f := fun k : V ↦ ∑ j : V, M k j) (Finset.mem_univ i)
    nlinarith [hy_pos i]
  rw [hsum0] at hge
  linarith [nonneg_of_mul_nonneg_left hge hy_sum_pos]

private lemma inf_eq_sup_rowSum_of_const {V : Type*} [Fintype V] [Nonempty V] {M : Matrix V V ℝ}
    (hall : ∀ i j : V, (∑ k : V, M i k) = ∑ k : V, M j k) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : V ↦ ∑ j : V, M i j) =
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ ∑ j : V, M i j := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hlo : (Finset.univ.inf' Finset.univ_nonempty fun i : V ↦ ∑ j : V, M i j) =
      ∑ k : V, M i₀ k :=
    le_antisymm (Finset.inf'_le (f := fun i : V ↦ ∑ j : V, M i j) (Finset.mem_univ i₀))
      (Finset.le_inf' _ _ fun i _ ↦ (hall i₀ i).le)
  have hhi : (Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ ∑ j : V, M i j) =
      ∑ k : V, M i₀ k :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hall i i₀).le)
      (Finset.le_sup' (f := fun i : V ↦ ∑ j : V, M i j) (Finset.mem_univ i₀))
  exact hlo.trans hhi.symm

/-- Lower equality in Minc's row-sum bound holds if and only if all row sums of `M` are equal. -/
theorem realSpectralRadius_eq_inf_rowSum_iff {V : Type*} [Fintype V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsIrreducible) :
    M.realSpectralRadius =
        (Finset.univ.inf' Finset.univ_nonempty fun i : V ↦ ∑ j : V, M i j) ↔
      ∀ i j : V, (∑ k : V, M i k) = ∑ k : V, M j k := by
  set lo := Finset.univ.inf' Finset.univ_nonempty fun i : V ↦ ∑ j : V, M i j
  refine ⟨fun heq i j ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨y, hy_pos, hsum0⟩ := exists_pos_left_perron hM
    rw [heq] at hsum0
    have hall_lo : ∀ u : V, ∑ k : V, M u k = lo := fun u ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        mul_nonneg (hy_pos w).le (sub_nonneg.mpr
          (Finset.inf'_le (f := fun m : V ↦ ∑ k : V, M m k) (Finset.mem_univ w)))).mp
        hsum0 u (Finset.mem_univ u)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (hy_pos u).ne')
    exact (hall_lo i).trans (hall_lo j).symm
  · linarith [inf_rowSum_le_realSpectralRadius hM, realSpectralRadius_le_sup_rowSum hM,
      inf_eq_sup_rowSum_of_const hall]

/-- Upper equality in Minc's row-sum bound holds if and only if all row sums of `M` are equal. -/
theorem realSpectralRadius_eq_sup_rowSum_iff {V : Type*} [Fintype V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsIrreducible) :
    M.realSpectralRadius =
        (Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ ∑ j : V, M i j) ↔
      ∀ i j : V, (∑ k : V, M i k) = ∑ k : V, M j k := by
  set hi := Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ ∑ j : V, M i j
  refine ⟨fun heq i j ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨y, hy_pos, hsum0⟩ := exists_pos_left_perron hM
    rw [heq] at hsum0
    have hsum_neg : ∑ u : V, y u * (hi - ∑ k : V, M u k) = 0 := by
      have hrew : (∑ u : V, y u * (hi - ∑ k : V, M u k)) =
          -(∑ u : V, y u * ((∑ k : V, M u k) - hi)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew, hsum0, neg_zero]
    have hall_hi : ∀ u : V, ∑ k : V, M u k = hi := fun u ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        mul_nonneg (hy_pos w).le (sub_nonneg.mpr
          (Finset.le_sup' (f := fun m : V ↦ ∑ k : V, M m k) (Finset.mem_univ w)))).mp
        hsum_neg u (Finset.mem_univ u)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (hy_pos u).ne')).symm
    exact (hall_hi i).trans (hall_hi j).symm
  · linarith [inf_rowSum_le_realSpectralRadius hM, realSpectralRadius_le_sup_rowSum hM,
      inf_eq_sup_rowSum_of_const hall]

end MincRowSumBounds

/-! ### 4. Second Reciprocal Transmission Bounds on $\rho(RD_\alpha(G))$ and $\alpha = 1$ Erratum -/

section SecondReciprocalTransmissionBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The *second reciprocal transmission* $RT_u = \sum_{v \ne u} RD_{u,v} RTr_G(v)$ of vertex `u`
in `G`. -/
noncomputable def secondReciprocalTransmission (G : SimpleGraph V) (u : V) : ℝ :=
  ∑ v ∈ Finset.univ.erase u, reciprocalDistMatrix G u v * reciprocalTransmission G v

theorem secondReciprocalTransmission_def (G : SimpleGraph V) :
    secondReciprocalTransmission G =
      fun u ↦ ∑ v ∈ Finset.univ.erase u,
        reciprocalDistMatrix G u v * reciprocalTransmission G v := by rfl

@[simp, grind =] theorem secondReciprocalTransmission_apply (G : SimpleGraph V) (u : V) :
    secondReciprocalTransmission G u =
      ∑ v ∈ Finset.univ.erase u, reciprocalDistMatrix G u v * reciprocalTransmission G v := by rfl

/-- Sum over all vertices equals `secondReciprocalTransmission G u` since `RD_{u,u} = 0`. -/
theorem secondReciprocalTransmission_eq_sum (G : SimpleGraph V) (u : V) :
    secondReciprocalTransmission G u =
      ∑ v : V, reciprocalDistMatrix G u v * reciprocalTransmission G v := by
  rw [secondReciprocalTransmission_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    reciprocalDistMatrix_apply_self, zero_mul, zero_add]

private noncomputable def conjGenReciprocalDistMatrix (α : ℝ) (G : SimpleGraph V) :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦
    (reciprocalTransmission G u)⁻¹ * genReciprocalDistMatrix α G u v * reciprocalTransmission G v

private lemma rowSum_conjGenReciprocalDistMatrix [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (α : ℝ) (u : V) :
    ∑ v : V, conjGenReciprocalDistMatrix α G u v =
      α * reciprocalTransmission G u +
        (1 - α) * secondReciprocalTransmission G u / reciprocalTransmission G u := by
  have hpos : reciprocalTransmission G u ≠ 0 := (Connected.reciprocalTransmission_pos hG u).ne'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hdiag : conjGenReciprocalDistMatrix α G u u = α * reciprocalTransmission G u := by
    simp only [conjGenReciprocalDistMatrix, Matrix.of_apply, genReciprocalDistMatrix_apply_self]
    field_simp [hpos]
  have hoff : ∑ v ∈ Finset.univ.erase u, conjGenReciprocalDistMatrix α G u v =
      (1 - α) * secondReciprocalTransmission G u / reciprocalTransmission G u := by
    rw [secondReciprocalTransmission_apply, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    simp only [conjGenReciprocalDistMatrix, Matrix.of_apply,
      genReciprocalDistMatrix_apply_ne α G huv]; ring
  rw [hdiag, hoff]

private lemma isIrreducible_conjGenReciprocalDistMatrix [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (conjGenReciprocalDistMatrix α G).IsIrreducible := by
  have hnn : ∀ u v : V, 0 ≤ conjGenReciprocalDistMatrix α G u v := fun u v ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (reciprocalTransmission_nonneg G u))
      (genReciprocalDistMatrix_nonneg hα0 hα1.le G u v)) (reciprocalTransmission_nonneg G v)
  refine ⟨hnn, fun u v ↦ ?_⟩
  let _ : Quiver V := (conjGenReciprocalDistMatrix α G).toQuiver
  have hpos_ne : ∀ {a b : V}, a ≠ b → 0 < conjGenReciprocalDistMatrix α G a b := fun hab ↦ by
    simp only [conjGenReciprocalDistMatrix, Matrix.of_apply,
      genReciprocalDistMatrix_apply_ne α G hab]
    exact mul_pos (mul_pos (inv_pos.mpr (Connected.reciprocalTransmission_pos hG _))
      (mul_pos (sub_pos.mpr hα1) (Connected.reciprocalDistMatrix_pos_of_ne hG hab)))
      (Connected.reciprocalTransmission_pos hG _)
  by_cases huv : u = v
  · subst huv; obtain ⟨w, hwu⟩ := exists_ne u
    refine ⟨(Quiver.Hom.toPath (PLift.up (hpos_ne hwu.symm))).comp
      (Quiver.Hom.toPath (PLift.up (hpos_ne hwu))), ?_⟩
    rw [@Quiver.Path.length_comp V (conjGenReciprocalDistMatrix α G).toQuiver,
      @Quiver.Path.length_toPath V (conjGenReciprocalDistMatrix α G).toQuiver,
      @Quiver.Path.length_toPath V (conjGenReciprocalDistMatrix α G).toQuiver]; omega
  · refine ⟨Quiver.Hom.toPath (PLift.up (hpos_ne huv)), ?_⟩
    rw [@Quiver.Path.length_toPath V (conjGenReciprocalDistMatrix α G).toQuiver]
    exact Nat.one_pos

private lemma realSpectralRadius_conjGenReciprocalDistMatrix [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (conjGenReciprocalDistMatrix α G).realSpectralRadius = genReciprocalDistSpectralRadius α G := by
  let x := Connected.genReciprocalDistPerronVec hG hα0 hα1
  let w : V → ℝ := fun u ↦ (reciprocalTransmission G u)⁻¹ * x u
  have hw_pos : ∀ u : V, 0 < w u := fun u ↦
    mul_pos (inv_pos.mpr (Connected.reciprocalTransmission_pos hG u))
      (Connected.genReciprocalDistPerronVec_pos hG hα0 hα1 u)
  have hBw : conjGenReciprocalDistMatrix α G *ᵥ w = genReciprocalDistSpectralRadius α G • w := by
    ext u
    have hrow := congrFun (Connected.genReciprocalDistMatrix_mulVec_perronVec hG hα0 hα1) u
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow ⊢
    have hsum : (∑ v : V, conjGenReciprocalDistMatrix α G u v * w v) =
        (reciprocalTransmission G u)⁻¹ * ∑ v : V, genReciprocalDistMatrix α G u v * x v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hv : reciprocalTransmission G v ≠ 0 := (Connected.reciprocalTransmission_pos hG v).ne'
      simp only [conjGenReciprocalDistMatrix, Matrix.of_apply, w]; field_simp [hv]
    rw [hsum]; dsimp only [x, w]; rw [hrow]; ring
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (isIrreducible_conjGenReciprocalDistMatrix hG hα0 hα1).nonneg hw_pos hBw

/-- Lower bound on `genReciprocalDistSpectralRadius α G` in terms of `RTr_G(u)` and `RT_u` for a
connected graph `G` and `0 ≤ α ≤ 1`. -/
theorem Connected.inf_add_secondReciprocalTransmission_le_genReciprocalDistSpectralRadius
    [Nonempty V] {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (Finset.univ.inf' Finset.univ_nonempty fun u : V ↦
        α * reciprocalTransmission G u +
          (1 - α) * secondReciprocalTransmission G u / reciprocalTransmission G u) ≤
      genReciprocalDistSpectralRadius α G := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [genReciprocalDistSpectralRadius_subsingleton]
    have h0 : (Finset.univ.inf' Finset.univ_nonempty fun u : V ↦
        α * reciprocalTransmission G u +
          (1 - α) * secondReciprocalTransmission G u / reciprocalTransmission G u) = 0 :=
      (Finset.inf'_congr Finset.univ_nonempty rfl (g := fun _ : V ↦ (0 : ℝ)) fun u _ ↦ by
        rw [reciprocalTransmission_eq_zero_of_subsingleton G u]; simp).trans (by simp)
    exact h0.le
  · rcases eq_or_lt_of_le hα1 with rfl | hlt
    · rw [genReciprocalDistSpectralRadius_one]
      have hcongr : (Finset.univ.inf' Finset.univ_nonempty fun u : V ↦
          (1 : ℝ) * reciprocalTransmission G u +
            (1 - 1) * secondReciprocalTransmission G u / reciprocalTransmission G u) =
          minReciprocalTransmission G := by
        rw [minReciprocalTransmission_def]
        exact Finset.inf'_congr Finset.univ_nonempty rfl fun u _ ↦ by simp
      rw [hcongr]
      exact minReciprocalTransmission_le_maxReciprocalTransmission G
    · rw [← realSpectralRadius_conjGenReciprocalDistMatrix hG hα0 hlt]
      exact (Finset.inf'_congr Finset.univ_nonempty rfl fun u _ ↦
        (rowSum_conjGenReciprocalDistMatrix hG α u).symm).trans_le
        (inf_rowSum_le_realSpectralRadius (isIrreducible_conjGenReciprocalDistMatrix hG hα0 hlt))

/-- Upper bound on `genReciprocalDistSpectralRadius α G` in terms of `RTr_G(u)` and `RT_u` for a
connected graph `G` and `0 ≤ α ≤ 1`. -/
theorem Connected.genReciprocalDistSpectralRadius_le_sup_add_secondReciprocalTransmission
    [Nonempty V] {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistSpectralRadius α G ≤
      Finset.univ.sup' Finset.univ_nonempty fun u : V ↦
        α * reciprocalTransmission G u +
          (1 - α) * secondReciprocalTransmission G u / reciprocalTransmission G u := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [genReciprocalDistSpectralRadius_subsingleton]
    have h0 : (Finset.univ.sup' Finset.univ_nonempty fun u : V ↦
        α * reciprocalTransmission G u +
          (1 - α) * secondReciprocalTransmission G u / reciprocalTransmission G u) = 0 :=
      (Finset.sup'_congr Finset.univ_nonempty rfl (g := fun _ : V ↦ (0 : ℝ)) fun u _ ↦ by
        rw [reciprocalTransmission_eq_zero_of_subsingleton G u]; simp).trans (by simp)
    exact h0.symm.le
  · rcases eq_or_lt_of_le hα1 with rfl | hlt
    · rw [genReciprocalDistSpectralRadius_one, maxReciprocalTransmission_def]
      exact (Finset.sup'_congr Finset.univ_nonempty rfl fun u _ ↦ by simp).symm.le
    · rw [← realSpectralRadius_conjGenReciprocalDistMatrix hG hα0 hlt]
      exact (realSpectralRadius_le_sup_rowSum
        (isIrreducible_conjGenReciprocalDistMatrix hG hα0 hlt)).trans_eq
        (Finset.sup'_congr Finset.univ_nonempty rfl fun u _ ↦
          rowSum_conjGenReciprocalDistMatrix hG α u)

private lemma isReciprocalTransmissionRegularGraph_of_secondTransmission_const [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1)
    (hconst : ∀ u v : V,
      α * reciprocalTransmission G u +
          (1 - α) * secondReciprocalTransmission G u / reciprocalTransmission G u =
        α * reciprocalTransmission G v +
          (1 - α) * secondReciprocalTransmission G v / reciprocalTransmission G v) :
    IsReciprocalTransmissionRegularGraph G := by
  rw [← minReciprocalTransmission_eq_maxReciprocalTransmission_iff]
  obtain ⟨u, hu⟩ := exists_eq_maxReciprocalTransmission G
  obtain ⟨v, hv⟩ := exists_eq_minReciprocalTransmission G
  set rmax := maxReciprocalTransmission G
  set rmin := minReciprocalTransmission G
  have hrmax_pos : 0 < rmax := hu ▸ Connected.reciprocalTransmission_pos hG u
  have hrmin_pos : 0 < rmin := hv ▸ Connected.reciprocalTransmission_pos hG v
  have hr_le : rmin ≤ rmax := minReciprocalTransmission_le_maxReciprocalTransmission G
  have hRT_u : rmax * rmin ≤ secondReciprocalTransmission G u := by
    have hsum : rmax * rmin = ∑ w ∈ Finset.univ.erase u, reciprocalDistMatrix G u w * rmin := by
      rw [← Finset.sum_mul, ← hu, reciprocalTransmission_def,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ u), reciprocalDistMatrix_apply_self, zero_add]
    rw [hsum, secondReciprocalTransmission_apply]
    exact Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_left
        (minReciprocalTransmission_le G w) (reciprocalDistMatrix_nonneg G u w)
  have hRT_v : secondReciprocalTransmission G v ≤ rmin * rmax := by
    have hsum : rmin * rmax = ∑ w ∈ Finset.univ.erase v, reciprocalDistMatrix G v w * rmax := by
      rw [← Finset.sum_mul, ← hv, reciprocalTransmission_def,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v), reciprocalDistMatrix_apply_self, zero_add]
    rw [hsum, secondReciprocalTransmission_apply]
    exact Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_left
        (le_maxReciprocalTransmission G w) (reciprocalDistMatrix_nonneg G v w)
  have hdiv_u : rmin ≤ secondReciprocalTransmission G u / rmax :=
    (le_div_iff₀ hrmax_pos).mpr (by linarith)
  have hdiv_v : secondReciprocalTransmission G v / rmin ≤ rmax :=
    (div_le_iff₀ hrmin_pos).mpr (by linarith)
  have heq_uv := hconst u v
  rw [hu, hv, mul_div_assoc, mul_div_assoc] at heq_uv
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  rcases eq_or_lt_of_le hα_half with rfl | hgt_half
  · have hdiv_eq : secondReciprocalTransmission G u / rmax = rmin := by linarith
    have hRT_eq : secondReciprocalTransmission G u = rmax * rmin := by
      linarith [(div_eq_iff hrmax_pos.ne').mp hdiv_eq]
    have hRT_v_eq : secondReciprocalTransmission G v = rmin * rmax := by
      have hdv : secondReciprocalTransmission G v / rmin = rmax := by linarith
      linarith [(div_eq_iff hrmin_pos.ne').mp hdv]
    have hw_min : ∀ w : V, w ≠ u → reciprocalTransmission G w = rmin := fun w hwu ↦ by
      have hdiff0 : ∑ z ∈ Finset.univ.erase u,
          reciprocalDistMatrix G u z * (reciprocalTransmission G z - rmin) = 0 := by
        have hexp : (∑ z ∈ Finset.univ.erase u,
            reciprocalDistMatrix G u z * (reciprocalTransmission G z - rmin)) =
            secondReciprocalTransmission G u -
              (∑ z ∈ Finset.univ.erase u, reciprocalDistMatrix G u z) * rmin := by
          rw [secondReciprocalTransmission_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have herase : ∑ z ∈ Finset.univ.erase u, reciprocalDistMatrix G u z = rmax := by
          rw [← hu, reciprocalTransmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            reciprocalDistMatrix_apply_self, zero_add]
        rw [hexp, herase, hRT_eq, sub_self]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        mul_nonneg (reciprocalDistMatrix_nonneg G u z)
          (sub_nonneg.mpr (minReciprocalTransmission_le G z))).mp
        hdiff0 w (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (Connected.reciprocalDistMatrix_pos_of_ne hG hwu.symm).ne')
    have hw_max : ∀ w : V, w ≠ v → reciprocalTransmission G w = rmax := fun w hwv ↦ by
      have hdiff0 : ∑ z ∈ Finset.univ.erase v,
          reciprocalDistMatrix G v z * (rmax - reciprocalTransmission G z) = 0 := by
        have hexp : (∑ z ∈ Finset.univ.erase v,
            reciprocalDistMatrix G v z * (rmax - reciprocalTransmission G z)) =
            (∑ z ∈ Finset.univ.erase v, reciprocalDistMatrix G v z) * rmax -
              secondReciprocalTransmission G v := by
          rw [secondReciprocalTransmission_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have herase : ∑ z ∈ Finset.univ.erase v, reciprocalDistMatrix G v z = rmin := by
          rw [← hv, reciprocalTransmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
            reciprocalDistMatrix_apply_self, zero_add]
        rw [hexp, herase, hRT_v_eq, sub_self]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
        mul_nonneg (reciprocalDistMatrix_nonneg G v z)
          (sub_nonneg.mpr (le_maxReciprocalTransmission G z))).mp
        hdiff0 w (Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
        (Connected.reciprocalDistMatrix_pos_of_ne hG hwv.symm).ne')).symm
    by_contra hne
    have huv : u ≠ v := fun h ↦ hne (hv.symm.trans (h ▸ hu))
    by_cases hex : ∃ w : V, w ≠ u ∧ w ≠ v
    · obtain ⟨w, hwu, hwv⟩ := hex
      exact hne ((hw_min w hwu).symm.trans (hw_max w hwv))
    · push Not at hex
      have herase_u : Finset.univ.erase u = {v} := by
        ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
        exact ⟨fun hwu ↦ hex w hwu, fun hwv ↦ hwv ▸ huv.symm⟩
      have herase_v : Finset.univ.erase v = {u} := by
        ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
        exact ⟨fun hwv ↦ by by_contra hwu; exact hwv (hex w hwu), fun hwu ↦ hwu ▸ huv⟩
      have hru : rmax = reciprocalDistMatrix G u v := by
        rw [← hu, reciprocalTransmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
          reciprocalDistMatrix_apply_self, zero_add, herase_u, Finset.sum_singleton]
      have hrv : rmin = reciprocalDistMatrix G v u := by
        rw [← hv, reciprocalTransmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
          reciprocalDistMatrix_apply_self, zero_add, herase_v, Finset.sum_singleton]
      have hsym : reciprocalDistMatrix G v u = reciprocalDistMatrix G u v := by
        simp [reciprocalDistMatrix_apply, G.dist_comm]
      exact hne (hrv.trans (hsym.trans hru.symm))
  · nlinarith [mul_le_mul_of_nonneg_left hdiv_u h1mα.le,
      mul_le_mul_of_nonneg_left hdiv_v h1mα.le]

private lemma secondTransmission_term_eq_of_regular [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {r : ℝ} (hr : ∀ v : V, reciprocalTransmission G v = r) (α : ℝ) (u : V) :
    α * reciprocalTransmission G u +
      (1 - α) * secondReciprocalTransmission G u / reciprocalTransmission G u = r := by
  have hr_ne : r ≠ 0 := hr u ▸ (Connected.reciprocalTransmission_pos hG u).ne'
  have herase : ∑ v ∈ Finset.univ.erase u, reciprocalDistMatrix G u v = r := by
    rw [← hr u, reciprocalTransmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      reciprocalDistMatrix_apply_self, zero_add]
  have hRT : secondReciprocalTransmission G u = r * r := by
    rw [secondReciprocalTransmission_apply]; simp_rw [hr]
    rw [← Finset.sum_mul, herase]
  rw [hr u, hRT]; field_simp [hr_ne]; ring

/-- If every vertex of `G` has reciprocal transmission `r`, then `ρ(RD_α(G)) = r` for
`0 ≤ α ≤ 1`. -/
theorem genReciprocalDistSpectralRadius_eq_of_regular [Nonempty V] {G : SimpleGraph V}
    {α r : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : ∀ v : V, reciprocalTransmission G v = r) :
    genReciprocalDistSpectralRadius α G = r := by
  rw [genReciprocalDistSpectralRadius_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (v := Function.const V 1)
    (genReciprocalDistMatrix_nonneg hα0 hα1 G) (fun _ : V ↦ zero_lt_one) ?_
  ext u
  rw [genReciprocalDistMatrix_mulVec_const, hr u, one_mul, Pi.smul_apply, Function.const_apply,
    smul_eq_mul, mul_one]

/-- Repaired lower-bound equality characterization for `1 / 2 ≤ α < 1`: lower equality in the
second-reciprocal-transmission bound holds if and only if `G` is reciprocal transmission regular. -/
theorem Connected.genReciprocalDistSpectralRadius_eq_inf_secondReciprocalTransmission_iff
    [Nonempty V] {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα_half : 1 / 2 ≤ α)
    (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G =
        (Finset.univ.inf' Finset.univ_nonempty fun u : V ↦
          α * reciprocalTransmission G u +
            (1 - α) * secondReciprocalTransmission G u / reciprocalTransmission G u) ↔
      IsReciprocalTransmissionRegularGraph G := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · refine iff_of_true ?_ ((isReciprocalTransmissionRegularGraph_iff G).mpr
      ⟨0, fun v ↦ reciprocalTransmission_eq_zero_of_subsingleton G v⟩)
    rw [genReciprocalDistSpectralRadius_subsingleton]
    exact ((Finset.inf'_congr Finset.univ_nonempty rfl (g := fun _ : V ↦ (0 : ℝ)) fun u _ ↦ by
      rw [reciprocalTransmission_eq_zero_of_subsingleton G u]; simp).trans (by simp)).symm
  · have hα0 : 0 ≤ α := by linarith
    have hirr := isIrreducible_conjGenReciprocalDistMatrix hG hα0 hα1
    refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
    · rw [← realSpectralRadius_conjGenReciprocalDistMatrix hG hα0 hα1,
        Finset.inf'_congr Finset.univ_nonempty rfl fun u _ ↦
          (rowSum_conjGenReciprocalDistMatrix hG α u).symm] at heq
      have hall := (realSpectralRadius_eq_inf_rowSum_iff hirr).mp heq
      exact isReciprocalTransmissionRegularGraph_of_secondTransmission_const hG hα_half hα1
        fun u v ↦ (rowSum_conjGenReciprocalDistMatrix hG α u).symm.trans
          ((hall u v).trans (rowSum_conjGenReciprocalDistMatrix hG α v))
    · obtain ⟨r, hr⟩ := isReciprocalTransmissionRegularGraph_iff G |>.mp hreg
      rw [genReciprocalDistSpectralRadius_eq_of_regular hα0 hα1.le hr]
      symm
      exact (Finset.inf'_congr Finset.univ_nonempty rfl fun u _ ↦
        secondTransmission_term_eq_of_regular hG hr α u).trans (by simp)

/-- Repaired upper-bound equality characterization for `1 / 2 ≤ α < 1`: upper equality in the
second-reciprocal-transmission bound holds if and only if `G` is reciprocal transmission regular. -/
theorem Connected.genReciprocalDistSpectralRadius_eq_sup_secondReciprocalTransmission_iff
    [Nonempty V] {G : SimpleGraph V} (hG : G.Connected) {α : ℝ} (hα_half : 1 / 2 ≤ α)
    (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G =
        (Finset.univ.sup' Finset.univ_nonempty fun u : V ↦
          α * reciprocalTransmission G u +
            (1 - α) * secondReciprocalTransmission G u / reciprocalTransmission G u) ↔
      IsReciprocalTransmissionRegularGraph G := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · refine iff_of_true ?_ ((isReciprocalTransmissionRegularGraph_iff G).mpr
      ⟨0, fun v ↦ reciprocalTransmission_eq_zero_of_subsingleton G v⟩)
    rw [genReciprocalDistSpectralRadius_subsingleton]
    exact ((Finset.sup'_congr Finset.univ_nonempty rfl (g := fun _ : V ↦ (0 : ℝ)) fun u _ ↦ by
      rw [reciprocalTransmission_eq_zero_of_subsingleton G u]; simp).trans (by simp)).symm
  · have hα0 : 0 ≤ α := by linarith
    have hirr := isIrreducible_conjGenReciprocalDistMatrix hG hα0 hα1
    refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
    · rw [← realSpectralRadius_conjGenReciprocalDistMatrix hG hα0 hα1,
        Finset.sup'_congr Finset.univ_nonempty rfl fun u _ ↦
          (rowSum_conjGenReciprocalDistMatrix hG α u).symm] at heq
      have hall := (realSpectralRadius_eq_sup_rowSum_iff hirr).mp heq
      exact isReciprocalTransmissionRegularGraph_of_secondTransmission_const hG hα_half hα1
        fun u v ↦ (rowSum_conjGenReciprocalDistMatrix hG α u).symm.trans
          ((hall u v).trans (rowSum_conjGenReciprocalDistMatrix hG α v))
    · obtain ⟨r, hr⟩ := isReciprocalTransmissionRegularGraph_iff G |>.mp hreg
      rw [genReciprocalDistSpectralRadius_eq_of_regular hα0 hα1.le hr]
      symm
      exact (Finset.sup'_congr Finset.univ_nonempty rfl fun u _ ↦
        secondTransmission_term_eq_of_regular hG hr α u).trans (by simp)

/-- **Source discrepancy counterexample** at `α = 1`: on $P_3$ (`SimpleGraph.pathGraph 3`), `α = 1`
satisfies `1 / 2 ≤ α ≤ 1` and achieves upper-bound equality in the second-reciprocal-transmission
bound (`2 = 2`), yet $P_3$ is not reciprocal transmission regular. -/
theorem genReciprocalDistSpectralRadius_one_pathGraph_three_secondTransmission_errata :
    let G := SimpleGraph.pathGraph 3
    G.Connected ∧ (1 / 2 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧
      genReciprocalDistSpectralRadius 1 G =
        (Finset.univ.sup' Finset.univ_nonempty fun u : Fin 3 ↦
          (1 : ℝ) * reciprocalTransmission G u +
            (1 - 1) * secondReciprocalTransmission G u / reciprocalTransmission G u) ∧
      ¬ IsReciprocalTransmissionRegularGraph G := by
  intro G
  refine ⟨connected_pathGraph_three, by norm_num, le_rfl, ?_,
    not_isReciprocalTransmissionRegularGraph_pathGraph_three⟩
  rw [genReciprocalDistSpectralRadius_one, maxReciprocalTransmission_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun u _ ↦ by simp

end SecondReciprocalTransmissionBounds

end Papers.arxiv_2204_03787
