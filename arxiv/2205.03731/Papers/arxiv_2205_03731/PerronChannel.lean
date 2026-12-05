module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yonglong Li, Pengfei Huang, Paul H.
   Siegel, "Rate-Constrained Shaping Codes for Finite-State Channels With Cost",
   arXiv:2205.03731 (v1), https://arxiv.org/abs/2205.03731v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2205_03731.Channel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Perron-Frobenius Structure and Maxentropic Markov Chain (`arXiv:2205.03731v1`, Section II)

This module develops the Perron-Frobenius eigensystem of the one-step cost-enumerator matrix
$D(S)$, the maxentropic Markov chain $P(S)$ with stationary distribution $P_v(S)$ and edge flow
$P_e(S)$, Equation (5) (repaired) and Equation (6), stationary edge flows, base-2 conditional KL
divergence, the master Gibbs KL identity, and cost-diversity separation of maxentropic kernels.

## Main declarations

- `perronRootS`, `rightPerronVec`, `leftPerronVec`, `maxentropicKernel`, `maxentropicDist`,
  `maxentropicEdgeDist`, `maxentropicAvgCost`, `maxentropicEntropyRate`.
- `maxentropicAvgCost_eq_repairedEq5RHS`, `IsStationaryEdgeFlow`, `edgeFlowEntropyRate`,
  `edgeFlowCondKL`, `edgeFlowEntropyRate_add_condKL_maxentropicKernel`, `maxentropicEntropyRate_eq`.

## Source correspondence

- `paper.tex:378-406`: Section II.A, Eqs. (4)–(6) ($P(S)$,
  repaired Eq. (5) for $W(S)$, and Eq. (6) for $H(S)$).

## Formalization Notes

- `maxentropicAvgCost_eq_repairedEq5RHS` verifies the repaired form of background Equation (5)
  (`paper.tex:396`) with `ch.cost i j` restored.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03731

open scoped BigOperators Matrix
open InformationTheory ProbabilityTheory

section PerronEigensystem

variable {V : Type*} [Fintype V] (ch : CostlyChannel V)

/-- Perron root `λ(S)` of the one-step cost-enumerator matrix `D(S)`. -/
@[expose] def perronRootS (S : ℝ) : ℝ :=
  (costEnumMatrix ch S).perronRoot

lemma perronRootS_def (S : ℝ) :
    perronRootS ch S = (costEnumMatrix ch S).perronRoot := rfl

lemma perronRootS_nonneg (S : ℝ) : 0 ≤ perronRootS ch S :=
  Matrix.perronRoot_nonneg _

lemma perronRootS_pos [Nonempty V] (S : ℝ) : 0 < perronRootS ch S :=
  Matrix.perronRoot_pos_of_isIrreducible (costEnumMatrix_isIrreducible ch S)

/-- Existence of normalized positive right and left Perron eigenvectors for
`costEnumMatrix ch S`. -/
lemma exists_normalized_perronVecs [Nonempty V] (S : ℝ) :
    ∃ u v : V → ℝ, (∀ i, 0 < u i) ∧ (∑ i, u i = 1) ∧
      costEnumMatrix ch S *ᵥ u = perronRootS ch S • u ∧
      (∀ i, 0 < v i) ∧ v ⬝ᵥ u = 1 ∧
      v ᵥ* costEnumMatrix ch S = perronRootS ch S • v := by
  obtain ⟨r, u₀, v₀, hr, hu₀, hv₀, hDu₀, hv₀D, hv₀u₀⟩ :=
    Matrix.exists_left_right_perron_eigenvectors (costEnumMatrix_isIrreducible ch S)
  have hr_eq : r = perronRootS ch S :=
    (Matrix.perronRoot_eq_of_isIrreducible_mulVec (costEnumMatrix_isIrreducible ch S)
      hr.le hu₀ hDu₀).symm
  subst hr_eq
  let c : ℝ := ∑ i, u₀ i
  have hc : 0 < c := Finset.sum_pos (fun i _ ↦ hu₀ i) Finset.univ_nonempty
  refine ⟨c⁻¹ • u₀, c • v₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact mul_pos (inv_pos.mpr hc) (hu₀ i)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hc.ne'
  · rw [Matrix.mulVec_smul, hDu₀, smul_comm]
  · intro i; exact mul_pos hc (hv₀ i)
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv₀u₀, mul_one,
      mul_inv_cancel₀ hc.ne']
  · rw [Matrix.smul_vecMul, hv₀D, smul_comm]

/-- Normalized positive right Perron eigenvector `u(S)` of `D(S)`, scaled so `∑ i, u(S) i = 1`. -/
@[expose] def rightPerronVec [Nonempty V] (S : ℝ) : V → ℝ :=
  (exists_normalized_perronVecs ch S).choose

lemma rightPerronVec_def [Nonempty V] (S : ℝ) :
    rightPerronVec ch S = (exists_normalized_perronVecs ch S).choose := rfl

/-- Normalized positive left Perron eigenvector `v(S)` of `D(S)`, scaled so `v(S) ⬝ᵥ u(S) = 1`. -/
@[expose] def leftPerronVec [Nonempty V] (S : ℝ) : V → ℝ :=
  (exists_normalized_perronVecs ch S).choose_spec.choose

lemma leftPerronVec_def [Nonempty V] (S : ℝ) :
    leftPerronVec ch S = (exists_normalized_perronVecs ch S).choose_spec.choose := rfl

lemma rightPerronVec_pos [Nonempty V] (S : ℝ) (i : V) : 0 < rightPerronVec ch S i :=
  (exists_normalized_perronVecs ch S).choose_spec.choose_spec.1 i

lemma sum_rightPerronVec [Nonempty V] (S : ℝ) : ∑ i, rightPerronVec ch S i = 1 :=
  (exists_normalized_perronVecs ch S).choose_spec.choose_spec.2.1

lemma mulVec_rightPerronVec [Nonempty V] (S : ℝ) :
    costEnumMatrix ch S *ᵥ rightPerronVec ch S = perronRootS ch S • rightPerronVec ch S :=
  (exists_normalized_perronVecs ch S).choose_spec.choose_spec.2.2.1

lemma leftPerronVec_pos [Nonempty V] (S : ℝ) (i : V) : 0 < leftPerronVec ch S i :=
  (exists_normalized_perronVecs ch S).choose_spec.choose_spec.2.2.2.1 i

lemma dotProduct_leftPerronVec_rightPerronVec [Nonempty V] (S : ℝ) :
    leftPerronVec ch S ⬝ᵥ rightPerronVec ch S = 1 :=
  (exists_normalized_perronVecs ch S).choose_spec.choose_spec.2.2.2.2.1

lemma vecMul_leftPerronVec [Nonempty V] (S : ℝ) :
    leftPerronVec ch S ᵥ* costEnumMatrix ch S = perronRootS ch S • leftPerronVec ch S :=
  (exists_normalized_perronVecs ch S).choose_spec.choose_spec.2.2.2.2.2

/-- Uniqueness of the probability-normalized nonnegative right Perron eigenvector of `D(S)`. -/
theorem eq_rightPerronVec_of_mulVec_eq [Nonempty V] (S : ℝ) {w : V → ℝ}
    (hw : IsProbDist w) {r : ℝ} (hDw : costEnumMatrix ch S *ᵥ w = r • w) :
    w = rightPerronVec ch S := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hsum := hw.sum_eq_one
    simp [h0] at hsum
  obtain ⟨c, hc, hwc⟩ := (costEnumMatrix_isIrreducible ch S).exists_pos_eq_smul_of_mulVec_eq_smul
    (rightPerronVec_pos ch S) (mulVec_rightPerronVec ch S) hw.nonneg hw_ne hDw
  have hc1 : c = 1 := by
    have hsum := congrArg (∑ i : V, · i) hwc
    simp only [hw.sum_eq_one, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      sum_rightPerronVec ch S, mul_one] at hsum
    exact hsum.symm
  rw [hwc, hc1, one_smul]

/-- Uniqueness of the `rightPerronVec`-normalized nonnegative left Perron eigenvector of `D(S)`. -/
theorem eq_leftPerronVec_of_vecMul_eq [Nonempty V] (S : ℝ) {w : V → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_dot : w ⬝ᵥ rightPerronVec ch S = 1)
    {r : ℝ} (hwD : w ᵥ* costEnumMatrix ch S = r • w) :
    w = leftPerronVec ch S := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_dot
  have hT_irr := (costEnumMatrix_isIrreducible ch S).transpose
  have hTv : (costEnumMatrix ch S)ᵀ *ᵥ leftPerronVec ch S =
      perronRootS ch S • leftPerronVec ch S := by
    rw [Matrix.mulVec_transpose]
    exact vecMul_leftPerronVec ch S
  have hTw : (costEnumMatrix ch S)ᵀ *ᵥ w = r • w := by
    rw [Matrix.mulVec_transpose]
    exact hwD
  obtain ⟨c, hc, hwc⟩ := hT_irr.exists_pos_eq_smul_of_mulVec_eq_smul
    (leftPerronVec_pos ch S) hTv hw_nn hw_ne hTw
  have hc1 : c = 1 := by
    have hdot := congrArg (· ⬝ᵥ rightPerronVec ch S) hwc
    rw [hw_dot, smul_dotProduct, dotProduct_leftPerronVec_rightPerronVec ch S, smul_eq_mul,
      mul_one] at hdot
    exact hdot.symm
  rw [hwc, hc1, one_smul]

end PerronEigensystem

section MaxentropicChain

variable {V : Type*} [Fintype V] (ch : CostlyChannel V)

/-- Transition matrix `P_{ij}(S) = D_{ij}(S) * u_j / (λ(S) * u_i)` of the maxentropic Markov
chain (`paper.tex:391`). -/
@[expose] def maxentropicKernel [Nonempty V] (S : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    costEnumMatrix ch S i j * rightPerronVec ch S j /
      (perronRootS ch S * rightPerronVec ch S i)

lemma maxentropicKernel_def [Nonempty V] (S : ℝ) :
    maxentropicKernel ch S = Matrix.of fun i j ↦
      costEnumMatrix ch S i j * rightPerronVec ch S j /
        (perronRootS ch S * rightPerronVec ch S i) := rfl

@[simp]
lemma maxentropicKernel_apply [Nonempty V] (S : ℝ) (i j : V) :
    maxentropicKernel ch S i j =
      costEnumMatrix ch S i j * rightPerronVec ch S j /
        (perronRootS ch S * rightPerronVec ch S i) := rfl

/-- Stationary vertex distribution `P_{v_i}(S) = v_i * u_i` of the maxentropic Markov chain. -/
@[expose] def maxentropicDist [Nonempty V] (S : ℝ) (i : V) : ℝ :=
  leftPerronVec ch S i * rightPerronVec ch S i

lemma maxentropicDist_def [Nonempty V] (S : ℝ) :
    maxentropicDist ch S = fun i ↦ leftPerronVec ch S i * rightPerronVec ch S i := rfl

@[simp]
lemma maxentropicDist_apply [Nonempty V] (S : ℝ) (i : V) :
    maxentropicDist ch S i = leftPerronVec ch S i * rightPerronVec ch S i := rfl

/-- Stationary edge distribution `P_{e_{ij}}(S) = P_{v_i}(S) * P_{ij}(S)` of the maxentropic
Markov chain. -/
@[expose] def maxentropicEdgeDist [Nonempty V] (S : ℝ) (e : V × V) : ℝ :=
  maxentropicDist ch S e.1 * maxentropicKernel ch S e.1 e.2

lemma maxentropicEdgeDist_def [Nonempty V] (S : ℝ) :
    maxentropicEdgeDist ch S = fun e ↦ maxentropicDist ch S e.1 * maxentropicKernel ch S e.1 e.2 :=
  rfl

@[simp]
lemma maxentropicEdgeDist_apply [Nonempty V] (S : ℝ) (e : V × V) :
    maxentropicEdgeDist ch S e = maxentropicDist ch S e.1 * maxentropicKernel ch S e.1 e.2 := rfl

lemma maxentropicKernel_nonneg [Nonempty V] (S : ℝ) (i j : V) :
    0 ≤ maxentropicKernel ch S i j := by
  rw [maxentropicKernel_apply]
  exact div_nonneg (mul_nonneg (costEnumMatrix_nonneg ch S i j) (rightPerronVec_pos ch S j).le)
    (mul_pos (perronRootS_pos ch S) (rightPerronVec_pos ch S i)).le

lemma maxentropicKernel_pos_of_adj [Nonempty V] {S : ℝ} {i j : V} (h : ch.graph.Adj i j) :
    0 < maxentropicKernel ch S i j := by
  rw [maxentropicKernel_apply, costEnumMatrix_apply_of_adj ch h]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (rightPerronVec_pos ch S j))
    (mul_pos (perronRootS_pos ch S) (rightPerronVec_pos ch S i))

lemma maxentropicKernel_eq_zero_of_not_adj [Nonempty V] {S : ℝ} {i j : V}
    (h : ¬ ch.graph.Adj i j) : maxentropicKernel ch S i j = 0 := by
  rw [maxentropicKernel_apply, costEnumMatrix_apply_of_not_adj ch h, zero_mul, zero_div]

lemma maxentropicKernel_pos_iff_adj [Nonempty V] {S : ℝ} {i j : V} :
    0 < maxentropicKernel ch S i j ↔ ch.graph.Adj i j := by
  refine ⟨fun h ↦ ?_, maxentropicKernel_pos_of_adj ch⟩
  by_contra hn
  rw [maxentropicKernel_eq_zero_of_not_adj ch hn] at h
  exact lt_irrefl 0 h

lemma isStochasticMatrix_maxentropicKernel [Nonempty V] (S : ℝ) :
    IsStochasticMatrix (maxentropicKernel ch S) := by
  refine ⟨maxentropicKernel_nonneg ch S, fun i ↦ ?_⟩
  have hrow : ∑ j : V, costEnumMatrix ch S i j * rightPerronVec ch S j =
      perronRootS ch S * rightPerronVec ch S i := by
    have h := congrFun (mulVec_rightPerronVec ch S) i
    simpa [Matrix.mulVec, dotProduct] using h
  simp_rw [maxentropicKernel_apply, ← Finset.sum_div, hrow]
  exact div_self (mul_pos (perronRootS_pos ch S) (rightPerronVec_pos ch S i)).ne'

lemma maxentropicKernel_isIrreducible [Nonempty V] (S : ℝ) :
    (maxentropicKernel ch S).IsIrreducible := by
  refine ⟨maxentropicKernel_nonneg ch S, fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := (costEnumMatrix_isIrreducible ch S).connected i j
  let φ : @Prefunctor V (costEnumMatrix ch S).toQuiver V (maxentropicKernel ch S).toQuiver :=
    @Prefunctor.mk V (costEnumMatrix ch S).toQuiver V (maxentropicKernel ch S).toQuiver id
      fun {a b} e ↦ PLift.up <| by
        change 0 < maxentropicKernel ch S a b
        have hadj : ch.graph.Adj a b := by
          by_contra hn
          have h0 : (costEnumMatrix ch S) a b = 0 := costEnumMatrix_apply_of_not_adj ch hn
          have hpos : 0 < (costEnumMatrix ch S) a b := e.down
          linarith
        exact maxentropicKernel_pos_of_adj ch hadj
  refine ⟨@Prefunctor.mapPath V (costEnumMatrix ch S).toQuiver V
    (maxentropicKernel ch S).toQuiver φ i j p, ?_⟩
  rw [@Prefunctor.length_mapPath V V (costEnumMatrix ch S).toQuiver
    (maxentropicKernel ch S).toQuiver φ i j p]
  exact hp

lemma maxentropicKernel_isUnichain [Nonempty V] [DecidableEq V] (S : ℝ) :
    (maxentropicKernel ch S).IsUnichain :=
  (maxentropicKernel_isIrreducible ch S).isUnichain (isStochasticMatrix_maxentropicKernel ch S)

lemma maxentropicDist_pos [Nonempty V] (S : ℝ) (i : V) : 0 < maxentropicDist ch S i :=
  mul_pos (leftPerronVec_pos ch S i) (rightPerronVec_pos ch S i)

lemma isProbDist_maxentropicDist [Nonempty V] (S : ℝ) :
    IsProbDist (maxentropicDist ch S) := by
  refine ⟨fun i ↦ (maxentropicDist_pos ch S i).le, ?_⟩
  simpa [maxentropicDist_apply, dotProduct] using dotProduct_leftPerronVec_rightPerronVec ch S

lemma isStationaryMeasure_maxentropicDist [Nonempty V] (S : ℝ) :
    IsStationaryMeasure (maxentropicKernel ch S) (maxentropicDist ch S) := by
  rw [isStationaryMeasure_iff]
  ext j
  rw [Matrix.vecMul, dotProduct]
  have hcol : ∑ i : V, leftPerronVec ch S i * costEnumMatrix ch S i j =
      perronRootS ch S * leftPerronVec ch S j := by
    have h := congrFun (vecMul_leftPerronVec ch S) j
    simpa [Matrix.vecMul, dotProduct] using h
  have hlam : perronRootS ch S ≠ 0 := (perronRootS_pos ch S).ne'
  have hterm : ∀ i : V,
      maxentropicDist ch S i * maxentropicKernel ch S i j =
        (rightPerronVec ch S j / perronRootS ch S) *
          (leftPerronVec ch S i * costEnumMatrix ch S i j) := fun i ↦ by
    have hui : rightPerronVec ch S i ≠ 0 := (rightPerronVec_pos ch S i).ne'
    rw [maxentropicDist_apply, maxentropicKernel_apply]
    field_simp [hui, hlam]
  simp_rw [hterm, ← Finset.mul_sum, hcol, maxentropicDist_apply]
  field_simp [hlam]

lemma maxentropicDist_eq_stationary [Nonempty V] [DecidableEq V] (S : ℝ) :
    maxentropicDist ch S = (maxentropicKernel_isUnichain ch S).stationary :=
  (maxentropicKernel_isUnichain ch S).eq_stationary
    (isProbDist_maxentropicDist ch S) (isStationaryMeasure_maxentropicDist ch S)

lemma maxentropicEdgeDist_nonneg [Nonempty V] (S : ℝ) (e : V × V) :
    0 ≤ maxentropicEdgeDist ch S e :=
  mul_nonneg (maxentropicDist_pos ch S e.1).le (maxentropicKernel_nonneg ch S e.1 e.2)

lemma maxentropicEdgeDist_eq_explicit [Nonempty V] (S : ℝ) (i j : V) :
    maxentropicEdgeDist ch S (i, j) =
      leftPerronVec ch S i * costEnumMatrix ch S i j * rightPerronVec ch S j /
        perronRootS ch S := by
  have hui : rightPerronVec ch S i ≠ 0 := (rightPerronVec_pos ch S i).ne'
  have hlam : perronRootS ch S ≠ 0 := (perronRootS_pos ch S).ne'
  rw [maxentropicEdgeDist_apply, maxentropicDist_apply, maxentropicKernel_apply]
  field_simp [hui, hlam]

lemma isProbDist_maxentropicEdgeDist [Nonempty V] (S : ℝ) :
    IsProbDist (maxentropicEdgeDist ch S) := by
  refine ⟨maxentropicEdgeDist_nonneg ch S, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [maxentropicEdgeDist_apply, ← Finset.mul_sum,
    (isStochasticMatrix_maxentropicKernel ch S).row_sum, mul_one]
  exact (isProbDist_maxentropicDist ch S).sum_eq_one

lemma sum_maxentropicEdgeDist_row [Nonempty V] (S : ℝ) (i : V) :
    ∑ j : V, maxentropicEdgeDist ch S (i, j) = maxentropicDist ch S i := by
  simp_rw [maxentropicEdgeDist_apply, ← Finset.mul_sum,
    (isStochasticMatrix_maxentropicKernel ch S).row_sum, mul_one]

lemma sum_maxentropicEdgeDist_col [Nonempty V] (S : ℝ) (i : V) :
    ∑ j : V, maxentropicEdgeDist ch S (j, i) = maxentropicDist ch S i := by
  simpa [Matrix.vecMul, dotProduct, maxentropicEdgeDist_apply] using
    congrFun (isStationaryMeasure_maxentropicDist ch S) i

/-- Average edge cost `W(S)` of the maxentropic Markov chain. -/
@[expose] def maxentropicAvgCost [Nonempty V] (S : ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, maxentropicEdgeDist ch S (i, j) * ch.cost i j

lemma maxentropicAvgCost_def [Nonempty V] (S : ℝ) :
    maxentropicAvgCost ch S = ∑ i : V, ∑ j : V, maxentropicEdgeDist ch S (i, j) * ch.cost i j := rfl

lemma maxentropicAvgCost_nonneg [Nonempty V] (S : ℝ) : 0 ≤ maxentropicAvgCost ch S :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (maxentropicEdgeDist_nonneg ch S (i, j)) (ch.cost_nonneg i j)

/-- Verification of repaired Equation (5) (`paper.tex:396`): `maxentropicAvgCost ch S` equals
`repairedEq5RHS ch S (perronRootS ch S) (maxentropicDist ch S) (rightPerronVec ch S)`. -/
theorem maxentropicAvgCost_eq_repairedEq5RHS [Nonempty V] (S : ℝ) :
    maxentropicAvgCost ch S =
      repairedEq5RHS ch S (perronRootS ch S) (maxentropicDist ch S) (rightPerronVec ch S) := by
  have hrep :
      repairedEq5RHS ch S (perronRootS ch S) (maxentropicDist ch S) (rightPerronVec ch S) =
        (1 / perronRootS ch S) * ∑ i : V, ∑ j : V,
          maxentropicDist ch S i * costEnumMatrix ch S i j *
            (rightPerronVec ch S j / rightPerronVec ch S i) * ch.cost i j := rfl
  rw [maxentropicAvgCost_def, hrep, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hui : rightPerronVec ch S i ≠ 0 := (rightPerronVec_pos ch S i).ne'
  have hlam : perronRootS ch S ≠ 0 := (perronRootS_pos ch S).ne'
  rw [maxentropicEdgeDist_apply, maxentropicKernel_apply]
  field_simp [hui, hlam]

/-- Base-2 entropy rate `H(S)` of the maxentropic Markov chain. -/
@[expose] def maxentropicEntropyRate [Nonempty V] (S : ℝ) : ℝ :=
  -∑ i : V, ∑ j : V,
    maxentropicDist ch S i * maxentropicKernel ch S i j *
      Real.logb 2 (maxentropicKernel ch S i j)

lemma maxentropicEntropyRate_def [Nonempty V] (S : ℝ) :
    maxentropicEntropyRate ch S = -∑ i : V, ∑ j : V,
      maxentropicDist ch S i * maxentropicKernel ch S i j *
        Real.logb 2 (maxentropicKernel ch S i j) := rfl

lemma maxentropicEntropyRate_eq_inv_log_two_mul_markovEntropyRate [Nonempty V] (S : ℝ) :
    maxentropicEntropyRate ch S =
      (Real.log 2)⁻¹ * markovEntropyRate (maxentropicDist ch S) (maxentropicKernel ch S) := by
  rw [maxentropicEntropyRate_def, markovEntropyRate_def, mul_neg, neg_inj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.logb]
  ring

lemma maxentropicEntropyRate_nonneg [Nonempty V] (S : ℝ) : 0 ≤ maxentropicEntropyRate ch S := by
  rw [maxentropicEntropyRate_eq_inv_log_two_mul_markovEntropyRate]
  exact mul_nonneg (inv_nonneg.mpr (Real.log_pos (by norm_num)).le)
    (markovEntropyRate_nonneg (isProbDist_maxentropicDist ch S)
      (isStochasticMatrix_maxentropicKernel ch S))

private lemma logb_maxentropicKernel_of_adj [Nonempty V] {S : ℝ} {i j : V}
    (hij : ch.graph.Adj i j) :
    Real.logb 2 (maxentropicKernel ch S i j) =
      (-S * ch.cost i j) + Real.logb 2 (rightPerronVec ch S j) -
        (Real.logb 2 (perronRootS ch S) + Real.logb 2 (rightPerronVec ch S i)) := by
  have hP : maxentropicKernel ch S i j =
      ((2 : ℝ) ^ (-S * ch.cost i j) * rightPerronVec ch S j) /
        (perronRootS ch S * rightPerronVec ch S i) := by
    rw [maxentropicKernel_apply, costEnumMatrix_apply_of_adj ch hij]
  have hnum := mul_pos (Real.rpow_pos_of_pos zero_lt_two (-S * ch.cost i j))
    (rightPerronVec_pos ch S j)
  have hden := mul_pos (perronRootS_pos ch S) (rightPerronVec_pos ch S i)
  rw [hP, Real.logb_div hnum.ne' hden.ne',
    Real.logb_mul (Real.rpow_pos_of_pos zero_lt_two _).ne' (rightPerronVec_pos ch S j).ne',
    Real.logb_mul (perronRootS_pos ch S).ne' (rightPerronVec_pos ch S i).ne',
    Real.logb_rpow zero_lt_two (by norm_num)]

private lemma sum_edge_logb_telescope [Nonempty V] (S : ℝ) {P_e : V × V → ℝ}
    (hflow : ∀ i : V, ∑ j : V, P_e (j, i) = ∑ j : V, P_e (i, j)) :
    ∑ i : V, ∑ j : V, P_e (i, j) *
      (Real.logb 2 (rightPerronVec ch S i) - Real.logb 2 (rightPerronVec ch S j)) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hL : ∑ i : V, ∑ j : V, P_e (i, j) * Real.logb 2 (rightPerronVec ch S i) =
      ∑ i : V, (∑ j : V, P_e (i, j)) * Real.logb 2 (rightPerronVec ch S i) :=
    Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
  have hR : ∑ i : V, ∑ j : V, P_e (i, j) * Real.logb 2 (rightPerronVec ch S j) =
      ∑ j : V, (∑ i : V, P_e (j, i)) * Real.logb 2 (rightPerronVec ch S j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, hflow j]
  rw [hL, hR, sub_self]

/-- Equation (6) (`paper.tex:402`): `H(S) = log₂ λ(S) + S * W(S)`. -/
theorem maxentropicEntropyRate_eq [Nonempty V] (S : ℝ) :
    maxentropicEntropyRate ch S = Real.logb 2 (perronRootS ch S) + S * maxentropicAvgCost ch S := by
  rw [maxentropicEntropyRate_def, maxentropicAvgCost_def, ← Finset.sum_neg_distrib]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ i j : V,
      -(maxentropicDist ch S i * maxentropicKernel ch S i j *
          Real.logb 2 (maxentropicKernel ch S i j)) =
        S * (maxentropicEdgeDist ch S (i, j) * ch.cost i j) +
          maxentropicEdgeDist ch S (i, j) * Real.logb 2 (perronRootS ch S) +
          maxentropicEdgeDist ch S (i, j) *
            (Real.logb 2 (rightPerronVec ch S i) - Real.logb 2 (rightPerronVec ch S j)) := by
    intro i j
    by_cases hadj : ch.graph.Adj i j
    · rw [logb_maxentropicKernel_of_adj ch hadj, maxentropicEdgeDist_apply]; ring
    · rw [maxentropicEdgeDist_apply, maxentropicKernel_eq_zero_of_not_adj ch hadj]; simp
  simp_rw [← Finset.sum_neg_distrib, hterm, Finset.sum_add_distrib]
  have hsum_pe : ∑ i : V, ∑ j : V, maxentropicEdgeDist ch S (i, j) = 1 := by
    simpa [Fintype.sum_prod_type] using (isProbDist_maxentropicEdgeDist ch S).sum_eq_one
  have hconst : ∑ i : V, ∑ j : V,
      maxentropicEdgeDist ch S (i, j) * Real.logb 2 (perronRootS ch S) =
      Real.logb 2 (perronRootS ch S) := by simp_rw [← Finset.sum_mul, hsum_pe, one_mul]
  have htel := sum_edge_logb_telescope ch S fun i ↦ by
    rw [sum_maxentropicEdgeDist_col ch S i, sum_maxentropicEdgeDist_row ch S i]
  rw [hconst, htel, add_zero, add_comm]

end MaxentropicChain

section StationaryEdgeFlowsAndGibbsKL

variable {V : Type*} [Fintype V] (ch : CostlyChannel V)

/-- Average edge cost of a joint edge distribution `P_e : V × V → ℝ`. -/
@[expose] def edgeFlowAvgCost (P_e : V × V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, P_e (i, j) * ch.cost i j

lemma edgeFlowAvgCost_def (P_e : V × V → ℝ) :
    edgeFlowAvgCost ch P_e = ∑ i : V, ∑ j : V, P_e (i, j) * ch.cost i j := rfl

lemma edgeFlowAvgCost_eq_sum_prod (P_e : V × V → ℝ) :
    edgeFlowAvgCost ch P_e = ∑ e : V × V, P_e e * ch.cost e.1 e.2 := by
  rw [edgeFlowAvgCost_def, Fintype.sum_prod_type]

lemma maxentropicAvgCost_eq_edgeFlowAvgCost [Nonempty V] (S : ℝ) :
    maxentropicAvgCost ch S = edgeFlowAvgCost ch (maxentropicEdgeDist ch S) := rfl

/-- Outgoing vertex marginal `P_{v_i} = ∑ j, P_e (i, j)` of an edge distribution `P_e`. -/
@[expose] def edgeFlowVertexMarginal (P_e : V × V → ℝ) (i : V) : ℝ :=
  ∑ j : V, P_e (i, j)

lemma edgeFlowVertexMarginal_def (P_e : V × V → ℝ) :
    edgeFlowVertexMarginal P_e = fun i ↦ ∑ j : V, P_e (i, j) := rfl

@[simp]
lemma edgeFlowVertexMarginal_apply (P_e : V × V → ℝ) (i : V) :
    edgeFlowVertexMarginal P_e i = ∑ j : V, P_e (i, j) := rfl

/-- A joint edge distribution `P_e : V × V → ℝ` is a stationary edge flow on `ch` if it is a
probability distribution supported on edges of `ch.graph` satisfying flow conservation
`∑ j, P_e (j, i) = ∑ j, P_e (i, j)`. -/
def IsStationaryEdgeFlow (P_e : V × V → ℝ) : Prop :=
  IsProbDist P_e ∧
    (∀ i j, ¬ ch.graph.Adj i j → P_e (i, j) = 0) ∧
    (∀ i, ∑ j, P_e (j, i) = ∑ j, P_e (i, j))

lemma isStationaryEdgeFlow_def (P_e : V × V → ℝ) :
    IsStationaryEdgeFlow ch P_e ↔
      IsProbDist P_e ∧
        (∀ i j, ¬ ch.graph.Adj i j → P_e (i, j) = 0) ∧
        (∀ i, ∑ j, P_e (j, i) = ∑ j, P_e (i, j)) := Iff.rfl

lemma IsStationaryEdgeFlow.isProbDist {ch : CostlyChannel V} {P_e : V × V → ℝ}
    (hP : IsStationaryEdgeFlow ch P_e) : IsProbDist P_e := hP.1

lemma IsStationaryEdgeFlow.nonempty {ch : CostlyChannel V} {P_e : V × V → ℝ}
    (hP : IsStationaryEdgeFlow ch P_e) : Nonempty V :=
  ⟨(hP.isProbDist.nonempty.some).1⟩

lemma IsStationaryEdgeFlow.eq_zero_of_not_adj {ch : CostlyChannel V} {P_e : V × V → ℝ}
    (hP : IsStationaryEdgeFlow ch P_e) {i j : V} (h : ¬ ch.graph.Adj i j) : P_e (i, j) = 0 :=
  hP.2.1 i j h

lemma IsStationaryEdgeFlow.flow_conservation {ch : CostlyChannel V} {P_e : V × V → ℝ}
    (hP : IsStationaryEdgeFlow ch P_e) (i : V) :
    ∑ j, P_e (j, i) = edgeFlowVertexMarginal P_e i :=
  hP.2.2 i

lemma IsStationaryEdgeFlow.isProbDist_vertexMarginal {ch : CostlyChannel V} {P_e : V × V → ℝ}
    (hP : IsStationaryEdgeFlow ch P_e) : IsProbDist (edgeFlowVertexMarginal P_e) := by
  refine ⟨fun i ↦ Finset.sum_nonneg fun j _ ↦ hP.isProbDist.nonneg (i, j), ?_⟩
  simpa [edgeFlowVertexMarginal_apply, Fintype.sum_prod_type] using hP.isProbDist.sum_eq_one

lemma IsStationaryEdgeFlow.avgCost_nonneg {ch : CostlyChannel V} {P_e : V × V → ℝ}
    (hP : IsStationaryEdgeFlow ch P_e) : 0 ≤ edgeFlowAvgCost ch P_e :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hP.isProbDist.nonneg (i, j)) (ch.cost_nonneg i j)

lemma isStationaryEdgeFlow_maxentropicEdgeDist [Nonempty V] (S : ℝ) :
    IsStationaryEdgeFlow ch (maxentropicEdgeDist ch S) := by
  refine ⟨isProbDist_maxentropicEdgeDist ch S, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [maxentropicEdgeDist_apply, maxentropicKernel_eq_zero_of_not_adj ch hij, mul_zero]
  · rw [sum_maxentropicEdgeDist_col ch S i, sum_maxentropicEdgeDist_row ch S i]

@[simp]
lemma edgeFlowVertexMarginal_maxentropicEdgeDist [Nonempty V] (S : ℝ) :
    edgeFlowVertexMarginal (maxentropicEdgeDist ch S) = maxentropicDist ch S := by
  ext i
  exact sum_maxentropicEdgeDist_row ch S i

/-- Base-2 entropy rate `-∑ i j, P_e(i,j) * log₂ (P_e(i,j) / P_{v_i})` of an edge distribution. -/
@[expose] def edgeFlowEntropyRate (P_e : V × V → ℝ) : ℝ :=
  -∑ i : V, ∑ j : V, P_e (i, j) * Real.logb 2 (P_e (i, j) / edgeFlowVertexMarginal P_e i)

lemma edgeFlowEntropyRate_def (P_e : V × V → ℝ) :
    edgeFlowEntropyRate P_e =
      -∑ i : V, ∑ j : V, P_e (i, j) * Real.logb 2 (P_e (i, j) / edgeFlowVertexMarginal P_e i) :=
  rfl

lemma maxentropicEntropyRate_eq_edgeFlowEntropyRate [Nonempty V] (S : ℝ) :
    maxentropicEntropyRate ch S = edgeFlowEntropyRate (maxentropicEdgeDist ch S) := by
  rw [maxentropicEntropyRate_def, edgeFlowEntropyRate_def,
    edgeFlowVertexMarginal_maxentropicEdgeDist ch S]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpi : maxentropicDist ch S i ≠ 0 := (maxentropicDist_pos ch S i).ne'
  rw [maxentropicEdgeDist_apply, mul_div_cancel_left₀ _ hpi]

lemma edgeFlowEntropyRate_nonneg {P_e : V × V → ℝ} (hnn : ∀ i j, 0 ≤ P_e (i, j)) :
    0 ≤ edgeFlowEntropyRate P_e := by
  rw [edgeFlowEntropyRate_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hij : P_e (i, j) = 0
  · simp [hij]
  · have hij_pos : 0 < P_e (i, j) := lt_of_le_of_ne (hnn i j) (Ne.symm hij)
    have hm_le : P_e (i, j) ≤ edgeFlowVertexMarginal P_e i :=
      Finset.single_le_sum (fun k _ ↦ hnn i k) (Finset.mem_univ j)
    have hm_pos : 0 < edgeFlowVertexMarginal P_e i := hij_pos.trans_le hm_le
    have hdiv_pos : 0 < P_e (i, j) / edgeFlowVertexMarginal P_e i := div_pos hij_pos hm_pos
    have hdiv_le : P_e (i, j) / edgeFlowVertexMarginal P_e i ≤ 1 :=
      (div_le_one hm_pos).mpr hm_le
    have hlog_nonpos : Real.logb 2 (P_e (i, j) / edgeFlowVertexMarginal P_e i) ≤ 0 := by
      rw [Real.logb]
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hdiv_pos.le hdiv_le)
        (Real.log_pos (by norm_num)).le
    nlinarith

/-- Base-2 conditional KL divergence
`∑ i j, P_e(i,j) * log₂ ((P_e(i,j) / P_{v_i}) / Q_{ij})`. -/
@[expose] def edgeFlowCondKL (P_e : V × V → ℝ) (Q : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V,
    P_e (i, j) * Real.logb 2 ((P_e (i, j) / edgeFlowVertexMarginal P_e i) / Q i j)

lemma edgeFlowCondKL_def (P_e : V × V → ℝ) (Q : Matrix V V ℝ) :
    edgeFlowCondKL P_e Q = ∑ i : V, ∑ j : V,
      P_e (i, j) * Real.logb 2 ((P_e (i, j) / edgeFlowVertexMarginal P_e i) / Q i j) := rfl

private lemma edgeFlowCondKL_eq_sum_discreteKLDiv {P_e : V × V → ℝ}
    (hnn : ∀ i j, 0 ≤ P_e (i, j)) (Q : Matrix V V ℝ) :
    edgeFlowCondKL P_e Q =
      (Real.log 2)⁻¹ * ∑ i : V, edgeFlowVertexMarginal P_e i *
        discreteKLDiv (fun j ↦ P_e (i, j) / edgeFlowVertexMarginal P_e i) (Q i) := by
  rw [edgeFlowCondKL_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hmi : edgeFlowVertexMarginal P_e i = 0
  · have hzero : ∀ j, P_e (i, j) = 0 := fun j ↦
      le_antisymm ((Finset.single_le_sum (fun k _ ↦ hnn i k) (Finset.mem_univ j)).trans hmi.le)
        (hnn i j)
    rw [hmi, zero_mul]
    simp [hzero]
  · rw [discreteKLDiv_eq_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.logb]
    field_simp [hmi]

private lemma rowProbDist_of_marginal_pos {P_e : V × V → ℝ} (hnn : ∀ i j, 0 ≤ P_e (i, j))
    {i : V} (hmi : 0 < edgeFlowVertexMarginal P_e i) :
    IsProbDist (fun j ↦ P_e (i, j) / edgeFlowVertexMarginal P_e i) := by
  refine ⟨fun j ↦ div_nonneg (hnn i j) hmi.le, ?_⟩
  rw [← Finset.sum_div]
  exact div_self hmi.ne'

private lemma edgeFlowCondKL_term_nonneg {P_e : V × V → ℝ} (hnn : ∀ i j, 0 ≤ P_e (i, j))
    {Q : Matrix V V ℝ} (hQ : IsStochasticMatrix Q)
    (hsupp : ∀ i j, Q i j = 0 → P_e (i, j) = 0) (i : V) :
    0 ≤ edgeFlowVertexMarginal P_e i *
      discreteKLDiv (fun j ↦ P_e (i, j) / edgeFlowVertexMarginal P_e i) (Q i) := by
  by_cases hmi : edgeFlowVertexMarginal P_e i = 0
  · rw [hmi, zero_mul]
  · have hmi_pos : 0 < edgeFlowVertexMarginal P_e i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hnn i j) (Ne.symm hmi)
    have hp := rowProbDist_of_marginal_pos hnn hmi_pos
    exact mul_nonneg hmi_pos.le (discreteKLDiv_nonneg hp.nonneg (fun j ↦ hQ.nonneg i j)
      hp.sum_eq_one (hQ.row_sum i) fun j hq0 ↦ by rw [hsupp i j hq0, zero_div])

lemma edgeFlowCondKL_nonneg {P_e : V × V → ℝ} (hnn : ∀ i j, 0 ≤ P_e (i, j))
    {Q : Matrix V V ℝ} (hQ : IsStochasticMatrix Q)
    (hsupp : ∀ i j, Q i j = 0 → P_e (i, j) = 0) : 0 ≤ edgeFlowCondKL P_e Q := by
  rw [edgeFlowCondKL_eq_sum_discreteKLDiv hnn Q]
  exact mul_nonneg (inv_nonneg.mpr (Real.log_pos (by norm_num)).le)
    (Finset.sum_nonneg fun i _ ↦ edgeFlowCondKL_term_nonneg hnn hQ hsupp i)

private lemma discreteKLDiv_eq_zero_mp {Y : Type*} [Fintype Y] {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ y, q y = 0 → p y = 0)
    (h0 : discreteKLDiv p q = 0) : p = q := by
  have hterm_nn : ∀ y : Y, 0 ≤ p y * Real.log (p y / q y) - p y + q y := by
    intro y
    by_cases hpy : p y = 0
    · simp [hpy, hq.nonneg y]
    · have hp_pos : 0 < p y := lt_of_le_of_ne (hp.nonneg y) (Ne.symm hpy)
      have hq_ne : q y ≠ 0 := fun hqy ↦ hpy (hsupp y hqy)
      have hq_pos : 0 < q y := lt_of_le_of_ne (hq.nonneg y) (Ne.symm hq_ne)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_pos.ne'] at hmul
      have hinv : Real.log (q y / p y) = -Real.log (p y / q y) := by
        rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']
        ring
      rw [hinv, mul_neg] at hmul
      linarith
  have hsum0 : ∑ y : Y, (p y * Real.log (p y / q y) - p y + q y) = 0 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum,
      h0, hp.sum_eq_one, hq.sum_eq_one]
    ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn y).mp hsum0
  ext y
  have hy := hall y (Finset.mem_univ y)
  by_cases hpy : p y = 0
  · simp only [hpy, zero_mul, sub_zero, zero_add] at hy
    exact hpy.trans hy.symm
  · have hp_pos : 0 < p y := lt_of_le_of_ne (hp.nonneg y) (Ne.symm hpy)
    have hq_ne : q y ≠ 0 := fun hqy ↦ hpy (hsupp y hqy)
    have hq_pos : 0 < q y := lt_of_le_of_ne (hq.nonneg y) (Ne.symm hq_ne)
    have hdiv_eq : q y / p y = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hq_pos hp_pos) hne
      have hmul := mul_lt_mul_of_pos_left hlt hp_pos
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_pos.ne'] at hmul
      have hinv : Real.log (q y / p y) = -Real.log (p y / q y) := by
        rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']
        ring
      rw [hinv, mul_neg] at hmul
      linarith
    exact ((div_eq_one_iff_eq hp_pos.ne').mp hdiv_eq).symm

lemma edgeFlowCondKL_eq_zero_iff {P_e : V × V → ℝ} (hnn : ∀ i j, 0 ≤ P_e (i, j))
    {Q : Matrix V V ℝ} (hQ : IsStochasticMatrix Q)
    (hsupp : ∀ i j, Q i j = 0 → P_e (i, j) = 0) :
    edgeFlowCondKL P_e Q = 0 ↔
      ∀ i j, P_e (i, j) = edgeFlowVertexMarginal P_e i * Q i j := by
  rw [edgeFlowCondKL_eq_sum_discreteKLDiv hnn Q, mul_eq_zero,
    or_iff_right (inv_ne_zero (Real.log_pos (by norm_num)).ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ edgeFlowCondKL_term_nonneg hnn hQ hsupp i]
  constructor
  · intro hall i j
    by_cases hmi : edgeFlowVertexMarginal P_e i = 0
    · have hij : P_e (i, j) = 0 :=
        le_antisymm ((Finset.single_le_sum (fun k _ ↦ hnn i k) (Finset.mem_univ j)).trans hmi.le)
          (hnn i j)
      rw [hij, hmi, zero_mul]
    · have hmi_pos : 0 < edgeFlowVertexMarginal P_e i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ hnn i k) (Ne.symm hmi)
      have hi0 := (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left hmi_pos.ne'
      have heq := discreteKLDiv_eq_zero_mp (rowProbDist_of_marginal_pos hnn hmi_pos)
        ⟨fun k ↦ hQ.nonneg i k, hQ.row_sum i⟩ (fun k hqk ↦ by
          rw [hsupp i k hqk, zero_div]) hi0
      exact ((div_eq_iff hmi_pos.ne').mp (congrFun heq j)).trans (mul_comm _ _)
  · intro hall i _
    by_cases hmi : edgeFlowVertexMarginal P_e i = 0
    · rw [hmi, zero_mul]
    · have hrow : (fun j ↦ P_e (i, j) / edgeFlowVertexMarginal P_e i) = Q i := funext fun j ↦ by
        rw [hall i j, mul_div_cancel_left₀ _ hmi]
      rw [hrow, discreteKLDiv_self, mul_zero]

lemma edgeFlowCondKL_maxentropicKernel_nonneg [Nonempty V] {P_e : V × V → ℝ}
    (hP : IsStationaryEdgeFlow ch P_e) (S : ℝ) :
    0 ≤ edgeFlowCondKL P_e (maxentropicKernel ch S) :=
  edgeFlowCondKL_nonneg (fun i j ↦ hP.isProbDist.nonneg (i, j))
    (isStochasticMatrix_maxentropicKernel ch S) fun _ _ hQ0 ↦
      hP.eq_zero_of_not_adj fun hadj ↦ (maxentropicKernel_pos_of_adj ch hadj).ne' hQ0

lemma edgeFlowCondKL_maxentropicKernel_eq_zero_iff [Nonempty V] {P_e : V × V → ℝ}
    (hP : IsStationaryEdgeFlow ch P_e) (S : ℝ) :
    edgeFlowCondKL P_e (maxentropicKernel ch S) = 0 ↔ P_e = maxentropicEdgeDist ch S := by
  have hsupp : ∀ i j, maxentropicKernel ch S i j = 0 → P_e (i, j) = 0 := fun _ _ hQ0 ↦
    hP.eq_zero_of_not_adj fun hadj ↦ (maxentropicKernel_pos_of_adj ch hadj).ne' hQ0
  rw [edgeFlowCondKL_eq_zero_iff (fun i j ↦ hP.isProbDist.nonneg (i, j))
    (isStochasticMatrix_maxentropicKernel ch S) hsupp]
  constructor
  · intro hall
    have hstat : IsStationaryMeasure (maxentropicKernel ch S) (edgeFlowVertexMarginal P_e) := by
      rw [isStationaryMeasure_iff]; ext j; rw [Matrix.vecMul, dotProduct]
      calc ∑ i : V, edgeFlowVertexMarginal P_e i * maxentropicKernel ch S i j
          = ∑ i : V, P_e (i, j) := Finset.sum_congr rfl fun i _ ↦ (hall i j).symm
        _ = edgeFlowVertexMarginal P_e j := hP.flow_conservation j
    classical
    have hm_eq : edgeFlowVertexMarginal P_e = maxentropicDist ch S := by
      rw [maxentropicDist_eq_stationary]
      exact (maxentropicKernel_isUnichain ch S).eq_stationary hP.isProbDist_vertexMarginal hstat
    ext ⟨i, j⟩
    rw [hall i j, hm_eq, maxentropicEdgeDist_apply]
  · rintro rfl i j
    rw [edgeFlowVertexMarginal_maxentropicEdgeDist ch S, maxentropicEdgeDist_apply]

/-- **Master Gibbs KL identity**: for every stationary edge flow `P_e` and inverse temperature
`S : ℝ`, `H(P_e) + D(P_e ‖ P(S)) = S * W(P_e) + log₂ λ(S)`. -/
theorem edgeFlowEntropyRate_add_condKL_maxentropicKernel [Nonempty V] {P_e : V × V → ℝ}
    (hP : IsStationaryEdgeFlow ch P_e) (S : ℝ) :
    edgeFlowEntropyRate P_e + edgeFlowCondKL P_e (maxentropicKernel ch S) =
      S * edgeFlowAvgCost ch P_e + Real.logb 2 (perronRootS ch S) := by
  rw [edgeFlowEntropyRate_def, edgeFlowCondKL_def, edgeFlowAvgCost_def,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum]
  have hrow : ∀ i : V,
      -(∑ j : V, P_e (i, j) * Real.logb 2 (P_e (i, j) / edgeFlowVertexMarginal P_e i)) +
          ∑ j : V, P_e (i, j) * Real.logb 2
            ((P_e (i, j) / edgeFlowVertexMarginal P_e i) / maxentropicKernel ch S i j) =
        ∑ j : V, (S * (P_e (i, j) * ch.cost i j) + P_e (i, j) * Real.logb 2 (perronRootS ch S) +
          P_e (i, j) * (Real.logb 2 (rightPerronVec ch S i) -
            Real.logb 2 (rightPerronVec ch S j))) := fun i ↦ by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : P_e (i, j) = 0
    · simp [hij]
    · have hij_pos : 0 < P_e (i, j) := lt_of_le_of_ne (hP.isProbDist.nonneg (i, j)) (Ne.symm hij)
      have hadj : ch.graph.Adj i j := by
        by_contra hn; exact hij (hP.eq_zero_of_not_adj hn)
      have hm_pos : 0 < edgeFlowVertexMarginal P_e i :=
        hij_pos.trans_le (Finset.single_le_sum (fun k _ ↦ hP.isProbDist.nonneg (i, k))
          (Finset.mem_univ j))
      have hp_pos : 0 < P_e (i, j) / edgeFlowVertexMarginal P_e i := div_pos hij_pos hm_pos
      have hQ_pos : 0 < maxentropicKernel ch S i j := maxentropicKernel_pos_of_adj ch hadj
      calc -(P_e (i, j) * Real.logb 2 (P_e (i, j) / edgeFlowVertexMarginal P_e i)) +
            P_e (i, j) * Real.logb 2
              ((P_e (i, j) / edgeFlowVertexMarginal P_e i) / maxentropicKernel ch S i j)
          = -(P_e (i, j) * Real.logb 2 (maxentropicKernel ch S i j)) := by
              rw [Real.logb_div hp_pos.ne' hQ_pos.ne']; ring
        _ = _ := by rw [logb_maxentropicKernel_of_adj ch hadj]; ring
  simp_rw [hrow, Finset.sum_add_distrib]
  have hsum_pe : ∑ i : V, ∑ j : V, P_e (i, j) = 1 := by
    simpa [Fintype.sum_prod_type] using hP.isProbDist.sum_eq_one
  have hconst : ∑ i : V, ∑ j : V, P_e (i, j) * Real.logb 2 (perronRootS ch S) =
      Real.logb 2 (perronRootS ch S) := by simp_rw [← Finset.sum_mul, hsum_pe, one_mul]
  rw [hconst, sum_edge_logb_telescope ch S hP.2.2, add_zero]

end StationaryEdgeFlowsAndGibbsKL

section CostDiverseSeparation

variable {V : Type*} [Fintype V] (ch : CostlyChannel V)

/-- On a cost-diverse channel, distinct inverse temperatures `S₁ ≠ S₂` induce distinct
maxentropic Markov transition kernels `P(S₁) ≠ P(S₂)`. -/
theorem maxentropicKernel_ne_of_isCostDiverse [Nonempty V] (hdiv : IsCostDiverse ch)
    {S₁ S₂ : ℝ} (hS : S₁ ≠ S₂) : maxentropicKernel ch S₁ ≠ maxentropicKernel ch S₂ := by
  intro heq
  have hdiff : S₂ - S₁ ≠ 0 := sub_ne_zero.mpr hS.symm
  let μ : V → ℝ := fun i ↦
    (Real.logb 2 (rightPerronVec ch S₂ i) - Real.logb 2 (rightPerronVec ch S₁ i)) / (S₂ - S₁)
  let α : ℝ :=
    (Real.logb 2 (perronRootS ch S₂) - Real.logb 2 (perronRootS ch S₁)) / (S₂ - S₁)
  have hunif : IsCostUniform ch :=
    (isCostUniform_iff_exists_potential ch).mpr ⟨μ, α, fun i j hij ↦ by
      have hij_eq : maxentropicKernel ch S₁ i j = maxentropicKernel ch S₂ i j := by
        simpa using congrFun (congrFun heq i) j
      have hlog := congrArg (Real.logb 2) hij_eq
      rw [logb_maxentropicKernel_of_adj ch hij, logb_maxentropicKernel_of_adj ch hij] at hlog
      dsimp only [μ, α]
      field_simp [hdiff]
      linarith⟩
  exact ((isCostDiverse_iff_not_isCostUniform ch).mp hdiv) hunif

/-- On a cost-diverse channel, the conditional KL divergence between distinct maxentropic chains
(`S₁ ≠ S₂`) is strictly positive. -/
theorem edgeFlowCondKL_maxentropicEdgeDist_pos_of_isCostDiverse [Nonempty V]
    (hdiv : IsCostDiverse ch) {S₁ S₂ : ℝ} (hS : S₁ ≠ S₂) :
    0 < edgeFlowCondKL (maxentropicEdgeDist ch S₂) (maxentropicKernel ch S₁) := by
  have hnn := edgeFlowCondKL_maxentropicKernel_nonneg ch
    (isStationaryEdgeFlow_maxentropicEdgeDist ch S₂) S₁
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have hzero' := hzero.symm
  have hsupp : ∀ i j, maxentropicKernel ch S₁ i j = 0 →
      maxentropicEdgeDist ch S₂ (i, j) = 0 := fun i j hQ0 ↦
    (isStationaryEdgeFlow_maxentropicEdgeDist ch S₂).eq_zero_of_not_adj fun hadj ↦
      (maxentropicKernel_pos_of_adj ch hadj).ne' hQ0
  have hall := (edgeFlowCondKL_eq_zero_iff
    (fun i j ↦ maxentropicEdgeDist_nonneg ch S₂ (i, j))
    (isStochasticMatrix_maxentropicKernel ch S₁) hsupp).mp hzero'
  apply maxentropicKernel_ne_of_isCostDiverse ch hdiv hS
  ext i j
  have hij := hall i j
  rw [edgeFlowVertexMarginal_maxentropicEdgeDist ch S₂, maxentropicEdgeDist_apply] at hij
  exact (mul_left_cancel₀ (maxentropicDist_pos ch S₂ i).ne' hij).symm

end CostDiverseSeparation

end Papers.arxiv_2205_03731
