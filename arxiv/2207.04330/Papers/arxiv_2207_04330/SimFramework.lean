module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Sharayu Moharir, Gauri
   Joshi, "Multi-Model Federated Learning with Provable Guarantees", arXiv:2207.04330 (v6),
   https://arxiv.org/abs/2207.04330. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04330.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Strongly Convex Quadratic Simulation Framework (Section 6.1)

Formalization of the tridiagonal quadratic multi-model federated learning simulation framework
under standard Lean axioms on `EuclideanSpace ℝ (Fin (N * p + 1))` for Bhuyan, Moharir, and
Joshi, "Multi-Model Federated Learning with Provable Guarantees" (`arXiv:2207.04330v6`,
Section 6.1, `eqn3`–`eqn8`).

## Main declarations

* `Papers.arxiv_2207_04330.simIdx_lt`,
  `Papers.arxiv_2207_04330.simIdx_succ_lt`,
  `Papers.arxiv_2207_04330.simBlockVec`,
  `Papers.arxiv_2207_04330.simBlockMatrix`,
  `Papers.arxiv_2207_04330.simBlockMatrix_entry`,
  `Papers.arxiv_2207_04330.simBlockMatrix_posSemidef`:
  block index bounds, rank-one edge sum representation of the `(p + 1) × (p + 1)` tridiagonal
  block `B_k`, exact entry-by-entry characterization (`samplepaper.tex:454-468`), and positive
  semidefiniteness.
* `Papers.arxiv_2207_04330.simClientMatrix`, `Papers.arxiv_2207_04330.simGlobalMatrix`,
  `Papers.arxiv_2207_04330.simGlobalMatrix_posDef`:
  client matrices `A_k` (`eqn6`), global matrix `A = ∑_k A_k` (`eqn4`), and positive
  definiteness of `A` for `1 ≤ N` (and in particular `N > 1`).
* `Papers.arxiv_2207_04330.simClientVec`, `Papers.arxiv_2207_04330.simGlobalVec`,
  `Papers.arxiv_2207_04330.simClientLoss`, `Papers.arxiv_2207_04330.simGlobalLoss`,
  `Papers.arxiv_2207_04330.simGlobalLoss_eq_avg`:
  linear terms `b_k`, `b` (`eqn7`, `eqn5`), quadratic losses `F_k`, `F` (`eqn8`, `eqn3`), and
  the finite-average identity `F = N⁻¹ ∑_k F_k` (`samplepaper.tex:479`).
* `Papers.arxiv_2207_04330.simClientGrad`, `Papers.arxiv_2207_04330.simGlobalGrad`,
  `Papers.arxiv_2207_04330.strongConvexOn_simClientLoss`,
  `Papers.arxiv_2207_04330.hasLipschitzGrad_simClientLoss`:
  exact gradients, `4`-Lipschitz operator bound on `simClientLin`, `μ`-strong convexity, and
  `(μ + 4)`-gradient smoothness.
* `Papers.arxiv_2207_04330.simFSample`, `Papers.arxiv_2207_04330.simGradSample`,
  `Papers.arxiv_2207_04330.isStrongConvexClients_simFSample`,
  `Papers.arxiv_2207_04330.hasLipschitzGradClients_simFSample`,
  `Papers.arxiv_2207_04330.heterogeneityGap_simFSample_pos`:
  lifts to `IsStrongConvexClients`, `HasLipschitzGradClients`, `HasPerSampleGradBound`,
  distinct client minimizers, and strictly positive heterogeneity gap `Γ > 0` for `2 ≤ N`.

## Source correspondence

* `samplepaper.tex` (`arXiv:2207.04330v6`), Section 6.1 (`eqn3`–`eqn8`, lines 429–484).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_04330

/-! ### Block vectors and tridiagonal block matrices -/

section BlockMatrix

/-- Upper bound `k.1 * p + r.1 + 1 < N * p + 1` for block edge indices. -/
theorem simIdx_succ_lt {N p : ℕ} (k : Fin N) (r : Fin p) :
    k.1 * p + r.1 + 1 < N * p + 1 := by
  have h1 : k.1 * p + r.1 + 1 ≤ k.1 * p + p := by omega
  have h2 : k.1 * p + p = (k.1 + 1) * p := by ring
  have h3 : (k.1 + 1) * p ≤ N * p := Nat.mul_le_mul_right p k.isLt
  omega

/-- Upper bound `k.1 * p + r.1 < N * p + 1` for block edge indices. -/
theorem simIdx_lt {N p : ℕ} (k : Fin N) (r : Fin p) :
    k.1 * p + r.1 < N * p + 1 :=
  Nat.lt_of_succ_lt (simIdx_succ_lt k r)

/-- Elementary difference vector `e_{kp+r} - e_{kp+r+1}` in `ℝ^{Np+1}` spanning one edge of
the tridiagonal block `B_k`. -/
def simBlockVec (N p : ℕ) (k : Fin N) (r : Fin p) :
    EuclideanSpace ℝ (Fin (N * p + 1)) :=
  EuclideanSpace.single ⟨k.1 * p + r.1, simIdx_lt k r⟩ (1 : ℝ) -
    EuclideanSpace.single ⟨k.1 * p + r.1 + 1, simIdx_succ_lt k r⟩ (1 : ℝ)

/-- Definitional expansion of `simBlockVec`. -/
theorem simBlockVec_def (N p : ℕ) (k : Fin N) (r : Fin p) :
    simBlockVec N p k r =
      EuclideanSpace.single ⟨k.1 * p + r.1, simIdx_lt k r⟩ (1 : ℝ) -
        EuclideanSpace.single ⟨k.1 * p + r.1 + 1, simIdx_succ_lt k r⟩ (1 : ℝ) := by
  rfl

/-- Coordinatewise evaluation of `simBlockVec`. -/
@[simp, grind =]
theorem simBlockVec_apply (N p : ℕ) (k : Fin N) (r : Fin p) (i : Fin (N * p + 1)) :
    simBlockVec N p k r i =
      (if i.1 = k.1 * p + r.1 then (1 : ℝ) else 0) -
        (if i.1 = k.1 * p + r.1 + 1 then (1 : ℝ) else 0) := by
  rw [simBlockVec_def, PiLp.sub_apply, PiLp.single_apply, PiLp.single_apply]
  simp only [Fin.ext_iff]

/-- Inner product with `simBlockVec N p k r` extracts the difference of adjacent coordinates. -/
@[simp]
theorem inner_simBlockVec_left (N p : ℕ) (k : Fin N) (r : Fin p)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    ⟪simBlockVec N p k r, w⟫ =
      w ⟨k.1 * p + r.1, simIdx_lt k r⟩ - w ⟨k.1 * p + r.1 + 1, simIdx_succ_lt k r⟩ := by
  rw [simBlockVec_def, inner_sub_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]
  simp

/-- Tridiagonal block matrix `B_k = ∑ r : Fin p, u_{k,r} u_{k,r}^T`
(`samplepaper.tex:454-468`). -/
def simBlockMatrix (N p : ℕ) (k : Fin N) :
    Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  ∑ r : Fin p, Matrix.vecMulVec (simBlockVec N p k r) (simBlockVec N p k r)

/-- Definitional expansion of `simBlockMatrix`. -/
theorem simBlockMatrix_def (N p : ℕ) (k : Fin N) :
    simBlockMatrix N p k =
      ∑ r : Fin p, Matrix.vecMulVec (simBlockVec N p k r) (simBlockVec N p k r) := by
  rfl

/-- Entrywise evaluation of `simBlockMatrix`. -/
@[simp, grind =]
theorem simBlockMatrix_apply (N p : ℕ) (k : Fin N) (i j : Fin (N * p + 1)) :
    simBlockMatrix N p k i j =
      ∑ r : Fin p, simBlockVec N p k r i * simBlockVec N p k r j := by
  rw [simBlockMatrix_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.vecMulVec_apply]

/-- Each tridiagonal block `simBlockMatrix N p k` is symmetric. -/
theorem simBlockMatrix_isSymm (N p : ℕ) (k : Fin N) :
    (simBlockMatrix N p k).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp only [Matrix.transpose_apply, simBlockMatrix_apply]
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Each tridiagonal block `simBlockMatrix N p k` is Hermitian. -/
theorem simBlockMatrix_isHermitian (N p : ℕ) (k : Fin N) :
    (simBlockMatrix N p k).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (simBlockMatrix_isSymm N p k)

/-- Each tridiagonal block `simBlockMatrix N p k` is positive semidefinite. -/
theorem simBlockMatrix_posSemidef (N p : ℕ) (k : Fin N) :
    (simBlockMatrix N p k).PosSemidef := by
  rw [simBlockMatrix_def]
  refine Matrix.posSemidef_sum Finset.univ fun r _ ↦ ?_
  simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (fun i ↦ simBlockVec N p k r i)

/-- Action of `simBlockMatrix` as a linear map on `EuclideanSpace ℝ (Fin (N * p + 1))`. -/
theorem simBlockMatrix_toEuclideanLin_apply (N p : ℕ) (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    (simBlockMatrix N p k).toEuclideanLin w =
      ∑ r : Fin p, ⟪simBlockVec N p k r, w⟫ • simBlockVec N p k r := by
  ext i
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum]
  simp only [simBlockMatrix_apply, Finset.sum_mul, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum]
  have hinner : ⟪simBlockVec N p k r, w⟫ = ∑ j : Fin (N * p + 1), simBlockVec N p k r j * w j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [hinner, mul_comm]

/-- Quadratic form of `simBlockMatrix` on `EuclideanSpace ℝ (Fin (N * p + 1))`. -/
theorem inner_simBlockMatrix_toEuclideanLin (N p : ℕ) (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    ⟪w, (simBlockMatrix N p k).toEuclideanLin w⟫ =
      ∑ r : Fin p,
        (w ⟨k.1 * p + r.1, simIdx_lt k r⟩ - w ⟨k.1 * p + r.1 + 1, simIdx_succ_lt k r⟩) ^ 2 := by
  rw [simBlockMatrix_toEuclideanLin_apply, inner_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [inner_smul_right, inner_simBlockVec_left, real_inner_comm, inner_simBlockVec_left, sq]

private lemma sum_ite_eq_add_eq {p : ℕ} (a b c d : ℕ) :
    (∑ r : Fin p, (if a = c + r.1 ∧ b = d + r.1 then (1 : ℝ) else 0)) =
      if a + d = b + c ∧ c ≤ a ∧ a < c + p then (1 : ℝ) else 0 := by
  by_cases h : a + d = b + c ∧ c ≤ a ∧ a < c + p
  · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim)]
    obtain ⟨hab, hca, hap⟩ := h
    have hr_lt : a - c < p := by omega
    rw [Finset.sum_eq_single ⟨a - c, hr_lt⟩]
    · rw [ite_eq_left_iff.mpr]
      intro hc
      dsimp only at hc
      exact (hc ⟨by omega, by omega⟩).elim
    · intro r _ hr
      have hr' : r.1 ≠ a - c := fun heq ↦ hr (Fin.ext heq)
      exact ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ (hr' (by omega)).elim
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (h hc).elim)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (h ⟨by omega, by omega, by omega⟩).elim

/-- Exact entry-by-entry formula for `simBlockMatrix N p k`, matching the `(p + 1) × (p + 1)`
tridiagonal block in `samplepaper.tex:454-468`. -/
theorem simBlockMatrix_entry (N p : ℕ) (k : Fin N) (i j : Fin (N * p + 1)) :
    simBlockMatrix N p k i j =
      if k.1 * p ≤ i.1 ∧ i.1 ≤ k.1 * p + p ∧ k.1 * p ≤ j.1 ∧ j.1 ≤ k.1 * p + p ∧ 1 ≤ p then
        if i.1 = j.1 then
          if i.1 = k.1 * p ∨ i.1 = k.1 * p + p then 1 else 2
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
        else 0
      else 0 := by
  rw [simBlockMatrix_apply]
  have hterm (r : Fin p) : simBlockVec N p k r i * simBlockVec N p k r j =
      (if i.1 = k.1 * p + r.1 ∧ j.1 = k.1 * p + r.1 then (1 : ℝ) else 0) -
        (if i.1 = k.1 * p + r.1 ∧ j.1 = (k.1 * p + 1) + r.1 then (1 : ℝ) else 0) -
        (if i.1 = (k.1 * p + 1) + r.1 ∧ j.1 = k.1 * p + r.1 then (1 : ℝ) else 0) +
        (if i.1 = (k.1 * p + 1) + r.1 ∧ j.1 = (k.1 * p + 1) + r.1 then (1 : ℝ) else 0) := by
    have hcomm : (k.1 * p + 1) + r.1 = k.1 * p + r.1 + 1 := by omega
    rw [simBlockVec_apply, simBlockVec_apply, hcomm]
    by_cases h1 : i.1 = k.1 * p + r.1 <;>
      by_cases h2 : i.1 = k.1 * p + r.1 + 1 <;>
      by_cases h3 : j.1 = k.1 * p + r.1 <;>
      by_cases h4 : j.1 = k.1 * p + r.1 + 1 <;>
      simp [h1, h2, h3, h4]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ite_eq_add_eq]
  by_cases hblock : k.1 * p ≤ i.1 ∧ i.1 ≤ k.1 * p + p ∧
      k.1 * p ≤ j.1 ∧ j.1 ≤ k.1 * p + p ∧ 1 ≤ p
  · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hblock).elim)]
    obtain ⟨hi1, hi2, hj1, hj2, hp⟩ := hblock
    by_cases hij : i.1 = j.1
    · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hij).elim)]
      have ht2 : (if i.1 + (k.1 * p + 1) = j.1 + k.1 * p ∧
          k.1 * p ≤ i.1 ∧ i.1 < k.1 * p + p then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hc ↦ False.elim (by omega)
      have ht3 : (if i.1 + k.1 * p = j.1 + (k.1 * p + 1) ∧
          k.1 * p + 1 ≤ i.1 ∧ i.1 < k.1 * p + 1 + p then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hc ↦ False.elim (by omega)
      rw [ht2, ht3]
      by_cases hend : i.1 = k.1 * p ∨ i.1 = k.1 * p + p
      · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hend).elim)]
        rcases hend with hi_eq | hi_eq
        · have ht1 : (if i.1 + k.1 * p = j.1 + k.1 * p ∧
              k.1 * p ≤ i.1 ∧ i.1 < k.1 * p + p then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun hc ↦ (hc ⟨by omega, by omega, by omega⟩).elim
          have ht4 : (if i.1 + (k.1 * p + 1) = j.1 + (k.1 * p + 1) ∧
              k.1 * p + 1 ≤ i.1 ∧ i.1 < k.1 * p + 1 + p then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun hc ↦ False.elim (by omega)
          rw [ht1, ht4]
          norm_num
        · have ht1 : (if i.1 + k.1 * p = j.1 + k.1 * p ∧
              k.1 * p ≤ i.1 ∧ i.1 < k.1 * p + p then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun hc ↦ False.elim (by omega)
          have ht4 : (if i.1 + (k.1 * p + 1) = j.1 + (k.1 * p + 1) ∧
              k.1 * p + 1 ≤ i.1 ∧ i.1 < k.1 * p + 1 + p
              then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun hc ↦ (hc ⟨by omega, by omega, by omega⟩).elim
          rw [ht1, ht4]
          norm_num
      · rw [ite_eq_right_iff.mpr (fun hc ↦ (hend hc).elim)]
        have ht1 : (if i.1 + k.1 * p = j.1 + k.1 * p ∧
            k.1 * p ≤ i.1 ∧ i.1 < k.1 * p + p then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun hc ↦ (hc ⟨by omega, by omega, by omega⟩).elim
        have ht4 : (if i.1 + (k.1 * p + 1) = j.1 + (k.1 * p + 1) ∧
            k.1 * p + 1 ≤ i.1 ∧ i.1 < k.1 * p + 1 + p then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun hc ↦ (hc ⟨by omega, by omega, by omega⟩).elim
        rw [ht1, ht4]
        norm_num
    · rw [ite_eq_right_iff.mpr (fun hc ↦ (hij hc).elim)]
      have ht1 : (if i.1 + k.1 * p = j.1 + k.1 * p ∧
          k.1 * p ≤ i.1 ∧ i.1 < k.1 * p + p then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hc ↦ (hij (by omega)).elim
      have ht4 : (if i.1 + (k.1 * p + 1) = j.1 + (k.1 * p + 1) ∧
          k.1 * p + 1 ≤ i.1 ∧ i.1 < k.1 * p + 1 + p then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hc ↦ (hij (by omega)).elim
      rw [ht1, ht4]
      by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hadj).elim)]
        rcases hadj with hadj | hadj
        · have ht2 : (if i.1 + (k.1 * p + 1) = j.1 + k.1 * p ∧
              k.1 * p ≤ i.1 ∧ i.1 < k.1 * p + p then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun hc ↦ (hc ⟨by omega, by omega, by omega⟩).elim
          have ht3 : (if i.1 + k.1 * p = j.1 + (k.1 * p + 1) ∧
              k.1 * p + 1 ≤ i.1 ∧ i.1 < k.1 * p + 1 + p then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun hc ↦ False.elim (by omega)
          rw [ht2, ht3]
          norm_num
        · have ht2 : (if i.1 + (k.1 * p + 1) = j.1 + k.1 * p ∧
              k.1 * p ≤ i.1 ∧ i.1 < k.1 * p + p then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun hc ↦ False.elim (by omega)
          have ht3 : (if i.1 + k.1 * p = j.1 + (k.1 * p + 1) ∧
              k.1 * p + 1 ≤ i.1 ∧ i.1 < k.1 * p + 1 + p then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun hc ↦ (hc ⟨by omega, by omega, by omega⟩).elim
          rw [ht2, ht3]
          norm_num
      · rw [ite_eq_right_iff.mpr (fun hc ↦ (hadj hc).elim)]
        have ht2 : (if i.1 + (k.1 * p + 1) = j.1 + k.1 * p ∧
            k.1 * p ≤ i.1 ∧ i.1 < k.1 * p + p then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun hc ↦ (hadj (Or.inl (by omega))).elim
        have ht3 : (if i.1 + k.1 * p = j.1 + (k.1 * p + 1) ∧
            k.1 * p + 1 ≤ i.1 ∧ i.1 < k.1 * p + 1 + p then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun hc ↦ (hadj (Or.inr (by omega))).elim
        rw [ht2, ht3]
        norm_num
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (hblock hc).elim)]
    have ht1 : (if i.1 + k.1 * p = j.1 + k.1 * p ∧
        k.1 * p ≤ i.1 ∧ i.1 < k.1 * p + p then (1 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun hc ↦ (hblock ⟨by omega, by omega, by omega, by omega, by omega⟩).elim
    have ht2 : (if i.1 + (k.1 * p + 1) = j.1 + k.1 * p ∧
        k.1 * p ≤ i.1 ∧ i.1 < k.1 * p + p then (1 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun hc ↦ (hblock ⟨by omega, by omega, by omega, by omega, by omega⟩).elim
    have ht3 : (if i.1 + k.1 * p = j.1 + (k.1 * p + 1) ∧
        k.1 * p + 1 ≤ i.1 ∧ i.1 < k.1 * p + 1 + p then (1 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun hc ↦ (hblock ⟨by omega, by omega, by omega, by omega, by omega⟩).elim
    have ht4 : (if i.1 + (k.1 * p + 1) = j.1 + (k.1 * p + 1) ∧
        k.1 * p + 1 ≤ i.1 ∧ i.1 < k.1 * p + 1 + p then (1 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun hc ↦ (hblock ⟨by omega, by omega, by omega, by omega, by omega⟩).elim
    rw [ht1, ht2, ht3, ht4]
    norm_num

end BlockMatrix

/-! ### Client matrices `A_k`, global matrix `A`, and positive definiteness -/

section ClientAndGlobalMatrix

/-- Client matrix `A_k` (`eqn6`, `samplepaper.tex:446-451`). -/
def simClientMatrix (N p : ℕ) (k : Fin N) :
    Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  simBlockMatrix N p k +
    (if k.1 = 0 then Matrix.single 0 0 (1 : ℝ) else 0) +
    (if k.1 + 1 = N then
      Matrix.single ⟨N * p, Nat.lt_succ_self (N * p)⟩
        ⟨N * p, Nat.lt_succ_self (N * p)⟩ (1 : ℝ)
    else 0)

/-- Definitional expansion of `simClientMatrix`. -/
theorem simClientMatrix_def (N p : ℕ) (k : Fin N) :
    simClientMatrix N p k =
      simBlockMatrix N p k +
        (if k.1 = 0 then Matrix.single 0 0 (1 : ℝ) else 0) +
        (if k.1 + 1 = N then
          Matrix.single ⟨N * p, Nat.lt_succ_self (N * p)⟩
            ⟨N * p, Nat.lt_succ_self (N * p)⟩ (1 : ℝ)
        else 0) := by
  rfl

/-- First-client case of `eqn6` for `2 ≤ N`: `A_0 = B_0 + E_{0,0}`. -/
theorem simClientMatrix_zero {N p : ℕ} (hN : 2 ≤ N) {k : Fin N} (hk : k.1 = 0) :
    simClientMatrix N p k = simBlockMatrix N p k + Matrix.single 0 0 (1 : ℝ) := by
  have hk_ne : k.1 + 1 ≠ N := by omega
  rw [simClientMatrix_def, ite_eq_left_iff.mpr (fun hc ↦ (hc hk).elim),
    ite_eq_right_iff.mpr (fun hc ↦ (hk_ne hc).elim), add_zero]

/-- Interior-client case of `eqn6`: `A_k = B_k` when `0 < k.1` and `k.1 + 1 < N`. -/
theorem simClientMatrix_interior {N p : ℕ} {k : Fin N} (hk0 : 0 < k.1) (hkN : k.1 + 1 < N) :
    simClientMatrix N p k = simBlockMatrix N p k := by
  have h1 : k.1 ≠ 0 := by omega
  have h2 : k.1 + 1 ≠ N := by omega
  rw [simClientMatrix_def, ite_eq_right_iff.mpr (fun hc ↦ (h1 hc).elim),
    ite_eq_right_iff.mpr (fun hc ↦ (h2 hc).elim), add_zero, add_zero]

/-- Last-client case of `eqn6` for `2 ≤ N`: `A_{N-1} = B_{N-1} + E_{Np,Np}`. -/
theorem simClientMatrix_last {N p : ℕ} (hN : 2 ≤ N) {k : Fin N} (hk : k.1 + 1 = N) :
    simClientMatrix N p k =
      simBlockMatrix N p k +
        Matrix.single ⟨N * p, Nat.lt_succ_self (N * p)⟩
          ⟨N * p, Nat.lt_succ_self (N * p)⟩ (1 : ℝ) := by
  have hk_ne : k.1 ≠ 0 := by omega
  rw [simClientMatrix_def, ite_eq_right_iff.mpr (fun hc ↦ (hk_ne hc).elim),
    ite_eq_left_iff.mpr (fun hc ↦ (hc hk).elim), add_zero]

private lemma single_diag_isSymm {n : Type*} [DecidableEq n] (i : n) :
    (Matrix.single i i (1 : ℝ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_single]

private lemma single_diag_posSemidef {n : Type*} [DecidableEq n] (i : n) :
    (Matrix.single i i (1 : ℝ)).PosSemidef := by
  rw [← Matrix.diagonal_single]
  exact Matrix.PosSemidef.diagonal fun j ↦ by
    by_cases hj : j = i <;> simp [hj]

/-- Each client matrix `simClientMatrix N p k` is symmetric. -/
theorem simClientMatrix_isSymm (N p : ℕ) (k : Fin N) :
    (simClientMatrix N p k).IsSymm := by
  rw [simClientMatrix_def]
  refine ((simBlockMatrix_isSymm N p k).add ?_).add ?_
  · split_ifs
    · exact single_diag_isSymm _
    · exact Matrix.isSymm_zero
  · split_ifs
    · exact single_diag_isSymm _
    · exact Matrix.isSymm_zero

/-- Each client matrix `simClientMatrix N p k` is Hermitian. -/
theorem simClientMatrix_isHermitian (N p : ℕ) (k : Fin N) :
    (simClientMatrix N p k).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (simClientMatrix_isSymm N p k)

/-- Each client matrix `simClientMatrix N p k` is positive semidefinite. -/
theorem simClientMatrix_posSemidef (N p : ℕ) (k : Fin N) :
    (simClientMatrix N p k).PosSemidef := by
  rw [simClientMatrix_def]
  refine ((simBlockMatrix_posSemidef N p k).add ?_).add ?_
  · split_ifs
    · exact single_diag_posSemidef _
    · exact Matrix.PosSemidef.zero
  · split_ifs
    · exact single_diag_posSemidef _
    · exact Matrix.PosSemidef.zero

/-- Continuous linear operator induced by `simClientMatrix N p k` on `EuclideanSpace ℝ _`. -/
def simClientLin (N p : ℕ) (k : Fin N) :
    EuclideanSpace ℝ (Fin (N * p + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N * p + 1)) :=
  (simClientMatrix N p k).toEuclideanLin.toContinuousLinearMap

/-- Definitional expansion of `simClientLin`. -/
theorem simClientLin_def (N p : ℕ) (k : Fin N) :
    simClientLin N p k = (simClientMatrix N p k).toEuclideanLin.toContinuousLinearMap := by
  rfl

/-- Application of `simClientLin` agrees with `Matrix.toEuclideanLin`. -/
@[simp]
theorem simClientLin_apply (N p : ℕ) (k : Fin N) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simClientLin N p k w = (simClientMatrix N p k).toEuclideanLin w := by
  rfl

/-- Symmetry of `simClientLin` with respect to the Euclidean inner product. -/
theorem simClientLin_symm (N p : ℕ) (k : Fin N)
    (u v : EuclideanSpace ℝ (Fin (N * p + 1))) :
    ⟪u, simClientLin N p k v⟫ = ⟪simClientLin N p k u, v⟫ := by
  have hsym : (simClientMatrix N p k).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (simClientMatrix_isHermitian N p k)
  exact (hsym u v).symm

private lemma inner_single_toEuclideanLin {n : ℕ} (i : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪w, (Matrix.single i i (1 : ℝ)).toEuclideanLin w⟫ = (w i) ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    Matrix.single_mulVec_eq, star_trivial, dotProduct]
  simp only [Pi.smul_apply, smul_eq_mul, one_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact (hmem (Finset.mem_univ i)).elim

/-- Exact quadratic form of `simClientLin N p k` on `EuclideanSpace ℝ (Fin (N * p + 1))`. -/
theorem inner_simClientLin (N p : ℕ) (k : Fin N) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    ⟪w, simClientLin N p k w⟫ =
      (∑ r : Fin p,
        (w ⟨k.1 * p + r.1, simIdx_lt k r⟩ - w ⟨k.1 * p + r.1 + 1, simIdx_succ_lt k r⟩) ^ 2) +
        (if k.1 = 0 then (w 0) ^ 2 else 0) +
        (if k.1 + 1 = N then (w ⟨N * p, Nat.lt_succ_self (N * p)⟩) ^ 2 else 0) := by
  rw [simClientLin_apply, simClientMatrix_def, map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply, inner_add_right, inner_add_right, inner_simBlockMatrix_toEuclideanLin]
  congr 1
  · congr 1
    split_ifs
    · exact inner_single_toEuclideanLin 0 w
    · simp
  · split_ifs
    · exact inner_single_toEuclideanLin ⟨N * p, Nat.lt_succ_self (N * p)⟩ w
    · simp

/-- Nonnegativity of the quadratic form `⟪w, simClientLin N p k w⟫`. -/
theorem inner_simClientLin_nonneg (N p : ℕ) (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    0 ≤ ⟪w, simClientLin N p k w⟫ := by
  rw [inner_simClientLin]
  positivity

/-- Uniform quadratic upper bound `⟪w, simClientLin N p k w⟫ ≤ 4 * ‖w‖ ^ 2`. -/
theorem inner_simClientLin_le (N p : ℕ) (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    ⟪w, simClientLin N p k w⟫ ≤ 4 * ‖w‖ ^ 2 := by
  rw [inner_simClientLin]
  let f₁ : Fin p → Fin (N * p + 1) := fun r ↦ ⟨k.1 * p + r.1, simIdx_lt k r⟩
  let f₂ : Fin p → Fin (N * p + 1) := fun r ↦ ⟨k.1 * p + r.1 + 1, simIdx_succ_lt k r⟩
  have hf₁_inj : Function.Injective f₁ := fun a b hab ↦ by
    ext
    have hval := congrArg Fin.val hab
    dsimp [f₁] at hval
    omega
  have hf₂_inj : Function.Injective f₂ := fun a b hab ↦ by
    ext
    have hval := congrArg Fin.val hab
    dsimp [f₂] at hval
    omega
  have hsum_sq : ‖w‖ ^ 2 = ∑ j : Fin (N * p + 1), (w j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hle1 :
      (∑ r : Fin p, (w (f₁ r)) ^ 2) +
          (if k.1 + 1 = N then (w ⟨N * p, Nat.lt_succ_self (N * p)⟩) ^ 2 else 0) ≤
        ‖w‖ ^ 2 := by
    rw [hsum_sq]
    let S₁ : Finset (Fin (N * p + 1)) := Finset.univ.image f₁
    have hsum1 : (∑ r : Fin p, (w (f₁ r)) ^ 2) = ∑ j ∈ S₁, (w j) ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hf₁_inj hab)]
    have hnot : (⟨N * p, Nat.lt_succ_self (N * p)⟩ : Fin (N * p + 1)) ∉ S₁ := by
      rw [Finset.mem_image]
      rintro ⟨r, _, hr⟩
      have hval := congrArg Fin.val hr
      dsimp [f₁] at hval
      have hlt : k.1 * p + r.1 < N * p := by
        have h1 : k.1 * p + r.1 < k.1 * p + p := by omega
        have h2 : k.1 * p + p = (k.1 + 1) * p := by ring
        have h3 : (k.1 + 1) * p ≤ N * p := Nat.mul_le_mul_right p k.isLt
        omega
      omega
    rw [hsum1]
    split_ifs
    · rw [add_comm]
      calc
        w ⟨N * p, Nat.lt_succ_self (N * p)⟩ ^ 2 + ∑ j ∈ S₁, w j ^ 2
          = ∑ j ∈ insert ⟨N * p, Nat.lt_succ_self (N * p)⟩ S₁, w j ^ 2 :=
            (Finset.sum_insert (f := fun j : Fin (N * p + 1) ↦ (w j) ^ 2) hnot).symm
        _ ≤ ∑ j : Fin (N * p + 1), w j ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (w j)
    · rw [add_zero]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (w j)
  have hle2 :
      (∑ r : Fin p, (w (f₂ r)) ^ 2) + (if k.1 = 0 then (w 0) ^ 2 else 0) ≤ ‖w‖ ^ 2 := by
    rw [hsum_sq]
    let S₂ : Finset (Fin (N * p + 1)) := Finset.univ.image f₂
    have hsum2 : (∑ r : Fin p, (w (f₂ r)) ^ 2) = ∑ j ∈ S₂, (w j) ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hf₂_inj hab)]
    have hnot : (0 : Fin (N * p + 1)) ∉ S₂ := by
      rw [Finset.mem_image]
      rintro ⟨r, _, hr⟩
      have hval := congrArg Fin.val hr
      dsimp [f₂] at hval
      omega
    rw [hsum2]
    split_ifs
    · rw [add_comm]
      calc
        w 0 ^ 2 + ∑ j ∈ S₂, w j ^ 2
          = ∑ j ∈ insert 0 S₂, w j ^ 2 :=
            (Finset.sum_insert (f := fun j : Fin (N * p + 1) ↦ (w j) ^ 2) hnot).symm
        _ ≤ ∑ j : Fin (N * p + 1), w j ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (w j)
    · rw [add_zero]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (w j)
  have hdiff_sq :
      ∑ r : Fin p, (w (f₁ r) - w (f₂ r)) ^ 2 ≤
        2 * (∑ r : Fin p, (w (f₁ r)) ^ 2) + 2 * (∑ r : Fin p, (w (f₂ r)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    nlinarith [sq_nonneg (w (f₁ r) + w (f₂ r))]
  have hI₁ :
      0 ≤ (if k.1 + 1 = N then (w ⟨N * p, Nat.lt_succ_self (N * p)⟩) ^ 2 else 0) := by
    positivity
  have hI₂ : 0 ≤ (if k.1 = 0 then (w 0) ^ 2 else 0) := by positivity
  change (∑ r : Fin p, (w (f₁ r) - w (f₂ r)) ^ 2) + (if k.1 = 0 then (w 0) ^ 2 else 0) +
      (if k.1 + 1 = N then (w ⟨N * p, Nat.lt_succ_self (N * p)⟩) ^ 2 else 0) ≤ 4 * ‖w‖ ^ 2
  linarith

private lemma inner_mul_self_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hsym : ∀ u v, ⟪u, T v⟫ = ⟪T u, v⟫) (hnn : ∀ z, 0 ≤ ⟪z, T z⟫) (u v : E) :
    ⟪u, T v⟫ ^ 2 ≤ ⟪u, T u⟫ * ⟪v, T v⟫ := by
  have hexpand (a b : ℝ) :
      0 ≤ a ^ 2 * ⟪u, T u⟫ + 2 * a * b * ⟪u, T v⟫ + b ^ 2 * ⟪v, T v⟫ := by
    have h0 := hnn (a • u + b • v)
    have hvu : ⟪v, T u⟫ = ⟪u, T v⟫ := by rw [hsym v u, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hvu] at h0
    linarith
  rcases (hnn v).eq_or_lt with hv0 | hv_pos
  · have hq := hexpand ⟪u, T v⟫ (-(⟪u, T u⟫ + 1))
    rw [← hv0] at hq
    nlinarith [hnn u]
  · have hq := hexpand ⟪v, T v⟫ (-⟪u, T v⟫)
    nlinarith

private lemma norm_apply_le_of_symmetric_quad_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (hsym : ∀ u v, ⟪u, T v⟫ = ⟪T u, v⟫)
    (hnn : ∀ z, 0 ≤ ⟪z, T z⟫) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ z, ⟪z, T z⟫ ≤ C * ‖z‖ ^ 2)
    (x : E) :
    ‖T x‖ ≤ C * ‖x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (T x)) with h0 | hpos
  · rw [← h0]
    positivity
  · have hcs := inner_mul_self_sq_le T hsym hnn (T x) x
    rw [real_inner_self_eq_norm_sq] at hcs
    have h1 := hle (T x)
    have h2 := hle x
    have hmul : (‖T x‖ ^ 2) ^ 2 ≤ (C * ‖T x‖ ^ 2) * (C * ‖x‖ ^ 2) :=
      hcs.trans (mul_le_mul h1 h2 (hnn x) (mul_nonneg hC (sq_nonneg _)))
    have hsq : ‖T x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
      have hT2 : 0 < ‖T x‖ ^ 2 := sq_pos_of_pos hpos
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

/-- Operator norm bound `‖simClientLin N p k w‖ ≤ 4 * ‖w‖`. -/
theorem simClientLin_norm_le (N p : ℕ) (k : Fin N) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    ‖simClientLin N p k w‖ ≤ 4 * ‖w‖ :=
  norm_apply_le_of_symmetric_quad_le (simClientLin N p k) (simClientLin_symm N p k)
    (inner_simClientLin_nonneg N p k) (by norm_num) (inner_simClientLin_le N p k) w

/-- Global quadratic matrix `A = ∑ k : Fin N, A_k` (`eqn4`, `samplepaper.tex:439`). -/
def simGlobalMatrix (N p : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  ∑ k : Fin N, simClientMatrix N p k

/-- Definitional expansion of `simGlobalMatrix`. -/
theorem simGlobalMatrix_def (N p : ℕ) :
    simGlobalMatrix N p = ∑ k : Fin N, simClientMatrix N p k := by
  rfl

/-- Global matrix `simGlobalMatrix N p` is symmetric. -/
theorem simGlobalMatrix_isSymm (N p : ℕ) : (simGlobalMatrix N p).IsSymm := by
  rw [simGlobalMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun k _ ↦ simClientMatrix_isSymm N p k

/-- Global matrix `simGlobalMatrix N p` is Hermitian. -/
theorem simGlobalMatrix_isHermitian (N p : ℕ) : (simGlobalMatrix N p).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (simGlobalMatrix_isSymm N p)

/-- Global matrix `simGlobalMatrix N p` is positive semidefinite. -/
theorem simGlobalMatrix_posSemidef (N p : ℕ) : (simGlobalMatrix N p).PosSemidef := by
  rw [simGlobalMatrix_def]
  exact Matrix.posSemidef_sum Finset.univ fun k _ ↦ simClientMatrix_posSemidef N p k

/-- Continuous linear operator induced by `simGlobalMatrix N p`. -/
def simGlobalLin (N p : ℕ) :
    EuclideanSpace ℝ (Fin (N * p + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N * p + 1)) :=
  (simGlobalMatrix N p).toEuclideanLin.toContinuousLinearMap

/-- Definitional expansion of `simGlobalLin`. -/
theorem simGlobalLin_def (N p : ℕ) :
    simGlobalLin N p = (simGlobalMatrix N p).toEuclideanLin.toContinuousLinearMap := by
  rfl

/-- Application of `simGlobalLin` agrees with `Matrix.toEuclideanLin`. -/
@[simp]
theorem simGlobalLin_apply (N p : ℕ) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simGlobalLin N p w = (simGlobalMatrix N p).toEuclideanLin w := by
  rfl

/-- Linearity decomposition `simGlobalLin N p w = ∑ k : Fin N, simClientLin N p k w`. -/
theorem simGlobalLin_eq_sum (N p : ℕ) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simGlobalLin N p w = ∑ k : Fin N, simClientLin N p k w := by
  rw [simGlobalLin_apply, simGlobalMatrix_def, map_sum, LinearMap.sum_apply]
  rfl

/-- Symmetry of `simGlobalLin` with respect to the Euclidean inner product. -/
theorem simGlobalLin_symm (N p : ℕ) (u v : EuclideanSpace ℝ (Fin (N * p + 1))) :
    ⟪u, simGlobalLin N p v⟫ = ⟪simGlobalLin N p u, v⟫ := by
  simp only [simGlobalLin_eq_sum, inner_sum, sum_inner]
  exact Finset.sum_congr rfl fun k _ ↦ simClientLin_symm N p k u v

/-- Exact quadratic form of `simGlobalLin N p` for `1 ≤ N`:
`⟪w, simGlobalLin N p w⟫ =
  (w 0)^2 + ∑ i : Fin (N * p), (w i.castSucc - w i.succ)^2 + (w last)^2`. -/
theorem inner_simGlobalLin {N : ℕ} (hN : 1 ≤ N) (p : ℕ)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    ⟪w, simGlobalLin N p w⟫ =
      (w 0) ^ 2 + (∑ i : Fin (N * p), (w i.castSucc - w i.succ) ^ 2) +
        (w (Fin.last (N * p))) ^ 2 := by
  rw [simGlobalLin_eq_sum, inner_sum]
  simp_rw [inner_simClientLin, Finset.sum_add_distrib]
  have hsum_zero : (∑ k : Fin N, if k.1 = 0 then (w 0) ^ 2 else 0) = (w 0) ^ 2 := by
    rw [Finset.sum_eq_single ⟨0, hN⟩]
    · simp
    · intro k _ hk
      have hkne : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hkne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hsum_last :
      (∑ k : Fin N, if k.1 + 1 = N then (w ⟨N * p, Nat.lt_succ_self (N * p)⟩) ^ 2 else 0) =
        (w (Fin.last (N * p))) ^ 2 := by
    have hlt : N - 1 < N := Nat.sub_lt hN zero_lt_one
    rw [Finset.sum_eq_single ⟨N - 1, hlt⟩]
    · simp [Nat.sub_add_cancel hN, Fin.last]
    · intro k _ hk
      have hne : k.1 ≠ N - 1 := fun h ↦ hk (Fin.ext h)
      have hkne : k.1 + 1 ≠ N := by omega
      simp [hkne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hsum_mid :
      (∑ k : Fin N, ∑ r : Fin p,
        (w ⟨k.1 * p + r.1, simIdx_lt k r⟩ -
          w ⟨k.1 * p + r.1 + 1, simIdx_succ_lt k r⟩) ^ 2) =
        ∑ i : Fin (N * p), (w i.castSucc - w i.succ) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨k, r⟩ ↦ ?_
    have hval : (finProdFinEquiv (k, r)).1 = k.1 * p + r.1 := by
      dsimp [finProdFinEquiv]
      ring
    have hi0 : (⟨k.1 * p + r.1, simIdx_lt k r⟩ : Fin (N * p + 1)) =
        (finProdFinEquiv (k, r)).castSucc := by
      ext
      exact hval.symm
    have hi1 : (⟨k.1 * p + r.1 + 1, simIdx_succ_lt k r⟩ : Fin (N * p + 1)) =
        (finProdFinEquiv (k, r)).succ := by
      ext
      rw [Fin.val_succ, hval]
    rw [hi0, hi1]
  rw [hsum_zero, hsum_last, hsum_mid]
  ring

/-- Global matrix `simGlobalMatrix N p` is positive definite whenever `1 ≤ N` (and in
particular for `N > 1` as in `samplepaper.tex:436`). -/
theorem simGlobalMatrix_posDef {N : ℕ} (hN : 1 ≤ N) (p : ℕ) :
    (simGlobalMatrix N p).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨simGlobalMatrix_isHermitian N p, fun x hx ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin (N * p + 1)) := WithLp.toLp 2 x
  have hquad : star x ⬝ᵥ ((simGlobalMatrix N p) *ᵥ x) = ⟪w, simGlobalLin N p w⟫ := by
    rw [simGlobalLin_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply]
    simp only [w, dotProduct_comm]
  rw [hquad, inner_simGlobalLin hN p w]
  have hnn : 0 ≤ (w 0) ^ 2 + (∑ i : Fin (N * p), (w i.castSucc - w i.succ) ^ 2) +
      (w (Fin.last (N * p))) ^ 2 := by
    positivity
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hw0 : w 0 = 0 := by
    have : (w 0) ^ 2 = 0 := by
      have h1 : 0 ≤ ∑ i : Fin (N * p), (w i.castSucc - w i.succ) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : 0 ≤ (w (Fin.last (N * p))) ^ 2 := sq_nonneg _
      linarith [sq_nonneg (w 0)]
    exact sq_eq_zero_iff.mp this
  have hsum0 : ∑ i : Fin (N * p), (w i.castSucc - w i.succ) ^ 2 = 0 := by
    have h1 : 0 ≤ (w 0) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (w (Fin.last (N * p))) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ∑ i : Fin (N * p), (w i.castSucc - w i.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hstep : ∀ i : Fin (N * p), w i.castSucc = w i.succ := by
    intro i
    have hi : (w i.castSucc - w i.succ) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hall : ∀ (j : ℕ) (hj : j < N * p + 1), w ⟨j, hj⟩ = 0 := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact hw0
    | succ j ih =>
      intro hj
      have hj' : j < N * p := Nat.lt_of_succ_lt_succ hj
      have heq := (hstep ⟨j, hj'⟩).symm
      have hi1 : (⟨j, hj'⟩ : Fin (N * p)).succ = ⟨j + 1, hj⟩ := rfl
      have hi0 : (⟨j, hj'⟩ : Fin (N * p)).castSucc = ⟨j, Nat.lt_of_succ_lt hj⟩ := rfl
      rw [hi1, hi0] at heq
      exact heq.trans (ih (Nat.lt_of_succ_lt hj))
  apply hx
  ext i
  exact hall i.1 i.isLt

end ClientAndGlobalMatrix

/-! ### Client vectors `b_k`, global vector `b`, losses, and gradients -/

section LossAndGrad

/-- Client linear-term vector `b_k` (`eqn7`, `samplepaper.tex:470-474`): first standard basis
vector `e_0` for client `k = 0`, and `0` for `0 < k`. -/
def simClientVec (N p : ℕ) (k : Fin N) : EuclideanSpace ℝ (Fin (N * p + 1)) :=
  if k.1 = 0 then EuclideanSpace.single 0 (1 : ℝ) else 0

/-- Definitional expansion of `simClientVec`. -/
theorem simClientVec_def (N p : ℕ) (k : Fin N) :
    simClientVec N p k = if k.1 = 0 then EuclideanSpace.single 0 (1 : ℝ) else 0 := by
  rfl

/-- Value of `simClientVec` at the first client (`k.1 = 0`). -/
@[simp]
theorem simClientVec_zero_idx {N p : ℕ} {k : Fin N} (hk : k.1 = 0) :
    simClientVec N p k = EuclideanSpace.single 0 (1 : ℝ) := by
  rw [simClientVec_def, ite_eq_left_iff.mpr fun hc ↦ (hc hk).elim]

/-- Value of `simClientVec` at all other clients (`k.1 ≠ 0`). -/
@[simp]
theorem simClientVec_of_ne_zero {N p : ℕ} {k : Fin N} (hk : k.1 ≠ 0) :
    simClientVec N p k = 0 := by
  rw [simClientVec_def, ite_eq_right_iff.mpr fun hc ↦ (hk hc).elim]

/-- Global linear-term vector `b = ∑ k : Fin N, b_k` (`eqn5`, `samplepaper.tex:442`). -/
def simGlobalVec (N p : ℕ) : EuclideanSpace ℝ (Fin (N * p + 1)) :=
  ∑ k : Fin N, simClientVec N p k

/-- Definitional expansion of `simGlobalVec`. -/
theorem simGlobalVec_def (N p : ℕ) :
    simGlobalVec N p = ∑ k : Fin N, simClientVec N p k := by
  rfl

/-- Evaluation of `simGlobalVec` for `1 ≤ N`: `simGlobalVec N p = EuclideanSpace.single 0 1`. -/
@[simp]
theorem simGlobalVec_eq {N : ℕ} (hN : 1 ≤ N) (p : ℕ) :
    simGlobalVec N p = EuclideanSpace.single 0 (1 : ℝ) := by
  rw [simGlobalVec_def, Finset.sum_eq_single ⟨0, hN⟩]
  · exact simClientVec_zero_idx rfl
  · intro k _ hk
    exact simClientVec_of_ne_zero fun h ↦ hk (Fin.ext h)
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Local client quadratic loss `F_k(w) = 2⁻¹ * (wᵀ A_k w - 2 b_kᵀ w) + (μ / 2) * ‖w‖^2`
(`eqn8`, `samplepaper.tex:477`). -/
def simClientLoss (N p : ℕ) (μ : ℝ) (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) : ℝ :=
  (1 / 2 : ℝ) * (⟪w, simClientLin N p k w⟫ - 2 * ⟪simClientVec N p k, w⟫) + (μ / 2) * ‖w‖ ^ 2

/-- Definitional expansion of `simClientLoss`. -/
theorem simClientLoss_def (N p : ℕ) (μ : ℝ) (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simClientLoss N p μ k w =
      (1 / 2 : ℝ) * (⟪w, simClientLin N p k w⟫ - 2 * ⟪simClientVec N p k, w⟫) +
        (μ / 2) * ‖w‖ ^ 2 := by
  rfl

/-- Evaluation of `simClientLoss`. -/
@[simp, grind =]
theorem simClientLoss_apply (N p : ℕ) (μ : ℝ) (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simClientLoss N p μ k w =
      (1 / 2 : ℝ) * (⟪w, simClientLin N p k w⟫ - 2 * ⟪simClientVec N p k, w⟫) +
        (μ / 2) * ‖w‖ ^ 2 := by
  rfl

/-- Global quadratic loss `F(w) = (2N)⁻¹ * (wᵀ A w - 2 bᵀ w) + (μ / 2) * ‖w‖^2`
(`eqn3`, `samplepaper.tex:434`). -/
def simGlobalLoss (N p : ℕ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin (N * p + 1))) : ℝ :=
  (1 / (2 * (N : ℝ))) * (⟪w, simGlobalLin N p w⟫ - 2 * ⟪simGlobalVec N p, w⟫) +
    (μ / 2) * ‖w‖ ^ 2

/-- Definitional expansion of `simGlobalLoss`. -/
theorem simGlobalLoss_def (N p : ℕ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simGlobalLoss N p μ w =
      (1 / (2 * (N : ℝ))) * (⟪w, simGlobalLin N p w⟫ - 2 * ⟪simGlobalVec N p, w⟫) +
        (μ / 2) * ‖w‖ ^ 2 := by
  rfl

/-- Evaluation of `simGlobalLoss`. -/
@[simp, grind =]
theorem simGlobalLoss_apply (N p : ℕ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simGlobalLoss N p μ w =
      (1 / (2 * (N : ℝ))) * (⟪w, simGlobalLin N p w⟫ - 2 * ⟪simGlobalVec N p, w⟫) +
        (μ / 2) * ‖w‖ ^ 2 := by
  rfl

/-- Finite-average identity `F(w) = N⁻¹ * ∑ k : Fin N, F_k(w)` (`samplepaper.tex:479`). -/
theorem simGlobalLoss_eq_avg {N : ℕ} (hN : 1 ≤ N) (p : ℕ) (μ : ℝ)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simGlobalLoss N p μ w = (N : ℝ)⁻¹ * ∑ k : Fin N, simClientLoss N p μ k w := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [simGlobalLoss_apply]
  simp_rw [simClientLoss_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← inner_sum, ← sum_inner, ← simGlobalLin_eq_sum, ← simGlobalVec_def,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNpos.ne']

/-- Gradient of `simClientLoss N p μ k`: `∇F_k(w) = A_k w - b_k + μ w`. -/
def simClientGrad (N p : ℕ) (μ : ℝ) (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) : EuclideanSpace ℝ (Fin (N * p + 1)) :=
  simClientLin N p k w - simClientVec N p k + μ • w

/-- Definitional expansion of `simClientGrad`. -/
theorem simClientGrad_def (N p : ℕ) (μ : ℝ) (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simClientGrad N p μ k w = simClientLin N p k w - simClientVec N p k + μ • w := by
  rfl

/-- Evaluation of `simClientGrad`. -/
@[simp, grind =]
theorem simClientGrad_apply (N p : ℕ) (μ : ℝ) (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simClientGrad N p μ k w = simClientLin N p k w - simClientVec N p k + μ • w := by
  rfl

/-- Gradient of `simGlobalLoss N p μ`: `∇F(w) = N⁻¹ (A w - b) + μ w`. -/
def simGlobalGrad (N p : ℕ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    EuclideanSpace ℝ (Fin (N * p + 1)) :=
  (N : ℝ)⁻¹ • (simGlobalLin N p w - simGlobalVec N p) + μ • w

/-- Definitional expansion of `simGlobalGrad`. -/
theorem simGlobalGrad_def (N p : ℕ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simGlobalGrad N p μ w = (N : ℝ)⁻¹ • (simGlobalLin N p w - simGlobalVec N p) + μ • w := by
  rfl

/-- Evaluation of `simGlobalGrad`. -/
@[simp, grind =]
theorem simGlobalGrad_apply (N p : ℕ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simGlobalGrad N p μ w = (N : ℝ)⁻¹ • (simGlobalLin N p w - simGlobalVec N p) + μ • w := by
  rfl

/-- Finite-average identity for gradients: `∇F(w) = N⁻¹ • ∑ k : Fin N, ∇F_k(w)`. -/
theorem simGlobalGrad_eq_avg {N : ℕ} (hN : 1 ≤ N) (p : ℕ) (μ : ℝ)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simGlobalGrad N p μ w = (N : ℝ)⁻¹ • ∑ k : Fin N, simClientGrad N p μ k w := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [simGlobalGrad_apply]
  simp_rw [simClientGrad_apply]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← simGlobalLin_eq_sum, ← simGlobalVec_def,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_add, smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]

private lemma hasFDerivAt_quadLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hsym : ∀ u v, ⟪u, T v⟫ = ⟪T u, v⟫) (b : E) (c μ : ℝ) (w : E) :
    HasFDerivAt (fun x ↦ c * (⟪x, T x⟫ - 2 * ⟪b, x⟫) + (μ / 2) * ‖x‖ ^ 2)
      (innerSL ℝ ((2 * c) • (T w - b) + μ • w)) w := by
  have h1 : HasFDerivAt (fun x ↦ ⟪x, T x⟫) ((fderivInnerCLM ℝ (w, T w)).comp
      ((ContinuousLinearMap.id ℝ E).prod T)) w :=
    (hasFDerivAt_id w).inner ℝ (T.hasFDerivAt)
  have h2 : HasFDerivAt (fun x ↦ ⟪b, x⟫) (innerSL ℝ b) w :=
    (innerSL ℝ b).hasFDerivAt
  have h3 : HasFDerivAt (fun x ↦ ‖x‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hcomb := (((h1.sub (h2.const_mul 2)).const_mul c).add (h3.const_mul (μ / 2)))
  refine hcomb.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
    fderivInnerCLM_apply, smul_eq_mul, coe_innerSL_apply, inner_add_left, inner_smul_left,
    inner_sub_left, RCLike.conj_to_real]
  have h1' : ⟪h, T w⟫ = ⟪T w, h⟫ := real_inner_comm (T w) h
  have h2' : ⟪w, T h⟫ = ⟪T w, h⟫ := hsym w h
  rw [h1', h2']
  ring

/-- Fréchet derivative of `simClientLoss N p μ k` at `w` equals `innerSL ℝ (simClientGrad ...)`. -/
theorem hasFDerivAt_simClientLoss (N p : ℕ) (μ : ℝ) (k : Fin N)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    HasFDerivAt (simClientLoss N p μ k) (innerSL ℝ (simClientGrad N p μ k w)) w := by
  have h := hasFDerivAt_quadLoss (simClientLin N p k) (simClientLin_symm N p k)
    (simClientVec N p k) (1 / 2 : ℝ) μ w
  have hcoeff : (2 * (1 / 2 : ℝ)) • (simClientLin N p k w - simClientVec N p k) + μ • w =
      simClientGrad N p μ k w := by
    rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, one_smul, simClientGrad_apply]
  rw [hcoeff] at h
  exact h

/-- Fréchet derivative of `simGlobalLoss N p μ` at `w` equals `innerSL ℝ (simGlobalGrad ...)`. -/
theorem hasFDerivAt_simGlobalLoss (N p : ℕ) (μ : ℝ)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    HasFDerivAt (simGlobalLoss N p μ) (innerSL ℝ (simGlobalGrad N p μ w)) w := by
  have h := hasFDerivAt_quadLoss (simGlobalLin N p) (simGlobalLin_symm N p)
    (simGlobalVec N p) (1 / (2 * (N : ℝ))) μ w
  have hcoeff :
      (2 * (1 / (2 * (N : ℝ)))) • (simGlobalLin N p w - simGlobalVec N p) + μ • w =
        simGlobalGrad N p μ w := by
    have h2 : 2 * (1 / (2 * (N : ℝ))) = (N : ℝ)⁻¹ := by
      by_cases hN0 : (N : ℝ) = 0
      · simp [hN0]
      · field_simp [hN0]
    rw [h2, simGlobalGrad_apply]
  rw [hcoeff] at h
  exact h

end LossAndGrad

/-! ### Strong convexity, gradient smoothness, assumption lifts, and heterogeneity -/

section CurvatureAndAssumptions

private lemma strongConvexOn_quadLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hsym : ∀ u v, ⟪u, T v⟫ = ⟪T u, v⟫) (hnn : ∀ z, 0 ≤ ⟪z, T z⟫)
    (b : E) {c : ℝ} (hc : 0 ≤ c) (μ : ℝ) :
    StrongConvexOn Set.univ μ (fun w ↦ c * (⟪w, T w⟫ - 2 * ⟪b, w⟫) + (μ / 2) * ‖w‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hfun : (fun w ↦ c * (⟪w, T w⟫ - 2 * ⟪b, w⟫) + (μ / 2) * ‖w‖ ^ 2 - μ / 2 * ‖w‖ ^ 2) =
      (fun w ↦ c * (⟪w, T w⟫ - 2 * ⟪b, w⟫)) := by
    ext w
    ring
  rw [hfun]
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff :
      s * (c * (⟪x, T x⟫ - 2 * ⟪b, x⟫)) + t * (c * (⟪y, T y⟫ - 2 * ⟪b, y⟫)) -
          c * (⟪s • x + t • y, T (s • x + t • y)⟫ - 2 * ⟪b, s • x + t • y⟫) =
        c * (s * t * ⟪x - y, T (x - y)⟫) := by
    have hxy : ⟪y, T x⟫ = ⟪x, T y⟫ := by rw [hsym y x, real_inner_comm]
    have h1 : s = 1 - t := by linarith
    simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hxy]
    rw [h1]
    ring
  have hnonneg : 0 ≤ c * (s * t * ⟪x - y, T (x - y)⟫) :=
    mul_nonneg hc (mul_nonneg (mul_nonneg hs ht) (hnn (x - y)))
  linarith

/-- Each client loss `simClientLoss N p μ k` is `μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_simClientLoss (N p : ℕ) (μ : ℝ) (k : Fin N) :
    StrongConvexOn Set.univ μ (simClientLoss N p μ k) :=
  strongConvexOn_quadLoss (simClientLin N p k) (simClientLin_symm N p k)
    (inner_simClientLin_nonneg N p k) (simClientVec N p k) (by norm_num) μ

/-- The global loss `simGlobalLoss N p μ` is `μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_simGlobalLoss (N p : ℕ) (μ : ℝ) :
    StrongConvexOn Set.univ μ (simGlobalLoss N p μ) := by
  refine strongConvexOn_quadLoss (simGlobalLin N p) (simGlobalLin_symm N p) ?_
    (simGlobalVec N p) (by positivity) μ
  intro z
  rw [simGlobalLin_eq_sum, inner_sum]
  exact Finset.sum_nonneg fun k _ ↦ inner_simClientLin_nonneg N p k z

/-- Smoothness of `simClientLoss`: for `0 ≤ μ`, `simClientLoss N p μ k` has `(μ + 4)`-Lipschitz
gradient `simClientGrad N p μ k`. -/
theorem hasLipschitzGrad_simClientLoss {N p : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (k : Fin N) :
    TauCeti.HasLipschitzGrad (μ + 4) (simClientLoss N p μ k) (simClientGrad N p μ k) := by
  refine ⟨by linarith, fun w ↦ hasFDerivAt_simClientLoss N p μ k w, fun x y ↦ ?_⟩
  have hsub : simClientGrad N p μ k x - simClientGrad N p μ k y =
      simClientLin N p k (x - y) + μ • (x - y) := by
    simp only [simClientGrad_apply, map_sub, smul_sub]
    abel
  rw [hsub]
  have htri : ‖simClientLin N p k (x - y) + μ • (x - y)‖ ≤
      ‖simClientLin N p k (x - y)‖ + ‖μ • (x - y)‖ := norm_add_le _ _
  have h1 : ‖simClientLin N p k (x - y)‖ ≤ 4 * ‖x - y‖ :=
    simClientLin_norm_le N p k (x - y)
  have h2 : ‖μ • (x - y)‖ = μ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hμ]
  linarith

/-- Smoothness of `simGlobalLoss`: for `0 ≤ μ`, `simGlobalLoss N p μ` has `(μ + 4)`-Lipschitz
gradient `simGlobalGrad N p μ`. -/
theorem hasLipschitzGrad_simGlobalLoss {N p : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    TauCeti.HasLipschitzGrad (μ + 4) (simGlobalLoss N p μ) (simGlobalGrad N p μ) := by
  refine ⟨by linarith, fun w ↦ hasFDerivAt_simGlobalLoss N p μ w, fun x y ↦ ?_⟩
  have hsub : simGlobalGrad N p μ x - simGlobalGrad N p μ y =
      (N : ℝ)⁻¹ • simGlobalLin N p (x - y) + μ • (x - y) := by
    simp only [simGlobalGrad_apply, map_sub, smul_sub]
    abel
  rw [hsub]
  have htri : ‖(N : ℝ)⁻¹ • simGlobalLin N p (x - y) + μ • (x - y)‖ ≤
      ‖(N : ℝ)⁻¹ • simGlobalLin N p (x - y)‖ + ‖μ • (x - y)‖ := norm_add_le _ _
  have h1 : ‖(N : ℝ)⁻¹ • simGlobalLin N p (x - y)‖ ≤ 4 * ‖x - y‖ := by
    by_cases hN0 : N = 0
    · simp [hN0, mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (norm_nonneg _)]
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), simGlobalLin_eq_sum]
      have hsum : ‖∑ k : Fin N, simClientLin N p k (x - y)‖ ≤
          ∑ k : Fin N, ‖simClientLin N p k (x - y)‖ := norm_sum_le _ _
      have hle : ∑ k : Fin N, ‖simClientLin N p k (x - y)‖ ≤
          ∑ k : Fin N, 4 * ‖x - y‖ :=
        Finset.sum_le_sum fun k _ ↦ simClientLin_norm_le N p k (x - y)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      calc
        (N : ℝ)⁻¹ * ‖∑ k : Fin N, simClientLin N p k (x - y)‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (4 * ‖x - y‖)) :=
            mul_le_mul_of_nonneg_left (hsum.trans hle) (inv_nonneg.mpr hNpos.le)
        _ = 4 * ‖x - y‖ := by field_simp [hNpos.ne']
  have h2 : ‖μ • (x - y)‖ = μ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hμ]
  linarith

/-- Per-sample loss family realizing `simClientLoss N p μ k` uniformly across models and samples. -/
def simFSample (M₀ N calN p : ℕ) (μ : ℝ) :
    Fin M₀ → Fin N → Fin calN → EuclideanSpace ℝ (Fin (N * p + 1)) → ℝ :=
  fun _ k _ w ↦ simClientLoss N p μ k w

/-- Definitional expansion of `simFSample`. -/
theorem simFSample_def (M₀ N calN p : ℕ) (μ : ℝ) (m : Fin M₀) (k : Fin N) (y : Fin calN)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simFSample M₀ N calN p μ m k y w = simClientLoss N p μ k w := by
  rfl

/-- Evaluation of `simFSample`. -/
@[simp, grind =]
theorem simFSample_apply (M₀ N calN p : ℕ) (μ : ℝ) (m : Fin M₀) (k : Fin N) (y : Fin calN)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simFSample M₀ N calN p μ m k y w = simClientLoss N p μ k w := by
  rfl

/-- Per-sample gradient family realizing `simClientGrad N p μ k`. -/
def simGradSample (M₀ N calN p : ℕ) (μ : ℝ) :
    Fin M₀ → Fin N → Fin calN → EuclideanSpace ℝ (Fin (N * p + 1)) →
      EuclideanSpace ℝ (Fin (N * p + 1)) :=
  fun _ k _ w ↦ simClientGrad N p μ k w

/-- Definitional expansion of `simGradSample`. -/
theorem simGradSample_def (M₀ N calN p : ℕ) (μ : ℝ) (m : Fin M₀) (k : Fin N) (y : Fin calN)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simGradSample M₀ N calN p μ m k y w = simClientGrad N p μ k w := by
  rfl

/-- Evaluation of `simGradSample`. -/
@[simp, grind =]
theorem simGradSample_apply (M₀ N calN p : ℕ) (μ : ℝ) (m : Fin M₀) (k : Fin N) (y : Fin calN)
    (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    simGradSample M₀ N calN p μ m k y w = simClientGrad N p μ k w := by
  rfl

/-- `clientLoss` of `simFSample` equals `simClientLoss` whenever `1 ≤ calN`. -/
theorem clientLoss_simFSample {M₀ N calN p : ℕ} (hcal : 1 ≤ calN) (μ : ℝ)
    (m : Fin M₀) (k : Fin N) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    clientLoss (simFSample M₀ N calN p μ) m k w = simClientLoss N p μ k w := by
  have hcal_pos : (0 : ℝ) < (calN : ℝ) := Nat.cast_pos.mpr hcal
  rw [clientLoss_apply]
  simp only [simFSample_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hcal_pos.ne']

/-- `clientGrad` of `simGradSample` equals `simClientGrad` whenever `1 ≤ calN`. -/
theorem clientGrad_simGradSample {M₀ N calN p : ℕ} (hcal : 1 ≤ calN) (μ : ℝ)
    (m : Fin M₀) (k : Fin N) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    clientGrad (simGradSample M₀ N calN p μ) m k w = simClientGrad N p μ k w := by
  have hcal_pos : (0 : ℝ) < (calN : ℝ) := Nat.cast_pos.mpr hcal
  rw [clientGrad_apply]
  simp only [simGradSample_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul, inv_mul_cancel₀ hcal_pos.ne', one_smul]

/-- `globalLoss` of `simFSample` equals `simGlobalLoss` whenever `1 ≤ N` and `1 ≤ calN`. -/
theorem globalLoss_simFSample {M₀ N calN p : ℕ} (hN : 1 ≤ N) (hcal : 1 ≤ calN) (μ : ℝ)
    (m : Fin M₀) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    globalLoss (simFSample M₀ N calN p μ) m w = simGlobalLoss N p μ w := by
  rw [globalLoss_apply]
  simp_rw [clientLoss_simFSample hcal]
  exact (simGlobalLoss_eq_avg hN p μ w).symm

/-- `globalGrad` of `simGradSample` equals `simGlobalGrad` whenever `1 ≤ N` and `1 ≤ calN`. -/
theorem globalGrad_simGradSample {M₀ N calN p : ℕ} (hN : 1 ≤ N) (hcal : 1 ≤ calN) (μ : ℝ)
    (m : Fin M₀) (w : EuclideanSpace ℝ (Fin (N * p + 1))) :
    globalGrad (simGradSample M₀ N calN p μ) m w = simGlobalGrad N p μ w := by
  rw [globalGrad_apply]
  simp_rw [clientGrad_simGradSample hcal]
  exact (simGlobalGrad_eq_avg hN p μ w).symm

/-- Assumption 1 (`IsStrongConvexClients`) holds for `simFSample` whenever `1 ≤ calN` and
`0 < μ`. -/
theorem isStrongConvexClients_simFSample {M₀ N calN p : ℕ} (hcal : 1 ≤ calN) {μ : ℝ}
    (hμ : 0 < μ) :
    IsStrongConvexClients μ (simFSample M₀ N calN p μ) := by
  refine isStrongConvexClients_iff.mpr ⟨hμ, fun m k ↦ ?_⟩
  have hfun : clientLoss (simFSample M₀ N calN p μ) m k = simClientLoss N p μ k := by
    funext w
    exact clientLoss_simFSample hcal μ m k w
  rw [hfun]
  exact strongConvexOn_simClientLoss N p μ k

/-- Assumption 2 (`HasLipschitzGradClients`) holds for `(simFSample, simGradSample)` with
smoothness constant `μ + 4` whenever `1 ≤ calN` and `0 ≤ μ`. -/
theorem hasLipschitzGradClients_simFSample {M₀ N calN p : ℕ} (hcal : 1 ≤ calN) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    HasLipschitzGradClients (μ + 4) (simFSample M₀ N calN p μ) (simGradSample M₀ N calN p μ) := by
  refine hasLipschitzGradClients_iff.mpr ⟨by linarith, fun m k _ w ↦ ?_, fun m k ↦ ?_⟩
  · exact hasFDerivAt_simClientLoss N p μ k w
  · have hf : clientLoss (simFSample M₀ N calN p μ) m k = simClientLoss N p μ k := by
      funext w
      exact clientLoss_simFSample hcal μ m k w
    have hg : clientGrad (simGradSample M₀ N calN p μ) m k = simClientGrad N p μ k := by
      funext w
      exact clientGrad_simGradSample hcal μ m k w
    rw [hf, hg]
    exact hasLipschitzGrad_simClientLoss hμ k

/-- Assumption 4 (`HasPerSampleGradBound`) holds trivially for `simGradSample` with `β₁ = 0`
and `β₂ = 1` whenever `1 ≤ calN`. -/
theorem hasPerSampleGradBound_simGradSample {M₀ N calN p : ℕ} (hcal : 1 ≤ calN) (μ : ℝ) :
    HasPerSampleGradBound (fun _ ↦ 0) (fun _ ↦ 1) (simGradSample M₀ N calN p μ) := by
  refine hasPerSampleGradBound_iff.mpr ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun m k y w ↦ ?_⟩
  rw [simGradSample_apply, clientGrad_simGradSample hcal μ m k w, zero_add, one_mul]

/-- At `w = 0`, client `0` has nonzero gradient `-e_0`. -/
theorem simClientGrad_zero_at_zero {N : ℕ} (hN : 1 ≤ N) (p : ℕ) (μ : ℝ) :
    simClientGrad N p μ ⟨0, hN⟩ 0 = -EuclideanSpace.single 0 (1 : ℝ) := by
  simp [simClientGrad_apply, simClientVec_zero_idx]

/-- At `w = 0`, every client `k` with `k.1 ≠ 0` has vanishing gradient. -/
theorem simClientGrad_ne_zero_at_zero {N p : ℕ} {μ : ℝ} {k : Fin N} (hk : k.1 ≠ 0) :
    simClientGrad N p μ k 0 = 0 := by
  simp [simClientGrad_apply, simClientVec_of_ne_zero hk]

/-- Client `0`'s minimizer in `simFSample` is nonzero (`1 ≤ N, 1 ≤ calN, 0 < μ`). -/
theorem clientMinimizer_simFSample_ne_zero_of_zero {M₀ N calN p : ℕ}
    (hN : 1 ≤ N) (hcal : 1 ≤ calN) {μ : ℝ} (hμ : 0 < μ) (m : Fin M₀) :
    clientMinimizer (simFSample M₀ N calN p μ) m ⟨0, hN⟩ ≠ 0 := by
  have hconv := isStrongConvexClients_simFSample (M₀ := M₀) (N := N) (p := p) hcal hμ
  have hsm := hasLipschitzGradClients_simFSample (M₀ := M₀) (N := N) (p := p) hcal hμ.le
  have hmin := clientMinimizer_isMinOn hconv hsm m ⟨0, hN⟩
  have hgrad : clientGrad (simGradSample M₀ N calN p μ) m ⟨0, hN⟩
      (clientMinimizer (simFSample M₀ N calN p μ) m ⟨0, hN⟩) = 0 :=
    (hsm.hasLipschitzGrad m ⟨0, hN⟩).grad_eq_zero_of_isMin hmin
  intro heq
  rw [heq, clientGrad_simGradSample hcal μ m ⟨0, hN⟩ 0, simClientGrad_zero_at_zero hN p μ] at hgrad
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (N * p + 1)) ↦ v 0) hgrad
  simp at hcoord

/-- Every client `k` with `k.1 ≠ 0` has unique minimizer `0` in `simFSample`. -/
theorem clientMinimizer_simFSample_eq_zero_of_ne {M₀ N calN p : ℕ}
    (hcal : 1 ≤ calN) {μ : ℝ} (hμ : 0 < μ) (m : Fin M₀) {k : Fin N} (hk : k.1 ≠ 0) :
    clientMinimizer (simFSample M₀ N calN p μ) m k = 0 := by
  have hconv := isStrongConvexClients_simFSample (M₀ := M₀) (N := N) (p := p) hcal hμ
  have hsm := hasLipschitzGradClients_simFSample (M₀ := M₀) (N := N) (p := p) hcal hμ.le
  have hmin0 : IsMinOn (clientLoss (simFSample M₀ N calN p μ) m k) univ 0 := by
    intro y _
    have hd := hasFDerivAt_clientLoss hsm.hasFDerivAt m k 0
    have hg0 : clientGrad (simGradSample M₀ N calN p μ) m k 0 = 0 := by
      rw [clientGrad_simGradSample hcal μ m k 0, simClientGrad_ne_zero_at_zero hk]
    have htan := (hconv.strongConvexOn m k).add_inner_add_half_le_of_hasFDerivAt hd y
    rw [hg0, inner_zero_left, add_zero] at htan
    have hnn : 0 ≤ μ / 2 * ‖y - 0‖ ^ 2 := by positivity
    exact (le_add_of_nonneg_right hnn).trans htan
  obtain ⟨u, _, hu_uniq⟩ := existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad
    hconv.pos hsm.pos (hconv.strongConvexOn m k) (hsm.hasLipschitzGrad m k)
  have hmin_cm := clientMinimizer_isMinOn hconv hsm m k
  exact (hu_uniq _ hmin_cm).trans (hu_uniq 0 hmin0).symm

/-- For `2 ≤ N`, client `0` and client `1` have distinct minimizers in `simFSample`. -/
theorem clientMinimizer_simFSample_zero_ne_one {M₀ N calN p : ℕ}
    (hN : 2 ≤ N) (hcal : 1 ≤ calN) {μ : ℝ} (hμ : 0 < μ) (m : Fin M₀) :
    clientMinimizer (simFSample M₀ N calN p μ) m ⟨0, by omega⟩ ≠
      clientMinimizer (simFSample M₀ N calN p μ) m ⟨1, by omega⟩ := by
  rw [clientMinimizer_simFSample_eq_zero_of_ne hcal hμ m (k := ⟨1, by omega⟩) (by simp)]
  exact clientMinimizer_simFSample_ne_zero_of_zero (by omega) hcal hμ m

/-- The global minimizer of `simFSample` is nonzero whenever `1 ≤ N`, `1 ≤ calN`, and `0 < μ`. -/
theorem globalMinimizer_simFSample_ne_zero {M₀ N calN p : ℕ}
    (hN : 1 ≤ N) (hcal : 1 ≤ calN) {μ : ℝ} (hμ : 0 < μ) (m : Fin M₀) :
    globalMinimizer (simFSample M₀ N calN p μ) m ≠ 0 := by
  have hconv := isStrongConvexClients_simFSample (M₀ := M₀) (N := N) (p := p) hcal hμ
  have hsm := hasLipschitzGradClients_simFSample (M₀ := M₀) (N := N) (p := p) hcal hμ.le
  have hgrad := globalGrad_globalMinimizer hN hconv hsm m
  intro heq
  rw [heq, globalGrad_simGradSample hN hcal μ m 0, simGlobalGrad_apply,
    simGlobalVec_eq hN] at hgrad
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (N * p + 1)) ↦ v 0) hgrad
  simp [hNpos.ne'] at hcoord

/-- Strict positivity of the heterogeneity gap `0 < Γ^(m)` for the Section 6.1 quadratic
simulation model whenever `2 ≤ N`, `1 ≤ calN`, and `0 < μ`. -/
theorem heterogeneityGap_simFSample_pos {M₀ N calN p : ℕ}
    (hN : 2 ≤ N) (hcal : 1 ≤ calN) {μ : ℝ} (hμ : 0 < μ) (m : Fin M₀) :
    0 < heterogeneityGap (simFSample M₀ N calN p μ) m := by
  have hN1 : 1 ≤ N := by omega
  have hconv := isStrongConvexClients_simFSample (M₀ := M₀) (N := N) (p := p) hcal hμ
  have hsm := hasLipschitzGradClients_simFSample (M₀ := M₀) (N := N) (p := p) hcal hμ.le
  set f := simFSample M₀ N calN p μ
  set wStar := globalMinimizer f m
  have hwStar_ne : wStar ≠ 0 := globalMinimizer_simFSample_ne_zero hN1 hcal hμ m
  have hcm1 : clientMinimizer f m ⟨1, by omega⟩ = 0 :=
    clientMinimizer_simFSample_eq_zero_of_ne hcal hμ m (k := ⟨1, by omega⟩) (by simp)
  have hterm_nonneg : ∀ k : Fin N,
      0 ≤ clientLoss f m k wStar - clientLoss f m k (clientMinimizer f m k) := by
    intro k
    exact sub_nonneg.mpr (clientMinimizer_isMinOn hconv hsm m k (mem_univ wStar))
  have hterm1_pos :
      0 < clientLoss f m ⟨1, by omega⟩ wStar -
        clientLoss f m ⟨1, by omega⟩ (clientMinimizer f m ⟨1, by omega⟩) := by
    have hlow := (hconv.strongConvexOn m ⟨1, by omega⟩).half_mul_norm_sub_sq_le_of_isMin
      (clientMinimizer_isMinOn hconv hsm m ⟨1, by omega⟩) wStar
    rw [hcm1, sub_zero] at hlow
    have hpos : 0 < μ / 2 * ‖wStar‖ ^ 2 := by
      have hn : 0 < ‖wStar‖ := norm_pos_iff.mpr hwStar_ne
      positivity
    rw [hcm1]
    exact hpos.trans_le hlow
  have hsum_pos :
      0 < ∑ k : Fin N, (clientLoss f m k wStar - clientLoss f m k (clientMinimizer f m k)) := by
    refine Finset.sum_pos' (fun k _ ↦ hterm_nonneg k) ⟨⟨1, by omega⟩, Finset.mem_univ _, hterm1_pos⟩
  rw [heterogeneityGap_def, globalLoss_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  exact mul_pos (inv_pos.mpr hNpos) hsum_pos

end CurvatureAndAssumptions

end Papers.arxiv_2207_04330
