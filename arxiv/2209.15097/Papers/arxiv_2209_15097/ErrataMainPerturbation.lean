module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v2), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.ErrataCounterexamples

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Rank-2 Perturbation and Uniqueness Lemma for Literal `thm:main_thm` (`δ → +∞`)

Constructs the rank-2 feasible perturbation `mainPerturbZ`, proves PSD polarization dominance
for feasible families summing to `liftedPartitionMatrix (clusterFiber (mainZ m₀))`, and
establishes deterministic objective superiority on the box event `mainRectSets`, formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `MAIN.tex`, Section 3.1 (`\label{thm:main_thm}`, lines 574–592),
  and `Papers/arxiv-2209.15097/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

section MainPerturbation

/-- Balanced 2-cluster assignment `[0, m₀) ↦ 0`, `[m₀, 2 m₀) ↦ 1` on `Fin (2 * m₀)`. -/
def mainZ (m₀ : ℕ) : Fin (2 * m₀) → Fin 2 := fun i ↦ if i.1 < m₀ then 0 else 1

lemma mainZ_eq_zero_iff {m₀ : ℕ} (i : Fin (2 * m₀)) : mainZ m₀ i = 0 ↔ i.1 < m₀ := by
  dsimp [mainZ]; split_ifs with h <;> simp [h]

lemma mainZ_eq_one_iff {m₀ : ℕ} (i : Fin (2 * m₀)) : mainZ m₀ i = 1 ↔ m₀ ≤ i.1 := by
  dsimp [mainZ]; split_ifs with h <;> simp [h]; omega

/-- Each cluster of `mainZ m₀` has cardinality `m₀`. -/
lemma card_clusterFiber_mainZ {m₀ : ℕ} (k : Fin 2) : (clusterFiber (mainZ m₀) k).card = m₀ := by
  fin_cases k
  · exact card_clusterFiber_fin_range_eq (mainZ m₀) 0 0 m₀ (by omega) fun i ↦ by
      simp only [mainZ]; split_ifs <;> simp <;> omega
  · exact card_clusterFiber_fin_range_eq (mainZ m₀) 1 m₀ m₀ (by omega) fun i ↦ by
      simp only [mainZ]; split_ifs <;> simp <;> omega

lemma minHarmonicClusterSize_mainZ {m₀ : ℕ} :
    minHarmonicClusterSize (mainZ m₀) = (m₀ : ℝ) :=
  minHarmonicClusterSize_eq_of_const_card le_rfl card_clusterFiber_mainZ

lemma minClusterSize_mainZ {m₀ : ℕ} : minClusterSize (mainZ m₀) = (m₀ : ℝ) := by
  rw [minClusterSize_def, dite_eq_left zero_lt_two]
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq
    (by simp [card_clusterFiber_mainZ 0])) (Finset.le_inf' _ _ fun k _ ↦ ?_)
  rw [card_clusterFiber_mainZ k]

/-- Normalized cluster-0 indicator `e₀v = m₀^{-1/2} 1_{G₀}`. -/
def mainE0v (m₀ : ℕ) : Fin (2 * m₀) → ℝ :=
  fun i ↦ if i.1 < m₀ then (√(m₀ : ℝ))⁻¹ else 0

/-- Coordinate-wise unfolding of `mainE0v`. -/
lemma mainE0v_apply (m₀ : ℕ) (i : Fin (2 * m₀)) :
    mainE0v m₀ i = if i.1 < m₀ then (√(m₀ : ℝ))⁻¹ else 0 := by rfl

/-- Normalized cluster-1 indicator `e₁v = m₀^{-1/2} 1_{G₁}`. -/
def mainE1v (m₀ : ℕ) : Fin (2 * m₀) → ℝ :=
  fun i ↦ if m₀ ≤ i.1 then (√(m₀ : ℝ))⁻¹ else 0

/-- Coordinate-wise unfolding of `mainE1v`. -/
lemma mainE1v_apply (m₀ : ℕ) (i : Fin (2 * m₀)) :
    mainE1v m₀ i = if m₀ ≤ i.1 then (√(m₀ : ℝ))⁻¹ else 0 := by rfl

/-- Two-coordinate unit contrast `q` supported on `{0, 1} ⊆ G₀`, orthogonal to `1_{G₀}`. -/
def mainQ (m₀ : ℕ) : Fin (2 * m₀) → ℝ :=
  fun i ↦ if i.1 = 0 then (√2)⁻¹ else if i.1 = 1 then -(√2)⁻¹ else 0

/-- Coordinate-wise unfolding of `mainQ`. -/
lemma mainQ_apply (m₀ : ℕ) (i : Fin (2 * m₀)) :
    mainQ m₀ i = if i.1 = 0 then (√2)⁻¹ else if i.1 = 1 then -(√2)⁻¹ else 0 := by rfl

lemma vecMulVec_mainE0v {m₀ : ℕ} :
    Matrix.vecMulVec (mainE0v m₀) (mainE0v m₀) =
      clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0 := by
  ext i j
  simp only [Matrix.vecMulVec_apply, mainE0v, clusterLiftedMatrix_apply, mem_clusterFiber_iff,
    mainZ_eq_zero_iff, card_clusterFiber_mainZ]
  by_cases hi : i.1 < m₀ <;> by_cases hj : j.1 < m₀ <;>
    simp [hi, hj, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m₀)]

lemma vecMulVec_mainE1v {m₀ : ℕ} :
    Matrix.vecMulVec (mainE1v m₀) (mainE1v m₀) =
      clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1 := by
  ext i j
  simp only [Matrix.vecMulVec_apply, mainE1v, clusterLiftedMatrix_apply, mem_clusterFiber_iff,
    mainZ_eq_one_iff, card_clusterFiber_mainZ]
  by_cases hi : m₀ ≤ i.1 <;> by_cases hj : m₀ ≤ j.1 <;>
    simp [hi, hj, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m₀)]

lemma sum_pair_zero_one {m₀ : ℕ} (hm₀ : 2 ≤ m₀) (f : Fin (2 * m₀) → ℝ)
    (hf : ∀ i : Fin (2 * m₀), 2 ≤ i.1 → f i = 0) :
    ∑ i : Fin (2 * m₀), f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let S : Finset (Fin (2 * m₀)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hf i (by
    by_contra! hlt
    exact hi (by simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)),
    Finset.sum_pair (by simp [Fin.ext_iff])]

private lemma dotProduct_mainE0v_self {m₀ : ℕ} (hm₀ : 0 < m₀) :
    mainE0v m₀ ⬝ᵥ mainE0v m₀ = 1 := by
  have htr : mainE0v m₀ ⬝ᵥ mainE0v m₀ =
      (Matrix.vecMulVec (mainE0v m₀) (mainE0v m₀)).trace := by rfl
  rw [htr, vecMulVec_mainE0v, trace_clusterLiftedMatrix_of_nonempty
    (Finset.card_pos.mp (by rw [card_clusterFiber_mainZ]; exact hm₀))]

private lemma dotProduct_mainE1v_self {m₀ : ℕ} (hm₀ : 0 < m₀) :
    mainE1v m₀ ⬝ᵥ mainE1v m₀ = 1 := by
  have htr : mainE1v m₀ ⬝ᵥ mainE1v m₀ =
      (Matrix.vecMulVec (mainE1v m₀) (mainE1v m₀)).trace := by rfl
  rw [htr, vecMulVec_mainE1v, trace_clusterLiftedMatrix_of_nonempty
    (Finset.card_pos.mp (by rw [card_clusterFiber_mainZ]; exact hm₀))]

private lemma dotProduct_mainE0v_mainE1v {m₀ : ℕ} : mainE0v m₀ ⬝ᵥ mainE1v m₀ = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  dsimp [mainE0v, mainE1v]; split_ifs with h1 h2 <;> [omega; simp; simp; simp]

private lemma dotProduct_mainQ_self {m₀ : ℕ} (hm₀ : 2 ≤ m₀) :
    mainQ m₀ ⬝ᵥ mainQ m₀ = 1 := by
  rw [dotProduct, sum_pair_zero_one hm₀ _ fun i hi ↦ by
    simp [mainQ, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]]
  simp [mainQ, ← mul_inv]; norm_num

private lemma dotProduct_mainQ_mainE0v {m₀ : ℕ} (hm₀ : 2 ≤ m₀) :
    mainQ m₀ ⬝ᵥ mainE0v m₀ = 0 := by
  rw [dotProduct, sum_pair_zero_one hm₀ _ fun i hi ↦ by
    simp [mainQ, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]]
  simp [mainQ, mainE0v, show (0 : ℕ) < m₀ by omega, show (1 : ℕ) < m₀ by omega]

private lemma dotProduct_mainQ_mainE1v {m₀ : ℕ} (hm₀ : 2 ≤ m₀) :
    mainQ m₀ ⬝ᵥ mainE1v m₀ = 0 := by
  rw [dotProduct, sum_pair_zero_one hm₀ _ fun i hi ↦ by
    simp [mainQ, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]]
  simp [mainQ, mainE1v, show ¬m₀ ≤ 0 by omega, show ¬m₀ ≤ 1 by omega]

lemma dotProduct_mainQ_ones {m₀ : ℕ} (hm₀ : 2 ≤ m₀) :
    mainQ m₀ ⬝ᵥ (fun _ ↦ 1) = 0 := by
  rw [dotProduct, sum_pair_zero_one hm₀ _ fun i hi ↦ by
    simp [mainQ, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]]
  simp [mainQ]

private lemma dotProduct_mainE0v_ones {m₀ : ℕ} :
    mainE0v m₀ ⬝ᵥ (fun _ ↦ 1) = √(m₀ : ℝ) := by
  simp only [dotProduct, mainE0v, mul_one]
  rw [Finset.sum_congr rfl fun i _ ↦ (by
    by_cases h : i.1 < m₀ <;> simp [mem_clusterFiber_iff, mainZ_eq_zero_iff, h] :
    (if i.1 < m₀ then (√(m₀ : ℝ))⁻¹ else 0) =
      if i ∈ clusterFiber (mainZ m₀) 0 then (√(m₀ : ℝ))⁻¹ else 0),
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    card_clusterFiber_mainZ]
  rcases eq_or_ne m₀ 0 with rfl | hm₀
  · simp
  · have : 0 < √(m₀ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm₀))
    field_simp [this.ne']; exact (Real.sq_sqrt (Nat.cast_nonneg m₀)).symm

private lemma dotProduct_mainE1v_ones {m₀ : ℕ} :
    mainE1v m₀ ⬝ᵥ (fun _ ↦ 1) = √(m₀ : ℝ) := by
  simp only [dotProduct, mainE1v, mul_one]
  rw [Finset.sum_congr rfl fun i _ ↦ (by
    by_cases h : m₀ ≤ i.1 <;> simp [mem_clusterFiber_iff, mainZ_eq_one_iff, h] :
    (if m₀ ≤ i.1 then (√(m₀ : ℝ))⁻¹ else 0) =
      if i ∈ clusterFiber (mainZ m₀) 1 then (√(m₀ : ℝ))⁻¹ else 0),
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    card_clusterFiber_mainZ]
  rcases eq_or_ne m₀ 0 with rfl | hm₀
  · simp
  · have : 0 < √(m₀ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm₀))
    field_simp [this.ne']; exact (Real.sq_sqrt (Nat.cast_nonneg m₀)).symm

/-- First rank-1 factor of `mainPerturbZ 0`: `x₁ = √(1/2 - ε) e₀v + √ε q`. -/
def mainPerturbX1 (m₀ : ℕ) (ε : ℝ) : Fin (2 * m₀) → ℝ :=
  fun i ↦ √(1 / 2 - ε) * mainE0v m₀ i + √ε * mainQ m₀ i

/-- First rank-1 factor of `mainPerturbZ 1`: `y₁ = √(1/2 - ε) e₀v - √ε q`. -/
def mainPerturbY1 (m₀ : ℕ) (ε : ℝ) : Fin (2 * m₀) → ℝ :=
  fun i ↦ √(1 / 2 - ε) * mainE0v m₀ i - √ε * mainQ m₀ i

/-- Second rank-1 factor of `mainPerturbZ 0`: `c = √ε (e₀v + e₁v)`. -/
def mainPerturbC (m₀ : ℕ) (ε : ℝ) : Fin (2 * m₀) → ℝ :=
  fun i ↦ √ε * (mainE0v m₀ i + mainE1v m₀ i)

/-- Second rank-1 factor of `mainPerturbZ 1`: `dvec = √(1 - 2 ε) e₁v`. -/
def mainPerturbD (m₀ : ℕ) (ε : ℝ) : Fin (2 * m₀) → ℝ :=
  fun i ↦ √(1 - 2 * ε) * mainE1v m₀ i

/-- Rank-2 LA-SDP feasible perturbation differing from
`clusterLiftedMatrix (clusterFiber (mainZ m₀))` at order `√ε` while maintaining strict
nonnegativity and row sums `1` for `0 < ε ≤ (4 m₀)⁻¹`. -/
def mainPerturbZ (m₀ : ℕ) (ε : ℝ) : Fin 2 → Matrix (Fin (2 * m₀)) (Fin (2 * m₀)) ℝ :=
  ![Matrix.vecMulVec (mainPerturbX1 m₀ ε) (mainPerturbX1 m₀ ε) +
      Matrix.vecMulVec (mainPerturbC m₀ ε) (mainPerturbC m₀ ε),
    Matrix.vecMulVec (mainPerturbY1 m₀ ε) (mainPerturbY1 m₀ ε) +
      Matrix.vecMulVec (mainPerturbD m₀ ε) (mainPerturbD m₀ ε)]

lemma isLASDPFeasible_mainPerturbZ {m₀ : ℕ} (hm₀ : 4 ≤ m₀) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ (4 * (m₀ : ℝ))⁻¹) : IsLASDPFeasible (2 * m₀) 2 (mainPerturbZ m₀ ε) := by
  have hm₀_r : (4 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have h2ε : 2 * ε ≤ 1 / 2 := by
    nlinarith only [hε_le, hm₀_r, mul_inv_cancel₀ (by linarith only [hm₀_r] : 4 * (m₀ : ℝ) ≠ 0)]
  have h12 : 0 ≤ 1 / 2 - ε := by linarith only [h2ε]
  have h1_2ε : 0 ≤ 1 - 2 * ε := by linarith only [h2ε]
  have hpsd : ∀ k, (mainPerturbZ m₀ ε k).PosSemidef := fun k ↦ by
    fin_cases k
    · exact Matrix.PosSemidef.add
        (by simpa only [star_trivial] using
          Matrix.posSemidef_vecMulVec_self_star (mainPerturbX1 m₀ ε))
        (by simpa only [star_trivial] using
          Matrix.posSemidef_vecMulVec_self_star (mainPerturbC m₀ ε))
    · exact Matrix.PosSemidef.add
        (by simpa only [star_trivial] using
          Matrix.posSemidef_vecMulVec_self_star (mainPerturbY1 m₀ ε))
        (by simpa only [star_trivial] using
          Matrix.posSemidef_vecMulVec_self_star (mainPerturbD m₀ ε))
  have hdot_pair : ∀ (a b : ℝ) (u v : Fin (2 * m₀) → ℝ),
      (fun i ↦ a * u i + b * v i) ⬝ᵥ (fun i ↦ a * u i + b * v i) =
        a ^ 2 * (u ⬝ᵥ u) + 2 * a * b * (u ⬝ᵥ v) + b ^ 2 * (v ⬝ᵥ v) := fun a b u v ↦ by
    simp only [dotProduct]
    rw [Finset.sum_congr rfl fun i _ ↦ (by ring :
      (a * u i + b * v i) * (a * u i + b * v i) =
        a ^ 2 * (u i * u i) + 2 * a * b * (u i * v i) + b ^ 2 * (v i * v i))]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have htr_vv : ∀ v : Fin (2 * m₀) → ℝ, (Matrix.vecMulVec v v).trace = v ⬝ᵥ v := fun _ ↦ rfl
  have hm₀_pos : 0 < m₀ := by omega
  have hm₀_ge2 : 2 ≤ m₀ := by omega
  have htr : ∑ k : Fin 2, (mainPerturbZ m₀ ε k).trace = (2 : ℕ) := by
    rw [Fin.sum_univ_two]
    dsimp [mainPerturbZ]
    simp only [Matrix.trace_add, htr_vv]
    have hx1 : mainPerturbX1 m₀ ε ⬝ᵥ mainPerturbX1 m₀ ε = 1 / 2 := by
      have h := hdot_pair √(1 / 2 - ε) √ε (mainE0v m₀) (mainQ m₀)
      rw [dotProduct_mainE0v_self hm₀_pos, dotProduct_mainQ_self hm₀_ge2,
        show mainE0v m₀ ⬝ᵥ mainQ m₀ = mainQ m₀ ⬝ᵥ mainE0v m₀ from dotProduct_comm _ _,
        dotProduct_mainQ_mainE0v hm₀_ge2, Real.sq_sqrt h12, Real.sq_sqrt hε_pos.le] at h
      rw [show mainPerturbX1 m₀ ε = fun i ↦ √(1 / 2 - ε) * mainE0v m₀ i + √ε * mainQ m₀ i from
        rfl, h]; ring
    have hy1 : mainPerturbY1 m₀ ε ⬝ᵥ mainPerturbY1 m₀ ε = 1 / 2 := by
      have h := hdot_pair √(1 / 2 - ε) (-√ε) (mainE0v m₀) (mainQ m₀)
      have heq : mainPerturbY1 m₀ ε = fun i ↦ √(1 / 2 - ε) * mainE0v m₀ i + (-√ε) * mainQ m₀ i :=
        funext fun i ↦ by simp [mainPerturbY1, sub_eq_add_neg]
      rw [heq, h, dotProduct_mainE0v_self hm₀_pos, dotProduct_mainQ_self hm₀_ge2,
        show mainE0v m₀ ⬝ᵥ mainQ m₀ = mainQ m₀ ⬝ᵥ mainE0v m₀ from dotProduct_comm _ _,
        dotProduct_mainQ_mainE0v hm₀_ge2, Real.sq_sqrt h12, neg_sq, Real.sq_sqrt hε_pos.le]
      ring
    have hc : mainPerturbC m₀ ε ⬝ᵥ mainPerturbC m₀ ε = 2 * ε := by
      have h := hdot_pair √ε √ε (mainE0v m₀) (mainE1v m₀)
      have heq : mainPerturbC m₀ ε = fun i ↦ √ε * mainE0v m₀ i + √ε * mainE1v m₀ i :=
        funext fun i ↦ by simp [mainPerturbC, mul_add]
      rw [heq, h, dotProduct_mainE0v_self hm₀_pos, dotProduct_mainE1v_self hm₀_pos,
        dotProduct_mainE0v_mainE1v, Real.sq_sqrt hε_pos.le]
      ring
    have hd : mainPerturbD m₀ ε ⬝ᵥ mainPerturbD m₀ ε = 1 - 2 * ε := by
      have h := hdot_pair √(1 - 2 * ε) 0 (mainE1v m₀) (mainE1v m₀)
      have heq : mainPerturbD m₀ ε = fun i ↦ √(1 - 2 * ε) * mainE1v m₀ i + 0 * mainE1v m₀ i :=
        funext fun i ↦ by simp [mainPerturbD]
      rw [heq, h, dotProduct_mainE1v_self hm₀_pos, Real.sq_sqrt h1_2ε]
      ring
    rw [hx1, hy1, hc, hd]; ring
  have hrow : (∑ k : Fin 2, mainPerturbZ m₀ ε k).mulVec (fun _ ↦ 1) = fun _ ↦ 1 := by
    have hmv : ∀ v : Fin (2 * m₀) → ℝ,
        (Matrix.vecMulVec v v).mulVec (fun _ ↦ 1) = (v ⬝ᵥ fun _ ↦ 1) • v := fun v ↦ by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ← Finset.mul_sum]; ring
    have hdot_lin : ∀ a b : ℝ, ∀ u v : Fin (2 * m₀) → ℝ,
        (fun i ↦ a * u i + b * v i) ⬝ᵥ (fun _ ↦ 1) =
          a * (u ⬝ᵥ fun _ ↦ 1) + b * (v ⬝ᵥ fun _ ↦ 1) := fun a b u v ↦ by
      simp only [dotProduct, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [Fin.sum_univ_two]
    dsimp [mainPerturbZ]
    simp only [Matrix.add_mulVec, hmv]
    have hx_dot : mainPerturbX1 m₀ ε ⬝ᵥ (fun _ ↦ 1) = √(1 / 2 - ε) * √(m₀ : ℝ) := by
      rw [show mainPerturbX1 m₀ ε = fun i ↦ √(1 / 2 - ε) * mainE0v m₀ i + √ε * mainQ m₀ i from
        rfl, hdot_lin, dotProduct_mainE0v_ones, dotProduct_mainQ_ones hm₀_ge2, mul_zero, add_zero]
    have hy_dot : mainPerturbY1 m₀ ε ⬝ᵥ (fun _ ↦ 1) = √(1 / 2 - ε) * √(m₀ : ℝ) := by
      have heq : mainPerturbY1 m₀ ε = fun i ↦ √(1 / 2 - ε) * mainE0v m₀ i + (-√ε) * mainQ m₀ i :=
        funext fun i ↦ by simp [mainPerturbY1, sub_eq_add_neg]
      rw [heq, hdot_lin, dotProduct_mainE0v_ones, dotProduct_mainQ_ones hm₀_ge2, mul_zero, add_zero]
    have hc_dot : mainPerturbC m₀ ε ⬝ᵥ (fun _ ↦ 1) = 2 * √ε * √(m₀ : ℝ) := by
      have heq : mainPerturbC m₀ ε = fun i ↦ √ε * mainE0v m₀ i + √ε * mainE1v m₀ i :=
        funext fun i ↦ by simp [mainPerturbC, mul_add]
      rw [heq, hdot_lin, dotProduct_mainE0v_ones, dotProduct_mainE1v_ones]; ring
    have hd_dot : mainPerturbD m₀ ε ⬝ᵥ (fun _ ↦ 1) = √(1 - 2 * ε) * √(m₀ : ℝ) := by
      have heq : mainPerturbD m₀ ε = fun i ↦ √(1 - 2 * ε) * mainE1v m₀ i + 0 * mainE1v m₀ i :=
        funext fun i ↦ by simp [mainPerturbD]
      rw [heq, hdot_lin, dotProduct_mainE1v_ones]; ring
    rw [hx_dot, hy_dot, hc_dot, hd_dot]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mainPerturbX1, mainPerturbY1,
      mainPerturbC, mainPerturbD]
    have hsm₀ : √(m₀ : ℝ) * (√(m₀ : ℝ))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith only [hm₀_r])).ne'
    have hsq1 : √(1 / 2 - ε) * √(1 / 2 - ε) = 1 / 2 - ε := Real.mul_self_sqrt h12
    have hsq2 : √ε * √ε = ε := Real.mul_self_sqrt hε_pos.le
    have hsq3 : √(1 - 2 * ε) * √(1 - 2 * ε) = 1 - 2 * ε := Real.mul_self_sqrt h1_2ε
    dsimp [mainE0v, mainE1v]
    by_cases hi : i.1 < m₀
    · have hnot : ¬m₀ ≤ i.1 := by omega
      simp only [hi, hnot, ↓reduceIte, add_zero, mul_zero]
      trans 2 * (√(1 / 2 - ε) * √(1 / 2 - ε)) * (√(m₀ : ℝ) * (√(m₀ : ℝ))⁻¹) +
          2 * (√ε * √ε) * (√(m₀ : ℝ) * (√(m₀ : ℝ))⁻¹)
      · ring
      · rw [hsq1, hsq2, hsm₀]; ring
    · have hge : m₀ ≤ i.1 := by omega
      have hq0 : mainQ m₀ i = 0 := by simp [mainQ, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]
      simp only [hi, hge, hq0, ↓reduceIte, zero_add, mul_zero, add_zero, sub_zero]
      trans (2 * (√ε * √ε) + √(1 - 2 * ε) * √(1 - 2 * ε)) * (√(m₀ : ℝ) * (√(m₀ : ℝ))⁻¹)
      · ring
      · rw [hsq2, hsq3, hsm₀]; ring
  have hdiff_nn : √ε * (√2)⁻¹ ≤ √(1 / 2 - ε) * (√(m₀ : ℝ))⁻¹ := by
    rw [← Real.sqrt_inv 2, ← Real.sqrt_inv (m₀ : ℝ), ← Real.sqrt_mul hε_pos.le,
      ← Real.sqrt_mul h12]
    refine Real.sqrt_le_sqrt ?_
    have hmul : (m₀ : ℝ) * ε ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg m₀)
      rwa [show (m₀ : ℝ) * (4 * (m₀ : ℝ))⁻¹ = 1 / 4 by
        field_simp [(by linarith only [hm₀_r] : (m₀ : ℝ) ≠ 0)]] at this
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hmul, h2ε]
  have hvec_nn : ∀ i : Fin (2 * m₀),
      0 ≤ mainPerturbX1 m₀ ε i ∧ 0 ≤ mainPerturbY1 m₀ ε i ∧
      0 ≤ mainPerturbC m₀ ε i ∧ 0 ≤ mainPerturbD m₀ ε i := fun i ↦ by
    have he0 : 0 ≤ mainE0v m₀ i := by dsimp [mainE0v]; split_ifs <;> positivity
    have he1 : 0 ≤ mainE1v m₀ i := by dsimp [mainE1v]; split_ifs <;> positivity
    refine ⟨?_, ?_, mul_nonneg (Real.sqrt_nonneg _) (add_nonneg he0 he1),
      mul_nonneg (Real.sqrt_nonneg _) he1⟩
    · dsimp [mainPerturbX1, mainQ, mainE0v]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, show (0 : ℕ) < m₀ by omega, ↓reduceIte]; positivity
      · by_cases hi1 : i.1 = 1
        · simp only [hi1, show ¬(1 : ℕ) = 0 by omega, show (1 : ℕ) < m₀ by omega, ↓reduceIte]
          have hneg : √ε * -(√2)⁻¹ = -(√ε * (√2)⁻¹) := mul_neg _ _
          linarith only [hdiff_nn, hneg]
        · simp only [hi0, hi1, ↓reduceIte, mul_zero, add_zero]
          exact mul_nonneg (Real.sqrt_nonneg _) (by split_ifs <;> positivity)
    · dsimp [mainPerturbY1, mainQ, mainE0v]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, show (0 : ℕ) < m₀ by omega, ↓reduceIte]
        linarith only [hdiff_nn]
      · by_cases hi1 : i.1 = 1
        · simp only [hi1, show ¬(1 : ℕ) = 0 by omega, show (1 : ℕ) < m₀ by omega, ↓reduceIte]
          rw [mul_neg, sub_neg_eq_add]; positivity
        · simp only [hi0, hi1, ↓reduceIte, mul_zero, sub_zero]
          exact mul_nonneg (Real.sqrt_nonneg _) (by split_ifs <;> positivity)
  have hnn : ∀ k i j, 0 ≤ mainPerturbZ m₀ ε k i j := fun k i j ↦ by
    fin_cases k
    · exact add_nonneg (mul_nonneg (hvec_nn i).1 (hvec_nn j).1)
        (mul_nonneg (hvec_nn i).2.2.1 (hvec_nn j).2.2.1)
    · exact add_nonneg (mul_nonneg (hvec_nn i).2.1 (hvec_nn j).2.1)
        (mul_nonneg (hvec_nn i).2.2.2 (hvec_nn j).2.2.2)
  exact ⟨hpsd, htr, hrow, hnn⟩

lemma sum_mainPerturbZ_ne_liftedPartitionMatrix {m₀ : ℕ} (hm₀ : 4 ≤ m₀) {ε : ℝ} (hε_pos : 0 < ε) :
    ∑ k : Fin 2, mainPerturbZ m₀ ε k ≠ liftedPartitionMatrix (clusterFiber (mainZ m₀)) := by
  intro heq
  have hent := congrFun (congrFun heq ⟨0, by omega⟩) ⟨m₀, by omega⟩
  have hrhs : liftedPartitionMatrix (clusterFiber (mainZ m₀)) ⟨0, by omega⟩ ⟨m₀, by omega⟩ = 0 := by
    have h0_not1 : (⟨0, by omega⟩ : Fin (2 * m₀)) ∉ clusterFiber (mainZ m₀) 1 := by
      rw [mem_clusterFiber_iff, mainZ_eq_one_iff]; dsimp; omega
    have h1_not0 : (⟨m₀, by omega⟩ : Fin (2 * m₀)) ∉ clusterFiber (mainZ m₀) 0 := by
      rw [mem_clusterFiber_iff, mainZ_eq_zero_iff]; dsimp; omega
    simp only [liftedPartitionMatrix_apply, Fin.sum_univ_two, Fin.isValue,
      clusterLiftedMatrix_apply, h0_not1, h1_not0, and_false, false_and, ↓reduceIte, add_zero]
  have hm₀_pos : 0 < m₀ := by omega
  have hlhs : (∑ k : Fin 2, mainPerturbZ m₀ ε k) ⟨0, by omega⟩ ⟨m₀, by omega⟩ =
      ε * ((√(m₀ : ℝ))⁻¹ * (√(m₀ : ℝ))⁻¹) := by
    rw [Fin.sum_univ_two]
    have hx_m0 : mainPerturbX1 m₀ ε ⟨m₀, by omega⟩ = 0 := by
      simp [mainPerturbX1, mainE0v, mainQ, show m₀ ≠ 0 by omega, show m₀ ≠ 1 by omega]
    have hy_m0 : mainPerturbY1 m₀ ε ⟨m₀, by omega⟩ = 0 := by
      simp [mainPerturbY1, mainE0v, mainQ, show m₀ ≠ 0 by omega, show m₀ ≠ 1 by omega]
    have hc_0 : mainPerturbC m₀ ε ⟨0, by omega⟩ = √ε * (√(m₀ : ℝ))⁻¹ := by
      simp [mainPerturbC, mainE0v, mainE1v, hm₀_pos, show ¬m₀ ≤ 0 by omega]
    have hc_m0 : mainPerturbC m₀ ε ⟨m₀, by omega⟩ = √ε * (√(m₀ : ℝ))⁻¹ := by
      simp [mainPerturbC, mainE0v, mainE1v]
    have hd_0 : mainPerturbD m₀ ε ⟨0, by omega⟩ = 0 := by
      simp [mainPerturbD, mainE1v, show ¬m₀ ≤ 0 by omega]
    simp only [mainPerturbZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
      Matrix.vecMulVec_apply, hx_m0, hy_m0, hc_0, hc_m0, hd_0, mul_zero, zero_mul, add_zero,
      zero_add]
    calc √ε * (√(m₀ : ℝ))⁻¹ * (√ε * (√(m₀ : ℝ))⁻¹)
        = (√ε * √ε) * ((√(m₀ : ℝ))⁻¹ * (√(m₀ : ℝ))⁻¹) := by ring
      _ = ε * ((√(m₀ : ℝ))⁻¹ * (√(m₀ : ℝ))⁻¹) := by rw [Real.mul_self_sqrt hε_pos.le]
  rw [hlhs, hrhs, mul_eq_zero] at hent
  rcases hent with h0 | h0
  · exact hε_pos.ne' h0
  · have : 0 < (√(m₀ : ℝ))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m₀)))
    exact (mul_pos this this).ne' h0

private lemma kmeansSDPObjective_add_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    kmeansSDPObjective A (B + C) = kmeansSDPObjective A B + kmeansSDPObjective A C := by
  simp only [kmeansSDPObjective_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma kmeansSDPObjective_sub_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    kmeansSDPObjective A (B - C) = kmeansSDPObjective A B - kmeansSDPObjective A C := by
  simp only [kmeansSDPObjective_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma kmeansSDPObjective_smul_right {n : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    kmeansSDPObjective A (c • B) = c * kmeansSDPObjective A B := by
  simp only [kmeansSDPObjective_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma kmeansSDPObjective_sub_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    kmeansSDPObjective (A - B) C = kmeansSDPObjective A C - kmeansSDPObjective B C := by
  simp only [kmeansSDPObjective_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma kmeansSDPObjective_add_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    kmeansSDPObjective (A + B) C = kmeansSDPObjective A C + kmeansSDPObjective B C := by
  simp only [kmeansSDPObjective_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma kmeansSDPObjective_smul_left {n : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    kmeansSDPObjective (c • A) B = c * kmeansSDPObjective A B := by
  simp only [kmeansSDPObjective_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma lasdpObjective_mainPerturbZ_sub_eq {m₀ : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε12 : ε ≤ 1 / 2)
    (A : Fin 2 → Matrix (Fin (2 * m₀)) (Fin (2 * m₀)) ℝ) :
    let Z₀ := clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0
    let Z₁ := clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1
    let B_cross := Matrix.vecMulVec (mainE0v m₀) (mainQ m₀) +
      Matrix.vecMulVec (mainQ m₀) (mainE0v m₀)
    let B_inter := Matrix.vecMulVec (mainE0v m₀) (mainE1v m₀) +
      Matrix.vecMulVec (mainE1v m₀) (mainE0v m₀)
    let B_qq := Matrix.vecMulVec (mainQ m₀) (mainQ m₀)
    lasdpObjective A (mainPerturbZ m₀ ε) -
        lasdpObjective A (clusterLiftedMatrix (clusterFiber (mainZ m₀))) =
      (1 / 2 : ℝ) * kmeansSDPObjective (A 1 - A 0) Z₀ +
        (√(1 / 2 - ε) * √ε) * kmeansSDPObjective (A 0 - A 1) B_cross +
        ε * (kmeansSDPObjective (A 0 + A 1) B_qq + kmeansSDPObjective (A 0) B_inter +
          kmeansSDPObjective (A 0 - (2 : ℝ) • A 1) Z₁ - kmeansSDPObjective (A 1) Z₀) := by
  intro Z₀ Z₁ B_cross B_inter B_qq
  have hsq1 : √(1 / 2 - ε) * √(1 / 2 - ε) = 1 / 2 - ε :=
    Real.mul_self_sqrt (by linarith only [hε12])
  have hsq2 : √ε * √ε = ε := Real.mul_self_sqrt hε0
  have hsq3 : √(1 - 2 * ε) * √(1 - 2 * ε) = 1 - 2 * ε :=
    Real.mul_self_sqrt (by linarith only [hε12])
  have hZ0 : mainPerturbZ m₀ ε 0 - Z₀ = -(1 / 2 : ℝ) • Z₀ +
      (√(1 / 2 - ε) * √ε) • B_cross + ε • (B_qq + B_inter + Z₁) := by
    dsimp only [Z₀, Z₁]
    rw [← vecMulVec_mainE0v, ← vecMulVec_mainE1v]
    ext i j
    simp only [mainPerturbZ, Matrix.cons_val_zero, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, mainPerturbX1, mainPerturbC,
      B_cross, B_inter, B_qq]
    linear_combination (mainE0v m₀ i * mainE0v m₀ j) * hsq1 +
      (mainQ m₀ i * mainQ m₀ j + (mainE0v m₀ i + mainE1v m₀ i) * (mainE0v m₀ j + mainE1v m₀ j)) *
        hsq2
  have hZ1 : mainPerturbZ m₀ ε 1 - Z₁ = (1 / 2 - ε) • Z₀ -
      (√(1 / 2 - ε) * √ε) • B_cross + ε • B_qq - (2 * ε) • Z₁ := by
    dsimp only [Z₀, Z₁]
    rw [← vecMulVec_mainE0v, ← vecMulVec_mainE1v,
      show mainPerturbZ m₀ ε 1 =
          Matrix.vecMulVec (mainPerturbY1 m₀ ε) (mainPerturbY1 m₀ ε) +
            Matrix.vecMulVec (mainPerturbD m₀ ε) (mainPerturbD m₀ ε) from rfl]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, mainPerturbY1, mainPerturbD, B_cross, B_qq]
    linear_combination (mainE0v m₀ i * mainE0v m₀ j) * hsq1 +
      (mainQ m₀ i * mainQ m₀ j) * hsq2 + (mainE1v m₀ i * mainE1v m₀ j) * hsq3
  rw [lasdpObjective_apply, lasdpObjective_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    show kmeansSDPObjective (A 0) (mainPerturbZ m₀ ε 0) +
        kmeansSDPObjective (A 1) (mainPerturbZ m₀ ε 1) -
      (kmeansSDPObjective (A 0) Z₀ + kmeansSDPObjective (A 1) Z₁) =
      kmeansSDPObjective (A 0) (mainPerturbZ m₀ ε 0 - Z₀) +
        kmeansSDPObjective (A 1) (mainPerturbZ m₀ ε 1 - Z₁) by
      rw [kmeansSDPObjective_sub_right, kmeansSDPObjective_sub_right]; ring,
    hZ0, hZ1]
  simp only [kmeansSDPObjective_add_right, kmeansSDPObjective_sub_right,
    kmeansSDPObjective_smul_right, kmeansSDPObjective_add_left, kmeansSDPObjective_sub_left,
    kmeansSDPObjective_smul_left]
  ring

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {v : Fin n → ℝ}
    (hv : v ⬝ᵥ M.mulVec v = 0) : M.mulVec v = 0 := by
  have hsym : ∀ w : Fin n → ℝ, w ⬝ᵥ M.mulVec v = v ⬝ᵥ M.mulVec w := fun w ↦ by
    have hM' : Mᵀ = M := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hM.isHermitian
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hji : M i j = M j i := by simpa using congrFun (congrFun hM' j) i
    rw [hji]; ring
  have horth : ∀ w : Fin n → ℝ, w ⬝ᵥ M.mulVec v = 0 := fun w ↦ by
    set a := w ⬝ᵥ M.mulVec v; set b := w ⬝ᵥ M.mulVec w
    have hb : 0 ≤ b := by simpa using hM.dotProduct_mulVec_nonneg w
    set s := -a / (b + 1)
    have hq : 0 ≤ (v + s • w) ⬝ᵥ M.mulVec (v + s • w) := by
      simpa using hM.dotProduct_mulVec_nonneg (v + s • w)
    have hexp : (v + s • w) ⬝ᵥ M.mulVec (v + s • w) = 2 * s * a + s ^ 2 * b := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hv, hsym w, zero_add]
      dsimp only [a, b]; rw [hsym w]; ring
    have hneg : 2 * s * a + s ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
      dsimp [s]; field_simp [show b + 1 ≠ 0 by linarith only [hb]]; ring
    have hnonpos : a ^ 2 * (b + 2) ≤ 0 := by
      rw [hexp, hneg, div_nonneg_iff] at hq
      rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith only [hnum]
      · exact absurd hden (not_le.mpr (sq_pos_of_pos (by linarith only [hb])))
    have hsq0 : a ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hnonpos (by linarith only [hb])
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg a))
  have hself : M.mulVec v ⬝ᵥ M.mulVec v = 0 := horth (M.mulVec v)
  ext i
  have hsum : ∑ j : Fin n, (M.mulVec v j) ^ 2 = 0 := by simpa only [dotProduct, sq] using hself
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i
    (Finset.mem_univ i))

/-- Any LA-SDP feasible pair `Z'` summing to `liftedPartitionMatrix (clusterFiber (mainZ m₀))`
must be a block convex combination `t₀ Z₀^* + t₁ Z₁^*`, hence cannot exceed `obj(Z^*)` when both
swap inner products `⟪A 1 - A 0, Z₀^*⟫` and `⟪A 0 - A 1, Z₁^*⟫` are nonpositive. -/
lemma lasdpObjective_le_of_sum_eq_liftedPartitionMatrix {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    {A Z' : Fin 2 → Matrix (Fin (2 * m₀)) (Fin (2 * m₀)) ℝ}
    (hZ' : IsLASDPFeasible (2 * m₀) 2 Z')
    (hsum : Z' 0 + Z' 1 = liftedPartitionMatrix (clusterFiber (mainZ m₀)))
    (h01 : kmeansSDPObjective (A 1 - A 0) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0) ≤ 0)
    (h10 : kmeansSDPObjective (A 0 - A 1) (clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1) ≤ 0) :
    lasdpObjective A Z' ≤ lasdpObjective A (clusterLiftedMatrix (clusterFiber (mainZ m₀))) := by
  let Zstar := liftedPartitionMatrix (clusterFiber (mainZ m₀))
  have hcol_const : ∀ i₁ i₂ : Fin (2 * m₀), mainZ m₀ i₁ = mainZ m₀ i₂ →
      ∀ r : Fin (2 * m₀), Z' 0 r i₁ = Z' 0 r i₂ := fun i₁ i₂ hi r ↦ by
    let v : Fin (2 * m₀) → ℝ := Pi.single i₁ 1 - Pi.single i₂ 1
    have hZstar_v : Zstar.mulVec v = 0 := by
      ext s
      simp only [Matrix.mulVec, dotProduct, v, Pi.sub_apply, Pi.single_apply, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Pi.zero_apply, sub_eq_zero, Zstar, liftedPartitionMatrix_apply,
        Fin.sum_univ_two, clusterLiftedMatrix_apply, mem_clusterFiber_iff, hi]
    have hdot_sum : v ⬝ᵥ (Z' 0).mulVec v + v ⬝ᵥ (Z' 1).mulVec v = 0 := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, hsum, hZstar_v, dotProduct_zero]
    have h0_nn : 0 ≤ v ⬝ᵥ (Z' 0).mulVec v := by simpa using (hZ'.1 0).dotProduct_mulVec_nonneg v
    have h1_nn : 0 ≤ v ⬝ᵥ (Z' 1).mulVec v := by simpa using (hZ'.1 1).dotProduct_mulVec_nonneg v
    have hmul0 : (Z' 0).mulVec v = 0 := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero
      (hZ'.1 0) (by linarith only [hdot_sum, h0_nn, h1_nn])
    simpa [Matrix.mulVec, dotProduct, v, Pi.sub_apply, Pi.single_apply, mul_sub,
      Finset.sum_sub_distrib, sub_eq_zero] using congrFun hmul0 r
  have hsym0 : ∀ a b : Fin (2 * m₀), Z' 0 a b = Z' 0 b a := fun a b ↦ by
    simpa [Matrix.IsHermitian] using congrFun (congrFun (hZ'.1 0).isHermitian b) a
  have hblock_eq : ∀ {i₁ j₁ i₂ j₂ : Fin (2 * m₀)},
      mainZ m₀ i₁ = mainZ m₀ i₂ → mainZ m₀ j₁ = mainZ m₀ j₂ → Z' 0 i₁ j₁ = Z' 0 i₂ j₂ :=
    fun hi hj ↦ (hcol_const _ _ hj _).trans ((hsym0 _ _).trans ((hcol_const _ _ hi _).trans
      (hsym0 _ _)))
  have hcross0 : ∀ {i j : Fin (2 * m₀)}, mainZ m₀ i ≠ mainZ m₀ j → Z' 0 i j = 0 :=
    fun {i j} hij ↦ by
      have hz : Zstar i j = 0 := by
        simp only [Zstar, liftedPartitionMatrix_apply, Fin.sum_univ_two, clusterLiftedMatrix_apply,
          mem_clusterFiber_iff]
        split_ifs with h1 h2 h3
        · exact absurd (h1.1.trans h1.2.symm) hij
        · exact absurd (h1.1.trans h1.2.symm) hij
        · exact absurd (h3.1.trans h3.2.symm) hij
        · ring
      dsimp only [Zstar] at hz
      have he := congrFun (congrFun hsum i) j
      rw [Matrix.add_apply, hz] at he
      linarith only [he, hZ'.2.2.2 0 i j, hZ'.2.2.2 1 i j]
  let i0 : Fin (2 * m₀) := ⟨0, by omega⟩
  let i1 : Fin (2 * m₀) := ⟨m₀, by omega⟩
  have hzi0 : mainZ m₀ i0 = 0 := (mainZ_eq_zero_iff i0).mpr (by dsimp [i0]; omega)
  have hzi1 : mainZ m₀ i1 = 1 := (mainZ_eq_one_iff i1).mpr (by dsimp [i1]; omega)
  let t₀ : ℝ := (m₀ : ℝ) * Z' 0 i0 i0
  let t₁ : ℝ := (m₀ : ℝ) * Z' 0 i1 i1
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr (by omega)
  have ht0_bd : 0 ≤ t₀ ∧ t₀ ≤ 1 := by
    refine ⟨mul_nonneg hm₀_pos.le (hZ'.2.2.2 0 i0 i0), ?_⟩
    have he := congrFun (congrFun hsum i0) i0
    have hzs : Zstar i0 i0 = (m₀ : ℝ)⁻¹ := by
      simp [Zstar, liftedPartitionMatrix_apply, clusterLiftedMatrix_apply,
        mem_clusterFiber_iff, hzi0, card_clusterFiber_mainZ]
    dsimp only [Zstar] at hzs
    rw [Matrix.add_apply, hzs] at he
    have hle : Z' 0 i0 i0 ≤ (m₀ : ℝ)⁻¹ := by linarith only [he, hZ'.2.2.2 1 i0 i0]
    exact (mul_le_mul_of_nonneg_left hle hm₀_pos.le).trans_eq (mul_inv_cancel₀ hm₀_pos.ne')
  have ht1_bd : 0 ≤ t₁ ∧ t₁ ≤ 1 := by
    refine ⟨mul_nonneg hm₀_pos.le (hZ'.2.2.2 0 i1 i1), ?_⟩
    have he := congrFun (congrFun hsum i1) i1
    have hzs : Zstar i1 i1 = (m₀ : ℝ)⁻¹ := by
      simp [Zstar, liftedPartitionMatrix_apply, clusterLiftedMatrix_apply,
        mem_clusterFiber_iff, hzi1, card_clusterFiber_mainZ]
    dsimp only [Zstar] at hzs
    rw [Matrix.add_apply, hzs] at he
    have hle : Z' 0 i1 i1 ≤ (m₀ : ℝ)⁻¹ := by linarith only [he, hZ'.2.2.2 1 i1 i1]
    exact (mul_le_mul_of_nonneg_left hle hm₀_pos.le).trans_eq (mul_inv_cancel₀ hm₀_pos.ne')
  let Z₀ := clusterLiftedMatrix (clusterFiber (mainZ m₀)) 0
  let Z₁ := clusterLiftedMatrix (clusterFiber (mainZ m₀)) 1
  have hZ0_eq : Z' 0 = t₀ • Z₀ + t₁ • Z₁ := by
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
    have h01' : ((0 : Fin 2) = 1) = False := by decide
    have h10' : ((1 : Fin 2) = 0) = False := by decide
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Z₀, Z₁, clusterLiftedMatrix_apply,
      mem_clusterFiber_iff, card_clusterFiber_mainZ]
    rcases hfin2 (mainZ m₀ i) with hi | hi <;> rcases hfin2 (mainZ m₀ j) with hj | hj
    · simp only [hi, hj, h01', and_self, ↓reduceIte, mul_zero, add_zero, t₀]
      rw [mul_right_comm, mul_inv_cancel₀ hm₀_pos.ne', one_mul]
      exact hblock_eq (hi.trans hzi0.symm) (hj.trans hzi0.symm)
    · simp only [hi, hj, h01', h10', and_false, false_and, ↓reduceIte, mul_zero, add_zero]
      exact hcross0 (by rw [hi, hj]; decide)
    · simp only [hi, hj, h01', h10', and_false, false_and, ↓reduceIte, mul_zero, add_zero]
      exact hcross0 (by rw [hi, hj]; decide)
    · simp only [hi, hj, h10', and_self, ↓reduceIte, mul_zero, zero_add, t₁]
      rw [mul_right_comm, mul_inv_cancel₀ hm₀_pos.ne', one_mul]
      exact hblock_eq (hi.trans hzi1.symm) (hj.trans hzi1.symm)
  have hZstar_eq : Zstar = Z₀ + Z₁ := by
    simp only [Zstar, liftedPartitionMatrix_def, Fin.sum_univ_two, Z₀, Z₁]
  have hZ1_eq : Z' 1 = (1 - t₀) • Z₀ + (1 - t₁) • Z₁ := by
    have hsub : Z' 1 = Zstar - Z' 0 := eq_sub_of_add_eq' hsum
    rw [hsub, hZstar_eq, hZ0_eq]
    ext i j; simp; ring
  have hdiff_eq : lasdpObjective A Z' -
      lasdpObjective A (clusterLiftedMatrix (clusterFiber (mainZ m₀))) =
      (1 - t₀) * kmeansSDPObjective (A 1 - A 0) Z₀ +
        t₁ * kmeansSDPObjective (A 0 - A 1) Z₁ := by
    rw [lasdpObjective_apply, lasdpObjective_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    change kmeansSDPObjective (A 0) (Z' 0) + kmeansSDPObjective (A 1) (Z' 1) -
      (kmeansSDPObjective (A 0) Z₀ + kmeansSDPObjective (A 1) Z₁) = _
    rw [hZ0_eq, hZ1_eq]
    simp only [kmeansSDPObjective_add_right, kmeansSDPObjective_smul_right,
      kmeansSDPObjective_sub_left]
    ring
  have hle0 : (1 - t₀) * kmeansSDPObjective (A 1 - A 0) Z₀ +
      t₁ * kmeansSDPObjective (A 0 - A 1) Z₁ ≤ 0 := add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by linarith only [ht0_bd.2]) h01)
    (mul_nonpos_of_nonneg_of_nonpos ht1_bd.1 h10)
  linarith only [hdiff_eq, hle0]

lemma laSimMatrix_smul_one_eq {p n : ℕ} {s : ℝ} (hs : 0 < s)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (i j : Fin n) :
    laSimMatrix (s • (1 : Matrix (Fin p) (Fin p) ℝ)) X i j =
      -((p : ℝ) * Real.log s) - (2 * s)⁻¹ * ‖X i - X j‖ ^ 2 := by
  have hlin : ∀ v : EuclideanSpace ℝ (Fin p),
      (s⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin v = s⁻¹ • v := fun v ↦ by ext r; simp
  rw [laSimMatrix_apply, Matrix.det_smul, Matrix.det_one, mul_one, Real.log_pow, Fintype.card_fin]
  simp only [mahalanobisInner_apply, smul_one_inv_ec hs.ne', hlin, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_sub_sq_real]
  field_simp [hs.ne']; ring

/-- Ideal offset coordinate `R₀` zeroing `⟪A₁ - A₀, Z₀^*⟫` at the vertex `ω 1 0 = R₀`. -/
@[expose] def mainR0 (p m₀ : ℕ) (M : ℝ) : ℝ :=
  √((m₀ : ℝ) ^ 2 * (p : ℝ) * Real.log M / ((1 - M⁻¹) * ((m₀ : ℝ) - 1)))

/-- Tiny perturbation box half-width coefficient `c_w` on `(G₀ × Fin p) \ {(1, 0)}`. -/
def mainCw (p m₀ : ℕ) : ℝ := (4 * (m₀ : ℝ) ^ 2 * (p : ℝ))⁻¹

/-- Definitional unfolding of `mainCw`. -/
lemma mainCw_def (p m₀ : ℕ) : mainCw p m₀ = (4 * (m₀ : ℝ) ^ 2 * (p : ℝ))⁻¹ := by rfl

/-- Positive constant `c₀` lower-bounding `⟪A₀ - A₁, e₀v qᵀ + q e₀vᵀ⟫` on `mainRectSets`. -/
def mainC0 (p m₀ : ℕ) (M : ℝ) : ℝ :=
  (1 - M⁻¹) * ((m₀ : ℝ) - 2) / √(2 * (m₀ : ℝ)) * ((mainR0 p m₀ M) ^ 2 / 8)

/-- Definitional unfolding of `mainC0`. -/
lemma mainC0_def (p m₀ : ℕ) (M : ℝ) :
    mainC0 p m₀ M = (1 - M⁻¹) * ((m₀ : ℝ) - 2) / √(2 * (m₀ : ℝ)) * ((mainR0 p m₀ M) ^ 2 / 8) := by
      rfl

/-- Fixed perturbation constant `c_ε` so `ε = c_ε d⁻⁴` yields `c₀ √ε ≫ m₀ d² ε`. -/
@[expose] def mainCEps (p m₀ : ℕ) (M : ℝ) : ℝ :=
  min (4 * (m₀ : ℝ))⁻¹ ((mainC0 p m₀ M / (32 * (m₀ : ℝ))) ^ 2)

/-- Fixed bound `C_diag` on diagonal/qq objective terms independent of `d`. -/
def mainCDiag (p m₀ : ℕ) (M : ℝ) : ℝ :=
  5 * (m₀ : ℝ) * ((p : ℝ) * Real.log M + 2 * M * (mainR0 p m₀ M + 2 + √(p : ℝ)) ^ 2)

/-- Definitional unfolding of `mainCDiag`. -/
lemma mainCDiag_def (p m₀ : ℕ) (M : ℝ) :
    mainCDiag p m₀ M =
      5 * (m₀ : ℝ) * ((p : ℝ) * Real.log M + 2 * M * (mainR0 p m₀ M + 2 + √(p : ℝ)) ^ 2) := by rfl

/-- Product-box coordinate intervals forcing `obj(Z_pert) > obj(Z^*)` and `⟪A₁ - A₀, Z₀^*⟫ ≤ 0`,
`⟪A₀ - A₁, Z₁^*⟫ ≤ 0` deterministically. -/
def mainRectSets (p m₀ : ℕ) (M d : ℝ) : Fin (2 * m₀) → Fin p → Set ℝ := fun i r ↦
  if i.1 = 1 ∧ r.1 = 0 then
    Set.Icc (mainR0 p m₀ M - 3 * d⁻¹ ^ 4) (mainR0 p m₀ M - 2 * d⁻¹ ^ 4)
  else if i.1 < m₀ then
    Set.Icc (-mainCw p m₀ * d⁻¹ ^ 4) (mainCw p m₀ * d⁻¹ ^ 4)
  else if i.1 = m₀ ∧ r.1 = 0 then
    Set.Icc (mainR0 p m₀ M + 1) (mainR0 p m₀ M + 2)
  else Set.Icc (-1) 1

/-- Coordinate-wise unfolding of `mainRectSets`. -/
lemma mainRectSets_apply (p m₀ : ℕ) (M d : ℝ) (i : Fin (2 * m₀)) (r : Fin p) :
    mainRectSets p m₀ M d i r =
      if i.1 = 1 ∧ r.1 = 0 then
        Set.Icc (mainR0 p m₀ M - 3 * d⁻¹ ^ 4) (mainR0 p m₀ M - 2 * d⁻¹ ^ 4)
      else if i.1 < m₀ then
        Set.Icc (-mainCw p m₀ * d⁻¹ ^ 4) (mainCw p m₀ * d⁻¹ ^ 4)
      else if i.1 = m₀ ∧ r.1 = 0 then
        Set.Icc (mainR0 p m₀ M + 1) (mainR0 p m₀ M + 2)
      else Set.Icc (-1) 1 := by rfl

end MainPerturbation

end Papers.arxiv_2209_15097

end
