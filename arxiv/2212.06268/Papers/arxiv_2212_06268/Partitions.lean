module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nafy Ngom, Aladji Babacar Niang, Soumaila
   Dembele, Gane Samb Lo, "Elements of Randoms Analysis about the Gamma Generalized Hyperbolic
   Distribution Levy Stochastic Process", arXiv:2212.06268 (v1), https://arxiv.org/abs/2212.06268.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Deterministic Interval Partitions, Path Variation, and Gamma Ratio Estimates

This module develops under standard Lean axioms the deterministic real-analytic apparatus
underlying the path-variation and quadratic-variation analysis of gamma generalized hyperbolic
Lévy processes on compact intervals `[0, T]` (`T > 0`):

1. Strictly increasing finite partitions `IntervalPartition T` of `[0, T]`, step sizes, mesh
   `m(π)`, minimum step `\underline{m}(π)`, uniform and dyadic partition families, and the
   quadratic step-sum bound `∑ j, δ_j^2 ≤ m(π) * T`.
2. Partition variation `partitionVariation`, supremum total variation `totalVariationSup` and its
   identification with `eVariationOn F (Set.Icc 0 T)` and `BoundedVariationOn F (Set.Icc 0 T)`,
   quadratic variation sums `partitionQuadVar`, vanishing-mesh sequences `IsVanishingPartitionSeq`,
   asymptotic bounded variation (`HasAsymptoticBoundedVariationOnSeq`,
   `HasAsymptoticBoundedVariation`), and linear-drift invariance.
3. Binary and finite-prefix partition superposition (`IntervalPartition.sup`,
   `superposePartitions`), monotonicity of mesh and variation under refinement, and the
   right-continuous dyadic total-variation criterion `boundedVariationOn_of_rightContinuous_dyadic`.
4. Split Euler-integral bounds, log-Gamma convexity global bounds, and small-step asymptotics for
   `Γ(u + 1 / 2) / Γ(u)` and partition sums `∑ j, Γ(a * δ_j + 1 / 2) / Γ(a * δ_j)`.

## Main declarations

- `Papers.arxiv_2212_06268.IntervalPartition`, `uniformIntervalPartition`,
  `dyadicIntervalPartition`: strictly increasing partitions of `[0, T]` with `step`, `mesh`, and
  `minStep`.
- `Papers.arxiv_2212_06268.partitionVariation`, `totalVariationSup`,
  `totalVariationSup_eq_eVariationOn`, `totalVariationSup_lt_top_iff_boundedVariationOn`:
  partition variation and agreement with classical total variation on `[0, T]`.
- `Papers.arxiv_2212_06268.partitionQuadVar`, `IsVanishingPartitionSeq`,
  `HasAsymptoticBoundedVariationOnSeq`, `HasAsymptoticBoundedVariation`: quadratic variation sums,
  vanishing-mesh sequences, and asymptotic bounded variation predicates.
- `Papers.arxiv_2212_06268.IntervalPartition.sup`, `superposePartitions`,
  `superposePartitions_mesh_le`, `partitionVariation_le_superposePartitions`,
  `boundedVariationOn_of_rightContinuous_dyadic`: partition superposition and dyadic variation.
- `Papers.arxiv_2212_06268.gammaTailHalf`, `gammaTailOne`, `varLowerConst`, `varUpperConst`,
  `gammaLowerSplit`, `gammaUpperSplit`, `gamma_add_half_div_gamma_le_sqrt_pi_mul`,
  `tendsto_sum_gamma_ratio_of_vanishing`, `eventually_sum_gamma_ratio_bounds`: Euler-Gamma split
  estimates, global upper bounds, and vanishing-mesh partition-sum asymptotics.

## Source correspondence

Corresponds to Sections 2 and 3 of `arXiv:2212.06268v1`
(`2022_12_10_gmma-ghd-levy_stocchastic_process_NafyNiangSouma.tex`, lines 407–736 and 795–797),
supporting `\label{nafy_01}` and `\label{nafy_02}`:
- Finite partitions, mesh, minimum step, and squared step-size bound (lines 409–419, 437–441, 604,
  655–657, 795–797): `IntervalPartition`, `IntervalPartition.step`, `IntervalPartition.mesh`,
  `IntervalPartition.minStep`, `IntervalPartition.sum_step_sq_le_mesh_mul`.
- Total variation, asymptotic bounded variation, drift invariance, and quadratic variation sums
  (lines 411–468, 728–730): `partitionVariation`, `totalVariationSup`,
  `totalVariationSup_eq_eVariationOn`, `partitionQuadVar`, `IsVanishingPartitionSeq`,
  `HasAsymptoticBoundedVariationOnSeq`, `HasAsymptoticBoundedVariation`,
  `hasAsymptoticBoundedVariationOnSeq_sub_mul_iff`, `hasAsymptoticBoundedVariation_sub_mul_iff`,
  `boundedVariationOn_sub_mul_iff`.
- Partition superposition (lines 683–694, `\eqref{approx1}`): `IntervalPartition.sup`,
  `superposePartitions`, `superposePartitions_mesh_le`, `partitionVariation_le_superposePartitions`,
  `boundedVariationOn_of_rightContinuous_dyadic`.
- Euler-Gamma split integrals, constants `I₁`, `I₂`, `E₁`, `E₂`, and ratio sum bounds
  (lines 503–631): `gammaTailHalf`, `gammaTailOne`, `varLowerConst`, `varUpperConst`,
  `gammaLowerSplit`, `gammaUpperSplit`, `gamma_add_half_eq_split`, `gammaLowerSplit_bounds`,
  `gammaTailHalf_le_gammaUpperSplit`, `tendsto_gammaUpperSplit_nhdsGT_zero`,
  `gamma_lower_bound_of_pos`, `gamma_upper_bound_split_of_pos`, `tendsto_gammaZeroTail_nhdsGT_zero`,
  `varLowerConst_lt_sqrt_pi`, `sqrt_pi_lt_varUpperConst`, `gamma_add_half_div_gamma_le_sqrt_pi_mul`,
  `tendsto_gamma_add_half_div_gamma_div_nhdsGT_zero`, `tendsto_sum_gamma_ratio_of_vanishing`,
  `eventually_sum_gamma_ratio_bounds`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2212_06268

/-! ### 1. Finite partitions of `[0, T]`, step sizes, mesh, and minimum step -/

/-- A finite strictly increasing partition `0 = t₀ < t₁ < ⋯ < t_k = T` of `[0, T]` with `k ≥ 1`. -/
structure IntervalPartition (T : ℝ) where
  /-- Number `k ≥ 1` of subintervals in the partition. -/
  len : ℕ
  /-- Positivity of the number of subintervals. -/
  len_pos : 0 < len
  /-- Partition grid points `t₀, t₁, …, t_k`. -/
  pts : Fin (len + 1) → ℝ
  /-- Strict monotonicity `t₀ < t₁ < ⋯ < t_k` of the grid points. -/
  strictMono : StrictMono pts
  /-- Left endpoint condition `t₀ = 0`. -/
  zero_eq : pts 0 = 0
  /-- Right endpoint condition `t_k = T`. -/
  last_eq : pts (Fin.last len) = T

namespace IntervalPartition

/-- Extensionality for `IntervalPartition T` from equal lengths and matching grid points. -/
@[ext (iff := false)]
theorem ext {T : ℝ} {π₁ π₂ : IntervalPartition T} (hlen : π₁.len = π₂.len)
    (hpts : ∀ i : Fin (π₁.len + 1), π₁.pts i = π₂.pts (i.cast (congrArg (· + 1) hlen))) :
    π₁ = π₂ := by
  cases π₁; cases π₂; simp only at hlen hpts; subst hlen; congr; funext i; exact hpts i

/-- Every `IntervalPartition T` forces `0 < T` since `0 = t₀ < t_k = T` with `k ≥ 1`. -/
theorem pos_T {T : ℝ} (π : IntervalPartition T) : 0 < T := by
  have h := π.strictMono (Fin.lt_def.mpr π.len_pos : (0 : Fin (π.len + 1)) < Fin.last π.len)
  rwa [π.zero_eq, π.last_eq] at h

/-- Monotonicity of the partition grid points. -/
theorem monotone {T : ℝ} (π : IntervalPartition T) : Monotone π.pts := π.strictMono.monotone
/-- Every grid point of `π` is nonnegative. -/
theorem pts_nonneg {T : ℝ} (π : IntervalPartition T) (i : Fin (π.len + 1)) : 0 ≤ π.pts i :=
  π.zero_eq ▸ π.monotone (Fin.zero_le i)
/-- Every grid point of `π` is at most `T`. -/
theorem pts_le_T {T : ℝ} (π : IntervalPartition T) (i : Fin (π.len + 1)) : π.pts i ≤ T :=
  (π.monotone (Fin.le_last i)).trans_eq π.last_eq
/-- Every grid point of `π` belongs to `Set.Icc 0 T`. -/
theorem pts_mem_Icc {T : ℝ} (π : IntervalPartition T) (i : Fin (π.len + 1)) :
    π.pts i ∈ Set.Icc 0 T := ⟨π.pts_nonneg i, π.pts_le_T i⟩
/-- Length of the `j`-th subinterval `δ_j = t_{j+1} - t_j` of `π`. -/
def step {T : ℝ} (π : IntervalPartition T) (j : Fin π.len) : ℝ :=
  π.pts j.succ - π.pts j.castSucc
/-- Explicit unfolding of `IntervalPartition.step`. -/
theorem step_def {T : ℝ} (π : IntervalPartition T) (j : Fin π.len) :
    π.step j = π.pts j.succ - π.pts j.castSucc := by rfl
/-- Every subinterval step size of `π` is strictly positive. -/
theorem step_pos {T : ℝ} (π : IntervalPartition T) (j : Fin π.len) : 0 < π.step j :=
  sub_pos.mpr (π.strictMono j.castSucc_lt_succ)
/-- Every subinterval step size of `π` is nonnegative. -/
theorem step_nonneg {T : ℝ} (π : IntervalPartition T) (j : Fin π.len) : 0 ≤ π.step j :=
  (π.step_pos j).le

/-- Telescoping sum of subinterval step sizes: `∑ j, δ_j = T`. -/
@[simp, grind =]
theorem sum_step {T : ℝ} (π : IntervalPartition T) : ∑ j : Fin π.len, π.step j = T := by
  let g : ℕ → ℝ := fun k ↦ if h : k ≤ π.len then π.pts ⟨k, Nat.lt_succ_of_le h⟩ else 0
  have hcongr : ∑ j : Fin π.len, π.step j = ∑ j : Fin π.len, (g (j.val + 1) - g j.val) :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hj1 : j.val + 1 ≤ π.len := j.isLt
      have hj0 : j.val ≤ π.len := j.isLt.le
      simp only [step, g, hj1, hj0, dite_true]; rfl
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) - g k) π.len,
    Finset.sum_range_sub g π.len]
  have hlast : g π.len = T := by simp only [g, le_rfl, dite_true]; exact π.last_eq
  have hzero : g 0 = 0 := by simp only [g, Nat.zero_le, dite_true]; exact π.zero_eq
  rw [hlast, hzero, sub_zero]

/-- Mesh `m(π) = max_{0 ≤ j < len} δ_j` of an `IntervalPartition T`. -/
noncomputable def mesh {T : ℝ} (π : IntervalPartition T) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp π.len_pos)) π.step
/-- Explicit unfolding of `IntervalPartition.mesh`. -/
theorem mesh_def {T : ℝ} (π : IntervalPartition T) :
    π.mesh =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp π.len_pos)) π.step :=
  by rfl
/-- Minimum step size `\underline{m}(π) = min_{0 ≤ j < len} δ_j` of an `IntervalPartition T`. -/
noncomputable def minStep {T : ℝ} (π : IntervalPartition T) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp π.len_pos)) π.step
/-- Explicit unfolding of `IntervalPartition.minStep`. -/
theorem minStep_def {T : ℝ} (π : IntervalPartition T) :
    π.minStep =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp π.len_pos)) π.step :=
  by rfl
/-- Strict positivity of the minimum step size `\underline{m}(π) > 0`. -/
theorem minStep_pos {T : ℝ} (π : IntervalPartition T) : 0 < π.minStep := by
  rw [minStep_def, Finset.lt_inf'_iff]; exact fun j _ ↦ π.step_pos j
/-- The minimum step size bounds every individual step from below. -/
theorem minStep_le_step {T : ℝ} (π : IntervalPartition T) (j : Fin π.len) :
    π.minStep ≤ π.step j := Finset.inf'_le _ (Finset.mem_univ j)
/-- The mesh bounds every individual step from above. -/
theorem step_le_mesh {T : ℝ} (π : IntervalPartition T) (j : Fin π.len) :
    π.step j ≤ π.mesh := Finset.le_sup' _ (Finset.mem_univ j)
/-- Upper-bound characterization of `π.mesh`. -/
theorem mesh_le_iff {T C : ℝ} (π : IntervalPartition T) :
    π.mesh ≤ C ↔ ∀ j : Fin π.len, π.step j ≤ C := by rw [mesh_def, Finset.sup'_le_iff]; simp
/-- Lower-bound characterization of `π.minStep`. -/
theorem le_minStep_iff {T C : ℝ} (π : IntervalPartition T) :
    C ≤ π.minStep ↔ ∀ j : Fin π.len, C ≤ π.step j := by rw [minStep_def, Finset.le_inf'_iff]; simp
/-- The minimum step size is at most the mesh. -/
theorem minStep_le_mesh {T : ℝ} (π : IntervalPartition T) : π.minStep ≤ π.mesh :=
  (π.minStep_le_step ⟨0, π.len_pos⟩).trans (π.step_le_mesh ⟨0, π.len_pos⟩)
/-- Strict positivity of the mesh `m(π) > 0`. -/
theorem mesh_pos {T : ℝ} (π : IntervalPartition T) : 0 < π.mesh :=
  π.minStep_pos.trans_le π.minStep_le_mesh
/-- Nonnegativity of the mesh `0 ≤ m(π)`. -/
theorem mesh_nonneg {T : ℝ} (π : IntervalPartition T) : 0 ≤ π.mesh := π.mesh_pos.le
/-- Total interval length bound `T ≤ len * m(π)`. -/
theorem T_le_len_mul_mesh {T : ℝ} (π : IntervalPartition T) : T ≤ (π.len : ℝ) * π.mesh := by
  calc
    T = ∑ j : Fin π.len, π.step j := π.sum_step.symm
    _ ≤ ∑ _j : Fin π.len, π.mesh := Finset.sum_le_sum fun j _ ↦ π.step_le_mesh j
    _ = (π.len : ℝ) * π.mesh := by simp
/-- Quadratic step-sum estimate `∑ j, δ_j^2 ≤ m(π) * T`. -/
theorem sum_step_sq_le_mesh_mul {T : ℝ} (π : IntervalPartition T) :
    ∑ j : Fin π.len, (π.step j) ^ 2 ≤ π.mesh * T := by
  calc
    ∑ j : Fin π.len, (π.step j) ^ 2 = ∑ j : Fin π.len, π.step j * π.step j :=
      Finset.sum_congr rfl fun j _ ↦ sq (π.step j)
    _ ≤ ∑ j : Fin π.len, π.mesh * π.step j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (π.step_le_mesh j) (π.step_nonneg j)
    _ = π.mesh * ∑ j : Fin π.len, π.step j := (Finset.mul_sum _ _ _).symm
    _ = π.mesh * T := by rw [π.sum_step]

end IntervalPartition

/-- The uniform partition of `[0, T]` (`T > 0`) into `n + 1` subintervals of length `T / (n + 1)`.
-/
@[expose]
noncomputable def uniformIntervalPartition {T : ℝ} (hT : 0 < T) (n : ℕ) : IntervalPartition T where
  len := n + 1
  len_pos := Nat.succ_pos n
  pts i := (i : ℝ) * T / (n + 1)
  strictMono _ _ hij :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hT) (by positivity)
  zero_eq := by simp
  last_eq := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]; exact mul_div_cancel_left₀ T hn

/-- Number of subintervals of `uniformIntervalPartition hT n`. -/
@[simp, grind =]
theorem uniformIntervalPartition_len {T : ℝ} (hT : 0 < T) (n : ℕ) :
    (uniformIntervalPartition hT n).len = n + 1 := by rfl
/-- Grid points of `uniformIntervalPartition hT n`. -/
@[simp, grind =]
theorem uniformIntervalPartition_pts {T : ℝ} (hT : 0 < T) (n : ℕ)
    (i : Fin ((uniformIntervalPartition hT n).len + 1)) :
    (uniformIntervalPartition hT n).pts i = (i : ℝ) * T / (n + 1) := by rfl
/-- Constant step size of `uniformIntervalPartition hT n`. -/
@[simp, grind =]
theorem uniformIntervalPartition_step {T : ℝ} (hT : 0 < T) (n : ℕ)
    (j : Fin (uniformIntervalPartition hT n).len) :
    (uniformIntervalPartition hT n).step j = T / (n + 1) := by
  rw [IntervalPartition.step_def]
  simp only [uniformIntervalPartition_pts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  ring
/-- Mesh of `uniformIntervalPartition hT n`. -/
@[simp, grind =]
theorem uniformIntervalPartition_mesh {T : ℝ} (hT : 0 < T) (n : ℕ) :
    (uniformIntervalPartition hT n).mesh = T / (n + 1) := by
  apply le_antisymm
  · rw [IntervalPartition.mesh_le_iff]; exact fun j ↦ (uniformIntervalPartition_step hT n j).le
  · simpa only [uniformIntervalPartition_step] using
      (uniformIntervalPartition hT n).step_le_mesh ⟨0, Nat.succ_pos n⟩

/-- The `m`-th dyadic partition of `[0, T]` (`T > 0`) into `2 ^ m` subintervals of length `T / 2^m`.
-/
@[expose]
noncomputable def dyadicIntervalPartition {T : ℝ} (hT : 0 < T) (m : ℕ) : IntervalPartition T where
  len := 2 ^ m
  len_pos := pow_pos Nat.zero_lt_two m
  pts i := (i : ℝ) * T / (2 : ℝ) ^ m
  strictMono _ _ hij :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hT) (by positivity)
  zero_eq := by simp
  last_eq := by
    have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
    simp only [Fin.val_last, Nat.cast_pow, Nat.cast_ofNat]; exact mul_div_cancel_left₀ T hm
/-- Number of subintervals of `dyadicIntervalPartition hT m`. -/
@[simp, grind =]
theorem dyadicIntervalPartition_len {T : ℝ} (hT : 0 < T) (m : ℕ) :
    (dyadicIntervalPartition hT m).len = 2 ^ m := by rfl
/-- Grid points of `dyadicIntervalPartition hT m`. -/
@[simp, grind =]
theorem dyadicIntervalPartition_pts {T : ℝ} (hT : 0 < T) (m : ℕ)
    (i : Fin ((dyadicIntervalPartition hT m).len + 1)) :
    (dyadicIntervalPartition hT m).pts i = (i : ℝ) * T / (2 : ℝ) ^ m := by rfl
/-- Constant step size of `dyadicIntervalPartition hT m`. -/
@[simp, grind =]
theorem dyadicIntervalPartition_step {T : ℝ} (hT : 0 < T) (m : ℕ)
    (j : Fin (dyadicIntervalPartition hT m).len) :
    (dyadicIntervalPartition hT m).step j = T / (2 : ℝ) ^ m := by
  rw [IntervalPartition.step_def]
  simp only [dyadicIntervalPartition_pts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  ring
/-- Mesh of `dyadicIntervalPartition hT m`. -/
@[simp, grind =]
theorem dyadicIntervalPartition_mesh {T : ℝ} (hT : 0 < T) (m : ℕ) :
    (dyadicIntervalPartition hT m).mesh = T / (2 : ℝ) ^ m := by
  apply le_antisymm
  · rw [IntervalPartition.mesh_le_iff]; exact fun j ↦ (dyadicIntervalPartition_step hT m j).le
  · simpa only [dyadicIntervalPartition_step] using
      (dyadicIntervalPartition hT m).step_le_mesh ⟨0, pow_pos Nat.zero_lt_two m⟩

/-! ### 2. Partition variation, classical total variation, quadratic variation, and ABV -/

/-- Variation `V_T(π) = ∑ j, |F(t_{j+1}) - F(t_j)|` of `F : ℝ → ℝ` along `π : IntervalPartition T`.
-/
noncomputable def partitionVariation (F : ℝ → ℝ) {T : ℝ} (π : IntervalPartition T) : ℝ :=
  ∑ j : Fin π.len, |F (π.pts j.succ) - F (π.pts j.castSucc)|
/-- Explicit unfolding of `partitionVariation`. -/
theorem partitionVariation_def (F : ℝ → ℝ) {T : ℝ} (π : IntervalPartition T) :
    partitionVariation F π = ∑ j : Fin π.len, |F (π.pts j.succ) - F (π.pts j.castSucc)| := by rfl
/-- Nonnegativity of `partitionVariation`. -/
theorem partitionVariation_nonneg (F : ℝ → ℝ) {T : ℝ} (π : IntervalPartition T) :
    0 ≤ partitionVariation F π := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- The partition variation of a constant function is zero. -/
@[simp]
theorem partitionVariation_const (c : ℝ) {T : ℝ} (π : IntervalPartition T) :
    partitionVariation (fun _ ↦ c) π = 0 := by simp [partitionVariation_def]
/-- Symmetry of `partitionVariation` under negation. -/
@[simp]
theorem partitionVariation_neg (F : ℝ → ℝ) {T : ℝ} (π : IntervalPartition T) :
    partitionVariation (fun t ↦ -F t) π = partitionVariation F π := by
  simp only [partitionVariation_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← neg_sub, abs_neg, neg_sub_neg]

/-- Triangle-inequality subadditivity of `partitionVariation` under pointwise addition. -/
theorem partitionVariation_add_le (F G : ℝ → ℝ) {T : ℝ} (π : IntervalPartition T) :
    partitionVariation (fun t ↦ F t + G t) π ≤ partitionVariation F π + partitionVariation G π := by
  simp only [partitionVariation_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have heq : (F (π.pts j.succ) + G (π.pts j.succ)) - (F (π.pts j.castSucc) + G (π.pts j.castSucc)) =
      (F (π.pts j.succ) - F (π.pts j.castSucc)) + (G (π.pts j.succ) - G (π.pts j.castSucc)) := by
    ring
  rw [heq]; exact abs_add_le _ _

/-- Triangle-inequality subadditivity of `partitionVariation` under pointwise subtraction. -/
theorem partitionVariation_sub_le (F G : ℝ → ℝ) {T : ℝ} (π : IntervalPartition T) :
    partitionVariation (fun t ↦ F t - G t) π ≤ partitionVariation F π + partitionVariation G π := by
  simpa only [sub_eq_add_neg, partitionVariation_neg] using
    partitionVariation_add_le F (fun t ↦ -G t) π

/-- Reverse triangle inequality for `partitionVariation`. -/
theorem abs_partitionVariation_sub_le (F G : ℝ → ℝ) {T : ℝ} (π : IntervalPartition T) :
    |partitionVariation F π - partitionVariation G π| ≤
      partitionVariation (fun t ↦ F t - G t) π := by
  rw [abs_sub_le_iff]; constructor
  · have h := partitionVariation_add_le (fun t ↦ F t - G t) G π
    have heq : (fun t ↦ F t - G t + G t) = F := funext fun t ↦ sub_add_cancel (F t) (G t)
    rw [heq] at h; linarith
  · have h := partitionVariation_add_le (fun t ↦ G t - F t) F π
    have heq : (fun t ↦ G t - F t + F t) = G := funext fun t ↦ sub_add_cancel (G t) (F t)
    have hneg : partitionVariation (fun t ↦ G t - F t) π =
        partitionVariation (fun t ↦ F t - G t) π := by
      rw [← partitionVariation_neg]; congr 1; ext t; ring
    rw [heq, hneg] at h; linarith

/-- Partition variation of a linear drift `t ↦ c * t` equals `|c| * T`. -/
@[simp]
theorem partitionVariation_mul_id (c : ℝ) {T : ℝ} (π : IntervalPartition T) :
    partitionVariation (fun t ↦ c * t) π = |c| * T := by
  calc
    partitionVariation (fun t ↦ c * t) π = ∑ j : Fin π.len, |c * π.step j| := by
      simp only [partitionVariation_def, IntervalPartition.step_def]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub]
    _ = ∑ j : Fin π.len, |c| * π.step j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_pos (π.step_pos j)]
    _ = |c| * ∑ j : Fin π.len, π.step j := (Finset.mul_sum _ _ _).symm
    _ = |c| * T := by rw [π.sum_step]

/-- Exact identification of `ENNReal.ofReal (partitionVariation F π)` with `eVariationOn` on the
grid range `Set.range π.pts`. -/
theorem eVariationOn_range_pts_eq (F : ℝ → ℝ) {T : ℝ} (π : IntervalPartition T) :
    eVariationOn F (Set.range π.pts) = ENNReal.ofReal (partitionVariation F π) := by
  let u : ℕ → ℝ := fun n ↦ π.pts ⟨min n π.len, Nat.lt_succ_of_le (Nat.min_le_right n π.len)⟩
  have hu : Monotone u := fun a b hab ↦ π.monotone (Fin.mk_le_mk.mpr (by omega))
  have hrange : Set.range π.pts = u '' Set.Iic π.len := by
    ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_Iic, u]; constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, Nat.le_of_lt_succ i.isLt,
        congrArg π.pts (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)))⟩
    · rintro ⟨n, _, rfl⟩
      exact ⟨⟨min n π.len, Nat.lt_succ_of_le (Nat.min_le_right n π.len)⟩, rfl⟩
  rw [hrange, eVariationOn.image_range_of_monotone F hu π.len, partitionVariation_def,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
    ← Fin.sum_univ_eq_sum_range (fun i ↦ edist (F (u i)) (F (u (i + 1)))) π.len]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hu0 : u j.val = π.pts j.castSucc :=
    congrArg π.pts (Fin.ext (Nat.min_eq_left j.isLt.le))
  have hu1 : u (j.val + 1) = π.pts j.succ :=
    congrArg π.pts (Fin.ext (Nat.min_eq_left j.isLt))
  rw [edist_comm, edist_dist, Real.dist_eq, hu1, hu0]

private noncomputable def mkOfFinset {T : ℝ} (hT : 0 < T) (S : Finset ℝ) (h0 : 0 ∈ S)
    (hT_mem : T ∈ S) (hsub : ∀ x ∈ S, x ∈ Set.Icc 0 T) : IntervalPartition T := by
  have hpair : ({0, T} : Finset ℝ) ⊆ S := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h0
    · exact Finset.mem_singleton.mp hx ▸ hT_mem
  have hcard2 : 2 ≤ S.card := Finset.card_pair hT.ne ▸ Finset.card_le_card hpair
  refine ⟨S.card - 1, by omega, S.orderEmbOfFin (by omega),
    (S.orderEmbOfFin (by omega)).strictMono, ?_, ?_⟩
  · have hz : 0 < S.card - 1 + 1 := by omega
    change S.orderEmbOfFin (by omega) ⟨0, hz⟩ = 0
    rw [Finset.orderEmbOfFin_zero (by omega) hz]
    exact le_antisymm (S.min'_le 0 h0) (Finset.le_min' S _ _ fun y hy ↦ (hsub y hy).1)
  · have hz : 0 < S.card - 1 + 1 := by omega
    have hlast : (Fin.last (S.card - 1) : Fin (S.card - 1 + 1)) =
        ⟨S.card - 1 + 1 - 1, Nat.sub_lt hz Nat.zero_lt_one⟩ := by ext; simp
    rw [hlast, Finset.orderEmbOfFin_last (by omega) hz]
    exact le_antisymm (Finset.max'_le S _ _ fun y hy ↦ (hsub y hy).2) (S.le_max' T hT_mem)

private lemma range_pts_mkOfFinset {T : ℝ} (hT : 0 < T) (S : Finset ℝ) (h0 : 0 ∈ S)
    (hT_mem : T ∈ S) (hsub : ∀ x ∈ S, x ∈ Set.Icc 0 T) :
    Set.range (mkOfFinset hT S h0 hT_mem hsub).pts = (S : Set ℝ) := by simp [mkOfFinset]

/-- Total variation `V_T = ⨆ π : IntervalPartition T, V_T(π)` over finite partitions of `[0, T]`. -/
noncomputable def totalVariationSup (F : ℝ → ℝ) (T : ℝ) : ℝ≥0∞ :=
  ⨆ π : IntervalPartition T, ENNReal.ofReal (partitionVariation F π)
/-- Explicit unfolding of `totalVariationSup`. -/
theorem totalVariationSup_def (F : ℝ → ℝ) (T : ℝ) :
    totalVariationSup F T = ⨆ π : IntervalPartition T, ENNReal.ofReal (partitionVariation F π) :=
  by rfl
/-- Every partition variation is bounded above by `eVariationOn F (Set.Icc 0 T)`. -/
theorem ofReal_partitionVariation_le_eVariationOn (F : ℝ → ℝ) {T : ℝ} (π : IntervalPartition T) :
    ENNReal.ofReal (partitionVariation F π) ≤ eVariationOn F (Set.Icc 0 T) := by
  rw [← eVariationOn_range_pts_eq]
  exact eVariationOn.mono F (Set.range_subset_iff.mpr π.pts_mem_Icc)

/-- For `0 < T`, `totalVariationSup F T` coincides with `eVariationOn F (Set.Icc 0 T)`. -/
theorem totalVariationSup_eq_eVariationOn (F : ℝ → ℝ) {T : ℝ} (hT : 0 < T) :
    totalVariationSup F T = eVariationOn F (Set.Icc 0 T) := by
  rw [totalVariationSup_def]
  apply le_antisymm (iSup_le fun π ↦ ofReal_partitionVariation_le_eVariationOn F π)
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  classical
  let S : Finset ℝ := insert 0 (insert T ((Finset.range (n + 1)).image u))
  have hsub : ∀ x ∈ S, x ∈ Set.Icc 0 T := fun x hx ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with rfl | rfl | ⟨i, _, rfl⟩
    exacts [⟨le_rfl, hT.le⟩, ⟨hT.le, le_rfl⟩, hus i]
  let π := mkOfFinset hT S (Finset.mem_insert_self 0 _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self T _)) hsub
  have hu_mem : ∀ i ≤ n, u i ∈ Set.range π.pts := fun i hi ↦ by
    rw [range_pts_mkOfFinset, Finset.mem_coe]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩))
  calc
    (∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i))) ≤
        eVariationOn F (Set.range π.pts) :=
      eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _) hu_mem
    _ = ENNReal.ofReal (partitionVariation F π) := eVariationOn_range_pts_eq F π
    _ ≤ ⨆ π' : IntervalPartition T, ENNReal.ofReal (partitionVariation F π') :=
      le_iSup (fun π' : IntervalPartition T ↦ ENNReal.ofReal (partitionVariation F π')) π
/-- For `0 < T`, `totalVariationSup F T < ⊤` is equivalent to `BoundedVariationOn F (Set.Icc 0 T)`.
-/
theorem totalVariationSup_lt_top_iff_boundedVariationOn (F : ℝ → ℝ) {T : ℝ} (hT : 0 < T) :
    totalVariationSup F T < ⊤ ↔ BoundedVariationOn F (Set.Icc 0 T) := by
  rw [totalVariationSup_eq_eVariationOn F hT, BoundedVariationOn, lt_top_iff_ne_top]

/-- Quadratic variation sum `V_Q(T, π) = ∑ j, (F(t_{j+1}) - F(t_j))^2` along `π`. -/
noncomputable def partitionQuadVar (F : ℝ → ℝ) {T : ℝ} (π : IntervalPartition T) : ℝ :=
  ∑ j : Fin π.len, (F (π.pts j.succ) - F (π.pts j.castSucc)) ^ 2
/-- Explicit unfolding of `partitionQuadVar`. -/
theorem partitionQuadVar_def (F : ℝ → ℝ) {T : ℝ} (π : IntervalPartition T) :
    partitionQuadVar F π = ∑ j : Fin π.len, (F (π.pts j.succ) - F (π.pts j.castSucc)) ^ 2 := by rfl
/-- Nonnegativity of `partitionQuadVar`. -/
theorem partitionQuadVar_nonneg (F : ℝ → ℝ) {T : ℝ} (π : IntervalPartition T) :
    0 ≤ partitionQuadVar F π := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- The quadratic variation sum of a constant function is zero. -/
@[simp]
theorem partitionQuadVar_const (c : ℝ) {T : ℝ} (π : IntervalPartition T) :
    partitionQuadVar (fun _ ↦ c) π = 0 := by simp [partitionQuadVar_def]
/-- Bound on quadratic variation sum by maximum absolute increment times `partitionVariation`:
`V_Q(T, π) ≤ (max_j |F(t_{j+1}) - F(t_j)|) * V_T(π)`. -/
theorem partitionQuadVar_le_max_step_mul_partitionVariation (F : ℝ → ℝ) {T : ℝ}
    (π : IntervalPartition T) :
    partitionQuadVar F π ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp π.len_pos))
        (fun j : Fin π.len ↦ |F (π.pts j.succ) - F (π.pts j.castSucc)|) *
        partitionVariation F π := by
  let hne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp π.len_pos)
  let g : Fin π.len → ℝ := fun j ↦ |F (π.pts j.succ) - F (π.pts j.castSucc)|
  let M := Finset.univ.sup' hne g
  calc
    partitionQuadVar F π = ∑ j : Fin π.len, g j * g j := by
      simp only [partitionQuadVar_def, g]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← sq_abs, sq]
    _ ≤ ∑ j : Fin π.len, M * g j := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (Finset.le_sup' g (Finset.mem_univ j)) (abs_nonneg _)
    _ = M * partitionVariation F π := by rw [← Finset.mul_sum, partitionVariation_def]

/-- Predicate that `π : ℕ → IntervalPartition T` has length tending to `+∞` and mesh tending to `0`.
-/
def IsVanishingPartitionSeq {T : ℝ} (π : ℕ → IntervalPartition T) : Prop :=
  Tendsto (fun k ↦ ((π k).len : ℝ)) atTop atTop ∧ Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)
/-- Explicit unfolding of `IsVanishingPartitionSeq`. -/
@[simp, grind =]
theorem isVanishingPartitionSeq_iff {T : ℝ} {π : ℕ → IntervalPartition T} :
    IsVanishingPartitionSeq π ↔
      Tendsto (fun k ↦ ((π k).len : ℝ)) atTop atTop ∧ Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0) :=
  by rfl
/-- If `0 < T` and `(π k).mesh → 0`, then `IsVanishingPartitionSeq π` holds automatically. -/
theorem isVanishingPartitionSeq_of_tendsto_mesh_zero {T : ℝ} (hT : 0 < T)
    {π : ℕ → IntervalPartition T} (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    IsVanishingPartitionSeq π := by
  refine ⟨?_, hmesh⟩
  have hgt : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmesh
      (Eventually.of_forall fun k ↦ (π k).mesh_pos)
  refine tendsto_atTop_mono (fun k ↦ ?_)
    (Tendsto.const_mul_atTop hT (tendsto_inv_nhdsGT_zero.comp hgt))
  dsimp only [Function.comp_apply]
  rw [← div_eq_mul_inv, div_le_iff₀ (π k).mesh_pos]; exact (π k).T_le_len_mul_mesh
/-- The uniform partition family `uniformIntervalPartition hT` is a vanishing-mesh sequence. -/
theorem isVanishingPartitionSeq_uniformIntervalPartition {T : ℝ} (hT : 0 < T) :
    IsVanishingPartitionSeq (uniformIntervalPartition hT) := by
  refine isVanishingPartitionSeq_of_tendsto_mesh_zero hT ?_
  simp_rw [uniformIntervalPartition_mesh, div_eq_mul_one_div T]
  have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.mul h0
/-- The dyadic partition family `dyadicIntervalPartition hT` is a vanishing-mesh sequence. -/
theorem isVanishingPartitionSeq_dyadicIntervalPartition {T : ℝ} (hT : 0 < T) :
    IsVanishingPartitionSeq (dyadicIntervalPartition hT) := by
  refine isVanishingPartitionSeq_of_tendsto_mesh_zero hT ?_
  simp_rw [dyadicIntervalPartition_mesh, div_eq_mul_inv, ← inv_pow]
  simpa using tendsto_const_nhds.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num))

/-- Asymptotic bounded variation of `F` along a partition sequence `π`: `∃ M > 0`,
`limsup_{k → ∞} V_T(π_k) < M` in `ℝ≥0∞`. -/
def HasAsymptoticBoundedVariationOnSeq (F : ℝ → ℝ) {T : ℝ} (π : ℕ → IntervalPartition T) : Prop :=
  ∃ M : ℝ, 0 < M ∧
    limsup (fun k ↦ ENNReal.ofReal (partitionVariation F (π k))) atTop < ENNReal.ofReal M
/-- Explicit unfolding of `HasAsymptoticBoundedVariationOnSeq`. -/
theorem hasAsymptoticBoundedVariationOnSeq_def (F : ℝ → ℝ) {T : ℝ}
    (π : ℕ → IntervalPartition T) :
    HasAsymptoticBoundedVariationOnSeq F π ↔
      ∃ M : ℝ, 0 < M ∧
        limsup (fun k ↦ ENNReal.ofReal (partitionVariation F (π k))) atTop < ENNReal.ofReal M :=
  by rfl
/-- Characterization of `HasAsymptoticBoundedVariationOnSeq` by `∃ B, ∀ k, V_T(π_k) ≤ B`. -/
theorem hasAsymptoticBoundedVariationOnSeq_iff_exists_forall_le (F : ℝ → ℝ) {T : ℝ}
    (π : ℕ → IntervalPartition T) :
    HasAsymptoticBoundedVariationOnSeq F π ↔ ∃ B : ℝ, ∀ k, partitionVariation F (π k) ≤ B := by
  rw [hasAsymptoticBoundedVariationOnSeq_def]; constructor
  · rintro ⟨M, hM, hlim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlim)
    refine ⟨M + ∑ j ∈ Finset.range N, partitionVariation F (π j), fun k ↦ ?_⟩
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N, partitionVariation F (π j) :=
      Finset.sum_nonneg fun j _ ↦ partitionVariation_nonneg F (π j)
    by_cases hk : k < N
    · linarith [Finset.single_le_sum (fun j _ ↦ partitionVariation_nonneg F (π j))
        (Finset.mem_range.mpr hk)]
    · linarith [((ENNReal.ofReal_lt_ofReal_iff hM).mp (hN k (Nat.le_of_not_lt hk))).le]
  · rintro ⟨B, hB⟩
    refine ⟨max B 0 + 1, by positivity, ?_⟩
    have hle : limsup (fun k ↦ ENNReal.ofReal (partitionVariation F (π k))) atTop ≤
        ENNReal.ofReal (max B 0) :=
      limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le)
        (Eventually.of_forall fun k ↦ ENNReal.ofReal_le_ofReal ((hB k).trans (le_max_left B 0)))
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
/-- Characterization of `HasAsymptoticBoundedVariationOnSeq` by `(⨆ k, V_T(π_k)) < ⊤`. -/
theorem hasAsymptoticBoundedVariationOnSeq_iff_iSup_lt_top (F : ℝ → ℝ) {T : ℝ}
    (π : ℕ → IntervalPartition T) :
    HasAsymptoticBoundedVariationOnSeq F π ↔
      (⨆ k : ℕ, ENNReal.ofReal (partitionVariation F (π k))) < ⊤ := by
  rw [hasAsymptoticBoundedVariationOnSeq_iff_exists_forall_le]; constructor
  · rintro ⟨B, hB⟩
    exact (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hB k)).trans_lt ENNReal.ofReal_lt_top
  · intro htop
    refine ⟨(⨆ k : ℕ, ENNReal.ofReal (partitionVariation F (π k))).toReal, fun k ↦ ?_⟩
    have h := ENNReal.toReal_mono htop.ne
      (le_iSup (fun j : ℕ ↦ ENNReal.ofReal (partitionVariation F (π j))) k)
    rwa [ENNReal.toReal_ofReal (partitionVariation_nonneg F (π k))] at h

/-- Uniform asymptotic bounded variation on `[0, T]` across all vanishing-mesh sequences. -/
def HasAsymptoticBoundedVariation (F : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧
    ∀ π : ℕ → IntervalPartition T, IsVanishingPartitionSeq π →
      limsup (fun k ↦ ENNReal.ofReal (partitionVariation F (π k))) atTop < ENNReal.ofReal M
/-- Explicit unfolding of `HasAsymptoticBoundedVariation`. -/
theorem hasAsymptoticBoundedVariation_def (F : ℝ → ℝ) (T : ℝ) :
    HasAsymptoticBoundedVariation F T ↔
      ∃ M : ℝ, 0 < M ∧
        ∀ π : ℕ → IntervalPartition T, IsVanishingPartitionSeq π →
          limsup (fun k ↦ ENNReal.ofReal (partitionVariation F (π k))) atTop < ENNReal.ofReal M :=
  by rfl

/-- Classical bounded variation on `[0, T]` implies uniform asymptotic bounded variation. -/
theorem BoundedVariationOn.hasAsymptoticBoundedVariation {F : ℝ → ℝ} {T : ℝ}
    (hF : BoundedVariationOn F (Set.Icc 0 T)) : HasAsymptoticBoundedVariation F T := by
  rw [hasAsymptoticBoundedVariation_def]
  let V := (eVariationOn F (Set.Icc 0 T)).toReal
  refine ⟨V + 1, by positivity, fun π _ ↦ ?_⟩
  have hle : limsup (fun k ↦ ENNReal.ofReal (partitionVariation F (π k))) atTop ≤
      ENNReal.ofReal V := by
    refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le)
      (Eventually.of_forall fun k ↦ ?_)
    rw [ENNReal.ofReal_toReal hF]; exact ofReal_partitionVariation_le_eVariationOn F (π k)
  exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))

/-- Specialization of `HasAsymptoticBoundedVariation` to any vanishing-mesh partition sequence. -/
theorem HasAsymptoticBoundedVariation.onSeq {F : ℝ → ℝ} {T : ℝ}
    (hF : HasAsymptoticBoundedVariation F T) {π : ℕ → IntervalPartition T}
    (hπ : IsVanishingPartitionSeq π) : HasAsymptoticBoundedVariationOnSeq F π := by
  rw [hasAsymptoticBoundedVariation_def] at hF
  rw [hasAsymptoticBoundedVariationOnSeq_def]
  obtain ⟨M, hM, h⟩ := hF; exact ⟨M, hM, h π hπ⟩

/-- Continuous paths on `[0, T]` with asymptotic bounded variation have vanishing quadratic
variation along the sequence. -/
theorem tendsto_partitionQuadVar_zero_of_continuousOn_abv {F : ℝ → ℝ} {T : ℝ}
    (hF : ContinuousOn F (Set.Icc 0 T)) {π : ℕ → IntervalPartition T}
    (hπ : IsVanishingPartitionSeq π) (habv : HasAsymptoticBoundedVariationOnSeq F π) :
    Tendsto (fun k ↦ partitionQuadVar F (π k)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := (hasAsymptoticBoundedVariationOnSeq_iff_exists_forall_le F π).mp habv
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hF
  let B' := max B 0 + 1
  have hB' : 0 < B' := by positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / B') (div_pos hε hB')
  filter_upwards [(tendsto_order.mp hπ.2).2 δ hδ] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (partitionQuadVar_nonneg F (π k))]
  have hmax : Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (π k).len_pos))
      (fun j : Fin (π k).len ↦ |F ((π k).pts j.succ) - F ((π k).pts j.castSucc)|) ≤ ε / B' := by
    rw [Finset.sup'_le_iff]; intro j _
    have hdist : dist ((π k).pts j.succ) ((π k).pts j.castSucc) < δ := by
      rw [Real.dist_eq, ← (π k).step_def, abs_of_pos ((π k).step_pos j)]
      exact ((π k).step_le_mesh j).trans_lt hk
    have hlt := hcont _ ((π k).pts_mem_Icc j.succ) _ ((π k).pts_mem_Icc j.castSucc) hdist
    rw [Real.dist_eq] at hlt; exact hlt.le
  have hquad := (partitionQuadVar_le_max_step_mul_partitionVariation F (π k)).trans
    (mul_le_mul_of_nonneg_right hmax (partitionVariation_nonneg F (π k)))
  have hVB : partitionVariation F (π k) < B' := by
    have := hB k; have := le_max_left B 0; linarith
  exact hquad.trans_lt ((mul_lt_mul_of_pos_left hVB (div_pos hε hB')).trans_eq
    (div_mul_cancel₀ ε hB'.ne'))

private lemma hasAsymptoticBoundedVariationOnSeq_add_mul {F : ℝ → ℝ} (μ : ℝ) {T : ℝ}
    {π : ℕ → IntervalPartition T} (h : HasAsymptoticBoundedVariationOnSeq F π) :
    HasAsymptoticBoundedVariationOnSeq (fun t ↦ F t + μ * t) π := by
  rw [hasAsymptoticBoundedVariationOnSeq_iff_exists_forall_le] at h ⊢
  obtain ⟨B, hB⟩ := h; refine ⟨B + |μ| * T, fun k ↦ ?_⟩
  have h1 := partitionVariation_add_le F (fun t ↦ μ * t) (π k)
  rw [partitionVariation_mul_id] at h1; linarith [hB k]

/-- Drift invariance of `HasAsymptoticBoundedVariationOnSeq` under subtracting `μ * t`. -/
theorem hasAsymptoticBoundedVariationOnSeq_sub_mul_iff (F : ℝ → ℝ) (μ : ℝ) {T : ℝ}
    (π : ℕ → IntervalPartition T) :
    HasAsymptoticBoundedVariationOnSeq (fun t ↦ F t - μ * t) π ↔
      HasAsymptoticBoundedVariationOnSeq F π :=
  ⟨fun h ↦ by simpa only [sub_add_cancel] using hasAsymptoticBoundedVariationOnSeq_add_mul μ h,
    fun h ↦ by
      simpa only [neg_mul, ← sub_eq_add_neg] using
        hasAsymptoticBoundedVariationOnSeq_add_mul (-μ) h⟩

private lemma hasAsymptoticBoundedVariation_add_mul {F : ℝ → ℝ} (μ : ℝ) {T : ℝ}
    (h : HasAsymptoticBoundedVariation F T) :
    HasAsymptoticBoundedVariation (fun t ↦ F t + μ * t) T := by
  rw [hasAsymptoticBoundedVariation_def] at h ⊢
  obtain ⟨M, hM, hlim⟩ := h
  refine ⟨M + |μ| * max T 0 + 1, by positivity, fun π hπ ↦ ?_⟩
  have hT : 0 < T := (π 0).pos_T
  have hle : limsup (fun k ↦ ENNReal.ofReal (partitionVariation (fun t ↦ F t + μ * t) (π k)))
      atTop ≤ ENNReal.ofReal (M + |μ| * max T 0) := by
    refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le) ?_
    filter_upwards [eventually_lt_of_limsup_lt (hlim π hπ)] with k hk
    have hkM : partitionVariation F (π k) ≤ M := ((ENNReal.ofReal_lt_ofReal_iff hM).mp hk).le
    have h1 := partitionVariation_add_le F (fun t ↦ μ * t) (π k)
    rw [partitionVariation_mul_id] at h1
    refine ENNReal.ofReal_le_ofReal ?_; rw [max_eq_left hT.le]; linarith
  exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))

/-- Drift invariance of `HasAsymptoticBoundedVariation` under subtracting `μ * t`. -/
theorem hasAsymptoticBoundedVariation_sub_mul_iff (F : ℝ → ℝ) (μ : ℝ) {T : ℝ} :
    HasAsymptoticBoundedVariation (fun t ↦ F t - μ * t) T ↔
      HasAsymptoticBoundedVariation F T :=
  ⟨fun h ↦ by simpa only [sub_add_cancel] using hasAsymptoticBoundedVariation_add_mul μ h,
    fun h ↦ by
      simpa only [neg_mul, ← sub_eq_add_neg] using hasAsymptoticBoundedVariation_add_mul (-μ) h⟩

private lemma eVariationOn_add_le_real (F G : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun t ↦ F t + G t) s ≤ eVariationOn F s + eVariationOn G s := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc
    (∑ i ∈ Finset.range n, edist (F (u (i + 1)) + G (u (i + 1))) (F (u i) + G (u i))) ≤
        ∑ i ∈ Finset.range n,
          (edist (F (u (i + 1))) (F (u i)) + edist (G (u (i + 1))) (G (u i))) :=
      Finset.sum_le_sum fun i _ ↦ by
        simp only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        have heq : (F (u (i + 1)) + G (u (i + 1))) - (F (u i) + G (u i)) =
            (F (u (i + 1)) - F (u i)) + (G (u (i + 1)) - G (u i)) := by ring
        rw [heq]; exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = (∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i))) +
          ∑ i ∈ Finset.range n, edist (G (u (i + 1))) (G (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn F s + eVariationOn G s :=
      add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

private lemma boundedVariationOn_add_mul {F : ℝ → ℝ} (μ : ℝ) (T : ℝ)
    (hF : BoundedVariationOn F (Set.Icc 0 T)) :
    BoundedVariationOn (fun t ↦ F t + μ * t) (Set.Icc 0 T) := by
  have hmul : eVariationOn (fun t : ℝ ↦ μ * t) (Set.Icc 0 T) ≤
      ENNReal.ofReal |μ| * eVariationOn id (Set.Icc 0 T) := by
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    have hsum : (∑ i ∈ Finset.range n, edist (μ * u (i + 1)) (μ * u i)) =
        ENNReal.ofReal |μ| * ∑ i ∈ Finset.range n, edist (u (i + 1)) (u i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    rw [hsum]; gcongr; exact eVariationOn.sum_le (f := id) hu hus
  have hlin : BoundedVariationOn (fun t : ℝ ↦ μ * t) (Set.Icc 0 T) :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (BoundedVariationOn.id_Icc 0 T))
      hmul
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hF, hlin⟩)
    (eVariationOn_add_le_real F (fun t ↦ μ * t) (Set.Icc 0 T))

/-- Drift invariance of classical `BoundedVariationOn` on `Set.Icc 0 T`. -/
theorem boundedVariationOn_sub_mul_iff (F : ℝ → ℝ) (μ : ℝ) (T : ℝ) :
    BoundedVariationOn (fun t ↦ F t - μ * t) (Set.Icc 0 T) ↔
      BoundedVariationOn F (Set.Icc 0 T) :=
  ⟨fun h ↦ by simpa only [sub_add_cancel] using boundedVariationOn_add_mul μ T h,
    fun h ↦ by simpa only [neg_mul, ← sub_eq_add_neg] using boundedVariationOn_add_mul (-μ) T h⟩

/-! ### 3. Partition superposition and right-continuous dyadic total variation -/

/-- If `π₂` refines `π₁` (`Set.range π₁.pts ⊆ Set.range π₂.pts`), then `π₂.mesh ≤ π₁.mesh`. -/
theorem IntervalPartition.mesh_le_of_range_subset {T : ℝ} {π₁ π₂ : IntervalPartition T}
    (hsub : Set.range π₁.pts ⊆ Set.range π₂.pts) : π₂.mesh ≤ π₁.mesh := by
  rw [IntervalPartition.mesh_le_iff]; intro r; classical
  have hcr_lt_T : π₂.pts r.castSucc < T :=
    (π₂.strictMono (r.castSucc_lt_succ.trans_le (Fin.le_last r.succ))).trans_eq π₂.last_eq
  let S := Finset.univ.filter fun k : Fin (π₁.len + 1) ↦ π₂.pts r.castSucc < π₁.pts k
  have hSne : S.Nonempty := ⟨Fin.last π₁.len,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, π₁.last_eq.symm ▸ hcr_lt_T⟩⟩
  let m := S.min' hSne
  have hm_gt : π₂.pts r.castSucc < π₁.pts m := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hm_min : ∀ k : Fin (π₁.len + 1), π₂.pts r.castSucc < π₁.pts k → m ≤ k := fun k hk ↦
    S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  have hm_ne_zero : m ≠ 0 := fun hm0 ↦
    not_lt_of_ge (π₂.pts_nonneg r.castSucc) (π₁.zero_eq ▸ hm0 ▸ hm_gt)
  obtain ⟨j, hmj⟩ := Fin.eq_succ_of_ne_zero hm_ne_zero
  rw [hmj] at hm_gt hm_min
  have hj_le : π₁.pts j.castSucc ≤ π₂.pts r.castSucc := by
    by_contra hlt; push Not at hlt
    exact not_le_of_gt j.castSucc_lt_succ (hm_min j.castSucc hlt)
  obtain ⟨q, hq⟩ := hsub ⟨j.succ, rfl⟩
  have hrsucc_le_q : r.succ ≤ q := π₂.strictMono.lt_iff_lt.mp (hq ▸ hm_gt)
  calc
    π₂.step r = π₂.pts r.succ - π₂.pts r.castSucc := π₂.step_def r
    _ ≤ π₁.pts j.succ - π₁.pts j.castSucc := sub_le_sub (hq ▸ π₂.monotone hrsucc_le_q) hj_le
    _ = π₁.step j := (π₁.step_def j).symm
    _ ≤ π₁.mesh := π₁.step_le_mesh j

/-- If `π₂` refines `π₁`, then `partitionVariation F π₁ ≤ partitionVariation F π₂`. -/
theorem partitionVariation_le_of_range_subset (F : ℝ → ℝ) {T : ℝ} {π₁ π₂ : IntervalPartition T}
    (hsub : Set.range π₁.pts ⊆ Set.range π₂.pts) :
    partitionVariation F π₁ ≤ partitionVariation F π₂ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (partitionVariation_nonneg F π₂),
    ← eVariationOn_range_pts_eq, ← eVariationOn_range_pts_eq]
  exact eVariationOn.mono F hsub

/-- Binary superposition `π₁.sup π₂` of two partitions of `[0, T]`, formed by sorting the union of
their grid point sets. -/
noncomputable def IntervalPartition.sup {T : ℝ} (π₁ π₂ : IntervalPartition T) :
    IntervalPartition T :=
  mkOfFinset π₁.pos_T (Finset.univ.image π₁.pts ∪ Finset.univ.image π₂.pts)
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, π₁.zero_eq⟩))
    (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨Fin.last π₁.len, Finset.mem_univ _, π₁.last_eq⟩))
    (fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact π₁.pts_mem_Icc i
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact π₂.pts_mem_Icc i)

/-- Grid range of `π₁.sup π₂` equals `Set.range π₁.pts ∪ Set.range π₂.pts`. -/
@[simp, grind =]
theorem IntervalPartition.range_pts_sup {T : ℝ} (π₁ π₂ : IntervalPartition T) :
    Set.range (π₁.sup π₂).pts = Set.range π₁.pts ∪ Set.range π₂.pts := by
  simp [IntervalPartition.sup, range_pts_mkOfFinset]
/-- Left mesh bound for binary partition superposition. -/
theorem IntervalPartition.sup_mesh_le_left {T : ℝ} (π₁ π₂ : IntervalPartition T) :
    (π₁.sup π₂).mesh ≤ π₁.mesh := IntervalPartition.mesh_le_of_range_subset (by simp)
/-- Right mesh bound for binary partition superposition. -/
theorem IntervalPartition.sup_mesh_le_right {T : ℝ} (π₁ π₂ : IntervalPartition T) :
    (π₁.sup π₂).mesh ≤ π₂.mesh := IntervalPartition.mesh_le_of_range_subset (by simp)
/-- Left partition-variation monotonicity for binary partition superposition. -/
theorem partitionVariation_le_sup_left (F : ℝ → ℝ) {T : ℝ} (π₁ π₂ : IntervalPartition T) :
    partitionVariation F π₁ ≤ partitionVariation F (π₁.sup π₂) :=
  partitionVariation_le_of_range_subset F (by simp)
/-- Right partition-variation monotonicity for binary partition superposition. -/
theorem partitionVariation_le_sup_right (F : ℝ → ℝ) {T : ℝ} (π₁ π₂ : IntervalPartition T) :
    partitionVariation F π₂ ≤ partitionVariation F (π₁.sup π₂) :=
  partitionVariation_le_of_range_subset F (by simp)

/-- Finite-prefix superposition `π*_q = π_0 ∨ π_1 ∨ ⋯ ∨ π_q` of `π : ℕ → IntervalPartition T`. -/
noncomputable def superposePartitions {T : ℝ} (π : ℕ → IntervalPartition T) :
    ℕ → IntervalPartition T
  | 0 => π 0
  | q + 1 => (superposePartitions π q).sup (π (q + 1))
/-- Base case `superposePartitions π 0 = π 0`. -/
@[simp, grind =]
theorem superposePartitions_zero {T : ℝ} (π : ℕ → IntervalPartition T) :
    superposePartitions π 0 = π 0 := by rfl
/-- Step equation `superposePartitions π (q + 1) = (superposePartitions π q).sup (π (q + 1))`. -/
@[simp, grind =]
theorem superposePartitions_succ {T : ℝ} (π : ℕ → IntervalPartition T) (q : ℕ) :
    superposePartitions π (q + 1) = (superposePartitions π q).sup (π (q + 1)) := by rfl

private lemma range_pts_subset_superposePartitions {T : ℝ} (π : ℕ → IntervalPartition T)
    {q k : ℕ} (hk : k ≤ q) : Set.range (π k).pts ⊆ Set.range (superposePartitions π q).pts := by
  induction q with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; exact Subset.rfl
  | succ q ih =>
    rw [superposePartitions_succ, IntervalPartition.range_pts_sup]
    rcases Nat.of_le_succ hk with hkq | rfl
    · exact (ih hkq).trans Set.subset_union_left
    · exact Set.subset_union_right
/-- Mesh dominance of finite-prefix partition superposition: for all `k ≤ q`,
`(superposePartitions π q).mesh ≤ (π k).mesh`. -/
theorem superposePartitions_mesh_le {T : ℝ} (π : ℕ → IntervalPartition T) {q k : ℕ} (hk : k ≤ q) :
    (superposePartitions π q).mesh ≤ (π k).mesh :=
  IntervalPartition.mesh_le_of_range_subset (range_pts_subset_superposePartitions π hk)
/-- Variation dominance of finite-prefix partition superposition: for all `k ≤ q`,
`partitionVariation F (π k) ≤ partitionVariation F (superposePartitions π q)`. -/
theorem partitionVariation_le_superposePartitions (F : ℝ → ℝ) {T : ℝ}
    (π : ℕ → IntervalPartition T) {q k : ℕ} (hk : k ≤ q) :
    partitionVariation F (π k) ≤ partitionVariation F (superposePartitions π q) :=
  partitionVariation_le_of_range_subset F (range_pts_subset_superposePartitions π hk)
/-- If `π` is a vanishing-mesh sequence, so is `superposePartitions π`. -/
theorem isVanishingPartitionSeq_superposePartitions {T : ℝ} {π : ℕ → IntervalPartition T}
    (hπ : IsVanishingPartitionSeq π) : IsVanishingPartitionSeq (superposePartitions π) :=
  isVanishingPartitionSeq_of_tendsto_mesh_zero (π 0).pos_T
    (squeeze_zero (fun q ↦ (superposePartitions π q).mesh_nonneg)
      (fun q ↦ superposePartitions_mesh_le π (le_refl q)) hπ.2)

/-- Exact dyadic total-variation representation for right-continuous functions on `[0, T]`. -/
theorem eVariationOn_eq_iSup_dyadicIntervalPartition {F : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hrc : ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt F (Set.Ici t) t) :
    eVariationOn F (Set.Icc 0 T) =
      ⨆ m : ℕ, ENNReal.ofReal (partitionVariation F (dyadicIntervalPartition hT m)) := by
  rw [← totalVariationSup_eq_eVariationOn F hT, totalVariationSup_def]; apply le_antisymm
  · refine iSup_le fun π ↦ ?_
    let idx : ℕ → Fin (π.len + 1) → ℕ := fun m i ↦ ⌈(2 : ℝ) ^ m * π.pts i / T⌉₊
    have hidx_le : ∀ m i, idx m i ≤ 2 ^ m := fun m i ↦ Nat.ceil_le.mpr (by
      rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ hT]
      exact mul_le_mul_of_nonneg_left (π.pts_le_T i) (by positivity))
    let s : ℕ → Fin (π.len + 1) → ℝ := fun m i ↦ (idx m i : ℝ) * T / (2 : ℝ) ^ m
    have hs_mono : ∀ m, Monotone (s m) := fun m i j hij ↦ by
      have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
      have hmul : (2 : ℝ) ^ m * π.pts i / T ≤ (2 : ℝ) ^ m * π.pts j / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (π.monotone hij) hpos2) hT.le
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_mono hmul)) hT.le) hpos2
    have hsum_le : ∀ m,
        ENNReal.ofReal (∑ j : Fin π.len, |F (s m j.succ) - F (s m j.castSucc)|) ≤
          ⨆ n : ℕ, ENNReal.ofReal (partitionVariation F (dyadicIntervalPartition hT n)) := by
      intro m
      let u : ℕ → ℝ := fun k ↦ if h : k ≤ π.len then s m ⟨k, Nat.lt_succ_of_le h⟩ else T
      have hu_mono : MonotoneOn u (Set.Iic π.len) := fun a ha b hb hab ↦ by
        simp only [Set.mem_Iic] at ha hb; simp only [u, ha, hb, dite_true]
        exact hs_mono m (Fin.mk_le_mk.mpr hab)
      have hu_mem : ∀ k ≤ π.len, u k ∈ Set.range (dyadicIntervalPartition hT m).pts :=
        fun k hk ↦ by
          simp only [u, hk, dite_true]; exact ⟨⟨idx m _, Nat.lt_succ_of_le (hidx_le m _)⟩, rfl⟩
      calc
        ENNReal.ofReal (∑ j : Fin π.len, |F (s m j.succ) - F (s m j.castSucc)|) =
            ∑ i ∈ Finset.range π.len, edist (F (u (i + 1))) (F (u i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
            ← Fin.sum_univ_eq_sum_range (fun i ↦ edist (F (u (i + 1))) (F (u i))) π.len]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj1 : j.val + 1 ≤ π.len := j.isLt
          have hj0 : j.val ≤ π.len := j.isLt.le
          simp only [u, hj1, hj0, dite_true, edist_dist, Real.dist_eq]; rfl
        _ ≤ eVariationOn F (Set.range (dyadicIntervalPartition hT m).pts) :=
          eVariationOn.sum_le_of_monotoneOn_Iic hu_mono hu_mem
        _ = ENNReal.ofReal (partitionVariation F (dyadicIntervalPartition hT m)) :=
          eVariationOn_range_pts_eq F (dyadicIntervalPartition hT m)
        _ ≤ ⨆ n : ℕ, ENNReal.ofReal (partitionVariation F (dyadicIntervalPartition hT n)) :=
          le_iSup (fun n : ℕ ↦ ENNReal.ofReal (partitionVariation F (dyadicIntervalPartition hT n)))
            m
    have hs_ge : ∀ m i, π.pts i ≤ s m i := fun m i ↦ by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil ((2 : ℝ) ^ m * π.pts i / T))
        (div_nonneg hT.le h2.le)
      calc
        π.pts i = ((2 : ℝ) ^ m * π.pts i / T) * (T / (2 : ℝ) ^ m) := by field_simp
        _ ≤ (idx m i : ℝ) * (T / (2 : ℝ) ^ m) := hmul
        _ = s m i := (mul_div_assoc (idx m i : ℝ) T ((2 : ℝ) ^ m)).symm
    have hs_le : ∀ m i, s m i ≤ π.pts i + T / (2 : ℝ) ^ m := fun m i ↦ by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rcases eq_or_lt_of_le (π.pts_nonneg i) with h0 | hpos
      · have hidx0 : idx m i = 0 := by simp [idx, ← h0]
        simp only [s, hidx0, Nat.cast_zero, zero_mul, zero_div, ← h0, zero_add]; positivity
      · have hqpos : 0 < (2 : ℝ) ^ m * π.pts i / T := by positivity
        have hmul := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hqpos.le).le
          (div_nonneg hT.le h2.le)
        calc
          s m i = (idx m i : ℝ) * (T / (2 : ℝ) ^ m) := mul_div_assoc (idx m i : ℝ) T ((2 : ℝ) ^ m)
          _ ≤ ((2 : ℝ) ^ m * π.pts i / T + 1) * (T / (2 : ℝ) ^ m) := hmul
          _ = π.pts i + T / (2 : ℝ) ^ m := by field_simp
    have hF_lim : ∀ i : Fin (π.len + 1), Tendsto (fun m ↦ F (s m i)) atTop (𝓝 (F (π.pts i))) := by
      intro i
      by_cases hi : i = Fin.last π.len
      · subst hi
        have heq : ∀ m, s m (Fin.last π.len) = π.pts (Fin.last π.len) := fun m ↦ by
          have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hidxT : idx m (Fin.last π.len) = 2 ^ m := by
            simp only [idx, π.last_eq, mul_div_cancel_right₀ _ hT.ne']
            norm_cast; exact Nat.ceil_natCast (2 ^ m)
          simp only [s, hidxT, π.last_eq, Nat.cast_pow, Nat.cast_ofNat]
          exact mul_div_cancel_left₀ T h2
        simp_rw [heq]; exact tendsto_const_nhds
      · have hilt : i < Fin.last π.len := lt_of_le_of_ne (Fin.le_last i) hi
        have hmem : π.pts i ∈ Set.Ico 0 T :=
          ⟨π.pts_nonneg i, (π.strictMono hilt).trans_eq π.last_eq⟩
        have hpow : Tendsto (fun m : ℕ ↦ π.pts i + T / (2 : ℝ) ^ m) atTop (𝓝 (π.pts i)) := by
          simpa only [add_zero, ← dyadicIntervalPartition_mesh hT] using
            tendsto_const_nhds.add (isVanishingPartitionSeq_dyadicIntervalPartition hT).2
        have hs_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
          (fun m ↦ hs_ge m i) (fun m ↦ hs_le m i)
        exact (hrc (π.pts i) hmem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
            (Eventually.of_forall fun m ↦ hs_ge m i))
    have hsum_lim :
        Tendsto (fun m ↦ ENNReal.ofReal (∑ j : Fin π.len, |F (s m j.succ) - F (s m j.castSucc)|))
          atTop (𝓝 (ENNReal.ofReal (partitionVariation F π))) := by
      rw [partitionVariation_def]
      exact ENNReal.tendsto_ofReal
        (tendsto_finsetSum _ fun j _ ↦ ((hF_lim j.succ).sub (hF_lim j.castSucc)).abs)
    exact le_of_tendsto' hsum_lim hsum_le
  · exact iSup_le fun m ↦
      le_iSup (fun π : IntervalPartition T ↦ ENNReal.ofReal (partitionVariation F π))
        (dyadicIntervalPartition hT m)

/-- Right-continuous dyadic total-variation criterion on `[0, T]`. -/
theorem boundedVariationOn_of_rightContinuous_dyadic {F : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hrc : ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt F (Set.Ici t) t)
    (hsup : (⨆ m : ℕ, ENNReal.ofReal (partitionVariation F (dyadicIntervalPartition hT m))) < ⊤) :
    BoundedVariationOn F (Set.Icc 0 T) ∧
      eVariationOn F (Set.Icc 0 T) =
        ⨆ m : ℕ, ENNReal.ofReal (partitionVariation F (dyadicIntervalPartition hT m)) := by
  have heq := eVariationOn_eq_iSup_dyadicIntervalPartition hT hrc
  exact ⟨by rw [BoundedVariationOn, heq]; exact hsup.ne, heq⟩

/-! ### 4. Euler-integral Gamma ratio bounds and vanishing-mesh limits -/

/-- Tail Euler integral `I₁ = ∫_{1}^{∞} x^{-1/2} e^{-x} dx`. -/
noncomputable def gammaTailHalf : ℝ := ∫ x in Set.Ioi (1 : ℝ), x ^ (-(1 / 2 : ℝ)) * Real.exp (-x)
/-- Explicit unfolding of `gammaTailHalf`. -/
theorem gammaTailHalf_def :
    gammaTailHalf = ∫ x in Set.Ioi (1 : ℝ), x ^ (-(1 / 2 : ℝ)) * Real.exp (-x) := by rfl
/-- Tail Euler integral `I₂ = ∫_{1}^{∞} x^{-1} e^{-x} dx`. -/
noncomputable def gammaTailOne : ℝ := ∫ x in Set.Ioi (1 : ℝ), x⁻¹ * Real.exp (-x)
/-- Explicit unfolding of `gammaTailOne`. -/
theorem gammaTailOne_def : gammaTailOne = ∫ x in Set.Ioi (1 : ℝ), x⁻¹ * Real.exp (-x) := by rfl
/-- Explicit variation lower constant `E₁ = 2 / e + I₁`. -/
noncomputable def varLowerConst : ℝ := 2 / Real.exp 1 + gammaTailHalf
/-- Explicit unfolding of `varLowerConst`. -/
theorem varLowerConst_def : varLowerConst = 2 / Real.exp 1 + gammaTailHalf := by rfl
/-- Explicit variation upper constant `E₂ = (2 + I₁) / (1 / e)`. -/
noncomputable def varUpperConst : ℝ := (2 + gammaTailHalf) / (1 / Real.exp 1)
/-- Explicit unfolding of `varUpperConst`. -/
theorem varUpperConst_def : varUpperConst = (2 + gammaTailHalf) / (1 / Real.exp 1) := by rfl
/-- Lower Euler-integral piece `b₁(u) = ∫_{0}^{1} x^{u - 1/2} e^{-x} dx`. -/
noncomputable def gammaLowerSplit (u : ℝ) : ℝ :=
  ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (u - 1 / 2) * Real.exp (-x)
/-- Explicit unfolding of `gammaLowerSplit`. -/
theorem gammaLowerSplit_def (u : ℝ) :
    gammaLowerSplit u = ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (u - 1 / 2) * Real.exp (-x) := by rfl
/-- Upper Euler-integral piece `b₂(u) = ∫_{1}^{∞} x^{u - 1/2} e^{-x} dx`. -/
noncomputable def gammaUpperSplit (u : ℝ) : ℝ :=
  ∫ x in Set.Ioi (1 : ℝ), x ^ (u - 1 / 2) * Real.exp (-x)
/-- Explicit unfolding of `gammaUpperSplit`. -/
theorem gammaUpperSplit_def (u : ℝ) :
    gammaUpperSplit u = ∫ x in Set.Ioi (1 : ℝ), x ^ (u - 1 / 2) * Real.exp (-x) := by rfl
/-- At `u = 0`, `gammaUpperSplit 0` equals `gammaTailHalf`. -/
@[simp, grind =]
theorem gammaUpperSplit_zero : gammaUpperSplit 0 = gammaTailHalf := by
  rw [gammaUpperSplit_def, gammaTailHalf_def, zero_sub]
private lemma integrableOn_rpow_mul_exp_neg_Ioi_one (s : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * Real.exp (-x)) (Set.Ioi 1) := by
  have h : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ s) (Set.Ioi 1) :=
    integrable_of_isBigO_exp_neg one_half_pos
      (continuousOn_id.neg.rexp.mul
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (zero_lt_one.trans_le hx).ne'))
      (Real.Gamma_integrand_isLittleO s).isBigO
  exact h.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioi
private lemma gammaTailOne_eq_rpow :
    gammaTailOne = ∫ x in Set.Ioi (1 : ℝ), x ^ (-1 : ℝ) * Real.exp (-x) := by
  rw [gammaTailOne_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_neg_one]
private lemma integrableOn_rpow_mul_exp_neg_Ioc_zero_one {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * Real.exp (-x)) (Set.Ioc 0 1) := by
  have h : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (s + 1 - 1)) (Set.Ioc 0 1) :=
    (Real.GammaIntegral_convergent (s := s + 1) (by linarith)).mono_set Set.Ioc_subset_Ioi_self
  exact h.congr_fun (fun x _ ↦ by rw [add_sub_cancel_right, mul_comm]) measurableSet_Ioc
private lemma integrableOn_rpow_Ioc_zero_one {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun x : ℝ ↦ x ^ s) (Set.Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' hs)
private lemma setIntegral_rpow_Ioc_zero_one {s : ℝ} (hs : -1 < s) :
    ∫ x in Set.Ioc (0 : ℝ) 1, x ^ s = 1 / (s + 1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hs),
    Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
private lemma setIntegral_rpow_mul_exp_neg_Ioi_pos (s : ℝ) :
    0 < ∫ x in Set.Ioi (1 : ℝ), x ^ s * Real.exp (-x) := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : (Function.support fun x : ℝ ↦ x ^ s * Real.exp (-x)) ∩ Set.Ioi 1 = Set.Ioi 1 := by
      rw [Set.inter_eq_right]; intro x hx; rw [Function.mem_support]
      exact mul_ne_zero (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).ne' (Real.exp_pos _).ne'
    rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x hx ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le _) (Real.exp_pos _).le
  · exact integrableOn_rpow_mul_exp_neg_Ioi_one s
/-- Strict positivity of `gammaTailHalf`. -/
theorem gammaTailHalf_pos : 0 < gammaTailHalf :=
  gammaTailHalf_def ▸ setIntegral_rpow_mul_exp_neg_Ioi_pos (-(1 / 2 : ℝ))
/-- Strict positivity of `gammaTailOne`. -/
theorem gammaTailOne_pos : 0 < gammaTailOne :=
  gammaTailOne_eq_rpow ▸ setIntegral_rpow_mul_exp_neg_Ioi_pos (-1)

private lemma gamma_eq_split_rpow {s : ℝ} (hs : 0 < s) :
    Real.Gamma s = (∫ x in Set.Ioc (0 : ℝ) 1, x ^ (s - 1) * Real.exp (-x)) +
      ∫ x in Set.Ioi (1 : ℝ), x ^ (s - 1) * Real.exp (-x) := by
  rw [Real.Gamma_eq_integral hs]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (s - 1) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-x) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  rw [hcongr, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrableOn_rpow_mul_exp_neg_Ioc_zero_one (by linarith))
      (integrableOn_rpow_mul_exp_neg_Ioi_one _)]

private lemma setIntegral_rpow_mul_exp_Ioc_bounds {s : ℝ} (hs : -1 < s) :
    (1 / Real.exp 1) * (1 / (s + 1)) ≤ ∫ x in Set.Ioc (0 : ℝ) 1, x ^ s * Real.exp (-x) ∧
      ∫ x in Set.Ioc (0 : ℝ) 1, x ^ s * Real.exp (-x) ≤ 1 / (s + 1) := by
  have hint_f := integrableOn_rpow_mul_exp_neg_Ioc_zero_one hs
  have hint_p := integrableOn_rpow_Ioc_zero_one hs
  rw [← setIntegral_rpow_Ioc_zero_one hs, ← integral_const_mul]; constructor
  · refine setIntegral_mono_on (hint_p.const_mul _) hint_f measurableSet_Ioc fun x hx ↦ ?_
    have hexp : 1 / Real.exp 1 ≤ Real.exp (-x) := by
      rw [one_div, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith [hx.2])
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hx.1.le _)
  · refine setIntegral_mono_on hint_f hint_p measurableSet_Ioc fun x hx ↦ ?_
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _)
      (Real.exp_le_one_iff.mpr (by linarith [hx.1]))

/-- Splitting `Γ(u + 1 / 2) = b₁(u) + b₂(u)` across `(0, 1]` and `(1, ∞)` for `-1 / 2 < u`. -/
theorem gamma_add_half_eq_split {u : ℝ} (hu : -1 / 2 < u) :
    Real.Gamma (u + 1 / 2) = gammaLowerSplit u + gammaUpperSplit u := by
  rw [gamma_eq_split_rpow (by linarith : 0 < u + 1 / 2), gammaLowerSplit_def, gammaUpperSplit_def]
  have heq : u + 1 / 2 - 1 = u - 1 / 2 := by ring
  rw [heq]

/-- Two-sided sandwich `(2 / e) / (1 + 2 u) ≤ b₁(u) ≤ 2 / (1 + 2 u)` for `-1 / 2 < u`. -/
theorem gammaLowerSplit_bounds {u : ℝ} (hu : -1 / 2 < u) :
    (2 / Real.exp 1) / (1 + 2 * u) ≤ gammaLowerSplit u ∧
      gammaLowerSplit u ≤ 2 / (1 + 2 * u) := by
  have hb := setIntegral_rpow_mul_exp_Ioc_bounds (s := u - 1 / 2) (by linarith)
  rw [← gammaLowerSplit_def] at hb
  have h1 : 1 / (u - 1 / 2 + 1) = 2 / (1 + 2 * u) := by
    have : u - 1 / 2 + 1 ≠ 0 := by linarith
    have : 1 + 2 * u ≠ 0 := by linarith
    field_simp; ring
  rw [h1] at hb
  exact ⟨by linarith [hb.1, show (2 / Real.exp 1) / (1 + 2 * u) =
    (1 / Real.exp 1) * (2 / (1 + 2 * u)) by ring], hb.2⟩

/-- Lower bound `I₁ ≤ b₂(u)` on `gammaUpperSplit u` for `0 ≤ u`. -/
theorem gammaTailHalf_le_gammaUpperSplit {u : ℝ} (hu : 0 ≤ u) :
    gammaTailHalf ≤ gammaUpperSplit u := by
  rw [gammaTailHalf_def, gammaUpperSplit_def]
  refine setIntegral_mono_on (integrableOn_rpow_mul_exp_neg_Ioi_one _)
    (integrableOn_rpow_mul_exp_neg_Ioi_one _) measurableSet_Ioi fun x hx ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)) (Real.exp_pos _).le

private lemma tendsto_rpow_tail_nhdsGT_zero (c : ℝ) :
    Tendsto (fun u : ℝ ↦ ∫ x in Set.Ioi (1 : ℝ), x ^ (u + c) * Real.exp (-x))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (∫ x in Set.Ioi (1 : ℝ), x ^ c * Real.exp (-x))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ x ^ (1 + c) * Real.exp (-x)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun u : ℝ ↦
      (integrableOn_rpow_mul_exp_neg_Ioi_one (u + c)).aestronglyMeasurable
  · filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)] with u hu
    refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x hx ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
      (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [Set.mem_Iio.mp hu.2]))
      (Real.exp_pos _).le
  · exact integrableOn_rpow_mul_exp_neg_Ioi_one (1 + c)
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x hx ↦ ?_
    have hcont : Continuous fun u : ℝ ↦ x ^ (u + c) * Real.exp (-x) :=
      ((Real.continuous_const_rpow (zero_lt_one.trans hx).ne').comp
        (continuous_id.add continuous_const)).mul continuous_const
    simpa only [zero_add] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

/-- Dominated-convergence right limit `b₂(u) → I₁` as `u → 0⁺`. -/
theorem tendsto_gammaUpperSplit_nhdsGT_zero :
    Tendsto gammaUpperSplit (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 gammaTailHalf) := by
  have heq : gammaUpperSplit =
      fun u : ℝ ↦ ∫ x in Set.Ioi (1 : ℝ), x ^ (u + -(1 / 2 : ℝ)) * Real.exp (-x) := by
    ext u; rw [gammaUpperSplit_def, sub_eq_add_neg]
  rw [heq, gammaTailHalf_def]
  exact tendsto_rpow_tail_nhdsGT_zero (-(1 / 2 : ℝ))

/-- Euler-integral lower bound `(1 / e) / u + I₂ ≤ Γ(u)` for all `0 < u`. -/
theorem gamma_lower_bound_of_pos {u : ℝ} (hu : 0 < u) :
    (1 / Real.exp 1) / u + gammaTailOne ≤ Real.Gamma u := by
  rw [gamma_eq_split_rpow hu, gammaTailOne_eq_rpow]
  have hb := (setIntegral_rpow_mul_exp_Ioc_bounds (s := u - 1) (by linarith)).1
  rw [sub_add_cancel, mul_one_div] at hb
  refine add_le_add hb ?_
  refine setIntegral_mono_on (integrableOn_rpow_mul_exp_neg_Ioi_one _)
    (integrableOn_rpow_mul_exp_neg_Ioi_one _) measurableSet_Ioi fun x hx ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)) (Real.exp_pos _).le

/-- Euler-integral upper bound `Γ(u) ≤ 1 / u + ∫_{1}^{∞} x^{u - 1} e^{-x} dx` for all `0 < u`. -/
theorem gamma_upper_bound_split_of_pos {u : ℝ} (hu : 0 < u) :
    Real.Gamma u ≤ 1 / u + ∫ x in Set.Ioi (1 : ℝ), x ^ (u - 1) * Real.exp (-x) := by
  rw [gamma_eq_split_rpow hu]
  have hb := (setIntegral_rpow_mul_exp_Ioc_bounds (s := u - 1) (by linarith)).2
  rw [sub_add_cancel] at hb
  exact add_le_add hb le_rfl

/-- Dominated-convergence right limit `∫_{1}^{∞} x^{u - 1} e^{-x} dx → I₂` as `u → 0⁺`. -/
theorem tendsto_gammaZeroTail_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ ∫ x in Set.Ioi (1 : ℝ), x ^ (u - 1) * Real.exp (-x))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 gammaTailOne) := by
  rw [gammaTailOne_eq_rpow]
  simpa only [sub_eq_add_neg] using tendsto_rpow_tail_nhdsGT_zero (-1)

/-- Strict positivity `0 < E₁` of `varLowerConst`. -/
theorem varLowerConst_pos : 0 < varLowerConst := by
  rw [varLowerConst_def]; have : 0 < 2 / Real.exp 1 := by positivity
  linarith [gammaTailHalf_pos]

/-- Strict inequality `E₁ < √π`: `2 / e + I₁ < √π`. -/
theorem varLowerConst_lt_sqrt_pi : varLowerConst < Real.sqrt Real.pi := by
  have hsplit : Real.sqrt Real.pi = gammaLowerSplit 0 + gammaTailHalf := by
    rw [← Real.Gamma_one_half_eq, ← zero_add (1 / 2 : ℝ), gamma_add_half_eq_split (by norm_num),
      gammaUpperSplit_zero]
  rw [varLowerConst_def, hsplit]
  suffices hlt : 2 / Real.exp 1 < gammaLowerSplit 0 by linarith
  have hint_p := integrableOn_rpow_Ioc_zero_one (s := -(1 / 2 : ℝ)) (by norm_num)
  have hint_c : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * Real.exp (-1)) (Set.Ioc 0 1) :=
    hint_p.mul_const _
  have hint_f : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * Real.exp (-x)) (Set.Ioc 0 1) :=
    integrableOn_rpow_mul_exp_neg_Ioc_zero_one (s := -(1 / 2 : ℝ)) (by norm_num)
  have hconst_int :
      ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-(1 / 2 : ℝ)) * Real.exp (-1) = 2 / Real.exp 1 := by
    rw [integral_mul_const, setIntegral_rpow_Ioc_zero_one (by norm_num), Real.exp_neg]; ring
  have hdiff_pos :
      0 < ∫ x in Set.Ioc (0 : ℝ) 1,
        (x ^ (-(1 / 2 : ℝ)) * Real.exp (-x) - x ^ (-(1 / 2 : ℝ)) * Real.exp (-1)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp :
          (Function.support fun x : ℝ ↦
            x ^ (-(1 / 2 : ℝ)) * Real.exp (-x) - x ^ (-(1 / 2 : ℝ)) * Real.exp (-1)) ∩
            Set.Ioc 0 1 = Set.Ioo 0 1 := by
        ext x
        simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioc, Set.mem_Ioo, ← mul_sub]
        exact ⟨fun ⟨hne, hx0, hx1⟩ ↦ ⟨hx0, lt_of_le_of_ne hx1 fun h1 ↦ hne (by subst h1; simp)⟩,
          fun ⟨hx0, hx1⟩ ↦ ⟨mul_ne_zero (Real.rpow_pos_of_pos hx0 _).ne'
            (sub_ne_zero.mpr (Real.exp_strictMono (by linarith)).ne'), hx0, hx1.le⟩⟩
      rw [hsupp, Real.volume_Ioo]; simp
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun x hx ↦ ?_
      change 0 ≤ x ^ (-(1 / 2 : ℝ)) * Real.exp (-x) - x ^ (-(1 / 2 : ℝ)) * Real.exp (-1)
      rw [← mul_sub]
      exact mul_nonneg (Real.rpow_nonneg hx.1.le _)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hx.2])))
    · exact hint_f.sub hint_c
  rw [integral_sub hint_f hint_c, hconst_int] at hdiff_pos
  have hg0 : gammaLowerSplit 0 = ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-(1 / 2 : ℝ)) * Real.exp (-x) := by
    rw [gammaLowerSplit_def, zero_sub]
  linarith

/-- Strict inequality `√π < E₂`: `√π < (2 + I₁) / (1 / e)`. -/
theorem sqrt_pi_lt_varUpperConst : Real.sqrt Real.pi < varUpperConst := by
  have hsplit : Real.sqrt Real.pi = gammaLowerSplit 0 + gammaTailHalf := by
    rw [← Real.Gamma_one_half_eq, ← zero_add (1 / 2 : ℝ), gamma_add_half_eq_split (by norm_num),
      gammaUpperSplit_zero]
  have hb0 : gammaLowerSplit 0 ≤ 2 := by
    have h := (gammaLowerSplit_bounds (u := 0) (by norm_num)).2; norm_num at h; exact h
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hpos : 0 < 2 + gammaTailHalf := by linarith [gammaTailHalf_pos]
  rw [varUpperConst_def, one_div, div_inv_eq_mul, hsplit]; nlinarith

/-- Global log-Gamma convexity upper bound `Γ(u + 1 / 2) / Γ(u) ≤ √π * u` valid for ALL `0 < u`. -/
theorem gamma_add_half_div_gamma_le_sqrt_pi_mul {u : ℝ} (hu : 0 < u) :
    Real.Gamma (u + 1 / 2) / Real.Gamma u ≤ Real.sqrt Real.pi * u := by
  let f : ℝ → ℝ := Real.log ∘ Real.Gamma
  have hconv : ConvexOn ℝ (Set.Ioi 0) f := Real.convexOn_log_Gamma
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by norm_num)
  have hone_mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr zero_lt_one
  have huhalf_mem : u + 1 / 2 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have huone_mem : u + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hsec1 : (f 1 - f (1 / 2)) / (1 - 1 / 2) ≤ (f (u + 1) - f (1 / 2)) / (u + 1 - 1 / 2) :=
    hconv.secant_mono hhalf_mem hone_mem huone_mem (by norm_num) (by linarith) (by linarith)
  have hsec2' :
      (f (1 / 2) - f (u + 1)) / (1 / 2 - (u + 1)) ≤
        (f (u + 1 / 2) - f (u + 1)) / (u + 1 / 2 - (u + 1)) :=
    hconv.secant_mono huone_mem hhalf_mem huhalf_mem (by linarith) (by linarith) (by linarith)
  have hsec2 :
      (f (u + 1) - f (1 / 2)) / (u + 1 - 1 / 2) ≤
        (f (u + 1) - f (u + 1 / 2)) / (u + 1 - (u + 1 / 2)) := by
    calc
      (f (u + 1) - f (1 / 2)) / (u + 1 - 1 / 2) =
          (f (1 / 2) - f (u + 1)) / (1 / 2 - (u + 1)) := by rw [← neg_div_neg_eq]; ring_nf
      _ ≤ (f (u + 1 / 2) - f (u + 1)) / (u + 1 / 2 - (u + 1)) := hsec2'
      _ = (f (u + 1) - f (u + 1 / 2)) / (u + 1 - (u + 1 / 2)) := by rw [← neg_div_neg_eq]; ring_nf
  have hslope := hsec1.trans hsec2
  have hdiff : f 1 - f (1 / 2) ≤ f (u + 1) - f (u + 1 / 2) := by
    have hd1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hd2 : u + 1 - (u + 1 / 2) = 1 / 2 := by ring
    rwa [hd1, hd2, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1 / 2)] at hslope
  have hf1 : f 1 = 0 := by simp [f]
  have hfhalf : f (1 / 2) = Real.log (Real.sqrt Real.pi) := by
    change Real.log (Real.Gamma (1 / 2)) = Real.log (Real.sqrt Real.pi); rw [Real.Gamma_one_half_eq]
  have hGu : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu
  have hGuhalf : 0 < Real.Gamma (u + 1 / 2) := Real.Gamma_pos_of_pos huhalf_mem
  have hfu1 : f (u + 1) = Real.log (u * Real.Gamma u) := by
    change Real.log (Real.Gamma (u + 1)) = Real.log (u * Real.Gamma u)
    rw [Real.Gamma_add_one hu.ne']
  have hlog : Real.log (Real.Gamma (u + 1 / 2)) ≤
      Real.log (Real.sqrt Real.pi * u * Real.Gamma u) := by
    rw [hf1, hfhalf, hfu1] at hdiff; dsimp only [f, Function.comp_apply] at hdiff
    have hsum : Real.log (Real.sqrt Real.pi * u * Real.Gamma u) =
        Real.log (Real.sqrt Real.pi) + Real.log (u * Real.Gamma u) := by
      rw [mul_assoc, Real.log_mul (by positivity) (by positivity)]
    linarith
  rwa [div_le_iff₀ hGu, ← Real.log_le_log_iff hGuhalf (by positivity)]

/-- Global upper bound `Γ(u + 1 / 2) / Γ(u) ≤ E₂ * u` valid for ALL `0 < u`. -/
theorem gamma_add_half_div_gamma_le_varUpperConst_mul {u : ℝ} (hu : 0 < u) :
    Real.Gamma (u + 1 / 2) / Real.Gamma u ≤ varUpperConst * u :=
  (gamma_add_half_div_gamma_le_sqrt_pi_mul hu).trans
    (mul_le_mul_of_nonneg_right sqrt_pi_lt_varUpperConst.le hu.le)

/-- Uniform partition-sum upper bound `∑ j, Γ(a δ_j + 1 / 2) / Γ(a δ_j) ≤ √π * a * T` for `0 < a`.
-/
theorem sum_gamma_ratio_le_sqrt_pi {a T : ℝ} (ha : 0 < a) (π : IntervalPartition T) :
    ∑ j : Fin π.len, Real.Gamma (a * π.step j + 1 / 2) / Real.Gamma (a * π.step j) ≤
      Real.sqrt Real.pi * a * T := by
  calc
    ∑ j : Fin π.len, Real.Gamma (a * π.step j + 1 / 2) / Real.Gamma (a * π.step j) ≤
        ∑ j : Fin π.len, Real.sqrt Real.pi * a * π.step j :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [mul_assoc]; exact gamma_add_half_div_gamma_le_sqrt_pi_mul (mul_pos ha (π.step_pos j))
    _ = Real.sqrt Real.pi * a * ∑ j : Fin π.len, π.step j := (Finset.mul_sum _ _ _).symm
    _ = Real.sqrt Real.pi * a * T := by rw [π.sum_step]

/-- Uniform partition-sum upper bound `∑ j, Γ(a δ_j + 1 / 2) / Γ(a δ_j) ≤ E₂ * a * T` for `0 < a`.
-/
theorem sum_gamma_ratio_le_varUpperConst {a T : ℝ} (ha : 0 < a) (π : IntervalPartition T) :
    ∑ j : Fin π.len, Real.Gamma (a * π.step j + 1 / 2) / Real.Gamma (a * π.step j) ≤
      varUpperConst * a * T :=
  (sum_gamma_ratio_le_sqrt_pi ha π).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right sqrt_pi_lt_varUpperConst.le ha.le) π.pos_T.le)
/-- Quadratic Gamma-ratio partition-sum bound
`∑ j, (Γ(a δ_j + 1 / 2) / Γ(a δ_j))^2 ≤ π * a^2 * m(π) * T` for all `0 < a`. -/
theorem sum_gamma_ratio_sq_le_mesh_mul {a T : ℝ} (ha : 0 < a) (π : IntervalPartition T) :
    ∑ j : Fin π.len, (Real.Gamma (a * π.step j + 1 / 2) / Real.Gamma (a * π.step j)) ^ 2 ≤
      Real.pi * a ^ 2 * π.mesh * T := by
  calc
    ∑ j : Fin π.len, (Real.Gamma (a * π.step j + 1 / 2) / Real.Gamma (a * π.step j)) ^ 2 ≤
        ∑ j : Fin π.len, (Real.sqrt Real.pi * (a * π.step j)) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by
        have hu : 0 < a * π.step j := mul_pos ha (π.step_pos j)
        have hpos : 0 ≤ Real.Gamma (a * π.step j + 1 / 2) / Real.Gamma (a * π.step j) :=
          div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos hu).le
        exact pow_le_pow_left₀ hpos (gamma_add_half_div_gamma_le_sqrt_pi_mul hu) 2
    _ = Real.pi * a ^ 2 * ∑ j : Fin π.len, (π.step j) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, mul_assoc]
    _ ≤ Real.pi * a ^ 2 * (π.mesh * T) :=
      mul_le_mul_of_nonneg_left π.sum_step_sq_le_mesh_mul (by positivity)
    _ = Real.pi * a ^ 2 * π.mesh * T := by ring

/-- Exact small-argument limit `((Γ(u + 1 / 2) / Γ(u)) / u) → √π` as `u → 0⁺`. -/
theorem tendsto_gamma_add_half_div_gamma_div_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ (Real.Gamma (u + 1 / 2) / Real.Gamma u) / u)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (Real.sqrt Real.pi)) := by
  have hcont_half : ContinuousAt Real.Gamma (1 / 2 : ℝ) :=
    (Real.differentiableAt_Gamma fun m ↦ by
      have hm : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m); linarith).continuousAt
  have hcont_one : ContinuousAt Real.Gamma (1 : ℝ) :=
    (Real.differentiableAt_Gamma fun m ↦ by
      have hm : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m); linarith).continuousAt
  have hsh_half : Tendsto (fun u : ℝ ↦ u + 1 / 2) (𝓝 0) (𝓝 (1 / 2)) := by
    have h := (continuous_add_const (1 / 2 : ℝ)).tendsto 0; rwa [zero_add] at h
  have hsh_one : Tendsto (fun u : ℝ ↦ u + 1) (𝓝 0) (𝓝 1) := by
    have h := (continuous_add_const (1 : ℝ)).tendsto 0; rwa [zero_add] at h
  have hnum : Tendsto (fun u : ℝ ↦ Real.Gamma (u + 1 / 2)) (𝓝 0) (𝓝 (Real.sqrt Real.pi)) := by
    have h := hcont_half.tendsto.comp hsh_half; rwa [Real.Gamma_one_half_eq] at h
  have hden : Tendsto (fun u : ℝ ↦ Real.Gamma (u + 1)) (𝓝 0) (𝓝 1) := by
    have h := hcont_one.tendsto.comp hsh_one; rwa [Real.Gamma_one] at h
  have hlim0 : Tendsto (fun u : ℝ ↦ Real.Gamma (u + 1 / 2) / Real.Gamma (u + 1))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (Real.sqrt Real.pi)) := by
    have hdiv := Filter.Tendsto.div hnum hden one_ne_zero
    rw [div_one] at hdiv; exact hdiv.mono_left nhdsWithin_le_nhds
  refine hlim0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [div_div, mul_comm (Real.Gamma u) u, ← Real.Gamma_add_one hu.ne']

/-- Exact vanishing-mesh partition-sum limit: for `0 < a`, `0 < T`, and any vanishing-mesh sequence
`π : ℕ → IntervalPartition T`,
`∑ j, Γ(a * δ_{k,j} + 1 / 2) / Γ(a * δ_{k,j}) → √π * a * T` as `k → ∞`. -/
theorem tendsto_sum_gamma_ratio_of_vanishing {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    {π : ℕ → IntervalPartition T} (hπ : IsVanishingPartitionSeq π) :
    Tendsto (fun k ↦ ∑ j : Fin (π k).len,
      Real.Gamma (a * (π k).step j + 1 / 2) / Real.Gamma (a * (π k).step j))
      atTop (𝓝 (Real.sqrt Real.pi * a * T)) := by
  have haT : 0 < a * T := mul_pos ha hT
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp tendsto_gamma_add_half_div_gamma_div_nhdsGT_zero
      (ε / (a * T)) (div_pos hε haT)
  have hmesh_lim : Tendsto (fun k ↦ a * (π k).mesh) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hπ.2
  filter_upwards [(tendsto_order.mp hmesh_lim).2 δ hδ] with k hk
  rw [Real.dist_eq]
  have hsum_eq : Real.sqrt Real.pi * a * T =
      ∑ j : Fin (π k).len, Real.sqrt Real.pi * (a * (π k).step j) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, (π k).sum_step, mul_assoc]
  rw [hsum_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ j : Fin (π k).len,
        (Real.Gamma (a * (π k).step j + 1 / 2) / Real.Gamma (a * (π k).step j) -
          Real.sqrt Real.pi * (a * (π k).step j))| ≤
        ∑ j : Fin (π k).len,
          |Real.Gamma (a * (π k).step j + 1 / 2) / Real.Gamma (a * (π k).step j) -
            Real.sqrt Real.pi * (a * (π k).step j)| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ j : Fin (π k).len, (ε / (a * T)) * (a * (π k).step j) := by
      refine Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (π k).len_pos)) fun j _ ↦ ?_
      let u := a * (π k).step j
      have hu : 0 < u := mul_pos ha ((π k).step_pos j)
      have hudist : dist u 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu]
        exact (mul_le_mul_of_nonneg_left ((π k).step_le_mesh j) ha.le).trans_lt hk
      have hrat := hclose hu hudist; rw [Real.dist_eq] at hrat
      have hmul := mul_lt_mul_of_pos_right hrat hu
      have hrewrite : |Real.Gamma (u + 1 / 2) / Real.Gamma u - Real.sqrt Real.pi * u| =
          |(Real.Gamma (u + 1 / 2) / Real.Gamma u) / u - Real.sqrt Real.pi| * u := by
        calc
          |Real.Gamma (u + 1 / 2) / Real.Gamma u - Real.sqrt Real.pi * u| =
              |((Real.Gamma (u + 1 / 2) / Real.Gamma u) / u - Real.sqrt Real.pi) * u| := by
            congr 1; rw [sub_mul, div_mul_cancel₀ _ hu.ne']
          _ = |(Real.Gamma (u + 1 / 2) / Real.Gamma u) / u - Real.sqrt Real.pi| * |u| :=
            abs_mul _ _
          _ = |(Real.Gamma (u + 1 / 2) / Real.Gamma u) / u - Real.sqrt Real.pi| * u := by
            rw [abs_of_pos hu]
      rwa [← hrewrite] at hmul
    _ = ε := by rw [← Finset.mul_sum, ← Finset.mul_sum, (π k).sum_step, div_mul_cancel₀ ε haT.ne']
/-- Eventual `E₁`–`E₂` sandwich for vanishing-mesh Gamma-ratio sums. -/
theorem eventually_sum_gamma_ratio_bounds {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    {π : ℕ → IntervalPartition T} (hπ : IsVanishingPartitionSeq π) :
    ∀ᶠ k in atTop,
      varLowerConst * a * T ≤
          ∑ j : Fin (π k).len,
            Real.Gamma (a * (π k).step j + 1 / 2) / Real.Gamma (a * (π k).step j) ∧
        ∑ j : Fin (π k).len,
            Real.Gamma (a * (π k).step j + 1 / 2) / Real.Gamma (a * (π k).step j) ≤
          varUpperConst * a * T := by
  have hlim := tendsto_sum_gamma_ratio_of_vanishing ha hT hπ
  have hlt1 : varLowerConst * a * T < Real.sqrt Real.pi * a * T :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right varLowerConst_lt_sqrt_pi ha) hT
  filter_upwards [(tendsto_order.mp hlim).1 _ hlt1] with k hk
  exact ⟨hk.le, sum_gamma_ratio_le_varUpperConst ha (π k)⟩
/-- Vanishing-mesh limit of squared Gamma-ratio sums along `π`. -/
theorem tendsto_sum_gamma_ratio_sq_zero_of_vanishing {a T : ℝ} (ha : 0 < a)
    {π : ℕ → IntervalPartition T} (hπ : IsVanishingPartitionSeq π) :
    Tendsto (fun k ↦ ∑ j : Fin (π k).len,
      (Real.Gamma (a * (π k).step j + 1 / 2) / Real.Gamma (a * (π k).step j)) ^ 2)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun k ↦ Real.pi * a ^ 2 * (π k).mesh * T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ Real.pi * a ^ 2 * (π k).mesh) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hπ.2
    simpa only [zero_mul] using h1.mul tendsto_const_nhds
  exact squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun k ↦ sum_gamma_ratio_sq_le_mesh_mul ha (π k)) hlim

end Papers.arxiv_2212_06268
