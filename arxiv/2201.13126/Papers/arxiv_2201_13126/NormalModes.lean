module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2201_13126.GeneralizedCorrelations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Normal Modes, Equation of State, and Conservation-Law Equivalence

Formalizes Section 2.6.1 and the equation-of-state / matrix inverse foundations of Section 2.6.2
of Kuniba--Misguich--Pasquier (`arXiv:2201.13126`): dressed hole
densities $\sigma^{\mathrm{dr}}_i(y)$ and currents $j^{(l)\mathrm{hole}}_i(y)$,
equation-of-state velocities $v^{(l)\mathrm{eos}}_i(\sigma)$, discrete Laplacian inverse $M^{-1}$,
injectivity of $M$ and $GM$, and equivalence between Euler conservation and normal-mode
advection. Flux Jacobians $A^{(l)}$ are formalized in `Papers.arxiv_2201_13126.FluxJacobian`.

## Main declarations

- `BoxBallSystem.sigmaDressed`, `BoxBallSystem.sigmaDressed_pos`,
  `BoxBallSystem.holeCurrentDressedGen`, `BoxBallSystem.velDressed`,
  `BoxBallSystem.hasDerivAt_sigmaDressed_update`,
  `BoxBallSystem.hasDerivAt_holeCurrentDressedGen_update`:
  dressed hole densities, positivity, velocities, and single-mode partial derivatives (`elem0`,
  `elem`).
- `BoxBallSystem.velEOS`, `BoxBallSystem.holeCurrentEOS`,
  `BoxBallSystem.holeCurrentDressedGen_eq_holeCurrentEOS`, `BoxBallSystem.velDressed_eq_velEOS`:
  equation of state for effective velocities and hole currents on general profiles (`vf`,
  `eq:j_hole_sigma`).
- `BoxBallSystem.infMatMul`, `BoxBallSystem.infMatTranspose`, `BoxBallSystem.infDiag`,
  `BoxBallSystem.kernelMInv`, `BoxBallSystem.dressingGM_tsum_injective`,
  `BoxBallSystem.euler_conservation_iff_normal_mode`,
  `BoxBallSystem.hasDerivAt_dressingOp_finset`,
  `BoxBallSystem.euler_conservation_pde_iff_normal_mode_pde`: infinite-matrix operations,
  discrete Laplacian inverse $M^{-1}$, injectivity of $M$ and $GM$, and PDE equivalence between
  Euler conservation and normal-mode advection (`conserv`, `normal`).

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Sec. 2.6.1 (, , , , lines
  902--937): normal modes and conservation laws.
- Sec. 2.6.2 (, , lines 944--960): equation of state and
  discrete Laplacian inverse $M^{-1}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

open Filter Finset
open scoped Topology

/-- Linear growth bound $|1| \le 1 \cdot (k + 1)$ for the unit bare observable. -/
lemma linearly_bounded_one : ∃ C, ∀ k : ℕ, |(1 : ℝ)| ≤ C * (k + 1) :=
  ⟨1, fun k ↦ by rw [abs_one]; linarith⟩

private lemma kernelM_nonneg' (i k : ℕ) : 0 ≤ kernelM i k := by rw [kernelM_def]; positivity

private lemma kernelM_le_left (i k : ℕ) : kernelM (i + 1) (k + 1) ≤ 2 * ((i : ℝ) + 1) := by
  rw [kernelM_def]
  have h : ((min (i + 1) (k + 1) : ℕ) : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast min_le_left _ _
  linarith

private lemma kernelM_le_right (i k : ℕ) : kernelM (i + 1) (k + 1) ≤ 2 * ((k : ℝ) + 1) := by
  rw [kernelM_comm]; exact kernelM_le_left k i

/-! ### 1. Dressed Hole Densities, Positivity, and Normal-Mode Partial Derivatives -/

/-- Dressed hole density $\sigma^{\mathrm{dr}}_i(y)$ for a general nonnegative TBA profile $y$,
with $\sigma^{\mathrm{dr}}_0(y) = 1$ and $\sigma^{\mathrm{dr}}_{i+1}(y) = (G\mathbf{1})_i$. -/
noncomputable def sigmaDressed (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) : ℕ → ℝ
  | 0 => 1
  | i + 1 => dressingOp y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one i

/-- Definitional equality for `BoxBallSystem.sigmaDressed`. -/
lemma sigmaDressed_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i : ℕ) :
    sigmaDressed y hy0 hy_sum i = match i with
      | 0 => 1
      | k + 1 => dressingOp y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one k := by rfl

@[simp, grind =] lemma sigmaDressed_zero (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    sigmaDressed y hy0 hy_sum 0 = 1 := by rfl

@[simp, grind =] lemma sigmaDressed_succ (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i : ℕ) :
    sigmaDressed y hy0 hy_sum (i + 1) =
      dressingOp y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one i := by rfl

/-- Specialization of `sigmaDressed` to $y_{1T}(z)$ equals $\sigma_i(z)$ for $0 \le z < 1$. -/
theorem sigmaDressed_y1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) (i : ℕ) :
    sigmaDressed (fun k ↦ y1T z (k + 1)) hy0 hy_sum i = sigma1T z i := by
  cases i with
  | zero => exact (sigma1T_zero hz1.ne (by linarith)).symm
  | succ i => exact dressingOp_y1T_one hz0 hz1 hy0 hy_sum linearly_bounded_one i

/-- Hole-density conservation-charge relation
$\sigma^{\mathrm{dr}}_{i+1}(y) = 1 - 2\eta^{(1)}_{i+1}(y)$ (Sec. 2.6.1, line 907). -/
theorem sigmaDressed_succ_eq_one_sub_two_mul_etaDressed_one (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i : ℕ) :
    sigmaDressed y hy0 hy_sum (i + 1) = 1 - 2 * etaDressed y hy0 hy_sum 1 i := by
  have hk1 : ∀ k : ℕ, kappaBare 1 (k + 1) = 1 := fun k ↦ by
    rw [kappaBare_def, min_eq_right (Nat.succ_pos k)]; norm_num
  rw [sigmaDressed_succ, etaDressed_def,
    dressingOp_congr hy0 hy0 hy_sum hy_sum (fun _ ↦ rfl) (linearly_bounded_kappaBare 1)
      linearly_bounded_one hk1 i, hk1 i]; ring

private lemma summable_mul_sigmaDressed_succ (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) * y k * |sigmaDressed y hy0 hy_sum (k + 1)| := by
  rcases dressingOp_linearly_bounded y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one with ⟨C, hC⟩
  refine .of_nonneg_of_le (fun k ↦ mul_nonneg (mul_nonneg (by positivity) (hy0 k)) (abs_nonneg _))
    (fun k ↦ ?_) (hy_sum.mul_left |C|)
  have h1 := (hC k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) (hy0 k))).trans_eq (by ring)

private lemma summable_y_mul_sigmaDressed_succ (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    Summable fun k : ℕ ↦ y k * sigmaDressed y hy0 hy_sum (k + 1) :=
  .of_norm_bounded (summable_mul_sigmaDressed_succ y hy0 hy_sum) fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hy0 k), mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (hy0 k) (abs_nonneg _)) (by linarith)

/-- First-difference identity $\sigma^{\mathrm{dr}}_{i+1}(y) - \sigma^{\mathrm{dr}}_i(y) =
-2\sum_{k \ge i} y_k \sigma^{\mathrm{dr}}_{k+1}(y)$. -/
theorem sigmaDressed_succ_sub (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i : ℕ) :
    sigmaDressed y hy0 hy_sum (i + 1) - sigmaDressed y hy0 hy_sum i =
      -2 * ∑' k : ℕ, if i ≤ k then y k * sigmaDressed y hy0 hy_sum (k + 1) else 0 := by
  cases i with
  | zero =>
    have h0 := dressingOp_add_kernelM_tsum y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one 0
    have hts : (∑' k : ℕ, kernelM 1 (k + 1) * y k *
        dressingOp y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one k) =
        2 * ∑' k : ℕ, if 0 ≤ k then y k * sigmaDressed y hy0 hy_sum (k + 1) else 0 := by
      rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      simp only [Nat.zero_le, ↓reduceIte, kernelM_def, min_eq_left (by omega : 1 ≤ k + 1),
        sigmaDressed_succ, Nat.cast_one]; ring
    rw [sigmaDressed_succ, sigmaDressed_zero]; linarith
  | succ i =>
    have h1 := dressingOp_add_kernelM_tsum y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one i
    have h2 := dressingOp_add_kernelM_tsum y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one (i + 1)
    have hbd := dressingOp_linearly_bounded y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one
    have hs1 := summable_kernelM_mul_linearly_bounded y hy0 hy_sum _ hbd i
    have hs2 := summable_kernelM_mul_linearly_bounded y hy0 hy_sum _ hbd (i + 1)
    have hdiff : (∑' k : ℕ, kernelM (i + 1 + 1) (k + 1) * y k *
          dressingOp y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one k) -
        (∑' k : ℕ, kernelM (i + 1) (k + 1) * y k *
          dressingOp y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one k) =
        2 * ∑' k : ℕ, if i + 1 ≤ k then y k * sigmaDressed y hy0 hy_sum (k + 1) else 0 := by
      rw [← hs2.tsum_sub hs1, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      rw [kernelM_def, kernelM_def, sigmaDressed_succ]
      by_cases hik : i + 1 ≤ k
      · simp only [hik, ↓reduceIte, min_eq_left (by omega : i + 1 + 1 ≤ k + 1),
          min_eq_left (by omega : i + 1 ≤ k + 1)]; push_cast; ring
      · simp only [hik, ↓reduceIte, min_eq_right (by omega : k + 1 ≤ i + 1 + 1),
          min_eq_right (by omega : k + 1 ≤ i + 1)]; ring
    rw [sigmaDressed_succ, sigmaDressed_succ]; linarith

/-- Discrete second-difference TBA relation
$-\sigma^{\mathrm{dr}}_i + 2\sigma^{\mathrm{dr}}_{i+1} - \sigma^{\mathrm{dr}}_{i+2} +
2 y_i \sigma^{\mathrm{dr}}_{i+1} = 0$. -/
theorem sigmaDressed_second_diff (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i : ℕ) :
    -sigmaDressed y hy0 hy_sum i + 2 * sigmaDressed y hy0 hy_sum (i + 1) -
      sigmaDressed y hy0 hy_sum (i + 2) + 2 * y i * sigmaDressed y hy0 hy_sum (i + 1) = 0 := by
  have hd1 := sigmaDressed_succ_sub y hy0 hy_sum i
  have hd2 := sigmaDressed_succ_sub y hy0 hy_sum (i + 1)
  have hs := (summable_y_mul_sigmaDressed_succ y hy0 hy_sum).norm
  have htail : ∀ m : ℕ, Summable fun k : ℕ ↦
      if m ≤ k then y k * sigmaDressed y hy0 hy_sum (k + 1) else 0 := fun m ↦
    .of_norm_bounded hs fun k ↦ by
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
  have hsub : (∑' k : ℕ, if i ≤ k then y k * sigmaDressed y hy0 hy_sum (k + 1) else 0) -
      (∑' k : ℕ, if i + 1 ≤ k then y k * sigmaDressed y hy0 hy_sum (k + 1) else 0) =
      y i * sigmaDressed y hy0 hy_sum (i + 1) := by
    rw [← (htail i).tsum_sub (htail (i + 1)), tsum_eq_single i]
    · simp
    · intro k hk
      by_cases h1 : i + 1 ≤ k
      · have h0 : i ≤ k := by omega
        simp [h0, h1]
      · have h0 : ¬ i ≤ k := by omega
        simp [h0, h1]
  change -sigmaDressed y hy0 hy_sum i + 2 * sigmaDressed y hy0 hy_sum (i + 1) -
    sigmaDressed y hy0 hy_sum (i + 1 + 1) + 2 * y i * sigmaDressed y hy0 hy_sum (i + 1) = 0
  linarith

private lemma tendsto_sigmaDressed_succ_sub (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    Tendsto (fun i ↦ sigmaDressed y hy0 hy_sum (i + 1) - sigmaDressed y hy0 hy_sum i)
      atTop (𝓝 0) := by
  have hs := (summable_y_mul_sigmaDressed_succ y hy0 hy_sum).norm
  have hlim := tendsto_tsum_of_dominated_convergence
    (f := fun i k ↦ if i ≤ k then y k * sigmaDressed y hy0 hy_sum (k + 1) else 0)
    (g := fun _ ↦ 0) hs
    (fun k ↦ tendsto_const_nhds.congr' ((eventually_gt_atTop k).mono fun i hik ↦ by
      have hni : ¬ i ≤ k := by omega
      simp [hni]))
    (Eventually.of_forall fun i k ↦ by
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _)
  rw [tsum_zero] at hlim
  have hm : Tendsto (fun i ↦ -2 * ∑' k : ℕ,
      if i ≤ k then y k * sigmaDressed y hy0 hy_sum (k + 1) else 0) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (-2 : ℝ)
  exact hm.congr fun i ↦ (sigmaDressed_succ_sub y hy0 hy_sum i).symm

private lemma sigmaDressed_bounded (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    ∃ B : ℝ, ∀ k, |sigmaDressed y hy0 hy_sum k| ≤ B := by
  have hs := summable_mul_sigmaDressed_succ y hy0 hy_sum
  refine ⟨1 + 2 * ∑' k : ℕ, ((k : ℝ) + 1) * y k * |sigmaDressed y hy0 hy_sum (k + 1)|, fun k ↦ ?_⟩
  cases k with
  | zero =>
    rw [sigmaDressed_zero, abs_one]
    have h0 : 0 ≤ ∑' k : ℕ, ((k : ℝ) + 1) * y k * |sigmaDressed y hy0 hy_sum (k + 1)| :=
      tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (by positivity) (hy0 k)) (abs_nonneg _)
    linarith
  | succ i =>
    have heq := dressingOp_add_kernelM_tsum y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one i
    have hsi := summable_kernelM_mul_linearly_bounded y hy0 hy_sum _
      (dressingOp_linearly_bounded y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one) i
    have hle : |∑' k : ℕ, kernelM (i + 1) (k + 1) * y k *
        dressingOp y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one k| ≤
        2 * ∑' k : ℕ, ((k : ℝ) + 1) * y k * |sigmaDressed y hy0 hy_sum (k + 1)| :=
      (norm_tsum_le_tsum_norm hsi.norm).trans ((hsi.norm.tsum_le_tsum (fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (kernelM_nonneg' _ _),
          abs_of_nonneg (hy0 k), ← sigmaDressed_succ]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (kernelM_le_right i k)
          (hy0 k)) (abs_nonneg _)).trans_eq (by ring)) (hs.mul_left 2)).trans_eq tsum_mul_left)
    rw [sigmaDressed_succ, show dressingOp y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one i =
      1 - ∑' k : ℕ, kernelM (i + 1) (k + 1) * y k *
        dressingOp y hy0 hy_sum (fun _ ↦ 1) linearly_bounded_one k by linarith]
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith)

/-- Strict positivity $\sigma^{\mathrm{dr}}_k(y) > 0$ for every nonnegative summable profile $y$
and all $k \ge 0$, established by the discrete minimum principle for $-u'' + 2 y u = 0$. -/
theorem sigmaDressed_pos (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (k : ℕ) :
    0 < sigmaDressed y hy0 hy_sum k := by
  let s := sigmaDressed y hy0 hy_sum
  let m : ℕ → ℝ := fun n ↦ min (s n) 0
  have hm0 : m 0 = 0 := by simp [m, s]
  have hsum_id : ∀ N : ℕ, ∑ i ∈ Finset.range N, (m (i + 1) - m i) * (s (i + 1) - s i) -
      m N * (s (N + 1) - s N) = ∑ i ∈ Finset.range N, (-2 * y i * m (i + 1) ^ 2) := fun N ↦ by
    induction N with
    | zero => simp [hm0]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      have hsd : -s N + 2 * s (N + 1) - s (N + 1 + 1) + 2 * y N * s (N + 1) = 0 :=
        sigmaDressed_second_diff y hy0 hy_sum N
      have hsm : s (N + 1) * m (N + 1) = m (N + 1) ^ 2 := by
        dsimp only [m]; rcases le_total (s (N + 1)) 0 with hle | hge
        · rw [min_eq_left hle]; ring
        · rw [min_eq_right hge]; ring
      have hlin : m (N + 1) * (-s N + 2 * s (N + 1) - s (N + 1 + 1)) +
          2 * y N * m (N + 1) ^ 2 = 0 := by
        rw [← hsm, show m (N + 1) * (-s N + 2 * s (N + 1) - s (N + 1 + 1)) +
            2 * y N * (s (N + 1) * m (N + 1)) =
            m (N + 1) * (-s N + 2 * s (N + 1) - s (N + 1 + 1) + 2 * y N * s (N + 1)) by ring,
          hsd, mul_zero]
      have halg : (m (N + 1) - m N) * (s (N + 1) - s N) -
          m (N + 1) * (s (N + 1 + 1) - s (N + 1)) + m N * (s (N + 1) - s N) =
          m (N + 1) * (-s N + 2 * s (N + 1) - s (N + 1 + 1)) := by ring
      linarith [hlin, halg]
  have hterm_sq : ∀ i : ℕ, (m (i + 1) - m i) ^ 2 ≤ (m (i + 1) - m i) * (s (i + 1) - s i) := by
    intro i; dsimp only [m]
    rcases le_total (s (i + 1)) 0 with h1 | h1 <;> rcases le_total (s i) 0 with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;> nlinarith
  rcases sigmaDressed_bounded y hy0 hy_sum with ⟨B, hB⟩
  have hbnd0 : Tendsto
      (fun N ↦ (|B| + 1) * ‖sigmaDressed y hy0 hy_sum (N + 1) - sigmaDressed y hy0 hy_sum N‖)
      atTop (𝓝 0) := by
    simpa using (tendsto_sigmaDressed_succ_sub y hy0 hy_sum).norm.const_mul (|B| + 1)
  have hlim_bnd : Tendsto (fun N ↦ m N * (s (N + 1) - s N)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hmB : |m N| ≤ |B| + 1 := by
        dsimp only [m]; rcases le_total (s N) 0 with hle | hge
        · rw [min_eq_left hle]; exact (hB N).trans ((le_abs_self B).trans (by linarith))
        · rw [min_eq_right hge, abs_zero]; positivity
      exact mul_le_mul_of_nonneg_right hmB (abs_nonneg _)) hbnd0
  have hm_step : ∀ j : ℕ, m (j + 1) = m j := fun j ↦ by
    have hsq0 : (m (j + 1) - m j) ^ 2 ≤ 0 :=
      ge_of_tendsto hlim_bnd ((eventually_gt_atTop j).mono fun N hjN ↦ by
        have h1 := Finset.single_le_sum (f := fun i ↦ (m (i + 1) - m i) ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_range.2 hjN)
        have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) ↦ hterm_sq i
        have h3 : ∑ i ∈ Finset.range N, (-2 * y i * m (i + 1) ^ 2) ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ by nlinarith [hy0 i, sq_nonneg (m (i + 1))]
        linarith [hsum_id N])
    nlinarith [sq_nonneg (m (j + 1) - m j)]
  have hs_nonneg : ∀ n : ℕ, 0 ≤ s n := fun n ↦ by
    have hmn : m n = 0 := by induction n with | zero => exact hm0 | succ n ih => rw [hm_step n, ih]
    dsimp only [m] at hmn
    rcases le_total (s n) 0 with hle | hge
    · rw [min_eq_left hle] at hmn; linarith
    · exact hge
  have hs_ne_zero : ∀ n : ℕ, s n ≠ 0 := fun n ↦ by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      intro hsn1
      have hsd : -s n + 2 * s (n + 1) - s (n + 2) + 2 * y n * s (n + 1) = 0 :=
        sigmaDressed_second_diff y hy0 hy_sum n
      rw [hsn1] at hsd; exact ih (by linarith [hs_nonneg n, hs_nonneg (n + 2)])
  exact lt_of_le_of_ne (hs_nonneg k) (hs_ne_zero k).symm

/-- Antitonicity $\sigma^{\mathrm{dr}}_{i+1}(y) \le \sigma^{\mathrm{dr}}_i(y)$ of `sigmaDressed`. -/
theorem sigmaDressed_antitone (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) :
    Antitone (sigmaDressed y hy0 hy_sum) :=
  antitone_nat_of_succ_le fun i ↦ by
    have h := sigmaDressed_succ_sub y hy0 hy_sum i
    have hts : 0 ≤ ∑' k : ℕ, if i ≤ k then y k * sigmaDressed y hy0 hy_sum (k + 1) else 0 :=
      tsum_nonneg fun k ↦ by
        split_ifs
        · exact mul_nonneg (hy0 k) (sigmaDressed_pos y hy0 hy_sum (k + 1)).le
        · exact le_rfl
    linarith

/-- Upper bound $\sigma^{\mathrm{dr}}_k(y) \le 1$ for any nonnegative summable profile $y$. -/
theorem sigmaDressed_le_one (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (k : ℕ) :
    sigmaDressed y hy0 hy_sum k ≤ 1 :=
  sigmaDressed_zero y hy0 hy_sum ▸ sigmaDressed_antitone y hy0 hy_sum (Nat.zero_le k)

/-- Dressed hole current $j^{(l)\mathrm{hole}}_i(y)$ for a general nonnegative TBA profile $y$,
with $j^{(l)\mathrm{hole}}_0(y) = 0$ and $j^{(l)\mathrm{hole}}_{i+1}(y) = (G\kappa^{(l)})_i$. -/
noncomputable def holeCurrentDressedGen (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => dressingOp y hy0 hy_sum (fun k ↦ kappaBare l (k + 1)) (linearly_bounded_kappaBare l) i

/-- Definitional equality for `BoxBallSystem.holeCurrentDressedGen`. -/
lemma holeCurrentDressedGen_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l i : ℕ) :
    holeCurrentDressedGen y hy0 hy_sum l i = match i with
      | 0 => 0
      | k + 1 => dressingOp y hy0 hy_sum (fun m ↦ kappaBare l (m + 1))
          (linearly_bounded_kappaBare l) k := by rfl

@[simp, grind =] lemma holeCurrentDressedGen_zero_right (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l : ℕ) :
    holeCurrentDressedGen y hy0 hy_sum l 0 = 0 := by rfl

@[simp, grind =] lemma holeCurrentDressedGen_succ (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l i : ℕ) :
    holeCurrentDressedGen y hy0 hy_sum l (i + 1) =
      dressingOp y hy0 hy_sum (fun k ↦ kappaBare l (k + 1)) (linearly_bounded_kappaBare l) i := by
  rfl

/-- Specialization of `holeCurrentDressedGen` to $y_{1T}(z)$ equals `holeCurrent1T l z i`. -/
theorem holeCurrentDressedGen_y1T (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) (i : ℕ) :
    holeCurrentDressedGen (fun k ↦ y1T z (k + 1)) hy0 hy_sum l i = holeCurrent1T l z i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [holeCurrentDressedGen_succ,
      dressingOp_y1T_kappaBare l hz0 hz1 hy0 hy_sum (linearly_bounded_kappaBare l) i,
      holeCurrent1T_def]

/-- Dressed effective velocity
$v^{(l)}_i(y) = j^{(l)\mathrm{hole}}_i(y) / \sigma^{\mathrm{dr}}_i(y)$. -/
noncomputable def velDressed (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l i : ℕ) : ℝ :=
  holeCurrentDressedGen y hy0 hy_sum l i / sigmaDressed y hy0 hy_sum i

/-- Definitional equality for `BoxBallSystem.velDressed`. -/
lemma velDressed_def (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l i : ℕ) :
    velDressed y hy0 hy_sum l i =
      holeCurrentDressedGen y hy0 hy_sum l i / sigmaDressed y hy0 hy_sum i := by rfl

/-- Specialization of `velDressed` to $y_{1T}(z)$ equals `vel1T l z i`. -/
theorem velDressed_y1T (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hy0 : ∀ k, 0 ≤ y1T z (k + 1))
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y1T z (k + 1)) (i : ℕ) :
    velDressed (fun k ↦ y1T z (k + 1)) hy0 hy_sum l i = vel1T l z i := by
  rw [velDressed_def, holeCurrentDressedGen_y1T l hz0 hz1 hy0 hy_sum i,
    sigmaDressed_y1T hz0 hz1 hy0 hy_sum i, holeCurrent1T_def,
    mul_div_cancel_left₀ _ (sigma1T_pos hz0 hz1 i).ne']

/-- General-profile normal-mode partial derivative (`elem0`, line 923):
$\partial \sigma^{\mathrm{dr}}_{i+1} / \partial y_{j+1} =
-(GM)_{i,j} \sigma^{\mathrm{dr}}_{j+1}$. -/
theorem hasDerivAt_sigmaDressed_update (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (i j : ℕ) (hyj : 0 < y j) :
    HasDerivAt (fun t ↦ dressingOpUpdate y hy0 hy_sum j t (fun _ ↦ 1) linearly_bounded_one i)
      (-dressingGM y hy0 hy_sum i j * sigmaDressed y hy0 hy_sum (j + 1)) (y j) :=
  hasDerivAt_dressingOp_update y hy0 hy_sum j hyj (fun _ ↦ 1) linearly_bounded_one i

/-- General-profile normal-mode partial derivative (`elem`, line 928):
$\partial (\sigma^{\mathrm{dr}}_{i+1} v^{(l)}_{i+1}) / \partial y_{j+1} =
-(GM)_{i,j} \sigma^{\mathrm{dr}}_{j+1} v^{(l)}_{j+1}$. -/
theorem hasDerivAt_holeCurrentDressedGen_update (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    (l i j : ℕ) (hyj : 0 < y j) :
    HasDerivAt
      (fun t ↦ dressingOpUpdate y hy0 hy_sum j t (fun k ↦ kappaBare l (k + 1))
        (linearly_bounded_kappaBare l) i)
      (-dressingGM y hy0 hy_sum i j *
        (sigmaDressed y hy0 hy_sum (j + 1) * velDressed y hy0 hy_sum l (j + 1))) (y j) :=
  (hasDerivAt_dressingOp_update y hy0 hy_sum j hyj (fun k ↦ kappaBare l (k + 1))
    (linearly_bounded_kappaBare l) i).congr_deriv <| by
      rw [velDressed_def, mul_div_cancel₀ _ (sigmaDressed_pos y hy0 hy_sum (j + 1)).ne',
        holeCurrentDressedGen_succ]

/-! ### 2. Equation of State, Discrete Laplacian Inverse, and Normal-Mode Equivalence -/

/-- Boundary-normalized hole-density sequence $\tilde{\sigma}_0 = 1$, $\tilde{\sigma}_k = \sigma_k$
($k \ge 1$), enforcing $\sigma_0 = 1$ in the equation of state (`vf`, line 948). -/
def sigmaExt (σ : ℕ → ℝ) (k : ℕ) : ℝ := if k = 0 then 1 else σ k

/-- Definitional equality for `BoxBallSystem.sigmaExt`. -/
lemma sigmaExt_def (σ : ℕ → ℝ) (k : ℕ) : sigmaExt σ k = if k = 0 then 1 else σ k := by rfl

@[simp, grind =] lemma sigmaExt_zero (σ : ℕ → ℝ) : sigmaExt σ 0 = 1 := by rfl

@[simp, grind =] lemma sigmaExt_succ (σ : ℕ → ℝ) (k : ℕ) : sigmaExt σ (k + 1) = σ (k + 1) := by
  rfl

private lemma sigmaExt_eq_of_zero_eq_one {σ : ℕ → ℝ} (h0 : σ 0 = 1) (k : ℕ) :
    sigmaExt σ k = σ k := by cases k with | zero => exact h0.symm | succ _ => rfl

/-- Equation-of-state effective velocity (`vf`, line 946):
$v^{(l)\mathrm{eos}}_i(\sigma) = \sum_{k=1}^{\min(l,i)} \frac{\sigma_l}{\sigma_{k-1}\sigma_k}$
with $\sigma_0 = 1$. -/
noncomputable def velEOS (l : ℕ) (σ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (min l i), sigmaExt σ l / (sigmaExt σ (k - 1) * sigmaExt σ k)

/-- Definitional equality for `BoxBallSystem.velEOS`. -/
lemma velEOS_def (l : ℕ) (σ : ℕ → ℝ) (i : ℕ) :
    velEOS l σ i =
      ∑ k ∈ Finset.Icc 1 (min l i), sigmaExt σ l / (sigmaExt σ (k - 1) * sigmaExt σ k) := by rfl

@[simp, grind =] lemma velEOS_zero_left (σ : ℕ → ℝ) (i : ℕ) : velEOS 0 σ i = 0 := by
  simp [velEOS_def]

@[simp, grind =] lemma velEOS_zero_right (l : ℕ) (σ : ℕ → ℝ) : velEOS l σ 0 = 0 := by
  simp [velEOS_def]

/-- Equation-of-state hole current (`eq:j_hole_sigma`, line 951):
$j^{(l)\mathrm{hole}}_i(\sigma) = \sum_{k=1}^{\min(l,i)}
\frac{\sigma_i \sigma_l}{\sigma_{k-1}\sigma_k}$ with $\sigma_0 = 1$. -/
noncomputable def holeCurrentEOS (l : ℕ) (σ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (min l i), σ i * sigmaExt σ l / (sigmaExt σ (k - 1) * sigmaExt σ k)

/-- Definitional equality for `BoxBallSystem.holeCurrentEOS`. -/
lemma holeCurrentEOS_def (l : ℕ) (σ : ℕ → ℝ) (i : ℕ) :
    holeCurrentEOS l σ i =
      ∑ k ∈ Finset.Icc 1 (min l i),
        σ i * sigmaExt σ l / (sigmaExt σ (k - 1) * sigmaExt σ k) := by rfl

@[simp, grind =] lemma holeCurrentEOS_zero_left (σ : ℕ → ℝ) (i : ℕ) :
    holeCurrentEOS 0 σ i = 0 := by simp [holeCurrentEOS_def]

@[simp, grind =] lemma holeCurrentEOS_zero_right (l : ℕ) (σ : ℕ → ℝ) :
    holeCurrentEOS l σ 0 = 0 := by simp [holeCurrentEOS_def]

/-- Factorization $j^{(l)\mathrm{hole}}_i(\sigma) = \sigma_i v^{(l)\mathrm{eos}}_i(\sigma)$. -/
theorem holeCurrentEOS_eq_mul_velEOS (l : ℕ) (σ : ℕ → ℝ) (i : ℕ) :
    holeCurrentEOS l σ i = σ i * velEOS l σ i := by
  rw [holeCurrentEOS_def, velEOS_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Agreement of `velEOS` on $\sigma_{1T}(z)$ with `vel1T l z i` for $0 \le z < 1$. -/
theorem velEOS_sigma1T (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i : ℕ) :
    velEOS l (sigma1T z) i = vel1T l z i := by
  rw [velEOS_def, vel1T_eq_sum_sigma l hz0 hz1 i]
  have h0 := sigma1T_zero hz1.ne (by linarith)
  exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [sigmaExt_eq_of_zero_eq_one h0]

/-- Agreement of `holeCurrentEOS` on $\sigma_{1T}(z)$ with `holeCurrent1T l z i` for
$0 \le z < 1$. -/
theorem holeCurrentEOS_sigma1T (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i : ℕ) :
    holeCurrentEOS l (sigma1T z) i = holeCurrent1T l z i := by
  rw [holeCurrentEOS_eq_mul_velEOS, velEOS_sigma1T l hz0 hz1 i, holeCurrent1T_def]

private lemma velEOS_succ_sub (l : ℕ) (σ : ℕ → ℝ) (m : ℕ) :
    velEOS l σ (m + 1) - velEOS l σ m =
      if m + 1 ≤ l then sigmaExt σ l / (sigmaExt σ m * sigmaExt σ (m + 1)) else 0 := by
  rw [velEOS_def, velEOS_def]
  by_cases hml : m + 1 ≤ l
  · simp only [hml, ↓reduceIte, min_eq_right hml, min_eq_right (by omega : m ≤ l)]
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) from by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.add_sub_cancel, add_sub_cancel_right]
  · simp only [hml, ↓reduceIte, min_eq_left (by omega : l ≤ m + 1),
      min_eq_left (by omega : l ≤ m), sub_self]

private lemma sum_range_mul_second_diff {f : ℕ → ℝ} (hf0 : f 0 = 0) (D : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, f (m + 1) * (D m - D (m + 1)) =
      (∑ m ∈ Finset.range N, (f (m + 1) - f m) * D m) - f N * D N := by
  induction N with
  | zero => simp [hf0]
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

/-- General-profile equation-of-state theorem (`vf` & `eq:j_hole_sigma`): for **any** nonnegative
summable TBA profile $y$, $(G\kappa^{(l)})_i = j^{(l)\mathrm{hole}}_i(\sigma^{\mathrm{dr}}(y))$. -/
theorem holeCurrentDressedGen_eq_holeCurrentEOS (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l i : ℕ) :
    holeCurrentDressedGen y hy0 hy_sum l i =
      holeCurrentEOS l (sigmaDressed y hy0 hy_sum) i := by
  cases i with
  | zero => simp
  | succ i =>
    cases l with
    | zero =>
      rw [holeCurrentDressedGen_succ, holeCurrentEOS_zero_left]
      exact dressingOp_congr hy0 hy0 hy_sum hy_sum (fun _ ↦ rfl) (linearly_bounded_kappaBare 0)
        ⟨0, fun k ↦ by simp⟩ (fun k ↦ kappaBare_zero_left (k + 1)) i |>.trans
        (dressingOp_zero y hy0 hy_sum _ i)
    | succ l =>
      let s := sigmaDressed y hy0 hy_sum
      have hs0 : s 0 = 1 := rfl
      have hs_pos : ∀ n, 0 < s n := sigmaDressed_pos y hy0 hy_sum
      let V : ℕ → ℝ := velEOS (l + 1) s
      let u : ℕ → ℝ := holeCurrentEOS (l + 1) s
      have hu_eq : ∀ n, u n = s n * V n := holeCurrentEOS_eq_mul_velEOS (l + 1) s
      have hterm0 : ∀ k, 0 ≤ sigmaExt s (l + 1) / (sigmaExt s (k - 1) * sigmaExt s k) := fun k ↦ by
        simp_rw [sigmaExt_eq_of_zero_eq_one hs0]
        exact div_nonneg (hs_pos _).le (mul_nonneg (hs_pos _).le (hs_pos _).le)
      have hV_nonneg : ∀ n, 0 ≤ V n := fun n ↦ by
        dsimp only [V]; rw [velEOS_def]; exact Finset.sum_nonneg fun k _ ↦ hterm0 k
      have hV_le : ∀ n, V n ≤ V (l + 1) := fun n ↦ by
        dsimp only [V]; rw [velEOS_def, velEOS_def, min_self]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ hterm0 k
        simp only [Finset.mem_Icc] at hk ⊢; exact ⟨hk.1, hk.2.trans (min_le_left _ _)⟩
      have hu_bd : ∃ C, ∀ k, |u (k + 1)| ≤ C * (k + 1) :=
        ⟨V (l + 1), fun k ↦ by
          rw [hu_eq, abs_of_nonneg (mul_nonneg (hs_pos _).le (hV_nonneg _))]
          exact (mul_le_mul (sigmaDressed_le_one y hy0 hy_sum _) (hV_le _) (hV_nonneg _)
            zero_le_one).trans (by nlinarith [hV_nonneg (l + 1)])⟩
      have hu_sdiff : ∀ m : ℕ, -u m + 2 * u (m + 1) - u (m + 2) + 2 * y m * u (m + 1) =
          if m = l then 1 else 0 := fun m ↦ by
        have hsd : -s m + 2 * s (m + 1) - s (m + 2) + 2 * y m * s (m + 1) = 0 :=
          sigmaDressed_second_diff y hy0 hy_sum m
        have hsplit : -u m + 2 * u (m + 1) - u (m + 2) + 2 * y m * u (m + 1) =
            (-s m + 2 * s (m + 1) - s (m + 2) + 2 * y m * s (m + 1)) * V (m + 1) +
              (s m * (V (m + 1) - V m) - s (m + 2) * (V (m + 2) - V (m + 1))) := by
          simp only [hu_eq]; ring
        rw [hsplit, hsd, zero_mul, zero_add]
        have hv1 := velEOS_succ_sub (l + 1) s m
        have hv2 := velEOS_succ_sub (l + 1) s (m + 1)
        simp_rw [sigmaExt_eq_of_zero_eq_one hs0] at hv1 hv2
        change s m * (velEOS (l + 1) s (m + 1) - velEOS (l + 1) s m) -
          s (m + 2) * (velEOS (l + 1) s (m + 2) - velEOS (l + 1) s (m + 1)) = _
        rw [hv1, hv2]
        have hsm := (hs_pos m).ne'; have hsm1 := (hs_pos (m + 1)).ne'
        have hsm2 := (hs_pos (m + 2)).ne'
        by_cases hlt : m < l
        · simp only [show m + 1 ≤ l + 1 by omega, show m + 1 + 1 ≤ l + 1 by omega,
            show m ≠ l by omega, ↓reduceIte]; field_simp; ring
        · by_cases heq : m = l
          · subst heq; simp only [le_refl, show ¬ (m + 1 + 1 ≤ m + 1) by omega, ↓reduceIte]
            field_simp; ring
          · simp only [show ¬ (m + 1 ≤ l + 1) by omega, show ¬ (m + 1 + 1 ≤ l + 1) by omega,
              heq, ↓reduceIte]; ring
      symm; rw [holeCurrentDressedGen_succ]
      refine dressingOp_left_inv y hy0 hy_sum _ (linearly_bounded_kappaBare (l + 1))
        (fun k ↦ u (k + 1)) hu_bd (fun j ↦ ?_) i
      let f : ℕ → ℝ := fun n ↦ ((min (j + 1) n : ℕ) : ℝ)
      let D : ℕ → ℝ := fun m ↦ u (m + 1) - u m
      have hsumm := summable_kernelM_mul_linearly_bounded y hy0 hy_sum (fun k ↦ u (k + 1)) hu_bd j
      have hfin : ∀ N : ℕ, max (j + 1) (l + 1) ≤ N →
          u (j + 1) - ((j : ℝ) + 1) * (s (N + 1) - s N) * V (l + 1) +
            ∑ m ∈ Finset.range N, kernelM (j + 1) (m + 1) * y m * u (m + 1) =
            kappaBare (l + 1) (j + 1) := fun N hN ↦ by
        have hjN : j + 1 ≤ N := (le_max_left _ _).trans hN
        have hlN : l + 1 ≤ N := (le_max_right _ _).trans hN
        have hsum1 : ∑ m ∈ Finset.range N,
            (f (m + 1) * (D m - D (m + 1)) + kernelM (j + 1) (m + 1) * y m * u (m + 1)) =
            ∑ m ∈ Finset.range N, f (m + 1) * (if m = l then 1 else 0) :=
          Finset.sum_congr rfl fun m _ ↦ by
            have hm_id := hu_sdiff m
            rw [kernelM_def (j + 1) (m + 1)]; dsimp only [D]
            linear_combination f (m + 1) * hm_id
        rw [Finset.sum_add_distrib,
          sum_range_mul_second_diff (by dsimp only [f]; simp) D N] at hsum1
        have htel : ∑ m ∈ Finset.range N, (f (m + 1) - f m) * D m = u (j + 1) := by
          rw [← Finset.sum_range_add_sum_Ico _ hjN]
          have hIco : ∑ m ∈ Finset.Ico (j + 1) N, (f (m + 1) - f m) * D m = 0 :=
            Finset.sum_eq_zero fun m hm ↦ by
              have hjm : j + 1 ≤ m := (Finset.mem_Ico.1 hm).1
              dsimp only [f]
              rw [min_eq_left (by omega : j + 1 ≤ m + 1), min_eq_left hjm, sub_self, zero_mul]
          have h1 : ∑ m ∈ Finset.range (j + 1), (f (m + 1) - f m) * D m =
              ∑ m ∈ Finset.range (j + 1), (u (m + 1) - u m) :=
            Finset.sum_congr rfl fun m hm ↦ by
              have hmj : m < j + 1 := Finset.mem_range.1 hm
              dsimp only [f]
              rw [min_eq_right (by omega : m + 1 ≤ j + 1), min_eq_right hmj.le]
              push_cast; dsimp only [D]; ring
          rw [h1, Finset.sum_range_sub u (j + 1), show u 0 = 0 by simp [u], hIco]; ring
        have hbnd_N : f N * D N = ((j : ℝ) + 1) * (s (N + 1) - s N) * V (l + 1) := by
          have hfN : f N = (j : ℝ) + 1 := by dsimp only [f]; rw [min_eq_left hjN]; push_cast; rfl
          have hVN1 : V (N + 1) = V (l + 1) := by
            dsimp only [V]; rw [velEOS_def, velEOS_def,
              min_eq_left (by omega : l + 1 ≤ N + 1), min_self]
          have hVN : V N = V (l + 1) := by
            dsimp only [V]; rw [velEOS_def, velEOS_def, min_eq_left hlN, min_self]
          rw [hfN]; dsimp only [D]; rw [hu_eq, hu_eq, hVN1, hVN]; ring
        have hrhs : ∑ m ∈ Finset.range N, f (m + 1) * (if m = l then 1 else 0) =
            kappaBare (l + 1) (j + 1) := by
          rw [Finset.sum_eq_single l (fun m _ hml ↦ by simp [hml])
            (fun hnl ↦ (hnl (Finset.mem_range.2 (by omega))).elim)]
          dsimp only [f]; rw [kappaBare_def, min_comm]; simp
        rw [htel, hbnd_N, hrhs] at hsum1; linarith
      have h0 : Tendsto (fun N ↦ ((j : ℝ) + 1) * (s (N + 1) - s N) * V (l + 1)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          ((tendsto_sigmaDressed_succ_sub y hy0 hy_sum).const_mul
            ((j : ℝ) + 1)).mul_const (V (l + 1))
      have hlim_lhs : Tendsto (fun N ↦
          u (j + 1) - ((j : ℝ) + 1) * (s (N + 1) - s N) * V (l + 1) +
            ∑ m ∈ Finset.range N, kernelM (j + 1) (m + 1) * y m * u (m + 1)) atTop
          (𝓝 (u (j + 1) + ∑' m, kernelM (j + 1) (m + 1) * y m * u (m + 1))) := by
        simpa only [sub_zero] using (tendsto_const_nhds.sub h0).add hsumm.hasSum.tendsto_sum_nat
      exact tendsto_nhds_unique hlim_lhs
        (tendsto_const_nhds.congr' ((eventually_ge_atTop (max (j + 1) (l + 1))).mono fun N hN ↦
          (hfin N hN).symm))

/-- General-profile equation-of-state velocity identity (`vf`):
$v^{(l)}_i(y) = v^{(l)\mathrm{eos}}_i(\sigma^{\mathrm{dr}}(y))$. -/
theorem velDressed_eq_velEOS (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l i : ℕ) :
    velDressed y hy0 hy_sum l i = velEOS l (sigmaDressed y hy0 hy_sum) i := by
  rw [velDressed_def, holeCurrentDressedGen_eq_holeCurrentEOS, holeCurrentEOS_eq_mul_velEOS,
    mul_div_cancel_left₀ _ (sigmaDressed_pos y hy0 hy_sum i).ne']

/-- Explicit equation-of-state formula
$(GM)_{i,j} = 2 j^{(j+1)\mathrm{hole}}_{i+1}(\sigma^{\mathrm{dr}}(y))$. -/
theorem dressingGM_eq_two_mul_holeCurrentEOS (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i j : ℕ) :
    dressingGM y hy0 hy_sum i j =
      2 * holeCurrentEOS (j + 1) (sigmaDressed y hy0 hy_sum) (i + 1) := by
  have h2k : ∃ C, ∀ k, |2 * kappaBare (j + 1) (k + 1)| ≤ C * (k + 1) :=
    ⟨2, fun k ↦ by
      rw [abs_mul, abs_of_nonneg zero_le_two, kappaBare_def, abs_of_nonneg (Nat.cast_nonneg _)]
      have hm : ((min (k + 1) (j + 1) : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast min_le_left _ _
      linarith⟩
  rw [dressingGM_eq_dressingOp y hy0 hy_sum i j (linearly_bounded_kernelM j),
    dressingOp_congr hy0 hy0 hy_sum hy_sum (fun _ ↦ rfl) _ h2k
      (fun k ↦ kernelM_eq_two_mul_kappaBare (k + 1) (j + 1)) i,
    dressingOp_const_mul y hy0 hy_sum 2 _ (linearly_bounded_kappaBare (j + 1)) h2k i,
    ← holeCurrentDressedGen_succ, holeCurrentDressedGen_eq_holeCurrentEOS]

/-- Strict positivity $(GM)_{i,j} > 0$ for every nonnegative summable profile $y$. -/
theorem dressingGM_pos (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i j : ℕ) :
    0 < dressingGM y hy0 hy_sum i j := by
  rw [dressingGM_eq_two_mul_holeCurrentEOS, holeCurrentEOS_def]
  have hs0 : sigmaDressed y hy0 hy_sum 0 = 1 := rfl
  have hs_pos := sigmaDressed_pos y hy0 hy_sum
  refine mul_pos zero_lt_two (Finset.sum_pos (fun k _ ↦ ?_)
    ⟨1, Finset.mem_Icc.2 ⟨le_rfl, le_min (Nat.succ_pos j) (Nat.succ_pos i)⟩⟩)
  simp_rw [sigmaExt_eq_of_zero_eq_one hs0]
  exact div_pos (mul_pos (hs_pos _) (hs_pos _)) (mul_pos (hs_pos _) (hs_pos _))

/-- Uniform upper bound $(GM)_{i,j} \le M_{i+1,j+1} = 2\min(i+1, j+1)$. -/
theorem dressingGM_le_kernelM (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i j : ℕ) :
    dressingGM y hy0 hy_sum i j ≤ kernelM (i + 1) (j + 1) := by
  have heq := dressingOp_add_kernelM_tsum y hy0 hy_sum (fun k ↦ kernelM (k + 1) (j + 1))
    (linearly_bounded_kernelM j) i
  rw [← dressingGM_eq_dressingOp y hy0 hy_sum i j (linearly_bounded_kernelM j)] at heq
  have hts : 0 ≤ ∑' k : ℕ, kernelM (i + 1) (k + 1) * y k *
      dressingOp y hy0 hy_sum (fun m ↦ kernelM (m + 1) (j + 1)) (linearly_bounded_kernelM j) k :=
    tsum_nonneg fun k ↦ by
      rw [← dressingGM_eq_dressingOp y hy0 hy_sum k j (linearly_bounded_kernelM j)]
      exact mul_nonneg (mul_nonneg (kernelM_nonneg' _ _) (hy0 k))
        (dressingGM_pos y hy0 hy_sum k j).le
  linarith

private lemma dressingGM_le_left (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i j : ℕ) :
    dressingGM y hy0 hy_sum i j ≤ 2 * ((i : ℝ) + 1) :=
  (dressingGM_le_kernelM y hy0 hy_sum i j).trans (kernelM_le_left i j)

/-- Infinite-matrix product $(P Q)_{i,j} = \sum_{k=0}^\infty P_{i,k} Q_{k,j}$. -/
noncomputable def infMatMul (P Q : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := ∑' k : ℕ, P i k * Q k j

/-- Definitional equality for `BoxBallSystem.infMatMul`. -/
lemma infMatMul_def (P Q : ℕ → ℕ → ℝ) (i j : ℕ) :
    infMatMul P Q i j = ∑' k : ℕ, P i k * Q k j := by rfl

/-- Infinite-matrix transpose $(P^t)_{i,j} = P_{j,i}$. -/
def infMatTranspose (P : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := P j i

/-- Definitional equality for `BoxBallSystem.infMatTranspose`. -/
lemma infMatTranspose_def (P : ℕ → ℕ → ℝ) (i j : ℕ) : infMatTranspose P i j = P j i := by rfl

/-- Infinite diagonal matrix $\mathrm{diag}(d)_{i,j} = \delta_{i,j} d_i$. -/
def infDiag (d : ℕ → ℝ) (i j : ℕ) : ℝ := if i = j then d i else 0

/-- Definitional equality for `BoxBallSystem.infDiag`. -/
lemma infDiag_def (d : ℕ → ℝ) (i j : ℕ) : infDiag d i j = if i = j then d i else 0 := by rfl

/-- Symmetric tridiagonal discrete negative Laplacian $(M^{-1})_{i,j}$ inverting
$M_{i+1,j+1} = 2\min(i+1, j+1)$ (`vsig`, `AMM`, lines 974, 1067). -/
noncomputable def kernelMInv (i j : ℕ) : ℝ :=
  if i = j then 1 else if i + 1 = j ∨ j + 1 = i then -1 / 2 else 0

/-- Definitional equality for `BoxBallSystem.kernelMInv`. -/
lemma kernelMInv_def (i j : ℕ) :
    kernelMInv i j = if i = j then 1 else if i + 1 = j ∨ j + 1 = i then -1 / 2 else 0 := by rfl

/-- Symmetry $(M^{-1})_{i,j} = (M^{-1})_{j,i}$. -/
theorem kernelMInv_comm (i j : ℕ) : kernelMInv i j = kernelMInv j i := by
  rw [kernelMInv_def, kernelMInv_def]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, or_comm]

private lemma sum_range_kernelMInv_mul_kernelM (i k : ℕ) :
    ∑ j ∈ Finset.range (i + 2), kernelMInv i j * kernelM (j + 1) (k + 1) =
      if i = k then 1 else 0 := by
  cases i with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h00 : kernelMInv 0 0 = 1 := by rw [kernelMInv_def]; simp
    have h01 : kernelMInv 0 1 = -1 / 2 := by rw [kernelMInv_def]; simp
    rw [h00, h01, kernelM_def, kernelM_def, min_eq_left (by omega : 1 ≤ k + 1), Nat.cast_one]
    cases k with
    | zero => simp; ring
    | succ k =>
      rw [min_eq_left (by omega : 2 ≤ k + 1 + 1)]
      have h0k : (if 0 = k + 1 then (1 : ℝ) else 0) = 0 := by simp
      rw [h0k]; push_cast; ring
  | succ r =>
    have hsub : ({r, r + 1, r + 2} : Finset ℕ) ⊆ Finset.range (r + 3) := fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      exact Finset.mem_range.2 (by omega)
    rw [← Finset.sum_subset hsub (fun j _ hnj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnj
      have hz : kernelMInv (r + 1) j = 0 := by
        rw [kernelMInv_def]
        simp [Ne.symm hnj.2.1, show r + 1 + 1 ≠ j by omega, hnj.1]
      rw [hz, zero_mul])]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have hk0 : kernelMInv (r + 1) r = -1 / 2 := by rw [kernelMInv_def]; simp
    have hk1 : kernelMInv (r + 1) (r + 1) = 1 := by rw [kernelMInv_def]; simp
    have hk2 : kernelMInv (r + 1) (r + 2) = -1 / 2 := by rw [kernelMInv_def]; simp
    rw [hk0, hk1, hk2, kernelM_def, kernelM_def, kernelM_def]
    by_cases hlt : k < r + 1
    · simp only [show r + 1 ≠ k by omega, ↓reduceIte, min_eq_right (by omega : k + 1 ≤ r + 1),
        min_eq_right (by omega : k + 1 ≤ r + 1 + 1),
        min_eq_right (by omega : k + 1 ≤ r + 2 + 1)]; ring
    · by_cases heq : r + 1 = k
      · subst heq
        simp only [↓reduceIte, min_eq_left (by omega : r + 1 ≤ r + 1 + 1), min_self,
          min_eq_right (by omega : r + 1 + 1 ≤ r + 2 + 1)]; push_cast; ring
      · simp only [heq, ↓reduceIte, min_eq_left (by omega : r + 1 ≤ k + 1),
          min_eq_left (by omega : r + 1 + 1 ≤ k + 1),
          min_eq_left (by omega : r + 2 + 1 ≤ k + 1)]; push_cast; ring

/-- Left-inverse identity $M^{-1} M = \mathrm{Id}$ (`vsig`, `AMM`). -/
theorem infMatMul_kernelMInv_kernelM (i k : ℕ) :
    infMatMul kernelMInv (fun a b ↦ kernelM (a + 1) (b + 1)) i k = infDiag (fun _ ↦ 1) i k := by
  rw [infMatMul_def, infDiag_def,
    tsum_eq_sum (s := Finset.range (i + 2)) fun j hj ↦ by
      have hge : i + 2 ≤ j := by simpa [Finset.mem_range] using hj
      have hz : kernelMInv i j = 0 := by
        rw [kernelMInv_def]; simp [show i ≠ j by omega, show i + 1 ≠ j by omega,
          show j + 1 ≠ i by omega]
      rw [hz, zero_mul]]
  exact sum_range_kernelMInv_mul_kernelM i k

/-- Right-inverse identity $M M^{-1} = \mathrm{Id}$ (`vsig`, `AMM`). -/
theorem infMatMul_kernelM_kernelMInv (i k : ℕ) :
    infMatMul (fun a b ↦ kernelM (a + 1) (b + 1)) kernelMInv i k = infDiag (fun _ ↦ 1) i k := by
  have hd : infDiag (fun _ : ℕ ↦ (1 : ℝ)) k i = infDiag (fun _ ↦ 1) i k := by
    simp [infDiag_def, eq_comm]
  rw [← hd, ← infMatMul_kernelMInv_kernelM k i, infMatMul_def, infMatMul_def]
  exact tsum_congr fun j ↦ by rw [kernelM_comm, kernelMInv_comm, mul_comm]

/-- Injectivity of the TBA kernel $M_{i+1,k+1} = 2\min(i+1, k+1)$ on $\ell^1(\mathbb{N})$. -/
theorem kernelM_tsum_injective {u : ℕ → ℝ} (hu : Summable u)
    (h0 : ∀ i, ∑' k : ℕ, kernelM (i + 1) (k + 1) * u k = 0) (k : ℕ) :
    u k = 0 := by
  have hrow : ∀ j : ℕ, Summable fun m : ℕ ↦ kernelM (j + 1) (m + 1) * u m := fun j ↦
    .of_norm_bounded (hu.abs.mul_left (2 * ((j : ℝ) + 1))) fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernelM_nonneg' _ _)]
      exact mul_le_mul_of_nonneg_right (kernelM_le_left j m) (abs_nonneg _)
  have hlhs : ∑ j ∈ Finset.range (k + 2),
      kernelMInv k j * ∑' m : ℕ, kernelM (j + 1) (m + 1) * u m = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, mul_zero]
  have hexch : ∑ j ∈ Finset.range (k + 2),
      kernelMInv k j * ∑' m : ℕ, kernelM (j + 1) (m + 1) * u m = u k := by
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.range (k + 2)) ↦ tsum_mul_left.symm),
      ← Summable.tsum_finsetSum (fun j _ ↦ (hrow j).mul_left (kernelMInv k j))]
    have h2 : (∑' m : ℕ, ∑ j ∈ Finset.range (k + 2),
        kernelMInv k j * (kernelM (j + 1) (m + 1) * u m)) =
        ∑' m : ℕ, (if k = m then 1 else 0) * u m := tsum_congr fun m ↦ by
      rw [show (∑ j ∈ Finset.range (k + 2), kernelMInv k j * (kernelM (j + 1) (m + 1) * u m)) =
          (∑ j ∈ Finset.range (k + 2), kernelMInv k j * kernelM (j + 1) (m + 1)) * u m from by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
        sum_range_kernelMInv_mul_kernelM]
    rw [h2, tsum_eq_single k fun m hmk ↦ by simp [Ne.symm hmk]]; simp
  linarith

/-- Injectivity of $GM$ on $\ell^1(\mathbb{N})$ for any nonnegative summable profile $y$. -/
theorem dressingGM_tsum_injective (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k)
    {u : ℕ → ℝ} (hu : Summable u)
    (h0 : ∀ i, ∑' j : ℕ, dressingGM y hy0 hy_sum i j * u j = 0) (j : ℕ) :
    u j = 0 := by
  refine kernelM_tsum_injective hu (fun i ↦ ?_) j
  have hgm_row : ∀ r : ℕ, Summable fun m : ℕ ↦ dressingGM y hy0 hy_sum r m * u m := fun r ↦
    .of_norm_bounded (hu.abs.mul_left (2 * ((r : ℝ) + 1))) fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dressingGM_pos y hy0 hy_sum r m)]
      exact mul_le_mul_of_nonneg_right (dressingGM_le_left y hy0 hy_sum r m) (abs_nonneg _)
  let F : ℕ → ℕ → ℝ := fun r m ↦
    kernelM (i + 1) (r + 1) * y r * dressingGM y hy0 hy_sum r m * u m
  have hy1 : Summable fun r : ℕ ↦ ((r : ℝ) + 1) * y r :=
    .of_nonneg_of_le (fun r ↦ mul_nonneg (by positivity) (hy0 r))
      (fun r ↦ mul_le_mul_of_nonneg_right (by nlinarith) (hy0 r)) hy_sum
  have hF_dom : Summable fun p : ℕ × ℕ ↦
      (4 * ((i : ℝ) + 1) * (((p.1 : ℝ) + 1) * y p.1)) * |u p.2| :=
    summable_mul_of_summable_norm (hy1.mul_left (4 * ((i : ℝ) + 1))).norm hu.abs.norm
  have hF_unc : Summable (Function.uncurry F) :=
    .of_norm_bounded hF_dom fun p ↦ by
      dsimp only [Function.uncurry, F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (kernelM_nonneg' _ _),
        abs_of_nonneg (hy0 p.1), abs_of_pos (dressingGM_pos y hy0 hy_sum p.1 p.2)]
      have hprod : kernelM (i + 1) (p.1 + 1) * y p.1 * dressingGM y hy0 hy_sum p.1 p.2 ≤
          4 * ((i : ℝ) + 1) * (((p.1 : ℝ) + 1) * y p.1) :=
        (mul_le_mul (mul_le_mul_of_nonneg_right (kernelM_le_left i p.1) (hy0 p.1))
          (dressingGM_le_left y hy0 hy_sum p.1 p.2)
          (dressingGM_pos y hy0 hy_sum p.1 p.2).le
          (mul_nonneg (by positivity) (hy0 p.1))).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
  have hF_row : ∀ r : ℕ, Summable (F r) := fun r ↦
    ((hgm_row r).mul_left (kernelM (i + 1) (r + 1) * y r)).congr fun m ↦ by dsimp only [F]; ring
  have hF_col : ∀ m : ℕ, Summable fun r : ℕ ↦ F r m := fun m ↦
    ((summable_kernelM_mul_linearly_bounded y hy0 hy_sum _
      (dressingOp_linearly_bounded y hy0 hy_sum (fun k ↦ kernelM (k + 1) (m + 1))
        (linearly_bounded_kernelM m)) i).mul_right (u m)).congr fun r ↦ by
      dsimp only [F]; rw [← dressingGM_eq_dressingOp y hy0 hy_sum r m (linearly_bounded_kernelM m)]
  have hcol_sum : ∀ m : ℕ, dressingGM y hy0 hy_sum i m * u m + ∑' r : ℕ, F r m =
      kernelM (i + 1) (m + 1) * u m := fun m ↦ by
    have heq := dressingOp_add_kernelM_tsum y hy0 hy_sum (fun k ↦ kernelM (k + 1) (m + 1))
      (linearly_bounded_kernelM m) i
    have hts : (∑' r : ℕ, F r m) =
        (∑' r : ℕ, kernelM (i + 1) (r + 1) * y r *
          dressingOp y hy0 hy_sum (fun k ↦ kernelM (k + 1) (m + 1))
            (linearly_bounded_kernelM m) r) * u m := by
      rw [← tsum_mul_right]; refine tsum_congr fun r ↦ ?_
      dsimp only [F]; rw [← dressingGM_eq_dressingOp y hy0 hy_sum r m (linearly_bounded_kernelM m)]
    rw [hts, dressingGM_eq_dressingOp y hy0 hy_sum i m (linearly_bounded_kernelM m)]
    linear_combination u m * heq
  have hrow_sum : ∀ r : ℕ, ∑' m : ℕ, F r m = 0 := fun r ↦ by
    rw [show (∑' m : ℕ, F r m) =
        kernelM (i + 1) (r + 1) * y r * ∑' m : ℕ, dressingGM y hy0 hy_sum r m * u m from
      (tsum_congr fun m ↦ by dsimp only [F]; ring).trans tsum_mul_left, h0 r, mul_zero]
  have hfub := hF_unc.tsum_comm' hF_row hF_col
  have hsum_col : Summable fun m : ℕ ↦ ∑' r : ℕ, F r m :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ ‖F p.2 p.1‖) (fun _ ↦ norm_nonneg _)).1
      ((Equiv.prodComm ℕ ℕ).summable_iff.1 hF_unc.norm) |>.2 |> fun h ↦
        .of_norm_bounded h fun m ↦ norm_tsum_le_tsum_norm (hF_col m).norm
  calc
    (∑' m : ℕ, kernelM (i + 1) (m + 1) * u m)
        = ∑' m : ℕ, (dressingGM y hy0 hy_sum i m * u m + ∑' r : ℕ, F r m) :=
      tsum_congr fun m ↦ (hcol_sum m).symm
    _ = (∑' m : ℕ, dressingGM y hy0 hy_sum i m * u m) + ∑' m : ℕ, ∑' r : ℕ, F r m :=
      (hgm_row i).tsum_add hsum_col
    _ = 0 + ∑' r : ℕ, ∑' m : ℕ, F r m := by rw [h0 i, hfub]
    _ = 0 := by simp [hrow_sum]

/-- Tangent-space equivalence between the Euler conservation law
$\partial_{t_l}\sigma_i + \partial_x(\sigma_i v^{(l)}_i) = 0$ (`conserv`, line 912) and
normal-mode advection $\partial_{t_l} y_j + v^{(l)}_j \partial_x y_j = 0$ (`normal`, line 934)
for $\ell^1$-weighted tangent variations $(\partial_{t_l} y, \partial_x y)$. -/
theorem euler_conservation_iff_normal_mode (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (l : ℕ)
    (dyt dyx : ℕ → ℝ) (hdyt : Summable dyt)
    (hdyx : Summable fun j : ℕ ↦ velDressed y hy0 hy_sum l (j + 1) * dyx j) :
    (∀ i : ℕ,
      -(∑' j : ℕ, dressingGM y hy0 hy_sum i j * sigmaDressed y hy0 hy_sum (j + 1) * dyt j) +
      -(∑' j : ℕ, dressingGM y hy0 hy_sum i j *
          (sigmaDressed y hy0 hy_sum (j + 1) * velDressed y hy0 hy_sum l (j + 1)) * dyx j) = 0) ↔
      ∀ j : ℕ, dyt j + velDressed y hy0 hy_sum l (j + 1) * dyx j = 0 := by
  let s := sigmaDressed y hy0 hy_sum
  let v := fun j : ℕ ↦ velDressed y hy0 hy_sum l (j + 1)
  have hgm_s : ∀ i j : ℕ, dressingGM y hy0 hy_sum i j * s (j + 1) ≤ 2 * ((i : ℝ) + 1) :=
    fun i j ↦ (mul_le_of_le_one_right (dressingGM_pos y hy0 hy_sum i j).le
      (sigmaDressed_le_one y hy0 hy_sum (j + 1))).trans (dressingGM_le_left y hy0 hy_sum i j)
  have hu_sum : Summable fun j : ℕ ↦ s (j + 1) * (dyt j + v j * dyx j) :=
    .of_norm_bounded (hdyt.add hdyx).abs fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sigmaDressed_pos y hy0 hy_sum (j + 1))]
      exact mul_le_of_le_one_left (abs_nonneg _) (sigmaDressed_le_one y hy0 hy_sum (j + 1))
  have hrow1 : ∀ i : ℕ, Summable fun j : ℕ ↦ dressingGM y hy0 hy_sum i j * s (j + 1) * dyt j :=
    fun i ↦ .of_norm_bounded (hdyt.abs.mul_left (2 * ((i : ℝ) + 1))) fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (dressingGM_pos y hy0 hy_sum i j),
        abs_of_pos (sigmaDressed_pos y hy0 hy_sum (j + 1))]
      exact mul_le_mul_of_nonneg_right (hgm_s i j) (abs_nonneg _)
  have hrow2 : ∀ i : ℕ,
      Summable fun j : ℕ ↦ dressingGM y hy0 hy_sum i j * (s (j + 1) * v j) * dyx j :=
    fun i ↦ .of_norm_bounded (hdyx.abs.mul_left (2 * ((i : ℝ) + 1))) fun j ↦ by
      rw [show dressingGM y hy0 hy_sum i j * (s (j + 1) * v j) * dyx j =
          (dressingGM y hy0 hy_sum i j * s (j + 1)) * (v j * dyx j) by ring,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (dressingGM_pos y hy0 hy_sum i j),
        abs_of_pos (sigmaDressed_pos y hy0 hy_sum (j + 1))]
      exact mul_le_mul_of_nonneg_right (hgm_s i j) (abs_nonneg _)
  have hcomb : ∀ i : ℕ,
      (∑' k : ℕ, dressingGM y hy0 hy_sum i k * (s (k + 1) * (dyt k + v k * dyx k))) =
        (∑' k : ℕ, dressingGM y hy0 hy_sum i k * s (k + 1) * dyt k) +
          ∑' k : ℕ, dressingGM y hy0 hy_sum i k * (s (k + 1) * v k) * dyx k :=
    fun i ↦ (tsum_congr fun k ↦ by ring).trans ((hrow1 i).tsum_add (hrow2 i))
  constructor
  · intro hcons j
    have hgm0 : ∀ i : ℕ,
        ∑' k : ℕ, dressingGM y hy0 hy_sum i k * (s (k + 1) * (dyt k + v k * dyx k)) = 0 :=
      fun i ↦ by have hc := hcomb i; dsimp only [s, v] at hc ⊢; linarith [hcons i, hc]
    exact (mul_eq_zero.1 (dressingGM_tsum_injective y hy0 hy_sum hu_sum hgm0 j)).resolve_left
      (sigmaDressed_pos y hy0 hy_sum (j + 1)).ne'
  · intro hnorm i
    have hz : (∑' k : ℕ, dressingGM y hy0 hy_sum i k * (s (k + 1) * (dyt k + v k * dyx k))) = 0 :=
      (tsum_congr fun k ↦ by rw [show dyt k + v k * dyx k = 0 from hnorm k, mul_zero, mul_zero]
        ).trans tsum_zero
    have hc := hcomb i; dsimp only [s, v] at hc hz; linarith

private lemma hasDerivAt_mul_of_eq_zero {g H : ℝ → ℝ} {s₀ g' : ℝ}
    (hg0 : g s₀ = 0) (hg : HasDerivAt g g' s₀) (hH : ContinuousAt H s₀) :
    HasDerivAt (fun s ↦ g s * H s) (g' * H s₀) s₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  refine Filter.Tendsto.congr' (Eventually.of_forall fun s ↦ ?_)
    (hg.mul (hH.mono_left nhdsWithin_le_nhds))
  simp [slope_def_field, hg0, mul_div_right_comm]

/-- Multi-mode chain rule for `dressingOp` along any differentiable trajectory $s \mapsto y(s)$
varying on a finite set $S$ of soliton species. -/
theorem hasDerivAt_dressingOp_finset (S : Finset ℕ) (y : ℝ → ℕ → ℝ) (y' : ℕ → ℝ) (s₀ : ℝ)
    (hy0 : ∀ s k, 0 ≤ y s k)
    (hy_sum : ∀ s, Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y s k)
    (hy_const : ∀ k, k ∉ S → ∀ s, y s k = y s₀ k)
    (hy_deriv : ∀ m ∈ S, HasDerivAt (fun s ↦ y s m) (y' m) s₀)
    (o : ℕ → ℝ) (ho : ∃ C, ∀ k, |o k| ≤ C * (k + 1)) (i : ℕ) :
    HasDerivAt (fun s ↦ dressingOp (y s) (hy0 s) (hy_sum s) o ho i)
      (∑ m ∈ S, -dressingGM (y s₀) (hy0 s₀) (hy_sum s₀) i m *
        dressingOp (y s₀) (hy0 s₀) (hy_sum s₀) o ho m * y' m) s₀ := by
  induction S using Finset.induction_on generalizing y o i with
  | empty =>
    simp only [Finset.sum_empty]
    exact (hasDerivAt_const s₀
      (dressingOp (y s₀) (hy0 s₀) (hy_sum s₀) o ho i)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ dressingOp_congr (hy0 s) (hy0 s₀) (hy_sum s) (hy_sum s₀)
        (fun k ↦ hy_const k (by simp) s) ho ho (fun _ ↦ rfl) i)
  | @insert m S hmS ih =>
    let yb : ℝ → ℕ → ℝ := fun s ↦ Function.update (y s) m (y s₀ m)
    have hyb0 : ∀ s k, 0 ≤ yb s k := fun s ↦ yUpdate_nonneg (hy0 s) m (hy0 s₀ m)
    have hyb_sum : ∀ s, Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * yb s k :=
      fun s ↦ yUpdate_summable (hy_sum s) m (y s₀ m)
    have hyb_s0 : ∀ k, yb s₀ k = y s₀ k := fun k ↦ by
      dsimp only [yb]; by_cases hkm : k = m <;> simp [hkm]
    have hyb_const : ∀ k, k ∉ S → ∀ s, yb s k = yb s₀ k := fun k hkS s ↦ by
      dsimp only [yb]; by_cases hkm : k = m
      · subst hkm; simp
      · simp only [Function.update_of_ne hkm]
        exact hy_const k (by simp [Finset.mem_insert, hkm, hkS]) s
    have hyb_deriv : ∀ r ∈ S, HasDerivAt (fun s ↦ yb s r) (y' r) s₀ := fun r hrS ↦
      (hy_deriv r (Finset.mem_insert_of_mem hrS)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by
          simp [yb, Function.update_of_ne (fun h : r = m ↦ hmS (h ▸ hrS))])
    have ih_i := ih yb hyb0 hyb_sum hyb_const hyb_deriv o ho i
    have ih_m := ih yb hyb0 hyb_sum hyb_const hyb_deriv o ho m
    have ih_gm_im := ih yb hyb0 hyb_sum hyb_const hyb_deriv
      (fun k ↦ kernelM (k + 1) (m + 1)) (linearly_bounded_kernelM m) i
    have ih_gm_mm := ih yb hyb0 hyb_sum hyb_const hyb_deriv
      (fun k ↦ kernelM (k + 1) (m + 1)) (linearly_bounded_kernelM m) m
    have hgm_eq : ∀ s r, dressingOp (yb s) (hyb0 s) (hyb_sum s)
        (fun k ↦ kernelM (k + 1) (m + 1)) (linearly_bounded_kernelM m) r =
        dressingGM (yb s) (hyb0 s) (hyb_sum s) r m := fun s r ↦
      (dressingGM_eq_dressingOp (yb s) (hyb0 s) (hyb_sum s) r m (linearly_bounded_kernelM m)).symm
    let g : ℝ → ℝ := fun s ↦ y s m - y s₀ m
    have hg0 : g s₀ = 0 := sub_self _
    have hg_deriv : HasDerivAt g (y' m) s₀ :=
      (hy_deriv m (Finset.mem_insert_self m S)).sub_const (y s₀ m)
    let den : ℝ → ℝ := fun s ↦ 1 + g s * dressingGM (yb s) (hyb0 s) (hyb_sum s) m m
    have hden_s0 : den s₀ = 1 := by simp [den, hg0]
    have hden_cont : ContinuousAt den s₀ :=
      continuousAt_const.add (hg_deriv.continuousAt.mul
        (ih_gm_mm.continuousAt.congr (Eventually.of_forall fun s ↦ hgm_eq s m)))
    let H : ℝ → ℝ := fun s ↦
      -(dressingGM (yb s) (hyb0 s) (hyb_sum s) i m *
        dressingOp (yb s) (hyb0 s) (hyb_sum s) o ho m) / den s
    have hH_cont : ContinuousAt H s₀ :=
      ((ih_gm_im.continuousAt.congr (Eventually.of_forall fun s ↦ hgm_eq s i)).mul
        ih_m.continuousAt).neg.div hden_cont (by rw [hden_s0]; exact one_ne_zero)
    have htot := ih_i.add (hasDerivAt_mul_of_eq_zero hg0 hg_deriv hH_cont)
    refine (htot.congr_of_eventuallyEq
      ((hden_cont.eventually_ne (by rw [hden_s0]; exact one_ne_zero)).mono fun s hs_ne ↦ ?_))
      |>.congr_deriv ?_
    · have hy_upd : ∀ k, Function.update (yb s) m (y s m) k = y s k := fun k ↦ by
        by_cases hkm : k = m
        · subst hkm; simp [yb]
        · dsimp only [yb]; simp [Function.update_of_ne hkm]
      have hu_eq : ∀ r, dressingOp (Function.update (yb s) m (y s m))
          (yUpdate_nonneg (hyb0 s) m (hy0 s m)) (yUpdate_summable (hyb_sum s) m (y s m)) o ho r =
          dressingOp (y s) (hy0 s) (hy_sum s) o ho r := fun r ↦
        dressingOp_congr _ (hy0 s) _ (hy_sum s) hy_upd ho ho (fun _ ↦ rfl) r
      have hm_sub := dressingOp_update_sub_eq (yb s) (hyb0 s) (hyb_sum s) m (hy0 s m) o ho m
      have hi_sub := dressingOp_update_sub_eq (yb s) (hyb0 s) (hyb_sum s) m (hy0 s m) o ho i
      have hybm : yb s m = y s₀ m := by simp [yb]
      rw [hu_eq m, hybm] at hm_sub; rw [hu_eq i, hu_eq m, hybm] at hi_sub
      have hum : dressingOp (y s) (hy0 s) (hy_sum s) o ho m =
          dressingOp (yb s) (hyb0 s) (hyb_sum s) o ho m / den s := by
        rw [eq_div_iff hs_ne]; dsimp only [den, g]; linarith
      change dressingOp (y s) (hy0 s) (hy_sum s) o ho i =
        dressingOp (yb s) (hyb0 s) (hyb_sum s) o ho i + g s * H s
      rw [hum] at hi_sub; dsimp only [H, g]; linear_combination hi_sub
    · have hc_op : ∀ r, dressingOp (yb s₀) (hyb0 s₀) (hyb_sum s₀) o ho r =
          dressingOp (y s₀) (hy0 s₀) (hy_sum s₀) o ho r := fun r ↦
        dressingOp_congr (hyb0 s₀) (hy0 s₀) (hyb_sum s₀) (hy_sum s₀) hyb_s0 ho ho (fun _ ↦ rfl) r
      have hc_gm : ∀ r n, dressingGM (yb s₀) (hyb0 s₀) (hyb_sum s₀) r n =
          dressingGM (y s₀) (hy0 s₀) (hy_sum s₀) r n := fun r n ↦ by
        rw [dressingGM_eq_dressingOp _ _ _ r n (linearly_bounded_kernelM n),
          dressingGM_eq_dressingOp _ _ _ r n (linearly_bounded_kernelM n)]
        exact dressingOp_congr _ _ _ _ hyb_s0 _ _ (fun _ ↦ rfl) r
      rw [Finset.sum_insert hmS]; dsimp only [H]
      rw [hden_s0, div_one, hc_gm i m, hc_op m,
        Finset.sum_congr rfl fun x (_ : x ∈ S) ↦ by rw [hc_gm i x, hc_op x]]
      ring

/-- Spacetime PDE equivalence between the Euler conservation law
$\partial_t \sigma^{\mathrm{dr}}_{i+1} + \partial_x j^{(l)\mathrm{hole}}_{i+1} = 0$ (`conserv`,
line 912) and normal-mode advection $\partial_t y_j + v^{(l)}_{j+1} \partial_x y_j = 0$ (`normal`,
line 934) along differentiable spacetime profiles varying on any finite mode set $S$. -/
theorem euler_conservation_pde_iff_normal_mode_pde (S : Finset ℕ)
    (y : ℝ → ℝ → ℕ → ℝ) (x₀ t₀ : ℝ)
    (hy0 : ∀ x t k, 0 ≤ y x t k)
    (hy_sum : ∀ x t, Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y x t k)
    (hy_const : ∀ k, k ∉ S → ∀ x t, y x t k = y x₀ t₀ k)
    (hy_diff_t : ∀ m ∈ S, DifferentiableAt ℝ (fun t ↦ y x₀ t m) t₀)
    (hy_diff_x : ∀ m ∈ S, DifferentiableAt ℝ (fun x ↦ y x t₀ m) x₀) (l : ℕ) :
    (∀ i : ℕ,
      deriv (fun t ↦ sigmaDressed (y x₀ t) (hy0 x₀ t) (hy_sum x₀ t) (i + 1)) t₀ +
        deriv (fun x ↦ holeCurrentDressedGen (y x t₀) (hy0 x t₀) (hy_sum x t₀) l (i + 1)) x₀ =
          0) ↔
      ∀ j : ℕ,
        deriv (fun t ↦ y x₀ t j) t₀ +
          velDressed (y x₀ t₀) (hy0 x₀ t₀) (hy_sum x₀ t₀) l (j + 1) *
            deriv (fun x ↦ y x t₀ j) x₀ = 0 := by
  let dyt : ℕ → ℝ := fun j ↦ deriv (fun t ↦ y x₀ t j) t₀
  let dyx : ℕ → ℝ := fun j ↦ deriv (fun x ↦ y x t₀ j) x₀
  have hdyt_zero : ∀ j, j ∉ S → dyt j = 0 := fun j hjS ↦ by
    dsimp only [dyt]; rw [show (fun t ↦ y x₀ t j) = fun _ ↦ y x₀ t₀ j from
      funext fun t ↦ hy_const j hjS x₀ t, deriv_const]
  have hdyx_zero : ∀ j, j ∉ S → dyx j = 0 := fun j hjS ↦ by
    dsimp only [dyx]; rw [show (fun x ↦ y x t₀ j) = fun _ ↦ y x₀ t₀ j from
      funext fun x ↦ hy_const j hjS x t₀, deriv_const]
  have hdt_sigma : ∀ i : ℕ,
      deriv (fun t ↦ sigmaDressed (y x₀ t) (hy0 x₀ t) (hy_sum x₀ t) (i + 1)) t₀ =
        -(∑' j : ℕ, dressingGM (y x₀ t₀) (hy0 x₀ t₀) (hy_sum x₀ t₀) i j *
            sigmaDressed (y x₀ t₀) (hy0 x₀ t₀) (hy_sum x₀ t₀) (j + 1) * dyt j) := fun i ↦ by
    have hd := hasDerivAt_dressingOp_finset S (fun t ↦ y x₀ t) dyt t₀ (fun t ↦ hy0 x₀ t)
      (fun t ↦ hy_sum x₀ t) (fun k hkS t ↦ hy_const k hkS x₀ t)
      (fun m hmS ↦ (hy_diff_t m hmS).hasDerivAt) (fun _ ↦ 1) linearly_bounded_one i
    rw [show (fun t ↦ sigmaDressed (y x₀ t) (hy0 x₀ t) (hy_sum x₀ t) (i + 1)) =
        fun t ↦ dressingOp (y x₀ t) (hy0 x₀ t) (hy_sum x₀ t) (fun _ ↦ 1) linearly_bounded_one i
        from rfl, hd.deriv,
      tsum_eq_sum (s := S) fun j hjS ↦ by rw [hdyt_zero j hjS, mul_zero], ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sigmaDressed_succ]; ring
  have hdx_curr : ∀ i : ℕ,
      deriv (fun x ↦ holeCurrentDressedGen (y x t₀) (hy0 x t₀) (hy_sum x t₀) l (i + 1)) x₀ =
        -(∑' j : ℕ, dressingGM (y x₀ t₀) (hy0 x₀ t₀) (hy_sum x₀ t₀) i j *
            (sigmaDressed (y x₀ t₀) (hy0 x₀ t₀) (hy_sum x₀ t₀) (j + 1) *
              velDressed (y x₀ t₀) (hy0 x₀ t₀) (hy_sum x₀ t₀) l (j + 1)) * dyx j) := fun i ↦ by
    have hd := hasDerivAt_dressingOp_finset S (fun x ↦ y x t₀) dyx x₀ (fun x ↦ hy0 x t₀)
      (fun x ↦ hy_sum x t₀) (fun k hkS x ↦ hy_const k hkS x t₀)
      (fun m hmS ↦ (hy_diff_x m hmS).hasDerivAt) (fun k ↦ kappaBare l (k + 1))
      (linearly_bounded_kappaBare l) i
    rw [show (fun x ↦ holeCurrentDressedGen (y x t₀) (hy0 x t₀) (hy_sum x t₀) l (i + 1)) =
        fun x ↦ dressingOp (y x t₀) (hy0 x t₀) (hy_sum x t₀) (fun k ↦ kappaBare l (k + 1))
          (linearly_bounded_kappaBare l) i from rfl, hd.deriv,
      tsum_eq_sum (s := S) fun j hjS ↦ by rw [hdyx_zero j hjS, mul_zero], ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [velDressed_def,
      mul_div_cancel₀ _ (sigmaDressed_pos (y x₀ t₀) (hy0 x₀ t₀) (hy_sum x₀ t₀) (j + 1)).ne',
      holeCurrentDressedGen_succ]; ring
  simp_rw [hdt_sigma, hdx_curr]
  exact euler_conservation_iff_normal_mode (y x₀ t₀) (hy0 x₀ t₀) (hy_sum x₀ t₀) l dyt dyx
    (summable_of_ne_finset_zero (s := S) hdyt_zero)
    (summable_of_ne_finset_zero (s := S) fun j hjS ↦ by rw [hdyx_zero j hjS, mul_zero])


end BoxBallSystem

end Papers.arxiv_2201_13126
