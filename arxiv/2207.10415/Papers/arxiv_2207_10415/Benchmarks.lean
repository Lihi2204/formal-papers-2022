module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Yarden As, Maryam
   Kamgarpour, Andreas Krause, "Log Barriers for Safe Black-box Optimization with Application to
   Safe Reinforcement Learning", arXiv:2207.10415, https://arxiv.org/abs/2207.10415. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10415.ConvexConnection
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Synthetic Benchmarks and Constrained MDP Formulation

Formalizes Section 5 of `arXiv:2207.10415`: the three synthetic constrained benchmarks in
Section 5.1 (`ExtendedLogBarriers.tex` L1164–1280) and the constrained Markov decision process
(CMDP) formulation in Section 5.2 (`lbsgd_rl.tex` `eq:rl-objective`, L8–15).

## Main declarations

- `quadBoxCenter`, `quadBoxProgram`: Sec. 5.1.1 convex quadratic box benchmark, with convexity,
  safe start, diameter `2`, `HasLipSmoothOn`, `HasExtendedMFCQ`, and boundary minimizer.
- `rosenbrockPaperCenter`, `rosenbrockBallProgram`: Sec. 5.1.2 non-convex Rosenbrock benchmark
  with two ball constraints, diameter `2 r₁`, safe start, and non-convexity witnesses.
- `lineboWeightMatrix`, `negGaussianEllipsoidProgram`: Sec. 5.1.3 negative Gaussian benchmark
  with ellipsoidal constraint, safe start, diameter `2 r / √(6 / 5)`, and non-convexity.
- `ConstrainedMDP`, `ConstrainedMDP.cmdpReturn`, `ConstrainedMDP.cmdpCost`,
  `ConstrainedMDP.toBarrierProgram`: discounted CMDP via `ProbabilityTheory.randPolicyValue`,
  Bellman bounds, and 2-state witness `twoStateCMDP_toBarrierProgram_witness`.

## Source correspondence

- `ExtendedLogBarriers.tex` (Section 5.1, L1164–1280) and `lbsgd_rl.tex` (`\label{eq:rl-objective}`,
  Section 5.2, L8–15) of `arXiv:2207.10415v1`.

## Formalization notes

Sec. 5.1.2 uses exact `ExtendedLogBarriers.tex` L1213 sign `-(1 - x_i)²`, making it non-convex;
Sec. 5.2 uses infinite-horizon discounting `γ ∈ [0, 1)` via `randPolicyValue`.
-/

@[expose] public section

namespace Papers.arxiv_2207_10415

open Filter Metric Optimization Set
open scoped BigOperators ENNReal Gradient InnerProductSpace Topology

section Helpers

private lemma convexOn_norm_sub_sq {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - c‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm : ‖a • x + b • y - c‖ ≤ a * ‖x - c‖ + b * ‖y - c‖ := by
    rw [hcomb]; refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 ≤ a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 := by
    have : a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 =
        a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖x - c‖ - ‖y - c‖)]
  have hnn : 0 ≤ a * ‖x - c‖ + b * ‖y - c‖ := by positivity
  change ‖a • x + b • y - c‖ ^ 2 ≤ a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2]

private lemma norm_sq_euclidean {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma sum_pmf_toReal_eq_one {ι : Type*} [Fintype ι] (μ : PMF ι) :
    ∑ i : ι, (μ i).toReal = 1 := by
  have h : ∑ i : ι, μ i = 1 := (tsum_fintype fun i ↦ μ i).symm.trans μ.tsum_coe
  rw [← ENNReal.toReal_sum fun i _ ↦ μ.apply_ne_top i, h, ENNReal.toReal_one]

end Helpers

/-! ### 1. Section 5.1.1: Convex Quadratic Program with Box Constraints -/

section QuadBox

/-- Paper center point `x₀ = [2, …, 2]` in `ℝ^d` (`ExtendedLogBarriers.tex` L1164). -/
def quadBoxCenter (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))

/-- Evaluation of `quadBoxCenter` at coordinate `j`. -/
@[simp, grind =]
theorem quadBoxCenter_apply (d : ℕ) (j : Fin d) : quadBoxCenter d j = 2 := rfl

/-- Sec. 5.1.1 convex quadratic benchmark with box constraints `|x_j| ≤ 1 / √d`. -/
noncomputable def quadBoxProgram (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    BarrierProgram d (2 * d) where
  obj x := ‖x - x₀‖ ^ 2 / (4 * (d : ℝ))
  con i x :=
    if h : i.1 < d then x ⟨i.1, h⟩ - 1 / Real.sqrt d
    else -x ⟨i.1 - d, by omega⟩ - 1 / Real.sqrt d

/-- Objective evaluation of `quadBoxProgram`. -/
@[simp, grind =]
theorem quadBoxProgram_obj (d : ℕ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    (quadBoxProgram d x₀).obj x = ‖x - x₀‖ ^ 2 / (4 * (d : ℝ)) := rfl

/-- Upper box constraint evaluation of `quadBoxProgram` for `i < d`. -/
theorem quadBoxProgram_con_lt (d : ℕ) (x₀ x : EuclideanSpace ℝ (Fin d)) {i : Fin (2 * d)}
    (hi : i.1 < d) : (quadBoxProgram d x₀).con i x = x ⟨i.1, hi⟩ - 1 / Real.sqrt d := by
  dsimp [quadBoxProgram]; split_ifs; rfl

/-- Lower box constraint evaluation of `quadBoxProgram` for `d ≤ i`. -/
theorem quadBoxProgram_con_ge (d : ℕ) (x₀ x : EuclideanSpace ℝ (Fin d)) {i : Fin (2 * d)}
    (hi : d ≤ i.1) :
    (quadBoxProgram d x₀).con i x = -x ⟨i.1 - d, by omega⟩ - 1 / Real.sqrt d := by
  dsimp [quadBoxProgram]; split_ifs with h
  · omega
  · rfl

private lemma quadBoxProgram_con_fst (d : ℕ) (x₀ x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (quadBoxProgram d x₀).con ⟨j.1, by omega⟩ x = x j - 1 / Real.sqrt d :=
  quadBoxProgram_con_lt d x₀ x j.isLt

private lemma quadBoxProgram_con_snd (d : ℕ) (x₀ x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (quadBoxProgram d x₀).con ⟨j.1 + d, by omega⟩ x = -x j - 1 / Real.sqrt d := by
  rw [quadBoxProgram_con_ge d x₀ x (by simp)]
  have hj : (⟨(⟨j.1 + d, by omega⟩ : Fin (2 * d)).1 - d, by omega⟩ : Fin d) = j := by ext; simp
  rw [hj]

/-- Characterization of the feasible set of `quadBoxProgram` as `∀ j, |x j| ≤ 1 / √d`. -/
theorem mem_feasibleSet_quadBoxProgram_iff (d : ℕ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (quadBoxProgram d x₀).feasibleSet ↔ ∀ j : Fin d, |x j| ≤ 1 / Real.sqrt d := by
  rw [BarrierProgram.mem_feasibleSet_iff]
  refine ⟨fun h j ↦ abs_le.mpr ⟨?_, ?_⟩, fun h i ↦ ?_⟩
  · have hlo := h ⟨j.1 + d, by omega⟩; rw [quadBoxProgram_con_snd] at hlo; linarith
  · have hhi := h ⟨j.1, by omega⟩; rw [quadBoxProgram_con_fst] at hhi; linarith
  · by_cases hi : i.1 < d
    · rw [quadBoxProgram_con_lt d x₀ x hi]; linarith [(abs_le.mp (h ⟨i.1, hi⟩)).2]
    · rw [quadBoxProgram_con_ge d x₀ x (not_lt.mp hi)]
      linarith [(abs_le.mp (h ⟨i.1 - d, by omega⟩)).1]

/-- Characterization of the strict feasible set of `quadBoxProgram`. -/
theorem mem_strictFeasibleSet_quadBoxProgram_iff (d : ℕ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (quadBoxProgram d x₀).strictFeasibleSet ↔ ∀ j : Fin d, |x j| < 1 / Real.sqrt d := by
  rw [BarrierProgram.mem_strictFeasibleSet_iff]
  refine ⟨fun h j ↦ abs_lt.mpr ⟨?_, ?_⟩, fun h i ↦ ?_⟩
  · have hlo := h ⟨j.1 + d, by omega⟩; rw [quadBoxProgram_con_snd] at hlo; linarith
  · have hhi := h ⟨j.1, by omega⟩; rw [quadBoxProgram_con_fst] at hhi; linarith
  · by_cases hi : i.1 < d
    · rw [quadBoxProgram_con_lt d x₀ x hi]; linarith [(abs_lt.mp (h ⟨i.1, hi⟩)).2]
    · rw [quadBoxProgram_con_ge d x₀ x (not_lt.mp hi)]
      linarith [(abs_lt.mp (h ⟨i.1 - d, by omega⟩)).1]

/-- `quadBoxProgram` satisfies convexity (`IsConvex`) on `ℝ^d`. -/
theorem quadBoxProgram_isConvex (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (quadBoxProgram d x₀).IsConvex := by
  rw [BarrierProgram.isConvex_iff]
  refine ⟨?_, fun i ↦ ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩⟩
  · have hobj : (quadBoxProgram d x₀).obj = fun x ↦ (4 * (d : ℝ))⁻¹ * ‖x - x₀‖ ^ 2 := by
      ext x; rw [quadBoxProgram_obj, div_eq_inv_mul]
    rw [hobj]; exact (convexOn_norm_sub_sq x₀).smul (by positivity)
  · have hc : (a + b) * (1 / Real.sqrt d) = 1 / Real.sqrt d := by rw [hab, one_mul]
    by_cases hi : i.1 < d
    · rw [quadBoxProgram_con_lt d x₀ _ hi, quadBoxProgram_con_lt d x₀ x hi,
        quadBoxProgram_con_lt d x₀ y hi]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    · have hge := not_lt.mp hi
      rw [quadBoxProgram_con_ge d x₀ _ hge, quadBoxProgram_con_ge d x₀ x hge,
        quadBoxProgram_con_ge d x₀ y hge]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith

/-- For `d ≥ 1`, `0` is a safe starting point of `quadBoxProgram` with margin `1 / √d`. -/
theorem quadBoxProgram_hasSafeStart (d : ℕ) [NeZero d] (x₀ : EuclideanSpace ℝ (Fin d)) :
    (quadBoxProgram d x₀).HasSafeStart 0 (1 / Real.sqrt d) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [BarrierProgram.hasSafeStart_iff]
  refine ⟨by positivity, fun i ↦ ?_⟩
  by_cases hi : i.1 < d
  · rw [quadBoxProgram_con_lt d x₀ 0 hi]; simp
  · rw [quadBoxProgram_con_ge d x₀ 0 (not_lt.mp hi)]; simp

/-- For `d ≥ 1`, `0` is strictly feasible for `quadBoxProgram`. -/
theorem quadBoxProgram_zero_mem_strictFeasibleSet (d : ℕ) [NeZero d]
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ (quadBoxProgram d x₀).strictFeasibleSet :=
  (quadBoxProgram_hasSafeStart d x₀).mem_strictFeasibleSet

private lemma norm_le_one_of_mem_feasibleSet_quadBox {d : ℕ} [NeZero d]
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (quadBoxProgram d x₀).feasibleSet) : ‖x‖ ≤ 1 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hbox := (mem_feasibleSet_quadBoxProgram_iff d x₀ x).mp hx
  have hsq : ‖x‖ ^ 2 ≤ 1 := by
    rw [norm_sq_euclidean]
    calc ∑ j : Fin d, (x j) ^ 2
        ≤ ∑ _j : Fin d, (1 / Real.sqrt d) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs (x j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbox j) 2
      _ = (d : ℝ) * (1 / (d : ℝ)) := by simp [Real.sq_sqrt hd.le]
      _ = 1 := mul_one_div_cancel hd.ne'
  nlinarith [norm_nonneg x]

/-- For `d ≥ 1`, the feasible box of `quadBoxProgram` has diameter at most `2`. -/
theorem quadBoxProgram_hasBoundedDiameter_two (d : ℕ) [NeZero d]
    (x₀ : EuclideanSpace ℝ (Fin d)) : (quadBoxProgram d x₀).HasBoundedDiameter 2 := by
  rw [BarrierProgram.hasBoundedDiameter_iff]
  refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 1 + 1 := add_le_add (norm_le_one_of_mem_feasibleSet_quadBox hx)
        (norm_le_one_of_mem_feasibleSet_quadBox hy)
    _ = 2 := by norm_num

private lemma hasGradientAt_quadBox_obj {d : ℕ} [NeZero d] (x₀ x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadBoxProgram d x₀).obj (((2 * (d : ℝ))⁻¹) • (x - x₀)) x := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hfd := (((hasFDerivAt_id x).sub_const x₀).norm_sq).const_mul (4 * (d : ℝ))⁻¹
  have heq : (fun y ↦ (4 * (d : ℝ))⁻¹ * ‖id y - x₀‖ ^ 2) = (quadBoxProgram d x₀).obj := by
    ext y; simp only [quadBoxProgram_obj, id_eq, div_eq_inv_mul]
  rw [heq] at hfd; rw [hasGradientAt_iff_hasFDerivAt]
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, id_eq]
  field_simp [hd.ne']; ring

private lemma hasGradientAt_quadBox_con {d : ℕ} (x₀ x : EuclideanSpace ℝ (Fin d))
    (i : Fin (2 * d)) :
    HasGradientAt ((quadBoxProgram d x₀).con i)
      (if h : i.1 < d then EuclideanSpace.single ⟨i.1, h⟩ (1 : ℝ)
       else -EuclideanSpace.single ⟨i.1 - d, by omega⟩ (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  split_ifs with hi
  · have hfun : (quadBoxProgram d x₀).con i =
        fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) ⟨i.1, hi⟩) y - 1 / Real.sqrt d := by
      ext y; exact quadBoxProgram_con_lt d x₀ y hi
    rw [hfun]
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, hi⟩ : Fin d)).hasFDerivAt.sub_const
      (1 / Real.sqrt d)).congr_fderiv ?_
    ext v; simp [EuclideanSpace.inner_single_left]
  · have hfun : (quadBoxProgram d x₀).con i =
        fun y ↦ -(EuclideanSpace.proj (𝕜 := ℝ) ⟨i.1 - d, by omega⟩) y - 1 / Real.sqrt d := by
      ext y; exact quadBoxProgram_con_ge d x₀ y (not_lt.mp hi)
    rw [hfun]
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 - d, by omega⟩ : Fin d)).hasFDerivAt.neg.sub_const
      (1 / Real.sqrt d)).congr_fderiv ?_
    ext v; simp [EuclideanSpace.inner_single_left]

/-- For `d ≥ 1`, `quadBoxProgram` satisfies `HasLipSmoothOn` on `feasibleSet` with
`L₀ = (1 + ‖x₀‖) / (2 d)`, `M₀ = 1 / (2 d)`, `L i = 1`, `M i = 1`. -/
theorem quadBoxProgram_hasLipSmoothOn (d : ℕ) [NeZero d] (x₀ : EuclideanSpace ℝ (Fin d)) :
    (quadBoxProgram d x₀).HasLipSmoothOn (quadBoxProgram d x₀).feasibleSet
      ((1 + ‖x₀‖) / (2 * (d : ℝ))) (1 / (2 * (d : ℝ))) (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨by positivity, by positivity, fun _ ↦ one_pos, fun _ ↦ one_pos,
    fun x _ ↦ (hasGradientAt_quadBox_obj x₀ x).differentiableAt,
    fun i x _ ↦ (hasGradientAt_quadBox_con x₀ x i).differentiableAt,
    fun x hx y hy ↦ ?_, fun i x _ y _ ↦ ?_, fun x _ y _ ↦ ?_, fun i x _ y _ ↦ ?_⟩
  · have hbx : ‖x - x₀‖ ≤ 1 + ‖x₀‖ := by
      linarith [norm_sub_le x x₀, norm_le_one_of_mem_feasibleSet_quadBox hx]
    have hby : ‖y - x₀‖ ≤ 1 + ‖x₀‖ := by
      linarith [norm_sub_le y x₀, norm_le_one_of_mem_feasibleSet_quadBox hy]
    rw [quadBoxProgram_obj, quadBoxProgram_obj, ← sub_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * (d : ℝ))]
    have hdiff : |‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2| ≤ 2 * (1 + ‖x₀‖) * ‖x - y‖ := by
      rw [show ‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2 =
          (‖x - x₀‖ + ‖y - x₀‖) * (‖x - x₀‖ - ‖y - x₀‖) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le _ _).trans_eq
        (by rw [sub_sub_sub_cancel_right])) (abs_nonneg _) (by positivity)
    calc |‖x - x₀‖ ^ 2 - ‖y - x₀‖ ^ 2| / (4 * (d : ℝ))
        ≤ 2 * (1 + ‖x₀‖) * ‖x - y‖ / (4 * (d : ℝ)) :=
          div_le_div_of_nonneg_right hdiff (by positivity)
      _ = ((1 + ‖x₀‖) / (2 * (d : ℝ))) * ‖x - y‖ := by ring
  · by_cases hi : i.1 < d
    · rw [quadBoxProgram_con_lt d x₀ x hi, quadBoxProgram_con_lt d x₀ y hi,
        sub_sub_sub_cancel_right, one_mul]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) ⟨i.1, hi⟩
    · rw [quadBoxProgram_con_ge d x₀ x (not_lt.mp hi),
        quadBoxProgram_con_ge d x₀ y (not_lt.mp hi), sub_sub_sub_cancel_right, neg_sub_neg,
        ← abs_neg, neg_sub, one_mul]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) ⟨i.1 - d, by omega⟩
  · rw [(hasGradientAt_quadBox_obj x₀ x).gradient, (hasGradientAt_quadBox_obj x₀ y).gradient,
      ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity), one_div]
  · rw [(hasGradientAt_quadBox_con x₀ x i).gradient, (hasGradientAt_quadBox_con x₀ y i).gradient,
      sub_self, norm_zero, one_mul]
    exact norm_nonneg _

/-- For `d ≥ 1` and `ρ ∈ (0, 1 / (2 √d)]`, `quadBoxProgram` satisfies `HasExtendedMFCQ`. -/
theorem quadBoxProgram_hasExtendedMFCQ (d : ℕ) [NeZero d] (x₀ : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρβ : ρ ≤ (1 / Real.sqrt d) / 2) :
    (quadBoxProgram d x₀).HasExtendedMFCQ (1 / Real.sqrt d) ρ (((1 / Real.sqrt d) - ρ) / 4) := by
  have h := (quadBoxProgram d x₀).hasExtendedMFCQ_of_convex
    (quadBoxProgram_hasBoundedDiameter_two d x₀) (quadBoxProgram_hasSafeStart d x₀)
    (quadBoxProgram_isConvex d x₀) (fun i x _ ↦ (hasGradientAt_quadBox_con x₀ x i).differentiableAt)
    hρ₀ hρβ
  convert h using 1; ring

/-- For `x₀ = quadBoxCenter d`, the minimizer `x⋆ = (1/√d, …, 1/√d)` lies on the boundary. -/
theorem quadBoxProgram_center_isMinOn_boundary (d : ℕ) [NeZero d] :
    let hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    let xStar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1 / Real.sqrt d)
    xStar ∈ (quadBoxProgram d (quadBoxCenter d)).feasibleSet ∧
    IsMinOn (quadBoxProgram d (quadBoxCenter d)).obj
      (quadBoxProgram d (quadBoxCenter d)).feasibleSet xStar ∧
    (quadBoxProgram d (quadBoxCenter d)).con ⟨0, by omega⟩ xStar = 0 := by
  intro hd_pos xStar
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd_pos)
  have hinv_le : 1 / Real.sqrt d ≤ 1 := div_le_one_of_le₀ hsqrt_ge (by positivity)
  refine ⟨(mem_feasibleSet_quadBoxProgram_iff d (quadBoxCenter d) xStar).mpr fun _ ↦ by
      change |1 / Real.sqrt d| ≤ 1 / Real.sqrt d; rw [abs_of_nonneg (by positivity)],
    fun y hy ↦ ?_, ?_⟩
  · have hy_box := (mem_feasibleSet_quadBoxProgram_iff d (quadBoxCenter d) y).mp hy
    change (quadBoxProgram d (quadBoxCenter d)).obj xStar ≤
      (quadBoxProgram d (quadBoxCenter d)).obj y
    rw [quadBoxProgram_obj, quadBoxProgram_obj]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [norm_sq_euclidean, norm_sq_euclidean]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle : y j ≤ 1 / Real.sqrt d := (abs_le.mp (hy_box j)).2
    have hsq : ∀ z : EuclideanSpace ℝ (Fin d), ((z - quadBoxCenter d) j) ^ 2 = (2 - z j) ^ 2 :=
      fun z ↦ by simp only [PiLp.sub_apply, quadBoxCenter_apply]; ring
    rw [hsq, hsq]
    exact pow_le_pow_left₀ (by change 0 ≤ 2 - 1 / Real.sqrt d; linarith)
      (by change 2 - 1 / Real.sqrt d ≤ 2 - y j; linarith) 2
  · rw [quadBoxProgram_con_lt d (quadBoxCenter d) xStar hd_pos]
    change 1 / Real.sqrt d - 1 / Real.sqrt d = 0; ring

end QuadBox

/-! ### 2. Section 5.1.2: Non-Convex Rosenbrock Benchmark with Two Ball Constraints -/

section RosenbrockBall

/-- Paper second-ball center `xHat = [-0.05, …, -0.05]` (`ExtendedLogBarriers.tex` L1216). -/
noncomputable def rosenbrockPaperCenter (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ (-1 / 20 : ℝ))

/-- Evaluation of `rosenbrockPaperCenter` at coordinate `j`. -/
@[simp, grind =]
theorem rosenbrockPaperCenter_apply (d : ℕ) (j : Fin d) :
    rosenbrockPaperCenter d j = -1 / 20 := rfl

/-- Sec. 5.1.2 non-convex Rosenbrock benchmark with two ball constraints `‖x‖² ≤ r₁²` and
`‖x - xHat‖² ≤ r₂²` (`ExtendedLogBarriers.tex` L1212–1216). -/
noncomputable def rosenbrockBallProgram (d : ℕ) (r₁ r₂ : ℝ) (xHat : EuclideanSpace ℝ (Fin d)) :
    BarrierProgram d 2 where
  obj x := ∑ i : Fin (d - 1),
    (100 * (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2 - (1 - x ⟨i.1, by omega⟩) ^ 2)
  con i x := if i = 0 then ‖x‖ ^ 2 - r₁ ^ 2 else ‖x - xHat‖ ^ 2 - r₂ ^ 2

/-- Objective evaluation of `rosenbrockBallProgram`. -/
@[simp, grind =]
theorem rosenbrockBallProgram_obj (d : ℕ) (r₁ r₂ : ℝ) (xHat x : EuclideanSpace ℝ (Fin d)) :
    (rosenbrockBallProgram d r₁ r₂ xHat).obj x = ∑ i : Fin (d - 1),
      (100 * (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2 - (1 - x ⟨i.1, by omega⟩) ^ 2) := rfl

/-- First ball constraint evaluation of `rosenbrockBallProgram`. -/
@[simp, grind =]
theorem rosenbrockBallProgram_con_zero (d : ℕ) (r₁ r₂ : ℝ) (xHat x : EuclideanSpace ℝ (Fin d)) :
    (rosenbrockBallProgram d r₁ r₂ xHat).con 0 x = ‖x‖ ^ 2 - r₁ ^ 2 := rfl

/-- Second ball constraint evaluation of `rosenbrockBallProgram`. -/
@[simp, grind =]
theorem rosenbrockBallProgram_con_one (d : ℕ) (r₁ r₂ : ℝ) (xHat x : EuclideanSpace ℝ (Fin d)) :
    (rosenbrockBallProgram d r₁ r₂ xHat).con 1 x = ‖x - xHat‖ ^ 2 - r₂ ^ 2 := rfl

/-- Feasible set characterization of `rosenbrockBallProgram`. -/
theorem mem_feasibleSet_rosenbrockBallProgram_iff (d : ℕ) (r₁ r₂ : ℝ)
    (xHat x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (rosenbrockBallProgram d r₁ r₂ xHat).feasibleSet ↔
      ‖x‖ ^ 2 ≤ r₁ ^ 2 ∧ ‖x - xHat‖ ^ 2 ≤ r₂ ^ 2 := by
  rw [BarrierProgram.mem_feasibleSet_iff, Fin.forall_fin_two]; simp

/-- Strict feasible set characterization of `rosenbrockBallProgram`. -/
theorem mem_strictFeasibleSet_rosenbrockBallProgram_iff (d : ℕ) (r₁ r₂ : ℝ)
    (xHat x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (rosenbrockBallProgram d r₁ r₂ xHat).strictFeasibleSet ↔
      ‖x‖ ^ 2 < r₁ ^ 2 ∧ ‖x - xHat‖ ^ 2 < r₂ ^ 2 := by
  rw [BarrierProgram.mem_strictFeasibleSet_iff, Fin.forall_fin_two]; simp

/-- Feasible set of `rosenbrockBallProgram` has bounded diameter `2 * r₁` when `0 < r₁`. -/
theorem rosenbrockBallProgram_hasBoundedDiameter {d : ℕ} {r₁ r₂ : ℝ}
    (xHat : EuclideanSpace ℝ (Fin d)) (hr₁ : 0 < r₁) :
    (rosenbrockBallProgram d r₁ r₂ xHat).HasBoundedDiameter (2 * r₁) := by
  rw [BarrierProgram.hasBoundedDiameter_iff]
  refine ⟨by linarith, fun x hx y hy ↦ ?_⟩
  have hx' := ((mem_feasibleSet_rosenbrockBallProgram_iff d r₁ r₂ xHat x).mp hx).1
  have hy' := ((mem_feasibleSet_rosenbrockBallProgram_iff d r₁ r₂ xHat y).mp hy).1
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ r₁ + r₁ := add_le_add (by nlinarith [norm_nonneg x]) (by nlinarith [norm_nonneg y])
    _ = 2 * r₁ := by ring

/-- When `0 < r₁` and `‖xHat‖ < r₂`, `0` is a safe starting point of `rosenbrockBallProgram`. -/
theorem rosenbrockBallProgram_hasSafeStart {d : ℕ} {r₁ r₂ : ℝ}
    {xHat : EuclideanSpace ℝ (Fin d)} (hr₁ : 0 < r₁) (hxHat : ‖xHat‖ < r₂) :
    (rosenbrockBallProgram d r₁ r₂ xHat).HasSafeStart 0 (min (r₁ ^ 2) (r₂ ^ 2 - ‖xHat‖ ^ 2)) := by
  have hr₂_sq : ‖xHat‖ ^ 2 < r₂ ^ 2 := by nlinarith [norm_nonneg xHat]
  rw [BarrierProgram.hasSafeStart_iff, Fin.forall_fin_two]
  refine ⟨lt_min (sq_pos_of_pos hr₁) (sub_pos.mpr hr₂_sq), ?_, ?_⟩
  · rw [rosenbrockBallProgram_con_zero, norm_zero, zero_pow two_ne_zero, zero_sub]
    linarith [min_le_left (r₁ ^ 2) (r₂ ^ 2 - ‖xHat‖ ^ 2)]
  · rw [rosenbrockBallProgram_con_one, zero_sub, norm_neg]
    linarith [min_le_right (r₁ ^ 2) (r₂ ^ 2 - ‖xHat‖ ^ 2)]

/-- Under `d = 2, r₁ = 0.1, r₂ = 0.2, xHat = [-0.05, -0.05]`, `0` satisfies
`HasSafeStart 0 (1/100)`. -/
theorem rosenbrockBallProgram_paperParams_hasSafeStart :
    (rosenbrockBallProgram 2 (1 / 10) (2 / 10) (rosenbrockPaperCenter 2)).HasSafeStart 0
      (1 / 100) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      (rosenbrockBallProgram 2 (1 / 10) (2 / 10) (rosenbrockPaperCenter 2)).strictFeasibleSet := by
  have hnorm_sq : ‖rosenbrockPaperCenter 2‖ ^ 2 = 1 / 200 := by
    rw [norm_sq_euclidean, Fin.sum_univ_two]; simp only [rosenbrockPaperCenter_apply]; norm_num
  have hsafe := rosenbrockBallProgram_hasSafeStart (by norm_num : (0 : ℝ) < 1 / 10)
    (by nlinarith [norm_nonneg (rosenbrockPaperCenter 2)] : ‖rosenbrockPaperCenter 2‖ < 2 / 10)
  rw [show min ((1 / 10 : ℝ) ^ 2) ((2 / 10 : ℝ) ^ 2 - ‖rosenbrockPaperCenter 2‖ ^ 2) = 1 / 100 by
    rw [hnorm_sq]; norm_num] at hsafe
  exact ⟨hsafe, hsafe.mem_strictFeasibleSet⟩

/-- For `d ≥ 2`, `rosenbrockBallProgram` is non-convex (violates midpoint convexity at `0`, `2`). -/
theorem rosenbrockBallProgram_not_convex {d : ℕ} (hd : 2 ≤ d) (r₁ r₂ : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) : ¬ (rosenbrockBallProgram d r₁ r₂ xHat).IsConvex := by
  intro hconv; rw [BarrierProgram.isConvex_iff] at hconv
  let x : EuclideanSpace ℝ (Fin d) := 0
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
  let m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = m := by ext j; simp [x, y, m]
  have hc := hconv.1.2 (mem_univ x) (mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hc
  have hval_x : (rosenbrockBallProgram d r₁ r₂ xHat).obj x = -((d - 1 : ℕ) : ℝ) := by
    rw [rosenbrockBallProgram_obj]; simp [x]
  have hval_y : (rosenbrockBallProgram d r₁ r₂ xHat).obj y = -((d - 1 : ℕ) : ℝ) := by
    rw [rosenbrockBallProgram_obj]
    have hterm : ∀ i : Fin (d - 1),
        100 * (y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩) ^ 2 -
          (1 - y ⟨i.1, by omega⟩) ^ 2 = -1 := fun i ↦ by
      change 100 * ((2 : ℝ) - 2) ^ 2 - (1 - 2) ^ 2 = -1; norm_num
    simp [hterm]
  have hval_m : (rosenbrockBallProgram d r₁ r₂ xHat).obj m = 0 := by
    rw [rosenbrockBallProgram_obj]; simp [m]
  simp only [smul_eq_mul] at hc; rw [hval_x, hval_y, hval_m] at hc
  have hd1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hd
  linarith

/-- Concrete `d = 2` non-convexity of `rosenbrockBallProgram` with the paper's parameters. -/
theorem rosenbrockBallProgram_paperParams_not_convex :
    ¬ (rosenbrockBallProgram 2 (1 / 10) (2 / 10) (rosenbrockPaperCenter 2)).IsConvex :=
  rosenbrockBallProgram_not_convex (le_refl 2) (1 / 10) (2 / 10) (rosenbrockPaperCenter 2)

end RosenbrockBall

/-! ### 3. Section 5.1.3: Negative Gaussian with Ellipsoidal Constraint -/

section NegGaussian

/-- Weight matrix `A = diag(3, 1.2, …, 1.2)` for Sec. 5.1.3 (`ExtendedLogBarriers.tex` L1280). -/
noncomputable def lineboWeightMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ if i.1 = 0 then (3 : ℝ) else (6 / 5 : ℝ)

/-- Sec. 5.1.3 negative Gaussian benchmark `-exp(-4 ‖x‖²)` with ellipsoidal constraint
`⟪x - xHat, A (x - xHat)⟫ ≤ r²` (`ExtendedLogBarriers.tex` L1277–1280). -/
noncomputable def negGaussianEllipsoidProgram (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) (r : ℝ) : BarrierProgram d 1 where
  obj x := -Real.exp (-4 * ‖x‖ ^ 2)
  con _ x := ⟪x - xHat, WithLp.toLp 2 (A.mulVec x.ofLp - A.mulVec xHat.ofLp)⟫_ℝ - r ^ 2

/-- Objective evaluation of `negGaussianEllipsoidProgram`. -/
@[simp, grind =]
theorem negGaussianEllipsoidProgram_obj (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (negGaussianEllipsoidProgram d A xHat r).obj x = -Real.exp (-4 * ‖x‖ ^ 2) := rfl

/-- Constraint evaluation of `negGaussianEllipsoidProgram`. -/
@[simp, grind =]
theorem negGaussianEllipsoidProgram_con (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) (r : ℝ) (i : Fin 1) (x : EuclideanSpace ℝ (Fin d)) :
    (negGaussianEllipsoidProgram d A xHat r).con i x =
      ⟪x - xHat, WithLp.toLp 2 (A.mulVec x.ofLp - A.mulVec xHat.ofLp)⟫_ℝ - r ^ 2 := rfl

/-- Closed form of the ellipsoidal constraint when `A = Matrix.diagonal w`. -/
theorem negGaussianEllipsoidProgram_con_diagonal (d : ℕ) (w : Fin d → ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) (r : ℝ) (i : Fin 1) (x : EuclideanSpace ℝ (Fin d)) :
    (negGaussianEllipsoidProgram d (Matrix.diagonal w) xHat r).con i x =
      (∑ j : Fin d, w j * (x j - xHat j) ^ 2) - r ^ 2 := by
  rw [negGaussianEllipsoidProgram_con, ← Matrix.mulVec_sub, PiLp.inner_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Matrix.mulVec_diagonal, Pi.sub_apply]
  ring

/-- For `r > 0`, `xHat` is a safe starting point of `negGaussianEllipsoidProgram` (`β = r²`). -/
theorem negGaussianEllipsoid_hasSafeStart (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (negGaussianEllipsoidProgram d A xHat r).HasSafeStart xHat (r ^ 2) := by
  rw [BarrierProgram.hasSafeStart_iff]
  refine ⟨sq_pos_of_pos hr, fun i ↦ ?_⟩
  rw [negGaussianEllipsoidProgram_con, sub_self, inner_zero_left, zero_sub]

/-- Bounded diameter `2 r / √c` for `negGaussianEllipsoidProgram` with diagonal weight `w ≥ c > 0`.
-/
theorem negGaussianEllipsoid_hasBoundedDiameter_of_diagonal (d : ℕ) {w : Fin d → ℝ} {c : ℝ}
    (hc : 0 < c) (hw : ∀ j, c ≤ w j) (xHat : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (negGaussianEllipsoidProgram d (Matrix.diagonal w) xHat r).HasBoundedDiameter
      (2 * r / Real.sqrt c) := by
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [BarrierProgram.hasBoundedDiameter_iff]
  refine ⟨by positivity, fun x hx y hy ↦ ?_⟩
  have hrad : ∀ z ∈ (negGaussianEllipsoidProgram d (Matrix.diagonal w) xHat r).feasibleSet,
      ‖z - xHat‖ ≤ r / Real.sqrt c := fun z hz ↦ by
    rw [BarrierProgram.mem_feasibleSet_iff] at hz
    have hz0 := hz 0; rw [negGaussianEllipsoidProgram_con_diagonal] at hz0
    have hsum : c * ‖z - xHat‖ ^ 2 ≤ ∑ j : Fin d, w j * (z j - xHat j) ^ 2 := by
      rw [norm_sq_euclidean, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hw j) (sq_nonneg _)
    have hsq : ‖z - xHat‖ ^ 2 ≤ (r / Real.sqrt c) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hc.le, le_div_iff₀ hc]; linarith
    nlinarith [norm_nonneg (z - xHat), div_nonneg hr.le hsqrt_pos.le]
  calc ‖x - y‖ = ‖(x - xHat) - (y - xHat)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖x - xHat‖ + ‖y - xHat‖ := norm_sub_le _ _
    _ ≤ r / Real.sqrt c + r / Real.sqrt c := add_le_add (hrad x hx) (hrad y hy)
    _ = 2 * r / Real.sqrt c := by ring

/-- Bounded diameter `2 r / √(6 / 5)` for `negGaussianEllipsoidProgram` with `lineboWeightMatrix`.
-/
theorem negGaussianEllipsoid_hasBoundedDiameter (d : ℕ) (xHat : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    (negGaussianEllipsoidProgram d (lineboWeightMatrix d) xHat r).HasBoundedDiameter
      (2 * r / Real.sqrt (6 / 5)) :=
  negGaussianEllipsoid_hasBoundedDiameter_of_diagonal d (by norm_num : (0 : ℝ) < 6 / 5)
    (fun j ↦ by split_ifs <;> norm_num) xHat hr

/-- In every nonzero dimension `d ≥ 1`, `negGaussianEllipsoidProgram` is non-convex. -/
theorem negGaussianEllipsoid_not_convex (d : ℕ) [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ¬ (negGaussianEllipsoidProgram d A xHat r).IsConvex := by
  intro hconv; rw [BarrierProgram.isConvex_iff] at hconv
  let e₀ : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let x : EuclideanSpace ℝ (Fin d) := e₀; let y : EuclideanSpace ℝ (Fin d) := (3 : ℝ) • e₀
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (2 : ℝ) • e₀ := by
    simp only [x, y, smul_smul, ← add_smul]; norm_num
  have hnx : ‖x‖ = 1 := he₀; have hny : ‖y‖ = 3 := by simp [y, norm_smul, he₀]
  have hnm : ‖(2 : ℝ) • e₀‖ = 2 := by simp [norm_smul, he₀]
  have hc := hconv.1.2 (mem_univ x) (mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, negGaussianEllipsoidProgram_obj, negGaussianEllipsoidProgram_obj,
    negGaussianEllipsoidProgram_obj, hnx, hny, hnm] at hc
  simp only [smul_eq_mul] at hc; norm_num only at hc
  have hexp4 : 13 * Real.exp (-16) ≤ Real.exp (-4) := by
    calc 13 * Real.exp (-16) ≤ Real.exp 12 * Real.exp (-16) :=
          mul_le_mul_of_nonneg_right
            (by linarith [Real.add_one_le_exp (12 : ℝ)]) (Real.exp_pos _).le
      _ = Real.exp (-4) := by rw [← Real.exp_add]; norm_num
  linarith [Real.exp_pos (-36), Real.exp_pos (-16)]

/-- Paper-parameter witness (`r = 1 / 2`, `A = lineboWeightMatrix d`) for Section 5.1.3. -/
theorem negGaussianEllipsoid_paperParams_witness (d : ℕ) [NeZero d]
    (xHat : EuclideanSpace ℝ (Fin d)) :
    (negGaussianEllipsoidProgram d (lineboWeightMatrix d) xHat (1 / 2)).HasSafeStart xHat (1 / 4) ∧
    (negGaussianEllipsoidProgram d (lineboWeightMatrix d) xHat (1 / 2)).HasBoundedDiameter
      (1 / Real.sqrt (6 / 5)) ∧
    ¬ (negGaussianEllipsoidProgram d (lineboWeightMatrix d) xHat (1 / 2)).IsConvex := by
  have hsafe := negGaussianEllipsoid_hasSafeStart d (lineboWeightMatrix d) xHat
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hdiam := negGaussianEllipsoid_hasBoundedDiameter d xHat (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hsafe
  rw [show 2 * (1 / 2 : ℝ) / Real.sqrt (6 / 5) = 1 / Real.sqrt (6 / 5) by ring] at hdiam
  exact ⟨hsafe, hdiam, negGaussianEllipsoid_not_convex d (lineboWeightMatrix d) xHat (1 / 2)⟩

end NegGaussian

/-! ### 4. Section 5.2: Constrained Markov Decision Process Formulation -/

section CMDP

/-- Finite-state, finite-action constrained Markov decision process `(S, A, ρ, P, R, γ, C)` with
`m` cost signals `cⁱ` and thresholds `dⁱ` (`lbsgd_rl.tex` L8–15). -/
@[ext]
structure ConstrainedMDP (S A : Type*) [Fintype S] [Fintype A] (m : ℕ) where
  /-- Transition probability kernel `P(s' | s, a)`. -/
  kernel : S → A → PMF S
  /-- Immediate reward signal `R(s, a)`. -/
  reward : S → A → ℝ
  /-- Immediate constraint cost signals `cⁱ(s, a)` for `i : Fin m`. -/
  cost : Fin m → S → A → ℝ
  /-- Cost return thresholds `dⁱ` for `i : Fin m`. -/
  costLimit : Fin m → ℝ
  /-- Initial state distribution `ρ`. -/
  initDist : PMF S
  /-- Discount factor `γ ∈ [0, 1)`. -/
  gamma : ℝ

namespace ConstrainedMDP

section ValueDefs

variable {S A : Type*} [Fintype S] [Fintype A] {m : ℕ} (M : ConstrainedMDP S A m)

/-- Expected discounted reward return `E[∑ γ^τ R(s_τ, a_τ)]` of policy `π : S → PMF A`. -/
noncomputable def cmdpReturn (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1) (π : S → PMF A) : ℝ :=
  ∑ s : S, (M.initDist s).toReal * ProbabilityTheory.randPolicyValue M.kernel M.reward hγ₀ hγ₁ π s

/-- Definitional unfolding of `ConstrainedMDP.cmdpReturn`. -/
theorem cmdpReturn_def (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1) (π : S → PMF A) :
    M.cmdpReturn hγ₀ hγ₁ π =
      ∑ s : S, (M.initDist s).toReal *
        ProbabilityTheory.randPolicyValue M.kernel M.reward hγ₀ hγ₁ π s := rfl

/-- Expected discounted cost return `E[∑ γ^τ cⁱ(s_τ, a_τ)]` of constraint `i` under `π`. -/
noncomputable def cmdpCost (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1) (i : Fin m)
    (π : S → PMF A) : ℝ :=
  ∑ s : S, (M.initDist s).toReal *
    ProbabilityTheory.randPolicyValue M.kernel (M.cost i) hγ₀ hγ₁ π s

/-- Definitional unfolding of `ConstrainedMDP.cmdpCost`. -/
theorem cmdpCost_def (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1) (i : Fin m) (π : S → PMF A) :
    M.cmdpCost hγ₀ hγ₁ i π =
      ∑ s : S, (M.initDist s).toReal *
        ProbabilityTheory.randPolicyValue M.kernel (M.cost i) hγ₀ hγ₁ π s := rfl

/-- Embedding of a parameterized CMDP into `BarrierProgram d m` (`eq:rl-objective`). -/
noncomputable def toBarrierProgram (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1) {d : ℕ}
    (policy : EuclideanSpace ℝ (Fin d) → S → PMF A) : BarrierProgram d m where
  obj x := -M.cmdpReturn hγ₀ hγ₁ (policy x)
  con i x := M.cmdpCost hγ₀ hγ₁ i (policy x) - M.costLimit i

/-- Objective evaluation of `ConstrainedMDP.toBarrierProgram`. -/
@[simp, grind =]
theorem toBarrierProgram_obj (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1) {d : ℕ}
    (policy : EuclideanSpace ℝ (Fin d) → S → PMF A) (x : EuclideanSpace ℝ (Fin d)) :
    (M.toBarrierProgram hγ₀ hγ₁ policy).obj x = -M.cmdpReturn hγ₀ hγ₁ (policy x) := rfl

/-- Constraint evaluation of `ConstrainedMDP.toBarrierProgram`. -/
@[simp, grind =]
theorem toBarrierProgram_con (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1) {d : ℕ}
    (policy : EuclideanSpace ℝ (Fin d) → S → PMF A) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    (M.toBarrierProgram hγ₀ hγ₁ policy).con i x =
      M.cmdpCost hγ₀ hγ₁ i (policy x) - M.costLimit i := rfl

/-- Feasible set characterization for `ConstrainedMDP.toBarrierProgram`. -/
theorem mem_feasibleSet_toBarrierProgram_iff (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1)
    {d : ℕ} (policy : EuclideanSpace ℝ (Fin d) → S → PMF A) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (M.toBarrierProgram hγ₀ hγ₁ policy).feasibleSet ↔
      ∀ i : Fin m, M.cmdpCost hγ₀ hγ₁ i (policy x) ≤ M.costLimit i := by simp

/-- Strict feasible set characterization for `ConstrainedMDP.toBarrierProgram`. -/
theorem mem_strictFeasibleSet_toBarrierProgram_iff (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1)
    {d : ℕ} (policy : EuclideanSpace ℝ (Fin d) → S → PMF A) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (M.toBarrierProgram hγ₀ hγ₁ policy).strictFeasibleSet ↔
      ∀ i : Fin m, M.cmdpCost hγ₀ hγ₁ i (policy x) < M.costLimit i := by simp [sub_neg]

/-- Safe-start characterization for `ConstrainedMDP.toBarrierProgram`. -/
theorem hasSafeStart_toBarrierProgram_iff (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1)
    {d : ℕ} (policy : EuclideanSpace ℝ (Fin d) → S → PMF A)
    (x₀ : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    (M.toBarrierProgram hγ₀ hγ₁ policy).HasSafeStart x₀ β ↔
      0 < β ∧ ∀ i : Fin m, M.cmdpCost hγ₀ hγ₁ i (policy x₀) ≤ M.costLimit i - β := by
  simp [le_sub_iff_add_le, add_comm]

/-- One-step Bellman fixed-point representation of `cmdpReturn`. -/
theorem cmdpReturn_eq_bellman (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1) (π : S → PMF A) :
    M.cmdpReturn hγ₀ hγ₁ π = ∑ s : S, (M.initDist s).toReal *
      ProbabilityTheory.randPolicyBellmanOp M.kernel M.reward M.gamma π
        (ProbabilityTheory.randPolicyValue M.kernel M.reward hγ₀ hγ₁ π) s := by
  rw [cmdpReturn_def, ProbabilityTheory.randPolicyBellmanOp_randPolicyValue]

/-- One-step Bellman fixed-point representation of `cmdpCost`. -/
theorem cmdpCost_eq_bellman (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1) (i : Fin m) (π : S → PMF A) :
    M.cmdpCost hγ₀ hγ₁ i π = ∑ s : S, (M.initDist s).toReal *
      ProbabilityTheory.randPolicyBellmanOp M.kernel (M.cost i) M.gamma π
        (ProbabilityTheory.randPolicyValue M.kernel (M.cost i) hγ₀ hγ₁ π) s := by
  rw [cmdpCost_def, ProbabilityTheory.randPolicyBellmanOp_randPolicyValue]

/-- The CMDP return of any policy is bounded by the `initDist`-weighted `optValue`. -/
theorem cmdpReturn_le_optValue [Nonempty A] (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1)
    (π : S → PMF A) :
    M.cmdpReturn hγ₀ hγ₁ π ≤ ∑ s : S, (M.initDist s).toReal *
      ProbabilityTheory.optValue M.kernel M.reward hγ₀ hγ₁ s := by
  rw [cmdpReturn_def]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (ProbabilityTheory.randPolicyValue_le_optValue M.kernel M.reward hγ₀ hγ₁ π s)
    ENNReal.toReal_nonneg

/-- Superharmonic Bellman verification bound for `cmdpCost`: `T^π v ≤ v` implies `cmdpCost ≤ ∑ ρ v`.
-/
theorem cmdpCost_le_of_randPolicyBellmanOp_le (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1)
    (i : Fin m) (π : S → PMF A) {v : S → ℝ}
    (hv : ProbabilityTheory.randPolicyBellmanOp M.kernel (M.cost i) M.gamma π v ≤ v) :
    M.cmdpCost hγ₀ hγ₁ i π ≤ ∑ s : S, (M.initDist s).toReal * v s := by
  rw [cmdpCost_def]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (ProbabilityTheory.randPolicyValue_le_of_randPolicyBellmanOp_le
      M.kernel (M.cost i) hγ₀ hγ₁ π hv s) ENNReal.toReal_nonneg

private lemma weighted_randPolicyValue_le_const_div (P : S → A → PMF S) (f : S → A → ℝ)
    (ρ : PMF S) {γ C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (hf : ∀ s a, f s a ≤ C) :
    ∑ s : S, (ρ s).toReal * ProbabilityTheory.randPolicyValue P f hγ₀ hγ₁ π s ≤ C / (1 - γ) := by
  let v : S → ℝ := Function.const S (C / (1 - γ))
  have hv : ProbabilityTheory.randPolicyBellmanOp P f γ π v ≤ v := fun s ↦ by
    rw [ProbabilityTheory.randPolicyBellmanOp_apply]
    have hact : ∀ a : A, ProbabilityTheory.bellmanActionVal P f γ v s a ≤ C / (1 - γ) := fun a ↦ by
      rw [ProbabilityTheory.bellmanActionVal_def]
      have hsum : ∑ s' : S, (P s a s').toReal * v s' = C / (1 - γ) := by
        simp only [v, Function.const_apply, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]
      have : C + γ * (C / (1 - γ)) = C / (1 - γ) := by
        have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'; field_simp [hne]; ring
      rw [hsum]; linarith [hf s a]
    calc ∑ a : A, (π s a).toReal * ProbabilityTheory.bellmanActionVal P f γ v s a
        ≤ ∑ a : A, (π s a).toReal * (C / (1 - γ)) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hact a) ENNReal.toReal_nonneg
      _ = C / (1 - γ) := by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]
  calc ∑ s : S, (ρ s).toReal * ProbabilityTheory.randPolicyValue P f hγ₀ hγ₁ π s
      ≤ ∑ s : S, (ρ s).toReal * (C / (1 - γ)) := Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left
          (ProbabilityTheory.randPolicyValue_le_of_randPolicyBellmanOp_le P f hγ₀ hγ₁ π hv s)
          ENNReal.toReal_nonneg
    _ = C / (1 - γ) := by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]

/-- Uniform cost bound `M.cost i s a ≤ C` implies `M.cmdpCost hγ₀ hγ₁ i π ≤ C / (1 - γ)`. -/
theorem cmdpCost_le_of_le (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1) (i : Fin m)
    (π : S → PMF A) {C : ℝ} (hC : ∀ s a, M.cost i s a ≤ C) :
    M.cmdpCost hγ₀ hγ₁ i π ≤ C / (1 - M.gamma) :=
  weighted_randPolicyValue_le_const_div M.kernel (M.cost i) M.initDist hγ₀ hγ₁ π hC

/-- Uniform reward bound `M.reward s a ≤ C` implies `M.cmdpReturn ≤ C / (1 - γ)`. -/
theorem cmdpReturn_le_of_le (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1) (π : S → PMF A) {C : ℝ}
    (hC : ∀ s a, M.reward s a ≤ C) : M.cmdpReturn hγ₀ hγ₁ π ≤ C / (1 - M.gamma) :=
  weighted_randPolicyValue_le_const_div M.kernel M.reward M.initDist hγ₀ hγ₁ π hC

/-- Uniform Bellman cost margin implies `HasSafeStart` for `ConstrainedMDP.toBarrierProgram`. -/
theorem toBarrierProgram_hasSafeStart_of_cost_le (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1)
    {d : ℕ} (policy : EuclideanSpace ℝ (Fin d) → S → PMF A)
    (x₀ : EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β)
    (hcost : ∀ i s a, M.cost i s a ≤ (M.costLimit i - β) * (1 - M.gamma)) :
    (M.toBarrierProgram hγ₀ hγ₁ policy).HasSafeStart x₀ β := by
  rw [hasSafeStart_toBarrierProgram_iff]; refine ⟨hβ, fun i ↦ ?_⟩
  have h1 := M.cmdpCost_le_of_le hγ₀ hγ₁ i (policy x₀) (hcost i)
  rwa [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hγ₁.ne')] at h1

/-- Policy-specific superharmonic Bellman verification guarantees `HasSafeStart` at `x₀`. -/
theorem toBarrierProgram_hasSafeStart_of_bellman (hγ₀ : 0 ≤ M.gamma) (hγ₁ : M.gamma < 1)
    {d : ℕ} (policy : EuclideanSpace ℝ (Fin d) → S → PMF A)
    (x₀ : EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β)
    (hbell : ∀ i : Fin m, ∃ v : S → ℝ,
      ProbabilityTheory.randPolicyBellmanOp M.kernel (M.cost i) M.gamma (policy x₀) v ≤ v ∧
      ∑ s : S, (M.initDist s).toReal * v s ≤ M.costLimit i - β) :
    (M.toBarrierProgram hγ₀ hγ₁ policy).HasSafeStart x₀ β := by
  rw [hasSafeStart_toBarrierProgram_iff]; refine ⟨hβ, fun i ↦ ?_⟩
  obtain ⟨v, hv_bell, hv_sum⟩ := hbell i
  exact (M.cmdpCost_le_of_randPolicyBellmanOp_le hγ₀ hγ₁ i (policy x₀) hv_bell).trans hv_sum

end ValueDefs

end ConstrainedMDP

end CMDP

/-! ### 5. Concrete 2-State Constrained MDP Witness -/

section Witness

/-- Concrete 2-state, 2-action CMDP with `γ = 1 / 2` and single threshold `costLimit 0 = 2`. -/
noncomputable def twoStateCMDP : ConstrainedMDP (Fin 2) (Fin 2) 1 where
  kernel _ a := PMF.pure a
  reward _ a := if a = 1 then 1 else 0
  cost _ s a := if s = 1 then 2 else if a = 1 then 1 else 0
  costLimit _ := 2
  initDist := PMF.pure 0
  gamma := 1 / 2

private lemma logisticProb_bounds (x : EuclideanSpace ℝ (Fin 1)) :
    0 < (1 + Real.exp (-x 0))⁻¹ ∧ (1 + Real.exp (-x 0))⁻¹ < 1 := by
  have hexp : 0 < Real.exp (-x 0) := Real.exp_pos _
  refine ⟨inv_pos.mpr (by linarith), ?_⟩; rw [inv_lt_one_iff₀]; right; linarith

/-- Logistic policy on `Fin 2` actions selecting action `1` with probability `(1 + exp(-x₀))⁻¹`. -/
noncomputable def twoStatePolicy (x : EuclideanSpace ℝ (Fin 1)) (_s : Fin 2) : PMF (Fin 2) :=
  let p : ℝ := (1 + Real.exp (-x 0))⁻¹
  PMF.ofFintype (fun a : Fin 2 ↦ if a = 0 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p)
    (by
      have hp := logisticProb_bounds x; rw [Fin.sum_univ_two]
      change ENNReal.ofReal (1 - p) + ENNReal.ofReal p = 1
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2.le) hp.1.le, sub_add_cancel,
        ENNReal.ofReal_one])

private lemma twoStatePolicy_toReal_zero (x : EuclideanSpace ℝ (Fin 1)) (s : Fin 2) :
    (twoStatePolicy x s 0).toReal = 1 - (1 + Real.exp (-x 0))⁻¹ := by
  have hp := logisticProb_bounds x
  simp only [twoStatePolicy, PMF.ofFintype_apply, ite_true]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le)

private lemma twoStatePolicy_toReal_one (x : EuclideanSpace ℝ (Fin 1)) (s : Fin 2) :
    (twoStatePolicy x s 1).toReal = (1 + Real.exp (-x 0))⁻¹ := by
  have hp := logisticProb_bounds x
  simp only [twoStatePolicy, PMF.ofFintype_apply, Fin.isValue]
  split_ifs with h
  · exact absurd h (by decide)
  · exact ENNReal.toReal_ofReal hp.1.le

/-- Exact return formula `2 (1 + exp(-x₀))⁻¹` for `twoStateCMDP` under `twoStatePolicy`. -/
theorem twoStateCMDP_cmdpReturn (hγ₀ : 0 ≤ twoStateCMDP.gamma)
    (hγ₁ : twoStateCMDP.gamma < 1) (x : EuclideanSpace ℝ (Fin 1)) :
    twoStateCMDP.cmdpReturn hγ₀ hγ₁ (twoStatePolicy x) = 2 * (1 + Real.exp (-x 0))⁻¹ := by
  let p : ℝ := (1 + Real.exp (-x 0))⁻¹; let v : Fin 2 → ℝ := fun _ ↦ 2 * p
  have hfp : ProbabilityTheory.randPolicyBellmanOp twoStateCMDP.kernel twoStateCMDP.reward
      twoStateCMDP.gamma (twoStatePolicy x) v = v := by
    ext s
    rw [ProbabilityTheory.randPolicyBellmanOp_apply, Fin.sum_univ_two,
      twoStatePolicy_toReal_zero, twoStatePolicy_toReal_one]
    simp only [ProbabilityTheory.bellmanActionVal_def, twoStateCMDP, Fin.sum_univ_two,
      PMF.pure_apply, v, Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_ne_one, one_ne_zero,
      ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_zero]
    dsimp only [p]; ring
  have hv_eq := ProbabilityTheory.randPolicyValue_unique twoStateCMDP.kernel twoStateCMDP.reward
    hγ₀ hγ₁ (twoStatePolicy x) hfp
  rw [ConstrainedMDP.cmdpReturn_def, ← hv_eq, Fin.sum_univ_two]
  simp [twoStateCMDP, PMF.pure_apply, v, p]

/-- Exact cost formula `4 p(x) - p(x)²` for `twoStateCMDP` under `twoStatePolicy`. -/
theorem twoStateCMDP_cmdpCost (hγ₀ : 0 ≤ twoStateCMDP.gamma) (hγ₁ : twoStateCMDP.gamma < 1)
    (x : EuclideanSpace ℝ (Fin 1)) :
    twoStateCMDP.cmdpCost hγ₀ hγ₁ 0 (twoStatePolicy x) =
      4 * (1 + Real.exp (-x 0))⁻¹ - ((1 + Real.exp (-x 0))⁻¹) ^ 2 := by
  let p : ℝ := (1 + Real.exp (-x 0))⁻¹
  let v : Fin 2 → ℝ := fun s ↦ if s = 0 then 4 * p - p ^ 2 else 2 + 3 * p - p ^ 2
  have hfp : ProbabilityTheory.randPolicyBellmanOp twoStateCMDP.kernel (twoStateCMDP.cost 0)
      twoStateCMDP.gamma (twoStatePolicy x) v = v := by
    ext s
    rw [ProbabilityTheory.randPolicyBellmanOp_apply, Fin.sum_univ_two,
      twoStatePolicy_toReal_zero, twoStatePolicy_toReal_one]
    fin_cases s <;>
      (simp only [ProbabilityTheory.bellmanActionVal_def, twoStateCMDP, Fin.sum_univ_two,
        PMF.pure_apply, v, Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_ne_one, one_ne_zero,
        ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_zero]; dsimp only [p]; ring)
  have hv_eq := ProbabilityTheory.randPolicyValue_unique twoStateCMDP.kernel
    (twoStateCMDP.cost 0) hγ₀ hγ₁ (twoStatePolicy x) hfp
  rw [ConstrainedMDP.cmdpCost_def, ← hv_eq, Fin.sum_univ_two]
  simp [twoStateCMDP, PMF.pure_apply, v, p]

/-- Concrete 2-state CMDP witness on `twoStateCMDP.toBarrierProgram`: `x₀ = 0` is strictly safe
(`HasSafeStart 0 (1 / 4)`), while `x₁ = [log 3]` yields higher return yet is infeasible. -/
theorem twoStateCMDP_toBarrierProgram_witness :
    let hγ₀ : 0 ≤ twoStateCMDP.gamma := by dsimp [twoStateCMDP]; norm_num
    let hγ₁ : twoStateCMDP.gamma < 1 := by dsimp [twoStateCMDP]; norm_num
    let P := twoStateCMDP.toBarrierProgram hγ₀ hγ₁ twoStatePolicy
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ Real.log 3)
    P.HasSafeStart 0 (1 / 4) ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ P.strictFeasibleSet ∧
      x₁ ∉ P.feasibleSet ∧ P.obj x₁ < P.obj 0 := by
  intro hγ₀ hγ₁ P x₁
  have hp0 : (1 + Real.exp (-((0 : EuclideanSpace ℝ (Fin 1)) 0)))⁻¹ = (1 / 2 : ℝ) := by
    simp only [PiLp.zero_apply, neg_zero, Real.exp_zero]; norm_num
  have hp1 : (1 + Real.exp (-(x₁ 0)))⁻¹ = (3 / 4 : ℝ) := by
    have hx₁ : x₁ 0 = Real.log 3 := rfl
    rw [hx₁, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hcost0 : twoStateCMDP.cmdpCost hγ₀ hγ₁ 0 (twoStatePolicy 0) = 7 / 4 := by
    rw [twoStateCMDP_cmdpCost, hp0]; norm_num
  have hcost1 : twoStateCMDP.cmdpCost hγ₀ hγ₁ 0 (twoStatePolicy x₁) = 39 / 16 := by
    rw [twoStateCMDP_cmdpCost, hp1]; norm_num
  have hret0 : twoStateCMDP.cmdpReturn hγ₀ hγ₁ (twoStatePolicy 0) = 1 := by
    rw [twoStateCMDP_cmdpReturn, hp0]; norm_num
  have hret1 : twoStateCMDP.cmdpReturn hγ₀ hγ₁ (twoStatePolicy x₁) = 3 / 2 := by
    rw [twoStateCMDP_cmdpReturn, hp1]; norm_num
  have hsafe : P.HasSafeStart 0 (1 / 4) := by
    rw [ConstrainedMDP.hasSafeStart_toBarrierProgram_iff]; refine ⟨by norm_num, fun i ↦ ?_⟩
    fin_cases i; simpa [twoStateCMDP] using hcost0.le.trans (by norm_num)
  refine ⟨hsafe, hsafe.mem_strictFeasibleSet, ?_, ?_⟩
  · rw [ConstrainedMDP.mem_feasibleSet_toBarrierProgram_iff]
    push Not; refine ⟨0, ?_⟩; rw [hcost1]; dsimp [twoStateCMDP]; norm_num
  · simp only [P, ConstrainedMDP.toBarrierProgram_obj, hret0, hret1]; norm_num

end Witness

end Papers.arxiv_2207_10415

end
