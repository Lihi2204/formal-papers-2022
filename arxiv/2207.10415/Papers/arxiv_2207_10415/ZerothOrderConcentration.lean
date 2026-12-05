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

public import Papers.arxiv_2207_10415.ZerothOrderEstimator
public import Papers.arxiv_2207_10415.NonConvexConvergence
public import Papers.arxiv_2207_10415.ConvexConvergence

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Safe Zeroth-Order Sampling Radius and Single-Step Concentration

Formalization of the safe spherical sampling radius `safeSampleRadius`, uniform query-ball strict
feasibility `closedBall x ν ⊆ P.strictFeasibleSet`, gradient smoothing bias control, and
single-step concentration for `zerothOrderStochasticOracle` from Section 4.5.3 of
`arXiv:2207.10415v1` (`ExtendedLogBarriers.tex`):

- **Sub-Gaussian regime**: vector sub-Gaussianity of `zerothOrderSingleGrad`
  (`isSubgaussianVec_zerothOrderSingleGrad_sub`) with variance proxy `zerothOrderSigmaGradMax`
  (`O(d / η)`), yielding `probReal_zerothOrder_{nonConvex,convex}_goodStep_ge`.
- **Chebyshev / variance regime**: Markov/Chebyshev concentration from the `L²` variance bounds
  of `ZerothOrderEstimator` (`zerothOrderGradVarMaxSq` scaling as `O(d² σ² / η²)`), yielding
  `batchSizeChebyshevNonConvex`, `batchSizeChebyshevConvex`, and
  `probReal_zerothOrder_{nonConvex,convex}_chebyshev_goodStep_ge`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2207.10415».safeSampleRadius`,
  `Papers.«arxiv-2207.10415».closedBall_safeSampleRadius_subset_strictFeasibleSet`,
  `Papers.«arxiv-2207.10415».forall_zerothOrder_queries_strictFeasible`
- `Papers.«arxiv-2207.10415».isSubgaussianVec_zerothOrderSingleGrad_sub`,
  `Papers.«arxiv-2207.10415».zerothOrderSigmaGradMax`,
  `Papers.«arxiv-2207.10415».zerothOrderGoodStep`,
  `Papers.«arxiv-2207.10415».probReal_zerothOrder_nonConvex_goodStep_ge`,
  `Papers.«arxiv-2207.10415».probReal_zerothOrder_convex_goodStep_ge`
- `Papers.«arxiv-2207.10415».zerothOrderGradVarMaxSq`,
  `Papers.«arxiv-2207.10415».batchSizeChebyshevNonConvex`,
  `Papers.«arxiv-2207.10415».batchSizeChebyshevConvex`,
  `Papers.«arxiv-2207.10415».probReal_zerothOrder_nonConvex_chebyshev_goodStep_ge`,
  `Papers.«arxiv-2207.10415».probReal_zerothOrder_convex_chebyshev_goodStep_ge`

## Source correspondence

- `ExtendedLogBarriers.tex` (`\label{eq:hatsigma}`, `\label{corollary:zeroth-order}`, L1096–1133):
  `safeSampleRadius`, `zerothOrderSigmaGradMax`, `zerothOrderGradVarMaxSq`,
  `batchSizeChebyshevNonConvex`, `batchSizeChebyshevConvex`, and single-step concentration lemmas.

## Formalization notes

- In `ExtendedLogBarriers.tex` (L1104, L1107, L1120), the third branch of `ν` omits the diameter
  `R` (`η / (2 m M₀)` rather than `η / (2 m M₀ R)`), uses `2 m` instead of `4 (3 m + 2) max 1 R`,
  and omits gradient norm caps `K / 4`, `c K`, `K / 8`; `safeSampleRadius` incorporates these
  terms so one `Θ(η)` radius suffices across all regimes.
-/

@[expose] public section

namespace Papers.arxiv_2207_10415

open Filter MeasureTheory Metric Optimization ProbabilityTheory Real Set
open TauCeti.Probability
open scoped BigOperators ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Safe Sampling Radius and Query Strict Feasibility -/

section SafeRadius

/-- Safe spherical sampling radius `ν = Θ(η)` ensuring query strict feasibility
`closedBall x ν ⊆ P.strictFeasibleSet` and smoothing bias control across all regimes. -/
noncomputable def safeSampleRadius (m : ℕ) (c η R Lmax K Mmax : ℝ) : ℝ :=
  min (stepSafetyBound (2 * c * η) Lmax Mmax)
    (min (min (η / (4 * (3 * (m : ℝ) + 2) * max 1 R * Mmax))
        ((c * η) / (4 * (3 * (m : ℝ) + 2) * max 1 R * Mmax)))
      (min (K / (4 * Mmax)) (min (c * K / Mmax) (K / (8 * Mmax)))))

/-- Unapplied definitional equation for `safeSampleRadius`. -/
theorem safeSampleRadius_def (m : ℕ) (c η R Lmax K : ℝ) :
    safeSampleRadius m c η R Lmax K = fun Mmax ↦
      min (stepSafetyBound (2 * c * η) Lmax Mmax)
        (min (min (η / (4 * (3 * (m : ℝ) + 2) * max 1 R * Mmax))
            ((c * η) / (4 * (3 * (m : ℝ) + 2) * max 1 R * Mmax)))
          (min (K / (4 * Mmax)) (min (c * K / Mmax) (K / (8 * Mmax))))) := rfl

/-- Pointwise evaluation of `safeSampleRadius`. -/
@[simp, grind =]
theorem safeSampleRadius_apply (m : ℕ) (c η R Lmax K Mmax : ℝ) :
    safeSampleRadius m c η R Lmax K Mmax =
      min (stepSafetyBound (2 * c * η) Lmax Mmax)
        (min (min (η / (4 * (3 * (m : ℝ) + 2) * max 1 R * Mmax))
            ((c * η) / (4 * (3 * (m : ℝ) + 2) * max 1 R * Mmax)))
          (min (K / (4 * Mmax)) (min (c * K / Mmax) (K / (8 * Mmax))))) := rfl

/-- Positivity of `safeSampleRadius` under positive `c, η, K, Mmax`. -/
theorem safeSampleRadius_pos {m : ℕ} {c η R Lmax K Mmax : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hK : 0 < K) (hMmax : 0 < Mmax) :
    0 < safeSampleRadius m c η R Lmax K Mmax := by
  rw [safeSampleRadius_apply]
  have h1 := stepSafetyBound_pos (by positivity : 0 < 2 * c * η) hMmax Lmax
  have hmax : (0 : ℝ) < max 1 R := lt_max_of_lt_left zero_lt_one
  exact lt_min h1 (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))

/-- `safeSampleRadius` is bounded above by the first-branch safety radius. -/
theorem safeSampleRadius_le_stepSafetyBound (m : ℕ) (c η R Lmax K Mmax : ℝ) :
    safeSampleRadius m c η R Lmax K Mmax ≤ stepSafetyBound (2 * c * η) Lmax Mmax :=
  safeSampleRadius_apply m c η R Lmax K Mmax ▸ min_le_left _ _

private lemma safeSampleRadius_mul_branches {m : ℕ} {c η R Lmax K Mi Mmax ν : ℝ}
    (hMi : Mi ≤ Mmax) (hMmax : 0 < Mmax) (hν_nn : 0 ≤ ν)
    (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax) :
    ν * Mi ≤ η / (4 * (3 * (m : ℝ) + 2) * max 1 R) ∧
      ν * Mi ≤ (c * η) / (4 * (3 * (m : ℝ) + 2) * max 1 R) ∧
      ν * Mi ≤ K / 4 ∧ ν * Mi ≤ c * K ∧ ν * Mi ≤ K / 8 := by
  have hν_M : ν * Mi ≤ ν * Mmax := mul_le_mul_of_nonneg_left hMi hν_nn
  rw [safeSampleRadius_apply] at hν_le
  have hS := hν_le.trans (min_le_right _ _); have hL := hS.trans (min_le_left _ _)
  have hR := hS.trans (min_le_right _ _); have hRR := hR.trans (min_le_right _ _)
  have hmax : (0 : ℝ) < max 1 R := lt_max_of_lt_left zero_lt_one
  have go : ∀ {a b : ℝ}, b ≠ 0 → ν ≤ a / (b * Mmax) → ν * Mi ≤ a / b := fun hb h ↦
    (hν_M.trans (mul_le_mul_of_nonneg_right h hMmax.le)).trans_eq (by field_simp [hMmax.ne', hb])
  refine ⟨go (by positivity) (hL.trans (min_le_left _ _)),
    go (by positivity) (hL.trans (min_le_right _ _)),
    go (by norm_num) ((hR.trans (min_le_left _ _)).trans_eq (by ring)),
    (hν_M.trans (mul_le_mul_of_nonneg_right (hRR.trans (min_le_left _ _))
      hMmax.le)).trans_eq (div_mul_cancel₀ _ hMmax.ne'),
    go (by norm_num) ((hRR.trans (min_le_right _ _)).trans_eq (by ring))⟩

/-- Objective smoothing bias bound for the non-convex regime under `ν ≤ safeSampleRadius`. -/
theorem safeSampleRadius_bias₀_le_nonConvex {m : ℕ} {c η R Lmax K M₀ Mmax ν : ℝ}
    (hη : 0 ≤ η) (hM₀ : M₀ ≤ Mmax) (hMmax : 0 < Mmax) (hν_nn : 0 ≤ ν)
    (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax) :
    ν * M₀ ≤ min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4) :=
  have hb := safeSampleRadius_mul_branches hM₀ hMmax hν_nn hν_le
  le_min (hb.1.trans (div_le_div_of_nonneg_left hη (by positivity)
    (le_mul_of_one_le_right (by positivity) (le_max_left 1 R)))) hb.2.2.1

/-- Constraint smoothing bias bound for the non-convex regime under `ν ≤ safeSampleRadius`. -/
theorem safeSampleRadius_biasCon_le_nonConvex {m : ℕ} {c η R Lmax K Mi Mmax ν : ℝ}
    (hc : 0 ≤ c) (hη : 0 ≤ η) (hMi : Mi ≤ Mmax) (hMmax : 0 < Mmax) (hν_nn : 0 ≤ ν)
    (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax) :
    ν * Mi ≤ min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8)) :=
  have hb := safeSampleRadius_mul_branches hMi hMmax hν_nn hν_le
  le_min (hb.2.1.trans (div_le_div_of_nonneg_left (mul_nonneg hc hη) (by positivity)
    (le_mul_of_one_le_right (by positivity) (le_max_left 1 R)))) (le_min hb.2.2.2.1 hb.2.2.2.2)

/-- Objective smoothing bias bound for the convex regime under `ν ≤ safeSampleRadius`. -/
theorem safeSampleRadius_bias₀_le_convex {m : ℕ} {c η R Lmax K M₀ Mmax ν : ℝ}
    (hη : 0 ≤ η) (hR : 0 < R) (hM₀ : M₀ ≤ Mmax) (hMmax : 0 < Mmax) (hν_nn : 0 ≤ ν)
    (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax) :
    ν * M₀ ≤ min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4) := by
  have hb := safeSampleRadius_mul_branches hM₀ hMmax hν_nn hν_le
  have hden : 2 * (3 * (m : ℝ) + 2) * R ≤ 4 * (3 * (m : ℝ) + 2) * max 1 R := by
    have := le_max_right 1 R; nlinarith [show (0 : ℝ) < 3 * (m : ℝ) + 2 by positivity]
  exact le_min (hb.1.trans (div_le_div_of_nonneg_left hη (by positivity) hden)) hb.2.2.1

/-- Constraint smoothing bias bound for the convex regime under `ν ≤ safeSampleRadius`. -/
theorem safeSampleRadius_biasCon_le_convex {m : ℕ} {c η R Lmax K Mi Mmax ν : ℝ}
    (hc : 0 ≤ c) (hη : 0 ≤ η) (hR : 0 < R) (hMi : Mi ≤ Mmax) (hMmax : 0 < Mmax)
    (hν_nn : 0 ≤ ν) (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax) :
    ν * Mi ≤ min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8)) := by
  have hb := safeSampleRadius_mul_branches hMi hMmax hν_nn hν_le
  have hden : 2 * (3 * (m : ℝ) + 2) * R ≤ 4 * (3 * (m : ℝ) + 2) * max 1 R := by
    have := le_max_right 1 R; nlinarith [show (0 : ℝ) < 3 * (m : ℝ) + 2 by positivity]
  exact le_min (hb.2.1.trans (div_le_div_of_nonneg_left (mul_nonneg hc hη) (by positivity) hden))
    (le_min hb.2.2.2.1 hb.2.2.2.2)

/-- Linear lower bound `kNu * η ≤ safeSampleRadius m c η R Lmax K Mmax` (`ν = Ω(η)`) for
`η ∈ (0, η₀]`. -/
theorem safeSampleRadius_ge_mul_eta {m : ℕ} {c η η₀ R Lmax K Mmax : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀) (hLmax : 0 < Lmax) (hK : 0 < K) (hMmax : 0 < Mmax) :
    let kNu := min ((2 * c) / (2 * Lmax + √(2 * c * η₀ * Mmax)))
      (min (min (1 / (4 * (3 * (m : ℝ) + 2) * max 1 R * Mmax))
          (c / (4 * (3 * (m : ℝ) + 2) * max 1 R * Mmax)))
        (min (K / (4 * Mmax * η₀)) (min (c * K / (Mmax * η₀)) (K / (8 * Mmax * η₀)))))
    0 < kNu ∧ kNu * η ≤ safeSampleRadius m c η R Lmax K Mmax := by
  intro kNu; have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  have hmax : (0 : ℝ) < max 1 R := lt_max_of_lt_left zero_lt_one
  refine ⟨lt_min (by positivity) (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))), ?_⟩
  rw [safeSampleRadius_apply]
  have go : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → kNu ≤ a / (b * η₀) → kNu * η ≤ a / b :=
    fun ha hb hk ↦ ((mul_le_mul_of_nonneg_right hk hη.le).trans
      (mul_le_mul_of_nonneg_left hη₀ (by positivity))).trans_eq (by field_simp [hη₀_pos.ne'])
  refine le_min ?_ (le_min (le_min ?_ ?_) (le_min ?_ (le_min ?_ ?_)))
  · rw [stepSafetyBound_apply, abs_of_pos hLmax]
    have hden : 2 * Lmax + √(2 * c * η * Mmax) ≤ 2 * Lmax + √(2 * c * η₀ * Mmax) := by gcongr
    exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) hη.le).trans_eq (by ring)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  · exact (mul_le_mul_of_nonneg_right (min_le_of_right_le (min_le_of_left_le (min_le_left _ _)))
      hη.le).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right (min_le_of_right_le (min_le_of_left_le (min_le_right _ _)))
      hη.le).trans_eq (by ring)
  · exact go hK.le (by positivity) (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  · exact go (by positivity) hMmax
      (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))))
  · exact go hK.le (by positivity)
      (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _))))

/-- **Query-point strict feasibility**: `closedBall x ν ⊆ P.strictFeasibleSet` whenever
`2 * c * η ≤ -P.con i x` and `ν ≤ stepSafetyBound (2 * c * η) Lmax Mmax`. -/
theorem closedBall_safeSampleRadius_subset_strictFeasibleSet {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ Lmax Mmax c η ν : ℝ} {L M : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hL : ∀ i, L i ≤ Lmax) (hM : ∀ i, M i ≤ Mmax)
    (hc : 0 < c) (hη : 0 < η) (hc_con : ∀ i, 2 * c * η ≤ -P.con i x)
    (hν_le : ν ≤ stepSafetyBound (2 * c * η) Lmax Mmax) :
    Metric.closedBall x ν ⊆ P.strictFeasibleSet ∧
      (∀ z ∈ Metric.closedBall x ν, ∀ i, P.con i z ≤ P.con i x / 2) ∧
      (∀ z ∈ Metric.closedBall x ν, ∀ i, -P.con i z ≤ 2 * (-P.con i x)) := by
  have hseg : ∀ z ∈ Metric.closedBall x ν, z ∈ P.strictFeasibleSet ∧
      (∀ i, P.con i z ≤ P.con i x / 2) ∧ (∀ i, -P.con i z ≤ 2 * (-P.con i x)) := fun z hz ↦ by
    have hstep : ∀ i : Fin m, (1 : ℝ) * ‖-(z - x)‖ ≤
        stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) (-(z - x))) (M i) := fun i ↦ by
      have hθ : |dirProj (∇ (P.con i) x) (-(z - x))| ≤ |Lmax| := by
        rw [abs_of_pos ((hls.2.2.1 i).trans_le (hL i))]
        exact (abs_dirProj_le_norm _ _).trans
          ((P.norm_gradient_con_le_of_strictFeasible hcon_cont hls hx i).trans (hL i))
      have hmono := (stepSafetyBound_mono (by positivity) (hc_con i) hθ
        ((hls.2.2.2.1 i).trans_le (hM i))).trans
        (stepSafetyBound_le_of_M_le (neg_pos.mpr (hx i)).le (hls.2.2.2.1 i) (hM i))
      calc (1 : ℝ) * ‖-(z - x)‖ = ‖z - x‖ := by rw [one_mul, norm_neg]
        _ ≤ ν := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        _ ≤ _ := hν_le.trans hmono
    simpa using lemma_adaptive_gamma hx hcon_cont hls zero_le_one hstep 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨fun z hz ↦ (hseg z hz).1, fun z hz ↦ (hseg z hz).2.1, fun z hz ↦ (hseg z hz).2.2⟩

/-- Every spherical query point `x + ν • s` (`‖s‖ = 1`) lies in `P.strictFeasibleSet`. -/
theorem sphere_query_mem_strictFeasibleSet {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ Lmax Mmax c η ν : ℝ} {L M : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hL : ∀ i, L i ≤ Lmax) (hM : ∀ i, M i ≤ Mmax)
    (hc : 0 < c) (hη : 0 < η) (hc_con : ∀ i, 2 * c * η ≤ -P.con i x) (hν_nn : 0 ≤ ν)
    (hν_le : ν ≤ stepSafetyBound (2 * c * η) Lmax Mmax)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    x + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.strictFeasibleSet :=
  (closedBall_safeSampleRadius_subset_strictFeasibleSet hx hcon_cont hls hL hM hc hη hc_con
    hν_le).1 (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hν_nn, norm_eq_of_mem_sphere s, mul_one])

/-- Gradient smoothing bias bounds on `P.strictFeasibleSet` whenever
`Metric.closedBall x ν ⊆ P.strictFeasibleSet`. -/
theorem strictFeasibleSet_mem_ball_bias_le {d m : ℕ} {P : BarrierProgram d m} {L₀ M₀ ν : ℝ}
    {L M : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hobj_cont : Continuous P.obj)
    (hcon_cont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hν : 0 < ν) (hball : Metric.closedBall x ν ⊆ P.strictFeasibleSet) :
    ‖∇ (NonsmoothOptimization.ballSmoothedFun ν P.obj) x - ∇ P.obj x‖ ≤ ν * M₀ ∧
      ∀ i, ‖∇ (NonsmoothOptimization.ballSmoothedFun ν (P.con i)) x -
        ∇ (P.con i) x‖ ≤ ν * M i := by
  have hopen := P.isOpen_strictFeasibleSet hcon_cont
  have hsub := P.strictFeasibleSet_subset_feasibleSet
  exact ⟨norm_gradient_ballSmoothedFun_sub_le hobj_cont hν hls.2.1.le hopen hball
      (fun z hz ↦ hls.2.2.2.2.1 z (hsub hz))
      (fun y hy z hz ↦ hls.2.2.2.2.2.2.2.2.1 y (hsub hy) z (hsub hz)),
    fun i ↦ norm_gradient_ballSmoothedFun_sub_le (hcon_cont i) hν (hls.2.2.2.1 i).le hopen hball
      (fun z hz ↦ hls.2.2.2.2.2.1 i z (hsub hz))
      (fun y hy z hz ↦ hls.2.2.2.2.2.2.2.2.2 i y (hsub hy) z (hsub hz))⟩

/-- Trajectory query-point strict feasibility along `t ≤ T`. -/
theorem forall_zerothOrder_queries_strictFeasible {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ Lmax Mmax c η ν : ℝ} {L M : Fin m → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hcon_cont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hL : ∀ i, L i ≤ Lmax) (hM : ∀ i, M i ≤ Mmax) (hc : 0 < c) (hη : 0 < η) (hν_nn : 0 ≤ ν)
    (hν_le : ν ≤ stepSafetyBound (2 * c * η) Lmax Mmax)
    (hx : ∀ t ≤ T, x t ∈ P.strictFeasibleSet ∧ ∀ i, 2 * c * η ≤ -P.con i (x t)) :
    ∀ t ≤ T, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      x t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.strictFeasibleSet ∧
        x t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.feasibleSet := fun t ht s ↦
  have hmem := sphere_query_mem_strictFeasibleSet (hx t ht).1 hcon_cont hls hL hM hc hη
    (hx t ht).2 hν_nn hν_le s
  ⟨hmem, P.strictFeasibleSet_subset_feasibleSet hmem⟩

end SafeRadius

/-! ### 2. Sub-Gaussian Concentration for the Zeroth-Order Estimator -/

section SubGaussianEstimator

private lemma integral_sphereDiffTerm_eq_public {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {ν : ℝ} (hν : 0 < ν)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((d : ℝ) / ν) •
        ((f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) • (s : EuclideanSpace ℝ (Fin d)))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x := by
  have hint := integrable_zerothOrderSingleGrad (d := d) (ΩNoise := Unit)
    (μNoise := Measure.dirac ()) (ξPlus := fun _ ↦ 0) (ξMinus := fun _ ↦ 0) hf
    (integrable_zero _ _ _) (integrable_zero _ _ _) ν x
  have h0 := integral_zerothOrderSingleGrad_eq (d := d) (ΩNoise := Unit)
    (μNoise := Measure.dirac ()) (ξPlus := fun _ ↦ 0) (ξMinus := fun _ ↦ 0) hf hν
    (integrable_zero _ _ _) (by simp) (integrable_zero _ _ _) (by simp) (x := x)
  rw [uniformSphereNoiseMeasure_def] at hint h0; rw [integral_prod _ hint] at h0
  simpa [zerothOrderSingleGrad_apply] using h0

/-- **Vector sub-Gaussian concentration for `zerothOrderSingleGrad`**: when `f` is continuous
and `L`-Lipschitz at `x` on `S ⊇ closedBall x ν` and additive noises `ξPlus, ξMinus` are
`cPlus`- and `cMinus`-sub-Gaussian, the centered single-sample estimator around
`∇ (ballSmoothedFun ν f) x` is `IsSubgaussianVec` with parameter
`(d * L)^2 + (d / ν)^2 * (√cPlus + √cMinus)^2`. -/
theorem isSubgaussianVec_zerothOrderSingleGrad_sub {d : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {ξPlus ξMinus : ΩNoise → ℝ} {ν L : ℝ} {cPlus cMinus : ℝ≥0} {x : EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hν : 0 < ν) (hL : 0 ≤ L) (hsub : Metric.closedBall x ν ⊆ S)
    (hlip : ∀ y ∈ S, |f y - f x| ≤ L * ‖y - x‖) (hξPlus : HasSubgaussianMGF ξPlus cPlus μNoise)
    (hξMinus : HasSubgaussianMGF ξMinus cMinus μNoise) :
    IsSubgaussianVec (fun p ↦ zerothOrderSingleGrad f ξPlus ξMinus ν x p -
        ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x)
      (⟨(d : ℝ) ^ 2 * L ^ 2, by positivity⟩ +
        ⟨((d : ℝ) / ν) ^ 2, by positivity⟩ * (cPlus.sqrt + cMinus.sqrt) ^ 2)
      (uniformSphereNoiseMeasure d μNoise) := by
  let E := EuclideanSpace ℝ (Fin d); let Sph := Metric.sphere (0 : E) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E
  have hnt : Nontrivial E := ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0, fun h ↦ by
    have h0 := congrArg (fun z : E ↦ z ⟨0, NeZero.pos d⟩) h; simp at h0⟩⟩
  let cR : ℝ≥0 := ⟨(d : ℝ) ^ 2 * L ^ 2, by positivity⟩
  let cQ : ℝ≥0 := ⟨((d : ℝ) / ν) ^ 2, by positivity⟩ * (cPlus.sqrt + cMinus.sqrt) ^ 2
  let X_sphere : Sph → E := fun s ↦ ((d : ℝ) / ν) • ((f (x + ν • (s : E)) - f x) • (s : E))
  have hX_bound : ∀ s, ‖X_sphere s‖ ≤ (d : ℝ) * L := fun s ↦ by
    have hmem : x + ν • (s : E) ∈ Metric.closedBall x ν := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hν.le, norm_eq_of_mem_sphere s, mul_one]
    have hlip_s := hlip _ (hsub hmem)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hν.le,
      norm_eq_of_mem_sphere s, mul_one] at hlip_s
    rw [show ‖X_sphere s‖ = ((d : ℝ) / ν) * |f (x + ν • (s : E)) - f x| by
      simp [X_sphere, norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg d) hν.le),
        norm_eq_of_mem_sphere s]]
    exact (mul_le_mul_of_nonneg_left hlip_s (by positivity)).trans_eq (by field_simp [hν.ne'])
  have hX_cont : Continuous X_sphere := by fun_prop
  have hX_int : Integrable X_sphere μS :=
    Integrable.of_bound hX_cont.aestronglyMeasurable ((d : ℝ) * L) (ae_of_all _ hX_bound)
  have hX_mean := integral_sphereDiffTerm_eq_public hf hν x
  have hnoise : HasSubgaussianMGF (fun ω ↦ ξPlus ω - ξMinus ω)
      ((cPlus.sqrt + cMinus.sqrt) ^ 2) μNoise :=
    (hξPlus.add hξMinus.neg).congr (ae_of_all _ fun ω ↦ by simp [sub_eq_add_neg])
  rw [isSubgaussianVec_iff_forall_norm_le_one]; intro u hu
  have hus : ∀ s : Sph, |⟪u, (s : E)⟫_ℝ| ≤ 1 := fun s ↦ (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hu (norm_eq_of_mem_sphere s).le (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  let r : Sph → E := fun s ↦ X_sphere s - ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x
  let q : Sph → ΩNoise → E := fun s ω ↦ ((d : ℝ) / ν) • ((ξPlus ω - ξMinus ω) • (s : E))
  have hXu_cont : Continuous (fun s ↦ ⟪u, X_sphere s⟫_ℝ) := continuous_const.inner hX_cont
  have hXu_bound : ∀ s, |⟪u, X_sphere s⟫_ℝ| ≤ (d : ℝ) * L := fun s ↦
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hu (hX_bound s) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hXu_mean : ∫ s, ⟪u, X_sphere s⟫_ℝ ∂μS =
      ⟪u, ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x⟫_ℝ := by
    rw [show (fun s ↦ ⟪u, X_sphere s⟫_ℝ) = fun s ↦ (InnerProductSpace.toDual ℝ E u) (X_sphere s)
      from rfl, ContinuousLinearMap.integral_comp_comm _ hX_int,
      InnerProductSpace.toDual_apply_apply, hX_mean]
  have hr_subG : HasSubgaussianMGF (fun s ↦ ⟪u, r s⟫_ℝ) cR μS := by
    have hhoeff := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μS)
      (a := -((d : ℝ) * L)) (b := (d : ℝ) * L) hXu_cont.aemeasurable
      (ae_of_all _ fun s ↦ abs_le.mp (hXu_bound s))
    have hcR_eq : (‖(d : ℝ) * L - -((d : ℝ) * L)‖₊ / 2) ^ 2 = cR := NNReal.coe_injective <| by
      rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat,
        show (d : ℝ) * L - -((d : ℝ) * L) = 2 * ((d : ℝ) * L) by ring,
        Real.norm_of_nonneg (by positivity)]
      change _ = (d : ℝ) ^ 2 * L ^ 2; ring
    exact (hcR_eq ▸ hhoeff).congr
      (ae_of_all _ fun s ↦ by dsimp only [r]; rw [hXu_mean, inner_sub_right])
  have hq_subG : ∀ s, HasSubgaussianMGF (fun ω ↦ ⟪u, q s ω⟫_ℝ) cQ μNoise := fun s ↦ by
    let coeff : ℝ := ((d : ℝ) / ν) * ⟪u, (s : E)⟫_ℝ
    have hsq : ⟪u, (s : E)⟫_ℝ ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hus s, abs_nonneg ⟪u, (s : E)⟫_ℝ]
    have hc_le :
        NNReal.mk (coeff ^ 2) (sq_nonneg coeff) * (cPlus.sqrt + cMinus.sqrt) ^ 2 ≤ cQ := by
      rw [← NNReal.coe_le_coe]; simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_mk, cQ]
      exact mul_le_mul_of_nonneg_right ((show coeff ^ 2 = ((d : ℝ) / ν) ^ 2 *
        ⟪u, (s : E)⟫_ℝ ^ 2 from by dsimp [coeff]; ring) ▸
        (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (mul_one _)) (sq_nonneg _)
    refine ((hnoise.const_mul coeff).mono hc_le).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [q, coeff, real_inner_smul_right]; ring
  have hsplit : (fun p ↦ ⟪u, zerothOrderSingleGrad f ξPlus ξMinus ν x p -
      ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x⟫_ℝ) =
      fun p ↦ ⟪u, r p.1⟫_ℝ + ⟪u, q p.1 p.2⟫_ℝ := funext fun p ↦ by
    have hv : zerothOrderSingleGrad f ξPlus ξMinus ν x p -
        ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x = r p.1 + q p.1 p.2 := by
      simp only [r, q, X_sphere, zerothOrderSingleGrad_apply]
      rw [show (f (x + ν • (p.1 : E)) + ξPlus p.2) - (f x + ξMinus p.2) =
        (f (x + ν • (p.1 : E)) - f x) + (ξPlus p.2 - ξMinus p.2) by ring, add_smul, smul_add]
      abel
    rw [hv, inner_add_right]
  rw [hsplit, uniformSphereNoiseMeasure_def]
  have hr_bound : ∀ s, |⟪u, r s⟫_ℝ| ≤ 2 * (d : ℝ) * L := fun s ↦ by
    have hXu_int : Integrable (fun s' ↦ ‖⟪u, X_sphere s'⟫_ℝ‖) μS :=
      (Integrable.of_bound hXu_cont.aestronglyMeasurable ((d : ℝ) * L)
        (ae_of_all _ hXu_bound)).norm
    have hmean_norm : |⟪u, ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x⟫_ℝ| ≤ (d : ℝ) * L := by
      rw [← hXu_mean, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans ((integral_mono hXu_int (integrable_const _)
        fun s' ↦ by simpa using hXu_bound s').trans_eq (by simp [μS]))
    rw [show ⟪u, r s⟫_ℝ = ⟪u, X_sphere s⟫_ℝ -
      ⟪u, ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x⟫_ℝ by dsimp [r]; rw [inner_sub_right]]
    exact (abs_sub _ _).trans (by linarith [hXu_bound s])
  have hint_exp : ∀ t : ℝ, Integrable (fun p : Sph × ΩNoise ↦
      Real.exp (t * (⟪u, r p.1⟫_ℝ + ⟪u, q p.1 p.2⟫_ℝ))) (μS.prod μNoise) := fun t ↦ by
    have haes_r : AEStronglyMeasurable (fun p : Sph × ΩNoise ↦ ⟪u, r p.1⟫_ℝ) (μS.prod μNoise) :=
      ((continuous_const.inner (hX_cont.sub continuous_const)).measurable.comp
        measurable_fst).aestronglyMeasurable
    have hq1_cont : Continuous (fun s : Sph ↦ ((d : ℝ) / ν) * ⟪u, (s : E)⟫_ℝ) := by fun_prop
    have haes_q : AEStronglyMeasurable (fun p : Sph × ΩNoise ↦ ⟪u, q p.1 p.2⟫_ℝ)
        (μS.prod μNoise) :=
      ((hq1_cont.measurable.comp measurable_fst).aestronglyMeasurable.mul
        (hnoise.aestronglyMeasurable.comp_measurePreserving
          (measurePreserving_snd (μ := μS) (ν := μNoise)))).congr (ae_of_all _ fun p ↦ by
        simp only [q, real_inner_smul_right, Pi.mul_apply, Function.comp_def]; ring)
    have hdom : Integrable (fun ω ↦ Real.exp (|t| * (2 * (d : ℝ) * L)) *
        (Real.exp ((t * ((d : ℝ) / ν)) * (ξPlus ω - ξMinus ω)) +
          Real.exp (-(t * ((d : ℝ) / ν)) * (ξPlus ω - ξMinus ω)))) μNoise :=
      ((hnoise.integrable_exp_mul _).add (hnoise.integrable_exp_mul _)).const_mul _
    refine Integrable.mono' (measurePreserving_snd.integrable_comp_of_integrable hdom)
      (Real.continuous_exp.comp_aestronglyMeasurable ((haes_r.add haes_q).const_mul t))
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_add t, Real.exp_add]
    have h1 : Real.exp (t * ⟪u, r p.1⟫_ℝ) ≤ Real.exp (|t| * (2 * (d : ℝ) * L)) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hr_bound p.1) (abs_nonneg t)))
    have hle_abs : t * ⟪u, q p.1 p.2⟫_ℝ ≤ |t * ((d : ℝ) / ν) * (ξPlus p.2 - ξMinus p.2)| := by
      rw [show t * ⟪u, q p.1 p.2⟫_ℝ = (t * ((d : ℝ) / ν) * (ξPlus p.2 - ξMinus p.2)) *
          ⟪u, (p.1 : E)⟫_ℝ by simp only [q, real_inner_smul_right]; ring]
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        ((mul_le_mul_of_nonneg_left (hus p.1) (abs_nonneg _)).trans_eq (mul_one _)))
    have h2 : Real.exp (t * ⟪u, q p.1 p.2⟫_ℝ) ≤
        Real.exp ((t * ((d : ℝ) / ν)) * (ξPlus p.2 - ξMinus p.2)) +
          Real.exp (-(t * ((d : ℝ) / ν)) * (ξPlus p.2 - ξMinus p.2)) := by
      rcases le_total 0 ((t * ((d : ℝ) / ν)) * (ξPlus p.2 - ξMinus p.2)) with hp | hn
      · rw [abs_of_nonneg hp] at hle_abs
        exact (Real.exp_le_exp.mpr hle_abs).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_nonpos hn] at hle_abs
        exact (Real.exp_le_exp.mpr (by linarith)).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
  refine ⟨hint_exp, fun t ↦ ?_⟩; rw [mgf, integral_prod _ (hint_exp t)]
  have hinner_eq : ∀ s, (∫ ω, Real.exp (t * (⟪u, r s⟫_ℝ + ⟪u, q s ω⟫_ℝ)) ∂μNoise) =
      Real.exp (t * ⟪u, r s⟫_ℝ) * mgf (fun ω ↦ ⟪u, q s ω⟫_ℝ) μNoise t := fun s ↦ by
    simp_rw [mul_add, Real.exp_add, integral_const_mul, mgf]
  simp_rw [hinner_eq]
  calc ∫ s, Real.exp (t * ⟪u, r s⟫_ℝ) * mgf (fun ω ↦ ⟪u, q s ω⟫_ℝ) μNoise t ∂μS
      ≤ ∫ s, Real.exp (t * ⟪u, r s⟫_ℝ) * Real.exp ((cQ : ℝ) * t ^ 2 / 2) ∂μS :=
        integral_mono ((hint_exp t).integral_prod_left.congr (ae_of_all _ hinner_eq))
          ((hr_subG.integrable_exp_mul t).mul_const _)
          fun s ↦ mul_le_mul_of_nonneg_left ((hq_subG s).mgf_le t) (Real.exp_pos _).le
    _ = mgf (fun s ↦ ⟪u, r s⟫_ℝ) μS t * Real.exp ((cQ : ℝ) * t ^ 2 / 2) := by
        rw [integral_mul_const, mgf]
    _ ≤ Real.exp ((cR : ℝ) * t ^ 2 / 2) * Real.exp ((cQ : ℝ) * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (hr_subG.mgf_le t) (Real.exp_pos _).le
    _ = Real.exp (((cR + cQ : ℝ≥0) : ℝ) * t ^ 2 / 2) := by rw [← Real.exp_add]; push_cast; ring_nf

/-- Sub-Gaussian gradient variance-proxy upper bound `√(d^2 Lmax^2 + 4 d^2 σ^2 / ν^2)`
for `zerothOrderSingleGrad`. -/
noncomputable def zerothOrderSigmaGradMax (d : ℕ) (ν Lmax σ : ℝ) : ℝ :=
  √((d : ℝ) ^ 2 * Lmax ^ 2 + 4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2)

/-- Unapplied definitional equation for `zerothOrderSigmaGradMax`. -/
theorem zerothOrderSigmaGradMax_def (d : ℕ) (ν Lmax : ℝ) : zerothOrderSigmaGradMax d ν Lmax =
    fun σ ↦ √((d : ℝ) ^ 2 * Lmax ^ 2 + 4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2) := rfl

/-- Pointwise evaluation of `zerothOrderSigmaGradMax`. -/
@[simp, grind =]
theorem zerothOrderSigmaGradMax_apply (d : ℕ) (ν Lmax σ : ℝ) :
    zerothOrderSigmaGradMax d ν Lmax σ =
      √((d : ℝ) ^ 2 * Lmax ^ 2 + 4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2) := rfl

/-- Nonnegativity of `zerothOrderSigmaGradMax`. -/
theorem zerothOrderSigmaGradMax_nonneg (d : ℕ) (ν Lmax σ : ℝ) :
    0 ≤ zerothOrderSigmaGradMax d ν Lmax σ := Real.sqrt_nonneg _

/-- Squared value of `zerothOrderSigmaGradMax`. -/
theorem zerothOrderSigmaGradMax_sq (d : ℕ) (ν Lmax σ : ℝ) :
    zerothOrderSigmaGradMax d ν Lmax σ ^ 2 =
      (d : ℝ) ^ 2 * Lmax ^ 2 + 4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2 :=
  zerothOrderSigmaGradMax_apply d ν Lmax σ ▸ Real.sq_sqrt (by positivity)

/-- `O(d² / η²)` bound on `zerothOrderSigmaGradMax ^ 2` for `0 < η ≤ η₀`, `kNu * η ≤ ν`. -/
theorem zerothOrderSigmaGradMax_sq_le (d : ℕ) {ν η η₀ kNu : ℝ} (Lmax σ : ℝ)
    (hkNu : 0 < kNu) (hη : 0 < η) (hη₀ : η ≤ η₀) (hν : kNu * η ≤ ν) :
    zerothOrderSigmaGradMax d ν Lmax σ ^ 2 ≤
      (Lmax ^ 2 * η₀ ^ 2 + 4 * σ ^ 2 / kNu ^ 2) * (d : ℝ) ^ 2 / η ^ 2 := by
  rw [zerothOrderSigmaGradMax_sq]
  have h1 : (d : ℝ) ^ 2 * Lmax ^ 2 ≤ Lmax ^ 2 * η₀ ^ 2 * (d : ℝ) ^ 2 / η ^ 2 :=
    ((mul_le_mul_of_nonneg_left ((one_le_div (sq_pos_of_pos hη)).mpr
      (pow_le_pow_left₀ hη.le hη₀ 2)) (by positivity)).trans_eq' (mul_one _)).trans_eq (by ring)
  have h2 : 4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2 ≤ (4 * σ ^ 2 / kNu ^ 2) * (d : ℝ) ^ 2 / η ^ 2 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hν 2)).trans_eq (by ring)
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Bundles sub-Gaussian value/gradient parameters and smoothing bias bounds for
`zerothOrderStochasticOracle`. -/
theorem zerothOrderStochasticOracle_subgaussian_hypotheses {d m : ℕ} [NeZero d]
    {ΩNoise : Type*} [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise}
    [IsProbabilityMeasure μNoise] {P : BarrierProgram d m}
    {L₀ M₀ Lmax σ ν : ℝ} {L M : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ}
    {cObjPlus cObjMinus : ℝ≥0} {cConPlus cConMinus : Fin m → ℝ≥0}
    (hobj_cont : Continuous P.obj) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax)
    (hν : 0 < ν) (hball : Metric.closedBall x ν ⊆ P.strictFeasibleSet)
    (hξObjPlus : HasSubgaussianMGF ξObjPlus cObjPlus μNoise)
    (hξObjMinus : HasSubgaussianMGF ξObjMinus cObjMinus μNoise)
    (hξConPlus : ∀ i, HasSubgaussianMGF (ξConPlus i) (cConPlus i) μNoise)
    (hξConMinus : ∀ i, HasSubgaussianMGF (ξConMinus i) (cConMinus i) μNoise)
    (hcObjPlus : (cObjPlus : ℝ) ≤ σ ^ 2) (hcObjMinus : (cObjMinus : ℝ) ≤ σ ^ 2)
    (hcConPlus : ∀ i, (cConPlus i : ℝ) ≤ σ ^ 2) (hcConMinus : ∀ i, (cConMinus i : ℝ) ≤ σ ^ 2) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let μ := uniformSphereNoiseMeasure d μNoise
    let cGrad₀ := ⟨(d : ℝ) ^ 2 * L₀ ^ 2, by positivity⟩ +
      ⟨((d : ℝ) / ν) ^ 2, by positivity⟩ * (cObjPlus.sqrt + cObjMinus.sqrt) ^ 2
    let cGrad : Fin m → ℝ≥0 := fun i ↦ ⟨(d : ℝ) ^ 2 * L i ^ 2, by positivity⟩ +
      ⟨((d : ℝ) / ν) ^ 2, by positivity⟩ * ((cConPlus i).sqrt + (cConMinus i).sqrt) ^ 2
    (∀ i, HasSubgaussianMGF (fun p ↦ O.valCon i x p - P.con i x) (cConMinus i) μ) ∧
    IsSubgaussianVec (fun p ↦ O.gradObj x p - ∫ p', O.gradObj x p' ∂μ) cGrad₀ μ ∧
    (∀ i, IsSubgaussianVec (fun p ↦ O.gradCon i x p - ∫ p', O.gradCon i x p' ∂μ) (cGrad i) μ) ∧
    (cGrad₀ : ℝ) ≤ zerothOrderSigmaGradMax d ν Lmax σ ^ 2 ∧
    (∀ i, (cGrad i : ℝ) ≤ zerothOrderSigmaGradMax d ν Lmax σ ^ 2) ∧
    ‖(∫ p, O.gradObj x p ∂μ) - ∇ P.obj x‖ ≤ ν * M₀ ∧
    (∀ i, ‖(∫ p, O.gradCon i x p ∂μ) - ∇ (P.con i) x‖ ≤ ν * M i) := by
  intro O μ cGrad₀ cGrad
  have hx := hball (Metric.mem_closedBall_self hν.le)
  have hsub := P.strictFeasibleSet_subset_feasibleSet
  have hval : ∀ i, HasSubgaussianMGF (fun p ↦ O.valCon i x p - P.con i x) (cConMinus i) μ :=
    fun i ↦ by
      have hmp : μ.map Prod.snd = μNoise := by
        dsimp [μ]; rw [uniformSphereNoiseMeasure_def]; exact measurePreserving_snd.map_eq
      exact ((by rw [hmp]; exact hξConMinus i : HasSubgaussianMGF (ξConMinus i) (cConMinus i)
        (μ.map Prod.snd)).of_map measurable_snd.aemeasurable).congr
        (ae_of_all _ fun p ↦ by simp [O])
  have hmean₀ : ∫ p, O.gradObj x p ∂μ = ∇ (NonsmoothOptimization.ballSmoothedFun ν P.obj) x :=
    integral_zerothOrderSingleGrad_eq hobj_cont hν hξObjPlus.integrable
      hξObjPlus.integral_eq_zero hξObjMinus.integrable hξObjMinus.integral_eq_zero
  have hmeanC : ∀ i, ∫ p, O.gradCon i x p ∂μ =
      ∇ (NonsmoothOptimization.ballSmoothedFun ν (P.con i)) x := fun i ↦
    integral_zerothOrderSingleGrad_eq (hcon_cont i) hν (hξConPlus i).integrable
      (hξConPlus i).integral_eq_zero (hξConMinus i).integrable (hξConMinus i).integral_eq_zero
  have hsg₀ := isSubgaussianVec_zerothOrderSingleGrad_sub hobj_cont hν hls.1.le hball
    (fun y hy ↦ hls.2.2.2.2.2.2.1 y (hsub hy) x (hsub hx)) hξObjPlus hξObjMinus
  have hsgC : ∀ i, IsSubgaussianVec (fun p ↦ O.gradCon i x p - ∫ p', O.gradCon i x p' ∂μ)
      (cGrad i) μ := fun i ↦ by
    have h := isSubgaussianVec_zerothOrderSingleGrad_sub (hcon_cont i) hν (hls.2.2.1 i).le hball
      (fun y hy ↦ hls.2.2.2.2.2.2.2.1 i y (hsub hy) x (hsub hx)) (hξConPlus i) (hξConMinus i)
    rw [hmeanC i]; simpa only [O, zerothOrderStochasticOracle_gradCon] using h
  have hcGrad_le : ∀ {L' : ℝ} {cp cm : ℝ≥0}, 0 ≤ L' → L' ≤ Lmax →
      (cp : ℝ) ≤ σ ^ 2 → (cm : ℝ) ≤ σ ^ 2 →
      ((⟨(d : ℝ) ^ 2 * L' ^ 2, by positivity⟩ +
        ⟨((d : ℝ) / ν) ^ 2, by positivity⟩ * (cp.sqrt + cm.sqrt) ^ 2 : ℝ≥0) : ℝ) ≤
        zerothOrderSigmaGradMax d ν Lmax σ ^ 2 := fun {L' cp cm} hL'0 hL' hcp hcm ↦ by
    rw [zerothOrderSigmaGradMax_sq]
    have ha := Real.sqrt_sq_eq_abs σ ▸ Real.sqrt_le_sqrt hcp
    have hb := Real.sqrt_sq_eq_abs σ ▸ Real.sqrt_le_sqrt hcm
    have hσ_sq : ((cp.sqrt + cm.sqrt : ℝ≥0) : ℝ) ^ 2 ≤ 4 * σ ^ 2 :=
      calc ((cp.sqrt + cm.sqrt : ℝ≥0) : ℝ) ^ 2 = (√(cp : ℝ) + √(cm : ℝ)) ^ 2 := by simp
        _ ≤ (2 * |σ|) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = 4 * σ ^ 2 := by rw [mul_pow, sq_abs]; ring
    have h1 := pow_le_pow_left₀ hL'0 hL' 2
    calc (d : ℝ) ^ 2 * L' ^ 2 + ((d : ℝ) / ν) ^ 2 * ((cp.sqrt + cm.sqrt : ℝ≥0) : ℝ) ^ 2
        ≤ (d : ℝ) ^ 2 * Lmax ^ 2 + ((d : ℝ) / ν) ^ 2 * (4 * σ ^ 2) := by gcongr
      _ = (d : ℝ) ^ 2 * Lmax ^ 2 + 4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2 := by ring
  have hbias := strictFeasibleSet_mem_ball_bias_le hobj_cont hcon_cont hls hν hball
  refine ⟨hval, ?_, hsgC, hcGrad_le hls.1.le hL₀ hcObjPlus hcObjMinus,
    fun i ↦ hcGrad_le (hls.2.2.1 i).le (hL i) (hcConPlus i) (hcConMinus i), ?_, fun i ↦ ?_⟩
  · rw [hmean₀]; simpa only [O, zerothOrderStochasticOracle_gradObj] using hsg₀
  · rw [hmean₀]; exact hbias.1
  · rw [hmeanC i]; exact hbias.2 i

/-- Per-step good-event predicate for a stochastic-oracle `LB-SGD` mini-batch `b` at iterate `x`. -/
def zerothOrderGoodStep {d m : ℕ} {Ω : Type*} (P : BarrierProgram d m)
    (O : StochasticOracle d m Ω) (η K : ℝ) (radVal radGrad bCon : Fin m → ℝ) (errBound : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (b : Fin n → Ω) : Prop :=
  let g₀ := batchAvgVec (O.gradObj x) n b; let gCon := fun i ↦ batchAvgVec (O.gradCon i x) n b
  let barAlpha := fun i ↦ -batchAvgScalar (O.valCon i x) n b
  let g := oracleLBGradEst O η x n b; let alphaLow := fun i ↦ barAlpha i - radVal i
  let thetaHat := fun i ↦ |dirProj (gCon i) g| + bCon i + radGrad i
  (∀ i, (-P.con i x) / 2 ≤ alphaLow i ∧ alphaLow i ≤ -P.con i x) ∧
  (∀ i, |dirProj (∇ (P.con i) x) g| ≤ thetaHat i) ∧ ‖g₀‖ ≤ K ∧ (∀ i, ‖gCon i‖ ≤ K) ∧
  (∀ i, ‖gCon i - ∇ (P.con i) x‖ ≤ (-P.con i x) * K / η) ∧
  (∀ i, |barAlpha i - (-P.con i x)| ≤ min ((-P.con i x) / 2) ((-P.con i x) ^ 2 / (2 * η))) ∧
  (∀ i, |thetaHat i| ≤ K) ∧ ‖g - P.logBarrierGrad η x‖ ≤ errBound

/-- Unapplied definitional equation for `zerothOrderGoodStep`. -/
theorem zerothOrderGoodStep_def {d m : ℕ} {Ω : Type*} (P : BarrierProgram d m)
    (O : StochasticOracle d m Ω) (η K : ℝ) (radVal radGrad bCon : Fin m → ℝ) (errBound : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    zerothOrderGoodStep P O η K radVal radGrad bCon errBound x n = fun b ↦
      let g₀ := batchAvgVec (O.gradObj x) n b
      let gCon := fun i ↦ batchAvgVec (O.gradCon i x) n b
      let barAlpha := fun i ↦ -batchAvgScalar (O.valCon i x) n b
      let g := oracleLBGradEst O η x n b; let alphaLow := fun i ↦ barAlpha i - radVal i
      let thetaHat := fun i ↦ |dirProj (gCon i) g| + bCon i + radGrad i
      (∀ i, (-P.con i x) / 2 ≤ alphaLow i ∧ alphaLow i ≤ -P.con i x) ∧
      (∀ i, |dirProj (∇ (P.con i) x) g| ≤ thetaHat i) ∧ ‖g₀‖ ≤ K ∧ (∀ i, ‖gCon i‖ ≤ K) ∧
      (∀ i, ‖gCon i - ∇ (P.con i) x‖ ≤ (-P.con i x) * K / η) ∧
      (∀ i, |barAlpha i - (-P.con i x)| ≤ min ((-P.con i x) / 2) ((-P.con i x) ^ 2 / (2 * η))) ∧
      (∀ i, |thetaHat i| ≤ K) ∧ ‖g - P.logBarrierGrad η x‖ ≤ errBound := rfl

/-- Pointwise equivalence for `zerothOrderGoodStep`. -/
@[simp, grind =]
theorem zerothOrderGoodStep_iff {d m : ℕ} {Ω : Type*} (P : BarrierProgram d m)
    (O : StochasticOracle d m Ω) (η K : ℝ) (radVal radGrad bCon : Fin m → ℝ) (errBound : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (b : Fin n → Ω) :
    zerothOrderGoodStep P O η K radVal radGrad bCon errBound x n b ↔
      let g₀ := batchAvgVec (O.gradObj x) n b
      let gCon := fun i ↦ batchAvgVec (O.gradCon i x) n b
      let barAlpha := fun i ↦ -batchAvgScalar (O.valCon i x) n b
      let g := oracleLBGradEst O η x n b; let alphaLow := fun i ↦ barAlpha i - radVal i
      let thetaHat := fun i ↦ |dirProj (gCon i) g| + bCon i + radGrad i
      (∀ i, (-P.con i x) / 2 ≤ alphaLow i ∧ alphaLow i ≤ -P.con i x) ∧
      (∀ i, |dirProj (∇ (P.con i) x) g| ≤ thetaHat i) ∧ ‖g₀‖ ≤ K ∧ (∀ i, ‖gCon i‖ ≤ K) ∧
      (∀ i, ‖gCon i - ∇ (P.con i) x‖ ≤ (-P.con i x) * K / η) ∧
      (∀ i, |barAlpha i - (-P.con i x)| ≤ min ((-P.con i x) / 2) ((-P.con i x) ^ 2 / (2 * η))) ∧
      (∀ i, |thetaHat i| ≤ K) ∧ ‖g - P.logBarrierGrad η x‖ ≤ errBound := Iff.rfl

/-- Single-step zeroth-order non-convex good-step guarantee under `batchSizeNonConvex`. -/
theorem probReal_zerothOrder_nonConvex_goodStep_ge {d m : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    {P : BarrierProgram d m} {x : EuclideanSpace ℝ (Fin d)}
    {c η R L₀ M₀ Lmax Mmax K σ σValMax δVal δGrad ν : ℝ} {L M : Fin m → ℝ}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ}
    {cObjPlus cObjMinus : ℝ≥0} {cConPlus cConMinus : Fin m → ℝ≥0} {n : ℕ}
    (hx : x ∈ P.strictFeasibleSet) (hobj_cont : Continuous P.obj)
    (hcon_cont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hc : 0 < c) (hη : 0 < η) (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax) (hLmax : 0 < Lmax)
    (hLK : 2 * Lmax ≤ K) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax) (hMmax : 0 < Mmax)
    (hc_con : ∀ i, 2 * (c * η) ≤ -P.con i x) (hν_pos : 0 < ν)
    (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax)
    (hξObjPlus : HasSubgaussianMGF ξObjPlus cObjPlus μNoise)
    (hξObjMinus : HasSubgaussianMGF ξObjMinus cObjMinus μNoise)
    (hξConPlus : ∀ i, HasSubgaussianMGF (ξConPlus i) (cConPlus i) μNoise)
    (hξConMinus : ∀ i, HasSubgaussianMGF (ξConMinus i) (cConMinus i) μNoise)
    (hcObjPlus : (cObjPlus : ℝ) ≤ σ ^ 2) (hcObjMinus : (cObjMinus : ℝ) ≤ σ ^ 2)
    (hcConPlus : ∀ i, (cConPlus i : ℝ) ≤ σ ^ 2) (hcConMinus : ∀ i, (cConMinus i : ℝ) ≤ σ ^ 2)
    (hσ_nn : 0 ≤ σ) (hσ_val : σ ≤ σValMax) (hδVal0 : 0 < δVal) (hδVal1 : δVal ≤ 1)
    (hδGrad0 : 0 < δGrad) (hδGrad1 : δGrad ≤ 1)
    (hn : batchSizeNonConvex m d c η Lmax K σValMax
      (zerothOrderSigmaGradMax d ν Lmax σ) (min δVal δGrad) ≤ n) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let radVal : Fin m → ℝ := fun i ↦ √(2 * ((cConMinus i : ℝ) / n) * Real.log (2 / δVal))
    let cGrad : Fin m → ℝ≥0 := fun i ↦ ⟨(d : ℝ) ^ 2 * L i ^ 2, by positivity⟩ +
      ⟨((d : ℝ) / ν) ^ 2, by positivity⟩ * ((cConPlus i).sqrt + (cConMinus i).sqrt) ^ 2
    let radGrad : Fin m → ℝ := fun i ↦
      √(8 * ((cGrad i : ℝ) / n) * (d * Real.log 5 + Real.log (1 / δGrad)))
    1 - ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad) ≤
      (batchMeasure (uniformSphereNoiseMeasure d μNoise) n).real
        {ω | zerothOrderGoodStep P O η K radVal radGrad (fun i ↦ ν * M i) (η / 4) x n ω} := by
  have hball := (closedBall_safeSampleRadius_subset_strictFeasibleSet hx hcon_cont hls hL hM hc hη
    (by simpa [mul_assoc] using hc_con)
    (hν_le.trans (safeSampleRadius_le_stepSafetyBound m c η R Lmax K Mmax))).1
  have hsubG := zerothOrderStochasticOracle_subgaussian_hypotheses hobj_cont hcon_cont hls hL₀ hL
    hν_pos hball hξObjPlus hξObjMinus hξConPlus hξConMinus hcObjPlus hcObjMinus
    hcConPlus hcConMinus
  exact probReal_oracle_goodStep_of_batchSizeNonConvex _ hx hcon_cont hls hc hη hL₀ hL hLmax hLK
    hc_con hsubG.1 hsubG.2.1 hsubG.2.2.1
    (fun i ↦ (hcConMinus i).trans (pow_le_pow_left₀ hσ_nn hσ_val 2))
    hsubG.2.2.2.1 hsubG.2.2.2.2.1
    (safeSampleRadius_bias₀_le_nonConvex hη.le hM₀ hMmax hν_pos.le hν_le)
    (fun i ↦ safeSampleRadius_biasCon_le_nonConvex hc.le hη.le (hM i) hMmax hν_pos.le hν_le)
    hsubG.2.2.2.2.2.1 hsubG.2.2.2.2.2.2 hδVal0 hδVal1 hδGrad0 hδGrad1 hn

/-- Single-step zeroth-order convex good-step guarantee under `batchSizeConvex`. -/
theorem probReal_zerothOrder_convex_goodStep_ge {d m : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    {P : BarrierProgram d m} {x : EuclideanSpace ℝ (Fin d)}
    {c η R L₀ M₀ Lmax Mmax K σ σValMax δVal δGrad ν : ℝ} {L M : Fin m → ℝ}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ}
    {cObjPlus cObjMinus : ℝ≥0} {cConPlus cConMinus : Fin m → ℝ≥0} {n : ℕ}
    (hx : x ∈ P.strictFeasibleSet) (hobj_cont : Continuous P.obj)
    (hcon_cont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hc : 0 < c) (hη : 0 < η) (hR : 0 < R) (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax)
    (hLmax : 0 < Lmax) (hLK : 2 * Lmax ≤ K) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax)
    (hMmax : 0 < Mmax) (hc_con : ∀ i, 2 * (c * η) ≤ -P.con i x) (hν_pos : 0 < ν)
    (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax)
    (hξObjPlus : HasSubgaussianMGF ξObjPlus cObjPlus μNoise)
    (hξObjMinus : HasSubgaussianMGF ξObjMinus cObjMinus μNoise)
    (hξConPlus : ∀ i, HasSubgaussianMGF (ξConPlus i) (cConPlus i) μNoise)
    (hξConMinus : ∀ i, HasSubgaussianMGF (ξConMinus i) (cConMinus i) μNoise)
    (hcObjPlus : (cObjPlus : ℝ) ≤ σ ^ 2) (hcObjMinus : (cObjMinus : ℝ) ≤ σ ^ 2)
    (hcConPlus : ∀ i, (cConPlus i : ℝ) ≤ σ ^ 2) (hcConMinus : ∀ i, (cConMinus i : ℝ) ≤ σ ^ 2)
    (hσ_nn : 0 ≤ σ) (hσ_val : σ ≤ σValMax) (hδVal0 : 0 < δVal) (hδVal1 : δVal ≤ 1)
    (hδGrad0 : 0 < δGrad) (hδGrad1 : δGrad ≤ 1)
    (hn : batchSizeConvex m d c η R Lmax K σValMax
      (zerothOrderSigmaGradMax d ν Lmax σ) (min δVal δGrad) ≤ n) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let radVal : Fin m → ℝ := fun i ↦ √(2 * ((cConMinus i : ℝ) / n) * Real.log (2 / δVal))
    let cGrad : Fin m → ℝ≥0 := fun i ↦ ⟨(d : ℝ) ^ 2 * L i ^ 2, by positivity⟩ +
      ⟨((d : ℝ) / ν) ^ 2, by positivity⟩ * ((cConPlus i).sqrt + (cConMinus i).sqrt) ^ 2
    let radGrad : Fin m → ℝ := fun i ↦
      √(8 * ((cGrad i : ℝ) / n) * (d * Real.log 5 + Real.log (1 / δGrad)))
    1 - ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad) ≤
      (batchMeasure (uniformSphereNoiseMeasure d μNoise) n).real
        {ω | zerothOrderGoodStep P O η K radVal radGrad
          (fun i ↦ ν * M i) (η / (2 * R)) x n ω} := by
  have hball := (closedBall_safeSampleRadius_subset_strictFeasibleSet hx hcon_cont hls hL hM hc hη
    (by simpa [mul_assoc] using hc_con)
    (hν_le.trans (safeSampleRadius_le_stepSafetyBound m c η R Lmax K Mmax))).1
  have hsubG := zerothOrderStochasticOracle_subgaussian_hypotheses hobj_cont hcon_cont hls hL₀ hL
    hν_pos hball hξObjPlus hξObjMinus hξConPlus hξConMinus hcObjPlus hcObjMinus
    hcConPlus hcConMinus
  exact probReal_oracle_goodStep_of_batchSizeConvex _ hx hcon_cont hls hc hη hR hL₀ hL hLmax hLK
    hc_con hsubG.1 hsubG.2.1 hsubG.2.2.1
    (fun i ↦ (hcConMinus i).trans (pow_le_pow_left₀ hσ_nn hσ_val 2))
    hsubG.2.2.2.1 hsubG.2.2.2.2.1
    (safeSampleRadius_bias₀_le_convex hη.le hR hM₀ hMmax hν_pos.le hν_le)
    (fun i ↦ safeSampleRadius_biasCon_le_convex hc.le hη.le hR (hM i) hMmax hν_pos.le hν_le)
    hsubG.2.2.2.2.2.1 hsubG.2.2.2.2.2.2 hδVal0 hδVal1 hδGrad0 hδGrad1 hn

end SubGaussianEstimator

/-! ### 3. Chebyshev / Variance Concentration for the Zeroth-Order Estimator -/

section ChebyshevEstimator

/-- Scalar Chebyshev tail bound: if `∫ (X ω - c)^2 ∂μ ≤ V` and `0 < r`, then
`μ.real {ω | r < |X ω - c|} ≤ V / r ^ 2`. -/
theorem measureReal_abs_sub_gt_le_chebyshev {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c V r : ℝ}
    (hX_lp : MemLp (fun ω ↦ X ω - c) 2 μ) (hvar : ∫ ω, (X ω - c) ^ 2 ∂μ ≤ V) (hr : 0 < r) :
    μ.real {ω | r < |X ω - c|} ≤ V / r ^ 2 := by
  have hsub : {ω | r < |X ω - c|} ⊆ {ω | r ^ 2 ≤ (X ω - c) ^ 2} := fun ω hω ↦ by
    have hlt : r ^ 2 < |X ω - c| ^ 2 := pow_lt_pow_left₀ hω hr.le two_ne_zero
    rw [sq_abs] at hlt; exact hlt.le
  have hint : Integrable (fun ω ↦ (X ω - c) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hX_lp.norm.integrable_sq
  have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
    hint (r ^ 2)
  have hle : μ.real {ω | r ^ 2 ≤ (X ω - c) ^ 2} ≤ V / r ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos hr)).mpr (hmk.trans hvar)
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans hle

/-- Vector Chebyshev tail bound: if `∫ ‖V ω - v‖^2 ∂μ ≤ W` and `0 < r`, then
`μ.real {ω | r < ‖V ω - v‖} ≤ W / r ^ 2`. -/
theorem measureReal_norm_sub_gt_le_chebyshev {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {W r : ℝ}
    (hV_lp : MemLp (fun ω ↦ V ω - v) 2 μ) (hvar : ∫ ω, ‖V ω - v‖ ^ 2 ∂μ ≤ W) (hr : 0 < r) :
    μ.real {ω | r < ‖V ω - v‖} ≤ W / r ^ 2 := by
  have hsub : {ω | r < ‖V ω - v‖} ⊆ {ω | r ^ 2 ≤ ‖V ω - v‖ ^ 2} := fun ω hω ↦
    (pow_lt_pow_left₀ hω hr.le two_ne_zero).le
  have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
    hV_lp.norm.integrable_sq (r ^ 2)
  have hle : μ.real {ω | r ^ 2 ≤ ‖V ω - v‖ ^ 2} ≤ W / r ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos hr)).mpr (hmk.trans hvar)
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans hle

/-- Single-sample `L²` variance upper bound `3 (d Lmax² + d² Mmax² ν² / 4) + 4 d² σ² / ν²`
matching `eq:variance` (`ExtendedLogBarriers.tex` L1096–1121). -/
noncomputable def zerothOrderGradVarMaxSq (d : ℕ) (ν Lmax Mmax σ : ℝ) : ℝ :=
  3 * ((d : ℝ) * Lmax ^ 2 + (d : ℝ) ^ 2 * Mmax ^ 2 * ν ^ 2 / 4) +
    4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2

/-- Unapplied definitional equation for `zerothOrderGradVarMaxSq`. -/
theorem zerothOrderGradVarMaxSq_def (d : ℕ) (ν Lmax Mmax : ℝ) :
    zerothOrderGradVarMaxSq d ν Lmax Mmax = fun σ ↦
      3 * ((d : ℝ) * Lmax ^ 2 + (d : ℝ) ^ 2 * Mmax ^ 2 * ν ^ 2 / 4) +
        4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2 := rfl

/-- Pointwise evaluation of `zerothOrderGradVarMaxSq`. -/
@[simp, grind =]
theorem zerothOrderGradVarMaxSq_apply (d : ℕ) (ν Lmax Mmax σ : ℝ) :
    zerothOrderGradVarMaxSq d ν Lmax Mmax σ =
      3 * ((d : ℝ) * Lmax ^ 2 + (d : ℝ) ^ 2 * Mmax ^ 2 * ν ^ 2 / 4) +
        4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2 := rfl

/-- Nonnegativity of `zerothOrderGradVarMaxSq`. -/
theorem zerothOrderGradVarMaxSq_nonneg (d : ℕ) (ν Lmax Mmax σ : ℝ) :
    0 ≤ zerothOrderGradVarMaxSq d ν Lmax Mmax σ := by
  rw [zerothOrderGradVarMaxSq_apply]; positivity

/-- `O(d² / η²)` scaling bound on `zerothOrderGradVarMaxSq` when `kNu * η ≤ ν ≤ ν₀` and
`0 < η ≤ η₀`. -/
theorem zerothOrderGradVarMaxSq_le (d : ℕ) [NeZero d] {ν ν₀ η η₀ kNu : ℝ} (Lmax Mmax σ : ℝ)
    (hkNu : 0 < kNu) (hη : 0 < η) (hη₀ : η ≤ η₀) (hν_low : kNu * η ≤ ν) (hν_hi : ν ≤ ν₀) :
    zerothOrderGradVarMaxSq d ν Lmax Mmax σ ≤
      ((3 * Lmax ^ 2 + 3 * Mmax ^ 2 * ν₀ ^ 2 / 4) * η₀ ^ 2 + 4 * σ ^ 2 / kNu ^ 2) *
        (d : ℝ) ^ 2 / η ^ 2 := by
  rw [zerothOrderGradVarMaxSq_apply]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hη_fac : (1 : ℝ) ≤ η₀ ^ 2 / η ^ 2 :=
    (one_le_div (sq_pos_of_pos hη)).mpr (pow_le_pow_left₀ hη.le hη₀ 2)
  have hν_sq : ν ^ 2 ≤ ν₀ ^ 2 := pow_le_pow_left₀ ((mul_pos hkNu hη).le.trans hν_low) hν_hi 2
  have h1 : 3 * ((d : ℝ) * Lmax ^ 2 + (d : ℝ) ^ 2 * Mmax ^ 2 * ν ^ 2 / 4) ≤
      (3 * Lmax ^ 2 + 3 * Mmax ^ 2 * ν₀ ^ 2 / 4) * η₀ ^ 2 * (d : ℝ) ^ 2 / η ^ 2 := by
    have ha : 3 * ((d : ℝ) * Lmax ^ 2 + (d : ℝ) ^ 2 * Mmax ^ 2 * ν ^ 2 / 4) ≤
        (3 * Lmax ^ 2 + 3 * Mmax ^ 2 * ν₀ ^ 2 / 4) * (d : ℝ) ^ 2 := by
      have hL : 3 * ((d : ℝ) * Lmax ^ 2) ≤ 3 * Lmax ^ 2 * (d : ℝ) ^ 2 := by
        nlinarith [sq_nonneg Lmax]
      have hM : 3 * ((d : ℝ) ^ 2 * Mmax ^ 2 * ν ^ 2 / 4) ≤
          (3 * Mmax ^ 2 * ν₀ ^ 2 / 4) * (d : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hν_sq
          (show 0 ≤ 3 * (d : ℝ) ^ 2 * Mmax ^ 2 / 4 by positivity)
        linarith
      linarith
    calc 3 * ((d : ℝ) * Lmax ^ 2 + (d : ℝ) ^ 2 * Mmax ^ 2 * ν ^ 2 / 4)
        ≤ ((3 * Lmax ^ 2 + 3 * Mmax ^ 2 * ν₀ ^ 2 / 4) * (d : ℝ) ^ 2) * 1 := by linarith
      _ ≤ ((3 * Lmax ^ 2 + 3 * Mmax ^ 2 * ν₀ ^ 2 / 4) * (d : ℝ) ^ 2) * (η₀ ^ 2 / η ^ 2) :=
          mul_le_mul_of_nonneg_left hη_fac (by positivity)
      _ = (3 * Lmax ^ 2 + 3 * Mmax ^ 2 * ν₀ ^ 2 / 4) * η₀ ^ 2 * (d : ℝ) ^ 2 / η ^ 2 := by ring
  have h2 : 4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2 ≤ (4 * σ ^ 2 / kNu ^ 2) * (d : ℝ) ^ 2 / η ^ 2 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hν_low 2)).trans_eq (by ring)
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Chebyshev mini-batch size for non-convex `LB-SGD` using `L²` variance bounds `σValMax²` and
`varGradMax` at confidence `δ`. Scales as `O(d² σ² / (η⁴ δ))`. -/
noncomputable def batchSizeChebyshevNonConvex (m : ℕ)
    (c η Lmax K σValMax varGradMax δ : ℝ) : ℕ :=
  let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
    (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
  let epsGrad₀ := min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4)
  let epsGrad := min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8))
  let nVal := σValMax ^ 2 / (δ * epsVal ^ 2)
  let nGrad := varGradMax / (δ * (min epsGrad₀ epsGrad) ^ 2)
  Nat.ceil (max 1 (max nVal nGrad))

/-- Unapplied definitional equation for `batchSizeChebyshevNonConvex`. -/
theorem batchSizeChebyshevNonConvex_def (m : ℕ) (c η Lmax K σValMax varGradMax : ℝ) :
    batchSizeChebyshevNonConvex m c η Lmax K σValMax varGradMax = fun δ ↦
      let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
        (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
      let epsGrad₀ := min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4)
      let epsGrad := min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8))
      let nVal := σValMax ^ 2 / (δ * epsVal ^ 2)
      let nGrad := varGradMax / (δ * (min epsGrad₀ epsGrad) ^ 2)
      Nat.ceil (max 1 (max nVal nGrad)) := rfl

/-- Pointwise evaluation of `batchSizeChebyshevNonConvex`. -/
@[simp, grind =]
theorem batchSizeChebyshevNonConvex_apply (m : ℕ) (c η Lmax K σValMax varGradMax δ : ℝ) :
    batchSizeChebyshevNonConvex m c η Lmax K σValMax varGradMax δ =
      let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
        (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
      let epsGrad₀ := min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4)
      let epsGrad := min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8))
      let nVal := σValMax ^ 2 / (δ * epsVal ^ 2)
      let nGrad := varGradMax / (δ * (min epsGrad₀ epsGrad) ^ 2)
      Nat.ceil (max 1 (max nVal nGrad)) := rfl

/-- `batchSizeChebyshevNonConvex` is always positive. -/
theorem batchSizeChebyshevNonConvex_pos (m : ℕ) (c η Lmax K σValMax varGradMax δ : ℝ) :
    0 < batchSizeChebyshevNonConvex m c η Lmax K σValMax varGradMax δ := by
  rw [batchSizeChebyshevNonConvex_apply, Nat.ceil_pos]
  exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Chebyshev mini-batch size for convex `LB-SGD` using `L²` variance bounds `σValMax²` and
`varGradMax` at confidence `δ`. Scales as `O(d² σ² / (η⁴ δ))`. -/
noncomputable def batchSizeChebyshevConvex (m : ℕ)
    (c η R Lmax K σValMax varGradMax δ : ℝ) : ℕ :=
  let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
    ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
  let epsGrad₀ := min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4)
  let epsGrad := min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8))
  let nVal := σValMax ^ 2 / (δ * epsVal ^ 2)
  let nGrad := varGradMax / (δ * (min epsGrad₀ epsGrad) ^ 2)
  Nat.ceil (max 1 (max nVal nGrad))

/-- Unapplied definitional equation for `batchSizeChebyshevConvex`. -/
theorem batchSizeChebyshevConvex_def (m : ℕ) (c η R Lmax K σValMax varGradMax : ℝ) :
    batchSizeChebyshevConvex m c η R Lmax K σValMax varGradMax = fun δ ↦
      let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
        ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
      let epsGrad₀ := min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4)
      let epsGrad := min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8))
      let nVal := σValMax ^ 2 / (δ * epsVal ^ 2)
      let nGrad := varGradMax / (δ * (min epsGrad₀ epsGrad) ^ 2)
      Nat.ceil (max 1 (max nVal nGrad)) := rfl

/-- Pointwise evaluation of `batchSizeChebyshevConvex`. -/
@[simp, grind =]
theorem batchSizeChebyshevConvex_apply (m : ℕ) (c η R Lmax K σValMax varGradMax δ : ℝ) :
    batchSizeChebyshevConvex m c η R Lmax K σValMax varGradMax δ =
      let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
        ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
      let epsGrad₀ := min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4)
      let epsGrad := min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8))
      let nVal := σValMax ^ 2 / (δ * epsVal ^ 2)
      let nGrad := varGradMax / (δ * (min epsGrad₀ epsGrad) ^ 2)
      Nat.ceil (max 1 (max nVal nGrad)) := rfl

/-- `batchSizeChebyshevConvex` is always positive. -/
theorem batchSizeChebyshevConvex_pos (m : ℕ) (c η R Lmax K σValMax varGradMax δ : ℝ) :
    0 < batchSizeChebyshevConvex m c η R Lmax K σValMax varGradMax δ := by
  rw [batchSizeChebyshevConvex_apply, Nat.ceil_pos]
  exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma chebyshev_rad_le_of_ceil {σSq varGrad δ epsVal epsGrad : ℝ} {n : ℕ}
    (hδ : 0 < δ) (heV : 0 < epsVal) (heG : 0 < epsGrad)
    (hn : Nat.ceil (max 1 (max (σSq / (δ * epsVal ^ 2)) (varGrad / (δ * epsGrad ^ 2)))) ≤ n) :
    0 < n ∧ √(σSq / ((n : ℝ) * δ)) ≤ epsVal ∧ √(varGrad / ((n : ℝ) * δ)) ≤ epsGrad := by
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.ceil_pos.mpr
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hn
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hceil : max 1 (max (σSq / (δ * epsVal ^ 2)) (varGrad / (δ * epsGrad ^ 2))) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hV : σSq / (δ * epsVal ^ 2) ≤ (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hceil)
  have hG : varGrad / (δ * epsGrad ^ 2) ≤ (n : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hceil)
  refine ⟨hn_pos, ?_, ?_⟩
  · rw [← Real.sqrt_sq heV.le]; refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (mul_pos hn_r hδ)]
    have h1 := (div_le_iff₀ (mul_pos hδ (sq_pos_of_pos heV))).mp hV
    nlinarith
  · rw [← Real.sqrt_sq heG.le]; refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (mul_pos hn_r hδ)]
    have h1 := (div_le_iff₀ (mul_pos hδ (sq_pos_of_pos heG))).mp hG
    nlinarith

private lemma chebyshev_goodStep_of_bounds {d m : ℕ} {P : BarrierProgram d m}
    {x g₀ : EuclideanSpace ℝ (Fin d)} {gCon : Fin m → EuclideanSpace ℝ (Fin d)}
    {barAlpha M : Fin m → ℝ} {c η M₀ Lmax Mmax K ν errBound epsVal epsGrad₀ epsGrad : ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hc : 0 < c) (hη : 0 < η) (hK : 0 < K) (hLK : 2 * Lmax ≤ K)
    (hM_pos : ∀ i, 0 ≤ M i) (hM : ∀ i, M i ≤ Mmax) (hc_con : ∀ i, 2 * (c * η) ≤ -P.con i x)
    (hν_nn : 0 ≤ ν) (hepsG_nn : 0 ≤ epsGrad)
    (hgn_obj : ‖∇ P.obj x‖ ≤ Lmax) (hgn_con : ∀ i, ‖∇ (P.con i) x‖ ≤ Lmax)
    (hval_ok : ∀ i, |barAlpha i - (-P.con i x)| ≤ epsVal)
    (hgrad₀_ok : ‖g₀ - ∇ P.obj x‖ ≤ ν * M₀ + epsGrad₀)
    (hgrad_ok : ∀ i, ‖gCon i - ∇ (P.con i) x‖ ≤ ν * M i + epsGrad)
    (hepsV_half : epsVal ≤ (c * η) / 2) (hepsV_quad : epsVal ≤ 2 * c ^ 2 * η)
    (hbias₀_K : ν * M₀ ≤ K / 4) (hepsG₀_K : epsGrad₀ ≤ K / 4)
    (hbiasC_K : ∀ i, ν * M i ≤ K / 8) (hepsG_K : epsGrad ≤ K / 8)
    (hbiasC_cK : ∀ i, ν * M i ≤ c * K) (hepsG_cK : epsGrad ≤ c * K)
    (herr_sum : (ν * M₀ + epsGrad₀) +
      (m : ℝ) * (((Lmax + K / 4) * epsVal) / (2 * c ^ 2 * η) + (ν * Mmax + epsGrad) / c) ≤
      errBound) :
    let g := lbGradEst η g₀ gCon barAlpha
    let alphaLow := fun i ↦ barAlpha i - epsVal
    let thetaHat := fun i ↦ |dirProj (gCon i) g| + ν * M i + epsGrad
    (∀ i, (-P.con i x) / 2 ≤ alphaLow i ∧ alphaLow i ≤ -P.con i x) ∧
    (∀ i, |dirProj (∇ (P.con i) x) g| ≤ thetaHat i) ∧ ‖g₀‖ ≤ K ∧ (∀ i, ‖gCon i‖ ≤ K) ∧
    (∀ i, ‖gCon i - ∇ (P.con i) x‖ ≤ (-P.con i x) * K / η) ∧
    (∀ i, |barAlpha i - (-P.con i x)| ≤ min ((-P.con i x) / 2) ((-P.con i x) ^ 2 / (2 * η))) ∧
    (∀ i, |thetaHat i| ≤ K) ∧ ‖g - P.logBarrierGrad η x‖ ≤ errBound := by
  intro g alphaLow thetaHat
  have hcη : 0 < c * η := mul_pos hc hη
  have hbar_ge : ∀ i, c * η ≤ barAlpha i := fun i ↦ by
    linarith [(abs_le.mp (hval_ok i)).1, hc_con i, hepsV_half]
  have hcon_bd : ∀ i, ‖gCon i‖ ≤ Lmax + K / 4 := fun i ↦
    calc ‖gCon i‖ = ‖(gCon i - ∇ (P.con i) x) + ∇ (P.con i) x‖ := by congr 1; abel
      _ ≤ (ν * M i + epsGrad) + Lmax :=
          (norm_add_le _ _).trans (add_le_add (hgrad_ok i) (hgn_con i))
      _ ≤ Lmax + K / 4 := by linarith [hbiasC_K i, hepsG_K]
  refine ⟨fun i ↦ ⟨by
        dsimp only [alphaLow]; linarith [(abs_le.mp (hval_ok i)).1, hc_con i, hepsV_half],
      by dsimp only [alphaLow]; linarith [(abs_le.mp (hval_ok i)).2]⟩,
    fun i ↦ ?_, ?_, fun i ↦ by linarith [hcon_bd i], fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp only [thetaHat]
    by_cases hg0 : g = 0
    · simp only [hg0, dirProj_zero_right, abs_zero, zero_add]
      exact add_nonneg (mul_nonneg hν_nn (hM_pos i)) hepsG_nn
    · have hdiff : |dirProj (∇ (P.con i) x) g| - |dirProj (gCon i) g| ≤
          ‖∇ (P.con i) x - gCon i‖ :=
        (abs_sub_abs_le_abs_sub _ _).trans (by
          rw [dirProj_of_ne_zero hg0, dirProj_of_ne_zero hg0, ← inner_sub_left,
            ← dirProj_of_ne_zero hg0]; exact abs_dirProj_le_norm _ _)
      rw [norm_sub_rev] at hdiff; linarith [hgrad_ok i]
  · calc ‖g₀‖ = ‖(g₀ - ∇ P.obj x) + ∇ P.obj x‖ := by congr 1; abel
      _ ≤ (ν * M₀ + epsGrad₀) + Lmax := (norm_add_le _ _).trans (add_le_add hgrad₀_ok hgn_obj)
      _ ≤ K := by linarith
  · have h2cK : 2 * c * K ≤ (-P.con i x) * K / η := by
      rw [le_div_iff₀ hη]; nlinarith [hc_con i, hK]
    linarith [hgrad_ok i, hbiasC_cK i, hepsG_cK]
  · refine (hval_ok i).trans (le_min (by linarith [hc_con i, hepsV_half]) ?_)
    have hsq : 2 * c ^ 2 * η ≤ (-P.con i x) ^ 2 / (2 * η) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * η)]
      have := pow_le_pow_left₀ (by positivity) (hc_con i) 2; nlinarith
    exact hepsV_quad.trans hsq
  · dsimp only [thetaHat]
    rw [abs_of_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
      (mul_nonneg hν_nn (hM_pos i))) hepsG_nn)]
    have hd := (abs_dirProj_le_norm (gCon i) g).trans (hcon_bd i)
    linarith [hbiasC_K i, hepsG_K]
  · have hlb := norm_lbGradEst_sub_logBarrierGrad_le hx hη
      (fun i ↦ lt_of_lt_of_le hcη (hbar_ge i)) hgrad₀_ok hgrad_ok hval_ok
    have h1 : ∀ i : Fin m, (η / barAlpha i) * (ν * M i + epsGrad) ≤ (ν * Mmax + epsGrad) / c :=
      fun i ↦ by
        have hnum : ν * M i + epsGrad ≤ ν * Mmax + epsGrad := by nlinarith [hM i, hν_nn]
        have hdiv : η / barAlpha i ≤ η / (c * η) :=
          div_le_div_of_nonneg_left hη.le hcη (hbar_ge i)
        exact (mul_le_mul hdiv hnum (add_nonneg (mul_nonneg hν_nn (hM_pos i)) hepsG_nn)
          (by positivity)).trans_eq (by field_simp [hc.ne', hη.ne'])
    have hsum1 : ∑ i : Fin m, (η / barAlpha i) * (ν * M i + epsGrad) ≤
        (m : ℝ) * ((ν * Mmax + epsGrad) / c) :=
      (Finset.sum_le_sum fun i _ ↦ h1 i).trans_eq (by simp)
    have h2 : ∀ i : Fin m, η * (‖∇ (P.con i) x‖ + (ν * M i + epsGrad)) * epsVal /
          ((-P.con i x) * barAlpha i) ≤ ((Lmax + K / 4) * epsVal) / (2 * c ^ 2 * η) := fun i ↦ by
      have hepsV_nn : 0 ≤ epsVal := (abs_nonneg _).trans (hval_ok i)
      have hLK_nn : 0 ≤ Lmax + K / 4 := by linarith [norm_nonneg (∇ (P.con i) x), hgn_con i, hK]
      have hden : 2 * c ^ 2 * η ^ 2 ≤ (-P.con i x) * barAlpha i :=
        calc 2 * c ^ 2 * η ^ 2 = (2 * (c * η)) * (c * η) := by ring
          _ ≤ (-P.con i x) * barAlpha i :=
              mul_le_mul (hc_con i) (hbar_ge i) (by positivity) (neg_pos.mpr (hx i)).le
      have hnum : η * (‖∇ (P.con i) x‖ + (ν * M i + epsGrad)) * epsVal ≤
          η * (Lmax + K / 4) * epsVal :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by linarith [hgn_con i, hbiasC_K i, hepsG_K]) hη.le) hepsV_nn
      exact (div_le_div₀ (by positivity) hnum (by positivity : 0 < 2 * c ^ 2 * η ^ 2)
        hden).trans_eq (by field_simp [hc.ne', hη.ne'])
    have hsum2 : ∑ i : Fin m, η * (‖∇ (P.con i) x‖ + (ν * M i + epsGrad)) * epsVal /
          ((-P.con i x) * barAlpha i) ≤
        (m : ℝ) * (((Lmax + K / 4) * epsVal) / (2 * c ^ 2 * η)) :=
      (Finset.sum_le_sum fun i _ ↦ h2 i).trans_eq (by simp)
    exact hlb.trans (by linarith [herr_sum, hsum1, hsum2])

private lemma probReal_zerothOrder_chebyshev_goodStep_core {d m : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    {P : BarrierProgram d m} {x : EuclideanSpace ℝ (Fin d)}
    {c η L₀ M₀ Lmax Mmax K σ ν errBound epsVal epsGrad₀ epsGrad δVal δGrad : ℝ}
    {L M : Fin m → ℝ} {ξObjPlus ξObjMinus : ΩNoise → ℝ}
    {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ} {n : ℕ}
    (hx : x ∈ P.strictFeasibleSet) (hobj_cont : Continuous P.obj)
    (hcon_cont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hc : 0 < c) (hη : 0 < η) (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax)
    (hLK : 2 * Lmax ≤ K) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax)
    (hc_con : ∀ i, 2 * (c * η) ≤ -P.con i x) (hν_pos : 0 < ν)
    (hball : Metric.closedBall x ν ⊆ P.strictFeasibleSet)
    (hξObjP_lp : MemLp ξObjPlus 2 μNoise) (hξObjM_lp : MemLp ξObjMinus 2 μNoise)
    (hξConP_lp : ∀ i, MemLp (ξConPlus i) 2 μNoise)
    (hξConM_lp : ∀ i, MemLp (ξConMinus i) 2 μNoise)
    (hξObjP_mean : ∫ ω, ξObjPlus ω ∂μNoise = 0) (hξObjM_mean : ∫ ω, ξObjMinus ω ∂μNoise = 0)
    (hξConP_mean : ∀ i, ∫ ω, ξConPlus i ω ∂μNoise = 0)
    (hξConM_mean : ∀ i, ∫ ω, ξConMinus i ω ∂μNoise = 0)
    (hξObjP_var : ∫ ω, (ξObjPlus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξObjM_var : ∫ ω, (ξObjMinus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξConP_var : ∀ i, ∫ ω, (ξConPlus i ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξConM_var : ∀ i, ∫ ω, (ξConMinus i ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hδVal0 : 0 < δVal) (hδGrad0 : 0 < δGrad) (hn_pos : 0 < n)
    (hepsV_pos : 0 < epsVal) (hepsG₀_pos : 0 < epsGrad₀) (hepsG_pos : 0 < epsGrad)
    (hσ_le : √(σ ^ 2 / ((n : ℝ) * δVal)) ≤ epsVal)
    (hvar_le₀ : √(zerothOrderGradVarMaxSq d ν Lmax Mmax σ / ((n : ℝ) * δGrad)) ≤ epsGrad₀)
    (hvar_le : √(zerothOrderGradVarMaxSq d ν Lmax Mmax σ / ((n : ℝ) * δGrad)) ≤ epsGrad)
    (hepsV_half : epsVal ≤ (c * η) / 2) (hepsV_quad : epsVal ≤ 2 * c ^ 2 * η)
    (hbias₀_K : ν * M₀ ≤ K / 4) (hepsG₀_K : epsGrad₀ ≤ K / 4)
    (hbiasC_K : ∀ i, ν * M i ≤ K / 8) (hepsG_K : epsGrad ≤ K / 8)
    (hbiasC_cK : ∀ i, ν * M i ≤ c * K) (hepsG_cK : epsGrad ≤ c * K)
    (herr_sum : (ν * M₀ + epsGrad₀) +
      (m : ℝ) * (((Lmax + K / 4) * epsVal) / (2 * c ^ 2 * η) + (ν * Mmax + epsGrad) / c) ≤
      errBound) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let radVal : Fin m → ℝ := fun _ ↦ epsVal
    let radGrad : Fin m → ℝ := fun _ ↦ epsGrad
    1 - ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad) ≤
      (batchMeasure (uniformSphereNoiseMeasure d μNoise) n).real
        {ω | zerothOrderGoodStep P O η K radVal radGrad (fun i ↦ ν * M i) errBound x n ω} := by
  intro O radVal radGrad
  let μ := uniformSphereNoiseMeasure d μNoise; let μn := batchMeasure μ n
  have hK : 0 < K := by linarith [hls.1]
  have hsub := P.strictFeasibleSet_subset_feasibleSet
  have hball_feas : Metric.closedBall x ν ⊆ P.feasibleSet := hball.trans hsub
  have hgn_obj := (P.norm_gradient_obj_le_of_strictFeasible hcon_cont hls hx).trans hL₀
  have hgn_con : ∀ i, ‖∇ (P.con i) x‖ ≤ Lmax := fun i ↦
    (P.norm_gradient_con_le_of_strictFeasible hcon_cont hls hx i).trans (hL i)
  have hbias := strictFeasibleSet_mem_ball_bias_le hobj_cont hcon_cont hls hν_pos hball
  let μObj := ∇ (NonsmoothOptimization.ballSmoothedFun ν P.obj) x
  let μCon : Fin m → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ ∇ (NonsmoothOptimization.ballSmoothedFun ν (P.con i)) x
  have hval_lp : ∀ i, MemLp (fun ω ↦ batchAvgScalar (O.valCon i x) n ω - P.con i x) 2 μn :=
    fun i ↦ by
      have h1 : MemLp (fun p ↦ O.valCon i x p - P.con i x) 2 μ := by
        rw [show (fun p ↦ O.valCon i x p - P.con i x) = fun p ↦ ξConMinus i p.2 from
          funext fun p ↦ by simp [O]]
        exact (hξConM_lp i).comp_measurePreserving (by
          dsimp [μ]; rw [uniformSphereNoiseMeasure_def]; exact measurePreserving_snd)
      have hsum : MemLp (fun ω : Fin n → _ ↦ ∑ j : Fin n, (O.valCon i x (ω j) - P.con i x))
          2 μn := memLp_finsetSum Finset.univ fun j _ ↦
        h1.comp_measurePreserving (measurePreserving_eval_batchMeasure μ n j)
      simpa only [batchAvgScalar_sub_const _ hn_pos] using hsum.const_mul (n : ℝ)⁻¹
  have hval_var : ∀ i, ∫ ω, (batchAvgScalar (O.valCon i x) n ω - P.con i x) ^ 2 ∂μn ≤
      σ ^ 2 / (n : ℝ) := fun i ↦ by
    have h1 := integral_sq_zerothOrderValEst_sub_le (d := d) (P.con i) (hξConM_lp i)
      (hξConM_mean i) (hξConM_var i) (x := x) hn_pos
    simpa [O, μ, μn, zerothOrderValEst_def] using h1
  have hgrad₀_lp : MemLp (fun ω ↦ batchAvgVec (O.gradObj x) n ω - μObj) 2 μn := by
    have h1 := memLp_two_zerothOrderSingleGrad hobj_cont hξObjP_lp hξObjM_lp ν x
    have h2 : MemLp (fun ω ↦ batchAvgVec (O.gradObj x) n ω) 2 μn := by
      have hsum : MemLp (fun ω : Fin n → _ ↦ ∑ j : Fin n, O.gradObj x (ω j)) 2 μn :=
        memLp_finsetSum Finset.univ fun j _ ↦
          h1.comp_measurePreserving (measurePreserving_eval_batchMeasure μ n j)
      rw [batchAvgVec_def]; exact hsum.const_smul (n : ℝ)⁻¹
    exact h2.sub (memLp_const μObj)
  have hgradC_lp : ∀ i, MemLp (fun ω ↦ batchAvgVec (O.gradCon i x) n ω - μCon i) 2 μn := fun i ↦ by
    have h1 := memLp_two_zerothOrderSingleGrad (hcon_cont i) (hξConP_lp i) (hξConM_lp i) ν x
    have h2 : MemLp (fun ω ↦ batchAvgVec (O.gradCon i x) n ω) 2 μn := by
      have hsum : MemLp (fun ω : Fin n → _ ↦ ∑ j : Fin n, O.gradCon i x (ω j)) 2 μn :=
        memLp_finsetSum Finset.univ fun j _ ↦
          h1.comp_measurePreserving (measurePreserving_eval_batchMeasure μ n j)
      rw [batchAvgVec_def]; exact hsum.const_smul (n : ℝ)⁻¹
    exact h2.sub (memLp_const (μCon i))
  have hgrad₀_var : ∫ ω, ‖batchAvgVec (O.gradObj x) n ω - μObj‖ ^ 2 ∂μn ≤
      zerothOrderGradVarMaxSq d ν Lmax Mmax σ / (n : ℝ) := by
    have h1 := integral_norm_sq_zerothOrderGradEst_sub_le hobj_cont hν_pos hball_feas
      hls.2.2.2.2.1 hls.2.2.2.2.2.2.2.2.1 hξObjP_lp hξObjM_lp hξObjP_mean hξObjM_mean
      hξObjP_var hξObjM_var hn_pos
    have h2 : 3 * ((d : ℝ) * ‖∇ P.obj x‖ ^ 2 + (d : ℝ) ^ 2 * M₀ ^ 2 * ν ^ 2 / 4) +
        4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2 ≤ zerothOrderGradVarMaxSq d ν Lmax Mmax σ := by
      rw [zerothOrderGradVarMaxSq_apply]
      have hg2 : ‖∇ P.obj x‖ ^ 2 ≤ Lmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgn_obj 2
      have hM2 : M₀ ^ 2 ≤ Mmax ^ 2 := pow_le_pow_left₀ hls.2.1.le hM₀ 2
      gcongr
    refine h1.trans ?_
    calc (3 / (n : ℝ)) * ((d : ℝ) * ‖∇ P.obj x‖ ^ 2 + (d : ℝ) ^ 2 * M₀ ^ 2 * ν ^ 2 / 4) +
          4 * (d : ℝ) ^ 2 * σ ^ 2 / (ν ^ 2 * n)
        = (3 * ((d : ℝ) * ‖∇ P.obj x‖ ^ 2 + (d : ℝ) ^ 2 * M₀ ^ 2 * ν ^ 2 / 4) +
          4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2) / (n : ℝ) := by ring
      _ ≤ zerothOrderGradVarMaxSq d ν Lmax Mmax σ / (n : ℝ) :=
          div_le_div_of_nonneg_right h2 (Nat.cast_nonneg n)
  have hgradC_var : ∀ i, ∫ ω, ‖batchAvgVec (O.gradCon i x) n ω - μCon i‖ ^ 2 ∂μn ≤
      zerothOrderGradVarMaxSq d ν Lmax Mmax σ / (n : ℝ) := fun i ↦ by
    have h1 := integral_norm_sq_zerothOrderGradEst_sub_le (hcon_cont i) hν_pos hball_feas
      (hls.2.2.2.2.2.1 i) (hls.2.2.2.2.2.2.2.2.2 i) (hξConP_lp i) (hξConM_lp i)
      (hξConP_mean i) (hξConM_mean i) (hξConP_var i) (hξConM_var i) hn_pos
    have h2 : 3 * ((d : ℝ) * ‖∇ (P.con i) x‖ ^ 2 + (d : ℝ) ^ 2 * M i ^ 2 * ν ^ 2 / 4) +
        4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2 ≤ zerothOrderGradVarMaxSq d ν Lmax Mmax σ := by
      rw [zerothOrderGradVarMaxSq_apply]
      have hg2 : ‖∇ (P.con i) x‖ ^ 2 ≤ Lmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgn_con i) 2
      have hM2 : M i ^ 2 ≤ Mmax ^ 2 := pow_le_pow_left₀ (hls.2.2.2.1 i).le (hM i) 2
      gcongr
    refine h1.trans ?_
    calc (3 / (n : ℝ)) * ((d : ℝ) * ‖∇ (P.con i) x‖ ^ 2 + (d : ℝ) ^ 2 * M i ^ 2 * ν ^ 2 / 4) +
          4 * (d : ℝ) ^ 2 * σ ^ 2 / (ν ^ 2 * n)
        = (3 * ((d : ℝ) * ‖∇ (P.con i) x‖ ^ 2 + (d : ℝ) ^ 2 * M i ^ 2 * ν ^ 2 / 4) +
          4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2) / (n : ℝ) := by ring
      _ ≤ zerothOrderGradVarMaxSq d ν Lmax Mmax σ / (n : ℝ) :=
          div_le_div_of_nonneg_right h2 (Nat.cast_nonneg n)
  let Bval : Fin m → Set _ := fun i ↦ {ω | epsVal < |batchAvgScalar (O.valCon i x) n ω - P.con i x|}
  let Bgrad₀ : Set _ := {ω | epsGrad₀ < ‖batchAvgVec (O.gradObj x) n ω - μObj‖}
  let Bgrad : Fin m → Set _ := fun i ↦ {ω | epsGrad < ‖batchAvgVec (O.gradCon i x) n ω - μCon i‖}
  let B : Set _ := (⋃ i, Bval i) ∪ (Bgrad₀ ∪ ⋃ i, Bgrad i)
  have hBval_le : ∀ i, μn.real (Bval i) ≤ δVal := fun i ↦ by
    have hch := measureReal_abs_sub_gt_le_chebyshev (hval_lp i) (hval_var i) hepsV_pos
    have hsq : σ ^ 2 / ((n : ℝ) * δVal) ≤ epsVal ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hσ_le 2
      rwa [Real.sq_sqrt (by positivity)] at this
    refine hch.trans ?_
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [div_le_iff₀ (sq_pos_of_pos hepsV_pos)]
    have h1 := (div_le_iff₀ (mul_pos hn_r hδVal0)).mp hsq
    rw [div_le_iff₀ hn_r] at *
    nlinarith
  have hBgrad₀_le : μn.real Bgrad₀ ≤ δGrad := by
    have hch := measureReal_norm_sub_gt_le_chebyshev hgrad₀_lp hgrad₀_var hepsG₀_pos
    have hV_nn := zerothOrderGradVarMaxSq_nonneg d ν Lmax Mmax σ
    have hsq : zerothOrderGradVarMaxSq d ν Lmax Mmax σ / ((n : ℝ) * δGrad) ≤ epsGrad₀ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hvar_le₀ 2
      rwa [Real.sq_sqrt (by positivity)] at this
    refine hch.trans ?_
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [div_le_iff₀ (sq_pos_of_pos hepsG₀_pos)]
    have h1 := (div_le_iff₀ (mul_pos hn_r hδGrad0)).mp hsq
    nlinarith [(div_le_iff₀ hn_r).mpr (by linarith : zerothOrderGradVarMaxSq d ν Lmax Mmax σ ≤
      δGrad * epsGrad₀ ^ 2 * (n : ℝ))]
  have hBgrad_le : ∀ i, μn.real (Bgrad i) ≤ δGrad := fun i ↦ by
    have hch := measureReal_norm_sub_gt_le_chebyshev (hgradC_lp i) (hgradC_var i) hepsG_pos
    have hV_nn := zerothOrderGradVarMaxSq_nonneg d ν Lmax Mmax σ
    have hsq : zerothOrderGradVarMaxSq d ν Lmax Mmax σ / ((n : ℝ) * δGrad) ≤ epsGrad ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hvar_le 2
      rwa [Real.sq_sqrt (by positivity)] at this
    refine hch.trans ?_
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [div_le_iff₀ (sq_pos_of_pos hepsG_pos)]
    have h1 := (div_le_iff₀ (mul_pos hn_r hδGrad0)).mp hsq
    nlinarith [(div_le_iff₀ hn_r).mpr (by linarith : zerothOrderGradVarMaxSq d ν Lmax Mmax σ ≤
      δGrad * epsGrad ^ 2 * (n : ℝ))]
  have hB_le : μn.real B ≤ (m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad := by
    have hUval : μn.real (⋃ i : Fin m, Bval i) ≤ (m : ℝ) * δVal :=
      (measureReal_iUnion_fintype_le Bval).trans
        ((Finset.sum_le_sum fun i _ ↦ hBval_le i).trans_eq (by simp))
    have hUgrad : μn.real (⋃ i : Fin m, Bgrad i) ≤ (m : ℝ) * δGrad :=
      (measureReal_iUnion_fintype_le Bgrad).trans
        ((Finset.sum_le_sum fun i _ ↦ hBgrad_le i).trans_eq (by simp))
    calc μn.real B ≤ μn.real (⋃ i, Bval i) + μn.real (Bgrad₀ ∪ ⋃ i, Bgrad i) :=
          measureReal_union_le _ _
      _ ≤ μn.real (⋃ i, Bval i) + (μn.real Bgrad₀ + μn.real (⋃ i, Bgrad i)) := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ (m : ℝ) * δVal + (δGrad + (m : ℝ) * δGrad) := by gcongr
      _ = (m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad := by ring
  have hsub_good : Bᶜ ⊆
      {ω | zerothOrderGoodStep P O η K radVal radGrad (fun i ↦ ν * M i) errBound x n ω} := by
    intro ω hω
    have hval_ok : ∀ i, |(-batchAvgScalar (O.valCon i x) n ω) - (-P.con i x)| ≤ epsVal :=
      fun i ↦ by
        have hle : |batchAvgScalar (O.valCon i x) n ω - P.con i x| ≤ epsVal :=
          not_lt.mp fun hm ↦ hω (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hm⟩))
        rwa [show (-batchAvgScalar (O.valCon i x) n ω) - (-P.con i x) =
          -(batchAvgScalar (O.valCon i x) n ω - P.con i x) by ring, abs_neg]
    have hgrad₀_ok : ‖batchAvgVec (O.gradObj x) n ω - ∇ P.obj x‖ ≤ ν * M₀ + epsGrad₀ := by
      have hle : ‖batchAvgVec (O.gradObj x) n ω - μObj‖ ≤ epsGrad₀ :=
        not_lt.mp fun hm ↦ hω (Set.mem_union_right _ (Set.mem_union_left _ hm))
      calc ‖batchAvgVec (O.gradObj x) n ω - ∇ P.obj x‖
          = ‖(batchAvgVec (O.gradObj x) n ω - μObj) + (μObj - ∇ P.obj x)‖ := by congr 1; abel
        _ ≤ epsGrad₀ + ν * M₀ := (norm_add_le _ _).trans (add_le_add hle hbias.1)
        _ = ν * M₀ + epsGrad₀ := add_comm _ _
    have hgrad_ok : ∀ i, ‖batchAvgVec (O.gradCon i x) n ω - ∇ (P.con i) x‖ ≤ ν * M i + epsGrad :=
      fun i ↦ by
        have hle : ‖batchAvgVec (O.gradCon i x) n ω - μCon i‖ ≤ epsGrad := not_lt.mp fun hm ↦
          hω (Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hm⟩)))
        calc ‖batchAvgVec (O.gradCon i x) n ω - ∇ (P.con i) x‖
            = ‖(batchAvgVec (O.gradCon i x) n ω - μCon i) + (μCon i - ∇ (P.con i) x)‖ := by
              congr 1; abel
          _ ≤ epsGrad + ν * M i := (norm_add_le _ _).trans (add_le_add hle (hbias.2 i))
          _ = ν * M i + epsGrad := add_comm _ _
    simpa only [Set.mem_ofPred_eq, zerothOrderGoodStep_iff, oracleLBGradEst_apply, radVal,
      radGrad] using
      chebyshev_goodStep_of_bounds hx hc hη hK hLK (fun i ↦ (hls.2.2.2.1 i).le) hM hc_con
        hν_pos.le hepsG_pos.le hgn_obj hgn_con hval_ok hgrad₀_ok hgrad_ok hepsV_half hepsV_quad
        hbias₀_K hepsG₀_K hbiasC_K hepsG_K hbiasC_cK hepsG_cK herr_sum
  have huniv : (1 : ℝ) ≤ μn.real Bᶜ + μn.real B :=
    (probReal_univ (μ := μn)).symm.trans_le
      ((Set.compl_union_self B ▸ measureReal_union_le Bᶜ B))
  have hcompl_ge : 1 - ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad) ≤ μn.real Bᶜ := by linarith
  exact hcompl_ge.trans (measureReal_mono hsub_good (measure_ne_top μn _))

/-- Single-step zeroth-order non-convex good-step guarantee under Chebyshev `L²` variance
concentration (`batchSizeChebyshevNonConvex`). -/
theorem probReal_zerothOrder_nonConvex_chebyshev_goodStep_ge {d m : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    {P : BarrierProgram d m} {x : EuclideanSpace ℝ (Fin d)}
    {c η R L₀ M₀ Lmax Mmax K σ σValMax δVal δGrad ν : ℝ} {L M : Fin m → ℝ}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ} {n : ℕ}
    (hx : x ∈ P.strictFeasibleSet) (hobj_cont : Continuous P.obj)
    (hcon_cont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hc : 0 < c) (hη : 0 < η) (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax) (hLmax : 0 < Lmax)
    (hLK : 2 * Lmax ≤ K) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax) (hMmax : 0 < Mmax)
    (hc_con : ∀ i, 2 * (c * η) ≤ -P.con i x) (hν_pos : 0 < ν)
    (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax)
    (hξObjP_lp : MemLp ξObjPlus 2 μNoise) (hξObjM_lp : MemLp ξObjMinus 2 μNoise)
    (hξConP_lp : ∀ i, MemLp (ξConPlus i) 2 μNoise)
    (hξConM_lp : ∀ i, MemLp (ξConMinus i) 2 μNoise)
    (hξObjP_mean : ∫ ω, ξObjPlus ω ∂μNoise = 0) (hξObjM_mean : ∫ ω, ξObjMinus ω ∂μNoise = 0)
    (hξConP_mean : ∀ i, ∫ ω, ξConPlus i ω ∂μNoise = 0)
    (hξConM_mean : ∀ i, ∫ ω, ξConMinus i ω ∂μNoise = 0)
    (hξObjP_var : ∫ ω, (ξObjPlus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξObjM_var : ∫ ω, (ξObjMinus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξConP_var : ∀ i, ∫ ω, (ξConPlus i ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξConM_var : ∀ i, ∫ ω, (ξConMinus i ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hσ_nn : 0 ≤ σ) (hσ_val : σ ≤ σValMax) (hδVal0 : 0 < δVal) (hδGrad0 : 0 < δGrad)
    (hn : batchSizeChebyshevNonConvex m c η Lmax K σValMax
      (zerothOrderGradVarMaxSq d ν Lmax Mmax σ) (min δVal δGrad) ≤ n) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
      (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
    let epsGrad := min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8))
    1 - ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad) ≤
      (batchMeasure (uniformSphereNoiseMeasure d μNoise) n).real
        {ω | zerothOrderGoodStep P O η K (fun _ ↦ epsVal) (fun _ ↦ epsGrad)
          (fun i ↦ ν * M i) (η / 4) x n ω} := by
  intro O epsVal epsGrad
  set epsGrad₀ := min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4)
  have hK : 0 < K := by linarith
  have hball := (closedBall_safeSampleRadius_subset_strictFeasibleSet hx hcon_cont hls hL hM hc hη
    (by simpa [mul_assoc] using hc_con)
    (hν_le.trans (safeSampleRadius_le_stepSafetyBound m c η R Lmax K Mmax))).1
  have heV_pos : 0 < epsVal := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have heG₀_pos : 0 < epsGrad₀ := lt_min (by positivity) (by positivity)
  have heG_pos : 0 < epsGrad := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrad := chebyshev_rad_le_of_ceil (lt_min hδVal0 hδGrad0) heV_pos
    (lt_min heG₀_pos heG_pos) (by simpa only [batchSizeChebyshevNonConvex_apply] using hn)
  have hσ_le : √(σ ^ 2 / ((n : ℝ) * δVal)) ≤ epsVal :=
    (Real.sqrt_le_sqrt (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hσ_nn hσ_val 2)
      (mul_pos (Nat.cast_pos.mpr hrad.1) (lt_min hδVal0 hδGrad0))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)))).trans hrad.2.1
  have hvar_min : √(zerothOrderGradVarMaxSq d ν Lmax Mmax σ / ((n : ℝ) * δGrad)) ≤
      min epsGrad₀ epsGrad :=
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (zerothOrderGradVarMaxSq_nonneg d ν Lmax Mmax σ)
      (mul_pos (Nat.cast_pos.mpr hrad.1) (lt_min hδVal0 hδGrad0))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)))).trans hrad.2.2
  have hb₀ := safeSampleRadius_bias₀_le_nonConvex hη.le hM₀ hMmax hν_pos.le hν_le
  have hbM := safeSampleRadius_biasCon_le_nonConvex hc.le hη.le le_rfl hMmax hν_pos.le hν_le
  have hbC : ∀ i, ν * M i ≤ min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8)) :=
    fun i ↦ safeSampleRadius_biasCon_le_nonConvex hc.le hη.le (hM i) hMmax hν_pos.le hν_le
  have herr : (ν * M₀ + epsGrad₀) +
      (m : ℝ) * (((Lmax + K / 4) * epsVal) / (2 * c ^ 2 * η) + (ν * Mmax + epsGrad) / c) ≤
      η / 4 := by
    let u : ℝ := η / (4 * (3 * (m : ℝ) + 2))
    have h1 : ν * M₀ ≤ u := hb₀.trans (min_le_left _ _)
    have h2 : epsGrad₀ ≤ u := min_le_left _ _
    have h3 : ((Lmax + K / 4) * epsVal) / (2 * c ^ 2 * η) ≤ u := by
      have hev := min_le_right (min ((c * η) / 2) (2 * c ^ 2 * η))
        (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hev (by positivity))
        (by positivity)).trans_eq (by dsimp [u]; field_simp [hc.ne', hη.ne'])
    have h4 : (ν * Mmax + epsGrad) / c ≤ 2 * u := by
      have h4a : ν * Mmax ≤ (c * η) / (4 * (3 * (m : ℝ) + 2)) := hbM.trans (min_le_left _ _)
      have h4b : epsGrad ≤ (c * η) / (4 * (3 * (m : ℝ) + 2)) := min_le_left _ _
      exact (div_le_div_of_nonneg_right (add_le_add h4a h4b) hc.le).trans_eq
        (by dsimp [u]; field_simp [hc.ne']; ring)
    have h5 : (m : ℝ) * (((Lmax + K / 4) * epsVal) / (2 * c ^ 2 * η) + (ν * Mmax + epsGrad) / c) ≤
        (m : ℝ) * (3 * u) :=
      (mul_le_mul_of_nonneg_left (add_le_add h3 h4) (Nat.cast_nonneg m)).trans_eq (by ring)
    have hcalc : (u + u) + (m : ℝ) * (3 * u) = η / 4 := by
      have hne : (3 * (m : ℝ) + 2) ≠ 0 := by positivity
      dsimp [u]; field_simp [hne]; ring
    linarith
  exact probReal_zerothOrder_chebyshev_goodStep_core hx hobj_cont hcon_cont hls hc hη hL₀ hL hLK
    hM₀ hM hc_con hν_pos hball hξObjP_lp hξObjM_lp hξConP_lp hξConM_lp hξObjP_mean hξObjM_mean
    hξConP_mean hξConM_mean hξObjP_var hξObjM_var hξConP_var hξConM_var hδVal0 hδGrad0 hrad.1
    heV_pos heG₀_pos heG_pos hσ_le (hvar_min.trans (min_le_left _ _))
    (hvar_min.trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) (hb₀.trans (min_le_right _ _)) (min_le_right _ _)
    (fun i ↦ (hbC i).trans ((min_le_right _ _).trans (min_le_right _ _)))
    ((min_le_right _ _).trans (min_le_right _ _))
    (fun i ↦ (hbC i).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans (min_le_left _ _)) herr

/-- Single-step zeroth-order convex good-step guarantee under Chebyshev `L²` variance
concentration (`batchSizeChebyshevConvex`). -/
theorem probReal_zerothOrder_convex_chebyshev_goodStep_ge {d m : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    {P : BarrierProgram d m} {x : EuclideanSpace ℝ (Fin d)}
    {c η R L₀ M₀ Lmax Mmax K σ σValMax δVal δGrad ν : ℝ} {L M : Fin m → ℝ}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ} {n : ℕ}
    (hx : x ∈ P.strictFeasibleSet) (hobj_cont : Continuous P.obj)
    (hcon_cont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hc : 0 < c) (hη : 0 < η) (hR : 0 < R) (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax)
    (hLmax : 0 < Lmax) (hLK : 2 * Lmax ≤ K) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax)
    (hMmax : 0 < Mmax) (hc_con : ∀ i, 2 * (c * η) ≤ -P.con i x) (hν_pos : 0 < ν)
    (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax)
    (hξObjP_lp : MemLp ξObjPlus 2 μNoise) (hξObjM_lp : MemLp ξObjMinus 2 μNoise)
    (hξConP_lp : ∀ i, MemLp (ξConPlus i) 2 μNoise)
    (hξConM_lp : ∀ i, MemLp (ξConMinus i) 2 μNoise)
    (hξObjP_mean : ∫ ω, ξObjPlus ω ∂μNoise = 0) (hξObjM_mean : ∫ ω, ξObjMinus ω ∂μNoise = 0)
    (hξConP_mean : ∀ i, ∫ ω, ξConPlus i ω ∂μNoise = 0)
    (hξConM_mean : ∀ i, ∫ ω, ξConMinus i ω ∂μNoise = 0)
    (hξObjP_var : ∫ ω, (ξObjPlus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξObjM_var : ∫ ω, (ξObjMinus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξConP_var : ∀ i, ∫ ω, (ξConPlus i ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξConM_var : ∀ i, ∫ ω, (ξConMinus i ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hσ_nn : 0 ≤ σ) (hσ_val : σ ≤ σValMax) (hδVal0 : 0 < δVal) (hδGrad0 : 0 < δGrad)
    (hn : batchSizeChebyshevConvex m c η R Lmax K σValMax
      (zerothOrderGradVarMaxSq d ν Lmax Mmax σ) (min δVal δGrad) ≤ n) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
      ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
    let epsGrad := min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8))
    1 - ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad) ≤
      (batchMeasure (uniformSphereNoiseMeasure d μNoise) n).real
        {ω | zerothOrderGoodStep P O η K (fun _ ↦ epsVal) (fun _ ↦ epsGrad)
          (fun i ↦ ν * M i) (η / (2 * R)) x n ω} := by
  intro O epsVal epsGrad
  set epsGrad₀ := min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4)
  have hK : 0 < K := by linarith
  have hball := (closedBall_safeSampleRadius_subset_strictFeasibleSet hx hcon_cont hls hL hM hc hη
    (by simpa [mul_assoc] using hc_con)
    (hν_le.trans (safeSampleRadius_le_stepSafetyBound m c η R Lmax K Mmax))).1
  have heV_pos : 0 < epsVal := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have heG₀_pos : 0 < epsGrad₀ := lt_min (by positivity) (by positivity)
  have heG_pos : 0 < epsGrad := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrad := chebyshev_rad_le_of_ceil (lt_min hδVal0 hδGrad0) heV_pos
    (lt_min heG₀_pos heG_pos) (by simpa only [batchSizeChebyshevConvex_apply] using hn)
  have hσ_le : √(σ ^ 2 / ((n : ℝ) * δVal)) ≤ epsVal :=
    (Real.sqrt_le_sqrt (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hσ_nn hσ_val 2)
      (mul_pos (Nat.cast_pos.mpr hrad.1) (lt_min hδVal0 hδGrad0))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)))).trans hrad.2.1
  have hvar_min : √(zerothOrderGradVarMaxSq d ν Lmax Mmax σ / ((n : ℝ) * δGrad)) ≤
      min epsGrad₀ epsGrad :=
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (zerothOrderGradVarMaxSq_nonneg d ν Lmax Mmax σ)
      (mul_pos (Nat.cast_pos.mpr hrad.1) (lt_min hδVal0 hδGrad0))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)))).trans hrad.2.2
  have hb₀ := safeSampleRadius_bias₀_le_convex hη.le hR hM₀ hMmax hν_pos.le hν_le
  have hbM := safeSampleRadius_biasCon_le_convex hc.le hη.le hR le_rfl hMmax hν_pos.le hν_le
  have hbC : ∀ i, ν * M i ≤ min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8)) :=
    fun i ↦ safeSampleRadius_biasCon_le_convex hc.le hη.le hR (hM i) hMmax hν_pos.le hν_le
  have herr : (ν * M₀ + epsGrad₀) +
      (m : ℝ) * (((Lmax + K / 4) * epsVal) / (2 * c ^ 2 * η) + (ν * Mmax + epsGrad) / c) ≤
      η / (2 * R) := by
    let u : ℝ := η / (2 * (3 * (m : ℝ) + 2) * R)
    have h1 : ν * M₀ ≤ u := hb₀.trans (min_le_left _ _)
    have h2 : epsGrad₀ ≤ u := min_le_left _ _
    have h3 : ((Lmax + K / 4) * epsVal) / (2 * c ^ 2 * η) ≤ u := by
      have hev := min_le_right (min ((c * η) / 2) (2 * c ^ 2 * η))
        ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hev (by positivity))
        (by positivity)).trans_eq (by dsimp [u]; field_simp [hc.ne', hη.ne', hR.ne'])
    have h4 : (ν * Mmax + epsGrad) / c ≤ 2 * u := by
      have h4a : ν * Mmax ≤ (c * η) / (2 * (3 * (m : ℝ) + 2) * R) := hbM.trans (min_le_left _ _)
      have h4b : epsGrad ≤ (c * η) / (2 * (3 * (m : ℝ) + 2) * R) := min_le_left _ _
      exact (div_le_div_of_nonneg_right (add_le_add h4a h4b) hc.le).trans_eq
        (by dsimp [u]; field_simp [hc.ne', hR.ne']; ring)
    have h5 : (m : ℝ) * (((Lmax + K / 4) * epsVal) / (2 * c ^ 2 * η) + (ν * Mmax + epsGrad) / c) ≤
        (m : ℝ) * (3 * u) :=
      (mul_le_mul_of_nonneg_left (add_le_add h3 h4) (Nat.cast_nonneg m)).trans_eq (by ring)
    have hcalc : (u + u) + (m : ℝ) * (3 * u) = η / (2 * R) := by
      have hne : (3 * (m : ℝ) + 2) ≠ 0 := by positivity
      dsimp [u]; field_simp [hne, hR.ne']; ring
    linarith
  exact probReal_zerothOrder_chebyshev_goodStep_core hx hobj_cont hcon_cont hls hc hη hL₀ hL hLK
    hM₀ hM hc_con hν_pos hball hξObjP_lp hξObjM_lp hξConP_lp hξConM_lp hξObjP_mean hξObjM_mean
    hξConP_mean hξConM_mean hξObjP_var hξObjM_var hξConP_var hξConM_var hδVal0 hδGrad0 hrad.1
    heV_pos heG₀_pos heG_pos hσ_le (hvar_min.trans (min_le_left _ _))
    (hvar_min.trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) (hb₀.trans (min_le_right _ _)) (min_le_right _ _)
    (fun i ↦ (hbC i).trans ((min_le_right _ _).trans (min_le_right _ _)))
    ((min_le_right _ _).trans (min_le_right _ _))
    (fun i ↦ (hbC i).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans (min_le_left _ _)) herr

end ChebyshevEstimator

end Papers.arxiv_2207_10415
