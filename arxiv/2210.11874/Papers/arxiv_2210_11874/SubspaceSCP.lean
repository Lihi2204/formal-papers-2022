module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Natali, Geert Leus, "Blind
   Polynomial Regression", arXiv:2210.11874 (v2), https://arxiv.org/abs/2210.11874. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2210_11874.SubspaceGradient

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 3.2: Sequential Convex Programming (SCP) Trust-Region and Line-Search Descent

This module formalizes the Sequential Convex Programming (SCP) optimization method for the
non-convex subspace fitting problem `min_x subspaceCost P K x` from `arXiv:2210.11874v2`
(Alberto Natali and Geert Leus, "Blind Polynomial Regression"), verified under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2210.11874».scpTrustRegion`: `L^p` trust-region ball `{x | ‖x - xCurr‖ ^ 2 ≤ ρ}`,
  with convexity (`convex_scpTrustRegion`), closedness (`isClosed_scpTrustRegion`), and compactness
  (`isCompact_scpTrustRegion`).
- `Papers.«arxiv-2210.11874».scpLinearModel`,
  `Papers.«arxiv-2210.11874».exists_isMinOn_scpLinearModel`,
  `Papers.«arxiv-2210.11874».dotProduct_grad_sub_lt_zero_of_isMinOn`: first-order Taylor
  approximation, minimizer attainment over `scpTrustRegion`, and strict descent direction at
  non-stationary points.
- `Papers.«arxiv-2210.11874».euclideanTrustRegionStep`,
  `Papers.«arxiv-2210.11874».euclideanTrustRegionStep_mem_scpTrustRegion`,
  `Papers.«arxiv-2210.11874».isMinOn_scpLinearModel_euclideanTrustRegionStep`: closed-form
  Euclidean (`p = 2`) trust-region minimizer step.
- `Papers.«arxiv-2210.11874».exists_isMinOn_lineSearch`,
  `Papers.«arxiv-2210.11874».exists_lineSearch_strict_descent`,
  `Papers.«arxiv-2210.11874».lineSearch_strict_descent_of_isMinOn`,
  `Papers.«arxiv-2210.11874».lt_one_of_isMinOn_lineSearch`,
  `Papers.«arxiv-2210.11874».scpLineSearchStepPiLp`, `Papers.«arxiv-2210.11874».scpIteratePiLp`,
  `Papers.«arxiv-2210.11874».antitone_subspaceCost_scpIteratePiLp`,
  `Papers.«arxiv-2210.11874».subspaceCost_scpIteratePiLp_succ_lt`,
  `Papers.«arxiv-2210.11874».tendsto_subspaceCost_scpIteratePiLp`,
  `Papers.«arxiv-2210.11874».scpLineSearchStep`, `Papers.«arxiv-2210.11874».scpIterate`,
  `Papers.«arxiv-2210.11874».antitone_subspaceCost_scpIterate`,
  `Papers.«arxiv-2210.11874».subspaceCost_scpIterate_succ_lt`,
  `Papers.«arxiv-2210.11874».tendsto_subspaceCost_scpIterate`: exact line-search minimization on
  `[0, 1]`, strict per-step cost decrease at non-stationary iterates, and monotone convergence of
  the objective sequence for both general `1 ≤ p` (`PiLp p`) and explicit `p = 2` closed-form steps.
- `Papers.«arxiv-2210.11874».not_exists_isMinOn_open_interval_of_grad_ne_zero`,
  `Papers.«arxiv-2210.11874».errata_open_interval_lineSearch_unattained`: proof and concrete
  `N = 5, K = 3, L = 3` economy-SVD counterexample showing that restricting the line-search
  parameter `α` to the open interval `(0, 1)` (as written in Eq. (17) of `03-proposed.tex:157`)
  can fail to attain a minimum when the minimum on `[0, 1]` occurs at an endpoint.

## Source correspondence

- Section 3.2 ("SCP", Eqs. (15)–(18), `\label{eq:trust-region}`, `03-proposed.tex:139-160`):
  `scpTrustRegion`,
  `scpLinearModel`, `exists_isMinOn_scpLinearModel`, `dotProduct_grad_sub_lt_zero_of_isMinOn`,
  `euclideanTrustRegionStep`, `euclideanTrustRegionStep_mem_scpTrustRegion`,
  `isMinOn_scpLinearModel_euclideanTrustRegionStep`, `convex_comb_mem_scpTrustRegion`,
  `exists_isMinOn_lineSearch`, `exists_lineSearch_strict_descent`,
  `lineSearch_strict_descent_of_isMinOn`, `lt_one_of_isMinOn_lineSearch`,
  `scpLineSearchStepPiLp`, `scpIteratePiLp`, `antitone_subspaceCost_scpIteratePiLp`,
  `subspaceCost_scpIteratePiLp_succ_lt`, `tendsto_subspaceCost_scpIteratePiLp`,
  `scpLineSearchStep`, `scpIterate`, `antitone_subspaceCost_scpIterate`,
  `subspaceCost_scpIterate_succ_lt`, `tendsto_subspaceCost_scpIterate`,
  `not_exists_isMinOn_open_interval_of_grad_ne_zero`,
  `errata_open_interval_lineSearch_unattained`.
-/

@[expose] public section

namespace Papers.arxiv_2210_11874

open scoped Matrix Matrix.Norms.Frobenius ENNReal InnerProductSpace

/-! ### 1. Trust-region ball and linearized subproblem -/

section TrustRegion

/-- `L^p` trust-region ball `{ x | ‖x - xCurr‖ ^ 2 ≤ ρ }` around `xCurr`. -/
def scpTrustRegion {N : ℕ} (p : ℝ≥0∞) (xCurr : PiLp p (fun _ : Fin N ↦ ℝ)) (ρ : ℝ) :
    Set (PiLp p (fun _ : Fin N ↦ ℝ)) :=
  { x | ‖x - xCurr‖ ^ 2 ≤ ρ }

/-- Definitional expansion of `scpTrustRegion`. -/
theorem scpTrustRegion_def {N : ℕ} (p : ℝ≥0∞) (xCurr : PiLp p (fun _ : Fin N ↦ ℝ)) (ρ : ℝ) :
    scpTrustRegion p xCurr ρ = { x | ‖x - xCurr‖ ^ 2 ≤ ρ } :=
  rfl

private lemma norm_zero_piLp_real (p : ℝ≥0∞) (N : ℕ) :
    ‖(0 : PiLp p (fun _ : Fin N ↦ ℝ))‖ = 0 := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.norm_eq_card]
    simp
  · rw [PiLp.norm_eq_ciSup]
    simp
  · rw [PiLp.norm_eq_sum hp]
    simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- For `0 ≤ ρ`, the center `xCurr` lies in `scpTrustRegion p xCurr ρ`. -/
theorem self_mem_scpTrustRegion {N : ℕ} (p : ℝ≥0∞) (xCurr : PiLp p (fun _ : Fin N ↦ ℝ))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    xCurr ∈ scpTrustRegion p xCurr ρ := by
  rw [scpTrustRegion_def, Set.mem_ofPred_eq, sub_self, norm_zero_piLp_real]
  simpa using hρ

private lemma scpTrustRegion_eq_closedBall_or_empty {N : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (xCurr : PiLp p (fun _ : Fin N ↦ ℝ)) (ρ : ℝ) :
    (0 ≤ ρ ∧ scpTrustRegion p xCurr ρ =
      let _ : Fact (1 ≤ p) := ⟨hp⟩
      Metric.closedBall xCurr (Real.sqrt ρ)) ∨
    (¬ 0 ≤ ρ ∧ scpTrustRegion p xCurr ρ = ∅) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  by_cases hρ : 0 ≤ ρ
  · refine .inl ⟨hρ, ?_⟩
    ext x
    rw [scpTrustRegion_def, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
    exact ⟨fun h ↦ Real.le_sqrt_of_sq_le h,
      fun h ↦ by simpa [Real.sq_sqrt hρ] using pow_le_pow_left₀ (norm_nonneg _) h 2⟩
  · refine .inr ⟨hρ, ?_⟩
    ext x
    simp only [scpTrustRegion_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le (lt_of_not_ge hρ) (sq_nonneg _)

/-- For `1 ≤ p`, `scpTrustRegion p xCurr ρ` is convex. -/
theorem convex_scpTrustRegion {N : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (xCurr : PiLp p (fun _ : Fin N ↦ ℝ)) (ρ : ℝ) :
    Convex ℝ (scpTrustRegion p xCurr ρ) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rcases scpTrustRegion_eq_closedBall_or_empty hp xCurr ρ with ⟨_, hball⟩ | ⟨_, hempty⟩
  · rw [hball]
    exact convex_closedBall xCurr (Real.sqrt ρ)
  · rw [hempty]
    exact convex_empty

private lemma continuous_sub_right_piLp {N : ℕ} (p : ℝ≥0∞)
    (xCurr : PiLp p (fun _ : Fin N ↦ ℝ)) :
    Continuous (fun x : PiLp p (fun _ : Fin N ↦ ℝ) ↦ x - xCurr) :=
  (PiLp.continuous_toLp p _).comp
    ((continuous_sub_right (WithLp.ofLp xCurr)).comp (PiLp.continuous_ofLp p _))

/-- `scpTrustRegion p xCurr ρ` is closed for all `p : ℝ≥0∞`. -/
theorem isClosed_scpTrustRegion {N : ℕ} (p : ℝ≥0∞) (xCurr : PiLp p (fun _ : Fin N ↦ ℝ))
    (ρ : ℝ) :
    IsClosed (scpTrustRegion p xCurr ρ) := by
  rw [scpTrustRegion_def]
  rcases eq_or_ne p 0 with rfl | hp0
  · have hpre : { x : PiLp 0 (fun _ : Fin N ↦ ℝ) | ‖x - xCurr‖ ^ 2 ≤ ρ } =
        (fun x : PiLp 0 (fun _ : Fin N ↦ ℝ) ↦ x - xCurr) ⁻¹'
          ⋃ s ∈ (Finset.univ.powerset.filter fun s : Finset (Fin N) ↦ (s.card : ℝ) ^ 2 ≤ ρ),
            ⋂ i ∈ sᶜ, (fun y : PiLp 0 (fun _ : Fin N ↦ ℝ) ↦ y i) ⁻¹' {0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_powerset, Finset.subset_univ, true_and, Set.mem_iInter, Finset.mem_compl,
        Set.mem_singleton_iff, PiLp.norm_eq_card, Real.norm_eq_abs, ne_eq, abs_eq_zero]
      constructor
      · intro hx
        let s : Finset (Fin N) := {i | (x - xCurr) i ≠ 0}.toFinite.toFinset
        refine ⟨s, ⟨hx, ?_⟩⟩
        intro i his
        by_contra hxi
        exact his ((Set.Finite.mem_toFinset _).mpr hxi)
      · rintro ⟨s, hsρ, hzero⟩
        have hsub : {i | (x - xCurr) i ≠ 0}.toFinite.toFinset ⊆ s := by
          intro i hi
          by_contra his
          exact (Set.Finite.mem_toFinset _).mp hi (hzero i his)
        have hcard : ({i | (x - xCurr) i ≠ 0}.toFinite.toFinset.card : ℝ) ≤ s.card :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        have hsq : ({i | (x - xCurr) i ≠ 0}.toFinite.toFinset.card : ℝ) ^ 2 ≤
            (s.card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
        exact hsq.trans hsρ
    rw [hpre]
    refine IsClosed.preimage (continuous_sub_right_piLp 0 xCurr) ?_
    refine isClosed_biUnion_finset fun s _ ↦ isClosed_biInter fun i _ ↦ ?_
    exact isClosed_singleton.preimage (PiLp.continuous_apply 0 _ i)
  · have hcont : Continuous (fun y : PiLp p (fun _ : Fin N ↦ ℝ) ↦ ‖y‖) := by
      rcases eq_or_ne p ⊤ with rfl | hpTop
      · have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
        exact continuous_norm
      · have hppos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
        simp_rw [PiLp.norm_eq_sum hppos, Real.norm_eq_abs]
        refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (by positivity))
        exact continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_abs.comp (PiLp.continuous_apply p _ i)).rpow_const
            (fun _ ↦ Or.inr hppos.le)
    exact isClosed_Iic.preimage ((hcont.comp (continuous_sub_right_piLp p xCurr)).pow 2)

/-- For `1 ≤ p`, `scpTrustRegion p xCurr ρ` is compact. -/
theorem isCompact_scpTrustRegion {N : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (xCurr : PiLp p (fun _ : Fin N ↦ ℝ)) (ρ : ℝ) :
    IsCompact (scpTrustRegion p xCurr ρ) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rcases scpTrustRegion_eq_closedBall_or_empty hp xCurr ρ with ⟨_, hball⟩ | ⟨_, hempty⟩
  · rw [hball]
    exact isCompact_closedBall xCurr (Real.sqrt ρ)
  · rw [hempty]
    exact isCompact_empty

/-- First-order Taylor linear model of `subspaceCost P K` around `xCurr`. -/
noncomputable def scpLinearModel {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (xCurr x : Fin N → ℝ) : ℝ :=
  subspaceCost P K xCurr + dotProduct (subspaceCostGrad P K xCurr) (x - xCurr)

/-- Definitional expansion of `scpLinearModel`. -/
theorem scpLinearModel_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (xCurr x : Fin N → ℝ) :
    scpLinearModel P K xCurr x =
      subspaceCost P K xCurr + dotProduct (subspaceCostGrad P K xCurr) (x - xCurr) :=
  rfl

private lemma continuous_scpLinearModel_piLp {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (p : ℝ≥0∞) (xCurr : PiLp p (fun _ : Fin N ↦ ℝ)) :
    Continuous (fun x : PiLp p (fun _ : Fin N ↦ ℝ) ↦ scpLinearModel P K xCurr x) := by
  simp_rw [scpLinearModel_def, dotProduct, Pi.sub_apply]
  refine continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact continuous_const.mul ((PiLp.continuous_apply p _ i).sub continuous_const)

/-- For `1 ≤ p` and `0 ≤ ρ`, `scpLinearModel P K xCurr` attains its minimum over
`scpTrustRegion p xCurr ρ`. -/
theorem exists_isMinOn_scpLinearModel {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (xCurr : PiLp p (fun _ : Fin N ↦ ℝ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ xHat ∈ scpTrustRegion p xCurr ρ,
      IsMinOn (fun x : PiLp p (fun _ : Fin N ↦ ℝ) ↦ scpLinearModel P K xCurr x)
        (scpTrustRegion p xCurr ρ) xHat :=
  (isCompact_scpTrustRegion hp xCurr ρ).exists_isMinOn ⟨xCurr, self_mem_scpTrustRegion p xCurr hρ⟩
    (continuous_scpLinearModel_piLp P K p xCurr).continuousOn

/-- Whenever `0 < ρ` and `subspaceCostGrad P K xCurr ≠ 0`, any trust-region minimizer `xHat` of
`scpLinearModel` satisfies the strict descent condition `dotProduct grad (xHat - xCurr) < 0`. -/
theorem dotProduct_grad_sub_lt_zero_of_isMinOn {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {xCurr xHat : PiLp p (fun _ : Fin N ↦ ℝ)} {ρ : ℝ} (hρ : 0 < ρ)
    (hmin : IsMinOn (fun x : PiLp p (fun _ : Fin N ↦ ℝ) ↦ scpLinearModel P K xCurr x)
      (scpTrustRegion p xCurr ρ) xHat)
    (hgrad : subspaceCostGrad P K xCurr ≠ 0) :
    dotProduct (subspaceCostGrad P K xCurr) (xHat - xCurr) < 0 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let g := subspaceCostGrad P K xCurr
  let d : PiLp p (fun _ : Fin N ↦ ℝ) := WithLp.toLp p (-g)
  have hd0 : d ≠ 0 := by
    intro hd
    apply hgrad
    have hof : (-g) = 0 := congrArg WithLp.ofLp hd
    exact neg_eq_zero.mp hof
  have hdnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  let t : ℝ := Real.sqrt ρ / ‖d‖
  have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hρ) hdnorm
  let z : PiLp p (fun _ : Fin N ↦ ℝ) := xCurr + t • d
  have hz_mem : z ∈ scpTrustRegion p xCurr ρ := by
    rw [scpTrustRegion_def, Set.mem_ofPred_eq, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
    have hmul : t * ‖d‖ = Real.sqrt ρ := div_mul_cancel₀ (Real.sqrt ρ) hdnorm.ne'
    rw [hmul, Real.sq_sqrt hρ.le]
  have hgg : 0 < dotProduct g g := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hgrad
    have hpos0 : 0 < g i₀ * g i₀ := mul_self_pos.mpr hi₀
    have hle : g i₀ * g i₀ ≤ ∑ i : Fin N, g i * g i :=
      Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (g i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le hpos0 hle
  have hz_val : scpLinearModel P K xCurr z < subspaceCost P K xCurr := by
    rw [scpLinearModel_def]
    have hdot : dotProduct g (z - xCurr) = -(t * dotProduct g g) := by
      have hzsub : (z : Fin N → ℝ) - xCurr = fun i ↦ -(t * g i) := by
        ext i
        simp [z, d]
      rw [hzsub]
      simp only [dotProduct]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdot]
    have hprod : 0 < t * dotProduct g g := mul_pos ht hgg
    linarith
  have hhat_le : scpLinearModel P K xCurr xHat ≤ scpLinearModel P K xCurr z := hmin hz_mem
  rw [scpLinearModel_def] at hhat_le
  linarith

/-- Closed-form Euclidean (`p = 2`) trust-region minimizer step. -/
noncomputable def euclideanTrustRegionStep {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (xCurr : EuclideanSpace ℝ (Fin N)) (ρ : ℝ) : EuclideanSpace ℝ (Fin N) :=
  if _ : subspaceCostGrad P K xCurr = 0 then xCurr
  else
    xCurr -
      (Real.sqrt ρ / ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K xCurr)‖) •
        (EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K xCurr)

/-- Definitional expansion of `euclideanTrustRegionStep`. -/
theorem euclideanTrustRegionStep_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (xCurr : EuclideanSpace ℝ (Fin N)) (ρ : ℝ) :
    euclideanTrustRegionStep P K xCurr ρ =
      if _ : subspaceCostGrad P K xCurr = 0 then xCurr
      else
        xCurr -
          (Real.sqrt ρ / ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K xCurr)‖) •
            (EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K xCurr) :=
  rfl

/-- For `0 ≤ ρ`, `euclideanTrustRegionStep P K xCurr ρ` lies in `scpTrustRegion 2 xCurr ρ`. -/
theorem euclideanTrustRegionStep_mem_scpTrustRegion {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (K : ℕ) (xCurr : EuclideanSpace ℝ (Fin N)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    euclideanTrustRegionStep P K xCurr ρ ∈ scpTrustRegion 2 xCurr ρ := by
  rw [euclideanTrustRegionStep_def]
  split_ifs with hgrad
  · exact self_mem_scpTrustRegion 2 xCurr hρ
  · set gVec := (EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K xCurr)
    have hg0 : gVec ≠ 0 := fun h ↦ hgrad ((EuclideanSpace.equiv (Fin N) ℝ).symm.injective
      (by simpa [gVec] using h))
    have hgnorm : 0 < ‖gVec‖ := norm_pos_iff.mpr hg0
    have hs : 0 ≤ Real.sqrt ρ / ‖gVec‖ := div_nonneg (Real.sqrt_nonneg ρ) hgnorm.le
    rw [scpTrustRegion_def, Set.mem_ofPred_eq, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hs, div_mul_cancel₀ (Real.sqrt ρ) hgnorm.ne', Real.sq_sqrt hρ]

/-- `euclideanTrustRegionStep P K xCurr ρ` minimizes `scpLinearModel P K xCurr` over
`scpTrustRegion 2 xCurr ρ`. -/
theorem isMinOn_scpLinearModel_euclideanTrustRegionStep {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ) (xCurr : EuclideanSpace ℝ (Fin N)) (ρ : ℝ) :
    IsMinOn (fun x : EuclideanSpace ℝ (Fin N) ↦ scpLinearModel P K xCurr x)
      (scpTrustRegion 2 xCurr ρ) (euclideanTrustRegionStep P K xCurr ρ) := by
  intro x hx
  rw [euclideanTrustRegionStep_def]
  split_ifs with hgrad
  · simp [scpLinearModel_def, hgrad]
  · set gVec := (EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K xCurr)
    have hg0 : gVec ≠ 0 := fun h ↦ hgrad ((EuclideanSpace.equiv (Fin N) ℝ).symm.injective
      (by simpa [gVec] using h))
    have hgnorm : 0 < ‖gVec‖ := norm_pos_iff.mpr hg0
    rw [scpTrustRegion_def, Set.mem_ofPred_eq] at hx
    have hxnorm : ‖x - xCurr‖ ≤ Real.sqrt ρ := Real.le_sqrt_of_sq_le hx
    have hdot_x : dotProduct (subspaceCostGrad P K xCurr) (x - xCurr) = ⟪gVec, x - xCurr⟫_ℝ := by
      simp [gVec, dotProduct, PiLp.inner_apply, mul_comm]
    have hcs : -⟪gVec, x - xCurr⟫_ℝ ≤ ‖gVec‖ * Real.sqrt ρ := by
      calc
        -⟪gVec, x - xCurr⟫_ℝ ≤ |⟪gVec, x - xCurr⟫_ℝ| := neg_le_abs _
        _ ≤ ‖gVec‖ * ‖x - xCurr‖ := abs_real_inner_le_norm gVec (x - xCurr)
        _ ≤ ‖gVec‖ * Real.sqrt ρ := mul_le_mul_of_nonneg_left hxnorm (norm_nonneg gVec)
    have hdot_step :
        dotProduct (subspaceCostGrad P K xCurr)
            (((xCurr - (Real.sqrt ρ / ‖gVec‖) • gVec : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ) -
              xCurr) =
          -(‖gVec‖ * Real.sqrt ρ) := by
      have hsub : (((xCurr - (Real.sqrt ρ / ‖gVec‖) • gVec : EuclideanSpace ℝ (Fin N)) :
          Fin N → ℝ) - xCurr) =
          ((-((Real.sqrt ρ / ‖gVec‖) • gVec) : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ) := by
        ext i
        simp
      rw [hsub]
      have hdot :
          dotProduct (subspaceCostGrad P K xCurr)
              ((-((Real.sqrt ρ / ‖gVec‖) • gVec) : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ) =
            ⟪gVec, -((Real.sqrt ρ / ‖gVec‖) • gVec)⟫_ℝ := by
        simp [gVec, dotProduct, PiLp.inner_apply, mul_comm]
      rw [hdot, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hgnorm.ne']
    change subspaceCost P K xCurr +
        dotProduct (subspaceCostGrad P K xCurr)
          (((xCurr - (Real.sqrt ρ / ‖gVec‖) • gVec : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ) -
            xCurr) ≤
      subspaceCost P K xCurr + dotProduct (subspaceCostGrad P K xCurr) (x - xCurr)
    rw [hdot_step, hdot_x]
    linarith

end TrustRegion

/-! ### 2. Exact line search, SCP iterate convergence, and open-interval erratum -/

section LineSearchAndConvergence

/-- Any convex combination `α • xCurr + (1 - α) • xHat` (`α ∈ [0, 1]`) with `xHat` in the
trust region remains in `scpTrustRegion p xCurr ρ` (`1 ≤ p`, `0 ≤ ρ`). -/
theorem convex_comb_mem_scpTrustRegion {N : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {xCurr xHat : PiLp p (fun _ : Fin N ↦ ℝ)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hxHat : xHat ∈ scpTrustRegion p xCurr ρ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    α • xCurr + (1 - α) • xHat ∈ scpTrustRegion p xCurr ρ :=
  convex_scpTrustRegion hp xCurr ρ (self_mem_scpTrustRegion p xCurr hρ) hxHat hα.1
    (sub_nonneg.mpr hα.2) (add_sub_cancel α 1)

private lemma continuous_subspaceCost_lineSearch {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (xCurr xHat : Fin N → ℝ) :
    Continuous (fun α : ℝ ↦ subspaceCost P K (α • xCurr + (1 - α) • xHat)) := by
  simp_rw [subspaceCost_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    ← sq, Matrix.mul_apply, Matrix.vandermondeMat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_)
  refine (continuous_finsetSum Finset.univ fun m _ ↦ ?_).pow 2
  exact continuous_const.mul
    (((continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)).pow (j : ℕ))

/-- Existence of an exact line-search minimizer `αStar ∈ [0, 1]` along the segment between
`xCurr` and `xHat`. -/
theorem exists_isMinOn_lineSearch {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (xCurr xHat : Fin N → ℝ) :
    ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      IsMinOn (fun α : ℝ ↦ subspaceCost P K (α • xCurr + (1 - α) • xHat))
        (Set.Icc (0 : ℝ) 1) αStar :=
  isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    (continuous_subspaceCost_lineSearch P K xCurr xHat).continuousOn

/-- Exact line-search minimizer existence for `PiLp p` vectors. -/
theorem exists_isMinOn_lineSearch_piLp {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (p : ℝ≥0∞) (xCurr xHat : PiLp p (fun _ : Fin N ↦ ℝ)) :
    ∃ αStar ∈ Set.Icc (0 : ℝ) 1,
      IsMinOn (fun α : ℝ ↦ subspaceCost P K (α • xCurr + (1 - α) • xHat))
        (Set.Icc (0 : ℝ) 1) αStar := by
  have heq : (fun α : ℝ ↦ subspaceCost P K (α • xCurr + (1 - α) • xHat)) =
      fun α : ℝ ↦ subspaceCost P K (α • (xCurr : Fin N → ℝ) + (1 - α) • (xHat : Fin N → ℝ)) := by
    ext α
    rfl
  rw [heq]
  exact exists_isMinOn_lineSearch P K xCurr xHat

/-- If `dotProduct (subspaceCostGrad P K xCurr) (xHat - xCurr) < 0`, there exists `α ∈ (0, 1)`
achieving strict cost decrease
`subspaceCost P K (α • xCurr + (1 - α) • xHat) < subspaceCost P K xCurr`. -/
theorem exists_lineSearch_strict_descent {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {xCurr xHat : Fin N → ℝ}
    (hdesc : dotProduct (subspaceCostGrad P K xCurr) (xHat - xCurr) < 0) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      subspaceCost P K (α • xCurr + (1 - α) • xHat) < subspaceCost P K xCurr := by
  let x₀ : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm xCurr
  let d : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm (xHat - xCurr)
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ x₀ + t • d
  let φ : ℝ → ℝ := fun t ↦ subspaceCost P K (γ t)
  have hx₀ : (x₀ : Fin N → ℝ) = xCurr := rfl
  have hd : (d : Fin N → ℝ) = xHat - xCurr := rfl
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ subspaceCost P K y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        ((EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K xCurr))) (γ 0) := by
    simpa only [hγ0, hx₀] using hasFDerivAt_subspaceCost P K x₀
  have hγ : HasDerivAt γ d 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x₀
    rw [one_smul] at h1
    exact h1
  have hφ : HasDerivAt φ
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        ((EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K xCurr))) d) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hf hγ
  have hderiv_eq :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        ((EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K xCurr))) d =
      dotProduct (subspaceCostGrad P K xCurr) (xHat - xCurr) := by
    simp [d, dotProduct, PiLp.inner_apply, mul_comm]
  rw [hderiv_eq] at hφ
  set c := dotProduct (subspaceCostGrad P K xCurr) (xHat - xCurr)
  have htend : Filter.Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ * (φ t - φ 0)) (nhdsWithin 0 {0}ᶜ)
      (nhds c) := by
    rw [hasDerivAt_iff_tendsto_slope] at hφ
    have hslope_eq : (fun t : ℝ ↦ (t - 0)⁻¹ * (φ t - φ 0)) = slope φ 0 := by
      ext t
      rw [slope_def_field, div_eq_inv_mul]
    rw [hslope_eq]
    exact hφ
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, (t - 0)⁻¹ * (φ t - φ 0) < 0 :=
    htend.eventually (Iio_mem_nhds hdesc)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let t : ℝ := min (δ / 2) (1 / 2)
  have htpos : 0 < t := lt_min (half_pos hδpos) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htdist : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos)
  have hslope_neg : (t - 0)⁻¹ * (φ t - φ 0) < 0 := hδ ⟨htdist, htpos.ne'⟩
  rw [sub_zero] at hslope_neg
  have hφ_lt : φ t < φ 0 := by
    have hmul := mul_lt_mul_of_pos_left hslope_neg htpos
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul] at hmul
    exact sub_neg.mp hmul
  refine ⟨1 - t, ⟨sub_pos.mpr ht1, sub_lt_self 1 htpos⟩, ?_⟩
  have hline : (1 - t) • xCurr + (1 - (1 - t)) • xHat = (γ t : Fin N → ℝ) := by
    ext i
    simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, hx₀,
      hd, Pi.sub_apply]
    ring
  have hφ0 : φ 0 = subspaceCost P K xCurr := by
    simp [φ, γ, hx₀]
  rw [hline, ← hφ0]
  exact hφ_lt

/-- Any minimizer `αStar ∈ [0, 1]` of the line-search objective achieves strict descent whenever
`dotProduct (subspaceCostGrad P K xCurr) (xHat - xCurr) < 0`. -/
theorem lineSearch_strict_descent_of_isMinOn {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {xCurr xHat : Fin N → ℝ}
    (hdesc : dotProduct (subspaceCostGrad P K xCurr) (xHat - xCurr) < 0)
    {αStar : ℝ}
    (hmin : IsMinOn (fun α : ℝ ↦ subspaceCost P K (α • xCurr + (1 - α) • xHat))
      (Set.Icc (0 : ℝ) 1) αStar) :
    subspaceCost P K (αStar • xCurr + (1 - αStar) • xHat) < subspaceCost P K xCurr := by
  obtain ⟨α, hα, hlt⟩ := exists_lineSearch_strict_descent P K hdesc
  exact lt_of_le_of_lt (hmin (Set.Ioo_subset_Icc_self hα)) hlt

/-- Any minimizer `αStar ∈ [0, 1]` of the line-search objective satisfies `αStar < 1` whenever
`dotProduct (subspaceCostGrad P K xCurr) (xHat - xCurr) < 0` (possibly `αStar = 0`). -/
theorem lt_one_of_isMinOn_lineSearch {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {xCurr xHat : Fin N → ℝ}
    (hdesc : dotProduct (subspaceCostGrad P K xCurr) (xHat - xCurr) < 0)
    {αStar : ℝ} (hα : αStar ∈ Set.Icc (0 : ℝ) 1)
    (hmin : IsMinOn (fun α : ℝ ↦ subspaceCost P K (α • xCurr + (1 - α) • xHat))
      (Set.Icc (0 : ℝ) 1) αStar) :
    αStar < 1 := by
  refine lt_of_le_of_ne hα.2 ?_
  rintro rfl
  have hlt := lineSearch_strict_descent_of_isMinOn P K hdesc hmin
  have h1 : (1 : ℝ) • xCurr + (1 - (1 : ℝ)) • xHat = xCurr := by
    ext i
    simp
  rw [h1] at hlt
  exact lt_irrefl _ hlt

/-- `PiLp p` version of `exists_lineSearch_strict_descent`. -/
theorem exists_lineSearch_strict_descent_piLp {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (p : ℝ≥0∞) {xCurr xHat : PiLp p (fun _ : Fin N ↦ ℝ)}
    (hdesc : dotProduct (subspaceCostGrad P K xCurr) (xHat - xCurr) < 0) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      subspaceCost P K (α • xCurr + (1 - α) • xHat) < subspaceCost P K xCurr := by
  have hdesc' : dotProduct (subspaceCostGrad P K xCurr) ((xHat : Fin N → ℝ) - xCurr) < 0 := hdesc
  obtain ⟨α, hα, hlt⟩ := exists_lineSearch_strict_descent P K hdesc'
  exact ⟨α, hα, hlt⟩

/-- `PiLp p` version of `lineSearch_strict_descent_of_isMinOn`. -/
theorem lineSearch_strict_descent_of_isMinOn_piLp {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (p : ℝ≥0∞) {xCurr xHat : PiLp p (fun _ : Fin N ↦ ℝ)}
    (hdesc : dotProduct (subspaceCostGrad P K xCurr) (xHat - xCurr) < 0)
    {αStar : ℝ}
    (hmin : IsMinOn (fun α : ℝ ↦ subspaceCost P K (α • xCurr + (1 - α) • xHat))
      (Set.Icc (0 : ℝ) 1) αStar) :
    subspaceCost P K (αStar • xCurr + (1 - αStar) • xHat) < subspaceCost P K xCurr := by
  obtain ⟨α, hα, hlt⟩ := exists_lineSearch_strict_descent_piLp P K p hdesc
  exact lt_of_le_of_lt (hmin (Set.Ioo_subset_Icc_self hα)) hlt

/-- Exact line-search step choosing a minimizer `αStar ∈ [0, 1]` on the segment from `xCurr` to
`xHat` in `PiLp p (fun _ : Fin N ↦ ℝ)`. -/
noncomputable def scpLineSearchStepPiLp {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (p : ℝ≥0∞) (xCurr xHat : PiLp p (fun _ : Fin N ↦ ℝ)) : PiLp p (fun _ : Fin N ↦ ℝ) :=
  let αStar := (exists_isMinOn_lineSearch_piLp P K p xCurr xHat).choose
  αStar • xCurr + (1 - αStar) • xHat

/-- Definitional expansion of `scpLineSearchStepPiLp`. -/
theorem scpLineSearchStepPiLp_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (p : ℝ≥0∞) (xCurr xHat : PiLp p (fun _ : Fin N ↦ ℝ)) :
    scpLineSearchStepPiLp P K p xCurr xHat =
      let αStar := (exists_isMinOn_lineSearch_piLp P K p xCurr xHat).choose
      αStar • xCurr + (1 - αStar) • xHat :=
  rfl

/-- Sequential Convex Programming (SCP) iterate sequence in `PiLp p (fun _ : Fin N ↦ ℝ)` for
`1 ≤ p` and trust-region radii `0 ≤ ρ r`, choosing a trust-region minimizer of `scpLinearModel`
at each step followed by exact line search on `[0, 1]`. -/
noncomputable def scpIteratePiLp {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (x₀ : PiLp p (fun _ : Fin N ↦ ℝ)) {ρ : ℕ → ℝ}
    (hρ : ∀ r, 0 ≤ ρ r) : ℕ → PiLp p (fun _ : Fin N ↦ ℝ)
  | 0 => x₀
  | r + 1 =>
    let xCurr := scpIteratePiLp P K hp x₀ hρ r
    let xHat := (exists_isMinOn_scpLinearModel P K hp xCurr (hρ r)).choose
    scpLineSearchStepPiLp P K p xCurr xHat

/-- Base step `r = 0` of `scpIteratePiLp`. -/
@[simp]
theorem scpIteratePiLp_zero {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (x₀ : PiLp p (fun _ : Fin N ↦ ℝ)) {ρ : ℕ → ℝ}
    (hρ : ∀ r, 0 ≤ ρ r) :
    scpIteratePiLp P K hp x₀ hρ 0 = x₀ :=
  rfl

/-- Inductive step `r + 1` of `scpIteratePiLp`. -/
theorem scpIteratePiLp_succ {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (x₀ : PiLp p (fun _ : Fin N ↦ ℝ)) {ρ : ℕ → ℝ}
    (hρ : ∀ r, 0 ≤ ρ r) (r : ℕ) :
    scpIteratePiLp P K hp x₀ hρ (r + 1) =
      let xCurr := scpIteratePiLp P K hp x₀ hρ r
      let xHat := (exists_isMinOn_scpLinearModel P K hp xCurr (hρ r)).choose
      scpLineSearchStepPiLp P K p xCurr xHat :=
  rfl

/-- Every `L^p` SCP iterate `scpIteratePiLp P K hp x₀ hρ (r + 1)` lies in the trust region around
`scpIteratePiLp P K hp x₀ hρ r`. -/
theorem scpIteratePiLp_mem_scpTrustRegion {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (x₀ : PiLp p (fun _ : Fin N ↦ ℝ)) {ρ : ℕ → ℝ}
    (hρ : ∀ r, 0 ≤ ρ r) (r : ℕ) :
    scpIteratePiLp P K hp x₀ hρ (r + 1) ∈
      scpTrustRegion p (scpIteratePiLp P K hp x₀ hρ r) (ρ r) := by
  rw [scpIteratePiLp_succ, scpLineSearchStepPiLp_def]
  set xCurr := scpIteratePiLp P K hp x₀ hρ r
  set xHat := (exists_isMinOn_scpLinearModel P K hp xCurr (hρ r)).choose
  have hxHat := (exists_isMinOn_scpLinearModel P K hp xCurr (hρ r)).choose_spec.1
  have hspec := (exists_isMinOn_lineSearch_piLp P K p xCurr xHat).choose_spec
  exact convex_comb_mem_scpTrustRegion hp (hρ r) hxHat hspec.1

/-- The subspace cost along `scpIteratePiLp P K hp x₀ hρ` is monotonically nonincreasing
(`Antitone`). -/
theorem antitone_subspaceCost_scpIteratePiLp {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (x₀ : PiLp p (fun _ : Fin N ↦ ℝ)) {ρ : ℕ → ℝ}
    (hρ : ∀ r, 0 ≤ ρ r) :
    Antitone (fun r ↦ subspaceCost P K (scpIteratePiLp P K hp x₀ hρ r)) := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  rw [scpIteratePiLp_succ, scpLineSearchStepPiLp_def]
  set xCurr := scpIteratePiLp P K hp x₀ hρ r
  set xHat := (exists_isMinOn_scpLinearModel P K hp xCurr (hρ r)).choose
  have hmin := (exists_isMinOn_lineSearch_piLp P K p xCurr xHat).choose_spec.2
  have hle := hmin (Set.right_mem_Icc.mpr zero_le_one)
  rw [Set.mem_ofPred_eq] at hle
  dsimp only at hle
  have h1 : subspaceCost P K ((1 : ℝ) • xCurr + (1 - (1 : ℝ)) • xHat) = subspaceCost P K xCurr := by
    congr 1
    ext i
    simp
  exact hle.trans_eq h1

/-- Strict cost decrease at step `r` for `scpIteratePiLp` whenever `0 < ρ r` and the gradient at
`scpIteratePiLp P K hp x₀ hρ r` is nonzero. -/
theorem subspaceCost_scpIteratePiLp_succ_lt {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (x₀ : PiLp p (fun _ : Fin N ↦ ℝ)) {ρ : ℕ → ℝ}
    (hρ : ∀ r, 0 ≤ ρ r) {r : ℕ} (hρr : 0 < ρ r)
    (hgrad : subspaceCostGrad P K (scpIteratePiLp P K hp x₀ hρ r) ≠ 0) :
    subspaceCost P K (scpIteratePiLp P K hp x₀ hρ (r + 1)) <
      subspaceCost P K (scpIteratePiLp P K hp x₀ hρ r) := by
  rw [scpIteratePiLp_succ, scpLineSearchStepPiLp_def]
  set xCurr := scpIteratePiLp P K hp x₀ hρ r
  set xHat := (exists_isMinOn_scpLinearModel P K hp xCurr (hρ r)).choose
  have hmin_tr := (exists_isMinOn_scpLinearModel P K hp xCurr (hρ r)).choose_spec.2
  have hdesc := dotProduct_grad_sub_lt_zero_of_isMinOn P K hp hρr hmin_tr hgrad
  have hmin_ls := (exists_isMinOn_lineSearch_piLp P K p xCurr xHat).choose_spec.2
  exact lineSearch_strict_descent_of_isMinOn_piLp P K p hdesc hmin_ls

/-- Convergence of `r ↦ subspaceCost P K (scpIteratePiLp P K hp x₀ hρ r)` to its infimum as
`r → ∞`. -/
theorem tendsto_subspaceCost_scpIteratePiLp {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (x₀ : PiLp p (fun _ : Fin N ↦ ℝ)) {ρ : ℕ → ℝ}
    (hρ : ∀ r, 0 ≤ ρ r) :
    Filter.Tendsto (fun r ↦ subspaceCost P K (scpIteratePiLp P K hp x₀ hρ r))
      Filter.atTop (nhds (⨅ r, subspaceCost P K (scpIteratePiLp P K hp x₀ hρ r))) :=
  tendsto_atTop_ciInf (antitone_subspaceCost_scpIteratePiLp P K hp x₀ hρ)
    ⟨0, Set.forall_mem_range.mpr fun r ↦ subspaceCost_nonneg P K (scpIteratePiLp P K hp x₀ hρ r)⟩

/-- Existence of a finite limit `L : ℝ` for `r ↦ subspaceCost P K (scpIteratePiLp P K hp x₀ hρ r)`
as `r → ∞`. -/
theorem exists_tendsto_subspaceCost_scpIteratePiLp {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (x₀ : PiLp p (fun _ : Fin N ↦ ℝ)) {ρ : ℕ → ℝ}
    (hρ : ∀ r, 0 ≤ ρ r) :
    ∃ L : ℝ, Filter.Tendsto (fun r ↦ subspaceCost P K (scpIteratePiLp P K hp x₀ hρ r))
      Filter.atTop (nhds L) :=
  ⟨⨅ r, subspaceCost P K (scpIteratePiLp P K hp x₀ hρ r),
    tendsto_subspaceCost_scpIteratePiLp P K hp x₀ hρ⟩

/-- Exact line-search step choosing a minimizer `αStar ∈ [0, 1]` on the segment from `xCurr` to
`xHat` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def scpLineSearchStep {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (xCurr xHat : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  let αStar := (exists_isMinOn_lineSearch_piLp P K 2 xCurr xHat).choose
  αStar • xCurr + (1 - αStar) • xHat

/-- Definitional expansion of `scpLineSearchStep`. -/
theorem scpLineSearchStep_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (xCurr xHat : EuclideanSpace ℝ (Fin N)) :
    scpLineSearchStep P K xCurr xHat =
      let αStar := (exists_isMinOn_lineSearch_piLp P K 2 xCurr xHat).choose
      αStar • xCurr + (1 - αStar) • xHat :=
  rfl

/-- Deterministic Sequential Convex Programming (SCP) iterate sequence on
`EuclideanSpace ℝ (Fin N)` using the closed-form `p = 2` trust-region step. -/
noncomputable def scpIterate {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (ρ : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => x₀
  | r + 1 =>
    let xCurr := scpIterate P K x₀ ρ r
    scpLineSearchStep P K xCurr (euclideanTrustRegionStep P K xCurr (ρ r))

/-- Base step `r = 0` of `scpIterate`. -/
@[simp]
theorem scpIterate_zero {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (ρ : ℕ → ℝ) :
    scpIterate P K x₀ ρ 0 = x₀ :=
  rfl

/-- Inductive step `r + 1` of `scpIterate`. -/
theorem scpIterate_succ {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (ρ : ℕ → ℝ) (r : ℕ) :
    scpIterate P K x₀ ρ (r + 1) =
      scpLineSearchStep P K (scpIterate P K x₀ ρ r)
        (euclideanTrustRegionStep P K (scpIterate P K x₀ ρ r) (ρ r)) :=
  rfl

/-- Every SCP iterate `scpIterate P K x₀ ρ (r + 1)` lies in the trust region around
`scpIterate P K x₀ ρ r` whenever `0 ≤ ρ r`. -/
theorem scpIterate_mem_scpTrustRegion {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin N)) {ρ : ℕ → ℝ} (hρ : ∀ r, 0 ≤ ρ r) (r : ℕ) :
    scpIterate P K x₀ ρ (r + 1) ∈ scpTrustRegion 2 (scpIterate P K x₀ ρ r) (ρ r) := by
  rw [scpIterate_succ, scpLineSearchStep_def]
  set xCurr := scpIterate P K x₀ ρ r
  set xHat := euclideanTrustRegionStep P K xCurr (ρ r)
  have hspec := (exists_isMinOn_lineSearch_piLp P K 2 xCurr xHat).choose_spec
  exact convex_comb_mem_scpTrustRegion (by norm_num) (hρ r)
    (euclideanTrustRegionStep_mem_scpTrustRegion P K xCurr (hρ r)) hspec.1

/-- The subspace cost along `scpIterate P K x₀ ρ` is monotonically nonincreasing (`Antitone`). -/
theorem antitone_subspaceCost_scpIterate {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (ρ : ℕ → ℝ) :
    Antitone (fun r ↦ subspaceCost P K (scpIterate P K x₀ ρ r)) := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  rw [scpIterate_succ, scpLineSearchStep_def]
  set xCurr := scpIterate P K x₀ ρ r
  set xHat := euclideanTrustRegionStep P K xCurr (ρ r)
  have hmin := (exists_isMinOn_lineSearch_piLp P K 2 xCurr xHat).choose_spec.2
  have hle := hmin (Set.right_mem_Icc.mpr zero_le_one)
  rw [Set.mem_ofPred_eq] at hle
  dsimp only at hle
  have h1 : subspaceCost P K ((1 : ℝ) • xCurr + (1 - (1 : ℝ)) • xHat) = subspaceCost P K xCurr := by
    congr 1
    ext i
    simp
  exact hle.trans_eq h1

/-- Strict cost decrease at step `r` whenever `0 < ρ r` and the gradient at `scpIterate P K x₀ ρ r`
is nonzero. -/
theorem subspaceCost_scpIterate_succ_lt {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin N)) {ρ : ℕ → ℝ} {r : ℕ} (hρ : 0 < ρ r)
    (hgrad : subspaceCostGrad P K (scpIterate P K x₀ ρ r) ≠ 0) :
    subspaceCost P K (scpIterate P K x₀ ρ (r + 1)) <
      subspaceCost P K (scpIterate P K x₀ ρ r) := by
  rw [scpIterate_succ, scpLineSearchStep_def]
  set xCurr := scpIterate P K x₀ ρ r
  set xHat := euclideanTrustRegionStep P K xCurr (ρ r)
  have hmin_tr := isMinOn_scpLinearModel_euclideanTrustRegionStep P K xCurr (ρ r)
  have hdesc := dotProduct_grad_sub_lt_zero_of_isMinOn P K (by norm_num) hρ hmin_tr hgrad
  have hmin_ls := (exists_isMinOn_lineSearch_piLp P K 2 xCurr xHat).choose_spec.2
  exact lineSearch_strict_descent_of_isMinOn_piLp P K 2 hdesc hmin_ls

/-- Convergence of the subspace cost sequence `r ↦ subspaceCost P K (scpIterate P K x₀ ρ r)` to its
infimum as `r → ∞`. -/
theorem tendsto_subspaceCost_scpIterate {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (ρ : ℕ → ℝ) :
    Filter.Tendsto (fun r ↦ subspaceCost P K (scpIterate P K x₀ ρ r))
      Filter.atTop (nhds (⨅ r, subspaceCost P K (scpIterate P K x₀ ρ r))) :=
  tendsto_atTop_ciInf (antitone_subspaceCost_scpIterate P K x₀ ρ)
    ⟨0, Set.forall_mem_range.mpr fun r ↦ subspaceCost_nonneg P K (scpIterate P K x₀ ρ r)⟩

/-- Existence of a finite limit `L : ℝ` for `r ↦ subspaceCost P K (scpIterate P K x₀ ρ r)` as
`r → ∞`. -/
theorem exists_tendsto_subspaceCost_scpIterate {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (ρ : ℕ → ℝ) :
    ∃ L : ℝ, Filter.Tendsto (fun r ↦ subspaceCost P K (scpIterate P K x₀ ρ r))
      Filter.atTop (nhds L) :=
  ⟨⨅ r, subspaceCost P K (scpIterate P K x₀ ρ r), tendsto_subspaceCost_scpIterate P K x₀ ρ⟩

private lemma continuous_subspaceCostGrad_apply {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (i : Fin N) : Continuous (fun x : Fin N → ℝ ↦ subspaceCostGrad P K x i) := by
  simp_rw [subspaceCostGrad_def, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vandermondeMat_apply, Matrix.polyDerivMatrix_apply]
  refine continuous_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
    (continuous_finsetSum (Finset.univ : Finset (Fin K)) fun r _ ↦
      (continuous_finsetSum (Finset.univ : Finset (Fin N)) fun m _ ↦
        continuous_const.mul ((continuous_apply m).pow (r : ℕ))).mul
      continuous_const).mul
    ((continuous_apply i).pow (k : ℕ))

/-- Whenever `subspaceCostGrad P K xCurr ≠ 0`, there exists a trust-region radius `0 < ρ` for
which the segment objective `α ↦ subspaceCost P K (α • xCurr + (1 - α) • xHat)` toward
`xHat = euclideanTrustRegionStep P K xCurr ρ` is strictly increasing on `[0, 1]`, and hence attains
no minimum on the open interval `Set.Ioo (0 : ℝ) 1`. -/
theorem not_exists_isMinOn_open_interval_of_grad_ne_zero {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ) (xCurr : EuclideanSpace ℝ (Fin N))
    (hgrad : subspaceCostGrad P K xCurr ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧
      let xHat := euclideanTrustRegionStep P K xCurr ρ
      ¬ ∃ αStar ∈ Set.Ioo (0 : ℝ) 1,
        IsMinOn
          (fun α : ℝ ↦ subspaceCost P K (α • xCurr + (1 - α) • xHat))
          (Set.Ioo (0 : ℝ) 1) αStar := by
  let g : Fin N → ℝ := subspaceCostGrad P K xCurr
  let gVec : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm g
  have hg0 : gVec ≠ 0 := fun h ↦
    hgrad ((EuclideanSpace.equiv (Fin N) ℝ).symm.injective (by simpa [gVec] using h))
  have hgnorm : 0 < ‖gVec‖ := norm_pos_iff.mpr hg0
  have hgg : 0 < dotProduct g g := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hgrad
    exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (g i)) (Finset.mem_univ i₀))
  let ψ : ℝ → ℝ := fun s ↦ dotProduct (subspaceCostGrad P K (xCurr - s • gVec)) g
  have hpath :
      Continuous (fun s : ℝ ↦ ((xCurr - s • gVec : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ)) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_const.sub (continuous_id.smul continuous_const))
  have hψ_cont : Continuous ψ :=
    continuous_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦
      ((continuous_subspaceCostGrad_apply P K i).comp hpath).mul continuous_const
  have hψ0 : ψ 0 = dotProduct g g := by
    simp [ψ, g]
  have hev : ∀ᶠ s : ℝ in nhds (0 : ℝ), 0 < ψ s :=
    hψ_cont.continuousAt.eventually (Ioi_mem_nhds (hψ0.symm ▸ hgg))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hev
  let s₀ : ℝ := δ / 2
  have hs₀ : 0 < s₀ := half_pos hδpos
  let ρ : ℝ := (s₀ * ‖gVec‖) ^ 2
  have hρ : 0 < ρ := sq_pos_of_pos (mul_pos hs₀ hgnorm)
  refine ⟨ρ, hρ, ?_⟩
  intro xHat
  have hxHat : xHat = xCurr - s₀ • gVec := by
    dsimp [xHat]
    rw [euclideanTrustRegionStep_def]
    split_ifs with h0
    · exact False.elim (hgrad h0)
    change xCurr - (Real.sqrt ρ / ‖gVec‖) • gVec = xCurr - s₀ • gVec
    rw [Real.sqrt_sq (mul_pos hs₀ hgnorm).le, mul_div_cancel_right₀ s₀ hgnorm.ne']
  let φ : ℝ → ℝ := fun α ↦ subspaceCost P K (α • xCurr + (1 - α) • xHat)
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun α ↦ xCurr - ((1 - α) * s₀) • gVec
  have hφ_eq : ∀ α : ℝ, φ α = subspaceCost P K (γ α) := by
    intro α
    dsimp [φ]
    congr 1
    ext i
    simp only [γ, hxHat, Pi.add_apply, Pi.smul_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hφ_deriv : ∀ α : ℝ, HasDerivAt φ (s₀ * ψ ((1 - α) * s₀)) α := by
    intro α
    have hcoeff : HasDerivAt (fun t : ℝ ↦ (1 - t) * s₀) (-s₀) α := by
      simpa using ((hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α)).mul_const s₀
    have hγ : HasDerivAt γ (s₀ • gVec) α := by
      have h1 := (hasDerivAt_const α xCurr).sub (hcoeff.smul_const gVec)
      have hvec : (0 : EuclideanSpace ℝ (Fin N)) - (-s₀) • gVec = s₀ • gVec := by
        rw [zero_sub, neg_smul, neg_neg]
      rwa [hvec] at h1
    have hcomp := HasFDerivAt.comp_hasDerivAt α (hasFDerivAt_subspaceCost P K (γ α)) hγ
    have hval :
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          ((EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K (γ α)))) (s₀ • gVec) =
        s₀ * ψ ((1 - α) * s₀) := by
      simp only [InnerProductSpace.toDual_apply_apply, ψ, gVec, γ, dotProduct, PiLp.inner_apply,
        PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (s₀ * g i) * subspaceCostGrad P K (γ α) i =
        s₀ * (subspaceCostGrad P K (γ α) i * g i)
      ring
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall hφ_eq)
  have hmono : StrictMonoOn φ (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) 1)
      (continuous_subspaceCost_lineSearch P K xCurr xHat).continuousOn
      (fun α _ ↦ (hφ_deriv α).hasDerivWithinAt) (fun α hα ↦ ?_)
    rw [interior_Icc] at hα
    have hball : (1 - α) * s₀ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (mul_pos (sub_pos.mpr hα.2) hs₀)]
      have hlt1 : (1 - α) * s₀ < 1 * s₀ := mul_lt_mul_of_pos_right (by linarith [hα.1]) hs₀
      dsimp [s₀] at hlt1 ⊢
      linarith
    exact mul_pos hs₀ (hδ hball)
  rintro ⟨α, ⟨hα0, hα1⟩, hmin⟩
  have hα' : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hα0, by linarith⟩
  have hlt := hmono (Set.Ioo_subset_Icc_self hα') (Set.Ioo_subset_Icc_self ⟨hα0, hα1⟩) (by linarith)
  have hle := hmin hα'
  rw [Set.mem_ofPred_eq] at hle
  linarith

/-- Non-convex `N = 5, K = 3, L = 3` economy-SVD instance where the exact line-search objective
`α ↦ subspaceCost (orthoCompProj U) 3 (α • xCurr + (1 - α) • xHat)` along the segment from
`xCurr = ![0, 0, 0, 0, 1]` to `xHat = euclideanTrustRegionStep (orthoCompProj U) 3 xCurr ρ` is
strictly monotone on `[0, 1]` for sufficiently small `0 < ρ`, attaining its minimum at the
endpoint `α = 0` and having no minimizer on the open interval `Set.Ioo (0 : ℝ) 1`. -/
theorem errata_open_interval_lineSearch_unattained :
    let xTrue : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let W : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Y : Matrix (Fin 5) (Fin 3) ℝ := Matrix.vandermondeMat xTrue 3 * W
    let xCurr : EuclideanSpace ℝ (Fin 5) := (EuclideanSpace.equiv (Fin 5) ℝ).symm ![0, 0, 0, 0, 1]
    ∃ (U : Matrix (Fin 5) (Fin 3) ℝ) (σ : Fin 3 → ℝ) (Z : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ),
      U.IsOrthonormalCols ∧
      Z.IsOrthonormalCols ∧
      (∀ k, 0 < σ k) ∧
      Y = U * Matrix.diagonal σ * Zᵀ ∧
      0 < ρ ∧
      let xHat := euclideanTrustRegionStep (orthoCompProj U) 3 xCurr ρ
      ¬ ∃ αStar ∈ Set.Ioo (0 : ℝ) 1,
        IsMinOn
          (fun α : ℝ ↦
            subspaceCost (orthoCompProj U) 3 (α • xCurr + (1 - α) • xHat))
          (Set.Ioo (0 : ℝ) 1) αStar := by
  intro xTrue W Y xCurr
  have hxTrue : Function.Injective xTrue := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [xTrue]
  have hW : W.rank = 3 := by
    dsimp [W]
    rw [Matrix.rank_one, Fintype.card_fin]
  have hV_rk : (Matrix.vandermondeMat xTrue 3).rank = Fintype.card (Fin 3) :=
    (Matrix.rank_vandermondeMat_of_injective hxTrue (by norm_num)).trans (Fintype.card_fin 3).symm
  have hY_rk : Y.rank = 3 := by
    dsimp [Y]
    rw [Matrix.rank_mul_eq_right_of_rank_eq_card _ _ hV_rk, hW]
  obtain ⟨U, σ, Z, hU, hZ, hσ, hY⟩ :=
    exists_economySVD_of_fullRank Y (by norm_num) (by norm_num) hY_rk
  have hgrad : subspaceCostGrad (orthoCompProj U) 3 xCurr ≠ 0 := by
    intro h0
    have h4 : subspaceCostGrad (orthoCompProj U) 3 xCurr 4 = 0 := congr_fun h0 4
    rw [subspaceCostGrad_of_isOrthoProj (transpose_orthoCompProj U) (orthoCompProj_mul_self U)]
      at h4
    change Matrix.diag
        (orthoCompProj U * Matrix.vandermondeMat (![0, 0, 0, 0, 1] : Fin 5 → ℝ) 3 *
          (Matrix.polyDerivMatrix ℝ 3)ᵀ *
          (Matrix.vandermondeMat (![0, 0, 0, 0, 1] : Fin 5 → ℝ) 3)ᵀ) 4 = 0 at h4
    have h4_eq :
        Matrix.diag
          (orthoCompProj U * Matrix.vandermondeMat (![0, 0, 0, 0, 1] : Fin 5 → ℝ) 3 *
            (Matrix.polyDerivMatrix ℝ 3)ᵀ *
            (Matrix.vandermondeMat (![0, 0, 0, 0, 1] : Fin 5 → ℝ) 3)ᵀ) 4 =
        3 * orthoCompProj U 4 4 := by
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.vandermondeMat_apply, Matrix.polyDerivMatrix_apply, Fin.sum_univ_five,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four]
      norm_num
      ring
    rw [h4_eq] at h4
    have hP44 : orthoCompProj U 4 4 = 0 := by linarith
    have hsymm : ∀ m : Fin 5, orthoCompProj U m 4 = orthoCompProj U 4 m := fun m ↦ by
      have ht := congrFun (congrFun (transpose_orthoCompProj U) 4) m
      simpa only [Matrix.transpose_apply] using ht
    have hsq_sum : ∑ m : Fin 5, (orthoCompProj U 4 m) ^ 2 = 0 := by
      have hself : (orthoCompProj U * orthoCompProj U) 4 4 = 0 := by
        rwa [orthoCompProj_mul_self U]
      simp only [Matrix.mul_apply] at hself
      simp_rw [hsymm, ← sq] at hself
      exact hself
    have hcol4 : ∀ m : Fin 5, orthoCompProj U m 4 = 0 := by
      intro m
      have h4m : orthoCompProj U 4 m = 0 :=
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ sq_nonneg _)).mp
          hsq_sum m (Finset.mem_univ m))
      exact (hsymm m).trans h4m
    obtain ⟨_, _, C, _, hUC⟩ := orthoCompProj_mul_eq_zero_of_economySVD hZ hσ hY rfl hW
    let c : Fin 3 → ℝ := fun j ↦ ∑ k : Fin 3, C j k * U 4 k
    have hpoly : ∀ m : Fin 5,
        c 0 + c 1 * xTrue m + c 2 * xTrue m ^ 2 = if m = 4 then (1 : ℝ) else 0 := by
      intro m
      have hm := hcol4 m
      rw [orthoCompProj_of_isOrthonormalCols hU, Matrix.sub_apply, Matrix.one_apply,
        Matrix.mul_apply] at hm
      have hsum_eq : ∑ k : Fin 3, U m k * Uᵀ k 4 =
          c 0 + c 1 * xTrue m + c 2 * xTrue m ^ 2 := by
        have hUrow : ∀ k : Fin 3,
            U m k = ∑ j : Fin 3, (Matrix.vandermondeMat xTrue 3) m j * C j k :=
          fun k ↦ by rw [hUC, Matrix.mul_apply]
        simp only [Matrix.transpose_apply, Fin.sum_univ_three, hUrow, Matrix.vandermondeMat_apply,
          c]
        norm_num
        ring
      linarith
    have hp0 := hpoly 0
    have hp1 := hpoly 1
    have hp2 := hpoly 2
    have hp3 := hpoly 3
    have hp4 := hpoly 4
    simp only [xTrue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four] at hp0 hp1 hp2 hp3 hp4
    norm_num at hp0 hp1 hp2 hp3 hp4
    linarith
  obtain ⟨ρ, hρ, hno⟩ :=
    not_exists_isMinOn_open_interval_of_grad_ne_zero (orthoCompProj U) 3 xCurr hgrad
  exact ⟨U, σ, Z, ρ, hU, hZ, hσ, hY, hρ, hno⟩

end LineSearchAndConvergence

end Papers.arxiv_2210_11874
