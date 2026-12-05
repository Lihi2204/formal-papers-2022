module

/-
Source paper attribution (adapted work):
Title: On the Stability of Krasnosel'skii-Mann Iterations
Authors: Hui Ouyang
Source: arXiv:2203.04527v2 (manuscript date 2022-03-25), https://arxiv.org/abs/2203.04527v2
Copyright: Copyright (c) 2022 Hui Ouyang (retained by the author under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided "as is" without warranties of any kind (Section 5 of CC BY 4.0).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original author is implied.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import PaperLib.Optimization.QuasiFejer.Averaged
public import PaperLib.Optimization.QuasiFejer.MetricSubregularity
public import PaperLib.Optimization.QuasiFejer.QuasiFejer

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Auxiliary Results for Stability of Krasnosel'skiĭ–Mann Iterations

Formalization of Section 2 of *On the Stability of Krasnosel'skiĭ–Mann Iterations* by Hui Ouyang
(`arXiv:2203.04527v2`, manuscript date March 25, 2022), built on canonical Hilbert-space types,
`Optimization.IsQuasiNonexpansiveOn`, `Optimization.IsFirmlyNonexpansiveOn`,
`Optimization.IsAveragedOn`, `MonotoneOperator.IsMaximalMonotone`, `MonotoneOperator.resolvent`,
and `VariationalAnalysis.IsMetricallySubregularAt`.

## Main declarations

- `Papers.arxiv_2203_04527.robbins_siegmund_ineq`: scalar quasi-Fejér sequence convergence and
  dissipation summability.
- `Papers.arxiv_2203_04527.quasinonexpansiveOn_isClosed_and_convex_fixedPointsOn`: closedness and
  convexity of `fixedPointsOn D T` for quasi-nonexpansive operators on closed convex subsets `D`.
- `Papers.arxiv_2203_04527.isAveragedOn_iff_nonexpansive_and_exists`,
  `Papers.arxiv_2203_04527.isFirmlyNonexpansiveOn_iff_isAveragedOn_half`,
  `Papers.arxiv_2203_04527.isAveragedOn_krasnoselskiiAvg_iff`: averaged and firmly nonexpansive
  equivalences on subsets.
- `Papers.arxiv_2203_04527.averaged_exists_nonexpansive`,
  `Papers.arxiv_2203_04527.averaged_step_norm_sq_le`,
  `Papers.arxiv_2203_04527.averaged_step_norm_le_and_residual`: averaged operator decomposition and
  one-step Krasnosel'skiĭ–Mann norm estimates.
- `Papers.arxiv_2203_04527.isMaximalMonotone_iff_firmlyNonexpansiveOn_resolvent`,
  `Papers.arxiv_2203_04527.setResolvent_fixedPt_eq_zeroSet`,
  `Papers.arxiv_2203_04527.fixedPoints_resolvent_eq_zeroSet`,
  `Papers.arxiv_2203_04527.resolvent_step_norm_sq_le`,
  `Papers.arxiv_2203_04527.isMaximalMonotone_isClosed_and_convex_zeroSet`,
  `Papers.arxiv_2203_04527.sub_resolvent_mem_graph`,
  `Papers.arxiv_2203_04527.resolvent_comp_id_eq`,
  `Papers.arxiv_2203_04527.norm_resolvent_sub_sq_add_le`,
  `Papers.arxiv_2203_04527.weakSeqClusterSet_subset_zeroSet_of_tendsto_yosida`.
- `Papers.arxiv_2203_04527.averaged_metricSubreg_descent`,
  `Papers.arxiv_2203_04527.averaged_metricSubreg_contraction_of_radicand_nonneg`,
  `Papers.arxiv_2203_04527.averaged_metricSubreg_contraction`,
  `Papers.arxiv_2203_04527.metricallySubregular_resolvent_of_op`,
  `Papers.arxiv_2203_04527.metricallySubregular_op_of_resolvent`,
  `Papers.arxiv_2203_04527.isMetricallySubregularAt_iff_resolvent`.

## Source correspondence

Anchored to `main.tex` (`\label{sec:AuxiliaryResults}`):
- `\label{fact:alphakINEQ}`: `Papers.arxiv_2203_04527.robbins_siegmund_ineq`.
- `\label{definition:Nonexpansive}`: modeled by `Optimization.IsQuasiNonexpansiveOn`,
  `IsNonexpansiveOn`, `Optimization.IsFirmlyNonexpansiveOn`.
- `\label{fact:quasinonexCC}`:
  `Papers.arxiv_2203_04527.quasinonexpansiveOn_isClosed_and_convex_fixedPointsOn`.
- `\label{definition:averaged}`: `Papers.arxiv_2203_04527.isAveragedOn_iff_nonexpansive_and_exists`.
- `\label{fact:firmlynonexpansiveaveraged}`:
  `Papers.arxiv_2203_04527.isFirmlyNonexpansiveOn_iff_isAveragedOn_half`.
- `\label{fact:Averagedlambdaalpha}`: `Papers.arxiv_2203_04527.isAveragedOn_krasnoselskiiAvg_iff`.
- `\label{lemma:yxzx}`: `Papers.arxiv_2203_04527.averaged_exists_nonexpansive`,
  `Papers.arxiv_2203_04527.averaged_step_norm_sq_le`,
  `Papers.arxiv_2203_04527.averaged_step_norm_le_and_residual`.
- `\label{definition:maximallymonotone}`: modeled by `MonotoneOperator.IsSetMonotone`,
  `MonotoneOperator.IsMaximalMonotone`.
- `\label{defn:ResolventApproxi}`: modeled by `MonotoneOperator.setResolvent`,
  `MonotoneOperator.resolvent`.
- `\label{fact:cAMaximallymonotone}`:
  `Papers.arxiv_2203_04527.isMaximalMonotone_iff_firmlyNonexpansiveOn_resolvent`.
- `\label{fact:FixJcAzerA}`: `Papers.arxiv_2203_04527.setResolvent_fixedPt_eq_zeroSet`,
  `Papers.arxiv_2203_04527.fixedPoints_resolvent_eq_zeroSet`.
- `\label{lemma:resolvents:yxzx}`: `Papers.arxiv_2203_04527.resolvent_step_norm_sq_le`.
- `\label{fact:MaximallyMonotoneCC}`:
  `Papers.arxiv_2203_04527.isMaximalMonotone_isClosed_and_convex_zeroSet`.
- `\label{corollary:JcA}`: `Papers.arxiv_2203_04527.sub_resolvent_mem_graph`,
  `Papers.arxiv_2203_04527.resolvent_comp_id_eq`.
- `\label{lemma:JGammaAFix}`: `Papers.arxiv_2203_04527.norm_resolvent_sub_sq_add_le`.
- `\label{lemma:ykweakcluster}`:
  `Papers.arxiv_2203_04527.weakSeqClusterSet_subset_zeroSet_of_tendsto_yosida`.
- `\label{definition:metricsubregularity:subregular}`: modeled by
  `VariationalAnalysis.IsMetricallySubregularWithAt`,
  `VariationalAnalysis.IsMetricallySubregularAt`, `VariationalAnalysis.subregModulus`.
- `\label{proposition:TFMetricSubreg}`: `Papers.arxiv_2203_04527.averaged_metricSubreg_descent`,
  `Papers.arxiv_2203_04527.averaged_metricSubreg_contraction_of_radicand_nonneg`,
  `Papers.arxiv_2203_04527.averaged_metricSubreg_contraction` (repaired with non-containment guard).
- `\label{lemma:metricallysubregularEQ}`:
  `Papers.arxiv_2203_04527.metricallySubregular_resolvent_of_op`,
  `Papers.arxiv_2203_04527.metricallySubregular_op_of_resolvent`,
  `Papers.arxiv_2203_04527.isMetricallySubregularAt_iff_resolvent`.

## Formalization notes

Part (ii)(a) of `\label{proposition:TFMetricSubreg}` omits the non-containment condition
`¬ (Metric.closedBall xBar δ ⊆ Function.fixedPoints T)`, under which `1 - λ(1 - λα)/(α κ²)` can
be strictly negative; see `README.md#formalization-notes` and
`Papers/arxiv_2203_04527/ErrataCounterexamples.lean`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2203_04527

/-! ### Scalar Quasi-Fejér Inequality -/

/-- Convergence of scalar sequences satisfying `α (k + 1) ≤ (1 + γ k) * α k - β k + ε k` with
nonnegative summable `γ` and `ε`. -/
theorem robbins_siegmund_ineq {α β γ ε : ℕ → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k) (hγ : ∀ k, 0 ≤ γ k) (hε : ∀ k, 0 ≤ ε k)
    (hγ_sum : Summable γ) (hε_sum : Summable ε)
    (hrec : ∀ k, α (k + 1) ≤ (1 + γ k) * α k - β k + ε k) :
    (∃ l ≥ 0, Tendsto α atTop (𝓝 l)) ∧ Summable β := by
  have hrs := robbins_siegmund_deterministic hα hγ hβ hε hrec hγ_sum hε_sum
  exact ⟨hrs.2.2.2, hrs.2.1⟩

/-! ### Nonexpansive, Firmly Nonexpansive, and Averaged Operators -/

section NonexpansiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closedness and convexity of `fixedPointsOn D T` when `D` is closed convex and `T` is
quasi-nonexpansive on `D`. -/
theorem quasinonexpansiveOn_isClosed_and_convex_fixedPointsOn {D : Set H}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {T : H → H}
    (hT : Optimization.IsQuasiNonexpansiveOn D T) :
    IsClosed (fixedPointsOn D T) ∧ Convex ℝ (fixedPointsOn D T) :=
  ⟨hT.isClosed_fixedPointsOn hD_closed, hT.convex_fixedPointsOn hD_conv⟩

/-- Equivalent formulation of `Optimization.IsAveragedOn` explicitly including nonexpansiveness of
`T` on `D`. -/
theorem isAveragedOn_iff_nonexpansive_and_exists {α : ℝ} {D : Set H} {T : H → H} :
    Optimization.IsAveragedOn α D T ↔
      α ∈ Set.Ioc (0 : ℝ) 1 ∧ IsNonexpansiveOn D T ∧
        ∃ R : H → H, IsNonexpansiveOn D R ∧ ∀ ⦃x⦄, x ∈ D → T x = (1 - α) • x + α • R x :=
  ⟨fun h ↦ ⟨h.1, h.isNonexpansiveOn, h.2⟩, fun ⟨hα, _, hR⟩ ↦ ⟨hα, hR⟩⟩

/-- Firm nonexpansiveness on a subset `D` is equivalent to `(1 / 2)`-averagedness on `D`. -/
theorem isFirmlyNonexpansiveOn_iff_isAveragedOn_half {D : Set H} {T : H → H} :
    Optimization.IsFirmlyNonexpansiveOn D T ↔ Optimization.IsAveragedOn (1 / 2 : ℝ) D T :=
  Optimization.isFirmlyNonexpansiveOn_iff_isAveragedOn_half

/-- Relaxation equivalence: for `α ∈ (0, 1]` and `lam ∈ (0, 1 / α]`, `T` is `α`-averaged on `D`
iff `(1 - lam) • Id + lam • T` is `(lam * α)`-averaged on `D`. -/
theorem isAveragedOn_krasnoselskiiAvg_iff {D : Set H} {T : H → H}
    {α lam : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / α)) :
    Optimization.IsAveragedOn α D T ↔
      Optimization.IsAveragedOn (lam * α) D (krasnoselskiiAvg lam T) :=
  Optimization.isAveragedOn_krasnoselskiiAvg_iff hα hlam D T

/-- Averaged operator decomposition: an `α`-averaged map `T : H → H` admits a `1`-Lipschitz
map `R` with the same fixed points, `T u - u = α • (R u - u)`, and
`krasnoselskiiAvg lam T x = (1 - α * lam) • x + (α * lam) • R x`. -/
theorem averaged_exists_nonexpansive {α : ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) (x : H) (lam : ℝ) :
    ∃ R : H → H, LipschitzWith 1 R ∧ Function.fixedPoints T = Function.fixedPoints R ∧
      (∀ u : H, T u - u = α • (R u - u)) ∧
      krasnoselskiiAvg lam T x = (1 - α * lam) • x + (α * lam) • R x := by
  obtain ⟨R, hR, hfix, hsub, havg⟩ := hT.exists_lipschitzWith_one
  refine ⟨R, hR, hfix, hsub, ?_⟩
  rw [havg lam x, krasnoselskiiAvg_apply]

/-- One-step squared norm inequalities for `y_x = krasnoselskiiAvg lam T x` and
`z_x = y_x + η • e` when `T` is `α`-averaged and `xBar ∈ Function.fixedPoints T`. -/
theorem averaged_step_norm_sq_le {α : ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) (x e : H) {lam η : ℝ}
    (hlam : 0 ≤ lam) (hη : 0 ≤ η) {xBar : H} (hxBar : xBar ∈ Function.fixedPoints T) :
    ‖krasnoselskiiAvg lam T x - xBar‖ ^ 2 ≤
        ‖x - xBar‖ ^ 2 - lam * (1 / α - lam) * ‖x - T x‖ ^ 2 ∧
      ‖krasnoselskiiAvg lam T x + η • e - xBar‖ ^ 2 ≤
        ‖x - xBar‖ ^ 2 - lam * (1 / α - lam) * ‖x - T x‖ ^ 2 +
          η * ‖e‖ * (2 * ‖krasnoselskiiAvg lam T x - xBar‖ + η * ‖e‖) := by
  have hy := hT.norm_krasnoselskiiAvg_sub_sq_le hlam x hxBar
  refine ⟨hy, ?_⟩
  set yx := krasnoselskiiAvg lam T x
  have hadd : ‖yx + η • e - xBar‖ ^ 2 ≤
      ‖yx - xBar‖ ^ 2 + η * ‖e‖ * (2 * ‖yx - xBar‖ + η * ‖e‖) := by
    rw [show yx + η • e - xBar = (yx - xBar) + η • e by abel, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg hη, real_inner_smul_right]
    have hcs : ⟪yx - xBar, e⟫_ℝ ≤ ‖yx - xBar‖ * ‖e‖ := real_inner_le_norm _ _
    nlinarith [mul_le_mul_of_nonneg_left hcs hη]
  linarith

/-- For `lam ∈ [0, 1 / α]`, contractivity of `krasnoselskiiAvg lam T x` and
`krasnoselskiiAvg lam T x + η • e` toward fixed points and non-increase of the fixed-point residual
norm. -/
theorem averaged_step_norm_le_and_residual {α : ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) (x e : H) {lam η : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) (1 / α)) (hη : 0 ≤ η)
    {xBar : H} (hxBar : xBar ∈ Function.fixedPoints T) :
    ‖krasnoselskiiAvg lam T x - xBar‖ ≤ ‖x - xBar‖ ∧
      ‖krasnoselskiiAvg lam T x + η • e - xBar‖ ≤
        ‖krasnoselskiiAvg lam T x - xBar‖ + η * ‖e‖ ∧
      ‖krasnoselskiiAvg lam T x - xBar‖ + η * ‖e‖ ≤ ‖x - xBar‖ + η * ‖e‖ ∧
      ‖T (krasnoselskiiAvg lam T x) - krasnoselskiiAvg lam T x‖ ≤ ‖T x - x‖ := by
  have h1 := hT.norm_krasnoselskiiAvg_sub_le hlam.1 hlam.2 x hxBar
  have h2 : ‖krasnoselskiiAvg lam T x + η • e - xBar‖ ≤
      ‖krasnoselskiiAvg lam T x - xBar‖ + η * ‖e‖ := by
    calc ‖krasnoselskiiAvg lam T x + η • e - xBar‖
        = ‖(krasnoselskiiAvg lam T x - xBar) + η • e‖ := by abel_nf
      _ ≤ ‖krasnoselskiiAvg lam T x - xBar‖ + ‖η • e‖ := norm_add_le _ _
      _ = ‖krasnoselskiiAvg lam T x - xBar‖ + η * ‖e‖ := by rw [norm_smul_of_nonneg hη]
  have h3 : ‖krasnoselskiiAvg lam T x - xBar‖ + η * ‖e‖ ≤ ‖x - xBar‖ + η * ‖e‖ :=
    add_le_add h1 le_rfl
  have h4 := hT.norm_sub_krasnoselskiiAvg_le hlam.1 hlam.2 x
  exact ⟨h1, h2, h3, h4⟩

end NonexpansiveOperators

/-! ### Resolvents of Maximally Monotone Operators -/

section MaximallyMonotoneOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Characterization of maximal monotonicity via full-domain firm nonexpansiveness of the
unit-step resolvent `J_A = (Id + A)⁻¹`. -/
theorem isMaximalMonotone_iff_firmlyNonexpansiveOn_resolvent {A : H → Set H} {T : H → H}
    (hT : ∀ y ∈ MonotoneOperator.operatorRange
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun id) A),
      MonotoneOperator.setResolvent A 1 y = {T y}) :
    MonotoneOperator.IsMaximalMonotone A ↔
      Optimization.IsFirmlyNonexpansiveOn
        (MonotoneOperator.operatorRange
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun id) A)) T ∧
        MonotoneOperator.operatorRange
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun id) A) = Set.univ := by
  let D := MonotoneOperator.operatorRange
    (MonotoneOperator.opAdd (MonotoneOperator.ofFun id) A)
  constructor
  · intro hA
    have hD : D = Set.univ := by
      ext y
      simp only [D, MonotoneOperator.mem_operatorRange_iff, MonotoneOperator.mem_opAdd_iff,
        MonotoneOperator.mem_ofFun_iff, id_eq, Set.mem_univ, iff_true]
      obtain ⟨x, hx⟩ := hA.surjective_id_add y
      exact ⟨x, x, rfl, y - x, hx, add_sub_cancel x y⟩
    have hTeq : ∀ y : H, T y = MonotoneOperator.resolvent A 1 y := fun y ↦ by
      have hyD : y ∈ D := hD.symm ▸ Set.mem_univ y
      have h1 := hT y hyD
      have h2 := hA.setResolvent_eq_singleton_resolvent zero_lt_one y
      have heq : ({T y} : Set H) = {MonotoneOperator.resolvent A 1 y} := h1.symm.trans h2
      exact Set.singleton_eq_singleton_iff.mp heq
    have hfne : Optimization.IsFirmlyNonexpansiveOn D T := by
      rw [hD, Optimization.isFirmlyNonexpansiveOn_univ_iff]
      have hfun : T = MonotoneOperator.resolvent A 1 := funext hTeq
      rw [hfun]
      exact hA.isFirmlyNonexpansive_resolvent zero_lt_one
    exact ⟨hfne, hD⟩
  · rintro ⟨hfne, hD⟩
    rw [hD, Optimization.isFirmlyNonexpansiveOn_univ_iff,
      isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff] at hfne
    have hset : ∀ y : H, T y ∈ MonotoneOperator.setResolvent A 1 y := fun y ↦ by
      have hyD : y ∈ MonotoneOperator.operatorRange
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun id) A) := by
        rw [hD]; exact Set.mem_univ y
      rw [hT y hyD]
      exact Set.mem_singleton (T y)
    have hmono : MonotoneOperator.IsSetMonotone A := by
      intro x y u v hu hv
      have hx : x = T (x + u) := by
        have hmem : x ∈ MonotoneOperator.setResolvent A 1 (x + u) := by
          rw [MonotoneOperator.mem_setResolvent_one_iff, add_sub_cancel_left]; exact hu
        rw [hT (x + u) (by rw [hD]; exact Set.mem_univ _), Set.mem_singleton_iff] at hmem
        exact hmem
      have hy : y = T (y + v) := by
        have hmem : y ∈ MonotoneOperator.setResolvent A 1 (y + v) := by
          rw [MonotoneOperator.mem_setResolvent_one_iff, add_sub_cancel_left]; exact hv
        rw [hT (y + v) (by rw [hD]; exact Set.mem_univ _), Set.mem_singleton_iff] at hmem
        exact hmem
      have hcoc := hfne (x + u) (y + v)
      rw [one_mul, ← hx, ← hy] at hcoc
      rw [show (x + u) - (y + v) = (x - y) + (u - v) by abel, inner_add_right,
        real_inner_self_eq_norm_sq] at hcoc
      linarith
    refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
    have hy := hset y
    rw [MonotoneOperator.mem_setResolvent_one_iff] at hy
    exact ⟨T y, hy⟩

/-- Single-valued fixed points of `resolvent A γ` coincide with `zeroSet A` for maximally
monotone `A` and `γ > 0`. -/
theorem fixedPoints_resolvent_eq_zeroSet {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) :
    Function.fixedPoints (MonotoneOperator.resolvent A γ) = MonotoneOperator.zeroSet A :=
  hA.fixedPoints_resolvent hγ

/-- One-step squared-norm estimates for `y_x = (1 - lam) x + lam J_{γ A} x` and
`z_x = y_x + η e`. -/
theorem resolvent_step_norm_sq_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (x e : H) {γ lam η : ℝ}
    (hγ : 0 < γ) (hlam : 0 ≤ lam) (hη : 0 ≤ η) {xBar : H}
    (hxBar : xBar ∈ MonotoneOperator.zeroSet A) :
    ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - xBar‖ ^ 2 ≤
        ‖x - xBar‖ ^ 2 - lam * (2 - lam) * ‖x - MonotoneOperator.resolvent A γ x‖ ^ 2 ∧
      ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x + η • e - xBar‖ ^ 2 ≤
        ‖x - xBar‖ ^ 2 - lam * (2 - lam) * ‖x - MonotoneOperator.resolvent A γ x‖ ^ 2 +
          η * ‖e‖ *
            (2 * ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - xBar‖ + η * ‖e‖) := by
  have havg : Optimization.IsAveragedOn (1 / 2 : ℝ) Set.univ (MonotoneOperator.resolvent A γ) :=
    Optimization.isFirmlyNonexpansiveOn_iff_isAveragedOn_half.mp
      (Optimization.isFirmlyNonexpansiveOn_univ_iff.mpr (hA.isFirmlyNonexpansive_resolvent hγ))
  have hfix : xBar ∈ Function.fixedPoints (MonotoneOperator.resolvent A γ) := by
    rw [hA.fixedPoints_resolvent hγ]; exact hxBar
  have h := averaged_step_norm_sq_le havg x e hlam hη hfix
  rwa [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h

/-- Resolvent graph inclusion: `(J_{γ A} x, γ⁻¹ (x - J_{γ A} x)) ∈ graph A`. -/
theorem sub_resolvent_mem_graph {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (x : H) {γ : ℝ} (hγ : 0 < γ) :
    (MonotoneOperator.resolvent A γ x, γ⁻¹ • (x - MonotoneOperator.resolvent A γ x)) ∈
      MonotoneOperator.graph A :=
  hA.sub_resolvent_mem hγ x

/-- Resolvent identity relating two step sizes `γ, μ > 0`:
`J_{γ A} x = J_{μ A} ((μ / γ) x + (1 - μ / γ) J_{γ A} x)`. -/
theorem resolvent_comp_id_eq {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (x : H) {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    MonotoneOperator.resolvent A γ x =
      MonotoneOperator.resolvent A μ
        ((μ / γ) • x + (1 - μ / γ) • MonotoneOperator.resolvent A γ x) := by
  rw [hA.eq_resolvent_iff_mem hμ]
  have hdiff : ((μ / γ) • x + (1 - μ / γ) • MonotoneOperator.resolvent A γ x) -
      MonotoneOperator.resolvent A γ x = (μ / γ) • (x - MonotoneOperator.resolvent A γ x) := by
    module
  rw [hdiff, smul_smul, show μ⁻¹ * (μ / γ) = γ⁻¹ by field_simp [hμ.ne', hγ.ne']]
  exact hA.sub_resolvent_mem hγ x

/-- Firm nonexpansiveness at a zero: `‖J_{γ A} x - z‖ ^ 2 + ‖x - J_{γ A} x‖ ^ 2 ≤ ‖x - z‖ ^ 2`
for all `z ∈ zeroSet A`. -/
theorem norm_resolvent_sub_sq_add_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) (x : H) {z : H}
    (hz : z ∈ MonotoneOperator.zeroSet A) :
    ‖MonotoneOperator.resolvent A γ x - z‖ ^ 2 + ‖x - MonotoneOperator.resolvent A γ x‖ ^ 2 ≤
      ‖x - z‖ ^ 2 := by
  have hfne := hA.isFirmlyNonexpansive_resolvent hγ x z
  have hz_fix : MonotoneOperator.resolvent A γ z = z := (hA.isFixedPt_resolvent_iff hγ).mpr hz
  rwa [hz_fix, sub_self, sub_zero] at hfne

/-- Weak sequential cluster inclusion in `zeroSet A` when `(c k)⁻¹ • (y k - J_{c_k A} y_k) → 0`
and either `(c k)` is bounded above or `y_{k+1} = J_{c_k A} y_k`. -/
theorem weakSeqClusterSet_subset_zeroSet_of_tendsto_yosida {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {y : ℕ → H} {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hlim : Tendsto (fun k ↦ (c k)⁻¹ • (y k - MonotoneOperator.resolvent A (c k) (y k)))
      atTop (𝓝 0))
    (hA12 : BddAbove (Set.range c) ∨
      ∀ k, y (k + 1) = MonotoneOperator.resolvent A (c k) (y k)) :
    Optimization.weakSeqClusterSet y ⊆ MonotoneOperator.zeroSet A := by
  rintro yBar ⟨φ, hφ, hφ_weak⟩
  rcases hA12 with hbdd | hstep
  · obtain ⟨cBar, hcBar⟩ := hbdd
    have hc_le : ∀ k, c k ≤ cBar := fun k ↦ hcBar (Set.mem_range_self k)
    have hdiff_zero :
        Tendsto (fun k ↦ y k - MonotoneOperator.resolvent A (c k) (y k)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have heq : ∀ k, ‖y k - MonotoneOperator.resolvent A (c k) (y k)‖ =
          c k * ‖(c k)⁻¹ • (y k - MonotoneOperator.resolvent A (c k) (y k))‖ := fun k ↦ by
        rw [norm_smul_of_nonneg (inv_nonneg.mpr (hc k).le), ← mul_assoc,
          mul_inv_cancel₀ (hc k).ne', one_mul]
      refine squeeze_zero
        (g := fun k ↦ cBar * ‖(c k)⁻¹ • (y k - MonotoneOperator.resolvent A (c k) (y k))‖)
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · rw [heq k]
        exact mul_le_mul_of_nonneg_right (hc_le k) (norm_nonneg _)
      · simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hlim).const_mul cBar
    have hJ_weak :
        Tendsto (fun i ↦ toWeakSpace ℝ H (MonotoneOperator.resolvent A (c (φ i)) (y (φ i))))
          atTop (𝓝 (toWeakSpace ℝ H yBar)) := by
      have hsub_zero : Tendsto (fun i ↦ toWeakSpace ℝ H
          (MonotoneOperator.resolvent A (c (φ i)) (y (φ i)) - y (φ i))) atTop (𝓝 0) :=
        ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp
          (by simpa using (hdiff_zero.comp hφ.tendsto_atTop).neg)
      have hadd := hsub_zero.add hφ_weak
      rw [zero_add] at hadd
      exact hadd.congr fun i ↦ by
        change toWeakSpace ℝ H (MonotoneOperator.resolvent A (c (φ i)) (y (φ i)) - y (φ i)) +
            toWeakSpace ℝ H (y (φ i)) =
          toWeakSpace ℝ H (MonotoneOperator.resolvent A (c (φ i)) (y (φ i)))
        rw [← map_add, sub_add_cancel]
    exact hA.mem_of_tendsto_toWeakSpace_of_tendsto hJ_weak (hlim.comp hφ.tendsto_atTop)
      fun i ↦ hA.sub_resolvent_mem (hc (φ i)) (y (φ i))
  · let ψ : ℕ → ℕ := fun i ↦ φ (i + 1) - 1
    have hψ_succ : ∀ i : ℕ, ψ i + 1 = φ (i + 1) := fun i ↦ by
      have hi1 : 1 ≤ φ (i + 1) := le_trans (Nat.le_add_left 1 i) (hφ.id_le (i + 1))
      dsimp only [ψ]
      omega
    have hψ_tendsto : Tendsto ψ atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun i hi ↦ by
        have hle : i + 1 ≤ φ (i + 1) := hφ.id_le (i + 1)
        dsimp only [ψ]
        omega⟩
    have hJ_eq : ∀ i, MonotoneOperator.resolvent A (c (ψ i)) (y (ψ i)) = y (φ (i + 1)) := fun i ↦ by
      rw [← hstep (ψ i), hψ_succ i]
    have hJ_weak :
        Tendsto (fun i ↦ toWeakSpace ℝ H (MonotoneOperator.resolvent A (c (ψ i)) (y (ψ i))))
          atTop (𝓝 (toWeakSpace ℝ H yBar)) := by
      simp_rw [hJ_eq]
      exact hφ_weak.comp (tendsto_add_atTop_nat 1)
    exact hA.mem_of_tendsto_toWeakSpace_of_tendsto hJ_weak (hlim.comp hψ_tendsto)
      fun i ↦ hA.sub_resolvent_mem (hc (ψ i)) (y (ψ i))

end MaximallyMonotoneOperators

section MaximallyMonotoneZero

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Set-valued fixed points of `setResolvent A γ` coincide with `zeroSet A` for any `γ > 0`. -/
theorem setResolvent_fixedPt_eq_zeroSet {A : H → Set H} {γ : ℝ} (hγ : 0 < γ) :
    {x : H | x ∈ MonotoneOperator.setResolvent A γ x} = MonotoneOperator.zeroSet A := by
  ext x
  rw [Set.mem_ofPred_eq, MonotoneOperator.mem_setResolvent_iff_mem hγ.ne', sub_self, smul_zero,
    MonotoneOperator.mem_zeroSet_iff]

/-- Closedness and convexity of `zeroSet A` for any maximally monotone operator `A`. -/
theorem isMaximalMonotone_isClosed_and_convex_zeroSet {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) :
    IsClosed (MonotoneOperator.zeroSet A) ∧ Convex ℝ (MonotoneOperator.zeroSet A) :=
  ⟨hA.isClosed_zeroSet, hA.convex_zeroSet⟩

end MaximallyMonotoneZero

/-! ### Metric Subregularity of Averaged Operators and Resolvents -/

section MetricSubregularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Metric-subregularity descent estimates for `F_lam = krasnoselskiiAvg lam T`:
`‖F_lam x - z‖ ^ 2 + (lam (1 - lam α) / α) ‖x - T x‖ ^ 2 ≤ ‖x - z‖ ^ 2` and
`dist²(F_lam x, Fix T) ≤ dist²(x, Fix T) - (lam (1 - lam α) / α) ‖x - T x‖ ^ 2`. -/
theorem averaged_metricSubreg_descent {α lam : ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) (hfix : (Function.fixedPoints T).Nonempty)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / α)) :
    (∀ x : H, ∀ z ∈ Function.fixedPoints T,
      ‖krasnoselskiiAvg lam T x - z‖ ^ 2 + (lam * (1 - lam * α) / α) * ‖x - T x‖ ^ 2 ≤
        ‖x - z‖ ^ 2) ∧
    (∀ x : H,
      (lam * (1 - lam * α) / α) * ‖x - T x‖ ^ 2 ≤
        Metric.infDist x (Function.fixedPoints T) ^ 2 -
          Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints T) ^ 2) ∧
    (∀ x : H,
      Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints T) ≤
        Metric.infDist x (Function.fixedPoints T)) := by
  have hα0 : 0 < α := hT.pos
  have hfix_closed : IsClosed (Function.fixedPoints T) := by
    rw [← fixedPointsOn_univ T]
    exact (Optimization.IsQuasiNonexpansiveOn.of_isNonexpansiveOn
      hT.isNonexpansiveOn).isClosed_fixedPointsOn isClosed_univ
  have hfix_conv : Convex ℝ (Function.fixedPoints T) := by
    rw [← fixedPointsOn_univ T]
    exact (Optimization.IsQuasiNonexpansiveOn.of_isNonexpansiveOn
      hT.isNonexpansiveOn).convex_fixedPointsOn convex_univ
  have hunp : ∀ z : H, z ∈ Metric.unpSet (Function.fixedPoints T) := fun z ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hfix hfix_closed hfix_conv]
    trivial
  have hcoef : lam * (1 / α - lam) = lam * (1 - lam * α) / α := by
    field_simp [hα0.ne']
  have h1 : ∀ x : H, ∀ z ∈ Function.fixedPoints T,
      ‖krasnoselskiiAvg lam T x - z‖ ^ 2 + (lam * (1 - lam * α) / α) * ‖x - T x‖ ^ 2 ≤
        ‖x - z‖ ^ 2 := fun x z hz ↦ by
    have hsq := hT.norm_krasnoselskiiAvg_sub_sq_le hlam.1.le x hz
    rw [hcoef] at hsq
    linarith
  have h2 : ∀ x : H,
      (lam * (1 - lam * α) / α) * ‖x - T x‖ ^ 2 ≤
        Metric.infDist x (Function.fixedPoints T) ^ 2 -
          Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints T) ^ 2 := fun x ↦ by
    set px := Metric.nearestPointProj (Function.fixedPoints T) x
    have hpx_mem : px ∈ Function.fixedPoints T :=
      Metric.nearestPointProj_mem_of_mem_unpSet (hunp x)
    have hpx_dist : Metric.infDist x (Function.fixedPoints T) = ‖x - px‖ := by
      rw [← dist_eq_norm]
      exact (Metric.dist_nearestPointProj_of_mem_unpSet (hunp x)).symm
    have hpy_dist : Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints T) ≤
        ‖krasnoselskiiAvg lam T x - px‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hpx_mem
    have hpy_sq : Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints T) ^ 2 ≤
        ‖krasnoselskiiAvg lam T x - px‖ ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hpy_dist 2
    have hdesc := h1 x px hpx_mem
    rw [hpx_dist]
    linarith
  have h3 : ∀ x : H,
      Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints T) ≤
        Metric.infDist x (Function.fixedPoints T) := fun x ↦ by
    have hη_nonneg : 0 ≤ lam * (1 - lam * α) / α := by
      have hlt : lam * α < 1 := (lt_div_iff₀ hα0).mp hlam.2
      exact div_nonneg (mul_nonneg hlam.1.le (sub_nonneg.mpr hlt.le)) hα0.le
    have hdiff_nonneg : 0 ≤ (lam * (1 - lam * α) / α) * ‖x - T x‖ ^ 2 :=
      mul_nonneg hη_nonneg (sq_nonneg _)
    have hsq : Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints T) ^ 2 ≤
        Metric.infDist x (Function.fixedPoints T) ^ 2 := by
      linarith [h2 x]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg Metric.infDist_nonneg, abs_of_nonneg Metric.infDist_nonneg] at habs
  exact ⟨h1, h2, h3⟩

/-- Metric-subregularity contraction for `krasnoselskiiAvg lam T` under explicit radicand
nonnegativity `lam * (1 - lam * α) ≤ α * κ ^ 2`. -/
theorem averaged_metricSubreg_contraction_of_radicand_nonneg {α lam κ δ : ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) (hfix : (Function.fixedPoints T).Nonempty)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / α)) {xBar : H}
    (hκ : 0 < κ)
    (hSub : ∀ x ∈ Metric.closedBall xBar δ,
      Metric.infDist x (Function.fixedPoints T) ≤ κ * ‖x - T x‖)
    (hRad : lam * (1 - lam * α) ≤ α * κ ^ 2) :
    let ρ := Real.sqrt (1 - lam * (1 - lam * α) / (α * κ ^ 2))
    ρ ∈ Set.Ico (0 : ℝ) (1 / Real.sqrt (1 + lam * (1 - lam * α) / (α * κ ^ 2))) ∧
      1 / Real.sqrt (1 + lam * (1 - lam * α) / (α * κ ^ 2)) < 1 ∧
      ∀ x ∈ Metric.closedBall xBar δ,
        Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints T) ≤
          ρ * Metric.infDist x (Function.fixedPoints T) := by
  have hα0 : 0 < α := hT.pos
  have hακ : 0 < α * κ ^ 2 := mul_pos hα0 (sq_pos_of_pos hκ)
  have hlamα : lam * α < 1 := (lt_div_iff₀ hα0).mp hlam.2
  have ht_pos : 0 < lam * (1 - lam * α) / (α * κ ^ 2) :=
    div_pos (mul_pos hlam.1 (sub_pos.mpr hlamα)) hακ
  have ht_le_one : lam * (1 - lam * α) / (α * κ ^ 2) ≤ 1 := (div_le_one hακ).mpr hRad
  set t : ℝ := lam * (1 - lam * α) / (α * κ ^ 2)
  set ρ : ℝ := Real.sqrt (1 - t)
  have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg _
  have h1pt_gt : 1 < 1 + t := by linarith
  have hsqrt_gt : 1 < Real.sqrt (1 + t) := by
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h1pt_gt
  have hρ_lt : ρ < 1 / Real.sqrt (1 + t) := by
    have hsq : (ρ * Real.sqrt (1 + t)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht_le_one), Real.sq_sqrt (by linarith)]
      nlinarith [sq_pos_of_pos ht_pos]
    have hmul_lt : ρ * Real.sqrt (1 + t) < 1 := by
      nlinarith [Real.sqrt_nonneg (1 - t), Real.sqrt_nonneg (1 + t)]
    exact (lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr hmul_lt
  have hinv_lt_one : 1 / Real.sqrt (1 + t) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by linarith))]
    exact hsqrt_gt
  have hdesc := (averaged_metricSubreg_descent hT hfix hlam).2.1
  refine ⟨⟨hρ_nonneg, hρ_lt⟩, hinv_lt_one, fun x hx ↦ ?_⟩
  have hx_sub := hSub x hx
  have hsub_sq : Metric.infDist x (Function.fixedPoints T) ^ 2 ≤ κ ^ 2 * ‖x - T x‖ ^ 2 := by
    calc Metric.infDist x (Function.fixedPoints T) ^ 2
        ≤ (κ * ‖x - T x‖) ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg hx_sub 2
      _ = κ ^ 2 * ‖x - T x‖ ^ 2 := by ring
  have hdiv_eq : t = (lam * (1 - lam * α) / α) / κ ^ 2 := by
    dsimp only [t]; field_simp [hα0.ne', hκ.ne']
  have hη_nonneg : 0 ≤ lam * (1 - lam * α) / α :=
    div_nonneg (mul_nonneg hlam.1.le (sub_nonneg.mpr hlamα.le)) hα0.le
  have ht_dist : t * Metric.infDist x (Function.fixedPoints T) ^ 2 ≤
      (lam * (1 - lam * α) / α) * ‖x - T x‖ ^ 2 := by
    rw [hdiv_eq]
    calc ((lam * (1 - lam * α) / α) / κ ^ 2) * Metric.infDist x (Function.fixedPoints T) ^ 2
        ≤ ((lam * (1 - lam * α) / α) / κ ^ 2) * (κ ^ 2 * ‖x - T x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsub_sq (div_nonneg hη_nonneg (sq_nonneg κ))
      _ = (lam * (1 - lam * α) / α) * ‖x - T x‖ ^ 2 := by field_simp [hκ.ne']
  have hsq : Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints T) ^ 2 ≤
      (1 - t) * Metric.infDist x (Function.fixedPoints T) ^ 2 := by
    have hd := hdesc x
    linarith
  have hsq_eq : (ρ * Metric.infDist x (Function.fixedPoints T)) ^ 2 =
      (1 - t) * Metric.infDist x (Function.fixedPoints T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht_le_one)]
  rw [← hsq_eq] at hsq
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg Metric.infDist_nonneg,
    abs_of_nonneg (mul_nonneg hρ_nonneg Metric.infDist_nonneg)] at habs

/-- Metric-subregularity contraction for `F_lam = krasnoselskiiAvg lam T` on `B[xBar; δ]`, under
the non-containment guard `¬ (Metric.closedBall xBar δ ⊆ Function.fixedPoints T)`. -/
theorem averaged_metricSubreg_contraction {α lam κ δ : ℝ} {T : H → H}
    (hT : Optimization.IsAveragedOn α Set.univ T) (hfix : (Function.fixedPoints T).Nonempty)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / α)) {xBar : H}
    (hκ : 0 < κ)
    (hSub : ∀ x ∈ Metric.closedBall xBar δ,
      Metric.infDist x (Function.fixedPoints T) ≤ κ * ‖x - T x‖)
    (hNonSub : ¬ (Metric.closedBall xBar δ ⊆ Function.fixedPoints T)) :
    let ρ := Real.sqrt (1 - lam * (1 - lam * α) / (α * κ ^ 2))
    ρ ∈ Set.Ico (0 : ℝ) (1 / Real.sqrt (1 + lam * (1 - lam * α) / (α * κ ^ 2))) ∧
      1 / Real.sqrt (1 + lam * (1 - lam * α) / (α * κ ^ 2)) < 1 ∧
      ∀ x ∈ Metric.closedBall xBar δ,
        Metric.infDist (krasnoselskiiAvg lam T x) (Function.fixedPoints T) ≤
          ρ * Metric.infDist x (Function.fixedPoints T) := by
  have hα0 : 0 < α := hT.pos
  have hfix_closed : IsClosed (Function.fixedPoints T) := by
    rw [← fixedPointsOn_univ T]
    exact (Optimization.IsQuasiNonexpansiveOn.of_isNonexpansiveOn
      hT.isNonexpansiveOn).isClosed_fixedPointsOn isClosed_univ
  rw [Set.not_subset] at hNonSub
  obtain ⟨x₀, hx₀_ball, hx₀_not⟩ := hNonSub
  have hd_pos : 0 < Metric.infDist x₀ (Function.fixedPoints T) := by
    rw [lt_iff_le_and_ne]
    refine ⟨Metric.infDist_nonneg, fun heq ↦ hx₀_not ?_⟩
    exact (hfix_closed.mem_iff_infDist_zero hfix).mpr heq.symm
  have hsub0 := hSub x₀ hx₀_ball
  have hres_pos : 0 < ‖x₀ - T x₀‖ := by
    by_contra hle
    have h0 : ‖x₀ - T x₀‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, mul_zero] at hsub0
    linarith
  have hdesc := (averaged_metricSubreg_descent hT hfix hlam).2.1 x₀
  have hη_le : (lam * (1 - lam * α) / α) * ‖x₀ - T x₀‖ ^ 2 ≤ κ ^ 2 * ‖x₀ - T x₀‖ ^ 2 := by
    have hinf_le : Metric.infDist x₀ (Function.fixedPoints T) ^ 2 ≤ κ ^ 2 * ‖x₀ - T x₀‖ ^ 2 :=
      (pow_le_pow_left₀ Metric.infDist_nonneg hsub0 2).trans_eq (by ring)
    linarith [sq_nonneg (Metric.infDist (krasnoselskiiAvg lam T x₀) (Function.fixedPoints T))]
  have hres_sq_pos : 0 < ‖x₀ - T x₀‖ ^ 2 := sq_pos_of_pos hres_pos
  have hdiv_le : lam * (1 - lam * α) / α ≤ κ ^ 2 :=
    le_of_mul_le_mul_right hη_le hres_sq_pos
  have hRad : lam * (1 - lam * α) ≤ α * κ ^ 2 :=
    ((div_le_iff₀ hα0).mp hdiv_le).trans_eq (mul_comm _ _)
  exact averaged_metricSubreg_contraction_of_radicand_nonneg hT hfix hlam hκ hSub hRad

/-- Metric subregularity of `A` on `Metric.closedBall xBar δ` at `xBar ∈ zeroSet A` for `0`
implies metric subregularity of `Id - J_{γ A}` on `Metric.closedBall xBar δ` with constant
`1 + κ / γ`. -/
theorem metricallySubregular_resolvent_of_op {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H}
    (hxBar : xBar ∈ MonotoneOperator.zeroSet A) {γ κ δ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ)
    (hSub : ∀ x ∈ Metric.closedBall xBar δ, (A x).Nonempty →
      Metric.infDist x (SetValuedMap.inv A 0) ≤ κ * Metric.infDist 0 (A x)) :
    ∀ x ∈ Metric.closedBall xBar δ,
      Metric.infDist x (SetValuedMap.inv (fun z : H ↦ ({z - MonotoneOperator.resolvent A γ z} :
        Set H)) 0) ≤
        (1 + κ / γ) *
          Metric.infDist 0 ({x - MonotoneOperator.resolvent A γ x} : Set H) := by
  have hinv_eq : ∀ z : H,
      Metric.infDist z (SetValuedMap.inv (fun w : H ↦ ({w - MonotoneOperator.resolvent A γ w} :
        Set H)) 0) =
      Metric.infDist z (SetValuedMap.inv A 0) := fun z ↦ by
    have heq : SetValuedMap.inv (fun w : H ↦ ({w - MonotoneOperator.resolvent A γ w} : Set H)) 0 =
        SetValuedMap.inv A 0 := by
      ext w
      simp only [SetValuedMap.mem_inv_iff, Set.mem_singleton_iff]
      rw [eq_comm, sub_eq_zero, eq_comm, hA.isFixedPt_resolvent_iff hγ]
      rfl
    rw [heq]
  intro x hx
  rw [hinv_eq x, Metric.infDist_singleton, dist_zero_left]
  have hx_le_δ : dist x xBar ≤ δ := by simpa [Metric.mem_closedBall] using hx
  have hJ_ball : MonotoneOperator.resolvent A γ x ∈ Metric.closedBall xBar δ := by
    rw [Metric.mem_closedBall]
    have hnorm := norm_resolvent_sub_sq_add_le hA hγ x hxBar
    have hsq : ‖MonotoneOperator.resolvent A γ x - xBar‖ ^ 2 ≤ ‖x - xBar‖ ^ 2 := by
      linarith [sq_nonneg ‖x - MonotoneOperator.resolvent A γ x‖]
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
    simp_rw [← dist_eq_norm] at habs
    exact habs.trans hx_le_δ
  have hA_J_ne : (A (MonotoneOperator.resolvent A γ x)).Nonempty :=
    ⟨γ⁻¹ • (x - MonotoneOperator.resolvent A γ x), hA.sub_resolvent_mem hγ x⟩
  have hinf_A : Metric.infDist 0 (A (MonotoneOperator.resolvent A γ x)) ≤
      γ⁻¹ * ‖x - MonotoneOperator.resolvent A γ x‖ := by
    calc Metric.infDist 0 (A (MonotoneOperator.resolvent A γ x))
        ≤ dist 0 (γ⁻¹ • (x - MonotoneOperator.resolvent A γ x)) :=
          Metric.infDist_le_dist_of_mem (hA.sub_resolvent_mem hγ x)
      _ = γ⁻¹ * ‖x - MonotoneOperator.resolvent A γ x‖ := by
          rw [dist_zero_left, norm_smul_of_nonneg (inv_nonneg.mpr hγ.le)]
  have hsubJ := hSub (MonotoneOperator.resolvent A γ x) hJ_ball hA_J_ne
  have hJ_dist : Metric.infDist (MonotoneOperator.resolvent A γ x) (SetValuedMap.inv A 0) ≤
      (κ / γ) * ‖x - MonotoneOperator.resolvent A γ x‖ := by
    have hmul : κ * Metric.infDist 0 (A (MonotoneOperator.resolvent A γ x)) ≤
        κ * (γ⁻¹ * ‖x - MonotoneOperator.resolvent A γ x‖) :=
      mul_le_mul_of_nonneg_left hinf_A hκ.le
    calc Metric.infDist (MonotoneOperator.resolvent A γ x) (SetValuedMap.inv A 0)
        ≤ κ * Metric.infDist 0 (A (MonotoneOperator.resolvent A γ x)) := hsubJ
      _ ≤ (κ / γ) * ‖x - MonotoneOperator.resolvent A γ x‖ := by
          simpa [div_eq_mul_inv, mul_assoc] using hmul
  have htri : Metric.infDist x (SetValuedMap.inv A 0) ≤
      dist x (MonotoneOperator.resolvent A γ x) +
        Metric.infDist (MonotoneOperator.resolvent A γ x) (SetValuedMap.inv A 0) :=
    Metric.infDist_le_infDist_add_dist.trans_eq (add_comm _ _)
  rw [dist_eq_norm] at htri
  linarith

/-- Metric subregularity of `Id - J_{γ A}` on `Metric.closedBall xBar δ'` implies metric
subregularity of `A` on `Metric.closedBall xBar δ'` with constant `κ' * γ` (guarded on
nonempty `A x`). -/
theorem metricallySubregular_op_of_resolvent {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {xBar : H} {γ κ' δ' : ℝ} (hγ : 0 < γ) (hκ' : 0 < κ')
    (hSub : ∀ x ∈ Metric.closedBall xBar δ',
      Metric.infDist x (SetValuedMap.inv (fun z : H ↦ ({z - MonotoneOperator.resolvent A γ z} :
        Set H)) 0) ≤
        κ' * Metric.infDist 0 ({x - MonotoneOperator.resolvent A γ x} : Set H)) :
    ∀ x ∈ Metric.closedBall xBar δ', (A x).Nonempty →
      Metric.infDist x (SetValuedMap.inv A 0) ≤ (κ' * γ) * Metric.infDist 0 (A x) := by
  have hinv_eq : ∀ z : H,
      Metric.infDist z (SetValuedMap.inv A 0) =
      Metric.infDist z (SetValuedMap.inv (fun w : H ↦ ({w - MonotoneOperator.resolvent A γ w} :
        Set H)) 0) := fun z ↦ by
    have heq : SetValuedMap.inv (fun w : H ↦ ({w - MonotoneOperator.resolvent A γ w} : Set H)) 0 =
        SetValuedMap.inv A 0 := by
      ext w
      simp only [SetValuedMap.mem_inv_iff, Set.mem_singleton_iff]
      rw [eq_comm, sub_eq_zero, eq_comm, hA.isFixedPt_resolvent_iff hγ]
      rfl
    rw [heq]
  intro x hx hAx
  have hres_le_infDist : ‖x - MonotoneOperator.resolvent A γ x‖ ≤ γ * Metric.infDist 0 (A x) := by
    have hdiv : ‖x - MonotoneOperator.resolvent A γ x‖ / γ ≤ Metric.infDist 0 (A x) := by
      refine (Metric.le_infDist hAx).mpr fun u hu ↦ ?_
      have hmono := hA.isSetMonotone (hA.sub_resolvent_mem hγ x) hu
      rw [show MonotoneOperator.resolvent A γ x - x = -(x - MonotoneOperator.resolvent A γ x) by
        abel, inner_neg_left, inner_sub_right, real_inner_smul_right, neg_sub, sub_nonneg] at hmono
      have hcs : ‖x - MonotoneOperator.resolvent A γ x‖ ^ 2 ≤
          γ * (‖x - MonotoneOperator.resolvent A γ x‖ * ‖u‖) := by
        have h1 : γ⁻¹ * ‖x - MonotoneOperator.resolvent A γ x‖ ^ 2 ≤
            ⟪x - MonotoneOperator.resolvent A γ x, u⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq]
          exact hmono
        have h2 := h1.trans (real_inner_le_norm _ _)
        have h3 := mul_le_mul_of_nonneg_left h2 hγ.le
        rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at h3
        exact h3
      rw [dist_zero_left]
      rcases eq_or_lt_of_le (norm_nonneg (x - MonotoneOperator.resolvent A γ x)) with h0 | hpos
      · rw [← h0, zero_div]; exact norm_nonneg u
      · have hmul : ‖x - MonotoneOperator.resolvent A γ x‖ ≤ γ * ‖u‖ := by nlinarith
        exact (div_le_iff₀' hγ).mpr hmul
    exact (div_le_iff₀' hγ).mp hdiv
  have h1 := hSub x hx
  rw [Metric.infDist_singleton, dist_zero_left] at h1
  rw [hinv_eq x]
  calc Metric.infDist x (SetValuedMap.inv
        (fun w : H ↦ ({w - MonotoneOperator.resolvent A γ w} : Set H)) 0)
      ≤ κ' * ‖x - MonotoneOperator.resolvent A γ x‖ := h1
    _ ≤ κ' * (γ * Metric.infDist 0 (A x)) := mul_le_mul_of_nonneg_left hres_le_infDist hκ'.le
    _ = (κ' * γ) * Metric.infDist 0 (A x) := by ring

/-- Equivalence between metric subregularity of `A` at `xBar` for `0` and metric subregularity
of `Id - J_{γ A}` at `xBar` for `0`. -/
theorem isMetricallySubregularAt_iff_resolvent {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {xBar : H} (hxBar : xBar ∈ MonotoneOperator.zeroSet A) {γ : ℝ} (hγ : 0 < γ) :
    VariationalAnalysis.IsMetricallySubregularAt A xBar 0 ↔
      VariationalAnalysis.IsMetricallySubregularAt
        (fun z : H ↦ ({z - MonotoneOperator.resolvent A γ z} : Set H)) xBar 0 := by
  rw [VariationalAnalysis.isMetricallySubregularAt_iff_exists_pos_closedBall,
    VariationalAnalysis.isMetricallySubregularAt_iff_exists_pos_closedBall]
  have h0_mem : (0 : H) ∈ ({xBar - MonotoneOperator.resolvent A γ xBar} : Set H) := by
    rw [Set.mem_singleton_iff, eq_comm, sub_eq_zero, eq_comm, hA.isFixedPt_resolvent_iff hγ]
    exact hxBar
  constructor
  · rintro ⟨hxBar0, κ, hκ, δ, hδ, hSub⟩
    refine ⟨h0_mem, 1 + κ / γ, by positivity, δ, hδ, fun x hx _ ↦ ?_⟩
    exact metricallySubregular_resolvent_of_op hA hxBar hγ hκ hSub x hx
  · rintro ⟨_, κ', hκ', δ', hδ', hSub⟩
    refine ⟨hxBar, κ' * γ, mul_pos hκ' hγ, δ', hδ', fun x hx hAx ↦ ?_⟩
    exact metricallySubregular_op_of_resolvent hA hγ hκ'
      (fun z hz ↦ hSub z hz (Set.singleton_nonempty _)) x hx hAx

end MetricSubregularity

end Papers.arxiv_2203_04527
