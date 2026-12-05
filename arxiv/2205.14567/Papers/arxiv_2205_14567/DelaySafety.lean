module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Anil Alan,
   Adam K. Kiss, Aaron D. Ames, and Gábor Orosz, "Input-to-State Safety with Input Delay in
   Longitudinal Vehicle Control", arXiv:2205.14567 (v1), https://arxiv.org/abs/2205.14567.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2205_14567.DelayFreeSafety
public import Papers.arxiv_2205_14567.Preliminaries

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Control Barrier Functions and Predictor Feedback with Input Delay

Formalization of Section 3.2 of `arXiv:2205.14567v1` (*Input-to-State Safety with Input Delay in
Longitudinal Vehicle Control*):

1. **Input History Space $\mathcal{B}$ (`InputHistory`)**:
   the normed vector space of bounded, almost-everywhere continuous functions
   $u_t : [-\tau, 0) \to \mathbb{R}^m$ equipped with the uniform supremum norm inside
   `WithDiscreteTopology (Ico (-τ) 0) →ᵇ Input m`, together with `historyEval` and `historyShift`.
2. **Predictor Semi-Flow $\Psi$ (`predictorFlow`)**:
   $\Psi(\vartheta, t, x, u_t) = x + \int_0^\vartheta (f(t+s, \Psi(s, t, x, u_t)) +
   g(t+s, \Psi(s, t, x, u_t)) u_t(s-\tau))\,\mathrm{d}s$, uniqueness via Carathéodory
   Grönwall, existence under global Lipschitz bounds, and exact agreement
   $x(t + \vartheta) = \Psi(\vartheta, t, x(t), u_t)$ along delayed trajectories.
3. **Delay Control Barrier Functions (`IsDelayCBF`) and Safety Theorem (`safety_of_delay_cbf`,
   `safety_of_delay_cbfWith`)**:
   step-by-step induction over $[0, (N+1)\tau]$ using the Carathéodory chain rule and scalar
   last-exit comparison to prove $(\forall t \in [0, \tau], x(t) \in S) \implies
   (\forall t \ge 0, x(t) \in S)$, plus the $\tau = 0$ reduction to delay-free safety.

## Main declarations

- `Papers.arxiv_2205_14567.inputHistorySubmodule`, `Papers.arxiv_2205_14567.InputHistory`,
  `Papers.arxiv_2205_14567.historyEval`, `Papers.arxiv_2205_14567.historyShift`.
- `Papers.arxiv_2205_14567.predictorFlow`, `Papers.arxiv_2205_14567.predictorFlow_eq_of_eq`,
  `Papers.arxiv_2205_14567.exists_predictorFlow_sol_of_lipschitz`,
  `Papers.arxiv_2205_14567.predictorFlow_eq_add_intervalIntegral`,
  `Papers.arxiv_2205_14567.trajectory_eq_predictorFlow`.
- `Papers.arxiv_2205_14567.IsDelayCBFWith`, `Papers.arxiv_2205_14567.IsDelayCBF`,
  `Papers.arxiv_2205_14567.IsDelayedClosedLoopTraj`,
  `Papers.arxiv_2205_14567.safety_of_delay_cbf`,
  `Papers.arxiv_2205_14567.safety_of_delay_cbfWith`,
  `Papers.arxiv_2205_14567.isDelayCBFWith_zero_iff`,
  `Papers.arxiv_2205_14567.isDelayCBF_zero_iff`,
  `Papers.arxiv_2205_14567.safety_delay_zero_reduction`.

## Source correspondence

- `tds2022.tex`, Section 3.2:
  Eqs. `(10)–(14)`, Definition 2 (Eq. `(15)`), and
  Theorem 2 (`\label{thm:safety_delay}`, Eq. `(16)`).

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2205_14567

/-! ## 1. Input History Space $\mathcal{B}$ -/

section InputHistorySpace

attribute [local instance] Measure.Subtype.measureSpace

/-- Submodule of bounded, almost-everywhere continuous functions on `[-\tau, 0)` inside
`WithDiscreteTopology (Ico (-τ) 0) →ᵇ Input m`. -/
@[expose] def inputHistorySubmodule (τ : ℝ) (m : ℕ) :
    Submodule ℝ (WithDiscreteTopology (Ico (-τ) 0) →ᵇ Input m) where
  carrier := {φ | ∀ᵐ θ : Ico (-τ) 0,
    ContinuousAt (fun x : Ico (-τ) 0 ↦ φ (WithTopology.toTopology ⊥ x)) θ}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun _ ↦ continuousAt_const
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq] at hφ hψ ⊢
    filter_upwards [hφ, hψ] with θ h1 h2
    exact h1.add h2
  smul_mem' c {φ} hφ := by
    rw [Set.mem_ofPred_eq] at hφ ⊢
    filter_upwards [hφ] with θ h1
    exact h1.const_smul c

/-- Input history space $\mathcal{B}$ of bounded, almost-everywhere continuous functions
$u_t : [-\tau, 0) \to \mathbb{R}^m$ equipped with the uniform norm. -/
abbrev InputHistory (τ : ℝ) (m : ℕ) := ↥(inputHistorySubmodule τ m)

/-- Evaluation of an input history `φ : InputHistory τ m` at `θ : Ico (-τ) 0`. -/
@[coe]
def InputHistory.eval {τ : ℝ} {m : ℕ} (φ : InputHistory τ m) (θ : Ico (-τ) 0) : Input m :=
  (φ : WithDiscreteTopology (Ico (-τ) 0) →ᵇ Input m) (WithTopology.toTopology ⊥ θ)

theorem InputHistory.eval_apply {τ : ℝ} {m : ℕ} (φ : InputHistory τ m) (θ : Ico (-τ) 0) :
    InputHistory.eval φ θ =
      (φ : WithDiscreteTopology (Ico (-τ) 0) →ᵇ Input m) (WithTopology.toTopology ⊥ θ) := by rfl

/-- Function coercion evaluating an `InputHistory` on `Ico (-τ) 0`. -/
scoped instance instCoeFunInputHistory {τ : ℝ} {m : ℕ} :
    CoeFun (InputHistory τ m) (fun _ ↦ Ico (-τ) 0 → Input m) :=
  ⟨InputHistory.eval⟩

theorem InputHistory.ext {τ : ℝ} {m : ℕ} {φ ψ : InputHistory τ m}
    (h : ∀ θ : Ico (-τ) 0, φ θ = ψ θ) : φ = ψ := by
  apply Subtype.ext
  ext θ : 1
  exact h θ.ofTopology

@[simp, grind =]
theorem InputHistory.zero_apply {τ : ℝ} {m : ℕ} (θ : Ico (-τ) 0) :
    (0 : InputHistory τ m) θ = 0 := by rfl

@[simp, grind =]
theorem InputHistory.add_apply {τ : ℝ} {m : ℕ} (φ ψ : InputHistory τ m) (θ : Ico (-τ) 0) :
    (φ + ψ) θ = φ θ + ψ θ := by rfl

@[simp, grind =]
theorem InputHistory.sub_apply {τ : ℝ} {m : ℕ} (φ ψ : InputHistory τ m) (θ : Ico (-τ) 0) :
    (φ - ψ) θ = φ θ - ψ θ := by rfl

@[simp, grind =]
theorem InputHistory.neg_apply {τ : ℝ} {m : ℕ} (φ : InputHistory τ m) (θ : Ico (-τ) 0) :
    (-φ) θ = -φ θ := by rfl

@[simp, grind =]
theorem InputHistory.smul_apply {τ : ℝ} {m : ℕ} (c : ℝ) (φ : InputHistory τ m) (θ : Ico (-τ) 0) :
    (c • φ) θ = c • φ θ := by rfl

theorem InputHistory.norm_coe_le_norm {τ : ℝ} {m : ℕ} (φ : InputHistory τ m) (θ : Ico (-τ) 0) :
    ‖φ θ‖ ≤ ‖φ‖ :=
  BoundedContinuousFunction.norm_coe_le_norm
    (φ : WithDiscreteTopology (Ico (-τ) 0) →ᵇ Input m) (WithTopology.toTopology ⊥ θ)

theorem InputHistory.norm_le {τ : ℝ} {m : ℕ} {φ : InputHistory τ m} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ θ : Ico (-τ) 0, ‖φ θ‖ ≤ C) : ‖φ‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).mpr fun θ ↦ h θ.ofTopology

theorem InputHistory.aeContinuous {τ : ℝ} {m : ℕ} (φ : InputHistory τ m) :
    ∀ᵐ θ : Ico (-τ) 0, ContinuousAt φ θ := by
  have h : ∀ᵐ θ : Ico (-τ) 0, ContinuousAt φ θ := φ.2
  exact h

/-- Extension of an input history `φ : InputHistory τ m` by `0` outside `[-\tau, 0)`. -/
noncomputable def historyEval (τ : ℝ) {m : ℕ} (φ : InputHistory τ m) (r : ℝ) : Input m :=
  if hr : r ∈ Ico (-τ) 0 then φ ⟨r, hr⟩ else 0

theorem historyEval_def (τ : ℝ) {m : ℕ} (φ : InputHistory τ m) (r : ℝ) :
    historyEval τ φ r = if hr : r ∈ Ico (-τ) 0 then φ ⟨r, hr⟩ else 0 := by rfl

@[simp]
theorem historyEval_of_mem {τ : ℝ} {m : ℕ} (φ : InputHistory τ m) {r : ℝ}
    (hr : r ∈ Ico (-τ) 0) : historyEval τ φ r = φ ⟨r, hr⟩ := by
  rw [historyEval_def]; exact dite_eq_left hr

@[simp]
theorem historyEval_of_notMem {τ : ℝ} {m : ℕ} (φ : InputHistory τ m) {r : ℝ}
    (hr : r ∉ Ico (-τ) 0) : historyEval τ φ r = 0 := by
  rw [historyEval_def]; exact dite_eq_right hr

theorem norm_historyEval_le (τ : ℝ) {m : ℕ} (φ : InputHistory τ m) (r : ℝ) :
    ‖historyEval τ φ r‖ ≤ ‖φ‖ := by
  by_cases hr : r ∈ Ico (-τ) 0
  · rw [historyEval_of_mem φ hr]; exact φ.norm_coe_le_norm ⟨r, hr⟩
  · rw [historyEval_of_notMem φ hr, norm_zero]; exact norm_nonneg φ

/-- Helper showing that a function on `ℝ` continuous a.e. on `Icc a b` is
`AEStronglyMeasurable` on `Icc a b`. -/
theorem aestronglyMeasurable_of_ae_continuousAt_Icc {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {u : ℝ → E} {a b : ℝ}
    (hu_cont : ∀ᵐ s ∂volume.restrict (Icc a b), ContinuousAt u s) :
    AEStronglyMeasurable u (volume.restrict (Icc a b)) := by
  classical
  let C : Set ℝ := {s | ContinuousAt u s}
  have hC_meas : MeasurableSet C := measurableSet_of_continuousAt u
  have hC_cont : ContinuousOn u C := fun _ hx ↦ hx.continuousWithinAt
  have hg_meas : Measurable (C.piecewise u (fun _ ↦ 0)) :=
    ContinuousOn.measurable_piecewise hC_cont continuousOn_const hC_meas
  have hae : u =ᵐ[volume.restrict (Icc a b)] C.piecewise u (fun _ ↦ 0) := by
    filter_upwards [hu_cont] with s hs
    exact (Set.piecewise_eq_of_mem C u (fun _ ↦ 0) hs).symm
  exact hg_meas.aemeasurable.congr hae.symm |>.aestronglyMeasurable

private lemma ae_continuousAt_add_const_ae {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E} {τ c : ℝ}
    (hu_cont : ∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s) :
    ∀ᵐ s : ℝ, -τ ≤ s + c → ContinuousAt (fun r ↦ u (r + c)) s := by
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hu_cont)
  let N' : Set ℝ := N ∩ Ici (-τ)
  have hN'_meas : MeasurableSet N' := hN_meas.inter measurableSet_Ici
  have hN'_null : volume N' = 0 := by rw [← Measure.restrict_apply hN_meas]; exact hN_null
  have hpre_null : volume ((fun r : ℝ ↦ r + c) ⁻¹' N') = 0 := by
    rw [(measurePreserving_add_right volume c).measure_preimage hN'_meas.nullMeasurableSet,
      hN'_null]
  have hae_not : ∀ᵐ s : ℝ, s ∉ (fun r : ℝ ↦ r + c) ⁻¹' N' := by
    rw [ae_iff]
    change volume {s | ¬ (s ∉ (fun r : ℝ ↦ r + c) ⁻¹' N')} = 0
    simp only [not_not]
    exact hpre_null
  filter_upwards [hae_not] with s hs_not hs_mem
  have hnotN : s + c ∉ N := fun hn ↦ hs_not ⟨hn, hs_mem⟩
  have hcu : ContinuousAt u (s + c) := by
    by_contra hnc
    exact hnotN (hN_sub hnc)
  exact ContinuousAt.comp (f := fun r : ℝ ↦ r + c) hcu (continuousAt_id.add continuousAt_const)

/-- Time-shifting an a.e. continuous function on `Ici (-τ)` by `-τ` yields an
`AEStronglyMeasurable` function on `Icc a b` for `0 ≤ a`. -/
theorem aestronglyMeasurable_sub_right_Icc {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {u : ℝ → E} {τ a b : ℝ}
    (ha : 0 ≤ a) (hu_cont : ∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s) :
    AEStronglyMeasurable (fun s ↦ u (s - τ)) (volume.restrict (Icc a b)) := by
  have hshift_cont : ∀ᵐ s ∂volume.restrict (Icc a b), ContinuousAt (fun r ↦ u (r - τ)) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_continuousAt_add_const_ae (c := -τ) hu_cont] with s hs_ae hs_icc
    exact hs_ae (by linarith [ha, hs_icc.1])
  exact aestronglyMeasurable_of_ae_continuousAt_Icc hshift_cont

/-- Every `historyEval τ φ` is `AEStronglyMeasurable` on `ℝ`. -/
theorem aestronglyMeasurable_historyEval (τ : ℝ) {m : ℕ} (φ : InputHistory τ m) :
    AEStronglyMeasurable (historyEval τ φ) volume := by
  classical
  have hemb : MeasurableEmbedding (Subtype.val : Ico (-τ) 0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_null⟩ := exists_measurable_superset_of_null
    (ae_iff.mp φ.aeContinuous)
  let N : Set ℝ := {-τ} ∪ Subtype.val '' N₀
  have hN_meas : MeasurableSet N :=
    (measurableSet_singleton (-τ)).union (hemb.measurableSet_image.mpr hN₀_meas)
  have hN_null : volume N = 0 := by
    refine le_antisymm ?_ bot_le
    have himg : volume (Subtype.val '' N₀) = (volume : Measure (Ico (-τ) 0)) N₀ := by
      rw [Measure.Subtype.volume_def, hemb.comap_apply]
    calc volume N
      _ ≤ volume ({-τ} : Set ℝ) + volume (Subtype.val '' N₀) := measure_union_le _ _
      _ = 0 + (volume : Measure (Ico (-τ) 0)) N₀ := by rw [measure_singleton, himg]
      _ = 0 := by rw [zero_add, hN₀_null]
  let S : Set ℝ := Ioo (-τ) 0 \ N
  have hS_meas : MeasurableSet S := measurableSet_Ioo.diff hN_meas
  have hS_cont : ContinuousOn (historyEval τ φ) S := by
    intro r hr
    have hr_ico : r ∈ Ico (-τ) 0 := Ioo_subset_Ico_self hr.1
    have hr_notN₀ : (⟨r, hr_ico⟩ : Ico (-τ) 0) ∉ N₀ := fun hmem ↦
      hr.2 (Or.inr ⟨⟨r, hr_ico⟩, hmem, rfl⟩)
    have hcont_sub : ContinuousAt φ ⟨r, hr_ico⟩ := by
      by_contra hnc
      exact hr_notN₀ (hN₀_sub hnc)
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont_sub ε hε
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hr.1)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
    have hy_ioo : y ∈ Ioo (-τ) 0 := hball₂ (mem_ball_iff_norm.mpr
      ((mem_ball_iff_norm.mp hy).trans_le (min_le_right _ _)))
    have hy_ico : y ∈ Ico (-τ) 0 := Ioo_subset_Ico_self hy_ioo
    rw [historyEval_of_mem φ hy_ico, historyEval_of_mem φ hr_ico]
    exact hball₁ (lt_of_le_of_lt le_rfl ((mem_ball_iff_norm.mp hy).trans_le (min_le_left _ _)))
  have hg_meas : Measurable (S.piecewise (historyEval τ φ) (fun _ ↦ 0)) :=
    ContinuousOn.measurable_piecewise hS_cont continuousOn_const hS_meas
  have hae : historyEval τ φ =ᵐ[volume] S.piecewise (historyEval τ φ) (fun _ ↦ 0) := by
    rw [EventuallyEq, ae_iff]
    refine le_antisymm ?_ bot_le
    calc volume {r | historyEval τ φ r ≠ S.piecewise (historyEval τ φ) (fun _ ↦ 0) r}
      _ ≤ volume N := measure_mono fun r hr ↦ by
          by_contra hrN
          by_cases hioo : r ∈ Ioo (-τ) 0
          · exact hr (Set.piecewise_eq_of_mem S (historyEval τ φ) (fun _ ↦ 0) ⟨hioo, hrN⟩).symm
          · have hne : r ≠ -τ := fun h ↦ hrN (Or.inl h)
            have hnot_ico : r ∉ Ico (-τ) 0 := fun h ↦
              hioo ⟨lt_of_le_of_ne h.1 (Ne.symm hne), h.2⟩
            have hnot_S : r ∉ S := fun h ↦ hioo h.1
            rw [Set.mem_ofPred_eq] at hr
            rw [Set.piecewise_eq_of_notMem S (historyEval τ φ) (fun _ ↦ 0) hnot_S,
              historyEval_of_notMem φ hnot_ico] at hr
            exact hr rfl
      _ = 0 := hN_null
  exact hg_meas.aemeasurable.congr hae.symm |>.aestronglyMeasurable

/-- Auxiliary bounded continuous map on discrete `Ico (-τ) 0` representing `θ ↦ u (t + θ)`. -/
@[expose] noncomputable def rawHistoryMap (τ : ℝ) {m : ℕ} (u : ℝ → Input m) (t : ℝ)
    (h : ∃ C : ℝ, ∀ θ : Ico (-τ) 0, ‖u (t + θ)‖ ≤ C) :
    WithDiscreteTopology (Ico (-τ) 0) →ᵇ Input m :=
  ⟨⟨fun θ ↦ u (t + (θ.ofTopology : ℝ)), continuous_of_discreteTopology⟩, by
    obtain ⟨C, hC⟩ := h
    exact ⟨C + C, fun x y ↦
      (dist_le_norm_add_norm _ _).trans (add_le_add (hC x.ofTopology) (hC y.ofTopology))⟩⟩

/-- Time-shifted input history `u_t(θ) = u(t + θ)` for `θ ∈ [-τ, 0)`, defaulting to `0` when `u`
is not bounded and almost-everywhere continuous on `[t - τ, t)`. -/
noncomputable def historyShift (τ : ℝ) {m : ℕ} (u : ℝ → Input m) (t : ℝ) :
    InputHistory τ m :=
  @dite _ ((∃ C : ℝ, ∀ θ : Ico (-τ) 0, ‖u (t + θ)‖ ≤ C) ∧
      ∀ᵐ θ : Ico (-τ) 0, ContinuousAt (fun x : Ico (-τ) 0 ↦ u (t + x)) θ)
    (Classical.propDecidable _)
    (fun h ↦ ⟨rawHistoryMap τ u t h.1, h.2⟩)
    (fun _ ↦ 0)

theorem historyShift_def (τ : ℝ) {m : ℕ} (u : ℝ → Input m) (t : ℝ) :
    historyShift τ u t =
      @dite _ ((∃ C : ℝ, ∀ θ : Ico (-τ) 0, ‖u (t + θ)‖ ≤ C) ∧
          ∀ᵐ θ : Ico (-τ) 0, ContinuousAt (fun x : Ico (-τ) 0 ↦ u (t + x)) θ)
        (Classical.propDecidable _)
        (fun h ↦ ⟨rawHistoryMap τ u t h.1, h.2⟩)
        (fun _ ↦ 0) := by rfl

/-- Evaluation of `historyShift τ u t` for locally bounded, almost-everywhere continuous `u`. -/
theorem historyShift_apply {τ : ℝ} {m : ℕ} {u : ℝ → Input m}
    (hu_bd : ∀ T ≥ (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Ico (-τ) T, ‖u s‖ ≤ C)
    (hu_cont : ∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s)
    {t : ℝ} (ht : 0 ≤ t) (θ : Ico (-τ) 0) :
    historyShift τ u t θ = u (t + θ) := by
  have hbd : ∃ C : ℝ, ∀ x : Ico (-τ) 0, ‖u (t + x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hu_bd (t + 1) (by linarith)
    exact ⟨C, fun x ↦ hC (t + x) ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
  have hcont : ∀ᵐ x : Ico (-τ) 0, ContinuousAt (fun y : Ico (-τ) 0 ↦ u (t + y)) x := by
    have hemb : MeasurableEmbedding (Subtype.val : Ico (-τ) 0 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ico
    obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null
      (ae_iff.mp (ae_continuousAt_add_const_ae (c := t) hu_cont))
    have hpre_null : (volume : Measure (Ico (-τ) 0)) (Subtype.val ⁻¹' N) = 0 := by
      rw [Measure.Subtype.volume_def, hemb.comap_apply]
      exact le_antisymm ((measure_mono (image_preimage_subset _ _)).trans hN_null.le) bot_le
    have hae_not : ∀ᵐ x : Ico (-τ) 0, (x : ℝ) ∉ N := by
      have hset : {x : Ico (-τ) 0 | ¬ (x : ℝ) ∉ N} = Subtype.val ⁻¹' N := by ext x; simp
      rw [ae_iff, hset]
      exact hpre_null
    filter_upwards [hae_not] with x hx_not
    have hx_imp : -τ ≤ (x : ℝ) + t → ContinuousAt (fun r ↦ u (r + t)) (x : ℝ) := by
      by_contra hnc
      exact hx_not (hN_sub hnc)
    have hcu := hx_imp (by linarith [ht, x.2.1])
    have hcomp : (fun y : Ico (-τ) 0 ↦ u (t + y)) = (fun r : ℝ ↦ u (r + t)) ∘ Subtype.val := by
      ext y; simp only [Function.comp_def, add_comm]
    rw [hcomp]
    exact hcu.comp continuous_subtype_val.continuousAt
  rw [historyShift_def, dite_eq_left ⟨hbd, hcont⟩]
  rfl

theorem historyEval_historyShift {τ : ℝ} {m : ℕ} {u : ℝ → Input m}
    (hu_bd : ∀ T ≥ (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Ico (-τ) T, ‖u s‖ ≤ C)
    (hu_cont : ∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ico 0 τ) :
    historyEval τ (historyShift τ u t) (s - τ) = u (t + s - τ) := by
  have hs' : s - τ ∈ Ico (-τ) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [historyEval_of_mem _ hs', historyShift_apply hu_bd hu_cont ht ⟨s - τ, hs'⟩, add_sub_assoc]

end InputHistorySpace

/-! ## 2. Predictor Semi-Flow $\Psi$ -/

section PredictorFlow

/-- Predictor semi-flow $\Psi(\vartheta, t, x, u_t)$ over $\vartheta \in [0, \tau]$ for the
forced ODE $\dot{y}(s) = f(t+s, y(s)) + g(t+s, y(s)) u_t(s-\tau)$ with $y(0) = x$. -/
noncomputable def predictorFlow {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (τ ϑ t : ℝ) (x : State n) (η : InputHistory τ m) : State n :=
  @dite _ (∃ γ : ℝ → State n, ContinuousOn γ (Icc 0 τ) ∧
      ∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r,
        (f (t + s) (γ s) + g (t + s) (γ s) (historyEval τ η (s - τ))))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h ϑ) (fun _ ↦ x)

theorem predictorFlow_def {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (τ ϑ t : ℝ) (x : State n) (η : InputHistory τ m) :
    predictorFlow f g τ ϑ t x η =
      @dite _ (∃ γ : ℝ → State n, ContinuousOn γ (Icc 0 τ) ∧
          ∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r,
            (f (t + s) (γ s) + g (t + s) (γ s) (historyEval τ η (s - τ))))
        (Classical.propDecidable _) (fun h ↦ Classical.choose h ϑ) (fun _ ↦ x) := by rfl

/-- At `τ = 0`, `predictorFlow f g 0 0 t x η` reduces to `x`. -/
@[simp]
theorem predictorFlow_zero {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (t : ℝ) (x : State n) (η : InputHistory 0 m) :
    predictorFlow f g 0 0 t x η = x := by
  rw [predictorFlow_def]
  by_cases h : ∃ γ : ℝ → State n, ContinuousOn γ (Icc 0 0) ∧
      ∀ r ∈ Icc 0 0, γ r = x + ∫ s in (0 : ℝ)..r,
        (f (t + s) (γ s) + g (t + s) (γ s) (historyEval 0 η (s - 0)))
  · rw [dite_eq_left h]
    simpa only [intervalIntegral.integral_same, add_zero] using
      (Classical.choose_spec h).2 0 ⟨le_rfl, le_rfl⟩
  · rw [dite_eq_right h]

/-- Uniqueness of continuous solutions to the forced predictor integral equation. -/
theorem predictorFlow_eqOn_of_eq {n m : ℕ} {f : ℝ → State n → State n}
    {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {τ t : ℝ} (hτ : 0 ≤ τ) {x : State n} {η : InputHistory τ m} {γ₁ γ₂ : ℝ → State n}
    (hγ₁_cont : ContinuousOn γ₁ (Icc 0 τ)) (hγ₂_cont : ContinuousOn γ₂ (Icc 0 τ))
    (hγ₁_eq : ∀ r ∈ Icc 0 τ, γ₁ r = x + ∫ s in (0 : ℝ)..r,
      (f (t + s) (γ₁ s) + g (t + s) (γ₁ s) (historyEval τ η (s - τ))))
    (hγ₂_eq : ∀ r ∈ Icc 0 τ, γ₂ r = x + ∫ s in (0 : ℝ)..r,
      (f (t + s) (γ₂ s) + g (t + s) (γ₂ s) (historyEval τ η (s - τ)))) :
    EqOn γ₁ γ₂ (Icc 0 τ) := by
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc.image_of_continuousOn hγ₁_cont).isBounded.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc.image_of_continuousOn hγ₂_cont).isBounded.exists_norm_le
  let R : ℝ := max (max R₁ R₂) 0
  let Kset : Set (ℝ × State n) := Icc t (t + τ) ×ˢ closedBall (0 : State n) R
  have hK_comp : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨Lf, hLf⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK_comp
  obtain ⟨Lg, hLg⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK_comp
  let F_cut : ℝ → State n → State n := fun s z ↦
    let zc := TauCeti.radialRetraction R z
    f (t + s) zc + g (t + s) zc (historyEval τ η (s - τ))
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hzc_mem : ∀ z : State n, TauCeti.radialRetraction R z ∈ closedBall (0 : State n) R :=
    fun z ↦ TauCeti.radialRetraction_mem_closedBall hR_nn z
  let K : ℝ := 2 * ((Lf : ℝ) + (Lg : ℝ) * ‖η‖)
  have hK_nn : 0 ≤ K := by positivity
  have hF_cara : ODE.IsCaratheodoryLipschitzOn F_cut 0 τ (fun _ ↦ K) := by
    refine ⟨hτ, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hK_nn, fun z ↦ ?_, ?_, ?_⟩
    · have hf_cont : ContinuousOn (fun s ↦ f (t + s) (TauCeti.radialRetraction R z)) (Icc 0 τ) :=
        hf.continuous.comp_continuousOn
          ((continuous_const.add continuous_id).continuousOn.prodMk continuousOn_const)
      have hg_cont : ContinuousOn (fun s ↦ g (t + s) (TauCeti.radialRetraction R z)) (Icc 0 τ) :=
        hg.continuous.comp_continuousOn
          ((continuous_const.add continuous_id).continuousOn.prodMk continuousOn_const)
      have hu_meas : AEStronglyMeasurable (fun s : ℝ ↦ historyEval τ η (s - τ))
          (volume.restrict (Icc 0 τ)) :=
        (aestronglyMeasurable_historyEval τ η).comp_measurePreserving
          (measurePreserving_sub_right volume τ) |>.restrict
      exact (hf_cont.aestronglyMeasurable measurableSet_Icc).add
        (((continuous_fst : Continuous fun p : (Input m →L[ℝ] State n) × Input m ↦ p.1).clm_apply
          continuous_snd).comp_aestronglyMeasurable
          ((hg_cont.aestronglyMeasurable measurableSet_Icc).prodMk hu_meas))
    · have hf0_cont : ContinuousOn (fun s ↦ f (t + s) (TauCeti.radialRetraction R 0)) (Icc 0 τ) :=
        hf.continuous.comp_continuousOn
          ((continuous_const.add continuous_id).continuousOn.prodMk continuousOn_const)
      have hg0_cont : ContinuousOn (fun s ↦ g (t + s) (TauCeti.radialRetraction R 0)) (Icc 0 τ) :=
        hg.continuous.comp_continuousOn
          ((continuous_const.add continuous_id).continuousOn.prodMk continuousOn_const)
      obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg0_cont
      have hu_meas : AEStronglyMeasurable (fun s : ℝ ↦ historyEval τ η (s - τ))
          (volume.restrict (Icc 0 τ)) :=
        (aestronglyMeasurable_historyEval τ η).comp_measurePreserving
          (measurePreserving_sub_right volume τ) |>.restrict
      have hg0_int : IntegrableOn (fun s ↦ g (t + s) (TauCeti.radialRetraction R 0)
          (historyEval τ η (s - τ))) (Icc 0 τ) := by
        refine IntegrableOn.of_bound measure_Icc_lt_top
          (((continuous_fst : Continuous fun p : (Input m →L[ℝ] State n) × Input m ↦ p.1).clm_apply
            continuous_snd).comp_aestronglyMeasurable
            ((hg0_cont.aestronglyMeasurable measurableSet_Icc).prodMk hu_meas))
          (max Mg 0 * ‖η‖) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        calc ‖g (t + s) (TauCeti.radialRetraction R 0) (historyEval τ η (s - τ))‖
          _ ≤ ‖g (t + s) (TauCeti.radialRetraction R 0)‖ * ‖historyEval τ η (s - τ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ max Mg 0 * ‖η‖ :=
              mul_le_mul ((hMg s hs).trans (le_max_left _ _)) (norm_historyEval_le τ η (s - τ))
                (norm_nonneg _) (le_max_right _ _)
      exact hf0_cont.integrableOn_Icc.add hg0_int
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun s hs y z ↦ ?_
      have hts : t + s ∈ Icc t (t + τ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hyK : (t + s, TauCeti.radialRetraction R y) ∈ Kset := ⟨hts, hzc_mem y⟩
      have hzK : (t + s, TauCeti.radialRetraction R z) ∈ Kset := ⟨hts, hzc_mem z⟩
      have hret : ‖TauCeti.radialRetraction R y - TauCeti.radialRetraction R z‖ ≤ 2 * ‖y - z‖ := by
        simpa only [dist_eq_norm, NNReal.coe_ofNat] using
          (TauCeti.lipschitzWith_radialRetraction hR_nn).dist_le_mul y z
      have hdist_pair : dist (t + s, TauCeti.radialRetraction R y)
          (t + s, TauCeti.radialRetraction R z) ≤ 2 * ‖y - z‖ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
        exact hret
      have hdf : ‖f (t + s) (TauCeti.radialRetraction R y) -
          f (t + s) (TauCeti.radialRetraction R z)‖ ≤ 2 * (Lf : ℝ) * ‖y - z‖ := by
        have h1 := (hLf.dist_le_mul _ hyK _ hzK).trans
          (mul_le_mul_of_nonneg_left hdist_pair Lf.coe_nonneg)
        rw [dist_eq_norm] at h1
        change ‖f (t + s) (TauCeti.radialRetraction R y) -
          f (t + s) (TauCeti.radialRetraction R z)‖ ≤ (Lf : ℝ) * (2 * ‖y - z‖) at h1
        linarith
      have hdg : ‖(g (t + s) (TauCeti.radialRetraction R y) -
          g (t + s) (TauCeti.radialRetraction R z)) (historyEval τ η (s - τ))‖ ≤
          2 * (Lg : ℝ) * ‖η‖ * ‖y - z‖ := by
        have h1 := (hLg.dist_le_mul _ hyK _ hzK).trans
          (mul_le_mul_of_nonneg_left hdist_pair Lg.coe_nonneg)
        rw [dist_eq_norm] at h1
        calc ‖(g (t + s) (TauCeti.radialRetraction R y) -
              g (t + s) (TauCeti.radialRetraction R z)) (historyEval τ η (s - τ))‖
          _ ≤ ‖g (t + s) (TauCeti.radialRetraction R y) -
                g (t + s) (TauCeti.radialRetraction R z)‖ * ‖historyEval τ η (s - τ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ((Lg : ℝ) * (2 * ‖y - z‖)) * ‖η‖ :=
              mul_le_mul h1 (norm_historyEval_le τ η (s - τ)) (norm_nonneg _)
                (mul_nonneg Lg.coe_nonneg (mul_nonneg zero_le_two (norm_nonneg _)))
          _ = 2 * (Lg : ℝ) * ‖η‖ * ‖y - z‖ := by ring
      calc ‖F_cut s y - F_cut s z‖
        _ = ‖(f (t + s) (TauCeti.radialRetraction R y) -
              f (t + s) (TauCeti.radialRetraction R z)) +
              (g (t + s) (TauCeti.radialRetraction R y) -
                g (t + s) (TauCeti.radialRetraction R z)) (historyEval τ η (s - τ))‖ := by
            simp only [F_cut, sub_apply]; abel_nf
        _ ≤ ‖f (t + s) (TauCeti.radialRetraction R y) -
              f (t + s) (TauCeti.radialRetraction R z)‖ +
            ‖(g (t + s) (TauCeti.radialRetraction R y) -
              g (t + s) (TauCeti.radialRetraction R z)) (historyEval τ η (s - τ))‖ :=
            norm_add_le _ _
        _ ≤ 2 * (Lf : ℝ) * ‖y - z‖ + 2 * (Lg : ℝ) * ‖η‖ * ‖y - z‖ := add_le_add hdf hdg
        _ = K * ‖y - z‖ := by dsimp only [K]; ring
  have hsol_cut : ∀ {γ : ℝ → State n}, (∀ r ∈ Icc 0 τ, ‖γ r‖ ≤ R) →
      (∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r,
        (f (t + s) (γ s) + g (t + s) (γ s) (historyEval τ η (s - τ)))) →
      ∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r, F_cut s (γ s) := by
    intro γ hγR hγ_eq r hr
    rw [hγ_eq r hr]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      have hsIcc : s ∈ Icc 0 τ := Icc_subset_Icc_right hr.2 (by rwa [uIcc_of_le hr.1] at hs)
      dsimp only [F_cut]
      rw [TauCeti.radialRetraction_of_norm_le (hγR s hsIcc)]
  have heq1 := hF_cara.eqOn_forwardSol_of_eq_add_intervalIntegral hγ₁_cont
    (hsol_cut (fun r hr ↦ (hR₁ _ (mem_image_of_mem _ hr)).trans
      ((le_max_left _ _).trans (le_max_left _ _))) hγ₁_eq)
  have heq2 := hF_cara.eqOn_forwardSol_of_eq_add_intervalIntegral hγ₂_cont
    (hsol_cut (fun r hr ↦ (hR₂ _ (mem_image_of_mem _ hr)).trans
      ((le_max_right _ _).trans (le_max_left _ _))) hγ₂_eq)
  intro r hr
  exact (heq1 hr).trans (heq2 hr).symm

/-- Uniqueness of continuous solutions to the forced predictor integral equation, identifying
`predictorFlow` with any continuous integral solution on `Icc 0 τ`. -/
theorem predictorFlow_eq_of_eq {n m : ℕ} {f : ℝ → State n → State n}
    {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {τ t : ℝ} (hτ : 0 ≤ τ) {x : State n} {η : InputHistory τ m} {γ : ℝ → State n}
    (hγ_cont : ContinuousOn γ (Icc 0 τ))
    (hγ_eq : ∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r,
      (f (t + s) (γ s) + g (t + s) (γ s) (historyEval τ η (s - τ))))
    {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 τ) :
    predictorFlow f g τ ϑ t x η = γ ϑ := by
  have hex : ∃ γ' : ℝ → State n, ContinuousOn γ' (Icc 0 τ) ∧
      ∀ r ∈ Icc 0 τ, γ' r = x + ∫ s in (0 : ℝ)..r,
        (f (t + s) (γ' s) + g (t + s) (γ' s) (historyEval τ η (s - τ))) := ⟨γ, hγ_cont, hγ_eq⟩
  rw [predictorFlow_def, dite_eq_left hex]
  exact predictorFlow_eqOn_of_eq hf hg hτ (Classical.choose_spec hex).1 hγ_cont
    (Classical.choose_spec hex).2 hγ_eq hϑ

/-- Existence of a continuous solution on `[0, τ]` to the forced predictor ODE when `f` and `g`
are globally Lipschitz in state on `[t, t + τ]`. -/
theorem exists_predictorFlow_sol_of_lipschitz {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) {Lf Lg : ℝ≥0}
    (hf_lip : ∀ s ∈ Icc t (t + τ), LipschitzWith Lf (f s))
    (hg_lip : ∀ s ∈ Icc t (t + τ), LipschitzWith Lg (g s))
    (x : State n) (η : InputHistory τ m) :
    ∃ γ : ℝ → State n, ContinuousOn γ (Icc 0 τ) ∧
      ∀ r ∈ Icc 0 τ, γ r = x + ∫ s in (0 : ℝ)..r,
        (f (t + s) (γ s) + g (t + s) (γ s) (historyEval τ η (s - τ))) := by
  let F : ℝ → State n → State n := fun s z ↦
    f (t + s) z + g (t + s) z (historyEval τ η (s - τ))
  let K : ℝ := (Lf : ℝ) + (Lg : ℝ) * ‖η‖
  have hK_nn : 0 ≤ K := by positivity
  have hu_meas : AEStronglyMeasurable (fun s : ℝ ↦ historyEval τ η (s - τ))
      (volume.restrict (Icc 0 τ)) :=
    (aestronglyMeasurable_historyEval τ η).comp_measurePreserving
      (measurePreserving_sub_right volume τ) |>.restrict
  have hF_cara : ODE.IsCaratheodoryLipschitzOn F 0 τ (fun _ ↦ K) := by
    refine ⟨hτ, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hK_nn, fun z ↦ ?_, ?_, ?_⟩
    · have hf_cont : ContinuousOn (fun s ↦ f (t + s) z) (Icc 0 τ) :=
        hf.continuous.comp_continuousOn
          ((continuous_const.add continuous_id).continuousOn.prodMk continuousOn_const)
      have hg_cont : ContinuousOn (fun s ↦ g (t + s) z) (Icc 0 τ) :=
        hg.continuous.comp_continuousOn
          ((continuous_const.add continuous_id).continuousOn.prodMk continuousOn_const)
      exact (hf_cont.aestronglyMeasurable measurableSet_Icc).add
        (((continuous_fst : Continuous fun p : (Input m →L[ℝ] State n) × Input m ↦ p.1).clm_apply
          continuous_snd).comp_aestronglyMeasurable
          ((hg_cont.aestronglyMeasurable measurableSet_Icc).prodMk hu_meas))
    · have hf0_cont : ContinuousOn (fun s ↦ f (t + s) 0) (Icc 0 τ) :=
        hf.continuous.comp_continuousOn
          ((continuous_const.add continuous_id).continuousOn.prodMk continuousOn_const)
      have hg0_cont : ContinuousOn (fun s ↦ g (t + s) 0) (Icc 0 τ) :=
        hg.continuous.comp_continuousOn
          ((continuous_const.add continuous_id).continuousOn.prodMk continuousOn_const)
      obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg0_cont
      have hg0_int : IntegrableOn (fun s ↦ g (t + s) 0 (historyEval τ η (s - τ))) (Icc 0 τ) := by
        refine IntegrableOn.of_bound measure_Icc_lt_top
          (((continuous_fst : Continuous fun p : (Input m →L[ℝ] State n) × Input m ↦ p.1).clm_apply
            continuous_snd).comp_aestronglyMeasurable
            ((hg0_cont.aestronglyMeasurable measurableSet_Icc).prodMk hu_meas))
          (max Mg 0 * ‖η‖) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        calc ‖g (t + s) 0 (historyEval τ η (s - τ))‖
          _ ≤ ‖g (t + s) 0‖ * ‖historyEval τ η (s - τ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ max Mg 0 * ‖η‖ :=
              mul_le_mul ((hMg s hs).trans (le_max_left _ _)) (norm_historyEval_le τ η (s - τ))
                (norm_nonneg _) (le_max_right _ _)
      exact hf0_cont.integrableOn_Icc.add hg0_int
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun s hs y z ↦ ?_
      have hts : t + s ∈ Icc t (t + τ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdf : ‖f (t + s) y - f (t + s) z‖ ≤ (Lf : ℝ) * ‖y - z‖ := by
        simpa only [dist_eq_norm] using (hf_lip (t + s) hts).dist_le_mul y z
      have hdg : ‖(g (t + s) y - g (t + s) z) (historyEval τ η (s - τ))‖ ≤
          (Lg : ℝ) * ‖η‖ * ‖y - z‖ := by
        have h1 : ‖g (t + s) y - g (t + s) z‖ ≤ (Lg : ℝ) * ‖y - z‖ := by
          simpa only [dist_eq_norm] using (hg_lip (t + s) hts).dist_le_mul y z
        calc ‖(g (t + s) y - g (t + s) z) (historyEval τ η (s - τ))‖
          _ ≤ ‖g (t + s) y - g (t + s) z‖ * ‖historyEval τ η (s - τ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ((Lg : ℝ) * ‖y - z‖) * ‖η‖ :=
              mul_le_mul h1 (norm_historyEval_le τ η (s - τ)) (norm_nonneg _)
                (mul_nonneg Lg.coe_nonneg (norm_nonneg _))
          _ = (Lg : ℝ) * ‖η‖ * ‖y - z‖ := by ring
      calc ‖F s y - F s z‖
        _ = ‖(f (t + s) y - f (t + s) z) +
              (g (t + s) y - g (t + s) z) (historyEval τ η (s - τ))‖ := by
            simp only [F, sub_apply]; abel_nf
        _ ≤ ‖f (t + s) y - f (t + s) z‖ +
            ‖(g (t + s) y - g (t + s) z) (historyEval τ η (s - τ))‖ := norm_add_le _ _
        _ ≤ (Lf : ℝ) * ‖y - z‖ + (Lg : ℝ) * ‖η‖ * ‖y - z‖ := add_le_add hdf hdg
        _ = K * ‖y - z‖ := by dsimp only [K]; ring
  exact ⟨hF_cara.forwardSol x, hF_cara.continuousOn_forwardSol x,
    fun r hr ↦ hF_cara.forwardSol_eq_add_intervalIntegral x r hr⟩

/-- Integral equation satisfied by `predictorFlow f g τ · t x η` on `[0, τ]`. -/
theorem predictorFlow_eq_add_intervalIntegral {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} {Lf Lg : ℝ≥0}
    (hf_lip : ∀ s ∈ Icc t (t + τ), LipschitzWith Lf (f s))
    (hg_lip : ∀ s ∈ Icc t (t + τ), LipschitzWith Lg (g s))
    (x : State n) (η : InputHistory τ m)
    {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 τ) :
    predictorFlow f g τ ϑ t x η = x + ∫ s in (0 : ℝ)..ϑ,
      (f (t + s) (predictorFlow f g τ s t x η) +
        g (t + s) (predictorFlow f g τ s t x η) (historyEval τ η (s - τ))) := by
  obtain ⟨γ, hγ_cont, hγ_eq⟩ :=
    exists_predictorFlow_sol_of_lipschitz hf hg hτ t hf_lip hg_lip x η
  rw [predictorFlow_eq_of_eq hf hg hτ hγ_cont hγ_eq hϑ, hγ_eq ϑ hϑ]
  congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    have hs' : s ∈ Icc 0 τ := Icc_subset_Icc_right hϑ.2 (by rwa [uIcc_of_le hϑ.1] at hs)
    rw [predictorFlow_eq_of_eq hf hg hτ hγ_cont hγ_eq hs']

private lemma integrableOn_delayed_rhs {n m : ℕ} {f : ℝ → State n → State n}
    {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {τ : ℝ} (hτ : 0 < τ) {u : ℝ → Input m}
    (hu_bd : ∀ T ≥ (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Ico (-τ) T, ‖u s‖ ≤ C)
    (hu_cont : ∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s)
    {x : ℝ → State n} (hx_cont : ContinuousOn x (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun s ↦ f s (x s) + g s (x s) (u (s - τ))) (Icc 0 T) := by
  have hf_cont : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 T) :=
    hf.continuous.comp_continuousOn (continuousOn_id.prodMk (hx_cont.mono Icc_subset_Ici_self))
  have hg_cont : ContinuousOn (fun s ↦ g s (x s)) (Icc 0 T) :=
    hg.continuous.comp_continuousOn (continuousOn_id.prodMk (hx_cont.mono Icc_subset_Ici_self))
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  obtain ⟨Mu, hMu⟩ := hu_bd (T + 1) (by linarith)
  have hu_meas : AEStronglyMeasurable (fun s ↦ u (s - τ)) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_sub_right_Icc le_rfl hu_cont
  have hgu_int : IntegrableOn (fun s ↦ g s (x s) (u (s - τ))) (Icc 0 T) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top
      (((continuous_fst : Continuous fun p : (Input m →L[ℝ] State n) × Input m ↦ p.1).clm_apply
        continuous_snd).comp_aestronglyMeasurable
        ((hg_cont.aestronglyMeasurable measurableSet_Icc).prodMk hu_meas))
      (max Mg 0 * max Mu 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsu : s - τ ∈ Ico (-τ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2, hτ]⟩
    calc ‖g s (x s) (u (s - τ))‖
      _ ≤ ‖g s (x s)‖ * ‖u (s - τ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max Mg 0 * max Mu 0 :=
          mul_le_mul ((hMg s hs).trans (le_max_left _ _))
            ((hMu (s - τ) hsu).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  exact hf_cont.integrableOn_Icc.add hgu_int

/-- Along any delayed trajectory `x` solving `x'(t) = f(t, x(t)) + g(t, x(t)) u(t - τ)` with
locally bounded, a.e.-continuous control `u`, `x(t + ϑ) = predictorFlow f g τ ϑ t (x t) (u_t)`
for all `t ≥ 0` and `ϑ ∈ [0, τ]`. -/
theorem trajectory_eq_predictorFlow {n m : ℕ} {f : ℝ → State n → State n}
    {g : ℝ → State n → (Input m →L[ℝ] State n)}
    (hf : LocallyLipschitz (uncurry f)) (hg : LocallyLipschitz (uncurry g))
    {τ : ℝ} (hτ : 0 < τ) {u : ℝ → Input m}
    (hu_bd : ∀ T ≥ (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Ico (-τ) T, ‖u s‖ ≤ C)
    (hu_cont : ∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s)
    {x : ℝ → State n}
    (hx_sol : IsCaratheodorySol (fun s z ↦ f s z + g s z (u (s - τ))) x)
    {t : ℝ} (ht : 0 ≤ t) {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 τ) :
    x (t + ϑ) = predictorFlow f g τ ϑ t (x t) (historyShift τ u t) := by
  have hint : ∀ T ≥ (0 : ℝ), IntegrableOn
      (fun s ↦ f s (x s) + g s (x s) (u (s - τ))) (Icc 0 T) :=
    fun T hT ↦ integrableOn_delayed_rhs hf hg hτ hu_bd hu_cont hx_sol.continuousOn hT
  let γ : ℝ → State n := fun r ↦ x (t + r)
  have hγ_cont : ContinuousOn γ (Icc 0 τ) :=
    hx_sol.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      (fun r hr ↦ add_nonneg ht hr.1)
  have hγ_eq : ∀ r ∈ Icc 0 τ, γ r = x t + ∫ s in (0 : ℝ)..r,
      (f (t + s) (γ s) + g (t + s) (γ s)
        (historyEval τ (historyShift τ u t) (s - τ))) := by
    intro r hr
    have hshift_sol := hx_sol.shift ht hint
    have h1 := hshift_sol.eq_add_intervalIntegral hr.1
    rw [zero_add, add_comm r t] at h1
    change x (t + r) = _
    rw [h1]
    congr 1
    have hae : ∀ᵐ s, s ∈ uIoc 0 r →
        f (s + t) (x (s + t)) + g (s + t) (x (s + t)) (u (s + t - τ)) =
        f (t + s) (γ s) + g (t + s) (γ s)
          (historyEval τ (historyShift τ u t) (s - τ)) := by
      have hne : ∀ᵐ s : ℝ, s ≠ τ := by
        have hset : {s : ℝ | ¬ s ≠ τ} = {τ} := by ext s; simp
        rw [ae_iff, hset, measure_singleton]
      filter_upwards [hne] with s hs_ne hs_uIoc
      rw [uIoc_of_le hr.1] at hs_uIoc
      have hs_ico : s ∈ Ico 0 τ :=
        ⟨hs_uIoc.1.le, lt_of_le_of_ne (hs_uIoc.2.trans hr.2) hs_ne⟩
      rw [add_comm s t, historyEval_historyShift hu_bd hu_cont ht hs_ico]
    exact intervalIntegral.integral_congr_ae hae
  exact (predictorFlow_eq_of_eq hf hg hτ.le hγ_cont hγ_eq hϑ).symm

end PredictorFlow

/-! ## 3. Delay CBFs and Predictor Safety Theorem -/

section DelayCBF

/-- Delay control barrier function condition with explicit extended class-$\mathcal{K}_\infty$
witness `α`. -/
def IsDelayCBFWith {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (τ : ℝ) (α : ℝ → ℝ) : Prop :=
  IsExtendedClassKInf α ∧
    ∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h, ∀ η : InputHistory τ m,
      let x_p := predictorFlow f g τ τ t x η
      ((-α (h x_p) : ℝ) : EReal) < supBarrierDeriv h f g (t + τ) x_p

/-- Function `h : State n → ℝ` is a **control barrier function (CBF)** for the time-delay
system `(f, g, τ)` if there exists $\alpha \in \mathcal{K}_{\infty}^{\rm e}$ such that
$\sup_{u \in \mathbb{R}^m} \dot{h}(t + \tau, x_{\rm p}, u) > -\alpha(h(x_{\rm p}))$
for all $t \ge 0$, $x \in \mathrm{safeSet}\, h$, and $u_t \in \mathcal{B}$. -/
def IsDelayCBF {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (τ : ℝ) : Prop :=
  ∃ α : ℝ → ℝ, IsDelayCBFWith h f g τ α

theorem isDelayCBFWith_def {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (τ : ℝ) (α : ℝ → ℝ) :
    IsDelayCBFWith h f g τ α = (IsExtendedClassKInf α ∧
      ∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h, ∀ η : InputHistory τ m,
        let x_p := predictorFlow f g τ τ t x η
        ((-α (h x_p) : ℝ) : EReal) < supBarrierDeriv h f g (t + τ) x_p) := by rfl

theorem isDelayCBF_def {n m : ℕ} (h : State n → ℝ)
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (τ : ℝ) :
    IsDelayCBF h f g τ = (∃ α : ℝ → ℝ, IsDelayCBFWith h f g τ α) := by rfl

@[simp, grind =]
theorem isDelayCBFWith_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {τ : ℝ} {α : ℝ → ℝ} :
    IsDelayCBFWith h f g τ α ↔ IsExtendedClassKInf α ∧
      ∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h, ∀ η : InputHistory τ m,
        let x_p := predictorFlow f g τ τ t x η
        ((-α (h x_p) : ℝ) : EReal) < supBarrierDeriv h f g (t + τ) x_p := by rfl

@[simp, grind =]
theorem isDelayCBF_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {τ : ℝ} :
    IsDelayCBF h f g τ ↔ ∃ α : ℝ → ℝ, IsDelayCBFWith h f g τ α := by rfl

/-- Closed-loop trajectory predicate for the input-delay system
$\dot{x}(t) = f(t, x(t)) + g(t, x(t)) u(t - \tau)$ with initial input history `u₀` on
$[-\tau, 0)$ and feedback controller $u(t) = k(t, x(t), u_t)$ for $t \ge 0$. -/
def IsDelayedClosedLoopTraj {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (τ : ℝ) (u₀ : InputHistory τ m) (k : ℝ → State n → InputHistory τ m → Input m)
    (x : ℝ → State n) (u : ℝ → Input m) : Prop :=
  (∀ θ : Ico (-τ) 0, u θ = u₀ θ) ∧
    (∀ T ≥ (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Ico (-τ) T, ‖u s‖ ≤ C) ∧
    (∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s) ∧
    (∀ t ≥ (0 : ℝ), u t = k t (x t) (historyShift τ u t)) ∧
    IsCaratheodorySol (fun t z ↦ f t z + g t z (u (t - τ))) x

theorem isDelayedClosedLoopTraj_def {n m : ℕ}
    (f : ℝ → State n → State n) (g : ℝ → State n → (Input m →L[ℝ] State n))
    (τ : ℝ) (u₀ : InputHistory τ m) (k : ℝ → State n → InputHistory τ m → Input m)
    (x : ℝ → State n) (u : ℝ → Input m) :
    IsDelayedClosedLoopTraj f g τ u₀ k x u =
      ((∀ θ : Ico (-τ) 0, u θ = u₀ θ) ∧
        (∀ T ≥ (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Ico (-τ) T, ‖u s‖ ≤ C) ∧
        (∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s) ∧
        (∀ t ≥ (0 : ℝ), u t = k t (x t) (historyShift τ u t)) ∧
        IsCaratheodorySol (fun t z ↦ f t z + g t z (u (t - τ))) x) := by rfl

@[simp, grind =]
theorem isDelayedClosedLoopTraj_iff {n m : ℕ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {τ : ℝ} {u₀ : InputHistory τ m} {k : ℝ → State n → InputHistory τ m → Input m}
    {x : ℝ → State n} {u : ℝ → Input m} :
    IsDelayedClosedLoopTraj f g τ u₀ k x u ↔
      (∀ θ : Ico (-τ) 0, u θ = u₀ θ) ∧
        (∀ T ≥ (0 : ℝ), ∃ C : ℝ, ∀ s ∈ Ico (-τ) T, ‖u s‖ ≤ C) ∧
        (∀ᵐ s ∂volume.restrict (Ici (-τ)), ContinuousAt u s) ∧
        (∀ t ≥ (0 : ℝ), u t = k t (x t) (historyShift τ u t)) ∧
        IsCaratheodorySol (fun t z ↦ f t z + g t z (u (t - τ))) x := by rfl

/-- **Predictor Feedback CBF Safety Theorem**:
For `0 < τ` and any $\alpha \in \mathcal{K}_{\infty}^{\rm e}$, any controller
`k : ℝ → State n → InputHistory τ m → Input m` satisfying
$\dot{h}(t + \tau, x_{\rm p}, k(t, x, u_t)) \ge -\alpha(h(x_{\rm p}))$ for all $t \ge 0$,
$x \in S$, and $u_t \in \mathcal{B}$ (where $x_{\rm p} = \Psi(\tau, t, x, u_t)$) renders $S$
forward invariant along closed-loop trajectories:
$(\forall t \in [0, \tau], x(t) \in S) \implies (\forall t \ge 0, x(t) \in S)$. -/
theorem safety_of_delay_cbf {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {τ : ℝ} {α : ℝ → ℝ} {k : ℝ → State n → InputHistory τ m → Input m}
    {u₀ : InputHistory τ m} {x : ℝ → State n} {u : ℝ → Input m}
    (hτ : 0 < τ) (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g))
    (hα : IsExtendedClassKInf α)
    (hk_cbf : ∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h, ∀ η : InputHistory τ m,
      -α (h (predictorFlow f g τ τ t x η)) ≤
        barrierDeriv h f g (t + τ) (predictorFlow f g τ τ t x η) (k t x η))
    (htraj : IsDelayedClosedLoopTraj f g τ u₀ k x u)
    (hx_init : ∀ t ∈ Icc 0 τ, x t ∈ safeSet h) :
    ∀ t ≥ (0 : ℝ), x t ∈ safeSet h := by
  rcases htraj with ⟨_, hu_bd, hu_cont, hu_fb, hx_sol⟩
  have hint : ∀ T ≥ (0 : ℝ), IntegrableOn
      (fun s ↦ f s (x s) + g s (x s) (u (s - τ))) (Icc 0 T) :=
    fun T hT ↦ integrableOn_delayed_rhs hf hg hτ hu_bd hu_cont hx_sol.continuousOn hT
  have hstep : ∀ N : ℕ, ∀ t ∈ Icc 0 (((N + 1 : ℕ) : ℝ) * τ), x t ∈ safeSet h := by
    intro N
    induction N with
    | zero =>
      simpa only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul] using hx_init
    | succ k_nat ih =>
      let T : ℝ := ((k_nat + 1 : ℕ) : ℝ) * τ
      have hT_nn : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) hτ.le
      have hk_ge : (1 : ℝ) ≤ ((k_nat + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k_nat
      have hτ_le_T : τ ≤ T := by
        simpa only [T, one_mul] using mul_le_mul_of_nonneg_right hk_ge hτ.le
      let y : ℝ → State n := fun r ↦ x (r + τ)
      let φ : ℝ → ℝ := fun r ↦ h (y r)
      have hy_sol : IsCaratheodorySol
          (fun r z ↦ f (r + τ) z + g (r + τ) z (u (r + τ - τ))) y := by
        simpa only [y] using hx_sol.shift hτ.le hint
      have hy_int : IntegrableOn
          (fun s ↦ f (s + τ) (y s) + g (s + τ) (y s) (u (s + τ - τ))) (Icc 0 T) := by
        have hcomp_eq : (fun s ↦ f (s + τ) (y s) + g (s + τ) (y s) (u (s + τ - τ))) =
            (fun r ↦ f r (x r) + g r (x r) (u (r - τ))) ∘ (fun s ↦ s + τ) := rfl
        rw [hcomp_eq]
        have hmp : MeasurePreserving (fun s : ℝ ↦ s + τ)
            (volume.restrict (Icc 0 T)) (volume.restrict (Icc τ (T + τ))) := by
          have hpre : (fun s : ℝ ↦ s + τ) ⁻¹' Icc τ (T + τ) = Icc 0 T := by
            ext s; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;>
              linarith [h.1, h.2]
          have h1 := (measurePreserving_add_right volume τ).restrict_preimage
            (s := Icc τ (T + τ)) measurableSet_Icc
          rwa [hpre] at h1
        exact hmp.integrable_comp_of_integrable
          ((hint (T + τ) (by linarith)).mono_set (Icc_subset_Icc_left hτ.le))
      have hφ_cont : ContinuousOn φ (Icc 0 T) :=
        hh.continuous.comp_continuousOn (hy_sol.continuousOn_Icc T)
      have hφ0 : 0 ≤ φ 0 := by
        change 0 ≤ h (x (0 + τ))
        rw [zero_add]
        exact mem_safeSet_iff.mp (ih τ ⟨hτ.le, hτ_le_T⟩)
      let φ' : ℝ → ℝ := fun s ↦ barrierDeriv h f g (s + τ) (y s) (k s (x s) (historyShift τ u s))
      have hftc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → φ b - φ a = ∫ s in a..b, φ' s := by
        intro a b ha hab hbT
        have hsub := hy_sol.comp_integral_eq_sub ha hab
          (hy_int.mono_set (Icc_subset_Icc_right hbT)) hh
        rw [hsub]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs_mem : s ∈ Icc 0 T :=
          (Icc_subset_Icc ha hbT) (by rwa [uIcc_of_le hab] at hs)
        have h1 : s + τ - τ = s := add_sub_cancel_right s τ
        dsimp only [φ']
        rw [h1, ← hu_fb s hs_mem.1, barrierDeriv_eq_fderiv]
      have hnonneg : ∀ s ∈ Icc 0 T, φ s < 0 → 0 ≤ φ' s := by
        intro s hs hφs
        have hxs : x s ∈ safeSet h := ih s hs
        have hxp : y s = predictorFlow f g τ τ s (x s) (historyShift τ u s) :=
          trajectory_eq_predictorFlow hf hg hτ hu_bd hu_cont hx_sol hs.1 ⟨hτ.le, le_rfl⟩
        have hcbf_s := hk_cbf s hs.1 (x s) hxs (historyShift τ u s)
        rw [← hxp] at hcbf_s
        have hneg_α : 0 < -α (φ s) := neg_pos.mpr (hα.neg_iff.mpr hφs)
        exact hneg_α.le.trans hcbf_s
      have hφ_nonneg := nonneg_of_last_exit_integral_nonneg hφ_cont hφ0 hftc hnonneg
      intro t ht
      rcases le_total t T with htT | hTt
      · exact ih t ⟨ht.1, htT⟩
      · let r : ℝ := t - τ
        have hr_mem : r ∈ Icc 0 T := by
          refine ⟨sub_nonneg.mpr (hτ_le_T.trans hTt), ?_⟩
          have hT_succ : (((k_nat + 1 + 1 : ℕ) : ℝ) * τ) = T + τ := by
            dsimp only [T]; push_cast; ring
          linarith [ht.2]
        have hrt : r + τ = t := sub_add_cancel t τ
        have hmem := hφ_nonneg r hr_mem
        dsimp only [φ, y] at hmem
        rwa [hrt, ← mem_safeSet_iff] at hmem
  intro t ht
  obtain ⟨N, hN⟩ := exists_nat_gt (t / τ)
  have hN' : t < (N : ℝ) * τ := (div_lt_iff₀ hτ).mp hN
  have hle : t ≤ (((N + 1 : ℕ) : ℝ) * τ) := by
    have h1 : (N : ℝ) * τ ≤ ((N + 1 : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hτ.le
    linarith
  exact hstep N t ⟨ht, hle⟩

/-- Same-$\alpha$ variant of `safety_of_delay_cbf`. -/
theorem safety_of_delay_cbfWith {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {τ : ℝ} {α : ℝ → ℝ} {k : ℝ → State n → InputHistory τ m → Input m}
    {u₀ : InputHistory τ m} {x : ℝ → State n} {u : ℝ → Input m}
    (hτ : 0 < τ) (hh : ContDiff ℝ 1 h) (hf : LocallyLipschitz (uncurry f))
    (hg : LocallyLipschitz (uncurry g)) (hcbf : IsDelayCBFWith h f g τ α)
    (hk_cbf : ∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h, ∀ η : InputHistory τ m,
      -α (h (predictorFlow f g τ τ t x η)) ≤
        barrierDeriv h f g (t + τ) (predictorFlow f g τ τ t x η) (k t x η))
    (htraj : IsDelayedClosedLoopTraj f g τ u₀ k x u)
    (hx_init : ∀ t ∈ Icc 0 τ, x t ∈ safeSet h) :
    ∀ t ≥ (0 : ℝ), x t ∈ safeSet h :=
  safety_of_delay_cbf hτ hh hf hg (isDelayCBFWith_iff.mp hcbf).1 hk_cbf htraj hx_init

/-- At `τ = 0`, `IsDelayCBFWith h f g 0 α` coincides with `IsCBFWith h f g α`. -/
theorem isDelayCBFWith_zero_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {α : ℝ → ℝ} :
    IsDelayCBFWith h f g 0 α ↔ IsCBFWith h f g α := by
  have hsub : Subsingleton (InputHistory 0 m) := ⟨fun φ ψ ↦ by
    apply InputHistory.ext
    intro θ
    exact absurd θ.2 (by simp)⟩
  simp only [isDelayCBFWith_iff, isCBFWith_iff, predictorFlow_zero, add_zero]
  exact ⟨fun ⟨hα, H⟩ ↦ ⟨hα, fun t ht x hx ↦ H t ht x hx 0⟩,
    fun ⟨hα, H⟩ ↦ ⟨hα, fun t ht x hx _ ↦ H t ht x hx⟩⟩

/-- At `τ = 0`, `IsDelayCBF h f g 0` coincides with `IsCBF h f g`. -/
theorem isDelayCBF_zero_iff {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)} :
    IsDelayCBF h f g 0 ↔ IsCBF h f g := by
  simp only [isDelayCBF_iff, isCBF_iff, isDelayCBFWith_zero_iff]

/-- Reduction of the delay CBF controller condition to the delay-free CBF condition at `τ = 0`. -/
theorem safety_delay_zero_reduction {n m : ℕ} {h : State n → ℝ}
    {f : ℝ → State n → State n} {g : ℝ → State n → (Input m →L[ℝ] State n)}
    {α : ℝ → ℝ} {k : ℝ → State n → InputHistory 0 m → Input m} :
    (∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h, ∀ η : InputHistory 0 m,
      -α (h (predictorFlow f g 0 0 t x η)) ≤
        barrierDeriv h f g (t + 0) (predictorFlow f g 0 0 t x η) (k t x η)) ↔
    (∀ t ≥ (0 : ℝ), ∀ x ∈ safeSet h,
      -α (h x) ≤ barrierDeriv h f g t x (k t x 0)) := by
  have hsub : Subsingleton (InputHistory 0 m) := ⟨fun φ ψ ↦ by
    apply InputHistory.ext
    intro θ
    exact absurd θ.2 (by simp)⟩
  simp only [predictorFlow_zero, add_zero]
  exact ⟨fun H t ht x hx ↦ H t ht x hx 0,
    fun H t ht x hx η ↦ Subsingleton.elim η 0 ▸ H t ht x hx⟩

end DelayCBF

end Papers.arxiv_2205_14567
