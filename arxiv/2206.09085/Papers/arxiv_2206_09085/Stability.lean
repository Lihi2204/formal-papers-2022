module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09085.LinearMPCImplementation
public import Papers.arxiv_2206_09085.NumericalIllustration
public import Papers.arxiv_2206_09085.StabilityDefs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Singleton Asymptotic Stability, Hybrid Feedback, and 2D Nonlinear Bridge

This module completes the stability theory and numerical illustration of Wu–Villanueva–Houska
(`arXiv:2206.09085`) under standard Lean axioms:

1. **Repaired singleton asymptotic stability and almost-sure convergence**:
   `summable_prob_targetNeighborhood_compl_singleton`, `tendsto_prob_targetNeighborhood_singleton`,
   `ae_tendsto_infDist_target_singleton`, `tendsto_mpcValue_ae_singleton`, and
   `isNeighborhoodAsympStable_singleton` establish neighborhood probability convergence,
   Borel–Cantelli almost-sure distance convergence to $Y^\star$, and value-function convergence.
2. **Hybrid feedback law stability and asymptotic convergence**:
   `closedLoopState_hybrid_of_invariant`, `isRobustlyStable_hybridFeedbackLaw`,
   `isNeighborhoodAsympStable_hybridFeedbackLaw`, and singleton specializations preserve robust
   and neighborhood asymptotic stability under switching to $K y$ inside an invariant target set.
3. **End-to-end 2D nonlinear numerical illustration bridge**:
   Connects `NumericalIllustration`, `LinearMPCImplementation`, and `LinearMPCCosts` via
   `illusInputDomain`, `illusAncillaryFamily`, `illusStageCost`, `illusTerminalCost`,
   `illus_proper_and_admissible`, `illus_mpcArgminSetState_eq`,
   `illus_onlineLinearMPCValue_eq_mpcValue`, `illusUniformWbar`, `illusNonlinearStep`, and the
   end-to-end stability theorems `illus_isRobustlyStable_singleton`,
   `illus_isNeighborhoodAsympStable_singleton`, and
   `illus_hybrid_isNeighborhoodAsympStable_singleton`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`), Section 3.4 (Theorem 4,
  `\label{thm::asympstability}`), Section 4.2 (Remark 9, `\label{rem::hybrid}`), and Section 4.4
  (2D nonlinear numerical illustration).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2206_09085

private theorem measureReal_orbit_eq_preimage {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (y₀ : ↥X) {μ : ↥X → ↥U} (hμ : Measurable μ) (ω_seq : ℕ → ProbSpace ↥W) (k : ℕ)
    {S : Set ↥X} (hS : MeasurableSet S) :
    ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀) μ hμ ω_seq k :
      ProbabilityMeasure ↥X) : Measure ↥X).real S =
      (pathMeasure ω_seq).real ((closedLoopState f μ y₀ k) ⁻¹' S) := by
  have hmap := map_closedLoopState_eq_measurableProbOrbit
    (continuous_of_lipschitzWith_triple hf) hμ y₀ ω_seq k
  rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply
    (measurable_closedLoopState (continuous_of_lipschitzWith_triple hf) hμ y₀ k) hS]

/-! ### 1. Repaired singleton asymptotic stability and almost-sure convergence -/

section SingletonAsymptoticStability

variable {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
  {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
  (hf : LipschitzWith K_f
    (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
  (ℱ : AncillaryFamily X U) (ω : ProbSpace ↥W) (N : ℕ)
  {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
  (hLM : IsProperStageTerminalCost ℱ L M)
  (hterm : IsAdmissibleTerminalCost f hf ℱ (singletonAmbiguity ω) L M)
  (hpd : IsPositiveDefiniteStageCost ℱ L
    (mpcArgminSetState f hf ℱ (singletonAmbiguity ω) (N + 1) L M))
include hterm hpd

/-- Summability of exit probabilities outside any $\varepsilon$-neighborhood of $Y^\star$ for
singleton disturbance ambiguity $\Omega = \{\omega\}$ under positive definiteness of `L`. -/
theorem summable_prob_targetNeighborhood_compl_singleton {ε : ℝ} (hε : 0 < ε) (y₀ : ↥X) :
    let Ω := singletonAmbiguity ω
    let hV := hLM.continuous_mpcValue hf Ω (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    let hμ := measurable_mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    let Ystar := mpcArgminSetState f hf ℱ Ω (N + 1) L M
    Summable fun k : ℕ ↦
      ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀) μMPC hμ
        (fun _ ↦ ω) k : ProbabilityMeasure ↥X) : Measure ↥X).real
        (targetNeighborhood Ystar ε)ᶜ := by
  intro Ω hV μMPC hμ Ystar
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : Nonempty ↥X := X.nonempty.to_subtype
  have : CompactSpace ↥ℱ.carrier := ℱ.compactSpaceCarrier
  have : Nonempty ↥ℱ.carrier := ℱ.nonempty.to_subtype
  let Kε : Set ↥X := (targetNeighborhood Ystar ε)ᶜ
  have hKε_eq : Kε = {x : ↥X | ε ≤ Metric.infDist x Ystar} := by
    ext x; simp [Kε, mem_targetNeighborhood_iff]
  by_cases hK_ne : Kε.Nonempty
  · have hKε_cpt : IsCompact Kε := (isOpen_targetNeighborhood Ystar ε).isClosed_compl.isCompact
    have hKε_meas : MeasurableSet Kε :=
      (isOpen_targetNeighborhood Ystar ε).isClosed_compl.measurableSet
    let G : ↥X × ↥ℱ.carrier → ℝ := fun p ↦ L (diracAmbiguity p.1) p.2.1
    have hG_cont : Continuous G := hLM.continuous_stage.comp
      ((continuous_diracAmbiguity.comp continuous_fst).prodMk continuous_snd)
    obtain ⟨⟨x₀, μ₀⟩, ⟨hx₀_mem, _⟩, hx₀_min⟩ :=
      (hKε_cpt.prod isCompact_univ).exists_isMinOn (hK_ne.prod Set.univ_nonempty)
        hG_cont.continuousOn
    let c : ℝ := G (x₀, μ₀)
    have hx₀_not_arg : x₀ ∉ Ystar := fun hx₀_arg ↦ by
      have h0 := Metric.infDist_zero_of_mem hx₀_arg
      rw [hKε_eq] at hx₀_mem
      have hge : ε ≤ Metric.infDist x₀ Ystar := hx₀_mem
      linarith
    have hc_pos : 0 < c := by
      refine hpd (diracAmbiguity x₀) ⟨diracProb x₀, (mem_diracAmbiguity x₀ _).2 rfl, ?_⟩ μ₀.1 μ₀.2
      rw [measureReal_def, toMeasure_diracProb,
        Measure.dirac_apply' x₀ (measurableSet_mpcArgminSetState hf ℱ Ω (N + 1) hV),
        Set.indicator_of_notMem hx₀_not_arg]
      simp
    let σ := mpcOptimalSelector hf ℱ Ω (N + 1) hLM.continuous_stage hLM.continuous_terminal hV
    let V := mpcValue f hf ℱ Ω (N + 1) L M
    let Vstar := mpcMinValue f hf ℱ Ω (N + 1) L M
    have hL_pt : ∀ (w : ℕ → ↥W) (k : ℕ),
        Kε.indicator (fun _ ↦ c) (closedLoopState f μMPC y₀ k w) ≤
          L ((σ (closedLoopState f μMPC y₀ k w)).1 0)
            ((σ (closedLoopState f μMPC y₀ k w)).2 0).1 := fun w k ↦ by
      set y := closedLoopState f μMPC y₀ k w
      by_cases hy : y ∈ Kε
      · rw [Set.indicator_of_mem hy]
        have hfeas := (mem_mpcFeasibleSet_iff f hf ℱ Ω (N + 1) y _).1
          (mpcOptimalSelector_mem_feasible hf ℱ Ω (N + 1) hLM.continuous_stage
            hLM.continuous_terminal hV y)
        have henc : AmbiguityEnclosed (diracAmbiguity y) ((σ y).1 0) := by
          rw [diracAmbiguity_def]; exact ambiguityEnclosed_singleton_of_mem hfeas.1
        have hmem : (y, (σ y).2 0) ∈ Kε ×ˢ Set.univ := ⟨hy, Set.mem_univ _⟩
        have hc_le : c ≤ L (diracAmbiguity y) ((σ y).2 0).1 := hx₀_min hmem
        exact hc_le.trans ((hLM.proper_stage ((σ y).2 0).1 ((σ y).2 0).2).mono henc)
      · rw [Set.indicator_of_notMem hy]
        exact hterm.stage_nonneg ((σ y).1 0) ((σ y).2 0).1 ((σ y).2 0).2
    have : CompactSpace (AmbiguitySet ↥X) := compactSpace_ambiguitySet X
    have : Nonempty (AmbiguitySet ↥X × ↥ℱ.carrier) := ⟨⟨diracAmbiguity x₀, μ₀⟩⟩
    obtain ⟨⟨P_bd, μ_bd⟩, _, hCL⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hLM.continuous_stage.norm.continuousOn
    have hL_int : ∀ k : ℕ, Integrable (fun w ↦ L ((σ (closedLoopState f μMPC y₀ k w)).1 0)
        ((σ (closedLoopState f μMPC y₀ k w)).2 0).1) (pathMeasure (fun _ ↦ ω)) := fun k ↦ by
      have hm : Measurable (fun y : ↥X ↦ L ((σ y).1 0) ((σ y).2 0).1) :=
        hLM.continuous_stage.measurable.comp ((((continuous_apply 0).comp continuous_fst).prodMk
          ((continuous_apply 0).comp continuous_snd)).measurable.comp
          (measurable_mpcOptimalSelector hf ℱ Ω (N + 1) hLM.continuous_stage
            hLM.continuous_terminal hV))
      exact Integrable.of_bound
        (Measurable.aestronglyMeasurable (hm.comp
          (measurable_closedLoopState (continuous_of_lipschitzWith_triple hf) hμ y₀ k)))
        ‖L P_bd μ_bd.1‖ (Eventually.of_forall fun w ↦ hCL (Set.mem_univ
          (((σ (closedLoopState f μMPC y₀ k w)).1 0), ((σ (closedLoopState f μMPC y₀ k w)).2 0))))
    have hprob_le : ∀ k : ℕ,
        c * ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀) μMPC hμ
          (fun _ ↦ ω) k : ProbabilityMeasure ↥X) : Measure ↥X).real Kε ≤
          ∫ w, L ((σ (closedLoopState f μMPC y₀ k w)).1 0)
            ((σ (closedLoopState f μMPC y₀ k w)).2 0).1 ∂pathMeasure (fun _ ↦ ω) := fun k ↦ by
      have hmeas_ev : MeasurableSet ((closedLoopState f μMPC y₀ k) ⁻¹' Kε) := hKε_meas.preimage
        (measurable_closedLoopState (continuous_of_lipschitzWith_triple hf) hμ y₀ k)
      have hind_eq : (fun w ↦ Kε.indicator (fun _ ↦ c) (closedLoopState f μMPC y₀ k w)) =
          ((closedLoopState f μMPC y₀ k) ⁻¹' Kε).indicator (fun _ ↦ c) := rfl
      rw [measureReal_orbit_eq_preimage hf y₀ hμ (fun _ ↦ ω) k hKε_meas, mul_comm, ← smul_eq_mul,
        ← integral_indicator_const c hmeas_ev, ← hind_eq]
      exact integral_mono ((integrable_const c).indicator hmeas_ev) (hL_int k) (fun w ↦ hL_pt w k)
    let b : ℕ → ℝ := fun k ↦ ∫ w, L ((σ (closedLoopState f μMPC y₀ k w)).1 0)
      ((σ (closedLoopState f μMPC y₀ k w)).2 0).1 ∂pathMeasure (fun _ ↦ ω)
    let I : ℕ → ℝ := fun k ↦ ∫ w, V (closedLoopState f μMPC y₀ k w) ∂pathMeasure (fun _ ↦ ω)
    have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, b k ≤ I 0 - I n := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep := integral_mpcValue_add_stageCost_le_singleton hf ℱ ω N hLM hterm y₀ k
        change I (k + 1) + b k ≤ I k at hstep
        linarith
    obtain ⟨x_bd, _, hCV⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hV.norm.continuousOn
    have hV_int : ∀ n : ℕ, Integrable (fun w ↦ V (closedLoopState f μMPC y₀ n w))
        (pathMeasure (fun _ ↦ ω)) := fun n ↦
      Integrable.of_bound
        (Measurable.aestronglyMeasurable (hV.measurable.comp
          (measurable_closedLoopState (continuous_of_lipschitzWith_triple hf) hμ y₀ n)))
        ‖V x_bd‖ (Eventually.of_forall fun _ ↦ hCV (Set.mem_univ _))
    have hI0 : I 0 = V y₀ := by simp [I, closedLoopState_zero, integral_const]
    have hVstar_le : ∀ n : ℕ, Vstar ≤ I n := fun n ↦ by
      have hm := integral_mono (integrable_const Vstar) (hV_int n)
        (fun w ↦ mpcMinValue_le hf ℱ Ω (N + 1) hV (closedLoopState f μMPC y₀ n w))
      rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_mul] at hm
      exact hm
    refine summable_of_sum_range_le (c := (V y₀ - Vstar) / c)
      (fun _ ↦ measureReal_nonneg) fun n ↦ (le_div_iff₀' hc_pos).2 ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ ↦ hprob_le k).trans
      ((htel n).trans (by linarith [hI0, hVstar_le n]))
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    have hzero : ∀ k : ℕ,
        ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀) μMPC hμ
          (fun _ ↦ ω) k : ProbabilityMeasure ↥X) : Measure ↥X).real Kε = 0 := fun k ↦ by
      change ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀) μMPC hμ
        (fun _ ↦ ω) k : ProbabilityMeasure ↥X) : Measure ↥X).real Kε = 0
      rw [hK_ne, measureReal_empty]
    exact summable_zero.congr fun k ↦ (hzero k).symm

/-- Neighborhood probability convergence $p_k(\mathcal{N}_\varepsilon(Y^\star)) \to 1$ as
$k \to \infty$ for singleton disturbance ambiguity $\Omega = \{\omega\}$. -/
theorem tendsto_prob_targetNeighborhood_singleton {ε : ℝ} (hε : 0 < ε) (y₀ : ↥X) :
    let Ω := singletonAmbiguity ω
    let hV := hLM.continuous_mpcValue hf Ω (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    let hμ := measurable_mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    let Ystar := mpcArgminSetState f hf ℱ Ω (N + 1) L M
    Tendsto (fun k : ℕ ↦
      ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀) μMPC hμ
        (fun _ ↦ ω) k : ProbabilityMeasure ↥X) : Measure ↥X).real
        (targetNeighborhood Ystar ε)) atTop (𝓝 1) := by
  intro Ω hV μMPC hμ Ystar
  have hzero := (summable_prob_targetNeighborhood_compl_singleton
    hf ℱ ω N hLM hterm hpd hε y₀).tendsto_atTop_zero
  have heq : (fun k : ℕ ↦
      ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀) μMPC hμ
        (fun _ ↦ ω) k : ProbabilityMeasure ↥X) : Measure ↥X).real
        (targetNeighborhood Ystar ε)) =
      fun k : ℕ ↦ 1 -
        ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀) μMPC hμ
          (fun _ ↦ ω) k : ProbabilityMeasure ↥X) : Measure ↥X).real
          (targetNeighborhood Ystar ε)ᶜ := by
    funext k
    rw [measureReal_compl (measurableSet_targetNeighborhood Ystar ε)]
    simp [measureReal_def]
  rw [heq]; simpa using tendsto_const_nhds.sub hzero

/-- Almost-sure convergence $\mathrm{dist}_2(y_k, Y^\star) \to 0$ as $k \to \infty$ for singleton
disturbance ambiguity $\Omega = \{\omega\}$ via the Borel–Cantelli lemma. -/
theorem ae_tendsto_infDist_target_singleton :
    let Ω := singletonAmbiguity ω
    let hV := hLM.continuous_mpcValue hf Ω (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    let Ystar := mpcArgminSetState f hf ℱ Ω (N + 1) L M
    ∀ y₀ : ↥X, ∀ᵐ w ∂pathMeasure (fun _ ↦ ω),
      Tendsto (fun k : ℕ ↦ Metric.infDist (closedLoopState f μMPC y₀ k w) Ystar) atTop (𝓝 0) := by
  intro Ω hV μMPC Ystar y₀
  let hμ := measurable_mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
  let E : ℕ → ℕ → Set (ℕ → ↥W) := fun m k ↦
    (closedLoopState f μMPC y₀ k) ⁻¹' (targetNeighborhood Ystar (1 / ((m : ℝ) + 1)))ᶜ
  have hbc : ∀ m : ℕ, ∀ᵐ w ∂pathMeasure (fun _ ↦ ω), ∀ᶠ k in atTop, w ∉ E m k := fun m ↦ by
    have hsum := summable_prob_targetNeighborhood_compl_singleton hf ℱ ω N hLM hterm hpd
      (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) y₀
    have hmeas_eq : ∀ k : ℕ, (pathMeasure (fun _ ↦ ω)) (E m k) =
        ENNReal.ofReal
          (((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀) μMPC hμ
            (fun _ ↦ ω) k : ProbabilityMeasure ↥X) : Measure ↥X).real
            (targetNeighborhood Ystar (1 / ((m : ℝ) + 1)))ᶜ) := fun k ↦ by
      rw [measureReal_orbit_eq_preimage hf y₀ hμ (fun _ ↦ ω) k
        (measurableSet_targetNeighborhood Ystar _).compl,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have htsum_ne : (∑' k : ℕ, (pathMeasure (fun _ ↦ ω)) (E m k)) ≠ ⊤ := by
      simp_rw [hmeas_eq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
      exact ENNReal.ofReal_ne_top
    exact MeasureTheory.ae_eventually_notMem htsum_ne
  filter_upwards [ae_all_iff.2 hbc] with w hw
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  filter_upwards [hw m] with k hk
  change w ∉ E m k at hk
  rw [Set.mem_preimage, Set.mem_compl_iff, not_not, mem_targetNeighborhood_iff] at hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hk.trans hm

/-- Almost-sure convergence of the closed-loop MPC value function $\mathcal{V}(y_k) \to
\mathcal{V}^\star$ for singleton disturbance ambiguity $\Omega = \{\omega\}$. -/
theorem tendsto_mpcValue_ae_singleton :
    let Ω := singletonAmbiguity ω
    let hV := hLM.continuous_mpcValue hf Ω (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    ∀ y₀ : ↥X, ∀ᵐ w ∂pathMeasure (fun _ ↦ ω),
      Tendsto (fun k : ℕ ↦ mpcValue f hf ℱ Ω (N + 1) L M (closedLoopState f μMPC y₀ k w))
        atTop (𝓝 (mpcMinValue f hf ℱ Ω (N + 1) L M)) := by
  intro Ω hV μMPC y₀
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  let Ystar := mpcArgminSetState f hf ℱ Ω (N + 1) L M
  have hYstar_ne : Ystar.Nonempty := mpcArgminSetState_nonempty hf ℱ Ω (N + 1) hV
  have hYstar_cpt : IsCompact Ystar := isCompact_mpcArgminSetState hf ℱ Ω (N + 1) hV
  have huc : UniformContinuous (mpcValue f hf ℱ Ω (N + 1) L M) :=
    CompactSpace.uniformContinuous_of_continuous hV
  filter_upwards [ae_tendsto_infDist_target_singleton hf ℱ ω N hLM hterm hpd y₀] with w hw
  rw [Metric.tendsto_nhds] at hw ⊢
  intro δ hδ
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuous_iff.1 huc δ hδ
  filter_upwards [hw η hη] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hk
  obtain ⟨z, hz_mem, hz_dist⟩ :=
    hYstar_cpt.exists_infDist_eq_dist hYstar_ne (closedLoopState f μMPC y₀ k w)
  rw [mem_mpcArgminSetState_iff] at hz_mem
  rw [← hz_mem]
  exact hη_uc (hz_dist ▸ hk)

/-- Repaired asymptotic stability theorem for singleton disturbance ambiguity sets
$\Omega = \{\omega\}$ in the neighborhood and almost-sure distance sense. -/
theorem isNeighborhoodAsympStable_singleton :
    let Ω := singletonAmbiguity ω
    let hV := hLM.continuous_mpcValue hf Ω (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    IsNeighborhoodAsympStable f hf Ω μMPC
      (measurable_mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV)
      (mpcArgminSetState f hf ℱ Ω (N + 1) L M) := by
  intro Ω hV μMPC
  have hω_const : ∀ ω_seq : ℕ → ProbSpace ↥W,
      (∀ k, ω_seq k ∈ (Ω : Set (ProbSpace ↥W))) → ω_seq = fun _ ↦ ω := by
    intro ω_seq hω_seq; funext k
    have hk := hω_seq k; rwa [coe_singletonAmbiguity, Set.mem_singleton_iff] at hk
  refine ⟨isRobustlyStable_singleton hf ℱ ω N hLM hterm, ?_, ?_⟩
  · intro ε hε y₀ ω_seq hω_seq
    obtain rfl : ω_seq = fun _ ↦ ω := hω_const ω_seq hω_seq
    exact tendsto_prob_targetNeighborhood_singleton hf ℱ ω N hLM hterm hpd hε y₀
  · intro y₀ ω_seq hω_seq
    obtain rfl : ω_seq = fun _ ↦ ω := hω_const ω_seq hω_seq
    exact ae_tendsto_infDist_target_singleton hf ℱ ω N hLM hterm hpd y₀

end SingletonAsymptoticStability

/-! ### 2. Hybrid feedback law stability and asymptotic convergence -/

section HybridFeedbackStability

section HybridTrajectory
variable {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
  (f : ↥X → ↥U → ↥W → ↥X) (K : Matrix (Fin nu) (Fin nx) ℝ) (Ytgt : EuclideanDomain nx)
  (hK_mem : ∀ y : ↥X, y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx))) →
    WithLp.toLp 2 (K *ᵥ y.1.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
  (hYtgt_inv : ∀ y : ↥X, ∀ hy : y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx))),
    ∀ w : ↥W, (f y ⟨WithLp.toLp 2 (K *ᵥ y.1.ofLp), hK_mem y hy⟩ w).1 ∈
      (Ytgt : Set (EuclideanSpace ℝ (Fin nx))))
  (μMPC : ↥X → ↥U)
include hYtgt_inv

private theorem mem_target_closedLoopState_hybrid_of_le (y₀ : ↥X) (w : ℕ → ↥W) {k : ℕ}
    (hk : (closedLoopState f (hybridFeedbackLaw K Ytgt hK_mem μMPC) y₀ k w).1 ∈
      (Ytgt : Set (EuclideanSpace ℝ (Fin nx)))) :
    ∀ m : ℕ, k ≤ m → (closedLoopState f (hybridFeedbackLaw K Ytgt hK_mem μMPC) y₀ m w).1 ∈
      (Ytgt : Set (EuclideanSpace ℝ (Fin nx))) := by
  intro m hkm
  induction hkm with
  | refl => exact hk
  | @step m _ ih =>
    rw [closedLoopState_succ, hybridFeedbackLaw_of_mem_target K Ytgt hK_mem μMPC ih]
    exact hYtgt_inv _ ih (w m)

/-- Pathwise dichotomy for the hybrid feedback closed-loop trajectory: at every step `k`, either
the state has entered the invariant target set `Ytgt` (and remains in `Ytgt` thereafter) or the
entire trajectory prefix `0..k` agrees with the unswitched MPC feedback trajectory. -/
theorem closedLoopState_hybrid_of_invariant (y₀ : ↥X) (w : ℕ → ↥W) (k : ℕ) :
    ((closedLoopState f (hybridFeedbackLaw K Ytgt hK_mem μMPC) y₀ k w).1 ∈
        (Ytgt : Set (EuclideanSpace ℝ (Fin nx))) ∧
      ∀ m : ℕ, k ≤ m →
        (closedLoopState f (hybridFeedbackLaw K Ytgt hK_mem μMPC) y₀ m w).1 ∈
          (Ytgt : Set (EuclideanSpace ℝ (Fin nx)))) ∨
      (∀ j : ℕ, j ≤ k →
        closedLoopState f (hybridFeedbackLaw K Ytgt hK_mem μMPC) y₀ j w =
          closedLoopState f μMPC y₀ j w) := by
  induction k with
  | zero =>
    by_cases hy₀ : y₀.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx)))
    · refine Or.inl ⟨by simpa [closedLoopState_zero] using hy₀, fun m hm ↦ ?_⟩
      exact mem_target_closedLoopState_hybrid_of_le f K Ytgt hK_mem hYtgt_inv μMPC y₀ w
        (by simpa [closedLoopState_zero] using hy₀) m hm
    · refine Or.inr fun j hj ↦ ?_
      obtain rfl : j = 0 := Nat.le_zero.1 hj; simp [closedLoopState_zero]
  | succ k ih =>
    rcases ih with ⟨hk, hk_all⟩ | ih_eq
    · exact Or.inl ⟨hk_all (k + 1) (Nat.le_succ k), fun m hm ↦ hk_all m ((Nat.le_succ k).trans hm)⟩
    · by_cases hk_in : (closedLoopState f (hybridFeedbackLaw K Ytgt hK_mem μMPC) y₀ k w).1 ∈
          (Ytgt : Set (EuclideanSpace ℝ (Fin nx)))
      · have hm_all := mem_target_closedLoopState_hybrid_of_le f K Ytgt hK_mem hYtgt_inv μMPC y₀ w
          hk_in
        exact Or.inl ⟨hm_all (k + 1) (Nat.le_succ k),
          fun m hm ↦ hm_all m ((Nat.le_succ k).trans hm)⟩
      · have hsucc_eq : closedLoopState f (hybridFeedbackLaw K Ytgt hK_mem μMPC) y₀ (k + 1) w =
            closedLoopState f μMPC y₀ (k + 1) w := by
          rw [closedLoopState_succ, closedLoopState_succ,
            hybridFeedbackLaw_of_notMem_target K Ytgt hK_mem μMPC hk_in, ih_eq k le_rfl]
        by_cases hsucc_in :
            (closedLoopState f (hybridFeedbackLaw K Ytgt hK_mem μMPC) y₀ (k + 1) w).1 ∈
              (Ytgt : Set (EuclideanSpace ℝ (Fin nx)))
        · exact Or.inl ⟨hsucc_in,
            mem_target_closedLoopState_hybrid_of_le f K Ytgt hK_mem hYtgt_inv μMPC y₀ w hsucc_in⟩
        · refine Or.inr fun j hj ↦ ?_
          rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · exact ih_eq j (Nat.lt_succ_iff.1 hlt)
          · exact hsucc_eq

/-- Under forward invariance of `Ytgt ⊆ Ystar`, the hybrid trajectory distance to `Ystar` is
pointwise bounded above by the unswitched MPC trajectory distance. -/
theorem closedLoopState_hybrid_infDist_le {Ystar : Set ↥X}
    (hYtgt_sub : {y : ↥X | y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx)))} ⊆ Ystar)
    (y₀ : ↥X) (w : ℕ → ↥W) (k : ℕ) :
    Metric.infDist (closedLoopState f (hybridFeedbackLaw K Ytgt hK_mem μMPC) y₀ k w) Ystar ≤
      Metric.infDist (closedLoopState f μMPC y₀ k w) Ystar := by
  rcases closedLoopState_hybrid_of_invariant f K Ytgt hK_mem hYtgt_inv μMPC y₀ w k with
    ⟨hk, _⟩ | h_eq
  · rw [Metric.infDist_zero_of_mem (hYtgt_sub hk)]; exact Metric.infDist_nonneg
  · rw [h_eq k le_rfl]

/-- Event inclusion: every disturbance path keeping the unswitched MPC trajectory inside
$\mathcal{N}_\varepsilon(Y^\star)$ also keeps the hybrid feedback trajectory inside
$\mathcal{N}_\varepsilon(Y^\star)$. -/
theorem forall_mem_targetNeighborhood_hybrid_subset {Ystar : Set ↥X}
    (hYtgt_sub : {y : ↥X | y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx)))} ⊆ Ystar)
    (y₀ : ↥X) (ε : ℝ) :
    {w : ℕ → ↥W | ∀ k : ℕ, closedLoopState f μMPC y₀ k w ∈ targetNeighborhood Ystar ε} ⊆
      {w : ℕ → ↥W | ∀ k : ℕ,
        closedLoopState f (hybridFeedbackLaw K Ytgt hK_mem μMPC) y₀ k w ∈
          targetNeighborhood Ystar ε} := fun w hw k ↦ by
  rw [mem_targetNeighborhood_iff]
  exact lt_of_le_of_lt
    (closedLoopState_hybrid_infDist_le f K Ytgt hK_mem hYtgt_inv μMPC hYtgt_sub y₀ w k)
    ((mem_targetNeighborhood_iff Ystar ε _).1 (hw k))

end HybridTrajectory

private theorem prob_mpc_le_prob_hybrid {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Ytgt : EuclideanDomain nx)
    (hK_mem : ∀ y : ↥X, y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx))) →
      WithLp.toLp 2 (K *ᵥ y.1.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (hYtgt_inv : ∀ y : ↥X, ∀ hy : y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ w : ↥W, (f y ⟨WithLp.toLp 2 (K *ᵥ y.1.ofLp), hK_mem y hy⟩ w).1 ∈
        (Ytgt : Set (EuclideanSpace ℝ (Fin nx))))
    {μMPC : ↥X → ↥U} (hμMPC : Measurable μMPC) {Ystar : Set ↥X}
    (hYtgt_sub : {y : ↥X | y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx)))} ⊆ Ystar)
    (y₀ : ↥X) (ω_seq : ℕ → ProbSpace ↥W) (ε : ℝ) (k : ℕ) :
    ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀) μMPC
        hμMPC ω_seq k : ProbabilityMeasure ↥X) : Measure ↥X).real (targetNeighborhood Ystar ε) ≤
      ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀)
        (hybridFeedbackLaw K Ytgt hK_mem μMPC) (measurable_hybridFeedbackLaw K Ytgt hK_mem hμMPC)
        ω_seq k : ProbabilityMeasure ↥X) : Measure ↥X).real (targetNeighborhood Ystar ε) := by
  have hnb := measurableSet_targetNeighborhood Ystar ε
  rw [measureReal_orbit_eq_preimage hf y₀ hμMPC ω_seq k hnb,
    measureReal_orbit_eq_preimage hf y₀ (measurable_hybridFeedbackLaw K Ytgt hK_mem hμMPC)
      ω_seq k hnb]
  refine measureReal_mono fun w hw ↦ ?_
  rw [Set.mem_preimage, mem_targetNeighborhood_iff] at hw ⊢
  exact lt_of_le_of_lt
    (closedLoopState_hybrid_infDist_le f K Ytgt hK_mem hYtgt_inv μMPC hYtgt_sub y₀ w k) hw

/-- Robust stability is preserved under switching to the hybrid feedback law whenever the linear
feedback gain keeps `Ytgt ⊆ Ystar` forward invariant. -/
theorem isRobustlyStable_hybridFeedbackLaw {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (K : Matrix (Fin nu) (Fin nx) ℝ) (Ytgt : EuclideanDomain nx)
    (hK_mem : ∀ y : ↥X, y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx))) →
      WithLp.toLp 2 (K *ᵥ y.1.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (hYtgt_inv : ∀ y : ↥X, ∀ hy : y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ w : ↥W, (f y ⟨WithLp.toLp 2 (K *ᵥ y.1.ofLp), hK_mem y hy⟩ w).1 ∈
        (Ytgt : Set (EuclideanSpace ℝ (Fin nx))))
    {μMPC : ↥X → ↥U} (hμMPC : Measurable μMPC) {Ystar : Set ↥X}
    (hYtgt_sub : {y : ↥X | y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx)))} ⊆ Ystar)
    (hstab : IsRobustlyStable f hf Ω μMPC hμMPC Ystar) :
    IsRobustlyStable f hf Ω (hybridFeedbackLaw K Ytgt hK_mem μMPC)
      (measurable_hybridFeedbackLaw K Ytgt hK_mem hμMPC) Ystar := by
  intro ε hε
  obtain ⟨δ, hδ, hmpc⟩ := hstab ε hε
  refine ⟨δ, hδ, fun y₀ hy₀ ω_seq hω_seq k ↦ lt_of_lt_of_le (hmpc y₀ hy₀ ω_seq hω_seq k) ?_⟩
  exact prob_mpc_le_prob_hybrid hf K Ytgt hK_mem hYtgt_inv hμMPC hYtgt_sub y₀ ω_seq ε k

/-- Neighborhood asymptotic stability is preserved under switching to the hybrid feedback law
whenever the linear feedback gain keeps `Ytgt ⊆ Ystar` forward invariant. -/
theorem isNeighborhoodAsympStable_hybridFeedbackLaw {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (K : Matrix (Fin nu) (Fin nx) ℝ) (Ytgt : EuclideanDomain nx)
    (hK_mem : ∀ y : ↥X, y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx))) →
      WithLp.toLp 2 (K *ᵥ y.1.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (hYtgt_inv : ∀ y : ↥X, ∀ hy : y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ w : ↥W, (f y ⟨WithLp.toLp 2 (K *ᵥ y.1.ofLp), hK_mem y hy⟩ w).1 ∈
        (Ytgt : Set (EuclideanSpace ℝ (Fin nx))))
    {μMPC : ↥X → ↥U} (hμMPC : Measurable μMPC) {Ystar : Set ↥X}
    (hYtgt_sub : {y : ↥X | y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx)))} ⊆ Ystar)
    (hstab : IsNeighborhoodAsympStable f hf Ω μMPC hμMPC Ystar) :
    IsNeighborhoodAsympStable f hf Ω (hybridFeedbackLaw K Ytgt hK_mem μMPC)
      (measurable_hybridFeedbackLaw K Ytgt hK_mem hμMPC) Ystar := by
  refine ⟨isRobustlyStable_hybridFeedbackLaw hf Ω K Ytgt hK_mem hYtgt_inv hμMPC hYtgt_sub hstab.1,
    fun ε hε y₀ ω_seq hω_seq ↦ ?_, fun y₀ ω_seq hω_seq ↦ ?_⟩
  · have hhigh : ∀ k : ℕ,
        ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀)
          (hybridFeedbackLaw K Ytgt hK_mem μMPC) (measurable_hybridFeedbackLaw K Ytgt hK_mem hμMPC)
          ω_seq k : ProbabilityMeasure ↥X) : Measure ↥X).real (targetNeighborhood Ystar ε) ≤ 1 :=
      fun k ↦ by
        simpa [measureReal_def, measure_univ, ENNReal.toReal_one] using measureReal_mono
          (μ := ((measurableProbOrbit f (continuous_of_lipschitzWith_triple hf) (diracProb y₀)
            (hybridFeedbackLaw K Ytgt hK_mem μMPC)
            (measurable_hybridFeedbackLaw K Ytgt hK_mem hμMPC) ω_seq k : ProbabilityMeasure ↥X) :
            Measure ↥X))
          (Set.subset_univ (targetNeighborhood Ystar ε))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hstab.2.1 ε hε y₀ ω_seq hω_seq)
      tendsto_const_nhds
      (fun k ↦ prob_mpc_le_prob_hybrid hf K Ytgt hK_mem hYtgt_inv hμMPC hYtgt_sub y₀ ω_seq ε k)
      hhigh
  · filter_upwards [hstab.2.2 y₀ ω_seq hω_seq] with w hw
    exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun k ↦ closedLoopState_hybrid_infDist_le f K Ytgt hK_mem hYtgt_inv μMPC hYtgt_sub y₀ w k)
      hw

/-- Singleton robust stability specialization for the hybrid feedback law when `Ytgt` equals the
optimal target set `mpcArgminSetState`. -/
theorem isRobustlyStable_hybridFeedbackLaw_singleton {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M)
    (hterm : IsAdmissibleTerminalCost f hf ℱ (singletonAmbiguity ω) L M)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Ytgt : EuclideanDomain nx)
    (hK_mem : ∀ y : ↥X, y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx))) →
      WithLp.toLp 2 (K *ᵥ y.1.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (hYtgt_inv : ∀ y : ↥X, ∀ hy : y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ w : ↥W, (f y ⟨WithLp.toLp 2 (K *ᵥ y.1.ofLp), hK_mem y hy⟩ w).1 ∈
        (Ytgt : Set (EuclideanSpace ℝ (Fin nx))))
    (hY_eq : {y : ↥X | y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx)))} =
      mpcArgminSetState f hf ℱ (singletonAmbiguity ω) (N + 1) L M) :
    let Ω := singletonAmbiguity ω
    let hV := hLM.continuous_mpcValue hf Ω (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    let hμMPC := measurable_mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    IsRobustlyStable f hf Ω (hybridFeedbackLaw K Ytgt hK_mem μMPC)
      (measurable_hybridFeedbackLaw K Ytgt hK_mem hμMPC)
      (mpcArgminSetState f hf ℱ Ω (N + 1) L M) :=
  isRobustlyStable_hybridFeedbackLaw hf (singletonAmbiguity ω) K Ytgt hK_mem hYtgt_inv
    (measurable_mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
      hLM.continuous_stage hLM.continuous_terminal
      (hLM.continuous_mpcValue hf (singletonAmbiguity ω) (N + 1)))
    hY_eq.subset (isRobustlyStable_singleton hf ℱ ω N hLM hterm)

/-- Singleton neighborhood asymptotic stability specialization for the hybrid feedback law when
`Ytgt` equals the optimal target set `mpcArgminSetState`. -/
theorem isNeighborhoodAsympStable_hybridFeedbackLaw_singleton {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M)
    (hterm : IsAdmissibleTerminalCost f hf ℱ (singletonAmbiguity ω) L M)
    (hpd : IsPositiveDefiniteStageCost ℱ L
      (mpcArgminSetState f hf ℱ (singletonAmbiguity ω) (N + 1) L M))
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Ytgt : EuclideanDomain nx)
    (hK_mem : ∀ y : ↥X, y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx))) →
      WithLp.toLp 2 (K *ᵥ y.1.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (hYtgt_inv : ∀ y : ↥X, ∀ hy : y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ w : ↥W, (f y ⟨WithLp.toLp 2 (K *ᵥ y.1.ofLp), hK_mem y hy⟩ w).1 ∈
        (Ytgt : Set (EuclideanSpace ℝ (Fin nx))))
    (hY_eq : {y : ↥X | y.1 ∈ (Ytgt : Set (EuclideanSpace ℝ (Fin nx)))} =
      mpcArgminSetState f hf ℱ (singletonAmbiguity ω) (N + 1) L M) :
    let Ω := singletonAmbiguity ω
    let hV := hLM.continuous_mpcValue hf Ω (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    let hμMPC := measurable_mpcFeedbackLaw hf ℱ Ω N hLM.continuous_stage hLM.continuous_terminal hV
    IsNeighborhoodAsympStable f hf Ω (hybridFeedbackLaw K Ytgt hK_mem μMPC)
      (measurable_hybridFeedbackLaw K Ytgt hK_mem hμMPC)
      (mpcArgminSetState f hf ℱ Ω (N + 1) L M) :=
  isNeighborhoodAsympStable_hybridFeedbackLaw hf (singletonAmbiguity ω) K Ytgt hK_mem hYtgt_inv
    (measurable_mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
      hLM.continuous_stage hLM.continuous_terminal
      (hLM.continuous_mpcValue hf (singletonAmbiguity ω) (N + 1)))
    hY_eq.subset (isNeighborhoodAsympStable_singleton hf ℱ ω N hLM hterm hpd)

end HybridFeedbackStability

/-! ### 3. End-to-end 2D nonlinear numerical illustration bridge -/

section NumericalIllustrationBridge

private theorem illusA_apply (i j : Fin 2) :
    illusA i j = match i, j with
      | 0, 0 => -1 / 8 | 0, 1 => 1 | 1, 0 => -1 / 2 | 1, 1 => 1 / 4 := rfl

private theorem illusB_eq : illusB = 1 := rfl

private theorem illusK_apply (i j : Fin 2) :
    illusK i j = match i, j with
      | 0, 0 => 1 / 8 | 0, 1 => -1 / 2 | 1, 0 => 1 / 4 | 1, 1 => -1 / 4 := rfl

private theorem illusM_eq_add_mul : illusM = illusA + illusB * illusK := rfl

private theorem illusTheta_eq (τ : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    illusTheta τ x u = ‖u‖ ^ 2 + holderDist 2 x.ofLp illusTarget ^ 2 +
      τ * l1Dist x illusConstraint := rfl

private theorem illusPi_eq (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    illusPi τ x = (2 + (7 / 27 : ℝ) * τ) * holderDist 2 x.ofLp illusTarget ^ 2 := rfl

/-- Compact control input box `[-120, 120]^2` containing `illusU + illusK * illusX`. -/
@[expose] def illusInputDomain : EuclideanDomain 2 :=
  boxDomain (fun _ ↦ (-120 : ℝ)) (fun _ ↦ 120) (fun _ ↦ by norm_num)

@[simp]
theorem mem_illusInputDomain (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ illusInputDomain ↔ ∀ i : Fin 2, u i ∈ Set.Icc (-120 : ℝ) 120 := Iff.rfl

private theorem illus_zero_mem_U :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ (illusU : Set (EuclideanSpace ℝ (Fin 2))) := by
  change (0 : ℝ) ∈ Set.Icc (-10 : ℝ) 10 ∧ (0 : ℝ) ∈ Set.Icc (-10 : ℝ) 10; norm_num

/-- Affine inputs `uc + illusK *ᵥ x` remain in `illusInputDomain` for `x ∈ illusX`, `uc ∈ illusU`.
-/
theorem illus_hUc_mem :
    ∀ x ∈ (illusX : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ uc ∈ (illusU : Set (EuclideanSpace ℝ (Fin 2))),
        WithLp.toLp 2 (uc.ofLp + illusK *ᵥ x.ofLp) ∈
          (illusInputDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx uc huc i
  change x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 100 at hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hx0 : |x 0| ≤ 100 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans hx
  have hx1 : |x 1| ≤ 100 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 1).trans hx
  rw [abs_le] at hx0 hx1
  have huc0 := huc.1; have huc1 := huc.2
  rw [Set.mem_Icc] at huc0 huc1
  fin_cases i
  · change uc.ofLp 0 + (illusK *ᵥ x.ofLp) 0 ∈ Set.Icc (-120 : ℝ) 120
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, illusK_apply, Set.mem_Icc]
    constructor <;> linarith
  · change uc.ofLp 1 + (illusK *ᵥ x.ofLp) 1 ∈ Set.Icc (-120 : ℝ) 120
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, illusK_apply, Set.mem_Icc]
    constructor <;> linarith

/-- Convexity of the 2D state domain `illusX`. -/
theorem illus_hX_convex : Convex ℝ (illusX : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_illusX]; exact convex_closedBall 0 100

/-- Regularity `closure (interior illusX) = illusX` for the closed Euclidean ball `illusX`. -/
theorem illus_closure_interior_X :
    closure (interior (illusX : Set (EuclideanSpace ℝ (Fin 2)))) =
      (illusX : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_illusX, interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num),
    closure_ball (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num)]

/-- Forward invariance of `illusX` for `linearNominalStep illusA illusB`. -/
theorem illus_hinv :
    ∀ x ∈ (illusX : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ uc ∈ (illusU : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ w ∈ (illusW : Set (EuclideanSpace ℝ (Fin 2))),
          linearNominalStep illusA illusB x (WithLp.toLp 2 (uc.ofLp + illusK *ᵥ x.ofLp)) w ∈
            (illusX : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx uc huc w hw
  have halg : linearNominalStep illusA illusB x (WithLp.toLp 2 (uc.ofLp + illusK *ᵥ x.ofLp)) w =
      WithLp.toLp 2 (illusM *ᵥ x.ofLp + illusB *ᵥ uc.ofLp) + w := by
    ext i
    simp only [linearNominalStep_apply, illusM_eq_add_mul, WithLp.ofLp_add, Pi.add_apply,
      Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    ring
  rw [halg]; exact illus_forward_invariant hx huc hw

/-- Inclusion of the minimal RPI target box `illusTarget` inside `illusX`. -/
theorem illus_target_subset_X :
    (illusTarget : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (illusX : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx; rw [coe_illusTarget] at hx
  change x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 100
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : x 0 ^ 2 ≤ (8 / 7 : ℝ) ^ 2 := by nlinarith [hx.1.1, hx.1.2]
  have h1 : x 1 ^ 2 ≤ (16 / 7 : ℝ) ^ 2 := by nlinarith [hx.2.1, hx.2.2]
  simp only [Real.norm_eq_abs, sq_abs]; linarith

/-- Feedback control `illusK *ᵥ y` lies inside `illusInputDomain` for every state
`y ∈ illusTarget`. -/
theorem illus_hK_mem_target :
    ∀ y : ↥illusX, y.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2))) →
      WithLp.toLp 2 (illusK *ᵥ y.1.ofLp) ∈
        (illusInputDomain : Set (EuclideanSpace ℝ (Fin 2))) := fun y _ ↦ by
  simpa using illus_hUc_mem y.1 y.2 0 illus_zero_mem_U

/-- Forward invariance of `illusTarget` under the linear ancillary feedback `illusK`. -/
theorem illus_target_forward_invariant :
    ∀ y : ↥illusX, ∀ hy : y.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ w : ↥illusW,
        (linearProjStep illusX illus_hX_convex illusA illusB y
          ⟨WithLp.toLp 2 (illusK *ᵥ y.1.ofLp), illus_hK_mem_target y hy⟩ w).1 ∈
          (illusTarget : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro y hy w
  have h_in_X : linearNominalStep illusA illusB y.1 (WithLp.toLp 2 (illusK *ᵥ y.1.ofLp)) w.1 ∈
      (illusX : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa using illus_hinv y.1 y.2 0 illus_zero_mem_U w.1 w.2
  rw [linearProjStep_apply, projEuclideanDomain_of_mem illusX illus_hX_convex h_in_X]
  have halg : linearNominalStep illusA illusB y.1 (WithLp.toLp 2 (illusK *ᵥ y.1.ofLp)) w.1 =
      WithLp.toLp 2 (illusM *ᵥ y.1.ofLp) + w.1 := by
    ext i
    simp [linearNominalStep_apply, illusM_eq_add_mul, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  rw [halg, coe_illusTarget, ← minimalRPI_illusM_illusW]
  exact add_mem_minimalRPI isSchurStable_illusM
    (by rwa [minimalRPI_illusM_illusW, ← coe_illusTarget]) w.2

/-- Parametric affine ancillary family for the 2D numerical illustration. -/
@[expose] def illusAncillaryFamily : AncillaryFamily illusX illusInputDomain :=
  parametricAffineFamily illusX illusInputDomain illusK illusU illus_hUc_mem
    illus_closure_interior_X

@[simp]
theorem carrier_illusAncillaryFamily :
    illusAncillaryFamily.carrier =
      parametricAffinePolicySet illusX illusInputDomain illusK illusU illus_hUc_mem := rfl

/-- Stage cost functional $L$ for the 2D numerical illustration. -/
@[expose] def illusStageCost (τ : ℝ) :
    AmbiguitySet ↥illusX → LipPolicy illusX illusInputDomain → ℝ :=
  linearStageCost illusK (fun x : ↥illusX ↦ illusTheta τ x.1)

theorem illusStageCost_def (τ : ℝ) :
    illusStageCost τ = linearStageCost illusK (fun x : ↥illusX ↦ illusTheta τ x.1) := rfl

@[simp]
theorem illusStageCost_apply (τ : ℝ) (P : AmbiguitySet ↥illusX)
    (μ : LipPolicy illusX illusInputDomain) :
    illusStageCost τ P μ = linearStageCost illusK (fun x : ↥illusX ↦ illusTheta τ x.1) P μ := rfl

/-- Terminal cost functional $M$ for the 2D numerical illustration. -/
@[expose] def illusTerminalCost (τ : ℝ) : AmbiguitySet ↥illusX → ℝ :=
  linearTerminalCost (fun x : ↥illusX ↦ illusPi τ x.1)

theorem illusTerminalCost_def (τ : ℝ) :
    illusTerminalCost τ = linearTerminalCost (fun x : ↥illusX ↦ illusPi τ x.1) := rfl

@[simp]
theorem illusTerminalCost_apply (τ : ℝ) (P : AmbiguitySet ↥illusX) :
    illusTerminalCost τ P = linearTerminalCost (fun x : ↥illusX ↦ illusPi τ x.1) P := rfl

/-- Joint Lipschitz continuity of `illusTheta τ` on `WithLp 1 (↥illusX × ↥illusU)` for `τ ≥ 0`. -/
theorem lipschitzWith_illusTheta {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ K_Θ : ℝ≥0, LipschitzWith K_Θ
      (fun p : WithLp 1 (↥illusX × ↥illusU) ↦ illusTheta τ p.ofLp.1.1 p.ofLp.2.1) := by
  let Lnn : ℝ≥0 := ⟨30 + 200 + τ, by linarith⟩
  refine ⟨Lnn, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [dist_toLp_one_prod a.ofLp.1 b.ofLp.1 a.ofLp.2 b.ofLp.2, Real.dist_eq]
  change _ ≤ (30 + 200 + τ) * (dist a.ofLp.1 b.ofLp.1 + dist a.ofLp.2 b.ofLp.2)
  set x := a.ofLp.1; set y := b.ofLp.1; set u := a.ofLp.2; set v := b.ofLp.2
  have hu_le : ‖u.1‖ ≤ 15 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hu0 : u.1 0 ^ 2 ≤ 100 := by have := u.2.1; nlinarith [this.1, this.2]
    have hu1 : u.1 1 ^ 2 ≤ 100 := by have := u.2.2; nlinarith [this.1, this.2]
    simp only [Real.norm_eq_abs, sq_abs]; linarith
  have hv_le : ‖v.1‖ ≤ 15 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hv0 : v.1 0 ^ 2 ≤ 100 := by have := v.2.1; nlinarith [this.1, this.2]
    have hv1 : v.1 1 ^ 2 ≤ 100 := by have := v.2.2; nlinarith [this.1, this.2]
    simp only [Real.norm_eq_abs, sq_abs]; linarith
  have h0T : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_illusTarget]; exact ⟨by norm_num, by norm_num⟩
  have hball : ∀ z : ↥illusX, holderDist 2 z.1.ofLp illusTarget ≤ 100 := fun z ↦ by
    have hz : ‖z.1‖ ≤ 100 := by
      have hz' := z.2
      change z.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 100 at hz'
      rwa [Metric.mem_closedBall, dist_zero_right] at hz'
    exact (holderDist_le_norm_of_mem 2 z.1.ofLp h0T).trans
      ((show ‖WithLp.toLp 2 (z.1.ofLp - (0 : EuclideanSpace ℝ (Fin 2)).ofLp)‖ = ‖z.1‖ by
        congr 1; ext i; simp) ▸ hz)
  have hterm_u : |‖u.1‖ ^ 2 - ‖v.1‖ ^ 2| ≤ (30 + 200 + τ) * dist u v := by
    rw [show ‖u.1‖ ^ 2 - ‖v.1‖ ^ 2 = (‖u.1‖ + ‖v.1‖) * (‖u.1‖ - ‖v.1‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hdiff : |‖u.1‖ - ‖v.1‖| ≤ dist u v := by
      rw [Subtype.dist_eq, dist_eq_norm]; exact abs_norm_sub_norm_le u.1 v.1
    exact mul_le_mul (by linarith) hdiff (abs_nonneg _) (by linarith)
  have hterm_Y :
      |holderDist 2 x.1.ofLp illusTarget ^ 2 - holderDist 2 y.1.ofLp illusTarget ^ 2| ≤
        200 * dist x y := by
    set dx := holderDist 2 x.1.ofLp illusTarget; set dy := holderDist 2 y.1.ofLp illusTarget
    rw [show dx ^ 2 - dy ^ 2 = (dx + dy) * (dx - dy) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (holderDist_nonneg _ _ _) (holderDist_nonneg _ _ _))]
    have hd1 : |dx - dy| ≤ dist x y := by
      simpa [Real.dist_eq, dx, dy, Subtype.dist_eq] using
        (lipschitzWith_one_holderDist_two illusTarget).dist_le_mul x.1 y.1
    exact mul_le_mul (by linarith [hball x, hball y]) hd1 (abs_nonneg _) (by norm_num)
  have hterm_X : |τ * l1Dist x.1 illusConstraint - τ * l1Dist y.1 illusConstraint| ≤
      τ * dist x y := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hτ, l1Dist_illusConstraint, l1Dist_illusConstraint]
    have hmax : |max (x.1 0 - 5) 0 - max (y.1 0 - 5) 0| ≤ |x.1 0 - y.1 0| := by
      rcases le_total (x.1 0 - 5) 0 with hx | hx <;>
        rcases le_total (y.1 0 - 5) 0 with hy | hy
      · rw [max_eq_right hx, max_eq_right hy, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
        linarith [neg_le_abs (x.1 0 - y.1 0)]
      · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
        linarith [le_abs_self (x.1 0 - y.1 0)]
      · rw [max_eq_left hx, max_eq_left hy,
          show x.1 0 - 5 - (y.1 0 - 5) = x.1 0 - y.1 0 by ring]
    have hcoord : |x.1 0 - y.1 0| ≤ dist x y := by
      simpa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x.1 - y.1) 0
    exact mul_le_mul_of_nonneg_left (hmax.trans hcoord) hτ
  have hsplit : illusTheta τ x.1 u.1 - illusTheta τ y.1 v.1 =
      (‖u.1‖ ^ 2 - ‖v.1‖ ^ 2) +
        (holderDist 2 x.1.ofLp illusTarget ^ 2 - holderDist 2 y.1.ofLp illusTarget ^ 2) +
        (τ * l1Dist x.1 illusConstraint - τ * l1Dist y.1 illusConstraint) := by
    simp only [illusTheta_eq]; ring
  rw [hsplit]
  have hdx : 0 ≤ dist x y := dist_nonneg
  calc |(‖u.1‖ ^ 2 - ‖v.1‖ ^ 2) +
          (holderDist 2 x.1.ofLp illusTarget ^ 2 - holderDist 2 y.1.ofLp illusTarget ^ 2) +
          (τ * l1Dist x.1 illusConstraint - τ * l1Dist y.1 illusConstraint)|
      ≤ |‖u.1‖ ^ 2 - ‖v.1‖ ^ 2| +
          |holderDist 2 x.1.ofLp illusTarget ^ 2 - holderDist 2 y.1.ofLp illusTarget ^ 2| +
          |τ * l1Dist x.1 illusConstraint - τ * l1Dist y.1 illusConstraint| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (30 + 200 + τ) * dist u v + (200 * dist x y + τ * dist x y) := by linarith
    _ ≤ (30 + 200 + τ) * dist u v + (30 + 200 + τ) * dist x y := by
        refine add_le_add le_rfl ?_
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) hdx
    _ = (30 + 200 + τ) * (dist x y + dist u v) := by ring

/-- Lipschitz continuity of `illusPi τ` on `↥illusX` for `τ ≥ 0`. -/
theorem lipschitzWith_illusPi {τ : ℝ} (hτ : 0 ≤ τ) :
    LipschitzWith ((2 + (7 / 27 : ℝ) * τ) * 200).toNNReal (fun x : ↥illusX ↦ illusPi τ x.1) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ (lipschitzOnWith_illusPi hτ).dist_le_mul x.1 x.2 y.1 y.2

/-- Proper cost regularity and terminal Lyapunov admissibility for the 2D numerical illustration
for every `τ ≥ 0` and every disturbance ambiguity set `Ω : AmbiguitySet ↥illusW`. -/
theorem illus_proper_and_admissible {τ : ℝ} (hτ : 0 ≤ τ) (Ω : AmbiguitySet ↥illusW) :
    IsProperStageTerminalCost illusAncillaryFamily (illusStageCost τ) (illusTerminalCost τ) ∧
      IsAdmissibleTerminalCost
        (linearProjStep illusX illus_hX_convex illusA illusB)
        (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
        illusAncillaryFamily Ω (illusStageCost τ) (illusTerminalCost τ) := by
  have hℱ_zero : parametricAffinePolicy illusX illusInputDomain illusK illusU illus_hUc_mem
      ⟨0, illus_zero_mem_U⟩ ∈ illusAncillaryFamily.carrier :=
    ⟨⟨0, illus_zero_mem_U⟩, rfl⟩
  have hℱ_uc : ∀ μ ∈ illusAncillaryFamily.carrier,
      affineOffsetOf illusK μ ∈ (illusU : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro _ ⟨uc, rfl⟩; rw [affineOffsetOf_parametricAffinePolicy]; exact uc.2
  obtain ⟨K_Θ, hΘ_lip⟩ := lipschitzWith_illusTheta hτ
  have hΘ_bd : ∀ x : ↥illusX, illusTheta τ x.1 0 ≤ (1 - (1 / 4 : ℝ)) * illusPi τ x.1 := fun x ↦ by
    have hcon : l1Dist x.1 illusConstraint ≤
        (7 / 108 : ℝ) * holderDist 2 x.1.ofLp illusTarget ^ 2 := by
      rw [l1Dist_illusConstraint, holderDist_illusTarget_sq]
      by_cases hx : x.1 0 ≤ 5
      · rw [max_eq_right (sub_nonpos.2 hx)]; positivity
      · have hx5 : 5 < x.1 0 := lt_of_not_ge hx
        rw [max_eq_left (sub_pos.2 hx5).le, show max (|x.1 0| - 8 / 7) 0 = x.1 0 - 8 / 7 by
          rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]]
        nlinarith [sq_nonneg (x.1 0 - 62 / 7), sq_nonneg (max (|x.1 1| - 16 / 7) 0)]
    set d2 := holderDist 2 x.1.ofLp illusTarget ^ 2
    have hd2 : 0 ≤ d2 := sq_nonneg _
    calc illusTheta τ x.1 0 = d2 + τ * l1Dist x.1 illusConstraint := by simp [illusTheta_eq, d2]
      _ ≤ d2 + τ * ((7 / 108 : ℝ) * d2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcon hτ)
      _ = (1 + (7 / 108 : ℝ) * τ) * d2 := by ring
      _ ≤ (1 - 1 / 4 : ℝ) * ((2 + (7 / 27 : ℝ) * τ) * d2) := by
          rw [show (1 - 1 / 4 : ℝ) * ((2 + (7 / 27 : ℝ) * τ) * d2) =
            (3 / 2 + (7 / 36 : ℝ) * τ) * d2 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) hd2
      _ = (1 - 1 / 4 : ℝ) * illusPi τ x.1 := by simp [illusPi_eq, d2]
  have hPi_bd : ∀ x : ↥illusX, sSup ((fun w : ↥illusW ↦ illusPi τ
      (linearProjStep illusX illus_hX_convex illusA illusB x
        (parametricAffinePolicy illusX illusInputDomain illusK illusU illus_hUc_mem
          ⟨0, illus_zero_mem_U⟩ x) w).1) '' (Set.univ : Set ↥illusW)) ≤
      (1 / 4 : ℝ) * illusPi τ x.1 := fun x ↦ by
    refine csSup_le (Set.univ_nonempty.image _) ?_
    rintro _ ⟨w, -, rfl⟩
    have hproj : (linearProjStep illusX illus_hX_convex illusA illusB x
        (parametricAffinePolicy illusX illusInputDomain illusK illusU illus_hUc_mem
          ⟨0, illus_zero_mem_U⟩ x) w).1 = WithLp.toLp 2 (illusM *ᵥ x.1.ofLp) + w.1 := by
      rw [linearProjStep_parametricAffine_eq_of_invariant illusX illus_hX_convex illusInputDomain
        illusW illusA illusB illusK illusU illus_hUc_mem illus_hinv]
      ext i
      simp [illusM_eq_add_mul, linearNominalStep_apply, Matrix.add_mulVec, Matrix.mulVec_mulVec]
    dsimp only; rw [hproj, illusPi_eq, illusPi_eq]
    have hstep := holderDist_illusTarget_step_sq_le x.1 w.2
    have hcoef : 0 ≤ 2 + (7 / 27 : ℝ) * τ := by linarith
    calc (2 + (7 / 27 : ℝ) * τ) *
          holderDist 2 (WithLp.toLp 2 (illusM *ᵥ x.1.ofLp) + w.1).ofLp illusTarget ^ 2
        ≤ (2 + (7 / 27 : ℝ) * τ) * ((1 / 4 : ℝ) * holderDist 2 x.1.ofLp illusTarget ^ 2) :=
          mul_le_mul_of_nonneg_left hstep hcoef
      _ = (1 / 4 : ℝ) * ((2 + (7 / 27 : ℝ) * τ) * holderDist 2 x.1.ofLp illusTarget ^ 2) := by
          ring
  rw [illusStageCost_def, illusTerminalCost_def]
  exact lemma3_proper_and_admissible illusX illus_hX_convex illusInputDomain illusW illusA illusB
    illusK illusU illus_hUc_mem illus_zero_mem_U illusAncillaryFamily hℱ_zero hℱ_uc Ω
    (Θ := fun (x : ↥illusX) u ↦ illusTheta τ x.1 u) (piFun := fun x : ↥illusX ↦ illusPi τ x.1)
    (fun x uc _ ↦ illusTheta_nonneg hτ x.1 uc) hΘ_lip (fun x ↦ illusPi_nonneg hτ x.1)
    (lipschitzWith_illusPi hτ) (α := 1 / 4) (by norm_num) (by norm_num) hΘ_bd hPi_bd

private theorem ae_mem_illusTarget_forwardAmbiguityTube (Ω : AmbiguitySet ↥illusW)
    (N : ℕ) (y : ↥illusX) (hy : y.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2))))
    (k : Fin (N + 1)) :
    let f := linearProjStep illusX illus_hX_convex illusA illusB
    let hf := lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB
    let μ₀ := parametricAffinePolicy illusX illusInputDomain illusK illusU illus_hUc_mem
      ⟨0, illus_zero_mem_U⟩
    ∀ p ∈ (forwardAmbiguityTube f hf Ω (diracAmbiguity y) (fun _ : Fin N ↦ μ₀) k :
      Set (ProbSpace ↥illusX)),
      ∀ᵐ x ∂((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX),
        x.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro f hf μ₀
  have hT_meas : MeasurableSet
      {x : ↥illusX | x.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2)))} :=
    (illusTarget.isCompact.isClosed.preimage continuous_subtype_val).measurableSet
  refine Fin.induction ?_ (fun j ih ↦ ?_) k
  · intro p hp
    rw [forwardAmbiguityTube_zero, coe_diracAmbiguity, Set.mem_singleton_iff] at hp
    subst hp; rw [toMeasure_diracProb, ae_dirac_iff hT_meas]; exact hy
  · intro p' hp'
    rw [forwardAmbiguityTube_succ, SetLike.mem_coe, mem_ambiguityTransition_iff] at hp'
    obtain ⟨p, hp, ω, _, rfl⟩ := hp'
    rw [toMeasure_transitionPhi]
    have hdyn_m : Measurable (fun xw : ↥illusX × ↥illusW ↦ f xw.1 (μ₀ xw.1) xw.2) :=
      measurable_uncurry_f_prod (continuous_of_lipschitzWith_triple hf) μ₀.continuous.measurable
    change ∀ᵐ x' ∂((((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX).prod
        ((ω : ProbabilityMeasure ↥illusW) : Measure ↥illusW)).map
        (fun xw : ↥illusX × ↥illusW ↦ f xw.1 (μ₀ xw.1) xw.2)),
      x'.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2)))
    refine (ae_map_iff hdyn_m.aemeasurable hT_meas).2 ?_
    have hfst : ∀ᵐ xw ∂(((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX).prod
        ((ω : ProbabilityMeasure ↥illusW) : Measure ↥illusW)),
        xw.1.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2))) :=
      Measure.quasiMeasurePreserving_fst.ae (ih p hp)
    filter_upwards [hfst] with xw hxw
    have hμ₀_val : μ₀ xw.1 = ⟨WithLp.toLp 2 (illusK *ᵥ xw.1.1.ofLp),
        illus_hK_mem_target xw.1 hxw⟩ := by ext i; simp [μ₀]
    change (f xw.1 (μ₀ xw.1) xw.2).1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2)))
    rw [hμ₀_val]
    exact illus_target_forward_invariant xw.1 hxw xw.2

/-- The MPC value function vanishes on the minimal RPI target box `illusTarget`. -/
theorem illus_mpcValue_eq_zero_of_mem_target (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (Ω : AmbiguitySet ↥illusW) {y : ↥illusX}
    (hy : y.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2)))) :
    mpcValue (linearProjStep illusX illus_hX_convex illusA illusB)
      (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
      illusAncillaryFamily Ω N (illusStageCost τ) (illusTerminalCost τ) y = 0 := by
  have hadm := illus_proper_and_admissible hτ Ω
  have hnonneg := mpcValue_nonneg
    (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
    illusAncillaryFamily Ω N hadm.2 y
  let μ₀ := parametricAffinePolicy illusX illusInputDomain illusK illusU illus_hUc_mem
    ⟨0, illus_zero_mem_U⟩
  have hμ₀ : μ₀ ∈ illusAncillaryFamily.carrier := ⟨⟨0, illus_zero_mem_U⟩, rfl⟩
  let P := forwardAmbiguityTube (linearProjStep illusX illus_hX_convex illusA illusB)
    (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
    Ω (diracAmbiguity y) (fun _ : Fin N ↦ μ₀)
  have hfeas : (P, fun _ ↦ ⟨μ₀, hμ₀⟩) ∈
      mpcFeasibleSet (linearProjStep illusX illus_hX_convex illusA illusB)
        (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
        illusAncillaryFamily Ω N y := by
    rw [mem_mpcFeasibleSet_iff]; dsimp only [P]; rw [forwardAmbiguityTube_zero]
    exact ⟨(mem_diracAmbiguity y _).2 rfl,
      isAmbiguityTube_forwardAmbiguityTube _ _ Ω (diracAmbiguity y) (fun _ : Fin N ↦ μ₀)⟩
  have hle := mpcValue_le_of_mem hadm.1.continuous_stage hadm.1.continuous_terminal hfeas
  have hobj_le :
      mpcObjective (illusStageCost τ) (illusTerminalCost τ) (P, fun _ ↦ ⟨μ₀, hμ₀⟩) ≤ 0 := by
    rw [mpcObjective_apply]
    have hL0 : ∀ k : Fin N, illusStageCost τ (P k.castSucc) μ₀ ≤ 0 := fun k ↦ by
      rw [illusStageCost_apply]; dsimp only [μ₀]
      rw [linearStageCost_parametricAffine, worstCasePerformance_def]
      refine csSup_le ((P k.castSucc).nonempty.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hae := ae_mem_illusTarget_forwardAmbiguityTube Ω N y hy k.castSucc p hp
      have hint0 : ∫ x : ↥illusX, illusTheta τ x.1 0
          ∂((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX) = 0 := by
        calc ∫ x : ↥illusX, illusTheta τ x.1 0
              ∂((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX)
            = ∫ _ : ↥illusX, (0 : ℝ) ∂((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX) := by
              refine integral_congr_ae ?_
              filter_upwards [hae] with x hx
              rw [coe_illusTarget, ← minimalRPI_illusM_illusW] at hx
              exact illusTheta_zero_eq_zero_of_mem τ hx
          _ = 0 := integral_zero _ _
      exact hint0.le
    have hM0 : illusTerminalCost τ (P (Fin.last N)) ≤ 0 := by
      rw [illusTerminalCost_apply, linearTerminalCost_apply, worstCasePerformance_def]
      refine csSup_le ((P (Fin.last N)).nonempty.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hae := ae_mem_illusTarget_forwardAmbiguityTube Ω N y hy (Fin.last N) p hp
      have hint0 : ∫ x : ↥illusX, illusPi τ x.1
          ∂((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX) = 0 := by
        calc ∫ x : ↥illusX, illusPi τ x.1
              ∂((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX)
            = ∫ _ : ↥illusX, (0 : ℝ) ∂((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX) := by
              refine integral_congr_ae ?_
              filter_upwards [hae] with x hx
              rw [coe_illusTarget, ← minimalRPI_illusM_illusW] at hx
              exact (illusPi_eq_zero_iff hτ x.1).2 hx
          _ = 0 := integral_zero _ _
      exact hint0.le
    exact add_nonpos (Finset.sum_nonpos fun k _ ↦ hL0 k) hM0
  linarith

/-- Minimum value $\mathcal{V}^\star = 0$ for the 2D numerical illustration. -/
theorem illus_mpcMinValue_eq_zero (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (Ω : AmbiguitySet ↥illusW) :
    mpcMinValue (linearProjStep illusX illus_hX_convex illusA illusB)
      (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
      illusAncillaryFamily Ω N (illusStageCost τ) (illusTerminalCost τ) = 0 := by
  have hadm := illus_proper_and_admissible hτ Ω
  have hV := hadm.1.continuous_mpcValue
    (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB) Ω N
  have h0X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (illusX : Set (EuclideanSpace ℝ (Fin 2))) := by
    change (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 100
    exact Metric.mem_closedBall_self (by norm_num)
  have h0T : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_illusTarget]; exact ⟨by norm_num, by norm_num⟩
  have hle : mpcMinValue (linearProjStep illusX illus_hX_convex illusA illusB)
      (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
      illusAncillaryFamily Ω N (illusStageCost τ) (illusTerminalCost τ) ≤ 0 :=
    (mpcMinValue_le _ _ _ _ hV ⟨0, h0X⟩).trans_eq
      (illus_mpcValue_eq_zero_of_mem_target N hτ Ω h0T)
  have hge : 0 ≤ mpcMinValue (linearProjStep illusX illus_hX_convex illusA illusB)
      (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
      illusAncillaryFamily Ω N (illusStageCost τ) (illusTerminalCost τ) := by
    have : Nonempty ↥illusX := illusX.nonempty.to_subtype
    rw [mpcMinValue_def]
    exact le_ciInf fun y ↦ mpcValue_nonneg
      (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
      illusAncillaryFamily Ω N hadm.2 y
  exact le_antisymm hle hge

private theorem continuous_illusTheta_state (τ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun x : ↥illusX ↦ illusTheta τ x.1 u := by
  simp only [illusTheta_eq, l1Dist_illusConstraint]
  have hd : Continuous fun x : ↥illusX ↦ holderDist 2 x.1.ofLp illusTarget :=
    (lipschitzWith_one_holderDist_two illusTarget).continuous.comp continuous_subtype_val
  have hx0 : Continuous fun x : ↥illusX ↦ x.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val
  fun_prop

/-- Exact characterization `mpcArgminSetState ... = {y : ↥illusX | y.1 ∈ illusTarget}`. -/
theorem illus_mpcArgminSetState_eq (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (Ω : AmbiguitySet ↥illusW) :
    mpcArgminSetState (linearProjStep illusX illus_hX_convex illusA illusB)
      (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
      illusAncillaryFamily Ω N (illusStageCost τ) (illusTerminalCost τ) =
      {y : ↥illusX | y.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2)))} := by
  have hadm := illus_proper_and_admissible hτ Ω
  ext y
  rw [mem_mpcArgminSetState_iff, illus_mpcMinValue_eq_zero N hτ Ω]
  refine ⟨fun hV0 ↦ ?_, fun hy ↦ illus_mpcValue_eq_zero_of_mem_target N hτ Ω hy⟩
  obtain ⟨⟨P, μ⟩, hfeas, _, hobj⟩ := exists_mpcMinimizer
    (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
    illusAncillaryFamily Ω N hadm.1.continuous_stage hadm.1.continuous_terminal y
  rw [hV0, mpcObjective_apply] at hobj
  rw [mem_mpcFeasibleSet_iff] at hfeas
  cases N with
  | zero =>
    have hM0 : illusTerminalCost τ (P 0) = 0 := by simpa [Fin.last_zero] using hobj
    rw [illusTerminalCost_apply, linearTerminalCost_apply] at hM0
    have hint_le : ∫ x : ↥illusX, illusPi τ x.1
        ∂((diracProb y : ProbabilityMeasure ↥illusX) : Measure ↥illusX) ≤
        worstCasePerformance (fun x : ↥illusX ↦ illusPi τ x.1) (P 0) :=
      integral_le_worstCasePerformance (lipschitzWith_illusPi hτ).continuous hfeas.1
    rw [integral_diracProb, hM0] at hint_le
    have hPi0 : illusPi τ y.1 = 0 := le_antisymm hint_le (illusPi_nonneg hτ y.1)
    rw [coe_illusTarget, ← minimalRPI_illusM_illusW]
    exact (illusPi_eq_zero_iff hτ y.1).1 hPi0
  | succ N' =>
    have hL_nonneg : ∀ k : Fin (N' + 1), 0 ≤ illusStageCost τ (P k.castSucc) (μ k).1 :=
      fun k ↦ hadm.2.stage_nonneg _ _ (μ k).2
    have hM_nonneg : 0 ≤ illusTerminalCost τ (P (Fin.last (N' + 1))) := hadm.2.terminal_nonneg _
    have hsum_nonneg : 0 ≤ ∑ k : Fin (N' + 1), illusStageCost τ (P k.castSucc) (μ k).1 :=
      Finset.sum_nonneg fun k _ ↦ hL_nonneg k
    have hsum_zero : ∑ k : Fin (N' + 1), illusStageCost τ (P k.castSucc) (μ k).1 = 0 := by
      linarith
    have hle := Finset.single_le_sum (f := fun k : Fin (N' + 1) ↦
      illusStageCost τ (P k.castSucc) (μ k).1) (fun k _ ↦ hL_nonneg k) (Finset.mem_univ 0)
    rw [Fin.castSucc_zero, hsum_zero] at hle
    have hL0 : illusStageCost τ (P 0) (μ 0).1 = 0 := le_antisymm hle (hL_nonneg 0)
    obtain ⟨uc, huc⟩ := (μ 0).2
    rw [illusStageCost_apply, ← huc, linearStageCost_parametricAffine] at hL0
    have hint_le : ∫ x : ↥illusX, illusTheta τ x.1 uc.1
        ∂((diracProb y : ProbabilityMeasure ↥illusX) : Measure ↥illusX) ≤
        worstCasePerformance (fun x : ↥illusX ↦ illusTheta τ x.1 uc.1) (P 0) :=
      integral_le_worstCasePerformance (continuous_illusTheta_state τ uc.1) hfeas.1
    rw [integral_diracProb, hL0] at hint_le
    have hTh0 : illusTheta τ y.1 uc.1 = 0 :=
      le_antisymm hint_le (illusTheta_nonneg hτ y.1 uc.1)
    rw [illusTheta_eq] at hTh0
    have h1 : 0 ≤ ‖uc.1‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ holderDist 2 y.1.ofLp illusTarget ^ 2 := sq_nonneg _
    have h3 : 0 ≤ τ * l1Dist y.1 illusConstraint := by
      rw [l1Dist_illusConstraint]; exact mul_nonneg hτ (le_max_right _ _)
    have hd_sq : holderDist 2 y.1.ofLp illusTarget ^ 2 = 0 := by linarith
    exact (holderDist_eq_zero_iff_mem (by norm_num) y.1 illusTarget).1 (sq_eq_zero_iff.1 hd_sq)

/-- Positive definiteness of `illusStageCost τ` with respect to the target region `illusTarget`
for every `τ ≥ 0`. -/
theorem illus_isPositiveDefiniteStageCost {τ : ℝ} (hτ : 0 ≤ τ) :
    IsPositiveDefiniteStageCost illusAncillaryFamily (illusStageCost τ)
      {y : ↥illusX | y.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2)))} := by
  intro P ⟨p, hp_mem, hp_lt⟩ μ hμ
  let T : Set ↥illusX := {y : ↥illusX | y.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2)))}
  have hT_meas : MeasurableSet T :=
    (illusTarget.isCompact.isClosed.preimage continuous_subtype_val).measurableSet
  have hp_compl_pos : 0 < ((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX).real Tᶜ := by
    rw [measureReal_compl hT_meas, measureReal_def, measure_univ, ENNReal.toReal_one]; linarith
  have hp_compl_meas_pos : 0 < ((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX) Tᶜ := by
    by_contra hnot
    have h0 : ((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX) Tᶜ = 0 :=
      le_antisymm (not_lt.1 hnot) zero_le
    have hr0 : ((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX).real Tᶜ = 0 := by
      simp [measureReal_def, h0]
    linarith
  obtain ⟨uc, rfl⟩ := hμ
  rw [illusStageCost_apply, linearStageCost_parametricAffine]
  let g : ↥illusX → ℝ := fun x ↦ holderDist 2 x.1.ofLp illusTarget ^ 2
  have hg_cont : Continuous g :=
    ((lipschitzWith_one_holderDist_two illusTarget).continuous.comp continuous_subtype_val).pow 2
  have : CompactSpace ↥illusX := isCompact_iff_compactSpace.1 illusX.isCompact
  have hg_int : Integrable g ((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX) :=
    integrable_of_continuous_probSpace hg_cont p
  have hsupp : Tᶜ ⊆ Function.support g := fun x hx hg0 ↦
    hx ((holderDist_eq_zero_iff_mem (by norm_num) x.1 illusTarget).1 (sq_eq_zero_iff.1 hg0))
  have hpos_int : 0 < ∫ x : ↥illusX, g x ∂((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX) :=
    (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hg_int).2
      (lt_of_lt_of_le hp_compl_meas_pos (measure_mono hsupp))
  have hΘ_le : ∀ x : ↥illusX, g x ≤ illusTheta τ x.1 uc.1 := fun x ↦ by
    have h1 : 0 ≤ ‖uc.1‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ τ * l1Dist x.1 illusConstraint := by
      rw [l1Dist_illusConstraint]; exact mul_nonneg hτ (le_max_right _ _)
    change holderDist 2 x.1.ofLp illusTarget ^ 2 ≤ _
    rw [illusTheta_eq]; linarith
  have hint_le : ∫ x : ↥illusX, g x ∂((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX) ≤
      ∫ x : ↥illusX, illusTheta τ x.1 uc.1
        ∂((p : ProbabilityMeasure ↥illusX) : Measure ↥illusX) :=
    integral_mono hg_int
      (integrable_of_continuous_probSpace (continuous_illusTheta_state τ uc.1) p) hΘ_le
  exact hpos_int.trans_le (hint_le.trans
    (integral_le_worstCasePerformance (continuous_illusTheta_state τ uc.1) hp_mem))

/-- Minkowski sum inclusion `illusWc ⊕ illusWbar ⊆ illusW`. -/
theorem illus_hW_add :
    ∀ wc ∈ (illusWc : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ wbar ∈ (illusWbar : Set (EuclideanSpace ℝ (Fin 2))),
        wc + wbar ∈ (illusW : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro wc hwc wbar hwbar; rw [illusW_eq_add]; exact ⟨wc, hwc, wbar, hwbar, rfl⟩

/-- Exact equivalence between the online convex MPC problem and the ambiguity tube MPC problem for
the 2D numerical illustration at arbitrary horizon `N`. -/
theorem illus_onlineLinearMPCValue_eq_mpcValue (wbar_law : ProbSpace ↥illusWbar)
    {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) (y : ↥illusX) :
    onlineLinearMPCValue illusA illusB illusK illusU illusWc wbar_law
        (illusTheta τ) (illusPi τ) N y.1 =
      mpcValue (linearProjStep illusX illus_hX_convex illusA illusB)
        (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
        illusAncillaryFamily (shiftedDisturbanceSet illusWbar illusWc illusW illus_hW_add wbar_law)
        N (illusStageCost τ) (illusTerminalCost τ) y := by
  obtain ⟨K_Θ, hΘ_lip⟩ := lipschitzWith_illusTheta hτ
  exact onlineLinearMPCValue_eq_mpcValue illusX illus_hX_convex illusInputDomain illusA illusB
    illusK illusU illusWc illusWbar illusW illus_hW_add wbar_law illus_hUc_mem illus_hinv
    illusAncillaryFamily carrier_illusAncillaryFamily hΘ_lip (lipschitzWith_illusPi hτ) N y

private def clampWbar (t : ℝ) : ↥illusWbar :=
  ⟨WithLp.toLp 2 ![0, max (-1) (min 1 t)], by
    refine ⟨rfl, ?_⟩
    change max (-1) (min 1 t) ∈ Set.Icc (-1 : ℝ) 1
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

private theorem continuous_clampWbar : Continuous clampWbar :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_const
    · exact continuous_const.max (continuous_const.min continuous_id))).subtype_mk _

private def illusUniformWbarMeasure : Measure ↥illusWbar :=
  ((1 / 2 : ℝ≥0∞) • (volume.restrict (Set.Icc (-1 : ℝ) 1))).map clampWbar

private theorem isProbabilityMeasure_illusUniformWbarMeasure :
    IsProbabilityMeasure illusUniformWbarMeasure := by
  have : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (volume.restrict (Set.Icc (-1 : ℝ) 1))) := by
    refine ⟨?_⟩
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Icc]
    rw [show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.ofReal_ofNat, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  exact (Measure.isProbabilityMeasure_map_iff continuous_clampWbar.measurable.aemeasurable).2 this

/-- Normalized uniform probability distribution on `illusWbar = {0} × [-1, 1]`. -/
def illusUniformWbar : ProbSpace ↥illusWbar :=
  have : CompactSpace ↥illusWbar := isCompact_iff_compactSpace.1 illusWbar.isCompact
  let pm : ProbabilityMeasure ↥illusWbar :=
    ⟨illusUniformWbarMeasure, isProbabilityMeasure_illusUniformWbarMeasure⟩
  TauCeti.WassersteinSpace.mk pm (TauCeti.hasFiniteMoment_of_boundedSpace (pm : Measure ↥illusWbar))

private theorem toMeasure_illusUniformWbar :
    ((illusUniformWbar : ProbabilityMeasure ↥illusWbar) : Measure ↥illusWbar) =
      ((1 / 2 : ℝ≥0∞) • (volume.restrict (Set.Icc (-1 : ℝ) 1))).map clampWbar := by
  unfold illusUniformWbar
  exact (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

/-- Integration against `illusUniformWbar` reduces to a normalized interval integral on `[-1, 1]`.
-/
theorem integral_illusUniformWbar {φ : ↥illusWbar → ℝ} (hφ : Continuous φ)
    {ψ : ℝ → ℝ} (hψ : ∀ t, ∀ ht : t ∈ Set.Icc (-1 : ℝ) 1,
      ψ t = φ ⟨WithLp.toLp 2 ![0, t], ⟨rfl, ht⟩⟩) :
    ∫ w, φ w ∂((illusUniformWbar : ProbabilityMeasure ↥illusWbar) : Measure ↥illusWbar) =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, ψ t := by
  rw [toMeasure_illusUniformWbar,
    integral_map continuous_clampWbar.measurable.aemeasurable hφ.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    smul_eq_mul, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have hclamp : clampWbar t = ⟨WithLp.toLp 2 ![0, t], ⟨rfl, ht⟩⟩ := by
    ext i; fin_cases i
    · rfl
    · simp [clampWbar, min_eq_right ht.2, max_eq_right ht.1]
  rw [hclamp, hψ t ht]

/-- Nonlinear perturbation vector `(0, cos(x₀) sin(5 x₁)^3)` for the 2D nonlinear dynamics. -/
@[expose] def illusNonlinearDisturbance (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, Real.cos (x 0) * Real.sin (5 * x 1) ^ 3]

@[simp]
theorem illusNonlinearDisturbance_apply (x : EuclideanSpace ℝ (Fin 2)) :
    illusNonlinearDisturbance x = WithLp.toLp 2 ![0, Real.cos (x 0) * Real.sin (5 * x 1) ^ 3] :=
  rfl

/-- Concrete 2D nonlinear discrete-time dynamics with additive stochastic disturbance. -/
@[expose] def illusNonlinearStep (x u w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(x 0) / 8 + x 1 + u 0 + w 0,
      -(x 0) / 2 + x 1 / 4 + u 1 + Real.cos (x 0) * Real.sin (5 * x 1) ^ 3 + w 1]

@[simp]
theorem illusNonlinearStep_apply (x u w : EuclideanSpace ℝ (Fin 2)) :
    illusNonlinearStep x u w = WithLp.toLp 2
      ![-(x 0) / 8 + x 1 + u 0 + w 0,
        -(x 0) / 2 + x 1 / 4 + u 1 + Real.cos (x 0) * Real.sin (5 * x 1) ^ 3 + w 1] := rfl

/-- Exact decomposition of the nonlinear step as linear dynamics driven by
`illusNonlinearDisturbance x + wbar`. -/
theorem illusNonlinearStep_eq_linearNominalStep (x u wbar : EuclideanSpace ℝ (Fin 2)) :
    illusNonlinearStep x u wbar =
      linearNominalStep illusA illusB x u (illusNonlinearDisturbance x + wbar) := by
  ext i
  fin_cases i <;>
    simp [illusNonlinearStep_apply, linearNominalStep_apply, illusNonlinearDisturbance_apply,
      illusA_apply, illusB_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- The nonlinear perturbation `illusNonlinearDisturbance x` lies in `illusWc` for all `x : ℝ²`. -/
theorem illusNonlinearDisturbance_mem_illusWc (x : EuclideanSpace ℝ (Fin 2)) :
    illusNonlinearDisturbance x ∈ (illusWc : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨rfl, abs_le.1 ?_⟩
  simp only [illusNonlinearDisturbance_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    WithLp.ofLp_toLp, abs_mul, abs_pow]
  have hcos := Real.abs_cos_le_one (x 0)
  have hsin3 : |Real.sin (5 * x 1)| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  nlinarith [abs_nonneg (Real.cos (x 0)), pow_nonneg (abs_nonneg (Real.sin (5 * x 1))) 3]

/-- The shifted nonlinear disturbance `illusNonlinearDisturbance x + wbar` stays inside `illusW`. -/
theorem illusNonlinearDisturbance_add_mem_illusW (x : EuclideanSpace ℝ (Fin 2))
    {wbar : EuclideanSpace ℝ (Fin 2)} (hw : wbar ∈ (illusWbar : Set (EuclideanSpace ℝ (Fin 2)))) :
    illusNonlinearDisturbance x + wbar ∈ (illusW : Set (EuclideanSpace ℝ (Fin 2))) :=
  illus_nonlinear_disturbance_mem_illusW x hw

/-- The induced disturbance law for `illusNonlinearDisturbance x` belongs to
`shiftedDisturbanceSet`. -/
theorem illusNonlinearDisturbance_mem_shiftedDisturbanceSet (wbar_law : ProbSpace ↥illusWbar)
    (x : ↥illusX) :
    shiftedDisturbance illusWbar illusWc illusW illus_hW_add wbar_law
        ⟨illusNonlinearDisturbance x.1, illusNonlinearDisturbance_mem_illusWc x.1⟩ ∈
      shiftedDisturbanceSet illusWbar illusWc illusW illus_hW_add wbar_law :=
  nonlinear_disturbance_mem_shiftedDisturbanceSet illusX illusWbar illusWc illusW illus_hW_add
    wbar_law (fun z : ↥illusX ↦ illusNonlinearDisturbance z.1)
    (fun z ↦ illusNonlinearDisturbance_mem_illusWc z.1) x

/-- End-to-end robust stability of the 2D numerical illustration for any horizon `N`, parameter
`τ ≥ 0`, and singleton disturbance law `ω : ProbSpace ↥illusW`. -/
theorem illus_isRobustlyStable_singleton (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (ω : ProbSpace ↥illusW) :
    let hLM := (illus_proper_and_admissible hτ (singletonAmbiguity ω)).1
    let hV := hLM.continuous_mpcValue
      (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
      (singletonAmbiguity ω) (N + 1)
    IsRobustlyStable (linearProjStep illusX illus_hX_convex illusA illusB)
      (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB) (singletonAmbiguity ω)
      (mpcFeedbackLaw (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
        illusAncillaryFamily (singletonAmbiguity ω) N
        hLM.continuous_stage hLM.continuous_terminal hV)
      (measurable_mpcFeedbackLaw
        (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
        illusAncillaryFamily (singletonAmbiguity ω) N
        hLM.continuous_stage hLM.continuous_terminal hV)
      {y : ↥illusX | y.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2)))} := by
  intro hLM hV
  rw [← illus_mpcArgminSetState_eq (N + 1) hτ (singletonAmbiguity ω)]
  exact isRobustlyStable_singleton
    (lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB)
    illusAncillaryFamily ω N hLM (illus_proper_and_admissible hτ (singletonAmbiguity ω)).2

/-- End-to-end neighborhood asymptotic stability of the 2D numerical illustration for any horizon
`N`, parameter `τ ≥ 0`, and singleton disturbance law `ω : ProbSpace ↥illusW`. -/
theorem illus_isNeighborhoodAsympStable_singleton (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (ω : ProbSpace ↥illusW) :
    let Ω := singletonAmbiguity ω
    let f := linearProjStep illusX illus_hX_convex illusA illusB
    let hf := lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB
    let hLM := (illus_proper_and_admissible hτ Ω).1
    let hV := hLM.continuous_mpcValue hf Ω (N + 1)
    let μMPC := mpcFeedbackLaw hf illusAncillaryFamily Ω N
      hLM.continuous_stage hLM.continuous_terminal hV
    let hμ := measurable_mpcFeedbackLaw hf illusAncillaryFamily Ω N
      hLM.continuous_stage hLM.continuous_terminal hV
    IsNeighborhoodAsympStable f hf Ω μMPC hμ
      {y : ↥illusX | y.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2)))} := by
  intro Ω f hf hLM hV μMPC hμ
  have hpd := illus_isPositiveDefiniteStageCost hτ
  rw [← illus_mpcArgminSetState_eq (N + 1) hτ Ω] at hpd ⊢
  exact isNeighborhoodAsympStable_singleton hf illusAncillaryFamily ω N hLM
    (illus_proper_and_admissible hτ Ω).2 hpd

/-- End-to-end neighborhood asymptotic stability for the hybrid feedback controller on the 2D
numerical illustration. -/
theorem illus_hybrid_isNeighborhoodAsympStable_singleton (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (ω : ProbSpace ↥illusW) :
    let Ω := singletonAmbiguity ω
    let hLM := (illus_proper_and_admissible hτ Ω).1
    let hf := lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB
    let hV := hLM.continuous_mpcValue hf Ω (N + 1)
    let μMPC := mpcFeedbackLaw hf illusAncillaryFamily Ω N
      hLM.continuous_stage hLM.continuous_terminal hV
    IsNeighborhoodAsympStable (linearProjStep illusX illus_hX_convex illusA illusB) hf Ω
      (hybridFeedbackLaw illusK illusTarget illus_hK_mem_target μMPC)
      (measurable_hybridFeedbackLaw illusK illusTarget illus_hK_mem_target
        (measurable_mpcFeedbackLaw hf illusAncillaryFamily Ω N
          hLM.continuous_stage hLM.continuous_terminal hV))
      {y : ↥illusX | y.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2)))} := by
  intro Ω hLM hf hV μMPC
  have hpd := illus_isPositiveDefiniteStageCost hτ
  rw [← illus_mpcArgminSetState_eq (N + 1) hτ Ω] at hpd ⊢
  exact isNeighborhoodAsympStable_hybridFeedbackLaw_singleton hf illusAncillaryFamily ω N hLM
    (illus_proper_and_admissible hτ Ω).2 hpd illusK illusTarget illus_hK_mem_target
    illus_target_forward_invariant (illus_mpcArgminSetState_eq (N + 1) hτ Ω).symm

/-- End-to-end horizon-5 (`N = 4`) neighborhood asymptotic stability for the 2D numerical
illustration under the shifted uniform disturbance `shiftedDisturbance ... illusUniformWbar wc` for
any `τ > 0` and central shift `wc : ↥illusWc`. -/
theorem illus_horizon5_uniform_isNeighborhoodAsympStable {τ : ℝ} (hτ : 0 < τ) (wc : ↥illusWc) :
    let ω := shiftedDisturbance illusWbar illusWc illusW illus_hW_add illusUniformWbar wc
    let Ω := singletonAmbiguity ω
    let f := linearProjStep illusX illus_hX_convex illusA illusB
    let hf := lipschitzWith_linearProjStep illusX illus_hX_convex illusA illusB
    let hLM := (illus_proper_and_admissible hτ.le Ω).1
    let hV := hLM.continuous_mpcValue hf Ω (4 + 1)
    let μMPC := mpcFeedbackLaw hf illusAncillaryFamily Ω 4
      hLM.continuous_stage hLM.continuous_terminal hV
    let hμMPC := measurable_mpcFeedbackLaw hf illusAncillaryFamily Ω 4
      hLM.continuous_stage hLM.continuous_terminal hV
    IsNeighborhoodAsympStable f hf Ω μMPC hμMPC
      {y : ↥illusX | y.1 ∈ (illusTarget : Set (EuclideanSpace ℝ (Fin 2)))} :=
  illus_isNeighborhoodAsympStable_singleton 4 hτ.le
    (shiftedDisturbance illusWbar illusWc illusW illus_hW_add illusUniformWbar wc)

end NumericalIllustrationBridge

end Papers.arxiv_2206_09085

end
