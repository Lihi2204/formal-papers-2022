module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, Qing Zhao,
"Co-Optimizing Distributed Energy Resources in Linear Complexity under Net Energy Metering",
arXiv:2208.09781 (v5), https://arxiv.org/abs/2208.09781 (DOI: 10.1109/TSTE.2024.3417249).
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2208_09781.Bellman

import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Multi-Stage Bellman Policy Verification for BTM DER Co-Optimization

This module formalizes the expected cumulative reward-to-go `policyValue` and multi-stage Bellman
verification theorems for the finite-horizon Markov decision process (Section II-C, Eq. (7) and
Appendix B, Lemma 1) of Ahmed S. Alahmed, Lang Tong, and Qing Zhao, *Co-Optimizing Distributed
Energy Resources in Linear Complexity under Net Energy Metering* (`arXiv:2208.09781v5`).

## Main declarations

- **Policy reward-to-go**: `policyValue`, `policyValue_def`, `policyValue_last`,
  `policyValue_castSucc`.
- **Bellman upper bounds**: `policyValue_le_bellmanValue`,
  `policyValue_le_bellmanValue_of_measurable`,
  `policyValue_le_socConstrainedBellmanValue_of_measurable`.
- **Bellman attainment / verification**: `policyValue_eq_bellmanValue_of_maximizer`,
  `policyValue_eq_bellmanValue_of_maximizer_nonneg`,
  `policyValue_eq_socConstrainedBellmanValue_of_maximizer_nsl`.

## Source correspondence

- `formulation_v7.tex` (Section II-C, Eq. (7)): `policyValue`, `policyValue_last`,
  `policyValue_castSucc`, `policyValue_le_socConstrainedBellmanValue_of_measurable`.
- `appendix_lemmas_v7.tex` (Appendix B, Lemma 1 Bellman recursion): `policyValue_le_bellmanValue`,
  `policyValue_le_bellmanValue_of_measurable`, `policyValue_eq_bellmanValue_of_maximizer`,
  `policyValue_eq_bellmanValue_of_maximizer_nonneg`,
  `policyValue_eq_socConstrainedBellmanValue_of_maximizer_nsl`.
-/

public section

namespace Papers.arxiv_2208_09781

open MeasureTheory ProbabilityTheory

/-! ### Bellman Verification Theorem for Multi-Stage Policies -/

/-- Expected cumulative reward-to-go $J_t^\mu(s_t, g_t)$ of a Markov decision policy
$\mu_t : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^K \times \mathbb{R}$ from stage $t$ to $T$. -/
noncomputable def policyValue {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ)
    (t : Fin (T + 1)) : ℝ → ℝ → ℝ :=
  Fin.reverseInduction (fun s _ ↦ terminalSalvage gamma s s0)
    (fun i VNext s g ↦
      prosumerSurplus (U i) (piPlus i) (piMinus i) 0 (μ i s g).1 (μ i s g).2 g +
        ∫ g', VNext (nextSoC tau rho s (μ i s g).2) g' ∂(κ i g)) t

/-- Unfolding definition of `policyValue`. -/
theorem policyValue_def {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ) (t : Fin (T + 1)) :
    policyValue U piPlus piMinus tau rho gamma s0 κ μ t =
      Fin.reverseInduction (fun s _ ↦ terminalSalvage gamma s s0)
        (fun i VNext s g ↦
          prosumerSurplus (U i) (piPlus i) (piMinus i) 0 (μ i s g).1 (μ i s g).2 g +
            ∫ g', VNext (nextSoC tau rho s (μ i s g).2) g' ∂(κ i g)) t := by rfl

@[simp]
theorem policyValue_last {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ) (s g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ μ (Fin.last T) s g =
      terminalSalvage gamma s s0 := by simp [policyValue]

@[simp]
theorem policyValue_castSucc {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ) (t : Fin T) (s g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ μ t.castSucc s g =
      prosumerSurplus (U t) (piPlus t) (piMinus t) 0 (μ t s g).1 (μ t s g).2 g +
        ∫ g', policyValue U piPlus piMinus tau rho gamma s0 κ μ t.succ
          (nextSoC tau rho s (μ t s g).2) g' ∂(κ t g) := by simp [policyValue]

private lemma stageCooptObjective_linear_growth_of_mem {K : ℕ} {U : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {eUnder eOver : ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hU_cont : ∀ k, ContinuousOn (U k) (Set.Icc 0 (dBar k))) (piPlus piMinus tau rho gamma : ℝ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ u ∈ nslActionSet dBar eUnder eOver, ∀ g,
      |stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 g| ≤ C + D * |g| := by
  obtain ⟨uMin, _, hMin⟩ := (isCompact_nslActionSet dBar eUnder eOver).exists_isMinOn
    (nslActionSet_nonempty hdBar heUnder heOver)
    (continuousOn_stageCooptObjective hU_cont piPlus piMinus tau rho gamma eUnder eOver 0)
  obtain ⟨uMax, _, hMax⟩ := (isCompact_nslActionSet dBar eUnder eOver).exists_isMaxOn
    (nslActionSet_nonempty hdBar heUnder heOver)
    (continuousOn_stageCooptObjective hU_cont piPlus piMinus tau rho gamma eUnder eOver 0)
  let vMin := stageCooptObjective U piPlus piMinus tau rho gamma uMin.1 uMin.2 0
  let vMax := stageCooptObjective U piPlus piMinus tau rho gamma uMax.1 uMax.2 0
  let M₀ := max |vMin| |vMax|
  refine ⟨M₀, |piPlus| + |piMinus|, by positivity, by positivity, fun u hu g ↦ ?_⟩
  have h0_bound : |stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 0| ≤ M₀ := by
    rw [abs_le]
    refine ⟨?_, le_trans (hMax hu) (le_trans (le_abs_self vMax) (le_max_right _ _))⟩
    have hlo : vMin ≤ stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 0 := hMin hu
    linarith [neg_abs_le vMin, le_max_left |vMin| |vMax|]
  have heq : stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 g -
      stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 0 =
      nemPayment piPlus piMinus 0 (netConsumption u.1 u.2 0) -
        nemPayment piPlus piMinus 0 (netConsumption u.1 u.2 g) := by
    rw [stageCooptObjective_def, stageCooptObjective_def, prosumerSurplus_def,
      prosumerSurplus_def]; ring
  have hz : |netConsumption u.1 u.2 0 - netConsumption u.1 u.2 g| = |g| := by
    rw [netConsumption_def, netConsumption_def]; ring_nf
  have hdiff : |stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 g -
      stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 0| ≤
      (|piPlus| + |piMinus|) * |g| := by rw [heq, ← hz]; exact abs_nemPayment_sub_le _ _ _ _
  have htri := abs_add_le (stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 0)
    (stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 g -
      stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 0)
  rw [add_sub_cancel] at htri; linarith

section PolicyVerification

variable {T K : ℕ} {U : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
  {piPlus piMinus : Fin T → ℝ} {tau rho gamma eUnder eOver s0 : ℝ}
  {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)] (hMom : HasLinearFirstMoment κ)
  (hdBar : ∀ k, 0 ≤ dBar k) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
  (hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)))

include hMom hdBar heUnder heOver hU_cont in
/-- Bellman upper bound for any stagewise-feasible state-dependent policy $\mu_t(s_t, g_t)$ with
strongly measurable stage objective and measurable storage decision: $J_t^\mu(s, g) \le V_t(s, g)$
across all stages and states. -/
theorem policyValue_le_bellmanValue {μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ t s g, μ t s g ∈ nslActionSet dBar eUnder eOver)
    (hMeasObj : ∀ t, StronglyMeasurable (fun sg : ℝ × ℝ ↦
      stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma
        (μ t sg.1 sg.2).1 (μ t sg.1 sg.2).2 sg.2))
    (hMeasE : ∀ t, Measurable (fun sg : ℝ × ℝ ↦ (μ t sg.1 sg.2).2))
    (t : Fin (T + 1)) (s g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ μ t s g ≤
      bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g := by
  have hDecomp : ∀ r : Fin (T + 1), ∃ w : ℝ × ℝ → ℝ, StronglyMeasurable w ∧
      (∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ s' g', |w (s', g')| ≤ C + D * |g'|) ∧
      (∀ s' g', policyValue U piPlus piMinus tau rho gamma s0 κ μ r s' g' =
        terminalSalvage gamma s' s0 + w (s', g')) ∧
      (∀ s' g', policyValue U piPlus piMinus tau rho gamma s0 κ μ r s' g' ≤
        bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ r s' g') := by
    intro r; induction r using Fin.reverseInduction with
    | last =>
      exact ⟨fun _ ↦ 0, stronglyMeasurable_const, ⟨0, 0, le_rfl, le_rfl, fun _ _ ↦ by simp⟩,
        fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    | cast i ih =>
      rcases ih with ⟨wNext, hw_meas, ⟨C, D, hC, hD, hw_lin⟩, hw_eq, hw_le⟩
      rcases hasLinearFirstMoment_iff.mp hMom i with ⟨A, B', hA, hB', hMom_i⟩
      rcases stageCooptObjective_linear_growth_of_mem hdBar heUnder heOver (hU_cont i)
        (piPlus i) (piMinus i) tau rho gamma with ⟨C₀, D₀, hC₀, hD₀, hStage_lin⟩
      let nextS : ℝ × ℝ → ℝ := fun sg ↦ nextSoC tau rho sg.1 (μ i sg.1 sg.2).2
      have hMeasNextS : Measurable nextS := by
        have hEq : nextS = fun sg ↦ sg.1 + socDelta tau rho (μ i sg.1 sg.2).2 :=
          funext fun sg ↦ nextSoC_def tau rho sg.1 (μ i sg.1 sg.2).2
        rw [hEq]
        exact measurable_fst.add ((continuous_socDelta tau rho).measurable.comp (hMeasE i))
      have hw_int_meas : StronglyMeasurable
          (fun sg : ℝ × ℝ ↦ ∫ g'', wNext (nextS sg, g'') ∂(κ i sg.2)) := by
        have hcomp :=
          hw_meas.comp_measurable ((hMeasNextS.comp measurable_fst).prodMk measurable_snd)
        simpa [Kernel.comap_apply] using
          hcomp.integral_kernel_prod_right' (κ := Kernel.comap (κ i) Prod.snd measurable_snd)
      have hw_int (s' g' : ℝ) :
          Integrable (fun g'' ↦ wNext (nextS (s', g'), g'')) (κ i g') ∧
            |∫ g'', wNext (nextS (s', g'), g'') ∂(κ i g')| ≤ (C + D * A) + (D * B') * |g'| :=
        integrable_and_integral_bound_of_linear_growth hMom_i
          (hw_meas.comp_measurable (measurable_const.prodMk measurable_id)) hD
          (hw_lin (nextS (s', g'))) g'
      let w : ℝ × ℝ → ℝ := fun sg ↦
        stageCooptObjective (U i) (piPlus i) (piMinus i) tau rho gamma
            (μ i sg.1 sg.2).1 (μ i sg.1 sg.2).2 sg.2 + ∫ g'', wNext (nextS sg, g'') ∂(κ i sg.2)
      refine ⟨w, (hMeasObj i).add hw_int_meas,
        ⟨C₀ + (C + D * A), D₀ + D * B', by positivity, by positivity, fun s' g' ↦ ?_⟩,
        fun s' g' ↦ ?_, fun s' g' ↦ ?_⟩
      · have htri := abs_add_le (stageCooptObjective (U i) (piPlus i) (piMinus i) tau rho gamma
          (μ i s' g').1 (μ i s' g').2 g') (∫ g'', wNext (nextS (s', g'), g'') ∂(κ i g'))
        dsimp [w]; linarith [(hw_int s' g').2, hStage_lin (μ i s' g') (hFeas i s' g') g']
      · have hfun : (fun g'' ↦ policyValue U piPlus piMinus tau rho gamma s0 κ μ i.succ
            (nextSoC tau rho s' (μ i s' g').2) g'') =
            fun g'' ↦ terminalSalvage gamma (nextSoC tau rho s' (μ i s' g').2) s0 +
              wNext (nextS (s', g'), g'') := funext (hw_eq _)
        rw [policyValue_castSucc, hfun, integral_add (integrable_const _) (hw_int s' g').1,
          nextSoC_def, terminalSalvage_def, terminalSalvage_def]
        dsimp [w]; rw [stageCooptObjective_def]; simp; ring
      · have hInt_p : Integrable (fun g'' ↦ policyValue U piPlus piMinus tau rho gamma s0 κ μ
            i.succ (nextSoC tau rho s' (μ i s' g').2) g'') (κ i g') :=
          (funext (hw_eq _)) ▸ (integrable_const _).add (hw_int s' g').1
        have hInt_V := integrable_bellmanValue_succ (piPlus := piPlus) (piMinus := piMinus)
          (tau := tau) (rho := rho) (gamma := gamma) (s0 := s0) hMom hdBar heUnder heOver hU_cont i
          (nextSoC tau rho s' (μ i s' g').2) g'
        have hInt_le := integral_mono hInt_p hInt_V (hw_le _)
        have hub : prosumerSurplus (U i) (piPlus i) (piMinus i) 0 (μ i s' g').1 (μ i s' g').2 g' +
            (∫ g'', bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ i.succ
              (nextSoC tau rho s' (μ i s' g').2) g'' ∂(κ i g')) ≤
            bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ
              i.castSucc s' g' := by
          rw [bellmanValue_castSucc]
          exact le_csSup (bddAbove_bellmanValue_stageSet hMom hdBar heUnder heOver hU_cont i s' g')
            (Set.mem_image_of_mem _ (hFeas i s' g'))
        rw [policyValue_castSucc]; linarith
  exact (hDecomp t).choose_spec.2.2.2 s g

include hMom hdBar heUnder heOver hU_cont in
/-- Bellman upper bound for any jointly measurable stagewise-feasible state-dependent policy
$\mu_t : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^K \times \mathbb{R}$. -/
theorem policyValue_le_bellmanValue_of_measurable {μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ t s g, μ t s g ∈ nslActionSet dBar eUnder eOver)
    (hMeas : ∀ t, Measurable (Function.uncurry (μ t))) (t : Fin (T + 1)) (s g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ μ t s g ≤
      bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g := by
  refine policyValue_le_bellmanValue hMom hdBar heUnder heOver hU_cont hFeas
    (fun i ↦ ?_) (fun i ↦ (hMeas i).snd) t s g
  have h_eq : (fun sg : ℝ × ℝ ↦ stageCooptObjective (U i) (piPlus i) (piMinus i) tau rho gamma
      (μ i sg.1 sg.2).1 (μ i sg.1 sg.2).2 sg.2) =
      fun sg : ℝ × ℝ ↦ (∑ k, U i k ((μ i sg.1 sg.2).1 k)) -
        nemPayment (piPlus i) (piMinus i) 0
          ((∑ k, (μ i sg.1 sg.2).1 k) + (μ i sg.1 sg.2).2 - sg.2) +
        gamma * socDelta tau rho (μ i sg.1 sg.2).2 := by
    ext sg; rw [stageCooptObjective_def, prosumerSurplus_def, totalUtility_def, netConsumption_def,
      totalConsumption_def]
  rw [h_eq]
  have hU_m : Measurable (fun sg : ℝ × ℝ ↦ ∑ k, U i k ((μ i sg.1 sg.2).1 k)) := by
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    let mSub : ℝ × ℝ → Set.Icc 0 (dBar k) := fun sg ↦
      ⟨(μ i sg.1 sg.2).1 k,
        (mem_consumptionSet_iff.mp (mem_nslActionSet_iff.mp (hFeas i sg.1 sg.2)).1) k⟩
    have hmSub : Measurable mSub :=
      Measurable.subtype_mk ((measurable_pi_apply k).comp (hMeas i).fst)
    exact (continuousOn_iff_continuous_domRestrict.mp (hU_cont i k)).measurable.comp hmSub
  have hnet_m : Measurable (fun sg : ℝ × ℝ ↦
      (∑ k, (μ i sg.1 sg.2).1 k) + (μ i sg.1 sg.2).2 - sg.2) :=
    ((Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_pi_apply k).comp (hMeas i).fst).add (hMeas i).snd).sub measurable_snd
  exact ((hU_m.sub ((continuous_nemPayment (piPlus i) (piMinus i) 0).measurable.comp hnet_m)).add
    (measurable_const.mul
      ((continuous_socDelta tau rho).measurable.comp (hMeas i).snd))).stronglyMeasurable

include hMom hdBar heUnder heOver hU_cont in
/-- Multi-stage Bellman verification theorem: if $\mu_t(g_t)$ is feasible and maximizes
`stageCooptObjective` for every $t < T$ and $g \in \mathbb{R}$, then $J_t^\mu(s, g) = V_t(s, g)$. -/
theorem policyValue_eq_bellmanValue_of_maximizer {μ : Fin T → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ t g, μ t g ∈ nslActionSet dBar eUnder eOver)
    (hMax : ∀ t g, ∀ u ∈ nslActionSet dBar eUnder eOver,
      stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma u.1 u.2 g ≤
        stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma (μ t g).1 (μ t g).2 g)
    (t : Fin (T + 1)) (s g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ (fun i _ g' ↦ μ i g') t s g =
      bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g := by
  induction t using Fin.reverseInduction generalizing s g with
  | last => simp
  | cast i ih =>
    rw [policyValue_castSucc, bellmanValue_castSucc_eq_optStageValue_add_integral
      hMom hdBar heUnder heOver hU_cont i s g]
    have hfun : (fun g' ↦ policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun j _ g'' ↦ μ j g'') i.succ (nextSoC tau rho s (μ i g).2) g') =
        fun g' ↦ bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ i.succ s g' +
          gamma * socDelta tau rho (μ i g).2 := funext fun g' ↦ by
      rw [ih (nextSoC tau rho s (μ i g).2) g', nextSoC_def]
      exact prop_MVoS_shift hMom hdBar heUnder heOver hU_cont
        i.succ s (socDelta tau rho (μ i g).2) g'
    have hInt_V := integrable_bellmanValue_succ (piPlus := piPlus) (piMinus := piMinus)
      (tau := tau) (rho := rho) (gamma := gamma) (s0 := s0) hMom hdBar heUnder heOver hU_cont i s g
    rw [hfun, integral_add hInt_V (integrable_const _),
      optStageValue_eq_of_maximizer (hU_cont i) (piPlus i) (piMinus i) tau rho gamma g
        (hFeas i g) (hMax i g), stageCooptObjective_def]
    simp; ring

include hMom hdBar heUnder heOver hU_cont in
/-- Multi-stage Bellman verification on $[0, \infty)$: when $\kappa_t(g)((-\infty, 0)) = 0$ and
$\mu_t(g_t)$ maximizes `stageCooptObjective` for all $g_t \ge 0$, $J_t^\mu(s, g) = V_t(s, g)$
holds for all $g \ge 0$. -/
theorem policyValue_eq_bellmanValue_of_maximizer_nonneg
    (hNonnegSupp : ∀ t g, (κ t g) (Set.Iio 0) = 0) {μ : Fin T → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ t, ∀ g ≥ 0, μ t g ∈ nslActionSet dBar eUnder eOver)
    (hMax : ∀ t, ∀ g ≥ 0, ∀ u ∈ nslActionSet dBar eUnder eOver,
      stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma u.1 u.2 g ≤
        stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma (μ t g).1 (μ t g).2 g)
    (t : Fin (T + 1)) (s : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    policyValue U piPlus piMinus tau rho gamma s0 κ (fun i _ g' ↦ μ i g') t s g =
      bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g := by
  induction t using Fin.reverseInduction generalizing s g with
  | last => simp
  | cast i ih =>
    rw [policyValue_castSucc, bellmanValue_castSucc_eq_optStageValue_add_integral
      hMom hdBar heUnder heOver hU_cont i s g]
    have hae_nonneg : ∀ᵐ g' ∂(κ i g), 0 ≤ g' := by
      rw [ae_iff]; exact (show {g' : ℝ | ¬ 0 ≤ g'} = Set.Iio 0 by ext g'; simp) ▸ hNonnegSupp i g
    have hae_eq : (fun g' ↦ policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun j _ g'' ↦ μ j g'') i.succ (nextSoC tau rho s (μ i g).2) g') =ᵐ[κ i g]
        fun g' ↦ bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ i.succ s g' +
          gamma * socDelta tau rho (μ i g).2 := by
      filter_upwards [hae_nonneg] with g' hg'
      rw [ih (nextSoC tau rho s (μ i g).2) hg', nextSoC_def]
      exact prop_MVoS_shift hMom hdBar heUnder heOver hU_cont
        i.succ s (socDelta tau rho (μ i g).2) g'
    have hInt_V := integrable_bellmanValue_succ (piPlus := piPlus) (piMinus := piMinus)
      (tau := tau) (rho := rho) (gamma := gamma) (s0 := s0) hMom hdBar heUnder heOver hU_cont i s g
    rw [integral_congr_ae hae_eq, integral_add hInt_V (integrable_const _),
      optStageValue_eq_of_maximizer (hU_cont i) (piPlus i) (piMinus i) tau rho gamma g
        (hFeas i g hg) (hMax i g hg), stageCooptObjective_def]
    simp; ring

end PolicyVerification

/-- Multi-stage Bellman verification for `socConstrainedBellmanValue` on the remaining-stage
non-binding SoC tube and non-negative generation domain $[0, \infty)$. -/
theorem policyValue_eq_socConstrainedBellmanValue_of_maximizer_nsl {T K : ℕ}
    {U : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ} {piPlus piMinus : Fin T → ℝ}
    {tau rho gamma B eUnder eOver s0 : ℝ} {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
    (hMom : HasLinearFirstMoment κ) (hNonnegSupp : ∀ t g, (κ t g) (Set.Iio 0) = 0)
    (hdBar : ∀ k, 0 ≤ dBar k) (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)))
    {μ : Fin T → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ t, ∀ g ≥ 0, μ t g ∈ nslActionSet dBar eUnder eOver)
    (hMax : ∀ t, ∀ g ≥ 0, ∀ u ∈ nslActionSet dBar eUnder eOver,
      stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma u.1 u.2 g ≤
        stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma (μ t g).1 (μ t g).2 g)
    (t : Fin (T + 1)) {s g : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (hg : 0 ≤ g) :
    policyValue U piPlus piMinus tau rho gamma s0 κ (fun i _ g' ↦ μ i g') t s g =
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ t s g := by
  rw [socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus gamma B s0 κ
    htau hrho heUnder heOver t hs_lo hs_hi g]
  exact policyValue_eq_bellmanValue_of_maximizer_nonneg hMom hdBar heUnder heOver hU_cont
    hNonnegSupp hFeas hMax t s hg

/-- Bellman upper bound for `socConstrainedBellmanValue` on the remaining-stage non-binding SoC tube
for any jointly measurable state-dependent policy $\mu$ taking `socActionSet`-feasible actions on
$[0, B]$. -/
theorem policyValue_le_socConstrainedBellmanValue_of_measurable {T K : ℕ}
    {U : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ} {piPlus piMinus : Fin T → ℝ}
    {tau rho gamma B eUnder eOver s0 : ℝ} {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
    (hMom : HasLinearFirstMoment κ) (hdBar : ∀ k, 0 ≤ dBar k) (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)))
    {μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ t, ∀ s ∈ Set.Icc 0 B, ∀ g, μ t s g ∈ socActionSet dBar tau rho B eUnder eOver s)
    (hMeas : ∀ t, Measurable (Function.uncurry (μ t))) (t : Fin (T + 1)) {s : ℝ} (g : ℝ)
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) :
    policyValue U piPlus piMinus tau rho gamma s0 κ μ t s g ≤
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ t s g := by
  classical
  let μExt : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ :=
    fun i s' g' ↦ if s' ∈ Set.Icc 0 B then μ i s' g' else (0, 0)
  have hFeasExt : ∀ i s' g', μExt i s' g' ∈ nslActionSet dBar eUnder eOver := fun i s' g' ↦ by
    by_cases hs' : s' ∈ Set.Icc 0 B
    · simp only [μExt, hs', ↓reduceIte]; exact (mem_socActionSet_iff.mp (hFeas i s' hs' g')).1
    · simp only [μExt, hs', ↓reduceIte]
      exact mem_nslActionSet_iff.mpr
        ⟨mem_consumptionSet_iff.mpr fun k ↦ ⟨le_rfl, hdBar k⟩, ⟨by linarith, heOver⟩⟩
  have hMeasExt : ∀ i, Measurable (Function.uncurry (μExt i)) := fun i ↦ by
    have hEq : Function.uncurry (μExt i) = fun sg : ℝ × ℝ ↦
        if sg.1 ∈ Set.Icc 0 B then Function.uncurry (μ i) sg else (0, 0) :=
      funext fun ⟨_, _⟩ ↦ rfl
    rw [hEq]; exact Measurable.ite (measurableSet_Icc.preimage measurable_fst) (hMeas i)
      measurable_const
  have hValEq : ∀ r : Fin (T + 1), ∀ s' ∈ Set.Icc 0 B, ∀ g',
      policyValue U piPlus piMinus tau rho gamma s0 κ μ r s' g' =
        policyValue U piPlus piMinus tau rho gamma s0 κ μExt r s' g' := fun r ↦ by
    induction r using Fin.reverseInduction with
    | last => intro _ _ _; simp
    | cast i ih =>
      intro s' hs' g'
      have hμ : μExt i s' g' = μ i s' g' := by simp only [μExt, hs', ↓reduceIte]
      have hNext := (mem_socActionSet_iff.mp (hFeas i s' hs' g')).2
      rw [policyValue_castSucc, policyValue_castSucc, hμ]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall (ih _ hNext))
  have hrem_nn : 0 ≤ (T : ℝ) - (t.val : ℝ) := sub_nonneg.mpr (by exact_mod_cast t.is_le)
  have hs_mem : s ∈ Set.Icc 0 B :=
    ⟨le_trans (div_nonneg (mul_nonneg hrem_nn heUnder) (le_of_lt hrho)) hs_lo,
      by linarith [mul_nonneg (mul_nonneg hrem_nn (le_of_lt htau)) heOver]⟩
  rw [hValEq t s hs_mem g, socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus
    gamma B s0 κ htau hrho heUnder heOver t hs_lo hs_hi g]
  exact policyValue_le_bellmanValue_of_measurable hMom hdBar heUnder heOver hU_cont hFeasExt
    hMeasExt t s g

end Papers.arxiv_2208_09781

end
