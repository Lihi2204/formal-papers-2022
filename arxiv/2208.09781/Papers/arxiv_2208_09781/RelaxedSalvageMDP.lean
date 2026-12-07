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

public import Papers.arxiv_2208_09781.PolicyVerification
public import Papers.arxiv_2208_09781.RelaxedSalvage

/-!
# Multi-Stage MDP Bellman Optimality under Relaxed Salvage Regimes (Appendix B)

This module connects the five non-sandwiched salvage value regimes of Appendix B
(`AppendixB_R1arX.tex`, Propositions 5, 6, and 7: `\label{prop:PolicyCase1}`,
`\label{prop:PolicyCase2}`, `\label{prop:PolicyCase3}`) in
`Papers.«arxiv-2208.09781».RelaxedSalvage` to the multi-stage stochastic dynamic programming
formulation (`bellmanValue`, `socConstrainedBellmanValue`, and `policyValue`) under Assumption A2
(non-binding state-of-charge limits) for Ahmed S. Alahmed, Lang Tong, and Qing Zhao,
*Co-Optimizing Distributed Energy Resources in Linear Complexity under Net Energy Metering*
(`arXiv:2208.09781v5`).

## Main declarations

- **Multi-stage Appendix B policies**: `case1CooptPolicy`, `case2CooptPolicy`, `case3CooptPolicy`.
- **Multi-stage Bellman & SoC-constrained MDP optimality**:
  `prop_PolicyCase1a_policyValue_eq_socConstrainedBellmanValue`,
  `prop_PolicyCase1a_optimal_mdp_policy`,
  `prop_PolicyCase1b_policyValue_eq_socConstrainedBellmanValue`,
  `prop_PolicyCase1b_optimal_mdp_policy`,
  `prop_PolicyCase1c_policyValue_eq_socConstrainedBellmanValue`,
  `prop_PolicyCase1c_optimal_mdp_policy`,
  `prop_PolicyCase2_policyValue_eq_socConstrainedBellmanValue`,
  `prop_PolicyCase2_optimal_mdp_policy`,
  `prop_PolicyCase3_policyValue_eq_socConstrainedBellmanValue`,
  `prop_PolicyCase3_optimal_mdp_policy`.

## Source correspondence

- `AppendixB_R1arX.tex`:
  - Proposition 5 (`\label{prop:PolicyCase1}`, lines 16–35):
    `case1CooptPolicy`, `prop_PolicyCase1a_policyValue_eq_socConstrainedBellmanValue`,
    `prop_PolicyCase1a_optimal_mdp_policy`,
    `prop_PolicyCase1b_policyValue_eq_socConstrainedBellmanValue`,
    `prop_PolicyCase1b_optimal_mdp_policy`,
    `prop_PolicyCase1c_policyValue_eq_socConstrainedBellmanValue`,
    `prop_PolicyCase1c_optimal_mdp_policy`.
  - Proposition 6 (`\label{prop:PolicyCase2}`, lines 37–65):
    `case2CooptPolicy`, `prop_PolicyCase2_policyValue_eq_socConstrainedBellmanValue`,
    `prop_PolicyCase2_optimal_mdp_policy`.
  - Proposition 7 (`\label{prop:PolicyCase3}`, lines 68–96):
    `case3CooptPolicy`, `prop_PolicyCase3_policyValue_eq_socConstrainedBellmanValue`,
    `prop_PolicyCase3_optimal_mdp_policy`.
-/

public section

namespace Papers.arxiv_2208_09781

open MeasureTheory ProbabilityTheory

/-! ### Multi-Stage Relaxed-Salvage Policies -/

/-- Multi-stage Case 1 policy with constant stage storage action $e^\ast$
($-\underline{e}$ in Case 1(a), $\overline{e}$ in Case 1(b), or $0$ in Case 1(c)). -/
noncomputable def case1CooptPolicy {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (eStar : ℝ) (t : Fin T) (g : ℝ) : (Fin K → ℝ) × ℝ :=
  (case1OptDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) eStar g, eStar)

theorem case1CooptPolicy_def {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (eStar : ℝ) (t : Fin T) (g : ℝ) :
    case1CooptPolicy LInv dBar piPlus piMinus eStar t g =
      (case1OptDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) eStar g, eStar) := by rfl

/-- Multi-stage Case 2 policy ($\tau \gamma \le \pi_t^- \le \gamma / \rho \le \pi_t^+$,
never charges). -/
noncomputable def case2CooptPolicy {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (gamma rho eUnder : ℝ) (t : Fin T) (g : ℝ) : (Fin K → ℝ) × ℝ :=
  (case2OptDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) gamma rho eUnder g,
    case2OptStorageControl (LInv t) dBar gamma rho eUnder g)

theorem case2CooptPolicy_def {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (gamma rho eUnder : ℝ) (t : Fin T) (g : ℝ) :
    case2CooptPolicy LInv dBar piPlus piMinus gamma rho eUnder t g =
      (case2OptDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) gamma rho eUnder g,
        case2OptStorageControl (LInv t) dBar gamma rho eUnder g) := by rfl

/-- Multi-stage Case 3 policy ($\pi_t^- \le \tau \gamma \le \pi_t^+ \le \gamma / \rho$,
never discharges). -/
noncomputable def case3CooptPolicy {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (gamma tau eOver : ℝ) (t : Fin T) (g : ℝ) : (Fin K → ℝ) × ℝ :=
  (case3OptDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) gamma tau eOver g,
    case3OptStorageControl (LInv t) dBar gamma tau eOver g)

theorem case3CooptPolicy_def {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (gamma tau eOver : ℝ) (t : Fin T) (g : ℝ) :
    case3CooptPolicy LInv dBar piPlus piMinus gamma tau eOver t g =
      (case3OptDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) gamma tau eOver g,
        case3OptStorageControl (LInv t) dBar gamma tau eOver g) := by rfl

/-! ### Multi-Stage Bellman Optimality under Non-Binding SoC Limits (A2) -/

section RelaxedMDP

variable {T K : ℕ} {U L LInv : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
  {piPlus piMinus : Fin T → ℝ} {tau rho gamma B eUnder eOver s0 : ℝ}
  {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
  (hMom : HasLinearFirstMoment κ) (hdBar : ∀ k, 0 ≤ dBar k)
  (htau : 0 < tau) (hrho : 0 < rho) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
  (hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x)
  (hAnti : ∀ t k, Antitone (L t k))
  (hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k))
  (hCont : ∀ t k, Continuous (LInv t k))

include hMom hdBar htau hrho heUnder heOver hDeriv in
private lemma policyValue_eq_socConstrainedBellmanValue_of_stageMax
    {π : Fin T → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ i g', π i g' ∈ nslActionSet dBar eUnder eOver)
    (hMax : ∀ i g', ∀ u ∈ nslActionSet dBar eUnder eOver,
      stageCooptObjective (U i) (piPlus i) (piMinus i) tau rho gamma u.1 u.2 g' ≤
        stageCooptObjective (U i) (piPlus i) (piMinus i) tau rho gamma (π i g').1 (π i g').2 g')
    (t : Fin (T + 1)) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ (fun i _ g' ↦ π i g') t s g =
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ t s g := by
  have hU_cont : ∀ i k, ContinuousOn (U i k) (Set.Icc 0 (dBar k)) :=
    fun i k x hx ↦ (hDeriv i k x hx).continuousAt.continuousWithinAt
  rw [socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus gamma B s0 κ
    htau hrho heUnder heOver t hs_lo hs_hi g]
  exact policyValue_eq_bellmanValue_of_maximizer hMom hdBar heUnder heOver hU_cont hFeas hMax t s g

include hMom hdBar htau hrho heUnder heOver hDeriv hAnti hRightInv hCont in
/-- Multi-stage Bellman attainment for Proposition 5(a) ($\tau \gamma \le \gamma / \rho \le
\pi_t^- \le \pi_t^+$ for all $t$): `case1CooptPolicy` with $e^\ast = -\underline{e}$ attains
`socConstrainedBellmanValue` on the remaining-stage NSL tube. -/
theorem prop_PolicyCase1a_policyValue_eq_socConstrainedBellmanValue
    (hEff : tau * gamma ≤ gamma / rho) (hRho : ∀ t, gamma / rho ≤ piMinus t)
    (hPi : ∀ t, piMinus t ≤ piPlus t) (t : Fin (T + 1)) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ case1CooptPolicy LInv dBar piPlus piMinus (-eUnder) i g') t s g =
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ t s g := by
  refine policyValue_eq_socConstrainedBellmanValue_of_stageMax hMom hdBar htau hrho heUnder heOver
    hDeriv (fun i g' ↦ by
      rw [case1CooptPolicy_def, mem_nslActionSet_iff]
      exact ⟨case1OptDeviceConsumption_mem_consumptionSet (LInv i) hdBar _ _ _ g',
        ⟨le_rfl, by linarith⟩⟩) (fun i g' u hu ↦ ?_) t hs_lo hs_hi g
  obtain ⟨hd_u, he_u⟩ := mem_nslActionSet_iff.mp hu
  exact prop_PolicyCase1a_maximizes_stageCooptObjective hdBar (hDeriv i) (hAnti i) (hRightInv i)
    (hCont i) heUnder hEff (hRho i) (hPi i) g' hd_u he_u

include hMom hdBar htau hrho heUnder heOver hDeriv hAnti hRightInv hCont in
/-- Global multi-stage MDP optimality of Proposition 5(a) over all measurable SoC-feasible
state-dependent policies on the remaining-stage NSL tube. -/
theorem prop_PolicyCase1a_optimal_mdp_policy
    (hEff : tau * gamma ≤ gamma / rho) (hRho : ∀ t, gamma / rho ≤ piMinus t)
    (hPi : ∀ t, piMinus t ≤ piPlus t)
    {μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ i, ∀ s' ∈ Set.Icc 0 B, ∀ g', μ i s' g' ∈ socActionSet dBar tau rho B eUnder eOver s')
    (hMeas : ∀ i, Measurable (Function.uncurry (μ i))) (t : Fin (T + 1)) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ μ t s g ≤
      policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ case1CooptPolicy LInv dBar piPlus piMinus (-eUnder) i g') t s g := by
  have hU_cont : ∀ i k, ContinuousOn (U i k) (Set.Icc 0 (dBar k)) :=
    fun i k x hx ↦ (hDeriv i k x hx).continuousAt.continuousWithinAt
  rw [prop_PolicyCase1a_policyValue_eq_socConstrainedBellmanValue hMom hdBar htau hrho heUnder
    heOver hDeriv hAnti hRightInv hCont hEff hRho hPi t hs_lo hs_hi g]
  exact policyValue_le_socConstrainedBellmanValue_of_measurable hMom hdBar htau hrho heUnder heOver
    hU_cont hFeas hMeas t g hs_lo hs_hi

include hMom hdBar htau hrho heUnder heOver hDeriv hAnti hRightInv hCont in
/-- Multi-stage Bellman attainment for Proposition 5(b) ($\pi_t^- \le \pi_t^+ \le \tau \gamma \le
\gamma / \rho$ for all $t$): `case1CooptPolicy` with $e^\ast = \overline{e}$ attains
`socConstrainedBellmanValue` on the remaining-stage NSL tube. -/
theorem prop_PolicyCase1b_policyValue_eq_socConstrainedBellmanValue
    (hPi : ∀ t, piMinus t ≤ piPlus t) (hTau : ∀ t, piPlus t ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (t : Fin (T + 1)) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ case1CooptPolicy LInv dBar piPlus piMinus eOver i g') t s g =
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ t s g := by
  refine policyValue_eq_socConstrainedBellmanValue_of_stageMax hMom hdBar htau hrho heUnder heOver
    hDeriv (fun i g' ↦ by
      rw [case1CooptPolicy_def, mem_nslActionSet_iff]
      exact ⟨case1OptDeviceConsumption_mem_consumptionSet (LInv i) hdBar _ _ _ g',
        ⟨by linarith, le_rfl⟩⟩) (fun i g' u hu ↦ ?_) t hs_lo hs_hi g
  obtain ⟨hd_u, he_u⟩ := mem_nslActionSet_iff.mp hu
  exact prop_PolicyCase1b_maximizes_stageCooptObjective hdBar (hDeriv i) (hAnti i) (hRightInv i)
    (hCont i) heOver (hPi i) (hTau i) hEff g' hd_u he_u

include hMom hdBar htau hrho heUnder heOver hDeriv hAnti hRightInv hCont in
/-- Global multi-stage MDP optimality of Proposition 5(b) over all measurable SoC-feasible
state-dependent policies on the remaining-stage NSL tube. -/
theorem prop_PolicyCase1b_optimal_mdp_policy
    (hPi : ∀ t, piMinus t ≤ piPlus t) (hTau : ∀ t, piPlus t ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho)
    {μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ i, ∀ s' ∈ Set.Icc 0 B, ∀ g', μ i s' g' ∈ socActionSet dBar tau rho B eUnder eOver s')
    (hMeas : ∀ i, Measurable (Function.uncurry (μ i))) (t : Fin (T + 1)) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ μ t s g ≤
      policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ case1CooptPolicy LInv dBar piPlus piMinus eOver i g') t s g := by
  have hU_cont : ∀ i k, ContinuousOn (U i k) (Set.Icc 0 (dBar k)) :=
    fun i k x hx ↦ (hDeriv i k x hx).continuousAt.continuousWithinAt
  rw [prop_PolicyCase1b_policyValue_eq_socConstrainedBellmanValue hMom hdBar htau hrho heUnder
    heOver hDeriv hAnti hRightInv hCont hPi hTau hEff t hs_lo hs_hi g]
  exact policyValue_le_socConstrainedBellmanValue_of_measurable hMom hdBar htau hrho heUnder heOver
    hU_cont hFeas hMeas t g hs_lo hs_hi

include hMom hdBar htau hrho heUnder heOver hDeriv hAnti hRightInv hCont in
/-- Multi-stage Bellman attainment for Proposition 5(c) ($\tau \gamma \le \pi_t^- \le \pi_t^+ \le
\gamma / \rho$ for all $t$): `case1CooptPolicy` with $e^\ast = 0$ attains
`socConstrainedBellmanValue` on the remaining-stage NSL tube. -/
theorem prop_PolicyCase1c_policyValue_eq_socConstrainedBellmanValue
    (hTau : ∀ t, tau * gamma ≤ piMinus t) (hPi : ∀ t, piMinus t ≤ piPlus t)
    (hRho : ∀ t, piPlus t ≤ gamma / rho) (t : Fin (T + 1)) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ case1CooptPolicy LInv dBar piPlus piMinus 0 i g') t s g =
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ t s g := by
  refine policyValue_eq_socConstrainedBellmanValue_of_stageMax hMom hdBar htau hrho heUnder heOver
    hDeriv (fun i g' ↦ by
      rw [case1CooptPolicy_def, mem_nslActionSet_iff]
      exact ⟨case1OptDeviceConsumption_mem_consumptionSet (LInv i) hdBar _ _ _ g',
        ⟨by linarith, heOver⟩⟩) (fun i g' u hu ↦ ?_) t hs_lo hs_hi g
  obtain ⟨hd_u, _⟩ := mem_nslActionSet_iff.mp hu
  exact prop_PolicyCase1c_maximizes_stageCooptObjective hdBar (hDeriv i) (hAnti i) (hRightInv i)
    (hCont i) (hTau i) (hPi i) (hRho i) g' hd_u u.2

include hMom hdBar htau hrho heUnder heOver hDeriv hAnti hRightInv hCont in
/-- Global multi-stage MDP optimality of Proposition 5(c) over all measurable SoC-feasible
state-dependent policies on the remaining-stage NSL tube. -/
theorem prop_PolicyCase1c_optimal_mdp_policy
    (hTau : ∀ t, tau * gamma ≤ piMinus t) (hPi : ∀ t, piMinus t ≤ piPlus t)
    (hRho : ∀ t, piPlus t ≤ gamma / rho)
    {μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ i, ∀ s' ∈ Set.Icc 0 B, ∀ g', μ i s' g' ∈ socActionSet dBar tau rho B eUnder eOver s')
    (hMeas : ∀ i, Measurable (Function.uncurry (μ i))) (t : Fin (T + 1)) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ μ t s g ≤
      policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ case1CooptPolicy LInv dBar piPlus piMinus 0 i g') t s g := by
  have hU_cont : ∀ i k, ContinuousOn (U i k) (Set.Icc 0 (dBar k)) :=
    fun i k x hx ↦ (hDeriv i k x hx).continuousAt.continuousWithinAt
  rw [prop_PolicyCase1c_policyValue_eq_socConstrainedBellmanValue hMom hdBar htau hrho heUnder
    heOver hDeriv hAnti hRightInv hCont hTau hPi hRho t hs_lo hs_hi g]
  exact policyValue_le_socConstrainedBellmanValue_of_measurable hMom hdBar htau hrho heUnder heOver
    hU_cont hFeas hMeas t g hs_lo hs_hi

include hMom hdBar htau hrho heUnder heOver hDeriv hAnti hRightInv hCont in
/-- Multi-stage Bellman attainment for Proposition 6 ($\tau \gamma \le \pi_t^- \le \gamma / \rho
\le \pi_t^+$ for all $t$): `case2CooptPolicy` attains `socConstrainedBellmanValue` on the
remaining-stage NSL tube for non-negative generation $g \ge 0$. -/
theorem prop_PolicyCase2_policyValue_eq_socConstrainedBellmanValue
    (hNonnegSupp : ∀ t g, (κ t g) (Set.Iio 0) = 0)
    (hTau : ∀ t, tau * gamma ≤ piMinus t) (hPiMinus : ∀ t, piMinus t ≤ gamma / rho)
    (hPiPlus : ∀ t, gamma / rho ≤ piPlus t) (t : Fin (T + 1)) {s g : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (hg : 0 ≤ g) :
    policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ case2CooptPolicy LInv dBar piPlus piMinus gamma rho eUnder i g') t s g =
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ t s g := by
  have hU_cont : ∀ i k, ContinuousOn (U i k) (Set.Icc 0 (dBar k)) :=
    fun i k x hx ↦ (hDeriv i k x hx).continuousAt.continuousWithinAt
  refine policyValue_eq_socConstrainedBellmanValue_of_maximizer_nsl hMom hNonnegSupp hdBar htau
    hrho heUnder heOver hU_cont
    (fun i g' _ ↦ mem_nslActionSet_iff.mpr
      ⟨case2OptDeviceConsumption_mem_consumptionSet (LInv i) hdBar _ _ _ _ _ g',
        case2OptStorageControl_mem_Icc (LInv i) dBar gamma rho heUnder heOver g'⟩)
    (fun i g' hg' u hu ↦ ?_) t hs_lo hs_hi hg
  obtain ⟨hd_u, he_u⟩ := mem_nslActionSet_iff.mp hu
  exact prop_PolicyCase2_maximizes_stageCooptObjective hdBar (hDeriv i) (hAnti i) (hRightInv i)
    (hCont i) heUnder hg' (hTau i) (hPiMinus i) (hPiPlus i) hd_u he_u

include hMom hdBar htau hrho heUnder heOver hDeriv hAnti hRightInv hCont in
/-- Global multi-stage MDP optimality of Proposition 6 over all measurable SoC-feasible
state-dependent policies on the remaining-stage NSL tube for $g \ge 0$. -/
theorem prop_PolicyCase2_optimal_mdp_policy
    (hNonnegSupp : ∀ t g, (κ t g) (Set.Iio 0) = 0)
    (hTau : ∀ t, tau * gamma ≤ piMinus t) (hPiMinus : ∀ t, piMinus t ≤ gamma / rho)
    (hPiPlus : ∀ t, gamma / rho ≤ piPlus t)
    {μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ i, ∀ s' ∈ Set.Icc 0 B, ∀ g', μ i s' g' ∈ socActionSet dBar tau rho B eUnder eOver s')
    (hMeas : ∀ i, Measurable (Function.uncurry (μ i))) (t : Fin (T + 1)) {s g : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (hg : 0 ≤ g) :
    policyValue U piPlus piMinus tau rho gamma s0 κ μ t s g ≤
      policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ case2CooptPolicy LInv dBar piPlus piMinus gamma rho eUnder i g') t s g := by
  have hU_cont : ∀ i k, ContinuousOn (U i k) (Set.Icc 0 (dBar k)) :=
    fun i k x hx ↦ (hDeriv i k x hx).continuousAt.continuousWithinAt
  rw [prop_PolicyCase2_policyValue_eq_socConstrainedBellmanValue hMom hdBar htau hrho heUnder
    heOver hDeriv hAnti hRightInv hCont hNonnegSupp hTau hPiMinus hPiPlus t hs_lo hs_hi hg]
  exact policyValue_le_socConstrainedBellmanValue_of_measurable hMom hdBar htau hrho heUnder heOver
    hU_cont hFeas hMeas t g hs_lo hs_hi

include hMom hdBar htau hrho heUnder heOver hDeriv hAnti hRightInv hCont in
/-- Multi-stage Bellman attainment for Proposition 7 ($\pi_t^- \le \tau \gamma \le \pi_t^+ \le
\gamma / \rho$ for all $t$): `case3CooptPolicy` attains `socConstrainedBellmanValue` on the
remaining-stage NSL tube. -/
theorem prop_PolicyCase3_policyValue_eq_socConstrainedBellmanValue
    (hPiMinus : ∀ t, piMinus t ≤ tau * gamma) (hPiPlus : ∀ t, tau * gamma ≤ piPlus t)
    (hRho : ∀ t, piPlus t ≤ gamma / rho) (t : Fin (T + 1)) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ case3CooptPolicy LInv dBar piPlus piMinus gamma tau eOver i g') t s g =
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ t s g := by
  refine policyValue_eq_socConstrainedBellmanValue_of_stageMax hMom hdBar htau hrho heUnder heOver
    hDeriv (fun i g' ↦ mem_nslActionSet_iff.mpr
      ⟨case3OptDeviceConsumption_mem_consumptionSet (LInv i) hdBar _ _ _ _ _ g',
        case3OptStorageControl_mem_Icc (LInv i) dBar gamma tau heUnder heOver g'⟩)
    (fun i g' u hu ↦ ?_) t hs_lo hs_hi g
  obtain ⟨hd_u, he_u⟩ := mem_nslActionSet_iff.mp hu
  exact prop_PolicyCase3_maximizes_stageCooptObjective hdBar (hDeriv i) (hAnti i) (hRightInv i)
    (hCont i) heOver (hPiMinus i) (hPiPlus i) (hRho i) g' hd_u he_u

include hMom hdBar htau hrho heUnder heOver hDeriv hAnti hRightInv hCont in
/-- Global multi-stage MDP optimality of Proposition 7 over all measurable SoC-feasible
state-dependent policies on the remaining-stage NSL tube. -/
theorem prop_PolicyCase3_optimal_mdp_policy
    (hPiMinus : ∀ t, piMinus t ≤ tau * gamma) (hPiPlus : ∀ t, tau * gamma ≤ piPlus t)
    (hRho : ∀ t, piPlus t ≤ gamma / rho)
    {μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ}
    (hFeas : ∀ i, ∀ s' ∈ Set.Icc 0 B, ∀ g', μ i s' g' ∈ socActionSet dBar tau rho B eUnder eOver s')
    (hMeas : ∀ i, Measurable (Function.uncurry (μ i))) (t : Fin (T + 1)) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ μ t s g ≤
      policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ case3CooptPolicy LInv dBar piPlus piMinus gamma tau eOver i g') t s g := by
  have hU_cont : ∀ i k, ContinuousOn (U i k) (Set.Icc 0 (dBar k)) :=
    fun i k x hx ↦ (hDeriv i k x hx).continuousAt.continuousWithinAt
  rw [prop_PolicyCase3_policyValue_eq_socConstrainedBellmanValue hMom hdBar htau hrho heUnder
    heOver hDeriv hAnti hRightInv hCont hPiMinus hPiPlus hRho t hs_lo hs_hi g]
  exact policyValue_le_socConstrainedBellmanValue_of_measurable hMom hdBar htau hrho heUnder heOver
    hU_cont hFeas hMeas t g hs_lo hs_hi

end RelaxedMDP

end Papers.arxiv_2208_09781

end
