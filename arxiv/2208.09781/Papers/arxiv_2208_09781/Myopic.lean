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

public import Papers.arxiv_2208_09781.Prosumer

/-!
# Optimal Myopic Co-Optimization (MCO) Algorithm and Stochastic MDP Optimality

This module formalizes Section III (`Myopic_v7.tex`, myopic single-stage program $\mathcal{P}_t$,
Theorem 1, Corollary 1, and Theorem 2) and its Appendix B proof (`MCOproof_v7.tex`) of Ahmed S.
Alahmed, Lang Tong, and Qing Zhao, *Co-Optimizing Distributed Energy Resources in Linear Complexity
under Net Energy Metering* (`arXiv:2208.09781v5`).

## Main declarations

- **SoC-clipped storage limits & exact SoC feasibility**: `mcoChargeLimit`, `mcoDischargeLimit`,
  `mcoChargeLimit_nonneg`, `mcoDischargeLimit_nonneg`, `mem_Icc_mcoLimits_iff`,
  `posPart_negPart_le_mcoLimits_iff`, `socActionSet_eq_nslActionSet_mcoLimits`.
- **Single-stage myopic co-optimization $\mathcal{P}_t$ (Theorem 1, Corollary 1)**: `mcoDeltaPlus`,
  `mcoDeltaMinus`, `mcoSigmaPlus`, `mcoSigmaMinus`, `mcoSigmaPlusO`, `mcoSigmaMinusO`,
  `mco_threshold_order`, `mcoStepDeviceConsumption`, `mcoStepStorageControl`,
  `mcoStepNetConsumption`, `mcoStep_mem_socActionSet`, `netConsumption_mcoStep`,
  `mcoStep_maximizes_stageCooptObjective`, `mcoStep_unique_maximizer`,
  `mcoStep_eq_opt_of_nextSoC_mem_Icc`.
- **Sequential $T$-stage MCO rollout & complete $[0, B]$ SoC feasibility**: `mcoStateTrajectory`,
  `mcoStorageSchedule`, `mcoDeviceSchedule`, `mcoNetSchedule`,
  `mcoStateTrajectory_eq_socTrajectory`, `mcoStateTrajectory_mem_Icc`,
  `mcoDeviceSchedule_mem_consumptionSet`, `mcoStorageSchedule_mem_Icc`,
  `mcoSchedule_mem_socActionSet`, `netConsumption_mcoSchedule`.
- **Stochastic MDP optimality under Theorem 2's sufficient condition**:
  `socTrajectory_mem_Icc_of_nsl`, `mcoPolicy`, `mcoPolicy_mem_socActionSet`,
  `mcoPolicy_policyValue_eq_socConstrainedBellmanValue`, `mcoPolicy_optimal_at_init_of_nsl`.

## Source correspondence

- `Myopic_v7.tex` (Section III) and `MCOproof_v7.tex` (Appendix B):
  - Myopic program $\mathcal{P}_t$ and clipped limits (Eq. (13)): `mcoChargeLimit`,
    `mcoDischargeLimit`, `mem_Icc_mcoLimits_iff`, `socActionSet_eq_nslActionSet_mcoLimits`.
  - Section III-A, Theorem 1 (Eqs. (11)–(15)) and Corollary 1 (Eq. (16)):
    `mco_threshold_order`, `mcoStepDeviceConsumption`, `mcoStepStorageControl`,
    `mcoStepNetConsumption`, `netConsumption_mcoStep`, `mcoStep_maximizes_stageCooptObjective`,
    `mcoStep_unique_maximizer`, `mcoStateTrajectory`, `mcoDeviceSchedule`, `mcoStorageSchedule`,
    `mcoNetSchedule`, `netConsumption_mcoSchedule` (see `README.md` Formalization Notes for the
    shadow-price and zero-boundary refinements in Eqs. (14)–(15)).
  - Section III-B, Theorem 2 (Sufficient optimality condition): `socTrajectory_mem_Icc_of_nsl`,
    `mcoPolicy`, `mcoPolicy_mem_socActionSet`,
    `mcoPolicy_policyValue_eq_socConstrainedBellmanValue`, `mcoPolicy_optimal_at_init_of_nsl`.
-/

public section

namespace Papers.arxiv_2208_09781

open MeasureTheory ProbabilityTheory

/-! ### SoC-Clipped Storage Limits and Exact SoC Feasibility -/

/-- State-of-charge-clipped charging limit $\overline{e}'_t := \min(\overline{e}, (B - s) / \tau)$.
-/
noncomputable def mcoChargeLimit (eOver B tau s : ℝ) : ℝ := min eOver ((B - s) / tau)

/-- State-of-charge-clipped discharging limit $\underline{e}'_t := \min(\underline{e}, \rho s)$. -/
def mcoDischargeLimit (eUnder rho s : ℝ) : ℝ := min eUnder (rho * s)

theorem mcoChargeLimit_def (eOver B tau s : ℝ) :
    mcoChargeLimit eOver B tau s = min eOver ((B - s) / tau) := by rfl

theorem mcoDischargeLimit_def (eUnder rho s : ℝ) :
    mcoDischargeLimit eUnder rho s = min eUnder (rho * s) := by rfl

/-- The clipped charging limit never exceeds $\overline{e}$. -/
theorem mcoChargeLimit_le_eOver (eOver B tau s : ℝ) : mcoChargeLimit eOver B tau s ≤ eOver :=
  min_le_left _ _

/-- The clipped discharging limit never exceeds $\underline{e}$. -/
theorem mcoDischargeLimit_le_eUnder (eUnder rho s : ℝ) : mcoDischargeLimit eUnder rho s ≤ eUnder :=
  min_le_left _ _

/-- Whenever $s \le B$, $\tau > 0$, and $\overline{e} \ge 0$, `mcoChargeLimit` is non-negative. -/
theorem mcoChargeLimit_nonneg {eOver B tau s : ℝ} (hs : s ≤ B) (htau : 0 < tau)
    (heOver : 0 ≤ eOver) : 0 ≤ mcoChargeLimit eOver B tau s :=
  le_min heOver (div_nonneg (sub_nonneg.mpr hs) (le_of_lt htau))

/-- Whenever $s \ge 0$, $\rho > 0$, and $\underline{e} \ge 0$, `mcoDischargeLimit` is non-negative.
-/
theorem mcoDischargeLimit_nonneg {eUnder rho s : ℝ} (hs : 0 ≤ s) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) : 0 ≤ mcoDischargeLimit eUnder rho s :=
  le_min heUnder (mul_nonneg (le_of_lt hrho) hs)

/-- When $s \ge \underline{e} / \rho$ and $\rho > 0$, $\underline{e}'_t = \underline{e}$. -/
theorem mcoDischargeLimit_eq_eUnder {eUnder rho s : ℝ} (hrho : 0 < rho) (hs : eUnder / rho ≤ s) :
    mcoDischargeLimit eUnder rho s = eUnder := by
  rw [mcoDischargeLimit_def, min_eq_left (by linarith [(div_le_iff₀ hrho).mp hs])]

/-- When $s \le B - \tau \overline{e}$ and $\tau > 0$, $\overline{e}'_t = \overline{e}$. -/
theorem mcoChargeLimit_eq_eOver {eOver B tau s : ℝ} (htau : 0 < tau) (hs : s ≤ B - tau * eOver) :
    mcoChargeLimit eOver B tau s = eOver := by
  rw [mcoChargeLimit_def, min_eq_left ((le_div_iff₀ htau).mpr (by linarith))]

/-- Exact SoC-feasibility equivalence: for $s \in [0, B]$, $\tau, \rho > 0$, and
$\underline{e}, \overline{e} \ge 0$, $e \in [-\underline{e}'_t, \overline{e}'_t]$ holds iff
$e \in [-\underline{e}, \overline{e}]$ and $\mathrm{nextSoC}(\tau, \rho, s, e) \in [0, B]$. -/
theorem mem_Icc_mcoLimits_iff {eUnder eOver B tau rho s e : ℝ} (hs : s ∈ Set.Icc 0 B)
    (htau : 0 < tau) (hrho : 0 < rho) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) :
    e ∈ Set.Icc (-mcoDischargeLimit eUnder rho s) (mcoChargeLimit eOver B tau s) ↔
      e ∈ Set.Icc (-eUnder) eOver ∧ nextSoC tau rho s e ∈ Set.Icc 0 B := by
  have hc_nn := mcoChargeLimit_nonneg hs.2 htau heOver
  have hd_nn := mcoDischargeLimit_nonneg hs.1 hrho heUnder
  rcases le_total 0 e with he0 | he0
  · rw [nextSoC_def, socDelta_of_nonneg tau rho he0]
    refine ⟨fun ⟨_, hhi⟩ ↦ ?_, fun ⟨⟨_, hhi⟩, _, hsoc_hi⟩ ↦ ⟨by linarith, ?_⟩⟩
    · rw [mcoChargeLimit_def, le_min_iff, le_div_iff₀ htau] at hhi
      exact ⟨⟨by linarith, hhi.1⟩, ⟨by nlinarith [hs.1], by linarith⟩⟩
    · rw [mcoChargeLimit_def, le_min_iff, le_div_iff₀ htau]; exact ⟨hhi, by linarith⟩
  · rw [nextSoC_def, socDelta_of_nonpos tau rho he0]
    refine ⟨fun ⟨hlo, _⟩ ↦ ?_, fun ⟨⟨hlo, _⟩, hsoc_lo, _⟩ ↦ ⟨?_, by linarith⟩⟩
    · have hneg : -e ≤ mcoDischargeLimit eUnder rho s := by linarith
      rw [mcoDischargeLimit_def, le_min_iff] at hneg
      have hdiv : (-e) / rho ≤ s := (div_le_iff₀ hrho).mpr (by linarith [hneg.2])
      rw [neg_div] at hdiv
      have he_div_np : e / rho ≤ 0 := div_nonpos_of_nonpos_of_nonneg he0 (le_of_lt hrho)
      exact ⟨⟨by linarith [hneg.1], by linarith⟩, ⟨by linarith, by linarith [hs.2]⟩⟩
    · have hdiv : (-e) / rho ≤ s := by rw [neg_div]; linarith
      have hmin : -e ≤ mcoDischargeLimit eUnder rho s :=
        le_min (by linarith) (by linarith [(div_le_iff₀ hrho).mp hdiv])
      linarith

/-- Positive- and negative-part form of the SoC-clipped storage bounds: for $s \in [0, B]$,
$[e]^- \le \underline{e}'_t \land [e]^+ \le \overline{e}'_t$ iff $e \in [-\underline{e}'_t,
\overline{e}'_t]$. -/
theorem posPart_negPart_le_mcoLimits_iff {eUnder eOver B tau rho s e : ℝ} (hs : s ∈ Set.Icc 0 B)
    (htau : 0 < tau) (hrho : 0 < rho) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) :
    (negPart e ≤ mcoDischargeLimit eUnder rho s ∧ posPart e ≤ mcoChargeLimit eOver B tau s) ↔
      e ∈ Set.Icc (-mcoDischargeLimit eUnder rho s) (mcoChargeLimit eOver B tau s) := by
  have hc_nn := mcoChargeLimit_nonneg hs.2 htau heOver
  have hd_nn := mcoDischargeLimit_nonneg hs.1 hrho heUnder
  rw [negPart_def, posPart_def, max_le_iff, max_le_iff, Set.mem_Icc]
  exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨by linarith, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨hd_nn, by linarith⟩, ⟨hc_nn, h2⟩⟩⟩

/-- Exact equality between `socActionSet` and `nslActionSet` with clipped limits
$(\underline{e}'_t, \overline{e}'_t)$ for any $s \in [0, B]$. -/
theorem socActionSet_eq_nslActionSet_mcoLimits {K : ℕ} (dBar : Fin K → ℝ)
    {tau rho B eUnder eOver s : ℝ} (hs : s ∈ Set.Icc 0 B) (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) :
    socActionSet dBar tau rho B eUnder eOver s =
      nslActionSet dBar (mcoDischargeLimit eUnder rho s) (mcoChargeLimit eOver B tau s) := by
  ext u
  rw [mem_socActionSet_iff, mem_nslActionSet_iff, mem_nslActionSet_iff,
    mem_Icc_mcoLimits_iff hs htau hrho heUnder heOver]
  tauto

/-! ### Myopic Single-Stage Optimization $\mathcal{P}_t$ -/

section SingleStageDefs

variable {K : ℕ}

/-- SoC-modified net-consumption threshold $\Delta_t^{+'} := \max(f_t(\pi_t^+) - \underline{e}'_t,
0)$. -/
def mcoDeltaPlus (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus eUnder rho s : ℝ) : ℝ :=
  deltaPlus LInv dBar piPlus (mcoDischargeLimit eUnder rho s)

/-- SoC-modified net-production threshold $\Delta_t^{-'} := f_t(\pi_t^-) + \overline{e}'_t$. -/
noncomputable def mcoDeltaMinus (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piMinus eOver B tau s : ℝ) : ℝ :=
  deltaMinus LInv dBar piMinus (mcoChargeLimit eOver B tau s)

/-- SoC-modified maximal-discharging threshold
$\sigma_t^{+'} := \max(f_t(\gamma / \rho) - \underline{e}'_t, 0)$. -/
noncomputable def mcoSigmaPlus (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma rho eUnder s : ℝ) : ℝ :=
  sigmaPlus LInv dBar gamma rho (mcoDischargeLimit eUnder rho s)

/-- SoC-modified maximal-charging threshold $\sigma_t^{-'} := f_t(\tau \gamma) + \overline{e}'_t$.
-/
noncomputable def mcoSigmaMinus (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma tau eOver B s : ℝ) : ℝ :=
  sigmaMinus LInv dBar gamma tau (mcoChargeLimit eOver B tau s)

/-- Idle-discharging threshold $\sigma_t^{+o'} := \sigma_t^{+o} = f_t(\gamma / \rho)$. -/
noncomputable def mcoSigmaPlusO (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma rho : ℝ) : ℝ :=
  sigmaPlusO LInv dBar gamma rho

/-- Idle-charging threshold $\sigma_t^{-o'} := \sigma_t^{-o} = f_t(\tau \gamma)$. -/
def mcoSigmaMinusO (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma tau : ℝ) : ℝ :=
  sigmaMinusO LInv dBar gamma tau

theorem mcoDeltaPlus_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus eUnder rho s : ℝ) :
    mcoDeltaPlus LInv dBar piPlus eUnder rho s =
      deltaPlus LInv dBar piPlus (mcoDischargeLimit eUnder rho s) := by rfl

theorem mcoDeltaMinus_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piMinus eOver B tau s : ℝ) :
    mcoDeltaMinus LInv dBar piMinus eOver B tau s =
      deltaMinus LInv dBar piMinus (mcoChargeLimit eOver B tau s) := by rfl

theorem mcoSigmaPlus_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma rho eUnder s : ℝ) :
    mcoSigmaPlus LInv dBar gamma rho eUnder s =
      sigmaPlus LInv dBar gamma rho (mcoDischargeLimit eUnder rho s) := by rfl

theorem mcoSigmaMinus_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (gamma tau eOver B s : ℝ) :
    mcoSigmaMinus LInv dBar gamma tau eOver B s =
      sigmaMinus LInv dBar gamma tau (mcoChargeLimit eOver B tau s) := by rfl

theorem mcoSigmaPlusO_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma rho : ℝ) :
    mcoSigmaPlusO LInv dBar gamma rho = sigmaPlusO LInv dBar gamma rho := by rfl

theorem mcoSigmaMinusO_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (gamma tau : ℝ) :
    mcoSigmaMinusO LInv dBar gamma tau = sigmaMinusO LInv dBar gamma tau := by rfl

/-- Single-stage MCO device consumption $d_{tk}^\dagger(s_t, g_t)$ with clipped limits
$(\underline{e}'_t, \overline{e}'_t)$. -/
noncomputable def mcoStepDeviceConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma B eUnder eOver s g : ℝ) (k : Fin K) : ℝ :=
  optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma
    (mcoDischargeLimit eUnder rho s) (mcoChargeLimit eOver B tau s) g k

/-- Single-stage MCO storage control $e_t^\dagger(s_t, g_t)$ with clipped limits
$(\underline{e}'_t, \overline{e}'_t)$. -/
noncomputable def mcoStepStorageControl (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma B eUnder eOver s g : ℝ) : ℝ :=
  optStorageControl LInv dBar tau rho gamma
    (mcoDischargeLimit eUnder rho s) (mcoChargeLimit eOver B tau s) g

/-- Single-stage MCO net consumption $z_t^\dagger(s_t, g_t)$ with clipped limits
$(\underline{e}'_t, \overline{e}'_t)$. -/
noncomputable def mcoStepNetConsumption (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus B tau rho eUnder eOver s g : ℝ) : ℝ :=
  optNetConsumption LInv dBar piPlus piMinus
    (mcoDischargeLimit eUnder rho s) (mcoChargeLimit eOver B tau s) g

theorem mcoStepDeviceConsumption_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma B eUnder eOver s g : ℝ) (k : Fin K) :
    mcoStepDeviceConsumption LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s g k =
      optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma
        (mcoDischargeLimit eUnder rho s) (mcoChargeLimit eOver B tau s) g k := by rfl

theorem mcoStepStorageControl_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma B eUnder eOver s g : ℝ) :
    mcoStepStorageControl LInv dBar tau rho gamma B eUnder eOver s g =
      optStorageControl LInv dBar tau rho gamma
        (mcoDischargeLimit eUnder rho s) (mcoChargeLimit eOver B tau s) g := by rfl

theorem mcoStepNetConsumption_def (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus B tau rho eUnder eOver s g : ℝ) :
    mcoStepNetConsumption LInv dBar piPlus piMinus B tau rho eUnder eOver s g =
      optNetConsumption LInv dBar piPlus piMinus
        (mcoDischargeLimit eUnder rho s) (mcoChargeLimit eOver B tau s) g := by rfl

/-- For $\overline{d} \succeq 0$, `mcoStepDeviceConsumption` belongs to `consumptionSet dBar`. -/
theorem mcoStepDeviceConsumption_mem_consumptionSet (LInv : Fin K → ℝ → ℝ) {dBar : Fin K → ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k) (piPlus piMinus tau rho gamma B eUnder eOver s g : ℝ) :
    mcoStepDeviceConsumption LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s g ∈
      consumptionSet dBar :=
  optDeviceConsumption_mem_consumptionSet LInv hdBar piPlus piMinus tau rho gamma _ _ g

/-- Complete single-stage SoC-constrained feasibility: for $s \in [0, B]$,
`(mcoStepDeviceConsumption, mcoStepStorageControl)` belongs to `socActionSet`. -/
theorem mcoStep_mem_socActionSet (LInv : Fin K → ℝ → ℝ) {dBar : Fin K → ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k) (piPlus piMinus : ℝ) {tau rho : ℝ} (gamma : ℝ)
    {B eUnder eOver s : ℝ} (hs : s ∈ Set.Icc 0 B) (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) :
    (mcoStepDeviceConsumption LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s g,
      mcoStepStorageControl LInv dBar tau rho gamma B eUnder eOver s g) ∈
      socActionSet dBar tau rho B eUnder eOver s := by
  rw [socActionSet_eq_nslActionSet_mcoLimits dBar hs htau hrho heUnder heOver, mem_nslActionSet_iff]
  exact ⟨mcoStepDeviceConsumption_mem_consumptionSet LInv hdBar piPlus piMinus tau rho gamma B
      eUnder eOver s g,
    optStorageControl_mem_Icc LInv dBar tau rho gamma
      (mcoDischargeLimit_nonneg hs.1 hrho heUnder) (mcoChargeLimit_nonneg hs.2 htau heOver) g⟩

/-- For $s \in [0, B]$, `mcoStepStorageControl` satisfies
$e_t^\dagger \in [-\underline{e}, \overline{e}]$. -/
theorem mcoStepStorageControl_mem_Icc (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    {tau rho : ℝ} (gamma : ℝ) {B eUnder eOver s : ℝ} (hs : s ∈ Set.Icc 0 B)
    (htau : 0 < tau) (hrho : 0 < rho) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) :
    mcoStepStorageControl LInv dBar tau rho gamma B eUnder eOver s g ∈
      Set.Icc (-eUnder) eOver :=
  ((mem_Icc_mcoLimits_iff hs htau hrho heUnder heOver).mp
    (optStorageControl_mem_Icc LInv dBar tau rho gamma
      (mcoDischargeLimit_nonneg hs.1 hrho heUnder) (mcoChargeLimit_nonneg hs.2 htau heOver) g)).1

/-- For $s \in [0, B]$, applying `mcoStepStorageControl` keeps `nextSoC` inside $[0, B]$. -/
theorem nextSoC_mcoStepStorageControl_mem_Icc (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    {tau rho : ℝ} (gamma : ℝ) {B eUnder eOver s : ℝ} (hs : s ∈ Set.Icc 0 B)
    (htau : 0 < tau) (hrho : 0 < rho) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : ℝ) :
    nextSoC tau rho s (mcoStepStorageControl LInv dBar tau rho gamma B eUnder eOver s g) ∈
      Set.Icc 0 B :=
  ((mem_Icc_mcoLimits_iff hs htau hrho heUnder heOver).mp
    (optStorageControl_mem_Icc LInv dBar tau rho gamma
      (mcoDischargeLimit_nonneg hs.1 hrho heUnder) (mcoChargeLimit_nonneg hs.2 htau heOver) g)).2

private lemma opt_eq_of_tighter_limits {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus tau rho gamma eUnder eOver eUnder' eOver' g : ℝ}
    (hAnti : ∀ k, Antitone (LInv k)) (heUnder' : 0 ≤ eUnder') (heUnder_le : eUnder' ≤ eUnder)
    (heOver' : 0 ≤ eOver') (heOver_le : eOver' ≤ eOver) (hPiMinus : piMinus ≤ tau * gamma)
    (hEff : tau * gamma ≤ gamma / rho) (hPiPlus : gamma / rho ≤ piPlus) (hg : 0 ≤ g)
    (heMem : optStorageControl LInv dBar tau rho gamma eUnder eOver g ∈
      Set.Icc (-eUnder') eOver') :
    optStorageControl LInv dBar tau rho gamma eUnder' eOver' g =
        optStorageControl LInv dBar tau rho gamma eUnder eOver g ∧
      optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder' eOver' g =
        optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g ∧
      optNetConsumption LInv dBar piPlus piMinus eUnder' eOver' g =
        optNetConsumption LInv dBar piPlus piMinus eUnder eOver g := by
  obtain ⟨hO1, hO2, hO3, hO4, hO5⟩ := thm_OptSD_threshold_order dBar hAnti
    (le_trans heUnder' heUnder_le) (le_trans heOver' heOver_le) hPiMinus hEff hPiPlus
  obtain ⟨hO1', hO2', hO3', hO4', hO5'⟩ :=
    thm_OptSD_threshold_order dBar hAnti heUnder' heOver' hPiMinus hEff hPiPlus
  rcases heMem with ⟨he_lo, he_hi⟩
  by_cases cS1 : g < sigmaPlus LInv dBar gamma rho eUnder
  · have he_val : optStorageControl LInv dBar tau rho gamma eUnder eOver g = -eUnder := by
      rw [optStorageControl_def]; simp [cS1]
    have hEqU : eUnder' = eUnder := by linarith
    subst hEqU
    have hnDM : g ≤ deltaMinus LInv dBar piMinus eOver :=
      le_of_lt (lt_of_lt_of_le cS1 (le_trans hO2 (le_trans hO3 (le_trans hO4 hO5))))
    have hnDM' : g ≤ deltaMinus LInv dBar piMinus eOver' :=
      le_of_lt (lt_of_lt_of_le cS1 (le_trans hO2' (le_trans hO3' (le_trans hO4' hO5'))))
    refine ⟨by rw [optStorageControl_def, optStorageControl_def]; simp [cS1], funext fun _ ↦ ?_,
      by rw [optNetConsumption_def, optNetConsumption_def]; simp [hnDM, hnDM']⟩
    rw [optDeviceConsumption_def, optDeviceConsumption_def]
    by_cases cD1 : g < deltaPlus LInv dBar piPlus eUnder' <;> simp [cD1, cS1]
  · have hnD1 : ¬g < deltaPlus LInv dBar piPlus eUnder :=
      not_lt.mpr (le_trans hO1 (not_lt.mp cS1))
    by_cases cS2 : g ≤ sigmaPlusO LInv dBar gamma rho
    · have he_val : optStorageControl LInv dBar tau rho gamma eUnder eOver g =
          g - sigmaPlusO LInv dBar gamma rho := by rw [optStorageControl_def]; simp [cS1, cS2]
      have hge_sp' : sigmaPlus LInv dBar gamma rho eUnder' ≤ g := by
        rw [sigmaPlus_def, ← sigmaPlusO_def]; exact max_le (by linarith) hg
      have hnS1' : ¬g < sigmaPlus LInv dBar gamma rho eUnder' := not_lt.mpr hge_sp'
      have hnD1' : ¬g < deltaPlus LInv dBar piPlus eUnder' := not_lt.mpr (le_trans hO1' hge_sp')
      exact ⟨by rw [optStorageControl_def, optStorageControl_def]; simp [cS1, hnS1', cS2],
        funext fun _ ↦ by
          rw [optDeviceConsumption_def, optDeviceConsumption_def]
          simp [hnD1, hnD1', cS1, hnS1', cS2],
        by
          rw [optNetConsumption_def, optNetConsumption_def]
          simp [hnD1, hnD1', le_trans cS2 (le_trans hO3 (le_trans hO4 hO5)),
            le_trans cS2 (le_trans hO3' (le_trans hO4' hO5'))]⟩
    · have hg_gt : sigmaPlusO LInv dBar gamma rho < g := not_le.mp cS2
      have hnS1' : ¬g < sigmaPlus LInv dBar gamma rho eUnder' :=
        not_lt.mpr (le_of_lt (lt_of_le_of_lt hO2' hg_gt))
      have hnD1' : ¬g < deltaPlus LInv dBar piPlus eUnder' :=
        not_lt.mpr (le_of_lt (lt_of_le_of_lt (le_trans hO1' hO2') hg_gt))
      by_cases cS3 : g ≤ sigmaMinusO LInv dBar gamma tau
      · exact ⟨by rw [optStorageControl_def, optStorageControl_def]; simp [cS1, hnS1', cS2, cS3],
          funext fun _ ↦ by
            rw [optDeviceConsumption_def, optDeviceConsumption_def]
            simp [hnD1, hnD1', cS1, hnS1', cS2, cS3],
          by
            rw [optNetConsumption_def, optNetConsumption_def]
            simp [hnD1, hnD1', le_trans cS3 (le_trans hO4 hO5),
              le_trans cS3 (le_trans hO4' hO5')]⟩
      · by_cases cS4 : g ≤ sigmaMinus LInv dBar gamma tau eOver
        · have he_val : optStorageControl LInv dBar tau rho gamma eUnder eOver g =
              g - sigmaMinusO LInv dBar gamma tau := by
            rw [optStorageControl_def]; simp [cS1, cS2, cS3, cS4]
          have cS4' : g ≤ sigmaMinus LInv dBar gamma tau eOver' := by
            rw [sigmaMinus_def, ← sigmaMinusO_def]; linarith
          exact ⟨by
              rw [optStorageControl_def, optStorageControl_def]
              simp [cS1, hnS1', cS2, cS3, cS4, cS4'],
            funext fun _ ↦ by
              rw [optDeviceConsumption_def, optDeviceConsumption_def]
              simp [hnD1, hnD1', cS1, hnS1', cS2, cS3, cS4, cS4'],
            by
              rw [optNetConsumption_def, optNetConsumption_def]
              simp [hnD1, hnD1', le_trans cS4 hO5, le_trans cS4' hO5']⟩
        · have he_val : optStorageControl LInv dBar tau rho gamma eUnder eOver g = eOver := by
            rw [optStorageControl_def]; simp [cS1, cS2, cS3, cS4]
          have hEqO : eOver' = eOver := by linarith
          subst hEqO
          exact ⟨by rw [optStorageControl_def, optStorageControl_def]; simp [cS1, hnS1', cS2, cS3],
            funext fun _ ↦ by
              rw [optDeviceConsumption_def, optDeviceConsumption_def]
              simp [hnD1, hnD1', cS1, hnS1', cS2, cS3, cS4],
            by rw [optNetConsumption_def, optNetConsumption_def]; simp [hnD1, hnD1']⟩

end SingleStageDefs

section SingleStageTheorems

variable {K : ℕ} {U L LInv : Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
  {piPlus piMinus tau rho gamma B eUnder eOver s g : ℝ}
  (hs : s ∈ Set.Icc 0 B) (htau0 : 0 < tau) (htau1 : tau ≤ 1)
  (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) (hgamma : 0 ≤ gamma)
  (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)

include hs htau0 htau1 hrho0 hrho1 hgamma heUnder heOver in
/-- Under sandwiched salvage value and $s \in [0, B]$, $\Delta_t^{+'} \le \sigma_t^{+'} \le
\sigma_t^{+o'} \le \sigma_t^{-o'} \le \sigma_t^{-'} \le \Delta_t^{-'}$. -/
theorem mco_threshold_order (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (hSalvage : SandwichedSalvage piPlus piMinus tau rho gamma) :
    mcoDeltaPlus LInv dBar piPlus eUnder rho s ≤ mcoSigmaPlus LInv dBar gamma rho eUnder s ∧
      mcoSigmaPlus LInv dBar gamma rho eUnder s ≤ mcoSigmaPlusO LInv dBar gamma rho ∧
      mcoSigmaPlusO LInv dBar gamma rho ≤ mcoSigmaMinusO LInv dBar gamma tau ∧
      mcoSigmaMinusO LInv dBar gamma tau ≤ mcoSigmaMinus LInv dBar gamma tau eOver B s ∧
      mcoSigmaMinus LInv dBar gamma tau eOver B s ≤
        mcoDeltaMinus LInv dBar piMinus eOver B tau s := by
  obtain ⟨hPiMinus, hPiPlus⟩ := (sandwichedSalvage_iff htau0 hrho0).mp hSalvage
  exact thm_OptSD_threshold_order dBar hAnti
    (mcoDischargeLimit_nonneg hs.1 hrho0 heUnder) (mcoChargeLimit_nonneg hs.2 htau0 heOver)
    hPiMinus (tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma) hPiPlus

include hs htau0 htau1 hrho0 hrho1 hgamma heUnder heOver in
/-- Net-consumption consistency $\mathbf{1}^\top d_t^\dagger + e_t^\dagger - g_t = z_t^\dagger$ for
$s \in [0, B]$ and $g \ge 0$ under `SandwichedSalvage`. -/
theorem netConsumption_mcoStep (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (hCont : ∀ k, Continuous (LInv k)) (hSalvage : SandwichedSalvage piPlus piMinus tau rho gamma)
    (hg : 0 ≤ g) :
    netConsumption
        (mcoStepDeviceConsumption LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s g)
        (mcoStepStorageControl LInv dBar tau rho gamma B eUnder eOver s g) g =
      mcoStepNetConsumption LInv dBar piPlus piMinus B tau rho eUnder eOver s g := by
  obtain ⟨hPiMinus, hPiPlus⟩ := (sandwichedSalvage_iff htau0 hrho0).mp hSalvage
  exact netConsumption_optDeviceConsumption_optStorageControl dBar hAnti hCont
    (mcoDischargeLimit_nonneg hs.1 hrho0 heUnder) (mcoChargeLimit_nonneg hs.2 htau0 heOver)
    hPiMinus (tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma) hPiPlus hg

include hs htau0 htau1 hrho0 hrho1 hgamma heUnder heOver in
/-- Single-stage myopic co-optimization global optimality: for every $s \in [0, B]$ and $g \ge 0$
under `SandwichedSalvage`, `(mcoStepDeviceConsumption, mcoStepStorageControl)` maximizes
`stageCooptObjective` over `socActionSet`. -/
theorem mcoStep_maximizes_stageCooptObjective (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hAnti : ∀ k, Antitone (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (hSalvage : SandwichedSalvage piPlus piMinus tau rho gamma)
    (hg : 0 ≤ g) {d : Fin K → ℝ} {e : ℝ}
    (hFeas : (d, e) ∈ socActionSet dBar tau rho B eUnder eOver s) :
    stageCooptObjective U piPlus piMinus tau rho gamma d e g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma
        (mcoStepDeviceConsumption LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s g)
        (mcoStepStorageControl LInv dBar tau rho gamma B eUnder eOver s g) g := by
  rw [socActionSet_eq_nslActionSet_mcoLimits dBar hs htau0 hrho0 heUnder heOver,
    mem_nslActionSet_iff] at hFeas
  obtain ⟨hPiMinus, hPiPlus⟩ := (sandwichedSalvage_iff htau0 hrho0).mp hSalvage
  exact thm_OptSD_maximizes_stageCooptObjective hdBar hDeriv hAnti hRightInv hCont
    (mcoDischargeLimit_nonneg hs.1 hrho0 heUnder) (mcoChargeLimit_nonneg hs.2 htau0 heOver)
    hPiMinus (tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma) hPiPlus hg
    hFeas.1 hFeas.2

include hs htau0 htau1 hrho0 hrho1 hgamma heUnder heOver in
/-- Single-stage myopic co-optimization uniqueness under `StrictAnti (L k)` and strict sandwiched
salvage inequalities $\pi^- / \tau < \gamma < \rho \pi^+$. -/
theorem mcoStep_unique_maximizer (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hStrictAnti : ∀ k, StrictAnti (L k)) (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k)) (hPiMinus : piMinus / tau < gamma)
    (hPiPlus : gamma < rho * piPlus) (hg : 0 ≤ g) {d : Fin K → ℝ} {e : ℝ}
    (hFeas : (d, e) ∈ socActionSet dBar tau rho B eUnder eOver s)
    (hMax : stageCooptObjective U piPlus piMinus tau rho gamma
        (mcoStepDeviceConsumption LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s g)
        (mcoStepStorageControl LInv dBar tau rho gamma B eUnder eOver s g) g ≤
      stageCooptObjective U piPlus piMinus tau rho gamma d e g) :
    d = mcoStepDeviceConsumption LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s g ∧
      e = mcoStepStorageControl LInv dBar tau rho gamma B eUnder eOver s g := by
  rw [socActionSet_eq_nslActionSet_mcoLimits dBar hs htau0 hrho0 heUnder heOver,
    mem_nslActionSet_iff] at hFeas
  exact thm_OptSD_unique_maximizer hdBar hDeriv hStrictAnti hRightInv hCont
    (mcoDischargeLimit_nonneg hs.1 hrho0 heUnder) (mcoChargeLimit_nonneg hs.2 htau0 heOver)
    (by linarith [(div_lt_iff₀ htau0).mp hPiMinus])
    (tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma)
    (by rw [div_lt_iff₀ hrho0]; linarith) hg hFeas.1 hFeas.2 hMax

include hs htau0 htau1 hrho0 hrho1 hgamma heUnder heOver in
/-- Single-stage clipping invariance: if $s \in [0, B]$, $g \ge 0$, and the unclipped action
$e^\ast(g)$ keeps `nextSoC` inside $[0, B]$, then MCO decisions match $(e^\ast(g), d^\ast(g),
z^\ast(g))$ identically even when $\underline{e}'_t < \underline{e}$ or
$\overline{e}'_t < \overline{e}$. -/
theorem mcoStep_eq_opt_of_nextSoC_mem_Icc (dBar : Fin K → ℝ) (hAnti : ∀ k, Antitone (LInv k))
    (hSalvage : SandwichedSalvage piPlus piMinus tau rho gamma) (hg : 0 ≤ g)
    (hNext : nextSoC tau rho s (optStorageControl LInv dBar tau rho gamma eUnder eOver g) ∈
      Set.Icc 0 B) :
    mcoStepStorageControl LInv dBar tau rho gamma B eUnder eOver s g =
        optStorageControl LInv dBar tau rho gamma eUnder eOver g ∧
      mcoStepDeviceConsumption LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s g =
        optDeviceConsumption LInv dBar piPlus piMinus tau rho gamma eUnder eOver g ∧
      mcoStepNetConsumption LInv dBar piPlus piMinus B tau rho eUnder eOver s g =
        optNetConsumption LInv dBar piPlus piMinus eUnder eOver g := by
  obtain ⟨hPiMinus, hPiPlus⟩ := (sandwichedSalvage_iff htau0 hrho0).mp hSalvage
  exact opt_eq_of_tighter_limits dBar hAnti
    (mcoDischargeLimit_nonneg hs.1 hrho0 heUnder) (mcoDischargeLimit_le_eUnder eUnder rho s)
    (mcoChargeLimit_nonneg hs.2 htau0 heOver) (mcoChargeLimit_le_eOver eOver B tau s)
    hPiMinus (tau_mul_gamma_le_gamma_div_rho htau0 htau1 hrho0 hrho1 hgamma) hPiPlus hg
    ((mem_Icc_mcoLimits_iff hs htau0 hrho0 heUnder heOver).mpr
      ⟨optStorageControl_mem_Icc LInv dBar tau rho gamma heUnder heOver g, hNext⟩)

end SingleStageTheorems

/-! ### Sequential $T$-Stage MCO Rollout and Complete Problem $\mathcal{P}$ Feasibility -/

section MultiStageRollout

variable {T K : ℕ}

/-- State-of-charge trajectory $(s_t)_{t=0}^T$ generated sequentially by myopic co-optimization. -/
noncomputable def mcoStateTrajectory (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma B eUnder eOver s0 : ℝ) (g : Fin T → ℝ) (t : Fin (T + 1)) : ℝ :=
  Fin.induction s0 (fun i s ↦
    nextSoC tau rho s (mcoStepStorageControl (LInv i) dBar tau rho gamma B eUnder eOver s (g i))) t

/-- Sequential $T$-stage MCO storage control schedule $(e_t^\dagger)_{t=0}^{T-1}$. -/
noncomputable def mcoStorageSchedule (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma B eUnder eOver s0 : ℝ) (g : Fin T → ℝ) (t : Fin T) : ℝ :=
  mcoStepStorageControl (LInv t) dBar tau rho gamma B eUnder eOver
    (mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t.castSucc) (g t)

/-- Sequential $T$-stage MCO device consumption schedule $(\mathbf{d}_t^\dagger)_{t=0}^{T-1}$. -/
noncomputable def mcoDeviceSchedule (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma B eUnder eOver s0 : ℝ)
    (g : Fin T → ℝ) (t : Fin T) : Fin K → ℝ :=
  mcoStepDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma B eUnder eOver
    (mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t.castSucc) (g t)

/-- Sequential $T$-stage MCO net consumption schedule $(z_t^\dagger)_{t=0}^{T-1}$. -/
noncomputable def mcoNetSchedule (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma B eUnder eOver s0 : ℝ)
    (g : Fin T → ℝ) (t : Fin T) : ℝ :=
  mcoStepNetConsumption (LInv t) dBar (piPlus t) (piMinus t) B tau rho eUnder eOver
    (mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t.castSucc) (g t)

theorem mcoStateTrajectory_def (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma B eUnder eOver s0 : ℝ) (g : Fin T → ℝ) (t : Fin (T + 1)) :
    mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t =
      Fin.induction s0 (fun i s ↦ nextSoC tau rho s
        (mcoStepStorageControl (LInv i) dBar tau rho gamma B eUnder eOver s (g i))) t := by rfl

theorem mcoStorageSchedule_def (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma B eUnder eOver s0 : ℝ) (g : Fin T → ℝ) (t : Fin T) :
    mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g t =
      mcoStepStorageControl (LInv t) dBar tau rho gamma B eUnder eOver
        (mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t.castSucc) (g t) := by rfl

theorem mcoDeviceSchedule_def (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma B eUnder eOver s0 : ℝ)
    (g : Fin T → ℝ) (t : Fin T) :
    mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g t =
      mcoStepDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma B eUnder eOver
        (mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t.castSucc) (g t) := by rfl

theorem mcoNetSchedule_def (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma B eUnder eOver s0 : ℝ)
    (g : Fin T → ℝ) (t : Fin T) :
    mcoNetSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g t =
      mcoStepNetConsumption (LInv t) dBar (piPlus t) (piMinus t) B tau rho eUnder eOver
        (mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t.castSucc) (g t) := by rfl

@[simp]
theorem mcoStateTrajectory_zero (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma B eUnder eOver s0 : ℝ) (g : Fin T → ℝ) :
    mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g 0 = s0 := by
  simp [mcoStateTrajectory]

@[simp]
theorem mcoStateTrajectory_succ (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma B eUnder eOver s0 : ℝ) (g : Fin T → ℝ) (t : Fin T) :
    mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t.succ =
      nextSoC tau rho (mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t.castSucc)
        (mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g t) := by
  simp [mcoStateTrajectory, mcoStorageSchedule]

/-- `mcoStateTrajectory` equals `socTrajectory` driven by `mcoStorageSchedule`. -/
theorem mcoStateTrajectory_eq_socTrajectory (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (tau rho gamma B eUnder eOver s0 : ℝ) (g : Fin T → ℝ) (t : Fin (T + 1)) :
    mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t =
      socTrajectory T tau rho s0
        (mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g) t := by
  induction t using Fin.induction with
  | zero => simp
  | succ i ih => rw [mcoStateTrajectory_succ, socTrajectory_castSucc_succ, ih]

/-- State-of-charge invariance of myopic co-optimization: if $s_0 \in [0, B]$, `mcoStateTrajectory`
stays in $[0, B]$ at every stage $t \in \{0, \ldots, T\}$. -/
theorem mcoStateTrajectory_mem_Icc (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    {tau rho : ℝ} (gamma : ℝ) {B eUnder eOver s0 : ℝ} (hs0 : s0 ∈ Set.Icc 0 B)
    (htau : 0 < tau) (hrho : 0 < rho) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (g : Fin T → ℝ) (t : Fin (T + 1)) :
    mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t ∈ Set.Icc 0 B := by
  induction t using Fin.induction with
  | zero => simpa using hs0
  | succ i ih =>
    rw [mcoStateTrajectory_succ, mcoStorageSchedule_def]
    exact nextSoC_mcoStepStorageControl_mem_Icc (LInv i) dBar gamma ih htau hrho heUnder heOver
      (g i)

/-- Stagewise consumption feasibility `mcoDeviceSchedule ... t ∈ consumptionSet dBar`. -/
theorem mcoDeviceSchedule_mem_consumptionSet (LInv : Fin T → Fin K → ℝ → ℝ) {dBar : Fin K → ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k) (piPlus piMinus : Fin T → ℝ)
    (tau rho gamma B eUnder eOver s0 : ℝ) (g : Fin T → ℝ) (t : Fin T) :
    mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g t ∈
      consumptionSet dBar :=
  mcoStepDeviceConsumption_mem_consumptionSet (LInv t) hdBar (piPlus t) (piMinus t) tau rho gamma B
    eUnder eOver _ (g t)

/-- Stagewise storage feasibility `mcoStorageSchedule ... t ∈ [-\underline{e}, \overline{e}]`
whenever $s_0 \in [0, B]$. -/
theorem mcoStorageSchedule_mem_Icc (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    {tau rho : ℝ} (gamma : ℝ) {B eUnder eOver s0 : ℝ} (hs0 : s0 ∈ Set.Icc 0 B)
    (htau : 0 < tau) (hrho : 0 < rho) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (g : Fin T → ℝ) (t : Fin T) :
    mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g t ∈ Set.Icc (-eUnder) eOver :=
  mcoStepStorageControl_mem_Icc (LInv t) dBar gamma
    (mcoStateTrajectory_mem_Icc LInv dBar gamma hs0 htau hrho heUnder heOver g t.castSucc)
    htau hrho heUnder heOver (g t)

/-- Stagewise `socActionSet` feasibility of myopic co-optimization at every stage $t < T$ whenever
$s_0 \in [0, B]$. -/
theorem mcoSchedule_mem_socActionSet (LInv : Fin T → Fin K → ℝ → ℝ) {dBar : Fin K → ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k) (piPlus piMinus : Fin T → ℝ) {tau rho : ℝ} (gamma : ℝ)
    {B eUnder eOver s0 : ℝ} (hs0 : s0 ∈ Set.Icc 0 B) (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (g : Fin T → ℝ) (t : Fin T) :
    (mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g t,
      mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g t) ∈
      socActionSet dBar tau rho B eUnder eOver
        (mcoStateTrajectory LInv dBar tau rho gamma B eUnder eOver s0 g t.castSucc) :=
  mcoStep_mem_socActionSet (LInv t) hdBar (piPlus t) (piMinus t) gamma
    (mcoStateTrajectory_mem_Icc LInv dBar gamma hs0 htau hrho heUnder heOver g t.castSucc)
    htau hrho heUnder heOver (g t)

/-- Stagewise net-consumption consistency of myopic co-optimization along any $g_t \ge 0$ from
$s_0 \in [0, B]$. -/
theorem netConsumption_mcoSchedule {LInv : Fin T → Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus : Fin T → ℝ} {tau rho gamma B eUnder eOver s0 : ℝ} {g : Fin T → ℝ}
    (hAnti : ∀ t k, Antitone (LInv t k)) (hCont : ∀ t k, Continuous (LInv t k))
    (hs0 : s0 ∈ Set.Icc 0 B) (htau0 : 0 < tau) (htau1 : tau ≤ 1)
    (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) (hgamma : 0 ≤ gamma)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) tau rho gamma)
    (hg : ∀ t, 0 ≤ g t) (t : Fin T) :
    netConsumption
        (mcoDeviceSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g t)
        (mcoStorageSchedule LInv dBar tau rho gamma B eUnder eOver s0 g t) (g t) =
      mcoNetSchedule LInv dBar piPlus piMinus tau rho gamma B eUnder eOver s0 g t :=
  netConsumption_mcoStep
    (mcoStateTrajectory_mem_Icc LInv dBar gamma hs0 htau0 hrho0 heUnder heOver g t.castSucc)
    htau0 htau1 hrho0 hrho1 hgamma heUnder heOver dBar (hAnti t) (hCont t) (hSalvage t) (hg t)

end MultiStageRollout

/-! ### Stochastic MDP Optimality of MCO under Non-Binding SoC Limits -/

/-- Closed-interval NSL trajectory bound: if $T \underline{e} / \rho \le s_0 \le B - T \tau
\overline{e}$ and $e_t \in [-\underline{e}, \overline{e}]$ for all $t < T$, then `socTrajectory`
stays in $[0, B]$ at all $t \in \{0, \ldots, T\}$. -/
theorem socTrajectory_mem_Icc_of_nsl {T : ℕ} {tau rho s0 B eUnder eOver : ℝ} {e : Fin T → ℝ}
    (htau : 0 < tau) (hrho : 0 < rho) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hs0_lo : (T : ℝ) * eUnder / rho ≤ s0) (hs0_hi : s0 ≤ B - (T : ℝ) * tau * eOver)
    (he : ∀ t, e t ∈ Set.Icc (-eUnder) eOver) (t : Fin (T + 1)) :
    socTrajectory T tau rho s0 e t ∈ Set.Icc 0 B := by
  have h_prefix : ∀ r : Fin (T + 1),
      -((r.val : ℝ) * eUnder / rho) ≤ socTrajectory T tau rho s0 e r - s0 ∧
        socTrajectory T tau rho s0 e r - s0 ≤ (r.val : ℝ) * tau * eOver := fun r ↦ by
    induction r using Fin.induction with
    | zero => simp
    | succ j ih =>
      rw [socTrajectory_castSucc_succ, nextSoC_def, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have hb := socDelta_bounds htau hrho heUnder heOver (he j).1 (he j).2
      rw [neg_div] at hb; rw [Fin.val_castSucc] at ih
      exact ⟨by linarith [ih.1, hb.1, show -(((j.val : ℝ) + 1) * eUnder / rho) =
          -((j.val : ℝ) * eUnder / rho) - eUnder / rho by ring],
        by linarith [ih.2, hb.2, show ((j.val : ℝ) + 1) * tau * eOver =
          (j.val : ℝ) * tau * eOver + tau * eOver by ring]⟩
  have hp := h_prefix t
  have hle_T : (t.val : ℝ) ≤ (T : ℝ) := by exact_mod_cast t.is_le
  have hlo_T : (t.val : ℝ) * eUnder / rho ≤ (T : ℝ) * eUnder / rho :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_T heUnder) (le_of_lt hrho)
  have hhi_T : (t.val : ℝ) * tau * eOver ≤ (T : ℝ) * tau * eOver :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_T (le_of_lt htau)) heOver
  exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

/-- State-dependent multi-stage Markov policy $\mu_t^{\mathrm{MCO}}(s_t, g_t) =
(\mathbf{d}_t^\dagger(s_t, g_t), e_t^\dagger(s_t, g_t))$ using SoC-clipped storage limits. -/
noncomputable def mcoPolicy {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma B eUnder eOver : ℝ)
    (t : Fin T) (s g : ℝ) : (Fin K → ℝ) × ℝ :=
  (mcoStepDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma B eUnder eOver s g,
    mcoStepStorageControl (LInv t) dBar tau rho gamma B eUnder eOver s g)

theorem mcoPolicy_def {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma B eUnder eOver : ℝ) (t : Fin T) (s g : ℝ) :
    mcoPolicy LInv dBar piPlus piMinus tau rho gamma B eUnder eOver t s g =
      (mcoStepDeviceConsumption (LInv t) dBar (piPlus t) (piMinus t) tau rho gamma B eUnder eOver
          s g,
        mcoStepStorageControl (LInv t) dBar tau rho gamma B eUnder eOver s g) := by rfl

/-- Stagewise `socActionSet` feasibility of `mcoPolicy` for every $s \in [0, B]$ and $g \in
\mathbb{R}$. -/
theorem mcoPolicy_mem_socActionSet {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ) {dBar : Fin K → ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k) (piPlus piMinus : Fin T → ℝ) {tau rho : ℝ} (gamma : ℝ)
    {B eUnder eOver : ℝ} (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (t : Fin T) {s : ℝ} (hs : s ∈ Set.Icc 0 B)
    (g : ℝ) :
    mcoPolicy LInv dBar piPlus piMinus tau rho gamma B eUnder eOver t s g ∈
      socActionSet dBar tau rho B eUnder eOver s :=
  mcoStep_mem_socActionSet (LInv t) hdBar (piPlus t) (piMinus t) gamma hs htau hrho heUnder heOver g

private lemma mcoPolicy_eq_optCooptPolicy_of_nsl_step {T K : ℕ} (LInv : Fin T → Fin K → ℝ → ℝ)
    (dBar : Fin K → ℝ) (piPlus piMinus : Fin T → ℝ) {tau rho : ℝ} (gamma B eUnder eOver : ℝ)
    (htau : 0 < tau) (hrho : 0 < rho) (t : Fin T) {s : ℝ}
    (hs_lo : eUnder / rho ≤ s) (hs_hi : s ≤ B - tau * eOver) (g : ℝ) :
    mcoPolicy LInv dBar piPlus piMinus tau rho gamma B eUnder eOver t s g =
      optCooptPolicy LInv dBar piPlus piMinus tau rho gamma eUnder eOver t g := by
  rw [mcoPolicy_def, optCooptPolicy_def]
  refine Prod.ext (funext fun _ ↦ ?_) ?_ <;> dsimp only
  · rw [mcoStepDeviceConsumption_def, mcoDischargeLimit_eq_eUnder hrho hs_lo,
      mcoChargeLimit_eq_eOver htau hs_hi]
  · rw [mcoStepStorageControl_def, mcoDischargeLimit_eq_eUnder hrho hs_lo,
      mcoChargeLimit_eq_eOver htau hs_hi]

private lemma policyValue_mcoPolicy_eq_optCooptPolicy_of_nsl {T K : ℕ}
    (U LInv : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus piMinus : Fin T → ℝ)
    {tau rho : ℝ} (gamma B : ℝ) {eUnder eOver : ℝ} (s0 : ℝ) (κ : Fin T → Kernel ℝ ℝ)
    (htau : 0 < tau) (hrho : 0 < rho) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (t : Fin (T + 1)) {s : ℝ} (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    policyValue U piPlus piMinus tau rho gamma s0 κ
        (mcoPolicy LInv dBar piPlus piMinus tau rho gamma B eUnder eOver) t s g =
      policyValue U piPlus piMinus tau rho gamma s0 κ
        (fun i _ g' ↦ optCooptPolicy LInv dBar piPlus piMinus tau rho gamma eUnder eOver i g')
        t s g := by
  induction t using Fin.reverseInduction generalizing s g with
  | last => simp
  | cast i ih =>
    have hi_lt : (i.val : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast i.isLt
    have hrem : 1 ≤ (T : ℝ) - (i.castSucc.val : ℝ) := by rw [Fin.val_castSucc]; linarith
    have hs_one_lo : eUnder / rho ≤ s := by
      have hmul := mul_le_mul_of_nonneg_right hrem (div_nonneg heUnder (le_of_lt hrho))
      rw [one_mul, ← mul_div_assoc] at hmul; exact le_trans hmul hs_lo
    have hs_one_hi : s ≤ B - tau * eOver := by
      linarith [mul_le_mul_of_nonneg_right hrem (mul_nonneg (le_of_lt htau) heOver)]
    rw [policyValue_castSucc, policyValue_castSucc,
      mcoPolicy_eq_optCooptPolicy_of_nsl_step LInv dBar piPlus piMinus gamma B eUnder eOver
        htau hrho i hs_one_lo hs_one_hi g]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun g' ↦ ?_)
    have he_mem : (optCooptPolicy LInv dBar piPlus piMinus tau rho gamma eUnder eOver i g).2 ∈
        Set.Icc (-eUnder) eOver := by
      rw [optCooptPolicy_def]
      exact optStorageControl_mem_Icc (LInv i) dBar tau rho gamma heUnder heOver g
    have hb := socDelta_bounds htau hrho heUnder heOver he_mem.1 he_mem.2
    rw [neg_div] at hb; rw [Fin.val_castSucc] at hs_lo hs_hi
    refine ih ?_ ?_ g' <;> rw [nextSoC_def, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    · linarith [show ((T : ℝ) - ((i.val : ℝ) + 1)) * eUnder / rho =
        ((T : ℝ) - (i.val : ℝ)) * eUnder / rho - eUnder / rho by ring]
    · linarith

section StochasticMDPOptimality

variable {T K : ℕ} {U L LInv : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
  {piPlus piMinus : Fin T → ℝ} {tau rho gamma B eUnder eOver s0 : ℝ}
  {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
  (hMom : HasLinearFirstMoment κ) (hNonnegSupp : ∀ t g, (κ t g) (Set.Iio 0) = 0)
  (hdBar : ∀ k, 0 ≤ dBar k) (htau0 : 0 < tau) (htau1 : tau ≤ 1)
  (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) (hgamma : 0 ≤ gamma)
  (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
  (hDeriv : ∀ t k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U t k) (L t k x) x)
  (hAnti : ∀ t k, Antitone (L t k))
  (hRightInv : ∀ t k, Function.RightInverse (LInv t k) (L t k))
  (hCont : ∀ t k, Continuous (LInv t k))
  (hSalvage : ∀ t, SandwichedSalvage (piPlus t) (piMinus t) tau rho gamma)

include hMom hNonnegSupp hdBar htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hDeriv hAnti
  hRightInv hCont hSalvage in
/-- Stochastic MDP Bellman optimality of `mcoPolicy` on the remaining-stage NSL tube: `policyValue`
under `mcoPolicy` attains `socConstrainedBellmanValue` for all $g \ge 0$. -/
theorem mcoPolicy_policyValue_eq_socConstrainedBellmanValue (t : Fin (T + 1)) {s g : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (hg : 0 ≤ g) :
    policyValue U piPlus piMinus tau rho gamma s0 κ
        (mcoPolicy LInv dBar piPlus piMinus tau rho gamma B eUnder eOver) t s g =
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ t s g := by
  rw [policyValue_mcoPolicy_eq_optCooptPolicy_of_nsl U LInv dBar piPlus piMinus gamma B s0 κ
    htau0 hrho0 heUnder heOver t hs_lo hs_hi g]
  exact thm_OptSD_policyValue_eq_socConstrainedBellmanValue hMom hNonnegSupp hdBar
    htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hDeriv hAnti hRightInv hCont hSalvage
    t hs_lo hs_hi hg

include hMom hNonnegSupp hdBar htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hDeriv hAnti
  hRightInv hCont hSalvage in
/-- Stochastic MDP optimality of `mcoPolicy` from stage $0$ under $T \underline{e} / \rho \le s_0
\le B - T \tau \overline{e}$: `mcoPolicy` attains `socConstrainedBellmanValue ... 0 s0 g0` and
dominates every jointly Borel-measurable state-dependent `socActionSet`-feasible policy $\mu$. -/
theorem mcoPolicy_optimal_at_init_of_nsl {g0 : ℝ}
    (hs0_lo : (T : ℝ) * eUnder / rho ≤ s0) (hs0_hi : s0 ≤ B - (T : ℝ) * tau * eOver)
    (hg0 : 0 ≤ g0) :
    policyValue U piPlus piMinus tau rho gamma s0 κ
        (mcoPolicy LInv dBar piPlus piMinus tau rho gamma B eUnder eOver) 0 s0 g0 =
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ
        0 s0 g0 ∧
    ∀ μ : Fin T → ℝ → ℝ → (Fin K → ℝ) × ℝ,
      (∀ i, ∀ s ∈ Set.Icc 0 B, ∀ g', μ i s g' ∈ socActionSet dBar tau rho B eUnder eOver s) →
      (∀ i, Measurable (Function.uncurry (μ i))) →
        policyValue U piPlus piMinus tau rho gamma s0 κ μ 0 s0 g0 ≤
          policyValue U piPlus piMinus tau rho gamma s0 κ
            (mcoPolicy LInv dBar piPlus piMinus tau rho gamma B eUnder eOver) 0 s0 g0 := by
  have hs0_lo' : ((T : ℝ) - ((0 : Fin (T + 1)).val : ℝ)) * eUnder / rho ≤ s0 := by
    simpa using hs0_lo
  have hs0_hi' : s0 ≤ B - ((T : ℝ) - ((0 : Fin (T + 1)).val : ℝ)) * tau * eOver := by
    simpa using hs0_hi
  have hVal := mcoPolicy_policyValue_eq_socConstrainedBellmanValue (s0 := s0) hMom hNonnegSupp
    hdBar htau0 htau1 hrho0 hrho1 hgamma heUnder heOver hDeriv hAnti hRightInv hCont hSalvage
    0 hs0_lo' hs0_hi' hg0
  have hU_cont : ∀ i k, ContinuousOn (U i k) (Set.Icc 0 (dBar k)) :=
    fun i k x hx ↦ (hDeriv i k x hx).continuousAt.continuousWithinAt
  exact ⟨hVal, fun μ hFeas hMeas ↦ hVal ▸
    policyValue_le_socConstrainedBellmanValue_of_measurable (s0 := s0) hMom hdBar htau0 hrho0
      heUnder heOver hU_cont hFeas hMeas 0 g0 hs0_lo' hs0_hi'⟩

end StochasticMDPOptimality

end Papers.arxiv_2208_09781

end
