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

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2208_09781.Formulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Order.Compact

/-!
# Stochastic MDP Formulation, Bellman Optimality, and Marginal Value of Storage

This module formalizes the $T$-stage Markov decision process (MDP) formulation of Section II-C
(`formulation_v7.tex`), the non-binding SoC equivalence under Theorem 2 (`Myopic_v7.tex`), and the
Bellman optimality recursion and marginal value of storage of Appendix B, Lemma 1
(`appendix_lemmas_v7.tex`) for Ahmed S. Alahmed, Lang Tong, and Qing Zhao, *Co-Optimizing
Distributed Energy Resources in Linear Complexity under Net Energy Metering*
(`arXiv:2208.09781v5`). Multi-stage policy verification theorems live in
`Papers.arxiv_2208_09781.PolicyVerification`.

## Main declarations

- **Stage reward and feasible action sets**: `stageReward`, `nslActionSet`, `consumptionSet_eq_Icc`,
  `nslActionSet_nonempty`, `isCompact_consumptionSet`, `isCompact_nslActionSet`, `socActionSet`,
  `isCompact_socActionSet`, `socActionSet_eq_nslActionSet`.
- **Bellman value functions on canonical Markov kernels**: `bellmanValue`,
  `socConstrainedBellmanValue`, `bellmanValue_last`, `bellmanValue_castSucc`,
  `socConstrainedBellmanValue_last`, `socConstrainedBellmanValue_castSucc`.
- **Conditional first-moment condition and backward-induction well-definedness**:
  `HasLinearFirstMoment`, `hasLinearFirstMoment_const`, `hasLinearFirstMoment_deterministic`,
  `hasLinearFirstMoment_of_bounded_support`, `optStageValue`,
  `exists_maximizer_stageCooptObjective`, `lipschitzWith_optStageValue`,
  `continuous_optStageValue`, `stronglyMeasurable_optStageValue`, `optStageValue_linear_growth`,
  `integrable_and_integral_bound_of_linear_growth`, `bellmanValue_eq_terminalSalvage_add`,
  `stronglyMeasurable_bellmanValue`, `integrable_bellmanValue_succ`,
  `bddAbove_bellmanValue_stageSet`, `bellmanValue_castSucc_eq_optStageValue_add_integral`.
- **Marginal value of storage, NSL equivalence, and stochastic monotonicity**: `prop_MVoS_shift`,
  `prop_MVoS_hasDerivAt`, `prop_MVoS_monotone_soc`, `prop_MVoS_strictMono_soc`,
  `socConstrainedBellmanValue_eq_bellmanValue_of_nsl`, `socConstrainedBellmanValue_prop_MVoS_shift`,
  `socConstrainedBellmanValue_prop_MVoS_hasDerivAt`,
  `socConstrainedBellmanValue_monotone_soc_on_nsl`, `bellmanValue_monotone_gen`,
  `bellmanValue_castSucc_add_piMinus_mul_le`, `socConstrainedBellmanValue_monotone_gen_of_nsl`,
  `socConstrainedBellmanValue_castSucc_add_piMinus_mul_le_of_nsl`,
  `errata_prop_MVoS_negCorr_discrepancy`.

## Source correspondence

- `formulation_v7.tex` (Section II-C):
  - Eq. (6) (stage reward): `stageReward`, `stageReward_castSucc`, `stageReward_last`.
  - Eq. (7) (MDP optimization and SoC/device constraints): `nslActionSet`, `socActionSet`,
    `socConstrainedBellmanValue`, `bellmanValue`.
- `Myopic_v7.tex` (Section III-B, Theorem 2 sufficient condition for non-binding SoC limits):
  `socActionSet_eq_nslActionSet`, `socConstrainedBellmanValue_eq_bellmanValue_of_nsl`.
- `appendix_lemmas_v7.tex` (Appendix B, Lemma 1, Eq. (21)):
  - Bellman recursion and affine-in-SoC decomposition: `bellmanValue_eq_terminalSalvage_add`,
    `bellmanValue_castSucc_eq_optStageValue_add_integral`.
  - Marginal value of storage and monotonicity: `prop_MVoS_shift`, `prop_MVoS_hasDerivAt`,
    `prop_MVoS_monotone_soc`, `prop_MVoS_strictMono_soc`,
    `socConstrainedBellmanValue_prop_MVoS_shift`, `socConstrainedBellmanValue_prop_MVoS_hasDerivAt`,
    `socConstrainedBellmanValue_monotone_soc_on_nsl`, `bellmanValue_monotone_gen`,
    `bellmanValue_castSucc_add_piMinus_mul_le`, `socConstrainedBellmanValue_monotone_gen_of_nsl`,
    `socConstrainedBellmanValue_castSucc_add_piMinus_mul_le_of_nsl`, and
    `errata_prop_MVoS_negCorr_discrepancy` (see `README.md` Formalization Notes).
-/

public section

namespace Papers.arxiv_2208_09781

open MeasureTheory ProbabilityTheory

/-! ### Stage Reward and Feasible Action Sets -/

/-- Stage reward $r_t(x_t, u_t)$: equals the prosumer surplus $S_{\pi_t}^{\mathrm{NEM}}(u_t; g_t)$
(with $\pi_t^0 = 0$) for $t < T$, and the terminal salvage value $\gamma (s_T - s_0)$ at $t = T$. -/
def stageReward {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (piPlus piMinus : Fin T → ℝ)
    (gamma s0 : ℝ) (t : Fin (T + 1)) (s g : ℝ) (u : (Fin K → ℝ) × ℝ) : ℝ :=
  Fin.lastCases (terminalSalvage gamma s s0)
    (fun i ↦ prosumerSurplus (U i) (piPlus i) (piMinus i) 0 u.1 u.2 g) t

/-- Unfolding definition of `stageReward`. -/
theorem stageReward_def {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (piPlus piMinus : Fin T → ℝ)
    (gamma s0 : ℝ) (t : Fin (T + 1)) (s g : ℝ) (u : (Fin K → ℝ) × ℝ) :
    stageReward U piPlus piMinus gamma s0 t s g u =
      Fin.lastCases (terminalSalvage gamma s s0)
        (fun i ↦ prosumerSurplus (U i) (piPlus i) (piMinus i) 0 u.1 u.2 g) t := by rfl

@[simp]
theorem stageReward_last {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (piPlus piMinus : Fin T → ℝ)
    (gamma s0 s g : ℝ) (u : (Fin K → ℝ) × ℝ) :
    stageReward U piPlus piMinus gamma s0 (Fin.last T) s g u = terminalSalvage gamma s s0 := by
  simp [stageReward]

@[simp]
theorem stageReward_castSucc {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (piPlus piMinus : Fin T → ℝ)
    (gamma s0 : ℝ) (t : Fin T) (s g : ℝ) (u : (Fin K → ℝ) × ℝ) :
    stageReward U piPlus piMinus gamma s0 t.castSucc s g u =
      prosumerSurplus (U t) (piPlus t) (piMinus t) 0 u.1 u.2 g := by
  simp [stageReward]

/-- Feasible consumption-storage action set $\mathcal{D} \times [-\underline{e}, \overline{e}]$
under non-binding state-of-charge limits (NSL). -/
def nslActionSet {K : ℕ} (dBar : Fin K → ℝ) (eUnder eOver : ℝ) : Set ((Fin K → ℝ) × ℝ) :=
  consumptionSet dBar ×ˢ Set.Icc (-eUnder) eOver

/-- Unfolding definition of `nslActionSet`. -/
theorem nslActionSet_def {K : ℕ} (dBar : Fin K → ℝ) (eUnder eOver : ℝ) :
    nslActionSet dBar eUnder eOver = consumptionSet dBar ×ˢ Set.Icc (-eUnder) eOver := by rfl

@[simp, grind =]
theorem mem_nslActionSet_iff {K : ℕ} {dBar : Fin K → ℝ} {eUnder eOver : ℝ}
    {u : (Fin K → ℝ) × ℝ} :
    u ∈ nslActionSet dBar eUnder eOver ↔
      u.1 ∈ consumptionSet dBar ∧ u.2 ∈ Set.Icc (-eUnder) eOver := Set.mem_prod

/-- The feasible device consumption set $\mathcal{D}$ equals the order box $[0, \overline{d}]$. -/
theorem consumptionSet_eq_Icc {K : ℕ} (dBar : Fin K → ℝ) :
    consumptionSet dBar = Set.Icc 0 dBar := by
  ext d
  rw [mem_consumptionSet_iff, Set.mem_Icc]
  exact ⟨fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩, fun h k ↦ ⟨h.1 k, h.2 k⟩⟩

/-- Under non-negative device and storage limits, $(0, 0)$ belongs to `nslActionSet`. -/
theorem zero_mem_nslActionSet {K : ℕ} {dBar : Fin K → ℝ} {eUnder eOver : ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) :
    ((0 : Fin K → ℝ), (0 : ℝ)) ∈ nslActionSet dBar eUnder eOver :=
  ⟨mem_consumptionSet_iff.mpr fun k ↦ ⟨le_rfl, hdBar k⟩, neg_nonpos.mpr heUnder, heOver⟩

/-- Under non-negative device and storage limits, `nslActionSet` is nonempty. -/
theorem nslActionSet_nonempty {K : ℕ} {dBar : Fin K → ℝ} {eUnder eOver : ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) :
    (nslActionSet dBar eUnder eOver).Nonempty :=
  ⟨(0, 0), zero_mem_nslActionSet hdBar heUnder heOver⟩

/-- The feasible device consumption set $\mathcal{D} = [0, \overline{d}]$ is compact. -/
theorem isCompact_consumptionSet {K : ℕ} (dBar : Fin K → ℝ) :
    IsCompact (consumptionSet dBar) := by
  have hpi : consumptionSet dBar = Set.univ.pi fun k ↦ Set.Icc 0 (dBar k) := by
    ext d; rw [mem_consumptionSet_iff, Set.mem_univ_pi]; rfl
  exact hpi ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The NSL feasible action set $\mathcal{D} \times [-\underline{e}, \overline{e}]$ is compact. -/
theorem isCompact_nslActionSet {K : ℕ} (dBar : Fin K → ℝ) (eUnder eOver : ℝ) :
    IsCompact (nslActionSet dBar eUnder eOver) :=
  (isCompact_consumptionSet dBar).prod isCompact_Icc

/-- State-of-charge-constrained feasible action set
$\mathcal{A}(s) = \{u \in \mathcal{D} \times [-\underline{e}, \overline{e}] :
s + \tau [e]^+ - [e]^- / \rho \in [0, B]\}$. -/
def socActionSet {K : ℕ} (dBar : Fin K → ℝ) (tau rho B eUnder eOver s : ℝ) :
    Set ((Fin K → ℝ) × ℝ) :=
  { u ∈ nslActionSet dBar eUnder eOver | nextSoC tau rho s u.2 ∈ Set.Icc 0 B }

/-- Unfolding definition of `socActionSet`. -/
theorem socActionSet_def {K : ℕ} (dBar : Fin K → ℝ) (tau rho B eUnder eOver s : ℝ) :
    socActionSet dBar tau rho B eUnder eOver s =
      { u ∈ nslActionSet dBar eUnder eOver | nextSoC tau rho s u.2 ∈ Set.Icc 0 B } := by rfl

@[simp, grind =]
theorem mem_socActionSet_iff {K : ℕ} {dBar : Fin K → ℝ} {tau rho B eUnder eOver s : ℝ}
    {u : (Fin K → ℝ) × ℝ} :
    u ∈ socActionSet dBar tau rho B eUnder eOver s ↔
      u ∈ nslActionSet dBar eUnder eOver ∧ nextSoC tau rho s u.2 ∈ Set.Icc 0 B := Iff.rfl

/-- Every SoC-feasible action belongs to `nslActionSet`. -/
theorem socActionSet_subset_nslActionSet {K : ℕ} (dBar : Fin K → ℝ)
    (tau rho B eUnder eOver s : ℝ) :
    socActionSet dBar tau rho B eUnder eOver s ⊆ nslActionSet dBar eUnder eOver := fun _ hu ↦ hu.1

private lemma continuous_posPart : Continuous posPart :=
  (funext posPart_def) ▸ continuous_const.max continuous_id

private lemma continuous_negPart : Continuous negPart :=
  (funext negPart_def) ▸ continuous_const.max continuous_neg

/-- Continuity of the piecewise-linear state-of-charge increment `socDelta`. -/
theorem continuous_socDelta (tau rho : ℝ) : Continuous (socDelta tau rho) :=
  (funext (socDelta_def tau rho)) ▸
    (continuous_const.mul continuous_posPart).sub (continuous_negPart.div_const rho)

/-- The SoC-constrained feasible action set $\mathcal{A}(s)$ is compact. -/
theorem isCompact_socActionSet {K : ℕ} (dBar : Fin K → ℝ) (tau rho B eUnder eOver s : ℝ) :
    IsCompact (socActionSet dBar tau rho B eUnder eOver s) := by
  have hcont : Continuous (fun u : (Fin K → ℝ) × ℝ ↦ nextSoC tau rho s u.2) := by
    have h : (fun u : (Fin K → ℝ) × ℝ ↦ nextSoC tau rho s u.2) =
        fun u ↦ s + socDelta tau rho u.2 := funext fun u ↦ nextSoC_def tau rho s u.2
    exact h ▸ continuous_const.add ((continuous_socDelta tau rho).comp continuous_snd)
  exact (isCompact_nslActionSet dBar eUnder eOver).inter_right (isClosed_Icc.preimage hcont)

/-- One-step non-binding SoC equivalence: whenever $\underline{e} / \rho \le s \le B - \tau
\overline{e}$, `socActionSet` coincides with `nslActionSet`. -/
theorem socActionSet_eq_nslActionSet {K : ℕ} (dBar : Fin K → ℝ)
    {tau rho B eUnder eOver s : ℝ} (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hs_lo : eUnder / rho ≤ s) (hs_hi : s ≤ B - tau * eOver) :
    socActionSet dBar tau rho B eUnder eOver s = nslActionSet dBar eUnder eOver := by
  refine Set.Subset.antisymm (socActionSet_subset_nslActionSet dBar tau rho B eUnder eOver s) ?_
  intro u hu
  have hb := socDelta_bounds htau hrho heUnder heOver hu.2.1 hu.2.2
  rw [neg_div] at hb
  exact ⟨hu, by rw [nextSoC_def]; exact ⟨by linarith, by linarith⟩⟩

/-! ### Bellman Value Functions on Canonical Markov Kernels -/

/-- Backward-inductive $T$-stage Bellman value function $V_t(s_t, g_t)$ under non-binding SoC
limits, defined directly via `sSup` over `nslActionSet` and conditional Bochner integration
against the exogenous renewable Markov kernels $\kappa_t$. -/
noncomputable def bellmanValue {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma eUnder eOver s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (t : Fin (T + 1)) : ℝ → ℝ → ℝ :=
  Fin.reverseInduction (fun s _ ↦ terminalSalvage gamma s s0)
    (fun i VNext s g ↦ sSup ((fun u : (Fin K → ℝ) × ℝ ↦
      prosumerSurplus (U i) (piPlus i) (piMinus i) 0 u.1 u.2 g +
        ∫ g', VNext (nextSoC tau rho s u.2) g' ∂(κ i g)) '' nslActionSet dBar eUnder eOver)) t

/-- Unfolding definition of `bellmanValue`. -/
theorem bellmanValue_def {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma eUnder eOver s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (t : Fin (T + 1)) :
    bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t =
      Fin.reverseInduction (fun s _ ↦ terminalSalvage gamma s s0)
        (fun i VNext s g ↦ sSup ((fun u : (Fin K → ℝ) × ℝ ↦
          prosumerSurplus (U i) (piPlus i) (piMinus i) 0 u.1 u.2 g +
            ∫ g', VNext (nextSoC tau rho s u.2) g' ∂(κ i g)) '' nslActionSet dBar eUnder eOver))
        t := by rfl

@[simp]
theorem bellmanValue_last {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma eUnder eOver s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (s g : ℝ) :
    bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ (Fin.last T) s g =
      terminalSalvage gamma s s0 := by simp [bellmanValue]

@[simp]
theorem bellmanValue_castSucc {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus : Fin T → ℝ) (tau rho gamma eUnder eOver s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (t : Fin T) (s g : ℝ) :
    bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t.castSucc s g =
      sSup ((fun u : (Fin K → ℝ) × ℝ ↦
        prosumerSurplus (U t) (piPlus t) (piMinus t) 0 u.1 u.2 g +
          ∫ g', bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t.succ
            (nextSoC tau rho s u.2) g' ∂(κ t g)) '' nslActionSet dBar eUnder eOver) := by
  simp [bellmanValue]

/-- Backward-inductive $T$-stage Bellman value function $V_t^{\mathrm{SoC}}(s_t, g_t)$ with
explicit stagewise state-of-charge capacity constraints $s_{t+1} \in [0, B]$ via `socActionSet`. -/
noncomputable def socConstrainedBellmanValue {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (dBar : Fin K → ℝ) (piPlus piMinus : Fin T → ℝ) (tau rho gamma B eUnder eOver s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (t : Fin (T + 1)) : ℝ → ℝ → ℝ :=
  Fin.reverseInduction (fun s _ ↦ terminalSalvage gamma s s0)
    (fun i VNext s g ↦ sSup ((fun u : (Fin K → ℝ) × ℝ ↦
      prosumerSurplus (U i) (piPlus i) (piMinus i) 0 u.1 u.2 g +
        ∫ g', VNext (nextSoC tau rho s u.2) g' ∂(κ i g)) ''
      socActionSet dBar tau rho B eUnder eOver s)) t

/-- Unfolding definition of `socConstrainedBellmanValue`. -/
theorem socConstrainedBellmanValue_def {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (dBar : Fin K → ℝ) (piPlus piMinus : Fin T → ℝ) (tau rho gamma B eUnder eOver s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (t : Fin (T + 1)) :
    socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ t =
      Fin.reverseInduction (fun s _ ↦ terminalSalvage gamma s s0)
        (fun i VNext s g ↦ sSup ((fun u : (Fin K → ℝ) × ℝ ↦
          prosumerSurplus (U i) (piPlus i) (piMinus i) 0 u.1 u.2 g +
            ∫ g', VNext (nextSoC tau rho s u.2) g' ∂(κ i g)) ''
          socActionSet dBar tau rho B eUnder eOver s)) t := by rfl

@[simp]
theorem socConstrainedBellmanValue_last {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (dBar : Fin K → ℝ) (piPlus piMinus : Fin T → ℝ) (tau rho gamma B eUnder eOver s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (s g : ℝ) :
    socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ
        (Fin.last T) s g = terminalSalvage gamma s s0 := by simp [socConstrainedBellmanValue]

@[simp]
theorem socConstrainedBellmanValue_castSucc {T K : ℕ} (U : Fin T → Fin K → ℝ → ℝ)
    (dBar : Fin K → ℝ) (piPlus piMinus : Fin T → ℝ) (tau rho gamma B eUnder eOver s0 : ℝ)
    (κ : Fin T → Kernel ℝ ℝ) (t : Fin T) (s g : ℝ) :
    socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ
        t.castSucc s g =
      sSup ((fun u : (Fin K → ℝ) × ℝ ↦
        prosumerSurplus (U t) (piPlus t) (piMinus t) 0 u.1 u.2 g +
          ∫ g', socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver
            s0 κ t.succ (nextSoC tau rho s u.2) g' ∂(κ t g)) ''
        socActionSet dBar tau rho B eUnder eOver s) := by simp [socConstrainedBellmanValue]

/-! ### Conditional First-Moment Growth and Single-Stage Value Regularity -/

/-- Linear conditional first-moment growth condition on the transition kernels $(\kappa_t)_{t < T}$:
at each stage $t$, $\int |g'|\, d\kappa_t(g)(g') \le A_t + B_t |g|$ with $A_t, B_t \ge 0$. -/
def HasLinearFirstMoment {T : ℕ} (κ : Fin T → Kernel ℝ ℝ) : Prop :=
  ∀ t, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ g, Integrable id (κ t g) ∧ (∫ g', |g'| ∂(κ t g)) ≤ A + B * |g|

/-- Unfolding definition of `HasLinearFirstMoment`. -/
theorem hasLinearFirstMoment_def {T : ℕ} (κ : Fin T → Kernel ℝ ℝ) :
    HasLinearFirstMoment κ ↔ ∀ t, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ g, Integrable id (κ t g) ∧ (∫ g', |g'| ∂(κ t g)) ≤ A + B * |g| := Iff.rfl

@[simp, grind =]
theorem hasLinearFirstMoment_iff {T : ℕ} {κ : Fin T → Kernel ℝ ℝ} :
    HasLinearFirstMoment κ ↔ ∀ t, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ g, Integrable id (κ t g) ∧ (∫ g', |g'| ∂(κ t g)) ≤ A + B * |g| := Iff.rfl

/-- Constant (i.i.d.) transition kernels with integrable first moment satisfy
`HasLinearFirstMoment`. -/
theorem hasLinearFirstMoment_const {T : ℕ} (μ : Fin T → Measure ℝ)
    (hInt : ∀ t, Integrable id (μ t)) :
    HasLinearFirstMoment (fun t ↦ Kernel.const ℝ (μ t)) := fun t ↦
  ⟨∫ g', |g'| ∂(μ t), 0, integral_nonneg fun _ ↦ abs_nonneg _, le_rfl, fun g ↦ by
    simp only [Kernel.const_apply, zero_mul, add_zero]
    exact ⟨hInt t, le_rfl⟩⟩

/-- Deterministic transition kernels with linear growth satisfy `HasLinearFirstMoment`. -/
theorem hasLinearFirstMoment_deterministic {T : ℕ} (f : Fin T → ℝ → ℝ)
    (hf : ∀ t, Measurable (f t))
    (hLin : ∀ t, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ g, |f t g| ≤ A + B * |g|) :
    HasLinearFirstMoment (fun t ↦ Kernel.deterministic (f t) (hf t)) := by
  intro t
  rcases hLin t with ⟨A, B, hA, hB, hbound⟩
  refine ⟨A, B, hA, hB, fun g ↦ ?_⟩
  rw [Kernel.deterministic_apply (hf t) g]
  refine ⟨integrable_dirac (by simp), ?_⟩
  rw [← Kernel.deterministic_apply (hf t) g, Kernel.integral_deterministic (hf t)]
  exact hbound g

/-- Markov kernels supported within $[-M_t, M_t]$ satisfy `HasLinearFirstMoment`. -/
theorem hasLinearFirstMoment_of_bounded_support {T : ℕ} (κ : Fin T → Kernel ℝ ℝ)
    [∀ t, IsMarkovKernel (κ t)]
    (hSupp : ∀ t, ∃ M : ℝ, 0 ≤ M ∧ ∀ g, (κ t g) (Set.Icc (-M) M)ᶜ = 0) :
    HasLinearFirstMoment κ := by
  intro t
  rcases hSupp t with ⟨M, hM, hNull⟩
  refine ⟨M, 0, hM, le_rfl, fun g ↦ ?_⟩
  have hae : ∀ᵐ g' ∂(κ t g), |g'| ≤ M := by
    rw [ae_iff]
    have hsub : {g' : ℝ | ¬ |g'| ≤ M} ⊆ (Set.Icc (-M) M)ᶜ := fun g' hg' hm ↦ hg' (abs_le.mpr hm)
    exact measure_mono_null hsub (hNull g)
  have hInt : Integrable id (κ t g) := Integrable.mono' (integrable_const M)
    measurable_id.aestronglyMeasurable (by filter_upwards [hae] with g' hg'; simpa using hg')
  refine ⟨hInt, ?_⟩
  calc
    (∫ g', |g'| ∂(κ t g)) ≤ ∫ _, M ∂(κ t g) := integral_mono_ae hInt.abs (integrable_const M) hae
    _ = M + 0 * |g| := by simp

/-- Optimal single-stage storage-consumption co-optimization value
$v_t^\ast(g) := \sup_{u \in \mathcal{D} \times [-\underline{e}, \overline{e}]}
(S_{\pi_t}^{\mathrm{NEM}}(u; g) + \gamma (\tau [e]^+ - [e]^- / \rho))$. -/
noncomputable def optStageValue {K : ℕ} (U : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma eUnder eOver g : ℝ) : ℝ :=
  sSup ((fun u : (Fin K → ℝ) × ℝ ↦
    stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 g) ''
    nslActionSet dBar eUnder eOver)

/-- Unfolding definition of `optStageValue`. -/
theorem optStageValue_def {K : ℕ} (U : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (piPlus piMinus tau rho gamma eUnder eOver g : ℝ) :
    optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver g =
      sSup ((fun u : (Fin K → ℝ) × ℝ ↦
        stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 g) ''
        nslActionSet dBar eUnder eOver) := by rfl

/-- Continuity of the piecewise-linear NEM X payment function `nemPayment`. -/
theorem continuous_nemPayment (piPlus piMinus piZero : ℝ) :
    Continuous (nemPayment piPlus piMinus piZero) :=
  (funext (nemPayment_def piPlus piMinus piZero)) ▸
    ((continuous_const.mul continuous_posPart).sub
      (continuous_const.mul continuous_negPart)).add continuous_const

/-- Continuity of `stageCooptObjective` on the compact action set `nslActionSet`. -/
theorem continuousOn_stageCooptObjective {K : ℕ} {U : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} (hU_cont : ∀ k, ContinuousOn (U k) (Set.Icc 0 (dBar k)))
    (piPlus piMinus tau rho gamma eUnder eOver g : ℝ) :
    ContinuousOn
      (fun u : (Fin K → ℝ) × ℝ ↦ stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 g)
      (nslActionSet dBar eUnder eOver) := by
  have h_eq : (fun u : (Fin K → ℝ) × ℝ ↦
      stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 g) =
      fun u ↦ (∑ k, U k (u.1 k)) - nemPayment piPlus piMinus 0 ((∑ k, u.1 k) + u.2 - g) +
        gamma * socDelta tau rho u.2 := by
    ext u
    rw [stageCooptObjective_def, prosumerSurplus_def, totalUtility_def, netConsumption_def,
      totalConsumption_def]
  rw [h_eq]
  have hU_sum : ContinuousOn (fun u : (Fin K → ℝ) × ℝ ↦ ∑ k, U k (u.1 k))
      (nslActionSet dBar eUnder eOver) :=
    continuousOn_finsetSum Finset.univ fun k _ ↦
      (hU_cont k).comp ((continuous_apply k).comp continuous_fst).continuousOn
        fun u hu ↦ (mem_consumptionSet_iff.mp hu.1) k
  have hnet : Continuous (fun u : (Fin K → ℝ) × ℝ ↦ (∑ k, u.1 k) + u.2 - g) :=
    ((continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_apply k).comp continuous_fst).add continuous_snd).sub continuous_const
  exact (hU_sum.sub ((continuous_nemPayment piPlus piMinus 0).comp hnet).continuousOn).add
    (continuous_const.mul ((continuous_socDelta tau rho).comp continuous_snd)).continuousOn

/-- Under continuous device utilities on $[0, \overline{d}_k]$, the single-stage co-optimization
objective is bounded above on `nslActionSet`. -/
theorem bddAbove_stageCooptObjective_nslActionSet {K : ℕ} {U : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} (hU_cont : ∀ k, ContinuousOn (U k) (Set.Icc 0 (dBar k)))
    (piPlus piMinus tau rho gamma eUnder eOver g : ℝ) :
    BddAbove ((fun u : (Fin K → ℝ) × ℝ ↦
      stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 g) ''
      nslActionSet dBar eUnder eOver) :=
  ((isCompact_nslActionSet dBar eUnder eOver).image_of_continuousOn
    (continuousOn_stageCooptObjective hU_cont piPlus piMinus tau rho gamma eUnder eOver g)).bddAbove

/-- Any feasible action in `nslActionSet` achieves stage objective at most `optStageValue`. -/
theorem le_optStageValue {K : ℕ} {U : Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
    (hU_cont : ∀ k, ContinuousOn (U k) (Set.Icc 0 (dBar k)))
    (piPlus piMinus tau rho gamma : ℝ) {eUnder eOver : ℝ} (g : ℝ)
    {u : (Fin K → ℝ) × ℝ} (hu : u ∈ nslActionSet dBar eUnder eOver) :
    stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 g ≤
      optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver g :=
  le_csSup
    (bddAbove_stageCooptObjective_nslActionSet hU_cont piPlus piMinus tau rho gamma eUnder eOver g)
    (Set.mem_image_of_mem _ hu)

/-- If $u^\ast \in \mathcal{D} \times [-\underline{e}, \overline{e}]$ maximizes
`stageCooptObjective` over `nslActionSet`, then `optStageValue` equals its objective value. -/
theorem optStageValue_eq_of_maximizer {K : ℕ} {U : Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
    {eUnder eOver : ℝ} (hU_cont : ∀ k, ContinuousOn (U k) (Set.Icc 0 (dBar k)))
    (piPlus piMinus tau rho gamma g : ℝ) {uStar : (Fin K → ℝ) × ℝ}
    (huStar : uStar ∈ nslActionSet dBar eUnder eOver)
    (hMax : ∀ u ∈ nslActionSet dBar eUnder eOver,
      stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 g ≤
        stageCooptObjective U piPlus piMinus tau rho gamma uStar.1 uStar.2 g) :
    optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver g =
      stageCooptObjective U piPlus piMinus tau rho gamma uStar.1 uStar.2 g := by
  refine le_antisymm ?_ (le_optStageValue hU_cont piPlus piMinus tau rho gamma g huStar)
  rw [optStageValue_def]
  refine csSup_le ⟨_, Set.mem_image_of_mem _ huStar⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hMax u hu

/-- Extreme value attainment: under continuous device utilities and non-negative action limits,
there exists $u^\ast \in \mathcal{D} \times [-\underline{e}, \overline{e}]$ attaining
`optStageValue`. -/
theorem exists_maximizer_stageCooptObjective {K : ℕ} {U : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {eUnder eOver : ℝ}
    (hdBar : ∀ k, 0 ≤ dBar k) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hU_cont : ∀ k, ContinuousOn (U k) (Set.Icc 0 (dBar k)))
    (piPlus piMinus tau rho gamma g : ℝ) :
    ∃ uStar ∈ nslActionSet dBar eUnder eOver,
      stageCooptObjective U piPlus piMinus tau rho gamma uStar.1 uStar.2 g =
        optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver g ∧
      ∀ u ∈ nslActionSet dBar eUnder eOver,
        stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 g ≤
          stageCooptObjective U piPlus piMinus tau rho gamma uStar.1 uStar.2 g := by
  obtain ⟨uStar, huStar, hMax⟩ :=
    (isCompact_nslActionSet dBar eUnder eOver).exists_isMaxOn
      (nslActionSet_nonempty hdBar heUnder heOver)
      (continuousOn_stageCooptObjective hU_cont piPlus piMinus tau rho gamma eUnder eOver g)
  exact ⟨uStar, huStar,
    (optStageValue_eq_of_maximizer hU_cont piPlus piMinus tau rho gamma g huStar hMax).symm, hMax⟩

private lemma abs_posPart_sub_le (x y : ℝ) : |posPart x - posPart y| ≤ |x - y| := by
  rw [posPart_def, posPart_def, abs_le]
  constructor
  · rcases le_total 0 y with hy | hy
    · rw [max_eq_right hy]
      linarith [le_abs_self (y - x), abs_sub_comm x y, le_max_right 0 x]
    · rw [max_eq_left hy]; linarith [le_max_left 0 x, abs_nonneg (x - y)]
  · rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx]; linarith [le_abs_self (x - y), le_max_right 0 y]
    · rw [max_eq_left hx]; linarith [le_max_left 0 y, abs_nonneg (x - y)]

/-- Global Lipschitz bound $|P_\pi^{\mathrm{NEM}}(z_1) - P_\pi^{\mathrm{NEM}}(z_2)| \le
(|\pi^+| + |\pi^-|) |z_1 - z_2|$ for `nemPayment`. -/
theorem abs_nemPayment_sub_le (piPlus piMinus z₁ z₂ : ℝ) :
    |nemPayment piPlus piMinus 0 z₁ - nemPayment piPlus piMinus 0 z₂| ≤
      (|piPlus| + |piMinus|) * |z₁ - z₂| := by
  have hneg : |negPart z₁ - negPart z₂| ≤ |z₁ - z₂| := by
    have h : negPart z₁ - negPart z₂ = posPart (-z₁) - posPart (-z₂) := by
      rw [negPart_def, negPart_def, posPart_def, posPart_def]
    have h3 : |-z₁ - -z₂| = |z₁ - z₂| := by rw [← abs_neg]; ring_nf
    rw [h, ← h3]
    exact abs_posPart_sub_le (-z₁) (-z₂)
  have hdiff : nemPayment piPlus piMinus 0 z₁ - nemPayment piPlus piMinus 0 z₂ =
      piPlus * (posPart z₁ - posPart z₂) - piMinus * (negPart z₁ - negPart z₂) := by
    rw [nemPayment_def, nemPayment_def]; ring
  rw [hdiff]
  calc
    |piPlus * (posPart z₁ - posPart z₂) - piMinus * (negPart z₁ - negPart z₂)|
      ≤ |piPlus| * |posPart z₁ - posPart z₂| + |piMinus| * |negPart z₁ - negPart z₂| := by
        simpa [abs_mul] using abs_sub (piPlus * (posPart z₁ - posPart z₂))
          (piMinus * (negPart z₁ - negPart z₂))
    _ ≤ |piPlus| * |z₁ - z₂| + |piMinus| * |z₁ - z₂| := add_le_add
        (mul_le_mul_of_nonneg_left (abs_posPart_sub_le z₁ z₂) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hneg (abs_nonneg _))
    _ = (|piPlus| + |piMinus|) * |z₁ - z₂| := by ring

section SingleStageRegularity

variable {K : ℕ} {U : Fin K → ℝ → ℝ} {dBar : Fin K → ℝ} {eUnder eOver : ℝ}
  (hdBar : ∀ k, 0 ≤ dBar k) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
  (hU_cont : ∀ k, ContinuousOn (U k) (Set.Icc 0 (dBar k)))

include hdBar heUnder heOver hU_cont in
/-- Global Lipschitz difference bound $|v_t^\ast(g_1) - v_t^\ast(g_2)| \le
(|\pi^+| + |\pi^-|) |g_1 - g_2|$ for `optStageValue`. -/
theorem abs_optStageValue_sub_le (piPlus piMinus tau rho gamma g₁ g₂ : ℝ) :
    |optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver g₁ -
        optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver g₂| ≤
      (|piPlus| + |piMinus|) * |g₁ - g₂| := by
  have hstep : ∀ a b : ℝ,
      optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver a -
        optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver b ≤
        (|piPlus| + |piMinus|) * |a - b| := by
    intro a b
    rw [sub_le_iff_le_add, optStageValue_def]
    refine csSup_le ((nslActionSet_nonempty hdBar heUnder heOver).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hub := le_optStageValue hU_cont piPlus piMinus tau rho gamma b hu
    have hdiff : stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 a -
        stageCooptObjective U piPlus piMinus tau rho gamma u.1 u.2 b =
        nemPayment piPlus piMinus 0 (netConsumption u.1 u.2 b) -
          nemPayment piPlus piMinus 0 (netConsumption u.1 u.2 a) := by
      rw [stageCooptObjective_def, stageCooptObjective_def, prosumerSurplus_def,
        prosumerSurplus_def]; ring
    have hz : |netConsumption u.1 u.2 b - netConsumption u.1 u.2 a| = |a - b| := by
      rw [netConsumption_def, netConsumption_def]; ring_nf
    have h1 := le_abs_self (nemPayment piPlus piMinus 0 (netConsumption u.1 u.2 b) -
      nemPayment piPlus piMinus 0 (netConsumption u.1 u.2 a))
    have h2 := abs_nemPayment_sub_le piPlus piMinus (netConsumption u.1 u.2 b)
      (netConsumption u.1 u.2 a)
    rw [hz] at h2
    linarith
  exact abs_sub_le_iff.mpr ⟨hstep g₁ g₂, abs_sub_comm g₁ g₂ ▸ hstep g₂ g₁⟩

include hdBar heUnder heOver hU_cont in
/-- `optStageValue` is globally Lipschitz continuous with constant $|\pi^+| + |\pi^-|$. -/
theorem lipschitzWith_optStageValue (piPlus piMinus tau rho gamma : ℝ) :
    LipschitzWith (Real.toNNReal (|piPlus| + |piMinus|))
      (optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver) :=
  LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact abs_optStageValue_sub_le hdBar heUnder heOver hU_cont piPlus piMinus tau rho gamma g₁ g₂

include hdBar heUnder heOver hU_cont in
/-- `optStageValue` is continuous on $\mathbb{R}$. -/
theorem continuous_optStageValue (piPlus piMinus tau rho gamma : ℝ) :
    Continuous (optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver) :=
  (lipschitzWith_optStageValue hdBar heUnder heOver hU_cont piPlus piMinus tau rho gamma).continuous

include hdBar heUnder heOver hU_cont in
/-- `optStageValue` is strongly measurable on $\mathbb{R}$. -/
theorem stronglyMeasurable_optStageValue (piPlus piMinus tau rho gamma : ℝ) :
    StronglyMeasurable (optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver) :=
  (continuous_optStageValue hdBar heUnder heOver hU_cont
    piPlus piMinus tau rho gamma).stronglyMeasurable

include hdBar heUnder heOver hU_cont in
/-- Linear growth bound $|v_t^\ast(g)| \le |v_t^\ast(0)| + (|\pi^+| + |\pi^-|) |g|$ for
`optStageValue`. -/
theorem optStageValue_linear_growth (piPlus piMinus tau rho gamma g : ℝ) :
    |optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver g| ≤
      |optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver 0| +
        (|piPlus| + |piMinus|) * |g| := by
  have h := abs_optStageValue_sub_le hdBar heUnder heOver hU_cont piPlus piMinus tau rho gamma g 0
  have htri := abs_add_le (optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver 0)
    (optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver g -
      optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver 0)
  rw [sub_zero] at h; rw [add_sub_cancel] at htri; linarith

include hdBar heUnder heOver hU_cont in
/-- Single-stage generation export lower bound: when $\pi^- \le \pi^+$ and $\epsilon \ge 0$,
$v_t^\ast(g) + \pi^- \epsilon \le v_t^\ast(g + \epsilon)$. -/
theorem optStageValue_add_piMinus_mul_le {piPlus piMinus : ℝ} (hPi : piMinus ≤ piPlus)
    (tau rho gamma g : ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver g + piMinus * eps ≤
      optStageValue U dBar piPlus piMinus tau rho gamma eUnder eOver (g + eps) := by
  rw [← le_sub_iff_add_le, optStageValue_def]
  refine csSup_le ((nslActionSet_nonempty hdBar heUnder heOver).image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  have hub := le_optStageValue hU_cont piPlus piMinus tau rho gamma (g + eps) hu
  let z := netConsumption u.1 u.2 g
  have hz' : netConsumption u.1 u.2 (g + eps) = z - eps := by
    dsimp [z]; rw [netConsumption_def, netConsumption_def]; ring
  have h1 := nemPayment_sub_lam_mul piPlus piMinus piMinus z
  have h2 := nemPayment_sub_lam_mul piPlus piMinus piMinus (z - eps)
  rw [sub_self, zero_mul, add_zero] at h1 h2
  have hmul : (piPlus - piMinus) * posPart (z - eps) ≤ (piPlus - piMinus) * posPart z :=
    mul_le_mul_of_nonneg_left
      (by rw [posPart_def, posPart_def]; exact max_le_max le_rfl (by linarith))
      (sub_nonneg.mpr hPi)
  rw [le_sub_iff_add_le, stageCooptObjective_def, prosumerSurplus_def]
  rw [stageCooptObjective_def, prosumerSurplus_def, hz'] at hub
  linarith

end SingleStageRegularity

/-! ### Backward-Induction Well-Definedness and Marginal Value of Storage -/

/-- Under a linear conditional first-moment bound on a Markov kernel $\kappa$, any strongly
measurable function $w$ with linear growth $|w(g')| \le C + D |g'|$ is Bochner integrable under
$\kappa(g)$ with linear integral growth bound. -/
theorem integrable_and_integral_bound_of_linear_growth {κ : Kernel ℝ ℝ}
    [IsMarkovKernel κ] {A B : ℝ}
    (hMom : ∀ g, Integrable id (κ g) ∧ (∫ g', |g'| ∂(κ g)) ≤ A + B * |g|)
    {w : ℝ → ℝ} (hw_meas : StronglyMeasurable w) {C D : ℝ} (hD : 0 ≤ D)
    (hw_lin : ∀ g', |w g'| ≤ C + D * |g'|) (g : ℝ) :
    Integrable w (κ g) ∧ |∫ g', w g' ∂(κ g)| ≤ (C + D * A) + (D * B) * |g| := by
  have hAbsInt : Integrable (fun g' : ℝ ↦ |g'|) (κ g) := (hMom g).1.abs
  have hInt_dom : Integrable (fun g' : ℝ ↦ C + D * |g'|) (κ g) :=
    (integrable_const C).add (hAbsInt.const_mul D)
  have hInt_w : Integrable w (κ g) := Integrable.mono' hInt_dom hw_meas.aestronglyMeasurable
    (by filter_upwards with g'; simpa [Real.norm_eq_abs] using hw_lin g')
  refine ⟨hInt_w, ?_⟩
  calc
    |∫ g', w g' ∂(κ g)| = ‖∫ g', w g' ∂(κ g)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ g', ‖w g'‖ ∂(κ g) := norm_integral_le_integral_norm w
    _ ≤ ∫ g', (C + D * |g'|) ∂(κ g) :=
        integral_mono hInt_w.norm hInt_dom fun g' ↦ by simpa [Real.norm_eq_abs] using hw_lin g'
    _ = C + D * (∫ g', |g'| ∂(κ g)) := by
        rw [integral_add (integrable_const C) (hAbsInt.const_mul D)]
        simp [integral_const_mul]
    _ ≤ C + D * (A + B * |g|) := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hMom g).2 hD)
    _ = (C + D * A) + (D * B) * |g| := by ring

private lemma sSup_image_add_const {α : Type*} {S : Set α} (hS : S.Nonempty) {F : α → ℝ}
    (hBdd : BddAbove (F '' S)) (c : ℝ) :
    BddAbove ((fun u ↦ F u + c) '' S) ∧ sSup ((fun u ↦ F u + c) '' S) = sSup (F '' S) + c := by
  rcases hBdd with ⟨M, hM⟩
  have hBdd' : BddAbove ((fun u ↦ F u + c) '' S) := by
    refine ⟨M + c, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    linarith [hM (Set.mem_image_of_mem F hu)]
  refine ⟨hBdd', le_antisymm ?_ ?_⟩
  · refine csSup_le (hS.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    linarith [le_csSup ⟨M, hM⟩ (Set.mem_image_of_mem F hu)]
  · have hle : sSup (F '' S) ≤ sSup ((fun u ↦ F u + c) '' S) - c := by
      refine csSup_le (hS.image F) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact le_sub_iff_add_le.mpr (le_csSup hBdd' (Set.mem_image_of_mem (fun u ↦ F u + c) hu))
    linarith

section BellmanBackwardInduction

variable {T K : ℕ} {U : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
  {piPlus piMinus : Fin T → ℝ} {tau rho gamma eUnder eOver s0 : ℝ}
  {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
  (hMom : HasLinearFirstMoment κ)
  (hdBar : ∀ k, 0 ≤ dBar k) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
  (hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)))

include hMom hdBar heUnder heOver hU_cont in
/-- Backward-inductive affine-in-SoC decomposition of `bellmanValue`: at every stage
$t \in \{0, \ldots, T\}$, there exists a strongly measurable linear-growth function $w_t$ of $g_t$
such that $V_t(s, g) = \gamma (s - s_0) + w_t(g)$ for all $s, g \in \mathbb{R}$. -/
theorem bellmanValue_eq_terminalSalvage_add (t : Fin (T + 1)) :
    ∃ w : ℝ → ℝ, StronglyMeasurable w ∧
      (∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ g, |w g| ≤ C + D * |g|) ∧
      ∀ s g, bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g =
        terminalSalvage gamma s s0 + w g := by
  induction t using Fin.reverseInduction with
  | last =>
    exact ⟨fun _ ↦ 0, stronglyMeasurable_const, ⟨0, 0, le_rfl, le_rfl, fun _ ↦ by simp⟩,
      fun s g ↦ by simp⟩
  | cast i ih =>
    rcases ih with ⟨wNext, hw_meas, ⟨C, D, hC, hD, hw_lin⟩, hw_eq⟩
    rcases hasLinearFirstMoment_iff.mp hMom i with ⟨A, B, hA, hB, hMom_i⟩
    let w : ℝ → ℝ := fun g ↦
      optStageValue (U i) dBar (piPlus i) (piMinus i) tau rho gamma eUnder eOver g +
        ∫ g', wNext g' ∂(κ i g)
    have hw_meas' : StronglyMeasurable w :=
      (stronglyMeasurable_optStageValue hdBar heUnder heOver (hU_cont i)
        (piPlus i) (piMinus i) tau rho gamma).add hw_meas.integral_kernel
    let C₀ := |optStageValue (U i) dBar (piPlus i) (piMinus i) tau rho gamma eUnder eOver 0|
    let D₀ := |piPlus i| + |piMinus i|
    refine ⟨w, hw_meas', ⟨C₀ + (C + D * A), D₀ + D * B, by positivity, by positivity, fun g ↦ ?_⟩,
      fun s g ↦ ?_⟩
    · have h1 := optStageValue_linear_growth hdBar heUnder heOver (hU_cont i)
        (piPlus i) (piMinus i) tau rho gamma g
      have h2 := (integrable_and_integral_bound_of_linear_growth hMom_i hw_meas hD hw_lin g).2
      have htri := abs_add_le
        (optStageValue (U i) dBar (piPlus i) (piMinus i) tau rho gamma eUnder eOver g)
        (∫ g', wNext g' ∂(κ i g))
      dsimp [w]; linarith
    · have hInt_w := (integrable_and_integral_bound_of_linear_growth hMom_i hw_meas hD hw_lin g).1
      have himg : (fun u : (Fin K → ℝ) × ℝ ↦
          prosumerSurplus (U i) (piPlus i) (piMinus i) 0 u.1 u.2 g +
            ∫ g', bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ i.succ
              (nextSoC tau rho s u.2) g' ∂(κ i g)) =
          fun u ↦ stageCooptObjective (U i) (piPlus i) (piMinus i) tau rho gamma u.1 u.2 g +
            (terminalSalvage gamma s s0 + ∫ g', wNext g' ∂(κ i g)) := by
        ext u
        have hfun : (fun g' ↦
            bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ i.succ
              (nextSoC tau rho s u.2) g') =
            fun g' ↦ terminalSalvage gamma (nextSoC tau rho s u.2) s0 + wNext g' :=
          funext (hw_eq _)
        rw [hfun, integral_add (integrable_const _) hInt_w, nextSoC_def, terminalSalvage_def,
          terminalSalvage_def, stageCooptObjective_def]
        simp; ring
      rw [bellmanValue_castSucc, himg, (sSup_image_add_const
        (nslActionSet_nonempty hdBar heUnder heOver)
        (bddAbove_stageCooptObjective_nslActionSet (hU_cont i) (piPlus i) (piMinus i)
          tau rho gamma eUnder eOver g) _).2, ← optStageValue_def]
      dsimp [w]; ring

include hMom hdBar heUnder heOver hU_cont in
/-- For every stage $t$ and state-of-charge $s$, $g \mapsto V_t(s, g)$ is strongly measurable. -/
theorem stronglyMeasurable_bellmanValue (t : Fin (T + 1)) (s : ℝ) :
    StronglyMeasurable
      (fun g ↦ bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g) := by
  rcases bellmanValue_eq_terminalSalvage_add hMom hdBar heUnder heOver hU_cont t with
    ⟨w, hw_meas, _, hw_eq⟩
  exact (funext (hw_eq s)) ▸ stronglyMeasurable_const.add hw_meas

include hMom hdBar heUnder heOver hU_cont in
/-- For every stage $t$, kernel index $i$, and states $s, g$, $g' \mapsto V_t(s, g')$ is Bochner
integrable under $\kappa_i(g)$. -/
theorem integrable_bellmanValue (t : Fin (T + 1)) (i : Fin T) (s g : ℝ) :
    Integrable
      (fun g' ↦ bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g')
      (κ i g) := by
  rcases bellmanValue_eq_terminalSalvage_add hMom hdBar heUnder heOver hU_cont t with
    ⟨w, hw_meas, ⟨_, D, _, hD, hw_lin⟩, hw_eq⟩
  rcases hasLinearFirstMoment_iff.mp hMom i with ⟨_, _, _, _, hMom_i⟩
  exact (funext (hw_eq s)) ▸ (integrable_const _).add
    (integrable_and_integral_bound_of_linear_growth hMom_i hw_meas hD hw_lin g).1

include hMom hdBar heUnder heOver hU_cont in
/-- At every decision stage $t < T$, $g' \mapsto V_{t+1}(s, g')$ is Bochner integrable under
$\kappa_t(g)$. -/
theorem integrable_bellmanValue_succ (t : Fin T) (s g : ℝ) :
    Integrable
      (fun g' ↦ bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t.succ s g')
      (κ t g) :=
  integrable_bellmanValue hMom hdBar heUnder heOver hU_cont t.succ t s g

include hMom hdBar heUnder heOver hU_cont in
/-- Exact linear state-of-charge shift law $V_t(s + \Delta, g) = V_t(s, g) + \gamma \Delta$ for
`bellmanValue` across all stages $t \in \{0, \ldots, T\}$ and all $s, \Delta, g \in \mathbb{R}$. -/
theorem prop_MVoS_shift (t : Fin (T + 1)) (s Δ g : ℝ) :
    bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t (s + Δ) g =
      bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g + gamma * Δ := by
  rcases bellmanValue_eq_terminalSalvage_add hMom hdBar heUnder heOver hU_cont t with
    ⟨w, _, _, hw_eq⟩
  rw [hw_eq (s + Δ) g, hw_eq s g, terminalSalvage_def, terminalSalvage_def]; ring

include hMom hdBar heUnder heOver hU_cont in
/-- Constant marginal value of storage $\frac{\partial}{\partial s} V_t(s, g) = \gamma$ at every
stage $t \in \{0, \ldots, T\}$ and state $(s, g)$. -/
theorem prop_MVoS_hasDerivAt (t : Fin (T + 1)) (s g : ℝ) :
    HasDerivAt
      (fun s' ↦ bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s' g)
      gamma s := by
  have hfun : (fun s' ↦ bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s' g) =
      fun s' ↦ bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t 0 g +
        gamma * s' :=
    funext fun s' ↦ by simpa using prop_MVoS_shift hMom hdBar heUnder heOver hU_cont t 0 s' g
  rw [hfun]
  simpa using ((hasDerivAt_id s).const_mul gamma).const_add
    (bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t 0 g)

include hMom hdBar heUnder heOver hU_cont in
/-- For $\gamma \ge 0$, $s \mapsto V_t(s, g)$ is monotone non-decreasing at every stage $t$. -/
theorem prop_MVoS_monotone_soc (hgamma : 0 ≤ gamma) (t : Fin (T + 1)) (g : ℝ) :
    Monotone
      (fun s ↦ bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g) := by
  intro s₁ s₂ hs
  dsimp only
  have h := prop_MVoS_shift (piPlus := piPlus) (piMinus := piMinus) (tau := tau) (rho := rho)
    (gamma := gamma) (s0 := s0) hMom hdBar heUnder heOver hU_cont t s₁ (s₂ - s₁) g
  rw [add_sub_cancel] at h
  linarith [mul_nonneg hgamma (sub_nonneg.mpr hs)]

include hMom hdBar heUnder heOver hU_cont in
/-- Strict state-of-charge monotonicity for $\gamma > 0$ and $\epsilon > 0$:
$\gamma \epsilon + V_t(s, g) \le V_t(s + \epsilon, g)$ and $V_t(s, g) < V_t(s + \epsilon, g)$. -/
theorem prop_MVoS_strictMono_soc (hgamma : 0 < gamma) (t : Fin (T + 1)) (s g : ℝ)
    {eps : ℝ} (heps : 0 < eps) :
    gamma * eps + bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g ≤
        bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t (s + eps) g ∧
      bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g <
        bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t (s + eps) g := by
  rw [prop_MVoS_shift hMom hdBar heUnder heOver hU_cont t s eps g]
  have hpos := mul_pos hgamma heps
  exact ⟨by linarith, by linarith⟩

include hMom hdBar heUnder heOver hU_cont in
private lemma bellmanValue_stageFun_eq (t : Fin T) (s g : ℝ) :
    (fun u : (Fin K → ℝ) × ℝ ↦
      prosumerSurplus (U t) (piPlus t) (piMinus t) 0 u.1 u.2 g +
        ∫ g', bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t.succ
          (nextSoC tau rho s u.2) g' ∂(κ t g)) =
      fun u ↦ stageCooptObjective (U t) (piPlus t) (piMinus t) tau rho gamma u.1 u.2 g +
        ∫ g', bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t.succ s g'
          ∂(κ t g) := by
  ext u
  have hInt : Integrable (fun g' ↦
      bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t.succ s g') (κ t g) :=
    integrable_bellmanValue_succ hMom hdBar heUnder heOver hU_cont t s g
  have hfun : (fun g' ↦
      bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t.succ
        (nextSoC tau rho s u.2) g') =
      fun g' ↦ bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t.succ s g' +
        gamma * socDelta tau rho u.2 :=
    funext fun g' ↦ by
      rw [nextSoC_def]
      exact prop_MVoS_shift hMom hdBar heUnder heOver hU_cont t.succ s (socDelta tau rho u.2) g'
  rw [hfun, integral_add hInt (integrable_const _), stageCooptObjective_def]
  simp; ring

include hMom hdBar heUnder heOver hU_cont in
/-- At every stage $t < T$, the Bellman maximand image over `nslActionSet` is bounded above. -/
theorem bddAbove_bellmanValue_stageSet (t : Fin T) (s g : ℝ) :
    BddAbove ((fun u : (Fin K → ℝ) × ℝ ↦
      prosumerSurplus (U t) (piPlus t) (piMinus t) 0 u.1 u.2 g +
        ∫ g', bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t.succ
          (nextSoC tau rho s u.2) g' ∂(κ t g)) '' nslActionSet dBar eUnder eOver) := by
  rw [bellmanValue_stageFun_eq hMom hdBar heUnder heOver hU_cont t s g]
  exact (sSup_image_add_const (nslActionSet_nonempty hdBar heUnder heOver)
    (bddAbove_stageCooptObjective_nslActionSet (hU_cont t) (piPlus t) (piMinus t)
      tau rho gamma eUnder eOver g) _).1

include hMom hdBar heUnder heOver hU_cont in
/-- Decoupling of the Bellman recursion into `optStageValue` plus expected continuation value at
the unshifted state-of-charge $s$:
$V_t(s, g) = v_t^\ast(g) + \int V_{t+1}(s, g')\, d\kappa_t(g)(g')$. -/
theorem bellmanValue_castSucc_eq_optStageValue_add_integral (t : Fin T) (s g : ℝ) :
    bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t.castSucc s g =
      optStageValue (U t) dBar (piPlus t) (piMinus t) tau rho gamma eUnder eOver g +
        ∫ g', bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t.succ s g'
          ∂(κ t g) := by
  rw [bellmanValue_castSucc, bellmanValue_stageFun_eq hMom hdBar heUnder heOver hU_cont t s g,
    (sSup_image_add_const (nslActionSet_nonempty hdBar heUnder heOver)
      (bddAbove_stageCooptObjective_nslActionSet (hU_cont t) (piPlus t) (piMinus t)
        tau rho gamma eUnder eOver g) _).2, ← optStageValue_def]

end BellmanBackwardInduction

/-! ### Equivalence with SoC-Constrained Bellman Value and Stochastic Monotonicity -/

/-- Exact equivalence between `socConstrainedBellmanValue` and `bellmanValue` on the remaining-stage
non-binding SoC tube $[(T - t)\underline{e} / \rho, B - (T - t)\tau \overline{e}]$. -/
theorem socConstrainedBellmanValue_eq_bellmanValue_of_nsl {T K : ℕ}
    (U : Fin T → Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (piPlus piMinus : Fin T → ℝ)
    {tau rho : ℝ} (gamma B : ℝ) {eUnder eOver : ℝ} (s0 : ℝ) (κ : Fin T → Kernel ℝ ℝ)
    (htau : 0 < tau) (hrho : 0 < rho) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (t : Fin (T + 1)) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ t s g =
      bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g := by
  induction t using Fin.reverseInduction generalizing s g with
  | last => simp
  | cast i ih =>
    have hi_lt : (i.val : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast i.isLt
    have hrem : 1 ≤ (T : ℝ) - (i.castSucc.val : ℝ) := by rw [Fin.val_castSucc]; linarith
    have hs_one_lo : eUnder / rho ≤ s := by
      have hmul := mul_le_mul_of_nonneg_right hrem (div_nonneg heUnder (le_of_lt hrho))
      rw [one_mul, ← mul_div_assoc] at hmul; exact le_trans hmul hs_lo
    have hs_one_hi : s ≤ B - tau * eOver := by
      have hmul := mul_le_mul_of_nonneg_right hrem (mul_nonneg (le_of_lt htau) heOver)
      linarith
    rw [socConstrainedBellmanValue_castSucc, bellmanValue_castSucc,
      socActionSet_eq_nslActionSet dBar htau hrho heUnder heOver hs_one_lo hs_one_hi]
    refine congrArg sSup (Set.image_congr fun u hu ↦ congrArg _ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun g' ↦ ?_)
    have hb := socDelta_bounds htau hrho heUnder heOver hu.2.1 hu.2.2
    rw [neg_div] at hb
    refine ih ?_ ?_ g'
    · rw [nextSoC_def, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [Fin.val_castSucc] at hs_lo
      have h1 : ((T : ℝ) - ((i.val : ℝ) + 1)) * eUnder / rho =
          ((T : ℝ) - (i.val : ℝ)) * eUnder / rho - eUnder / rho := by ring
      linarith
    · rw [nextSoC_def, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [Fin.val_castSucc] at hs_hi; linarith

/-- Linear marginal value of storage $V_t^{\mathrm{SoC}}(s + \Delta, g) =
V_t^{\mathrm{SoC}}(s, g) + \gamma \Delta$ for `socConstrainedBellmanValue` whenever both $s$ and
$s + \Delta$ lie in the remaining-stage non-binding SoC tube. -/
theorem socConstrainedBellmanValue_prop_MVoS_shift {T K : ℕ}
    {U : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ} {piPlus piMinus : Fin T → ℝ}
    {tau rho gamma B eUnder eOver s0 : ℝ} {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
    (hMom : HasLinearFirstMoment κ)
    (hdBar : ∀ k, 0 ≤ dBar k) (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)))
    (t : Fin (T + 1)) {s Δ : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver)
    (hsΔ_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s + Δ)
    (hsΔ_hi : s + Δ ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ
        t (s + Δ) g =
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ
        t s g + gamma * Δ := by
  rw [socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus gamma B s0 κ
      htau hrho heUnder heOver t hsΔ_lo hsΔ_hi g,
    socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus gamma B s0 κ
      htau hrho heUnder heOver t hs_lo hs_hi g]
  exact prop_MVoS_shift hMom hdBar heUnder heOver hU_cont t s Δ g

/-- Constant marginal value of storage $\frac{\partial}{\partial s} V_t^{\mathrm{SoC}}(s, g) =
\gamma$ on the open remaining-stage non-binding SoC tube
$((T - t)\underline{e} / \rho, B - (T - t)\tau \overline{e})$. -/
theorem socConstrainedBellmanValue_prop_MVoS_hasDerivAt {T K : ℕ}
    {U : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ} {piPlus piMinus : Fin T → ℝ}
    {tau rho gamma B eUnder eOver s0 : ℝ} {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
    (hMom : HasLinearFirstMoment κ)
    (hdBar : ∀ k, 0 ≤ dBar k) (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)))
    (t : Fin (T + 1)) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho < s)
    (hs_hi : s < B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) (g : ℝ) :
    HasDerivAt
      (fun s' ↦ socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ
        t s' g)
      gamma s := by
  have hBase := prop_MVoS_hasDerivAt (piPlus := piPlus) (piMinus := piMinus) (tau := tau)
    (rho := rho) (gamma := gamma) (s0 := s0) hMom hdBar heUnder heOver hU_cont t s g
  refine hBase.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs_lo hs_hi] with s' hs'
  exact socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus gamma B s0 κ
    htau hrho heUnder heOver t (le_of_lt hs'.1) (le_of_lt hs'.2) g

/-- For $\gamma \ge 0$, $s \mapsto V_t^{\mathrm{SoC}}(s, g)$ is monotone non-decreasing on the
remaining-stage non-binding SoC tube $[(T - t)\underline{e} / \rho, B - (T - t)\tau \overline{e}]$.
-/
theorem socConstrainedBellmanValue_monotone_soc_on_nsl {T K : ℕ}
    {U : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ} {piPlus piMinus : Fin T → ℝ}
    {tau rho gamma B eUnder eOver s0 : ℝ} {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
    (hMom : HasLinearFirstMoment κ)
    (hdBar : ∀ k, 0 ≤ dBar k) (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver) (hgamma : 0 ≤ gamma)
    (hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)))
    (t : Fin (T + 1)) (g : ℝ) :
    MonotoneOn
      (fun s ↦ socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ
        t s g)
      (Set.Icc (((T : ℝ) - (t.val : ℝ)) * eUnder / rho)
        (B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver)) := by
  intro s₁ hs₁ s₂ hs₂ hs
  dsimp only
  rw [socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus gamma B s0 κ
      htau hrho heUnder heOver t hs₁.1 hs₁.2 g,
    socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus gamma B s0 κ
      htau hrho heUnder heOver t hs₂.1 hs₂.2 g]
  exact prop_MVoS_monotone_soc hMom hdBar heUnder heOver hU_cont hgamma t g hs

/-- Under $0 \le \pi_t^- \le \pi_t^+$ and stochastic monotonicity
(`ProbabilityTheory.IsStochasticallyMonotoneKernel`) of every kernel $\kappa_t$,
$g \mapsto V_t(s, g)$ is monotone non-decreasing at every stage $t \in \{0, \ldots, T\}$. -/
theorem bellmanValue_monotone_gen {T K : ℕ} {U : Fin T → Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus : Fin T → ℝ} {tau rho gamma eUnder eOver s0 : ℝ}
    {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
    (hMom : HasLinearFirstMoment κ)
    (hdBar : ∀ k, 0 ≤ dBar k) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)))
    (hPi_nonneg : ∀ t, 0 ≤ piMinus t) (hPi_le : ∀ t, piMinus t ≤ piPlus t)
    (hStochMono : ∀ t, IsStochasticallyMonotoneKernel (κ t)) (t : Fin (T + 1)) (s : ℝ) :
    Monotone
      (fun g ↦ bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t s g) := by
  induction t using Fin.reverseInduction with
  | last => intro _ _ _; simp
  | cast i ih =>
    intro g₁ g₂ hg
    dsimp only
    rw [bellmanValue_castSucc_eq_optStageValue_add_integral hMom hdBar heUnder heOver hU_cont
        i s g₁,
      bellmanValue_castSucc_eq_optStageValue_add_integral hMom hdBar heUnder heOver hU_cont
        i s g₂]
    have hstep := optStageValue_add_piMinus_mul_le hdBar heUnder heOver (hU_cont i) (hPi_le i)
      tau rho gamma g₁ (sub_nonneg.mpr hg)
    rw [add_sub_cancel] at hstep
    have h1 : 0 ≤ piMinus i * (g₂ - g₁) := mul_nonneg (hPi_nonneg i) (sub_nonneg.mpr hg)
    have h2 := ((hStochMono i).isStochasticallyDominated hg).integral_le_of_monotone ih
      (stronglyMeasurable_bellmanValue (piPlus := piPlus) (piMinus := piMinus) (tau := tau)
        (rho := rho) (gamma := gamma) (s0 := s0) hMom hdBar heUnder heOver hU_cont
        i.succ s).measurable
      (integrable_bellmanValue_succ (piPlus := piPlus) (piMinus := piMinus) (tau := tau)
        (rho := rho) (gamma := gamma) (s0 := s0) hMom hdBar heUnder heOver hU_cont i s g₁)
      (integrable_bellmanValue_succ (piPlus := piPlus) (piMinus := piMinus) (tau := tau)
        (rho := rho) (gamma := gamma) (s0 := s0) hMom hdBar heUnder heOver hU_cont i s g₂)
    linarith

/-- Quantitative generation monotonicity under `ProbabilityTheory.IsStochasticallyMonotoneKernel`:
for $t < T$, $0 \le \pi_t^- \le \pi_t^+$, and $\epsilon \ge 0$,
$V_t(s, g) + \pi_t^- \epsilon \le V_t(s, g + \epsilon)$. -/
theorem bellmanValue_castSucc_add_piMinus_mul_le {T K : ℕ} {U : Fin T → Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus : Fin T → ℝ} {tau rho gamma eUnder eOver s0 : ℝ}
    {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
    (hMom : HasLinearFirstMoment κ)
    (hdBar : ∀ k, 0 ≤ dBar k) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)))
    (hPi_nonneg : ∀ t, 0 ≤ piMinus t) (hPi_le : ∀ t, piMinus t ≤ piPlus t)
    (hStochMono : ∀ t, IsStochasticallyMonotoneKernel (κ t))
    (t : Fin T) (s g : ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ t.castSucc s g +
        piMinus t * eps ≤
      bellmanValue U dBar piPlus piMinus tau rho gamma eUnder eOver s0 κ
        t.castSucc s (g + eps) := by
  rw [bellmanValue_castSucc_eq_optStageValue_add_integral hMom hdBar heUnder heOver hU_cont t s g,
    bellmanValue_castSucc_eq_optStageValue_add_integral hMom hdBar heUnder heOver hU_cont
      t s (g + eps)]
  have h1 := optStageValue_add_piMinus_mul_le hdBar heUnder heOver (hU_cont t) (hPi_le t)
    tau rho gamma g heps
  have h2 := ((hStochMono t).isStochasticallyDominated
      (le_add_of_nonneg_right heps : g ≤ g + eps)).integral_le_of_monotone
    (bellmanValue_monotone_gen hMom hdBar heUnder heOver hU_cont hPi_nonneg hPi_le hStochMono
      t.succ s)
    (stronglyMeasurable_bellmanValue (piPlus := piPlus) (piMinus := piMinus) (tau := tau)
      (rho := rho) (gamma := gamma) (s0 := s0) hMom hdBar heUnder heOver hU_cont
      t.succ s).measurable
    (integrable_bellmanValue_succ (piPlus := piPlus) (piMinus := piMinus) (tau := tau)
      (rho := rho) (gamma := gamma) (s0 := s0) hMom hdBar heUnder heOver hU_cont t s g)
    (integrable_bellmanValue_succ (piPlus := piPlus) (piMinus := piMinus) (tau := tau)
      (rho := rho) (gamma := gamma) (s0 := s0) hMom hdBar heUnder heOver hU_cont t s (g + eps))
  linarith

/-- Generation monotonicity for `socConstrainedBellmanValue` on the remaining-stage non-binding SoC
tube under `ProbabilityTheory.IsStochasticallyMonotoneKernel`. -/
theorem socConstrainedBellmanValue_monotone_gen_of_nsl {T K : ℕ} {U : Fin T → Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus : Fin T → ℝ} {tau rho gamma B eUnder eOver s0 : ℝ}
    {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
    (hMom : HasLinearFirstMoment κ)
    (hdBar : ∀ k, 0 ≤ dBar k) (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)))
    (hPi_nonneg : ∀ t, 0 ≤ piMinus t) (hPi_le : ∀ t, piMinus t ≤ piPlus t)
    (hStochMono : ∀ t, IsStochasticallyMonotoneKernel (κ t))
    (t : Fin (T + 1)) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.val : ℝ)) * tau * eOver) :
    Monotone
      (fun g ↦ socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ
        t s g) := by
  intro g₁ g₂ hg
  dsimp only
  rw [socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus gamma B s0 κ
      htau hrho heUnder heOver t hs_lo hs_hi g₁,
    socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus gamma B s0 κ
      htau hrho heUnder heOver t hs_lo hs_hi g₂]
  exact bellmanValue_monotone_gen hMom hdBar heUnder heOver hU_cont hPi_nonneg hPi_le hStochMono
    t s hg

/-- Quantitative generation export lower bound for `socConstrainedBellmanValue` on the
remaining-stage non-binding SoC tube under `ProbabilityTheory.IsStochasticallyMonotoneKernel`. -/
theorem socConstrainedBellmanValue_castSucc_add_piMinus_mul_le_of_nsl {T K : ℕ}
    {U : Fin T → Fin K → ℝ → ℝ} {dBar : Fin K → ℝ} {piPlus piMinus : Fin T → ℝ}
    {tau rho gamma B eUnder eOver s0 : ℝ} {κ : Fin T → Kernel ℝ ℝ} [∀ t, IsMarkovKernel (κ t)]
    (hMom : HasLinearFirstMoment κ)
    (hdBar : ∀ k, 0 ≤ dBar k) (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)))
    (hPi_nonneg : ∀ t, 0 ≤ piMinus t) (hPi_le : ∀ t, piMinus t ≤ piPlus t)
    (hStochMono : ∀ t, IsStochasticallyMonotoneKernel (κ t))
    (t : Fin T) {s : ℝ}
    (hs_lo : ((T : ℝ) - (t.castSucc.val : ℝ)) * eUnder / rho ≤ s)
    (hs_hi : s ≤ B - ((T : ℝ) - (t.castSucc.val : ℝ)) * tau * eOver)
    (g : ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ
        t.castSucc s g + piMinus t * eps ≤
      socConstrainedBellmanValue U dBar piPlus piMinus tau rho gamma B eUnder eOver s0 κ
        t.castSucc s (g + eps) := by
  rw [socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus gamma B s0 κ
      htau hrho heUnder heOver t.castSucc hs_lo hs_hi g,
    socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus gamma B s0 κ
      htau hrho heUnder heOver t.castSucc hs_lo hs_hi (g + eps)]
  exact bellmanValue_castSucc_add_piMinus_mul_le hMom hdBar heUnder heOver hU_cont hPi_nonneg
    hPi_le hStochMono t s g heps

/-- Measurable negatively-correlated deterministic renewable transition map
$g \mapsto 10 \cdot \mathbf{1}_{g \le 0}$. -/
noncomputable def negCorrGenMap (g : ℝ) : ℝ := if g ≤ 0 then 10 else 0

private lemma measurable_negCorrGenMap : Measurable negCorrGenMap :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- Genuine Markov kernel associated with `negCorrGenMap`. -/
noncomputable def negCorrKernel : Kernel ℝ ℝ :=
  Kernel.deterministic negCorrGenMap measurable_negCorrGenMap

private instance instIsMarkovKernelNegCorrKernel : IsMarkovKernel negCorrKernel := by
  dsimp [negCorrKernel]; infer_instance

private lemma quad_bench_optStageValue_eval :
    let U₁ : Fin 1 → ℝ → ℝ := fun _ ↦ quadUtility 10 2
    let dBar₁ : Fin 1 → ℝ := fun _ ↦ 5
    optStageValue U₁ dBar₁ 6 2 1 1 4 1 1 0 = 6 ∧
      optStageValue U₁ dBar₁ 6 2 1 1 4 1 1 1 = 12 ∧
      optStageValue U₁ dBar₁ 6 2 1 1 4 1 1 10 = 38 := by
  intro U₁ dBar₁
  have hU_cont : ∀ k : Fin 1, ContinuousOn (U₁ k) (Set.Icc 0 (dBar₁ k)) := fun _ x hx ↦
    (hasDerivAt_quadUtility (by norm_num) (by norm_num) hx).continuousAt.continuousWithinAt
  have hquad : ∀ x ∈ Set.Icc (0 : ℝ) 5, quadUtility 10 2 x = 10 * x - x ^ 2 := fun x hx ↦ by
    rw [quadUtility_def]
    have hle : x ≤ 10 / 2 := by linarith [hx.2]
    simp only [hle, ↓reduceIte]; ring
  have hsoc1 : ∀ e : ℝ, socDelta 1 1 e = e := fun e ↦ by
    rw [socDelta_def, one_mul, div_one, posPart_sub_negPart]
  have heval_low : ∀ g : ℝ, g = 0 ∨ g = 1 →
      optStageValue U₁ dBar₁ 6 2 1 1 4 1 1 g = 6 + 6 * g := by
    intro g hg
    let uStar : (Fin 1 → ℝ) × ℝ := (fun _ ↦ 2, -1)
    have huStar : uStar ∈ nslActionSet dBar₁ 1 1 := by
      rw [mem_nslActionSet_iff, mem_consumptionSet_iff]
      exact ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    have hz_nonneg : 0 ≤ netConsumption uStar.1 uStar.2 g := by
      rw [netConsumption_def, totalConsumption_def, Fin.sum_univ_one]
      rcases hg with rfl | rfl <;> norm_num [uStar]
    have hval : stageCooptObjective U₁ 6 2 1 1 4 uStar.1 uStar.2 g = 6 + 6 * g := by
      rw [stageCooptObjective_def, prosumerSurplus_def, totalUtility_def, Fin.sum_univ_one,
        nemPayment_of_nonneg 6 2 0 hz_nonneg, netConsumption_def, totalConsumption_def,
        Fin.sum_univ_one, hsoc1]
      dsimp [U₁, uStar]; rw [hquad 2 ⟨by norm_num, by norm_num⟩]; ring
    rw [optStageValue_eq_of_maximizer hU_cont 6 2 1 1 4 g huStar, hval]
    intro u hu
    have hdec := stageCooptObjective_lagrangian_decomp U₁ 6 2 1 1 4 6 u.1 u.2 g
    rw [Fin.sum_univ_one, hsoc1] at hdec
    have hUx : U₁ 0 (u.1 0) = 10 * u.1 0 - (u.1 0) ^ 2 :=
      hquad (u.1 0) ((mem_consumptionSet_iff.mp hu.1) 0)
    have hnem := lam_mul_le_nemPayment (by norm_num : (2 : ℝ) ≤ 6) le_rfl (netConsumption u.1 u.2 g)
    linarith [sq_nonneg (u.1 0 - 2), hu.2.1]
  refine ⟨by rw [heval_low 0 (Or.inl rfl)]; norm_num,
    by rw [heval_low 1 (Or.inr rfl)]; norm_num, ?_⟩
  let uStar : (Fin 1 → ℝ) × ℝ := (fun _ ↦ 4, 1)
  have huStar : uStar ∈ nslActionSet dBar₁ 1 1 := by
    rw [mem_nslActionSet_iff, mem_consumptionSet_iff]
    exact ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hz_nonpos : netConsumption uStar.1 uStar.2 10 ≤ 0 := by
    rw [netConsumption_def, totalConsumption_def, Fin.sum_univ_one]; norm_num [uStar]
  have hval : stageCooptObjective U₁ 6 2 1 1 4 uStar.1 uStar.2 10 = 38 := by
    rw [stageCooptObjective_def, prosumerSurplus_def, totalUtility_def, Fin.sum_univ_one,
      nemPayment_of_nonpos 6 2 0 hz_nonpos, netConsumption_def, totalConsumption_def,
      Fin.sum_univ_one, hsoc1]
    dsimp [U₁, uStar]; rw [hquad 4 ⟨by norm_num, by norm_num⟩]; norm_num
  rw [optStageValue_eq_of_maximizer hU_cont 6 2 1 1 4 10 huStar, hval]
  intro u hu
  have hdec := stageCooptObjective_lagrangian_decomp U₁ 6 2 1 1 4 2 u.1 u.2 10
  rw [Fin.sum_univ_one, hsoc1] at hdec
  have hUx : U₁ 0 (u.1 0) = 10 * u.1 0 - (u.1 0) ^ 2 :=
    hquad (u.1 0) ((mem_consumptionSet_iff.mp hu.1) 0)
  have hnem := lam_mul_le_nemPayment le_rfl (by norm_num : (2 : ℝ) ≤ 6) (netConsumption u.1 u.2 10)
  linarith [sq_nonneg (u.1 0 - 4), hu.2.2]

/-- Counterexample to unconditional generation monotonicity when $\kappa_0$ is negatively
correlated: on a two-stage ($T = 2$, $K = 1$) quadratic-utility system satisfying sandwiched
salvage value ($\pi^- / \tau = 2 < 4 = \gamma < 6 = \rho \pi^+$) and strict non-binding SoC limits
($T \underline{e} / \rho = 2 < 5 = s_0 < 8 = B - T \tau \overline{e}$), increasing $g_0$ from $0$
to $1$ strictly decreases both `bellmanValue` and `socConstrainedBellmanValue` ($18 < 44$). -/
theorem errata_prop_MVoS_negCorr_discrepancy :
    let U : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ ↦ quadUtility 10 2
    let dBar : Fin 1 → ℝ := fun _ ↦ 5
    let piPlus : Fin 2 → ℝ := fun _ ↦ 6
    let piMinus : Fin 2 → ℝ := fun _ ↦ 2
    let κ : Fin 2 → Kernel ℝ ℝ := fun _ ↦ negCorrKernel
    (∀ t, IsMarkovKernel (κ t)) ∧ HasLinearFirstMoment κ ∧
      (∀ t, piMinus t / 1 ≤ 4 ∧ (4 : ℝ) ≤ 1 * piPlus t) ∧
      ((2 : ℝ) * 1 / 1 < 5 ∧ (5 : ℝ) < 10 - 2 * 1 * 1) ∧
      bellmanValue U dBar piPlus piMinus 1 1 4 1 1 5 κ 0 5 1 <
        bellmanValue U dBar piPlus piMinus 1 1 4 1 1 5 κ 0 5 0 ∧
      socConstrainedBellmanValue U dBar piPlus piMinus 1 1 4 10 1 1 5 κ 0 5 1 <
        socConstrainedBellmanValue U dBar piPlus piMinus 1 1 4 10 1 1 5 κ 0 5 0 := by
  intro U dBar piPlus piMinus κ
  have hMom : HasLinearFirstMoment κ := hasLinearFirstMoment_deterministic (fun _ ↦ negCorrGenMap)
    (fun _ ↦ measurable_negCorrGenMap) fun _ ↦
      ⟨10, 0, by norm_num, le_rfl, fun g ↦ by dsimp [negCorrGenMap]; split_ifs <;> norm_num⟩
  have hU_cont : ∀ t k, ContinuousOn (U t k) (Set.Icc 0 (dBar k)) := fun _ _ x hx ↦
    (hasDerivAt_quadUtility (by norm_num) (by norm_num) hx).continuousAt.continuousWithinAt
  have hdBar : ∀ k, 0 ≤ dBar k := fun _ ↦ by norm_num [dBar]
  rcases quad_bench_optStageValue_eval with ⟨hv0, hv1, hv10⟩
  have hV1 : ∀ g₁ : ℝ, bellmanValue U dBar piPlus piMinus 1 1 4 1 1 5 κ 1 5 g₁ =
      optStageValue (fun _ ↦ quadUtility 10 2) dBar 6 2 1 1 4 1 1 g₁ := fun g₁ ↦ by
    change bellmanValue U dBar piPlus piMinus 1 1 4 1 1 5 κ (1 : Fin 2).castSucc 5 g₁ = _
    rw [bellmanValue_castSucc_eq_optStageValue_add_integral hMom hdBar (by norm_num) (by norm_num)
      hU_cont 1 5 g₁]
    have hfun : (fun g' ↦ bellmanValue U dBar piPlus piMinus 1 1 4 1 1 5 κ (1 : Fin 2).succ 5 g') =
        fun _ ↦ 0 := funext fun g' ↦ by
      change bellmanValue U dBar piPlus piMinus 1 1 4 1 1 5 κ (Fin.last 2) 5 g' = 0
      rw [bellmanValue_last, terminalSalvage_def]; norm_num
    rw [hfun]; simp [U, piPlus, piMinus]
  have hV0_eval : ∀ g₀ : ℝ, bellmanValue U dBar piPlus piMinus 1 1 4 1 1 5 κ 0 5 g₀ =
      optStageValue (fun _ ↦ quadUtility 10 2) dBar 6 2 1 1 4 1 1 g₀ +
        optStageValue (fun _ ↦ quadUtility 10 2) dBar 6 2 1 1 4 1 1 (negCorrGenMap g₀) := by
    intro g₀
    change bellmanValue U dBar piPlus piMinus 1 1 4 1 1 5 κ (0 : Fin 2).castSucc 5 g₀ = _
    rw [bellmanValue_castSucc_eq_optStageValue_add_integral hMom hdBar (by norm_num) (by norm_num)
      hU_cont 0 5 g₀]
    congr 1; dsimp [κ, negCorrKernel]
    rw [Kernel.integral_deterministic measurable_negCorrGenMap]; exact hV1 _
  have hm0 : negCorrGenMap 0 = 10 := by simp [negCorrGenMap]
  have hm1 : negCorrGenMap 1 = 0 := by simp [negCorrGenMap]
  have hbell_lt : bellmanValue U dBar piPlus piMinus 1 1 4 1 1 5 κ 0 5 1 <
      bellmanValue U dBar piPlus piMinus 1 1 4 1 1 5 κ 0 5 0 := by
    rw [hV0_eval 1, hV0_eval 0, hm1, hm0, hv1, hv0, hv10]; norm_num
  have hsoc_eq : ∀ g₀ : ℝ,
      socConstrainedBellmanValue U dBar piPlus piMinus 1 1 4 10 1 1 5 κ 0 5 g₀ =
        bellmanValue U dBar piPlus piMinus 1 1 4 1 1 5 κ 0 5 g₀ := fun g₀ ↦
    socConstrainedBellmanValue_eq_bellmanValue_of_nsl U dBar piPlus piMinus 4 10 5 κ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num) g₀
  exact ⟨fun _ ↦ inferInstance, hMom, fun _ ↦ ⟨by norm_num [piMinus], by norm_num [piPlus]⟩,
    ⟨by norm_num, by norm_num⟩, hbell_lt, by rwa [hsoc_eq 1, hsoc_eq 0]⟩

end Papers.arxiv_2208_09781

end
