module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhang, Philip A. Tominac, Victor M.
   Zavala, "Pricing and Remunerating Electricity Storage Flexibility Using Virtual Links",
   arXiv:2204.07281 (v1), https://arxiv.org/abs/2204.07281. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ESR Operation Model and Base Space-Time Electricity Market

Formalization of Section 2 (`sec:storage_model`) and Sections 3.1--3.2 (`sec:markets`) of
Weiqi Zhang, Philip A. Tominac, and Victor M. Zavala, *Pricing and Remunerating Electricity
Storage Flexibility Using Virtual Links* (`arXiv:2204.07281v1`).

## Main declarations

- `Papers.arxiv_2204_07281.ESRParams`: physical parameters of an electricity storage resource
  (charging/discharging efficiencies, SOC bounds, initial SOC, and power capacity).
- `Papers.arxiv_2204_07281.ESRParams.roundTripEff`,
  `Papers.arxiv_2204_07281.ESRParams.deltaSUb`,
  `Papers.arxiv_2204_07281.ESRParams.deltaSLb`: aggregated round-trip efficiency $\eta_b$ and
  net-SOC capacity bounds $\Delta\bar{s}_b, \Delta\underline{s}_{b,t}$.
- `Papers.arxiv_2204_07281.socTrajectory`, `Papers.arxiv_2204_07281.netSOCChange`:
  recursive state-of-charge trajectory `(2.1a)` and aggregated net SOC change `(2.2)`.
- `Papers.arxiv_2204_07281.IsFeasibleESRWithSOC`, `Papers.arxiv_2204_07281.IsFeasibleESR`:
  full ESR operational model `(2.1)` and SOC-eliminated ESR operational model `(2.3)`, together
  with their equivalence `exists_soc_isFeasibleESRWithSOC_iff`.
- `Papers.arxiv_2204_07281.DirectedEdge`, `Papers.arxiv_2204_07281.SpaceTimeMarket`:
  directed line decomposition $\mathcal{K} = \bigcup_{l \in \mathcal{L}} \{l^+, l^-\}$ and
  space-time electricity market data.
- `Papers.arxiv_2204_07281.BaseAllocation`,
  `Papers.arxiv_2204_07281.IsFeasibleBaseMarket`,
  `Papers.arxiv_2204_07281.baseMarketObj`, `Papers.arxiv_2204_07281.IsOptimalBaseMarket`:
  base electricity market clearing problem `(3.6)`--`(3.7)` and participant profit functions
  `(3.8)`.

## Source correspondence

- Equations `(2.1a)`--`(2.1e)` (`main_v4.tex:102-111`): `ESRParams`, `IsFeasibleESRWithSOC`.
- Equation `(2.2)` and `(2.3a)`--`(2.3c)` (`main_v4.tex:116-128`):
  `socTrajectory_eq_s0_add_netSOCChange`, `IsFeasibleESR`,
  `exists_soc_isFeasibleESRWithSOC_iff`.
- Equations `(3.4)`--`(3.8)` (`main_v4.tex:146-198`):
  `DirectedEdge`, `SpaceTimeMarket`, `BaseAllocation`,
  `IsFeasibleBaseMarket`, `IsOptimalBaseMarket`, `supplierProfit`, `consumerProfit`, `lineProfit`.

## Formalization Notes

- In `(3.4)`--`(3.5)` (`main_v4.tex:146-156`) vs `(3.6)`--`(3.7)` (`main_v4.tex:173-185`):
  the prose introduces individual directed-edge flow bounds
  $f_{k,t} \in [-\bar{f}_{k,t}, \bar{f}_{k,t}]$ and defines
  $\Delta\bar{\theta}_{l,t} := \min\{\bar{f}_{l,t}/B_l, \Delta\bar{\theta}'_{l,t}\}$,
  whereas the displayed optimization program `(3.6)`--`(3.7)` places capacity bounds
  $(d, p, \theta) \in \mathcal{C}$ only on $d, p, \theta$ and leaves individual directed-edge
  components $f_{l^+,t}, f_{l^-,t}$ unconstrained subject to
  $f_{l^+,t} - f_{l^-,t} = B_l(\theta_{\mathrm{snd}(l),t} - \theta_{\mathrm{rec}(l),t})$
  (unless $\alpha^f_{l^+,t} + \alpha^f_{l^-,t} \ge 0$ or $f_{k,t} \ge 0$). Additionally, `(3.8c)`
  writes $\phi^f_{k,t} := (\pi_{\mathrm{rec}(l),t} - \pi_{\mathrm{snd}(l),t} - \alpha^f_k) f_k$
  indexing nodes by $l$ rather than the directed edge $k$ and omitting $t$ on
  $\alpha^f_{k,t}, f_{k,t}$. We formalize `SpaceTimeMarket` faithfully matching the displayed
  constraints `(3.6)`--`(3.7)` and write `lineProfit` cleanly indexed by $(k, t)$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2204_07281

/-! ### Section 2: ESR Operation Model -/

/-- Physical parameters of an electricity storage resource (ESR) $b$, corresponding to
Section 2 (`main_v4.tex:93-100`). Note that division by $\eta^d_b$ in `(2.1a)` requires
$\eta^d_b > 0$ for physical well-posedness, recorded via `ESRParams.WellPosed`. -/
@[ext]
structure ESRParams where
  /-- Charging efficiency $\eta^c_b$. -/
  etaC : ℝ
  /-- Discharging efficiency $\eta^d_b$. -/
  etaD : ℝ
  /-- Minimum state of charge $\underline{s}_b$. -/
  sMin : ℝ
  /-- Maximum state of charge $\bar{s}_b$. -/
  sMax : ℝ
  /-- Initial state of charge $s_{b,0}$ at time $0$. -/
  s0 : ℝ
  /-- Power capacity $\bar{p}_b$ for charging and discharging. -/
  pMax : ℝ

/-- Physical parameter domain constraints from Section 2 (`main_v4.tex:93-100`), together with
positivity of $\eta^d_b$ so that $\frac{1}{\eta^d_b}$ in `(2.1a)` is non-degenerate. -/
structure ESRParams.WellPosed (P : ESRParams) : Prop where
  /-- Charging efficiency is non-negative: $0 \le \eta^c_b$. -/
  etaC_nonneg : 0 ≤ P.etaC
  /-- Charging efficiency is at most $1$: $\eta^c_b \le 1$. -/
  etaC_le_one : P.etaC ≤ 1
  /-- Discharging efficiency is strictly positive: $0 < \eta^d_b$. -/
  etaD_pos : 0 < P.etaD
  /-- Discharging efficiency is at most $1$: $\eta^d_b \le 1$. -/
  etaD_le_one : P.etaD ≤ 1
  /-- Minimum state of charge is non-negative: $0 \le \underline{s}_b$. -/
  sMin_nonneg : 0 ≤ P.sMin
  /-- Initial state of charge is at least $\underline{s}_b$. -/
  sMin_le_s0 : P.sMin ≤ P.s0
  /-- Initial state of charge is at most $\bar{s}_b$. -/
  s0_le_sMax : P.s0 ≤ P.sMax
  /-- Power capacity is non-negative: $0 \le \bar{p}_b$. -/
  pMax_nonneg : 0 ≤ P.pMax

namespace ESRParams

/-- Aggregated (round-trip) efficiency $\eta_b := \eta^c_b \cdot \eta^d_b$ (`main_v4.tex:344`). -/
@[expose] def roundTripEff (P : ESRParams) : ℝ :=
  P.etaC * P.etaD

theorem roundTripEff_def (P : ESRParams) : P.roundTripEff = P.etaC * P.etaD :=
  rfl

@[simp]
theorem roundTripEff_apply (P : ESRParams) : P.roundTripEff = P.etaC * P.etaD :=
  rfl

/-- Net-charge efficiency ratio $\frac{\eta^c_b}{\eta^d_b}$ used in the robust SOC bound
`(3.14)`. -/
@[expose] noncomputable def netChargeEff (P : ESRParams) : ℝ :=
  P.etaC / P.etaD

theorem netChargeEff_def (P : ESRParams) : P.netChargeEff = P.etaC / P.etaD :=
  rfl

/-- Upper net-SOC capacity $\Delta\bar{s}_b := \bar{s}_b - s_{b,0}$ (`main_v4.tex:128`). -/
@[expose] def deltaSUb (P : ESRParams) : ℝ :=
  P.sMax - P.s0

theorem deltaSUb_def (P : ESRParams) : P.deltaSUb = P.sMax - P.s0 :=
  rfl

/-- Lower net-SOC bound $\Delta\underline{s}_{b,t}$ over horizon $\{0, \dots, T-1\}$ (representing
$\mathcal{T} = \{1, \dots, T\}$): equal to $\underline{s}_b - s_{b,0}$ for $t + 1 < T$ and $0$ at
the terminal step $t + 1 = T$ (`main_v4.tex:128`). -/
@[expose] def deltaSLb (P : ESRParams) {T : ℕ} (t : Fin T) : ℝ :=
  if t.1 + 1 = T then 0 else P.sMin - P.s0

theorem deltaSLb_def (P : ESRParams) {T : ℕ} (t : Fin T) :
    P.deltaSLb t = if t.1 + 1 = T then 0 else P.sMin - P.s0 :=
  rfl

@[simp]
theorem deltaSLb_last (P : ESRParams) {T : ℕ} (t : Fin T) (ht : t.1 + 1 = T) :
    P.deltaSLb t = 0 := by
  simp [deltaSLb_def P t, ht]

@[simp]
theorem deltaSLb_of_lt (P : ESRParams) {T : ℕ} (t : Fin T) (ht : t.1 + 1 < T) :
    P.deltaSLb t = P.sMin - P.s0 := by
  simp [deltaSLb_def P t, Nat.ne_of_lt ht]

theorem WellPosed.etaD_nonneg {P : ESRParams} (hP : P.WellPosed) : 0 ≤ P.etaD :=
  hP.etaD_pos.le

theorem WellPosed.etaD_ne_zero {P : ESRParams} (hP : P.WellPosed) : P.etaD ≠ 0 :=
  hP.etaD_pos.ne'

theorem WellPosed.roundTripEff_nonneg {P : ESRParams} (hP : P.WellPosed) :
    0 ≤ P.roundTripEff :=
  mul_nonneg hP.etaC_nonneg hP.etaD_nonneg

theorem WellPosed.roundTripEff_le_one {P : ESRParams} (hP : P.WellPosed) :
    P.roundTripEff ≤ 1 := by
  rw [roundTripEff_def]
  nlinarith [hP.etaC_nonneg, hP.etaC_le_one, hP.etaD_pos, hP.etaD_le_one]

theorem WellPosed.etaC_le_inv_etaD {P : ESRParams} (hP : P.WellPosed) :
    P.etaC ≤ 1 / P.etaD := by
  have h1 : 1 ≤ 1 / P.etaD := (one_le_div hP.etaD_pos).mpr hP.etaD_le_one
  exact hP.etaC_le_one.trans h1

theorem WellPosed.deltaSUb_nonneg {P : ESRParams} (hP : P.WellPosed) :
    0 ≤ P.deltaSUb :=
  sub_nonneg.mpr hP.s0_le_sMax

theorem WellPosed.deltaSLb_nonpos {P : ESRParams} (hP : P.WellPosed) {T : ℕ} (t : Fin T) :
    P.deltaSLb t ≤ 0 := by
  rw [deltaSLb_def]
  split_ifs
  · exact le_rfl
  · exact sub_nonpos.mpr hP.sMin_le_s0

end ESRParams

/-- Cumulative prefix set $\{t' \in \mathrm{Fin}\,T \mid t' \le t\}$ representing
$\{1, \dots, t\}$. -/
@[expose] def prefixTimes {T : ℕ} (t : Fin T) : Finset (Fin T) :=
  Finset.univ.filter (· ≤ t)

@[simp]
theorem mem_prefixTimes_iff {T : ℕ} {t t' : Fin T} :
    t' ∈ prefixTimes t ↔ t' ≤ t := by
  simp [prefixTimes]

@[simp]
theorem prefixTimes_last {T : ℕ} (t : Fin T) (ht : t.1 + 1 = T) :
    prefixTimes t = Finset.univ := by
  ext t'
  simp only [mem_prefixTimes_iff, Finset.mem_univ, iff_true]
  exact Fin.le_def.mpr (by omega)

/-- Aggregated net state-of-charge change up to time $t$ (`main_v4.tex:117`):
$\eta^c_b \sum_{t' \le t} p^c_{b,t'} - \frac{1}{\eta^d_b} \sum_{t' \le t} p^d_{b,t'}$. -/
@[expose] noncomputable def netSOCChange (P : ESRParams) {T : ℕ}
    (pC pD : Fin T → ℝ) (t : Fin T) : ℝ :=
  P.etaC * (∑ t' ∈ prefixTimes t, pC t') - (1 / P.etaD) * (∑ t' ∈ prefixTimes t, pD t')

theorem netSOCChange_def (P : ESRParams) {T : ℕ} (pC pD : Fin T → ℝ) (t : Fin T) :
    netSOCChange P pC pD t =
      P.etaC * (∑ t' ∈ prefixTimes t, pC t') - (1 / P.etaD) * (∑ t' ∈ prefixTimes t, pD t') :=
  rfl

/-- State-of-charge trajectory $s_k$ for $k \in \{0, \dots, T\}$ generated by `(2.1a)` starting at
$s_0 = P.s0$: $s_{k+1} = s_k + \eta^c_b p^c_k - \frac{1}{\eta^d_b} p^d_k$. -/
@[expose] noncomputable def socTrajectory (P : ESRParams) {T : ℕ} (pC pD : Fin T → ℝ) :
    Fin (T + 1) → ℝ :=
  Fin.induction P.s0 (fun t sPrev ↦ sPrev + P.etaC * pC t - (1 / P.etaD) * pD t)

@[simp]
theorem socTrajectory_zero (P : ESRParams) {T : ℕ} (pC pD : Fin T → ℝ) :
    socTrajectory P pC pD 0 = P.s0 :=
  Fin.induction_zero (motive := fun _ ↦ ℝ) P.s0
    (fun t sPrev ↦ sPrev + P.etaC * pC t - (1 / P.etaD) * pD t)

@[simp]
theorem socTrajectory_castSucc_succ (P : ESRParams) {T : ℕ} (pC pD : Fin T → ℝ) (t : Fin T) :
    socTrajectory P pC pD t.succ =
      socTrajectory P pC pD t.castSucc + P.etaC * pC t - (1 / P.etaD) * pD t :=
  Fin.induction_succ (motive := fun _ ↦ ℝ) P.s0
    (fun t sPrev ↦ sPrev + P.etaC * pC t - (1 / P.etaD) * pD t) t

/-- Full ESR operational model `(2.1a)`--`(2.1e)` (`main_v4.tex:102-111`) with explicit
state-of-charge trajectory $s : \mathrm{Fin}(T + 1) \to \mathbb{R}$. -/
structure IsFeasibleESRWithSOC (P : ESRParams) {T : ℕ}
    (s : Fin (T + 1) → ℝ) (pC pD : Fin T → ℝ) : Prop where
  /-- Initial state matches $s_{b,0}$. -/
  init_eq : s 0 = P.s0
  /-- State-of-charge balance `(2.1a)` for every $t \in \mathcal{T}$. -/
  balance : ∀ t : Fin T, s t.succ = s t.castSucc + P.etaC * pC t - (1 / P.etaD) * pD t
  /-- Minimum SOC bound `(2.1b)` for every $t \in \mathcal{T}$. -/
  soc_lower : ∀ t : Fin T, P.sMin ≤ s t.succ
  /-- Maximum SOC bound `(2.1b)` for every $t \in \mathcal{T}$. -/
  soc_upper : ∀ t : Fin T, s t.succ ≤ P.sMax
  /-- Power capacity `(2.1c)` for every $t \in \mathcal{T}$. -/
  power_cap : ∀ t : Fin T, pC t + pD t ≤ P.pMax
  /-- Charging power non-negativity `(2.1d)`. -/
  pC_nonneg : ∀ t : Fin T, 0 ≤ pC t
  /-- Discharging power non-negativity `(2.1d)`. -/
  pD_nonneg : ∀ t : Fin T, 0 ≤ pD t
  /-- Charging/discharging complementarity `(2.1d)`: $p^c_{b,t} \cdot p^d_{b,t} = 0$. -/
  compl : ∀ t : Fin T, pC t * pD t = 0
  /-- Terminal SOC requirement `(2.1e)`: $s_{b,T} \ge s_{b,0}$ (active when $T > 0$, and trivial
  at $s_0 = s_0$ when $T = 0$). -/
  terminal : s (Fin.last T) ≥ s 0

/-- SOC-eliminated ESR operational model `(2.3a)`--`(2.3c)` (`main_v4.tex:120-128`). -/
structure IsFeasibleESR (P : ESRParams) {T : ℕ} (pC pD : Fin T → ℝ) : Prop where
  /-- Lower cumulative energy bound `(2.3a)` including terminal restoration at $t = T$. -/
  energy_lower : ∀ t : Fin T, P.deltaSLb t ≤ netSOCChange P pC pD t
  /-- Upper cumulative energy bound `(2.3a)`. -/
  energy_upper : ∀ t : Fin T, netSOCChange P pC pD t ≤ P.deltaSUb
  /-- Power capacity `(2.3b)`. -/
  power_cap : ∀ t : Fin T, pC t + pD t ≤ P.pMax
  /-- Charging non-negativity `(2.3c)`. -/
  pC_nonneg : ∀ t : Fin T, 0 ≤ pC t
  /-- Discharging non-negativity `(2.3c)`. -/
  pD_nonneg : ∀ t : Fin T, 0 ≤ pD t
  /-- Charging/discharging complementarity `(2.3c)`. -/
  compl : ∀ t : Fin T, pC t * pD t = 0

private lemma prefixTimes_Zero {T : ℕ} (hT : 0 < T) :
    prefixTimes (⟨0, hT⟩ : Fin T) = {⟨0, hT⟩} := by
  ext t'
  simp only [mem_prefixTimes_iff, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
  omega

private lemma sum_prefixTimes_succ {T : ℕ} (f : Fin T → ℝ) {k : ℕ} (hk : k + 1 < T) :
    (∑ t' ∈ prefixTimes ⟨k + 1, hk⟩, f t') =
      (∑ t' ∈ prefixTimes ⟨k, Nat.lt_of_succ_lt hk⟩, f t') + f ⟨k + 1, hk⟩ := by
  have hsub : prefixTimes (⟨k + 1, hk⟩ : Fin T) =
      insert ⟨k + 1, hk⟩ (prefixTimes ⟨k, Nat.lt_of_succ_lt hk⟩) := by
    ext t'
    simp only [mem_prefixTimes_iff, Finset.mem_insert, Fin.ext_iff, Fin.le_def]
    omega
  have hnotmem : (⟨k + 1, hk⟩ : Fin T) ∉ prefixTimes ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    simp [mem_prefixTimes_iff, Fin.le_def]
  rw [hsub, Finset.sum_insert hnotmem, add_comm]

/-- Aggregation identity `(2.2)` (`main_v4.tex:117`): the recursive state-of-charge trajectory
satisfies
$s_{b,t} = s_{b,0} + \eta^c_b \sum_{t' \le t} p^c_{b,t'} -
\frac{1}{\eta^d_b} \sum_{t' \le t} p^d_{b,t'}$. -/
theorem socTrajectory_eq_s0_add_netSOCChange (P : ESRParams) {T : ℕ}
    (pC pD : Fin T → ℝ) (t : Fin T) :
    socTrajectory P pC pD t.succ = P.s0 + netSOCChange P pC pD t := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero =>
    have hstep := socTrajectory_castSucc_succ P pC pD ⟨0, hk⟩
    have h0 : (⟨0, hk⟩ : Fin T).castSucc = 0 := rfl
    rw [h0, socTrajectory_zero] at hstep
    rw [hstep, netSOCChange_def, prefixTimes_Zero hk, Finset.sum_singleton, Finset.sum_singleton]
    ring
  | succ m ih =>
    have hm : m < T := Nat.lt_of_succ_lt hk
    have hstep := socTrajectory_castSucc_succ P pC pD ⟨m + 1, hk⟩
    have hcast : (⟨m + 1, hk⟩ : Fin T).castSucc = (⟨m, hm⟩ : Fin T).succ := rfl
    rw [hcast, ih hm] at hstep
    rw [hstep, netSOCChange_def, netSOCChange_def, sum_prefixTimes_succ pC hk,
      sum_prefixTimes_succ pD hk]
    ring

/-- Uniqueness of the SOC trajectory determined by `(2.1a)` and `s 0 = P.s0`. -/
theorem eq_socTrajectory_of_balance {P : ESRParams} {T : ℕ}
    {s : Fin (T + 1) → ℝ} {pC pD : Fin T → ℝ}
    (h0 : s 0 = P.s0)
    (hbal : ∀ t : Fin T, s t.succ = s t.castSucc + P.etaC * pC t - (1 / P.etaD) * pD t) :
    s = socTrajectory P pC pD := by
  ext ⟨k, hk⟩
  induction k with
  | zero =>
    change s 0 = socTrajectory P pC pD 0
    rw [h0, socTrajectory_zero]
  | succ m ih =>
    have hm : m < T := Nat.lt_succ_iff.mp hk
    have hsucc : (⟨m + 1, hk⟩ : Fin (T + 1)) = (⟨m, hm⟩ : Fin T).succ := rfl
    rw [hsucc, hbal ⟨m, hm⟩, socTrajectory_castSucc_succ]
    have hcast : (⟨m, hm⟩ : Fin T).castSucc = ⟨m, Nat.lt_succ_of_lt hm⟩ := rfl
    rw [hcast, ih (Nat.lt_succ_of_lt hm)]

/-- Equivalence between the full ESR model `(2.1)` with SOC variables and the SOC-eliminated ESR
model `(2.3)` (`main_v4.tex:119-128`), assuming $\underline{s}_b \le s_{b,0}$ (which holds for
every well-posed ESR parameter set so that terminal $s_{b,T} \ge s_{b,0}$ implies
$s_{b,T} \ge \underline{s}_b$). -/
theorem exists_soc_isFeasibleESRWithSOC_iff {P : ESRParams} (hsMin : P.sMin ≤ P.s0)
    {T : ℕ} (pC pD : Fin T → ℝ) :
    (∃ s : Fin (T + 1) → ℝ, IsFeasibleESRWithSOC P s pC pD) ↔ IsFeasibleESR P pC pD := by
  constructor
  · rintro ⟨s, hs⟩
    have hsEq : s = socTrajectory P pC pD := eq_socTrajectory_of_balance hs.init_eq hs.balance
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, hs.power_cap, hs.pC_nonneg, hs.pD_nonneg, hs.compl⟩
    · rw [ESRParams.deltaSLb_def]
      split_ifs with ht
      · have hlast : t.succ = Fin.last T := Fin.ext (by simp [Fin.succ, ht])
        have hterm := hs.terminal
        rw [hs.init_eq, ← hlast, hsEq, socTrajectory_eq_s0_add_netSOCChange] at hterm
        linarith
      · have hlow := hs.soc_lower t
        rw [hsEq, socTrajectory_eq_s0_add_netSOCChange] at hlow
        linarith
    · have hup := hs.soc_upper t
      rw [hsEq, socTrajectory_eq_s0_add_netSOCChange] at hup
      rw [ESRParams.deltaSUb_def]
      linarith
  · intro h
    refine ⟨socTrajectory P pC pD, socTrajectory_zero P pC pD,
      socTrajectory_castSucc_succ P pC pD, fun t ↦ ?_, fun t ↦ ?_, h.power_cap,
      h.pC_nonneg, h.pD_nonneg, h.compl, ?_⟩
    · rw [socTrajectory_eq_s0_add_netSOCChange]
      have hlow := h.energy_lower t
      rw [ESRParams.deltaSLb_def] at hlow
      split_ifs at hlow
      · linarith
      · linarith
    · rw [socTrajectory_eq_s0_add_netSOCChange]
      have hup := h.energy_upper t
      rw [ESRParams.deltaSUb_def] at hup
      linarith
    · cases T with
      | zero => exact le_rfl
      | succ m =>
        have hlast : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := rfl
        rw [socTrajectory_zero, hlast, socTrajectory_eq_s0_add_netSOCChange]
        have hlow := h.energy_lower (Fin.last m)
        have hlt : (Fin.last m).1 + 1 = m + 1 := rfl
        rw [ESRParams.deltaSLb_last P (Fin.last m) hlt] at hlow
        linarith

/-! ### Sections 3.1--3.2: Space-Time Network and Base Electricity Market -/

/-- Decomposition of undirected transmission lines $l \in \mathcal{L}$ into forward and reverse
directed edges $\mathcal{K} := \bigcup_{l \in \mathcal{L}} \{l^+, l^-\}$ (`main_v4.tex:146`). -/
inductive DirectedEdge (L : Type*) : Type _
  | pos (l : L) : DirectedEdge L
  | neg (l : L) : DirectedEdge L
  deriving DecidableEq

instance instFintypeDirectedEdge {L : Type*} [Fintype L] : Fintype (DirectedEdge L) :=
  Fintype.ofEquiv (L ⊕ L)
    { toFun := Sum.elim DirectedEdge.pos DirectedEdge.neg
      invFun := fun k ↦ match k with | .pos l => .inl l | .neg l => .inr l
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun k ↦ by cases k <;> rfl }

/-- Space-time electricity market network and bidding parameters over time horizon
$\mathcal{T} = \mathrm{Fin}\,T$ (`main_v4.tex:137-186`). -/
structure SpaceTimeMarket (N L S D : Type*) (T : ℕ) where
  /-- Node $n(i) \in \mathcal{N}$ where supplier $i \in \mathcal{S}$ is connected. -/
  supNode : S → N
  /-- Node $n(j) \in \mathcal{D}$ where consumer $j \in \mathcal{D}$ is connected. -/
  conNode : D → N
  /-- Sending node $\mathrm{snd}(l) \in \mathcal{N}$ of transmission line $l \in \mathcal{L}$. -/
  lineSnd : L → N
  /-- Receiving node $\mathrm{rec}(l) \in \mathcal{N}$ of transmission line $l \in \mathcal{L}$. -/
  lineRec : L → N
  /-- Supplier bid price $\alpha^p_{i,t}$. -/
  alphaP : S → Fin T → ℝ
  /-- Supplier offered capacity $\bar{p}_{i,t}$. -/
  pBar : S → Fin T → ℝ
  /-- Consumer bid price $\alpha^d_{j,t}$. -/
  alphaD : D → Fin T → ℝ
  /-- Consumer maximum requested load $\bar{d}_{j,t}$. -/
  dBar : D → Fin T → ℝ
  /-- Directed-line transmission bid price $\alpha^f_{k,t}$. -/
  alphaF : DirectedEdge L → Fin T → ℝ
  /-- Line susceptance $B_l$. -/
  susceptance : L → ℝ
  /-- Phase-angle difference limit $\Delta\bar{\theta}_{k,t}$ for each directed edge
  $k \in \mathcal{K}$. -/
  deltaThetaBar : DirectedEdge L → Fin T → ℝ

namespace SpaceTimeMarket

variable {N L S D : Type*} {T : ℕ}

/-- Sending node $\mathrm{snd}(k)$ of a directed edge $k \in \mathcal{K}$ (`main_v4.tex:146`):
$\mathrm{snd}(l^+) = \mathrm{snd}(l)$ and $\mathrm{snd}(l^-) = \mathrm{rec}(l)$. -/
@[expose] def edgeSnd (M : SpaceTimeMarket N L S D T) : DirectedEdge L → N
  | .pos l => M.lineSnd l
  | .neg l => M.lineRec l

/-- Receiving node $\mathrm{rec}(k)$ of a directed edge $k \in \mathcal{K}$ (`main_v4.tex:146`):
$\mathrm{rec}(l^+) = \mathrm{rec}(l)$ and $\mathrm{rec}(l^-) = \mathrm{snd}(l)$. -/
@[expose] def edgeRec (M : SpaceTimeMarket N L S D T) : DirectedEdge L → N
  | .pos l => M.lineRec l
  | .neg l => M.lineSnd l

@[simp]
theorem edgeSnd_pos (M : SpaceTimeMarket N L S D T) (l : L) :
    M.edgeSnd (.pos l) = M.lineSnd l := rfl

@[simp]
theorem edgeSnd_neg (M : SpaceTimeMarket N L S D T) (l : L) :
    M.edgeSnd (.neg l) = M.lineRec l := rfl

@[simp]
theorem edgeRec_pos (M : SpaceTimeMarket N L S D T) (l : L) :
    M.edgeRec (.pos l) = M.lineRec l := rfl

@[simp]
theorem edgeRec_neg (M : SpaceTimeMarket N L S D T) (l : L) :
    M.edgeRec (.neg l) = M.lineSnd l := rfl

/-- Capacity set $\mathcal{C}_d$ (`(3.7a)`, `main_v4.tex:182`). -/
@[expose] def InConsumerCap (M : SpaceTimeMarket N L S D T) (d : D → Fin T → ℝ) : Prop :=
  ∀ j t, 0 ≤ d j t ∧ d j t ≤ M.dBar j t

/-- Capacity set $\mathcal{C}_p$ (`(3.7b)`, `main_v4.tex:183`). -/
@[expose] def InSupplierCap (M : SpaceTimeMarket N L S D T) (p : S → Fin T → ℝ) : Prop :=
  ∀ i t, 0 ≤ p i t ∧ p i t ≤ M.pBar i t

/-- Capacity set $\mathcal{C}_\theta$ (`(3.7c)`, `main_v4.tex:184`). -/
@[expose] def InAngleCap (M : SpaceTimeMarket N L S D T) (theta : N → Fin T → ℝ) : Prop :=
  ∀ k t, -M.deltaThetaBar k t ≤ theta (M.edgeRec k) t - theta (M.edgeSnd k) t ∧
    theta (M.edgeRec k) t - theta (M.edgeSnd k) t ≤ M.deltaThetaBar k t

/-- Combined grid capacity constraint $(d, p, \theta) \in \mathcal{C}$ (`(3.6d)` / `(3.7)`). -/
@[expose] def InGridCap (M : SpaceTimeMarket N L S D T)
    (d : D → Fin T → ℝ) (p : S → Fin T → ℝ) (theta : N → Fin T → ℝ) : Prop :=
  M.InConsumerCap d ∧ M.InSupplierCap p ∧ M.InAngleCap theta

@[simp]
theorem inGridCap_iff (M : SpaceTimeMarket N L S D T)
    (d : D → Fin T → ℝ) (p : S → Fin T → ℝ) (theta : N → Fin T → ℝ) :
    M.InGridCap d p theta ↔
      M.InConsumerCap d ∧ M.InSupplierCap p ∧ M.InAngleCap theta := by rfl

/-- DC power flow constraint `(3.4)` / `(3.6c)`:
$f_{l^+,t} - f_{l^-,t} = B_l (\theta_{\mathrm{snd}(l),t} - \theta_{\mathrm{rec}(l),t})$. -/
@[expose] def SatisfiesDCFlow (M : SpaceTimeMarket N L S D T)
    (f : DirectedEdge L → Fin T → ℝ) (theta : N → Fin T → ℝ) : Prop :=
  ∀ l t, f (.pos l) t - f (.neg l) t =
    M.susceptance l * (theta (M.lineSnd l) t - theta (M.lineRec l) t)

/-- Set of suppliers $\mathcal{S}_n$ connected to node $n$ (`main_v4.tex:140`). -/
@[expose] def suppliersAt [Fintype S] [DecidableEq N] (M : SpaceTimeMarket N L S D T) (n : N) :
    Finset S :=
  Finset.univ.filter (fun i ↦ M.supNode i = n)

/-- Set of consumers $\mathcal{D}_n$ connected to node $n$ (`main_v4.tex:143`). -/
@[expose] def consumersAt [Fintype D] [DecidableEq N] (M : SpaceTimeMarket N L S D T) (n : N) :
    Finset D :=
  Finset.univ.filter (fun j ↦ M.conNode j = n)

/-- Set of receiving directed edges $\mathcal{K}^{\mathrm{rec}}_n$ at node $n$
(`main_v4.tex:146`). -/
@[expose] def edgesRecAt [Fintype L] [DecidableEq N] (M : SpaceTimeMarket N L S D T) (n : N) :
    Finset (DirectedEdge L) :=
  Finset.univ.filter (fun k ↦ M.edgeRec k = n)

/-- Set of sending directed edges $\mathcal{K}^{\mathrm{snd}}_n$ at node $n$
(`main_v4.tex:146`). -/
@[expose] def edgesSndAt [Fintype L] [DecidableEq N] (M : SpaceTimeMarket N L S D T) (n : N) :
    Finset (DirectedEdge L) :=
  Finset.univ.filter (fun k ↦ M.edgeSnd k = n)

@[simp]
theorem mem_suppliersAt_iff [Fintype S] [DecidableEq N] (M : SpaceTimeMarket N L S D T)
    (n : N) (i : S) : i ∈ M.suppliersAt n ↔ M.supNode i = n := by
  change i ∈ Finset.univ.filter (fun i ↦ M.supNode i = n) ↔ _; simp

@[simp]
theorem mem_consumersAt_iff [Fintype D] [DecidableEq N] (M : SpaceTimeMarket N L S D T)
    (n : N) (j : D) : j ∈ M.consumersAt n ↔ M.conNode j = n := by
  change j ∈ Finset.univ.filter (fun j ↦ M.conNode j = n) ↔ _; simp

@[simp]
theorem mem_edgesRecAt_iff [Fintype L] [DecidableEq N] (M : SpaceTimeMarket N L S D T)
    (n : N) (k : DirectedEdge L) : k ∈ M.edgesRecAt n ↔ M.edgeRec k = n := by
  change k ∈ Finset.univ.filter (fun k ↦ M.edgeRec k = n) ↔ _; simp

@[simp]
theorem mem_edgesSndAt_iff [Fintype L] [DecidableEq N] (M : SpaceTimeMarket N L S D T)
    (n : N) (k : DirectedEdge L) : k ∈ M.edgesSndAt n ↔ M.edgeSnd k = n := by
  change k ∈ Finset.univ.filter (fun k ↦ M.edgeSnd k = n) ↔ _; simp

end SpaceTimeMarket

/-- Primal allocation $(d, p, f, \theta)$ of the base space-time electricity market `(3.6)`. -/
@[ext]
structure BaseAllocation (N L S D : Type*) (T : ℕ) where
  /-- Cleared consumer loads $d_{j,t}$. -/
  d : D → Fin T → ℝ
  /-- Cleared supplier injections $p_{i,t}$. -/
  p : S → Fin T → ℝ
  /-- Cleared directed-line flows $f_{k,t}$. -/
  f : DirectedEdge L → Fin T → ℝ
  /-- Cleared nodal phase angles $\theta_{n,t}$. -/
  theta : N → Fin T → ℝ

/-- Negative social surplus (objective function `(3.6a)`, `main_v4.tex:173`) of the base market. -/
@[expose] def baseMarketObj {N L S D : Type*} [Fintype L] [Fintype S] [Fintype D] {T : ℕ}
    (M : SpaceTimeMarket N L S D T) (x : BaseAllocation N L S D T) : ℝ :=
  ∑ t : Fin T, ((∑ i : S, M.alphaP i t * x.p i t) +
    (∑ k : DirectedEdge L, M.alphaF k t * x.f k t) -
    (∑ j : D, M.alphaD j t * x.d j t))

theorem baseMarketObj_def {N L S D : Type*} [Fintype L] [Fintype S] [Fintype D] {T : ℕ}
    (M : SpaceTimeMarket N L S D T) (x : BaseAllocation N L S D T) :
    baseMarketObj M x = ∑ t : Fin T, ((∑ i : S, M.alphaP i t * x.p i t) +
      (∑ k : DirectedEdge L, M.alphaF k t * x.f k t) -
      (∑ j : D, M.alphaD j t * x.d j t)) :=
  rfl

/-- Feasibility of a base market allocation `(3.6b)`--`(3.6d)` (`main_v4.tex:174-177`). -/
structure IsFeasibleBaseMarket {N L S D : Type*} [Fintype L] [Fintype S] [Fintype D]
    [DecidableEq N] {T : ℕ} (M : SpaceTimeMarket N L S D T)
    (x : BaseAllocation N L S D T) : Prop where
  /-- Nodal power balance `(3.6b)` at each $(n, t) \in \mathcal{N} \times \mathcal{T}$. -/
  nodal_balance : ∀ n t,
    (∑ k ∈ M.edgesRecAt n, x.f k t) + (∑ i ∈ M.suppliersAt n, x.p i t) =
      (∑ k ∈ M.edgesSndAt n, x.f k t) + (∑ j ∈ M.consumersAt n, x.d j t)
  /-- DC power flow equation `(3.6c)`. -/
  dc_flow : M.SatisfiesDCFlow x.f x.theta
  /-- Grid capacity constraints `(3.6d)`. -/
  grid_cap : M.InGridCap x.d x.p x.theta

/-- Primal optimality for the base electricity market `(3.6)`. -/
@[expose] def IsOptimalBaseMarket {N L S D : Type*} [Fintype L] [Fintype S] [Fintype D]
    [DecidableEq N] {T : ℕ} (M : SpaceTimeMarket N L S D T)
    (x : BaseAllocation N L S D T) : Prop :=
  IsFeasibleBaseMarket M x ∧
    ∀ x', IsFeasibleBaseMarket M x' → baseMarketObj M x ≤ baseMarketObj M x'

/-- Supplier profit $\phi^p_{i,t} := (\pi_{n(i),t} - \alpha^p_{i,t}) p_{i,t}$ (`(3.8a)`). -/
@[expose] def supplierProfit {N L S D : Type*} {T : ℕ} (M : SpaceTimeMarket N L S D T)
    (pi : N → Fin T → ℝ) (p : S → Fin T → ℝ) (i : S) (t : Fin T) : ℝ :=
  (pi (M.supNode i) t - M.alphaP i t) * p i t

/-- Consumer profit (surplus) $\phi^d_{j,t} := (\alpha^d_{j,t} - \pi_{n(j),t}) d_{j,t}$
(`(3.8b)`). -/
@[expose] def consumerProfit {N L S D : Type*} {T : ℕ} (M : SpaceTimeMarket N L S D T)
    (pi : N → Fin T → ℝ) (d : D → Fin T → ℝ) (j : D) (t : Fin T) : ℝ :=
  (M.alphaD j t - pi (M.conNode j) t) * d j t

/-- Directed transmission line profit
$\phi^f_{k,t} := (\pi_{\mathrm{rec}(k),t} - \pi_{\mathrm{snd}(k),t} - \alpha^f_{k,t}) f_{k,t}$
(`(3.8c)`, `main_v4.tex:196`, resolving the index typo $l \mapsto k$ and restoring $t$). -/
@[expose] def lineProfit {N L S D : Type*} {T : ℕ} (M : SpaceTimeMarket N L S D T)
    (pi : N → Fin T → ℝ) (f : DirectedEdge L → Fin T → ℝ) (k : DirectedEdge L) (t : Fin T) :
    ℝ :=
  (pi (M.edgeRec k) t - pi (M.edgeSnd k) t - M.alphaF k t) * f k t

/-- Fiber-sum identity partitioning a global sum over a `Fintype` by node fibers. -/
theorem sum_fiber_eq {α N : Type*} [Fintype α] [Fintype N] [DecidableEq N]
    (nodeOf : α → N) (g : N → α → ℝ) :
    (∑ n : N, ∑ a ∈ Finset.univ.filter (fun a ↦ nodeOf a = n), g n a) =
      ∑ a : α, g (nodeOf a) a := by
  have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset N)) (g := nodeOf)
    (fun _ _ ↦ Finset.mem_univ _) (fun a ↦ g (nodeOf a) a)
  rw [← h]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  rw [(Finset.mem_filter.mp ha).2]

/-- For any feasible base market allocation and nodal prices $\pi$, total social welfare
(`-baseMarketObj`) equals the sum of supplier, consumer, and transmission-line profits `(3.8)`. -/
theorem neg_baseMarketObj_eq_sum_profits {N L S D : Type*}
    [Finite N] [Fintype L] [Fintype S] [Fintype D] [DecidableEq N] {T : ℕ}
    (M : SpaceTimeMarket N L S D T) (x : BaseAllocation N L S D T)
    (hx : IsFeasibleBaseMarket M x) (pi : N → Fin T → ℝ) :
    -baseMarketObj M x =
      ∑ t : Fin T, ((∑ i : S, supplierProfit M pi x.p i t) +
        (∑ j : D, consumerProfit M pi x.d j t) +
        (∑ k : DirectedEdge L, lineProfit M pi x.f k t)) := by
  let _ : Fintype N := Fintype.ofFinite N
  have hbal : ∀ t : Fin T,
      ∑ n : N, pi n t * ((∑ k ∈ M.edgesRecAt n, x.f k t) +
          (∑ i ∈ M.suppliersAt n, x.p i t) -
        ((∑ k ∈ M.edgesSndAt n, x.f k t) + (∑ j ∈ M.consumersAt n, x.d j t))) = 0 := by
    intro t
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [hx.nodal_balance n t, sub_self, mul_zero]
  rw [baseMarketObj_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht := hbal t
  have hRec : (∑ n : N, ∑ k ∈ M.edgesRecAt n, pi n t * x.f k t) =
      ∑ k : DirectedEdge L, pi (M.edgeRec k) t * x.f k t :=
    sum_fiber_eq M.edgeRec (fun n k ↦ pi n t * x.f k t)
  have hSnd : (∑ n : N, ∑ k ∈ M.edgesSndAt n, pi n t * x.f k t) =
      ∑ k : DirectedEdge L, pi (M.edgeSnd k) t * x.f k t :=
    sum_fiber_eq M.edgeSnd (fun n k ↦ pi n t * x.f k t)
  have hSup : (∑ n : N, ∑ i ∈ M.suppliersAt n, pi n t * x.p i t) =
      ∑ i : S, pi (M.supNode i) t * x.p i t :=
    sum_fiber_eq M.supNode (fun n i ↦ pi n t * x.p i t)
  have hCon : (∑ n : N, ∑ j ∈ M.consumersAt n, pi n t * x.d j t) =
      ∑ j : D, pi (M.conNode j) t * x.d j t :=
    sum_fiber_eq M.conNode (fun n j ↦ pi n t * x.d j t)
  have hExpand : (∑ n : N, pi n t *
      ((∑ k ∈ M.edgesRecAt n, x.f k t) + (∑ i ∈ M.suppliersAt n, x.p i t) -
        ((∑ k ∈ M.edgesSndAt n, x.f k t) + (∑ j ∈ M.consumersAt n, x.d j t)))) =
      (∑ k : DirectedEdge L, pi (M.edgeRec k) t * x.f k t) +
        (∑ i : S, pi (M.supNode i) t * x.p i t) -
        (∑ k : DirectedEdge L, pi (M.edgeSnd k) t * x.f k t) -
        (∑ j : D, pi (M.conNode j) t * x.d j t) := by
    simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hRec, hSnd, hSup, hCon]
    ring
  rw [hExpand] at ht
  simp only [supplierProfit, consumerProfit, lineProfit, sub_mul, Finset.sum_sub_distrib]
  linarith

/-! ### Shared ESR Market Data and Allocations -/

/-- Space-time electricity market extended with a finite family $\mathcal{B}$ of electricity storage
resources (`main_v4.tex:200-202`). -/
structure ESRMarket (N L S D B : Type*) (T : ℕ) extends SpaceTimeMarket N L S D T where
  /-- Node $n(b) \in \mathcal{N}$ where ESR $b \in \mathcal{B}$ is connected. -/
  esrNode : B → N
  /-- Physical parameters of each ESR $b \in \mathcal{B}$. -/
  esrParams : B → ESRParams
  /-- Charging service bid price $\alpha^{sc}_{b,t}$. -/
  alphaSC : B → Fin T → ℝ
  /-- Discharging service bid price $\alpha^{sd}_{b,t}$. -/
  alphaSD : B → Fin T → ℝ

/-- Set of ESRs $\mathcal{B}_n := \{b \in \mathcal{B} \mid n(b) = n\}$ connected to node $n$. -/
@[expose] def ESRMarket.esrsAt {N L S D B : Type*} [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (n : N) : Finset B :=
  Finset.univ.filter (fun b ↦ M.esrNode b = n)

@[simp]
theorem ESRMarket.mem_esrsAt_iff {N L S D B : Type*} [Fintype B] [DecidableEq N] {T : ℕ}
    (M : ESRMarket N L S D B T) (n : N) (b : B) : b ∈ M.esrsAt n ↔ M.esrNode b = n := by
  change b ∈ Finset.univ.filter (fun b ↦ M.esrNode b = n) ↔ _; simp

/-- Primal allocation $(d, p, f, \theta, p^c, p^d)$ for the ESR market formulations `(3.9)` and
`(3.15)` (`main_v4.tex:208, 283`). -/
@[ext]
structure ESRAllocation (N L S D B : Type*) (T : ℕ) extends BaseAllocation N L S D T where
  /-- Cleared charging power $p^c_{b,t}$ of ESR $b$ at time $t$. -/
  pC : B → Fin T → ℝ
  /-- Cleared discharging power $p^d_{b,t}$ of ESR $b$ at time $t$. -/
  pD : B → Fin T → ℝ

/-- Objective function `(3.9a)` / `(3.15a)` (negative social surplus with ESR charging and
discharging service costs). -/
@[expose] def esrMarketObj {N L S D B : Type*} [Fintype L] [Fintype S] [Fintype D] [Fintype B]
    {T : ℕ} (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) : ℝ :=
  baseMarketObj M.toSpaceTimeMarket x.toBaseAllocation +
    ∑ t : Fin T, ((∑ b : B, M.alphaSC b t * x.pC b t) + (∑ b : B, M.alphaSD b t * x.pD b t))

theorem esrMarketObj_def {N L S D B : Type*} [Fintype L] [Fintype S] [Fintype D] [Fintype B]
    {T : ℕ} (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) :
    esrMarketObj M x =
      baseMarketObj M.toSpaceTimeMarket x.toBaseAllocation +
        ∑ t : Fin T, ((∑ b : B, M.alphaSC b t * x.pC b t) + (∑ b : B, M.alphaSD b t * x.pD b t)) :=
  rfl

/-- Feasibility of an allocation in the alternative market formulation with robust SOC upper bound
`(3.15b)`--`(3.15h)` (`main_v4.tex:284-291`). -/
structure IsFeasibleRobustESR {N L S D B : Type*} [Fintype L] [Fintype S] [Fintype D] [Fintype B]
    [DecidableEq N] {T : ℕ} (M : ESRMarket N L S D B T) (x : ESRAllocation N L S D B T) : Prop where
  /-- Nodal power balance `(3.15b)`. -/
  nodal_balance : ∀ n t,
    (∑ k ∈ M.toSpaceTimeMarket.edgesRecAt n, x.f k t) +
        (∑ i ∈ M.toSpaceTimeMarket.suppliersAt n, x.p i t) +
        (∑ b ∈ M.esrsAt n, x.pD b t) =
      (∑ k ∈ M.toSpaceTimeMarket.edgesSndAt n, x.f k t) +
        (∑ j ∈ M.toSpaceTimeMarket.consumersAt n, x.d j t) +
        (∑ b ∈ M.esrsAt n, x.pC b t)
  /-- DC power flow equation `(3.15c)`. -/
  dc_flow : M.toSpaceTimeMarket.SatisfiesDCFlow x.f x.theta
  /-- Lower cumulative SOC bound `(3.15d)`. -/
  energy_lower : ∀ b t,
    (M.esrParams b).deltaSLb t ≤ netSOCChange (M.esrParams b) (x.pC b) (x.pD b) t
  /-- Conservative robust SOC upper bound `(3.15e)`. -/
  energy_upper_robust : ∀ b t,
    (M.esrParams b).netChargeEff * (∑ t' ∈ prefixTimes t, (x.pC b t' - x.pD b t')) ≤
      (M.esrParams b).deltaSUb
  /-- Power capacity `(3.15f)`. -/
  power_cap : ∀ b t, x.pC b t + x.pD b t ≤ (M.esrParams b).pMax
  /-- Charging power non-negativity `(3.15g)`. -/
  pC_nonneg : ∀ b t, 0 ≤ x.pC b t
  /-- Discharging power non-negativity `(3.15g)`. -/
  pD_nonneg : ∀ b t, 0 ≤ x.pD b t
  /-- Grid capacity constraints `(3.15h)`. -/
  grid_cap : M.toSpaceTimeMarket.InGridCap x.d x.p x.theta

/-- Primal optimality for the robust-bound ESR market `(3.15)`. -/
@[expose] def IsOptimalRobustESR {N L S D B : Type*} [Fintype L] [Fintype S] [Fintype D]
    [Fintype B] [DecidableEq N] {T : ℕ} (M : ESRMarket N L S D B T)
    (x : ESRAllocation N L S D B T) : Prop :=
  IsFeasibleRobustESR M x ∧
    ∀ x', IsFeasibleRobustESR M x' → esrMarketObj M x ≤ esrMarketObj M x'

end Papers.arxiv_2204_07281
