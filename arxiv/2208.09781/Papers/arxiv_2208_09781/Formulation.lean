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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# BTM DER Co-Optimization Problem Formulation under Net Energy Metering

This module formalizes Section II (`formulation_v7.tex`), the inverse marginal utility primitives
and NSL trajectory bounds of Section III (`Myopic_v7.tex`), Appendix B Theorem 3
(`AppendixA_v7.tex`, prosumer consumption decision without storage), and the Section V quadratic
saturating concave utility model (`num_v7.tex`) of Ahmed S. Alahmed, Lang Tong, and Qing Zhao,
*Co-Optimizing Distributed Energy Resources in Linear Complexity under Net Energy Metering*
(`arXiv:2208.09781v5`).

## Main declarations

- **Positive and negative parts**: `posPart`, `negPart`, `negPart_eq_neg_min`,
  `posPart_sub_negPart`, `posPart_add_negPart`, `posPart_mul_negPart`.
- **Battery storage SoC evolution and NSL sufficient condition**: `socDelta`, `nextSoC`,
  `socTrajectory`, `socTrajectory_castSucc_succ`, `socTrajectory_last_sub_init`,
  `socDelta_bounds`, `socTrajectory_mem_Ioo_of_nsl_sufficient`.
- **Flexible demand, total/net consumption, and additive utility**: `consumptionSet`,
  `totalConsumption`, `netConsumption`, `dgAdjustedConsumption`, `totalUtility`.
- **NEM X tariff payment, prosumer surplus, and stage co-optimization objective**:
  `nemPayment`, `prosumerSurplus`, `stageCooptObjective`, `terminalSalvage`,
  `nemPayment_sub_lam_mul`, `lam_mul_le_nemPayment`, `stageCooptObjective_lagrangian_decomp`,
  `gamma_socDelta_sub_lam_mul`, `storage_lagrangian_le_of_discharge`,
  `storage_lagrangian_le_of_eq_discharge_rate`, `storage_lagrangian_le_of_idle`,
  `storage_lagrangian_le_of_eq_charge_rate`, `storage_lagrangian_le_of_charge`.
- **Individual and aggregated inverse marginal utilities**: `invMarginalUtility`,
  `aggInvMarginalUtility`, `aggInvMarginalUtilityInv`,
  `invMarginalUtility_eq_of_aggInvMarginalUtility_eq`,
  `exists_aggInvMarginalUtility_eq_of_mem_Icc`, `aggInvMarginalUtility_aggInvMarginalUtilityInv`,
  `invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility`,
  `monotoneOn_invMarginalUtility_comp_aggInvMarginalUtilityInv`,
  `concave_first_order_le`, `concave_first_order_lt`,
  `device_utility_sub_linear_le_invMarginalUtility`,
  `device_utility_sub_linear_lt_invMarginalUtility`.
- **Prosumer without storage ($\overline{e} = \underline{e} = 0$)**:
  `noStorageOptDeviceConsumption`, `thm_OptD_mem_consumptionSet`, `thm_OptD_totalConsumption`,
  `thm_OptD_netConsumption`, `thm_OptD_maximizes_surplus`, `thm_OptD_unique_maximizer`.
- **Quadratic saturating concave utility**: `quadUtility`, `quadMarginalUtility`,
  `quadMarginalUtilityInv`, `hasDerivAt_quadUtility`, `strictAnti_quadMarginalUtility`,
  `antitone_quadMarginalUtilityInv`, `continuous_quadMarginalUtilityInv`,
  `leftInverse_quadMarginalUtilityInv`, `rightInverse_quadMarginalUtilityInv`,
  `hasDerivAt_quadUtility_univ`, `monotone_quadUtility`, `concaveOn_quadUtility`.

## Source correspondence

- `intro_v7.tex` (Section I-C, positive and negative part notation $[x]^+ = \max\{0, x\}$,
  $[x]^- = -\min\{0, x\}$): `posPart`, `negPart`, `negPart_eq_neg_min`, `posPart_sub_negPart`,
  `posPart_mul_negPart`.
- `formulation_v7.tex` (Section II, Eqs. (1)–(8)):
  - Eq. (1) (SoC evolution): `socDelta`, `nextSoC`, `socTrajectory`,
    `socTrajectory_castSucc_succ`.
  - Eq. (2) (net consumption): `totalConsumption`, `netConsumption`, `dgAdjustedConsumption`.
  - Eq. (3) (additive utility): `totalUtility`.
  - Eq. (4) (NEM X payment): `nemPayment`.
  - Eq. (5) (prosumer surplus): `prosumerSurplus`.
  - Eqs. (6)–(7) (stage reward and MDP optimization constraints): `consumptionSet`,
    `stageCooptObjective`, `terminalSalvage`.
- `Myopic_v7.tex` (Section III):
  - Section III-A, Eq. (12) ($f_t$ and $f_{tk}$): `invMarginalUtility`, `aggInvMarginalUtility`,
    `aggInvMarginalUtilityInv`.
  - Section III-B, Theorem 2 (sufficient condition for non-binding SoC limits):
    `socDelta_bounds`, `socTrajectory_mem_Ioo_of_nsl_sufficient`.
- `AppendixA_v7.tex` (Appendix B, Theorem 3: prosumer consumption decision under NEM X without
  storage): `noStorageOptDeviceConsumption`, `thm_OptD_mem_consumptionSet`,
  `thm_OptD_totalConsumption`, `thm_OptD_netConsumption`, `thm_OptD_maximizes_surplus`,
  `thm_OptD_unique_maximizer`.
- `num_v7.tex` (Section V, quadratic saturating concave utility):
  `quadUtility`, `quadMarginalUtility`, `quadMarginalUtilityInv`, `hasDerivAt_quadUtility`.
-/

public section

namespace Papers.arxiv_2208_09781

/-! ### Positive and Negative Parts -/

/-- Positive part $[x]^+ := \max(0, x)$ of a real number. -/
def posPart (x : ℝ) : ℝ := max 0 x

/-- Negative part $[x]^- := \max(0, -x)$ of a real number. -/
def negPart (x : ℝ) : ℝ := max 0 (-x)

/-- Unfolding definition of `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max 0 x := by rfl

/-- Unfolding definition of `negPart`. -/
theorem negPart_def (x : ℝ) : negPart x = max 0 (-x) := by rfl

/-- Equivalent minimum-based representation $[x]^- = -\min(0, x)$ of the negative part. -/
theorem negPart_eq_neg_min (x : ℝ) : negPart x = -min 0 x := by
  rw [negPart_def]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left (by linarith), min_eq_left hx, neg_zero]
  · rw [max_eq_right (by linarith), min_eq_right hx]

/-- The positive part $[x]^+$ is always non-negative. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x

/-- The negative part $[x]^-$ is always non-negative. -/
theorem negPart_nonneg (x : ℝ) : 0 ≤ negPart x := le_max_left 0 (-x)

/-- When $x \ge 0$, $[x]^+ = x$. -/
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_right hx

/-- When $x \ge 0$, $[x]^- = 0$. -/
theorem negPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negPart x = 0 :=
  max_eq_left (neg_nonpos.mpr hx)

/-- When $x \le 0$, $[x]^+ = 0$. -/
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_left hx

/-- When $x \le 0$, $[x]^- = -x$. -/
theorem negPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : negPart x = -x :=
  max_eq_right (neg_nonneg.mpr hx)

@[simp]
theorem posPart_zero : posPart 0 = 0 := posPart_of_nonneg le_rfl

@[simp]
theorem negPart_zero : negPart 0 = 0 := negPart_of_nonneg le_rfl

/-- Decomposition $[x]^+ - [x]^- = x$ for every real number $x$. -/
@[simp]
theorem posPart_sub_negPart (x : ℝ) : posPart x - negPart x = x := by
  rcases le_total 0 x with hx | hx
  · rw [posPart_of_nonneg hx, negPart_of_nonneg hx, sub_zero]
  · rw [posPart_of_nonpos hx, negPart_of_nonpos hx, zero_sub, neg_neg]

/-- Decomposition $[x]^+ + [x]^- = |x|$ for every real number $x$. -/
@[simp]
theorem posPart_add_negPart (x : ℝ) : posPart x + negPart x = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [posPart_of_nonneg hx, negPart_of_nonneg hx, add_zero, abs_of_nonneg hx]
  · rw [posPart_of_nonpos hx, negPart_of_nonpos hx, zero_add, abs_of_nonpos hx]

/-- Orthogonality $[x]^+ \cdot [x]^- = 0$ of positive and negative parts. -/
@[simp]
theorem posPart_mul_negPart (x : ℝ) : posPart x * negPart x = 0 := by
  rcases le_total 0 x with hx | hx
  · rw [negPart_of_nonneg hx, mul_zero]
  · rw [posPart_of_nonpos hx, zero_mul]

/-! ### Battery Storage SoC Evolution and NSL Sufficient Condition -/

/-- Single-stage battery state-of-charge increment $\tau [e]^+ - [e]^- / \rho$ under charging
efficiency $\tau$ and discharging efficiency $\rho$. -/
noncomputable def socDelta (tau rho e : ℝ) : ℝ := tau * posPart e - negPart e / rho

/-- One-step battery state-of-charge transition $s_{t+1} = s_t + \tau [e_t]^+ - [e_t]^- / \rho$. -/
noncomputable def nextSoC (tau rho s e : ℝ) : ℝ := s + socDelta tau rho e

/-- Battery state-of-charge trajectory $s_t = s_0 + \sum_{i < t} (\tau [e_i]^+ - [e_i]^- / \rho)$
over a $T$-stage horizon for $t \in \{0, \ldots, T\}$. -/
noncomputable def socTrajectory (T : ℕ) (tau rho s0 : ℝ) (e : Fin T → ℝ)
    (t : Fin (T + 1)) : ℝ :=
  s0 + ∑ i : Fin T, if i.val < t.val then socDelta tau rho (e i) else 0

/-- Unfolding definition of `socDelta`. -/
theorem socDelta_def (tau rho e : ℝ) :
    socDelta tau rho e = tau * posPart e - negPart e / rho := by rfl

/-- Unfolding definition of `nextSoC`. -/
theorem nextSoC_def (tau rho s e : ℝ) :
    nextSoC tau rho s e = s + socDelta tau rho e := by rfl

@[simp]
theorem socDelta_zero (tau rho : ℝ) : socDelta tau rho 0 = 0 := by
  simp [socDelta]

/-- When $e \ge 0$ (charging), the SoC increment is $\tau e$. -/
theorem socDelta_of_nonneg (tau rho : ℝ) {e : ℝ} (he : 0 ≤ e) :
    socDelta tau rho e = tau * e := by
  rw [socDelta_def, posPart_of_nonneg he, negPart_of_nonneg he, zero_div, sub_zero]

/-- When $e \le 0$ (discharging), the SoC increment is $e / \rho$. -/
theorem socDelta_of_nonpos (tau rho : ℝ) {e : ℝ} (he : e ≤ 0) :
    socDelta tau rho e = e / rho := by
  rw [socDelta_def, posPart_of_nonpos he, negPart_of_nonpos he]
  ring

@[simp]
theorem socTrajectory_zero (T : ℕ) (tau rho s0 : ℝ) (e : Fin T → ℝ) :
    socTrajectory T tau rho s0 e 0 = s0 := by
  simp [socTrajectory]

/-- Recursive SoC evolution $s_{t+1} = s_t + \tau [e_t]^+ - [e_t]^- / \rho$. -/
theorem socTrajectory_castSucc_succ (T : ℕ) (tau rho s0 : ℝ) (e : Fin T → ℝ) (t : Fin T) :
    socTrajectory T tau rho s0 e t.succ =
      nextSoC tau rho (socTrajectory T tau rho s0 e t.castSucc) (e t) := by
  simp only [socTrajectory, nextSoC, Fin.val_succ, Fin.val_castSucc]
  have hsum :
      (∑ i : Fin T, if i.val < t.val + 1 then socDelta tau rho (e i) else 0) =
        (∑ i : Fin T, if i.val < t.val then socDelta tau rho (e i) else 0) +
          (∑ i : Fin T, if i = t then socDelta tau rho (e i) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy i.val t.val with hlt | heq | hgt
    · have hne : i ≠ t := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
      have hlt1 : i.val < t.val + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1, hne]
    · have hi : i = t := Fin.ext heq
      subst hi
      simp
    · have hne : i ≠ t := fun h ↦ Nat.ne_of_gt hgt (congrArg Fin.val h)
      have hnlt : ¬i.val < t.val := by omega
      have hnlt1 : ¬i.val < t.val + 1 := by omega
      simp [hnlt, hnlt1, hne]
  rw [hsum, Finset.sum_ite_eq' Finset.univ t]
  simp [add_assoc]

/-- Total SoC change $s_T - s_0$ over the $T$-stage horizon equals the sum of stage increments. -/
theorem socTrajectory_last_sub_init (T : ℕ) (tau rho s0 : ℝ) (e : Fin T → ℝ) :
    socTrajectory T tau rho s0 e (Fin.last T) - s0 = ∑ i : Fin T, socDelta tau rho (e i) := by
  simp only [socTrajectory, Fin.val_last, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

/-- Stage SoC change bounds
$-\underline{e} / \rho \le \tau [e]^+ - [e]^- / \rho \le \tau \overline{e}$ for any feasible
storage action $e \in [-\underline{e}, \overline{e}]$. -/
theorem socDelta_bounds {tau rho eUnder eOver e : ℝ}
    (htau : 0 < tau) (hrho : 0 < rho) (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (h_lo : -eUnder ≤ e) (h_hi : e ≤ eOver) :
    -eUnder / rho ≤ socDelta tau rho e ∧ socDelta tau rho e ≤ tau * eOver := by
  rw [socDelta_def, neg_div]
  have hpos_le : posPart e ≤ eOver := max_le heOver h_hi
  have hneg_le : negPart e ≤ eUnder := max_le heUnder (by linarith)
  have htau_pos : 0 ≤ tau * posPart e := mul_nonneg (le_of_lt htau) (posPart_nonneg e)
  have htau_hi : tau * posPart e ≤ tau * eOver :=
    mul_le_mul_of_nonneg_left hpos_le (le_of_lt htau)
  have hrho_pos : 0 ≤ negPart e / rho := div_nonneg (negPart_nonneg e) (le_of_lt hrho)
  have hrho_hi : negPart e / rho ≤ eUnder / rho :=
    div_le_div_of_nonneg_right hneg_le (le_of_lt hrho)
  constructor <;> linarith

/-- Sufficient condition for strict non-binding state-of-charge limits: if
$T \underline{e} / \rho < s_0 < B - T \tau \overline{e}$ and
$e_t \in [-\underline{e}, \overline{e}]$ for all $t$, then $s_t \in (0, B)$ for all
$t \in \{0, \ldots, T\}$. -/
theorem socTrajectory_mem_Ioo_of_nsl_sufficient {T : ℕ} {tau rho s0 B eUnder eOver : ℝ}
    {e : Fin T → ℝ} (htau : 0 < tau) (hrho : 0 < rho)
    (heUnder : 0 ≤ eUnder) (heOver : 0 ≤ eOver)
    (hs0_lo : (T : ℝ) * eUnder / rho < s0)
    (hs0_hi : s0 < B - (T : ℝ) * tau * eOver)
    (he : ∀ t, -eUnder ≤ e t ∧ e t ≤ eOver) (t : Fin (T + 1)) :
    0 < socTrajectory T tau rho s0 e t ∧ socTrajectory T tau rho s0 e t < B := by
  simp only [socTrajectory]
  have h_term_lo : ∀ i : Fin T,
      -(eUnder / rho) ≤ (if i.val < t.val then socDelta tau rho (e i) else 0) := by
    intro i
    split_ifs
    · have h1 := (socDelta_bounds htau hrho heUnder heOver (he i).1 (he i).2).1
      rwa [neg_div] at h1
    · have : 0 ≤ eUnder / rho := div_nonneg heUnder (le_of_lt hrho)
      linarith
  have h_term_hi : ∀ i : Fin T,
      (if i.val < t.val then socDelta tau rho (e i) else 0) ≤ tau * eOver := by
    intro i
    split_ifs
    · exact (socDelta_bounds htau hrho heUnder heOver (he i).1 (he i).2).2
    · exact mul_nonneg (le_of_lt htau) heOver
  have h_sum_lo :
      -((T : ℝ) * eUnder / rho) ≤
        ∑ i : Fin T, if i.val < t.val then socDelta tau rho (e i) else 0 := by
    calc
      -((T : ℝ) * eUnder / rho) = ∑ _i : Fin T, -(eUnder / rho) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ ∑ i : Fin T, if i.val < t.val then socDelta tau rho (e i) else 0 :=
        Finset.sum_le_sum fun i _ ↦ h_term_lo i
  have h_sum_hi :
      (∑ i : Fin T, if i.val < t.val then socDelta tau rho (e i) else 0) ≤
        (T : ℝ) * tau * eOver := by
    calc
      (∑ i : Fin T, if i.val < t.val then socDelta tau rho (e i) else 0) ≤
          ∑ _i : Fin T, (tau * eOver) :=
        Finset.sum_le_sum fun i _ ↦ h_term_hi i
      _ = (T : ℝ) * tau * eOver := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  constructor <;> linarith

/-! ### Flexible Demand, Total Consumption, Net Consumption, and Additive Utility -/

/-- Feasible consumption bundle set
$\mathcal{D} := \{d \in \mathbb{R}^K : 0 \preceq d \preceq \overline{d}\}$ for $K$ controllable
devices. -/
def consumptionSet {K : ℕ} (dBar : Fin K → ℝ) : Set (Fin K → ℝ) :=
  { d | ∀ k, 0 ≤ d k ∧ d k ≤ dBar k }

/-- Prosumer total consumption $\mathbf{1}^\top d = \sum_{k=1}^K d_k$. -/
def totalConsumption {K : ℕ} (d : Fin K → ℝ) : ℝ := ∑ k, d k

/-- Prosumer net consumption $z = \mathbf{1}^\top d + e - g$. -/
def netConsumption {K : ℕ} (d : Fin K → ℝ) (e g : ℝ) : ℝ := totalConsumption d + e - g

/-- Renewable DG-adjusted total consumption $\tilde{d} = \mathbf{1}^\top d - g$. -/
def dgAdjustedConsumption {K : ℕ} (d : Fin K → ℝ) (g : ℝ) : ℝ := totalConsumption d - g

/-- Additive prosumer utility $U(d) = \sum_{k=1}^K U_k(d_k)$. -/
def totalUtility {K : ℕ} (U : Fin K → ℝ → ℝ) (d : Fin K → ℝ) : ℝ := ∑ k, U k (d k)

@[simp, grind =]
theorem mem_consumptionSet_iff {K : ℕ} {dBar d : Fin K → ℝ} :
    d ∈ consumptionSet dBar ↔ ∀ k, 0 ≤ d k ∧ d k ≤ dBar k := by rfl

/-- Unfolding definition of `totalConsumption`. -/
theorem totalConsumption_def {K : ℕ} (d : Fin K → ℝ) :
    totalConsumption d = ∑ k, d k := by rfl

/-- Unfolding definition of `netConsumption`. -/
theorem netConsumption_def {K : ℕ} (d : Fin K → ℝ) (e g : ℝ) :
    netConsumption d e g = totalConsumption d + e - g := by rfl

/-- Unfolding definition of `dgAdjustedConsumption`. -/
theorem dgAdjustedConsumption_def {K : ℕ} (d : Fin K → ℝ) (g : ℝ) :
    dgAdjustedConsumption d g = totalConsumption d - g := by rfl

/-- Unfolding definition of `totalUtility`. -/
theorem totalUtility_def {K : ℕ} (U : Fin K → ℝ → ℝ) (d : Fin K → ℝ) :
    totalUtility U d = ∑ k, U k (d k) := by rfl

/-- Net consumption equals DG-adjusted total consumption plus storage control:
$z = \tilde{d} + e$. -/
theorem netConsumption_eq_dgAdjustedConsumption_add {K : ℕ} (d : Fin K → ℝ) (e g : ℝ) :
    netConsumption d e g = dgAdjustedConsumption d g + e := by
  simp only [netConsumption_def, dgAdjustedConsumption_def]
  ring

/-- Any feasible consumption bundle $d \in \mathcal{D}$ has non-negative total consumption. -/
theorem totalConsumption_nonneg {K : ℕ} {dBar d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar) :
    0 ≤ totalConsumption d :=
  Finset.sum_nonneg fun k _ ↦ (hd k).1

/-! ### NEM X Tariff Payment, Prosumer Surplus, and Stage Co-Optimization Objective -/

/-- Customer payment $P_\pi^{\mathrm{NEM}}(z) := \pi^+ [z]^+ - \pi^- [z]^- + \pi^0$ under a
NEM X tariff with retail rate $\pi^+$, export rate $\pi^-$, and fixed charge $\pi^0$. -/
def nemPayment (piPlus piMinus piZero z : ℝ) : ℝ :=
  piPlus * posPart z - piMinus * negPart z + piZero

/-- Prosumer surplus
$S_\pi^{\mathrm{NEM}}(d, e; g) := U(d) - P_\pi^{\mathrm{NEM}}(\mathbf{1}^\top d + e - g)$. -/
def prosumerSurplus {K : ℕ} (U : Fin K → ℝ → ℝ) (piPlus piMinus piZero : ℝ)
    (d : Fin K → ℝ) (e g : ℝ) : ℝ :=
  totalUtility U d - nemPayment piPlus piMinus piZero (netConsumption d e g)

/-- Single-stage storage-consumption co-optimization objective
$S_\pi^{\mathrm{NEM}}(d, e; g) + \gamma (\tau [e]^+ - [e]^- / \rho)$ (with $\pi^0 = 0$) obtained
from Bellman's equation and the linear marginal value of storage $\gamma$. -/
noncomputable def stageCooptObjective {K : ℕ} (U : Fin K → ℝ → ℝ)
    (piPlus piMinus tau rho gamma : ℝ) (d : Fin K → ℝ) (e g : ℝ) : ℝ :=
  prosumerSurplus U piPlus piMinus 0 d e g + gamma * socDelta tau rho e

/-- Terminal storage salvage value $\gamma (s_T - s_0)$ at stage $T$. -/
def terminalSalvage (gamma sT s0 : ℝ) : ℝ := gamma * (sT - s0)

/-- Unfolding definition of `nemPayment`. -/
theorem nemPayment_def (piPlus piMinus piZero z : ℝ) :
    nemPayment piPlus piMinus piZero z = piPlus * posPart z - piMinus * negPart z + piZero := by
  rfl

/-- Unfolding definition of `prosumerSurplus`. -/
theorem prosumerSurplus_def {K : ℕ} (U : Fin K → ℝ → ℝ) (piPlus piMinus piZero : ℝ)
    (d : Fin K → ℝ) (e g : ℝ) :
    prosumerSurplus U piPlus piMinus piZero d e g =
      totalUtility U d - nemPayment piPlus piMinus piZero (netConsumption d e g) := by rfl

/-- Unfolding definition of `stageCooptObjective`. -/
theorem stageCooptObjective_def {K : ℕ} (U : Fin K → ℝ → ℝ) (piPlus piMinus tau rho gamma : ℝ)
    (d : Fin K → ℝ) (e g : ℝ) :
    stageCooptObjective U piPlus piMinus tau rho gamma d e g =
      prosumerSurplus U piPlus piMinus 0 d e g + gamma * socDelta tau rho e := by rfl

/-- Unfolding definition of `terminalSalvage`. -/
theorem terminalSalvage_def (gamma sT s0 : ℝ) :
    terminalSalvage gamma sT s0 = gamma * (sT - s0) := by rfl

@[simp]
theorem nemPayment_zero (piPlus piMinus piZero : ℝ) :
    nemPayment piPlus piMinus piZero 0 = piZero := by
  simp [nemPayment]

/-- When net consumption $z \ge 0$, the NEM X payment is $\pi^+ z + \pi^0$. -/
theorem nemPayment_of_nonneg (piPlus piMinus piZero : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    nemPayment piPlus piMinus piZero z = piPlus * z + piZero := by
  rw [nemPayment_def, posPart_of_nonneg hz, negPart_of_nonneg hz, mul_zero, sub_zero]

/-- When net consumption $z \le 0$, the NEM X payment is $\pi^- z + \pi^0$. -/
theorem nemPayment_of_nonpos (piPlus piMinus piZero : ℝ) {z : ℝ} (hz : z ≤ 0) :
    nemPayment piPlus piMinus piZero z = piMinus * z + piZero := by
  rw [nemPayment_def, posPart_of_nonpos hz, negPart_of_nonpos hz]
  ring

/-- Decomposition
$P_\pi^{\mathrm{NEM}}(z) - \lambda z = (\pi^+ - \lambda)[z]^+ + (\lambda - \pi^-)[z]^-$ for any
shadow price $\lambda$ (with $\pi^0 = 0$). -/
theorem nemPayment_sub_lam_mul (piPlus piMinus lam z : ℝ) :
    nemPayment piPlus piMinus 0 z - lam * z =
      (piPlus - lam) * posPart z + (lam - piMinus) * negPart z := by
  calc
    nemPayment piPlus piMinus 0 z - lam * z
      = piPlus * posPart z - piMinus * negPart z + 0 - lam * (posPart z - negPart z) := by
        rw [nemPayment_def, posPart_sub_negPart]
    _ = (piPlus - lam) * posPart z + (lam - piMinus) * negPart z := by ring

/-- Fenchel dual inequality for the piecewise-linear NEM payment: whenever
$\pi^- \le \lambda \le \pi^+$, we have $0 \le P_\pi^{\mathrm{NEM}}(z) - \lambda z$ for all
$z \in \mathbb{R}$. -/
theorem lam_mul_le_nemPayment {piPlus piMinus lam : ℝ}
    (h_lo : piMinus ≤ lam) (h_hi : lam ≤ piPlus) (z : ℝ) :
    0 ≤ nemPayment piPlus piMinus 0 z - lam * z := by
  rw [nemPayment_sub_lam_mul]
  have h1 : 0 ≤ (piPlus - lam) * posPart z :=
    mul_nonneg (sub_nonneg.mpr h_hi) (posPart_nonneg z)
  have h2 : 0 ≤ (lam - piMinus) * negPart z :=
    mul_nonneg (sub_nonneg.mpr h_lo) (negPart_nonneg z)
  linarith

/-- In the net-zero zone ($z = 0$), $P_\pi^{\mathrm{NEM}}(z) - \lambda z = 0$ for any shadow price
$\lambda$. -/
theorem nemPayment_sub_lam_mul_eq_zero_of_zero (piPlus piMinus lam : ℝ) {z : ℝ} (hz : z = 0) :
    nemPayment piPlus piMinus 0 z - lam * z = 0 := by
  subst hz
  simp

/-- In the net-consumption zone ($z \ge 0$), $P_\pi^{\mathrm{NEM}}(z) - \pi^+ z = 0$. -/
theorem nemPayment_sub_piPlus_mul_eq_zero_of_nonneg (piPlus piMinus : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    nemPayment piPlus piMinus 0 z - piPlus * z = 0 := by
  rw [nemPayment_of_nonneg piPlus piMinus 0 hz, add_zero, sub_self]

/-- In the net-producing zone ($z \le 0$), $P_\pi^{\mathrm{NEM}}(z) - \pi^- z = 0$. -/
theorem nemPayment_sub_piMinus_mul_eq_zero_of_nonpos (piPlus piMinus : ℝ) {z : ℝ} (hz : z ≤ 0) :
    nemPayment piPlus piMinus 0 z - piMinus * z = 0 := by
  rw [nemPayment_of_nonpos piPlus piMinus 0 hz, add_zero, sub_self]

/-- When $\pi^- < \lambda < \pi^+$ and $z \ne 0$, $P_\pi^{\mathrm{NEM}}(z) - \lambda z > 0$
strictly. -/
theorem nemPayment_sub_lam_mul_pos_of_ne_zero {piPlus piMinus lam z : ℝ}
    (h_lo : piMinus < lam) (h_hi : lam < piPlus) (hz : z ≠ 0) :
    0 < nemPayment piPlus piMinus 0 z - lam * z := by
  rw [nemPayment_sub_lam_mul]
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · rw [posPart_of_nonpos (le_of_lt hlt), negPart_of_nonpos (le_of_lt hlt), mul_zero, zero_add]
    exact mul_pos (sub_pos.mpr h_lo) (neg_pos.mpr hlt)
  · exact absurd rfl hz
  · rw [posPart_of_nonneg (le_of_lt hgt), negPart_of_nonneg (le_of_lt hgt), mul_zero, add_zero]
    exact mul_pos (sub_pos.mpr h_hi) hgt

/-- Exact Lagrangian decomposition of the stage co-optimization objective across individual
devices, storage control, and net consumption for any shadow price $\lambda \in \mathbb{R}$. -/
theorem stageCooptObjective_lagrangian_decomp {K : ℕ} (U : Fin K → ℝ → ℝ)
    (piPlus piMinus tau rho gamma lam : ℝ) (d : Fin K → ℝ) (e g : ℝ) :
    stageCooptObjective U piPlus piMinus tau rho gamma d e g =
      (∑ k, (U k (d k) - lam * d k)) + (gamma * socDelta tau rho e - lam * e) -
        (nemPayment piPlus piMinus 0 (netConsumption d e g) - lam * netConsumption d e g) +
        lam * g := by
  simp only [stageCooptObjective_def, prosumerSurplus_def, totalUtility_def, netConsumption_def,
    totalConsumption_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Decomposition of the storage Lagrangian term
$\gamma (\tau [e]^+ - [e]^- / \rho) - \lambda e =
(\tau \gamma - \lambda)[e]^+ + (\lambda - \gamma / \rho)[e]^-$. -/
theorem gamma_socDelta_sub_lam_mul (tau rho gamma lam e : ℝ) :
    gamma * socDelta tau rho e - lam * e =
      (tau * gamma - lam) * posPart e + (lam - gamma / rho) * negPart e := by
  calc
    gamma * socDelta tau rho e - lam * e
      = gamma * (tau * posPart e - negPart e / rho) - lam * (posPart e - negPart e) := by
        rw [socDelta_def, posPart_sub_negPart]
    _ = (tau * gamma - lam) * posPart e + (lam - gamma / rho) * negPart e := by ring

/-- Storage Lagrangian maximization in the maximal-discharging regime
($\tau \gamma \le \gamma / \rho \le \lambda$): $e^\ast = -\underline{e}$ maximizes
$\gamma \cdot \mathrm{socDelta}(\tau, \rho, e) - \lambda e$ over $e \ge -\underline{e}$, and is
the unique maximizer whenever $\gamma / \rho < \lambda$. -/
theorem storage_lagrangian_le_of_discharge {tau rho gamma lam eUnder e : ℝ}
    (heUnder : 0 ≤ eUnder) (h_eff : tau * gamma ≤ gamma / rho) (h_lam : gamma / rho ≤ lam)
    (he_lo : -eUnder ≤ e) :
    gamma * socDelta tau rho e - lam * e ≤
      gamma * socDelta tau rho (-eUnder) - lam * (-eUnder) ∧
      (gamma / rho < lam → e ≠ -eUnder →
        gamma * socDelta tau rho e - lam * e <
          gamma * socDelta tau rho (-eUnder) - lam * (-eUnder)) := by
  rw [gamma_socDelta_sub_lam_mul tau rho gamma lam e,
    gamma_socDelta_sub_lam_mul tau rho gamma lam (-eUnder),
    posPart_of_nonpos (neg_nonpos.mpr heUnder), negPart_of_nonpos (neg_nonpos.mpr heUnder),
    neg_neg, mul_zero, zero_add]
  have h_pos_le : (tau * gamma - lam) * posPart e ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (posPart_nonneg e)
  have h_neg_bound : negPart e ≤ eUnder := max_le heUnder (by linarith)
  have h_neg_le : (lam - gamma / rho) * negPart e ≤ (lam - gamma / rho) * eUnder :=
    mul_le_mul_of_nonneg_left h_neg_bound (sub_nonneg.mpr h_lam)
  refine ⟨by linarith, fun h_strict h_ne ↦ ?_⟩
  have h_lt_lo : -eUnder < e := lt_of_le_of_ne he_lo h_ne.symm
  rcases le_or_gt e 0 with he0 | he0
  · rw [posPart_of_nonpos he0, negPart_of_nonpos he0, mul_zero, zero_add]
    exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr h_strict)
  · rw [posPart_of_nonneg (le_of_lt he0), negPart_of_nonneg (le_of_lt he0), mul_zero, add_zero]
    have h1 : (tau * gamma - lam) * e < 0 :=
      mul_neg_of_neg_of_pos (by linarith) he0
    have h2 : 0 ≤ (lam - gamma / rho) * eUnder :=
      mul_nonneg (sub_nonneg.mpr h_lam) heUnder
    linarith

/-- Storage Lagrangian maximization at the marginal discharging rate $\lambda = \gamma / \rho$
(with $\tau \gamma \le \gamma / \rho$): any discharging control $e^\ast \le 0$ attains the maximum
value $0$ over all $e \in \mathbb{R}$. -/
theorem storage_lagrangian_le_of_eq_discharge_rate {tau rho gamma lam e eStar : ℝ}
    (h_eff : tau * gamma ≤ gamma / rho) (h_lam : lam = gamma / rho) (heStar : eStar ≤ 0) :
    gamma * socDelta tau rho eStar - lam * eStar = 0 ∧
      gamma * socDelta tau rho e - lam * e ≤
        gamma * socDelta tau rho eStar - lam * eStar := by
  have hStar : gamma * socDelta tau rho eStar - lam * eStar = 0 := by
    rw [gamma_socDelta_sub_lam_mul, posPart_of_nonpos heStar, h_lam]
    ring
  refine ⟨hStar, ?_⟩
  rw [hStar, gamma_socDelta_sub_lam_mul, h_lam, sub_self, zero_mul, add_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (posPart_nonneg e)

/-- Storage Lagrangian maximization in the idle regime
($\tau \gamma \le \lambda \le \gamma / \rho$): $e^\ast = 0$ attains the maximum value $0$ over all
$e \in \mathbb{R}$, and is the unique maximizer whenever $\tau \gamma < \lambda < \gamma / \rho$. -/
theorem storage_lagrangian_le_of_idle {tau rho gamma lam e : ℝ}
    (h_lo : tau * gamma ≤ lam) (h_hi : lam ≤ gamma / rho) :
    gamma * socDelta tau rho e - lam * e ≤
      gamma * socDelta tau rho 0 - lam * 0 ∧
      (tau * gamma < lam → lam < gamma / rho → e ≠ 0 →
        gamma * socDelta tau rho e - lam * e <
          gamma * socDelta tau rho 0 - lam * 0) := by
  have h0 : gamma * socDelta tau rho 0 - lam * 0 = 0 := by simp
  rw [h0, gamma_socDelta_sub_lam_mul]
  have h1 : (tau * gamma - lam) * posPart e ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (posPart_nonneg e)
  have h2 : (lam - gamma / rho) * negPart e ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (negPart_nonneg e)
  refine ⟨by linarith, fun h_lt_lo h_lt_hi h_ne ↦ ?_⟩
  rcases lt_trichotomy e 0 with hlt | rfl | hgt
  · rw [posPart_of_nonpos (le_of_lt hlt), negPart_of_nonpos (le_of_lt hlt), mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos (by linarith) (neg_pos.mpr hlt)
  · exact absurd rfl h_ne
  · rw [posPart_of_nonneg (le_of_lt hgt), negPart_of_nonneg (le_of_lt hgt), mul_zero, add_zero]
    exact mul_neg_of_neg_of_pos (by linarith) hgt

/-- Storage Lagrangian maximization at the marginal charging rate $\lambda = \tau \gamma$
(with $\tau \gamma \le \gamma / \rho$): any charging control $e^\ast \ge 0$ attains the maximum
value $0$ over all $e \in \mathbb{R}$. -/
theorem storage_lagrangian_le_of_eq_charge_rate {tau rho gamma lam e eStar : ℝ}
    (h_eff : tau * gamma ≤ gamma / rho) (h_lam : lam = tau * gamma) (heStar : 0 ≤ eStar) :
    gamma * socDelta tau rho eStar - lam * eStar = 0 ∧
      gamma * socDelta tau rho e - lam * e ≤
        gamma * socDelta tau rho eStar - lam * eStar := by
  have hStar : gamma * socDelta tau rho eStar - lam * eStar = 0 := by
    rw [gamma_socDelta_sub_lam_mul, negPart_of_nonneg heStar, h_lam]
    ring
  refine ⟨hStar, ?_⟩
  rw [hStar, gamma_socDelta_sub_lam_mul, h_lam, sub_self, zero_mul, zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (negPart_nonneg e)

/-- Storage Lagrangian maximization in the maximal-charging regime
($\lambda \le \tau \gamma \le \gamma / \rho$): $e^\ast = \overline{e}$ maximizes
$\gamma \cdot \mathrm{socDelta}(\tau, \rho, e) - \lambda e$ over $e \le \overline{e}$, and is the
unique maximizer whenever $\lambda < \tau \gamma$. -/
theorem storage_lagrangian_le_of_charge {tau rho gamma lam eOver e : ℝ}
    (heOver : 0 ≤ eOver) (h_lam : lam ≤ tau * gamma) (h_eff : tau * gamma ≤ gamma / rho)
    (he_hi : e ≤ eOver) :
    gamma * socDelta tau rho e - lam * e ≤
      gamma * socDelta tau rho eOver - lam * eOver ∧
      (lam < tau * gamma → e ≠ eOver →
        gamma * socDelta tau rho e - lam * e <
          gamma * socDelta tau rho eOver - lam * eOver) := by
  rw [gamma_socDelta_sub_lam_mul tau rho gamma lam e,
    gamma_socDelta_sub_lam_mul tau rho gamma lam eOver,
    posPart_of_nonneg heOver, negPart_of_nonneg heOver, mul_zero, add_zero]
  have h_pos_bound : posPart e ≤ eOver := max_le heOver he_hi
  have h_pos_le : (tau * gamma - lam) * posPart e ≤ (tau * gamma - lam) * eOver :=
    mul_le_mul_of_nonneg_left h_pos_bound (sub_nonneg.mpr h_lam)
  have h_neg_le : (lam - gamma / rho) * negPart e ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (negPart_nonneg e)
  refine ⟨by linarith, fun h_strict h_ne ↦ ?_⟩
  have h_lt_hi : e < eOver := lt_of_le_of_ne he_hi h_ne
  rcases lt_or_ge e 0 with he0 | he0
  · rw [posPart_of_nonpos (le_of_lt he0), negPart_of_nonpos (le_of_lt he0), mul_zero, zero_add]
    have h1 : (lam - gamma / rho) * -e < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (neg_pos.mpr he0)
    have h2 : 0 ≤ (tau * gamma - lam) * eOver :=
      mul_nonneg (sub_nonneg.mpr h_lam) heOver
    linarith
  · rw [posPart_of_nonneg he0, negPart_of_nonneg he0, mul_zero, add_zero]
    exact mul_lt_mul_of_pos_left h_lt_hi (sub_pos.mpr h_strict)

/-! ### Individual and Aggregated Inverse Marginal Utilities -/

/-- Clipped individual inverse marginal utility
$f_{tk}(\pi) := \max(0, \min(L_{tk}^{-1}(\pi), \overline{d}_k))$ for device $k$ at price $\pi$. -/
def invMarginalUtility {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (k : Fin K) (pi : ℝ) : ℝ :=
  max 0 (min (LInv k pi) (dBar k))

/-- Aggregated inverse marginal utility $f_t(\pi) := \sum_{k=1}^K f_{tk}(\pi)$. -/
def aggInvMarginalUtility {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (pi : ℝ) : ℝ :=
  ∑ k, invMarginalUtility LInv dBar k pi

/-- Generalized right-inverse $f_t^{-1}$ of the aggregated inverse marginal utility $f_t$, defined
via `Function.invFun`. -/
noncomputable def aggInvMarginalUtilityInv {K : ℕ} (LInv : Fin K → ℝ → ℝ)
    (dBar : Fin K → ℝ) (y : ℝ) : ℝ :=
  Function.invFun (aggInvMarginalUtility LInv dBar) y

/-- Unfolding definition of `invMarginalUtility`. -/
theorem invMarginalUtility_def {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (k : Fin K) (pi : ℝ) :
    invMarginalUtility LInv dBar k pi = max 0 (min (LInv k pi) (dBar k)) := by rfl

/-- Unfolding definition of `aggInvMarginalUtility`. -/
theorem aggInvMarginalUtility_def {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (pi : ℝ) :
    aggInvMarginalUtility LInv dBar pi = ∑ k, invMarginalUtility LInv dBar k pi := by rfl

/-- Unfolding definition of `aggInvMarginalUtilityInv`. -/
theorem aggInvMarginalUtilityInv_def {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ) (y : ℝ) :
    aggInvMarginalUtilityInv LInv dBar y =
      Function.invFun (aggInvMarginalUtility LInv dBar) y := by rfl

/-- The clipped inverse marginal utility $f_{tk}(\pi)$ is always non-negative. -/
theorem invMarginalUtility_nonneg {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (k : Fin K) (pi : ℝ) :
    0 ≤ invMarginalUtility LInv dBar k pi :=
  le_max_left 0 _

/-- For $\overline{d}_k \ge 0$, the clipped inverse marginal utility $f_{tk}(\pi)$ lies in
$[0, \overline{d}_k]$. -/
theorem invMarginalUtility_mem_Icc {K : ℕ} (LInv : Fin K → ℝ → ℝ) {dBar : Fin K → ℝ}
    {k : Fin K} (hdBar : 0 ≤ dBar k) (pi : ℝ) :
    invMarginalUtility LInv dBar k pi ∈ Set.Icc 0 (dBar k) :=
  ⟨le_max_left 0 _, max_le hdBar (min_le_right _ _)⟩

/-- For $\overline{d} \succeq 0$, the vector $(f_{tk}(\pi))_{k=1}^K$ lies in the feasible
consumption set $\mathcal{D}$. -/
theorem invMarginalUtility_mem_consumptionSet {K : ℕ} (LInv : Fin K → ℝ → ℝ)
    {dBar : Fin K → ℝ} (hdBar : ∀ k, 0 ≤ dBar k) (pi : ℝ) :
    (fun k ↦ invMarginalUtility LInv dBar k pi) ∈ consumptionSet dBar :=
  fun k ↦ invMarginalUtility_mem_Icc LInv (hdBar k) pi

/-- The aggregated inverse marginal utility $f_t(\pi)$ is always non-negative. -/
theorem aggInvMarginalUtility_nonneg {K : ℕ} (LInv : Fin K → ℝ → ℝ) (dBar : Fin K → ℝ)
    (pi : ℝ) :
    0 ≤ aggInvMarginalUtility LInv dBar pi :=
  Finset.sum_nonneg fun k _ ↦ invMarginalUtility_nonneg LInv dBar k pi

/-- If $L_{tk}^{-1}$ is antitone, then $f_{tk}$ is antitone. -/
theorem antitone_invMarginalUtility {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {k : Fin K} (hAnti : Antitone (LInv k)) :
    Antitone (invMarginalUtility LInv dBar k) := by
  intro a b hab
  exact max_le_max le_rfl (min_le_min (hAnti hab) le_rfl)

/-- If $L_{tk}^{-1}$ is continuous, then $f_{tk}$ is continuous. -/
theorem continuous_invMarginalUtility {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {k : Fin K} (hCont : Continuous (LInv k)) :
    Continuous (invMarginalUtility LInv dBar k) :=
  continuous_const.max (hCont.min continuous_const)

/-- If every $L_{tk}^{-1}$ is antitone, then the aggregated inverse marginal utility $f_t$ is
antitone. -/
theorem antitone_aggInvMarginalUtility {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    (hAnti : ∀ k, Antitone (LInv k)) :
    Antitone (aggInvMarginalUtility LInv dBar) := by
  intro a b hab
  exact Finset.sum_le_sum fun k _ ↦ antitone_invMarginalUtility dBar (hAnti k) hab

/-- If every $L_{tk}^{-1}$ is continuous, then the aggregated inverse marginal utility $f_t$ is
continuous. -/
theorem continuous_aggInvMarginalUtility {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    (hCont : ∀ k, Continuous (LInv k)) :
    Continuous (aggInvMarginalUtility LInv dBar) :=
  continuous_finsetSum _ fun k _ ↦ continuous_invMarginalUtility dBar (hCont k)

/-- Antitone Sum Lemma: because each $f_{tk}$ is antitone in the price, if
$f_t(\lambda_1) = f_t(\lambda_2)$, then $f_{tk}(\lambda_1) = f_{tk}(\lambda_2)$ for every device
$k$. -/
theorem invMarginalUtility_eq_of_aggInvMarginalUtility_eq {K : ℕ} {LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} (hAnti : ∀ k, Antitone (LInv k)) {lam₁ lam₂ : ℝ}
    (hEq : aggInvMarginalUtility LInv dBar lam₁ = aggInvMarginalUtility LInv dBar lam₂)
    (k : Fin K) :
    invMarginalUtility LInv dBar k lam₁ = invMarginalUtility LInv dBar k lam₂ := by
  rcases le_total lam₁ lam₂ with hle | hle
  · have h_le : ∀ i ∈ (Finset.univ : Finset (Fin K)),
        invMarginalUtility LInv dBar i lam₂ ≤ invMarginalUtility LInv dBar i lam₁ :=
      fun i _ ↦ antitone_invMarginalUtility dBar (hAnti i) hle
    exact ((Finset.sum_eq_sum_iff_of_le h_le).mp hEq.symm k (Finset.mem_univ k)).symm
  · have h_le : ∀ i ∈ (Finset.univ : Finset (Fin K)),
        invMarginalUtility LInv dBar i lam₁ ≤ invMarginalUtility LInv dBar i lam₂ :=
      fun i _ ↦ antitone_invMarginalUtility dBar (hAnti i) hle
    exact (Finset.sum_eq_sum_iff_of_le h_le).mp hEq k (Finset.mem_univ k)

/-- Intermediate Value Theorem for the aggregated inverse marginal utility $f_t$: for $a \le b$ and
any target consumption $y \in [f_t(b), f_t(a)]$, there exists a price $\lambda \in [a, b]$ with
$f_t(\lambda) = y$. -/
theorem exists_aggInvMarginalUtility_eq_of_mem_Icc {K : ℕ} {LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} (hCont : ∀ k, Continuous (LInv k)) {a b y : ℝ}
    (hab : a ≤ b)
    (hy : y ∈ Set.Icc (aggInvMarginalUtility LInv dBar b) (aggInvMarginalUtility LInv dBar a)) :
    ∃ lam ∈ Set.Icc a b, aggInvMarginalUtility LInv dBar lam = y :=
  intermediate_value_Icc' hab (continuous_aggInvMarginalUtility dBar hCont).continuousOn hy

/-- Right-inverse property $f_t(f_t^{-1}(y)) = y$ on any interval $[f_t(b), f_t(a)]$ with
$a \le b$. -/
theorem aggInvMarginalUtility_aggInvMarginalUtilityInv {K : ℕ} {LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} (hCont : ∀ k, Continuous (LInv k)) {a b y : ℝ}
    (hab : a ≤ b)
    (hy : y ∈ Set.Icc (aggInvMarginalUtility LInv dBar b) (aggInvMarginalUtility LInv dBar a)) :
    aggInvMarginalUtility LInv dBar (aggInvMarginalUtilityInv LInv dBar y) = y := by
  rcases exists_aggInvMarginalUtility_eq_of_mem_Icc hCont hab hy with ⟨lam, _, hlam⟩
  exact Function.invFun_eq ⟨lam, hlam⟩

/-- Canonical well-definedness of $f_{tk}(f_t^{-1}(f_t(\lambda))) = f_{tk}(\lambda)$ even on flat
regions of $f_t$. -/
theorem invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility {K : ℕ}
    {LInv : Fin K → ℝ → ℝ} {dBar : Fin K → ℝ} (hAnti : ∀ k, Antitone (LInv k))
    (lam : ℝ) (k : Fin K) :
    invMarginalUtility LInv dBar k
      (aggInvMarginalUtilityInv LInv dBar (aggInvMarginalUtility LInv dBar lam)) =
      invMarginalUtility LInv dBar k lam := by
  have hEq :
      aggInvMarginalUtility LInv dBar
        (aggInvMarginalUtilityInv LInv dBar (aggInvMarginalUtility LInv dBar lam)) =
        aggInvMarginalUtility LInv dBar lam :=
    Function.invFun_eq ⟨lam, rfl⟩
  exact invMarginalUtility_eq_of_aggInvMarginalUtility_eq hAnti hEq k

/-- The composite schedule $y \mapsto f_{tk}(f_t^{-1}(y))$ is monotone non-decreasing on
$[f_t(b), f_t(a)]$ for $a \le b$. -/
theorem monotoneOn_invMarginalUtility_comp_aggInvMarginalUtilityInv {K : ℕ}
    {LInv : Fin K → ℝ → ℝ} {dBar : Fin K → ℝ}
    (hAnti : ∀ k, Antitone (LInv k)) (hCont : ∀ k, Continuous (LInv k))
    {a b y₁ y₂ : ℝ} (hab : a ≤ b)
    (hy₁ : y₁ ∈ Set.Icc (aggInvMarginalUtility LInv dBar b) (aggInvMarginalUtility LInv dBar a))
    (hy₂ : y₂ ∈ Set.Icc (aggInvMarginalUtility LInv dBar b) (aggInvMarginalUtility LInv dBar a))
    (hy : y₁ ≤ y₂) (k : Fin K) :
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar y₁) ≤
      invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar y₂) := by
  set lam₁ := aggInvMarginalUtilityInv LInv dBar y₁
  set lam₂ := aggInvMarginalUtilityInv LInv dBar y₂
  have h1 : aggInvMarginalUtility LInv dBar lam₁ = y₁ :=
    aggInvMarginalUtility_aggInvMarginalUtilityInv hCont hab hy₁
  have h2 : aggInvMarginalUtility LInv dBar lam₂ = y₂ :=
    aggInvMarginalUtility_aggInvMarginalUtilityInv hCont hab hy₂
  rcases le_total lam₂ lam₁ with hlam | hlam
  · exact antitone_invMarginalUtility dBar (hAnti k) hlam
  · have h_agg_le : y₂ ≤ y₁ := by
      rw [← h1, ← h2]
      exact antitone_aggInvMarginalUtility dBar hAnti hlam
    have h_eq : aggInvMarginalUtility LInv dBar lam₁ = aggInvMarginalUtility LInv dBar lam₂ := by
      linarith
    exact le_of_eq (invMarginalUtility_eq_of_aggInvMarginalUtility_eq hAnti h_eq k)

/-- First-order concavity inequality: if $U_k$ has antitone derivative $L_k$ on
$[0, \overline{d}_k]$, then $U_k(d) - U_k(d^\ast) \le L_k(d^\ast)(d - d^\ast)$ for all
$d, d^\ast \in [0, \overline{d}_k]$. -/
theorem concave_first_order_le {U_k L_k : ℝ → ℝ} {dBar_k : ℝ}
    (hDeriv : ∀ x ∈ Set.Icc 0 dBar_k, HasDerivAt U_k (L_k x) x)
    (hAnti : Antitone L_k) {d dStar : ℝ}
    (hd : d ∈ Set.Icc 0 dBar_k) (hdStar : dStar ∈ Set.Icc 0 dBar_k) :
    U_k d - U_k dStar ≤ L_k dStar * (d - dStar) := by
  rcases lt_trichotomy d dStar with hlt | rfl | hgt
  · have hSub : Set.Icc d dStar ⊆ Set.Icc 0 dBar_k :=
      fun x hx ↦ ⟨le_trans hd.1 hx.1, le_trans hx.2 hdStar.2⟩
    have hContOn : ContinuousOn U_k (Set.Icc d dStar) :=
      fun x hx ↦ (hDeriv x (hSub hx)).continuousAt.continuousWithinAt
    have hDerivOn : ∀ x ∈ Set.Ioo d dStar, HasDerivAt U_k (L_k x) x :=
      fun x hx ↦ hDeriv x (hSub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    rcases exists_hasDerivAt_eq_slope U_k L_k hlt hContOn hDerivOn with ⟨c, hc, hslope⟩
    have h_diff_pos : 0 < dStar - d := sub_pos.mpr hlt
    have h_eq : U_k dStar - U_k d = L_k c * (dStar - d) :=
      (eq_div_iff (ne_of_gt h_diff_pos)).mp hslope |>.symm
    have h_le : L_k dStar * (dStar - d) ≤ L_k c * (dStar - d) :=
      mul_le_mul_of_nonneg_right (hAnti (le_of_lt hc.2)) (le_of_lt h_diff_pos)
    linarith
  · simp
  · have hSub : Set.Icc dStar d ⊆ Set.Icc 0 dBar_k :=
      fun x hx ↦ ⟨le_trans hdStar.1 hx.1, le_trans hx.2 hd.2⟩
    have hContOn : ContinuousOn U_k (Set.Icc dStar d) :=
      fun x hx ↦ (hDeriv x (hSub hx)).continuousAt.continuousWithinAt
    have hDerivOn : ∀ x ∈ Set.Ioo dStar d, HasDerivAt U_k (L_k x) x :=
      fun x hx ↦ hDeriv x (hSub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    rcases exists_hasDerivAt_eq_slope U_k L_k hgt hContOn hDerivOn with ⟨c, hc, hslope⟩
    have h_diff_pos : 0 < d - dStar := sub_pos.mpr hgt
    have h_eq : U_k d - U_k dStar = L_k c * (d - dStar) :=
      (eq_div_iff (ne_of_gt h_diff_pos)).mp hslope |>.symm
    have h_le : L_k c * (d - dStar) ≤ L_k dStar * (d - dStar) :=
      mul_le_mul_of_nonneg_right (hAnti (le_of_lt hc.1)) (le_of_lt h_diff_pos)
    linarith

/-- Strict first-order concavity inequality: if $U_k$ has strictly antitone derivative $L_k$ on
$[0, \overline{d}_k]$, then $U_k(d) - U_k(d^\ast) < L_k(d^\ast)(d - d^\ast)$ whenever
$d \ne d^\ast$ in $[0, \overline{d}_k]$. -/
theorem concave_first_order_lt {U_k L_k : ℝ → ℝ} {dBar_k : ℝ}
    (hDeriv : ∀ x ∈ Set.Icc 0 dBar_k, HasDerivAt U_k (L_k x) x)
    (hStrictAnti : StrictAnti L_k) {d dStar : ℝ}
    (hd : d ∈ Set.Icc 0 dBar_k) (hdStar : dStar ∈ Set.Icc 0 dBar_k) (hne : d ≠ dStar) :
    U_k d - U_k dStar < L_k dStar * (d - dStar) := by
  rcases lt_trichotomy d dStar with hlt | rfl | hgt
  · have hSub : Set.Icc d dStar ⊆ Set.Icc 0 dBar_k :=
      fun x hx ↦ ⟨le_trans hd.1 hx.1, le_trans hx.2 hdStar.2⟩
    have hContOn : ContinuousOn U_k (Set.Icc d dStar) :=
      fun x hx ↦ (hDeriv x (hSub hx)).continuousAt.continuousWithinAt
    have hDerivOn : ∀ x ∈ Set.Ioo d dStar, HasDerivAt U_k (L_k x) x :=
      fun x hx ↦ hDeriv x (hSub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    rcases exists_hasDerivAt_eq_slope U_k L_k hlt hContOn hDerivOn with ⟨c, hc, hslope⟩
    have h_diff_pos : 0 < dStar - d := sub_pos.mpr hlt
    have h_eq : U_k dStar - U_k d = L_k c * (dStar - d) :=
      (eq_div_iff (ne_of_gt h_diff_pos)).mp hslope |>.symm
    have h_lt : L_k dStar * (dStar - d) < L_k c * (dStar - d) :=
      mul_lt_mul_of_pos_right (hStrictAnti hc.2) h_diff_pos
    linarith
  · exact absurd rfl hne
  · have hSub : Set.Icc dStar d ⊆ Set.Icc 0 dBar_k :=
      fun x hx ↦ ⟨le_trans hdStar.1 hx.1, le_trans hx.2 hd.2⟩
    have hContOn : ContinuousOn U_k (Set.Icc dStar d) :=
      fun x hx ↦ (hDeriv x (hSub hx)).continuousAt.continuousWithinAt
    have hDerivOn : ∀ x ∈ Set.Ioo dStar d, HasDerivAt U_k (L_k x) x :=
      fun x hx ↦ hDeriv x (hSub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    rcases exists_hasDerivAt_eq_slope U_k L_k hgt hContOn hDerivOn with ⟨c, hc, hslope⟩
    have h_diff_pos : 0 < d - dStar := sub_pos.mpr hgt
    have h_eq : U_k d - U_k dStar = L_k c * (d - dStar) :=
      (eq_div_iff (ne_of_gt h_diff_pos)).mp hslope |>.symm
    have h_lt : L_k c * (d - dStar) < L_k dStar * (d - dStar) :=
      mul_lt_mul_of_pos_right (hStrictAnti hc.1) h_diff_pos
    linarith

/-- Helper: KKT boundary sign inequality
$(L_k(f_{tk}(\lambda)) - \lambda)(d - f_{tk}(\lambda)) \le 0$ for any
$d \in [0, \overline{d}_k]$. -/
private lemma marginal_sub_lam_mul_nonpos {K : ℕ} {L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {k : Fin K} (hdBar : 0 ≤ dBar k)
    (hAnti : Antitone (L k)) (hRightInv : Function.RightInverse (LInv k) (L k))
    (lam : ℝ) {d : ℝ} (hd : d ∈ Set.Icc 0 (dBar k)) :
    L k (invMarginalUtility LInv dBar k lam) * (d - invMarginalUtility LInv dBar k lam) ≤
      lam * (d - invMarginalUtility LInv dBar k lam) := by
  rcases le_total (LInv k lam) 0 with h_lo | h_lo
  · have h_inv : invMarginalUtility LInv dBar k lam = 0 := by
      rw [invMarginalUtility_def, min_eq_left (le_trans h_lo hdBar), max_eq_left h_lo]
    rw [h_inv, sub_zero]
    have hL : L k 0 ≤ lam := by
      calc
        L k 0 ≤ L k (LInv k lam) := hAnti h_lo
        _ = lam := hRightInv lam
    exact mul_le_mul_of_nonneg_right hL hd.1
  · rcases le_total (LInv k lam) (dBar k) with h_hi | h_hi
    · have h_inv : invMarginalUtility LInv dBar k lam = LInv k lam := by
        rw [invMarginalUtility_def, min_eq_left h_hi, max_eq_right h_lo]
      rw [h_inv, hRightInv lam]
    · have h_inv : invMarginalUtility LInv dBar k lam = dBar k := by
        rw [invMarginalUtility_def, min_eq_right h_hi, max_eq_right hdBar]
      rw [h_inv]
      have hL : lam ≤ L k (dBar k) := by
        calc
          lam = L k (LInv k lam) := (hRightInv lam).symm
          _ ≤ L k (dBar k) := hAnti h_hi
      have h_diff_nonpos : d - dBar k ≤ 0 := sub_nonpos.mpr hd.2
      nlinarith

/-- Single-device concave utility maximization: $d^\ast_k = f_{tk}(\lambda)$ maximizes
$U_k(d_k) - \lambda d_k$ over $d_k \in [0, \overline{d}_k]$. -/
theorem device_utility_sub_linear_le_invMarginalUtility {K : ℕ}
    {U L LInv : Fin K → ℝ → ℝ} {dBar : Fin K → ℝ} {k : Fin K}
    (hdBar : 0 ≤ dBar k)
    (hDeriv : ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hAnti : Antitone (L k))
    (hRightInv : Function.RightInverse (LInv k) (L k))
    (lam : ℝ) {d : ℝ} (hd : d ∈ Set.Icc 0 (dBar k)) :
    U k d - lam * d ≤
      U k (invMarginalUtility LInv dBar k lam) - lam * invMarginalUtility LInv dBar k lam := by
  have hdStar : invMarginalUtility LInv dBar k lam ∈ Set.Icc 0 (dBar k) :=
    invMarginalUtility_mem_Icc LInv hdBar lam
  have h1 := concave_first_order_le hDeriv hAnti hd hdStar
  have h2 := marginal_sub_lam_mul_nonpos hdBar hAnti hRightInv lam hd
  linarith

/-- Strict single-device concave utility maximization: when $L_k$ is strictly antitone,
$d^\ast_k = f_{tk}(\lambda)$ is the unique maximizer of $U_k(d_k) - \lambda d_k$ on
$[0, \overline{d}_k]$. -/
theorem device_utility_sub_linear_lt_invMarginalUtility {K : ℕ}
    {U L LInv : Fin K → ℝ → ℝ} {dBar : Fin K → ℝ} {k : Fin K}
    (hdBar : 0 ≤ dBar k)
    (hDeriv : ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hStrictAnti : StrictAnti (L k))
    (hRightInv : Function.RightInverse (LInv k) (L k))
    (lam : ℝ) {d : ℝ} (hd : d ∈ Set.Icc 0 (dBar k))
    (hne : d ≠ invMarginalUtility LInv dBar k lam) :
    U k d - lam * d <
      U k (invMarginalUtility LInv dBar k lam) - lam * invMarginalUtility LInv dBar k lam := by
  have hdStar : invMarginalUtility LInv dBar k lam ∈ Set.Icc 0 (dBar k) :=
    invMarginalUtility_mem_Icc LInv hdBar lam
  have h1 := concave_first_order_lt hDeriv hStrictAnti hd hdStar hne
  have h2 := marginal_sub_lam_mul_nonpos hdBar hStrictAnti.antitone hRightInv lam hd
  linarith

/-- If $L_k$ is antitone and $L_k^{-1}$ is a right inverse of $L_k$, then $L_k^{-1}$ is antitone. -/
theorem antitone_of_antitone_rightInverse {f g : ℝ → ℝ}
    (hf : Antitone f) (hfg : Function.RightInverse g f) :
    Antitone g := by
  intro x y hxy
  by_contra! hlt
  have h1 : f (g y) ≤ f (g x) := hf (le_of_lt hlt)
  rw [hfg y, hfg x] at h1
  have h2 : x = y := le_antisymm hxy h1
  subst h2
  exact lt_irrefl _ hlt

/-! ### Appendix B Theorem 3: Prosumer Consumption Decision Without Storage -/

/-- Optimal device consumption schedule $d^\ast_{tk}(g_t)$ for a prosumer without storage
($\overline{e} = \underline{e} = 0$) under NEM X tariff parameters $(\pi^+, \pi^-)$, partitioned
by the thresholds $\Delta^+ = f_t(\pi^+)$ and $\Delta^- = f_t(\pi^-)$. -/
noncomputable def noStorageOptDeviceConsumption {K : ℕ} (LInv : Fin K → ℝ → ℝ)
    (dBar : Fin K → ℝ) (piPlus piMinus g : ℝ) (k : Fin K) : ℝ :=
  if g < aggInvMarginalUtility LInv dBar piPlus then
    invMarginalUtility LInv dBar k piPlus
  else if g ≤ aggInvMarginalUtility LInv dBar piMinus then
    invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
  else
    invMarginalUtility LInv dBar k piMinus

/-- Unfolding definition of `noStorageOptDeviceConsumption`. -/
theorem noStorageOptDeviceConsumption_def {K : ℕ} (LInv : Fin K → ℝ → ℝ)
    (dBar : Fin K → ℝ) (piPlus piMinus g : ℝ) (k : Fin K) :
    noStorageOptDeviceConsumption LInv dBar piPlus piMinus g k =
      if g < aggInvMarginalUtility LInv dBar piPlus then
        invMarginalUtility LInv dBar k piPlus
      else if g ≤ aggInvMarginalUtility LInv dBar piMinus then
        invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g)
      else
        invMarginalUtility LInv dBar k piMinus := by rfl

/-- The no-storage optimal consumption schedule lies in the feasible consumption set $\mathcal{D}$
whenever $\overline{d} \succeq 0$. -/
theorem thm_OptD_mem_consumptionSet {K : ℕ} (LInv : Fin K → ℝ → ℝ)
    {dBar : Fin K → ℝ} (hdBar : ∀ k, 0 ≤ dBar k) (piPlus piMinus g : ℝ) :
    noStorageOptDeviceConsumption LInv dBar piPlus piMinus g ∈ consumptionSet dBar := by
  intro k
  simp only [noStorageOptDeviceConsumption]
  split_ifs
  · exact invMarginalUtility_mem_Icc LInv (hdBar k) piPlus
  · exact invMarginalUtility_mem_Icc LInv (hdBar k) (aggInvMarginalUtilityInv LInv dBar g)
  · exact invMarginalUtility_mem_Icc LInv (hdBar k) piMinus

/-- Total consumption $\mathbf{1}^\top d^\ast(g)$ of the no-storage optimal consumption schedule
equals $f_t(\pi^+)$ in the net-consumption zone, $g$ in the net-zero zone, and $f_t(\pi^-)$ in
the net-producing zone. -/
theorem thm_OptD_totalConsumption {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus : ℝ} (hCont : ∀ k, Continuous (LInv k)) (hPi : piMinus ≤ piPlus)
    (g : ℝ) :
    totalConsumption (noStorageOptDeviceConsumption LInv dBar piPlus piMinus g) =
      if g < aggInvMarginalUtility LInv dBar piPlus then
        aggInvMarginalUtility LInv dBar piPlus
      else if g ≤ aggInvMarginalUtility LInv dBar piMinus then
        g
      else
        aggInvMarginalUtility LInv dBar piMinus := by
  simp only [totalConsumption_def, noStorageOptDeviceConsumption]
  split_ifs with h1 h2
  · rfl
  · exact aggInvMarginalUtility_aggInvMarginalUtilityInv hCont hPi ⟨not_lt.mp h1, h2⟩
  · rfl

/-- Net consumption $z^\ast(g) = \mathbf{1}^\top d^\ast(g) - g$ of the no-storage optimal
consumption schedule exhibits the two-threshold three-zone piecewise-linear structure. -/
theorem thm_OptD_netConsumption {K : ℕ} {LInv : Fin K → ℝ → ℝ} (dBar : Fin K → ℝ)
    {piPlus piMinus : ℝ} (hCont : ∀ k, Continuous (LInv k)) (hPi : piMinus ≤ piPlus)
    (g : ℝ) :
    netConsumption (noStorageOptDeviceConsumption LInv dBar piPlus piMinus g) 0 g =
      if g < aggInvMarginalUtility LInv dBar piPlus then
        aggInvMarginalUtility LInv dBar piPlus - g
      else if g ≤ aggInvMarginalUtility LInv dBar piMinus then
        0
      else
        aggInvMarginalUtility LInv dBar piMinus - g := by
  rw [netConsumption_def, add_zero, thm_OptD_totalConsumption dBar hCont hPi g]
  split_ifs <;> ring

/-- Helper: existence of a shadow price $\lambda \in [\pi^-, \pi^+]$ certifying the no-storage
optimal consumption schedule via the Lagrangian decomposition. -/
private lemma exists_shadow_price_noStorageOpt {K : ℕ} {L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus : ℝ}
    (hAnti : ∀ k, Antitone (L k))
    (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k))
    (hPi : piMinus ≤ piPlus) (g : ℝ) :
    ∃ lam ∈ Set.Icc piMinus piPlus,
      (∀ k, noStorageOptDeviceConsumption LInv dBar piPlus piMinus g k =
        invMarginalUtility LInv dBar k lam) ∧
      nemPayment piPlus piMinus 0
        (netConsumption (noStorageOptDeviceConsumption LInv dBar piPlus piMinus g) 0 g) -
        lam *
          netConsumption (noStorageOptDeviceConsumption LInv dBar piPlus piMinus g) 0 g = 0 := by
  have hAntiInv : ∀ k, Antitone (LInv k) :=
    fun k ↦ antitone_of_antitone_rightInverse (hAnti k) (hRightInv k)
  by_cases h1 : g < aggInvMarginalUtility LInv dBar piPlus
  · refine ⟨piPlus, ⟨hPi, le_rfl⟩, fun k ↦ by simp [noStorageOptDeviceConsumption, h1], ?_⟩
    have hz :
        0 ≤ netConsumption (noStorageOptDeviceConsumption LInv dBar piPlus piMinus g) 0 g := by
      have hnet := thm_OptD_netConsumption dBar hCont hPi g
      simp only [h1, ↓reduceIte] at hnet
      linarith
    exact nemPayment_sub_piPlus_mul_eq_zero_of_nonneg piPlus piMinus hz
  · by_cases h2 : g ≤ aggInvMarginalUtility LInv dBar piMinus
    · rcases exists_aggInvMarginalUtility_eq_of_mem_Icc hCont hPi ⟨not_lt.mp h1, h2⟩ with
        ⟨lam, hlam_mem, hlam_eq⟩
      refine ⟨lam, hlam_mem, fun k ↦ ?_, ?_⟩
      · have h_eval :
            noStorageOptDeviceConsumption LInv dBar piPlus piMinus g k =
              invMarginalUtility LInv dBar k (aggInvMarginalUtilityInv LInv dBar g) := by
          simp [noStorageOptDeviceConsumption, h1, h2]
        rw [h_eval, ← hlam_eq]
        exact invMarginalUtility_aggInvMarginalUtilityInv_aggInvMarginalUtility hAntiInv lam k
      · have hz :
            netConsumption (noStorageOptDeviceConsumption LInv dBar piPlus piMinus g) 0 g = 0 := by
          have hnet := thm_OptD_netConsumption dBar hCont hPi g
          simp only [h1, h2, ↓reduceIte] at hnet
          exact hnet
        exact nemPayment_sub_lam_mul_eq_zero_of_zero piPlus piMinus lam hz
    · refine ⟨piMinus, ⟨le_rfl, hPi⟩, fun k ↦ by simp [noStorageOptDeviceConsumption, h1, h2], ?_⟩
      have hz :
          netConsumption (noStorageOptDeviceConsumption LInv dBar piPlus piMinus g) 0 g ≤ 0 := by
        have hnet := thm_OptD_netConsumption dBar hCont hPi g
        simp only [h1, h2, ↓reduceIte] at hnet
        linarith
      exact nemPayment_sub_piMinus_mul_eq_zero_of_nonpos piPlus piMinus hz

/-- Global optimality of the two-threshold three-zone prosumer consumption decision without storage
($\overline{e} = \underline{e} = 0$) under $\pi^- \le \pi^+$: for every feasible consumption bundle
$d \in \mathcal{D}$, `noStorageOptDeviceConsumption` maximizes the prosumer surplus
$S_\pi^{\mathrm{NEM}}(d, 0; g)$. -/
theorem thm_OptD_maximizes_surplus {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus : ℝ} (piZero : ℝ)
    (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hAnti : ∀ k, Antitone (L k))
    (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k))
    (hPi : piMinus ≤ piPlus) (g : ℝ)
    {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar) :
    prosumerSurplus U piPlus piMinus piZero d 0 g ≤
      prosumerSurplus U piPlus piMinus piZero
        (noStorageOptDeviceConsumption LInv dBar piPlus piMinus g) 0 g := by
  rcases exists_shadow_price_noStorageOpt hAnti hRightInv hCont hPi g with
    ⟨lam, hlam_mem, hdStar_eq, h_nem_star⟩
  set dStar := noStorageOptDeviceConsumption LInv dBar piPlus piMinus g
  have h_decomp : ∀ d' : Fin K → ℝ,
      prosumerSurplus U piPlus piMinus piZero d' 0 g =
        (∑ k, (U k (d' k) - lam * d' k)) -
          (nemPayment piPlus piMinus 0 (netConsumption d' 0 g) - lam * netConsumption d' 0 g) +
          lam * g - piZero := by
    intro d'
    simp only [prosumerSurplus_def, totalUtility_def, nemPayment_def, netConsumption_def,
      totalConsumption_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [h_decomp d, h_decomp dStar, h_nem_star]
  have h_sum_le :
      (∑ k, (U k (d k) - lam * d k)) ≤ ∑ k, (U k (dStar k) - lam * dStar k) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hdStar_eq k]
    exact device_utility_sub_linear_le_invMarginalUtility (hdBar k) (hDeriv k) (hAnti k)
      (hRightInv k) lam (hd k)
  have h_nem_nonneg :
      0 ≤ nemPayment piPlus piMinus 0 (netConsumption d 0 g) - lam * netConsumption d 0 g :=
    lam_mul_le_nemPayment hlam_mem.1 hlam_mem.2 (netConsumption d 0 g)
  linarith

/-- Strict uniqueness of the no-storage optimal consumption schedule under strictly concave device
utilities (`StrictAnti (L k)`). -/
theorem thm_OptD_unique_maximizer {K : ℕ} {U L LInv : Fin K → ℝ → ℝ}
    {dBar : Fin K → ℝ} {piPlus piMinus : ℝ} (piZero : ℝ)
    (hdBar : ∀ k, 0 ≤ dBar k)
    (hDeriv : ∀ k, ∀ x ∈ Set.Icc 0 (dBar k), HasDerivAt (U k) (L k x) x)
    (hStrictAnti : ∀ k, StrictAnti (L k))
    (hRightInv : ∀ k, Function.RightInverse (LInv k) (L k))
    (hCont : ∀ k, Continuous (LInv k))
    (hPi : piMinus ≤ piPlus) (g : ℝ)
    {d : Fin K → ℝ} (hd : d ∈ consumptionSet dBar)
    (hne : d ≠ noStorageOptDeviceConsumption LInv dBar piPlus piMinus g) :
    prosumerSurplus U piPlus piMinus piZero d 0 g <
      prosumerSurplus U piPlus piMinus piZero
        (noStorageOptDeviceConsumption LInv dBar piPlus piMinus g) 0 g := by
  have hAnti : ∀ k, Antitone (L k) := fun k ↦ (hStrictAnti k).antitone
  rcases exists_shadow_price_noStorageOpt hAnti hRightInv hCont hPi g with
    ⟨lam, hlam_mem, hdStar_eq, h_nem_star⟩
  set dStar := noStorageOptDeviceConsumption LInv dBar piPlus piMinus g
  have h_decomp : ∀ d' : Fin K → ℝ,
      prosumerSurplus U piPlus piMinus piZero d' 0 g =
        (∑ k, (U k (d' k) - lam * d' k)) -
          (nemPayment piPlus piMinus 0 (netConsumption d' 0 g) - lam * netConsumption d' 0 g) +
          lam * g - piZero := by
    intro d'
    simp only [prosumerSurplus_def, totalUtility_def, nemPayment_def, netConsumption_def,
      totalConsumption_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [h_decomp d, h_decomp dStar, h_nem_star]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, d k₀ ≠ dStar k₀ := Function.ne_iff.mp hne
  have h_sum_lt :
      (∑ k, (U k (d k) - lam * d k)) < ∑ k, (U k (dStar k) - lam * dStar k) := by
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · rw [hdStar_eq k]
      exact device_utility_sub_linear_le_invMarginalUtility (hdBar k) (hDeriv k) (hAnti k)
        (hRightInv k) lam (hd k)
    · rw [hdStar_eq k₀]
      exact device_utility_sub_linear_lt_invMarginalUtility (hdBar k₀) (hDeriv k₀)
        (hStrictAnti k₀) (hRightInv k₀) lam (hd k₀) (by rwa [← hdStar_eq k₀])
  have h_nem_nonneg :
      0 ≤ nemPayment piPlus piMinus 0 (netConsumption d 0 g) - lam * netConsumption d 0 g :=
    lam_mul_le_nemPayment hlam_mem.1 hlam_mem.2 (netConsumption d 0 g)
  linarith

/-! ### Section V Quadratic Saturating Concave Utility -/

/-- Quadratic saturating concave utility function
$U_{tk}(d) = \alpha d - \frac{1}{2}\beta d^2$ for $d \le \alpha / \beta$ and
$\alpha^2 / (2\beta)$ for $d > \alpha / \beta$. -/
noncomputable def quadUtility (alpha beta d : ℝ) : ℝ :=
  if d ≤ alpha / beta then alpha * d - (1 / 2) * beta * d ^ 2 else alpha ^ 2 / (2 * beta)

/-- Linear marginal utility $L_{tk}(d) = \alpha - \beta d$ on the unsaturated domain
$d \le \alpha / \beta$. -/
def quadMarginalUtility (alpha beta d : ℝ) : ℝ := alpha - beta * d

/-- Inverse marginal utility $L_{tk}^{-1}(\pi) = (\alpha - \pi) / \beta$ for the quadratic utility
model. -/
noncomputable def quadMarginalUtilityInv (alpha beta pi : ℝ) : ℝ := (alpha - pi) / beta

/-- Unfolding definition of `quadUtility`. -/
theorem quadUtility_def (alpha beta d : ℝ) :
    quadUtility alpha beta d =
      if d ≤ alpha / beta then alpha * d - (1 / 2) * beta * d ^ 2
      else alpha ^ 2 / (2 * beta) := by rfl

/-- Unfolding definition of `quadMarginalUtility`. -/
theorem quadMarginalUtility_def (alpha beta d : ℝ) :
    quadMarginalUtility alpha beta d = alpha - beta * d := by rfl

/-- Unfolding definition of `quadMarginalUtilityInv`. -/
theorem quadMarginalUtilityInv_def (alpha beta pi : ℝ) :
    quadMarginalUtilityInv alpha beta pi = (alpha - pi) / beta := by rfl

/-- Helper: derivative of the quadratic polynomial $\alpha x - \frac{1}{2}\beta x^2$ at any $d$. -/
private lemma hasDerivAt_quadPoly (alpha beta d : ℝ) :
    HasDerivAt (fun x : ℝ ↦ alpha * x - (1 / 2) * beta * x ^ 2)
      (quadMarginalUtility alpha beta d) d := by
  have h1 : HasDerivAt (fun x : ℝ ↦ alpha * x) (alpha * 1) d :=
    (hasDerivAt_id d).const_mul alpha
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * beta * x ^ 2)
      ((1 / 2) * beta * ((2 : ℕ) * d ^ (2 - 1))) d :=
    (hasDerivAt_pow 2 d).const_mul ((1 / 2) * beta)
  convert h1.sub h2 using 1
  simp only [quadMarginalUtility, Nat.cast_ofNat]
  ring

/-- The quadratic saturating utility `quadUtility alpha beta` has derivative
`quadMarginalUtility alpha beta d` at every $d \in [0, \overline{d}]$ whenever $\beta > 0$ and
$\overline{d} \le \alpha / \beta$. -/
theorem hasDerivAt_quadUtility {alpha beta dBar d : ℝ}
    (hbeta : 0 < beta) (hdBar : dBar ≤ alpha / beta) (hd : d ∈ Set.Icc 0 dBar) :
    HasDerivAt (quadUtility alpha beta) (quadMarginalUtility alpha beta d) d := by
  have hd_le : d ≤ alpha / beta := le_trans hd.2 hdBar
  have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
  have h_left :
      HasDerivWithinAt (quadUtility alpha beta)
        (quadMarginalUtility alpha beta d) (Set.Iic (alpha / beta)) d := by
    refine (hasDerivAt_quadPoly alpha beta d).hasDerivWithinAt.congr
      (fun x (hx : x ≤ alpha / beta) ↦ by simp [quadUtility, hx])
      (by simp [quadUtility, hd_le])
  rcases lt_or_eq_of_le hd_le with hlt | rfl
  · exact h_left.hasDerivAt (Iic_mem_nhds hlt)
  · have h_zero : quadMarginalUtility alpha beta (alpha / beta) = 0 := by
      rw [quadMarginalUtility_def, mul_div_cancel₀ alpha hbeta_ne, sub_self]
    have h_val :
        alpha * (alpha / beta) - (1 / 2) * beta * (alpha / beta) ^ 2 =
          alpha ^ 2 / (2 * beta) := by
      field_simp [hbeta_ne]
      ring
    have h_right :
        HasDerivWithinAt (quadUtility alpha beta)
          (quadMarginalUtility alpha beta (alpha / beta)) (Set.Ici (alpha / beta))
          (alpha / beta) := by
      rw [h_zero]
      refine (hasDerivAt_const (alpha / beta) (alpha ^ 2 / (2 * beta))).hasDerivWithinAt.congr
        (fun x hx ↦ ?_) ?_
      · simp only [quadUtility]
        split_ifs with hle
        · have hx_eq : x = alpha / beta := le_antisymm hle hx
          rw [hx_eq, h_val]
        · rfl
      · simp only [quadUtility, le_refl, ↓reduceIte]
        exact h_val
    have h_union := h_left.union h_right
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h_union
    exact h_union

/-- For $\beta > 0$, the quadratic marginal utility $L(d) = \alpha - \beta d$ is strictly
antitone. -/
theorem strictAnti_quadMarginalUtility (alpha : ℝ) {beta : ℝ} (hbeta : 0 < beta) :
    StrictAnti (quadMarginalUtility alpha beta) := by
  intro x y hxy
  simp only [quadMarginalUtility_def]
  have : beta * x < beta * y := mul_lt_mul_of_pos_left hxy hbeta
  linarith

/-- For $\beta > 0$, the inverse marginal utility $L^{-1}(\pi) = (\alpha - \pi) / \beta$ is
antitone. -/
theorem antitone_quadMarginalUtilityInv (alpha : ℝ) {beta : ℝ} (hbeta : 0 < beta) :
    Antitone (quadMarginalUtilityInv alpha beta) := by
  intro x y hxy
  simp only [quadMarginalUtilityInv_def]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hbeta)

/-- The inverse marginal utility $L^{-1}(\pi) = (\alpha - \pi) / \beta$ is continuous. -/
theorem continuous_quadMarginalUtilityInv (alpha beta : ℝ) :
    Continuous (quadMarginalUtilityInv alpha beta) :=
  (continuous_const.sub continuous_id).div_const beta

/-- For $\beta \ne 0$, `quadMarginalUtilityInv` is a left inverse of `quadMarginalUtility`. -/
theorem leftInverse_quadMarginalUtilityInv (alpha : ℝ) {beta : ℝ} (hbeta : beta ≠ 0) :
    Function.LeftInverse (quadMarginalUtilityInv alpha beta)
      (quadMarginalUtility alpha beta) := by
  intro d
  simp only [quadMarginalUtilityInv_def, quadMarginalUtility_def]
  field_simp [hbeta]
  ring

/-- For $\beta \ne 0$, `quadMarginalUtilityInv` is a right inverse of `quadMarginalUtility`. -/
theorem rightInverse_quadMarginalUtilityInv (alpha : ℝ) {beta : ℝ} (hbeta : beta ≠ 0) :
    Function.RightInverse (quadMarginalUtilityInv alpha beta)
      (quadMarginalUtility alpha beta) := by
  intro pi
  simp only [quadMarginalUtilityInv_def, quadMarginalUtility_def]
  field_simp [hbeta]
  ring

/-- Global derivative of `quadUtility`: for $\beta > 0$, `quadUtility alpha beta` is differentiable
at every $d \in \mathbb{R}$ with continuous non-negative antitone derivative
$\max(0, \alpha - \beta d)$, including across the saturation point $\alpha / \beta$. -/
theorem hasDerivAt_quadUtility_univ (alpha : ℝ) {beta : ℝ} (hbeta : 0 < beta) (d : ℝ) :
    HasDerivAt (quadUtility alpha beta) (max 0 (quadMarginalUtility alpha beta d)) d := by
  rcases le_or_gt d (alpha / beta) with hd_le | hd_gt
  · have h_nonneg : 0 ≤ quadMarginalUtility alpha beta d := by
      rw [quadMarginalUtility_def]
      have : d * beta ≤ alpha := (le_div_iff₀ hbeta).mp hd_le
      linarith
    rw [max_eq_right h_nonneg]
    have h_left :
        HasDerivWithinAt (quadUtility alpha beta)
          (quadMarginalUtility alpha beta d) (Set.Iic (alpha / beta)) d :=
      (hasDerivAt_quadPoly alpha beta d).hasDerivWithinAt.congr
        (fun x (hx : x ≤ alpha / beta) ↦ by simp [quadUtility, hx])
        (by simp [quadUtility, hd_le])
    rcases lt_or_eq_of_le hd_le with hlt | rfl
    · exact h_left.hasDerivAt (Iic_mem_nhds hlt)
    · have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
      have h_zero : quadMarginalUtility alpha beta (alpha / beta) = 0 := by
        rw [quadMarginalUtility_def, mul_div_cancel₀ alpha hbeta_ne, sub_self]
      have h_val :
          alpha * (alpha / beta) - (1 / 2) * beta * (alpha / beta) ^ 2 =
            alpha ^ 2 / (2 * beta) := by
        field_simp [hbeta_ne]; ring
      have h_right :
          HasDerivWithinAt (quadUtility alpha beta)
            (quadMarginalUtility alpha beta (alpha / beta)) (Set.Ici (alpha / beta))
            (alpha / beta) := by
        rw [h_zero]
        refine (hasDerivAt_const (alpha / beta) (alpha ^ 2 / (2 * beta))).hasDerivWithinAt.congr
          (fun x hx ↦ ?_) ?_
        · simp only [quadUtility]
          split_ifs with hle
          · rw [le_antisymm hle hx, h_val]
          · rfl
        · simp only [quadUtility, le_refl, ↓reduceIte]
          exact h_val
      have h_union := h_left.union h_right
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h_union
  · have h_neg : quadMarginalUtility alpha beta d ≤ 0 := by
      rw [quadMarginalUtility_def]
      have : alpha < d * beta := (div_lt_iff₀ hbeta).mp hd_gt
      linarith
    rw [max_eq_left h_neg]
    have h_open : ∀ᶠ x in nhds d, quadUtility alpha beta x = alpha ^ 2 / (2 * beta) := by
      filter_upwards [Ioi_mem_nhds hd_gt] with x (hx : alpha / beta < x)
      simp [quadUtility, not_le.mpr hx]
    exact (hasDerivAt_const d (alpha ^ 2 / (2 * beta))).congr_of_eventuallyEq h_open

/-- For $\beta > 0$, `quadUtility alpha beta` is monotonically non-decreasing on $\mathbb{R}$. -/
theorem monotone_quadUtility (alpha : ℝ) {beta : ℝ} (hbeta : 0 < beta) :
    Monotone (quadUtility alpha beta) := by
  refine monotone_of_deriv_nonneg
    (fun x ↦ (hasDerivAt_quadUtility_univ alpha hbeta x).differentiableAt) (fun x ↦ ?_)
  rw [(hasDerivAt_quadUtility_univ alpha hbeta x).deriv]
  exact le_max_left 0 _

/-- For $\beta > 0$, `quadUtility alpha beta` is concave on $\mathbb{R}$. -/
theorem concaveOn_quadUtility (alpha : ℝ) {beta : ℝ} (hbeta : 0 < beta) :
    ConcaveOn ℝ Set.univ (quadUtility alpha beta) := by
  have hAntiDeriv : Antitone (deriv (quadUtility alpha beta)) := by
    intro x y hxy
    rw [(hasDerivAt_quadUtility_univ alpha hbeta x).deriv,
      (hasDerivAt_quadUtility_univ alpha hbeta y).deriv]
    exact max_le_max le_rfl ((strictAnti_quadMarginalUtility alpha hbeta).antitone hxy)
  exact hAntiDeriv.concaveOn_univ_of_deriv
    (fun x ↦ (hasDerivAt_quadUtility_univ alpha hbeta x).differentiableAt)

end Papers.arxiv_2208_09781

end

