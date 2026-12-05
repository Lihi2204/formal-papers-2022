module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Prodromos Vasileios
   Mekikis, Sotiris A Tegos, Panagiotis D Diamantoulakis, Christos K Liaskos, George K
   Karagiannidis, "Energy-Aware Design of UAV-mounted RIS Networks for IoT Data Collection",
   arXiv:2208.06016 (v1), https://arxiv.org/abs/2208.06016. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.Basic

/-!
# UAV Energy Model and Flight Data Optimization

Formalization of the UAV-mounted reconfigurable intelligent surface (RIS) energy consumption
model, average throughput, average data per flight, and asymptotic RIS size optimization from
Tyrovolas et al., "Energy-Aware Design of UAV-mounted RIS Networks for IoT Data Collection"
(`arXiv:2208.06016v1`).

## Main declarations

* **UAV weight and power model**: `risWeight`, `speedExtraWeight`, `dragExtraWeight`,
  `totalUavWeight`, `thrustPower`, `totalUavPower`, `uavLifetime`, `risArea`, `totalUavWeightOfN`,
  `totalUavPowerOfN`, together with `_def` and `@[simp, grind =]` evaluation lemmas.
* **Throughput and average data per flight**: `avgThroughputFormula`, `avgDataPerFlightFormula`,
  `avgDataPerFlight_eq`, and `avgDataPerFlightOfN_eq`.
* **Affine weight decomposition and monotonicity**: `baseWeight`, `slopeWeight`,
  `totalUavWeightOfN_eq_affine`, `slopeWeight_pos`, `thrustPower_strictMonoOn`,
  `totalUavPowerOfN_strictMono`, and `uavLifetime_strictAnti`.
* **Asymptotics and optimal RIS element count**: `tendsto_totalUavPowerOfN_atTop`,
  `tendsto_uavLifetime_atTop`, `tendsto_avgDataPerFlight_atTop`,
  `exists_maximizer_of_tendsto_zero`, and `exists_maximizer_avgDataPerFlight`.
* **Numerical parameter instantiations**: `tableI_baseWeight_pos`, `tableI_slopeWeight_pos`,
  `tableI_totalUavPowerOfN_zero_pos`, `tableI_uavLifetime_strictAnti`, and
  `tableI_exists_maximizer_avgDataPerFlight`.

## Source correspondence

Anchored to `SA_CC.tex` (`arXiv:2208.06016v1`):

* Section II-B (`\label{energymodel}`, Eqs. (8)-(13), `\label{pthr}`, `\label{w}`):
  `uavLifetime`, `totalUavPower`, `thrustPower`, `totalUavWeight`, `risWeight`,
  `speedExtraWeight`, `dragExtraWeight`, `risArea`, `totalUavWeightOfN`, `totalUavPowerOfN`.
* Section III-C (Proposition 4, Eq. (36)): `avgThroughputFormula`.
* Section III-D (Proposition 5, Eqs. (38)–(40)): `avgDataPerFlightFormula`,
  `avgDataPerFlight_eq`, `avgDataPerFlightOfN_eq`.
* Section IV (`\label{numres}`, Table I `\label{values}`, Figs. 4-6 `\label{fig:lifetime}`,
  `\label{fig:afd}`, `\label{fig:afd_L}`): `totalUavWeightOfN_eq_affine`, `slopeWeight_pos`,
  `thrustPower_strictMonoOn`, `totalUavPowerOfN_strictMono`, `uavLifetime_strictAnti`,
  `tendsto_totalUavPowerOfN_atTop`, `tendsto_avgDataPerFlight_atTop`,
  `exists_maximizer_avgDataPerFlight`, and the concrete T-MOTOR MN505-s KV320 parameter
  instantiations (`tableI_*`).

-/

@[expose] public section

namespace Papers.arxiv_2208_06016

/-! ### UAV Energy Model Definitions -/

/-- Weight `R_w = N * E_w` (in kg) of an RIS with `N` elements of individual weight `Ew`. -/
def risWeight (N : ℕ) (Ew : ℝ) : ℝ := (N : ℝ) * Ew

/-- Definitional unfolding of `risWeight`. -/
theorem risWeight_def (N : ℕ) (Ew : ℝ) : risWeight N Ew = (N : ℝ) * Ew := rfl

@[simp, grind =]
theorem risWeight_zero (Ew : ℝ) : risWeight 0 Ew = 0 := by
  rw [risWeight_def, Nat.cast_zero, zero_mul]

@[simp, grind =]
theorem risWeight_zero_elem (N : ℕ) : risWeight N 0 = 0 := by
  rw [risWeight_def, mul_zero]

/-- Increment identity for `risWeight` upon adding one reflecting element. -/
theorem risWeight_succ (N : ℕ) (Ew : ℝ) : risWeight (N + 1) Ew = risWeight N Ew + Ew := by
  rw [risWeight_def, risWeight_def, Nat.cast_add, Nat.cast_one]; ring

/-- Nonnegativity of `risWeight` when the element weight `Ew` is nonnegative. -/
theorem risWeight_nonneg {N : ℕ} {Ew : ℝ} (hEw : 0 ≤ Ew) : 0 ≤ risWeight N Ew := by
  rw [risWeight_def]; positivity

/-- Extra equivalent weight `S_w = (T_max - U_w - R_w) * (v_uav / S_max)` imposed on the UAV
motors due to translational speed `vUav` relative to maximum speed `Smax`. -/
noncomputable def speedExtraWeight (Tmax Uw Rw vUav Smax : ℝ) : ℝ :=
  (Tmax - Uw - Rw) * (vUav / Smax)

/-- Definitional unfolding of `speedExtraWeight`. -/
theorem speedExtraWeight_def (Tmax Uw Rw vUav Smax : ℝ) :
    speedExtraWeight Tmax Uw Rw vUav Smax = (Tmax - Uw - Rw) * (vUav / Smax) := rfl

@[simp, grind =]
theorem speedExtraWeight_hover (Tmax Uw Rw Smax : ℝ) :
    speedExtraWeight Tmax Uw Rw 0 Smax = 0 := by
  rw [speedExtraWeight_def, zero_div, mul_zero]

@[simp, grind =]
theorem speedExtraWeight_zero_smax (Tmax Uw Rw vUav : ℝ) :
    speedExtraWeight Tmax Uw Rw vUav 0 = 0 := by
  rw [speedExtraWeight_def, div_zero, mul_zero]

/-- Extra equivalent weight `D_w = (rhoAir * va^2 * Cd * Aris) / (2 * g)` required to counteract
wind drag on an RIS of exposed area `Aris`. -/
noncomputable def dragExtraWeight (rhoAir va Cd Aris g : ℝ) : ℝ :=
  rhoAir * va ^ 2 * Cd * Aris / (2 * g)

/-- Definitional unfolding of `dragExtraWeight`. -/
theorem dragExtraWeight_def (rhoAir va Cd Aris g : ℝ) :
    dragExtraWeight rhoAir va Cd Aris g = rhoAir * va ^ 2 * Cd * Aris / (2 * g) := rfl

@[simp, grind =]
theorem dragExtraWeight_calm (rhoAir Cd Aris g : ℝ) :
    dragExtraWeight rhoAir 0 Cd Aris g = 0 := by rw [dragExtraWeight_def]; ring

@[simp, grind =]
theorem dragExtraWeight_zero_area (rhoAir va Cd g : ℝ) :
    dragExtraWeight rhoAir va Cd 0 g = 0 := by rw [dragExtraWeight_def]; ring

@[simp, grind =]
theorem dragExtraWeight_zero_cd (rhoAir va Aris g : ℝ) :
    dragExtraWeight rhoAir va 0 Aris g = 0 := by rw [dragExtraWeight_def]; ring

/-- Nonnegativity of `dragExtraWeight` under nonnegative aerodynamic parameters and `0 ≤ g`. -/
theorem dragExtraWeight_nonneg {rhoAir va Cd Aris g : ℝ} (hrho : 0 ≤ rhoAir)
    (hCd : 0 ≤ Cd) (hArea : 0 ≤ Aris) (hg : 0 ≤ g) :
    0 ≤ dragExtraWeight rhoAir va Cd Aris g := by rw [dragExtraWeight_def]; positivity

/-- Total equivalent weight `W = U_w + B_w + R_w + S_w + D_w` lifted by the UAV motors. -/
def totalUavWeight (Uw Bw Rw Sw Dw : ℝ) : ℝ := Uw + Bw + Rw + Sw + Dw

/-- Definitional unfolding of `totalUavWeight`. -/
theorem totalUavWeight_def (Uw Bw Rw Sw Dw : ℝ) :
    totalUavWeight Uw Bw Rw Sw Dw = Uw + Bw + Rw + Sw + Dw := rfl

@[simp, grind =]
theorem totalUavWeight_zero : totalUavWeight 0 0 0 0 0 = 0 := by rw [totalUavWeight_def]; ring

/-- Quadratic thrust power consumption `P_thr(W) = 4 * W^2 + 86 * W - 21.2` (in W) fitted to the
T-MOTOR MN505-s KV320 motor datasheet as a function of total equivalent weight `W`. -/
def thrustPower (W : ℝ) : ℝ := 4 * W ^ 2 + 86 * W - 21.2

/-- Definitional unfolding of `thrustPower`. -/
theorem thrustPower_def (W : ℝ) : thrustPower W = 4 * W ^ 2 + 86 * W - 21.2 := rfl

/-- Exact algebraic difference factorization for `thrustPower`. -/
theorem thrustPower_sub (W1 W2 : ℝ) :
    thrustPower W2 - thrustPower W1 = (W2 - W1) * (4 * (W1 + W2) + 86) := by
  rw [thrustPower_def, thrustPower_def]; ring

/-- Total UAV power consumption `P_t = P_thr + P_tx/rx + P_circ` (in W). -/
def totalUavPower (Pthr Ptxrx Pcirc : ℝ) : ℝ := Pthr + Ptxrx + Pcirc

/-- Definitional unfolding of `totalUavPower`. -/
theorem totalUavPower_def (Pthr Ptxrx Pcirc : ℝ) :
    totalUavPower Pthr Ptxrx Pcirc = Pthr + Ptxrx + Pcirc := rfl

@[simp, grind =]
theorem totalUavPower_zero : totalUavPower 0 0 0 = 0 := by rw [totalUavPower_def]; ring

/-- UAV flight lifetime `L_t = B_c / P_t` (in hours when `Bc` is in Wh and `Ptot` is in W). -/
noncomputable def uavLifetime (Bc Ptot : ℝ) : ℝ := Bc / Ptot

/-- Definitional unfolding of `uavLifetime`. -/
theorem uavLifetime_def (Bc Ptot : ℝ) : uavLifetime Bc Ptot = Bc / Ptot := rfl

@[simp, grind =]
theorem uavLifetime_zero_battery (Ptot : ℝ) : uavLifetime 0 Ptot = 0 := by
  rw [uavLifetime_def, zero_div]

@[simp, grind =]
theorem uavLifetime_zero_power (Bc : ℝ) : uavLifetime Bc 0 = 0 := by
  rw [uavLifetime_def, div_zero]

/-- Total surface area `A_RIS = N * elemArea` (in m^2) of an `N`-element RIS with per-element
area `elemArea` (such as `lambda^2 / 100`). -/
def risArea (N : ℕ) (elemArea : ℝ) : ℝ := (N : ℝ) * elemArea

/-- Definitional unfolding of `risArea`. -/
theorem risArea_def (N : ℕ) (elemArea : ℝ) : risArea N elemArea = (N : ℝ) * elemArea := rfl

@[simp, grind =]
theorem risArea_zero (elemArea : ℝ) : risArea 0 elemArea = 0 := by
  rw [risArea_def, Nat.cast_zero, zero_mul]

@[simp, grind =]
theorem risArea_zero_elem (N : ℕ) : risArea N 0 = 0 := by rw [risArea_def, mul_zero]

/-- Nonnegativity of `risArea` when `elemArea` is nonnegative. -/
theorem risArea_nonneg {N : ℕ} {elemArea : ℝ} (hArea : 0 ≤ elemArea) : 0 ≤ risArea N elemArea := by
  rw [risArea_def]; positivity

/-- Total equivalent UAV weight as a function of the number `N` of RIS reflecting elements. -/
noncomputable def totalUavWeightOfN (Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g : ℝ)
    (N : ℕ) : ℝ :=
  totalUavWeight Uw Bw (risWeight N Ew)
    (speedExtraWeight Tmax Uw (risWeight N Ew) vUav Smax)
    (dragExtraWeight rhoAir va Cd (risArea N elemArea) g)

/-- Definitional unfolding of `totalUavWeightOfN`. -/
theorem totalUavWeightOfN_def (Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g : ℝ) (N : ℕ) :
    totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N =
      totalUavWeight Uw Bw (risWeight N Ew)
        (speedExtraWeight Tmax Uw (risWeight N Ew) vUav Smax)
        (dragExtraWeight rhoAir va Cd (risArea N elemArea) g) := rfl

@[simp, grind =]
theorem totalUavWeightOfN_zero (Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g : ℝ) :
    totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g 0 =
      Uw + Bw + (Tmax - Uw) * (vUav / Smax) := by
  rw [totalUavWeightOfN_def, totalUavWeight_def, risWeight_zero, risArea_zero,
    dragExtraWeight_zero_area, speedExtraWeight_def]
  ring

/-- Total UAV power consumption as a function of the number `N` of RIS reflecting elements. -/
noncomputable def totalUavPowerOfN
    (Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ) (N : ℕ) : ℝ :=
  totalUavPower
    (thrustPower (totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N))
    Ptxrx Pcirc

/-- Definitional unfolding of `totalUavPowerOfN`. -/
theorem totalUavPowerOfN_def (Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ)
    (N : ℕ) :
    totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N =
      totalUavPower
        (thrustPower (totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N))
        Ptxrx Pcirc := rfl

@[simp, grind =]
theorem totalUavPowerOfN_zero
    (Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ) :
    totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc 0 =
      thrustPower (Uw + Bw + (Tmax - Uw) * (vUav / Smax)) + Ptxrx + Pcirc := by
  rw [totalUavPowerOfN_def, totalUavPower_def, totalUavWeightOfN_zero]

/-! ### Average Throughput and Average Data per Flight -/

/-- Average system throughput `R_bar = (B * log_2(1 + gamma_thr) / T_r) * P_suc`. -/
noncomputable def avgThroughputFormula (B γthr Tr Psuc : ℝ) : ℝ :=
  B * Real.logb 2 (1 + γthr) / Tr * Psuc

/-- Definitional unfolding of `avgThroughputFormula`. -/
theorem avgThroughputFormula_def (B γthr Tr Psuc : ℝ) :
    avgThroughputFormula B γthr Tr Psuc = B * Real.logb 2 (1 + γthr) / Tr * Psuc := rfl

@[simp, grind =]
theorem avgThroughputFormula_zero_bw (γthr Tr Psuc : ℝ) :
    avgThroughputFormula 0 γthr Tr Psuc = 0 := by
  rw [avgThroughputFormula_def, zero_mul, zero_div, zero_mul]

@[simp, grind =]
theorem avgThroughputFormula_zero_snr (B Tr Psuc : ℝ) :
    avgThroughputFormula B 0 Tr Psuc = 0 := by
  rw [avgThroughputFormula_def, add_zero, Real.logb_one, mul_zero, zero_div, zero_mul]

@[simp, grind =]
theorem avgThroughputFormula_zero_tr (B γthr Psuc : ℝ) :
    avgThroughputFormula B γthr 0 Psuc = 0 := by
  rw [avgThroughputFormula_def, div_zero, zero_mul]

@[simp, grind =]
theorem avgThroughputFormula_zero_prob (B γthr Tr : ℝ) :
    avgThroughputFormula B γthr Tr 0 = 0 := by rw [avgThroughputFormula_def, mul_zero]

/-- Nonnegativity of `avgThroughputFormula` under nonnegative system parameters. -/
theorem avgThroughputFormula_nonneg {B γthr Tr Psuc : ℝ} (hB : 0 ≤ B) (hγ : 0 ≤ γthr)
    (hTr : 0 ≤ Tr) (hPsuc : 0 ≤ Psuc) :
    0 ≤ avgThroughputFormula B γthr Tr Psuc := by
  rw [avgThroughputFormula_def]
  have hlog : 0 ≤ Real.logb 2 (1 + γthr) := Real.logb_nonneg (by norm_num) (by linarith)
  positivity

/-- Average data collected per UAV flight `D_F_bar = R_bar * L_t`. -/
noncomputable def avgDataPerFlightFormula (Bc B γthr Tr Psuc Ptot : ℝ) : ℝ :=
  avgThroughputFormula B γthr Tr Psuc * uavLifetime Bc Ptot

/-- Definitional unfolding of `avgDataPerFlightFormula`. -/
theorem avgDataPerFlightFormula_def (Bc B γthr Tr Psuc Ptot : ℝ) :
    avgDataPerFlightFormula Bc B γthr Tr Psuc Ptot =
      avgThroughputFormula B γthr Tr Psuc * uavLifetime Bc Ptot := rfl

@[simp, grind =]
theorem avgDataPerFlightFormula_zero_battery (B γthr Tr Psuc Ptot : ℝ) :
    avgDataPerFlightFormula 0 B γthr Tr Psuc Ptot = 0 := by
  rw [avgDataPerFlightFormula_def, uavLifetime_zero_battery, mul_zero]

@[simp, grind =]
theorem avgDataPerFlightFormula_zero_prob (Bc B γthr Tr Ptot : ℝ) :
    avgDataPerFlightFormula Bc B γthr Tr 0 Ptot = 0 := by
  rw [avgDataPerFlightFormula_def, avgThroughputFormula_zero_prob, zero_mul]

@[simp, grind =]
theorem avgDataPerFlightFormula_zero_power (Bc B γthr Tr Psuc : ℝ) :
    avgDataPerFlightFormula Bc B γthr Tr Psuc 0 = 0 := by
  rw [avgDataPerFlightFormula_def, uavLifetime_zero_power, mul_zero]

/-- Nonnegativity of `avgDataPerFlightFormula` under nonnegative parameters and power. -/
theorem avgDataPerFlightFormula_nonneg {Bc B γthr Tr Psuc Ptot : ℝ} (hBc : 0 ≤ Bc)
    (hB : 0 ≤ B) (hγ : 0 ≤ γthr) (hTr : 0 ≤ Tr) (hPsuc : 0 ≤ Psuc) (hPtot : 0 ≤ Ptot) :
    0 ≤ avgDataPerFlightFormula Bc B γthr Tr Psuc Ptot := by
  rw [avgDataPerFlightFormula_def, uavLifetime_def]
  exact mul_nonneg (avgThroughputFormula_nonneg hB hγ hTr hPsuc) (div_nonneg hBc hPtot)

/-- Closed-form expression for average data per flight in terms of total equivalent weight `W`,
battery capacity `Bc`, bandwidth `B`, SNR threshold `gamma_thr`, average transmission count `Tr`,
decoding probability `Psuc`, and auxiliary power terms `Ptxrx` and `Pcirc`. -/
theorem avgDataPerFlight_eq (Bc B γthr Tr Psuc W Ptxrx Pcirc : ℝ) :
    avgDataPerFlightFormula Bc B γthr Tr Psuc (totalUavPower (thrustPower W) Ptxrx Pcirc) =
      (Bc * B * Real.logb 2 (1 + γthr)) /
        (Tr * (4 * W ^ 2 + 86 * W - 21.2 + Ptxrx + Pcirc)) * Psuc := by
  rw [avgDataPerFlightFormula_def, avgThroughputFormula_def, uavLifetime_def,
    totalUavPower_def, thrustPower_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Closed-form expression for average data per flight parameterized directly by the RIS element
count `N`. -/
theorem avgDataPerFlightOfN_eq
    (Bc B γthr Tr Psuc Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ)
    (N : ℕ) :
    avgDataPerFlightFormula Bc B γthr Tr Psuc
        (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N) =
      (Bc * B * Real.logb 2 (1 + γthr)) /
        (Tr * (4 * (totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N) ^ 2 +
          86 * totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N -
          21.2 + Ptxrx + Pcirc)) * Psuc := by
  rw [totalUavPowerOfN_def]
  exact avgDataPerFlight_eq Bc B γthr Tr Psuc
    (totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N) Ptxrx Pcirc

/-! ### Affine Weight Decomposition, Monotonicity, and Asymptotics -/

/-- Zero-element baseline weight `U_w + B_w + T_max * (v_uav / S_max) - U_w * (v_uav / S_max)` of
the UAV before adding RIS reflecting elements. -/
noncomputable def baseWeight (Uw Bw Tmax vUav Smax : ℝ) : ℝ :=
  Uw + Bw + Tmax * (vUav / Smax) - Uw * (vUav / Smax)

/-- Definitional unfolding of `baseWeight`. -/
theorem baseWeight_def (Uw Bw Tmax vUav Smax : ℝ) :
    baseWeight Uw Bw Tmax vUav Smax = Uw + Bw + Tmax * (vUav / Smax) - Uw * (vUav / Smax) := rfl

@[simp, grind =]
theorem baseWeight_hover (Uw Bw Tmax Smax : ℝ) :
    baseWeight Uw Bw Tmax 0 Smax = Uw + Bw := by rw [baseWeight_def]; ring

private lemma speed_ratio_bounds {vUav Smax : ℝ} (hv0 : 0 ≤ vUav) (hvmax : vUav ≤ Smax) :
    0 ≤ vUav / Smax ∧ 0 ≤ 1 - vUav / Smax := by
  have hS0 : 0 ≤ Smax := le_trans hv0 hvmax
  refine ⟨div_nonneg hv0 hS0, sub_nonneg.mpr ?_⟩
  rcases eq_or_lt_of_le hS0 with hEq | hPos
  · rw [← hEq, div_zero]; norm_num
  · exact (div_le_one hPos).mpr hvmax

/-- Nonnegativity of `baseWeight` when component weights are nonnegative and `0 ≤ vUav ≤ Smax`. -/
theorem baseWeight_nonneg {Uw Bw Tmax vUav Smax : ℝ} (hUw : 0 ≤ Uw) (hBw : 0 ≤ Bw)
    (hTmax : 0 ≤ Tmax) (hv0 : 0 ≤ vUav) (hvmax : vUav ≤ Smax) :
    0 ≤ baseWeight Uw Bw Tmax vUav Smax := by
  rcases speed_ratio_bounds hv0 hvmax with ⟨hr0, hr1⟩
  rw [baseWeight_def, show Uw + Bw + Tmax * (vUav / Smax) - Uw * (vUav / Smax) =
    Uw * (1 - vUav / Smax) + Bw + Tmax * (vUav / Smax) by ring]
  positivity

/-- Strict positivity of `baseWeight` when `0 ≤ Uw`, `0 < Bw`, `0 ≤ Tmax`, and `0 ≤ vUav ≤ Smax`.
-/
theorem baseWeight_pos {Uw Bw Tmax vUav Smax : ℝ} (hUw : 0 ≤ Uw) (hBw : 0 < Bw)
    (hTmax : 0 ≤ Tmax) (hv0 : 0 ≤ vUav) (hvmax : vUav ≤ Smax) :
    0 < baseWeight Uw Bw Tmax vUav Smax := by
  rcases speed_ratio_bounds hv0 hvmax with ⟨hr0, hr1⟩
  rw [baseWeight_def, show Uw + Bw + Tmax * (vUav / Smax) - Uw * (vUav / Smax) =
    Uw * (1 - vUav / Smax) + Bw + Tmax * (vUav / Smax) by ring]
  positivity

/-- Marginal equivalent weight
`E_w * (1 - v_uav / S_max) + rho_air * v_a^2 * C_d * elemArea / (2 * g)` added per RIS reflecting
element. -/
noncomputable def slopeWeight (Ew vUav Smax rhoAir va Cd elemArea g : ℝ) : ℝ :=
  Ew * (1 - vUav / Smax) + rhoAir * va ^ 2 * Cd * elemArea / (2 * g)

/-- Definitional unfolding of `slopeWeight`. -/
theorem slopeWeight_def (Ew vUav Smax rhoAir va Cd elemArea g : ℝ) :
    slopeWeight Ew vUav Smax rhoAir va Cd elemArea g =
      Ew * (1 - vUav / Smax) + rhoAir * va ^ 2 * Cd * elemArea / (2 * g) := rfl

@[simp, grind =]
theorem slopeWeight_hover_zero_area (Ew Smax rhoAir va Cd g : ℝ) :
    slopeWeight Ew 0 Smax rhoAir va Cd 0 g = Ew := by rw [slopeWeight_def]; ring

/-- Affine decomposition of total equivalent UAV weight as `baseWeight + slopeWeight * N`. -/
theorem totalUavWeightOfN_eq_affine
    (Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g : ℝ) (N : ℕ) :
    totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N =
      baseWeight Uw Bw Tmax vUav Smax +
        slopeWeight Ew vUav Smax rhoAir va Cd elemArea g * (N : ℝ) := by
  rw [totalUavWeightOfN_def, totalUavWeight_def, risWeight_def, speedExtraWeight_def,
    dragExtraWeight_def, risArea_def, baseWeight_def, slopeWeight_def]
  ring

/-- Strict positivity of `slopeWeight` under positive element weight `Ew`, sub-maximal UAV speed
`0 ≤ vUav < Smax`, nonnegative aerodynamic parameters, and positive gravity `g`. -/
theorem slopeWeight_pos {Ew vUav Smax rhoAir va Cd elemArea g : ℝ}
    (hEw : 0 < Ew) (hv0 : 0 ≤ vUav) (hvmax : vUav < Smax)
    (hrho : 0 ≤ rhoAir) (hva : 0 ≤ va) (hCd : 0 ≤ Cd)
    (hArea : 0 ≤ elemArea) (hg : 0 < g) :
    0 < slopeWeight Ew vUav Smax rhoAir va Cd elemArea g := by
  rw [slopeWeight_def]
  have hSmax : 0 < Smax := lt_of_le_of_lt hv0 hvmax
  have hterm1 : 0 < Ew * (1 - vUav / Smax) :=
    mul_pos hEw (sub_pos.mpr ((div_lt_one hSmax).mpr hvmax))
  have hva2 : 0 ≤ va ^ 2 := pow_nonneg hva 2
  have hterm2 : 0 ≤ rhoAir * va ^ 2 * Cd * elemArea / (2 * g) := by positivity
  exact add_pos_of_pos_of_nonneg hterm1 hterm2

/-- Nonnegativity of `totalUavWeightOfN` when `baseWeight` and `slopeWeight` are nonnegative. -/
theorem totalUavWeightOfN_nonneg {Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g : ℝ}
    (hbase : 0 ≤ baseWeight Uw Bw Tmax vUav Smax)
    (hslope : 0 ≤ slopeWeight Ew vUav Smax rhoAir va Cd elemArea g) (N : ℕ) :
    0 ≤ totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N := by
  rw [totalUavWeightOfN_eq_affine]; positivity

/-- Strict monotonicity of `totalUavWeightOfN` in `N` when `slopeWeight > 0`. -/
theorem totalUavWeightOfN_strictMono {Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g : ℝ}
    (hslope : 0 < slopeWeight Ew vUav Smax rhoAir va Cd elemArea g) :
    StrictMono (totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g) := by
  intro N1 N2 hN
  rw [totalUavWeightOfN_eq_affine, totalUavWeightOfN_eq_affine]
  have hcast : (N1 : ℝ) < (N2 : ℝ) := Nat.cast_lt.mpr hN
  nlinarith

/-- Strict monotonicity of `thrustPower` on `[0, ∞)` proved algebraically from the difference
factorization `(W2 - W1) * (4 * (W1 + W2) + 86)`. -/
theorem thrustPower_strictMonoOn : StrictMonoOn thrustPower (Set.Ici 0) := by
  intro W1 hW1 W2 hW2 hW
  have h1 : 0 ≤ W1 := hW1
  have h2 : 0 ≤ W2 := hW2
  have hdiff : 0 < thrustPower W2 - thrustPower W1 := by
    rw [thrustPower_sub]
    exact mul_pos (sub_pos.mpr hW) (by linarith)
  exact sub_pos.mp hdiff

/-- Strict monotonicity of total UAV power consumption `totalUavPowerOfN` with respect to `N`
whenever `0 ≤ baseWeight` and `0 < slopeWeight`. -/
theorem totalUavPowerOfN_strictMono
    {Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ}
    (hbase : 0 ≤ baseWeight Uw Bw Tmax vUav Smax)
    (hslope : 0 < slopeWeight Ew vUav Smax rhoAir va Cd elemArea g) :
    StrictMono (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc) := by
  intro N1 N2 hN
  rw [totalUavPowerOfN_def, totalUavPowerOfN_def, totalUavPower_def, totalUavPower_def]
  have hPthr : thrustPower (totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N1) <
      thrustPower (totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N2) :=
    thrustPower_strictMonoOn (totalUavWeightOfN_nonneg hbase hslope.le N1)
      (totalUavWeightOfN_nonneg hbase hslope.le N2) (totalUavWeightOfN_strictMono hslope hN)
  linarith

/-- Strict antitonicity of UAV lifetime `N ↦ uavLifetime Bc (totalUavPowerOfN ... N)` for positive
battery capacity `Bc`, positive zero-element power, `0 ≤ baseWeight`, and `0 < slopeWeight`. -/
theorem uavLifetime_strictAnti
    {Bc Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ}
    (hBc : 0 < Bc)
    (hP0 : 0 < totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc 0)
    (hbase : 0 ≤ baseWeight Uw Bw Tmax vUav Smax)
    (hslope : 0 < slopeWeight Ew vUav Smax rhoAir va Cd elemArea g) :
    StrictAnti (fun N : ℕ ↦
      uavLifetime Bc
        (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N)) := by
  intro N1 N2 hN
  dsimp only
  rw [uavLifetime_def, uavLifetime_def]
  have hmono := totalUavPowerOfN_strictMono (Ptxrx := Ptxrx) (Pcirc := Pcirc) hbase hslope
  have hPN1_pos :
      0 < totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N1 :=
    lt_of_lt_of_le hP0 (hmono.monotone (Nat.zero_le N1))
  exact div_lt_div_of_pos_left hBc hPN1_pos (hmono hN)

/-- Divergence of total equivalent UAV weight to `+∞` as `N → ∞` when `0 < slopeWeight`. -/
theorem tendsto_totalUavWeightOfN_atTop
    (Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g : ℝ)
    (hslope : 0 < slopeWeight Ew vUav Smax rhoAir va Cd elemArea g) :
    Filter.Tendsto (totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g)
      Filter.atTop Filter.atTop := by
  have hfun : totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g =
      fun N : ℕ ↦ baseWeight Uw Bw Tmax vUav Smax +
        slopeWeight Ew vUav Smax rhoAir va Cd elemArea g * (N : ℝ) := by
    ext N; exact totalUavWeightOfN_eq_affine Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N
  rw [hfun]
  exact tendsto_const_nhds.add_atTop
    (Filter.Tendsto.const_mul_atTop hslope tendsto_natCast_atTop_atTop)

/-- Divergence of total UAV power consumption to `+∞` as `N → ∞` when `0 < slopeWeight`. -/
theorem tendsto_totalUavPowerOfN_atTop
    (Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ)
    (hslope : 0 < slopeWeight Ew vUav Smax rhoAir va Cd elemArea g) :
    Filter.Tendsto (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc)
      Filter.atTop Filter.atTop := by
  have hW := tendsto_totalUavWeightOfN_atTop Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g hslope
  have hlin : Filter.Tendsto
      (fun N : ℕ ↦ 86 * totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N +
        (-21.2 + Ptxrx + Pcirc))
      Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop (by norm_num) hW).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono (fun N ↦ ?_) hlin
  rw [totalUavPowerOfN_def, totalUavPower_def, thrustPower_def]
  have hsq : 0 ≤ 4 * (totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N) ^ 2 := by
    positivity
  linarith

/-- Vanishing of UAV flight lifetime as `N → ∞` when `0 < slopeWeight`. -/
theorem tendsto_uavLifetime_atTop
    (Bc Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ)
    (hslope : 0 < slopeWeight Ew vUav Smax rhoAir va Cd elemArea g) :
    Filter.Tendsto (fun N : ℕ ↦
      uavLifetime Bc
        (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N))
      Filter.atTop (nhds 0) := by
  have hP := tendsto_totalUavPowerOfN_atTop Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g
    Ptxrx Pcirc hslope
  have hinv : Filter.Tendsto (fun N : ℕ ↦
      Bc * (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N)⁻¹)
      Filter.atTop (nhds (Bc * 0)) :=
    (tendsto_inv_atTop_zero.comp hP).const_mul Bc
  simpa [uavLifetime_def, div_eq_mul_inv] using hinv

/-- Asymptotic vanishing of average data per flight as `N → ∞` for any bounded decoding
probability sequence `0 ≤ Psuc N ≤ 1` and transmission count sequence `1 ≤ Tr N`. -/
theorem tendsto_avgDataPerFlight_atTop
    (Bc B γthr Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ)
    (Psuc Tr : ℕ → ℝ)
    (hPsuc0 : ∀ N, 0 ≤ Psuc N) (hPsuc1 : ∀ N, Psuc N ≤ 1) (hTr : ∀ N, 1 ≤ Tr N)
    (hBc : 0 ≤ Bc) (hB : 0 ≤ B) (hγ : 0 ≤ γthr)
    (hslope : 0 < slopeWeight Ew vUav Smax rhoAir va Cd elemArea g) :
    Filter.Tendsto (fun N : ℕ ↦
      avgDataPerFlightFormula Bc B γthr (Tr N) (Psuc N)
        (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N))
      Filter.atTop (nhds 0) := by
  let Ptot : ℕ → ℝ :=
    totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc
  let C : ℝ := Bc * B * Real.logb 2 (1 + γthr)
  have hPtot := tendsto_totalUavPowerOfN_atTop Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g
    Ptxrx Pcirc hslope
  have hlog : 0 ≤ Real.logb 2 (1 + γthr) := Real.logb_nonneg (by norm_num) (by linarith)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hBc hB) hlog
  have hupper_tend : Filter.Tendsto (fun N : ℕ ↦ C / Ptot N) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun N : ℕ ↦ C * (Ptot N)⁻¹) Filter.atTop (nhds (C * 0)) :=
      (tendsto_inv_atTop_zero.comp hPtot).const_mul C
    simpa [div_eq_mul_inv] using hmul
  have hev_pos : ∀ᶠ N in Filter.atTop, 0 < Ptot N := hPtot.eventually_gt_atTop 0
  have hle_low : (fun _ : ℕ ↦ (0 : ℝ)) ≤ᶠ[Filter.atTop] fun N : ℕ ↦
      avgDataPerFlightFormula Bc B γthr (Tr N) (Psuc N) (Ptot N) :=
    hev_pos.mono fun N hPN ↦ avgDataPerFlightFormula_nonneg hBc hB hγ
      (le_trans zero_le_one (hTr N)) (hPsuc0 N) hPN.le
  have hle_high : (fun N : ℕ ↦
      avgDataPerFlightFormula Bc B γthr (Tr N) (Psuc N) (Ptot N)) ≤ᶠ[Filter.atTop]
      fun N : ℕ ↦ C / Ptot N := by
    refine hev_pos.mono fun N hPN ↦ ?_
    dsimp only
    rw [avgDataPerFlightFormula_def, avgThroughputFormula_def, uavLifetime_def]
    have hrew : (B * Real.logb 2 (1 + γthr) / Tr N * Psuc N) * (Bc / Ptot N) =
        (C / (Tr N * Ptot N)) * Psuc N := by
      dsimp [C]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew]
    have hTr_pos : 0 < Tr N := lt_of_lt_of_le zero_lt_one (hTr N)
    have hfrac_nonneg : 0 ≤ C / (Tr N * Ptot N) := by positivity
    calc
      (C / (Tr N * Ptot N)) * Psuc N ≤ (C / (Tr N * Ptot N)) * 1 :=
        mul_le_mul_of_nonneg_left (hPsuc1 N) hfrac_nonneg
      _ = C / (Tr N * Ptot N) := mul_one _
      _ ≤ C / Ptot N :=
        div_le_div_of_nonneg_left hC hPN (le_mul_of_one_le_left hPN.le (hTr N))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
    hle_low hle_high

/-- Any real sequence on `ℕ` converging to `0` that is strictly positive at some `N₀ ≥ 1`
attains a global maximum on `{N : ℕ | 1 ≤ N}`. -/
theorem exists_maximizer_of_tendsto_zero {f : ℕ → ℝ}
    (htend : Filter.Tendsto f Filter.atTop (nhds 0))
    (hpos : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ 0 < f N₀) :
    ∃ Nstar : ℕ, 1 ≤ Nstar ∧ ∀ N : ℕ, 1 ≤ N → f N ≤ f Nstar := by
  rcases hpos with ⟨N₀, hN₀_ge, hN₀_pos⟩
  have hev : ∀ᶠ N in Filter.atTop, f N < f N₀ := htend.eventually (gt_mem_nhds hN₀_pos)
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  let K : ℕ := max N₀ M
  have hmem0 : N₀ ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hN₀_ge, le_max_left N₀ M⟩
  rcases Finset.exists_max_image (Finset.Icc 1 K) f ⟨N₀, hmem0⟩ with
    ⟨Nstar, hNstar_mem, hNstar_max⟩
  refine ⟨Nstar, (Finset.mem_Icc.mp hNstar_mem).1, fun N hN1 ↦ ?_⟩
  rcases le_or_gt N K with hNK | hKN
  · exact hNstar_max N (Finset.mem_Icc.mpr ⟨hN1, hNK⟩)
  · exact le_trans (hM N (le_trans (le_max_right N₀ M) hKN.le)).le (hNstar_max N₀ hmem0)

/-- Existence of an optimal RIS element count `Nstar ≥ 1` maximizing average data per flight
whenever the objective vanishes asymptotically and is strictly positive for some `N₀ ≥ 1`. -/
theorem exists_maximizer_avgDataPerFlight
    (Bc B γthr Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ)
    (Psuc Tr : ℕ → ℝ)
    (hPsuc0 : ∀ N, 0 ≤ Psuc N) (hPsuc1 : ∀ N, Psuc N ≤ 1) (hTr : ∀ N, 1 ≤ Tr N)
    (hBc : 0 ≤ Bc) (hB : 0 ≤ B) (hγ : 0 ≤ γthr)
    (hslope : 0 < slopeWeight Ew vUav Smax rhoAir va Cd elemArea g)
    (hpos : ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      0 < avgDataPerFlightFormula Bc B γthr (Tr N₀) (Psuc N₀)
        (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N₀)) :
    ∃ Nstar : ℕ, 1 ≤ Nstar ∧ ∀ N : ℕ, 1 ≤ N →
      avgDataPerFlightFormula Bc B γthr (Tr N) (Psuc N)
        (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N) ≤
      avgDataPerFlightFormula Bc B γthr (Tr Nstar) (Psuc Nstar)
        (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc Nstar) :=
  exists_maximizer_of_tendsto_zero
    (tendsto_avgDataPerFlight_atTop Bc B γthr Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g
      Ptxrx Pcirc Psuc Tr hPsuc0 hPsuc1 hTr hBc hB hγ hslope)
    hpos

/-! ### Concrete T-MOTOR MN505-s KV320 Parameter Instantiations -/

/-- Baseline weight positivity for the T-MOTOR MN505-s KV320 UAV parameters (`U_w = 3.25` kg,
`B_w = 1.35` kg, `T_max = 17` kg, `S_max = 62` km/h) in hovering operation (`v_uav = 0`). -/
theorem tableI_baseWeight_pos : 0 < baseWeight 3.25 1.35 17 0 62 := by
  rw [baseWeight_def]; norm_num

/-- Marginal weight-per-element positivity for the T-MOTOR MN505-s KV320 UAV and light-air
parameters (`E_w = 7.66e-3` kg, `S_max = 62` km/h, `rho_air = 1.225` kg/m^3, `v_a = 2.5` m/s,
`C_d = 0.005`, `g = 9.8` m/s^2) in hovering operation (`v_uav = 0`) with `elemArea = 0.1^2 / 100`.
-/
theorem tableI_slopeWeight_pos :
    0 < slopeWeight 7.66e-3 0 62 1.225 2.5 0.005 ((0.1 : ℝ) ^ 2 / 100) 9.8 := by
  rw [slopeWeight_def]; norm_num

/-- Zero-element total power positivity (`460.04` W) for the T-MOTOR MN505-s KV320 hovering UAV
with `P_tx/rx = 1` W and `P_circ = 0` W. -/
theorem tableI_totalUavPowerOfN_zero_pos :
    0 < totalUavPowerOfN 3.25 1.35 7.66e-3 17 0 62 1.225 2.5 0.005
      ((0.1 : ℝ) ^ 2 / 100) 9.8 1 0 0 := by
  rw [totalUavPowerOfN_zero, thrustPower_def]; norm_num

/-- Strict antitonicity of UAV lifetime in the RIS element count `N` for the T-MOTOR MN505-s KV320
parameters (`B_c = 180` Wh) across any sub-maximal flight speed `0 ≤ vUav < 62` and nonnegative
element area `elemArea`. -/
theorem tableI_uavLifetime_strictAnti {vUav elemArea : ℝ} (hv0 : 0 ≤ vUav) (hvmax : vUav < 62)
    (hArea : 0 ≤ elemArea) :
    StrictAnti (fun N : ℕ ↦
      uavLifetime 180
        (totalUavPowerOfN 3.25 1.35 7.66e-3 17 vUav 62 1.225 2.5 0.005 elemArea 9.8 1 0 N)) := by
  have hbase : 0 ≤ baseWeight 3.25 1.35 17 vUav 62 :=
    baseWeight_nonneg (by norm_num) (by norm_num) (by norm_num) hv0 hvmax.le
  have hslope : 0 < slopeWeight 7.66e-3 vUav 62 1.225 2.5 0.005 elemArea 9.8 :=
    slopeWeight_pos (by norm_num) hv0 hvmax (by norm_num) (by norm_num) (by norm_num)
      hArea (by norm_num)
  have hP0 :
      0 < totalUavPowerOfN 3.25 1.35 7.66e-3 17 vUav 62 1.225 2.5 0.005 elemArea 9.8 1 0 0 := by
    rw [totalUavPowerOfN_zero, thrustPower_def]
    have hratio : 0 ≤ vUav / 62 := div_nonneg hv0 (by norm_num)
    nlinarith
  exact uavLifetime_strictAnti (by norm_num) hP0 hbase hslope

/-- Existence of an optimal RIS element count `Nstar ≥ 1` maximizing average data per flight for
the T-MOTOR MN505-s KV320 hovering UAV (`B_c = 180` Wh, `B = 125` kHz, `gamma_thr = 0` dB `= 1`)
whenever `0 < Psuc N₀` and `1 ≤ Tr N` hold. -/
theorem tableI_exists_maximizer_avgDataPerFlight
    (Psuc Tr : ℕ → ℝ)
    (hPsuc0 : ∀ N, 0 ≤ Psuc N) (hPsuc1 : ∀ N, Psuc N ≤ 1) (hTr : ∀ N, 1 ≤ Tr N)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (hPsuc_pos : 0 < Psuc N₀) :
    ∃ Nstar : ℕ, 1 ≤ Nstar ∧ ∀ N : ℕ, 1 ≤ N →
      avgDataPerFlightFormula 180 125000 1 (Tr N) (Psuc N)
        (totalUavPowerOfN 3.25 1.35 7.66e-3 17 0 62 1.225 2.5 0.005
          ((0.1 : ℝ) ^ 2 / 100) 9.8 1 0 N) ≤
      avgDataPerFlightFormula 180 125000 1 (Tr Nstar) (Psuc Nstar)
        (totalUavPowerOfN 3.25 1.35 7.66e-3 17 0 62 1.225 2.5 0.005
          ((0.1 : ℝ) ^ 2 / 100) 9.8 1 0 Nstar) := by
  have hslope := tableI_slopeWeight_pos
  have hmono := totalUavPowerOfN_strictMono (Ptxrx := (1 : ℝ)) (Pcirc := (0 : ℝ))
    tableI_baseWeight_pos.le hslope
  have hPN₀ : 0 < totalUavPowerOfN 3.25 1.35 7.66e-3 17 0 62 1.225 2.5 0.005
      ((0.1 : ℝ) ^ 2 / 100) 9.8 1 0 N₀ :=
    lt_of_lt_of_le tableI_totalUavPowerOfN_zero_pos (hmono.monotone (Nat.zero_le N₀))
  have hlog : 0 < Real.logb 2 (1 + (1 : ℝ)) := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hpos : ∃ N₁ : ℕ, 1 ≤ N₁ ∧
      0 < avgDataPerFlightFormula 180 125000 1 (Tr N₁) (Psuc N₁)
        (totalUavPowerOfN 3.25 1.35 7.66e-3 17 0 62 1.225 2.5 0.005
          ((0.1 : ℝ) ^ 2 / 100) 9.8 1 0 N₁) := by
    refine ⟨N₀, hN₀, ?_⟩
    rw [avgDataPerFlightFormula_def, avgThroughputFormula_def, uavLifetime_def]
    have hTrN₀ : 0 < Tr N₀ := lt_of_lt_of_le zero_lt_one (hTr N₀)
    positivity
  exact exists_maximizer_avgDataPerFlight 180 125000 1 3.25 1.35 7.66e-3 17 0 62 1.225 2.5
    0.005 ((0.1 : ℝ) ^ 2 / 100) 9.8 1 0 Psuc Tr hPsuc0 hPsuc1 hTr (by norm_num) (by norm_num)
    (by norm_num) hslope hpos

end Papers.arxiv_2208_06016
