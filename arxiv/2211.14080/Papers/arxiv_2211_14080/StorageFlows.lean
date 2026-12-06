module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Schönfeldt, Sunke Schlüters, and
   Keno Oltmanns, "MTRESS 3.0 -- Modell Template for Residential Energy Supply Systems",
   arXiv:2211.14080v1, https://arxiv.org/abs/2211.14080. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2211_14080.StorageLinearization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Storage Power Flow Bounds and Discrete-Time Dynamics (`arXiv:2211.14080`, Section 3)

Formalization of the pressure-dependent multi-level storage flow constraints from
Schönfeldt–Schlüters–Oltmanns (`arXiv:2211.14080`, Section 3, lines 349–433): per-level discharge
and charge power limits, weighted total power limits, thermodynamic pressure ordering between active
discharge and charge levels, the end-of-step discrete-time reformulation preventing level crossing,
a counterexample showing level crossing under naive start-of-step status constraints, and the
5-level storage grid `[0, 0.3, 0.6, 0.9, 1] * E_max` with a 2-step feasible schedule witness.

## Main declarations

- **Multi-level storage grid**: `Papers.arxiv_2211_14080.StorageGrid`,
  `Papers.arxiv_2211_14080.StorageGrid.levelEnergy`,
  `Papers.arxiv_2211_14080.StorageGrid.IsWellFormed`.
- **Power flow bounds and weighted limits**: `Papers.arxiv_2211_14080.IsPowerFlowBounded`,
  `Papers.arxiv_2211_14080.IsPowerFlowBounded.out_eq_zero_of_y_eq_zero`,
  `Papers.arxiv_2211_14080.IsPowerFlowBounded.in_eq_zero_of_yBar_eq_zero`,
  `Papers.arxiv_2211_14080.IsPowerFlowBounded.y_eq_one_of_out_pos`,
  `Papers.arxiv_2211_14080.IsPowerFlowBounded.yBar_eq_one_of_in_pos`,
  `Papers.arxiv_2211_14080.IsPowerFlowBounded.not_both_pos_of_sum_eq_one`,
  `Papers.arxiv_2211_14080.IsWeightedFlowBounded`,
  `Papers.arxiv_2211_14080.IsWeightedFlowBounded.le_div_of_pos`.
- **Instantaneous multi-level feasibility and thermodynamic ordering**:
  `Papers.arxiv_2211_14080.IsStorageInstantFeasible`,
  `Papers.arxiv_2211_14080.IsStorageInstantFeasible.out_eq_zero_of_lt`,
  `Papers.arxiv_2211_14080.IsStorageInstantFeasible.in_eq_zero_of_gt`,
  `Papers.arxiv_2211_14080.IsStorageInstantFeasible.in_eq_zero_of_level_zero`,
  `Papers.arxiv_2211_14080.IsStorageInstantFeasible.level_le_of_out_pos`,
  `Papers.arxiv_2211_14080.IsStorageInstantFeasible.le_level_of_in_pos`,
  `Papers.arxiv_2211_14080.IsStorageInstantFeasible.pressure_ordering_of_pos`.
- **Discrete-time reformulation and level non-crossing**:
  `Papers.arxiv_2211_14080.DiscreteStorageSchedule`,
  `Papers.arxiv_2211_14080.IsDiscreteStorageFeasible`,
  `Papers.arxiv_2211_14080.IsNaiveStartStepFeasible`,
  `Papers.arxiv_2211_14080.IsDiscreteStorageFeasible.level_le_endEnergy_of_out_pos`,
  `Papers.arxiv_2211_14080.IsDiscreteStorageFeasible.endEnergy_le_level_of_in_pos`,
  `Papers.arxiv_2211_14080.IsDiscreteStorageFeasible.in_eq_zero_of_level_zero`,
  `Papers.arxiv_2211_14080.IsDiscreteStorageFeasible.out_eq_zero_at_maxEnergy_of_no_inflow`,
  `Papers.arxiv_2211_14080.IsDiscreteStorageFeasible.out_eq_zero_at_maxEnergy_of_lt`.
- **Concrete 5-level grid, counterexample, and 2-step schedule**:
  `Papers.arxiv_2211_14080.fiveLevelPressures`, `Papers.arxiv_2211_14080.fiveLevelGrid`,
  `Papers.arxiv_2211_14080.fiveLevelGrid_isWellFormed`,
  `Papers.arxiv_2211_14080.fiveLevelGrid_levelEnergy_eq`,
  `Papers.arxiv_2211_14080.naive_start_step_crosses_all_levels`,
  `Papers.arxiv_2211_14080.fiveLevelTwoStepSchedule`,
  `Papers.arxiv_2211_14080.fiveLevelTwoStepSchedule_feasible`.

## Source correspondence

- `osmses_2022-mtress_3.tex` (Section 3, Linearized Formulation of Energy Storage, lines 349–433):
  - Pressure ordering (lines 349–350):
    `IsStorageInstantFeasible.pressure_ordering_of_pos`.
  - Eqs. (5a)–(5b) (lines 351–367): `IsPowerFlowBounded`,
    `IsPowerFlowBounded.out_eq_zero_of_y_eq_zero`, `IsPowerFlowBounded.in_eq_zero_of_yBar_eq_zero`,
    `IsPowerFlowBounded.y_eq_one_of_out_pos`, `IsPowerFlowBounded.yBar_eq_one_of_in_pos`,
    `IsPowerFlowBounded.not_both_pos_of_sum_eq_one`, `IsStorageInstantFeasible`,
    `IsStorageInstantFeasible.out_eq_zero_of_lt`, `IsStorageInstantFeasible.in_eq_zero_of_gt`,
    `IsStorageInstantFeasible.level_le_of_out_pos`,
    `IsStorageInstantFeasible.le_level_of_in_pos`.
  - Eq. (6) weighted total limit (lines 370–375): `IsWeightedFlowBounded`,
    `IsWeightedFlowBounded.le_div_of_pos`.
  - Naive start-of-step level crossing (lines 385–391): `IsNaiveStartStepFeasible`,
    `naive_start_step_crosses_all_levels`.
  - Eqs. (7a)–(8) (lines 393–419):
    `DiscreteStorageSchedule`, `IsDiscreteStorageFeasible`,
    `IsDiscreteStorageFeasible.level_le_endEnergy_of_out_pos`,
    `IsDiscreteStorageFeasible.endEnergy_le_level_of_in_pos`,
    `IsDiscreteStorageFeasible.in_eq_zero_of_level_zero`,
    `IsDiscreteStorageFeasible.out_eq_zero_at_maxEnergy_of_no_inflow`,
    `IsDiscreteStorageFeasible.out_eq_zero_at_maxEnergy_of_lt`.
  - Concrete 5-level grid `[0, 0.3, 0.6, 0.9, 1] * E_max` (lines 411–412):
    `fiveLevelPressures`, `fiveLevelGrid`, `fiveLevelGrid_isWellFormed`,
    `fiveLevelGrid_levelEnergy_eq`, `fiveLevelTwoStepSchedule`,
    `fiveLevelTwoStepSchedule_feasible`.
-/

public section

namespace Papers.arxiv_2211_14080

/-! ### Multi-level storage grid -/

section StorageGrid

/-- Multi-level energy storage grid with `N` discrete pressure levels, energy-to-pressure
conversion factor `cE`, maximum energy capacity `maxEnergy`, per-level power bounds, and
weighted total power bounds. -/
@[ext]
structure StorageGrid (N : ℕ) where
  /-- Storage energy-to-pressure proportionality constant `cE`. -/
  cE : ℝ
  /-- Maximum storage energy content `E_max`. -/
  maxEnergy : ℝ
  /-- Discrete pressure levels `p_n`. -/
  pressureLevels : Fin N → ℝ
  /-- Per-level maximum discharge power `P_{out, max, n}`. -/
  outPowerMax : Fin N → ℝ
  /-- Per-level maximum charge power `P_{in, max, n}`. -/
  inPowerMax : Fin N → ℝ
  /-- Per-level discharge weighting factors `w_{out}(p_n)`. -/
  outWeight : Fin N → ℝ
  /-- Per-level charge weighting factors `w_{in}(p_n)`. -/
  inWeight : Fin N → ℝ
  /-- Weighted total discharge power limit `P_{out, max}`. -/
  totalOutMax : ℝ
  /-- Weighted total charge power limit `P_{in, max}`. -/
  totalInMax : ℝ

/-- Threshold energy content `cE * p_n` at discrete pressure level `n` of storage grid `g`. -/
noncomputable def StorageGrid.levelEnergy {N : ℕ} (g : StorageGrid N) (n : Fin N) : ℝ :=
  _root_.Papers.arxiv_2211_14080.levelEnergy g.cE g.pressureLevels n

lemma StorageGrid.levelEnergy_def {N : ℕ} (g : StorageGrid N) (n : Fin N) :
    g.levelEnergy n = _root_.Papers.arxiv_2211_14080.levelEnergy g.cE g.pressureLevels n := by rfl

/-- Threshold energy of level `n` on grid `g` expanded as `g.cE * g.pressureLevels n`. -/
lemma StorageGrid.levelEnergy_eq {N : ℕ} (g : StorageGrid N) (n : Fin N) :
    g.levelEnergy n = g.cE * g.pressureLevels n :=
  _root_.Papers.arxiv_2211_14080.levelEnergy_def g.cE g.pressureLevels n

/-- Well-formedness of a multi-level storage grid: positive `cE` and `maxEnergy`, monotone
nonnegative pressure levels bounded above in energy by `maxEnergy`, and nonnegative power limits,
weights, and total power bounds. -/
def StorageGrid.IsWellFormed {N : ℕ} (g : StorageGrid N) : Prop :=
  0 < g.cE ∧
    0 < g.maxEnergy ∧
    Monotone g.pressureLevels ∧
    (∀ n, 0 ≤ g.pressureLevels n) ∧
    (∀ n, g.levelEnergy n ≤ g.maxEnergy) ∧
    (∀ n, 0 ≤ g.outPowerMax n ∧ 0 ≤ g.inPowerMax n) ∧
    (∀ n, 0 ≤ g.outWeight n ∧ 0 ≤ g.inWeight n) ∧
    0 ≤ g.totalOutMax ∧
    0 ≤ g.totalInMax

lemma StorageGrid.isWellFormed_def {N : ℕ} (g : StorageGrid N) :
    g.IsWellFormed =
      (0 < g.cE ∧
        0 < g.maxEnergy ∧
        Monotone g.pressureLevels ∧
        (∀ n, 0 ≤ g.pressureLevels n) ∧
        (∀ n, g.levelEnergy n ≤ g.maxEnergy) ∧
        (∀ n, 0 ≤ g.outPowerMax n ∧ 0 ≤ g.inPowerMax n) ∧
        (∀ n, 0 ≤ g.outWeight n ∧ 0 ≤ g.inWeight n) ∧
        0 ≤ g.totalOutMax ∧
        0 ≤ g.totalInMax) := by rfl

@[grind =]
lemma StorageGrid.isWellFormed_iff {N : ℕ} (g : StorageGrid N) :
    g.IsWellFormed ↔
      0 < g.cE ∧
        0 < g.maxEnergy ∧
        Monotone g.pressureLevels ∧
        (∀ n, 0 ≤ g.pressureLevels n) ∧
        (∀ n, g.levelEnergy n ≤ g.maxEnergy) ∧
        (∀ n, 0 ≤ g.outPowerMax n ∧ 0 ≤ g.inPowerMax n) ∧
        (∀ n, 0 ≤ g.outWeight n ∧ 0 ≤ g.inWeight n) ∧
        0 ≤ g.totalOutMax ∧
        0 ≤ g.totalInMax := by
  rw [StorageGrid.isWellFormed_def g]

/-- Every discrete threshold energy of a well-formed storage grid is nonnegative. -/
theorem StorageGrid.IsWellFormed.levelEnergy_nonneg {N : ℕ} {g : StorageGrid N}
    (hg : g.IsWellFormed) (n : Fin N) : 0 ≤ g.levelEnergy n := by
  rw [StorageGrid.levelEnergy_eq]
  exact mul_nonneg hg.1.le (hg.2.2.2.1 n)

/-- Discrete threshold energies of a well-formed storage grid are monotone in the level index. -/
theorem StorageGrid.IsWellFormed.levelEnergy_monotone {N : ℕ} {g : StorageGrid N}
    (hg : g.IsWellFormed) : Monotone g.levelEnergy := by
  intro i j hij
  rw [StorageGrid.levelEnergy_def, StorageGrid.levelEnergy_def]
  exact _root_.Papers.arxiv_2211_14080.levelEnergy_monotone hg.1.le hg.2.2.1 hij

end StorageGrid

/-! ### Per-level and weighted power flow bounds -/

section PowerBounds

/-- Per-level discharge and charge power flow bounds: `0 ≤ pOut ≤ y * pOutMax` and
`0 ≤ pIn ≤ yBar * pInMax`. -/
def IsPowerFlowBounded (y yBar pOut pIn pOutMax pInMax : ℝ) : Prop :=
  0 ≤ pOut ∧ pOut ≤ y * pOutMax ∧ 0 ≤ pIn ∧ pIn ≤ yBar * pInMax

lemma isPowerFlowBounded_def (y yBar pOut pIn pOutMax pInMax : ℝ) :
    IsPowerFlowBounded y yBar pOut pIn pOutMax pInMax =
      (0 ≤ pOut ∧ pOut ≤ y * pOutMax ∧ 0 ≤ pIn ∧ pIn ≤ yBar * pInMax) := by rfl

@[grind =]
lemma isPowerFlowBounded_iff (y yBar pOut pIn pOutMax pInMax : ℝ) :
    IsPowerFlowBounded y yBar pOut pIn pOutMax pInMax ↔
      0 ≤ pOut ∧ pOut ≤ y * pOutMax ∧ 0 ≤ pIn ∧ pIn ≤ yBar * pInMax := Iff.rfl

/-- Inactive discharge status (`y = 0`) forces zero discharge power (`pOut = 0`). -/
theorem IsPowerFlowBounded.out_eq_zero_of_y_eq_zero {y yBar pOut pIn pOutMax pInMax : ℝ}
    (h : IsPowerFlowBounded y yBar pOut pIn pOutMax pInMax) (hy : y = 0) :
    pOut = 0 := by
  have hp : pOut ≤ 0 := by simpa [hy] using h.2.1
  linarith [h.1]

/-- Inactive inverse status (`yBar = 0`) forces zero charge power (`pIn = 0`). -/
theorem IsPowerFlowBounded.in_eq_zero_of_yBar_eq_zero {y yBar pOut pIn pOutMax pInMax : ℝ}
    (h : IsPowerFlowBounded y yBar pOut pIn pOutMax pInMax) (hyBar : yBar = 0) :
    pIn = 0 := by
  have hp : pIn ≤ 0 := by simpa [hyBar] using h.2.2.2
  linarith [h.2.2.1]

/-- Strictly positive discharge power with binary status `y` forces `y = 1`. -/
theorem IsPowerFlowBounded.y_eq_one_of_out_pos {y yBar pOut pIn pOutMax pInMax : ℝ}
    (h : IsPowerFlowBounded y yBar pOut pIn pOutMax pInMax)
    (hy : Optimization.IsBinary y) (hp : 0 < pOut) :
    y = 1 :=
  hy.eq_one_of_ne_zero fun hy0 ↦ hp.ne' (h.out_eq_zero_of_y_eq_zero hy0)

/-- Strictly positive charge power with binary inverse status `yBar` forces `yBar = 1`. -/
theorem IsPowerFlowBounded.yBar_eq_one_of_in_pos {y yBar pOut pIn pOutMax pInMax : ℝ}
    (h : IsPowerFlowBounded y yBar pOut pIn pOutMax pInMax)
    (hyBar : Optimization.IsBinary yBar) (hp : 0 < pIn) :
    yBar = 1 :=
  hyBar.eq_one_of_ne_zero fun hy0 ↦ hp.ne' (h.in_eq_zero_of_yBar_eq_zero hy0)

/-- Under binary `y` and complementary sum `y + yBar = 1`, discharge and charge flows at the
same level cannot simultaneously be strictly positive. -/
theorem IsPowerFlowBounded.not_both_pos_of_sum_eq_one {y yBar pOut pIn pOutMax pInMax : ℝ}
    (h : IsPowerFlowBounded y yBar pOut pIn pOutMax pInMax)
    (hy : Optimization.IsBinary y) (hsum : y + yBar = 1) :
    ¬ (0 < pOut ∧ 0 < pIn) := by
  rintro ⟨hpOut, hpIn⟩
  have hy1 : y = 1 := h.y_eq_one_of_out_pos hy hpOut
  have hyBar0 : yBar = 0 := by linarith
  exact hpIn.ne' (h.in_eq_zero_of_yBar_eq_zero hyBar0)

/-- Weighted total power flow limit across `N` discrete levels:
`∑ n : Fin N, flows n * weights n ≤ totalMax`. -/
def IsWeightedFlowBounded {N : ℕ} (weights flows : Fin N → ℝ) (totalMax : ℝ) : Prop :=
  ∑ n : Fin N, flows n * weights n ≤ totalMax

lemma isWeightedFlowBounded_def {N : ℕ} (weights flows : Fin N → ℝ) (totalMax : ℝ) :
    IsWeightedFlowBounded weights flows totalMax =
      (∑ n : Fin N, flows n * weights n ≤ totalMax) := by rfl

@[simp, grind =]
lemma isWeightedFlowBounded_iff {N : ℕ} (weights flows : Fin N → ℝ) (totalMax : ℝ) :
    IsWeightedFlowBounded weights flows totalMax ↔
      ∑ n : Fin N, flows n * weights n ≤ totalMax := Iff.rfl

/-- Individual power flow bound `flows n ≤ totalMax / weights n` induced by a weighted total
limit when all weights and flows are nonnegative and `weights n > 0`. -/
theorem IsWeightedFlowBounded.le_div_of_pos {N : ℕ} {weights flows : Fin N → ℝ}
    {totalMax : ℝ} (h : IsWeightedFlowBounded weights flows totalMax)
    (hweights : ∀ m, 0 ≤ weights m) (hflows : ∀ m, 0 ≤ flows m)
    {n : Fin N} (hw : 0 < weights n) :
    flows n ≤ totalMax / weights n := by
  have hsingle : flows n * weights n ≤ ∑ m : Fin N, flows m * weights m :=
    Finset.single_le_sum (fun m _ ↦ mul_nonneg (hflows m) (hweights m)) (Finset.mem_univ n)
  exact (le_div_iff₀ hw).mpr (hsingle.trans ((isWeightedFlowBounded_iff _ _ _).mp h))

end PowerBounds

/-! ### Instantaneous multi-level feasibility and thermodynamic pressure ordering -/

section InstantFeasible

/-- Instantaneous feasibility of storage energy `energy`, status triples `(y, yHat, yBar)`, and
power flows `(pOut, pIn)` on storage grid `g`: `energy ∈ [0, g.maxEnergy]`, complementary ratio
linearizations at positive levels (and fixed active status at zero-energy levels), per-level power
flow bounds, and weighted total outflow and inflow limits. -/
def IsStorageInstantFeasible {N : ℕ} (g : StorageGrid N) (energy : ℝ)
    (y yHat yBar pOut pIn : Fin N → ℝ) : Prop :=
  0 ≤ energy ∧
    energy ≤ g.maxEnergy ∧
    (∀ n,
      (0 < g.levelEnergy n →
        IsLinearStatusComplementary energy (g.levelEnergy n) g.maxEnergy
          (y n) (yHat n) (yBar n)) ∧
      (g.levelEnergy n = 0 → y n = 1 ∧ yHat n = 1 ∧ yBar n = 0)) ∧
    (∀ n, IsPowerFlowBounded (y n) (yBar n) (pOut n) (pIn n)
      (g.outPowerMax n) (g.inPowerMax n)) ∧
    IsWeightedFlowBounded g.outWeight pOut g.totalOutMax ∧
    IsWeightedFlowBounded g.inWeight pIn g.totalInMax

lemma isStorageInstantFeasible_def {N : ℕ} (g : StorageGrid N) (energy : ℝ)
    (y yHat yBar pOut pIn : Fin N → ℝ) :
    IsStorageInstantFeasible g energy y yHat yBar pOut pIn =
      (0 ≤ energy ∧
        energy ≤ g.maxEnergy ∧
        (∀ n,
          (0 < g.levelEnergy n →
            IsLinearStatusComplementary energy (g.levelEnergy n) g.maxEnergy
              (y n) (yHat n) (yBar n)) ∧
          (g.levelEnergy n = 0 → y n = 1 ∧ yHat n = 1 ∧ yBar n = 0)) ∧
        (∀ n, IsPowerFlowBounded (y n) (yBar n) (pOut n) (pIn n)
          (g.outPowerMax n) (g.inPowerMax n)) ∧
        IsWeightedFlowBounded g.outWeight pOut g.totalOutMax ∧
        IsWeightedFlowBounded g.inWeight pIn g.totalInMax) := by rfl

@[grind =]
lemma isStorageInstantFeasible_iff {N : ℕ} (g : StorageGrid N) (energy : ℝ)
    (y yHat yBar pOut pIn : Fin N → ℝ) :
    IsStorageInstantFeasible g energy y yHat yBar pOut pIn ↔
      0 ≤ energy ∧
        energy ≤ g.maxEnergy ∧
        (∀ n,
          (0 < g.levelEnergy n →
            IsLinearStatusComplementary energy (g.levelEnergy n) g.maxEnergy
              (y n) (yHat n) (yBar n)) ∧
          (g.levelEnergy n = 0 → y n = 1 ∧ yHat n = 1 ∧ yBar n = 0)) ∧
        (∀ n, IsPowerFlowBounded (y n) (yBar n) (pOut n) (pIn n)
          (g.outPowerMax n) (g.inPowerMax n)) ∧
        IsWeightedFlowBounded g.outWeight pOut g.totalOutMax ∧
        IsWeightedFlowBounded g.inWeight pIn g.totalInMax := by
  rw [isStorageInstantFeasible_def g]

/-- If storage energy is strictly below a positive threshold `g.levelEnergy n`, then discharge
power at level `n` must vanish. -/
theorem IsStorageInstantFeasible.out_eq_zero_of_lt {N : ℕ} {g : StorageGrid N} {energy : ℝ}
    {y yHat yBar pOut pIn : Fin N → ℝ}
    (h : IsStorageInstantFeasible g energy y yHat yBar pOut pIn)
    {n : Fin N} (hn : 0 < g.levelEnergy n) (hlt : energy < g.levelEnergy n) :
    pOut n = 0 := by
  have hcomp := (h.2.2.1 n).1 hn
  have hy0 : y n = 0 := ((isLinearStatusComplementary_iff _ _ _ _ _ _).mp hcomp).1.eq_zero_of_lt
    hn hlt
  exact (h.2.2.2.1 n).out_eq_zero_of_y_eq_zero hy0

/-- At a zero-energy level (`g.levelEnergy n = 0`), charge power `pIn n` must vanish. -/
theorem IsStorageInstantFeasible.in_eq_zero_of_level_zero {N : ℕ} {g : StorageGrid N} {energy : ℝ}
    {y yHat yBar pOut pIn : Fin N → ℝ}
    (h : IsStorageInstantFeasible g energy y yHat yBar pOut pIn)
    {n : Fin N} (hzero : g.levelEnergy n = 0) :
    pIn n = 0 := by
  have hyBar0 : yBar n = 0 := ((h.2.2.1 n).2 hzero).2.2
  exact (h.2.2.2.1 n).in_eq_zero_of_yBar_eq_zero hyBar0

/-- If storage energy exceeds a nonnegative threshold `g.levelEnergy n`, then charge power at
level `n` must vanish. -/
theorem IsStorageInstantFeasible.in_eq_zero_of_gt {N : ℕ} {g : StorageGrid N} {energy : ℝ}
    {y yHat yBar pOut pIn : Fin N → ℝ}
    (h : IsStorageInstantFeasible g energy y yHat yBar pOut pIn)
    {n : Fin N} (hnonneg : 0 ≤ g.levelEnergy n) (hgt : g.levelEnergy n < energy) :
    pIn n = 0 := by
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · exact h.in_eq_zero_of_level_zero hzero.symm
  · have hmax : 0 < g.maxEnergy := lt_of_le_of_lt hnonneg (lt_of_lt_of_le hgt h.2.1)
    have hcomp := (h.2.2.1 n).1 hpos
    have hyBar0 : yBar n = 0 := (hcomp.toFull.yHat_eq_one_and_yBar_eq_zero_of_gt hmax hgt).2
    exact (h.2.2.2.1 n).in_eq_zero_of_yBar_eq_zero hyBar0

/-- Strictly positive discharge power at a positive level `i` certifies `g.levelEnergy i ≤ energy`.
-/
theorem IsStorageInstantFeasible.level_le_of_out_pos {N : ℕ} {g : StorageGrid N} {energy : ℝ}
    {y yHat yBar pOut pIn : Fin N → ℝ}
    (h : IsStorageInstantFeasible g energy y yHat yBar pOut pIn)
    {i : Fin N} (hi : 0 < g.levelEnergy i) (hp : 0 < pOut i) :
    g.levelEnergy i ≤ energy := by
  by_contra hlt
  push Not at hlt
  exact hp.ne' (h.out_eq_zero_of_lt hi hlt)

/-- Strictly positive charge power at a nonnegative level `j` certifies `energy ≤ g.levelEnergy j`.
-/
theorem IsStorageInstantFeasible.le_level_of_in_pos {N : ℕ} {g : StorageGrid N} {energy : ℝ}
    {y yHat yBar pOut pIn : Fin N → ℝ}
    (h : IsStorageInstantFeasible g energy y yHat yBar pOut pIn)
    {j : Fin N} (hj : 0 ≤ g.levelEnergy j) (hp : 0 < pIn j) :
    energy ≤ g.levelEnergy j := by
  by_contra hgt
  push Not at hgt
  exact hp.ne' (h.in_eq_zero_of_gt hj hgt)

/-- Thermodynamic pressure ordering: whenever discharge at positive level `i` and charge at
nonnegative level `j` are both strictly positive under `0 < g.cE`, the storage energy lies in
`[g.levelEnergy i, g.levelEnergy j]` and `g.pressureLevels i ≤ g.pressureLevels j`. -/
theorem IsStorageInstantFeasible.pressure_ordering_of_pos {N : ℕ} {g : StorageGrid N}
    {energy : ℝ} {y yHat yBar pOut pIn : Fin N → ℝ}
    (h : IsStorageInstantFeasible g energy y yHat yBar pOut pIn)
    (hcE : 0 < g.cE) {i j : Fin N} (hi : 0 < g.levelEnergy i) (hj : 0 ≤ g.levelEnergy j)
    (hpOut : 0 < pOut i) (hpIn : 0 < pIn j) :
    g.levelEnergy i ≤ energy ∧ energy ≤ g.levelEnergy j ∧ g.pressureLevels i ≤ g.pressureLevels j :=
  by
  have hlo : g.levelEnergy i ≤ energy := h.level_le_of_out_pos hi hpOut
  have hhi : energy ≤ g.levelEnergy j := h.le_level_of_in_pos hj hpIn
  have hle : g.levelEnergy i ≤ g.levelEnergy j := hlo.trans hhi
  rw [StorageGrid.levelEnergy_eq, StorageGrid.levelEnergy_eq] at hle
  exact ⟨hlo, hhi, (mul_le_mul_iff_right₀ hcE).mp hle⟩

/-- At any nonnegative energy level `n`, instantaneous feasibility forbids simultaneous strictly
positive discharge and charge flows. -/
theorem IsStorageInstantFeasible.not_out_and_in_pos {N : ℕ} {g : StorageGrid N} {energy : ℝ}
    {y yHat yBar pOut pIn : Fin N → ℝ}
    (h : IsStorageInstantFeasible g energy y yHat yBar pOut pIn)
    {n : Fin N} (hn : 0 ≤ g.levelEnergy n) :
    ¬ (0 < pOut n ∧ 0 < pIn n) := by
  rcases eq_or_lt_of_le hn with hzero | hpos
  · rintro ⟨_, hpIn⟩
    exact hpIn.ne' (h.in_eq_zero_of_level_zero hzero.symm)
  · have hcomp := (h.2.2.1 n).1 hpos
    obtain ⟨hrel, hsum⟩ := (isLinearStatusComplementary_iff _ _ _ _ _ _).mp hcomp
    have hy : Optimization.IsBinary (y n) :=
      ((isLinearStatusRelaxed_iff _ _ _ _ _ _).mp hrel).1
    exact (h.2.2.2.1 n).not_both_pos_of_sum_eq_one hy hsum.symm

/-- On a well-formed grid, instantaneous feasibility bounds each discharge flow `pOut n` by
`g.totalOutMax / g.outWeight n` whenever `0 < g.outWeight n`. -/
theorem IsStorageInstantFeasible.out_le_div_of_pos {N : ℕ} {g : StorageGrid N} {energy : ℝ}
    {y yHat yBar pOut pIn : Fin N → ℝ}
    (h : IsStorageInstantFeasible g energy y yHat yBar pOut pIn)
    (hg : g.IsWellFormed) {n : Fin N} (hw : 0 < g.outWeight n) :
    pOut n ≤ g.totalOutMax / g.outWeight n :=
  h.2.2.2.2.1.le_div_of_pos (fun m ↦ (hg.2.2.2.2.2.2.1 m).1)
    (fun m ↦ (h.2.2.2.1 m).1) hw

/-- On a well-formed grid, instantaneous feasibility bounds each charge flow `pIn n` by
`g.totalInMax / g.inWeight n` whenever `0 < g.inWeight n`. -/
theorem IsStorageInstantFeasible.in_le_div_of_pos {N : ℕ} {g : StorageGrid N} {energy : ℝ}
    {y yHat yBar pOut pIn : Fin N → ℝ}
    (h : IsStorageInstantFeasible g energy y yHat yBar pOut pIn)
    (hg : g.IsWellFormed) {n : Fin N} (hw : 0 < g.inWeight n) :
    pIn n ≤ g.totalInMax / g.inWeight n :=
  h.2.2.2.2.2.le_div_of_pos (fun m ↦ (hg.2.2.2.2.2.2.1 m).2)
    (fun m ↦ (h.2.2.2.1 m).2.2.1) hw

end InstantFeasible

/-! ### Discrete-time reformulation and level-crossing prevention -/

section DiscreteTime

/-- Discrete-time multi-level storage schedule over `T` time intervals on an `N`-level grid,
recording interval durations `dt`, boundary energies `energy`, status trajectories
`(y, yHat, yBar)`, and power flow trajectories `(pOut, pIn)`. -/
@[ext]
structure DiscreteStorageSchedule (N T : ℕ) where
  /-- Time step lengths `Δt_t` for `t : Fin T`. -/
  dt : Fin T → ℝ
  /-- Storage energy content `E_k` at time grid points `k : Fin (T + 1)`. -/
  energy : Fin (T + 1) → ℝ
  /-- Active level status `y_{n,t}` for level `n` and interval `t`. -/
  y : Fin N → Fin T → ℝ
  /-- Auxiliary upper-bound status `ŷ_{n,t}` for level `n` and interval `t`. -/
  yHat : Fin N → Fin T → ℝ
  /-- Inverse status `ȳ_{n,t}` for level `n` and interval `t`. -/
  yBar : Fin N → Fin T → ℝ
  /-- Discharge power flow `P_{out, n, t}` at level `n` over interval `t`. -/
  pOut : Fin N → Fin T → ℝ
  /-- Charge power flow `P_{in, n, t}` at level `n` over interval `t`. -/
  pIn : Fin N → Fin T → ℝ

/-- Discrete-time storage schedule feasibility using the end-of-step energy `s.energy t.succ` in
the complementary status linearization (preventing discrete-time level crossing). -/
def IsDiscreteStorageFeasible {N T : ℕ} (g : StorageGrid N)
    (s : DiscreteStorageSchedule N T) : Prop :=
  0 < g.maxEnergy ∧
    (∀ t, 0 < s.dt t) ∧
    (∀ k, 0 ≤ s.energy k ∧ s.energy k ≤ g.maxEnergy) ∧
    (∀ t, s.energy t.succ =
      s.energy t.castSucc + s.dt t * ((∑ n, s.pIn n t) - (∑ n, s.pOut n t))) ∧
    (∀ n t,
      (0 < g.levelEnergy n →
        IsLinearStatusComplementary (s.energy t.succ) (g.levelEnergy n) g.maxEnergy
          (s.y n t) (s.yHat n t) (s.yBar n t)) ∧
      (g.levelEnergy n = 0 → s.y n t = 1 ∧ s.yHat n t = 1 ∧ s.yBar n t = 0) ∧
      IsPowerFlowBounded (s.y n t) (s.yBar n t) (s.pOut n t) (s.pIn n t)
        (g.outPowerMax n) (g.inPowerMax n)) ∧
    (∀ t,
      IsWeightedFlowBounded g.outWeight (fun n ↦ s.pOut n t) g.totalOutMax ∧
      IsWeightedFlowBounded g.inWeight (fun n ↦ s.pIn n t) g.totalInMax)

lemma isDiscreteStorageFeasible_def {N T : ℕ} (g : StorageGrid N)
    (s : DiscreteStorageSchedule N T) :
    IsDiscreteStorageFeasible g s =
      (0 < g.maxEnergy ∧
        (∀ t, 0 < s.dt t) ∧
        (∀ k, 0 ≤ s.energy k ∧ s.energy k ≤ g.maxEnergy) ∧
        (∀ t, s.energy t.succ =
          s.energy t.castSucc + s.dt t * ((∑ n, s.pIn n t) - (∑ n, s.pOut n t))) ∧
        (∀ n t,
          (0 < g.levelEnergy n →
            IsLinearStatusComplementary (s.energy t.succ) (g.levelEnergy n) g.maxEnergy
              (s.y n t) (s.yHat n t) (s.yBar n t)) ∧
          (g.levelEnergy n = 0 → s.y n t = 1 ∧ s.yHat n t = 1 ∧ s.yBar n t = 0) ∧
          IsPowerFlowBounded (s.y n t) (s.yBar n t) (s.pOut n t) (s.pIn n t)
            (g.outPowerMax n) (g.inPowerMax n)) ∧
        (∀ t,
          IsWeightedFlowBounded g.outWeight (fun n ↦ s.pOut n t) g.totalOutMax ∧
          IsWeightedFlowBounded g.inWeight (fun n ↦ s.pIn n t) g.totalInMax)) := by rfl

@[grind =]
lemma isDiscreteStorageFeasible_iff {N T : ℕ} (g : StorageGrid N)
    (s : DiscreteStorageSchedule N T) :
    IsDiscreteStorageFeasible g s ↔
      0 < g.maxEnergy ∧
        (∀ t, 0 < s.dt t) ∧
        (∀ k, 0 ≤ s.energy k ∧ s.energy k ≤ g.maxEnergy) ∧
        (∀ t, s.energy t.succ =
          s.energy t.castSucc + s.dt t * ((∑ n, s.pIn n t) - (∑ n, s.pOut n t))) ∧
        (∀ n t,
          (0 < g.levelEnergy n →
            IsLinearStatusComplementary (s.energy t.succ) (g.levelEnergy n) g.maxEnergy
              (s.y n t) (s.yHat n t) (s.yBar n t)) ∧
          (g.levelEnergy n = 0 → s.y n t = 1 ∧ s.yHat n t = 1 ∧ s.yBar n t = 0) ∧
          IsPowerFlowBounded (s.y n t) (s.yBar n t) (s.pOut n t) (s.pIn n t)
            (g.outPowerMax n) (g.inPowerMax n)) ∧
        (∀ t,
          IsWeightedFlowBounded g.outWeight (fun n ↦ s.pOut n t) g.totalOutMax ∧
          IsWeightedFlowBounded g.inWeight (fun n ↦ s.pIn n t) g.totalInMax) := by
  rw [isDiscreteStorageFeasible_def g s]

/-- Naive start-of-step discrete-time storage feasibility using `s.energy t.castSucc` instead of
`s.energy t.succ` in the complementary status linearization. -/
def IsNaiveStartStepFeasible {N T : ℕ} (g : StorageGrid N)
    (s : DiscreteStorageSchedule N T) : Prop :=
  0 < g.maxEnergy ∧
    (∀ t, 0 < s.dt t) ∧
    (∀ k, 0 ≤ s.energy k ∧ s.energy k ≤ g.maxEnergy) ∧
    (∀ t, s.energy t.succ =
      s.energy t.castSucc + s.dt t * ((∑ n, s.pIn n t) - (∑ n, s.pOut n t))) ∧
    (∀ n t,
      (0 < g.levelEnergy n →
        IsLinearStatusComplementary (s.energy t.castSucc) (g.levelEnergy n) g.maxEnergy
          (s.y n t) (s.yHat n t) (s.yBar n t)) ∧
      (g.levelEnergy n = 0 → s.y n t = 1 ∧ s.yHat n t = 1 ∧ s.yBar n t = 0) ∧
      IsPowerFlowBounded (s.y n t) (s.yBar n t) (s.pOut n t) (s.pIn n t)
        (g.outPowerMax n) (g.inPowerMax n)) ∧
    (∀ t,
      IsWeightedFlowBounded g.outWeight (fun n ↦ s.pOut n t) g.totalOutMax ∧
      IsWeightedFlowBounded g.inWeight (fun n ↦ s.pIn n t) g.totalInMax)

lemma isNaiveStartStepFeasible_def {N T : ℕ} (g : StorageGrid N)
    (s : DiscreteStorageSchedule N T) :
    IsNaiveStartStepFeasible g s =
      (0 < g.maxEnergy ∧
        (∀ t, 0 < s.dt t) ∧
        (∀ k, 0 ≤ s.energy k ∧ s.energy k ≤ g.maxEnergy) ∧
        (∀ t, s.energy t.succ =
          s.energy t.castSucc + s.dt t * ((∑ n, s.pIn n t) - (∑ n, s.pOut n t))) ∧
        (∀ n t,
          (0 < g.levelEnergy n →
            IsLinearStatusComplementary (s.energy t.castSucc) (g.levelEnergy n) g.maxEnergy
              (s.y n t) (s.yHat n t) (s.yBar n t)) ∧
          (g.levelEnergy n = 0 → s.y n t = 1 ∧ s.yHat n t = 1 ∧ s.yBar n t = 0) ∧
          IsPowerFlowBounded (s.y n t) (s.yBar n t) (s.pOut n t) (s.pIn n t)
            (g.outPowerMax n) (g.inPowerMax n)) ∧
        (∀ t,
          IsWeightedFlowBounded g.outWeight (fun n ↦ s.pOut n t) g.totalOutMax ∧
          IsWeightedFlowBounded g.inWeight (fun n ↦ s.pIn n t) g.totalInMax)) := by rfl

@[grind =]
lemma isNaiveStartStepFeasible_iff {N T : ℕ} (g : StorageGrid N)
    (s : DiscreteStorageSchedule N T) :
    IsNaiveStartStepFeasible g s ↔
      0 < g.maxEnergy ∧
        (∀ t, 0 < s.dt t) ∧
        (∀ k, 0 ≤ s.energy k ∧ s.energy k ≤ g.maxEnergy) ∧
        (∀ t, s.energy t.succ =
          s.energy t.castSucc + s.dt t * ((∑ n, s.pIn n t) - (∑ n, s.pOut n t))) ∧
        (∀ n t,
          (0 < g.levelEnergy n →
            IsLinearStatusComplementary (s.energy t.castSucc) (g.levelEnergy n) g.maxEnergy
              (s.y n t) (s.yHat n t) (s.yBar n t)) ∧
          (g.levelEnergy n = 0 → s.y n t = 1 ∧ s.yHat n t = 1 ∧ s.yBar n t = 0) ∧
          IsPowerFlowBounded (s.y n t) (s.yBar n t) (s.pOut n t) (s.pIn n t)
            (g.outPowerMax n) (g.inPowerMax n)) ∧
        (∀ t,
          IsWeightedFlowBounded g.outWeight (fun n ↦ s.pOut n t) g.totalOutMax ∧
          IsWeightedFlowBounded g.inWeight (fun n ↦ s.pIn n t) g.totalInMax) := by
  rw [isNaiveStartStepFeasible_def g s]

/-- At each discrete time step `t`, a feasible schedule induces instantaneous feasibility at the
end-of-step energy `s.energy t.succ`. -/
theorem IsDiscreteStorageFeasible.instantFeasible_succ {N T : ℕ} {g : StorageGrid N}
    {s : DiscreteStorageSchedule N T} (h : IsDiscreteStorageFeasible g s) (t : Fin T) :
    IsStorageInstantFeasible g (s.energy t.succ) (fun n ↦ s.y n t) (fun n ↦ s.yHat n t)
      (fun n ↦ s.yBar n t) (fun n ↦ s.pOut n t) (fun n ↦ s.pIn n t) :=
  ⟨(h.2.2.1 t.succ).1, (h.2.2.1 t.succ).2,
    fun n ↦ ⟨(h.2.2.2.2.1 n t).1, (h.2.2.2.2.1 n t).2.1⟩,
    fun n ↦ (h.2.2.2.2.1 n t).2.2, (h.2.2.2.2.2 t).1, (h.2.2.2.2.2 t).2⟩

/-- Discrete-time downward non-crossing: strictly positive discharge `s.pOut n t > 0` at a
positive level `g.levelEnergy n > 0` enforces `g.levelEnergy n ≤ s.energy t.succ`. -/
theorem IsDiscreteStorageFeasible.level_le_endEnergy_of_out_pos {N T : ℕ} {g : StorageGrid N}
    {s : DiscreteStorageSchedule N T} (h : IsDiscreteStorageFeasible g s)
    {n : Fin N} {t : Fin T} (hn : 0 < g.levelEnergy n) (hp : 0 < s.pOut n t) :
    g.levelEnergy n ≤ s.energy t.succ :=
  (h.instantFeasible_succ t).level_le_of_out_pos hn hp

/-- Discrete-time upward non-crossing: strictly positive charge `s.pIn n t > 0` at a nonnegative
level `g.levelEnergy n ≥ 0` enforces `s.energy t.succ ≤ g.levelEnergy n`. -/
theorem IsDiscreteStorageFeasible.endEnergy_le_level_of_in_pos {N T : ℕ} {g : StorageGrid N}
    {s : DiscreteStorageSchedule N T} (h : IsDiscreteStorageFeasible g s)
    {n : Fin N} {t : Fin T} (hn : 0 ≤ g.levelEnergy n) (hp : 0 < s.pIn n t) :
    s.energy t.succ ≤ g.levelEnergy n :=
  (h.instantFeasible_succ t).le_level_of_in_pos hn hp

/-- Discrete-time thermodynamic pressure ordering: at step `t`, strictly positive discharge at a
positive level `i` and strictly positive charge at a nonnegative level `j` under `0 < g.cE` imply
`g.levelEnergy i ≤ s.energy t.succ ≤ g.levelEnergy j` and `g.pressureLevels i ≤ g.pressureLevels j`.
-/
theorem IsDiscreteStorageFeasible.pressure_ordering_of_pos {N T : ℕ} {g : StorageGrid N}
    {s : DiscreteStorageSchedule N T} (h : IsDiscreteStorageFeasible g s)
    (hcE : 0 < g.cE) {i j : Fin N} {t : Fin T} (hi : 0 < g.levelEnergy i)
    (hj : 0 ≤ g.levelEnergy j) (hpOut : 0 < s.pOut i t) (hpIn : 0 < s.pIn j t) :
    g.levelEnergy i ≤ s.energy t.succ ∧
      s.energy t.succ ≤ g.levelEnergy j ∧
      g.pressureLevels i ≤ g.pressureLevels j :=
  (h.instantFeasible_succ t).pressure_ordering_of_pos hcE hi hj hpOut hpIn

/-- Lowest zero-energy level inflow always vanishes in a feasible discrete-time schedule. -/
theorem IsDiscreteStorageFeasible.in_eq_zero_of_level_zero {N T : ℕ} {g : StorageGrid N}
    {s : DiscreteStorageSchedule N T} (h : IsDiscreteStorageFeasible g s)
    {n : Fin N} (t : Fin T) (hzero : g.levelEnergy n = 0) :
    s.pIn n t = 0 :=
  (h.instantFeasible_succ t).in_eq_zero_of_level_zero hzero

/-- At a maximum-energy level `g.levelEnergy n = g.maxEnergy`, whenever there is no simultaneous
inflow (`∀ m, s.pIn m t = 0`), discharge power `s.pOut n t` must vanish. -/
theorem IsDiscreteStorageFeasible.out_eq_zero_at_maxEnergy_of_no_inflow {N T : ℕ}
    {g : StorageGrid N} {s : DiscreteStorageSchedule N T} (h : IsDiscreteStorageFeasible g s)
    {n : Fin N} {t : Fin T} (hmax : g.levelEnergy n = g.maxEnergy)
    (hin : ∀ m, s.pIn m t = 0) :
    s.pOut n t = 0 := by
  have hp_nonneg : 0 ≤ s.pOut n t := (h.2.2.2.2.1 n t).2.2.1
  by_contra hp_ne
  have hp_pos : 0 < s.pOut n t := lt_of_le_of_ne hp_nonneg (Ne.symm hp_ne)
  have hn_pos : 0 < g.levelEnergy n := by linarith [h.1]
  have hend_ge : g.maxEnergy ≤ s.energy t.succ := by
    rw [← hmax]
    exact h.level_le_endEnergy_of_out_pos hn_pos hp_pos
  have hsum_in : ∑ m : Fin N, s.pIn m t = 0 :=
    Finset.sum_eq_zero fun m _ ↦ hin m
  have hsum_out : 0 < ∑ m : Fin N, s.pOut m t :=
    lt_of_lt_of_le hp_pos
      (Finset.single_le_sum (fun m _ ↦ (h.2.2.2.2.1 m t).2.2.1) (Finset.mem_univ n))
  have hbal := h.2.2.2.1 t
  have hdt : 0 < s.dt t := h.2.1 t
  have hcast_le : s.energy t.castSucc ≤ g.maxEnergy := (h.2.2.1 t.castSucc).2
  have hdrop : s.dt t * ((∑ m, s.pIn m t) - (∑ m, s.pOut m t)) < 0 := by
    rw [hsum_in, zero_sub]
    exact mul_neg_of_pos_of_neg hdt (neg_lt_zero.mpr hsum_out)
  linarith

/-- At the unique maximum-energy level `g.levelEnergy n = g.maxEnergy` (with all other levels
nonnegative and strictly below `g.maxEnergy`), discharge power `s.pOut n t` vanishes
unconditionally. -/
theorem IsDiscreteStorageFeasible.out_eq_zero_at_maxEnergy_of_lt {N T : ℕ}
    {g : StorageGrid N} {s : DiscreteStorageSchedule N T} (h : IsDiscreteStorageFeasible g s)
    (hnonneg : ∀ m, 0 ≤ g.levelEnergy m) {n : Fin N} (t : Fin T)
    (hmax : g.levelEnergy n = g.maxEnergy) (hlt : ∀ m, m ≠ n → g.levelEnergy m < g.maxEnergy) :
    s.pOut n t = 0 := by
  have hp_nonneg : 0 ≤ s.pOut n t := (h.2.2.2.2.1 n t).2.2.1
  by_contra hp_ne
  have hp_pos : 0 < s.pOut n t := lt_of_le_of_ne hp_nonneg (Ne.symm hp_ne)
  have hn_pos : 0 < g.levelEnergy n := by linarith [h.1]
  have hend_ge : g.maxEnergy ≤ s.energy t.succ := by
    rw [← hmax]
    exact h.level_le_endEnergy_of_out_pos hn_pos hp_pos
  have hend_eq : s.energy t.succ = g.maxEnergy := le_antisymm (h.2.2.1 t.succ).2 hend_ge
  have hin_zero : ∀ m, s.pIn m t = 0 := by
    intro m
    rcases eq_or_ne m n with rfl | hne
    · have hnot := (h.instantFeasible_succ t).not_out_and_in_pos (hnonneg m)
      have hpIn_nonneg : 0 ≤ s.pIn m t := (h.2.2.2.2.1 m t).2.2.2.2.1
      by_contra hm_ne
      exact hnot ⟨hp_pos, lt_of_le_of_ne hpIn_nonneg (Ne.symm hm_ne)⟩
    · have hmlt : g.levelEnergy m < s.energy t.succ := by
        rw [hend_eq]
        exact hlt m hne
      exact (h.instantFeasible_succ t).in_eq_zero_of_gt (hnonneg m) hmlt
  exact absurd (h.out_eq_zero_at_maxEnergy_of_no_inflow hmax hin_zero) hp_ne

end DiscreteTime

/-! ### Five-level storage grid, naive counterexample, and two-step witness -/

section FiveLevelGrid

/-- Normalized five-level discrete pressure fractions `[0, 0.3, 0.6, 0.9, 1]`. -/
noncomputable def fiveLevelPressures : Fin 5 → ℝ :=
  ![0, 3 / 10, 6 / 10, 9 / 10, 1]

lemma fiveLevelPressures_def :
    fiveLevelPressures = ![0, 3 / 10, 6 / 10, 9 / 10, 1] := by rfl

/-- All five normalized pressure fractions are nonnegative. -/
theorem fiveLevelPressures_nonneg (n : Fin 5) : 0 ≤ fiveLevelPressures n := by
  rw [fiveLevelPressures_def]
  fin_cases n <;> norm_num

/-- All five normalized pressure fractions are at most `1`. -/
theorem fiveLevelPressures_le_one (n : Fin 5) : fiveLevelPressures n ≤ 1 := by
  rw [fiveLevelPressures_def]
  fin_cases n <;> norm_num

/-- The five normalized pressure fractions are strictly increasing. -/
theorem fiveLevelPressures_strictMono : StrictMono fiveLevelPressures := by
  intro i j hij
  rw [fiveLevelPressures_def]
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue] at hij ⊢ <;>
    try contradiction
  all_goals norm_num

/-- Five-level storage grid whose discrete energy thresholds equal `[0, 0.3, 0.6, 0.9, 1] * Emax`
(when `cE ≠ 0`), with uniform per-level power limits and weights. -/
noncomputable def fiveLevelGrid
    (cE Emax pOutMax pInMax wOut wIn totalOutMax totalInMax : ℝ) : StorageGrid 5 where
  cE := cE
  maxEnergy := Emax
  pressureLevels := fun n ↦ (Emax / cE) * fiveLevelPressures n
  outPowerMax := fun _ ↦ pOutMax
  inPowerMax := fun _ ↦ pInMax
  outWeight := fun _ ↦ wOut
  inWeight := fun _ ↦ wIn
  totalOutMax := totalOutMax
  totalInMax := totalInMax

lemma fiveLevelGrid_def (cE Emax pOutMax pInMax wOut wIn totalOutMax totalInMax : ℝ) :
    fiveLevelGrid cE Emax pOutMax pInMax wOut wIn totalOutMax totalInMax =
      { cE := cE
        maxEnergy := Emax
        pressureLevels := fun n ↦ (Emax / cE) * fiveLevelPressures n
        outPowerMax := fun _ ↦ pOutMax
        inPowerMax := fun _ ↦ pInMax
        outWeight := fun _ ↦ wOut
        inWeight := fun _ ↦ wIn
        totalOutMax := totalOutMax
        totalInMax := totalInMax } := by rfl

/-- When `cE ≠ 0`, the threshold energies of `fiveLevelGrid` are `[0, 0.3, 0.6, 0.9, 1] * Emax`.
-/
theorem fiveLevelGrid_levelEnergy_eq
    (cE Emax pOutMax pInMax wOut wIn totalOutMax totalInMax : ℝ)
    (hcE : cE ≠ 0) (n : Fin 5) :
    (fiveLevelGrid cE Emax pOutMax pInMax wOut wIn totalOutMax totalInMax).levelEnergy n =
      ![0, 3 / 10, 6 / 10, 9 / 10, 1] n * Emax := by
  rw [StorageGrid.levelEnergy_eq, fiveLevelGrid_def, ← fiveLevelPressures_def]
  dsimp only
  rw [← mul_assoc, mul_div_cancel₀ _ hcE, mul_comm]

/-- When `0 < cE` and `0 < Emax`, the threshold energies of `fiveLevelGrid` are strictly monotone.
-/
theorem fiveLevelGrid_strictMono_levelEnergy
    {cE Emax pOutMax pInMax wOut wIn totalOutMax totalInMax : ℝ}
    (hcE : 0 < cE) (hEmax : 0 < Emax) :
    StrictMono
      (fiveLevelGrid cE Emax pOutMax pInMax wOut wIn totalOutMax totalInMax).levelEnergy := by
  intro i j hij
  rw [fiveLevelGrid_levelEnergy_eq _ _ _ _ _ _ _ _ hcE.ne' i,
    fiveLevelGrid_levelEnergy_eq _ _ _ _ _ _ _ _ hcE.ne' j,
    ← fiveLevelPressures_def]
  exact mul_lt_mul_of_pos_right (fiveLevelPressures_strictMono hij) hEmax

/-- Well-formedness of `fiveLevelGrid` under positivity of `cE` and `Emax` and nonnegativity of
all power limits, weights, and total bounds. -/
theorem fiveLevelGrid_isWellFormed
    {cE Emax pOutMax pInMax wOut wIn totalOutMax totalInMax : ℝ}
    (hcE : 0 < cE) (hEmax : 0 < Emax) (hpOut : 0 ≤ pOutMax) (hpIn : 0 ≤ pInMax)
    (hwOut : 0 ≤ wOut) (hwIn : 0 ≤ wIn) (htOut : 0 ≤ totalOutMax) (htIn : 0 ≤ totalInMax) :
    (fiveLevelGrid cE Emax pOutMax pInMax wOut wIn totalOutMax totalInMax).IsWellFormed := by
  rw [StorageGrid.isWellFormed_iff]
  refine ⟨hcE, hEmax, ?_, ?_, ?_, fun _ ↦ ⟨hpOut, hpIn⟩, fun _ ↦ ⟨hwOut, hwIn⟩, htOut, htIn⟩
  · intro i j hij
    rw [fiveLevelGrid_def]
    exact mul_le_mul_of_nonneg_left (fiveLevelPressures_strictMono.monotone hij)
      (div_nonneg hEmax.le hcE.le)
  · intro n
    rw [fiveLevelGrid_def]
    exact mul_nonneg (div_nonneg hEmax.le hcE.le) (fiveLevelPressures_nonneg n)
  · intro n
    rw [fiveLevelGrid_levelEnergy_eq _ _ _ _ _ _ _ _ hcE.ne' n, ← fiveLevelPressures_def]
    exact mul_le_of_le_one_left hEmax.le (fiveLevelPressures_le_one n)

/-- Counterexample showing that `IsNaiveStartStepFeasible` allows completely emptying a full
well-formed 5-level storage (`E_0 = E_max = 10` down to `E_1 = 0`) in one step solely using the
highest pressure level (`n = Fin.last 4`), crossing every positive level, whereas
`IsDiscreteStorageFeasible` rules out this schedule. -/
theorem naive_start_step_crosses_all_levels :
    ∃ (g : StorageGrid 5) (s : DiscreteStorageSchedule 5 1),
      g.IsWellFormed ∧
      g.maxEnergy = 10 ∧
      IsNaiveStartStepFeasible g s ∧
      ¬ IsDiscreteStorageFeasible g s ∧
      s.energy 0 = g.maxEnergy ∧
      s.energy 1 = 0 ∧
      0 < s.pOut (Fin.last 4) 0 ∧
      (∀ n : Fin 5, n ≠ Fin.last 4 → s.pOut n 0 = 0) ∧
      (∀ n : Fin 5, s.pIn n 0 = 0) ∧
      (∀ n : Fin 5, 0 < g.levelEnergy n →
        s.energy 1 < g.levelEnergy n ∧ g.levelEnergy n ≤ s.energy 0) := by
  let g : StorageGrid 5 := fiveLevelGrid 1 10 10 10 1 1 10 10
  let s : DiscreteStorageSchedule 5 1 :=
    { dt := ![1]
      energy := ![10, 0]
      y := fun _ _ ↦ 1
      yHat := fun _ _ ↦ 1
      yBar := fun _ _ ↦ 0
      pOut := fun n _ ↦ if n = Fin.last 4 then 10 else 0
      pIn := fun _ _ ↦ 0 }
  have hg_wf : g.IsWellFormed :=
    fiveLevelGrid_isWellFormed (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnaive : IsNaiveStartStepFeasible g s := by
    rw [isNaiveStartStepFeasible_iff]
    refine ⟨hg_wf.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      fin_cases t
      norm_num [s]
    · intro k
      fin_cases k <;> norm_num [s, g, fiveLevelGrid_def]
    · intro t
      fin_cases t
      simp only [Fin.sum_univ_five]
      norm_num [s]
    · intro n t
      rcases Fin.eq_zero t with rfl
      refine ⟨?_, ?_, ?_⟩
      · intro hn_pos
        rw [isLinearStatusComplementary_iff, isLinearStatusRelaxed_iff]
        refine ⟨⟨Optimization.isBinary_one, ?_, ?_, by norm_num⟩, by norm_num⟩
        · have hn_le : g.levelEnergy n ≤ 10 := by
            simpa [g, fiveLevelGrid_def] using hg_wf.2.2.2.2.1 n
          simpa [s, g, fiveLevelGrid_def] using (one_le_div hn_pos).mpr hn_le
        · have hn_nonneg : 0 ≤ g.levelEnergy n := hg_wf.levelEnergy_nonneg n
          rw [show s.energy (0 : Fin 1).castSucc = 10 by norm_num [s],
            show g.maxEnergy = 10 by norm_num [g, fiveLevelGrid_def]]
          exact (div_le_one (by norm_num)).mpr (by linarith)
      · intro _
        norm_num [s]
      · rw [isPowerFlowBounded_iff]
        fin_cases n <;> norm_num [s, g, fiveLevelGrid_def]
    · intro t
      fin_cases t
      constructor
      · rw [isWeightedFlowBounded_iff, Fin.sum_univ_five]
        norm_num [s, g, fiveLevelGrid_def]
      · rw [isWeightedFlowBounded_iff, Fin.sum_univ_five]
        norm_num [s, g, fiveLevelGrid_def]
  have hnot_disc : ¬ IsDiscreteStorageFeasible g s := by
    intro hdisc
    have h4_pos : 0 < g.levelEnergy (Fin.last 4) := by
      rw [fiveLevelGrid_levelEnergy_eq _ _ _ _ _ _ _ _ (by norm_num)]
      norm_num
    have hp4_pos : 0 < s.pOut (Fin.last 4) 0 := by norm_num [s]
    have hle := hdisc.level_le_endEnergy_of_out_pos h4_pos hp4_pos
    rw [fiveLevelGrid_levelEnergy_eq _ _ _ _ _ _ _ _ (by norm_num)] at hle
    norm_num [s] at hle
  refine ⟨g, s, hg_wf, by norm_num [g, fiveLevelGrid_def], hnaive, hnot_disc,
    by norm_num [s, g, fiveLevelGrid_def], by norm_num [s], by norm_num [s], ?_,
    fun _ ↦ rfl, fun n hn_pos ↦ ?_⟩
  · intro n hne
    dsimp only [s]
    rw [ite_eq_right_iff]
    exact fun heq ↦ absurd heq hne
  · rw [fiveLevelGrid_levelEnergy_eq _ _ _ _ _ _ _ _ (by norm_num) n] at hn_pos ⊢
    fin_cases n <;> norm_num [s] at hn_pos <;> norm_num [s]

/-- Explicit nontrivial 2-step schedule on the 5-level grid with `E_max = 10`: step 0 discharges
from `10` to `6` at level `0.6` (`n = 2`), and step 1 charges from `6` to `9` at level `0.9`
(`n = 3`). -/
noncomputable def fiveLevelTwoStepSchedule : DiscreteStorageSchedule 5 2 where
  dt := ![1, 1]
  energy := ![10, 6, 9]
  y := ![ ![1, 1], ![1, 1], ![1, 1], ![0, 0], ![0, 0] ]
  yHat := ![ ![1, 1], ![1, 1], ![1, 1], ![0, 0], ![0, 0] ]
  yBar := ![ ![0, 0], ![0, 0], ![0, 0], ![1, 1], ![1, 1] ]
  pOut := ![ ![0, 0], ![0, 0], ![4, 0], ![0, 0], ![0, 0] ]
  pIn := ![ ![0, 0], ![0, 0], ![0, 0], ![0, 3], ![0, 0] ]

lemma fiveLevelTwoStepSchedule_def :
    fiveLevelTwoStepSchedule =
      { dt := ![1, 1]
        energy := ![10, 6, 9]
        y := ![ ![1, 1], ![1, 1], ![1, 1], ![0, 0], ![0, 0] ]
        yHat := ![ ![1, 1], ![1, 1], ![1, 1], ![0, 0], ![0, 0] ]
        yBar := ![ ![0, 0], ![0, 0], ![0, 0], ![1, 1], ![1, 1] ]
        pOut := ![ ![0, 0], ![0, 0], ![4, 0], ![0, 0], ![0, 0] ]
        pIn := ![ ![0, 0], ![0, 0], ![0, 0], ![0, 3], ![0, 0] ] } := by rfl

/-- Certification that `fiveLevelTwoStepSchedule` is discrete-time feasible on the well-formed
5-level grid `fiveLevelGrid 2 10 5 4 2 3 10 12` with positive discharge at level `0.6` in step 0
and positive charge at level `0.9` in step 1. -/
theorem fiveLevelTwoStepSchedule_feasible :
    (fiveLevelGrid 2 10 5 4 2 3 10 12).IsWellFormed ∧
      IsDiscreteStorageFeasible (fiveLevelGrid 2 10 5 4 2 3 10 12) fiveLevelTwoStepSchedule ∧
      fiveLevelTwoStepSchedule.energy 0 = 10 ∧
      fiveLevelTwoStepSchedule.energy 1 = 6 ∧
      fiveLevelTwoStepSchedule.energy 2 = 9 ∧
      0 < fiveLevelTwoStepSchedule.pOut 2 0 ∧
      0 < fiveLevelTwoStepSchedule.pIn 3 1 := by
  have hg_wf : (fiveLevelGrid 2 10 5 4 2 3 10 12).IsWellFormed :=
    fiveLevelGrid_isWellFormed (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hg_wf, ?_, by norm_num [fiveLevelTwoStepSchedule_def],
    by norm_num [fiveLevelTwoStepSchedule_def], by norm_num [fiveLevelTwoStepSchedule_def],
    by norm_num [fiveLevelTwoStepSchedule_def], by norm_num [fiveLevelTwoStepSchedule_def]⟩
  rw [isDiscreteStorageFeasible_iff]
  refine ⟨hg_wf.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    fin_cases t <;> norm_num [fiveLevelTwoStepSchedule_def]
  · intro k
    fin_cases k <;> norm_num [fiveLevelTwoStepSchedule_def, fiveLevelGrid_def]
  · intro t
    fin_cases t <;>
      · simp only [Fin.sum_univ_five]
        norm_num [fiveLevelTwoStepSchedule_def]
  · intro n t
    refine ⟨?_, ?_, ?_⟩
    · intro hn_pos
      rw [fiveLevelGrid_levelEnergy_eq _ _ _ _ _ _ _ _ (by norm_num) n] at hn_pos ⊢
      rw [isLinearStatusComplementary_iff, isLinearStatusRelaxed_iff, Optimization.isBinary_iff]
      fin_cases n <;> fin_cases t <;> norm_num at hn_pos <;>
        norm_num [fiveLevelTwoStepSchedule_def, fiveLevelGrid_def]
    · intro hzero
      rw [fiveLevelGrid_levelEnergy_eq _ _ _ _ _ _ _ _ (by norm_num) n] at hzero
      fin_cases n <;> fin_cases t <;> norm_num at hzero <;>
        norm_num [fiveLevelTwoStepSchedule_def]
    · rw [isPowerFlowBounded_iff]
      fin_cases n <;> fin_cases t <;>
        norm_num [fiveLevelTwoStepSchedule_def, fiveLevelGrid_def]
  · intro t
    fin_cases t <;>
      · constructor <;>
          · rw [isWeightedFlowBounded_iff, Fin.sum_univ_five]
            norm_num [fiveLevelTwoStepSchedule_def, fiveLevelGrid_def]

end FiveLevelGrid

end Papers.arxiv_2211_14080
