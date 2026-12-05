module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Tyrone Vincent, Eilyan
   Bitar, "An Efficient Method for Quantifying the Aggregate Flexibility of Plug-in Electric
   Vehicle Populations", arXiv:2207.07067 (v1), https://arxiv.org/abs/2207.07067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07067.OuterApprox

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Residential Plug-in EV Charging Model, Heterogeneous Separation, and Exact Recovery

Formalizes the individual plug-in EV charging model, lower-dimensional window separation over
homothetic inner approximations, and homogeneous (`σ = 0`) exact recovery against both inner
and outer approximations from Feras Al Taha, Tyrone Vincent, and Eilyan Bitar, *"An Efficient
Method for Quantifying the Aggregate Flexibility of Plug-in Electric Vehicle Populations"*
(`arXiv:2207.07067v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `evPowerUpper`, `evPowerLower`, `evEnergyUpper`, `evEnergyLower`, `evBatteryRHS`,
  `evFlexibilitySet`, `mem_evFlexibilitySet_iff`, `evFlexibilitySet_nonempty`,
  `evFlexibilitySet_interior_nonempty`.
- `finrank_vectorSpan_evFlexibilitySet_le`, `finrank_vectorSpan_evFlexibilitySet_lt`,
  `zhao_scaling_eq_zero_of_ev_window`, `two_ev_heterogeneous_separation`.
- `homogeneous_isZhaoHomotheticFeasible`, `homogeneous_isStructPresInnerLPFeasible`,
  `homogeneous_isGeneralInnerLPFeasible`, `homogeneous_exact_recovery_and_volumeRatio`,
  `homogeneous_outerLP_exact_recovery`.

## Source correspondence

- `Experiments.tex`: `\label{sec:experiments}`, `\label{sec:exp_heterog}`.
- `Inner_Approximation.tex`: `\label{rem:struc_preserv}`
  (lower-dimensional EV flexibility set comparison).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07067

open Set MeasureTheory
open scoped Matrix Pointwise

/-! ### 1. Individual Plug-in EV Charging Profile Limits and Flexibility Sets -/

/-- Upper charging power limit equal to `uMax` on `[a, d]` and `0` elsewhere. -/
def evPowerUpper {T : ℕ} (a d : Fin T) (uMax : ℝ) (t : Fin T) : ℝ :=
  if a ≤ t ∧ t ≤ d then uMax else 0
lemma evPowerUpper_def {T : ℕ} (a d : Fin T) (uMax : ℝ) :
    evPowerUpper a d uMax = fun t ↦ if a ≤ t ∧ t ≤ d then uMax else 0 := by rfl
@[simp, grind =] lemma evPowerUpper_apply {T : ℕ} (a d : Fin T) (uMax : ℝ) (t : Fin T) :
    evPowerUpper a d uMax t = if a ≤ t ∧ t ≤ d then uMax else 0 := by rfl

/-- Lower charging power limit equal to `uMin` on `[a, d]` and `0` elsewhere. -/
def evPowerLower {T : ℕ} (a d : Fin T) (uMin : ℝ) (t : Fin T) : ℝ :=
  if a ≤ t ∧ t ≤ d then uMin else 0
lemma evPowerLower_def {T : ℕ} (a d : Fin T) (uMin : ℝ) :
    evPowerLower a d uMin = fun t ↦ if a ≤ t ∧ t ≤ d then uMin else 0 := by rfl
@[simp, grind =] lemma evPowerLower_apply {T : ℕ} (a d : Fin T) (uMin : ℝ) (t : Fin T) :
    evPowerLower a d uMin t = if a ≤ t ∧ t ≤ d then uMin else 0 := by rfl

/-- Upper cumulative net-energy limit `(xMax - xInit) · 1{s + 1 ≥ a}` at step `t = s + 1`. -/
def evEnergyUpper {T : ℕ} (a : Fin T) (xInit xMax : ℝ) (s : Fin T) : ℝ :=
  if a.val ≤ s.val + 1 then xMax - xInit else 0
lemma evEnergyUpper_def {T : ℕ} (a : Fin T) (xInit xMax : ℝ) :
    evEnergyUpper a xInit xMax = fun s ↦ if a.val ≤ s.val + 1 then xMax - xInit else 0 := by rfl
@[simp, grind =] lemma evEnergyUpper_apply {T : ℕ} (a : Fin T) (xInit xMax : ℝ) (s : Fin T) :
    evEnergyUpper a xInit xMax s = if a.val ≤ s.val + 1 then xMax - xInit else 0 := by rfl

/-- Lower cumulative net-energy limit `xFin · 1{s + 1 > d} - xInit · 1{s + 1 ≥ a}` at `s + 1`. -/
def evEnergyLower {T : ℕ} (a d : Fin T) (xInit xFin : ℝ) (s : Fin T) : ℝ :=
  (if d.val < s.val + 1 then xFin else 0) - (if a.val ≤ s.val + 1 then xInit else 0)
lemma evEnergyLower_def {T : ℕ} (a d : Fin T) (xInit xFin : ℝ) :
    evEnergyLower a d xInit xFin = fun s ↦
      (if d.val < s.val + 1 then xFin else 0) - (if a.val ≤ s.val + 1 then xInit else 0) := by rfl
@[simp, grind =] lemma evEnergyLower_apply {T : ℕ} (a d : Fin T) (xInit xFin : ℝ) (s : Fin T) :
    evEnergyLower a d xInit xFin s =
      (if d.val < s.val + 1 then xFin else 0) - (if a.val ≤ s.val + 1 then xInit else 0) := by rfl

/-- Half-space right-hand side vector encoding an individual EV's power and net-energy bounds. -/
def evBatteryRHS {T : ℕ} (a d : Fin T) (uMin uMax xInit xFin xMax : ℝ) : Fin 4 × Fin T → ℝ :=
  batteryRHS (evPowerLower a d uMin) (evPowerUpper a d uMax)
    (evEnergyLower a d xInit xFin) (evEnergyUpper a xInit xMax)
lemma evBatteryRHS_def {T : ℕ} (a d : Fin T) (uMin uMax xInit xFin xMax : ℝ) :
    evBatteryRHS a d uMin uMax xInit xFin xMax =
      batteryRHS (evPowerLower a d uMin) (evPowerUpper a d uMax)
        (evEnergyLower a d xInit xFin) (evEnergyUpper a xInit xMax) := by rfl
@[simp, grind =] lemma evBatteryRHS_apply {T : ℕ} (a d : Fin T) (uMin uMax xInit xFin xMax : ℝ)
    (r : Fin 4 × Fin T) : evBatteryRHS a d uMin uMax xInit xFin xMax r =
      batteryRHS (evPowerLower a d uMin) (evPowerUpper a d uMax)
        (evEnergyLower a d xInit xFin) (evEnergyUpper a xInit xMax) r := by rfl

/-- Individual EV flexibility set encoded as a generalized battery model. -/
def evFlexibilitySet {T : ℕ} (δ : ℝ) (a d : Fin T) (uMin uMax xInit xFin xMax : ℝ) :
    Set (Fin T → ℝ) :=
  generalizedBatterySet δ (evPowerLower a d uMin) (evPowerUpper a d uMax)
    (evEnergyLower a d xInit xFin) (evEnergyUpper a xInit xMax)
lemma evFlexibilitySet_def {T : ℕ} (δ : ℝ) (a d : Fin T) (uMin uMax xInit xFin xMax : ℝ) :
    evFlexibilitySet δ a d uMin uMax xInit xFin xMax = generalizedBatterySet δ
      (evPowerLower a d uMin) (evPowerUpper a d uMax) (evEnergyLower a d xInit xFin)
      (evEnergyUpper a xInit xMax) := by rfl

/-- Polyhedral representation of `evFlexibilitySet` via `batteryMatrix` and `evBatteryRHS`. -/
theorem evFlexibilitySet_eq_matrixPolyhedron {T : ℕ} (δ : ℝ) (a d : Fin T)
    (uMin uMax xInit xFin xMax : ℝ) : evFlexibilitySet δ a d uMin uMax xInit xFin xMax =
      (batteryMatrix T δ).matrixPolyhedron (evBatteryRHS a d uMin uMax xInit xFin xMax) := by
  rw [evFlexibilitySet_def, generalizedBatterySet_def, evBatteryRHS_def]

@[simp, grind =] theorem mem_evFlexibilitySet_bounds_iff {T : ℕ} {δ : ℝ} {a d : Fin T}
    {uMin uMax xInit xFin xMax : ℝ} {u : Fin T → ℝ} :
    u ∈ evFlexibilitySet δ a d uMin uMax xInit xFin xMax ↔
      evPowerLower a d uMin ≤ u ∧ u ≤ evPowerUpper a d uMax ∧
        evEnergyLower a d xInit xFin ≤ energyDynamicsMatrix T δ *ᵥ u ∧
        energyDynamicsMatrix T δ *ᵥ u ≤ evEnergyUpper a xInit xMax := by
  rw [evFlexibilitySet_def, mem_generalizedBatterySet_iff]

/-- Every feasible charging profile in `evFlexibilitySet` vanishes outside `[a, d]`. -/
theorem apply_eq_zero_of_mem_evFlexibilitySet {T : ℕ} {δ : ℝ} {a d : Fin T}
    {uMin uMax xInit xFin xMax : ℝ} {u : Fin T → ℝ}
    (hu : u ∈ evFlexibilitySet δ a d uMin uMax xInit xFin xMax) {t : Fin T}
    (ht : ¬ (a ≤ t ∧ t ≤ d)) : u t = 0 := by
  obtain ⟨hlo, hhi, -, -⟩ := mem_evFlexibilitySet_bounds_iff.mp hu
  exact le_antisymm (by simpa [ht] using hhi t) (by simpa [ht] using hlo t)

/-- Before arrival (`s < a`), cumulative net energy `(L *ᵥ u) s` is identically zero. -/
theorem energyDynamicsMatrix_mulVec_eq_zero_of_lt {T : ℕ} {δ : ℝ} {a d : Fin T}
    {uMin uMax xInit xFin xMax : ℝ} {u : Fin T → ℝ}
    (hu : u ∈ evFlexibilitySet δ a d uMin uMax xInit xFin xMax) {s : Fin T} (hs : s < a) :
    (energyDynamicsMatrix T δ *ᵥ u) s = 0 := by
  rw [energyDynamicsMatrix_mulVec_apply]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hja : ¬ (a ≤ j ∧ j ≤ d) := fun h ↦ not_lt_of_ge (h.1.trans (Finset.mem_filter.mp hj).2) hs
  rw [apply_eq_zero_of_mem_evFlexibilitySet hu hja, zero_mul]

/-- State-of-charge characterization of `evFlexibilitySet` when `a ≤ d` and `0 ≤ xFin`. -/
theorem mem_evFlexibilitySet_iff {T : ℕ} {δ : ℝ} {a d : Fin T} (had : a ≤ d)
    {uMin uMax xInit xFin xMax : ℝ} (hxFin : 0 ≤ xFin) {u : Fin T → ℝ} :
    u ∈ evFlexibilitySet δ a d uMin uMax xInit xFin xMax ↔
      (∀ t : Fin T, a ≤ t ∧ t ≤ d → uMin ≤ u t ∧ u t ≤ uMax) ∧
      (∀ t : Fin T, ¬ (a ≤ t ∧ t ≤ d) → u t = 0) ∧
      (∀ s : Fin T, a.val ≤ s.val + 1 → 0 ≤ xInit + (energyDynamicsMatrix T δ *ᵥ u) s ∧
        xInit + (energyDynamicsMatrix T δ *ᵥ u) s ≤ xMax) ∧
      (∀ s : Fin T, d ≤ s → xFin ≤ xInit + (energyDynamicsMatrix T δ *ᵥ u) s) := by
  constructor
  · intro hu; obtain ⟨hlo, hhi, hxlo, hxhi⟩ := mem_evFlexibilitySet_bounds_iff.mp hu
    refine ⟨fun t ht ↦ by simpa [ht] using And.intro (hlo t) (hhi t),
      fun t ht ↦ apply_eq_zero_of_mem_evFlexibilitySet hu ht, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have h1 := hxlo s; have h2 := hxhi s
      simp only [evEnergyLower_apply, evEnergyUpper_apply, hs, ↓reduceIte] at h1 h2
      exact ⟨by split_ifs at h1 <;> linarith, by linarith⟩
    · have h1 := hxlo s; have hd_lt : d.val < s.val + 1 := Nat.lt_succ_of_le (Fin.le_def.mp hs)
      have ha_le : a.val ≤ s.val + 1 :=
        (Fin.le_def.mp had).trans (Nat.le_succ_of_le (Fin.le_def.mp hs))
      simp only [evEnergyLower_apply, hd_lt, ha_le, ↓reduceIte] at h1; linarith
  · rintro ⟨hu_in, hu_out, hx_soc, hx_fin⟩; rw [mem_evFlexibilitySet_bounds_iff]
    have hzero (s : Fin T) (ha : ¬ a.val ≤ s.val + 1) :
        (energyDynamicsMatrix T δ *ᵥ u) s = 0 := by
      rw [energyDynamicsMatrix_mulVec_apply]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hu_out j fun h ↦ ha (by
        have := Fin.le_def.mp (Finset.mem_filter.mp hj).2; have := Fin.le_def.mp h.1; omega),
        zero_mul]
    refine ⟨fun t ↦ by by_cases ht : a ≤ t ∧ t ≤ d <;> simp [ht, hu_in t, hu_out t],
      fun t ↦ by by_cases ht : a ≤ t ∧ t ≤ d <;> simp [ht, hu_in t, hu_out t],
      fun s ↦ ?_, fun s ↦ ?_⟩
    · by_cases ha : a.val ≤ s.val + 1
      · by_cases hd : d.val < s.val + 1 <;> simp only [evEnergyLower_apply, ha, hd, ↓reduceIte]
        · linarith [hx_fin s (Fin.le_def.mpr (Nat.le_of_lt_succ hd))]
        · linarith [(hx_soc s ha).1]
      · simp [evEnergyLower_apply, ha,
          show ¬ d.val < s.val + 1 by have := Fin.le_def.mp had; omega, hzero s ha]
    · by_cases ha : a.val ≤ s.val + 1
      · simp only [evEnergyUpper_apply, ha, ↓reduceIte]; linarith [(hx_soc s ha).2]
      · simp [evEnergyUpper_apply, ha, hzero s ha]

/-- Every individual EV flexibility set is compact. -/
theorem isCompact_evFlexibilitySet {T : ℕ} (δ : ℝ) (a d : Fin T) (uMin uMax xInit xFin xMax : ℝ) :
    IsCompact (evFlexibilitySet δ a d uMin uMax xInit xFin xMax) := by
  rw [evFlexibilitySet_def]; exact isCompact_generalizedBatterySet δ _ _ _ _

/-- Every individual EV flexibility set is convex. -/
theorem convex_evFlexibilitySet {T : ℕ} (δ : ℝ) (a d : Fin T) (uMin uMax xInit xFin xMax : ℝ) :
    Convex ℝ (evFlexibilitySet δ a d uMin uMax xInit xFin xMax) := by
  rw [evFlexibilitySet_def]; exact convex_generalizedBatterySet δ _ _ _ _

/-- Every individual EV flexibility set is structure preserving. -/
theorem isStructurePreserving_evFlexibilitySet {T : ℕ} (δ : ℝ) (a d : Fin T)
    (uMin uMax xInit xFin xMax : ℝ) :
    IsStructurePreserving δ (evFlexibilitySet δ a d uMin uMax xInit xFin xMax) := by
  rw [evFlexibilitySet_def]; exact isStructurePreserving_generalizedBatterySet δ _ _ _ _

/-- Averaging `evBatteryRHS` over a common window `[a, d]` averages the EV parameters. -/
theorem basePolyhedron_evBatteryRHS_eq_evFlexibilitySet {N T : ℕ} (δ : ℝ) (a d : Fin T)
    (uMin uMax xInit xFin xMax : Fin N → ℝ) :
    basePolyhedron (batteryMatrix T δ)
        (fun i ↦ evBatteryRHS a d (uMin i) (uMax i) (xInit i) (xFin i) (xMax i)) =
      evFlexibilitySet δ a d (avgVec uMin) (avgVec uMax)
        (avgVec xInit) (avgVec xFin) (avgVec xMax) := by
  simp_rw [evBatteryRHS_def]; rw [basePolyhedron_batteryMatrix, evFlexibilitySet_def]; congr 1
  · ext t; by_cases h : a ≤ t ∧ t ≤ d <;> simp [h, avgVec_def, smul_eq_mul]
  · ext t; by_cases h : a ≤ t ∧ t ≤ d <;> simp [h, avgVec_def, smul_eq_mul]
  · ext s; by_cases hd : d.val < s.val + 1 <;> by_cases ha : a.val ≤ s.val + 1 <;>
      simp [hd, ha, avgVec_def, smul_eq_mul, Finset.sum_sub_distrib, mul_sub]
  · ext s; by_cases ha : a.val ≤ s.val + 1 <;>
      simp [ha, avgVec_def, smul_eq_mul, Finset.sum_sub_distrib, mul_sub]

private lemma energyDynamicsMatrix_mulVec_ite_window {T : ℕ} (δ : ℝ) (a d : Fin T) (c : ℝ)
    (s : Fin T) : (energyDynamicsMatrix T δ *ᵥ fun t ↦ if a ≤ t ∧ t ≤ d then c else 0) s =
      ((Finset.Icc a (min s d)).card : ℝ) * (c * δ) := by
  rw [energyDynamicsMatrix_mulVec_apply]
  have hsum : ∑ j ∈ Finset.univ.filter (· ≤ s), (if a ≤ j ∧ j ≤ d then c else 0) * δ =
      ∑ j ∈ Finset.Icc a (min s d), c * δ := by
    simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [Finset.mem_Icc, le_min_iff, and_assoc, and_comm]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

/-- Constant-rate physical feasibility conditions under which `evFlexibilitySet` is nonempty. -/
theorem evFlexibilitySet_nonempty {T : ℕ} {δ : ℝ} (hδ : 0 < δ) {a d : Fin T} (had : a ≤ d)
    {uMin uMax xInit xFin xMax : ℝ} (hxInit0 : 0 ≤ xInit) (hxInitMax : xInit ≤ xMax)
    (hxFin0 : 0 ≤ xFin) (hxFinMax : xFin ≤ xMax)
    (huMin : ((d.val + 1 - a.val : ℕ) : ℝ) * uMin * δ ≤ xFin - xInit)
    (huMax : xFin - xInit ≤ ((d.val + 1 - a.val : ℕ) : ℝ) * uMax * δ) :
    (evFlexibilitySet δ a d uMin uMax xInit xFin xMax).Nonempty := by
  let m : ℝ := ((d.val + 1 - a.val : ℕ) : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by have := Fin.le_def.mp had; omega)
  have hmδ : 0 < m * δ := mul_pos hm_pos hδ; let c : ℝ := (xFin - xInit) / (m * δ)
  refine ⟨fun t ↦ if a ≤ t ∧ t ≤ d then c else 0, (mem_evFlexibilitySet_iff had hxFin0).mpr
    ⟨fun t ht ↦ ?_, fun t ht ↦ by simp [ht], fun s _ ↦ ?_, fun s hs ↦ ?_⟩⟩
  · simp only [ht, c]
    exact ⟨(le_div_iff₀ hmδ).mpr (by linarith [show uMin * (m * δ) = m * uMin * δ by ring]),
      (div_le_iff₀ hmδ).mpr (by linarith [show (m * uMax) * δ = uMax * (m * δ) by ring])⟩
  · rw [energyDynamicsMatrix_mulVec_ite_window]
    have hcard_le : (Finset.Icc a (min s d)).card ≤ d.val + 1 - a.val :=
      (Finset.card_le_card (Finset.Icc_subset_Icc_right (min_le_right s d))).trans
        (Fin.card_Icc a d).le
    let θ : ℝ := ((Finset.Icc a (min s d)).card : ℝ) / m
    have hθ0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg _) hm_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hcard_le)
    rw [show xInit + ((Finset.Icc a (min s d)).card : ℝ) * (c * δ) = (1 - θ) * xInit + θ * xFin
      by dsimp [c, θ]; field_simp [hm_pos.ne', hδ.ne']; ring]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [energyDynamicsMatrix_mulVec_ite_window, min_eq_right hs, Fin.card_Icc]
    linarith [show xInit + m * (c * δ) = xFin by dsimp [c]; field_simp [hm_pos.ne', hδ.ne']; ring]

private lemma mem_interior_generalizedBatterySet {T : ℕ} {δ : ℝ}
    {uMin uMax xMin xMax u : Fin T → ℝ} (hu : ∀ t, uMin t < u t ∧ u t < uMax t)
    (hx : ∀ s, xMin s < (energyDynamicsMatrix T δ *ᵥ u) s ∧
      (energyDynamicsMatrix T δ *ᵥ u) s < xMax s) :
    u ∈ interior (generalizedBatterySet δ uMin uMax xMin xMax) := by
  rw [generalizedBatterySet_def]
  refine mem_interior.mpr ⟨⋂ r : Fin 4 × Fin T,
    (fun v : Fin T → ℝ ↦ (batteryMatrix T δ *ᵥ v) r) ⁻¹' Iio (batteryRHS uMin uMax xMin xMax r),
    fun v hv r ↦ le_of_lt (mem_iInter.mp hv r), isOpen_iInter_of_finite fun r ↦
      isOpen_Iio.preimage (by
        change Continuous fun v : Fin T → ℝ ↦ ∑ j, batteryMatrix T δ r j * v j; fun_prop),
    mem_iInter.mpr fun ⟨b, s⟩ ↦ ?_⟩
  fin_cases b <;> simp [(hx s).1, (hx s).2, (hu s).1, (hu s).2]

/-- Full-horizon (`a = 0, d = T - 1`) strict slack implies nonempty `interior` of the EV set. -/
theorem evFlexibilitySet_interior_nonempty {T : ℕ} (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ)
    {uMin uMax xInit xFin xMax : ℝ} (hxInit0 : 0 < xInit) (hxInitMax : xInit < xMax)
    (hxFin0 : 0 ≤ xFin) (hxFinMax : xFin < xMax) (hRateMin : (T : ℝ) * uMin * δ < xFin - xInit)
    (hRateMax : xFin - xInit < (T : ℝ) * uMax * δ) :
    (interior (evFlexibilitySet δ ⟨0, hT⟩ ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
      uMin uMax xInit xFin xMax)).Nonempty := by
  set a : Fin T := ⟨0, hT⟩; set d : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have hTδ := mul_pos hT_pos hδ
  let hi := min xMax (xInit + (T : ℝ) * uMax * δ); let xTarget := (xFin + hi) / 2
  have hhi : xFin < hi ∧ hi ≤ xMax ∧ hi ≤ xInit + (T : ℝ) * uMax * δ :=
    ⟨lt_min hxFinMax (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hxT : xFin < xTarget ∧ 0 < xTarget ∧ xTarget < xMax ∧
      xTarget - xInit < (T : ℝ) * uMax * δ := by
    dsimp [xTarget]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let c := (xTarget - xInit) / ((T : ℝ) * δ)
  let u₀ : Fin T → ℝ := fun t ↦ if a ≤ t ∧ t ≤ d then c else 0
  have had (s : Fin T) : a ≤ s ∧ s ≤ d :=
    ⟨Fin.le_def.mpr (Nat.zero_le _), Fin.le_def.mpr (by simp [d]; omega)⟩
  have hL (s : Fin T) :
      (energyDynamicsMatrix T δ *ᵥ u₀) s = (((s.val + 1 : ℕ) : ℝ) / T) * (xTarget - xInit) := by
    rw [energyDynamicsMatrix_mulVec_ite_window, min_eq_left (had s).2, Fin.card_Icc]
    simp only [a, Nat.sub_zero]; dsimp [c]; field_simp [hT_pos.ne', hδ.ne']
  rw [evFlexibilitySet_def]
  refine ⟨u₀, mem_interior_generalizedBatterySet (fun t ↦ ?_) (fun s ↦ ?_)⟩
  · simp only [evPowerLower_apply, evPowerUpper_apply, u₀, had t, and_self, ↓reduceIte, c]
    have h4 := hxT.2.2.2; have h1 := hxT.1
    exact ⟨(lt_div_iff₀ hTδ).mpr (by ring_nf at hRateMin ⊢; linarith),
      (div_lt_iff₀ hTδ).mpr (by ring_nf at h4 ⊢; linarith)⟩
  · have ha_s : a.val ≤ s.val + 1 := Nat.zero_le _; let θ : ℝ := ((s.val + 1 : ℕ) : ℝ) / T
    have hθ_pos : 0 < θ := div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hT_pos
    have hθ_le : θ ≤ 1 := (div_le_one hT_pos).mpr (Nat.cast_le.mpr s.isLt)
    simp only [evEnergyLower_apply, evEnergyUpper_apply, ha_s, ↓reduceIte, hL s]
    refine ⟨?_, by change θ * (xTarget - xInit) < xMax - xInit; nlinarith [hxT.2.2.1]⟩
    split_ifs with hd_s
    · have hs_eq : s.val + 1 = T := by simp only [d] at hd_s; omega
      change xFin - xInit < θ * (xTarget - xInit)
      rw [show θ = 1 by simp [θ, hs_eq, div_self hT_pos.ne'], one_mul]; gcongr; exact hxT.1
    · change 0 - xInit < θ * (xTarget - xInit); nlinarith [hxT.2.1]

/-! ### 2. Lower-Dimensional EV Sets and Strict Separation Over Homothetic Methods -/

/-- The affine dimension of `evFlexibilitySet` is at most `d.val + 1 - a.val`. -/
theorem finrank_vectorSpan_evFlexibilitySet_le {T : ℕ} (δ : ℝ) (a d : Fin T)
    (uMin uMax xInit xFin xMax : ℝ) :
    Module.finrank ℝ (vectorSpan ℝ (evFlexibilitySet δ a d uMin uMax xInit xFin xMax)) ≤
      d.val + 1 - a.val := by
  let W : Submodule ℝ (Fin T → ℝ) :=
    { carrier := {v | ∀ t : Fin T, t ∉ Finset.Icc a d → v t = 0}, zero_mem' := fun _ _ ↦ rfl,
      add_mem' := fun hv hw t ht ↦ by simp [hv t ht, hw t ht],
      smul_mem' := fun r v hv t ht ↦ by simp [hv t ht] }
  have hspan_le : vectorSpan ℝ (evFlexibilitySet δ a d uMin uMax xInit xFin xMax) ≤ W := by
    rw [vectorSpan_def]; refine Submodule.span_le.mpr ?_; rintro v ⟨x, hx, y, hy, rfl⟩ t ht
    have ht' : ¬ (a ≤ t ∧ t ≤ d) := by simpa [Finset.mem_Icc] using ht
    simp [vsub_eq_sub, apply_eq_zero_of_mem_evFlexibilitySet hx ht',
      apply_eq_zero_of_mem_evFlexibilitySet hy ht']
  let res : W →ₗ[ℝ] (Finset.Icc a d → ℝ) :=
    { toFun := fun v t ↦ v.1 t.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hres_inj : Function.Injective res := fun v w hvw ↦ Subtype.ext <| funext fun t ↦
    if ht : t ∈ Finset.Icc a d then congrFun hvw ⟨t, ht⟩ else by rw [v.2 t ht, w.2 t ht]
  exact (Submodule.finrank_mono hspan_le).trans <|
    (LinearMap.finrank_le_finrank_of_injective hres_inj).trans_eq <| by
      rw [Module.finrank_pi, Fintype.card_coe, Fin.card_Icc]

/-- Whenever `0 < a.val` or `d.val + 1 < T`, `evFlexibilitySet` has affine dimension `< T`. -/
theorem finrank_vectorSpan_evFlexibilitySet_lt {T : ℕ} (δ : ℝ) {a d : Fin T}
    (hwin : 0 < a.val ∨ d.val + 1 < T) (uMin uMax xInit xFin xMax : ℝ) :
    Module.finrank ℝ (vectorSpan ℝ (evFlexibilitySet δ a d uMin uMax xInit xFin xMax)) < T := by
  have := finrank_vectorSpan_evFlexibilitySet_le δ a d uMin uMax xInit xFin xMax
  have := a.isLt; have := d.isLt; omega

/-- Any set in `n → ℝ` with nonempty interior spans the full ambient space (`finrank = |n|`). -/
theorem finrank_vectorSpan_eq_card_of_interior_nonempty {n : Type*} [Fintype n]
    {U₀ : Set (n → ℝ)} (hint : (interior U₀).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ U₀) = Fintype.card n := by
  classical
  obtain ⟨x₀, hx₀⟩ := hint; rcases Metric.isOpen_iff.mp isOpen_interior x₀ hx₀ with ⟨ε, hε, hball⟩
  have htop : vectorSpan ℝ U₀ = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    rw [show v = ∑ j : n, v j • Pi.single j (1 : ℝ) by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j) ?_
    let δ₀ : ℝ := ε / 2; have hδ₀ : 0 < δ₀ := half_pos hε
    have hy : x₀ + δ₀ • Pi.single j (1 : ℝ) ∈ U₀ :=
      interior_subset <| hball <| Metric.mem_ball.mpr <| by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact ((pi_norm_le_iff_of_nonneg hδ₀.le).mpr fun i ↦ by
          by_cases hij : i = j <;> simp [hij, abs_of_pos hδ₀, hδ₀.le]).trans_lt
            (by dsimp [δ₀]; linarith)
    simpa [vsub_eq_sub, smul_smul, inv_mul_cancel₀ hδ₀.ne'] using
      (vectorSpan ℝ U₀).smul_mem δ₀⁻¹ (vsub_mem_vectorSpan ℝ hy (interior_subset hx₀))
  rw [htop, finrank_top, Module.finrank_pi]

/-- If `U₀` has nonempty interior and an EV is inactive in at least one period (`0 < a.val` or
`d.val + 1 < T`), every homothetic containment `γᵢ + αᵢ • U₀ ⊆ Uᵢ` forces `αᵢ = 0`. -/
theorem zhao_scaling_eq_zero_of_ev_window {T : ℕ} {δ : ℝ} {U₀ : Set (Fin T → ℝ)}
    (hint : (interior U₀).Nonempty) {a d : Fin T} (hwin : 0 < a.val ∨ d.val + 1 < T)
    {uMin uMax xInit xFin xMax : ℝ} {γᵢ : Fin T → ℝ} {αᵢ : ℝ}
    (hsub : affineImage γᵢ (αᵢ • (1 : Matrix (Fin T) (Fin T) ℝ)) U₀ ⊆
      evFlexibilitySet δ a d uMin uMax xInit xFin xMax) : αᵢ = 0 := by
  refine zhao_scaling_eq_zero_of_finrank_lt ?_ hsub
  rw [finrank_vectorSpan_eq_card_of_interior_nonempty hint, Fintype.card_fin]
  exact finrank_vectorSpan_evFlexibilitySet_lt δ hwin uMin uMax xInit xFin xMax

/-- **Two-EV heterogeneous separation**: for `N = 2, T = 2, δ = 1` with EV 0 active at `t = 0`
(`[0, 2] × {0}`) and EV 1 active at `t = 1` (`{0} × [0, 2]`), `U₀ = [0, 1]²` has nonempty
interior and `finrank = 2`, every homothetic approximation has `α 0 = α 1 = 0` (`setVolume = 0`),
while both the structure-preserving LP and general affine LP achieve `α = 2 > 0`, recovering the
exact aggregate flexibility set `[0, 2]²` with `setVolume = 4` and `volumeRatio = 1`. -/
theorem two_ev_heterogeneous_separation :
    let h : Fin 2 → Fin 4 × Fin 2 → ℝ :=
      ![evBatteryRHS 0 0 0 2 0 0 2, evBatteryRHS 1 1 0 2 0 0 2]
    let H := batteryMatrix 2 1; let U₀ := basePolyhedron H h
    let U := fun i : Fin 2 ↦ Matrix.matrixPolyhedron H (h i)
    let Pset := affineImage 0 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) U₀
    U₀ = Icc 0 1 ∧ (interior U₀).Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ U₀) = 2 ∧
    setVolume U₀ = 1 ∧ aggregateSet U = Icc 0 2 ∧
    (∀ γ α, IsZhaoHomotheticFeasible H (avgVec h) h γ α → α 0 = 0 ∧ α 1 = 0 ∧
      setVolume (affineImage (∑ i, γ i)
        ((∑ i, α i) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) U₀) = 0) ∧
    ∃ (Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (Λ : Fin 2 → Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ),
      IsStructPresInnerLPFeasible H (avgVec h) h 0 2 0 Γ Λ ∧
      IsGeneralInnerLPFeasible H (avgVec h) h 0 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        0 Γ Λ ∧
      Pset = aggregateSet U ∧ setVolume Pset = 4 ∧ volumeRatio Pset (aggregateSet U) = 1 := by
  intro h H U₀ U Pset
  have hbox (b : Fin 2 → ℝ) (hb0 : 0 ≤ b) (hbsum : b 0 + b 1 ≤ 2) :
      generalizedBatterySet 1 0 b 0 (fun _ ↦ 2) = Icc 0 b := by
    ext u; rw [mem_generalizedBatterySet_Icc_iff]
    refine ⟨And.left, fun hu ↦ ⟨hu, fun s ↦ ?_, fun s ↦ ?_⟩⟩
    · fin_cases s <;> simp only [energyDynamicsMatrix_mulVec_apply, Finset.sum_filter,
        Fin.sum_univ_two, Pi.zero_apply] <;> norm_num
      · exact hu.1 0
      · exact add_nonneg (hu.1 0) (hu.1 1)
    · have : 0 ≤ b 1 := hb0 1; have := hu.2 0; have := hu.2 1
      fin_cases s <;> simp only [energyDynamicsMatrix_mulVec_apply, Finset.sum_filter,
        Fin.sum_univ_two] <;> norm_num <;> linarith
  have hU0_eq : U 0 = Icc 0 ![2, 0] := by
    rw [show U 0 = _ from (evFlexibilitySet_eq_matrixPolyhedron ..).symm, evFlexibilitySet_def]
    convert hbox ![2, 0] (fun i ↦ by fin_cases i <;> norm_num) (by norm_num) using 2 <;>
      (ext t; fin_cases t <;> simp)
  have hU1_eq : U 1 = Icc 0 ![0, 2] := by
    rw [show U 1 = _ from (evFlexibilitySet_eq_matrixPolyhedron ..).symm, evFlexibilitySet_def]
    convert hbox ![0, 2] (fun i ↦ by fin_cases i <;> norm_num) (by norm_num) using 2 <;>
      (ext t; fin_cases t <;> simp)
  have hbase : U₀ = Icc 0 1 := by
    have hh_eq : h = fun i ↦ batteryRHS (![evPowerLower 0 0 0, evPowerLower 1 1 0] i)
        (![evPowerUpper 0 0 2, evPowerUpper 1 1 2] i)
        (![evEnergyLower 0 0 0 0, evEnergyLower 1 1 0 0] i)
        (![evEnergyUpper 0 0 2, evEnergyUpper 1 0 2] i) := by ext i ⟨b, s⟩; fin_cases i <;> rfl
    change basePolyhedron H h = _; rw [hh_eq, basePolyhedron_batteryMatrix]
    convert hbox 1 (fun _ ↦ zero_le_one) (by norm_num) using 2 <;>
      (ext t; fin_cases t <;> simp [avgVec_apply, Fin.sum_univ_two] <;> norm_num)
  have hint₀ : (interior U₀).Nonempty := by
    rw [hbase]; exact ⟨fun _ ↦ (1 / 2 : ℝ), mem_interior.mpr
      ⟨⋂ i : Fin 2, (fun u : Fin 2 → ℝ ↦ u i) ⁻¹' Ioo 0 1,
        fun u hu ↦ ⟨fun i ↦ (mem_iInter.mp hu i).1.le, fun i ↦ (mem_iInter.mp hu i).2.le⟩,
        isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i),
        mem_iInter.mpr fun _ ↦ by norm_num⟩⟩
  have hvol₀ : setVolume U₀ = 1 := by
    rw [hbase, setVolume_apply, measureReal_def,
      Real.volume_Icc_pi_toReal (zero_le_one : (0 : Fin 2 → ℝ) ≤ 1)]; simp
  have hagg : aggregateSet U = Icc 0 2 := by
    ext u; simp only [mem_aggregateSet_iff, Fin.sum_univ_two, mem_Icc, Pi.le_def,
      Fin.forall_fin_two, Pi.ofNat_apply]; constructor
    · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
      simp only [hU0_eq, hU1_eq, mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1
      simp only [Pi.add_apply]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hu0_lo, hu1_lo⟩, ⟨hu0_hi, hu1_hi⟩⟩
      change 0 ≤ u 0 at hu0_lo; change 0 ≤ u 1 at hu1_lo
      exact ⟨![![u 0, 0], ![0, u 1]], ⟨by rw [show U 0 = _ from hU0_eq, mem_Icc]; simp [Pi.le_def,
          Fin.forall_fin_two, hu0_lo, hu0_hi],
        by rw [show U 1 = _ from hU1_eq, mem_Icc]; simp [Pi.le_def, Fin.forall_fin_two,
          hu1_lo, hu1_hi]⟩, by ext j; fin_cases j <;> simp⟩
  have hzhao_zero : ∀ γ α, IsZhaoHomotheticFeasible H (avgVec h) h γ α → α 0 = 0 ∧ α 1 = 0 ∧
      setVolume (affineImage (∑ i, γ i)
        ((∑ i, α i) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) U₀) = 0 := fun γ α hz ↦ by
    have hU0_def : U₀ = Matrix.matrixPolyhedron H (avgVec h) := basePolyhedron_def H h
    have hα0 : α 0 = 0 := zhao_scaling_eq_zero_of_ev_window (a := 0) (d := 0) hint₀
      (Or.inr (by decide)) (by
        rw [hU0_def, evFlexibilitySet_eq_matrixPolyhedron]
        exact (isZhaoHomotheticFeasible_iff.mp hz) 0)
    have hα1 : α 1 = 0 := zhao_scaling_eq_zero_of_ev_window (a := 1) (d := 1) hint₀
      (Or.inl (by decide)) (by
        rw [hU0_def, evFlexibilitySet_eq_matrixPolyhedron]
        exact (isZhaoHomotheticFeasible_iff.mp hz) 1)
    have hsum : ∑ i : Fin 2, α i = 0 := by rw [Fin.sum_univ_two, hα0, hα1, add_zero]
    exact ⟨hα0, hα1, by rw [hsum, affineImage_def, setVolume_image_affine]; simp⟩
  let Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![Matrix.diagonal ![2, 0], Matrix.diagonal ![0, 2]]
  have hne₀ : (Matrix.matrixPolyhedron H (avgVec h)).Nonempty :=
    ⟨0, by rw [← basePolyhedron_def, show basePolyhedron H h = U₀ from rfl, hbase]; simp⟩
  have hΓ_sub : ∀ i, affineImage 0 (Γ i) (Matrix.matrixPolyhedron H (avgVec h)) ⊆ U i := by
    intro i y hy; obtain ⟨x, hx, rfl⟩ := mem_affineImage_iff.mp hy
    rw [← basePolyhedron_def, show basePolyhedron H h = U₀ from rfl, hbase, mem_Icc] at hx
    have h00 : 0 ≤ x 0 := hx.1 0; have h10 : x 0 ≤ 1 := hx.2 0
    have h01 : 0 ≤ x 1 := hx.1 1; have h11 : x 1 ≤ 1 := hx.2 1
    fin_cases i <;> dsimp only <;> [rw [Fin.zero_eta, hU0_eq]; rw [Fin.mk_one, hU1_eq]] <;>
      simp only [Γ, mem_Icc, zero_add, Matrix.mulVec_diagonal, Pi.le_def, Fin.forall_fin_two,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  choose Λ hΛ using fun i ↦
    (affineImage_matrixPolyhedron_subset_iff hne₀ H (h i) 0 (Γ i)).mp (hΓ_sub i)
  have hsp : IsStructPresInnerLPFeasible H (avgVec h) h 0 2 0 Γ Λ :=
    isStructPresInnerLPFeasible_iff.mpr ⟨by simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Γ, Fin.sum_univ_two, Matrix.diagonal],
      by norm_num, fun i ↦ (hΛ i).1, fun i ↦ (hΛ i).2.1, fun i ↦ (hΛ i).2.2⟩
  have hPset_eq : Pset = aggregateSet U := by
    dsimp only [Pset]; rw [affineImage_zero_smul_one, hagg, hbase]; ext y
    simp only [Set.mem_smul_set, mem_Icc]; refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hy⟩ ↦
      ⟨fun j ↦ hy ▸ mul_nonneg zero_le_two (hx0 j), fun j ↦ by
        rw [← hy]; have : x j ≤ 1 := hx1 j; change (2 : ℝ) * x j ≤ 2; linarith⟩,
      fun ⟨hy0, hy1⟩ ↦ ⟨fun j ↦ y j / 2, ⟨fun j ↦ div_nonneg (hy0 j) zero_le_two, fun j ↦ by
        have : y j ≤ 2 := hy1 j; change y j / 2 ≤ 1; linarith⟩,
        by ext j; change (2 : ℝ) * (y j / 2) = y j; ring⟩⟩
  have hvol_P : setVolume Pset = 4 := by
    have hv := hsp.setVolume; rw [← basePolyhedron_def H h] at hv
    rw [show setVolume Pset = _ from hv, Fintype.card_fin, hvol₀]; norm_num
  exact ⟨hbase, hint₀, by simpa using finrank_vectorSpan_eq_card_of_interior_nonempty hint₀,
    hvol₀, hagg, hzhao_zero, Γ, Λ, hsp, hsp.to_isGeneralInnerLPFeasible, hPset_eq, hvol_P,
    by rw [← hPset_eq, volumeRatio_apply, hvol_P]; norm_num⟩

/-! ### 3. Homogeneous EV Population (`σ = 0`) Exact Recovery -/

/-- Homothetic approximation with `γ i = 0, α i = 1` recovers `(N : ℝ) • U₀` when `h i = h₀`. -/
theorem homogeneous_isZhaoHomotheticFeasible {N : ℕ} (hN : 0 < N) {m n : Type*} [Fintype n]
    [DecidableEq n] (H : Matrix m n ℝ) {h : Fin N → m → ℝ} {h₀ : m → ℝ} (heq : ∀ i, h i = h₀) :
    IsZhaoHomotheticFeasible H (avgVec h) h (fun _ ↦ 0) (fun _ ↦ 1) ∧
    affineImage (∑ _ : Fin N, (0 : n → ℝ))
        ((∑ _ : Fin N, (1 : ℝ)) • (1 : Matrix n n ℝ)) (basePolyhedron H h) =
      aggregateSet (fun i ↦ Matrix.matrixPolyhedron H (h i)) := by
  have havg : avgVec h = h₀ := by rw [show h = fun _ ↦ h₀ from funext heq, avgVec_const hN]
  refine ⟨isZhaoHomotheticFeasible_iff.mpr fun i ↦ by
    rw [havg, heq i, one_smul, affineImage_zero_one], ?_⟩
  simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    affineImage_zero_smul_one,
    aggregateSet_matrixPolyhedron_eq_nsmul_basePolyhedron_of_eq hN H heq]

/-- Structure-preserving LP with `(0, N, 0, 1, 1)` recovers `aggregateSet U` when `h i = h₀`. -/
theorem homogeneous_isStructPresInnerLPFeasible {N : ℕ} (hN : 0 < N) {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (H : Matrix m n ℝ) {h : Fin N → m → ℝ}
    {h₀ : m → ℝ} (heq : ∀ i, h i = h₀) :
    IsStructPresInnerLPFeasible H (avgVec h) h 0 (N : ℝ) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) ∧
    affineImage 0 ((N : ℝ) • (1 : Matrix n n ℝ)) (basePolyhedron H h) =
      aggregateSet (fun i ↦ Matrix.matrixPolyhedron H (h i)) := by
  have havg : avgVec h = h₀ := by rw [show h = fun _ ↦ h₀ from funext heq, avgVec_const hN]
  refine ⟨isStructPresInnerLPFeasible_iff.mpr ⟨by simp, by simp [Nat.cast_smul_eq_nsmul],
    Nat.cast_pos.mpr hN, fun _ r c ↦ by by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc],
    fun _ ↦ by simp, fun i ↦ by
      rw [Matrix.one_mulVec, havg, heq i, Matrix.mulVec_zero, sub_zero]⟩,
    by rw [affineImage_zero_smul_one]
       exact (aggregateSet_matrixPolyhedron_eq_nsmul_basePolyhedron_of_eq hN H heq).symm⟩

/-- General affine LP with `(0, N • 1, 0, 1, 1)` recovers `aggregateSet U` when `h i = h₀`. -/
theorem homogeneous_isGeneralInnerLPFeasible {N : ℕ} (hN : 0 < N) {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (H : Matrix m n ℝ) {h : Fin N → m → ℝ}
    {h₀ : m → ℝ} (heq : ∀ i, h i = h₀) :
    IsGeneralInnerLPFeasible H (avgVec h) h 0 ((N : ℝ) • (1 : Matrix n n ℝ))
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) ∧
    affineImage 0 ((N : ℝ) • (1 : Matrix n n ℝ)) (basePolyhedron H h) =
      aggregateSet (fun i ↦ Matrix.matrixPolyhedron H (h i)) :=
  (homogeneous_isStructPresInnerLPFeasible hN H heq).imp (·.to_isGeneralInnerLPFeasible) id

/-- For `N > 0` identical full-horizon EVs (`σ = 0`) with strict parameter slack, all three inner
approximation methods recover the exact aggregate EV flexibility set and achieve unit volume
ratio `ρ(P, Q) = 1` against both the aggregate set and the outer dilation `N • U₀`. -/
theorem homogeneous_exact_recovery_and_volumeRatio {N T : ℕ} (hN : 0 < N) (hT : 0 < T)
    {δ : ℝ} (hδ : 0 < δ) {uMin uMax xInit xFin xMax : ℝ} (hxInit0 : 0 < xInit)
    (hxInitMax : xInit < xMax) (hxFin0 : 0 ≤ xFin) (hxFinMax : xFin < xMax)
    (hRateMin : (T : ℝ) * uMin * δ < xFin - xInit)
    (hRateMax : xFin - xInit < (T : ℝ) * uMax * δ) :
    let a : Fin T := ⟨0, hT⟩; let d : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
    let h₀ := evBatteryRHS a d uMin uMax xInit xFin xMax
    let h : Fin N → Fin 4 × Fin T → ℝ := fun _ ↦ h₀; let H := batteryMatrix T δ
    let U₀ := basePolyhedron H h; let U := fun i : Fin N ↦ Matrix.matrixPolyhedron H (h i)
    let Pset := affineImage 0 ((N : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) U₀
    IsZhaoHomotheticFeasible H (avgVec h) h (fun _ ↦ 0) (fun _ ↦ 1) ∧
    IsStructPresInnerLPFeasible H (avgVec h) h 0 (N : ℝ) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) ∧
    IsGeneralInnerLPFeasible H (avgVec h) h 0 ((N : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ))
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) ∧
    Pset = aggregateSet U ∧ Pset = (N : ℝ) • U₀ ∧
    volumeRatio Pset (aggregateSet U) = 1 ∧ volumeRatio Pset ((N : ℝ) • U₀) = 1 := by
  intro a d h₀ h H U₀ U Pset
  obtain ⟨hzhao, -⟩ := homogeneous_isZhaoHomotheticFeasible hN H fun _ ↦ rfl
  obtain ⟨hsp, hP_agg⟩ := homogeneous_isStructPresInnerLPFeasible hN H fun _ ↦ rfl
  have hP_nsmul : Pset = (N : ℝ) • U₀ := affineImage_zero_smul_one (N : ℝ) U₀
  have hU₀_eq : basePolyhedron H h = evFlexibilitySet δ a d uMin uMax xInit xFin xMax := by
    rw [basePolyhedron_def, avgVec_const hN, evFlexibilitySet_eq_matrixPolyhedron]
  have hvolP_pos : 0 < setVolume Pset := by
    dsimp only [Pset, U₀]; rw [basePolyhedron_def, hsp.setVolume, ← basePolyhedron_def, hU₀_eq]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hN) _)
      (setVolume_pos_of_isBounded_of_nonempty_interior
        (isCompact_evFlexibilitySet δ a d uMin uMax xInit xFin xMax).isBounded
        (evFlexibilitySet_interior_nonempty hT hδ hxInit0 hxInitMax hxFin0 hxFinMax
          hRateMin hRateMax))
  exact ⟨hzhao, hsp, hsp.to_isGeneralInnerLPFeasible, hP_agg, hP_nsmul,
    by rw [← hP_agg, volumeRatio_apply, div_self hvolP_pos.ne'],
    by rw [← hP_nsmul, volumeRatio_apply, div_self hvolP_pos.ne']⟩

/-- For `N > 0` identical full-horizon EVs (`σ = 0`) with strict parameter slack and any margin
`0 < ε ≤ (N : ℝ)⁻¹`, the strictly diagonally dominant outer LP (`Z = (N : ℝ)⁻¹ • 1`) produces
`Qset = affineImage 0 Z⁻¹ U₀ = aggregateSet U` and achieves unit volume ratio `ρ(Pset, Qset) = 1`
jointly with all three inner approximation methods. -/
theorem homogeneous_outerLP_exact_recovery {N T : ℕ} (hN : 0 < N) (hT : 0 < T)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ (N : ℝ)⁻¹)
    {uMin uMax xInit xFin xMax : ℝ} (hxInit0 : 0 < xInit) (hxInitMax : xInit < xMax)
    (hxFin0 : 0 ≤ xFin) (hxFinMax : xFin < xMax)
    (hRateMin : (T : ℝ) * uMin * δ < xFin - xInit)
    (hRateMax : xFin - xInit < (T : ℝ) * uMax * δ) :
    let a : Fin T := ⟨0, hT⟩; let d : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
    let h₀ := evBatteryRHS a d uMin uMax xInit xFin xMax
    let h : Fin N → Fin 4 × Fin T → ℝ := fun _ ↦ h₀; let H := batteryMatrix T δ
    let U₀ := basePolyhedron H h; let U := fun i : Fin N ↦ Matrix.matrixPolyhedron H (h i)
    let Z : Matrix (Fin T) (Fin T) ℝ := (N : ℝ)⁻¹ • 1
    let Pset := affineImage 0 ((N : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) U₀
    let Qset := affineImage 0 Z⁻¹ U₀
    IsOuterDiagDomLPFeasible H (avgVec h) h ε Z 0
      (fun _ ↦ (N : ℝ)⁻¹ • (1 : Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ)) ∧
    Qset = aggregateSet U ∧ Pset = Qset ∧ volumeRatio Pset Qset = 1 := by
  intro a d h₀ h H U₀ U Z Pset Qset
  have havg : avgVec h = h₀ := avgVec_const hN h₀
  have hout : IsOuterDiagDomLPFeasible H (avgVec h) h ε Z 0
      (fun _ ↦ (N : ℝ)⁻¹ • (1 : Matrix (Fin 4 × Fin T) (Fin 4 × Fin T) ℝ)) := by
    rw [havg]
    simpa only [Fintype.card_fin] using
      isOuterDiagDomLPFeasible_const_of_le_inv_card (ι := Fin N) H h₀ hε_pos
        (by simpa only [Fintype.card_fin] using hε_le)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hZ_inv : Z⁻¹ = (N : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ) := by
    have hmul : Z * ((N : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) = 1 := by
      dsimp [Z]; rw [Matrix.mul_smul, Matrix.smul_mul, one_mul, smul_smul, mul_inv_cancel₀ hN0,
        one_smul]
    calc
      Z⁻¹ = Z⁻¹ * (Z * ((N : ℝ) • 1)) := by rw [hmul, mul_one]
      _ = (Z⁻¹ * Z) * ((N : ℝ) • 1) := (Matrix.mul_assoc _ _ _).symm
      _ = (N : ℝ) • 1 := by rw [Matrix.nonsing_inv_mul Z hout.det_ne_zero.isUnit, one_mul]
  have hrec := homogeneous_exact_recovery_and_volumeRatio hN hT hδ hxInit0 hxInitMax hxFin0
    hxFinMax hRateMin hRateMax
  have hP_agg : Pset = aggregateSet U := hrec.2.2.2.1
  have hvol_ratio : volumeRatio Pset (aggregateSet U) = 1 := hrec.2.2.2.2.2.1
  have hPQ : Pset = Qset := by dsimp [Pset, Qset]; rw [hZ_inv]
  have hQ_agg : Qset = aggregateSet U := hPQ.symm.trans hP_agg
  exact ⟨hout, hQ_agg, hPQ, hQ_agg ▸ hvol_ratio⟩

end Papers.arxiv_2207_07067
