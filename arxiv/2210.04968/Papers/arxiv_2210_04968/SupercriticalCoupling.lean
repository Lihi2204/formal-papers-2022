module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. de Carvalho, Fábio P. Machado,
   "The coverage ratio of the frog model on complete graphs", arXiv:2210.04968v1,
   https://arxiv.org/abs/2210.04968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.BranchingProcess.Extinction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2210_04968.AuxProcess
public import Papers.arxiv_2210_04968.EquivalenceAndChernoff

import TauCeti.Probability.Independence.InfinitePi

/-!
# Supercritical Parameters and Monotone Coupling on `[0, 1]^ℕ`

This module sets up the supercritical parameters ($k_-$, $k_+$, gap, linear drift slope, and
linear visited-fraction threshold) and constructs the unified monotone coupling on
`unitSeqMeasure` for Section 3.2 of de Carvalho and Machado
(`arXiv:2210.04968v1`), connecting the coupled offspring sequence `coupledX` to `auxOffspring` on
complete graphs $K_{n+1}$ (`1 ≤ n`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_04968.supercritGap`, `Papers.arxiv_2210_04968.supercritSlope`,
  `Papers.arxiv_2210_04968.supercritKMinusCoeff`, `Papers.arxiv_2210_04968.supercritKMinus`,
  `Papers.arxiv_2210_04968.supercritKPlusCoeff`, `Papers.arxiv_2210_04968.supercritKPlus`,
  `Papers.arxiv_2210_04968.supercritLinearVisitedCoeff`:
  supercritical thresholds and asymptotic constants.
- `Papers.arxiv_2210_04968.unitIntervalLebesgue`,
  `Papers.arxiv_2210_04968.unitSeqMeasure`: canonical i.i.d. uniform `[0, 1]^ℕ` probability
  space.
- `Papers.arxiv_2210_04968.coupledOffspringStep`, `Papers.arxiv_2210_04968.coupledAuxState`,
  `Papers.arxiv_2210_04968.coupledV`, `Papers.arxiv_2210_04968.coupledX`,
  `Papers.arxiv_2210_04968.coupledXPlus`, `Papers.arxiv_2210_04968.coupledThreshX`:
  simultaneous monotone realization of $(X^-, X, X^+, Y)$ on `unitSeqMeasure`.
- `Papers.arxiv_2210_04968.identDistrib_coupledX_auxOffspring`: distributional equivalence of
  `coupledX` on `unitSeqMeasure` and `auxOffspring` on `frogAuxMeasure ⊤ p` for `K_{n+1}`.

## Source correspondence

- `CovRatio-Out10.tex`:
  - Section 3.2: `supercritKMinus`, `supercritKPlus`, `supercritSlope`,
    `coupledOffspringStep`, `coupledX`, `coupledXPlus`, `coupledThreshX`,
    `identDistrib_coupledX_auxOffspring`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph Set
open scoped ENNReal Topology

namespace Papers.arxiv_2210_04968

/-! ### 1. Supercritical parameters and arithmetic estimates -/

section Parameters

/-- Margin constant $\frac{2p - 1}{8p + 4} > 0$ appearing in the supercritical Chernoff bound. -/
def supercritGap (p : unitInterval) : ℝ :=
  (2 * (p : ℝ) - 1) / (8 * (p : ℝ) + 4)

theorem supercritGap_def (p : unitInterval) :
    supercritGap p = (2 * (p : ℝ) - 1) / (8 * (p : ℝ) + 4) := rfl

theorem supercritGap_pos {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) : 0 < supercritGap p := by
  rw [supercritGap_def]
  exact div_pos (by linarith) (by linarith [p.2.1])

/-- Linear drift slope $\frac{2p}{1 + 2p} - \frac{1}{2} \in (0, 1)$ for $p > 1/2$. -/
def supercritSlope (p : unitInterval) : ℝ :=
  2 * (p : ℝ) / (1 + 2 * (p : ℝ)) - 1 / 2

theorem supercritSlope_def (p : unitInterval) :
    supercritSlope p = 2 * (p : ℝ) / (1 + 2 * (p : ℝ)) - 1 / 2 := rfl

theorem supercritSlope_mem_Ioo {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    supercritSlope p ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < 1 + 2 * (p : ℝ) := by linarith [p.2.1]
  rw [supercritSlope_def]
  refine ⟨?_, ?_⟩
  · rw [lt_sub_iff_add_lt, zero_add, div_lt_div_iff₀ (by norm_num) hden]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hden]
    linarith [p.2.1]

/-- Lower logarithmic coefficient $c_-(p) = \frac{8p}{(1 + 2p)((2p - 1)/(8p + 4))^2}$. -/
def supercritKMinusCoeff (p : unitInterval) : ℝ :=
  2 * (4 * (p : ℝ) / ((1 + 2 * (p : ℝ)) * supercritGap p ^ 2))

theorem supercritKMinusCoeff_def (p : unitInterval) :
    supercritKMinusCoeff p =
      2 * (4 * (p : ℝ) / ((1 + 2 * (p : ℝ)) * supercritGap p ^ 2)) := rfl

theorem supercritKMinusCoeff_pos {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    0 < supercritKMinusCoeff p := by
  rw [supercritKMinusCoeff_def]
  have hp0 : 0 < (p : ℝ) := by linarith
  have hgap : 0 < supercritGap p ^ 2 := pow_pos (supercritGap_pos hp) 2
  positivity

/-- Lower logarithmic threshold $k_-(p, n) = c_-(p) \log n$. -/
def supercritKMinus (p : unitInterval) (n : ℕ) : ℝ :=
  supercritKMinusCoeff p * Real.log (n : ℝ)

theorem supercritKMinus_def (p : unitInterval) (n : ℕ) :
    supercritKMinus p n = supercritKMinusCoeff p * Real.log (n : ℝ) := rfl

theorem supercritKMinus_nonneg (p : unitInterval) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ supercritKMinus p n := by
  rw [supercritKMinus_def]
  have hp : 0 ≤ supercritKMinusCoeff p := by
    rw [supercritKMinusCoeff_def]
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have h1 : 0 ≤ 1 + 2 * (p : ℝ) := by linarith
    exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (mul_nonneg h1 (sq_nonneg _)))
  exact mul_nonneg hp (Real.log_nonneg (by exact_mod_cast hn))

/-- Upper linear threshold coefficient $1 - \frac{2}{1 + 2p} \in (0, 1)$ for $p > 1/2$. -/
def supercritKPlusCoeff (p : unitInterval) : ℝ :=
  1 - 2 / (1 + 2 * (p : ℝ))

theorem supercritKPlusCoeff_def (p : unitInterval) :
    supercritKPlusCoeff p = 1 - 2 / (1 + 2 * (p : ℝ)) := rfl

theorem supercritKPlusCoeff_mem_Ioo {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    supercritKPlusCoeff p ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < 1 + 2 * (p : ℝ) := by linarith [p.2.1]
  rw [supercritKPlusCoeff_def]
  exact ⟨sub_pos.mpr ((div_lt_one hden).mpr (by linarith)),
    sub_lt_self _ (div_pos (by norm_num) hden)⟩

/-- Upper linear threshold $k_+(p, n) = \left(1 - \frac{2}{1 + 2p}\right) n$. -/
def supercritKPlus (p : unitInterval) (n : ℕ) : ℝ :=
  supercritKPlusCoeff p * (n : ℝ)

theorem supercritKPlus_def (p : unitInterval) (n : ℕ) :
    supercritKPlus p n = supercritKPlusCoeff p * (n : ℝ) := rfl

theorem supercritKPlus_nonneg {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) (n : ℕ) :
    0 ≤ supercritKPlus p n := by
  rw [supercritKPlus_def]
  exact mul_nonneg (supercritKPlusCoeff_mem_Ioo hp).1.le (Nat.cast_nonneg n)

theorem supercritKPlus_le {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) (n : ℕ) :
    supercritKPlus p n ≤ (n : ℝ) := by
  rw [supercritKPlus_def]
  exact mul_le_of_le_one_left (Nat.cast_nonneg n) (supercritKPlusCoeff_mem_Ioo hp).2.le

/-- Linear lower-bound fraction for visited vertices in the supercritical regime ($p > 1/2$):
$\frac{1}{2} (1 - \frac{2}{1 + 2p}) (1 + \frac{2p}{1 + 2p} - \frac{1}{2}) \in (0, 1)$. -/
def supercritLinearVisitedCoeff (p : unitInterval) : ℝ :=
  supercritKPlusCoeff p * (1 + supercritSlope p) / 2

theorem supercritLinearVisitedCoeff_def (p : unitInterval) :
    supercritLinearVisitedCoeff p = supercritKPlusCoeff p * (1 + supercritSlope p) / 2 := rfl

theorem supercritLinearVisitedCoeff_mem_Ioo {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    supercritLinearVisitedCoeff p ∈ Set.Ioo (0 : ℝ) 1 := by
  have hplus := supercritKPlusCoeff_mem_Ioo hp
  have hsl := supercritSlope_mem_Ioo hp
  rw [supercritLinearVisitedCoeff_def]
  refine ⟨by nlinarith [hplus.1, hsl.1], ?_⟩
  have hlt2 : 1 + supercritSlope p < 2 := by linarith [hsl.2]
  have hprod : supercritKPlusCoeff p * (1 + supercritSlope p) < 1 * 2 :=
    mul_lt_mul' hplus.2.le hlt2 (by linarith [hsl.1]) zero_lt_one
  linarith

end Parameters

/-! ### 2. Unified monotone coupling on `[0, 1]^ℕ` -/

section MonotoneCoupling

/-- Uniform probability measure on `[0, 1] ⊆ ℝ`. -/
noncomputable def unitIntervalLebesgue : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitIntervalLebesgue_def :
    unitIntervalLebesgue = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

instance isProbabilityMeasure_unitIntervalLebesgue :
    IsProbabilityMeasure unitIntervalLebesgue :=
  ⟨by rw [unitIntervalLebesgue_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private lemma unitIntervalLebesgue_real_Iio {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    unitIntervalLebesgue.real (Set.Iio r) = r := by
  rw [measureReal_def, unitIntervalLebesgue_def, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio r ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) r := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hr1⟩⟩
  rw [hinter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hr0]

private lemma unitIntervalLebesgue_real_Ici {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    unitIntervalLebesgue.real (Set.Ici r) = 1 - r := by
  have hcompl : Set.Ici r = (Set.Iio r)ᶜ := by ext x; simp
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iio, unitIntervalLebesgue_real_Iio hr0 hr1]

/-- Canonical i.i.d. uniform `[0, 1]` sequence probability space `ℕ → ℝ`. -/
noncomputable def unitSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ unitIntervalLebesgue

theorem unitSeqMeasure_def :
    unitSeqMeasure = Measure.infinitePi fun _ : ℕ ↦ unitIntervalLebesgue := rfl

instance isProbabilityMeasure_unitSeqMeasure : IsProbabilityMeasure unitSeqMeasure := by
  rw [unitSeqMeasure_def]; infer_instance

/-- Threshold offspring decoder on `[0, 1]`: given survival probability `p`, `1`-jump probability
weight `r ∈ [0, 1]`, and uniform draw `u ∈ [0, 1]`, outputs `0` on `[0, 1 - p)`, `1` on
`[1 - p, 1 - p + p * r)`, and `2` on `[1 - p + p * r, 1)` (clamping `r` into `[0, 1]` and
returning `1` when `r ≥ 1`). As `r` increases, the output decreases monotonically. -/
def coupledOffspringStep (p : unitInterval) (r : ℝ) (u : ℝ) : ℕ :=
  let r' := min 1 (max 0 r)
  if u < 1 - (p : ℝ) then 0
  else if 1 ≤ r' ∨ u < 1 - (p : ℝ) + (p : ℝ) * r' then 1
  else 2

theorem coupledOffspringStep_def (p : unitInterval) (r u : ℝ) :
    coupledOffspringStep p r u =
      let r' := min 1 (max 0 r)
      if u < 1 - (p : ℝ) then 0
      else if 1 ≤ r' ∨ u < 1 - (p : ℝ) + (p : ℝ) * r' then 1
      else 2 := rfl

theorem coupledOffspringStep_le_two (p : unitInterval) (r u : ℝ) :
    coupledOffspringStep p r u ≤ 2 := by
  rw [coupledOffspringStep_def]; dsimp only; split_ifs <;> omega

theorem coupledOffspringStep_antitone_threshold {p : unitInterval} {r₁ r₂ u : ℝ} (hr : r₁ ≤ r₂) :
    coupledOffspringStep p r₂ u ≤ coupledOffspringStep p r₁ u := by
  rw [coupledOffspringStep_def, coupledOffspringStep_def]; dsimp only
  set a := min 1 (max 0 r₁)
  set b := min 1 (max 0 r₂)
  have hab : a ≤ b := min_le_min le_rfl (max_le_max le_rfl hr)
  by_cases h0 : u < 1 - (p : ℝ)
  · simp [h0]
  · have hm : 1 - (p : ℝ) + (p : ℝ) * a ≤ 1 - (p : ℝ) + (p : ℝ) * b :=
      add_le_add_right (mul_le_mul_of_nonneg_left hab p.2.1) _
    by_cases h1 : 1 ≤ a ∨ u < 1 - (p : ℝ) + (p : ℝ) * a
    · have h2 : 1 ≤ b ∨ u < 1 - (p : ℝ) + (p : ℝ) * b :=
        h1.elim (fun h ↦ Or.inl (h.trans hab)) (fun h ↦ Or.inr (lt_of_lt_of_le h hm))
      simp [h0, h1, h2]
    · by_cases h2 : 1 ≤ b ∨ u < 1 - (p : ℝ) + (p : ℝ) * b <;> simp [h0, h1, h2]

theorem coupledOffspringStep_eq_two_antitone {p : unitInterval} {r₁ r₂ u : ℝ} (hr : r₁ ≤ r₂)
    (h : coupledOffspringStep p r₂ u = 2) : coupledOffspringStep p r₁ u = 2 := by
  have hle := coupledOffspringStep_antitone_threshold (p := p) (u := u) hr
  have h2 := coupledOffspringStep_le_two p r₁ u
  omega

theorem measurable_coupledOffspringStep (p : unitInterval) (r : ℝ) :
    Measurable (coupledOffspringStep p r) := by
  have hfn : coupledOffspringStep p r =
      fun u ↦
        if u < 1 - (p : ℝ) then 0
        else if 1 ≤ min 1 (max 0 r) ∨ u < 1 - (p : ℝ) + (p : ℝ) * min 1 (max 0 r) then 1
        else 2 := funext (coupledOffspringStep_def p r)
  rw [hfn]
  by_cases hr : 1 ≤ min 1 (max 0 r)
  · simp only [hr, true_or, ↓reduceIte]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  · simp only [hr, false_or]
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma map_coupledOffspringStep_unitIntervalLebesgue (p : unitInterval) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    unitIntervalLebesgue.map (coupledOffspringStep p r) =
      binaryOffspringMeasure (1 - (p : ℝ)) ((p : ℝ) * r) ((p : ℝ) * (1 - r)) := by
  have hr' : min 1 (max 0 r) = r := by rw [max_eq_right hr0, min_eq_right hr1]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have ha0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
  have ha1 : 1 - (p : ℝ) ≤ 1 := sub_le_self _ hp0
  have hb0 : 0 ≤ 1 - (p : ℝ) + (p : ℝ) * r := add_nonneg ha0 (mul_nonneg hp0 hr0)
  have hb1 : 1 - (p : ℝ) + (p : ℝ) * r ≤ 1 := by nlinarith
  have hab : 1 - (p : ℝ) ≤ 1 - (p : ℝ) + (p : ℝ) * r :=
    le_add_of_nonneg_right (mul_nonneg hp0 hr0)
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply (measurable_coupledOffspringStep p r) (measurableSet_singleton k),
    ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, binaryOffspringMeasure_apply]
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt
  · have hfn : coupledOffspringStep p 1 = fun u ↦ if u < 1 - (p : ℝ) then (0 : ℕ) else 1 := by
      funext u
      simp only [coupledOffspringStep_def, min_eq_left, max_eq_right zero_le_one, le_refl,
        true_or, ↓reduceIte]
    rw [hfn]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hp0set : (fun u : ℝ ↦ if u < 1 - (p : ℝ) then (0 : ℕ) else 1) ⁻¹' {0} =
          Set.Iio (1 - (p : ℝ)) := by
        ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio]
        by_cases h : u < 1 - (p : ℝ) <;> simp [h]
      rw [hp0set, unitIntervalLebesgue_real_Iio ha0 ha1]; simp
    · rcases eq_or_ne k 1 with rfl | hk1
      · have hp1set : (fun u : ℝ ↦ if u < 1 - (p : ℝ) then (0 : ℕ) else 1) ⁻¹' {1} =
            Set.Ici (1 - (p : ℝ)) := by
          ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici]
          by_cases h : u < 1 - (p : ℝ)
          · simp [h, not_le.mpr h]
          · simp [h, not_lt.mp h]
        rw [hp1set, unitIntervalLebesgue_real_Ici ha0 ha1]
        have h1mp : 1 - (1 - (p : ℝ)) = (p : ℝ) := by ring
        rw [h1mp]; simp
      · have hpkset : (fun u : ℝ ↦ if u < 1 - (p : ℝ) then (0 : ℕ) else 1) ⁻¹' {k} = ∅ := by
          ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          split_ifs <;> omega
        rw [hpkset, measureReal_empty]; simp [hk0.symm, hk1.symm]
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hpre : coupledOffspringStep p r ⁻¹' {0} = Set.Iio (1 - (p : ℝ)) := by
        ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio,
          coupledOffspringStep_def, hr', not_le.mpr hr_lt, false_or]
        split_ifs with h1 _ <;> simp [h1]
      rw [hpre, unitIntervalLebesgue_real_Iio ha0 ha1]; simp
    · rcases eq_or_ne k 1 with rfl | hk1
      · have hpre : coupledOffspringStep p r ⁻¹' {1} =
            Set.Iio (1 - (p : ℝ) + (p : ℝ) * r) \ Set.Iio (1 - (p : ℝ)) := by
          ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Iio,
            coupledOffspringStep_def, hr', not_le.mpr hr_lt, false_or]
          by_cases h1 : u < 1 - (p : ℝ)
          · simp [h1]
          · by_cases h2 : u < 1 - (p : ℝ) + (p : ℝ) * r <;> simp [h1, h2]
        rw [hpre, measureReal_sdiff (Set.Iio_subset_Iio hab) measurableSet_Iio,
          unitIntervalLebesgue_real_Iio hb0 hb1, unitIntervalLebesgue_real_Iio ha0 ha1]
        simp [add_sub_cancel_left]
      · rcases eq_or_ne k 2 with rfl | hk2
        · have hpre : coupledOffspringStep p r ⁻¹' {2} =
              Set.Ici (1 - (p : ℝ) + (p : ℝ) * r) := by
            ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici,
              coupledOffspringStep_def, hr', not_le.mpr hr_lt, false_or]
            split_ifs with h1 h2
            · simp [not_le.mpr (lt_of_lt_of_le h1 hab)]
            · simp [not_le.mpr h2]
            · simp [not_lt.mp h2]
          rw [hpre, unitIntervalLebesgue_real_Ici hb0 hb1]
          have heq : 1 - (1 - (p : ℝ) + (p : ℝ) * r) = (p : ℝ) * (1 - r) := by ring
          rw [heq]; simp
        · have hpre : coupledOffspringStep p r ⁻¹' {k} = ∅ := by
            ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false]
            have := coupledOffspringStep_le_two p r u; omega
          rw [hpre, measureReal_empty]
          simp [hk0.symm, hk1.symm, hk2.symm]

/-- Inductive realization `(X^{\mathrm{cpl}}_{k-1}, V'^{\mathrm{cpl}}_k)` on `ℕ → ℝ` for
`K_{n+1}` (`1 ≤ n`), starting with `V'_0 = 1`. -/
def coupledAuxState (n : ℕ) (p : unitInterval) (U : ℕ → ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let st := coupledAuxState n p U k
    let x := coupledOffspringStep p (((st.2 : ℝ) - 1) / (n : ℝ)) (U k)
    (x, st.2 + if x = 2 then 1 else 0)

theorem coupledAuxState_zero (n : ℕ) (p : unitInterval) (U : ℕ → ℝ) :
    coupledAuxState n p U 0 = (0, 1) := rfl

theorem coupledAuxState_succ (n : ℕ) (p : unitInterval) (U : ℕ → ℝ) (k : ℕ) :
    coupledAuxState n p U (k + 1) =
      let st := coupledAuxState n p U k
      let x := coupledOffspringStep p (((st.2 : ℝ) - 1) / (n : ℝ)) (U k)
      (x, st.2 + if x = 2 then 1 else 0) := rfl

/-- Coupled potentially-visited count $V'^{\mathrm{cpl}}_k(U)$ at the end of `k` rounds. -/
def coupledV (n : ℕ) (p : unitInterval) (U : ℕ → ℝ) (k : ℕ) : ℕ :=
  (coupledAuxState n p U k).2

theorem coupledV_zero (n : ℕ) (p : unitInterval) (U : ℕ → ℝ) : coupledV n p U 0 = 1 := rfl

/-- Coupled offspring variable $X^{\mathrm{cpl}}_k(U)$ at 0-indexed round `k`. -/
def coupledX (n : ℕ) (p : unitInterval) (U : ℕ → ℝ) (k : ℕ) : ℕ :=
  coupledOffspringStep p (((coupledV n p U k : ℝ) - 1) / (n : ℝ)) (U k)

theorem coupledV_succ (n : ℕ) (p : unitInterval) (U : ℕ → ℝ) (k : ℕ) :
    coupledV n p U (k + 1) = coupledV n p U k + if coupledX n p U k = 2 then 1 else 0 := rfl

theorem coupledV_apply (n : ℕ) (p : unitInterval) (U : ℕ → ℝ) (k : ℕ) :
    coupledV n p U k = 1 + ∑ j ∈ Finset.range k, if coupledX n p U j = 2 then 1 else 0 := by
  induction k with
  | zero => simp [coupledV_zero]
  | succ k ih => rw [coupledV_succ, ih, Finset.sum_range_succ, add_assoc]

theorem coupledV_pos (n : ℕ) (p : unitInterval) (U : ℕ → ℝ) (k : ℕ) :
    1 ≤ coupledV n p U k := by
  rw [coupledV_apply]; exact Nat.le_add_right _ _

theorem coupledV_le_succ (n : ℕ) (p : unitInterval) (U : ℕ → ℝ) (k : ℕ) :
    coupledV n p U k ≤ k + 1 := by
  induction k with
  | zero => simp [coupledV_zero]
  | succ k ih => rw [coupledV_succ]; split_ifs <;> omega

theorem coupledX_le_two (n : ℕ) (p : unitInterval) (U : ℕ → ℝ) (k : ℕ) :
    coupledX n p U k ≤ 2 :=
  coupledOffspringStep_le_two _ _ _

/-- For `K_{n+1}` (`1 ≤ n`), `coupledV n p U k ≤ n + 1` holds deterministically at every step `k`.
-/
theorem coupledV_le_card {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) (U : ℕ → ℝ) (k : ℕ) :
    coupledV n p U k ≤ n + 1 := by
  induction k with
  | zero => simp [coupledV_zero]
  | succ k ih =>
    rw [coupledV_succ]
    rcases lt_or_eq_of_le ih with hlt | heq
    · split_ifs <;> omega
    · have hr : ((coupledV n p U k : ℝ) - 1) / (n : ℝ) = 1 := by
        rw [heq]; push_cast
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]; ring
      have hne2 : coupledX n p U k ≠ 2 := by
        rw [coupledX, hr, coupledOffspringStep_def]
        dsimp only
        have hr' : min 1 (max 0 (1 : ℝ)) = 1 := by norm_num
        rw [hr']
        split_ifs with h1 h2
        · omega
        · omega
        · exfalso; exact h2 (Or.inl le_rfl)
      rw [ite_eq_right hne2, add_zero, heq]

theorem coupledV_congr_of_lt {n : ℕ} {p : unitInterval} {U₁ U₂ : ℕ → ℝ} {k : ℕ}
    (h : ∀ j < k, U₁ j = U₂ j) : coupledV n p U₁ k = coupledV n p U₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    rw [coupledV_succ, coupledV_succ, coupledX, coupledX, ih', h k (Nat.lt_succ_self k)]

theorem coupledX_congr_of_le {n : ℕ} {p : unitInterval} {U₁ U₂ : ℕ → ℝ} {k : ℕ}
    (h : ∀ j ≤ k, U₁ j = U₂ j) : coupledX n p U₁ k = coupledX n p U₂ k := by
  rw [coupledX, coupledX, coupledV_congr_of_lt fun j hj ↦ h j hj.le, h k le_rfl]

theorem measurable_coupledV (n : ℕ) (p : unitInterval) (k : ℕ) :
    Measurable (coupledV n p · k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hX : Measurable (coupledX n p · k) := by
      have hr : Measurable (fun U : ℕ → ℝ ↦ ((coupledV n p U k : ℝ) - 1) / (n : ℝ)) :=
        ((measurable_from_top.comp ih).sub measurable_const).div_const (n : ℝ)
      have hfn : (fun U : ℕ → ℝ ↦ coupledX n p U k) =
          fun U ↦
            if U k < 1 - (p : ℝ) then 0
            else if 1 ≤ min 1 (max 0 (((coupledV n p U k : ℝ) - 1) / (n : ℝ))) ∨
              U k < 1 - (p : ℝ) +
                (p : ℝ) * min 1 (max 0 (((coupledV n p U k : ℝ) - 1) / (n : ℝ)))
            then 1 else 2 :=
        funext fun U ↦ coupledOffspringStep_def p (((coupledV n p U k : ℝ) - 1) / (n : ℝ)) (U k)
      rw [hfn]
      have hm1 : Measurable (fun U : ℕ → ℝ ↦
          min 1 (max 0 (((coupledV n p U k : ℝ) - 1) / (n : ℝ)))) :=
        measurable_const.min (measurable_const.max hr)
      have hset0 : MeasurableSet {U : ℕ → ℝ | U k < 1 - (p : ℝ)} :=
        measurableSet_lt (measurable_pi_apply k) measurable_const
      have hset1 : MeasurableSet {U : ℕ → ℝ |
          1 ≤ min 1 (max 0 (((coupledV n p U k : ℝ) - 1) / (n : ℝ))) ∨
          U k < 1 - (p : ℝ) +
            (p : ℝ) * min 1 (max 0 (((coupledV n p U k : ℝ) - 1) / (n : ℝ)))} :=
        (measurableSet_le measurable_const hm1).union
          (measurableSet_lt (measurable_pi_apply k)
            (measurable_const.add (measurable_const.mul hm1)))
      exact Measurable.ite hset0 measurable_const
        (Measurable.ite hset1 measurable_const measurable_const)
    simp_rw [coupledV_succ]
    exact ih.add (Measurable.ite (hX (measurableSet_singleton 2)) measurable_const measurable_const)

theorem measurable_coupledX (n : ℕ) (p : unitInterval) (k : ℕ) :
    Measurable (coupledX n p · k) := by
  have hr : Measurable (fun U : ℕ → ℝ ↦ ((coupledV n p U k : ℝ) - 1) / (n : ℝ)) :=
    ((measurable_from_top.comp (measurable_coupledV n p k)).sub measurable_const).div_const (n : ℝ)
  have hfn : (fun U : ℕ → ℝ ↦ coupledX n p U k) =
      fun U ↦
        if U k < 1 - (p : ℝ) then 0
        else if 1 ≤ min 1 (max 0 (((coupledV n p U k : ℝ) - 1) / (n : ℝ))) ∨
          U k < 1 - (p : ℝ) +
            (p : ℝ) * min 1 (max 0 (((coupledV n p U k : ℝ) - 1) / (n : ℝ)))
        then 1 else 2 :=
    funext fun U ↦ coupledOffspringStep_def p (((coupledV n p U k : ℝ) - 1) / (n : ℝ)) (U k)
  rw [hfn]
  have hm1 : Measurable (fun U : ℕ → ℝ ↦
      min 1 (max 0 (((coupledV n p U k : ℝ) - 1) / (n : ℝ)))) :=
    measurable_const.min (measurable_const.max hr)
  have hset0 : MeasurableSet {U : ℕ → ℝ | U k < 1 - (p : ℝ)} :=
    measurableSet_lt (measurable_pi_apply k) measurable_const
  have hset1 : MeasurableSet {U : ℕ → ℝ |
      1 ≤ min 1 (max 0 (((coupledV n p U k : ℝ) - 1) / (n : ℝ))) ∨
      U k < 1 - (p : ℝ) +
        (p : ℝ) * min 1 (max 0 (((coupledV n p U k : ℝ) - 1) / (n : ℝ)))} :=
    (measurableSet_le measurable_const hm1).union
      (measurableSet_lt (measurable_pi_apply k)
        (measurable_const.add (measurable_const.mul hm1)))
  exact Measurable.ite hset0 measurable_const
    (Measurable.ite hset1 measurable_const measurable_const)

/-- Coupled upper-bounding i.i.d. process $X^+_k(U) \in \{0, 2\}$ with law
`binaryOffspringMeasure (1 - p) 0 p`. -/
def coupledXPlus (p : unitInterval) (U : ℕ → ℝ) (k : ℕ) : ℕ :=
  coupledOffspringStep p 0 (U k)

theorem coupledXPlus_def (p : unitInterval) (U : ℕ → ℝ) (k : ℕ) :
    coupledXPlus p U k = coupledOffspringStep p 0 (U k) := rfl

theorem coupledXPlus_eq_zero_or_two (p : unitInterval) (U : ℕ → ℝ) (k : ℕ) :
    coupledXPlus p U k = 0 ∨ coupledXPlus p U k = 2 := by
  rw [coupledXPlus_def, coupledOffspringStep_def]
  have hm : min 1 (max 0 (0 : ℝ)) = 0 := by norm_num
  have hnot1 : ¬ (1 ≤ (0 : ℝ)) := by norm_num
  by_cases h0 : U k < 1 - (p : ℝ)
  · simp [h0]
  · simp only [hm, mul_zero, add_zero, h0, ↓reduceIte, hnot1, false_or]
    simp

/-- Threshold offspring process `coupledThreshX p r U k = coupledOffspringStep p r (U k)` for
arbitrary constant threshold `r ∈ [0, 1]`. -/
def coupledThreshX (p : unitInterval) (r : ℝ) (U : ℕ → ℝ) (k : ℕ) : ℕ :=
  coupledOffspringStep p r (U k)

theorem coupledThreshX_def (p : unitInterval) (r : ℝ) (U : ℕ → ℝ) (k : ℕ) :
    coupledThreshX p r U k = coupledOffspringStep p r (U k) := rfl

@[fun_prop]
theorem measurable_coupledThreshX (p : unitInterval) (r : ℝ) (k : ℕ) :
    Measurable (coupledThreshX p r · k) :=
  (measurable_coupledOffspringStep p r).comp (measurable_pi_apply k)

@[fun_prop]
theorem measurable_coupledThreshSeq (p : unitInterval) (r : ℝ) :
    Measurable (fun (U : ℕ → ℝ) (k : ℕ) ↦ coupledThreshX p r U k) :=
  measurable_pi_iff.mpr fun k ↦ measurable_coupledThreshX p r k

/-- Exact joint law of `fun U k ↦ coupledThreshX p r U k` under `unitSeqMeasure`. -/
theorem hasLaw_coupledThreshSeq (p : unitInterval) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    HasLaw (fun (U : ℕ → ℝ) (k : ℕ) ↦ coupledThreshX p r U k)
      (Measure.infinitePi fun _ : ℕ ↦
        binaryOffspringMeasure (1 - (p : ℝ)) ((p : ℝ) * r) ((p : ℝ) * (1 - r)))
      unitSeqMeasure := by
  have _ := isProbabilityMeasure_binaryOffspringMeasure (sub_nonneg.mpr p.2.2)
    (mul_nonneg p.2.1 hr0) (mul_nonneg p.2.1 (sub_nonneg.mpr hr1)) (by ring)
  refine ⟨(measurable_coupledThreshSeq p r).aemeasurable, ?_⟩
  rw [unitSeqMeasure_def]
  have hpi := Measure.infinitePi_map_pi (fun _ : ℕ ↦ unitIntervalLebesgue)
    (fun _ : ℕ ↦ measurable_coupledOffspringStep p r)
  change (Measure.infinitePi fun _ : ℕ ↦ unitIntervalLebesgue).map
      (fun U k ↦ coupledOffspringStep p r (U k)) = _
  rw [hpi]
  congr 1; funext k
  exact map_coupledOffspringStep_unitIntervalLebesgue p hr0 hr1

/-- Pathwise monotonicity `coupledX n p U k ≤ coupledXPlus p U k` at every step `k`. -/
theorem coupledX_le_coupledXPlus (p : unitInterval) (n : ℕ) (U : ℕ → ℝ) (k : ℕ) :
    coupledX n p U k ≤ coupledXPlus p U k := by
  refine coupledOffspringStep_antitone_threshold ?_
  have h1 : 1 ≤ coupledV n p U k := coupledV_pos n p U k
  have hcast : (1 : ℝ) ≤ (coupledV n p U k : ℝ) := by exact_mod_cast h1
  exact div_nonneg (sub_nonneg.mpr hcast) (Nat.cast_nonneg n)

/-- Pathwise monotonicity `coupledThreshX p r U k ≤ coupledX n p U k` whenever
`((coupledV n p U k : ℝ) - 1) / n ≤ r`. -/
theorem coupledThreshX_le_coupledX_of_le {n : ℕ} (p : unitInterval) {r : ℝ} (U : ℕ → ℝ) (k : ℕ)
    (h : ((coupledV n p U k : ℝ) - 1) / (n : ℝ) ≤ r) :
    coupledThreshX p r U k ≤ coupledX n p U k :=
  coupledOffspringStep_antitone_threshold h

/-- Sufficient index condition for `coupledThreshX p (R / n) U j ≤ coupledX n p U j`:
since `coupledV n p U j - 1 ≤ j`, whenever `(j : ℝ) ≤ R` and `1 ≤ n` we have domination. -/
theorem coupledThreshX_le_coupledX_of_nat_le {n : ℕ} (p : unitInterval) {R : ℝ}
    (U : ℕ → ℝ) {j : ℕ} (hj : (j : ℝ) ≤ R) :
    coupledThreshX p (R / (n : ℝ)) U j ≤ coupledX n p U j := by
  refine coupledThreshX_le_coupledX_of_le p U j ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have hle : (coupledV n p U j : ℝ) - 1 ≤ (j : ℝ) := by
    have := coupledV_le_succ n p U j
    have := coupledV_pos n p U j
    have hj_nat : coupledV n p U j - 1 ≤ j := by omega
    have hj_cast : ((coupledV n p U j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_nat
    rwa [Nat.cast_sub (coupledV_pos n p U j), Nat.cast_one] at hj_cast
  exact hle.trans hj

private noncomputable def patchPrefixU (k : ℕ) (η : ↥(Set.Iio k) → ℝ) : ℕ → ℝ :=
  fun j ↦ if h : j < k then η ⟨j, h⟩ else 0

private lemma measurable_patchPrefixU (k : ℕ) : Measurable (patchPrefixU k) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : j < k <;> simp only [patchPrefixU, hj, ↓reduceDIte]
  · exact measurable_pi_apply (⟨j, hj⟩ : Set.Iio k)
  · exact measurable_const

private lemma indepFun_domRestrict_eval_unitSeqMeasure (k : ℕ) :
    IndepFun (fun U : ℕ → ℝ ↦ (Set.Iio k).domRestrict U) (fun U ↦ U k) unitSeqMeasure := by
  rw [unitSeqMeasure_def, show (fun U : ℕ → ℝ ↦ U k) =
      (fun ζ : ↥({k} : Set ℕ) → ℝ ↦ ζ ⟨k, Set.mem_singleton k⟩) ∘
        (fun U ↦ ({k} : Set ℕ).domRestrict U) from rfl]
  exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ unitIntervalLebesgue)
      (Set.disjoint_singleton_right.mpr (Set.mem_Iio.not.mpr (lt_irrefl k)))).comp
    measurable_id (measurable_pi_apply _)

/-- Factorization of finite cylinder probabilities for `fun U k ↦ coupledX n p U k` under
`unitSeqMeasure`, matching `Measure.map (auxOffspring v₀) (frogAuxMeasure ⊤ p)`. -/
theorem map_coupledX_eq_map_auxOffspring {n : ℕ} (hn : 1 ≤ n) (v₀ : Fin (n + 1))
    (p : unitInterval) :
    unitSeqMeasure.map (fun (U : ℕ → ℝ) (k : ℕ) ↦ coupledX n p U k) =
      (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).map (fun ξ k ↦ auxOffspring v₀ ξ k) := by
  let μcpl : Measure (ℕ → ℕ) :=
    unitSeqMeasure.map (fun (U : ℕ → ℝ) (k : ℕ) ↦ coupledX n p U k)
  let μaux : Measure (ℕ → ℕ) :=
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).map (fun ξ k ↦ auxOffspring v₀ ξ k)
  have hm_cpl : Measurable (fun (U : ℕ → ℝ) (k : ℕ) ↦ coupledX n p U k) :=
    measurable_pi_iff.mpr fun k ↦ measurable_coupledX n p k
  have hm_aux : Measurable (fun (ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) (k : ℕ) ↦
      auxOffspring v₀ ξ k) :=
    measurable_pi_iff.mpr fun k ↦ measurable_auxOffspring v₀ k
  have hprefix : ∀ (k : ℕ) (xs : Fin k → ℕ),
      μcpl {η : ℕ → ℕ | ∀ j : Fin k, η j.1 = xs j} =
        μaux {η : ℕ → ℕ | ∀ j : Fin k, η j.1 = xs j} := by
    suffices hreal : ∀ (k : ℕ) (xs : Fin k → ℕ),
        μcpl.real {η : ℕ → ℕ | ∀ j : Fin k, η j.1 = xs j} =
          μaux.real {η : ℕ → ℕ | ∀ j : Fin k, η j.1 = xs j} by
      intro k xs
      rw [← ENNReal.ofReal_toReal (measure_ne_top μcpl _),
        ← ENNReal.ofReal_toReal (measure_ne_top μaux _), ← measureReal_def, ← measureReal_def,
        hreal k xs]
    intro k
    induction k with
    | zero =>
      intro xs
      have huniv : {η : ℕ → ℕ | ∀ j : Fin 0, η j.1 = xs j} = Set.univ := by ext η; simp
      rw [huniv]; simp [μcpl, μaux]
    | succ k ih =>
      intro xs
      let xs' : Fin k → ℕ := fun j ↦ xs j.castSucc
      let v : ℕ := 1 + ∑ j : Fin k, if xs' j = 2 then 1 else 0
      have hv1 : 1 ≤ v := Nat.le_add_right _ _
      let Acpl : Set (ℕ → ℝ) := {U | ∀ j : Fin k, coupledX n p U j.1 = xs' j}
      let Bcpl : Set (ℕ → ℝ) :=
        {U | (∀ j : Fin k, coupledX n p U j.1 = xs' j) ∧ coupledX n p U k = xs (Fin.last k)}
      let Aaux : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
        {ξ | ∀ j : Fin k, auxOffspring v₀ ξ j.1 = xs' j}
      let Baux : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
        {ξ | (∀ j : Fin k, auxOffspring v₀ ξ j.1 = xs' j) ∧
          auxOffspring v₀ ξ k = xs (Fin.last k)}
      have hAcpl_set : Acpl = ⋂ j : Fin k, {U : ℕ → ℝ | coupledX n p U j.1 = xs' j} := by
        ext U; simp [Acpl]
      have hAcpl_meas : MeasurableSet Acpl := by
        rw [hAcpl_set]
        exact MeasurableSet.iInter fun j ↦
          measurableSet_eq_fun (measurable_coupledX n p j.1) measurable_const
      have hAaux_set : Aaux =
          ⋂ j : Fin k, {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            auxOffspring v₀ ξ j.1 = xs' j} := by
        ext ξ; simp [Aaux]
      have hAaux_meas : MeasurableSet Aaux := by
        rw [hAaux_set]
        exact MeasurableSet.iInter fun j ↦
          measurableSet_eq_fun (measurable_auxOffspring v₀ j.1) measurable_const
      have hAcpl_loc : ∀ U₁ U₂ : ℕ → ℝ, (∀ j < k, U₁ j = U₂ j) →
          (U₁ ∈ Acpl ↔ U₂ ∈ Acpl) := fun U₁ U₂ h ↦ by
        simp only [Acpl, Set.mem_ofPred_eq]
        exact forall_congr' fun j ↦ by
          rw [coupledX_congr_of_le fun i hi ↦ h i (lt_of_le_of_lt hi j.2)]
      have hAaux_loc : ∀ ξ₁ ξ₂ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)),
          (∀ j < k, ξ₁ j = ξ₂ j) → (ξ₁ ∈ Aaux ↔ ξ₂ ∈ Aaux) := fun ξ₁ ξ₂ h ↦ by
        simp only [Aaux, Set.mem_ofPred_eq]
        exact forall_congr' fun j ↦ by
          rw [auxOffspring_congr_of_le fun i hi ↦ h i (lt_of_le_of_lt hi j.2)]
      have hV_cpl : ∀ U ∈ Acpl, coupledV n p U k = v := fun U hU ↦ by
        rw [coupledV_apply]
        dsimp only [v]
        rw [← Fin.sum_univ_eq_sum_range (f := fun j : ℕ ↦ if coupledX n p U j = 2 then 1 else 0)]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hU j]
      have hV_aux : ∀ ξ ∈ Aaux, auxPotVisited v₀ ξ k = v := fun ξ hξ ↦ by
        rw [auxPotVisited_apply]
        dsimp only [v]
        rw [← Fin.sum_univ_eq_sum_range (f := fun j : ℕ ↦ if auxOffspring v₀ ξ j = 2 then 1 else 0)]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hξ j]
      let x : ℕ := xs (Fin.last k)
      have hBaux_eq : Baux = Aaux ∩ {ξ | auxOffspring v₀ ξ k = x} := rfl
      have hAaux_V : Aaux = Aaux ∩ {ξ | auxPotVisited v₀ ξ k = v} := by
        ext ξ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨h, hV_aux ξ h⟩, fun h ↦ h.1⟩
      have hcpl_step :
          unitSeqMeasure.real Bcpl =
            (if x = 0 then 1 - (p : ℝ)
             else if x = 1 then (p : ℝ) * ((v : ℝ) - 1) / n
             else if x = 2 then (p : ℝ) * ((n : ℝ) - v + 1) / n
             else 0) * unitSeqMeasure.real Acpl := by
        by_cases hvn : v ≤ n + 1
        · have hr0 : 0 ≤ ((v : ℝ) - 1) / n := by
            have : (1 : ℝ) ≤ v := by exact_mod_cast hv1
            exact div_nonneg (sub_nonneg.mpr this) (Nat.cast_nonneg n)
          have hr1 : ((v : ℝ) - 1) / n ≤ 1 := by
            have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
            have hvle : (v : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hvn
            rw [div_le_one hn0]; linarith
          have hinter : Bcpl =
              Acpl ∩ {U : ℕ → ℝ | coupledOffspringStep p (((v : ℝ) - 1) / n) (U k) = x} := by
            ext U; simp only [Bcpl, Acpl, Set.mem_inter_iff, Set.mem_ofPred_eq, x]
            exact and_congr_right fun h ↦ by rw [coupledX, hV_cpl U h]
          let S₁ : Set (↥(Set.Iio k) → ℝ) := patchPrefixU k ⁻¹' Acpl
          have hpre₁ : Acpl = (fun U : ℕ → ℝ ↦ (Set.Iio k).domRestrict U) ⁻¹' S₁ := by
            ext U
            exact (hAcpl_loc _ U fun j hj ↦ by simp [patchPrefixU, hj, Set.domRestrict_apply]).symm
          have hS₁_meas : MeasurableSet S₁ := (measurable_patchPrefixU k) hAcpl_meas
          let S₂ : Set ℝ := coupledOffspringStep p (((v : ℝ) - 1) / n) ⁻¹' {x}
          have hS₂_meas : MeasurableSet S₂ :=
            (measurable_coupledOffspringStep p _) (measurableSet_singleton x)
          have hpre₂ : {U : ℕ → ℝ | coupledOffspringStep p (((v : ℝ) - 1) / n) (U k) = x} =
              (fun U : ℕ → ℝ ↦ U k) ⁻¹' S₂ := rfl
          have hind := indepFun_domRestrict_eval_unitSeqMeasure k
          have hmul : unitSeqMeasure.real Bcpl =
              unitSeqMeasure.real Acpl *
                (unitSeqMeasure.map (fun U : ℕ → ℝ ↦ U k)).real S₂ := by
            rw [hinter, hpre₁, hpre₂, measureReal_def,
              hind.measure_inter_preimage_eq_mul S₁ S₂ hS₁_meas hS₂_meas,
              ENNReal.toReal_mul, ← hpre₁, ← measureReal_def,
              show (unitSeqMeasure ((fun U : ℕ → ℝ ↦ U k) ⁻¹' S₂)).toReal =
                  (unitSeqMeasure.map (fun U : ℕ → ℝ ↦ U k)).real S₂ from by
                rw [measureReal_def, Measure.map_apply (measurable_pi_apply k) hS₂_meas]]
          have hlawU : unitSeqMeasure.map (fun U : ℕ → ℝ ↦ U k) = unitIntervalLebesgue := by
            rw [unitSeqMeasure_def, (measurePreserving_eval_infinitePi _ k).map_eq]
          rw [hmul, hlawU, mul_comm]
          congr 1
          rw [show unitIntervalLebesgue.real S₂ =
              (unitIntervalLebesgue.map (coupledOffspringStep p (((v : ℝ) - 1) / n))).real {x} from
            by rw [measureReal_def, measureReal_def,
              Measure.map_apply (measurable_coupledOffspringStep p _) (measurableSet_singleton x)],
            map_coupledOffspringStep_unitIntervalLebesgue p hr0 hr1, Measure.real,
            binaryOffspringMeasure_apply]
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          by_cases hx0 : x = 0
          · simp [hx0, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]
          · by_cases hx1 : x = 1
            · have hpv0 : 0 ≤ (p : ℝ) * (((v : ℝ) - 1) / n) := mul_nonneg p.2.1 hr0
              simp [hx1, ENNReal.toReal_ofReal hpv0, mul_div_assoc]
            · by_cases hx2 : x = 2
              · have hpv2 : 0 ≤ (p : ℝ) * ((n : ℝ) - v + 1) / n := by
                  have hnn : (v : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hvn
                  exact div_nonneg (mul_nonneg p.2.1 (by linarith)) hn0.le
                have heq : (p : ℝ) * (1 - ((v : ℝ) - 1) / n) =
                    (p : ℝ) * ((n : ℝ) - v + 1) / n := by
                  field_simp [hn0.ne']; ring
                simp [hx2, heq, hpv2]
              · simp [hx0, hx1, hx2, Ne.symm hx0, Ne.symm hx1, Ne.symm hx2]
        · have hAcpl_empty : Acpl = ∅ := by
            ext U; simp only [Set.mem_empty_iff_false, iff_false]
            intro hU
            have hle := coupledV_le_card hn p U k
            rw [hV_cpl U hU] at hle
            omega
          have hBcpl_empty : Bcpl = ∅ := Set.eq_empty_of_subset_empty
            (fun U hU ↦ hAcpl_empty ▸ hU.1)
          simp [hAcpl_empty, hBcpl_empty]
      have haux_step :
          (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real Baux =
            (if x = 0 then 1 - (p : ℝ)
             else if x = 1 then (p : ℝ) * ((v : ℝ) - 1) / n
             else if x = 2 then (p : ℝ) * ((n : ℝ) - v + 1) / n
             else 0) *
              (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real Aaux := by
        rw [hBaux_eq]
        nth_rw 1 [hAaux_V]
        rw [measureReal_prefix_inter_auxPotVisited_auxOffspring_eq hn v₀ p k v x hAaux_meas
          hAaux_loc, ← hAaux_V]
      have hpre_cpl : (fun (U : ℕ → ℝ) (j : ℕ) ↦ coupledX n p U j) ⁻¹'
          {η : ℕ → ℕ | ∀ j : Fin (k + 1), η j.1 = xs j} = Bcpl := by
        ext U; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bcpl]
        exact ⟨fun h ↦ ⟨fun j ↦ h j.castSucc, h (Fin.last k)⟩, fun ⟨h1, h2⟩ j ↦ by
          refine Fin.lastCases h2 (fun j' ↦ h1 j') j⟩
      have hpre_aux : (fun ξ j ↦ auxOffspring v₀ ξ j) ⁻¹'
          {η : ℕ → ℕ | ∀ j : Fin (k + 1), η j.1 = xs j} = Baux := by
        ext ξ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Baux]
        exact ⟨fun h ↦ ⟨fun j ↦ h j.castSucc, h (Fin.last k)⟩, fun ⟨h1, h2⟩ j ↦ by
          refine Fin.lastCases h2 (fun j' ↦ h1 j') j⟩
      have hpre_Acpl : (fun (U : ℕ → ℝ) (j : ℕ) ↦ coupledX n p U j) ⁻¹'
          {η : ℕ → ℕ | ∀ j : Fin k, η j.1 = xs' j} = Acpl := rfl
      have hpre_Aaux : (fun ξ j ↦ auxOffspring v₀ ξ j) ⁻¹'
          {η : ℕ → ℕ | ∀ j : Fin k, η j.1 = xs' j} = Aaux := rfl
      have hmeas_cyl : MeasurableSet {η : ℕ → ℕ | ∀ j : Fin (k + 1), η j.1 = xs j} := by
        rw [show {η : ℕ → ℕ | ∀ j : Fin (k + 1), η j.1 = xs j} =
            ⋂ j : Fin (k + 1), {η : ℕ → ℕ | η j.1 = xs j} by ext η; simp]
        exact MeasurableSet.iInter fun j ↦
          measurableSet_eq_fun (measurable_pi_apply j.1) measurable_const
      have hmeas_cyl' : MeasurableSet {η : ℕ → ℕ | ∀ j : Fin k, η j.1 = xs' j} := by
        rw [show {η : ℕ → ℕ | ∀ j : Fin k, η j.1 = xs' j} =
            ⋂ j : Fin k, {η : ℕ → ℕ | η j.1 = xs' j} by ext η; simp]
        exact MeasurableSet.iInter fun j ↦
          measurableSet_eq_fun (measurable_pi_apply j.1) measurable_const
      have hih := ih xs'
      simp only [μcpl, μaux, measureReal_def, Measure.map_apply hm_cpl hmeas_cyl',
        Measure.map_apply hm_aux hmeas_cyl', hpre_Acpl, hpre_Aaux] at hih
      rw [measureReal_def, Measure.map_apply hm_cpl hmeas_cyl, hpre_cpl,
        measureReal_def, Measure.map_apply hm_aux hmeas_cyl, hpre_aux,
        ← measureReal_def, ← measureReal_def, hcpl_step, haux_step]
      simp only [measureReal_def] at hih ⊢
      rw [hih]
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℕ ↦ ℕ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (fun A hA ↦ ?_) (by simp)
  rw [mem_measurableCylinders] at hA
  obtain ⟨s, S, _, rfl⟩ := hA
  let k : ℕ := if hs : s.Nonempty then s.sup id + 1 else 0
  have hlt_k : ∀ i ∈ s, i < k := fun i hi ↦ by
    have hne : s.Nonempty := ⟨i, hi⟩
    simp only [k, hne, ↓reduceDIte]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let I : Type := {xs : Fin k → ℕ // (fun i : s ↦ xs ⟨i.1, hlt_k i.1 i.2⟩) ∈ S}
  have hpre : cylinder s S =
      ⋃ xs : I, {η : ℕ → ℕ | ∀ j : Fin k, η j.1 = xs.1 j} := by
    ext η
    simp only [cylinder, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, I]
    constructor
    · intro hη
      exact ⟨⟨fun j ↦ η j.1, hη⟩, fun j ↦ rfl⟩
    · rintro ⟨⟨xs, hxs⟩, hη⟩
      have heq : s.restrict η = fun i : s ↦ xs ⟨i.1, hlt_k i.1 i.2⟩ := by
        funext i; exact hη ⟨i.1, hlt_k i.1 i.2⟩
      rwa [heq]
  have hdisj : Pairwise (Function.onFun Disjoint fun xs : I ↦
      {η : ℕ → ℕ | ∀ j : Fin k, η j.1 = xs.1 j}) := by
    intro xs₁ xs₂ hne
    refine Set.disjoint_left.mpr fun η h₁ h₂ ↦ hne ?_
    apply Subtype.ext
    funext j
    exact (h₁ j).symm.trans (h₂ j)
  have hmeas_elem : ∀ xs : I,
      MeasurableSet {η : ℕ → ℕ | ∀ j : Fin k, η j.1 = xs.1 j} := fun xs ↦ by
    rw [show {η : ℕ → ℕ | ∀ j : Fin k, η j.1 = xs.1 j} =
        ⋂ j : Fin k, {η : ℕ → ℕ | η j.1 = xs.1 j} by ext η; simp]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_eq_fun (measurable_pi_apply j.1) measurable_const
  rw [hpre, measure_iUnion hdisj hmeas_elem, measure_iUnion hdisj hmeas_elem]
  exact tsum_congr fun xs ↦ hprefix k xs.1

/-- Identical distribution of the coupled sequence `coupledX` under `unitSeqMeasure` and the
auxiliary offspring sequence `auxOffspring` under `frogAuxMeasure ⊤ p` on `K_{n+1}` (`1 ≤ n`). -/
theorem identDistrib_coupledX_auxOffspring {n : ℕ} (hn : 1 ≤ n) (v₀ : Fin (n + 1))
    (p : unitInterval) :
    IdentDistrib (fun (U : ℕ → ℝ) (k : ℕ) ↦ coupledX n p U k)
      (fun (ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) (k : ℕ) ↦ auxOffspring v₀ ξ k)
      unitSeqMeasure (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p) where
  aemeasurable_fst := (measurable_pi_iff.mpr fun k ↦ measurable_coupledX n p k).aemeasurable
  aemeasurable_snd := (measurable_pi_iff.mpr fun k ↦ measurable_auxOffspring v₀ k).aemeasurable
  map_eq := map_coupledX_eq_map_auxOffspring hn v₀ p

end MonotoneCoupling

end Papers.arxiv_2210_04968
