module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection with Leave-one-out Density Estimation", arXiv:2211.00223 (v2),
   https://arxiv.org/abs/2211.00223. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00223.QCDModel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lai's Asymptotic Lower Bound on Worst-Case Average Detection Delay

This module proves Lai's (1998) asymptotic lower bound on Lorden's Worst-Case Average Detection
Delay (WADD), cited in Section III-A (Eq. (15), `main.tex:321`) and the proof of
Theorem III.3 (`main.tex:684`) of Yuchen Liang and Venugopal V. Veeravalli,
*"Quickest Change Detection with Leave-one-out Density Estimation"* (`arXiv:2211.00223v2`),
unconditionally under standard Lean axioms from the change-of-measure identity and Lai's upper-tail
condition Eq. (12) (`main.tex:300`, `SatisfiesLaiUpper`).

## Main declarations

- `Papers.arxiv_2211_00223.measurable_of_isStoppingTime`
- `Papers.arxiv_2211_00223.lai_waddENNReal_lower_bound_step`
- `Papers.arxiv_2211_00223.lai_waddENNReal_lower_bound`
- `Papers.arxiv_2211_00223.lai_inf_waddENNReal_lower_bound`
- `Papers.arxiv_2211_00223.lai_wadd_lower_bound`

## Source correspondence

- Eq. (12) (`main.tex:300`), Eq. (15) (`main.tex:319–323`), and Theorem III.3
  (`main.tex:675–685`; citing Lai 1998, Theorem 1).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_00223

section LaiLowerBound

variable {Ω α : Type*}

/-- Every stopping time `τ : Ω → WithTop ℕ` with respect to a filtration `ℱ` on `(Ω, m0)` is
`m0`-measurable. -/
theorem measurable_of_isStoppingTime {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Measurable τ := by
  refine measurable_to_countable' fun x ↦ ?_
  cases x with
  | top =>
    have hpre : τ ⁻¹' {⊤} = (⋃ n : ℕ, {ω | τ ω ≤ (n : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq]
      cases h : τ ω with
      | top => simp
      | coe k =>
        simp only [WithTop.coe_ne_top, false_iff, not_not]
        exact ⟨k, le_rfl⟩
    rw [hpre]
    exact (MeasurableSet.iUnion fun n ↦ ℱ.le n _ (hτ.measurableSet_le n)).compl
  | coe n =>
    cases n with
    | zero =>
      have hpre : τ ⁻¹' {WithTop.some 0} = {ω | τ ω ≤ WithTop.some 0} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h bot_le⟩
      rw [hpre]
      exact ℱ.le 0 _ (hτ.measurableSet_le 0)
    | succ k =>
      have hpre : τ ⁻¹' {WithTop.some (k + 1)} =
          {ω | τ ω ≤ WithTop.some (k + 1)} \ {ω | τ ω ≤ WithTop.some k} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        cases h : τ ω with
        | top =>
          exact ⟨fun h1 ↦ absurd h1 WithTop.top_ne_coe,
            fun h1 ↦ absurd (WithTop.top_le_iff.mp h1.1) WithTop.coe_ne_top⟩
        | coe m =>
          simp only [WithTop.coe_eq_coe, WithTop.coe_le_coe]
          omega
      rw [hpre]
      exact (ℱ.le (k + 1) _ (hτ.measurableSet_le (k + 1))).diff (ℱ.le k _ (hτ.measurableSet_le k))

private lemma toENNReal_le_tsum_block_indicator {m : ℕ} (hm : 1 ≤ m) (t : WithTop ℕ) :
    ENat.toENNReal t ≤
      ∑' j : ℕ,
        {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator (fun _ ↦ (m : ℝ≥0∞)) t := by
  classical
  cases t with
  | top =>
    have hm_ne : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hconst :
        (fun j : ℕ ↦
          {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator (fun _ ↦ (m : ℝ≥0∞)) ⊤) =
        fun _ ↦ (m : ℝ≥0∞) := by
      ext j
      exact Set.indicator_of_mem (le_top : ((j * m + 1 : ℕ) : WithTop ℕ) ≤ ⊤) _
    rw [hconst, ENNReal.tsum_const_eq_top_of_ne_zero hm_ne]
    exact le_top
  | coe k =>
    cases k with
    | zero =>
      have h0 : ENat.toENNReal (WithTop.some 0) = 0 := ENat.toENNReal_eq_zero.mpr rfl
      rw [h0]
      exact bot_le
    | succ k' =>
      let r : ℕ := k' / m + 1
      have hsum_le :
          ∑ j ∈ Finset.range r,
            {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
              (fun _ ↦ (m : ℝ≥0∞)) ((k' + 1 : ℕ) : WithTop ℕ) ≤
          ∑' j : ℕ,
            {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
              (fun _ ↦ (m : ℝ≥0∞)) ((k' + 1 : ℕ) : WithTop ℕ) :=
        sum_le_tsum (Finset.range r)
      have hterm (j : ℕ) (hj : j ∈ Finset.range r) :
          {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
            (fun _ ↦ (m : ℝ≥0∞)) ((k' + 1 : ℕ) : WithTop ℕ) = (m : ℝ≥0∞) := by
        have hj_le : j ≤ k' / m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hmul : j * m ≤ k' := (Nat.mul_le_mul_right m hj_le).trans (Nat.div_mul_le_self k' m)
        have hmem : ((j * m + 1 : ℕ) : WithTop ℕ) ≤ ((k' + 1 : ℕ) : WithTop ℕ) :=
          WithTop.coe_le_coe.mpr (Nat.add_le_add_right hmul 1)
        exact Set.indicator_of_mem hmem _
      have hsum_eq :
          ∑ j ∈ Finset.range r,
            {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
              (fun _ ↦ (m : ℝ≥0∞)) ((k' + 1 : ℕ) : WithTop ℕ) =
            ((r * m : ℕ) : ℝ≥0∞) := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_mul]
      have hk_le : k' + 1 ≤ r * m := by
        have hdiv : k' < (k' / m) * m + m := Nat.lt_div_mul_add hm
        dsimp [r]
        linarith
      calc ENat.toENNReal ((k' + 1 : ℕ) : WithTop ℕ)
          = ((k' + 1 : ℕ) : ℝ≥0∞) := ENat.toENNReal_coe (k' + 1)
        _ ≤ ((r * m : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hk_le
        _ = ∑ j ∈ Finset.range r,
              {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
                (fun _ ↦ (m : ℝ≥0∞)) ((k' + 1 : ℕ) : WithTop ℕ) := hsum_eq.symm
        _ ≤ _ := hsum_le

/-- **Pigeonhole block lemma for Lai's lower bound**: if `τ` is a stopping time with
`preChangeARL P_inf τ ≥ α⁻¹`, then for any block length `m ≥ 1`, there exists a change-point
`ν ≥ 1` with `0 < P_inf {τ ≥ ν}` and
`P_inf {ν ≤ τ < ν + m} ≤ ENNReal.ofReal (2 * α * m) * P_inf {τ ≥ ν}`. -/
private lemma exists_good_block_of_arl_ge {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {P_inf : Measure Ω} [IsProbabilityMeasure P_inf] {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) {α_fa : ℝ} (hα : 0 < α_fa)
    (harl : ENNReal.ofReal α_fa⁻¹ ≤ preChangeARL P_inf τ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ ν : ℕ, 1 ≤ ν ∧
      0 < P_inf {ω | (ν : WithTop ℕ) ≤ τ ω} ∧
      P_inf {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + m : ℕ) : WithTop ℕ)} ≤
        ENNReal.ofReal (2 * α_fa * (m : ℝ)) * P_inf {ω | (ν : WithTop ℕ) ≤ τ ω} := by
  have hτ_meas : Measurable τ := measurable_of_isStoppingTime hτ
  let A : ℕ → Set Ω := fun j ↦ {ω | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω}
  let B : ℕ → Set Ω := fun j ↦
    {ω | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω < (((j + 1) * m + 1 : ℕ) : WithTop ℕ)}
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦ hτ_meas measurableSet_Ici
  have hB_meas : ∀ j, MeasurableSet (B j) := fun j ↦
    (hτ_meas measurableSet_Ici).inter (hτ_meas measurableSet_Iio)
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((j₁ + 1) * m + 1 : ℕ) ≤ j₂ * m + 1 := by nlinarith
      have h1' := h1.2
      have h2' := h2.1
      have h3 : (((j₁ + 1) * m + 1 : ℕ) : WithTop ℕ) ≤ ((j₂ * m + 1 : ℕ) : WithTop ℕ) :=
        WithTop.coe_le_coe.mpr hle
      exact not_lt_of_ge (h3.trans h2') h1'
    · have hle : ((j₂ + 1) * m + 1 : ℕ) ≤ j₁ * m + 1 := by nlinarith
      have h1' := h1.1
      have h2' := h2.2
      have h3 : (((j₂ + 1) * m + 1 : ℕ) : WithTop ℕ) ≤ ((j₁ * m + 1 : ℕ) : WithTop ℕ) :=
        WithTop.coe_le_coe.mpr hle
      exact not_lt_of_ge (h3.trans h1') h2'
  have htsum_B : ∑' j : ℕ, P_inf (B j) ≤ 1 := by
    rw [← measure_iUnion hB_disj hB_meas]
    exact (measure_mono (Set.subset_univ _)).trans (by simp)
  have harl_le : preChangeARL P_inf τ ≤ (m : ℝ≥0∞) * ∑' j : ℕ, P_inf (A j) := by
    rw [preChangeARL_def, ← ENNReal.tsum_mul_left]
    have hterm (j : ℕ) :
        (m : ℝ≥0∞) * P_inf (A j) =
          ∫⁻ ω,
            {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
              (fun _ ↦ (m : ℝ≥0∞)) (τ ω) ∂P_inf := by
      have hcomp :
          (fun ω ↦ {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
            (fun _ ↦ (m : ℝ≥0∞)) (τ ω)) =
          (A j).indicator (fun _ ↦ (m : ℝ≥0∞)) := by
        ext ω
        by_cases h : ((j * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω
        · have h1 : τ ω ∈ {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s} := h
          have h2 : ω ∈ A j := h
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : τ ω ∉ {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s} := h
          have h2 : ω ∉ A j := h
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hcomp, lintegral_indicator (hA_meas j), lintegral_const, Measure.restrict_apply_univ]
    simp_rw [hterm]
    have hlint_eq :
        ∫⁻ ω, (∑' j : ℕ, {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
          (fun _ ↦ (m : ℝ≥0∞)) (τ ω)) ∂P_inf =
        ∑' j : ℕ, ∫⁻ ω, {s : WithTop ℕ | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
          (fun _ ↦ (m : ℝ≥0∞)) (τ ω) ∂P_inf :=
      lintegral_tsum fun j ↦
        ((measurable_const.indicator measurableSet_Ici).comp hτ_meas).aemeasurable
    rw [← hlint_eq]
    exact lintegral_mono fun ω ↦ toENNReal_le_tsum_block_indicator hm (τ ω)
  by_contra hnone
  push Not at hnone
  have hle_all (j : ℕ) : ENNReal.ofReal (2 * α_fa * (m : ℝ)) * P_inf (A j) ≤ P_inf (B j) := by
    by_cases h0 : P_inf (A j) = 0
    · simp [h0]
    · have hpos : 0 < P_inf (A j) := pos_iff_ne_zero.mpr h0
      have hgt := hnone (j * m + 1) (Nat.le_add_left 1 (j * m)) hpos
      have heq : (j * m + 1) + m = (j + 1) * m + 1 := by ring
      rw [heq] at hgt
      exact hgt.le
  have htwo_le_one : (2 : ℝ≥0∞) ≤ 1 := by
    have hmul_eq : ENNReal.ofReal (2 * α_fa * (m : ℝ)) =
        ENNReal.ofReal (2 * α_fa) * (m : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    calc (2 : ℝ≥0∞)
        = ENNReal.ofReal (2 * α_fa * α_fa⁻¹) := by
          rw [mul_assoc, mul_inv_cancel₀ hα.ne', mul_one, ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (2 * α_fa) * ENNReal.ofReal α_fa⁻¹ :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (2 * α_fa) * ((m : ℝ≥0∞) * ∑' j : ℕ, P_inf (A j)) := by
          gcongr
          exact harl.trans harl_le
      _ = ENNReal.ofReal (2 * α_fa * (m : ℝ)) * ∑' j : ℕ, P_inf (A j) := by
          rw [hmul_eq, mul_assoc]
      _ = ∑' j : ℕ, ENNReal.ofReal (2 * α_fa * (m : ℝ)) * P_inf (A j) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' j : ℕ, P_inf (B j) := tsum_le_tsum hle_all
      _ ≤ 1 := htsum_B
  exact absurd htwo_le_one (by norm_num)

/-- **One-step change-of-measure lower bound for Lai (1998) Theorem 1**:
for a stopping time `τ` adapted to `obsFiltration X hX`, change-point `ν ≥ 1`, block length
`m ≥ 1`, and `η > 0`, if `0 < P_inf {τ ≥ ν}` and
`P_inf {ν ≤ τ < ν + m} ≤ ENNReal.ofReal (2 * α_fa * m) * P_inf {τ ≥ ν}`, then
`waddAt P (obsFiltration X hX) ν τ` is bounded below by
`ENNReal.ofReal (m * (1 - (P ν).real G - 2 * α_fa * m * exp ((1 + η) * m * I)))`, where `G` is the
upper-tail event from Eq. (12) (`main.tex:300`). -/
theorem lai_waddENNReal_lower_bound_step {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P_inf : Measure Ω} [IsProbabilityMeasure P_inf]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)]
    {μ : Measure α} {p₀ p₁ : α → ℝ}
    (hp₀ : IsDensityWithRespectTo μ p₀) (hp₁ : IsDensityWithRespectTo μ p₁)
    (hsupp : ∀ x, 0 < p₁ x → 0 < p₀ x)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hind_inf : iIndepFun X P_inf) (hind_P : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hinf_law : ∀ i, 1 ≤ i → P_inf.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    (hpre_law : ∀ ν, 1 ≤ ν → ∀ i, 1 ≤ i → i < ν →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    (hpost_law : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (obsFiltration X hX) τ)
    {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 ≤ m) {α_fa η I : ℝ}
    (hα : 0 < α_fa)
    (hA_pos : 0 < P_inf {ω | (ν : WithTop ℕ) ≤ τ ω})
    (hblock : P_inf {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + m : ℕ) : WithTop ℕ)} ≤
      ENNReal.ofReal (2 * α_fa * (m : ℝ)) * P_inf {ω | (ν : WithTop ℕ) ≤ τ ω}) :
    ENNReal.ofReal ((m : ℝ) *
      (1 - (P ν).real {ω | ∃ t ≤ m,
          (1 + η) * (m : ℝ) * I ≤ ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω} -
        2 * α_fa * (m : ℝ) * Real.exp ((1 + η) * (m : ℝ) * I))) ≤
      waddAt P (obsFiltration X hX) ν τ := by
  let ℱ := obsFiltration X hX
  by_cases htop : waddAt P ℱ ν τ = ⊤
  · rw [htop]; exact le_top
  have hguard : (∀ᵐ ω ∂(P ν), τ ω ≠ ⊤) ∧ Integrable (postChangeDelay ν τ) (P ν) := by
    by_contra hng
    exact htop (by simp [waddAt_def, hng])
  have hfin : ∀ᵐ ω ∂(P ν), τ ω ≠ ⊤ := hguard.1
  let A : Set Ω := {ω | (ν : WithTop ℕ) ≤ τ ω}
  let E : Set Ω := {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + m : ℕ) : WithTop ℕ)}
  let G : Set Ω := {ω | ∃ t ≤ m,
    (1 + η) * (m : ℝ) * I ≤ ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω}
  have hA_eq : A = {ω | τ ω ≤ WithTop.some (ν - 1)}ᶜ := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Set.mem_compl_iff]
    cases h : τ ω with
    | top => simp
    | coe k =>
      change WithTop.some ν ≤ WithTop.some k ↔ ¬ WithTop.some k ≤ WithTop.some (ν - 1)
      simp only [WithTop.coe_le_coe]
      omega
  have hA_meas : MeasurableSet[ℱ (ν - 1)] A := by
    rw [hA_eq]
    exact (hτ.measurableSet_le (ν - 1)).compl
  have hA_meas0 : MeasurableSet A := ℱ.le (ν - 1) A hA_meas
  have hτ_meas : Measurable τ := measurable_of_isStoppingTime hτ
  have hE_meas : MeasurableSet E := hA_meas0.inter (hτ_meas measurableSet_Iio)
  have hPν_A_eq : (P ν) A = P_inf A :=
    measure_eq_on_obsFiltration_preChange hX hind_inf (hind_P ν hν)
      (fun i hi ↦ by
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hi2 := (Finset.mem_Icc.mp hi).2
        rw [hpre_law ν hν i hi1 (by omega), hinf_law i hi1])
      hA_meas
  have hG_future : MeasurableSet[⨆ i ∈ {i : ℕ | ν ≤ i}, MeasurableSpace.comap (X i) inferInstance]
      G := by
    have hG_eq : G = ⋃ t ∈ Finset.range (m + 1),
        {ω | (1 + η) * (m : ℝ) * I ≤ ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω} := by
      ext ω
      simp only [G, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, by omega, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, by omega, h⟩⟩
    rw [hG_eq]
    refine Finset.measurableSet_biUnion (Finset.range (m + 1)) fun t _ ↦ ?_
    have hsum_meas : Measurable[⨆ i ∈ {i : ℕ | ν ≤ i}, MeasurableSpace.comap (X i) inferInstance]
        (fun ω ↦ ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω) := by
      refine Finset.measurable_sum (Finset.Icc ν (ν + t)) fun i hi ↦ ?_
      have hiν : ν ≤ i := (Finset.mem_Icc.mp hi).1
      have hXi : Measurable[⨆ j ∈ {j : ℕ | ν ≤ j}, MeasurableSpace.comap (X j) inferInstance]
          (X i) :=
        measurable_iff_comap_le.mpr
          (le_biSup (fun j ↦ MeasurableSpace.comap (X j) inferInstance) hiν)
      have hfun : trueLLR p₀ p₁ X i = fun ω ↦ Real.log (p₁ (X i ω) / p₀ (X i ω)) := by
        funext ω; exact trueLLR_def p₀ p₁ X i ω
      rw [hfun]
      exact Real.measurable_log.comp ((hp₁.measurable.comp hXi).div (hp₀.measurable.comp hXi))
    exact hsum_meas measurableSet_Ici
  have hPν_AG : (P ν) (A ∩ G) = (P ν) A * (P ν) G := by
    have hind := indep_obsFiltration_future hX (hind_P ν hν) ν
    rw [Set.inter_comm, (Indep_iff _ _ _).mp hind G A hG_future hA_meas, mul_comm]
  have hPν_EGc :
      (P ν) (E ∩ Gᶜ) ≤ ENNReal.ofReal (Real.exp ((1 + η) * (m : ℝ) * I)) * P_inf E := by
    let Et : ℕ → Set Ω := fun t ↦
      {ω | τ ω = WithTop.some (ν + t) ∧
        ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω < (1 + η) * (m : ℝ) * I}
    have hsub : E ∩ Gᶜ ⊆ ⋃ t ∈ Finset.range m, Et t := by
      intro ω ⟨hE, hGc⟩
      have hne_top : τ ω ≠ ⊤ := ne_top_of_lt hE.2
      lift τ ω to ℕ using hne_top with k hk
      have hνk : ν ≤ k := WithTop.coe_le_coe.mp (hk ▸ hE.1)
      have hk_lt : k < ν + m := WithTop.coe_lt_coe.mp (hk ▸ hE.2)
      rw [Set.mem_iUnion₂]
      refine ⟨k - ν, Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · rw [← hk, Nat.add_sub_cancel' hνk]
      · by_contra hge
        push Not at hge
        exact hGc ⟨k - ν, by omega, hge⟩
    have hEt_le (t : ℕ) (ht : t ∈ Finset.range m) :
        (P ν) (Et t) ≤
          ENNReal.ofReal (Real.exp ((1 + η) * (m : ℝ) * I)) *
            P_inf {ω | τ ω = WithTop.some (ν + t)} := by
      have hτ_eq_meas : MeasurableSet[ℱ (ν + t)] {ω | τ ω = WithTop.some (ν + t)} := by
        have heq : {ω | τ ω = WithTop.some (ν + t)} =
            {ω | τ ω ≤ WithTop.some (ν + t)} \
              {ω | τ ω ≤ WithTop.some (ν + t - 1)} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
          cases h : τ ω with
          | top =>
            exact ⟨fun h1 ↦ absurd h1 WithTop.top_ne_coe,
              fun h1 ↦ absurd (WithTop.top_le_iff.mp h1.1) WithTop.coe_ne_top⟩
          | coe k =>
            simp only [WithTop.coe_eq_coe, WithTop.coe_le_coe]
            omega
        rw [heq]
        exact (hτ.measurableSet_le (ν + t)).diff
          (ℱ.mono (by omega) _ (hτ.measurableSet_le (ν + t - 1)))
      have hsum_meas : Measurable[ℱ (ν + t)]
          (fun ω ↦ ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω) := by
        refine Finset.measurable_sum (Finset.Icc ν (ν + t)) fun i hi ↦ ?_
        have hi_mem : i ∈ Finset.Icc 1 (ν + t) :=
          Finset.mem_Icc.mpr ⟨hν.trans (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩
        have hXi := measurable_obsFiltration_of_mem_Icc X hX hi_mem
        have hfun : trueLLR p₀ p₁ X i = fun ω ↦ Real.log (p₁ (X i ω) / p₀ (X i ω)) := by
          funext ω; exact trueLLR_def p₀ p₁ X i ω
        rw [hfun]
        exact Real.measurable_log.comp ((hp₁.measurable.comp hXi).div (hp₀.measurable.comp hXi))
      have hEt_meas : MeasurableSet[ℱ (ν + t)] (Et t) :=
        hτ_eq_meas.inter (hsum_meas measurableSet_Iio)
      have hchange := measure_postChange_eq_setLIntegral_prod_ratio hp₀ hp₁ hsupp hX hind_inf
        (hind_P ν hν) hν
        (fun i hi ↦ hinf_law i (Finset.mem_Icc.mp hi).1)
        (fun i hi ↦ hpre_law ν hν i (Finset.mem_Icc.mp hi).1 (by
          have := (Finset.mem_Icc.mp hi).2; omega))
        (fun i hi ↦ hpost_law ν hν i (Finset.mem_Icc.mp hi).1)
        hEt_meas
      rw [hchange]
      have hpt : ∀ ω ∈ Et t,
          (∏ i ∈ Finset.Icc ν (ν + t), ENNReal.ofReal (p₁ (X i ω) / p₀ (X i ω))) ≤
            ENNReal.ofReal (Real.exp ((1 + η) * (m : ℝ) * I)) := by
        intro ω hω
        by_cases hall : ∀ i ∈ Finset.Icc ν (ν + t), 0 < p₁ (X i ω)
        · have hprod_eq :
              (∏ i ∈ Finset.Icc ν (ν + t), ENNReal.ofReal (p₁ (X i ω) / p₀ (X i ω))) =
                ENNReal.ofReal (Real.exp (∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω)) := by
            rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have h1 : 0 < p₁ (X i ω) := hall i hi
            have h0 : 0 < p₀ (X i ω) := hsupp _ h1
            rw [trueLLR_def, Real.exp_log (div_pos h1 h0)]
          rw [hprod_eq]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hω.2.le)
        · push Not at hall
          rcases hall with ⟨i, hi, hle0⟩
          have hp10 : p₁ (X i ω) = 0 := le_antisymm hle0 (hp₁.nonneg _)
          have hzero : ENNReal.ofReal (p₁ (X i ω) / p₀ (X i ω)) = 0 := by simp [hp10]
          rw [Finset.prod_eq_zero hi hzero]
          exact bot_le
      calc ∫⁻ ω in Et t,
              (∏ i ∈ Finset.Icc ν (ν + t), ENNReal.ofReal (p₁ (X i ω) / p₀ (X i ω))) ∂P_inf
          ≤ ∫⁻ _ in Et t, ENNReal.ofReal (Real.exp ((1 + η) * (m : ℝ) * I)) ∂P_inf :=
            setLIntegral_mono_ae' (ℱ.le (ν + t) _ hEt_meas) (ae_of_all _ hpt)
        _ = ENNReal.ofReal (Real.exp ((1 + η) * (m : ℝ) * I)) * P_inf (Et t) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (Real.exp ((1 + η) * (m : ℝ) * I)) *
              P_inf {ω | τ ω = WithTop.some (ν + t)} := by
            gcongr
            exact fun ω hω ↦ hω.1
    have hdisj_eq :
        Pairwise (Function.onFun Disjoint fun t : ℕ ↦ {ω | τ ω = WithTop.some (ν + t)}) := by
      intro t₁ t₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      rw [Set.mem_ofPred_eq] at h1 h2
      have heq : WithTop.some (ν + t₁) = WithTop.some (ν + t₂) := h1.symm.trans h2
      have hnat : ν + t₁ = ν + t₂ := WithTop.coe_eq_coe.mp heq
      exact hne (by omega)
    have hmeas_eq : ∀ t : ℕ, MeasurableSet {ω | τ ω = WithTop.some (ν + t)} := fun t ↦
      hτ_meas (measurableSet_singleton _)
    have hunion_eq :
        (⋃ t ∈ Finset.range m, {ω | τ ω = WithTop.some (ν + t)}) = E := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, E]
      constructor
      · rintro ⟨t, ht, h⟩
        rw [h]
        exact ⟨WithTop.coe_le_coe.mpr (Nat.le_add_right ν t),
          WithTop.coe_lt_coe.mpr (Nat.add_lt_add_left ht ν)⟩
      · rintro ⟨h1, h2⟩
        have hne_top : τ ω ≠ ⊤ := ne_top_of_lt h2
        lift τ ω to ℕ using hne_top with k hk
        have hk1 : ν ≤ k := WithTop.coe_le_coe.mp (hk ▸ h1)
        have hk2 : k < ν + m := WithTop.coe_lt_coe.mp (hk ▸ h2)
        refine ⟨k - ν, by omega, ?_⟩
        exact congr_arg WithTop.some (Nat.add_sub_cancel' hk1).symm
    calc (P ν) (E ∩ Gᶜ)
        ≤ (P ν) (⋃ t ∈ Finset.range m, Et t) := measure_mono hsub
      _ ≤ ∑ t ∈ Finset.range m, (P ν) (Et t) := measure_biUnion_finset_le _ _
      _ ≤ ∑ t ∈ Finset.range m,
            ENNReal.ofReal (Real.exp ((1 + η) * (m : ℝ) * I)) *
              P_inf {ω | τ ω = WithTop.some (ν + t)} :=
          Finset.sum_le_sum hEt_le
      _ = ENNReal.ofReal (Real.exp ((1 + η) * (m : ℝ) * I)) *
            ∑ t ∈ Finset.range m, P_inf {ω | τ ω = WithTop.some (ν + t)} :=
          (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal (Real.exp ((1 + η) * (m : ℝ) * I)) *
            P_inf (⋃ t ∈ Finset.range m, {ω | τ ω = WithTop.some (ν + t)}) := by
          rw [measure_biUnion_finset (fun i _ j _ hij ↦ hdisj_eq hij) (fun t _ ↦ hmeas_eq t)]
      _ = ENNReal.ofReal (Real.exp ((1 + η) * (m : ℝ) * I)) * P_inf E := by
          rw [hunion_eq]
  have hPν_E_le :
      (P ν) E ≤ (P ν) A * (P ν) G +
        ENNReal.ofReal (2 * α_fa * (m : ℝ) * Real.exp ((1 + η) * (m : ℝ) * I)) * (P ν) A := by
    have hE_split : E ⊆ (A ∩ G) ∪ (E ∩ Gᶜ) := by
      intro ω hω
      by_cases hg : ω ∈ G
      · exact Or.inl ⟨hω.1, hg⟩
      · exact Or.inr ⟨hω, hg⟩
    calc (P ν) E
        ≤ (P ν) ((A ∩ G) ∪ (E ∩ Gᶜ)) := measure_mono hE_split
      _ ≤ (P ν) (A ∩ G) + (P ν) (E ∩ Gᶜ) := measure_union_le _ _
      _ ≤ (P ν) A * (P ν) G +
            ENNReal.ofReal (Real.exp ((1 + η) * (m : ℝ) * I)) * P_inf E := by
          rw [hPν_AG]; gcongr
      _ ≤ (P ν) A * (P ν) G +
            ENNReal.ofReal (Real.exp ((1 + η) * (m : ℝ) * I)) *
              (ENNReal.ofReal (2 * α_fa * (m : ℝ)) * P_inf A) := by
          gcongr
      _ = (P ν) A * (P ν) G +
            ENNReal.ofReal (2 * α_fa * (m : ℝ) * Real.exp ((1 + η) * (m : ℝ) * I)) * (P ν) A := by
          rw [hPν_A_eq, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            mul_comm (Real.exp _)]
  have hPν_A_split :
      (P ν) A ≤ (P ν) E + (P ν) (A ∩ {ω | (m : ℝ) ≤ postChangeDelay ν τ ω}) := by
    have hsub : A \ E ⊆ A ∩ {ω | ((ν + m : ℕ) : WithTop ℕ) ≤ τ ω} := by
      intro ω ⟨hAω, hEω⟩
      refine ⟨hAω, ?_⟩
      by_contra hlt
      exact hEω ⟨hAω, not_le.mp hlt⟩
    have htail_le :
        (P ν) (A ∩ {ω | ((ν + m : ℕ) : WithTop ℕ) ≤ τ ω}) ≤
          (P ν) (A ∩ {ω | (m : ℝ) ≤ postChangeDelay ν τ ω}) := by
      have hae_sub : ∀ᵐ ω ∂(P ν),
          ω ∈ A ∩ {ω | ((ν + m : ℕ) : WithTop ℕ) ≤ τ ω} →
            ω ∈ A ∩ {ω | (m : ℝ) ≤ postChangeDelay ν τ ω} := by
        filter_upwards [hfin] with ω hω ⟨hAω, hge⟩
        refine ⟨hAω, ?_⟩
        lift τ ω to ℕ using hω with k hk
        have hk_ge : ν + m ≤ k := WithTop.coe_le_coe.mp (hk ▸ hge)
        rw [Set.mem_ofPred_eq, postChangeDelay_eq_nat_sub, ← hk]
        change (m : ℝ) ≤ ((k + 1 - ν : ℕ) : ℝ)
        exact_mod_cast (by omega : m ≤ k + 1 - ν)
      exact measure_mono_ae hae_sub
    calc (P ν) A
        ≤ (P ν) (E ∪ (A \ E)) := measure_mono (fun ω hω ↦ by
            by_cases h : ω ∈ E
            · exact Or.inl h
            · exact Or.inr ⟨hω, h⟩)
      _ ≤ (P ν) E + (P ν) (A \ E) := measure_union_le _ _
      _ ≤ (P ν) E + (P ν) (A ∩ {ω | ((ν + m : ℕ) : WithTop ℕ) ≤ τ ω}) := by
          gcongr
      _ ≤ (P ν) E + (P ν) (A ∩ {ω | (m : ℝ) ≤ postChangeDelay ν τ ω}) := by
          gcongr
  have hreal_tail :
      (1 - (P ν).real G - 2 * α_fa * (m : ℝ) * Real.exp ((1 + η) * (m : ℝ) * I)) *
          (P ν).real A ≤
        (P ν).real (A ∩ {ω | (m : ℝ) ≤ postChangeDelay ν τ ω}) := by
    have hE_real :
        (P ν).real E ≤ (P ν).real A * (P ν).real G +
          (2 * α_fa * (m : ℝ) * Real.exp ((1 + η) * (m : ℝ) * I)) * (P ν).real A := by
      have h1 := ENNReal.toReal_mono (by finiteness) hPν_E_le
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
      simpa only [Measure.real_def] using h1
    have hA_real :
        (P ν).real A ≤ (P ν).real E + (P ν).real (A ∩ {ω | (m : ℝ) ≤ postChangeDelay ν τ ω}) := by
      have h1 := ENNReal.toReal_mono (by finiteness) hPν_A_split
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
      simpa only [Measure.real_def] using h1
    linarith
  have hmarkov := ofReal_mul_measure_inter_postChangeDelay_ge_le_waddAt_mul P ℱ ν τ hA_meas
    (Nat.cast_nonneg m)
  have hA_ne_zero : (P ν) A ≠ 0 := by rw [hPν_A_eq]; exact hA_pos.ne'
  have hA_ne_top : (P ν) A ≠ ⊤ := measure_ne_top (P ν) A
  have hprod_le :
      ENNReal.ofReal ((m : ℝ) *
        (1 - (P ν).real G - 2 * α_fa * (m : ℝ) * Real.exp ((1 + η) * (m : ℝ) * I))) * (P ν) A ≤
        waddAt P ℱ ν τ * (P ν) A := by
    by_cases hneg : 1 - (P ν).real G - 2 * α_fa * (m : ℝ) * Real.exp ((1 + η) * (m : ℝ) * I) ≤ 0
    · have h0 : (m : ℝ) *
          (1 - (P ν).real G - 2 * α_fa * (m : ℝ) * Real.exp ((1 + η) * (m : ℝ) * I)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hneg
      rw [ENNReal.ofReal_eq_zero.mpr h0, zero_mul]
      exact bot_le
    · push Not at hneg
      have hA_eq_ofReal : (P ν) A = ENNReal.ofReal ((P ν).real A) := by
        rw [Measure.real_def, ENNReal.ofReal_toReal hA_ne_top]
      calc ENNReal.ofReal ((m : ℝ) *
              (1 - (P ν).real G - 2 * α_fa * (m : ℝ) * Real.exp ((1 + η) * (m : ℝ) * I))) *
              (P ν) A
          = ENNReal.ofReal (m : ℝ) *
              ENNReal.ofReal ((1 - (P ν).real G -
                2 * α_fa * (m : ℝ) * Real.exp ((1 + η) * (m : ℝ) * I)) * (P ν).real A) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_mul hneg.le, mul_assoc,
              hA_eq_ofReal]
        _ ≤ ENNReal.ofReal (m : ℝ) *
              ENNReal.ofReal ((P ν).real (A ∩ {ω | (m : ℝ) ≤ postChangeDelay ν τ ω})) := by
            gcongr
        _ = ENNReal.ofReal (m : ℝ) * (P ν) (A ∩ {ω | (m : ℝ) ≤ postChangeDelay ν τ ω}) := by
            rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ waddAt P ℱ ν τ * (P ν) A := hmarkov
  let L : ℝ≥0∞ := ENNReal.ofReal ((m : ℝ) *
    (1 - (P ν).real G - 2 * α_fa * (m : ℝ) * Real.exp ((1 + η) * (m : ℝ) * I)))
  calc L = L * ((P ν) A * ((P ν) A)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hA_ne_zero hA_ne_top, mul_one]
    _ = (L * (P ν) A) * ((P ν) A)⁻¹ := (mul_assoc _ _ _).symm
    _ ≤ (waddAt P ℱ ν τ * (P ν) A) * ((P ν) A)⁻¹ := by gcongr
    _ = waddAt P ℱ ν τ * ((P ν) A * ((P ν) A)⁻¹) := mul_assoc _ _ _
    _ = waddAt P ℱ ν τ := by rw [ENNReal.mul_inv_cancel hA_ne_zero hA_ne_top, mul_one]

private lemma tendsto_abs_log_nhdsGT_zero :
    Tendsto (fun α : ℝ ↦ |Real.log α|) (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- **Lai (1998) Theorem 1** (asymptotic WADD lower bound, Eq. (15) and Theorem III.3,
`main.tex:321` and `684` of `arXiv:2211.00223v2`), proved unconditionally under
standard Lean axioms: under the independent QCD model with known pre-change density `p₀`,
post-change density `p₁` absolutely continuous with respect to `p₀`, and Lai's upper-tail condition
Eq. (12) (`main.tex:300`) with rate `I > 0`, for every `ε > 0`, eventually as `α → 0^+`, EVERY
stopping time `τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α` satisfies
`ENNReal.ofReal ((1 - ε) * (|log α| / I)) ≤ waddENNReal P (obsFiltration X hX) τ`. -/
theorem lai_waddENNReal_lower_bound {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P_inf : Measure Ω} [IsProbabilityMeasure P_inf]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)]
    {μ : Measure α} {p₀ p₁ : α → ℝ}
    (hp₀ : IsDensityWithRespectTo μ p₀) (hp₁ : IsDensityWithRespectTo μ p₁)
    (hsupp : ∀ x, 0 < p₁ x → 0 < p₀ x)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hind_inf : iIndepFun X P_inf) (hind_P : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hinf_law : ∀ i, 1 ≤ i → P_inf.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    (hpre_law : ∀ ν, 1 ≤ ν → ∀ i, 1 ≤ i → i < ν →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    (hpost_law : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    {I : ℝ} (hI : 0 < I) (hlai_upper : SatisfiesLaiUpper P (trueLLR p₀ p₁ X) I) :
    ∀ ε > 0, ∀ᶠ α_fa in 𝓝[>] (0 : ℝ),
      ∀ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
        ENNReal.ofReal ((1 - ε) * (|Real.log α_fa| / I)) ≤
          waddENNReal P (obsFiltration X hX) τ := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · filter_upwards with α_fa τ _
    have hnonpos : (1 - ε) * (|Real.log α_fa| / I) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (abs_nonneg _) hI.le)
    rw [ENNReal.ofReal_eq_zero.mpr hnonpos]
    exact bot_le
  push Not at hε1
  rw [satisfiesLaiUpper_def] at hlai_upper
  let δ : ℝ := ε / 4
  let η : ℝ := ε / 8
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by dsimp [δ]; linarith
  have hη_pos : 0 < η := by positivity
  have h1mδ : 0 < 1 - δ := by linarith
  have hprod_lt : (1 + η) * (1 - δ) ≤ 1 - δ / 2 := by
    dsimp [δ, η]; nlinarith
  let m : ℝ → ℕ := fun α_fa ↦ ⌊(1 - δ) * |Real.log α_fa| / I⌋₊
  have hm_atTop : Tendsto m (𝓝[>] (0 : ℝ)) atTop := by
    have hreal : Tendsto (fun α_fa : ℝ ↦ (1 - δ) * |Real.log α_fa| / I) (𝓝[>] (0 : ℝ)) atTop :=
      (tendsto_abs_log_nhdsGT_zero.const_mul_atTop h1mδ).atTop_div_const hI
    exact tendsto_nat_floor_atTop.comp hreal
  have hupper_tendsto := (hlai_upper η hη_pos).comp hm_atTop
  have hupper_ev :
      ∀ᶠ α_fa in 𝓝[>] (0 : ℝ),
        (⨆ ν : {ν : ℕ // 1 ≤ ν},
          (P ν.1).real {ω | ∃ t ≤ m α_fa,
            (1 + η) * (m α_fa : ℝ) * I ≤
              ∑ i ∈ Finset.Icc ν.1 (ν.1 + t), trueLLR p₀ p₁ X i ω}) < δ := by
    have hmem : Set.Iio δ ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hδ_pos
    exact hupper_tendsto.eventually hmem
  have hexp_tendsto :
      Tendsto (fun α_fa : ℝ ↦
        2 * α_fa * ((1 - δ) * |Real.log α_fa| / I) * Real.exp ((1 - δ / 2) * |Real.log α_fa|))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim_y :
        Tendsto (fun y : ℝ ↦ (2 * (1 - δ) / I) * (y * Real.exp (-(δ / 2) * y))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ ↦ z * Real.exp (-z)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      have h2 := h1.comp (tendsto_id.const_mul_atTop (by positivity : 0 < δ / 2))
      have h3 : Tendsto (fun y : ℝ ↦ (2 * (1 - δ) / I / (δ / 2)) *
          ((δ / 2 * y) * Real.exp (-(δ / 2 * y)))) atTop (𝓝 0) := by
        simpa using h2.const_mul (2 * (1 - δ) / I / (δ / 2))
      refine h3.congr fun y ↦ ?_
      have hδ2 : (δ / 2) ≠ 0 := by positivity
      field_simp [hδ2]
    refine (hlim_y.comp tendsto_abs_log_nhdsGT_zero).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with α_fa hα
    have hlog_neg : Real.log α_fa < 0 := Real.log_neg hα.1 hα.2
    have hα_eq : α_fa = Real.exp (-|Real.log α_fa|) := by
      rw [abs_of_neg hlog_neg, neg_neg, Real.exp_log hα.1]
    have hexp_mul :
        Real.exp (-|Real.log α_fa|) * Real.exp ((1 - δ / 2) * |Real.log α_fa|) =
          Real.exp (-(δ / 2) * |Real.log α_fa|) := by
      rw [← Real.exp_add]
      congr 1; ring
    dsimp only [Function.comp_apply]
    calc 2 * (1 - δ) / I * (|Real.log α_fa| * Real.exp (-(δ / 2) * |Real.log α_fa|))
        = 2 * (1 - δ) / I * (|Real.log α_fa| *
            (Real.exp (-|Real.log α_fa|) * Real.exp ((1 - δ / 2) * |Real.log α_fa|))) := by
          rw [hexp_mul]
      _ = 2 * α_fa * ((1 - δ) * |Real.log α_fa| / I) *
            Real.exp ((1 - δ / 2) * |Real.log α_fa|) := by rw [← hα_eq]; ring
  have hexp_ev :
      ∀ᶠ α_fa in 𝓝[>] (0 : ℝ),
        2 * α_fa * ((1 - δ) * |Real.log α_fa| / I) * Real.exp ((1 - δ / 2) * |Real.log α_fa|) <
          δ :=
    hexp_tendsto.eventually (Iio_mem_nhds hδ_pos)
  have hlog_large : ∀ᶠ α_fa in 𝓝[>] (0 : ℝ), I / δ ≤ |Real.log α_fa| :=
    tendsto_abs_log_nhdsGT_zero.eventually (Ici_mem_atTop _)
  have hm_ge1 : ∀ᶠ α_fa in 𝓝[>] (0 : ℝ), 1 ≤ m α_fa :=
    hm_atTop.eventually (Ici_mem_atTop 1)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1), hupper_ev, hexp_ev,
    hlog_large, hm_ge1] with α_fa hα hup hexp hlogL hm1 τ hτ_mem
  rw [mem_falseAlarmClass_iff] at hτ_mem
  rcases hτ_mem with ⟨hτ_stop, harl⟩
  rcases exists_good_block_of_arl_ge hτ_stop hα.1 harl hm1 with ⟨ν, hν, hA_pos, hblock⟩
  have hstep := lai_waddENNReal_lower_bound_step hp₀ hp₁ hsupp hX hind_inf hind_P
    hinf_law hpre_law hpost_law hτ_stop hν hm1 hα.1 hA_pos hblock (η := η) (I := I)
  have hbdd_above : BddAbove (Set.range fun ν' : {ν' : ℕ // 1 ≤ ν'} ↦
      (P ν'.1).real {ω | ∃ t ≤ m α_fa,
        (1 + η) * (m α_fa : ℝ) * I ≤
          ∑ i ∈ Finset.Icc ν'.1 (ν'.1 + t), trueLLR p₀ p₁ X i ω}) :=
    ⟨1, by rintro _ ⟨ν', rfl⟩; exact measureReal_le_one⟩
  have hG_le :
      (P ν).real {ω | ∃ t ≤ m α_fa,
        (1 + η) * (m α_fa : ℝ) * I ≤
          ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω} ≤ δ :=
    (le_ciSup hbdd_above ⟨ν, hν⟩).trans hup.le
  have hm_le : (m α_fa : ℝ) ≤ (1 - δ) * |Real.log α_fa| / I :=
    Nat.floor_le (by positivity)
  have hm_ge : (1 - δ) * |Real.log α_fa| / I - 1 ≤ (m α_fa : ℝ) := by
    have := Nat.lt_floor_add_one ((1 - δ) * |Real.log α_fa| / I)
    linarith
  have hm_ge_2δ : (1 - 2 * δ) * (|Real.log α_fa| / I) ≤ (m α_fa : ℝ) := by
    have h1 : 1 ≤ δ * (|Real.log α_fa| / I) := by
      rw [← mul_div_assoc, one_le_div hI]
      have := (div_le_iff₀ hδ_pos).mp hlogL
      linarith
    have h2 : (1 - δ) * |Real.log α_fa| / I - 1 =
        (1 - δ) * (|Real.log α_fa| / I) - 1 := by ring
    nlinarith
  have hterm2_le :
      2 * α_fa * (m α_fa : ℝ) * Real.exp ((1 + η) * (m α_fa : ℝ) * I) ≤ δ := by
    have hexp_arg : (1 + η) * (m α_fa : ℝ) * I ≤ (1 - δ / 2) * |Real.log α_fa| := by
      have h1 : (m α_fa : ℝ) * I ≤ (1 - δ) * |Real.log α_fa| :=
        (le_div_iff₀ hI).mp hm_le
      calc (1 + η) * (m α_fa : ℝ) * I
          = (1 + η) * ((m α_fa : ℝ) * I) := by ring
        _ ≤ (1 + η) * ((1 - δ) * |Real.log α_fa|) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((1 + η) * (1 - δ)) * |Real.log α_fa| := by ring
        _ ≤ (1 - δ / 2) * |Real.log α_fa| :=
            mul_le_mul_of_nonneg_right hprod_lt (abs_nonneg _)
    have h2α_nn : 0 ≤ 2 * α_fa := by linarith [hα.1]
    have h1 : 2 * α_fa * (m α_fa : ℝ) * Real.exp ((1 + η) * (m α_fa : ℝ) * I) ≤
        2 * α_fa * ((1 - δ) * |Real.log α_fa| / I) * Real.exp ((1 - δ / 2) * |Real.log α_fa|) := by
      have hmul1 : 2 * α_fa * (m α_fa : ℝ) ≤ 2 * α_fa * ((1 - δ) * |Real.log α_fa| / I) :=
        mul_le_mul_of_nonneg_left hm_le h2α_nn
      exact mul_le_mul hmul1 (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le
        (mul_nonneg h2α_nn (div_nonneg (mul_nonneg h1mδ.le (abs_nonneg _)) hI.le))
    exact h1.trans hexp.le
  have hreal_bound :
      (1 - ε) * (|Real.log α_fa| / I) ≤
        (m α_fa : ℝ) *
          (1 - (P ν).real {ω | ∃ t ≤ m α_fa,
              (1 + η) * (m α_fa : ℝ) * I ≤
                ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω} -
            2 * α_fa * (m α_fa : ℝ) * Real.exp ((1 + η) * (m α_fa : ℝ) * I)) := by
    have hcoeff : 1 - 2 * δ ≤
        1 - (P ν).real {ω | ∃ t ≤ m α_fa,
            (1 + η) * (m α_fa : ℝ) * I ≤
              ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω} -
          2 * α_fa * (m α_fa : ℝ) * Real.exp ((1 + η) * (m α_fa : ℝ) * I) := by
      linarith
    have h1m2δ_nn : 0 ≤ 1 - 2 * δ := by dsimp [δ]; linarith
    have hprod_ge : 1 - ε ≤ (1 - 2 * δ) * (1 - 2 * δ) := by dsimp [δ]; nlinarith
    calc (1 - ε) * (|Real.log α_fa| / I)
        ≤ ((1 - 2 * δ) * (1 - 2 * δ)) * (|Real.log α_fa| / I) :=
          mul_le_mul_of_nonneg_right hprod_ge (div_nonneg (abs_nonneg _) hI.le)
      _ = ((1 - 2 * δ) * (|Real.log α_fa| / I)) * (1 - 2 * δ) := by ring
      _ ≤ (m α_fa : ℝ) * (1 - 2 * δ) := mul_le_mul_of_nonneg_right hm_ge_2δ h1m2δ_nn
      _ ≤ _ := mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
  calc ENNReal.ofReal ((1 - ε) * (|Real.log α_fa| / I))
      ≤ ENNReal.ofReal ((m α_fa : ℝ) *
          (1 - (P ν).real {ω | ∃ t ≤ m α_fa,
              (1 + η) * (m α_fa : ℝ) * I ≤
                ∑ i ∈ Finset.Icc ν (ν + t), trueLLR p₀ p₁ X i ω} -
            2 * α_fa * (m α_fa : ℝ) * Real.exp ((1 + η) * (m α_fa : ℝ) * I))) :=
        ENNReal.ofReal_le_ofReal hreal_bound
    _ ≤ waddAt P (obsFiltration X hX) ν τ := hstep
    _ ≤ waddENNReal P (obsFiltration X hX) τ := by
        rw [waddENNReal_def]
        exact le_iSup (fun ν' : {ν' : ℕ // 1 ≤ ν'} ↦ waddAt P (obsFiltration X hX) ν'.1 τ)
          ⟨ν, hν⟩

/-- **Infimum form of Lai (1998) Theorem 1**: for every `ε > 0`, eventually as `α → 0^+`,
`ENNReal.ofReal ((1 - ε) * (|log α| / I)) ≤ ⨅ τ ∈ falseAlarmClass ℱ P_inf α, waddENNReal P ℱ τ`. -/
theorem lai_inf_waddENNReal_lower_bound {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P_inf : Measure Ω} [IsProbabilityMeasure P_inf]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)]
    {μ : Measure α} {p₀ p₁ : α → ℝ}
    (hp₀ : IsDensityWithRespectTo μ p₀) (hp₁ : IsDensityWithRespectTo μ p₁)
    (hsupp : ∀ x, 0 < p₁ x → 0 < p₀ x)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hind_inf : iIndepFun X P_inf) (hind_P : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hinf_law : ∀ i, 1 ≤ i → P_inf.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    (hpre_law : ∀ ν, 1 ≤ ν → ∀ i, 1 ≤ i → i < ν →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    (hpost_law : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    {I : ℝ} (hI : 0 < I) (hlai_upper : SatisfiesLaiUpper P (trueLLR p₀ p₁ X) I) :
    ∀ ε > 0, ∀ᶠ α_fa in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal ((1 - ε) * (|Real.log α_fa| / I)) ≤
        ⨅ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
          waddENNReal P (obsFiltration X hX) τ := by
  intro ε hε
  filter_upwards [lai_waddENNReal_lower_bound hp₀ hp₁ hsupp hX hind_inf hind_P
    hinf_law hpre_law hpost_law hI hlai_upper ε hε] with α_fa hα
  exact le_iInf₂ hα

/-- **Real-valued form of Lai (1998) Theorem 1**: for every `ε > 0`, eventually as `α → 0^+`,
every finite-delay stopping time `τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α` satisfies
`(1 - ε) * (|log α| / I) ≤ wadd P (obsFiltration X hX) τ`. -/
theorem lai_wadd_lower_bound {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P_inf : Measure Ω} [IsProbabilityMeasure P_inf]
    {P : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (P ν)]
    {μ : Measure α} {p₀ p₁ : α → ℝ}
    (hp₀ : IsDensityWithRespectTo μ p₀) (hp₁ : IsDensityWithRespectTo μ p₁)
    (hsupp : ∀ x, 0 < p₁ x → 0 < p₀ x)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hind_inf : iIndepFun X P_inf) (hind_P : ∀ ν, 1 ≤ ν → iIndepFun X (P ν))
    (hinf_law : ∀ i, 1 ≤ i → P_inf.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    (hpre_law : ∀ ν, 1 ≤ ν → ∀ i, 1 ≤ i → i < ν →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    (hpost_law : ∀ ν, 1 ≤ ν → ∀ i, ν ≤ i →
      (P ν).map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    {I : ℝ} (hI : 0 < I) (hlai_upper : SatisfiesLaiUpper P (trueLLR p₀ p₁ X) I) :
    ∀ ε > 0, ∀ᶠ α_fa in 𝓝[>] (0 : ℝ),
      ∀ τ ∈ falseAlarmClass (obsFiltration X hX) P_inf α_fa,
        waddENNReal P (obsFiltration X hX) τ ≠ ⊤ →
          (1 - ε) * (|Real.log α_fa| / I) ≤ wadd P (obsFiltration X hX) τ := by
  intro ε hε
  filter_upwards [lai_waddENNReal_lower_bound hp₀ hp₁ hsupp hX hind_inf hind_P
    hinf_law hpre_law hpost_law hI hlai_upper ε hε] with α_fa hα τ hτ hfin
  rw [wadd_def]
  by_cases hnn : 0 ≤ (1 - ε) * (|Real.log α_fa| / I)
  · simpa only [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hfin (hα τ hτ)
  · exact (le_of_not_ge hnn).trans ENNReal.toReal_nonneg

end LaiLowerBound

end Papers.arxiv_2211_00223
