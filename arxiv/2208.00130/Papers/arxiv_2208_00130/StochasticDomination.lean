module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, "On weak laws of large
   numbers for maximal partial sums of pairwise independent random variables", arXiv:2208.00130,
   https://arxiv.org/abs/2208.00130, DOI: https://doi.org/10.5802/crmath.387. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Papers.arxiv_2208_00130.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Stochastic Domination: Rosalsky–Thành Equivalence and Truncated Moment Bounds

This module formalizes the stochastic domination results cited in Section 1 (lines 170–187 and
280–283) of Lê Văn Thành, *On weak laws of large numbers for maximal partial sums of pairwise
independent random variables* (`arXiv:2208.00130`):

1. `tailSupStieltjes` and `exists_stochasticDomination_of_tendsto_tail` (Theorem 2.5(i) of
   Rosalsky–Thành 2021): any tight family `{X_λ, λ ∈ Λ}` of real random variables on a probability
   space is stochastically dominated by a nonnegative real random variable with tail probability
   `μ(|x| > t) = sup_{λ ∈ Λ} P(|X_λ| > t)` for all `t ≥ 0`.
2. `IsWeaklyStochasticallyDominated.exists_isStochasticallyDominated` and
   `isWeaklyStochasticallyDominated_iff_exists_isStochasticallyDominated`: equivalence of strong
   stochastic domination (`\label{RT1}`, Equation (1.4)) and weak stochastic domination
   (`\label{RT2}`, Equation (1.5)).
3. `integral_rpow_trunc_le_of_isStochasticallyDominated`,
   `lintegral_rpow_tail_le_of_isStochasticallyDominated`, and
   `integral_rpow_tail_le_of_isStochasticallyDominated`: truncated and tail `r`-th moment
   inequalities (Section 1, lines 183–186) under stochastic domination.
-/

public section

namespace Papers.arxiv_2208_00130

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ## Section 1: Rosalsky–Thành (2021) Theorem 2.5(i) via Stieltjes measures -/

private noncomputable def tailSup {Λ Ω : Type*} [MeasurableSpace Ω]
    (X : Λ → Ω → ℝ) (P : Measure Ω) (t : ℝ) : ℝ :=
  ⨆ i : Λ, P.real {ω | t < |X i ω|}

private lemma tailSup_nonneg {Λ Ω : Type*} [Nonempty Λ] [MeasurableSpace Ω]
    {X : Λ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] (t : ℝ) :
    0 ≤ tailSup X P t := by
  inhabit Λ
  refine le_ciSup_of_le ⟨P.real univ, ?_⟩ default measureReal_nonneg
  rintro _ ⟨i, rfl⟩
  exact measureReal_mono (Set.subset_univ _) (measure_ne_top P _)

private lemma tailSup_le_one {Λ Ω : Type*} [Nonempty Λ] [MeasurableSpace Ω]
    {X : Λ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (t : ℝ) :
    tailSup X P t ≤ 1 :=
  ciSup_le fun _ ↦ measureReal_le_one

private lemma antitone_tailProb {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Antitone (fun t : ℝ ↦ P.real {ω | t < |f ω|}) := by
  intro s t hst
  exact measureReal_mono (fun ω (hω : t < |f ω|) ↦ lt_of_le_of_lt hst hω) (measure_ne_top P _)

private lemma antitone_tailSup {Λ Ω : Type*} [Nonempty Λ] [MeasurableSpace Ω]
    (X : Λ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    Antitone (tailSup X P) := by
  intro s t hst
  refine ciSup_le fun i ↦ ?_
  have hbdd : BddAbove (Set.range fun j : Λ ↦ P.real {ω | s < |X j ω|}) :=
    ⟨P.real univ, by
      rintro _ ⟨j, rfl⟩
      exact measureReal_mono (Set.subset_univ _) (measure_ne_top P _)⟩
  exact (antitone_tailProb (X i) P hst).trans (le_ciSup hbdd i)

private lemma tendsto_tailProb_nat_inv {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | x + 1 / ((n : ℝ) + 1) < |f ω|}) atTop
      (𝓝 (P.real {ω | x < |f ω|})) := by
  let s : ℕ → Set Ω := fun n ↦ {ω | x + 1 / ((n : ℝ) + 1) < |f ω|}
  have hs_mono : Monotone s := by
    intro m n hmn ω hω
    dsimp [s] at hω ⊢
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le hm_pos (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hs_union : (⋃ n : ℕ, s n) = {ω | x < |f ω|} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, s]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
      refine ⟨n, ?_⟩
      linarith
  have htend := tendsto_measure_iUnion_atTop (μ := P) hs_mono
  rw [hs_union] at htend
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htend

private lemma continuousWithinAt_tailSup_Ici {Λ Ω : Type*} [Nonempty Λ] [MeasurableSpace Ω]
    (X : Λ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (x : ℝ) :
    ContinuousWithinAt (tailSup X P) (Set.Ici x) x := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hanti : Antitone (tailSup X P) := antitone_tailSup X P
  have hgt := hanti.tendsto_nhdsGT x
  have hne : (tailSup X P '' Set.Ioi x).Nonempty := ⟨tailSup X P (x + 1), x + 1, by simp, rfl⟩
  have hbdd : BddAbove (tailSup X P '' Set.Ioi x) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact tailSup_le_one y
  have hsSup_eq : sSup (tailSup X P '' Set.Ioi x) = tailSup X P x := by
    refine le_antisymm ?_ ?_
    · refine csSup_le hne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hanti (le_of_lt hy)
    · refine ciSup_le fun i ↦ ?_
      have hlim := tendsto_tailProb_nat_inv (X i) P x
      refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
      let y : ℝ := x + 1 / ((n : ℝ) + 1)
      have hy_gt : x < y := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        dsimp [y]
        linarith
      have hbdd_y : BddAbove (Set.range fun j : Λ ↦ P.real {ω | y < |X j ω|}) :=
        ⟨1, by rintro _ ⟨j, rfl⟩; exact measureReal_le_one⟩
      exact (le_ciSup hbdd_y i).trans (le_csSup hbdd ⟨y, hy_gt, rfl⟩)
  change Tendsto (tailSup X P) (𝓝[>] x) (𝓝 (tailSup X P x))
  rwa [← hsSup_eq]

/-- The cumulative distribution Stieltjes function
`F(t) = 0` (`t < 0`), `F(t) = 1 - sup_{i ∈ Λ} P(|X_i| > t)` (`t ≥ 0`) from Rosalsky–Thành
(2021), Theorem 2.5(i) (Section 1, lines 280–283). -/
noncomputable def tailSupStieltjes {Λ Ω : Type*} [Nonempty Λ] [MeasurableSpace Ω]
    (X : Λ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] : StieltjesFunction ℝ where
  toFun t := if t < 0 then 0 else 1 - tailSup X P t
  mono' := by
    intro s t hst
    by_cases ht : t < 0
    · have hs : s < 0 := lt_of_le_of_lt hst ht
      simp [ht, hs]
    · by_cases hs : s < 0
      · simp only [hs, ht, ↓reduceIte]
        linarith [tailSup_le_one (X := X) (P := P) t]
      · simp only [hs, ht, ↓reduceIte]
        linarith [antitone_tailSup X P hst]
  right_continuous' := by
    intro x
    by_cases hx : x < 0
    · have hev : ∀ᶠ y in 𝓝 x, (if y < 0 then 0 else 1 - tailSup X P y) = 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        have hy0 : y < 0 := hy
        simp [hy0]
      exact ((continuousAt_congr hev).mpr continuousAt_const).continuousWithinAt
    · have hcont : ContinuousWithinAt (fun y ↦ 1 - tailSup X P y) (Set.Ici x) x :=
        continuousWithinAt_const.sub (continuousWithinAt_tailSup_Ici X P x)
      refine hcont.congr ?_ ?_
      · intro y hy
        have hy0 : ¬ y < 0 := not_lt.mpr ((not_lt.mp hx).trans hy)
        simp [hy0]
      · simp [hx]

@[simp]
theorem tailSupStieltjes_apply_of_neg {Λ Ω : Type*} [Nonempty Λ] [MeasurableSpace Ω]
    {X : Λ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {t : ℝ} (ht : t < 0) :
    tailSupStieltjes X P t = 0 := by
  simp [tailSupStieltjes, ht]

@[simp]
theorem tailSupStieltjes_apply_of_nonneg {Λ Ω : Type*} [Nonempty Λ] [MeasurableSpace Ω]
    {X : Λ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {t : ℝ} (ht : 0 ≤ t) :
    tailSupStieltjes X P t = 1 - ⨆ i : Λ, P.real {ω | t < |X i ω|} := by
  simp [tailSupStieltjes, not_lt.mpr ht, tailSup]

/-- **Rosalsky–Thành (2021), Theorem 2.5(i) (Section 1, lines 280–283)**:
if `{X_i, i ∈ Λ}` is a tight family of real random variables on a probability space `(Ω, P)`,
then there exists a probability measure `μ` on `ℝ` supported on `[0, ∞)` (`μ (-∞, 0) = 0`)
such that `{X_i}` is stochastically dominated by `id : ℝ → ℝ` under `μ` and
`μ(|x| > t) = sup_{i ∈ Λ} P(|X_i| > t)` for all `t ≥ 0`. -/
theorem exists_stochasticDomination_of_tendsto_tail
    {Λ Ω : Type*} [Nonempty Λ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Λ → Ω → ℝ}
    (htight : Tendsto (fun t : ℝ ↦ ⨆ i : Λ, P.real {ω | t < |X i ω|}) atTop (𝓝 0)) :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      IsStochasticallyDominated X P id μ ∧
      (∀ t ≥ 0, μ.real {x : ℝ | t < |x|} = ⨆ i : Λ, P.real {ω | t < |X i ω|}) := by
  let F := tailSupStieltjes X P
  have hbot : Tendsto F atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    exact (tailSupStieltjes_apply_of_neg ht).symm
  have htop : Tendsto F atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - ⨆ i : Λ, P.real {ω | t < |X i ω|}) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub htight
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (tailSupStieltjes_apply_of_nonneg ht).symm
  let μ : Measure ℝ := F.measure
  have hprob : IsProbabilityMeasure μ := F.isProbabilityMeasure hbot htop
  have hIio : μ (Set.Iio 0) = 0 := by
    rw [F.measure_Iio hbot 0]
    have hleft_tend : Tendsto F (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with t (ht : t < 0)
      exact (tailSupStieltjes_apply_of_neg ht).symm
    have hleft_eq : Function.leftLim F 0 = 0 :=
      tendsto_nhds_unique (F.mono.tendsto_leftLim 0) hleft_tend
    simp [hleft_eq]
  have htail : ∀ t ≥ 0, μ.real {x : ℝ | t < |x|} = ⨆ i : Λ, P.real {ω | t < |X i ω|} := by
    intro t ht
    have hsub₁ : Set.Ioi t ⊆ {x : ℝ | t < |x|} := fun x (hx : t < x) ↦
      lt_of_lt_of_le hx (le_abs_self x)
    have hsub₂ : {x : ℝ | t < |x|} ⊆ Set.Ioi t ∪ Set.Iio 0 := by
      intro x (hx : t < |x|)
      by_cases hx0 : 0 ≤ x
      · left
        rwa [abs_of_nonneg hx0] at hx
      · right
        exact not_le.mp hx0
    have hmeas_eq : μ {x : ℝ | t < |x|} = μ (Set.Ioi t) := by
      refine le_antisymm ?_ (measure_mono hsub₁)
      calc μ {x : ℝ | t < |x|}
          ≤ μ (Set.Ioi t ∪ Set.Iio 0) := measure_mono hsub₂
        _ ≤ μ (Set.Ioi t) + μ (Set.Iio 0) := measure_union_le _ _
        _ = μ (Set.Ioi t) := by rw [hIio, add_zero]
    rw [Measure.real, hmeas_eq, F.measure_Ioi htop t, tailSupStieltjes_apply_of_nonneg ht,
      sub_sub_cancel]
    have hsup_nonneg : 0 ≤ ⨆ i : Λ, P.real {ω | t < |X i ω|} := tailSup_nonneg t
    exact ENNReal.toReal_ofReal hsup_nonneg
  refine ⟨μ, hprob, hIio, ?_, htail⟩
  rw [isStochasticallyDominated_iff]
  intro i t ht
  simp only [id_eq]
  rw [htail t ht]
  have hbdd : BddAbove (Set.range fun j : Λ ↦ P.real {ω | t < |X j ω|}) :=
    ⟨1, by rintro _ ⟨j, rfl⟩; exact measureReal_le_one⟩
  exact le_ciSup hbdd i

/-! ## Section 2: Equivalence of strong (1.4) and weak (1.5) stochastic domination -/

private lemma tendsto_measureReal_const_mul_abs_gt {Ω' : Type*} [MeasurableSpace Ω']
    {PY : Measure Ω'} [IsFiniteMeasure PY] {Y : Ω' → ℝ} (hY : AEMeasurable Y PY)
    (C : ℝ) :
    Tendsto (fun t : ℝ ↦ PY.real {ω' | t < C * |Y ω'|}) atTop (𝓝 0) := by
  let s : ℕ → Set Ω' := fun n ↦ {ω' | (n : ℝ) < C * |Y ω'|}
  have hY_abs : AEMeasurable (fun ω' ↦ |Y ω'|) PY := continuous_abs.measurable.comp_aemeasurable hY
  have hs_meas : ∀ n : ℕ, NullMeasurableSet (s n) PY := fun n ↦
    nullMeasurableSet_lt aemeasurable_const (aemeasurable_const.mul hY_abs)
  have hs_anti : Antitone s := fun m n hmn ω' (hω' : (n : ℝ) < C * |Y ω'|) ↦
    lt_of_le_of_lt (Nat.cast_le.mpr hmn) hω'
  have hs_inter : (⋂ n : ℕ, s n) = ∅ := by
    ext ω'
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt, s]
    exact exists_nat_ge (C * |Y ω'|)
  have htend_nat : Tendsto (fun n : ℕ ↦ PY.real (s n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop hs_meas hs_anti ⟨0, measure_ne_top PY _⟩
    rw [hs_inter, measure_empty] at ht
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    simp only [Function.comp_def, ENNReal.toReal_zero] at hcomp
    exact hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (htend_nat.comp tendsto_nat_floor_atTop)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact measureReal_mono (fun ω' (hω' : t < C * |Y ω'|) ↦
    lt_of_le_of_lt (Nat.floor_le ht) hω') (measure_ne_top PY _)

/-- **Weak stochastic domination implies strong stochastic domination (Section 1, lines 176–183)**:
if `{X_i, i ∈ Λ}` is weakly stochastically dominated by a measurable random variable `Y` on a
finite measure space `(Ω', PY)`, then `{X_i}` is stochastically dominated by `id : ℝ → ℝ` under
a probability measure `μ` on `ℝ` supported on `[0, ∞)`. -/
theorem IsWeaklyStochasticallyDominated.exists_isStochasticallyDominated
    {Λ Ω Ω' : Type*} [Nonempty Λ] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'} [IsFiniteMeasure PY]
    {X : Λ → Ω → ℝ} {Y : Ω' → ℝ} (hY : AEMeasurable Y PY)
    (hdom : IsWeaklyStochasticallyDominated X P Y PY) :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      IsStochasticallyDominated X P id μ := by
  rw [isWeaklyStochasticallyDominated_iff] at hdom
  rcases hdom with ⟨C₁, _, C₂, _, hbound⟩
  have htight : Tendsto (fun t : ℝ ↦ ⨆ i : Λ, P.real {ω | t < |X i ω|}) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ C₁ * PY.real {ω' | t < C₂ * |Y ω'|}) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_measureReal_const_mul_abs_gt hY C₂).const_mul C₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t ↦ tailSup_nonneg t) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ciSup_le fun i ↦ hbound i t ht
  obtain ⟨μ, hprob, hIio, hstrong, _⟩ := exists_stochasticDomination_of_tendsto_tail htight
  exact ⟨μ, hprob, hIio, hstrong⟩

/-- **Equivalence of Equations (1.4) and (1.5) (Rosalsky–Thành 2021, Section 1, lines 176–183)**:
a tight-indexed family `{X_i, i ∈ Λ}` is strongly stochastically dominated by some real
probability measure `μ` if and only if it is weakly stochastically dominated by some measurable real
random variable on a probability space. -/
theorem isWeaklyStochasticallyDominated_iff_exists_isStochasticallyDominated
    {Λ Ω : Type*} [Nonempty Λ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Λ → Ω → ℝ) :
    (∃ (μ : Measure ℝ) (Y : ℝ → ℝ), IsProbabilityMeasure μ ∧ AEMeasurable Y μ ∧
        IsWeaklyStochasticallyDominated X P Y μ) ↔
      (∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧ IsStochasticallyDominated X P id μ) := by
  constructor
  · rintro ⟨μ, Y, _, hY, hweak⟩
    obtain ⟨ν, hprob, _, hstrong⟩ := hweak.exists_isStochasticallyDominated hY
    exact ⟨ν, hprob, hstrong⟩
  · rintro ⟨μ, hprob, hstrong⟩
    exact ⟨μ, id, hprob, aemeasurable_id, hstrong.isWeaklyStochasticallyDominated⟩

/-! ## Section 3: Truncated and tail moment inequalities under stochastic domination -/

/-- **Truncated moment inequality under stochastic domination (Section 1, line 184)**:
if `{X_i}` is stochastically dominated by `Y`, then for all `i`, `r > 0`, and `t ≥ 0`,
`∫ ω in {|X_i| ≤ t}, |X_i| ^ r ∂P ≤ (∫ ω' in {|Y| ≤ t}, |Y| ^ r ∂PY) + t ^ r * PY(|Y| > t)`. -/
theorem integral_rpow_trunc_le_of_isStochasticallyDominated
    {Λ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'} [IsFiniteMeasure PY]
    {X : Λ → Ω → ℝ} {Y : Ω' → ℝ}
    (hdom : IsStochasticallyDominated X P Y PY)
    (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y PY)
    (i : Λ) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    ∫ ω in {ω | |X i ω| ≤ t}, |X i ω| ^ r ∂P ≤
      (∫ ω' in {ω' | |Y ω'| ≤ t}, |Y ω'| ^ r ∂PY) + t ^ r * PY.real {ω' | t < |Y ω'|} := by
  let A : Set Ω := {ω | |X i ω| ≤ t}
  let B : Set Ω' := {ω' | |Y ω'| ≤ t}
  let f : Ω → ℝ := A.indicator (fun ω ↦ |X i ω|)
  let g : Ω' → ℝ := fun ω' ↦ min |Y ω'| t
  have hXi_abs : AEMeasurable (fun ω ↦ |X i ω|) P :=
    continuous_abs.measurable.comp_aemeasurable (hX i)
  have hY_abs : AEMeasurable (fun ω' ↦ |Y ω'|) PY :=
    continuous_abs.measurable.comp_aemeasurable hY
  have hA : NullMeasurableSet A P := nullMeasurableSet_le hXi_abs aemeasurable_const
  have hB : NullMeasurableSet B PY := nullMeasurableSet_le hY_abs aemeasurable_const
  have hf_meas : AEMeasurable f P := hXi_abs.indicator₀ hA
  have hg_meas : AEMeasurable g PY := hY_abs.min aemeasurable_const
  have hf_nonneg : ∀ ω, 0 ≤ f ω := fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω
  have hg_nonneg : ∀ ω', 0 ≤ g ω' := fun ω' ↦ le_min (abs_nonneg _) ht
  have hf_le_t : ∀ ω, f ω ≤ t := fun ω ↦ by
    dsimp [f]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact hω
    · rw [Set.indicator_of_notMem hω]
      exact ht
  have hg_le_t : ∀ ω', g ω' ≤ t := fun ω' ↦ min_le_right _ _
  have hmeas_le : ∀ s > 0, P {ω | s < f ω} ≤ PY {ω' | s < g ω'} := by
    intro s hs
    by_cases hst : s < t
    · have hsub₁ : {ω | s < f ω} ⊆ {ω | s < |X i ω|} := by
        intro ω (hω : s < f ω)
        dsimp [f] at hω
        by_cases hAω : ω ∈ A
        · rwa [Set.indicator_of_mem hAω] at hω
        · rw [Set.indicator_of_notMem hAω] at hω
          linarith
      have heq₂ : {ω' | s < g ω'} = {ω' | s < |Y ω'|} := by
        ext ω'
        simp only [Set.mem_ofPred_eq, g, lt_min_iff, and_iff_left hst]
      rw [heq₂]
      have hreal : P.real {ω | s < |X i ω|} ≤ PY.real {ω' | s < |Y ω'|} :=
        (isStochasticallyDominated_iff.mp hdom) i s hs.le
      have hle_real : P.real {ω | s < f ω} ≤ PY.real {ω' | s < |Y ω'|} :=
        (measureReal_mono hsub₁ (measure_ne_top P _)).trans hreal
      rw [← ofReal_measureReal (μ := P) (s := {ω | s < f ω}),
        ← ofReal_measureReal (μ := PY) (s := {ω' | s < |Y ω'|})]
      exact ENNReal.ofReal_le_ofReal hle_real
    · have hemp : {ω | s < f ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hf_le_t ω).trans (not_lt.mp hst)
      simp [hemp]
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (f ω ^ r) ∂P ≤ ∫⁻ ω', ENNReal.ofReal (g ω' ^ r) ∂PY := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (Eventually.of_forall hf_nonneg) hf_meas hr,
      lintegral_rpow_eq_lintegral_meas_lt_mul PY (Eventually.of_forall hg_nonneg) hg_meas hr]
    refine mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Ioi ?_) (by simp)
    exact Eventually.of_forall fun s (hs : 0 < s) ↦
      mul_le_mul_of_nonneg_right (hmeas_le s hs) (by simp)
  have hf_int : Integrable (fun ω ↦ f ω ^ r) P := by
    refine (integrable_const (t ^ r)).mono' (hf_meas.pow_const r).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nonneg ω) r)]
    exact Real.rpow_le_rpow (hf_nonneg ω) (hf_le_t ω) hr.le
  have hg_int : Integrable (fun ω' ↦ g ω' ^ r) PY := by
    refine (integrable_const (t ^ r)).mono' (hg_meas.pow_const r).aestronglyMeasurable
      (Eventually.of_forall fun ω' ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nonneg ω') r)]
    exact Real.rpow_le_rpow (hg_nonneg ω') (hg_le_t ω') hr.le
  have hint_le : ∫ ω, f ω ^ r ∂P ≤ ∫ ω', g ω' ^ r ∂PY := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hf_nonneg ω) r)
        hf_int.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω' ↦ Real.rpow_nonneg (hg_nonneg ω') r)
        hg_int.aestronglyMeasurable]
    exact ENNReal.toReal_mono (Integrable.lintegral_lt_top hg_int).ne hlint_le
  have hlhs : ∫ ω, f ω ^ r ∂P = ∫ ω in A, |X i ω| ^ r ∂P := by
    have hpt : (fun ω ↦ f ω ^ r) = A.indicator (fun ω ↦ |X i ω| ^ r) := by
      ext ω
      dsimp [f]
      by_cases hω : ω ∈ A
      · simp [Set.indicator_of_mem hω]
      · simp [Set.indicator_of_notMem hω, Real.zero_rpow hr.ne']
    rw [hpt, integral_indicator₀ hA]
  have hrhs : ∫ ω', g ω' ^ r ∂PY =
      (∫ ω' in B, |Y ω'| ^ r ∂PY) + t ^ r * PY.real {ω' | t < |Y ω'|} := by
    have hsplit : (fun ω' ↦ g ω' ^ r) =
        fun ω' ↦ B.indicator (fun ω' ↦ |Y ω'| ^ r) ω' +
          Bᶜ.indicator (fun _ ↦ t ^ r) ω' := by
      ext ω'
      dsimp [g, B]
      by_cases hω' : |Y ω'| ≤ t
      · simp [hω']
      · have hgt : t < |Y ω'| := not_le.mp hω'
        simp [hω', min_eq_right hgt.le]
    have hB_int : Integrable (B.indicator (fun ω' ↦ |Y ω'| ^ r)) PY := by
      have hYr_meas : AEStronglyMeasurable (fun ω' ↦ |Y ω'| ^ r) PY :=
        (hY_abs.pow_const r).aestronglyMeasurable
      refine (integrable_const (t ^ r)).mono' (hYr_meas.indicator₀ hB)
        (Eventually.of_forall fun ω' ↦ ?_)
      by_cases hω' : ω' ∈ B
      · rw [Set.indicator_of_mem hω', Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
        exact Real.rpow_le_rpow (abs_nonneg _) hω' hr.le
      · rw [Set.indicator_of_notMem hω', norm_zero]
        exact Real.rpow_nonneg ht r
    have hBc_int : Integrable (Bᶜ.indicator (fun _ ↦ t ^ r)) PY :=
      (integrable_const (t ^ r)).indicator₀ hB.compl
    rw [hsplit, integral_add hB_int hBc_int, integral_indicator₀ hB, integral_indicator₀ hB.compl,
      setIntegral_const, smul_eq_mul, mul_comm (PY.real Bᶜ) (t ^ r)]
    have hBc_eq : Bᶜ = {ω' | t < |Y ω'|} := by
      ext ω'
      simp [B]
    rw [hBc_eq]
  rw [← hlhs, ← hrhs]
  exact hint_le

/-- **Tail Lebesgue integral inequality under stochastic domination (Section 1, line 186)**:
if `{X_i}` is stochastically dominated by `Y`, then for all `i`, `r > 0`, and `t ≥ 0`,
`∫⁻ ω in {t < |X_i|}, ofReal (|X_i| ^ r) ∂P ≤ ∫⁻ ω' in {t < |Y|}, ofReal (|Y| ^ r) ∂PY`. -/
theorem lintegral_rpow_tail_le_of_isStochasticallyDominated
    {Λ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'} [IsFiniteMeasure PY]
    {X : Λ → Ω → ℝ} {Y : Ω' → ℝ}
    (hdom : IsStochasticallyDominated X P Y PY)
    (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y PY)
    (i : Λ) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    ∫⁻ ω in {ω | t < |X i ω|}, ENNReal.ofReal (|X i ω| ^ r) ∂P ≤
      ∫⁻ ω' in {ω' | t < |Y ω'|}, ENNReal.ofReal (|Y ω'| ^ r) ∂PY := by
  let T_X : Set Ω := {ω | t < |X i ω|}
  let T_Y : Set Ω' := {ω' | t < |Y ω'|}
  let u : Ω → ℝ := T_X.indicator (fun ω ↦ |X i ω|)
  let v : Ω' → ℝ := T_Y.indicator (fun ω' ↦ |Y ω'|)
  have hXi_abs : AEMeasurable (fun ω ↦ |X i ω|) P :=
    continuous_abs.measurable.comp_aemeasurable (hX i)
  have hY_abs : AEMeasurable (fun ω' ↦ |Y ω'|) PY :=
    continuous_abs.measurable.comp_aemeasurable hY
  have hTX : NullMeasurableSet T_X P := nullMeasurableSet_lt aemeasurable_const hXi_abs
  have hTY : NullMeasurableSet T_Y PY := nullMeasurableSet_lt aemeasurable_const hY_abs
  have hu_meas : AEMeasurable u P := hXi_abs.indicator₀ hTX
  have hv_meas : AEMeasurable v PY := hY_abs.indicator₀ hTY
  have hu_nonneg : ∀ ω, 0 ≤ u ω := fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω
  have hv_nonneg : ∀ ω', 0 ≤ v ω' := fun ω' ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω'
  have hmeas_le : ∀ s > 0, P {ω | s < u ω} ≤ PY {ω' | s < v ω'} := by
    intro s hs
    have hu_eq : {ω | s < u ω} = {ω | max t s < |X i ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, u, T_X, Set.indicator_apply, max_lt_iff]
      split_ifs with h
      · exact ⟨fun hlt ↦ ⟨h, hlt⟩, fun hlt ↦ hlt.2⟩
      · exact ⟨fun hlt ↦ absurd hs (not_lt.mpr hlt.le), fun hlt ↦ absurd hlt.1 h⟩
    have hv_eq : {ω' | s < v ω'} = {ω' | max t s < |Y ω'|} := by
      ext ω'
      simp only [Set.mem_ofPred_eq, v, T_Y, Set.indicator_apply, max_lt_iff]
      split_ifs with h
      · exact ⟨fun hlt ↦ ⟨h, hlt⟩, fun hlt ↦ hlt.2⟩
      · exact ⟨fun hlt ↦ absurd hs (not_lt.mpr hlt.le), fun hlt ↦ absurd hlt.1 h⟩
    rw [hu_eq, hv_eq]
    have hreal : P.real {ω | max t s < |X i ω|} ≤ PY.real {ω' | max t s < |Y ω'|} :=
      (isStochasticallyDominated_iff.mp hdom) i (max t s) (le_max_of_le_left ht)
    rw [← ofReal_measureReal (μ := P) (s := {ω | max t s < |X i ω|}),
      ← ofReal_measureReal (μ := PY) (s := {ω' | max t s < |Y ω'|})]
    exact ENNReal.ofReal_le_ofReal hreal
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (u ω ^ r) ∂P ≤ ∫⁻ ω', ENNReal.ofReal (v ω' ^ r) ∂PY := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (Eventually.of_forall hu_nonneg) hu_meas hr,
      lintegral_rpow_eq_lintegral_meas_lt_mul PY (Eventually.of_forall hv_nonneg) hv_meas hr]
    refine mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Ioi ?_) (by simp)
    exact Eventually.of_forall fun s (hs : 0 < s) ↦
      mul_le_mul_of_nonneg_right (hmeas_le s hs) (by simp)
  have hu_ind : (fun ω ↦ ENNReal.ofReal (u ω ^ r)) =
      T_X.indicator (fun ω ↦ ENNReal.ofReal (|X i ω| ^ r)) := by
    ext ω
    by_cases hω : ω ∈ T_X
    · simp [u, hω]
    · simp [u, hω, Real.zero_rpow hr.ne']
  have hv_ind : (fun ω' ↦ ENNReal.ofReal (v ω' ^ r)) =
      T_Y.indicator (fun ω' ↦ ENNReal.ofReal (|Y ω'| ^ r)) := by
    ext ω'
    by_cases hω' : ω' ∈ T_Y
    · simp [v, hω']
    · simp [v, hω', Real.zero_rpow hr.ne']
  rw [hu_ind, hv_ind, lintegral_indicator₀ hTX, lintegral_indicator₀ hTY] at hlint_le
  exact hlint_le

/-- **Integrability of `|X_i| ^ r` under stochastic domination**:
if `{X_i}` is stochastically dominated by `Y` and `|Y| ^ r` is integrable (`r > 0`), then
`|X_i| ^ r` is integrable for every `i`. -/
theorem integrable_rpow_of_isStochasticallyDominated
    {Λ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'} [IsFiniteMeasure PY]
    {X : Λ → Ω → ℝ} {Y : Ω' → ℝ}
    (hdom : IsStochasticallyDominated X P Y PY)
    (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y PY)
    (i : Λ) {r : ℝ} (hr : 0 < r) (hY_int : Integrable (fun ω' ↦ |Y ω'| ^ r) PY) :
    Integrable (fun ω ↦ |X i ω| ^ r) P := by
  have hXi_abs : AEMeasurable (fun ω ↦ |X i ω|) P :=
    continuous_abs.measurable.comp_aemeasurable (hX i)
  have hX_meas : AEStronglyMeasurable (fun ω ↦ |X i ω| ^ r) P :=
    (hXi_abs.pow_const r).aestronglyMeasurable
  let S0 : Set Ω := {ω | (0 : ℝ) < |X i ω|}
  have h0_eq : ∫⁻ ω, ENNReal.ofReal (|X i ω| ^ r) ∂P =
      ∫⁻ ω in S0, ENNReal.ofReal (|X i ω| ^ r) ∂P := by
    have hs : NullMeasurableSet S0 P :=
      nullMeasurableSet_lt aemeasurable_const hXi_abs
    rw [← lintegral_indicator₀ hs]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ S0
    · simp [Set.indicator_of_mem hω]
    · have h0 : |X i ω| = 0 := le_antisymm (not_lt.mp hω) (abs_nonneg _)
      simp [Set.indicator_of_notMem hω, h0, Real.zero_rpow hr.ne']
  have htail_le := lintegral_rpow_tail_le_of_isStochasticallyDominated hdom hX hY i hr le_rfl
  have hY_fin : ∫⁻ ω' in {ω' | (0 : ℝ) < |Y ω'|}, ENNReal.ofReal (|Y ω'| ^ r) ∂PY < ⊤ :=
    (setLIntegral_le_lintegral _ _).trans_lt (Integrable.lintegral_lt_top hY_int)
  have hX_fin : ∫⁻ ω, ENNReal.ofReal (|X i ω| ^ r) ∂P < ⊤ :=
    h0_eq ▸ htail_le.trans_lt hY_fin
  refine ⟨hX_meas, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hX_fin
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]

/-- **Tail Bochner integral inequality under stochastic domination (Section 1, line 186)**:
if `{X_i}` is stochastically dominated by `Y` and `|Y| ^ r` is integrable (`r > 0`), then for all
`i` and `t ≥ 0`, `∫ ω in {t < |X_i|}, |X_i| ^ r ∂P ≤ ∫ ω' in {t < |Y|}, |Y| ^ r ∂PY`. -/
theorem integral_rpow_tail_le_of_isStochasticallyDominated
    {Λ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'} [IsFiniteMeasure PY]
    {X : Λ → Ω → ℝ} {Y : Ω' → ℝ}
    (hdom : IsStochasticallyDominated X P Y PY)
    (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y PY)
    (i : Λ) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hY_int : Integrable (fun ω' ↦ |Y ω'| ^ r) PY) :
    ∫ ω in {ω | t < |X i ω|}, |X i ω| ^ r ∂P ≤
      ∫ ω' in {ω' | t < |Y ω'|}, |Y ω'| ^ r ∂PY := by
  have hX_int : Integrable (fun ω ↦ |X i ω| ^ r) P :=
    integrable_rpow_of_isStochasticallyDominated hdom hX hY i hr hY_int
  have hX_nonneg : 0 ≤ᵐ[P.restrict {ω | t < |X i ω|}] (fun ω ↦ |X i ω| ^ r) :=
    Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  have hY_nonneg : 0 ≤ᵐ[PY.restrict {ω' | t < |Y ω'|}] (fun ω' ↦ |Y ω'| ^ r) :=
    Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r
  rw [integral_eq_lintegral_of_nonneg_ae hX_nonneg hX_int.integrableOn.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hY_nonneg hY_int.integrableOn.aestronglyMeasurable]
  exact ENNReal.toReal_mono
    (Integrable.lintegral_lt_top hY_int.integrableOn).ne
    (lintegral_rpow_tail_le_of_isStochasticallyDominated hdom hX hY i hr ht)

end Papers.arxiv_2208_00130
