module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Papers.arxiv_2205_09291.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Lebesgue Measure on `ℝ≥0`, Rational Interval Extensionality, and Disintegration (`lemchar`)

This module supplies the Lebesgue-marginal disintegration infrastructure for Lemma 7
( (a)) of Budhiraja and Waterbury (`arXiv:2205.09291v1`):

1. **Lebesgue measure on `ℝ≥0`**: `lebNNReal`, interval evaluation `lebNNReal_Iic`, local
   finiteness and `σ`-finiteness, and Lebesgue/Bochner integration formulas.
2. **Rational interval uniqueness**: `measure_eq_of_Iic_rat` and `measure_prod_fin_eq_of_Iic_rat`
   identifying measures on `ℝ≥0` and `Fin d × ℝ≥0` from agreement on `{x} ×ˢ Set.Iic q` for
   `q : ℚ≥0`.
3. **Radon–Nikodym disintegration (`actionDisint`)**: `actionDisint Λ` as a measurable map
   `ℝ → ProbabilityMeasure (Fin d)`, its Giry measurability, rectangle disintegration
   `actionDisint_apply_singleton_prod`, interval evaluation `actionDisint_real_singleton_Iic`,
   and bounded Bochner integration `integral_of_snd_eq_lebNNReal`.

## Main declarations

- `Papers.arxiv_2205_09291.lebNNReal`, `lebNNReal_Iic`, `sigmaFinite_lebNNReal`,
  `lintegral_lebNNReal`, `integral_lebNNReal_of_support_Iic`
- `Papers.arxiv_2205_09291.measure_eq_of_Iic_rat`,
  `Papers.arxiv_2205_09291.measure_prod_fin_eq_of_Iic_rat`
- `Papers.arxiv_2205_09291.actionDisint`, `measurable_actionDisint`,
  `actionDisint_apply_singleton_prod`, `actionDisint_real_singleton_Iic`,
  `integral_of_snd_eq_lebNNReal`

## Source correspondence

- Section 2.1 ( (a)): `lebNNReal`, `actionDisint`,
  `actionDisint_apply_singleton_prod`, `actionDisint_real_singleton_Iic`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_09291

section Disintegration

variable {d : ℕ}

/-- Standard Lebesgue measure on `ℝ≥0`, obtained by pushing forward `volume.restrict (Ioi 0)`
along `Real.toNNReal`. -/
@[expose] noncomputable def lebNNReal : Measure ℝ≥0 :=
  (volume.restrict (Set.Ioi (0 : ℝ))).map Real.toNNReal

/-- Unfolding formula for `lebNNReal`. -/
lemma lebNNReal_def :
    lebNNReal = (volume.restrict (Set.Ioi (0 : ℝ))).map Real.toNNReal :=
  rfl

/-- Interval mass `lebNNReal (Set.Iic t) = t` for every `t : ℝ≥0`. -/
@[simp]
theorem lebNNReal_Iic (t : ℝ≥0) : lebNNReal (Set.Iic t) = (t : ℝ≥0∞) := by
  rw [lebNNReal_def, Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iic)]
  have hpre : (Real.toNNReal ⁻¹' Set.Iic t) ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (t : ℝ) := by
    ext s
    simp [Set.mem_Ioc, Set.mem_Iic, Real.toNNReal_le_iff_le_coe, and_comm]
  rw [hpre, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- `lebNNReal` is locally finite on `ℝ≥0`. -/
instance isLocallyFiniteMeasure_lebNNReal : IsLocallyFiniteMeasure lebNNReal :=
  ⟨fun t ↦ ⟨Set.Iio (t + 1), isOpen_Iio.mem_nhds (lt_add_one t),
    (measure_mono Set.Iio_subset_Iic_self).trans_lt
      (by rw [lebNNReal_Iic]; exact ENNReal.coe_lt_top)⟩⟩

/-- `lebNNReal` is `σ`-finite, spanned by `Set.Iic (n : ℝ≥0)`. -/
instance sigmaFinite_lebNNReal : SigmaFinite lebNNReal :=
  ⟨⟨{
    set := fun n ↦ Set.Iic (n : ℝ≥0)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by rw [lebNNReal_Iic]; exact ENNReal.coe_lt_top
    spanning := by
      ext s
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      exact exists_nat_ge s }⟩⟩

/-- Lebesgue integration against `lebNNReal` for any measurable `f : ℝ≥0 → ℝ≥0∞`. -/
theorem lintegral_lebNNReal {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂lebNNReal = ∫⁻ s in Set.Ioi (0 : ℝ), f s.toNNReal ∂volume := by
  rw [lebNNReal_def, lintegral_map hf measurable_real_toNNReal]

/-- Bochner integration against `lebNNReal` for any measurable `f : ℝ≥0 → ℝ` bounded and
vanishing above `T : ℝ≥0`. -/
theorem integral_lebNNReal_of_support_Iic {f : ℝ≥0 → ℝ} (hf : Measurable f) {T : ℝ≥0}
    (hsupp : ∀ s : ℝ≥0, T < s → f s = 0) :
    ∫ s, f s ∂lebNNReal = ∫ s in (0 : ℝ)..(T : ℝ), f s.toNNReal := by
  have hind : f = (Set.Iic T).indicator f := by
    ext s
    by_cases hs : s ∈ Set.Iic T
    · simp [hs]
    · simp only [Set.mem_Iic, not_le] at hs
      simp [Set.indicator_of_notMem (Set.notMem_Iic.mpr hs), hsupp s hs]
  have hmap_eq : lebNNReal.restrict (Set.Iic T) =
      (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))).map Real.toNNReal := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.restrict_apply hB, lebNNReal_def,
      Measure.map_apply measurable_real_toNNReal (hB.inter measurableSet_Iic),
      Measure.map_apply measurable_real_toNNReal hB,
      Measure.restrict_apply (measurable_real_toNNReal (hB.inter measurableSet_Iic)),
      Measure.restrict_apply (measurable_real_toNNReal hB)]
    congr 1
    ext s
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc,
      Real.toNNReal_le_iff_le_coe]
    tauto
  calc
    ∫ s, f s ∂lebNNReal
        = ∫ s, (Set.Iic T).indicator f s ∂lebNNReal := by nth_rw 1 [hind]
    _ = ∫ s in Set.Iic T, f s ∂lebNNReal := integral_indicator measurableSet_Iic
    _ = ∫ s, f s ∂((volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))).map Real.toNNReal) := by
          rw [hmap_eq]
    _ = ∫ s in Set.Ioc (0 : ℝ) (T : ℝ), f s.toNNReal ∂volume :=
          integral_map measurable_real_toNNReal.aemeasurable hf.aestronglyMeasurable
    _ = ∫ s in (0 : ℝ)..(T : ℝ), f s.toNNReal :=
          (intervalIntegral.integral_of_le (NNReal.coe_nonneg T)).symm

private lemma measure_fin_prod_ext' {μ ν : Measure (Fin d × ℝ≥0)}
    (h : ∀ (x : Fin d) (B : Set ℝ≥0), MeasurableSet B → μ ({x} ×ˢ B) = ν ({x} ×ˢ B)) :
    μ = ν := by
  refine Measure.ext fun S hS ↦ ?_
  have hdecomp (ρ : Measure (Fin d × ℝ≥0)) :
      ρ S = ∑ x : Fin d, ρ ({x} ×ˢ (Prod.mk x ⁻¹' S)) := by
    have hEq : S = ⋃ x : Fin d, ({x} ×ˢ (Prod.mk x ⁻¹' S)) := by ext ⟨x, s⟩; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun x : Fin d ↦
        ({x} ×ˢ (Prod.mk x ⁻¹' S))) := by
      intro x y hxy
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨z, s⟩ hz1 hz2
      exact hxy ((Set.mem_singleton_iff.mp hz1.1).symm.trans (Set.mem_singleton_iff.mp hz2.1))
    have hm (x : Fin d) : MeasurableSet ({x} ×ˢ (Prod.mk x ⁻¹' S)) :=
      (measurableSet_singleton x).prod (hS.preimage (measurable_const.prodMk measurable_id))
    conv_lhs => rw [hEq]
    rw [measure_iUnion hdisj hm, tsum_fintype]
  rw [hdecomp μ, hdecomp ν]
  exact Finset.sum_congr rfl fun x _ ↦
    h x (Prod.mk x ⁻¹' S) (hS.preimage (measurable_const.prodMk measurable_id))

/-- Two measures on `ℝ≥0` finite on all closed initial intervals `Set.Iic t` that agree on all
nonnegative rational intervals `Set.Iic (q : ℝ≥0)` are equal. -/
theorem measure_eq_of_Iic_rat {μ ν : Measure ℝ≥0} (hμ : ∀ t : ℝ≥0, μ (Set.Iic t) ≠ ∞)
    (hrat : ∀ q : ℚ≥0, μ (Set.Iic (q : ℝ≥0)) = ν (Set.Iic (q : ℝ≥0))) : μ = ν := by
  classical
  refine Measure.ext_of_Iic' μ ν hμ fun t ↦ ?_
  have hstep_ex : ∀ (r : ℚ≥0) (n : ℕ), t < (r : ℝ≥0) →
      ∃ r' : ℚ≥0, t < (r' : ℝ≥0) ∧ r' ≤ r ∧ (r' : ℝ) < (t : ℝ) + ((n : ℝ) + 2)⁻¹ := by
    intro r n hr
    have hmin : (t : ℝ) < min (r : ℝ) ((t : ℝ) + ((n : ℝ) + 2)⁻¹) :=
      lt_min (NNReal.coe_lt_coe.mpr hr)
        (by linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity])
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hmin
    have hqnn : 0 ≤ q := by exact_mod_cast ((NNReal.coe_nonneg t).trans hq1.le)
    refine ⟨⟨q, hqnn⟩, NNReal.coe_lt_coe.mp hq1, ?_, (lt_min_iff.mp hq2).2⟩
    exact_mod_cast ((lt_min_iff.mp hq2).1.le : ((⟨q, hqnn⟩ : ℚ≥0) : ℝ) ≤ r)
  obtain ⟨q₀, hq₀1, _⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + 1 by linarith)
  have hq₀nn : 0 ≤ q₀ := by exact_mod_cast ((NNReal.coe_nonneg t).trans hq₀1.le)
  let toNN (r : ℚ≥0) : ℝ≥0 := (r : ℝ≥0)
  let step : ℚ≥0 → ℕ → ℚ≥0 := fun r n ↦
    if hr : t < toNN r then Classical.choose (hstep_ex r n hr) else r
  let q : ℕ → ℚ≥0 := Nat.rec ⟨q₀, hq₀nn⟩ fun n r ↦ step r n
  have hq_gt : ∀ n : ℕ, t < toNN (q n) := by
    intro n
    induction n with
    | zero => exact NNReal.coe_lt_coe.mp hq₀1
    | succ n ih =>
      change t < toNN (step (q n) n)
      dsimp only [step]
      simp only [ih, ↓reduceDIte]
      exact (Classical.choose_spec (hstep_ex (q n) n ih)).1
  have hq_anti : Antitone q := antitone_nat_of_succ_le fun n ↦ by
    change step (q n) n ≤ q n
    dsimp only [step]
    simp only [hq_gt n, ↓reduceDIte]
    exact (Classical.choose_spec (hstep_ex (q n) n (hq_gt n))).2.1
  have hq_upper (n : ℕ) : (q (n + 1) : ℝ) < (t : ℝ) + ((n : ℝ) + 2)⁻¹ := by
    change (step (q n) n : ℝ) < (t : ℝ) + ((n : ℝ) + 2)⁻¹
    dsimp only [step]
    simp only [hq_gt n, ↓reduceDIte]
    exact (Classical.choose_spec (hstep_ex (q n) n (hq_gt n))).2.2
  have hInter : (⋂ n : ℕ, Set.Iic (toNN (q n))) = Set.Iic t := by
    ext s
    simp only [Set.mem_iInter, Set.mem_Iic]
    refine ⟨fun hs ↦ ?_, fun hst n ↦ hst.trans (hq_gt n).le⟩
    rw [← NNReal.coe_le_coe]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hle : (s : ℝ) ≤ (q (N + 1) : ℝ) := NNReal.coe_le_coe.mpr (hs (N + 1))
    have hcast : (1 : ℝ) / ((N : ℝ) + 1) = ((N : ℝ) + 1)⁻¹ := one_div _
    have hinv : ((N : ℝ) + 2)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    linarith [hq_upper N, hN]
  have hset_anti : Antitone (fun n : ℕ ↦ Set.Iic (toNN (q n))) :=
    fun m n hmn ↦ Set.Iic_subset_Iic.mpr (by dsimp only [toNN]; exact_mod_cast hq_anti hmn)
  have hfin_μ : μ (Set.Iic (toNN (q 0))) ≠ ∞ := hμ (toNN (q 0))
  have hfin_ν : ν (Set.Iic (toNN (q 0))) ≠ ∞ := by rw [← hrat (q 0)]; exact hfin_μ
  have htend_μ := MeasureTheory.tendsto_measure_iInter_atTop
    (fun _ ↦ measurableSet_Iic.nullMeasurableSet) hset_anti ⟨0, hfin_μ⟩
  have htend_ν := MeasureTheory.tendsto_measure_iInter_atTop
    (fun _ ↦ measurableSet_Iic.nullMeasurableSet) hset_anti ⟨0, hfin_ν⟩
  rw [hInter] at htend_μ htend_ν
  have heq_fn : (⇑μ ∘ fun n : ℕ ↦ Set.Iic (toNN (q n))) =
      (⇑ν ∘ fun n : ℕ ↦ Set.Iic (toNN (q n))) :=
    funext fun n ↦ hrat (q n)
  rw [heq_fn] at htend_μ
  exact tendsto_nhds_unique htend_μ htend_ν

/-- Two measures on `Fin d × ℝ≥0` finite on all `{x} ×ˢ Set.Iic t` that agree on
`{x} ×ˢ Set.Iic (q : ℝ≥0)` for all `x : Fin d` and `q : ℚ≥0` are equal. -/
theorem measure_prod_fin_eq_of_Iic_rat {μ ν : Measure (Fin d × ℝ≥0)}
    (hfin : ∀ (x : Fin d) (t : ℝ≥0), μ ({x} ×ˢ Set.Iic t) ≠ ∞)
    (hrat : ∀ (x : Fin d) (q : ℚ≥0),
      μ ({x} ×ˢ Set.Iic (q : ℝ≥0)) = ν ({x} ×ˢ Set.Iic (q : ℝ≥0))) : μ = ν := by
  refine measure_fin_prod_ext' fun x B hB ↦ ?_
  let μx : Measure ℝ≥0 := (μ.restrict ({x} ×ˢ Set.univ)).map Prod.snd
  let νx : Measure ℝ≥0 := (ν.restrict ({x} ×ˢ Set.univ)).map Prod.snd
  have happly (ρ : Measure (Fin d × ℝ≥0)) {C : Set ℝ≥0} (hC : MeasurableSet C) :
      ((ρ.restrict ({x} ×ˢ Set.univ)).map Prod.snd) C = ρ ({x} ×ˢ C) := by
    rw [Measure.map_apply measurable_snd hC, Measure.restrict_apply (hC.preimage measurable_snd)]
    congr 1
    ext ⟨y, s⟩
    simp [and_comm]
  have heq : μx = νx := measure_eq_of_Iic_rat
    (fun t ↦ by rw [happly μ measurableSet_Iic]; exact hfin x t)
    (fun q ↦ by rw [happly μ measurableSet_Iic, happly ν measurableSet_Iic]; exact hrat x q)
  have hres := congrArg (fun ρ : Measure ℝ≥0 ↦ ρ B) heq
  simpa only [μx, νx, happly μ hB, happly ν hB] using hres

private noncomputable def actionDisintDensity (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0))
    (x : Fin d) (s : ℝ≥0) : ℝ≥0∞ :=
  (((Λ : Measure (Fin d × ℝ≥0)).restrict ({x} ×ˢ Set.univ)).map Prod.snd).rnDeriv lebNNReal s

private noncomputable def actionDisintGood (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0)) : Set ℝ :=
  {s : ℝ | ∑ x : Fin d, (actionDisintDensity Λ x s.toNNReal).toReal = 1}

/-- Canonical Radon–Nikodym disintegration `s ↦ actionDisint Λ s` of a locally finite measure `Λ`
on `Fin d × ℝ≥0` with respect to `lebNNReal` (`lemchar` (a)). -/
noncomputable def actionDisint [NeZero d] (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0)) :
    ℝ → ProbabilityMeasure (Fin d) := by
  classical
  exact fun s ↦
    if hs : s ∈ actionDisintGood Λ then
      ofProbDist (isProbDist_iff.mpr ⟨fun _ ↦ ENNReal.toReal_nonneg, hs⟩)
    else ⟨Measure.dirac 0, inferInstance⟩

private lemma measurable_actionDisintDensity (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0))
    (x : Fin d) : Measurable (actionDisintDensity Λ x) :=
  Measure.measurable_rnDeriv _ lebNNReal

private lemma measurableSet_actionDisintGood (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0)) :
    MeasurableSet (actionDisintGood Λ) :=
  (measurableSet_singleton (1 : ℝ)).preimage <|
    Finset.measurable_sum Finset.univ fun x _ ↦
      ENNReal.measurable_toReal.comp
        ((measurable_actionDisintDensity Λ x).comp measurable_real_toNNReal)

private lemma probVec_actionDisint_of_mem [NeZero d] (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0))
    {s : ℝ} (hs : s ∈ actionDisintGood Λ) (x : Fin d) :
    probVec (actionDisint Λ s) x = (actionDisintDensity Λ x s.toNNReal).toReal := by
  classical
  dsimp only [actionDisint]
  simp only [hs, ↓reduceDIte, probVec_ofProbDist]

private lemma probVec_actionDisint_of_notMem [NeZero d] (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0))
    {s : ℝ} (hs : s ∉ actionDisintGood Λ) (x : Fin d) :
    probVec (actionDisint Λ s) x =
      probVec (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure (Fin d)) x := by
  classical
  dsimp only [actionDisint]
  simp only [hs, ↓reduceDIte]

/-- `actionDisint Λ` is Giry-measurable for every `Λ : LocallyFiniteMeasure (Fin d × ℝ≥0)`. -/
lemma measurable_actionDisint [NeZero d] (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0)) :
    Measurable (actionDisint Λ) := by
  classical
  let m₀ : ProbabilityMeasure (Fin d) := ⟨Measure.dirac 0, inferInstance⟩
  rw [measurable_iff_forall_probVec]
  intro x
  have hcoord : (fun s : ℝ ↦ probVec (actionDisint Λ s) x) =
      fun s ↦ if s ∈ actionDisintGood Λ then (actionDisintDensity Λ x s.toNNReal).toReal
        else probVec m₀ x := by
    ext s
    by_cases hs : s ∈ actionDisintGood Λ
    · simp only [hs, ↓reduceIte, probVec_actionDisint_of_mem Λ hs x]
    · simp only [hs, ↓reduceIte, probVec_actionDisint_of_notMem Λ hs x]
      rfl
  rw [hcoord]
  exact Measurable.ite (measurableSet_actionDisintGood Λ)
    (ENNReal.measurable_toReal.comp
      ((measurable_actionDisintDensity Λ x).comp measurable_real_toNNReal))
    measurable_const

/-- Rectangle disintegration identity (`lemchar` (a)): whenever the second marginal of `Λ` equals
`lebNNReal`, `Λ({x} ×ˢ B) = ∫⁻ s in B, ofReal (probVec (actionDisint Λ s) x) ∂lebNNReal`. -/
theorem actionDisint_apply_singleton_prod [NeZero d] (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0))
    (hsnd : (Λ : Measure (Fin d × ℝ≥0)).snd = lebNNReal) (x : Fin d) {B : Set ℝ≥0}
    (hB : MeasurableSet B) :
    (Λ : Measure (Fin d × ℝ≥0)) ({x} ×ˢ B) =
      ∫⁻ s in B, ENNReal.ofReal (probVec (actionDisint Λ (s : ℝ)) x) ∂lebNNReal := by
  classical
  let μ : Fin d → Measure ℝ≥0 := fun y ↦
    ((Λ : Measure (Fin d × ℝ≥0)).restrict ({y} ×ˢ Set.univ)).map Prod.snd
  have hμ_apply (y : Fin d) {C : Set ℝ≥0} (hC : MeasurableSet C) :
      μ y C = (Λ : Measure (Fin d × ℝ≥0)) ({y} ×ˢ C) := by
    dsimp only [μ]
    rw [Measure.map_apply measurable_snd hC, Measure.restrict_apply (hC.preimage measurable_snd)]
    congr 1
    ext ⟨z, s⟩
    simp [and_comm]
  have hsum_μ : Measure.sum μ = lebNNReal := by
    refine Measure.ext fun C hC ↦ ?_
    rw [Measure.sum_apply _ hC, tsum_fintype, ← hsnd, Measure.snd,
      Measure.map_apply measurable_snd hC]
    have hpre : Prod.snd ⁻¹' C = ⋃ y : Fin d, ({y} ×ˢ C) := by ext ⟨y, s⟩; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun y : Fin d ↦ ({y} ×ˢ C)) := by
      intro y₁ y₂ hy
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨z, s⟩ hz1 hz2
      exact hy ((Set.mem_singleton_iff.mp hz1.1).symm.trans (Set.mem_singleton_iff.mp hz2.1))
    rw [hpre, measure_iUnion hdisj fun y ↦ (measurableSet_singleton y).prod hC, tsum_fintype]
    exact Finset.sum_congr rfl fun y _ ↦ hμ_apply y hC
  have hμ_ac (y : Fin d) : μ y ≪ lebNNReal :=
    Measure.absolutelyContinuous_of_le (hsum_μ ▸ Measure.le_sum μ y)
  have hρ_wd (y : Fin d) : lebNNReal.withDensity (actionDisintDensity Λ y) = μ y :=
    Measure.withDensity_rnDeriv_eq (μ y) lebNNReal (hμ_ac y)
  have hsum_ρ_ae :
      (fun s : ℝ≥0 ↦ ∑ y : Fin d, actionDisintDensity Λ y s) =ᵐ[lebNNReal]
        fun _ ↦ (1 : ℝ≥0∞) := by
    have hwd_sum : lebNNReal.withDensity (fun s ↦ ∑ y : Fin d, actionDisintDensity Λ y s) =
        lebNNReal.withDensity (1 : ℝ≥0 → ℝ≥0∞) := by
      rw [withDensity_one]
      refine Measure.ext fun C hC ↦ ?_
      rw [withDensity_apply _ hC,
        lintegral_finsetSum Finset.univ fun y _ ↦ measurable_actionDisintDensity Λ y]
      calc
        ∑ y : Fin d, ∫⁻ s in C, actionDisintDensity Λ y s ∂lebNNReal
            = ∑ y : Fin d, μ y C := Finset.sum_congr rfl fun y _ ↦ by
                rw [← withDensity_apply _ hC, hρ_wd y]
        _ = (Measure.sum μ) C := by rw [Measure.sum_apply _ hC, tsum_fintype]
        _ = lebNNReal C := by rw [hsum_μ]
    exact (withDensity_eq_iff_of_sigmaFinite
      (Finset.measurable_sum Finset.univ fun y _ ↦
        measurable_actionDisintDensity Λ y).aemeasurable
      measurable_const.aemeasurable).mp hwd_sum
  rw [← hμ_apply x hB, ← hρ_wd x, withDensity_apply _ hB]
  refine setLIntegral_congr_fun_ae hB ?_
  filter_upwards [hsum_ρ_ae] with s hs _
  have hne_top (y : Fin d) : actionDisintDensity Λ y s ≠ ⊤ := by
    intro htop
    have hle : actionDisintDensity Λ y s ≤ ∑ z : Fin d, actionDisintDensity Λ z s :=
      Finset.single_le_sum (f := fun z ↦ actionDisintDensity Λ z s) (fun _ _ ↦ bot_le)
        (Finset.mem_univ y)
    rw [htop, hs] at hle
    exact ENNReal.top_ne_one (top_unique hle).symm
  have hgood_s : (s : ℝ) ∈ actionDisintGood Λ := by
    change ∑ y : Fin d, (actionDisintDensity Λ y (s : ℝ).toNNReal).toReal = 1
    simp only [Real.toNNReal_coe]
    rw [← ENNReal.toReal_sum fun y _ ↦ hne_top y, hs, ENNReal.toReal_one]
  rw [probVec_actionDisint_of_mem Λ hgood_s x, Real.toNNReal_coe,
    ENNReal.ofReal_toReal (hne_top x)]

/-- Interval evaluation `Λ.real ({x} ×ˢ Set.Iic t) = ∫ s in 0..t, probVec (actionDisint Λ s) x`
whenever the second marginal of `Λ` equals `lebNNReal` (`lemchar` (a)). -/
theorem actionDisint_real_singleton_Iic [NeZero d] (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0))
    (hsnd : (Λ : Measure (Fin d × ℝ≥0)).snd = lebNNReal) (x : Fin d) (t : ℝ≥0) :
    (Λ : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) =
      ∫ s in (0 : ℝ)..(t : ℝ), probVec (actionDisint Λ s) x := by
  let f : ℝ≥0 → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (probVec (actionDisint Λ (s : ℝ)) x)
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp
      ((measurable_probVec x).comp ((measurable_actionDisint Λ).comp measurable_subtype_coe))
  have hpre : (Real.toNNReal ⁻¹' Set.Iic t) ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (t : ℝ) := by
    ext s; simp [Set.mem_Ioc, Set.mem_Iic, Real.toNNReal_le_iff_le_coe, and_comm]
  have h1 : (Λ : Measure (Fin d × ℝ≥0)) ({x} ×ˢ Set.Iic t) =
      ∫⁻ s in Set.Ioc (0 : ℝ) (t : ℝ), ENNReal.ofReal (probVec (actionDisint Λ s) x) ∂volume := by
    rw [actionDisint_apply_singleton_prod Λ hsnd x measurableSet_Iic, lebNNReal_def,
      setLIntegral_map measurableSet_Iic hf_meas measurable_real_toNNReal,
      Measure.restrict_restrict (measurable_real_toNNReal measurableSet_Iic), hpre]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [f, Real.coe_toNNReal s hs.1.le]
  have hint : IntegrableOn (fun s : ℝ ↦ probVec (actionDisint Λ s) x)
      (Set.Ioc (0 : ℝ) (t : ℝ)) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      ((measurable_probVec x).comp (measurable_actionDisint Λ)).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))]
      (fun s : ℝ ↦ probVec (actionDisint Λ s) x) :=
    Eventually.of_forall fun _ ↦ probVec_nonneg _ _
  rw [Measure.real, h1, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ probVec_nonneg _ _),
    intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]

/-- Bochner integration against a locally finite measure `Λ` with `Λ.snd = lebNNReal` for any
bounded measurable function `g` supported in `Set.univ ×ˢ Set.Iic T`. -/
theorem integral_of_snd_eq_lebNNReal [NeZero d] (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0))
    (hsnd : (Λ : Measure (Fin d × ℝ≥0)).snd = lebNNReal) {g : Fin d × ℝ≥0 → ℝ}
    (hg : Measurable g) {T : ℝ≥0} (hsupp : ∀ x : Fin d, ∀ s : ℝ≥0, T < s → g (x, s) = 0)
    {C : ℝ} (hC : ∀ p : Fin d × ℝ≥0, |g p| ≤ C) :
    ∫ p, g p ∂(Λ : Measure (Fin d × ℝ≥0)) =
      ∫ s in (0 : ℝ)..(T : ℝ),
        ∑ x : Fin d, probVec (actionDisint Λ s) x * g (x, s.toNNReal) := by
  have hcpt : IsCompact (Set.Iic T) := by
    have hEq : Set.Iic T = Set.Icc (0 : ℝ≥0) T := by ext s; simp
    rw [hEq]
    exact isCompact_Icc
  have hfin_set : (Λ : Measure (Fin d × ℝ≥0)) (Set.univ ×ˢ Set.Iic T) < ∞ :=
    (isCompact_univ.prod hcpt).measure_lt_top
  have hind : g = (Set.univ ×ˢ Set.Iic T).indicator g := by
    ext ⟨x, s⟩
    by_cases hs : s ≤ T
    · simp [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ x) (Set.mem_Iic.mpr hs))]
    · simp only [not_le] at hs
      have hnot : (x, s) ∉ (Set.univ : Set (Fin d)) ×ˢ Set.Iic T := by simp [hs]
      rw [Set.indicator_of_notMem hnot, hsupp x s hs]
  have hint_g : Integrable g (Λ : Measure (Fin d × ℝ≥0)) := by
    nth_rw 1 [hind]
    refine (IntegrableOn.of_bound hfin_set hg.aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact (hC p).trans (le_max_left _ _))).integrable_indicator
      (MeasurableSet.univ.prod measurableSet_Iic)
  let μx (x : Fin d) : Measure ℝ≥0 :=
    ((Λ : Measure (Fin d × ℝ≥0)).restrict ({x} ×ˢ Set.univ)).map Prod.snd
  have hμx_eq (x : Fin d) :
      μx x = lebNNReal.withDensity
        (fun s ↦ ENNReal.ofReal (probVec (actionDisint Λ (s : ℝ)) x)) := by
    refine Measure.ext fun B hB ↦ ?_
    have happly : μx x B = (Λ : Measure (Fin d × ℝ≥0)) ({x} ×ˢ B) := by
      dsimp only [μx]
      rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (hB.preimage measurable_snd)]
      congr 1; ext ⟨y, s⟩; simp [and_comm]
    rw [happly, actionDisint_apply_singleton_prod Λ hsnd x hB, withDensity_apply _ hB]
  have hint_prod (x : Fin d) : IntegrableOn g ({x} ×ˢ Set.Iic T) (Λ : Measure (Fin d × ℝ≥0)) :=
    hint_g.integrableOn
  have hsplit :
      ∫ p, g p ∂(Λ : Measure (Fin d × ℝ≥0)) =
        ∑ x : Fin d, ∫ s in Set.Iic T, g (x, s) ∂(μx x) := by
    nth_rw 1 [hind]
    rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Iic)]
    have huniv : (Set.univ : Set (Fin d)) ×ˢ Set.Iic T = ⋃ x : Fin d, ({x} ×ˢ Set.Iic T) := by
      ext ⟨x, s⟩; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun x : Fin d ↦ ({x} ×ˢ Set.Iic T)) := by
      intro x y hxy
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨z, s⟩ hz1 hz2
      exact hxy ((Set.mem_singleton_iff.mp hz1.1).symm.trans (Set.mem_singleton_iff.mp hz2.1))
    rw [huniv, integral_iUnion_fintype (fun _ ↦ (measurableSet_singleton _).prod measurableSet_Iic)
      hdisj hint_prod]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hres : μx x = ((Λ : Measure (Fin d × ℝ≥0)).restrict ({x} ×ˢ Set.univ)).map Prod.snd := rfl
    have hmap :
        ∫ s in Set.Iic T, g (x, s) ∂(μx x) =
          ∫ p in ({x} ×ˢ Set.univ) ∩ (Prod.snd ⁻¹' Set.Iic T), g (x, p.2)
            ∂(Λ : Measure (Fin d × ℝ≥0)) := by
      rw [hres, setIntegral_map (f := fun s ↦ g (x, s)) measurableSet_Iic
        (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        measurable_snd.aemeasurable, Measure.restrict_restrict (measurable_snd measurableSet_Iic)]
      simp only [Set.inter_comm]
    have heq_set : ({x} ×ˢ Set.univ) ∩ (Prod.snd ⁻¹' Set.Iic T) = {x} ×ˢ Set.Iic T := by
      ext ⟨y, s⟩; simp [and_comm]
    have hcongr_g :
        ∫ p in ({x} ×ˢ Set.Iic T), g p ∂(Λ : Measure (Fin d × ℝ≥0)) =
          ∫ p in ({x} ×ˢ Set.Iic T), g (x, p.2) ∂(Λ : Measure (Fin d × ℝ≥0)) := by
      refine setIntegral_congr_fun ((measurableSet_singleton x).prod measurableSet_Iic) ?_
      rintro ⟨y, s⟩ hy
      simp only [Set.mem_prod, Set.mem_singleton_iff] at hy
      dsimp only
      rw [hy.1]
    rw [hmap, heq_set, hcongr_g]
  have hterm (x : Fin d) :
      ∫ s in Set.Iic T, g (x, s) ∂(μx x) =
        ∫ s in (0 : ℝ)..(T : ℝ), probVec (actionDisint Λ s) x * g (x, s.toNNReal) := by
    rw [hμx_eq x]
    let w : ℝ≥0 → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (probVec (actionDisint Λ (s : ℝ)) x)
    have hw : Measurable w :=
      ENNReal.measurable_ofReal.comp ((measurable_probVec x).comp
        ((measurable_actionDisint Λ).comp measurable_subtype_coe))
    have hw_lt : ∀ᵐ s ∂lebNNReal, w s < ⊤ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [← integral_indicator measurableSet_Iic,
      integral_withDensity_eq_integral_toReal_smul hw hw_lt]
    have hfun : (fun s : ℝ≥0 ↦ (w s).toReal • Set.indicator (Set.Iic T) (fun s ↦ g (x, s)) s) =
        fun s : ℝ≥0 ↦ if s ≤ T then probVec (actionDisint Λ (s : ℝ)) x * g (x, s) else 0 := by
      ext s
      by_cases hs : s ≤ T
      · simp [w, hs, Set.indicator_of_mem,
          ENNReal.toReal_ofReal (probVec_nonneg _ _), smul_eq_mul]
      · simp [hs, Set.indicator_of_notMem]
    rw [hfun]
    have hm_f : Measurable (fun s : ℝ≥0 ↦
        if s ≤ T then probVec (actionDisint Λ (s : ℝ)) x * g (x, s) else 0) :=
      (((measurable_probVec x).comp ((measurable_actionDisint Λ).comp measurable_subtype_coe)).mul
        (hg.comp (measurable_const.prodMk measurable_id))).ite measurableSet_Iic measurable_const
    rw [integral_lebNNReal_of_support_Iic hm_f fun s hs ↦
      ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hs h).elim]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le (NNReal.coe_nonneg T)] at hs
    have hle : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    simp only [hle, ↓reduceIte, Real.coe_toNNReal s hs.1.le]
  have hint_sum (x : Fin d) :
      IntervalIntegrable (fun s : ℝ ↦ probVec (actionDisint Λ s) x * g (x, s.toNNReal))
        volume 0 (T : ℝ) := by
    refine intervalIntegrable_iff.mpr (IntegrableOn.of_bound measure_Ioc_lt_top ?_ (max C 0) ?_)
    · exact (((measurable_probVec x).comp (measurable_actionDisint Λ)).mul
        (hg.comp (measurable_const.prodMk measurable_real_toNNReal))).aestronglyMeasurable
    · refine Eventually.of_forall fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (probVec_nonneg _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (probVec_le_one _ _)).trans
        ((hC _).trans (le_max_left _ _))
  rw [hsplit]
  simp_rw [hterm]
  rw [intervalIntegral.integral_finsetSum fun x _ ↦ hint_sum x]

end Disintegration

end Papers.arxiv_2205_09291
