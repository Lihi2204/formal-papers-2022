module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Exact results for the order picking time distribution under return routing",
   arXiv:2207.12695, https://arxiv.org/abs/2207.12695, DOI:
   https://doi.org/10.1016/j.orl.2023.02.003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12695.Routing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Multinomial.Sampling

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Sub-Aisle Poisson Thinning, Order Statistics, and Fubini-Stieltjes Identities

This module establishes the Poisson-thinning joint law and mutual independence of the sub-aisle
item counts, furthest pick locations, and total pick times across all sub-aisles in a warehouse
block, together with conditional and unconditional order-statistic cumulative distribution functions
of `furthestPickLoc` and the `[0, 1]` Fubini-Stieltjes integration-by-parts and layer-cake formulas.

## Main declarations

* `Papers.arxiv_2207_12695.StoragePolicy.probSimplex`: simplex probability vector of
  sub-aisle selection weights `(S.prob i).toNNReal`.
* `Papers.arxiv_2207_12695.iIndepFun_subAisleTriple`,
  `Papers.arxiv_2207_12695.hasLaw_subAisleTriple`,
  `Papers.arxiv_2207_12695.hasLaw_subAisleCount`,
  `Papers.arxiv_2207_12695.iIndepFun_subAisleCount`,
  `Papers.arxiv_2207_12695.hasLaw_card_filter_subAisle_multinomial`: mutual independence and
  joint/marginal laws of `(subAisleCount, furthestPickLoc, subAislePickTimeSum)`.
* `Papers.arxiv_2207_12695.cond_furthestPickLoc_le`,
  `Papers.arxiv_2207_12695.prob_furthestPickLoc_le`: conditional $F_i(x)^n$ and
  unconditional $\exp(-\lambda p_i (1 - F_i(x)))$ cumulative distribution functions of $A_i$.
* `Papers.arxiv_2207_12695.rvLST_eq_exp_neg_add_integral_cdf`,
  `Papers.arxiv_2207_12695.integral_eq_integral_one_sub_cdf`: Fubini-Stieltjes integration
  by parts and layer-cake expectation for `[0, 1]`-valued random variables.

## Source correspondence

* Multinomial conditional counts and Poisson sub-aisle thinning: .
* Order-statistic CDF of furthest pick and Fubini-Stieltjes integration by parts:
  .

## Formalization Notes

None.
-/

public section

open Function MeasureTheory Measure Set Filter Convexity ProbabilityTheory
open scoped ENNReal NNReal Topology Nat ProbabilityTheory

namespace Papers.arxiv_2207_12695

/-! ### Sub-aisle Poisson thinning and mutual independence of sub-aisle triples -/

section PrivateThinningHelpers

private noncomputable def itemPointMeasure {ι Ω : Type*} [MeasurableSpace ι]
    (M : Ω → ℕ) (subAisle : ℕ → Ω → ι) (depth pickTime : ℕ → Ω → ℝ) (ω : Ω) :
    Measure ((ι × ℝ) × ℝ) :=
  ∑ m ∈ Finset.range (M ω), Measure.dirac ((subAisle m ω, depth m ω), pickTime m ω)

private def subAisleSlice {ι : Type*} (i : ι) : Set ((ι × ℝ) × ℝ) := ({i} ×ˢ Set.univ) ×ˢ Set.univ

private lemma measurableSet_subAisleSlice {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (i : ι) : MeasurableSet (subAisleSlice i) :=
  ((measurableSet_singleton i).prod MeasurableSet.univ).prod MeasurableSet.univ

private lemma pairwise_disjoint_subAisleSlice {ι : Type*} :
    Pairwise (Disjoint on (subAisleSlice (ι := ι))) := fun i j hij ↦
  Set.disjoint_left.mpr fun ⟨⟨k, _⟩, _⟩ h1 h2 ↦
    hij ((by simpa [subAisleSlice] using h1 : k = i).symm.trans (by simpa [subAisleSlice] using h2))

private noncomputable def measureTriple {ι : Type*} [MeasurableSpace ι]
    (i : ι) (ξ : Measure ((ι × ℝ) × ℝ)) : ℕ × ℝ × ℝ :=
  (⌊(ξ Set.univ).toNNReal⌋₊,
    (⨅ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ ξ (({i} ×ˢ Set.Ioi (q : ℝ)) ×ˢ Set.univ) = 0 then
      ENNReal.ofReal (q : ℝ) else 1).toReal, (∫⁻ z, ENNReal.ofReal z.2 ∂ξ).toReal)

private lemma measurable_measureTriple {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (i : ι) : Measurable (measureTriple i) := by
  have h1 : Measurable fun ξ : Measure ((ι × ℝ) × ℝ) ↦ ⌊(ξ Set.univ).toNNReal⌋₊ :=
    (by fun_prop : Measurable fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊).comp
      (Measure.measurable_coe MeasurableSet.univ)
  have hset (q : ℚ) : MeasurableSet (({i} ×ˢ Set.Ioi (q : ℝ)) ×ˢ Set.univ : Set ((ι × ℝ) × ℝ)) :=
    ((measurableSet_singleton i).prod measurableSet_Ioi).prod MeasurableSet.univ
  have h2 : Measurable fun ξ : Measure ((ι × ℝ) × ℝ) ↦
      (⨅ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ ξ (({i} ×ˢ Set.Ioi (q : ℝ)) ×ˢ Set.univ) = 0 then
        ENNReal.ofReal (q : ℝ) else 1).toReal := by
    refine ENNReal.measurable_toReal.comp (Measurable.iInf fun q ↦ ?_)
    by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1
    · simp only [hq.1, hq.2, true_and]
      exact measurable_const.ite
        ((measurableSet_singleton 0).preimage (Measure.measurable_coe (hset q))) measurable_const
    · convert measurable_const (a := (1 : ℝ≥0∞)) with ξ
      split_ifs with h; exacts [(hq ⟨h.1, h.2.1⟩).elim, rfl]
  exact h1.prodMk (h2.prodMk (ENNReal.measurable_toReal.comp
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp measurable_snd))))

private lemma inf_rat_eq_real {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (⨅ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ a ≤ (q : ℝ) then
      ENNReal.ofReal (q : ℝ) else 1).toReal = a := by
  let S := ⨅ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ a ≤ (q : ℝ) then ENNReal.ofReal (q : ℝ) else 1
  have hSle1 : S ≤ 1 := (iInf_le _ (1 : ℚ)).trans (by simp [ha1])
  have hSne_top : S ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hSle1
  apply le_antisymm
  · rw [← ENNReal.ofReal_le_ofReal_iff ha0, ENNReal.ofReal_toReal hSne_top]
    by_cases ha_eq : a = 1
    · subst ha_eq; simpa using hSle1
    · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
      by_cases hr1 : 1 ≤ r
      · exact hSle1.trans hr1
      · have hr_top : r ≠ ∞ := ne_top_of_lt (lt_of_not_ge hr1)
        obtain ⟨q, haq, hqr⟩ := exists_rat_btwn (lt_min
          ((ENNReal.ofReal_lt_iff_lt_toReal ha0 hr_top).mp hr) (lt_of_le_of_ne ha1 ha_eq))
        have hq0 : 0 ≤ (q : ℝ) := ha0.trans haq.le
        have hq1 : (q : ℝ) ≤ 1 := hqr.le.trans (min_le_right _ _)
        exact (iInf_le _ q).trans
          ((by simp [hq0, hq1, haq.le] : _ = ENNReal.ofReal (q : ℝ)).trans_le
            ((ENNReal.ofReal_le_ofReal (hqr.le.trans (min_le_left _ _))).trans_eq
              (ENNReal.ofReal_toReal hr_top)))
  · rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hSne_top]
    refine le_iInf fun q ↦ ?_
    split_ifs with h
    exacts [ENNReal.ofReal_le_ofReal h.2.2, (ENNReal.ofReal_le_ofReal ha1).trans (by simp)]

private lemma lintegral_finset_sum_measure' {α : Type*} [MeasurableSpace α]
    (s : Finset ℕ) (μ : ℕ → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ m ∈ s, μ m) = ∑ m ∈ s, ∫⁻ x, f x ∂(μ m) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma measureTriple_restrict_eq {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {depth pickTime : ℕ → Ω → ℝ}
    {ω : Ω} (hd : ∀ m, depth m ω ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ m, 0 ≤ pickTime m ω) (i : ι) :
    measureTriple i ((itemPointMeasure M subAisle depth pickTime ω).restrict (subAisleSlice i)) =
      (subAisleCount M subAisle i ω, furthestPickLoc M subAisle depth i ω,
        subAislePickTimeSum M subAisle pickTime i ω) := by
  classical
  let ξ := (itemPointMeasure M subAisle depth pickTime ω).restrict (subAisleSlice i)
  have hslice_mem (m : ℕ) :
      ((subAisle m ω, depth m ω), pickTime m ω) ∈ subAisleSlice i ↔ subAisle m ω = i := by
    simp [subAisleSlice]
  have hmass : ξ Set.univ = (subAisleCount M subAisle i ω : ℝ≥0∞) := by
    dsimp [ξ, itemPointMeasure]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, sum_apply, subAisleCount_def,
      pickIndices_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Measure.dirac_apply' _ (measurableSet_subAisleSlice i), Set.indicator_apply, hslice_mem]
    split_ifs <;> simp
  have h1 : ⌊(ξ Set.univ).toNNReal⌋₊ = subAisleCount M subAisle i ω := by simp [hmass]
  have hmeas_q (q : ℚ) :
      MeasurableSet (({i} ×ˢ Set.Ioi (q : ℝ)) ×ˢ Set.univ : Set ((ι × ℝ) × ℝ)) :=
    ((measurableSet_singleton i).prod measurableSet_Ioi).prod MeasurableSet.univ
  have hzero_iff (q : ℚ) (hq0 : 0 ≤ (q : ℝ)) :
      ξ (({i} ×ˢ Set.Ioi (q : ℝ)) ×ˢ Set.univ) = 0 ↔
        furthestPickLoc M subAisle depth i ω ≤ (q : ℝ) := by
    dsimp [ξ, itemPointMeasure]
    rw [Measure.restrict_apply (hmeas_q q), Set.inter_eq_left.mpr (fun ⟨⟨_, _⟩, _⟩ h ↦ by
        simp only [subAisleSlice, mem_prod, mem_singleton_iff, mem_Ioi, mem_univ, and_true] at h ⊢
        exact h.1), sum_apply, Finset.sum_eq_zero_iff, furthestPickLoc_le_iff hq0]
    refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
    · have ⟨hmlt, hmi⟩ := mem_pickIndices_iff.mp hm
      have hm0 := h m (Finset.mem_range.mpr hmlt)
      rw [Measure.dirac_apply' _ (hmeas_q q), Set.indicator_apply] at hm0
      by_contra! hgt
      simp [show ((subAisle m ω, depth m ω), pickTime m ω) ∈
        ({i} ×ˢ Set.Ioi (q : ℝ)) ×ˢ Set.univ by simp [hmi, hgt]] at hm0
    · rw [Measure.dirac_apply' _ (hmeas_q q), Set.indicator_apply]; split_ifs with hmem
      · simp only [mem_prod, mem_singleton_iff, mem_Ioi, mem_univ, and_true] at hmem
        exact (not_lt_of_ge
          (h m (mem_pickIndices_iff.mpr ⟨Finset.mem_range.mp hm, hmem.1⟩)) hmem.2).elim
      · rfl
  have h2 : (⨅ q : ℚ,
      if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ ξ (({i} ×ˢ Set.Ioi (q : ℝ)) ×ˢ Set.univ) = 0 then
        ENNReal.ofReal (q : ℝ) else 1).toReal = furthestPickLoc M subAisle depth i ω := by
    rw [show (fun q : ℚ ↦
        if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ ξ (({i} ×ˢ Set.Ioi (q : ℝ)) ×ˢ Set.univ) = 0 then
          ENNReal.ofReal (q : ℝ) else 1) = fun q : ℚ ↦
        if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ furthestPickLoc M subAisle depth i ω ≤ (q : ℝ) then
          ENNReal.ofReal (q : ℝ) else 1 by
      ext q; by_cases hq0 : 0 ≤ (q : ℝ) <;> simp [hq0, hzero_iff]]
    exact inf_rat_eq_real (furthestPickLoc_nonneg M subAisle depth i ω)
      (furthestPickLoc_le_one fun m _ ↦ (hd m).2)
  have h3 : (∫⁻ z, ENNReal.ofReal z.2 ∂ξ).toReal = subAislePickTimeSum M subAisle pickTime i ω := by
    have hf : Measurable fun z : (ι × ℝ) × ℝ ↦ ENNReal.ofReal z.2 :=
      ENNReal.measurable_ofReal.comp measurable_snd
    dsimp [ξ, itemPointMeasure]
    rw [← lintegral_indicator (measurableSet_subAisleSlice i), lintegral_finset_sum_measure',
      show (∑ m ∈ Finset.range (M ω),
        ∫⁻ z, (subAisleSlice i).indicator (fun z : (ι × ℝ) × ℝ ↦ ENNReal.ofReal z.2) z
          ∂Measure.dirac ((subAisle m ω, depth m ω), pickTime m ω)) =
        ENNReal.ofReal (subAislePickTimeSum M subAisle pickTime i ω) by
      rw [subAislePickTimeSum_def, pickIndices_def, Finset.sum_filter,
        ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by split_ifs; exacts [hp m, le_rfl]]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [lintegral_dirac' _ (hf.indicator (measurableSet_subAisleSlice i)),
        Set.indicator_apply, hslice_mem]
      split_ifs <;> simp, ENNReal.toReal_ofReal (subAislePickTimeSum_nonneg fun m _ ↦ hp m)]
  exact Prod.ext h1 (Prod.ext h2 h3)

private lemma measureTriple_sum_dirac_prod {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (i : ι) (n : ℕ) (z : ℕ → ℝ × ℝ)
    (hd : ∀ m, (z m).1 ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ m, 0 ≤ (z m).2) :
    measureTriple i (∑ m ∈ Finset.range n, Measure.dirac ((i, (z m).1), (z m).2)) =
      (n, (Finset.range n).fold max 0 (fun m ↦ (z m).1), ∑ m ∈ Finset.range n, (z m).2) := by
  classical
  let M' : Unit → ℕ := fun _ ↦ n
  let subAisle' : ℕ → Unit → ι := fun _ _ ↦ i
  have hrest : (itemPointMeasure M' subAisle' (fun m _ ↦ (z m).1) (fun m _ ↦ (z m).2) ()).restrict
      (subAisleSlice i) = ∑ m ∈ Finset.range n, Measure.dirac ((i, (z m).1), (z m).2) := by
    refine Measure.restrict_eq_self_of_ae_mem ?_; rw [ae_iff]
    change (itemPointMeasure M' subAisle' (fun m _ ↦ (z m).1) (fun m _ ↦ (z m).2) ())
      (subAisleSlice i)ᶜ = 0
    rw [itemPointMeasure, sum_apply, Finset.sum_eq_zero_iff]; intro m _
    rw [Measure.dirac_apply' _ (measurableSet_subAisleSlice i).compl]
    simp [subAisleSlice, subAisle']
  have h := measureTriple_restrict_eq (M := M') (subAisle := subAisle') (depth := fun m _ ↦ (z m).1)
    (pickTime := fun m _ ↦ (z m).2) (ω := ()) (fun m ↦ hd m) (fun m ↦ hp m) i
  rwa [hrest, subAisleCount_def, furthestPickLoc_def, subAislePickTimeSum_def,
    show pickIndices M' subAisle' i () = Finset.range n by
      ext m; simp [pickIndices_def, M', subAisle'],
    Finset.card_range] at h

private lemma restrict_itemLocMeasure_prod_slice {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (lam : ℝ) (hlam : 0 ≤ lam) (S : StoragePolicy ι)
    (μP : Measure ℝ) [IsProbabilityMeasure μP] (i : ι) :
    (((lam.toNNReal : ℝ≥0∞) • (S.itemLocMeasure.prod μP)).restrict (subAisleSlice i)) =
      ((lam * S.prob i).toNNReal : ℝ≥0∞) • (((Measure.dirac i).prod (S.locLaw i)).prod μP) := by
  have _ : IsFiniteMeasure ((lam.toNNReal : ℝ≥0∞) • (S.itemLocMeasure.prod μP)) :=
    (S.itemLocMeasure.prod μP).smul_finite ENNReal.coe_ne_top
  refine Measure.ext_prod₃_iff'.mpr fun {s t u} hs ht hu ↦ ?_
  have hinter : ((s ×ˢ t) ×ˢ u) ∩ subAisleSlice i = ((s ∩ {i}) ×ˢ t) ×ˢ u := by
    ext ⟨⟨j, x⟩, p⟩; simp [subAisleSlice]; tauto
  rw [Measure.restrict_apply ((hs.prod ht).prod hu), hinter, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, prod_prod, prod_prod, prod_prod,
    show (lam.toNNReal : ℝ≥0∞) = ENNReal.ofReal lam from rfl,
    show ((lam * S.prob i).toNNReal : ℝ≥0∞) = ENNReal.ofReal lam * ENNReal.ofReal (S.prob i) from
      ENNReal.ofReal_mul hlam]
  by_cases hi : i ∈ s
  · rw [show s ∩ {i} = {i} by ext j; simp [hi], S.itemLocMeasure_singleton_prod i t,
      Measure.dirac_apply' i hs]; simp [hi, mul_assoc]
  · rw [show s ∩ {i} = ∅ by ext j; simp [hi], Measure.dirac_apply' i hs]; simp [hi]

private lemma hasLaw_itemPointMeasure {ι Ω : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSpace Ω] {lam : ℝ} {S : StoragePolicy ι} {μP : Measure ℝ}
    {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) :
    HasLaw (itemPointMeasure M subAisle depth pickTime)
      (TauCeti.Probability.finitePoissonLaw lam.toNNReal (S.itemLocMeasure.prod μP)) P := by
  have _ : IsProbabilityMeasure P := h.isProb
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  have hX_meas : AEMeasurable (fun ω m ↦ ((subAisle m ω, depth m ω), pickTime m ω)) P :=
    aemeasurable_items h
  have hpair_meas := h.hasLaw_orderSize.aemeasurable.prodMk hX_meas
  let sumDirac (p : ℕ × (ℕ → (ι × ℝ) × ℝ)) : Measure ((ι × ℝ) × ℝ) :=
    ∑ m ∈ Finset.range p.1, Measure.dirac (p.2 m)
  have hm : Measurable sumDirac := measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun m _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply m)
  have hcomp : itemPointMeasure M subAisle depth pickTime =
      sumDirac ∘ (fun ω ↦ (M ω, fun m ↦ ((subAisle m ω, depth m ω), pickTime m ω))) := rfl
  refine ⟨hcomp ▸ hm.comp_aemeasurable hpair_meas, ?_⟩
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hpair_meas,
    h.indep_orderSize_items.map_prod_eq_prod_map_map h.hasLaw_orderSize.aemeasurable hX_meas,
    h.hasLaw_orderSize.map_eq, h.iIndep_items.map_fun_eq_infinitePi_map₀ hX_meas]
  simp_rw [fun m ↦ (h.hasLaw_item m).map_eq]
  rw [TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi]

private lemma isPoissonRandomMeasure_itemPointMeasure {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSpace Ω] {lam : ℝ} {S : StoragePolicy ι} {μP : Measure ℝ}
    {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) :
    ∃ Ξ : Ω → Measure ((ι × ℝ) × ℝ),
      Ξ =ᵐ[P] itemPointMeasure M subAisle depth pickTime ∧
      TauCeti.Probability.IsPoissonRandomMeasure P Ξ
        ((lam.toNNReal : ℝ≥0∞) • (S.itemLocMeasure.prod μP)) := by
  have _ : IsProbabilityMeasure P := h.isProb
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  have hlaw := hasLaw_itemPointMeasure h
  refine ⟨hlaw.aemeasurable.mk _, hlaw.aemeasurable.ae_eq_mk.symm,
    (TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw lam.toNNReal
      (S.itemLocMeasure.prod μP)).of_identDistrib hlaw.aemeasurable.measurable_mk
      ⟨measurable_id.aemeasurable, hlaw.aemeasurable.measurable_mk.aemeasurable, ?_⟩⟩
  rw [Measure.map_id, ← Measure.map_congr hlaw.aemeasurable.ae_eq_mk, hlaw.map_eq]

end PrivateThinningHelpers

/-- Simplex probability vector of sub-aisle selection weights `(S.prob i).toNNReal` associated to
a `StoragePolicy`. -/
noncomputable def StoragePolicy.probSimplex {ι : Type*} [Fintype ι]
    (S : StoragePolicy ι) : StdSimplex ℝ≥0 ι where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ (S.prob i).toNNReal
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective; push_cast
    simp [Real.coe_toNNReal _ (S.prob_nonneg _), S.sum_prob]

@[simp, grind =]
theorem StoragePolicy.probSimplex_weights_apply {ι : Type*} [Fintype ι]
    (S : StoragePolicy ι) (i : ι) :
    S.probSimplex.weights i = (S.prob i).toNNReal := by simp [StoragePolicy.probSimplex]

section SubAisleThinning

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Ω] {lam : ℝ} {S : StoragePolicy ι} {μP : Measure ℝ}
  {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

/-- Under `IsOrderArrivalProcess`, the sub-aisle triples `(subAisleCount, furthestPickLoc,
subAislePickTimeSum)` are mutually independent across all sub-aisles `i : ι`. -/
theorem iIndepFun_subAisleTriple
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) :
    iIndepFun (fun i ω ↦
      (subAisleCount M subAisle i ω, furthestPickLoc M subAisle depth i ω,
        subAislePickTimeSum M subAisle pickTime i ω)) P := by
  obtain ⟨Ξ, hΞ_ae, hΞ_prm⟩ := isPoissonRandomMeasure_itemPointMeasure h
  have hind := (hΞ_prm.iIndepFun_restrict measurableSet_subAisleSlice
    pairwise_disjoint_subAisleSlice).comp measureTriple measurable_measureTriple
  refine hind.congr fun i ↦ ?_
  filter_upwards [hΞ_ae, ae_forall_depth_mem_Icc h, ae_forall_pickTime_nonneg h] with ω hΞ hd hp
  simp only [Function.comp_apply, hΞ]
  exact measureTriple_restrict_eq hd hp i

/-- Under `IsOrderArrivalProcess`, the sub-aisle triple `(subAisleCount, furthestPickLoc,
subAislePickTimeSum)` in sub-aisle `i` has the joint law of a $\mathrm{Poisson}(\lambda p_i)$
count paired with the fold-maximum depth and sum of pick times of an independent i.i.d. sequence
drawn from `S.locLaw i × μP`. -/
theorem hasLaw_subAisleTriple
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) :
    HasLaw (fun ω ↦
      (subAisleCount M subAisle i ω, furthestPickLoc M subAisle depth i ω,
        subAislePickTimeSum M subAisle pickTime i ω))
      (((poissonMeasure (lam * S.prob i).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ ↦ (S.locLaw i).prod μP)).map
        (fun z : ℕ × (ℕ → ℝ × ℝ) ↦
          (z.1, (Finset.range z.1).fold max 0 (fun m ↦ (z.2 m).1),
            ∑ m ∈ Finset.range z.1, (z.2 m).2))) P := by
  have _ : IsProbabilityMeasure P := h.isProb
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  obtain ⟨Ξ, hΞ_ae, hΞ_prm⟩ := isPoissonRandomMeasure_itemPointMeasure h
  let r := (lam * S.prob i).toNNReal
  let Q : Measure ((ι × ℝ) × ℝ) := ((Measure.dirac i).prod (S.locLaw i)).prod μP
  have hΞ_rest : TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (Ξ ω).restrict (subAisleSlice i)) ((r : ℝ≥0∞) • Q) := by
    simpa only [restrict_itemLocMeasure_prod_slice lam h.lam_nonneg S μP i] using
      hΞ_prm.restrict (measurableSet_subAisleSlice i)
  have hid := hΞ_rest.identDistrib (TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw r Q)
  have hlaw_trip : HasLaw (fun ω ↦ (subAisleCount M subAisle i ω,
      furthestPickLoc M subAisle depth i ω, subAislePickTimeSum M subAisle pickTime i ω))
      ((TauCeti.Probability.finitePoissonLaw r Q).map (measureTriple i)) P :=
    (HasLaw.mk ((measurable_measureTriple i).comp_aemeasurable hΞ_rest.measurable.aemeasurable)
      (hid.comp (measurable_measureTriple i)).map_eq).congr (by
      filter_upwards [hΞ_ae, ae_forall_depth_mem_Icc h, ae_forall_pickTime_nonneg h] with ω hΞ hd hp
      dsimp [Function.comp]; rw [hΞ, measureTriple_restrict_eq hd hp i])
  refine ⟨hlaw_trip.aemeasurable, ?_⟩; rw [hlaw_trip.map_eq]
  let ν := Measure.infinitePi fun _ : ℕ ↦ (S.locLaw i).prod μP
  let emb : ℝ × ℝ → (ι × ℝ) × ℝ := fun y ↦ ((i, y.1), y.2)
  have hemb : Measurable emb := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hmap_emb : ((S.locLaw i).prod μP).map emb = Q :=
    Measure.ext_prod₃_iff'.mpr fun {s t u} hs ht hu ↦ by
      rw [Measure.map_apply hemb ((hs.prod ht).prod hu), prod_prod, prod_prod,
        Measure.dirac_apply' i hs]
      by_cases hi : i ∈ s
      · rw [show emb ⁻¹' ((s ×ˢ t) ×ˢ u) = t ×ˢ u by ext ⟨x, p⟩; simp [emb, hi]]
        simp [hi, prod_prod]
      · rw [show emb ⁻¹' ((s ×ˢ t) ×ˢ u) = ∅ by ext ⟨x, p⟩; simp [emb, hi]]; simp [hi]
  have hsum_meas : Measurable fun p : ℕ × (ℕ → (ι × ℝ) × ℝ) ↦
      ∑ m ∈ Finset.range p.1, Measure.dirac (p.2 m) :=
    measurable_from_prod_countable_right fun n ↦ Finset.measurable_sum (Finset.range n) fun m _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply m)
  have hpi_emb : ν.map (fun z m ↦ emb (z m)) = Measure.infinitePi fun _ : ℕ ↦ Q := by
    simpa only [hmap_emb] using
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ (S.locLaw i).prod μP) (fun _ ↦ hemb)
  let prodEmb (p : ℕ × (ℕ → ℝ × ℝ)) : ℕ × (ℕ → (ι × ℝ) × ℝ) := (p.1, fun m ↦ emb (p.2 m))
  have hprodEmb_meas : Measurable prodEmb := measurable_fst.prodMk (measurable_pi_iff.mpr fun m ↦
    hemb.comp ((measurable_pi_apply m).comp measurable_snd))
  have hprod_emb : ((poissonMeasure r).prod ν).map prodEmb =
      (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q) := by
    have hp := (Measure.map_prod_map (poissonMeasure r) ν measurable_id
      (measurable_pi_iff.mpr fun m ↦ hemb.comp (measurable_pi_apply m))).symm
    simp only [Measure.map_id, Function.comp_def, hpi_emb] at hp
    rwa [show (Prod.map (id : ℕ → ℕ) fun x : ℕ → ℝ × ℝ ↦ fun m ↦ emb (x m)) = prodEmb by
      funext ⟨n, z⟩; rfl] at hp
  rw [TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi, ← hprod_emb,
    Measure.map_map (measurable_measureTriple i) hsum_meas,
    Measure.map_map ((measurable_measureTriple i).comp hsum_meas) hprodEmb_meas]
  refine Measure.map_congr ?_
  have hd_one (m : ℕ) : ∀ᵐ z ∂ν, (z m).1 ∈ Set.Icc (0 : ℝ) 1 :=
    (((measurePreserving_fst (μ := S.locLaw i) (ν := μP)).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (S.locLaw i).prod μP) m)).hasLaw.ae_iff
      isClosed_Icc.measurableSet.mem).mpr (S.ae_mem_Icc_locLaw i)
  have hp_one (m : ℕ) : ∀ᵐ z ∂ν, 0 ≤ (z m).2 :=
    (((measurePreserving_snd (μ := S.locLaw i) (ν := μP)).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (S.locLaw i).prod μP) m)).hasLaw.ae_iff
      isClosed_Ici.measurableSet.mem).mpr
      ((mem_ae_iff_prob_eq_one isClosed_Ici.measurableSet).mpr h.pick_Ici)
  filter_upwards [((measurePreserving_snd (μ := poissonMeasure r) (ν := ν)).hasLaw.ae_iff
    ((Measurable.forall fun m ↦ isClosed_Icc.measurableSet.mem.comp
      (measurable_fst.comp (measurable_pi_apply m))).and
      (Measurable.forall fun m ↦ isClosed_Ici.measurableSet.mem.comp
        (measurable_snd.comp (measurable_pi_apply m))))).mpr
    ((ae_all_iff.mpr hd_one).and (ae_all_iff.mpr hp_one))] with ⟨n, z⟩ ⟨hd, hp⟩
  exact measureTriple_sum_dirac_prod i n z hd hp

/-- Under `IsOrderArrivalProcess`, the sub-aisle pick counts `subAisleCount M subAisle i` are
mutually independent across `i : ι`. -/
theorem iIndepFun_subAisleCount
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) :
    iIndepFun (fun i ω ↦ subAisleCount M subAisle i ω) P :=
  (iIndepFun_subAisleTriple h).comp (fun _ z ↦ z.1) (fun _ ↦ measurable_fst)

private lemma measurable_subAisleTripleMap :
    Measurable fun z : ℕ × (ℕ → ℝ × ℝ) ↦
      (z.1, (Finset.range z.1).fold max 0 (fun m ↦ (z.2 m).1), ∑ m ∈ Finset.range z.1, (z.2 m).2) :=
  measurable_from_prod_countable_right fun n ↦ measurable_const.prodMk (Measurable.prodMk
    (by induction n with
      | zero => simp [measurable_const]
      | succ n ih =>
        exact (show (fun x : ℕ → ℝ × ℝ ↦ (Finset.range (n + 1)).fold max 0 (fun m ↦ (x m).1)) =
            fun x ↦ max (x n).1 ((Finset.range n).fold max 0 (fun m ↦ (x m).1)) by
            ext x; rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]) ▸
          (measurable_fst.comp (measurable_pi_apply n)).max ih)
    (Finset.measurable_sum (Finset.range n) fun m _ ↦ measurable_snd.comp (measurable_pi_apply m)))

/-- Under `IsOrderArrivalProcess`, the sub-aisle pick count `subAisleCount M subAisle i` follows
a Poisson distribution with parameter `(lam * S.prob i).toNNReal`. -/
theorem hasLaw_subAisleCount
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) :
    HasLaw (subAisleCount M subAisle i) (poissonMeasure (lam * S.prob i).toNNReal) P := by
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  have hcomp := (hasLaw_map (X := Prod.fst) measurable_fst.aemeasurable).fun_comp
    (hasLaw_subAisleTriple h i)
  rwa [Measure.map_map measurable_fst measurable_subAisleTripleMap,
    show (Prod.fst ∘ fun z : ℕ × (ℕ → ℝ × ℝ) ↦
        (z.1, (Finset.range z.1).fold max 0 (fun m ↦ (z.2 m).1),
          ∑ m ∈ Finset.range z.1, (z.2 m).2)) = Prod.fst from rfl,
    (measurePreserving_fst (μ := poissonMeasure (lam * S.prob i).toNNReal)
      (ν := Measure.infinitePi fun _ : ℕ ↦ (S.locLaw i).prod μP)).map_eq] at hcomp

/-- Probability mass function of `subAisleCount M subAisle i`:
$\mathbb{P}(N_i = n) = \exp(-\lambda p_i) (\lambda p_i)^n / n!$. -/
theorem prob_subAisleCount_eq
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) (n : ℕ) :
    P.real {ω | subAisleCount M subAisle i ω = n} =
      Real.exp (-(lam * S.prob i)) * (lam * S.prob i) ^ n / n ! := by
  rw [(hasLaw_subAisleCount h i).measureReal_eq (measurableSet_singleton n)]
  change (poissonMeasure (lam * S.prob i).toNNReal).real {n} = _
  rw [poissonMeasure_real_singleton,
    Real.coe_toNNReal _ (mul_nonneg h.lam_nonneg (S.prob_nonneg i))]

/-- Probability that sub-aisle `i` has zero picks equals $\exp(-\lambda p_i)$. -/
theorem prob_subAisleCount_eq_zero
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (i : ι) :
    P.real {ω | subAisleCount M subAisle i ω = 0} = Real.exp (-(lam * S.prob i)) := by
  simpa using prob_subAisleCount_eq h i 0

/-- Fixed-sample-size multinomial count law: the vector of sub-aisle item counts among the first
`n` items follows `TauCeti.Probability.multinomialMeasure n S.probSimplex`. -/
theorem hasLaw_card_filter_subAisle_multinomial
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (n : ℕ) :
    HasLaw (fun ω i ↦ ((Finset.range n).filter (fun m ↦ subAisle m ω = i)).card)
      (TauCeti.Probability.multinomialMeasure n S.probSimplex) P := by
  have hind : iIndepFun subAisle P :=
    h.iIndep_items.comp (fun _ z ↦ z.1.1) (fun _ ↦ measurable_fst.comp measurable_fst)
  have hcat_eq : TauCeti.Probability.categoricalMeasure S.probSimplex =
      S.itemLocMeasure.map Prod.fst := Measure.ext_of_singleton fun i ↦ by
    rw [TauCeti.Probability.categoricalMeasure_singleton, S.map_fst_itemLocMeasure_singleton,
      S.probSimplex_weights_apply]; rfl
  simpa only [Finset.card_range] using hind.hasLaw_card_filter_multinomialMeasure
    (fun m ↦ hcat_eq ▸ hasLaw_subAisle h m) (Finset.range n)

end SubAisleThinning

/-! ### Order-statistic conditional and unconditional CDF of `furthestPickLoc` -/

section FurthestPickCDF

private lemma infinitePi_forall_fst_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (n : ℕ) (x : ℝ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ.prod ν) {z : ℕ → ℝ × ℝ | ∀ m < n, (z m).1 ≤ x} =
      (μ (Set.Iic x)) ^ n := by
  rw [show {z : ℕ → ℝ × ℝ | ∀ m < n, (z m).1 ≤ x} =
      Set.pi (Finset.range n : Set ℕ) (fun _ ↦ Set.Iic x ×ˢ Set.univ) by ext z; simp [Set.mem_pi],
    Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_Iic.prod MeasurableSet.univ]
  simp [prod_prod, Finset.prod_const, Finset.card_range]

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [MeasurableSpace Ω] {lam : ℝ} {S : StoragePolicy ι} {μP : Measure ℝ}
  {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

private lemma prob_subAisleCount_eq_and_furthestPickLoc_le
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : ι) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P ({ω | subAisleCount M subAisle i ω = n} ∩
        {ω | furthestPickLoc M subAisle depth i ω ≤ x}) =
      poissonMeasure (lam * S.prob i).toNNReal {n} * ENNReal.ofReal (S.locCDF i x) ^ n := by
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  have htrip := hasLaw_subAisleTriple h i
  have hE : MeasurableSet {t : ℕ × ℝ × ℝ | t.1 = n ∧ t.2.1 ≤ x} :=
    ((measurableSet_singleton n).preimage measurable_fst).inter
      (measurableSet_Iic.preimage (measurable_fst.comp measurable_snd))
  have hinter : ({ω | subAisleCount M subAisle i ω = n} ∩
      {ω | furthestPickLoc M subAisle depth i ω ≤ x}) =
      {ω | (subAisleCount M subAisle i ω, furthestPickLoc M subAisle depth i ω,
        subAislePickTimeSum M subAisle pickTime i ω).1 = n ∧
        (subAisleCount M subAisle i ω, furthestPickLoc M subAisle depth i ω,
          subAislePickTimeSum M subAisle pickTime i ω).2.1 ≤ x} := rfl
  rw [hinter, htrip.measure_eq (p := fun t : ℕ × ℝ × ℝ ↦ t.1 = n ∧ t.2.1 ≤ x) hE,
    Measure.map_apply measurable_subAisleTripleMap hE,
    show (fun z : ℕ × (ℕ → ℝ × ℝ) ↦
        (z.1, (Finset.range z.1).fold max 0 (fun m ↦ (z.2 m).1),
          ∑ m ∈ Finset.range z.1, (z.2 m).2)) ⁻¹' {t : ℕ × ℝ × ℝ | t.1 = n ∧ t.2.1 ≤ x} =
        ({n} : Set ℕ) ×ˢ {z : ℕ → ℝ × ℝ | ∀ m < n, (z m).1 ≤ x} by
      ext ⟨m, z⟩
      simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_singleton_iff, Finset.fold_max_le,
        Finset.mem_range]
      exact ⟨fun ⟨h1, _, hz⟩ ↦ ⟨h1, h1 ▸ hz⟩, fun ⟨h1, hz⟩ ↦ ⟨h1, hx, h1.symm ▸ hz⟩⟩,
    prod_prod, infinitePi_forall_fst_le, S.ofReal_locCDF i x]

/-- Conditional cumulative distribution function of `furthestPickLoc` given `subAisleCount = n`:
$\mathbb{P}(A_i \le x \mid N_i = n) = F_i(x)^n$ for `0 < lam`, `0 < S.prob i`, and `0 ≤ x`. -/
theorem cond_furthestPickLoc_le
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : ι) (n : ℕ) (x : ℝ) (hlam : 0 < lam) (hpi : 0 < S.prob i) (hx : 0 ≤ x) :
    (P[|{ω | subAisleCount M subAisle i ω = n}]).real
        {ω | furthestPickLoc M subAisle depth i ω ≤ x} = (S.locCDF i x) ^ n := by
  have hS_null : NullMeasurableSet {ω | subAisleCount M subAisle i ω = n} P :=
    (aemeasurable_subAisleCount h i).nullMeasurable (measurableSet_singleton n)
  have hPS : P {ω | subAisleCount M subAisle i ω = n} =
      poissonMeasure (lam * S.prob i).toNNReal {n} :=
    (hasLaw_subAisleCount h i).measure_eq (measurableSet_singleton n)
  have hpn_ne_zero : poissonMeasure (lam * S.prob i).toNNReal {n} ≠ 0 :=
    (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ n).mpr
      (Or.inl (Real.toNNReal_pos.mpr (mul_pos hlam hpi)).ne')
  rw [measureReal_def, ProbabilityTheory.cond, smul_apply, Measure.restrict_apply₀' hS_null,
    Set.inter_comm, smul_eq_mul, hPS, prob_subAisleCount_eq_and_furthestPickLoc_le h i n hx,
    ← mul_assoc, ENNReal.inv_mul_cancel hpn_ne_zero (measure_ne_top _ _),
    one_mul, ← ENNReal.ofReal_pow (S.locCDF_nonneg i x),
    ENNReal.toReal_ofReal (pow_nonneg (S.locCDF_nonneg i x) n)]

/-- Unconditional cumulative distribution function of `furthestPickLoc`:
$\mathbb{P}(A_i \le x) = \exp(-\lambda p_i (1 - F_i(x)))$ for `0 ≤ x`. -/
theorem prob_furthestPickLoc_le
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (i : ι) (x : ℝ) (hx : 0 ≤ x) :
    P.real {ω | furthestPickLoc M subAisle depth i ω ≤ x} =
      Real.exp (-(lam * S.prob i) * (1 - S.locCDF i x)) := by
  let r := (lam * S.prob i).toNNReal
  let B := {ω | furthestPickLoc M subAisle depth i ω ≤ x}
  let Sn (n : ℕ) := {ω | subAisleCount M subAisle i ω = n} ∩ B
  have hSn_null (n : ℕ) : NullMeasurableSet (Sn n) P :=
    ((aemeasurable_subAisleCount h i).nullMeasurable (measurableSet_singleton n)).inter
      ((aemeasurable_furthestPickLoc h i).nullMeasurable measurableSet_Iic)
  have hdisj : Pairwise (AEDisjoint P on Sn) := fun _ _ hmn ↦
    Disjoint.aedisjoint (Set.disjoint_left.mpr fun _ hm hn ↦ hmn (hm.1.symm.trans hn.1))
  rw [measureReal_def]
  change (P B).toReal = _
  rw [show B = ⋃ n : ℕ, Sn n by ext ω; simp [Sn, B], measure_iUnion₀ hdisj hSn_null]
  have hterm (n : ℕ) : P (Sn n) =
      ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! * (S.locCDF i x) ^ n) := by
    rw [prob_subAisleCount_eq_and_furthestPickLoc_le h i n hx,
      poissonMeasure_singleton, ← ENNReal.ofReal_pow (S.locCDF_nonneg i x),
      ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm]
  have hsum := TauCeti.Probability.hasSum_pow_poissonMeasure r (S.locCDF i x)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (by positivity) (pow_nonneg (S.locCDF_nonneg i x) n)) hsum.summable,
    hsum.tsum_eq, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    Real.coe_toNNReal _ (mul_nonneg h.lam_nonneg (S.prob_nonneg i))]
  congr 1; ring

end FurthestPickCDF

/-! ### Fubini-Stieltjes integration by parts and layer-cake expectation -/

section FubiniStieltjes

private lemma exp_neg_mul_sub_exp_neg_eq_setIntegral {s y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (-s * y) - Real.exp (-s) =
      s * ∫ x in Set.Icc 0 1, if y ≤ x then Real.exp (-s * x) else 0 := by
  have hderiv : ∀ x ∈ Set.uIcc y 1,
      HasDerivAt (fun t ↦ -Real.exp (-s * t)) (s * Real.exp (-s * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ -s * t) (-s) x := by simpa using (hasDerivAt_id x).const_mul (-s)
    convert h1.exp.neg using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Continuous.mul continuous_const
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable y 1)
  simp only [mul_one, sub_neg_eq_add] at hftc
  have hrw : ∫ x in y..1, s * Real.exp (-s * x) =
      s * ∫ x in Set.Icc 0 1, if y ≤ x then Real.exp (-s * x) else 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hy1,
      ← integral_Icc_eq_integral_Ioc]
    congr 1
    rw [← Set.inter_eq_right.mpr (Set.Icc_subset_Icc_left hy0),
      ← setIntegral_indicator (measurableSet_Icc : MeasurableSet (Set.Icc y 1))]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    by_cases hyx : y ≤ x
    · simp [hyx, show x ∈ Set.Icc y 1 from ⟨hyx, hx.2⟩]
    · simp [hyx, show x ∉ Set.Icc y 1 from fun h ↦ hyx h.1]
  linarith [hftc, hrw]

/-- Fubini-Stieltjes integration by parts for `[0, 1]`-valued random variables:
$\mathbb{E}[\exp(-s Y)] = \exp(-s) + s \int_0^1 \mathbb{P}(Y \le x) \exp(-s x)\, dx$. -/
theorem rvLST_eq_exp_neg_add_integral_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (h0 : 0 ≤ᵐ[P] Y)
    (h1 : Y ≤ᵐ[P] (fun _ ↦ (1 : ℝ))) (s : ℝ) :
    rvLST Y P s =
      Real.exp (-s) + s * ∫ x in (0 : ℝ)..1, P.real {ω | Y ω ≤ x} * Real.exp (-s * x) := by
  let Y' : Ω → ℝ := fun ω ↦ min 1 (max 0 (Y ω))
  have hY'_meas : AEMeasurable Y' P := aemeasurable_const.min (aemeasurable_const.max hY)
  have hYY' : Y =ᵐ[P] Y' := by
    filter_upwards [h0, h1] with ω hω0 hω1
    have h0' : 0 ≤ Y ω := hω0
    change Y ω = min 1 (max 0 (Y ω)); rw [max_eq_right h0', min_eq_right hω1]
  rw [rvLST_congr_ae hYY', rvLST_def]
  simp_rw [show ∀ x : ℝ, P.real {ω | Y ω ≤ x} = P.real {ω | Y' ω ≤ x} from fun x ↦ by
    rw [measureReal_def, measureReal_def]; congr 1
    exact measure_congr (by filter_upwards [hYY'] with ω hω; simp [hω])]
  let ν : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let g : Ω × ℝ → ℝ := fun p ↦ if Y' p.1 ≤ p.2 then Real.exp (-s * p.2) else 0
  have hg_meas : AEStronglyMeasurable g (P.prod ν) := by
    let g_mk : Ω × ℝ → ℝ := fun p ↦ if hY'_meas.mk Y' p.1 ≤ p.2 then Real.exp (-s * p.2) else 0
    have hgm : Measurable g_mk :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_snd)).ite
        (measurableSet_le (hY'_meas.measurable_mk.comp measurable_fst) measurable_snd)
        measurable_const
    refine hgm.aestronglyMeasurable.congr ?_
    filter_upwards [(measurePreserving_fst (μ := P) (ν := ν)).quasiMeasurePreserving.ae_eq_comp
      hY'_meas.ae_eq_mk.symm] with p hp
    simp only [Function.comp_apply] at hp; dsimp [g_mk, g]; rw [hp]
  have hg_int : Integrable g (P.prod ν) := by
    refine Integrable.mono' (integrable_const (max (Real.exp (-s)) 1)) hg_meas ?_
    filter_upwards [((measurePreserving_snd (μ := P) (ν := ν)).hasLaw.ae_iff
      isClosed_Icc.measurableSet.mem).mpr (ae_restrict_mem measurableSet_Icc)] with p ⟨hx0, hx1⟩
    dsimp [g]; split_ifs
    · rw [abs_of_nonneg (Real.exp_nonneg _)]; rcases le_total 0 s with hs | hs
      · exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_max_right _ _)
      · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_left _ _)
    · rw [abs_zero]; exact zero_le_one.trans (le_max_right _ _)
  have hlhs : ∫ ω, Real.exp (-s * Y' ω) ∂P = Real.exp (-s) + s * ∫ ω, ∫ x, g (ω, x) ∂ν ∂P := by
    simp_rw [show ∀ ω : Ω, Real.exp (-s * Y' ω) = Real.exp (-s) + s * ∫ x, g (ω, x) ∂ν from
      fun ω ↦ by
        have hY'0 : 0 ≤ Y' ω := le_min zero_le_one (le_max_left 0 _)
        have hY'1 : Y' ω ≤ 1 := min_le_left 1 _
        linarith [exp_neg_mul_sub_exp_neg_eq_setIntegral (s := s) hY'0 hY'1]]
    rw [integral_add (integrable_const _) (hg_int.integral_prod_left.const_mul s),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [hlhs, ← integral_prod g hg_int, integral_prod_symm g hg_int,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  congr 2; refine integral_congr_ae ?_; filter_upwards with x
  have hnull : NullMeasurableSet {ω | Y' ω ≤ x} P := hY'_meas.nullMeasurable measurableSet_Iic
  change ∫ ω, g (ω, x) ∂P = P.real {ω | Y' ω ≤ x} * Real.exp (-s * x)
  rw [show (fun ω ↦ g (ω, x)) = fun ω ↦ ({ω | Y' ω ≤ x}.indicator (fun _ ↦ Real.exp (-s * x))) ω by
      ext ω; dsimp [g]; split_ifs with h <;> simp [h],
    integral_indicator₀ hnull, setIntegral_const, smul_eq_mul]

/-- Layer-cake expectation formula for `[0, 1]`-valued random variables:
$\mathbb{E}[Y] = \int_0^1 (1 - \mathbb{P}(Y \le x))\, dx$. -/
theorem integral_eq_integral_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (h0 : 0 ≤ᵐ[P] Y)
    (h1 : Y ≤ᵐ[P] (fun _ ↦ (1 : ℝ))) :
    ∫ ω, Y ω ∂P = ∫ x in (0 : ℝ)..1, (1 - P.real {ω | Y ω ≤ x}) := by
  let Y' : Ω → ℝ := fun ω ↦ min 1 (max 0 (Y ω))
  have hY'_meas : AEMeasurable Y' P := aemeasurable_const.min (aemeasurable_const.max hY)
  have hYY' : Y =ᵐ[P] Y' := by
    filter_upwards [h0, h1] with ω hω0 hω1
    have h0' : 0 ≤ Y ω := hω0
    change Y ω = min 1 (max 0 (Y ω)); rw [max_eq_right h0', min_eq_right hω1]
  rw [integral_congr_ae hYY']
  simp_rw [show ∀ x : ℝ, P.real {ω | Y ω ≤ x} = P.real {ω | Y' ω ≤ x} from fun x ↦ by
    rw [measureReal_def, measureReal_def]; congr 1
    exact measure_congr (by filter_upwards [hYY'] with ω hω; simp [hω])]
  let ν : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let g : Ω × ℝ → ℝ := fun p ↦ if p.2 < Y' p.1 then 1 else 0
  have hg_meas : AEStronglyMeasurable g (P.prod ν) := by
    let g_mk : Ω × ℝ → ℝ := fun p ↦ if p.2 < hY'_meas.mk Y' p.1 then 1 else 0
    have hgm : Measurable g_mk := measurable_const.ite
      (measurableSet_lt measurable_snd (hY'_meas.measurable_mk.comp measurable_fst))
      measurable_const
    refine hgm.aestronglyMeasurable.congr ?_
    filter_upwards [(measurePreserving_fst (μ := P) (ν := ν)).quasiMeasurePreserving.ae_eq_comp
      hY'_meas.ae_eq_mk.symm] with p hp
    simp only [Function.comp_apply] at hp; dsimp [g_mk, g]; rw [hp]
  have hg_int : Integrable g (P.prod ν) := Integrable.mono' (integrable_const 1) hg_meas
    (Filter.Eventually.of_forall fun p ↦ by dsimp [g]; split_ifs <;> simp)
  have hlhs : ∫ ω, Y' ω ∂P = ∫ ω, ∫ x, g (ω, x) ∂ν ∂P := by
    refine integral_congr_ae ?_; filter_upwards with ω
    have hY'0 : 0 ≤ Y' ω := le_min zero_le_one (le_max_left 0 _)
    have hY'1 : Y' ω ≤ 1 := min_le_left 1 _
    rw [show (fun x : ℝ ↦ g (ω, x)) = fun x ↦ ((Set.Iio (Y' ω)).indicator (fun _ ↦ (1 : ℝ))) x by
        ext x; dsimp [g]; split_ifs with h <;> simp [h],
      integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Set.Iio (Y' ω) ∩ Set.Icc 0 1 = Set.Ico 0 (Y' ω) by
        ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hY'1⟩⟩,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le hY'0, sub_zero]
  rw [hlhs, ← integral_prod g hg_int, integral_prod_symm g hg_int,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_; filter_upwards with x
  have hnull : NullMeasurableSet {ω | Y' ω ≤ x} P := hY'_meas.nullMeasurable measurableSet_Iic
  rw [show (fun ω ↦ g (ω, x)) = fun ω ↦ (({ω | Y' ω ≤ x}ᶜ).indicator (fun _ ↦ (1 : ℝ))) ω by
      ext ω; dsimp [g]; split_ifs with h <;> simp [not_le.mpr, h],
    integral_indicator₀ hnull.compl, setIntegral_const, smul_eq_mul, mul_one,
    probReal_compl_eq_one_sub₀ hnull]

end FubiniStieltjes

end Papers.arxiv_2207_12695
