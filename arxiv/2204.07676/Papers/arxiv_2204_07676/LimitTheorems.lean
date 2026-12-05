module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07676.Asymptotics
public import Papers.arxiv_2204_07676.Defs
public import Papers.arxiv_2204_07676.DegeneratePatterns
public import Papers.arxiv_2204_07676.FrequentCLT
public import Papers.arxiv_2204_07676.FrequentMeans
public import Papers.arxiv_2204_07676.FrequentRecurrence
public import Papers.arxiv_2204_07676.MomentLimits
public import Papers.arxiv_2204_07676.OverlappingPoisson
public import Papers.arxiv_2204_07676.PatternOccurrences
public import Papers.arxiv_2204_07676.SporadicFamilyB45
public import Papers.arxiv_2204_07676.TridentCherry

import PaperLib.Probability.Distributions.PoissonFactorialLimit
import Mathlib.Data.Fintype.Prod
import Papers.arxiv_2204_07676.PatternOccurrences2
import Papers.arxiv_2204_07676.PatternOccurrences3
import Papers.arxiv_2204_07676.PatternOccurrences4
import Papers.arxiv_2204_07676.PatternOccurrences5
import Papers.arxiv_2204_07676.PatternOccurrences6
import Papers.arxiv_2204_07676.PatternOccurrences6b
import Papers.arxiv_2204_07676.PatternOccurrences7
import Papers.arxiv_2204_07676.PatternOccurrences8
import Papers.arxiv_2204_07676.PatternOccurrences9
import Papers.arxiv_2204_07676.PatternOccurrences9b
import Papers.arxiv_2204_07676.SporadicPatterns

/-!
# Limit Theorems on Random Ranked Tree-Child Networks

Transfers all forward-history distributional, `L¹`, moment, and weak-law results of Fuchs–Liu–Yu
(`arXiv:2204.07676v1`) onto the canonical uniform ranked tree-child network probability spaces
`(RankedTreeChildNetwork n.1, rtcMeasure n)` indexed by `n : NatGe2`, expressed directly via the
graph-theoretic occurrence counts `RankedTreeChildNetwork.fringeOccurrenceCount F`:

1. **Height-1 patterns**: Bienvenu–Lambert–Steel cherry Poisson limit,
   trident WLLN, **Theorem 1**,
   and Proposition 1 / raw & central trident moments.
2. **Height-2 patterns (`Theorem 2`, )**: parts `(A)` (`L¹`, in-probability,
   and distributional degeneracy for `(a-i)` and `(a-ii)`), `(B)` (Poisson limits for
   `(b-i)`–`(b-v)`), and `(C)` (Gaussian CLTs for `(c-i)` and `(c-ii)`).
3. **Joint & height-3 patterns (`Proposition 2`, `Proposition 3`, and `Conjecture 1`)**: `L¹`
   vanishing of the overlapping height-`3` pattern of `(b-i)`, joint `(X_n, C_n)` Poisson limit,
   trivariate CLTs for `(c-i)` and `(c-ii)` under the corrected `1/√n`
   scaling, marginal CLTs for height-`3` overlapping `(c-i)` and `(c-ii)`
   patterns, and consistency of `FringePatternLimitConjecture` across all `14` concrete patterns of
   heights `1`, `2`, and `3`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`):
* Section 1: , , `Theorem 1`,
  `Theorem 2`.
* Section 2: `Lemma 1`, `Lemma 2`,
  `Lemma 3`, `Proposition 1` / , .
* Section 3: `Lemma 5`, `Lemma 6`, `Lemma 7`,
  `Proposition 2`, `Lemma 8`, `Lemma 9`, `Proposition 3` with corrected `1 / √n` scaling, and
  the `(c-ii)` analog.
* Section 4: `Conjecture 1` (`FringePatternLimitConjecture`) consistency across
  all verified patterns of heights `1`, `2`, and `3`.
-/

public section

namespace Papers.arxiv_2204_07676

open Asymptotics Filter Finset MeasureTheory PhylogeneticTree ProbabilityTheory WithLp
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Equidistribution Transfer from `ForwardHistory` to `RankedTreeChildNetwork` -/

/-- General equidistribution transfer from `(ForwardHistory n.1, forwardMeasure n)` to
`(RankedTreeChildNetwork n.1, rtcMeasure n)`: any observable `G` factoring uniformly over
leaf-labeled permutations (`G ⟦(h, π)⟧ = f h`) has identical pushforward law under `rtcMeasure n`
and `forwardMeasure n`. -/
theorem map_rtcMeasure_of_eq_forward {α : Type*} [MeasurableSpace α] (n : NatGe2)
    (G : RankedTreeChildNetwork n.1 → α) (f : ForwardHistory n.1 → α)
    (hGf : ∀ h π, G (Quotient.mk (rankedNetworkSetoid n.1) (h, π)) = f h) :
    (rtcMeasure n).map G = (forwardMeasure n).map f := by
  classical
  ext S hS
  have hmG : Measurable G := fun _ _ ↦ trivial
  have hmf : Measurable f := fun _ _ ↦ trivial
  rw [Measure.map_apply hmG hS, Measure.map_apply hmf hS, rtcMeasure_def, forwardMeasure_def,
    Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
  simp only [Finset.card_univ]
  let toRTC (x : ForwardHistory n.1 × Equiv.Perm (Fin n.1)) : RankedTreeChildNetwork n.1 :=
    Quotient.mk (rankedNetworkSetoid n.1) x
  have hfib : ∀ R : RankedTreeChildNetwork n.1,
      (Finset.univ.filter fun y ↦ toRTC y = R).card = 2 ^ (n.1 - 1) := by
    intro R
    let x := Quotient.out R
    have hx : toRTC x = R := Quotient.out_eq R
    have hfilt : Finset.univ.filter (fun y ↦ toRTC y = R) =
        Finset.univ.image (fun σ : Fin (n.1 - 1) → Bool ↦ flipAction σ x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ← hx]
      change Quotient.mk (rankedNetworkSetoid n.1) y =
        Quotient.mk (rankedNetworkSetoid n.1) x ↔ _
      rw [Quotient.eq (r := rankedNetworkSetoid n.1)]
      exact ⟨fun hyx ↦ (rankedNetworkIso_iff_exists_flipAction x y).mp hyx.symm,
        fun ⟨σ, hσ⟩ ↦ (hσ ▸ rankedNetworkIso_flipAction σ x).symm⟩
    rw [hfilt, Finset.card_image_of_injective _ (flipAction_injective x), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let SF : Finset (RankedTreeChildNetwork n.1) := Finset.univ.filter fun R ↦ R ∈ G ⁻¹' S
  have hbi : SF.biUnion (fun R ↦ Finset.univ.filter fun y ↦ toRTC y = R) =
      (Finset.univ.filter fun h : ForwardHistory n.1 ↦ h ∈ f ⁻¹' S) ×ˢ
        (Finset.univ : Finset (Equiv.Perm (Fin n.1))) := by
    ext ⟨h, π⟩
    simp only [SF, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, and_true, Set.mem_preimage]
    exact ⟨fun ⟨R, hRS, hR⟩ ↦ by rwa [← hR, hGf] at hRS,
      fun hh ↦ ⟨toRTC (h, π), by simpa [toRTC, hGf] using hh, rfl⟩⟩
  have hdisj : (SF : Set (RankedTreeChildNetwork n.1)).PairwiseDisjoint
      (fun R ↦ Finset.univ.filter fun y ↦ toRTC y = R) := fun R₁ _ R₂ _ hne ↦
    Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦
      hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
  have hnat : SF.card * 2 ^ (n.1 - 1) =
      (Finset.univ.filter fun h : ForwardHistory n.1 ↦ h ∈ f ⁻¹' S).card * n.1.factorial := by
    have hcard := congrArg Finset.card hbi
    rw [Finset.card_biUnion hdisj] at hcard
    simp_rw [hfib] at hcard
    rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin] at hcard
    exact hcard
  have _ := RankedTreeChildNetwork.nonempty_of_two_le n.2
  have _ := ForwardHistory.nonempty_of_two_le n.2
  have hcard : Fintype.card (RankedTreeChildNetwork n.1) * 2 ^ (n.1 - 1) =
      n.1.factorial * Fintype.card (ForwardHistory n.1) := by
    rw [ForwardHistory.card_forwardHistory n.1 n.2]
    exact card_rankedTreeChildNetwork n.1 n.2
  rw [ENNReal.div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
    (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  exact_mod_cast Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (n.1 - 1)) (by
    calc Fintype.card (ForwardHistory n.1) * SF.card * 2 ^ (n.1 - 1)
      _ = Fintype.card (ForwardHistory n.1) * (SF.card * 2 ^ (n.1 - 1)) := by ring
      _ = (n.1.factorial * Fintype.card (ForwardHistory n.1)) *
            (Finset.univ.filter fun h ↦ h ∈ f ⁻¹' S).card := by rw [hnat]; ring
      _ = Fintype.card (RankedTreeChildNetwork n.1) *
            (Finset.univ.filter fun h ↦ h ∈ f ⁻¹' S).card * 2 ^ (n.1 - 1) := by rw [← hcard]; ring)

/-- Expectation identity for any observable `G` factoring uniformly over leaf-labeled permutations
as `f : ForwardHistory n.1 → α`. -/
theorem integral_rtcMeasure_of_eq_forward {α : Type*} (n : NatGe2)
    (G : RankedTreeChildNetwork n.1 → α) (f : ForwardHistory n.1 → α) (g : α → ℝ)
    (hGf : ∀ h π, G (Quotient.mk (rankedNetworkSetoid n.1) (h, π)) = f h) :
    ∫ R, g (G R) ∂(rtcMeasure n) = ∫ h, g (f h) ∂(forwardMeasure n) := by
  let _ : MeasurableSpace α := ⊤
  have hm₁ : Measurable (g ∘ G) := fun _ _ ↦ trivial
  have hm₂ : Measurable (g ∘ f) := fun _ _ ↦ trivial
  have hmap : (rtcMeasure n).map (g ∘ G) = (forwardMeasure n).map (g ∘ f) :=
    map_rtcMeasure_of_eq_forward n (g ∘ G) (g ∘ f) fun h π ↦ congrArg g (hGf h π)
  have h1 : ∫ R, g (G R) ∂(rtcMeasure n) = ∫ x, x ∂((rtcMeasure n).map (g ∘ G)) :=
    (integral_map hm₁.aemeasurable aestronglyMeasurable_id).symm
  have h2 : ∫ h, g (f h) ∂(forwardMeasure n) = ∫ x, x ∂((forwardMeasure n).map (g ∘ f)) :=
    (integral_map hm₂.aemeasurable aestronglyMeasurable_id).symm
  rw [h1, h2, hmap]

private lemma tendstoInDistribution_rtc_of_map_eq
    {E Ω' : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X_rtc : (n : NatGe2) → RankedTreeChildNetwork n.1 → E}
    {X_fwd : (n : NatGe2) → ForwardHistory n.1 → E} {Z : Ω' → E}
    (hmap : ∀ n : NatGe2, (rtcMeasure n).map (X_rtc n) = (forwardMeasure n).map (X_fwd n))
    (hfwd : TendstoInDistribution X_fwd atTop Z forwardMeasure μ') :
    TendstoInDistribution X_rtc atTop Z rtcMeasure μ' where
  forall_aemeasurable _ := Measurable.of_discrete.aemeasurable
  aemeasurable_limit := hfwd.aemeasurable_limit
  tendsto := by
    refine hfwd.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    exact (hmap n).symm

private lemma measureReal_rtc_eq_forward_of_map_eq {E : Type*} [MeasurableSpace E]
    (n : NatGe2) (X_rtc : RankedTreeChildNetwork n.1 → E) (X_fwd : ForwardHistory n.1 → E)
    (hmap : (rtcMeasure n).map X_rtc = (forwardMeasure n).map X_fwd)
    {B : Set E} (hB : MeasurableSet B) :
    (rtcMeasure n).real (X_rtc ⁻¹' B) = (forwardMeasure n).real (X_fwd ⁻¹' B) := by
  rw [Measure.real_def, Measure.real_def,
    ← Measure.map_apply Measurable.of_discrete hB,
    ← Measure.map_apply Measurable.of_discrete hB, hmap]

private lemma map_rtcMeasure_comp_fringe_bridge {k : ℕ} (F : FringePattern k)
    (cnt : ∀ {n : ℕ}, ForwardHistory n → ℕ)
    (hbr : ∀ {n : ℕ} (h : ForwardHistory n),
      h.toPhylogeneticNetwork.fringeOccurrenceCount F = cnt h)
    {β : Type*} [MeasurableSpace β] (n : NatGe2) (g : ℕ → β) :
    (rtcMeasure n).map (fun R ↦ g (R.fringeOccurrenceCount F)) =
      (forwardMeasure n).map (fun h ↦ g (cnt h)) := by
  change (rtcMeasure n).map (g ∘ RankedTreeChildNetwork.fringeOccurrenceCount F) = _
  rw [map_rtcMeasure_comp_fringeOccurrenceCount n F g]
  simp_rw [hbr]

private lemma integral_rtcMeasure_fringe_bridge {k : ℕ} (F : FringePattern k)
    (cnt : ∀ {n : ℕ}, ForwardHistory n → ℕ)
    (hbr : ∀ {n : ℕ} (h : ForwardHistory n),
      h.toPhylogeneticNetwork.fringeOccurrenceCount F = cnt h)
    (n : NatGe2) (g : ℕ → ℝ) :
    ∫ R, g (R.fringeOccurrenceCount F) ∂(rtcMeasure n) = ∫ h, g (cnt h) ∂(forwardMeasure n) := by
  rw [integral_rtcMeasure_fringeOccurrenceCount n F g]
  simp_rw [hbr]

/-! ### 2. Height-`1` Patterns: Cherry Poisson Law, Trident WLLN, Theorem 1, and Moments -/

/-- The Markov chain `tridentMarkovPMF n` has the exact same distribution as the number of
tridents `R.fringeOccurrenceCount tridentPattern` in a uniform ranked tree-child network. -/
theorem tridentMarkov_eq_map_rtc (n : NatGe2) :
    (tridentMarkovPMF n).toMeasure =
      (rtcMeasure n).map (RankedTreeChildNetwork.fringeOccurrenceCount tridentPattern) := by
  rw [tridentMarkov_eq_map_tridentCount, map_rtcMeasure_fringeOccurrenceCount]
  simp_rw [fringeOccurrenceCount_tridentPattern]

/-- Expectation of the trident count on `RankedTreeChildNetwork n` under `rtcMeasure` equals
`tridentMean n`. -/
theorem integral_rtcMeasure_tridentPattern {n : ℕ} (hn : 2 ≤ n) :
    ∫ R, (R.fringeOccurrenceCount tridentPattern : ℝ) ∂(rtcMeasure ⟨n, hn⟩) =
      tridentMean n := by
  rw [tridentMean_of_two_le hn]
  exact integral_rtcMeasure_fringe_bridge tridentPattern (fun h ↦ tridentCount h)
    fringeOccurrenceCount_tridentPattern ⟨n, hn⟩ Nat.cast

/-- The `m`-th central moment of the trident count on `RankedTreeChildNetwork n` under
`rtcMeasure` equals `tridentCentralMoment n m`. -/
theorem integral_rtcMeasure_tridentCentralMoment {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    ∫ R, ((R.fringeOccurrenceCount tridentPattern : ℝ) - tridentMean n) ^ m
      ∂(rtcMeasure ⟨n, hn⟩) = tridentCentralMoment n m := by
  rw [tridentCentralMoment_of_two_le hn]
  exact integral_rtcMeasure_fringe_bridge tridentPattern (fun h ↦ tridentCount h)
    fringeOccurrenceCount_tridentPattern ⟨n, hn⟩ (fun k ↦ ((k : ℝ) - tridentMean n) ^ m)

/-- Expectation of pattern `(a-i)` occurrences on `RankedTreeChildNetwork n` under `rtcMeasure`
equals `meanA1 n`. -/
theorem integral_rtcMeasure_patternA1 {n : ℕ} (hn : 2 ≤ n) :
    ∫ R, (R.fringeOccurrenceCount patternA1 : ℝ) ∂(rtcMeasure ⟨n, hn⟩) = meanA1 n := by
  rw [meanA1_of_two_le hn]
  exact integral_rtcMeasure_fringe_bridge patternA1 (fun h ↦ countA1 h)
    fringeOccurrenceCount_patternA1 ⟨n, hn⟩ Nat.cast

/-- Joint falling-factorial and power moment of `(b-iv)` and tridents on
`RankedTreeChildNetwork n` under `rtcMeasure` equals `mixedB4Moment n r s`. -/
theorem integral_rtcMeasure_mixedB4 {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) :
    ∫ R, ((R.fringeOccurrenceCount patternB4).descFactorial r : ℝ) *
        (R.fringeOccurrenceCount tridentPattern : ℝ) ^ s ∂(rtcMeasure ⟨n, hn⟩) =
      mixedB4Moment n r s := by
  rw [mixedB4Moment_of_two_le hn]
  exact integral_rtcMeasure_of_eq_forward ⟨n, hn⟩
    (fun R ↦ (R.fringeOccurrenceCount patternB4, R.fringeOccurrenceCount tridentPattern))
    (fun h ↦ (countB4 h, tridentCount h))
    (fun p ↦ (p.1.descFactorial r : ℝ) * (p.2 : ℝ) ^ s) fun h _ ↦ by
      simp [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
        fringeOccurrenceCount_patternB4, fringeOccurrenceCount_tridentPattern]

/-- Joint falling-factorial moment of overlapping `(b-i)`, non-overlapping `(b-i)`, and cherries
on `RankedTreeChildNetwork n` under `rtcMeasure` equals `mixedB1Moment n r s t`. -/
theorem integral_rtcMeasure_mixedB1 {n : ℕ} (hn : 2 ≤ n) (r s t : ℕ) :
    ∫ R, ((R.fringeOccurrenceCount overlapB1Pattern).descFactorial r : ℝ) *
        ((R.fringeOccurrenceCount patternB1 -
          2 * R.fringeOccurrenceCount overlapB1Pattern).descFactorial s : ℝ) *
        ((R.fringeOccurrenceCount cherryPattern).descFactorial t : ℝ) ∂(rtcMeasure ⟨n, hn⟩) =
      mixedB1Moment n r s t := by
  rw [mixedB1Moment_of_two_le hn]
  exact integral_rtcMeasure_of_eq_forward ⟨n, hn⟩
    (fun R ↦ (R.fringeOccurrenceCount overlapB1Pattern,
      (R.fringeOccurrenceCount patternB1 - 2 * R.fringeOccurrenceCount overlapB1Pattern,
        R.fringeOccurrenceCount cherryPattern)))
    (fun h ↦ (countOverlapB1 h, (countNonOverlapB1 h, cherryCount h)))
    (fun p ↦ (p.1.descFactorial r : ℝ) * (p.2.1.descFactorial s : ℝ) *
      (p.2.2.descFactorial t : ℝ)) fun h _ ↦ by
      have hsub : countB1 h - 2 * countOverlapB1 h = countNonOverlapB1 h := by
        have := countB1_eq h; omega
      simp [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
        fringeOccurrenceCount_overlapB1Pattern, fringeOccurrenceCount_patternB1,
        fringeOccurrenceCount_cherryPattern, hsub]

/-- Expectation of pattern `(c-i)` occurrences on `RankedTreeChildNetwork n` under `rtcMeasure`
equals `meanC1 n`. -/
theorem integral_rtcMeasure_patternC1 {n : ℕ} (hn : 2 ≤ n) :
    ∫ R, (R.fringeOccurrenceCount patternC1 : ℝ) ∂(rtcMeasure ⟨n, hn⟩) = meanC1 n := by
  rw [meanC1_of_two_le hn]
  exact integral_rtcMeasure_fringe_bridge patternC1 (fun h ↦ countC1 h)
    fringeOccurrenceCount_patternC1 ⟨n, hn⟩ Nat.cast

/-- Expectation of overlapping height-`3` `(c-i)` occurrences on `RankedTreeChildNetwork n` under
`rtcMeasure` equals `meanOverlapC1 n`. -/
theorem integral_rtcMeasure_overlapC1Pattern {n : ℕ} (hn : 2 ≤ n) :
    ∫ R, (R.fringeOccurrenceCount overlapC1Pattern : ℝ) ∂(rtcMeasure ⟨n, hn⟩) =
      meanOverlapC1 n := by
  rw [meanOverlapC1_of_two_le hn]
  exact integral_rtcMeasure_fringe_bridge overlapC1Pattern (fun h ↦ countOverlapC1 h)
    fringeOccurrenceCount_overlapC1Pattern ⟨n, hn⟩ Nat.cast

/-- Shifted-mean trivariate central moment of overlapping `(c-i)`, `(c-i)`, and tridents on
`RankedTreeChildNetwork n` under `rtcMeasure` equals `centralC1Moment n r s t`. -/
theorem integral_rtcMeasure_centralC1 {n : ℕ} (hn : 2 ≤ n) (r s t : ℕ) :
    ∫ R, ((R.fringeOccurrenceCount overlapC1Pattern : ℝ) - meanOverlapC1 n) ^ r *
        ((R.fringeOccurrenceCount patternC1 : ℝ) - meanC1 n) ^ s *
        ((R.fringeOccurrenceCount tridentPattern : ℝ) - tridentMean n) ^ t
        ∂(rtcMeasure ⟨n, hn⟩) =
      centralC1Moment n r s t := by
  rw [centralC1Moment_def]
  simp only [hn, ↓reduceDIte]
  exact integral_rtcMeasure_of_eq_forward ⟨n, hn⟩
    (fun R ↦ (R.fringeOccurrenceCount overlapC1Pattern,
      (R.fringeOccurrenceCount patternC1, R.fringeOccurrenceCount tridentPattern)))
    (fun h ↦ (countOverlapC1 h, (countC1 h, tridentCount h)))
    (fun p ↦ ((p.1 : ℝ) - meanOverlapC1 n) ^ r * ((p.2.1 : ℝ) - meanC1 n) ^ s *
      ((p.2.2 : ℝ) - tridentMean n) ^ t) fun h _ ↦ by
      simp [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
        fringeOccurrenceCount_overlapC1Pattern, fringeOccurrenceCount_patternC1,
        fringeOccurrenceCount_tridentPattern]

/-- **Bienvenu–Lambert–Steel (`ℕ`-valued)**: the number of cherries
`R.fringeOccurrenceCount cherryPattern` in a uniform ranked tree-child network converges in
distribution to `Poisson(1 / 4)`. -/
theorem bienvenuLambertSteel_cherry_poisson :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        R.fringeOccurrenceCount cherryPattern)
      atTop id rtcMeasure (ProbabilityTheory.poissonMeasure (1 / 4)) := by
  have hfwd : TendstoInDistribution (fun (n : NatGe2) (h : ForwardHistory n.1) ↦ cherryCount h)
      atTop id forwardMeasure (ProbabilityTheory.poissonMeasure (1 / 4)) := by
    refine ProbabilityTheory.tendstoInDistribution_poissonMeasure_of_tendsto_factorialMoment
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
      (fun _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite) fun r ↦ ?_
    have hdiv := (asymptoticSim_iff_tendsto_div (Eventually.of_forall fun _ ↦ one_ne_zero)).mp
      (asymptoticSim_cherryDescFactorialMoment r)
    simp only [div_one] at hdiv
    refine (tendsto_natGe2_atTop_iff.mpr hdiv).congr fun ⟨v, hv⟩ ↦ ?_
    rw [cherryDescFactorialMoment_of_two_le hv r, factorialMoment_def]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp [descPochhammer_eval_eq_descFactorial])
  exact tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge cherryPattern (fun h ↦ cherryCount h)
      fringeOccurrenceCount_cherryPattern n id) hfwd

/-- **Bienvenu–Lambert–Steel (`ℝ`-valued)**: `(R.fringeOccurrenceCount
cherryPattern : ℝ)` converges in distribution to `(poissonMeasure (1 / 4)).map Nat.cast`. -/
theorem bienvenuLambertSteel_cherry_poisson_real :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (R.fringeOccurrenceCount cherryPattern : ℝ))
      atTop id rtcMeasure ((ProbabilityTheory.poissonMeasure (1 / 4)).map Nat.cast) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge cherryPattern (fun h ↦ cherryCount h)
      fringeOccurrenceCount_cherryPattern n Nat.cast)
    tendstoInDistribution_cherry_forward

/-- **Bienvenu–Lambert–Steel WLLN**: for every `ε > 0`,
`P(|T_n / n - 1 / 7| ≥ ε) → 0` under `rtcMeasure n`. -/
theorem bienvenuLambertSteel_trident_wlln {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : NatGe2 ↦ (rtcMeasure n).real
      {R : RankedTreeChildNetwork n.1 |
        ε ≤ |(R.fringeOccurrenceCount tridentPattern : ℝ) / (n.1 : ℝ) - 1 / 7|})
      atTop (𝓝 0) := by
  have heq (n : NatGe2) :
      (rtcMeasure n).real {R : RankedTreeChildNetwork n.1 |
          ε ≤ |(R.fringeOccurrenceCount tridentPattern : ℝ) / (n.1 : ℝ) - 1 / 7|} =
        (forwardMeasure n).real {h : ForwardHistory n.1 |
          ε ≤ |(tridentCount h : ℝ) / (n.1 : ℝ) - 1 / 7|} := by
    let g : ℕ → ℝ := fun k ↦ (k : ℝ) / (n.1 : ℝ) - 1 / 7
    have hB : MeasurableSet {x : ℝ | ε ≤ |x|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    exact measureReal_rtc_eq_forward_of_map_eq n
      (fun R ↦ g (R.fringeOccurrenceCount tridentPattern)) (fun h ↦ g (tridentCount h))
      (map_rtcMeasure_comp_fringe_bridge tridentPattern (fun h ↦ tridentCount h)
        fringeOccurrenceCount_tridentPattern n g) hB
  simp_rw [heq]
  exact tendsto_prob_trident_div_forward hε

/-- **Theorem 1**: the standardized number of
tridents `(T_n - n / 7) / √(24 n / 637)` on `(RankedTreeChildNetwork n.1, rtcMeasure n)`
converges in distribution to `N(0, 1)`. -/
theorem theorem1_trident_clt :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount tridentPattern : ℝ) - (n.1 : ℝ) / 7) /
          Real.sqrt (24 * (n.1 : ℝ) / 637))
      atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge tridentPattern (fun h ↦ tridentCount h)
      fringeOccurrenceCount_tridentPattern n
      (fun k ↦ ((k : ℝ) - (n.1 : ℝ) / 7) / Real.sqrt (24 * (n.1 : ℝ) / 637)))
    tendstoInDistribution_trident_forward

/-- **Proposition 1 on `RankedTreeChildNetwork`**: all central moments of the
trident count satisfy `E[(T_n - E[T_n])^m] ~ g_m (24 / 637)^(m/2) n^(m/2)` under `rtcMeasure`. -/
theorem proposition_tridentCentralMoment_rtc (m : ℕ) :
    AsymptoticSim
      (fun n ↦ if hn : 2 ≤ n then
        ∫ R, ((R.fringeOccurrenceCount tridentPattern : ℝ) -
          ∫ R', (R'.fringeOccurrenceCount tridentPattern : ℝ) ∂(rtcMeasure ⟨n, hn⟩)) ^ m
          ∂(rtcMeasure ⟨n, hn⟩) else 0)
      (stdNormalMoment m * (24 / 637 : ℝ) ^ ((m : ℝ) / 2)) (fun n ↦ (n : ℝ) ^ ((m : ℝ) / 2)) := by
  refine (asymptoticSim_tridentCentralMoment m).congr_eventually
    ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  have hmean : ∫ R', (R'.fringeOccurrenceCount tridentPattern : ℝ) ∂(rtcMeasure ⟨n, hn⟩) =
      tridentMean n := by
    rw [tridentMean_of_two_le hn]
    exact integral_rtcMeasure_fringe_bridge tridentPattern (fun h ↦ tridentCount h)
      fringeOccurrenceCount_tridentPattern ⟨n, hn⟩ Nat.cast
  simp only [hn, ↓reduceDIte, hmean, tridentCentralMoment_of_two_le hn]
  exact (integral_rtcMeasure_fringe_bridge tridentPattern (fun h ↦ tridentCount h)
    fringeOccurrenceCount_tridentPattern ⟨n, hn⟩ (fun k ↦ ((k : ℝ) - tridentMean n) ^ m)).symm

/-- Asymptotics of raw moments of tridents on `RankedTreeChildNetwork`:
`E[T_n^s] ~ (1 / 7)^s n^s` under `rtcMeasure`. -/
theorem proposition_tridentRawMoment_rtc (s : ℕ) :
    AsymptoticSim
      (fun n ↦ if hn : 2 ≤ n then
        ∫ R, (R.fringeOccurrenceCount tridentPattern : ℝ) ^ s ∂(rtcMeasure ⟨n, hn⟩) else 0)
      ((1 / 7 : ℝ) ^ s) (fun n ↦ (n : ℝ) ^ (s : ℝ)) := by
  refine (asymptoticSim_tridentRawMoment s).congr_eventually
    ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  simp only [hn, ↓reduceDIte, tridentRawMoment_of_two_le hn]
  exact (integral_rtcMeasure_fringe_bridge tridentPattern (fun h ↦ tridentCount h)
    fringeOccurrenceCount_tridentPattern ⟨n, hn⟩ (fun k ↦ (k : ℝ) ^ s)).symm

/-! ### 3. Theorem 2: All Nine Height-`2` Patterns -/

private lemma theorem2A_l1_rtc {k : ℕ} (F : FringePattern k)
    (cnt : ∀ {n : ℕ}, ForwardHistory n → ℕ)
    (hbr : ∀ {n : ℕ} (h : ForwardHistory n),
      h.toPhylogeneticNetwork.fringeOccurrenceCount F = cnt h)
    (hl1 : Tendsto (fun n : NatGe2 ↦ ∫ h, |(cnt h : ℝ)| ∂(forwardMeasure n)) atTop (𝓝 0)) :
    Tendsto (fun n : NatGe2 ↦ ∫ R, |(R.fringeOccurrenceCount F : ℝ)| ∂(rtcMeasure n))
      atTop (𝓝 0) := by
  refine hl1.congr fun n ↦ ?_
  exact (integral_rtcMeasure_fringe_bridge F cnt hbr n (fun m ↦ |(m : ℝ)|)).symm

/-- **Theorem 2(A) (`L¹` convergence)** for pattern `(a-i)` on `RankedTreeChildNetwork`. -/
theorem theorem2A_a1_l1 :
    Tendsto (fun n : NatGe2 ↦ ∫ R, |(R.fringeOccurrenceCount patternA1 : ℝ)| ∂(rtcMeasure n))
      atTop (𝓝 0) :=
  theorem2A_l1_rtc patternA1 (fun h ↦ countA1 h) fringeOccurrenceCount_patternA1
    tendsto_l1_a1_forward

/-- **Theorem 2(A) (`L¹` convergence)** for pattern `(a-ii)` on `RankedTreeChildNetwork`. -/
theorem theorem2A_a2_l1 :
    Tendsto (fun n : NatGe2 ↦ ∫ R, |(R.fringeOccurrenceCount patternA2 : ℝ)| ∂(rtcMeasure n))
      atTop (𝓝 0) :=
  theorem2A_l1_rtc patternA2 (fun h ↦ countA2 h) fringeOccurrenceCount_patternA2
    tendsto_l1_a2_forward

/-- **Theorem 2(A) (convergence in probability)** for pattern `(a-i)` on
`RankedTreeChildNetwork`. -/
theorem theorem2A_a1_prob {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : NatGe2 ↦ (rtcMeasure n).real
      {R : RankedTreeChildNetwork n.1 |
        ε ≤ |(R.fringeOccurrenceCount patternA1 : ℝ) - 0|}) atTop (𝓝 0) :=
  tendsto_measure_ge_of_tendsto_l1 (Eventually.of_forall fun _ ↦ Integrable.of_finite)
    (by simpa only [sub_zero] using theorem2A_a1_l1) hε

/-- **Theorem 2(A) (convergence in probability)** for pattern `(a-ii)` on
`RankedTreeChildNetwork`. -/
theorem theorem2A_a2_prob {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : NatGe2 ↦ (rtcMeasure n).real
      {R : RankedTreeChildNetwork n.1 |
        ε ≤ |(R.fringeOccurrenceCount patternA2 : ℝ) - 0|}) atTop (𝓝 0) :=
  tendsto_measure_ge_of_tendsto_l1 (Eventually.of_forall fun _ ↦ Integrable.of_finite)
    (by simpa only [sub_zero] using theorem2A_a2_l1) hε

/-- **Theorem 2(A) (convergence in distribution to `0`)** for pattern `(a-i)`. -/
theorem theorem2A_a1_dist :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (R.fringeOccurrenceCount patternA1 : ℝ))
      atTop id rtcMeasure (Measure.dirac (0 : ℝ)) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternA1 (fun h ↦ countA1 h)
      fringeOccurrenceCount_patternA1 n Nat.cast)
    tendstoInDistribution_a1_forward

/-- **Theorem 2(A) (convergence in distribution to `0`)** for pattern `(a-ii)`. -/
theorem theorem2A_a2_dist :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (R.fringeOccurrenceCount patternA2 : ℝ))
      atTop id rtcMeasure (Measure.dirac (0 : ℝ)) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternA2 (fun h ↦ countA2 h)
      fringeOccurrenceCount_patternA2 n Nat.cast)
    tendstoInDistribution_a2_forward

/-- **Theorem 2(B)** for `(b-i)` (`ℕ`-valued): `Poisson(1 / 8)`. -/
theorem theorem2B_b1 :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦ R.fringeOccurrenceCount patternB1)
      atTop id rtcMeasure (ProbabilityTheory.poissonMeasure (1 / 8)) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternB1 (fun h ↦ countB1 h)
      fringeOccurrenceCount_patternB1 n id)
    tendstoInDistribution_b1_forward

/-- **Theorem 2(B)** for `(b-i)` (`ℝ`-valued): `(poissonMeasure (1 / 8)).map Nat.cast`. -/
theorem theorem2B_b1_real :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (R.fringeOccurrenceCount patternB1 : ℝ))
      atTop id rtcMeasure ((ProbabilityTheory.poissonMeasure (1 / 8)).map Nat.cast) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternB1 (fun h ↦ countB1 h)
      fringeOccurrenceCount_patternB1 n Nat.cast)
    tendstoInDistribution_b1_forward_real

/-- **Theorem 2(B)** for `(b-ii)` (`ℕ`-valued): `Poisson(1 / 28)`. -/
theorem theorem2B_b2 :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦ R.fringeOccurrenceCount patternB2)
      atTop id rtcMeasure (ProbabilityTheory.poissonMeasure (1 / 28)) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternB2 (fun h ↦ countB2 h)
      fringeOccurrenceCount_patternB2 n id)
    tendstoInDistribution_b2_forward

/-- **Theorem 2(B)** for `(b-ii)` (`ℝ`-valued): `(poissonMeasure (1 / 28)).map Nat.cast`. -/
theorem theorem2B_b2_real :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (R.fringeOccurrenceCount patternB2 : ℝ))
      atTop id rtcMeasure ((ProbabilityTheory.poissonMeasure (1 / 28)).map Nat.cast) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternB2 (fun h ↦ countB2 h)
      fringeOccurrenceCount_patternB2 n Nat.cast)
    tendstoInDistribution_b2_forward_real

/-- **Theorem 2(B)** for `(b-iii)` (`ℕ`-valued): `Poisson(1 / 56)`. -/
theorem theorem2B_b3 :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦ R.fringeOccurrenceCount patternB3)
      atTop id rtcMeasure (ProbabilityTheory.poissonMeasure (1 / 56)) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternB3 (fun h ↦ countB3 h)
      fringeOccurrenceCount_patternB3 n id)
    tendstoInDistribution_b3_forward

/-- **Theorem 2(B)** for `(b-iii)` (`ℝ`-valued): `(poissonMeasure (1 / 56)).map Nat.cast`. -/
theorem theorem2B_b3_real :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (R.fringeOccurrenceCount patternB3 : ℝ))
      atTop id rtcMeasure ((ProbabilityTheory.poissonMeasure (1 / 56)).map Nat.cast) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternB3 (fun h ↦ countB3 h)
      fringeOccurrenceCount_patternB3 n Nat.cast)
    tendstoInDistribution_b3_forward_real

/-- **Theorem 2(B)** for `(b-iv)` (`ℕ`-valued): `Poisson(1 / 14)`. -/
theorem theorem2B_b4 :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦ R.fringeOccurrenceCount patternB4)
      atTop id rtcMeasure (ProbabilityTheory.poissonMeasure (1 / 14)) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternB4 (fun h ↦ countB4 h)
      fringeOccurrenceCount_patternB4 n id)
    tendstoInDistribution_b4_forward

/-- **Theorem 2(B)** for `(b-iv)` (`ℝ`-valued): `(poissonMeasure (1 / 14)).map Nat.cast`. -/
theorem theorem2B_b4_real :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (R.fringeOccurrenceCount patternB4 : ℝ))
      atTop id rtcMeasure ((ProbabilityTheory.poissonMeasure (1 / 14)).map Nat.cast) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternB4 (fun h ↦ countB4 h)
      fringeOccurrenceCount_patternB4 n Nat.cast)
    tendstoInDistribution_b4_forward_real

/-- **Theorem 2(B)** for `(b-v)` (`ℕ`-valued): `Poisson(1 / 28)`. -/
theorem theorem2B_b5 :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦ R.fringeOccurrenceCount patternB5)
      atTop id rtcMeasure (ProbabilityTheory.poissonMeasure (1 / 28)) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternB5 (fun h ↦ countB5 h)
      fringeOccurrenceCount_patternB5 n id)
    tendstoInDistribution_b5_forward

/-- **Theorem 2(B)** for `(b-v)` (`ℝ`-valued): `(poissonMeasure (1 / 28)).map Nat.cast`. -/
theorem theorem2B_b5_real :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (R.fringeOccurrenceCount patternB5 : ℝ))
      atTop id rtcMeasure ((ProbabilityTheory.poissonMeasure (1 / 28)).map Nat.cast) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternB5 (fun h ↦ countB5 h)
      fringeOccurrenceCount_patternB5 n Nat.cast)
    tendstoInDistribution_b5_forward_real

/-- **Theorem 2(C)** for `(c-i)`: `(X_n - (4/77) n) / (√(4575916/137582445) √n) → N(0, 1)`. -/
theorem theorem2C_c1 :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount patternC1 : ℝ) - (4 / 77 : ℝ) * (n.1 : ℝ)) /
          (Real.sqrt (4575916 / 137582445) * Real.sqrt (n.1 : ℝ)))
      atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternC1 (fun h ↦ countC1 h)
      fringeOccurrenceCount_patternC1 n
      (fun k ↦ ((k : ℝ) - (4 / 77 : ℝ) * (n.1 : ℝ)) /
        (Real.sqrt (4575916 / 137582445) * Real.sqrt (n.1 : ℝ))))
    tendstoInDistribution_c1_forward

/-- **Theorem 2(C)** for `(c-ii)`: `(X_n - (2/77) n) / (√(2930764/137582445) √n) → N(0, 1)`. -/
theorem theorem2C_c2 :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount patternC2 : ℝ) - (2 / 77 : ℝ) * (n.1 : ℝ)) /
          (Real.sqrt (2930764 / 137582445) * Real.sqrt (n.1 : ℝ)))
      atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_comp_fringe_bridge patternC2 (fun h ↦ countC2 h)
      fringeOccurrenceCount_patternC2 n
      (fun k ↦ ((k : ℝ) - (2 / 77 : ℝ) * (n.1 : ℝ)) /
        (Real.sqrt (2930764 / 137582445) * Real.sqrt (n.1 : ℝ))))
    tendstoInDistribution_c2_forward

/-- Bundled **Theorem 2** combining parts `(A)`, `(B)`, and `(C)` over all
nine height-`2` fringe patterns on `(RankedTreeChildNetwork n.1, rtcMeasure n)`. -/
theorem theorem2_height2_limits :
    (Tendsto (fun n : NatGe2 ↦ ∫ R, |(R.fringeOccurrenceCount patternA1 : ℝ)| ∂(rtcMeasure n))
        atTop (𝓝 0) ∧
      Tendsto (fun n : NatGe2 ↦ ∫ R, |(R.fringeOccurrenceCount patternA2 : ℝ)| ∂(rtcMeasure n))
        atTop (𝓝 0)) ∧
    (TendstoInDistribution (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        R.fringeOccurrenceCount patternB1) atTop id rtcMeasure
        (ProbabilityTheory.poissonMeasure (1 / 8)) ∧
      TendstoInDistribution (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        R.fringeOccurrenceCount patternB2) atTop id rtcMeasure
        (ProbabilityTheory.poissonMeasure (1 / 28)) ∧
      TendstoInDistribution (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        R.fringeOccurrenceCount patternB3) atTop id rtcMeasure
        (ProbabilityTheory.poissonMeasure (1 / 56)) ∧
      TendstoInDistribution (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        R.fringeOccurrenceCount patternB4) atTop id rtcMeasure
        (ProbabilityTheory.poissonMeasure (1 / 14)) ∧
      TendstoInDistribution (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        R.fringeOccurrenceCount patternB5) atTop id rtcMeasure
        (ProbabilityTheory.poissonMeasure (1 / 28))) ∧
    (TendstoInDistribution (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount patternC1 : ℝ) - (4 / 77 : ℝ) * (n.1 : ℝ)) /
          (Real.sqrt (4575916 / 137582445) * Real.sqrt (n.1 : ℝ)))
        atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1) ∧
      TendstoInDistribution (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount patternC2 : ℝ) - (2 / 77 : ℝ) * (n.1 : ℝ)) /
          (Real.sqrt (2930764 / 137582445) * Real.sqrt (n.1 : ℝ)))
        atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1)) :=
  ⟨⟨theorem2A_a1_l1, theorem2A_a2_l1⟩,
    ⟨theorem2B_b1, theorem2B_b2, theorem2B_b3, theorem2B_b4, theorem2B_b5⟩,
    ⟨theorem2C_c1, theorem2C_c2⟩⟩

/-! ### 4. Proposition 2, Proposition 3, Height-`3` CLTs, and Conjecture 1 Consistency -/

/-- **Proposition 2(a)**: `L¹` vanishing of the height-`3`
overlapping pattern for `(b-i)` on `RankedTreeChildNetwork`. -/
theorem proposition2a_overlapB1_l1 :
    Tendsto
      (fun n : NatGe2 ↦ ∫ R, |(R.fringeOccurrenceCount overlapB1Pattern : ℝ)| ∂(rtcMeasure n))
      atTop (𝓝 0) :=
  theorem2A_l1_rtc overlapB1Pattern (fun h ↦ countOverlapB1 h)
    fringeOccurrenceCount_overlapB1Pattern tendsto_l1_overlapB1_forward

/-- **Proposition 2(b) (`ℕ × ℕ`-valued)**: joint convergence in law of
`(X_n, C_n)` on `RankedTreeChildNetwork` to `Poisson(1 / 8) ⊗ Poisson(1 / 4)`. -/
theorem proposition2b_b1_cherry_joint :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (R.fringeOccurrenceCount patternB1, R.fringeOccurrenceCount cherryPattern))
      atTop id rtcMeasure
      ((ProbabilityTheory.poissonMeasure (1 / 8)).prod
        (ProbabilityTheory.poissonMeasure (1 / 4))) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_of_eq_forward n
      (fun R ↦ (R.fringeOccurrenceCount patternB1, R.fringeOccurrenceCount cherryPattern))
      (fun h ↦ (countB1 h, cherryCount h)) fun h _ ↦ by
        simp [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
          fringeOccurrenceCount_patternB1, fringeOccurrenceCount_cherryPattern])
    tendstoInDistribution_b1_cherry_forward

/-- **Proposition 2(b) (`ℝ × ℝ`-valued)**: joint convergence in law of `((X_n : ℝ), (C_n : ℝ))` on
`RankedTreeChildNetwork` to `((poissonMeasure (1 / 8)).map Nat.cast) ⊗
((poissonMeasure (1 / 4)).map Nat.cast)`. -/
theorem proposition2b_b1_cherry_joint_real :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount patternB1 : ℝ), (R.fringeOccurrenceCount cherryPattern : ℝ)))
      atTop id rtcMeasure
      (((ProbabilityTheory.poissonMeasure (1 / 8)).map Nat.cast).prod
        ((ProbabilityTheory.poissonMeasure (1 / 4)).map Nat.cast)) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_of_eq_forward n
      (fun R ↦ ((R.fringeOccurrenceCount patternB1 : ℝ),
        (R.fringeOccurrenceCount cherryPattern : ℝ)))
      (fun h ↦ ((countB1 h : ℝ), (cherryCount h : ℝ))) fun h _ ↦ by
        simp [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
          fringeOccurrenceCount_patternB1, fringeOccurrenceCount_cherryPattern])
    tendstoInDistribution_b1_cherry_forward_real

/-- **Proposition 3 on `RankedTreeChildNetwork`** (corrected `1 / √n`
scaling): trivariate centered CLT `(1 / √n) • (Y_n - τ_n, X_n - ρ_n, T_n - μ_n) → N(0, sigmaC1)`.
-/
theorem proposition3_c1_trivariate_clt :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (1 / Real.sqrt (n.1 : ℝ)) •
          toLp 2 ![((R.fringeOccurrenceCount overlapC1Pattern : ℝ) - meanOverlapC1 n.1),
            ((R.fringeOccurrenceCount patternC1 : ℝ) - meanC1 n.1),
            ((R.fringeOccurrenceCount tridentPattern : ℝ) - tridentMean n.1)])
      atTop id rtcMeasure (ProbabilityTheory.multivariateGaussian 0 sigmaC1) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_of_eq_forward n
      (fun R ↦ (1 / Real.sqrt (n.1 : ℝ)) •
        toLp 2 ![((R.fringeOccurrenceCount overlapC1Pattern : ℝ) - meanOverlapC1 n.1),
          ((R.fringeOccurrenceCount patternC1 : ℝ) - meanC1 n.1),
          ((R.fringeOccurrenceCount tridentPattern : ℝ) - tridentMean n.1)])
      (fun h ↦ (1 / Real.sqrt (n.1 : ℝ)) •
        toLp 2 ![((countOverlapC1 h : ℝ) - meanOverlapC1 n.1),
          ((countC1 h : ℝ) - meanC1 n.1), ((tridentCount h : ℝ) - tridentMean n.1)])
      fun h _ ↦ by
        simp [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
          fringeOccurrenceCount_overlapC1Pattern, fringeOccurrenceCount_patternC1,
          fringeOccurrenceCount_tridentPattern])
    tendstoInDistribution_c1_trivariate_forward

/-- Trivariate centered CLT on `RankedTreeChildNetwork` for `(c-ii)` with covariance `sigmaC2`. -/
theorem proposition3_c2_trivariate_clt :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        (1 / Real.sqrt (n.1 : ℝ)) •
          toLp 2 ![((R.fringeOccurrenceCount overlapC2Pattern : ℝ) - meanOverlapC2 n.1),
            ((R.fringeOccurrenceCount patternC2 : ℝ) - meanC2 n.1),
            ((R.fringeOccurrenceCount tridentPattern : ℝ) - tridentMean n.1)])
      atTop id rtcMeasure (ProbabilityTheory.multivariateGaussian 0 sigmaC2) :=
  tendstoInDistribution_rtc_of_map_eq (fun n ↦
    map_rtcMeasure_of_eq_forward n
      (fun R ↦ (1 / Real.sqrt (n.1 : ℝ)) •
        toLp 2 ![((R.fringeOccurrenceCount overlapC2Pattern : ℝ) - meanOverlapC2 n.1),
          ((R.fringeOccurrenceCount patternC2 : ℝ) - meanC2 n.1),
          ((R.fringeOccurrenceCount tridentPattern : ℝ) - tridentMean n.1)])
      (fun h ↦ (1 / Real.sqrt (n.1 : ℝ)) •
        toLp 2 ![((countOverlapC2 h : ℝ) - meanOverlapC2 n.1),
          ((countC2 h : ℝ) - meanC2 n.1), ((tridentCount h : ℝ) - tridentMean n.1)])
      fun h _ ↦ by
        simp [RankedTreeChildNetwork.fringeOccurrenceCount_mk,
          fringeOccurrenceCount_overlapC2Pattern, fringeOccurrenceCount_patternC2,
          fringeOccurrenceCount_tridentPattern])
    tendstoInDistribution_c2_trivariate_forward

private lemma tendsto_inv_sqrt_rtc : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop).congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, inv_eq_one_div]

private lemma tendsto_shift_div_sqrt_of_expansion {m : ℕ → ℝ} {μ : ℝ}
    (hexp : ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ m n / (n : ℝ)) lam ∧ lam 0 = μ) :
    Tendsto (fun n : NatGe2 ↦ (m n.1 - μ * (n.1 : ℝ)) / Real.sqrt (n.1 : ℝ)) atTop (𝓝 0) := by
  obtain ⟨lam, hlam, hlam0⟩ := hexp
  have hmul := (hlam0 ▸ hlam.tendsto_mul_sub_lam_zero).mul tendsto_inv_sqrt_rtc
  rw [mul_zero] at hmul
  refine (tendsto_natGe2_atTop_iff
    (f := fun n : ℕ ↦ (m n - μ * (n : ℝ)) / Real.sqrt (n : ℝ))).mpr
    (hmul.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only; field_simp [hn0]

/-- Marginal normal CLT for the height-`3` overlapping `(c-i)` pattern (`Conjecture 1`, Section 4):
`(Y_n - (4 / 735) n) / (√(1002796 / 203664825) √n) → N(0, 1)`. -/
theorem overlapC1_clt_rtc :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount overlapC1Pattern : ℝ) - (4 / 735 : ℝ) * (n.1 : ℝ)) /
          (Real.sqrt (1002796 / 203664825) * Real.sqrt (n.1 : ℝ)))
      atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1) := by
  let σ : ℝ := Real.sqrt (1002796 / 203664825)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
  have hcoord := tendstoInDistribution_coord_of_multivariateGaussian_fin3 sigmaC1_posSemidef 0
    (by simp only [sigmaC1_00]; norm_num) proposition3_c1_trivariate_clt
  have hfn : (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((1 / Real.sqrt (n.1 : ℝ)) •
          toLp 2 ![((R.fringeOccurrenceCount overlapC1Pattern : ℝ) - meanOverlapC1 n.1),
            ((R.fringeOccurrenceCount patternC1 : ℝ) - meanC1 n.1),
            ((R.fringeOccurrenceCount tridentPattern : ℝ) - tridentMean n.1)]) 0 /
          Real.sqrt (sigmaC1 0 0)) =
      fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount overlapC1Pattern : ℝ) - meanOverlapC1 n.1) /
          (σ * Real.sqrt (n.1 : ℝ)) := by
    ext n R
    simp only [σ, sigmaC1_00, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      one_div]
    ring
  rw [hfn] at hcoord
  exact tendstoInDistribution_shift_mean_real hσ hcoord
    (tendsto_shift_div_sqrt_of_expansion exists_hasCompleteAsymptoticExpansion_meanOverlapC1_div)

/-- Marginal normal CLT for the height-`3` overlapping `(c-ii)` pattern (`Conjecture 1`, analog):
`(Y_n - (1 / 735) n) / (√(270496 / 203664825) √n) → N(0, 1)`. -/
theorem overlapC2_clt_rtc :
    TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount overlapC2Pattern : ℝ) - (1 / 735 : ℝ) * (n.1 : ℝ)) /
          (Real.sqrt (270496 / 203664825) * Real.sqrt (n.1 : ℝ)))
      atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1) := by
  let σ : ℝ := Real.sqrt (270496 / 203664825)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
  have hcoord := tendstoInDistribution_coord_of_multivariateGaussian_fin3 sigmaC2_posSemidef 0
    (by simp only [sigmaC2_00]; norm_num) proposition3_c2_trivariate_clt
  have hfn : (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((1 / Real.sqrt (n.1 : ℝ)) •
          toLp 2 ![((R.fringeOccurrenceCount overlapC2Pattern : ℝ) - meanOverlapC2 n.1),
            ((R.fringeOccurrenceCount patternC2 : ℝ) - meanC2 n.1),
            ((R.fringeOccurrenceCount tridentPattern : ℝ) - tridentMean n.1)]) 0 /
          Real.sqrt (sigmaC2 0 0)) =
      fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount overlapC2Pattern : ℝ) - meanOverlapC2 n.1) /
          (σ * Real.sqrt (n.1 : ℝ)) := by
    ext n R
    simp only [σ, sigmaC2_00, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      one_div]
    ring
  rw [hfn] at hcoord
  exact tendstoInDistribution_shift_mean_real hσ hcoord
    (tendsto_shift_div_sqrt_of_expansion exists_hasCompleteAsymptoticExpansion_meanOverlapC2_div)

/-- Heights and predicted `Conjecture 1` limit regimes of all `14` concrete patterns of heights
`1`, `2`, and `3`. -/
theorem conjecture1_predictedRegimes :
    (cherryPattern.height = 1 ∧ cherryPattern.predictedRegime = .poisson) ∧
    (tridentPattern.height = 1 ∧ tridentPattern.predictedRegime = .normal) ∧
    (patternA1.height = 2 ∧ patternA1.predictedRegime = .degenerate) ∧
    (patternA2.height = 2 ∧ patternA2.predictedRegime = .degenerate) ∧
    (patternB1.height = 2 ∧ patternB1.predictedRegime = .poisson) ∧
    (patternB2.height = 2 ∧ patternB2.predictedRegime = .poisson) ∧
    (patternB3.height = 2 ∧ patternB3.predictedRegime = .poisson) ∧
    (patternB4.height = 2 ∧ patternB4.predictedRegime = .poisson) ∧
    (patternB5.height = 2 ∧ patternB5.predictedRegime = .poisson) ∧
    (patternC1.height = 2 ∧ patternC1.predictedRegime = .normal) ∧
    (patternC2.height = 2 ∧ patternC2.predictedRegime = .normal) ∧
    (overlapB1Pattern.height = 3 ∧ overlapB1Pattern.predictedRegime = .degenerate) ∧
    (overlapC1Pattern.height = 3 ∧ overlapC1Pattern.predictedRegime = .normal) ∧
    (overlapC2Pattern.height = 3 ∧ overlapC2Pattern.predictedRegime = .normal) := by
  decide

/-- Predicted limit-law trichotomy clause of `Conjecture 1` (`FringePatternLimitConjecture`)
evaluated on a concrete fringe pattern `F : FringePattern k`. -/
@[expose] noncomputable def conjectureCase {k : ℕ} (F : FringePattern k) : Prop :=
  let X : (n : NatGe2) → RankedTreeChildNetwork n.1 → ℝ :=
    fun _ R ↦ (R.fringeOccurrenceCount F : ℝ)
  match F.predictedRegime with
  | .degenerate => Tendsto (fun n ↦ ∫ R, |X n R| ∂(rtcMeasure n)) atTop (𝓝 0)
  | .poisson => ∃ lam : ℝ≥0, 0 < lam ∧ TendstoInDistribution
      (fun n : NatGe2 ↦ RankedTreeChildNetwork.fringeOccurrenceCount (n := n.1) F)
      atTop id rtcMeasure (ProbabilityTheory.poissonMeasure lam)
  | .normal => ∃ μ σ : ℝ, 0 < μ ∧ 0 < σ ∧ TendstoInDistribution
      (fun n ↦ fun R ↦ (X n R - μ * (n.1 : ℝ)) / (σ * Real.sqrt (n.1 : ℝ)))
      atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1)

/-- Unfolding characterization of `conjectureCase`. -/
theorem conjectureCase_def {k : ℕ} (F : FringePattern k) :
    conjectureCase F =
      (let X : (n : NatGe2) → RankedTreeChildNetwork n.1 → ℝ :=
        fun _ R ↦ (R.fringeOccurrenceCount F : ℝ)
      match F.predictedRegime with
      | .degenerate => Tendsto (fun n ↦ ∫ R, |X n R| ∂(rtcMeasure n)) atTop (𝓝 0)
      | .poisson => ∃ lam : ℝ≥0, 0 < lam ∧ TendstoInDistribution
          (fun n : NatGe2 ↦ RankedTreeChildNetwork.fringeOccurrenceCount (n := n.1) F)
          atTop id rtcMeasure (ProbabilityTheory.poissonMeasure lam)
      | .normal => ∃ μ σ : ℝ, 0 < μ ∧ 0 < σ ∧ TendstoInDistribution
          (fun n ↦ fun R ↦ (X n R - μ * (n.1 : ℝ)) / (σ * Real.sqrt (n.1 : ℝ)))
          atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1)) := by
  rfl

/-- Every positive-height fringe pattern `F` satisfies `conjectureCase F` under
`FringePatternLimitConjecture`. -/
theorem conjectureCase_of_conjecture1 {k : ℕ} (F : FringePattern k) (hF : 1 ≤ F.height)
    (hconj : FringePatternLimitConjecture) : conjectureCase F :=
  (fringePatternLimitConjecture_iff.mp hconj) F hF

private lemma conjectureCase_of_degenerate {k : ℕ} {F : FringePattern k}
    (hreg : F.predictedRegime = .degenerate)
    (h : Tendsto (fun n : NatGe2 ↦ ∫ R, |(R.fringeOccurrenceCount F : ℝ)| ∂(rtcMeasure n))
      atTop (𝓝 0)) : conjectureCase F := by
  rw [conjectureCase, hreg]; exact h

private lemma conjectureCase_of_poisson {k : ℕ} {F : FringePattern k}
    (hreg : F.predictedRegime = .poisson) (lam : ℝ≥0) (hlam : 0 < lam)
    (h : TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦ R.fringeOccurrenceCount F)
      atTop id rtcMeasure (ProbabilityTheory.poissonMeasure lam)) : conjectureCase F := by
  rw [conjectureCase, hreg]; exact ⟨lam, hlam, h⟩

private lemma conjectureCase_of_normal {k : ℕ} {F : FringePattern k}
    (hreg : F.predictedRegime = .normal) (μ σ : ℝ) (hμ : 0 < μ) (hσ : 0 < σ)
    (h : TendstoInDistribution
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount F : ℝ) - μ * (n.1 : ℝ)) / (σ * Real.sqrt (n.1 : ℝ)))
      atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1)) : conjectureCase F := by
  rw [conjectureCase, hreg]; exact ⟨μ, σ, hμ, hσ, h⟩

/-- Consistency of **Conjecture 1** (`FringePatternLimitConjecture`, ): every one of
the `14` concrete patterns of heights `1`, `2`, and `3` unconditionally satisfies its predicted
asymptotic limit-law trichotomy clause on `(RankedTreeChildNetwork n.1, rtcMeasure n)`. -/
theorem conjecture1_verified_patterns :
    conjectureCase cherryPattern ∧ conjectureCase tridentPattern ∧
    conjectureCase patternA1 ∧ conjectureCase patternA2 ∧
    conjectureCase patternB1 ∧ conjectureCase patternB2 ∧
    conjectureCase patternB3 ∧ conjectureCase patternB4 ∧
    conjectureCase patternB5 ∧ conjectureCase patternC1 ∧
    conjectureCase patternC2 ∧ conjectureCase overlapB1Pattern ∧
    conjectureCase overlapC1Pattern ∧ conjectureCase overlapC2Pattern := by
  have htr :
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount tridentPattern : ℝ) - (n.1 : ℝ) / 7) /
          Real.sqrt (24 * (n.1 : ℝ) / 637)) =
      (fun (n : NatGe2) (R : RankedTreeChildNetwork n.1) ↦
        ((R.fringeOccurrenceCount tridentPattern : ℝ) - (1 / 7 : ℝ) * (n.1 : ℝ)) /
          (Real.sqrt (24 / 637) * Real.sqrt (n.1 : ℝ))) := by
    ext n R
    rw [show 24 * (n.1 : ℝ) / 637 = (24 / 637 : ℝ) * (n.1 : ℝ) by ring,
      Real.sqrt_mul (by norm_num), show (n.1 : ℝ) / 7 = (1 / 7 : ℝ) * (n.1 : ℝ) by ring]
  exact ⟨conjectureCase_of_poisson (by decide) (1 / 4) (by norm_num)
      bienvenuLambertSteel_cherry_poisson,
    conjectureCase_of_normal (by decide) (1 / 7) (Real.sqrt (24 / 637)) (by norm_num)
      (Real.sqrt_pos.mpr (by norm_num)) (htr ▸ theorem1_trident_clt),
    conjectureCase_of_degenerate (by decide) theorem2A_a1_l1,
    conjectureCase_of_degenerate (by decide) theorem2A_a2_l1,
    conjectureCase_of_poisson (by decide) (1 / 8) (by norm_num) theorem2B_b1,
    conjectureCase_of_poisson (by decide) (1 / 28) (by norm_num) theorem2B_b2,
    conjectureCase_of_poisson (by decide) (1 / 56) (by norm_num) theorem2B_b3,
    conjectureCase_of_poisson (by decide) (1 / 14) (by norm_num) theorem2B_b4,
    conjectureCase_of_poisson (by decide) (1 / 28) (by norm_num) theorem2B_b5,
    conjectureCase_of_normal (by decide) (4 / 77) (Real.sqrt (4575916 / 137582445))
      (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) theorem2C_c1,
    conjectureCase_of_normal (by decide) (2 / 77) (Real.sqrt (2930764 / 137582445))
      (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) theorem2C_c2,
    conjectureCase_of_degenerate (by decide) proposition2a_overlapB1_l1,
    conjectureCase_of_normal (by decide) (4 / 735) (Real.sqrt (1002796 / 203664825))
      (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) overlapC1_clt_rtc,
    conjectureCase_of_normal (by decide) (1 / 735) (Real.sqrt (270496 / 203664825))
      (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) overlapC2_clt_rtc⟩

/-- Every positive-height pattern `F` among the `14` concrete patterns yields the same clause under
`FringePatternLimitConjecture` as unconditionally proved in `conjecture1_verified_patterns`. -/
theorem conjecture1_implies_verified_patterns (hconj : FringePatternLimitConjecture) :
    conjectureCase cherryPattern ∧ conjectureCase tridentPattern ∧
    conjectureCase patternA1 ∧ conjectureCase patternA2 ∧
    conjectureCase patternB1 ∧ conjectureCase patternB2 ∧
    conjectureCase patternB3 ∧ conjectureCase patternB4 ∧
    conjectureCase patternB5 ∧ conjectureCase patternC1 ∧
    conjectureCase patternC2 ∧ conjectureCase overlapB1Pattern ∧
    conjectureCase overlapC1Pattern ∧ conjectureCase overlapC2Pattern :=
  ⟨conjectureCase_of_conjecture1 cherryPattern (by decide) hconj,
    conjectureCase_of_conjecture1 tridentPattern (by decide) hconj,
    conjectureCase_of_conjecture1 patternA1 (by decide) hconj,
    conjectureCase_of_conjecture1 patternA2 (by decide) hconj,
    conjectureCase_of_conjecture1 patternB1 (by decide) hconj,
    conjectureCase_of_conjecture1 patternB2 (by decide) hconj,
    conjectureCase_of_conjecture1 patternB3 (by decide) hconj,
    conjectureCase_of_conjecture1 patternB4 (by decide) hconj,
    conjectureCase_of_conjecture1 patternB5 (by decide) hconj,
    conjectureCase_of_conjecture1 patternC1 (by decide) hconj,
    conjectureCase_of_conjecture1 patternC2 (by decide) hconj,
    conjectureCase_of_conjecture1 overlapB1Pattern (by decide) hconj,
    conjectureCase_of_conjecture1 overlapC1Pattern (by decide) hconj,
    conjectureCase_of_conjecture1 overlapC2Pattern (by decide) hconj⟩

end Papers.arxiv_2204_07676
