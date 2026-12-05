module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien, "Erd\"os-R\'enyi
   Poissonized", arXiv:2211.01828, https://arxiv.org/abs/2211.01828. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Papers.arxiv_2211_01828.GiantComponent
public import TauCeti.Combinatorics.SimpleGraph.Maps

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Probability.Moments.Variance
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Depoissonization Sandwich (`eq:sandwhich`) and Fixed-Size `G(n, c / n)` Phase Transition

This module formalizes the depoissonization sandwich (`\label{paragraph:back}`,
`\label{eq:sandwhich}`) from Section 2.1 of Nicolas Curien's *Erdős–Rényi Poissonized*
(`arXiv:2211.01828`, lines 259–261) and deduces the Gilbert–Erdős–Rényi giant component phase
transition for `SimpleGraph.binomialRandom (Fin n) (sparseEdgeProb c n)`:

1. **Sandwich Poisson intensities & Chebyshev concentration**: `sandwichAlphaMinus`,
   `sandwichAlphaPlus`, `tendsto_sandwichAlphaMinus_div`, `tendsto_sandwichAlphaPlus_div`,
   `tendsto_poisson_sandwich_le`, and `tendsto_poisson_sandwich_ge`.
2. **Pullback invariance & explicit `eq:sandwhich` coupling**: `map_comap_binomialRandom`,
   `sandwichMeasure`, and `eq_sandwich_coupling` coupling `G(N_-, p) ⊂ G(n, p) ⊂ G(N_+, p)` on
   `ℕ × ℕ × SimpleGraph ℕ` with exact marginal laws and vertex inclusions on `{N_- ≤ n ≤ N_+}`.
3. **Gilbert–Erdős–Rényi phase transition for `G(n, c / n)`**: `erdos_renyi_subcritical_giant`,
   `erdos_renyi_supercritical_max`, `erdos_renyi_supercritical_second`, and
   `erdos_renyi_supercritical_unique`.

## Source correspondence

`PoissonER.tex` (lines 259–261):
- Paragraph `\label{paragraph:back}` and equation `\label{eq:sandwhich}`:
  `sandwichAlphaMinus`, `sandwichAlphaPlus`, `tendsto_sandwichAlphaMinus_div`,
  `tendsto_sandwichAlphaPlus_div`, `tendsto_poisson_sandwich_le`, `tendsto_poisson_sandwich_ge`,
  `map_comap_binomialRandom`, `sandwichMeasure`, `eq_sandwich_coupling`,
  `erdos_renyi_subcritical_giant`, `erdos_renyi_supercritical_max`,
  `erdos_renyi_supercritical_second`, `erdos_renyi_supercritical_unique`.
-/

public section

namespace Papers.arxiv_2211_01828

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal NNReal Finset

/-! ### 1. Sandwich Intensities and Poisson Concentration -/

/-- Lower Poissonization intensity `α_-(n) = (n - n^{7/12})_+` for the depoissonization sandwich
(`eq:sandwhich`). -/
@[expose] noncomputable def sandwichAlphaMinus (n : ℕ) : ℝ≥0 :=
  Real.toNNReal ((n : ℝ) - (n : ℝ) ^ ((7 : ℝ) / 12))

/-- Definitional unfolding of `sandwichAlphaMinus`. -/
theorem sandwichAlphaMinus_def (n : ℕ) :
    sandwichAlphaMinus n = Real.toNNReal ((n : ℝ) - (n : ℝ) ^ ((7 : ℝ) / 12)) := rfl

/-- Upper Poissonization intensity `α_+(n) = n + n^{7/12}` for the depoissonization sandwich
(`eq:sandwhich`). -/
@[expose] noncomputable def sandwichAlphaPlus (n : ℕ) : ℝ≥0 :=
  Real.toNNReal ((n : ℝ) + (n : ℝ) ^ ((7 : ℝ) / 12))

/-- Definitional unfolding of `sandwichAlphaPlus`. -/
theorem sandwichAlphaPlus_def (n : ℕ) :
    sandwichAlphaPlus n = Real.toNNReal ((n : ℝ) + (n : ℝ) ^ ((7 : ℝ) / 12)) := rfl

private lemma rpow_seven_twelfths_le_self {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((7 : ℝ) / 12) ≤ (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hle : (7 : ℝ) / 12 ≤ 1 := by norm_num
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hle

private lemma coe_sandwichAlphaMinus {n : ℕ} (hn : 1 ≤ n) :
    (sandwichAlphaMinus n : ℝ) = (n : ℝ) - (n : ℝ) ^ ((7 : ℝ) / 12) := by
  rw [sandwichAlphaMinus_def, Real.coe_toNNReal _ (sub_nonneg.mpr (rpow_seven_twelfths_le_self hn))]

private lemma coe_sandwichAlphaPlus (n : ℕ) :
    (sandwichAlphaPlus n : ℝ) = (n : ℝ) + (n : ℝ) ^ ((7 : ℝ) / 12) := by
  rw [sandwichAlphaPlus_def, Real.coe_toNNReal _ (by positivity)]

private lemma tendsto_rpow_seven_twelfths_div :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((7 : ℝ) / 12) / (n : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((5 : ℝ) / 12))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 12)).comp tendsto_natCast_atTop_atTop
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc (n : ℝ) ^ (-((5 : ℝ) / 12))
      = (n : ℝ) ^ (((7 : ℝ) / 12) - 1) := by norm_num
    _ = (n : ℝ) ^ ((7 : ℝ) / 12) / (n : ℝ) ^ (1 : ℝ) := Real.rpow_sub hnR _ _
    _ = (n : ℝ) ^ ((7 : ℝ) / 12) / (n : ℝ) := by rw [Real.rpow_one]

/-- Asymptotic normalization `sandwichAlphaMinus n / n → 1`. -/
theorem tendsto_sandwichAlphaMinus_div :
    Tendsto (fun n : ℕ ↦ (sandwichAlphaMinus n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ) ^ ((7 : ℝ) / 12) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_rpow_seven_twelfths_div
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [coe_sandwichAlphaMinus hn, sub_div, div_self hnR]

/-- Asymptotic normalization `sandwichAlphaPlus n / n → 1`. -/
theorem tendsto_sandwichAlphaPlus_div :
    Tendsto (fun n : ℕ ↦ (sandwichAlphaPlus n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ) ^ ((7 : ℝ) / 12) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_rpow_seven_twelfths_div
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [coe_sandwichAlphaPlus n, add_div, div_self hnR]

private lemma poissonMeasure_chebyshev (r : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    ProbabilityTheory.poissonMeasure r {m : ℕ | t ≤ |(m : ℝ) - (r : ℝ)|} ≤
      ENNReal.ofReal ((r : ℝ) / t ^ 2) := by
  have hmem : MemLp (fun m : ℕ ↦ (m : ℝ)) 2 (ProbabilityTheory.poissonMeasure r) := by
    have h := TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
    exact (memLp_map_measure_iff h.aestronglyMeasurable
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable).mp h
  have h := ProbabilityTheory.meas_ge_le_variance_div_sq hmem ht
  simpa only [TauCeti.Probability.integral_natCast_poissonMeasure,
    TauCeti.Probability.variance_natCast_poissonMeasure] using h

private lemma tendsto_rpow_neg_one_sixth :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * (n : ℝ) ^ (-((1 : ℝ) / 6)))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((1 : ℝ) / 6))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-((1 : ℝ) / 6))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hbase.const_mul (2 : ℝ)
  have hE := (ENNReal.continuous_ofReal.tendsto 0).comp hR
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using hE

private lemma two_mul_div_rpow_seven_sixths {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) / (n : ℝ) ^ ((7 : ℝ) / 6) = 2 * (n : ℝ) ^ (-((1 : ℝ) / 6)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [mul_div_assoc]
  congr 1
  calc (n : ℝ) / (n : ℝ) ^ ((7 : ℝ) / 6)
      = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((7 : ℝ) / 6) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 6) := (Real.rpow_sub hnR _ _).symm
    _ = (n : ℝ) ^ (-((1 : ℝ) / 6)) := by norm_num

/-- Chebyshev concentration `ℙ(Poisson(n - n^{7/12}) ≤ n) → 1`. -/
theorem tendsto_poisson_sandwich_le :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.poissonMeasure (sandwichAlphaMinus n) {m | m ≤ n})
      atTop (𝓝 1) := by
  have hcompl : Tendsto (fun n : ℕ ↦
      ProbabilityTheory.poissonMeasure (sandwichAlphaMinus n) {m | m ≤ n}ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_rpow_neg_one_sixth (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    set t : ℝ := (n : ℝ) ^ ((7 : ℝ) / 12)
    have ht : 0 < t := Real.rpow_pos_of_pos hnR _
    have hsub : {m : ℕ | m ≤ n}ᶜ ⊆
        {m : ℕ | t ≤ |(m : ℝ) - (sandwichAlphaMinus n : ℝ)|} := fun m hm ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hm ⊢
      rw [coe_sandwichAlphaMinus hn1, abs_of_nonneg (by linarith [Nat.cast_lt (α := ℝ).mpr hm])]
      linarith [Nat.cast_lt (α := ℝ).mpr hm]
    have hsq : t ^ 2 = (n : ℝ) ^ ((7 : ℝ) / 6) := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
    have hdiv_le : (sandwichAlphaMinus n : ℝ) / t ^ 2 ≤ 2 * (n : ℝ) ^ (-((1 : ℝ) / 6)) := by
      rw [coe_sandwichAlphaMinus hn1, hsq, ← two_mul_div_rpow_seven_sixths hn1]
      exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hnR _).le
    exact (measure_mono hsub).trans ((poissonMeasure_chebyshev (sandwichAlphaMinus n) ht).trans
      (ENNReal.ofReal_le_ofReal hdiv_le))
  have h1 := ENNReal.Tendsto.sub tendsto_const_nhds hcompl (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h1
  refine h1.congr fun n ↦ ?_
  rw [prob_compl_eq_one_sub (Set.to_countable _).measurableSet,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- Chebyshev concentration `ℙ(Poisson(n + n^{7/12}) ≥ n) → 1`. -/
theorem tendsto_poisson_sandwich_ge :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.poissonMeasure (sandwichAlphaPlus n) {m | n ≤ m})
      atTop (𝓝 1) := by
  have hcompl : Tendsto (fun n : ℕ ↦
      ProbabilityTheory.poissonMeasure (sandwichAlphaPlus n) {m | n ≤ m}ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_rpow_neg_one_sixth (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    set t : ℝ := (n : ℝ) ^ ((7 : ℝ) / 12)
    have ht : 0 < t := Real.rpow_pos_of_pos hnR _
    have hsub : {m : ℕ | n ≤ m}ᶜ ⊆
        {m : ℕ | t ≤ |(m : ℝ) - (sandwichAlphaPlus n : ℝ)|} := fun m hm ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hm ⊢
      rw [coe_sandwichAlphaPlus n, abs_sub_comm,
        abs_of_nonneg (by linarith [Nat.cast_lt (α := ℝ).mpr hm])]
      linarith [Nat.cast_lt (α := ℝ).mpr hm]
    have hsq : t ^ 2 = (n : ℝ) ^ ((7 : ℝ) / 6) := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
    have hdiv_le : (sandwichAlphaPlus n : ℝ) / t ^ 2 ≤ 2 * (n : ℝ) ^ (-((1 : ℝ) / 6)) := by
      rw [coe_sandwichAlphaPlus n, hsq, ← two_mul_div_rpow_seven_sixths hn1]
      exact div_le_div_of_nonneg_right (by linarith [rpow_seven_twelfths_le_self hn1])
        (Real.rpow_pos_of_pos hnR _).le
    exact (measure_mono hsub).trans ((poissonMeasure_chebyshev (sandwichAlphaPlus n) ht).trans
      (ENNReal.ofReal_le_ofReal hdiv_le))
  have h1 := ENNReal.Tendsto.sub tendsto_const_nhds hcompl (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h1
  refine h1.congr fun n ↦ ?_
  rw [prob_compl_eq_one_sub (Set.to_countable _).measurableSet,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-! ### 2. Pullback Invariance and Explicit `eq:sandwhich` Coupling -/

private lemma sym2_map_inj {V W : Type*} {f : V → W} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ he
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at he ⊢
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨hf h₁, hf h₂⟩
  · exact Or.inr ⟨hf h₁, hf h₂⟩

private lemma fromEdgeSet_comap_inj {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (S : Set (Sym2 W)) :
    (SimpleGraph.fromEdgeSet S).comap f = SimpleGraph.fromEdgeSet (Sym2.map f ⁻¹' S) := by
  ext u v; simp only [comap_adj, fromEdgeSet_adj, Set.mem_preimage, Sym2.map_mk, ne_eq, hf.eq_iff]

/-- Pulling back `G(W, p)` along any injective vertex map `f : V → W` produces `G(V, p)`. -/
theorem map_comap_binomialRandom {V W : Type*} [Countable V] [Countable W] {f : V → W}
    (hf : Function.Injective f) (p : unitInterval) :
    (SimpleGraph.binomialRandom W p).map (SimpleGraph.comap f) =
      SimpleGraph.binomialRandom V p := by
  rw [← SimpleGraph.binomialRandomMeasure_eq_binomialRandom W p,
    ← SimpleGraph.binomialRandomMeasure_eq_binomialRandom V p,
    SimpleGraph.binomialRandomMeasure_def, SimpleGraph.binomialRandomMeasure_def,
    Measure.map_map (SimpleGraph.measurable_comap f) SimpleGraph.measurable_fromEdgeSet]
  have hcomp : SimpleGraph.comap f ∘ SimpleGraph.fromEdgeSet =
      SimpleGraph.fromEdgeSet ∘ Set.preimage (Sym2.map f) :=
    funext fun S ↦ fromEdgeSet_comap_inj hf S
  have hpre : Sym2.map f ⁻¹' (Sym2.diagSetᶜ : Set (Sym2 W)) = Sym2.diagSetᶜ := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp [Sym2.mk_isDiag_iff, hf.eq_iff]
  rw [hcomp, ← Measure.map_map SimpleGraph.measurable_fromEdgeSet
      (ProbabilityTheory.measurable_preimage_set _),
    ProbabilityTheory.map_preimage_setBernoulli_of_injective (sym2_map_inj hf), hpre]

/-- Coupling measure on `ℕ × ℕ × SimpleGraph ℕ` realizing the depoissonization sandwich
`G(N_-, p) ⊂ G(n, p) ⊂ G(N_+, p)` (`eq:sandwhich`) with independent `N_- ~ Poisson(α_-(n))`,
`N_+ ~ Poisson(α_+(n))`, and ambient random graph `G ~ G(ℕ, p)`. -/
@[expose] noncomputable def sandwichMeasure (n : ℕ) (p : unitInterval) :
    Measure (ℕ × ℕ × SimpleGraph ℕ) :=
  (ProbabilityTheory.poissonMeasure (sandwichAlphaMinus n)).prod
    ((ProbabilityTheory.poissonMeasure (sandwichAlphaPlus n)).prod
      (SimpleGraph.binomialRandom ℕ p))

/-- Definitional unfolding of `sandwichMeasure`. -/
theorem sandwichMeasure_def (n : ℕ) (p : unitInterval) :
    sandwichMeasure n p =
      (ProbabilityTheory.poissonMeasure (sandwichAlphaMinus n)).prod
        ((ProbabilityTheory.poissonMeasure (sandwichAlphaPlus n)).prod
          (SimpleGraph.binomialRandom ℕ p)) := rfl

/-- `sandwichMeasure n p` is a probability measure. -/
instance instIsProbabilityMeasureSandwichMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (sandwichMeasure n p) := by
  rw [sandwichMeasure_def]; infer_instance

private lemma measurable_sigmaMkFin (N : ℕ) :
    Measurable (fun G : SimpleGraph (Fin N) ↦ (⟨N, G⟩ : (M : ℕ) × SimpleGraph (Fin M))) :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs N

private lemma measurable_coreSigma :
    Measurable (fun g : PoissonERGraph ↦ (⟨g.1, coreGraph g⟩ : (M : ℕ) × SimpleGraph (Fin M))) :=
  measurable_sigma_of_fiber _ fun N ↦
    (measurable_sigmaMkFin N).comp (SimpleGraph.measurable_comap (Sum.inr : Fin N → ℕ ⊕ Fin N))

private lemma measurable_restrictFinSigma :
    Measurable (fun x : ℕ × SimpleGraph ℕ ↦
      (⟨x.1, x.2.restrictFin x.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) := by
  intro s hs
  have heq : (fun x : ℕ × SimpleGraph ℕ ↦
        (⟨x.1, x.2.restrictFin x.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' s =
      ⋃ N : ℕ, ({N} : Set ℕ) ×ˢ
        ((fun G : SimpleGraph ℕ ↦ G.restrictFin N) ⁻¹'
          ((fun G : SimpleGraph (Fin N) ↦ (⟨N, G⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' s)) := by
    ext ⟨m, G⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨m, rfl, h⟩, fun ⟨N, hN, hG⟩ ↦ hN ▸ hG⟩
  rw [heq]
  exact MeasurableSet.iUnion fun N ↦
    (measurableSet_singleton N).prod
      ((SimpleGraph.measurable_restrictFin N) (MeasurableSpace.measurableSet_iInf.mp hs N))

private lemma map_restrictFinSigma_eq_map_coreSigma (α : ℝ≥0) (p : unitInterval) :
    ((ProbabilityTheory.poissonMeasure α).prod (SimpleGraph.binomialRandom ℕ p)).map
        (fun x : ℕ × SimpleGraph ℕ ↦
          (⟨x.1, x.2.restrictFin x.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) =
      (poissonErdosRenyi α p).map
        (fun g : PoissonERGraph ↦ (⟨g.1, coreGraph g⟩ : (M : ℕ) × SimpleGraph (Fin M))) := by
  ext s hs
  rw [Measure.map_apply measurable_restrictFinSigma hs,
    Measure.map_apply measurable_coreSigma hs,
    Measure.prod_apply (measurable_restrictFinSigma hs),
    poissonErdosRenyi_def,
    Measure.bind_apply (measurable_coreSigma hs) (measurable_of_countable _).aemeasurable]
  refine lintegral_congr fun N ↦ ?_
  have hpre : Prod.mk N ⁻¹' ((fun x : ℕ × SimpleGraph ℕ ↦
        (⟨x.1, x.2.restrictFin x.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' s) =
      (fun G : SimpleGraph ℕ ↦ G.restrictFin N) ⁻¹'
        ((fun G : SimpleGraph (Fin N) ↦ (⟨N, G⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' s) := rfl
  have hrest_law : (SimpleGraph.binomialRandom ℕ p).map (fun G : SimpleGraph ℕ ↦ G.restrictFin N) =
      SimpleGraph.binomialRandom (Fin N) p := by
    have heq : (fun G : SimpleGraph ℕ ↦ G.restrictFin N) =
        SimpleGraph.comap (Fin.val : Fin N → ℕ) :=
      funext fun G ↦ (SimpleGraph.comap_val G N).symm
    rw [heq]
    exact map_comap_binomialRandom Fin.val_injective p
  have hsN : MeasurableSet
      ((fun G : SimpleGraph (Fin N) ↦ (⟨N, G⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' s) :=
    MeasurableSpace.measurableSet_iInf.mp hs N
  rw [hpre, ← Measure.map_apply (SimpleGraph.measurable_restrictFin N) hsN, hrest_law,
    Measure.map_apply (measurable_sigmaMkER N) (measurable_coreSigma hs),
    ← map_comap_inr_poissonERCond N p,
    Measure.map_apply (SimpleGraph.measurable_comap (Sum.inr : Fin N → ℕ ⊕ Fin N)) hsN]
  rfl

/-- **Explicit depoissonization sandwich coupling (`eq:sandwhich`)**: under `sandwichMeasure n p`,
the three restricted graphs on `Fin N_-`, `Fin n`, `Fin N_+` have exact marginal laws matching the
core of `G_{Poi}(α_-(n), p)`, `G(Fin n, p)`, and the core of `G_{Poi}(α_+(n), p)`, satisfy exact
induced-subgraph inclusions on `{N_- ≤ n ≤ N_+}`, and the inclusion event has probability
`ℙ(N_- ≤ n) · ℙ(N_+ ≥ n)`. -/
theorem eq_sandwich_coupling (n : ℕ) (p : unitInterval) :
    (sandwichMeasure n p).map (fun ω ↦
        (⟨ω.1, ω.2.2.restrictFin ω.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) =
      (poissonErdosRenyi (sandwichAlphaMinus n) p).map
        (fun g ↦ (⟨g.1, coreGraph g⟩ : (M : ℕ) × SimpleGraph (Fin M))) ∧
    (sandwichMeasure n p).map (fun ω ↦ ω.2.2.restrictFin n) =
      SimpleGraph.binomialRandom (Fin n) p ∧
    (sandwichMeasure n p).map (fun ω ↦
        (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) =
      (poissonErdosRenyi (sandwichAlphaPlus n) p).map
        (fun g ↦ (⟨g.1, coreGraph g⟩ : (M : ℕ) × SimpleGraph (Fin M))) ∧
    (∀ ω : ℕ × ℕ × SimpleGraph ℕ, ∀ (h₁ : ω.1 ≤ n) (h₂ : n ≤ ω.2.1),
      ω.2.2.restrictFin ω.1 = (ω.2.2.restrictFin n).comap (Fin.castLE h₁) ∧
        ω.2.2.restrictFin n = (ω.2.2.restrictFin ω.2.1).comap (Fin.castLE h₂)) ∧
    sandwichMeasure n p {ω | ω.1 ≤ n ∧ n ≤ ω.2.1} =
      ProbabilityTheory.poissonMeasure (sandwichAlphaMinus n) {m | m ≤ n} *
        ProbabilityTheory.poissonMeasure (sandwichAlphaPlus n) {m | n ≤ m} := by
  have hm13 : Measurable (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ (ω.1, ω.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hm3 : Measurable (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ ω.2.2) :=
    measurable_snd.comp measurable_snd
  have hproj13 : (sandwichMeasure n p).map (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ (ω.1, ω.2.2)) =
      (ProbabilityTheory.poissonMeasure (sandwichAlphaMinus n)).prod
        (SimpleGraph.binomialRandom ℕ p) := by
    rw [sandwichMeasure_def]
    have hcomp : (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ (ω.1, ω.2.2)) = Prod.map id Prod.snd := rfl
    rw [hcomp, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hproj23 : (sandwichMeasure n p).map (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ (ω.2.1, ω.2.2)) =
      (ProbabilityTheory.poissonMeasure (sandwichAlphaPlus n)).prod
        (SimpleGraph.binomialRandom ℕ p) := by
    rw [sandwichMeasure_def, show (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ (ω.2.1, ω.2.2)) = Prod.snd by
      rfl, Measure.map_snd_prod, measure_univ, one_smul]
  have hproj3 : (sandwichMeasure n p).map (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ ω.2.2) =
      SimpleGraph.binomialRandom ℕ p := by
    rw [show (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ ω.2.2) = Prod.snd ∘ Prod.snd by rfl,
      ← Measure.map_map measurable_snd measurable_snd, sandwichMeasure_def, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hcomp : (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
        (⟨ω.1, ω.2.2.restrictFin ω.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) =
        (fun x : ℕ × SimpleGraph ℕ ↦
          (⟨x.1, x.2.restrictFin x.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ∘
        (fun ω ↦ (ω.1, ω.2.2)) := rfl
    rw [hcomp, ← Measure.map_map measurable_restrictFinSigma hm13, hproj13,
      map_restrictFinSigma_eq_map_coreSigma]
  · have hcomp : (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ ω.2.2.restrictFin n) =
        (SimpleGraph.comap (Fin.val : Fin n → ℕ)) ∘ (fun ω ↦ ω.2.2) :=
      funext fun ω ↦ (SimpleGraph.comap_val ω.2.2 n).symm
    rw [hcomp, ← Measure.map_map (SimpleGraph.measurable_comap _) hm3, hproj3,
      map_comap_binomialRandom Fin.val_injective p]
  · have hcomp : (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
        (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) =
        (fun x : ℕ × SimpleGraph ℕ ↦
          (⟨x.1, x.2.restrictFin x.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ∘
        (fun ω ↦ (ω.2.1, ω.2.2)) := rfl
    rw [hcomp, ← Measure.map_map measurable_restrictFinSigma measurable_snd, hproj23,
      map_restrictFinSigma_eq_map_coreSigma]
  · intro ω h₁ h₂
    exact ⟨(SimpleGraph.comap_restrictFin_castLE ω.2.2 h₁).symm,
      (SimpleGraph.comap_restrictFin_castLE ω.2.2 h₂).symm⟩
  · have hset : {ω : ℕ × ℕ × SimpleGraph ℕ | ω.1 ≤ n ∧ n ≤ ω.2.1} =
        {m : ℕ | m ≤ n} ×ˢ ({m : ℕ | n ≤ m} ×ˢ Set.univ) := by ext ⟨a, b, G⟩; simp
    rw [sandwichMeasure_def, hset, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]

private lemma tendsto_sandwich_bad_compl (p : ℕ → unitInterval) :
    Tendsto (fun n ↦ sandwichMeasure n (p n) {ω | ω.1 ≤ n ∧ n ≤ ω.2.1}ᶜ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ sandwichMeasure n (p n) {ω | ω.1 ≤ n ∧ n ≤ ω.2.1}) atTop (𝓝 1) := by
    have hmul : Tendsto (fun n ↦
        ProbabilityTheory.poissonMeasure (sandwichAlphaMinus n) {m | m ≤ n} *
          ProbabilityTheory.poissonMeasure (sandwichAlphaPlus n) {m | n ≤ m})
        atTop (𝓝 (1 * 1)) :=
      ENNReal.Tendsto.mul tendsto_poisson_sandwich_le (Or.inr ENNReal.one_ne_top)
        tendsto_poisson_sandwich_ge (Or.inl one_ne_zero)
    rw [mul_one] at hmul
    exact hmul.congr fun n ↦ (eq_sandwich_coupling n (p n)).2.2.2.2.symm
  have hsub := ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at hsub
  refine hsub.congr fun n ↦ ?_
  have hm : MeasurableSet {ω : ℕ × ℕ × SimpleGraph ℕ | ω.1 ≤ n ∧ n ≤ ω.2.1} := by
    have hset : {ω : ℕ × ℕ × SimpleGraph ℕ | ω.1 ≤ n ∧ n ≤ ω.2.1} =
        {m : ℕ | m ≤ n} ×ˢ ({m : ℕ | n ≤ m} ×ˢ Set.univ) := by ext ⟨a, b, G⟩; simp
    rw [hset]
    exact (Set.to_countable _).measurableSet.prod
      ((Set.to_countable _).measurableSet.prod MeasurableSet.univ)
  exact (prob_compl_eq_one_sub hm).symm

private lemma measurable_sigma_of_fin_obs {β : Type*} [MeasurableSpace β]
    (F : ∀ N : ℕ, SimpleGraph (Fin N) → β) :
    Measurable (fun x : (N : ℕ) × SimpleGraph (Fin N) ↦ F x.1 x.2) :=
  fun _ _ ↦ MeasurableSpace.measurableSet_iInf.mpr fun N ↦
    (Set.to_countable (F N ⁻¹' _)).measurableSet

private lemma measurable_sandwich_mid (n : ℕ) :
    Measurable (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ ω.2.2.restrictFin n) :=
  (SimpleGraph.measurable_restrictFin n).comp (measurable_snd.comp measurable_snd)

private lemma measurable_sandwich_lo :
    Measurable (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
      (⟨ω.1, ω.2.2.restrictFin ω.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) :=
  measurable_restrictFinSigma.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

private lemma measurable_sandwich_hi :
    Measurable (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
      (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) :=
  measurable_restrictFinSigma.comp measurable_snd

/-! ### 3. Gilbert–Erdős–Rényi Phase Transition for Fixed-Size `G(n, c / n)` -/

/-- **Gilbert–Erdős–Rényi phase transition (subcritical case)**: for `0 < c < 1` and `δ > 0`, all
connected components of `G(n, c / n)` have size `o_ℙ(n)`. -/
theorem erdos_renyi_subcritical_giant {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ SimpleGraph.binomialRandom (Fin n) (sparseEdgeProb c n)
      {G | δ ≤ (maxComponentSize G : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
  have hplus := cor_giant_subcritical_general hc0 hc1 tendsto_sandwichAlphaPlus_div hδ
  have hbad := tendsto_sandwich_bad_compl (sparseEdgeProb c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hbad.add hplus) (fun _ ↦ bot_le) fun n ↦ ?_
  obtain ⟨_, hlaw0, hlawP, hinc, _⟩ := eq_sandwich_coupling n (sparseEdgeProb c n)
  let E0 : Set (SimpleGraph (Fin n)) := {G | δ ≤ (maxComponentSize G : ℝ) / (n : ℝ)}
  let EP : Set ((M : ℕ) × SimpleGraph (Fin M)) :=
    {x | δ ≤ (maxComponentSize x.2 : ℝ) / (n : ℝ)}
  have hE0_meas : MeasurableSet E0 := (Set.to_countable E0).measurableSet
  have hEP_meas : MeasurableSet EP :=
    (measurable_sigma_of_fin_obs (fun _ G ↦ (maxComponentSize G : ℝ) / (n : ℝ)))
      measurableSet_Ici
  rw [← hlaw0, Measure.map_apply (measurable_sandwich_mid n) hE0_meas]
  have hsub : (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ ω.2.2.restrictFin n) ⁻¹' E0 ⊆
      {ω | ω.1 ≤ n ∧ n ≤ ω.2.1}ᶜ ∪
        (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
          (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' EP := by
    intro ω hω
    by_cases hgood : ω.1 ≤ n ∧ n ≤ ω.2.1
    · right
      have hG := (hinc ω hgood.1 hgood.2).2
      have hle : maxComponentSize (ω.2.2.restrictFin n) ≤
          maxComponentSize (ω.2.2.restrictFin ω.2.1) := by
        rw [hG]; exact maxComponentSize_comap_le (Fin.castLE_injective hgood.2) _
      have hω' : δ ≤ (maxComponentSize (ω.2.2.restrictFin n) : ℝ) / (n : ℝ) := hω
      exact hω'.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg n))
    · exact Or.inl hgood
  have hmapP : sandwichMeasure n (sparseEdgeProb c n)
      ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
        (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' EP) =
      poissonErdosRenyi (sandwichAlphaPlus n) (sparseEdgeProb c n)
        {g | δ ≤ (maxComponentSize (coreGraph g) : ℝ) / (n : ℝ)} := by
    rw [← Measure.map_apply measurable_sandwich_hi hEP_meas, hlawP,
      Measure.map_apply measurable_coreSigma hEP_meas]
    rfl
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq (by rw [hmapP])

/-- **Gilbert–Erdős–Rényi phase transition (supercritical largest component)**: for `1 < c` and
`δ > 0`, the largest connected component size of `G(n, c / n)` divided by `n` converges in
probability to `β(c)`. -/
theorem erdos_renyi_supercritical_max {c : ℝ} (hc : 1 < c) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ SimpleGraph.binomialRandom (Fin n) (sparseEdgeProb c n)
      {G | δ ≤ |(maxComponentSize G : ℝ) / (n : ℝ) - giantFraction c|}) atTop (𝓝 0) := by
  have hminus := cor_giant_supercritical_max_general hc tendsto_sandwichAlphaMinus_div hδ
  have hplus := cor_giant_supercritical_max_general hc tendsto_sandwichAlphaPlus_div hδ
  have hbad := tendsto_sandwich_bad_compl (sparseEdgeProb c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hbad.add (hminus.add hplus)) (fun _ ↦ bot_le) fun n ↦ ?_
  obtain ⟨hlawM, hlaw0, hlawP, hinc, _⟩ := eq_sandwich_coupling n (sparseEdgeProb c n)
  let E0 : Set (SimpleGraph (Fin n)) :=
    {G | δ ≤ |(maxComponentSize G : ℝ) / (n : ℝ) - giantFraction c|}
  let ES : Set ((M : ℕ) × SimpleGraph (Fin M)) :=
    {x | δ ≤ |(maxComponentSize x.2 : ℝ) / (n : ℝ) - giantFraction c|}
  have hE0_meas : MeasurableSet E0 := (Set.to_countable E0).measurableSet
  have hES_meas : MeasurableSet ES :=
    (measurable_sigma_of_fin_obs (fun _ G ↦
      |(maxComponentSize G : ℝ) / (n : ℝ) - giantFraction c|)) measurableSet_Ici
  rw [← hlaw0, Measure.map_apply (measurable_sandwich_mid n) hE0_meas]
  have hsub : (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ ω.2.2.restrictFin n) ⁻¹' E0 ⊆
      {ω | ω.1 ≤ n ∧ n ≤ ω.2.1}ᶜ ∪
        ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
          (⟨ω.1, ω.2.2.restrictFin ω.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' ES ∪
        (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
          (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' ES) := by
    intro ω hω
    by_cases hgood : ω.1 ≤ n ∧ n ≤ ω.2.1
    · right
      by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_le, ES] at hnot
      have h1 := (hinc ω hgood.1 hgood.2).1
      have h2 := (hinc ω hgood.1 hgood.2).2
      have hle1 : (maxComponentSize (ω.2.2.restrictFin ω.1) : ℝ) / (n : ℝ) ≤
          (maxComponentSize (ω.2.2.restrictFin n) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (by
          rw [h1]; exact maxComponentSize_comap_le (Fin.castLE_injective hgood.1) _))
          (Nat.cast_nonneg n)
      have hle2 : (maxComponentSize (ω.2.2.restrictFin n) : ℝ) / (n : ℝ) ≤
          (maxComponentSize (ω.2.2.restrictFin ω.2.1) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (by
          rw [h2]; exact maxComponentSize_comap_le (Fin.castLE_injective hgood.2) _))
          (Nat.cast_nonneg n)
      have hlt : |(maxComponentSize (ω.2.2.restrictFin n) : ℝ) / (n : ℝ) -
          giantFraction c| < δ := by
        rw [abs_lt]; exact ⟨by linarith [(abs_lt.mp hnot.1).1], by linarith [(abs_lt.mp hnot.2).2]⟩
      exact not_le_of_gt hlt hω
    · exact Or.inl hgood
  have hmapM : sandwichMeasure n (sparseEdgeProb c n)
      ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
        (⟨ω.1, ω.2.2.restrictFin ω.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' ES) =
      poissonErdosRenyi (sandwichAlphaMinus n) (sparseEdgeProb c n)
        {g | δ ≤ |(maxComponentSize (coreGraph g) : ℝ) / (n : ℝ) - giantFraction c|} := by
    rw [← Measure.map_apply measurable_sandwich_lo hES_meas, hlawM,
      Measure.map_apply measurable_coreSigma hES_meas]
    rfl
  have hmapP : sandwichMeasure n (sparseEdgeProb c n)
      ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
        (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' ES) =
      poissonErdosRenyi (sandwichAlphaPlus n) (sparseEdgeProb c n)
        {g | δ ≤ |(maxComponentSize (coreGraph g) : ℝ) / (n : ℝ) - giantFraction c|} := by
    rw [← Measure.map_apply measurable_sandwich_hi hES_meas, hlawP,
      Measure.map_apply measurable_coreSigma hES_meas]
    rfl
  calc sandwichMeasure n (sparseEdgeProb c n)
        ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ ω.2.2.restrictFin n) ⁻¹' E0)
      ≤ sandwichMeasure n (sparseEdgeProb c n) ({ω | ω.1 ≤ n ∧ n ≤ ω.2.1}ᶜ) +
        (sandwichMeasure n (sparseEdgeProb c n)
          ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
            (⟨ω.1, ω.2.2.restrictFin ω.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' ES) +
        sandwichMeasure n (sparseEdgeProb c n)
          ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
            (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' ES)) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add_right (measure_union_le _ _) _))
    _ = _ := by rw [hmapM, hmapP]

/-- **Gilbert–Erdős–Rényi phase transition (supercritical second-largest component)**: for `1 < c`
and `δ > 0`, the second-largest connected component size of `G(n, c / n)` is `o_ℙ(n)`. -/
theorem erdos_renyi_supercritical_second {c : ℝ} (hc : 1 < c) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ SimpleGraph.binomialRandom (Fin n) (sparseEdgeProb c n)
      {G | δ ≤ (secondMaxComponentSize G : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
  set β := giantFraction c
  have hβ0 : 0 < β := giantFraction_pos hc
  set η : ℝ := min (δ / 3) (β / 3)
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hminus := cor_giant_supercritical_max_general hc tendsto_sandwichAlphaMinus_div hη0
  have hplus_max := cor_giant_supercritical_max_general hc tendsto_sandwichAlphaPlus_div hη0
  have hplus_sec := cor_giant_supercritical_second_general hc tendsto_sandwichAlphaPlus_div hη0
  have hbad := tendsto_sandwich_bad_compl (sparseEdgeProb c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hbad.add (hminus.add (hplus_max.add hplus_sec)))
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  obtain ⟨hlawM, hlaw0, hlawP, hinc, _⟩ := eq_sandwich_coupling n (sparseEdgeProb c n)
  let E0 : Set (SimpleGraph (Fin n)) := {G | δ ≤ (secondMaxComponentSize G : ℝ) / (n : ℝ)}
  let EMax : Set ((M : ℕ) × SimpleGraph (Fin M)) :=
    {x | η ≤ |(maxComponentSize x.2 : ℝ) / (n : ℝ) - β|}
  let ESec : Set ((M : ℕ) × SimpleGraph (Fin M)) :=
    {x | η ≤ (secondMaxComponentSize x.2 : ℝ) / (n : ℝ)}
  have hE0_meas : MeasurableSet E0 := (Set.to_countable E0).measurableSet
  have hEMax_meas : MeasurableSet EMax :=
    (measurable_sigma_of_fin_obs (fun _ G ↦ |(maxComponentSize G : ℝ) / (n : ℝ) - β|))
      measurableSet_Ici
  have hESec_meas : MeasurableSet ESec :=
    (measurable_sigma_of_fin_obs (fun _ G ↦ (secondMaxComponentSize G : ℝ) / (n : ℝ)))
      measurableSet_Ici
  rw [← hlaw0, Measure.map_apply (measurable_sandwich_mid n) hE0_meas]
  have hsub : (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ ω.2.2.restrictFin n) ⁻¹' E0 ⊆
      {ω | ω.1 ≤ n ∧ n ≤ ω.2.1}ᶜ ∪
        ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
          (⟨ω.1, ω.2.2.restrictFin ω.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' EMax ∪
        ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
          (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' EMax ∪
        (fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
          (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' ESec)) := by
    intro ω hω
    by_cases hgood : ω.1 ≤ n ∧ n ≤ ω.2.1
    · right
      by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_le,
        EMax, ESec] at hnot
      obtain ⟨hM_close, hP_max, hP_sec⟩ := hnot
      set GM := ω.2.2.restrictFin ω.1
      set G0 := ω.2.2.restrictFin n
      set GP := ω.2.2.restrictFin ω.2.1
      have hinc1 : GM = G0.comap (Fin.castLE hgood.1) := (hinc ω hgood.1 hgood.2).1
      have hinc2 : G0 = GP.comap (Fin.castLE hgood.2) := (hinc ω hgood.1 hgood.2).2
      have hM_gt : 0 < (maxComponentSize GM : ℝ) / (n : ℝ) := by
        have h1 := (abs_lt.mp hM_close).1
        have h2 : η ≤ β / 3 := min_le_right _ _
        linarith
      have hM_pos : 0 < maxComponentSize GM :=
        Nat.cast_pos (α := ℝ).mp ((div_pos_iff_of_pos_right hnR).mp hM_gt)
      obtain ⟨CM, hCM⟩ := exists_component_ncard_eq_maxComponentSize_of_pos hM_pos
      have hG0_ge : δ ≤ (secondMaxComponentSize G0 : ℝ) / (n : ℝ) := hω
      let φ₁ : GM →g GP.comap (Fin.castLE hgood.2) :=
        ⟨Fin.castLE hgood.1, fun h ↦ by rw [← hinc2]; rwa [hinc1] at h⟩
      let C₁ : (GP.comap (Fin.castLE hgood.2)).ConnectedComponent := CM.map φ₁
      have ha : maxComponentSize GM ≤ C₁.supp.ncard := by
        rw [← hCM]
        have hsub_map : Fin.castLE hgood.1 '' CM.supp ⊆ C₁.supp := by
          rintro _ ⟨v, hv, rfl⟩
          rw [ConnectedComponent.mem_supp_iff] at hv ⊢
          dsimp only [C₁]; rw [← hv, ConnectedComponent.map_mk]; rfl
        calc CM.supp.ncard = (Fin.castLE hgood.1 '' CM.supp).ncard :=
              (Set.ncard_image_of_injective _ (Fin.castLE_injective hgood.1)).symm
          _ ≤ C₁.supp.ncard := Set.ncard_le_ncard hsub_map (Set.toFinite _)
      have hb0 : 0 < secondMaxComponentSize G0 :=
        Nat.cast_pos (α := ℝ).mp ((div_pos_iff_of_pos_right hnR).mp (hδ.trans_le hG0_ge))
      have hdich : min (maxComponentSize GM) (secondMaxComponentSize G0) ≤
            secondMaxComponentSize GP ∨
          maxComponentSize GM + secondMaxComponentSize G0 ≤ maxComponentSize GP :=
        secondMaxComponentSize_comap_dichotomy (Fin.castLE_injective hgood.2) GP
          ha hb0 (by rw [← hinc2])
      have hη_δ : η ≤ δ / 3 := min_le_left _ _
      have hη_β : η ≤ β / 3 := min_le_right _ _
      rcases hdich with hleft | hright
      · have hR : min ((maxComponentSize GM : ℝ) / (n : ℝ))
            ((secondMaxComponentSize G0 : ℝ) / (n : ℝ)) ≤
            (secondMaxComponentSize GP : ℝ) / (n : ℝ) := by
          rw [min_div_div_right hnR.le, ← Nat.cast_min]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hleft) hnR.le
        have hlo : η ≤ min ((maxComponentSize GM : ℝ) / (n : ℝ))
            ((secondMaxComponentSize G0 : ℝ) / (n : ℝ)) :=
          le_min (by linarith [(abs_lt.mp hM_close).1]) (by linarith)
        linarith
      · have hR : (maxComponentSize GM : ℝ) / (n : ℝ) +
            (secondMaxComponentSize G0 : ℝ) / (n : ℝ) ≤ (maxComponentSize GP : ℝ) / (n : ℝ) := by
          rw [← add_div, ← Nat.cast_add]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hright) hnR.le
        linarith [(abs_lt.mp hM_close).1, (abs_lt.mp hP_max).2]
    · exact Or.inl hgood
  have hmapM : sandwichMeasure n (sparseEdgeProb c n)
      ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
        (⟨ω.1, ω.2.2.restrictFin ω.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' EMax) =
      poissonErdosRenyi (sandwichAlphaMinus n) (sparseEdgeProb c n)
        {g | η ≤ |(maxComponentSize (coreGraph g) : ℝ) / (n : ℝ) - β|} := by
    rw [← Measure.map_apply measurable_sandwich_lo hEMax_meas, hlawM,
      Measure.map_apply measurable_coreSigma hEMax_meas]
    rfl
  have hmapP_max : sandwichMeasure n (sparseEdgeProb c n)
      ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
        (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' EMax) =
      poissonErdosRenyi (sandwichAlphaPlus n) (sparseEdgeProb c n)
        {g | η ≤ |(maxComponentSize (coreGraph g) : ℝ) / (n : ℝ) - β|} := by
    rw [← Measure.map_apply measurable_sandwich_hi hEMax_meas, hlawP,
      Measure.map_apply measurable_coreSigma hEMax_meas]
    rfl
  have hmapP_sec : sandwichMeasure n (sparseEdgeProb c n)
      ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
        (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' ESec) =
      poissonErdosRenyi (sandwichAlphaPlus n) (sparseEdgeProb c n)
        {g | η ≤ (secondMaxComponentSize (coreGraph g) : ℝ) / (n : ℝ)} := by
    rw [← Measure.map_apply measurable_sandwich_hi hESec_meas, hlawP,
      Measure.map_apply measurable_coreSigma hESec_meas]
    rfl
  calc sandwichMeasure n (sparseEdgeProb c n)
        ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦ ω.2.2.restrictFin n) ⁻¹' E0)
      ≤ sandwichMeasure n (sparseEdgeProb c n) ({ω | ω.1 ≤ n ∧ n ≤ ω.2.1}ᶜ) +
        (sandwichMeasure n (sparseEdgeProb c n)
          ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
            (⟨ω.1, ω.2.2.restrictFin ω.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' EMax) +
        (sandwichMeasure n (sparseEdgeProb c n)
          ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
            (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' EMax) +
        sandwichMeasure n (sparseEdgeProb c n)
          ((fun ω : ℕ × ℕ × SimpleGraph ℕ ↦
            (⟨ω.2.1, ω.2.2.restrictFin ω.2.1⟩ : (M : ℕ) × SimpleGraph (Fin M))) ⁻¹' ESec))) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add_right ((measure_union_le _ _).trans
            (add_le_add_right (measure_union_le _ _) _)) _))
    _ = _ := by rw [hmapM, hmapP_max, hmapP_sec]

/-- **Gilbert–Erdős–Rényi phase transition (supercritical unique giant component)**: for `1 < c`
and `0 < δ < β(c)`, with probability tending to `1` the fixed-size Erdős–Rényi graph
`G(n, c / n)` has a unique connected component of size within `δ n` of `β(c) n` while all other
components have size `< δ n`. (The sharp condition `δ < β(c)` prevents small components from
trivially satisfying both bounds.) -/
theorem erdos_renyi_supercritical_unique {c : ℝ} (hc : 1 < c) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < giantFraction c) :
    Tendsto (fun n : ℕ ↦ SimpleGraph.binomialRandom (Fin n) (sparseEdgeProb c n)
      {G | ∃! C : G.ConnectedComponent,
        |(C.supp.ncard : ℝ) / (n : ℝ) - giantFraction c| < δ ∧
          ∀ C' : G.ConnectedComponent, C' ≠ C → (C'.supp.ncard : ℝ) / (n : ℝ) < δ})
      atTop (𝓝 1) := by
  set δ₁ : ℝ := min δ ((giantFraction c - δ) / 2)
  have hδ₁0 : 0 < δ₁ := lt_min hδ0 (by linarith)
  have hmeas : ∀ n : ℕ, MeasurableSet
      {G : SimpleGraph (Fin n) | ∃! C : G.ConnectedComponent,
        |(C.supp.ncard : ℝ) / (n : ℝ) - giantFraction c| < δ ∧
          ∀ C' : G.ConnectedComponent, C' ≠ C → (C'.supp.ncard : ℝ) / (n : ℝ) < δ} :=
    fun _ ↦ (Set.to_countable _).measurableSet
  refine tendsto_prob_unique_of_max_and_second
    (fun n ↦ SimpleGraph.binomialRandom (Fin n) (sparseEdgeProb c n)) hmeas
    (erdos_renyi_supercritical_max hc hδ₁0) (erdos_renyi_supercritical_second hc hδ₁0) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1 G hG
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  exact hG (exists_unique_giant_of_max_and_second hn1 (min_le_left _ _)
    ((min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hδ))) hnot.1 hnot.2)

end Papers.arxiv_2211_01828
