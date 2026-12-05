module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Mohammad Mehrabi, "GRASP: A
   Goodness-of-Fit Test for Classification Learning", arXiv:2209.02064 (v1),
   https://arxiv.org/abs/2209.02064. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02064.Defs
public import Papers.arxiv_2209_02064.DivergenceAndSampling
public import Papers.arxiv_2209_02064.DecisionRulesAndSize
public import Papers.arxiv_2209_02064.Discretization
public import TauCeti.Probability.Distributions.Categorical.Basic
import Papers.arxiv_2209_02064.BernsteinIdentities
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# End-to-End GRASP Pipelines, Invariance, and Non-Vacuity (`arXiv:2209.02064v1`)

This module connects all stages of the GRASP framework of Javanmard and Mehrabi,
*GRASP: A Goodness-of-Fit Test for Classification Learning* (`arXiv:2209.02064v1`), under
standard Lean axioms:

* **Discrete multinoulli $f$-divergence (`final.tex:564`)**: `uniformSimplex`,
  `fDiv_categorical_uniform`, and `categorical_mem_fDivBall_iff_fDiv_le`.
* **Strict-monotone score invariance (`final.tex:994–996`)**: `graspRank_strictMono`,
  `graspLabelOfRank_strictMono`, and `pValCRT_strictMono`.
* **Probability simplexes for discretized bin probabilities**: `distFreeBinSimplex`,
  `simpleScoreBinSimplex`, and `modelXBinSimplex`.
* **End-to-end composed size control, $p$-value super-uniformity, and CI coverage** for
  Algorithms 1, 2, and 3 (`distFree_endToEnd_finite_size_and_CI`,
  `distFree_endToEnd_asym_size_and_CI`, `simpleScore_endToEnd_finite_size_and_CI`,
  `modelX_endToEnd_finite_size_and_CI`, `modelX_endToEnd_asym_size_and_CI`).
* **Joint non-vacuity witnesses** on `𝒳 = ℝ` with `P_X = Unif[0, 1]`, `η = 1/4`, `η̂ = 1/2`,
  `L = 55`, `K = 1`, `f(t) = (t - 1)^2` (`distFree_joint_nonvacuity_witness`,
  `modelX_joint_nonvacuity_witness`).
-/

namespace Papers.arxiv_2209_02064

open Convexity MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

public section

/-! ### Part 1: Discrete Multinoulli $f$-Divergence (`final.tex:564`) -/

/-- The uniform probability simplex `u_L = (1/L, ..., 1/L)` on `Fin L` for `0 < L`. -/
noncomputable def uniformSimplex {L : ℕ} (hL : 0 < L) : Convexity.StdSimplex ℝ≥0 (Fin L) where
  weights := Finsupp.equivFunOnFinite.symm fun _ => (L : ℝ≥0)⁻¹
  nonneg := fun _ => bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hL.ne')

/-- Weights of `uniformSimplex`. -/
@[simp]
theorem uniformSimplex_weights {L : ℕ} (hL : 0 < L) (ℓ : Fin L) :
    (uniformSimplex hL).weights ℓ = (L : ℝ≥0)⁻¹ := by
  simp [uniformSimplex]

private noncomputable def simplexToPMF {L : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin L)) :
    PMF (Fin L) :=
  PMF.ofFintype (fun ℓ => (p.weights ℓ : ℝ≥0∞)) (by
    have hsum : ∑ ℓ : Fin L, (p.weights ℓ : ℝ≥0) = 1 := p.total_of_fintype
    have hcoe : (∑ ℓ : Fin L, (p.weights ℓ : ℝ≥0∞)) =
        ((∑ ℓ : Fin L, p.weights ℓ : ℝ≥0) : ℝ≥0∞) := by
      push_cast; rfl
    rw [hcoe, hsum, ENNReal.coe_one])

private lemma simplexToPMF_toMeasure {L : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin L)) :
    (simplexToPMF p).toMeasure = TauCeti.Probability.categoricalMeasure p := by
  refine Measure.ext_of_singleton fun ℓ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ℓ),
    TauCeti.Probability.categoricalMeasure_singleton]
  rfl

/-- Discrete multinoulli $f$-divergence (`final.tex:564`): for any `f` convex on `(0, ∞)` with
`f 1 = 0` and finite right limit `f 0` at `0`,
`D_f(p ‖ u_L) = (1 / L) * ∑ ℓ, f(L * p_ℓ)`. -/
theorem fDiv_categorical_uniform {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {L : ℕ} (hL : 0 < L)
    (p : Convexity.StdSimplex ℝ≥0 (Fin L)) :
    InformationTheory.fDiv f (TauCeti.Probability.categoricalMeasure p)
        (TauCeti.Probability.categoricalMeasure (uniformSimplex hL)) =
      ENNReal.ofReal ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (p.weights ℓ : ℝ))) := by
  have hLpos : (0 : ℝ≥0) < (L : ℝ≥0) := Nat.cast_pos.mpr hL
  have hq_ne : ∀ ℓ : Fin L, simplexToPMF (uniformSimplex hL) ℓ ≠ 0 := fun ℓ => by
    simp [simplexToPMF, hL.ne']
  have hsub : (simplexToPMF p).support ⊆ (simplexToPMF (uniformSimplex hL)).support :=
    fun ℓ _ => (PMF.mem_support_iff _ _).mpr (hq_ne ℓ)
  rw [← simplexToPMF_toMeasure p, ← simplexToPMF_toMeasure (uniformSimplex hL),
    ← InformationTheory.pmfFDiv_eq_fDiv f (simplexToPMF p) (simplexToPMF (uniformSimplex hL)),
    InformationTheory.pmfFDiv_eq_ofReal_sum hf hf1 hcont0 hsub]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [ite_eq_right_iff.mpr (fun h => absurd h (hq_ne ℓ))]
  have hq_val : (simplexToPMF (uniformSimplex hL) ℓ).toReal = (L : ℝ)⁻¹ := by
    simp [simplexToPMF]
  have hp_val : (simplexToPMF p ℓ).toReal = (p.weights ℓ : ℝ) := by
    simp [simplexToPMF]
  rw [hq_val, hp_val, div_inv_eq_mul, mul_comm (p.weights ℓ : ℝ) (L : ℝ)]

/-- Equivalence between `fDiv` on `categoricalMeasure` and membership in `fDivBall f L τ`. -/
theorem categorical_mem_fDivBall_iff_fDiv_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {L : ℕ} (hL : 0 < L)
    (p : Convexity.StdSimplex ℝ≥0 (Fin L)) {τ : ℝ} (hτ : 0 ≤ τ) :
    InformationTheory.fDiv f (TauCeti.Probability.categoricalMeasure p)
        (TauCeti.Probability.categoricalMeasure (uniformSimplex hL)) ≤ ENNReal.ofReal τ ↔
      (fun ℓ => (p.weights ℓ : ℝ)) ∈ fDivBall f L τ := by
  have hq_ne : ∀ ℓ : Fin L, simplexToPMF (uniformSimplex hL) ℓ ≠ 0 := fun ℓ => by
    simp [simplexToPMF, hL.ne']
  have hsub : (simplexToPMF p).support ⊆ (simplexToPMF (uniformSimplex hL)).support :=
    fun ℓ _ => (PMF.mem_support_iff _ _).mpr (hq_ne ℓ)
  have hnn : 0 ≤ (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (p.weights ℓ : ℝ)) := by
    have hsum_nn := InformationTheory.pmfFDiv_real_sum_nonneg hf hf1 hcont0 hsub
    have heq : (∑ ℓ : Fin L, if simplexToPMF (uniformSimplex hL) ℓ = 0 then 0
        else (simplexToPMF (uniformSimplex hL) ℓ).toReal *
          f ((simplexToPMF p ℓ).toReal / (simplexToPMF (uniformSimplex hL) ℓ).toReal)) =
        (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (p.weights ℓ : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [ite_eq_right_iff.mpr (fun h => absurd h (hq_ne ℓ))]
      simp [simplexToPMF, div_inv_eq_mul, mul_comm]
    linarith
  rw [fDiv_categorical_uniform hf hf1 hcont0 hL p, ENNReal.ofReal_le_ofReal_iff hτ,
    mem_fDivBall_iff]
  exact ⟨fun h => ⟨fun ℓ => NNReal.coe_nonneg _, by exact_mod_cast p.total_of_fintype, h⟩,
    fun h => h.2.2⟩

/-! ### Part 2: Strict-Monotone Score Invariance (`final.tex:994–996`) -/

/-- Strict monotone invariance of `graspRank` (`final.tex:994–996`): applying a strictly increasing
transformation `g` to all scores leaves every rank unchanged. -/
theorem graspRank_strictMono {M : ℕ} {g : ℝ → ℝ} (hg : StrictMono g)
    (t : ℝ) (tc : Fin M → ℝ) :
    graspRank (g t) (g ∘ tc) = graspRank t tc := by
  rw [graspRank_def, graspRank_def]
  congr 2
  ext i
  simp [Function.comp_apply, hg.le_iff_le]

/-- Strict monotone invariance of `graspLabelOfRank`: transforming all scores by `g` with
`StrictMono g` leaves every assigned bin label unchanged. -/
theorem graspLabelOfRank_strictMono {K L M : ℕ} (hL : 0 < L) {g : ℝ → ℝ} (hg : StrictMono g)
    (t : ℝ) (tc : Fin M → ℝ) :
    graspLabelOfRank K hL (graspRank (g t) (g ∘ tc)) = graspLabelOfRank K hL (graspRank t tc) := by
  rw [graspRank_strictMono hg]

/-- Strict monotone invariance of `pValCRT` (`final.tex:994–996`): applying a strictly increasing
transformation `g` to the test score and all counterfeit scores leaves `pValCRT` unchanged. -/
theorem pValCRT_strictMono {M : ℕ} {g : ℝ → ℝ} (hg : StrictMono g)
    (t0 : ℝ) (tc : Fin M → ℝ) :
    pValCRT (g t0) (g ∘ tc) = pValCRT t0 tc := by
  rw [pValCRT_def, pValCRT_def]
  congr 2
  refine congrArg (1 + Finset.card ·) ?_
  ext j
  simp [Function.comp_apply, hg.le_iff_le]

/-! ### Part 3: Probability Simplexes for Discretized Bin Probabilities -/

/-- Probability simplex on `Fin L` formed by the distribution-free bin probabilities
`distFreeBinProb A K L`. -/
noncomputable def distFreeBinSimplex {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) : Convexity.StdSimplex ℝ≥0 (Fin L) where
  weights := Finsupp.equivFunOnFinite.symm fun ℓ => (distFreeBinProb A K L ℓ).toNNReal
  nonneg := fun _ => bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply NNReal.coe_injective
    push_cast
    simp_rw [Real.coe_toNNReal _ (distFreeBinProb_nonneg A K L _)]
    exact sum_distFreeBinProb_eq_one A hK hL

/-- Real-valued weights of `distFreeBinSimplex` equal `distFreeBinProb A K L`. -/
@[simp]
theorem distFreeBinSimplex_weights {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) (ℓ : Fin L) :
    ((distFreeBinSimplex A hK hL).weights ℓ : ℝ) = distFreeBinProb A K L ℓ := by
  simp [distFreeBinSimplex, distFreeBinProb_nonneg A K L ℓ]

/-- Probability simplex on `Fin L` formed by the Model-X bin probabilities
`modelXBinProb A K L`. -/
noncomputable def modelXBinSimplex (A : ModelXCdfAssumption) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) : Convexity.StdSimplex ℝ≥0 (Fin L) where
  weights := Finsupp.equivFunOnFinite.symm fun ℓ => (modelXBinProb A K L ℓ).toNNReal
  nonneg := fun _ => bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply NNReal.coe_injective
    push_cast
    simp_rw [Real.coe_toNNReal _ (modelXBinProb_nonneg A K L _)]
    exact sum_modelXBinProb_eq_one A hK hL

/-- Real-valued weights of `modelXBinSimplex` equal `modelXBinProb A K L`. -/
@[simp]
theorem modelXBinSimplex_weights (A : ModelXCdfAssumption) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) (ℓ : Fin L) :
    ((modelXBinSimplex A hK hL).weights ℓ : ℝ) = modelXBinProb A K L ℓ := by
  simp [modelXBinSimplex, modelXBinProb_nonneg A K L ℓ]

/-- Simple-score bin probabilities `simpleScoreBinProb P_X η ηHat L ℓ` are nonnegative whenever
`η x ∈ [0, 1]` and `ηHat x ∈ (0, 1)`. -/
theorem simpleScoreBinProb_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳)
    {η ηHat : 𝒳 → ℝ} (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hHat0 : ∀ x, 0 < ηHat x) (hHat1 : ∀ x, ηHat x < 1) (L : ℕ) (ℓ : Fin L) :
    0 ≤ simpleScoreBinProb P_X η ηHat L ℓ := by
  rw [simpleScoreBinProb_def]
  refine integral_nonneg fun x => ?_
  refine intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right (by linarith)
    (Nat.cast_nonneg L)) fun u _ =>
    graspCondDensity_nonneg (hη0 x) (hη1 x) (hHat0 x) (hHat1 x) u

private lemma measurable_simpleLabel {L : ℕ} (hL : 0 < L) : Measurable (simpleLabel hL) := by
  intro s _
  rw [show simpleLabel hL ⁻¹' s =
      ⋃ ℓ ∈ (Set.toFinite s).toFinset, {w : ℝ | min ⌊(L : ℝ) * w⌋₊ (L - 1) = ℓ.val} by
    ext w
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
    exact ⟨fun hw => ⟨simpleLabel hL w, hw, (simpleLabel_val hL w).symm⟩,
      fun ⟨ℓ, hℓ, heq⟩ => by
        rwa [show simpleLabel hL w = ℓ from Fin.ext ((simpleLabel_val hL w).trans heq)]⟩]
  refine Finset.measurableSet_biUnion (Set.toFinite s).toFinset fun ℓ _ => ?_
  have hm : Monotone fun w : ℝ => min ⌊(L : ℝ) * w⌋₊ (L - 1) := fun _ _ h =>
    min_le_min_right (L - 1) (Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L)))
  exact hm.measurable (measurableSet_singleton ℓ.val)

/-- Simple-score bin probabilities `simpleScoreBinProb P_X η ηHat L ℓ` sum to `1`. -/
theorem sum_simpleScoreBinProb_eq_one {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳)
    [IsProbabilityMeasure P_X] {η ηHat : 𝒳 → ℝ}
    (hη_meas : Measurable η) (hHat_meas : Measurable ηHat)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hHat0 : ∀ x, 0 < ηHat x) (hHat1 : ∀ x, ηHat x < 1)
    {L : ℕ} (hL : 0 < L) :
    ∑ ℓ : Fin L, simpleScoreBinProb P_X η ηHat L ℓ = 1 := by
  have heq : ∀ ℓ : Fin L, simpleScoreBinProb P_X η ηHat L ℓ =
      ∫ x, (graspCondLaw (η x) (ηHat x)).real {w | simpleLabel hL w = ℓ} ∂P_X := by
    intro ℓ
    rw [simpleScoreBinProb_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact (prob_simpleLabel_eq_integral hL ℓ (hη0 x) (hη1 x) (hHat0 x) (hHat1 x)).symm
  have hint : ∀ ℓ : Fin L, Integrable
      (fun x => (graspCondLaw (η x) (ηHat x)).real {w | simpleLabel hL w = ℓ}) P_X := by
    intro ℓ
    let S : Set ℝ := {w | simpleLabel hL w = ℓ}
    have hS : MeasurableSet S := measurable_simpleLabel hL (measurableSet_singleton ℓ)
    have hmeas : Measurable fun x => (graspCondLaw (η x) (ηHat x)).real S := by
      have hker : (fun x => (graspCondLaw (η x) (ηHat x)).real S) =
          fun x => (graspKernel η ηHat hη_meas hHat_meas x S).toReal := by
        ext x; rw [graspKernel_apply, measureReal_def]
      rw [hker]
      exact (Kernel.measurable_coe _ hS).ennreal_toReal
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    have _ := isProbabilityMeasure_graspCondLaw (hη0 x) (hη1 x) (hHat0 x) (hHat1 x)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  simp_rw [heq]
  rw [← integral_finset_sum_real Finset.univ fun ℓ _ => hint ℓ]
  have hsum_x : ∀ x : 𝒳,
      ∑ ℓ : Fin L, (graspCondLaw (η x) (ηHat x)).real {w | simpleLabel hL w = ℓ} = 1 := by
    intro x
    have _ := isProbabilityMeasure_graspCondLaw (hη0 x) (hη1 x) (hHat0 x) (hHat1 x)
    have huniv : (⋃ ℓ : Fin L, {w : ℝ | simpleLabel hL w = ℓ}) = Set.univ := by
      ext w; simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L))
        (fun ℓ => {w : ℝ | simpleLabel hL w = ℓ}) := by
      intro ℓ₁ _ ℓ₂ _ hne
      exact Set.disjoint_left.mpr fun w h1 h2 => hne (h1.symm.trans h2)
    have hm_set : ∀ ℓ ∈ (Finset.univ : Finset (Fin L)),
        MeasurableSet {w : ℝ | simpleLabel hL w = ℓ} :=
      fun ℓ _ => measurable_simpleLabel hL (measurableSet_singleton ℓ)
    rw [← measureReal_biUnion_finset hdisj hm_set]
    simp only [Finset.mem_univ, Set.iUnion_true, huniv, probReal_univ]
  simp_rw [hsum_x]
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Probability simplex on `Fin L` formed by the Algorithm 2 simple-score bin probabilities
`simpleScoreBinProb P_X η ηHat L`. -/
noncomputable def simpleScoreBinSimplex {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳)
    [IsProbabilityMeasure P_X] {η ηHat : 𝒳 → ℝ}
    (hη_meas : Measurable η) (hHat_meas : Measurable ηHat)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hHat0 : ∀ x, 0 < ηHat x) (hHat1 : ∀ x, ηHat x < 1)
    {L : ℕ} (hL : 0 < L) : Convexity.StdSimplex ℝ≥0 (Fin L) where
  weights := Finsupp.equivFunOnFinite.symm fun ℓ =>
    (simpleScoreBinProb P_X η ηHat L ℓ).toNNReal
  nonneg := fun _ => bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    apply NNReal.coe_injective
    push_cast
    simp_rw [Real.coe_toNNReal _ (simpleScoreBinProb_nonneg P_X hη0 hη1 hHat0 hHat1 L _)]
    exact sum_simpleScoreBinProb_eq_one P_X hη_meas hHat_meas hη0 hη1 hHat0 hHat1 hL

/-- Real-valued weights of `simpleScoreBinSimplex` equal `simpleScoreBinProb P_X η ηHat L`. -/
@[simp]
theorem simpleScoreBinSimplex_weights {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳)
    [IsProbabilityMeasure P_X] {η ηHat : 𝒳 → ℝ}
    (hη_meas : Measurable η) (hHat_meas : Measurable ηHat)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hHat0 : ∀ x, 0 < ηHat x) (hHat1 : ∀ x, ηHat x < 1)
    {L : ℕ} (hL : 0 < L) (ℓ : Fin L) :
    ((simpleScoreBinSimplex P_X hη_meas hHat_meas hη0 hη1 hHat0 hHat1 hL).weights ℓ : ℝ) =
      simpleScoreBinProb P_X η ηHat L ℓ := by
  simp [simpleScoreBinSimplex, simpleScoreBinProb_nonneg P_X hη0 hη1 hHat0 hHat1 L ℓ]

/-! ### Part 4: End-to-End Composed Size Control and Confidence Interval Pipelines -/

/-- **End-to-End Distribution-Free GRASP (Theorems 1 & 2, $p$-value, Proposition 4)**:
composing multinomial label counts (`hasLaw_graspCounts_multinomial`), the distribution-free
discretization bound (`distFree_discrete_fDiv_le_expectedBernFDiv`), finite-sample size control
(`grasp_finite_size_control`), $p$-value super-uniformity (`grasp_pValFinite_superuniform`),
and finite-sample one-sided CI coverage (`propo_CI_finite`). -/
theorem distFree_endToEnd_finite_size_and_CI {Ω 𝒳 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X) {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {n K L : ℕ}
    (hn : 1 ≤ n) (hK : 0 < K) (hL : 1 ≤ L) {α τ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {η ηHat : 𝒳 → ℝ} {T : 𝒳 → ℝ → ℝ}
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hHat0 : ∀ x, 0 < ηHat x) (hHat1 : ∀ x, ηHat x < 1)
    (hT : ∀ x, Measurable (T x))
    (hO : ∀ x, A.lawO x = (graspCondLaw (η x) (ηHat x)).map (T x))
    (hC : ∀ x, A.lawC x = (TauCeti.Probability.uniformMeasure 0 1).map (T x))
    (hint : Integrable (fun z : 𝒳 × ℝ => f (A.psi z.1 z.2))
      (P_X.prod (volume.restrict (Ioc (0 : ℝ) 1))))
    (hint_fib : ∀ x, Integrable (fun t => f (A.fO x t / A.fC x t)) (A.lawC x))
    (hint_bern : Integrable (fun x => bernFDiv f (η x) (ηHat x)) P_X)
    (hnull : expectedBernFDiv f P_X η ηHat ≤ τ)
    (hτ_nn : 0 ≤ expectedBernFDiv f P_X η ηHat)
    {labels : Fin n → Ω → Fin L} (hind : iIndepFun labels P)
    (hlaw : ∀ j : Fin n,
      HasLaw (labels j) (TauCeti.Probability.categoricalMeasure (distFreeBinSimplex A hK hL)) P) :
    let V : Ω → Fin L → ℕ := fun ω => labelCounts (fun j => labels j ω)
    P.real {ω | phiFinite f n α τ (V ω) = 1} ≤ α ∧
      P.real {ω | pValFinite f n τ (V ω) ≤ α} ≤ α ∧
      1 - α ≤ P.real {ω | tauFinite f n α (V ω) ≤ expectedBernFDiv f P_X η ηHat} := by
  intro V
  have hV := hasLaw_graspCounts_multinomial hind hlaw
  have hdisc0 := distFree_discrete_fDiv_le_expectedBernFDiv A hf_cvx hf_cont hK hL
    hη0 hη1 hHat0 hHat1 hT hO hC hint hint_fib hint_bern
  have hdisc : (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) *
      ((distFreeBinSimplex A hK hL).weights ℓ : ℝ)) ≤ expectedBernFDiv f P_X η ηHat := by
    simpa [distFreeBinSimplex_weights] using hdisc0
  exact ⟨grasp_finite_size_control hn hL hα₀ hα₁ hV hdisc hnull,
    grasp_pValFinite_superuniform hn hL ⟨hα₀.le, hα₁⟩ hV hdisc hnull,
    propo_CI_finite hn hL hα₀ hα₁ hV hdisc hτ_nn⟩

/-- **End-to-End Distribution-Free GRASP Asymptotic Pipeline**:
composing multinomial counts, Theorem 1, asymptotic size control, `pValAsym` super-uniformity,
and Proposition 4 asymptotic CI coverage as `n → ∞`. -/
theorem distFree_endToEnd_asym_size_and_CI {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X) {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {K L : ℕ}
    (hK : 0 < K) (hL : 2 ≤ L) {α τ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {η ηHat : 𝒳 → ℝ} {T : 𝒳 → ℝ → ℝ}
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hHat0 : ∀ x, 0 < ηHat x) (hHat1 : ∀ x, ηHat x < 1)
    (hT : ∀ x, Measurable (T x))
    (hO : ∀ x, A.lawO x = (graspCondLaw (η x) (ηHat x)).map (T x))
    (hC : ∀ x, A.lawC x = (TauCeti.Probability.uniformMeasure 0 1).map (T x))
    (hint : Integrable (fun z : 𝒳 × ℝ => f (A.psi z.1 z.2))
      (P_X.prod (volume.restrict (Ioc (0 : ℝ) 1))))
    (hint_fib : ∀ x, Integrable (fun t => f (A.fO x t / A.fC x t)) (A.lawC x))
    (hint_bern : Integrable (fun x => bernFDiv f (η x) (ηHat x)) P_X)
    (hbin_pos : ∀ ℓ : Fin L, 0 < distFreeBinProb A K L ℓ)
    (hnull : expectedBernFDiv f P_X η ηHat ≤ τ)
    (hτ_nn : 0 ≤ expectedBernFDiv f P_X η ηHat)
    {labels : ∀ n, Fin n → Ω n → Fin L} (hind : ∀ n, iIndepFun (labels n) (P n))
    (hlaw : ∀ n (j : Fin n),
      HasLaw (labels n j) (TauCeti.Probability.categoricalMeasure
        (distFreeBinSimplex A hK (by omega))) (P n)) :
    let V : ∀ n, Ω n → Fin L → ℕ := fun n ω => labelCounts (fun j => labels n j ω)
    Filter.limsup (fun n => (P n).real {ω | phiAsym f n α τ (V n ω) = 1}) atTop ≤ α ∧
      Filter.limsup (fun n => (P n).real {ω | pValAsym f n τ (V n ω) ≤ α}) atTop ≤ α ∧
      1 - α ≤ Filter.liminf (fun n => (P n).real
        {ω | tauAsym f n α (V n ω) ≤ expectedBernFDiv f P_X η ηHat}) atTop := by
  intro V
  have hL1 : 0 < L := by omega
  let q := distFreeBinSimplex A hK hL1
  have hq_pos : ∀ ℓ : Fin L, 0 < q.weights ℓ := fun ℓ => by
    rw [← NNReal.coe_pos, distFreeBinSimplex_weights]
    exact hbin_pos ℓ
  have hV : ∀ n, HasLaw (V n) (TauCeti.Probability.multinomialMeasure n q) (P n) :=
    fun n => hasLaw_graspCounts_multinomial (hind n) (hlaw n)
  have hdisc0 := distFree_discrete_fDiv_le_expectedBernFDiv A hf_cvx hf_cont hK hL1
    hη0 hη1 hHat0 hHat1 hT hO hC hint hint_fib hint_bern
  have hdisc : (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (q.weights ℓ : ℝ)) ≤
      expectedBernFDiv f P_X η ηHat := by
    simpa [q, distFreeBinSimplex_weights] using hdisc0
  exact ⟨grasp_asym_size_control hL hα₀ hα₁ hq_pos hV hdisc hnull,
    grasp_pValAsym_superuniform hL ⟨hα₀.le, hα₁.le⟩ hq_pos hV hdisc hnull,
    propo_CI_asym hL hα₀ hα₁ hq_pos hV hdisc hτ_nn⟩

/-- **End-to-End Algorithm 2 (Simple Score) Finite-Sample Pipeline**:
from i.i.d. `(X_j, W_j) ~ P_X ⊗ₘ graspKernel η ηHat` directly through `simpleLabel` counts
to finite-sample size control, `pValFinite` super-uniformity, and `tauFinite` CI coverage. -/
theorem simpleScore_endToEnd_finite_size_and_CI {Ω 𝒳 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    {α τ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {η ηHat : 𝒳 → ℝ} (hη_meas : Measurable η) (hHat_meas : Measurable ηHat)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hHat0 : ∀ x, 0 < ηHat x) (hHat1 : ∀ x, ηHat x < 1)
    (hint_g : Integrable (fun z : 𝒳 × ℝ => graspCondDensity (η z.1) (ηHat z.1) z.2)
      (P_X.prod (volume.restrict (Ioc (0 : ℝ) 1))))
    (hint_fg : Integrable (fun z : 𝒳 × ℝ => f (graspCondDensity (η z.1) (ηHat z.1) z.2))
      (P_X.prod (volume.restrict (Ioc (0 : ℝ) 1))))
    (hnull : expectedBernFDiv f P_X η ηHat ≤ τ)
    (hτ_nn : 0 ≤ expectedBernFDiv f P_X η ηHat)
    {XW : Fin n → Ω → 𝒳 × ℝ} (hind : iIndepFun XW P)
    (hlaw : ∀ j : Fin n, HasLaw (XW j) (P_X ⊗ₘ graspKernel η ηHat hη_meas hHat_meas) P) :
    let V : Ω → Fin L → ℕ := fun ω => labelCounts (fun j => simpleLabel hL (XW j ω).2)
    P.real {ω | phiFinite f n α τ (V ω) = 1} ≤ α ∧
      P.real {ω | pValFinite f n τ (V ω) ≤ α} ≤ α ∧
      1 - α ≤ P.real {ω | tauFinite f n α (V ω) ≤ expectedBernFDiv f P_X η ηHat} := by
  intro V
  have _ : IsMarkovKernel (graspKernel η ηHat hη_meas hHat_meas) :=
    isMarkovKernel_graspKernel η ηHat hη_meas hHat_meas
      (fun x => ⟨hη0 x, hη1 x⟩) (fun x => ⟨hHat0 x, hHat1 x⟩)
  let q := simpleScoreBinSimplex P_X hη_meas hHat_meas hη0 hη1 hHat0 hHat1 hL
  let φ : 𝒳 × ℝ → Fin L := fun z => simpleLabel hL z.2
  have hφ_meas : Measurable φ := (measurable_simpleLabel hL).comp measurable_snd
  have hind_lbl : iIndepFun (fun j ω => φ (XW j ω)) P :=
    hind.comp (fun _ => φ) (fun _ => hφ_meas)
  have hlaw_lbl : ∀ j : Fin n,
      HasLaw (fun ω => φ (XW j ω)) (TauCeti.Probability.categoricalMeasure q) P := by
    intro j
    refine ⟨hφ_meas.comp_aemeasurable (hlaw j).aemeasurable, ?_⟩
    rw [show (fun ω => φ (XW j ω)) = φ ∘ XW j from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable (hlaw j).aemeasurable,
      (hlaw j).map_eq]
    refine Measure.ext_of_singleton fun ℓ => ?_
    have hset_meas : MeasurableSet {z : 𝒳 × ℝ | simpleLabel hL z.2 = ℓ} :=
      (measurable_simpleLabel hL).comp measurable_snd (measurableSet_singleton ℓ)
    rw [Measure.map_apply hφ_meas (measurableSet_singleton ℓ),
      show φ ⁻¹' {ℓ} = {z : 𝒳 × ℝ | simpleLabel hL z.2 = ℓ} from rfl,
      Measure.compProd_apply hset_meas, TauCeti.Probability.categoricalMeasure_singleton]
    have hlint : ∫⁻ x, (graspKernel η ηHat hη_meas hHat_meas x)
        (Prod.mk x ⁻¹' {z : 𝒳 × ℝ | simpleLabel hL z.2 = ℓ}) ∂P_X =
        ∫⁻ x, ENNReal.ofReal (∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)),
          graspCondDensity (η x) (ηHat x) u) ∂P_X := by
      refine lintegral_congr fun x => ?_
      have hpre_x : Prod.mk x ⁻¹' {z : 𝒳 × ℝ | simpleLabel hL z.2 = ℓ} =
          {w : ℝ | simpleLabel hL w = ℓ} := rfl
      have _ := isProbabilityMeasure_graspCondLaw (hη0 x) (hη1 x) (hHat0 x) (hHat1 x)
      rw [hpre_x, graspKernel_apply,
        ← ENNReal.ofReal_toReal (measure_ne_top (graspCondLaw (η x) (ηHat x)) _)]
      congr 1
      exact prob_simpleLabel_eq_integral hL ℓ (hη0 x) (hη1 x) (hHat0 x) (hHat1 x)
    have hnn : ∀ x, 0 ≤ ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)),
        graspCondDensity (η x) (ηHat x) u := fun x =>
      intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right (by linarith)
        (Nat.cast_nonneg L)) fun u _ =>
        graspCondDensity_nonneg (hη0 x) (hη1 x) (hHat0 x) (hHat1 x) u
    have hint_x : Integrable (fun x =>
        ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)),
          graspCondDensity (η x) (ηHat x) u) P_X := by
      have hmeas_x : Measurable fun x =>
          (graspKernel η ηHat hη_meas hHat_meas x {w : ℝ | simpleLabel hL w = ℓ}).toReal :=
        (Kernel.measurable_coe _ (measurable_simpleLabel hL
          (measurableSet_singleton ℓ))).ennreal_toReal
      have hfun_eq : (fun x =>
          ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)),
            graspCondDensity (η x) (ηHat x) u) = fun x =>
          (graspKernel η ηHat hη_meas hHat_meas x {w : ℝ | simpleLabel hL w = ℓ}).toReal := by
        ext x; rw [graspKernel_apply, ← measureReal_def]
        exact (prob_simpleLabel_eq_integral hL ℓ (hη0 x) (hη1 x) (hHat0 x) (hHat1 x)).symm
      rw [hfun_eq]
      refine Integrable.of_bound hmeas_x.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => ?_)
      have _ := isProbabilityMeasure_graspCondLaw (hη0 x) (hη1 x) (hHat0 x) (hHat1 x)
      rw [graspKernel_apply, ← measureReal_def, Real.norm_eq_abs,
        abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint_x (Filter.Eventually.of_forall hnn),
      ← simpleScoreBinProb_def, ← simpleScoreBinSimplex_weights P_X hη_meas hHat_meas
        hη0 hη1 hHat0 hHat1 hL ℓ, ENNReal.ofReal_coe_nnreal]
  have hV := hasLaw_graspCounts_multinomial hind_lbl hlaw_lbl
  have hdisc0 := simpleScore_discrete_fDiv_le_expectedBernFDiv hf_cvx hf_cont hL hHat0 hHat1
    hint_g hint_fg
  have hdisc : (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (q.weights ℓ : ℝ)) ≤
      expectedBernFDiv f P_X η ηHat := by
    simpa [q, simpleScoreBinSimplex_weights] using hdisc0
  exact ⟨grasp_finite_size_control hn hL hα₀ hα₁ hV hdisc hnull,
    grasp_pValFinite_superuniform hn hL ⟨hα₀.le, hα₁⟩ hV hdisc hnull,
    propo_CI_finite hn hL hα₀ hα₁ hV hdisc hτ_nn⟩

private lemma measurable_graspRankLabel {K L : ℕ} (hL : 0 < L) :
    Measurable (fun z : ℝ × (Fin (K * L - 1) → ℝ) =>
      graspLabelOfRank K hL (graspRank z.1 z.2)) := by
  have hrank : Measurable fun z : ℝ × (Fin (K * L - 1) → ℝ) => graspRank z.1 z.2 := by
    have hfun : (fun z : ℝ × (Fin (K * L - 1) → ℝ) => graspRank z.1 z.2) = fun z =>
        1 + ∑ i : Fin (K * L - 1), if z.2 i ≤ z.1 then (1 : ℕ) else 0 := by
      ext z; simp [graspRank_def, Finset.sum_boole]
    rw [hfun]
    refine measurable_const.add (Finset.measurable_sum _ fun i _ => ?_)
    exact Measurable.ite
      (measurableSet_le ((measurable_pi_apply i).comp measurable_snd) measurable_fst)
      measurable_const measurable_const
  exact Measurable.of_discrete.comp hrank

private lemma hasLaw_modelX_rankLabel {K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (A : ModelXCdfAssumption) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ × (Fin (K * L - 1) → ℝ)}
    (hZ : HasLaw Z (A.lawO.prod (Measure.pi fun _ : Fin (K * L - 1) => A.lawC)) P) :
    HasLaw (fun ω => graspLabelOfRank K hL (graspRank (Z ω).1 (Z ω).2))
      (TauCeti.Probability.categoricalMeasure (modelXBinSimplex A hK hL)) P := by
  have _ := A.isProb_lawO
  have _ := A.isProb_lawC
  let φ : ℝ × (Fin (K * L - 1) → ℝ) → Fin L := fun z => graspLabelOfRank K hL (graspRank z.1 z.2)
  have hφ : Measurable φ := measurable_graspRankLabel hL
  refine ⟨hφ.comp_aemeasurable hZ.aemeasurable, ?_⟩
  rw [show (fun ω => graspLabelOfRank K hL (graspRank (Z ω).1 (Z ω).2)) = φ ∘ Z from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hZ.aemeasurable, hZ.map_eq]
  refine Measure.ext_of_singleton fun ℓ => ?_
  rw [Measure.map_apply hφ (measurableSet_singleton ℓ),
    TauCeti.Probability.categoricalMeasure_singleton,
    ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    show φ ⁻¹' {ℓ} = {z : ℝ × (Fin (K * L - 1) → ℝ) |
      graspLabelOfRank K hL (graspRank z.1 z.2) = ℓ} from rfl,
    prob_graspLabel_eq_modelXBinProb A hK hL ℓ, ← modelXBinSimplex_weights A hK hL ℓ,
    ENNReal.ofReal_coe_nnreal]

/-- **End-to-End Algorithm 3 (Model-X) Finite-Sample Pipeline**:
from i.i.d. rank-comparison tuples `(T(X_j, W_j), (T(X̃_{j,i}, W̃_{j,i})))` directly through
`graspRank` + `graspLabelOfRank` + `labelCounts` to finite-sample size control, `pValFinite`
super-uniformity, and `tauFinite` CI coverage (Theorems 3 & 4, Proposition 4). -/
theorem modelX_endToEnd_finite_size_and_CI {Ω 𝒳 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : ModelXCdfAssumption) {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {n K L : ℕ}
    (hn : 1 ≤ n) (hK : 0 < K) (hL : 1 ≤ L) {α τ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {η ηHat : 𝒳 → ℝ} (hη_meas : Measurable η) (hHat_meas : Measurable ηHat)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hHat0 : ∀ x, 0 < ηHat x) (hHat1 : ∀ x, ηHat x < 1)
    {T : 𝒳 × ℝ → ℝ} (hT : Measurable T)
    (hO : A.lawO = (P_X ⊗ₘ graspKernel η ηHat hη_meas hHat_meas).map T)
    (hC : A.lawC = (P_X.prod (TauCeti.Probability.uniformMeasure 0 1)).map T)
    (hint_psi : IntegrableOn (fun u => f (A.psi u)) (Ioc (0 : ℝ) 1) volume)
    (hint_f : Integrable (fun t => f (A.fO t / A.fC t)) A.lawC)
    (hint_bern : Integrable (fun x => bernFDiv f (η x) (ηHat x)) P_X)
    (hnull : expectedBernFDiv f P_X η ηHat ≤ τ)
    (hτ_nn : 0 ≤ expectedBernFDiv f P_X η ηHat)
    {Z : Fin n → Ω → ℝ × (Fin (K * L - 1) → ℝ)} (hind : iIndepFun Z P)
    (hlaw : ∀ j : Fin n,
      HasLaw (Z j) (A.lawO.prod (Measure.pi fun _ : Fin (K * L - 1) => A.lawC)) P) :
    let V : Ω → Fin L → ℕ := fun ω =>
      labelCounts (fun j => graspLabelOfRank K hL (graspRank (Z j ω).1 (Z j ω).2))
    P.real {ω | phiFinite f n α τ (V ω) = 1} ≤ α ∧
      P.real {ω | pValFinite f n τ (V ω) ≤ α} ≤ α ∧
      1 - α ≤ P.real {ω | tauFinite f n α (V ω) ≤ expectedBernFDiv f P_X η ηHat} := by
  intro V
  have hind_lbl : iIndepFun (fun j ω => graspLabelOfRank K hL (graspRank (Z j ω).1 (Z j ω).2)) P :=
    hind.comp (fun _ z => graspLabelOfRank K hL (graspRank z.1 z.2))
      (fun _ => measurable_graspRankLabel hL)
  have hlaw_lbl := fun j => hasLaw_modelX_rankLabel hK hL A (hlaw j)
  have hV := hasLaw_graspCounts_multinomial hind_lbl hlaw_lbl
  have hdisc0 := modelX_discrete_fDiv_le_expectedBernFDiv A hf_cvx hf_cont hK hL
    hη_meas hHat_meas hη0 hη1 hHat0 hHat1 hT hO hC hint_psi hint_f hint_bern
  have hdisc : (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) *
      ((modelXBinSimplex A hK hL).weights ℓ : ℝ)) ≤ expectedBernFDiv f P_X η ηHat := by
    simpa [modelXBinSimplex_weights] using hdisc0
  exact ⟨grasp_finite_size_control hn hL hα₀ hα₁ hV hdisc hnull,
    grasp_pValFinite_superuniform hn hL ⟨hα₀.le, hα₁⟩ hV hdisc hnull,
    propo_CI_finite hn hL hα₀ hα₁ hV hdisc hτ_nn⟩

/-- **End-to-End Algorithm 3 (Model-X) Asymptotic Pipeline**:
asymptotic size control (`phiAsym`), `pValAsym` super-uniformity, and Proposition 4 asymptotic
CI coverage directly from i.i.d. rank-comparison tuples `Z n`. -/
theorem modelX_endToEnd_asym_size_and_CI {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : ModelXCdfAssumption) {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {K L : ℕ}
    (hK : 0 < K) (hL : 2 ≤ L) {α τ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {η ηHat : 𝒳 → ℝ} (hη_meas : Measurable η) (hHat_meas : Measurable ηHat)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hHat0 : ∀ x, 0 < ηHat x) (hHat1 : ∀ x, ηHat x < 1)
    {T : 𝒳 × ℝ → ℝ} (hT : Measurable T)
    (hO : A.lawO = (P_X ⊗ₘ graspKernel η ηHat hη_meas hHat_meas).map T)
    (hC : A.lawC = (P_X.prod (TauCeti.Probability.uniformMeasure 0 1)).map T)
    (hint_psi : IntegrableOn (fun u => f (A.psi u)) (Ioc (0 : ℝ) 1) volume)
    (hint_f : Integrable (fun t => f (A.fO t / A.fC t)) A.lawC)
    (hint_bern : Integrable (fun x => bernFDiv f (η x) (ηHat x)) P_X)
    (hbin_pos : ∀ ℓ : Fin L, 0 < modelXBinProb A K L ℓ)
    (hnull : expectedBernFDiv f P_X η ηHat ≤ τ)
    (hτ_nn : 0 ≤ expectedBernFDiv f P_X η ηHat)
    {Z : ∀ n, Fin n → Ω n → ℝ × (Fin (K * L - 1) → ℝ)} (hind : ∀ n, iIndepFun (Z n) (P n))
    (hlaw : ∀ n (j : Fin n),
      HasLaw (Z n j) (A.lawO.prod (Measure.pi fun _ : Fin (K * L - 1) => A.lawC)) (P n)) :
    let V : ∀ n, Ω n → Fin L → ℕ := fun n ω =>
      labelCounts (fun j => graspLabelOfRank K (by omega)
        (graspRank (Z n j ω).1 (Z n j ω).2))
    Filter.limsup (fun n => (P n).real {ω | phiAsym f n α τ (V n ω) = 1}) atTop ≤ α ∧
      Filter.limsup (fun n => (P n).real {ω | pValAsym f n τ (V n ω) ≤ α}) atTop ≤ α ∧
      1 - α ≤ Filter.liminf (fun n => (P n).real
        {ω | tauAsym f n α (V n ω) ≤ expectedBernFDiv f P_X η ηHat}) atTop := by
  intro V
  have hL1 : 0 < L := by omega
  let q := modelXBinSimplex A hK hL1
  have hq_pos : ∀ ℓ : Fin L, 0 < q.weights ℓ := fun ℓ => by
    rw [← NNReal.coe_pos, modelXBinSimplex_weights]
    exact hbin_pos ℓ
  have hind_lbl : ∀ n, iIndepFun
      (fun j ω => graspLabelOfRank K hL1 (graspRank (Z n j ω).1 (Z n j ω).2)) (P n) :=
    fun n => (hind n).comp (fun _ z => graspLabelOfRank K hL1 (graspRank z.1 z.2))
      (fun _ => measurable_graspRankLabel hL1)
  have hlaw_lbl : ∀ n (j : Fin n), HasLaw
      (fun ω => graspLabelOfRank K hL1 (graspRank (Z n j ω).1 (Z n j ω).2))
      (TauCeti.Probability.categoricalMeasure q) (P n) :=
    fun n j => hasLaw_modelX_rankLabel hK hL1 A (hlaw n j)
  have hV : ∀ n, HasLaw (V n) (TauCeti.Probability.multinomialMeasure n q) (P n) :=
    fun n => hasLaw_graspCounts_multinomial (hind_lbl n) (hlaw_lbl n)
  have hdisc0 := modelX_discrete_fDiv_le_expectedBernFDiv A hf_cvx hf_cont hK hL1
    hη_meas hHat_meas hη0 hη1 hHat0 hHat1 hT hO hC hint_psi hint_f hint_bern
  have hdisc : (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * (q.weights ℓ : ℝ)) ≤
      expectedBernFDiv f P_X η ηHat := by
    simpa [q, modelXBinSimplex_weights] using hdisc0
  exact ⟨grasp_asym_size_control hL hα₀ hα₁ hq_pos hV hdisc hnull,
    grasp_pValAsym_superuniform hL ⟨hα₀.le, hα₁.le⟩ hq_pos hV hdisc hnull,
    propo_CI_asym hL hα₀ hα₁ hq_pos hV hdisc hτ_nn⟩

/-! ### Part 5: Joint Non-Vacuity Witnesses -/

private noncomputable def witnessModelXCdf : ModelXCdfAssumption where
  lawO := graspCondLaw (1 / 4) (1 / 2)
  lawC := TauCeti.Probability.uniformMeasure 0 1
  fO := graspCondDensity (1 / 4) (1 / 2)
  fC := TauCeti.Probability.uniformPDFReal 0 1
  psi := graspCondDensity (1 / 4) (1 / 2)
  isProb_lawO := isProbabilityMeasure_graspCondLaw (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  isProb_lawC := TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  lawO_eq_withDensity := graspCondLaw_eq_withDensity_volume (1 / 4) (by norm_num) (by norm_num)
  lawC_eq_withDensity := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal t
  fO_nonneg := graspCondDensity_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  fC_nonneg := fun t => by
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · rw [TauCeti.Probability.uniformPDFReal_of_mem ht]; norm_num
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem ht]
  measurable_fO := measurable_graspCondDensity (1 / 4) (1 / 2)
  measurable_fC := TauCeti.Probability.measurable_uniformPDFReal
  psi_nonneg := graspCondDensity_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  measurable_psi := measurable_graspCondDensity (1 / 4) (1 / 2)
  map_cdf_lawO := by
    have hae : cdf (TauCeti.Probability.uniformMeasure 0 1) =ᵐ[graspCondLaw (1 / 4) (1 / 2)]
        id := by
      have hwith := graspCondLaw_eq_withDensity_uniform (ηHat := 1 / 2) (1 / 4)
        (by norm_num) (by norm_num)
      rw [hwith]
      filter_upwards [(Measure.ae_le_iff_absolutelyContinuous.mpr
        (withDensity_absolutelyContinuous _ _))
          TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one t]
      have h1 : ¬ t ≤ 0 := not_le.mpr ht.1
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · simp [h1, not_le.mpr hlt]
      · simp [h1]
    rw [Measure.map_congr hae, Measure.map_id,
      graspCondLaw_eq_withDensity_uniform (ηHat := 1 / 2) (1 / 4) (by norm_num) (by norm_num),
      TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  ac_lawO_lawC := by
    rw [graspCondLaw_eq_withDensity_uniform (ηHat := 1 / 2) (1 / 4) (by norm_num) (by norm_num)]
    exact withDensity_absolutelyContinuous _ _
  psi_comp_cdf_ae := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one t,
      TauCeti.Probability.uniformPDFReal_of_mem ht]
    have h1 : ¬ t ≤ 0 := not_le.mpr ht.1
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · simp [h1, not_le.mpr hlt]
    · simp [h1]

private noncomputable def witnessDistFreeCdf :
    DistFreeCdfAssumption ℝ (TauCeti.Probability.uniformMeasure 0 1) where
  lawO := fun _ => witnessModelXCdf.lawO
  lawC := fun _ => witnessModelXCdf.lawC
  fO := fun _ => witnessModelXCdf.fO
  fC := fun _ => witnessModelXCdf.fC
  psi := fun _ => witnessModelXCdf.psi
  isProb_lawO := fun _ => witnessModelXCdf.isProb_lawO
  isProb_lawC := fun _ => witnessModelXCdf.isProb_lawC
  lawO_eq_withDensity := fun _ => witnessModelXCdf.lawO_eq_withDensity
  lawC_eq_withDensity := fun _ => witnessModelXCdf.lawC_eq_withDensity
  fO_nonneg := fun _ => witnessModelXCdf.fO_nonneg
  fC_nonneg := fun _ => witnessModelXCdf.fC_nonneg
  measurable_fO := fun _ => witnessModelXCdf.measurable_fO
  measurable_fC := fun _ => witnessModelXCdf.measurable_fC
  psi_nonneg := fun _ => witnessModelXCdf.psi_nonneg
  measurable_psi := witnessModelXCdf.measurable_psi.comp measurable_snd
  map_cdf_lawO := fun _ => witnessModelXCdf.map_cdf_lawO
  ac_lawO_lawC := fun _ => witnessModelXCdf.ac_lawO_lawC
  psi_comp_cdf_ae := fun _ => witnessModelXCdf.psi_comp_cdf_ae

private lemma witness_psi_ge_half {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ graspCondDensity (1 / 4) (1 / 2) u := by
  rw [graspCondDensity_def]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · exfalso
    by_cases hlt : u < 1 / 2
    · exact h1 ⟨hu.1, hlt⟩
    · exact h2 ⟨not_lt.mp hlt, hu.2⟩

private lemma witness_psi_le_two (u : ℝ) :
    graspCondDensity (1 / 4) (1 / 2) u ≤ 2 := by
  rw [graspCondDensity_def]
  split_ifs <;> norm_num

/-- **Joint Non-Vacuity Witness (Distribution-Free & Proposition 2)**:
on `𝒳 = ℝ` with `P_X = Unif[0, 1]`, `η = 1/4`, `η̂ = 1/2` (`η ≠ η̂`), `T(x, w) = w`,
`f(t) = (t - 1)^2`, `K = 1`, `L = 55`, and `α = 1/4`, every hypothesis of `DistFreeCdfAssumption`,
Theorem 1 (`distFree_discrete_fDiv_le_expectedBernFDiv`), Proposition 2 (`phiFinite_le_phiAsym`),
and strictly positive bin probabilities holds jointly, with `expectedBernFDiv f P_X η η̂ = 1/4 > 0`.
-/
theorem distFree_joint_nonvacuity_witness :
    let P_X : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let f : ℝ → ℝ := fun t => (t - 1) ^ 2
    let η : ℝ → ℝ := fun _ => 1 / 4
    let ηHat : ℝ → ℝ := fun _ => 1 / 2
    let K : ℕ := 1
    let L : ℕ := 55
    let α : ℝ := 1 / 4
    ∃ A : DistFreeCdfAssumption ℝ P_X,
      Nontrivial ℝ ∧ IsProbabilityMeasure P_X ∧ ConvexOn ℝ Set.univ f ∧ Continuous f ∧
        f 1 = 0 ∧ 55 ≤ L ∧ α ∈ Ioo (0 : ℝ) 1 ∧ η 0 ≠ ηHat 0 ∧
        expectedBernFDiv f P_X η ηHat = 1 / 4 ∧ 0 < expectedBernFDiv f P_X η ηHat ∧
        (∀ ℓ : Fin L, 0 < distFreeBinProb A K L ℓ) ∧
        (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * distFreeBinProb A K L ℓ) ≤
          expectedBernFDiv f P_X η ηHat ∧
        (∀ n (V : Fin L → ℕ), phiFinite f n α (expectedBernFDiv f P_X η ηHat) V ≤
          phiAsym f n α (expectedBernFDiv f P_X η ηHat) V) := by
  intro P_X f η ηHat K L α
  let A : DistFreeCdfAssumption ℝ P_X := witnessDistFreeCdf
  refine ⟨A, ?_⟩
  have hP_X : IsProbabilityMeasure P_X :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hf_cvx : ConvexOn ℝ Set.univ f :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab => by
      simp only [f, smul_eq_mul]
      have hid : a * (u - 1) ^ 2 + b * (v - 1) ^ 2 - (a * u + b * v - 1) ^ 2 =
          a * b * (u - v) ^ 2 := by
        have h1 : a * u + b * v - 1 = a * (u - 1) + b * (v - 1) := by
          calc a * u + b * v - 1 = a * u + b * v - (a + b) := by rw [hab]
            _ = _ := by ring
        calc a * (u - 1) ^ 2 + b * (v - 1) ^ 2 - (a * u + b * v - 1) ^ 2
            = (a + b) * (a * (u - 1) ^ 2 + b * (v - 1) ^ 2) -
                (a * (u - 1) + b * (v - 1)) ^ 2 := by rw [hab, one_mul, h1]
          _ = _ := by ring
      have hpos : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith⟩
  have hf_cont : Continuous f := (continuous_id.sub continuous_const).pow 2
  have hexp : expectedBernFDiv f P_X η ηHat = 1 / 4 := by
    rw [expectedBernFDiv_def]
    dsimp only [η, ηHat]
    rw [integral_const, probReal_univ, one_smul, bernFDiv_def]
    norm_num [f]
  have hint_prod : Integrable (fun z : ℝ × ℝ => f (A.psi z.1 z.2))
      (P_X.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine Integrable.of_bound
      ((hf_cont.measurable.comp A.measurable_psi).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun z => ?_)
    have h0 := A.psi_nonneg z.1 z.2
    have h2 : A.psi z.1 z.2 ≤ 2 := witness_psi_le_two z.2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hint_fib : ∀ x : ℝ, Integrable (fun t => f (A.fO x t / A.fC x t)) (A.lawC x) := by
    intro x
    have _ := A.isProb_lawC x
    refine Integrable.of_bound
      ((hf_cont.measurable.comp ((A.measurable_fO x).div (A.measurable_fC x))).aestronglyMeasurable)
      1 ?_
    change ∀ᵐ t ∂(TauCeti.Probability.uniformMeasure 0 1), _
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
    have hfc : A.fC x t = 1 := by
      simp [A, witnessDistFreeCdf, witnessModelXCdf, TauCeti.Probability.uniformPDFReal_of_mem ht]
    have hfo0 : 0 ≤ A.fO x t := A.fO_nonneg x t
    have hfo2 : A.fO x t ≤ 2 := witness_psi_le_two t
    rw [hfc, div_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hdisc := distFree_discrete_fDiv_le_expectedBernFDiv A hf_cvx hf_cont
    (by norm_num : 0 < K) (by norm_num : 0 < L) (η := η) (ηHat := ηHat) (T := fun _ w => w)
    (fun _ => by norm_num [η]) (fun _ => by norm_num [η])
    (fun _ => by norm_num [ηHat]) (fun _ => by norm_num [ηHat])
    (fun _ => measurable_id)
    (fun _ => by simp [A, witnessDistFreeCdf, witnessModelXCdf]; norm_num [η, ηHat])
    (fun _ => by simp [A, witnessDistFreeCdf, witnessModelXCdf])
    hint_prod hint_fib (by dsimp only [η, ηHat]; exact integrable_const _)
  have hpos_bin : ∀ ℓ : Fin L, 0 < distFreeBinProb A K L ℓ := fun ℓ => by
    have hcongr : (fun x => ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * A.psi x u) =
        fun _ => ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * A.psi 0 u := rfl
    rw [distFreeBinProb_def, hcongr, integral_const, probReal_univ, one_smul]
    have hpsi_int : IntervalIntegrable (fun u => bernsteinBlock K L ℓ u * A.psi 0 u) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (Integrable.of_bound
          ((continuous_bernsteinBlock K L ℓ).measurable.fun_mul
            (measurable_graspCondDensity (1 / 4) (1 / 2))).aestronglyMeasurable 2
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
            have hb0 := bernsteinBlock_nonneg K L ℓ ⟨hu.1.le, hu.2⟩
            have hb1 := bernsteinBlock_le_one (by norm_num : 0 < K) (by norm_num : 0 < L) ℓ
              ⟨hu.1.le, hu.2⟩
            have hp0 := A.psi_nonneg 0 u
            have hp2 : A.psi 0 u ≤ 2 := witness_psi_le_two u
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb0 hp0)]
            nlinarith))
    have hlow_int : IntervalIntegrable (fun u => bernsteinBlock K L ℓ u * (1 / 2 : ℝ)) volume 0 1 :=
      ((continuous_bernsteinBlock K L ℓ).mul continuous_const).intervalIntegrable 0 1
    have hle : ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * (1 / 2 : ℝ) ≤
        ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * A.psi 0 u := by
      refine intervalIntegral.integral_mono_on zero_le_one hlow_int hpsi_int fun u hu => ?_
      exact mul_le_mul_of_nonneg_left (witness_psi_ge_half hu) (bernsteinBlock_nonneg K L ℓ hu)
    rw [intervalIntegral.integral_mul_const,
      integral_bernsteinBlock (by norm_num : 0 < K) (by norm_num : 0 < L) ℓ] at hle
    have hpos_val : (0 : ℝ) < (1 / (L : ℝ)) * (1 / 2 : ℝ) := by norm_num [L]
    exact hpos_val.trans_le hle
  have hne_ball : (fDivBallPos f L (expectedBernFDiv f P_X η ηHat)).Nonempty :=
    ⟨fun _ => (L : ℝ)⁻¹, uniformVec_mem_fDivBallPos (by norm_num : 0 < L)
      (by rw [hexp]; norm_num [f])⟩
  exact ⟨inferInstance, hP_X, hf_cvx, hf_cont, by norm_num [f], le_rfl,
    ⟨by norm_num, by norm_num⟩, by norm_num [η, ηHat], hexp, by rw [hexp]; norm_num,
    hpos_bin, hdisc, fun n V => phiFinite_le_phiAsym le_rfl ⟨by norm_num, by norm_num⟩ hne_ball V⟩

/-- **Joint Non-Vacuity Witness (Model-X & Theorems 3–4)**:
on `𝒳 = ℝ`, `P_X = Unif[0, 1]`, `η = 1/4`, `η̂ = 1/2`, `T(x, w) = w`, `f(t) = (t - 1)^2`,
`K = 1`, `L = 55`, every hypothesis of `ModelXCdfAssumption` and Theorem 3
(`modelX_discrete_fDiv_le_expectedBernFDiv`) holds jointly with `∀ ℓ, 0 < modelXBinProb A K L ℓ`
and `expectedBernFDiv f P_X η ηHat = 1/4 > 0`. -/
theorem modelX_joint_nonvacuity_witness :
    let P_X : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let f : ℝ → ℝ := fun t => (t - 1) ^ 2
    let η : ℝ → ℝ := fun _ => 1 / 4
    let ηHat : ℝ → ℝ := fun _ => 1 / 2
    let K : ℕ := 1
    let L : ℕ := 55
    ∃ A : ModelXCdfAssumption,
      IsProbabilityMeasure P_X ∧ ConvexOn ℝ Set.univ f ∧ Continuous f ∧ f 1 = 0 ∧
        expectedBernFDiv f P_X η ηHat = 1 / 4 ∧ 0 < expectedBernFDiv f P_X η ηHat ∧
        (∀ ℓ : Fin L, 0 < modelXBinProb A K L ℓ) ∧
        (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * modelXBinProb A K L ℓ) ≤
          expectedBernFDiv f P_X η ηHat := by
  intro P_X f η ηHat K L
  let A : ModelXCdfAssumption := witnessModelXCdf
  refine ⟨A, ?_⟩
  have hP_X : IsProbabilityMeasure P_X :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ := A.isProb_lawC
  have _ : IsProbabilityMeasure (graspCondLaw (1 / 4) (1 / 2)) := witnessModelXCdf.isProb_lawO
  have hf_cvx : ConvexOn ℝ Set.univ f :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab => by
      simp only [f, smul_eq_mul]
      have hid : a * (u - 1) ^ 2 + b * (v - 1) ^ 2 - (a * u + b * v - 1) ^ 2 =
          a * b * (u - v) ^ 2 := by
        have h1 : a * u + b * v - 1 = a * (u - 1) + b * (v - 1) := by
          calc a * u + b * v - 1 = a * u + b * v - (a + b) := by rw [hab]
            _ = _ := by ring
        calc a * (u - 1) ^ 2 + b * (v - 1) ^ 2 - (a * u + b * v - 1) ^ 2
            = (a + b) * (a * (u - 1) ^ 2 + b * (v - 1) ^ 2) -
                (a * (u - 1) + b * (v - 1)) ^ 2 := by rw [hab, one_mul, h1]
          _ = _ := by ring
      have hpos : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith⟩
  have hf_cont : Continuous f := (continuous_id.sub continuous_const).pow 2
  have hexp : expectedBernFDiv f P_X η ηHat = 1 / 4 := by
    rw [expectedBernFDiv_def]
    dsimp only [η, ηHat]
    rw [integral_const, probReal_univ, one_smul, bernFDiv_def]
    norm_num [f]
  have hint_psi : IntegrableOn (fun u => f (A.psi u)) (Ioc (0 : ℝ) 1) volume := by
    refine Integrable.of_bound
      ((hf_cont.measurable.comp A.measurable_psi).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun u => ?_)
    have h0 := A.psi_nonneg u
    have h2 : A.psi u ≤ 2 := witness_psi_le_two u
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hint_f : Integrable (fun t => f (A.fO t / A.fC t)) A.lawC := by
    refine Integrable.of_bound
      ((hf_cont.measurable.comp (A.measurable_fO.div A.measurable_fC)).aestronglyMeasurable) 1 ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
    have hfc : A.fC t = 1 := by
      simp [A, witnessModelXCdf, TauCeti.Probability.uniformPDFReal_of_mem ht]
    have hfo0 := A.fO_nonneg t
    have hfo2 : A.fO t ≤ 2 := witness_psi_le_two t
    rw [hfc, div_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hker_eq : graspKernel η ηHat measurable_const measurable_const =
      Kernel.const ℝ (graspCondLaw (1 / 4) (1 / 2)) := by
    ext x s _; rw [graspKernel_apply, Kernel.const_apply]
  have hO : A.lawO =
      (P_X ⊗ₘ graspKernel η ηHat measurable_const measurable_const).map Prod.snd := by
    rw [hker_eq, Measure.compProd_const, Measure.map_snd_prod, measure_univ, one_smul]
    rfl
  have hC : A.lawC = (P_X.prod (TauCeti.Probability.uniformMeasure 0 1)).map Prod.snd := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    rfl
  have hdisc := modelX_discrete_fDiv_le_expectedBernFDiv A hf_cvx hf_cont
    (by norm_num : 0 < K) (by norm_num : 0 < L) measurable_const measurable_const
    (fun _ => by norm_num [η]) (fun _ => by norm_num [η])
    (fun _ => by norm_num [ηHat]) (fun _ => by norm_num [ηHat])
    measurable_snd hO hC hint_psi hint_f (integrable_const _)
  have hpos_bin : ∀ ℓ : Fin L, 0 < modelXBinProb A K L ℓ := fun ℓ => by
    rw [modelXBinProb_def]
    have hpsi_int : IntervalIntegrable (fun u => bernsteinBlock K L ℓ u * A.psi u) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (Integrable.of_bound
          ((continuous_bernsteinBlock K L ℓ).measurable.fun_mul
            A.measurable_psi).aestronglyMeasurable 2
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
            have hb0 := bernsteinBlock_nonneg K L ℓ ⟨hu.1.le, hu.2⟩
            have hb1 := bernsteinBlock_le_one (by norm_num : 0 < K) (by norm_num : 0 < L) ℓ
              ⟨hu.1.le, hu.2⟩
            have hp0 := A.psi_nonneg u
            have hp2 : A.psi u ≤ 2 := witness_psi_le_two u
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb0 hp0)]
            nlinarith))
    have hlow_int : IntervalIntegrable (fun u => bernsteinBlock K L ℓ u * (1 / 2 : ℝ)) volume 0 1 :=
      ((continuous_bernsteinBlock K L ℓ).mul continuous_const).intervalIntegrable 0 1
    have hle : ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * (1 / 2 : ℝ) ≤
        ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * A.psi u := by
      refine intervalIntegral.integral_mono_on zero_le_one hlow_int hpsi_int fun u hu => ?_
      exact mul_le_mul_of_nonneg_left (witness_psi_ge_half hu) (bernsteinBlock_nonneg K L ℓ hu)
    rw [intervalIntegral.integral_mul_const,
      integral_bernsteinBlock (by norm_num : 0 < K) (by norm_num : 0 < L) ℓ] at hle
    have hpos_val : (0 : ℝ) < (1 / (L : ℝ)) * (1 / 2 : ℝ) := by norm_num [L]
    exact hpos_val.trans_le hle
  exact ⟨hP_X, hf_cvx, hf_cont, by norm_num [f], hexp, by rw [hexp]; norm_num, hpos_bin, hdisc⟩

end

end Papers.arxiv_2209_02064
