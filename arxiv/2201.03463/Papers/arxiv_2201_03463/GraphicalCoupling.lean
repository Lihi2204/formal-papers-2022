module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463, https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03463.GraphicalConstruction

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Perturbative Coupling Law of the Exclusion Process with Reservoirs

Formalizes the equilibrium-independence and perturbative distribution identities of Section 3.1
(`\label{sec:graphical}`, Lemma 12 `\label{perturbation}`) of Justin Salez, *Universality of cutoff
for exclusion with reservoirs* (`arXiv:2201.03463`, `draft.tex`,
lines 525–545):

1. **Conditional equilibrium law and independence**: `measure_clock_event_inter_graphicalXStar`,
   `prob_graphicalXStar_eq`, and `graphMeasure_preimage_clock_event`.
2. **Perturbative representation of the transition semigroup (Lemma 12 `\label{perturbation}`)**:
   `noiseLaw`, `isProbDist_noiseLaw`, `exclTransition_eq_perturbedDist`, `extremalNoiseLaw`,
   `isProbDist_extremalNoiseLaw`, `exclTransition_extremal_eq_perturbedDist`, and
   `zMarginal_noiseLaw_eq_exclTransition_zero`.

## Main declarations

- `measure_clock_event_inter_graphicalXStar`, `prob_graphicalXStar_eq`,
  `graphMeasure_preimage_clock_event`.
- `noiseLaw`, `noiseLaw_of_nonneg`, `isProbDist_noiseLaw`, `exclTransition_eq_perturbedDist`.
- `extremalNoiseLaw`, `extremalNoiseLaw_def`, `extremalNoiseLaw_eq_zero_of_ne`,
  `zMarginal_extremalNoiseLaw`, `meanNoiseVec_extremalNoiseLaw`, `isProbDist_extremalNoiseLaw`,
  `exclTransition_extremal_eq_perturbedDist`, `zMarginal_noiseLaw_eq_exclTransition_zero`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463`):
  - Section 3.1 (`lines 525–545`, Lemma 12 `\label{perturbation}`):
    `measure_clock_event_inter_graphicalXStar`, `prob_graphicalXStar_eq`, `noiseLaw`,
    `exclTransition_eq_perturbedDist`, `extremalNoiseLaw`,
    `exclTransition_extremal_eq_perturbedDist`, `zMarginal_noiseLaw_eq_exclTransition_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2201_03463

noncomputable section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### Conditional equilibrium law of `X^\star(t)` and perturbative law identities
(Lemma 12 `\label{perturbation}`) -/

section GraphicalCoupling

private lemma map_graphicalStep_pi {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (e₀ : GraphEvent V) :
    (((isProbDist_boolBitDist h0 h1).toPMF.toMeasure).prod
        (isProbDist_bernoulliProdDist h0 h1).toPMF.toMeasure).map
        (fun p : Bool × (V → Bool) ↦ graphicalStep e₀ p.1 p.2) =
      (isProbDist_bernoulliProdDist h0 h1).toPMF.toMeasure := by
  have hmeas : Measurable (fun p : Bool × (V → Bool) ↦ graphicalStep e₀ p.1 p.2) :=
    measurable_uncurry_countable fun _ ↦ measurable_from_top
  refine Measure.ext_of_singleton fun z ↦ ?_
  let pre : Set (Bool × (V → Bool)) :=
    (fun p : Bool × (V → Bool) ↦ graphicalStep e₀ p.1 p.2) ⁻¹' {z}
  have hpre : MeasurableSet pre := hmeas (measurableSet_singleton z)
  rw [Measure.map_apply hmeas (measurableSet_singleton z), ← lintegral_indicator_one hpre,
    lintegral_prod (pre.indicator 1) (measurable_const.indicator hpre).aemeasurable]
  have hfin :
      (∫⁻ b, ∫⁻ ζ, pre.indicator 1 (b, ζ)
          ∂(isProbDist_bernoulliProdDist h0 h1).toPMF.toMeasure
          ∂(isProbDist_boolBitDist h0 h1).toPMF.toMeasure) =
        ∑ b : Bool, ENNReal.ofReal (boolBitDist ρ b) *
          ∑ ζ : V → Bool, ENNReal.ofReal (bernoulliProdDist V ρ ζ) * pre.indicator 1 (b, ζ) := by
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [lintegral_fintype, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
      IsProbDist.toPMF_apply, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ζ), IsProbDist.toPMF_apply,
      mul_comm]
  rw [hfin]
  have hsum :
      (∑ b : Bool, ENNReal.ofReal (boolBitDist ρ b) *
          ∑ ζ : V → Bool, ENNReal.ofReal (bernoulliProdDist V ρ ζ) * pre.indicator 1 (b, ζ)) =
        ENNReal.ofReal (bernoulliProdDist V ρ z) := by
    have hpt (b : Bool) (ζ : V → Bool) :
        ENNReal.ofReal (boolBitDist ρ b) *
            (ENNReal.ofReal (bernoulliProdDist V ρ ζ) * pre.indicator 1 (b, ζ)) =
          ENNReal.ofReal (boolBitDist ρ b * bernoulliProdDist V ρ ζ *
            (if graphicalStep e₀ b ζ = z then 1 else 0)) := by
      by_cases h : graphicalStep e₀ b ζ = z
      · simp [pre, h, ← ENNReal.ofReal_mul ((isProbDist_boolBitDist h0 h1).nonneg b)]
      · simp [pre, h]
    have hsum_b (b : Bool) :
        ENNReal.ofReal (boolBitDist ρ b) *
            (∑ ζ : V → Bool, ENNReal.ofReal (bernoulliProdDist V ρ ζ) * pre.indicator 1 (b, ζ)) =
          ENNReal.ofReal (∑ ζ : V → Bool,
            boolBitDist ρ b * bernoulliProdDist V ρ ζ *
              (if graphicalStep e₀ b ζ = z then 1 else 0)) := by
      rw [Finset.mul_sum]
      simp_rw [hpt b]
      rw [← ENNReal.ofReal_sum_of_nonneg fun ζ _ ↦
        mul_nonneg (mul_nonneg ((isProbDist_boolBitDist h0 h1).nonneg b)
          ((isProbDist_bernoulliProdDist h0 h1).nonneg ζ)) (by split_ifs <;> norm_num)]
    simp_rw [hsum_b]
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ Finset.sum_nonneg fun ζ _ ↦
      mul_nonneg (mul_nonneg ((isProbDist_boolBitDist h0 h1).nonneg b)
        ((isProbDist_bernoulliProdDist h0 h1).nonneg ζ)) (by split_ifs <;> norm_num)]
    congr 1
    cases e₀ with
    | idle =>
      have hid (b : Bool) :
          ∑ ζ : V → Bool, boolBitDist ρ b * bernoulliProdDist V ρ ζ *
              (if graphicalStep .idle b ζ = z then (1 : ℝ) else 0) =
            boolBitDist ρ b * bernoulliProdDist V ρ z := by
        have hite (ζ : V → Bool) :
            boolBitDist ρ b * bernoulliProdDist V ρ ζ *
                (if graphicalStep .idle b ζ = z then (1 : ℝ) else 0) =
              if ζ = z then boolBitDist ρ b * bernoulliProdDist V ρ z else 0 := by
          by_cases h : ζ = z <;> simp [h]
        simp_rw [hite]; simp
      simp_rw [hid, ← Finset.sum_mul, (isProbDist_boolBitDist h0 h1).sum_eq_one, one_mul]
    | swap i j =>
      have hsw (b : Bool) :
          ∑ ζ : V → Bool, boolBitDist ρ b * bernoulliProdDist V ρ ζ *
              (if graphicalStep (.swap i j) b ζ = z then (1 : ℝ) else 0) =
            boolBitDist ρ b * bernoulliProdDist V ρ z := by
        have hite (ζ : V → Bool) :
            boolBitDist ρ b * bernoulliProdDist V ρ ζ *
                (if graphicalStep (.swap i j) b ζ = z then (1 : ℝ) else 0) =
              if ζ = swapCfg i j z then boolBitDist ρ b * bernoulliProdDist V ρ z else 0 := by
          by_cases h : swapCfg i j ζ = z
          · have h' := (swapCfg_eq_iff i j ζ z).mp h
            have hpi : bernoulliProdDist V ρ ζ = bernoulliProdDist V ρ z := by
              rw [← h, bernoulliProdDist_swapCfg]
            have h1' : (if graphicalStep (.swap i j) b ζ = z then (1 : ℝ) else 0) = 1 := by
              simp [h]
            have h2' :
                (if ζ = swapCfg i j z then boolBitDist ρ b * bernoulliProdDist V ρ z else 0) =
                  boolBitDist ρ b * bernoulliProdDist V ρ z := by simp [h']
            rw [h1', h2', mul_one, hpi]
          · have h' : ζ ≠ swapCfg i j z := fun hc ↦ h ((swapCfg_eq_iff i j ζ z).mpr hc)
            simp [h, h']
        simp_rw [hite]; simp
      simp_rw [hsw, ← Finset.sum_mul, (isProbDist_boolBitDist h0 h1).sum_eq_one, one_mul]
    | resample i =>
      rw [Fintype.sum_bool]
      have hsplit (b : Bool) :
          ∑ ζ : V → Bool, boolBitDist ρ b * bernoulliProdDist V ρ ζ *
              (if graphicalStep (.resample i) b ζ = z then (1 : ℝ) else 0) =
            if z i = b then
              boolBitDist ρ b * (bernoulliProdDist V ρ (setCfg i true z) +
                bernoulliProdDist V ρ (setCfg i false z)) else 0 := by
        by_cases hzi : z i = b
        · simp only [hzi, ↓reduceIte]
          have hset (ζ : V → Bool) :
              setCfg i b ζ = z ↔ ζ = setCfg i true z ∨ ζ = setCfg i false z := by
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · cases hζi : ζ i
              · right; ext k; by_cases hk : k = i
                · subst hk; simp [hζi]
                · rw [← h]; simp [hk]
              · left; ext k; by_cases hk : k = i
                · subst hk; simp [hζi]
                · rw [← h]; simp [hk]
            · rcases h with rfl | rfl <;> ext k <;> by_cases hk : k = i <;> simp [hk, hzi]
          have hne_tf : setCfg i true z ≠ setCfg i false z := fun h ↦ by
            have := congrFun h i; simp at this
          have hite (ζ : V → Bool) :
              boolBitDist ρ b * bernoulliProdDist V ρ ζ *
                  (if graphicalStep (.resample i) b ζ = z then (1 : ℝ) else 0) =
                (if ζ = setCfg i true z then
                    boolBitDist ρ b * bernoulliProdDist V ρ (setCfg i true z) else 0) +
                  (if ζ = setCfg i false z then
                    boolBitDist ρ b * bernoulliProdDist V ρ (setCfg i false z) else 0) := by
            by_cases h1' : ζ = setCfg i true z
            · subst h1'; simp [hne_tf, (hset _).mpr (Or.inl rfl)]
            · by_cases h0' : ζ = setCfg i false z
              · subst h0'; simp [hne_tf.symm, (hset _).mpr (Or.inr rfl)]
              · have hn : setCfg i b ζ ≠ z := fun hc ↦ ((hset ζ).mp hc).elim h1' h0'
                simp [h1', h0', hn]
          simp_rw [hite, Finset.sum_add_distrib]; simp [mul_add]
        · simp only [hzi, ↓reduceIte]
          refine Finset.sum_eq_zero fun ζ _ ↦ ?_
          have hn : setCfg i b ζ ≠ z := fun hc ↦ hzi (by simpa using (congrFun hc i).symm)
          simp [hn]
      simp_rw [hsplit]
      cases hzi : z i
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        have hfalse : setCfg i false z = z := by ext k; by_cases hk : k = i <;> simp [hk, hzi]
        have hbal := mul_bernoulliProdDist_setCfg ρ i (x := z) (y := setCfg i true z) hzi rfl
        rw [hfalse, boolBitDist_false]; linarith
      · simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
        have htrue : setCfg i true z = z := by ext k; by_cases hk : k = i <;> simp [hk, hzi]
        have hbal := mul_bernoulliProdDist_setCfg ρ i (x := setCfg i false z) (y := z)
          (by simp) (by ext k; by_cases hk : k = i <;> simp [hk, hzi])
        rw [htrue, boolBitDist_true]; linarith
  rw [hsum, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
    IsProbDist.toPMF_apply]

private lemma map_graphicalFold_pi {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (n : ℕ) (e : ℕ → GraphEvent V) :
    ((Measure.infinitePi fun _ : ℕ ↦ (isProbDist_boolBitDist h0 h1).toPMF.toMeasure).prod
        (isProbDist_bernoulliProdDist h0 h1).toPMF.toMeasure).map
        (fun q : (ℕ → Bool) × (V → Bool) ↦ graphicalFold e q.1 n q.2) =
      (isProbDist_bernoulliProdDist h0 h1).toPMF.toMeasure := by
  let μB := (isProbDist_boolBitDist h0 h1).toPMF.toMeasure
  let PB := Measure.infinitePi fun _ : ℕ ↦ μB
  let μPi := (isProbDist_bernoulliProdDist (V := V) h0 h1).toPMF.toMeasure
  induction n generalizing e with
  | zero => simp [graphicalFold_zero]
  | succ n ih =>
    have hm_step_b : Measurable (fun p : Bool × (V → Bool) ↦ graphicalStep (e 0) p.1 p.2) :=
      measurable_uncurry_countable fun _ ↦ measurable_from_top
    have hm_step1 : Measurable (fun r : (Bool × (ℕ → Bool)) × (V → Bool) ↦
        (r.1.2, graphicalStep (e 0) r.1.1 r.2)) :=
      (measurable_snd.comp measurable_fst).prodMk
        (hm_step_b.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hstep1 :
        ((μB.prod PB).prod μPi).map
            (fun r : (Bool × (ℕ → Bool)) × (V → Bool) ↦
              (r.1.2, graphicalStep (e 0) r.1.1 r.2)) =
          PB.prod μPi := by
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      let pre : Set ((Bool × (ℕ → Bool)) × (V → Bool)) :=
        (fun r : (Bool × (ℕ → Bool)) × (V → Bool) ↦
          (r.1.2, graphicalStep (e 0) r.1.1 r.2)) ⁻¹' (A ×ˢ B)
      have hpre : MeasurableSet pre := (hA.prod hB).preimage hm_step1
      rw [Measure.map_apply hm_step1 (hA.prod hB), ← lintegral_indicator_one hpre,
        lintegral_prod (pre.indicator 1) (measurable_const.indicator hpre).aemeasurable]
      let preB : Set (Bool × (V → Bool)) :=
        (fun p : Bool × (V → Bool) ↦ graphicalStep (e 0) p.1 p.2) ⁻¹' B
      have hpreB : MeasurableSet preB := hm_step_b hB
      have hinner (pB : Bool × (ℕ → Bool)) :
          (∫⁻ ζ, pre.indicator 1 (pB, ζ) ∂μPi) =
            A.indicator 1 pB.2 * ∫⁻ ζ, preB.indicator 1 (pB.1, ζ) ∂μPi := by
        by_cases hp : pB.2 ∈ A
        · simp only [Set.indicator_of_mem hp, Pi.one_apply, one_mul]
          refine lintegral_congr fun ζ ↦ ?_
          by_cases hζ : graphicalStep (e 0) pB.1 ζ ∈ B <;> simp [pre, preB, hp, hζ]
        · simp only [Set.indicator_of_notMem hp, zero_mul]
          refine (lintegral_congr fun ζ ↦ ?_).trans lintegral_zero
          simp [pre, hp]
      simp_rw [hinner]
      have hm_B : Measurable (fun u₀ : Bool ↦ ∫⁻ ζ, preB.indicator 1 (u₀, ζ) ∂μPi) :=
        Measurable.lintegral_prod_right' ((measurable_const (a := (1 : ℝ≥0∞))).indicator hpreB)
      have hm_pB : Measurable (fun pB : Bool × (ℕ → Bool) ↦
          A.indicator 1 pB.2 * ∫⁻ ζ, preB.indicator 1 (pB.1, ζ) ∂μPi) :=
        (((measurable_const (a := (1 : ℝ≥0∞))).indicator hA).comp measurable_snd).mul
          (hm_B.comp measurable_fst)
      rw [lintegral_prod _ hm_pB.aemeasurable]
      have hconst (u₀ : Bool) :
          (∫⁻ u', A.indicator (1 : (ℕ → Bool) → ℝ≥0∞) u' *
              (∫⁻ ζ, preB.indicator 1 (u₀, ζ) ∂μPi) ∂PB) =
            PB A * ∫⁻ ζ, preB.indicator 1 (u₀, ζ) ∂μPi := by
        have hA_ind : Measurable (A.indicator (1 : (ℕ → Bool) → ℝ≥0∞)) :=
          (show Measurable (1 : (ℕ → Bool) → ℝ≥0∞) from measurable_const).indicator hA
        rw [lintegral_mul_const _ hA_ind, lintegral_indicator_one hA]
      simp_rw [hconst, lintegral_const_mul _ hm_B]
      congr 1
      rw [← lintegral_prod (preB.indicator 1) (measurable_const.indicator hpreB).aemeasurable,
        lintegral_indicator_one hpreB, ← Measure.map_apply hm_step_b hB,
        map_graphicalStep_pi h0 h1 (e 0)]
    have hm_uncons : Measurable (fun u : ℕ → Bool ↦ (u 0, fun k ↦ u (k + 1))) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
    have hm_step0 : Measurable (fun q : (ℕ → Bool) × (V → Bool) ↦
        ((q.1 0, fun k ↦ q.1 (k + 1)), q.2)) :=
      (hm_uncons.comp measurable_fst).prodMk measurable_snd
    have hstep0 :
        (PB.prod μPi).map
            (fun q : (ℕ → Bool) × (V → Bool) ↦ ((q.1 0, fun k ↦ q.1 (k + 1)), q.2)) =
          (μB.prod PB).prod μPi := by
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      rw [Measure.map_apply hm_step0 (hA.prod hB)]
      have hpre :
          (fun q : (ℕ → Bool) × (V → Bool) ↦ ((q.1 0, fun k ↦ q.1 (k + 1)), q.2)) ⁻¹'
              (A ×ˢ B) =
            ((fun u : ℕ → Bool ↦ (u 0, fun k ↦ u (k + 1))) ⁻¹' A) ×ˢ B := rfl
      rw [hpre, Measure.prod_prod, ← Measure.map_apply hm_uncons hA]
      congr 1
      have hPB_cons : (μB.prod PB).map (fun p : Bool × (ℕ → Bool) ↦
          consSeq p.1 p.2) = PB := map_prod_consSeq_infinitePi μB
      nth_rw 1 [← hPB_cons]
      rw [Measure.map_map hm_uncons measurable_consSeq]
      have hid_fn :
          ((fun u : ℕ → Bool ↦ (u 0, fun k ↦ u (k + 1))) ∘
            fun p : Bool × (ℕ → Bool) ↦ consSeq p.1 p.2) = id := by
        ext ⟨u₀, u'⟩ <;> rfl
      rw [hid_fn, Measure.map_id]
    have hm_fold : Measurable (fun q' : (ℕ → Bool) × (V → Bool) ↦
        graphicalFold (fun k ↦ e (k + 1)) q'.1 n q'.2) :=
      measurable_uncurry_countable fun z ↦
        (measurable_graphicalFold_pair n z).comp
          ((measurable_const (a := fun k ↦ e (k + 1))).prodMk measurable_id)
    have hcomp :
        (fun q : (ℕ → Bool) × (V → Bool) ↦ graphicalFold e q.1 (n + 1) q.2) =
          (fun q' : (ℕ → Bool) × (V → Bool) ↦
              graphicalFold (fun k ↦ e (k + 1)) q'.1 n q'.2) ∘
            (fun r : (Bool × (ℕ → Bool)) × (V → Bool) ↦
              (r.1.2, graphicalStep (e 0) r.1.1 r.2)) ∘
            (fun q : (ℕ → Bool) × (V → Bool) ↦ ((q.1 0, fun k ↦ q.1 (k + 1)), q.2)) := rfl
    rw [hcomp, ← Measure.map_map hm_fold (hm_step1.comp hm_step0),
      ← Measure.map_map hm_step1 hm_step0, hstep0, hstep1, ih (fun k ↦ e (k + 1))]

/-- Independence of `X^\star(t)` and the clock/event processes `(T, E)`: for any measurable event
`A` of `(T, E)` and any `xStar : V → Bool`,
`P((T, E) ∈ A ∧ X^\star(t) = xStar) = P((T, E) ∈ A) * π(xStar)`. -/
theorem measure_clock_event_inter_graphicalXStar {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (t : ℝ≥0)
    {A : Set ((ℕ → ℝ≥0) × (ℕ → GraphEvent V))} (hA : MeasurableSet A) (xStar : V → Bool) :
    (graphMeasure G h0 h1)
        ({ω | ω.1.1 ∈ A} ∩ {ω | graphicalXStar t ω = xStar}) =
      ((Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (graphClockRate G : ℝ)).prod
          (Measure.infinitePi fun _ : ℕ ↦ (isProbDist_eventDist G).toPMF.toMeasure)) A *
        ENNReal.ofReal (bernoulliProdDist V ρ xStar) := by
  let μT := nnrealExpMeasure (graphClockRate G : ℝ)
  let PT := Measure.infinitePi fun _ : ℕ ↦ μT
  let μE := (isProbDist_eventDist G).toPMF.toMeasure
  let PE := Measure.infinitePi fun _ : ℕ ↦ μE
  let μB := (isProbDist_boolBitDist h0 h1).toPMF.toMeasure
  let PB := Measure.infinitePi fun _ : ℕ ↦ μB
  let μPi := (isProbDist_bernoulliProdDist (V := V) h0 h1).toPMF.toMeasure
  let _ : IsProbabilityMeasure μT := isProbabilityMeasure_nnrealExpMeasure (graphClockRate_pos G)
  let S : Set (GraphSpace V) := {ω | ω.1.1 ∈ A} ∩ {ω | graphicalXStar t ω = xStar}
  have hS : MeasurableSet S :=
    (hA.preimage (measurable_fst.comp measurable_fst)).inter
      ((measurable_graphicalXStar t) (measurableSet_singleton xStar))
  rw [← lintegral_indicator_one hS]
  change ∫⁻ ω, S.indicator 1 ω ∂(((PT.prod PE).prod PB).prod μPi) = _
  have hassoc :
      (∫⁻ ω, S.indicator 1 ω ∂(((PT.prod PE).prod PB).prod μPi)) =
        ∫⁻ te, ∫⁻ u, ∫⁻ ζ, S.indicator 1 ((te, u), ζ) ∂μPi ∂PB ∂(PT.prod PE) := by
    have hm_x : Measurable (fun x : ((ℕ → ℝ≥0) × (ℕ → GraphEvent V)) × (ℕ → Bool) ↦
        ∫⁻ ζ, S.indicator 1 (x, ζ) ∂μPi) :=
      Measurable.lintegral_prod_right' ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS)
    rw [lintegral_prod (S.indicator 1) (measurable_const.indicator hS).aemeasurable,
      lintegral_prod _ hm_x.aemeasurable]
  rw [hassoc]
  have hinner (te : (ℕ → ℝ≥0) × (ℕ → GraphEvent V)) :
      (∫⁻ u, ∫⁻ ζ, S.indicator 1 ((te, u), ζ) ∂μPi ∂PB) =
        A.indicator 1 te * ENNReal.ofReal (bernoulliProdDist V ρ xStar) := by
    by_cases hte : te ∈ A
    · rw [Set.indicator_of_mem hte, Pi.one_apply, one_mul]
      let n := renewalCountNat (fun k (w' : ℕ → ℝ≥0) ↦ w' k) t te.1
      have hm : Measurable (fun q : (ℕ → Bool) × (V → Bool) ↦
          graphicalFold te.2 q.1 n q.2) :=
        measurable_uncurry_countable fun z ↦
          (measurable_graphicalFold_pair n z).comp
            ((measurable_const (a := te.2)).prodMk measurable_id)
      let pre : Set ((ℕ → Bool) × (V → Bool)) :=
        (fun q : (ℕ → Bool) × (V → Bool) ↦ graphicalFold te.2 q.1 n q.2) ⁻¹' {xStar}
      have hpre : MeasurableSet pre := hm (measurableSet_singleton xStar)
      have hfold_eq :
          (∫⁻ u, ∫⁻ ζ, S.indicator 1 ((te, u), ζ) ∂μPi ∂PB) =
            ((PB.prod μPi).map (fun q : (ℕ → Bool) × (V → Bool) ↦
              graphicalFold te.2 q.1 n q.2)) {xStar} := by
        rw [Measure.map_apply hm (measurableSet_singleton xStar),
          ← lintegral_indicator_one hpre,
          lintegral_prod (pre.indicator 1) (measurable_const.indicator hpre).aemeasurable]
        refine lintegral_congr fun u ↦ lintegral_congr fun ζ ↦ ?_
        by_cases hq : graphicalFold te.2 u n ζ = xStar <;>
          simp [S, pre, graphicalXStar_def, graphicalCount_def, n, hte, hq]
      rw [hfold_eq, map_graphicalFold_pi h0 h1 n te.2,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton xStar),
        IsProbDist.toPMF_apply]
    · rw [Set.indicator_of_notMem hte, zero_mul]
      refine (lintegral_congr fun u ↦ (lintegral_congr fun ζ ↦ ?_).trans lintegral_zero).trans
        lintegral_zero
      simp [S, hte]
  have hA_ind : Measurable (A.indicator (1 : (ℕ → ℝ≥0) × (ℕ → GraphEvent V) → ℝ≥0∞)) :=
    (show Measurable (1 : (ℕ → ℝ≥0) × (ℕ → GraphEvent V) → ℝ≥0∞) from
      measurable_const).indicator hA
  simp_rw [hinner]
  rw [lintegral_mul_const _ hA_ind, lintegral_indicator_one hA]

/-- Marginal law of `X^\star(t)` equals `bernoulliProdDist V ρ`. -/
theorem prob_graphicalXStar_eq {V : Type*} [Fintype V] [DecidableEq V] (G : ReservoirNetwork V)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (t : ℝ≥0) (xStar : V → Bool) :
    (graphMeasure G h0 h1).real {ω | graphicalXStar t ω = xStar} =
      bernoulliProdDist V ρ xStar := by
  let _ : IsProbabilityMeasure (nnrealExpMeasure (graphClockRate G : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (graphClockRate_pos G)
  have h := measure_clock_event_inter_graphicalXStar G h0 h1 t MeasurableSet.univ xStar
  have huniv :
      {ω : GraphSpace V | ω.1.1 ∈ (Set.univ : Set ((ℕ → ℝ≥0) × (ℕ → GraphEvent V)))} ∩
          {ω | graphicalXStar t ω = xStar} =
        {ω | graphicalXStar t ω = xStar} := by ext ω; simp
  rw [huniv, measure_univ, one_mul] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal ((isProbDist_bernoulliProdDist h0 h1).nonneg xStar)]

/-- Marginal projection of `graphMeasure` onto the `(T, E)` coordinate. -/
theorem graphMeasure_preimage_clock_event {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {A : Set ((ℕ → ℝ≥0) × (ℕ → GraphEvent V))} :
    (graphMeasure G h0 h1) {ω | ω.1.1 ∈ A} =
      ((Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (graphClockRate G : ℝ)).prod
        (Measure.infinitePi fun _ : ℕ ↦ (isProbDist_eventDist G).toPMF.toMeasure)) A := by
  let _ : IsProbabilityMeasure (nnrealExpMeasure (graphClockRate G : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (graphClockRate_pos G)
  have hEq : {ω : GraphSpace V | ω.1.1 ∈ A} = (A ×ˢ Set.univ) ×ˢ Set.univ := by ext ω; simp
  rw [hEq, graphMeasure_def, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    mul_one, mul_one]

/-- Joint noise distribution `noiseLaw G ρ h0 h1 x t (y, z) = P(Y(t) = y, Z(t) = z)` of the
graphical construction starting from `x : V → Bool` at time `t : ℝ`. -/
def noiseLaw {V : Type*} [Fintype V] [DecidableEq V] (G : ReservoirNetwork V) (ρ : ℝ)
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : V → Bool) (t : ℝ)
    (p : (V → Bool) × (V → Bool)) : ℝ :=
  if ht : 0 ≤ t then
    (graphMeasure G h0 h1).real
      {ω | graphicalY x ⟨t, ht⟩ ω = p.1 ∧ graphicalZ ⟨t, ht⟩ ω = p.2}
  else if p = (x, fun _ ↦ true) then 1 else 0

/-- Evaluation of `noiseLaw` for `0 ≤ t`. -/
theorem noiseLaw_of_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : ReservoirNetwork V)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : V → Bool) {t : ℝ} (ht : 0 ≤ t)
    (p : (V → Bool) × (V → Bool)) :
    noiseLaw G ρ h0 h1 x t p =
      (graphMeasure G h0 h1).real
        {ω | graphicalY x ⟨t, ht⟩ ω = p.1 ∧ graphicalZ ⟨t, ht⟩ ω = p.2} := by
  simp [noiseLaw, ht]

/-- For `0 ≤ t`, `noiseLaw G ρ h0 h1 x t` is a probability distribution on
`(V → Bool) × (V → Bool)`. -/
theorem isProbDist_noiseLaw {V : Type*} [Fintype V] [DecidableEq V] (G : ReservoirNetwork V)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : V → Bool) {t : ℝ} (ht : 0 ≤ t) :
    IsProbDist (noiseLaw G ρ h0 h1 x t) := by
  let tNN : ℝ≥0 := ⟨t, ht⟩
  refine isProbDist_iff.mpr ⟨fun p ↦ by
    rw [noiseLaw_of_nonneg G ρ h0 h1 x ht]; exact measureReal_nonneg, ?_⟩
  simp_rw [noiseLaw_of_nonneg G ρ h0 h1 x ht]
  have hdisj : ∀ p ∈ (Finset.univ : Finset ((V → Bool) × (V → Bool))),
      ∀ q ∈ (Finset.univ : Finset ((V → Bool) × (V → Bool))), p ≠ q →
        Disjoint {ω : GraphSpace V | graphicalY x tNN ω = p.1 ∧ graphicalZ tNN ω = p.2}
          {ω : GraphSpace V | graphicalY x tNN ω = q.1 ∧ graphicalZ tNN ω = q.2} := by
    intro p _ q _ hpq; rw [Set.disjoint_left]; rintro ω ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    exact hpq (Prod.ext (hp1.symm.trans hq1) (hp2.symm.trans hq2))
  have hmeas (p : (V → Bool) × (V → Bool)) : MeasurableSet
      {ω : GraphSpace V | graphicalY x tNN ω = p.1 ∧ graphicalZ tNN ω = p.2} :=
    ((measurable_graphicalY x tNN) (measurableSet_singleton p.1)).inter
      ((measurable_graphicalZ tNN) (measurableSet_singleton p.2))
  have hunion :
      (⋃ p ∈ (Finset.univ : Finset ((V → Bool) × (V → Bool))),
        {ω : GraphSpace V | graphicalY x tNN ω = p.1 ∧ graphicalZ tNN ω = p.2}) =
      Set.univ := by
    ext ω; simp
  rw [← measureReal_biUnion_finset hdisj (fun p _ ↦ hmeas p), hunion, probReal_univ]

/-- Perturbative representation of the exclusion transition semigroup: for `0 ≤ ρ ≤ 1`, `0 ≤ t`,
and `x : V → Bool`, `exclTransition G ρ t x = perturbedDist ρ (noiseLaw G ρ h0 h1 x t)`. -/
theorem exclTransition_eq_perturbedDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (x : V → Bool) :
    exclTransition G ρ t x = perturbedDist ρ (noiseLaw G ρ h0 h1 x t) := by
  let tNN : ℝ≥0 := ⟨t, ht⟩
  let P := graphMeasure G h0 h1
  let A_set (p : (V → Bool) × (V → Bool)) : Set ((ℕ → ℝ≥0) × (ℕ → GraphEvent V)) :=
    {q | graphicalFold q.2 (fun _ ↦ false) (renewalCountNat (fun k w ↦ w k) tNN q.1) x = p.1 ∧
      graphicalFold q.2 (fun _ ↦ false) (renewalCountNat (fun k w ↦ w k) tNN q.1)
        (fun _ ↦ true) = p.2}
  ext y
  rw [← prob_graphicalX_eq_exclTransition G h0 h1 ht x y, perturbedDist_def]
  have hpart :
      {ω : GraphSpace V | graphicalX x tNN ω = y} =
        ⋃ xStar ∈ (Finset.univ : Finset (V → Bool)),
          ⋃ p ∈ (Finset.univ : Finset ((V → Bool) × (V → Bool))),
            if perturbMap xStar p.1 p.2 = y then
              {ω | ω.1.1 ∈ A_set p} ∩ {ω | graphicalXStar tNN ω = xStar}
            else ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    refine ⟨fun h ↦ ⟨graphicalXStar tNN ω, (graphicalY x tNN ω, graphicalZ tNN ω), ?_⟩,
      fun ⟨xStar, p, hp⟩ ↦ ?_⟩
    · have hpert : perturbMap (graphicalXStar tNN ω) (graphicalY x tNN ω) (graphicalZ tNN ω) = y :=
        (graphicalX_eq_perturbMap x tNN ω).symm.trans h
      simp only [hpert, ↓reduceIte]
      exact ⟨⟨rfl, rfl⟩, rfl⟩
    · by_cases heq : perturbMap xStar p.1 p.2 = y
      · simp only [heq, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq, A_set] at hp
        rw [graphicalX_eq_perturbMap, hp.2,
          show graphicalY x tNN ω = p.1 from hp.1.1,
          show graphicalZ tNN ω = p.2 from hp.1.2, heq]
      · simp [heq] at hp
  have hmeas_A (p : (V → Bool) × (V → Bool)) : MeasurableSet (A_set p) := by
    have hm1 : Measurable (fun q : (ℕ → ℝ≥0) × (ℕ → GraphEvent V) ↦
        graphicalFold q.2 (fun _ ↦ false) (renewalCountNat (fun k w ↦ w k) tNN q.1) x) :=
      (measurable_uncurry_countable fun n ↦ measurable_graphicalFold_false n x).comp
        (measurable_snd.prodMk
          ((measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) tNN).comp measurable_fst))
    have hm2 : Measurable (fun q : (ℕ → ℝ≥0) × (ℕ → GraphEvent V) ↦
        graphicalFold q.2 (fun _ ↦ false)
          (renewalCountNat (fun k w ↦ w k) tNN q.1) (fun _ ↦ true)) :=
      (measurable_uncurry_countable fun n ↦ measurable_graphicalFold_false n (fun _ ↦ true)).comp
        (measurable_snd.prodMk
          ((measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) tNN).comp measurable_fst))
    exact (hm1 (measurableSet_singleton p.1)).inter (hm2 (measurableSet_singleton p.2))
  let E (xStar : V → Bool) (p : (V → Bool) × (V → Bool)) : Set (GraphSpace V) :=
    if perturbMap xStar p.1 p.2 = y then
      {ω | ω.1.1 ∈ A_set p} ∩ {ω | graphicalXStar tNN ω = xStar}
    else ∅
  have hE_meas (xStar : V → Bool) (p : (V → Bool) × (V → Bool)) : MeasurableSet (E xStar p) := by
    dsimp only [E]; split_ifs
    · exact ((hmeas_A p).preimage (measurable_fst.comp measurable_fst)).inter
        ((measurable_graphicalXStar tNN) (measurableSet_singleton xStar))
    · exact MeasurableSet.empty
  have hE_real (xStar : V → Bool) (p : (V → Bool) × (V → Bool)) :
      P.real (E xStar p) = bernoulliProdDist V ρ xStar *
        (if perturbMap xStar p.1 p.2 = y then noiseLaw G ρ h0 h1 x t p else 0) := by
    dsimp only [E]; split_ifs with heq
    · rw [measureReal_def, measure_clock_event_inter_graphicalXStar G h0 h1 tNN (hmeas_A p) xStar,
        ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ((isProbDist_bernoulliProdDist h0 h1).nonneg xStar), mul_comm]
      congr 1
      rw [← graphMeasure_preimage_clock_event G h0 h1, ← measureReal_def,
        noiseLaw_of_nonneg G ρ h0 h1 x ht]
      rfl
    · simp
  rw [hpart]
  have houter_disj : ∀ x₁ ∈ (Finset.univ : Finset (V → Bool)),
      ∀ x₂ ∈ (Finset.univ : Finset (V → Bool)), x₁ ≠ x₂ →
        Disjoint (⋃ p ∈ (Finset.univ : Finset ((V → Bool) × (V → Bool))), E x₁ p)
          (⋃ p ∈ (Finset.univ : Finset ((V → Bool) × (V → Bool))), E x₂ p) := by
    intro x₁ _ x₂ _ hne; rw [Set.disjoint_left]; rintro ω h1' h2'
    simp only [Set.mem_iUnion] at h1' h2'
    obtain ⟨p₁, _, hp1⟩ := h1'; obtain ⟨p₂, _, hp2⟩ := h2'
    dsimp only [E] at hp1 hp2
    split_ifs at hp1 hp2
    · exact hne (hp1.2.symm.trans hp2.2)
    · exact Set.notMem_empty ω hp2
    · exact Set.notMem_empty ω hp1
    · exact Set.notMem_empty ω hp1
  have hinner_disj (xStar : V → Bool) :
      ∀ p₁ ∈ (Finset.univ : Finset ((V → Bool) × (V → Bool))),
        ∀ p₂ ∈ (Finset.univ : Finset ((V → Bool) × (V → Bool))), p₁ ≠ p₂ →
          Disjoint (E xStar p₁) (E xStar p₂) := by
    intro p₁ _ p₂ _ hp; rw [Set.disjoint_left]; rintro ω hp1 hp2
    dsimp only [E] at hp1 hp2
    split_ifs at hp1 hp2
    · exact hp (Prod.ext (hp1.1.1.symm.trans hp2.1.1) (hp1.1.2.symm.trans hp2.1.2))
    · exact Set.notMem_empty ω hp2
    · exact Set.notMem_empty ω hp1
    · exact Set.notMem_empty ω hp1
  change P.real (⋃ xStar ∈ (Finset.univ : Finset (V → Bool)),
      ⋃ p ∈ (Finset.univ : Finset ((V → Bool) × (V → Bool))), E xStar p) = _
  rw [measureReal_biUnion_finset houter_disj (fun xStar _ ↦
    MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ ↦ hE_meas xStar p)
    (fun _ _ ↦ measure_ne_top P _)]
  refine Finset.sum_congr rfl fun xStar _ ↦ ?_
  rw [measureReal_biUnion_finset (hinner_disj xStar) (fun p _ ↦ hE_meas xStar p)
    (fun _ _ ↦ measure_ne_top P _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ hE_real xStar p

/-- Canonicalized extremal noise distribution `extremalNoiseLaw G ρ h0 h1 t`, supported on
`p.1 = extremalState V ρ` with `Z`-marginal equal to
`zMarginal (noiseLaw G ρ h0 h1 (extremalState V ρ) t)`. -/
def extremalNoiseLaw {V : Type*} [Fintype V] [DecidableEq V] (G : ReservoirNetwork V) (ρ : ℝ)
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (t : ℝ) (p : (V → Bool) × (V → Bool)) : ℝ :=
  if p.1 = extremalState V ρ then zMarginal (noiseLaw G ρ h0 h1 (extremalState V ρ) t) p.2 else 0

/-- Definitional expansion of `extremalNoiseLaw`. -/
theorem extremalNoiseLaw_def {V : Type*} [Fintype V] [DecidableEq V] (G : ReservoirNetwork V)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (t : ℝ) (p : (V → Bool) × (V → Bool)) :
    extremalNoiseLaw G ρ h0 h1 t p =
      if p.1 = extremalState V ρ then
        zMarginal (noiseLaw G ρ h0 h1 (extremalState V ρ) t) p.2 else 0 := rfl

/-- `extremalNoiseLaw` vanishes whenever `p.1 ≠ extremalState V ρ`. -/
theorem extremalNoiseLaw_eq_zero_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (t : ℝ)
    {p : (V → Bool) × (V → Bool)} (hp : p.1 ≠ extremalState V ρ) :
    extremalNoiseLaw G ρ h0 h1 t p = 0 := by
  simp [extremalNoiseLaw_def, hp]

/-- The `Z`-marginal of `extremalNoiseLaw` coincides with that of `noiseLaw`. -/
@[simp, grind =]
theorem zMarginal_extremalNoiseLaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (t : ℝ) :
    zMarginal (extremalNoiseLaw G ρ h0 h1 t) =
      zMarginal (noiseLaw G ρ h0 h1 (extremalState V ρ) t) := by
  ext z; simp [zMarginal_apply, extremalNoiseLaw_def]

/-- The mean noise vector of `extremalNoiseLaw` coincides with that of `noiseLaw`. -/
@[simp, grind =]
theorem meanNoiseVec_extremalNoiseLaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (t : ℝ) :
    meanNoiseVec (extremalNoiseLaw G ρ h0 h1 t) =
      meanNoiseVec (noiseLaw G ρ h0 h1 (extremalState V ρ) t) := by
  ext i; rw [meanNoiseVec_eq_meanBoolVec_zMarginal, meanNoiseVec_eq_meanBoolVec_zMarginal,
    zMarginal_extremalNoiseLaw]

/-- For `0 ≤ t`, `extremalNoiseLaw G ρ h0 h1 t` is a probability distribution. -/
theorem isProbDist_extremalNoiseLaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    IsProbDist (extremalNoiseLaw G ρ h0 h1 t) := by
  have hz := isProbDist_zMarginal (isProbDist_noiseLaw G h0 h1 (extremalState V ρ) ht)
  refine isProbDist_iff.mpr ⟨fun p ↦ ?_, ?_⟩
  · rw [extremalNoiseLaw_def]; split_ifs <;> [exact hz.nonneg p.2; exact le_rfl]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner (z : V → Bool) :
        ∑ y : V → Bool, extremalNoiseLaw G ρ h0 h1 t (y, z) =
          zMarginal (noiseLaw G ρ h0 h1 (extremalState V ρ) t) z := by
      simp [extremalNoiseLaw_def]
    simp_rw [hinner, hz.sum_eq_one]

/-- Extremal perturbative representation:
`exclTransition G ρ t (extremalState V ρ) = perturbedDist ρ (extremalNoiseLaw G ρ h0 h1 t)`. -/
theorem exclTransition_extremal_eq_perturbedDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    exclTransition G ρ t (extremalState V ρ) =
      perturbedDist ρ (extremalNoiseLaw G ρ h0 h1 t) := by
  rw [exclTransition_eq_perturbedDist G h0 h1 ht (extremalState V ρ)]
  ext y
  rw [perturbedDist_def, perturbedDist_def]
  refine Finset.sum_congr rfl fun xStar _ ↦ congrArg (bernoulliProdDist V ρ xStar * ·) ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  nth_rw 2 [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hrhs :
      (∑ y' : V → Bool,
          if perturbMap xStar y' z = y then extremalNoiseLaw G ρ h0 h1 t (y', z) else 0) =
        ∑ y' : V → Bool,
          if perturbMap xStar (extremalState V ρ) z = y then
            noiseLaw G ρ h0 h1 (extremalState V ρ) t (y', z) else 0 := by
    have hite (y' : V → Bool) :
        (if perturbMap xStar y' z = y then extremalNoiseLaw G ρ h0 h1 t (y', z) else 0) =
          if y' = extremalState V ρ then
            (if perturbMap xStar (extremalState V ρ) z = y then
              zMarginal (noiseLaw G ρ h0 h1 (extremalState V ρ) t) z else 0) else 0 := by
      by_cases hy' : y' = extremalState V ρ
      · subst hy'; simp [extremalNoiseLaw_def]
      · simp [hy', extremalNoiseLaw_def]
    simp_rw [hite]
    rw [Finset.sum_ite_eq' Finset.univ (extremalState V ρ)]
    simp only [Finset.mem_univ, ↓reduceIte, zMarginal_apply]
    by_cases h : perturbMap xStar (extremalState V ρ) z = y <;> simp [h]
  rw [hrhs]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  by_cases hρ : ρ ≤ 1 / 2
  · have hext : extremalState V ρ = fun _ ↦ true := by
      ext i; simp only [extremalState_apply, decide_eq_true_eq]; exact hρ
    by_cases hyz : y' = z
    · subst hyz
      have hpert : perturbMap xStar y' y' = perturbMap xStar (extremalState V ρ) y' := by
        ext i; rw [hext]; simp only [perturbMap_apply]; cases y' i <;> rfl
      rw [hpert]
    · have hzero : noiseLaw G ρ h0 h1 (extremalState V ρ) t (y', z) = 0 := by
        rw [noiseLaw_of_nonneg G ρ h0 h1 (extremalState V ρ) ht]
        have hemp :
            {ω : GraphSpace V | graphicalY (extremalState V ρ) ⟨t, ht⟩ ω = y' ∧
              graphicalZ ⟨t, ht⟩ ω = z} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hy hz; apply hyz; rw [← hy, ← hz, hext]; rfl
        rw [hemp]; simp
      simp [hzero]
  · have hext : extremalState V ρ = fun _ ↦ false := by
      ext i; simp only [extremalState_apply, decide_eq_false_iff_not]; exact hρ
    by_cases hy0 : y' = fun _ ↦ false
    · subst hy0; rw [hext]
    · have hzero : noiseLaw G ρ h0 h1 (extremalState V ρ) t (y', z) = 0 := by
        rw [noiseLaw_of_nonneg G ρ h0 h1 (extremalState V ρ) ht]
        let tNN : ℝ≥0 := ⟨t, ht⟩
        have hemp :
            {ω : GraphSpace V | graphicalY (extremalState V ρ) tNN ω = y' ∧
              graphicalZ tNN ω = z} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hy _; apply hy0
          rw [← hy, hext]; exact graphicalY_const_false tNN ω
        rw [hemp]; simp
      simp [hzero]

/-- For any `x : V → Bool` and `t ≥ 0`, `zMarginal (noiseLaw G ρ h0 h1 x t)` equals
`exclTransition G 0 t (fun _ ↦ true)`. -/
theorem zMarginal_noiseLaw_eq_exclTransition_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : V → Bool)
    {t : ℝ} (ht : 0 ≤ t) :
    zMarginal (noiseLaw G ρ h0 h1 x t) = exclTransition G 0 t (fun _ ↦ true) := by
  let tNN : ℝ≥0 := ⟨t, ht⟩
  let μT := nnrealExpMeasure (graphClockRate G : ℝ)
  let PT := Measure.infinitePi fun _ : ℕ ↦ μT
  let μE := (isProbDist_eventDist G).toPMF.toMeasure
  let PE := Measure.infinitePi fun _ : ℕ ↦ μE
  let μB0 := (isProbDist_boolBitDist (le_refl 0) zero_le_one).toPMF.toMeasure
  let PB0 := Measure.infinitePi fun _ : ℕ ↦ μB0
  let μPi0 := (isProbDist_bernoulliProdDist (V := V) (le_refl 0) zero_le_one).toPMF.toMeasure
  let _ : IsProbabilityMeasure μT := isProbabilityMeasure_nnrealExpMeasure (graphClockRate_pos G)
  ext z
  rw [zMarginal_apply,
    ← prob_graphicalX_eq_exclTransition G (le_refl 0) zero_le_one ht (fun _ ↦ true) z]
  have h1_eq :
      {ω : GraphSpace V | graphicalZ tNN ω = z} =
        ⋃ y ∈ (Finset.univ : Finset (V → Bool)),
          {ω : GraphSpace V | graphicalY x tNN ω = y ∧ graphicalZ tNN ω = z} := by
    ext ω; simp
  have hdisj : ∀ y₁ ∈ (Finset.univ : Finset (V → Bool)),
      ∀ y₂ ∈ (Finset.univ : Finset (V → Bool)), y₁ ≠ y₂ →
        Disjoint {ω : GraphSpace V | graphicalY x tNN ω = y₁ ∧ graphicalZ tNN ω = z}
          {ω : GraphSpace V | graphicalY x tNN ω = y₂ ∧ graphicalZ tNN ω = z} := by
    intro y₁ _ y₂ _ hne; rw [Set.disjoint_left]; rintro ω ⟨h1', _⟩ ⟨h2', _⟩
    exact hne (h1'.symm.trans h2')
  have hmeas (y : V → Bool) : MeasurableSet
      {ω : GraphSpace V | graphicalY x tNN ω = y ∧ graphicalZ tNN ω = z} :=
    ((measurable_graphicalY x tNN) (measurableSet_singleton y)).inter
      ((measurable_graphicalZ tNN) (measurableSet_singleton z))
  simp_rw [noiseLaw_of_nonneg G ρ h0 h1 x ht]
  rw [← measureReal_biUnion_finset hdisj (fun y _ ↦ hmeas y), ← h1_eq]
  have hae_u : ∀ᵐ u : ℕ → Bool ∂PB0, u = fun _ ↦ false := by
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ k : ℕ, {u : ℕ → Bool | u k = true}) (fun u hu ↦ ?_) ?_
    · have hex : ∃ k : ℕ, u k = true := by
        by_contra hall; push Not at hall
        exact hu (funext fun k ↦ Bool.eq_false_iff.mpr (hall k))
      obtain ⟨k, hk⟩ := hex; exact Set.mem_iUnion.mpr ⟨k, hk⟩
    · refine measure_iUnion_null fun k ↦ ?_
      have hcyl : {u : ℕ → Bool | u k = true} =
          Set.pi ({k} : Finset ℕ) (fun _ ↦ {true}) := by ext u; simp
      rw [hcyl, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton true)]
      simp [μB0, boolBitDist_true]
  have hae_omega : ∀ᵐ ω : GraphSpace V ∂graphMeasure G (le_refl 0) zero_le_one,
      ω.1.2 = fun _ ↦ false := by
    have hnull : (graphMeasure G (le_refl 0) zero_le_one) {ω | ω.1.2 ≠ fun _ ↦ false} = 0 := by
      have hEq : {ω : GraphSpace V | ω.1.2 ≠ fun _ ↦ false} =
          (Set.univ ×ˢ {u : ℕ → Bool | u ≠ fun _ ↦ false}) ×ˢ Set.univ := by ext ω; simp
      rw [hEq]; change (((PT.prod PE).prod PB0).prod μPi0) _ = 0
      rw [Measure.prod_prod, Measure.prod_prod, ae_iff.mp hae_u, mul_zero, zero_mul]
    exact ae_iff.mpr hnull
  rw [measureReal_def, measureReal_def]; congr 1
  have hL : (graphMeasure G h0 h1) {ω | graphicalZ tNN ω = z} =
      (graphMeasure G (le_refl 0) zero_le_one) {ω | graphicalZ tNN ω = z} := by
    let AZ : Set ((ℕ → ℝ≥0) × (ℕ → GraphEvent V)) :=
      {q | graphicalFold q.2 (fun _ ↦ false) (renewalCountNat (fun k w ↦ w k) tNN q.1)
        (fun _ ↦ true) = z}
    have hset : {ω : GraphSpace V | graphicalZ tNN ω = z} = {ω | ω.1.1 ∈ AZ} := rfl
    rw [hset, graphMeasure_preimage_clock_event G h0 h1,
      graphMeasure_preimage_clock_event G (le_refl 0) zero_le_one]
  rw [hL]
  refine measure_congr ?_
  filter_upwards [hae_omega] with ω hω
  change (graphicalZ tNN ω = z) ↔ (graphicalX (fun _ ↦ true) tNN ω = z)
  simp only [graphicalZ_def, graphicalX_def, hω]

end GraphicalCoupling

end

end Papers.arxiv_2201_03463
