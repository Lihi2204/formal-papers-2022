module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.ParallelStep4

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Good Events, Step 3 Concentration, and Step 4 Bound for Interaction DNNs

Good initial-weight event predicate (`goodInteractionW0`), almost-sure initialization bounds, Step 3
good-event probability bounds, approximation-error supremum bounds, and Step 4
empirical/population excess-risk concentration for the interaction-model DNN under standard Lean
axioms for Kohler and Krzyżak (`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `goodInteractionW0`, `goodInteractionW0_def`, `measurableSet_goodInteractionW0`
* `ae_abs_hidden_le_interactionInitWeightLaw`, `ae_abs_input_le_interactionInitWeightLaw`
* `interaction_good_compl_prob_le_div_n`
* `interaction_approxSupErr_nonneg_and_ge`
* `continuous_interactionEstimator_fixedW0`, `interaction_step4_integral_le`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), `\label{se4sub2}` Steps 3–4
  (lines 1406–1684) and `\label{se4sub6}` (lines 2744–2785).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal

section InteractionStep4

/-- Almost-sure upper bound on hidden weights under `interactionInitWeightLaw`. -/
theorem ae_abs_hidden_le_interactionInitWeightLaw {K d dStar r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    ∀ᵐ w ∂interactionInitWeightLaw (K := K) (d := d) (dStar := dStar) (r := r) (L := L)
      c1 c2 tau n,
      ∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (l : Fin (L - 1)) (k : Fin K) (i : Fin r) (j : Fin (r + 1)),
        |interactionSlice I w (.hidden l k i j)| ≤ max (c1 * Real.log n ^ 2) 0 := by
  rw [eventually_all]; intro I
  have hae := ae_abs_hidden_le_initWeightLaw (K := K) (d := dStar) (r := r) (L := L) c1 c2 tau n
  rw [← map_interactionSlice_interactionInitWeightLaw (d := d) c1 c2 tau n I] at hae
  exact ae_of_ae_map
    (interactionSlice (K := K) (r := r) (L := L) I).continuous.measurable.aemeasurable hae

/-- Almost-sure upper bound on input weights under `interactionInitWeightLaw`. -/
theorem ae_abs_input_le_interactionInitWeightLaw {K d dStar r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ) :
    ∀ᵐ w ∂interactionInitWeightLaw (K := K) (d := d) (dStar := dStar) (r := r) (L := L)
      c1 c2 tau n,
      ∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (k : Fin K) (i : Fin r) (j : Fin (dStar + 1)),
        |interactionSlice I w (.input k i j)| ≤
          max (c2 * Real.log n ^ 2 * (n : ℝ) ^ tau) 0 := by
  rw [eventually_all]; intro I
  have hae := ae_abs_input_le_initWeightLaw (K := K) (d := dStar) (r := r) (L := L) c1 c2 tau n
  rw [← map_interactionSlice_interactionInitWeightLaw (d := d) c1 c2 tau n I] at hae
  exact ae_of_ae_map
    (interactionSlice (K := K) (r := r) (L := L) I).continuous.measurable.aemeasurable hae

/-- Good initial-weight event for the interaction DNN model: per subset `I`, existence of an
injective embedding `ι : Fin K_tilde ↪ Fin K_n` matching `interactionSlice I w_tgt` within
`1/4 log n`, vanishing outer weights, and `interactionInitWeightLaw` support magnitude bounds. -/
def goodInteractionW0 {K_n K_tilde d dStar r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ)
    (w_tgt : InteractionDNNWeights K_tilde d dStar r L) :
    Set (InteractionDNNWeights K_n d dStar r L) :=
  {w0 |
    (∀ I : {S : Finset (Fin d) // S.card = dStar},
      ∃ ι : Fin K_tilde ↪ Fin K_n, ∀ s : Fin K_tilde,
        (∀ (i : Fin r) (j : Fin (dStar + 1)),
          |subNetSlice (ι s) (interactionSlice I w0) (.input 0 i j) -
            interactionSlice I w_tgt (.input s i j)| ≤ (1 / 4 : ℝ) * Real.log n) ∧
        (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
          |subNetSlice (ι s) (interactionSlice I w0) (.hidden l 0 i j) -
            interactionSlice I w_tgt (.hidden l s i j)| ≤ (1 / 4 : ℝ) * Real.log n)) ∧
    (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K_n),
      interactionSlice I w0 (.outer k) = 0) ∧
    (∀ (I : {S : Finset (Fin d) // S.card = dStar})
      (l : Fin (L - 1)) (k : Fin K_n) (i : Fin r) (j : Fin (r + 1)),
      |interactionSlice I w0 (.hidden l k i j)| ≤ c1 * Real.log n ^ 2) ∧
    (∀ (I : {S : Finset (Fin d) // S.card = dStar})
      (k : Fin K_n) (i : Fin r) (j : Fin (dStar + 1)),
      |interactionSlice I w0 (.input k i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau)}

/-- Definitional expansion of `goodInteractionW0`. -/
theorem goodInteractionW0_def {K_n K_tilde d dStar r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ)
    (w_tgt : InteractionDNNWeights K_tilde d dStar r L) :
    goodInteractionW0 (K_n := K_n) c1 c2 tau n w_tgt =
      {w0 |
        (∀ I : {S : Finset (Fin d) // S.card = dStar},
          ∃ ι : Fin K_tilde ↪ Fin K_n, ∀ s : Fin K_tilde,
            (∀ (i : Fin r) (j : Fin (dStar + 1)),
              |subNetSlice (ι s) (interactionSlice I w0) (.input 0 i j) -
                interactionSlice I w_tgt (.input s i j)| ≤ (1 / 4 : ℝ) * Real.log n) ∧
            (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
              |subNetSlice (ι s) (interactionSlice I w0) (.hidden l 0 i j) -
                interactionSlice I w_tgt (.hidden l s i j)| ≤ (1 / 4 : ℝ) * Real.log n)) ∧
        (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K_n),
          interactionSlice I w0 (.outer k) = 0) ∧
        (∀ (I : {S : Finset (Fin d) // S.card = dStar})
          (l : Fin (L - 1)) (k : Fin K_n) (i : Fin r) (j : Fin (r + 1)),
          |interactionSlice I w0 (.hidden l k i j)| ≤ c1 * Real.log n ^ 2) ∧
        (∀ (I : {S : Finset (Fin d) // S.card = dStar})
          (k : Fin K_n) (i : Fin r) (j : Fin (dStar + 1)),
          |interactionSlice I w0 (.input k i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau)} := rfl

/-- Measurability of `goodInteractionW0 c1 c2 tau n w_tgt`. -/
theorem measurableSet_goodInteractionW0 {K_n K_tilde d dStar r L : ℕ} (c1 c2 tau : ℝ) (n : ℕ)
    (w_tgt : InteractionDNNWeights K_tilde d dStar r L) :
    MeasurableSet (goodInteractionW0 (K_n := K_n) c1 c2 tau n w_tgt) := by
  let S1 : Set (InteractionDNNWeights K_n d dStar r L) :=
    ⋂ I : {S : Finset (Fin d) // S.card = dStar},
      ⋃ ι : Fin K_tilde ↪ Fin K_n, ⋂ s : Fin K_tilde,
        (⋂ (i : Fin r) (j : Fin (dStar + 1)),
          {w0 | |subNetSlice (ι s) (interactionSlice I w0) (.input 0 i j) -
            interactionSlice I w_tgt (.input s i j)| ≤ (1 / 4 : ℝ) * Real.log n}) ∩
        (⋂ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
          {w0 | |subNetSlice (ι s) (interactionSlice I w0) (.hidden l 0 i j) -
            interactionSlice I w_tgt (.hidden l s i j)| ≤ (1 / 4 : ℝ) * Real.log n})
  let S2 : Set (InteractionDNNWeights K_n d dStar r L) :=
    ⋂ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K_n),
      {w0 | interactionSlice I w0 (.outer k) = 0}
  let S3 : Set (InteractionDNNWeights K_n d dStar r L) :=
    ⋂ (I : {S : Finset (Fin d) // S.card = dStar}) (l : Fin (L - 1))
      (k : Fin K_n) (i : Fin r) (j : Fin (r + 1)),
      {w0 | |interactionSlice I w0 (.hidden l k i j)| ≤ c1 * Real.log n ^ 2}
  let S4 : Set (InteractionDNNWeights K_n d dStar r L) :=
    ⋂ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K_n)
      (i : Fin r) (j : Fin (dStar + 1)),
      {w0 | |interactionSlice I w0 (.input k i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau}
  have heq : goodInteractionW0 (K_n := K_n) c1 c2 tau n w_tgt = S1 ∩ S2 ∩ S3 ∩ S4 := by
    ext w0
    simp only [goodInteractionW0, mem_ofPred_eq, mem_inter_iff, S1, S2, S3, S4,
      mem_iUnion, mem_iInter]
    tauto
  rw [heq]
  refine ((MeasurableSet.inter ?_ ?_).inter ?_).inter ?_
  · refine MeasurableSet.iInter fun I ↦ MeasurableSet.iUnion fun ι : Fin K_tilde ↪ Fin K_n ↦
      MeasurableSet.iInter fun s ↦ MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        isClosed_le (continuous_abs.comp (((EuclideanSpace.proj (𝕜 := ℝ)
          (.input 0 i j : ParallelDNNIdx 1 dStar r L)).comp
          ((subNetSlice (ι s)).comp (interactionSlice I))).continuous.sub
          continuous_const)) continuous_const |>.measurableSet
    · exact MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun i ↦
        MeasurableSet.iInter fun j ↦
          isClosed_le (continuous_abs.comp (((EuclideanSpace.proj (𝕜 := ℝ)
            (.hidden l 0 i j : ParallelDNNIdx 1 dStar r L)).comp
            ((subNetSlice (ι s)).comp (interactionSlice I))).continuous.sub
            continuous_const)) continuous_const |>.measurableSet
  · exact MeasurableSet.iInter fun I ↦ MeasurableSet.iInter fun k ↦
      isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (ParallelDNNIdx.outer k)).comp
        (interactionSlice I)).continuous continuous_const |>.measurableSet
  · exact MeasurableSet.iInter fun I ↦ MeasurableSet.iInter fun l ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        isClosed_le (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ)
          (ParallelDNNIdx.hidden l k i j)).comp (interactionSlice I)).continuous) continuous_const
          |>.measurableSet
  · exact MeasurableSet.iInter fun I ↦ MeasurableSet.iInter fun k ↦
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        isClosed_le (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ)
          (ParallelDNNIdx.input k i j)).comp (interactionSlice I)).continuous) continuous_const
          |>.measurableSet

/-- Step 3 failure probability bound `≤ 3 / n` for `(goodInteractionW0 ×ˢ goodSampleZ)ᶜ`. -/
theorem interaction_good_compl_prob_le_div_n (d dStar r L : ℕ)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {c1 c2 c4 c5 tau kappa : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) (hc4 : 0 < c4) (hc5 : 0 < c5)
    (hc45 : 1 ≤ c4 * c5) (htau : 0 < tau)
    (hexp : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P)
    {K_n K_tilde : ℕ → ℕ}
    (hK_cap : Tendsto (fun n : ℕ ↦ (K_n n : ℝ) / (n : ℝ) ^ kappa) atTop (𝓝 0))
    (hK_ovp : Tendsto (fun n : ℕ ↦ (K_n n : ℝ) /
      ((K_tilde n : ℝ) * (n : ℝ) ^ ((r : ℝ) * ((dStar : ℝ) + 1) * tau + 1))) atTop atTop)
    {w : ∀ n : ℕ, InteractionDNNWeights (K_tilde n) d dStar r L}
    (hw_hid : ∀ n, 1 ≤ n → ∀ I l s i j,
      |interactionSlice I (w n) (.hidden l s i j)| ≤ c1 * Real.log n ^ 2)
    (hw_in : ∀ n, 1 ≤ n → ∀ I s i j,
      |interactionSlice I (w n) (.input s i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau) :
    ∀ᶠ n : ℕ in atTop,
      let μW := interactionInitWeightLaw (K := K_n n) (d := d) (dStar := dStar) (r := r)
        (L := L) c1 c2 tau n
      let μn := Measure.pi fun _ : Fin n ↦ P
      let β := c4 * Real.log n
      (μW.prod μn).real (goodInteractionW0 c1 c2 tau n (w n) ×ˢ goodSampleZ P β n)ᶜ ≤
        3 / (n : ℝ) := by
  let v : ∀ n : ℕ, {S : Finset (Fin d) // S.card = dStar} → Fin (K_tilde n) →
      ParallelDNNWeights 1 dStar r L :=
    fun n I s ↦ subNetSlice s (interactionSlice I (w n))
  have hv_in : ∀ n, 1 ≤ n → ∀ I s i j,
      |v n I s (.input 0 i j)| ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau :=
    fun n hn I s i j ↦ hw_in n hn I s i j
  have hv_hid : ∀ n, 1 ≤ n → ∀ I l s i j,
      |v n I s (.hidden l 0 i j)| ≤ c1 * Real.log n ^ 2 :=
    fun n hn I l s i j ↦ hw_hid n hn I l s i j
  have hstep3 := step3_interaction_bad_event_prob_le_div_n d dStar r L P hc1 hc2 hc4 hc5 hc45
    htau hexp hK_cap hK_ovp hv_in hv_hid
  filter_upwards [hstep3, eventually_ge_atTop 2] with n hn_bad hn2
  intro μW μn β
  have hn1 : 1 ≤ n := by omega
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
  have hR_hid_nn : 0 ≤ c1 * Real.log n ^ 2 := by positivity
  have hR_in_nn : 0 ≤ c2 * Real.log n ^ 2 * (n : ℝ) ^ tau := by positivity
  let Bad : Set (InteractionDNNWeights (K_n n) d dStar r L ×
      (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) :=
    {p | ¬ (∀ I : {S : Finset (Fin d) // S.card = dStar},
      ∃ ι : Fin (K_tilde n) ↪ Fin (K_n n), ∀ s : Fin (K_tilde n),
        (∀ (i : Fin r) (j : Fin (dStar + 1)),
          |subNetSlice (ι s) (interactionSlice I p.1) (.input 0 i j) -
            v n I s (.input 0 i j)| ≤ (1 / 4 : ℝ) * Real.log n) ∧
        (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
          |subNetSlice (ι s) (interactionSlice I p.1) (.hidden l 0 i j) -
            v n I s (.hidden l 0 i j)| ≤ (1 / 4 : ℝ) * Real.log n)) ∨
      β < (n : ℝ)⁻¹ * ∑ i : Fin n, (p.2 i).2 ^ 2 ∨
      (∃ i : Fin n, β < |(p.2 i).2|)}
  let W_null : Set (InteractionDNNWeights (K_n n) d dStar r L) :=
    {w0 | ¬ ((∀ I (k : Fin (K_n n)), interactionSlice I w0 (.outer k) = 0) ∧
      (∀ I l k i j, |interactionSlice I w0 (.hidden l k i j)| ≤ c1 * Real.log n ^ 2) ∧
      (∀ I k i j, |interactionSlice I w0 (.input k i j)| ≤
        c2 * Real.log n ^ 2 * (n : ℝ) ^ tau))}
  let Z_null : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z | ¬ (∀ i : Fin n,
      (z i).1 ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support)}
  have hW_null : μW W_null = 0 := by
    rw [← ae_iff]
    filter_upwards [ae_outer_eq_zero_interactionInitWeightLaw (K := K_n n) (d := d)
        (dStar := dStar) (r := r) (L := L) c1 c2 tau n,
      ae_abs_hidden_le_interactionInitWeightLaw (K := K_n n) (d := d) (dStar := dStar)
        (r := r) (L := L) c1 c2 tau n,
      ae_abs_input_le_interactionInitWeightLaw (K := K_n n) (d := d) (dStar := dStar)
        (r := r) (L := L) c1 c2 tau n]
      with w0 hw_out hw_hid hw_in
    refine ⟨hw_out, fun I l k i j ↦ ?_, fun I k i j ↦ ?_⟩
    · simpa [max_eq_left hR_hid_nn] using hw_hid I l k i j
    · simpa [max_eq_left hR_in_nn] using hw_in I k i j
  have hZ_null : μn Z_null = 0 := by
    rw [← ae_iff]
    exact ae_fst_mem_support_pi P
  have hsub_ae : (goodInteractionW0 c1 c2 tau n (w n) ×ˢ goodSampleZ P β n)ᶜ ⊆
      Bad ∪ (W_null ×ˢ Set.univ) ∪ (Set.univ ×ˢ Z_null) := by
    intro ⟨w0, z⟩ hp
    by_cases hw_n : w0 ∈ W_null
    · exact Or.inl (Or.inr ⟨hw_n, trivial⟩)
    · by_cases hz_n : z ∈ Z_null
      · exact Or.inr ⟨trivial, hz_n⟩
      · refine Or.inl (Or.inl ?_)
        simp only [W_null, mem_ofPred_eq, not_not] at hw_n
        simp only [Z_null, mem_ofPred_eq, not_not] at hz_n
        by_contra hnb
        have hnb1 : ∀ I : {S : Finset (Fin d) // S.card = dStar},
            ∃ ι : Fin (K_tilde n) ↪ Fin (K_n n), ∀ s : Fin (K_tilde n),
              (∀ (i : Fin r) (j : Fin (dStar + 1)),
                |subNetSlice (ι s) (interactionSlice I w0) (.input 0 i j) -
                  v n I s (.input 0 i j)| ≤ (1 / 4 : ℝ) * Real.log n) ∧
              (∀ (l : Fin (L - 1)) (i : Fin r) (j : Fin (r + 1)),
                |subNetSlice (ι s) (interactionSlice I w0) (.hidden l 0 i j) -
                  v n I s (.hidden l 0 i j)| ≤ (1 / 4 : ℝ) * Real.log n) :=
          Classical.not_not.mp fun h ↦ hnb (Or.inl h)
        have hnb2 : (n : ℝ)⁻¹ * ∑ i : Fin n, (z i).2 ^ 2 ≤ β :=
          not_lt.mp fun h ↦ hnb (Or.inr (Or.inl h))
        have hnb3 : ∀ i : Fin n, |(z i).2| ≤ β :=
          fun i ↦ not_lt.mp fun h ↦ hnb (Or.inr (Or.inr ⟨i, h⟩))
        have h_in_eq : ∀ I s i j,
            v n I s (.input 0 i j) = interactionSlice I (w n) (.input s i j) :=
          fun _ _ _ _ ↦ rfl
        have h_hid_eq : ∀ I l s i j,
            v n I s (.hidden l 0 i j) = interactionSlice I (w n) (.hidden l s i j) :=
          fun _ _ _ _ _ ↦ rfl
        simp only [h_in_eq, h_hid_eq] at hnb1
        exact hp ⟨⟨hnb1, hw_n.1, hw_n.2.1, hw_n.2.2⟩, ⟨hnb2, hnb3, hz_n⟩⟩
  have hWN_real : (μW.prod μn).real (W_null ×ˢ Set.univ) = 0 := by
    rw [Measure.real_def, Measure.prod_prod, hW_null, zero_mul, ENNReal.toReal_zero]
  have hZN_real : (μW.prod μn).real (Set.univ ×ˢ Z_null) = 0 := by
    rw [Measure.real_def, Measure.prod_prod, hZ_null, mul_zero, ENNReal.toReal_zero]
  calc (μW.prod μn).real (goodInteractionW0 c1 c2 tau n (w n) ×ˢ goodSampleZ P β n)ᶜ
      ≤ (μW.prod μn).real (Bad ∪ (W_null ×ˢ Set.univ) ∪ (Set.univ ×ˢ Z_null)) :=
        measureReal_mono hsub_ae
    _ ≤ (μW.prod μn).real (Bad ∪ (W_null ×ˢ Set.univ)) +
          (μW.prod μn).real (Set.univ ×ˢ Z_null) := measureReal_union_le _ _
    _ ≤ ((μW.prod μn).real Bad + (μW.prod μn).real (W_null ×ˢ Set.univ)) +
          (μW.prod μn).real (Set.univ ×ˢ Z_null) :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ = (μW.prod μn).real Bad := by rw [hWN_real, hZN_real, add_zero, add_zero]
    _ ≤ 3 / (n : ℝ) := hn_bad

/-- Nonnegativity and boundedness of the perturbed `L₂` approximation error supremum for an
interaction DNN target weight vector `w`. -/
theorem interaction_approxSupErr_nonneg_and_ge {d dStar r L K_tilde : ℕ} (n : ℕ) (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∃ M_m : ℝ, ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support,
      |m x| ≤ M_m)
    (w : InteractionDNNWeights K_tilde d dStar r L) :
    let S : Set ℝ := {val : ℝ | ∃ wBar : InteractionDNNWeights K_tilde d dStar r L,
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (k : Fin K_tilde) (i : Fin r) (j : Fin (dStar + 1)),
        |interactionSlice I wBar (.input k i j) -
          interactionSlice I w (.input k i j)| ≤ Real.log n) ∧
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (l : Fin (L - 1)) (k : Fin K_tilde) (i : Fin r) (j : Fin (r + 1)),
        |interactionSlice I wBar (.hidden l k i j) -
          interactionSlice I w (.hidden l k i j)| ≤ Real.log n) ∧
      val = ∫ x : EuclideanSpace ℝ (Fin d),
        ((∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin K_tilde,
          interactionSlice I w (.outer k) *
            parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)) -
          m x) ^ 2 ∂(P.map Prod.fst)}
    0 ≤ sSup S ∧
      ∀ wBar : InteractionDNNWeights K_tilde d dStar r L,
        (∀ (I : {S : Finset (Fin d) // S.card = dStar})
          (k : Fin K_tilde) (i : Fin r) (j : Fin (dStar + 1)),
          |interactionSlice I wBar (.input k i j) -
            interactionSlice I w (.input k i j)| ≤ Real.log n) →
        (∀ (I : {S : Finset (Fin d) // S.card = dStar})
          (l : Fin (L - 1)) (k : Fin K_tilde) (i : Fin r) (j : Fin (r + 1)),
          |interactionSlice I wBar (.hidden l k i j) -
            interactionSlice I w (.hidden l k i j)| ≤ Real.log n) →
        ∫ x : EuclideanSpace ℝ (Fin d),
          ((∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin K_tilde,
            interactionSlice I w (.outer k) *
              parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)) -
            m x) ^ 2 ∂(P.map Prod.fst) ≤ sSup S := by
  intro S
  obtain ⟨M_m, hM_m⟩ := hm_bdd
  let P_X := P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
  have hP_X : IsProbabilityMeasure P_X :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hS_ne : S.Nonempty :=
    ⟨_, ⟨w, fun _ _ _ _ ↦ by simp [hlog_nn], fun _ _ _ _ _ ↦ by simp [hlog_nn], rfl⟩⟩
  let U : ℝ := (∑ I : {S : Finset (Fin d) // S.card = dStar},
    ∑ k : Fin K_tilde, |interactionSlice I w (.outer k)| + max M_m 0) ^ 2
  have hS_bdd : BddAbove S := by
    refine ⟨U, ?_⟩
    rintro _ ⟨wBar, _, _, rfl⟩
    let net : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      ∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin K_tilde,
        interactionSlice I w (.outer k) *
          parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)
    have hnet_cont : Continuous net :=
      continuous_finsetSum Finset.univ fun I _ ↦
        continuous_finsetSum Finset.univ fun k _ ↦
          continuous_const.mul ((contDiff_parallelSubNet_x contDiff_sigmoid_top
            (interactionSlice I wBar) k).continuous.comp (coordSubspaceProjCLM I).continuous)
    have hpt_bd : ∀ x ∈ P_X.support, (net x - m x) ^ 2 ≤ U := fun x hx ↦ by
      have hnet_bd : |net x| ≤ ∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin K_tilde, |interactionSlice I w (.outer k)| := by
        calc |∑ I, ∑ k, interactionSlice I w (.outer k) *
              parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)|
            ≤ ∑ I, |∑ k, interactionSlice I w (.outer k) *
                parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ I, ∑ k, |interactionSlice I w (.outer k) *
                parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)| :=
              Finset.sum_le_sum fun I _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ I, ∑ k, |interactionSlice I w (.outer k)| := by
              refine Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (abs_parallelSubNet_sigmoid_le_one (interactionSlice I wBar) k
                  (coordSubspaceProj I x))
      have hdiff : |net x - m x| ≤
          ∑ I : {S : Finset (Fin d) // S.card = dStar},
            ∑ k : Fin K_tilde, |interactionSlice I w (.outer k)| + max M_m 0 :=
        (abs_sub _ _).trans (add_le_add hnet_bd ((hM_m x hx).trans (le_max_left _ _)))
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdiff
    have hint : Integrable (fun x ↦ (net x - m x) ^ 2) P_X := by
      refine Integrable.of_bound
        ((hnet_cont.measurable.sub hm_meas).pow_const 2).aestronglyMeasurable U ?_
      filter_upwards [Measure.support_mem_ae (μ := P_X)] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt_bd x hx
    refine (integral_mono_ae hint (integrable_const U) ?_).trans_eq ?_
    · filter_upwards [Measure.support_mem_ae (μ := P_X)] with x hx
      exact hpt_bd x hx
    · rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hnonneg : 0 ≤ sSup S := by
    obtain ⟨v, hv⟩ := hS_ne
    have hv' := hv
    obtain ⟨_, _, _, rfl⟩ := hv'
    exact le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (le_csSup hS_bdd hv)
  refine ⟨hnonneg, fun wBar h1 h2 ↦ le_csSup hS_bdd ⟨wBar, h1, h2, rfl⟩⟩

/-- Joint continuity in sample and evaluation point for `interactionEstimator` at fixed `w0`. -/
theorem continuous_interactionEstimator_fixedW0 {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {K d dStar r L n : ℕ} (c3 c4 : ℝ) (t : ℕ) (lam : ℝ)
    (w0 : InteractionDNNWeights K d dStar r L) :
    Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      interactionEstimator σ c3 c4 t lam (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) w0 p.2) := by
  let φ : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) →
      ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × InteractionDNNWeights K d dStar r L) ×
        EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ((p.1, w0), p.2)
  have hφ : Continuous φ := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hc := (continuous_interactionEstimator_uncurry hσ c3 c4 t lam).comp hφ
  exact hc

/-- Step 4 `μn`-expectation bound for fixed good initial weights `w0` in the interaction DNN model
(`\label{se4sub2}`, lines 1551–1684; Section 4.6, lines 2744–2785). -/
theorem interaction_step4_integral_le {d dStar r L K_n n : ℕ} (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {c1 c2 c3 c4 tau kappa α_X u₀ M_cov : ℝ} (hc4 : 0 < c4)
    (hα : 1 ≤ α_X) (hsupp : ∀ᵐ z ∂P, ∀ j : Fin d, |z.1 j| ≤ α_X)
    (hsupp_box : ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support,
      ∀ j : Fin d, |x j| ≤ α_X)
    (hlog_ge1 : 1 ≤ c4 * Real.log n)
    (hu₀ : 0 < u₀) (hM_cov : 0 ≤ M_cov)
    (hKn_le : (K_n : ℝ) ≤ (n : ℝ) ^ kappa)
    (hBn_ge1 : 1 ≤ (c1 + 1) * Real.log n ^ 2)
    {L_n : ℝ} {t_n : ℕ}
    (hcov_fin : ∀ x_pts : Fin (2 * n) → EuclideanSpace ℝ (Fin d),
      (∀ (i : Fin (2 * n)) (j : Fin d), |x_pts i j| ≤ α_X) →
      empLpCoveringNumber 1 (u₀ / 80)
        ((fun f y ↦ f y / (c4 * Real.log n)) ''
          (truncBetaFun (c4 * Real.log n) '' interactionDNNClass Real.sigmoid K_n d dStar r L
            ((c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)
            ((c1 + 1) * Real.log n ^ 2)
            (max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa)))) x_pts ≠ ⊤)
    (hcov_le : ∀ x_pts : Fin (2 * n) → EuclideanSpace ℝ (Fin d),
      (∀ (i : Fin (2 * n)) (j : Fin d), |x_pts i j| ≤ α_X) →
      ((empLpCoveringNumber 1 (u₀ / 80)
        ((fun f y ↦ f y / (c4 * Real.log n)) ''
          (truncBetaFun (c4 * Real.log n) '' interactionDNNClass Real.sigmoid K_n d dStar r L
            ((c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)
            ((c1 + 1) * Real.log n ^ 2)
            (max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa)))) x_pts).toNat : ℝ) ≤ M_cov)
    {w0 : InteractionDNNWeights K_n d dStar r L}
    (htraj : ∀ (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ),
      (∀ i j, |X i j| ≤ α_X) → (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i) ^ 2 ≤ c4 * Real.log n →
      let w_end := gdIter (interactionRegEmpRisk Real.sigmoid c3 X Y) (1 / L_n) w0 t_n
      (∀ (I : {S : Finset (Fin d) // S.card = dStar}) (j : Fin K_n),
        |interactionSlice I w_end (.outer j)| ≤ (c1 + 1) * Real.log n ^ 2) ∧
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (l : Fin (L - 1)) (j : Fin K_n) (i : Fin r) (t : Fin (r + 1)),
        |interactionSlice I w_end (.hidden l j i t)| ≤ (c1 + 1) * Real.log n ^ 2) ∧
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (j : Fin K_n) (i : Fin r) (t : Fin (dStar + 1)),
        |interactionSlice I w_end (.input j i t)| ≤
          (c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)) :
    let β := c4 * Real.log n
    let μn := Measure.pi fun _ : Fin n ↦ P
    let gmap : EuclideanSpace ℝ (Fin d) × ℝ → XBox d α_X × ℝ :=
      fun z ↦ (toXBox (zero_le_one.trans hα) z.1, truncBeta β z.2 / β)
    let P_div := P.map gmap
    let m_div : XBox d α_X → ℝ := fun u ↦ truncRegFn P β u.1 / β
    ∫ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      (goodSampleZ P β n).indicator (fun z ↦
        β ^ 2 * max 0 (offsetPopExcessRisk P_div m_div
          (fun u ↦ interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
            (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0 u.1 / β) -
          2 * offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
            (fun u ↦ interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
              (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0 u.1 / β))) z ∂μn ≤
      β ^ 2 * (u₀ + (14 * 5136 / (n : ℝ)) * M_cov * Real.exp (-(n : ℝ) * u₀ / 5136)) := by
  intro β μn gmap P_div m_div
  have hα0 : 0 ≤ α_X := zero_le_one.trans hα
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hlog_ge1
  let A_n : ℝ := (c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau
  let B_n : ℝ := (c1 + 1) * Real.log n ^ 2
  let C_n : ℝ := max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa)
  let S_w : Set (InteractionDNNWeights K_n d dStar r L) :=
    {w | (∀ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ j : Fin K_n, |interactionSlice I w (.outer j)| ≤ C_n) ∧
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (l : Fin (L - 1)) (k' : Fin K_n) (i : Fin r) (j : Fin r),
        |interactionSlice I w (.hidden l k' i j.succ)| ≤ B_n) ∧
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (k' : Fin K_n) (i : Fin r) (j : Fin dStar),
        |interactionSlice I w (.input k' i j.succ)| ≤ A_n)}
  have hclass_eq : interactionDNNClass Real.sigmoid K_n d dStar r L A_n B_n C_n =
      interactionDNN Real.sigmoid '' S_w := by
    ext f
    rw [mem_interactionDNNClass_iff]
    simp only [mem_image, S_w, mem_ofPred_eq]
    constructor
    · rintro ⟨w, rfl, h1, h2, h3⟩; exact ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨w, rfl, h1, h2, h3⟩
  let ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
    truncBetaFun β '' interactionDNNClass Real.sigmoid K_n d dStar r L A_n B_n C_n
  have hℱ_meas : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨_, ⟨w, rfl, _⟩, rfl⟩
    exact (continuous_truncBeta β).measurable.comp
      (contDiff_interactionDNN_x contDiff_sigmoid_top w).continuous.measurable
  have hℱ_bdd : ∀ f ∈ ℱ, ∀ x : XBox d α_X, |f x.1| ≤ β := by
    rintro _ ⟨f, _, rfl⟩ x; exact abs_truncBetaFun_le hβ_pos.le f x.1
  have hℱ_dense : HasCountablePointwiseDense ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) := by
    have himg : ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) =
        (fun h (x : XBox d α_X) ↦ h x.1) ''
          ((fun f y ↦ f y / β) ''
            (truncBetaFun β '' (interactionDNN Real.sigmoid '' S_w))) := by
      ext h
      simp only [ℱ, hclass_eq, mem_image]
      constructor
      · rintro ⟨f, ⟨g, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
        exact ⟨fun y ↦ truncBetaFun β (interactionDNN Real.sigmoid w) y / β,
          ⟨truncBetaFun β (interactionDNN Real.sigmoid w), ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨g, ⟨f, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨truncBetaFun β (interactionDNN Real.sigmoid w), ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    rw [himg]
    exact hasCountablePointwiseDense_pullback_val
      (hasCountablePointwiseDense_div_beta_truncBetaFun_interactionDNN continuous_sigmoid β S_w)
  have hcov_fin_box : ∀ w_pts : Fin (2 * n) → XBox d α_X,
      empLpCoveringNumber 1 (u₀ / 80)
        ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) w_pts ≠ ⊤ := by
    intro w_pts
    have himg : ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) =
        (fun h (x : XBox d α_X) ↦ h x.1) '' ((fun f y ↦ f y / β) '' ℱ) := by
      ext h; simp only [mem_image]; constructor
      · rintro ⟨f, hf, rfl⟩; exact ⟨fun y ↦ f y / β, ⟨f, hf, rfl⟩, rfl⟩
      · rintro ⟨g, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
    rw [himg]
    exact ne_of_lt ((empLpCoveringNumber_pullback_val_le _ w_pts).trans_lt
      (lt_top_iff_ne_top.mpr (hcov_fin (fun i ↦ (w_pts i).1) fun i j ↦ (w_pts i).2 j)))
  have hcov_le_box : ∀ w_pts : Fin (2 * n) → XBox d α_X,
      ((empLpCoveringNumber 1 (u₀ / 80)
        ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) w_pts).toNat : ℝ) ≤ M_cov := by
    intro w_pts
    have himg : ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) =
        (fun h (x : XBox d α_X) ↦ h x.1) '' ((fun f y ↦ f y / β) '' ℱ) := by
      ext h; simp only [mem_image]; constructor
      · rintro ⟨f, hf, rfl⟩; exact ⟨fun y ↦ f y / β, ⟨f, hf, rfl⟩, rfl⟩
      · rintro ⟨g, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
    rw [himg]
    have hfin_up := hcov_fin (fun i ↦ (w_pts i).1) fun i j ↦ (w_pts i).2 j
    have hle_up := hcov_le (fun i ↦ (w_pts i).1) fun i j ↦ (w_pts i).2 j
    have hto : (empLpCoveringNumber 1 (u₀ / 80)
          ((fun h (x : XBox d α_X) ↦ h x.1) '' ((fun f y ↦ f y / β) '' ℱ)) w_pts).toNat ≤
        (empLpCoveringNumber 1 (u₀ / 80) ((fun f y ↦ f y / β) '' ℱ)
          (fun i ↦ (w_pts i).1)).toNat :=
      ENat.toNat_le_of_le_natCast (by
        rw [ENat.natCast_toNat hfin_up]; exact empLpCoveringNumber_pullback_val_le _ w_pts)
    exact (Nat.cast_le.mpr hto).trans hle_up
  let Ω_div : Set (Fin n → XBox d α_X × ℝ) :=
    {u_div | (n : ℝ)⁻¹ * ∑ i : Fin n, (β * (u_div i).2) ^ 2 ≤ β}
  have hΩ_meas : MeasurableSet Ω_div :=
    isClosed_le (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_const.mul (continuous_snd.comp (continuous_apply i))).pow 2)) continuous_const
      |>.measurableSet
  let g_div (u_div : Fin n → XBox d α_X × ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
    interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
      (fun i ↦ (u_div i).1.1) (fun i ↦ β * (u_div i).2) w0
  have hg_joint :
      Measurable (fun p : (Fin n → XBox d α_X × ℝ) × XBox d α_X ↦ g_div p.1 p.2.1) := by
    let ψ : (Fin n → XBox d α_X × ℝ) × XBox d α_X →
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) :=
      fun p ↦ (fun i ↦ ((p.1 i).1.1, β * (p.1 i).2), p.2.1)
    have hψ1 : Continuous (fun q : Fin n → XBox d α_X × ℝ ↦
        fun i : Fin n ↦ ((q i).1.1, β * (q i).2)) :=
      continuous_pi fun i ↦
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_apply i))).prodMk
          (continuous_const.mul (continuous_snd.comp (continuous_apply i)))
    have hψ : Continuous ψ :=
      (hψ1.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have hc := (continuous_interactionEstimator_fixedW0 (contDiff_sigmoid_all 1) c3 c4 t_n (1 / L_n)
      w0).comp hψ
    exact hc.measurable
  have hg_mem : ∀ u_div ∈ Ω_div, g_div u_div ∈ ℱ := by
    intro u_div hu_div
    obtain ⟨hout, hhid, hin⟩ :=
      htraj (fun i ↦ (u_div i).1.1) (fun i ↦ β * (u_div i).2) (fun i j ↦ (u_div i).1.2 j) hu_div
    refine ⟨_, ⟨_, rfl, fun I ↦ ?_, fun I l k' i j ↦ hhid I l k' i j.succ,
      fun I k' i j ↦ hin I k' i j.succ⟩, rfl⟩
    calc ∑ j : Fin K_n,
          |interactionSlice I (gdIter (interactionRegEmpRisk Real.sigmoid c3 _ _)
            (1 / L_n) w0 t_n) (.outer j)|
        ≤ ∑ _j : Fin K_n, (c1 + 1) * Real.log n ^ 2 := Finset.sum_le_sum fun j _ ↦ hout I j
      _ = (K_n : ℝ) * ((c1 + 1) * Real.log n ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ kappa * ((c1 + 1) * Real.log n ^ 2) :=
          mul_le_mul_of_nonneg_right hKn_le (by positivity)
      _ = (c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa := by ring
      _ ≤ C_n := le_max_right _ _
  let W_raw (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    (goodSampleZ P β n).indicator (fun z ↦
      max 0 (offsetPopExcessRisk P_div m_div
        (fun u ↦ interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
          (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0 u.1 / β) -
        2 * offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
          (fun u ↦ interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
            (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0 u.1 / β))) z
  have hY_div : ∀ᵐ w ∂P_div, |w.2| ≤ 1 := by
    refine (ae_map_iff ((measurable_toXBox hα0).comp measurable_fst |>.prodMk
        (((measurable_truncBeta β).comp measurable_snd).div_const β)).aemeasurable
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet).mpr
      (ae_of_all P fun z ↦ ?_)
    change |truncBeta β z.2 / β| ≤ 1
    rw [abs_div, abs_of_pos hβ_pos]
    exact (div_le_one hβ_pos).mpr (abs_truncBeta_le hβ_pos.le z.2)
  have hW_int : Integrable W_raw μn := by
    let g_z (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (u : XBox d α_X) : ℝ :=
      interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
        (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0 u.1 / β
    let ψ_q : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × (XBox d α_X × ℝ) →
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) :=
      fun q ↦ (q.1, q.2.1.1)
    have hψ_q : Continuous ψ_q :=
      continuous_fst.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    have hg_z_cont : Continuous (fun q : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
        (XBox d α_X × ℝ) ↦
        interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
          (fun i ↦ (q.1 i).1) (fun i ↦ (q.1 i).2) w0 q.2.1.1) := by
      have hc := (continuous_interactionEstimator_fixedW0 (contDiff_sigmoid_all 1) c3 c4 t_n
        (1 / L_n) w0).comp hψ_q
      exact hc
    have hg_z_joint : Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
        (XBox d α_X × ℝ) ↦ (g_z q.1 q.2.1 - q.2.2) ^ 2 - (m_div q.2.1 - q.2.2) ^ 2) := by
      have hm_gz : Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
          (XBox d α_X × ℝ) ↦ g_z q.1 q.2.1) :=
        hg_z_cont.measurable.div_const β
      have hm_div_m : Measurable (fun u : XBox d α_X ↦ truncRegFn P β u.1 / β) :=
        ((measurable_truncRegFn P β).comp measurable_subtype_coe).div_const β
      exact ((hm_gz.sub (measurable_snd.comp measurable_snd)).pow_const 2).sub
        (((hm_div_m.comp (measurable_fst.comp measurable_snd)).sub
          (measurable_snd.comp measurable_snd)).pow_const 2)
    have hPdiv_prob : IsProbabilityMeasure P_div :=
      (Measure.isProbabilityMeasure_map_iff ((measurable_toXBox hα0).comp measurable_fst |>.prodMk
        (((measurable_truncBeta β).comp measurable_snd).div_const β)).aemeasurable).mpr
        inferInstance
    have hpop_meas : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        offsetPopExcessRisk P_div m_div (g_z z)) := by
      simpa only [offsetPopExcessRisk_def, offsetExcessLoss_apply] using
        hg_z_joint.stronglyMeasurable.integral_prod_right'.measurable
    have hemp_meas : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div (g_z z)) := by
      simp_rw [offsetEmpExcessRisk_eq_inv_mul_sum, offsetExcessLoss_apply]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      let ψ_i : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) →
          (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) :=
        fun z ↦ (z, (gmap (z i)).1.1)
      have hψ_i : Continuous ψ_i := continuous_id.prodMk
        (continuous_subtype_val.comp ((continuous_toXBox hα0).comp
          (continuous_fst.comp (continuous_apply i))))
      have hcont_i : Continuous (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
            (fun j ↦ (z j).1) (fun j ↦ (z j).2) w0 (gmap (z i)).1.1) := by
        have hc := (continuous_interactionEstimator_fixedW0 (contDiff_sigmoid_all 1) c3 c4 t_n
          (1 / L_n) w0).comp hψ_i
        exact hc
      have hm_gz_i : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          g_z z (gmap (z i)).1) := hcont_i.measurable.div_const β
      have hm_div_i : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          m_div (gmap (z i)).1) :=
        ((measurable_truncRegFn P β).comp measurable_subtype_coe).div_const β |>.comp
          ((measurable_toXBox hα0).comp (measurable_fst.comp (continuous_apply i).measurable))
      have hy_i : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ (gmap (z i)).2) :=
        (((measurable_truncBeta β).comp measurable_snd).div_const β).comp
          (continuous_apply i).measurable
      exact ((hm_gz_i.sub hy_i).pow_const 2).sub ((hm_div_i.sub hy_i).pow_const 2)
    have hW_raw_meas : Measurable W_raw :=
      (measurable_const.max (hpop_meas.sub (measurable_const.mul hemp_meas))).indicator
        (measurableSet_goodSampleZ P β n)
    refine Integrable.of_bound hW_raw_meas.aestronglyMeasurable 24 (ae_of_all μn fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [W_raw]
    by_cases hz : z ∈ goodSampleZ P β n
    · rw [Set.indicator_of_mem hz]
      have hm_div_meas : Measurable m_div :=
        ((measurable_truncRegFn P β).comp measurable_subtype_coe).div_const β
      have hm_div_bdd : ∀ u : XBox d α_X, |m_div u| ≤ 1 := fun u ↦ by
        dsimp [m_div]; rw [abs_div, abs_of_pos hβ_pos]
        exact (div_le_one hβ_pos).mpr (abs_truncRegFn_le P hβ_pos.le u.1)
      have hg_z_meas : Measurable (g_z z) :=
        (((measurable_interactionEstimator_x continuous_sigmoid c3 c4 t_n (1 / L_n)
          (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0).comp measurable_subtype_coe).div_const β)
      have hg_z_bdd : ∀ u : XBox d α_X, |g_z z u| ≤ 1 := fun u ↦ by
        dsimp [g_z]; rw [abs_div, abs_of_pos hβ_pos]
        exact (div_le_one hβ_pos).mpr (abs_interactionEstimator_le Real.sigmoid (c3 := c3) hc4.le hn
          t_n (1 / L_n) _ _ w0 u.1)
      have hz_div_bd : ∀ i : Fin n, |(gmap (z i)).2| ≤ 1 := fun i ↦ by
        change |truncBeta β (z i).2 / β| ≤ 1
        rw [abs_div, abs_of_pos hβ_pos]
        exact (div_le_one hβ_pos).mpr (abs_truncBeta_le hβ_pos.le (z i).2)
      have hpop_8 : |offsetPopExcessRisk P_div m_div (g_z z)| ≤ 8 := by
        have hint : Integrable (offsetExcessLoss m_div (g_z z)) P_div :=
          integrable_offsetExcessLoss P_div (B := 1) hY_div hm_div_meas hm_div_bdd hg_z_meas
            hg_z_bdd
        rw [offsetPopExcessRisk_def, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono_ae hint.norm (integrable_const (8 : ℝ))
          (hY_div.mono fun w hw ↦ ?_)).trans_eq ?_
        · simpa [Real.norm_eq_abs] using (abs_offsetExcessLoss_le (hm_div_bdd w.1)
            (hg_z_bdd w.1) hw).2
        · rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
      have hemp_8 : |offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div (g_z z)| ≤ 8 := by
        have hn0 : n ≠ 0 := by omega
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [offsetEmpExcessRisk_of_ne_zero hn0, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        calc (n : ℝ)⁻¹ * |∑ i : Fin n, offsetExcessLoss m_div (g_z z) (gmap (z i))|
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |offsetExcessLoss m_div (g_z z) (gmap (z i))| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (inv_nonneg.mpr hn_pos.le)
          _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (8 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
                simpa using (abs_offsetExcessLoss_le (hm_div_bdd (gmap (z i)).1)
                  (hg_z_bdd (gmap (z i)).1) (hz_div_bd i)).2) (inv_nonneg.mpr hn_pos.le)
          _ = 8 := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
      have hsub : |offsetPopExcessRisk P_div m_div (g_z z) -
          2 * offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div (g_z z)| ≤ 24 :=
        (abs_sub _ _).trans (by
          rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith only [hpop_8, hemp_8])
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) ((le_abs_self _).trans hsub)
    · rw [Set.indicator_of_notMem hz, abs_zero]; norm_num
  have hW_le : ∀ᵐ z ∂μn,
      W_raw z ≤ let z_div : Fin n → XBox d α_X × ℝ := fun i ↦ gmap (z i)
        Ω_div.indicator (fun u_div ↦
          max 0 (offsetPopExcessRisk P_div m_div (fun u ↦ g_div u_div u.1 / β) -
            2 * offsetEmpExcessRisk u_div m_div (fun u ↦ g_div u_div u.1 / β))) z_div := by
    refine ae_of_all μn fun z ↦ ?_
    dsimp [W_raw]
    by_cases hz : z ∈ goodSampleZ P β n
    · have hz_div_mem : (fun i ↦ gmap (z i)) ∈ Ω_div := by
        dsimp [Ω_div, gmap]
        have heq : (∑ i : Fin n, (β * (truncBeta β (z i).2 / β)) ^ 2) =
            ∑ i : Fin n, (z i).2 ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_div_cancel₀ _ hβ_pos.ne', truncBeta_eq_self (hz.2.1 i)]
        rw [heq]; exact hz.1
      have hg_div_eq : g_div (fun i ↦ gmap (z i)) =
          interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
            (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0 := by
        have hX : (fun i : Fin n ↦ (gmap (z i)).1.1) = fun i ↦ (z i).1 := by
          ext i j; exact congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u j)
            (coe_toXBox_of_mem hα0 (hsupp_box _ (hz.2.2 i)))
        have hY : (fun i : Fin n ↦ β * (gmap (z i)).2) = fun i ↦ (z i).2 := by
          ext i; dsimp [gmap]; rw [mul_div_cancel₀ _ hβ_pos.ne', truncBeta_eq_self (hz.2.1 i)]
        dsimp [g_div]; rw [hX, hY]
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz_div_mem, hg_div_eq]
      exact le_rfl
    · rw [Set.indicator_of_notMem hz]
      exact Set.indicator_nonneg (fun _ _ ↦ le_max_left _ _) _
  have hcov_int := integral_posPart_pop_sub_two_emp_le_of_covering hn P hα0 hβ_pos hsupp
    hℱ_meas hℱ_bdd hℱ_dense hu₀ hM_cov hcov_fin_box hcov_le_box hΩ_meas hg_joint hg_mem
    hW_int hW_le
  have hmul := mul_le_mul_of_nonneg_left hcov_int (sq_nonneg β)
  rw [← integral_const_mul] at hmul
  refine (integral_congr_ae (ae_of_all μn fun z ↦ ?_)).le.trans hmul
  dsimp [W_raw]; by_cases hz : z ∈ goodSampleZ P β n
  · simp [hz]
  · simp [hz]

end InteractionStep4

end Papers.arxiv_2210_01443

end
