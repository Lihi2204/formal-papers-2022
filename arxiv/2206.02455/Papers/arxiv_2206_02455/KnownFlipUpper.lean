module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Nir Weinberger, "Mean
   Estimation in High-Dimensional Binary Markov Gaussian Mixture Models", arXiv:2206.02455,
   https://arxiv.org/abs/2206.02455. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02455.KnownFlipUpperPrep

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Moments.Bernstein

/-!
# Mean Estimation with Known Flip Probability: Upper Bounds and Counterexamples

High-probability empirical concentration, spectral perturbation bounds, low-SNR scale estimation,
block-PCA upper bounds, sharp counterexamples, and unconditional local minimax risk upper bounds
for *Mean Estimation in High-Dimensional Binary Markov Gaussian Mixture Models* (`arXiv:2206.02455`)
under standard Lean axioms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2206_02455

/-! ### 1. High-Probability Concentration Bounds and Small-Dimension Counterexample -/

section HighProbabilityConcentration

lemma gainSecondMoment_nonneg (k : ℕ) (δ : ℝ) : 0 ≤ gainSecondMoment k δ := by
  rw [gainSecondMoment_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma abs_blockSignGain_sq_sub_le_one {k ℓ : ℕ} (s : Fin (k * ℓ + 1) → Bool) (i : Fin ℓ)
    (δ : ℝ) :
    |(blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ| ≤ 1 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [blockSignGain_sq_nonneg s i, gainSecondMoment_le_one k δ]
  · linarith [blockSignGain_sq_le_one s i, gainSecondMoment_nonneg k δ]

private lemma measureReal_empGain_gt_le {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) {δ B : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hB : 0 < B)
    (hbern : 2 * (4 * δ * ((k : ℝ) * ℓ) + (ℓ : ℝ) * B / 3) * Real.log ((k : ℝ) * ℓ) ≤
      ((ℓ : ℝ) * B) ^ 2) :
    (markovSignMeasure (k * ℓ) δ).real
        {s | B < |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ|} ≤
      2 / ((k : ℝ) * ℓ) := by
  let μ := markovSignMeasure (k * ℓ) δ
  let X (i : Fin ℓ) (s : Fin (k * ℓ + 1) → Bool) : ℝ :=
    (blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hn_pos : 0 < (k : ℝ) * ℓ := mul_pos hk_pos hℓ_pos
  have hind : iIndepFun X μ :=
    (iIndepFun_blockSignGain_sq δ).comp (fun _ x ↦ x - gainSecondMoment k δ) (fun _ ↦ by fun_prop)
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), μ[X i] = 0 := fun i _ ↦ by
    simp only [X, μ]
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      ← gainSecondMoment_eq_blockSignGain hδ0 hδ1 hℓ i]
    simp
  have hb : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), ∀ᵐ s ∂μ, |X i s| ≤ (1 : ℝ) :=
    fun i _ ↦ ae_of_all _ fun s ↦ abs_blockSignGain_sq_sub_le_one s i δ
  set ε : ℝ := (ℓ : ℝ) * B
  have hε_pos : 0 < ε := mul_pos hℓ_pos hB
  have hsub : {s | B < |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 -
      gainSecondMoment k δ|} ⊆ {s | ε ≤ |∑ i ∈ Finset.univ, X i s|} := by
    intro s hs
    rw [Set.mem_ofPred_eq] at hs ⊢
    have hsum : ((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ =
        ((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, X i s := by
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hℓ_pos.ne']
    rw [hsum, abs_mul, abs_of_pos (inv_pos.mpr hℓ_pos)] at hs
    have hm := mul_lt_mul_of_pos_left hs hℓ_pos
    rw [← mul_assoc, mul_inv_cancel₀ hℓ_pos.ne', one_mul] at hm
    exact hm.le
  have htail := hind.measureReal_abs_sum_ge_le_of_abs_le
    (fun _ _ ↦ Measurable.aemeasurable .of_discrete) hmean hb hε_pos.le
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans (htail.trans ?_)
  have hv_le : ∑ i ∈ (Finset.univ : Finset (Fin ℓ)), ∫ s, X i s ^ 2 ∂μ ≤ 4 * δ * ((k : ℝ) * ℓ) := by
    have heach (i : Fin ℓ) : ∫ s, X i s ^ 2 ∂μ ≤ 4 * δ * k := by
      have hvar : variance (X i) μ = ∫ s, X i s ^ 2 ∂μ := by
        rw [variance_eq_sub (MemLp.of_discrete (μ := μ)),
          hmean i (Finset.mem_univ i), zero_pow two_ne_zero, sub_zero]
        rfl
      rw [← hvar, show variance (X i) μ = variance (fun s ↦ (blockSignGain k ℓ s i) ^ 2) μ from
        variance_sub_const (.of_discrete) _]
      exact (variance_blockSignGain_sq_le δ i).trans
        (integral_one_sub_blockSignGain_sq_le hk hδ0 hδ1 hℓ i)
    calc ∑ i ∈ (Finset.univ : Finset (Fin ℓ)), ∫ s, X i s ^ 2 ∂μ
        ≤ ∑ _ ∈ (Finset.univ : Finset (Fin ℓ)), (4 * δ * k) :=
          Finset.sum_le_sum fun i _ ↦ heach i
      _ = 4 * δ * ((k : ℝ) * ℓ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  set v := ∑ i ∈ (Finset.univ : Finset (Fin ℓ)), ∫ s, X i s ^ 2 ∂μ
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hden_pos : 0 < 2 * (v + 1 * ε / 3) := by positivity
  have hexp_le : -ε ^ 2 / (2 * (v + 1 * ε / 3)) ≤ -Real.log ((k : ℝ) * ℓ) := by
    rw [div_le_iff₀ hden_pos]
    have hL_nn : 0 ≤ Real.log ((k : ℝ) * ℓ) :=
      Real.log_nonneg (by exact_mod_cast Nat.mul_pos hk hℓ)
    nlinarith
  calc 2 * Real.exp (-ε ^ 2 / (2 * (v + 1 * ε / 3)))
      ≤ 2 * Real.exp (-Real.log ((k : ℝ) * ℓ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
    _ = 2 / ((k : ℝ) * ℓ) := by rw [Real.exp_neg, Real.exp_log hn_pos, div_eq_mul_inv]

/-- High-probability bound `≥ 1 - 2 / (k * ℓ)` for `empiricalGainEvent` across all `3 ≤ k * ℓ` and
`1 / (k * ℓ) ≤ δ ≤ 1`. -/
theorem one_sub_div_le_measureReal_empiricalGainEvent {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hn : 3 ≤ k * ℓ) {δ : ℝ} (hδ_low : 1 / ((k : ℝ) * ℓ) ≤ δ) (hδ1 : δ ≤ 1) :
    1 - 2 / ((k : ℝ) * ℓ) ≤
      (gaussianMarkovJointMeasure (k * ℓ) d δ).real (empiricalGainEvent (d := d) k ℓ δ) := by
  let P := gaussianMarkovJointMeasure (k * ℓ) d δ
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hn_pos : 0 < (k : ℝ) * ℓ := mul_pos hk_pos hℓ_pos
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos zero_lt_one hn_pos) hδ_low
  have hL1 : 1 ≤ Real.log ((k : ℝ) * ℓ) := by exact_mod_cast one_le_log_of_three_le hn
  set L : ℝ := Real.log ((k : ℝ) * ℓ)
  set B : ℝ := 5 * L * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ))
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hℓB_sq : ((ℓ : ℝ) * B) ^ 2 = 25 * L ^ 2 * (δ * ((k : ℝ) * ℓ)) := by
    dsimp only [B]
    have hmul : ((ℓ : ℝ) * (5 * L * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)))) ^ 2 =
        25 * L ^ 2 * (ℓ : ℝ) ^ 2 * (Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ))) ^ 2 := by ring
    rw [hmul, Real.sq_sqrt (by positivity)]
    field_simp [hk_pos.ne', hℓ_pos.ne']
  have hℓB_le : (ℓ : ℝ) * B ≤ 5 * L * (δ * ((k : ℝ) * ℓ)) := by
    have h1 : 1 ≤ δ * ((k : ℝ) * ℓ) := (div_le_iff₀ hn_pos).mp hδ_low
    have hsq : ((ℓ : ℝ) * B) ^ 2 ≤ (5 * L * (δ * ((k : ℝ) * ℓ))) ^ 2 := by
      rw [hℓB_sq]; nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hbern : 2 * (4 * δ * ((k : ℝ) * ℓ) + (ℓ : ℝ) * B / 3) * L ≤ ((ℓ : ℝ) * B) ^ 2 := by
    rw [hℓB_sq]; nlinarith
  let G : Set (Fin (k * ℓ + 1) → Bool) :=
    {s | |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ| ≤ B}
  have hpre : empiricalGainEvent (d := d) k ℓ δ = Prod.fst ⁻¹' G := rfl
  have hp_eq : P.real (empiricalGainEvent (d := d) k ℓ δ) =
      (markovSignMeasure (k * ℓ) δ).real G := by
    dsimp only [P]
    rw [hpre, gaussianMarkovJointMeasure_def, ← Set.prod_univ, Measure.real,
      Measure.prod_prod, measure_univ, mul_one, ← Measure.real]
  rw [hp_eq]
  have hcompl : Gᶜ = {s | B < |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 -
      gainSecondMoment k δ|} := by ext s; simp [G]
  have hc := measureReal_empGain_gt_le hk hℓ hδ_pos.le hδ1 hB_pos hbern
  rw [← hcompl, probReal_compl_eq_one_sub (.of_discrete)] at hc
  linarith

/-- High-probability bound `≥ 1 - 2 / (k * ℓ)` for the literal `paperGainEvent` under
`Real.log (k * ℓ) ≤ δ * (k * ℓ)`. -/
theorem one_sub_div_le_measureReal_paperGainEvent {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hn : 3 ≤ k * ℓ) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hLδ : Real.log ((k : ℝ) * ℓ) ≤ δ * ((k : ℝ) * ℓ)) :
    1 - 2 / ((k : ℝ) * ℓ) ≤
      (gaussianMarkovJointMeasure (k * ℓ) d δ).real (paperGainEvent (d := d) k ℓ δ) := by
  let P := gaussianMarkovJointMeasure (k * ℓ) d δ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hn_pos : 0 < (k : ℝ) * ℓ := mul_pos hk_pos hℓ_pos
  have hL1 : 1 ≤ Real.log ((k : ℝ) * ℓ) := by exact_mod_cast one_le_log_of_three_le hn
  have hδ_pos : 0 < δ := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one (hL1.trans hLδ)) hn_pos.le
  set L : ℝ := Real.log ((k : ℝ) * ℓ)
  set B : ℝ := 5 * Real.sqrt (δ * (k : ℝ) ^ 2 * L / ((k : ℝ) * ℓ))
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hℓB_sq : ((ℓ : ℝ) * B) ^ 2 = 25 * δ * ((k : ℝ) * ℓ) * L := by
    dsimp only [B]
    have hmul : ((ℓ : ℝ) * (5 * Real.sqrt (δ * (k : ℝ) ^ 2 * L / ((k : ℝ) * ℓ)))) ^ 2 =
        25 * (ℓ : ℝ) ^ 2 * (Real.sqrt (δ * (k : ℝ) ^ 2 * L / ((k : ℝ) * ℓ))) ^ 2 := by ring
    rw [hmul, Real.sq_sqrt (by positivity)]
    field_simp [hk_pos.ne', hℓ_pos.ne']
  have hℓB_le : (ℓ : ℝ) * B ≤ 5 * δ * ((k : ℝ) * ℓ) := by
    have hsq : ((ℓ : ℝ) * B) ^ 2 ≤ (5 * δ * ((k : ℝ) * ℓ)) ^ 2 := by
      rw [hℓB_sq]; nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hbern : 2 * (4 * δ * ((k : ℝ) * ℓ) + (ℓ : ℝ) * B / 3) * L ≤ ((ℓ : ℝ) * B) ^ 2 := by
    rw [hℓB_sq]; nlinarith
  let G : Set (Fin (k * ℓ + 1) → Bool) :=
    {s | |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ| ≤ B}
  have hpre : paperGainEvent (d := d) k ℓ δ = Prod.fst ⁻¹' G := rfl
  have hp_eq : P.real (paperGainEvent (d := d) k ℓ δ) =
      (markovSignMeasure (k * ℓ) δ).real G := by
    dsimp only [P]
    rw [hpre, gaussianMarkovJointMeasure_def, ← Set.prod_univ, Measure.real,
      Measure.prod_prod, measure_univ, mul_one, ← Measure.real]
  rw [hp_eq]
  have hcompl : Gᶜ = {s | B < |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 -
      gainSecondMoment k δ|} := by ext s; simp [G]
  have hc := measureReal_empGain_gt_le hk hℓ hδ_pos.le hδ1 hB_pos hbern
  rw [← hcompl, probReal_compl_eq_one_sub (.of_discrete)] at hc
  linarith

private lemma measureReal_empCross_gt_le_of_fixed_signs {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (s : Fin (k * ℓ + 1) → Bool) {B : ℝ} (hB0 : 0 ≤ B)
    (hB_sq : (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * Real.log ((k : ℝ) * ℓ)) +
      2 * Real.log ((k : ℝ) * ℓ) ≤ ((k : ℝ) * ℓ) * B ^ 2) :
    (stdGaussianNoiseMeasure (k * ℓ) d).real
        {z | B < ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ s i) • blockNoiseAvg k ℓ z i‖} ≤
      1 / ((k : ℝ) * ℓ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hn_pos : 0 < (k : ℝ) * ℓ := mul_pos hk_pos hℓ_pos
  have hL0 : 0 ≤ Real.log ((k : ℝ) * ℓ) := Real.log_nonneg (by exact_mod_cast Nat.mul_pos hk hℓ)
  have hmp := measurePreserving_rescaleBlockNoise (d := d) (ℓ := ℓ) hk
  let a : Fin ℓ → ℝ := fun i ↦ ((ℓ : ℝ)⁻¹ * (Real.sqrt (k : ℝ))⁻¹) * blockSignGain k ℓ s i
  have hpt : ∀ z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d),
      ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ s i) • blockNoiseAvg k ℓ z i =
        ∑ i : Fin ℓ, a i • rescaleBlockNoise k ℓ z i := fun z ↦ by
    simp only [blockNoiseAvg_eq_inv_sqrt_smul hk z, Finset.smul_sum, smul_smul, a]
    exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
  simp_rw [hpt]
  set σSq : ℝ := ∑ i : Fin ℓ, a i ^ 2
  have hσSq_nonneg : 0 ≤ σSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hσSq_le : σSq ≤ 1 / ((k : ℝ) * ℓ) := by
    calc σSq = ((ℓ : ℝ)⁻¹ ^ 2 * ((Real.sqrt (k : ℝ))⁻¹) ^ 2) *
          ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 := by
            simp only [σSq, a, mul_pow, ← Finset.mul_sum]
      _ ≤ ((ℓ : ℝ)⁻¹ ^ 2 * (k : ℝ)⁻¹) * ∑ _ : Fin ℓ, (1 : ℝ) := by
        rw [inv_pow (Real.sqrt (k : ℝ)) 2, Real.sq_sqrt hk_pos.le]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ blockSignGain_sq_le_one s i) (by positivity)
      _ = 1 / ((k : ℝ) * ℓ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk_pos.ne', hℓ_pos.ne']
  rcases hσSq_nonneg.eq_or_lt with h0 | hpos
  · have ha0 : ∀ i : Fin ℓ, a i = 0 := fun i ↦
      sq_eq_zero_iff.mp (le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)).trans_eq h0.symm)
        (sq_nonneg _))
    have hempty : {z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) |
        B < ‖∑ i : Fin ℓ, a i • rescaleBlockNoise k ℓ z i‖} = ∅ := by
      ext z; simp [ha0, not_lt_of_ge hB0]
    rw [hempty, measureReal_empty]; positivity
  · set σ : ℝ := Real.sqrt σSq
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hpos
    let c : Fin ℓ → ℝ := fun i ↦ σ⁻¹ * a i
    have hc_sum : ∑ i : Fin ℓ, c i ^ 2 = 1 := by
      simp only [c, mul_pow, ← Finset.mul_sum]
      rw [show ∑ i : Fin ℓ, a i ^ 2 = σSq from rfl, inv_pow, Real.sq_sqrt hpos.le,
        inv_mul_cancel₀ hpos.ne']
    let g : (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ ∑ i : Fin ℓ, c i • rescaleBlockNoise k ℓ z i
    have hg_meas : Measurable g :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).const_smul (c i)).comp measurable_rescaleBlockNoise
    have hg_law : HasLaw g (stdGaussian (EuclideanSpace ℝ (Fin d)))
        (stdGaussianNoiseMeasure (k * ℓ) d) := by
      refine ⟨hg_meas.aemeasurable, ?_⟩
      have hsum_meas :
          Measurable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin ℓ, c i • w i) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_smul (c i)
      have hcomp : g = (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin ℓ, c i • w i) ∘
          rescaleBlockNoise k ℓ := rfl
      rw [hcomp, ← Measure.map_map hsum_meas measurable_rescaleBlockNoise, hmp.map_eq,
        stdGaussianNoiseMeasure_def]
      exact (hasLaw_weightedSum_stdGaussian (d := d) hc_sum).map_eq
    have h1_norm : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      have h1v : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
        ext i; change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v.ofLp) i = v.ofLp i; simp
      change ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖; rw [h1v, one_mul]
    have hhkz := hg_law.measureReal_inner_toEuclideanLin_gt_stdGaussian_le
      (S := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one hL0
    simp only [Matrix.trace_one, Fintype.card_fin, Matrix.mul_one] at hhkz
    have hsub : {z | B < ‖∑ i : Fin ℓ, a i • rescaleBlockNoise k ℓ z i‖} ⊆
        {z | (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * Real.log ((k : ℝ) * ℓ)) +
          2 * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ * Real.log ((k : ℝ) * ℓ) <
          ⟪g z, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (g z)⟫} := by
      intro z hz
      rw [Set.mem_ofPred_eq] at hz ⊢
      have hsum_eq : ∑ i : Fin ℓ, a i • rescaleBlockNoise k ℓ z i = σ • g z := by
        dsimp only [g]; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [c, smul_smul, mul_inv_cancel_left₀ hσ_pos.ne']
      rw [hsum_eq, norm_smul, Real.norm_of_nonneg hσ_pos.le] at hz
      have hsq_lt : B ^ 2 < σSq * ‖g z‖ ^ 2 := by
        have h1 := pow_lt_pow_left₀ hz hB0 two_ne_zero
        rwa [mul_pow, Real.sq_sqrt hpos.le] at h1
      have hgz_sq : ((k : ℝ) * ℓ) * B ^ 2 < ‖g z‖ ^ 2 := by
        have hle1 : σSq * ‖g z‖ ^ 2 ≤ (1 / ((k : ℝ) * ℓ)) * ‖g z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hσSq_le (sq_nonneg _)
        have hm := mul_lt_mul_of_pos_left (hsq_lt.trans_le hle1) hn_pos
        rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hm
      have h1g : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (g z) = g z := by
        ext i; change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (g z).ofLp) i = (g z).ofLp i; simp
      rw [h1g, real_inner_self_eq_norm_sq]
      nlinarith
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hhkz.trans ?_)
    rw [Real.exp_neg, Real.exp_log hn_pos, one_div]

private lemma measureReal_prod_compl_le_of_fiber {d k ℓ : ℕ} (δ : ℝ)
    {E : Set ((Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)))}
    (hE : MeasurableSet E) {q : ℝ} (hq : 0 ≤ q)
    (hfiber : ∀ s : Fin (k * ℓ + 1) → Bool,
      (stdGaussianNoiseMeasure (k * ℓ) d).real (Prod.mk s ⁻¹' Eᶜ) ≤ q) :
    1 - q ≤ (gaussianMarkovJointMeasure (k * ℓ) d δ).real E := by
  let μ := markovSignMeasure (k * ℓ) δ
  let ν := stdGaussianNoiseMeasure (k * ℓ) d
  have hcompl_le : (gaussianMarkovJointMeasure (k * ℓ) d δ) Eᶜ ≤ ENNReal.ofReal q := by
    rw [gaussianMarkovJointMeasure_def, Measure.prod_apply hE.compl, lintegral_fintype]
    calc ∑ s : Fin (k * ℓ + 1) → Bool, ν (Prod.mk s ⁻¹' Eᶜ) * μ {s}
        ≤ ∑ s : Fin (k * ℓ + 1) → Bool, ENNReal.ofReal q * μ {s} := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_left (?_ : ν _ ≤ ENNReal.ofReal q) _
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
          exact ENNReal.ofReal_le_ofReal (hfiber s)
      _ = ENNReal.ofReal q * ∑ s : Fin (k * ℓ + 1) → Bool, μ {s} := (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal q := by simp
  have hreal_le : (gaussianMarkovJointMeasure (k * ℓ) d δ).real Eᶜ ≤ q := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl_le).trans_eq
      (ENNReal.toReal_ofReal hq)
  rw [probReal_compl_eq_one_sub hE] at hreal_le
  linarith

private lemma measurableSet_cross_le {d k ℓ : ℕ} (B : ℝ) :
    MeasurableSet
      {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) |
        ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
          (blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖ ≤ B} := by
  refine measurableSet_le (measurable_norm.comp ?_) measurable_const
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_blockSignGain k ℓ i).comp measurable_fst).smul
      ((measurable_blockNoiseAvg i).comp measurable_snd)).const_smul ((ℓ : ℝ)⁻¹)

/-- High-probability bound `≥ 1 - 1 / (k * ℓ)` for `paperCrossEvent` under
`2 * Real.log (k * ℓ) ≤ d`. -/
theorem one_sub_div_le_measureReal_paperCrossEvent {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (δ : ℝ) (hdL : 2 * Real.log ((k : ℝ) * ℓ) ≤ d) :
    1 - 1 / ((k : ℝ) * ℓ) ≤
      (gaussianMarkovJointMeasure (k * ℓ) d δ).real (paperCrossEvent d k ℓ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hn_pos : 0 < (k : ℝ) * ℓ := mul_pos hk_pos hℓ_pos
  have hL0 : 0 ≤ Real.log ((k : ℝ) * ℓ) := Real.log_nonneg (by exact_mod_cast Nat.mul_pos hk hℓ)
  set B : ℝ := 7 * Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ))
  have hB_sq : (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * Real.log ((k : ℝ) * ℓ)) +
      2 * Real.log ((k : ℝ) * ℓ) ≤ ((k : ℝ) * ℓ) * B ^ 2 := by
    have hnB : ((k : ℝ) * ℓ) * B ^ 2 = 49 * (d : ℝ) := by
      dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']; ring
    have h2sqrt : 2 * Real.sqrt ((d : ℝ) * Real.log ((k : ℝ) * ℓ)) ≤
        (d : ℝ) + Real.log ((k : ℝ) * ℓ) := by
      have hsq := sq_nonneg (Real.sqrt (d : ℝ) - Real.sqrt (Real.log ((k : ℝ) * ℓ)))
      rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hL0, mul_assoc,
        ← Real.sqrt_mul (Nat.cast_nonneg d)] at hsq
      linarith
    rw [hnB]; linarith
  have hmeas : MeasurableSet (paperCrossEvent d k ℓ) := measurableSet_cross_le B
  refine measureReal_prod_compl_le_of_fiber δ hmeas (by positivity) fun s ↦ ?_
  have hfib : Prod.mk s ⁻¹' (paperCrossEvent d k ℓ)ᶜ =
      {z | B < ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ s i) • blockNoiseAvg k ℓ z i‖} := by
    ext z; simp [paperCrossEvent_def, B]
  rw [hfib]
  exact measureReal_empCross_gt_le_of_fixed_signs hk hℓ s (by positivity) hB_sq

/-- High-probability bound `≥ 1 - 1 / (k * ℓ)` for `empiricalCrossEvent` across all `1 ≤ d` and
`3 ≤ k * ℓ`. -/
theorem one_sub_div_le_measureReal_empiricalCrossEvent {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) (hn : 3 ≤ k * ℓ) (δ : ℝ) :
    1 - 1 / ((k : ℝ) * ℓ) ≤
      (gaussianMarkovJointMeasure (k * ℓ) d δ).real (empiricalCrossEvent d k ℓ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hn_pos : 0 < (k : ℝ) * ℓ := mul_pos hk_pos hℓ_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL1 : 1 ≤ Real.log ((k : ℝ) * ℓ) := by exact_mod_cast one_le_log_of_three_le hn
  set L : ℝ := Real.log ((k : ℝ) * ℓ)
  set B : ℝ := 3 * L * Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ))
  have hB_sq : (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * L) + 2 * L ≤ ((k : ℝ) * ℓ) * B ^ 2 := by
    have hnB : ((k : ℝ) * ℓ) * B ^ 2 = 9 * L ^ 2 * (d : ℝ) := by
      dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']; ring
    have h2sqrt : 2 * Real.sqrt ((d : ℝ) * L) ≤ (d : ℝ) + L := by
      have hsq := sq_nonneg (Real.sqrt (d : ℝ) - Real.sqrt L)
      rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt (by linarith), mul_assoc,
        ← Real.sqrt_mul (Nat.cast_nonneg d)] at hsq
      linarith
    have hLsq : 1 ≤ L ^ 2 := by nlinarith
    have hL2 : L ≤ L ^ 2 * (d : ℝ) := by nlinarith
    have hdL2 : (d : ℝ) ≤ L ^ 2 * (d : ℝ) := by nlinarith
    rw [hnB]; linarith
  have hmeas : MeasurableSet (empiricalCrossEvent d k ℓ) := measurableSet_cross_le B
  refine measureReal_prod_compl_le_of_fiber δ hmeas (by positivity) fun s ↦ ?_
  have hfib : Prod.mk s ⁻¹' (empiricalCrossEvent d k ℓ)ᶜ =
      {z | B < ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ s i) • blockNoiseAvg k ℓ z i‖} := by
    ext z; simp [empiricalCrossEvent_def, B, L]
  rw [hfib]
  exact measureReal_empCross_gt_le_of_fixed_signs hk hℓ s (by positivity) hB_sq

/-- High-probability bound `≥ 1 - 2 / (k * ℓ)` for `empiricalNoiseEvent` across all `1 ≤ d` and
`3 ≤ k * ℓ`. -/
theorem one_sub_div_le_measureReal_empiricalNoiseEvent {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) (hn : 3 ≤ k * ℓ) (δ : ℝ) :
    1 - 2 / ((k : ℝ) * ℓ) ≤
      (gaussianMarkovJointMeasure (k * ℓ) d δ).real (empiricalNoiseEvent d k ℓ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hn_pos : 0 < (k : ℝ) * ℓ := mul_pos hk_pos hℓ_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL1 : 1 ≤ Real.log ((k : ℝ) * ℓ) := by exact_mod_cast one_le_log_of_three_le hn
  set L : ℝ := Real.log ((k : ℝ) * ℓ)
  set B : ℝ := 8 * L * Real.sqrt ((d : ℝ) / ((k : ℝ) * ((k : ℝ) * ℓ))) +
    13 * L * (d : ℝ) / ((k : ℝ) * ℓ)
  let M (w : Fin ℓ → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
    ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp - 1
  have hM_herm : ∀ w, (M w).IsHermitian := fun w ↦ by
    refine Matrix.IsHermitian.sub ?_ Matrix.isHermitian_one
    have h_eq : ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp =
        TauCeti.sampleSecondMoment (fun i : Fin ℓ ↦ (w i).ofLp) := by
      ext a b
      simp [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [h_eq]; exact TauCeti.isHermitian_sampleSecondMoment _
  have hrescale : ∀ z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d),
      ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
          Matrix.vecMulVec (blockNoiseAvg k ℓ z i).ofLp (blockNoiseAvg k ℓ z i).ofLp -
            ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ =
        (k : ℝ)⁻¹ * ‖M (rescaleBlockNoise k ℓ z)‖ := fun z ↦ by
    have hmat : ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
        Matrix.vecMulVec (blockNoiseAvg k ℓ z i).ofLp (blockNoiseAvg k ℓ z i).ofLp -
          ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        ((k : ℝ)⁻¹) • M (rescaleBlockNoise k ℓ z) := by
      ext a b
      simp only [blockNoiseAvg_eq_inv_sqrt_smul hk z, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply, PiLp.smul_apply, smul_eq_mul, M]
      have hsq : (Real.sqrt (k : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹ = (k : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hk_pos.le]
      have hsum_eq : ∑ x : Fin ℓ,
          (Real.sqrt (k : ℝ))⁻¹ * (rescaleBlockNoise k ℓ z x).ofLp a *
            ((Real.sqrt (k : ℝ))⁻¹ * (rescaleBlockNoise k ℓ z x).ofLp b) =
          (k : ℝ)⁻¹ * ∑ x : Fin ℓ,
            (rescaleBlockNoise k ℓ z x).ofLp a * (rescaleBlockNoise k ℓ z x).ofLp b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← hsq]; ring
      rw [hsum_eq]; ring
    rw [hmat, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hM_meas : Measurable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦ ‖M w‖) := by
    refine measurable_norm.comp (((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul
      ((ℓ : ℝ)⁻¹)).sub measurable_const)
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
    have hc (m : Fin d) : Measurable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦ (w i).ofLp m) :=
      (EuclideanSpace.proj m).continuous.measurable.comp (measurable_pi_apply i)
    exact (hc r).mul (hc c)
  have hE_meas : MeasurableSet (empiricalNoiseEvent d k ℓ) := by
    have heq : empiricalNoiseEvent d k ℓ =
        {sz | (k : ℝ)⁻¹ * ‖M (rescaleBlockNoise k ℓ sz.2)‖ ≤ B} := by
      ext sz; simp [empiricalNoiseEvent_def, hrescale, B, L]
    rw [heq]
    exact measurableSet_le (measurable_const.mul
      (hM_meas.comp (measurable_rescaleBlockNoise.comp measurable_snd))) measurable_const
  refine measureReal_prod_compl_le_of_fiber δ hE_meas (by positivity) fun s ↦ ?_
  have hmp := measurePreserving_rescaleBlockNoise (d := d) (ℓ := ℓ) hk
  set Bw : ℝ := 8 * L * Real.sqrt ((d : ℝ) / ℓ) + 13 * L * (d : ℝ) / ℓ
  have hB_eq : B = (k : ℝ)⁻¹ * Bw := by
    dsimp only [B, Bw]
    have hsqrt_k : (k : ℝ)⁻¹ * Real.sqrt ((d : ℝ) / ℓ) =
        Real.sqrt ((d : ℝ) / ((k : ℝ) * ((k : ℝ) * ℓ))) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hk_pos.le), ← Real.sqrt_mul (sq_nonneg _), inv_pow]
      congr 1; field_simp [hk_pos.ne', hℓ_pos.ne']
    rw [mul_add, ← mul_assoc, mul_left_comm (k : ℝ)⁻¹ (8 * L), hsqrt_k,
      show (k : ℝ)⁻¹ * (13 * L * (d : ℝ) / (ℓ : ℝ)) = 13 * L * (d : ℝ) / ((k : ℝ) * (ℓ : ℝ)) by
        field_simp [hk_pos.ne', hℓ_pos.ne'],
      mul_assoc (k : ℝ) (k : ℝ) (ℓ : ℝ)]
  have hfib : Prod.mk s ⁻¹' (empiricalNoiseEvent d k ℓ)ᶜ =
      rescaleBlockNoise k ℓ ⁻¹' {w | Bw < ‖M w‖} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff, empiricalNoiseEvent_def,
      Set.mem_ofPred_eq, not_le, hrescale]
    change B < (k : ℝ)⁻¹ * ‖M (rescaleBlockNoise k ℓ z)‖ ↔ Bw < ‖M (rescaleBlockNoise k ℓ z)‖
    rw [hB_eq]
    exact ⟨fun h ↦ lt_of_mul_lt_mul_left h (inv_nonneg.mpr hk_pos.le),
      fun h ↦ mul_lt_mul_of_pos_left h (inv_pos.mpr hk_pos)⟩
  rw [hfib, ← map_measureReal_apply measurable_rescaleBlockNoise
    (measurableSet_lt measurable_const hM_meas), hmp.map_eq]
  obtain ⟨N, hNs, hNcov, hNcard⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d))
      (η := (1 / 8 : ℝ≥0)) (by norm_num)
  rw [finrank_euclideanSpace, Fintype.card_fin] at hNcard
  have hNcard' : (N.card : ℝ) ≤ Real.exp ((d : ℝ) * Real.log 17) := by
    have h1 : (N.card : ℝ) ≤ (17 : ℝ) ^ d := by norm_num at hNcard; exact hNcard
    exact h1.trans_eq <| by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  set t : ℝ := (d : ℝ) * Real.log 17 + L
  have ht0 : 0 ≤ t := by positivity
  set τ : ℝ := 2 * Real.sqrt (t / ℓ) + 2 * t / ℓ
  have hτ_le : (4 / 3 : ℝ) * τ ≤ Bw := by
    have ht_lin : t ≤ 4 * L * (d : ℝ) := by
      dsimp only [t]; nlinarith [log_seventeen_le_three]
    have ht_sq : t / (ℓ : ℝ) ≤ (2 * L) ^ 2 * ((d : ℝ) / ℓ) := by
      have h1 : t ≤ (2 * L) ^ 2 * (d : ℝ) := by nlinarith
      calc t / (ℓ : ℝ) ≤ ((2 * L) ^ 2 * (d : ℝ)) / ℓ :=
            div_le_div_of_nonneg_right h1 hℓ_pos.le
        _ = (2 * L) ^ 2 * ((d : ℝ) / ℓ) := by ring
    have hsqrt_t : Real.sqrt (t / ℓ) ≤ 2 * L * Real.sqrt ((d : ℝ) / ℓ) :=
      (Real.sqrt_le_sqrt ht_sq).trans_eq <| by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hlin_t : 2 * t / (ℓ : ℝ) ≤ 8 * (L * (d : ℝ) / ℓ) := by
      calc 2 * t / (ℓ : ℝ) ≤ 2 * (4 * L * (d : ℝ)) / ℓ :=
            div_le_div_of_nonneg_right (by linarith) hℓ_pos.le
        _ = 8 * (L * (d : ℝ) / ℓ) := by ring
    have hm13 : 13 * L * (d : ℝ) / ℓ = 13 * (L * (d : ℝ) / ℓ) := by ring
    have hld0 : 0 ≤ L * (d : ℝ) / ℓ := by positivity
    have hrad0 : 0 ≤ L * Real.sqrt ((d : ℝ) / ℓ) := by positivity
    dsimp only [τ, Bw]; linarith
  have hsub : {w | Bw < ‖M w‖} ⊆ ⋃ u ∈ N, {w | τ < |⟪u, (M w).toEuclideanLin u⟫|} := by
    intro w hw; rw [Set.mem_ofPred_eq] at hw
    by_contra hnot
    have hall : ∀ u ∈ (N : Set (EuclideanSpace ℝ (Fin d))), |⟪u, (M w).toEuclideanLin u⟫| ≤ τ := by
      intro u hu; by_contra hgt; exact hnot (Set.mem_biUnion hu (not_le.mp hgt))
    have hb := isHermitian_l2_opNorm_le_of_isCover_sphere (hM_herm w)
      (η := (1 / 8 : ℝ≥0)) (by norm_num) hNs hNcov (by positivity) hall
    rw [show (1 - 2 * ((1 / 8 : ℝ≥0) : ℝ))⁻¹ = (4 / 3 : ℝ) by norm_num] at hb
    linarith
  have h1_norm : ‖(1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have h1v : (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).toEuclideanLin v = v := by
      ext i; change ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) *ᵥ v.ofLp) i = v.ofLp i; simp
    change ‖(1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖; rw [h1v, one_mul]
  have hsqrt_ℓ : (ℓ : ℝ) * Real.sqrt (t / ℓ) = Real.sqrt ((ℓ : ℝ) * t) := by
    calc (ℓ : ℝ) * Real.sqrt (t / ℓ) = Real.sqrt ((ℓ : ℝ) ^ 2) * Real.sqrt (t / ℓ) := by
          rw [Real.sqrt_sq hℓ_pos.le]
      _ = Real.sqrt ((ℓ : ℝ) ^ 2 * (t / ℓ)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt ((ℓ : ℝ) * t) := by congr 1; field_simp [hℓ_pos.ne']
  have hsingle : ∀ u ∈ N,
      (stdGaussianNoiseMeasure ℓ d).real {w | τ < |⟪u, (M w).toEuclideanLin u⟫|} ≤
        2 * Real.exp (-t) := fun u huN ↦ by
    have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hNs huN)
    have hlaw := hasLaw_inner_unit_stdGaussian (ℓ := ℓ) hun
    have hup := hlaw.measureReal_inner_toEuclideanLin_gt_stdGaussian_le
      (S := (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) Matrix.PosSemidef.one ht0
    have hlow := hlaw.measureReal_inner_toEuclideanLin_lt_stdGaussian_le
      (S := (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) Matrix.PosSemidef.one ht0
    simp only [Matrix.trace_one, Fintype.card_fin, Matrix.mul_one] at hup hlow
    have hsplit : {w | τ < |⟪u, (M w).toEuclideanLin u⟫|} ⊆
        {w | (ℓ : ℝ) + 2 * Real.sqrt ((ℓ : ℝ) * t) +
          2 * ‖(1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)‖ * t <
          ⟪WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)),
            (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).toEuclideanLin
              (WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)))⟫} ∪
        {w | ⟪WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)),
          (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).toEuclideanLin
            (WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)))⟫ <
          (ℓ : ℝ) - 2 * Real.sqrt ((ℓ : ℝ) * t)} := by
      intro w hw
      rw [Set.mem_ofPred_eq, inner_isotropicCovErr_eq w hun, lt_abs] at hw
      rcases hw with hpos | hneg
      · left; rw [Set.mem_ofPred_eq]
        have h1 : 1 + τ < ((ℓ : ℝ)⁻¹) * ⟪WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)),
            (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).toEuclideanLin
              (WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)))⟫ := by linarith
        have h2 := mul_lt_mul_of_pos_left h1 hℓ_pos
        rw [← mul_assoc, mul_inv_cancel₀ hℓ_pos.ne', one_mul] at h2
        have hid : (ℓ : ℝ) * (1 + τ) = (ℓ : ℝ) + 2 * Real.sqrt ((ℓ : ℝ) * t) + 2 * t := by
          dsimp only [τ]
          calc (ℓ : ℝ) * (1 + (2 * Real.sqrt (t / ℓ) + 2 * t / ℓ))
              = (ℓ : ℝ) + 2 * ((ℓ : ℝ) * Real.sqrt (t / ℓ)) + (ℓ : ℝ) * (2 * t / ℓ) := by ring
            _ = (ℓ : ℝ) + 2 * Real.sqrt ((ℓ : ℝ) * t) + 2 * t := by
                rw [hsqrt_ℓ, mul_div_cancel₀ _ hℓ_pos.ne']
        nlinarith
      · right; rw [Set.mem_ofPred_eq]
        have h2t : 0 ≤ 2 * t / (ℓ : ℝ) := by positivity
        have h1 : ((ℓ : ℝ)⁻¹) * ⟪WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)),
            (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).toEuclideanLin
              (WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)))⟫ <
            1 - 2 * Real.sqrt (t / ℓ) := by dsimp only [τ] at hneg; linarith
        have h2 := mul_lt_mul_of_pos_left h1 hℓ_pos
        rw [← mul_assoc, mul_inv_cancel₀ hℓ_pos.ne', one_mul,
          mul_sub, mul_one, mul_left_comm, hsqrt_ℓ] at h2
        exact h2
    calc (stdGaussianNoiseMeasure ℓ d).real {w | τ < |⟪u, (M w).toEuclideanLin u⟫|}
        ≤ (stdGaussianNoiseMeasure ℓ d).real _ :=
          measureReal_mono hsplit (measure_ne_top _ _)
      _ ≤ _ + _ := measureReal_union_le _ _
      _ ≤ Real.exp (-t) + Real.exp (-t) := add_le_add hup hlow
      _ = 2 * Real.exp (-t) := by ring
  calc (stdGaussianNoiseMeasure ℓ d).real {w | Bw < ‖M w‖}
      ≤ (stdGaussianNoiseMeasure ℓ d).real
          (⋃ u ∈ N, {w | τ < |⟪u, (M w).toEuclideanLin u⟫|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ u ∈ N, (stdGaussianNoiseMeasure ℓ d).real {w | τ < |⟪u, (M w).toEuclideanLin u⟫|} :=
        prob_biUnion_finset_le (stdGaussianNoiseMeasure ℓ d) N _
    _ ≤ ∑ _ ∈ N, 2 * Real.exp (-t) := Finset.sum_le_sum hsingle
    _ = (N.card : ℝ) * (2 * Real.exp (-t)) := by simp
    _ ≤ Real.exp ((d : ℝ) * Real.log 17) * (2 * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_right hNcard' (by positivity)
    _ = 2 * Real.exp (-L) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp only [t]; ring
    _ = 2 / ((k : ℝ) * ℓ) := by
        dsimp only [L]; rw [Real.exp_neg, Real.exp_log hn_pos, div_eq_mul_inv]

/-- High-probability bound `≥ 1 - 5 / (k * ℓ)` for `empiricalGoodEvent` across all dimensions
`1 ≤ d` (`3 ≤ k * ℓ`, `1 / (k * ℓ) ≤ δ ≤ 1`). -/
theorem one_sub_div_le_measureReal_empiricalGoodEvent {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) (hn : 3 ≤ k * ℓ) {δ : ℝ} (hδ_low : 1 / ((k : ℝ) * ℓ) ≤ δ) (hδ1 : δ ≤ 1) :
    1 - 5 / ((k : ℝ) * ℓ) ≤
      (gaussianMarkovJointMeasure (k * ℓ) d δ).real (empiricalGoodEvent d k ℓ δ) := by
  let P := gaussianMarkovJointMeasure (k * ℓ) d δ
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have h1 := one_sub_div_le_measureReal_empiricalGainEvent (d := d) hk hℓ hn hδ_low hδ1
  have h2 := one_sub_div_le_measureReal_empiricalCrossEvent hk hℓ hd hn δ
  have h3 := one_sub_div_le_measureReal_empiricalNoiseEvent hk hℓ hd hn δ
  have hsub : (empiricalGoodEvent d k ℓ δ)ᶜ ⊆
      (empiricalGainEvent (d := d) k ℓ δ)ᶜ ∪
        ((empiricalCrossEvent d k ℓ)ᶜ ∪ (empiricalNoiseEvent d k ℓ)ᶜ) := by
    intro sz hsz
    rw [empiricalGoodEvent_def] at hsz
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hsz ⊢
    tauto
  have h1_meas : MeasurableSet (empiricalGainEvent (d := d) k ℓ δ) :=
    (.of_discrete : MeasurableSet
      {s | |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ| ≤
        5 * Real.log ((k : ℝ) * ℓ) * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ))}).preimage
      measurable_fst
  have h2_meas : MeasurableSet (empiricalCrossEvent d k ℓ) := measurableSet_cross_le _
  have h3_meas : MeasurableSet (empiricalNoiseEvent d k ℓ) := by
    refine measurableSet_le (measurable_norm.comp ?_) measurable_const
    refine (((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul ((ℓ : ℝ)⁻¹)).sub
      measurable_const)
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
    have hc (m : Fin d) : Measurable (fun sz : (Fin (k * ℓ + 1) → Bool) ×
        (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦ (blockNoiseAvg k ℓ sz.2 i).ofLp m) :=
      (EuclideanSpace.proj m).continuous.measurable.comp
        ((measurable_blockNoiseAvg i).comp measurable_snd)
    exact (hc r).mul (hc c)
  have hg_meas : MeasurableSet (empiricalGoodEvent d k ℓ δ) :=
    (h1_meas.inter h2_meas).inter h3_meas
  have hcompl_le : P.real (empiricalGoodEvent d k ℓ δ)ᶜ ≤
      P.real (empiricalGainEvent (d := d) k ℓ δ)ᶜ +
        (P.real (empiricalCrossEvent d k ℓ)ᶜ + P.real (empiricalNoiseEvent d k ℓ)ᶜ) :=
    (measureReal_mono hsub (measure_ne_top P _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [probReal_compl_eq_one_sub hg_meas, probReal_compl_eq_one_sub h1_meas,
    probReal_compl_eq_one_sub h2_meas, probReal_compl_eq_one_sub h3_meas] at hcompl_le
  have h5 : 2 / ((k : ℝ) * ℓ) + (1 / ((k : ℝ) * ℓ) + 2 / ((k : ℝ) * ℓ)) =
      5 / ((k : ℝ) * ℓ) := by ring
  dsimp only [P] at hcompl_le
  linarith

private lemma measureReal_paperGoodEvent_lt_of_params {n₀ : ℕ} (hn₀_pos : 0 < n₀)
    (hnum : 5 / ((1 : ℝ) * n₀) < (1 / 3 : ℝ) ^ 33) :
    (gaussianMarkovJointMeasure (1 * n₀) 1 (1 / 8)).real
        (paperGoodEvent 1 1 n₀ (1 / 8)) <
      1 - 5 / ((1 : ℝ) * n₀) := by
  have hn₀_real : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀_pos
  have htail_gauss : (1 / 3 : ℝ) ^ 33 ≤ (gaussianReal 0 1).real {r : ℝ | 7 < |r|} := by
    have hsub : Set.Ioo (7 : ℝ) 8 ⊆ {r : ℝ | 7 < |r|} := fun r hr ↦
      hr.1.trans_le (le_abs_self r)
    have hdens : ENNReal.ofReal ((1 / 3 : ℝ) ^ 33) ≤ gaussianReal 0 1 (Set.Ioo 7 8) := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ measurableSet_Ioo]
      have hlow : ∀ r ∈ Set.Ioo (7 : ℝ) 8,
          ENNReal.ofReal ((1 / 3 : ℝ) ^ 33) ≤ gaussianPDF 0 1 r := fun r hr ↦ by
        rw [gaussianPDF, ENNReal.ofReal_le_ofReal_iff (gaussianPDFReal_nonneg _ _ _)]
        rw [gaussianPDFReal]
        simp only [NNReal.coe_one, sub_zero, mul_one]
        have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
        have hinv_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)) hsqrt_le
        have hexp_ge : (1 / 3 : ℝ) ^ 32 ≤ Real.exp (-r ^ 2 / 2) := by
          have hr_sq : -(32 : ℝ) ≤ -r ^ 2 / 2 := by nlinarith [hr.1, hr.2]
          have he3 : Real.exp 1 ≤ 3 := lt_trans Real.exp_one_lt_d9 (by norm_num) |>.le
          have h1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he3
          have hpow : (1 / 3 : ℝ) ^ 32 ≤ Real.exp (-32) :=
            (pow_le_pow_left₀ (by norm_num) h1 32).trans_eq
              (by rw [← Real.exp_nat_mul]; norm_num)
          exact hpow.trans (Real.exp_le_exp.mpr hr_sq)
        calc (1 / 3 : ℝ) ^ 33 = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ 32 := by ring
          _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-r ^ 2 / 2) :=
              mul_le_mul hinv_ge hexp_ge (by positivity) (by positivity)
      calc ENNReal.ofReal ((1 / 3 : ℝ) ^ 33)
          = ENNReal.ofReal ((1 / 3 : ℝ) ^ 33) * volume (Set.Ioo (7 : ℝ) 8) := by
              rw [Real.volume_Ioo]; norm_num
        _ = ∫⁻ _ in Set.Ioo (7 : ℝ) 8, ENNReal.ofReal ((1 / 3 : ℝ) ^ 33) :=
              (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ r in Set.Ioo (7 : ℝ) 8, gaussianPDF 0 1 r :=
              setLIntegral_mono (measurable_gaussianPDF _ _) hlow
    have hreal_oo : (1 / 3 : ℝ) ^ 33 ≤ (gaussianReal 0 1).real (Set.Ioo 7 8) := by
      rw [Measure.real]
      exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
        (ENNReal.toReal_mono (measure_ne_top _ _) hdens)
    exact hreal_oo.trans (measureReal_mono hsub (measure_ne_top _ _))
  have hfiber : ∀ s : Fin (1 * n₀ + 1) → Bool,
      (1 / 3 : ℝ) ^ 33 ≤
        (stdGaussianNoiseMeasure (1 * n₀) 1).real (Prod.mk s ⁻¹' (paperCrossEvent 1 1 n₀)ᶜ) := by
    intro s
    let c : Fin n₀ → ℝ := fun i ↦ (Real.sqrt (n₀ : ℝ))⁻¹ * blockSignGain 1 n₀ s i
    have hc_gain : ∀ i : Fin n₀, (blockSignGain 1 n₀ s i) ^ 2 = 1 := fun i ↦ by
      rw [blockSignGain_def, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
      exact signVal_sq _
    have hc_sum : ∑ i : Fin n₀, c i ^ 2 = 1 := by
      simp only [c, mul_pow, hc_gain, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt hn₀_real.le]
      exact mul_inv_cancel₀ hn₀_real.ne'
    let sumC : (Fin n₀ → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
      fun w ↦ ∑ i : Fin n₀, c i • w i
    have hsumC_meas : Measurable sumC :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_smul (c i)
    let proj0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x.ofLp 0
    have hproj0_meas : Measurable proj0 := (EuclideanSpace.proj 0).continuous.measurable
    let φ : (Fin (1 * n₀) → EuclideanSpace ℝ (Fin 1)) → ℝ :=
      fun z ↦ proj0 (sumC (rescaleBlockNoise 1 n₀ z))
    have hφ_meas : Measurable φ :=
      hproj0_meas.comp (hsumC_meas.comp measurable_rescaleBlockNoise)
    have hφ_map : (stdGaussianNoiseMeasure (1 * n₀) 1).map φ = gaussianReal 0 1 := by
      have hmp := measurePreserving_rescaleBlockNoise (d := 1) (ℓ := n₀) zero_lt_one
      have hlaw := hasLaw_weightedSum_stdGaussian (d := 1) hc_sum
      have hp0 : (stdGaussian (EuclideanSpace ℝ (Fin 1))).map proj0 = gaussianReal 0 1 := by
        rw [← map_pi_eq_stdGaussian,
          Measure.map_map hproj0_meas (PiLp.continuous_toLp 2 _).measurable]
        exact (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
      have hcomp : φ = (proj0 ∘ sumC) ∘ rescaleBlockNoise 1 n₀ := rfl
      rw [hcomp, ← Measure.map_map (hproj0_meas.comp hsumC_meas) measurable_rescaleBlockNoise,
        hmp.map_eq, ← Measure.map_map hproj0_meas hsumC_meas, stdGaussianNoiseMeasure_def,
        hlaw.map_eq, hp0]
    have hpre_sub : φ ⁻¹' {r : ℝ | 7 < |r|} ⊆ Prod.mk s ⁻¹' (paperCrossEvent 1 1 n₀)ᶜ := by
      intro z hz
      rw [Set.mem_preimage, Set.mem_ofPred_eq] at hz
      simp only [Set.mem_preimage, Set.mem_compl_iff, paperCrossEvent_def, Set.mem_ofPred_eq,
        Nat.cast_one, one_mul, not_le]
      have hrescale1 : ∀ i : Fin n₀, rescaleBlockNoise 1 n₀ z i = blockNoiseAvg 1 n₀ z i :=
        fun i ↦ by simp [rescaleBlockNoise_def]
      have hnorm_1 : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x.ofLp 0| := fun x ↦ by
        have hsq : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
      have hφ_norm : |φ z| = Real.sqrt (n₀ : ℝ) *
          ‖((n₀ : ℝ)⁻¹) • ∑ i : Fin n₀, (blockSignGain 1 n₀ s i) • blockNoiseAvg 1 n₀ z i‖ := by
        change |proj0 (sumC (rescaleBlockNoise 1 n₀ z))| = _
        rw [show |proj0 (sumC (rescaleBlockNoise 1 n₀ z))| = ‖sumC (rescaleBlockNoise 1 n₀ z)‖
          from (hnorm_1 _).symm]
        have hvec : sumC (rescaleBlockNoise 1 n₀ z) =
            Real.sqrt (n₀ : ℝ) • (((n₀ : ℝ)⁻¹) •
              ∑ i : Fin n₀, (blockSignGain 1 n₀ s i) • blockNoiseAvg 1 n₀ z i) := by
          simp only [sumC, c, hrescale1, Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          have hsn : Real.sqrt (n₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn₀_real).ne'
          field_simp [hsn]
          rw [Real.sq_sqrt hn₀_real.le]
          ring
        rw [hvec, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [hφ_norm] at hz
      have hdiv := (div_lt_iff₀ (Real.sqrt_pos.mpr hn₀_real)).mpr (by linarith :
        7 < ‖((n₀ : ℝ)⁻¹) • ∑ i : Fin n₀, (blockSignGain 1 n₀ s i) • blockNoiseAvg 1 n₀ z i‖ *
          Real.sqrt (n₀ : ℝ))
      rwa [show 7 * Real.sqrt (1 / (n₀ : ℝ)) = 7 / Real.sqrt (n₀ : ℝ) by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring]
    have hmeas_open : MeasurableSet {r : ℝ | 7 < |r|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    calc (1 / 3 : ℝ) ^ 33 ≤ (gaussianReal 0 1).real {r : ℝ | 7 < |r|} := htail_gauss
      _ = (stdGaussianNoiseMeasure (1 * n₀) 1).real (φ ⁻¹' {r : ℝ | 7 < |r|}) := by
          rw [← hφ_map, map_measureReal_apply hφ_meas hmeas_open]
      _ ≤ _ := measureReal_mono hpre_sub (measure_ne_top _ _)
  let μ := markovSignMeasure (1 * n₀) (1 / 8)
  let ν := stdGaussianNoiseMeasure (1 * n₀) 1
  let P := gaussianMarkovJointMeasure (1 * n₀) 1 (1 / 8)
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hcross_meas : MeasurableSet (paperCrossEvent 1 1 n₀) := measurableSet_cross_le _
  have hcompl_ge : (1 / 3 : ℝ) ^ 33 ≤ P.real (paperCrossEvent 1 1 n₀)ᶜ := by
    have henn : ENNReal.ofReal ((1 / 3 : ℝ) ^ 33) ≤ P (paperCrossEvent 1 1 n₀)ᶜ := by
      dsimp only [P]
      rw [gaussianMarkovJointMeasure_def, Measure.prod_apply hcross_meas.compl, lintegral_fintype]
      calc ENNReal.ofReal ((1 / 3 : ℝ) ^ 33)
          = ENNReal.ofReal ((1 / 3 : ℝ) ^ 33) * ∑ s : Fin (1 * n₀ + 1) → Bool, μ {s} := by simp
        _ = ∑ s : Fin (1 * n₀ + 1) → Bool, ENNReal.ofReal ((1 / 3 : ℝ) ^ 33) * μ {s} :=
              Finset.mul_sum _ _ _
        _ ≤ ∑ s : Fin (1 * n₀ + 1) → Bool,
              ν (Prod.mk s ⁻¹' (paperCrossEvent 1 1 n₀)ᶜ) * μ {s} := by
              refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_left (?_ : ENNReal.ofReal _ ≤ ν _) _
              rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
              exact ENNReal.ofReal_le_ofReal (hfiber s)
    rw [Measure.real]
    exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top P _) henn)
  have hgood_le : P.real (paperGoodEvent 1 1 n₀ (1 / 8)) ≤ P.real (paperCrossEvent 1 1 n₀) := by
    refine measureReal_mono ?_ (measure_ne_top P _)
    rw [paperGoodEvent_def]
    exact fun _ h ↦ h.1.2
  rw [probReal_compl_eq_one_sub hcross_meas] at hcompl_ge
  dsimp only [P] at hgood_le hcompl_ge
  linarith

/-- Concrete small-dimension witness at `(n, d, k, ℓ, δ) = (10 ^ 17, 1, 1, 10 ^ 17, 1 / 8)` (where
`1 ≤ d ≤ n`, `1 / n ≤ δ ≤ 1 / 2`, and `8 * δ * k = 1`) showing that `paperGoodEvent` has
probability strictly below `1 - 5 / n` when `d = 1`. -/
theorem measureReal_paperGoodEvent_lt_small_dim :
    let n₀ : ℕ := 10 ^ 17
    (1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ n₀) ∧
    (1 / (n₀ : ℝ) ≤ (1 / 8 : ℝ) ∧ (1 / 8 : ℝ) ≤ 1 / 2) ∧
    (8 * (1 / 8 : ℝ) * (1 : ℕ) = 1) ∧
    (gaussianMarkovJointMeasure (1 * n₀) 1 (1 / 8)).real
        (paperGoodEvent 1 1 n₀ (1 / 8)) <
      1 - 5 / ((1 : ℝ) * n₀) := by
  intro n₀
  refine ⟨⟨le_rfl, by norm_num [n₀]⟩, ⟨by norm_num [n₀], by norm_num⟩, by norm_num,
    measureReal_paperGoodEvent_lt_of_params (by positivity) (by norm_num [n₀])⟩

/-- Negation of the unrestricted small-dimension probability bound for `paperGoodEvent`: the bound
`1 - 5 / (k * ℓ) ≤ P(paperGoodEvent d k ℓ δ)` fails without `2 * log(k * ℓ) ≤ d`, even when
`1 ≤ d ≤ k * ℓ`, `1 / (k * ℓ) ≤ δ ≤ 1 / 2`, and `8 * δ * k = 1`. -/
theorem not_lemma7_paperGoodEvent_small_dim :
    ¬ (∀ (d k ℓ : ℕ) (δ : ℝ), 0 < k → 0 < ℓ → 1 ≤ d → d ≤ k * ℓ →
        1 / ((k : ℝ) * ℓ) ≤ δ → δ ≤ 1 / 2 → 8 * δ * (k : ℝ) = 1 →
        1 - 5 / ((k : ℝ) * ℓ) ≤
          (gaussianMarkovJointMeasure (k * ℓ) d δ).real (paperGoodEvent d k ℓ δ)) := by
  intro hall
  obtain ⟨⟨hd1, hdn⟩, ⟨hδ_low, hδ_hi⟩, hkδ, hlt⟩ := measureReal_paperGoodEvent_lt_small_dim
  have hge := hall 1 1 (10 ^ 17) (1 / 8) zero_lt_one (by positivity) hd1
    (by simp) (by simpa using hδ_low) hδ_hi (by simp)
  linarith

end HighProbabilityConcentration

/-! ### 2. Eigenvalue and Eigenvector Perturbation Bounds -/

section SpectralPerturbation

/-- Spectral perturbation rate `ψ(n, d, δ, k)` (`n = k * ℓ`) evaluated at signal norm `r = ‖θ‖`. -/
noncomputable def psiRate (d k ℓ : ℕ) (δ r : ℝ) : ℝ :=
  2 * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)) * r ^ 2 +
    2 * Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) * r +
    13 * Real.sqrt ((d : ℝ) / (((k : ℝ) * ℓ) * k)) +
    10 * (d : ℝ) / ((k : ℝ) * ℓ)

lemma psiRate_def (d k ℓ : ℕ) (δ r : ℝ) :
    psiRate d k ℓ δ r =
      2 * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)) * r ^ 2 +
        2 * Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) * r +
        13 * Real.sqrt ((d : ℝ) / (((k : ℝ) * ℓ) * k)) +
        10 * (d : ℝ) / ((k : ℝ) * ℓ) := rfl

lemma psiRate_nonneg {d k ℓ : ℕ} {δ r : ℝ} (hr : 0 ≤ r) : 0 ≤ psiRate d k ℓ δ r := by
  rw [psiRate_def]; positivity

/-- Weyl's perturbation bound for `maxEigenval` of real symmetric matrices. -/
theorem abs_maxEigenval_sub_maxEigenval_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |maxEigenval A - maxEigenval B| ≤ ‖A - B‖ := by
  by_cases hd : 0 < d
  · rw [maxEigenval_eq_eigenvalues₀ hd hA, maxEigenval_eq_eigenvalues₀ hd hB]
    exact hA.abs_eigenvalues₀_sub_le_norm hB ⟨0, by simpa using hd⟩
  · rw [maxEigenval_eq_zero_of_not_pos hd, maxEigenval_eq_zero_of_not_pos hd, sub_self, abs_zero]
    exact norm_nonneg _

/-- Top eigenvalue of `popBlockCov k δ θ` in positive dimension:
`maxEigenval (popBlockCov k δ θ) = gainSecondMoment k δ * ‖θ‖ ^ 2 + k⁻¹`. -/
theorem maxEigenval_popBlockCov {d : ℕ} (hd : 0 < d) (k : ℕ) (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    maxEigenval (popBlockCov k δ θ) = gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [maxEigenval_eq_eigenvalues₀ hd (isHermitian_popBlockCov k δ θ)]
  by_cases hθ : θ = 0
  · subst hθ
    let e0 : Fin d → ℝ := (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)).ofLp
    have he0_norm : ∑ i : Fin d, ‖e0 i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
    have hpop_eq : popBlockCov k δ 0 = Matrix.spikedCovariance ((k : ℝ)⁻¹) 0 e0 := by
      rw [popBlockCov_def]; simp
    have hcongr : ∀ {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} (h : M₁ = M₂)
        (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
        h₁.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = h₂.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      intro M₁ M₂ h h₁ h₂; subst h; rfl
    rw [show (⟨0, by simpa using hd⟩ : Fin (Fintype.card (Fin d))) = ⟨0, Fintype.card_pos⟩ from rfl,
      hcongr hpop_eq (isHermitian_popBlockCov k δ 0) (Matrix.isHermitian_spikedCovariance _ _ _),
      Matrix.eigenvalues₀_spikedCovariance_zero ((k : ℝ)⁻¹) he0_norm le_rfl]
    simp
  · let v : Fin d → ℝ := (‖θ‖⁻¹ • θ).ofLp
    have hv_norm : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg θ),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hθ), one_pow]
    have hpop_eq : popBlockCov k δ θ =
        Matrix.spikedCovariance ((k : ℝ)⁻¹) (gainSecondMoment k δ * ‖θ‖ ^ 2) v := by
      rw [popBlockCov_def, ite_eq_right hθ]
    have hcongr : ∀ {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} (h : M₁ = M₂)
        (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
        h₁.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = h₂.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      intro M₁ M₂ h h₁ h₂; subst h; rfl
    rw [show (⟨0, by simpa using hd⟩ : Fin (Fintype.card (Fin d))) = ⟨0, Fintype.card_pos⟩ from rfl,
      hcongr hpop_eq (isHermitian_popBlockCov k δ θ) (Matrix.isHermitian_spikedCovariance _ _ _),
      Matrix.eigenvalues₀_spikedCovariance_zero ((k : ℝ)⁻¹) hv_norm
        (mul_nonneg (gainSecondMoment_nonneg k δ) (sq_nonneg _)),
      add_comm]

private lemma integrable_norm_blockNoiseAvg_sq {d k ℓ : ℕ} (hk : 0 < k) (δ : ℝ) (i : Fin ℓ) :
    Integrable (fun sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦
      ‖blockNoiseAvg k ℓ sz.2 i‖ ^ 2) (gaussianMarkovJointMeasure (k * ℓ) d δ) := by
  have hmp := measurePreserving_rescaleBlockNoise (d := d) (ℓ := ℓ) hk
  have hpt : ∀ sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)),
      ‖blockNoiseAvg k ℓ sz.2 i‖ ^ 2 =
        ((k : ℝ)⁻¹) * ‖rescaleBlockNoise k ℓ sz.2 i‖ ^ 2 := fun sz ↦ by
    rw [blockNoiseAvg_eq_inv_sqrt_smul hk sz.2 i, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  simp_rw [hpt]
  refine Integrable.const_mul ?_ _
  have hm_i : Measurable (fun z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      rescaleBlockNoise k ℓ z i) := (measurable_pi_apply i).comp measurable_rescaleBlockNoise
  have hmap_i : (stdGaussianNoiseMeasure (k * ℓ) d).map (fun z ↦ rescaleBlockNoise k ℓ z i) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    have hcomp : (fun z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦ rescaleBlockNoise k ℓ z i) =
        Function.eval i ∘ rescaleBlockNoise (d := d) k ℓ := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_rescaleBlockNoise,
      hmp.map_eq, stdGaussianNoiseMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin ℓ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) i).map_eq
  have hid_i : Integrable (fun z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      ‖rescaleBlockNoise k ℓ z i‖ ^ 2) (stdGaussianNoiseMeasure (k * ℓ) d) :=
    (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable hm_i.aemeasurable).mp
      (hmap_i ▸ (IsGaussian.memLp_two_id
        (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).integrable_norm_pow two_ne_zero)
  rw [gaussianMarkovJointMeasure_def]
  exact hid_i.comp_snd (markovSignMeasure (k * ℓ) δ)

private lemma integrable_norm_blockNoiseAvg {d k ℓ : ℕ} (hk : 0 < k) (δ : ℝ) (i : Fin ℓ) :
    Integrable (fun sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦
      ‖blockNoiseAvg k ℓ sz.2 i‖) (gaussianMarkovJointMeasure (k * ℓ) d δ) := by
  refine Integrable.mono' ((integrable_norm_blockNoiseAvg_sq hk δ i).add (integrable_const 1))
    (continuous_norm.measurable.comp
      ((measurable_blockNoiseAvg i).comp measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun sz ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (‖blockNoiseAvg k ℓ sz.2 i‖ - 1)]

lemma integrable_opNorm_empBlockCov_sub_popBlockCov {d k ℓ : ℕ} (hk : 0 < k) (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun sz ↦ ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖)
      (gaussianMarkovJointMeasure (k * ℓ) d δ) := by
  let P := gaussianMarkovJointMeasure (k * ℓ) d δ
  have hm_err : Measurable (fun sz : (Fin (k * ℓ + 1) → Bool) ×
      (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦
      ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖) :=
    measurable_norm.comp ((measurable_empBlockCov.comp (measurable_gaussianMarkovSample θ)).sub
      measurable_const)
  let dom : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun sz ↦ (1 + gainSecondMoment k δ) * ‖θ‖ ^ 2 +
      2 * ‖θ‖ * (((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, ‖blockNoiseAvg k ℓ sz.2 i‖) +
      (((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, ‖blockNoiseAvg k ℓ sz.2 i‖ ^ 2 +
        |(k : ℝ)⁻¹| * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖)
  have hdom_int : Integrable dom P :=
    (((integrable_const _).add
      (((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_norm_blockNoiseAvg hk δ i).const_mul _).const_mul _)).add
      (((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_norm_blockNoiseAvg_sq hk δ i).const_mul _).add (integrable_const _)))
  refine Integrable.mono' hdom_int hm_err.aestronglyMeasurable (ae_of_all _ fun sz ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (l2_opNorm_empBlockCov_sub_popBlockCov_le k ℓ δ θ sz).trans ?_
  have hg_le : |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) ^ 2 - gainSecondMoment k δ| ≤
      1 + gainSecondMoment k δ := by
    have hsum_le : ((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) ^ 2 ≤ 1 := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
      · simp
      · calc ((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) ^ 2
            ≤ ((ℓ : ℝ)⁻¹) * ∑ _ : Fin ℓ, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ ↦ blockSignGain_sq_le_one sz.1 i) (by positivity)
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hℓ_pos.ne')]
    have hsum_nn : 0 ≤ ((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hξ_nn := gainSecondMoment_nonneg k δ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hc_le : ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖ ≤
      ((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, ‖blockNoiseAvg k ℓ sz.2 i‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      (by positivity)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_blockSignGain_le_one sz.1 i)
  have hn_le : ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
      Matrix.vecMulVec (blockNoiseAvg k ℓ sz.2 i).ofLp (blockNoiseAvg k ℓ sz.2 i).ofLp -
        ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
      ((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, ‖blockNoiseAvg k ℓ sz.2 i‖ ^ 2 +
        |(k : ℝ)⁻¹| * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (by rw [norm_smul, Real.norm_eq_abs]))
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      (by positivity)
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_
    have hmul : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
        (Matrix.vecMulVec (blockNoiseAvg k ℓ sz.2 i).ofLp (blockNoiseAvg k ℓ sz.2 i).ofLp) v =
        (⟪blockNoiseAvg k ℓ sz.2 i, v⟫ : ℝ) • blockNoiseAvg k ℓ sz.2 i := by
      ext a
      change (Matrix.vecMulVec _ _ *ᵥ v.ofLp) a = _
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, PiLp.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, norm_smul, Real.norm_eq_abs]
    nlinarith [abs_real_inner_le_norm (blockNoiseAvg k ℓ sz.2 i) v, norm_nonneg v,
      norm_nonneg (blockNoiseAvg k ℓ sz.2 i)]
  dsimp only [dom]
  nlinarith [sq_nonneg ‖θ‖, norm_nonneg θ]

/-- Expected operator-norm deviation `E[‖empBlockCov - popBlockCov‖] ≤ psiRate d k ℓ δ ‖θ‖`. -/
theorem integral_opNorm_empBlockCov_sub_popBlockCov_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ sz, ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖
        ∂(gaussianMarkovJointMeasure (k * ℓ) d δ) ≤
      psiRate d k ℓ δ ‖θ‖ := by
  let P := gaussianMarkovJointMeasure (k * ℓ) d δ
  let g1 : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun sz ↦ |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) ^ 2 - gainSecondMoment k δ| *
      ‖θ‖ ^ 2
  let g2 : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun sz ↦ 2 * ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
      (blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖ * ‖θ‖
  let g3 : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun sz ↦ ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
      Matrix.vecMulVec (blockNoiseAvg k ℓ sz.2 i).ofLp (blockNoiseAvg k ℓ sz.2 i).ofLp -
        ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖
  have hg1_int : Integrable g1 P := by
    dsimp only [P, g1]; rw [gaussianMarkovJointMeasure_def]
    exact (Integrable.comp_fst
      (Integrable.of_finite (μ := markovSignMeasure (k * ℓ) δ)
        (f := fun s : Fin (k * ℓ + 1) → Bool ↦
          |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ|))
      (stdGaussianNoiseMeasure (k * ℓ) d)).mul_const (‖θ‖ ^ 2)
  have hg3_int : Integrable g3 P := by
    have h0 := integrable_opNorm_empBlockCov_sub_popBlockCov (d := d) (ℓ := ℓ) hk δ 0
    have heq : ∀ sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)),
        ‖empBlockCov k ℓ (gaussianMarkovSample 0 sz) - popBlockCov k δ 0‖ = g3 sz := fun sz ↦ by
      congr 1; ext a b
      simp [empBlockCov_def, popBlockCov_eq_vecMulVec, blockSampleAvg_gaussianMarkovSample]
    simp_rw [heq] at h0; exact h0
  have hcross_int : Integrable (fun sz : (Fin (k * ℓ + 1) → Bool) ×
      (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦
      ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
        (blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖) P := by
    refine Integrable.mono'
      ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_norm_blockNoiseAvg hk δ i).const_mul ((ℓ : ℝ)⁻¹))
      (measurable_norm.comp ((Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_blockSignGain k ℓ i).comp measurable_fst).smul
          ((measurable_blockNoiseAvg i).comp measurable_snd)).const_smul
            ((ℓ : ℝ)⁻¹))).aestronglyMeasurable
      (ae_of_all _ fun sz ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      (by positivity)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_blockSignGain_le_one sz.1 i)
  have hg2_int : Integrable g2 P := (hcross_int.const_mul 2).mul_const ‖θ‖
  have h12_int : Integrable (fun sz ↦ g1 sz + g2 sz) P := hg1_int.add hg2_int
  have hdom_int : Integrable (fun sz ↦ g1 sz + g2 sz + g3 sz) P := h12_int.add hg3_int
  have hmono := integral_mono (integrable_opNorm_empBlockCov_sub_popBlockCov hk δ θ) hdom_int
    (fun sz ↦ l2_opNorm_empBlockCov_sub_popBlockCov_le k ℓ δ θ sz)
  rw [integral_add h12_int hg3_int, integral_add hg1_int hg2_int] at hmono
  have hi1 : ∫ sz, g1 sz ∂P ≤
      2 * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)) * ‖θ‖ ^ 2 := by
    have heq : ∫ sz, g1 sz ∂P =
        (∫ s, |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ|
          ∂(markovSignMeasure (k * ℓ) δ)) * ‖θ‖ ^ 2 := by
      dsimp only [P, g1]
      rw [integral_mul_const, gaussianMarkovJointMeasure_def]
      congr 1
      let f1 : (Fin (k * ℓ + 1) → Bool) → ℝ := fun s ↦
        |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ|
      have hfst : markovSignMeasure (k * ℓ) δ =
          ((markovSignMeasure (k * ℓ) δ).prod (stdGaussianNoiseMeasure (k * ℓ) d)).map Prod.fst :=
        by rw [Measure.map_fst_prod, measure_univ, one_smul]
      change (∫ sz, f1 sz.1 ∂((markovSignMeasure (k * ℓ) δ).prod
          (stdGaussianNoiseMeasure (k * ℓ) d))) =
        ∫ s, f1 s ∂(markovSignMeasure (k * ℓ) δ)
      conv_rhs => rw [hfst]
      exact (integral_map
        (μ := (markovSignMeasure (k * ℓ) δ).prod (stdGaussianNoiseMeasure (k * ℓ) d))
        measurable_fst.aemeasurable
        (Measurable.aestronglyMeasurable (.of_discrete : Measurable f1))).symm
    rw [heq]
    exact mul_le_mul_of_nonneg_right (integral_abs_empGain_sub_le hk hℓ hδ0 hδ1) (sq_nonneg _)
  have hi2 : ∫ sz, g2 sz ∂P ≤
      2 * Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) * ‖θ‖ := by
    have heq : ∫ sz, g2 sz ∂P =
        2 * (∫ sz, ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
          (blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖ ∂P) * ‖θ‖ := by
      dsimp only [g2]; rw [integral_mul_const, integral_const_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (integral_norm_empCross_le hk hℓ δ) zero_le_two) (norm_nonneg θ)
  have hi3 : ∫ sz, g3 sz ∂P ≤
      13 * Real.sqrt ((d : ℝ) / (((k : ℝ) * ℓ) * k)) + 10 * (d : ℝ) / ((k : ℝ) * ℓ) := by
    have heq : ∫ sz, g3 sz ∂P =
        ∫ z, ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
          Matrix.vecMulVec (blockNoiseAvg k ℓ z i).ofLp (blockNoiseAvg k ℓ z i).ofLp -
            ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖
          ∂(stdGaussianNoiseMeasure (k * ℓ) d) := by
      dsimp only [P, g3]; rw [gaussianMarkovJointMeasure_def]
      have hsnd : stdGaussianNoiseMeasure (k * ℓ) d =
          ((markovSignMeasure (k * ℓ) δ).prod (stdGaussianNoiseMeasure (k * ℓ) d)).map Prod.snd :=
        by rw [Measure.map_snd_prod, measure_univ, one_smul]
      conv_rhs => rw [hsnd]
      have hm_z : Measurable (fun z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
          ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
            Matrix.vecMulVec (blockNoiseAvg k ℓ z i).ofLp (blockNoiseAvg k ℓ z i).ofLp -
              ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖) := by
        refine measurable_norm.comp (((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul
          ((ℓ : ℝ)⁻¹)).sub measurable_const)
        refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
        have hc (m : Fin d) : Measurable (fun z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
            (blockNoiseAvg k ℓ z i).ofLp m) :=
          (EuclideanSpace.proj m).continuous.measurable.comp (measurable_blockNoiseAvg i)
        exact (hc r).mul (hc c)
      exact (integral_map measurable_snd.aemeasurable hm_z.aestronglyMeasurable).symm
    rw [heq]
    exact integral_opNorm_empNoise_sub_le hk hℓ hd
  rw [psiRate_def]
  exact hmono.trans ((add_le_add (add_le_add hi1 hi2) hi3).trans_eq (by ring))

/-- Expected top-eigenvalue error bound:
`∫ x, |maxEigenval (empBlockCov k ℓ x) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + k⁻¹)| ≤ psiRate`. -/
theorem integral_abs_maxEigenval_empBlockCov_sub_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, |maxEigenval (empBlockCov k ℓ x) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)|
        ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) ≤
      psiRate d k ℓ δ ‖θ‖ := by
  have hm : Measurable (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      |maxEigenval (empBlockCov k ℓ x) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)|) :=
    continuous_abs.measurable.comp
      ((measurable_maxEigenval.comp measurable_empBlockCov).sub measurable_const)
  rw [gaussianMarkovMeasure_def,
    integral_map (measurable_gaussianMarkovSample θ).aemeasurable hm.aestronglyMeasurable]
  have hpt : ∀ sz, |maxEigenval (empBlockCov k ℓ (gaussianMarkovSample θ sz)) -
      (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| ≤
      ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖ := fun sz ↦ by
    rw [← maxEigenval_popBlockCov hd k δ θ]
    exact abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov k ℓ _)
      (isHermitian_popBlockCov k δ θ)
  have hint_err := integrable_opNorm_empBlockCov_sub_popBlockCov (ℓ := ℓ) hk δ θ
  refine (integral_mono ?_ hint_err hpt).trans
    (integral_opNorm_empBlockCov_sub_popBlockCov_le hk hℓ hd hδ0 hδ1 θ)
  exact Integrable.mono' hint_err
    (hm.comp (measurable_gaussianMarkovSample θ)).aestronglyMeasurable
    (ae_of_all _ fun sz ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt sz)

private lemma integral_map_le_const_mul_of_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {φ : α → β} {f : β → ℝ} {g : α → ℝ} {c B : ℝ}
    (hφ : Measurable φ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hg : Integrable g μ)
    (hc : 0 ≤ c) (hpt : ∀ a, f (φ a) ≤ c * g a) (hB : ∫ a, g a ∂μ ≤ B) :
    ∫ b, f b ∂(μ.map φ) ≤ c * B := by
  rw [integral_map hφ.aemeasurable hf.aestronglyMeasurable]
  have hf_int : Integrable (fun a ↦ f (φ a)) μ :=
    Integrable.mono' (hg.const_mul c) (hf.comp hφ).aestronglyMeasurable
      (ae_of_all _ fun a ↦ by rw [Real.norm_of_nonneg (hf0 _)]; exact hpt a)
  have h1 := integral_mono hf_int (hg.const_mul c) hpt
  rw [integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hB hc)

/-- Expected top-eigenvector `signLoss` bound when `8 * δ * k ≤ 1` and `θ ≠ 0`:
`∫ x, signLoss (maxEigenvec (empBlockCov k ℓ x)) (‖θ‖⁻¹ • θ) ≤ 8 * psiRate / ‖θ‖ ^ 2`. -/
theorem integral_signLoss_maxEigenvec_empBlockCov_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hkδ : 8 * δ * (k : ℝ) ≤ 1)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0) :
    ∫ x, signLoss (maxEigenvec (empBlockCov k ℓ x)) (‖θ‖⁻¹ • θ)
        ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) ≤
      8 * psiRate d k ℓ δ ‖θ‖ / ‖θ‖ ^ 2 := by
  have hξ_half : 1 / 2 ≤ gainSecondMoment k δ := half_le_gainSecondMoment hk hδ0 hδ1 hkδ
  have hξ_pos : 0 < gainSecondMoment k δ := by linarith
  have hθ_sq : 0 < ‖θ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hθ)
  have hden : (1 / 2 : ℝ) * ‖θ‖ ^ 2 ≤ gainSecondMoment k δ * ‖θ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hξ_half hθ_sq.le
  have hhalf_pos : 0 < (1 / 2 : ℝ) * ‖θ‖ ^ 2 := by positivity
  have hreal_step : ∀ r : ℝ, 0 ≤ r →
      4 * r / (gainSecondMoment k δ * ‖θ‖ ^ 2) ≤ (8 / ‖θ‖ ^ 2) * r := fun r hr ↦
    (div_le_div_of_nonneg_left (by linarith) hhalf_pos hden).trans_eq (by ring)
  have hf_meas : Measurable (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      signLoss (maxEigenvec (empBlockCov k ℓ x)) (‖θ‖⁻¹ • θ)) := by
    simp only [signLoss_def]
    have h1 : Measurable (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
        maxEigenvec (empBlockCov k ℓ x)) :=
      measurable_maxEigenvec.comp measurable_empBlockCov
    exact (measurable_norm.comp (h1.sub measurable_const)).min
      (measurable_norm.comp (h1.add measurable_const))
  have hpt : ∀ sz, signLoss (maxEigenvec (empBlockCov k ℓ (gaussianMarkovSample θ sz)))
      (‖θ‖⁻¹ • θ) ≤
      (8 / ‖θ‖ ^ 2) * ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖ :=
    fun sz ↦
      (signLoss_maxEigenvec_popBlockCov_le (k := k) hd δ hθ hξ_pos
        (isHermitian_empBlockCov k ℓ (gaussianMarkovSample θ sz))).trans
        (hreal_step _ (norm_nonneg _))
  have hring : (8 / ‖θ‖ ^ 2) * psiRate d k ℓ δ ‖θ‖ = 8 * psiRate d k ℓ δ ‖θ‖ / ‖θ‖ ^ 2 := by ring
  rw [gaussianMarkovMeasure_def, ← hring]
  exact integral_map_le_const_mul_of_le (measurable_gaussianMarkovSample θ) hf_meas
    (fun _ ↦ signLoss_nonneg _ _) (integrable_opNorm_empBlockCov_sub_popBlockCov (ℓ := ℓ) hk δ θ)
    (by positivity) hpt (integral_opNorm_empBlockCov_sub_popBlockCov_le hk hℓ hd hδ0 hδ1 θ)

/-- Deterministic `7 * log(k * ℓ) * psiRate` operator-norm bound on `paperGoodEvent`. -/
theorem opNorm_empBlockCov_sub_popBlockCov_le_of_paperGoodEvent {d k ℓ : ℕ} (hn : 3 ≤ k * ℓ)
    {δ : ℝ} (θ : EuclideanSpace ℝ (Fin d))
    {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ paperGoodEvent d k ℓ δ) :
    ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖ ≤
      7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖ := by
  obtain ⟨⟨hg, hc⟩, hnoise⟩ := hsz
  rw [paperGainEvent_def, Set.mem_ofPred_eq] at hg
  rw [paperCrossEvent_def, Set.mem_ofPred_eq] at hc
  rw [paperNoiseEvent_def, Set.mem_ofPred_eq] at hnoise
  have hL1 : 1 ≤ Real.log ((k : ℝ) * ℓ) := by exact_mod_cast one_le_log_of_three_le hn
  set L : ℝ := Real.log ((k : ℝ) * ℓ)
  have hsqrt_L : Real.sqrt L ≤ L :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hg' : |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) ^ 2 - gainSecondMoment k δ| ≤
      14 * L * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)) := by
    have hsplit : Real.sqrt (δ * (k : ℝ) ^ 2 * L / ((k : ℝ) * ℓ)) =
        Real.sqrt L * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)) := by
      rw [show δ * (k : ℝ) ^ 2 * L / ((k : ℝ) * ℓ) =
        L * (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)) by ring, Real.sqrt_mul (by linarith)]
    rw [hsplit] at hg
    have hs0 : 0 ≤ Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)) := Real.sqrt_nonneg _
    nlinarith
  have hcomm_nk : ((k : ℝ) * ((k : ℝ) * ℓ)) = (((k : ℝ) * ℓ) * k) := by ring
  rw [hcomm_nk] at hnoise
  refine (l2_opNorm_empBlockCov_sub_popBlockCov_le k ℓ δ θ sz).trans ?_
  rw [psiRate_def]
  have hs1 : 0 ≤ Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)) * ‖θ‖ ^ 2 := by positivity
  have hs2 : 0 ≤ Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) * ‖θ‖ := by positivity
  have hs3 : 0 ≤ Real.sqrt ((d : ℝ) / (((k : ℝ) * ℓ) * k)) := Real.sqrt_nonneg _
  have hs4 : 0 ≤ (d : ℝ) / ((k : ℝ) * ℓ) := by positivity
  have hm4 : 4 * (d : ℝ) / ((k : ℝ) * ℓ) = 4 * ((d : ℝ) / ((k : ℝ) * ℓ)) := mul_div_assoc _ _ _
  have hm10 : 10 * (d : ℝ) / ((k : ℝ) * ℓ) = 10 * ((d : ℝ) / ((k : ℝ) * ℓ)) := mul_div_assoc _ _ _
  nlinarith [sq_nonneg ‖θ‖, norm_nonneg θ]

/-- Deterministic `7 * log(k * ℓ) * psiRate` operator-norm bound on `empiricalGoodEvent`. -/
theorem opNorm_empBlockCov_sub_popBlockCov_le_of_empiricalGoodEvent {d k ℓ : ℕ} (hn : 3 ≤ k * ℓ)
    {δ : ℝ} (θ : EuclideanSpace ℝ (Fin d))
    {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ empiricalGoodEvent d k ℓ δ) :
    ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖ ≤
      7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖ := by
  obtain ⟨⟨hg, hc⟩, hnoise⟩ := hsz
  rw [empiricalGainEvent_def, Set.mem_ofPred_eq] at hg
  rw [empiricalCrossEvent_def, Set.mem_ofPred_eq] at hc
  rw [empiricalNoiseEvent_def, Set.mem_ofPred_eq] at hnoise
  have hL1 : 1 ≤ Real.log ((k : ℝ) * ℓ) := by exact_mod_cast one_le_log_of_three_le hn
  set L : ℝ := Real.log ((k : ℝ) * ℓ)
  have hcomm_nk : ((k : ℝ) * ((k : ℝ) * ℓ)) = (((k : ℝ) * ℓ) * k) := by ring
  rw [hcomm_nk] at hnoise
  refine (l2_opNorm_empBlockCov_sub_popBlockCov_le k ℓ δ θ sz).trans ?_
  rw [psiRate_def]
  have hs1 : 0 ≤ Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)) * ‖θ‖ ^ 2 := by positivity
  have hs2 : 0 ≤ Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) * ‖θ‖ := by positivity
  have hs3 : 0 ≤ Real.sqrt ((d : ℝ) / (((k : ℝ) * ℓ) * k)) := Real.sqrt_nonneg _
  have hs4 : 0 ≤ (d : ℝ) / ((k : ℝ) * ℓ) := by positivity
  have hm13 : 13 * L * (d : ℝ) / ((k : ℝ) * ℓ) = 13 * L * ((d : ℝ) / ((k : ℝ) * ℓ)) :=
    mul_div_assoc _ _ _
  have hm10 : 10 * (d : ℝ) / ((k : ℝ) * ℓ) = 10 * ((d : ℝ) / ((k : ℝ) * ℓ)) := mul_div_assoc _ _ _
  nlinarith [sq_nonneg ‖θ‖, norm_nonneg θ]

/-- Deterministic eigenvalue bound on `paperGoodEvent`. -/
theorem abs_maxEigenval_empBlockCov_sub_le_of_paperGoodEvent {d k ℓ : ℕ} (hd : 1 ≤ d)
    (hn : 3 ≤ k * ℓ) {δ : ℝ} (θ : EuclideanSpace ℝ (Fin d))
    {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ paperGoodEvent d k ℓ δ) :
    |maxEigenval (empBlockCov k ℓ (gaussianMarkovSample θ sz)) -
        (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| ≤
      7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖ := by
  rw [← maxEigenval_popBlockCov hd k δ θ]
  exact (abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov k ℓ _)
    (isHermitian_popBlockCov k δ θ)).trans
    (opNorm_empBlockCov_sub_popBlockCov_le_of_paperGoodEvent hn θ hsz)

/-- Deterministic eigenvalue bound on `empiricalGoodEvent`. -/
theorem abs_maxEigenval_empBlockCov_sub_le_of_empiricalGoodEvent {d k ℓ : ℕ} (hd : 1 ≤ d)
    (hn : 3 ≤ k * ℓ) {δ : ℝ} (θ : EuclideanSpace ℝ (Fin d))
    {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ empiricalGoodEvent d k ℓ δ) :
    |maxEigenval (empBlockCov k ℓ (gaussianMarkovSample θ sz)) -
        (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| ≤
      7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖ := by
  rw [← maxEigenval_popBlockCov hd k δ θ]
  exact (abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov k ℓ _)
    (isHermitian_popBlockCov k δ θ)).trans
    (opNorm_empBlockCov_sub_popBlockCov_le_of_empiricalGoodEvent hn θ hsz)

/-- Deterministic eigenvector `signLoss` bound on `paperGoodEvent`. -/
theorem signLoss_maxEigenvec_empBlockCov_le_of_paperGoodEvent {d k ℓ : ℕ} (hk : 0 < k)
    (hd : 1 ≤ d) (hn : 3 ≤ k * ℓ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hkδ : 8 * δ * (k : ℝ) ≤ 1) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0)
    {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ paperGoodEvent d k ℓ δ) :
    signLoss (maxEigenvec (empBlockCov k ℓ (gaussianMarkovSample θ sz))) (‖θ‖⁻¹ • θ) ≤
      8 * (7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖) / ‖θ‖ ^ 2 := by
  have hξ_half : 1 / 2 ≤ gainSecondMoment k δ := half_le_gainSecondMoment hk hδ0 hδ1 hkδ
  have hdk := signLoss_maxEigenvec_popBlockCov_le (k := k) hd δ hθ (by linarith)
    (isHermitian_empBlockCov k ℓ (gaussianMarkovSample θ sz))
  have hθ_sq : 0 < ‖θ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hθ)
  calc signLoss (maxEigenvec (empBlockCov k ℓ (gaussianMarkovSample θ sz))) (‖θ‖⁻¹ • θ)
      ≤ 4 * ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖ /
          ((1 / 2 : ℝ) * ‖θ‖ ^ 2) :=
        hdk.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hξ_half hθ_sq.le))
    _ = 8 * ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖ / ‖θ‖ ^ 2 := by ring
    _ ≤ 8 * (7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖) / ‖θ‖ ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (opNorm_empBlockCov_sub_popBlockCov_le_of_paperGoodEvent hn θ hsz) (by norm_num))
          hθ_sq.le

/-- Deterministic eigenvector `signLoss` bound on `empiricalGoodEvent`. -/
theorem signLoss_maxEigenvec_empBlockCov_le_of_empiricalGoodEvent {d k ℓ : ℕ} (hk : 0 < k)
    (hd : 1 ≤ d) (hn : 3 ≤ k * ℓ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hkδ : 8 * δ * (k : ℝ) ≤ 1) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0)
    {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ empiricalGoodEvent d k ℓ δ) :
    signLoss (maxEigenvec (empBlockCov k ℓ (gaussianMarkovSample θ sz))) (‖θ‖⁻¹ • θ) ≤
      8 * (7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖) / ‖θ‖ ^ 2 := by
  have hξ_half : 1 / 2 ≤ gainSecondMoment k δ := half_le_gainSecondMoment hk hδ0 hδ1 hkδ
  have hdk := signLoss_maxEigenvec_popBlockCov_le (k := k) hd δ hθ (by linarith)
    (isHermitian_empBlockCov k ℓ (gaussianMarkovSample θ sz))
  have hθ_sq : 0 < ‖θ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hθ)
  calc signLoss (maxEigenvec (empBlockCov k ℓ (gaussianMarkovSample θ sz))) (‖θ‖⁻¹ • θ)
      ≤ 4 * ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖ /
          ((1 / 2 : ℝ) * ‖θ‖ ^ 2) :=
        hdk.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hξ_half hθ_sq.le))
    _ = 8 * ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖ / ‖θ‖ ^ 2 := by ring
    _ ≤ 8 * (7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖) / ‖θ‖ ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (opNorm_empBlockCov_sub_popBlockCov_le_of_empiricalGoodEvent hn θ hsz) (by norm_num))
          hθ_sq.le

end SpectralPerturbation

end Papers.arxiv_2206_02455

