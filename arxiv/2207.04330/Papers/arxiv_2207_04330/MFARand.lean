module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Sharayu Moharir, Gauri
   Joshi, "Multi-Model Federated Learning with Provable Guarantees", arXiv:2207.04330 (v6),
   https://arxiv.org/abs/2207.04330. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04330.MFARandStep

import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Probability.StochasticApproximation.BatchSampling
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Convergence of MFA-Rand (Theorem 1)

One-round squared-error contraction, `O(1 / (t + γ))` mean-squared error recursion, and Theorem 1
(`thm1`, `thm1_max`) for Multi-FedAvg-Random (MFA-Rand) in Bhuyan, Moharir, and Joshi,
"Multi-Model Federated Learning with Provable Guarantees" (`arXiv:2207.04330v6`, Section 4 and
Appendix A.2), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_04330.mfaRand_round_sq_contraction`,
  `Papers.arxiv_2207_04330.mfaRandWeight_norm_sub_sq_le`:
  one-round squared-error contraction and `O(1 / (t + γ))` mean-squared error bound (`eqn11`).
* `Papers.arxiv_2207_04330.thm1`, `Papers.arxiv_2207_04330.thm1_max`:
  `O(1 / √(t + γ))` convergence rate for `Δ_{MFA-Rand}^(m)(t)` (`samplepaper.tex:337-343, 352`).

## Source correspondence

* `samplepaper.tex` (`arXiv:2207.04330v6`), Section 4 (`thm1`) and Appendix A.2 (`eqn11`–`eqn16`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_04330

/-! ### One-round MFA-Rand contraction and Theorem 1 -/

section Theorem1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integral_randRoundMeasure_batches {M K calN E sVal : ℕ} (hs : sVal ≤ calN)
    (f : (Fin (M * K) → Fin E → MiniBatch calN sVal) → ℝ) :
    ∫ o : RandRoundOutcome M K calN E sVal, f o.batches ∂randRoundMeasure M K calN E sVal =
      (Fintype.card (Fin (M * K) → Fin E → MiniBatch calN sVal) : ℝ)⁻¹ *
        ∑ b : Fin (M * K) → Fin E → MiniBatch calN sVal, f b := by
  have : Nonempty (RandRoundOutcome M K calN E sVal) := nonempty_randRoundOutcome hs
  rw [randRoundMeasure_def, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
  rw [← (randRoundOutcomeEquiv M K calN E sVal).symm.sum_comp
    (fun o : RandRoundOutcome M K calN E sVal ↦ f o.batches)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, randRoundOutcomeEquiv_symm_apply]
  have hcard : Fintype.card (RandRoundOutcome M K calN E sVal) =
      Fintype.card (Equiv.Perm (Fin (M * K))) *
        (Fintype.card (Equiv.Perm (Fin M)) *
          Fintype.card (Fin (M * K) → Fin E → MiniBatch calN sVal)) := by
    rw [Fintype.card_congr (randRoundOutcomeEquiv M K calN E sVal),
      Fintype.card_prod, Fintype.card_prod]
  rw [hcard]
  push_cast
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 : (Fintype.card (Equiv.Perm (Fin M)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- One-round squared-error contraction of MFA-Rand on `randRoundMeasure`. -/
theorem mfaRand_round_sq_contraction [Nontrivial H] {M K calN E sVal : ℕ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hs1 : 1 ≤ sVal) (hsN : sVal ≤ calN)
    {μ L : ℝ} {fSample : Fin M → Fin (M * K) → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample)
    (m : Fin M) {G : Fin M → ℝ}
    {β₁ β₂ : Fin M → ℝ} (hper : HasPerSampleGradBound β₁ β₂ gradSample)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / (4 * L)) (wInit : H)
    (hG : ∀ (k : Fin (M * K)) (ξ : Fin E → MiniBatch calN sVal) (q : Fin E),
      HasBoundedStochGradAt gradSample m k sVal (G m)
        (localSDGIter gradSample m k η (localBatchAt (fun j ↦ (ξ j).1)) wInit q.1)) :
    let wNext : RandRoundOutcome M K calN E sVal → H := fun o ↦
      (K : ℝ)⁻¹ • ∑ k ∈ subsetOfPerm o.perm (o.matchPerm m),
        localSDGIter gradSample m k η (localBatchAt (fun p ↦ (o.batches k p).1)) wInit E
    let S_E : ℝ := ∑ p ∈ Finset.range E, (1 - η * μ) ^ p
    ∫ o : RandRoundOutcome M K calN E sVal,
        ‖wNext o - globalMinimizer fSample m‖ ^ 2 ∂randRoundMeasure M K calN E sVal ≤
      (1 - η * μ) ^ E * ‖wInit - globalMinimizer fSample m‖ ^ 2 +
        η ^ 2 * (S_E * mfaRandB (M * K) E L (heterogeneityGap fSample m)
          (β₁ m) (β₂ m) (G m) + mfaRandC M (M * K) E (G m)) := by
  intro wNext S_E
  have hN : 1 ≤ M * K := Nat.mul_pos hM hK
  have hμpos : 0 < μ := hconv.pos
  have hLpos : 0 < L := hsmooth.pos
  have hμL : μ ≤ L :=
    (hconv.strongConvexOn m ⟨0, hN⟩).le_of_hasLipschitzGrad (hsmooth.hasLipschitzGrad m ⟨0, hN⟩)
  have hημ : η * μ ≤ 1 := by
    have h1 : η ≤ 1 / (4 * μ) :=
      hηL.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have h2 := mul_le_mul_of_nonneg_right h1 hμpos.le
    rw [one_div_mul_eq_div, div_mul_cancel_right₀ hμpos.ne'] at h2
    linarith
  let wStar : H := globalMinimizer fSample m
  let v : (Fin (M * K) → Fin E → MiniBatch calN sVal) → Fin (M * K) → H := fun b k ↦
    localSDGIter gradSample m k η (localBatchAt (fun p ↦ (b k p).1)) wInit E
  let vbar : (Fin (M * K) → Fin E → MiniBatch calN sVal) → H := fun b ↦
    ProbabilityTheory.miniBatchAvg (v b) Finset.univ
  have hwNext_eq : ∀ o : RandRoundOutcome M K calN E sVal,
      wNext o = ProbabilityTheory.miniBatchAvg (v o.batches) (subsetOfPerm o.perm (o.matchPerm m))
        :=
    fun o ↦ by
      dsimp only [wNext, v]
      rw [ProbabilityTheory.miniBatchAvg_def, card_subsetOfPerm]
  have hvbar_eq : ∀ b, vbar b = ((M * K : ℕ) : ℝ)⁻¹ • ∑ k : Fin (M * K), v b k := fun b ↦ by
    dsimp only [vbar]
    rw [ProbabilityTheory.miniBatchAvg_def, Finset.card_univ, Fintype.card_fin]
  have hcross : ∫ o : RandRoundOutcome M K calN E sVal,
      ⟪wNext o - vbar o.batches, vbar o.batches - wStar⟫ ∂randRoundMeasure M K calN E sVal = 0 := by
    have : Nonempty (RandRoundOutcome M K calN E sVal) := nonempty_randRoundOutcome hsN
    rw [randRoundMeasure_def, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [← (randRoundOutcomeEquiv M K calN E sVal).symm.sum_comp
      (fun o : RandRoundOutcome M K calN E sVal ↦
        ⟪wNext o - vbar o.batches, vbar o.batches - wStar⟫)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, randRoundOutcomeEquiv_symm_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [← sum_inner]
    have hzero : ∑ σ : Equiv.Perm (Fin (M * K)),
        (wNext ⟨σ, x, b⟩ - vbar b) = 0 := by
      have hcard : (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have havg := perm_subsetOfPerm_miniBatchAvg_eq hM hK (x m) (v b)
      have hmul := congrArg (fun u : H ↦ (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ) • u) havg
      rw [smul_smul, mul_inv_cancel₀ hcard, one_smul] at hmul
      simp_rw [hwNext_eq]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ]
      exact sub_eq_zero.mpr hmul
    rw [hzero, inner_zero_left]
  have hsplit_int : ∫ o : RandRoundOutcome M K calN E sVal,
        ‖wNext o - wStar‖ ^ 2 ∂randRoundMeasure M K calN E sVal =
      (∫ o : RandRoundOutcome M K calN E sVal,
          ‖wNext o - vbar o.batches‖ ^ 2 ∂randRoundMeasure M K calN E sVal) +
        ∫ o : RandRoundOutcome M K calN E sVal,
          ‖vbar o.batches - wStar‖ ^ 2 ∂randRoundMeasure M K calN E sVal := by
    have : Nonempty (RandRoundOutcome M K calN E sVal) := nonempty_randRoundOutcome hsN
    have : IsProbabilityMeasure (randRoundMeasure M K calN E sVal) :=
      isProbabilityMeasure_randRoundMeasure hsN
    have hexp : ∀ o : RandRoundOutcome M K calN E sVal,
        ‖wNext o - wStar‖ ^ 2 = ‖wNext o - vbar o.batches‖ ^ 2 +
          2 * ⟪wNext o - vbar o.batches, vbar o.batches - wStar⟫ +
          ‖vbar o.batches - wStar‖ ^ 2 := fun o ↦ by
      have hadd : wNext o - wStar = (wNext o - vbar o.batches) + (vbar o.batches - wStar) := by
        abel
      rw [hadd, norm_add_sq_real]
    have hi1 : Integrable (fun o : RandRoundOutcome M K calN E sVal ↦
        ‖wNext o - vbar o.batches‖ ^ 2) (randRoundMeasure M K calN E sVal) :=
      Integrable.of_finite
    have hi2 : Integrable (fun o : RandRoundOutcome M K calN E sVal ↦
        2 * ⟪wNext o - vbar o.batches, vbar o.batches - wStar⟫)
        (randRoundMeasure M K calN E sVal) :=
      Integrable.of_finite
    have hi12 : Integrable (fun o : RandRoundOutcome M K calN E sVal ↦
        ‖wNext o - vbar o.batches‖ ^ 2 +
          2 * ⟪wNext o - vbar o.batches, vbar o.batches - wStar⟫)
        (randRoundMeasure M K calN E sVal) :=
      hi1.add hi2
    have hi3 : Integrable (fun o : RandRoundOutcome M K calN E sVal ↦
        ‖vbar o.batches - wStar‖ ^ 2) (randRoundMeasure M K calN E sVal) :=
      Integrable.of_finite
    simp_rw [hexp]
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, hcross,
      mul_zero, add_zero]
  have hC_bd : ∫ o : RandRoundOutcome M K calN E sVal,
      ‖wNext o - vbar o.batches‖ ^ 2 ∂randRoundMeasure M K calN E sVal ≤
      η ^ 2 * mfaRandC M (M * K) E (G m) := by
    let u : (Fin (M * K) → Fin E → MiniBatch calN sVal) → Fin (M * K) → H := fun b k ↦
      v b k - wInit
    have hu_eq : ∀ o : RandRoundOutcome M K calN E sVal,
        wNext o - vbar o.batches =
          ProbabilityTheory.miniBatchAvg (u o.batches) (subsetOfPerm o.perm (o.matchPerm m)) -
            ProbabilityTheory.miniBatchAvg (u o.batches) Finset.univ := fun o ↦ by
      have hS_ne : (subsetOfPerm o.perm (o.matchPerm m)).Nonempty := by
        rw [← Finset.card_pos, card_subsetOfPerm]
        exact hK
      have hU_ne : (Finset.univ : Finset (Fin (M * K))).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
      dsimp only [u]
      simp_rw [hwNext_eq, vbar, ProbabilityTheory.miniBatchAvg_sub,
        ProbabilityTheory.miniBatchAvg_const hS_ne wInit,
        ProbabilityTheory.miniBatchAvg_const hU_ne wInit, sub_sub_sub_cancel_right]
    simp_rw [hu_eq]
    have hvar := integral_randRoundMeasure_subset_var_le hM hK hsN m u
    have hbd_u : ∫ o : RandRoundOutcome M K calN E sVal,
        ((M * K : ℝ)⁻¹ * ∑ k : Fin (M * K), ‖u o.batches k‖ ^ 2)
        ∂randRoundMeasure M K calN E sVal ≤
        η ^ 2 * (E : ℝ) ^ 2 * (G m) ^ 2 := by
      rw [integral_randRoundMeasure_batches hsN
        (fun b ↦ (M * K : ℝ)⁻¹ * ∑ k : Fin (M * K), ‖u b k‖ ^ 2)]
      rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
      calc
        (M * K : ℝ)⁻¹ * ∑ k : Fin (M * K),
            (Fintype.card (Fin (M * K) → Fin E → MiniBatch calN sVal) : ℝ)⁻¹ *
              ∑ b, ‖u b k‖ ^ 2
          ≤ (M * K : ℝ)⁻¹ * ∑ _k : Fin (M * K), (η ^ 2 * (E : ℝ) ^ 2 * (G m) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
              exact avg_localSDGIter_sub_init_sq_le hsN gradSample m η wInit k (hG k) le_rfl
        _ = η ^ 2 * (E : ℝ) ^ 2 * (G m) ^ 2 := by
              have hNne : (M : ℝ) * (K : ℝ) ≠ 0 :=
                mul_ne_zero (Nat.cast_pos.mpr hM).ne' (Nat.cast_pos.mpr hK).ne'
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
    have hcoeff_nn : 0 ≤ ((M : ℝ) - 1) / ((M * K : ℝ) - 1) := by
      have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have h2 : (1 : ℝ) ≤ M * K := by exact_mod_cast hN
      exact div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    refine hvar.trans ?_
    calc
      ((M : ℝ) - 1) / ((M * K : ℝ) - 1) *
          ∫ o, (M * K : ℝ)⁻¹ * ∑ k : Fin (M * K), ‖u o.batches k‖ ^ 2
          ∂randRoundMeasure M K calN E sVal
        ≤ ((M : ℝ) - 1) / ((M * K : ℝ) - 1) * (η ^ 2 * (E : ℝ) ^ 2 * (G m) ^ 2) :=
            mul_le_mul_of_nonneg_left hbd_u hcoeff_nn
      _ = η ^ 2 * mfaRandC M (M * K) E (G m) := by
            rw [mfaRandC_apply]
            push_cast
            ring
  have hB_bd : ∫ o : RandRoundOutcome M K calN E sVal,
      ‖vbar o.batches - wStar‖ ^ 2 ∂randRoundMeasure M K calN E sVal ≤
      (1 - η * μ) ^ E * ‖wInit - wStar‖ ^ 2 +
        η ^ 2 * S_E * mfaRandB (M * K) E L (heterogeneityGap fSample m) (β₁ m) (β₂ m) (G m) := by
    rw [integral_randRoundMeasure_batches hsN (fun b ↦ ‖vbar b - wStar‖ ^ 2)]
    simp_rw [hvbar_eq]
    exact avg_local_round_batches_sq_le hN hs1 hsN hconv hsmooth m hper hη0 hηL hημ wInit hG
  rw [hsplit_int]
  linarith

omit [CompleteSpace H] in
private lemma integrable_mfaRandSeq_norm_pow {M K calN E : ℕ} {s : ℕ → ℕ}
    (hsN : ∀ t : ℕ, s t ≤ calN)
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (η : ℕ → ℝ) (w₀ : Fin M → H) (m : Fin M) (wStar : H) (r : ℕ) (p : ℕ) :
    Integrable (fun ω : RandTraj M K calN E s ↦
        ‖mfaRandSeq gradSample η w₀ r ω m - wStar‖ ^ p)
      (randTrajMeasure M K calN E s) := by
  have : ∀ t : ℕ, IsProbabilityMeasure (randRoundMeasure M K calN E (s t)) :=
    fun t ↦ isProbabilityMeasure_randRoundMeasure (hsN t)
  have : IsProbabilityMeasure (randTrajMeasure M K calN E s) :=
    isProbabilityMeasure_randTrajMeasure hsN
  let X : RandTraj M K calN E s → Π i : Fin r, RandRoundOutcome M K calN E (s i.1) :=
    fun ω i ↦ ω i.1
  let φ : (Π i : Fin r, RandRoundOutcome M K calN E (s i.1)) → ℝ := fun x ↦
    ‖mfaRandPrefixSeq gradSample η w₀ r x m - wStar‖ ^ p
  have hX_meas : Measurable X := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hcomp : (fun ω : RandTraj M K calN E s ↦
      ‖mfaRandSeq gradSample η w₀ r ω m - wStar‖ ^ p) = φ ∘ X := by
    ext ω
    simp only [Function.comp_apply, φ, X, mfaRandSeq_def]
  rw [hcomp]
  refine Integrable.of_bound (hφ_meas.comp hX_meas).aestronglyMeasurable (∑ x, |φ x|) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, Function.comp_apply]
  exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (φ x)) (Finset.mem_univ (X ω))

/-- Mean-squared error bound `E‖w_t - w_*‖^2 ≤ ν / (t + γ)` for MFA-Rand (`eqn11`). -/
theorem mfaRandWeight_norm_sub_sq_le [Nontrivial H] {M K calN E : ℕ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hE : 1 ≤ E)
    {s : ℕ → ℕ} (hs1 : ∀ r : ℕ, 1 ≤ s r) (hsN : ∀ r : ℕ, s r ≤ calN)
    {μ L : ℝ} {fSample : Fin M → Fin (M * K) → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample)
    {G : Fin M → ℝ}
    {β₁ β₂ : Fin M → ℝ} (hper : HasPerSampleGradBound β₁ β₂ gradSample)
    {β γ : ℝ} (hβ : 1 / μ < β) (hγ : 4 * L * β - 1 < γ)
    (w₀ : Fin M → H)
    (hG : ∀ (r : ℕ) (m : Fin M) (k : Fin (M * K))
      (pref : Π i : Fin r, RandRoundOutcome M K calN E (s i.1))
      (ξ : Fin E → MiniBatch calN (s r)) (q : Fin E),
      HasBoundedStochGradAt gradSample m k (s r) (G m)
        (localSDGIter gradSample m k (mfaRandStepsize β γ (r + 1))
          (localBatchAt (fun j ↦ (ξ j).1))
          (mfaRandPrefixSeq gradSample (mfaRandStepsize β γ) w₀ r pref m) q.1))
    (m : Fin M) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω : RandTraj M K calN E s,
        ‖mfaRandWeight gradSample (mfaRandStepsize β γ) w₀ t ω m -
          globalMinimizer fSample m‖ ^ 2 ∂randTrajMeasure M K calN E s ≤
      mfaRandNu M (M * K) E μ L β γ (heterogeneityGap fSample m)
        (β₁ m) (β₂ m) (G m)
        (∫ ω : RandTraj M K calN E s,
          ‖mfaRandWeight gradSample (mfaRandStepsize β γ) w₀ 1 ω m -
            globalMinimizer fSample m‖ ^ 2 ∂randTrajMeasure M K calN E s) /
        ((t : ℝ) + γ) := by
  let ηSeq := mfaRandStepsize β γ
  let wStar := globalMinimizer fSample m
  let P := randTrajMeasure M K calN E s
  let B := mfaRandB (M * K) E L (heterogeneityGap fSample m) (β₁ m) (β₂ m) (G m)
  let C := mfaRandC M (M * K) E (G m)
  let initSq := ∫ ω : RandTraj M K calN E s,
    ‖mfaRandWeight gradSample ηSeq w₀ 1 ω m - wStar‖ ^ 2 ∂P
  let ν := mfaRandNu M (M * K) E μ L β γ (heterogeneityGap fSample m)
    (β₁ m) (β₂ m) (G m) initSq
  have hN : 1 ≤ M * K := Nat.mul_pos hM hK
  have hμpos : 0 < μ := hconv.pos
  have hLpos : 0 < L := hsmooth.pos
  have hμL : μ ≤ L :=
    (hconv.strongConvexOn m ⟨0, hN⟩).le_of_hasLipschitzGrad (hsmooth.hasLipschitzGrad m ⟨0, hN⟩)
  have hβpos : 0 < β := lt_trans (one_div_pos.mpr hμpos) hβ
  have hβμ : 0 < β * μ - 1 := by
    have := (div_lt_iff₀ hμpos).mp hβ
    linarith
  have h1γ : 0 < 1 + γ := by
    have : 0 < 4 * L * β := by positivity
    linarith
  have hB_nn : 0 ≤ B :=
    mfaRandB_nonneg (M * K) E hLpos.le (heterogeneityGap_nonneg hconv hsmooth m)
      (hper.coeff_bounds m).1 (le_trans zero_le_one (hper.coeff_bounds m).2) (G m)
  have hC_nn : 0 ≤ C := mfaRandC_nonneg E hM (Nat.le_mul_of_pos_right M hK) (G m)
  have hinit_nn : 0 ≤ initSq := integral_nonneg fun _ ↦ sq_nonneg _
  have hν_nn : 0 ≤ ν := mfaRandNu_nonneg M (M * K) E μ L β γ _ (β₁ m) (β₂ m) (G m)
    hinit_nn h1γ.le
  have hν_left : β ^ 2 * (B + C) ≤ (β * μ - 1) * ν := by
    have hle : β ^ 2 * (B + C) / (β * μ - 1) ≤ ν := by
      dsimp only [ν]
      rw [mfaRandNu_apply]
      exact le_max_left _ _
    have hmul := (div_le_iff₀ hβμ).mp hle
    linarith
  have hν_right : initSq * (1 + γ) ≤ ν := by
    dsimp only [ν]
    rw [mfaRandNu_apply]
    exact le_max_right _ _
  have hseq : ∀ r : ℕ,
      ∫ ω : RandTraj M K calN E s, ‖mfaRandSeq gradSample ηSeq w₀ r ω m - wStar‖ ^ 2 ∂P ≤
        ν / (((r + 1 : ℕ) : ℝ) + γ) := by
    intro r
    induction r with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one]
      have hinit_eq :
          ∫ ω : RandTraj M K calN E s, ‖mfaRandSeq gradSample ηSeq w₀ 0 ω m - wStar‖ ^ 2 ∂P =
            initSq := by
        simp only [initSq, mfaRandWeight_def]
      rw [hinit_eq]
      exact (le_div_iff₀ h1γ).mpr hν_right
    | succ r ih =>
      have : IsProbabilityMeasure P := isProbabilityMeasure_randTrajMeasure hsN
      have hη0 : 0 < ηSeq (r + 1) :=
        mfaRandStepsize_pos hμpos hLpos hβ hγ (Nat.succ_pos r)
      have hηL : ηSeq (r + 1) ≤ 1 / (4 * L) :=
        mfaRandStepsize_le_inv_four_mul_L hμpos hLpos hβ hγ (Nat.succ_pos r)
      have hημ : ηSeq (r + 1) * μ ≤ 1 := by
        have h1 : ηSeq (r + 1) ≤ 1 / (4 * μ) :=
          hηL.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
        have h2 := mul_le_mul_of_nonneg_right h1 hμpos.le
        rw [one_div_mul_eq_div, div_mul_cancel_right₀ hμpos.ne'] at h2
        linarith
      let η : ℝ := ηSeq (r + 1)
      let x : ℝ := η * μ
      let S_E : ℝ := ∑ p ∈ Finset.range E, (1 - x) ^ p
      let fStep : (Fin M → H) → RandRoundOutcome M K calN E (s r) → ℝ := fun w o ↦
        ‖(K : ℝ)⁻¹ • ∑ k ∈ subsetOfPerm o.perm (o.matchPerm m),
          localSDGIter gradSample m k η (localBatchAt (fun p ↦ (o.batches k p).1)) (w m) E -
            wStar‖ ^ 2
      have hfub := integral_randTrajMeasure_step hsN gradSample ηSeq w₀ r fStep
      have hlhs : ∫ ω, ‖mfaRandSeq gradSample ηSeq w₀ (r + 1) ω m - wStar‖ ^ 2 ∂P =
          ∫ ω, fStep (mfaRandSeq gradSample ηSeq w₀ r ω) (ω r) ∂P := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp only [fStep, mfaRandSeq_succ, η]
      have hround : ∀ ω : RandTraj M K calN E s,
          ∫ o : RandRoundOutcome M K calN E (s r),
            fStep (mfaRandSeq gradSample ηSeq w₀ r ω) o ∂randRoundMeasure M K calN E (s r) ≤
          (1 - x) ^ E * ‖mfaRandSeq gradSample ηSeq w₀ r ω m - wStar‖ ^ 2 +
            η ^ 2 * (S_E * B + C) := fun ω ↦
        mfaRand_round_sq_contraction hM hK (hs1 r) (hsN r) hconv hsmooth m
          hper hη0 hηL (mfaRandSeq gradSample ηSeq w₀ r ω m)
          (fun k ξ q ↦ by simpa only [mfaRandSeq_def] using hG r m k (fun i ↦ ω i.1) ξ q)
      have hint_sq := integrable_mfaRandSeq_norm_pow (E := E) hsN gradSample ηSeq w₀ m wStar r 2
      have hint_lhs : Integrable (fun ω : RandTraj M K calN E s ↦
          ∫ o : RandRoundOutcome M K calN E (s r),
            fStep (mfaRandSeq gradSample ηSeq w₀ r ω) o ∂randRoundMeasure M K calN E (s r)) P := by
        let X : RandTraj M K calN E s → Π i : Fin r, RandRoundOutcome M K calN E (s i.1) :=
          fun ω i ↦ ω i.1
        have hX_meas : Measurable X := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
        let ψ : (Π i : Fin r, RandRoundOutcome M K calN E (s i.1)) → ℝ := fun pref ↦
          ∫ o, fStep (mfaRandPrefixSeq gradSample ηSeq w₀ r pref) o
            ∂randRoundMeasure M K calN E (s r)
        have hcomp : (fun ω : RandTraj M K calN E s ↦
            ∫ o : RandRoundOutcome M K calN E (s r),
              fStep (mfaRandSeq gradSample ηSeq w₀ r ω) o ∂randRoundMeasure M K calN E (s r)) =
            ψ ∘ X := by
          ext ω
          simp only [Function.comp_apply, ψ, X, mfaRandSeq_def]
        rw [hcomp]
        refine Integrable.of_bound
          ((measurable_of_countable ψ).comp hX_meas).aestronglyMeasurable (∑ pref, |ψ pref|) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, Function.comp_apply]
        exact Finset.single_le_sum (fun pref _ ↦ abs_nonneg (ψ pref)) (Finset.mem_univ (X ω))
      have hint_rhs : Integrable (fun ω : RandTraj M K calN E s ↦
          (1 - x) ^ E * ‖mfaRandSeq gradSample ηSeq w₀ r ω m - wStar‖ ^ 2 +
            η ^ 2 * (S_E * B + C)) P :=
        (hint_sq.const_mul _).add (integrable_const _)
      have hmono := integral_mono hint_lhs hint_rhs hround
      rw [integral_add (hint_sq.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
      rw [hlhs, hfub]
      have h1x_nn : 0 ≤ (1 - x) ^ E := pow_nonneg (sub_nonneg.mpr hημ) E
      have hstep_ih : (1 - x) ^ E *
            ∫ ω, ‖mfaRandSeq gradSample ηSeq w₀ r ω m - wStar‖ ^ 2 ∂P +
            η ^ 2 * (S_E * B + C) ≤
          (1 - x) ^ E * (ν / (((r + 1 : ℕ) : ℝ) + γ)) + η ^ 2 * (S_E * B + C) := by
        linarith [mul_le_mul_of_nonneg_left ih h1x_nn]
      refine hmono.trans (hstep_ih.trans ?_)
      let u : ℝ := ((r + 1 : ℕ) : ℝ) + γ
      have hu_pos : 0 < u := by
        have hr1 : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
        dsimp only [u]
        linarith
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hη_eq : η = β / u := by
        dsimp only [η, ηSeq, u]
        rw [mfaRandStepsize_apply]
      have hx_eq : x = (β * μ) / u := by
        dsimp only [x]
        rw [hη_eq]
        ring
      have hgeom : 1 - (1 - x) ^ E = x * S_E := by
        have hgs := geom_sum_mul (1 - x) E
        dsimp only [S_E]
        linarith
      have h1x_pow : (1 - x) ^ E = (u - S_E * (β * μ)) / u := by
        have h1 : (1 - x) ^ E = 1 - x * S_E := by linarith
        rw [h1, hx_eq]
        field_simp
      have hS_ge : 1 ≤ S_E := by
        have h0mem : 0 ∈ Finset.range E := Finset.mem_range.mpr hE
        have hsingle := Finset.single_le_sum
          (fun p _ ↦ pow_nonneg (sub_nonneg.mpr hημ) p) h0mem
        simpa using hsingle
      have hdiff_nn : 0 ≤ (S_E * (β * μ) - 1) * ν - β ^ 2 * (S_E * B + C) := by
        have hid : (S_E * (β * μ) - 1) * ν = S_E * ((β * μ - 1) * ν) + (S_E - 1) * ν := by ring
        have h1 : S_E * (β ^ 2 * (B + C)) ≤ S_E * ((β * μ - 1) * ν) :=
          mul_le_mul_of_nonneg_left hν_left (by linarith)
        have h2 : 0 ≤ (S_E - 1) * ν := mul_nonneg (sub_nonneg.mpr hS_ge) hν_nn
        have h3 : β ^ 2 * (S_E * B + C) ≤ S_E * (β ^ 2 * (B + C)) := by
          have hC : C ≤ S_E * C := le_mul_of_one_le_left hC_nn hS_ge
          nlinarith [sq_nonneg β]
        linarith
      have hfrac : (u - 1) * ν / u ^ 2 ≤ ν / (u + 1) := by
        have hu1 : 0 < u + 1 := by linarith
        rw [div_le_div_iff₀ (sq_pos_of_pos hu_pos) hu1]
        nlinarith
      have halg : (1 - x) ^ E * (ν / u) + η ^ 2 * (S_E * B + C) =
          (u - 1) * ν / u ^ 2 -
            ((S_E * (β * μ) - 1) * ν - β ^ 2 * (S_E * B + C)) / u ^ 2 := by
        rw [h1x_pow, hη_eq]
        field_simp
        ring
      have hdrop : 0 ≤ ((S_E * (β * μ) - 1) * ν - β ^ 2 * (S_E * B + C)) / u ^ 2 :=
        div_nonneg hdiff_nn (sq_nonneg u)
      have hu_succ : u + 1 = ((r + 1 + 1 : ℕ) : ℝ) + γ := by
        dsimp only [u]
        push_cast
        ring
      rw [← hu_succ]
      linarith
  have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel ht
  have h10 : (1 - 1 : ℕ) = 0 := rfl
  dsimp only [ηSeq, wStar, P, initSq, ν] at hseq
  simpa only [mfaRandWeight_def, ht1, h10] using hseq (t - 1)

/-- **Theorem 1 (`thm1`, `samplepaper.tex:337-343`):** under Assumptions 1–4 and decaying
stepsize `η_t = β / (t + γ)` with `β > 1 / μ` and `γ > 4 * L * β - 1`, for all `M ≥ 1`, `E ≥ 1`,
and `t ≥ 1`, MFA-Rand satisfies `Δ_{MFA-Rand}^(m)(t) ≤ √ν / √(t + γ)`. -/
theorem thm1 {M K calN E : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hE : 1 ≤ E)
    {s : ℕ → ℕ} (hs1 : ∀ r : ℕ, 1 ≤ s r) (hsN : ∀ r : ℕ, s r ≤ calN)
    {μ L : ℝ} {fSample : Fin M → Fin (M * K) → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample)
    {G : Fin M → ℝ}
    {β₁ β₂ : Fin M → ℝ} (hper : HasPerSampleGradBound β₁ β₂ gradSample)
    {β γ : ℝ} (hβ : 1 / μ < β) (hγ : 4 * L * β - 1 < γ)
    (w₀ : Fin M → H)
    (hG : ∀ (r : ℕ) (m : Fin M) (k : Fin (M * K))
      (pref : Π i : Fin r, RandRoundOutcome M K calN E (s i.1))
      (ξ : Fin E → MiniBatch calN (s r)) (q : Fin E),
      HasBoundedStochGradAt gradSample m k (s r) (G m)
        (localSDGIter gradSample m k (mfaRandStepsize β γ (r + 1))
          (localBatchAt (fun j ↦ (ξ j).1))
          (mfaRandPrefixSeq gradSample (mfaRandStepsize β γ) w₀ r pref m) q.1))
    (m : Fin M) {t : ℕ} (ht : 1 ≤ t) :
    perfMetric (randTrajMeasure M K calN E s)
        (mfaRandWeight gradSample (mfaRandStepsize β γ) w₀)
        (globalMinimizer fSample) m t ≤
      Real.sqrt (mfaRandNu M (M * K) E μ L β γ (heterogeneityGap fSample m)
        (β₁ m) (β₂ m) (G m)
        (∫ ω : RandTraj M K calN E s,
          ‖mfaRandWeight gradSample (mfaRandStepsize β γ) w₀ 1 ω m -
            globalMinimizer fSample m‖ ^ 2 ∂randTrajMeasure M K calN E s)) /
        Real.sqrt ((t : ℝ) + γ) := by
  by_cases hsub : Subsingleton H
  · have hzero : perfMetric (randTrajMeasure M K calN E s)
        (mfaRandWeight gradSample (mfaRandStepsize β γ) w₀)
        (globalMinimizer fSample) m t = 0 := by
      rw [perfMetric_def]
      have hfun : ∀ ω : RandTraj M K calN E s,
          ‖mfaRandWeight gradSample (mfaRandStepsize β γ) w₀ t ω m -
            globalMinimizer fSample m‖ = 0 := fun ω ↦ by
        rw [Subsingleton.elim (mfaRandWeight gradSample (mfaRandStepsize β γ) w₀ t ω m)
          (globalMinimizer fSample m), sub_self, norm_zero]
      simp_rw [hfun, integral_zero]
    rw [hzero]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    have : IsProbabilityMeasure (randTrajMeasure M K calN E s) :=
      isProbabilityMeasure_randTrajMeasure hsN
    let ηSeq := mfaRandStepsize β γ
    let wStar := globalMinimizer fSample m
    let P := randTrajMeasure M K calN E s
    let f : RandTraj M K calN E s → ℝ := fun ω ↦ ‖mfaRandWeight gradSample ηSeq w₀ t ω m - wStar‖
    have hf_int : Integrable f P := by
      simpa only [f, mfaRandWeight_def, pow_one] using
        integrable_mfaRandSeq_norm_pow hsN gradSample ηSeq w₀ m wStar (t - 1) 1
    have hf2_int : Integrable (fun ω ↦ f ω ^ 2) P := by
      simpa only [f, mfaRandWeight_def] using
        integrable_mfaRandSeq_norm_pow hsN gradSample ηSeq w₀ m wStar (t - 1) 2
    let c : ℝ := ∫ ω, f ω ∂P
    have hvar_nn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp_var : ∫ ω, (f ω - c) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - c ^ 2 := by
      have hexp : ∀ ω, (f ω - c) ^ 2 = f ω ^ 2 - 2 * c * f ω + c ^ 2 := fun ω ↦ by ring
      have hsub_int : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) P :=
        hf2_int.sub (hf_int.const_mul (2 * c))
      simp_rw [hexp]
      rw [integral_add hsub_int (integrable_const _),
        integral_sub hf2_int (hf_int.const_mul (2 * c)), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      change (∫ ω, f ω ^ 2 ∂P) - 2 * c * c + c ^ 2 = (∫ ω, f ω ^ 2 ∂P) - c ^ 2
      ring
    have hcs : c ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by linarith
    have hms := mfaRandWeight_norm_sub_sq_le hM hK hE hs1 hsN hconv hsmooth hper hβ hγ w₀ hG m ht
    have hle_sq : c ^ 2 ≤ mfaRandNu M (M * K) E μ L β γ (heterogeneityGap fSample m)
        (β₁ m) (β₂ m) (G m)
        (∫ ω, ‖mfaRandWeight gradSample ηSeq w₀ 1 ω m - wStar‖ ^ 2 ∂P) / ((t : ℝ) + γ) :=
      hcs.trans hms
    have hperf_nn : 0 ≤ c := integral_nonneg fun _ ↦ norm_nonneg _
    have hsqrt := Real.sqrt_le_sqrt hle_sq
    rw [Real.sqrt_sq hperf_nn, Real.sqrt_div (by
      have hμpos : 0 < μ := hconv.pos
      have hLpos : 0 < L := hsmooth.pos
      have hβpos : 0 < β := lt_trans (one_div_pos.mpr hμpos) hβ
      have h1γ : 0 ≤ 1 + γ := by
        have : 0 < 4 * L * β := by positivity
        linarith
      exact mfaRandNu_nonneg M (M * K) E μ L β γ _ (β₁ m) (β₂ m) (G m)
        (integral_nonneg fun _ ↦ sq_nonneg _) h1γ)] at hsqrt
    rw [perfMetric_def]
    exact hsqrt

/-- **Theorem 1 (`thm1`, `samplepaper.tex:337-343, 352`):** uniform-across-models form replacing
`β₁ m` and `β₂ m` by `β₁Max = sup_m β₁ m` and `β₂Max = sup_m β₂ m`. -/
theorem thm1_max {M K calN E : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hE : 1 ≤ E)
    {s : ℕ → ℕ} (hs1 : ∀ r : ℕ, 1 ≤ s r) (hsN : ∀ r : ℕ, s r ≤ calN)
    {μ L : ℝ} {fSample : Fin M → Fin (M * K) → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample)
    {G : Fin M → ℝ}
    {β₁ β₂ : Fin M → ℝ} (hper : HasPerSampleGradBound β₁ β₂ gradSample)
    {β γ : ℝ} (hβ : 1 / μ < β) (hγ : 4 * L * β - 1 < γ)
    (w₀ : Fin M → H)
    (hG : ∀ (r : ℕ) (m : Fin M) (k : Fin (M * K))
      (pref : Π i : Fin r, RandRoundOutcome M K calN E (s i.1))
      (ξ : Fin E → MiniBatch calN (s r)) (q : Fin E),
      HasBoundedStochGradAt gradSample m k (s r) (G m)
        (localSDGIter gradSample m k (mfaRandStepsize β γ (r + 1))
          (localBatchAt (fun j ↦ (ξ j).1))
          (mfaRandPrefixSeq gradSample (mfaRandStepsize β γ) w₀ r pref m) q.1))
    (m : Fin M) {t : ℕ} (ht : 1 ≤ t) :
    let hne : (Finset.univ : Finset (Fin M)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
    let β₁Max : ℝ := Finset.univ.sup' hne β₁
    let β₂Max : ℝ := Finset.univ.sup' hne β₂
    perfMetric (randTrajMeasure M K calN E s)
        (mfaRandWeight gradSample (mfaRandStepsize β γ) w₀)
        (globalMinimizer fSample) m t ≤
      Real.sqrt (mfaRandNu M (M * K) E μ L β γ (heterogeneityGap fSample m)
        β₁Max β₂Max (G m)
        (∫ ω : RandTraj M K calN E s,
          ‖mfaRandWeight gradSample (mfaRandStepsize β γ) w₀ 1 ω m -
            globalMinimizer fSample m‖ ^ 2 ∂randTrajMeasure M K calN E s)) /
        Real.sqrt ((t : ℝ) + γ) := by
  intro hne β₁Max β₂Max
  have hbase := thm1 hM hK hE hs1 hsN hconv hsmooth hper hβ hγ w₀ hG m ht
  have hβμ : 1 < β * μ := by
    have := (div_lt_iff₀ hconv.pos).mp hβ
    linarith
  let initSq : ℝ := ∫ ω : RandTraj M K calN E s,
    ‖mfaRandWeight gradSample (mfaRandStepsize β γ) w₀ 1 ω m -
      globalMinimizer fSample m‖ ^ 2 ∂randTrajMeasure M K calN E s
  have hν_le := mfaRandNu_mono M (M * K) E μ L β γ (heterogeneityGap fSample m)
    (G m) initSq hβμ (Finset.le_sup' β₁ (Finset.mem_univ m))
    (Finset.le_sup' β₂ (Finset.mem_univ m))
  exact hbase.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hν_le) (Real.sqrt_nonneg _))

end Theorem1

end Papers.arxiv_2207_04330
