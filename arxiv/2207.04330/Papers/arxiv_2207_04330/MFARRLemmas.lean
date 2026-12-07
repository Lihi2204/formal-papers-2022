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

public import Papers.arxiv_2207_04330.RRSpace

import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# MFA-RR Frame Decomposition and Lemmas 1–2

Mini-batch stochastic gradient variance bounds (Lemma 1), centralized full-batch gradient descent
contraction (Lemma 2), and single-frame MFA-RR drift/noise decomposition (`eqn20`–`eqn28`) for
Bhuyan, Moharir, and Joshi (`arXiv:2207.04330v6`, Section 4 and Appendix A.3), formalized under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_04330.lemma1_pointwise_sq`,
  `Papers.arxiv_2207_04330.lemma1_avg_sq_le`,
  `Papers.arxiv_2207_04330.lemma1_var_bound`,
  `Papers.arxiv_2207_04330.lemma1_uniform_fixed`,
  `Papers.arxiv_2207_04330.lemma1_uniform_rv`:
  per-batch, conditional-expectation, and uniform mini-batch variance bounds (`lemma1`).
* `Papers.arxiv_2207_04330.centralizedGDIter`,
  `Papers.arxiv_2207_04330.lemma2_centralized_gd_contraction`:
  virtual centralized GD sequence (`eqn21`) and `(1 - α * μ) ^ E` contraction (`lemma2`).
* `Papers.arxiv_2207_04330.rrFrameLocalIter`,
  `Papers.arxiv_2207_04330.rrFrameDriftErr`,
  `Papers.arxiv_2207_04330.rrFrameNoiseErr`,
  `Papers.arxiv_2207_04330.mfaRRSubroundSeq_frame_decomp`,
  `Papers.arxiv_2207_04330.mfaRRSubroundSeq_frame_norm_sub_le`,
  `Papers.arxiv_2207_04330.integral_mfaRRSubroundSeq_frame_norm_sub_le`:
  frame drift/noise decomposition (`eqn25`–`eqn28`).

## Source correspondence

* `samplepaper.tex` (`arXiv:2207.04330v6`), Section 4 and Appendix A.3 (`eqn20`–`eqn28`,
  `lemma1`, `lemma2`, `eqn52`–`eqn84`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2207_04330

/-! ### Finite probability Cauchy-Schwarz and Lemma 1 -/

section Lemma1

private theorem sq_integral_uniformOn_le_integral_sq {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (φ : α → ℝ) :
    (∫ x, φ x ∂uniformOn (Set.univ : Set α)) ^ 2 ≤
      ∫ x, (φ x) ^ 2 ∂uniformOn (Set.univ : Set α) := by
  have : Fintype α := Fintype.ofFinite α
  rw [TauCeti.Probability.integral_uniformOn_univ, TauCeti.Probability.integral_uniformOn_univ]
  simp only [smul_eq_mul]
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) (fun _ ↦ (1 : ℝ)) φ
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [mul_pow, inv_pow, inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hc)]
  calc
    (∑ x : α, φ x) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ x : α, φ x ^ 2 := hcs
    _ = ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, φ x ^ 2) * (Fintype.card α : ℝ) ^ 2 := by
          field_simp [hc.ne']

/-- Deterministic per-batch variance bound (`lemma1`, `eqn59`): for any mini-batch
`B : MiniBatch calN sVal` (`1 ≤ sVal ≤ calN`) under `HasPerSampleGradBound`,
`‖∇F_k(u, B) - ∇F_k(u)‖ ^ 2 ≤ 4 * ((calN - sVal) / calN) ^ 2 * (β₁ m + β₂ m * ‖∇F_k(u)‖ ^ 2)`. -/
theorem lemma1_pointwise_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M N calN sVal : ℕ} (hs1 : 1 ≤ sVal) (hsN : sVal ≤ calN)
    {β₁ β₂ : Fin M → ℝ} {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hbound : HasPerSampleGradBound β₁ β₂ gradSample)
    (m : Fin M) (k : Fin N) (B : MiniBatch calN sVal) (u : H) :
    ‖miniBatchGrad gradSample m k B.1 u - clientGrad gradSample m k u‖ ^ 2 ≤
      4 * (((calN : ℝ) - sVal) / calN) ^ 2 *
        (β₁ m + β₂ m * ‖clientGrad gradSample m k u‖ ^ 2) := by
  have hBcard : B.1.card = sVal := (Finset.mem_powersetCard.mp B.2).2
  have hcalNpos : (0 : ℝ) < calN := Nat.cast_pos.mpr (hs1.trans hsN)
  have hspos : (0 : ℝ) < sVal := Nat.cast_pos.mpr hs1
  let c₁ : ℝ := ((calN : ℝ) - sVal) / ((calN : ℝ) * sVal)
  let c₂ : ℝ := (calN : ℝ)⁻¹
  have hc₁0 : 0 ≤ c₁ := by
    dsimp only [c₁]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hsN)) (mul_pos hcalNpos hspos).le
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hc₁_eq : (sVal : ℝ)⁻¹ - (calN : ℝ)⁻¹ = c₁ := by
    dsimp only [c₁]
    field_simp [hcalNpos.ne', hspos.ne']
  have hdiff : miniBatchGrad gradSample m k B.1 u - clientGrad gradSample m k u =
      c₁ • ∑ y ∈ B.1, gradSample m k y u -
        c₂ • ∑ y ∈ Finset.univ \ B.1, gradSample m k y u := by
    rw [miniBatchGrad_apply, clientGrad_apply, hBcard]
    have hsplit :=
      (Finset.sum_sdiff (Finset.subset_univ B.1) (f := fun y ↦ gradSample m k y u)).symm
    rw [hsplit, smul_add]
    rw [← hc₁_eq, sub_smul]
    change (sVal : ℝ)⁻¹ • ∑ y ∈ B.1, gradSample m k y u -
        (c₂ • ∑ y ∈ Finset.univ \ B.1, gradSample m k y u +
          c₂ • ∑ y ∈ B.1, gradSample m k y u) =
      ((sVal : ℝ)⁻¹ • ∑ y ∈ B.1, gradSample m k y u -
          c₂ • ∑ y ∈ B.1, gradSample m k y u) -
        c₂ • ∑ y ∈ Finset.univ \ B.1, gradSample m k y u
    abel
  let w : Fin calN → ℝ := fun y ↦ if y ∈ B.1 then c₁ else c₂
  have hw0 : ∀ y : Fin calN, 0 ≤ w y := fun y ↦ by
    dsimp only [w]
    split_ifs <;> assumption
  have hnorm_le : ‖miniBatchGrad gradSample m k B.1 u - clientGrad gradSample m k u‖ ≤
      ∑ y : Fin calN, w y * ‖gradSample m k y u‖ := by
    rw [hdiff]
    have htri : ‖c₁ • ∑ y ∈ B.1, gradSample m k y u -
        c₂ • ∑ y ∈ Finset.univ \ B.1, gradSample m k y u‖ ≤
        c₁ * ∑ y ∈ B.1, ‖gradSample m k y u‖ +
          c₂ * ∑ y ∈ Finset.univ \ B.1, ‖gradSample m k y u‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg hc₁0]
        exact mul_le_mul_of_nonneg_left (norm_sum_le B.1 _) hc₁0
      · rw [norm_smul, Real.norm_of_nonneg hc₂0]
        exact mul_le_mul_of_nonneg_left (norm_sum_le (Finset.univ \ B.1) _) hc₂0
    refine htri.trans_eq ?_
    have hsplit := (Finset.sum_sdiff (Finset.subset_univ B.1)
      (f := fun y ↦ w y * ‖gradSample m k y u‖)).symm
    rw [Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [hsplit, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp [w, hy]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hnot : y ∉ B.1 := (Finset.mem_sdiff.mp hy).2
      simp [w, hnot]
  have hw_sum : ∑ y : Fin calN, w y = 2 * (((calN : ℝ) - sVal) / calN) := by
    have hsplit := (Finset.sum_sdiff (Finset.subset_univ B.1) (f := w)).symm
    rw [hsplit]
    have h1 : ∑ y ∈ Finset.univ \ B.1, w y = ((calN : ℝ) - sVal) * c₂ := by
      have hcon : ∑ y ∈ Finset.univ \ B.1, w y = ∑ _y ∈ Finset.univ \ B.1, c₂ := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hnot : y ∉ B.1 := (Finset.mem_sdiff.mp hy).2
        simp [w, hnot]
      rw [hcon, Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset (Finset.subset_univ B.1),
        Finset.card_univ, Fintype.card_fin, hBcard, Nat.cast_sub hsN]
    have h2 : ∑ y ∈ B.1, w y = (sVal : ℝ) * c₁ := by
      have hcon : ∑ y ∈ B.1, w y = ∑ _y ∈ B.1, c₁ := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp [w, hy]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, hBcard]
    rw [h1, h2]
    dsimp only [c₁, c₂]
    field_simp [hcalNpos.ne', hspos.ne']
    ring
  have hsq1 := (sq_le_sq₀ (norm_nonneg _)
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hw0 y) (norm_nonneg _))).2 hnorm_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin calN))
    (fun y ↦ Real.sqrt (w y)) (fun y ↦ Real.sqrt (w y) * ‖gradSample m k y u‖)
  have hprod_eq : ∑ y : Fin calN, Real.sqrt (w y) * (Real.sqrt (w y) * ‖gradSample m k y u‖) =
      ∑ y : Fin calN, w y * ‖gradSample m k y u‖ := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw0 y)]
  have hsq_a : ∑ y : Fin calN, (Real.sqrt (w y)) ^ 2 = ∑ y : Fin calN, w y := by
    refine Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (hw0 y)
  have hsq_b : ∑ y : Fin calN, (Real.sqrt (w y) * ‖gradSample m k y u‖) ^ 2 =
      ∑ y : Fin calN, w y * ‖gradSample m k y u‖ ^ 2 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw0 y)]
  rw [hprod_eq, hsq_a, hsq_b] at hcs
  have hbound_sum : ∑ y : Fin calN, w y * ‖gradSample m k y u‖ ^ 2 ≤
      (∑ y : Fin calN, w y) * (β₁ m + β₂ m * ‖clientGrad gradSample m k u‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hbound.le m k y u) (hw0 y)
  have hnn_sum : 0 ≤ ∑ y : Fin calN, w y := Finset.sum_nonneg fun y _ ↦ hw0 y
  refine (hsq1.trans hcs).trans ?_
  refine (mul_le_mul_of_nonneg_left hbound_sum hnn_sum).trans_eq ?_
  rw [hw_sum]
  ring

/-- Average of `‖miniBatchGrad ... - clientGrad ...‖ ^ 2` over all size-`sVal` mini-batches at a
fixed point `u` satisfying `HasBoundedStochGradAt` (`lemma1`). -/
theorem lemma1_avg_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M N calN sVal : ℕ} (hs1 : 1 ≤ sVal) (hsN : sVal ≤ calN)
    {β₁ β₂ : Fin M → ℝ} {G : Fin M → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hbound : HasPerSampleGradBound β₁ β₂ gradSample)
    (m : Fin M) (k : Fin N) (u : H)
    (hG : HasBoundedStochGradAt gradSample m k sVal (G m) u) :
    (Fintype.card (MiniBatch calN sVal) : ℝ)⁻¹ *
        ∑ B : MiniBatch calN sVal,
          ‖miniBatchGrad gradSample m k B.1 u - clientGrad gradSample m k u‖ ^ 2 ≤
      4 * (((calN : ℝ) - sVal) / calN) ^ 2 * (β₁ m + β₂ m * (G m) ^ 2) := by
  have hne : ((Finset.univ : Finset (Fin calN)).powersetCard sVal).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa [Finset.card_univ, Fintype.card_fin] using hsN)
  obtain ⟨B₀, hB₀⟩ := hne
  have : Nonempty (MiniBatch calN sVal) := ⟨⟨B₀, hB₀⟩⟩
  have hcardpos : (0 : ℝ) < Fintype.card (MiniBatch calN sVal) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcg : ‖clientGrad gradSample m k u‖ ^ 2 ≤ (G m) ^ 2 :=
    norm_clientGrad_sq_le_of_hasBoundedStochGradAt hs1 hsN hG
  have hβ₂ : 0 ≤ β₂ m := zero_le_one.trans (hbound.coeff_bounds m).2
  have hterm : ∀ B : MiniBatch calN sVal,
      ‖miniBatchGrad gradSample m k B.1 u - clientGrad gradSample m k u‖ ^ 2 ≤
        4 * (((calN : ℝ) - sVal) / calN) ^ 2 * (β₁ m + β₂ m * (G m) ^ 2) := by
    intro B
    refine (lemma1_pointwise_sq hs1 hsN hbound m k B u).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcg hβ₂)
  calc
    (Fintype.card (MiniBatch calN sVal) : ℝ)⁻¹ *
        ∑ B : MiniBatch calN sVal,
          ‖miniBatchGrad gradSample m k B.1 u - clientGrad gradSample m k u‖ ^ 2
      ≤ (Fintype.card (MiniBatch calN sVal) : ℝ)⁻¹ *
          ∑ _B : MiniBatch calN sVal,
            (4 * (((calN : ℝ) - sVal) / calN) ^ 2 * (β₁ m + β₂ m * (G m) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B _ ↦ hterm B) (by positivity)
    _ = 4 * (((calN : ℝ) - sVal) / calN) ^ 2 * (β₁ m + β₂ m * (G m) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcardpos.ne', one_mul]

/-- Conditional variance bound (`lemma1`, `eqn60`–`eqn62`) over an arbitrary probability space
`(Ω, P)` and random point `u : Ω → H`. -/
theorem lemma1_var_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M N calN sVal : ℕ} (hs1 : 1 ≤ sVal) (hsN : sVal ≤ calN)
    {β₁ β₂ : Fin M → ℝ} {G : Fin M → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hbound : HasPerSampleGradBound β₁ β₂ gradSample)
    (m : Fin M) (k : Fin N) (u : Ω → H)
    (hG : ∀ ω : Ω, HasBoundedStochGradAt gradSample m k sVal (G m) (u ω)) :
    ∫ ω, (Fintype.card (MiniBatch calN sVal) : ℝ)⁻¹ *
        ∑ B : MiniBatch calN sVal,
          ‖miniBatchGrad gradSample m k B.1 (u ω) - clientGrad gradSample m k (u ω)‖ ^ 2 ∂P ≤
      4 * (((calN : ℝ) - sVal) / calN) ^ 2 * (β₁ m + β₂ m * (G m) ^ 2) := by
  let C : ℝ := 4 * (((calN : ℝ) - sVal) / calN) ^ 2 * (β₁ m + β₂ m * (G m) ^ 2)
  have hC0 : 0 ≤ C := by
    have hβ₁ : 0 ≤ β₁ m := (hbound.coeff_bounds m).1
    have hβ₂ : 0 ≤ β₂ m := zero_le_one.trans (hbound.coeff_bounds m).2
    positivity
  let φ : Ω → ℝ := fun ω ↦ (Fintype.card (MiniBatch calN sVal) : ℝ)⁻¹ *
    ∑ B : MiniBatch calN sVal,
      ‖miniBatchGrad gradSample m k B.1 (u ω) - clientGrad gradSample m k (u ω)‖ ^ 2
  by_cases hint : Integrable φ P
  · calc
      ∫ ω, φ ω ∂P ≤ ∫ _ω, C ∂P :=
        integral_mono hint (integrable_const C) fun ω ↦
          lemma1_avg_sq_le hs1 hsN hbound m k (u ω) (hG ω)
      _ = C := by simp
  · rw [integral_undef hint]
    exact hC0

/-- Uniform mini-batch variance bound (`lemma1`) at a fixed point `u` against `uniformOn univ`. -/
theorem lemma1_uniform_fixed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M N calN sVal : ℕ} [MeasurableSpace (MiniBatch calN sVal)]
    [MeasurableSingletonClass (MiniBatch calN sVal)]
    (hs1 : 1 ≤ sVal) (hsN : sVal ≤ calN)
    {β₁ β₂ : Fin M → ℝ} {G : Fin M → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hbound : HasPerSampleGradBound β₁ β₂ gradSample)
    (m : Fin M) (k : Fin N) (u : H)
    (hG : HasBoundedStochGradAt gradSample m k sVal (G m) u) :
    ∫ B : MiniBatch calN sVal,
        ‖miniBatchGrad gradSample m k B.1 u - clientGrad gradSample m k u‖ ^ 2
        ∂uniformOn (Set.univ : Set (MiniBatch calN sVal)) ≤
      4 * (((calN : ℝ) - sVal) / calN) ^ 2 * (β₁ m + β₂ m * (G m) ^ 2) := by
  rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
  exact lemma1_avg_sq_le hs1 hsN hbound m k u hG

/-- Uniform mini-batch variance bound (`lemma1`) for a uniformly distributed random batch
`ξ : Ω → MiniBatch calN sVal` at a fixed point `u`. -/
theorem lemma1_uniform_rv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N calN sVal : ℕ} [MeasurableSpace (MiniBatch calN sVal)]
    [MeasurableSingletonClass (MiniBatch calN sVal)]
    (hs1 : 1 ≤ sVal) (hsN : sVal ≤ calN)
    {β₁ β₂ : Fin M → ℝ} {G : Fin M → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hbound : HasPerSampleGradBound β₁ β₂ gradSample)
    (m : Fin M) (k : Fin N) (u : H)
    (hG : HasBoundedStochGradAt gradSample m k sVal (G m) u)
    (ξ : Ω → MiniBatch calN sVal) (hξ_meas : AEMeasurable ξ P)
    (hξ_unif : P.map ξ = uniformOn (Set.univ : Set (MiniBatch calN sVal))) :
    ∫ ω, ‖miniBatchGrad gradSample m k (ξ ω).1 u - clientGrad gradSample m k u‖ ^ 2 ∂P ≤
      4 * (((calN : ℝ) - sVal) / calN) ^ 2 * (β₁ m + β₂ m * (G m) ^ 2) := by
  let g : MiniBatch calN sVal → ℝ := fun B ↦
    ‖miniBatchGrad gradSample m k B.1 u - clientGrad gradSample m k u‖ ^ 2
  have hg_meas : AEStronglyMeasurable g (P.map ξ) :=
    (measurable_of_countable g).aestronglyMeasurable
  change ∫ ω, g (ξ ω) ∂P ≤ _
  rw [← integral_map hξ_meas hg_meas, hξ_unif]
  exact lemma1_uniform_fixed hs1 hsN hbound m k u hG

end Lemma1

/-! ### Virtual centralized GD sequence and Lemma 2 -/

section Lemma2

/-- `p`-th iterate of virtual centralized full-batch gradient descent for model `m` starting from
`w₀` (`eqn21`). -/
def centralizedGDIter {H : Type*} [AddCommGroup H] [Module ℝ H] {M N calN : ℕ}
    (gradSample : Fin M → Fin N → Fin calN → H → H) (m : Fin M) (α : ℝ) (w₀ : H) : ℕ → H
  | 0 => w₀
  | p + 1 =>
      let u := centralizedGDIter gradSample m α w₀ p
      u - α • globalGrad gradSample m u

/-- Initial value of `centralizedGDIter` at `p = 0`. -/
@[simp]
theorem centralizedGDIter_zero {H : Type*} [AddCommGroup H] [Module ℝ H] {M N calN : ℕ}
    (gradSample : Fin M → Fin N → Fin calN → H → H) (m : Fin M) (α : ℝ) (w₀ : H) :
    centralizedGDIter gradSample m α w₀ 0 = w₀ := by
  rfl

/-- One step of `centralizedGDIter`. -/
@[simp]
theorem centralizedGDIter_succ {H : Type*} [AddCommGroup H] [Module ℝ H] {M N calN : ℕ}
    (gradSample : Fin M → Fin N → Fin calN → H → H) (m : Fin M) (α : ℝ) (w₀ : H) (p : ℕ) :
    centralizedGDIter gradSample m α w₀ (p + 1) =
      centralizedGDIter gradSample m α w₀ p -
        α • globalGrad gradSample m (centralizedGDIter gradSample m α w₀ p) := by
  rfl

/-- Total centralized GD displacement over `p` steps (`eqn22`). -/
theorem centralizedGDIter_sub_init {H : Type*} [AddCommGroup H] [Module ℝ H] {M N calN : ℕ}
    (gradSample : Fin M → Fin N → Fin calN → H → H) (m : Fin M) (α : ℝ) (w₀ : H) :
    ∀ p : ℕ, centralizedGDIter gradSample m α w₀ p - w₀ =
      -(α • ∑ q ∈ Finset.range p,
        globalGrad gradSample m (centralizedGDIter gradSample m α w₀ q))
  | 0 => by simp
  | p + 1 => by
      have ih := centralizedGDIter_sub_init gradSample m α w₀ p
      rw [centralizedGDIter_succ, Finset.sum_range_succ, smul_add, neg_add, ← sub_eq_add_neg]
      calc
        centralizedGDIter gradSample m α w₀ p -
            α • globalGrad gradSample m (centralizedGDIter gradSample m α w₀ p) - w₀
          = (centralizedGDIter gradSample m α w₀ p - w₀) -
              α • globalGrad gradSample m (centralizedGDIter gradSample m α w₀ p) := by abel
        _ = -(α • ∑ q ∈ Finset.range p,
              globalGrad gradSample m (centralizedGDIter gradSample m α w₀ q)) -
              α • globalGrad gradSample m (centralizedGDIter gradSample m α w₀ p) := by rw [ih]

/-- **Lemma 2 (`samplepaper.tex:855-860`):** under Assumptions 1 and 2 and `0 ≤ α ≤ 1 / L`,
`E` steps of centralized GD contract distance to `w_*^(m)` by `(1 - α * μ) ^ E`. -/
theorem lemma2_centralized_gd_contraction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M N calN : ℕ} (hN : 1 ≤ N)
    {μ L α : ℝ} {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample)
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / L) (m : Fin M) (w₀ : H) (E : ℕ) :
    ‖centralizedGDIter gradSample m α w₀ E - globalMinimizer fSample m‖ ≤
      (1 - α * μ) ^ E * ‖w₀ - globalMinimizer fSample m‖ := by
  by_cases hsub : Subsingleton H
  · rw [Subsingleton.elim (centralizedGDIter gradSample m α w₀ E) (globalMinimizer fSample m),
      Subsingleton.elim w₀ (globalMinimizer fSample m)]
    simp
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    have hf := strongConvexOn_globalLoss hN hconv m
    have hg := hasLipschitzGrad_globalLoss hN hsmooth m
    have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hg
    have hα2 : α ≤ 2 / (μ + L) := by
      refine hα.trans ?_
      rw [div_le_div_iff₀ hsmooth.pos (add_pos hconv.pos hsmooth.pos)]
      linarith
    have hstat : globalGrad gradSample m (globalMinimizer fSample m) = 0 :=
      globalGrad_globalMinimizer hN hconv hsmooth m
    have hstep : ∀ u : H,
        ‖(u - α • globalGrad gradSample m u) - globalMinimizer fSample m‖ ≤
          (1 - α * μ) * ‖u - globalMinimizer fSample m‖ := by
      intro u
      have hcon :=
        TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
          hconv.pos hsmooth.pos hf hg hα0 hα2 u (globalMinimizer fSample m)
      rw [hstat, smul_zero, sub_zero, mul_comm μ α] at hcon
      exact hcon
    induction E with
    | zero => simp
    | succ E ih =>
        rw [centralizedGDIter_succ, pow_succ', mul_assoc]
        refine (hstep _).trans (mul_le_mul_of_nonneg_left ih ?_)
        have hμα : α * μ ≤ 1 := by
          have h1 : α * μ ≤ 1 / L * μ := mul_le_mul_of_nonneg_right hα hconv.pos.le
          rw [one_div_mul_eq_div] at h1
          exact h1.trans ((div_le_one hsmooth.pos).mpr hμL)
        exact sub_nonneg.mpr hμα

end Lemma2

/-! ### Frame drift/noise decomposition (`eqn20`–`eqn28`) -/

section FrameDecomposition

/-- Local SGD iterate `u_{k,q}` of client `k` for model `m` in round `i` of MFA-RR frame `f`
(`eqn17`). -/
def rrFrameLocalIter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H)
    (m : Fin M) (i : Fin M) (k : Fin (M * K)) (q : ℕ) : H :=
  localSDGIter gradSample m k αVal
    (localBatchAt (fun p ↦ (f.batches i k p).1))
    (mfaRRSubroundSeq gradSample αVal f wInit i.1 m) q

/-- Definitional expansion of `rrFrameLocalIter`. -/
theorem rrFrameLocalIter_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H)
    (m : Fin M) (i : Fin M) (k : Fin (M * K)) (q : ℕ) :
    rrFrameLocalIter gradSample αVal f wInit m i k q =
      localSDGIter gradSample m k αVal
        (localBatchAt (fun p ↦ (f.batches i k p).1))
        (mfaRRSubroundSeq gradSample αVal f wInit i.1 m) q := by
  rfl

/-- Evaluation of `rrFrameLocalIter`. -/
@[simp]
theorem rrFrameLocalIter_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H)
    (m : Fin M) (i : Fin M) (k : Fin (M * K)) (q : ℕ) :
    rrFrameLocalIter gradSample αVal f wInit m i k q =
      localSDGIter gradSample m k αVal
        (localBatchAt (fun p ↦ (f.batches i k p).1))
        (mfaRRSubroundSeq gradSample αVal f wInit i.1 m) q := by
  rfl

/-- Frame drift error `e^l` comparing client gradients along centralized GD against client
gradients along local SGD trajectories (`eqn25`). -/
def rrFrameDriftErr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H) (m : Fin M) : H :=
  (M * K : ℝ)⁻¹ • ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
    (clientGrad gradSample m k (centralizedGDIter gradSample m αVal (wInit m) q.1) -
      clientGrad gradSample m k (rrFrameLocalIter gradSample αVal f wInit m i k q.1))

/-- Definitional expansion of `rrFrameDriftErr`. -/
theorem rrFrameDriftErr_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H) (m : Fin M) :
    rrFrameDriftErr gradSample αVal f wInit m =
      (M * K : ℝ)⁻¹ • ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
        (clientGrad gradSample m k (centralizedGDIter gradSample m αVal (wInit m) q.1) -
          clientGrad gradSample m k (rrFrameLocalIter gradSample αVal f wInit m i k q.1)) := by
  rfl

/-- Evaluation of `rrFrameDriftErr`. -/
@[simp]
theorem rrFrameDriftErr_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H) (m : Fin M) :
    rrFrameDriftErr gradSample αVal f wInit m =
      (M * K : ℝ)⁻¹ • ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
        (clientGrad gradSample m k (centralizedGDIter gradSample m αVal (wInit m) q.1) -
          clientGrad gradSample m k (rrFrameLocalIter gradSample αVal f wInit m i k q.1)) := by
  rfl

/-- Frame stochastic mini-batch noise error `d^l` comparing mini-batch gradients against full
client gradients along local SGD trajectories (`eqn26`). -/
def rrFrameNoiseErr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H) (m : Fin M) : H :=
  (M * K : ℝ)⁻¹ • ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
    (miniBatchGrad gradSample m k (f.batches i k q).1
        (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
      clientGrad gradSample m k (rrFrameLocalIter gradSample αVal f wInit m i k q.1))

/-- Definitional expansion of `rrFrameNoiseErr`. -/
theorem rrFrameNoiseErr_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H) (m : Fin M) :
    rrFrameNoiseErr gradSample αVal f wInit m =
      (M * K : ℝ)⁻¹ • ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
        (miniBatchGrad gradSample m k (f.batches i k q).1
            (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
          clientGrad gradSample m k (rrFrameLocalIter gradSample αVal f wInit m i k q.1)) := by
  rfl

/-- Evaluation of `rrFrameNoiseErr`. -/
@[simp]
theorem rrFrameNoiseErr_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H) (m : Fin M) :
    rrFrameNoiseErr gradSample αVal f wInit m =
      (M * K : ℝ)⁻¹ • ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
        (miniBatchGrad gradSample m k (f.batches i k q).1
            (rrFrameLocalIter gradSample αVal f wInit m i k q.1) -
          clientGrad gradSample m k (rrFrameLocalIter gradSample αVal f wInit m i k q.1)) := by
  rfl

/-- Cumulative displacement of `mfaRRSubroundSeq` from sub-round `0` to `i`. -/
theorem mfaRRSubroundSeq_zero_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H) (m : Fin M) :
    ∀ i : ℕ, mfaRRSubroundSeq gradSample αVal f wInit 0 m -
        mfaRRSubroundSeq gradSample αVal f wInit i m =
      ∑ j ∈ Finset.range i,
        if hj : j < M then
          αVal • ((M * K : ℝ)⁻¹ • ∑ k ∈ mfaRRSubset f.perm ⟨j, hj⟩ m, ∑ q : Fin E,
            miniBatchGrad gradSample m k (f.batches ⟨j, hj⟩ k q).1
              (rrFrameLocalIter gradSample αVal f wInit m ⟨j, hj⟩ k q.1))
        else 0
  | 0 => by simp
  | i + 1 => by
      have ih := mfaRRSubroundSeq_zero_sub gradSample αVal f wInit m i
      rw [Finset.sum_range_succ, ← ih]
      by_cases hi : i < M
      · have hsucc := mfaRRSubroundSeq_succ_eq gradSample αVal f wInit hi m
        rw [hsucc]
        simp only [hi, ↓reduceDIte]
        have hsum_k : ∑ k ∈ mfaRRSubset f.perm ⟨i, hi⟩ m,
            αVal • ∑ q ∈ Finset.range E,
              miniBatchGrad gradSample m k
                (localBatchAt (fun p ↦ (f.batches ⟨i, hi⟩ k p).1) q)
                (localSDGIter gradSample m k αVal
                  (localBatchAt (fun p ↦ (f.batches ⟨i, hi⟩ k p).1))
                  (mfaRRSubroundSeq gradSample αVal f wInit i m) q) =
            αVal • ∑ k ∈ mfaRRSubset f.perm ⟨i, hi⟩ m, ∑ q : Fin E,
              miniBatchGrad gradSample m k (f.batches ⟨i, hi⟩ k q).1
                (rrFrameLocalIter gradSample αVal f wInit m ⟨i, hi⟩ k q.1) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [localBatchAt_of_lt _ q.isLt]
          rfl
        rw [hsum_k, smul_comm]
        abel
      · have hsame : mfaRRSubroundSeq gradSample αVal f wInit (i + 1) m =
            mfaRRSubroundSeq gradSample αVal f wInit i m :=
          congrFun (mfaRRSubroundSeq_succ_of_not_lt gradSample αVal f wInit hi) m
        rw [hsame]
        simp only [hi, ↓reduceDIte, add_zero]

/-- Exact single-frame decomposition comparing `mfaRRSubroundSeq ... M m` against `E` steps of
centralized GD plus drift and minus noise (`eqn27`). -/
theorem mfaRRSubroundSeq_frame_decomp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (αVal : ℝ) (f : RRFrameOutcome M K calN E sFrame) (wInit : Fin M → H) (m : Fin M) :
    mfaRRSubroundSeq gradSample αVal f wInit M m =
      centralizedGDIter gradSample m αVal (wInit m) E +
        αVal • rrFrameDriftErr gradSample αVal f wInit m -
        αVal • rrFrameNoiseErr gradSample αVal f wInit m := by
  have hrr := mfaRRSubroundSeq_zero_sub gradSample αVal f wInit m M
  have hrrM : mfaRRSubroundSeq gradSample αVal f wInit 0 m -
      mfaRRSubroundSeq gradSample αVal f wInit M m =
      αVal • ((M * K : ℝ)⁻¹ • ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
        miniBatchGrad gradSample m k (f.batches i k q).1
          (rrFrameLocalIter gradSample αVal f wInit m i k q.1)) := by
    rw [hrr, Finset.smul_sum, Finset.smul_sum]
    let g : Fin M → H := fun i ↦ αVal • ((M * K : ℝ)⁻¹ •
      ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
        miniBatchGrad gradSample m k (f.batches i k q).1
          (rrFrameLocalIter gradSample αVal f wInit m i k q.1))
    have hfun : ∑ i : Fin M, g i =
        ∑ i : Fin M, (if hj : i.1 < M then g ⟨i.1, hj⟩ else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [i.isLt, ↓reduceDIte, Fin.eta]
    rw [hfun, Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < M then g ⟨j, hj⟩ else 0) M]
  have hcent := centralizedGDIter_sub_init gradSample m αVal (wInit m) E
  have hcent_sum : ∑ q ∈ Finset.range E,
      globalGrad gradSample m (centralizedGDIter gradSample m αVal (wInit m) q) =
      (M * K : ℝ)⁻¹ • ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
        clientGrad gradSample m k (centralizedGDIter gradSample m αVal (wInit m) q.1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [globalGrad_apply]
    rw [← Finset.smul_sum]
    congr 1
    · rw [Nat.cast_mul]
    · have hswap : ∑ q : Fin E, ∑ k : Fin (M * K),
          clientGrad gradSample m k (centralizedGDIter gradSample m αVal (wInit m) q.1) =
          ∑ k : Fin (M * K), ∑ q : Fin E,
            clientGrad gradSample m k (centralizedGDIter gradSample m αVal (wInit m) q.1) :=
        Finset.sum_comm
      rw [hswap, ← sum_mfaRRSubset_rounds f.perm m]
  rw [hcent_sum] at hcent
  let Sstoch : H := (M * K : ℝ)⁻¹ • ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
    miniBatchGrad gradSample m k (f.batches i k q).1
      (rrFrameLocalIter gradSample αVal f wInit m i k q.1)
  let Sloc : H := (M * K : ℝ)⁻¹ • ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
    clientGrad gradSample m k (rrFrameLocalIter gradSample αVal f wInit m i k q.1)
  let Scent : H := (M * K : ℝ)⁻¹ • ∑ i : Fin M, ∑ k ∈ mfaRRSubset f.perm i m, ∑ q : Fin E,
    clientGrad gradSample m k (centralizedGDIter gradSample m αVal (wInit m) q.1)
  have hdrift : rrFrameDriftErr gradSample αVal f wInit m = Scent - Sloc := by
    rw [rrFrameDriftErr_apply]
    simp only [Scent, Sloc, Finset.sum_sub_distrib, smul_sub]
  have hnoise : rrFrameNoiseErr gradSample αVal f wInit m = Sstoch - Sloc := by
    rw [rrFrameNoiseErr_apply]
    simp only [Sstoch, Sloc, Finset.sum_sub_distrib, smul_sub]
  have hw_eq : mfaRRSubroundSeq gradSample αVal f wInit M m = wInit m - αVal • Sstoch := by
    have h0 : mfaRRSubroundSeq gradSample αVal f wInit 0 m = wInit m :=
      congrFun (mfaRRSubroundSeq_zero gradSample αVal f wInit) m
    rw [h0] at hrrM
    dsimp only [Sstoch]
    rw [← hrrM]
    abel
  have hc_eq : centralizedGDIter gradSample m αVal (wInit m) E = wInit m - αVal • Scent := by
    exact eq_add_of_sub_eq hcent |>.trans (by abel)
  rw [hw_eq, hc_eq, hdrift, hnoise, smul_sub, smul_sub]
  abel

/-- Pointwise triangle inequality from `mfaRRSubroundSeq_frame_decomp` (`eqn28`). -/
theorem mfaRRSubroundSeq_frame_norm_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    {αVal : ℝ} (hα : 0 ≤ αVal) (f : RRFrameOutcome M K calN E sFrame)
    (wInit : Fin M → H) (m : Fin M) (wStar : H) :
    ‖mfaRRSubroundSeq gradSample αVal f wInit M m - wStar‖ ≤
      ‖centralizedGDIter gradSample m αVal (wInit m) E - wStar‖ +
        αVal * ‖rrFrameDriftErr gradSample αVal f wInit m‖ +
        αVal * ‖rrFrameNoiseErr gradSample αVal f wInit m‖ := by
  rw [mfaRRSubroundSeq_frame_decomp]
  have hre : centralizedGDIter gradSample m αVal (wInit m) E +
      αVal • rrFrameDriftErr gradSample αVal f wInit m -
      αVal • rrFrameNoiseErr gradSample αVal f wInit m - wStar =
      ((centralizedGDIter gradSample m αVal (wInit m) E - wStar) +
        αVal • rrFrameDriftErr gradSample αVal f wInit m) -
      αVal • rrFrameNoiseErr gradSample αVal f wInit m := by abel
  rw [hre]
  refine (norm_sub_le _ _).trans ?_
  refine add_le_add ?_ (by rw [norm_smul, Real.norm_of_nonneg hα])
  refine (norm_add_le _ _).trans ?_
  exact add_le_add le_rfl (by rw [norm_smul, Real.norm_of_nonneg hα])

/-- Expected single-frame error inequality over `rrFrameMeasure` (`eqn28`). -/
theorem integral_mfaRRSubroundSeq_frame_norm_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M K calN E : ℕ} {sFrame : Fin M → ℕ}
    (hsN : ∀ i : Fin M, sFrame i ≤ calN)
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    {αVal : ℝ} (hα : 0 ≤ αVal) (wInit : Fin M → H) (m : Fin M) (wStar : H) :
    ∫ f : RRFrameOutcome M K calN E sFrame,
        ‖mfaRRSubroundSeq gradSample αVal f wInit M m - wStar‖
        ∂rrFrameMeasure M K calN E sFrame ≤
      ‖centralizedGDIter gradSample m αVal (wInit m) E - wStar‖ +
        αVal * ∫ f : RRFrameOutcome M K calN E sFrame,
          ‖rrFrameDriftErr gradSample αVal f wInit m‖ ∂rrFrameMeasure M K calN E sFrame +
        αVal * ∫ f : RRFrameOutcome M K calN E sFrame,
          ‖rrFrameNoiseErr gradSample αVal f wInit m‖ ∂rrFrameMeasure M K calN E sFrame := by
  have : Nonempty (RRFrameOutcome M K calN E sFrame) := nonempty_rrFrameOutcome hsN
  have : IsProbabilityMeasure (rrFrameMeasure M K calN E sFrame) :=
    isProbabilityMeasure_rrFrameMeasure hsN
  let μ := rrFrameMeasure M K calN E sFrame
  have hi_l : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      ‖mfaRRSubroundSeq gradSample αVal f wInit M m - wStar‖) μ :=
    Integrable.of_finite
  have hi_d : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      ‖rrFrameDriftErr gradSample αVal f wInit m‖) μ :=
    Integrable.of_finite
  have hi_n : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      ‖rrFrameNoiseErr gradSample αVal f wInit m‖) μ :=
    Integrable.of_finite
  let c : ℝ := ‖centralizedGDIter gradSample m αVal (wInit m) E - wStar‖
  have hi_d_mul : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      αVal * ‖rrFrameDriftErr gradSample αVal f wInit m‖) μ :=
    hi_d.const_mul αVal
  have hi_n_mul : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      αVal * ‖rrFrameNoiseErr gradSample αVal f wInit m‖) μ :=
    hi_n.const_mul αVal
  have hi_12 : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      c + αVal * ‖rrFrameDriftErr gradSample αVal f wInit m‖) μ :=
    (integrable_const c).add hi_d_mul
  have hi_r : Integrable (fun f : RRFrameOutcome M K calN E sFrame ↦
      c + αVal * ‖rrFrameDriftErr gradSample αVal f wInit m‖ +
        αVal * ‖rrFrameNoiseErr gradSample αVal f wInit m‖) μ :=
    hi_12.add hi_n_mul
  calc
    ∫ f, ‖mfaRRSubroundSeq gradSample αVal f wInit M m - wStar‖ ∂μ
      ≤ ∫ f, c + αVal * ‖rrFrameDriftErr gradSample αVal f wInit m‖ +
          αVal * ‖rrFrameNoiseErr gradSample αVal f wInit m‖ ∂μ :=
          integral_mono hi_l hi_r fun f ↦
            mfaRRSubroundSeq_frame_norm_sub_le gradSample hα f wInit m wStar
    _ = c + αVal * ∫ f, ‖rrFrameDriftErr gradSample αVal f wInit m‖ ∂μ +
          αVal * ∫ f, ‖rrFrameNoiseErr gradSample αVal f wInit m‖ ∂μ := by
          rw [integral_add hi_12 hi_n_mul, integral_add (integrable_const c) hi_d_mul,
            integral_const, integral_const_mul, integral_const_mul]
          simp

end FrameDecomposition

end Papers.arxiv_2207_04330

