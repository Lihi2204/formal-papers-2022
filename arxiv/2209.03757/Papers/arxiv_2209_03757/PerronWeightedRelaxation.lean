/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Frommer, Daniel B. Szyld, "On the
   Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear
   Systems of Equations", arXiv:2209.03757, https://arxiv.org/abs/2209.03757, DOI:
   https://doi.org/10.1007/s11075-022-01431-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03757.WeightedL1Relaxation

/-!
# Perron–Frobenius Weighted `ℓ¹` Relaxation and Weight-Independent Uniform Sampling

Formalization of the Perron–Frobenius bridges and weight-independent optimal uniform sampling
convergence under `ρ(|H|) < 1` (Section 3, , lines 796–866) from Andreas
Frommer and Daniel B. Szyld, *On the Convergence of Randomized and Greedy Relaxation Schemes for
Solving Nonsingular Linear Systems of Equations* (`arXiv:2209.03757`).

## Main declarations

* `Papers.arxiv_2209_03757.perronRoot_eq_toReal_spectralRadius`: identification of `perronRoot H`
  with the real part of the complex spectral radius `(spectralRadius ℂ (H.map (↑))).toReal`.
* `Papers.arxiv_2209_03757.perronFrobenius_left_eigenvector`: left Perron–Frobenius eigenvector
  existence and uniqueness up to positive scaling (`\ref{Perron_Frobenius:thm}`).
* `Papers.arxiv_2209_03757.weightedL1OpNorm_eq_perronRoot_of_isIrreducible`: equality of the left
  Perron weighted `ℓ¹` column sums and operator norm with `perronRoot H`.
* `Papers.arxiv_2209_03757.approx_perron_left_vector`: existence of strictly positive approximate
  left Perron vectors for nonnegative matrices (`\ref{approx_Perron:lem}`).
* `Papers.arxiv_2209_03757.exists_pos_weightedL1_randRelax_of_isIrreducible`,
  `Papers.arxiv_2209_03757.exists_pos_weightedL1_randChoiceMeasure_of_isIrreducible`:
  left-Perron weighted randomized relaxation and optimality of uniform sampling in the irreducible
  case (`\ref{randomized_H_conv_w:thm}`(i)).
* `Papers.arxiv_2209_03757.exists_pos_weightedL1_randRelax_lt`,
  `Papers.arxiv_2209_03757.exists_pos_weightedL1_randChoiceMeasure_lt`:
  `ε`-subcritical Perron weighted randomized relaxation and optimality of uniform sampling for
  general matrices with `perronRoot H.entrywiseAbs < 1` (`\ref{randomized_H_conv_w:thm}`(ii)).

## Formalization notes

* In Theorem `\ref{randomized_H_conv_w:thm}`(ii) (`randomized_greedy_rev.tex`:844), the
  right-hand side prints `\|\hat r^0\|_{1,w}` rather than `\|\hat r^0\|_{1,w_\epsilon}`
  (while `w` is not in scope in part (ii)); `exists_pos_weightedL1_randRelax_lt` and
  `exists_pos_weightedL1_randChoiceMeasure_lt` use `wε` on both sides.
-/

public section

namespace Papers.arxiv_2209_03757

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal ENNReal Topology

/-! ### 1. Left Perron–Frobenius eigenvector and approximate left Perron vector bridges -/

section PerronFrobeniusBridges

/-- The Perron root `perronRoot H` of a real square matrix equals the real part of the complex
spectral radius `(spectralRadius ℂ (H.map (↑))).toReal`. -/
theorem perronRoot_eq_toReal_spectralRadius {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) :
    perronRoot H = (spectralRadius ℂ (H.map ((↑) : ℝ → ℂ))).toReal :=
  perronRoot_def H

/-- **Left Perron–Frobenius eigenvector theorem**: an entrywise nonnegative irreducible real matrix
on a nonempty finite index type has a strictly positive left eigenvector `w` with eigenvalue
`perronRoot H`, unique up to positive scalar multiplication among all nonzero nonnegative left
eigenvectors. -/
theorem perronFrobenius_left_eigenvector {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.IsEntrywiseNonneg) (hIrr : H.IsIrreducible) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* H = perronRoot H • w ∧
      ∀ {w' : ι → ℝ} {μ : ℝ}, 0 ≤ w' → w' ≠ 0 → w' ᵥ* H = μ • w' →
        ∃ c : ℝ, 0 < c ∧ w' = c • w := by
  have hAbs : H.entrywiseAbs = H := entrywiseAbs_eq_self_of_isEntrywiseNonneg hH
  have hIrrAbs : H.entrywiseAbs.IsIrreducible := hAbs.symm ▸ hIrr
  obtain ⟨w, hw, hwH⟩ := exists_pos_vecMul_eq_perronRoot_of_isIrreducible hIrrAbs
  rw [hAbs] at hwH
  exact ⟨w, hw, hwH, fun hw' hw0 hHw' ↦
    exists_pos_eq_smul_of_vecMul_eq_smul_of_isIrreducible hIrr hw hwH hw' hw0 hHw'⟩

/-- For an entrywise nonnegative real matrix `H` on a finite index type, any strictly positive
left Perron eigenvector `w` satisfies `weightedL1ColSum w H j = perronRoot H` for all `j` and
`weightedL1OpNorm w H = perronRoot H`. -/
theorem weightedL1OpNorm_eq_perronRoot_of_isIrreducible {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} (hH : H.IsEntrywiseNonneg) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hwH : w ᵥ* H = perronRoot H • w) :
    (∀ j, weightedL1ColSum w H j = perronRoot H) ∧ weightedL1OpNorm w H = perronRoot H := by
  have hAbs : H.entrywiseAbs = H := entrywiseAbs_eq_self_of_isEntrywiseNonneg hH
  have hcol : ∀ j, weightedL1ColSum w H j = perronRoot H := fun j ↦ by
    have hj : (w ᵥ* H.entrywiseAbs) j = w j * perronRoot H := by
      rw [hAbs, mul_comm]
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hwH j
    rw [vecMul_entrywiseAbs_eq_mul_weightedL1ColSum (hw j).ne' H] at hj
    exact mul_left_cancel₀ (hw j).ne' hj
  refine ⟨hcol, le_antisymm ((weightedL1OpNorm_le_iff w H).mpr
    ⟨perronRoot_nonneg H, fun j ↦ (hcol j).le⟩) ?_⟩
  simpa only [hAbs] using perronRoot_entrywiseAbs_le_weightedL1OpNorm hw H

/-- **Approximate left Perron vector lemma**: for any entrywise nonnegative real matrix `H` and any
`ε > 0`, there exists `w > 0` satisfying `w ᵥ* H < (perronRoot H + ε) • w` entrywise (and in
particular `w ᵥ* H ≤ (perronRoot H + ε) • w`). -/
theorem approx_perron_left_vector {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.IsEntrywiseNonneg) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ (∀ j, (w ᵥ* H) j < (perronRoot H + ε) * w j) ∧
      w ᵥ* H ≤ (perronRoot H + ε) • w := by
  have hAbs : H.entrywiseAbs = H := entrywiseAbs_eq_self_of_isEntrywiseNonneg hH
  obtain ⟨w, hw, hw_lt⟩ := exists_pos_vecMul_lt_of_perronRoot_lt (M := H) (γ := perronRoot H + ε)
    (by rw [hAbs]; exact lt_add_of_pos_right _ hε)
  rw [hAbs] at hw_lt
  exact ⟨w, hw, hw_lt, fun j ↦ (hw_lt j).le⟩

end PerronFrobeniusBridges

/-! ### 2. Weight-independent optimal sampling under `ρ(|H|) < 1` -/

section PerronWeightedRandomRelaxation

private lemma inf_mul_const_le_div_card {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ}
    (hc : 0 ≤ c) {p : ι → ℝ} (hp1 : ∑ i, p i = 1) :
    c * Finset.univ.inf' Finset.univ_nonempty p ≤ c / Fintype.card ι := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty p ≤ 1 := by
    calc (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty p
        = ∑ _j : ι, Finset.univ.inf' Finset.univ_nonempty p := by simp
      _ ≤ ∑ j : ι, p j := Finset.sum_le_sum fun j _ ↦ Finset.inf'_le p (Finset.mem_univ j)
      _ = 1 := hp1
  have hinf_le : Finset.univ.inf' Finset.univ_nonempty p ≤ (Fintype.card ι : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀ hcard, mul_comm]
    exact hle
  calc c * Finset.univ.inf' Finset.univ_nonempty p
      ≤ c * (Fintype.card ι : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinf_le hc
    _ = c / Fintype.card ι := (div_eq_mul_inv _ _).symm

private lemma uniform_probVec_inf_eq {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    let pUnif : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
    (∀ i, 0 < pUnif i) ∧ ∑ i, pUnif i = 1 ∧
      c * Finset.univ.inf' Finset.univ_nonempty pUnif = c / Fintype.card ι := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hinf_const :
      Finset.univ.inf' Finset.univ_nonempty (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) =
        (Fintype.card ι : ℝ)⁻¹ :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ j₀))
      (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ le_rfl)
  refine ⟨fun _ ↦ inv_pos.mpr hcard, ?_, ?_⟩
  · simp [hcard.ne']
  · rw [hinf_const, div_eq_mul_inv]

/-- **Left-Perron weighted randomized relaxation (irreducible case)**: if `H.entrywiseAbs` is
irreducible and `perronRoot H.entrywiseAbs < 1`, there exists `w > 0` with
`∀ j, weightedL1ColSum w H j = perronRoot H.entrywiseAbs` such that every randomized relaxation
achieves rate `(1 - perronRoot H.entrywiseAbs) * min_j p j`, maximized at uniform probabilities
`p i = (Fintype.card ι : ℝ)⁻¹` with rate `(1 - perronRoot H.entrywiseAbs) / Fintype.card ι`. -/
theorem exists_pos_weightedL1_randRelax_of_isIrreducible
    {ι 𝕜 Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {H : Matrix ι ι 𝕜} (hIrr : H.entrywiseAbs.IsIrreducible)
    (hρ : perronRoot H.entrywiseAbs < 1) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      (∀ j, weightedL1ColSum w H j = perronRoot H.entrywiseAbs) ∧
      weightedL1OpNorm w H = perronRoot H.entrywiseAbs ∧
      (∀ (c x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
        [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ι},
        (∀ n, Measurable (ξ n)) → iIndepFun ξ P →
        (∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure) → ∀ (k : ℕ),
        let α := (1 - perronRoot H.entrywiseAbs) * Finset.univ.inf' Finset.univ_nonempty p
        ∫ ω, weightedL1VecNorm w (precondResidual H c (randRelaxIter H c ξ x₀ k ω)) ∂P ≤
          (1 - α) ^ k * weightedL1VecNorm w (precondResidual H c x₀)) ∧
      (∀ (c x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (k : ℕ),
        let α := (1 - perronRoot H.entrywiseAbs) * Finset.univ.inf' Finset.univ_nonempty p
        let ξ : ℕ → (ℕ → ι) → ι := fun n ω ↦ ω n
        ∫ ω, weightedL1VecNorm w (precondResidual H c (randRelaxIter H c ξ x₀ k ω))
            ∂(randChoiceMeasure p hp0 hp1) ≤
          (1 - α) ^ k * weightedL1VecNorm w (precondResidual H c x₀)) ∧
      (∀ {p : ι → ℝ}, ∑ i, p i = 1 →
        (1 - perronRoot H.entrywiseAbs) * Finset.univ.inf' Finset.univ_nonempty p ≤
          (1 - perronRoot H.entrywiseAbs) / Fintype.card ι) ∧
      (let pUnif : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
       (∀ i, 0 < pUnif i) ∧ ∑ i, pUnif i = 1 ∧
         (1 - perronRoot H.entrywiseAbs) * Finset.univ.inf' Finset.univ_nonempty pUnif =
           (1 - perronRoot H.entrywiseAbs) / Fintype.card ι) := by
  obtain ⟨w, hw, hcol, hop⟩ := exists_pos_weightedL1OpNorm_eq_perronRoot_of_isIrreducible hIrr
  have hH : weightedL1OpNorm w H < 1 := hop.symm ▸ hρ
  have hα_eq : ∀ p : ι → ℝ,
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / (1 - weightedL1ColSum w H j)⁻¹) =
        (1 - perronRoot H.entrywiseAbs) * Finset.univ.inf' Finset.univ_nonempty p := fun p ↦ by
    have hfun : (fun j ↦ p j / (1 - weightedL1ColSum w H j)⁻¹) =
        fun j ↦ (1 - perronRoot H.entrywiseAbs) * p j := funext fun j ↦ by
      rw [hcol j, div_inv_eq_mul, mul_comm]
    rw [hfun]
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
    have h1ρ : 0 ≤ 1 - perronRoot H.entrywiseAbs := sub_nonneg.mpr hρ.le
    refine le_antisymm
      ((Finset.inf'_le (fun j ↦ (1 - perronRoot H.entrywiseAbs) * p j)
        (Finset.mem_univ j₀)).trans_eq (by rw [hj₀]))
      (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le p (Finset.mem_univ j)) h1ρ)
  refine ⟨w, hw, hcol, hop, ?_, ?_, fun hp1 ↦ inf_mul_const_le_div_card (sub_nonneg.mpr hρ.le) hp1,
    uniform_probVec_inf_eq (1 - perronRoot H.entrywiseAbs)⟩
  · intro c x₀ p hp0 hp1 _ P ξ hξ hIndep hLaw k
    simpa only [hα_eq p] using
      integral_randRelaxIter_weightedL1_le hw hH c x₀ hp0 hp1 hξ hIndep hLaw k
  · intro c x₀ p hp0 hp1 k
    simpa only [hα_eq p] using
      integral_randRelaxIter_randChoiceMeasure_weightedL1_le hw hH c x₀ hp0 hp1 k

/-- Canonical `randChoiceMeasure` specialization of
`exists_pos_weightedL1_randRelax_of_isIrreducible` without an auxiliary probability space
parameter. -/
theorem exists_pos_weightedL1_randChoiceMeasure_of_isIrreducible
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {H : Matrix ι ι 𝕜} (hIrr : H.entrywiseAbs.IsIrreducible)
    (hρ : perronRoot H.entrywiseAbs < 1) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      (∀ j, weightedL1ColSum w H j = perronRoot H.entrywiseAbs) ∧
      weightedL1OpNorm w H = perronRoot H.entrywiseAbs ∧
      (∀ (c x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (k : ℕ),
        let α := (1 - perronRoot H.entrywiseAbs) * Finset.univ.inf' Finset.univ_nonempty p
        let ξ : ℕ → (ℕ → ι) → ι := fun n ω ↦ ω n
        ∫ ω, weightedL1VecNorm w (precondResidual H c (randRelaxIter H c ξ x₀ k ω))
            ∂(randChoiceMeasure p hp0 hp1) ≤
          (1 - α) ^ k * weightedL1VecNorm w (precondResidual H c x₀)) := by
  obtain ⟨w, hw, hcol, hop, _, hcanon, _, _⟩ :=
    exists_pos_weightedL1_randRelax_of_isIrreducible (Ω := ℕ → ι) hIrr hρ
  exact ⟨w, hw, hcol, hop, hcanon⟩

/-- **Epsilon-approximate Perron weighted randomized relaxation (general case)**: for any
`H : Matrix ι ι 𝕜` with `perronRoot H.entrywiseAbs < 1` and any `ε > 0` satisfying
`perronRoot H.entrywiseAbs + ε < 1`, there exists `wε > 0` with
`weightedL1OpNorm wε H < perronRoot H.entrywiseAbs + ε` such that every randomized relaxation
achieves rate `(1 - (perronRoot H.entrywiseAbs + ε)) * min_j p j`, maximized at uniform
probabilities `p i = (Fintype.card ι : ℝ)⁻¹` with rate
`(1 - (perronRoot H.entrywiseAbs + ε)) / Fintype.card ι`. -/
theorem exists_pos_weightedL1_randRelax_lt
    {ι 𝕜 Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {H : Matrix ι ι 𝕜} {ε : ℝ} (hε : 0 < ε) (hρε : perronRoot H.entrywiseAbs + ε < 1) :
    ∃ wε : ι → ℝ, (∀ i, 0 < wε i) ∧
      (∀ j, weightedL1ColSum wε H j < perronRoot H.entrywiseAbs + ε) ∧
      weightedL1OpNorm wε H < perronRoot H.entrywiseAbs + ε ∧
      (∀ (c x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
        [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ι},
        (∀ n, Measurable (ξ n)) → iIndepFun ξ P →
        (∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure) → ∀ (k : ℕ),
        let αε := (1 - (perronRoot H.entrywiseAbs + ε)) * Finset.univ.inf' Finset.univ_nonempty p
        ∫ ω, weightedL1VecNorm wε (precondResidual H c (randRelaxIter H c ξ x₀ k ω)) ∂P ≤
          (1 - αε) ^ k * weightedL1VecNorm wε (precondResidual H c x₀)) ∧
      (∀ (c x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (k : ℕ),
        let αε := (1 - (perronRoot H.entrywiseAbs + ε)) * Finset.univ.inf' Finset.univ_nonempty p
        let ξ : ℕ → (ℕ → ι) → ι := fun n ω ↦ ω n
        ∫ ω, weightedL1VecNorm wε (precondResidual H c (randRelaxIter H c ξ x₀ k ω))
            ∂(randChoiceMeasure p hp0 hp1) ≤
          (1 - αε) ^ k * weightedL1VecNorm wε (precondResidual H c x₀)) ∧
      (∀ {p : ι → ℝ}, ∑ i, p i = 1 →
        (1 - (perronRoot H.entrywiseAbs + ε)) * Finset.univ.inf' Finset.univ_nonempty p ≤
          (1 - (perronRoot H.entrywiseAbs + ε)) / Fintype.card ι) ∧
      (let pUnif : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
       (∀ i, 0 < pUnif i) ∧ ∑ i, pUnif i = 1 ∧
         (1 - (perronRoot H.entrywiseAbs + ε)) * Finset.univ.inf' Finset.univ_nonempty pUnif =
           (1 - (perronRoot H.entrywiseAbs + ε)) / Fintype.card ι) := by
  obtain ⟨wε, hwε, hcol, hop⟩ :=
    exists_pos_weightedL1OpNorm_lt H (lt_add_of_pos_right (perronRoot H.entrywiseAbs) hε)
  have hH : weightedL1OpNorm wε H < 1 := hop.trans hρε
  have hα_le : ∀ {p : ι → ℝ}, (∀ i, 0 ≤ p i) →
      (1 - (perronRoot H.entrywiseAbs + ε)) * Finset.univ.inf' Finset.univ_nonempty p ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ p j / (1 - weightedL1ColSum wε H j)⁻¹) := fun {p} hp0 ↦ by
    refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    rw [div_inv_eq_mul, mul_comm (p j)]
    calc (1 - (perronRoot H.entrywiseAbs + ε)) * Finset.univ.inf' Finset.univ_nonempty p
        ≤ (1 - (perronRoot H.entrywiseAbs + ε)) * p j :=
            mul_le_mul_of_nonneg_left (Finset.inf'_le p (Finset.mem_univ j)) (sub_nonneg.mpr hρε.le)
      _ ≤ (1 - weightedL1ColSum wε H j) * p j :=
            mul_le_mul_of_nonneg_right (sub_le_sub_left (hcol j).le 1) (hp0 j)
  have hpow_le : ∀ {p : ι → ℝ}, (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → ∀ k : ℕ,
      (1 - Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦ p j / (1 - weightedL1ColSum wε H j)⁻¹)) ^ k ≤
        (1 - (1 - (perronRoot H.entrywiseAbs + ε)) *
          Finset.univ.inf' Finset.univ_nonempty p) ^ k := fun {p} hp0 hp1 k ↦ by
    have hle_one :
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ p j / (1 - weightedL1ColSum wε H j)⁻¹) ≤
          1 :=
      (weightedL1RandAlpha_le_opt hH hp1).trans
        (inv_sum_inv_one_sub_weightedL1ColSum_le_one (fun i ↦ (hwε i).le) hH)
    exact pow_le_pow_left₀ (sub_nonneg.mpr hle_one) (sub_le_sub_left (hα_le hp0) 1) k
  refine ⟨wε, hwε, hcol, hop, ?_, ?_,
    fun hp1 ↦ inf_mul_const_le_div_card (sub_nonneg.mpr hρε.le) hp1,
    uniform_probVec_inf_eq (1 - (perronRoot H.entrywiseAbs + ε))⟩
  · intro c x₀ p hp0 hp1 _ P ξ hξ hIndep hLaw k
    exact (integral_randRelaxIter_weightedL1_le hwε hH c x₀ hp0 hp1 hξ hIndep hLaw k).trans
      (mul_le_mul_of_nonneg_right (hpow_le hp0 hp1 k)
        (weightedL1VecNorm_nonneg (fun i ↦ (hwε i).le) _))
  · intro c x₀ p hp0 hp1 k
    exact (integral_randRelaxIter_randChoiceMeasure_weightedL1_le hwε hH c x₀ hp0 hp1 k).trans
      (mul_le_mul_of_nonneg_right (hpow_le hp0 hp1 k)
        (weightedL1VecNorm_nonneg (fun i ↦ (hwε i).le) _))

/-- Canonical `randChoiceMeasure` specialization of `exists_pos_weightedL1_randRelax_lt`
without an auxiliary probability space parameter. -/
theorem exists_pos_weightedL1_randChoiceMeasure_lt
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [SeminormedCommRing 𝕜]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {H : Matrix ι ι 𝕜} {ε : ℝ} (hε : 0 < ε) (hρε : perronRoot H.entrywiseAbs + ε < 1) :
    ∃ wε : ι → ℝ, (∀ i, 0 < wε i) ∧
      (∀ j, weightedL1ColSum wε H j < perronRoot H.entrywiseAbs + ε) ∧
      weightedL1OpNorm wε H < perronRoot H.entrywiseAbs + ε ∧
      (∀ (c x₀ : ι → 𝕜) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (k : ℕ),
        let αε := (1 - (perronRoot H.entrywiseAbs + ε)) * Finset.univ.inf' Finset.univ_nonempty p
        let ξ : ℕ → (ℕ → ι) → ι := fun n ω ↦ ω n
        ∫ ω, weightedL1VecNorm wε (precondResidual H c (randRelaxIter H c ξ x₀ k ω))
            ∂(randChoiceMeasure p hp0 hp1) ≤
          (1 - αε) ^ k * weightedL1VecNorm wε (precondResidual H c x₀)) := by
  obtain ⟨wε, hwε, hcol, hop, _, hcanon, _, _⟩ :=
    exists_pos_weightedL1_randRelax_lt (Ω := ℕ → ι) hε hρε
  exact ⟨wε, hwε, hcol, hop, hcanon⟩

end PerronWeightedRandomRelaxation

end Papers.arxiv_2209_03757
