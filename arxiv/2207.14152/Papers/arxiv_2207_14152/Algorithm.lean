module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.SymmetricOptimality
public import Papers.arxiv_2207_14152.HarmonicSequence

/-!
# Reconstruction, Local-Descent Algorithm, and Small Examples (`n = 5, 6, 9`)

This module formalizes Remark 4.8, the local-descent algorithm `(i)–(iv)` of
Subsection 4.9 (`algoCost`, `algoStep`, `algoRun`), its general termination and local-optimality
theorems for all $n \ge 4$, and the concrete Subsection 4.9 verifications for `n = 5`, `n = 6`, and
`n = 9` (including exact rational construction and uniqueness of `optimalSymmetricNineCodebook`).

## Main declarations

- `FEven_one_one`, `FOdd_one_one`: exact evaluations at `(1, 1)` resolving the Definition 4.6
  domain omission.
- `rem90_reconstruction_even`, `rem90_reconstruction_odd`: Remark 4.8 symmetric
  codebook reconstruction from `(k, m)` via Propositions 4.1–4.3 (and `(1, 1)`).
- `algoCost`, `algoStep`, `algoRun`, `algoStep_algoRun_eq`, `algoRun_local_min`: local-descent
  algorithm `(i)–(iv)` with termination in $\le \lfloor n / 2 \rfloor$ steps and local minimality.
- `algoRun_five`, `algoRun_six`, `algoRun_nine`, `optimalSymmetricNineCodebook`,
  `example_nine_means_symmetric`, `example_nine_left_card`: Subsection 4.9 results for
  `n = 5, 6, 9`.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 4 (Remark 4.8, lines 890–892): `FEven_one_one`, `FOdd_one_one`,
    `rem90_reconstruction_even`, `rem90_reconstruction_odd`.
  - Subsection 4.9 (`Algorithm`, `(i)–(iv)` and `n = 5, 6, 9`, lines 894–908): `algoCost`,
    `algoStep`, `algoRun`, `algoStep_algoRun_eq`, `algoRun_local_min`, `algoRun_five`,
    `algoRun_six`, `algoRun_nine`, `optimalSymmetricNineCodebook`, `example_nine_means_symmetric`.

## Formalization Notes

- Definition 4.6 excludes `(1, 1)` from the domain of $F(k, m)$, even though
  Subsection 4.9 invokes $F(1, 1)$ at `n = 5`; `FEven_one_one` and `FOdd_one_one` verify $F(1, 1)$
  is well-defined and equals $V_4$ and $V_5$.
- Algorithm `(ii)–(iii)` states `"replace k by k - 1 and return"` /
  `"replace k by k + 1 and return"`, which loops back to step `(ii)` (implemented iteratively by
  `algoRun`); also `FOdd 2 2 = ⊤` at `n = 9`, so `FOdd 1 3 = ⊤` is crucial for step `(ii)` to pass
  to `(iii)` (`2 → 3`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Exact Evaluations at `(1, 1)` and Remark 4.8 Reconstruction -/

private lemma isSymmetricCodebook_optimalFour : IsSymmetricCodebook optimalFourCodebook := by
  rw [isSymmetricCodebook_iff]
  ext x
  rw [Finset.mem_image, optimalFourCodebook_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inl (by ring)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(9 + Real.sqrt 2) / 8, Or.inr (Or.inr (Or.inr rfl)), by ring⟩
    · exact ⟨(3 + 3 * Real.sqrt 2) / 8, Or.inr (Or.inr (Or.inl rfl)), by ring⟩
    · exact ⟨3 * (3 - Real.sqrt 2) / 8, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨(3 - Real.sqrt 2) / 8, Or.inl rfl, by ring⟩

private lemma isSymmetricCodebook_optimalFive : IsSymmetricCodebook optimalFiveCodebook := by
  rw [isSymmetricCodebook_iff]
  ext x
  rw [Finset.mem_image, optimalFiveCodebook_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by ring))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inl (by ring)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(63 - 2 * Real.sqrt 5) / 44, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by ring⟩
    · exact ⟨(57 - 6 * Real.sqrt 5) / 44, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ring⟩
    · exact ⟨3 / 4, Or.inr (Or.inr (Or.inl rfl)), by ring⟩
    · exact ⟨3 * (3 + 2 * Real.sqrt 5) / 44, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨(3 + 2 * Real.sqrt 5) / 44, Or.inl rfl, by ring⟩

/-- `optimalFourCodebook` is an optimal symmetric $4$-means for `overlapUniformMeasure (1 / 2)`. -/
theorem optimalFour_symm :
    IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 4 optimalFourCodebook :=
  ⟨isSymmetricCodebook_optimalFour,
    by rw [optimalFourCodebook_card]; norm_num, by rw [optimalFourCodebook_card],
    fun _ _ h1 hn ↦ prop3_four_means.1.distortionError_le (Finset.card_pos.mp h1) hn⟩

/-- `optimalFiveCodebook` is an optimal symmetric $5$-means for `overlapUniformMeasure (1 / 2)`. -/
theorem optimalFive_symm :
    IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 5 optimalFiveCodebook :=
  ⟨isSymmetricCodebook_optimalFive,
    by rw [optimalFiveCodebook_card]; norm_num, by rw [optimalFiveCodebook_card],
    fun _ _ h1 hn ↦ prop4_five_means.1.distortionError_le (Finset.card_pos.mp h1) hn⟩

private lemma optimalFour_left_card :
    (optimalFourCodebook.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = 1 ∧
      (optimalFourCodebook.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = 1 := by
  have hs : (141421 : ℝ) / 100000 < Real.sqrt 2 ∧ Real.sqrt 2 < 141422 / 100000 :=
    ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141421 / 100000)) ▸
       Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
     (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141422 / 100000)) ▸
       Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩
  have h1 : optimalFourCodebook.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2) =
      {(3 - Real.sqrt 2) / 8} := by
    ext x; rw [Finset.mem_filter, Finset.mem_singleton, optimalFourCodebook_def]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h0, h12⟩
      · rfl
      · linarith
      · linarith
      · linarith
    · rintro rfl; exact ⟨Or.inl rfl, by linarith, by linarith⟩
  have h2 : optimalFourCodebook.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4) =
      {3 * (3 - Real.sqrt 2) / 8} := by
    ext x; rw [Finset.mem_filter, Finset.mem_singleton, optimalFourCodebook_def]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h12, h34⟩
      · linarith
      · rfl
      · linarith
      · linarith
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by linarith, by linarith⟩
  rw [h1, h2, Finset.card_singleton, Finset.card_singleton]; exact ⟨rfl, rfl⟩

/-- `optimalFiveCodebook` has $1$ site in $[0, 1/2]$ and $1$ site in $(1/2, 3/4)$. -/
theorem optimalFive_left_card :
    (optimalFiveCodebook.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = 1 ∧
      (optimalFiveCodebook.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = 1 := by
  have hs : (223606 : ℝ) / 100000 < Real.sqrt 5 ∧ Real.sqrt 5 < 223607 / 100000 :=
    ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223606 / 100000)) ▸
       Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
     (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223607 / 100000)) ▸
       Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩
  have h1 : optimalFiveCodebook.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2) =
      {(3 + 2 * Real.sqrt 5) / 44} := by
    ext x; rw [Finset.mem_filter, Finset.mem_singleton, optimalFiveCodebook_def]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, h0, h12⟩
      · rfl
      · linarith
      · linarith
      · linarith
      · linarith
    · rintro rfl; exact ⟨Or.inl rfl, by linarith, by linarith⟩
  have h2 : optimalFiveCodebook.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4) =
      {3 * (3 + 2 * Real.sqrt 5) / 44} := by
    ext x; rw [Finset.mem_filter, Finset.mem_singleton, optimalFiveCodebook_def]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, h12, h34⟩
      · linarith
      · rfl
      · linarith
      · linarith
      · linarith
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by linarith, by linarith⟩
  rw [h1, h2, Finset.card_singleton, Finset.card_singleton]; exact ⟨rfl, rfl⟩

/-- Exact evaluation at `(1, 1)` for even $n = 4$: `FEven 1 1 = V_4`. -/
theorem FEven_one_one :
    FEven 1 1 = (((19 - 12 * Real.sqrt 2) / 192 : ℝ) : WithTop ℝ) := by
  have h := isSymmSplitEven_and_centroidal_of_optimal (N := 2) le_rfl optimalFour_symm
  obtain ⟨hk, hm, -, -, hF⟩ := h
  rw [optimalFour_left_card.1, optimalFour_left_card.2] at hF
  rw [hF, prop3_four_means.1.distortionError_eq_quantizationError, prop3_four_means.2.1]

/-- Exact evaluation at `(1, 1)` for odd $n = 5$: `FOdd 1 1 = V_5`. -/
theorem FOdd_one_one :
    FOdd 1 1 = (((109 - 30 * Real.sqrt 5) / 5808 : ℝ) : WithTop ℝ) := by
  have h := isSymmSplitOdd_and_centroidal_of_optimal (N := 2) le_rfl optimalFive_symm
  obtain ⟨hk, hm, -, -, hF⟩ := h
  rw [optimalFive_left_card.1, optimalFive_left_card.2] at hF
  rw [hF, prop4_five_means.1.distortionError_eq_quantizationError, prop4_five_means.2.1]

/-- **Remark 4.8 (`08.02.2025.Overlap_mixed_distribution.tex:890-892`, even $n = 2N \ge 4$)**:
Given an optimal symmetric $2N$-means `α` with known counts `(k, m)` (`m = N - k`), `α` reconstructs
by reflection from `a : Fin k → ℝ` and `b : Fin m → ℝ`, satisfies the exact formulas of
Propositions 4.1–4.3 (or `(k, m) = (1, 1)`), and achieves distortion `FEven k m`. -/
theorem rem90_reconstruction_even {N : ℕ} (hN : 2 ≤ N) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * N) α) :
    let k := (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    let m := N - k
    1 ≤ k ∧ 1 ≤ m ∧ k + m = N ∧
    (∃ (a : Fin k → ℝ) (b : Fin m → ℝ),
      IsSymmSplitEven α a b ∧ IsCentroidalCodebook (overlapUniformMeasure (1 / 2)) α ∧
      (let L := Finset.univ.image a ∪ Finset.univ.image b
       α = L ∪ L.image (fun x ↦ 3 / 2 - x)) ∧
      FEven k m = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) ∧
      ((∀ hk2 : 2 ≤ k, m = 1 →
        ∃ b₁ : ℝ, (∀ j : Fin m, b j = b₁) ∧
          IsSymmSplitEven α a (fun _ : Fin 1 ↦ b₁) ∧
          let aPrev := a ⟨k - 2, by omega⟩
          let aₖ := a ⟨k - 1, by omega⟩
          ((aₖ + b₁) / 2 ≤ 1 / 2 →
            (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
            Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
            b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) (3 / 4)]) ∧
            critEqV1Even k 1 aₖ b₁ (3 / 4) ∧
            distortionError (overlapUniformMeasure (1 / 2)) α = V1Even k 1 aₖ b₁ (3 / 4)) ∧
          (1 / 2 ≤ (aₖ + b₁) / 2 →
            (∀ i : Fin (k - 1),
              a ⟨i.1, by omega⟩ =
                (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
            aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
              Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
            b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) (3 / 4)]) ∧
            critEqV2Even k 1 aPrev aₖ b₁ ∧
            distortionError (overlapUniformMeasure (1 / 2)) α = V2Even k 1 aPrev aₖ b₁)) ∧
       (k = 1 → ∀ hm2 : 2 ≤ m,
        ∃ a₁ : ℝ, (∀ i : Fin k, a i = a₁) ∧
          IsSymmSplitEven α (fun _ : Fin 1 ↦ a₁) b ∧
          let b₁ := b ⟨0, by omega⟩
          let b₂ := b ⟨1, by omega⟩
          ((a₁ + b₁) / 2 ≤ 1 / 2 →
            a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
            b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
              Icc ((a₁ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
            (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
              (b₁ + b₂) / 2 +
                (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - (b₁ + b₂) / 2)) ∧
            critEqV1Even 1 m a₁ b₁ b₂ ∧
            distortionError (overlapUniformMeasure (1 / 2)) α = V1Even 1 m a₁ b₁ b₂) ∧
          (1 / 2 ≤ (a₁ + b₁) / 2 →
            a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
            (∀ j : Fin m, b j =
              (a₁ + b₁) / 2 +
                (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) * (3 / 4 - (a₁ + b₁) / 2)) ∧
            Finset.univ.image b = uniformIntervalCodebook ((a₁ + b₁) / 2) (3 / 4) m ∧
            critEqV2Even 1 m 0 a₁ b₁ ∧
            distortionError (overlapUniformMeasure (1 / 2)) α = V2Even 1 m 0 a₁ b₁)) ∧
       (∀ hk2 : 2 ≤ k, ∀ hm2 : 2 ≤ m,
        let aPrev := a ⟨k - 2, by omega⟩
        let aₖ := a ⟨k - 1, by omega⟩
        let b₁ := b ⟨0, by omega⟩
        let b₂ := b ⟨1, by omega⟩
        ((aₖ + b₁) / 2 ≤ 1 / 2 →
          (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
          Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
          b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
            Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
          (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
            (b₁ + b₂) / 2 +
              (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - (b₁ + b₂) / 2)) ∧
          critEqV1Even k m aₖ b₁ b₂ ∧
          distortionError (overlapUniformMeasure (1 / 2)) α = V1Even k m aₖ b₁ b₂) ∧
        (1 / 2 ≤ (aₖ + b₁) / 2 →
          (∀ i : Fin (k - 1),
            a ⟨i.1, by omega⟩ =
              (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
          aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
            Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
          (∀ j : Fin m, b j =
            (aₖ + b₁) / 2 +
              (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) * (3 / 4 - (aₖ + b₁) / 2)) ∧
          Finset.univ.image b = uniformIntervalCodebook ((aₖ + b₁) / 2) (3 / 4) m ∧
          critEqV2Even k m aPrev aₖ b₁ ∧
          distortionError (overlapUniformMeasure (1 / 2)) α = V2Even k m aPrev aₖ b₁)) ∧
       (k = 1 → m = 1 → α = optimalFourCodebook ∧
        distortionError (overlapUniformMeasure (1 / 2)) α =
          (19 - 12 * Real.sqrt 2) / 192))) := by
  intro k m
  obtain ⟨hk1, hm1, hkm, ⟨_, _, a, b, hsplit, hcent, -, -⟩, hFEven⟩ :=
    isSymmSplitEven_and_centroidal_of_optimal hN hopt
  have hm_eq : (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = m := by omega
  have hmain : ∀ {m' : ℕ} (hm_eq : m' = m) (hm1' : 1 ≤ m') (b' : Fin m' → ℝ),
      IsSymmSplitEven α a b' → k + m' = N →
      FEven k m' = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) →
      1 ≤ k ∧ 1 ≤ m ∧ k + m = N ∧
      (∃ (a : Fin k → ℝ) (b : Fin m → ℝ),
        IsSymmSplitEven α a b ∧ IsCentroidalCodebook (overlapUniformMeasure (1 / 2)) α ∧
        (let L := Finset.univ.image a ∪ Finset.univ.image b
         α = L ∪ L.image (fun x ↦ 3 / 2 - x)) ∧
        FEven k m = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) ∧
        ((∀ hk2 : 2 ≤ k, m = 1 →
          ∃ b₁ : ℝ, (∀ j : Fin m, b j = b₁) ∧
            IsSymmSplitEven α a (fun _ : Fin 1 ↦ b₁) ∧
            let aPrev := a ⟨k - 2, by omega⟩
            let aₖ := a ⟨k - 1, by omega⟩
            ((aₖ + b₁) / 2 ≤ 1 / 2 →
              (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
              Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
              b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) (3 / 4)]) ∧
              critEqV1Even k 1 aₖ b₁ (3 / 4) ∧
              distortionError (overlapUniformMeasure (1 / 2)) α = V1Even k 1 aₖ b₁ (3 / 4)) ∧
            (1 / 2 ≤ (aₖ + b₁) / 2 →
              (∀ i : Fin (k - 1),
                a ⟨i.1, by omega⟩ =
                  (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
              aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
                Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
              b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc ((aₖ + b₁) / 2) (3 / 4)]) ∧
              critEqV2Even k 1 aPrev aₖ b₁ ∧
              distortionError (overlapUniformMeasure (1 / 2)) α = V2Even k 1 aPrev aₖ b₁)) ∧
         (k = 1 → ∀ hm2 : 2 ≤ m,
          ∃ a₁ : ℝ, (∀ i : Fin k, a i = a₁) ∧
            IsSymmSplitEven α (fun _ : Fin 1 ↦ a₁) b ∧
            let b₁ := b ⟨0, by omega⟩
            let b₂ := b ⟨1, by omega⟩
            ((a₁ + b₁) / 2 ≤ 1 / 2 →
              a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
              b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
                Icc ((a₁ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
              (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
                (b₁ + b₂) / 2 +
                  (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - (b₁ + b₂) / 2)) ∧
              critEqV1Even 1 m a₁ b₁ b₂ ∧
              distortionError (overlapUniformMeasure (1 / 2)) α = V1Even 1 m a₁ b₁ b₂) ∧
            (1 / 2 ≤ (a₁ + b₁) / 2 →
              a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
              (∀ j : Fin m, b j =
                (a₁ + b₁) / 2 +
                  (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) * (3 / 4 - (a₁ + b₁) / 2)) ∧
              Finset.univ.image b = uniformIntervalCodebook ((a₁ + b₁) / 2) (3 / 4) m ∧
              critEqV2Even 1 m 0 a₁ b₁ ∧
              distortionError (overlapUniformMeasure (1 / 2)) α = V2Even 1 m 0 a₁ b₁)) ∧
         (∀ hk2 : 2 ≤ k, ∀ hm2 : 2 ≤ m,
          let aPrev := a ⟨k - 2, by omega⟩
          let aₖ := a ⟨k - 1, by omega⟩
          let b₁ := b ⟨0, by omega⟩
          let b₂ := b ⟨1, by omega⟩
          ((aₖ + b₁) / 2 ≤ 1 / 2 →
            (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
            Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
            b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
              Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
            (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
              (b₁ + b₂) / 2 +
                (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - (b₁ + b₂) / 2)) ∧
            critEqV1Even k m aₖ b₁ b₂ ∧
            distortionError (overlapUniformMeasure (1 / 2)) α = V1Even k m aₖ b₁ b₂) ∧
          (1 / 2 ≤ (aₖ + b₁) / 2 →
            (∀ i : Fin (k - 1),
              a ⟨i.1, by omega⟩ =
                (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
            aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
              Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
            (∀ j : Fin m, b j =
              (aₖ + b₁) / 2 +
                (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) * (3 / 4 - (aₖ + b₁) / 2)) ∧
            Finset.univ.image b = uniformIntervalCodebook ((aₖ + b₁) / 2) (3 / 4) m ∧
            critEqV2Even k m aPrev aₖ b₁ ∧
            distortionError (overlapUniformMeasure (1 / 2)) α = V2Even k m aPrev aₖ b₁)) ∧
         (k = 1 → m = 1 → α = optimalFourCodebook ∧
          distortionError (overlapUniformMeasure (1 / 2)) α =
            (19 - 12 * Real.sqrt 2) / 192))) := by
    rintro _ rfl hm1' b' hsplit' hkm' hFEven'
    have ⟨hsym, hIoo, ha_m, ha_r, ha_in, hb_m, hb_r, hb_in, hleft⟩ := hsplit'
    have hrecon : α = (Finset.univ.image a ∪ Finset.univ.image b') ∪
        (Finset.univ.image a ∪ Finset.univ.image b').image (fun x ↦ 3 / 2 - x) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · by_cases hx34 : x ≤ 3 / 4
        · exact Or.inl (hleft x hx hx34)
        · exact Or.inr ⟨3 / 2 - x, hleft (3 / 2 - x) ((hsym x).mp hx) (by linarith), by ring⟩
      · rcases hx with (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨_, (⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
        exacts [ha_in i, hb_in j, (hsym _).mp (ha_in i), (hsym _).mp (hb_in j)]
    refine ⟨hk1, hm1', hkm', ⟨a, b', hsplit', hcent, hrecon, hFEven', ?_, ?_, ?_, ?_⟩⟩
    · intro hk2 hm1''
      have hsplit1 : IsSymmSplitEven α a (fun _ : Fin 1 ↦ b' ⟨0, by omega⟩) := by
        refine ⟨hsym, hIoo, ha_m, ha_r, ha_in,
          fun i j hij ↦ absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ hij) (lt_irrefl _),
          fun _ ↦ hb_r ⟨0, by omega⟩, fun _ ↦ hb_in ⟨0, by omega⟩, fun x hx hx34 ↦ ?_⟩
        rcases hleft x hx hx34 with hxa | ⟨j, rfl⟩
        · exact Or.inl hxa
        · exact Or.inr ⟨0, congrArg b' (Fin.ext (by have := j.2; dsimp; omega))⟩
      exact ⟨b' ⟨0, by omega⟩, fun j ↦ congrArg b' (Fin.ext (by have := j.2; dsimp; omega)),
        hsplit1, prop71_even hk2 hsplit1 hcent⟩
    · intro hk1' hm2
      have hsplit2 : IsSymmSplitEven α (fun _ : Fin 1 ↦ a ⟨0, by omega⟩) b' := by
        refine ⟨hsym, hIoo,
          fun i j hij ↦ absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ hij) (lt_irrefl _),
          fun _ ↦ ha_r ⟨0, by omega⟩, fun _ ↦ ha_in ⟨0, by omega⟩,
          hb_m, hb_r, hb_in, fun x hx hx34 ↦ ?_⟩
        rcases hleft x hx hx34 with ⟨i, rfl⟩ | hxb
        · exact Or.inl ⟨0, congrArg a (Fin.ext (by have := i.2; dsimp; omega))⟩
        · exact Or.inr hxb
      exact ⟨a ⟨0, by omega⟩, fun i ↦ congrArg a (Fin.ext (by have := i.2; dsimp; omega)),
        hsplit2, prop72_even hm2 hsplit2 hcent⟩
    · exact fun hk2 hm2 ↦ prop73_even hk2 hm2 hsplit' hcent
    · intro hk1' hm1''
      have hN2 : N = 2 := by omega
      subst hN2
      have hα_eq : α = optimalFourCodebook := by
        refine prop3_four_means.2.2 α (isOptimalNMeans_iff_distortionError_eq_quantizationError.mpr
          ⟨Finset.card_pos.mp hopt.2.1, hopt.2.2.1, le_antisymm ?_
            (quantizationError_le_distortionError (Finset.card_pos.mp hopt.2.1) hopt.2.2.1)⟩)
        have hle4 := hopt.2.2.2 optimalFourCodebook isSymmetricCodebook_optimalFour
          (by rw [optimalFourCodebook_card]; norm_num) (by rw [optimalFourCodebook_card])
        exact hle4.trans_eq prop3_four_means.1.distortionError_eq_quantizationError
      exact ⟨hα_eq, by rw [hα_eq, prop3_four_means.1.distortionError_eq_quantizationError,
        prop3_four_means.2.1]⟩
  exact hmain hm_eq hm1 b hsplit hkm hFEven

/-- **Remark 4.8 (`08.02.2025.Overlap_mixed_distribution.tex:890-892`, odd $n = 2N + 1 \ge 5$)**:
Given an optimal symmetric $(2N + 1)$-means `α` with known counts `(k, m)` (`m = N - k`), `α`
reconstructs by reflection from `a : Fin k → ℝ`, `b : Fin m → ℝ`, and `3 / 4`, satisfies
Propositions 4.1–4.3 (or `(k, m) = (1, 1)`), and achieves distortion `FOdd k m`. -/
theorem rem90_reconstruction_odd {N : ℕ} (hN : 2 ≤ N) {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) (2 * N + 1) α) :
    let k := (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card
    let m := N - k
    1 ≤ k ∧ 1 ≤ m ∧ k + m = N ∧
    (∃ (a : Fin k → ℝ) (b : Fin m → ℝ),
      IsSymmSplitOdd α a b ∧ IsCentroidalCodebook (overlapUniformMeasure (1 / 2)) α ∧
      (let L := insert (3 / 4 : ℝ) (Finset.univ.image a ∪ Finset.univ.image b)
       α = L ∪ L.image (fun x ↦ 3 / 2 - x)) ∧
      FOdd k m = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) ∧
      ((∀ hk2 : 2 ≤ k, m = 1 →
        ∃ b₁ : ℝ, (∀ j : Fin m, b j = b₁) ∧
          IsSymmSplitOdd α a (fun _ : Fin 1 ↦ b₁) ∧
          let aPrev := a ⟨k - 2, by omega⟩
          let aₖ := a ⟨k - 1, by omega⟩
          ((aₖ + b₁) / 2 ≤ 1 / 2 →
            (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
            Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
            b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
              Icc ((aₖ + b₁) / 2) ((b₁ + 3 / 4) / 2)]) ∧
            critEqV1Odd k 1 aₖ b₁ (3 / 4) ∧
            distortionError (overlapUniformMeasure (1 / 2)) α = V1Odd k 1 aₖ b₁ (3 / 4)) ∧
          (1 / 2 ≤ (aₖ + b₁) / 2 →
            (∀ i : Fin (k - 1),
              a ⟨i.1, by omega⟩ =
                (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
            aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
              Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
            b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
              Icc ((aₖ + b₁) / 2) ((b₁ + 3 / 4) / 2)]) ∧
            critEqV2Odd k 1 aPrev aₖ b₁ ∧
            distortionError (overlapUniformMeasure (1 / 2)) α = V2Odd k 1 aPrev aₖ b₁)) ∧
       (k = 1 → ∀ hm2 : 2 ≤ m,
        ∃ a₁ : ℝ, (∀ i : Fin k, a i = a₁) ∧
          IsSymmSplitOdd α (fun _ : Fin 1 ↦ a₁) b ∧
          let b₁ := b ⟨0, by omega⟩
          let b₂ := b ⟨1, by omega⟩
          ((a₁ + b₁) / 2 ≤ 1 / 2 →
            a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
            b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
              Icc ((a₁ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
            (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
              (b₁ + b₂) / 2 +
                (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - b₂)) ∧
            critEqV1Odd 1 m a₁ b₁ b₂ ∧
            distortionError (overlapUniformMeasure (1 / 2)) α = V1Odd 1 m a₁ b₁ b₂) ∧
          (1 / 2 ≤ (a₁ + b₁) / 2 →
            a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
            (∀ j : Fin m, b j =
              (a₁ + b₁) / 2 +
                (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) * (3 / 4 - b₁)) ∧
            insert (3 / 4 : ℝ) (Finset.univ.image b) =
              rightEndpointUniformCodebook ((a₁ + b₁) / 2) (3 / 4) m ∧
            critEqV2Odd 1 m 0 a₁ b₁ ∧
            distortionError (overlapUniformMeasure (1 / 2)) α = V2Odd 1 m 0 a₁ b₁)) ∧
       (∀ hk2 : 2 ≤ k, ∀ hm2 : 2 ≤ m,
        let aPrev := a ⟨k - 2, by omega⟩
        let aₖ := a ⟨k - 1, by omega⟩
        let b₁ := b ⟨0, by omega⟩
        let b₂ := b ⟨1, by omega⟩
        ((aₖ + b₁) / 2 ≤ 1 / 2 →
          (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
          Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
          b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
            Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
          (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
            (b₁ + b₂) / 2 +
              (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - b₂)) ∧
          critEqV1Odd k m aₖ b₁ b₂ ∧
          distortionError (overlapUniformMeasure (1 / 2)) α = V1Odd k m aₖ b₁ b₂) ∧
        (1 / 2 ≤ (aₖ + b₁) / 2 →
          (∀ i : Fin (k - 1),
            a ⟨i.1, by omega⟩ =
              (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
          aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
            Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
          (∀ j : Fin m, b j =
            (aₖ + b₁) / 2 +
              (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) * (3 / 4 - b₁)) ∧
          insert (3 / 4 : ℝ) (Finset.univ.image b) =
            rightEndpointUniformCodebook ((aₖ + b₁) / 2) (3 / 4) m ∧
          critEqV2Odd k m aPrev aₖ b₁ ∧
          distortionError (overlapUniformMeasure (1 / 2)) α = V2Odd k m aPrev aₖ b₁)) ∧
       (k = 1 → m = 1 → α = optimalFiveCodebook ∧
        distortionError (overlapUniformMeasure (1 / 2)) α =
          (109 - 30 * Real.sqrt 5) / 5808))) := by
  intro k m
  obtain ⟨hk1, hm1, hkm, ⟨_, _, a, b, hsplit, hcent, -, -⟩, hFOdd⟩ :=
    isSymmSplitOdd_and_centroidal_of_optimal hN hopt
  have hm_eq : (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = m := by omega
  have hmain : ∀ {m' : ℕ} (hm_eq : m' = m) (hm1' : 1 ≤ m') (b' : Fin m' → ℝ),
      IsSymmSplitOdd α a b' → k + m' = N →
      FOdd k m' = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) →
      1 ≤ k ∧ 1 ≤ m ∧ k + m = N ∧
      (∃ (a : Fin k → ℝ) (b : Fin m → ℝ),
        IsSymmSplitOdd α a b ∧ IsCentroidalCodebook (overlapUniformMeasure (1 / 2)) α ∧
        (let L := insert (3 / 4 : ℝ) (Finset.univ.image a ∪ Finset.univ.image b)
         α = L ∪ L.image (fun x ↦ 3 / 2 - x)) ∧
        FOdd k m = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) ∧
        ((∀ hk2 : 2 ≤ k, m = 1 →
          ∃ b₁ : ℝ, (∀ j : Fin m, b j = b₁) ∧
            IsSymmSplitOdd α a (fun _ : Fin 1 ↦ b₁) ∧
            let aPrev := a ⟨k - 2, by omega⟩
            let aₖ := a ⟨k - 1, by omega⟩
            ((aₖ + b₁) / 2 ≤ 1 / 2 →
              (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
              Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
              b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
                Icc ((aₖ + b₁) / 2) ((b₁ + 3 / 4) / 2)]) ∧
              critEqV1Odd k 1 aₖ b₁ (3 / 4) ∧
              distortionError (overlapUniformMeasure (1 / 2)) α = V1Odd k 1 aₖ b₁ (3 / 4)) ∧
            (1 / 2 ≤ (aₖ + b₁) / 2 →
              (∀ i : Fin (k - 1),
                a ⟨i.1, by omega⟩ =
                  (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
              aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
                Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
              b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
                Icc ((aₖ + b₁) / 2) ((b₁ + 3 / 4) / 2)]) ∧
              critEqV2Odd k 1 aPrev aₖ b₁ ∧
              distortionError (overlapUniformMeasure (1 / 2)) α = V2Odd k 1 aPrev aₖ b₁)) ∧
         (k = 1 → ∀ hm2 : 2 ≤ m,
          ∃ a₁ : ℝ, (∀ i : Fin k, a i = a₁) ∧
            IsSymmSplitOdd α (fun _ : Fin 1 ↦ a₁) b ∧
            let b₁ := b ⟨0, by omega⟩
            let b₂ := b ⟨1, by omega⟩
            ((a₁ + b₁) / 2 ≤ 1 / 2 →
              a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
              b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
                Icc ((a₁ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
              (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
                (b₁ + b₂) / 2 +
                  (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - b₂)) ∧
              critEqV1Odd 1 m a₁ b₁ b₂ ∧
              distortionError (overlapUniformMeasure (1 / 2)) α = V1Odd 1 m a₁ b₁ b₂) ∧
            (1 / 2 ≤ (a₁ + b₁) / 2 →
              a₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|Icc 0 ((a₁ + b₁) / 2)]) ∧
              (∀ j : Fin m, b j =
                (a₁ + b₁) / 2 +
                  (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) * (3 / 4 - b₁)) ∧
              insert (3 / 4 : ℝ) (Finset.univ.image b) =
                rightEndpointUniformCodebook ((a₁ + b₁) / 2) (3 / 4) m ∧
              critEqV2Odd 1 m 0 a₁ b₁ ∧
              distortionError (overlapUniformMeasure (1 / 2)) α = V2Odd 1 m 0 a₁ b₁)) ∧
         (∀ hk2 : 2 ≤ k, ∀ hm2 : 2 ≤ m,
          let aPrev := a ⟨k - 2, by omega⟩
          let aₖ := a ⟨k - 1, by omega⟩
          let b₁ := b ⟨0, by omega⟩
          let b₂ := b ⟨1, by omega⟩
          ((aₖ + b₁) / 2 ≤ 1 / 2 →
            (∀ i : Fin k, a i = (2 * (i.1 : ℝ) + 1) * (aₖ + b₁) / (4 * (k : ℝ))) ∧
            Finset.univ.image a = uniformIntervalCodebook 0 ((aₖ + b₁) / 2) k ∧
            b₁ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
              Icc ((aₖ + b₁) / 2) ((b₁ + b₂) / 2)]) ∧
            (∀ j : Fin (m - 1), b ⟨j.1 + 1, by omega⟩ =
              (b₁ + b₂) / 2 +
                (2 * (j.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) * (3 / 4 - b₂)) ∧
            critEqV1Odd k m aₖ b₁ b₂ ∧
            distortionError (overlapUniformMeasure (1 / 2)) α = V1Odd k m aₖ b₁ b₂) ∧
          (1 / 2 ≤ (aₖ + b₁) / 2 →
            (∀ i : Fin (k - 1),
              a ⟨i.1, by omega⟩ =
                (2 * (i.1 : ℝ) + 1) * (aPrev + aₖ) / (4 * ((k : ℝ) - 1))) ∧
            aₖ = ∫ x, x ∂((overlapUniformMeasure (1 / 2))[|
              Icc ((aPrev + aₖ) / 2) ((aₖ + b₁) / 2)]) ∧
            (∀ j : Fin m, b j =
              (aₖ + b₁) / 2 +
                (2 * (j.1 : ℝ) + 1) / (2 * (m : ℝ)) * (3 / 4 - b₁)) ∧
            insert (3 / 4 : ℝ) (Finset.univ.image b) =
              rightEndpointUniformCodebook ((aₖ + b₁) / 2) (3 / 4) m ∧
            critEqV2Odd k m aPrev aₖ b₁ ∧
            distortionError (overlapUniformMeasure (1 / 2)) α = V2Odd k m aPrev aₖ b₁)) ∧
         (k = 1 → m = 1 → α = optimalFiveCodebook ∧
          distortionError (overlapUniformMeasure (1 / 2)) α =
            (109 - 30 * Real.sqrt 5) / 5808))) := by
    rintro _ rfl hm1' b' hsplit' hkm' hFOdd'
    have ⟨hsym, hIoo, h34, ha_m, ha_r, ha_in, hb_m, hb_r, hb_in, hleft⟩ := hsplit'
    have hrecon : α = insert (3 / 4 : ℝ) (Finset.univ.image a ∪ Finset.univ.image b') ∪
        (insert (3 / 4 : ℝ) (Finset.univ.image a ∪ Finset.univ.image b')).image
          (fun x ↦ 3 / 2 - x) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases lt_trichotomy x (3 / 4) with hlt | rfl | hgt
        · exact Or.inl (Or.inr (hleft x hx hlt))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨3 / 2 - x, Or.inr (hleft (3 / 2 - x) ((hsym x).mp hx) (by linarith)),
            by ring⟩
      · rcases hx with (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨_, (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
        · exact h34
        · exact ha_in i
        · exact hb_in j
        · simpa using (hsym (3 / 4)).mp h34
        · exact (hsym _).mp (ha_in i)
        · exact (hsym _).mp (hb_in j)
    refine ⟨hk1, hm1', hkm', ⟨a, b', hsplit', hcent, hrecon, hFOdd', ?_, ?_, ?_, ?_⟩⟩
    · intro hk2 hm1''
      have hsplit1 : IsSymmSplitOdd α a (fun _ : Fin 1 ↦ b' ⟨0, by omega⟩) := by
        refine ⟨hsym, hIoo, h34, ha_m, ha_r, ha_in,
          fun i j hij ↦ absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ hij) (lt_irrefl _),
          fun _ ↦ hb_r ⟨0, by omega⟩, fun _ ↦ hb_in ⟨0, by omega⟩, fun x hx hx34 ↦ ?_⟩
        rcases hleft x hx hx34 with hxa | ⟨j, rfl⟩
        · exact Or.inl hxa
        · exact Or.inr ⟨0, congrArg b' (Fin.ext (by have := j.2; dsimp; omega))⟩
      exact ⟨b' ⟨0, by omega⟩, fun j ↦ congrArg b' (Fin.ext (by have := j.2; dsimp; omega)),
        hsplit1, prop71_odd hk2 hsplit1 hcent⟩
    · intro hk1' hm2
      have hsplit2 : IsSymmSplitOdd α (fun _ : Fin 1 ↦ a ⟨0, by omega⟩) b' := by
        refine ⟨hsym, hIoo, h34,
          fun i j hij ↦ absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ hij) (lt_irrefl _),
          fun _ ↦ ha_r ⟨0, by omega⟩, fun _ ↦ ha_in ⟨0, by omega⟩,
          hb_m, hb_r, hb_in, fun x hx hx34 ↦ ?_⟩
        rcases hleft x hx hx34 with ⟨i, rfl⟩ | hxb
        · exact Or.inl ⟨0, congrArg a (Fin.ext (by have := i.2; dsimp; omega))⟩
        · exact Or.inr hxb
      exact ⟨a ⟨0, by omega⟩, fun i ↦ congrArg a (Fin.ext (by have := i.2; dsimp; omega)),
        hsplit2, prop72_odd hm2 hsplit2 hcent⟩
    · exact fun hk2 hm2 ↦ prop73_odd hk2 hm2 hsplit' hcent
    · intro hk1' hm1''
      have hN2 : N = 2 := by omega
      subst hN2
      have hα_eq : α = optimalFiveCodebook := by
        refine prop4_five_means.2.2 α (isOptimalNMeans_iff_distortionError_eq_quantizationError.mpr
          ⟨Finset.card_pos.mp hopt.2.1, hopt.2.2.1, le_antisymm ?_
            (quantizationError_le_distortionError (Finset.card_pos.mp hopt.2.1) hopt.2.2.1)⟩)
        have hle5 := hopt.2.2.2 optimalFiveCodebook isSymmetricCodebook_optimalFive
          (by rw [optimalFiveCodebook_card]; norm_num) (by rw [optimalFiveCodebook_card])
        exact hle5.trans_eq prop4_five_means.1.distortionError_eq_quantizationError
      exact ⟨hα_eq, by rw [hα_eq, prop4_five_means.1.distortionError_eq_quantizationError,
        prop4_five_means.2.1]⟩
  exact hmain hm_eq hm1 b hsplit hkm hFOdd

/-! ### Local-Descent Algorithm `(i)–(iv)` (`algoCost`, `algoStep`, `algoRun`) -/

/-- Parity-indexed objective function $F(k, \lfloor n/2 \rfloor - k)$ on $1 \le k < \lfloor n/2
\rfloor$ (`⊤` outside the admissible range). -/
@[expose] noncomputable def algoCost (n k : ℕ) : WithTop ℝ :=
  if 1 ≤ k ∧ k < n / 2 then
    if Even n then FEven k (n / 2 - k) else FOdd k (n / 2 - k)
  else ⊤

/-- Definitional equation for `algoCost`. -/
theorem algoCost_def (n k : ℕ) :
    algoCost n k =
      if 1 ≤ k ∧ k < n / 2 then
        if Even n then FEven k (n / 2 - k) else FOdd k (n / 2 - k)
      else ⊤ :=
  rfl

/-- Evaluation of `algoCost` for even `n`. -/
theorem algoCost_even {n k : ℕ} (hn : Even n) (hk1 : 1 ≤ k) (hkN : k < n / 2) :
    algoCost n k = FEven k (n / 2 - k) := by
  rw [algoCost_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk1, hkN⟩ h,
    ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Evaluation of `algoCost` for odd `n`. -/
theorem algoCost_odd {n k : ℕ} (hn : ¬ Even n) (hk1 : 1 ≤ k) (hkN : k < n / 2) :
    algoCost n k = FOdd k (n / 2 - k) := by
  rw [algoCost_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk1, hkN⟩ h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- Outside `1 ≤ k < n / 2`, `algoCost n k = ⊤`. -/
theorem algoCost_eq_top_of_not_mem {n k : ℕ} (h : ¬ (1 ≤ k ∧ k < n / 2)) :
    algoCost n k = ⊤ := by
  rw [algoCost_def, ite_eq_right_iff.mpr fun hk ↦ absurd hk h]

/-- Single iteration of steps `(ii)–(iii)` of the Subsection 4.9 local-descent algorithm. -/
@[expose] noncomputable def algoStep (n k : ℕ) : ℕ :=
  @ite ℕ (algoCost n (k - 1) < algoCost n k) (Classical.propDecidable _) (k - 1)
    (@ite ℕ (algoCost n (k + 1) < algoCost n k) (Classical.propDecidable _) (k + 1) k)

/-- Definitional equation for `algoStep`. -/
theorem algoStep_def (n k : ℕ) :
    algoStep n k =
      @ite ℕ (algoCost n (k - 1) < algoCost n k) (Classical.propDecidable _) (k - 1)
        (@ite ℕ (algoCost n (k + 1) < algoCost n k) (Classical.propDecidable _) (k + 1) k) :=
  rfl

/-- Full execution of Subsection 4.9 Algorithm `(i)–(iv)`: start at $k = a(n)$ and iterate
`algoStep n` for $\lfloor n/2 \rfloor$ steps until termination. -/
@[expose] noncomputable def algoRun (n : ℕ) : ℕ :=
  (algoStep n)^[n / 2] (aSeq n)

/-- Definitional equation for `algoRun`. -/
theorem algoRun_def (n : ℕ) : algoRun n = (algoStep n)^[n / 2] (aSeq n) :=
  rfl

/-- Stepping via `algoStep` preserves admissibility `1 ≤ k < n / 2`. -/
theorem algoStep_mem_Ico {n k : ℕ} (hk : 1 ≤ k ∧ k < n / 2) :
    1 ≤ algoStep n k ∧ algoStep n k < n / 2 := by
  rw [algoStep_def]
  split_ifs with h1 h2
  · have hlt : algoCost n (k - 1) < ⊤ := h1.trans_le le_top
    by_contra hbad
    rw [algoCost_eq_top_of_not_mem hbad] at hlt
    exact (lt_irrefl ⊤) hlt
  · have hlt : algoCost n (k + 1) < ⊤ := h2.trans_le le_top
    by_contra hbad
    rw [algoCost_eq_top_of_not_mem hbad] at hlt
    exact (lt_irrefl ⊤) hlt
  · exact hk

/-- Every non-fixed `algoStep` strictly decreases `algoCost n`. -/
theorem algoCost_algoStep_lt {n k : ℕ} (hne : algoStep n k ≠ k) :
    algoCost n (algoStep n k) < algoCost n k := by
  by_cases h1 : algoCost n (k - 1) < algoCost n k
  · simp [algoStep_def, h1]
  · by_cases h2 : algoCost n (k + 1) < algoCost n k
    · simp [algoStep_def, h1, h2]
    · exact absurd (by simp [algoStep_def, h1, h2]) hne

/-- `algoStep` never increases `algoCost n`. -/
theorem algoCost_algoStep_le (n k : ℕ) : algoCost n (algoStep n k) ≤ algoCost n k := by
  by_cases h : algoStep n k = k
  · rw [h]
  · exact (algoCost_algoStep_lt h).le

/-- Fixed-point characterization of `algoStep`. -/
theorem algoStep_eq_self_iff (n k : ℕ) :
    algoStep n k = k ↔
      ¬ algoCost n (k - 1) < algoCost n k ∧ ¬ algoCost n (k + 1) < algoCost n k := by
  rw [algoStep_def]
  split_ifs with h1 h2
  · have hk1 : algoCost n (k - 1) < ⊤ := h1.trans_le le_top
    have hk_ge : 1 ≤ k - 1 := by
      by_contra hlt
      rw [algoCost_eq_top_of_not_mem (by omega)] at hk1
      exact (lt_irrefl ⊤) hk1
    exact ⟨fun h ↦ absurd h (by omega), fun ⟨hn1, _⟩ ↦ absurd h1 hn1⟩
  · exact ⟨fun h ↦ absurd h (by omega), fun ⟨_, hn2⟩ ↦ absurd h2 hn2⟩
  · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩

/-- Fixed points of `algoStep` remain stationary under all iterates. -/
theorem algoStep_fixed_iterate {n k : ℕ} (hfix : algoStep n k = k) (m : ℕ) :
    (algoStep n)^[m] k = k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]

/-- Trace helper: if `t ≤ n / 2` steps reach a fixed point `k*`, then `algoRun n = k*`. -/
theorem algoRun_eq_of_iterate {n t kStar : ℕ} (ht : t ≤ n / 2)
    (htrace : (algoStep n)^[t] (aSeq n) = kStar) (hfix : algoStep n kStar = kStar) :
    algoRun n = kStar := by
  rw [algoRun_def, ← Nat.sub_add_cancel ht, Function.iterate_add_apply, htrace,
    algoStep_fixed_iterate hfix]

private lemma algoIterate_mem_Ico {n : ℕ} (hn : 4 ≤ n) (t : ℕ) :
    1 ≤ (algoStep n)^[t] (aSeq n) ∧ (algoStep n)^[t] (aSeq n) < n / 2 := by
  induction t with
  | zero => exact aSeq_bounds hn
  | succ t ih => rw [Function.iterate_succ_apply']; exact algoStep_mem_Ico ih

/-- Algorithm `(i)–(iv)` always reaches a fixed point within `≤ n / 2` steps for all `n ≥ 4`. -/
theorem algoStep_algoRun_eq {n : ℕ} (hn : 4 ≤ n) :
    algoStep n (algoRun n) = algoRun n := by
  by_contra hnot
  let x : ℕ → ℕ := fun t ↦ (algoStep n)^[t] (aSeq n)
  have hnot_lt : ∀ t ≤ n / 2, algoStep n (x t) ≠ x t := by
    intro t ht heq
    have hrun : algoRun n = x t := by
      rw [algoRun_def]
      dsimp only [x]
      rw [show n / 2 = (n / 2 - t) + t by omega, Function.iterate_add_apply]
      exact algoStep_fixed_iterate heq (n / 2 - t)
    rw [← hrun] at heq
    exact hnot heq
  have hstrict : ∀ s t, s < t → t ≤ n / 2 → algoCost n (x t) < algoCost n (x s) := by
    intro s t hst ht
    have hstep : ∀ d, s + d ≤ n / 2 → algoStep n (x s) ≠ x s →
        algoCost n (x (s + d + 1)) < algoCost n (x s) := by
      intro d hd h0
      induction d with
      | zero =>
          have hx1 : x (s + 0 + 1) = algoStep n (x s) := by
            dsimp only [x]; rw [Nat.add_zero, Function.iterate_succ_apply']
          rw [hx1]
          exact algoCost_algoStep_lt h0
      | succ d ih =>
          have hs' := ih (by omega)
          have hx_next : x (s + (d + 1) + 1) = algoStep n (x (s + d + 1)) := by
            dsimp only [x]
            rw [show s + (d + 1) + 1 = (s + d + 1) + 1 by omega, Function.iterate_succ_apply']
          rw [hx_next]
          exact (algoCost_algoStep_le n _).trans_lt hs'
    have hlt_d : t = s + (t - s - 1) + 1 := by omega
    rw [hlt_d]
    exact hstep (t - s - 1) (by omega) (hnot_lt s (by omega))
  have hinj : Set.InjOn x (Finset.range (n / 2 + 1)) := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hc := hstrict a b hlt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
      rw [hab] at hc; exact absurd hc (lt_irrefl _)
    · rfl
    · have hc := hstrict b a hgt (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
      rw [hab] at hc; exact absurd hc (lt_irrefl _)
  have hmap : ∀ t ∈ Finset.range (n / 2 + 1), x t ∈ Finset.Ico 1 (n / 2) := fun t _ ↦ by
    have hm := algoIterate_mem_Ico hn t
    exact Finset.mem_Ico.mpr hm
  have hcard := Finset.card_le_card_of_injOn x hmap hinj
  rw [Finset.card_range, Nat.card_Ico] at hcard
  omega

/-- Local optimality and admissibility of `algoRun n` for all `n ≥ 4`. -/
theorem algoRun_local_min {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ algoRun n ∧ algoRun n < n / 2 ∧
      algoCost n (algoRun n) ≤ algoCost n (algoRun n - 1) ∧
      algoCost n (algoRun n) ≤ algoCost n (algoRun n + 1) ∧
      algoCost n (algoRun n) ≤ algoCost n (aSeq n) := by
  have hm := algoIterate_mem_Ico hn (n / 2)
  have hfix := (algoStep_eq_self_iff n (algoRun n)).mp (algoStep_algoRun_eq hn)
  have hmono : ∀ t, algoCost n ((algoStep n)^[t] (aSeq n)) ≤ algoCost n (aSeq n) := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih => rw [Function.iterate_succ_apply']; exact (algoCost_algoStep_le n _).trans ih
  exact ⟨hm.1, hm.2, not_lt.mp hfix.1, not_lt.mp hfix.2, hmono (n / 2)⟩

/-! ### Subsection 4.9 Small Examples: `n = 5`, `n = 6`, and `n = 9` -/

private lemma aSeq_five : aSeq 5 = 1 := by
  have h := congrArg (fun L ↦ L[4]?) aSeq_values_one_to_fifty
  simpa using h

private lemma aSeq_six : aSeq 6 = 2 := by
  have h := congrArg (fun L ↦ L[5]?) aSeq_values_one_to_fifty
  simpa using h

private lemma aSeq_nine : aSeq 9 = 2 := by
  have h := congrArg (fun L ↦ L[8]?) aSeq_values_one_to_fifty
  simpa using h

/-- Subsection 4.9 (`n = 5`): `aSeq 5 = 1`, `algoRun 5 = 1`, matching `optimalFiveCodebook`. -/
theorem algoRun_five : algoRun 5 = 1 := by
  refine algoRun_eq_of_iterate (t := 0) (by norm_num) (by simpa using aSeq_five) ?_
  rw [algoStep_eq_self_iff]
  refine ⟨?_, ?_⟩ <;> simp [algoCost_def]

/-- `V1EvenSet 1 2` is empty because `straddleQuad 1 2 c = 0` has no roots in `(1/2, ∞)`. -/
theorem FEven_one_two_eq_top : FEven 1 2 = ⊤ := by
  rw [FEven_def, V2EvenSet_one_eq_empty, optSetVal_of_empty rfl, min_top_right,
    optSetVal_eq_top_iff]
  refine V1EvenSet_eq_empty_of_noRoot le_rfl (by norm_num) fun c hc _ ↦ ?_
  have hcert : checkNoRootGtHalf 1 2 = true := by decide
  exact no_straddleQuad_root_gt_half_of_cert hcert hc

/-- Exact value `FEven 2 1 = 1 / 192` via Proposition 3.7. -/
theorem FEven_two_one_eq : FEven 2 1 = ((1 / 192 : ℝ) : WithTop ℝ) := by
  have h := isSymmSplitEven_and_centroidal_of_optimal (N := 3) (by norm_num)
    prop6_six_means_symmetric.1
  obtain ⟨-, -, -, -, hF⟩ := h
  have hcard : symmetricSixCodebook.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2) = {1 / 8, 3 / 8} := by
    ext x; rw [Finset.mem_filter, symmetricSixCodebook_def]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h0, h12⟩ <;> try linarith
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by norm_num⟩
      · exact ⟨Or.inr (Or.inl rfl), by norm_num⟩
  have hcard2 : symmetricSixCodebook.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4) = {5 / 8} := by
    ext x; rw [Finset.mem_filter, symmetricSixCodebook_def]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h12, h34⟩ <;> first | rfl | linarith
    · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩
  have hc1 : (symmetricSixCodebook.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = 2 := by
    rw [hcard, Finset.card_pair (by norm_num)]
  have hc2 : (symmetricSixCodebook.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = 1 := by
    rw [hcard2, Finset.card_singleton]
  rw [hc1, hc2] at hF
  rw [hF, prop6_six_means_symmetric.2.1]

/-- Subsection 4.9 (`n = 6`): `aSeq 6 = 2` and `algoRun 6 = 2` (optimal symmetric 6-means). -/
theorem algoRun_six : algoRun 6 = 2 := by
  refine algoRun_eq_of_iterate (t := 0) (by norm_num) (by simpa using aSeq_six) ?_
  rw [algoStep_eq_self_iff]
  refine ⟨?_, ?_⟩
  · rw [algoCost_even (by decide) (by norm_num) (by norm_num),
      algoCost_even (by decide) (by norm_num) (by norm_num)]
    simp [FEven_one_two_eq_top]
  · rw [algoCost_eq_top_of_not_mem (by norm_num)]
    exact not_lt.mpr le_top

/-- For `n = 6`, every optimal symmetric $6$-means has $k = 2$ sites in $[0, 1/2]$ and $m = 1$ site
in $(1/2, 3/4)$. -/
theorem example_six_left_card {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 6 α) :
    (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = 2 ∧
      (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = 1 := by
  refine isOptimalSymmetricQuantizer_even_left_card_eq (N := 3) (k₀ := 2) (by norm_num)
    (by norm_num) (by norm_num) (fun k hk1 hk3 hne ↦ ?_) hopt
  have hk_eq : k = 1 := by omega
  subst hk_eq; rw [FEven_one_two_eq_top, FEven_two_one_eq]; exact WithTop.coe_lt_top _

/-- For `n = 9`, `FOdd 1 3 = ⊤`. -/
theorem FOdd_one_three_eq_top : FOdd 1 3 = ⊤ := by
  rw [FOdd_def, V2OddSet_one_eq_empty, optSetVal_of_empty rfl, min_top_right, optSetVal_eq_top_iff]
  refine V1OddSet_eq_empty_of_noRoot le_rfl (by norm_num) fun c _ _ ↦ ?_
  have hcert : checkNoRealRoot 1 5 = true := by decide
  exact no_straddleQuad_root_of_cert hcert c

/-- For `n = 9`, `FOdd 2 2 = ⊤`. -/
theorem FOdd_two_two_eq_top : FOdd 2 2 = ⊤ := by
  rw [FOdd_def]
  have h1 : V1OddSet 2 2 = ∅ := V1OddSet_eq_empty_of_noRoot (by norm_num) (by norm_num)
    fun c hc _ ↦ no_straddleQuad_root_gt_half_of_cert (by decide : checkNoRootGtHalf 2 3 = true) hc
  have h2 : V2OddSet 2 2 = ∅ := V2OddSet_eq_empty_of_noRoot (by norm_num) (by norm_num)
    fun c _ _ ↦ no_straddleQuad_root_of_cert (by decide : checkNoRealRoot 1 5 = true) c
  rw [optSetVal_of_empty h1, optSetVal_of_empty h2, min_self]

private lemma V1OddSet_three_one_subset :
    ∀ d ∈ V1OddSet 3 1, d = (1 / 432 : ℝ) := by
  intro d hd
  obtain ⟨c, hc1, hc2, hu0, hu12, hv12, hv34, huv, hq, rfl⟩ :=
    mem_V1OddSet_to_straddle (by norm_num) le_rfl hd
  have hfac : (12 * c - 7) * (68 * c + 7) = 0 := by
    rw [straddleQuad_def] at hq; norm_num at hq; linarith
  have hc_eq : c = 7 / 12 := by
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
  rw [straddleCost_eq_linearRem (by norm_num) le_rfl hu0 hu12 hv12 hv34 huv hq, hc_eq,
    straddleLinearRem_def]
  norm_num

private lemma V2OddSet_three_one_mem_and_subset :
    (409 / 178608 : ℝ) ∈ V2OddSet 3 1 ∧
      ∀ d ∈ V2OddSet 3 1, d = (1 / 432 : ℝ) ∨ d = 409 / 178608 := by
  constructor
  · have hq : straddleQuad 2 3 (115 / 244) = 0 := by rw [straddleQuad_def]; norm_num
    have hr := (exists_symmSplitOdd_of_straddleRoot (N := 4) (p := 2) (by norm_num) (by norm_num)
      (c := 115 / 244) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq).2.2
      (by norm_num) |>.2
    have hcost := straddleCost_eq_linearRem (p := 2) (D := 3) (c := 115 / 244)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hq
    rw [straddleLinearRem_def] at hcost
    norm_num at hr hcost
    simpa [show 2 * (4 - 1 - 2) + 1 = 3 by decide, show 4 - 1 - 2 = 1 by decide, hcost] using hr
  · intro d hd
    obtain ⟨_, c, hc1, hc2, hu0, hu12, hv12, hv34, huv, hq, rfl⟩ :=
      mem_V2OddSet_to_straddle (by norm_num) le_rfl hd
    have hfac : (12 * c - 5) * (244 * c - 115) = 0 := by
      rw [straddleQuad_def] at hq; norm_num at hq; linarith
    rw [straddleCost_eq_linearRem (by norm_num) (by norm_num) hu0 hu12 hv12 hv34 huv hq,
      straddleLinearRem_def]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; have : c = 5 / 12 := by linarith
      rw [this]; norm_num
    · right; have : c = 115 / 244 := by linarith
      rw [this]; norm_num

/-- Exact value `FOdd 3 1 = 409 / 178608` (`V2(3, 1)` attains strictly smaller distortion than
`V1(3, 1) = 1 / 432`). -/
theorem FOdd_three_one_eq : FOdd 3 1 = ((409 / 178608 : ℝ) : WithTop ℝ) := by
  have hmem := V2OddSet_three_one_mem_and_subset.1
  have hsub := V2OddSet_three_one_mem_and_subset.2
  have hV2_ge : ((409 / 178608 : ℝ) : WithTop ℝ) ≤ optSetVal (V2OddSet 3 1) :=
    le_optSetVal_of_forall fun d hd ↦ by
      rcases hsub d hd with rfl | rfl <;> norm_num
  have hV2_le : optSetVal (V2OddSet 3 1) ≤ ((409 / 178608 : ℝ) : WithTop ℝ) :=
    optSetVal_le_of_mem hmem (V2OddSet_bddBelow 3 1)
  have hV2 : optSetVal (V2OddSet 3 1) = ((409 / 178608 : ℝ) : WithTop ℝ) :=
    le_antisymm hV2_le hV2_ge
  have hV1 : ((409 / 178608 : ℝ) : WithTop ℝ) ≤ optSetVal (V1OddSet 3 1) :=
    le_optSetVal_of_forall fun d hd ↦ by
      rw [V1OddSet_three_one_subset d hd]; norm_num
  rw [FOdd_def, hV2, min_eq_right hV1]

/-- Subsection 4.9 (`n = 9`): starting from `aSeq 9 = 2`, Algorithm `(i)–(iv)` steps `2 → 3` and
terminates at `algoRun 9 = 3`. -/
theorem algoRun_nine : algoRun 9 = 3 := by
  have hstep1 : algoStep 9 2 = 3 := by
    rw [algoStep_def]
    have hnot : ¬ algoCost 9 1 < algoCost 9 2 := by
      rw [algoCost_odd (by decide) (by norm_num) (by norm_num),
        algoCost_odd (by decide) (by norm_num) (by norm_num)]
      simp [FOdd_one_three_eq_top, FOdd_two_two_eq_top]
    have hlt : algoCost 9 3 < algoCost 9 2 := by
      rw [algoCost_odd (by decide) (by norm_num) (by norm_num),
        algoCost_odd (by decide) (by norm_num) (by norm_num)]
      simp only [show (9 : ℕ) / 2 - 3 = 1 by norm_num, show (9 : ℕ) / 2 - 2 = 2 by norm_num,
        FOdd_three_one_eq, FOdd_two_two_eq_top]
      exact WithTop.coe_lt_top _
    simp only [hnot, hlt, ↓reduceIte]
  have hfix : algoStep 9 3 = 3 := by
    rw [algoStep_eq_self_iff]
    refine ⟨?_, ?_⟩
    · rw [algoCost_odd (by decide) (by norm_num) (by norm_num),
        algoCost_odd (by decide) (by norm_num) (by norm_num)]
      simp [FOdd_two_two_eq_top]
    · rw [algoCost_eq_top_of_not_mem (by norm_num)]
      exact not_lt.mpr le_top
  refine algoRun_eq_of_iterate (t := 1) (by norm_num) ?_ hfix
  simpa [aSeq_nine] using hstep1

/-- Exact rational optimal symmetric $9$-means codebook for `overlapUniformMeasure (1 / 2)`
(`\{23/244, 69/244, 115/244, 149/244, 3/4, 217/244, 251/244, 297/244, 343/244\}`). -/
@[expose] noncomputable def optimalSymmetricNineCodebook : Finset ℝ :=
  {23 / 244, 69 / 244, 115 / 244, 149 / 244, 3 / 4,
    217 / 244, 251 / 244, 297 / 244, 343 / 244}

/-- Definitional equation for `optimalSymmetricNineCodebook`. -/
theorem optimalSymmetricNineCodebook_def :
    optimalSymmetricNineCodebook =
      {23 / 244, 69 / 244, 115 / 244, 149 / 244, 3 / 4,
        217 / 244, 251 / 244, 297 / 244, 343 / 244} :=
  rfl

/-- `optimalSymmetricNineCodebook` has cardinality $9$. -/
theorem optimalSymmetricNineCodebook_card : optimalSymmetricNineCodebook.card = 9 := by
  rw [optimalSymmetricNineCodebook_def,
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; norm_num),
    Finset.card_singleton]

private lemma isSymmetricCodebook_optimalSymmetricNine :
    IsSymmetricCodebook optimalSymmetricNineCodebook := by
  rw [isSymmetricCodebook_iff]
  ext x
  rw [Finset.mem_image, optimalSymmetricNineCodebook_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
    · exact Or.inr (Or.inr (Or.inl (by norm_num)))
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inl (by norm_num)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨343 / 244, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))),
        by norm_num⟩
    · exact ⟨297 / 244, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
        by norm_num⟩
    · exact ⟨251 / 244, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        by norm_num⟩
    · exact ⟨217 / 244, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by norm_num⟩
    · exact ⟨3 / 4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by norm_num⟩
    · exact ⟨149 / 244, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by norm_num⟩
    · exact ⟨115 / 244, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩
    · exact ⟨69 / 244, Or.inr (Or.inl rfl), by norm_num⟩
    · exact ⟨23 / 244, Or.inl rfl, by norm_num⟩

private lemma distortionError_optimalSymmetricNine :
    distortionError (overlapUniformMeasure (1 / 2)) optimalSymmetricNineCodebook =
      409 / 178608 := by
  let y : Fin 5 → ℝ := ![0, 23 / 122, 23 / 61, 33 / 61, 83 / 122]
  let c : Fin 4 → ℝ := ![23 / 244, 69 / 244, 115 / 244, 149 / 244]
  have hy_sm : StrictMono y := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [y]
  have hc_def : ∀ j : Fin 4, c j = halfIntervalCentroid (y j.castSucc) (y j.succ) := fun j ↦ by
    fin_cases j
    · rw [halfIntervalCentroid_of_le_half (by norm_num [y]) (by norm_num [y]) (by norm_num [y])]
      norm_num [y, c]
    · rw [halfIntervalCentroid_of_le_half (by norm_num [y]) (by norm_num [y]) (by norm_num [y])]
      norm_num [y, c]
    · have hstr := (halfIntervalVariance_straddle_eq (u := 23 / 61) (v := 33 / 61)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
      have hden : 4 * (4 * (33 / 61 : ℝ) - 2 * (23 / 61) - 1) ≠ 0 := by norm_num
      have hc_val : halfIntervalCentroid (23 / 61) (33 / 61) = 115 / 244 :=
        mul_right_cancel₀ hden (by linarith)
      change (115 / 244 : ℝ) = halfIntervalCentroid (23 / 61) (33 / 61)
      exact hc_val.symm
    · rw [halfIntervalCentroid_of_half_le (by norm_num [y]) (by norm_num [y]) (by norm_num [y])]
      norm_num [y, c]
  have hy_mid : ∀ (j : Fin 5), 0 < j.1 → (hjN : j.1 < 4) →
      y j = (c ⟨j.1 - 1, by omega⟩ + c ⟨j.1, hjN⟩) / 2 := fun j hj0 hjN ↦ by
    fin_cases j <;> simp at hj0 hjN <;> norm_num [y, c]
  have hsub : ∀ j : Fin 4, c j ∈ optimalSymmetricNineCodebook := fun j ↦ by
    fin_cases j <;> simp [c, optimalSymmetricNineCodebook_def]
  have hall : ∀ x ∈ optimalSymmetricNineCodebook, x < 3 / 4 → x ∈ Set.range c := by
    intro x hx hx34
    rw [optimalSymmetricNineCodebook_def] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num [c]⟩
    · exact ⟨1, by norm_num [c]⟩
    · exact ⟨2, by norm_num [c]⟩
    · exact ⟨3, by norm_num [c]⟩
    all_goals (exfalso; norm_num at hx34)
  have hdist := (distortionError_cut_symmetric (N := 4) (by norm_num) (by norm_num [y]) hy_sm
    (by norm_num [y]) hc_def hy_mid isSymmetricCodebook_optimalSymmetricNine hsub
    (Or.inr ⟨by norm_num [y], by norm_num [y, c],
      by simp [optimalSymmetricNineCodebook_def], hall⟩)).2 (by norm_num [y])
  rw [hdist, rightFixedPartitionCost_def, partitionCost_def, Fin.sum_univ_four]
  change 2 * (halfIntervalVariance (y 0) (y 1) + halfIntervalVariance (y 1) (y 2) +
    halfIntervalVariance (y 2) (y 3) + halfIntervalVariance (y 3) (y 4) +
    rightFixedCost (3 / 4) (y 4)) = 409 / 178608
  rw [halfIntervalVariance_of_le_half (by norm_num [y]) (by norm_num [y]) (by norm_num [y]),
    halfIntervalVariance_of_le_half (by norm_num [y]) (by norm_num [y]) (by norm_num [y]),
    (halfIntervalVariance_straddle_eq (u := y 2) (v := y 3)
      (by norm_num [y]) (by norm_num [y]) (by norm_num [y]) (by norm_num [y])
      (by norm_num [y])).2,
    halfIntervalVariance_of_half_le (by norm_num [y]) (by norm_num [y]) (by norm_num [y]),
    rightFixedCost_of_half_le (by norm_num [y]) (by norm_num [y]) le_rfl]
  have hc2 : halfIntervalCentroid (y 2) (y 3) = 115 / 244 := by
    have := (hc_def 2).symm; simpa [c] using this
  rw [hc2]; norm_num [y]

/-- For `n = 9`, every optimal symmetric $9$-means has $k = 3$ sites in $[0, 1/2]$ and $m = 1$ site
in $(1/2, 3/4)$. -/
theorem example_nine_left_card {α : Finset ℝ}
    (hopt : IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 9 α) :
    (α.filter (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2)).card = 3 ∧
      (α.filter (fun x ↦ 1 / 2 < x ∧ x < 3 / 4)).card = 1 := by
  refine isOptimalSymmetricQuantizer_odd_left_card_eq (N := 4) (k₀ := 3) (by norm_num)
    (by norm_num) (by norm_num) (fun k hk1 hk4 hne ↦ ?_) hopt
  have hk_eq : k = 1 ∨ k = 2 := by omega
  rcases hk_eq with rfl | rfl
  · rw [FOdd_three_one_eq, FOdd_one_three_eq_top]; exact WithTop.coe_lt_top _
  · rw [FOdd_three_one_eq, FOdd_two_two_eq_top]; exact WithTop.coe_lt_top _

/-- Subsection 4.9 (`n = 9`): `optimalSymmetricNineCodebook` is the unique optimal symmetric
$9$-means for `overlapUniformMeasure (1 / 2)`, with exact distortion `409 / 178608`. -/
theorem example_nine_means_symmetric :
    IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 9 optimalSymmetricNineCodebook ∧
      distortionError (overlapUniformMeasure (1 / 2)) optimalSymmetricNineCodebook =
        409 / 178608 ∧
      ∀ α : Finset ℝ, IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 9 α →
        α = optimalSymmetricNineCodebook := by
  have huniq : ∀ α : Finset ℝ,
      IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) 9 α →
        α = optimalSymmetricNineCodebook := by
    intro α hopt
    obtain ⟨-, -, -, ⟨hk1, hm1, a, b, hsplit, hcent, hV1, -⟩, hFOdd⟩ :=
      isSymmSplitOdd_and_centroidal_of_optimal (N := 4) (by norm_num) hopt
    have hcard_eq := example_nine_left_card hopt
    have hmain : ∀ {k' m' : ℕ} (hk' : k' = 3) (hm' : m' = 1) (hk1' : 1 ≤ k') (hm1' : 1 ≤ m')
        (a' : Fin k' → ℝ) (b' : Fin m' → ℝ),
        IsSymmSplitOdd α a' b' →
        ((a' ⟨k' - 1, by omega⟩ + b' ⟨0, hm1'⟩) / 2 ≤ 1 / 2 →
          distortionError (overlapUniformMeasure (1 / 2)) α ∈ V1OddSet k' m') →
        FOdd k' m' = (distortionError (overlapUniformMeasure (1 / 2)) α : WithTop ℝ) →
        α = optimalSymmetricNineCodebook := by
      rintro _ _ rfl rfl hk1' hm1' a' b' hsplit' hV1' hFOdd'
      have hdist_eq : distortionError (overlapUniformMeasure (1 / 2)) α = 409 / 178608 := by
        rw [FOdd_three_one_eq] at hFOdd'
        exact WithTop.coe_injective hFOdd'.symm
      have hnotV1 : ¬ (a' ⟨3 - 1, by omega⟩ + b' ⟨0, hm1'⟩) / 2 ≤ 1 / 2 := by
        intro hle
        have h1432 := V1OddSet_three_one_subset _ (hV1' hle)
        linarith
      have hgeV2 : 1 / 2 ≤ (a' 2 + b' 0) / 2 := (not_le.mp hnotV1).le
      obtain ⟨hsym, -, h34, ha_m, ha_r, ha_in, _, hb_r, hb_in, hleft⟩ := id hsplit'
      have hb_fun : b' = fun _ : Fin 1 ↦ b' 0 := funext fun j ↦ congrArg b' (Fin.eq_zero j)
      have hp71 := (prop71_odd (k := 3) (by norm_num) (hb_fun ▸ hsplit')
        (fun c hc ↦ hcent c hc) (b₁ := b' 0)).2 hgeV2
      have hb0_mid : b' 0 = ((a' 2 + b' 0) / 2 + (b' 0 + 3 / 4) / 2) / 2 := by
        have hvb : (a' 2 + b' 0) / 2 < (b' 0 + 3 / 4) / 2 := by
          linarith [(ha_r 2).2, (hb_r 0).2]
        have hcent_b0 : b' 0 = halfIntervalCentroid ((a' 2 + b' 0) / 2) ((b' 0 + 3 / 4) / 2) := by
          rw [← condExp_overlapHalf_Icc_eq_halfIntervalCentroid (by linarith) hvb
            (by linarith [(hb_r 0).2])]
          exact hp71.2.2.1
        rw [halfIntervalCentroid_of_half_le hgeV2 hvb (by linarith [(hb_r 0).2])] at hcent_b0
        exact hcent_b0
      have hc_root : straddleQuad 2 3 (a' 2) = 0 := by
        have ha12 := hp71.2.1
        have ha0 : a' 0 = (a' 1 + a' 2) / 8 := by
          have h := hp71.1 0; norm_num at h; exact h
        have ha1 : a' 1 = 3 * (a' 1 + a' 2) / 8 := by
          have h := hp71.1 1; norm_num at h; exact h
        have ha1_eq : a' 1 = 3 * a' 2 / 5 := by linarith
        have hu_eq : (a' 1 + a' 2) / 2 = 4 * a' 2 / 5 := by linarith
        have hu0 : 0 ≤ (a' 1 + a' 2) / 2 := by linarith [(ha_r 1).1, (ha_r 2).1]
        have huv1 : (a' 1 + a' 2) / 2 < (a' 2 + b' 0) / 2 := by
          have hlt1 : a' 1 < a' 2 := ha_m (by decide : (1 : Fin 3) < 2)
          have hlt2 : a' 2 < b' 0 := (ha_r 2).2.trans_lt (hb_r 0).1
          linarith
        have hcent_a2 : a' 2 = halfIntervalCentroid ((a' 1 + a' 2) / 2) ((a' 2 + b' 0) / 2) := by
          rw [← condExp_overlapHalf_Icc_eq_halfIntervalCentroid hu0 huv1
            (by linarith [(ha_r 2).2, (hb_r 0).2])]
          exact ha12
        have hv_eq : (a' 2 + b' 0) / 2 = (3 * a' 2 + 3 / 4) / 4 := by linarith
        have hstr := (halfIntervalVariance_straddle_eq hu0
          (by linarith [(ha_r 1).2, (ha_r 2).2]) hgeV2
          (by linarith [(ha_r 2).2, (hb_r 0).2]) huv1).1
        rw [← hcent_a2, hu_eq, hv_eq] at hstr
        rw [straddleQuad_def]; norm_num at hstr ⊢; linarith
      have ha2_eq : a' 2 = 115 / 244 := by
        have hfac : (12 * a' 2 - 5) * (244 * a' 2 - 115) = 0 := by
          rw [straddleQuad_def] at hc_root; norm_num at hc_root; linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exfalso
          have ha2_512 : a' 2 = 5 / 12 := by linarith
          have ha1_eq : a' 1 = 3 * a' 2 / 5 := by
            have h := hp71.1 1; norm_num at h; linarith
          have hb0_eq : b' 0 = 7 / 12 := by linarith
          have hV2eq := hp71.2.2.2.2
          rw [V2Odd_eq_poly] at hV2eq
          simp only [show ¬ (3 : ℕ) ≤ 1 by omega, ↓reduceIte] at hV2eq
          have h1_idx : (⟨3 - 2, by omega⟩ : Fin 3) = 1 := rfl
          have h2_idx : (⟨3 - 1, by omega⟩ : Fin 3) = 2 := rfl
          rw [h1_idx, h2_idx, show a' 1 = 1 / 4 by linarith, ha2_512, hb0_eq] at hV2eq
          norm_num at hV2eq
          linarith
        · linarith
      have ha1_val : a' 1 = 69 / 244 := by
        have h := hp71.1 1; norm_num at h; linarith
      have ha0_val : a' 0 = 23 / 244 := by
        have h := hp71.1 0; norm_num at h; linarith
      have hb0_val : b' 0 = 149 / 244 := by linarith
      ext x
      rw [optimalSymmetricNineCodebook_def]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases lt_trichotomy x (3 / 4) with hlt | rfl | hgt
        · rcases hleft x hx hlt with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · fin_cases i
            · exact Or.inl ha0_val
            · exact Or.inr (Or.inl ha1_val)
            · exact Or.inr (Or.inr (Or.inl ha2_eq))
          · fin_cases j; exact Or.inr (Or.inr (Or.inr (Or.inl hb0_val)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rcases hleft (3 / 2 - x) ((hsym x).mp hx) (by linarith) with ⟨i, hi⟩ | ⟨j, hj⟩
          · fin_cases i
            · have hi' : a' 0 = 3 / 2 - x := by simpa using hi
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (by linarith [ha0_val, hi']))))))))
            · have hi' : a' 1 = 3 / 2 - x := by simpa using hi
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (by linarith [ha1_val, hi']))))))))
            · have hi' : a' 2 = 3 / 2 - x := by simpa using hi
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (by linarith [ha2_eq, hi'])))))))
          · fin_cases j
            have hj' : b' 0 = 3 / 2 - x := by simpa using hj
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hb0_val, hj']))))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ha0_val ▸ ha_in 0
        · exact ha1_val ▸ ha_in 1
        · exact ha2_eq ▸ ha_in 2
        · exact hb0_val ▸ hb_in 0
        · exact h34
        · exact (show 3 / 2 - 149 / 244 = (217 / 244 : ℝ) by norm_num) ▸
            (hsym _).mp (hb0_val ▸ hb_in 0)
        · exact (show 3 / 2 - 115 / 244 = (251 / 244 : ℝ) by norm_num) ▸
            (hsym _).mp (ha2_eq ▸ ha_in 2)
        · exact (show 3 / 2 - 69 / 244 = (297 / 244 : ℝ) by norm_num) ▸
            (hsym _).mp (ha1_val ▸ ha_in 1)
        · exact (show 3 / 2 - 23 / 244 = (343 / 244 : ℝ) by norm_num) ▸
            (hsym _).mp (ha0_val ▸ ha_in 0)
    exact hmain hcard_eq.1 hcard_eq.2 hk1 hm1 a b hsplit hV1 hFOdd
  obtain ⟨α₀, hopt₀, -⟩ := exists_isOptimalSymmetricQuantizer_overlapUniform (by norm_num : 1 ≤ 9)
  rw [huniq α₀ hopt₀] at hopt₀
  exact ⟨hopt₀, distortionError_optimalSymmetricNine, huniq⟩

end Papers.arxiv_2207_14152
