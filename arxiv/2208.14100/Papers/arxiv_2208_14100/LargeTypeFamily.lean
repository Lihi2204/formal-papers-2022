module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Moscariello, "On the boundedness of
   the type of an almost Gorenstein monomial curve in $\mathbb{A}^5$", arXiv:2208.14100,
   https://arxiv.org/abs/2208.14100, DOI: https://doi.org/10.1080/00927872.2022.2131803.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14100.LargeTypeFamilyDefs
public import Papers.arxiv_2208_14100.LargeTypeFamilyPF

/-!
# The Fröberg–Gottlieb–Häggkvist Embedding-Dimension-Four Family

This module completes the classification of `PF(fghSemigroup n r)` for the
Fröberg–Gottlieb–Häggkvist embedding-dimension-`4` family cited in `Remark `
(item 2, `main.tex:105–107`) from Fröberg–Gottlieb–Häggkvist (*On numerical semigroups*,
Semigroup Forum 35 (1986), Example p. 75):

For integers `n ≥ 2` and `r ≥ 3 * n + 2`, with `s = r * (3 * n + 2) + 3`, the numerical semigroup
`fghSemigroup n r = ⟨s, s + 3, s + 3 * n + 1, s + 3 * n + 2⟩` has embedding dimension `4` and
type `3 * n + 2`.

## Main declarations

- `pseudoFrobeniusSet_fghSemigroup_eq`: exact identity
  `(fghSemigroup n r).pseudoFrobeniusSet = (fghPFSet n r : Set ℤ)`.
- `remark_largetype_fgh_family`: numerical semigroup property, embedding dimension `4`, and
  exact type `(fghSemigroup n r).numericalType = 3 * n + 2`.

## Source correspondence

- `main.tex` lines 103–108 ( item 2):
  `pseudoFrobeniusSet_fghSemigroup_eq`, `remark_largetype_fgh_family`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14100

section PseudoFrobeniusClassification

private lemma fgh_pf_subset_b_pos {n r b c d : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r)
    (hb_pos : 1 ≤ b)
    (hb_min : ∀ b' c' d' : ℕ, b' < b →
      b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) ≠
        b' * (fghBase n r + 3) + c' * (fghBase n r + 3 * n + 1) + d' * (fghBase n r + 3 * n + 2))
    (hw_not : ∀ a' b' c' d' : ℕ, 1 ≤ a' →
      b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) ≠
        a' * fghBase n r + b' * (fghBase n r + 3) +
          c' * (fghBase n r + 3 * n + 1) + d' * (fghBase n r + 3 * n + 2))
    (hw1 : ∃ a₁ c₁ d₁ : ℕ,
      b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) + 3 =
        a₁ * fghBase n r + c₁ * (fghBase n r + 3 * n + 1) + d₁ * (fghBase n r + 3 * n + 2))
    (hw2 : ∃ a₂ b₂ d₂ : ℕ,
      b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) +
        d * (fghBase n r + 3 * n + 2) + (3 * n + 1) =
        a₂ * fghBase n r + b₂ * (fghBase n r + 3) + d₂ * (fghBase n r + 3 * n + 2))
    (hw3 : ∃ a₃ b₃ c₃ : ℕ,
      b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) +
        d * (fghBase n r + 3 * n + 2) + (3 * n + 2) =
        a₃ * fghBase n r + b₃ * (fghBase n r + 3) + c₃ * (fghBase n r + 3 * n + 1)) :
    b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) =
        fghCandidateA n r + fghBase n r ∨
      ∃ j < n - 1,
        b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) =
          fghCandidateB n r j + fghBase n r := by
  have hs_lb := fghBase_gt n r hr
  obtain ⟨hb_le, hbc, hcb, _, hdb⟩ := fgh_no_s_in_rep hn hw_not
  have hc_le2 : c ≤ 2 := hbc hb_pos
  have hd_bound : 1 ≤ d → d ≤ 3 * (n - b) := by
    intro hd1
    have hbn1 : b ≤ n - 1 := hdb hd1
    by_contra hgt
    have hd_ge : 3 * (n - b) + 1 ≤ d := by omega
    have hident :
        b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) +
            (3 * (n - b) + 1) * (fghBase n r + 3 * n + 2) =
          (b - 1) * fghBase n r + (3 * (n - b) + 2 + c) * (fghBase n r + 3 * n + 1) := by
      zify [show b ≤ n by omega, hb_pos]; ring
    have hfull :
        b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) =
          (b - 1) * fghBase n r + (3 * (n - b) + 2 + c) * (fghBase n r + 3 * n + 1) +
            (d - (3 * (n - b) + 1)) * (fghBase n r + 3 * n + 2) := by
      zify [hd_ge]
      have h1 := congrArg (Nat.cast (R := ℤ)) hident
      linarith
    rcases eq_or_lt_of_le hb_pos with rfl | hb2
    · simp only [Nat.sub_self, zero_mul, zero_add] at hfull
      exact hb_min 0 (3 * (n - 1) + 2 + c) (d - (3 * (n - 1) + 1)) (by omega)
        (by simpa using hfull)
    · exact hw_not (b - 1) 0 (3 * (n - b) + 2 + c) (d - (3 * (n - b) + 1)) (by omega)
        (by simpa using hfull)
  let K := b + c + d
  let u := 3 * b + (3 * n + 1) * c + (3 * n + 2) * d
  have hK_le : K ≤ 3 * n := by
    by_cases hd0 : d = 0
    · subst hd0
      by_cases hc0 : c = 0
      · subst hc0; dsimp [K]; omega
      · have hbn := hcb (by omega); dsimp [K]; omega
    · have := hdb (by omega); have := hd_bound (by omega); dsimp [K]; omega
  have hu_lt : u + (3 * n + 2) < fghBase n r := by
    by_cases hd0 : d = 0
    · subst hd0
      by_cases hc0 : c = 0
      · subst hc0
        have hsq : 9 * n + 2 < (3 * n + 2) ^ 2 + 3 := by nlinarith
        dsimp [u]; omega
      · have hbn := hcb (by omega)
        have hcmul : (3 * n + 1) * c ≤ (3 * n + 1) * 2 := Nat.mul_le_mul_left _ hc_le2
        have hsq : 12 * n + 4 < (3 * n + 2) ^ 2 + 3 := by nlinarith
        dsimp [u]; omega
    · have hbn1 := hdb (by omega)
      have hd_le := hd_bound (by omega)
      have hmul : (3 * n + 2) * d ≤ 3 * (n - b) * (3 * n + 2) := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hd_le
      have hbn_mul : (9 * n + 3) * b ≤ 3 * n * (3 * n + 2) := by
        have h1 : (9 * n + 3) * b ≤ (9 * n + 3) * n := Nat.mul_le_mul_left _ (by omega)
        have h2 : (9 * n + 3) * n ≤ 3 * n * (3 * n + 2) := by nlinarith
        exact h1.trans h2
      have hsub : 3 * (n - b) * (3 * n + 2) + 3 * b =
          3 * n * (3 * n + 2) - (9 * n + 3) * b := by
        zify [hbn_mul, show b ≤ n by omega]; ring
      have hb_mul : (9 * n + 3) * 1 ≤ (9 * n + 3) * b := Nat.mul_le_mul_left _ hb_pos
      have hc_mul : (3 * n + 1) * c ≤ (3 * n + 1) * 2 := Nat.mul_le_mul_left _ hc_le2
      have hsq1 : 3 * n * (3 * n + 2) = 9 * n ^ 2 + 6 * n := by ring
      have hsq2 : 9 * n ^ 2 + 6 * n + 1 < (3 * n + 2) ^ 2 + 3 := by nlinarith
      have h9 : 9 * n + 3 ≤ 9 * n ^ 2 + 6 * n := by nlinarith
      dsimp [u]; omega
  have hu_bd1 : ∀ x y z : ℕ,
      (3 * n + 1) * y + (3 * n + 2) * z ≤ (3 * n + 2) * (x + y + z) := fun x y z ↦ by
    have h1 : (3 * n + 1) * y ≤ (3 * n + 2) * y := Nat.mul_le_mul_right _ (by omega)
    have h2 : (3 * n + 2) * (x + y + z) =
        (3 * n + 2) * x + (3 * n + 2) * y + (3 * n + 2) * z := by ring
    omega
  have hu_bd2 : ∀ x y z : ℕ, 3 * y + (3 * n + 2) * z ≤ (3 * n + 2) * (x + y + z) := fun x y z ↦ by
    have h1 : 3 * y ≤ (3 * n + 2) * y := Nat.mul_le_mul_right _ (by omega)
    have h2 : (3 * n + 2) * (x + y + z) =
        (3 * n + 2) * x + (3 * n + 2) * y + (3 * n + 2) * z := by ring
    omega
  have hu_bd3 : ∀ x y z : ℕ, 3 * y + (3 * n + 1) * z ≤ (3 * n + 2) * (x + y + z) := fun x y z ↦ by
    have h1 : 3 * y ≤ (3 * n + 2) * y := Nat.mul_le_mul_right _ (by omega)
    have h2 : (3 * n + 1) * z ≤ (3 * n + 2) * z := Nat.mul_le_mul_right _ (by omega)
    have h3 : (3 * n + 2) * (x + y + z) =
        (3 * n + 2) * x + (3 * n + 2) * y + (3 * n + 2) * z := by ring
    omega
  have hK_match : ∀ {K' u' δ : ℕ}, δ ≤ 3 * n + 2 → u' ≤ (3 * n + 2) * K' →
      K * fghBase n r + u + δ = K' * fghBase n r + u' → K' = K ∧ u' = u + δ := by
    intro K' u' δ hδ hu' heq
    have hK_eq : K' = K := by
      rcases lt_trichotomy K' K with hlt | he | hgt
      · have h1 : fghBase n r ≤ (K - K') * fghBase n r := Nat.le_mul_of_pos_left _ (by omega)
        have hK'_le : K' ≤ r := by omega
        have h2 : (3 * n + 2) * K' ≤ r * (3 * n + 2) := by
          rw [mul_comm r]; exact Nat.mul_le_mul_left _ hK'_le
        have hs_eq : fghBase n r = r * (3 * n + 2) + 3 := fghBase_def n r
        have hdiff : (K - K') * fghBase n r + K' * fghBase n r = K * fghBase n r := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hlt.le]
        omega
      · exact he
      · have h1 : (K + 1) * fghBase n r ≤ K' * fghBase n r := Nat.mul_le_mul_right _ hgt
        have h2 : K * fghBase n r + fghBase n r = (K + 1) * fghBase n r := by ring
        omega
    exact ⟨hK_eq, by subst hK_eq; omega⟩
  by_cases hd0 : d = 0
  · subst hd0
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · obtain ⟨a₁, c₁, d₁, h1⟩ := hw1
      have hrew : K * fghBase n r + u + 3 =
          (a₁ + c₁ + d₁) * fghBase n r + ((3 * n + 1) * c₁ + (3 * n + 2) * d₁) := by
        have hL : b * (fghBase n r + 3) + 0 * (fghBase n r + 3 * n + 1) +
            0 * (fghBase n r + 3 * n + 2) = K * fghBase n r + u := by dsimp [K, u]; ring
        have hR : a₁ * fghBase n r + c₁ * (fghBase n r + 3 * n + 1) +
            d₁ * (fghBase n r + 3 * n + 2) =
            (a₁ + c₁ + d₁) * fghBase n r + ((3 * n + 1) * c₁ + (3 * n + 2) * d₁) := by ring
        rw [← hL, ← hR]; exact h1
      obtain ⟨hK1, hu1⟩ := hK_match (δ := 3) (by omega) (hu_bd1 a₁ c₁ d₁) hrew
      have hu1' : (3 * n + 1) * c₁ + (3 * n + 2) * d₁ = 3 * b + 3 := by dsimp [u] at hu1; omega
      have hcd1_ge : 2 ≤ c₁ + d₁ := by
        by_contra hlt
        rcases (show c₁ + d₁ = 0 ∨ c₁ + d₁ = 1 by omega) with h0 | h1'
        · have hc0 : c₁ = 0 := by omega
          have hd0' : d₁ = 0 := by omega
          subst hc0 hd0'
          simp at hu1'
        · rcases (show c₁ = 1 ∧ d₁ = 0 ∨ c₁ = 0 ∧ d₁ = 1 by omega) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hm1 : (3 * n + 1) * 2 ≤ (3 * n + 1) * (c₁ + d₁) := Nat.mul_le_mul_left _ hcd1_ge
      have hm2 : (3 * n + 1) * (c₁ + d₁) = (3 * n + 1) * c₁ + (3 * n + 1) * d₁ := by ring
      have hm3 : (3 * n + 1) * d₁ ≤ (3 * n + 2) * d₁ := Nat.mul_le_mul_right _ (by omega)
      have hb_eq : b = 2 * n := by omega
      subst hb_eq
      left
      rw [fghCandidateA_def]
      zify [show 1 ≤ 2 * n by omega]; ring
    · exfalso
      have hbn := hcb le_rfl
      obtain ⟨a₂, b₂, d₂, h2⟩ := hw2
      have hrew : K * fghBase n r + u + (3 * n + 1) =
          (a₂ + b₂ + d₂) * fghBase n r + (3 * b₂ + (3 * n + 2) * d₂) := by
        have hL : b * (fghBase n r + 3) + 1 * (fghBase n r + 3 * n + 1) +
            0 * (fghBase n r + 3 * n + 2) = K * fghBase n r + u := by dsimp [K, u]; ring
        have hR : a₂ * fghBase n r + b₂ * (fghBase n r + 3) + d₂ * (fghBase n r + 3 * n + 2) =
            (a₂ + b₂ + d₂) * fghBase n r + (3 * b₂ + (3 * n + 2) * d₂) := by ring
        rw [← hL, ← hR]; exact h2
      obtain ⟨hK2, hu2⟩ := hK_match (δ := 3 * n + 1) (by omega) (hu_bd2 a₂ b₂ d₂) hrew
      have hu2' : 3 * b₂ + (3 * n + 2) * d₂ = 3 * b + 6 * n + 2 := by dsimp [u] at hu2; omega
      have hd2_lt4 : d₂ < 4 := by
        by_contra hge
        have hmul : (3 * n + 2) * 4 ≤ (3 * n + 2) * d₂ := Nat.mul_le_mul_left _ (by omega)
        omega
      have hd2_eq : d₂ = 1 := by
        rcases (show d₂ = 0 ∨ d₂ = 1 ∨ d₂ = 2 ∨ d₂ = 3 by omega) with
          rfl | rfl | rfl | rfl <;> omega
      subst hd2_eq
      dsimp [K] at hK2; omega
    · have hbn := hcb (by omega)
      obtain ⟨a₃, b₃, c₃, h3⟩ := hw3
      have hrew : K * fghBase n r + u + (3 * n + 2) =
          (a₃ + b₃ + c₃) * fghBase n r + (3 * b₃ + (3 * n + 1) * c₃) := by
        have hL : b * (fghBase n r + 3) + 2 * (fghBase n r + 3 * n + 1) +
            0 * (fghBase n r + 3 * n + 2) = K * fghBase n r + u := by dsimp [K, u]; ring
        have hR : a₃ * fghBase n r + b₃ * (fghBase n r + 3) + c₃ * (fghBase n r + 3 * n + 1) =
            (a₃ + b₃ + c₃) * fghBase n r + (3 * b₃ + (3 * n + 1) * c₃) := by ring
        rw [← hL, ← hR]; exact h3
      obtain ⟨hK3, hu3⟩ := hK_match (δ := 3 * n + 2) (by omega) (hu_bd3 a₃ b₃ c₃) hrew
      have hu3' : 3 * b₃ + (3 * n + 1) * c₃ = 3 * b + 9 * n + 4 := by dsimp [u] at hu3; omega
      have hc3_lt7 : c₃ < 7 := by
        by_contra hge
        have hmul : (3 * n + 1) * 7 ≤ (3 * n + 1) * c₃ := Nat.mul_le_mul_left _ (by omega)
        omega
      rcases (show c₃ = 0 ∨ c₃ = 1 ∨ c₃ = 2 ∨ c₃ = 3 ∨ c₃ = 4 ∨ c₃ = 5 ∨ c₃ = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · exfalso; dsimp [K] at hK3; omega
      · omega
      · omega
      · have hb_n : b = n := by dsimp [K] at hK3; omega
        subst hb_n
        right
        refine ⟨0, by omega, ?_⟩
        rw [fghCandidateB_def]; ring
      · omega
      · omega
  · have hbn1 := hdb (by omega)
    have hd_le := hd_bound (by omega)
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · exfalso
      obtain ⟨a₂, b₂, d₂, h2⟩ := hw2
      have hrew : K * fghBase n r + u + (3 * n + 1) =
          (a₂ + b₂ + d₂) * fghBase n r + (3 * b₂ + (3 * n + 2) * d₂) := by
        have hL : b * (fghBase n r + 3) + 0 * (fghBase n r + 3 * n + 1) +
            d * (fghBase n r + 3 * n + 2) = K * fghBase n r + u := by dsimp [K, u]; ring
        have hR : a₂ * fghBase n r + b₂ * (fghBase n r + 3) + d₂ * (fghBase n r + 3 * n + 2) =
            (a₂ + b₂ + d₂) * fghBase n r + (3 * b₂ + (3 * n + 2) * d₂) := by ring
        rw [← hL, ← hR]; exact h2
      obtain ⟨hK2, hu2⟩ := hK_match (δ := 3 * n + 1) (by omega) (hu_bd2 a₂ b₂ d₂) hrew
      have hu2' : 3 * b₂ + (3 * n + 2) * d₂ = 3 * b + (3 * n + 2) * d + 3 * n + 1 := by
        dsimp [u] at hu2; omega
      have hb2_d2 : b₂ + d₂ ≤ b + d := by dsimp [K] at hK2; omega
      by_cases hd2_le : d₂ ≤ d
      · have hmul : 3 * (b + d - d₂) + (3 * n + 2) * d₂ = 3 * b + 3 * d + (3 * n - 1) * d₂ := by
          zify [hd2_le, show d₂ ≤ b + d by omega, show 1 ≤ 3 * n by omega]; ring
        have hle2 : (3 * n - 1) * d₂ ≤ (3 * n - 1) * d := Nat.mul_le_mul_left _ hd2_le
        have hmul2 : 3 * b + 3 * d + (3 * n - 1) * d = 3 * b + (3 * n + 2) * d := by
          zify [show 1 ≤ 3 * n by omega]; ring
        omega
      · let q := d₂ - (d + 1)
        have hq_eq : d₂ = d + 1 + q := by omega
        rw [hq_eq] at hu2' hb2_d2
        have hexp : (3 * n + 2) * (d + 1 + q) =
            (3 * n + 2) * d + (3 * n + 2) + (3 * n + 2) * q := by ring
        have hrel : (3 * n + 2) * q + 1 + 3 * b₂ = 3 * b := by omega
        rcases eq_or_ne q 0 with hq0 | hq_pos
        · rw [hq0] at hrel; simp at hrel; omega
        · have hmul : (3 * n + 2) * 1 ≤ (3 * n + 2) * q := Nat.mul_le_mul_left _ (by omega)
          omega
    · exfalso
      obtain ⟨a₂, b₂, d₂, h2⟩ := hw2
      have hrew : K * fghBase n r + u + (3 * n + 1) =
          (a₂ + b₂ + d₂) * fghBase n r + (3 * b₂ + (3 * n + 2) * d₂) := by
        have hL : b * (fghBase n r + 3) + 1 * (fghBase n r + 3 * n + 1) +
            d * (fghBase n r + 3 * n + 2) = K * fghBase n r + u := by dsimp [K, u]; ring
        have hR : a₂ * fghBase n r + b₂ * (fghBase n r + 3) + d₂ * (fghBase n r + 3 * n + 2) =
            (a₂ + b₂ + d₂) * fghBase n r + (3 * b₂ + (3 * n + 2) * d₂) := by ring
        rw [← hL, ← hR]; exact h2
      obtain ⟨hK2, hu2⟩ := hK_match (δ := 3 * n + 1) (by omega) (hu_bd2 a₂ b₂ d₂) hrew
      have hu2' : 3 * b₂ + (3 * n + 2) * d₂ = 3 * b + 6 * n + 2 + (3 * n + 2) * d := by
        dsimp [u] at hu2; omega
      have hb2_d2 : b₂ + d₂ ≤ b + 1 + d := by dsimp [K] at hK2; omega
      by_cases hd2_le : d₂ ≤ d
      · have hmul : 3 * (b + 1 + d - d₂) + (3 * n + 2) * d₂ =
            3 * b + 3 + 3 * d + (3 * n - 1) * d₂ := by
          zify [show d₂ ≤ b + 1 + d by omega, show 1 ≤ 3 * n by omega]; ring
        have hle2 : (3 * n - 1) * d₂ ≤ (3 * n - 1) * d := Nat.mul_le_mul_left _ hd2_le
        have hmul2 : 3 * b + 3 + 3 * d + (3 * n - 1) * d = 3 * b + (3 * n + 2) * d + 3 := by
          zify [show 1 ≤ 3 * n by omega]; ring
        omega
      · let q := d₂ - (d + 1)
        have hq_eq : d₂ = d + 1 + q := by omega
        rw [hq_eq] at hu2' hb2_d2
        have hexp : (3 * n + 2) * (d + 1 + q) =
            (3 * n + 2) * d + (3 * n + 2) + (3 * n + 2) * q := by ring
        have hrel : (3 * n + 2) * q + 3 * b₂ = 3 * b + 3 * n := by omega
        rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with hq0 | hq1 | hq2
        · rw [hq0] at hrel hb2_d2; simp at hrel hb2_d2; omega
        · rw [hq1] at hrel; simp at hrel; omega
        · have hmul : (3 * n + 2) * 2 ≤ (3 * n + 2) * q := Nat.mul_le_mul_left _ hq2
          omega
    · obtain ⟨a₃, b₃, c₃, h3⟩ := hw3
      have hrew : K * fghBase n r + u + (3 * n + 2) =
          (a₃ + b₃ + c₃) * fghBase n r + (3 * b₃ + (3 * n + 1) * c₃) := by
        have hL : b * (fghBase n r + 3) + 2 * (fghBase n r + 3 * n + 1) +
            d * (fghBase n r + 3 * n + 2) = K * fghBase n r + u := by dsimp [K, u]; ring
        have hR : a₃ * fghBase n r + b₃ * (fghBase n r + 3) + c₃ * (fghBase n r + 3 * n + 1) =
            (a₃ + b₃ + c₃) * fghBase n r + (3 * b₃ + (3 * n + 1) * c₃) := by ring
        rw [← hL, ← hR]; exact h3
      obtain ⟨hK3, hu3⟩ := hK_match (δ := 3 * n + 2) (by omega) (hu_bd3 a₃ b₃ c₃) hrew
      have hexp0 : (3 * n + 2) * (d + 1) = (3 * n + 2) * d + (3 * n + 2) := by ring
      have hu3' : 3 * b₃ + (3 * n + 1) * c₃ = 3 * b + 2 * (3 * n + 1) + (3 * n + 2) * (d + 1) := by
        dsimp [u] at hu3; omega
      have hb3_c3 : b₃ + c₃ ≤ b + 2 + d := by dsimp [K] at hK3; omega
      by_cases hc3_le : c₃ ≤ d + 2
      · exfalso
        have hmul : 3 * (b + 2 + d - c₃) + (3 * n + 1) * c₃ =
            3 * b + 6 + 3 * d + (3 * n - 2) * c₃ := by
          zify [show c₃ ≤ b + 2 + d by omega, show 2 ≤ 3 * n by omega]; ring
        have hle2 : (3 * n - 2) * c₃ ≤ (3 * n - 2) * (d + 2) := Nat.mul_le_mul_left _ hc3_le
        have hmul2 : 3 * b + 6 + 3 * d + (3 * n - 2) * (d + 2) =
            3 * b + (3 * n + 1) * d + 6 * n + 2 := by
          zify [show 2 ≤ 3 * n by omega]; ring
        have hd_split : (3 * n + 2) * d = (3 * n + 1) * d + d := by ring
        omega
      · let q := c₃ - (d + 3)
        have hq_eq : c₃ = d + 3 + q := by omega
        rw [hq_eq] at hu3' hb3_c3
        have hexp : (3 * n + 1) * (d + 3 + q) =
            (3 * n + 1) * d + 3 * (3 * n + 1) + (3 * n + 1) * q := by ring
        have hd_split : (3 * n + 2) * d = (3 * n + 1) * d + d := by ring
        have hrel : 3 * b₃ + (3 * n + 1) * q = 3 * b + d + 1 := by omega
        have h3b : 3 * b + 3 * (n - b) = 3 * n := by
          zify [show b ≤ n by omega]; ring
        rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with hq0 | hq1 | hq2
        · rw [hq0] at hrel hb3_c3; simp only [mul_zero, add_zero] at hrel hb3_c3; omega
        · rw [hq1] at hrel hb3_c3
          simp only [mul_one] at hrel
          have hb3_eq : b₃ = 0 := by omega
          subst hb3_eq
          have hd_eq : d = 3 * (n - b) := by omega
          right
          refine ⟨n - b, by omega, ?_⟩
          rw [fghCandidateB_def]
          rw [hd_eq]
          zify [show b ≤ n by omega]; ring
        · exfalso
          have hmul : (3 * n + 1) * 2 ≤ (3 * n + 1) * q := Nat.mul_le_mul_left _ hq2
          omega

/-- Exact classification of `PF(fghSemigroup n r)` as `fghPFSet n r` for `n ≥ 2` and
`r ≥ 3 * n + 2`. -/
theorem pseudoFrobeniusSet_fghSemigroup_eq {n r : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r) :
    (fghSemigroup n r).pseudoFrobeniusSet = (fghPFSet n r : Set ℤ) := by
  have hS := isNumericalSemigroup_fghSemigroup n r
  have hs_lb := fghBase_gt n r hr
  have hne : fghSemigroup n r ≠ ⊤ := by
    intro htop
    obtain ⟨a, b, c, d, heq⟩ := (mem_fghSemigroup_iff n r 1).mp (htop ▸ trivial)
    by_cases hsum : a + b + c + d = 0
    · have : a = 0 := by omega
      have : b = 0 := by omega
      have : c = 0 := by omega
      have : d = 0 := by omega
      subst a b c d; omega
    · have h1 : fghBase n r ≤ (a + b + c + d) * fghBase n r :=
        Nat.le_mul_of_pos_left _ (by omega)
      have h2 : (a + b + c + d) * fghBase n r =
          a * fghBase n r + b * fghBase n r + c * fghBase n r + d * fghBase n r := by ring
      have hb : b * fghBase n r ≤ b * (fghBase n r + 3) := Nat.mul_le_mul_left _ (by omega)
      have hc : c * fghBase n r ≤ c * (fghBase n r + 3 * n + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hd : d * fghBase n r ≤ d * (fghBase n r + 3 * n + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  ext f
  rw [Finset.mem_coe]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hf_pos : 0 < f := AddSubmonoid.pos_of_mem_pseudoFrobeniusSet hS hne hf
    rw [AddSubmonoid.mem_pseudoFrobeniusSet_iff] at hf
    have hs_mem : fghBase n r ∈ fghSemigroup n r :=
      (mem_fghSemigroup_iff n r _).mpr ⟨1, 0, 0, 0, by ring⟩
    have hs1_mem : fghBase n r + 3 ∈ fghSemigroup n r :=
      (mem_fghSemigroup_iff n r _).mpr ⟨0, 1, 0, 0, by ring⟩
    have hs2_mem : fghBase n r + 3 * n + 1 ∈ fghSemigroup n r :=
      (mem_fghSemigroup_iff n r _).mpr ⟨0, 0, 1, 0, by ring⟩
    have hs3_mem : fghBase n r + 3 * n + 2 ∈ fghSemigroup n r :=
      (mem_fghSemigroup_iff n r _).mpr ⟨0, 0, 0, 1, by ring⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := hf.2 (fghBase n r) hs_mem (by omega)
    have hf_not_mem : ∀ a' b' c' d' : ℕ, 1 ≤ a' →
        w ≠ a' * fghBase n r + b' * (fghBase n r + 3) +
          c' * (fghBase n r + 3 * n + 1) + d' * (fghBase n r + 3 * n + 2) := by
      intro a' b' c' d' ha' hEq
      have hsub : a' * fghBase n r = fghBase n r + (a' - 1) * fghBase n r := by
        zify [ha']; ring
      have hf_eq : f = ((a' - 1) * fghBase n r + b' * (fghBase n r + 3) +
          c' * (fghBase n r + 3 * n + 1) + d' * (fghBase n r + 3 * n + 2) : ℕ) := by
        have hsub_z := congrArg (Nat.cast (R := ℤ)) hsub
        push_cast [ha'] at hsub_z
        have hEq_z := congrArg (Nat.cast (R := ℤ)) hEq
        push_cast at hEq_z ⊢
        linarith
      exact hf.1 _ ((mem_fghSemigroup_iff n r _).mpr ⟨a' - 1, b', c', d', rfl⟩) hf_eq.symm
    have hP_ex : ∃ b : ℕ, ∃ c d : ℕ,
        w = b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) +
          d * (fghBase n r + 3 * n + 2) := by
      obtain ⟨a, b, c, d, ha⟩ := (mem_fghSemigroup_iff n r w).mp hw_mem
      rcases eq_or_ne a 0 with rfl | ha0
      · exact ⟨b, c, d, by simpa using ha⟩
      · exact absurd ha (hf_not_mem a b c d (Nat.pos_of_ne_zero ha0))
    classical
    obtain ⟨c, d, hbcd⟩ := Nat.find_spec hP_ex
    generalize hb_def : Nat.find hP_ex = b at hbcd
    have hb_min : ∀ b' c' d' : ℕ, b' < b →
        b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) ≠
          b' * (fghBase n r + 3) + c' * (fghBase n r + 3 * n + 1) +
            d' * (fghBase n r + 3 * n + 2) := fun b' c' d' hlt hEq ↦
      Nat.find_min hP_ex (hb_def.symm ▸ hlt) ⟨c', d', hbcd.trans hEq⟩
    have hw_not_bcd : ∀ a' b' c' d' : ℕ, 1 ≤ a' →
        b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) ≠
          a' * fghBase n r + b' * (fghBase n r + 3) +
            c' * (fghBase n r + 3 * n + 1) + d' * (fghBase n r + 3 * n + 2) :=
      fun a' b' c' d' ha' ↦ hbcd ▸ hf_not_mem a' b' c' d' ha'
    have hgen1 : ∃ a₁ c₁ d₁ : ℕ,
        b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) +
            d * (fghBase n r + 3 * n + 2) + 3 =
          a₁ * fghBase n r + c₁ * (fghBase n r + 3 * n + 1) + d₁ * (fghBase n r + 3 * n + 2) := by
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := hf.2 (fghBase n r + 3) hs1_mem (by omega)
      obtain ⟨a₁, b₁, c₁, d₁, hw₁_rep⟩ := (mem_fghSemigroup_iff n r w₁).mp hw₁
      have hw1_nat : w₁ = w + 3 := by omega
      have hb1_zero : b₁ = 0 := by
        by_contra hb1_ne
        have hsub : b₁ * (fghBase n r + 3) = (fghBase n r + 3) + (b₁ - 1) * (fghBase n r + 3) := by
          zify [Nat.pos_of_ne_zero hb1_ne]; ring
        have ha_exp : (a₁ + 1) * fghBase n r = a₁ * fghBase n r + fghBase n r := by ring
        exact hf_not_mem (a₁ + 1) (b₁ - 1) c₁ d₁ (by omega) (by omega)
      subst hb1_zero
      simp only [zero_mul, add_zero] at hw₁_rep
      exact ⟨a₁, c₁, d₁, by omega⟩
    have hgen2 : ∃ a₂ b₂ d₂ : ℕ,
        b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) +
            d * (fghBase n r + 3 * n + 2) + (3 * n + 1) =
          a₂ * fghBase n r + b₂ * (fghBase n r + 3) + d₂ * (fghBase n r + 3 * n + 2) := by
      obtain ⟨w₂, hw₂, hw₂_eq⟩ := hf.2 (fghBase n r + 3 * n + 1) hs2_mem (by omega)
      obtain ⟨a₂, b₂, c₂, d₂, hw₂_rep⟩ := (mem_fghSemigroup_iff n r w₂).mp hw₂
      have hw2_nat : w₂ = w + (3 * n + 1) := by omega
      have hc2_zero : c₂ = 0 := by
        by_contra hc2_ne
        have hsub : c₂ * (fghBase n r + 3 * n + 1) =
            (fghBase n r + 3 * n + 1) + (c₂ - 1) * (fghBase n r + 3 * n + 1) := by
          zify [Nat.pos_of_ne_zero hc2_ne]; ring
        have ha_exp : (a₂ + 1) * fghBase n r = a₂ * fghBase n r + fghBase n r := by ring
        exact hf_not_mem (a₂ + 1) b₂ (c₂ - 1) d₂ (by omega) (by omega)
      subst hc2_zero
      simp only [zero_mul, add_zero] at hw₂_rep
      exact ⟨a₂, b₂, d₂, by omega⟩
    have hgen3 : ∃ a₃ b₃ c₃ : ℕ,
        b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) +
            d * (fghBase n r + 3 * n + 2) + (3 * n + 2) =
          a₃ * fghBase n r + b₃ * (fghBase n r + 3) + c₃ * (fghBase n r + 3 * n + 1) := by
      obtain ⟨w₃, hw₃, hw₃_eq⟩ := hf.2 (fghBase n r + 3 * n + 2) hs3_mem (by omega)
      obtain ⟨a₃, b₃, c₃, d₃, hw₃_rep⟩ := (mem_fghSemigroup_iff n r w₃).mp hw₃
      have hw3_nat : w₃ = w + (3 * n + 2) := by omega
      have hd3_zero : d₃ = 0 := by
        by_contra hd3_ne
        have hsub : d₃ * (fghBase n r + 3 * n + 2) =
            (fghBase n r + 3 * n + 2) + (d₃ - 1) * (fghBase n r + 3 * n + 2) := by
          zify [Nat.pos_of_ne_zero hd3_ne]; ring
        have ha_exp : (a₃ + 1) * fghBase n r = a₃ * fghBase n r + fghBase n r := by ring
        exact hf_not_mem (a₃ + 1) b₃ c₃ (d₃ - 1) (by omega) (by omega)
      subst hd3_zero
      simp only [zero_mul, add_zero] at hw₃_rep
      exact ⟨a₃, b₃, c₃, by omega⟩
    obtain ⟨_, _, _, hc_le, _⟩ := fgh_no_s_in_rep hn hw_not_bcd
    rcases eq_or_ne b 0 with rfl | hb0
    · simp only [zero_mul, zero_add] at hbcd hw_not_bcd hgen2 hgen3
      obtain ⟨c', hc'_le, hc'_mod, hc'_eq⟩ :=
        fgh_pf_subset_b_zero hn hr hc_le hw_not_bcd hgen2 hgen3
      have hw_eqC : w = fghCandidateC n r c' + fghBase n r := hbcd.trans hc'_eq
      have hf_eq : f = (fghCandidateC n r c' : ℤ) := by omega
      rw [hf_eq, fghPFSet_def]
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      rcases hc'_mod with hm | hm
      · refine Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨c' / 3, Finset.mem_range.mpr (by omega), ?_⟩)
        rw [show 3 * (c' / 3) = c' by omega]
      · refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨c' / 3, Finset.mem_range.mpr (by omega), ?_⟩)
        rw [show 3 * (c' / 3) + 1 = c' by omega]
    · have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb0
      rcases fgh_pf_subset_b_pos hn hr hb_pos hb_min hw_not_bcd hgen1 hgen2 hgen3 with
        hA | ⟨j, hj, hB⟩
      · have hw_eqA : w = fghCandidateA n r + fghBase n r := hbcd.trans hA
        have hf_eq : f = (fghCandidateA n r : ℤ) := by omega
        rw [hf_eq, fghPFSet_def]
        exact Finset.mem_insert_self _ _
      · have hw_eqB : w = fghCandidateB n r j + fghBase n r := hbcd.trans hB
        have hf_eq : f = (fghCandidateB n r j : ℤ) := by omega
        rw [hf_eq, fghPFSet_def]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
  · rw [fghPFSet_def] at hf
    rcases Finset.mem_insert.mp hf with rfl | hrest
    · exact fghCandidateA_mem_pf hn hr
    · rcases Finset.mem_union.mp hrest with hB | hC
      · rcases Finset.mem_image.mp hB with ⟨j, hj, rfl⟩
        exact fghCandidateB_mem_pf hn hr (Finset.mem_range.mp hj)
      · rcases Finset.mem_union.mp hC with hC0 | hC1
        · rcases Finset.mem_image.mp hC0 with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk
          exact fghCandidateC_mem_pf hn hr (by omega) (Or.inl (by omega))
        · rcases Finset.mem_image.mp hC1 with ⟨k, hk, rfl⟩
          rw [Finset.mem_range] at hk
          exact fghCandidateC_mem_pf hn hr (by omega) (Or.inr (by omega))

/-- **Fröberg–Gottlieb–Häggkvist family**: for any `n ≥ 2` and `r ≥ 3 * n + 2`, with
`s = r * (3 * n + 2) + 3`, the numerical semigroup
`fghSemigroup n r = ⟨s, s + 3, s + 3 * n + 1, s + 3 * n + 2⟩` has embedding dimension `4` and
type `3 * n + 2`. -/
theorem remark_largetype_fgh_family {n r : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r) :
    (fghSemigroup n r).IsNumericalSemigroup ∧
      (fghSemigroup n r).embeddingDimension = 4 ∧
      (fghSemigroup n r).numericalType = 3 * n + 2 := by
  refine ⟨isNumericalSemigroup_fghSemigroup n r, embeddingDimension_fghSemigroup hn hr, ?_⟩
  rw [AddSubmonoid.numericalType_def, pseudoFrobeniusSet_fghSemigroup_eq hn hr,
    Set.ncard_coe_finset, card_fghPFSet hn hr]

end PseudoFrobeniusClassification

end Papers.arxiv_2208_14100
