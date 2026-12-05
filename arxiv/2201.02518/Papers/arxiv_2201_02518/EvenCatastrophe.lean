module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
"Skew Dyck paths with catastrophes", arXiv:2201.02518 (v1),
https://arxiv.org/abs/2201.02518. Original paper copyright (c) 2022 Helmut Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_02518.GeneralCatastrophe

import Mathlib.Tactic.LinearCombination

/-!
# Positive Even-Level Catastrophes (Section 4 Explicit Example)

This module formalizes the explicit Section 4 example of Helmut Prodinger, *Skew Dyck paths with
catastrophes* (`arXiv:2201.02518v1`, `main.tex:646`), where catastrophe drops to the ground are
permitted only from positive even heights `skewEvenCatastropheSet = {i : ℕ | 2 ≤ i ∧ Even i}`.

Using the general `C`-invariance results from `GeneralCatastrophe` together with the even geometric
series `tsum_even_pow_add_two_skewInvRoot1Series` from `SkewRadical`, we derive rationalized
quintic-denominator closed forms in `ℚ⟦X⟧` and `ℚ⸨X⸩` for `f_0`, return-to-zero excursions, and
open-ended walks, together with their initial power-series expansions through degree `11`.

## Main declarations

- `Papers.arxiv_2201_02518.skewEvenCatastropheSet`: the set `{i : ℕ | 2 ≤ i ∧ Even i}`.
- `Papers.arxiv_2201_02518.tsum_indicator_skewEvenCatastropheSet`: geometric sum
  `∑_{i ∈ 2ℕ₊} r_1^{-i} = r_1^{-2} (1 - r_1^{-2})⁻¹`.
- `Papers.arxiv_2201_02518.skewEvenDenom`, `Papers.arxiv_2201_02518.skewClosedEvenF0`,
  `Papers.arxiv_2201_02518.skewClosedEvenOpen`: quintic denominator and rationalized closed
  forms.
- `Papers.arxiv_2201_02518.skewGenFSeries_even_zero_eq`,
  `Papers.arxiv_2201_02518.coe_skewGenFSeries_even_zero_closedForm`,
  `Papers.arxiv_2201_02518.skewGenExcursionSeries_even_mul_denom`,
  `Papers.arxiv_2201_02518.coe_skewGenExcursionSeries_even_closedForm`,
  `Papers.arxiv_2201_02518.skewGenOpenSeries_even_eq`,
  `Papers.arxiv_2201_02518.coe_skewGenOpenSeries_even_closedForm`: closed forms for `f_0`,
  excursions, and open walks under positive even-level catastrophes.
- `Papers.arxiv_2201_02518.X_pow_twelve_dvd_skewClosedEvenF0_sub`,
  `Papers.arxiv_2201_02518.X_pow_twelve_dvd_skewGenExcursionSeries_even_sub`,
  `Papers.arxiv_2201_02518.X_pow_twelve_dvd_skewClosedEvenOpen_sub`,
  `Papers.arxiv_2201_02518.map_coeff_skewGenFSeries_even_zero_range`,
  `Papers.arxiv_2201_02518.map_coeff_skewGenExcursionSeries_even_range`,
  `Papers.arxiv_2201_02518.map_coeff_skewGenOpenSeries_even_range`: initial expansions
  through degree `11`.

## Source correspondence

Source file: `main.tex` (`arXiv:2201.02518v1`):

- Section 4, Conclusion (lines 644–647): explicit analysis of the even-level catastrophe example.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02518

noncomputable section

open PowerSeries (X coeff constantCoeff)
open scoped LaurentSeries PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Positive Even-Level Catastrophe Set and Geometric Sum -/

/-- The catastrophe set `{i : ℕ | 2 ≤ i ∧ Even i}` from Section 4 (`main.tex`, L646): drops to
ground are permitted only from positive even heights `2, 4, 6, ...`. -/
def skewEvenCatastropheSet : Set ℕ := {i : ℕ | 2 ≤ i ∧ Even i}

/-- Evaluation of the catastrophe index sum for `skewEvenCatastropheSet`:
`∑_{i ∈ 2ℕ₊} r_1^{-i} = r_1^{-2} (1 - r_1^{-2})⁻¹`. -/
theorem tsum_indicator_skewEvenCatastropheSet :
    (∑' i : ℕ, skewEvenCatastropheSet.indicator (fun i ↦ skewInvRoot1Series ^ i) i) =
      skewInvRoot1Series ^ 2 * (1 - skewInvRoot1Series ^ 2)⁻¹ := by
  classical
  let g : ℕ → ℚ⟦X⟧ := fun i ↦ skewInvRoot1Series ^ i
  let f : ℕ → ℕ := fun k ↦ 2 * k + 2
  have hg : ∀ n i : ℕ, n < i → coeff n (g i) = 0 := fun _ _ h ↦
    coeff_lt_pow_skewInvRoot1Series h
  have hts : (∑' i : ℕ, skewEvenCatastropheSet.indicator g i) =
      ∑' k : ℕ, g (f k) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [skewGen_coeff_tsum_indicator skewEvenCatastropheSet g hg n]
    have hs_even : HasSum (fun k : ℕ ↦ coeff n (g (f k)))
        (coeff n (∑' k : ℕ, g (f k))) := by
      have hsum := summable_even_pow_add_two_skewInvRoot1Series.hasSum
      rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hsum
      exact hsum n
    have hfin_even : HasSum (fun k : ℕ ↦ coeff n (g (f k)))
        (∑ k ∈ Finset.range (n / 2), coeff n (g (f k))) := by
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      exact coeff_lt_pow_skewInvRoot1Series (by dsimp [f]; omega)
    rw [hs_even.unique hfin_even]
    have hsubset :
        ∑ i ∈ Finset.range (n + 1), skewEvenCatastropheSet.indicator (fun i ↦ coeff n (g i)) i =
          ∑ k ∈ Finset.range (n / 2), coeff n (g (f k)) := by
      let emb : ℕ ↪ ℕ := ⟨f, fun _ _ h ↦ by dsimp [f] at h; omega⟩
      have hemb : ∀ k, emb k = 2 * k + 2 := fun _ ↦ rfl
      have hsub : (Finset.range (n / 2)).map emb ⊆ Finset.range (n + 1) := by
        intro i hi
        rw [Finset.mem_map] at hi
        rcases hi with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk ⊢
        rw [hemb]; omega
      have hmem : ∀ k ∈ Finset.range (n / 2), emb k ∈ skewEvenCatastropheSet := by
        intro k _
        exact ⟨by rw [hemb]; omega, ⟨k + 1, by rw [hemb]; omega⟩⟩
      have hnot : ∀ i ∈ Finset.range (n + 1), i ∉ (Finset.range (n / 2)).map emb →
          i ∉ skewEvenCatastropheSet := by
        intro i hi hni ⟨hi2, ⟨m, hm⟩⟩
        rw [Finset.mem_range] at hi
        apply hni
        rw [Finset.mem_map]
        refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [hemb]; omega
      rw [← Finset.sum_subset hsub (fun i hi hni ↦ Set.indicator_of_notMem (hnot i hi hni) _),
        Finset.sum_map]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact Set.indicator_of_mem (hmem k hk) _
    rw [← hsubset]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ skewEvenCatastropheSet
    · simp [hi]
    · simp [hi]
  rw [hts]
  exact tsum_even_pow_add_two_skewInvRoot1Series

/-! ### 2. Quintic Rationalized Closed Forms for `f_0`, Excursions, and Open Walks -/

/-- Quintic rationalized denominator for positive even-level catastrophes:
`2(1 + X - 4X^2 - 7X^3 - X^4 + X^5) ∈ ℚ⟦X⟧`. -/
def skewEvenDenom : ℚ⟦X⟧ :=
  2 * (1 + X - 4 * X ^ 2 - 7 * X ^ 3 - X ^ 4 + X ^ 5)

/-- Unfolding identity for `skewEvenDenom`. -/
theorem skewEvenDenom_def :
    skewEvenDenom = 2 * (1 + X - 4 * X ^ 2 - 7 * X ^ 3 - X ^ 4 + X ^ 5) := by rfl

@[simp, grind =]
theorem constantCoeff_skewEvenDenom : constantCoeff skewEvenDenom = 2 := by
  simp [skewEvenDenom_def, map_ofNat]

/-- `skewEvenDenom` has nonzero constant coefficient `2`, hence is a unit in `ℚ⟦X⟧`. -/
theorem constantCoeff_skewEvenDenom_ne_zero : constantCoeff skewEvenDenom ≠ 0 := by simp

/-- Closed-form series for `f_0` when catastrophes are restricted to positive even heights:
`(1 + 2X - 4X^2 - 12X^3 - X^4 + 2X^5 + (1 - X^2)√(1 - 6X^2 + 5X^4)) / skewEvenDenom`. -/
def skewClosedEvenF0 : ℚ⟦X⟧ :=
  (1 + 2 * X - 4 * X ^ 2 - 12 * X ^ 3 - X ^ 4 + 2 * X ^ 5 + (1 - X ^ 2) * skewRadical) *
    skewEvenDenom⁻¹

/-- Unfolding identity for `skewClosedEvenF0`. -/
theorem skewClosedEvenF0_def :
    skewClosedEvenF0 =
      (1 + 2 * X - 4 * X ^ 2 - 12 * X ^ 3 - X ^ 4 + 2 * X ^ 5 + (1 - X ^ 2) * skewRadical) *
        skewEvenDenom⁻¹ := by rfl

@[simp, grind =]
theorem constantCoeff_skewClosedEvenF0 : constantCoeff skewClosedEvenF0 = 1 := by
  simp [skewClosedEvenF0_def]; norm_num

/-- Closed-form open-ended series when catastrophes are restricted to positive even heights:
`(-1 - 2X + 6X^2 + 9X^3 + X^4 - X^5 + (3 + 6X + X^2 - X^3)√(1 - 6X^2 + 5X^4)) / skewEvenDenom`.
-/
def skewClosedEvenOpen : ℚ⟦X⟧ :=
  (-1 - 2 * X + 6 * X ^ 2 + 9 * X ^ 3 + X ^ 4 - X ^ 5 +
      (3 + 6 * X + X ^ 2 - X ^ 3) * skewRadical) * skewEvenDenom⁻¹

/-- Unfolding identity for `skewClosedEvenOpen`. -/
theorem skewClosedEvenOpen_def :
    skewClosedEvenOpen =
      (-1 - 2 * X + 6 * X ^ 2 + 9 * X ^ 3 + X ^ 4 - X ^ 5 +
          (3 + 6 * X + X ^ 2 - X ^ 3) * skewRadical) * skewEvenDenom⁻¹ := by rfl

@[simp, grind =]
theorem constantCoeff_skewClosedEvenOpen : constantCoeff skewClosedEvenOpen = 1 := by
  simp [skewClosedEvenOpen_def, map_ofNat]; norm_num

private lemma skewEvenF0_mul_denom :
    skewClosedEvenF0 * skewEvenDenom =
      1 + 2 * X - 4 * X ^ 2 - 12 * X ^ 3 - X ^ 4 + 2 * X ^ 5 + (1 - X ^ 2) * skewRadical := by
  rw [skewClosedEvenF0_def, mul_assoc,
    PowerSeries.inv_mul_cancel _ constantCoeff_skewEvenDenom_ne_zero, mul_one]

private lemma skewEvenOpen_mul_denom :
    skewClosedEvenOpen * skewEvenDenom =
      -1 - 2 * X + 6 * X ^ 2 + 9 * X ^ 3 + X ^ 4 - X ^ 5 +
        (3 + 6 * X + X ^ 2 - X ^ 3) * skewRadical := by
  rw [skewClosedEvenOpen_def, mul_assoc,
    PowerSeries.inv_mul_cancel _ constantCoeff_skewEvenDenom_ne_zero, mul_one]

private lemma skewEvenF0_linear_eq :
    skewClosedEvenF0 =
      1 + X * skewClosedEvenF0 * (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) *
        (skewInvRoot1Series ^ 2 * (1 - skewInvRoot1Series ^ 2)⁻¹) := by
  set A : ℚ⟦X⟧ := 1 + X ^ 2 + skewRadical
  have h1r2_ne : constantCoeff (1 - skewInvRoot1Series ^ 2) ≠ 0 := by simp
  have hr1_sq : skewInvRoot1Series ^ 2 * A ^ 2 = 4 * X ^ 2 := by
    have hr := skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical
    calc skewInvRoot1Series ^ 2 * A ^ 2 = (skewInvRoot1Series * A) ^ 2 := by ring
      _ = (2 * X) ^ 2 := by rw [hr]
      _ = 4 * X ^ 2 := by ring
  have hA_mul : (1 - skewInvRoot1Series ^ 2) * A ^ 2 = A ^ 2 - 4 * X ^ 2 := by
    linear_combination -hr1_sq
  have hr2r1 : (skewRoot2Series * skewInvRoot1Series) * A = 1 + X ^ 2 - skewRadical := by
    calc (skewRoot2Series * skewInvRoot1Series) * A
        = skewRoot2Series * (skewInvRoot1Series * A) := by ring
      _ = skewRoot2Series * (2 * X) := by rw [skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical]
      _ = 2 * X * skewRoot2Series := by ring
      _ = 1 + X ^ 2 - skewRadical := two_mul_X_mul_skewRoot2Series
  have hfac : (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) * A =
      3 - 3 * X ^ 2 - skewRadical := by
    calc (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) * A
        = A + 2 * ((skewRoot2Series * skewInvRoot1Series) * A) -
            3 * X * (skewInvRoot1Series * A) := by ring
      _ = A + 2 * (1 + X ^ 2 - skewRadical) - 3 * X * (2 * X) := by
          rw [hr2r1, skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical]
      _ = 3 - 3 * X ^ 2 - skewRadical := by dsimp [A]; ring
  refine skewPowerSeries_eq_of_mul_unit_eq h1r2_ne
    (skewPowerSeries_eq_of_mul_unit_eq constantCoeff_skewEvenDenom_ne_zero
      (skewPowerSeries_eq_of_mul_unit_eq (u := A ^ 3) (by simp [A]) ?_))
  have hinv_cancel : (1 - skewInvRoot1Series ^ 2)⁻¹ * (1 - skewInvRoot1Series ^ 2) = 1 :=
    PowerSeries.inv_mul_cancel _ h1r2_ne
  calc skewClosedEvenF0 * (1 - skewInvRoot1Series ^ 2) * skewEvenDenom * A ^ 3
      = (skewClosedEvenF0 * skewEvenDenom) * A * ((1 - skewInvRoot1Series ^ 2) * A ^ 2) := by
        ring
    _ = (1 + 2 * X - 4 * X ^ 2 - 12 * X ^ 3 - X ^ 4 + 2 * X ^ 5 + (1 - X ^ 2) * skewRadical) *
          A * (A ^ 2 - 4 * X ^ 2) := by rw [skewEvenF0_mul_denom, hA_mul]
    _ = skewEvenDenom * A * (A ^ 2 - 4 * X ^ 2) +
          4 * X ^ 3 * (skewClosedEvenF0 * skewEvenDenom) * (3 - 3 * X ^ 2 - skewRadical) := by
        rw [skewEvenF0_mul_denom, skewEvenDenom_def]
        dsimp [A]
        linear_combination (-skewRadical ^ 2 * X ^ 2 + skewRadical ^ 2 -
          2 * skewRadical * X ^ 4 + 2 * skewRadical * X ^ 3 + 4 * skewRadical * X ^ 2 +
          2 * skewRadical - 5 * X ^ 6 + 2 * X ^ 5 + 27 * X ^ 4 + 10 * X ^ 3 + X ^ 2 + 1) *
          skewRadical_sq
    _ = skewEvenDenom * A * ((1 - skewInvRoot1Series ^ 2) * A ^ 2) +
          X * (skewClosedEvenF0 * skewEvenDenom) *
            ((1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) * A) *
            (skewInvRoot1Series ^ 2 * A ^ 2) := by
        rw [hA_mul, hfac, hr1_sq]; ring
    _ = skewEvenDenom * (1 - skewInvRoot1Series ^ 2) * A ^ 3 +
          X * (skewClosedEvenF0 * skewEvenDenom) *
            (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) *
            (skewInvRoot1Series ^ 2 *
              ((1 - skewInvRoot1Series ^ 2)⁻¹ * (1 - skewInvRoot1Series ^ 2))) * A ^ 3 := by
        rw [hinv_cancel, mul_one]; ring
    _ = (1 + X * skewClosedEvenF0 * (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) *
            (skewInvRoot1Series ^ 2 * (1 - skewInvRoot1Series ^ 2)⁻¹)) *
          (1 - skewInvRoot1Series ^ 2) * skewEvenDenom * A ^ 3 := by ring

/-- Exact closed form for `f_0` when catastrophes occur only at positive even heights. -/
theorem skewGenFSeries_even_zero_eq :
    skewGenFSeries skewEvenCatastropheSet 0 = skewClosedEvenF0 := by
  have hlin := skewGenFSeries_zero_linear_eq skewEvenCatastropheSet
  rw [tsum_indicator_skewEvenCatastropheSet] at hlin
  set K : ℚ⟦X⟧ :=
    1 - X * (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) *
      (skewInvRoot1Series ^ 2 * (1 - skewInvRoot1Series ^ 2)⁻¹)
  have hK : constantCoeff K ≠ 0 := by simp [K]
  refine skewPowerSeries_eq_of_mul_unit_eq hK ?_
  have h1 : skewGenFSeries skewEvenCatastropheSet 0 * K = 1 := by
    dsimp [K]; linear_combination hlin
  have h2 : skewClosedEvenF0 * K = 1 := by
    dsimp [K]; linear_combination skewEvenF0_linear_eq
  rw [h1, h2]

private lemma skewEvenDenom_laurent_ne_zero : (skewEvenDenom : ℚ⸨X⸩) ≠ 0 := by
  intro h
  apply constantCoeff_skewEvenDenom_ne_zero
  have hps : skewEvenDenom = 0 :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by simpa only [map_zero] using h)
  rw [hps, map_zero]

/-- Laurent-field closed form for `f_0` under positive even-level catastrophes. -/
theorem coe_skewGenFSeries_even_zero_closedForm :
    (skewGenFSeries skewEvenCatastropheSet 0 : ℚ⸨X⸩) =
      (1 + 2 * laurentZ - 4 * laurentZ ^ 2 - 12 * laurentZ ^ 3 - laurentZ ^ 4 +
          2 * laurentZ ^ 5 + (1 - laurentZ ^ 2) * (skewRadical : ℚ⸨X⸩)) /
        (2 * (1 + laurentZ - 4 * laurentZ ^ 2 - 7 * laurentZ ^ 3 -
          laurentZ ^ 4 + laurentZ ^ 5)) := by
  have hd := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) skewEvenDenom_def
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, ← laurentZ_def] at hd
  have hm := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) skewEvenF0_mul_denom
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, ← laurentZ_def] at hm
  rw [skewGenFSeries_even_zero_eq, ← hd]
  exact eq_div_of_mul_eq skewEvenDenom_laurent_ne_zero hm

/-- Polynomial-radical closed form for excursions with catastrophes at positive even heights:
`z * (f_0^{even} + g_0^{even} + h_0^{even}) * skewEvenDenom = ...` in `ℚ⟦X⟧`. -/
theorem skewGenExcursionSeries_even_mul_denom :
    X * skewGenExcursionSeries skewEvenCatastropheSet * skewEvenDenom =
      1 + X - 7 * X ^ 2 - 4 * X ^ 3 + 7 * X ^ 4 + 3 * X ^ 5 - X ^ 6 -
        (1 - X - 6 * X ^ 2 - X ^ 3 + X ^ 4) * skewRadical := by
  set A : ℚ⟦X⟧ := 1 + X ^ 2 + skewRadical
  refine skewPowerSeries_eq_of_mul_unit_eq (u := A) (by simp [A]) ?_
  have hr2r1 : (skewRoot2Series * skewInvRoot1Series) * A = 1 + X ^ 2 - skewRadical := by
    calc (skewRoot2Series * skewInvRoot1Series) * A
        = skewRoot2Series * (skewInvRoot1Series * A) := by ring
      _ = skewRoot2Series * (2 * X) := by rw [skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical]
      _ = 2 * X * skewRoot2Series := by ring
      _ = 1 + X ^ 2 - skewRadical := two_mul_X_mul_skewRoot2Series
  have hfac : (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) * A =
      3 - 3 * X ^ 2 - skewRadical := by
    calc (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) * A
        = A + 2 * ((skewRoot2Series * skewInvRoot1Series) * A) -
            3 * X * (skewInvRoot1Series * A) := by ring
      _ = A + 2 * (1 + X ^ 2 - skewRadical) - 3 * X * (2 * X) := by
          rw [hr2r1, skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical]
      _ = 3 - 3 * X ^ 2 - skewRadical := by dsimp [A]; ring
  rw [skewGenExcursionSeries_eq_mul_f0, skewGenFSeries_even_zero_eq]
  calc X * (skewClosedEvenF0 * (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series)) *
        skewEvenDenom * A
      = X * (skewClosedEvenF0 * skewEvenDenom) *
          ((1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) * A) := by ring
    _ = X * (1 + 2 * X - 4 * X ^ 2 - 12 * X ^ 3 - X ^ 4 + 2 * X ^ 5 +
          (1 - X ^ 2) * skewRadical) * (3 - 3 * X ^ 2 - skewRadical) := by
        rw [skewEvenF0_mul_denom, hfac]
    _ = (1 + X - 7 * X ^ 2 - 4 * X ^ 3 + 7 * X ^ 4 + 3 * X ^ 5 - X ^ 6 -
          (1 - X - 6 * X ^ 2 - X ^ 3 + X ^ 4) * skewRadical) * A := by
        dsimp [A]; linear_combination (X ^ 4 - 6 * X ^ 2 - 2 * X + 1) * skewRadical_sq

/-- Laurent-field closed form for excursions with catastrophes at positive even heights. -/
theorem coe_skewGenExcursionSeries_even_closedForm :
    (skewGenExcursionSeries skewEvenCatastropheSet : ℚ⸨X⸩) =
      (1 + laurentZ - 7 * laurentZ ^ 2 - 4 * laurentZ ^ 3 + 7 * laurentZ ^ 4 +
          3 * laurentZ ^ 5 - laurentZ ^ 6 -
          (1 - laurentZ - 6 * laurentZ ^ 2 - laurentZ ^ 3 + laurentZ ^ 4) *
            (skewRadical : ℚ⸨X⸩)) /
        (laurentZ * (2 * (1 + laurentZ - 4 * laurentZ ^ 2 - 7 * laurentZ ^ 3 -
          laurentZ ^ 4 + laurentZ ^ 5))) := by
  have hd := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) skewEvenDenom_def
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, ← laurentZ_def] at hd
  have hm := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) skewGenExcursionSeries_even_mul_denom
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, ← laurentZ_def] at hm
  rw [← hd]
  refine eq_div_of_mul_eq (mul_ne_zero laurentZ_ne_zero skewEvenDenom_laurent_ne_zero) ?_
  linear_combination hm

/-- Exact closed form for the open-ended series when catastrophes occur at positive even heights:
`skewGenOpenSeries skewEvenCatastropheSet = skewClosedEvenOpen`. -/
theorem skewGenOpenSeries_even_eq :
    skewGenOpenSeries skewEvenCatastropheSet = skewClosedEvenOpen := by
  rw [skewGenOpenSeries_eq_excursion_mul_inv, eq_comm,
    PowerSeries.eq_mul_inv_iff_mul_eq constantCoeff_one_sub_skewInvRoot1Series_ne_zero]
  set A : ℚ⟦X⟧ := 1 + X ^ 2 + skewRadical
  have h1sub : (1 - skewInvRoot1Series) * A = 1 - 2 * X + X ^ 2 + skewRadical := by
    calc (1 - skewInvRoot1Series) * A = A - skewInvRoot1Series * A := by ring
      _ = 1 - 2 * X + X ^ 2 + skewRadical := by
          rw [skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical]; dsimp [A]; ring
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℚ))
  refine skewPowerSeries_eq_of_mul_unit_eq constantCoeff_skewEvenDenom_ne_zero
    (skewPowerSeries_eq_of_mul_unit_eq (u := A) (by simp [A]) ?_)
  calc (X * (skewClosedEvenOpen * (1 - skewInvRoot1Series))) * skewEvenDenom * A
      = X * (skewClosedEvenOpen * skewEvenDenom) * ((1 - skewInvRoot1Series) * A) := by ring
    _ = X * (-1 - 2 * X + 6 * X ^ 2 + 9 * X ^ 3 + X ^ 4 - X ^ 5 +
          (3 + 6 * X + X ^ 2 - X ^ 3) * skewRadical) *
          (1 - 2 * X + X ^ 2 + skewRadical) := by rw [skewEvenOpen_mul_denom, h1sub]
    _ = (1 + X - 7 * X ^ 2 - 4 * X ^ 3 + 7 * X ^ 4 + 3 * X ^ 5 - X ^ 6 -
          (1 - X - 6 * X ^ 2 - X ^ 3 + X ^ 4) * skewRadical) * A := by
        dsimp [A]; linear_combination (2 * X + 1) * skewRadical_sq
    _ = (X * skewGenExcursionSeries skewEvenCatastropheSet) * skewEvenDenom * A := by
        rw [skewGenExcursionSeries_even_mul_denom]

/-- Laurent-field closed form for open-ended walks under positive even-level catastrophes. -/
theorem coe_skewGenOpenSeries_even_closedForm :
    (skewGenOpenSeries skewEvenCatastropheSet : ℚ⸨X⸩) =
      (-1 - 2 * laurentZ + 6 * laurentZ ^ 2 + 9 * laurentZ ^ 3 + laurentZ ^ 4 -
          laurentZ ^ 5 + (3 + 6 * laurentZ + laurentZ ^ 2 - laurentZ ^ 3) *
            (skewRadical : ℚ⸨X⸩)) /
        (2 * (1 + laurentZ - 4 * laurentZ ^ 2 - 7 * laurentZ ^ 3 -
          laurentZ ^ 4 + laurentZ ^ 5)) := by
  have hd := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) skewEvenDenom_def
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, ← laurentZ_def] at hd
  have hm := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) skewEvenOpen_mul_denom
  simp only [map_mul, map_add, map_sub, map_neg, map_one, map_pow, map_ofNat,
    ← laurentZ_def] at hm
  rw [skewGenOpenSeries_even_eq, ← hd]
  exact eq_div_of_mul_eq skewEvenDenom_laurent_ne_zero hm

/-! ### 3. Initial Power-Series Expansions Through Degree `11` -/

private lemma dvd_even_of_mul_unit_eq {m : ℕ} {f p u q : ℚ⟦X⟧} (hu : constantCoeff u ≠ 0)
    (hmul : (f - p) * u = X ^ m * q) : X ^ m ∣ f - p := by
  refine ⟨q * u⁻¹, skewPowerSeries_eq_of_mul_unit_eq hu ?_⟩
  rw [hmul, mul_assoc, mul_assoc, PowerSeries.inv_mul_cancel u hu, mul_one]

/-- Congruence modulo `X ^ 12` for `f_0` under positive even-level catastrophes. -/
theorem X_pow_twelve_dvd_skewClosedEvenF0_sub :
    X ^ 12 ∣ skewClosedEvenF0 -
      (1 + X ^ 3 + 4 * X ^ 5 + X ^ 6 + 16 * X ^ 7 + 8 * X ^ 8 + 67 * X ^ 9 +
        48 * X ^ 10 + 291 * X ^ 11) := by
  obtain ⟨rS, hrS⟩ := X_pow_fourteen_dvd_skewRadical_sub
  refine dvd_even_of_mul_unit_eq constantCoeff_skewEvenDenom_ne_zero
    (q := 522 + 3118 * X + 4310 * X ^ 2 + 486 * X ^ 3 - 582 * X ^ 4 +
      X ^ 2 * (1 - X ^ 2) * rS) ?_
  rw [sub_mul, skewEvenF0_mul_denom, skewEvenDenom_def]
  linear_combination (1 - X ^ 2) * hrS

/-- Congruence modulo `X ^ 12` for return-to-zero excursions under positive even-level catastrophes.
-/
theorem X_pow_twelve_dvd_skewGenExcursionSeries_even_sub :
    X ^ 12 ∣ skewGenExcursionSeries skewEvenCatastropheSet -
      (1 + X ^ 2 + X ^ 3 + 3 * X ^ 4 + 5 * X ^ 5 + 11 * X ^ 6 + 23 * X ^ 7 + 45 * X ^ 8 +
        105 * X ^ 9 + 196 * X ^ 10 + 482 * X ^ 11) := by
  obtain ⟨rS, hrS⟩ := X_pow_fourteen_dvd_skewRadical_sub
  refine dvd_even_of_mul_unit_eq constantCoeff_skewEvenDenom_ne_zero
    (q := 1772 + 5148 * X + 6656 * X ^ 2 + 846 * X ^ 3 - 964 * X ^ 4 -
      X * (1 - X - 6 * X ^ 2 - X ^ 3 + X ^ 4) * rS) ?_
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℚ))
  have hm := skewGenExcursionSeries_even_mul_denom
  rw [skewEvenDenom_def] at hm ⊢
  linear_combination hm - (1 - X - 6 * X ^ 2 - X ^ 3 + X ^ 4) * hrS

/-- Congruence modulo `X ^ 12` for open-ended walks under positive even-level catastrophes. -/
theorem X_pow_twelve_dvd_skewClosedEvenOpen_sub :
    X ^ 12 ∣ skewClosedEvenOpen -
      (1 + X + 2 * X ^ 2 + 4 * X ^ 3 + 8 * X ^ 4 + 17 * X ^ 5 + 34 * X ^ 6 + 75 * X ^ 7 +
        151 * X ^ 8 + 339 * X ^ 9 + 689 * X ^ 10 + 1559 * X ^ 11) := by
  obtain ⟨rS, hrS⟩ := X_pow_fourteen_dvd_skewRadical_sub
  refine dvd_even_of_mul_unit_eq constantCoeff_skewEvenDenom_ne_zero
    (q := 6398 + 20922 * X + 22252 * X ^ 2 + 2014 * X ^ 3 - 3118 * X ^ 4 +
      X ^ 2 * (3 + 6 * X + X ^ 2 - X ^ 3) * rS) ?_
  rw [sub_mul, skewEvenOpen_mul_denom, skewEvenDenom_def]
  linear_combination (3 + 6 * X + X ^ 2 - X ^ 3) * hrS

private lemma map_coeff_range_twelve {f p : ℚ⟦X⟧} (hd : X ^ 12 ∣ f - p) :
    (List.range 12).map (fun n ↦ coeff n f) = (List.range 12).map (fun n ↦ coeff n p) := by
  refine List.map_congr_left fun n hn ↦ ?_
  rw [List.mem_range] at hn
  rw [PowerSeries.X_pow_dvd_iff] at hd
  simpa [sub_eq_zero] using hd n hn

/-- Initial coefficients `[z^0, ..., z^11]` of `skewGenFSeries skewEvenCatastropheSet 0`. -/
theorem map_coeff_skewGenFSeries_even_zero_range :
    (List.range 12).map (fun n ↦ coeff n (skewGenFSeries skewEvenCatastropheSet 0)) =
      [1, 0, 0, 1, 0, 4, 1, 16, 8, 67, 48, 291] := by
  rw [skewGenFSeries_even_zero_eq, map_coeff_range_twelve X_pow_twelve_dvd_skewClosedEvenF0_sub]
  simp [List.range_succ, ← map_ofNat PowerSeries.C]

/-- Initial coefficients `[z^0, ..., z^11]` of `skewGenExcursionSeries skewEvenCatastropheSet`. -/
theorem map_coeff_skewGenExcursionSeries_even_range :
    (List.range 12).map (fun n ↦ coeff n (skewGenExcursionSeries skewEvenCatastropheSet)) =
      [1, 0, 1, 1, 3, 5, 11, 23, 45, 105, 196, 482] := by
  rw [map_coeff_range_twelve X_pow_twelve_dvd_skewGenExcursionSeries_even_sub]
  simp [List.range_succ, ← map_ofNat PowerSeries.C]

/-- Initial coefficients `[z^0, ..., z^11]` of `skewGenOpenSeries skewEvenCatastropheSet`. -/
theorem map_coeff_skewGenOpenSeries_even_range :
    (List.range 12).map (fun n ↦ coeff n (skewGenOpenSeries skewEvenCatastropheSet)) =
      [1, 1, 2, 4, 8, 17, 34, 75, 151, 339, 689, 1559] := by
  rw [skewGenOpenSeries_even_eq, map_coeff_range_twelve X_pow_twelve_dvd_skewClosedEvenOpen_sub]
  simp [List.range_succ, ← map_ofNat PowerSeries.C, PowerSeries.coeff_X]

end

end Papers.arxiv_2201_02518

end
