module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darlison Nyirenda, Molatelo Rapudi, "Some
   consequences of Glaisher's map and a generalization of Sylvester's theorem",
   arXiv:2209.10274 (v1), https://arxiv.org/abs/2209.10274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10274.SymmetricSeries
public import PaperLib.NumberTheory.QSeries.SlaterSixteenSeries
public import PaperLib.NumberTheory.QSeries.SlaterModSixteen

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Rogers--Ramanujan Modulo-16 Identities via $(\alpha, \alpha/2 - 1)$-Symmetric Partitions

Formal (`R⟦X⟧`), analytic (`‖q‖ < 1`), and partition-bijective development of Subsection 3.2
(`main.tex`, L321–385) of Nyirenda and Rapudi, *Some consequences of Glaisher's map and a
generalization of Sylvester's theorem* (`arXiv:2209.10274v3`). All declarations hold under
standard Lean axioms.

## Main declarations

* `slaterEven_mul_tprod`, `slaterEven_eq_tprod_mul_invOfUnit`, `slaterEven_eq_tprod_div`,
  `slaterOdd_mul_tprod`, `slaterOdd_eq_tprod_mul_invOfUnit`, `slaterOdd_eq_tprod_div`,
  `tsum_slaterEven_eq_qPochhammerInf_div`, `tsum_slaterEven_eq_tprod_div`,
  `tsum_slaterOdd_eq_qPochhammerInf_div`, `tsum_slaterOdd_eq_tprod_div`: formal and analytic
  forms of Slater's modulo-16 identities (Eqs. 3.2–3.3, , ).
* `powerSeriesMk_cModSixteenEven_eq_slaterModSixteenEvenSeries`,
  `powerSeriesMk_cModSixteenOdd_eq_slaterModSixteenOddSeries`, `tsum_cModSixteenEven_analytic`,
  `tsum_cModSixteenOdd_analytic`: generating-series bridges for modulo-16 restricted partitions.
* `powerSeriesMk_gEven_eq_expand_slaterModSixteenEvenSeries`,
  `dissect_gEven_eq_slaterModSixteenEvenSeries`,
  `powerSeriesMk_gEven_mul_eq_slaterModSixteenEvenSeries`, `gEven_mul_eq_cModSixteenEven`,
  `tsum_gEven_spec_analytic`, `tsum_gEven_mul_analytic`: even-order $(\alpha, \alpha/2 - 1)$
  symmetric partition theorem (Theorem 3.2, ).
* `mem_muGammaSymmetrics_twelve_two_zero_iff`, `gEven_twelve_two_zero`,
  `mem_CModSixteenEvenSet_six_iff`, `cModSixteenEven_six`,
  `gEven_twelve_two_zero_eq_cModSixteenEven_six`: explicit Example 3.3 verification at
  $\alpha = 2, n = 6$.
* `powerSeriesMk_gOdd_eq_X_pow_mul_expand_slaterModSixteenOddSeries`,
  `powerSeriesMk_gOdd_add_half_eq_expand_slaterModSixteenOddSeries`,
  `dissect_gOdd_eq_slaterModSixteenOddSeries`,
  `powerSeriesMk_gOdd_mul_add_half_eq_slaterModSixteenOddSeries`,
  `gOdd_mul_add_half_eq_cModSixteenOdd`, `tsum_gOdd_spec_analytic`,
  `tsum_gOdd_add_half_analytic`, `tsum_gOdd_mul_add_half_analytic`: odd-order
  $(\alpha, \alpha/2 - 1)$ symmetric partition theorem (Theorem 3.3, ).
* `joint_partition_counts_nonvacuity`, `tsum_gEven_mul_analytic_half`,
  `tsum_gOdd_mul_add_half_analytic_half`: joint positive-input non-vacuity checks.

## Source correspondence

* Subsection 3.2 (`main.tex`, L321–385): Equations (3.2)–(3.3),
  Theorem 3.2, Example 3.3 (L357–364), and Theorem 3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_10274

open scoped Finset PowerSeries PowerSeries.WithPiTopology
open PowerSeries (X)

/-! ### Slater's Modulo-16 Rogers--Ramanujan Identities -/

private lemma dvd_one_sub_X_pow_ap {R : Type*} [CommRing R] {c : ℕ} (hc : 1 ≤ c) (b : ℕ) :
    ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ 1 - (X : R⟦X⟧) ^ (c * n + b) - 1 :=
  fun d ↦ ⟨d + 1, fun n hn ↦ by
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by nlinarith))⟩

private lemma slaterEven_tprod_eq_expand {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 7))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 10))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * (n + 1)))) =
      PowerSeries.expand 8 (by decide) (PowerSeries.pentagonalSeries R) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 7))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 10))) := by
  rw [PowerSeries.expand_pentagonalSeries_eq_tprod]
  ring

private lemma slaterOdd_tprod_eq_expand {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 5))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 3))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * (n + 1)))) =
      PowerSeries.expand 8 (by decide) (PowerSeries.pentagonalSeries R) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 5))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 3))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14))) := by
  rw [PowerSeries.expand_pentagonalSeries_eq_tprod]
  ring

private lemma prod_five_tprod_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (b₁ b₂ b₃ b₄ b₅ c₁ c₂ c₃ c₄ c₅ : ℕ)
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₃ : 1 ≤ c₃) (hc₄ : 1 ≤ c₄) (hc₅ : 1 ≤ c₅) :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (c₁ * n + b₁))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (c₂ * n + b₂))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (c₃ * n + b₃))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (c₄ * n + b₄))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (c₅ * n + b₅))) =
      ∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ (c₁ * n + b₁)) * (1 - (X : R⟦X⟧) ^ (c₂ * n + b₂)) *
          (1 - (X : R⟦X⟧) ^ (c₃ * n + b₃)) * (1 - (X : R⟦X⟧) ^ (c₄ * n + b₄)) *
          (1 - (X : R⟦X⟧) ^ (c₅ * n + b₅)) := by
  have h1 := dvd_one_sub_X_pow_ap (R := R) hc₁ b₁
  have h2 := dvd_one_sub_X_pow_ap (R := R) hc₂ b₂
  have h3 := dvd_one_sub_X_pow_ap (R := R) hc₃ b₃
  have h4 := dvd_one_sub_X_pow_ap (R := R) hc₄ b₄
  have h5 := dvd_one_sub_X_pow_ap (R := R) hc₅ b₅
  have h12 : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣
      (1 - (X : R⟦X⟧) ^ (c₁ * n + b₁)) * (1 - (X : R⟦X⟧) ^ (c₂ * n + b₂)) - 1 := fun d ↦ by
    obtain ⟨B₁, hB₁⟩ := h1 d; obtain ⟨B₂, hB₂⟩ := h2 d
    refine ⟨max B₁ B₂, fun n hn ↦ ?_⟩
    rw [show (1 - (X : R⟦X⟧) ^ (c₁ * n + b₁)) * (1 - X ^ (c₂ * n + b₂)) - 1 =
      (1 - X ^ (c₁ * n + b₁) - 1) * (1 - X ^ (c₂ * n + b₂)) +
        (1 - X ^ (c₂ * n + b₂) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hB₁ n (le_of_max_le_left hn)) _)
      (hB₂ n (le_of_max_le_right hn))
  have h123 : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣
      (1 - (X : R⟦X⟧) ^ (c₁ * n + b₁)) * (1 - (X : R⟦X⟧) ^ (c₂ * n + b₂)) *
        (1 - (X : R⟦X⟧) ^ (c₃ * n + b₃)) - 1 := fun d ↦ by
    obtain ⟨B₁, hB₁⟩ := h12 d; obtain ⟨B₂, hB₂⟩ := h3 d
    refine ⟨max B₁ B₂, fun n hn ↦ ?_⟩
    set u := (1 - (X : R⟦X⟧) ^ (c₁ * n + b₁)) * (1 - X ^ (c₂ * n + b₂))
    rw [show u * (1 - (X : R⟦X⟧) ^ (c₃ * n + b₃)) - 1 =
      (u - 1) * (1 - X ^ (c₃ * n + b₃)) + (1 - X ^ (c₃ * n + b₃) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hB₁ n (le_of_max_le_left hn)) _)
      (hB₂ n (le_of_max_le_right hn))
  have h1234 : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣
      (1 - (X : R⟦X⟧) ^ (c₁ * n + b₁)) * (1 - (X : R⟦X⟧) ^ (c₂ * n + b₂)) *
        (1 - (X : R⟦X⟧) ^ (c₃ * n + b₃)) * (1 - (X : R⟦X⟧) ^ (c₄ * n + b₄)) - 1 := fun d ↦ by
    obtain ⟨B₁, hB₁⟩ := h123 d; obtain ⟨B₂, hB₂⟩ := h4 d
    refine ⟨max B₁ B₂, fun n hn ↦ ?_⟩
    set u := (1 - (X : R⟦X⟧) ^ (c₁ * n + b₁)) * (1 - X ^ (c₂ * n + b₂)) *
      (1 - X ^ (c₃ * n + b₃))
    rw [show u * (1 - (X : R⟦X⟧) ^ (c₄ * n + b₄)) - 1 =
      (u - 1) * (1 - X ^ (c₄ * n + b₄)) + (1 - X ^ (c₄ * n + b₄) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hB₁ n (le_of_max_le_left hn)) _)
      (hB₂ n (le_of_max_le_right hn))
  rw [PowerSeries.tprod_mul_tprod h1 h2, PowerSeries.tprod_mul_tprod h12 h3,
    PowerSeries.tprod_mul_tprod h123 h4, PowerSeries.tprod_mul_tprod h1234 h5]

private lemma tprod_mul_invOfUnit_one_sub_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (num : ℕ → R⟦X⟧)
    (hnum : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ num n - 1) :
    (∏' n : ℕ, num n * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) =
      ∏' n : ℕ, num n := by
  have hinv : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣
      PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1 - 1 := fun d ↦ ⟨d, fun n hn ↦ by
    have hcc : PowerSeries.constantCoeff (1 - (X : R⟦X⟧) ^ (n + 1)) = 1 := by simp
    have h1 := PowerSeries.mul_invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1 hcc
    have hid : PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1 - 1 =
        (X : R⟦X⟧) ^ (n + 1) * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1 := by
      calc PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1 - 1
          = PowerSeries.invOfUnit (1 - X ^ (n + 1)) 1 -
              (1 - X ^ (n + 1)) * PowerSeries.invOfUnit (1 - X ^ (n + 1)) 1 := by rw [h1]
        _ = X ^ (n + 1) * PowerSeries.invOfUnit (1 - X ^ (n + 1)) 1 := by ring
    rw [hid]; exact dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ hn)) _⟩
  have hprod : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣
      num n * PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1 - 1 := fun d ↦ by
    obtain ⟨B₁, hB₁⟩ := hnum d; obtain ⟨B₂, hB₂⟩ := hinv d
    refine ⟨max B₁ B₂, fun n hn ↦ ?_⟩
    set v := PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1
    rw [show num n * v - 1 = (num n - 1) * v + (v - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hB₁ n (le_of_max_le_left hn)) _)
      (hB₂ n (le_of_max_le_right hn))
  have hden : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣ 1 - (X : R⟦X⟧) ^ (n + 1) - 1 :=
    fun d ↦ ⟨d, fun n hn ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ hn))⟩
  rw [PowerSeries.tprod_mul_tprod hprod hden]
  exact tprod_congr fun n ↦ by
    rw [mul_assoc, PowerSeries.invOfUnit_mul _ 1 (by simp), mul_one]

/-- Cleared-denominator formal power-series identity for Slater's first modulo-16 identity in
`R⟦X⟧`. -/
theorem slaterEven_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n ^ 2) *
          PowerSeries.invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n)) 1) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 7))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 10))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * (n + 1)))) := by
  simp_rw [QAnalogue.qPochhammer_self_eq_prod_range]
  rw [PowerSeries.tsum_slaterModSixteenEvenSeries,
    PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
    PowerSeries.slaterModSixteenEvenSeries_mul_pentagonalSeries, slaterEven_tprod_eq_expand]

/-- Quotient (`invOfUnit`) formal power-series identity for Slater's first modulo-16 identity in
`R⟦X⟧`. -/
theorem slaterEven_eq_tprod_mul_invOfUnit (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n ^ 2) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n)) 1) =
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 7))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 6))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 10))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * (n + 1))))) *
        PowerSeries.invOfUnit (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) 1 := by
  have hunit : IsUnit (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) := by
    rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
    exact PowerSeries.isUnit_pentagonalSeries R
  have hcc : PowerSeries.constantCoeff (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) = 1 := by
    rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
      PowerSeries.constantCoeff_pentagonalSeries]
  refine hunit.mul_right_cancel ?_
  have hinv := PowerSeries.invOfUnit_mul (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) 1 hcc
  rw [slaterEven_mul_tprod, mul_assoc _ (PowerSeries.invOfUnit _ 1), hinv, mul_one]

/-- Single infinite-product quotient form of Slater's first modulo-16 identity in `R⟦X⟧`. -/
theorem slaterEven_eq_tprod_div (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n ^ 2) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n)) 1) =
      ∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ (8 * n + 7)) * (1 - (X : R⟦X⟧) ^ (8 * n + 1)) *
          (1 - (X : R⟦X⟧) ^ (16 * n + 6)) * (1 - (X : R⟦X⟧) ^ (16 * n + 10)) *
          (1 - (X : R⟦X⟧) ^ (8 * (n + 1))) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1 := by
  have hunit : IsUnit (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) := by
    rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
    exact PowerSeries.isUnit_pentagonalSeries R
  refine hunit.mul_right_cancel ?_
  have hnum : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣
      (1 - (X : R⟦X⟧) ^ (8 * n + 7)) * (1 - (X : R⟦X⟧) ^ (8 * n + 1)) *
        (1 - (X : R⟦X⟧) ^ (16 * n + 6)) * (1 - (X : R⟦X⟧) ^ (16 * n + 10)) *
        (1 - (X : R⟦X⟧) ^ (8 * (n + 1))) - 1 :=
    fun d ↦ ⟨d + 1, fun n hn ↦ by
      rw [show (1 - (X : R⟦X⟧) ^ (8 * n + 7)) * (1 - X ^ (8 * n + 1)) *
          (1 - X ^ (16 * n + 6)) * (1 - X ^ (16 * n + 10)) * (1 - X ^ (8 * (n + 1))) - 1 =
        (1 - X ^ (8 * n + 7)) * (1 - X ^ (8 * n + 1)) * (1 - X ^ (16 * n + 6)) *
          (1 - X ^ (16 * n + 10)) * (-X ^ (8 * (n + 1))) +
        ((1 - X ^ (8 * n + 7)) * (1 - X ^ (8 * n + 1)) * (1 - X ^ (16 * n + 6)) *
          (-X ^ (16 * n + 10)) +
        ((1 - X ^ (8 * n + 7)) * (1 - X ^ (8 * n + 1)) * (-X ^ (16 * n + 6)) +
        ((1 - X ^ (8 * n + 7)) * (-X ^ (8 * n + 1)) + (-X ^ (8 * n + 7))))) by ring]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr (pow_dvd_pow _ (by omega))) _)
        (dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr (pow_dvd_pow _ (by omega))) _)
          (dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr (pow_dvd_pow _ (by omega))) _)
            (dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr (pow_dvd_pow _ (by omega))) _)
              (dvd_neg.mpr (pow_dvd_pow _ (by omega))))))⟩
  rw [slaterEven_mul_tprod, tprod_mul_invOfUnit_one_sub_eq _ hnum]
  simp_rw [show ∀ n : ℕ, 8 * (n + 1) = 8 * n + 8 from fun _ ↦ by omega]
  exact prod_five_tprod_eq_tprod (R := R) 7 1 6 10 8 8 8 16 16 8 (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Cleared-denominator formal power-series identity for Slater's second modulo-16 identity in
`R⟦X⟧`. -/
theorem slaterOdd_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
          PowerSeries.invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 5))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 3))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * (n + 1)))) := by
  simp_rw [QAnalogue.qPochhammer_self_eq_prod_range]
  rw [PowerSeries.tsum_slaterModSixteenOddSeries,
    PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
    PowerSeries.slaterModSixteenOddSeries_mul_pentagonalSeries, slaterOdd_tprod_eq_expand]

/-- Quotient (`invOfUnit`) formal power-series identity for Slater's second modulo-16 identity in
`R⟦X⟧`. -/
theorem slaterOdd_eq_tprod_mul_invOfUnit (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1) =
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 5))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 3))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 2))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * (n + 1))))) *
        PowerSeries.invOfUnit (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) 1 := by
  have hunit : IsUnit (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) := by
    rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
    exact PowerSeries.isUnit_pentagonalSeries R
  have hcc : PowerSeries.constantCoeff (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) = 1 := by
    rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
      PowerSeries.constantCoeff_pentagonalSeries]
  refine hunit.mul_right_cancel ?_
  have hinv := PowerSeries.invOfUnit_mul (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) 1 hcc
  rw [slaterOdd_mul_tprod, mul_assoc _ (PowerSeries.invOfUnit _ 1), hinv, mul_one]

/-- Single infinite-product quotient form of Slater's second modulo-16 identity in `R⟦X⟧`. -/
theorem slaterOdd_eq_tprod_div (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' n : ℕ, (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (2 * n + 1)) 1) =
      ∏' n : ℕ,
        (1 - (X : R⟦X⟧) ^ (8 * n + 5)) * (1 - (X : R⟦X⟧) ^ (8 * n + 3)) *
          (1 - (X : R⟦X⟧) ^ (16 * n + 2)) * (1 - (X : R⟦X⟧) ^ (16 * n + 14)) *
          (1 - (X : R⟦X⟧) ^ (8 * (n + 1))) *
          PowerSeries.invOfUnit (1 - (X : R⟦X⟧) ^ (n + 1)) 1 := by
  have hunit : IsUnit (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) := by
    rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
    exact PowerSeries.isUnit_pentagonalSeries R
  refine hunit.mul_right_cancel ?_
  have hnum : ∀ d, ∃ B, ∀ n, B ≤ n → (X : R⟦X⟧) ^ (d + 1) ∣
      (1 - (X : R⟦X⟧) ^ (8 * n + 5)) * (1 - (X : R⟦X⟧) ^ (8 * n + 3)) *
        (1 - (X : R⟦X⟧) ^ (16 * n + 2)) * (1 - (X : R⟦X⟧) ^ (16 * n + 14)) *
        (1 - (X : R⟦X⟧) ^ (8 * (n + 1))) - 1 :=
    fun d ↦ ⟨d + 1, fun n hn ↦ by
      rw [show (1 - (X : R⟦X⟧) ^ (8 * n + 5)) * (1 - X ^ (8 * n + 3)) *
          (1 - X ^ (16 * n + 2)) * (1 - X ^ (16 * n + 14)) * (1 - X ^ (8 * (n + 1))) - 1 =
        (1 - X ^ (8 * n + 5)) * (1 - X ^ (8 * n + 3)) * (1 - X ^ (16 * n + 2)) *
          (1 - X ^ (16 * n + 14)) * (-X ^ (8 * (n + 1))) +
        ((1 - X ^ (8 * n + 5)) * (1 - X ^ (8 * n + 3)) * (1 - X ^ (16 * n + 2)) *
          (-X ^ (16 * n + 14)) +
        ((1 - X ^ (8 * n + 5)) * (1 - X ^ (8 * n + 3)) * (-X ^ (16 * n + 2)) +
        ((1 - X ^ (8 * n + 5)) * (-X ^ (8 * n + 3)) + (-X ^ (8 * n + 5))))) by ring]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr (pow_dvd_pow _ (by omega))) _)
        (dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr (pow_dvd_pow _ (by omega))) _)
          (dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr (pow_dvd_pow _ (by omega))) _)
            (dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr (pow_dvd_pow _ (by omega))) _)
              (dvd_neg.mpr (pow_dvd_pow _ (by omega))))))⟩
  rw [slaterOdd_mul_tprod, tprod_mul_invOfUnit_one_sub_eq _ hnum]
  simp_rw [show ∀ n : ℕ, 8 * (n + 1) = 8 * n + 8 from fun _ ↦ by omega]
  exact prod_five_tprod_eq_tprod (R := R) 5 3 2 14 8 8 8 16 16 8 (by decide) (by decide)
    (by decide) (by decide) (by decide)

private lemma multipliable_one_sub_pow_ap {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {c : ℕ} (hc : 1 ≤ c) (b : ℕ) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (c * n + b) := by
  refine multipliable_one_sub_of_summable ?_
  have hle : ∀ n : ℕ, ‖q ^ (c * n + b)‖ ≤ ‖q‖ ^ n := fun n ↦ by
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  exact (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hle

private lemma tprod_one_sub_pow_ap_eq_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {c : ℕ} (hc : 1 ≤ c) (b : ℕ) :
    (∏' n : ℕ, (1 - q ^ (c * n + b))) = TauCeti.qPochhammerInf (q ^ b) (q ^ c) := by
  have hqc : ‖q ^ c‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [QSeries.qPochhammerInf_eq_tprod (q ^ b) hqc]
  exact tprod_congr fun n ↦ by rw [← pow_mul, ← pow_add, add_comm b]

/-- Analytic `qPochhammerInf` quotient form of Slater's first modulo-16 identity for
`‖q‖ < 1`. -/
theorem tsum_slaterEven_eq_qPochhammerInf_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n ^ 2) / TauCeti.qPochhammer q q (2 * n)) =
      TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 7) (q ^ 8) *
          TauCeti.qPochhammerInf q (q ^ 8) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 16) /
        TauCeti.qPochhammerInf q q :=
  QCalculus.tsum_slaterModSixteenEven hq

/-- Analytic infinite-product quotient form of Slater's first modulo-16 identity for
`‖q‖ < 1`. -/
theorem tsum_slaterEven_eq_tprod_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n ^ 2) / TauCeti.qPochhammer q q (2 * n)) =
      ∏' n : ℕ,
        ((1 - q ^ (8 * n + 7)) * (1 - q ^ (8 * n + 1)) *
            (1 - q ^ (16 * n + 6)) * (1 - q ^ (16 * n + 10)) * (1 - q ^ (8 * (n + 1)))) /
          (1 - q ^ (n + 1)) := by
  have hm1 := multipliable_one_sub_pow_ap hq (by decide : 1 ≤ 8) 7
  have hm2 := multipliable_one_sub_pow_ap hq (by decide : 1 ≤ 8) 1
  have hm3 := multipliable_one_sub_pow_ap hq (by decide : 1 ≤ 16) 6
  have hm4 := multipliable_one_sub_pow_ap hq (by decide : 1 ≤ 16) 10
  have hm5 : Multipliable fun n : ℕ ↦ 1 - q ^ (8 * (n + 1)) := by
    simpa only [mul_add, mul_one] using multipliable_one_sub_pow_ap hq (by decide : 1 ≤ 8) 8
  have hmd : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa only [one_mul] using multipliable_one_sub_pow_ap hq (by decide : 1 ≤ 1) 1
  have hm12 := hm1.mul hm2
  have hm123 := hm12.mul hm3
  have hm1234 := hm123.mul hm4
  have hm12345 := hm1234.mul hm5
  have hne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [tsum_slaterEven_eq_qPochhammerInf_div hq, QSeries.qPochhammerInf_self_eq_tprod hq,
    ← tprod_one_sub_pow_ap_eq_qPochhammerInf hq (by decide) 8,
    ← tprod_one_sub_pow_ap_eq_qPochhammerInf hq (by decide) 7,
    show TauCeti.qPochhammerInf q (q ^ 8) = TauCeti.qPochhammerInf (q ^ 1) (q ^ 8) by rw [pow_one],
    ← tprod_one_sub_pow_ap_eq_qPochhammerInf hq (by decide) 1,
    ← tprod_one_sub_pow_ap_eq_qPochhammerInf hq (by decide) 6,
    ← tprod_one_sub_pow_ap_eq_qPochhammerInf hq (by decide) 10]
  simp_rw [show ∀ n : ℕ, 8 * n + 8 = 8 * (n + 1) from fun _ ↦ by omega]
  rw [show (∏' n : ℕ, (1 - q ^ (8 * (n + 1)))) * (∏' n : ℕ, (1 - q ^ (8 * n + 7))) *
        (∏' n : ℕ, (1 - q ^ (8 * n + 1))) * (∏' n : ℕ, (1 - q ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 - q ^ (16 * n + 10))) =
      (∏' n : ℕ, (1 - q ^ (8 * n + 7))) * (∏' n : ℕ, (1 - q ^ (8 * n + 1))) *
        (∏' n : ℕ, (1 - q ^ (16 * n + 6))) * (∏' n : ℕ, (1 - q ^ (16 * n + 10))) *
        (∏' n : ℕ, (1 - q ^ (8 * (n + 1)))) by ring,
    ← hm1.tprod_mul hm2, ← hm12.tprod_mul hm3, ← hm123.tprod_mul hm4, ← hm1234.tprod_mul hm5,
    ← hm12345.tprod_div₀ hmd hne]

/-- Analytic `qPochhammerInf` quotient form of Slater's second modulo-16 identity for
`‖q‖ < 1`. -/
theorem tsum_slaterOdd_eq_qPochhammerInf_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q q (2 * n + 1)) =
      TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 8) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 16) /
        TauCeti.qPochhammerInf q q :=
  QCalculus.tsum_slaterModSixteenOdd hq

/-- Analytic infinite-product quotient form of Slater's second modulo-16 identity for
`‖q‖ < 1`. -/
theorem tsum_slaterOdd_eq_tprod_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q q (2 * n + 1)) =
      ∏' n : ℕ,
        ((1 - q ^ (8 * n + 5)) * (1 - q ^ (8 * n + 3)) *
            (1 - q ^ (16 * n + 2)) * (1 - q ^ (16 * n + 14)) * (1 - q ^ (8 * (n + 1)))) /
          (1 - q ^ (n + 1)) := by
  have hm1 := multipliable_one_sub_pow_ap hq (by decide : 1 ≤ 8) 5
  have hm2 := multipliable_one_sub_pow_ap hq (by decide : 1 ≤ 8) 3
  have hm3 := multipliable_one_sub_pow_ap hq (by decide : 1 ≤ 16) 2
  have hm4 := multipliable_one_sub_pow_ap hq (by decide : 1 ≤ 16) 14
  have hm5 : Multipliable fun n : ℕ ↦ 1 - q ^ (8 * (n + 1)) := by
    simpa only [mul_add, mul_one] using multipliable_one_sub_pow_ap hq (by decide : 1 ≤ 8) 8
  have hmd : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa only [one_mul] using multipliable_one_sub_pow_ap hq (by decide : 1 ≤ 1) 1
  have hm12 := hm1.mul hm2
  have hm123 := hm12.mul hm3
  have hm1234 := hm123.mul hm4
  have hm12345 := hm1234.mul hm5
  have hne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := by
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [tsum_slaterOdd_eq_qPochhammerInf_div hq, QSeries.qPochhammerInf_self_eq_tprod hq,
    ← tprod_one_sub_pow_ap_eq_qPochhammerInf hq (by decide) 8,
    ← tprod_one_sub_pow_ap_eq_qPochhammerInf hq (by decide) 5,
    ← tprod_one_sub_pow_ap_eq_qPochhammerInf hq (by decide) 3,
    ← tprod_one_sub_pow_ap_eq_qPochhammerInf hq (by decide) 2,
    ← tprod_one_sub_pow_ap_eq_qPochhammerInf hq (by decide) 14]
  simp_rw [show ∀ n : ℕ, 8 * n + 8 = 8 * (n + 1) from fun _ ↦ by omega]
  rw [show (∏' n : ℕ, (1 - q ^ (8 * (n + 1)))) * (∏' n : ℕ, (1 - q ^ (8 * n + 5))) *
        (∏' n : ℕ, (1 - q ^ (8 * n + 3))) * (∏' n : ℕ, (1 - q ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 - q ^ (16 * n + 14))) =
      (∏' n : ℕ, (1 - q ^ (8 * n + 5))) * (∏' n : ℕ, (1 - q ^ (8 * n + 3))) *
        (∏' n : ℕ, (1 - q ^ (16 * n + 2))) * (∏' n : ℕ, (1 - q ^ (16 * n + 14))) *
        (∏' n : ℕ, (1 - q ^ (8 * (n + 1)))) by ring,
    ← hm1.tprod_mul hm2, ← hm12.tprod_mul hm3, ← hm123.tprod_mul hm4, ← hm1234.tprod_mul hm5,
    ← hm12345.tprod_div₀ hmd hne]

/-! ### Generating-Series Bridges for Modulo-16 Restricted Partitions -/

private lemma tprod_one_sub_eight_split {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {b : ℕ} (_hb : 1 ≤ b) :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + b))) =
      (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (16 * m + b))) *
        (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (16 * m + (b + 8)))) := by
  rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 2)
      (dvd_one_sub_X_pow_ap (by omega) b), Finset.prod_range_succ, Finset.prod_range_one]
  congr 1 <;> exact tprod_congr fun m ↦ by
    congr 2; ring

private lemma tprod_modSixteen_filter_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (S : Finset (ZMod 16)) :
    (∏' k : ℕ, if ((k + 1 : ℕ) : ZMod 16) ∈ S then 1 - (X : R⟦X⟧) ^ (k + 1) else 1) =
      ∏ r ∈ (Finset.range 16).filter (fun r ↦ ((r + 1 : ℕ) : ZMod 16) ∈ S),
        ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + r + 1)) := by
  let g : ℕ → R⟦X⟧ := fun k ↦
    if ((k + 1 : ℕ) : ZMod 16) ∈ S then 1 - (X : R⟦X⟧) ^ (k + 1) else 1
  have hg : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣ g k - 1 := fun d ↦ ⟨d, fun k hk ↦ by
    dsimp [g]; split_ifs
    · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))
    · simp⟩
  rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 16) hg,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.range 16)
      (fun r ↦ ((r + 1 : ℕ) : ZMod 16) ∈ S)]
  have h1 : ∏ r ∈ (Finset.range 16).filter (fun r ↦ ((r + 1 : ℕ) : ZMod 16) ∈ S),
      ∏' n : ℕ, g (16 * n + r) =
      ∏ r ∈ (Finset.range 16).filter (fun r ↦ ((r + 1 : ℕ) : ZMod 16) ∈ S),
        ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + r + 1)) := by
    refine Finset.prod_congr rfl fun r hr ↦ tprod_congr fun n ↦ ?_
    have hmem : ((16 * n + r + 1 : ℕ) : ZMod 16) ∈ S := by
      have hm : ((16 * n + r + 1 : ℕ) : ZMod 16) = ((r + 1 : ℕ) : ZMod 16) := by
        push_cast; rw [show (16 : ZMod 16) = 0 by decide, zero_mul, zero_add]
      rw [hm]; exact (Finset.mem_filter.mp hr).2
    dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, add_assoc]
  have h2 : ∏ r ∈ (Finset.range 16).filter (fun r ↦ ¬ ((r + 1 : ℕ) : ZMod 16) ∈ S),
      ∏' n : ℕ, g (16 * n + r) = 1 :=
    Finset.prod_eq_one fun r hr ↦ by
      have hnmem : ¬ ((r + 1 : ℕ) : ZMod 16) ∈ S := (Finset.mem_filter.mp hr).2
      have heq : (fun n : ℕ ↦ g (16 * n + r)) = fun _ ↦ (1 : R⟦X⟧) := funext fun n ↦ by
        have hm : ((16 * n + r + 1 : ℕ) : ZMod 16) = ((r + 1 : ℕ) : ZMod 16) := by
          push_cast; rw [show (16 : ZMod 16) = 0 by decide, zero_mul, zero_add]
        dsimp [g]; rw [hm, ite_eq_right_iff.mpr fun h ↦ absurd h hnmem]
      rw [heq, tprod_one]
  rw [h1, h2, mul_one]

/-- Formal generating-series identity `∑ cModSixteenEven n * X^n = slaterModSixteenEvenSeries R`
over any commutative ring `R`. -/
theorem powerSeriesMk_cModSixteenEven_eq_slaterModSixteenEvenSeries (R : Type*) [CommRing R] :
    (PowerSeries.mk fun n ↦ (cModSixteenEven n : R)) =
      PowerSeries.slaterModSixteenEvenSeries R := by
  have hZ : (PowerSeries.mk fun n ↦ (cModSixteenEven n : ℤ)) =
      PowerSeries.slaterModSixteenEvenSeries ℤ := by
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    have hc := powerSeriesMk_cModSixteenEven_mul_tprod ℤ
    rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow, tprod_modSixteen_filter_eq] at hc
    have hflt : (Finset.range 16).filter
        (fun r ↦ ((r + 1 : ℕ) : ZMod 16) ∈ ({0, 1, -1, 6, -6, 7, -7, 8} : Finset (ZMod 16))) =
        {0, 5, 6, 7, 8, 9, 14, 15} := by decide
    rw [hflt] at hc
    repeat rw [Finset.prod_insert (by decide)] at hc
    rw [Finset.prod_singleton] at hc
    have hs := PowerSeries.slaterModSixteenEvenSeries_mul_pentagonalSeries ℤ
    rw [PowerSeries.expand_pentagonalSeries_eq_tprod,
      show (fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (8 * (n + 1))) =
        fun n ↦ 1 - (X : ℤ⟦X⟧) ^ (8 * n + 8) from funext fun _ ↦ by ring_nf,
      tprod_one_sub_eight_split (by decide : 1 ≤ 8),
      tprod_one_sub_eight_split (by decide : 1 ≤ 7),
      tprod_one_sub_eight_split (by decide : 1 ≤ 1)] at hs
    have hmul : (PowerSeries.mk fun n ↦ (cModSixteenEven n : ℤ)) * PowerSeries.pentagonalSeries ℤ =
        PowerSeries.slaterModSixteenEvenSeries ℤ * PowerSeries.pentagonalSeries ℤ := by
      rw [hc, hs]; ring
    exact (PowerSeries.isUnit_pentagonalSeries ℤ).mul_right_cancel hmul
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  rw [PowerSeries.map_slaterModSixteenEvenSeries] at hmap
  rw [← hmap]; ext n; simp

/-- Formal generating-series identity `∑ cModSixteenOdd n * X^n = slaterModSixteenOddSeries R`
over any commutative ring `R`. -/
theorem powerSeriesMk_cModSixteenOdd_eq_slaterModSixteenOddSeries (R : Type*) [CommRing R] :
    (PowerSeries.mk fun n ↦ (cModSixteenOdd n : R)) =
      PowerSeries.slaterModSixteenOddSeries R := by
  have hZ : (PowerSeries.mk fun n ↦ (cModSixteenOdd n : ℤ)) =
      PowerSeries.slaterModSixteenOddSeries ℤ := by
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    have hc := powerSeriesMk_cModSixteenOdd_mul_tprod ℤ
    rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow, tprod_modSixteen_filter_eq] at hc
    have hflt : (Finset.range 16).filter
        (fun r ↦ ((r + 1 : ℕ) : ZMod 16) ∈ ({0, 2, -2, 3, -3, 5, -5, 8} : Finset (ZMod 16))) =
        {1, 2, 4, 7, 10, 12, 13, 15} := by decide
    rw [hflt] at hc
    repeat rw [Finset.prod_insert (by decide)] at hc
    rw [Finset.prod_singleton] at hc
    have hs := PowerSeries.slaterModSixteenOddSeries_mul_pentagonalSeries ℤ
    rw [PowerSeries.expand_pentagonalSeries_eq_tprod,
      show (fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (8 * (n + 1))) =
        fun n ↦ 1 - (X : ℤ⟦X⟧) ^ (8 * n + 8) from funext fun _ ↦ by ring_nf,
      tprod_one_sub_eight_split (by decide : 1 ≤ 8),
      tprod_one_sub_eight_split (by decide : 1 ≤ 5),
      tprod_one_sub_eight_split (by decide : 1 ≤ 3)] at hs
    have hmul : (PowerSeries.mk fun n ↦ (cModSixteenOdd n : ℤ)) * PowerSeries.pentagonalSeries ℤ =
        PowerSeries.slaterModSixteenOddSeries ℤ * PowerSeries.pentagonalSeries ℤ := by
      rw [hc, hs]; ring
    exact (PowerSeries.isUnit_pentagonalSeries ℤ).mul_right_cancel hmul
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  rw [PowerSeries.map_slaterModSixteenOddSeries] at hmap
  rw [← hmap]; ext n; simp

private lemma card_restricted_eq_weightedPartitionCountOn (p : ℕ → Prop) [DecidablePred p]
    (n : ℕ) :
    #(Nat.Partition.restricted n p) =
      Combinatorics.weightedPartitionCountOn {m : ℕ | 1 ≤ m ∧ p m} (fun _ ↦ 1) n := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ p m}
  have h1 := powerSeriesMk_card_restricted_mul_tprod_eq_one ℤ p
  let f : ℕ → ℤ⟦X⟧ := fun m ↦
    (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
        S.indicator (fun _ ↦ (1 : ℕ)) (m + 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
  let g : ℕ → ℤ⟦X⟧ := fun m ↦ if p (m + 1) then 1 - (X : ℤ⟦X⟧) ^ (m + 1) else 1
  have hf : ∀ d, ∃ B, ∀ m, B ≤ m → (X : ℤ⟦X⟧) ^ (d + 1) ∣ f m - 1 := fun d ↦ ⟨d, fun m hm ↦ by
    have hdvd := PowerSeries.X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := ℤ) (m + 1)
      m.succ_ne_zero ((S.indicator (fun _ ↦ (1 : ℕ)) (m + 1) : ℕ) : ℤ)
    rw [zpow_natCast] at hdvd
    exact (pow_dvd_pow (X : ℤ⟦X⟧) (Nat.succ_le_succ hm)).trans hdvd⟩
  have hg : ∀ d, ∃ B, ∀ m, B ≤ m → (X : ℤ⟦X⟧) ^ (d + 1) ∣ g m - 1 := fun d ↦ ⟨d, fun m hm ↦ by
    dsimp [g]; split_ifs
    · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))
    · simp⟩
  have h2 : PowerSeries.weightedPartitionSeries ℤ (S.indicator (fun _ ↦ 1)) *
      (∏' m : ℕ, g m) = 1 := by
    rw [PowerSeries.weightedPartitionSeries_eq_tprod (R := ℤ) (S.indicator (fun _ ↦ 1)),
      PowerSeries.tprod_mul_tprod hf hg]
    have hfg : (fun m : ℕ ↦ f m * g m) = fun _ ↦ (1 : ℤ⟦X⟧) := funext fun m ↦ by
      dsimp [f, g]
      by_cases hp : p (m + 1)
      · have hmem : m + 1 ∈ S := ⟨Nat.succ_pos m, hp⟩
        rw [Set.indicator_of_mem hmem, pow_one, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
        simpa [PowerSeries.val_oneSubXPowUnit] using
          Units.inv_mul (PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)
      · have hnmem : m + 1 ∉ S := fun h ↦ hp h.2
        simp [Set.indicator_of_notMem hnmem, hp]
    rw [hfg, tprod_one]
  have hunit : IsUnit (∏' m : ℕ, g m) := by
    have hcc : PowerSeries.constantCoeff (∏' m : ℕ, g m) = 1 := by
      rw [(hasProd_ite_one_sub_X_pow ℤ p).tprod_eq, PowerSeries.constantCoeff_mk]; simp
    rw [PowerSeries.isUnit_iff_constantCoeff, hcc]; exact isUnit_one
  have heq := hunit.mul_right_cancel (h1.trans h2.symm)
  have hcoeff := PowerSeries.ext_iff.mp heq n
  exact Int.ofNat.inj (by simpa [PowerSeries.coeff_weightedPartitionSeries,
    Combinatorics.weightedPartitionCountOn_def] using hcoeff)

private lemma tprod_modSixteen_filter_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (S : Finset (ZMod 16)) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, if ((k + 1 : ℕ) : ZMod 16) ∈ S then 1 - q ^ (k + 1) else 1) =
      ∏ r ∈ (Finset.range 16).filter (fun r ↦ ((r + 1 : ℕ) : ZMod 16) ∈ S),
        TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ 16) := by
  let g : ℕ → 𝕜 := fun k ↦ if ((k + 1 : ℕ) : ZMod 16) ∈ S then 1 - q ^ (k + 1) else 1
  change (∏' k : ℕ, g k) = _
  have hgeom : Summable fun m : ℕ ↦ ‖q ^ (m + 1)‖ :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective Nat.succ_injective).congr
      fun m ↦ (norm_pow q (m + 1)).symm
  let e16 : Fin 16 × ℕ ≃ ℕ :=
    ⟨fun p ↦ 16 * p.2 + p.1.1, fun k ↦ (⟨k % 16, Nat.mod_lt k (by decide)⟩, k / 16),
     fun ⟨r, n⟩ ↦ Prod.ext (Fin.ext (by dsimp; have := r.2; omega))
       (by dsimp; have := r.2; omega),
     fun k ↦ by dsimp; omega⟩
  have hm_g : Multipliable fun p : Fin 16 × ℕ ↦ g (16 * p.2 + p.1.1) := by
    have hcomp : Summable fun p : Fin 16 × ℕ ↦ ‖q ^ (e16 p + 1)‖ :=
      (e16.summable_iff (f := fun k ↦ ‖q ^ (k + 1)‖)).mpr hgeom
    have hsum_g : Summable fun p : Fin 16 × ℕ ↦ ‖1 - g (16 * p.2 + p.1.1)‖ := by
      refine hcomp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
      dsimp [g, e16]; split_ifs <;> simp
    simpa only [sub_sub_cancel] using multipliable_one_sub_of_summable
      (f := fun p : Fin 16 × ℕ ↦ 1 - g (16 * p.2 + p.1.1)) hsum_g
  have hrow : ∀ r : Fin 16, Multipliable fun n : ℕ ↦ g (16 * n + r.1) := fun r ↦ by
    have hsum_r : Summable fun n : ℕ ↦ ‖1 - g (16 * n + r.1)‖ := by
      refine (hgeom.comp_injective
        (fun a b (h : 16 * a + r.1 = 16 * b + r.1) ↦ by omega)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      dsimp [g]; split_ifs <;> simp
    simpa only [sub_sub_cancel] using multipliable_one_sub_of_summable
      (f := fun n : ℕ ↦ 1 - g (16 * n + r.1)) hsum_r
  have heq1 : (∏' k : ℕ, g k) = ∏' p : Fin 16 × ℕ, g (16 * p.2 + p.1.1) := by
    rw [← e16.tprod_eq]; rfl
  have heq : (∏' k : ℕ, g k) = ∏ r : Fin 16, ∏' n : ℕ, g (16 * n + r.1) := by
    rw [heq1, hm_g.tprod_prod' hrow, tprod_fintype]
  rw [heq, ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin 16))
    (fun r ↦ ((r.1 + 1 : ℕ) : ZMod 16) ∈ S)]
  have hA : (∏ r ∈ (Finset.univ : Finset (Fin 16)).filter
        (fun r : Fin 16 ↦ ((r.1 + 1 : ℕ) : ZMod 16) ∈ S), ∏' n : ℕ, g (16 * n + r.1)) =
      ∏ r ∈ (Finset.range 16).filter (fun r ↦ ((r + 1 : ℕ) : ZMod 16) ∈ S),
        TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ 16) := by
    refine Finset.prod_bij (fun r _ ↦ r.1)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr ⊢
        exact ⟨r.2, hr⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        exact ⟨⟨r, hr.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, rfl⟩)
      (fun r hr ↦ ?_)
    have hmem : ((r.1 + 1 : ℕ) : ZMod 16) ∈ S := (Finset.mem_filter.mp hr).2
    rw [← tprod_one_sub_pow_ap_eq_qPochhammerInf hq (by decide : 1 ≤ 16) (r.1 + 1)]
    refine tprod_congr fun n ↦ ?_
    have hm : ((16 * n + r.1 + 1 : ℕ) : ZMod 16) = ((r.1 + 1 : ℕ) : ZMod 16) := by
      push_cast; rw [show (16 : ZMod 16) = 0 by decide, zero_mul, zero_add]
    dsimp [g]; rw [hm, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, add_assoc]
  have hB : (∏ r ∈ (Finset.univ : Finset (Fin 16)).filter
      (fun r : Fin 16 ↦ ¬ ((r.1 + 1 : ℕ) : ZMod 16) ∈ S), ∏' n : ℕ, g (16 * n + r.1)) = 1 :=
    Finset.prod_eq_one fun r hr ↦ by
      have hnmem : ¬ ((r.1 + 1 : ℕ) : ZMod 16) ∈ S := (Finset.mem_filter.mp hr).2
      have heq' : (fun n : ℕ ↦ g (16 * n + r.1)) = fun _ ↦ (1 : 𝕜) := funext fun n ↦ by
        have hm : ((16 * n + r.1 + 1 : ℕ) : ZMod 16) = ((r.1 + 1 : ℕ) : ZMod 16) := by
          push_cast; rw [show (16 : ZMod 16) = 0 by decide, zero_mul, zero_add]
        dsimp [g]; rw [hm, ite_eq_right_iff.mpr fun h ↦ absurd h hnmem]
      rw [heq', tprod_one]
  rw [hA, hB, mul_one]

private lemma tsum_restricted_modSixteen_eq_tprod_div {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (S : Finset (ZMod 16)) {q : 𝕜} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦
        (#(Nat.Partition.restricted n fun m ↦ ¬ (m : ZMod 16) ∈ S) : 𝕜) * q ^ n) ∧
      (∑' n : ℕ, (#(Nat.Partition.restricted n fun m ↦ ¬ (m : ZMod 16) ∈ S) : 𝕜) * q ^ n) =
        (∏ r ∈ (Finset.range 16).filter (fun r ↦ ((r + 1 : ℕ) : ZMod 16) ∈ S),
          TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ 16)) / TauCeti.qPochhammerInf q q := by
  let p : ℕ → Prop := fun m ↦ ¬ (m : ZMod 16) ∈ S
  let T : Set ℕ := {m : ℕ | 1 ≤ m ∧ p m}
  have hT : ∀ k ∈ T, 1 ≤ k := fun _ hk ↦ hk.1
  have hfn : (fun n : ℕ ↦ (#(Nat.Partition.restricted n p) : 𝕜) * q ^ n) =
      fun n ↦ (Combinatorics.weightedPartitionCountOn T (fun _ ↦ 1) n : 𝕜) * q ^ n :=
    funext fun n ↦ by rw [card_restricted_eq_weightedPartitionCountOn p n]
  have hsum : Summable fun n : ℕ ↦ (#(Nat.Partition.restricted n p) : 𝕜) * q ^ n := by
    rw [hfn]
    simpa only [Combinatorics.weightedPartitionCountOn_def] using
      Combinatorics.summable_weightedPartitionCount_mul_pow (𝕜 := 𝕜)
        (Combinatorics.hasPolyWeightGrowth_indicator T Combinatorics.hasPolyWeightGrowth_const_one)
        hq
  refine ⟨hsum, ?_⟩
  rw [hfn, Combinatorics.tsum_weightedPartitionCountOn_eq_tprod hT
    Combinatorics.hasPolyWeightGrowth_const_one hq]
  let s : Set ℕ := {m : ℕ | p (m + 1)}
  let e : s ≃ T :=
    ⟨fun m ↦ ⟨m.1 + 1, Nat.succ_pos m.1, m.2⟩,
     fun k ↦ ⟨k.1 - 1, by
       change p (k.1 - 1 + 1); rw [Nat.sub_add_cancel k.2.1]; exact k.2.2⟩,
     fun _ ↦ Subtype.ext rfl, fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2.1)⟩
  have hsub : (∏' k : T, ((1 - q ^ (k : ℕ)) ^ 1)⁻¹) = ∏' m : s, (1 - q ^ (m.1 + 1))⁻¹ := by
    rw [← e.tprod_eq]; exact tprod_congr fun m ↦ by simp [e]
  have hgeom : Summable fun m : ℕ ↦ ‖q ^ (m + 1)‖ :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective Nat.succ_injective).congr
      fun m ↦ (norm_pow q (m + 1)).symm
  have hm_s : Multipliable fun m : s ↦ (1 - q ^ (m.1 + 1)) :=
    multipliable_one_sub_of_summable (hgeom.comp_injective Subtype.coe_injective)
  have hm_sc : Multipliable fun m : ↑sᶜ ↦ (1 - q ^ (m.1 + 1)) :=
    multipliable_one_sub_of_summable (hgeom.comp_injective Subtype.coe_injective)
  have hm_sinv : Multipliable fun m : s ↦ (1 - q ^ (m.1 + 1))⁻¹ := by
    have hbd : ∀ m : s, ‖1 - (1 - q ^ (m.1 + 1))⁻¹‖ ≤ (1 - ‖q‖)⁻¹ * ‖q ^ (m.1 + 1)‖ := fun m ↦ by
      have hqm : ‖q ^ (m.1 + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
      have hne : 1 - q ^ (m.1 + 1) ≠ 0 := fun h ↦
        hqm.ne (by rw [← sub_eq_zero.mp h, norm_one])
      have hid : 1 - (1 - q ^ (m.1 + 1))⁻¹ = -(q ^ (m.1 + 1) * (1 - q ^ (m.1 + 1))⁻¹) := by
        field_simp [hne]; ring
      have hlow : 1 - ‖q‖ ≤ ‖1 - q ^ (m.1 + 1)‖ := by
        have h1 := norm_sub_norm_le (1 : 𝕜) (q ^ (m.1 + 1))
        have h2 : ‖q ^ (m.1 + 1)‖ ≤ ‖q‖ := by
          rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero _)
        rw [norm_one] at h1; linarith
      rw [hid, norm_neg, norm_mul, norm_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by linarith) hlow) (norm_nonneg _)
    have hsum_inv : Summable fun m : s ↦ ‖1 - (1 - q ^ (m.1 + 1))⁻¹‖ :=
      ((hgeom.comp_injective Subtype.coe_injective).mul_left (1 - ‖q‖)⁻¹).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) hbd
    simpa only [sub_sub_cancel] using
      multipliable_one_sub_of_summable (f := fun m : s ↦ 1 - (1 - q ^ (m.1 + 1))⁻¹) hsum_inv
  have hinv_mul : (∏' m : s, (1 - q ^ (m.1 + 1))⁻¹) * (∏' m : s, (1 - q ^ (m.1 + 1))) = 1 := by
    rw [← hm_sinv.tprod_mul hm_s]
    have h1 : (fun m : s ↦ (1 - q ^ (m.1 + 1))⁻¹ * (1 - q ^ (m.1 + 1))) = fun _ ↦ (1 : 𝕜) :=
      funext fun m ↦ inv_mul_cancel₀ fun h ↦ by
        have hqm : ‖q ^ (m.1 + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
        exact hqm.ne (by rw [← sub_eq_zero.mp h, norm_one])
    rw [h1, tprod_one]
  have hden_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  refine eq_div_of_mul_eq hden_ne ?_
  have hcompl : (∏' m : s, (1 - q ^ (m.1 + 1))) * (∏' m : ↑sᶜ, (1 - q ^ (m.1 + 1))) =
      ∏' k : ℕ, (1 - q ^ (k + 1)) :=
    hm_s.tprod_mul_tprod_compl (f := fun k : ℕ ↦ 1 - q ^ (k + 1)) hm_sc
  rw [hsub, QSeries.qPochhammerInf_self_eq_tprod hq, ← hcompl, ← mul_assoc, hinv_mul, one_mul]
  have hsc_eq : (∏' m : ↑sᶜ, (1 - q ^ (m.1 + 1))) =
      ∏' k : ℕ, if ((k + 1 : ℕ) : ZMod 16) ∈ S then 1 - q ^ (k + 1) else 1 := by
    rw [tprod_subtype (sᶜ) (fun k : ℕ ↦ 1 - q ^ (k + 1))]
    exact tprod_congr fun k ↦ by dsimp [s, p]; simp [Set.mulIndicator_apply]
  rw [hsc_eq, tprod_modSixteen_filter_analytic S hq]

/-- Analytic generating-series identity for `cModSixteenEven` on `‖q‖ < 1`. -/
theorem tsum_cModSixteenEven_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ (cModSixteenEven n : 𝕜) * q ^ n) ∧
      (∑' n : ℕ, (cModSixteenEven n : 𝕜) * q ^ n) =
        ∑' j : ℕ, q ^ (2 * j ^ 2) / TauCeti.qPochhammer q q (2 * j) ∧
      (∑' n : ℕ, (cModSixteenEven n : 𝕜) * q ^ n) =
        TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 7) (q ^ 8) *
            TauCeti.qPochhammerInf q (q ^ 8) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 10) (q ^ 16) /
          TauCeti.qPochhammerInf q q := by
  have hbase := tsum_restricted_modSixteen_eq_tprod_div
    ({0, 1, -1, 6, -6, 7, -7, 8} : Finset (ZMod 16)) hq
  have hflt : (Finset.range 16).filter
      (fun r ↦ ((r + 1 : ℕ) : ZMod 16) ∈ ({0, 1, -1, 6, -6, 7, -7, 8} : Finset (ZMod 16))) =
      {0, 5, 6, 7, 8, 9, 14, 15} := by decide
  rw [hflt] at hbase
  repeat rw [Finset.prod_insert (by decide)] at hbase
  rw [Finset.prod_singleton] at hbase
  have hq8 : ‖q ^ 8‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hs1 := QCalculus.qPochhammerInf_eq_mul_even_odd q hq8
  have hs7 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 7) hq8
  have hs8 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 8) hq8
  rw [show (q ^ 8) ^ 2 = q ^ 16 by ring] at hs1 hs7 hs8
  rw [show q * q ^ 8 = q ^ 9 by ring] at hs1
  rw [show q ^ 7 * q ^ 8 = q ^ 15 by ring] at hs7
  rw [show q ^ 8 * q ^ 8 = q ^ 16 by ring] at hs8
  simp_rw [cModSixteenEven_def, CModSixteenEvenSet_def]
  refine ⟨hbase.1, ?_, ?_⟩
  · rw [hbase.2, tsum_slaterEven_eq_qPochhammerInf_div hq, hs1, hs7, hs8]; ring_nf
  · rw [hbase.2, hs1, hs7, hs8]; ring_nf

/-- Analytic generating-series identity for `cModSixteenOdd` on `‖q‖ < 1`. -/
theorem tsum_cModSixteenOdd_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ (cModSixteenOdd n : 𝕜) * q ^ n) ∧
      (∑' n : ℕ, (cModSixteenOdd n : 𝕜) * q ^ n) =
        ∑' j : ℕ, q ^ (2 * j * (j + 1)) / TauCeti.qPochhammer q q (2 * j + 1) ∧
      (∑' n : ℕ, (cModSixteenOdd n : 𝕜) * q ^ n) =
        TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 8) *
            TauCeti.qPochhammerInf (q ^ 3) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 14) (q ^ 16) /
          TauCeti.qPochhammerInf q q := by
  have hbase := tsum_restricted_modSixteen_eq_tprod_div
    ({0, 2, -2, 3, -3, 5, -5, 8} : Finset (ZMod 16)) hq
  have hflt : (Finset.range 16).filter
      (fun r ↦ ((r + 1 : ℕ) : ZMod 16) ∈ ({0, 2, -2, 3, -3, 5, -5, 8} : Finset (ZMod 16))) =
      {1, 2, 4, 7, 10, 12, 13, 15} := by decide
  rw [hflt] at hbase
  repeat rw [Finset.prod_insert (by decide)] at hbase
  rw [Finset.prod_singleton] at hbase
  have hq8 : ‖q ^ 8‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hs3 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 3) hq8
  have hs5 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 5) hq8
  have hs8 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 8) hq8
  rw [show (q ^ 8) ^ 2 = q ^ 16 by ring] at hs3 hs5 hs8
  rw [show q ^ 3 * q ^ 8 = q ^ 11 by ring] at hs3
  rw [show q ^ 5 * q ^ 8 = q ^ 13 by ring] at hs5
  rw [show q ^ 8 * q ^ 8 = q ^ 16 by ring] at hs8
  simp_rw [cModSixteenOdd_def, CModSixteenOddSet_def]
  refine ⟨hbase.1, ?_, ?_⟩
  · rw [hbase.2, tsum_slaterOdd_eq_qPochhammerInf_div hq, hs3, hs5, hs8]; ring_nf
  · rw [hbase.2, hs3, hs5, hs8]; ring_nf

/-! ### Even-Order $(\alpha, \alpha/2 - 1)$-Symmetric Partitions -/

private lemma two_le_of_pos_even {α : ℕ} (hα : 0 < α) (heven : Even α) : 2 ≤ α := by
  obtain ⟨k, rfl⟩ := heven; omega

private lemma two_mul_half_of_even {α : ℕ} (heven : Even α) : 2 * (α / 2) = α := by
  obtain ⟨k, rfl⟩ := heven; omega

private lemma expand_invOfUnit {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) {D : R⟦X⟧}
    (hD : PowerSeries.constantCoeff D = 1) :
    PowerSeries.expand m hm (PowerSeries.invOfUnit D 1) =
      PowerSeries.invOfUnit (PowerSeries.expand m hm D) 1 := by
  have hD' : PowerSeries.constantCoeff (PowerSeries.expand m hm D) = 1 := by
    rw [PowerSeries.constantCoeff_expand, hD]
  calc PowerSeries.expand m hm (PowerSeries.invOfUnit D 1)
      = PowerSeries.invOfUnit (PowerSeries.expand m hm D) 1 *
          PowerSeries.expand m hm D *
          PowerSeries.expand m hm (PowerSeries.invOfUnit D 1) := by
        rw [PowerSeries.invOfUnit_mul _ 1 hD', one_mul]
    _ = PowerSeries.invOfUnit (PowerSeries.expand m hm D) 1 *
          PowerSeries.expand m hm (D * PowerSeries.invOfUnit D 1) := by rw [mul_assoc, map_mul]
    _ = PowerSeries.invOfUnit (PowerSeries.expand m hm D) 1 := by
        rw [PowerSeries.mul_invOfUnit _ 1 hD, map_one, mul_one]

private lemma expand_prod_one_sub_X_pow {R : Type*} [CommRing R] {α : ℕ} (hα : α ≠ 0) (m : ℕ) :
    PowerSeries.expand α hα (∏ i ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (i + 1))) =
      ∏ i ∈ Finset.range m, (1 - ((X : R⟦X⟧) ^ α) ^ (i + 1)) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [map_sub, map_one, map_pow, PowerSeries.expand_X]

private lemma gEven_exp_eq {α : ℕ} (hα : 0 < α) (heven : Even α) (j : ℕ) :
    α * j * (2 * j - 1) + 2 * j * (α / 2 - 1 + 1) = α * (2 * j ^ 2) := by
  have h2le : 2 ≤ α := two_le_of_pos_even hα heven
  have hhalf : α / 2 - 1 + 1 = α / 2 := by omega
  have hm : 2 * (α / 2) = α := two_mul_half_of_even heven
  rw [hhalf, show 2 * j * (α / 2) = j * (2 * (α / 2)) by ring, hm]
  rcases j with _ | j
  · simp
  · rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; ring

/-- Un-dissected formal generating series of `gEven n α (α / 2 - 1)` for positive even `α` over
any commutative ring `R`. -/
theorem powerSeriesMk_gEven_eq_expand_slaterModSixteenEvenSeries (R : Type*) [CommRing R]
    {α : ℕ} (hα : 0 < α) (heven : Even α) :
    (PowerSeries.mk fun n ↦ (gEven n α (α / 2 - 1) : R)) =
      PowerSeries.expand α hα.ne' (PowerSeries.slaterModSixteenEvenSeries R) := by
  have hZ : (PowerSeries.mk fun n ↦ (gEven n α (α / 2 - 1) : ℤ)) =
      PowerSeries.expand α hα.ne' (PowerSeries.slaterModSixteenEvenSeries ℤ) := by
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    have hg := hasSum_powerSeriesMk_gEven ℤ (two_le_of_pos_even hα heven) (α / 2 - 1)
    have hs := PowerSeries.hasSum_expand (PowerSeries.hasSum_slaterModSixteenEvenSeries ℤ) α hα.ne'
    have hterm : (fun j : ℕ ↦
        PowerSeries.expand α hα.ne' ((X : ℤ⟦X⟧) ^ (2 * j ^ 2) *
          PowerSeries.invOfUnit (∏ i ∈ Finset.range (2 * j), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1)) =
        fun j : ℕ ↦ (X : ℤ⟦X⟧) ^ (α * j * (2 * j - 1) + 2 * j * (α / 2 - 1 + 1)) *
          PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ α) (X ^ α) (2 * j)) 1 :=
      funext fun j ↦ by
        have hcc : PowerSeries.constantCoeff
            (∏ i ∈ Finset.range (2 * j), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) = 1 := by
          rw [map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp
        rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, gEven_exp_eq hα heven j,
          expand_invOfUnit hα.ne' hcc, expand_prod_one_sub_X_pow hα.ne',
          QAnalogue.qPochhammer_self_eq_prod_range]
    rw [hterm] at hs
    exact hg.unique hs
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  ext n; have hn := PowerSeries.ext_iff.mp hmap n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_natCast] at hn
  rw [PowerSeries.coeff_mk, hn]
  by_cases hdvd : α ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, ← PowerSeries.coeff_map,
      PowerSeries.map_slaterModSixteenEvenSeries]
  · rw [PowerSeries.coeff_expand_of_not_dvd α hα.ne' _ hdvd,
      PowerSeries.coeff_expand_of_not_dvd α hα.ne' _ hdvd, map_zero]

/-- If `α` is positive and even and `¬ α ∣ m`, then `gEven m α (α / 2 - 1) = 0`. -/
theorem gEven_eq_zero_of_not_dvd {α m : ℕ} (hα : 0 < α) (heven : Even α) (hm : ¬ α ∣ m) :
    gEven m α (α / 2 - 1) = 0 := by
  have h := PowerSeries.ext_iff.mp
    (powerSeriesMk_gEven_eq_expand_slaterModSixteenEvenSeries ℤ hα heven) m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_expand_of_not_dvd α hα.ne' _ hm] at h
  exact Int.natCast_eq_zero.mp h

/-- `PowerSeries.dissect` extraction for `gEven n α (α / 2 - 1)` when `α` is positive and
even. -/
theorem dissect_gEven_eq_slaterModSixteenEvenSeries (R : Type*) [CommRing R]
    {α : ℕ} (hα : 0 < α) (heven : Even α) :
    PowerSeries.dissect α 0 (PowerSeries.mk fun m ↦ (gEven m α (α / 2 - 1) : R)) =
      PowerSeries.slaterModSixteenEvenSeries R := by
  rw [powerSeriesMk_gEven_eq_expand_slaterModSixteenEvenSeries R hα heven,
    PowerSeries.dissect_expand_zero hα.ne']

/-- Formal generating series of `gEven (α * n) α (α / 2 - 1)` over any commutative ring `R`. -/
theorem powerSeriesMk_gEven_mul_eq_slaterModSixteenEvenSeries (R : Type*) [CommRing R]
    {α : ℕ} (hα : 0 < α) (heven : Even α) :
    (PowerSeries.mk fun n ↦ (gEven (α * n) α (α / 2 - 1) : R)) =
      PowerSeries.slaterModSixteenEvenSeries R := by
  rw [← dissect_gEven_eq_slaterModSixteenEvenSeries R hα heven]
  ext n; simp [PowerSeries.coeff_dissect]

/-- Formal infinite-product identity for the generating series of `gEven (α * n) α (α / 2 - 1)`
in `R⟦X⟧`. -/
theorem powerSeriesMk_gEven_mul_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {α : ℕ} (hα : 0 < α) (heven : Even α) :
    (PowerSeries.mk fun n ↦ (gEven (α * n) α (α / 2 - 1) : R)) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 7))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 6))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 10))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * (n + 1)))) := by
  rw [powerSeriesMk_gEven_mul_eq_slaterModSixteenEvenSeries R hα heven,
    ← PowerSeries.tsum_slaterModSixteenEvenSeries]
  simpa only [QAnalogue.qPochhammer_self_eq_prod_range] using slaterEven_mul_tprod R

/-- For every positive even `α` and every `n`, `gEven (α * n) α (α / 2 - 1)` equals
`cModSixteenEven n`, the number of partitions of `n` into parts not congruent to
`0, ±1, ±6, ±7, 8 (mod 16)`. -/
theorem gEven_mul_eq_cModSixteenEven {α : ℕ} (hα : 0 < α) (heven : Even α) (n : ℕ) :
    gEven (α * n) α (α / 2 - 1) = cModSixteenEven n := by
  have hser : (PowerSeries.mk fun m ↦ (gEven (α * m) α (α / 2 - 1) : ℤ)) =
      PowerSeries.mk fun m ↦ (cModSixteenEven m : ℤ) := by
    rw [powerSeriesMk_gEven_mul_eq_slaterModSixteenEvenSeries ℤ hα heven,
      powerSeriesMk_cModSixteenEven_eq_slaterModSixteenEvenSeries ℤ]
  exact Int.ofNat.inj (by simpa using PowerSeries.ext_iff.mp hser n)

/-- Analytic generating series of `gEven m α (α / 2 - 1)` at `r` (`‖r‖ < 1`) expressed in terms
of `r ^ α`. -/
theorem tsum_gEven_spec_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α : ℕ} (hα : 0 < α) (heven : Even α) {r : 𝕜} (hr : ‖r‖ < 1) :
    (∑' m : ℕ, (gEven m α (α / 2 - 1) : 𝕜) * r ^ m) =
      ∑' j : ℕ, (r ^ α) ^ (2 * j ^ 2) / TauCeti.qPochhammer (r ^ α) (r ^ α) (2 * j) ∧
      (∑' m : ℕ, (gEven m α (α / 2 - 1) : 𝕜) * r ^ m) =
        TauCeti.qPochhammerInf ((r ^ α) ^ 8) ((r ^ α) ^ 8) *
            TauCeti.qPochhammerInf ((r ^ α) ^ 7) ((r ^ α) ^ 8) *
            TauCeti.qPochhammerInf (r ^ α) ((r ^ α) ^ 8) *
            TauCeti.qPochhammerInf ((r ^ α) ^ 6) ((r ^ α) ^ 16) *
            TauCeti.qPochhammerInf ((r ^ α) ^ 10) ((r ^ α) ^ 16) /
          TauCeti.qPochhammerInf (r ^ α) (r ^ α) := by
  have hq : ‖r ^ α‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr hα.ne'
  have ht := tsum_gEven_analytic (two_le_of_pos_even hα heven) (α / 2 - 1) hr
  simp_rw [gEven_exp_eq hα heven, pow_mul r α] at ht
  rw [ht]
  exact ⟨rfl, tsum_slaterEven_eq_qPochhammerInf_div hq⟩

/-- Analytic generating series of `gEven (α * n) α (α / 2 - 1)` on `‖q‖ < 1`. -/
theorem tsum_gEven_mul_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α : ℕ} (hα : 0 < α) (heven : Even α) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (gEven (α * n) α (α / 2 - 1) : 𝕜) * q ^ n) =
      ∑' j : ℕ, q ^ (2 * j ^ 2) / TauCeti.qPochhammer q q (2 * j) ∧
      (∑' n : ℕ, (gEven (α * n) α (α / 2 - 1) : 𝕜) * q ^ n) =
        TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 7) (q ^ 8) *
            TauCeti.qPochhammerInf q (q ^ 8) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 10) (q ^ 16) /
          TauCeti.qPochhammerInf q q := by
  simp_rw [gEven_mul_eq_cModSixteenEven hα heven]
  exact ⟨(tsum_cModSixteenEven_analytic hq).2.1, (tsum_cModSixteenEven_analytic hq).2.2⟩

/-! ### Explicit Verification at `α = 2, n = 6` -/

private lemma sort_parts_eq_of_sortedGE_rr {n : ℕ} (p : n.Partition) (l : List ℕ)
    (hl : l.SortedGE) (hp : p.parts = l) : p.parts.sort (· ≥ ·) = l :=
  hp ▸ List.Perm.eq_of_sortedGE (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE hl
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≥ ·)))

private lemma mem_distinctCongrSet_twelve_two_zero_iff (β : (12 : ℕ).Partition) :
    β ∈ DistinctCongrSet 12 2 0 ↔
      β.parts = {11, 1} ∨ β.parts = {9, 3} ∨ β.parts = {7, 5} := by
  rw [mem_distinctCongrSet_iff_exists]
  refine ⟨fun ⟨hnod, hex⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hval : β.parts.toFinset.val = β.parts := Multiset.dedup_eq_self.mpr hnod
    have hfilt : β.parts.toFinset ∈ ({{11, 1}, {9, 3}, {7, 5}} : Finset (Finset ℕ)) := by
      rw [← show (({1, 3, 5, 7, 9, 11} : Finset ℕ).powerset.filter fun s ↦ s.sum id = 12) =
          {{11, 1}, {9, 3}, {7, 5}} by decide]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun m hm ↦ ?_,
        by rw [Finset.sum, hval, Multiset.map_id]; exact β.parts_sum⟩
      obtain ⟨_, _⟩ := hex m (Multiset.mem_toFinset.mp hm)
      have := β.le_of_mem_parts (Multiset.mem_toFinset.mp hm); simp; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfilt
    rcases hfilt with h | h | h <;> [left; (right; left); (right; right)] <;>
      (rw [← hval, h]; decide)
  · rcases h with h | h | h <;> exact ⟨by rw [h]; decide, fun m hm ↦ by
      rw [h] at hm; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hm; exact ⟨(m - 1) / 2, by omega⟩⟩

private lemma mem_exDistTwelve :
    (⟨{11, 1}, by intro i hi; simp at hi; omega, by decide⟩ : (12 : ℕ).Partition) ∈
        DistinctCongrSet 12 2 0 ∧
      (⟨{9, 3}, by intro i hi; simp at hi; omega, by decide⟩ : (12 : ℕ).Partition) ∈
        DistinctCongrSet 12 2 0 ∧
      (⟨{7, 5}, by intro i hi; simp at hi; omega, by decide⟩ : (12 : ℕ).Partition) ∈
        DistinctCongrSet 12 2 0 := by
  exact ⟨(mem_distinctCongrSet_twelve_two_zero_iff _).mpr (.inl rfl),
    (mem_distinctCongrSet_twelve_two_zero_iff _).mpr (.inr (.inl rfl)),
    (mem_distinctCongrSet_twelve_two_zero_iff _).mpr (.inr (.inr rfl))⟩

private lemma symm_parts_twelve_pair (l : List ℕ) {a b : ℕ} {β : (12 : ℕ).Partition}
    (hp : β.parts = {a, b}) (hβ : β ∈ DistinctCongrSet 12 2 0)
    (hs : [a, b].SortedGE := by decide)
    (hl : [1 + (a - 1) / 2, 2 + (b - 1) / 2] ++
      (List.replicate ((2 - 1) * (2 + (b - 1) / 2 - 2) + 0) 2 ++
        List.replicate ((2 - 1) * (1 + (a - 1) / 2 - (2 + (b - 1) / 2) + 1) - 1) 1) =
        l := by decide) :
    ((muGammaSymmetricEquiv 12 (by omega) 0).symm ⟨β, hβ⟩).1.parts = l := by
  rw [muGammaSymmetricEquiv_symm_apply, distinctCongrToMuGamma_def]; dsimp only
  have hsort := sort_parts_eq_of_sortedGE_rr β [a, b] hs hp
  have hp1 : partAt β 1 = a := by rw [show (1 : ℕ) = 0 + 1 by rfl, partAt_succ, hsort]; rfl
  have hp2 : partAt β 2 = b := by rw [show (2 : ℕ) = 1 + 1 by rfl, partAt_succ, hsort]; rfl
  rw [show β.parts.card = 2 by rw [hp]; simp, show List.range 2 = [0, 1] by decide, List.map_cons,
    List.map_singleton, zero_add, expectedTail_pos 2 0 (by omega),
    show (List.range' 1 (2 - 1)).reverse = [1] by decide, List.flatMap_singleton]
  simp only [Nat.sub_zero, show (1 : ℕ) + 1 = 2 from rfl, hp1, hp2]
  exact congrArg ((↑) : List ℕ → Multiset ℕ) hl

/-- The `(2, 0)`-symmetric partitions of `12` are `(6, 2, 1^4)`, `(5, 3, 2, 1^2)`, and
`(4^2, 2^2)`. -/
theorem mem_muGammaSymmetrics_twelve_two_zero_iff (lam : (12 : ℕ).Partition) :
    lam ∈ muGammaSymmetrics 12 2 0 ↔
      lam.parts = {6, 2, 1, 1, 1, 1} ∨ lam.parts = {5, 3, 2, 1, 1} ∨
        lam.parts = {4, 4, 2, 2} := by
  let e := muGammaSymmetricEquiv 12 (μ := 2) (by omega) 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlam : lam.parts = (e.symm (e ⟨lam, h⟩)).1.parts :=
      congrArg (fun x ↦ x.1.parts) (e.symm_apply_apply ⟨lam, h⟩).symm
    rcases (mem_distinctCongrSet_twelve_two_zero_iff (e ⟨lam, h⟩).1).mp
        (e ⟨lam, h⟩).2 with hy | hy | hy
    · exact Or.inl (hlam.trans (symm_parts_twelve_pair [6, 2, 1, 1, 1, 1] hy _))
    · exact Or.inr (Or.inl (hlam.trans (symm_parts_twelve_pair [5, 3, 2, 1, 1] hy _)))
    · exact Or.inr (Or.inr (hlam.trans (symm_parts_twelve_pair [4, 4, 2, 2] hy _)))
  · rcases h with h | h | h
    · rw [Nat.Partition.ext (h.trans (symm_parts_twelve_pair [6, 2, 1, 1, 1, 1] rfl
        mem_exDistTwelve.1).symm)]; exact (e.symm _).2
    · rw [Nat.Partition.ext (h.trans (symm_parts_twelve_pair [5, 3, 2, 1, 1] rfl
        mem_exDistTwelve.2.1).symm)]; exact (e.symm _).2
    · rw [Nat.Partition.ext (h.trans (symm_parts_twelve_pair [4, 4, 2, 2] rfl
        mem_exDistTwelve.2.2).symm)]; exact (e.symm _).2

/-- Every `(2, 0)`-symmetric partition of `12` has order `2`, hence even order, and
`gEven 12 2 0 = 3`. -/
theorem gEven_twelve_two_zero :
    gEven 12 2 0 = 3 ∧ gOdd 12 2 0 = 0 ∧ gCount 12 2 0 = 3 := by
  have heq : muGammaSymmetrics 12 2 0 =
      { ⟨{6, 2, 1, 1, 1, 1}, by intro i hi; simp at hi; omega, by decide⟩,
        ⟨{5, 3, 2, 1, 1}, by intro i hi; simp at hi; omega, by decide⟩,
        ⟨{4, 4, 2, 2}, by intro i hi; simp at hi; omega, by decide⟩ } := by
    ext lam; simp only [Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff]
    exact mem_muGammaSymmetrics_twelve_two_zero_iff lam
  have hord : ∀ lam ∈ muGammaSymmetrics 12 2 0, order lam = 2 := by
    intro lam hlam
    let e := muGammaSymmetricEquiv 12 (μ := 2) (by omega) 0
    have hcard : (e ⟨lam, hlam⟩).1.parts.card = 2 := by
      rcases (mem_distinctCongrSet_twelve_two_zero_iff (e ⟨lam, hlam⟩).1).mp
          (e ⟨lam, hlam⟩).2 with h | h | h <;> rw [h] <;> decide
    simpa [e] using (card_parts_muGammaSymmetricEquiv (n := 12) (μ := 2) (by omega) 0
      ⟨lam, hlam⟩).symm.trans hcard
  have heven_filt : (muGammaSymmetrics 12 2 0).filter (fun lam ↦ Even (order lam)) =
      muGammaSymmetrics 12 2 0 :=
    Finset.filter_eq_self.mpr fun lam hlam ↦ by rw [hord lam hlam]; exact even_two
  have hcnt : gCount 12 2 0 = 3 := by
    rw [gCount_def, heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff]; decide
  have he : gEven 12 2 0 = 3 := by rw [gEven_def, heven_filt, ← gCount_def, hcnt]
  have ho : gOdd 12 2 0 = 0 := by have := gCount_eq_gEven_add_gOdd 12 2 0; omega
  exact ⟨he, ho, hcnt⟩

/-- The partitions of `6` into parts not congruent to `0, ±1, ±6, ±7, 8 (mod 16)` are `(4, 2)`,
`(3, 3)`, and `(2, 2, 2)`. -/
theorem mem_CModSixteenEvenSet_six_iff (lam : (6 : ℕ).Partition) :
    lam ∈ CModSixteenEvenSet 6 ↔
      lam.parts = {4, 2} ∨ lam.parts = {3, 3} ∨ lam.parts = {2, 2, 2} := by
  rw [mem_CModSixteenEvenSet_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : ∀ m ∈ lam.parts, m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := fun m hm ↦ by
      have hpos := lam.parts_pos hm
      have hle := lam.le_of_mem_parts hm
      have hnot := h m hm
      interval_cases m <;> first | exact absurd (by decide) hnot | omega
    set c2 := lam.parts.count 2; set c3 := lam.parts.count 3
    set c4 := lam.parts.count 4; set c5 := lam.parts.count 5
    have hparts : lam.parts = Multiset.replicate c5 5 + Multiset.replicate c4 4 +
        Multiset.replicate c3 3 + Multiset.replicate c2 2 := by
      ext m; simp only [Multiset.count_add, Multiset.count_replicate]
      by_cases hm : m ∈ lam.parts
      · rcases hmem m hm with rfl | rfl | rfl | rfl <;> simp [c2, c3, c4, c5]
      · have h0 : lam.parts.count m = 0 := Multiset.count_eq_zero.mpr hm
        rw [h0]; split_ifs <;> (try omega) <;> subst_vars <;> simp [c2, c3, c4, c5, h0]
    have hsum := lam.parts_sum
    rw [hparts] at hsum
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
    have hcases : (c5 = 0 ∧ c4 = 1 ∧ c3 = 0 ∧ c2 = 1) ∨
        (c5 = 0 ∧ c4 = 0 ∧ c3 = 2 ∧ c2 = 0) ∨
        (c5 = 0 ∧ c4 = 0 ∧ c3 = 0 ∧ c2 = 3) := by
      have hc5 : c5 ≤ 1 := by omega
      have hc4 : c4 ≤ 1 := by omega
      have hc3 : c3 ≤ 2 := by omega
      interval_cases c5 <;> interval_cases c4 <;> interval_cases c3 <;> omega
    rcases hcases with ⟨h5, h4, h3, h2⟩ | ⟨h5, h4, h3, h2⟩ | ⟨h5, h4, h3, h2⟩
    · left; rw [hparts, h5, h4, h3, h2]; decide
    · right; left; rw [hparts, h5, h4, h3, h2]; decide
    · right; right; rw [hparts, h5, h4, h3, h2]; decide
  · rcases h with h | h | h <;> intro m hm <;> rw [h] at hm <;>
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm <;>
      rcases hm with rfl | rfl | rfl <;> decide

/-- Explicit count `cModSixteenEven 6 = 3`. -/
theorem cModSixteenEven_six : cModSixteenEven 6 = 3 := by
  have heq : CModSixteenEvenSet 6 =
      { ⟨{4, 2}, by intro i hi; simp at hi; omega, by decide⟩,
        ⟨{3, 3}, by intro i hi; simp at hi; omega, by decide⟩,
        ⟨{2, 2, 2}, by intro i hi; simp at hi; omega, by decide⟩ } := by
    ext lam; simp only [Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff]
    exact mem_CModSixteenEvenSet_six_iff lam
  rw [cModSixteenEven_def, heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;>
  · simp only [Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff]; decide

/-- Joint verification at `α = 2, n = 6`: both `gEven 12 2 0` and `cModSixteenEven 6` equal `3`. -/
theorem gEven_twelve_two_zero_eq_cModSixteenEven_six :
    gEven 12 2 0 = cModSixteenEven 6 ∧ gEven 12 2 0 = 3 ∧ cModSixteenEven 6 = 3 :=
  ⟨gEven_twelve_two_zero.1.trans cModSixteenEven_six.symm, gEven_twelve_two_zero.1,
    cModSixteenEven_six⟩

/-! ### Odd-Order $(\alpha, \alpha/2 - 1)$-Symmetric Partitions -/

private lemma gOdd_exp_eq {α : ℕ} (hα : 0 < α) (heven : Even α) (j : ℕ) :
    α * (2 * j + 1) * j + (2 * j + 1) * (α / 2 - 1 + 1) =
      α / 2 + α * (2 * j * (j + 1)) := by
  obtain ⟨k, rfl⟩ := heven
  have h1 : (k + k) / 2 = k := by omega
  have h2 : k - 1 + 1 = k := by omega
  rw [h1, h2]; ring

/-- `X ^ (α / 2)`-factored formal generating series of `gOdd n α (α / 2 - 1)` for positive even
`α` over any commutative ring `R`. -/
theorem powerSeriesMk_gOdd_eq_X_pow_mul_expand_slaterModSixteenOddSeries (R : Type*) [CommRing R]
    {α : ℕ} (hα : 0 < α) (heven : Even α) :
    (PowerSeries.mk fun n ↦ (gOdd n α (α / 2 - 1) : R)) =
      (X : R⟦X⟧) ^ (α / 2) *
        PowerSeries.expand α hα.ne' (PowerSeries.slaterModSixteenOddSeries R) := by
  have hZ : (PowerSeries.mk fun n ↦ (gOdd n α (α / 2 - 1) : ℤ)) =
      (X : ℤ⟦X⟧) ^ (α / 2) *
        PowerSeries.expand α hα.ne' (PowerSeries.slaterModSixteenOddSeries ℤ) := by
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    have hg := hasSum_powerSeriesMk_gOdd ℤ (two_le_of_pos_even hα heven) (α / 2 - 1)
    have hs := (PowerSeries.hasSum_expand (PowerSeries.hasSum_slaterModSixteenOddSeries ℤ)
      α hα.ne').mul_left ((X : ℤ⟦X⟧) ^ (α / 2))
    have hterm : (fun j : ℕ ↦ (X : ℤ⟦X⟧) ^ (α / 2) *
        PowerSeries.expand α hα.ne' ((X : ℤ⟦X⟧) ^ (2 * j * (j + 1)) *
          PowerSeries.invOfUnit (∏ i ∈ Finset.range (2 * j + 1), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) 1)) =
        fun j : ℕ ↦ (X : ℤ⟦X⟧) ^ (α * (2 * j + 1) * j + (2 * j + 1) * (α / 2 - 1 + 1)) *
          PowerSeries.invOfUnit (QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ α) (X ^ α) (2 * j + 1)) 1 :=
      funext fun j ↦ by
        have hcc : PowerSeries.constantCoeff
            (∏ i ∈ Finset.range (2 * j + 1), (1 - (X : ℤ⟦X⟧) ^ (i + 1))) = 1 := by
          rw [map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp
        rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, ← mul_assoc, ← pow_add,
          gOdd_exp_eq hα heven j, expand_invOfUnit hα.ne' hcc, expand_prod_one_sub_X_pow hα.ne',
          QAnalogue.qPochhammer_self_eq_prod_range]
    rw [hterm] at hs
    exact hg.unique hs
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  ext n; have hn := PowerSeries.ext_iff.mp hmap n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_natCast, map_mul, map_pow,
    PowerSeries.map_X] at hn
  rw [PowerSeries.coeff_mk, hn, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [PowerSeries.coeff_map]
    by_cases hdvd : α ∣ n - α / 2
    · obtain ⟨k, hk⟩ := hdvd
      rw [hk, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
        ← PowerSeries.coeff_map, PowerSeries.map_slaterModSixteenOddSeries]
    · rw [PowerSeries.coeff_expand_of_not_dvd α hα.ne' _ hdvd,
        PowerSeries.coeff_expand_of_not_dvd α hα.ne' _ hdvd, map_zero]
  · rfl

/-- If `α` is positive and even and `m % α ≠ α / 2`, then `gOdd m α (α / 2 - 1) = 0`. -/
theorem gOdd_eq_zero_of_mod_ne {α m : ℕ} (hα : 0 < α) (heven : Even α) (hm : m % α ≠ α / 2) :
    gOdd m α (α / 2 - 1) = 0 := by
  have h := PowerSeries.ext_iff.mp
    (powerSeriesMk_gOdd_eq_X_pow_mul_expand_slaterModSixteenOddSeries ℤ hα heven) m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul'] at h
  split_ifs at h with hle
  · have hnd : ¬ α ∣ m - α / 2 := fun hdvd ↦ by
      obtain ⟨k, hk⟩ := hdvd
      have hm_eq : m = α * k + α / 2 := by omega
      have hlt : α / 2 < α := by have := two_le_of_pos_even hα heven; omega
      rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at hm
      exact hm rfl
    rw [PowerSeries.coeff_expand_of_not_dvd α hα.ne' _ hnd] at h
    exact Int.natCast_eq_zero.mp h
  · exact Int.natCast_eq_zero.mp h

/-- Shifted formal generating series of `gOdd (n + α / 2) α (α / 2 - 1)` for positive even `α`
over any commutative ring `R`. -/
theorem powerSeriesMk_gOdd_add_half_eq_expand_slaterModSixteenOddSeries (R : Type*) [CommRing R]
    {α : ℕ} (hα : 0 < α) (heven : Even α) :
    (PowerSeries.mk fun n ↦ (gOdd (n + α / 2) α (α / 2 - 1) : R)) =
      PowerSeries.expand α hα.ne' (PowerSeries.slaterModSixteenOddSeries R) := by
  have h := powerSeriesMk_gOdd_eq_X_pow_mul_expand_slaterModSixteenOddSeries R hα heven
  ext n; have hn := PowerSeries.ext_iff.mp h (n + α / 2)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.mpr (fun hc ↦ absurd (Nat.le_add_left (α / 2) n) hc),
    Nat.add_sub_cancel] at hn
  simpa using hn

/-- `PowerSeries.dissect` extraction at residue `α / 2` for `gOdd m α (α / 2 - 1)` when `α` is
positive and even. -/
theorem dissect_gOdd_eq_slaterModSixteenOddSeries (R : Type*) [CommRing R]
    {α : ℕ} (hα : 0 < α) (heven : Even α) :
    PowerSeries.dissect α (α / 2) (PowerSeries.mk fun m ↦ (gOdd m α (α / 2 - 1) : R)) =
      PowerSeries.slaterModSixteenOddSeries R := by
  have hlt : α / 2 < α := by have := two_le_of_pos_even hα heven; omega
  rw [powerSeriesMk_gOdd_eq_X_pow_mul_expand_slaterModSixteenOddSeries R hα heven,
    PowerSeries.dissect_X_pow_mul, PowerSeries.dissect_expand_zero hα.ne']

/-- Formal generating series of `gOdd (α * n + α / 2) α (α / 2 - 1)` over any commutative ring
`R`. -/
theorem powerSeriesMk_gOdd_mul_add_half_eq_slaterModSixteenOddSeries (R : Type*) [CommRing R]
    {α : ℕ} (hα : 0 < α) (heven : Even α) :
    (PowerSeries.mk fun n ↦ (gOdd (α * n + α / 2) α (α / 2 - 1) : R)) =
      PowerSeries.slaterModSixteenOddSeries R := by
  rw [← dissect_gOdd_eq_slaterModSixteenOddSeries R hα heven]
  ext n; simp [PowerSeries.coeff_dissect]

/-- Formal infinite-product identity for the generating series of
`gOdd (α * n + α / 2) α (α / 2 - 1)` in `R⟦X⟧`. -/
theorem powerSeriesMk_gOdd_mul_add_half_mul_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {α : ℕ} (hα : 0 < α) (heven : Even α) :
    (PowerSeries.mk fun n ↦ (gOdd (α * n + α / 2) α (α / 2 - 1) : R)) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 5))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * n + 3))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (16 * n + 14))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (8 * (n + 1)))) := by
  rw [powerSeriesMk_gOdd_mul_add_half_eq_slaterModSixteenOddSeries R hα heven,
    ← PowerSeries.tsum_slaterModSixteenOddSeries]
  simpa only [QAnalogue.qPochhammer_self_eq_prod_range] using slaterOdd_mul_tprod R

/-- For every positive even `α` and every `n`, `gOdd (α * n + α / 2) α (α / 2 - 1)` equals
`cModSixteenOdd n`, the number of partitions of `n` into parts not congruent to
`0, ±2, ±3, ±5, 8 (mod 16)`. -/
theorem gOdd_mul_add_half_eq_cModSixteenOdd {α : ℕ} (hα : 0 < α) (heven : Even α) (n : ℕ) :
    gOdd (α * n + α / 2) α (α / 2 - 1) = cModSixteenOdd n := by
  have hser : (PowerSeries.mk fun m ↦ (gOdd (α * m + α / 2) α (α / 2 - 1) : ℤ)) =
      PowerSeries.mk fun m ↦ (cModSixteenOdd m : ℤ) := by
    rw [powerSeriesMk_gOdd_mul_add_half_eq_slaterModSixteenOddSeries ℤ hα heven,
      powerSeriesMk_cModSixteenOdd_eq_slaterModSixteenOddSeries ℤ]
  exact Int.ofNat.inj (by simpa using PowerSeries.ext_iff.mp hser n)

/-- Analytic generating series of `gOdd m α (α / 2 - 1)` at `r` (`‖r‖ < 1`) expressed in terms
of `r ^ (α / 2)` and `r ^ α`. -/
theorem tsum_gOdd_spec_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α : ℕ} (hα : 0 < α) (heven : Even α) {r : 𝕜} (hr : ‖r‖ < 1) :
    (∑' m : ℕ, (gOdd m α (α / 2 - 1) : 𝕜) * r ^ m) =
      r ^ (α / 2) *
        ∑' j : ℕ, (r ^ α) ^ (2 * j * (j + 1)) / TauCeti.qPochhammer (r ^ α) (r ^ α) (2 * j + 1) ∧
      (∑' m : ℕ, (gOdd m α (α / 2 - 1) : 𝕜) * r ^ m) =
        r ^ (α / 2) * (TauCeti.qPochhammerInf ((r ^ α) ^ 8) ((r ^ α) ^ 8) *
            TauCeti.qPochhammerInf ((r ^ α) ^ 5) ((r ^ α) ^ 8) *
            TauCeti.qPochhammerInf ((r ^ α) ^ 3) ((r ^ α) ^ 8) *
            TauCeti.qPochhammerInf ((r ^ α) ^ 2) ((r ^ α) ^ 16) *
            TauCeti.qPochhammerInf ((r ^ α) ^ 14) ((r ^ α) ^ 16) /
          TauCeti.qPochhammerInf (r ^ α) (r ^ α)) := by
  have hq : ‖r ^ α‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr hα.ne'
  have ht := tsum_gOdd_analytic (two_le_of_pos_even hα heven) (α / 2 - 1) hr
  simp_rw [gOdd_exp_eq hα heven, pow_add, pow_mul r α, div_eq_mul_inv] at ht
  simp_rw [mul_assoc (r ^ (α / 2))] at ht
  have h1 : (∑' m : ℕ, (gOdd m α (α / 2 - 1) : 𝕜) * r ^ m) =
      r ^ (α / 2) * ∑' j : ℕ,
        (r ^ α) ^ (2 * j * (j + 1)) / TauCeti.qPochhammer (r ^ α) (r ^ α) (2 * j + 1) := by
    rw [ht, tsum_mul_left]; simp_rw [← div_eq_mul_inv]
  exact ⟨h1, h1.trans (congrArg (r ^ (α / 2) * ·) (tsum_slaterOdd_eq_qPochhammerInf_div hq))⟩

/-- Analytic generating series of `gOdd (n + α / 2) α (α / 2 - 1)` at `r` (`‖r‖ < 1`) expressed
in terms of `r ^ α`. -/
theorem tsum_gOdd_add_half_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α : ℕ} (hα : 0 < α) (heven : Even α) {r : 𝕜} (hr : ‖r‖ < 1) :
    (∑' n : ℕ, (gOdd (n + α / 2) α (α / 2 - 1) : 𝕜) * r ^ n) =
      ∑' j : ℕ, (r ^ α) ^ (2 * j * (j + 1)) / TauCeti.qPochhammer (r ^ α) (r ^ α) (2 * j + 1) ∧
      (∑' n : ℕ, (gOdd (n + α / 2) α (α / 2 - 1) : 𝕜) * r ^ n) =
        TauCeti.qPochhammerInf ((r ^ α) ^ 8) ((r ^ α) ^ 8) *
            TauCeti.qPochhammerInf ((r ^ α) ^ 5) ((r ^ α) ^ 8) *
            TauCeti.qPochhammerInf ((r ^ α) ^ 3) ((r ^ α) ^ 8) *
            TauCeti.qPochhammerInf ((r ^ α) ^ 2) ((r ^ α) ^ 16) *
            TauCeti.qPochhammerInf ((r ^ α) ^ 14) ((r ^ α) ^ 16) /
          TauCeti.qPochhammerInf (r ^ α) (r ^ α) := by
  have hq : ‖r ^ α‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr hα.ne'
  have hinj : Function.Injective (fun n : ℕ ↦ α * n) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hα h
  have hsupp : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ α * n) →
      (gOdd (m + α / 2) α (α / 2 - 1) : 𝕜) * r ^ m = 0 := fun m hm ↦ by
    have hnd : ¬ α ∣ m := fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩
    have hmod : (m + α / 2) % α ≠ α / 2 := fun heq ↦ hnd (by
      have hlt : α / 2 < α := by have := two_le_of_pos_even hα heven; omega
      have h1 : (m % α + α / 2) % α = α / 2 := by
        simpa [Nat.add_mod, Nat.mod_eq_of_lt hlt] using heq
      have hm_lt : m % α < α := Nat.mod_lt m hα
      have hmod_m : m % α = 0 := by
        rcases lt_or_ge (m % α + α / 2) α with hlt2 | hge2
        · rw [Nat.mod_eq_of_lt hlt2] at h1; omega
        · rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)] at h1; omega
      exact Nat.dvd_of_mod_eq_zero hmod_m)
    rw [gOdd_eq_zero_of_mod_ne hα heven hmod, Nat.cast_zero, zero_mul]
  have heq : (∑' n : ℕ, (gOdd (n + α / 2) α (α / 2 - 1) : 𝕜) * r ^ n) =
      ∑' n : ℕ, (gOdd (α * n + α / 2) α (α / 2 - 1) : 𝕜) * (r ^ α) ^ n := by
    rw [← hinj.tsum_eq (f := fun m : ℕ ↦ (gOdd (m + α / 2) α (α / 2 - 1) : 𝕜) * r ^ m)
      (Function.support_subset_iff'.mpr hsupp)]
    exact tsum_congr fun n ↦ by rw [← pow_mul]
  rw [heq]
  simp_rw [gOdd_mul_add_half_eq_cModSixteenOdd hα heven]
  exact ⟨(tsum_cModSixteenOdd_analytic hq).2.1, (tsum_cModSixteenOdd_analytic hq).2.2⟩

/-- Analytic generating series of `gOdd (α * n + α / 2) α (α / 2 - 1)` on `‖q‖ < 1`. -/
theorem tsum_gOdd_mul_add_half_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α : ℕ} (hα : 0 < α) (heven : Even α) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (gOdd (α * n + α / 2) α (α / 2 - 1) : 𝕜) * q ^ n) =
      ∑' j : ℕ, q ^ (2 * j * (j + 1)) / TauCeti.qPochhammer q q (2 * j + 1) ∧
      (∑' n : ℕ, (gOdd (α * n + α / 2) α (α / 2 - 1) : 𝕜) * q ^ n) =
        TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 8) *
            TauCeti.qPochhammerInf (q ^ 3) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 14) (q ^ 16) /
          TauCeti.qPochhammerInf q q := by
  simp_rw [gOdd_mul_add_half_eq_cModSixteenOdd hα heven]
  exact ⟨(tsum_cModSixteenOdd_analytic hq).2.1, (tsum_cModSixteenOdd_analytic hq).2.2⟩

/-! ### Joint Positive-Input Non-Vacuity Witnesses -/

private lemma cModSixteenEven_low_values :
    cModSixteenEven 1 = 0 ∧ cModSixteenEven 2 = 1 ∧ cModSixteenEven 3 = 1 ∧
      cModSixteenEven 4 = 2 := by
  have h := PowerSeries.slaterModSixteenEvenSeries_low_coeffs
  simp_rw [← powerSeriesMk_cModSixteenEven_eq_slaterModSixteenEvenSeries ℤ,
    PowerSeries.coeff_mk] at h
  exact ⟨by exact_mod_cast h.2.1, by exact_mod_cast h.2.2.1, by exact_mod_cast h.2.2.2.1,
    by exact_mod_cast h.2.2.2.2⟩

private lemma cModSixteenOdd_low_values :
    cModSixteenOdd 1 = 1 ∧ cModSixteenOdd 2 = 1 ∧ cModSixteenOdd 3 = 1 ∧
      cModSixteenOdd 4 = 2 := by
  have h := PowerSeries.slaterModSixteenOddSeries_low_coeffs
  simp_rw [← powerSeriesMk_cModSixteenOdd_eq_slaterModSixteenOddSeries ℤ,
    PowerSeries.coeff_mk] at h
  exact ⟨by exact_mod_cast h.2.1, by exact_mod_cast h.2.2.1, by exact_mod_cast h.2.2.2.1,
    by exact_mod_cast h.2.2.2.2⟩

private lemma fCounts_four_values : fCount 4 2 1 = 2 ∧ fEven 4 1 = 1 ∧ fOdd 4 1 = 1 := by
  have hF : FSet 4 2 1 =
      { ⟨{4}, by intro i hi; simp at hi; omega, by decide⟩,
        ⟨{3, 1}, by intro i hi; simp at hi; omega, by decide⟩ } := by
    ext lam; simp only [mem_FSet, Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff]
    refine ⟨fun h ↦ ?_, fun h m hm ↦ ?_⟩
    · have hmem : ∀ m ∈ lam.parts, m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := fun m hm ↦ by
        have hpos := lam.parts_pos hm; have hle := lam.le_of_mem_parts hm; omega
      have hcnt : ∀ m, lam.parts.count m ≤ 1 := fun m ↦ by
        by_cases hm : m ∈ lam.parts
        · obtain ⟨h1, h2⟩ := h m hm
          by_cases hd : 2 ∣ m
          · obtain ⟨j, hj1, hj2, hc⟩ := h1 hd; omega
          · have := h2 hd; omega
        · simp [Multiset.count_eq_zero.mpr hm]
      set c1 := lam.parts.count 1; set c2 := lam.parts.count 2
      set c3 := lam.parts.count 3; set c4 := lam.parts.count 4
      have hparts : lam.parts = Multiset.replicate c4 4 + Multiset.replicate c3 3 +
          Multiset.replicate c2 2 + Multiset.replicate c1 1 := by
        ext m; simp only [Multiset.count_add, Multiset.count_replicate]
        by_cases hm : m ∈ lam.parts
        · rcases hmem m hm with rfl | rfl | rfl | rfl <;> simp [c1, c2, c3, c4]
        · have h0 : lam.parts.count m = 0 := Multiset.count_eq_zero.mpr hm
          rw [h0]; split_ifs <;> (try omega) <;> subst_vars <;> simp [c1, c2, c3, c4, h0]
      have hsum := lam.parts_sum
      rw [hparts] at hsum
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
      have hle1 : c1 ≤ 1 := hcnt 1; have hle2 : c2 ≤ 1 := hcnt 2
      have hle3 : c3 ≤ 1 := hcnt 3; have hle4 : c4 ≤ 1 := hcnt 4
      have hcases : (c4 = 1 ∧ c3 = 0 ∧ c2 = 0 ∧ c1 = 0) ∨
          (c4 = 0 ∧ c3 = 1 ∧ c2 = 0 ∧ c1 = 1) := by
        interval_cases c4 <;> interval_cases c3 <;> omega
      rcases hcases with ⟨h4, h3, h2, h1'⟩ | ⟨h4, h3, h2, h1'⟩
      · left; rw [hparts, h4, h3, h2, h1']; decide
      · right; rw [hparts, h4, h3, h2, h1']; decide
    · rcases h with h | h <;> rw [h] at hm <;>
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm <;>
        rcases hm with rfl | rfl <;>
        exact ⟨fun _ ↦ ⟨1, le_rfl, le_rfl, by rw [h]; decide⟩, fun _ ↦ by rw [h]; decide⟩
  have h1 : numDistinctEvenParts
      (⟨{4}, by intro i hi; simp at hi; omega, by decide⟩ : (4 : ℕ).Partition) = 1 := by
    rw [numDistinctEvenParts_def]; decide
  have h2 : numDistinctEvenParts
      (⟨{3, 1}, by intro i hi; simp at hi; omega, by decide⟩ : (4 : ℕ).Partition) = 0 := by
    rw [numDistinctEvenParts_def]; decide
  have hf : fCount 4 2 1 = 2 := by
    rw [fCount_def, hF, Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton, Nat.Partition.ext_iff]; decide
  have he : FeSet 4 1 = {⟨{3, 1}, by intro i hi; simp at hi; omega, by decide⟩} := by
    ext lam; rw [mem_FeSet_iff, hF]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h, hev⟩ ↦ ?_, fun h ↦ ⟨.inr h, h ▸ by rw [h2]; exact Even.zero⟩⟩
    rcases h with rfl | rfl
    · rw [h1] at hev; exact absurd hev (by decide)
    · rfl
  have hf_e : fEven 4 1 = 1 := by rw [fEven_def, he, Finset.card_singleton]
  have hf_o : fOdd 4 1 = 1 := by have := fEven_add_fOdd 4 1; omega
  exact ⟨hf, hf_e, hf_o⟩

/-- Concrete positive-input non-vacuity checks across all partition counts `bCount`, `fCount`,
`fEven`, `fOdd`, `gCount`, `gEven`, `gOdd`, `cModSixteenEven`, and `cModSixteenOdd`. -/
theorem joint_partition_counts_nonvacuity :
    bCount 12 2 2 = 3 ∧ fCount 4 2 1 = 2 ∧ fEven 4 1 = 1 ∧ fOdd 4 1 = 1 ∧
      gCount 12 2 0 = 3 ∧ gEven 12 2 0 = 3 ∧ gOdd 9 2 0 = 2 ∧
      cModSixteenEven 6 = 3 ∧ cModSixteenOdd 4 = 2 := by
  have hb : bCount 12 2 2 = 3 := by
    rw [bCount_two_two_eq_selfConjugateCount, selfConjugateCount_def,
      ← muGammaSymmetrics_two_zero_eq_selfConjugateSet, ← gCount_def]
    exact gEven_twelve_two_zero.2.2
  have hg_odd9 : gOdd 9 2 0 = 2 := by
    have := gOdd_mul_add_half_eq_cModSixteenOdd (α := 2) (by decide) even_two 4
    simpa [cModSixteenOdd_low_values.2.2.2] using this
  exact ⟨hb, fCounts_four_values.1, fCounts_four_values.2.1, fCounts_four_values.2.2,
    gEven_twelve_two_zero.2.2, gEven_twelve_two_zero.1, hg_odd9, cModSixteenEven_six,
    cModSixteenOdd_low_values.2.2.2⟩

/-- Real non-vacuity witness at `q = 1 / 2` and `α = 4` for the even-order generating series. -/
theorem tsum_gEven_mul_analytic_half :
    (∑' n : ℕ, (gEven (4 * n) 4 1 : ℝ) * (1 / 2 : ℝ) ^ n) =
      TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 8) ((1 / 2) ^ 8) *
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 7) ((1 / 2) ^ 8) *
          TauCeti.qPochhammerInf (1 / 2 : ℝ) ((1 / 2) ^ 8) *
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 6) ((1 / 2) ^ 16) *
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 10) ((1 / 2) ^ 16) /
        TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) :=
  (tsum_gEven_mul_analytic (α := 4) (by decide) (by decide) (q := (1 / 2 : ℝ))
    (by norm_num)).2

/-- Real non-vacuity witness at `q = 1 / 2` and `α = 4` for the odd-order generating series. -/
theorem tsum_gOdd_mul_add_half_analytic_half :
    (∑' n : ℕ, (gOdd (4 * n + 2) 4 1 : ℝ) * (1 / 2 : ℝ) ^ n) =
      TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 8) ((1 / 2) ^ 8) *
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 5) ((1 / 2) ^ 8) *
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 3) ((1 / 2) ^ 8) *
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 2) ((1 / 2) ^ 16) *
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 14) ((1 / 2) ^ 16) /
        TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) :=
  (tsum_gOdd_mul_add_half_analytic (α := 4) (by decide) (by decide) (q := (1 / 2 : ℝ))
    (by norm_num)).2

end Papers.arxiv_2209_10274
