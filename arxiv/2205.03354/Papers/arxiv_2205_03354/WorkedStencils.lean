module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Mishra, David Salac, Matthew G.
   Knepley, "On the order of accuracy for finite difference approximations of partial
   differential equations using stencil composition", arXiv:2205.03354,
   https://arxiv.org/abs/2205.03354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03354.Algebra

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Stencil Derivations, Compositions, and Outer Products

This module formalizes the worked finite-difference stencil calculations, re-targeting
derivations, composition identities, and 2D outer-product tables from Mishra, Salac, and
Knepley (`arXiv:2205.03354`, Sections 2.1–2.3, Sections 3.1–3.2, and Appendix A).

## Main declarations

* `Papers.«arxiv-2205.03354».centeredDiff1_2_consistent`,
  `Papers.«arxiv-2205.03354».centeredDiff1_2_accuracy`,
  `Papers.«arxiv-2205.03354».centeredDiff2_2_consistent`,
  `Papers.«arxiv-2205.03354».centeredDiff2_2_accuracy`: consistency and accuracy of basic
  centered stencils (Section 2.1).
* `Papers.«arxiv-2205.03354».comp_centeredDiff1_2_weights`,
  `Papers.«arxiv-2205.03354».apply1D_comp_centeredDiff1_2`,
  `Papers.«arxiv-2205.03354».comp_centeredDiff1_2_accuracy`: self-composition of the
  second-order first-derivative stencil (`eq:FullComposition`, `eq:SmallComposition`).
* `Papers.«arxiv-2205.03354».comp_forwardDiff2_forwardDiff1_eq`,
  `Papers.«arxiv-2205.03354».appendixA_third_deriv_accuracy`: associativity/commutativity and
  third-derivative derivation for forward stencils (Section 2.2.1 & Appendix A).
* `Papers.«arxiv-2205.03354».retarget_centeredDiff2_2_example`,
  `Papers.«arxiv-2205.03354».comp_centeredDiff1_2_centeredDiff1_4_weights`,
  `Papers.«arxiv-2205.03354».comp_centeredDiff1_2_centeredDiff1_4_accuracy`: re-targeting and
  mixed-order composition examples (Section 2.2.2).
* `Papers.«arxiv-2205.03354».outerProduct_centeredDiff1_2_coeffs`,
  `Papers.«arxiv-2205.03354».outerProduct_centeredDiff1_4_2_coeffs`: 2D outer-product Taylor
  expansions (Section 2.3).
* `Papers.«arxiv-2205.03354».comp_centeredDiff1_2_centeredDiff2_2_accuracy`,
  `Papers.«arxiv-2205.03354».centeredDiff2_4_accuracy`,
  `Papers.«arxiv-2205.03354».section3_2_fourth_and_third_deriv_coeffs`:
  higher-order stencil compositions used in Sections 3.1 and 3.2.

## Source correspondence

`main.tex` (`arXiv:2205.03354`):
* Section 2.1 (`\label{sec:FDS}`, eqs. `\eqref{fa}`–`\eqref{eq:CenterSecondDerivative}`):
  `centeredDiff1_2_consistent`, `centeredDiff1_2_accuracy`, `centeredDiff2_2_consistent`,
  `centeredDiff2_2_accuracy`.
* Section 2.2 (`\label{sec:composition}`, eqs. `\eqref{eq:FullComposition}`–`\eqref{eq:Retarget}`,
  `\eqref{eq:4orderf'}`): `comp_centeredDiff1_2_weights`, `apply1D_comp_centeredDiff1_2`,
  `comp_centeredDiff1_2_accuracy`, `comp_forwardDiff2_forwardDiff1_eq`,
  `retarget_centeredDiff2_2_example`, `comp_centeredDiff1_2_centeredDiff1_4_weights`,
  `centeredDiff1_4_accuracy`, `comp_centeredDiff1_2_centeredDiff1_4_accuracy`.
* Section 2.3 (`\label{sec:2dcomp}`, lines 547–596): `outerProduct_centeredDiff1_2_coeffs`,
  `outerProduct_centeredDiff1_4_2_coeffs`.
* Section 3.1 (`\label{sec:1dex}`, eq. `\eqref{eq:Ex1Taylor}`):
  `comp_centeredDiff1_2_centeredDiff2_2_accuracy`.
* Section 3.2 (`\label{sec:2dex}`, eqs. (665)–(684)):
  `centeredDiff2_4_accuracy`, `section3_2_fourth_and_third_deriv_coeffs`.
* Appendix A (`\label{sec:appendix}`): `appendixA_third_deriv_accuracy`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2205_03354

/-! ### Private Helpers for Finite Support Sums and Monoid-Algebra Convolutions -/

private theorem coeff_rawTaylor1D_eq_sum {S : Stencil1D} {s : Finset ℤ}
    (hs : S.weights.support ⊆ s) (n : ℕ) :
    PowerSeries.coeff n (rawTaylor1D S) =
      ∑ u ∈ s, S.weights u * ((u : ℝ) ^ n / (n.factorial : ℝ)) := by
  rw [coeff_rawTaylor1D]
  refine Finset.sum_subset hs fun u _ hu ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hu, zero_mul]

private theorem apply1D_eq_sum {S : Stencil1D} {s : Finset ℤ}
    (hs : S.weights.support ⊆ s) (h : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    apply1D S h f x₀ =
      h ^ (-(S.derivOrder : ℤ)) * ∑ u ∈ s, S.weights u * f (x₀ + (u : ℝ) * h) := by
  rw [apply1D_def]
  congr 1
  refine Finset.sum_subset hs fun u _ hu ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hu, zero_mul]

private theorem coeff_ofCoeff_single_mul_single {G : Type*} [Add G] (a b : G) (r s : ℝ) :
    (AddMonoidAlgebra.ofCoeff (Finsupp.single a r) *
      AddMonoidAlgebra.ofCoeff (Finsupp.single b s)).coeff =
      Finsupp.single (a + b) (r * s) := by
  simp [AddMonoidAlgebra.ofCoeff_single, AddMonoidAlgebra.single_mul_single]

private theorem coeff_ofCoeff_add_left {G : Type*} [Add G] (f₁ f₂ g : G →₀ ℝ) :
    (AddMonoidAlgebra.ofCoeff (f₁ + f₂) * AddMonoidAlgebra.ofCoeff g).coeff =
      (AddMonoidAlgebra.ofCoeff f₁ * AddMonoidAlgebra.ofCoeff g).coeff +
        (AddMonoidAlgebra.ofCoeff f₂ * AddMonoidAlgebra.ofCoeff g).coeff := by
  simp [add_mul]

private theorem coeff_ofCoeff_add_right {G : Type*} [Add G] (f g₁ g₂ : G →₀ ℝ) :
    (AddMonoidAlgebra.ofCoeff f * AddMonoidAlgebra.ofCoeff (g₁ + g₂)).coeff =
      (AddMonoidAlgebra.ofCoeff f * AddMonoidAlgebra.ofCoeff g₁).coeff +
        (AddMonoidAlgebra.ofCoeff f * AddMonoidAlgebra.ofCoeff g₂).coeff := by
  simp [mul_add]

/-! ### 1. Worked Stencil Taylor Expansions & Compositions (Sections 2.1, 2.2, Appendix A) -/

private theorem support_centeredDiff1_2 :
    centeredDiff1_2.weights.support ⊆ ({1, -1} : Finset ℤ) := by
  intro u hu
  rw [centeredDiff1_2_weights_def] at hu
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : (1 : ℤ) = u
  · left; exact h1.symm
  · by_cases hm1 : (-1 : ℤ) = u
    · right; exact hm1.symm
    · simp [h1, hm1] at hu

/-- Second-order centered first-derivative stencil `centeredDiff1_2` is consistent with order `1`
(Section 2.1.1). -/
theorem centeredDiff1_2_consistent : IsConsistent1D centeredDiff1_2 := by
  rw [isConsistent1D_iff]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · simp only [centeredDiff1_2_derivOrder] at hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    rw [coeff_rawTaylor1D_eq_sum support_centeredDiff1_2, centeredDiff1_2_weights_def]
    simp [Finsupp.single_apply]
    norm_num
  · rw [coeff_rawTaylor1D_eq_sum support_centeredDiff1_2, centeredDiff1_2_weights_def]
    simp only [centeredDiff1_2_derivOrder]
    simp [Finsupp.single_apply]
    norm_num

/-- Second-order centered first-derivative stencil `centeredDiff1_2` has accuracy order `2` and
leading error coefficient `1 / 6` (Section 2.1.1). -/
theorem centeredDiff1_2_accuracy :
    HasAccuracyOrder1D (taylorSeries1D centeredDiff1_2) 2 ∧
      leadingErrorCoeff1D (taylorSeries1D centeredDiff1_2) 2 = 1 / 6 := by
  have h0 : PowerSeries.coeff 0 (taylorSeries1D centeredDiff1_2) = 1 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff1_2,
      centeredDiff1_2_weights_def]
    simp only [centeredDiff1_2_derivOrder]
    simp [Finsupp.single_apply]
    norm_num
  have h1 : PowerSeries.coeff 1 (taylorSeries1D centeredDiff1_2) = 0 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff1_2,
      centeredDiff1_2_weights_def]
    simp only [centeredDiff1_2_derivOrder]
    simp [Finsupp.single_apply]
    norm_num
  have h2 : PowerSeries.coeff 2 (taylorSeries1D centeredDiff1_2) = 1 / 6 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff1_2,
      centeredDiff1_2_weights_def]
    simp only [centeredDiff1_2_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hasAccuracyOrder1D_iff]
    refine ⟨by omega, h0, fun k hk1 hk2 ↦ ?_, by rw [h2]; norm_num⟩
    have hk : k = 1 := by omega
    subst hk; exact h1
  · simp [h2]

private theorem support_centeredDiff2_2 :
    centeredDiff2_2.weights.support ⊆ ({1, 0, -1} : Finset ℤ) := by
  intro u hu
  rw [centeredDiff2_2_weights_def] at hu
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : (1 : ℤ) = u
  · left; exact h1.symm
  · by_cases h0 : (0 : ℤ) = u
    · right; left; exact h0.symm
    · by_cases hm1 : (-1 : ℤ) = u
      · right; right; exact hm1.symm
      · simp [h1, h0, hm1] at hu

/-- Second-order centered second-derivative stencil `centeredDiff2_2` is consistent with order `2`
(Section 2.1.2). -/
theorem centeredDiff2_2_consistent : IsConsistent1D centeredDiff2_2 := by
  rw [isConsistent1D_iff]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · simp only [centeredDiff2_2_derivOrder] at hk
    interval_cases k
    · rw [coeff_rawTaylor1D_eq_sum support_centeredDiff2_2, centeredDiff2_2_weights_def]
      simp [Finsupp.single_apply]
      norm_num
    · rw [coeff_rawTaylor1D_eq_sum support_centeredDiff2_2, centeredDiff2_2_weights_def]
      simp [Finsupp.single_apply]
  · rw [coeff_rawTaylor1D_eq_sum support_centeredDiff2_2, centeredDiff2_2_weights_def]
    simp only [centeredDiff2_2_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num

/-- Second-order centered second-derivative stencil `centeredDiff2_2` has accuracy order `2` and
leading error coefficient `1 / 12` (Section 2.1.2). -/
theorem centeredDiff2_2_accuracy :
    HasAccuracyOrder1D (taylorSeries1D centeredDiff2_2) 2 ∧
      leadingErrorCoeff1D (taylorSeries1D centeredDiff2_2) 2 = 1 / 12 := by
  have h0 : PowerSeries.coeff 0 (taylorSeries1D centeredDiff2_2) = 1 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff2_2,
      centeredDiff2_2_weights_def]
    simp only [centeredDiff2_2_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have h1 : PowerSeries.coeff 1 (taylorSeries1D centeredDiff2_2) = 0 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff2_2,
      centeredDiff2_2_weights_def]
    simp only [centeredDiff2_2_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have h2 : PowerSeries.coeff 2 (taylorSeries1D centeredDiff2_2) = 1 / 12 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff2_2,
      centeredDiff2_2_weights_def]
    simp only [centeredDiff2_2_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hasAccuracyOrder1D_iff]
    refine ⟨by omega, h0, fun k hk1 hk2 ↦ ?_, by rw [h2]; norm_num⟩
    have hk : k = 1 := by omega
    subst hk; exact h1
  · simp [h2]

/-- Explicit lattice weights `(1/4, -1/2, 1/4)` at offsets `(2, 0, -2)` obtained by composing
`centeredDiff1_2` with itself (Section 2.2). -/
theorem comp_centeredDiff1_2_weights :
    (comp1D centeredDiff1_2 centeredDiff1_2).weights =
      Finsupp.single 2 (1 / 4) + Finsupp.single 0 (-1 / 2) + Finsupp.single (-2) (1 / 4) := by
  ext u
  rw [comp1D_weights_def, centeredDiff1_2_weights_def]
  simp only [coeff_ofCoeff_add_left, coeff_ofCoeff_add_right, coeff_ofCoeff_single_mul_single]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> norm_num at * <;> omega

/-- Grid evaluation of `comp1D centeredDiff1_2 centeredDiff1_2` yields
`(f(x₀ + 2h) - 2 f(x₀) + f(x₀ - 2h)) / (4h²)` (Section 2.2). -/
theorem apply1D_comp_centeredDiff1_2 {h : ℝ} (hh : h ≠ 0) (f : ℝ → ℝ) (x₀ : ℝ) :
    apply1D (comp1D centeredDiff1_2 centeredDiff1_2) h f x₀ =
      (f (x₀ + 2 * h) - 2 * f x₀ + f (x₀ - 2 * h)) / (4 * h ^ 2) := by
  have hsupp :
      (comp1D centeredDiff1_2 centeredDiff1_2).weights.support ⊆ ({2, 0, -2} : Finset ℤ) := by
    rw [comp_centeredDiff1_2_weights]
    intro u hu
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h2 : (2 : ℤ) = u
    · left; exact h2.symm
    · by_cases h0 : (0 : ℤ) = u
      · right; left; exact h0.symm
      · by_cases hm2 : (-2 : ℤ) = u
        · right; right; exact hm2.symm
        · simp [h2, h0, hm2] at hu
  rw [apply1D_eq_sum hsupp, comp_centeredDiff1_2_weights]
  simp only [comp1D_derivOrder, centeredDiff1_2_derivOrder]
  simp [Finsupp.single_apply, sub_eq_add_neg, zpow_neg]
  field_simp [hh]
  ring

/-- Composing `centeredDiff1_2` with itself produces a consistent second-derivative stencil of
accuracy order `2` with leading error coefficient `1 / 3` (Section 2.2). -/
theorem comp_centeredDiff1_2_accuracy :
    IsConsistent1D (comp1D centeredDiff1_2 centeredDiff1_2) ∧
      HasAccuracyOrder1D (taylorSeries1D (comp1D centeredDiff1_2 centeredDiff1_2)) 2 ∧
      leadingErrorCoeff1D (taylorSeries1D (comp1D centeredDiff1_2 centeredDiff1_2)) 2 = 1 / 3 := by
  refine ⟨centeredDiff1_2_consistent.comp centeredDiff1_2_consistent, ?_, ?_⟩
  · refine hasAccuracyOrder1D_comp centeredDiff1_2_consistent centeredDiff1_2_consistent
      centeredDiff1_2_accuracy.1 centeredDiff1_2_accuracy.1 (Or.inr ?_)
    rw [centeredDiff1_2_accuracy.2]
    norm_num
  · rw [taylorSeries1D_comp centeredDiff1_2_consistent centeredDiff1_2_consistent]
    refine (leadingErrorCoeff1D_mul centeredDiff1_2_accuracy.1
      centeredDiff1_2_accuracy.1).trans ?_
    simp only [lt_self_iff_false, ↓reduceIte, centeredDiff1_2_accuracy.2]
    norm_num

/-- Associativity/commutativity demonstration for forward first- and second-derivative stencils:
`comp1D forwardDiff2_1 forwardDiff1 = comp1D forwardDiff1 forwardDiff2_1`, with weights
`(-1, 3, -3, 1)` at offsets `(0, 1, 2, 3)` (Section 2.2.1). -/
theorem comp_forwardDiff2_forwardDiff1_eq :
    comp1D forwardDiff2_1 forwardDiff1 = comp1D forwardDiff1 forwardDiff2_1 ∧
      (comp1D forwardDiff2_1 forwardDiff1).weights =
        Finsupp.single 0 (-1) + Finsupp.single 1 3 +
          Finsupp.single 2 (-3) + Finsupp.single 3 1 := by
  have hw1 : (comp1D forwardDiff2_1 forwardDiff1).weights =
      Finsupp.single 0 (-1) + Finsupp.single 1 3 +
        Finsupp.single 2 (-3) + Finsupp.single 3 1 := by
    rw [comp1D_weights_def, forwardDiff2_1_weights_def, forwardDiff1_weights_def]
    simp only [coeff_ofCoeff_add_left, coeff_ofCoeff_add_right, coeff_ofCoeff_single_mul_single]
    ext u
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases h0 : u = 0
    · subst h0; norm_num
    · by_cases h1 : u = 1
      · subst h1; norm_num
      · by_cases h2 : u = 2
        · subst h2; norm_num
        · by_cases h3 : u = 3
          · subst h3; norm_num
          · simp [Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  refine ⟨comp1D_comm forwardDiff2_1 forwardDiff1, hw1⟩

/-- First-order accurate forward third-derivative stencil `comp1D forwardDiff2_1 forwardDiff1`
has accuracy order `1` and shifted Taylor coefficients `t_0 = 1`, `t_1 = 3 / 2`, `t_2 = 5 / 4`
(Appendix A). -/
theorem appendixA_third_deriv_accuracy :
    IsConsistent1D (comp1D forwardDiff2_1 forwardDiff1) ∧
      HasAccuracyOrder1D (taylorSeries1D (comp1D forwardDiff2_1 forwardDiff1)) 1 ∧
      PowerSeries.coeff 0 (taylorSeries1D (comp1D forwardDiff2_1 forwardDiff1)) = 1 ∧
      PowerSeries.coeff 1 (taylorSeries1D (comp1D forwardDiff2_1 forwardDiff1)) = 3 / 2 ∧
      PowerSeries.coeff 2 (taylorSeries1D (comp1D forwardDiff2_1 forwardDiff1)) = 5 / 4 := by
  have hw := comp_forwardDiff2_forwardDiff1_eq.2
  have hsupp :
      (comp1D forwardDiff2_1 forwardDiff1).weights.support ⊆ ({0, 1, 2, 3} : Finset ℤ) := by
    rw [hw]
    intro u hu
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : (0 : ℤ) = u
    · left; exact h0.symm
    · by_cases h1 : (1 : ℤ) = u
      · right; left; exact h1.symm
      · by_cases h2 : (2 : ℤ) = u
        · right; right; left; exact h2.symm
        · by_cases h3 : (3 : ℤ) = u
          · right; right; right; exact h3.symm
          · simp [h0, h1, h2, h3] at hu
  have hc0 : PowerSeries.coeff 0 (rawTaylor1D (comp1D forwardDiff2_1 forwardDiff1)) = 0 := by
    rw [coeff_rawTaylor1D_eq_sum hsupp, hw]
    simp [Finsupp.single_apply]
  have hc1 : PowerSeries.coeff 1 (rawTaylor1D (comp1D forwardDiff2_1 forwardDiff1)) = 0 := by
    rw [coeff_rawTaylor1D_eq_sum hsupp, hw]
    simp [Finsupp.single_apply]
    norm_num
  have hc2 : PowerSeries.coeff 2 (rawTaylor1D (comp1D forwardDiff2_1 forwardDiff1)) = 0 := by
    rw [coeff_rawTaylor1D_eq_sum hsupp, hw]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have ht0 : PowerSeries.coeff 0 (taylorSeries1D (comp1D forwardDiff2_1 forwardDiff1)) = 1 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum hsupp, hw]
    simp only [comp1D_derivOrder, forwardDiff2_1_derivOrder, forwardDiff1_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have ht1 : PowerSeries.coeff 1 (taylorSeries1D (comp1D forwardDiff2_1 forwardDiff1)) = 3 / 2 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum hsupp, hw]
    simp only [comp1D_derivOrder, forwardDiff2_1_derivOrder, forwardDiff1_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have ht2 : PowerSeries.coeff 2 (taylorSeries1D (comp1D forwardDiff2_1 forwardDiff1)) = 5 / 4 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum hsupp, hw]
    simp only [comp1D_derivOrder, forwardDiff2_1_derivOrder, forwardDiff1_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  refine ⟨?_, ?_, ht0, ht1, ht2⟩
  · rw [isConsistent1D_iff]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · simp only [comp1D_derivOrder, forwardDiff2_1_derivOrder, forwardDiff1_derivOrder] at hk
      interval_cases k <;> assumption
    · simpa [coeff_taylorSeries1D] using ht0
  · rw [hasAccuracyOrder1D_iff]
    refine ⟨by omega, ht0, fun k hk1 hk2 ↦ by omega, by rw [ht1]; norm_num⟩

/-- Re-targeting `centeredDiff2_2` from `y₀ = x₀ + h` to `x₀` produces the shifted Taylor series
`{1, 1, 7/12, 1/4, ...}` (Section 2.2.2). -/
theorem retarget_centeredDiff2_2_example :
    PowerSeries.coeff 0 (taylorSeries1D (retarget1D centeredDiff2_2 1)) = 1 ∧
      PowerSeries.coeff 1 (taylorSeries1D (retarget1D centeredDiff2_2 1)) = 1 ∧
      PowerSeries.coeff 2 (taylorSeries1D (retarget1D centeredDiff2_2 1)) = 7 / 12 ∧
      PowerSeries.coeff 3 (taylorSeries1D (retarget1D centeredDiff2_2 1)) = 1 / 4 := by
  have hw : (retarget1D centeredDiff2_2 1).weights =
      Finsupp.single 2 1 + Finsupp.single 1 (-2) + Finsupp.single 0 1 := by
    ext u
    rw [retarget1D_weights, centeredDiff2_2_weights_def]
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num at * <;> omega
  have hsupp : (retarget1D centeredDiff2_2 1).weights.support ⊆ ({2, 1, 0} : Finset ℤ) := by
    rw [hw]
    intro u hu
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h2 : (2 : ℤ) = u
    · left; exact h2.symm
    · by_cases h1 : (1 : ℤ) = u
      · right; left; exact h1.symm
      · by_cases h0 : (0 : ℤ) = u
        · right; right; exact h0.symm
        · simp [h2, h1, h0] at hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum hsupp, hw]
    simp only [retarget1D_derivOrder, centeredDiff2_2_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  · rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum hsupp, hw]
    simp only [retarget1D_derivOrder, centeredDiff2_2_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  · rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum hsupp, hw]
    simp only [retarget1D_derivOrder, centeredDiff2_2_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  · rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum hsupp, hw]
    simp only [retarget1D_derivOrder, centeredDiff2_2_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num

/-- Explicit 7-point weights `(-1, 8, 1, -16, 1, 8, -1) / 24` obtained by composing the
second-order outer stencil `centeredDiff1_2` with the fourth-order inner stencil `centeredDiff1_4`
(Section 2.2.2). -/
theorem comp_centeredDiff1_2_centeredDiff1_4_weights :
    (comp1D centeredDiff1_2 centeredDiff1_4).weights =
      Finsupp.single (-3) (-1 / 24) + Finsupp.single (-2) (8 / 24) +
        Finsupp.single (-1) (1 / 24) + Finsupp.single 0 (-16 / 24) +
        Finsupp.single 1 (1 / 24) + Finsupp.single 2 (8 / 24) +
        Finsupp.single 3 (-1 / 24) := by
  rw [comp1D_weights_def, centeredDiff1_2_weights_def, centeredDiff1_4_weights_def]
  simp only [coeff_ofCoeff_add_left, coeff_ofCoeff_add_right, coeff_ofCoeff_single_mul_single]
  ext u
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases hm3 : u = -3
  · subst hm3; norm_num
  · by_cases hm2 : u = -2
    · subst hm2; norm_num
    · by_cases hm1 : u = -1
      · subst hm1; norm_num
      · by_cases h0 : u = 0
        · subst h0; norm_num
        · by_cases h1 : u = 1
          · subst h1; norm_num
          · by_cases h2 : u = 2
            · subst h2; norm_num
            · by_cases h3 : u = 3
              · subst h3; norm_num
              · simp [Ne.symm hm3, Ne.symm hm2, Ne.symm hm1, Ne.symm h0, Ne.symm h1, Ne.symm h2,
                  Ne.symm h3]

private theorem support_centeredDiff1_4 :
    centeredDiff1_4.weights.support ⊆ ({2, 1, -1, -2} : Finset ℤ) := by
  intro u hu
  rw [centeredDiff1_4_weights_def] at hu
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h2 : (2 : ℤ) = u
  · left; exact h2.symm
  · by_cases h1 : (1 : ℤ) = u
    · right; left; exact h1.symm
    · by_cases hm1 : (-1 : ℤ) = u
      · right; right; left; exact hm1.symm
      · by_cases hm2 : (-2 : ℤ) = u
        · right; right; right; exact hm2.symm
        · simp [h2, h1, hm1, hm2] at hu

/-- Fourth-order centered first-derivative stencil `centeredDiff1_4` is consistent and has
accuracy order `4` with leading error coefficient `-1 / 30` (eq. `\eqref{eq:4orderf'}`). -/
theorem centeredDiff1_4_accuracy :
    IsConsistent1D centeredDiff1_4 ∧
      HasAccuracyOrder1D (taylorSeries1D centeredDiff1_4) 4 ∧
      leadingErrorCoeff1D (taylorSeries1D centeredDiff1_4) 4 = -1 / 30 := by
  have hc0 : PowerSeries.coeff 0 (rawTaylor1D centeredDiff1_4) = 0 := by
    rw [coeff_rawTaylor1D_eq_sum support_centeredDiff1_4, centeredDiff1_4_weights_def]
    simp [Finsupp.single_apply]
    norm_num
  have ht0 : PowerSeries.coeff 0 (taylorSeries1D centeredDiff1_4) = 1 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff1_4,
      centeredDiff1_4_weights_def]
    simp only [centeredDiff1_4_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have ht1 : PowerSeries.coeff 1 (taylorSeries1D centeredDiff1_4) = 0 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff1_4,
      centeredDiff1_4_weights_def]
    simp only [centeredDiff1_4_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have ht2 : PowerSeries.coeff 2 (taylorSeries1D centeredDiff1_4) = 0 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff1_4,
      centeredDiff1_4_weights_def]
    simp only [centeredDiff1_4_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have ht3 : PowerSeries.coeff 3 (taylorSeries1D centeredDiff1_4) = 0 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff1_4,
      centeredDiff1_4_weights_def]
    simp only [centeredDiff1_4_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have ht4 : PowerSeries.coeff 4 (taylorSeries1D centeredDiff1_4) = -1 / 30 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff1_4,
      centeredDiff1_4_weights_def]
    simp only [centeredDiff1_4_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [isConsistent1D_iff]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · simp only [centeredDiff1_4_derivOrder] at hk
      interval_cases k; exact hc0
    · simpa [coeff_taylorSeries1D] using ht0
  · rw [hasAccuracyOrder1D_iff]
    refine ⟨by omega, ht0, fun k hk1 hk4 ↦ ?_, by rw [ht4]; norm_num⟩
    interval_cases k <;> assumption
  · simp [ht4]

/-- Composing `centeredDiff1_2` (order `2`) with `centeredDiff1_4` (order `4`) yields a consistent
second-derivative stencil of accuracy order `2 = min(2, 4)` and leading error coefficient `1 / 6`
(Section 2.2.2). -/
theorem comp_centeredDiff1_2_centeredDiff1_4_accuracy :
    IsConsistent1D (comp1D centeredDiff1_2 centeredDiff1_4) ∧
      HasAccuracyOrder1D (taylorSeries1D (comp1D centeredDiff1_2 centeredDiff1_4)) 2 ∧
      leadingErrorCoeff1D (taylorSeries1D (comp1D centeredDiff1_2 centeredDiff1_4)) 2 = 1 / 6 := by
  refine ⟨centeredDiff1_2_consistent.comp centeredDiff1_4_accuracy.1, ?_, ?_⟩
  · exact hasAccuracyOrder1D_comp centeredDiff1_4_accuracy.1 centeredDiff1_2_consistent
      centeredDiff1_4_accuracy.2.1 centeredDiff1_2_accuracy.1 (Or.inl (by omega))
  · rw [taylorSeries1D_comp centeredDiff1_2_consistent centeredDiff1_4_accuracy.1]
    have hmul := leadingErrorCoeff1D_mul centeredDiff1_4_accuracy.2.1 centeredDiff1_2_accuracy.1
    rw [show min 4 2 = 2 from rfl, ite_eq_right (by omega : ¬(4 < 2)),
      ite_eq_left (by omega : 2 < 4)] at hmul
    exact hmul.trans centeredDiff1_2_accuracy.2

/-! ### 2. Higher-Dimensional Outer Product & Section 3.1–3.2 Stencil Compositions -/

private theorem equivFunOnFinite_symm_apply_2 (f : Fin 2 → ℕ) (i : Fin 2) :
    (Finsupp.equivFunOnFinite.symm f) i = f i :=
  congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply f) i

/-- Outer-product Taylor entries `(0, 0) ↦ 1`, `(2, 0) ↦ 1/6`, `(0, 2) ↦ 1/6`, `(2, 2) ↦ 1/36` for
the mixed derivative `f^{(1,1)}` formed from two `centeredDiff1_2` stencils (Section 2.3). -/
theorem outerProduct_centeredDiff1_2_coeffs :
    let T := taylorSeriesND (outerProduct centeredDiff1_2 centeredDiff1_2)
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![0, 0]) T = 1 ∧
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![2, 0]) T = 1 / 6 ∧
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![0, 2]) T = 1 / 6 ∧
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![2, 2]) T = 1 / 36 := by
  dsimp only
  have h0 : PowerSeries.coeff 0 (taylorSeries1D centeredDiff1_2) = 1 :=
    (hasAccuracyOrder1D_iff _ _).mp centeredDiff1_2_accuracy.1 |>.2.1
  have h2 : PowerSeries.coeff 2 (taylorSeries1D centeredDiff1_2) = 1 / 6 :=
    centeredDiff1_2_accuracy.2
  simp only [coeff_taylorSeriesND_outerProduct, equivFunOnFinite_symm_apply_2,
    Matrix.cons_val_zero, Matrix.cons_val_one, h0, h2]
  norm_num

private theorem centeredDiff1_2_coeff4 :
    PowerSeries.coeff 4 (taylorSeries1D centeredDiff1_2) = 1 / 120 := by
  rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff1_2,
    centeredDiff1_2_weights_def]
  simp only [centeredDiff1_2_derivOrder]
  simp [Finsupp.single_apply, Nat.factorial]
  norm_num

/-- Outer-product Taylor entries for `outerProduct centeredDiff1_4 centeredDiff1_2` combining a
fourth-order `x`-stencil with a second-order `y`-stencil (Section 2.3). -/
theorem outerProduct_centeredDiff1_4_2_coeffs :
    let T := taylorSeriesND (outerProduct centeredDiff1_4 centeredDiff1_2)
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![0, 0]) T = 1 ∧
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![0, 2]) T = 1 / 6 ∧
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![0, 4]) T = 1 / 120 ∧
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![4, 0]) T = -1 / 30 ∧
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![4, 2]) T = -1 / 180 ∧
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![4, 4]) T = -1 / 3600 := by
  dsimp only
  have hx0 : PowerSeries.coeff 0 (taylorSeries1D centeredDiff1_4) = 1 :=
    (hasAccuracyOrder1D_iff _ _).mp centeredDiff1_4_accuracy.2.1 |>.2.1
  have hx4 : PowerSeries.coeff 4 (taylorSeries1D centeredDiff1_4) = -1 / 30 :=
    centeredDiff1_4_accuracy.2.2
  have hy0 : PowerSeries.coeff 0 (taylorSeries1D centeredDiff1_2) = 1 :=
    (hasAccuracyOrder1D_iff _ _).mp centeredDiff1_2_accuracy.1 |>.2.1
  have hy2 : PowerSeries.coeff 2 (taylorSeries1D centeredDiff1_2) = 1 / 6 :=
    centeredDiff1_2_accuracy.2
  have hy4 := centeredDiff1_2_coeff4
  simp only [coeff_taylorSeriesND_outerProduct, equivFunOnFinite_symm_apply_2,
    Matrix.cons_val_zero, Matrix.cons_val_one, hx0, hx4, hy0, hy2, hy4]
  norm_num

private theorem centeredDiff2_2_coeff4 :
    PowerSeries.coeff 4 (taylorSeries1D centeredDiff2_2) = 1 / 360 := by
  rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff2_2,
    centeredDiff2_2_weights_def]
  simp only [centeredDiff2_2_derivOrder]
  simp [Finsupp.single_apply, Nat.factorial]
  norm_num

/-- Section 3.1 (`eq:Ex1Taylor`): composing `centeredDiff1_2` and `centeredDiff2_2` yields a
consistent third-derivative stencil of accuracy order `2` with Taylor series
`{1, 0, 1/4, 0, 1/40, ...}`. -/
theorem comp_centeredDiff1_2_centeredDiff2_2_accuracy :
    let C := comp1D centeredDiff1_2 centeredDiff2_2
    IsConsistent1D C ∧
      HasAccuracyOrder1D (taylorSeries1D C) 2 ∧
      leadingErrorCoeff1D (taylorSeries1D C) 2 = 1 / 4 ∧
      PowerSeries.coeff 4 (taylorSeries1D C) = 1 / 40 := by
  dsimp only
  have hcons : IsConsistent1D (comp1D centeredDiff1_2 centeredDiff2_2) :=
    centeredDiff1_2_consistent.comp centeredDiff2_2_consistent
  have hacc : HasAccuracyOrder1D (taylorSeries1D (comp1D centeredDiff1_2 centeredDiff2_2)) 2 := by
    refine hasAccuracyOrder1D_comp centeredDiff2_2_consistent centeredDiff1_2_consistent
      centeredDiff2_2_accuracy.1 centeredDiff1_2_accuracy.1 (Or.inr ?_)
    rw [centeredDiff2_2_accuracy.2, centeredDiff1_2_accuracy.2]
    norm_num
  have hlead : leadingErrorCoeff1D (taylorSeries1D (comp1D centeredDiff1_2 centeredDiff2_2)) 2 =
      1 / 4 := by
    rw [taylorSeries1D_comp centeredDiff1_2_consistent centeredDiff2_2_consistent]
    refine (leadingErrorCoeff1D_mul centeredDiff2_2_accuracy.1
      centeredDiff1_2_accuracy.1).trans ?_
    simp only [lt_self_iff_false, ↓reduceIte, centeredDiff2_2_accuracy.2,
      centeredDiff1_2_accuracy.2]
    norm_num
  have hc4 : PowerSeries.coeff 4 (taylorSeries1D (comp1D centeredDiff1_2 centeredDiff2_2)) =
      1 / 40 := by
    rw [taylorSeries1D_comp centeredDiff1_2_consistent centeredDiff2_2_consistent,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h1_0 : PowerSeries.coeff 0 (taylorSeries1D centeredDiff1_2) = 1 :=
      (hasAccuracyOrder1D_iff _ _).mp centeredDiff1_2_accuracy.1 |>.2.1
    have h1_1 : PowerSeries.coeff 1 (taylorSeries1D centeredDiff1_2) = 0 :=
      (hasAccuracyOrder1D_iff _ _).mp centeredDiff1_2_accuracy.1 |>.2.2.1 1 (by omega)
        (by omega)
    have h1_2 : PowerSeries.coeff 2 (taylorSeries1D centeredDiff1_2) = 1 / 6 :=
      centeredDiff1_2_accuracy.2
    have h1_3 : PowerSeries.coeff 3 (taylorSeries1D centeredDiff1_2) = 0 := by
      rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff1_2,
        centeredDiff1_2_weights_def]
      simp only [centeredDiff1_2_derivOrder]
      simp [Finsupp.single_apply, Nat.factorial]
      norm_num
    have h2_0 : PowerSeries.coeff 0 (taylorSeries1D centeredDiff2_2) = 1 :=
      (hasAccuracyOrder1D_iff _ _).mp centeredDiff2_2_accuracy.1 |>.2.1
    have h2_1 : PowerSeries.coeff 1 (taylorSeries1D centeredDiff2_2) = 0 :=
      (hasAccuracyOrder1D_iff _ _).mp centeredDiff2_2_accuracy.1 |>.2.2.1 1 (by omega)
        (by omega)
    have h2_2 : PowerSeries.coeff 2 (taylorSeries1D centeredDiff2_2) = 1 / 12 :=
      centeredDiff2_2_accuracy.2
    have h2_3 : PowerSeries.coeff 3 (taylorSeries1D centeredDiff2_2) = 0 := by
      rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff2_2,
        centeredDiff2_2_weights_def]
      simp only [centeredDiff2_2_derivOrder]
      simp [Finsupp.single_apply, Nat.factorial]
      norm_num
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.reduceSub, h1_0, h1_1, h1_2, h1_3, centeredDiff1_2_coeff4, h2_0, h2_1, h2_2, h2_3,
      centeredDiff2_2_coeff4]
    norm_num
  exact ⟨hcons, hacc, hlead, hc4⟩

private theorem support_centeredDiff2_4 :
    centeredDiff2_4.weights.support ⊆ ({2, 1, 0, -1, -2} : Finset ℤ) := by
  intro u hu
  rw [centeredDiff2_4_weights_def] at hu
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h2 : (2 : ℤ) = u
  · left; exact h2.symm
  · by_cases h1 : (1 : ℤ) = u
    · right; left; exact h1.symm
    · by_cases h0 : (0 : ℤ) = u
      · right; right; left; exact h0.symm
      · by_cases hm1 : (-1 : ℤ) = u
        · right; right; right; left; exact hm1.symm
        · by_cases hm2 : (-2 : ℤ) = u
          · right; right; right; right; exact hm2.symm
          · simp [h2, h1, h0, hm1, hm2] at hu

/-- Fourth-order centered second-derivative stencil `centeredDiff2_4` is consistent and has
accuracy order `4` with leading error coefficient `-1 / 90` (Section 3.2). -/
theorem centeredDiff2_4_accuracy :
    IsConsistent1D centeredDiff2_4 ∧
      HasAccuracyOrder1D (taylorSeries1D centeredDiff2_4) 4 ∧
      leadingErrorCoeff1D (taylorSeries1D centeredDiff2_4) 4 = -1 / 90 := by
  have hc0 : PowerSeries.coeff 0 (rawTaylor1D centeredDiff2_4) = 0 := by
    rw [coeff_rawTaylor1D_eq_sum support_centeredDiff2_4, centeredDiff2_4_weights_def]
    simp [Finsupp.single_apply]
    norm_num
  have hc1 : PowerSeries.coeff 1 (rawTaylor1D centeredDiff2_4) = 0 := by
    rw [coeff_rawTaylor1D_eq_sum support_centeredDiff2_4, centeredDiff2_4_weights_def]
    simp [Finsupp.single_apply]
  have ht0 : PowerSeries.coeff 0 (taylorSeries1D centeredDiff2_4) = 1 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff2_4,
      centeredDiff2_4_weights_def]
    simp only [centeredDiff2_4_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have ht1 : PowerSeries.coeff 1 (taylorSeries1D centeredDiff2_4) = 0 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff2_4,
      centeredDiff2_4_weights_def]
    simp only [centeredDiff2_4_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have ht2 : PowerSeries.coeff 2 (taylorSeries1D centeredDiff2_4) = 0 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff2_4,
      centeredDiff2_4_weights_def]
    simp only [centeredDiff2_4_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have ht3 : PowerSeries.coeff 3 (taylorSeries1D centeredDiff2_4) = 0 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff2_4,
      centeredDiff2_4_weights_def]
    simp only [centeredDiff2_4_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  have ht4 : PowerSeries.coeff 4 (taylorSeries1D centeredDiff2_4) = -1 / 90 := by
    rw [coeff_taylorSeries1D, coeff_rawTaylor1D_eq_sum support_centeredDiff2_4,
      centeredDiff2_4_weights_def]
    simp only [centeredDiff2_4_derivOrder]
    simp [Finsupp.single_apply, Nat.factorial]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [isConsistent1D_iff]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · simp only [centeredDiff2_4_derivOrder] at hk
      interval_cases k <;> assumption
    · simpa [coeff_taylorSeries1D] using ht0
  · rw [hasAccuracyOrder1D_iff]
    refine ⟨by omega, ht0, fun k hk1 hk4 ↦ ?_, by rw [ht4]; norm_num⟩
    interval_cases k <;> assumption
  · simp [ht4]

/-- Section 3.2 (eqs. (665)–(669)): fourth-order fourth-derivative composition
`comp1D centeredDiff2_4 centeredDiff2_4` has leading error coefficient `-1 / 45`, and
fourth-order third-derivative composition `comp1D centeredDiff1_4 centeredDiff2_4` has leading
error coefficient `-2 / 45`. -/
theorem section3_2_fourth_and_third_deriv_coeffs :
    HasAccuracyOrder1D (taylorSeries1D (comp1D centeredDiff2_4 centeredDiff2_4)) 4 ∧
      leadingErrorCoeff1D (taylorSeries1D (comp1D centeredDiff2_4 centeredDiff2_4)) 4 =
        -1 / 45 ∧
      HasAccuracyOrder1D (taylorSeries1D (comp1D centeredDiff1_4 centeredDiff2_4)) 4 ∧
      leadingErrorCoeff1D (taylorSeries1D (comp1D centeredDiff1_4 centeredDiff2_4)) 4 =
        -2 / 45 := by
  have h44_acc :
      HasAccuracyOrder1D (taylorSeries1D (comp1D centeredDiff2_4 centeredDiff2_4)) 4 := by
    refine hasAccuracyOrder1D_comp centeredDiff2_4_accuracy.1 centeredDiff2_4_accuracy.1
      centeredDiff2_4_accuracy.2.1 centeredDiff2_4_accuracy.2.1 (Or.inr ?_)
    rw [centeredDiff2_4_accuracy.2.2]
    norm_num
  have h44_coeff :
      leadingErrorCoeff1D (taylorSeries1D (comp1D centeredDiff2_4 centeredDiff2_4)) 4 =
        -1 / 45 := by
    rw [taylorSeries1D_comp centeredDiff2_4_accuracy.1 centeredDiff2_4_accuracy.1]
    refine (leadingErrorCoeff1D_mul centeredDiff2_4_accuracy.2.1
      centeredDiff2_4_accuracy.2.1).trans ?_
    simp only [lt_self_iff_false, ↓reduceIte, centeredDiff2_4_accuracy.2.2]
    norm_num
  have h34_acc :
      HasAccuracyOrder1D (taylorSeries1D (comp1D centeredDiff1_4 centeredDiff2_4)) 4 := by
    refine hasAccuracyOrder1D_comp centeredDiff2_4_accuracy.1 centeredDiff1_4_accuracy.1
      centeredDiff2_4_accuracy.2.1 centeredDiff1_4_accuracy.2.1 (Or.inr ?_)
    rw [centeredDiff2_4_accuracy.2.2, centeredDiff1_4_accuracy.2.2]
    norm_num
  have h34_coeff :
      leadingErrorCoeff1D (taylorSeries1D (comp1D centeredDiff1_4 centeredDiff2_4)) 4 =
        -2 / 45 := by
    rw [taylorSeries1D_comp centeredDiff1_4_accuracy.1 centeredDiff2_4_accuracy.1]
    refine (leadingErrorCoeff1D_mul centeredDiff2_4_accuracy.2.1
      centeredDiff1_4_accuracy.2.1).trans ?_
    simp only [lt_self_iff_false, ↓reduceIte, centeredDiff2_4_accuracy.2.2,
      centeredDiff1_4_accuracy.2.2]
    norm_num
  exact ⟨h44_acc, h44_coeff, h34_acc, h34_coeff⟩

end Papers.arxiv_2205_03354
