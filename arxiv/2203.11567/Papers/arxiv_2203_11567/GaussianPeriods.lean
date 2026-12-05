module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight distribution of irreducible cyclic codes and related consequences", arXiv:2203.11567
   (v1), https://arxiv.org/abs/2203.11567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2203_11567.Defs

import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.NumberTheory.GaussSum.QuadraticFiniteField
import PaperLib.NumberTheory.MulChar.DavenportHasse
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Gaussian Periods and Cyclotomic Identities

This module formalizes the cyclotomic period identities and explicit Gaussian period evaluations
needed for the weight distribution and weight hierarchy analysis of irreducible cyclic codes in
`arXiv:2203.11567v1`.

## Main declarations

* `Papers.arxiv_2203_11567.sum_gaussianPeriod`: sum of all `k` Gaussian periods equals `-1`.
* `Papers.arxiv_2203_11567.neg_one_mem_cyclotomicClass_iff`,
  `Papers.arxiv_2203_11567.sum_gaussianPeriod_mul_shift`: sharp repaired Storer orthogonality
  identity covering both odd characteristic and characteristic `2`.
* `Papers.arxiv_2203_11567.lemeta_two_literal_counterexample`,
  `Papers.arxiv_2203_11567.lemeta_two_charTwo_theta_counterexample`: counterexamples to the
  unshifted squared form and the omitted characteristic-`2` branch of `θ_j`.
* `Papers.arxiv_2203_11567.exists_gaussianPeriod_ne_iff`: Gaussian periods are not all equal
  iff `2 ≤ k`.
* `Papers.arxiv_2203_11567.gaussianPeriodCirculant`,
  `Papers.arxiv_2203_11567.isUnit_gaussianPeriodCirculant_iff`: the `k × k` row-circulant
  matrix of Gaussian periods and its Vandermonde invertibility characterization.
* `Papers.arxiv_2203_11567.gaussianPeriod_two`: explicit `k = 2` Gaussian periods via the
  quadratic Gauss sum.
* `Papers.arxiv_2203_11567.gaussianPeriod_semiprimitive`: semi-primitive Gaussian periods via
  subfield tower `F₀ ≤ K₀ ≤ FQ`, Davenport–Hasse Gauss-sum lifting, and the trace kernel of
  `K₀ / F₀`.
* `Papers.arxiv_2203_11567.gaussianPeriod_three`,
  `Papers.arxiv_2203_11567.gaussianPeriod_four_repaired`,
  `Papers.arxiv_2203_11567.lem1_three_literal_counterexample`: `k = 3` and repaired `k = 4`
  evaluations derived from the semi-primitive case, plus the `GaloisField 3 2` counterexample.

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`, Section 2.3):
  *  (1): `sum_gaussianPeriod`.
  *  (2): `neg_one_mem_cyclotomicClass_iff`, `sum_gaussianPeriod_mul_shift`,
    `lemeta_two_literal_counterexample`, `lemeta_two_charTwo_theta_counterexample`.
  *  (3): `exists_gaussianPeriod_ne_iff`.
  *  (4), : `gaussianPeriodCirculant`,
    `isUnit_gaussianPeriodCirculant_iff`.
  *  (1): `gaussianPeriod_two`.
  *  (2): `gaussianPeriod_three`.
  *  (3): `gaussianPeriod_four_repaired`, `lem1_three_literal_counterexample`.
  *  (4): `gaussianPeriod_semiprimitive`.

## Formalization Notes

*  (2) in `main.tex:297-307` omits the `j`-shift in the second factor (writing
  `(η_i)^2` instead of `η_i * η_{i+j}`) and omits the `p = 2` case `-1 = 1 ∈ C_0` in `θ_j`.
  Both are repaired in `sum_gaussianPeriod_mul_shift` and `neg_one_mem_cyclotomicClass_iff` and
  witnessed by `lemeta_two_literal_counterexample` and `lemeta_two_charTwo_theta_counterexample`.
*  (3) in `main.tex:377-382` swaps `η_0` and `η_2` when
  `p % 8 = 3` and `(s * m) / 2` is odd; repaired in `gaussianPeriod_four_repaired` and witnessed
  by `lem1_three_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2203_11567

open Finset

/-! ### Shared Algebraic Helpers -/

section Helpers

private lemma exists_nat_pow_eq_of_isCyclic {G : Type*} [Group G] [Finite G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (u : G) :
    ∃ m : ℕ, g ^ m = u := by
  have hord : 0 < (orderOf g : ℤ) := Int.natCast_pos.mpr (orderOf_pos g)
  obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  refine ⟨(e % (orderOf g : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg e hord.ne'), zpow_mod_orderOf, he]

private lemma neg_one_eq_generator_pow_half {F : Type*} [Field F] [Fintype F]
    (hcard_odd : Odd (Fintype.card F)) (g : Fˣ) (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) :
    (-1 : Fˣ) = g ^ ((Fintype.card F - 1) / 2) := by
  classical
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hcard1 : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨m, hm⟩ := hcard_odd
  have hpos : 0 < (Fintype.card F - 1) / 2 := by omega
  have hsq : ((g ^ ((Fintype.card F - 1) / 2) : Fˣ) : F) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, show (Fintype.card F - 1) / 2 * 2 =
      Fintype.card F - 1 by omega, ← hord, pow_orderOf_eq_one, Units.val_one]
  have hne1 : ((g ^ ((Fintype.card F - 1) / 2) : Fˣ) : F) ≠ 1 := fun h1 ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext h1)
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact absurd h1 hne1
  · exact Units.ext hm1.symm

private lemma isPrimitiveRoot_pow_half_eq_neg_one {w : ℂ} {k : ℕ} (hw : IsPrimitiveRoot w k)
    (hk_even : Even k) (hk_pos : 0 < k) : w ^ (k / 2) = -1 := by
  obtain ⟨u, hu⟩ := hk_even
  have hk2_pos : 0 < k / 2 := by omega
  have hsq : (w ^ (k / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show k / 2 * 2 = k by omega, hw.pow_eq_one]
  have hne1 : w ^ (k / 2) ≠ 1 := fun h1 ↦ by
    have hle := Nat.le_of_dvd hk2_pos (hw.dvd_of_pow_eq_one (k / 2) h1)
    omega
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact absurd h1 hne1
  · exact hm1

private lemma pow_mod_eq_pow {w : ℂ} {k : ℕ} (hw : w ^ k = 1) (n : ℕ) :
    w ^ n = w ^ (n % k) := by
  conv_lhs => rw [← Nat.div_add_mod n k]
  rw [pow_add, pow_mul, hw, one_pow, one_mul]

private lemma sum_Ico_one_pow_eq_neg_one {w : ℂ} {k : ℕ} (hk_pos : 0 < k)
    (hw_pow : w ^ k = 1) (hw_ne : w ≠ 1) :
    ∑ r ∈ Finset.Ico 1 k, w ^ r = -1 := by
  have hfull := geom_sum_eq hw_ne k
  rw [hw_pow, sub_self, zero_div, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hk_pos, pow_zero] at hfull
  exact eq_neg_of_add_eq_zero_right hfull

end Helpers

/-! ### Cyclotomic Period Sums, Orthogonality, and Circulant Invertibility -/

section LemmaTwo

private lemma biUnion_cyclotomicClass_sum {FQ M : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [AddCommMonoid M] {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk : k ∣ Fintype.card FQ - 1) (f : FQ → M) :
    ∑ i ∈ Finset.range k, ∑ x ∈ cyclotomicClass FQ k α i, f x =
      ∑ x ∈ Finset.univ.erase (0 : FQ), f x := by
  have hdisj : Set.Pairwise (Finset.range k : Set ℕ)
      (fun i j ↦ Disjoint (cyclotomicClass FQ k α i) (cyclotomicClass FQ k α j)) :=
    fun _ hi _ hj hne ↦
      disjoint_cyclotomicClass hα hk (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne
  rw [← Finset.sum_biUnion hdisj, biUnion_cyclotomicClass_eq_erase_zero hα hk]

/-- The sum of all `k` Gaussian periods `η_i^{(k, Q)}` equals `-1`. -/
theorem sum_gaussianPeriod (p : ℕ) [NeZero p] {FQ : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk : k ∣ Fintype.card FQ - 1) :
    ∑ i ∈ Finset.range k, gaussianPeriod p FQ k α i = -1 := by
  have : Fact p.Prime := ⟨CharP.char_is_prime FQ p⟩
  simp_rw [gaussianPeriod_def]
  rw [biUnion_cyclotomicClass_sum hα hk (fun x ↦ FiniteField.traceAddChar p FQ x)]
  have hsum := FiniteField.sum_erase_zero_traceAddChar_mul p (1 : FQ)
  simp only [one_mul, one_ne_zero, ↓reduceIte] at hsum
  exact hsum

/-- Characterization of `-1 ∈ cyclotomicClass FQ k α j`, separating characteristic `2`
(`j % k = 0`) from odd characteristic (`(Even ((Q - 1) / k) ∧ j % k = 0)` or
`(Odd ((Q - 1) / k) ∧ j % k = k / 2)`). -/
theorem neg_one_mem_cyclotomicClass_iff (p : ℕ) [NeZero p] {FQ : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk : k ∣ Fintype.card FQ - 1) (j : ℕ) :
    (-1 : FQ) ∈ cyclotomicClass FQ k α j ↔
      if p = 2 then j % k = 0
      else (Even ((Fintype.card FQ - 1) / k) ∧ j % k = 0) ∨
        (Odd ((Fintype.card FQ - 1) / k) ∧ j % k = k / 2) := by
  have hp : p.Prime := CharP.char_is_prime FQ p
  have hk_pos : 0 < k := (pos_of_dvd_card_sub_one hk).1
  rw [← cyclotomicClass_mod hα hk j]
  by_cases hp2 : p = 2
  · simp only [hp2, ↓reduceIte]
    subst hp2
    have hneg1 : (-1 : FQ) = 1 := by
      have h2 : (2 : FQ) = 0 := CharP.cast_eq_zero FQ 2
      have h11 : (1 : FQ) + 1 = 0 := by rw [one_add_one_eq_two, h2]
      exact neg_eq_iff_add_eq_zero.mpr h11
    rw [hneg1]
    constructor
    · intro hmem
      by_contra hne
      have h1_mem : (1 : FQ) ∈ cyclotomicClass FQ k α 0 := by
        rw [mem_cyclotomicClass_iff hα hk]
        exact ⟨0, by simp⟩
      exact Finset.disjoint_left.mp
        (disjoint_cyclotomicClass hα hk (Nat.mod_lt j hk_pos) hk_pos hne) hmem h1_mem
    · intro hmod
      rw [hmod, mem_cyclotomicClass_iff hα hk]
      exact ⟨0, by simp⟩
  · simp only [hp2, ↓reduceIte]
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hQ_odd : Odd (Fintype.card FQ) := by
      obtain ⟨e, _, hcard⟩ := FiniteField.card FQ p
      rw [hcard]
      exact hp_odd.pow
    have hQ1_even : Even (Fintype.card FQ - 1) := by
      obtain ⟨m, hm⟩ := hQ_odd
      refine ⟨m, by omega⟩
    set d := (Fintype.card FQ - 1) / k
    have hkd : k * d = Fintype.card FQ - 1 := Nat.mul_div_cancel' hk
    have hhalf_eq : (α : FQ) ^ ((Fintype.card FQ - 1) / 2) = -1 := by
      have hgen : ∀ x : FQˣ, x ∈ Subgroup.zpowers α := fun x ↦ by
        rw [isPrimitiveElem_iff] at hα
        rw [hα]
        exact Subgroup.mem_top x
      have hu := neg_one_eq_generator_pow_half hQ_odd α hgen
      simpa using congrArg Units.val hu.symm
    rcases Nat.even_or_odd d with hd_even | hd_odd
    · have hmem0 : (-1 : FQ) ∈ cyclotomicClass FQ k α 0 := by
        rw [mem_cyclotomicClass_iff hα hk]
        obtain ⟨m, hm⟩ := hd_even
        refine ⟨m, ?_⟩
        have hkm : (Fintype.card FQ - 1) / 2 = 0 + k * m := by
          have hmul : Fintype.card FQ - 1 = 2 * (k * m) := by rw [← hkd, hm]; ring
          rw [hmul, Nat.mul_div_cancel_left _ (by norm_num), zero_add]
        rw [← hkm, hhalf_eq]
      have hne_odd : ¬ Odd d := Nat.not_odd_iff_even.mpr hd_even
      constructor
      · intro hmem
        refine Or.inl ⟨hd_even, ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp
          (disjoint_cyclotomicClass hα hk (Nat.mod_lt j hk_pos) hk_pos hne) hmem hmem0
      · rintro (⟨_, hmod⟩ | ⟨hodd, _⟩)
        · rwa [hmod]
        · exact absurd hodd hne_odd
    · have hk_even : Even k := by
        by_contra hk_odd
        have hkd_odd : Odd (k * d) := (Nat.not_even_iff_odd.mp hk_odd).mul hd_odd
        rw [hkd] at hkd_odd
        exact (Nat.not_odd_iff_even.mpr hQ1_even) hkd_odd
      obtain ⟨r, hr⟩ := hk_even
      have hk2_lt : k / 2 < k := by omega
      have hmem_half : (-1 : FQ) ∈ cyclotomicClass FQ k α (k / 2) := by
        rw [mem_cyclotomicClass_iff hα hk]
        obtain ⟨m, hm⟩ := hd_odd
        refine ⟨m, ?_⟩
        have hkm : (Fintype.card FQ - 1) / 2 = k / 2 + k * m := by
          have hmul : Fintype.card FQ - 1 = 2 * (r + k * m) := by
            rw [← hkd, hm, hr]
            ring
          rw [hmul, Nat.mul_div_cancel_left _ (by norm_num), show k / 2 = r by omega]
        rw [← hkm, hhalf_eq]
      have hne_even : ¬ Even d := Nat.not_even_iff_odd.mpr hd_odd
      constructor
      · intro hmem
        refine Or.inr ⟨hd_odd, ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp
          (disjoint_cyclotomicClass hα hk (Nat.mod_lt j hk_pos) hk2_lt hne) hmem hmem_half
      · rintro (⟨heven, _⟩ | ⟨_, hmod⟩)
        · exact absurd heven hne_even
        · rwa [hmod]

private lemma sum_cyclotomicClass_mul_shift {FQ M : Type*} [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [AddCommMonoid M] {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α) (hk : k ∣ Fintype.card FQ - 1)
    {i : ℕ} {x : FQ} (hx : x ∈ cyclotomicClass FQ k α i) (j : ℕ) (f : FQ → M) :
    ∑ y ∈ cyclotomicClass FQ k α (i + j), f y =
      ∑ w ∈ cyclotomicClass FQ k α j, f (x * w) := by
  rw [mem_cyclotomicClass_iff hα hk] at hx
  rcases hx with ⟨t₁, rfl⟩
  have hpow0 : (α : FQ) ^ (i + k * t₁) ≠ 0 := pow_ne_zero _ α.ne_zero
  let s : Finset FQ := (cyclotomicClass FQ k α j).image (((α : FQ) ^ (i + k * t₁)) * ·)
  have hs_sub : s ⊆ cyclotomicClass FQ k α (i + j) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    rw [mem_cyclotomicClass_iff hα hk] at hw ⊢
    rcases hw with ⟨t₂, rfl⟩
    exact ⟨t₁ + t₂, by rw [← pow_add]; congr 1; ring⟩
  have hs_card : s.card = (cyclotomicClass FQ k α (i + j)).card := by
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ hpow0),
      card_cyclotomicClass hα hk j, card_cyclotomicClass hα hk (i + j)]
  rw [← Finset.eq_of_subset_of_card_le hs_sub (le_of_eq hs_card.symm)]
  exact Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ hpow0 h)

/-- Sharp repaired Storer identity ( (2)): for any `j : ℕ`,
`∑ i ∈ Finset.range k, η_i * η_{i + j} = Q * (if -1 ∈ C_j then 1 else 0) - (Q - 1) / k`. -/
theorem sum_gaussianPeriod_mul_shift (p : ℕ) [NeZero p] {FQ : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk : k ∣ Fintype.card FQ - 1) (j : ℕ) :
    ∑ i ∈ Finset.range k, gaussianPeriod p FQ k α i * gaussianPeriod p FQ k α (i + j) =
      (Fintype.card FQ : ℂ) * (if (-1 : FQ) ∈ cyclotomicClass FQ k α j then 1 else 0) -
        (((Fintype.card FQ - 1) / k : ℕ) : ℂ) := by
  have : Fact p.Prime := ⟨CharP.char_is_prime FQ p⟩
  have hterm : ∀ i : ℕ, gaussianPeriod p FQ k α i * gaussianPeriod p FQ k α (i + j) =
      ∑ x ∈ cyclotomicClass FQ k α i, ∑ w ∈ cyclotomicClass FQ k α j,
        FiniteField.traceAddChar p FQ ((1 + w) * x) := fun i ↦ by
    rw [gaussianPeriod_def, gaussianPeriod_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mul_sum, sum_cyclotomicClass_mul_shift hα hk hx j]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← AddChar.map_add_eq_mul, show x + x * w = (1 + w) * x by ring]
  simp_rw [hterm]
  rw [biUnion_cyclotomicClass_sum hα hk
      (fun x ↦ ∑ w ∈ cyclotomicClass FQ k α j, FiniteField.traceAddChar p FQ ((1 + w) * x)),
    Finset.sum_comm]
  have hinner : ∀ w ∈ cyclotomicClass FQ k α j,
      ∑ x ∈ Finset.univ.erase (0 : FQ), FiniteField.traceAddChar p FQ ((1 + w) * x) =
        if w = -1 then (Fintype.card FQ : ℂ) - 1 else -1 := fun w _ ↦ by
    have hsum := FiniteField.sum_erase_zero_traceAddChar_mul p (1 + w)
    have hiff : 1 + w = 0 ↔ w = -1 := by
      rw [add_comm, add_eq_zero_iff_eq_neg]
    simpa only [hiff] using hsum
  rw [Finset.sum_congr rfl hinner]
  have hcard : (cyclotomicClass FQ k α j).card = (Fintype.card FQ - 1) / k :=
    card_cyclotomicClass hα hk j
  by_cases hneg : (-1 : FQ) ∈ cyclotomicClass FQ k α j
  · simp only [hneg, ↓reduceIte, mul_one]
    have hsplit := Finset.add_sum_erase (cyclotomicClass FQ k α j)
      (fun w ↦ if w = (-1 : FQ) then (Fintype.card FQ : ℂ) - 1 else -1) hneg
    have hrest : ∑ w ∈ (cyclotomicClass FQ k α j).erase (-1 : FQ),
        (if w = (-1 : FQ) then (Fintype.card FQ : ℂ) - 1 else -1) =
        -((((cyclotomicClass FQ k α j).card - 1 : ℕ) : ℂ)) := by
      have hcongr : ∑ w ∈ (cyclotomicClass FQ k α j).erase (-1 : FQ),
          (if w = (-1 : FQ) then (Fintype.card FQ : ℂ) - 1 else -1) =
          ∑ _ ∈ (cyclotomicClass FQ k α j).erase (-1 : FQ), (-1 : ℂ) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        simp only [(Finset.mem_erase.mp hw).1, ↓reduceIte]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hneg, nsmul_eq_mul]
      ring
    simp only [↓reduceIte] at hsplit
    rw [hrest, hcard] at hsplit
    have hpos : 1 ≤ (Fintype.card FQ - 1) / k := (pos_of_dvd_card_sub_one hk).2
    rw [Nat.cast_sub hpos, Nat.cast_one] at hsplit
    linear_combination -hsplit
  · simp only [hneg, ↓reduceIte, mul_zero, zero_sub]
    have hcongr : ∑ w ∈ cyclotomicClass FQ k α j,
        (if w = (-1 : FQ) then (Fintype.card FQ : ℂ) - 1 else -1) =
        ∑ _ ∈ cyclotomicClass FQ k α j, (-1 : ℂ) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hne : w ≠ (-1 : FQ) := fun heq ↦ hneg (heq ▸ hw)
      simp only [hne, ↓reduceIte]
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
    ring

/-- Literal counterexample to the unshifted Storer identity ( (2) in
`main.tex:297`): over `ZMod 3` with `k = 2`, `α = 2`, `j = 1`, `-1 ∈ C_1` (`θ_1 = 1`), yet
`∑ i < 2, (η_i)^2 = -1 ≠ 3 * 1 - 1 = 2`. -/
theorem lemeta_two_literal_counterexample :
    let α : (ZMod 3)ˣ := Units.mk0 2 (by decide)
    IsPrimitiveElem α ∧
      (-1 : ZMod 3) ∈ cyclotomicClass (ZMod 3) 2 α 1 ∧
      ∑ i ∈ Finset.range 2, gaussianPeriod 3 (ZMod 3) 2 α i ^ 2 = -1 ∧
      ∑ i ∈ Finset.range 2, gaussianPeriod 3 (ZMod 3) 2 α i ^ 2 ≠
        (Fintype.card (ZMod 3) : ℂ) * 1 - (((Fintype.card (ZMod 3) - 1) / 2 : ℕ) : ℂ) := by
  intro α
  have hα : IsPrimitiveElem α := by
    rw [isPrimitiveElem_iff, Subgroup.eq_top_iff']
    intro u
    have hval : (u : ZMod 3) = 1 ∨ (u : ZMod 3) = 2 := by
      have hu0 : (u : ZMod 3) ≠ 0 := u.ne_zero
      rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) (u : ZMod 3) with h0 | h1 | h2
      · exact absurd h0 hu0
      · exact Or.inl h1
      · exact Or.inr h2
    rcases hval with h1 | h2
    · rw [show u = 1 from Units.ext h1]; exact Subgroup.one_mem _
    · rw [show u = α from Units.ext h2]; exact Subgroup.mem_zpowers α
  have hk : 2 ∣ Fintype.card (ZMod 3) - 1 := by decide
  have hneg : (-1 : ZMod 3) ∈ cyclotomicClass (ZMod 3) 2 α 1 := by
    rw [mem_cyclotomicClass_iff hα hk]
    exact ⟨0, by decide⟩
  have hsum1 := sum_gaussianPeriod 3 hα hk
  have hsum2 := sum_gaussianPeriod_mul_shift 3 hα hk 1
  simp only [hneg, ↓reduceIte, ZMod.card] at hsum2
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at hsum1 hsum2 ⊢
  have hmod : gaussianPeriod 3 (ZMod 3) 2 α 2 = gaussianPeriod 3 (ZMod 3) 2 α 0 := by
    simpa using (gaussianPeriod_mod 3 hα hk 2).symm
  rw [hmod] at hsum2
  have hprod : gaussianPeriod 3 (ZMod 3) 2 α 0 * gaussianPeriod 3 (ZMod 3) 2 α 1 = 1 := by
    norm_num at hsum2
    linear_combination hsum2 / 2
  have hsq : gaussianPeriod 3 (ZMod 3) 2 α 0 ^ 2 + gaussianPeriod 3 (ZMod 3) 2 α 1 ^ 2 = -1 := by
    linear_combination (gaussianPeriod 3 (ZMod 3) 2 α 0 + gaussianPeriod 3 (ZMod 3) 2 α 1 - 1) *
      hsum1 - 2 * hprod
  refine ⟨hα, hneg, hsq, ?_⟩
  rw [hsq, ZMod.card]
  norm_num

/-- Counterexample showing `θ_j` in `main.tex:299-306` misses characteristic `2`: over
`GaloisField 2 4` with `k = 3` and `j = 0`, `(16 - 1) / 3 = 5` is odd and `0 ≠ 3 / 2`, yet
`-1 = 1 ∈ C_0` so `∑ i < 3, η_i * η_{i+0} = 11 ≠ -5`. -/
theorem lemeta_two_charTwo_theta_counterexample :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ := Fintype.ofFinite (GaloisField 2 4)
    let _ := Classical.decEq (GaloisField 2 4)
    Odd ((Fintype.card (GaloisField 2 4) - 1) / 3) ∧
      ∃ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α ∧
        (-1 : GaloisField 2 4) ∈ cyclotomicClass (GaloisField 2 4) 3 α 0 ∧
        ∑ i ∈ Finset.range 3,
          gaussianPeriod 2 (GaloisField 2 4) 3 α i *
            gaussianPeriod 2 (GaloisField 2 4) 3 α (i + 0) = 11 ∧
        ∑ i ∈ Finset.range 3,
          gaussianPeriod 2 (GaloisField 2 4) 3 α i *
            gaussianPeriod 2 (GaloisField 2 4) 3 α (i + 0) ≠
          (Fintype.card (GaloisField 2 4) : ℂ) * 0 -
            (((Fintype.card (GaloisField 2 4) - 1) / 3 : ℕ) : ℂ) := by
  intro _ _ _
  have hcard : Fintype.card (GaloisField 2 4) = 16 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by norm_num)]
    norm_num
  have hodd : Odd ((Fintype.card (GaloisField 2 4) - 1) / 3) := by rw [hcard]; decide
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
  have hα : IsPrimitiveElem α := by rw [isPrimitiveElem_iff, Subgroup.eq_top_iff']; exact hα_gen
  have hk : 3 ∣ Fintype.card (GaloisField 2 4) - 1 := by rw [hcard]; norm_num
  have hneg : (-1 : GaloisField 2 4) ∈ cyclotomicClass (GaloisField 2 4) 3 α 0 := by
    rw [neg_one_mem_cyclotomicClass_iff 2 hα hk 0]
    simp
  have hsum := sum_gaussianPeriod_mul_shift 2 hα hk 0
  simp only [hneg, ↓reduceIte, add_zero, hcard] at hsum
  norm_num at hsum
  have hsum' : ∑ i ∈ Finset.range 3,
      gaussianPeriod 2 (GaloisField 2 4) 3 α i *
        gaussianPeriod 2 (GaloisField 2 4) 3 α (i + 0) = 11 := by
    simpa only [add_zero] using hsum
  refine ⟨hodd, α, hα, hneg, hsum', ?_⟩
  rw [hsum', hcard]
  norm_num

/-- Gaussian periods `η_0, ..., η_{k-1}` are not all equal if and only if `2 ≤ k`. -/
theorem exists_gaussianPeriod_ne_iff (p : ℕ) [NeZero p] {FQ : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk : k ∣ Fintype.card FQ - 1) :
    (∃ i ∈ Finset.range k, ∃ j ∈ Finset.range k,
      gaussianPeriod p FQ k α i ≠ gaussianPeriod p FQ k α j) ↔ 2 ≤ k := by
  have hk_pos : 0 < k := (pos_of_dvd_card_sub_one hk).1
  constructor
  · rintro ⟨i, hi, j, hj, hne⟩
    by_contra hk_lt
    have hk1 : k = 1 := by omega
    subst hk1
    rw [Finset.mem_range] at hi hj
    exact hne (by rw [show i = 0 by omega, show j = 0 by omega])
  · intro hk2
    by_contra hall
    push Not at hall
    set l := gaussianPeriod p FQ k α 0
    have hconst : ∀ i ∈ Finset.range k, gaussianPeriod p FQ k α i = l :=
      fun i hi ↦ hall i hi 0 (Finset.mem_range.mpr hk_pos)
    have h1' : (k : ℂ) * l = -1 := by
      have hcongr : ∑ i ∈ Finset.range k, gaussianPeriod p FQ k α i = (k : ℂ) * l := by
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact hcongr.symm.trans (sum_gaussianPeriod p hα hk)
    have h2 := sum_gaussianPeriod_mul_shift p hα hk 0
    have hcongr2 : ∑ i ∈ Finset.range k,
        gaussianPeriod p FQ k α i * gaussianPeriod p FQ k α (i + 0) = (k : ℂ) * l ^ 2 := by
      have hterm : ∀ i ∈ Finset.range k,
          gaussianPeriod p FQ k α i * gaussianPeriod p FQ k α (i + 0) = l ^ 2 :=
        fun i hi ↦ by rw [add_zero, hconst i hi, sq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hcongr2] at h2
    have hmul_k := congrArg ((k : ℂ) * ·) h2
    have hlhs : (k : ℂ) * ((k : ℂ) * l ^ 2) = 1 := by
      calc (k : ℂ) * ((k : ℂ) * l ^ 2) = ((k : ℂ) * l) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by rw [h1']
        _ = 1 := by norm_num
    have hQ1 : ((k : ℂ) * (((Fintype.card FQ - 1) / k : ℕ) : ℂ)) =
        (Fintype.card FQ : ℂ) - 1 := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hk, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
    rw [hlhs, mul_sub, hQ1] at hmul_k
    have hQ_ne : (Fintype.card FQ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    by_cases hneg : (-1 : FQ) ∈ cyclotomicClass FQ k α 0
    · simp only [hneg, ↓reduceIte, mul_one] at hmul_k
      have hQ_eq : (Fintype.card FQ : ℂ) = (k : ℂ) * (Fintype.card FQ : ℂ) := by
        linear_combination hmul_k
      have hk1 : (k : ℂ) = 1 := mul_right_cancel₀ hQ_ne (by linear_combination -hQ_eq)
      have hk_nat : k = 1 := by simpa using hk1
      omega
    · simp only [hneg, ↓reduceIte, mul_zero, zero_sub] at hmul_k
      have hQ_zero : (Fintype.card FQ : ℂ) = 0 := by linear_combination hmul_k
      exact hQ_ne hQ_zero

/-- The `k × k` row-circulant matrix `(η_{(j - i) mod k})_{0 ≤ i, j < k}` formed from the
Gaussian periods of order `k` over `FQ`. -/
noncomputable def gaussianPeriodCirculant (p : ℕ) [NeZero p] (FQ : Type*) [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] (k : ℕ) (α : FQˣ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.rowCirculant fun i : Fin k ↦ gaussianPeriod p FQ k α i.1

/-- Definitional expansion of `gaussianPeriodCirculant` via `Matrix.rowCirculant`. -/
theorem gaussianPeriodCirculant_def (p : ℕ) [NeZero p] (FQ : Type*) [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] (k : ℕ) (α : FQˣ) :
    gaussianPeriodCirculant p FQ k α =
      Matrix.rowCirculant fun i : Fin k ↦ gaussianPeriod p FQ k α i.1 := by
  rfl

/-- Transpose-circulant presentation of `gaussianPeriodCirculant`. -/
theorem gaussianPeriodCirculant_eq_transpose_circulant (p : ℕ) [NeZero p] (FQ : Type*) [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [CharP FQ p] (k : ℕ) (α : FQˣ) :
    gaussianPeriodCirculant p FQ k α =
      Matrix.transpose (Matrix.circulant fun i : Fin k ↦ gaussianPeriod p FQ k α i.1) :=
  Matrix.rowCirculant_def _

/-- Entrywise evaluation of `gaussianPeriodCirculant`: the `(i, j)`-entry equals
`gaussianPeriod p FQ k α (j - i).1`. -/
@[simp, grind =]
theorem gaussianPeriodCirculant_apply (p : ℕ) [NeZero p] (FQ : Type*) [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] (k : ℕ) (α : FQˣ) (i j : Fin k) :
    gaussianPeriodCirculant p FQ k α i j = gaussianPeriod p FQ k α (j - i).1 := by
  rw [gaussianPeriodCirculant_def, Matrix.rowCirculant_apply]

/-- Invertibility criterion ( (4)): for any primitive `k`-th root of unity `ω : ℂ`,
`IsUnit (gaussianPeriodCirculant p FQ k α).det` iff `f(ω^i) ≠ 0` for all `i : Fin k`, where
`f(x) = ∑ r : Fin k, η_r * x ^ r`. -/
theorem isUnit_gaussianPeriodCirculant_iff (p : ℕ) [NeZero p] (FQ : Type*) [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [CharP FQ p] (k : ℕ) (α : FQˣ) {ω : ℂ}
    (hω : IsPrimitiveRoot ω k) :
    IsUnit (gaussianPeriodCirculant p FQ k α).det ↔
      ∀ i : Fin k, (∑ r : Fin k, gaussianPeriod p FQ k α r.1 * (ω ^ i.1) ^ r.1) ≠ 0 := by
  rw [gaussianPeriodCirculant_def, Matrix.det_rowCirculant_eq_prod_eval hω, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, Matrix.eval_circulantPoly]

/-- Matrix-unit form of `isUnit_gaussianPeriodCirculant_iff`. -/
theorem isUnit_matrix_gaussianPeriodCirculant_iff (p : ℕ) [NeZero p] (FQ : Type*) [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [CharP FQ p] (k : ℕ) (α : FQˣ) {ω : ℂ}
    (hω : IsPrimitiveRoot ω k) :
    IsUnit (gaussianPeriodCirculant p FQ k α) ↔
      ∀ i : Fin k, (∑ r : Fin k, gaussianPeriod p FQ k α r.1 * (ω ^ i.1) ^ r.1) ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_gaussianPeriodCirculant_iff p FQ k α hω]

end LemmaTwo

/-! ### Explicit Gaussian Period Evaluations (`k = 2`, Semi-Primitive, `k = 3`, `k = 4`) -/

section LemmaOneTwo

/-- Explicit `k = 2` Gaussian periods ( (1)): for a finite field `FQ` of cardinality
`p ^ e` with `2 ∣ p ^ e - 1`, evaluates `η_0^{(2, Q)}` for `p % 4 = 1` and `p % 4 = 3` via the
quadratic Gauss sum, and gives `η_1^{(2, Q)} = -1 - η_0^{(2, Q)}`. -/
theorem gaussianPeriod_two (p : ℕ) [NeZero p] {FQ : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] {e : ℕ} (hcard : Fintype.card FQ = p ^ e)
    {α : FQˣ} (hα : IsPrimitiveElem α) (h2 : 2 ∣ Fintype.card FQ - 1) :
    (p % 4 = 1 → gaussianPeriod p FQ 2 α 0 =
      (-1 + (-1 : ℂ) ^ (e - 1) * (Real.sqrt (Fintype.card FQ) : ℂ)) / 2) ∧
    (p % 4 = 3 → gaussianPeriod p FQ 2 α 0 =
      (-1 + (-1 : ℂ) ^ (e - 1) * Complex.I ^ e * (Real.sqrt (Fintype.card FQ) : ℂ)) / 2) ∧
    gaussianPeriod p FQ 2 α 1 = -1 - gaussianPeriod p FQ 2 α 0 := by
  have hp : p.Prime := CharP.char_is_prime FQ p
  have _ : Fact p.Prime := ⟨hp⟩
  have hring : ringChar FQ ≠ 2 := by
    rw [ringChar.eq FQ p]
    intro hp2
    subst hp2
    have he_pos : 0 < e := by
      rcases Nat.eq_zero_or_pos e with rfl | hpos
      · exact absurd (by simpa using hcard : Fintype.card FQ = 1) Fintype.one_lt_card.ne'
      · exact hpos
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mpr (dvd_pow_self 2 he_pos.ne')
    have hQ_ge : 2 ≤ Fintype.card FQ := Fintype.one_lt_card
    rw [← hcard] at hm
    obtain ⟨t, ht⟩ := h2
    omega
  have hα_quad : quadraticChar FQ (α : FQ) = -1 := by
    rcases quadraticChar_dichotomy α.ne_zero with h1 | hm1
    · exfalso
      apply quadraticChar_ne_one hring
      ext u
      obtain ⟨t, _, ht⟩ := hα.exists_pow_eq u
      rw [← ht, Units.val_pow_eq_pow_val, map_pow, h1, one_pow,
        ← Units.val_pow_eq_pow_val, MulChar.one_apply_coe]
    · exact hm1
  have hq0 : ∀ x ∈ cyclotomicClass FQ 2 α 0, quadraticChar FQ x = 1 := fun x hx ↦ by
    rw [mem_cyclotomicClass_iff hα h2] at hx
    rcases hx with ⟨t, rfl⟩
    rw [zero_add, mul_comm 2 t, pow_mul, quadraticChar_sq_one' (pow_ne_zero t α.ne_zero)]
  have hq1 : ∀ x ∈ cyclotomicClass FQ 2 α 1, quadraticChar FQ x = -1 := fun x hx ↦ by
    rw [mem_cyclotomicClass_iff hα h2] at hx
    rcases hx with ⟨t, rfl⟩
    rw [pow_add, pow_one, map_mul, hα_quad, mul_comm 2 t, pow_mul,
      quadraticChar_sq_one' (pow_ne_zero t α.ne_zero), mul_one]
  have hsum_erase : ∑ x ∈ Finset.univ.erase (0 : FQ),
      ((1 + (quadraticChar FQ x : ℂ)) / 2) * FiniteField.traceAddChar p FQ x =
      gaussianPeriod p FQ 2 α 0 := by
    rw [← biUnion_cyclotomicClass_sum hα h2
        (fun x ↦ ((1 + (quadraticChar FQ x : ℂ)) / 2) * FiniteField.traceAddChar p FQ x),
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    have hs0 : ∑ x ∈ cyclotomicClass FQ 2 α 0,
        ((1 + (quadraticChar FQ x : ℂ)) / 2) * FiniteField.traceAddChar p FQ x =
        gaussianPeriod p FQ 2 α 0 := by
      rw [gaussianPeriod_def]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [hq0 x hx]; norm_num
    have hs1 : ∑ x ∈ cyclotomicClass FQ 2 α 1,
        ((1 + (quadraticChar FQ x : ℂ)) / 2) * FiniteField.traceAddChar p FQ x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [hq1 x hx]; norm_num
    rw [hs0, hs1, add_zero]
  have hgauss_eq : gaussianPeriod p FQ 2 α 0 =
      (-1 + gaussSum ((quadraticChar FQ).ringHomComp (Int.castRingHom ℂ))
        (AddChar.FiniteField.stdAddChar FQ)) / 2 := by
    rw [← hsum_erase, AddChar.FiniteField.stdAddChar_eq_traceAddChar FQ p]
    have hsplit : ∑ x ∈ Finset.univ.erase (0 : FQ),
        ((1 + (quadraticChar FQ x : ℂ)) / 2) * FiniteField.traceAddChar p FQ x =
        (∑ x ∈ Finset.univ.erase (0 : FQ), FiniteField.traceAddChar p FQ x +
          ∑ x ∈ Finset.univ.erase (0 : FQ),
            (quadraticChar FQ x : ℂ) * FiniteField.traceAddChar p FQ x) / 2 := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.sum_add_distrib]
      refine congrArg (· / 2) (Finset.sum_congr rfl fun x _ ↦ by ring)
    have htriv : ∑ x ∈ Finset.univ.erase (0 : FQ), FiniteField.traceAddChar p FQ x = -1 := by
      simpa only [one_mul, one_ne_zero, ↓reduceIte] using
        FiniteField.sum_erase_zero_traceAddChar_mul p (1 : FQ)
    have hgs : ∑ x ∈ Finset.univ.erase (0 : FQ),
        (quadraticChar FQ x : ℂ) * FiniteField.traceAddChar p FQ x =
        gaussSum ((quadraticChar FQ).ringHomComp (Int.castRingHom ℂ))
          (FiniteField.traceAddChar p FQ) := by
      rw [gaussSum]
      have hadd := Finset.add_sum_erase (Finset.univ : Finset FQ)
        (fun x ↦ (quadraticChar FQ x : ℂ) * FiniteField.traceAddChar p FQ x)
        (Finset.mem_univ (0 : FQ))
      have h0 : (quadraticChar FQ 0 : ℂ) * FiniteField.traceAddChar p FQ 0 = 0 := by simp
      rw [h0, zero_add] at hadd
      simp_rw [MulChar.ringHomComp_apply, Int.coe_castRingHom]
      exact hadd
    rw [hsplit, htriv, hgs]
  have hsum2 := sum_gaussianPeriod p hα h2
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at hsum2
  refine ⟨fun hp1 ↦ ?_, fun hp3 ↦ ?_, by linear_combination hsum2⟩
  · rw [hgauss_eq, FiniteField.gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one hp1 hcard]
  · rw [hgauss_eq, FiniteField.gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three hp3 hcard]

end LemmaOneTwo

section SemiPrimitive

private lemma isPrimitiveRoot_mulChar_eval {FQ : Type*} [Field FQ] [Finite FQ]
    {k : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α) {ψ : MulChar FQ ℂ} (hψ : orderOf ψ = k) :
    IsPrimitiveRoot (ψ (α : FQ)) k := by
  have hk_pos : 0 < k := by rw [← hψ]; exact MulChar.orderOf_pos ψ
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [← ψ.pow_apply' hk_pos.ne', ← hψ, pow_orderOf_eq_one, MulChar.one_apply (Units.isUnit α)]
  · rw [← hψ]
    refine orderOf_dvd_of_pow_eq_one ((MulChar.eq_iff (g := α) (fun x ↦ ?_) (ψ ^ m) 1).mpr ?_)
    · rw [isPrimitiveElem_iff] at hα
      rw [hα]
      exact Subgroup.mem_top x
    · rw [MulChar.one_apply (Units.isUnit α)]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · rwa [ψ.pow_apply' hm_pos.ne']

private lemma gaussianPeriod_eq_dft_gaussSum (p : ℕ) [NeZero p] {FQ : Type*} [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [CharP FQ p] {k : ℕ} (hk_pos : 0 < k) {α : FQˣ}
    (hα : IsPrimitiveElem α) (hk : k ∣ Fintype.card FQ - 1) {ψ : MulChar FQ ℂ}
    (hψ : orderOf ψ = k) (i : ℕ) :
    (k : ℂ) * gaussianPeriod p FQ k α i =
      -1 + ∑ r ∈ Finset.Ico 1 k, (ψ (α : FQ))⁻¹ ^ (i * r) *
        gaussSum (ψ ^ r) (FiniteField.traceAddChar p FQ) := by
  have : Fact p.Prime := ⟨CharP.char_is_prime FQ p⟩
  set ζ : ℂ := ψ (α : FQ)
  have hζ : IsPrimitiveRoot ζ k := isPrimitiveRoot_mulChar_eval hα hψ
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hk_pos.ne'
  have hpow_sum : ∀ x ∈ Finset.univ.erase (0 : FQ),
      ∑ r ∈ Finset.range k, ζ⁻¹ ^ (i * r) * (ψ ^ r) x =
        if x ∈ cyclotomicClass FQ k α i then (k : ℂ) else 0 := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hterm : ∀ r : ℕ, ζ⁻¹ ^ (i * r) * (ψ ^ r) x = (ζ⁻¹ ^ i * ψ x) ^ r := fun r ↦ by
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp [MulChar.one_apply (Ne.isUnit hx0)]
      · rw [ψ.pow_apply' hr_pos.ne', mul_pow, pow_mul]
    simp_rw [hterm]
    by_cases hxi : x ∈ cyclotomicClass FQ k α i
    · simp only [hxi, ↓reduceIte]
      rw [mem_cyclotomicClass_iff hα hk] at hxi
      rcases hxi with ⟨t, rfl⟩
      have hψx : ψ ((α : FQ) ^ (i + k * t)) = ζ ^ i := by
        rw [map_pow, pow_add, pow_mul, show ψ (α : FQ) = ζ from rfl, hζ.pow_eq_one,
          one_pow, mul_one]
      rw [hψx, ← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
      simp
    · simp only [hxi, ↓reduceIte]
      have hx_bi : x ∈ (Finset.range k).biUnion (cyclotomicClass FQ k α) := by
        rw [biUnion_cyclotomicClass_eq_erase_zero hα hk]
        exact hx
      rcases Finset.mem_biUnion.mp hx_bi with ⟨m, hm, hxm⟩
      have hm_lt : m < k := Finset.mem_range.mp hm
      have hne_mod : m ≠ i % k := fun heq ↦
        hxi (by rwa [← cyclotomicClass_mod hα hk i, ← heq])
      rw [mem_cyclotomicClass_iff hα hk] at hxm
      rcases hxm with ⟨t, rfl⟩
      have hψx : ψ ((α : FQ) ^ (m + k * t)) = ζ ^ m := by
        rw [map_pow, pow_add, pow_mul, show ψ (α : FQ) = ζ from rfl, hζ.pow_eq_one,
          one_pow, mul_one]
      rw [hψx]
      have hw_pow : (ζ⁻¹ ^ i * ζ ^ m) ^ k = 1 := by
        rw [mul_pow, ← pow_mul, mul_comm i k, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow,
          ← pow_mul, mul_comm m k, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
      have hw_ne : ζ⁻¹ ^ i * ζ ^ m ≠ 1 := fun h1 ↦ by
        have hzm : ζ ^ m = ζ ^ (i % k) := by
          rw [← pow_mod_eq_pow hζ.pow_eq_one i]
          calc ζ ^ m = ζ ^ i * (ζ⁻¹ ^ i * ζ ^ m) := by
                rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, one_mul]
            _ = ζ ^ i := by rw [h1, mul_one]
        exact hne_mod (hζ.pow_inj hm_lt (Nat.mod_lt i hk_pos) hzm)
      rw [geom_sum_eq hw_ne k, hw_pow, sub_self, zero_div]
  have hLHS : (k : ℂ) * gaussianPeriod p FQ k α i =
      ∑ x ∈ Finset.univ.erase (0 : FQ),
        (∑ r ∈ Finset.range k, ζ⁻¹ ^ (i * r) * (ψ ^ r) x) * FiniteField.traceAddChar p FQ x := by
    have hcongr : ∑ x ∈ Finset.univ.erase (0 : FQ),
        (∑ r ∈ Finset.range k, ζ⁻¹ ^ (i * r) * (ψ ^ r) x) * FiniteField.traceAddChar p FQ x =
        ∑ x ∈ Finset.univ.erase (0 : FQ),
          if x ∈ cyclotomicClass FQ k α i then (k : ℂ) * FiniteField.traceAddChar p FQ x else 0 :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hpow_sum x hx]; split_ifs <;> simp
    have hsub : cyclotomicClass FQ k α i ⊆ Finset.univ.erase (0 : FQ) := fun x hx ↦ by
      rw [← biUnion_cyclotomicClass_eq_erase_zero hα hk]
      rw [← cyclotomicClass_mod hα hk i] at hx
      exact Finset.mem_biUnion.mpr ⟨i % k, Finset.mem_range.mpr (Nat.mod_lt i hk_pos), hx⟩
    rw [hcongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
      gaussianPeriod_def, Finset.mul_sum]
  rw [hLHS]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hr_eq : ∀ r ∈ Finset.range k,
      ∑ x ∈ Finset.univ.erase (0 : FQ),
        ζ⁻¹ ^ (i * r) * (ψ ^ r) x * FiniteField.traceAddChar p FQ x =
        ζ⁻¹ ^ (i * r) * gaussSum (ψ ^ r) (FiniteField.traceAddChar p FQ) := by
    intro r _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [gaussSum]
    have hadd := Finset.add_sum_erase (Finset.univ : Finset FQ)
      (fun x ↦ (ψ ^ r) x * FiniteField.traceAddChar p FQ x) (Finset.mem_univ (0 : FQ))
    have h0 : (ψ ^ r) 0 * FiniteField.traceAddChar p FQ 0 = 0 := by simp [MulChar.map_zero]
    rw [h0, zero_add] at hadd
    exact hadd
  rw [Finset.sum_congr rfl hr_eq, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hk_pos]
  simp only [mul_zero, pow_zero, one_mul, gaussSum_one_left (FiniteField.traceAddChar_ne_one p FQ)]

private lemma pow_add_one_dvd_pow_sub_one {p j γ : ℕ} (hp : 0 < p) :
    p ^ j + 1 ∣ p ^ (2 * j * γ) - 1 := by
  have h1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp
  have hdvd1 : p ^ j + 1 ∣ (p ^ j) ^ 2 - 1 := by
    refine ⟨p ^ j - 1, ?_⟩
    zify [h1, Nat.one_le_pow 2 (p ^ j) h1]
    ring
  have hdvd2 : (p ^ j) ^ 2 - 1 ∣ ((p ^ j) ^ 2) ^ γ - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow ((p ^ j) ^ 2) 1 γ
  have hexp : p ^ (2 * j * γ) = ((p ^ j) ^ 2) ^ γ := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [hexp]
  exact dvd_trans hdvd1 hdvd2

private lemma mulChar_eval_subfield_eq_one {K₀ : Type*} [Field K₀] [Fintype K₀]
    {p j k : ℕ} [Fact p.Prime] (hj : 0 < j) (hk_pos : 0 < k)
    (hcardK : Fintype.card K₀ = p ^ (2 * j)) (hk_dvd : k ∣ p ^ j + 1)
    {ψ₀ : MulChar K₀ ℂ} (hψ₀ : ψ₀ ^ k = 1) {u : K₀ˣ} (hu : (u : K₀) ^ (p ^ j) = u) :
    ψ₀ u = 1 := by
  classical
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hpj_gt : 1 < p ^ j := Nat.one_lt_pow hj.ne' hp_gt
  have hu_pow : u ^ (p ^ j - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply mul_right_cancel₀ u.ne_zero
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hpj_gt.le, hu]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K₀ˣ)
  have hord_g : orderOf g = p ^ (2 * j) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hcardK]
  obtain ⟨m, rfl⟩ := exists_nat_pow_eq_of_isCyclic g hg u
  have hm_pow : g ^ (m * (p ^ j - 1)) = 1 := by rwa [← pow_mul] at hu_pow
  have hdvd_M : p ^ (2 * j) - 1 ∣ m * (p ^ j - 1) := by
    rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one hm_pow
  have hM_fac : p ^ (2 * j) - 1 = (p ^ j + 1) * (p ^ j - 1) := by
    zify [hpj_gt.le, Nat.one_le_pow (2 * j) p (by omega)]
    rw [show 2 * j = j * 2 by ring, pow_mul]
    ring
  rw [hM_fac] at hdvd_M
  have hdvd_km : k ∣ m :=
    dvd_trans hk_dvd (Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt hpj_gt) hdvd_M)
  rcases hdvd_km with ⟨t, rfl⟩
  rw [Units.val_pow_eq_pow_val, map_pow, pow_mul]
  have hgk : ψ₀ (g : K₀) ^ k = 1 := by
    rw [← ψ₀.pow_apply' hk_pos.ne', hψ₀, MulChar.one_apply (Units.isUnit g)]
  rw [hgk, one_pow]

private lemma eval_mulChar_traceKer {K₀ : Type*} [Field K₀] [Fintype K₀]
    {p j k : ℕ} [Fact p.Prime] [CharP K₀ p] (hj : 0 < j) (hk_pos : 0 < k)
    (hcardK : Fintype.card K₀ = p ^ (2 * j)) (hk_dvd : k ∣ p ^ j + 1)
    {ψ₀ : MulChar K₀ ℂ} (hψ₀_ord : orderOf ψ₀ = k) {z₀ : K₀} (hz₀ : z₀ ≠ 0)
    (hz₀_pow : z₀ ^ (p ^ j - 1) = -1) :
    ψ₀ z₀ = if Odd p ∧ Odd ((p ^ j + 1) / k) then -1 else 1 := by
  classical
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hpj_gt : 1 < p ^ j := Nat.one_lt_pow hj.ne' hp_gt
  have hψ₀_pow : ψ₀ ^ k = 1 := hψ₀_ord ▸ pow_orderOf_eq_one ψ₀
  by_cases hp2 : p = 2
  · have hnot : ¬ (Odd p ∧ Odd ((p ^ j + 1) / k)) :=
      fun h ↦ (Nat.not_odd_iff_even.mpr (hp2 ▸ even_two)) h.1
    simp only [hnot, ↓reduceIte]
    have _ : CharP K₀ 2 := hp2 ▸ ‹CharP K₀ p›
    have hneg1 : (-1 : K₀) = 1 :=
      neg_eq_iff_add_eq_zero.mpr
        (by rw [one_add_one_eq_two, ← Nat.cast_two, CharP.cast_eq_zero K₀ 2])
    rw [hneg1] at hz₀_pow
    have hz_fix : z₀ ^ (p ^ j) = z₀ := by
      conv_lhs => rw [← Nat.sub_add_cancel hpj_gt.le, pow_succ, hz₀_pow, one_mul]
    exact mulChar_eval_subfield_eq_one hj hk_pos hcardK hk_dvd hψ₀_pow (u := Units.mk0 z₀ hz₀)
      hz_fix
  · have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    have hpj1_even : Even (p ^ j + 1) := hp_odd.pow.add_one
    have hK_odd : Odd (Fintype.card K₀) := by rw [hcardK]; exact hp_odd.pow
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K₀ˣ)
    have hord_g : orderOf g = p ^ (2 * j) - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, hcardK]
    have hM_fac : p ^ (2 * j) - 1 = (p ^ j + 1) * (p ^ j - 1) := by
      zify [hpj_gt.le, Nat.one_le_pow (2 * j) p (by omega)]
      rw [show 2 * j = j * 2 by ring, pow_mul]
      ring
    have hneg1_eq : (-1 : K₀ˣ) = g ^ ((p ^ (2 * j) - 1) / 2) := by
      rw [← hcardK]
      exact neg_one_eq_generator_pow_half hK_odd g hg
    obtain ⟨m, hm⟩ := exists_nat_pow_eq_of_isCyclic g hg (Units.mk0 z₀ hz₀)
    have hm_pow : g ^ (m * (p ^ j - 1)) = g ^ ((p ^ (2 * j) - 1) / 2) := by
      rw [pow_mul, hm, ← hneg1_eq]
      exact Units.ext (by simpa using hz₀_pow)
    have hhalf_fac : (p ^ (2 * j) - 1) / 2 = ((p ^ j + 1) / 2) * (p ^ j - 1) := by
      obtain ⟨s, hs⟩ := hpj1_even
      rw [hM_fac, hs, ← two_mul, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [← hord_g] at hm_pow
    have hmod_mul := pow_eq_pow_iff_modEq.mp hm_pow
    rw [hord_g, hhalf_fac, hM_fac] at hmod_mul
    have hmod_pj1 : m ≡ (p ^ j + 1) / 2 [MOD p ^ j + 1] := by
      rw [Nat.ModEq] at hmod_mul ⊢
      have hdvd_int : (((p ^ j + 1) * (p ^ j - 1) : ℕ) : ℤ) ∣
          ((m : ℤ) - ((p ^ j + 1) / 2 : ℕ)) * (p ^ j - 1 : ℕ) := by
        have hdiff : ((m * (p ^ j - 1) : ℕ) : ℤ) - (((p ^ j + 1) / 2 * (p ^ j - 1) : ℕ) : ℤ) =
            ((m : ℤ) - ((p ^ j + 1) / 2 : ℕ)) * (p ^ j - 1 : ℕ) := by
          push_cast; ring
        rw [← hdiff]
        exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_mul.symm)
      have hdvd_p : ((p ^ j + 1 : ℕ) : ℤ) ∣ (m : ℤ) - ((p ^ j + 1) / 2 : ℕ) := by
        rw [Nat.cast_mul] at hdvd_int
        exact Int.dvd_of_mul_dvd_mul_right (by omega : ((p ^ j - 1 : ℕ) : ℤ) ≠ 0) hdvd_int
      exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd_p)).symm
    have hmod_k : m ≡ (p ^ j + 1) / 2 [MOD k] := hmod_pj1.of_dvd hk_dvd
    have hg_prim : IsPrimitiveElem g := by
      rw [isPrimitiveElem_iff, Subgroup.eq_top_iff']; exact hg
    set w : ℂ := ψ₀ (g : K₀)
    have hw : IsPrimitiveRoot w k := isPrimitiveRoot_mulChar_eval hg_prim hψ₀_ord
    have hψz : ψ₀ z₀ = w ^ ((p ^ j + 1) / 2) := by
      have hz_eq : z₀ = ((g ^ m : K₀ˣ) : K₀) := congrArg Units.val hm.symm
      rw [hz_eq, Units.val_pow_eq_pow_val, map_pow, show ψ₀ (g : K₀) = w from rfl,
        pow_mod_eq_pow hw.pow_eq_one m, pow_mod_eq_pow hw.pow_eq_one ((p ^ j + 1) / 2), hmod_k]
    rw [hψz]
    set t := (p ^ j + 1) / k
    have hkt : k * t = p ^ j + 1 := Nat.mul_div_cancel' hk_dvd
    rcases Nat.even_or_odd t with ht_even | ht_odd
    · have hnot : ¬ (Odd p ∧ Odd t) := fun h ↦ (Nat.not_odd_iff_even.mpr ht_even) h.2
      simp only [hnot, ↓reduceIte]
      obtain ⟨s, hs⟩ := ht_even
      have hkt' : p ^ j + 1 = 2 * (k * s) := by rw [← hkt, hs]; ring
      rw [hkt', Nat.mul_div_cancel_left _ (by norm_num), pow_mul, hw.pow_eq_one, one_pow]
    · simp only [hp_odd, ht_odd, and_self, ↓reduceIte]
      have hk_even : Even k := by
        by_contra hk_odd
        have hkt_odd : Odd (k * t) := (Nat.not_even_iff_odd.mp hk_odd).mul ht_odd
        rw [hkt] at hkt_odd
        exact (Nat.not_odd_iff_even.mpr hpj1_even) hkt_odd
      obtain ⟨u, hu⟩ := hk_even
      obtain ⟨s, hs⟩ := ht_odd
      have hkt' : p ^ j + 1 = 2 * (k * s + u) := by rw [← hkt, hs, hu]; ring
      rw [hkt', Nat.mul_div_cancel_left _ (by norm_num), pow_add, pow_mul, hw.pow_eq_one,
        one_pow, one_mul, show u = k / 2 by omega]
      exact isPrimitiveRoot_pow_half_eq_neg_one hw ⟨u, hu⟩ hk_pos

private lemma gaussSum_base_semiprimitive {K₀ : Type*} [Field K₀] [Fintype K₀]
    {p j k : ℕ} [Fact p.Prime] [CharP K₀ p] (hj : 0 < j) (hk_pos : 0 < k)
    (hcardK : Fintype.card K₀ = p ^ (2 * j)) (hk_dvd : k ∣ p ^ j + 1)
    [Algebra (ZMod p) K₀] (F₀ : IntermediateField (ZMod p) K₀)
    (hcardF : Nat.card F₀ = p ^ j) (hfinrank : Module.finrank F₀ K₀ = 2)
    {ψ₀ : MulChar K₀ ℂ} (hψ₀_ord : orderOf ψ₀ = k) :
    ∃ ε : ℂ, ε = (if Odd p ∧ Odd ((p ^ j + 1) / k) then -1 else 1) ∧
      ∀ r ∈ Finset.Ico 1 k,
        gaussSum (ψ₀ ^ r) (FiniteField.traceAddChar p K₀) = (p : ℂ) ^ j * ε ^ r := by
  classical
  have hp : p.Prime := Fact.out
  have hpj_gt : 1 < p ^ j := Nat.one_lt_pow hj.ne' hp.one_lt
  have _ : Finite K₀ := Finite.of_fintype K₀
  have _ : Finite F₀ := Subtype.finite
  have _ : Fintype F₀ := Fintype.ofFinite F₀
  have _ : DecidableEq F₀ := Classical.decEq F₀
  have _ : CharP F₀ p := charP_of_injective_algebraMap (algebraMap (ZMod p) F₀).injective p
  have _ : FiniteDimensional F₀ K₀ := Module.Finite.of_finite
  have hF_card : Fintype.card F₀ = p ^ j := by rw [Fintype.card_eq_nat_card, hcardF]
  have hker_card : Nat.card (LinearMap.ker (Algebra.trace F₀ K₀)) = p ^ j := by
    rw [FiniteField.natCard_ker_trace, hfinrank, hcardF]
    simp
  have _ : Finite (LinearMap.ker (Algebra.trace F₀ K₀)) := Subtype.finite
  have _ : Nontrivial (LinearMap.ker (Algebra.trace F₀ K₀)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨z₀, hz₀_mem⟩, hz₀_ne⟩ := exists_ne (0 : LinearMap.ker (Algebra.trace F₀ K₀))
  have hz₀_ne0 : z₀ ≠ 0 := fun h0 ↦ hz₀_ne (Subtype.ext h0)
  have hz₀_tr : Algebra.trace F₀ K₀ z₀ = 0 := LinearMap.mem_ker.mp hz₀_mem
  have hz₀_alg : algebraMap F₀ K₀ (Algebra.trace F₀ K₀ z₀) = z₀ + z₀ ^ (p ^ j) := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow F₀ K₀ z₀, hfinrank, hcardF,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, pow_one]
  rw [hz₀_tr, map_zero] at hz₀_alg
  have hz₀_pow : z₀ ^ (p ^ j - 1) = -1 := by
    apply mul_right_cancel₀ hz₀_ne0
    rw [← pow_succ, Nat.sub_add_cancel hpj_gt.le,
      eq_neg_of_add_eq_zero_right hz₀_alg.symm, neg_one_mul]
  have hF_ker : ∀ c : F₀ˣ, ψ₀ (algebraMap F₀ K₀ (c : F₀)) = 1 := fun c ↦ by
    have hmap_fix : (algebraMap F₀ K₀ (c : F₀)) ^ (p ^ j) = algebraMap F₀ K₀ (c : F₀) := by
      rw [← map_pow, ← hF_card, FiniteField.pow_card]
    exact mulChar_eval_subfield_eq_one hj hk_pos hcardK hk_dvd
      (hψ₀_ord ▸ pow_orderOf_eq_one ψ₀) (u := Units.map (algebraMap F₀ K₀).toMonoidHom c) hmap_fix
  refine ⟨ψ₀ z₀, eval_mulChar_traceKer hj hk_pos hcardK hk_dvd hψ₀_ord hz₀_ne0 hz₀_pow,
    fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := (Finset.mem_Ico.mp hr).1
  have hr_lt : r < k := (Finset.mem_Ico.mp hr).2
  have hχ_ne : ψ₀ ^ r ≠ 1 := fun h1 ↦ by
    have hdvd : k ∣ r := by rw [← hψ₀_ord]; exact orderOf_dvd_of_pow_eq_one h1
    exact absurd (Nat.le_of_dvd hr_pos hdvd) (not_le.mpr hr_lt)
  set χ : MulChar K₀ ℂ := ψ₀ ^ r
  have hχ_F : ∀ c : F₀ˣ, χ (algebraMap F₀ K₀ (c : F₀)) = 1 := fun c ↦ by
    dsimp [χ]
    rw [ψ₀.pow_apply' hr_pos.ne']
    exact (congrArg (· ^ r) (hF_ker c)).trans (one_pow r)
  have htrace_comp : ∀ c : F₀, ∀ x : K₀,
      FiniteField.traceAddChar p K₀ (algebraMap F₀ K₀ c * x) =
        FiniteField.traceAddChar p F₀ (c * Algebra.trace F₀ K₀ x) := fun c x ↦ by
    rw [FiniteField.traceAddChar_apply, FiniteField.traceAddChar_apply]
    have htr : Algebra.trace (ZMod p) K₀ (algebraMap F₀ K₀ c * x) =
        Algebra.trace (ZMod p) F₀ (c * Algebra.trace F₀ K₀ x) := by
      rw [← Algebra.smul_def c x, ← Algebra.trace_trace (R := ZMod p) (S := F₀) (T := K₀),
        LinearMap.map_smul, smul_eq_mul]
    have hK : ZMod.algebra K₀ p = ‹Algebra (ZMod p) K₀› := Subsingleton.elim _ _
    have hF : ZMod.algebra F₀ p = inferInstanceAs (Algebra (ZMod p) F₀) :=
      Subsingleton.elim _ _
    rw [hK, hF, htr]
  have hsum_c : ((p ^ j - 1 : ℕ) : ℂ) * gaussSum χ (FiniteField.traceAddChar p K₀) =
      ∑ x : K₀, χ x *
        ∑ c : F₀ˣ, FiniteField.traceAddChar p F₀ ((c : F₀) * Algebra.trace F₀ K₀ x) := by
    have hcard_u : Fintype.card F₀ˣ = p ^ j - 1 := by rw [Fintype.card_units, hF_card]
    have havg : ∀ c : F₀ˣ,
        ∑ x : K₀, χ x * FiniteField.traceAddChar p K₀ (algebraMap F₀ K₀ (c : F₀) * x) =
          gaussSum χ (FiniteField.traceAddChar p K₀) := fun c ↦ by
      let e : K₀ ≃ K₀ := (Units.map (algebraMap F₀ K₀).toMonoidHom c).mulLeft
      exact Fintype.sum_equiv e
        (fun x ↦ χ x * FiniteField.traceAddChar p K₀ (algebraMap F₀ K₀ (c : F₀) * x))
        (fun y ↦ χ y * FiniteField.traceAddChar p K₀ y) fun x ↦ by
        have he : e x = algebraMap F₀ K₀ (c : F₀) * x := by simp [e]
        have hχx : χ (algebraMap F₀ K₀ (c : F₀) * x) = χ x := by
          rw [map_mul, hχ_F c, one_mul]
        rw [he, hχx]
    calc ((p ^ j - 1 : ℕ) : ℂ) * gaussSum χ (FiniteField.traceAddChar p K₀)
        = ∑ _ : F₀ˣ, gaussSum χ (FiniteField.traceAddChar p K₀) := by
            rw [Finset.sum_const, Finset.card_univ, hcard_u, nsmul_eq_mul]
      _ = ∑ c : F₀ˣ, ∑ x : K₀,
            χ x * FiniteField.traceAddChar p K₀ (algebraMap F₀ K₀ (c : F₀) * x) :=
            Finset.sum_congr rfl fun c _ ↦ (havg c).symm
      _ = ∑ x : K₀, ∑ c : F₀ˣ,
            χ x * FiniteField.traceAddChar p F₀ ((c : F₀) * Algebra.trace F₀ K₀ x) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦
              Finset.sum_congr rfl fun c _ ↦ by rw [htrace_comp (c : F₀) x]
      _ = ∑ x : K₀, χ x *
            ∑ c : F₀ˣ, FiniteField.traceAddChar p F₀ ((c : F₀) * Algebra.trace F₀ K₀ x) :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  have hinner_c : ∀ x : K₀,
      ∑ c : F₀ˣ, FiniteField.traceAddChar p F₀ ((c : F₀) * Algebra.trace F₀ K₀ x) =
        (if Algebra.trace F₀ K₀ x = 0 then (p : ℂ) ^ j else 0) - 1 := fun x ↦ by
    have hsum := FiniteField.sum_units_traceAddChar_mul p (Algebra.trace F₀ K₀ x)
    simp_rw [mul_comm (Algebra.trace F₀ K₀ x)] at hsum
    rw [hsum, hF_card]
    split_ifs <;> simp
  simp_rw [hinner_c, mul_sub, mul_one, Finset.sum_sub_distrib,
    MulChar.sum_eq_zero_of_ne_one hχ_ne, sub_zero] at hsum_c
  let S : Finset K₀ := Finset.univ.filter fun x ↦ x ≠ 0 ∧ Algebra.trace F₀ K₀ x = 0
  have hinj : Function.Injective (fun c : F₀ˣ ↦ algebraMap F₀ K₀ (c : F₀) * z₀) :=
    fun _ _ heq ↦ Units.ext ((algebraMap F₀ K₀).injective (mul_right_cancel₀ hz₀_ne0 heq))
  have hS_eq : S = Finset.univ.image (fun c : F₀ˣ ↦ algebraMap F₀ K₀ (c : F₀) * z₀) := by
    have hsub : Finset.univ.image (fun c : F₀ˣ ↦ algebraMap F₀ K₀ (c : F₀) * z₀) ⊆ S := by
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero
        (fun h0 ↦ c.ne_zero ((map_eq_zero_iff _ (algebraMap F₀ K₀).injective).mp h0))
        hz₀_ne0, ?_⟩
      rw [← Algebra.smul_def (c : F₀) z₀, LinearMap.map_smul, hz₀_tr, smul_zero]
    have hcard_S : S.card = p ^ j - 1 := by
      let equiv : ↥(Finset.univ.filter fun x : K₀ ↦ Algebra.trace F₀ K₀ x = 0) ≃
          LinearMap.ker (Algebra.trace F₀ K₀) :=
        ⟨fun ⟨x, hx⟩ ↦ ⟨x, LinearMap.mem_ker.mpr (Finset.mem_filter.mp hx).2⟩,
         fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_ker.mp hx⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hfilt_card : (Finset.univ.filter (fun x : K₀ ↦ Algebra.trace F₀ K₀ x = 0)).card =
          p ^ j := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr equiv, hker_card]
      have hS_erase : S = (Finset.univ.filter fun x : K₀ ↦ Algebra.trace F₀ K₀ x = 0).erase 0 := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      rw [hS_erase, Finset.card_erase_of_mem (by simp), hfilt_card]
    have himg_card : (Finset.univ.image (fun c : F₀ˣ ↦ algebraMap F₀ K₀ (c : F₀) * z₀)).card =
        p ^ j - 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_units, hF_card]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_S, himg_card])).symm
  have hsum_filt : ∑ x : K₀, χ x * (if Algebra.trace F₀ K₀ x = 0 then (p : ℂ) ^ j else 0) =
      ((p ^ j - 1 : ℕ) : ℂ) * ((p : ℂ) ^ j * ψ₀ z₀ ^ r) := by
    have hrew : ∀ x : K₀, χ x * (if Algebra.trace F₀ K₀ x = 0 then (p : ℂ) ^ j else 0) =
        if x ≠ 0 ∧ Algebra.trace F₀ K₀ x = 0 then χ x * (p : ℂ) ^ j else 0 := fun x ↦ by
      by_cases hx0 : x = 0 <;> by_cases htr : Algebra.trace F₀ K₀ x = 0 <;>
        simp [hx0, htr, MulChar.map_zero]
    simp_rw [hrew]
    rw [← Finset.sum_filter,
      show (Finset.univ.filter fun x : K₀ ↦ x ≠ 0 ∧ Algebra.trace F₀ K₀ x = 0) = S from rfl,
      hS_eq, Finset.sum_image (fun c₁ _ c₂ _ h ↦ hinj h)]
    have hconst : ∑ c : F₀ˣ, χ (algebraMap F₀ K₀ (c : F₀) * z₀) * (p : ℂ) ^ j =
        ∑ _ : F₀ˣ, (p : ℂ) ^ j * ψ₀ z₀ ^ r := Finset.sum_congr rfl fun c _ ↦ by
      rw [map_mul, hχ_F c, one_mul, ψ₀.pow_apply' hr_pos.ne' z₀, mul_comm]
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_units, hF_card, nsmul_eq_mul]
  rw [hsum_filt] at hsum_c
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hpj_gt).ne') hsum_c

/-- **Semi-primitive Gaussian periods** ( (4)): if `0 < k`, `0 < j`,
`k ∣ p ^ j + 1`, and `Fintype.card FQ = p ^ (2 * j * γ)` (which automatically forces `0 < γ`),
then:
- when `γ`, `p`, and `(p ^ j + 1) / k` are all odd, `η_{k/2} = ((k - 1) √Q - 1) / k` and
  `η_i = -(√Q + 1) / k` for `i % k ≠ k / 2`;
- otherwise, `η_0 = ((-1)^(γ + 1) (k - 1) √Q - 1) / k` and
  `η_i = ((-1)^γ √Q - 1) / k` for `i % k ≠ 0`. -/
theorem gaussianPeriod_semiprimitive (p : ℕ) [NeZero p] {FQ : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] {k j γ : ℕ} (hk_pos : 0 < k) (hj : 0 < j)
    (hk_dvd : k ∣ p ^ j + 1) (hcard : Fintype.card FQ = p ^ (2 * j * γ))
    {α : FQˣ} (hα : IsPrimitiveElem α) :
    (Odd γ ∧ Odd p ∧ Odd ((p ^ j + 1) / k) →
      gaussianPeriod p FQ k α (k / 2) =
        (((k : ℂ) - 1) * (Real.sqrt (Fintype.card FQ) : ℂ) - 1) / (k : ℂ) ∧
      ∀ i : ℕ, i % k ≠ k / 2 →
        gaussianPeriod p FQ k α i = -((Real.sqrt (Fintype.card FQ) : ℂ) + 1) / (k : ℂ)) ∧
    (¬ (Odd γ ∧ Odd p ∧ Odd ((p ^ j + 1) / k)) →
      gaussianPeriod p FQ k α 0 =
        ((-1 : ℂ) ^ (γ + 1) * ((k : ℂ) - 1) * (Real.sqrt (Fintype.card FQ) : ℂ) - 1) /
          (k : ℂ) ∧
      ∀ i : ℕ, i % k ≠ 0 →
        gaussianPeriod p FQ k α i =
          ((-1 : ℂ) ^ γ * (Real.sqrt (Fintype.card FQ) : ℂ) - 1) / (k : ℂ)) := by
  have hp : p.Prime := CharP.char_is_prime FQ p
  have _ : Fact p.Prime := ⟨hp⟩
  have hk_Q : k ∣ Fintype.card FQ - 1 := by
    rw [hcard]; exact dvd_trans hk_dvd (pow_add_one_dvd_pow_sub_one hp.pos)
  let _ := ZMod.algebra FQ p
  have hfin_FQ : Module.finrank (ZMod p) FQ = 2 * j * γ := by
    have hpow := FiniteField.pow_finrank_eq_card p FQ
    rw [hcard] at hpow
    exact Nat.pow_right_injective hp.one_lt hpow
  let K₀ : IntermediateField (ZMod p) FQ := IntermediateField.frobeniusPow (ZMod p) FQ (2 * j)
  have h2j_dvd : 2 * j ∣ Module.finrank (ZMod p) FQ := by
    rw [hfin_FQ]; exact dvd_mul_right (2 * j) γ
  have hfin_K₀ : Module.finrank (ZMod p) K₀ = 2 * j :=
    IntermediateField.finrank_frobeniusPow_of_dvd h2j_dvd
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let _ : DecidableEq K₀ := Classical.decEq K₀
  have hcard_K₀ : Fintype.card K₀ = p ^ (2 * j) := by
    rw [Fintype.card_eq_nat_card, IntermediateField.natCard_frobeniusPow_of_dvd h2j_dvd,
      Nat.card_zmod]
  have _ : CharP K₀ p := charP_of_injective_algebraMap (algebraMap (ZMod p) K₀).injective p
  have _ : FiniteDimensional (ZMod p) K₀ := Module.Finite.of_finite
  have _ : FiniteDimensional K₀ FQ := Module.Finite.of_finite
  have hfin_K₀_FQ : Module.finrank K₀ FQ = γ := by
    have hmul := Module.finrank_mul_finrank (ZMod p) K₀ FQ
    rw [hfin_K₀, hfin_FQ] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * j) hmul
  let F₀ : IntermediateField (ZMod p) K₀ := IntermediateField.frobeniusPow (ZMod p) K₀ j
  have hj_dvd : j ∣ Module.finrank (ZMod p) K₀ := by rw [hfin_K₀]; exact dvd_mul_left j 2
  have hcard_F₀_nat : Nat.card F₀ = p ^ j := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hj_dvd, Nat.card_zmod]
  have _ : Finite F₀ := Subtype.finite
  have _ : FiniteDimensional (ZMod p) F₀ := Module.Finite.of_finite
  have _ : FiniteDimensional F₀ K₀ := Module.Finite.of_finite
  have hfin_F₀_K₀ : Module.finrank F₀ K₀ = 2 := by
    have hmul := Module.finrank_mul_finrank (ZMod p) F₀ K₀
    rw [IntermediateField.finrank_frobeniusPow_of_dvd hj_dvd, hfin_K₀] at hmul
    exact Nat.eq_of_mul_eq_mul_left hj (hmul.trans (mul_comm 2 j))
  have hk_K₀ : k ∣ Fintype.card K₀ - 1 := by
    rw [hcard_K₀]
    simpa [mul_one] using dvd_trans hk_dvd (pow_add_one_dvd_pow_sub_one (γ := 1) hp.pos)
  obtain ⟨ψ₀, hψ₀_ord⟩ :=
    MulChar.exists_mulChar_orderOf K₀ hk_K₀ (Complex.isPrimitiveRoot_exp k hk_pos.ne')
  set ψ : MulChar FQ ℂ := ψ₀.normLift FQ
  have hψ_ord : orderOf ψ = k := by rw [MulChar.orderOf_normLift, hψ₀_ord]
  obtain ⟨ε, hε_eq, hgs_K₀⟩ :=
    gaussSum_base_semiprimitive hj hk_pos hcard_K₀ hk_dvd F₀ hcard_F₀_nat hfin_F₀_K₀ hψ₀_ord
  have hsqrtQ : (Real.sqrt (Fintype.card FQ) : ℂ) = (p : ℂ) ^ (j * γ) := by
    rw [hcard, Nat.cast_pow]
    have hsq : ((p : ℝ) ^ (2 * j * γ)) = ((p : ℝ) ^ (j * γ)) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    rw [hsq, Real.sqrt_sq (by positivity), Complex.ofReal_pow, Complex.ofReal_natCast]
  have hgs_FQ : ∀ r ∈ Finset.Ico 1 k,
      gaussSum (ψ ^ r) (FiniteField.traceAddChar p FQ) =
        (-1 : ℂ) ^ (γ + 1) * (Real.sqrt (Fintype.card FQ) : ℂ) * (ε ^ γ) ^ r := by
    intro r hr
    have htr_FQ : FiniteField.traceAddChar p FQ = (FiniteField.traceAddChar p K₀).traceLift FQ := by
      rw [← AddChar.FiniteField.stdAddChar_eq_traceAddChar FQ p,
        ← AddChar.FiniteField.stdAddChar_eq_traceAddChar K₀ p,
        AddChar.FiniteField.traceLift_stdAddChar]
    have hdh := MulChar.neg_gaussSum_normLift_traceLift (E := FQ) (χ := ψ₀ ^ r)
      (ψ := FiniteField.traceAddChar p K₀) (Or.inr (FiniteField.traceAddChar_ne_one p K₀))
    rw [MulChar.normLift_pow FQ ψ₀ r, ← htr_FQ, hfin_K₀_FQ] at hdh
    have hneg_eq : gaussSum (ψ ^ r) (FiniteField.traceAddChar p FQ) =
        -((-gaussSum (ψ₀ ^ r) (FiniteField.traceAddChar p K₀)) ^ γ) :=
      neg_eq_iff_eq_neg.mp hdh
    rw [hneg_eq, hgs_K₀ r hr, neg_mul_eq_neg_mul, mul_pow, neg_eq_neg_one_mul ((p : ℂ) ^ j),
      mul_pow, ← pow_mul, ← pow_mul, ← hsqrtQ, pow_succ, mul_comm r γ, pow_mul]
    ring
  set ζ : ℂ := ψ (α : FQ)
  have hζ : IsPrimitiveRoot ζ k := isPrimitiveRoot_mulChar_eval hα hψ_ord
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hk_pos.ne'
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  constructor
  · rintro ⟨hγ_odd, hp_odd, ht_odd⟩
    have hε_neg : ε = -1 := by rw [hε_eq]; simp [hp_odd, ht_odd]
    have hγ1_even : Even (γ + 1) := hγ_odd.add_one
    have hk_even : Even k := by
      have hpj1_even : Even (p ^ j + 1) := hp_odd.pow.add_one
      have hkt : k * ((p ^ j + 1) / k) = p ^ j + 1 := Nat.mul_div_cancel' hk_dvd
      by_contra hk_odd
      have hkt_odd : Odd (k * ((p ^ j + 1) / k)) :=
        (Nat.not_even_iff_odd.mp hk_odd).mul ht_odd
      rw [hkt] at hkt_odd
      exact (Nat.not_odd_iff_even.mpr hpj1_even) hkt_odd
    obtain ⟨u, hu⟩ := hk_even
    have hk2_lt : k / 2 < k := by omega
    have hζ_half : ζ ^ (k / 2) = -1 := isPrimitiveRoot_pow_half_eq_neg_one hζ ⟨u, hu⟩ hk_pos
    have hdft_val : ∀ i : ℕ, (k : ℂ) * gaussianPeriod p FQ k α i =
        -1 + (Real.sqrt (Fintype.card FQ) : ℂ) *
          ∑ r ∈ Finset.Ico 1 k, (ζ⁻¹ ^ i * ζ ^ (k / 2)) ^ r := fun i ↦ by
      rw [gaussianPeriod_eq_dft_gaussSum p hk_pos hα hk_Q hψ_ord i, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hgs_FQ r hr, hε_neg, hγ_odd.neg_one_pow, hγ1_even.neg_one_pow, one_mul, ← hζ_half,
        pow_mul, mul_pow]
      dsimp [ζ]
      ring
    constructor
    · have h1 : ζ⁻¹ ^ (k / 2) * ζ ^ (k / 2) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
      have hd := hdft_val (k / 2)
      simp only [h1, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hd
      rw [Nat.cast_sub hk_pos, Nat.cast_one] at hd
      exact eq_div_of_mul_eq hk_ne (by linear_combination hd)
    · intro i hi
      set w : ℂ := ζ⁻¹ ^ i * ζ ^ (k / 2)
      have hw_pow : w ^ k = 1 := by
        rw [mul_pow, ← pow_mul, mul_comm i k, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow,
          ← pow_mul, mul_comm (k / 2) k, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
      have hw_ne : w ≠ 1 := fun h1 ↦ by
        have hzeq : ζ ^ (k / 2) = ζ ^ (i % k) := by
          rw [← pow_mod_eq_pow hζ.pow_eq_one i]
          calc ζ ^ (k / 2) = ζ ^ i * w := by
                dsimp [w]
                rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, one_mul]
            _ = ζ ^ i := by rw [h1, mul_one]
        exact hi (hζ.pow_inj (Nat.mod_lt i hk_pos) hk2_lt hzeq.symm)
      have hd := hdft_val i
      rw [sum_Ico_one_pow_eq_neg_one hk_pos hw_pow hw_ne] at hd
      exact eq_div_of_mul_eq hk_ne (by linear_combination hd)
  · intro hnot
    have hε_γ : ε ^ γ = 1 := by
      rw [hε_eq]
      split_ifs with hcond
      · have hγ_even : Even γ := by
          by_contra hγ_odd
          exact hnot ⟨Nat.not_even_iff_odd.mp hγ_odd, hcond.1, hcond.2⟩
        exact hγ_even.neg_one_pow
      · exact one_pow γ
    have hdft_val : ∀ i : ℕ, (k : ℂ) * gaussianPeriod p FQ k α i =
        -1 + (-1 : ℂ) ^ (γ + 1) * (Real.sqrt (Fintype.card FQ) : ℂ) *
          ∑ r ∈ Finset.Ico 1 k, (ζ⁻¹ ^ i) ^ r := fun i ↦ by
      rw [gaussianPeriod_eq_dft_gaussSum p hk_pos hα hk_Q hψ_ord i, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hgs_FQ r hr, hε_γ, one_pow, mul_one, ← pow_mul]
      ring
    constructor
    · have hd := hdft_val 0
      simp only [pow_zero, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hd
      rw [Nat.cast_sub hk_pos, Nat.cast_one] at hd
      exact eq_div_of_mul_eq hk_ne (by linear_combination hd)
    · intro i hi
      set w : ℂ := ζ⁻¹ ^ i
      have hw_pow : w ^ k = 1 := by
        rw [← pow_mul, mul_comm i k, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow]
      have hw_ne : w ≠ 1 := fun h1 ↦ by
        have hzeq : ζ ^ (i % k) = ζ ^ 0 := by
          rw [← pow_mod_eq_pow hζ.pow_eq_one i, pow_zero]
          calc ζ ^ i = ζ ^ i * w := by rw [h1, mul_one]
            _ = (ζ * ζ⁻¹) ^ i := by dsimp [w]; rw [← mul_pow]
            _ = 1 := by rw [mul_inv_cancel₀ hζ0, one_pow]
        exact hi (hζ.pow_inj (Nat.mod_lt i hk_pos) hk_pos hzeq)
      have hd := hdft_val i
      rw [sum_Ico_one_pow_eq_neg_one hk_pos hw_pow hw_ne, pow_succ (-1 : ℂ) γ] at hd
      exact eq_div_of_mul_eq hk_ne (by linear_combination hd)

end SemiPrimitive

section LemmaOneThreeFour

private lemma even_of_dvd_pow_sub_one_mod {p e k : ℕ} (hk_dvd : k ∣ p ^ e - 1)
    (hp : p % k = k - 1) (hk2 : 2 < k) : Even e := by
  have hp_pos : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    rw [hp0, Nat.zero_mod] at hp
    omega
  have hzmod : (p : ZMod k) = -1 := by
    have h1 : (p : ZMod k) = ((k - 1 : ℕ) : ZMod k) := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, hp, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hpow1 : (p : ZMod k) ^ e = 1 := by
    have h0 : ((p ^ e - 1 : ℕ) : ZMod k) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hk_dvd
    rw [Nat.cast_sub (Nat.one_le_pow e p hp_pos), Nat.cast_one, sub_eq_zero, Nat.cast_pow] at h0
    exact h0
  rw [hzmod] at hpow1
  by_contra hodd
  rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hpow1
  have h20 : ((2 : ℕ) : ZMod k) = 0 := by
    push_cast
    linear_combination -hpow1
  have hle := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 k).mp h20)
  omega

/-- Explicit `k = 3` Gaussian periods ( (2)): when `p % 3 = 2` and `3 ∣ Q - 1`
(`Q = p ^ e`), `e` is automatically even and `η_0, η_1, η_2` are given by `(-1 - I^e 2 √Q)/3`
and `(-1 + I^e √Q)/3`. -/
theorem gaussianPeriod_three (p : ℕ) [NeZero p] {FQ : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] {e : ℕ} (hcard : Fintype.card FQ = p ^ e)
    (hp : p % 3 = 2) (h3 : 3 ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α) :
    Even e ∧
      gaussianPeriod p FQ 3 α 0 =
        (-1 - Complex.I ^ e * 2 * (Real.sqrt (Fintype.card FQ) : ℂ)) / 3 ∧
      gaussianPeriod p FQ 3 α 1 =
        (-1 + Complex.I ^ e * (Real.sqrt (Fintype.card FQ) : ℂ)) / 3 ∧
      gaussianPeriod p FQ 3 α 2 =
        (-1 + Complex.I ^ e * (Real.sqrt (Fintype.card FQ) : ℂ)) / 3 := by
  have he_even : Even e := even_of_dvd_pow_sub_one_mod (hcard ▸ h3) hp (by norm_num)
  set γ := e / 2
  have he_eq : e = 2 * 1 * γ := by obtain ⟨m, hm⟩ := he_even; omega
  have h3_dvd : 3 ∣ p ^ 1 + 1 := by rw [pow_one]; omega
  have hsemi := gaussianPeriod_semiprimitive p (k := 3) (j := 1) (γ := γ)
    (by norm_num) one_pos h3_dvd (he_eq ▸ hcard) hα
  have hnot : ¬ (Odd γ ∧ Odd p ∧ Odd ((p ^ 1 + 1) / 3)) := by
    rintro ⟨_, hp_odd, ht_odd⟩
    have hmul : 3 * ((p ^ 1 + 1) / 3) = p ^ 1 + 1 := Nat.mul_div_cancel' h3_dvd
    have hmul_odd : Odd (3 * ((p ^ 1 + 1) / 3)) := (by decide : Odd 3).mul ht_odd
    rw [hmul] at hmul_odd
    exact (Nat.not_odd_iff_even.mpr hp_odd.pow.add_one) hmul_odd
  obtain ⟨h0, hrest⟩ := hsemi.2 hnot
  have hIe : Complex.I ^ e = (-1 : ℂ) ^ γ := by
    rw [he_eq, show 2 * 1 * γ = 2 * γ by ring, pow_mul, Complex.I_sq]
  have hIe1 : (-1 : ℂ) ^ (γ + 1) = -Complex.I ^ e := by rw [hIe, pow_succ]; ring
  refine ⟨he_even, ?_, ?_, ?_⟩
  · rw [h0, hIe1]; ring
  · rw [hrest 1 (by norm_num), hIe]; ring
  · rw [hrest 2 (by norm_num), hIe]; ring

/-- Repaired `k = 4` Gaussian periods ( (3)): when `p % 4 = 3` and `4 ∣ Q - 1`
(`Q = p ^ e`), `e` is automatically even, and:
- when `p % 8 = 3` and `Odd (e / 2)`, the distinguished value `(3 √Q - 1) / 4` sits at `η_2`
  while `η_0 = η_1 = η_3 = -(√Q + 1) / 4`;
- otherwise, `η_0 = (-1 - I^e 3 √Q) / 4` and `η_1 = η_2 = η_3 = (-1 + I^e √Q) / 4` as in
  `(\ref{4Q2})`.
Consequently `(\ref{4Q2})` holds if and only if `¬ (p % 8 = 3 ∧ Odd (e / 2))`. -/
theorem gaussianPeriod_four_repaired (p : ℕ) [NeZero p] {FQ : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [CharP FQ p] {e : ℕ} (hcard : Fintype.card FQ = p ^ e)
    (hp : p % 4 = 3) (h4 : 4 ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α) :
    Even e ∧
      (p % 8 = 3 ∧ Odd (e / 2) →
        gaussianPeriod p FQ 4 α 2 = (3 * (Real.sqrt (Fintype.card FQ) : ℂ) - 1) / 4 ∧
        gaussianPeriod p FQ 4 α 0 = -((Real.sqrt (Fintype.card FQ) : ℂ) + 1) / 4 ∧
        gaussianPeriod p FQ 4 α 1 = -((Real.sqrt (Fintype.card FQ) : ℂ) + 1) / 4 ∧
        gaussianPeriod p FQ 4 α 3 = -((Real.sqrt (Fintype.card FQ) : ℂ) + 1) / 4) ∧
      (¬ (p % 8 = 3 ∧ Odd (e / 2)) →
        gaussianPeriod p FQ 4 α 0 =
          (-1 - Complex.I ^ e * 3 * (Real.sqrt (Fintype.card FQ) : ℂ)) / 4 ∧
        gaussianPeriod p FQ 4 α 1 =
          (-1 + Complex.I ^ e * (Real.sqrt (Fintype.card FQ) : ℂ)) / 4 ∧
        gaussianPeriod p FQ 4 α 2 =
          (-1 + Complex.I ^ e * (Real.sqrt (Fintype.card FQ) : ℂ)) / 4 ∧
        gaussianPeriod p FQ 4 α 3 =
          (-1 + Complex.I ^ e * (Real.sqrt (Fintype.card FQ) : ℂ)) / 4) ∧
      (gaussianPeriod p FQ 4 α 0 =
          (-1 - Complex.I ^ e * 3 * (Real.sqrt (Fintype.card FQ) : ℂ)) / 4 ↔
        ¬ (p % 8 = 3 ∧ Odd (e / 2))) := by
  have he_even : Even e := even_of_dvd_pow_sub_one_mod (hcard ▸ h4) hp (by norm_num)
  set γ := e / 2
  have he_eq : e = 2 * 1 * γ := by obtain ⟨m, hm⟩ := he_even; omega
  have h4_dvd : 4 ∣ p ^ 1 + 1 := by rw [pow_one]; omega
  have hp_odd : Odd p := ⟨p / 2, by omega⟩
  have hcond_iff : (Odd γ ∧ Odd p ∧ Odd ((p ^ 1 + 1) / 4)) ↔ p % 8 = 3 ∧ Odd (e / 2) := by
    have hodd_iff : Odd ((p ^ 1 + 1) / 4) ↔ p % 8 = 3 := by
      rw [pow_one]
      exact ⟨fun ⟨m, hm⟩ ↦ by omega, fun hp8 ↦ ⟨(p - 3) / 8, by omega⟩⟩
    rw [hodd_iff]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h3, h1⟩, fun ⟨h3, h1⟩ ↦ ⟨h1, hp_odd, h3⟩⟩
  have hsemi := gaussianPeriod_semiprimitive p (k := 4) (j := 1) (γ := γ)
    (by norm_num) one_pos h4_dvd (he_eq ▸ hcard) hα
  have hIe : Complex.I ^ e = (-1 : ℂ) ^ γ := by
    rw [he_eq, show 2 * 1 * γ = 2 * γ by ring, pow_mul, Complex.I_sq]
  have hIe1 : (-1 : ℂ) ^ (γ + 1) = -Complex.I ^ e := by rw [hIe, pow_succ]; ring
  have hbr1 : p % 8 = 3 ∧ Odd (e / 2) →
      gaussianPeriod p FQ 4 α 2 = (3 * (Real.sqrt (Fintype.card FQ) : ℂ) - 1) / 4 ∧
      gaussianPeriod p FQ 4 α 0 = -((Real.sqrt (Fintype.card FQ) : ℂ) + 1) / 4 ∧
      gaussianPeriod p FQ 4 α 1 = -((Real.sqrt (Fintype.card FQ) : ℂ) + 1) / 4 ∧
      gaussianPeriod p FQ 4 α 3 = -((Real.sqrt (Fintype.card FQ) : ℂ) + 1) / 4 := by
    intro hcond
    obtain ⟨h2, hrest⟩ := hsemi.1 (hcond_iff.mpr hcond)
    norm_num at h2
    exact ⟨h2, hrest 0 (by norm_num), hrest 1 (by norm_num), hrest 3 (by norm_num)⟩
  have hbr2 : ¬ (p % 8 = 3 ∧ Odd (e / 2)) →
      gaussianPeriod p FQ 4 α 0 =
        (-1 - Complex.I ^ e * 3 * (Real.sqrt (Fintype.card FQ) : ℂ)) / 4 ∧
      gaussianPeriod p FQ 4 α 1 =
        (-1 + Complex.I ^ e * (Real.sqrt (Fintype.card FQ) : ℂ)) / 4 ∧
      gaussianPeriod p FQ 4 α 2 =
        (-1 + Complex.I ^ e * (Real.sqrt (Fintype.card FQ) : ℂ)) / 4 ∧
      gaussianPeriod p FQ 4 α 3 =
        (-1 + Complex.I ^ e * (Real.sqrt (Fintype.card FQ) : ℂ)) / 4 := by
    intro hnot
    obtain ⟨h0, hrest⟩ := hsemi.2 (fun h ↦ hnot (hcond_iff.mp h))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h0, hIe1]; ring
    · rw [hrest 1 (by norm_num), hIe]; ring
    · rw [hrest 2 (by norm_num), hIe]; ring
    · rw [hrest 3 (by norm_num), hIe]; ring
  refine ⟨he_even, hbr1, hbr2, ⟨fun heq hcond ↦ ?_, fun hnot ↦ (hbr2 hnot).1⟩⟩
  have h0_actual := (hbr1 hcond).2.1
  have hIe_neg : Complex.I ^ e = -1 := by rw [hIe, hcond.2.neg_one_pow]
  rw [h0_actual, hIe_neg] at heq
  have hsq_zero : (Real.sqrt (Fintype.card FQ) : ℂ) = 0 := by linear_combination -heq
  have hcard_pos : (0 : ℝ) < Fintype.card FQ := Nat.cast_pos.mpr Fintype.card_pos
  exact (Real.sqrt_pos.mpr hcard_pos).ne' (Complex.ofReal_eq_zero.mp hsq_zero)

/-- Literal counterexample to `(\ref{4Q2})` ( (3) in `main.tex:377-382`): over
`GaloisField 3 2` (`p = 3`, `e = 2`, `Q = 9`), a primitive element exists, and for every
primitive element `α`, `η_0 = -1` and `η_2 = 2`, contradicting `(-1 - I^2 * 3 * √9) / 4 = 2`. -/
theorem lem1_three_literal_counterexample :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ := Fintype.ofFinite (GaloisField 3 2)
    let _ := Classical.decEq (GaloisField 3 2)
    (∃ α : (GaloisField 3 2)ˣ, IsPrimitiveElem α) ∧
      ∀ α : (GaloisField 3 2)ˣ, IsPrimitiveElem α →
        gaussianPeriod 3 (GaloisField 3 2) 4 α 0 = -1 ∧
        gaussianPeriod 3 (GaloisField 3 2) 4 α 2 = 2 ∧
        gaussianPeriod 3 (GaloisField 3 2) 4 α 0 ≠
          (-1 - Complex.I ^ 2 * 3 * (Real.sqrt (Fintype.card (GaloisField 3 2)) : ℂ)) / 4 := by
  intro _ _ _
  have hcard : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 two_ne_zero]
  have hsqrt9 : Real.sqrt (Fintype.card (GaloisField 3 2)) = 3 := by
    rw [hcard, Nat.cast_pow, show ((3 : ℕ) : ℝ) ^ 2 = (3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨?_, fun α hα ↦ ?_⟩
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 3 2)ˣ)
    exact ⟨α, by rw [isPrimitiveElem_iff, Subgroup.eq_top_iff']; exact hα_gen⟩
  · have h4 : 4 ∣ Fintype.card (GaloisField 3 2) - 1 := by rw [hcard]; norm_num
    obtain ⟨h2, h0, _, _⟩ := (gaussianPeriod_four_repaired 3 hcard (by decide) h4 hα).2.1
      ⟨by decide, by decide⟩
    rw [hsqrt9] at h2 h0
    norm_num at h2 h0
    refine ⟨h0, h2, ?_⟩
    rw [h0, hsqrt9]
    norm_num [Complex.I_sq]

end LemmaOneThreeFour

end Papers.arxiv_2203_11567
