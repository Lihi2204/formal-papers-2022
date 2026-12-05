module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chungan Ji, Dasheng Wei, "On the number of
   certain Galois extensions of local fields", arXiv:2207.06575,
   https://arxiv.org/abs/2207.06575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.Classification
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Papers.arxiv_2207_06575.Notation
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.ProP.SqrtNegTwo
public import TauCeti.NumberTheory.LocalField.WorkedExamples.UnramifiedQuadratic

import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Papers.arxiv_2207_06575.AbelianCount
import Papers.arxiv_2207_06575.AlternatingFourCount
import Papers.arxiv_2207_06575.DegreeThree
import Papers.arxiv_2207_06575.DihedralCount
import Papers.arxiv_2207_06575.EisensteinMassCount
import Papers.arxiv_2207_06575.GaloisClosureCount
import Papers.arxiv_2207_06575.GroupSubgroups
import TauCeti.FieldTheory.IntermediateField.Lift
import TauCeti.NumberTheory.LocalField.NatCastValuation

/-!
# Counting `S₄`-Galois Extensions, Unified Degree-4 Formulas, and Dyadic Counterexample

This module completes the enumeration of degree-`4` Galois closure classes over `p`-adic local
fields from Chungan Ji and Dasheng Wei, "On the number of certain Galois extensions of local
fields" (`arXiv:2207.06575v1`, Sections 1 and 4):

* Exact count `ν(F, S₄)` over any finite extension `F / ℚ_[2]` by combining the quartic extension
  count `|M(4)| = 16 * q ^ (3 * e) - 4 * q ^ (2 * e) - 5`, the abelian quartic count `|Ab(4)|`,
  the dihedral count `ν(F, D₈)`, the Galois-closure fiber identity
  `|M(4)| = |Ab(4)| + 4 * ν(F, D₈) + 4 * ν(F, A₄) + 4 * ν(F, S₄)`, and the alternating count
  `ν(F, A₄)`.
* Independent Galois-theoretic quotient proof via `S₄ / V₄ ≃* S₃` that every `S₄`-Galois extension
  contains an `S₃`-Galois subextension, hence `ν(F, S₄) = 0` whenever `p ≠ 3` and `μ_3 ⊆ F`.
* Unified formulas for `ν(F, A₄)` and `ν(F, S₄)` valid for every prime `p` and every finite
  extension `F / ℚ_[p]`.
* Explicit counterexample on `TauCeti.RatPadicSqrtNegTwo` (`ℚ_[2](√-2)`) under all hypotheses of
  the `p = 2`, `μ_4 ⊈ F`, `[F : ℚ_[2]]` even, `f = 1` case, together with the companion witness on
  `TauCeti.UnramifiedQuadratic` (`ℚ_[2](ζ_3)`).

## Main declarations

* `Papers.«arxiv-2207.06575».extensionSet_four_ncard_of_padicTwo`:
  `(extensionSet F 4).ncard = 16 * q ^ (3 * e) - 4 * q ^ (2 * e) - 5` for `F / ℚ_[2]`.
* `Papers.«arxiv-2207.06575».add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo_qe`,
  `Papers.«arxiv-2207.06575».add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo`:
  unconditional identity
  `ν(F, A₄) + ν(F, S₄) = 4 * (q ^ (2 * e) - 1) / 3 = 4 * (2 ^ (2 * m) - 1) / 3`
  holding in both the `μ_4 ⊆ F` and `μ_4 ⊈ F` branches.
* `Papers.«arxiv-2207.06575».galoisExtensionCount_permFour_of_padicTwo_of_isPrimitiveRoot`,
  `Papers.«arxiv-2207.06575».galoisExtensionSet_permFour_eq_empty_of_padicTwo_of_isPrimitiveRoot`,
  `Papers.«arxiv-2207.06575».galoisExtensionCount_permFour_of_padicTwo_of_not_isPrimitiveRoot`,
  `Papers.«arxiv-2207.06575».galoisExtensionCount_permFour_of_padicTwo_of_not_isPrimitiveRoot_qe`,
  `Papers.«arxiv-2207.06575».galoisExtensionCount_permFour_of_padicTwo`:
  exact `S₄`-extension counts for `F / ℚ_[2]`.
* `Papers.«arxiv-2207.06575».exists_permThree_subfield_of_mem_permFour`,
  `Papers.«arxiv-2207.06575».galoisExtensionSet_permFour_eq_empty_of_ne_three_of_isPrimitiveRoot`,
  `Papers.«arxiv-2207.06575».galoisExtensionCount_permFour_of_ne_three_of_isPrimitiveRoot`:
  `S₃`-subextension existence via `S₄ / V₄ ≃* S₃` and vanishing of `ν(F, S₄)` for `p ≠ 3`,
  `μ_3 ⊆ F`.
* `Papers.«arxiv-2207.06575».galoisExtensionCount_alternatingFour`,
  `Papers.«arxiv-2207.06575».galoisExtensionCount_permFour`:
  unified formulas across all primes `p`.
* `Papers.«arxiv-2207.06575».ratPadicSqrtNegTwo_erratum_counterexample`,
  `Papers.«arxiv-2207.06575».unramifiedQuadratic_galoisExtensionCounts`:
  concrete dyadic witnesses on `ℚ_[2](√-2)` and `ℚ_[2](ζ_3)`.

## Source correspondence

* `main.tex`:
  - Section 4, Proposition 4.3 (`main.tex:307-352`):
    `extensionSet_four_ncard_of_padicTwo`,
    `galoisExtensionCount_permFour_eq_div_four_sub_of_padic`,
    `three_mul_add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo_qe`,
    `add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo_qe`,
    `add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo`,
    `galoisExtensionCount_permFour_eq_sub_alternatingFour_of_padicTwo_qe`,
    `galoisExtensionCount_permFour_of_padicTwo_of_isPrimitiveRoot`,
    `galoisExtensionSet_permFour_eq_empty_of_padicTwo_of_isPrimitiveRoot`,
    `galoisExtensionCount_permFour_of_padicTwo_of_not_isPrimitiveRoot`,
    `galoisExtensionCount_permFour_of_padicTwo_of_not_isPrimitiveRoot_qe`,
    `galoisExtensionCount_permFour_of_padicTwo`.
  - Section 4, Remark after Proposition 4.3 (`main.tex:354-358`):
    `exists_permThree_subfield_of_mem_permFour`,
    `galoisExtensionSet_permFour_eq_empty_of_ne_three_of_isPrimitiveRoot`,
    `galoisExtensionCount_permFour_of_ne_three_of_isPrimitiveRoot`.
  - Section 1, Theorem 1.2 (`main.tex:108-119`) and Section 4 conclusion (`main.tex:360-361`):
    `galoisExtensionCount_alternatingFour`,
    `galoisExtensionCount_permFour`.

## Formalization notes

* In `main.tex` (`arXiv:2207.06575v1`, Section 1, Theorem 1.2(2)
  and Section 4, Proposition 4.3), when `p = 2`, `μ_4 ⊈ F`, `m = [F : ℚ_[2]]` is even, and
  `f = 1`, the source assigns `ν(F, D₈) = q ^ e * (q ^ e - 1) * (4 * q ^ e - 1)` instead of
  `q ^ e * (2 * q ^ e - 1) ^ 2`, leading to the intermediate expression
  `ν(F, S₄) = (7 * q ^ (2 * e) - 4) / 3 - ν(F, A₄)` and the stated branch
  `ν(F, S₄) = 2 ^ (2 * m + 1) - 1` (`2 * q ^ (2 * e) - 1`). Because
  `ν(F, D₈) = q ^ e * (2 * q ^ e - 1) ^ 2` holds for every `F / ℚ_[2]` with `μ_4 ⊈ F`, the
  differences in `|Ab(4)|` and `4 * ν(F, D₈)` cancel identically, giving
  `ν(F, A₄) + ν(F, S₄) = 4 * (q ^ (2 * e) - 1) / 3` unconditionally and
  `ν(F, S₄) = 2 ^ (2 * m) - 1 = q ^ (2 * e) - 1` whenever `μ_3 ⊈ F`. On
  `L = TauCeti.RatPadicSqrtNegTwo` (`ℚ_[2](√-2)`), which satisfies `μ_4 ⊈ L`, `μ_3 ⊈ L`,
  `[L : ℚ_[2]] = 2` (even), `e = 2`, and `f = 1`,
  `ratPadicSqrtNegTwo_erratum_counterexample` proves under standard Lean axioms that
  `ν(L, D₈) = 196 ≠ 180` and `ν(L, S₄) = 15 ≠ 31`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_06575

open ValuativeRel IsLocalRing TauCeti IntermediateField

/-! ### 1. Counting `S₄`-extensions of dyadic local fields (`p = 2`) -/

section DyadicSymmetricFourCount

private lemma two_le_residue_pow_ramification_two
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] :
    2 ≤ Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 := by
  have hq2 : 2 ≤ Nat.card 𝓀[F] := Finite.one_lt_card
  have he1 : 1 ≤ absoluteRamificationIndex F 2 := absoluteRamificationIndex_pos F 2
  calc 2 ≤ Nat.card 𝓀[F] := hq2
    _ = Nat.card 𝓀[F] ^ 1 := (pow_one _).symm
    _ ≤ Nat.card 𝓀[F] ^ absoluteRamificationIndex F 2 :=
        Nat.pow_le_pow_right Nat.card_pos he1

private lemma three_dvd_two_pow_two_mul_sub_one_local (m : ℕ) :
    3 ∣ 2 ^ (2 * m) - 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hpos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
    have hstep : 2 ^ (2 * (k + 1)) - 1 = 4 * (2 ^ (2 * k) - 1) + 3 := by
      have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
        ring
      omega
    rw [hstep, hc]
    exact ⟨4 * c + 1, by ring⟩

/-- For any finite extension `F / ℚ_[2]`, the number of quartic subextensions of
`SeparableClosure F / F` is `16 * q ^ (3 * e) - 4 * q ^ (2 * e) - 5`, where `q = Nat.card 𝓀[F]`
and `e = absoluteRamificationIndex F 2`. -/
theorem extensionSet_four_ncard_of_padicTwo
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] :
    (extensionSet F 4).ncard =
      16 * Nat.card 𝓀[F] ^ (3 * absoluteRamificationIndex F 2) -
        4 * Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) - 5 := by
  rw [extensionSet_def]
  exact ncard_setOf_finrank_eq_four_of_padicTwo F

/-- Rearranged quartic Galois-closure fiber identity solving for `ν(F, S₄)`:
`ν(F, S₄) = ((extensionSet F 4).ncard - (abelianExtensionSet F 4).ncard) / 4`
`- ν(F, A₄) - ν(F, D₈)`. -/
theorem galoisExtensionCount_permFour_eq_div_four_sub_of_padic
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] :
    galoisExtensionCount F (Equiv.Perm (Fin 4)) =
      ((extensionSet F 4).ncard - (abelianExtensionSet F 4).ncard) / 4 -
        galoisExtensionCount F (alternatingGroup (Fin 4)) -
        galoisExtensionCount F (DihedralGroup 4) := by
  have hcard := extensionSet_four_card_eq_of_padic F p
  omega

/-- Cleared-denominator dyadic identity combining `|M(4)|`, `|Ab(4)|`, and `ν(F, D₈)`:
for every finite extension `F / ℚ_[2]` (whether or not `μ_4 ⊆ F`),
`3 * (ν(F, A₄) + ν(F, S₄)) = 4 * (q ^ (2 * e) - 1)`. -/
theorem three_mul_add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo_qe
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] :
    3 * (galoisExtensionCount F (alternatingGroup (Fin 4)) +
        galoisExtensionCount F (Equiv.Perm (Fin 4))) =
      4 * (Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) - 1) := by
  set e := absoluteRamificationIndex F 2
  set q := Nat.card 𝓀[F]
  set x := q ^ e
  have hx : 2 ≤ x := two_le_residue_pow_ramification_two F
  have hq2e : q ^ (2 * e) = x ^ 2 := by
    dsimp [x]
    rw [← pow_mul, mul_comm]
  have hq3e : q ^ (3 * e) = x ^ 3 := by
    dsimp [x]
    rw [← pow_mul, mul_comm]
  have hcard := extensionSet_four_card_eq_of_padic F 2
  have hM4 := extensionSet_four_ncard_of_padicTwo F
  change (extensionSet F 4).ncard = 16 * q ^ (3 * e) - 4 * q ^ (2 * e) - 5 at hM4
  rw [hq2e] at hM4 ⊢
  rw [hq3e] at hM4
  have hx2_ge : 1 ≤ x ^ 2 := by nlinarith
  have hx3_ge1 : 4 * x ^ 2 ≤ 16 * x ^ 3 := by nlinarith
  have hx3_ge2 : 5 ≤ 16 * x ^ 3 - 4 * x ^ 2 := by
    have h45 : 4 * x ^ 2 + 5 ≤ 16 * x ^ 3 := by nlinarith
    omega
  by_cases hμ4 : ∃ ζ : F, IsPrimitiveRoot ζ 4
  · have hAb4 := abelianExtensionCount_four_mul_of_exists_isPrimitiveRoot F hμ4
    have hD8 := galoisExtensionCount_dihedralFour_of_isPrimitiveRoot F hμ4
    change 3 * (abelianExtensionSet F 4).ncard + 12 * x = 32 * q ^ (2 * e) + 1 at hAb4
    change galoisExtensionCount F (DihedralGroup 4) = x * (x - 1) * (4 * x - 1) at hD8
    rw [hq2e] at hAb4
    have hD8_poly : x * (x - 1) * (4 * x - 1) = 4 * x ^ 3 + x - 5 * x ^ 2 := by
      zify [show 1 ≤ x by omega, show 1 ≤ 4 * x by omega,
        show 5 * x ^ 2 ≤ 4 * x ^ 3 + x by nlinarith]
      ring
    rw [hD8_poly] at hD8
    have hbe : 5 * x ^ 2 ≤ 4 * x ^ 3 + x := by nlinarith
    have h12 : 12 * (galoisExtensionCount F (alternatingGroup (Fin 4)) +
        galoisExtensionCount F (Equiv.Perm (Fin 4))) = 16 * (x ^ 2 - 1) := by
      zify [hx2_ge, hx3_ge1, hx3_ge2, hbe] at hM4 hD8 hAb4 hcard ⊢
      linarith
    omega
  · have hAb4 := abelianExtensionCount_four_mul_of_not_exists_isPrimitiveRoot F hμ4
    have hD8 := galoisExtensionCount_dihedralFour_of_not_isPrimitiveRoot F hμ4
    change 3 * (abelianExtensionSet F 4).ncard + 12 * x = 20 * q ^ (2 * e) + 1 at hAb4
    change galoisExtensionCount F (DihedralGroup 4) = x * (2 * x - 1) ^ 2 at hD8
    rw [hq2e] at hAb4
    have hD8_poly : x * (2 * x - 1) ^ 2 = 4 * x ^ 3 + x - 4 * x ^ 2 := by
      zify [show 1 ≤ 2 * x by omega, show 4 * x ^ 2 ≤ 4 * x ^ 3 + x by nlinarith]
      ring
    rw [hD8_poly] at hD8
    have hbe : 4 * x ^ 2 ≤ 4 * x ^ 3 + x := by nlinarith
    have h12 : 12 * (galoisExtensionCount F (alternatingGroup (Fin 4)) +
        galoisExtensionCount F (Equiv.Perm (Fin 4))) = 16 * (x ^ 2 - 1) := by
      zify [hx2_ge, hx3_ge1, hx3_ge2, hbe] at hM4 hD8 hAb4 hcard ⊢
      linarith
    omega

/-- Residue-field form of the unconditional dyadic sum identity: for every finite extension
`F / ℚ_[2]`, `ν(F, A₄) + ν(F, S₄) = 4 * (q ^ (2 * e) - 1) / 3`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 2`. -/
theorem add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo_qe
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] :
    galoisExtensionCount F (alternatingGroup (Fin 4)) +
        galoisExtensionCount F (Equiv.Perm (Fin 4)) =
      4 * (Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) - 1) / 3 := by
  have h := three_mul_add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo_qe F
  omega

/-- Degree form of the unconditional dyadic sum identity: for every finite extension `F / ℚ_[2]`,
`ν(F, A₄) + ν(F, S₄) = 4 * (2 ^ (2 * [F : ℚ_[2]]) - 1) / 3`. -/
theorem add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] :
    galoisExtensionCount F (alternatingGroup (Fin 4)) +
        galoisExtensionCount F (Equiv.Perm (Fin 4)) =
      4 * (2 ^ (2 * Module.finrank ℚ_[2] F) - 1) / 3 := by
  have hqe : Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) =
      2 ^ (2 * Module.finrank ℚ_[2] F) := by
    rw [mul_comm 2 (absoluteRamificationIndex F 2), pow_mul,
      natCard_residueField_pow_absoluteRamificationIndex_eq F 2, ← pow_mul, mul_comm]
  rw [add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo_qe F, hqe]

/-- Unconditional dyadic subtraction formula expressing `ν(F, S₄)` in terms of `ν(F, A₄)`:
`ν(F, S₄) = 4 * (q ^ (2 * e) - 1) / 3 - ν(F, A₄)`. -/
theorem galoisExtensionCount_permFour_eq_sub_alternatingFour_of_padicTwo_qe
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] :
    galoisExtensionCount F (Equiv.Perm (Fin 4)) =
      4 * (Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) - 1) / 3 -
        galoisExtensionCount F (alternatingGroup (Fin 4)) := by
  have h := add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo_qe F
  omega

/-- When `F / ℚ_[2]` contains a primitive `3`-rd root of unity, `ν(F, S₄) = 0`. -/
theorem galoisExtensionCount_permFour_of_padicTwo_of_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (Equiv.Perm (Fin 4)) = 0 := by
  have hsum := add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo F
  have hA4 := galoisExtensionCount_alternatingFour_of_isPrimitiveRoot F hζ
  omega

/-- When `F / ℚ_[2]` contains a primitive `3`-rd root of unity, `F` admits no `S₄`-Galois
extension inside `SeparableClosure F`. -/
theorem galoisExtensionSet_permFour_eq_empty_of_padicTwo_of_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionSet F (Equiv.Perm (Fin 4)) = ∅ :=
  (Set.ncard_eq_zero (hs := finite_galoisExtensionSet_of_padic F 2 (Equiv.Perm (Fin 4)))).mp
    (galoisExtensionCount_permFour_of_padicTwo_of_isPrimitiveRoot F hζ)

/-- When `F / ℚ_[2]` contains no primitive `3`-rd root of unity,
`ν(F, S₄) = 2 ^ (2 * [F : ℚ_[2]]) - 1`. -/
theorem galoisExtensionCount_permFour_of_padicTwo_of_not_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] (hζ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (Equiv.Perm (Fin 4)) =
      2 ^ (2 * Module.finrank ℚ_[2] F) - 1 := by
  have hsum := add_galoisExtensionCount_alternatingFour_permFour_of_padicTwo F
  have hA4 := galoisExtensionCount_alternatingFour_of_not_isPrimitiveRoot F hζ
  obtain ⟨k, hk⟩ := three_dvd_two_pow_two_mul_sub_one_local (Module.finrank ℚ_[2] F)
  rw [hk] at hsum hA4 ⊢
  omega

/-- Residue-field form of `galoisExtensionCount_permFour_of_padicTwo_of_not_isPrimitiveRoot`:
when `F / ℚ_[2]` contains no primitive `3`-rd root of unity,
`ν(F, S₄) = q ^ (2 * e) - 1`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 2`. -/
theorem galoisExtensionCount_permFour_of_padicTwo_of_not_isPrimitiveRoot_qe
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] (hζ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (Equiv.Perm (Fin 4)) =
      Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) - 1 := by
  have hqe : Nat.card 𝓀[F] ^ (2 * absoluteRamificationIndex F 2) =
      2 ^ (2 * Module.finrank ℚ_[2] F) := by
    rw [mul_comm 2 (absoluteRamificationIndex F 2), pow_mul,
      natCard_residueField_pow_absoluteRamificationIndex_eq F 2, ← pow_mul, mul_comm]
  rw [hqe, galoisExtensionCount_permFour_of_padicTwo_of_not_isPrimitiveRoot F hζ]

/-- Combined `p = 2` count of `S₄`-Galois extensions of `F / ℚ_[2]`: `0` if `μ_3 ⊆ F` and
`2 ^ (2 * [F : ℚ_[2]]) - 1` otherwise. -/
theorem galoisExtensionCount_permFour_of_padicTwo
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 2] [Decidable (∃ ζ : F, IsPrimitiveRoot ζ 3)] :
    galoisExtensionCount F (Equiv.Perm (Fin 4)) =
      if ∃ ζ : F, IsPrimitiveRoot ζ 3 then 0
      else 2 ^ (2 * Module.finrank ℚ_[2] F) - 1 := by
  split_ifs with hζ
  · exact galoisExtensionCount_permFour_of_padicTwo_of_isPrimitiveRoot F hζ
  · exact galoisExtensionCount_permFour_of_padicTwo_of_not_isPrimitiveRoot F hζ

end DyadicSymmetricFourCount

/-! ### 2. Quotient `S₄ / V₄ ≃* S₃` subextension argument -/

section PermThreeSubextension

/-- Every `S₄`-Galois subextension `K / F` inside `SeparableClosure F` contains an `S₃`-Galois
subextension `E ≤ K`, obtained as the fixed field of the normal Klein four-subgroup `V₄ ◁ S₄`
with quotient `S₄ / V₄ ≃* S₃`. -/
theorem exists_permThree_subfield_of_mem_permFour (F : Type*) [Field F]
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (Equiv.Perm (Fin 4))) :
    ∃ E : IntermediateField F (SeparableClosure F),
      E ≤ K ∧ E ∈ galoisExtensionSet F (Equiv.Perm (Fin 3)) := by
  have _ : FiniteDimensional F K := finiteDimensional_of_mem_galoisExtensionSet hK
  obtain ⟨_, ⟨e⟩⟩ := hK
  let N : Subgroup Gal(K/F) := kleinFourPermFour.comap e.toMonoidHom
  have _ : N.Normal := Subgroup.Normal.comap inferInstance e.toMonoidHom
  have hN_map : N.map e.toMonoidHom = kleinFourPermFour :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective kleinFourPermFour
  let E_K : IntermediateField F K := IntermediateField.fixedField N
  let E : IntermediateField F (SeparableClosure F) := IntermediateField.lift E_K
  have _ : IsGalois F E_K := IsGalois.of_fixedField_normal_subgroup N
  have _ : IsGalois F E := IsGalois.of_algEquiv (IntermediateField.liftAlgEquiv E_K)
  refine ⟨E, IntermediateField.lift_le E_K, ⟨inferInstance, ⟨?_⟩⟩⟩
  exact (AlgEquiv.autCongr (IntermediateField.liftAlgEquiv E_K).symm).trans
    ((IsGalois.normalAutEquivQuotient N).symm.trans
      ((QuotientGroup.congr N kleinFourPermFour e hN_map).trans
        permFourQuotientKleinFourMulEquivPermThree))

/-- Direct Galois-theoretic vanishing via `S₄ / V₄ ≃* S₃`: for any prime `p ≠ 3` and any finite
extension `F / ℚ_[p]` containing a primitive `3`-rd root of unity, `galoisExtensionSet F S₄ = ∅`
because `galoisExtensionSet F S₃ = ∅`. -/
theorem galoisExtensionSet_permFour_eq_empty_of_ne_three_of_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] (hp3 : p ≠ 3)
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionSet F (Equiv.Perm (Fin 4)) = ∅ := by
  have hS3_empty : galoisExtensionSet F (Equiv.Perm (Fin 3)) = ∅ :=
    (Set.ncard_eq_zero (hs := finite_galoisExtensionSet_of_padic F p (Equiv.Perm (Fin 3)))).mp
      (galoisExtensionCount_permThree_of_ne_three_of_isPrimitiveRoot F p hp3 hζ)
  refine Set.eq_empty_of_forall_notMem fun K hK ↦ ?_
  obtain ⟨E, _, hE⟩ := exists_permThree_subfield_of_mem_permFour F hK
  rw [hS3_empty] at hE
  exact hE

/-- Direct Galois-theoretic vanishing of `ν(F, S₄)` via `S₄ / V₄ ≃* S₃` when `p ≠ 3` and
`μ_3 ⊆ F`. -/
theorem galoisExtensionCount_permFour_of_ne_three_of_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] (hp3 : p ≠ 3)
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (Equiv.Perm (Fin 4)) = 0 := by
  rw [galoisExtensionCount_def,
    galoisExtensionSet_permFour_eq_empty_of_ne_three_of_isPrimitiveRoot F p hp3 hζ,
    Set.ncard_empty]

end PermThreeSubextension

/-! ### 3. Unified formulas across all primes `p` -/

section UnifiedDegreeFourCounts

/-- Unified count of `A₄`-Galois extensions of a finite extension `F / ℚ_[p]` across all primes
`p`: `0` when `p ≠ 2`, `4 * (2 ^ (2 * [F : ℚ_[p]]) - 1) / 3` when `p = 2` and `μ_3 ⊆ F`, and
`(2 ^ (2 * [F : ℚ_[p]]) - 1) / 3` when `p = 2` and `μ_3 ⊈ F`. -/
theorem galoisExtensionCount_alternatingFour
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p]
    [Decidable (∃ ζ : F, IsPrimitiveRoot ζ 3)] :
    galoisExtensionCount F (alternatingGroup (Fin 4)) =
      if p = 2 then
        if ∃ ζ : F, IsPrimitiveRoot ζ 3 then 4 * (2 ^ (2 * Module.finrank ℚ_[p] F) - 1) / 3
        else (2 ^ (2 * Module.finrank ℚ_[p] F) - 1) / 3
      else 0 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · simp only [ ↓reduceIte ]
    exact galoisExtensionCount_alternatingFour_of_padicTwo F
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp2]
    have hp3 : 3 ≤ p := by
      have hp_two : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    exact galoisExtensionCount_alternatingFour_eq_zero_of_three_le F p hp3

/-- Unified count of `S₄`-Galois extensions of a finite extension `F / ℚ_[p]` across all primes
`p`: `0` when `p ≠ 2`, `0` when `p = 2` and `μ_3 ⊆ F`, and `2 ^ (2 * [F : ℚ_[p]]) - 1` when
`p = 2` and `μ_3 ⊈ F`. -/
theorem galoisExtensionCount_permFour
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p]
    [Decidable (∃ ζ : F, IsPrimitiveRoot ζ 3)] :
    galoisExtensionCount F (Equiv.Perm (Fin 4)) =
      if p = 2 then
        if ∃ ζ : F, IsPrimitiveRoot ζ 3 then 0 else 2 ^ (2 * Module.finrank ℚ_[p] F) - 1
      else 0 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · simp only [ ↓reduceIte ]
    exact galoisExtensionCount_permFour_of_padicTwo F
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp2]
    have hp3 : 3 ≤ p := by
      have hp_two : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    exact galoisExtensionCount_permFour_eq_zero_of_three_le F p hp3

end UnifiedDegreeFourCounts

/-! ### 4. Dyadic counterexample on `ℚ_[2](√-2)` and witness on `ℚ_[2](ζ_3)` -/

section DyadicExamplesAndCounterexample

private lemma two_dvd_absoluteRamificationIndex_ratPadicSqrtNegTwo :
    2 ∣ absoluteRamificationIndex RatPadicSqrtNegTwo 2 := by
  have hmem : RatPadicSqrtNegTwo.sqrtNegTwo ∈ 𝒪[RatPadicSqrtNegTwo] := by
    rw [Valuation.mem_integer_iff]
    by_contra! hgt
    have hlt : 1 < valuation RatPadicSqrtNegTwo RatPadicSqrtNegTwo.sqrtNegTwo ^ 2 :=
      one_lt_pow₀ hgt (by decide)
    rw [← map_pow, RatPadicSqrtNegTwo.sqrtNegTwo_sq, Valuation.map_neg] at hlt
    have h2le : valuation RatPadicSqrtNegTwo (2 : RatPadicSqrtNegTwo) ≤ 1 := by
      rw [show (2 : RatPadicSqrtNegTwo) = 1 + 1 by ring]
      exact (Valuation.map_add (valuation RatPadicSqrtNegTwo) 1 1).trans (by simp)
    exact not_lt_of_ge h2le hlt
  let z : 𝒪[RatPadicSqrtNegTwo] := ⟨RatPadicSqrtNegTwo.sqrtNegTwo, hmem⟩
  have hz2 : z ^ 2 = -(2 : 𝒪[RatPadicSqrtNegTwo]) := by
    apply Subtype.ext
    change RatPadicSqrtNegTwo.sqrtNegTwo ^ 2 = -((2 : 𝒪[RatPadicSqrtNegTwo]) : RatPadicSqrtNegTwo)
    rw [RatPadicSqrtNegTwo.sqrtNegTwo_sq]
    norm_cast
  have hv := congrArg (_root_.IsDiscreteValuationRing.addVal 𝒪[RatPadicSqrtNegTwo]) hz2
  have h2ne : ((2 : ℕ) : RatPadicSqrtNegTwo) ≠ 0 := by norm_num
  rw [AddValuation.map_pow, AddValuation.map_neg, ← Nat.cast_ofNat (R := 𝒪[RatPadicSqrtNegTwo]),
    TauCeti.IsDiscreteValuationRing.addVal_natCast RatPadicSqrtNegTwo 2 h2ne,
    ← TauCeti.absoluteRamificationIndex_eq_natCastValuation RatPadicSqrtNegTwo 2] at hv
  have hv_ne_top : _root_.IsDiscreteValuationRing.addVal 𝒪[RatPadicSqrtNegTwo] z ≠ ⊤ := by
    intro htop
    rw [htop] at hv
    exact ENat.natCast_ne_top (absoluteRamificationIndex RatPadicSqrtNegTwo 2)
      (by simpa using hv.symm)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hv_ne_top
  rw [← hk, nsmul_eq_mul, ← Nat.cast_mul] at hv
  exact ⟨k, (Nat.cast_inj.mp hv).symm⟩

/-- The extension `ℚ_[2](√-2) / ℚ_[2]` has absolute ramification index `2`. -/
theorem absoluteRamificationIndex_ratPadicSqrtNegTwo :
    absoluteRamificationIndex RatPadicSqrtNegTwo 2 = 2 := by
  obtain ⟨k, hk⟩ := two_dvd_absoluteRamificationIndex_ratPadicSqrtNegTwo
  have hpos := absoluteRamificationIndex_pos RatPadicSqrtNegTwo 2
  have hfpos : 0 < inertiaDegree ℚ_[2] RatPadicSqrtNegTwo :=
    inertiaDegree_pos (K := ℚ_[2]) (L := RatPadicSqrtNegTwo)
  have hmul := TauCeti.finrank_over_padic_eq_ramification_mul_inertia RatPadicSqrtNegTwo 2
  rw [TauCeti.finrank_ratPadicSqrtNegTwo, hk] at hmul
  have hle : 2 * k ≤ 2 := by nlinarith
  omega

/-- The extension `ℚ_[2](√-2) / ℚ_[2]` is totally ramified (`inertiaDegree = 1`). -/
theorem inertiaDegree_ratPadicSqrtNegTwo :
    inertiaDegree ℚ_[2] RatPadicSqrtNegTwo = 1 := by
  have hmul := TauCeti.finrank_over_padic_eq_ramification_mul_inertia RatPadicSqrtNegTwo 2
  rw [TauCeti.finrank_ratPadicSqrtNegTwo, absoluteRamificationIndex_ratPadicSqrtNegTwo] at hmul
  omega

/-- The residue field of `ℚ_[2](√-2)` has cardinality `2`. -/
theorem natCard_residueField_ratPadicSqrtNegTwo :
    Nat.card 𝓀[RatPadicSqrtNegTwo] = 2 := by
  rw [TauCeti.natCard_residueField (K := ℚ_[2]) (L := RatPadicSqrtNegTwo),
    inertiaDegree_ratPadicSqrtNegTwo, Padic.natCard_residueField, pow_one]

/-- The local field `ℚ_[2](√-2)` contains no primitive `3`-rd root of unity. -/
theorem not_exists_isPrimitiveRoot_three_ratPadicSqrtNegTwo :
    ¬ ∃ ζ : RatPadicSqrtNegTwo, IsPrimitiveRoot ζ 3 := by
  rintro ⟨ζ, hζ⟩
  have hpow : ζ ^ 3 = 1 := hζ.pow_eq_one
  have hgeom : 1 + ζ + ζ ^ 2 = 0 := by
    simpa [Finset.sum_range_succ, add_assoc] using hζ.geom_sum_eq_zero (by decide)
  have hmem : ζ ∈ 𝒪[RatPadicSqrtNegTwo] := by
    rw [Valuation.mem_integer_iff]
    by_contra! hgt
    have hlt : 1 < valuation RatPadicSqrtNegTwo ζ ^ 3 := one_lt_pow₀ hgt (by decide)
    rw [← map_pow, hpow, map_one] at hlt
    exact lt_irrefl 1 hlt
  let z : 𝒪[RatPadicSqrtNegTwo] := ⟨ζ, hmem⟩
  have hz : 1 + z + z ^ 2 = 0 := by
    apply Subtype.ext
    simpa [z] using hgeom
  let x : 𝓀[RatPadicSqrtNegTwo] := IsLocalRing.residue 𝒪[RatPadicSqrtNegTwo] z
  have hx : 1 + x + x ^ 2 = 0 := by
    simpa [x, map_add, map_one, map_pow] using
      congrArg (IsLocalRing.residue 𝒪[RatPadicSqrtNegTwo]) hz
  have _ : CharP 𝓀[RatPadicSqrtNegTwo] 2 := TauCeti.charP_residueField RatPadicSqrtNegTwo 2
  let φ : ZMod 2 →+* 𝓀[RatPadicSqrtNegTwo] := ZMod.castHom (dvd_refl 2) 𝓀[RatPadicSqrtNegTwo]
  let _ : Fintype 𝓀[RatPadicSqrtNegTwo] := Fintype.ofFinite 𝓀[RatPadicSqrtNegTwo]
  have hcard : Fintype.card (ZMod 2) = Fintype.card 𝓀[RatPadicSqrtNegTwo] := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, natCard_residueField_ratPadicSqrtNegTwo]
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, hcard⟩
  obtain ⟨y, hy⟩ := hbij.2 x
  rw [← hy] at hx
  have hmap : φ (1 + y + y ^ 2) = φ 0 := by
    rw [map_add, map_add, map_one, map_pow, map_zero]
    exact hx
  exact (by decide : ∀ y : ZMod 2, 1 + y + y ^ 2 ≠ 0) y (φ.injective hmap)

/-- Explicit counterexample on `RatPadicSqrtNegTwo` (`ℚ_[2](√-2)`): `ℚ_[2](√-2)` satisfies all
hypotheses of the `p = 2`, `μ_4 ⊈ F`, `[F : ℚ_[2]]` even, `f = 1` case (`μ_4 ⊈ F`, `μ_3 ⊈ F`,
`[F : ℚ_[2]] = 2`, `e = 2`, `f = 1`, `|𝓀[F]| = 2`), and has
`ν(ℚ_[2](√-2), D₈) = 196 ≠ 180 = q ^ e * (q ^ e - 1) * (4 * q ^ e - 1)` and
`ν(ℚ_[2](√-2), S₄) = 15 ≠ 31 = 2 ^ (2 * [ℚ_[2](√-2) : ℚ_[2]] + 1) - 1`. -/
theorem ratPadicSqrtNegTwo_erratum_counterexample :
    have : CharP 𝓀[RatPadicSqrtNegTwo] 2 := TauCeti.charP_residueField RatPadicSqrtNegTwo 2
    let _ : Algebra (ZMod 2) 𝓀[RatPadicSqrtNegTwo] := ZMod.algebra 𝓀[RatPadicSqrtNegTwo] 2
    (¬ ∃ ζ : RatPadicSqrtNegTwo, IsPrimitiveRoot ζ 4) ∧
    (¬ ∃ ζ : RatPadicSqrtNegTwo, IsPrimitiveRoot ζ 3) ∧
    Module.finrank ℚ_[2] RatPadicSqrtNegTwo = 2 ∧
    Even (Module.finrank ℚ_[2] RatPadicSqrtNegTwo) ∧
    absoluteRamificationIndex RatPadicSqrtNegTwo 2 = 2 ∧
    inertiaDegree ℚ_[2] RatPadicSqrtNegTwo = 1 ∧
    Nat.card 𝓀[RatPadicSqrtNegTwo] = 2 ∧
    Module.finrank (ZMod 2) 𝓀[RatPadicSqrtNegTwo] = 1 ∧
    galoisExtensionCount RatPadicSqrtNegTwo (DihedralGroup 4) = 196 ∧
    galoisExtensionCount RatPadicSqrtNegTwo (DihedralGroup 4) ≠
      Nat.card 𝓀[RatPadicSqrtNegTwo] ^ absoluteRamificationIndex RatPadicSqrtNegTwo 2 *
        (Nat.card 𝓀[RatPadicSqrtNegTwo] ^ absoluteRamificationIndex RatPadicSqrtNegTwo 2 - 1) *
        (4 * Nat.card 𝓀[RatPadicSqrtNegTwo] ^
          absoluteRamificationIndex RatPadicSqrtNegTwo 2 - 1) ∧
    galoisExtensionCount RatPadicSqrtNegTwo (Equiv.Perm (Fin 4)) = 15 ∧
    galoisExtensionCount RatPadicSqrtNegTwo (Equiv.Perm (Fin 4)) ≠
      2 ^ (2 * Module.finrank ℚ_[2] RatPadicSqrtNegTwo + 1) - 1 := by
  have _ : CharP 𝓀[RatPadicSqrtNegTwo] 2 := TauCeti.charP_residueField RatPadicSqrtNegTwo 2
  let _ : Algebra (ZMod 2) 𝓀[RatPadicSqrtNegTwo] := ZMod.algebra 𝓀[RatPadicSqrtNegTwo] 2
  have hμ4 := TauCeti.not_exists_isPrimitiveRoot_four_ratPadicSqrtNegTwo
  have hμ3 := not_exists_isPrimitiveRoot_three_ratPadicSqrtNegTwo
  have hfin := TauCeti.finrank_ratPadicSqrtNegTwo
  have he := absoluteRamificationIndex_ratPadicSqrtNegTwo
  have hf := inertiaDegree_ratPadicSqrtNegTwo
  have hq := natCard_residueField_ratPadicSqrtNegTwo
  have hf_zmod : Module.finrank (ZMod 2) 𝓀[RatPadicSqrtNegTwo] = 1 := by
    rw [TauCeti.finrank_zmod_residueField_eq_absoluteInertiaDegree RatPadicSqrtNegTwo 2,
      ← TauCeti.inertiaDegree_padic_eq_absoluteInertiaDegree RatPadicSqrtNegTwo 2, hf]
  have hD8 : galoisExtensionCount RatPadicSqrtNegTwo (DihedralGroup 4) = 196 := by
    rw [galoisExtensionCount_dihedralFour_of_not_isPrimitiveRoot RatPadicSqrtNegTwo hμ4, hq, he]
    norm_num
  have hS4 : galoisExtensionCount RatPadicSqrtNegTwo (Equiv.Perm (Fin 4)) = 15 := by
    rw [galoisExtensionCount_permFour_of_padicTwo_of_not_isPrimitiveRoot RatPadicSqrtNegTwo hμ3,
      hfin]
    norm_num
  refine ⟨hμ4, hμ3, hfin, ?_, he, hf, hq, hf_zmod, hD8, ?_, hS4, ?_⟩
  · rw [hfin]
    exact even_two
  · rw [hD8, hq, he]
    decide
  · rw [hS4, hfin]
    decide

/-- Companion witness on the unramified quadratic extension `UnramifiedQuadratic` (`ℚ_[2](ζ_3)`):
`μ_3 ⊆ ℚ_[2](ζ_3)`, `[ℚ_[2](ζ_3) : ℚ_[2]] = 2`, `ν(ℚ_[2](ζ_3), A₄) = 20`, and
`ν(ℚ_[2](ζ_3), S₄) = 0`. -/
theorem unramifiedQuadratic_galoisExtensionCounts :
    (∃ ζ : UnramifiedQuadratic, IsPrimitiveRoot ζ 3) ∧
    Module.finrank ℚ_[2] UnramifiedQuadratic = 2 ∧
    galoisExtensionCount UnramifiedQuadratic (alternatingGroup (Fin 4)) = 20 ∧
    galoisExtensionCount UnramifiedQuadratic (Equiv.Perm (Fin 4)) = 0 := by
  have hζ : ∃ ζ : UnramifiedQuadratic, IsPrimitiveRoot ζ 3 :=
    ⟨UnramifiedQuadratic.zetaThree, UnramifiedQuadratic.isPrimitiveRoot_zetaThree⟩
  have hfin := UnramifiedQuadratic.finrank_eq_two
  refine ⟨hζ, hfin, ?_,
    galoisExtensionCount_permFour_of_padicTwo_of_isPrimitiveRoot UnramifiedQuadratic hζ⟩
  rw [galoisExtensionCount_alternatingFour_of_isPrimitiveRoot UnramifiedQuadratic hζ, hfin]
  norm_num

end DyadicExamplesAndCounterexample

end Papers.arxiv_2207_06575

end
