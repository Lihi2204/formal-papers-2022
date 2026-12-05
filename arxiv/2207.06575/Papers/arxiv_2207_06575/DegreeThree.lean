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

public import PaperLib.NumberTheory.LocalField.CyclotomicRamification
public import Papers.arxiv_2207_06575.AbelianCount
public import Papers.arxiv_2207_06575.Notation

import Papers.arxiv_2207_06575.EisensteinMassCount
import Papers.arxiv_2207_06575.GaloisClosureCount

/-!
# Counting `S₃`-Galois Extensions of `p`-adic Local Fields

This module proves Theorem 1.1 of Chungan Ji and Dasheng Wei, "On the number of certain Galois
extensions of local fields" (`arXiv:2207.06575v1`, Sections 1 and 3), determining the exact count
`ν(F, S₃)` of `Equiv.Perm (Fin 3)`-Galois extensions of a finite extension `F / ℚ_[p]` inside
`SeparableClosure F`, together with an explicit counterexample on `CyclotomicField 3 ℚ_[3]`
disproving the `p = 3`, `μ_3 ⊆ F` formulas stated in the source preprint.

## Main declarations

* `Papers.«arxiv-2207.06575».extensionSet_three_subset_tamelyRamified`: when `p ≠ 3`, every
  cubic subextension of `SeparableClosure F / F` is tamely ramified.
* `Papers.«arxiv-2207.06575».extensionSet_three_eq_abelianExtensionSet_of_isPrimitiveRoot`: when
  `p ≠ 3` and `μ_3 ⊆ F`, `extensionSet F 3 = abelianExtensionSet F 3`.
* `Papers.«arxiv-2207.06575».galoisExtensionCount_permThree_of_ne_three_of_isPrimitiveRoot`,
  `galoisExtensionCount_permThree_of_ne_three_of_not_isPrimitiveRoot`,
  `galoisExtensionCount_permThree_of_ne_three`: for `p ≠ 3`,
  `ν(F, S₃) = 0` if `μ_3 ⊆ F` and `ν(F, S₃) = 1` otherwise.
* `Papers.«arxiv-2207.06575».galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot`,
  `galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot_qe`,
  `two_mul_galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot`:
  for `p = 3` and `μ_3 ⊆ F`, `ν(F, S₃) = (3 ^ ([F : ℚ_[3]] + 1) - 3) / 2 = (3 * q ^ e - 3) / 2`.
* `Papers.«arxiv-2207.06575».galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot`,
  `galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot_eq_five`,
  `galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot_qe`,
  `cast_galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot`:
  for `p = 3` and `μ_3 ⊈ F`, `ν(F, S₃) = 3 ^ [F : ℚ_[3]] + (3 ^ ([F : ℚ_[3]] + 1) - 3) / 2`
  `= (5 * 3 ^ [F : ℚ_[3]] - 3) / 2 = q ^ e + (3 * q ^ e - 3) / 2` (and in `ℚ`,
  `3 ^ [F : ℚ_[3]] + 3 ^ ([F : ℚ_[3]] + 1) / 2 - 3 / 2`).
* `Papers.«arxiv-2207.06575».galoisExtensionCount_permThree_of_padicThree`: combined formula for
  `p = 3`.
* `Papers.«arxiv-2207.06575».cyclotomicThree_erratum_counterexample`: explicit local-field
  realization of `CyclotomicField 3 ℚ_[3]` with `[L : ℚ_[3]] = 2`, `μ_3 ⊆ L`, `|Ab(3)| = 40 ≠ 4`,
  and `ν(L, S₃) = 12 ≠ 24 = 3 ^ (2 + 1) - 3`.

## Source correspondence

* `main.tex`:
  - Section 1, Theorem 1.1(1) and Section 3, proof of (1):
    `extensionSet_three_subset_tamelyRamified`,
    `extensionSet_three_eq_abelianExtensionSet_of_isPrimitiveRoot`,
    `galoisExtensionCount_permThree_of_ne_three_of_isPrimitiveRoot`,
    `galoisExtensionCount_permThree_of_ne_three_of_not_isPrimitiveRoot`,
    `galoisExtensionCount_permThree_of_ne_three`.
  - Section 1, Theorem 1.1(2) and Section 3, proof of (2):
    `galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot`,
    `galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot_qe`,
    `two_mul_galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot`,
    `galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot`,
    `galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot_eq_five`,
    `galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot_qe`,
    `cast_galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot`,
    `galoisExtensionCount_permThree_of_padicThree`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_06575

open ValuativeRel TauCeti

/-! ### 1. Tame case (`p ≠ 3`) -/

section TameDegreeThree

/-- When `p ≠ 3`, every cubic subextension `L` of `SeparableClosure F / F` is tamely ramified for
its canonical local-field structure. -/
theorem extensionSet_three_subset_tamelyRamified
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] (hp3 : p ≠ 3)
    {L : IntermediateField F (SeparableClosure F)} (hL : L ∈ extensionSet F 3) :
    have : Module.Finite F L := Module.finite_of_finrank_pos (by
      rw [mem_extensionSet_iff.mp hL]; decide)
    let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) L
    let _ := finiteIntermediateFieldTopology F (SeparableClosure F) L
    have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) L
    IsTamelyRamified F L :=
  isTamelyRamified_of_finrank_eq_three (not_dvd_three_of_finitePadicExtension hp3) L
    (mem_extensionSet_iff.mp hL)

/-- When `p ≠ 3` and `F` contains a primitive `3`-rd root of unity, every cubic subextension of
`SeparableClosure F / F` is abelian Galois: `extensionSet F 3 = abelianExtensionSet F 3`. -/
theorem extensionSet_three_eq_abelianExtensionSet_of_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] (hp3 : p ≠ 3)
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    extensionSet F 3 = abelianExtensionSet F 3 := by
  refine (Set.eq_of_subset_of_ncard_le (abelianExtensionSet_subset_extensionSet F 3) ?_
    (finite_extensionSet_of_padic F p (by decide))).symm
  rw [extensionSet_def, ncard_setOf_finrank_eq_three_of_finitePadicExtension_ne hp3,
    abelianExtensionCount_three_of_ne_three_of_exists_isPrimitiveRoot F p hp3 hζ]

/-- When `p ≠ 3` and `F` contains a primitive `3`-rd root of unity, `F` admits no `S₃`-Galois
extension inside `SeparableClosure F`. -/
theorem galoisExtensionCount_permThree_of_ne_three_of_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] (hp3 : p ≠ 3)
    (hζ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (Equiv.Perm (Fin 3)) = 0 := by
  have hcard := extensionSet_three_card_eq_of_padic F p
  rw [extensionSet_three_eq_abelianExtensionSet_of_isPrimitiveRoot F p hp3 hζ] at hcard
  omega

/-- When `p ≠ 3` and `F` contains no primitive `3`-rd root of unity, `F` has a unique `S₃`-Galois
extension inside `SeparableClosure F`. -/
theorem galoisExtensionCount_permThree_of_ne_three_of_not_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] (hp3 : p ≠ 3)
    (hζ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (Equiv.Perm (Fin 3)) = 1 := by
  have hcard := extensionSet_three_card_eq_of_padic F p
  have hM3 : (extensionSet F 3).ncard = 4 := by
    rw [extensionSet_def]
    exact ncard_setOf_finrank_eq_three_of_finitePadicExtension_ne hp3
  have hAb3 : (abelianExtensionSet F 3).ncard = 1 :=
    abelianExtensionCount_three_of_ne_three_of_not_exists_isPrimitiveRoot F p hp3 hζ
  omega

/-- Combined `p ≠ 3` count of `S₃`-Galois extensions of `F / ℚ_[p]`: `0` when `μ_3 ⊆ F` and `1`
otherwise. -/
theorem galoisExtensionCount_permThree_of_ne_three
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] (hp3 : p ≠ 3)
    [Decidable (∃ ζ : F, IsPrimitiveRoot ζ 3)] :
    galoisExtensionCount F (Equiv.Perm (Fin 3)) =
      if ∃ ζ : F, IsPrimitiveRoot ζ 3 then 0 else 1 := by
  split_ifs with hζ
  · exact galoisExtensionCount_permThree_of_ne_three_of_isPrimitiveRoot F p hp3 hζ
  · exact galoisExtensionCount_permThree_of_ne_three_of_not_isPrimitiveRoot F p hp3 hζ

end TameDegreeThree

/-! ### 2. Wild case (`p = 3`) -/

section WildDegreeThree

private lemma three_le_three_pow_finrank (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FinitePadicExtension F 3] :
    3 ≤ 3 ^ Module.finrank ℚ_[3] F := by
  have hm : 1 ≤ Module.finrank ℚ_[3] F := by
    rw [TauCeti.finrank_over_padic_eq_ramification_mul_inertia F 3]
    exact Nat.mul_pos (absoluteRamificationIndex_pos F 3)
      (inertiaDegree_pos (K := ℚ_[3]) (L := F))
  calc 3 = 3 ^ 1 := (pow_one 3).symm
    _ ≤ 3 ^ Module.finrank ℚ_[3] F := Nat.pow_le_pow_right (by decide) hm

private lemma three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 :=
  Nat.odd_iff.mp (Odd.pow (by decide))

private lemma extensionSet_three_ncard_padicThree
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 3] :
    (extensionSet F 3).ncard = 9 * 3 ^ Module.finrank ℚ_[3] F - 5 := by
  rw [extensionSet_def, ncard_setOf_finrank_eq_three_of_padicThree,
    natCard_residueField_pow_absoluteRamificationIndex_eq F 3]

/-- When `F / ℚ_[3]` contains a primitive `3`-rd root of unity,
`ν(F, S₃) = (3 ^ ([F : ℚ_[3]] + 1) - 3) / 2`. -/
theorem galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 3] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (Equiv.Perm (Fin 3)) = (3 ^ (Module.finrank ℚ_[3] F + 1) - 3) / 2 := by
  have hcard := extensionSet_three_card_eq_of_padic F 3
  have hM3 := extensionSet_three_ncard_padicThree F
  have hAb3 := abelianExtensionCount_three_of_padicThree_of_exists_isPrimitiveRoot F hζ
  have h3le := three_le_three_pow_finrank F
  have hodd := three_pow_mod_two (Module.finrank ℚ_[3] F)
  have hp1 : 3 ^ (Module.finrank ℚ_[3] F + 1) = 3 * 3 ^ Module.finrank ℚ_[3] F := by ring
  have hp2 : 3 ^ (Module.finrank ℚ_[3] F + 2) = 9 * 3 ^ Module.finrank ℚ_[3] F := by ring
  rw [hM3, hAb3, hp2] at hcard
  rw [hp1]
  omega

/-- Residue-field form of `galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot`:
`ν(F, S₃) = (3 * q ^ e - 3) / 2`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 3`. -/
theorem galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot_qe
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 3] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (Equiv.Perm (Fin 3)) =
      (3 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 3 - 3) / 2 := by
  rw [galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot F hζ,
    natCard_residueField_pow_absoluteRamificationIndex_eq F 3, pow_succ']

/-- Exact doubled formula when `F / ℚ_[3]` contains a primitive `3`-rd root of unity:
`2 * ν(F, S₃) = 3 ^ ([F : ℚ_[3]] + 1) - 3`. -/
theorem two_mul_galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 3] (hζ : ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    2 * galoisExtensionCount F (Equiv.Perm (Fin 3)) =
      3 ^ (Module.finrank ℚ_[3] F + 1) - 3 := by
  have h := galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot F hζ
  have h3le := three_le_three_pow_finrank F
  have hodd := three_pow_mod_two (Module.finrank ℚ_[3] F)
  have hp1 : 3 ^ (Module.finrank ℚ_[3] F + 1) = 3 * 3 ^ Module.finrank ℚ_[3] F := by ring
  rw [hp1] at h ⊢
  omega

/-- When `F / ℚ_[3]` contains no primitive `3`-rd root of unity,
`ν(F, S₃) = 3 ^ [F : ℚ_[3]] + (3 ^ ([F : ℚ_[3]] + 1) - 3) / 2`. -/
theorem galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 3] (hζ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (Equiv.Perm (Fin 3)) =
      3 ^ Module.finrank ℚ_[3] F + (3 ^ (Module.finrank ℚ_[3] F + 1) - 3) / 2 := by
  have hcard := extensionSet_three_card_eq_of_padic F 3
  have hM3 := extensionSet_three_ncard_padicThree F
  have hAb3 := abelianExtensionCount_three_of_padicThree_of_not_exists_isPrimitiveRoot F hζ
  have h3le := three_le_three_pow_finrank F
  have hodd := three_pow_mod_two (Module.finrank ℚ_[3] F)
  have hp1 : 3 ^ (Module.finrank ℚ_[3] F + 1) = 3 * 3 ^ Module.finrank ℚ_[3] F := by ring
  rw [hM3, hAb3, hp1] at hcard
  rw [hp1]
  omega

/-- Single-fraction form when `F / ℚ_[3]` contains no primitive `3`-rd root of unity:
`ν(F, S₃) = (5 * 3 ^ [F : ℚ_[3]] - 3) / 2`. -/
theorem galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot_eq_five
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 3] (hζ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (Equiv.Perm (Fin 3)) = (5 * 3 ^ Module.finrank ℚ_[3] F - 3) / 2 := by
  have h := galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot F hζ
  have h3le := three_le_three_pow_finrank F
  have hodd := three_pow_mod_two (Module.finrank ℚ_[3] F)
  have hp1 : 3 ^ (Module.finrank ℚ_[3] F + 1) = 3 * 3 ^ Module.finrank ℚ_[3] F := by ring
  rw [hp1] at h
  omega

/-- Residue-field form of `galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot`:
`ν(F, S₃) = q ^ e + (3 * q ^ e - 3) / 2`, where `q = Nat.card 𝓀[F]` and
`e = absoluteRamificationIndex F 3`. -/
theorem galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot_qe
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 3] (hζ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    galoisExtensionCount F (Equiv.Perm (Fin 3)) =
      Nat.card 𝓀[F] ^ absoluteRamificationIndex F 3 +
        (3 * Nat.card 𝓀[F] ^ absoluteRamificationIndex F 3 - 3) / 2 := by
  rw [galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot F hζ,
    natCard_residueField_pow_absoluteRamificationIndex_eq F 3, pow_succ']

/-- Rational-cast form when `F / ℚ_[3]` contains no primitive `3`-rd root of unity:
`(ν(F, S₃) : ℚ) = 3 ^ [F : ℚ_[3]] + 3 ^ ([F : ℚ_[3]] + 1) / 2 - 3 / 2`. -/
theorem cast_galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 3] (hζ : ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3) :
    ((galoisExtensionCount F (Equiv.Perm (Fin 3)) : ℕ) : ℚ) =
      (3 : ℚ) ^ Module.finrank ℚ_[3] F +
        (3 : ℚ) ^ (Module.finrank ℚ_[3] F + 1) / 2 - 3 / 2 := by
  have h2 : 2 * galoisExtensionCount F (Equiv.Perm (Fin 3)) + 3 =
      2 * 3 ^ Module.finrank ℚ_[3] F + 3 ^ (Module.finrank ℚ_[3] F + 1) := by
    have h := galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot F hζ
    have h3le := three_le_three_pow_finrank F
    have hodd := three_pow_mod_two (Module.finrank ℚ_[3] F)
    have hp1 : 3 ^ (Module.finrank ℚ_[3] F + 1) = 3 * 3 ^ Module.finrank ℚ_[3] F := by ring
    rw [hp1] at h ⊢
    omega
  have hq : ((2 * galoisExtensionCount F (Equiv.Perm (Fin 3)) + 3 : ℕ) : ℚ) =
      ((2 * 3 ^ Module.finrank ℚ_[3] F + 3 ^ (Module.finrank ℚ_[3] F + 1) : ℕ) : ℚ) :=
    congrArg Nat.cast h2
  push_cast at hq
  linarith

/-- Combined `p = 3` count of `S₃`-Galois extensions of `F / ℚ_[3]`. -/
theorem galoisExtensionCount_permThree_of_padicThree
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FinitePadicExtension F 3] [Decidable (∃ ζ : F, IsPrimitiveRoot ζ 3)] :
    galoisExtensionCount F (Equiv.Perm (Fin 3)) =
      if ∃ ζ : F, IsPrimitiveRoot ζ 3 then
        (3 ^ (Module.finrank ℚ_[3] F + 1) - 3) / 2
      else
        3 ^ Module.finrank ℚ_[3] F + (3 ^ (Module.finrank ℚ_[3] F + 1) - 3) / 2 := by
  split_ifs with hζ
  · exact galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot F hζ
  · exact galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot F hζ

end WildDegreeThree

/-! ### 3. Counterexample for the `p = 3`, `μ_3 ⊆ F` formulas -/

section ErratumCounterexample

/-- Explicit counterexample on `L := CyclotomicField 3 ℚ_[3]` satisfying all hypotheses of the
`p = 3`, `μ_3 ⊆ L` case: `[L : ℚ_[3]] = 2`, `|Ab(3)| = 40 ≠ 4`, and
`ν(L, S₃) = 12 ≠ 24 = 3 ^ ([L : ℚ_[3]] + 1) - 3`. -/
theorem cyclotomicThree_erratum_counterexample :
    ∃ (_ : ValuativeRel (CyclotomicField 3 ℚ_[3]))
      (_ : TopologicalSpace (CyclotomicField 3 ℚ_[3]))
      (_ : IsNonarchimedeanLocalField (CyclotomicField 3 ℚ_[3]))
      (_ : ValuativeExtension ℚ_[3] (CyclotomicField 3 ℚ_[3]))
      (_ : FinitePadicExtension (CyclotomicField 3 ℚ_[3]) 3),
      (∃ ζ : CyclotomicField 3 ℚ_[3], IsPrimitiveRoot ζ 3) ∧
      Module.finrank ℚ_[3] (CyclotomicField 3 ℚ_[3]) = 2 ∧
      (abelianExtensionSet (CyclotomicField 3 ℚ_[3]) 3).ncard = 40 ∧
      (abelianExtensionSet (CyclotomicField 3 ℚ_[3]) 3).ncard ≠ 4 ∧
      galoisExtensionCount (CyclotomicField 3 ℚ_[3]) (Equiv.Perm (Fin 3)) = 12 ∧
      galoisExtensionCount (CyclotomicField 3 ℚ_[3]) (Equiv.Perm (Fin 3)) ≠
        3 ^ (Module.finrank ℚ_[3] (CyclotomicField 3 ℚ_[3]) + 1) - 3 := by
  have : NeZero ((3 : ℕ) : ℚ_[3]) := ⟨Nat.cast_ne_zero.mpr (by decide)⟩
  have hζ : ∃ ζ : CyclotomicField 3 ℚ_[3], IsPrimitiveRoot ζ 3 :=
    ⟨IsCyclotomicExtension.zeta 3 ℚ_[3] (CyclotomicField 3 ℚ_[3]),
      IsCyclotomicExtension.zeta_spec 3 ℚ_[3] (CyclotomicField 3 ℚ_[3])⟩
  obtain ⟨vL, tL, hLF, hVE, hFPE, _, _, habs, hf, _, _⟩ :=
    TauCeti.exists_localField_cyclotomicField_three
  let _ := vL
  let _ := tL
  have _ := hLF
  have _ := hVE
  let _ := hFPE
  have hfin : Module.finrank ℚ_[3] (CyclotomicField 3 ℚ_[3]) = 2 := by
    rw [TauCeti.finrank_over_padic_eq_ramification_mul_inertia (CyclotomicField 3 ℚ_[3]) 3,
      habs, hf, mul_one]
  have hAb : (abelianExtensionSet (CyclotomicField 3 ℚ_[3]) 3).ncard = 40 := by
    rw [abelianExtensionCount_three_of_padicThree_of_exists_isPrimitiveRoot
      (CyclotomicField 3 ℚ_[3]) hζ, hfin]
    norm_num
  have hS3 : galoisExtensionCount (CyclotomicField 3 ℚ_[3]) (Equiv.Perm (Fin 3)) = 12 := by
    rw [galoisExtensionCount_permThree_of_padicThree_of_isPrimitiveRoot
      (CyclotomicField 3 ℚ_[3]) hζ, hfin]
    norm_num
  refine ⟨vL, tL, hLF, hVE, hFPE, hζ, hfin, hAb, ?_, hS3, ?_⟩
  · rw [hAb]
    decide
  · rw [hS3, hfin]
    decide

end ErratumCounterexample

end Papers.arxiv_2207_06575

end
