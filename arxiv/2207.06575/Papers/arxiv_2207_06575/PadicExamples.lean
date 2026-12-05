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

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Papers.arxiv_2207_06575.Notation
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex

import PaperLib.NumberTheory.LocalField.Classification
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Papers.arxiv_2207_06575.AbelianCount
import Papers.arxiv_2207_06575.AlternatingFourCount
import Papers.arxiv_2207_06575.DegreeThree
import Papers.arxiv_2207_06575.DihedralCount
import Papers.arxiv_2207_06575.SymmetricFourCount
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Cyclotomic
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Basic

/-!
# Explicit `ℚ_[p]` Galois Extension Counts and Dyadic Cyclotomic Witnesses

This module specializes the general counting formulas of Chungan Ji and Dasheng Wei,
"On the number of certain Galois extensions of local fields" (`arXiv:2207.06575v1`), to the base
`p`-adic fields `ℚ_[p]` and constructs concrete local-field witnesses verifying the joint
satisfiability of all root-of-unity hypotheses.

## Main declarations

* `Papers.«arxiv-2207.06575».finrank_zmod_residueField_dvd_finrank_padic`: the residue degree
  `[𝓀[F] : ZMod p]` divides `[F : ℚ_[p]]` for every finite `p`-adic extension `F / ℚ_[p]`.
* `Papers.«arxiv-2207.06575».not_exists_isPrimitiveRoot_three_padicThree`,
  `exists_isPrimitiveRoot_three_padic_iff`,
  `not_exists_isPrimitiveRoot_three_padicTwo`,
  `exists_isPrimitiveRoot_three_padic_of_mod_eq_one`,
  `not_exists_isPrimitiveRoot_three_padic_of_mod_eq_two`: arithmetic characterization
  `(∃ ζ : ℚ_[p], IsPrimitiveRoot ζ 3) ↔ p % 3 = 1` via Teichmüller roots of unity and `p`-adic
  valuation.
* `Papers.«arxiv-2207.06575».galoisExtensionCount_padicThree_permThree`,
  `galoisExtensionCount_padic_permThree_of_mod_three_eq_one`,
  `galoisExtensionCount_padic_permThree_of_mod_three_eq_two`,
  `galoisExtensionCount_padic_permThree`,
  `galoisExtensionCount_padicTwo_permThree`,
  `galoisExtensionCount_padicFive_permThree`,
  `galoisExtensionCount_padicSeven_permThree`: explicit evaluation of `ν(ℚ_[p], S₃)` (`6` if
  `p = 3`, `0` if `p ≡ 1 (mod 3)`, and `1` if `p ≡ 2 (mod 3)`).
* `Papers.«arxiv-2207.06575».galoisExtensionCount_padicTwo_alternatingFour`,
  `galoisExtensionCount_padic_alternatingFour_of_two_lt`,
  `galoisExtensionCount_padic_alternatingFour`: explicit evaluation of `ν(ℚ_[p], A₄)` (`1` if
  `p = 2` and `0` if `p > 2`).
* `Papers.«arxiv-2207.06575».galoisExtensionCount_padicTwo_permFour`,
  `galoisExtensionCount_padic_permFour_of_two_lt`,
  `galoisExtensionCount_padic_permFour`: explicit evaluation of `ν(ℚ_[p], S₄)` (`3` if `p = 2` and
  `0` if `p > 2`).
* `Papers.«arxiv-2207.06575».galoisExtensionCount_padic_perm_of_five_le`,
  `galoisExtensionCount_padic_alternating_of_five_le`: vanishing
  `ν(ℚ_[p], S_n) = ν(ℚ_[p], A_n) = 0` for `n ≥ 5`.
* `Papers.«arxiv-2207.06575».not_exists_isPrimitiveRoot_four_padicTwo`,
  `galoisExtensionCount_padicTwo_dihedralFour`,
  `exists_dyadic_with_fourth_roots_of_unity`,
  `cyclotomicFour_padicTwo_counts`: concrete evaluations on `ℚ_[2]` (`μ_4 ⊈ ℚ_[2]`,
  `ν(ℚ_[2], D₈) = 18`) and `CyclotomicField 4 ℚ_[2]` (`μ_4 ⊆ ℚ_[2](ζ_4)`,
  `[ℚ_[2](ζ_4) : ℚ_[2]] = 2`, `|Ab(4)| = 155`, `ν(ℚ_[2](ζ_4), D₈) = 180`).

## Source correspondence

* `main.tex`:
  - Section 1 (Introduction, residue degree divisibility `f ∣ m`):
    `finrank_zmod_residueField_dvd_finrank_padic`.
  - Section 5, Example 5.1(1):
    `not_exists_isPrimitiveRoot_three_padicThree`,
    `exists_isPrimitiveRoot_three_padic_iff`,
    `galoisExtensionCount_padicThree_permThree`,
    `galoisExtensionCount_padic_permThree_of_mod_three_eq_one`,
    `galoisExtensionCount_padic_permThree_of_mod_three_eq_two`,
    `galoisExtensionCount_padic_permThree`,
    `galoisExtensionCount_padicTwo_permThree`,
    `galoisExtensionCount_padicFive_permThree`,
    `galoisExtensionCount_padicSeven_permThree`.
  - Section 5, Example 5.1(2):
    `galoisExtensionCount_padicTwo_alternatingFour`,
    `galoisExtensionCount_padic_alternatingFour_of_two_lt`,
    `galoisExtensionCount_padic_alternatingFour`.
  - Section 5, Example 5.1(3):
    `galoisExtensionCount_padicTwo_permFour`,
    `galoisExtensionCount_padic_permFour_of_two_lt`,
    `galoisExtensionCount_padic_permFour`.
  - Section 5, Example 5.1(4):
    `galoisExtensionCount_padic_perm_of_five_le`,
    `galoisExtensionCount_padic_alternating_of_five_le`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_06575

open ValuativeRel TauCeti

/-! ### 1. Residue degree divisibility -/

section ResidueDegreeDivisibility

/-- For any finite extension `F / ℚ_[p]`, the residue field degree `[𝓀[F] : ZMod p]` divides the
extension degree `[F : ℚ_[p]]`. -/
theorem finrank_zmod_residueField_dvd_finrank_padic
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p] [Module (ZMod p) 𝓀[F]] :
    Module.finrank (ZMod p) 𝓀[F] ∣ Module.finrank ℚ_[p] F :=
  ⟨absoluteRamificationIndex F p,
    (residueField_zmod_finrank_mul_absoluteRamificationIndex_eq F p).symm⟩

end ResidueDegreeDivisibility

/-! ### 2. Primitive roots of unity in `ℚ_[p]` -/

section PadicRootsOfUnity

private lemma rat_sq_ne_inv_prime {n : ℕ} (hn : n.Prime) (r : ℚ) : r ^ 2 ≠ (n : ℚ)⁻¹ := by
  intro hsq
  have hden_nz : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hn_nz : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
  have hrat : (n : ℚ) * (r.num : ℚ) ^ 2 = (r.den : ℚ) ^ 2 := by
    have hdiv := Rat.num_div_den r
    rw [← hdiv] at hsq
    field_simp at hsq
    linarith
  have hint : (n : ℤ) * r.num ^ 2 = (r.den : ℤ) ^ 2 := by exact_mod_cast hrat
  have hnat : n * r.num.natAbs ^ 2 = r.den ^ 2 := by
    have habs : (r.num.natAbs : ℤ) ^ 2 = r.num ^ 2 := Int.natAbs_sq r.num
    rw [← habs] at hint
    exact_mod_cast hint
  have hdvd_den : n ∣ r.den := hn.dvd_of_dvd_pow ⟨r.num.natAbs ^ 2, hnat.symm⟩
  obtain ⟨k, hk⟩ := hdvd_den
  have hnum_sq : r.num.natAbs ^ 2 = n * k ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hn.pos
    calc n * r.num.natAbs ^ 2 = r.den ^ 2 := hnat
      _ = (n * k) ^ 2 := by rw [hk]
      _ = n * (n * k ^ 2) := by ring
  have hdvd_num : n ∣ r.num.natAbs := hn.dvd_of_dvd_pow ⟨k ^ 2, hnum_sq⟩
  exact hn.not_dvd_one (r.reduced ▸ Nat.dvd_gcd hdvd_num ⟨k, hk⟩)

private lemma padicNormE_pow {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    ∀ k : ℕ, padicNormE (x ^ k) = padicNormE x ^ k
  | 0 => by
    have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
    simp [padicNormE.map_one]
  | k + 1 => by rw [pow_succ, pow_succ, padicNormE.map_mul, padicNormE_pow x k]

private lemma padicNormE_eq_one_of_pow_eq_one {p : ℕ} [Fact p.Prime] {ζ : ℚ_[p]} {k : ℕ}
    (hk : 0 < k) (hpow : ζ ^ k = 1) :
    padicNormE ζ = 1 := by
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have h1 : padicNormE ζ ^ k = 1 := by rw [← padicNormE_pow, hpow, padicNormE.map_one]
  have h0 : 0 ≤ padicNormE ζ := padicNormE.nonneg ζ
  rcases lt_trichotomy (padicNormE ζ) 1 with hlt | heq | hgt
  · exact absurd h1 (pow_lt_one₀ h0 hlt hk.ne').ne
  · exact heq
  · exact absurd h1 (one_lt_pow₀ hgt hk.ne').ne'

private lemma padicNormE_natCast_prime (p : ℕ) [Fact p.Prime] :
    padicNormE (p : ℚ_[p]) = (p : ℚ)⁻¹ := by
  apply Rat.cast_injective (α := ℝ)
  rw [Padic.padicNormE.is_norm, Padic.norm_p, Rat.cast_inv, Rat.cast_natCast]

/-- The `3`-adic field `ℚ_[3]` contains no primitive `3`-rd root of unity. -/
theorem not_exists_isPrimitiveRoot_three_padicThree :
    ¬ ∃ ζ : ℚ_[3], IsPrimitiveRoot ζ 3 := by
  rintro ⟨ζ, hζ⟩
  have hsum : 1 + ζ + ζ ^ 2 = 0 := by
    have hg := hζ.geom_sum_eq_zero (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hg
    simpa [pow_zero, pow_one] using hg
  have hsq : (ζ - 1) ^ 2 = -(3 : ℚ_[3]) * ζ := by linear_combination hsum
  have hnorm_ζ : padicNormE ζ = 1 := padicNormE_eq_one_of_pow_eq_one (by decide) hζ.pow_eq_one
  have hnorm_sq : padicNormE (ζ - 1) ^ 2 = (3 : ℚ)⁻¹ := by
    calc padicNormE (ζ - 1) ^ 2 = padicNormE ((ζ - 1) ^ 2) := (padicNormE_pow _ _).symm
      _ = padicNormE (-(3 : ℚ_[3]) * ζ) := by rw [hsq]
      _ = padicNormE (-(3 : ℚ_[3])) * padicNormE ζ := padicNormE.map_mul _ _
      _ = padicNormE (3 : ℚ_[3]) * 1 := by rw [padicNormE.map_neg, hnorm_ζ]
      _ = (3 : ℚ)⁻¹ := by rw [mul_one]; exact padicNormE_natCast_prime 3
  exact rat_sq_ne_inv_prime (by decide) (padicNormE (ζ - 1)) hnorm_sq

/-- For any prime `p`, `ℚ_[p]` contains a primitive `3`-rd root of unity if and only if
`p ≡ 1 (mod 3)`. -/
theorem exists_isPrimitiveRoot_three_padic_iff (p : ℕ) [Fact p.Prime] :
    (∃ ζ : ℚ_[p], IsPrimitiveRoot ζ 3) ↔ p % 3 = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  refine ⟨fun ⟨ζ, hζ⟩ ↦ ?_, fun hp1 ↦ ?_⟩
  · have hp3 : p ≠ 3 := fun h ↦ by
      subst h
      exact not_exists_isPrimitiveRoot_three_padicThree ⟨ζ, hζ⟩
    have hnorm : ‖ζ‖ ≤ 1 := by
      rw [← Padic.padicNormE.is_norm, padicNormE_eq_one_of_pow_eq_one (by decide) hζ.pow_eq_one,
        Rat.cast_one]
    let u : ℤ_[p] := ⟨ζ, hnorm⟩
    have hu_sum : 1 + u + u ^ 2 = 0 := by
      apply Subtype.ext
      have hg := hζ.geom_sum_eq_zero (by decide)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hg
      push_cast
      simpa [u, pow_zero, pow_one] using hg
    have hu_pow : u ^ 3 = 1 := by
      apply Subtype.ext
      push_cast
      exact hζ.pow_eq_one
    let z : ZMod p := PadicInt.toZMod u
    have hz_sum : 1 + z + z ^ 2 = 0 := by
      have := congrArg (PadicInt.toZMod (p := p)) hu_sum
      simpa [z] using this
    have hz_pow : z ^ 3 = 1 := by
      have := congrArg (PadicInt.toZMod (p := p)) hu_pow
      simpa [z] using this
    let zu : (ZMod p)ˣ := ⟨z, z ^ 2, by linear_combination hz_pow, by linear_combination hz_pow⟩
    have hzu_pow : zu ^ 3 = 1 := Units.ext (by simpa [zu] using hz_pow)
    have hzu_ne : zu ≠ 1 := fun h1 ↦ by
      have hz1 : z = 1 := congrArg Units.val h1
      rw [hz1] at hz_sum
      have h30 : ((3 : ℕ) : ZMod p) = 0 := by
        rw [show ((3 : ℕ) : ZMod p) = 1 + 1 + 1 ^ 2 by norm_num]
        exact hz_sum
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h30
      rcases (Nat.dvd_prime (by decide)).mp hdvd with rfl | rfl
      · exact hp_prime.ne_one rfl
      · exact hp3 rfl
    have hord_dvd : orderOf zu ∣ 3 := orderOf_dvd_of_pow_eq_one hzu_pow
    have hord : orderOf zu = 3 := by
      rcases (Nat.dvd_prime (by decide)).mp hord_dvd with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) hzu_ne
      · exact h3
    have hdvd_card : 3 ∣ Fintype.card (ZMod p)ˣ := hord ▸ orderOf_dvd_card (x := zu)
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime] at hdvd_card
    omega
  · have hdvd : 3 ∣ p - 1 := by omega
    have hne : p - 1 ≠ 0 := by omega
    have hcard : Nat.card (rootsOfUnity (p - 1) ℤ_[p]) = p - 1 :=
      TauCeti.card_rootsOfUnity_padicInt p
    have : Finite (rootsOfUnity (p - 1) ℤ_[p]) :=
      Nat.finite_of_card_ne_zero (hcard.trans_ne hne)
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := rootsOfUnity (p - 1) ℤ_[p]) 3
      (by rwa [hcard])
    let ζ : ℚ_[p] := algebraMap ℤ_[p] ℚ_[p] ((g : ℤ_[p]ˣ) : ℤ_[p])
    have hinj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := Subtype.val_injective
    have hord : orderOf ζ = 3 := by
      rw [show ζ = (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom ((g : ℤ_[p]ˣ) : ℤ_[p]) from rfl,
        orderOf_injective (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom hinj,
        orderOf_units, Subgroup.orderOf_coe, hg]
    exact ⟨ζ, IsPrimitiveRoot.iff_orderOf.mpr hord⟩

/-- When `p ≡ 1 (mod 3)`, `ℚ_[p]` contains a primitive `3`-rd root of unity. -/
theorem exists_isPrimitiveRoot_three_padic_of_mod_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 1) :
    ∃ ζ : ℚ_[p], IsPrimitiveRoot ζ 3 :=
  (exists_isPrimitiveRoot_three_padic_iff p).mpr hp

/-- When `p ≡ 2 (mod 3)`, `ℚ_[p]` contains no primitive `3`-rd root of unity. -/
theorem not_exists_isPrimitiveRoot_three_padic_of_mod_eq_two {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 2) :
    ¬ ∃ ζ : ℚ_[p], IsPrimitiveRoot ζ 3 := by
  rw [exists_isPrimitiveRoot_three_padic_iff, hp]
  decide

/-- The `2`-adic field `ℚ_[2]` contains no primitive `3`-rd root of unity. -/
theorem not_exists_isPrimitiveRoot_three_padicTwo :
    ¬ ∃ ζ : ℚ_[2], IsPrimitiveRoot ζ 3 :=
  not_exists_isPrimitiveRoot_three_padic_of_mod_eq_two rfl

/-- The `2`-adic field `ℚ_[2]` contains no primitive `4`-th root of unity. -/
theorem not_exists_isPrimitiveRoot_four_padicTwo :
    ¬ ∃ ζ : ℚ_[2], IsPrimitiveRoot ζ 4 := by
  rintro ⟨ζ, hζ⟩
  have hpow4 : ζ ^ 4 = 1 := hζ.pow_eq_one
  have hne2 : ζ ^ 2 ≠ 1 := fun h2 ↦ by
    have hdvd : 4 ∣ 2 := hζ.dvd_of_pow_eq_one 2 h2
    omega
  have hsq_neg : ζ ^ 2 = -1 := by
    have hfac : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination hpow4
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hne2
    · exact eq_neg_of_add_eq_zero_left h
  have hsq : (ζ + 1) ^ 2 = (2 : ℚ_[2]) * ζ := by linear_combination hsq_neg
  have hnorm_ζ : padicNormE ζ = 1 := padicNormE_eq_one_of_pow_eq_one (by decide) hpow4
  have hnorm_sq : padicNormE (ζ + 1) ^ 2 = (2 : ℚ)⁻¹ := by
    calc padicNormE (ζ + 1) ^ 2 = padicNormE ((ζ + 1) ^ 2) := (padicNormE_pow _ _).symm
      _ = padicNormE ((2 : ℚ_[2]) * ζ) := by rw [hsq]
      _ = padicNormE (2 : ℚ_[2]) * padicNormE ζ := padicNormE.map_mul _ _
      _ = (2 : ℚ)⁻¹ := by rw [hnorm_ζ, mul_one]; exact padicNormE_natCast_prime 2
  exact rat_sq_ne_inv_prime (by decide) (padicNormE (ζ + 1)) hnorm_sq

end PadicRootsOfUnity

/-! ### 3. Explicit Galois extension counts over `ℚ_[p]` -/

section PadicExtensionCounts

@[instance_reducible]
private def instFinitePadicExtensionSelf (p : ℕ) [Fact p.Prime] : FinitePadicExtension ℚ_[p] p :=
  { algebra := Algebra.id ℚ_[p]
    toModuleFinite := inferInstance
    toValuativeExtension := inferInstance }

private lemma finrank_padic_self (p : ℕ) [Fact p.Prime] : Module.finrank ℚ_[p] ℚ_[p] = 1 := by
  have : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  exact Module.finrank_self ℚ_[p]

/-- Over `ℚ_[3]`, there are exactly `6` Galois extensions with Galois group `S₃`. -/
theorem galoisExtensionCount_padicThree_permThree :
    galoisExtensionCount ℚ_[3] (Equiv.Perm (Fin 3)) = 6 := by
  let _ : FinitePadicExtension ℚ_[3] 3 := instFinitePadicExtensionSelf 3
  rw [galoisExtensionCount_permThree_of_padicThree_of_not_isPrimitiveRoot ℚ_[3]
    not_exists_isPrimitiveRoot_three_padicThree, finrank_padic_self 3]
  decide

/-- For any prime `p ≡ 1 (mod 3)`, `ℚ_[p]` admits no `S₃`-Galois extension. -/
theorem galoisExtensionCount_padic_permThree_of_mod_three_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 1) :
    galoisExtensionCount ℚ_[p] (Equiv.Perm (Fin 3)) = 0 := by
  let _ : FinitePadicExtension ℚ_[p] p := instFinitePadicExtensionSelf p
  exact galoisExtensionCount_permThree_of_ne_three_of_isPrimitiveRoot ℚ_[p] p (by omega)
    (exists_isPrimitiveRoot_three_padic_of_mod_eq_one hp)

/-- For any prime `p ≡ 2 (mod 3)`, `ℚ_[p]` admits a unique `S₃`-Galois extension. -/
theorem galoisExtensionCount_padic_permThree_of_mod_three_eq_two {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 2) :
    galoisExtensionCount ℚ_[p] (Equiv.Perm (Fin 3)) = 1 := by
  let _ : FinitePadicExtension ℚ_[p] p := instFinitePadicExtensionSelf p
  exact galoisExtensionCount_permThree_of_ne_three_of_not_isPrimitiveRoot ℚ_[p] p (by omega)
    (not_exists_isPrimitiveRoot_three_padic_of_mod_eq_two hp)

/-- Complete evaluation of `ν(ℚ_[p], S₃)` for an arbitrary prime `p`: `6` if `p = 3`, `0` if
`p ≡ 1 (mod 3)`, and `1` if `p ≡ 2 (mod 3)`. -/
theorem galoisExtensionCount_padic_permThree (p : ℕ) [Fact p.Prime] :
    galoisExtensionCount ℚ_[p] (Equiv.Perm (Fin 3)) =
      if p = 3 then 6 else if p % 3 = 1 then 0 else 1 := by
  split_ifs with hp3 hp1
  · subst hp3
    exact galoisExtensionCount_padicThree_permThree
  · exact galoisExtensionCount_padic_permThree_of_mod_three_eq_one hp1
  · have hp_prime : p.Prime := Fact.out
    have hndvd : ¬ 3 ∣ p := fun hdvd ↦ by
      rcases (Nat.dvd_prime hp_prime).mp hdvd with h | h
      · exact absurd h (by decide)
      · exact hp3 h.symm
    have hp2 : p % 3 = 2 := by omega
    exact galoisExtensionCount_padic_permThree_of_mod_three_eq_two hp2

/-- Over `ℚ_[2]`, there is a unique `S₃`-Galois extension. -/
theorem galoisExtensionCount_padicTwo_permThree :
    galoisExtensionCount ℚ_[2] (Equiv.Perm (Fin 3)) = 1 :=
  galoisExtensionCount_padic_permThree_of_mod_three_eq_two rfl

/-- Over `ℚ_[2]`, there is a unique `A₄`-Galois extension. -/
theorem galoisExtensionCount_padicTwo_alternatingFour :
    galoisExtensionCount ℚ_[2] (alternatingGroup (Fin 4)) = 1 := by
  let _ : FinitePadicExtension ℚ_[2] 2 := instFinitePadicExtensionSelf 2
  rw [galoisExtensionCount_alternatingFour_of_not_isPrimitiveRoot ℚ_[2]
    not_exists_isPrimitiveRoot_three_padicTwo, finrank_padic_self 2]
  decide

/-- For any odd prime `p > 2`, `ℚ_[p]` admits no `A₄`-Galois extension. -/
theorem galoisExtensionCount_padic_alternatingFour_of_two_lt {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) :
    galoisExtensionCount ℚ_[p] (alternatingGroup (Fin 4)) = 0 := by
  let _ : FinitePadicExtension ℚ_[p] p := instFinitePadicExtensionSelf p
  exact galoisExtensionCount_alternatingFour_eq_zero_of_three_le ℚ_[p] p hp

/-- Complete evaluation of `ν(ℚ_[p], A₄)` for an arbitrary prime `p`: `1` if `p = 2` and `0`
otherwise. -/
theorem galoisExtensionCount_padic_alternatingFour (p : ℕ) [Fact p.Prime] :
    galoisExtensionCount ℚ_[p] (alternatingGroup (Fin 4)) = if p = 2 then 1 else 0 := by
  split_ifs with hp2
  · subst hp2
    exact galoisExtensionCount_padicTwo_alternatingFour
  · have hp_prime : p.Prime := Fact.out
    have hp_gt : 2 < p := by
      have := hp_prime.two_le
      omega
    exact galoisExtensionCount_padic_alternatingFour_of_two_lt hp_gt

/-- Over `ℚ_[2]`, there are exactly `3` Galois extensions with Galois group `S₄`. -/
theorem galoisExtensionCount_padicTwo_permFour :
    galoisExtensionCount ℚ_[2] (Equiv.Perm (Fin 4)) = 3 := by
  let _ : FinitePadicExtension ℚ_[2] 2 := instFinitePadicExtensionSelf 2
  rw [galoisExtensionCount_permFour_of_padicTwo_of_not_isPrimitiveRoot ℚ_[2]
    not_exists_isPrimitiveRoot_three_padicTwo, finrank_padic_self 2]
  decide

/-- For any odd prime `p > 2`, `ℚ_[p]` admits no `S₄`-Galois extension. -/
theorem galoisExtensionCount_padic_permFour_of_two_lt {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    galoisExtensionCount ℚ_[p] (Equiv.Perm (Fin 4)) = 0 := by
  let _ : FinitePadicExtension ℚ_[p] p := instFinitePadicExtensionSelf p
  exact galoisExtensionCount_permFour_eq_zero_of_three_le ℚ_[p] p hp

/-- Complete evaluation of `ν(ℚ_[p], S₄)` for an arbitrary prime `p`: `3` if `p = 2` and `0`
otherwise. -/
theorem galoisExtensionCount_padic_permFour (p : ℕ) [Fact p.Prime] :
    galoisExtensionCount ℚ_[p] (Equiv.Perm (Fin 4)) = if p = 2 then 3 else 0 := by
  split_ifs with hp2
  · subst hp2
    exact galoisExtensionCount_padicTwo_permFour
  · have hp_prime : p.Prime := Fact.out
    have hp_gt : 2 < p := by
      have := hp_prime.two_le
      omega
    exact galoisExtensionCount_padic_permFour_of_two_lt hp_gt

/-- For any prime `p` and any `n ≥ 5`, `ℚ_[p]` admits no `S_n`-Galois extension. -/
theorem galoisExtensionCount_padic_perm_of_five_le (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 5 ≤ n) :
    galoisExtensionCount ℚ_[p] (Equiv.Perm (Fin n)) = 0 :=
  galoisExtensionCount_perm_eq_zero ℚ_[p] hn

/-- For any prime `p` and any `n ≥ 5`, `ℚ_[p]` admits no `A_n`-Galois extension. -/
theorem galoisExtensionCount_padic_alternating_of_five_le (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 5 ≤ n) :
    galoisExtensionCount ℚ_[p] (alternatingGroup (Fin n)) = 0 :=
  galoisExtensionCount_alternating_eq_zero ℚ_[p] hn

/-- Over `ℚ_[2]`, there are `18` Galois extensions with Galois group `D₈`. -/
theorem galoisExtensionCount_padicTwo_dihedralFour :
    galoisExtensionCount ℚ_[2] (DihedralGroup 4) = 18 := by
  let _ : FinitePadicExtension ℚ_[2] 2 := instFinitePadicExtensionSelf 2
  rw [galoisExtensionCount_dihedralFour_of_not_isPrimitiveRoot ℚ_[2]
    not_exists_isPrimitiveRoot_four_padicTwo,
    natCard_residueField_pow_absoluteRamificationIndex_eq ℚ_[2] 2, finrank_padic_self 2]
  decide

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over `ℚ_[5]`, there is a unique `S₃`-Galois extension. -/
theorem galoisExtensionCount_padicFive_permThree :
    galoisExtensionCount ℚ_[5] (Equiv.Perm (Fin 3)) = 1 :=
  galoisExtensionCount_padic_permThree_of_mod_three_eq_two rfl

/-- Over `ℚ_[7]`, there are no `S₃`-Galois extensions. -/
theorem galoisExtensionCount_padicSeven_permThree :
    galoisExtensionCount ℚ_[7] (Equiv.Perm (Fin 3)) = 0 :=
  galoisExtensionCount_padic_permThree_of_mod_three_eq_one rfl

end PadicExtensionCounts

/-! ### 4. Dyadic cyclotomic witness with `4`-th roots of unity -/

section DyadicFourthRootsWitness

/-- The cyclotomic extension `CyclotomicField 4 ℚ_[2]` carries a canonical nonarchimedean local
field structure as a finite extension of `ℚ_[2]` containing a primitive `4`-th root of unity. -/
theorem exists_dyadic_with_fourth_roots_of_unity :
    ∃ (_ : ValuativeRel (CyclotomicField 4 ℚ_[2]))
      (_ : TopologicalSpace (CyclotomicField 4 ℚ_[2]))
      (_ : IsNonarchimedeanLocalField (CyclotomicField 4 ℚ_[2]))
      (_ : FinitePadicExtension (CyclotomicField 4 ℚ_[2]) 2),
      ∃ ζ : CyclotomicField 4 ℚ_[2], IsPrimitiveRoot ζ 4 := by
  have : NeZero ((4 : ℕ) : ℚ_[2]) := ⟨Nat.cast_ne_zero.mpr (by decide)⟩
  have hζ : ∃ ζ : CyclotomicField 4 ℚ_[2], IsPrimitiveRoot ζ 4 :=
    ⟨IsCyclotomicExtension.zeta 4 ℚ_[2] (CyclotomicField 4 ℚ_[2]),
      IsCyclotomicExtension.zeta_spec 4 ℚ_[2] (CyclotomicField 4 ℚ_[2])⟩
  have : Module.Finite ℚ_[2] (CyclotomicField 4 ℚ_[2]) :=
    IsCyclotomicExtension.finiteDimensional {4} ℚ_[2] (CyclotomicField 4 ℚ_[2])
  obtain ⟨vL, tL, hLF, _, ⟨hFPE⟩, _⟩ :=
    TauCeti.mixed_char_realization_of_finiteExtension 2 (CyclotomicField 4 ℚ_[2])
  exact ⟨vL, tL, hLF, hFPE, hζ⟩

/-- Concrete degree, quartic abelian count, and `D₈`-extension count on the dyadic cyclotomic
local field `CyclotomicField 4 ℚ_[2]`: `[L : ℚ_[2]] = 2`, `|Ab(4)| = 155`, and
`ν(L, D₈) = 180`. -/
theorem cyclotomicFour_padicTwo_counts :
    ∃ (_ : ValuativeRel (CyclotomicField 4 ℚ_[2]))
      (_ : TopologicalSpace (CyclotomicField 4 ℚ_[2]))
      (_ : IsNonarchimedeanLocalField (CyclotomicField 4 ℚ_[2]))
      (_ : FinitePadicExtension (CyclotomicField 4 ℚ_[2]) 2),
      (∃ ζ : CyclotomicField 4 ℚ_[2], IsPrimitiveRoot ζ 4) ∧
      Module.finrank ℚ_[2] (CyclotomicField 4 ℚ_[2]) = 2 ∧
      (abelianExtensionSet (CyclotomicField 4 ℚ_[2]) 4).ncard = 155 ∧
      galoisExtensionCount (CyclotomicField 4 ℚ_[2]) (DihedralGroup 4) = 180 := by
  have : NeZero ((4 : ℕ) : ℚ_[2]) := ⟨Nat.cast_ne_zero.mpr (by decide)⟩
  have hζ : ∃ ζ : CyclotomicField 4 ℚ_[2], IsPrimitiveRoot ζ 4 :=
    ⟨IsCyclotomicExtension.zeta 4 ℚ_[2] (CyclotomicField 4 ℚ_[2]),
      IsCyclotomicExtension.zeta_spec 4 ℚ_[2] (CyclotomicField 4 ℚ_[2])⟩
  have halg_fin : Module.Finite ℚ_[2] (CyclotomicField 4 ℚ_[2]) :=
    IsCyclotomicExtension.finiteDimensional {4} ℚ_[2] (CyclotomicField 4 ℚ_[2])
  have hcyc_pow : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ_[2] (CyclotomicField 4 ℚ_[2]) := by
    change IsCyclotomicExtension {4} ℚ_[2] (CyclotomicField 4 ℚ_[2])
    infer_instance
  have hfin_std : Module.finrank ℚ_[2] (CyclotomicField 4 ℚ_[2]) = 2 := by
    simpa using TauCeti.finrank_cyclotomic_prime_pow_ratPadic 2 (CyclotomicField 4 ℚ_[2]) 1
  have : Nontrivial ℚ_[2] := DivisionRing.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[2] (CyclotomicField 4 ℚ_[2]) :=
    Algebra.IsAlgebraic.of_finite ℚ_[2] (CyclotomicField 4 ℚ_[2])
  let vL : ValuativeRel (CyclotomicField 4 ℚ_[2]) :=
    algebraicExtensionValuativeRel ℚ_[2] (CyclotomicField 4 ℚ_[2])
  let tL : TopologicalSpace (CyclotomicField 4 ℚ_[2]) :=
    algebraicExtensionNormedFieldTopology ℚ_[2] (CyclotomicField 4 ℚ_[2])
  have hLF : IsNonarchimedeanLocalField (CyclotomicField 4 ℚ_[2]) :=
    finiteExtension_isNonarchimedeanLocalField ℚ_[2] (CyclotomicField 4 ℚ_[2])
  have hVE : ValuativeExtension ℚ_[2] (CyclotomicField 4 ℚ_[2]) :=
    algebraicExtension_valuativeExtension ℚ_[2] (CyclotomicField 4 ℚ_[2])
  let hFPE : FinitePadicExtension (CyclotomicField 4 ℚ_[2]) 2 :=
    FinitePadicExtension.ofInstances (CyclotomicField 4 ℚ_[2]) 2
  have hqe : Nat.card 𝓀[CyclotomicField 4 ℚ_[2]] ^
      absoluteRamificationIndex (CyclotomicField 4 ℚ_[2]) 2 = 4 := by
    rw [natCard_residueField_pow_absoluteRamificationIndex_eq (CyclotomicField 4 ℚ_[2]) 2,
      hfin_std]
    decide
  have hq2e : Nat.card 𝓀[CyclotomicField 4 ℚ_[2]] ^
      (2 * absoluteRamificationIndex (CyclotomicField 4 ℚ_[2]) 2) = 16 := by
    rw [mul_comm, pow_mul, hqe]
    decide
  have hAb : (abelianExtensionSet (CyclotomicField 4 ℚ_[2]) 4).ncard = 155 := by
    rw [abelianExtensionCount_four_of_exists_isPrimitiveRoot (CyclotomicField 4 ℚ_[2]) hζ,
      hq2e, hqe]
  have hD8 : galoisExtensionCount (CyclotomicField 4 ℚ_[2]) (DihedralGroup 4) = 180 := by
    rw [galoisExtensionCount_dihedralFour_of_isPrimitiveRoot (CyclotomicField 4 ℚ_[2]) hζ, hqe]
  exact ⟨vL, tL, hLF, hFPE, hζ, hfin_std, hAb, hD8⟩

end DyadicFourthRootsWitness

end Papers.arxiv_2207_06575

end
