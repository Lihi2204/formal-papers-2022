module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik Amir, Yang-Hui He, Kyu-Hwan Lee,
   Thomas Oliver, Eldar Sultanow, "Machine Learning Class Numbers of Real Quadratic Fields",
   arXiv:2209.09283v1 (v1), https://arxiv.org/abs/2209.09283, DOI:
   https://doi.org/10.1142/S2810939223500016. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.SumTwoSquares
public import Papers.arxiv_2209_09283.DedekindZeta
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.RamifiedPrimes
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Real.FixedField
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.GenusCharacter
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Real
public import TauCeti.NumberTheory.Multiquadratic.GenusField
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.OrdinaryTwoRank
public import TauCeti.NumberTheory.Multiquadratic.Unramified.NarrowGenusField
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand

/-!
# Genus fields and `2`-rank formulas for real quadratic fields

This module formalizes the genus-field structure and class-number parity results of Section 2.2
(`\label{genus}`, `\eqref{explicitGd}`, `\eqref{gdkd}`, `\label{iff}`) of Amir, He, Lee, Oliver,
and Sultanow, *Machine learning class numbers of real quadratic fields* (`arXiv:2209.09283v1`),
under standard Lean axioms.

For a real quadratic field `K_d = ℚ(√d)` with `d > 1` square-free and discriminant `D = quadDisc d`
factored into prime discriminants `D = d_1 ⋯ d_t` (`t = ω(D)`), we establish the explicit extended
and ordinary genus fields, their Galois group isomorphisms with the `2`-elementary quotients of the
narrow and ordinary class groups and with `(ℤ/2ℤ)^{t - 1}` and `(ℤ/2ℤ)^s`, the `2`-rank formula in
terms of sums of two squares, and the odd class-number criteria in terms of both prime
discriminants and prime factorizations of `d`.

## Main declarations

* `Papers.«arxiv-2209.09283».ramifiedPrimeCount`: number `n_d = t = ω(D)` of rational primes
  ramified in `K_d` (Section 2.2, line 291).
* `Papers.«arxiv-2209.09283».isNarrowGenusField_quadField`, `isGenusField_quadField`,
  `mem_map_candidateGenusFieldReal_iff_star_eq`: explicit extended and ordinary genus fields
  `E_d^+ = ℚ(√d_1, …, √d_t)` and `E_d = E_d^+ ∩ ℝ` (`\eqref{explicitGd}`).
* `Papers.«arxiv-2209.09283».autCandidateGenusFieldEquivNarrowClassQuotient`,
  `narrowClassQuotientEquivFinZModTwo`, `autCandidateGenusFieldEquivFinZModTwo`,
  `narrowTwoRank_quadField`: `Gal(E_d^+/K_d) ≃* C_d^+/2C_d^+ ≃* (ℤ/2ℤ)^{t - 1}` (`\eqref{gdkd}`).
* `Papers.«arxiv-2209.09283».autCandidateGenusFieldRealEquivClassQuotient`,
  `ordinaryClassQuotientEquivFinZModTwo`, `autCandidateGenusFieldRealEquivFinZModTwo`,
  `isSumOfTwoSquares_iff_forall_genusPrimeDiscriminants_pos`,
  `two_le_ramifiedPrimeCount_of_not_isSumOfTwoSquares`, `twoRank_quadField_of_isSumOfTwoSquares`,
  `twoRank_quadField_of_not_isSumOfTwoSquares`, `twoRank_quadField_eq_ite`:
  `Gal(E_d/K_d) ≃* C_d/2C_d ≃* (ℤ/2ℤ)^s` and `s ∈ {t - 1, t - 2}` (`\eqref{gdkd}`).
* `Papers.«arxiv-2209.09283».odd_classNumberQuad_iff_twoRank_eq_zero`,
  `ramifiedPrimeCount_eq_one_iff`, `odd_classNumberQuad_iff`, `odd_classNumberQuad_iff_radicand`:
  characterizations of odd class numbers `h_d` (`\label{iff}`).

## Source correspondence

* `MLCN.tex`, Section 2.2 (`\label{genus}`, `\eqref{explicitGd}`,
  `\eqref{gdkd}`, `\label{iff}`, lines 275–300, 311).
-/

public section

open Module NumberField Polynomial TauCeti.Multiquadratic
open scoped NumberField

namespace Papers.arxiv_2209_09283

attribute [local instance] Classical.propDecidable

universe v

private lemma not_isSquare_of_squarefree_of_one_lt {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    ¬ IsSquare d :=
  Rat.isSquare_intCast_iff.not.mp (not_isSquare_intCast_of_squarefree_of_ne_one hsf (by omega))

private lemma not_isSquare_ratCast_of_squarefree_of_one_lt {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) : ¬ IsSquare ((d : ℤ) : ℚ) :=
  not_isSquare_intCast_of_squarefree_of_ne_one hsf (by omega)

/-! ### Number of ramified primes `n_d = t = ω(D)` -/

/-- The number `n_d = t = ω(D)` of distinct rational primes dividing `D = quadDisc d`. -/
@[expose] def ramifiedPrimeCount (d : ℤ) : ℕ := (quadDisc d).natAbs.primeFactors.card

/-- Unfolding equation for `ramifiedPrimeCount`. -/
theorem ramifiedPrimeCount_def (d : ℤ) :
    ramifiedPrimeCount d = (quadDisc d).natAbs.primeFactors.card := rfl

/-- A natural number `p` belongs to the prime factors of `|quadDisc d|` (`d ≠ 0`) iff `p` is prime
and `a_p(d) = 1`. -/
theorem mem_primeFactors_quadDisc_iff_zetaCoeffQuad_eq_one {d : ℤ} (hd0 : d ≠ 0) {p : ℕ} :
    p ∈ (quadDisc d).natAbs.primeFactors ↔ p.Prime ∧ zetaCoeffQuad d p = 1 := by
  have hD0 : (quadDisc d).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero, quadDisc_def]; split_ifs <;> omega
  rw [Nat.mem_primeFactors_of_ne_zero hD0]
  exact and_congr_right fun hp ↦ by
    rw [zetaCoeffQuad_prime_eq_one_iff_dvd d hp, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]

/-- For nonsquare square-free `d`, the prime factors of `|quadDisc d|` coincide as a set with
`NumberField.ramifiedPrimes (QuadField d)`. -/
theorem coe_primeFactors_quadDisc_eq_ramifiedPrimes {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] :
    ((quadDisc d).natAbs.primeFactors : Set ℕ) = NumberField.ramifiedPrimes (QuadField d) := by
  have hD0 := Int.natAbs_ne_zero.mpr (isFundamentalDiscr_quadDisc hsf).ne_zero
  ext p
  simp only [Finset.mem_coe, Nat.mem_primeFactors_of_ne_zero hD0]
  refine ⟨fun ⟨hp, hdvd⟩ ↦ ?_, fun hram ↦ ?_⟩
  · rw [mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant
      QuadraticAlgebra.minpoly_integralSqrt_omega QuadraticAlgebra.adjoin_integralSqrt_omega hsf hp]
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd)
  · have hp := NumberField.prime_of_mem_ramifiedPrimes hram
    rw [mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant
      QuadraticAlgebra.minpoly_integralSqrt_omega QuadraticAlgebra.adjoin_integralSqrt_omega
      hsf hp] at hram
    exact ⟨hp, Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hram)⟩

/-- For square-free nonsquare `d`, `ramifiedPrimeCount d` equals the number of rational primes
ramified in `QuadField d`. -/
theorem ramifiedPrimeCount_eq_ncard_ramifiedPrimes {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] :
    ramifiedPrimeCount d = (NumberField.ramifiedPrimes (QuadField d)).ncard := by
  rw [ramifiedPrimeCount_def, ← coe_primeFactors_quadDisc_eq_ramifiedPrimes hsf,
    Set.ncard_coe_finset]

/-- For square-free `d ≠ 1`, `ramifiedPrimeCount d` equals `(genusPrimeDiscriminants hsf).card`. -/
theorem ramifiedPrimeCount_eq_card_genusPrimeDiscriminants {d : ℤ} (hsf : Squarefree d)
    (hd1 : d ≠ 1) : ramifiedPrimeCount d = (genusPrimeDiscriminants hsf).card := by
  have : Fact (¬ IsSquare d) := ⟨Rat.isSquare_intCast_iff.not.mp
    (not_isSquare_intCast_of_squarefree_of_ne_one hsf hd1)⟩
  rw [ramifiedPrimeCount_eq_ncard_ramifiedPrimes hsf,
    card_genusPrimeDiscriminants_eq_ncard_ramifiedPrimes
      QuadraticAlgebra.minpoly_integralSqrt_omega QuadraticAlgebra.adjoin_integralSqrt_omega hsf]

/-- Every integer `d > 1` has at least one prime dividing `quadDisc d` (`n_d ≥ 1`). -/
theorem one_le_ramifiedPrimeCount {d : ℤ} (hd : 1 < d) : 1 ≤ ramifiedPrimeCount d := by
  rw [ramifiedPrimeCount_def, Finset.one_le_card]
  have hD : 1 < (quadDisc d).natAbs := by rw [quadDisc_def]; split_ifs <;> omega
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hD.ne'
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩

/-! ### Explicit genus fields and Galois `2`-ranks -/

/-- For square-free `d > 1`, `candidateGenusField hsf` is the narrow (extended) genus field
`E_d^+ = ℚ(√d_1, …, √d_t)` of `K_d = ℚ(√d)`. -/
theorem isNarrowGenusField_quadField {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    IsNarrowGenusField d (candidateGenusField hsf) (candidateGenusFieldBaseRoot hsf) :=
  isNarrowGenusField_candidateGenusField hsf (not_isSquare_ratCast_of_squarefree_of_one_lt hsf hd)

/-- For square-free `d > 1`, `candidateGenusFieldReal hsf` is the ordinary genus field `E_d` of
`K_d = ℚ(√d)`. -/
theorem isGenusField_quadField {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    IsGenusField.{0, v} d (candidateGenusFieldReal hsf)
      (candidateGenusFieldRealBaseRoot hsf (by omega)) :=
  isGenusField_candidateGenusFieldReal hsf (not_isSquare_ratCast_of_squarefree_of_one_lt hsf hd)
    (by omega)

/-- Under the canonical embedding into `ℂ`, the elements of `candidateGenusFieldReal hsf` are
precisely the complex-conjugation-invariant (real) elements of `candidateGenusField hsf`. -/
theorem mem_map_candidateGenusFieldReal_iff_star_eq {d : ℤ} (hsf : Squarefree d) (z : ℂ) :
    z ∈ (candidateGenusFieldReal hsf).map (candidateGenusField hsf).val ↔
      z ∈ candidateGenusField hsf ∧ star z = z :=
  mem_map_candidateGenusFieldReal_iff hsf z

/-- For square-free `d > 1`, the Galois group `Gal(E_d^+/K_d)` is isomorphic to the elementary
`2`-quotient `C_d^+/2C_d^+` of the narrow class group of `K_d`. -/
noncomputable def autCandidateGenusFieldEquivNarrowClassQuotient {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) :
    (candidateGenusField hsf ≃ₐ[candidateGenusFieldBase hsf] candidateGenusField hsf) ≃*
      Multiplicative
        (NumberField.NarrowClassGroup.ElementaryTwoQuotient (candidateGenusFieldBase hsf)) :=
  autCandidateGenusFieldEquivNarrowElementaryTwoQuotient hsf
    (not_isSquare_ratCast_of_squarefree_of_one_lt hsf hd)

/-- For square-free nonsquare `d`, the `2`-rank of the narrow class group of `QuadField d` equals
`ramifiedPrimeCount d - 1`. -/
theorem narrowTwoRank_quadField {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)] :
    NumberField.NarrowClassGroup.twoRank (QuadField d) = ramifiedPrimeCount d - 1 := by
  rw [narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one QuadraticAlgebra.minpoly_integralSqrt_omega
    QuadraticAlgebra.adjoin_integralSqrt_omega hsf, ramifiedPrimeCount_eq_ncard_ramifiedPrimes hsf]

/-- For square-free nonsquare `d`, the elementary `2`-quotient of the narrow class group of
`QuadField d` is isomorphic to `(ℤ/2ℤ)^{n_d - 1}`. -/
noncomputable def narrowClassQuotientEquivFinZModTwo {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] :
    Multiplicative (NumberField.NarrowClassGroup.ElementaryTwoQuotient (QuadField d)) ≃*
      Multiplicative (Fin (ramifiedPrimeCount d - 1) → ZMod 2) :=
  (Module.finBasisOfFinrankEq (ZMod 2)
    (NumberField.NarrowClassGroup.ElementaryTwoQuotient (QuadField d))
    ((NumberField.NarrowClassGroup.twoRank_def (QuadField d)).symm.trans
      (narrowTwoRank_quadField hsf))).equivFun.toAddEquiv.toMultiplicative

/-- For square-free `d > 1`, `Gal(E_d^+/K_d)` is isomorphic to `(ℤ/2ℤ)^{n_d - 1}`. -/
noncomputable def autCandidateGenusFieldEquivFinZModTwo {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) :
    (candidateGenusField hsf ≃ₐ[candidateGenusFieldBase hsf] candidateGenusField hsf) ≃*
      Multiplicative (Fin (ramifiedPrimeCount d - 1) → ZMod 2) := by
  have hnsq := not_isSquare_ratCast_of_squarefree_of_one_lt hsf hd
  have : NumberField (candidateGenusFieldBase hsf) :=
    NumberField.of_intermediateField (candidateGenusFieldBase hsf)
  have hrank : finrank (ZMod 2)
      (NumberField.NarrowClassGroup.ElementaryTwoQuotient (candidateGenusFieldBase hsf)) =
      ramifiedPrimeCount d - 1 := by
    rw [← NumberField.NarrowClassGroup.twoRank_def,
      narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one (minpoly_candidateGenusFieldBaseGen hsf hnsq)
        (adjoin_candidateGenusFieldBaseGen_eq_top hsf) hsf,
      ← card_genusPrimeDiscriminants_eq_ncard_ramifiedPrimes
        (minpoly_candidateGenusFieldBaseGen hsf hnsq)
        (adjoin_candidateGenusFieldBaseGen_eq_top hsf) hsf,
      ramifiedPrimeCount_eq_card_genusPrimeDiscriminants hsf (by omega)]
  exact (autCandidateGenusFieldEquivNarrowClassQuotient hsf hd).trans
    (Module.finBasisOfFinrankEq (ZMod 2) _ hrank).equivFun.toAddEquiv.toMultiplicative

/-- For square-free `d > 1`, `|Gal(E_d^+/K_d)| = 2^{n_d - 1}`. -/
theorem card_aut_candidateGenusField_over_base {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    Nat.card (candidateGenusField hsf ≃ₐ[candidateGenusFieldBase hsf] candidateGenusField hsf) =
      2 ^ (ramifiedPrimeCount d - 1) := by
  rw [Nat.card_congr (autCandidateGenusFieldEquivFinZModTwo hsf hd).toEquiv,
    Nat.card_congr Multiplicative.toAdd]; simp

/-- For square-free `d > 1`, `Gal(E_d/K_d)` is isomorphic to `C_d/2C_d`. -/
noncomputable def autCandidateGenusFieldRealEquivClassQuotient {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) [Fact (¬ IsSquare d)] :
    let _ : Algebra (candidateGenusFieldBase hsf) (candidateGenusFieldReal hsf) :=
      candidateGenusFieldRealAlgebra hsf (by omega)
    (candidateGenusFieldReal hsf ≃ₐ[candidateGenusFieldBase hsf] candidateGenusFieldReal hsf) ≃*
      Multiplicative (ClassGroup.ElementaryTwoQuotient (𝓞 (QuadField d))) := by
  let _ : Algebra (candidateGenusFieldBase hsf) (candidateGenusFieldReal hsf) :=
    candidateGenusFieldRealAlgebra hsf (by omega)
  have hnsq := not_isSquare_ratCast_of_squarefree_of_one_lt hsf hd
  have : NumberField (candidateGenusFieldBase hsf) :=
    NumberField.of_intermediateField (candidateGenusFieldBase hsf)
  have hmin := minpoly_candidateGenusFieldBaseGen hsf hnsq
  let e : candidateGenusFieldBase hsf ≃ₐ[ℚ] QuadField d :=
    Classical.choice (NumberField.nonempty_algEquiv_quadraticAlgebra
      (NumberField.finrank_rat_eq_two hmin (adjoin_candidateGenusFieldBaseGen_eq_top hsf)) hmin)
  exact (autCandidateGenusFieldRealEquivElementaryTwoQuotient hsf hnsq (by omega)).trans
    (ClassGroup.elementaryTwoQuotientCongr
      e.toRingEquiv.classGroupEquiv).toAddEquiv.toMultiplicative

/-! ### Sum-of-two-squares criterion and ordinary `2`-rank formula (`\eqref{gdkd}`) -/

private lemma injective_oddPrimeDiscriminant : Function.Injective oddPrimeDiscriminant := by
  intro p q h
  have h1 : (oddPrimeDiscriminant p).natAbs = (oddPrimeDiscriminant q).natAbs := by rw [h]
  simpa only [oddPrimeDiscriminant_natAbs] using h1

private lemma oddPrimeDiscriminant_image_spec {n : ℕ} (hsf : Squarefree n) (hn : Odd n) :
    (∀ P ∈ n.primeFactors.image oddPrimeDiscriminant,
        IsPrimeDiscriminant P ∧ ¬ IsEvenPrimeDiscriminant P) ∧
      (∏ P ∈ n.primeFactors.image oddPrimeDiscriminant, P) % 4 = 1 ∧
      (∏ P ∈ n.primeFactors.image oddPrimeDiscriminant, P).natAbs = n := by
  have himg : ∀ P ∈ n.primeFactors.image oddPrimeDiscriminant,
      IsPrimeDiscriminant P ∧ ¬ IsEvenPrimeDiscriminant P := fun P hP ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
    have hpo := Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨isPrimeDiscriminant_oddPrimeDiscriminant (Nat.prime_of_mem_primeFactors hp) hpo,
      not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hpo⟩
  have hprod : ∏ P ∈ n.primeFactors.image oddPrimeDiscriminant, P =
      ∏ p ∈ n.primeFactors, oddPrimeDiscriminant p :=
    Finset.prod_image fun _ _ _ _ h ↦ injective_oddPrimeDiscriminant h
  refine ⟨himg, hprod ▸ prod_oddPrimeDiscriminant_mod_four_eq_one
    fun p hp ↦ Odd.of_dvd_nat hn (Nat.dvd_of_mem_primeFactors hp), ?_⟩
  rw [hprod, Int.natAbs_prod, Finset.prod_congr rfl fun p _ ↦ oddPrimeDiscriminant_natAbs p]
  exact Nat.prod_primeFactors_of_squarefree hsf

private lemma eq_of_natAbs_eq_of_mod_four_eq {x y : ℤ} (h : x.natAbs = y.natAbs)
    (hmod : x % 4 = 1) (hymod : y % 4 = 1) : x = y := by
  rcases Int.natAbs_eq_natAbs_iff.mp h with h1 | h1 <;> omega

private lemma squarefree_not_four_dvd {d : ℤ} (hsf : Squarefree d) : ¬ (4 : ℤ) ∣ d := fun ⟨k, _⟩ ↦
  Int.isUnit_iff.mp (hsf 2 ⟨k, by linarith⟩) |>.elim (by omega) (by omega)

private lemma prod_mod_four_eq_one {s : Finset ℕ} (h : ∀ q ∈ s, q % 4 = 1) :
    (∏ q ∈ s, q) % 4 = 1 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, h a (Finset.mem_insert_self a s),
      ih fun q hq ↦ h q (Finset.mem_insert_of_mem hq)]

private lemma genusPrimeDiscriminants_of_mod_four_eq_one {d : ℤ} (hsf : Squarefree d)
    (hd1 : d % 4 = 1) :
    genusPrimeDiscriminants hsf = d.natAbs.primeFactors.image oddPrimeDiscriminant := by
  obtain ⟨himg, hmod, hnat⟩ := oddPrimeDiscriminant_image_spec (Int.squarefree_natAbs.mpr hsf)
    (Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega)))
  exact genusPrimeDiscriminants_eq hsf (fun P hP ↦ (himg P hP).1)
    ((eq_of_natAbs_eq_of_mod_four_eq hnat hmod hd1).trans
      (fundamentalDiscriminant_of_mod_four_eq_one hd1).symm)

private lemma genusPrimeDiscriminants_of_mod_four_eq_three {d : ℤ} (hsf : Squarefree d)
    (hd3 : d % 4 = 3) :
    genusPrimeDiscriminants hsf =
      insert (-4) (d.natAbs.primeFactors.image oddPrimeDiscriminant) := by
  obtain ⟨himg, hmod, hnat⟩ := oddPrimeDiscriminant_image_spec (Int.squarefree_natAbs.mpr hsf)
    (Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega)))
  have hnotmem : (-4 : ℤ) ∉ d.natAbs.primeFactors.image oddPrimeDiscriminant :=
    fun h ↦ (himg _ h).2 isEvenPrimeDiscriminant_neg_four
  refine genusPrimeDiscriminants_eq hsf (fun P hP ↦ ?_) ?_
  · rcases Finset.mem_insert.mp hP with rfl | hP
    · exact isPrimeDiscriminant_neg_four
    · exact (himg P hP).1
  · rw [Finset.prod_insert hnotmem, fundamentalDiscriminant_of_mod_four_ne_one (by omega),
      eq_of_natAbs_eq_of_mod_four_eq (hnat.trans (Int.natAbs_neg d).symm) hmod (by omega)]
    ring

private lemma genusPrimeDiscriminants_of_mod_four_eq_two {d : ℤ} (hsf : Squarefree d)
    (hd2 : d % 4 = 2) :
    genusPrimeDiscriminants hsf =
      insert (if (d / 2) % 4 = 1 then (8 : ℤ) else -8)
        ((d / 2).natAbs.primeFactors.image oddPrimeDiscriminant) := by
  set k := d / 2
  have hk_eq : d = 2 * k := by omega
  have hksf : Squarefree k := hsf.squarefree_of_dvd ⟨2, by linarith⟩
  obtain ⟨himg, hmod, hnat⟩ := oddPrimeDiscriminant_image_spec (Int.squarefree_natAbs.mpr hksf)
    (Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega)))
  have heven : IsEvenPrimeDiscriminant (if k % 4 = 1 then (8 : ℤ) else -8) := by split_ifs <;> simp
  refine genusPrimeDiscriminants_eq hsf (fun P hP ↦ ?_) ?_
  · rcases Finset.mem_insert.mp hP with rfl | hP
    · exact heven.isPrimeDiscriminant
    · exact (himg P hP).1
  · rw [Finset.prod_insert (fun h ↦ (himg _ h).2 heven),
      fundamentalDiscriminant_of_mod_four_ne_one (by omega)]
    rcases (by omega : k % 4 = 1 ∨ k % 4 = 3) with hk1 | hk3
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1 h, eq_of_natAbs_eq_of_mod_four_eq hnat hmod hk1]
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        eq_of_natAbs_eq_of_mod_four_eq (hnat.trans (Int.natAbs_neg k).symm) hmod (by omega)]
      omega

private lemma isSumOfTwoSquares_iff_primeFactors {d : ℤ} (hsf : Squarefree d) (hd : 0 < d) :
    (∃ a b : ℤ, d = a ^ 2 + b ^ 2) ↔ ∀ q ∈ d.natAbs.primeFactors, q % 4 ≠ 3 := by
  have hd_eq : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd.le
  have hsfn : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsf
  constructor
  · rintro ⟨a, b, hab⟩ q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have : Fact q.Prime := ⟨hqp⟩
    have := hqp.two_le
    rw [← ZMod.exists_sq_eq_neg_one_iff]
    have hdvd : (q : ℤ) ∣ d := hd_eq ▸ Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq)
    have hmod0 : (a : ZMod q) ^ 2 + (b : ZMod q) ^ 2 = 0 := by
      have h0 : ((d : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d q).mpr hdvd
      simpa only [hab, Int.cast_add, Int.cast_pow] using h0
    by_cases hb0 : (b : ZMod q) = 0
    · exfalso
      have ha0 : (a : ZMod q) = 0 := by
        rw [hb0, zero_pow (by decide), add_zero] at hmod0
        exact sq_eq_zero_iff.mp hmod0
      obtain ⟨ka, hka⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp ha0
      obtain ⟨kb, hkb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp hb0
      have hq2 : (q : ℤ) * q ∣ d := ⟨ka ^ 2 + kb ^ 2, by rw [hab, hka, hkb]; ring⟩
      exact Int.isUnit_iff.mp (hsf q hq2) |>.elim (fun h ↦ by omega) (fun h ↦ by omega)
    · refine ⟨(a : ZMod q) * (b : ZMod q)⁻¹, ?_⟩
      symm
      rw [← sq, mul_pow, ← sub_eq_zero, ← mul_eq_zero_iff_right (pow_ne_zero 2 hb0)]
      have hinv : ((b : ZMod q)⁻¹) ^ 2 * (b : ZMod q) ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hb0, one_pow]
      linear_combination hmod0 + ((a : ZMod q) ^ 2) * hinv
  · intro hno3
    obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
      ((ZMod.isSquare_neg_one_iff_forall_mem_primeFactors_mod_four_ne_three hsfn).mpr hno3)
    exact ⟨x, y, by rw [← hd_eq, hxy]; push_cast; rfl⟩

/-- For square-free `d > 0`, `d` is a sum of two integer squares if and only if every prime
discriminant `P ∈ genusPrimeDiscriminants hsf` is positive. -/
theorem isSumOfTwoSquares_iff_forall_genusPrimeDiscriminants_pos {d : ℤ} (hsf : Squarefree d)
    (hd : 0 < d) :
    (∃ a b : ℤ, d = a ^ 2 + b ^ 2) ↔ ∀ P ∈ genusPrimeDiscriminants hsf, 0 < P := by
  rw [isSumOfTwoSquares_iff_primeFactors hsf hd]
  have hmod : d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by
    have := squarefree_not_four_dvd hsf; omega
  rcases hmod with hd1 | hd2 | hd3
  · rw [genusPrimeDiscriminants_of_mod_four_eq_one hsf hd1]
    refine ⟨fun hno3 P hP ↦ ?_, fun hpos q hq hq3 ↦ ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hP
      have hqo : Odd q := Odd.of_dvd_nat (Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega)))
        (Nat.dvd_of_mem_primeFactors hq)
      have := hno3 q hq
      exact oddPrimeDiscriminant_pos_iff.mpr (by obtain ⟨k, rfl⟩ := hqo; omega)
    · have := oddPrimeDiscriminant_pos_iff.mp (hpos _ (Finset.mem_image_of_mem _ hq)); omega
  · rw [genusPrimeDiscriminants_of_mod_four_eq_two hsf hd2]
    set k := d / 2
    have hk_eq : d = 2 * k := by omega
    have hkodd : Odd k.natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
    have hksf : Squarefree k.natAbs :=
      Int.squarefree_natAbs.mpr (hsf.squarefree_of_dvd ⟨2, by linarith⟩)
    have hk_sub : k.natAbs.primeFactors ⊆ d.natAbs.primeFactors := fun q hq ↦
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        (Nat.dvd_of_mem_primeFactors hq).trans ⟨2, by omega⟩, by omega⟩
    refine ⟨fun hno3 P hP ↦ ?_, fun hpos q hq hq3 ↦ ?_⟩
    · have hk1 : k % 4 = 1 := by
        have hmod1 : ∀ q ∈ k.natAbs.primeFactors, q % 4 = 1 := fun q hq ↦ by
          have hqo := Odd.of_dvd_nat hkodd (Nat.dvd_of_mem_primeFactors hq)
          have := hno3 q (hk_sub hq)
          obtain ⟨m, rfl⟩ := hqo; omega
        have hprod_mod := prod_mod_four_eq_one hmod1
        rw [Nat.prod_primeFactors_of_squarefree hksf] at hprod_mod; omega
      rcases Finset.mem_insert.mp hP with rfl | hP
      · simp [hk1]
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hP
        have hqo := Odd.of_dvd_nat hkodd (Nat.dvd_of_mem_primeFactors hq)
        have := hno3 q (hk_sub hq)
        exact oddPrimeDiscriminant_pos_iff.mpr (by obtain ⟨m, rfl⟩ := hqo; omega)
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hdvd : q ∣ 2 * k.natAbs := by
        have : d.natAbs = 2 * k.natAbs := by omega
        simpa only [this] using Nat.dvd_of_mem_primeFactors hq
      rcases hqp.dvd_mul.mp hdvd with hq2 | hqk
      · have := (Nat.prime_two.dvd_iff_eq hqp.ne_one).mp hq2; omega
      · have hqk' : q ∈ k.natAbs.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqk, by omega⟩
        have := oddPrimeDiscriminant_pos_iff.mp
          (hpos _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hqk')))
        omega
  · rw [genusPrimeDiscriminants_of_mod_four_eq_three hsf hd3]
    refine ⟨fun hno3 ↦ ?_, fun hpos ↦ by have := hpos (-4) (Finset.mem_insert_self _ _); omega⟩
    exfalso
    have hsfn : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsf
    have hodd : Odd d.natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
    have hmod1 : ∀ q ∈ d.natAbs.primeFactors, q % 4 = 1 := fun q hq ↦ by
      have hqo := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hq)
      have := hno3 q hq
      obtain ⟨m, rfl⟩ := hqo; omega
    have hprod_mod := prod_mod_four_eq_one hmod1
    rw [Nat.prod_primeFactors_of_squarefree hsfn] at hprod_mod; omega

/-- For square-free `d > 1` that is not a sum of two squares, `2 ≤ ramifiedPrimeCount d`,
so `ramifiedPrimeCount d - 2` involves no `ℕ`-subtraction truncation. -/
theorem two_le_ramifiedPrimeCount_of_not_isSumOfTwoSquares {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) (hnot : ¬ ∃ a b : ℤ, d = a ^ 2 + b ^ 2) :
    2 ≤ ramifiedPrimeCount d := by
  have hnotall : ¬ ∀ P ∈ genusPrimeDiscriminants hsf, 0 < P :=
    fun hall ↦ hnot ((isSumOfTwoSquares_iff_forall_genusPrimeDiscriminants_pos hsf
      (by omega)).mpr hall)
  push Not at hnotall
  obtain ⟨P, hP, hP0⟩ := hnotall
  obtain ⟨hs, _, hprod⟩ := genusPrimeDiscriminants_spec hsf
  have hPneg : P < 0 := lt_of_le_of_ne hP0 (hs P hP).ne_zero
  rw [ramifiedPrimeCount_eq_card_genusPrimeDiscriminants hsf (by omega)]
  by_contra hlt
  have hsub : genusPrimeDiscriminants hsf = {P} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hP, fun Q hQ ↦
      Finset.card_le_one.mp (by omega) Q hQ P hP⟩
  rw [hsub, Finset.prod_singleton] at hprod
  have hDpos : 0 < fundamentalDiscriminant d := quadDisc_pos_of_pos (by omega)
  omega

/-- For square-free `d > 1` representable as `a² + b²`, `twoRank (𝓞 (QuadField d)) = n_d - 1`. -/
theorem twoRank_quadField_of_isSumOfTwoSquares {d : ℤ} (hsf : Squarefree d) (hd : 1 < d)
    [Fact (¬ IsSquare d)] (hsum : ∃ a b : ℤ, d = a ^ 2 + b ^ 2) :
    ClassGroup.twoRank (𝓞 (QuadField d)) = ramifiedPrimeCount d - 1 := by
  obtain ⟨hs, _, hprod⟩ := genusPrimeDiscriminants_spec hsf
  rw [ramifiedPrimeCount_eq_ncard_ramifiedPrimes hsf]
  exact (twoRank_eq_ncard_ramifiedPrimes_sub_one_iff hs hprod
    QuadraticAlgebra.minpoly_integralSqrt_omega QuadraticAlgebra.adjoin_integralSqrt_omega hsf
    (by omega)).mpr ((isSumOfTwoSquares_iff_forall_genusPrimeDiscriminants_pos hsf
      (by omega)).mp hsum)

/-- For square-free `d > 1` not representable as `a² + b²`,
`twoRank (𝓞 (QuadField d)) = n_d - 2`. -/
theorem twoRank_quadField_of_not_isSumOfTwoSquares {d : ℤ} (hsf : Squarefree d) (hd : 1 < d)
    [Fact (¬ IsSquare d)] (hnot : ¬ ∃ a b : ℤ, d = a ^ 2 + b ^ 2) :
    ClassGroup.twoRank (𝓞 (QuadField d)) = ramifiedPrimeCount d - 2 := by
  obtain ⟨hs, _, hprod⟩ := genusPrimeDiscriminants_spec hsf
  have hnotall : ¬ ∀ P ∈ genusPrimeDiscriminants hsf, 0 < P :=
    fun hall ↦ hnot ((isSumOfTwoSquares_iff_forall_genusPrimeDiscriminants_pos hsf
      (by omega)).mpr hall)
  push Not at hnotall
  obtain ⟨P, hP, hP0⟩ := hnotall
  have := (hs P hP).ne_zero
  rw [ramifiedPrimeCount_eq_ncard_ramifiedPrimes hsf]
  exact twoRank_eq_ncard_ramifiedPrimes_sub_two_of_neg hs hprod
    QuadraticAlgebra.minpoly_integralSqrt_omega QuadraticAlgebra.adjoin_integralSqrt_omega hsf
    (by omega) hP (by omega)

/-- For square-free `d > 1`, `twoRank (𝓞 (QuadField d))` equals `n_d - 1` if `d` is a sum of two
squares, and `n_d - 2` otherwise. -/
theorem twoRank_quadField_eq_ite {d : ℤ} (hsf : Squarefree d) (hd : 1 < d)
    [Fact (¬ IsSquare d)] :
    ClassGroup.twoRank (𝓞 (QuadField d)) =
      if ∃ a b : ℤ, d = a ^ 2 + b ^ 2 then ramifiedPrimeCount d - 1
      else ramifiedPrimeCount d - 2 := by
  split_ifs with hsum
  · exact twoRank_quadField_of_isSumOfTwoSquares hsf hd hsum
  · exact twoRank_quadField_of_not_isSumOfTwoSquares hsf hd hsum

/-- For nonsquare `d`, the elementary `2`-quotient `C_d/2C_d` is isomorphic to `(ℤ/2ℤ)^s`. -/
noncomputable def ordinaryClassQuotientEquivFinZModTwo {d : ℤ} [Fact (¬ IsSquare d)] :
    Multiplicative (ClassGroup.ElementaryTwoQuotient (𝓞 (QuadField d))) ≃*
      Multiplicative (Fin (ClassGroup.twoRank (𝓞 (QuadField d))) → ZMod 2) :=
  (Module.finBasisOfFinrankEq (ZMod 2)
    (ClassGroup.ElementaryTwoQuotient (𝓞 (QuadField d)))
    (ClassGroup.twoRank_def (𝓞 (QuadField d))).symm).equivFun.toAddEquiv.toMultiplicative

/-- For square-free `d > 1`, `Gal(E_d/K_d)` is isomorphic to `(ℤ/2ℤ)^s`. -/
noncomputable def autCandidateGenusFieldRealEquivFinZModTwo {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) :
    let _ : Algebra (candidateGenusFieldBase hsf) (candidateGenusFieldReal hsf) :=
      candidateGenusFieldRealAlgebra hsf (by omega)
    (candidateGenusFieldReal hsf ≃ₐ[candidateGenusFieldBase hsf] candidateGenusFieldReal hsf) ≃*
      Multiplicative (Fin (if ∃ a b : ℤ, d = a ^ 2 + b ^ 2 then ramifiedPrimeCount d - 1
        else ramifiedPrimeCount d - 2) → ZMod 2) := by
  dsimp only
  let _ : Algebra (candidateGenusFieldBase hsf) (candidateGenusFieldReal hsf) :=
    candidateGenusFieldRealAlgebra hsf (by omega)
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_of_one_lt hsf hd⟩
  have hrank := (ClassGroup.twoRank_def (𝓞 (QuadField d))).symm.trans
    (twoRank_quadField_eq_ite hsf hd)
  exact (autCandidateGenusFieldRealEquivClassQuotient hsf hd).trans
    (Module.finBasisOfFinrankEq (ZMod 2) _ hrank).equivFun.toAddEquiv.toMultiplicative

/-- For square-free `d > 1`, `|Gal(E_d/K_d)| = 2^s`. -/
theorem card_aut_candidateGenusFieldReal_over_base {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    let _ : Algebra (candidateGenusFieldBase hsf) (candidateGenusFieldReal hsf) :=
      candidateGenusFieldRealAlgebra hsf (by omega)
    Nat.card (candidateGenusFieldReal hsf ≃ₐ[candidateGenusFieldBase hsf]
      candidateGenusFieldReal hsf) =
      2 ^ (if ∃ a b : ℤ, d = a ^ 2 + b ^ 2 then ramifiedPrimeCount d - 1
        else ramifiedPrimeCount d - 2) := by
  dsimp only
  let _ : Algebra (candidateGenusFieldBase hsf) (candidateGenusFieldReal hsf) :=
    candidateGenusFieldRealAlgebra hsf (by omega)
  exact (Nat.card_congr (autCandidateGenusFieldRealEquivFinZModTwo hsf hd).toEquiv).trans
    ((Nat.card_congr Multiplicative.toAdd).trans (by simp))

/-! ### Parity of class numbers -/

/-- For nonsquare `d`, `h_d` is odd iff `twoRank (𝓞 (QuadField d)) = 0`. -/
theorem odd_classNumberQuad_iff_twoRank_eq_zero {d : ℤ} [Fact (¬ IsSquare d)] :
    Odd (classNumberQuad d) ↔ ClassGroup.twoRank (𝓞 (QuadField d)) = 0 := by
  have hcard_eq : NumberField.classNumber (QuadField d) =
      Nat.card (ClassGroup (𝓞 (QuadField d))) := Nat.card_eq_fintype_card.symm
  rw [classNumberQuad_eq, hcard_eq]
  refine ⟨fun hodd ↦ ?_, fun hrank ↦ ?_⟩
  · by_contra hne
    obtain ⟨k, hk⟩ := (dvd_pow_self 2 hne).trans
      (ClassGroup.two_pow_twoRank_dvd_card (R := 𝓞 (QuadField d)))
    obtain ⟨m, hm⟩ := hodd; omega
  · by_contra hnotodd
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := ClassGroup (𝓞 (QuadField d))) 2
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnotodd))
    have hg2 : g ^ 2 = 1 := hg ▸ pow_orderOf_eq_one g
    have hcard : Nat.card {C : ClassGroup (𝓞 (QuadField d)) // C ^ 2 = 1} = 1 := by
      rw [← ClassGroup.card_elementaryTwoQuotient_eq_card_twoTorsion,
        ClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank, hrank, pow_zero]
    obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.mp hcard
    exact (fun h : g = 1 ↦ by simp [h] at hg)
      (Subtype.ext_iff.mp ((hx ⟨g, hg2⟩).trans (hx ⟨1, one_pow 2⟩).symm))

/-- For square-free `d > 1`, `h_d` is odd iff either `n_d = 1` or `D = d_1 d_2` for two distinct
negative prime discriminants `d_1, d_2 ∈ genusPrimeDiscriminants hsf`. -/
theorem odd_classNumberQuad_iff {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    Odd (classNumberQuad d) ↔
      ramifiedPrimeCount d = 1 ∨
        ∃ d₁ ∈ genusPrimeDiscriminants hsf, ∃ d₂ ∈ genusPrimeDiscriminants hsf,
          d₁ ≠ d₂ ∧ d₁ < 0 ∧ d₂ < 0 ∧ quadDisc d = d₁ * d₂ := by
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_of_one_lt hsf hd⟩
  have hqd : quadDisc d = fundamentalDiscriminant d :=
    (quadDisc_def d).trans (fundamentalDiscriminant_def d).symm
  rw [odd_classNumberQuad_iff_twoRank_eq_zero, twoRank_quadField_eq_ite hsf hd]
  obtain ⟨hs, _, hprod⟩ := genusPrimeDiscriminants_spec hsf
  have h1le := one_le_ramifiedPrimeCount hd
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · split_ifs at h0 with hsum
    · exact Or.inl (by omega)
    · right
      have h2le := two_le_ramifiedPrimeCount_of_not_isSumOfTwoSquares hsf hd hsum
      have hcard : (genusPrimeDiscriminants hsf).card = 2 := by
        rw [← ramifiedPrimeCount_eq_card_genusPrimeDiscriminants hsf (by omega)]; omega
      obtain ⟨d₁, d₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
      have hd₁_mem : d₁ ∈ genusPrimeDiscriminants hsf := by simp [hset]
      have hd₂_mem : d₂ ∈ genusPrimeDiscriminants hsf := by simp [hset]
      have hmul : quadDisc d = d₁ * d₂ := by rw [hqd, ← hprod, hset, Finset.prod_pair hne]
      have hposD : 0 < d₁ * d₂ := hmul ▸ quadDisc_pos_of_pos (by omega)
      have hnotall : ¬ ∀ P ∈ genusPrimeDiscriminants hsf, 0 < P :=
        fun hall ↦ hsum ((isSumOfTwoSquares_iff_forall_genusPrimeDiscriminants_pos hsf
          (by omega)).mpr hall)
      push Not at hnotall
      obtain ⟨P, hP, hP0⟩ := hnotall
      have hPneg : P < 0 := lt_of_le_of_ne hP0 (hs P hP).ne_zero
      rw [hset] at hP
      rcases Finset.mem_insert.mp hP with rfl | hP2
      · exact ⟨P, hd₁_mem, d₂, hd₂_mem, hne, hPneg, by nlinarith, hmul⟩
      · rw [Finset.mem_singleton] at hP2; subst hP2
        exact ⟨d₁, hd₁_mem, P, hd₂_mem, hne, by nlinarith, hPneg, hmul⟩
  · rintro (hr1 | ⟨d₁, hd₁, d₂, hd₂, hne, hneg1, _, hmul⟩)
    · split_ifs <;> omega
    · have hset : genusPrimeDiscriminants hsf = {d₁, d₂} :=
        genusPrimeDiscriminants_eq hsf (fun P hP ↦ by
          rcases Finset.mem_insert.mp hP with hPd₁ | hP2
          · exact hPd₁ ▸ hs d₁ hd₁
          · exact (Finset.mem_singleton.mp hP2) ▸ hs d₂ hd₂)
          (by rw [Finset.prod_pair hne, ← hmul, hqd])
      have hnot : ¬ ∃ a b : ℤ, d = a ^ 2 + b ^ 2 := fun hsum ↦ by
        have := (isSumOfTwoSquares_iff_forall_genusPrimeDiscriminants_pos hsf
          (by omega)).mp hsum d₁ hd₁; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        ramifiedPrimeCount_eq_card_genusPrimeDiscriminants hsf (by omega), hset,
        Finset.card_pair hne]

/-- For `d > 0`, the prime factors of `|quadDisc d|` equal `d.natAbs.primeFactors` if
`d ≡ 1 (mod 4)`, and `insert 2 d.natAbs.primeFactors` otherwise. -/
theorem primeFactors_quadDisc_of_pos {d : ℤ} (hd : 0 < d) :
    (quadDisc d).natAbs.primeFactors =
      if d % 4 = 1 then d.natAbs.primeFactors else insert 2 d.natAbs.primeFactors := by
  rw [quadDisc_def]; split_ifs with hd1
  · rfl
  · have hnat : (4 * d).natAbs = 4 * d.natAbs := by omega
    have h4 : (4 : ℕ).primeFactors = {2} := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors, Finset.union_idempotent]
    rw [hnat, Nat.primeFactors_mul (by decide) (by omega), h4, Finset.singleton_union]

private lemma primeFactors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]; rfl

private lemma primeFactors_card_eq_one_iff_of_squarefree {n : ℕ} (hsf : Squarefree n) :
    n.primeFactors.card = 1 ↔ n.Prime := by
  refine ⟨fun hcard ↦ ?_, fun hn ↦ by rw [hn.primeFactors, Finset.card_singleton]⟩
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
  have hn : n = p := by rw [← Nat.prod_primeFactors_of_squarefree hsf, hp, Finset.prod_singleton]
  exact hn ▸ hpp

private lemma primeFactors_card_eq_two_iff_of_squarefree {n : ℕ} (hsf : Squarefree n) :
    n.primeFactors.card = 2 ↔ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ n = p₁ * p₂ := by
  refine ⟨fun hcard ↦ ?_, fun ⟨p₁, p₂, hp₁, hp₂, hne, hn⟩ ↦ by
    rw [hn, primeFactors_mul_primes hp₁ hp₂, Finset.card_pair hne]⟩
  obtain ⟨p₁, p₂, hne, hp⟩ := Finset.card_eq_two.mp hcard
  refine ⟨p₁, p₂, Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_insert_self p₁ {p₂}),
    Nat.prime_of_mem_primeFactors
      (hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)), hne, ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree hsf, hp, Finset.prod_pair hne]

/-- For square-free `d > 1`, `n_d = 1` iff `d = 2` or `d = p` for a prime `p ≡ 1 (mod 4)`. -/
theorem ramifiedPrimeCount_eq_one_iff {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    ramifiedPrimeCount d = 1 ↔ d = 2 ∨ ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ d = p := by
  rw [ramifiedPrimeCount_def, primeFactors_quadDisc_of_pos (by omega)]
  have hsfn : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsf
  split_ifs with hd1
  · rw [primeFactors_card_eq_one_iff_of_squarefree hsfn]
    exact ⟨fun hp ↦ Or.inr ⟨d.natAbs, hp, by omega, by omega⟩, fun h ↦ by
      rcases h with rfl | ⟨p, hp, _, rfl⟩
      · omega
      · simpa only [Int.natAbs_natCast] using hp⟩
  · refine ⟨fun hcard ↦ ?_, fun h ↦ ?_⟩
    · have hsub : insert 2 d.natAbs.primeFactors = {2} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_insert_self _ _, fun q hq ↦
          Finset.card_le_one.mp hcard.le q hq 2 (Finset.mem_insert_self _ _)⟩
      have hdvd_eq : ∀ q ∈ d.natAbs.primeFactors, q = 2 := fun q hq ↦
        Finset.mem_singleton.mp (hsub ▸ Finset.mem_insert_of_mem hq)
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : d.natAbs ≠ 1)
      have hp2 := hdvd_eq p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩); subst hp2
      have hpf : d.natAbs.primeFactors = {2} := Finset.ext fun q ↦
        ⟨fun hq ↦ Finset.mem_singleton.mpr (hdvd_eq q hq), fun hq ↦ by
          rw [Finset.mem_singleton.mp hq]
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, by omega⟩⟩
      have hnat : d.natAbs = 2 := by
        rw [← Nat.prod_primeFactors_of_squarefree hsfn, hpf, Finset.prod_singleton]
      exact Or.inl (by omega)
    · rcases h with rfl | ⟨p, _, hp1, rfl⟩
      · change (insert 2 (2 : ℕ).primeFactors).card = 1
        rw [Nat.prime_two.primeFactors, Finset.insert_eq_of_mem (Finset.mem_singleton_self 2),
          Finset.card_singleton]
      · omega

/-- For square-free `d > 1`, `h_d` is odd iff `d = 2`, `d = p` for an odd prime `p`, `d = 2 p` for a
prime `p ≡ 3 (mod 4)`, or `d = p₁ p₂` for distinct primes `p₁, p₂ ≡ 3 (mod 4)`. -/
theorem odd_classNumberQuad_iff_radicand {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    Odd (classNumberQuad d) ↔
      d = 2 ∨ (∃ p : ℕ, p.Prime ∧ (p % 4 = 1 ∨ p % 4 = 3) ∧ d = p) ∨
        (∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ d = 2 * p) ∨
        (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧
          d = (p₁ : ℤ) * p₂) := by
  classical
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_of_one_lt hsf hd⟩
  have hsfn : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsf
  rw [odd_classNumberQuad_iff_twoRank_eq_zero, twoRank_quadField_eq_ite hsf hd]
  have h1le := one_le_ramifiedPrimeCount hd
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · split_ifs at h0 with hsum
    · rcases (ramifiedPrimeCount_eq_one_iff hsf hd).mp (by omega) with rfl | ⟨p, hp, hp1, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨p, hp, Or.inl hp1, rfl⟩)
    · have h2le := two_le_ramifiedPrimeCount_of_not_isSumOfTwoSquares hsf hd hsum
      have hr2 : ramifiedPrimeCount d = 2 := by omega
      rw [ramifiedPrimeCount_def, primeFactors_quadDisc_of_pos (by omega)] at hr2
      have hnot3 : ¬ ∀ q ∈ d.natAbs.primeFactors, q % 4 ≠ 3 :=
        fun h ↦ hsum ((isSumOfTwoSquares_iff_primeFactors hsf (by omega)).mpr h)
      push Not at hnot3
      obtain ⟨q₀, hq₀, hq₀3⟩ := hnot3
      split_ifs at hr2 with hd1
      · obtain ⟨p₁, p₂, hp₁, hp₂, hne, hnat⟩ :=
          (primeFactors_card_eq_two_iff_of_squarefree hsfn).mp hr2
        have hmod_mul : (p₁ * p₂) % 4 = 1 := by omega
        have hm := Nat.mul_mod p₁ p₂ 4
        rw [hnat, primeFactors_mul_primes hp₁ hp₂] at hq₀
        rcases Finset.mem_insert.mp hq₀ with rfl | hq₀2
        · rw [hq₀3] at hm
          exact Or.inr (Or.inr (Or.inr ⟨q₀, p₂, hp₁, hp₂, hne, hq₀3, by omega, by omega⟩))
        · rw [Finset.mem_singleton] at hq₀2; subst hq₀2; rw [hq₀3] at hm
          exact Or.inr (Or.inr (Or.inr ⟨p₁, q₀, hp₁, hp₂, hne, by omega, hq₀3, by omega⟩))
      · by_cases h2mem : 2 ∈ d.natAbs.primeFactors
        · rw [Finset.insert_eq_of_mem h2mem] at hr2
          obtain ⟨p₁, p₂, hp₁, hp₂, hne, hnat⟩ :=
            (primeFactors_card_eq_two_iff_of_squarefree hsfn).mp hr2
          rw [hnat, primeFactors_mul_primes hp₁ hp₂] at h2mem hq₀
          rcases Finset.mem_insert.mp h2mem with rfl | h2p₂
          · rcases Finset.mem_insert.mp hq₀ with rfl | h
            · omega
            · rw [Finset.mem_singleton] at h; subst h
              exact Or.inr (Or.inr (Or.inl ⟨q₀, hp₂, hq₀3, by omega⟩))
          · rw [Finset.mem_singleton] at h2p₂; subst h2p₂
            rcases Finset.mem_insert.mp hq₀ with rfl | h
            · exact Or.inr (Or.inr (Or.inl ⟨q₀, hp₁, hq₀3, by omega⟩))
            · have := Finset.mem_singleton.mp h; omega
        · rw [Finset.card_insert_of_notMem h2mem] at hr2
          have hp := (primeFactors_card_eq_one_iff_of_squarefree hsfn).mp (by omega)
          rw [hp.primeFactors, Finset.mem_singleton] at hq₀; subst hq₀
          exact Or.inr (Or.inl ⟨d.natAbs, hp, Or.inr hq₀3, by omega⟩)
  · rintro (rfl | ⟨p, hp, hpmod, rfl⟩ | ⟨p, hp, hp3, rfl⟩ |
        ⟨p₁, p₂, hp₁, hp₂, hne, hp₁3, hp₂3, rfl⟩)
    · have hr1 := (ramifiedPrimeCount_eq_one_iff hsf hd).mpr (Or.inl rfl)
      split_ifs with hsum
      · omega
      · exact absurd ⟨1, 1, by norm_num⟩ hsum
    · rcases hpmod with hp1 | hp3
      · have hr1 := (ramifiedPrimeCount_eq_one_iff hsf hd).mpr (Or.inr ⟨p, hp, hp1, rfl⟩)
        split_ifs with hsum
        · omega
        · exact absurd ((isSumOfTwoSquares_iff_primeFactors hsf (by omega)).mpr fun q hq ↦ by
            rw [Int.natAbs_natCast, hp.primeFactors, Finset.mem_singleton] at hq; omega) hsum
      · have hnot : ¬ ∃ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 := by
          rw [isSumOfTwoSquares_iff_primeFactors hsf (by omega)]
          exact fun h ↦ h p (by rw [Int.natAbs_natCast, hp.primeFactors]; simp) hp3
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ramifiedPrimeCount_def,
          primeFactors_quadDisc_of_pos (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Int.natAbs_natCast, hp.primeFactors,
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    · have hnat : (2 * (p : ℤ)).natAbs = 2 * p := by omega
      have hpf := primeFactors_mul_primes Nat.prime_two hp
      have hnot : ¬ ∃ a b : ℤ, 2 * (p : ℤ) = a ^ 2 + b ^ 2 := by
        rw [isSumOfTwoSquares_iff_primeFactors hsf (by omega), hnat, hpf]
        exact fun h ↦ h p (by simp) hp3
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ramifiedPrimeCount_def,
        primeFactors_quadDisc_of_pos (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hnat, hpf,
        Finset.insert_eq_of_mem (by simp), Finset.card_pair (by omega)]
    · have hnat : ((p₁ : ℤ) * p₂).natAbs = p₁ * p₂ := by omega
      have hpf := primeFactors_mul_primes hp₁ hp₂
      have hnot : ¬ ∃ a b : ℤ, (p₁ : ℤ) * p₂ = a ^ 2 + b ^ 2 := by
        rw [isSumOfTwoSquares_iff_primeFactors hsf (by omega), hnat, hpf]
        exact fun h ↦ h p₁ (by simp) hp₁3
      have hd1 : ((p₁ : ℤ) * p₂) % 4 = 1 := by
        have hm := Nat.mul_mod p₁ p₂ 4; rw [hp₁3, hp₂3] at hm
        exact_mod_cast (hm : (p₁ * p₂) % 4 = 1)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ramifiedPrimeCount_def,
        primeFactors_quadDisc_of_pos (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hd1 h,
        hnat, hpf, Finset.card_pair hne]

end Papers.arxiv_2209_09283
