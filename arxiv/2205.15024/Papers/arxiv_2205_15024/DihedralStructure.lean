module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, Sachchidanand Prasad,
   "Counterexample to a conjecture about dihedral quandle", arXiv:2205.15024,
   https://arxiv.org/abs/2205.15024, DOI: https://doi.org/10.18514/MMN.2024.4383. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.QuandleRing.Augmentation

/-!
# Dihedral Quandle Ring Structure and BPS Augmentation Conjecture

Formalizes the foundational basis results, the Bardakov--Passi--Singh augmentation-quotient
conjectures, and the dihedral multiplication lemmas from Saikat Panja and Sachchidanand Prasad,
*Counterexample to a conjecture about dihedral quandle* (`arXiv:2205.15024`, Section 1 and early
Section 2).

Building on `PaperLib.Algebra.QuandleRing.Augmentation`, we establish:
- **Basis of the augmentation ideal** (`augmentationIdeal_linearIndependent_sub`,
  `augmentationIdeal_hasBasis_sub`, `augmentationIdealBasis`, `dihedralAugmentationBasis`,
  `augmentationIdeal_dihedral_eq_span`): for any commutative ring `R`, shelf `S`, and basepoint
  `a₀ : S`, the differences `of R a - of R a₀` (`a ≠ a₀`) are `R`-linearly independent and span
  `augmentationIdeal R S`; specialized to `Quandle.Dihedral n` with basepoint `0`, the elements
  `dihedralElem R n i` (`i ≠ 0`) form a free `R`-basis of
  `augmentationIdeal R (Quandle.Dihedral n)`.
- **Bardakov--Passi--Singh conjectures** (`DihedralAugmentationConjectureOdd`,
  `DihedralAugmentationConjectureEven`, `DihedralAugmentationConjecture`): the two parts of
  Conjecture 6.5 of Bardakov--Passi--Singh concerning `Δ^k(ℤ[R_n]) / Δ^{k+1}(ℤ[R_n])` for odd
  `n > 1` (`k ≥ 1`) and even `n > 2` (`k ≥ 2`), together with their conjunction.
- **Dihedral multiplication identities** (`dihedralElem_mul_dihedralElem`,
  `dihedralElem_mul_half`, `dihedralElem_mul_add_half`,
  `mem_augmentationIdeal_mul_dihedralElem_half`,
  `mem_augmentationIdeal_mul_dihedralElem_add_half`,
  `mulSubmodule_augmentationIdeal_dihedral_two_mul`,
  `augmentationIdealPow_dihedral_two_mul_two`): the exact multiplication law
  `e_i * e_j = e_{2j - i} - e_{-i} - e_{2j}` in `QuandleRing R (Quandle.Dihedral n)`,
  annihilation by `e_k` and right-factor translation invariance `u * e_{k+j} = u * e_j` in
  `QuandleRing R (Quandle.Dihedral (2 * k))`, and span reduction for `mulSubmodule _ Δ¹` and `Δ²`.

Note: `dihedralElem_mul_half` and `dihedralElem_mul_add_half` hold unconditionally for all
`k : ℕ` and `i, j : ZMod (2 * k)`, strictly generalizing the finite-range index restrictions
(`k ≥ 2`, `1 ≤ i ≤ 2k - 1`, `1 ≤ j ≤ k - 1`) stated in the source paper.

## Main declarations

- `Papers.arxiv_2205_15024.augmentationIdeal_linearIndependent_sub`
- `Papers.arxiv_2205_15024.augmentationIdeal_hasBasis_sub`
- `Papers.arxiv_2205_15024.augmentationIdealBasis`
- `Papers.arxiv_2205_15024.augmentationIdealBasis_apply`
- `Papers.arxiv_2205_15024.DihedralAugmentationConjectureOdd`
- `Papers.arxiv_2205_15024.dihedralAugmentationConjectureOdd_def`
- `Papers.arxiv_2205_15024.DihedralAugmentationConjectureEven`
- `Papers.arxiv_2205_15024.dihedralAugmentationConjectureEven_def`
- `Papers.arxiv_2205_15024.DihedralAugmentationConjecture`
- `Papers.arxiv_2205_15024.dihedralAugmentationConjecture_def`
- `Papers.arxiv_2205_15024.dihedralElem`
- `Papers.arxiv_2205_15024.dihedralElem_def`
- `Papers.arxiv_2205_15024.dihedralElem_zero`
- `Papers.arxiv_2205_15024.dihedralElem_mem_augmentationIdeal`
- `Papers.arxiv_2205_15024.augmentation_dihedralElem`
- `Papers.arxiv_2205_15024.coeff_dihedralElem_of_ne_zero`
- `Papers.arxiv_2205_15024.coeff_dihedralElem_self_of_ne_zero`
- `Papers.arxiv_2205_15024.coeff_dihedralElem_of_ne`
- `Papers.arxiv_2205_15024.coeff_dihedralElem_zero`
- `Papers.arxiv_2205_15024.dihedralAugmentationBasis`
- `Papers.arxiv_2205_15024.dihedralAugmentationBasis_apply`
- `Papers.arxiv_2205_15024.dihedralAugmentationBasis_repr_apply`
- `Papers.arxiv_2205_15024.augmentationIdeal_dihedral_eq_span`
- `Papers.arxiv_2205_15024.dihedralElem_linearIndependent`
- `Papers.arxiv_2205_15024.dihedralElem_mul_dihedralElem`
- `Papers.arxiv_2205_15024.dihedralElem_mul_half`
- `Papers.arxiv_2205_15024.dihedralElem_mul_add_half`
- `Papers.arxiv_2205_15024.mem_augmentationIdeal_mul_dihedralElem_half`
- `Papers.arxiv_2205_15024.mem_augmentationIdeal_mul_dihedralElem_add_half`
- `Papers.arxiv_2205_15024.mulSubmodule_augmentationIdeal_dihedral_two_mul`
- `Papers.arxiv_2205_15024.augmentationIdealPow_dihedral_two_mul_two`

## Source correspondence

- `sec_intro.tex`:
  - `\label{prop:basis}`: `augmentationIdealBasis`, `augmentationIdealBasis_apply`,
    `augmentationIdeal_linearIndependent_sub`, `augmentationIdeal_hasBasis_sub`,
    `dihedralAugmentationBasis`.
  - Bardakov--Passi--Singh conjecture (lines 27–32): `DihedralAugmentationConjectureOdd`,
    `DihedralAugmentationConjectureEven`, `DihedralAugmentationConjecture`.
- `sec_counterexample.tex`:
  - `\label{lemma:multiplictionWith_e4}`: `dihedralElem_mul_half`,
    `mem_augmentationIdeal_mul_dihedralElem_half`.
  - `\label{lemma:multiplictionSymmetry}`: `dihedralElem_mul_add_half`,
    `mem_augmentationIdeal_mul_dihedralElem_add_half`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quandles

namespace Papers.arxiv_2205_15024

open PaperLib QuandleRing

/-! ### Augmentation Ideal Basis and BPS Conjectures -/

section BasisAndConjectures

/-- For any commutative ring `R`, shelf `S`, and fixed basepoint `a₀ : S`, the family
`{of R a - of R a₀ | a ≠ a₀}` in `QuandleRing R S` is `R`-linearly independent. -/
theorem augmentationIdeal_linearIndependent_sub (R S : Type*) [CommRing R] [Shelf S] (a₀ : S) :
    LinearIndependent R (fun a : {a : S // a ≠ a₀} ↦ of R a.1 - of R a₀) := by
  have hli := (augmentationBasis R a₀).linearIndependent.map'
    (augmentationIdeal R S).subtype (Submodule.ker_subtype _)
  simpa only [Function.comp_def, Submodule.coe_subtype, augmentationBasis_apply] using hli

/-- For any commutative ring `R`, shelf `S`, and fixed basepoint `a₀ : S`, the differences
`{of R a - of R a₀ | a ≠ a₀}` are `R`-linearly independent and span `augmentationIdeal R S`. -/
theorem augmentationIdeal_hasBasis_sub (R S : Type*) [CommRing R] [Shelf S] (a₀ : S) :
    LinearIndependent R (fun a : {a : S // a ≠ a₀} ↦ of R a.1 - of R a₀) ∧
      augmentationIdeal R S =
        Submodule.span R (Set.range fun a : {a : S // a ≠ a₀} ↦ of R a.1 - of R a₀) :=
  ⟨augmentationIdeal_linearIndependent_sub R S a₀, augmentationIdeal_eq_span_of_sub a₀⟩

/-- Free `R`-basis `{of R a - of R a₀ | a ≠ a₀}` of `augmentationIdeal R S` for any commutative
ring `R`, shelf `S`, and basepoint `a₀ : S`. -/
noncomputable abbrev augmentationIdealBasis (R S : Type*) [CommRing R] [Shelf S] (a₀ : S) :
    Module.Basis {a : S // a ≠ a₀} R (augmentationIdeal R S) :=
  augmentationBasis R a₀

/-- Evaluating `augmentationIdealBasis R S a₀` at `a ≠ a₀` yields `of R a.1 - of R a₀`. -/
@[grind =] theorem augmentationIdealBasis_apply (R S : Type*) [CommRing R] [Shelf S]
    (a₀ : S) (a : {a : S // a ≠ a₀}) :
    ((augmentationIdealBasis R S a₀ a : augmentationIdeal R S) : QuandleRing R S) =
      of R a.1 - of R a₀ :=
  augmentationBasis_apply a₀ a

/-- Odd-order part of the Bardakov--Passi--Singh conjecture for dihedral quandles: for every odd
integer `n > 1` and every `k ≥ 1`, the consecutive quotient `Δ^k(ℤ[R_n]) / Δ^{k+1}(ℤ[R_n])` is
additively isomorphic to `ZMod n`. -/
def DihedralAugmentationConjectureOdd : Prop :=
  ∀ (n : ℕ), 1 < n → Odd n → ∀ (k : ℕ), 1 ≤ k →
    Nonempty (augmentationIdealQuotient ℤ (Quandle.Dihedral n) k ≃+ ZMod n)

/-- Definitional unfolding of `DihedralAugmentationConjectureOdd`. -/
theorem dihedralAugmentationConjectureOdd_def :
    DihedralAugmentationConjectureOdd =
      (∀ (n : ℕ), 1 < n → Odd n → ∀ (k : ℕ), 1 ≤ k →
        Nonempty (augmentationIdealQuotient ℤ (Quandle.Dihedral n) k ≃+ ZMod n)) := rfl

/-- Even-order part of the Bardakov--Passi--Singh conjecture for dihedral quandles: for every even
integer `n > 2` and every `k ≥ 2`, the consecutive quotient `Δ^k(ℤ[R_n]) / Δ^{k+1}(ℤ[R_n])` has
cardinality `n`. -/
def DihedralAugmentationConjectureEven : Prop :=
  ∀ (n : ℕ), 2 < n → Even n → ∀ (k : ℕ), 2 ≤ k →
    Nat.card (augmentationIdealQuotient ℤ (Quandle.Dihedral n) k) = n

/-- Definitional unfolding of `DihedralAugmentationConjectureEven`. -/
theorem dihedralAugmentationConjectureEven_def :
    DihedralAugmentationConjectureEven =
      (∀ (n : ℕ), 2 < n → Even n → ∀ (k : ℕ), 2 ≤ k →
        Nat.card (augmentationIdealQuotient ℤ (Quandle.Dihedral n) k) = n) := rfl

/-- Combined Bardakov--Passi--Singh conjecture for dihedral quandles, pairing
`DihedralAugmentationConjectureOdd` and `DihedralAugmentationConjectureEven`. -/
def DihedralAugmentationConjecture : Prop :=
  DihedralAugmentationConjectureOdd ∧ DihedralAugmentationConjectureEven

/-- Definitional equivalence unfolding `DihedralAugmentationConjecture`. -/
@[simp] theorem dihedralAugmentationConjecture_def :
    DihedralAugmentationConjecture ↔
      DihedralAugmentationConjectureOdd ∧ DihedralAugmentationConjectureEven :=
  Iff.rfl

end BasisAndConjectures

/-! ### Dihedral Augmentation Generators and Basis -/

section DihedralGenerators

/-- The canonical augmentation-ideal generator `e_i = a_i - a_0` in
`QuandleRing R (Quandle.Dihedral n)` for `i : ZMod n`. -/
noncomputable def dihedralElem (R : Type*) [CommRing R] (n : ℕ) (i : ZMod n) :
    QuandleRing R (Quandle.Dihedral n) :=
  of R (Quandle.Dihedral.ofZMod i) - of R (Quandle.Dihedral.ofZMod 0)

/-- Definitional unfolding of `dihedralElem`. -/
theorem dihedralElem_def (R : Type*) [CommRing R] (n : ℕ) (i : ZMod n) :
    dihedralElem R n i = of R (Quandle.Dihedral.ofZMod i) - of R (Quandle.Dihedral.ofZMod 0) := rfl

/-- `dihedralElem R n 0 = 0`. -/
@[simp, grind =] theorem dihedralElem_zero (R : Type*) [CommRing R] (n : ℕ) :
    dihedralElem R n 0 = 0 := by
  rw [dihedralElem_def, sub_self]

/-- Every `dihedralElem R n i` belongs to `augmentationIdeal R (Quandle.Dihedral n)`. -/
theorem dihedralElem_mem_augmentationIdeal (R : Type*) [CommRing R] (n : ℕ) (i : ZMod n) :
    dihedralElem R n i ∈ augmentationIdeal R (Quandle.Dihedral n) :=
  of_sub_of_mem_augmentationIdeal (Quandle.Dihedral.ofZMod i) (Quandle.Dihedral.ofZMod 0)

/-- The augmentation of `dihedralElem R n i` is `0`. -/
@[simp, grind =] theorem augmentation_dihedralElem (R : Type*) [CommRing R] (n : ℕ)
    (i : ZMod n) :
    augmentation R (Quandle.Dihedral n) (dihedralElem R n i) = 0 :=
  mem_augmentationIdeal_iff.mp (dihedralElem_mem_augmentationIdeal R n i)

/-- Coefficient of `dihedralElem R n i` at `Quandle.Dihedral.ofZMod j` for `j ≠ 0`. -/
theorem coeff_dihedralElem_of_ne_zero (R : Type*) [CommRing R] {n : ℕ} (i : ZMod n)
    {j : ZMod n} (hj : j ≠ 0) :
    coeff (dihedralElem R n i) (Quandle.Dihedral.ofZMod j) = if i = j then 1 else 0 := by
  have hne0 : Quandle.Dihedral.ofZMod (0 : ZMod n) ≠ Quandle.Dihedral.ofZMod j := fun h ↦
    hj (congrArg Quandle.Dihedral.toZMod h).symm
  rw [dihedralElem_def, coeff_sub, coeff_of_of_ne hne0, sub_zero]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : Quandle.Dihedral.ofZMod i ≠ Quandle.Dihedral.ofZMod j := fun h ↦
      hij (congrArg Quandle.Dihedral.toZMod h)
    simp [hij, coeff_of_of_ne hne]

/-- Coefficient of `dihedralElem R n i` at `Quandle.Dihedral.ofZMod i` is `1` when `i ≠ 0`. -/
@[simp, grind =] theorem coeff_dihedralElem_self_of_ne_zero (R : Type*) [CommRing R] {n : ℕ}
    {i : ZMod n} (hi : i ≠ 0) :
    coeff (dihedralElem R n i) (Quandle.Dihedral.ofZMod i) = 1 := by
  rw [coeff_dihedralElem_of_ne_zero R i hi]
  simp

/-- Coefficient of `dihedralElem R n i` at `Quandle.Dihedral.ofZMod j` is `0` when `j ≠ 0` and
`i ≠ j`. -/
theorem coeff_dihedralElem_of_ne (R : Type*) [CommRing R] {n : ℕ} {i j : ZMod n}
    (hj : j ≠ 0) (hij : i ≠ j) :
    coeff (dihedralElem R n i) (Quandle.Dihedral.ofZMod j) = 0 := by
  rw [coeff_dihedralElem_of_ne_zero R i hj]
  simp [hij]

/-- Coefficient of `dihedralElem R n i` at `Quandle.Dihedral.ofZMod 0`. -/
theorem coeff_dihedralElem_zero (R : Type*) [CommRing R] {n : ℕ} (i : ZMod n) :
    coeff (dihedralElem R n i) (Quandle.Dihedral.ofZMod 0) = if i = 0 then 0 else -1 := by
  by_cases hi : i = 0
  · subst hi
    simp
  · have hne : Quandle.Dihedral.ofZMod i ≠ Quandle.Dihedral.ofZMod (0 : ZMod n) := fun h ↦
      hi (congrArg Quandle.Dihedral.toZMod h)
    rw [dihedralElem_def, coeff_sub, coeff_of_of_ne hne, coeff_of_self, zero_sub]
    simp [hi]

/-- Free `R`-basis `{dihedralElem R n i | i ≠ 0}` of
`augmentationIdeal R (Quandle.Dihedral n)`. -/
noncomputable def dihedralAugmentationBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis {i : ZMod n // i ≠ 0} R (augmentationIdeal R (Quandle.Dihedral n)) :=
  (augmentationBasis R (Quandle.Dihedral.ofZMod 0)).reindex
    { toFun := fun x ↦ ⟨Quandle.Dihedral.toZMod x.1, fun h ↦ x.2 (Quandle.Dihedral.ext h)⟩
      invFun := fun i ↦
        ⟨Quandle.Dihedral.ofZMod i.1, fun h ↦ i.2 (congrArg Quandle.Dihedral.toZMod h)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Evaluating `dihedralAugmentationBasis R n` at `i ≠ 0` yields `dihedralElem R n i.1`. -/
@[simp, grind =] theorem dihedralAugmentationBasis_apply (R : Type*) [CommRing R] (n : ℕ)
    (i : {i : ZMod n // i ≠ 0}) :
    ((dihedralAugmentationBasis R n i : augmentationIdeal R (Quandle.Dihedral n)) :
        QuandleRing R (Quandle.Dihedral n)) =
      dihedralElem R n i.1 := by
  rw [dihedralAugmentationBasis, Module.Basis.reindex_apply, augmentationBasis_apply]
  rfl

/-- Coordinate of `u ∈ augmentationIdeal R (Quandle.Dihedral n)` in `dihedralAugmentationBasis`
at `i ≠ 0` is `coeff u.1 (Quandle.Dihedral.ofZMod i.1)`. -/
@[simp, grind =] theorem dihedralAugmentationBasis_repr_apply (R : Type*) [CommRing R] (n : ℕ)
    (u : augmentationIdeal R (Quandle.Dihedral n)) (i : {i : ZMod n // i ≠ 0}) :
    (dihedralAugmentationBasis R n).repr u i = coeff u.1 (Quandle.Dihedral.ofZMod i.1) := by
  rw [dihedralAugmentationBasis, Module.Basis.repr_reindex_apply, augmentationBasis_repr_apply]
  rfl

/-- `augmentationIdeal R (Quandle.Dihedral n)` is spanned over `R` by
`{dihedralElem R n i | i ≠ 0}`. -/
theorem augmentationIdeal_dihedral_eq_span (R : Type*) [CommRing R] (n : ℕ) :
    augmentationIdeal R (Quandle.Dihedral n) =
      Submodule.span R (Set.range fun i : {i : ZMod n // i ≠ 0} ↦ dihedralElem R n i.1) := by
  have hspan := (dihedralAugmentationBasis R n).span_eq
  have hmap := congrArg (Submodule.map (augmentationIdeal R (Quandle.Dihedral n)).subtype) hspan
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
  rw [← hmap]
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (dihedralAugmentationBasis_apply R n i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨dihedralAugmentationBasis R n i, ⟨i, rfl⟩, dihedralAugmentationBasis_apply R n i⟩

/-- The family `{dihedralElem R n i | i ≠ 0}` is `R`-linearly independent in
`QuandleRing R (Quandle.Dihedral n)`. -/
theorem dihedralElem_linearIndependent (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R (fun i : {i : ZMod n // i ≠ 0} ↦ dihedralElem R n i.1) := by
  have hli := (dihedralAugmentationBasis R n).linearIndependent.map'
    (augmentationIdeal R (Quandle.Dihedral n)).subtype (Submodule.ker_subtype _)
  simpa only [Function.comp_def, Submodule.coe_subtype, dihedralAugmentationBasis_apply] using hli

end DihedralGenerators

/-! ### Dihedral Multiplication Identities -/

section DihedralMultiplication

/-- Exact multiplication law for generators `e_i = a_i - a_0` in
`QuandleRing R (Quandle.Dihedral n)`: `e_i * e_j = e_{2j - i} - e_{-i} - e_{2j}`. -/
theorem dihedralElem_mul_dihedralElem (R : Type*) [CommRing R] (n : ℕ) (i j : ZMod n) :
    dihedralElem R n i * dihedralElem R n j =
      dihedralElem R n (2 * j - i) - dihedralElem R n (-i) - dihedralElem R n (2 * j) := by
  simp only [dihedralElem_def, sub_mul, mul_sub, of_mul_of, Quandle.Dihedral.ofZMod_act]
  have hz0 : (2 * (0 : ZMod n) - i) = -i := by rw [mul_zero, zero_sub]
  have hz1 : (2 * j - (0 : ZMod n)) = 2 * j := sub_zero _
  have hz2 : (2 * (0 : ZMod n) - (0 : ZMod n)) = 0 := by rw [mul_zero, sub_zero]
  rw [hz0, hz1, hz2]
  abel

/-- For every commutative ring `R`, `k : ℕ`, and `i : ZMod (2 * k)`, multiplying `dihedralElem` on
the right by the half-order generator `dihedralElem R (2 * k) k` gives `0`. -/
@[simp] theorem dihedralElem_mul_half (R : Type*) [CommRing R] (k : ℕ) (i : ZMod (2 * k)) :
    dihedralElem R (2 * k) i * dihedralElem R (2 * k) (k : ZMod (2 * k)) = 0 := by
  rw [dihedralElem_mul_dihedralElem]
  have h2k : (2 : ZMod (2 * k)) * (k : ZMod (2 * k)) = 0 := by
    norm_cast
    exact ZMod.natCast_self (2 * k)
  rw [h2k, zero_sub, dihedralElem_zero, sub_self, sub_zero]

/-- For every commutative ring `R`, `k : ℕ`, and `i, j : ZMod (2 * k)`, right multiplication of
`dihedralElem R (2 * k) i` by `dihedralElem R (2 * k) (k + j)` equals right multiplication by
`dihedralElem R (2 * k) j`. -/
theorem dihedralElem_mul_add_half (R : Type*) [CommRing R] (k : ℕ) (i j : ZMod (2 * k)) :
    dihedralElem R (2 * k) i * dihedralElem R (2 * k) ((k : ZMod (2 * k)) + j) =
      dihedralElem R (2 * k) i * dihedralElem R (2 * k) j := by
  rw [dihedralElem_mul_dihedralElem, dihedralElem_mul_dihedralElem]
  have h2k : (2 : ZMod (2 * k)) * ((k : ZMod (2 * k)) + j) = 2 * j := by
    rw [mul_add]
    have hzero : (2 : ZMod (2 * k)) * (k : ZMod (2 * k)) = 0 := by
      norm_cast
      exact ZMod.natCast_self (2 * k)
    rw [hzero, zero_add]
  rw [h2k]

/-- Every element `u ∈ augmentationIdeal R (Quandle.Dihedral (2 * k))` is annihilated on the right
by `dihedralElem R (2 * k) k`. -/
theorem mem_augmentationIdeal_mul_dihedralElem_half {R : Type*} [CommRing R] {k : ℕ}
    {u : QuandleRing R (Quandle.Dihedral (2 * k))}
    (hu : u ∈ augmentationIdeal R (Quandle.Dihedral (2 * k))) :
    u * dihedralElem R (2 * k) (k : ZMod (2 * k)) = 0 := by
  let P : Submodule R (QuandleRing R (Quandle.Dihedral (2 * k))) :=
    LinearMap.ker (LinearMap.mulRight R (dihedralElem R (2 * k) (k : ZMod (2 * k))))
  have hle : augmentationIdeal R (Quandle.Dihedral (2 * k)) ≤ P := by
    rw [augmentationIdeal_dihedral_eq_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact dihedralElem_mul_half R k i.1
  exact hle hu

/-- For every element `u ∈ augmentationIdeal R (Quandle.Dihedral (2 * k))` and `j : ZMod (2 * k)`,
`u * dihedralElem R (2 * k) (k + j) = u * dihedralElem R (2 * k) j`. -/
theorem mem_augmentationIdeal_mul_dihedralElem_add_half {R : Type*} [CommRing R] {k : ℕ}
    {u : QuandleRing R (Quandle.Dihedral (2 * k))}
    (hu : u ∈ augmentationIdeal R (Quandle.Dihedral (2 * k))) (j : ZMod (2 * k)) :
    u * dihedralElem R (2 * k) ((k : ZMod (2 * k)) + j) = u * dihedralElem R (2 * k) j := by
  let P : Submodule R (QuandleRing R (Quandle.Dihedral (2 * k))) :=
    LinearMap.eqLocus
      (LinearMap.mulRight R (dihedralElem R (2 * k) ((k : ZMod (2 * k)) + j)))
      (LinearMap.mulRight R (dihedralElem R (2 * k) j))
  have hle : augmentationIdeal R (Quandle.Dihedral (2 * k)) ≤ P := by
    rw [augmentationIdeal_dihedral_eq_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact dihedralElem_mul_add_half R k i.1 j
  exact hle hu

/-- For any positive `k : ℕ` and any submodule spanned by a family `g : ι → Δ¹(R_{2k})`, the
right-product submodule `mulSubmodule (span R (range g)) Δ¹(R_{2k})` is spanned by products
`g a * dihedralElem R (2 * k) (j + 1)` with `j : Fin (k - 1)` (i.e., `1 ≤ j + 1 ≤ k - 1`). -/
theorem mulSubmodule_augmentationIdeal_dihedral_two_mul {R : Type*} [CommRing R] {k : ℕ}
    (hk : 0 < k) {ι : Type*} (g : ι → QuandleRing R (Quandle.Dihedral (2 * k)))
    (hg : ∀ a : ι, g a ∈ augmentationIdeal R (Quandle.Dihedral (2 * k))) :
    mulSubmodule (Submodule.span R (Set.range g)) (augmentationIdeal R (Quandle.Dihedral (2 * k))) =
      Submodule.span R
        (Set.range fun p : ι × Fin (k - 1) ↦
          g p.1 * dihedralElem R (2 * k) ((p.2.1 + 1 : ℕ) : ZMod (2 * k))) := by
  have hne : NeZero (2 * k) := ⟨by omega⟩
  rw [augmentationIdeal_dihedral_eq_span, mulSubmodule_span_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨u, ⟨a, rfl⟩, v, ⟨j, rfl⟩, rfl⟩
    dsimp only
    have hj_pos : 0 < j.1.val := by
      by_contra h0
      have hz : j.1.val = 0 := by omega
      exact j.2 ((ZMod.val_eq_zero j.1).mp hz)
    have hj_lt : j.1.val < 2 * k := ZMod.val_lt j.1
    by_cases hjk : j.1.val < k
    · refine Submodule.subset_span ⟨(a, ⟨j.1.val - 1, by omega⟩), ?_⟩
      dsimp only
      have hcast : ((j.1.val - 1 + 1 : ℕ) : ZMod (2 * k)) = j.1 := by
        rw [Nat.sub_add_cancel hj_pos, ZMod.natCast_zmod_val]
      rw [hcast]
    · by_cases heqk : j.1.val = k
      · have hjeq : j.1 = (k : ZMod (2 * k)) := by
          rw [← ZMod.natCast_zmod_val j.1, heqk]
        rw [hjeq, mem_augmentationIdeal_mul_dihedralElem_half (hg a)]
        exact Submodule.zero_mem _
      · have hk_lt : k < j.1.val := by omega
        refine Submodule.subset_span ⟨(a, ⟨j.1.val - k - 1, by omega⟩), ?_⟩
        dsimp only
        have hcast :
            ((j.1.val - k - 1 + 1 : ℕ) : ZMod (2 * k)) + (k : ZMod (2 * k)) = j.1 := by
          have hnat : j.1.val - k - 1 + 1 + k = j.1.val := by omega
          norm_cast
          rw [hnat, ZMod.natCast_zmod_val]
        have hcast' :
            (k : ZMod (2 * k)) + ((j.1.val - k - 1 + 1 : ℕ) : ZMod (2 * k)) = j.1 := by
          rw [add_comm, hcast]
        conv_rhs => rw [← hcast', mem_augmentationIdeal_mul_dihedralElem_add_half (hg a)]
  · rw [Submodule.span_le]
    rintro _ ⟨⟨a, r⟩, rfl⟩
    dsimp only
    have hr_lt : r.1 + 1 < 2 * k := by omega
    have hr_ne : ((r.1 + 1 : ℕ) : ZMod (2 * k)) ≠ 0 := by
      intro h0
      have hval : (((r.1 + 1 : ℕ) : ZMod (2 * k))).val = 0 := by rw [h0, ZMod.val_zero]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt] at hval
      omega
    exact Submodule.subset_span
      ⟨g a, ⟨a, rfl⟩, dihedralElem R (2 * k) ((r.1 + 1 : ℕ) : ZMod (2 * k)),
        ⟨⟨_, hr_ne⟩, rfl⟩, rfl⟩

/-- For any positive `k : ℕ`, the square `augmentationIdealPow R (Quandle.Dihedral (2 * k)) 2`
is spanned over `R` by the products `e_i * e_j` with `1 ≤ i ≤ 2k - 1` and `1 ≤ j ≤ k - 1`. -/
theorem augmentationIdealPow_dihedral_two_mul_two (R : Type*) [CommRing R] {k : ℕ}
    (hk : 0 < k) :
    augmentationIdealPow R (Quandle.Dihedral (2 * k)) 2 =
      Submodule.span R
        (Set.range fun p : Fin (2 * k - 1) × Fin (k - 1) ↦
          dihedralElem R (2 * k) ((p.1.1 + 1 : ℕ) : ZMod (2 * k)) *
            dihedralElem R (2 * k) ((p.2.1 + 1 : ℕ) : ZMod (2 * k))) := by
  have hne : NeZero (2 * k) := ⟨by omega⟩
  have hspan1 :
      augmentationIdeal R (Quandle.Dihedral (2 * k)) =
        Submodule.span R
          (Set.range fun i : Fin (2 * k - 1) ↦
            dihedralElem R (2 * k) ((i.1 + 1 : ℕ) : ZMod (2 * k))) := by
    rw [augmentationIdeal_dihedral_eq_span]
    congr 1
    ext u
    simp only [Set.mem_range]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have hi_pos : 0 < i.val := by
        by_contra h0
        have hz : i.val = 0 := by omega
        exact hi ((ZMod.val_eq_zero i).mp hz)
      have hi_lt : i.val < 2 * k := ZMod.val_lt i
      refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      dsimp only
      have hcast : ((i.val - 1 + 1 : ℕ) : ZMod (2 * k)) = i := by
        rw [Nat.sub_add_cancel hi_pos, ZMod.natCast_zmod_val]
      rw [hcast]
    · rintro ⟨i, rfl⟩
      have hi_lt : i.1 + 1 < 2 * k := by omega
      have hi_ne : ((i.1 + 1 : ℕ) : ZMod (2 * k)) ≠ 0 := by
        intro h0
        have hval : (((i.1 + 1 : ℕ) : ZMod (2 * k))).val = 0 := by rw [h0, ZMod.val_zero]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi_lt] at hval
        omega
      exact ⟨⟨_, hi_ne⟩, rfl⟩
  rw [augmentationIdealPow_two]
  conv_lhs => arg 1; rw [hspan1]
  exact mulSubmodule_augmentationIdeal_dihedral_two_mul hk
    (fun i : Fin (2 * k - 1) ↦ dihedralElem R (2 * k) ((i.1 + 1 : ℕ) : ZMod (2 * k)))
    (fun i ↦ dihedralElem_mem_augmentationIdeal R (2 * k) _)

end DihedralMultiplication

end Papers.arxiv_2205_15024
