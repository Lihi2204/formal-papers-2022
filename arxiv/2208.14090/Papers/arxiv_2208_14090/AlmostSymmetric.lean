module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco D'Anna and Alessio Moscariello, "Bounds for invariants of numerical semigroups and Wilf's
Conjecture", arXiv:2208.14090, https://arxiv.org/abs/2208.14090v1 (DOI: 10.1007/s00209-023-03295-6,
Mathematische Zeitschrift, 2023). Original paper copyright (c) 2022-2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumberTheory.NumericalSemigroup.AlmostSymmetric
public import PaperLib.NumberTheory.NumericalSemigroup.SmallEmbeddingDim
public import Papers.arxiv_2208_14090.TypeBound

/-!
# Wilf's Conjecture for Almost Symmetric Numerical Semigroups

This module formalizes the alternative proof of Wilf's conjecture for almost symmetric numerical
semigroups (`S.IsAlmostSymmetricNumerical`) of D'Anna and Moscariello (arXiv:2208.14090,
*Mathematische Zeitschrift*, 2023) on `AddSubmonoid ℕ`:

1. **Half-line semigroups and the `q ≥ 2` criterion**: every half-line numerical semigroup
   `deltaSemigroup F` (`{0} ∪ {n | F < n}`) has embedding dimension `F + 1` and satisfies Wilf's
   inequality (`c = F + 1 = e * n` for `0 < F`, and `⊤` for `F = 0`), while every proper
   numerical semigroup `S ≠ ⊤` other than `deltaSemigroup (S.numericalMultiplicity - 1)` satisfies
   `2 ≤ ⌈(F(S) + 1) / m(S)⌉`.
2. **Type-bound specialization and Wilf's conjecture**: combining the sharp type bound with `q ≥ 2`
   and Nari's equality `2 * n(S) + t(S) = F(S) + 2` gives
   `t(S) ≤ (e(S) - 2) * (n(S) - 1) + 2` and hence `F(S) + 1 ≤ e(S) * n(S) - e(S) + 3 < e(S) * n(S)`
   whenever `4 ≤ e(S)` and `S ≠ deltaSemigroup (m(S) - 1)`. Together with the `e(S) ≤ 3` case and
   half-line semigroups, every almost symmetric numerical semigroup satisfies `S.IsWilfNumerical`,
   along with the integer inequality `F(S) + 1 ≤ e(S) * n(S)` and its generating-tuple
   specialization.

Intended-domain and boundary witnesses live in `Papers.arxiv_2208_14090.Witnesses`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2208_14090`:

- `embeddingDimension_deltaSemigroup`, `isWilfNumerical_deltaSemigroup`,
  `two_le_ceil_conductor_div_of_ne_deltaSemigroup`:
  embedding dimension and Wilf's inequality for half-line semigroups `deltaSemigroup F`, and `2 ≤ q`
  off the half-line family.
- `two_mul_sporadicCount_add_numericalType_eq_add_two_of_isAlmostSymmetric`:
  recall of the equality `2 * n(S) + t(S) = F(S) + 2` for almost symmetric numerical semigroups.
- `numericalType_le_of_ne_deltaSemigroup`,
  `numericalFrobenius_add_one_le_sub_add_three_of_isAlmostSymmetric`,
  `isWilfNumerical_of_isAlmostSymmetric`,
  `numericalFrobenius_add_one_le_of_isAlmostSymmetric`,
  `numericalFrobenius_add_one_le_mul_sporadicCount_of_isAlmostSymmetric`:
  proof-step inequalities, Wilf's inequality for all almost symmetric numerical semigroups, and
  generating-tuple specialization.

## Source correspondence

Specification file: `main.tex` (`arXiv:2208.14090v1`); all
paper-level identifiers below live in `Papers.arxiv_2208_14090`.

- Almost-symmetric definition and `2n + t = F + 2` (`main.tex:145`):
  `AddSubmonoid.IsAlmostSymmetricNumerical` (from
  `PaperLib.NumberTheory.NumericalSemigroup.AlmostSymmetric`) and
  `two_mul_sporadicCount_add_numericalType_eq_add_two_of_isAlmostSymmetric`.
- Corollary (`Almost symmetric numerical semigroups satisfy Wilf's conjecture`,
  `main.tex:148–161`):
  `isWilfNumerical_deltaSemigroup`, `two_le_ceil_conductor_div_of_ne_deltaSemigroup`,
  `numericalType_le_of_ne_deltaSemigroup`,
  `numericalFrobenius_add_one_le_sub_add_three_of_isAlmostSymmetric`,
  `isWilfNumerical_of_isAlmostSymmetric`,
  `numericalFrobenius_add_one_le_of_isAlmostSymmetric`,
  `numericalFrobenius_add_one_le_mul_sporadicCount_of_isAlmostSymmetric`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14090

open AddSubmonoid

section DeltaSemigroupWilf

/-- For every `F : ℕ`, the half-line semigroup `deltaSemigroup F` has embedding dimension
`F + 1`. -/
theorem embeddingDimension_deltaSemigroup (F : ℕ) :
    (deltaSemigroup F).embeddingDimension = F + 1 := by
  rw [embeddingDimension_def, minimalGenerators_deltaSemigroup, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- Every half-line semigroup `deltaSemigroup F` satisfies Wilf's inequality
(`c = F + 1 = e * n` when `0 < F`, and `⊤` when `F = 0`). -/
theorem isWilfNumerical_deltaSemigroup (F : ℕ) : (deltaSemigroup F).IsWilfNumerical := by
  rcases eq_or_ne F 0 with rfl | hF
  · rw [deltaSemigroup_zero]
    exact isWilfNumerical_top
  · have hFpos : 0 < F := Nat.pos_of_ne_zero hF
    rw [isWilfNumerical_iff_conductor]
    refine ⟨isNumericalSemigroup_deltaSemigroup F, ?_⟩
    have hc : (deltaSemigroup F).numericalConductor = F + 1 := by
      have hadd := numericalFrobenius_add_one (deltaSemigroup F)
      rw [numericalFrobenius_deltaSemigroup hFpos] at hadd
      omega
    have hsp : (deltaSemigroup F).sporadicCount = 1 := by
      simp [sporadicCount_deltaSemigroup, hF]
    rw [hc, embeddingDimension_deltaSemigroup, hsp, mul_one]

/-- For every numerical semigroup `S` distinct from
`deltaSemigroup (S.numericalMultiplicity - 1)` (which in particular implies `S ≠ ⊤`), the ceiling
quotient `Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity)` is at least
`2`. -/
theorem two_le_ceil_conductor_div_of_ne_deltaSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup)
    (hdelta : S ≠ deltaSemigroup (S.numericalMultiplicity - 1)) :
    2 ≤ Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity) := by
  have hne : S ≠ ⊤ := by
    rintro rfl
    exact hdelta (by simp [numericalMultiplicity_top, deltaSemigroup_zero])
  rcases eq_or_lt_of_le (one_le_ceil_conductor_div_numericalMultiplicity hS hne) with h1 | h2
  · exfalso
    have hq_le :
        Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity) ≤ (1 : ℕ) :=
      h1.symm.le
    have hrat : ((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity ≤ 1 := by
      simpa using Nat.ceil_le.mp hq_le
    have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
    rw [div_le_one (Nat.cast_pos.mpr hm_pos)] at hrat
    have hcond_le : S.numericalConductor ≤ S.numericalMultiplicity := by
      have hadd := numericalFrobenius_add_one S
      have hint : S.numericalFrobenius + 1 ≤ (S.numericalMultiplicity : ℤ) := by
        exact_mod_cast hrat
      omega
    apply hdelta
    ext n
    rw [mem_deltaSemigroup_iff]
    constructor
    · intro hn
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl rfl
      · have hle := numericalMultiplicity_le hn (Nat.pos_of_ne_zero hn0)
        exact Or.inr (by omega)
    · rintro (rfl | hgt)
      · exact S.zero_mem
      · exact mem_of_numericalConductor_le hS (by omega)
  · exact h2

end DeltaSemigroupWilf

section AlmostSymmetricWilf

/-- For every almost symmetric numerical semigroup `S`,
`2 * S.sporadicCount + S.numericalType = S.numericalFrobenius + 2`. -/
theorem two_mul_sporadicCount_add_numericalType_eq_add_two_of_isAlmostSymmetric
    {S : AddSubmonoid ℕ} (h : S.IsAlmostSymmetricNumerical) :
    2 * (S.sporadicCount : ℤ) + S.numericalType = S.numericalFrobenius + 2 :=
  h.two_mul_sporadicCount_add_numericalType_eq_add_two

/-- For any numerical semigroup `S` distinct from
`deltaSemigroup (S.numericalMultiplicity - 1)`, the type satisfies
`S.numericalType ≤ (S.embeddingDimension - 2) * (S.sporadicCount - 1) + 2`. -/
theorem numericalType_le_of_ne_deltaSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup)
    (hdelta : S ≠ deltaSemigroup (S.numericalMultiplicity - 1)) :
    S.numericalType ≤ (S.embeddingDimension - 2) * (S.sporadicCount - 1) + 2 := by
  have hne : S ≠ ⊤ := by
    rintro rfl
    exact hdelta (by simp [numericalMultiplicity_top, deltaSemigroup_zero])
  have htb := numericalType_le_embeddingDimension_sub_two_mul_sporadicCount_sub_ceil_add_two hS hne
  have hq2 := two_le_ceil_conductor_div_of_ne_deltaSemigroup hS hdelta
  have hqn := ceil_conductor_div_le_sporadicCount hS hne (numericalMultiplicity_mem hS)
    (numericalMultiplicity_pos hS)
  have hsub :
      S.sporadicCount -
          Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / S.numericalMultiplicity) + 1 ≤
        S.sporadicCount - 1 := by
    omega
  have hmul := Nat.mul_le_mul_left (S.embeddingDimension - 2) hsub
  omega

private lemma numericalFrobenius_add_one_le_of_type_bound {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (h : S.IsAlmostSymmetricNumerical) (hne : S ≠ ⊤)
    (he4 : 4 ≤ S.embeddingDimension)
    (hdelta : S ≠ deltaSemigroup (S.numericalMultiplicity - 1)) :
    S.numericalFrobenius + 1 ≤
        (S.embeddingDimension : ℤ) * S.sporadicCount - S.embeddingDimension + 3 ∧
      S.numericalFrobenius + 1 < (S.embeddingDimension : ℤ) * S.sporadicCount := by
  have hnat := numericalType_le_of_ne_deltaSemigroup hS hdelta
  have hn1 : 1 ≤ S.sporadicCount := one_le_sporadicCount hS hne
  have hz_sub1 : ((S.embeddingDimension - 2 : ℕ) : ℤ) = (S.embeddingDimension : ℤ) - 2 := by
    omega
  have hz_sub2 : ((S.sporadicCount - 1 : ℕ) : ℤ) = (S.sporadicCount : ℤ) - 1 := by
    omega
  have hz :
      (S.numericalType : ℤ) ≤
        ((S.embeddingDimension : ℤ) - 2) * ((S.sporadicCount : ℤ) - 1) + 2 := by
    rw [← hz_sub1, ← hz_sub2]
    exact_mod_cast hnat
  have hexp :
      ((S.embeddingDimension : ℤ) - 2) * ((S.sporadicCount : ℤ) - 1) + 2 +
          2 * (S.sporadicCount : ℤ) =
        (S.embeddingDimension : ℤ) * S.sporadicCount - S.embeddingDimension + 4 := by
    ring
  have hnari := two_mul_sporadicCount_add_numericalType_eq_add_two_of_isAlmostSymmetric h
  exact ⟨by omega, by omega⟩

/-- For any almost symmetric numerical semigroup `S` with `4 ≤ S.embeddingDimension` and
`S ≠ deltaSemigroup (S.numericalMultiplicity - 1)`,
`S.numericalFrobenius + 1 ≤ S.embeddingDimension * S.sporadicCount - S.embeddingDimension + 3`
and `S.numericalFrobenius + 1 < S.embeddingDimension * S.sporadicCount`. -/
theorem numericalFrobenius_add_one_le_sub_add_three_of_isAlmostSymmetric
    {S : AddSubmonoid ℕ} (h : S.IsAlmostSymmetricNumerical) (he4 : 4 ≤ S.embeddingDimension)
    (hdelta : S ≠ deltaSemigroup (S.numericalMultiplicity - 1)) :
    S.numericalFrobenius + 1 ≤
        (S.embeddingDimension : ℤ) * S.sporadicCount - S.embeddingDimension + 3 ∧
      S.numericalFrobenius + 1 < (S.embeddingDimension : ℤ) * S.sporadicCount := by
  have hS : S.IsNumericalSemigroup := ((isAlmostSymmetricNumerical_iff S).mp h).1
  have hne : S ≠ ⊤ := by
    rintro rfl
    rw [embeddingDimension_top] at he4
    omega
  exact numericalFrobenius_add_one_le_of_type_bound hS h hne he4 hdelta

/-- Every almost symmetric numerical semigroup satisfies Wilf's inequality. -/
theorem isWilfNumerical_of_isAlmostSymmetric {S : AddSubmonoid ℕ}
    (h : S.IsAlmostSymmetricNumerical) : S.IsWilfNumerical := by
  have hS : S.IsNumericalSemigroup := ((isAlmostSymmetricNumerical_iff S).mp h).1
  by_cases he3 : S.embeddingDimension ≤ 3
  · exact IsWilfNumerical.of_embeddingDimension_le_three hS he3
  · have he4 : 4 ≤ S.embeddingDimension := by omega
    by_cases hdelta : S = deltaSemigroup (S.numericalMultiplicity - 1)
    · rw [hdelta]
      exact isWilfNumerical_deltaSemigroup _
    · have hstrict :=
        (numericalFrobenius_add_one_le_sub_add_three_of_isAlmostSymmetric h he4 hdelta).2
      rw [isWilfNumerical_iff]
      exact ⟨hS, by omega⟩

/-- Integer projection of Wilf's inequality for any almost symmetric numerical semigroup `S`:
`S.numericalFrobenius + 1 ≤ (S.embeddingDimension : ℤ) * S.sporadicCount`. -/
theorem numericalFrobenius_add_one_le_of_isAlmostSymmetric {S : AddSubmonoid ℕ}
    (h : S.IsAlmostSymmetricNumerical) :
    S.numericalFrobenius + 1 ≤ (S.embeddingDimension : ℤ) * S.sporadicCount := by
  have hw := (isWilfNumerical_iff S).mp (isWilfNumerical_of_isAlmostSymmetric h)
  omega

/-- Generating-tuple integer bound for almost symmetric numerical semigroups: if `g : Fin e → ℕ`
generates an almost symmetric numerical semigroup `S := AddSubmonoid.closure (Set.range g)`, then
`S.numericalFrobenius + 1 ≤ (e : ℤ) * S.sporadicCount`. -/
theorem numericalFrobenius_add_one_le_mul_sporadicCount_of_isAlmostSymmetric {e : ℕ}
    {g : Fin e → ℕ} (h : (AddSubmonoid.closure (Set.range g)).IsAlmostSymmetricNumerical) :
    let S := AddSubmonoid.closure (Set.range g)
    S.numericalFrobenius + 1 ≤ (e : ℤ) * S.sporadicCount := by
  intro S
  have hw := (isWilfNumerical_iff S).mp (isWilfNumerical_of_isAlmostSymmetric h)
  have he_le : S.embeddingDimension ≤ e := embeddingDimension_closure_range_le g
  have hmul : (S.embeddingDimension : ℤ) * S.sporadicCount ≤ (e : ℤ) * S.sporadicCount :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr he_le) (Int.natCast_nonneg _)
  omega

end AlmostSymmetricWilf

end Papers.arxiv_2208_14090
