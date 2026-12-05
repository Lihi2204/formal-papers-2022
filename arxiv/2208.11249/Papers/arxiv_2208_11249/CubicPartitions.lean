module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robson da Silva, James A. Sellers,
   "Elementary Proofs of Infinite Families of Congruences for Merca's Cubic Partitions",
   arXiv:2208.11249, https://arxiv.org/abs/2208.11249, DOI:
   https://doi.org/10.1007/s11139-022-00660-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun

/-!
# Cubic Partitions and Merca's Alternating Function ($A(n)$)

Formalization of Chan's cubic partitions and Merca's alternating cubic partition function $A(n)$
following the introduction of da Silva and Sellers (`arXiv:2208.11249`,
`main.tex`, lines 66--89 and 142--148):

* A **cubic partition** of $n \in \mathbb{N}$ is an integer partition of $n$ in which even parts are
  allowed to appear in two colors (`CubicPartition n`). Equivalently, it is a pair of multisets
  `(colorOneParts, colorTwoParts)` summing to `n` where `colorTwoParts` consists exclusively of
  positive even parts.
* **Merca's alternating cubic partition function** $A(n)$ (`cubicPartitionAltCount n`) is the
  difference between the number of cubic partitions of $n$ into an even number of parts and the
  number into an odd number of parts, i.e., $A(n) = \sum_{\lambda} (-1)^{\ell(\lambda)}$.
* Its ordinary generating function `cubicPartitionAltSeries R` equals the infinite product
  $(X; X^2)_\infty (X^2; X^4)_\infty = (X; X)_\infty / (X^4; X^4)_\infty$, proved via
  `Nat.Partition.hasProd_genFun` and the denominator-free Euler pentagonal relation
  `cubicPartitionAltSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) = pentagonalSeries R`.

## Main declarations

* `CubicPartition`, `CubicPartition.colorOneParts`, `CubicPartition.colorTwoParts`,
  `CubicPartition.numParts`, `cubicPartitionEquiv`, `instFintypeCubicPartition`,
  `IsCubicPartition`, `cubicPartitionSubtypeEquiv`, `cubicPartitionWitnessFour`.
* `cubicPartitionEvenCount`, `cubicPartitionOddCount`, `cubicPartitionAltCount`,
  `cubicPartitionAltCount_eq_sum`, `cubicPartitionAltCount_eq_sum_antidiagonal`,
  `cubicPartitionAltCount_zero`, `cubicPartitionAltCount_one`, `cubicPartitionAltCount_two`,
  `cubicPartitionAltCount_three`, `cubicPartitionAltCount_four`, `cubicPartitionAltCount_five`.
* `cubicPartitionAltSeries`, `isUnit_cubicPartitionAltSeries`,
  `cubicPartitionAltSeries_eq_genFun_mul`, `cubicPartitionAltSeries_eq_tprod`,
  `cubicPartitionAltSeries_mul_expand_four`, `expand_four_mul_cubicPartitionAltSeries`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.11249`), lines 66--89
(definitions of cubic partitions and $A(n)$, $q$-Pochhammer generating function) and lines 142--148
(`\label{gf1}`, $(q; q^2)_\infty (q^2; q^4)_\infty = f_1 / f_4$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_11249

open PowerSeries
open scoped Finset PowerSeries.WithPiTopology

section CubicPartitionDefs

/-- A **cubic partition** of `n : ℕ` is a partition in which even parts appear in two colors,
represented by a sum split `fstSum ≤ n`, an unrestricted partition `fst` of `fstSum` (color 1),
and an even-parts partition `snd` of `n - fstSum` (color 2). -/
structure CubicPartition (n : ℕ) where
  /-- Sum of the color-1 parts. -/
  fstSum : Fin (n + 1)
  /-- Unrestricted partition formed by the color-1 parts. -/
  fst : Nat.Partition fstSum.1
  /-- Partition into positive even parts formed by the color-2 parts. -/
  snd : {q : Nat.Partition (n - fstSum.1) // q ∈ Nat.Partition.restricted (n - fstSum.1) Even}
deriving DecidableEq

namespace CubicPartition

/-- The multiset of color-1 parts of a cubic partition. -/
def colorOneParts {n : ℕ} (cp : CubicPartition n) : Multiset ℕ := cp.fst.parts

lemma colorOneParts_def {n : ℕ} (cp : CubicPartition n) : cp.colorOneParts = cp.fst.parts := by rfl

/-- The multiset of color-2 (second-color even) parts of a cubic partition. -/
def colorTwoParts {n : ℕ} (cp : CubicPartition n) : Multiset ℕ := cp.snd.1.parts

lemma colorTwoParts_def {n : ℕ} (cp : CubicPartition n) :
    cp.colorTwoParts = cp.snd.1.parts := by rfl

/-- Every color-1 part of a cubic partition is positive. -/
theorem colorOne_pos {n : ℕ} (cp : CubicPartition n) {i : ℕ} (hi : i ∈ cp.colorOneParts) :
    0 < i :=
  cp.fst.parts_pos hi

/-- Every color-2 part of a cubic partition is positive. -/
theorem colorTwo_pos {n : ℕ} (cp : CubicPartition n) {i : ℕ} (hi : i ∈ cp.colorTwoParts) :
    0 < i :=
  cp.snd.1.parts_pos hi

/-- Every color-2 part of a cubic partition is even. -/
theorem colorTwo_even {n : ℕ} (cp : CubicPartition n) {i : ℕ} (hi : i ∈ cp.colorTwoParts) :
    Even i := by
  have hmem := cp.snd.2
  simp only [Nat.Partition.restricted, Finset.mem_filter] at hmem
  exact hmem.2 i hi

/-- The sum of all color-1 and color-2 parts of `cp : CubicPartition n` equals `n`. -/
theorem parts_sum {n : ℕ} (cp : CubicPartition n) :
    cp.colorOneParts.sum + cp.colorTwoParts.sum = n := by
  rw [colorOneParts_def, colorTwoParts_def, cp.fst.parts_sum, cp.snd.1.parts_sum]
  exact Nat.add_sub_cancel' (Nat.lt_succ_iff.mp cp.fstSum.2)

/-- Construct a `CubicPartition n` from two multisets of positive integers summing to `n`, where
the second multiset consists solely of even integers. -/
def mk' {n : ℕ} (c₁ c₂ : Multiset ℕ) (h₁ : ∀ {i}, i ∈ c₁ → 0 < i) (h₂ : ∀ {i}, i ∈ c₂ → 0 < i)
    (h₂e : ∀ {i}, i ∈ c₂ → Even i) (hsum : c₁.sum + c₂.sum = n) : CubicPartition n where
  fstSum := ⟨c₁.sum, Nat.lt_succ_of_le (Nat.le.intro hsum)⟩
  fst := ⟨c₁, h₁, rfl⟩
  snd := ⟨⟨c₂, h₂, Nat.eq_sub_of_add_eq' hsum⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hi ↦ h₂e hi⟩⟩

@[simp]
lemma colorOneParts_mk' {n : ℕ} (c₁ c₂ : Multiset ℕ) (h₁ : ∀ {i}, i ∈ c₁ → 0 < i)
    (h₂ : ∀ {i}, i ∈ c₂ → 0 < i) (h₂e : ∀ {i}, i ∈ c₂ → Even i) (hsum : c₁.sum + c₂.sum = n) :
    (mk' c₁ c₂ h₁ h₂ h₂e hsum).colorOneParts = c₁ := by rfl

@[simp]
lemma colorTwoParts_mk' {n : ℕ} (c₁ c₂ : Multiset ℕ) (h₁ : ∀ {i}, i ∈ c₁ → 0 < i)
    (h₂ : ∀ {i}, i ∈ c₂ → 0 < i) (h₂e : ∀ {i}, i ∈ c₂ → Even i) (hsum : c₁.sum + c₂.sum = n) :
    (mk' c₁ c₂ h₁ h₂ h₂e hsum).colorTwoParts = c₂ := by rfl

/-- Two cubic partitions of `n` are equal if and only if they have the same color-1 and color-2
multisets of parts. -/
@[ext]
theorem ext {n : ℕ} {a b : CubicPartition n} (h₁ : a.colorOneParts = b.colorOneParts)
    (h₂ : a.colorTwoParts = b.colorTwoParts) : a = b := by
  rcases a with ⟨k₁, p₁, q₁⟩
  rcases b with ⟨k₂, p₂, q₂⟩
  have hsum : k₁ = k₂ := by
    apply Fin.ext
    simpa [colorOneParts_def, p₁.parts_sum, p₂.parts_sum] using congrArg Multiset.sum h₁
  subst hsum
  have hp : p₁ = p₂ := Nat.Partition.ext h₁
  have hq : q₁ = q₂ := Subtype.ext (Nat.Partition.ext h₂)
  subst hp hq
  rfl

/-- Total number of parts (counted across both colors) of a cubic partition. -/
def numParts {n : ℕ} (cp : CubicPartition n) : ℕ :=
  cp.colorOneParts.card + cp.colorTwoParts.card

lemma numParts_def {n : ℕ} (cp : CubicPartition n) :
    cp.numParts = cp.colorOneParts.card + cp.colorTwoParts.card := by rfl

end CubicPartition

/-- Equivalence between `CubicPartition n` and pairs of a partition of `k ≤ n` and an even-parts
partition of `n - k`. -/
def cubicPartitionEquiv (n : ℕ) :
    CubicPartition n ≃
      Σ k : Fin (n + 1), Nat.Partition k.1 ×
        {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.restricted (n - k.1) Even} where
  toFun cp := ⟨cp.fstSum, (cp.fst, cp.snd)⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

@[simp]
lemma cubicPartitionEquiv_apply {n : ℕ} (cp : CubicPartition n) :
    cubicPartitionEquiv n cp = ⟨cp.fstSum, (cp.fst, cp.snd)⟩ := by rfl

@[simp]
lemma cubicPartitionEquiv_symm_apply {n : ℕ}
    (x : Σ k : Fin (n + 1), Nat.Partition k.1 ×
      {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.restricted (n - k.1) Even}) :
    (cubicPartitionEquiv n).symm x = ⟨x.1, x.2.1, x.2.2⟩ := by rfl

/-- Finiteness of `CubicPartition n` induced by `cubicPartitionEquiv`. -/
instance instFintypeCubicPartition (n : ℕ) : Fintype (CubicPartition n) :=
  Fintype.ofEquiv _ (cubicPartitionEquiv n).symm

/-- Predicate characterizing Chan's colored-partition description: a pair `(p, c)` where `c` is a
submultiset of the even parts of `p : Nat.Partition n` assigned to the second color. -/
def IsCubicPartition {n : ℕ} (p : Nat.Partition n) (c : Multiset ℕ) : Prop :=
  c ≤ p.parts.filter Even

lemma isCubicPartition_def {n : ℕ} (p : Nat.Partition n) (c : Multiset ℕ) :
    IsCubicPartition p c ↔ c ≤ p.parts.filter Even := Iff.rfl

/-- Equivalence between `CubicPartition n` and ordinary partitions `p : Nat.Partition n` equipped
with a submultiset `c` of even parts colored in the second color. -/
def cubicPartitionSubtypeEquiv (n : ℕ) :
    CubicPartition n ≃ {x : Nat.Partition n × Multiset ℕ // IsCubicPartition x.1 x.2} where
  toFun cp :=
    ⟨(⟨cp.colorOneParts + cp.colorTwoParts,
      fun {i} hi ↦ (Multiset.mem_add.mp hi).elim cp.colorOne_pos cp.colorTwo_pos,
      by rw [Multiset.sum_add, cp.parts_sum]⟩, cp.colorTwoParts),
      by
        dsimp only
        rw [isCubicPartition_def, Multiset.filter_add,
          Multiset.filter_eq_self.mpr fun i hi ↦ cp.colorTwo_even hi]
        exact Multiset.le_add_left _ _⟩
  invFun x :=
    CubicPartition.mk' (x.1.1.parts - x.1.2) x.1.2
      (fun {i} hi ↦ x.1.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi))
      (fun {i} hi ↦ x.1.1.parts_pos
        (Multiset.mem_of_le (x.2.trans (Multiset.filter_le _ _)) hi))
      (fun {i} hi ↦ (Multiset.mem_filter.mp (Multiset.mem_of_le x.2 hi)).2)
      (by
        have hle : x.1.2 ≤ x.1.1.parts := x.2.trans (Multiset.filter_le _ _)
        rw [← Multiset.sum_add, Multiset.sub_add_cancel hle, x.1.1.parts_sum])
  left_inv cp := by
    apply CubicPartition.ext
    · exact Multiset.add_sub_cancel_right
    · rfl
  right_inv x := by
    apply Subtype.ext
    ext1
    · refine Nat.Partition.ext ?_
      have hle : x.1.2 ≤ x.1.1.parts := x.2.trans (Multiset.filter_le _ _)
      simp [Multiset.sub_add_cancel hle]
    · rfl

@[simp]
lemma cubicPartitionSubtypeEquiv_apply_fst_parts {n : ℕ} (cp : CubicPartition n) :
    ((cubicPartitionSubtypeEquiv n cp).1.1).parts = cp.colorOneParts + cp.colorTwoParts := by rfl

@[simp]
lemma cubicPartitionSubtypeEquiv_apply_snd {n : ℕ} (cp : CubicPartition n) :
    (cubicPartitionSubtypeEquiv n cp).1.2 = cp.colorTwoParts := by rfl

@[simp]
lemma cubicPartitionSubtypeEquiv_symm_apply_colorOneParts {n : ℕ}
    (x : {x : Nat.Partition n × Multiset ℕ // IsCubicPartition x.1 x.2}) :
    ((cubicPartitionSubtypeEquiv n).symm x).colorOneParts = x.1.1.parts - x.1.2 := by rfl

@[simp]
lemma cubicPartitionSubtypeEquiv_symm_apply_colorTwoParts {n : ℕ}
    (x : {x : Nat.Partition n × Multiset ℕ // IsCubicPartition x.1 x.2}) :
    ((cubicPartitionSubtypeEquiv n).symm x).colorTwoParts = x.1.2 := by rfl

/-- Non-degenerate cubic partition of `4` with part `2` in both color 1 and color 2. -/
def cubicPartitionWitnessFour : CubicPartition 4 :=
  CubicPartition.mk' {2} {2} (fun hi ↦ by simp only [Multiset.mem_singleton] at hi; omega)
    (fun hi ↦ by simp only [Multiset.mem_singleton] at hi; omega)
    (fun hi ↦ by simp only [Multiset.mem_singleton] at hi; rw [hi]; exact ⟨1, rfl⟩)
    (by simp)

@[simp]
lemma cubicPartitionWitnessFour_numParts : cubicPartitionWitnessFour.numParts = 2 := by rfl

/-- Number of cubic partitions of `n` into an even number of parts. -/
def cubicPartitionEvenCount (n : ℕ) : ℕ :=
  #{cp : CubicPartition n | Even cp.numParts}

lemma cubicPartitionEvenCount_def (n : ℕ) :
    cubicPartitionEvenCount n = #{cp : CubicPartition n | Even cp.numParts} := by rfl

/-- Number of cubic partitions of `n` into an odd number of parts. -/
def cubicPartitionOddCount (n : ℕ) : ℕ :=
  #{cp : CubicPartition n | ¬ Even cp.numParts}

lemma cubicPartitionOddCount_def (n : ℕ) :
    cubicPartitionOddCount n = #{cp : CubicPartition n | ¬ Even cp.numParts} := by rfl

/-- Merca's alternating cubic partition function $A(n)$, defined as the difference between the
number of cubic partitions of `n` into an even number of parts and into an odd number of parts. -/
def cubicPartitionAltCount (n : ℕ) : ℤ :=
  (cubicPartitionEvenCount n : ℤ) - (cubicPartitionOddCount n : ℤ)

lemma cubicPartitionAltCount_def (n : ℕ) :
    cubicPartitionAltCount n =
      (cubicPartitionEvenCount n : ℤ) - (cubicPartitionOddCount n : ℤ) := by
  rfl

/-- Sum-of-signs formula $A(n) = \sum_{cp} (-1)^{\mathrm{numParts}(cp)}$ over all cubic
partitions of `n`. -/
theorem cubicPartitionAltCount_eq_sum (n : ℕ) :
    cubicPartitionAltCount n = ∑ cp : CubicPartition n, (-1 : ℤ) ^ cp.numParts := by
  rw [cubicPartitionAltCount_def, cubicPartitionEvenCount_def, cubicPartitionOddCount_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (CubicPartition n))
    (fun cp ↦ Even cp.numParts) (fun cp ↦ (-1 : ℤ) ^ cp.numParts)
  have heven : ∑ cp ∈ Finset.univ.filter (fun cp : CubicPartition n ↦ Even cp.numParts),
      (-1 : ℤ) ^ cp.numParts = (#{cp : CubicPartition n | Even cp.numParts} : ℤ) := by
    rw [Finset.sum_congr rfl fun cp hcp ↦ (Finset.mem_filter.mp hcp).2.neg_one_pow]
    simp
  have hodd : ∑ cp ∈ Finset.univ.filter (fun cp : CubicPartition n ↦ ¬ Even cp.numParts),
      (-1 : ℤ) ^ cp.numParts = -(#{cp : CubicPartition n | ¬ Even cp.numParts} : ℤ) := by
    rw [Finset.sum_congr rfl fun cp hcp ↦
      (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hcp).2).neg_one_pow]
    simp
  rw [← hsplit, heven, hodd, sub_eq_add_neg]

/-- Cauchy-convolution formula for $A(n)$ over the antidiagonal of `n`. -/
theorem cubicPartitionAltCount_eq_sum_antidiagonal (n : ℕ) :
    cubicPartitionAltCount n =
      ∑ x ∈ Finset.antidiagonal n,
        (∑ p : Nat.Partition x.1, (-1 : ℤ) ^ p.parts.card) *
          ∑ q ∈ Nat.Partition.restricted x.2 Even, (-1 : ℤ) ^ q.parts.card := by
  rw [cubicPartitionAltCount_eq_sum,
    Fintype.sum_equiv (cubicPartitionEquiv n) (fun cp ↦ (-1 : ℤ) ^ cp.numParts)
      (fun x ↦ (-1 : ℤ) ^ (x.2.1.parts.card + x.2.2.1.parts.card))
      (fun _ ↦ rfl),
    Fintype.sum_sigma]
  have hk_eq : ∀ k : Fin (n + 1),
      (∑ x : Nat.Partition k.1 ×
          {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.restricted (n - k.1) Even},
        (-1 : ℤ) ^ (x.1.parts.card + x.2.1.parts.card)) =
      (∑ p : Nat.Partition k.1, (-1 : ℤ) ^ p.parts.card) *
        ∑ q ∈ Nat.Partition.restricted (n - k.1) Even, (-1 : ℤ) ^ q.parts.card := fun k ↦ by
    rw [Fintype.sum_prod_type]
    simp_rw [pow_add, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_subtype (Nat.Partition.restricted _ Even) (fun _ ↦ Iff.rfl)
      (fun q ↦ (-1 : ℤ) ^ q.parts.card)]
  simp_rw [hk_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    (∑ p : Nat.Partition k, (-1 : ℤ) ^ p.parts.card) *
      ∑ q ∈ Nat.Partition.restricted (n - k) Even, (-1 : ℤ) ^ q.parts.card) (n + 1),
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k₁ k₂ ↦
      (∑ p : Nat.Partition k₁, (-1 : ℤ) ^ p.parts.card) *
        ∑ q ∈ Nat.Partition.restricted k₂ Even, (-1 : ℤ) ^ q.parts.card) n]

/-- Base value $A(0) = 1$. -/
theorem cubicPartitionAltCount_zero : cubicPartitionAltCount 0 = 1 := by
  rw [cubicPartitionAltCount_eq_sum_antidiagonal, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  have h1 : ∑ p : Nat.Partition 0, (-1 : ℤ) ^ p.parts.card = 1 := by simp
  have h2 : Nat.Partition.restricted 0 Even = Finset.univ := by
    ext q; simp [Nat.Partition.restricted]
  rw [h1, h2]
  simp

end CubicPartitionDefs

section GeneratingFunction

/-- Generating function $\sum_{n = 0}^{\infty} A(n) X^n$ of Merca's alternating cubic partition
function over an arbitrary ring `R`. -/
noncomputable def cubicPartitionAltSeries (R : Type*) [Ring R] : R⟦X⟧ :=
  mk fun n ↦ (cubicPartitionAltCount n : R)

lemma cubicPartitionAltSeries_def (R : Type*) [Ring R] :
    cubicPartitionAltSeries R = mk fun n ↦ (cubicPartitionAltCount n : R) := by rfl

@[simp, grind =]
lemma coeff_cubicPartitionAltSeries (R : Type*) [Ring R] (n : ℕ) :
    coeff n (cubicPartitionAltSeries R) = (cubicPartitionAltCount n : R) :=
  coeff_mk n _

@[simp, grind =]
lemma constantCoeff_cubicPartitionAltSeries (R : Type*) [Ring R] :
    constantCoeff (cubicPartitionAltSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_cubicPartitionAltSeries,
    cubicPartitionAltCount_zero, Int.cast_one]

@[simp]
lemma map_cubicPartitionAltSeries {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) :
    map φ (cubicPartitionAltSeries R) = cubicPartitionAltSeries S := by
  ext n; simp

/-- `cubicPartitionAltSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_cubicPartitionAltSeries (R : Type*) [Ring R] :
    IsUnit (cubicPartitionAltSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_cubicPartitionAltSeries]
  exact isUnit_one

private lemma prod_toFinsupp_neg_one_pow {R : Type*} [CommRing R] {n : ℕ} (p : Nat.Partition n) :
    p.parts.toFinsupp.prod (fun _ c ↦ (-1 : R) ^ c) = (-1 : R) ^ p.parts.card := by
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp only [Multiset.toFinsupp_apply]
  rw [Finset.prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq]

private lemma sum_genFun_even_eq {R : Type*} [CommRing R] (n : ℕ) :
    (∑ q : Nat.Partition n,
        q.parts.toFinsupp.prod (fun i c ↦ if Even i then (-1 : R) ^ c else 0)) =
      ∑ q ∈ Nat.Partition.restricted n Even, (-1 : R) ^ q.parts.card := by
  rw [← Finset.sum_subset (Finset.subset_univ (Nat.Partition.restricted n Even))]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Nat.Partition.restricted, Finset.mem_filter] at hq
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    calc ∏ i ∈ q.parts.toFinset, (if Even i then (-1 : R) ^ (q.parts.toFinsupp i) else 0)
        = ∏ i ∈ q.parts.toFinset, (-1 : R) ^ (q.parts.count i) :=
          Finset.prod_congr rfl fun i hi ↦ by
            simp [hq.2 i (Multiset.mem_toFinset.mp hi)]
      _ = (-1 : R) ^ q.parts.card := by
          rw [Finset.prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq]
  · intro q _ hq
    rw [Nat.Partition.restricted, Finset.mem_filter] at hq
    have hnot : ¬ ∀ i ∈ q.parts, Even i := fun h ↦ hq ⟨Finset.mem_univ _, h⟩
    push Not at hnot
    obtain ⟨i, hi, hne⟩ := hnot
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hi) (by simp [hne])

/-- Factorization of `cubicPartitionAltSeries ℤ` as a product of two partition generating
functions `Nat.Partition.genFun`. -/
theorem cubicPartitionAltSeries_eq_genFun_mul :
    cubicPartitionAltSeries ℤ =
      Nat.Partition.genFun (fun _ c ↦ (-1 : ℤ) ^ c) *
        Nat.Partition.genFun (fun i c ↦ if Even i then (-1 : ℤ) ^ c else 0) := by
  ext n
  rw [coeff_cubicPartitionAltSeries, cubicPartitionAltCount_eq_sum_antidiagonal, coeff_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.Partition.coeff_genFun, Nat.Partition.coeff_genFun, sum_genFun_even_eq]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ (prod_toFinsupp_neg_one_pow p).symm

private lemma one_add_X_pow_mul_genFun_factor {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {k : ℕ} (hk : 0 < k) :
    (1 + (X : R⟦X⟧) ^ k) *
        (1 + ∑' j : ℕ, ((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ (k * (j + 1))) = 1 := by
  have hs : Summable fun j : ℕ ↦ ((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ (k * (j + 1)) :=
    Nat.Partition.summable_genFun_term' (fun _ c ↦ (-1 : R) ^ c) hk.ne'
  set S : R⟦X⟧ := 1 + ∑' j : ℕ, ((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ (k * (j + 1))
  have hcoeff0 : coeff 0 S = 1 := by
    rw [map_add, coeff_one, ite_eq_left rfl,
      hs.map_tsum _ (WithPiTopology.continuous_coeff R 0)]
    have hz : ∀ j : ℕ, coeff 0 (((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ (k * (j + 1))) = 0 := by
      intro j
      rw [map_smul, coeff_X_pow, ite_eq_right (fun h ↦ by nlinarith), smul_zero]
    simp [hz]
  have hcoeff_mul : ∀ m : ℕ, coeff (k * (m + 1)) S = (-1 : R) ^ (m + 1) := fun m ↦ by
    rw [map_add, coeff_one, ite_eq_right (by nlinarith), zero_add,
      hs.map_tsum _ (WithPiTopology.continuous_coeff R (k * (m + 1)))]
    rw [tsum_eq_single m]
    · simp [coeff_X_pow]
    · intro j hj
      rw [map_smul, coeff_X_pow,
        ite_eq_right (fun h ↦ hj (Nat.succ_inj.mp (Nat.mul_left_cancel hk h.symm))), smul_zero]
  have hcoeff_ndvd : ∀ d : ℕ, ¬ k ∣ d → coeff d S = 0 := fun d hd ↦ by
    have hd0 : d ≠ 0 := fun h ↦ hd (h ▸ dvd_zero k)
    rw [map_add, coeff_one, ite_eq_right hd0, zero_add,
      hs.map_tsum _ (WithPiTopology.continuous_coeff R d)]
    have hz : ∀ j : ℕ, coeff d (((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ (k * (j + 1))) = 0 := by
      intro j
      rw [map_smul, coeff_X_pow, ite_eq_right (fun h ↦ hd ⟨j + 1, h⟩), smul_zero]
    simp [hz]
  ext d
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul']
  by_cases hd0 : d = 0
  · subst hd0
    have hnot : ¬ k ≤ 0 := by omega
    simp [hcoeff0, hnot]
  · simp only [coeff_one, hd0, ↓reduceIte]
    split_ifs with hkd
    · by_cases hdvd : k ∣ d
      · obtain ⟨q, hq⟩ := hdvd
        rcases q with _ | m
        · exact absurd (by simpa using hq) hd0
        · rcases m with _ | m'
          · rw [hq, hcoeff_mul 0, show k * (0 + 1) - k = 0 by omega, hcoeff0, pow_one,
              neg_add_cancel]
          · rw [hq, show k * (m' + 1 + 1) - k = k * (m' + 1) by
              rw [Nat.mul_add, mul_one, Nat.add_sub_cancel],
              hcoeff_mul (m' + 1), hcoeff_mul m', pow_succ, mul_neg_one, neg_add_cancel]
      · have hndvd2 : ¬ k ∣ d - k := fun ⟨q, hq⟩ ↦
          hdvd ⟨q + 1, by rw [Nat.mul_add, mul_one, ← hq]; exact (Nat.sub_add_cancel hkd).symm⟩
        rw [hcoeff_ndvd d hdvd, hcoeff_ndvd (d - k) hndvd2, add_zero]
    · have hndvd : ¬ k ∣ d := fun ⟨q, hq⟩ ↦ by
        rcases q with _ | q'
        · exact hd0 (by simpa using hq)
        · exact hkd (hq ▸ Nat.le_mul_of_pos_right k (Nat.succ_pos q'))
      rw [hcoeff_ndvd d hndvd, add_zero]

private lemma dvd_one_add_X_pow_loc {R : Type*} [CommRing R] {c : ℕ} (hc : c ≠ 0) (b : ℕ) :
    ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 + (X : R⟦X⟧) ^ (c * i + b)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩

private lemma dvd_genFun_factor {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (f : ℕ → ℕ → R) :
    ∀ d, ∃ B, ∀ i, B ≤ i →
      X ^ (d + 1) ∣
        (1 + ∑' j : ℕ, f (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) - 1 := by
  intro d
  refine ⟨d + 1, fun i hi ↦ ?_⟩
  rw [add_sub_cancel_left, X_pow_dvd_iff]
  intro m hm
  have hs := Nat.Partition.summable_genFun_term f i
  rw [hs.map_tsum _ (WithPiTopology.continuous_coeff R m)]
  have hz : ∀ j : ℕ, coeff m (f (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = 0 := by
    intro j
    rw [map_smul, coeff_X_pow, ite_eq_right (by nlinarith), smul_zero]
  simp [hz]

private lemma genFun_neg_one_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    Nat.Partition.genFun (fun _ c ↦ (-1 : R) ^ c) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)) := by
  have hprod :
      (∏' i : ℕ, (1 + (X : R⟦X⟧) ^ (i + 1))) * Nat.Partition.genFun (fun _ c ↦ (-1 : R) ^ c) =
        1 := by
    rw [Nat.Partition.genFun_eq_tprod,
      tprod_mul_tprod (by simpa only [one_mul] using dvd_one_add_X_pow_loc (R := R) one_ne_zero 1)
        (dvd_genFun_factor (R := R) (fun _ c ↦ (-1 : R) ^ c))]
    have hone : (fun i : ℕ ↦ (1 + (X : R⟦X⟧) ^ (i + 1)) *
        (1 + ∑' j : ℕ, ((-1 : R) ^ (j + 1)) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)))) =
        fun _ ↦ (1 : R⟦X⟧) := by
      funext i
      exact one_add_X_pow_mul_genFun_factor (Nat.succ_pos i)
    rw [hone, tprod_one]
  calc Nat.Partition.genFun (fun _ c ↦ (-1 : R) ^ c)
      = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' i : ℕ, (1 + (X : R⟦X⟧) ^ (i + 1)))) *
          Nat.Partition.genFun (fun _ c ↦ (-1 : R) ^ c) := by
        rw [mul_comm (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))),
          tprod_one_add_succ_mul_tprod_one_sub_odd, one_mul]
    _ = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          ((∏' i : ℕ, (1 + (X : R⟦X⟧) ^ (i + 1))) *
            Nat.Partition.genFun (fun _ c ↦ (-1 : R) ^ c)) := mul_assoc _ _ _
    _ = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)) := by rw [hprod, mul_one]

private lemma genFun_even_neg_one_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    Nat.Partition.genFun (fun i c ↦ if Even i then (-1 : R) ^ c else 0) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2)) := by
  let h : ℕ → R⟦X⟧ := fun i ↦ if Even (i + 1) then 1 + (X : R⟦X⟧) ^ (i + 1) else 1
  have hdvd_h : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ h i - 1 := fun d ↦ ⟨d + 1, fun i hi ↦ by
    dsimp only [h]
    split_ifs
    · rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)
    · simp⟩
  have hprod : (∏' i : ℕ, h i) *
      Nat.Partition.genFun (fun i c ↦ if Even i then (-1 : R) ^ c else 0) = 1 := by
    rw [Nat.Partition.genFun_eq_tprod,
      tprod_mul_tprod hdvd_h
        (dvd_genFun_factor (R := R) (fun i c ↦ if Even i then (-1 : R) ^ c else 0))]
    have hone : (fun i : ℕ ↦ h i * (1 + ∑' j : ℕ,
        (if Even (i + 1) then (-1 : R) ^ (j + 1) else 0) •
          (X : R⟦X⟧) ^ ((i + 1) * (j + 1)))) = fun _ ↦ (1 : R⟦X⟧) := by
      funext i
      dsimp only [h]
      split_ifs with he
      · simpa [he] using one_add_X_pow_mul_genFun_factor (R := R) (Nat.succ_pos i)
      · simp
    rw [hone, tprod_one]
  have hh_expand : ∏' i : ℕ, h i =
      expand 2 (NeZero.ne 2) (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) := by
    have hsplit := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 2) hdvd_h
    rw [Finset.prod_range_succ, Finset.prod_range_one] at hsplit
    have h0 : ∏' n : ℕ, h (2 * n + 0) = 1 := by
      have : (fun n : ℕ ↦ h (2 * n + 0)) = fun _ ↦ (1 : R⟦X⟧) := by
        funext n; dsimp only [h]
        exact ite_eq_right (by rw [add_zero, Nat.not_even_iff_odd]; exact ⟨n, rfl⟩)
      rw [this, tprod_one]
    have h1 : (fun n : ℕ ↦ h (2 * n + 1)) =
        fun n ↦ expand 2 (NeZero.ne 2) (1 + (X : R⟦X⟧) ^ (n + 1)) := by
      funext n
      dsimp only [h]
      rw [ite_eq_left ⟨n + 1, by omega⟩, map_add, map_one, map_pow, expand_X, ← pow_mul,
        show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    have hm : Multipliable fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (n + 1)) :=
      (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
        rw [add_sub_cancel_left]
        exact pow_dvd_pow (X : R⟦X⟧)
          (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega)).multipliable
    rw [hsplit, h0, one_mul, h1, ← expand_tprod hm]
  have hodd_expand : ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2)) =
      expand 2 (NeZero.ne 2) (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) := by
    have hm : Multipliable fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * n + 1)) :=
      (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧)
          (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega))).multipliable
    rw [expand_tprod hm]
    congr 1
    funext n
    rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]
    congr 2; omega
  have hrecip : (∏' i : ℕ, h i) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) = 1 := by
    rw [hh_expand, hodd_expand, ← map_mul, tprod_one_add_succ_mul_tprod_one_sub_odd, map_one]
  calc Nat.Partition.genFun (fun i c ↦ if Even i then (-1 : R) ^ c else 0)
      = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) * (∏' i : ℕ, h i)) *
          Nat.Partition.genFun (fun i c ↦ if Even i then (-1 : R) ^ c else 0) := by
        rw [mul_comm (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))), hrecip, one_mul]
    _ = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) *
          ((∏' i : ℕ, h i) *
            Nat.Partition.genFun (fun i c ↦ if Even i then (-1 : R) ^ c else 0)) :=
        mul_assoc _ _ _
    _ = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2)) := by rw [hprod, mul_one]

/-- Infinite product identity for the alternating cubic partition generating function:
`cubicPartitionAltSeries R = (X; X^2)_∞ * (X^2; X^4)_∞`. -/
theorem cubicPartitionAltSeries_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    cubicPartitionAltSeries R =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) := by
  have hmap : cubicPartitionAltSeries R =
      Nat.Partition.genFun (fun _ c ↦ (-1 : R) ^ c) *
        Nat.Partition.genFun (fun i c ↦ if Even i then (-1 : R) ^ c else 0) := by
    rw [← map_cubicPartitionAltSeries (Int.castRingHom R), cubicPartitionAltSeries_eq_genFun_mul,
      map_mul]
    congr 1 <;>
    · ext n
      simp only [coeff_map, Nat.Partition.coeff_genFun, map_sum, Finsupp.prod, map_prod]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      simp
  rw [hmap, genFun_neg_one_eq_tprod, genFun_even_neg_one_eq_tprod]

/-- Denominator-free Euler pentagonal relation:
`cubicPartitionAltSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) = pentagonalSeries R`. -/
theorem cubicPartitionAltSeries_mul_expand_four (R : Type*) [CommRing R] :
    cubicPartitionAltSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      pentagonalSeries R := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [cubicPartitionAltSeries_eq_tprod, mul_assoc,
    tprod_one_sub_four_add_two_mul_expand_four, tprod_one_sub_odd_mul_expand_two]

/-- Commuted denominator-free Euler pentagonal relation:
`expand 4 (NeZero.ne 4) (pentagonalSeries R) * cubicPartitionAltSeries R = pentagonalSeries R`. -/
theorem expand_four_mul_cubicPartitionAltSeries (R : Type*) [CommRing R] :
    expand 4 (NeZero.ne 4) (pentagonalSeries R) * cubicPartitionAltSeries R =
      pentagonalSeries R := by
  rw [mul_comm, cubicPartitionAltSeries_mul_expand_four]

end GeneratingFunction

section ConcreteValues

private lemma coeff_pentagonalSeries_int_eq_zero {n : ℕ} (hn : n = 3 ∨ n = 4) :
    coeff n (pentagonalSeries ℤ) = 0 := by
  refine coeff_pentagonalSeries_eq_zero ℤ fun ⟨k, hk⟩ ↦ ?_
  have h := two_mul_natCast_pentagonal k
  rw [hk] at h
  have hn4 : (n : ℤ) ≤ 4 := by omega
  have h1 : -1 ≤ k := by
    by_contra! hlt
    have hk1 : k ≤ -2 := by omega
    have hk2 : 3 * k - 1 ≤ -7 := by omega
    nlinarith
  have h2 : k ≤ 1 := by
    by_contra! hlt
    have hk1 : 2 ≤ k := by omega
    have hk2 : 5 ≤ 3 * k - 1 := by omega
    nlinarith
  interval_cases k <;> omega

private lemma coeff_expand_four_pentagonal_le_five {m : ℕ} (hm : m ≤ 5) :
    coeff m (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) =
      if m = 0 then 1 else if m = 4 then -1 else 0 := by
  interval_cases m
  · rw [show (0 : ℕ) = 4 * 0 by rfl, coeff_expand_mul]
    simp
  · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide)
  · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide)
  · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide)
  · have h4 := coeff_expand_mul 4 (NeZero.ne 4) (pentagonalSeries ℤ) 1
    rw [show (4 : ℕ) * 1 = 4 from rfl] at h4
    have hp : pentagonal 1 = 1 := by simp [pentagonal_def]
    have hp1 : coeff 1 (pentagonalSeries ℤ) = -1 := by
      simpa [hp] using coeff_pentagonalSeries_pentagonal ℤ 1
    rw [h4, hp1]
    simp
  · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide)

private lemma cubicPartitionAltCount_eq_of_le_five {n : ℕ} (hn : n ≤ 5) :
    cubicPartitionAltCount n = coeff n (pentagonalSeries ℤ) -
      ∑ k ∈ Finset.range n, cubicPartitionAltCount k *
        (if n - k = 0 then 1 else if n - k = 4 then -1 else 0) := by
  have h := congrArg (coeff n) (cubicPartitionAltSeries_mul_expand_four ℤ)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at h
  simp only [coeff_cubicPartitionAltSeries, Int.cast_id, Nat.sub_self,
    coeff_expand_four_pentagonal_le_five (by omega : 0 ≤ 5), ↓reduceIte, mul_one] at h
  have hsum : ∑ k ∈ Finset.range n, cubicPartitionAltCount k *
        coeff (n - k) (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) =
      ∑ k ∈ Finset.range n, cubicPartitionAltCount k *
        (if n - k = 0 then 1 else if n - k = 4 then -1 else 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      rw [coeff_expand_four_pentagonal_le_five (by omega)]
  rw [hsum] at h
  linarith

/-- Concrete witness $A(1) = -1$. -/
theorem cubicPartitionAltCount_one : cubicPartitionAltCount 1 = -1 := by
  rw [cubicPartitionAltCount_eq_of_le_five (by decide)]
  have hp1 : coeff 1 (pentagonalSeries ℤ) = -1 := by
    have hp : pentagonal 1 = 1 := by simp [pentagonal_def]
    simpa [hp] using coeff_pentagonalSeries_pentagonal ℤ 1
  rw [hp1]
  simp

/-- Concrete witness $A(2) = -1$. -/
theorem cubicPartitionAltCount_two : cubicPartitionAltCount 2 = -1 := by
  rw [cubicPartitionAltCount_eq_of_le_five (by decide)]
  have hp2 : coeff 2 (pentagonalSeries ℤ) = -1 := by
    have hp : pentagonal (-1) = 2 := by simp [pentagonal_def]
    simpa [hp] using coeff_pentagonalSeries_pentagonal ℤ (-1)
  rw [hp2]
  simp [Finset.sum_range_succ]

/-- Concrete witness $A(3) = 0$. -/
theorem cubicPartitionAltCount_three : cubicPartitionAltCount 3 = 0 := by
  rw [cubicPartitionAltCount_eq_of_le_five (by decide),
    coeff_pentagonalSeries_int_eq_zero (Or.inl rfl)]
  simp [Finset.sum_range_succ]

/-- Concrete witness $A(4) = 1$. -/
theorem cubicPartitionAltCount_four : cubicPartitionAltCount 4 = 1 := by
  rw [cubicPartitionAltCount_eq_of_le_five (by decide),
    coeff_pentagonalSeries_int_eq_zero (Or.inr rfl)]
  simp [Finset.sum_range_succ, cubicPartitionAltCount_zero]

/-- Concrete witness $A(5) = 0$. -/
theorem cubicPartitionAltCount_five : cubicPartitionAltCount 5 = 0 := by
  rw [cubicPartitionAltCount_eq_of_le_five (by decide)]
  have hp5 : coeff 5 (pentagonalSeries ℤ) = 1 := by
    have hp : pentagonal 2 = 5 := by simp [pentagonal_def]
    simpa [hp] using coeff_pentagonalSeries_pentagonal ℤ 2
  rw [hp5]
  simp [Finset.sum_range_succ, cubicPartitionAltCount_one]

end ConcreteValues

end Papers.arxiv_2208_11249
