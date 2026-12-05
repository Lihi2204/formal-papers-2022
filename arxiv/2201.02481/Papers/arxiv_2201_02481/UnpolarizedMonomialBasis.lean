module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zahraa Mohsen and Hussein Mourtada,
"Neighborly partitions and the numerators of Rogers-Ramanujan identities",
arXiv:2201.02481v1 (2022-01-07), https://arxiv.org/abs/2201.02481.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2201_02481.Defs
public import Papers.arxiv_2201_02481.DualIdentities
public import Papers.arxiv_2201_02481.MonomialPolarization

/-!
# Standard Monomial Basis and Hilbert-Poincare Series of the Unpolarized Algebra

This module constructs the explicit bijection between weight-`h` standard monomials of the
unpolarized quotient algebra $R_i = K[x_j : j \ge 3 - i] / \langle x_j^2, x_j x_{j+1} :
j \ge 3 - i \rangle$ and the Rogers-Ramanujan gap-two partition family $\mathcal{T}_i(h)$,
transports the standard-monomial basis to a `K`-basis of $(R_i)_h$ indexed by $\mathcal{T}_i(h)$,
and derives the dimension formula $\dim_K (R_i)_h = |\mathcal{T}_i(h)|$ and the Hilbert-Poincare
series identity $\mathcal{HP}_{R_i}(X) = \sum_{h \ge 0} |\mathcal{T}_i(h)| X^h$ from Section 2.3
of Zahraa Mohsen and Hussein Mourtada, *Neighborly partitions and the numerators of
Rogers-Ramanujan identities* (`arXiv:2201.02481v1`), under standard Lean axioms and without
invoking the Rogers-Ramanujan identities.

## Main declarations

* `Papers.arxiv_2201_02481.monomial_one_notMem_unpolarizedIdeal_iff`,
  `Papers.arxiv_2201_02481.monomial_one_notMem_unpolarizedIdeal_iff_not_and`: characterization
  of standard monomials outside `unpolarizedIdeal K i` as squarefree exponents without adjacent
  supported indices.
* `Papers.arxiv_2201_02481.standardWeightIdxUnpolarizedEquivRogersRamanujanT`: explicit
  equivalence between weight-`h` standard monomials of $R_i$ and
  `{p : h.Partition // p ∈ rogersRamanujanT i h}` for $i \in \{1, 2\}$.
* `Papers.arxiv_2201_02481.unpolarizedGradingBasisRogersRamanujanT`,
  `Papers.arxiv_2201_02481.finrank_unpolarizedGrading_eq_card_rogersRamanujanT`: `K`-basis of
  `unpolarizedGrading K i h` indexed by $\mathcal{T}_i(h)$ and the graded dimension formula
  $\dim_K (R_i)_h = |\mathcal{T}_i(h)|$.
* `Papers.arxiv_2201_02481.hilbertPoincareSeries_unpolarized_eq_mk_card_rogersRamanujanT`,
  `Papers.arxiv_2201_02481.hasSum_card_rogersRamanujanT_eq_hilbertPoincareSeries_unpolarized`,
  `Papers.arxiv_2201_02481.hilbertPoincareSeries_unpolarized_two_eq_tsum_rogersRamanujan_rr1`,
  `Papers.arxiv_2201_02481.hilbertPoincareSeries_unpolarized_one_eq_tsum_rogersRamanujan_rr2`:
  formal power series, `HasSum`, and $q$-series sum-side identifications for
  $\mathcal{HP}_{R_i}(X)$.
* `Papers.arxiv_2201_02481.finrank_unpolarizedGrading_one_six`,
  `Papers.arxiv_2201_02481.finrank_unpolarizedGrading_two_six`: concrete intended-domain
  dimension checks over `ℚ` at weight `h = 6`.

## Source correspondence

* Section 2.3 (`arXiv:2201.02481v1`, `main.tex` lines 392–400):
  `Papers.arxiv_2201_02481.monomial_one_notMem_unpolarizedIdeal_iff`,
  `Papers.arxiv_2201_02481.standardWeightIdxUnpolarizedEquivRogersRamanujanT`,
  `Papers.arxiv_2201_02481.unpolarizedGradingBasisRogersRamanujanT`,
  `Papers.arxiv_2201_02481.finrank_unpolarizedGrading_eq_card_rogersRamanujanT`,
  `Papers.arxiv_2201_02481.hilbertPoincareSeries_unpolarized_eq_mk_card_rogersRamanujanT`,
  `Papers.arxiv_2201_02481.hasSum_card_rogersRamanujanT_eq_hilbertPoincareSeries_unpolarized`,
  `Papers.arxiv_2201_02481.hilbertPoincareSeries_unpolarized_two_eq_tsum_rogersRamanujan_rr1`,
  `Papers.arxiv_2201_02481.hilbertPoincareSeries_unpolarized_one_eq_tsum_rogersRamanujan_rr2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02481

open MvPolynomial TauCeti.GradedAlgebra
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Standard-monomial characterization for the unpolarized ideal -/

/-- Over a nontrivial commutative semiring `K`, a monomial `monomial d 1` lies outside
`unpolarizedIdeal K i` if and only if every variable has exponent at most `1` and no variable and
its successor both appear with nonzero exponent. -/
theorem monomial_one_notMem_unpolarizedIdeal_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {i : ℕ} {d : UnpolarizedVar i →₀ ℕ} :
    monomial d (1 : K) ∉ unpolarizedIdeal K i ↔
      (∀ j : UnpolarizedVar i, d j ≤ 1) ∧
        (∀ j : UnpolarizedVar i, d j = 0 ∨ d (unpolSucc j) = 0) := by
  rw [monomial_one_mem_unpolarizedIdeal_iff, not_exists, ← forall_and]
  exact forall_congr' fun j ↦ by omega

/-- Equivalent negation-of-conjunction form of `monomial_one_notMem_unpolarizedIdeal_iff`:
`monomial d 1 ∉ unpolarizedIdeal K i` if and only if `∀ j, d j ≤ 1` and
`∀ j, ¬(1 ≤ d j ∧ 1 ≤ d (unpolSucc j))`. -/
theorem monomial_one_notMem_unpolarizedIdeal_iff_not_and {K : Type*} [CommSemiring K]
    [Nontrivial K] {i : ℕ} {d : UnpolarizedVar i →₀ ℕ} :
    monomial d (1 : K) ∉ unpolarizedIdeal K i ↔
      (∀ j : UnpolarizedVar i, d j ≤ 1) ∧
        (∀ j : UnpolarizedVar i, ¬(1 ≤ d j ∧ 1 ≤ d (unpolSucc j))) := by
  rw [monomial_one_notMem_unpolarizedIdeal_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ by omega

/-- Every variable in the support of a standard monomial outside `unpolarizedIdeal K i` has
exponent `1`. -/
theorem apply_eq_one_of_mem_support_of_notMem_unpolarizedIdeal {K : Type*} [CommSemiring K]
    [Nontrivial K] {i : ℕ} {d : UnpolarizedVar i →₀ ℕ}
    (hd : monomial d (1 : K) ∉ unpolarizedIdeal K i) {j : UnpolarizedVar i}
    (hj : j ∈ d.support) : d j = 1 := by
  have hle := (monomial_one_notMem_unpolarizedIdeal_iff.mp hd).1 j
  have hne := Finsupp.mem_support_iff.mp hj
  omega

/-! ### 2. Explicit bijection between weight-`h` standard monomials and $\mathcal{T}_i(h)$ -/

private lemma three_sub_le_of_mem_rogersRamanujanT {i h : ℕ} (hi : i = 1 ∨ i = 2)
    {p : h.Partition} (hp : p ∈ rogersRamanujanT i h) {a : ℕ} (ha : a ∈ p.parts) :
    3 - i ≤ a := by
  rw [mem_rogersRamanujanT] at hp
  rcases hi with rfl | rfl
  · exact (isRogersRamanujanT_one_iff_two_le.mp hp).2.2 a ha
  · exact p.parts_pos ha

private def unpolStdParts {i : ℕ} (d : UnpolarizedVar i →₀ ℕ) : Finset ℕ :=
  d.support.map (Function.Embedding.subtype fun a : ℕ ↦ 3 - i ≤ a)

private lemma mem_unpolStdParts_iff {i : ℕ} {d : UnpolarizedVar i →₀ ℕ} {a : ℕ} :
    a ∈ unpolStdParts d ↔ ∃ j ∈ d.support, j.1 = a :=
  Finset.mem_map

private lemma unpolStdParts_pos {i : ℕ} (hi : i = 1 ∨ i = 2) (d : UnpolarizedVar i →₀ ℕ)
    {a : ℕ} (ha : a ∈ (unpolStdParts d).val) : 0 < a := by
  obtain ⟨j, _, rfl⟩ := mem_unpolStdParts_iff.mp ha
  have hj := j.2
  rcases hi with rfl | rfl <;> omega

private lemma unpolStdParts_sum {K : Type*} [CommSemiring K] [Nontrivial K] {i h : ℕ}
    {d : UnpolarizedVar i →₀ ℕ} (hwt : Finsupp.weight (unpolWeight i) d = h)
    (hnot : monomial d (1 : K) ∉ unpolarizedIdeal K i) :
    (unpolStdParts d).val.sum = h := by
  change ∑ j ∈ d.support, j.1 = h
  rw [← hwt, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [apply_eq_one_of_mem_support_of_notMem_unpolarizedIdeal hnot hj, one_smul, unpolWeight_def]

private def unpolStdPartition {K : Type*} [CommSemiring K] [Nontrivial K] {i h : ℕ}
    (hi : i = 1 ∨ i = 2) (d : StandardWeightIdx (unpolWeight i) (unpolarizedIdeal K i) h) :
    h.Partition where
  parts := (unpolStdParts d.1).val
  parts_pos := unpolStdParts_pos hi d.1
  parts_sum := unpolStdParts_sum d.2.1 d.2.2

private lemma unpolStdPartition_mem_rogersRamanujanT {K : Type*} [CommSemiring K] [Nontrivial K]
    {i h : ℕ} (hi : i = 1 ∨ i = 2)
    (d : StandardWeightIdx (unpolWeight i) (unpolarizedIdeal K i) h) :
    unpolStdPartition hi d ∈ rogersRamanujanT i h := by
  have hnot := monomial_one_notMem_unpolarizedIdeal_iff.mp d.2.2
  rw [mem_rogersRamanujanT, isRogersRamanujanT_iff_nodup]
  refine ⟨(unpolStdParts d.1).nodup, ?_, ?_⟩
  · intro a ha ha1
    obtain ⟨j, hj, rfl⟩ := mem_unpolStdParts_iff.mp ha
    obtain ⟨k, hk, hka⟩ := mem_unpolStdParts_iff.mp ha1
    have hkj : k = unpolSucc j := Subtype.ext (by rw [unpolSucc_val]; exact hka)
    have hdj : d.1 j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have hdk : d.1 (unpolSucc j) ≠ 0 := hkj ▸ Finsupp.mem_support_iff.mp hk
    exact (hnot.2 j).elim hdj hdk
  · rcases hi with rfl | rfl
    · change Multiset.count 1 (unpolStdParts d.1).val ≤ 0
      rw [Nat.le_zero, Multiset.count_eq_zero]
      intro h1
      obtain ⟨j, _, hj1⟩ := mem_unpolStdParts_iff.mp h1
      have hj2 := j.2
      omega
    · exact Multiset.nodup_iff_count_le_one.mp (unpolStdParts d.1).nodup 1

private def partitionUnpolEmb {i h : ℕ} (hi : i = 1 ∨ i = 2)
    (p : {p : h.Partition // p ∈ rogersRamanujanT i h}) :
    {a : ℕ // a ∈ p.1.parts.toFinset} ↪ UnpolarizedVar i where
  toFun a := ⟨a.1, three_sub_le_of_mem_rogersRamanujanT hi p.2 (Multiset.mem_toFinset.mp a.2)⟩
  inj' _ _ hab := Subtype.ext (congrArg (Subtype.val : UnpolarizedVar i → ℕ) hab)

private def partitionUnpolSupp {i h : ℕ} (hi : i = 1 ∨ i = 2)
    (p : {p : h.Partition // p ∈ rogersRamanujanT i h}) : Finset (UnpolarizedVar i) :=
  p.1.parts.toFinset.attach.map (partitionUnpolEmb hi p)

private noncomputable def partitionToUnpolExp {i h : ℕ} (hi : i = 1 ∨ i = 2)
    (p : {p : h.Partition // p ∈ rogersRamanujanT i h}) : UnpolarizedVar i →₀ ℕ :=
  Finsupp.onFinset (partitionUnpolSupp hi p)
    (fun j ↦ if j.1 ∈ p.1.parts then 1 else 0)
    fun j hj ↦ by
      have hjmem : j.1 ∈ p.1.parts := by
        by_contra hnot
        exact hj (ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot)
      exact Finset.mem_map.mpr
        ⟨⟨j.1, Multiset.mem_toFinset.mpr hjmem⟩, Finset.mem_attach _ _, rfl⟩

private lemma partitionToUnpolExp_apply {i h : ℕ} (hi : i = 1 ∨ i = 2)
    (p : {p : h.Partition // p ∈ rogersRamanujanT i h}) (j : UnpolarizedVar i) :
    partitionToUnpolExp hi p j = if j.1 ∈ p.1.parts then 1 else 0 :=
  Finsupp.onFinset_apply

private lemma mem_support_partitionToUnpolExp_iff {i h : ℕ} (hi : i = 1 ∨ i = 2)
    (p : {p : h.Partition // p ∈ rogersRamanujanT i h}) {j : UnpolarizedVar i} :
    j ∈ (partitionToUnpolExp hi p).support ↔ j.1 ∈ p.1.parts := by
  rw [Finsupp.mem_support_iff, partitionToUnpolExp_apply]
  split_ifs with hj <;> simp [hj]

private lemma weight_partitionToUnpolExp {i h : ℕ} (hi : i = 1 ∨ i = 2)
    (p : {p : h.Partition // p ∈ rogersRamanujanT i h}) :
    Finsupp.weight (unpolWeight i) (partitionToUnpolExp hi p) = h := by
  have hpT := isRogersRamanujanT_iff_nodup.mp (mem_rogersRamanujanT.mp p.2)
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hsum_eq : (∑ j ∈ (partitionToUnpolExp hi p).support,
        partitionToUnpolExp hi p j • unpolWeight i j) =
      (unpolStdParts (partitionToUnpolExp hi p)).val.sum := by
    change _ = ∑ j ∈ (partitionToUnpolExp hi p).support, j.1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjmem := (mem_support_partitionToUnpolExp_iff hi p).mp hj
    rw [partitionToUnpolExp_apply, ite_eq_left_iff.mpr (fun hnot ↦ absurd hjmem hnot),
      one_smul, unpolWeight_def]
  have hparts : unpolStdParts (partitionToUnpolExp hi p) = p.1.parts.toFinset := by
    ext a
    rw [mem_unpolStdParts_iff, Multiset.mem_toFinset]
    refine ⟨fun ⟨j, hj, hja⟩ ↦ hja ▸ (mem_support_partitionToUnpolExp_iff hi p).mp hj, fun ha ↦ ?_⟩
    exact ⟨⟨a, three_sub_le_of_mem_rogersRamanujanT hi p.2 ha⟩,
      (mem_support_partitionToUnpolExp_iff hi p).mpr ha, rfl⟩
  rw [hsum_eq, hparts, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hpT.1]
  exact p.1.parts_sum

private lemma monomial_partitionToUnpolExp_notMem {K : Type*} [CommSemiring K] [Nontrivial K]
    {i h : ℕ} (hi : i = 1 ∨ i = 2) (p : {p : h.Partition // p ∈ rogersRamanujanT i h}) :
    monomial (partitionToUnpolExp hi p) (1 : K) ∉ unpolarizedIdeal K i := by
  have hpT := isRogersRamanujanT_iff_nodup.mp (mem_rogersRamanujanT.mp p.2)
  rw [monomial_one_notMem_unpolarizedIdeal_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [partitionToUnpolExp_apply]
    split_ifs <;> omega
  · by_cases hj : j.1 ∈ p.1.parts
    · right
      rw [partitionToUnpolExp_apply, unpolSucc_val,
        ite_eq_right_iff.mpr fun hsucc ↦ absurd hsucc (hpT.2.1 j.1 hj)]
    · left
      rw [partitionToUnpolExp_apply, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hj]

/-- Explicit equivalence between weight-`h` standard monomials of the unpolarized quotient algebra
$R_i = K[x_j : j \ge 3 - i] / \langle x_j^2, x_j x_{j+1} : j \ge 3 - i \rangle$ and the
Rogers-Ramanujan partition family $\mathcal{T}_i(h)$ for $i \in \{1, 2\}$. -/
noncomputable def standardWeightIdxUnpolarizedEquivRogersRamanujanT (K : Type*) [CommRing K]
    [Nontrivial K] {i : ℕ} (hi : i = 1 ∨ i = 2) (h : ℕ) :
    StandardWeightIdx (unpolWeight i) (unpolarizedIdeal K i) h ≃
      {p : h.Partition // p ∈ rogersRamanujanT i h} where
  toFun d := ⟨unpolStdPartition hi d, unpolStdPartition_mem_rogersRamanujanT hi d⟩
  invFun p := ⟨partitionToUnpolExp hi p, weight_partitionToUnpolExp hi p,
    monomial_partitionToUnpolExp_notMem hi p⟩
  left_inv d := by
    apply Subtype.ext
    ext j
    rw [partitionToUnpolExp_apply]
    change (if j.1 ∈ unpolStdParts d.1 then 1 else 0) = d.1 j
    have hmem : j.1 ∈ unpolStdParts d.1 ↔ j ∈ d.1.support := by
      rw [mem_unpolStdParts_iff]
      exact ⟨fun ⟨k, hk, hkj⟩ ↦ Subtype.ext hkj ▸ hk, fun hj ↦ ⟨j, hj, rfl⟩⟩
    by_cases hj : j ∈ d.1.support
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hmem.mpr hj) hnot]
      exact (apply_eq_one_of_mem_support_of_notMem_unpolarizedIdeal d.2.2 hj).symm
    · rw [ite_eq_right_iff.mpr fun hmem' ↦ absurd (hmem.mp hmem') hj]
      exact (Finsupp.notMem_support_iff.mp hj).symm
  right_inv p := by
    apply Subtype.ext
    ext1
    have hnodup_lhs : (unpolStdParts (partitionToUnpolExp hi p)).val.Nodup :=
      (unpolStdParts (partitionToUnpolExp hi p)).nodup
    have hnodup_rhs : p.1.parts.Nodup :=
      (isRogersRamanujanT_iff_nodup.mp (mem_rogersRamanujanT.mp p.2)).1
    refine (Multiset.Nodup.ext hnodup_lhs hnodup_rhs).mpr fun a ↦ ?_
    change a ∈ unpolStdParts (partitionToUnpolExp hi p) ↔ a ∈ p.1.parts
    rw [mem_unpolStdParts_iff]
    exact ⟨fun ⟨j, hj, hja⟩ ↦ hja ▸ (mem_support_partitionToUnpolExp_iff hi p).mp hj, fun ha ↦
      ⟨⟨a, three_sub_le_of_mem_rogersRamanujanT hi p.2 ha⟩,
        (mem_support_partitionToUnpolExp_iff hi p).mpr ha, rfl⟩⟩

@[simp, grind =]
theorem parts_standardWeightIdxUnpolarizedEquivRogersRamanujanT_apply (K : Type*) [CommRing K]
    [Nontrivial K] {i : ℕ} (hi : i = 1 ∨ i = 2) (h : ℕ)
    (d : StandardWeightIdx (unpolWeight i) (unpolarizedIdeal K i) h) :
    ((standardWeightIdxUnpolarizedEquivRogersRamanujanT K hi h d).1).parts =
      (d.1.support.map (Function.Embedding.subtype fun a : ℕ ↦ 3 - i ≤ a)).val := by rfl

/-- Membership characterization for the parts of the partition associated to a weight-`h` standard
monomial of $R_i$. -/
theorem mem_parts_standardWeightIdxUnpolarizedEquivRogersRamanujanT_iff (K : Type*) [CommRing K]
    [Nontrivial K] {i : ℕ} (hi : i = 1 ∨ i = 2) (h : ℕ)
    (d : StandardWeightIdx (unpolWeight i) (unpolarizedIdeal K i) h) (a : ℕ) :
    a ∈ ((standardWeightIdxUnpolarizedEquivRogersRamanujanT K hi h d).1).parts ↔
      ∃ j ∈ d.1.support, j.1 = a := by
  rw [parts_standardWeightIdxUnpolarizedEquivRogersRamanujanT_apply]
  exact Finset.mem_map

@[simp, grind =]
theorem standardWeightIdxUnpolarizedEquivRogersRamanujanT_symm_coe_apply (K : Type*) [CommRing K]
    [Nontrivial K] {i : ℕ} (hi : i = 1 ∨ i = 2) (h : ℕ)
    (p : {p : h.Partition // p ∈ rogersRamanujanT i h}) (j : UnpolarizedVar i) :
    (((standardWeightIdxUnpolarizedEquivRogersRamanujanT K hi h).symm p).1) j =
      if j.1 ∈ p.1.parts then 1 else 0 :=
  partitionToUnpolExp_apply hi p j

/-- Support characterization for the standard-monomial exponent associated to a partition in
$\mathcal{T}_i(h)$. -/
theorem mem_support_standardWeightIdxUnpolarizedEquivRogersRamanujanT_symm_iff (K : Type*)
    [CommRing K] [Nontrivial K] {i : ℕ} (hi : i = 1 ∨ i = 2) (h : ℕ)
    (p : {p : h.Partition // p ∈ rogersRamanujanT i h}) (j : UnpolarizedVar i) :
    j ∈ (((standardWeightIdxUnpolarizedEquivRogersRamanujanT K hi h).symm p).1).support ↔
      j.1 ∈ p.1.parts := by
  rw [Finsupp.mem_support_iff, standardWeightIdxUnpolarizedEquivRogersRamanujanT_symm_coe_apply]
  split_ifs with hj <;> simp [hj]

/-! ### 3. Monomial basis, graded dimension formula, and Hilbert-Poincare series of $R_i$ -/

/-- `K`-basis of the weight-`h` graded component `unpolarizedGrading K i h` of $R_i$ indexed by
the Rogers-Ramanujan partition family $\mathcal{T}_i(h)$ for $i \in \{1, 2\}$. -/
noncomputable def unpolarizedGradingBasisRogersRamanujanT (K : Type*) [Field K] {i : ℕ}
    (hi : i = 1 ∨ i = 2) (h : ℕ) :
    Module.Basis {p : h.Partition // p ∈ rogersRamanujanT i h} K (unpolarizedGrading K i h) :=
  (quotientPieceMonomialBasis (unpolWeight i) (isMonomialIdeal_unpolarizedIdeal K i) h).reindex
    (standardWeightIdxUnpolarizedEquivRogersRamanujanT K hi h)

@[simp, grind =]
theorem coe_unpolarizedGradingBasisRogersRamanujanT_apply (K : Type*) [Field K] {i : ℕ}
    (hi : i = 1 ∨ i = 2) (h : ℕ) (p : {p : h.Partition // p ∈ rogersRamanujanT i h}) :
    (unpolarizedGradingBasisRogersRamanujanT K hi h p : UnpolarizedRing K i) =
      Ideal.Quotient.mk (unpolarizedIdeal K i)
        (monomial (((standardWeightIdxUnpolarizedEquivRogersRamanujanT K hi h).symm p).1) 1) := by
  rw [unpolarizedGradingBasisRogersRamanujanT, Module.Basis.reindex_apply,
    coe_quotientPieceMonomialBasis_apply]

/-- Dimension formula $\dim_K (R_i)_h = |\mathcal{T}_i(h)|$ for the weight-`h` homogeneous
component of the unpolarized quotient algebra $R_i$ over any field `K` and $i \in \{1, 2\}$. -/
theorem finrank_unpolarizedGrading_eq_card_rogersRamanujanT (K : Type*) [Field K] {i : ℕ}
    (hi : i = 1 ∨ i = 2) (h : ℕ) :
    Module.finrank K (unpolarizedGrading K i h) = #(rogersRamanujanT i h) := by
  rw [Module.finrank_eq_card_basis (unpolarizedGradingBasisRogersRamanujanT K hi h),
    Fintype.card_coe]

@[simp]
theorem finrank_unpolarizedGrading_one (K : Type*) [Field K] (h : ℕ) :
    Module.finrank K (unpolarizedGrading K 1 h) = #(rogersRamanujanT 1 h) :=
  finrank_unpolarizedGrading_eq_card_rogersRamanujanT K (.inl rfl) h

@[simp]
theorem finrank_unpolarizedGrading_two (K : Type*) [Field K] (h : ℕ) :
    Module.finrank K (unpolarizedGrading K 2 h) = #(rogersRamanujanT 2 h) :=
  finrank_unpolarizedGrading_eq_card_rogersRamanujanT K (.inr rfl) h

/-- Hilbert-Poincare series identity $\mathcal{HP}_{R_i}(X) = \sum_{h \ge 0} |\mathcal{T}_i(h)| X^h$
in `R⟦X⟧` over any field `K` and commutative ring `R` for $i \in \{1, 2\}$. -/
theorem hilbertPoincareSeries_unpolarized_eq_mk_card_rogersRamanujanT (K : Type*) [Field K]
    (R : Type*) [CommRing R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    hilbertPoincareSeries K R (unpolarizedGrading K i) =
      PowerSeries.mk fun h ↦ (#(rogersRamanujanT i h) : R) := by
  ext h
  rw [coeff_hilbertPoincareSeries, PowerSeries.coeff_mk,
    finrank_unpolarizedGrading_eq_card_rogersRamanujanT K hi h]

/-- `HasSum` expansion $\mathcal{HP}_{R_i}(X) = \sum_{h = 0}^\infty |\mathcal{T}_i(h)| X^h$ in
`PowerSeries.WithPiTopology` over any field `K` and topological commutative ring `R` for
$i \in \{1, 2\}$. -/
theorem hasSum_card_rogersRamanujanT_eq_hilbertPoincareSeries_unpolarized (K : Type*) [Field K]
    (R : Type*) [CommRing R] [TopologicalSpace R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    HasSum (fun h : ℕ ↦
        PowerSeries.C (#(rogersRamanujanT i h) : R) * (PowerSeries.X : R⟦X⟧) ^ h)
      (hilbertPoincareSeries K R (unpolarizedGrading K i)) := by
  have hfun : (fun h : ℕ ↦
        PowerSeries.C (#(rogersRamanujanT i h) : R) * (PowerSeries.X : R⟦X⟧) ^ h) =
      fun h : ℕ ↦ PowerSeries.monomial h
        (PowerSeries.coeff h (hilbertPoincareSeries K R (unpolarizedGrading K i))) := by
    ext h
    rw [coeff_hilbertPoincareSeries, finrank_unpolarizedGrading_eq_card_rogersRamanujanT K hi h,
      PowerSeries.monomial_eq_C_mul_X_pow]
  rw [hfun]
  exact PowerSeries.hasSum_of_monomials_self _

/-- `tsum` form $\mathcal{HP}_{R_i}(X) = \sum'_{h : \mathbb{N}} |\mathcal{T}_i(h)| X^h$ in `R⟦X⟧`
over any field `K` and Hausdorff topological commutative ring `R` for $i \in \{1, 2\}$. -/
theorem hilbertPoincareSeries_unpolarized_eq_tsum_card_rogersRamanujanT (K : Type*) [Field K]
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    hilbertPoincareSeries K R (unpolarizedGrading K i) =
      ∑' h : ℕ, PowerSeries.C (#(rogersRamanujanT i h) : R) * (PowerSeries.X : R⟦X⟧) ^ h :=
  (hasSum_card_rogersRamanujanT_eq_hilbertPoincareSeries_unpolarized K R hi).tsum_eq.symm

/-- Identification of the Hilbert-Poincare series $\mathcal{HP}_{R_2}(X)$ with the $q$-series sum
side $\sum_{k \ge 0} X^{k^2} / (1 - X)\cdots(1 - X^k)$ of the first Rogers-Ramanujan series
(proved purely via the staircase decomposition, without the Rogers-Ramanujan identities). -/
theorem hilbertPoincareSeries_unpolarized_two_eq_tsum_rogersRamanujan_rr1 (K : Type*) [Field K]
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    hilbertPoincareSeries K R (unpolarizedGrading K 2) =
      ∑' k : ℕ, (PowerSeries.X : R⟦X⟧) ^ (k ^ 2) *
        PowerSeries.invOfUnit
          (∏ j ∈ Finset.range k, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1))) 1 := by
  rw [hilbertPoincareSeries_unpolarized_eq_mk_card_rogersRamanujanT K R (.inr rfl),
    tsum_rogersRamanujan_rr1_eq_mk_card_rogersRamanujanT]

/-- Identification of the Hilbert-Poincare series $\mathcal{HP}_{R_1}(X)$ with the $q$-series sum
side $\sum_{k \ge 0} X^{k^2 + k} / (1 - X)\cdots(1 - X^k)$ of the second Rogers-Ramanujan series
(proved purely via the staircase decomposition, without the Rogers-Ramanujan identities). -/
theorem hilbertPoincareSeries_unpolarized_one_eq_tsum_rogersRamanujan_rr2 (K : Type*) [Field K]
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    hilbertPoincareSeries K R (unpolarizedGrading K 1) =
      ∑' k : ℕ, (PowerSeries.X : R⟦X⟧) ^ (k ^ 2 + k) *
        PowerSeries.invOfUnit
          (∏ j ∈ Finset.range k, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1))) 1 := by
  rw [hilbertPoincareSeries_unpolarized_eq_mk_card_rogersRamanujanT K R (.inl rfl),
    tsum_rogersRamanujan_rr2_eq_mk_card_rogersRamanujanT]

/-- Unified identification of $\mathcal{HP}_{R_i}(X)$ with the $q$-series sum side
$\sum_{k \ge 0} X^{k^2 + (2 - i) k} / (1 - X)\cdots(1 - X^k)$ for $i \in \{1, 2\}$. -/
theorem hilbertPoincareSeries_unpolarized_eq_tsum_rogersRamanujan (K : Type*) [Field K]
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    hilbertPoincareSeries K R (unpolarizedGrading K i) =
      ∑' k : ℕ, (PowerSeries.X : R⟦X⟧) ^ (k ^ 2 + (2 - i) * k) *
        PowerSeries.invOfUnit
          (∏ j ∈ Finset.range k, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1))) 1 := by
  rcases hi with rfl | rfl
  · simpa using hilbertPoincareSeries_unpolarized_one_eq_tsum_rogersRamanujan_rr2 K R
  · simpa using hilbertPoincareSeries_unpolarized_two_eq_tsum_rogersRamanujan_rr1 K R

/-! ### 4. Concrete intended-domain checks over `ℚ` at weight `h = 6` -/

private lemma eq_ofSums_of_sort_parts_eq_six {p : Nat.Partition 6} (l : List ℕ)
    (hl : (l : Multiset ℕ).sum = 6) (hsort : p.parts.sort (· ≥ ·) = l) :
    p = Nat.Partition.ofSums 6 (l : Multiset ℕ) hl := by
  ext1
  have hp : p.parts = (l : Multiset ℕ) := by rw [← hsort, Multiset.sort_eq]
  rw [hp, Nat.Partition.ofSums_parts, eq_comm, Multiset.filter_eq_self]
  exact fun _ ha ↦ (p.parts_pos (hp ▸ ha)).ne'

private lemma sort_parts_six_exhaustion (μ : Nat.Partition 6) :
    μ.parts.sort (· ≥ ·) = [6] ∨ μ.parts.sort (· ≥ ·) = [5, 1] ∨
      μ.parts.sort (· ≥ ·) = [4, 2] ∨ μ.parts.sort (· ≥ ·) = [4, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [3, 3] ∨ μ.parts.sort (· ≥ ·) = [3, 2, 1] ∨
      μ.parts.sort (· ≥ ·) = [3, 1, 1, 1] ∨ μ.parts.sort (· ≥ ·) = [2, 2, 2] ∨
      μ.parts.sort (· ≥ ·) = [2, 2, 1, 1] ∨ μ.parts.sort (· ≥ ·) = [2, 1, 1, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [1, 1, 1, 1, 1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 6 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq]
    exact μ.parts_sum
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, t⟩⟩⟩⟩⟩⟩⟩ <;> simp_all <;>
    omega

private lemma forall_partition_six_check (p : Nat.Partition 6) {P : Nat.Partition 6 → Prop}
    (h1 : P (Nat.Partition.ofSums 6 ([6] : List ℕ) (by decide)))
    (h2 : P (Nat.Partition.ofSums 6 ([5, 1] : List ℕ) (by decide)))
    (h3 : P (Nat.Partition.ofSums 6 ([4, 2] : List ℕ) (by decide)))
    (h4 : P (Nat.Partition.ofSums 6 ([4, 1, 1] : List ℕ) (by decide)))
    (h5 : P (Nat.Partition.ofSums 6 ([3, 3] : List ℕ) (by decide)))
    (h6 : P (Nat.Partition.ofSums 6 ([3, 2, 1] : List ℕ) (by decide)))
    (h7 : P (Nat.Partition.ofSums 6 ([3, 1, 1, 1] : List ℕ) (by decide)))
    (h8 : P (Nat.Partition.ofSums 6 ([2, 2, 2] : List ℕ) (by decide)))
    (h9 : P (Nat.Partition.ofSums 6 ([2, 2, 1, 1] : List ℕ) (by decide)))
    (h10 : P (Nat.Partition.ofSums 6 ([2, 1, 1, 1, 1] : List ℕ) (by decide)))
    (h11 : P (Nat.Partition.ofSums 6 ([1, 1, 1, 1, 1, 1] : List ℕ) (by decide))) : P p := by
  rcases sort_parts_six_exhaustion p with h | h | h | h | h | h | h | h | h | h | h <;>
    exact eq_ofSums_of_sort_parts_eq_six _ (by decide) h ▸ by assumption

private lemma isRogersRamanujanT_ofSums_list_iff {i n : ℕ} {l : List ℕ}
    {hl : (l : Multiset ℕ).sum = n} (hpos : ∀ x ∈ l, x ≠ 0) :
    IsRogersRamanujanT i (Nat.Partition.ofSums n (l : Multiset ℕ) hl) ↔
      l.Nodup ∧ (∀ a ∈ l, a + 1 ∉ l) ∧ l.count 1 ≤ i - 1 := by
  have hp : (Nat.Partition.ofSums n (l : Multiset ℕ) hl).parts = (l : Multiset ℕ) := by
    rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr (by simpa using hpos)]
  rw [isRogersRamanujanT_iff_nodup, hp]
  simp only [Multiset.coe_nodup, Multiset.mem_coe, Multiset.coe_count]

/-- At weight `6` and `i = 1`, the partition family $\mathcal{T}_1(6)$ consists of `6` and
`4 + 2`. -/
theorem rogersRamanujanT_one_six :
    rogersRamanujanT 1 6 =
      {Nat.Partition.ofSums 6 {6} rfl, Nat.Partition.ofSums 6 {4, 2} rfl} := by
  ext p
  rw [mem_rogersRamanujanT, Finset.mem_insert, Finset.mem_singleton]
  apply forall_partition_six_check p <;>
    (rw [isRogersRamanujanT_ofSums_list_iff (by decide)]; decide)

/-- At weight `6` and `i = 2`, the partition family $\mathcal{T}_2(6)$ consists of `6`, `5 + 1`,
and `4 + 2`. -/
theorem rogersRamanujanT_two_six :
    rogersRamanujanT 2 6 =
      {Nat.Partition.ofSums 6 {6} rfl, Nat.Partition.ofSums 6 {5, 1} rfl,
       Nat.Partition.ofSums 6 {4, 2} rfl} := by
  ext p
  rw [mem_rogersRamanujanT, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  apply forall_partition_six_check p <;>
    (rw [isRogersRamanujanT_ofSums_list_iff (by decide)]; decide)

/-- Concrete dimension check over `ℚ`: $\dim_{\mathbb{Q}} (R_1)_6 = 2$, corresponding to the two
standard monomials $x_6$ and $x_4 x_2$ (partitions `6` and `4 + 2` in $\mathcal{T}_1(6)$). -/
theorem finrank_unpolarizedGrading_one_six :
    Module.finrank ℚ (unpolarizedGrading ℚ 1 6) = 2 := by
  rw [finrank_unpolarizedGrading_one, rogersRamanujanT_one_six]
  decide

/-- Concrete dimension check over `ℚ`: $\dim_{\mathbb{Q}} (R_2)_6 = 3$, corresponding to the three
standard monomials $x_6$, $x_5 x_1$, and $x_4 x_2$ (partitions `6`, `5 + 1`, and `4 + 2` in
$\mathcal{T}_2(6)$). -/
theorem finrank_unpolarizedGrading_two_six :
    Module.finrank ℚ (unpolarizedGrading ℚ 2 6) = 3 := by
  rw [finrank_unpolarizedGrading_two, rogersRamanujanT_two_six]
  decide

end Papers.arxiv_2201_02481

end
