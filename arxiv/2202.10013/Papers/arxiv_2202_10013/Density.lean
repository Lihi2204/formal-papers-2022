module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Witczak, "Some remarks on
anti-topological spaces", arXiv:2202.10013 (v2), https://arxiv.org/abs/2202.10013v2.
Original paper copyright (c) 2022 Tomasz Witczak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2202_10013.Examples
public import Papers.arxiv_2202_10013.InteriorClosure

/-!
# Anti-Density, Anti-Nowhere-Density, and Interior/Closure Benchmarks

This module formalizes Section 6 (*Density and nowhere density*, lines 458–538) together with the
remaining concrete interior, closure, pseudo-anti-open, and anti-genuine benchmarks from Section 3
(Example 3.2(2)–(3) and lines 339, 363–365) of Tomasz Witczak, *Some remarks on anti-topological
spaces* (`arXiv:2202.10013v2`).

We first compute anti-interiors and anti-closures on the five-point partition anti-topology
`Papers.arxiv_2202_10013.finFivePartSets` and on the fixed-cardinality families
`Papers.arxiv_2202_10013.finiteCardSets`, and establish the intersection and union sharpness
examples for `Papers.arxiv_2202_10013.IsAntiGenuine` on `Papers.arxiv_2202_10013.finFivePartSets`.
We then develop the theory of anti-dense sets (`Papers.arxiv_2202_10013.IsAntiDense`) and
anti-nowhere-dense sets (`Papers.arxiv_2202_10013.IsAntiNowhereDense`), their characterizations via
anti-closed supersets, intersections with anti-open sets, and complement anti-interiors, their
stability under supersets and unions, and the finite and positive-integer examples illustrating
intersections of anti-dense sets and sets disjoint from all anti-open sets.

## Main declarations

* `Papers.arxiv_2202_10013.antiInterior_finFivePartSets_zero_one_two`,
  `Papers.arxiv_2202_10013.antiClosure_finFivePartSets_zero_one_two`,
  `Papers.arxiv_2202_10013.isAntiGenuine_finFivePartSets_zero_one_two`,
  `Papers.arxiv_2202_10013.not_isPseudoAntiOpen_finFivePartSets_zero_one_two`: anti-interior,
  anti-closure, anti-genuineness, and failure of pseudo-anti-openness for `{0, 1, 2}` in
  `Papers.arxiv_2202_10013.finFivePartSets`.
* `Papers.arxiv_2202_10013.antiInterior_finiteCardSets_eq_self_of_exists_subset`,
  `Papers.arxiv_2202_10013.antiInterior_finiteCardSets_eq_self_of_ncard_le`,
  `Papers.arxiv_2202_10013.isPseudoAntiOpen_finiteCardSets_of_ncard_le`,
  `Papers.arxiv_2202_10013.antiInterior_finiteCardSets_eq_self_of_infinite`,
  `Papers.arxiv_2202_10013.antiInterior_finiteCardSets_eq_self_of_card_le`,
  `Papers.arxiv_2202_10013.antiInterior_finiteCardSets_two_ten_twelve_twenty`: every subset
  containing at least `k` elements (`0 < k`) has anti-interior equal to itself under
  `Papers.arxiv_2202_10013.finiteCardSets`.
* `Papers.arxiv_2202_10013.not_isAntiGenuine_finFivePartSets_zero_one_two_inter_two_three`,
  `Papers.arxiv_2202_10013.isAntiGenuine_finFivePartSets_zero_one_two_inter_zero_one`,
  `Papers.arxiv_2202_10013.not_isAntiGenuine_finFivePartSets_zero_one_two_union_two_three`,
  `Papers.arxiv_2202_10013.isAntiGenuine_finFivePartSets_zero_one_two_union_zero_one`: positive and
  negative witnesses for binary intersections and unions of anti-genuine sets in
  `Papers.arxiv_2202_10013.finFivePartSets`.
* `Papers.arxiv_2202_10013.IsAntiDense`,
  `Papers.arxiv_2202_10013.isAntiDense_iff_antiClosedSupersets_eq_empty`,
  `Papers.arxiv_2202_10013.isAntiDense_iff_forall_inter_nonempty`,
  `Papers.arxiv_2202_10013.isAntiDense_of_forall_inter_nonempty`,
  `Papers.arxiv_2202_10013.isAntiDense_iff_antiInterior_compl_eq_empty`: anti-density
  (`antiClosure 𝒯 A = Set.univ`) and its equivalent characterizations.
* `Papers.arxiv_2202_10013.IsAntiDense.mono`, `Papers.arxiv_2202_10013.IsAntiDense.union_left`,
  `Papers.arxiv_2202_10013.IsAntiDense.union_right`,
  `Papers.arxiv_2202_10013.exists_isAntiDense_inter_isAntiDense`,
  `Papers.arxiv_2202_10013.exists_isAntiDense_inter_not_isAntiDense`: upward stability of
  anti-density under supersets and unions, together with positive and negative witnesses for binary
  intersections.
* `Papers.arxiv_2202_10013.IsAntiNowhereDense`,
  `Papers.arxiv_2202_10013.isAntiNowhereDense_iff_isAntiDense_compl_antiClosure`,
  `Papers.arxiv_2202_10013.isAntiNowhereDense_of_forall_inter_eq_empty`: anti-nowhere-density
  (`antiInterior 𝒯 (antiClosure 𝒯 A) = ∅`) and sufficient disjointness criteria.
* `Papers.arxiv_2202_10013.isAntiNowhereDense_finFourChainSets_zero_three`,
  `Papers.arxiv_2202_10013.not_exists_antiOpen_subset_disjoint_finFourChainSets_zero_three`: an
  anti-nowhere-dense set `{0, 3}` in `Papers.arxiv_2202_10013.finFourChainSets` for which `{0, 1}`
  contains no disjoint anti-open subset.
* `Papers.arxiv_2202_10013.finSixIsolatedSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyFinSixIsolatedSets`,
  `Papers.arxiv_2202_10013.pnatOddPairSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyPNatOddPairSets`,
  `Papers.arxiv_2202_10013.not_exists_nonempty_disjoint_all_pnatConsecutiveSets`: examples of
  anti-topologies admitting or excluding nonempty sets disjoint from every anti-open set.

## Source correspondence

* Section 3, Example 3.2(2) (`main.tex`, line 264) and line 339:
  `Papers.arxiv_2202_10013.antiInterior_finFivePartSets_zero_one_two`,
  `Papers.arxiv_2202_10013.antiClosure_finFivePartSets_zero_one_two`,
  `Papers.arxiv_2202_10013.isAntiGenuine_finFivePartSets_zero_one_two`, and
  `Papers.arxiv_2202_10013.not_isPseudoAntiOpen_finFivePartSets_zero_one_two`.
* Section 3, Example 3.2(3) (`main.tex`, line 266):
  `Papers.arxiv_2202_10013.antiInterior_finiteCardSets_eq_self_of_exists_subset`,
  `Papers.arxiv_2202_10013.antiInterior_finiteCardSets_eq_self_of_ncard_le`,
  `Papers.arxiv_2202_10013.isPseudoAntiOpen_finiteCardSets_of_ncard_le`,
  `Papers.arxiv_2202_10013.antiInterior_finiteCardSets_eq_self_of_infinite`,
  `Papers.arxiv_2202_10013.antiInterior_finiteCardSets_eq_self_of_card_le`, and
  `Papers.arxiv_2202_10013.antiInterior_finiteCardSets_two_ten_twelve_twenty`.
* Section 3 (lines 363–365): `Papers.arxiv_2202_10013.isAntiGenuine_finFivePartSets_two_three`,
  `Papers.arxiv_2202_10013.isAntiGenuine_finFivePartSets_zero_one`,
  `Papers.arxiv_2202_10013.antiInterior_finFivePartSets_zero_one_two_inter_two_three`,
  `Papers.arxiv_2202_10013.not_isAntiGenuine_finFivePartSets_zero_one_two_inter_two_three`,
  `Papers.arxiv_2202_10013.antiInterior_finFivePartSets_zero_one_two_inter_zero_one`,
  `Papers.arxiv_2202_10013.isAntiGenuine_finFivePartSets_zero_one_two_inter_zero_one`,
  `Papers.arxiv_2202_10013.antiInterior_finFivePartSets_zero_one_two_union_two_three`,
  `Papers.arxiv_2202_10013.not_isAntiGenuine_finFivePartSets_zero_one_two_union_two_three`,
  `Papers.arxiv_2202_10013.antiInterior_finFivePartSets_zero_one_two_union_zero_one`, and
  `Papers.arxiv_2202_10013.isAntiGenuine_finFivePartSets_zero_one_two_union_zero_one`.
* Section 6.1, Definition 6.1 (lines 466–468): `Papers.arxiv_2202_10013.IsAntiDense`.
* Section 6.1, Lemma 6.2 (lines 470–476):
  `Papers.arxiv_2202_10013.isAntiDense_iff_antiClosedSupersets_eq_empty`.
* Section 6.1, Theorem 6.3 (lines 480–490):
  `Papers.arxiv_2202_10013.isAntiDense_iff_forall_inter_nonempty`.
* Section 6.1, Remark 6.4 (lines 492–496):
  `Papers.arxiv_2202_10013.isAntiDense_of_forall_inter_nonempty`.
* Section 6.1, Lemma 6.5 (lines 498–508):
  `Papers.arxiv_2202_10013.isAntiDense_iff_antiInterior_compl_eq_empty`.
* Section 6.1, Lemma 6.6 (lines 510–516): `Papers.arxiv_2202_10013.IsAntiDense.mono`,
  `Papers.arxiv_2202_10013.IsAntiDense.union_left`, and
  `Papers.arxiv_2202_10013.IsAntiDense.union_right` (the source proof uses only
  `IsAntiDense 𝒯 A`, so upward monotonicity and both single-sided union strengthenings are
  formalized).
* Section 6.1 (line 518): `Papers.arxiv_2202_10013.isAntiDense_finFourChainSets_zero_one_two`,
  `Papers.arxiv_2202_10013.isAntiDense_finFourChainSets_one_two_three`,
  `Papers.arxiv_2202_10013.isAntiDense_finFourChainSets_one_two`,
  `Papers.arxiv_2202_10013.isAntiDense_finFourChainSets_zero_one_two_inter_one_two_three`,
  `Papers.arxiv_2202_10013.exists_isAntiDense_inter_isAntiDense`,
  `Papers.arxiv_2202_10013.isAntiDense_finFivePartSets_zero_two_four`,
  `Papers.arxiv_2202_10013.isAntiDense_finFivePartSets_one_three_four`,
  `Papers.arxiv_2202_10013.not_isAntiDense_finFivePartSets_four`,
  `Papers.arxiv_2202_10013.not_isAntiDense_finFivePartSets_zero_two_four_inter_one_three_four`, and
  `Papers.arxiv_2202_10013.exists_isAntiDense_inter_not_isAntiDense`.
* Section 6.2, Definition 6.7 (lines 523–525): `Papers.arxiv_2202_10013.IsAntiNowhereDense`.
* Section 6.2, Example 6.8 and line 531 (lines 527–531):
  `Papers.arxiv_2202_10013.antiClosure_finFourChainSets_zero_three`,
  `Papers.arxiv_2202_10013.antiInterior_finFourChainSets_zero_three`,
  `Papers.arxiv_2202_10013.isAntiNowhereDense_finFourChainSets_zero_three`,
  `Papers.arxiv_2202_10013.not_exists_antiOpen_subset_disjoint_finFourChainSets_zero_three`, and
  `Papers.arxiv_2202_10013.exists_mem_subset_inter_eq_empty_iff`.
* Section 6.2 (lines 533–535): `Papers.arxiv_2202_10013.finSixIsolatedSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyFinSixIsolatedSets`,
  `Papers.arxiv_2202_10013.singleton_five_inter_eq_empty_of_mem_finSixIsolatedSets`,
  `Papers.arxiv_2202_10013.isAntiNowhereDense_finSixIsolatedSets_five`,
  `Papers.arxiv_2202_10013.pnatOddPairSets`,
  `Papers.arxiv_2202_10013.instIsAntiTopologyPNatOddPairSets`,
  `Papers.arxiv_2202_10013.evenPNats_inter_eq_empty_of_mem_pnatOddPairSets`,
  `Papers.arxiv_2202_10013.isAntiNowhereDense_pnatOddPairSets_even`,
  `Papers.arxiv_2202_10013.not_exists_nonempty_disjoint_all_pnatConsecutiveSets`, and
  `Papers.arxiv_2202_10013.exists_nonempty_forall_inter_nonempty_pnatConsecutiveSets`.
-/

public section

namespace Papers.arxiv_2202_10013

open Cardinal

universe u

/-! ### Five-element partition and fixed-cardinality interior/closure benchmarks -/

/-- Membership characterization for `antiCloseds finFivePartSets`. -/
theorem mem_antiCloseds_finFivePartSets_iff {F : Set (Fin 5)} :
    F ∈ antiCloseds finFivePartSets ↔ F = {2, 3, 4} ∨ F = {0, 1, 4} ∨ F = {0, 1, 2, 3} := by
  rw [antiCloseds_finFivePartSets]
  simp

/-- In `finFivePartSets`, the anti-interior of `{0, 1, 2}` equals `{0, 1}`. -/
theorem antiInterior_finFivePartSets_zero_one_two :
    antiInterior finFivePartSets ({0, 1, 2} : Set (Fin 5)) = {0, 1} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rw [mem_antiInterior_iff] at hx
    rcases hx with ⟨U, hU, hxU, hUA⟩
    rw [mem_finFivePartSets_iff] at hU
    rcases hU with rfl | rfl | rfl
    · exact hxU
    · exfalso
      have h3 := hUA (by simp : (3 : Fin 5) ∈ ({2, 3} : Set (Fin 5)))
      simp at h3
    · exfalso
      have h4 := hUA (by simp : (4 : Fin 5) ∈ ({4} : Set (Fin 5)))
      simp at h4
  · refine subset_antiInterior_of_mem (by simp) ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto

/-- In `finFivePartSets`, the anti-closure of `{0, 1, 2}` equals `{0, 1, 2, 3}`. -/
theorem antiClosure_finFivePartSets_zero_one_two :
    antiClosure finFivePartSets ({0, 1, 2} : Set (Fin 5)) = {0, 1, 2, 3} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine antiClosure_subset_of_mem_antiCloseds ?_ ?_
    · rw [mem_antiCloseds_finFivePartSets_iff]
      right; right; rfl
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
  · intro x hx
    rw [mem_antiClosure_sInter_iff]
    intro F hF hAF
    rw [mem_antiCloseds_finFivePartSets_iff] at hF
    rcases hF with rfl | rfl | rfl
    · exfalso
      have h0 := hAF (by simp : (0 : Fin 5) ∈ ({0, 1, 2} : Set (Fin 5)))
      simp at h0
    · exfalso
      have h2 := hAF (by simp : (2 : Fin 5) ∈ ({0, 1, 2} : Set (Fin 5)))
      simp at h2
    · exact hx

/-- In `finFivePartSets`, `{0, 1, 2}` is anti-genuine (`antiInterior` equals `{0, 1}`). -/
theorem isAntiGenuine_finFivePartSets_zero_one_two :
    IsAntiGenuine finFivePartSets ({0, 1, 2} : Set (Fin 5)) := by
  rw [isAntiGenuine_iff, antiInterior_finFivePartSets_zero_one_two]
  simp

/-- In `finFivePartSets`, `{0, 1, 2}` is not pseudo-anti-open (`{0, 1} ≠ {0, 1, 2}`). -/
theorem not_isPseudoAntiOpen_finFivePartSets_zero_one_two :
    ¬ IsPseudoAntiOpen finFivePartSets ({0, 1, 2} : Set (Fin 5)) := by
  rw [isPseudoAntiOpen_iff, antiInterior_finFivePartSets_zero_one_two]
  intro h
  have h2 := Set.ext_iff.mp h 2
  simp at h2

/-- If `0 < k` and `A` contains a subset `S ∈ finiteCardSets X k` (a finite subset of cardinality
`k`), then `antiInterior (finiteCardSets X k) A = A`. -/
theorem antiInterior_finiteCardSets_eq_self_of_exists_subset {X : Type u} {k : ℕ} (hk : 0 < k)
    {A S : Set X} (hSA : S ⊆ A) (hS : S ∈ finiteCardSets X k) :
    antiInterior (finiteCardSets X k) A = A := by
  refine Set.Subset.antisymm (antiInterior_subset _ _) ?_
  intro x hxA
  rw [mem_antiInterior_iff]
  by_cases hxS : x ∈ S
  · exact ⟨S, hS, hxS, hSA⟩
  · rcases mem_finiteCardSets_iff.mp hS with ⟨hSfin, hScard⟩
    have hSne : S.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      simp only [Set.ncard_empty] at hScard
      omega
    rcases hSne with ⟨y, hyS⟩
    let U : Set X := insert x (S \ {y})
    have hUfin : U.Finite := hSfin.sdiff.insert x
    have hx_not_diff : x ∉ S \ {y} := fun h ↦ hxS h.1
    have hdiff_card : (S \ {y}).ncard = k - 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem hyS, hScard]
    have hUcard : U.ncard = k := by
      rw [Set.ncard_insert_of_notMem hx_not_diff hSfin.sdiff, hdiff_card]
      omega
    exact ⟨U, mem_finiteCardSets_iff.mpr ⟨hUfin, hUcard⟩, Set.mem_insert x _,
      Set.insert_subset hxA (Set.sdiff_subset.trans hSA)⟩

/-- For `0 < k`, any finite subset `A : Set X` with `k ≤ A.ncard` satisfies
`antiInterior (finiteCardSets X k) A = A`. -/
theorem antiInterior_finiteCardSets_eq_self_of_ncard_le {X : Type u} {k : ℕ} (hk : 0 < k)
    {A : Set X} (hfin : A.Finite) (hcard : k ≤ A.ncard) :
    antiInterior (finiteCardSets X k) A = A := by
  classical
  have hcard' : k ≤ hfin.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card A hfin]
  rcases Finset.exists_subset_card_eq hcard' with ⟨G, hGF, hGcard⟩
  have hGA : (G : Set X) ⊆ A := by
    intro x hxG
    exact (hfin.mem_toFinset).mp (hGF hxG)
  have hGmem : (G : Set X) ∈ finiteCardSets X k :=
    mem_finiteCardSets_iff.mpr ⟨G.finite_toSet, by rw [Set.ncard_coe_finset, hGcard]⟩
  exact antiInterior_finiteCardSets_eq_self_of_exists_subset hk hGA hGmem

/-- For `0 < k`, any finite subset `A : Set X` with `k ≤ A.ncard` is pseudo-anti-open with respect
to `finiteCardSets X k`. -/
theorem isPseudoAntiOpen_finiteCardSets_of_ncard_le {X : Type u} {k : ℕ} (hk : 0 < k)
    {A : Set X} (hfin : A.Finite) (hcard : k ≤ A.ncard) :
    IsPseudoAntiOpen (finiteCardSets X k) A :=
  isPseudoAntiOpen_iff.mpr (antiInterior_finiteCardSets_eq_self_of_ncard_le hk hfin hcard)

/-- For `0 < k`, any infinite subset `A : Set X` satisfies
`antiInterior (finiteCardSets X k) A = A`. -/
theorem antiInterior_finiteCardSets_eq_self_of_infinite {X : Type u} {k : ℕ} (hk : 0 < k)
    {A : Set X} (hinf : A.Infinite) :
    antiInterior (finiteCardSets X k) A = A := by
  rcases hinf.exists_subset_card_eq k with ⟨G, hGA, hGcard⟩
  have hGmem : (G : Set X) ∈ finiteCardSets X k :=
    mem_finiteCardSets_iff.mpr ⟨G.finite_toSet, by rw [Set.ncard_coe_finset, hGcard]⟩
  exact antiInterior_finiteCardSets_eq_self_of_exists_subset hk hGA hGmem

/-- For `0 < k`, any subset `A : Set X` with `(k : Cardinal.{u}) ≤ #A` (finite or infinite)
satisfies `antiInterior (finiteCardSets X k) A = A`. -/
theorem antiInterior_finiteCardSets_eq_self_of_card_le {X : Type u} {k : ℕ} (hk : 0 < k)
    {A : Set X} (hcard : (k : Cardinal.{u}) ≤ #A) :
    antiInterior (finiteCardSets X k) A = A := by
  by_cases hfin : A.Finite
  · apply antiInterior_finiteCardSets_eq_self_of_ncard_le hk hfin
    exact Nat.cast_le.mp ((Set.cast_ncard hfin).symm ▸ hcard)
  · exact antiInterior_finiteCardSets_eq_self_of_infinite hk hfin

/-- Concrete benchmark for `finiteCardSets ℕ 2` on `{10, 12, 20}`: the anti-interior equals
`{10, 12} ∪ {10, 20} ∪ {12, 20} = {10, 12, 20}`. -/
theorem antiInterior_finiteCardSets_two_ten_twelve_twenty :
    antiInterior (finiteCardSets ℕ 2) ({10, 12, 20} : Set ℕ) =
        ({10, 12} ∪ {10, 20} ∪ {12, 20} : Set ℕ) ∧
      antiInterior (finiteCardSets ℕ 2) ({10, 12, 20} : Set ℕ) = {10, 12, 20} := by
  have hfin : ({10, 12, 20} : Set ℕ).Finite := by simp
  have hcard : 2 ≤ ({10, 12, 20} : Set ℕ).ncard := by
    rw [Set.ncard_insert_of_notMem (by simp) (by simp),
      Set.ncard_insert_of_notMem (by simp) (by simp), Set.ncard_singleton]
    omega
  have hint : antiInterior (finiteCardSets ℕ 2) ({10, 12, 20} : Set ℕ) = {10, 12, 20} :=
    antiInterior_finiteCardSets_eq_self_of_ncard_le (by omega) hfin hcard
  refine ⟨?_, hint⟩
  rw [hint]
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-! ### Sharpness of anti-genuine intersections and unions on `finFivePartSets` -/

/-- In `finFivePartSets`, `{2, 3}` is anti-genuine. -/
theorem isAntiGenuine_finFivePartSets_two_three :
    IsAntiGenuine finFivePartSets ({2, 3} : Set (Fin 5)) :=
  isAntiGenuine_of_mem (by simp)

/-- In `finFivePartSets`, `{0, 1}` is anti-genuine. -/
theorem isAntiGenuine_finFivePartSets_zero_one :
    IsAntiGenuine finFivePartSets ({0, 1} : Set (Fin 5)) :=
  isAntiGenuine_of_mem (by simp)

/-- In `finFivePartSets`, the anti-interior of `{0, 1, 2} ∩ {2, 3}` is `∅`. -/
theorem antiInterior_finFivePartSets_zero_one_two_inter_two_three :
    antiInterior finFivePartSets (({0, 1, 2} : Set (Fin 5)) ∩ {2, 3}) = ∅ := by
  ext x
  simp only [mem_antiInterior_iff, mem_finFivePartSets_iff, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  rintro U (rfl | rfl | rfl) _ hsub
  · have h0 := (hsub (by simp : (0 : Fin 5) ∈ ({0, 1} : Set (Fin 5)))).2
    simp at h0
  · have h3 := (hsub (by simp : (3 : Fin 5) ∈ ({2, 3} : Set (Fin 5)))).1
    simp at h3
  · have h4 := (hsub (by simp : (4 : Fin 5) ∈ ({4} : Set (Fin 5)))).1
    simp at h4

/-- In `finFivePartSets`, `{0, 1, 2}` and `{2, 3}` are anti-genuine, yet `{0, 1, 2} ∩ {2, 3}` is
not anti-genuine. -/
theorem not_isAntiGenuine_finFivePartSets_zero_one_two_inter_two_three :
    ¬ IsAntiGenuine finFivePartSets (({0, 1, 2} : Set (Fin 5)) ∩ {2, 3}) := by
  rw [isAntiGenuine_iff, antiInterior_finFivePartSets_zero_one_two_inter_two_three]
  exact IsAntiTopology.empty_notMem

/-- In `finFivePartSets`, the anti-interior of `{0, 1, 2} ∩ {0, 1}` equals `{0, 1}`. -/
theorem antiInterior_finFivePartSets_zero_one_two_inter_zero_one :
    antiInterior finFivePartSets (({0, 1, 2} : Set (Fin 5)) ∩ {0, 1}) = {0, 1} := by
  have hinter : (({0, 1, 2} : Set (Fin 5)) ∩ {0, 1}) = {0, 1} := by
    ext x; fin_cases x <;> simp
  rw [hinter]
  exact antiInterior_eq_self_of_mem (by simp)

/-- In `finFivePartSets`, `{0, 1, 2}` and `{0, 1}` are anti-genuine and their intersection
`{0, 1, 2} ∩ {0, 1}` is also anti-genuine, showing that the distinct-interior hypothesis in the
intersection obstruction for anti-genuine sets cannot be dropped. -/
theorem isAntiGenuine_finFivePartSets_zero_one_two_inter_zero_one :
    IsAntiGenuine finFivePartSets (({0, 1, 2} : Set (Fin 5)) ∩ {0, 1}) := by
  rw [isAntiGenuine_iff, antiInterior_finFivePartSets_zero_one_two_inter_zero_one]
  simp

/-- In `finFivePartSets`, the anti-interior of `{0, 1, 2} ∪ {2, 3}` equals `{0, 1, 2, 3}`. -/
theorem antiInterior_finFivePartSets_zero_one_two_union_two_three :
    antiInterior finFivePartSets (({0, 1, 2} : Set (Fin 5)) ∪ {2, 3}) = {0, 1, 2, 3} := by
  have hunion : (({0, 1, 2} : Set (Fin 5)) ∪ {2, 3}) = {0, 1, 2, 3} := by
    ext x; fin_cases x <;> simp
  rw [hunion]
  refine Set.Subset.antisymm (antiInterior_subset _ _) ?_
  have h01 : ({0, 1} : Set (Fin 5)) ⊆
      antiInterior finFivePartSets ({0, 1, 2, 3} : Set (Fin 5)) := by
    refine subset_antiInterior_of_mem (by simp) ?_
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  have h23 : ({2, 3} : Set (Fin 5)) ⊆
      antiInterior finFivePartSets ({0, 1, 2, 3} : Set (Fin 5)) := by
    refine subset_antiInterior_of_mem (by simp) ?_
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact h01 (by simp)
  · exact h01 (by simp)
  · exact h23 (by simp)
  · exact h23 (by simp)

/-- In `finFivePartSets`, `{0, 1, 2}` and `{2, 3}` are anti-genuine, yet their union
`{0, 1, 2} ∪ {2, 3}` is not anti-genuine. -/
theorem not_isAntiGenuine_finFivePartSets_zero_one_two_union_two_three :
    ¬ IsAntiGenuine finFivePartSets (({0, 1, 2} : Set (Fin 5)) ∪ {2, 3}) := by
  refine not_isAntiGenuine_of_nontrivial_subopens (U := {0, 1}) (V := {2, 3})
    (by simp) (by simp) ?_ ?_ Set.subset_union_right
  · intro h
    have h0 := Set.ext_iff.mp h 0
    simp at h0
  · intro x hx
    left
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto

/-- In `finFivePartSets`, the anti-interior of `{0, 1, 2} ∪ {0, 1}` equals `{0, 1}`. -/
theorem antiInterior_finFivePartSets_zero_one_two_union_zero_one :
    antiInterior finFivePartSets (({0, 1, 2} : Set (Fin 5)) ∪ {0, 1}) = {0, 1} := by
  have hunion : (({0, 1, 2} : Set (Fin 5)) ∪ {0, 1}) = {0, 1, 2} := by
    ext x; fin_cases x <;> simp
  rw [hunion]
  exact antiInterior_finFivePartSets_zero_one_two

/-- In `finFivePartSets`, `{0, 1, 2}` and `{0, 1}` are anti-genuine and their union
`{0, 1, 2} ∪ {0, 1}` is also anti-genuine. -/
theorem isAntiGenuine_finFivePartSets_zero_one_two_union_zero_one :
    IsAntiGenuine finFivePartSets (({0, 1, 2} : Set (Fin 5)) ∪ {0, 1}) := by
  rw [isAntiGenuine_iff, antiInterior_finFivePartSets_zero_one_two_union_zero_one]
  simp

/-! ### Anti-density -/

section AntiDensity

variable {X : Type u}

/-- A subset `A` of `X` is anti-dense with respect to `𝒯` if `antiClosure 𝒯 A = Set.univ`. -/
@[expose, nolint defsWithUnderscore]
def IsAntiDense (𝒯 : Set (Set X)) (A : Set X) : Prop :=
  antiClosure 𝒯 A = Set.univ

/-- Unfolding equation for `IsAntiDense`. -/
theorem isAntiDense_def (𝒯 : Set (Set X)) (A : Set X) :
    IsAntiDense 𝒯 A = (antiClosure 𝒯 A = Set.univ) :=
  rfl

@[simp, grind =]
theorem isAntiDense_iff {𝒯 : Set (Set X)} {A : Set X} :
    IsAntiDense 𝒯 A ↔ antiClosure 𝒯 A = Set.univ :=
  Iff.rfl

/-- The whole universe `Set.univ` is anti-dense with respect to every set family `𝒯`. -/
theorem isAntiDense_univ (𝒯 : Set (Set X)) : IsAntiDense 𝒯 Set.univ := by
  simp

/-- In an anti-topological space, `A` is anti-dense if and only if no anti-closed set contains
`A`. -/
theorem isAntiDense_iff_antiClosedSupersets_eq_empty {𝒯 : Set (Set X)} [IsAntiTopology 𝒯]
    {A : Set X} :
    IsAntiDense 𝒯 A ↔ {B : Set X | B ∈ antiCloseds 𝒯 ∧ A ⊆ B} = ∅ := by
  rw [isAntiDense_iff]
  constructor
  · intro hCl
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hB hAB
    have hBuniv : B = Set.univ :=
      Set.eq_univ_of_univ_subset (hCl ▸ antiClosure_subset_of_mem_antiCloseds hB hAB)
    exact univ_notMem_antiCloseds (hBuniv ▸ hB)
  · intro hempty
    rw [Set.eq_univ_iff_forall]
    intro x
    rw [mem_antiClosure_sInter_iff]
    intro F hF hAF
    have hmem : F ∈ ({B : Set X | B ∈ antiCloseds 𝒯 ∧ A ⊆ B}) := ⟨hF, hAF⟩
    rw [hempty] at hmem
    exact False.elim hmem

/-- For any set family `𝒯`, if `A` has nonempty intersection with every `B ∈ 𝒯`, then `A` is
anti-dense with respect to `𝒯`. -/
theorem isAntiDense_of_forall_inter_nonempty {𝒯 : Set (Set X)} {A : Set X}
    (h : ∀ B ∈ 𝒯, (A ∩ B).Nonempty) : IsAntiDense 𝒯 A := by
  rw [isAntiDense_iff, Set.eq_univ_iff_forall]
  intro x
  rw [mem_antiClosure_iff]
  intro U hU _
  rw [Set.inter_comm]
  exact h U hU

/-- In an anti-topological space, `A` is anti-dense if and only if `A ∩ B` is nonempty for every
anti-open set `B ∈ 𝒯`. -/
theorem isAntiDense_iff_forall_inter_nonempty {𝒯 : Set (Set X)} [IsAntiTopology 𝒯]
    {A : Set X} :
    IsAntiDense 𝒯 A ↔ ∀ B ∈ 𝒯, (A ∩ B).Nonempty := by
  refine ⟨?_, isAntiDense_of_forall_inter_nonempty⟩
  intro hA B hB
  rcases nonempty_of_mem_antiTopology hB with ⟨x, hxB⟩
  have hxCl : x ∈ antiClosure 𝒯 A := by
    rw [isAntiDense_iff.mp hA]
    trivial
  rw [Set.inter_comm]
  exact mem_antiClosure_iff.mp hxCl B hB hxB

/-- For any set family `𝒯`, `A` is anti-dense if and only if the anti-interior of `Aᶜ` is `∅`. -/
theorem isAntiDense_iff_antiInterior_compl_eq_empty {𝒯 : Set (Set X)} {A : Set X} :
    IsAntiDense 𝒯 A ↔ antiInterior 𝒯 Aᶜ = ∅ := by
  rw [isAntiDense_iff, antiInterior_compl, Set.compl_empty_iff]

/-- Upward monotonicity of anti-density: any superset of an anti-dense set is anti-dense. -/
theorem IsAntiDense.mono {𝒯 : Set (Set X)} {A B : Set X}
    (hA : IsAntiDense 𝒯 A) (hAB : A ⊆ B) : IsAntiDense 𝒯 B := by
  rw [isAntiDense_iff] at hA ⊢
  exact Set.eq_univ_of_univ_subset (hA ▸ antiClosure_mono hAB)

/-- If `A` is anti-dense with respect to `𝒯`, then `A ∪ B` is anti-dense for every `B : Set X`. -/
theorem IsAntiDense.union_left {𝒯 : Set (Set X)} {A : Set X} (B : Set X)
    (hA : IsAntiDense 𝒯 A) : IsAntiDense 𝒯 (A ∪ B) :=
  hA.mono Set.subset_union_left

/-- If `B` is anti-dense with respect to `𝒯`, then `A ∪ B` is anti-dense for every `A : Set X`. -/
theorem IsAntiDense.union_right {𝒯 : Set (Set X)} (A : Set X) {B : Set X}
    (hB : IsAntiDense 𝒯 B) : IsAntiDense 𝒯 (A ∪ B) :=
  hB.mono Set.subset_union_right

end AntiDensity

/-! ### Positive and negative witnesses for intersections of anti-dense sets -/

/-- In `finFourChainSets`, `{0, 1, 2}` is anti-dense. -/
theorem isAntiDense_finFourChainSets_zero_one_two :
    IsAntiDense finFourChainSets ({0, 1, 2} : Set (Fin 4)) :=
  isAntiDense_iff.mpr antiClosure_finFourChainSets_zero_one_two

/-- In `finFourChainSets`, `{1, 2, 3}` is anti-dense. -/
theorem isAntiDense_finFourChainSets_one_two_three :
    IsAntiDense finFourChainSets ({1, 2, 3} : Set (Fin 4)) := by
  rw [isAntiDense_iff_forall_inter_nonempty]
  rintro B hB
  rw [mem_finFourChainSets_iff] at hB
  rcases hB with rfl | rfl | rfl
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨2, by simp, by simp⟩

/-- In `finFourChainSets`, `{1, 2}` is anti-dense. -/
theorem isAntiDense_finFourChainSets_one_two :
    IsAntiDense finFourChainSets ({1, 2} : Set (Fin 4)) := by
  rw [isAntiDense_iff_forall_inter_nonempty]
  rintro B hB
  rw [mem_finFourChainSets_iff] at hB
  rcases hB with rfl | rfl | rfl
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨2, by simp, by simp⟩

/-- In `finFourChainSets`, `{0, 1, 2} ∩ {1, 2, 3}` (`= {1, 2}`) is anti-dense. -/
theorem isAntiDense_finFourChainSets_zero_one_two_inter_one_two_three :
    IsAntiDense finFourChainSets (({0, 1, 2} : Set (Fin 4)) ∩ {1, 2, 3}) := by
  have hinter : (({0, 1, 2} : Set (Fin 4)) ∩ {1, 2, 3}) = {1, 2} := by
    ext x; fin_cases x <;> simp
  rw [hinter]
  exact isAntiDense_finFourChainSets_one_two

/-- Positive witness on `finFourChainSets`: there exist two distinct proper anti-dense subsets
whose intersection is also anti-dense. -/
theorem exists_isAntiDense_inter_isAntiDense :
    ∃ A B : Set (Fin 4),
      A ≠ B ∧ IsAntiDense finFourChainSets A ∧ IsAntiDense finFourChainSets B ∧
        IsAntiDense finFourChainSets (A ∩ B) := by
  refine ⟨{0, 1, 2}, {1, 2, 3}, ?_, isAntiDense_finFourChainSets_zero_one_two,
    isAntiDense_finFourChainSets_one_two_three,
    isAntiDense_finFourChainSets_zero_one_two_inter_one_two_three⟩
  intro h
  have h0 := Set.ext_iff.mp h 0
  simp at h0

/-- In `finFivePartSets`, `{0, 2, 4}` is anti-dense. -/
theorem isAntiDense_finFivePartSets_zero_two_four :
    IsAntiDense finFivePartSets ({0, 2, 4} : Set (Fin 5)) := by
  rw [isAntiDense_iff_forall_inter_nonempty]
  rintro B hB
  rw [mem_finFivePartSets_iff] at hB
  rcases hB with rfl | rfl | rfl
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨2, by simp, by simp⟩
  · exact ⟨4, by simp, by simp⟩

/-- In `finFivePartSets`, `{1, 3, 4}` is anti-dense. -/
theorem isAntiDense_finFivePartSets_one_three_four :
    IsAntiDense finFivePartSets ({1, 3, 4} : Set (Fin 5)) := by
  rw [isAntiDense_iff_forall_inter_nonempty]
  rintro B hB
  rw [mem_finFivePartSets_iff] at hB
  rcases hB with rfl | rfl | rfl
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨3, by simp, by simp⟩
  · exact ⟨4, by simp, by simp⟩

/-- In `finFivePartSets`, `{4}` is not anti-dense because `{4} ∩ {2, 3} = ∅`. -/
theorem not_isAntiDense_finFivePartSets_four :
    ¬ IsAntiDense finFivePartSets ({4} : Set (Fin 5)) := by
  rw [isAntiDense_iff_forall_inter_nonempty]
  intro h
  rcases h {2, 3} (by simp) with ⟨x, hx4, hx23⟩
  rw [Set.mem_singleton_iff] at hx4
  subst hx4
  simp at hx23

/-- In `finFivePartSets`, `{0, 2, 4}` and `{1, 3, 4}` are anti-dense, yet their intersection
`{0, 2, 4} ∩ {1, 3, 4}` (`= {4}`) is not anti-dense. -/
theorem not_isAntiDense_finFivePartSets_zero_two_four_inter_one_three_four :
    ¬ IsAntiDense finFivePartSets (({0, 2, 4} : Set (Fin 5)) ∩ {1, 3, 4}) := by
  have hinter : (({0, 2, 4} : Set (Fin 5)) ∩ {1, 3, 4}) = {4} := by
    ext x; fin_cases x <;> simp
  rw [hinter]
  exact not_isAntiDense_finFivePartSets_four

/-- Negative witness on `finFivePartSets`: the intersection of two anti-dense subsets need not be
anti-dense. -/
theorem exists_isAntiDense_inter_not_isAntiDense :
    ∃ A B : Set (Fin 5),
      IsAntiDense finFivePartSets A ∧ IsAntiDense finFivePartSets B ∧
        ¬ IsAntiDense finFivePartSets (A ∩ B) :=
  ⟨{0, 2, 4}, {1, 3, 4}, isAntiDense_finFivePartSets_zero_two_four,
    isAntiDense_finFivePartSets_one_three_four,
    not_isAntiDense_finFivePartSets_zero_two_four_inter_one_three_four⟩

/-! ### Anti-nowhere-density -/

section AntiNowhereDensity

variable {X : Type u}

/-- A subset `A` of `X` is anti-nowhere-dense with respect to `𝒯` if
`antiInterior 𝒯 (antiClosure 𝒯 A) = ∅`. -/
@[expose, nolint defsWithUnderscore]
def IsAntiNowhereDense (𝒯 : Set (Set X)) (A : Set X) : Prop :=
  antiInterior 𝒯 (antiClosure 𝒯 A) = ∅

/-- Unfolding equation for `IsAntiNowhereDense`. -/
theorem isAntiNowhereDense_def (𝒯 : Set (Set X)) (A : Set X) :
    IsAntiNowhereDense 𝒯 A = (antiInterior 𝒯 (antiClosure 𝒯 A) = ∅) :=
  rfl

@[simp, grind =]
theorem isAntiNowhereDense_iff {𝒯 : Set (Set X)} {A : Set X} :
    IsAntiNowhereDense 𝒯 A ↔ antiInterior 𝒯 (antiClosure 𝒯 A) = ∅ :=
  Iff.rfl

/-- A set `A` is anti-nowhere-dense with respect to `𝒯` if and only if `(antiClosure 𝒯 A)ᶜ` is
anti-dense with respect to `𝒯`. -/
theorem isAntiNowhereDense_iff_isAntiDense_compl_antiClosure {𝒯 : Set (Set X)} {A : Set X} :
    IsAntiNowhereDense 𝒯 A ↔ IsAntiDense 𝒯 (antiClosure 𝒯 A)ᶜ := by
  rw [isAntiNowhereDense_iff, isAntiDense_iff_antiInterior_compl_eq_empty, compl_compl]

/-- Downward monotonicity of anti-nowhere-density: any subset of an anti-nowhere-dense set is
anti-nowhere-dense. -/
theorem IsAntiNowhereDense.mono {𝒯 : Set (Set X)} {A B : Set X}
    (hAB : A ⊆ B) (hB : IsAntiNowhereDense 𝒯 B) : IsAntiNowhereDense 𝒯 A := by
  rw [isAntiNowhereDense_iff] at hB ⊢
  exact Set.eq_empty_of_subset (antiInterior_mono (antiClosure_mono hAB)) hB

/-- If `A` is anti-nowhere-dense with respect to `𝒯`, so is `antiClosure 𝒯 A`. -/
theorem IsAntiNowhereDense.antiClosure {𝒯 : Set (Set X)} {A : Set X}
    (hA : IsAntiNowhereDense 𝒯 A) : IsAntiNowhereDense 𝒯 (antiClosure 𝒯 A) := by
  rw [isAntiNowhereDense_iff, antiClosure_antiClosure]
  exact isAntiNowhereDense_iff.mp hA

/-- If `A` has empty intersection with every `B ∈ 𝒯`, then `antiClosure 𝒯 A = (⋃₀ 𝒯)ᶜ`. -/
theorem antiClosure_eq_compl_sUnion_of_forall_inter_eq_empty {𝒯 : Set (Set X)} {A : Set X}
    (h : ∀ B ∈ 𝒯, A ∩ B = ∅) :
    antiClosure 𝒯 A = (⋃₀ 𝒯)ᶜ := by
  ext x
  rw [mem_antiClosure_iff, Set.mem_compl_iff, Set.mem_sUnion]
  constructor
  · rintro hx ⟨U, hU, hxU⟩
    rcases hx U hU hxU with ⟨y, hyU, hyA⟩
    have hy : y ∈ A ∩ U := ⟨hyA, hyU⟩
    rw [h U hU] at hy
    exact hy
  · intro hx U hU hxU
    exact False.elim (hx ⟨U, hU, hxU⟩)

/-- Any set `A` having empty intersection with every member of `𝒯` is anti-nowhere-dense with
respect to `𝒯`. -/
theorem isAntiNowhereDense_of_forall_inter_eq_empty {𝒯 : Set (Set X)} {A : Set X}
    (h : ∀ B ∈ 𝒯, A ∩ B = ∅) : IsAntiNowhereDense 𝒯 A := by
  rw [isAntiNowhereDense_iff, antiClosure_eq_compl_sUnion_of_forall_inter_eq_empty h]
  ext x
  simp only [mem_antiInterior_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro U hU hxU hUsub
  exact hUsub hxU ⟨U, hU, hxU⟩

/-- Because anti-open sets in an anti-topological space have no proper anti-open subsets, an
anti-open set `B ∈ 𝒯` contains an anti-open subset `C ⊆ B` disjoint from `A` if and only if `B`
itself has empty intersection with `A`. -/
theorem exists_mem_subset_inter_eq_empty_iff {𝒯 : Set (Set X)} [IsAntiTopology 𝒯]
    {A B : Set X} (hB : B ∈ 𝒯) :
    (∃ C ∈ 𝒯, C ⊆ B ∧ A ∩ C = ∅) ↔ A ∩ B = ∅ := by
  constructor
  · rintro ⟨C, hC, hCB, hAC⟩
    rwa [← eq_of_subset_of_mem_antiTopology hC hB hCB]
  · intro hAB
    exact ⟨B, hB, Set.Subset.rfl, hAB⟩

end AntiNowhereDensity

/-! ### Anti-nowhere-density and disjointness benchmarks -/

/-- In `finFourChainSets`, the anti-closure of `{0, 3}` equals `{0, 3}`. -/
theorem antiClosure_finFourChainSets_zero_three :
    antiClosure finFourChainSets ({0, 3} : Set (Fin 4)) = {0, 3} := by
  apply antiClosure_eq_self_of_mem_antiCloseds
  rw [mem_antiCloseds_finFourChainSets_iff]
  right; left; rfl

/-- In `finFourChainSets`, the anti-interior of `{0, 3}` is `∅`. -/
theorem antiInterior_finFourChainSets_zero_three :
    antiInterior finFourChainSets ({0, 3} : Set (Fin 4)) = ∅ := by
  ext x
  simp only [mem_antiInterior_iff, mem_finFourChainSets_iff, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  rintro U (rfl | rfl | rfl) _ hsub
  · have h1 := hsub (by simp : (1 : Fin 4) ∈ ({0, 1} : Set (Fin 4)))
    simp at h1
  · have h1 := hsub (by simp : (1 : Fin 4) ∈ ({1, 2} : Set (Fin 4)))
    simp at h1
  · have h2 := hsub (by simp : (2 : Fin 4) ∈ ({2, 3} : Set (Fin 4)))
    simp at h2

/-- In `finFourChainSets`, `{0, 3}` is anti-nowhere-dense. -/
theorem isAntiNowhereDense_finFourChainSets_zero_three :
    IsAntiNowhereDense finFourChainSets ({0, 3} : Set (Fin 4)) := by
  rw [isAntiNowhereDense_iff, antiClosure_finFourChainSets_zero_three,
    antiInterior_finFourChainSets_zero_three]

/-- In `finFourChainSets`, `{0, 3}` is anti-nowhere-dense, yet the anti-open set `{0, 1}` contains
no anti-open subset `C ⊆ {0, 1}` satisfying `{0, 3} ∩ C = ∅`. -/
theorem not_exists_antiOpen_subset_disjoint_finFourChainSets_zero_three :
    ({0, 1} : Set (Fin 4)) ∈ finFourChainSets ∧
      ¬ ∃ C ∈ finFourChainSets, C ⊆ {0, 1} ∧ ({0, 3} : Set (Fin 4)) ∩ C = ∅ := by
  have h01 : ({0, 1} : Set (Fin 4)) ∈ finFourChainSets := by simp
  refine ⟨h01, ?_⟩
  rw [exists_mem_subset_inter_eq_empty_iff h01]
  intro hempty
  have h0 : (0 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) ∩ {0, 1} := ⟨by simp, by simp⟩
  rw [hempty] at h0
  exact h0

/-- Six-element anti-topology `{{0, 1}, {2, 3}, {4}}` on `Fin 6` leaving point `5` outside every
anti-open set. -/
@[expose, nolint defsWithUnderscore]
def finSixIsolatedSets : Set (Set (Fin 6)) :=
  {{0, 1}, {2, 3}, {4}}

/-- Unfolding equation for `finSixIsolatedSets`. -/
theorem finSixIsolatedSets_def :
    finSixIsolatedSets = ({{0, 1}, {2, 3}, {4}} : Set (Set (Fin 6))) :=
  rfl

@[simp, grind =]
theorem mem_finSixIsolatedSets_iff {U : Set (Fin 6)} :
    U ∈ finSixIsolatedSets ↔ U = {0, 1} ∨ U = {2, 3} ∨ U = {4} := by
  simp [finSixIsolatedSets]

/-- `finSixIsolatedSets` is an anti-topology on `Fin 6`. -/
instance instIsAntiTopologyFinSixIsolatedSets : IsAntiTopology finSixIsolatedSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_finSixIsolatedSets_iff]
    rintro (h | h | h)
    · have h0 := Set.ext_iff.mp h 0; simp at h0
    · have h2 := Set.ext_iff.mp h 2; simp at h2
    · have h4 := Set.ext_iff.mp h 4; simp at h4
  · rw [mem_finSixIsolatedSets_iff]
    rintro (h | h | h) <;>
      { have h5 := Set.ext_iff.mp h 5; simp at h5 }
  · rintro A hA B hB hAB hsub
    rw [mem_finSixIsolatedSets_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact hAB rfl
    · have h0 := hsub (by simp : (0 : Fin 6) ∈ ({0, 1} : Set (Fin 6))); simp at h0
    · have h0 := hsub (by simp : (0 : Fin 6) ∈ ({0, 1} : Set (Fin 6))); simp at h0
    · have h2 := hsub (by simp : (2 : Fin 6) ∈ ({2, 3} : Set (Fin 6))); simp at h2
    · exact hAB rfl
    · have h2 := hsub (by simp : (2 : Fin 6) ∈ ({2, 3} : Set (Fin 6))); simp at h2
    · have h4 := hsub (by simp : (4 : Fin 6) ∈ ({4} : Set (Fin 6))); simp at h4
    · have h4 := hsub (by simp : (4 : Fin 6) ∈ ({4} : Set (Fin 6))); simp at h4
    · exact hAB rfl

/-- In `finSixIsolatedSets`, the singleton `{5}` has empty intersection with every anti-open set. -/
theorem singleton_five_inter_eq_empty_of_mem_finSixIsolatedSets :
    ∀ B ∈ finSixIsolatedSets, ({5} : Set (Fin 6)) ∩ B = ∅ := by
  rintro B hB
  rw [mem_finSixIsolatedSets_iff] at hB
  rcases hB with rfl | rfl | rfl <;> (ext x; fin_cases x <;> simp)

/-- In `finSixIsolatedSets`, `{5}` is anti-nowhere-dense. -/
theorem isAntiNowhereDense_finSixIsolatedSets_five :
    IsAntiNowhereDense finSixIsolatedSets ({5} : Set (Fin 6)) :=
  isAntiNowhereDense_of_forall_inter_eq_empty
    singleton_five_inter_eq_empty_of_mem_finSixIsolatedSets

/-- Family `{{4k + 1, 4k + 3} | k : ℕ}` of disjoint consecutive-odd pairs in `ℕ+`. -/
@[expose, nolint defsWithUnderscore]
def pnatOddPairSets : Set (Set ℕ+) :=
  {U | ∃ k : ℕ, U = {⟨4 * k + 1, by omega⟩, ⟨4 * k + 3, by omega⟩}}

/-- Unfolding equation for `pnatOddPairSets`. -/
theorem pnatOddPairSets_def :
    pnatOddPairSets =
      {U : Set ℕ+ | ∃ k : ℕ, U = {⟨4 * k + 1, by omega⟩, ⟨4 * k + 3, by omega⟩}} :=
  rfl

@[simp, grind =]
theorem mem_pnatOddPairSets_iff {U : Set ℕ+} :
    U ∈ pnatOddPairSets ↔
      ∃ k : ℕ, U = {⟨4 * k + 1, by omega⟩, ⟨4 * k + 3, by omega⟩} :=
  Iff.rfl

/-- `pnatOddPairSets` is an anti-topology on `ℕ+`. -/
instance instIsAntiTopologyPNatOddPairSets : IsAntiTopology pnatOddPairSets := by
  refine IsAntiTopology.of_isAntichain ?_ ?_ ?_
  · rw [mem_pnatOddPairSets_iff]
    rintro ⟨k, hk⟩
    have hmem : (⟨4 * k + 1, by omega⟩ : ℕ+) ∈ (∅ : Set ℕ+) :=
      hk.symm ▸ Set.mem_insert _ _
    exact Set.notMem_empty _ hmem
  · rw [mem_pnatOddPairSets_iff]
    rintro ⟨k, hk⟩
    have hmem : (⟨2, by omega⟩ : ℕ+) ∈ (Set.univ : Set ℕ+) := trivial
    rw [hk] at hmem
    rcases hmem with h1 | h2
    · have hc : 2 = 4 * k + 1 := Subtype.ext_iff.mp h1; omega
    · have hc : 2 = 4 * k + 3 := Subtype.ext_iff.mp (Set.eq_of_mem_singleton h2); omega
  · rintro A ⟨k, rfl⟩ B ⟨m, rfl⟩ hAB hsub
    have hk_mem : (⟨4 * k + 1, by omega⟩ : ℕ+) ∈
        ({⟨4 * m + 1, by omega⟩, ⟨4 * m + 3, by omega⟩} : Set ℕ+) :=
      hsub (Set.mem_insert _ _)
    have hkm : k = m := by
      rcases hk_mem with h1 | h2
      · have hc : 4 * k + 1 = 4 * m + 1 := Subtype.ext_iff.mp h1; omega
      · have hc : 4 * k + 1 = 4 * m + 3 := Subtype.ext_iff.mp (Set.eq_of_mem_singleton h2); omega
    exact hAB (by rw [hkm])

/-- The set `{n : ℕ+ | Even n.1}` of even positive natural numbers is nonempty. -/
theorem evenPNats_nonempty : ({n : ℕ+ | Even n.1}).Nonempty :=
  ⟨⟨2, by omega⟩, ⟨1, rfl⟩⟩

/-- The set `{n : ℕ+ | Even n.1}` of even positive natural numbers has empty intersection with
every member of `pnatOddPairSets`. -/
theorem evenPNats_inter_eq_empty_of_mem_pnatOddPairSets :
    ∀ B ∈ pnatOddPairSets, {n : ℕ+ | Even n.1} ∩ B = ∅ := by
  rintro B ⟨k, rfl⟩
  ext n
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨r, hr⟩ (rfl | rfl) <;> (dsimp only at hr; omega)

/-- In `pnatOddPairSets`, `{n : ℕ+ | Even n.1}` is anti-nowhere-dense. -/
theorem isAntiNowhereDense_pnatOddPairSets_even :
    IsAntiNowhereDense pnatOddPairSets {n : ℕ+ | Even n.1} :=
  isAntiNowhereDense_of_forall_inter_eq_empty evenPNats_inter_eq_empty_of_mem_pnatOddPairSets

/-- The union of all consecutive two-element sets in `pnatConsecutiveSets` covers `ℕ+`. -/
theorem sUnion_pnatConsecutiveSets : ⋃₀ pnatConsecutiveSets = Set.univ := by
  ext n
  simp only [Set.mem_sUnion, mem_pnatConsecutiveSets_iff, Set.mem_univ, iff_true]
  exact ⟨{n, n + 1}, ⟨n, rfl⟩, Set.mem_insert n {n + 1}⟩

/-- No nonempty subset of `ℕ+` has empty intersection with every member of `pnatConsecutiveSets`. -/
theorem not_exists_nonempty_disjoint_all_pnatConsecutiveSets :
    ¬ ∃ A : Set ℕ+, A.Nonempty ∧ ∀ B ∈ pnatConsecutiveSets, A ∩ B = ∅ := by
  rintro ⟨A, ⟨n, hnA⟩, hdisj⟩
  have hn : n ∈ A ∩ {n, n + 1} := ⟨hnA, Set.mem_insert n {n + 1}⟩
  rw [hdisj {n, n + 1} ⟨n, rfl⟩] at hn
  exact hn

/-- In `pnatConsecutiveSets`, the set `{n : ℕ+ | Even n.1}` of even positive natural numbers meets
every `{n, n + 1}` and is therefore anti-dense. -/
theorem isAntiDense_pnatConsecutiveSets_even :
    IsAntiDense pnatConsecutiveSets {n : ℕ+ | Even n.1} := by
  rw [isAntiDense_iff_forall_inter_nonempty]
  rintro B ⟨n, rfl⟩
  rcases Nat.even_or_odd n.1 with heven | ⟨k, hk⟩
  · exact ⟨n, heven, Set.mem_insert n {n + 1}⟩
  · refine ⟨n + 1, ⟨k + 1, ?_⟩, Set.mem_insert_of_mem n (Set.mem_singleton (n + 1))⟩
    change n.1 + 1 = (k + 1) + (k + 1)
    omega

/-- There exists a nonempty subset of `ℕ+` having nonempty intersection with every member of
`pnatConsecutiveSets` (witnessed both by `{n : ℕ+ | Even n.1}` and by `Set.univ`). -/
theorem exists_nonempty_forall_inter_nonempty_pnatConsecutiveSets :
    ∃ A : Set ℕ+, A.Nonempty ∧ ∀ B ∈ pnatConsecutiveSets, (A ∩ B).Nonempty :=
  ⟨{n : ℕ+ | Even n.1}, evenPNats_nonempty,
    isAntiDense_iff_forall_inter_nonempty.mp isAntiDense_pnatConsecutiveSets_even⟩

end Papers.arxiv_2202_10013
