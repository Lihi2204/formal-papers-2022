module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Peter Pal Pach, "On sumsets of
   nonbases of maximum size", arXiv:2211.13678, https://arxiv.org/abs/2211.13678, DOI:
   https://doi.org/10.1016/j.ejc.2023.103835. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import PaperLib.GroupTheory.FiniteAbelian.SubgroupDuality
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent

/-!
# Preliminaries on $h$-Incomplete Subsets, Critical Numbers, and Elementary Abelian Groups

This module establishes the foundational definitions and group-theoretic helpers from Section 1
and Section 2 of Béla Bajnok and Péter Pál Pach, *On sumsets of nonbases of maximum size*
(`arXiv:2211.13678`):

- $h$-complete subsets (bases of order $h$) and $h$-incomplete subsets (nonbases of order $h$) of
  a finite additive abelian group $G$;
- the $h$-critical number $\chi(G, h)$ and the sumset-size spectrum $S(G, h)$ of $h$-incomplete
  subsets of maximum size;
- elementary abelian $p$-groups (`IsElemAbelianPGroup`) and their characterization via
  $\mathbb{Z}_p^r$ and `AddMonoid.exponent`;
- existence of subgroups of prescribed index and surjective homomorphisms onto cyclic quotients
  determined by divisors of `AddMonoid.exponent G`.

## Main declarations

- `Papers.arxiv_2211_13678.IsHComplete`, `Papers.arxiv_2211_13678.IsHIncomplete`: predicates
  for $h$-complete and $h$-incomplete subsets of a finite additive abelian group.
- `Papers.arxiv_2211_13678.hCriticalNumber`: the $h$-critical number $\chi(G, h)$.
- `Papers.arxiv_2211_13678.maxHIncompleteSumsetSizes`: the set $S(G, h)$ of cardinalities $|hA|$
  over all $h$-incomplete subsets $A \subseteq G$ of size $\chi(G, h) - 1$.
- `Papers.arxiv_2211_13678.IsElemAbelianPGroup`: predicate asserting that `p` is prime and
  `p • g = 0` for all `g : G`.
- `Papers.arxiv_2211_13678.exists_addSubgroup_index_eq_of_dvd`: existence of an additive subgroup
  of prescribed index dividing `Fintype.card G`.
- `Papers.arxiv_2211_13678.exists_surjective_zmod_of_dvd_exponent`: existence of a surjective
  additive homomorphism `G →+ ZMod d` when `d ∣ AddMonoid.exponent G`.

## Source correspondence

- Section 1 (`arXiv:2211.13678`, lines 153–163): definitions of $h$-complete, $h$-incomplete,
  $\chi(G, h)$, and $S(G, h)$.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

/-! ### 1. $h$-Complete and $h$-Incomplete Subsets, $\chi(G, h)$, and $S(G, h)$ -/

section BasicDefs

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A subset `A` of a finite additive abelian group `G` is `h`-complete (a basis of order `h`)
if `A` is nonempty and its `h`-fold sumset `h • A` equals `G`. -/
def IsHComplete (h : ℕ) (A : Finset G) : Prop :=
  A.Nonempty ∧ h • A = Finset.univ

/-- Definitional unfolding of `IsHComplete`. -/
theorem isHComplete_def (h : ℕ) (A : Finset G) :
    IsHComplete h A = (A.Nonempty ∧ h • A = Finset.univ) := by
  rw [IsHComplete]

@[simp]
theorem isHComplete_iff {h : ℕ} {A : Finset G} :
    IsHComplete h A ↔ A.Nonempty ∧ h • A = Finset.univ := by
  rw [IsHComplete]

/-- A subset `A` of a finite additive abelian group `G` is `h`-incomplete (a nonbasis of order
`h`) if `A` is nonempty and its `h`-fold sumset `h • A` is a proper subset of `G`. -/
def IsHIncomplete (h : ℕ) (A : Finset G) : Prop :=
  A.Nonempty ∧ h • A ≠ Finset.univ

/-- Definitional unfolding of `IsHIncomplete`. -/
theorem isHIncomplete_def (h : ℕ) (A : Finset G) :
    IsHIncomplete h A = (A.Nonempty ∧ h • A ≠ Finset.univ) := by
  rw [IsHIncomplete]

@[simp]
theorem isHIncomplete_iff {h : ℕ} {A : Finset G} :
    IsHIncomplete h A ↔ A.Nonempty ∧ h • A ≠ Finset.univ := by
  rw [IsHIncomplete]

/-- A nonempty subset `A` is `h`-incomplete iff `#(h • A) < Fintype.card G`. -/
theorem isHIncomplete_iff_card_lt {h : ℕ} {A : Finset G} (hA : A.Nonempty) :
    IsHIncomplete h A ↔ #(h • A) < Fintype.card G := by
  rw [isHIncomplete_iff]
  refine ⟨fun ⟨_, hne⟩ ↦ lt_of_le_of_ne (Finset.card_le_univ _) ?_,
    fun hlt ↦ ⟨hA, fun h_eq ↦ hlt.ne (by rw [h_eq, Finset.card_univ])⟩⟩
  intro hcard
  exact hne (Finset.eq_univ_of_card (h • A) hcard)

/-- Pigeonhole principle for two finsets in a finite additive group: if `#A + #B > Fintype.card G`,
then `A + B = Finset.univ`. -/
theorem add_eq_univ_of_card_add_card_gt {A B : Finset G}
    (h : Fintype.card G < #A + #B) :
    A + B = Finset.univ := by
  ext g
  simp only [Finset.mem_univ, iff_true]
  let B' : Finset G := B.map ⟨fun b ↦ g - b, fun b₁ b₂ heq ↦ by
    have := congrArg (fun x ↦ g - x) heq
    simpa using this⟩
  have hB'_card : #B' = #B := Finset.card_map _
  have hnot_disj : ¬ Disjoint A B' := by
    intro hdisj
    have hle : #(A ∪ B') ≤ Fintype.card G := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hB'_card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨a, ha, haB'⟩ := hnot_disj
  obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp haB'
  exact Finset.mem_add.mpr ⟨a, ha, b, hb, by
    change g - b = a at hab
    rw [← hab, sub_add_cancel]⟩

end BasicDefs

section CriticalAndSpectrum

/-- Pushing `h • ·` along an additive equivalence `e : G ≃+ H`. -/
theorem map_nsmul_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (e : G ≃+ H) (h : ℕ) (A : Finset G) :
    h • (A.map e.toEmbedding) = (h • A).map e.toEmbedding := by
  induction h with
  | zero =>
    ext x
    simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ih]
    ext x
    simp only [Finset.mem_add, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add e a b⟩
    · rintro ⟨c, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_add e a b).symm⟩

/-- Existence of an upper bound `m ≥ 1` such that all `m`-subsets of `G` are `h`-complete. -/
theorem exists_hCriticalNumber_spec (G : Type*) [AddCommGroup G] [Fintype G] (h : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ [DecidableEq G] (A : Finset G), m ≤ #A → h • A = Finset.univ :=
  ⟨Fintype.card G + 1, Nat.succ_pos _, fun [_] A hA ↦
    absurd (hA.trans (Finset.card_le_univ A)) (Nat.not_succ_le_self _)⟩

/-- The `h`-critical number `\chi(G, h)` of a finite additive abelian group `G`: the smallest
positive integer `m` such that every subset `A ⊆ G` of size at least `m` satisfies `h • A = G`. -/
noncomputable def hCriticalNumber (G : Type*) [AddCommGroup G] [Fintype G] (h : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_hCriticalNumber_spec G h)

/-- The set `S(G, h)` of cardinalities `#(h • A)` as `A` ranges over all `h`-incomplete subsets
of `G` of size `hCriticalNumber G h - 1`. -/
noncomputable def maxHIncompleteSumsetSizes (G : Type*) [AddCommGroup G] [Fintype G]
    (h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.univ.filter fun A : Finset G ↦
    IsHIncomplete h A ∧ #A = hCriticalNumber G h - 1).image (fun A ↦ #(h • A))

/-- `hCriticalNumber G h` is always at least `1`. -/
theorem one_le_hCriticalNumber (G : Type*) [AddCommGroup G] [Fintype G] (h : ℕ) :
    1 ≤ hCriticalNumber G h := by
  classical
  exact (Nat.find_spec (exists_hCriticalNumber_spec G h)).1

/-- Every subset `A ⊆ G` with `#A ≥ hCriticalNumber G h` has `h • A = Finset.univ`. -/
theorem nsmul_eq_univ_of_hCriticalNumber_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {h : ℕ} {A : Finset G} (hA : hCriticalNumber G h ≤ #A) :
    h • A = Finset.univ := by
  classical
  have hspec := (Nat.find_spec (exists_hCriticalNumber_spec G h)).2 A
    (by simpa [hCriticalNumber] using hA)
  convert hspec

/-- Characterization of `hCriticalNumber G h ≤ m` for `1 ≤ m`. -/
theorem hCriticalNumber_le_iff {G : Type*} [AddCommGroup G] [Fintype G]
    {h m : ℕ} (hm : 1 ≤ m) :
    hCriticalNumber G h ≤ m ↔
      ∀ [DecidableEq G] (A : Finset G), m ≤ #A → h • A = Finset.univ := by
  classical
  refine ⟨fun hle _ A hA ↦ nsmul_eq_univ_of_hCriticalNumber_le (hle.trans hA), fun hprop ↦ ?_⟩
  exact Nat.find_le ⟨hm, fun [_] A hA ↦ hprop A hA⟩

/-- Convenient specialization of `hCriticalNumber_le_iff` when `[DecidableEq G]` is fixed. -/
theorem hCriticalNumber_le_iff_of_decidableEq {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {h m : ℕ} (hm : 1 ≤ m) :
    hCriticalNumber G h ≤ m ↔ ∀ A : Finset G, m ≤ #A → h • A = Finset.univ := by
  rw [hCriticalNumber_le_iff hm]
  refine ⟨fun hprop A hA ↦ hprop A hA, fun hprop _ A hA ↦ ?_⟩
  convert hprop A hA

/-- Exact equality criterion for `hCriticalNumber G h = k + 1` (`1 ≤ k`): every subset of size at
least `k + 1` is `h`-complete and there exists an `h`-incomplete subset of size `k`. -/
theorem hCriticalNumber_eq_succ_of_complete_and_incomplete {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {h k : ℕ} (hk : 1 ≤ k)
    (hupper : ∀ A : Finset G, k + 1 ≤ #A → h • A = Finset.univ)
    (hlower : ∃ A : Finset G, #A = k ∧ h • A ≠ Finset.univ) :
    hCriticalNumber G h = k + 1 := by
  apply le_antisymm
  · exact (hCriticalNumber_le_iff_of_decidableEq (by omega)).mpr hupper
  · by_contra hlt
    have hle : hCriticalNumber G h ≤ k := by omega
    obtain ⟨A, hAcard, hAne⟩ := hlower
    exact hAne (nsmul_eq_univ_of_hCriticalNumber_le (by omega))

/-- For a subsingleton group (`Fintype.card G = 1`), `hCriticalNumber G h = 1`. -/
theorem hCriticalNumber_of_card_eq_one {G : Type*} [AddCommGroup G] [Fintype G]
    (hcard : Fintype.card G = 1) {h : ℕ} :
    hCriticalNumber G h = 1 := by
  apply le_antisymm _ (one_le_hCriticalNumber G h)
  refine (hCriticalNumber_le_iff (le_refl 1)).mpr fun [_] A hA ↦ ?_
  have hA_univ : A = Finset.univ :=
    Finset.eq_univ_of_card A (le_antisymm (Finset.card_le_univ A) (by omega))
  have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hne : (h • A).Nonempty := by
    induction h with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      rw [succ_nsmul]
      exact ih.add ⟨0, by simp [hA_univ]⟩
  obtain ⟨x, hx⟩ := hne
  ext g
  simp only [Finset.mem_univ, iff_true]
  rwa [Subsingleton.elim g x]

/-- Pointwise `h`-fold sumset distributes over translation `g +ᵥ A`. -/
theorem nsmul_vadd_finset {G : Type*} [AddCommGroup G] [DecidableEq G] (h : ℕ) (g : G)
    (A : Finset G) :
    h • (g +ᵥ A) = (h • g) +ᵥ (h • A) := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ih]
    ext x
    simp [Finset.mem_vadd_finset, Finset.mem_add, succ_nsmul, add_assoc, add_left_comm, add_comm]

/-- Translation by `g` preserves the cardinality of the `h`-fold sumset `h • A`. -/
@[scoped simp]
theorem card_nsmul_vadd_finset {G : Type*} [AddCommGroup G] [DecidableEq G] (h : ℕ) (g : G)
    (A : Finset G) :
    #(h • (g +ᵥ A)) = #(h • A) := by
  rw [nsmul_vadd_finset, Finset.card_vadd_finset]

/-- The `h`-fold sumset `h • A` equals the iterated list sum `(List.replicate h A).sum`. -/
theorem nsmul_eq_list_replicate_sum {G : Type*} [AddCommGroup G] [DecidableEq G] (h : ℕ)
    (A : Finset G) :
    h • A = (List.replicate h A).sum := by
  induction h with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul, List.replicate_succ, List.sum_cons, ih, add_comm]

/-- A nonempty finset has nonempty `h`-fold sumset for all `h : ℕ`. -/
theorem nsmul_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G] {h : ℕ} {A : Finset G}
    (hA : A.Nonempty) :
    (h • A).Nonempty := by
  induction h with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rw [succ_nsmul]
    exact ih.add hA

/-- Pointwise `h`-fold sumset distributes over pointwise addition of finsets. -/
theorem nsmul_add_distrib {G : Type*} [AddCommGroup G] [DecidableEq G] (h : ℕ)
    (A B : Finset G) :
    h • (A + B) = h • A + h • B := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, succ_nsmul, ih]
    ac_rfl

/-- For `1 ≤ h`, the `h`-fold sumset of `Finset.univ` is `Finset.univ`. -/
theorem nsmul_univ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
    (hh : 1 ≤ h) :
    h • (Finset.univ : Finset G) = Finset.univ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have h0_mem : ∀ m : ℕ, (0 : G) ∈ m • (Finset.univ : Finset G) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [succ_nsmul]
      exact Finset.mem_add.mpr ⟨0, ihm, 0, Finset.mem_univ 0, add_zero 0⟩
  ext g
  simp only [Finset.mem_univ, iff_true, succ_nsmul]
  exact Finset.mem_add.mpr ⟨0, h0_mem k, g, Finset.mem_univ g, zero_add g⟩

/-- For `2 ≤ Fintype.card G` and `1 ≤ h`, `2 ≤ hCriticalNumber G h ≤ Fintype.card G`. -/
theorem two_le_hCriticalNumber_le_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hn : 2 ≤ Fintype.card G) {h : ℕ} (hh : 1 ≤ h) :
    2 ≤ hCriticalNumber G h ∧ hCriticalNumber G h ≤ Fintype.card G := by
  classical
  have h0_singleton : ∀ m : ℕ, 1 ≤ m → m • ({(0 : G)} : Finset G) = {0} := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [succ_nsmul, ih (by omega)]
        simp
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have heq : hCriticalNumber G h = 1 := by
      have h1 := one_le_hCriticalNumber G h
      omega
    have h0 : h • ({(0 : G)} : Finset G) = Finset.univ :=
      nsmul_eq_univ_of_hCriticalNumber_le (by simp [heq])
    have hcard : Fintype.card G = 1 := by
      have hc := congrArg Finset.card h0
      rw [h0_singleton h hh, Finset.card_singleton, Finset.card_univ] at hc
      exact hc.symm
    omega
  · refine (hCriticalNumber_le_iff_of_decidableEq (by omega : 1 ≤ Fintype.card G)).mpr fun A hA ↦ ?_
    rw [Finset.eq_univ_of_card A (le_antisymm (Finset.card_le_univ A) hA), nsmul_univ hh]

/-- There exists an `h`-incomplete subset of `G` of size `hCriticalNumber G h - 1` whenever
`2 ≤ Fintype.card G` and `1 ≤ h`. -/
theorem exists_isHIncomplete_card_eq_hCriticalNumber_sub_one {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (hn : 2 ≤ Fintype.card G) {h : ℕ} (hh : 1 ≤ h) :
    ∃ A : Finset G, IsHIncomplete h A ∧ #A = hCriticalNumber G h - 1 := by
  obtain ⟨h2, _⟩ := two_le_hCriticalNumber_le_card hn hh
  set m := hCriticalNumber G h - 1
  have hm1 : 1 ≤ m := by omega
  have hmlt : m < hCriticalNumber G h := by omega
  have hnot : ¬ ∀ A : Finset G, m ≤ #A → h • A = Finset.univ := by
    intro hall
    exact not_le_of_gt hmlt ((hCriticalNumber_le_iff_of_decidableEq hm1).mpr hall)
  push Not at hnot
  obtain ⟨A, hmle, hne⟩ := hnot
  have hle : #A ≤ m := by
    by_contra hgt
    exact hne (nsmul_eq_univ_of_hCriticalNumber_le (by omega))
  have hcard : #A = m := le_antisymm hle hmle
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨A, ⟨hAne, hne⟩, hcard⟩

/-- `hCriticalNumber G h - 1` is the maximum cardinality of an `h`-incomplete subset of `G`. -/
theorem isGreatest_card_isHIncomplete {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hn : 2 ≤ Fintype.card G) {h : ℕ} (hh : 1 ≤ h) :
    IsGreatest {k : ℕ | ∃ A : Finset G, IsHIncomplete h A ∧ #A = k}
      (hCriticalNumber G h - 1) := by
  refine ⟨exists_isHIncomplete_card_eq_hCriticalNumber_sub_one hn hh, ?_⟩
  rintro k ⟨A, ⟨_, hne⟩, rfl⟩
  by_contra hgt
  have hge : hCriticalNumber G h ≤ #A := by
    have h1 := one_le_hCriticalNumber G h
    omega
  exact hne (nsmul_eq_univ_of_hCriticalNumber_le hge)

/-- Membership characterization for `maxHIncompleteSumsetSizes G h`. -/
@[simp]
theorem mem_maxHIncompleteSumsetSizes_iff {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {h m : ℕ} :
    m ∈ maxHIncompleteSumsetSizes G h ↔
      ∃ A : Finset G, IsHIncomplete h A ∧ #A = hCriticalNumber G h - 1 ∧ #(h • A) = m := by
  classical
  unfold maxHIncompleteSumsetSizes
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨A, ⟨hinc, hcard⟩, rfl⟩
    refine ⟨A, ?_, hcard, ?_⟩
    · convert hinc
    · convert rfl
  · rintro ⟨A, hinc, hcard, rfl⟩
    refine ⟨A, ⟨?_, hcard⟩, ?_⟩
    · convert hinc
    · convert rfl

/-- `maxHIncompleteSumsetSizes G h` is nonempty when `2 ≤ Fintype.card G` and `1 ≤ h`. -/
theorem maxHIncompleteSumsetSizes_nonempty {G : Type*} [AddCommGroup G] [Fintype G]
    (hn : 2 ≤ Fintype.card G) {h : ℕ} (hh : 1 ≤ h) :
    (maxHIncompleteSumsetSizes G h).Nonempty := by
  classical
  obtain ⟨A, hinc, hcard⟩ := exists_isHIncomplete_card_eq_hCriticalNumber_sub_one hn hh
  exact ⟨#(h • A), mem_maxHIncompleteSumsetSizes_iff.mpr ⟨A, hinc, hcard, rfl⟩⟩

/-- Every element of `maxHIncompleteSumsetSizes G h` is strictly less than `Fintype.card G`. -/
theorem lt_card_of_mem_maxHIncompleteSumsetSizes {G : Type*} [AddCommGroup G] [Fintype G]
    {h m : ℕ} (hm : m ∈ maxHIncompleteSumsetSizes G h) :
    m < Fintype.card G := by
  classical
  obtain ⟨A, hinc, _, rfl⟩ := mem_maxHIncompleteSumsetSizes_iff.mp hm
  exact (isHIncomplete_iff_card_lt hinc.1).mp hinc

private theorem hCriticalNumber_le_of_addEquiv {K L : Type*} [AddCommGroup K] [Fintype K]
    [AddCommGroup L] [Fintype L] (f : K ≃+ L) (h : ℕ) :
    hCriticalNumber L h ≤ hCriticalNumber K h := by
  classical
  refine (hCriticalNumber_le_iff_of_decidableEq (one_le_hCriticalNumber K h)).mpr fun B hB ↦ ?_
  let A : Finset K := B.map f.symm.toEmbedding
  have hA_card : hCriticalNumber K h ≤ #A := by simpa [A] using hB
  have hA_univ : h • A = Finset.univ := nsmul_eq_univ_of_hCriticalNumber_le hA_card
  have hB_eq : B = A.map f.toEmbedding := by
    ext x
    simp [A]
  rw [hB_eq, map_nsmul_addEquiv f h A, hA_univ]
  ext x
  simp

/-- `hCriticalNumber` is invariant under additive group isomorphisms. -/
theorem hCriticalNumber_congr {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype H] (e : G ≃+ H) (h : ℕ) :
    hCriticalNumber G h = hCriticalNumber H h :=
  le_antisymm (hCriticalNumber_le_of_addEquiv e.symm h) (hCriticalNumber_le_of_addEquiv e h)

/-- `maxHIncompleteSumsetSizes` is invariant under additive group isomorphisms. -/
theorem maxHIncompleteSumsetSizes_congr {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (e : G ≃+ H) (h : ℕ) :
    maxHIncompleteSumsetSizes G h = maxHIncompleteSumsetSizes H h := by
  classical
  ext m
  simp only [mem_maxHIncompleteSumsetSizes_iff, isHIncomplete_iff, hCriticalNumber_congr e h]
  constructor
  · rintro ⟨A, ⟨hAne, hne⟩, hcard, rfl⟩
    refine ⟨A.map e.toEmbedding, ⟨hAne.map, ?_⟩, by simpa using hcard, ?_⟩
    · intro huniv
      apply hne
      ext x
      simp only [Finset.mem_univ, iff_true]
      have hx : e x ∈ (h • A).map e.toEmbedding := by
        rw [← map_nsmul_addEquiv e h A, huniv]
        exact Finset.mem_univ (e x)
      simpa using hx
    · rw [map_nsmul_addEquiv e h A, Finset.card_map]
  · rintro ⟨B, ⟨hBne, hne⟩, hcard, rfl⟩
    let A : Finset G := B.map e.symm.toEmbedding
    have hAB : A.map e.toEmbedding = B := by
      ext x
      simp [A]
    refine ⟨A, ⟨hBne.map, ?_⟩, by simpa [A] using hcard, ?_⟩
    · intro huniv
      apply hne
      rw [← hAB, map_nsmul_addEquiv e h A, huniv]
      ext x
      simp
    · rw [← hAB, map_nsmul_addEquiv e h A, Finset.card_map]

end CriticalAndSpectrum

/-! ### 2. Elementary Abelian $p$-Groups and Finite Abelian Quotient Helpers -/

section ElemAbelianAndQuotients

/-- An additive commutative group `G` is an elementary abelian `p`-group if `p` is prime and
`p • g = 0` for all `g : G`. -/
def IsElemAbelianPGroup (p : ℕ) (G : Type*) [AddCommGroup G] : Prop :=
  p.Prime ∧ ∀ g : G, p • g = 0

/-- Definitional unfolding of `IsElemAbelianPGroup`. -/
theorem isElemAbelianPGroup_def (p : ℕ) (G : Type*) [AddCommGroup G] :
    IsElemAbelianPGroup p G = (p.Prime ∧ ∀ g : G, p • g = 0) := by
  rw [IsElemAbelianPGroup]

@[simp]
theorem isElemAbelianPGroup_iff {p : ℕ} {G : Type*} [AddCommGroup G] :
    IsElemAbelianPGroup p G ↔ p.Prime ∧ ∀ g : G, p • g = 0 := by
  rw [IsElemAbelianPGroup]

/-- `IsElemAbelianPGroup p` is preserved under additive group isomorphisms. -/
theorem isElemAbelianPGroup_congr {p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) :
    IsElemAbelianPGroup p G ↔ IsElemAbelianPGroup p H := by
  refine ⟨fun ⟨hp, hG⟩ ↦ ⟨hp, fun y ↦ ?_⟩, fun ⟨hp, hH⟩ ↦ ⟨hp, fun x ↦ ?_⟩⟩
  · rw [← e.apply_symm_apply y, ← map_nsmul, hG, map_zero]
  · apply e.injective
    rw [map_nsmul, hH, map_zero]

/-- For prime `p`, `Fin r → ZMod p` is an elementary abelian `p`-group. -/
theorem isElemAbelianPGroup_pi_zmod {p : ℕ} (hp : p.Prime) (r : ℕ) :
    IsElemAbelianPGroup p (Fin r → ZMod p) := by
  refine ⟨hp, fun f ↦ ?_⟩
  ext i
  simp

private lemma zmod_ringEquivCongr_symm_apply {a b : ℕ} (h : a = b) (x : ZMod a) :
    ZMod.ringEquivCongr h.symm (ZMod.ringEquivCongr h x) = x := by
  subst h; simp

private lemma zmod_ringEquivCongr_apply_symm {a b : ℕ} (h : a = b) (y : ZMod b) :
    ZMod.ringEquivCongr h (ZMod.ringEquivCongr h.symm y) = y := by
  subst h; simp

/-- A finite additive abelian group is an elementary abelian `p`-group iff `p` is prime and `G` is
isomorphic to `Fin r → ZMod p` for some `r : ℕ`. -/
theorem isElemAbelianPGroup_iff_exists_addEquiv {p : ℕ} (G : Type*) [AddCommGroup G] [Finite G] :
    IsElemAbelianPGroup p G ↔ p.Prime ∧ ∃ r : ℕ, Nonempty (G ≃+ (Fin r → ZMod p)) := by
  refine ⟨fun ⟨hp, hG⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, r, ⟨e⟩⟩ ↦
    (isElemAbelianPGroup_congr e).mpr (isElemAbelianPGroup_pi_zmod hp r)⟩
  obtain ⟨e⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors G
  set d := AddCommGroup.invariantFactors G
  have hd := AddCommGroup.isInvariantFactorChain_invariantFactors G
  have hdi : ∀ i : Fin d.length, d[i] = p := by
    intro i
    have hgt1 : 1 < d[i] := hd.one_lt (List.getElem_mem i.2)
    have : NeZero d[i] := ⟨by omega⟩
    let x : ∀ j : Fin d.length, ZMod d[j] := Pi.single i (1 : ZMod d[i])
    have hx0 : p • x = 0 := by
      have h1 : p • e.symm x = 0 := hG (e.symm x)
      apply_fun e at h1
      simpa using h1
    have hxi : p • (1 : ZMod d[i]) = 0 := by
      simpa [x] using congrFun hx0 i
    have hdvd : d[i] ∣ p := by
      rw [nsmul_eq_mul, mul_one] at hxi
      exact (ZMod.natCast_eq_zero_iff p d[i]).mp hxi
    exact (hp.eq_one_or_self_of_dvd d[i] hdvd).resolve_left (by omega)
  refine ⟨d.length, ⟨e.trans ?_⟩⟩
  exact
    { toFun := fun f i ↦ ZMod.ringEquivCongr (hdi i) (f i)
      invFun := fun g i ↦ ZMod.ringEquivCongr (hdi i).symm (g i)
      left_inv := fun f ↦ funext fun i ↦ zmod_ringEquivCongr_symm_apply (hdi i) (f i)
      right_inv := fun g ↦ funext fun i ↦ zmod_ringEquivCongr_apply_symm (hdi i) (g i)
      map_add' := fun f₁ f₂ ↦ funext fun i ↦ map_add _ _ _ }

/-- A nontrivial finite additive abelian group is an elementary abelian `p`-group iff `p` is prime
and `G` is isomorphic to `Fin r → ZMod p` for some `r ≥ 1`. -/
theorem isElemAbelianPGroup_nontrivial_iff {p : ℕ} (G : Type*)
    [AddCommGroup G] [Finite G] [Nontrivial G] :
    IsElemAbelianPGroup p G ↔ p.Prime ∧ ∃ r : ℕ, 1 ≤ r ∧ Nonempty (G ≃+ (Fin r → ZMod p)) := by
  rw [isElemAbelianPGroup_iff_exists_addEquiv G]
  refine ⟨fun ⟨hp, r, ⟨e⟩⟩ ↦ ⟨hp, r, ?_, ⟨e⟩⟩, fun ⟨hp, r, _, h⟩ ↦ ⟨hp, r, h⟩⟩
  by_contra hr0
  have hr : r = 0 := by omega
  subst hr
  obtain ⟨x, y, hxy⟩ := exists_pair_ne G
  exact hxy (e.injective (Subsingleton.elim _ _))

/-- For a nontrivial finite additive abelian group and prime `p`, `IsElemAbelianPGroup p G` holds
iff `AddMonoid.exponent G = p`. -/
theorem isElemAbelianPGroup_nontrivial_iff_exponent_eq {p : ℕ} (hp : p.Prime) (G : Type*)
    [AddCommGroup G] [Finite G] [Nontrivial G] :
    IsElemAbelianPGroup p G ↔ AddMonoid.exponent G = p := by
  rw [isElemAbelianPGroup_iff, and_iff_right hp, ← AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
  refine ⟨fun hdvd ↦ ?_, fun heq ↦ heq ▸ dvd_rfl⟩
  have hne : AddCommGroup.invariantFactors G ≠ [] := by
    intro hnil
    exact not_subsingleton G ((AddCommGroup.invariantFactors_eq_nil_iff (G := G)).mp hnil)
  have hexp_gt1 : 1 < AddMonoid.exponent G := by
    rw [← AddCommGroup.getLast_invariantFactors_eq_exponent hne]
    exact (AddCommGroup.isInvariantFactorChain_invariantFactors G).one_lt (List.getLast_mem hne)
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)

/-- A finite elementary abelian `p`-group has order `p ^ r` for some `r : ℕ`. -/
theorem card_eq_prime_pow_of_isElemAbelianPGroup {p : ℕ} {G : Type*}
    [AddCommGroup G] [Fintype G] (hG : IsElemAbelianPGroup p G) :
    ∃ r : ℕ, Fintype.card G = p ^ r := by
  obtain ⟨hp, r, ⟨e⟩⟩ := (isElemAbelianPGroup_iff_exists_addEquiv G).mp hG
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨r, ?_⟩
  rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Positive and negative sanity checks for `IsElemAbelianPGroup`. -/
theorem isElemAbelianPGroup_benchmarks :
    IsElemAbelianPGroup 7 (Fin 2 → ZMod 7) ∧
      ¬ IsElemAbelianPGroup 4 (ZMod 4) ∧
      ¬ IsElemAbelianPGroup 7 (ZMod 49) := by
  refine ⟨isElemAbelianPGroup_pi_zmod (by decide) 2, fun ⟨hp4, _⟩ ↦ by revert hp4; decide, ?_⟩
  rintro ⟨_, h7⟩
  have h1 := h7 (1 : ZMod 49)
  revert h1
  decide

/-- Every divisor `d ∣ Fintype.card G` of a finite additive abelian group `G` is realized as the
index `Nat.card (G ⧸ H)` of an additive subgroup `H : AddSubgroup G` of cardinality
`Fintype.card G / d`. -/
theorem exists_addSubgroup_index_eq_of_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    {d : ℕ} (hd : d ∣ Fintype.card G) :
    ∃ H : AddSubgroup G, Nat.card (G ⧸ H) = d ∧ Nat.card H = Fintype.card G / d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd Fintype.card_pos
  have hdiv_dvd : Fintype.card G / d ∣ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.div_dvd_of_dvd hd
  obtain ⟨H, hH_card⟩ := AddCommGroup.exists_addSubgroup_card_eq_of_dvd hdiv_dvd
  refine ⟨H, ?_, hH_card⟩
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
  rw [Nat.card_eq_fintype_card, hH_card] at hlag
  have hdiv_pos : 0 < Fintype.card G / d := Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hd) hd_pos
  have heq : Fintype.card G = d * (Fintype.card G / d) := (Nat.mul_div_cancel' hd).symm
  exact Nat.eq_of_mul_eq_mul_right hdiv_pos (hlag.symm.trans heq)

/-- Given an additive equivalence `e : G ≃+ ∀ i : Fin r, ZMod (n i)` and divisors `d i ∣ n i`
with `0 < d i`, there exists a surjective homomorphism `φ : G →+ ∀ i : Fin r, ZMod (d i)`. -/
theorem exists_surjective_pi_zmod_of_dvd {G : Type*} [AddCommGroup G] {r : ℕ} {n d : Fin r → ℕ}
    (hd0 : ∀ i, 0 < d i) (hdvd : ∀ i, d i ∣ n i) (e : G ≃+ ∀ i : Fin r, ZMod (n i)) :
    ∃ φ : G →+ (∀ i : Fin r, ZMod (d i)), Function.Surjective φ := by
  let proj : (∀ i : Fin r, ZMod (n i)) →+ (∀ i : Fin r, ZMod (d i)) :=
    { toFun := fun x i ↦ ZMod.castHom (hdvd i) (ZMod (d i)) (x i)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by
        ext i
        exact map_add (ZMod.castHom (hdvd i) (ZMod (d i))) (x i) (y i) }
  refine ⟨proj.comp e.toAddMonoidHom, fun y ↦ ?_⟩
  have hsurj : ∀ i : Fin r, ∃ a : ZMod (n i), ZMod.castHom (hdvd i) (ZMod (d i)) a = y i := by
    intro i
    have : NeZero (d i) := ⟨(hd0 i).ne'⟩
    refine ⟨((y i).val : ZMod (n i)), ?_⟩
    simp
  choose a ha using hsurj
  refine ⟨e.symm a, ?_⟩
  ext i
  simpa [proj] using ha i

/-- If `d ∣ AddMonoid.exponent G` (`1 < d`), then `G` admits a surjective additive homomorphism
onto `ZMod d`. -/
theorem exists_surjective_zmod_of_dvd_exponent {G : Type*} [AddCommGroup G] [Finite G]
    {d : ℕ} (hd1 : 1 < d) (hdvd : d ∣ AddMonoid.exponent G) :
    ∃ φ : G →+ ZMod d, Function.Surjective φ := by
  obtain ⟨e⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors G
  have hne : AddCommGroup.invariantFactors G ≠ [] := by
    intro hnil
    have hexp : AddMonoid.exponent G = 1 := by
      have h1 := (AddCommGroup.getLastD_invariantFactors_eq_exponent (G := G)).symm
      rw [hnil] at h1
      exact h1
    rw [hexp] at hdvd
    exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)
  have hlen_pos : 0 < (AddCommGroup.invariantFactors G).length := List.length_pos_iff.mpr hne
  let lastIdx : Fin (AddCommGroup.invariantFactors G).length :=
    ⟨(AddCommGroup.invariantFactors G).length - 1, by omega⟩
  have hlast_eq : (AddCommGroup.invariantFactors G)[lastIdx] = AddMonoid.exponent G := by
    rw [← AddCommGroup.getLast_invariantFactors_eq_exponent hne, List.getLast_eq_getElem hne]
    rfl
  have hdvd_last : d ∣ (AddCommGroup.invariantFactors G)[lastIdx] := hlast_eq ▸ hdvd
  let evalLast :
      (∀ i : Fin (AddCommGroup.invariantFactors G).length,
        ZMod (AddCommGroup.invariantFactors G)[i]) →+
        ZMod (AddCommGroup.invariantFactors G)[lastIdx] :=
    Pi.evalAddMonoidHom _ lastIdx
  let castMap : ZMod (AddCommGroup.invariantFactors G)[lastIdx] →+ ZMod d :=
    (ZMod.castHom hdvd_last (ZMod d)).toAddMonoidHom
  refine ⟨(castMap.comp evalLast).comp e.toAddMonoidHom, fun y ↦ ?_⟩
  classical
  have : NeZero d := ⟨by omega⟩
  let x : ∀ i : Fin (AddCommGroup.invariantFactors G).length,
      ZMod (AddCommGroup.invariantFactors G)[i] :=
    Pi.single lastIdx ((y.val : ℕ) : ZMod (AddCommGroup.invariantFactors G)[lastIdx])
  refine ⟨e.symm x, ?_⟩
  simp [x, evalLast, castMap]

end ElemAbelianAndQuotients

end Papers.arxiv_2211_13678
