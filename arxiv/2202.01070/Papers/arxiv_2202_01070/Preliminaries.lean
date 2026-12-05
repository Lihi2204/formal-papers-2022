module

/- Source paper attribution (adapted work):
   Title: An infinitary Zero sum theorem
   Author: Sayan Goswami
   Source: https://arxiv.org/abs/2202.01070 (arXiv:2202.01070, 2022-01-31)
   Copyright © 2022 Sayan Goswami, retained under CC BY 4.0.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/, provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint
   with mathematical formalization and repairs documented in README.md#formalization-notes;
   without endorsement by the original author. -/

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.CentralSet.IdealKernel
public import PaperLib.Combinatorics.CentralSet.PiecewiseSyndetic
public import PaperLib.Combinatorics.CentralSet.StoneCech
public import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv

/-!
# Preliminaries for the Infinitary Zero-Sum Theorem

This module develops the finite combinatorial, algebraic, and Ramsey-theoretic preliminaries used
in the infinitary zero-sum theorem (`arXiv:2202.01070`):

1. **Finite `r`-partition Erdős--Ginzburg--Ziv lemmas**: a finset pigeonhole fiber extraction
   lemma (`pigeonhole_finset_fiber`) and the linear and quadratic finite `r`-partition
   Erdős--Ginzburg--Ziv corollaries (`erdos_ginzburg_ziv_fin_partition`,
   `erdos_ginzburg_ziv_fin_partition_sq`).
2. **Nonempty finite sums `finAdd` and pointwise set sumsets**: left-associated nonempty finite
   sums in an arbitrary additive magma (`finAdd`), evaluation and `ℕ+`/`ℕ` sum lemmas
   (`finAdd_zero`, `finAdd_succ`, `finAdd_pnat_coe`, `finAdd_nat_eq_sum`), and membership and
   shift-sumset inclusion characterizations on `Set M` (`mem_finAdd_set_iff`,
   `finAdd_shift_set_subset_iff`).
3. **Definition 1 concrete witnesses on `ℕ+`**: the thick interval union
   (`definition_one_thick_example`), even and odd syndetic sets
   (`definition_one_syndetic_examples`), and their piecewise syndetic intersection
   (`definition_one_piecewise_syndetic_example`).
4. **Simultaneous EGZ extraction lemmas for piecewise syndetic sets**: extracting shifted
   `n`-element zero-sum blocks across `m` finite candidate sets or indexed sequences using one
   thick shift (`exists_finset_card_eq_dvd_sum_shift_mem_of_isAddPiecewiseSyndeticSet`,
   `exists_finset_card_eq_dvd_sum_shift_mem_of_isAddPiecewiseSyndeticSet_nat`,
   `exists_finset_card_eq_dvd_sum_shift_mem_indexed_of_isAddPiecewiseSyndeticSet`).

## Main declarations

In namespace `Papers.arxiv_2202_01070`:

- `pigeonhole_finset_fiber`, `erdos_ginzburg_ziv_fin_partition`,
  `erdos_ginzburg_ziv_fin_partition_sq`
- `finAdd`, `finAdd_zero`, `finAdd_succ`, `finAdd_pnat_coe`, `finAdd_nat_eq_sum`,
  `mem_finAdd_set_iff`, `finAdd_shift_set_subset_iff`
- `definition_one_thick_example`, `definition_one_syndetic_examples`,
  `definition_one_piecewise_syndetic_example`
- `exists_finset_card_eq_dvd_sum_shift_mem_of_isAddPiecewiseSyndeticSet`,
  `exists_finset_card_eq_dvd_sum_shift_mem_of_isAddPiecewiseSyndeticSet_nat`,
  `exists_finset_card_eq_dvd_sum_shift_mem_indexed_of_isAddPiecewiseSyndeticSet`

## Source correspondence

- `main.tex`:
  - Lines 74--79 (finite `r`-partition EGZ remarks): `pigeonhole_finset_fiber`,
    `erdos_ginzburg_ziv_fin_partition`, `erdos_ginzburg_ziv_fin_partition_sq`.
  - Definition 1, lines 115--143: `definition_one_thick_example`,
    `definition_one_syndetic_examples`, `definition_one_piecewise_syndetic_example`.
  - Theorem 2 statement, line 157 (finite set sumsets): `finAdd`, `finAdd_zero`, `finAdd_succ`,
    `finAdd_pnat_coe`, `finAdd_nat_eq_sum`, `mem_finAdd_set_iff`, `finAdd_shift_set_subset_iff`.
  - Theorem 2 proof, lines 168--177 and 192--196 (simultaneous EGZ extraction from piecewise
    syndetic sets): `exists_finset_card_eq_dvd_sum_shift_mem_of_isAddPiecewiseSyndeticSet`,
    `exists_finset_card_eq_dvd_sum_shift_mem_of_isAddPiecewiseSyndeticSet_nat`,
    `exists_finset_card_eq_dvd_sum_shift_mem_indexed_of_isAddPiecewiseSyndeticSet`.
-/

@[expose] public section

namespace Papers.arxiv_2202_01070

/-! ### 1. Finite `r`-Partition Erdős--Ginzburg--Ziv Lemmas -/

/-- Finset pigeonhole principle over a covering relation: if `E` has cardinality at least
`k * G.card` with `G` nonempty and every `x ∈ E` satisfies `P x b` for some `b ∈ G`, then there
exist `b ∈ G` and `S ⊆ E` with `S.card = k` such that `P x b` for all `x ∈ S`. -/
theorem pigeonhole_finset_fiber {α β : Type*} {E : Finset α} {G : Finset β}
    (hG : G.Nonempty) {P : α → β → Prop} {k : ℕ}
    (hcard : k * G.card ≤ E.card) (hcov : ∀ x ∈ E, ∃ b ∈ G, P x b) :
    ∃ b ∈ G, ∃ S ⊆ E, S.card = k ∧ ∀ x ∈ S, P x b := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | _
  · obtain ⟨b₀, hb₀⟩ := hG
    exact ⟨b₀, hb₀, ∅, Finset.empty_subset E, rfl, by simp⟩
  · have hsub : E ⊆ G.biUnion fun b ↦ E.filter fun x ↦ P x b := by
      intro x hxE
      obtain ⟨b, hbG, hP⟩ := hcov x hxE
      exact Finset.mem_biUnion.mpr ⟨b, hbG, Finset.mem_filter.mpr ⟨hxE, hP⟩⟩
    have hsum : ∑ _b ∈ G, k ≤ ∑ b ∈ G, (E.filter fun x ↦ P x b).card := by
      calc
        ∑ _b ∈ G, k = k * G.card := by simp [Nat.mul_comm]
        _ ≤ E.card := hcard
        _ ≤ (G.biUnion fun b ↦ E.filter fun x ↦ P x b).card := Finset.card_le_card hsub
        _ ≤ ∑ b ∈ G, (E.filter fun x ↦ P x b).card := Finset.card_biUnion_le
    obtain ⟨b, hbG, hble⟩ := Finset.exists_le_of_sum_le hG hsum
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hble
    refine ⟨b, hbG, S, hSsub.trans (Finset.filter_subset _ _), hScard, fun x hxS ↦ ?_⟩
    exact (Finset.mem_filter.mp (hSsub hxS)).2

/-- Finite `r`-partition Erdős--Ginzburg--Ziv lemma: any `r`-coloring of at least `(2 * n - 1) * r`
integers in a finite set `s` contains a monochromatic `n`-element subset `t ⊆ s` whose sum is
divisible by `n`. -/
theorem erdos_ginzburg_ziv_fin_partition (r n : ℕ+) {s : Finset ℤ}
    (hs : (2 * (n : ℕ) - 1) * (r : ℕ) ≤ s.card) (c : ℤ → Fin r) :
    ∃ i : Fin r, ∃ t ⊆ s, t.card = n ∧ (∀ x ∈ t, c x = i) ∧ (n : ℤ) ∣ ∑ x ∈ t, x := by
  have hGne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, r.pos⟩, Finset.mem_univ _⟩
  have hcard : (2 * (n : ℕ) - 1) * (Finset.univ : Finset (Fin r)).card ≤ s.card := by
    simpa [Finset.card_univ, Fintype.card_fin] using hs
  obtain ⟨i, _, S, hSs, hScard, hSci⟩ :=
    pigeonhole_finset_fiber hGne hcard fun x _ ↦ ⟨c x, Finset.mem_univ _, rfl⟩
  obtain ⟨t, htS, htcard, htdvd⟩ :=
    Int.erdos_ginzburg_ziv (n := (n : ℕ)) (s := S) id (by omega)
  refine ⟨i, t, htS.trans hSs, htcard, fun x hxt ↦ hSci x (htS hxt), ?_⟩
  simpa using htdvd

/-- Quadratic-threshold finite `r`-partition Erdős--Ginzburg--Ziv lemma: any `r`-coloring of at
least `r * n ^ 2` integers in a finite set `s` contains a monochromatic `n`-element subset `t ⊆ s`
whose sum is divisible by `n`. -/
theorem erdos_ginzburg_ziv_fin_partition_sq (r n : ℕ+) {s : Finset ℤ}
    (hs : (r : ℕ) * (n : ℕ) ^ 2 ≤ s.card) (c : ℤ → Fin r) :
    ∃ i : Fin r, ∃ t ⊆ s, t.card = n ∧ (∀ x ∈ t, c x = i) ∧ (n : ℤ) ∣ ∑ x ∈ t, x := by
  have hle : 2 * (n : ℕ) - 1 ≤ (n : ℕ) ^ 2 := by
    have hn : 1 ≤ (n : ℕ) := n.pos
    have hsq : 2 * (n : ℕ) ≤ (n : ℕ) * (n : ℕ) + 1 := by nlinarith
    rw [sq]
    omega
  have hs' : (2 * (n : ℕ) - 1) * (r : ℕ) ≤ s.card := by
    calc
      (2 * (n : ℕ) - 1) * (r : ℕ) ≤ (n : ℕ) ^ 2 * (r : ℕ) := Nat.mul_le_mul_right _ hle
      _ = (r : ℕ) * (n : ℕ) ^ 2 := Nat.mul_comm _ _
      _ ≤ s.card := hs
  exact erdos_ginzburg_ziv_fin_partition r n hs' c

/-! ### 2. Nonempty Finite Sums `finAdd` and Pointwise Set Sumsets -/

/-- Left-associated nonempty finite sum `f 0 + f 1 + ⋯ + f k` in an additive magma `M`. -/
def finAdd {M : Type*} [Add M] : ∀ {k : ℕ}, (Fin (k + 1) → M) → M
  | 0, f => f 0
  | k + 1, f => finAdd (fun p : Fin (k + 1) ↦ f p.castSucc) + f (Fin.last (k + 1))

/-- Base case for `finAdd`: a unary sum `finAdd f` equals `f 0`. -/
@[simp]
theorem finAdd_zero {M : Type*} [Add M] (f : Fin 1 → M) :
    finAdd (k := 0) f = f 0 := rfl

/-- Recursive step for `finAdd`: peeling off the last term `f (Fin.last (k + 1))`. -/
@[simp]
theorem finAdd_succ {M : Type*} [Add M] {k : ℕ} (f : Fin (k + 2) → M) :
    finAdd (k := k + 1) f =
      finAdd (fun p : Fin (k + 1) ↦ f p.castSucc) + f (Fin.last (k + 1)) := rfl

/-- Coercion of a `finAdd` sum in `ℕ+` to `ℕ` equals the `Finset` sum of coercions. -/
@[simp]
theorem finAdd_pnat_coe {k : ℕ} (f : Fin (k + 1) → ℕ+) :
    ((finAdd f : ℕ+) : ℕ) = ∑ p : Fin (k + 1), (f p : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [finAdd_succ, PNat.add_coe, ih]
    exact (Fin.sum_univ_castSucc fun p : Fin (k + 2) ↦ (f p : ℕ)).symm

/-- A `finAdd` sum in `ℕ` equals the `Finset` sum over `Fin (k + 1)`. -/
@[simp]
theorem finAdd_nat_eq_sum {k : ℕ} (f : Fin (k + 1) → ℕ) :
    finAdd f = ∑ p : Fin (k + 1), f p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [finAdd_succ, ih]
    exact (Fin.sum_univ_castSucc f).symm

section SetFinAdd

open scoped Pointwise

/-- Membership in a pointwise `finAdd` sumset of nonempty-indexed subsets
`S : Fin (k + 1) → Set M`. -/
theorem mem_finAdd_set_iff {M : Type*} [Add M] {k : ℕ}
    {S : Fin (k + 1) → Set M} {x : M} :
    x ∈ finAdd (fun p : Fin (k + 1) ↦ S p) ↔
      ∃ f : Fin (k + 1) → M, (∀ p, f p ∈ S p) ∧ finAdd f = x := by
  induction k generalizing x with
  | zero =>
    constructor
    · intro hx
      rw [finAdd_zero] at hx
      exact ⟨fun _ ↦ x, fun p ↦ by simpa [Fin.eq_zero p] using hx, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      simpa using hf 0
  | succ k ih =>
    constructor
    · intro hx
      rw [finAdd_succ] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
      obtain ⟨g, hg, rfl⟩ := (ih (S := fun p : Fin (k + 1) ↦ S p.castSucc) (x := a)).mp ha
      refine ⟨Fin.snoc g b, fun q ↦ ?_, ?_⟩
      · cases q using Fin.lastCases with
        | cast p => simpa using hg p
        | last => simpa using hb
      · rw [finAdd_succ]
        simp
    · rintro ⟨f, hf, rfl⟩
      rw [finAdd_succ, finAdd_succ]
      refine Set.add_mem_add ?_ (hf (Fin.last (k + 1)))
      exact (ih (S := fun p : Fin (k + 1) ↦ S p.castSucc)).mpr
        ⟨fun p ↦ f p.castSucc, fun p ↦ hf p.castSucc, rfl⟩

/-- Inclusion characterization for a pointwise `finAdd` sumset of shifted finsets
`finAdd (fun p ↦ (F p : Set M) + {z p}) ⊆ B`. -/
theorem finAdd_shift_set_subset_iff {M : Type*} [Add M] {k : ℕ}
    {F : Fin (k + 1) → Finset M} {z : Fin (k + 1) → M} {B : Set M} :
    finAdd (fun p : Fin (k + 1) ↦ (F p : Set M) + {z p}) ⊆ B ↔
      ∀ t : Fin (k + 1) → M, (∀ p, t p ∈ F p) → finAdd (fun p ↦ t p + z p) ∈ B := by
  constructor
  · intro hsub t ht
    apply hsub
    rw [mem_finAdd_set_iff]
    exact ⟨fun p ↦ t p + z p, fun p ↦ Set.add_mem_add (Finset.mem_coe.mpr (ht p)) rfl, rfl⟩
  · intro hmem x hx
    rw [mem_finAdd_set_iff] at hx
    obtain ⟨f, hf, rfl⟩ := hx
    have hpick : ∀ p : Fin (k + 1), ∃ tp ∈ F p, tp + z p = f p := by
      intro p
      obtain ⟨tp, htp, w, hw, hsum⟩ := Set.mem_add.mp (hf p)
      rw [Set.mem_singleton_iff] at hw
      subst hw
      exact ⟨tp, Finset.mem_coe.mp htp, hsum⟩
    choose t ht hteq using hpick
    have hfun : (fun p ↦ t p + z p) = f := funext hteq
    rw [← hfun]
    exact hmem t ht

end SetFinAdd

/-! ### 3. Definition 1 Concrete Examples on `ℕ+` -/

private lemma twoPowIntervalUnion_pnat_eq :
    (⋃ n : ℕ+, Set.Icc ((2 : ℕ+) ^ (n : ℕ)) ((2 : ℕ+) ^ (n : ℕ) + n)) =
      {x : ℕ+ | ∃ n : ℕ+, 2 ^ (n : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) ≤ 2 ^ (n : ℕ) + (n : ℕ)} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_ofPred_eq, ← PNat.coe_le_coe, PNat.pow_coe,
    PNat.add_coe, PNat.val_ofNat]

/-- The interval union `⋃ n : ℕ+, [2 ^ n, 2 ^ n + n]` in `ℕ+` is additively thick and distinct
from `Set.univ`. -/
theorem definition_one_thick_example :
    Set.IsAddThickSet
        (⋃ n : ℕ+, Set.Icc ((2 : ℕ+) ^ (n : ℕ)) ((2 : ℕ+) ^ (n : ℕ) + n)) ∧
      (⋃ n : ℕ+, Set.Icc ((2 : ℕ+) ^ (n : ℕ)) ((2 : ℕ+) ^ (n : ℕ) + n)) ≠ Set.univ := by
  rw [twoPowIntervalUnion_pnat_eq]
  exact Set.isAddThickSet_twoPowIntervalUnion_pnat

/-- Both the even positive integers and the odd positive integers are additively syndetic in `ℕ+`
and distinct from `Set.univ`. -/
theorem definition_one_syndetic_examples :
    (Set.IsAddSyndeticSet {x : ℕ+ | Even (x : ℕ)} ∧
        {x : ℕ+ | Even (x : ℕ)} ≠ Set.univ) ∧
      (Set.IsAddSyndeticSet {x : ℕ+ | Odd (x : ℕ)} ∧
        {x : ℕ+ | Odd (x : ℕ)} ≠ Set.univ) :=
  ⟨Set.isAddSyndeticSet_even_pnat, Set.isAddSyndeticSet_odd_pnat⟩

/-- The intersection of even positive integers with `⋃ n : ℕ+, [2 ^ n, 2 ^ n + n]` in `ℕ+` is
additively piecewise syndetic, nonempty, and distinct from `Set.univ`. -/
theorem definition_one_piecewise_syndetic_example :
    Set.IsAddPiecewiseSyndeticSet
        ({x : ℕ+ | Even (x : ℕ)} ∩
          ⋃ n : ℕ+, Set.Icc ((2 : ℕ+) ^ (n : ℕ)) ((2 : ℕ+) ^ (n : ℕ) + n)) ∧
      ({x : ℕ+ | Even (x : ℕ)} ∩
        ⋃ n : ℕ+, Set.Icc ((2 : ℕ+) ^ (n : ℕ)) ((2 : ℕ+) ^ (n : ℕ) + n)).Nonempty ∧
      ({x : ℕ+ | Even (x : ℕ)} ∩
        ⋃ n : ℕ+, Set.Icc ((2 : ℕ+) ^ (n : ℕ)) ((2 : ℕ+) ^ (n : ℕ) + n)) ≠ Set.univ := by
  rw [twoPowIntervalUnion_pnat_eq]
  exact Set.isAddPiecewiseSyndeticSet_even_inter_twoPowIntervalUnion_pnat

/-! ### 4. Simultaneous EGZ Extraction Lemmas for Piecewise Syndetic Sets -/

private lemma exists_finset_card_eq_dvd_sum_shift_mem_core
    {S ι : Type*} [AddCommSemigroup S] (val : S → ℕ)
    {C : Set S} {G : Finset S} (hGne : G.Nonempty)
    (hThick : Set.IsAddThickSet (⋃ t ∈ G, Set.leftAddPreimageSet t C))
    {m n : ℕ} (x : Fin m → ι → S) {I : Fin m → Finset ι}
    (hI : ∀ j, (2 * n - 1) * G.card ≤ (I j).card) :
    ∃ (H : Fin m → Finset ι) (z : Fin m → S),
      ∀ j : Fin m, H j ⊆ I j ∧ (H j).card = n ∧
        n ∣ ∑ i ∈ H j, val (x j i) ∧ ∀ i ∈ H j, x j i + z j ∈ C := by
  classical
  let Eall : Finset S := Finset.univ.biUnion fun j ↦ (I j).image (x j)
  obtain ⟨x₀, hx₀⟩ := Set.isAddThickSet_iff.mp hThick Eall
  have hsingle : ∀ j : Fin m, ∃ Hⱼ : Finset ι, ∃ zⱼ : S,
      Hⱼ ⊆ I j ∧ Hⱼ.card = n ∧ n ∣ ∑ i ∈ Hⱼ, val (x j i) ∧ ∀ i ∈ Hⱼ, x j i + zⱼ ∈ C := by
    intro j
    have hcov : ∀ i ∈ I j, ∃ s ∈ G, x j i + (x₀ + s) ∈ C := by
      intro i hi
      have hmem : x j i ∈ Eall :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem (x j) hi⟩
      obtain ⟨s, hsG, hsC⟩ := Set.mem_iUnion₂.mp (hx₀ (x j i) hmem)
      rw [Set.mem_leftAddPreimageSet_iff, add_comm s (x j i + x₀), add_assoc] at hsC
      exact ⟨s, hsG, hsC⟩
    obtain ⟨sⱼ, _, Sⱼ, hSⱼI, hSⱼcard, hSⱼmem⟩ :=
      pigeonhole_finset_fiber hGne (hI j) hcov
    obtain ⟨Hⱼ, hHⱼS, hHⱼcard, hHⱼdvd⟩ :=
      Int.erdos_ginzburg_ziv (n := n) (s := Sⱼ) (fun i ↦ (val (x j i) : ℤ)) (by omega)
    refine ⟨Hⱼ, x₀ + sⱼ, hHⱼS.trans hSⱼI, hHⱼcard, ?_, fun i hi ↦ hSⱼmem i (hHⱼS hi)⟩
    rw [← Nat.cast_sum] at hHⱼdvd
    exact Int.natCast_dvd_natCast.mp hHⱼdvd
  choose H z hHz using hsingle
  exact ⟨H, z, hHz⟩

/-- Simultaneous Erdős--Ginzburg--Ziv extraction for additively piecewise syndetic sets in `ℕ+`:
given a thick union of left-translation preimages `⋃ t ∈ G, (-t + C)` and `m` candidate finsets
`E j` of size at least `(2 * n - 1) * G.card`, there exist subsets `F j ⊆ E j` of cardinality `n`
with `n ∣ ∑ t ∈ F j, (t : ℕ)` and shifts `z j : ℕ+` such that `t + z j ∈ C` for all `t ∈ F j`. -/
theorem exists_finset_card_eq_dvd_sum_shift_mem_of_isAddPiecewiseSyndeticSet
    {C : Set ℕ+} {G : Finset ℕ+} (hGne : G.Nonempty)
    (hThick : Set.IsAddThickSet (⋃ t ∈ G, Set.leftAddPreimageSet t C))
    {m : ℕ} (n : ℕ+) {E : Fin m → Finset ℕ+}
    (hE : ∀ j, (2 * (n : ℕ) - 1) * G.card ≤ (E j).card) :
    ∃ (F : Fin m → Finset ℕ+) (z : Fin m → ℕ+),
      ∀ j : Fin m, F j ⊆ E j ∧ (F j).card = n ∧
        (n : ℕ) ∣ ∑ t ∈ F j, (t : ℕ) ∧ ∀ t ∈ F j, t + z j ∈ C :=
  exists_finset_card_eq_dvd_sum_shift_mem_core PNat.val hGne hThick (fun _ ↦ id) hE

/-- Simultaneous Erdős--Ginzburg--Ziv extraction for additively piecewise syndetic sets in `ℕ`. -/
theorem exists_finset_card_eq_dvd_sum_shift_mem_of_isAddPiecewiseSyndeticSet_nat
    {C : Set ℕ} {G : Finset ℕ} (hGne : G.Nonempty)
    (hThick : Set.IsAddThickSet (⋃ t ∈ G, Set.leftAddPreimageSet t C))
    {m : ℕ} (n : ℕ) {E : Fin m → Finset ℕ}
    (hE : ∀ j, (2 * n - 1) * G.card ≤ (E j).card) :
    ∃ (F : Fin m → Finset ℕ) (z : Fin m → ℕ),
      ∀ j : Fin m, F j ⊆ E j ∧ (F j).card = n ∧
        n ∣ ∑ t ∈ F j, t ∧ ∀ t ∈ F j, t + z j ∈ C :=
  exists_finset_card_eq_dvd_sum_shift_mem_core id hGne hThick (fun _ ↦ id) hE

/-- Indexed simultaneous Erdős--Ginzburg--Ziv extraction for additively piecewise syndetic sets in
`ℕ+`: given `m` sequences `x j : ℕ+ → ℕ+` and index finsets `I j` of size at least
`(2 * n - 1) * G.card`, there exist index subsets `H j ⊆ I j` of cardinality `n` with
`n ∣ ∑ i ∈ H j, (x j i : ℕ)` and shifts `z j : ℕ+` such that `x j i + z j ∈ C` for all
`i ∈ H j`. -/
theorem exists_finset_card_eq_dvd_sum_shift_mem_indexed_of_isAddPiecewiseSyndeticSet
    {C : Set ℕ+} {G : Finset ℕ+} (hGne : G.Nonempty)
    (hThick : Set.IsAddThickSet (⋃ t ∈ G, Set.leftAddPreimageSet t C))
    {m : ℕ} (n : ℕ+) (x : Fin m → ℕ+ → ℕ+) {I : Fin m → Finset ℕ+}
    (hI : ∀ j, (2 * (n : ℕ) - 1) * G.card ≤ (I j).card) :
    ∃ (H : Fin m → Finset ℕ+) (z : Fin m → ℕ+),
      ∀ j : Fin m, H j ⊆ I j ∧ (H j).card = n ∧
        (n : ℕ) ∣ ∑ i ∈ H j, (x j i : ℕ) ∧ ∀ i ∈ H j, x j i + z j ∈ C :=
  exists_finset_card_eq_dvd_sum_shift_mem_core PNat.val hGne hThick x hI

end Papers.arxiv_2202_01070
