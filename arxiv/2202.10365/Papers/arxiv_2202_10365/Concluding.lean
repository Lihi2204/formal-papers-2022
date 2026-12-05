module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jaehoon Kim, Hong Liu, Tuan
   Tran, "A proof of Frankl's conjecture on cross-union families", arXiv:2202.10365,
   https://arxiv.org/abs/2202.10365. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ErdosKoRado
public import PaperLib.Combinatorics.SetFamily.CrossUnion
public import PaperLib.Combinatorics.SetFamily.HiltonMilner

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concluding Remarks: Small-`s` Cross-Union Question, Union-Bounded Asymptotics,
# and Cross Erdős Matching

This module formalizes Section 4 and the connecting remarks of Section 1 of Cambie–Kim–Liu–Tran
(`CT.tex`) under standard Lean axioms:

1. **Small-`s` cross-union question**: `CrossUnionSmallSQuestion` together with
   `crossUnionSmallSQuestion_def` and `crossUnionSmallSQuestion_iff_fintype`.
2. **Product bound for `U(s + 1, k * (s + 1) - 1)` (Pyber base case and induction on `s`)**:
   `prod_card_le_of_isUnionBounded_fin`, `prod_card_le_of_isUnionBounded`, and extremal attainment
   via stars and full slices in `prod_card_extremal_eq_of_isUnionBounded`.
3. **Sum bound for `U(s + 1, k * (s + 1) - 1)` (Hilton–Milner base case and induction on `s`)**:
   `sum_card_le_of_isUnionBounded_fin`, `sum_card_le_of_isUnionBounded`, extremal attainment in
   `sum_card_extremal_eq_of_isUnionBounded`, and the strict separation inequality
   `lt_one_add_mul_choose_sub_choose` showing why the clique configuration fails when
   `n > k * (s + 1)` with `n = k * s + ℓ`, `1 ≤ ℓ < k`.
4. **Cross Erdős Matching Conjecture links and concrete witnesses**: the bounded-union matching
   equivalence `isUnionBounded_const_iff_setMatchingNum_le`, constant-tuple reduction
   `erdosMatchingConjecture_of_crossErdosMatchingMinConjecture`, the unconditional `s = 1` case
   `crossErdosMatchingMinConjecture_one_right`, and concrete witnesses in
   `exists_concluding_witnesses_fin_five`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2202_10365`:

- `CrossUnionSmallSQuestion`, `crossUnionSmallSQuestion_def`,
  `crossUnionSmallSQuestion_iff_fintype`
- `starFamily`, `prod_card_le_of_isUnionBounded_fin`, `prod_card_le_of_isUnionBounded`,
  `prod_card_extremal_eq_of_isUnionBounded`
- `sum_card_le_of_isUnionBounded_fin`, `sum_card_le_of_isUnionBounded`,
  `sum_card_extremal_eq_of_isUnionBounded`, `lt_one_add_mul_choose_sub_choose`
- `isUnionBounded_const_iff_setMatchingNum_le`,
  `erdosMatchingConjecture_of_crossErdosMatchingMinConjecture`,
  `crossErdosMatchingMinConjecture_one_right`,
  `exists_concluding_witnesses_fin_five`

## Source correspondence

From `CT.tex`:

- Section 4 Question (`CT.tex:626-629`): `CrossUnionSmallSQuestion`,
  `crossUnionSmallSQuestion_def`, `crossUnionSmallSQuestion_iff_fintype`.
- Section 4 `U(s + 1, q)` equivalences (`CT.tex:634-635`):
  `Finset.isCrossUnion_iff_isUnionBounded` (`PaperLib.Combinatorics.SetFamily.CrossUnion`,
  `CT.tex:634`) and `isUnionBounded_const_iff_setMatchingNum_le` (`CT.tex:635`).
- Section 4 Product Proposition (`CT.tex:638-646`): `prod_card_le_of_isUnionBounded_fin`,
  `prod_card_le_of_isUnionBounded`, `prod_card_extremal_eq_of_isUnionBounded`.
- Section 4 Sum Proposition and separation inequality (`CT.tex:652-664`):
  `sum_card_le_of_isUnionBounded_fin`, `sum_card_le_of_isUnionBounded`,
  `sum_card_extremal_eq_of_isUnionBounded`, `lt_one_add_mul_choose_sub_choose`.
- Section 1 and Section 4 Cross Erdős Matching links (`CT.tex:247-256`, `CT.tex:667-672`):
  `isUnionBounded_const_iff_setMatchingNum_le`,
  `erdosMatchingConjecture_of_crossErdosMatchingMinConjecture`,
  `crossErdosMatchingMinConjecture_one_right`,
  `exists_concluding_witnesses_fin_five`.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2202_10365

open Finset

/-! ### 1. Section 4 small-`s` cross-union question -/

section SmallSQuestion

/-- The small-`s` cross-union question: for `n = k * s + ℓ` with `0 < ℓ < k`,
whether every tuple of `s + 1` nonempty `k`-uniform cross-union families `ℱ 0, ..., ℱ s` on
`Fin n` satisfies `∑ i, #(ℱ i) ≤ max ((s + 1) * (n - 1).choose k)
(1 + s * n.choose k - ∑ i ∈ range (k - ℓ + 1), k.choose i * (n - k).choose (k - i))`. -/
def CrossUnionSmallSQuestion : Prop :=
  ∀ k ℓ s : ℕ, 0 < ℓ → ℓ < k →
    ∀ ℱ : Fin (s + 1) → Finset (Finset (Fin (k * s + ℓ))),
      (∀ i, (ℱ i).Nonempty) →
      (∀ i, (ℱ i : Set (Finset (Fin (k * s + ℓ)))).Sized k) →
      IsCrossUnion ℱ →
      ∑ i : Fin (s + 1), #(ℱ i) ≤
        max ((s + 1) * (k * s + ℓ - 1).choose k)
          (1 + s * (k * s + ℓ).choose k -
            ∑ i ∈ range (k - ℓ + 1), k.choose i * (k * s + ℓ - k).choose (k - i))

/-- Definitional unfolding of `CrossUnionSmallSQuestion`. -/
theorem crossUnionSmallSQuestion_def :
    CrossUnionSmallSQuestion =
      (∀ k ℓ s : ℕ, 0 < ℓ → ℓ < k →
        ∀ ℱ : Fin (s + 1) → Finset (Finset (Fin (k * s + ℓ))),
          (∀ i, (ℱ i).Nonempty) →
          (∀ i, (ℱ i : Set (Finset (Fin (k * s + ℓ)))).Sized k) →
          IsCrossUnion ℱ →
          ∑ i : Fin (s + 1), #(ℱ i) ≤
            max ((s + 1) * (k * s + ℓ - 1).choose k)
              (1 + s * (k * s + ℓ).choose k -
                ∑ i ∈ range (k - ℓ + 1), k.choose i * (k * s + ℓ - k).choose (k - i))) := rfl

private lemma map_equiv_family_props {ι α β : Type*} [DecidableEq β]
    (e : α ≃ β) {k : ℕ} {ℱ : ι → Finset (Finset α)}
    (hne : ∀ i, (ℱ i).Nonempty) (hsz : ∀ i, (ℱ i : Set (Finset α)).Sized k) :
    let ℱ' : ι → Finset (Finset β) := fun i ↦ (ℱ i).image (Finset.map e.toEmbedding)
    (∀ i, (ℱ' i).Nonempty) ∧ (∀ i, (ℱ' i : Set (Finset β)).Sized k) ∧ ∀ i, #(ℱ' i) = #(ℱ i) := by
  intro ℱ'
  refine ⟨fun i ↦ (hne i).image _, fun i B hB ↦ ?_,
    fun i ↦ card_image_of_injective _ (map_injective e.toEmbedding)⟩
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
  rw [card_map]
  exact hsz i hA

/-- Arbitrary finite ground-type characterization of `CrossUnionSmallSQuestion` in any
universe `u`. -/
theorem crossUnionSmallSQuestion_iff_fintype.{u} :
    CrossUnionSmallSQuestion ↔
      (∀ k ℓ s : ℕ, 0 < ℓ → ℓ < k →
        ∀ {α : Type u} [Fintype α] [DecidableEq α], Fintype.card α = k * s + ℓ →
        ∀ ℱ : Fin (s + 1) → Finset (Finset α),
          (∀ i, (ℱ i).Nonempty) →
          (∀ i, (ℱ i : Set (Finset α)).Sized k) →
          IsCrossUnion ℱ →
          ∑ i : Fin (s + 1), #(ℱ i) ≤
            max ((s + 1) * (k * s + ℓ - 1).choose k)
              (1 + s * (k * s + ℓ).choose k -
                ∑ i ∈ range (k - ℓ + 1), k.choose i * (k * s + ℓ - k).choose (k - i))) := by
  refine ⟨fun h k ℓ s hℓ₀ hℓk ↦ ?_, fun h k ℓ s hℓ₀ hℓk ↦ ?_⟩
  · intro α _ _ hn ℱ hne hsz hcu
    let e : α ≃ Fin (k * s + ℓ) := Fintype.equivFinOfCardEq hn
    obtain ⟨hne', hsz', hcard⟩ := map_equiv_family_props e hne hsz
    have hres := h k ℓ s hℓ₀ hℓk _ hne' hsz' ((isCrossUnion_image_equiv e).mpr hcu)
    simpa only [hcard] using hres
  · intro ℱ hne hsz hcu
    let e : Fin (k * s + ℓ) ≃ ULift.{u} (Fin (k * s + ℓ)) := Equiv.ulift.symm
    obtain ⟨hne', hsz', hcard⟩ := map_equiv_family_props e hne hsz
    have hres := h k ℓ s hℓ₀ hℓk (by simp) _ hne' hsz' ((isCrossUnion_image_equiv e).mpr hcu)
    simpa only [hcard] using hres

end SmallSQuestion

/-! ### 2. Shared helpers for bounded-union `k`-uniform tuples -/

section Helpers

/-- The principal `k`-uniform star family centered at `x`: all `k`-element subsets of `α`
containing `x`. -/
def starFamily {α : Type*} [Fintype α] [DecidableEq α] (x : α) (k : ℕ) : Finset (Finset α) :=
  {A ∈ (univ : Finset α).powersetCard k | x ∈ A}

private lemma mem_starFamily {α : Type*} [Fintype α] [DecidableEq α] {x : α} {k : ℕ}
    {A : Finset α} :
    A ∈ starFamily x k ↔ #A = k ∧ x ∈ A := by
  simp only [starFamily, mem_filter, mem_powersetCard, subset_univ, true_and]

private lemma sized_starFamily {α : Type*} [Fintype α] [DecidableEq α] (x : α) (k : ℕ) :
    (starFamily x k : Set (Finset α)).Sized k :=
  fun _ hA ↦ (mem_starFamily.mp (mem_coe.mp hA)).1

private lemma card_starFamily {α : Type*} [Fintype α] [DecidableEq α] (x : α) {k : ℕ}
    (hk : 1 ≤ k) :
    #(starFamily x k) = (Fintype.card α - 1).choose (k - 1) := by
  let S := ((univ : Finset α).erase x).powersetCard (k - 1)
  have hbij : #(starFamily x k) = #S := by
    refine card_nbij' (fun A ↦ A.erase x) (fun B ↦ insert x B) ?_ ?_ ?_ ?_
    · intro A hA
      rw [mem_coe, mem_starFamily] at hA
      rw [mem_coe, mem_powersetCard]
      refine ⟨fun y hy ↦ mem_erase.mpr ⟨(mem_erase.mp hy).1, mem_univ y⟩, ?_⟩
      rw [card_erase_of_mem hA.2, hA.1]
    · intro B hB
      rw [mem_coe, mem_powersetCard] at hB
      have hxB : x ∉ B := fun hx ↦ (mem_erase.mp (hB.1 hx)).1 rfl
      rw [mem_coe, mem_starFamily, card_insert_of_notMem hxB, hB.2]
      exact ⟨Nat.sub_add_cancel hk, mem_insert_self x B⟩
    · intro A hA
      rw [mem_coe, mem_starFamily] at hA
      exact insert_erase hA.2
    · intro B hB
      rw [mem_coe, mem_powersetCard] at hB
      have hxB : x ∉ B := fun hx ↦ (mem_erase.mp (hB.1 hx)).1 rfl
      exact erase_insert hxB
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ x), card_univ]

private lemma isUnionBounded_comp_equiv {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [DecidableEq α]
    (e : ι ≃ ι') {q : ℕ} {ℱ : ι' → Finset (Finset α)} :
    IsUnionBounded q (fun i ↦ ℱ (e i)) ↔ IsUnionBounded q ℱ := by
  rw [isUnionBounded_iff, isUnionBounded_iff]
  refine ⟨fun h F hF ↦ ?_, fun h F hF ↦ ?_⟩
  · have hle := h (fun i ↦ F (e i)) fun i ↦ hF (e i)
    have hunion : univ.biUnion F = univ.biUnion fun i ↦ F (e i) := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and]
      exact ⟨fun ⟨j, hxj⟩ ↦ ⟨e.symm j, by simpa using hxj⟩, fun ⟨i, hxi⟩ ↦ ⟨e i, hxi⟩⟩
    rwa [hunion]
  · have hle := h (fun j ↦ F (e.symm j)) fun j ↦ by simpa using hF (e.symm j)
    have hunion : univ.biUnion F = univ.biUnion fun j ↦ F (e.symm j) := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and]
      exact ⟨fun ⟨i, hxi⟩ ↦ ⟨e i, by simpa using hxi⟩, fun ⟨j, hxj⟩ ↦ ⟨e.symm j, hxj⟩⟩
    rwa [hunion]

private lemma exists_perm_last_max_card {α : Type*} {s : ℕ} (ℱ : Fin (s + 1) → Finset (Finset α)) :
    ∃ σ : Equiv.Perm (Fin (s + 1)), ∀ i : Fin (s + 1), #(ℱ (σ i)) ≤ #(ℱ (σ (Fin.last s))) := by
  obtain ⟨i₀, -, hi₀⟩ := exists_max_image univ (fun i : Fin (s + 1) ↦ #(ℱ i)) univ_nonempty
  refine ⟨Equiv.swap i₀ (Fin.last s), fun i ↦ ?_⟩
  rw [Equiv.swap_apply_right]
  exact hi₀ _ (mem_univ _)

private lemma univ_eq_insert_insert_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    let rest := (univ.erase i).erase j
    univ = insert i (insert j rest) ∧ i ∉ insert j rest ∧ j ∉ rest ∧
      #rest = Fintype.card ι - 2 := by
  intro rest
  have huniv : univ = insert i (insert j rest) := by
    ext t
    simp only [mem_univ, mem_insert, mem_erase, ne_eq, rest, and_true, true_iff]
    tauto
  have hi : i ∉ insert j rest := by
    intro h
    rcases mem_insert.mp h with heq | hmem
    · exact hij heq
    · exact notMem_erase i univ (mem_of_mem_erase hmem)
  have hj : j ∉ rest := notMem_erase j _
  have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have hcard : #rest = Fintype.card ι - 2 := by
    rw [show rest = (univ.erase i).erase j from rfl, card_erase_of_mem hj_mem,
      card_erase_of_mem (mem_univ i), card_univ]
    omega
  exact ⟨huniv, hi, hj, hcard⟩

private lemma card_biUnion_le_of_not_disjoint_pair {ι α : Type*} [Fintype ι] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) {F : ι → Finset α} (hF : ∀ i, #(F i) = k)
    {i j : ι} (hij : i ≠ j) (hnd : ¬ Disjoint (F i) (F j)) :
    #(univ.biUnion F) ≤ k * Fintype.card ι - 1 := by
  classical
  have h2le : 2 ≤ Fintype.card ι := by
    have hlt : 1 < #(univ : Finset ι) := one_lt_card.mpr ⟨i, mem_univ i, j, mem_univ j, hij⟩
    rwa [card_univ] at hlt
  obtain ⟨huniv, -, -, hrest_card⟩ := univ_eq_insert_insert_erase hij
  let rest : Finset ι := (univ.erase i).erase j
  have hcov : univ.biUnion F = (F i ∪ F j) ∪ rest.biUnion F := by
    rw [huniv, biUnion_insert, biUnion_insert, union_assoc]
  have hpos : 0 < #(F i ∩ F j) := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hnd)
  have hle_pair : #(F i ∪ F j) ≤ 2 * k - 1 := by
    have hci := card_union_add_card_inter (F i) (F j)
    rw [hF i, hF j] at hci
    omega
  have hle_rest : #(rest.biUnion F) ≤ (Fintype.card ι - 2) * k := by
    calc #(rest.biUnion F) ≤ ∑ t ∈ rest, #(F t) := card_biUnion_le
      _ = ∑ _t ∈ rest, k := sum_congr rfl fun t _ ↦ hF t
      _ = #rest * k := by simp
      _ = (Fintype.card ι - 2) * k := by rw [hrest_card]
  have hmul_eq : 2 * k + (Fintype.card ι - 2) * k = k * Fintype.card ι := by
    rw [← add_mul, Nat.add_sub_cancel' h2le, mul_comm]
  calc #(univ.biUnion F) = #((F i ∪ F j) ∪ rest.biUnion F) := by rw [hcov]
    _ ≤ #(F i ∪ F j) + #(rest.biUnion F) := card_union_le _ _
    _ ≤ (2 * k - 1) + (Fintype.card ι - 2) * k := Nat.add_le_add hle_pair hle_rest
    _ = k * Fintype.card ι - 1 := by omega

private lemma card_biUnion_le_of_not_pairwise_disjoint {ι α : Type*} [Fintype ι] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) {F : ι → Finset α} (hF : ∀ i, #(F i) = k)
    (hnd : ¬ Pairwise fun i j ↦ Disjoint (F i) (F j)) :
    #(univ.biUnion F) ≤ k * Fintype.card ι - 1 := by
  simp only [Pairwise, not_forall] at hnd
  obtain ⟨i, j, hij, hdisj⟩ := hnd
  exact card_biUnion_le_of_not_disjoint_pair hk hF hij hdisj

private lemma card_le_mul_choose_pred_of_not_disjoint {α : Type*} [Fintype α]
    {k m : ℕ} (hk : 1 ≤ k) {U : Finset α} (hUm : #U ≤ m) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hnd : ∀ A ∈ ℱ, ¬ Disjoint A U) :
    #ℱ ≤ m * (Fintype.card α - 1).choose (k - 1) := by
  classical
  have hsub : ℱ ⊆ U.biUnion (fun x ↦ starFamily x k) := by
    intro A hA
    obtain ⟨x, hxA, hxU⟩ := not_disjoint_iff.mp (hnd A hA)
    exact mem_biUnion.mpr ⟨x, hxU, mem_starFamily.mpr ⟨hsz hA, hxA⟩⟩
  calc #ℱ ≤ #(U.biUnion (fun x ↦ starFamily x k)) := card_le_card hsub
    _ ≤ ∑ x ∈ U, #(starFamily x k) := card_biUnion_le
    _ = ∑ _x ∈ U, (Fintype.card α - 1).choose (k - 1) :=
        sum_congr rfl fun x _ ↦ card_starFamily x hk
    _ = #U * (Fintype.card α - 1).choose (k - 1) := by simp
    _ ≤ m * (Fintype.card α - 1).choose (k - 1) := Nat.mul_le_mul_right _ hUm

private lemma crossIntersecting_of_isUnionBounded_finTwo {n k : ℕ} (hk : 1 ≤ k)
    {ℱ : Fin 2 → Finset (Finset (Fin n))} (hsz : ∀ i, (ℱ i : Set (Finset (Fin n))).Sized k)
    (hub : IsUnionBounded (k * (1 + 1) - 1) ℱ) :
    Set.CrossIntersecting (ℱ 0 : Set (Finset (Fin n))) (ℱ 1 : Set (Finset (Fin n))) := by
  intro A hA B hB hdisj
  let F : Fin 2 → Finset (Fin n) := fun i ↦ if i = 0 then A else B
  have hmem : ∀ i, F i ∈ ℱ i := fun i ↦ by fin_cases i <;> simpa [F]
  have hle := (isUnionBounded_iff.mp hub) F hmem
  have hunion : univ.biUnion F = A ∪ B := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_union, F]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (by simpa using hi)
      · exact Or.inr (by simpa using hi)
    · rintro (hx | hx)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩
  rw [hunion, card_union_of_disjoint hdisj, hsz 0 hA, hsz 1 hB] at hle
  omega

private lemma isUnionBounded_init_of_not_exists_pairwise_disjoint {n k s : ℕ} (hk : 1 ≤ k)
    {ℱ : Fin (s + 1) → Finset (Finset (Fin n))} (hsz : ∀ i, (ℱ i : Set (Finset (Fin n))).Sized k)
    (hno : ¬ ∃ F : Fin s → Finset (Fin n),
      (∀ i, F i ∈ ℱ i.castSucc) ∧ Pairwise fun i j ↦ Disjoint (F i) (F j)) :
    IsUnionBounded (k * s - 1) (fun i : Fin s ↦ ℱ i.castSucc) := by
  rw [isUnionBounded_iff]
  intro F hF
  have hnd : ¬ Pairwise fun i j ↦ Disjoint (F i) (F j) := fun hpd ↦ hno ⟨F, hF, hpd⟩
  have hle := card_biUnion_le_of_not_pairwise_disjoint hk (fun i ↦ hsz i.castSucc (hF i)) hnd
  simpa [Fintype.card_fin] using hle

private lemma card_last_le_of_exists_pairwise_disjoint_init {n k s : ℕ} (hk : 1 ≤ k)
    {ℱ : Fin (s + 1) → Finset (Finset (Fin n))}
    (hsz : ∀ i, (ℱ i : Set (Finset (Fin n))).Sized k)
    (hub : IsUnionBounded (k * (s + 1) - 1) ℱ)
    (hex : ∃ F : Fin s → Finset (Fin n),
      (∀ i, F i ∈ ℱ i.castSucc) ∧ Pairwise fun i j ↦ Disjoint (F i) (F j)) :
    #(ℱ (Fin.last s)) ≤ (k * s) * (n - 1).choose (k - 1) := by
  obtain ⟨F, hFin, hFdisj⟩ := hex
  let U : Finset (Fin n) := univ.biUnion F
  have hU_card : #U = k * s := by
    rw [show U = univ.biUnion F from rfl, card_biUnion (fun i _ j _ hij ↦ hFdisj hij)]
    calc ∑ i : Fin s, #(F i) = ∑ _i : Fin s, k :=
          sum_congr rfl fun i _ ↦ hsz i.castSucc (hFin i)
      _ = s * k := by simp
      _ = k * s := mul_comm s k
  have hnd : ∀ A ∈ ℱ (Fin.last s), ¬ Disjoint A U := by
    intro A hA hdisj
    let G : Fin (s + 1) → Finset (Fin n) := Fin.lastCases A F
    have hGin : ∀ i, G i ∈ ℱ i := fun i ↦ by
      induction i using Fin.lastCases with
      | last => simpa [G] using hA
      | cast j => simpa [G] using hFin j
    have hle := (isUnionBounded_iff.mp hub) G hGin
    have hunion : univ.biUnion G = U ∪ A := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and, mem_union, U]
      constructor
      · rintro ⟨i, hxi⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr (by simpa [G] using hxi)
        | cast j => exact Or.inl ⟨j, by simpa [G] using hxi⟩
      · rintro (⟨j, hxj⟩ | hxA)
        · exact ⟨j.castSucc, by simpa [G] using hxj⟩
        · exact ⟨Fin.last s, by simpa [G] using hxA⟩
    rw [hunion, card_union_of_disjoint hdisj.symm, hU_card, hsz (Fin.last s) hA] at hle
    have hmul : k * (s + 1) = k * s + k := by ring
    omega
  have hbound := card_le_mul_choose_pred_of_not_disjoint hk (le_of_eq hU_card)
    (hsz (Fin.last s)) hnd
  simpa [Fintype.card_fin] using hbound

private lemma mul_choose_eq_choose_pred {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    k * n.choose k = n * (n - 1).choose (k - 1) := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at h
  linarith [h]

end Helpers

/-! ### 3. Section 4 Product Proposition (Pyber base case and `s`-induction) -/

section ProductProposition

private lemma card_pair_filter_powersetCard {n k : ℕ} (hk : 2 ≤ k) {p q : Fin n} (hpq : p ≠ q) :
    #{C ∈ (univ : Finset (Fin n)).powersetCard k | p ∈ C ∧ q ∈ C} = (n - 2).choose (k - 2) := by
  let S := ((univ.erase p).erase q).powersetCard (k - 2)
  have hbij : #{C ∈ (univ : Finset (Fin n)).powersetCard k | p ∈ C ∧ q ∈ C} = #S := by
    refine card_nbij' (fun C ↦ (C.erase p).erase q) (fun D ↦ insert p (insert q D))
      ?_ ?_ ?_ ?_
    · intro C hC
      rw [mem_coe, mem_filter, mem_powersetCard] at hC
      rcases hC with ⟨⟨_, hCcard⟩, hpC, hqC⟩
      rw [mem_coe, mem_powersetCard]
      refine ⟨fun x hx ↦ mem_erase.mpr ⟨(mem_erase.mp hx).1,
        mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hx)).1, mem_univ x⟩⟩, ?_⟩
      have hq_er : q ∈ C.erase p := mem_erase.mpr ⟨hpq.symm, hqC⟩
      rw [card_erase_of_mem hq_er, card_erase_of_mem hpC, hCcard]
      omega
    · intro D hD
      rw [mem_coe, mem_powersetCard] at hD
      have hpD : p ∉ D := fun hp ↦ (mem_erase.mp (mem_of_mem_erase (hD.1 hp))).1 rfl
      have hqD : q ∉ D := fun hq ↦ (mem_erase.mp (hD.1 hq)).1 rfl
      have hp_ins : p ∉ insert q D := fun h ↦ by
        rcases mem_insert.mp h with rfl | hp
        · exact hpq rfl
        · exact hpD hp
      rw [mem_coe, mem_filter, mem_powersetCard, card_insert_of_notMem hp_ins,
        card_insert_of_notMem hqD, hD.2]
      refine ⟨⟨subset_univ _, by omega⟩, mem_insert_self _ _,
        mem_insert_of_mem (mem_insert_self _ _)⟩
    · intro C hC
      rw [mem_coe, mem_filter] at hC
      dsimp only
      ext x
      simp only [mem_insert, mem_erase]
      by_cases hxp : x = p <;> by_cases hxq : x = q <;> simp [hxp, hxq, hC.2.1, hC.2.2]
    · intro D hD
      rw [mem_coe, mem_powersetCard] at hD
      have hpD : p ∉ D := fun hp ↦ (mem_erase.mp (mem_of_mem_erase (hD.1 hp))).1 rfl
      have hqD : q ∉ D := fun hq ↦ (mem_erase.mp (hD.1 hq)).1 rfl
      have hp_ins : p ∉ insert q D := fun h ↦ by
        rcases mem_insert.mp h with rfl | hp
        · exact hpq rfl
        · exact hpD hp
      dsimp only
      rw [erase_insert hp_ins, erase_insert hqD]
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, mem_univ q⟩),
    card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin, Nat.sub_sub]

private lemma card_le_sq_mul_choose_sub_two_of_cross_pair {n k : ℕ} (hk : 2 ≤ k)
    {𝒜 ℬ : Finset (Finset (Fin n))} (hℬ : (ℬ : Set (Finset (Fin n))).Sized k)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n))))
    {A₀ B₀ : Finset (Fin n)} (hA₀ : A₀ ∈ 𝒜) (hB₀ : B₀ ∈ 𝒜)
    (hA₀_card : #A₀ = k) (hB₀_card : #B₀ = k) (hdisj : Disjoint A₀ B₀) :
    #ℬ ≤ k ^ 2 * (n - 2).choose (k - 2) := by
  let box := A₀ ×ˢ B₀
  have hsub : ℬ ⊆ box.biUnion fun p ↦
      {C ∈ (univ : Finset (Fin n)).powersetCard k | p.1 ∈ C ∧ p.2 ∈ C} := by
    intro C hC
    obtain ⟨x, hxA, hxC⟩ := not_disjoint_iff.mp (hcross hA₀ hC)
    obtain ⟨y, hyB, hyC⟩ := not_disjoint_iff.mp (hcross hB₀ hC)
    exact mem_biUnion.mpr ⟨(x, y), mem_product.mpr ⟨hxA, hyB⟩,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ C, hℬ hC⟩, hxC, hyC⟩⟩
  have hterm : ∀ p ∈ box,
      #{C ∈ (univ : Finset (Fin n)).powersetCard k | p.1 ∈ C ∧ p.2 ∈ C} =
        (n - 2).choose (k - 2) := by
    intro p hp
    rcases mem_product.mp hp with ⟨hp1, hp2⟩
    have hne : p.1 ≠ p.2 := fun h ↦ disjoint_left.mp hdisj hp1 (h ▸ hp2)
    exact card_pair_filter_powersetCard hk hne
  calc #ℬ ≤ #(box.biUnion fun p ↦
        {C ∈ (univ : Finset (Fin n)).powersetCard k | p.1 ∈ C ∧ p.2 ∈ C}) := card_le_card hsub
    _ ≤ ∑ p ∈ box, #{C ∈ (univ : Finset (Fin n)).powersetCard k | p.1 ∈ C ∧ p.2 ∈ C} :=
        card_biUnion_le
    _ = ∑ _p ∈ box, (n - 2).choose (k - 2) := sum_congr rfl hterm
    _ = #box * (n - 2).choose (k - 2) := by simp
    _ = k ^ 2 * (n - 2).choose (k - 2) := by
        rw [card_product, hA₀_card, hB₀_card, sq]

private lemma prod_card_le_s_one_of_not_intersecting {n k : ℕ} (hk : 1 ≤ k)
    (hn : max (2 * k) (k ^ 3 * (k - 1) + 1) ≤ n) {𝒜 ℬ : Finset (Finset (Fin n))}
    (hℬne : ℬ.Nonempty) (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized k)
    (hℬ : (ℬ : Set (Finset (Fin n))).Sized k)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n))))
    (hnot : ¬ (𝒜 : Set (Finset (Fin n))).Intersecting) :
    #𝒜 * #ℬ ≤ ((n - 1).choose (k - 1)) ^ 2 := by
  simp only [Set.Intersecting, not_forall, not_not, mem_coe] at hnot
  obtain ⟨A₀, hA₀, B₀, hB₀, hdisj⟩ := hnot
  obtain ⟨C₀, hC₀⟩ := hℬne
  by_cases hk1 : k = 1
  · exfalso
    obtain ⟨c, rfl⟩ := card_eq_one.mp (hk1 ▸ hℬ hC₀)
    obtain ⟨x, hxA, hxC⟩ := not_disjoint_iff.mp (hcross hA₀ hC₀)
    obtain ⟨y, hyB, hyC⟩ := not_disjoint_iff.mp (hcross hB₀ hC₀)
    rw [mem_singleton] at hxC hyC
    exact disjoint_left.mp hdisj (hxC ▸ hxA) (hyC ▸ hyB)
  · have hk2 : 2 ≤ k := by omega
    have hn2 : 2 ≤ n := (le_trans (by omega : 2 ≤ 2 * k) (le_max_left _ _)).trans hn
    have hnd𝒜 : ∀ A ∈ 𝒜, ¬ Disjoint A C₀ := fun A hA ↦ hcross hA hC₀
    have h𝒜le : #𝒜 ≤ k * (n - 1).choose (k - 1) := by
      simpa [Fintype.card_fin] using
        card_le_mul_choose_pred_of_not_disjoint hk (le_of_eq (hℬ hC₀)) h𝒜 hnd𝒜
    have hℬle : #ℬ ≤ k ^ 2 * (n - 2).choose (k - 2) :=
      card_le_sq_mul_choose_sub_two_of_cross_pair hk2 hℬ hcross hA₀ hB₀ (h𝒜 hA₀) (h𝒜 hB₀) hdisj
    have hpow_le : k ^ 3 * (n - 2).choose (k - 2) ≤ (n - 1).choose (k - 1) := by
      have hk1pos : 0 < k - 1 := by omega
      have hmul : (n - 1) * (n - 2).choose (k - 2) = (n - 1).choose (k - 1) * (k - 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
        have h1 : n - 2 + 1 = n - 1 := by omega
        have h2 : k - 2 + 1 = k - 1 := by omega
        rwa [h1, h2] at h
      have hthr : k ^ 3 * (k - 1) ≤ n - 1 := by
        have := (le_max_right (2 * k) (k ^ 3 * (k - 1) + 1)).trans hn
        omega
      refine Nat.le_of_mul_le_mul_right ?_ hk1pos
      calc (k ^ 3 * (n - 2).choose (k - 2)) * (k - 1)
          = (k ^ 3 * (k - 1)) * (n - 2).choose (k - 2) := by ring
        _ ≤ (n - 1) * (n - 2).choose (k - 2) := Nat.mul_le_mul_right _ hthr
        _ = (n - 1).choose (k - 1) * (k - 1) := hmul
    calc #𝒜 * #ℬ
        ≤ (k * (n - 1).choose (k - 1)) * (k ^ 2 * (n - 2).choose (k - 2)) :=
          Nat.mul_le_mul h𝒜le hℬle
      _ = (k ^ 3 * (n - 2).choose (k - 2)) * (n - 1).choose (k - 1) := by ring
      _ ≤ (n - 1).choose (k - 1) * (n - 1).choose (k - 1) := Nat.mul_le_mul_right _ hpow_le
      _ = ((n - 1).choose (k - 1)) ^ 2 := (sq _).symm

private lemma prod_card_le_s_one {n k : ℕ} (hk : 1 ≤ k)
    (hn : max (2 * k) (k ^ 3 * (k - 1) + 1) ≤ n) {ℱ : Fin 2 → Finset (Finset (Fin n))}
    (hne : ∀ i, (ℱ i).Nonempty) (hsz : ∀ i, (ℱ i : Set (Finset (Fin n))).Sized k)
    (hub : IsUnionBounded (k * (1 + 1) - 1) ℱ) :
    ∏ i : Fin 2, #(ℱ i) ≤ ((n - 1).choose (k - 1)) ^ 2 := by
  rw [Fin.prod_univ_two]
  have hcross := crossIntersecting_of_isUnionBounded_finTwo hk hsz hub
  by_cases hint0 : (ℱ 0 : Set (Finset (Fin n))).Intersecting
  · by_cases hint1 : (ℱ 1 : Set (Finset (Fin n))).Intersecting
    · have h2k : 2 * k ≤ Fintype.card (Fin n) := by
        simpa [Fintype.card_fin] using (le_max_left _ _).trans hn
      have h0 : #(ℱ 0) ≤ (n - 1).choose (k - 1) := by
        have h := min_card_le_choose_pred_of_sized_crossIntersecting hk h2k (hsz 0) (hsz 0)
          (by intro _ hA _ hB; exact hint0 hA hB)
        rwa [min_self, Fintype.card_fin] at h
      have h1 : #(ℱ 1) ≤ (n - 1).choose (k - 1) := by
        have h := min_card_le_choose_pred_of_sized_crossIntersecting hk h2k (hsz 1) (hsz 1)
          (by intro _ hA _ hB; exact hint1 hA hB)
        rwa [min_self, Fintype.card_fin] at h
      calc #(ℱ 0) * #(ℱ 1) ≤ (n - 1).choose (k - 1) * (n - 1).choose (k - 1) :=
            Nat.mul_le_mul h0 h1
        _ = ((n - 1).choose (k - 1)) ^ 2 := (sq _).symm
    · rw [mul_comm]
      exact prod_card_le_s_one_of_not_intersecting hk hn (hne 0) (hsz 1) (hsz 0) hcross.symm hint1
  · exact prod_card_le_s_one_of_not_intersecting hk hn (hne 1) (hsz 0) (hsz 1) hcross hint0

private def prodThreshold (k : ℕ) : ℕ → ℕ
  | 0 => max (2 * k) (k ^ 3 * (k - 1) + 1)
  | m + 1 => max (prodThreshold k m) (k * (k * (m + 2)) ^ 3 + 1)

private lemma prod_card_le_of_isUnionBounded_aux (k : ℕ) (hk : 1 ≤ k) :
    ∀ m n : ℕ, prodThreshold k m ≤ n →
      ∀ ℱ : Fin (m + 2) → Finset (Finset (Fin n)),
        (∀ i, (ℱ i).Nonempty) →
        (∀ i, (ℱ i : Set (Finset (Fin n))).Sized k) →
        IsUnionBounded (k * (m + 2) - 1) ℱ →
        ∏ i : Fin (m + 2), #(ℱ i) ≤ ((n - 1).choose (k - 1)) ^ 2 * (n.choose k) ^ m
  | 0, n, hn, ℱ, hne, hsz, hub => by
    simpa [prodThreshold] using prod_card_le_s_one hk hn hne hsz hub
  | m + 1, n, hn, ℱ, hne, hsz, hub => by
    have hn_prev : prodThreshold k m ≤ n := (le_max_left _ _).trans hn
    have hn_cur : k * (k * (m + 2)) ^ 3 + 1 ≤ n := (le_max_right _ _).trans hn
    obtain ⟨σ, hσ⟩ := exists_perm_last_max_card ℱ
    let ℱ' : Fin (m + 3) → Finset (Finset (Fin n)) := fun i ↦ ℱ (σ i)
    have hne' : ∀ i, (ℱ' i).Nonempty := fun i ↦ hne (σ i)
    have hsz' : ∀ i, (ℱ' i : Set (Finset (Fin n))).Sized k := fun i ↦ hsz (σ i)
    have hub' : IsUnionBounded (k * (m + 3) - 1) ℱ' :=
      (isUnionBounded_comp_equiv σ).mpr hub
    have hprod_eq : ∏ i : Fin (m + 3), #(ℱ' i) = ∏ i : Fin (m + 3), #(ℱ i) :=
      Fintype.prod_equiv σ _ (fun i ↦ #(ℱ i)) fun _ ↦ rfl
    rw [← hprod_eq]
    by_cases hex : ∃ F : Fin (m + 2) → Finset (Fin n),
        (∀ i, F i ∈ ℱ' i.castSucc) ∧ Pairwise fun i j ↦ Disjoint (F i) (F j)
    · have hlast_le := card_last_le_of_exists_pairwise_disjoint_init hk hsz' hub' hex
      have hpos_ks : 1 ≤ k * (m + 2) := Nat.mul_pos hk (by omega)
      have hpos_n : 1 ≤ n := by omega
      have hchoose_le : (k * (m + 2)) ^ 3 * (n - 1).choose (k - 1) ≤ n.choose k := by
        refine Nat.le_of_mul_le_mul_left ?_ hk
        calc k * ((k * (m + 2)) ^ 3 * (n - 1).choose (k - 1))
            = (k * (k * (m + 2)) ^ 3) * (n - 1).choose (k - 1) := by ring
          _ ≤ n * (n - 1).choose (k - 1) := Nat.mul_le_mul_right _ (by omega)
          _ = k * n.choose k := (mul_choose_eq_choose_pred hk hpos_n).symm
      have hexp_le : m + 3 ≤ 3 * (m + 1) := by omega
      have hpow_le : (k * (m + 2)) ^ (m + 3) ≤ ((k * (m + 2)) ^ 3) ^ (m + 1) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right hpos_ks hexp_le
      have hpow_split :
          ((k * (m + 2)) * (n - 1).choose (k - 1)) ^ (m + 3) =
            ((n - 1).choose (k - 1)) ^ 2 *
              ((k * (m + 2)) ^ (m + 3) * ((n - 1).choose (k - 1)) ^ (m + 1)) := by
        rw [mul_pow, show m + 3 = 2 + (m + 1) by omega, pow_add _ 2 (m + 1)]
        ring
      calc ∏ i : Fin (m + 3), #(ℱ' i)
          ≤ ∏ _i : Fin (m + 3), #(ℱ' (Fin.last (m + 2))) :=
            prod_le_prod fun i _ ↦ hσ i
        _ = (#(ℱ' (Fin.last (m + 2)))) ^ (m + 3) := by simp
        _ ≤ ((k * (m + 2)) * (n - 1).choose (k - 1)) ^ (m + 3) :=
            Nat.pow_le_pow_left hlast_le (m + 3)
        _ = ((n - 1).choose (k - 1)) ^ 2 *
              ((k * (m + 2)) ^ (m + 3) * ((n - 1).choose (k - 1)) ^ (m + 1)) := hpow_split
        _ ≤ ((n - 1).choose (k - 1)) ^ 2 *
              (((k * (m + 2)) ^ 3) ^ (m + 1) * ((n - 1).choose (k - 1)) ^ (m + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
        _ = ((n - 1).choose (k - 1)) ^ 2 *
              ((k * (m + 2)) ^ 3 * (n - 1).choose (k - 1)) ^ (m + 1) := by rw [← mul_pow]
        _ ≤ ((n - 1).choose (k - 1)) ^ 2 * (n.choose k) ^ (m + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hchoose_le (m + 1))
    · have hub_init := isUnionBounded_init_of_not_exists_pairwise_disjoint hk hsz' hex
      have hih := prod_card_le_of_isUnionBounded_aux k hk m n hn_prev
        (fun i ↦ ℱ' i.castSucc) (fun i ↦ hne' i.castSucc) (fun i ↦ hsz' i.castSucc) hub_init
      have hlast_le : #(ℱ' (Fin.last (m + 2))) ≤ n.choose k := by
        simpa [Fintype.card_fin] using (hsz' (Fin.last (m + 2))).card_le
      rw [Fin.prod_univ_castSucc]
      calc (∏ i : Fin (m + 2), #(ℱ' i.castSucc)) * #(ℱ' (Fin.last (m + 2)))
          ≤ (((n - 1).choose (k - 1)) ^ 2 * (n.choose k) ^ m) * n.choose k :=
            Nat.mul_le_mul hih hlast_le
        _ = ((n - 1).choose (k - 1)) ^ 2 * (n.choose k) ^ (m + 1) := by
            rw [mul_assoc, ← pow_succ]

/-- **Product bound for `U(s + 1, k * (s + 1) - 1)` (`Fin n`)**: for `1 ≤ k` and `1 ≤ s`,
there exists `n₀` such that for every `n ≥ n₀`, any tuple of `s + 1` nonempty `k`-uniform families
`ℱ 0, ..., ℱ s` on `Fin n` satisfying `U(s + 1, k * (s + 1) - 1)` satisfies
`∏ i, #(ℱ i) ≤ ((n - 1).choose (k - 1)) ^ 2 * (n.choose k) ^ (s - 1)`. -/
theorem prod_card_le_of_isUnionBounded_fin {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ ℱ : Fin (s + 1) → Finset (Finset (Fin n)),
        (∀ i, (ℱ i).Nonempty) →
        (∀ i, (ℱ i : Set (Finset (Fin n))).Sized k) →
        IsUnionBounded (k * (s + 1) - 1) ℱ →
        ∏ i : Fin (s + 1), #(ℱ i) ≤ ((n - 1).choose (k - 1)) ^ 2 * (n.choose k) ^ (s - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  refine ⟨prodThreshold k m, fun n hn ℱ hne hsz hub ↦ ?_⟩
  simpa using prod_card_le_of_isUnionBounded_aux k hk m n hn ℱ hne hsz hub

/-- Arbitrary finite ground-type version of `prod_card_le_of_isUnionBounded_fin`. -/
theorem prod_card_le_of_isUnionBounded {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ∃ n₀ : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α], n₀ ≤ Fintype.card α →
      ∀ ℱ : Fin (s + 1) → Finset (Finset α),
        (∀ i, (ℱ i).Nonempty) →
        (∀ i, (ℱ i : Set (Finset α)).Sized k) →
        IsUnionBounded (k * (s + 1) - 1) ℱ →
        ∏ i : Fin (s + 1), #(ℱ i) ≤
          ((Fintype.card α - 1).choose (k - 1)) ^ 2 * ((Fintype.card α).choose k) ^ (s - 1) := by
  obtain ⟨n₀, hn₀⟩ := prod_card_le_of_isUnionBounded_fin hk hs
  refine ⟨n₀, fun {α} _ _ hn ℱ hne hsz hub ↦ ?_⟩
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  obtain ⟨hne', hsz', hcard⟩ := map_equiv_family_props e hne hsz
  have hres := hn₀ (Fintype.card α) hn _ hne' hsz' ((isUnionBounded_image_equiv e).mpr hub)
  simpa only [hcard] using hres

/-- Extremal product witness for `U(s + 1, k * (s + 1) - 1)`: taking
`ℱ 0 = ℱ 1 = starFamily x₀ k` and `ℱ i = univ.powersetCard k` for `2 ≤ i` yields nonempty
`k`-uniform families satisfying `IsUnionBounded (k * (s + 1) - 1)` whose cardinality product equals
`((Fintype.card α - 1).choose (k - 1)) ^ 2 * ((Fintype.card α).choose k) ^ (s - 1)`. -/
theorem prod_card_extremal_eq_of_isUnionBounded {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : α) {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hkn : k ≤ Fintype.card α) :
    let ℱ : Fin (s + 1) → Finset (Finset α) :=
      fun i ↦ if i.val ≤ 1 then starFamily x₀ k else univ.powersetCard k
    (∀ i, (ℱ i).Nonempty) ∧
      (∀ i, (ℱ i : Set (Finset α)).Sized k) ∧
      IsUnionBounded (k * (s + 1) - 1) ℱ ∧
      ∏ i : Fin (s + 1), #(ℱ i) =
        ((Fintype.card α - 1).choose (k - 1)) ^ 2 * ((Fintype.card α).choose k) ^ (s - 1) := by
  dsimp only
  let ℱ : Fin (s + 1) → Finset (Finset α) :=
    fun i ↦ if i.val ≤ 1 then starFamily x₀ k else univ.powersetCard k
  let i₀ : Fin (s + 1) := 0
  let i₁ : Fin (s + 1) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
  have hstar_card : #(starFamily x₀ k) = (Fintype.card α - 1).choose (k - 1) :=
    card_starFamily x₀ hk
  have hstar_ne : (starFamily x₀ k).Nonempty := by
    refine card_pos.mp ?_
    rw [hstar_card]
    exact Nat.choose_pos (by omega)
  have hfull_card : #((univ : Finset α).powersetCard k) = (Fintype.card α).choose k := by
    rw [card_powersetCard, card_univ]
  have hfull_ne : ((univ : Finset α).powersetCard k).Nonempty := by
    refine card_pos.mp ?_
    rw [hfull_card]
    exact Nat.choose_pos hkn
  have hne : ∀ i, (ℱ i).Nonempty := fun i ↦ by
    dsimp only [ℱ]
    split_ifs <;> assumption
  have hsz : ∀ i, (ℱ i : Set (Finset α)).Sized k := fun i ↦ by
    dsimp only [ℱ]
    split_ifs
    · exact sized_starFamily x₀ k
    · exact Set.sized_powersetCard univ k
  have hub : IsUnionBounded (k * (s + 1) - 1) ℱ := by
    rw [isUnionBounded_iff]
    intro F hF
    have hF0 : F i₀ ∈ starFamily x₀ k := by simpa [ℱ, i₀] using hF i₀
    have hF1 : F i₁ ∈ starFamily x₀ k := by simpa [ℱ, i₁] using hF i₁
    have hnd : ¬ Disjoint (F i₀) (F i₁) :=
      not_disjoint_iff.mpr ⟨x₀, (mem_starFamily.mp hF0).2, (mem_starFamily.mp hF1).2⟩
    have hle := card_biUnion_le_of_not_disjoint_pair hk (fun i ↦ hsz i (hF i)) hi₀₁ hnd
    simpa [Fintype.card_fin] using hle
  refine ⟨hne, hsz, hub, ?_⟩
  obtain ⟨huniv, hi₀_mem_not, hi₁_mem_not, hrest_card⟩ := univ_eq_insert_insert_erase hi₀₁
  let rest : Finset (Fin (s + 1)) := (univ.erase i₀).erase i₁
  rw [Fintype.card_fin] at hrest_card
  have hrest_mem : ∀ i ∈ rest, ¬ i.val ≤ 1 := fun i hi ↦ by
    have h1 := mem_erase.mp hi
    have h2 := mem_erase.mp h1.2
    have hne0 : i.val ≠ 0 := fun h ↦ h2.1 (Fin.ext h)
    have hne1 : i.val ≠ 1 := fun h ↦ h1.1 (Fin.ext h)
    omega
  rw [huniv, prod_insert hi₀_mem_not, prod_insert hi₁_mem_not]
  have h0_eq : #(ℱ i₀) = (Fintype.card α - 1).choose (k - 1) := by simpa [ℱ, i₀] using hstar_card
  have h1_eq : #(ℱ i₁) = (Fintype.card α - 1).choose (k - 1) := by simpa [ℱ, i₁] using hstar_card
  have hrest_eq : ∏ i ∈ rest, #(ℱ i) = ((Fintype.card α).choose k) ^ (s - 1) := by
    calc ∏ i ∈ rest, #(ℱ i)
        = ∏ _i ∈ rest, (Fintype.card α).choose k := by
          refine prod_congr rfl fun i hi ↦ ?_
          dsimp only [ℱ]
          split_ifs with h_le
          · exact (hrest_mem i hi h_le).elim
          · exact hfull_card
      _ = ((Fintype.card α).choose k) ^ #rest := by simp
      _ = ((Fintype.card α).choose k) ^ (s - 1) := by
          rw [hrest_card, show s + 1 - 2 = s - 1 by omega]
  rw [h0_eq, h1_eq, hrest_eq]
  ring

end ProductProposition

/-! ### 4. Section 4 Sum Proposition and strict clique separation -/

section SumProposition

private def sumThreshold (k : ℕ) : ℕ → ℕ
  | 0 => 2 * k
  | m + 1 => max (sumThreshold k m) (k * (m + 3) * (k * (m + 2)) + 2 * k)

private lemma two_mul_le_sumThreshold (k : ℕ) : ∀ m : ℕ, 2 * k ≤ sumThreshold k m
  | 0 => le_rfl
  | m + 1 => (two_mul_le_sumThreshold k m).trans (le_max_left _ _)

private lemma sum_card_le_of_isUnionBounded_aux (k : ℕ) (hk : 1 ≤ k) :
    ∀ m n : ℕ, sumThreshold k m ≤ n →
      ∀ ℱ : Fin (m + 2) → Finset (Finset (Fin n)),
        (∀ i, (ℱ i).Nonempty) →
        (∀ i, (ℱ i : Set (Finset (Fin n))).Sized k) →
        IsUnionBounded (k * (m + 2) - 1) ℱ →
        ∑ i : Fin (m + 2), #(ℱ i) ≤ 1 + (m + 1) * n.choose k - (n - k).choose k
  | 0, n, hn, ℱ, hne, hsz, hub => by
    have h2k : 2 * k ≤ n := by simpa [sumThreshold] using hn
    have hcross := crossIntersecting_of_isUnionBounded_finTwo hk hsz hub
    have hhm := card_add_card_le_of_sized_crossIntersecting_fin hk h2k
      (hne 0) (hne 1) (hsz 0) (hsz 1) hcross
    have hle_ch : (n - k).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n k)
    rw [Fin.sum_univ_two]
    omega
  | m + 1, n, hn, ℱ, hne, hsz, hub => by
    have hn_prev : sumThreshold k m ≤ n := (le_max_left _ _).trans hn
    have hn_cur : k * (m + 3) * (k * (m + 2)) + 2 * k ≤ n := (le_max_right _ _).trans hn
    obtain ⟨σ, hσ⟩ := exists_perm_last_max_card ℱ
    let ℱ' : Fin (m + 3) → Finset (Finset (Fin n)) := fun i ↦ ℱ (σ i)
    have hne' : ∀ i, (ℱ' i).Nonempty := fun i ↦ hne (σ i)
    have hsz' : ∀ i, (ℱ' i : Set (Finset (Fin n))).Sized k := fun i ↦ hsz (σ i)
    have hub' : IsUnionBounded (k * (m + 3) - 1) ℱ' :=
      (isUnionBounded_comp_equiv σ).mpr hub
    have hsum_eq : ∑ i : Fin (m + 3), #(ℱ' i) = ∑ i : Fin (m + 3), #(ℱ i) :=
      Fintype.sum_equiv σ _ (fun i ↦ #(ℱ i)) fun _ ↦ rfl
    rw [← hsum_eq]
    have hle_ch : (n - k).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n k)
    by_cases hex : ∃ F : Fin (m + 2) → Finset (Fin n),
        (∀ i, F i ∈ ℱ' i.castSucc) ∧ Pairwise fun i j ↦ Disjoint (F i) (F j)
    · have hlast_le := card_last_le_of_exists_pairwise_disjoint_init hk hsz' hub' hex
      have hpos_n : 1 ≤ n := by
        have h2k : 2 * k ≤ n := (two_mul_le_sumThreshold k m).trans hn_prev
        omega
      have hle_choose : (m + 3) * (k * (m + 2)) * (n - 1).choose (k - 1) ≤ n.choose k := by
        refine Nat.le_of_mul_le_mul_left ?_ hk
        calc k * ((m + 3) * (k * (m + 2)) * (n - 1).choose (k - 1))
            = (k * (m + 3) * (k * (m + 2))) * (n - 1).choose (k - 1) := by ring
          _ ≤ n * (n - 1).choose (k - 1) := Nat.mul_le_mul_right _ (by omega)
          _ = k * n.choose k := (mul_choose_eq_choose_pred hk hpos_n).symm
      have hsum_le : ∑ i : Fin (m + 3), #(ℱ' i) ≤ n.choose k :=
        calc ∑ i : Fin (m + 3), #(ℱ' i)
            ≤ ∑ _i : Fin (m + 3), #(ℱ' (Fin.last (m + 2))) :=
              sum_le_sum fun i _ ↦ hσ i
          _ = (m + 3) * #(ℱ' (Fin.last (m + 2))) := by simp
          _ ≤ (m + 3) * ((k * (m + 2)) * (n - 1).choose (k - 1)) := Nat.mul_le_mul_left _ hlast_le
          _ = (m + 3) * (k * (m + 2)) * (n - 1).choose (k - 1) := by ring
          _ ≤ n.choose k := hle_choose
      have h2ch : 2 * n.choose k ≤ (m + 2) * n.choose k := Nat.mul_le_mul_right _ (by omega)
      rw [show m + 1 + 1 = m + 2 by omega]
      omega
    · have hub_init := isUnionBounded_init_of_not_exists_pairwise_disjoint hk hsz' hex
      have hih := sum_card_le_of_isUnionBounded_aux k hk m n hn_prev
        (fun i ↦ ℱ' i.castSucc) (fun i ↦ hne' i.castSucc) (fun i ↦ hsz' i.castSucc) hub_init
      have hlast_le : #(ℱ' (Fin.last (m + 2))) ≤ n.choose k := by
        simpa [Fintype.card_fin] using (hsz' (Fin.last (m + 2))).card_le
      have h1ch : n.choose k ≤ (m + 1) * n.choose k := Nat.le_mul_of_pos_left _ (by omega)
      have hmul_eq : (m + 1 + 1) * n.choose k = (m + 1) * n.choose k + n.choose k := by ring
      rw [Fin.sum_univ_castSucc]
      omega

/-- **Sum bound for `U(s + 1, k * (s + 1) - 1)` (`Fin n`)**: for `1 ≤ k` and `1 ≤ s`,
there exists `n₀` such that for every `n ≥ n₀`, any tuple of `s + 1` nonempty `k`-uniform families
`ℱ 0, ..., ℱ s` on `Fin n` satisfying `U(s + 1, k * (s + 1) - 1)` satisfies
`∑ i, #(ℱ i) ≤ 1 + s * n.choose k - (n - k).choose k`. -/
theorem sum_card_le_of_isUnionBounded_fin {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ ℱ : Fin (s + 1) → Finset (Finset (Fin n)),
        (∀ i, (ℱ i).Nonempty) →
        (∀ i, (ℱ i : Set (Finset (Fin n))).Sized k) →
        IsUnionBounded (k * (s + 1) - 1) ℱ →
        ∑ i : Fin (s + 1), #(ℱ i) ≤ 1 + s * n.choose k - (n - k).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  refine ⟨sumThreshold k m, fun n hn ℱ hne hsz hub ↦ ?_⟩
  simpa using sum_card_le_of_isUnionBounded_aux k hk m n hn ℱ hne hsz hub

/-- Arbitrary finite ground-type version of `sum_card_le_of_isUnionBounded_fin`. -/
theorem sum_card_le_of_isUnionBounded {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ∃ n₀ : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α], n₀ ≤ Fintype.card α →
      ∀ ℱ : Fin (s + 1) → Finset (Finset α),
        (∀ i, (ℱ i).Nonempty) →
        (∀ i, (ℱ i : Set (Finset α)).Sized k) →
        IsUnionBounded (k * (s + 1) - 1) ℱ →
        ∑ i : Fin (s + 1), #(ℱ i) ≤
          1 + s * (Fintype.card α).choose k - (Fintype.card α - k).choose k := by
  obtain ⟨n₀, hn₀⟩ := sum_card_le_of_isUnionBounded_fin hk hs
  refine ⟨n₀, fun {α} _ _ hn ℱ hne hsz hub ↦ ?_⟩
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  obtain ⟨hne', hsz', hcard⟩ := map_equiv_family_props e hne hsz
  have hres := hn₀ (Fintype.card α) hn _ hne' hsz' ((isUnionBounded_image_equiv e).mpr hub)
  simpa only [hcard] using hres

/-- Extremal sum witness for `U(s + 1, k * (s + 1) - 1)` on `Fin n`: taking
`ℱ 0 = {finInitialSegment n k}`,
`ℱ 1 = {A ∈ univ.powersetCard k | 1 ≤ #(A ∩ finInitialSegment n k)}`,
and `ℱ i = univ.powersetCard k` for `2 ≤ i` yields nonempty `k`-uniform families satisfying
`IsUnionBounded (k * (s + 1) - 1)` whose cardinality sum equals
`1 + s * n.choose k - (n - k).choose k`. -/
theorem sum_card_extremal_eq_of_isUnionBounded {n k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hkn : k ≤ n) :
    let ℱ : Fin (s + 1) → Finset (Finset (Fin n)) := fun i ↦
      if i.val = 0 then {finInitialSegment n k}
      else if i.val = 1 then
        {A ∈ (univ : Finset (Fin n)).powersetCard k |
          1 ≤ #(A ∩ finInitialSegment n k)}
      else (univ : Finset (Fin n)).powersetCard k
    (∀ i, (ℱ i).Nonempty) ∧
      (∀ i, (ℱ i : Set (Finset (Fin n))).Sized k) ∧
      IsUnionBounded (k * (s + 1) - 1) ℱ ∧
      ∑ i : Fin (s + 1), #(ℱ i) = 1 + s * n.choose k - (n - k).choose k := by
  dsimp only
  let E : Finset (Fin n) := finInitialSegment n k
  let S : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k
  let ℱ₁ : Finset (Finset (Fin n)) := {A ∈ S | 1 ≤ #(A ∩ E)}
  let ℱ : Fin (s + 1) → Finset (Finset (Fin n)) := fun i ↦
    if i.val = 0 then {E} else if i.val = 1 then ℱ₁ else S
  let i₀ : Fin (s + 1) := 0
  let i₁ : Fin (s + 1) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
  have hE_card : #E = k := card_finInitialSegment_of_le hkn
  have hE_mem_S : E ∈ S := mem_powersetCard.mpr ⟨subset_univ E, hE_card⟩
  have hℱ₁_ne : ℱ₁.Nonempty := ⟨E, mem_filter.mpr ⟨hE_mem_S, by rw [inter_self, hE_card]; exact hk⟩⟩
  have hS_ne : S.Nonempty := ⟨E, hE_mem_S⟩
  have hne : ∀ i, (ℱ i).Nonempty := fun i ↦ by
    dsimp only [ℱ]
    split_ifs
    · exact singleton_nonempty E
    · exact hℱ₁_ne
    · exact hS_ne
  have hsz : ∀ i, (ℱ i : Set (Finset (Fin n))).Sized k := fun i A hA ↦ by
    dsimp only [ℱ] at hA
    split_ifs at hA
    · rw [mem_coe, mem_singleton] at hA
      rw [hA, hE_card]
    · exact (mem_powersetCard.mp (mem_filter.mp hA).1).2
    · exact (mem_powersetCard.mp hA).2
  have hub : IsUnionBounded (k * (s + 1) - 1) ℱ := by
    rw [isUnionBounded_iff]
    intro F hF
    have hF0 : F i₀ = E := by simpa [ℱ, i₀] using hF i₀
    have hF1 : F i₁ ∈ ℱ₁ := by simpa [ℱ, i₁] using hF i₁
    have hpos : 0 < #(F i₀ ∩ F i₁) := by
      have h := (mem_filter.mp hF1).2
      rw [hF0, inter_comm]
      omega
    have hnd : ¬ Disjoint (F i₀) (F i₁) := not_disjoint_iff_nonempty_inter.mpr (card_pos.mp hpos)
    have hle := card_biUnion_le_of_not_disjoint_pair hk (fun i ↦ hsz i (hF i)) hi₀₁ hnd
    simpa [Fintype.card_fin] using hle
  refine ⟨hne, hsz, hub, ?_⟩
  have hS_card : #S = n.choose k := by
    rw [show S = (univ : Finset (Fin n)).powersetCard k from rfl, card_powersetCard,
      card_univ, Fintype.card_fin]
  have hle_ch : (n - k).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n k)
  have hdisj_filter : {A ∈ S | ¬ (1 ≤ #(A ∩ E))} = (univ \ E).powersetCard k := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_sdiff, S]
    constructor
    · rintro ⟨hA, hnot⟩
      refine ⟨disjoint_left.mpr fun x hxA hxE ↦ ?_, hA⟩
      have hpos : 0 < #(A ∩ E) := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxA, hxE⟩⟩
      omega
    · rintro ⟨hdisj, hA⟩
      refine ⟨hA, ?_⟩
      simp [disjoint_iff_inter_eq_empty.mp hdisj]
  have hℱ₁_card : #ℱ₁ = n.choose k - (n - k).choose k := by
    have hpart := card_filter_add_card_filter_not (s := S) (fun A ↦ 1 ≤ #(A ∩ E))
    rw [show {A ∈ S | 1 ≤ #(A ∩ E)} = ℱ₁ from rfl, hdisj_filter, card_powersetCard,
      card_sdiff_of_subset (subset_univ E), card_univ, Fintype.card_fin, hE_card, hS_card] at hpart
    omega
  obtain ⟨huniv, hi₀_mem_not, hi₁_mem_not, hrest_card⟩ := univ_eq_insert_insert_erase hi₀₁
  let rest : Finset (Fin (s + 1)) := (univ.erase i₀).erase i₁
  rw [Fintype.card_fin] at hrest_card
  have hrest_eq : ∑ i ∈ rest, #(ℱ i) = (s - 1) * n.choose k := by
    calc ∑ i ∈ rest, #(ℱ i) = ∑ _i ∈ rest, n.choose k := by
          refine sum_congr rfl fun i hi ↦ ?_
          have h1 := mem_erase.mp hi
          have h2 := mem_erase.mp h1.2
          have hne0 : i ≠ 0 := h2.1
          have hne1 : i.val ≠ 1 := fun h ↦ h1.1 (Fin.ext h)
          simp [ℱ, hne0, hne1, hS_card]
      _ = #rest * n.choose k := by simp
      _ = (s - 1) * n.choose k := by rw [hrest_card, show s + 1 - 2 = s - 1 by omega]
  have h0_eq : #(ℱ i₀) = 1 := by simp [ℱ, i₀]
  have h1_eq : #(ℱ i₁) = n.choose k - (n - k).choose k := by simp [ℱ, i₁, hℱ₁_card]
  have hsplit_s : s * n.choose k = n.choose k + (s - 1) * n.choose k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp only [Nat.add_sub_cancel]
    ring
  rw [huniv, sum_insert hi₀_mem_not, sum_insert hi₁_mem_not, h0_eq, h1_eq, hrest_eq]
  omega

/-- Strict separation inequality comparing the clique-sum bound against the sum bound:
whenever `1 ≤ s`, `1 ≤ ℓ < k`, and `n = k * s + ℓ`,
`(s + 1) * (k * s - 1).choose k < 1 + s * n.choose k - (n - k).choose k`. -/
theorem lt_one_add_mul_choose_sub_choose {k ℓ s : ℕ} (hs : 1 ≤ s) (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ < k) :
    let n := k * s + ℓ
    (s + 1) * (k * s - 1).choose k < 1 + s * n.choose k - (n - k).choose k := by
  dsimp only
  set n := k * s + ℓ
  set m := k * s
  have hk2 : 2 ≤ k := by omega
  have hm_ge : k ≤ m := Nat.le_mul_of_pos_right k hs
  have hmn : m + 1 ≤ n := by dsimp only [m, n]; omega
  have hsub_le : n - k ≤ m - 1 := by dsimp only [m, n]; omega
  have hle_left : (n - k).choose k ≤ (m - 1).choose k := Nat.choose_le_choose k hsub_le
  have hle_right : m + 1 ≤ n → (m + 1).choose k ≤ n.choose k := Nat.choose_le_choose k
  have hstep1 : (m - 1).choose k * m = m.choose k * (m - k) := by
    have h := Nat.choose_mul_succ_eq (m - 1) k
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
  have hstep2 : m.choose k * (m + 1) = (m + 1).choose k * (m + 1 - k) :=
    Nat.choose_mul_succ_eq m k
  have hchoose_id : (m - 1).choose k * (m * (m + 1)) =
      ((m + 1 - k) * (m - k)) * (m + 1).choose k := by
    calc (m - 1).choose k * (m * (m + 1))
        = ((m - 1).choose k * m) * (m + 1) := by ring
      _ = (m.choose k * (m - k)) * (m + 1) := by rw [hstep1]
      _ = (m.choose k * (m + 1)) * (m - k) := by ring
      _ = ((m + 1).choose k * (m + 1 - k)) * (m - k) := by rw [hstep2]
      _ = ((m + 1 - k) * (m - k)) * (m + 1).choose k := by ring
  have hmk_eq : m - k = k * (s - 1) := by
    have h : m = k + k * (s - 1) := by
      dsimp only [m]
      calc k * s = k * (1 + (s - 1)) := by rw [Nat.add_sub_cancel' hs]
        _ = k + k * (s - 1) := by ring
    omega
  have hmk1_eq : m + 1 - k = k * (s - 1) + 1 := by omega
  have hpoly : (s + 2) * ((m + 1 - k) * (m - k)) ≤ s * (m * (m + 1)) := by
    rw [hmk_eq, hmk1_eq]
    dsimp only [m]
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk2
    simp only [Nat.add_sub_cancel_right]
    have hid : (s' + 1) * ((k' + 2) * (s' + 1) * ((k' + 2) * (s' + 1) + 1)) =
        (s' + 1 + 2) * (((k' + 2) * s' + 1) * ((k' + 2) * s')) +
          ((k' + 2) * (3 * k' + 5) * s' + (k' + 2) ^ 2 + (k' + 2)) := by ring
    omega
  have hmul_pos : 0 < m * (m + 1) := Nat.mul_pos (by omega) (by omega)
  have hcmp : (s + 2) * (m - 1).choose k ≤ s * (m + 1).choose k := by
    refine Nat.le_of_mul_le_mul_right ?_ hmul_pos
    calc ((s + 2) * (m - 1).choose k) * (m * (m + 1))
        = (s + 2) * ((m - 1).choose k * (m * (m + 1))) := by ring
      _ = (s + 2) * (((m + 1 - k) * (m - k)) * (m + 1).choose k) := by rw [hchoose_id]
      _ = ((s + 2) * ((m + 1 - k) * (m - k))) * (m + 1).choose k := by ring
      _ ≤ (s * (m * (m + 1))) * (m + 1).choose k := Nat.mul_le_mul_right _ hpoly
      _ = (s * (m + 1).choose k) * (m * (m + 1)) := by ring
  have hbound : (s + 1) * (m - 1).choose k + (n - k).choose k ≤ s * n.choose k := by
    calc (s + 1) * (m - 1).choose k + (n - k).choose k
        ≤ (s + 1) * (m - 1).choose k + (m - 1).choose k := Nat.add_le_add_left hle_left _
      _ = (s + 2) * (m - 1).choose k := by ring
      _ ≤ s * (m + 1).choose k := hcmp
      _ ≤ s * n.choose k := Nat.mul_le_mul_left s (hle_right hmn)
  have hle_sub : (n - k).choose k ≤ s * n.choose k :=
    (Nat.choose_le_choose k (Nat.sub_le n k)).trans (Nat.le_mul_of_pos_left _ hs)
  omega

end SumProposition

/-! ### 5. Cross Erdős Matching Conjecture links -/

section CrossErdosMatching

private lemma isUnionBounded_const_of_setMatchingNum_le {α : Type*} [DecidableEq α]
    {k s : ℕ} (hk : 1 ≤ k) {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hm : setMatchingNum ℱ ≤ s) :
    IsUnionBounded (k * (s + 1) - 1) (fun _ : Fin (s + 1) ↦ ℱ) := by
  rw [isUnionBounded_iff]
  intro F hF
  by_cases hpd : Pairwise fun i j ↦ Disjoint (F i) (F j)
  · exfalso
    have hinj : Function.Injective F := fun i j hij ↦ by
      by_contra hne
      have hds := hpd hne
      dsimp only at hds
      rw [hij, disjoint_self, Finset.bot_eq_empty] at hds
      have h0 := hsz (hF j)
      rw [hds, card_empty] at h0
      omega
    have hM : IsSetMatching (univ.image F) ℱ := by
      rw [isSetMatching_iff]
      refine ⟨image_subset_iff.mpr fun i _ ↦ hF i, fun A hA B hB hAB ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := mem_image.mp hA
      obtain ⟨j, -, rfl⟩ := mem_image.mp hB
      exact hpd fun hij ↦ hAB (congrArg F hij)
    have hle := (setMatchingNum_le_iff.mp hm) (univ.image F) hM
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hle
    omega
  · have hle := card_biUnion_le_of_not_pairwise_disjoint hk (fun i ↦ hsz (hF i)) hpd
    simpa [Fintype.card_fin] using hle

/-- **Bounded-Union and Erdős Matching Equivalence**: for `1 ≤ k` and a `k`-uniform family
`ℱ : Finset (Finset α)`, the constant `(s + 1)`-tuple `fun _ : Fin (s + 1) ↦ ℱ` satisfies
`IsUnionBounded (k * (s + 1) - 1)` iff `ℱ` has no matching of size `s + 1`
(`setMatchingNum ℱ ≤ s`). -/
theorem isUnionBounded_const_iff_setMatchingNum_le {α : Type*} [DecidableEq α] {k s : ℕ}
    (hk : 1 ≤ k) {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) :
    IsUnionBounded (k * (s + 1) - 1) (fun _ : Fin (s + 1) ↦ ℱ) ↔ setMatchingNum ℱ ≤ s := by
  refine ⟨fun hub ↦ setMatchingNum_le_iff.mpr fun M hM ↦ ?_,
    isUnionBounded_const_of_setMatchingNum_le hk hsz⟩
  by_contra! hgt
  obtain ⟨N, hNsub, hNcard⟩ := exists_subset_card_eq (s := M) (by omega : s + 1 ≤ #M)
  have hN : IsSetMatching N ℱ := hM.subset hNsub
  let e : Fin (s + 1) ≃ N := (Fintype.equivFinOfCardEq (Fintype.card_coe N ▸ hNcard)).symm
  let F : Fin (s + 1) → Finset α := fun i ↦ (e i).1
  have hFin : ∀ i, F i ∈ ℱ := fun i ↦ hN.1 (e i).2
  have hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j) := fun i j hij ↦
    hN.2 (e i).2 (e j).2 fun heq ↦ hij (e.injective (Subtype.ext heq))
  have hunion : #(univ.biUnion F) = k * (s + 1) := by
    rw [card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
    calc ∑ i : Fin (s + 1), #(F i) = ∑ _i : Fin (s + 1), k :=
          sum_congr rfl fun i _ ↦ hsz (hFin i)
      _ = (s + 1) * k := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ = k * (s + 1) := mul_comm (s + 1) k
  have hle := (isUnionBounded_iff.mp hub) F hFin
  have hpos : 1 ≤ k * (s + 1) := Nat.mul_pos hk (Nat.succ_pos s)
  omega

/-- Constant-tuple specialization: `Finset.CrossErdosMatchingMinConjecture` implies the full
`Finset.ErdosMatchingConjecture`. -/
theorem erdosMatchingConjecture_of_crossErdosMatchingMinConjecture
    (h : CrossErdosMatchingMinConjecture) : ErdosMatchingConjecture := by
  intro n k s hk hs hn
  rw [erdosMatchingConjectureAt_iff hk hn]
  obtain ⟨ℱ, hsz, hm, hcard⟩ := exists_eq_erdosMatchingExtremal n k s
  rw [← hcard]
  by_cases hne : ℱ.Nonempty
  · have hub := (isUnionBounded_const_iff_setMatchingNum_le hk hsz).mpr hm
    obtain ⟨_, hi⟩ := h n k s hn (fun _ ↦ ℱ) (fun _ ↦ hne) (fun _ ↦ hsz) hub
    exact hi
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty]
    exact Nat.zero_le _

/-- Unconditional `s = 1` case of `Finset.CrossErdosMatchingMinConjecture`: whenever `k * 2 ≤ n`
and `ℱ : Fin 2 → Finset (Finset (Fin n))` are nonempty `k`-uniform families satisfying
`U(2, 2 * k - 1)`, at least one family has cardinality at most
`max (n.choose k - (n - 1).choose k) ((k * (1 + 1) - 1).choose k)`. -/
theorem crossErdosMatchingMinConjecture_one_right {n k : ℕ} (hn : k * (1 + 1) ≤ n)
    {ℱ : Fin (1 + 1) → Finset (Finset (Fin n))} (hne : ∀ i, (ℱ i).Nonempty)
    (hsz : ∀ i, (ℱ i : Set (Finset (Fin n))).Sized k)
    (hub : IsUnionBounded (k * (1 + 1) - 1) ℱ) :
    ∃ i : Fin (1 + 1),
      #(ℱ i) ≤ max (n.choose k - (n - 1).choose k) ((k * (1 + 1) - 1).choose k) := by
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨A, hA⟩ := hne 0
    have hsub : ℱ 0 ⊆ {∅} := fun B hB ↦ mem_singleton.mpr (card_eq_zero.mp (hsz 0 hB))
    have hle1 : #(ℱ 0) ≤ 1 := (card_le_card hsub).trans_eq (card_singleton _)
    refine ⟨0, hle1.trans (le_max_of_le_right ?_)⟩
    simp
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have h2k : 2 * k ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      linarith [hn]
    have hcross := crossIntersecting_of_isUnionBounded_finTwo hk hsz hub
    have hmin := min_card_le_choose_pred_of_sized_crossIntersecting hk h2k (hsz 0) (hsz 1) hcross
    rw [Fintype.card_fin] at hmin
    have hpascal : (n - 1).choose (k - 1) = n.choose k - (n - 1).choose k := by
      have hn1 : 1 ≤ n := by linarith [hn]
      have h := Nat.choose_eq_choose_pred_add hn1 hk
      omega
    rw [hpascal] at hmin
    rcases le_total #(ℱ 0) #(ℱ 1) with hle | hle
    · refine ⟨0, ?_⟩
      have h0 : #(ℱ 0) = min #(ℱ 0) #(ℱ 1) := (min_eq_left hle).symm
      exact h0 ▸ hmin.trans (le_max_left _ _)
    · refine ⟨1, ?_⟩
      have h1 : #(ℱ 1) = min #(ℱ 0) #(ℱ 1) := (min_eq_right hle).symm
      exact h1 ▸ hmin.trans (le_max_left _ _)

end CrossErdosMatching

/-! ### 6. Concrete Section 4 witnesses -/

section Witnesses

/-- Concrete witnesses on `Fin 5` and `Fin 3`:
1. The extremal product configuration `(starFamily 0 2, starFamily 0 2, univ.powersetCard 2)` on
   `Fin 5` satisfies `IsUnionBounded 5` and attains product `4 ^ 2 * 10 = 160`.
2. The extremal sum configuration on `Fin 5` satisfies `IsUnionBounded 5` and attains sum
   `1 + 2 * 5.choose 2 - 3.choose 2 = 18`, strictly exceeding the clique sum `3 * 3.choose 2 = 9`.
3. The full slice `fun _ : Fin 3 ↦ (univ : Finset (Fin 6)).powersetCard 2` fails
   `IsUnionBounded 5`.
4. At `(k, ℓ, s) = (2, 1, 1)` on `Fin 3`, the small-`s` cross-union bound holds and is attained by
   `fun _ ↦ {{0, 1}}`.
5. At `(n, k, s) = (5, 2, 1)`, `fun _ : Fin 2 ↦ starFamily (0 : Fin 5) 2` satisfies
   `IsUnionBounded 3` and attains `4 = max (5.choose 2 - 4.choose 2) (3.choose 2)`. -/
theorem exists_concluding_witnesses_fin_five :
    Nontrivial (Fin 5) ∧
      (let ℱ : Fin 3 → Finset (Finset (Fin 5)) :=
        fun i ↦ if i.val ≤ 1 then starFamily (0 : Fin 5) 2 else univ.powersetCard 2
      (∀ i, (ℱ i).Nonempty) ∧ (∀ i, (ℱ i : Set (Finset (Fin 5))).Sized 2) ∧
        IsUnionBounded 5 ℱ ∧ ∏ i : Fin 3, #(ℱ i) = 160) ∧
      (let 𝒢 : Fin 3 → Finset (Finset (Fin 5)) := fun i ↦
        if i.val = 0 then {finInitialSegment 5 2}
        else if i.val = 1 then
          {A ∈ (univ : Finset (Fin 5)).powersetCard 2 | 1 ≤ #(A ∩ finInitialSegment 5 2)}
        else (univ : Finset (Fin 5)).powersetCard 2
      (∀ i, (𝒢 i).Nonempty) ∧ (∀ i, (𝒢 i : Set (Finset (Fin 5))).Sized 2) ∧
        IsUnionBounded 5 𝒢 ∧ ∑ i : Fin 3, #(𝒢 i) = 18) ∧
      (2 + 1) * (2 * 2 - 1).choose 2 <
        1 + 2 * (2 * 2 + 1).choose 2 - (2 * 2 + 1 - 2).choose 2 ∧
      ¬ IsUnionBounded 5 (fun _ : Fin 3 ↦ (univ : Finset (Fin 6)).powersetCard 2) ∧
      (let ℋ : Fin 2 → Finset (Finset (Fin 3)) := fun _ ↦ {{0, 1}}
      (∀ i, (ℋ i).Nonempty) ∧ (∀ i, (ℋ i : Set (Finset (Fin 3))).Sized 2) ∧
        IsCrossUnion ℋ ∧
        ∑ i : Fin 2, #(ℋ i) =
          max ((1 + 1) * (2 * 1 + 1 - 1).choose 2)
            (1 + 1 * (2 * 1 + 1).choose 2 -
              ∑ i ∈ range (2 - 1 + 1),
                Nat.choose 2 i * (2 * 1 + 1 - 2).choose (2 - i))) ∧
      (let 𝒦 : Fin 2 → Finset (Finset (Fin 5)) := fun _ ↦ starFamily (0 : Fin 5) 2
      (∀ i, (𝒦 i).Nonempty) ∧ (∀ i, (𝒦 i : Set (Finset (Fin 5))).Sized 2) ∧
        IsUnionBounded (2 * (1 + 1) - 1) 𝒦 ∧
        ∀ i : Fin 2, #(𝒦 i) =
          max ((5 : ℕ).choose 2 - (5 - 1).choose 2) ((2 * (1 + 1) - 1).choose 2)) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hprod := prod_card_extremal_eq_of_isUnionBounded (0 : Fin 5) (k := 2) (s := 2)
      (by omega) (by omega) (by rw [Fintype.card_fin]; omega)
    dsimp only at hprod ⊢
    rcases hprod with ⟨hne, hsz, hub, heq⟩
    refine ⟨hne, hsz, by simpa using hub, ?_⟩
    rw [heq, Fintype.card_fin]
    decide
  · have hsum := sum_card_extremal_eq_of_isUnionBounded (n := 5) (k := 2) (s := 2)
      (by omega) (by omega) (by omega)
    dsimp only at hsum ⊢
    rcases hsum with ⟨hne, hsz, hub, heq⟩
    refine ⟨hne, hsz, by simpa using hub, ?_⟩
    rw [heq]
    decide
  · exact lt_one_add_mul_choose_sub_choose (k := 2) (ℓ := 1) (s := 2)
      (by omega) (by omega) (by omega)
  · intro hub
    let F : Fin 3 → Finset (Fin 6) := fun i ↦
      if i = 0 then {0, 1} else if i = 1 then {2, 3} else {4, 5}
    have hF : ∀ i, F i ∈ (univ : Finset (Fin 6)).powersetCard 2 := fun i ↦ by
      fin_cases i <;> decide
    have hle := (isUnionBounded_iff.mp hub) F hF
    have hcard : #(univ.biUnion F) = 6 := by decide
    omega
  · dsimp only
    refine ⟨fun _ ↦ ⟨{0, 1}, mem_singleton_self _⟩, fun _ A hA ↦ ?_, fun F hF ↦ ?_, by decide⟩
    · rw [mem_coe, mem_singleton] at hA
      rw [hA]
      decide
    · refine ⟨2, fun i hi ↦ ?_⟩
      have hFi : F i = {0, 1} := mem_singleton.mp (hF i)
      rw [hFi] at hi
      revert hi
      decide
  · have hprod1 := prod_card_extremal_eq_of_isUnionBounded (0 : Fin 5) (k := 2) (s := 1)
      (by omega) (by omega) (by rw [Fintype.card_fin]; omega)
    dsimp only at hprod1 ⊢
    rcases hprod1 with ⟨hne, hsz, hub, -⟩
    have hstar : #(starFamily (0 : Fin 5) 2) = 4 := by
      rw [card_starFamily (0 : Fin 5) (by omega), Fintype.card_fin]
      decide
    have hconst : (fun i : Fin (1 + 1) ↦ if i.val ≤ 1 then starFamily (0 : Fin 5) 2
        else univ.powersetCard 2) = (fun _ : Fin (1 + 1) ↦ starFamily (0 : Fin 5) 2) := by
      funext i
      have hi : i.val ≤ 1 := by omega
      simp [hi]
    rw [hconst] at hub
    refine ⟨fun _ ↦ by simpa using hne 0, fun _ ↦ by simpa using hsz 0, hub, fun _ ↦ ?_⟩
    rw [hstar]
    decide

end Witnesses

end Papers.arxiv_2202_10365
end
