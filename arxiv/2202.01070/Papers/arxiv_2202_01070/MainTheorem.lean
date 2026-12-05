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

public import Papers.arxiv_2202_01070.Preliminaries

import Mathlib.Data.PNat.Interval

/-!
# Infinitary Zero-Sum Theorem

This module formalizes the infinitary zero-sum theorem of Goswami (`arXiv:2202.01070`) via a
coherent inductive prefix tower (`Nat.rec` on `PrefixState`) over the additive star set
`Ultrafilter.betaAddStar p B` of a minimal additive idempotent ultrafilter `p` witnessing
`Set.IsAddCentralSet B`:

1. **Coherent inductive tower and main theorem**: `infinitary_zero_sum_theorem` (on `ℕ+`, under
   `(Set.range (x j)).Infinite`) and `infinitary_zero_sum_theorem_injective` (when each `x j` is
   injective).
2. **Zero-indexed `ℕ` and indexed `ℕ+` formulations**: `infinitary_zero_sum_theorem_nat` (for
   `m n : ℕ`, including `n = 0`) and `infinitary_zero_sum_indexed_theorem` (for arbitrary
   `x : Fin m → ℕ+ → ℕ+` without an infinite-range hypothesis, returning disjoint index finsets
   `H i j` whose `x j`-images witness the zero-sum and sumset properties).
3. **Concrete nontrivial joint-satisfiability witness**: `infinitary_zero_sum_witness_even`
   instantiates `infinitary_zero_sum_theorem` on `m = 2`, `n = 3`,
   `x j i = if j = 0 then i else 3 * i + 1`, and the proper central subset of even positive
   integers.
4. **Literal statement counterexamples**: `infinitary_zero_sum_literal_counterexample`,
   `infinitary_zero_sum_literal_counterexample_one`, and
   `infinitary_zero_sum_literal_counterexample_nat` refute the literal value-set statement when the
   distinct sequences `x j` have finite ranges (even for `B = Set.univ`).

## Main declarations

In namespace `Papers.arxiv_2202_01070`:

- `infinitary_zero_sum_theorem`, `infinitary_zero_sum_theorem_injective`
- `infinitary_zero_sum_theorem_nat`, `infinitary_zero_sum_indexed_theorem`
- `infinitary_zero_sum_witness_even`
- `infinitary_zero_sum_literal_counterexample`, `infinitary_zero_sum_literal_counterexample_one`,
  `infinitary_zero_sum_literal_counterexample_nat`

## Source correspondence

- `main.tex`:
  - Theorem 2 statement, lines 144--161: `infinitary_zero_sum_theorem`,
    `infinitary_zero_sum_theorem_injective`, `infinitary_zero_sum_theorem_nat`,
    `infinitary_zero_sum_indexed_theorem`.
  - Theorem 2 proof, lines 163--199: coherent inductive tower over `Ultrafilter.betaAddStar` and
    `Set.leftAddPreimageSet` using `Nat.rec` and simultaneous EGZ extraction.
-/

@[expose] public section

namespace Papers.arxiv_2202_01070

section InductiveTower

open scoped Pointwise PaperLib.UltrafilterSemigroup

private lemma val_finAdd_eq_sum {S : Type*} [Add S] (val : S → ℕ)
    (hval : ∀ a b : S, val (a + b) = val a + val b) {k : ℕ} (f : Fin (k + 1) → S) :
    val (finAdd f) = ∑ q : Fin (k + 1), val (f q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [finAdd_succ, hval, ih]
    exact (Fin.sum_univ_castSucc fun q : Fin (k + 2) ↦ val (f q)).symm

private lemma finAdd_val_le_sup_sum {S ι : Type*} [Add S] {m l k : ℕ}
    (val : S → ℕ) (hval : ∀ a b : S, val (a + b) = val a + val b)
    (F : Fin l → Fin m → Finset ι) (z : Fin l → Fin m → S) (φ : Fin m → ι → S)
    {i₀ : Fin (k + 1) → Fin l} (hi₀ : StrictMono i₀) (j : Fin (k + 1) → Fin m)
    (t : Fin (k + 1) → ι) (ht : ∀ q, t q ∈ F (i₀ q) (j q)) :
    val (finAdd (fun q ↦ φ (j q) (t q) + z (i₀ q) (j q))) ≤
      ∑ i : Fin l, Finset.univ.sup fun j' : Fin m ↦
        (F i j').sup fun u ↦ val (φ j' u) + val (z i j') := by
  classical
  let g : Fin l → ℕ := fun i ↦ Finset.univ.sup fun j' : Fin m ↦
    (F i j').sup fun u ↦ val (φ j' u) + val (z i j')
  calc
    val (finAdd (fun q ↦ φ (j q) (t q) + z (i₀ q) (j q)))
      = ∑ q : Fin (k + 1), (val (φ (j q) (t q)) + val (z (i₀ q) (j q))) := by
        rw [val_finAdd_eq_sum val hval]
        exact Finset.sum_congr rfl fun q _ ↦ hval _ _
    _ ≤ ∑ q : Fin (k + 1), g (i₀ q) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        have h1 : val (φ (j q) (t q)) + val (z (i₀ q) (j q)) ≤
            (F (i₀ q) (j q)).sup fun u ↦ val (φ (j q) u) + val (z (i₀ q) (j q)) :=
          Finset.le_sup (f := fun u ↦ val (φ (j q) u) + val (z (i₀ q) (j q))) (ht q)
        exact h1.trans (Finset.le_sup
          (f := fun j' : Fin m ↦ (F (i₀ q) j').sup fun u ↦ val (φ j' u) + val (z (i₀ q) j'))
          (Finset.mem_univ (j q)))
    _ = ∑ i ∈ Finset.univ.image i₀, g i :=
        (Finset.sum_image (f := g) fun a _ b _ h ↦ hi₀.injective h).symm
    _ ≤ ∑ i : Fin l, g i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private structure PrefixState {S ι : Type*} [Add S] (m n : ℕ) (BStar : Set S)
    (φ : Fin m → ι → S) (val : S → ℕ) (R : Fin m → Set ι) (l : ℕ) where
  F : Fin l → Fin m → Finset ι
  z : Fin l → Fin m → S
  sub : ∀ i j, (F i j : Set ι) ⊆ R j
  disj : ∀ j i₁ i₂, i₁ ≠ i₂ → Disjoint (F i₁ j) (F i₂ j)
  card : ∀ i j, (F i j).card = n
  dvd : ∀ i j, n ∣ ∑ t ∈ F i j, val (φ j t)
  mem_star : ∀ {k : ℕ} (i : Fin (k + 1) → Fin l), StrictMono i →
    ∀ j : Fin (k + 1) → Fin m, ∀ t : Fin (k + 1) → ι,
      (∀ q, t q ∈ F (i q) (j q)) →
      finAdd (fun q ↦ φ (j q) (t q) + z (i q) (j q)) ∈ BStar

private def prefixStateZero {S ι : Type*} [Add S] (m n : ℕ) (BStar : Set S)
    (φ : Fin m → ι → S) (val : S → ℕ) (R : Fin m → Set ι) :
    PrefixState m n BStar φ val R 0 where
  F := Fin.elim0
  z := Fin.elim0
  sub i := i.elim0
  disj _ i₁ := i₁.elim0
  card i := i.elim0
  dvd i := i.elim0
  mem_star i _ _ _ _ := (i 0).elim0

private lemma exists_prefixStateSucc {S ι : Type*} [AddCommSemigroup S] {m n : ℕ}
    {B : Set S} {p : Ultrafilter S} (hpK : p ∈ AddSemigroup.minimalIdeal (Ultrafilter S))
    (hpp : p + p = p) (hBp : B ∈ p) (φ : Fin m → ι → S) (val : S → ℕ)
    {R : Fin m → Set ι} (hR : ∀ j, (R j).Infinite)
    (hextract : ∀ {C : Set S} {G : Finset S}, G.Nonempty →
      Set.IsAddThickSet (⋃ t ∈ G, Set.leftAddPreimageSet t C) →
      ∀ (E : Fin m → Finset ι), (∀ j, (2 * n - 1) * G.card ≤ (E j).card) →
      ∃ (F₀ : Fin m → Finset ι) (z₀ : Fin m → S),
        ∀ j : Fin m, F₀ j ⊆ E j ∧ (F₀ j).card = n ∧
          n ∣ ∑ t ∈ F₀ j, val (φ j t) ∧ ∀ t ∈ F₀ j, φ j t + z₀ j ∈ C)
    {l : ℕ} (st : PrefixState m n (Ultrafilter.betaAddStar p B) φ val R l)
    (Z : Finset S) (hZB : ∀ z₀ ∈ Z, z₀ ∈ Ultrafilter.betaAddStar p B)
    (hZbound : ∀ {k : ℕ} (i₀ : Fin (k + 1) → Fin l), StrictMono i₀ →
      ∀ j : Fin (k + 1) → Fin m, ∀ t : Fin (k + 1) → ι,
        (∀ q, t q ∈ st.F (i₀ q) (j q)) →
        finAdd (fun q ↦ φ (j q) (t q) + st.z (i₀ q) (j q)) ∈ Z) :
    ∃ st' : PrefixState m n (Ultrafilter.betaAddStar p B) φ val R (l + 1),
      (∀ i : Fin l, st'.F i.castSucc = st.F i ∧ st'.z i.castSucc = st.z i) := by
  classical
  let BStar : Set S := Ultrafilter.betaAddStar p B
  let C : Set S := BStar ∩ ⋂ z₀ ∈ Z, Set.leftAddPreimageSet z₀ BStar
  have hBStar_mem : BStar ∈ p := Ultrafilter.betaAddStar_mem_of_add_self hpp hBp
  have hC_mem : C ∈ p := Filter.inter_mem hBStar_mem
    ((Filter.biInter_finset_mem Z).mpr fun z₀ hz₀ ↦
      Ultrafilter.leftAddPreimageSet_betaAddStar_mem hpp (hZB z₀ hz₀))
  have hC_central : Set.IsAddCentralSet C :=
    Set.isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mpr ⟨p, hpK, hpp, hC_mem⟩
  obtain ⟨G, hGne, hThick⟩ :=
    Set.isAddPiecewiseSyndeticSet_iff.mp hC_central.isAddPiecewiseSyndeticSet
  have hE_ex : ∀ j : Fin m, ∃ Eⱼ : Finset ι,
      (Eⱼ : Set ι) ⊆ R j \ (⋃ i : Fin l, (st.F i j : Set ι)) ∧
      Eⱼ.card = (2 * n - 1) * G.card := fun j ↦
    ((hR j).sdiff (Set.finite_iUnion fun i ↦ (st.F i j).finite_toSet)).exists_subset_card_eq
      ((2 * n - 1) * G.card)
  choose E hE_sub hE_card using hE_ex
  obtain ⟨F_new, z_new, hFz⟩ := hextract hGne hThick E fun j ↦ (hE_card j).ge
  let F' : Fin (l + 1) → Fin m → Finset ι := Fin.snoc (α := fun _ ↦ Fin m → Finset ι) st.F F_new
  let z' : Fin (l + 1) → Fin m → S := Fin.snoc (α := fun _ ↦ Fin m → S) st.z z_new
  have hF_cast : ∀ a : Fin l, F' a.castSucc = st.F a := fun a ↦ by simp [F']
  have hF_last : F' (Fin.last l) = F_new := by simp [F']
  have hz_cast : ∀ a : Fin l, z' a.castSucc = st.z a := fun a ↦ by simp [z']
  have hz_last : z' (Fin.last l) = z_new := by simp [z']
  have hdisj_last : ∀ j (a : Fin l), Disjoint (st.F a j) (F_new j) := fun j a ↦
    Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦
      (hE_sub j (Finset.mem_coe.mpr ((hFz j).1 ht₂))).2
        (Set.mem_iUnion.mpr ⟨a, Finset.mem_coe.mpr ht₁⟩)
  refine ⟨{
    F := F'
    z := z'
    sub := fun i j ↦ by
      cases i using Fin.lastCases with
      | cast i₀ => rw [hF_cast]; exact st.sub i₀ j
      | last =>
        rw [hF_last]
        exact (Finset.coe_subset.mpr (hFz j).1).trans ((hE_sub j).trans Set.sdiff_subset)
    disj := fun j i₁ i₂ hne ↦ by
      cases i₁ using Fin.lastCases with
      | cast a =>
        cases i₂ using Fin.lastCases with
        | cast b =>
          rw [hF_cast, hF_cast]
          exact st.disj j a b fun h ↦ hne (congrArg Fin.castSucc h)
        | last => rw [hF_cast, hF_last]; exact hdisj_last j a
      | last =>
        cases i₂ using Fin.lastCases with
        | cast b => rw [hF_last, hF_cast]; exact (hdisj_last j b).symm
        | last => exact absurd rfl hne
    card := fun i j ↦ by
      cases i using Fin.lastCases with
      | cast i₀ => rw [hF_cast]; exact st.card i₀ j
      | last => rw [hF_last]; exact (hFz j).2.1
    dvd := fun i j ↦ by
      cases i using Fin.lastCases with
      | cast i₀ => rw [hF_cast]; exact st.dvd i₀ j
      | last => rw [hF_last]; exact (hFz j).2.2.1
    mem_star := fun {k} i hi j t ht ↦ by
      by_cases hlast : i (Fin.last k) = Fin.last l
      · cases k with
        | zero =>
          have h0 : i 0 = Fin.last l := by simpa using hlast
          have ht0 : t 0 ∈ F_new (j 0) := by
            have h := ht 0
            rwa [h0, hF_last] at h
          rw [finAdd_zero, h0, hz_last]
          exact ((hFz (j 0)).2.2.2 (t 0) ht0).1
        | succ k' =>
          have hlt : ∀ q : Fin (k' + 1), (i q.castSucc : ℕ) < l := fun q ↦ by
            have hq : i q.castSucc < i (Fin.last (k' + 1)) := hi (Fin.castSucc_lt_last q)
            rwa [hlast] at hq
          let i₀ : Fin (k' + 1) → Fin l := fun q ↦ ⟨(i q.castSucc : ℕ), hlt q⟩
          have hi₀ : StrictMono i₀ := fun a b hab ↦ hi (Fin.castSucc_lt_castSucc_iff.mpr hab)
          have hcast : ∀ q : Fin (k' + 1), i q.castSucc = (i₀ q).castSucc := fun q ↦ Fin.ext rfl
          have ht₀ : ∀ q : Fin (k' + 1), t q.castSucc ∈ st.F (i₀ q) (j q.castSucc) := fun q ↦ by
            have h := ht q.castSucc
            rwa [hcast q, hF_cast] at h
          let w₀ : S := finAdd fun q : Fin (k' + 1) ↦
            φ (j q.castSucc) (t q.castSucc) + st.z (i₀ q) (j q.castSucc)
          have hw₀_Z : w₀ ∈ Z := hZbound i₀ hi₀ (fun q ↦ j q.castSucc) (fun q ↦ t q.castSucc) ht₀
          have htlast : t (Fin.last (k' + 1)) ∈ F_new (j (Fin.last (k' + 1))) := by
            have h := ht (Fin.last (k' + 1))
            rwa [hlast, hF_last] at h
          have hmemC : φ (j (Fin.last (k' + 1))) (t (Fin.last (k' + 1))) +
              z_new (j (Fin.last (k' + 1))) ∈ C :=
            (hFz (j (Fin.last (k' + 1)))).2.2.2 _ htlast
          have hpre : φ (j (Fin.last (k' + 1))) (t (Fin.last (k' + 1))) +
              z_new (j (Fin.last (k' + 1))) ∈ Set.leftAddPreimageSet w₀ BStar :=
            (Set.mem_iInter₂.mp hmemC.2) w₀ hw₀_Z
          rw [Set.mem_leftAddPreimageSet_iff] at hpre
          rw [finAdd_succ]
          have hpre_eq : w₀ = finAdd (fun q : Fin (k' + 1) ↦
              φ (j q.castSucc) (t q.castSucc) + z' (i q.castSucc) (j q.castSucc)) :=
            congrArg finAdd (funext fun q ↦ by rw [hcast q, hz_cast])
          rwa [← hpre_eq, hlast, hz_last]
      · have hlt_last : (i (Fin.last k) : ℕ) < l :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp (i (Fin.last k)).isLt) fun heq ↦ hlast (Fin.ext heq)
        have hlt : ∀ q : Fin (k + 1), (i q : ℕ) < l := fun q ↦
          lt_of_le_of_lt (hi.monotone (Fin.le_last q)) hlt_last
        let i₀ : Fin (k + 1) → Fin l := fun q ↦ ⟨(i q : ℕ), hlt q⟩
        have hi₀ : StrictMono i₀ := fun a b hab ↦ hi hab
        have hcast : ∀ q : Fin (k + 1), i q = (i₀ q).castSucc := fun q ↦ Fin.ext rfl
        have ht₀ : ∀ q : Fin (k + 1), t q ∈ st.F (i₀ q) (j q) := fun q ↦ by
          have h := ht q
          rwa [hcast q, hF_cast] at h
        have hstar := st.mem_star i₀ hi₀ j t ht₀
        have heq : finAdd (fun q ↦ φ (j q) (t q) + z' (i q) (j q)) =
            finAdd (fun q ↦ φ (j q) (t q) + st.z (i₀ q) (j q)) :=
          congrArg finAdd (funext fun q ↦ by rw [hcast q, hz_cast])
        rwa [heq] }, fun i ↦ ⟨hF_cast i, hz_cast i⟩⟩

private lemma extract_tower_nat {S ι : Type*} [AddCommSemigroup S] [DecidableEq S] {m n : ℕ}
    {B BStar : Set S} (hBStar : BStar ⊆ B) {φ : Fin m → ι → S} {val : S → ℕ}
    {R : Fin m → Set ι}
    (st : (l : ℕ) → PrefixState m n BStar φ val R l)
    (hstep : ∀ l (i : Fin l), (st (l + 1)).F i.castSucc = (st l).F i ∧
      (st (l + 1)).z i.castSucc = (st l).z i) :
    ∃ (F : ℕ → Fin m → Finset ι) (z : ℕ → Fin m → S),
      (∀ a j, (F a j : Set ι) ⊆ R j) ∧
      (∀ j a₁ a₂, a₁ ≠ a₂ → Disjoint (F a₁ j) (F a₂ j)) ∧
      (∀ a j, (F a j).card = n) ∧
      (∀ a j, n ∣ ∑ t ∈ F a j, val (φ j t)) ∧
      (∀ {k : ℕ} (i : Fin (k + 1) → ℕ), StrictMono i →
        ∀ j : Fin (k + 1) → Fin m,
          finAdd (fun q ↦ ((F (i q) (j q)).image (φ (j q)) : Set S) + {z (i q) (j q)}) ⊆ B) := by
  classical
  let F : ℕ → Fin m → Finset ι := fun a ↦ (st (a + 1)).F (Fin.last a)
  let z : ℕ → Fin m → S := fun a ↦ (st (a + 1)).z (Fin.last a)
  have hstable : ∀ L a (ha : a < L),
      (st L).F ⟨a, ha⟩ = F a ∧ (st L).z ⟨a, ha⟩ = z a := by
    intro L
    induction L with
    | zero => intro a ha; exact absurd ha (Nat.not_lt_zero a)
    | succ L ih =>
      intro a ha
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ha) with rfl | haL
      · exact ⟨rfl, rfl⟩
      · have hcast : (⟨a, ha⟩ : Fin (L + 1)) = (⟨a, haL⟩ : Fin L).castSucc := rfl
        rw [hcast, (hstep L ⟨a, haL⟩).1, (hstep L ⟨a, haL⟩).2]
        exact ih a haL
  refine ⟨F, z, fun a j ↦ (st (a + 1)).sub (Fin.last a) j, fun j a₁ a₂ hne ↦ ?_,
      fun a j ↦ (st (a + 1)).card (Fin.last a) j,
      fun a j ↦ (st (a + 1)).dvd (Fin.last a) j, fun {k} i hi j ↦ ?_⟩
  · let L : ℕ := max a₁ a₂ + 1
    have h₁ : a₁ < L := Nat.lt_succ_of_le (le_max_left a₁ a₂)
    have h₂ : a₂ < L := Nat.lt_succ_of_le (le_max_right a₁ a₂)
    rw [← (hstable L a₁ h₁).1, ← (hstable L a₂ h₂).1]
    exact (st L).disj j ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ fun h ↦ hne (congrArg Fin.val h)
  · rw [finAdd_shift_set_subset_iff]
    intro u hu
    have hpick : ∀ q : Fin (k + 1),
        ∃ t ∈ F (i q) (j q), φ (j q) t = u q := fun q ↦ by
      obtain ⟨t, ht, htu⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hu q))
      exact ⟨t, ht, htu⟩
    choose t ht hteq using hpick
    let L : ℕ := i (Fin.last k) + 1
    have hlt : ∀ q : Fin (k + 1), i q < L := fun q ↦
      Nat.lt_succ_of_le (hi.monotone (Fin.le_last q))
    let i' : Fin (k + 1) → Fin L := fun q ↦ ⟨i q, hlt q⟩
    have hi' : StrictMono i' := fun a b hab ↦ hi hab
    have ht' : ∀ q : Fin (k + 1), t q ∈ (st L).F (i' q) (j q) := fun q ↦ by
      rw [(hstable L (i q) (hlt q)).1]
      exact ht q
    have hmem := (st L).mem_star i' hi' j t ht'
    have heq : finAdd (fun q ↦ u q + z (i q) (j q)) =
        finAdd (fun q ↦ φ (j q) (t q) + (st L).z (i' q) (j q)) := by
      refine congrArg finAdd (funext fun q ↦ ?_)
      rw [hteq q, (hstable L (i q) (hlt q)).2]
    rw [heq]
    exact hBStar hmem

private lemma infinitary_zero_sum_tower_pnat {m : ℕ} (n : ℕ+) {ι : Type*}
    (φ : Fin m → ι → ℕ+) (R : Fin m → Set ι) (hR : ∀ j, (R j).Infinite)
    (hextract : ∀ {C : Set ℕ+} {G : Finset ℕ+}, G.Nonempty →
      Set.IsAddThickSet (⋃ t ∈ G, Set.leftAddPreimageSet t C) →
      ∀ (E : Fin m → Finset ι), (∀ j, (2 * (n : ℕ) - 1) * G.card ≤ (E j).card) →
      ∃ (F₀ : Fin m → Finset ι) (z₀ : Fin m → ℕ+),
        ∀ j : Fin m, F₀ j ⊆ E j ∧ (F₀ j).card = n ∧
          (n : ℕ) ∣ ∑ t ∈ F₀ j, (φ j t : ℕ) ∧ ∀ t ∈ F₀ j, φ j t + z₀ j ∈ C)
    (B : Set ℕ+) (hB : Set.IsAddCentralSet B) :
    ∃ (F : ℕ+ → Fin m → Finset ι) (z : ℕ+ → Fin m → ℕ+),
      (∀ i j, (F i j : Set ι) ⊆ R j) ∧
      (∀ j i₁ i₂, i₁ ≠ i₂ → Disjoint (F i₁ j) (F i₂ j)) ∧
      (∀ i j, (F i j).card = n) ∧
      (∀ i j, (n : ℕ) ∣ ∑ t ∈ F i j, (φ j t : ℕ)) ∧
      (∀ {k : ℕ} (i : Fin (k + 1) → ℕ+), StrictMono i →
        ∀ j : Fin (k + 1) → Fin m,
          finAdd (fun q ↦ ((F (i q) (j q)).image (φ (j q)) : Set ℕ+) + {z (i q) (j q)}) ⊆ B) := by
  classical
  obtain ⟨p, hpK, hpp, hBp⟩ :=
    Set.isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hB
  let BStar : Set ℕ+ := Ultrafilter.betaAddStar p B
  have hstep_ex : ∀ (l : ℕ) (st : PrefixState m (n : ℕ) BStar φ PNat.val R l),
      ∃ st' : PrefixState m (n : ℕ) BStar φ PNat.val R (l + 1),
        (∀ i : Fin l, st'.F i.castSucc = st.F i ∧ st'.z i.castSucc = st.z i) := by
    intro l st
    let Mnat : ℕ :=
      ∑ i : Fin l, Finset.univ.sup fun j : Fin m ↦
        (st.F i j).sup fun u ↦ (φ j u : ℕ) + (st.z i j : ℕ)
    let M : ℕ+ := ⟨Mnat + 1, Nat.succ_pos _⟩
    let Z : Finset ℕ+ := (Finset.Icc (1 : ℕ+) M).filter (· ∈ BStar)
    refine exists_prefixStateSucc hpK hpp hBp φ PNat.val hR hextract st Z
      (fun _ hz₀ ↦ (Finset.mem_filter.mp hz₀).2) fun {k} i₀ hi₀ j t ht ↦ ?_
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨one_le, ?_⟩,
      st.mem_star i₀ hi₀ j t ht⟩
    change ((finAdd (fun q ↦ φ (j q) (t q) + st.z (i₀ q) (j q)) : ℕ+) : ℕ) ≤ Mnat + 1
    exact (finAdd_val_le_sup_sum PNat.val (fun a b ↦ PNat.add_coe a b)
      st.F st.z φ hi₀ j t ht).trans (Nat.le_succ _)
  let step : (l : ℕ) → PrefixState m (n : ℕ) BStar φ PNat.val R l →
      PrefixState m (n : ℕ) BStar φ PNat.val R (l + 1) :=
    fun l st ↦ Classical.choose (hstep_ex l st)
  let st : (l : ℕ) → PrefixState m (n : ℕ) BStar φ PNat.val R l :=
    Nat.rec (prefixStateZero m (n : ℕ) BStar φ PNat.val R) step
  have hstep : ∀ l (i : Fin l), (st (l + 1)).F i.castSucc = (st l).F i ∧
      (st (l + 1)).z i.castSucc = (st l).z i :=
    fun l i ↦ Classical.choose_spec (hstep_ex l (st l)) i
  obtain ⟨F_nat, z_nat, hsub, hdisj, hcard, hdvd, hadd⟩ :=
    extract_tower_nat (Ultrafilter.betaAddStar_subset p B) st hstep
  refine ⟨fun i ↦ F_nat ((i : ℕ) - 1), fun i ↦ z_nat ((i : ℕ) - 1),
    fun i j ↦ hsub _ j, fun j i₁ i₂ hne ↦ hdisj j _ _ fun h ↦
      hne (PNat.coe_injective (by have := i₁.pos; have := i₂.pos; omega)),
    fun i j ↦ hcard _ j, fun i j ↦ hdvd _ j, fun {k} i hi j ↦ ?_⟩
  refine hadd (fun q ↦ (i q : ℕ) - 1) (fun a b hab ↦ ?_) j
  have ha := (i a).pos
  have hb := (i b).pos
  have hiab : (i a : ℕ) < (i b : ℕ) := hi hab
  dsimp only
  omega

end InductiveTower

/-! ### 1. Main Theorem on `ℕ+` -/

section MainTheorem

open scoped Pointwise in
/-- **Infinitary zero-sum theorem on `ℕ+`**: given `m` sequences `x j : ℕ+ → ℕ+` each having
infinite range and an additively central subset `B ⊆ ℕ+`, there exist families of pairwise disjoint
`n`-element finsets `F i j ⊆ Set.range (x j)` with `(n : ℕ) ∣ ∑ t ∈ F i j, (t : ℕ)` and shifts
`z i j : ℕ+` such that every finite sumset
`finAdd (fun p ↦ (F (i p) (j p) : Set ℕ+) + {z (i p) (j p)})`
over a strictly increasing sequence of indices `i` lies in `B`. -/
theorem infinitary_zero_sum_theorem (m n : ℕ+) (x : Fin m → ℕ+ → ℕ+)
    (hx : ∀ j : Fin m, (Set.range (x j)).Infinite)
    (B : Set ℕ+) (hB : Set.IsAddCentralSet B) :
    ∃ (F : ℕ+ → Fin m → Finset ℕ+) (z : ℕ+ → Fin m → ℕ+),
      (∀ i j, (F i j : Set ℕ+) ⊆ Set.range (x j)) ∧
      (∀ j i₁ i₂, i₁ ≠ i₂ → Disjoint (F i₁ j) (F i₂ j)) ∧
      (∀ i j, (F i j).card = n) ∧
      (∀ i j, (n : ℕ) ∣ ∑ t ∈ F i j, (t : ℕ)) ∧
      (∀ {k : ℕ} (i : Fin (k + 1) → ℕ+), StrictMono i →
        ∀ j : Fin (k + 1) → Fin m,
          finAdd (fun p ↦ (F (i p) (j p) : Set ℕ+) + {z (i p) (j p)}) ⊆ B) := by
  obtain ⟨F, z, hsub, hdisj, hcard, hdvd, hadd⟩ :=
    infinitary_zero_sum_tower_pnat n (fun _ ↦ id) (fun j ↦ Set.range (x j)) hx
      (fun hGne hThick E hE ↦
        exists_finset_card_eq_dvd_sum_shift_mem_of_isAddPiecewiseSyndeticSet hGne hThick n hE)
      B hB
  refine ⟨F, z, hsub, hdisj, hcard, hdvd, fun {k} i hi j ↦ ?_⟩
  simpa only [Finset.image_id] using hadd i hi j

open scoped Pointwise in
/-- **Infinitary zero-sum theorem on `ℕ+` for injective sequences**: specialization of
`infinitary_zero_sum_theorem` when each sequence `x j : ℕ+ → ℕ+` is injective. -/
theorem infinitary_zero_sum_theorem_injective (m n : ℕ+) (x : Fin m → ℕ+ → ℕ+)
    (hx : ∀ j : Fin m, Function.Injective (x j))
    (B : Set ℕ+) (hB : Set.IsAddCentralSet B) :
    ∃ (F : ℕ+ → Fin m → Finset ℕ+) (z : ℕ+ → Fin m → ℕ+),
      (∀ i j, (F i j : Set ℕ+) ⊆ Set.range (x j)) ∧
      (∀ j i₁ i₂, i₁ ≠ i₂ → Disjoint (F i₁ j) (F i₂ j)) ∧
      (∀ i j, (F i j).card = n) ∧
      (∀ i j, (n : ℕ) ∣ ∑ t ∈ F i j, (t : ℕ)) ∧
      (∀ {k : ℕ} (i : Fin (k + 1) → ℕ+), StrictMono i →
        ∀ j : Fin (k + 1) → Fin m,
          finAdd (fun p ↦ (F (i p) (j p) : Set ℕ+) + {z (i p) (j p)}) ⊆ B) :=
  infinitary_zero_sum_theorem m n x (fun j ↦ Set.infinite_range_of_injective (hx j)) B hB

end MainTheorem

/-! ### 2. Zero-Indexed `ℕ` and Indexed `ℕ+` Formulations -/

section NatAndIndexed

open scoped Pointwise PaperLib.UltrafilterSemigroup in
/-- **Infinitary zero-sum theorem on `ℕ`**: zero-indexed formulation for `m n : ℕ` and
`m` sequences `x j : ℕ → ℕ` each having infinite range (handling `n = 0` via empty blocks and
`n ≥ 1` via the coherent `Nat.rec` prefix tower on `ℕ`). -/
theorem infinitary_zero_sum_theorem_nat (m n : ℕ) (x : Fin m → ℕ → ℕ)
    (hx : ∀ j : Fin m, (Set.range (x j)).Infinite)
    (B : Set ℕ) (hB : Set.IsAddCentralSet B) :
    ∃ (F : ℕ → Fin m → Finset ℕ) (z : ℕ → Fin m → ℕ),
      (∀ i j, (F i j : Set ℕ) ⊆ Set.range (x j)) ∧
      (∀ j i₁ i₂, i₁ ≠ i₂ → Disjoint (F i₁ j) (F i₂ j)) ∧
      (∀ i j, (F i j).card = n) ∧
      (∀ i j, n ∣ ∑ t ∈ F i j, t) ∧
      (∀ {k : ℕ} (i : Fin (k + 1) → ℕ), StrictMono i →
        ∀ j : Fin (k + 1) → Fin m,
          finAdd (fun p ↦ (F (i p) (j p) : Set ℕ) + {z (i p) (j p)}) ⊆ B) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | _
  · refine ⟨fun _ _ ↦ ∅, fun _ _ ↦ 0, fun _ _ ↦ by simp,
        fun _ _ _ _ ↦ Finset.disjoint_empty_left _, fun _ _ ↦ rfl, fun _ _ ↦ by simp,
        fun {k} i _ j u hu ↦ ?_⟩
    rw [mem_finAdd_set_iff] at hu
    rcases hu with ⟨f, hf, _⟩
    exact False.elim (by simpa using hf 0)
  · obtain ⟨p, hpK, hpp, hBp⟩ :=
      Set.isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hB
    let BStar : Set ℕ := Ultrafilter.betaAddStar p B
    have hstep_ex : ∀ (l : ℕ)
        (st : PrefixState m n BStar (fun _ ↦ id) id (fun j ↦ Set.range (x j)) l),
        ∃ st' : PrefixState m n BStar (fun _ ↦ id) id (fun j ↦ Set.range (x j)) (l + 1),
          (∀ i : Fin l, st'.F i.castSucc = st.F i ∧ st'.z i.castSucc = st.z i) := by
      intro l st
      let M : ℕ :=
        ∑ i : Fin l, Finset.univ.sup fun j : Fin m ↦
          (st.F i j).sup fun u ↦ u + st.z i j
      let Z : Finset ℕ := (Finset.Icc 0 M).filter (· ∈ BStar)
      refine exists_prefixStateSucc hpK hpp hBp (fun _ ↦ id) id hx
        (fun hGne hThick E hE ↦
          exists_finset_card_eq_dvd_sum_shift_mem_of_isAddPiecewiseSyndeticSet_nat hGne hThick n hE)
        st Z (fun _ hz₀ ↦ (Finset.mem_filter.mp hz₀).2) fun {k} i₀ hi₀ j t ht ↦ ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩,
        st.mem_star i₀ hi₀ j t ht⟩
      exact finAdd_val_le_sup_sum id (fun _ _ ↦ rfl) st.F st.z (fun _ ↦ id) hi₀ j t ht
    let step : (l : ℕ) → PrefixState m n BStar (fun _ ↦ id) id (fun j ↦ Set.range (x j)) l →
        PrefixState m n BStar (fun _ ↦ id) id (fun j ↦ Set.range (x j)) (l + 1) :=
      fun l st ↦ Classical.choose (hstep_ex l st)
    let st : (l : ℕ) → PrefixState m n BStar (fun _ ↦ id) id (fun j ↦ Set.range (x j)) l :=
      Nat.rec (prefixStateZero m n BStar (fun _ ↦ id) id (fun j ↦ Set.range (x j))) step
    have hstep : ∀ l (i : Fin l), (st (l + 1)).F i.castSucc = (st l).F i ∧
        (st (l + 1)).z i.castSucc = (st l).z i :=
      fun l i ↦ Classical.choose_spec (hstep_ex l (st l)) i
    obtain ⟨F, z, hsub, hdisj, hcard, hdvd, hadd⟩ :=
      extract_tower_nat (Ultrafilter.betaAddStar_subset p B) st hstep
    refine ⟨F, z, hsub, hdisj, hcard, hdvd, fun {k} i hi j ↦ ?_⟩
    simpa only [Finset.image_id] using hadd i hi j

open scoped Pointwise in
/-- **Indexed infinitary zero-sum theorem on `ℕ+`**: for arbitrary `m` sequences
`x : Fin m → ℕ+ → ℕ+` (without assuming infinite range) and any additively central subset
`B ⊆ ℕ+`, there exist pairwise disjoint `n`-element index finsets `H i j : Finset ℕ+` with
`(n : ℕ) ∣ ∑ t ∈ H i j, (x j t : ℕ)` and shifts `z i j : ℕ+` whose pushed-forward sumsets
`finAdd (fun p ↦ ((H (i p) (j p)).image (x (j p)) : Set ℕ+) + {z (i p) (j p)})` lie in `B`. -/
theorem infinitary_zero_sum_indexed_theorem (m n : ℕ+) (x : Fin m → ℕ+ → ℕ+)
    (B : Set ℕ+) (hB : Set.IsAddCentralSet B) :
    ∃ (H : ℕ+ → Fin m → Finset ℕ+) (z : ℕ+ → Fin m → ℕ+),
      (∀ j i₁ i₂, i₁ ≠ i₂ → Disjoint (H i₁ j) (H i₂ j)) ∧
      (∀ i j, (H i j).card = n) ∧
      (∀ i j, (n : ℕ) ∣ ∑ t ∈ H i j, (x j t : ℕ)) ∧
      (∀ {k : ℕ} (i : Fin (k + 1) → ℕ+), StrictMono i →
        ∀ j : Fin (k + 1) → Fin m,
          finAdd (fun p ↦ ((H (i p) (j p)).image (x (j p)) : Set ℕ+) + {z (i p) (j p)}) ⊆ B) := by
  obtain ⟨H, z, _, hdisj, hcard, hdvd, hadd⟩ :=
    infinitary_zero_sum_tower_pnat n x (fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ)
      (fun hGne hThick I hI ↦
        exists_finset_card_eq_dvd_sum_shift_mem_indexed_of_isAddPiecewiseSyndeticSet
          hGne hThick n x hI)
      B hB
  exact ⟨H, z, hdisj, hcard, hdvd, hadd⟩

end NatAndIndexed

/-! ### 3. Concrete Nontrivial Joint-Satisfiability Witness -/

section ConcreteWitness

open scoped Pointwise in
/-- Concrete nontrivial joint-satisfiability witness for `infinitary_zero_sum_theorem`:
`m = 2`, `n = 3`, two distinct infinite-range sequences `i ↦ i` and `i ↦ 3 * i + 1` in `ℕ+`, and
the proper additively central subset `{a : ℕ+ | Even (a : ℕ)}`. -/
theorem infinitary_zero_sum_witness_even :
    let x : Fin 2 → ℕ+ → ℕ+ := fun j i ↦ if j = 0 then i else 3 * i + 1
    let B : Set ℕ+ := {a : ℕ+ | Even (a : ℕ)}
    B ≠ Set.univ ∧ x 0 ≠ x 1 ∧ (∀ j : Fin 2, (Set.range (x j)).Infinite) ∧
      ∃ (F : ℕ+ → Fin 2 → Finset ℕ+) (z : ℕ+ → Fin 2 → ℕ+),
        (∀ i j, (F i j : Set ℕ+) ⊆ Set.range (x j)) ∧
        (∀ j i₁ i₂, i₁ ≠ i₂ → Disjoint (F i₁ j) (F i₂ j)) ∧
        (∀ i j, (F i j).card = (3 : ℕ+)) ∧
        (∀ i j, ((3 : ℕ+) : ℕ) ∣ ∑ t ∈ F i j, (t : ℕ)) ∧
        (∀ {k : ℕ} (i : Fin (k + 1) → ℕ+), StrictMono i →
          ∀ j : Fin (k + 1) → Fin 2,
            finAdd (fun p ↦ (F (i p) (j p) : Set ℕ+) + {z (i p) (j p)}) ⊆ B) := by
  intro x B
  have hne : x 0 ≠ x 1 := by
    intro h
    have hval : (1 : ℕ) = 4 := by simpa [x] using congrArg PNat.val (congrFun h 1)
    omega
  have hx : ∀ j : Fin 2, (Set.range (x j)).Infinite := by
    intro j
    refine Set.infinite_range_of_injective fun a b hab ↦ ?_
    fin_cases j
    · simpa [x] using hab
    · apply PNat.coe_injective
      have hval : 3 * (a : ℕ) + 1 = 3 * (b : ℕ) + 1 := by
        simpa [x] using congrArg PNat.val hab
      omega
  exact ⟨Set.isAddCentralSet_even_pnat.2, hne, hx,
    infinitary_zero_sum_theorem 2 3 x hx B Set.isAddCentralSet_even_pnat.1⟩

end ConcreteWitness

/-! ### 4. Literal Statement Counterexamples -/

section Counterexamples

/-- Counterexample showing that the literal value-set conclusion fails without an infinite-range
hypothesis when `n = 2`: the two distinct constant sequences `1` and `2` in `ℕ+` and `B = Set.univ`
satisfy every literal hypothesis yet admit no `2`-element subsets in `Set.range (x 0)`. -/
theorem infinitary_zero_sum_literal_counterexample :
    let x : Fin 2 → ℕ+ → ℕ+ := fun j _ ↦ if j = 0 then 1 else 2
    let B : Set ℕ+ := Set.univ
    x 0 ≠ x 1 ∧ Set.IsAddCentralSet B ∧
      ¬ ∃ F : ℕ+ → Fin 2 → Finset ℕ+,
        (∀ i j, (F i j : Set ℕ+) ⊆ Set.range (x j)) ∧
        (∀ i j, (F i j).card = 2) := by
  intro x B
  refine ⟨fun h ↦ by
      have hval : (1 : ℕ) = 2 := by simpa [x] using congrArg PNat.val (congrFun h 1)
      omega,
    Set.isAddCentralSet_univ, ?_⟩
  rintro ⟨F, hsub, hcard⟩
  have hsub1 : F 1 0 ⊆ ({1} : Finset ℕ+) := fun t ht ↦ by
    obtain ⟨_, h⟩ := hsub 1 0 ht
    simp only [x, ↓reduceIte] at h
    exact Finset.mem_singleton.mpr h.symm
  have hle : (F 1 0).card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
  have h2 := hcard 1 0
  omega

/-- Counterexample showing that even for `n = 1` the literal disjoint value-set conclusion fails
without an infinite-range hypothesis: two distinct `1`-element subsets `F 1 0` and `F 2 0` cannot
both lie in the singleton `Set.range (x 0) = {1}`. -/
theorem infinitary_zero_sum_literal_counterexample_one :
    let x : Fin 2 → ℕ+ → ℕ+ := fun j _ ↦ if j = 0 then 1 else 2
    let B : Set ℕ+ := Set.univ
    x 0 ≠ x 1 ∧ Set.IsAddCentralSet B ∧
      ¬ ∃ F : ℕ+ → Fin 2 → Finset ℕ+,
        (∀ i j, (F i j : Set ℕ+) ⊆ Set.range (x j)) ∧
        (∀ j i₁ i₂, i₁ ≠ i₂ → Disjoint (F i₁ j) (F i₂ j)) ∧
        (∀ i j, (F i j).card = 1) := by
  intro x B
  refine ⟨fun h ↦ by
      have hval : (1 : ℕ) = 2 := by simpa [x] using congrArg PNat.val (congrFun h 1)
      omega,
    Set.isAddCentralSet_univ, ?_⟩
  rintro ⟨F, hsub, hdisj, hcard⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hcard 1 0]; exact Nat.one_pos)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [hcard 2 0]; exact Nat.one_pos)
  obtain ⟨_, ha_eq⟩ := hsub 1 0 ha
  obtain ⟨_, hb_eq⟩ := hsub 2 0 hb
  simp only [x, ↓reduceIte] at ha_eq hb_eq
  have h1a : (1 : ℕ+) ∈ F 1 0 := ha_eq ▸ ha
  have h1b : (1 : ℕ+) ∈ F 2 0 := hb_eq ▸ hb
  exact Finset.disjoint_left.mp (hdisj 0 1 2 (by decide)) h1a h1b

/-- Zero-indexed `ℕ` counterexample showing that the literal value-set conclusion fails without an
infinite-range hypothesis when `n = 2`. -/
theorem infinitary_zero_sum_literal_counterexample_nat :
    let x : Fin 2 → ℕ → ℕ := fun j _ ↦ if j = 0 then 1 else 2
    let B : Set ℕ := Set.univ
    x 0 ≠ x 1 ∧ Set.IsAddCentralSet B ∧
      ¬ ∃ F : ℕ → Fin 2 → Finset ℕ,
        (∀ i j, (F i j : Set ℕ) ⊆ Set.range (x j)) ∧
        (∀ i j, (F i j).card = 2) := by
  intro x B
  refine ⟨fun h ↦ by
      have hval : (1 : ℕ) = 2 := by simpa [x] using congrFun h 0
      omega,
    Set.isAddCentralSet_univ, ?_⟩
  rintro ⟨F, hsub, hcard⟩
  have hsub0 : F 0 0 ⊆ ({1} : Finset ℕ) := fun t ht ↦ by
    obtain ⟨_, h⟩ := hsub 0 0 ht
    simp only [x, ↓reduceIte] at h
    exact Finset.mem_singleton.mpr h.symm
  have hle : (F 0 0).card ≤ 1 := (Finset.card_le_card hsub0).trans (by simp)
  have h2 := hcard 0 0
  omega

end Counterexamples

end Papers.arxiv_2202_01070
