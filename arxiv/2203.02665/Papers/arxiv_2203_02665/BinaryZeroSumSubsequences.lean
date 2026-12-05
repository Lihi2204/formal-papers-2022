module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mondal, Krishnendu Paul, Shameek
   Paul, "On unit-weighted zero-sum constants of $\mathbb Z_n$", arXiv:2203.02665v2,
   https://arxiv.org/abs/2203.02665v2. Original paper copyright © 2022 Santanu Mondal, Krishnendu
   Paul, Shameek Paul, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2203_02665.UnitWeightedConstants

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Zero-Sum Subsequences of Fixed Length in $\mathbb Z_2^a$ (`arXiv:2203.02665`, Section 5)

This module formalizes Section 5 of Santanu Mondal, Krishnendu Paul, and Shameek Paul,
*On unit-weighted zero-sum constants of $\mathbb Z_n$* (`arXiv:2203.02665`), proving shift
invariance for fixed-length zero-sum sequences, the existence of even-length zero-sum
subsequences of length `m ≥ 2^a` in `ℤ₂^a` from length `m + a`, the binary weight-`m`
orthogonality and set-intersection parity lemmas, the `U(n)`-weighted fixed-length zero-sum
theorem in `ZMod n`, the coding-theoretic weight-`m` subspace corollary, and the maximal
weight-`m`-avoiding subspace dimension `l(n, \bar m)`.

## Main declarations

- **Shift invariance**:
  `sum_map_sub_eq_zero_iff`, `sum_eq_zero_of_map_sub_eq_zero`, `sum_eq_zero_iff_map_sub_eq_zero`,
  `hasWeightedZeroSumSubseqOfLength_map_sub_pow_zmod_two_iff`.
- **Fixed-length zero-sum subsequences in `ℤ₂^a`**:
  `exists_zeroSum_sublist_length_pow_zmod_two`, `hasWeightedZeroSumSubseqOfLength_pow_zmod_two`.
- **Weight-`m` orthogonality, intersection parity, and `U(n)`-weighted subsequences**:
  `hammingNorm_eq_card_eq_one`, `exists_weight_eq_dotProduct_eq_zero`,
  `exists_finset_card_eq_even_inter`, `hasWeightedZeroSumSubseqOfLength_unitPowSet_one`.
- **Binary subspaces avoiding weight `m`**:
  `exists_mem_submodule_hammingNorm_eq`, `maxDimAvoidingWeight` (`_def`, `_zero`,
  `le_maxDimAvoidingWeight`, `maxDimAvoidingWeight_le`, `_le_self`,
  `exists_submodule_of_maxDimAvoidingWeight`, `_eq_iff`), `maxDimAvoidingWeight_eq_sub_one`,
  `maxDimAvoidingWeight_two_four_counterexample`.

## Source correspondence

Corresponds to `main.tex`, Section 5 (lines 339–435):
- Observation 5.1 (`\label{zsn}`, lines 344–346):
  `sum_map_sub_eq_zero_iff`, `sum_eq_zero_of_map_sub_eq_zero`, `sum_eq_zero_iff_map_sub_eq_zero`,
  `hasWeightedZeroSumSubseqOfLength_map_sub_pow_zmod_two_iff`.
- Theorem 5.2 (`\label{e2a}`, lines 350–377):
  `exists_zeroSum_sublist_length_pow_zmod_two`, `hasWeightedZeroSumSubseqOfLength_pow_zmod_two`.
- Lemma 5.3 (lines 381–387):
  `hammingNorm_eq_card_eq_one`, `exists_weight_eq_dotProduct_eq_zero`.
- Lemma 5.4 (`\label{grie}`, lines 391–393): `exists_finset_card_eq_even_inter`.
- Theorem 5.5 (`\label{eun}`, lines 395–401): `hasWeightedZeroSumSubseqOfLength_unitPowSet_one`.
- Corollary 5.7 (`\label{code}`, lines 410–416): `exists_mem_submodule_hammingNorm_eq`.
- Definition 5.8 (lines 418–421): `maxDimAvoidingWeight`.
- Corollary 5.9 (`\label{eno}`, lines 424–431):
  `maxDimAvoidingWeight_eq_sub_one` (repaired hypothesis `m ≤ n`),
  `maxDimAvoidingWeight_two_four_counterexample` (witness for literal `m > n`).

## Formalization notes

In Corollary 5.9 (`\label{eno}`, lines 424–431), the printed hypothesis `m > n` is a typo for
`m ≤ n`: the proof spans `{e_1, ..., e_{m-1}}` inside `ℤ₂^n` and applies Corollary 5.7 with
`a = n - m ≥ 0`. For literal `m > n`, `maxDimAvoidingWeight_two_four_counterexample` shows that
`n = 2`, `m = 4` satisfies `Even 4`, `4 > 2`, and `2^{2 - 4} ≤ 4`, yet
`maxDimAvoidingWeight 2 4 = 2 ≠ 4 - 1`.
-/

public section

open scoped BigOperators ArithmeticFunction.Omega List

namespace Papers.arxiv_2203_02665

section Helpers

private lemma exists_sublist_of_sublist_map {α β : Type*} (f : α → β) :
    ∀ {S : List α} {T' : List β}, T' <+ S.map f → ∃ T, T <+ S ∧ T.map f = T'
  | [], _, h => by obtain rfl := List.sublist_nil.mp h; exact ⟨[], List.Sublist.refl [], rfl⟩
  | _ :: _, [], _ => ⟨[], List.nil_sublist _, rfl⟩
  | a :: S, _ :: _, h => by
    rw [List.map_cons] at h
    cases h with
    | cons _ h_drop =>
      rcases exists_sublist_of_sublist_map f h_drop with ⟨T, hTS, hmap⟩
      exact ⟨T, List.Sublist.cons a hTS, hmap⟩
    | cons_cons _ h_keep =>
      rcases exists_sublist_of_sublist_map f h_keep with ⟨T, hTS, hmap⟩
      exact ⟨a :: T, List.Sublist.cons_cons a hTS, by simp [hmap]⟩

private lemma sum_map_sub {G : Type*} [AddCommGroup G] (a : G) :
    ∀ S : List G, (S.map (· - a)).sum = S.sum - S.length • a
  | [] => by simp
  | x :: xs => by
    rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons,
      succ_nsmul, sum_map_sub a xs]
    abel

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl

private lemma add_self_pow_zmod_two {a : ℕ} (x : Fin a → ZMod 2) : x + x = 0 := by
  ext i
  rcases zmod_two_eq_zero_or_one (x i) with h | h
  · simp [h]
  · change x i + x i = 0; rw [h]; decide

private lemma even_nsmul_pow_zmod_two {a m : ℕ} (hm : Even m) (x : Fin a → ZMod 2) :
    m • x = 0 := by
  rcases hm with ⟨k, rfl⟩
  rw [add_nsmul]
  exact add_self_pow_zmod_two _

private def sublistOfFinset {α : Type*} (S : List α) (I : Finset (Fin S.length)) : List α :=
  ((List.finRange S.length).filter (fun j ↦ decide (j ∈ I))).map (fun j ↦ S[j])

private lemma sublistOfFinset_sublist {α : Type*} (S : List α) (I : Finset (Fin S.length)) :
    sublistOfFinset S I <+ S := by
  have hS : (List.finRange S.length).map (fun j ↦ S[j]) = S :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  conv_rhs => rw [← hS]
  exact List.filter_sublist.map (fun j : Fin S.length ↦ S[j])

private lemma toFinset_filter_finRange {n : ℕ} (I : Finset (Fin n)) :
    ((List.finRange n).filter (fun j ↦ decide (j ∈ I))).toFinset = I := by
  ext j; simp

private lemma sublistOfFinset_length {α : Type*} (S : List α) (I : Finset (Fin S.length)) :
    (sublistOfFinset S I).length = I.card := by
  have hnd : ((List.finRange S.length).filter (fun j ↦ decide (j ∈ I))).Nodup :=
    (List.nodup_finRange S.length).filter _
  rw [sublistOfFinset, List.length_map, ← List.toFinset_card_of_nodup hnd,
    toFinset_filter_finRange]

private lemma sum_map_eq_sum_toFinset {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (f : α → β) : ∀ {K : List α}, K.Nodup → (K.map f).sum = ∑ j ∈ K.toFinset, f j
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1), sum_map_eq_sum_toFinset f hnd.2]

private lemma sublistOfFinset_sum {α : Type*} [AddCommMonoid α] (S : List α)
    (I : Finset (Fin S.length)) : (sublistOfFinset S I).sum = ∑ j ∈ I, S[j] := by
  have hnd : ((List.finRange S.length).filter (fun j ↦ decide (j ∈ I))).Nodup :=
    (List.nodup_finRange S.length).filter _
  rw [sublistOfFinset, sum_map_eq_sum_toFinset (fun j : Fin S.length ↦ S[j]) hnd,
    toFinset_filter_finRange]

private lemma exists_subset_of_sublist_sublistOfFinset {α : Type*} [AddCommMonoid α]
    {S : List α} {A : Finset (Fin S.length)} {U : List α} (hU : U <+ sublistOfFinset S A) :
    ∃ B ⊆ A, B.card = U.length ∧ ∑ j ∈ B, S[j] = U.sum := by
  obtain ⟨K, hKsub, hKmap⟩ := exists_sublist_of_sublist_map (fun j : Fin S.length ↦ S[j]) hU
  have hKnd : K.Nodup := hKsub.nodup ((List.nodup_finRange S.length).filter _)
  refine ⟨K.toFinset, fun j hj ↦ by simpa using hKsub.subset (List.mem_toFinset.mp hj), ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hKnd, ← hKmap, List.length_map]
  · rw [← sum_map_eq_sum_toFinset (fun j : Fin S.length ↦ S[j]) hKnd, hKmap]

private lemma card_filter_fin_eq_countP {α : Type*} (P : α → Prop) [DecidablePred P] (L : List α) :
    (Finset.univ.filter fun u : Fin L.length ↦ P L[u]).card = L.countP (fun x ↦ decide (P x)) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.countP_cons, Finset.card_filter]
    change ∑ u : Fin (tl.length + 1), (if P (a :: tl)[u] then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    change (if P a then 1 else 0) + ∑ u : Fin tl.length, (if P tl[u] then 1 else 0) = _
    rw [← Finset.card_filter, ih]
    by_cases ha : P a <;> simp [ha, add_comm]

private lemma countP_map_eq_card_filter_toFinset {α β : Type*} [DecidableEq α]
    (f : α → β) (P : β → Prop) [DecidablePred P] :
    ∀ {K : List α}, K.Nodup →
      (K.map f).countP (fun y ↦ decide (P y)) = (K.toFinset.filter fun x ↦ P (f x)).card
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.countP_cons, List.toFinset_cons, Finset.filter_insert]
    by_cases hfx : P (f x)
    · have hnot : x ∉ xs.toFinset.filter (fun z ↦ P (f z)) := fun h ↦
        hnd.1 (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      simp only [hfx, decide_true, ↓reduceIte, Finset.card_insert_of_notMem hnot,
        countP_map_eq_card_filter_toFinset f P hnd.2]
    · simp [hfx, countP_map_eq_card_filter_toFinset f P hnd.2]

private lemma castHom_dvd_val_iff {n p r i : ℕ} [NeZero n] (hp_dvd : p ^ r ∣ n) (hir : i ≤ r)
    (s : ZMod n) : p ^ i ∣ (ZMod.castHom hp_dvd (ZMod (p ^ r)) s).val ↔ p ^ i ∣ s.val := by
  have hs_val : (ZMod.castHom hp_dvd (ZMod (p ^ r)) s).val = s.val % p ^ r := by
    conv_lhs => rw [← ZMod.natCast_zmod_val s]
    rw [map_natCast, ZMod.val_natCast]
  rw [hs_val, Nat.dvd_mod_iff (pow_dvd_pow p hir)]

end Helpers

/-! ### 1. Shift Invariance -/

section ShiftInvariance

/-- Subtracting a constant `a` from every term of a list `S` in an abelian group preserves
having sum zero whenever `S.length • a = 0`. -/
theorem sum_map_sub_eq_zero_iff {G : Type*} [AddCommGroup G] (a : G) {S : List G}
    (ha : S.length • a = 0) : (S.map (· - a)).sum = 0 ↔ S.sum = 0 := by
  rw [sum_map_sub, ha, sub_zero]

/-- In an abelian group `G` (in particular, a finite abelian group), if a sequence `S` of length
`Nat.card G` satisfies `(S.map (· - a)).sum = 0`, then `S.sum = 0`. -/
theorem sum_eq_zero_of_map_sub_eq_zero {G : Type*} [AddCommGroup G] (a : G)
    {S : List G} (hS : S.length = Nat.card G) (h : (S.map (· - a)).sum = 0) : S.sum = 0 :=
  (sum_map_sub_eq_zero_iff a (hS ▸ card_nsmul_eq_zero')).mp h

/-- Equivalence form of shift invariance for sequences of length `Nat.card G` in an abelian group
`G` (in particular, a finite abelian group). -/
theorem sum_eq_zero_iff_map_sub_eq_zero {G : Type*} [AddCommGroup G] (a : G)
    {S : List G} (hS : S.length = Nat.card G) : S.sum = 0 ↔ (S.map (· - a)).sum = 0 :=
  (sum_map_sub_eq_zero_iff a (hS ▸ card_nsmul_eq_zero')).symm

/-- Shifting a sequence in `ℤ₂^a` by `-c` preserves the existence of an unweighted zero-sum
subsequence of any even length `m`. -/
theorem hasWeightedZeroSumSubseqOfLength_map_sub_pow_zmod_two_iff {a m : ℕ} (hm : Even m)
    (c : Fin a → ZMod 2) (S : List (Fin a → ZMod 2)) :
    HasWeightedZeroSumSubseqOfLength ({1} : Set ℤ) m (S.map (· - c)) ↔
      HasWeightedZeroSumSubseqOfLength ({1} : Set ℤ) m S := by
  constructor
  · rintro ⟨T', hlen, hsub, hT'⟩
    obtain ⟨T, hTS, rfl⟩ := exists_sublist_of_sublist_map (· - c) hsub
    have hTlen : T.length = m := by simpa using hlen
    rw [List.isWeightedZeroSum_singleton_one] at hT'
    exact ⟨T, hTlen, hTS, List.isWeightedZeroSum_singleton_one.mpr
      ((sum_map_sub_eq_zero_iff c (hTlen ▸ even_nsmul_pow_zmod_two hm c)).mp hT')⟩
  · rintro ⟨T, hlen, hsub, hT⟩
    rw [List.isWeightedZeroSum_singleton_one] at hT
    exact ⟨T.map (· - c), by simpa using hlen, hsub.map (· - c),
      List.isWeightedZeroSum_singleton_one.mpr
        ((sum_map_sub_eq_zero_iff c (hlen ▸ even_nsmul_pow_zmod_two hm c)).mpr hT)⟩

end ShiftInvariance

/-! ### 2. Fixed-Length Zero-Sum Subsequences in `ℤ₂^a` -/

section FixedLengthBinary

private lemma even_card_of_even_fibers {a : ℕ} (S : List (Fin a → ZMod 2))
    (E : Finset (Fin S.length))
    (heven : ∀ x : Fin a → ZMod 2, Even (E.filter fun j ↦ S[j] = x).card) :
    Even E.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j : Fin S.length ↦ S[j])
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_induction _ Even (fun _ _ ↦ Even.add) Even.zero fun x _ ↦ heven x

private lemma exists_zeroSum_subset_of_even_fibers {a : ℕ} (S : List (Fin a → ZMod 2)) :
    ∀ {k : ℕ} {E : Finset (Fin S.length)},
      (∀ x : Fin a → ZMod 2, Even (E.filter fun j ↦ S[j] = x).card) →
      2 * k ≤ E.card →
      ∃ K ⊆ E, K.card = 2 * k ∧ ∑ j ∈ K, S[j] = 0
  | 0, _, _, _ => ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | k + 1, E, heven, hle => by
    rcases Finset.card_pos.mp (by omega : 0 < E.card) with ⟨j₁, hj₁⟩
    set x := S[j₁]
    set F := E.filter fun j ↦ S[j] = x
    have hj₁F : j₁ ∈ F := Finset.mem_filter.mpr ⟨hj₁, rfl⟩
    have hF_even : Even F.card := heven x
    have hF_ge : 2 ≤ F.card := by
      have := Finset.card_pos.mpr ⟨j₁, hj₁F⟩; rcases hF_even with ⟨t, ht⟩; omega
    have hF_erase_ne : (F.erase j₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hj₁F]; omega
    rcases hF_erase_ne with ⟨j₂, hj₂_er⟩
    rcases Finset.mem_erase.mp hj₂_er with ⟨hj₂_ne, hj₂F⟩
    rcases Finset.mem_filter.mp hj₂F with ⟨hj₂E, hSj₂⟩
    let E' := (E.erase j₁).erase j₂
    have hj₂_in_er : j₂ ∈ E.erase j₁ := Finset.mem_erase.mpr ⟨hj₂_ne, hj₂E⟩
    have hE'_card : E'.card + 2 = E.card := by
      rw [Finset.card_erase_of_mem hj₂_in_er, Finset.card_erase_of_mem hj₁]; omega
    have hE'_even : ∀ y : Fin a → ZMod 2, Even (E'.filter fun j ↦ S[j] = y).card := by
      intro y
      by_cases hyx : y = x
      · rw [hyx]
        have hEq : E'.filter (fun j ↦ S[j] = x) = (F.erase j₁).erase j₂ := by
          ext j; simp only [E', F, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem hj₂_er, Finset.card_erase_of_mem hj₁F]
        rcases hF_even with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
      · have hEq : E'.filter (fun j ↦ S[j] = y) = E.filter (fun j ↦ S[j] = y) := by
          ext j
          simp only [E', Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun h ↦ ⟨h.1.2.2, h.2⟩, fun h ↦ ⟨⟨?_, ?_, h.1⟩, h.2⟩⟩
          · rintro rfl; exact hyx (h.2.symm.trans hSj₂)
          · rintro rfl; exact hyx h.2.symm
        rw [hEq]; exact heven y
    obtain ⟨K', hK'sub, hK'card, hK'sum⟩ :=
      exists_zeroSum_subset_of_even_fibers S (k := k) hE'_even (by omega)
    have hj₁_not : j₁ ∉ K' := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hK'sub h)).2).1 rfl
    have hj₂_not : j₂ ∉ K' := fun h ↦ (Finset.mem_erase.mp (hK'sub h)).1 rfl
    have hj₁_not' : j₁ ∉ insert j₂ K' := by simp [hj₂_ne.symm, hj₁_not]
    have hK'E : K' ⊆ E := hK'sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    refine ⟨insert j₁ (insert j₂ K'),
      Finset.insert_subset_iff.mpr ⟨hj₁, Finset.insert_subset_iff.mpr ⟨hj₂E, hK'E⟩⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hj₁_not', Finset.card_insert_of_notMem hj₂_not, hK'card]
      omega
    · rw [Finset.sum_insert hj₁_not', Finset.sum_insert hj₂_not, hK'sum, add_zero, hSj₂]
      exact add_self_pow_zmod_two x

private lemma exists_zeroSum_sublist_of_odd_zero {a m : ℕ} (hm_even : Even m) (hm_ge : 2 ^ a ≤ m)
    {S : List (Fin a → ZMod 2)} (hS : S.length = m + a)
    (h0_odd : Odd (Finset.univ.filter fun j : Fin S.length ↦ S[j] = 0).card) :
    ∃ T : List (Fin a → ZMod 2), T.length = m ∧ T <+ S ∧ T.sum = 0 := by
  classical
  let oddVals : Finset (Fin a → ZMod 2) :=
    Finset.univ.filter fun x ↦ Odd (Finset.univ.filter fun j : Fin S.length ↦ S[j] = x).card
  have hrep_ex : ∀ x ∈ oddVals, ∃ j : Fin S.length, S[j] = x := by
    intro x hx
    have hpos : 0 < (Finset.univ.filter fun j : Fin S.length ↦ S[j] = x).card := by
      rcases (Finset.mem_filter.mp hx).2 with ⟨t, ht⟩; omega
    rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  let rep : oddVals → Fin S.length := fun x ↦ (hrep_ex x.1 x.2).choose
  have hrep_val : ∀ x : oddVals, S[rep x] = x.1 := fun x ↦ (hrep_ex x.1 x.2).choose_spec
  let I' : Finset (Fin S.length) := Finset.univ.image rep
  have hrep_inj : Function.Injective rep := fun x₁ x₂ h ↦
    Subtype.ext ((hrep_val x₁).symm.trans ((congrArg (fun j : Fin S.length ↦ S[j]) h).trans
      (hrep_val x₂)))
  have hI'_le_pow : I'.card ≤ 2 ^ a := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_coe]
    calc oddVals.card ≤ Fintype.card (Fin a → ZMod 2) := Finset.card_le_univ _
      _ = 2 ^ a := by simp
  have h0_mem_odd : (0 : Fin a → ZMod 2) ∈ oddVals :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_odd⟩
  let j₀ : Fin S.length := rep ⟨0, h0_mem_odd⟩
  have hj₀_mem : j₀ ∈ I' := Finset.mem_image_of_mem rep (Finset.mem_univ _)
  have hSj₀ : S[j₀] = 0 := hrep_val ⟨0, h0_mem_odd⟩
  let E : Finset (Fin S.length) := Finset.univ \ I'
  have hE_card : E.card = S.length - I'.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hE_even_fibers : ∀ x : Fin a → ZMod 2, Even (E.filter fun j ↦ S[j] = x).card := by
    intro x
    by_cases hx : x ∈ oddVals
    · have hEq : E.filter (fun j ↦ S[j] = x) =
          (Finset.univ.filter fun j : Fin S.length ↦ S[j] = x).erase (rep ⟨x, hx⟩) := by
        ext j
        simp only [E, I', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_erase, Finset.mem_image]
        refine ⟨fun ⟨hnot, hSj⟩ ↦ ⟨fun h ↦ hnot ⟨⟨x, hx⟩, h.symm⟩, hSj⟩,
          fun ⟨hne, hSj⟩ ↦ ⟨?_, hSj⟩⟩
        rintro ⟨y, rfl⟩
        exact hne (congrArg rep (Subtype.ext ((hrep_val y).symm.trans hSj)))
      have hmem_fib : rep ⟨x, hx⟩ ∈ Finset.univ.filter fun j : Fin S.length ↦ S[j] = x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep_val ⟨x, hx⟩⟩
      rw [hEq, Finset.card_erase_of_mem hmem_fib]
      rcases (Finset.mem_filter.mp hx).2 with ⟨t, ht⟩; exact ⟨t, by omega⟩
    · have hEq : E.filter (fun j ↦ S[j] = x) =
          Finset.univ.filter fun j : Fin S.length ↦ S[j] = x := by
        ext j
        simp only [E, I', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_image]
        refine ⟨fun h ↦ h.2, fun hSj ↦ ⟨?_, hSj⟩⟩
        rintro ⟨y, rfl⟩
        exact hx (((hrep_val y).symm.trans hSj) ▸ y.2)
      rw [hEq]
      exact Nat.not_odd_iff_even.mp fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hE_even : Even E.card := even_card_of_even_fibers S E hE_even_fibers
  by_cases hI'_le_a : I'.card ≤ a
  · rcases hm_even with ⟨k, hk⟩
    obtain ⟨K, _, hKcard, hKsum⟩ :=
      exists_zeroSum_subset_of_even_fibers S (k := k) hE_even_fibers (by omega)
    exact ⟨sublistOfFinset S K, by rw [sublistOfFinset_length, hKcard]; omega,
      sublistOfFinset_sublist S K, by rw [sublistOfFinset_sum, hKsum]⟩
  · let Z : Finset (Finset (Fin S.length)) := I'.powerset.filter fun J ↦ ∑ j ∈ J, S[j] = 0
    have hZ_ne : Z.Nonempty := ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.sum_empty⟩⟩
    obtain ⟨J, hJZ, hJmax⟩ := Finset.exists_max_image Z Finset.card hZ_ne
    have hJsub : J ⊆ I' := Finset.mem_powerset.mp (Finset.mem_filter.mp hJZ).1
    have hJsum : ∑ j ∈ J, S[j] = 0 := (Finset.mem_filter.mp hJZ).2
    have hj₀_in_J : j₀ ∈ J := by
      by_contra hnot
      have hinsZ : insert j₀ J ∈ Z := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hj₀_mem, hJsub⟩),
         by rw [Finset.sum_insert hnot, hSj₀, hJsum, zero_add]⟩
      have hle := hJmax (insert j₀ J) hinsZ
      rw [Finset.card_insert_of_notMem hnot] at hle; omega
    have hJpos : 1 ≤ J.card := Finset.card_pos.mpr ⟨j₀, hj₀_in_J⟩
    have hrem_le : (I' \ J).card ≤ a := by
      by_contra hgt
      have hlen_ge : Module.weightedDavenport ℤ (Fin a → ZMod 2) {1} ≤
          (sublistOfFinset S (I' \ J)).length := by
        rw [weightedDavenport_pow_zmod_two a, sublistOfFinset_length]; omega
      obtain ⟨U, hUne, hUsub, hUwzs⟩ :=
        Module.hasWeightedZeroSumSubseq_of_weightedDavenport_le (Set.singleton_nonempty 1) hlen_ge
      rw [List.isWeightedZeroSum_singleton_one] at hUwzs
      obtain ⟨B, hBsub, hBcard, hBsum⟩ := exists_subset_of_sublist_sublistOfFinset hUsub
      have hBpos : 0 < B.card := hBcard ▸ List.length_pos_iff.mpr hUne
      have hdisj : Disjoint J B :=
        Finset.disjoint_left.mpr fun j hjJ hjB ↦ (Finset.mem_sdiff.mp (hBsub hjB)).2 hjJ
      have hJBZ : J ∪ B ∈ Z := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset hJsub (hBsub.trans Finset.sdiff_subset)),
         by rw [Finset.sum_union hdisj, hJsum, hBsum, hUwzs, add_zero]⟩
      have hle := hJmax (J ∪ B) hJBZ
      rw [Finset.card_union_of_disjoint hdisj] at hle; omega
    have hI'_split : (I' \ J).card + J.card = I'.card := Finset.card_sdiff_add_card_eq_card hJsub
    have hJ_le_m : J.card ≤ m := (Finset.card_le_card hJsub).trans (hI'_le_pow.trans hm_ge)
    have hcombine : ∀ J₀ ⊆ I', ∑ j ∈ J₀, S[j] = 0 → Even J₀.card → J₀.card ≤ m →
        m - J₀.card ≤ E.card →
        ∃ T : List (Fin a → ZMod 2), T.length = m ∧ T <+ S ∧ T.sum = 0 := by
      intro J₀ hJ₀sub hJ₀sum hJ₀even hJ₀le hdiff
      rcases hm_even with ⟨km, hkm⟩
      rcases hJ₀even with ⟨kj, hkj⟩
      obtain ⟨K, hKE, hKcard, hKsum⟩ :=
        exists_zeroSum_subset_of_even_fibers S (k := km - kj) hE_even_fibers (by omega)
      have hdisj : Disjoint J₀ K :=
        Finset.disjoint_left.mpr fun j hjJ hjK ↦ (Finset.mem_sdiff.mp (hKE hjK)).2 (hJ₀sub hjJ)
      exact ⟨sublistOfFinset S (J₀ ∪ K),
        by rw [sublistOfFinset_length, Finset.card_union_of_disjoint hdisj, hKcard]; omega,
        sublistOfFinset_sublist S _,
        by rw [sublistOfFinset_sum, Finset.sum_union hdisj, hJ₀sum, hKsum, add_zero]⟩
    rcases Nat.even_or_odd J.card with hJeven | hJodd
    · exact hcombine J hJsub hJsum hJeven hJ_le_m (by omega)
    · rcases hm_even with ⟨km, hkm⟩
      rcases hE_even with ⟨ke, hke⟩
      rcases hJodd with ⟨kj, hkj⟩
      have hJ'sum : ∑ j ∈ J.erase j₀, S[j] = 0 := by
        have h1 := Finset.add_sum_erase J (fun j ↦ S[j]) hj₀_in_J
        rw [hSj₀, zero_add, hJsum] at h1; exact h1
      have hJ'card : (J.erase j₀).card = 2 * kj := by
        rw [Finset.card_erase_of_mem hj₀_in_J]; omega
      exact hcombine (J.erase j₀) ((Finset.erase_subset _ _).trans hJsub) hJ'sum
        ⟨kj, by omega⟩ (by omega) (by omega)

/-- Every sequence of length `m + a` in `ℤ₂^a` with `m` even and `m ≥ 2^a` contains a zero-sum
subsequence of length `m`. -/
theorem exists_zeroSum_sublist_length_pow_zmod_two {a m : ℕ} (hm_even : Even m)
    (hm_ge : 2 ^ a ≤ m) {S : List (Fin a → ZMod 2)} (hS : S.length = m + a) :
    ∃ T : List (Fin a → ZMod 2), T.length = m ∧ T <+ S ∧ T.sum = 0 := by
  by_cases hall : ∀ x : Fin a → ZMod 2,
      Even (Finset.univ.filter fun j : Fin S.length ↦ S[j] = x).card
  · rcases hm_even with ⟨k, hk⟩
    have h2k_le : 2 * k ≤ (Finset.univ : Finset (Fin S.length)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨K, _, hKcard, hKsum⟩ := exists_zeroSum_subset_of_even_fibers S (k := k) hall h2k_le
    exact ⟨sublistOfFinset S K, by rw [sublistOfFinset_length, hKcard]; omega,
      sublistOfFinset_sublist S K, by rw [sublistOfFinset_sum, hKsum]⟩
  · push Not at hall
    rcases hall with ⟨c, hc_not_even⟩
    let S' := S.map (· - c)
    have hS'_len : S'.length = m + a := by simp [S', hS]
    have h0_odd : Odd (Finset.univ.filter fun j : Fin S'.length ↦ S'[j] = 0).card := by
      have hcard :
          (Finset.univ.filter fun j : Fin S'.length ↦ S'[j] = 0).card =
            (Finset.univ.filter fun j : Fin S.length ↦ S[j] = c).card := by
        refine Finset.card_nbij' (fun j ↦ j.cast (List.length_map _))
          (fun j ↦ j.cast (List.length_map _).symm) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S',
            Fin.getElem_fin, List.getElem_map] at hj ⊢
          exact sub_eq_zero.mp hj
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S',
            Fin.getElem_fin, List.getElem_map] at hj ⊢
          exact sub_eq_zero.mpr hj
      rw [hcard]
      exact hc_not_even
    obtain ⟨T', hT'len, hT'sub, hT'sum⟩ :=
      exists_zeroSum_sublist_of_odd_zero hm_even hm_ge hS'_len h0_odd
    have hshift : HasWeightedZeroSumSubseqOfLength ({1} : Set ℤ) m S' :=
      ⟨T', hT'len, hT'sub, List.isWeightedZeroSum_singleton_one.mpr hT'sum⟩
    obtain ⟨T, hTlen, hTsub, hTwzs⟩ :=
      (hasWeightedZeroSumSubseqOfLength_map_sub_pow_zmod_two_iff hm_even c S).mp hshift
    exact ⟨T, hTlen, hTsub, List.isWeightedZeroSum_singleton_one.mp hTwzs⟩

/-- Weighted-subsequence formulation: every sequence of length `m + a` in `ℤ₂^a` with `m` even
and `m ≥ 2^a` has a `{1}`-weighted zero-sum subsequence of length `m`. -/
theorem hasWeightedZeroSumSubseqOfLength_pow_zmod_two {a m : ℕ} (hm_even : Even m)
    (hm_ge : 2 ^ a ≤ m) {S : List (Fin a → ZMod 2)} (hS : S.length = m + a) :
    HasWeightedZeroSumSubseqOfLength ({1} : Set ℤ) m S := by
  obtain ⟨T, hTlen, hTsub, hTsum⟩ := exists_zeroSum_sublist_length_pow_zmod_two hm_even hm_ge hS
  exact ⟨T, hTlen, hTsub, List.isWeightedZeroSum_singleton_one.mpr hTsum⟩

end FixedLengthBinary

/-! ### 3. Weight-`m` Orthogonality, Intersection Parity, and `U(n)`-Weighted Subsequences -/

section WeightMOrthogonality

/-- Over `ZMod 2`, the Hamming weight `hammingNorm w` equals the number of coordinates equal to
`1`. -/
theorem hammingNorm_eq_card_eq_one {n : ℕ} (w : Fin n → ZMod 2) :
    hammingNorm w = (Finset.univ.filter fun j ↦ w j = 1).card := by
  rw [hammingNorm]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod_two_eq_zero_or_one (w j) with h | h <;> simp [h]

/-- Binary weight-`m` orthogonality lemma: given `v₁, ..., vₐ ∈ ℤ₂^{m+a}` with `m` even and
`m ≥ 2^a`, there exists a non-zero vector `w ∈ ℤ₂^{m+a}` of Hamming weight `m` orthogonal to
every `vᵢ`. -/
theorem exists_weight_eq_dotProduct_eq_zero {a m : ℕ} (hm_even : Even m) (hm_ge : 2 ^ a ≤ m)
    (v : Fin a → Fin (m + a) → ZMod 2) :
    ∃ w : Fin (m + a) → ZMod 2, w ≠ 0 ∧ hammingNorm w = m ∧
      ∀ i : Fin a, ∑ j : Fin (m + a), w j * v i j = 0 := by
  let S : List (Fin a → ZMod 2) := List.ofFn (fun j : Fin (m + a) ↦ fun i : Fin a ↦ v i j)
  obtain ⟨T, hTlen, hTsub, hTsum⟩ :=
    exists_zeroSum_sublist_length_pow_zmod_two hm_even hm_ge (S := S) List.length_ofFn
  have hS_map : S = (List.finRange (m + a)).map (fun j i ↦ v i j) := by
    simp [S, List.ofFn_eq_map]
  obtain ⟨J, hJsub, hJmap⟩ := exists_sublist_of_sublist_map (fun j i ↦ v i j) (hS_map ▸ hTsub)
  have hJnd : J.Nodup := hJsub.nodup (List.nodup_finRange (m + a))
  let Y : Finset (Fin (m + a)) := J.toFinset
  have hYcard : Y.card = m :=
    (List.toFinset_card_of_nodup hJnd).trans
      (((List.length_map _).symm.trans (congrArg List.length hJmap)).trans hTlen)
  let w : Fin (m + a) → ZMod 2 := fun j ↦ if j ∈ Y then 1 else 0
  have hw_norm : hammingNorm w = m := by
    rw [hammingNorm_eq_card_eq_one]
    have hfilt : (Finset.univ.filter fun j : Fin (m + a) ↦ w j = 1) = Y := by
      ext j; simp [w]
    rw [hfilt, hYcard]
  have hw_pos : 0 < hammingNorm w := by
    rw [hw_norm]; exact lt_of_lt_of_le (pow_pos (by omega) a) hm_ge
  refine ⟨w, hammingNorm_pos_iff.mp hw_pos, hw_norm, fun i ↦ ?_⟩
  have hsum_coord : T.sum i = 0 := by rw [hTsum]; rfl
  have hT_map_sum : T.sum i = ∑ j ∈ Y, v i j := by
    rw [← hJmap, sum_map_eq_sum_toFinset (fun j : Fin (m + a) ↦ fun k : Fin a ↦ v k j) hJnd,
      Finset.sum_apply]
  rw [← hT_map_sum.symm.trans hsum_coord]
  trans ∑ j : Fin (m + a), if j ∈ Y then v i j else 0
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [w]
  · rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Fixed-size intersection parity lemma: given subsets `X₁, ..., Xₐ` of `Fin (m + a)` with `m`
even and `m ≥ 2^a`, there exists a non-empty subset `Y ⊆ Fin (m + a)` of size `m` such that
`|Y ∩ Xᵢ|` is even for every `i`. -/
theorem exists_finset_card_eq_even_inter {a m : ℕ} (hm_even : Even m) (hm_ge : 2 ^ a ≤ m)
    (X : Fin a → Finset (Fin (m + a))) :
    ∃ Y : Finset (Fin (m + a)), Y.Nonempty ∧ Y.card = m ∧
      ∀ i : Fin a, Even (Y ∩ X i).card := by
  let v : Fin a → Fin (m + a) → ZMod 2 := fun i j ↦ if j ∈ X i then 1 else 0
  obtain ⟨w, _, hw_norm, hdot⟩ := exists_weight_eq_dotProduct_eq_zero hm_even hm_ge v
  let Y : Finset (Fin (m + a)) := Finset.univ.filter fun j ↦ w j = 1
  have hYcard : Y.card = m := (hammingNorm_eq_card_eq_one w).symm.trans hw_norm
  have hYpos : 0 < Y.card := by
    rw [hYcard]; exact lt_of_lt_of_le (pow_pos (by omega) a) hm_ge
  refine ⟨Y, Finset.card_pos.mp hYpos, hYcard, fun i ↦ ?_⟩
  have hcard : (((Y ∩ X i).card : ℕ) : ZMod 2) = 0 := by
    rw [← hdot i]
    have hfilter :
        ∑ j : Fin (m + a), w j * v i j =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin (m + a) ↦ w j = 1 ∧ j ∈ X i), (1 : ZMod 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases zmod_two_eq_zero_or_one (w j) with h | h <;> simp only [h, v] <;>
        split_ifs <;> simp_all
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext j; simp [Y]
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hcard)

/-- Every sequence of length `m + Ω(n)` in `ZMod n` (`n ≠ 0`) with `m` even and `m ≥ 2^{Ω(n)}`
has a `U(n)`-weighted zero-sum subsequence of length `m`. -/
theorem hasWeightedZeroSumSubseqOfLength_unitPowSet_one {n m : ℕ} (hn : n ≠ 0)
    (hm_even : Even m) (hm_ge : 2 ^ Ω n ≤ m) {S : List (ZMod n)} (hS : S.length = m + Ω n) :
    HasWeightedZeroSumSubseqOfLength (ZMod.unitPowSet n 1) m S := by
  classical
  have : NeZero n := ⟨hn⟩
  let ι := Σ p : n.primeFactors, Fin (n.factorization p.1)
  have hcard : Fintype.card ι = Ω n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort n.primeFactors (fun p ↦ n.factorization p),
      ArithmeticFunction.cardFactors_eq_sum_factorization]
    simp [Finsupp.sum, Nat.support_factorization]
  let eqvIdx : Fin (Ω n) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let eqvLen : Fin S.length ≃ Fin (m + Ω n) := finCongr hS
  let X : Fin (Ω n) → Finset (Fin (m + Ω n)) := fun t ↦
    Finset.univ.filter fun j ↦
      ¬ (eqvIdx t).1.1 ^ ((eqvIdx t).2.1 + 1) ∣ S[eqvLen.symm j].val
  obtain ⟨Y, _, hYcard, heven⟩ := exists_finset_card_eq_even_inter hm_even hm_ge X
  let Y' : Finset (Fin S.length) := Y.map eqvLen.symm.toEmbedding
  let T : List (ZMod n) := sublistOfFinset S Y'
  refine ⟨T, by rw [sublistOfFinset_length, Finset.card_map, hYcard],
    sublistOfFinset_sublist S Y', ?_⟩
  rw [isWeightedZeroSum_unitPowSet_one_iff_primeFactors hn]
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hproj_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have : NeZero (p ^ n.factorization p) := ⟨pow_ne_zero _ hp_prime.ne_zero⟩
  let f := ZMod.castHom hproj_dvd (ZMod (p ^ n.factorization p))
  refine isWeightedZeroSum_unitPowSet_one_of_even_not_dvd_pow hp_prime (S := T.map f) ?_
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hi_lt : i - 1 < n.factorization (⟨p, hp⟩ : n.primeFactors).1 := by dsimp; omega
  let x : ι := ⟨⟨p, hp⟩, ⟨i - 1, hi_lt⟩⟩
  let t : Fin (Ω n) := eqvIdx.symm x
  have hXt : X t = Finset.univ.filter fun j ↦ ¬ p ^ i ∣ S[eqvLen.symm j].val := by
    have hidx : eqvIdx t = x := eqvIdx.apply_symm_apply x
    have hp_eq : (eqvIdx t).1.1 = p := congrArg (fun z : ι ↦ z.1.1) hidx
    have hi_eq : (eqvIdx t).2.1 + 1 = i := by
      have h := congrArg (fun z : ι ↦ z.2.1) hidx; dsimp only [x] at h; omega
    ext j
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, hp_eq, hi_eq]
  have hnd : ((List.finRange S.length).filter (fun j ↦ decide (j ∈ Y'))).Nodup :=
    (List.nodup_finRange S.length).filter _
  have hTmap : T.map f =
      ((List.finRange S.length).filter (fun j ↦ decide (j ∈ Y'))).map (fun j ↦ f S[j]) := by
    simp [T, sublistOfFinset, List.map_map, Function.comp_def]
  rw [card_filter_fin_eq_countP (fun z : ZMod (p ^ n.factorization p) ↦ ¬ p ^ i ∣ z.val), hTmap,
    countP_map_eq_card_filter_toFinset (fun j : Fin S.length ↦ f S[j]) _ hnd,
    toFinset_filter_finRange]
  have hcard_eq : (Y'.filter fun j ↦ ¬ p ^ i ∣ (f S[j]).val).card = (Y ∩ X t).card := by
    refine Finset.card_nbij' (fun j ↦ eqvLen j) (fun j ↦ eqvLen.symm j) ?_ ?_
      (fun j _ ↦ eqvLen.symm_apply_apply j) (fun j _ ↦ eqvLen.apply_symm_apply j)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Y', Finset.mem_map,
        Equiv.coe_toEmbedding] at hj
      rcases hj with ⟨⟨k, hkY, rfl⟩, hnot⟩
      simp only [Finset.mem_coe, Finset.mem_inter, hXt, Finset.mem_filter, Finset.mem_univ,
        true_and, Equiv.apply_symm_apply]
      exact ⟨hkY, fun hdvd ↦ hnot ((castHom_dvd_val_iff hproj_dvd hi.2 S[eqvLen.symm k]).mpr hdvd)⟩
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_inter, hXt, Finset.mem_filter, Finset.mem_univ,
        true_and] at hj
      simp only [Finset.mem_coe, Finset.mem_filter, Y', Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨⟨j, hj.1, rfl⟩,
        fun hdvd ↦ hj.2 ((castHom_dvd_val_iff hproj_dvd hi.2 S[eqvLen.symm j]).mp hdvd)⟩
  rw [hcard_eq]
  exact heven t

end WeightMOrthogonality

/-! ### 4. Binary Subspaces Avoiding Weight `m` -/

section SubspacesAvoidingWeight

private def dotEquiv (n : ℕ) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin n → ZMod 2) where
  toFun u :=
    { toFun := fun w ↦ ∑ j : Fin n, u j * w j
      map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  invFun φ := fun j ↦ φ (Pi.single j 1)
  map_add' u₁ u₂ := LinearMap.ext fun w ↦ by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := LinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply,
      RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  left_inv u := by
    ext j
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp
  right_inv φ := LinearMap.ext fun w ↦ by
    have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ZMod 2) := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k
        (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne (Ne.symm hjk)])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]
      simp
    conv_rhs => rw [hw, map_sum]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private def dotOrth {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  W.dualAnnihilator.comap (dotEquiv n).toLinearMap

private lemma mem_dotOrth_iff {n : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {u : Fin n → ZMod 2} : u ∈ dotOrth W ↔ ∀ w ∈ W, ∑ j : Fin n, u j * w j = 0 := by
  simp [dotOrth, dotEquiv]

private lemma finrank_dotOrth {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (dotOrth W) = n - Module.finrank (ZMod 2) W := by
  have h1 : Module.finrank (ZMod 2) (dotOrth W) =
      Module.finrank (ZMod 2) W.dualAnnihilator :=
    ((dotEquiv n).submoduleMap (dotOrth W) |>.trans
      (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_self (by
        rw [LinearEquiv.range]; exact le_top)))).finrank_eq
  have h2 : Module.finrank (ZMod 2) W.dualAnnihilator =
      Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ W) :=
    (Subspace.quotEquivAnnihilator W).symm.finrank_eq
  have h3 := Submodule.finrank_quotient_add_finrank W
  have h4 : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := Module.finrank_fin_fun (ZMod 2)
  omega

private lemma dotOrth_dotOrth {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    dotOrth (dotOrth W) = W := by
  have hle : W ≤ dotOrth (dotOrth W) := fun w hw ↦
    mem_dotOrth_iff.mpr fun u hu ↦ by simpa [mul_comm] using (mem_dotOrth_iff.mp hu) w hw
  have hdimW : Module.finrank (ZMod 2) W ≤ n :=
    (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun (ZMod 2))
  have hdim : Module.finrank (ZMod 2) (dotOrth (dotOrth W)) = Module.finrank (ZMod 2) W := by
    rw [finrank_dotOrth, finrank_dotOrth]; omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim.symm).symm

/-- Every `m`-dimensional subspace `W` of `ℤ₂^{m+a}` with `m` even and `m ≥ 2^a` contains a
vector of Hamming weight `m`. -/
theorem exists_mem_submodule_hammingNorm_eq {a m : ℕ} (hm_even : Even m) (hm_ge : 2 ^ a ≤ m)
    (W : Submodule (ZMod 2) (Fin (m + a) → ZMod 2)) (hW : Module.finrank (ZMod 2) W = m) :
    ∃ v ∈ W, hammingNorm v = m := by
  have hdim_orth : Module.finrank (ZMod 2) (dotOrth W) = a := by
    rw [finrank_dotOrth, hW]; omega
  let b : Module.Basis (Fin a) (ZMod 2) (dotOrth W) :=
    Module.finBasisOfFinrankEq (ZMod 2) (dotOrth W) hdim_orth
  let rows : Fin a → Fin (m + a) → ZMod 2 := fun i ↦ (b i : Fin (m + a) → ZMod 2)
  obtain ⟨w, _, hw_norm, hdot⟩ := exists_weight_eq_dotProduct_eq_zero hm_even hm_ge rows
  refine ⟨w, ?_, hw_norm⟩
  rw [← dotOrth_dotOrth W, mem_dotOrth_iff]
  intro u hu
  have hu_val : u = ∑ i : Fin a, b.repr ⟨u, hu⟩ i • rows i := by
    have h := congrArg (fun z : dotOrth W ↦ (z : Fin (m + a) → ZMod 2)) (b.sum_repr ⟨u, hu⟩).symm
    simpa only [Submodule.coe_sum, SetLike.val_smul, rows] using h
  rw [hu_val]
  calc
    ∑ j : Fin (m + a), w j * (∑ i : Fin a, b.repr ⟨u, hu⟩ i • rows i) j
        = ∑ j : Fin (m + a), ∑ i : Fin a, b.repr ⟨u, hu⟩ i * (w j * rows i j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    _ = ∑ i : Fin a, b.repr ⟨u, hu⟩ i * ∑ j : Fin (m + a), w j * rows i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hdot i, mul_zero]

/-- The maximal dimension `l(n, \bar m)` of a linear subspace of `ℤ₂^n` containing no vector of
Hamming weight `m` (with `0` when no such subspace exists, i.e., when `m = 0`). -/
noncomputable def maxDimAvoidingWeight (n m : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
    Module.finrank (ZMod 2) W = k ∧ ∀ v ∈ W, hammingNorm v ≠ m}

theorem maxDimAvoidingWeight_def (n m : ℕ) :
    maxDimAvoidingWeight n m =
      sSup {k : ℕ | ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
        Module.finrank (ZMod 2) W = k ∧ ∀ v ∈ W, hammingNorm v ≠ m} := by
  rw [maxDimAvoidingWeight]

private lemma maxDimAvoidingWeightSet_bddAbove (n m : ℕ) :
    BddAbove {k : ℕ | ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) W = k ∧ ∀ v ∈ W, hammingNorm v ≠ m} :=
  ⟨n, fun _ ⟨W, hW, _⟩ ↦ hW ▸ (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun (ZMod 2))⟩

private lemma maxDimAvoidingWeightSet_nonempty {n m : ℕ} (hm : 0 < m) :
    {k : ℕ | ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) W = k ∧ ∀ v ∈ W, hammingNorm v ≠ m}.Nonempty :=
  ⟨0, ⊥, finrank_bot (ZMod 2) (Fin n → ZMod 2), fun v hv ↦ by
    have hv0 : v = 0 := by simpa using hv
    rw [hv0, hammingNorm_zero]; exact hm.ne⟩

@[simp]
theorem maxDimAvoidingWeight_zero (n : ℕ) : maxDimAvoidingWeight n 0 = 0 := by
  have hemp :
      {k : ℕ | ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
        Module.finrank (ZMod 2) W = k ∧ ∀ v ∈ W, hammingNorm v ≠ 0} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨W, _, havoid⟩; exact havoid 0 W.zero_mem hammingNorm_zero
  rw [maxDimAvoidingWeight_def, hemp, csSup_empty, Nat.bot_eq_zero]

/-- If `W ≤ ℤ₂^n` has dimension `k` and contains no vector of Hamming weight `m`, then
`k ≤ maxDimAvoidingWeight n m`. -/
theorem le_maxDimAvoidingWeight {n m k : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hW : Module.finrank (ZMod 2) W = k) (havoid : ∀ v ∈ W, hammingNorm v ≠ m) :
    k ≤ maxDimAvoidingWeight n m :=
  maxDimAvoidingWeight_def n m ▸ le_csSup (maxDimAvoidingWeightSet_bddAbove n m) ⟨W, hW, havoid⟩

/-- If every subspace of `ℤ₂^n` avoiding Hamming weight `m` has dimension at most `k`, then
`maxDimAvoidingWeight n m ≤ k`. -/
theorem maxDimAvoidingWeight_le {n m k : ℕ}
    (h : ∀ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      (∀ v ∈ W, hammingNorm v ≠ m) → Module.finrank (ZMod 2) W ≤ k) :
    maxDimAvoidingWeight n m ≤ k :=
  maxDimAvoidingWeight_def n m ▸ csSup_le' fun _ ⟨W, hW, havoid⟩ ↦ hW ▸ h W havoid

/-- The maximal weight-`m`-avoiding subspace dimension in `ℤ₂^n` is at most `n`. -/
theorem maxDimAvoidingWeight_le_self (n m : ℕ) : maxDimAvoidingWeight n m ≤ n :=
  maxDimAvoidingWeight_le fun W _ ↦
    (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun (ZMod 2))

/-- For `m > 0`, there exists a subspace of `ℤ₂^n` achieving dimension `maxDimAvoidingWeight n m`
and containing no vector of Hamming weight `m`. -/
theorem exists_submodule_of_maxDimAvoidingWeight {n m : ℕ} (hm : 0 < m) :
    ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) W = maxDimAvoidingWeight n m ∧ ∀ v ∈ W, hammingNorm v ≠ m :=
  maxDimAvoidingWeight_def n m ▸
    Nat.sSup_mem (maxDimAvoidingWeightSet_nonempty hm) (maxDimAvoidingWeightSet_bddAbove n m)

/-- Exact characterization of `maxDimAvoidingWeight n m = k` for `m > 0`. -/
theorem maxDimAvoidingWeight_eq_iff {n m k : ℕ} (hm : 0 < m) :
    maxDimAvoidingWeight n m = k ↔
      (∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
        Module.finrank (ZMod 2) W = k ∧ ∀ v ∈ W, hammingNorm v ≠ m) ∧
      (∀ W : Submodule (ZMod 2) (Fin n → ZMod 2),
        (∀ v ∈ W, hammingNorm v ≠ m) → Module.finrank (ZMod 2) W ≤ k) := by
  refine ⟨?_, fun ⟨⟨W, hW, havoid⟩, hle⟩ ↦
    le_antisymm (maxDimAvoidingWeight_le hle) (le_maxDimAvoidingWeight W hW havoid)⟩
  rintro rfl
  exact ⟨exists_submodule_of_maxDimAvoidingWeight hm,
    fun W havoid ↦ le_maxDimAvoidingWeight W rfl havoid⟩

private lemma hammingNorm_comp_equiv {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) (v : Fin n₂ → ZMod 2) :
    hammingNorm (fun j ↦ v (e j)) = hammingNorm v := by
  rw [hammingNorm, hammingNorm]
  exact Finset.card_nbij' (fun j ↦ e j) (fun j ↦ e.symm j)
    (fun _ hj ↦ by simpa using hj) (fun _ hj ↦ by simpa using hj)
    (fun j _ ↦ e.symm_apply_apply j) (fun j _ ↦ e.apply_symm_apply j)

/-- Repaired evaluation of `l(n, \bar m)`: if `m` is even, `m ≤ n`, and `2^{n - m} ≤ m`, then
`maxDimAvoidingWeight n m = m - 1`. -/
theorem maxDimAvoidingWeight_eq_sub_one {n m : ℕ} (hm_even : Even m) (hm_le : m ≤ n)
    (hpow : 2 ^ (n - m) ≤ m) : maxDimAvoidingWeight n m = m - 1 := by
  have hm_pos : 0 < m := lt_of_lt_of_le (pow_pos (by omega) _) hpow
  apply le_antisymm
  · refine maxDimAvoidingWeight_le fun W havoid ↦ ?_
    by_contra hgt
    have hm_le_W : m ≤ Module.finrank (ZMod 2) W := by omega
    let b := Module.finBasisOfFinrankEq (ZMod 2) W rfl
    let g : Fin m → W := fun i ↦ b ⟨i.1, lt_of_lt_of_le i.2 hm_le_W⟩
    have hg_li : LinearIndependent (ZMod 2) g :=
      b.linearIndependent.comp (Fin.castLE hm_le_W) (Fin.castLE_injective hm_le_W)
    let W₁ : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range (W.subtype ∘ g))
    have hW₁_le : W₁ ≤ W := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (g i).2
    have hW₁_dim : Module.finrank (ZMod 2) W₁ = m := by
      rw [finrank_span_eq_card (hg_li.map' W.subtype W.ker_subtype), Fintype.card_fin]
    have hnm : m + (n - m) = n := Nat.add_sub_of_le hm_le
    let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + (n - m)) → ZMod 2) :=
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hnm)
    let W₂ : Submodule (ZMod 2) (Fin (m + (n - m)) → ZMod 2) := W₁.map e.toLinearMap
    have hW₂_dim : Module.finrank (ZMod 2) W₂ = m := by
      rw [LinearEquiv.finrank_map_eq, hW₁_dim]
    obtain ⟨v₂, hv₂W₂, hv₂_norm⟩ :=
      exists_mem_submodule_hammingNorm_eq hm_even hpow W₂ hW₂_dim
    rcases Submodule.mem_map.mp hv₂W₂ with ⟨v₁, hv₁W₁, rfl⟩
    exact havoid v₁ (hW₁_le hv₁W₁)
      ((hammingNorm_comp_equiv (finCongr hnm) v₁).symm.trans hv₂_norm)
  · let W₀ : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      { carrier := {v | ∀ j : Fin n, m - 1 ≤ j.1 → v j = 0}
        zero_mem' := fun _ _ ↦ rfl
        add_mem' := fun ha hb j hj ↦ by simp [ha j hj, hb j hj]
        smul_mem' := fun _ _ ha j hj ↦ by simp [ha j hj] }
    let e₀ : (Fin (m - 1) → ZMod 2) ≃ₗ[ZMod 2] W₀ :=
      { toFun := fun x ↦
          ⟨fun j ↦ if h : j.1 < m - 1 then x ⟨j.1, h⟩ else 0,
           fun j hj ↦ by simp [not_lt.mpr hj]⟩
        invFun := fun v i ↦ v.1 ⟨i.1, by omega⟩
        map_add' := fun x y ↦ by ext j; by_cases h : j.1 < m - 1 <;> simp [h]
        map_smul' := fun c x ↦ by ext j; by_cases h : j.1 < m - 1 <;> simp [h]
        left_inv := fun x ↦ by ext i; simp [i.2]
        right_inv := fun v ↦ by
          ext j; by_cases h : j.1 < m - 1
          · simp [h]
          · simp [h, v.2 j (not_lt.mp h)] }
    have hW₀_dim : Module.finrank (ZMod 2) W₀ = m - 1 := by
      rw [← e₀.finrank_eq, Module.finrank_fin_fun (ZMod 2)]
    refine le_maxDimAvoidingWeight W₀ hW₀_dim fun v hv ↦ ?_
    have hsub : Finset.univ.filter (fun j : Fin n ↦ v j ≠ 0) ⊆
        Finset.univ.image fun i : Fin (m - 1) ↦ (⟨i.1, by omega⟩ : Fin n) := by
      intro j hj
      have hlt : j.1 < m - 1 := by
        by_contra hge; exact (Finset.mem_filter.mp hj).2 (hv j (not_lt.mp hge))
      exact Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩
    have hle_norm : hammingNorm v ≤ m - 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    omega

/-- Counterexample showing that the literal hypothesis `m > n` (instead of `m ≤ n`) fails: for
`n = 2` and `m = 4`, `Even 4`, `4 > 2`, and `2^{2 - 4} ≤ 4` all hold, yet
`maxDimAvoidingWeight 2 4 = 2 ≠ 4 - 1`. -/
theorem maxDimAvoidingWeight_two_four_counterexample :
    Even 4 ∧ 4 > 2 ∧ (2 : ℚ) ^ ((2 : ℤ) - 4) ≤ 4 ∧ 2 ^ (2 - 4) ≤ 4 ∧
      maxDimAvoidingWeight 2 4 = 2 ∧ maxDimAvoidingWeight 2 4 ≠ 4 - 1 := by
  have hval : maxDimAvoidingWeight 2 4 = 2 := by
    apply le_antisymm (maxDimAvoidingWeight_le_self 2 4)
    refine le_maxDimAvoidingWeight (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ?_ fun v _ ↦ ?_
    · rw [finrank_top, Module.finrank_fin_fun (ZMod 2)]
    · have hle : hammingNorm v ≤ 2 := by simpa using (hammingNorm_le_card_fintype (x := v))
      omega
  refine ⟨⟨2, rfl⟩, by omega, by norm_num, by decide, hval, by omega⟩

end SubspacesAvoidingWeight

end Papers.arxiv_2203_02665

end
