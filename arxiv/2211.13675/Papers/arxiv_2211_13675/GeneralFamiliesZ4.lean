module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Connor Berson, Hoang Anh Just,
   "On Perfect Bases in Finite Abelian Groups", arXiv:2211.13675,
   https://arxiv.org/abs/2211.13675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13675.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat

/-!
# Perfect Restricted $s$-Bases in $\mathbb{Z}_2^{2s-2} \times \mathbb{Z}_4$

This module formalizes Proposition 9 in Section 4 (lines 312–331) of B. Bajnok, C. Berson, and
H. A. Just, *On Perfect Bases in Finite Abelian Groups*, `arXiv:2211.13675`: for every positive
integer $s$, the group $\mathbb{Z}_2^{2s-2} \times \mathbb{Z}_4$ has a perfect restricted $s$-basis
of size $2s + 1$, given explicitly by
$$A = \{\mathbf{e}_i + \mathbf{f} \mid 1 \le i \le 2s - 2\} \cup \{2\mathbf{f}, 3\mathbf{f},
\mathbf{e} + \mathbf{f}\}.$$

## Main declarations

- `Papers.arxiv_2211_13675.exists_isPerfectRestrictedAddBasis_elemAbelian2_prod_zmod4`:
  Proposition 9 ($m = 2s + 1$, $\mathbb{Z}_2^{2s-2} \times \mathbb{Z}_4$).

## Source correspondence

- `main.tex` (Section 4, lines 312–331):
  `exists_isPerfectRestrictedAddBasis_elemAbelian2_prod_zmod4`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2211_13675

section PropositionSeven

private lemma sum_pi_single_zmod2 {n : ℕ} (J : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ J, (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2)) i = if i ∈ J then 1 else 0 := by
  rw [Finset.sum_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji.symm]
    · intro hni; exact absurd hi hni
  · rw [Finset.sum_eq_zero]
    intro j hj
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [Pi.single_eq_of_ne hji.symm]

private lemma sum_pi_single_compl_zmod2 {n : ℕ} (J : Finset (Fin n)) :
    (fun _ : Fin n ↦ (1 : ZMod 2)) +
      (∑ j ∈ Finset.univ \ J, (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2)) =
    ∑ j ∈ J, (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) := by
  ext i
  rw [Pi.add_apply, sum_pi_single_zmod2, sum_pi_single_zmod2]
  by_cases hi : i ∈ J
  · have hni : i ∉ Finset.univ \ J := by simp [hi]
    simp [hi, hni]
  · have hci : i ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    simp only [hci, hi, ↓reduceIte]
    decide

private lemma zmod4_exhaust_add (k x : ZMod 4) :
    x = k ∨ x = k + 2 ∨ x = k + 3 ∨ x = k + (2 + 3) := by
  fin_cases k <;> fin_cases x <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))

private lemma zmod4_exhaust_mid (s : ℕ) (x : ZMod 4) :
    x = ((s - 1 : ℕ) : ZMod 4) ∨ x = ((s - 1 : ℕ) : ZMod 4) + 2 ∨
      x = ((s - 1 : ℕ) : ZMod 4) + 3 ∨ x = ((s - 1 : ℕ) : ZMod 4) + 1 := by
  rcases zmod4_exhaust_add ((s - 1 : ℕ) : ZMod 4) x with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rw [show (2 + 3 : ZMod 4) = 1 by decide] at h
    exact Or.inr (Or.inr (Or.inr h))

private def prop7Emb (n : ℕ) (i : Fin n) : (Fin n → ZMod 2) × ZMod 4 :=
  (Pi.single i 1, 1)

private def prop7F2 (n : ℕ) : (Fin n → ZMod 2) × ZMod 4 := (0, 2)
private def prop7F3 (n : ℕ) : (Fin n → ZMod 2) × ZMod 4 := (0, 3)
private def prop7EF (n : ℕ) : (Fin n → ZMod 2) × ZMod 4 := (fun _ ↦ 1, 1)

private lemma prop7Emb_injective (n : ℕ) : Function.Injective (prop7Emb n) := by
  intro i j h
  by_contra hij
  have hc := congrFun (congrArg Prod.fst h) i
  simp only [prop7Emb, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hc
  revert hc
  decide

private lemma prop7F2_notMem_range {n : ℕ} (J : Finset (Fin n)) :
    prop7F2 n ∉ J.image (prop7Emb n) := by
  simp only [Finset.mem_image, not_exists, not_and]
  intro i _ heq
  have h2 := congrArg Prod.snd heq
  simp only [prop7Emb, prop7F2] at h2
  revert h2
  decide

private lemma prop7F3_notMem_range {n : ℕ} (J : Finset (Fin n)) :
    prop7F3 n ∉ J.image (prop7Emb n) := by
  simp only [Finset.mem_image, not_exists, not_and]
  intro i _ heq
  have h2 := congrArg Prod.snd heq
  simp only [prop7Emb, prop7F3] at h2
  revert h2
  decide

private lemma prop7EF_notMem_range {s : ℕ} (hs : 0 < s) (J : Finset (Fin (2 * s - 2))) :
    prop7EF (2 * s - 2) ∉ J.image (prop7Emb (2 * s - 2)) := by
  simp only [Finset.mem_image, not_exists, not_and]
  intro i _ heq
  have h1 := congrArg Prod.fst heq
  simp only [prop7Emb, prop7EF] at h1
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs) with hs1 | hs2
  · have hn0 : 2 * s - 2 = 0 := by omega
    exact Fin.elim0 (hn0 ▸ i)
  · have hn2 : 2 ≤ 2 * s - 2 := by omega
    have hj : ∃ j : Fin (2 * s - 2), j ≠ i := by
      refine ⟨if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_⟩
      split_ifs with hi0
      · intro h
        have hval := congrArg Fin.val h
        have hi0' := congrArg Fin.val hi0
        simp at hval hi0'
        omega
      · exact Ne.symm hi0
    rcases hj with ⟨j, hji⟩
    have hcoord := congrFun h1 j
    simp only [Pi.single_eq_of_ne hji] at hcoord
    revert hcoord
    decide

private lemma prop7_sum_image {n : ℕ} (J : Finset (Fin n)) :
    ∑ x ∈ J.image (prop7Emb n), x = (∑ j ∈ J, Pi.single j 1, (J.card : ZMod 4)) := by
  rw [Finset.sum_image (fun a _ b _ h ↦ prop7Emb_injective n h)]
  induction J using Finset.induction_on with
  | empty => ext <;> rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    ext
    · simp [prop7Emb, add_comm]
    · simp [prop7Emb, add_comm]

private lemma prop7_sum_insert_ef {n : ℕ} (J : Finset (Fin n)) :
    prop7EF n + ∑ x ∈ (Finset.univ \ J).image (prop7Emb n), x =
      (∑ j ∈ J, Pi.single j 1, (((Finset.univ \ J).card + 1 : ℕ) : ZMod 4)) := by
  rw [prop7_sum_image]
  refine Prod.ext (sum_pi_single_compl_zmod2 J) ?_
  simp [prop7EF, add_comm]

private def prop7Set (s : ℕ) : Finset ((Fin (2 * s - 2) → ZMod 2) × ZMod 4) :=
  let n := 2 * s - 2
  Finset.univ.image (prop7Emb n) ∪ {prop7F2 n, prop7F3 n, prop7EF n}

private lemma prop7Set_card {s : ℕ} (hs : 0 < s) : (prop7Set s).card = 2 * s + 1 := by
  let n := 2 * s - 2
  have h23 : prop7F2 n ≠ prop7F3 n := fun h ↦ by
    have := congrArg Prod.snd h; simp only [prop7F2, prop7F3] at this; revert this; decide
  have h2e : prop7F2 n ≠ prop7EF n := fun h ↦ by
    have := congrArg Prod.snd h; simp only [prop7F2, prop7EF] at this; revert this; decide
  have h3e : prop7F3 n ≠ prop7EF n := fun h ↦ by
    have := congrArg Prod.snd h; simp only [prop7F3, prop7EF] at this; revert this; decide
  have hTcard : ({prop7F2 n, prop7F3 n, prop7EF n} :
      Finset ((Fin n → ZMod 2) × ZMod 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h23, h2e]),
      Finset.card_insert_of_notMem (by simp [h3e]), Finset.card_singleton]
  have hdisj : Disjoint (Finset.univ.image (prop7Emb n)) {prop7F2 n, prop7F3 n, prop7EF n} := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact prop7F2_notMem_range Finset.univ
    · exact prop7F3_notMem_range Finset.univ
    · exact prop7EF_notMem_range hs Finset.univ
  change (Finset.univ.image (prop7Emb n) ∪ {prop7F2 n, prop7F3 n, prop7EF n}).card = 2 * s + 1
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (prop7Emb_injective n), Finset.card_univ, Fintype.card_fin,
    hTcard]
  omega

private lemma prop7_isRestrictedAddBasis {s : ℕ} (hs : 0 < s) :
    IsRestrictedAddBasis (prop7Set s) s := by
  let n := 2 * s - 2
  have h23 : prop7F2 n ≠ prop7F3 n := fun h ↦ by
    have := congrArg Prod.snd h; simp only [prop7F2, prop7F3] at this; revert this; decide
  have h2e : prop7F2 n ≠ prop7EF n := fun h ↦ by
    have := congrArg Prod.snd h; simp only [prop7F2, prop7EF] at this; revert this; decide
  have h3e : prop7F3 n ≠ prop7EF n := fun h ↦ by
    have := congrArg Prod.snd h; simp only [prop7F3, prop7EF] at this; revert this; decide
  have hf2A : prop7F2 n ∈ prop7Set s := Finset.mem_union_right _ (by simp [n])
  have hf3A : prop7F3 n ∈ prop7Set s := Finset.mem_union_right _ (by simp [n])
  have hefA : prop7EF n ∈ prop7Set s := Finset.mem_union_right _ (by simp [n])
  have hImgA : ∀ J : Finset (Fin n), J.image (prop7Emb n) ⊆ prop7Set s := fun J ↦
    Finset.Subset.trans (Finset.image_subset_image (Finset.subset_univ J)) Finset.subset_union_left
  intro g
  let J : Finset (Fin n) := Finset.univ.filter fun i ↦ g.1 i = 1
  have hJ_sum : ∑ j ∈ J, (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) = g.1 := by
    ext i
    rw [sum_pi_single_zmod2]
    by_cases hi : i ∈ J
    · simp only [hi, ↓reduceIte]
      exact ((Finset.mem_filter.mp hi).2).symm
    · simp only [hi, ↓reduceIte]
      have hgi : g.1 i ≠ 1 := fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
      have hgi0 : g.1 i = 0 := by
        rcases Fin.exists_fin_two.mp ⟨g.1 i, rfl⟩ with h0 | h1
        · exact h0
        · exact absurd h1 hgi
      exact hgi0.symm
  by_cases hle : J.card + 2 ≤ s
  · rcases zmod4_exhaust_add (J.card : ZMod 4) g.2 with h0 | h2 | h3 | h23'
    · refine ⟨J.image (prop7Emb n), hImgA J, ?_, ?_⟩
      · exact (Finset.card_image_le).trans (by omega)
      · rw [prop7_sum_image, hJ_sum, ← h0]
    · refine ⟨insert (prop7F2 n) (J.image (prop7Emb n)), Finset.insert_subset hf2A (hImgA J),
        ?_, ?_⟩
      · have h1 := Finset.card_insert_le (prop7F2 n) (J.image (prop7Emb n))
        have h2' : (J.image (prop7Emb n)).card ≤ J.card := Finset.card_image_le
        omega
      · rw [Finset.sum_insert (prop7F2_notMem_range J), prop7_sum_image, hJ_sum]
        ext <;> simp [prop7F2, h2, add_comm]
    · refine ⟨insert (prop7F3 n) (J.image (prop7Emb n)), Finset.insert_subset hf3A (hImgA J),
        ?_, ?_⟩
      · have h1 := Finset.card_insert_le (prop7F3 n) (J.image (prop7Emb n))
        have h2' : (J.image (prop7Emb n)).card ≤ J.card := Finset.card_image_le
        omega
      · rw [Finset.sum_insert (prop7F3_notMem_range J), prop7_sum_image, hJ_sum]
        ext <;> simp [prop7F3, h3, add_comm]
    · refine ⟨insert (prop7F2 n) (insert (prop7F3 n) (J.image (prop7Emb n))),
        Finset.insert_subset hf2A (Finset.insert_subset hf3A (hImgA J)), ?_, ?_⟩
      · have h1 := Finset.card_insert_le (prop7F2 n) (insert (prop7F3 n) (J.image (prop7Emb n)))
        have h2' := Finset.card_insert_le (prop7F3 n) (J.image (prop7Emb n))
        have h3' : (J.image (prop7Emb n)).card ≤ J.card := Finset.card_image_le
        omega
      · have hf2_f3J : prop7F2 n ∉ insert (prop7F3 n) (J.image (prop7Emb n)) := by
          rw [Finset.mem_insert, not_or]
          exact ⟨h23, prop7F2_notMem_range J⟩
        rw [Finset.sum_insert hf2_f3J, Finset.sum_insert (prop7F3_notMem_range J),
          prop7_sum_image, hJ_sum]
        ext
        · simp [prop7F2, prop7F3]
        · simp only [Prod.snd_add, prop7F2, prop7F3, h23']
          ring
  · by_cases hge : s + 1 ≤ J.card
    · let K : Finset (Fin n) := Finset.univ \ J
      have hJK : K.card + J.card = n := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J), Finset.card_fin]
      have hKcard : K.card + 3 ≤ s := by dsimp only [n] at hJK; omega
      let base := insert (prop7EF n) (K.image (prop7Emb n))
      have hbase_sub : base ⊆ prop7Set s := Finset.insert_subset hefA (hImgA K)
      have hbase_card : base.card + 2 ≤ s := by
        dsimp only [base]
        have h1 := Finset.card_insert_le (prop7EF n) (K.image (prop7Emb n))
        have h2' : (K.image (prop7Emb n)).card ≤ K.card := Finset.card_image_le
        omega
      have hf2_base : prop7F2 n ∉ base := by
        rw [Finset.mem_insert, not_or]
        exact ⟨h2e, prop7F2_notMem_range K⟩
      have hf3_base : prop7F3 n ∉ base := by
        rw [Finset.mem_insert, not_or]
        exact ⟨h3e, prop7F3_notMem_range K⟩
      have hf2_f3base : prop7F2 n ∉ insert (prop7F3 n) base := by
        rw [Finset.mem_insert, not_or]
        exact ⟨h23, hf2_base⟩
      have hbase_sum : ∑ x ∈ base, x = (g.1, ((K.card + 1 : ℕ) : ZMod 4)) := by
        rw [Finset.sum_insert (prop7EF_notMem_range hs K), prop7_sum_insert_ef, hJ_sum]
      rcases zmod4_exhaust_add ((K.card + 1 : ℕ) : ZMod 4) g.2 with h0 | h2 | h3 | h23'
      · exact ⟨base, hbase_sub, by omega, by rw [hbase_sum, ← h0]⟩
      · refine ⟨insert (prop7F2 n) base, Finset.insert_subset hf2A hbase_sub, ?_, ?_⟩
        · have h1 := Finset.card_insert_le (prop7F2 n) base; omega
        · rw [Finset.sum_insert hf2_base, hbase_sum]
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_add, prop7F2, zero_add]
          · rw [Prod.snd_add]; dsimp only [prop7F2]; rw [add_comm, h2]
      · refine ⟨insert (prop7F3 n) base, Finset.insert_subset hf3A hbase_sub, ?_, ?_⟩
        · have h1 := Finset.card_insert_le (prop7F3 n) base; omega
        · rw [Finset.sum_insert hf3_base, hbase_sum]
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_add, prop7F3, zero_add]
          · rw [Prod.snd_add]; dsimp only [prop7F3]; rw [add_comm, h3]
      · refine ⟨insert (prop7F2 n) (insert (prop7F3 n) base),
          Finset.insert_subset hf2A (Finset.insert_subset hf3A hbase_sub), ?_, ?_⟩
        · have h1 := Finset.card_insert_le (prop7F2 n) (insert (prop7F3 n) base)
          have h2' := Finset.card_insert_le (prop7F3 n) base
          omega
        · rw [Finset.sum_insert hf2_f3base, Finset.sum_insert hf3_base, hbase_sum]
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_add, prop7F2, prop7F3, zero_add]
          · rw [Prod.snd_add, Prod.snd_add]
            dsimp only [prop7F2, prop7F3]
            rw [← add_assoc, add_comm (2 + 3), h23']
    · let K : Finset (Fin n) := Finset.univ \ J
      have hJK : K.card + J.card = n := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J), Finset.card_fin]
      rcases (by omega : J.card = s - 1 ∨ J.card = s) with hJs1 | hJs
      · have hKs1 : K.card = s - 1 := by omega
        rcases zmod4_exhaust_mid s g.2 with h0 | h2 | h3 | h1
        · refine ⟨J.image (prop7Emb n), hImgA J, ?_, ?_⟩
          · exact (Finset.card_image_le).trans (by omega)
          · rw [prop7_sum_image, hJ_sum, hJs1, ← h0]
        · refine ⟨insert (prop7F2 n) (J.image (prop7Emb n)), Finset.insert_subset hf2A (hImgA J),
            ?_, ?_⟩
          · have h1' := Finset.card_insert_le (prop7F2 n) (J.image (prop7Emb n))
            have h2' : (J.image (prop7Emb n)).card ≤ J.card := Finset.card_image_le
            omega
          · rw [Finset.sum_insert (prop7F2_notMem_range J), prop7_sum_image, hJ_sum, hJs1]
            ext <;> simp [prop7F2, h2, add_comm]
        · refine ⟨insert (prop7F3 n) (J.image (prop7Emb n)), Finset.insert_subset hf3A (hImgA J),
            ?_, ?_⟩
          · have h1' := Finset.card_insert_le (prop7F3 n) (J.image (prop7Emb n))
            have h2' : (J.image (prop7Emb n)).card ≤ J.card := Finset.card_image_le
            omega
          · rw [Finset.sum_insert (prop7F3_notMem_range J), prop7_sum_image, hJ_sum, hJs1]
            ext <;> simp [prop7F3, h3, add_comm]
        · refine ⟨insert (prop7EF n) (K.image (prop7Emb n)), Finset.insert_subset hefA (hImgA K),
            ?_, ?_⟩
          · have h1' := Finset.card_insert_le (prop7EF n) (K.image (prop7Emb n))
            have h2' : (K.image (prop7Emb n)).card ≤ K.card := Finset.card_image_le
            omega
          · rw [Finset.sum_insert (prop7EF_notMem_range hs K), prop7_sum_insert_ef, hJ_sum, hKs1]
            rw [Nat.cast_add, Nat.cast_one, ← h1]
      · have hKs2 : K.card = s - 2 := by omega
        let base := insert (prop7EF n) (K.image (prop7Emb n))
        have hbase_sub : base ⊆ prop7Set s := Finset.insert_subset hefA (hImgA K)
        have hbase_card : base.card ≤ s - 1 := by
          dsimp only [base]
          have h1' := Finset.card_insert_le (prop7EF n) (K.image (prop7Emb n))
          have h2' : (K.image (prop7Emb n)).card ≤ K.card := Finset.card_image_le
          omega
        have hf2_base : prop7F2 n ∉ base := by
          rw [Finset.mem_insert, not_or]
          exact ⟨h2e, prop7F2_notMem_range K⟩
        have hf3_base : prop7F3 n ∉ base := by
          rw [Finset.mem_insert, not_or]
          exact ⟨h3e, prop7F3_notMem_range K⟩
        have hbase_sum : ∑ x ∈ base, x = (g.1, ((s - 1 : ℕ) : ZMod 4)) := by
          rw [Finset.sum_insert (prop7EF_notMem_range hs K), prop7_sum_insert_ef, hJ_sum, hKs2]
          have hs1 : s - 2 + 1 = s - 1 := by omega
          rw [hs1]
        rcases zmod4_exhaust_mid s g.2 with h0 | h2 | h3 | h1
        · exact ⟨base, hbase_sub, hbase_card.trans (by omega), by rw [hbase_sum, ← h0]⟩
        · refine ⟨insert (prop7F2 n) base, Finset.insert_subset hf2A hbase_sub, ?_, ?_⟩
          · have h1' := Finset.card_insert_le (prop7F2 n) base; omega
          · rw [Finset.sum_insert hf2_base, hbase_sum]
            ext <;> simp [prop7F2, h2, add_comm]
        · refine ⟨insert (prop7F3 n) base, Finset.insert_subset hf3A hbase_sub, ?_, ?_⟩
          · have h1' := Finset.card_insert_le (prop7F3 n) base; omega
          · rw [Finset.sum_insert hf3_base, hbase_sum]
            ext <;> simp [prop7F3, h3, add_comm]
        · refine ⟨J.image (prop7Emb n), hImgA J, ?_, ?_⟩
          · exact (Finset.card_image_le).trans (by omega)
          · rw [prop7_sum_image, hJ_sum, hJs]
            have hs_eq : (s : ZMod 4) = ((s - 1 : ℕ) : ZMod 4) + 1 := by
              have hs1 : s - 1 + 1 = s := by omega
              calc (s : ZMod 4) = ((s - 1 + 1 : ℕ) : ZMod 4) := by rw [hs1]
                _ = ((s - 1 : ℕ) : ZMod 4) + 1 := by rw [Nat.cast_add, Nat.cast_one]
            exact Prod.ext rfl (h1.trans hs_eq.symm).symm

/-- **Proposition 9 (Section 4, lines 327–331)**: for every positive integer $s$, the group
$\mathbb{Z}_2^{2s-2} \times \mathbb{Z}_4$ has a perfect restricted $s$-basis of size $2s + 1$. -/
theorem exists_isPerfectRestrictedAddBasis_elemAbelian2_prod_zmod4 {s : ℕ} (hs : 0 < s) :
    ∃ A : Finset ((Fin (2 * s - 2) → ZMod 2) × ZMod 4),
      A.card = 2 * s + 1 ∧ IsPerfectRestrictedAddBasis A s := by
  refine ⟨prop7Set s, prop7Set_card hs,
    IsPerfectRestrictedAddBasis.of_card_group_eq (prop7_isRestrictedAddBasis hs) ?_⟩
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ZMod.card, prop7Set_card hs]
  have hpow4 : (2 : ℕ) ^ (2 * s - 2) * 4 = 2 ^ (2 * s) := by
    have h4 : (4 : ℕ) = 2 ^ 2 := rfl
    rw [h4, ← pow_add]
    congr 1
    omega
  rw [hpow4]
  have hfull := Nat.sum_range_choose (2 * s + 1)
  have hidx : 2 * s + 1 + 1 = (s + 1) + (s + 1) := by omega
  rw [hidx, Finset.range_add_eq_union (s + 1) (s + 1), Finset.sum_union, Finset.sum_map] at hfull
  · have hsym : (∑ x ∈ Finset.range (s + 1),
        (2 * s + 1).choose (addLeftEmbedding (s + 1) x)) =
        ∑ x ∈ Finset.range (s + 1), (2 * s + 1).choose x := by
      have h1 : (∑ x ∈ Finset.range (s + 1),
          (2 * s + 1).choose (addLeftEmbedding (s + 1) x)) =
          ∑ x ∈ Finset.range (s + 1), (2 * s + 1).choose (s + 1 - 1 - x) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' := Finset.mem_range.mp hx
        change (2 * s + 1).choose (s + 1 + x) = (2 * s + 1).choose (s + 1 - 1 - x)
        have hc := Nat.choose_symm (by omega : s + 1 + x ≤ 2 * s + 1)
        have hsub : 2 * s + 1 - (s + 1 + x) = s + 1 - 1 - x := by omega
        rw [hsub] at hc
        exact hc.symm
      rw [h1, Finset.sum_range_reflect (fun x ↦ (2 * s + 1).choose x) (s + 1)]
    rw [hsym, pow_succ', ← two_mul] at hfull
    omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx2 with ⟨y, _, rfl⟩
    have hx1' := Finset.mem_range.mp hx1
    change s + 1 + y < s + 1 at hx1'
    omega

end PropositionSeven

end Papers.arxiv_2211_13675
