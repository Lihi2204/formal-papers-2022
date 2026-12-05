module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep Fàbrega, Jaume Martí-Farré, Xavier
   Munoz, "Distance-layer structure of the De Bruijn and Kautz digraphs: analysis and
   application to deflection routing (with examples and remarks)", arXiv:2203.09918,
   https://arxiv.org/abs/2203.09918. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09918.WalkLayers

import Mathlib.Data.Fintype.BigOperators

/-!
# Minimal Walk Layers and Polynomial Distance-Layer Cardinalities

This module formalizes the maximal-proper-sublayer family `S_{k,i}(v)` (`minimalWalkLayer`,
Definition `def_S_kj`), its disjointness and sequence characterizations (Remarks `rem_def_S_kj`,
`rem_S_kj-bis`, `rem_S_kj-seq`, `void`), the minimal-layer decomposition of distance layers
`S_i^*(v) = S_i(v) \ ⋃_{k<i} S_{k,i}(v)` (`Lemma tech-4`), and the `{0, 1}`-coefficient
polynomial expression for `|S_i^*(v)|` (`Proposition propo 2.3`).

## Main declarations

- `minimalWalkLayer`, `minimalWalkLayerFinset`: minimal walk layer `S_{k,i}(v)` (`def_S_kj`).
- `minimalWalkLayer_self`, `minimalWalkLayer_pred_kautz`, `minimalWalkLayer_pred_deBruijn_dim`,
  `exists_minimalWalkLayer_pred_deBruijn_eq_self`,
  `exists_minimalWalkLayer_pred_deBruijn_eq_empty`: `Remark rem_def_S_kj` and the sharp `B(d, D)`
  boundary behavior at `i = D`.
- `minimalWalkLayer_iff_disjoint`, `minimalWalkLayer_eq_walkLayer_iff_subseq`,
  `minimalWalkLayer_pred_eq_walkLayer_iff`, `pairwiseDisjoint_minimalWalkLayer`:
  Remarks `rem_S_kj-bis`, `rem_S_kj-seq`, and `void`.
- `distLayer_eq_walkLayer_sdiff_minimalWalkLayer`: `Lemma tech-4`.
- `distLayerCoeff`, `card_distLayerFinset_add_sum`, `card_distLayerFinset_eq_poly`,
  `distLayerCoeff_pred_eq_one_iff`: `Proposition propo 2.3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Sections 2.2 and
3.2:
- `Definition def_S_kj` (lines 137–147): `minimalWalkLayer`, `mem_minimalWalkLayer_iff`.
- `Remark rem_def_S_kj` (lines 149–152): `minimalWalkLayer_self`, `minimalWalkLayer_pred_kautz`,
  `minimalWalkLayer_pred_deBruijn_dim`, `exists_minimalWalkLayer_pred_deBruijn_eq_self`,
  `exists_minimalWalkLayer_pred_deBruijn_eq_empty`.
- `Proposition propo 2.3` (lines 154–159, proof lines 883–895): `distLayerCoeff`,
  `card_distLayerFinset_add_sum`, `card_distLayerFinset_eq_poly`, `distLayerCoeff_pred_eq_one_iff`.
- `Remark rem_S_kj-bis`, `Remark rem_S_kj-seq`, `Remark void` (lines 643–663):
  `minimalWalkLayer_iff_disjoint`, `minimalWalkLayer_eq_walkLayer_iff_subseq`,
  `minimalWalkLayer_pred_eq_walkLayer_iff`, `pairwiseDisjoint_minimalWalkLayer`.
- `Lemma tech-4` (lines 669–682): `distLayer_eq_walkLayer_sdiff_minimalWalkLayer`.

## Formalization Notes

- In `Remark rem_def_S_kj` (line 151), `B(d, D)` has `S_{D-1,D}(v) = S_{D-1}(v) ≠ ∅` for all `v`
  when `i = D` (`minimalWalkLayer_pred_deBruijn_dim`); vertices with `S_{i-1,i}(v) = ∅` exist iff
  `i < D` (`exists_minimalWalkLayer_pred_deBruijn_eq_empty`).
- In `Remark rem_S_kj-seq` (line 655), at `i = D` and `k = D - 1` in `K(d, D)` (`1 ≤ D`), the
  sequence conditions hold vacuously even though `S_{D-1,D}(v) = ∅` (`minimalWalkLayer_pred_kautz`,
  witnessed concretely in `kautz_pred_dim_subseq_counterexample`);
  the equivalence holds for all remaining `(k, i)` pairs
  (`minimalWalkLayer_eq_walkLayer_iff_subseq`).
-/

@[expose] public section

namespace Papers.arxiv_2203_09918

open Finset

section BasicWalkLayerHelpers

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

lemma walkLayer_deBruijn_eq_univ_of_le (hD : 1 ≤ D) (v : NetworkVertex .deBruijn α D)
    {i : ℕ} (hi : D ≤ i) : walkLayer .deBruijn D v i = Set.univ := by
  ext u
  simp only [Set.mem_univ, iff_true, mem_walkLayer_iff]
  have step_reach : ∀ (m : ℕ), ∃ v' : NetworkVertex .deBruijn α D,
      ∃ p : TauCeti.ArrowWalk (networkDigraph .deBruijn α D).AdjHom v v', p.length = m := by
    intro m
    induction m with
    | zero => exact ⟨v, TauCeti.ArrowWalk.nil v, rfl⟩
    | succ m ih =>
      obtain ⟨v', p, hp⟩ := ih
      have a₀ : α := v'.seq[0]'(by rw [v'.length_seq]; omega)
      let w_seq : List α := v'.seq.drop 1 ++ [a₀]
      have hw_len : w_seq.length = D := by
        simp only [w_seq, List.length_append, List.length_drop, v'.length_seq,
          List.length_singleton]
        omega
      let w := NetworkVertex.mk .deBruijn w_seq hw_len (fun h ↦ by cases h)
      have hw1 : w ∈ walkLayer .deBruijn D v' 1 := by
        rw [mem_walkLayer_iff_of_le hD hD]
        refine ⟨?_, fun h ↦ by cases h⟩
        change v'.seq.drop 1 = (v'.seq.drop 1 ++ [a₀]).take (D - 1)
        have hl : (v'.seq.drop 1).length = D - 1 := by simp [v'.length_seq]
        rw [← hl, List.take_left]
      rw [walkLayer_one, Digraph.mem_outNeighborSet_iff] at hw1
      exact ⟨w, p.cons ⟨hw1⟩, by simp [hp]⟩
  obtain ⟨v', p, hp⟩ := step_reach (i - D)
  let v'' : DeBruijnVertex α D := v'
  let u'' : DeBruijnVertex α D := u
  let w : List α := v''.val ++ u''.val
  have hw : w.length = D + D := by simp [w, v''.length_val, u''.length_val]
  have htake : w.take D = v''.val := List.take_left' v''.length_val
  have hdrop : w.drop D = u''.val := List.drop_left' v''.length_val
  obtain ⟨q, hq⟩ := (exists_arrowWalk_deBruijnDigraph_iff_exists_word hD v'' u'').mpr
    ⟨w, hw, htake, hdrop⟩
  let q' : TauCeti.ArrowWalk (networkDigraph .deBruijn α D).AdjHom v' u := q
  have hq' : q'.length = D := hq
  exact ⟨p.comp q', by simp [hp, hq']; omega⟩

lemma walkLayer_nonempty_of_deBruijn (hD : 1 ≤ D) (v : NetworkVertex .deBruijn α D) (k : ℕ) :
    (walkLayer .deBruijn D v k).Nonempty := by
  induction k with
  | zero => exact ⟨v, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    have a₀ : α := u.seq[0]'(by rw [u.length_seq]; omega)
    let w_seq : List α := u.seq.drop 1 ++ [a₀]
    have hw_len : w_seq.length = D := by
      simp only [w_seq, List.length_append, List.length_drop, u.length_seq,
        List.length_singleton]
      omega
    let w := NetworkVertex.mk .deBruijn w_seq hw_len (fun h ↦ by cases h)
    have hw1 : w ∈ walkLayer .deBruijn D u 1 := by
      rw [mem_walkLayer_iff_of_le hD hD]
      refine ⟨?_, fun h ↦ by cases h⟩
      change u.seq.drop 1 = (u.seq.drop 1 ++ [a₀]).take (D - 1)
      have hl : (u.seq.drop 1).length = D - 1 := by simp [u.length_seq]
      rw [← hl, List.take_left]
    exact ⟨w, walkLayer_add_subset hu hw1⟩

lemma walkLayer_nonempty_of_nontrivial [Nontrivial α] (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) (k : ℕ) : (walkLayer kind D v k).Nonempty := by
  cases kind with
  | deBruijn => exact walkLayer_nonempty_of_deBruijn hD v k
  | kautz =>
    induction k with
    | zero => exact ⟨v, by simp⟩
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      let c : α := u.seq[D - 1]'(by rw [u.length_seq]; omega)
      obtain ⟨b, hb⟩ := exists_ne c
      let y : List α := u.seq.drop 1
      have hy_len : y.length = D - 1 := by simp [y, u.length_seq]
      have hy_chain : y.IsChain (· ≠ ·) := u.isChain_seq_of_kautz.drop 1
      have hu_ne : u.seq ≠ [] := by
        intro h0; have hl := u.length_seq; rw [h0, List.length_nil] at hl; omega
      have hy_last : ∀ x ∈ y.getLast?, x ≠ b := by
        intro x hx hxb
        have hy_ne : y ≠ [] := by
          intro hy0; rw [hy0, List.getLast?_nil] at hx; cases hx
        have hy_last_eq : y.getLast? = u.seq.getLast? := by
          rcases hu_eq : u.seq with _ | ⟨a, rest⟩
          · exact (hu_ne hu_eq).elim
          · have hrest_ne : rest ≠ [] := by
              intro hr; apply hy_ne; simp [y, hu_eq, hr]
            have hy_eq : y = rest := by simp [y, hu_eq]
            rw [hy_eq, List.getLast?_eq_some_getLast hrest_ne,
              List.getLast?_eq_some_getLast (List.cons_ne_nil a rest),
              List.getLast_cons hrest_ne]
        rw [hy_last_eq, getLast?_eq_some_getElem u hD, Option.mem_some_iff] at hx
        exact hb (hx.trans hxb).symm
      let w_seq : List α := y ++ [b]
      have hw_len : w_seq.length = D := by simp [w_seq, hy_len, hD]
      have hw_chain : List.IsChain (· ≠ ·) w_seq :=
        List.isChain_append.mpr ⟨hy_chain, .singleton _, fun x hx _ hz ↦ by
          rw [List.head?_singleton, Option.mem_some_iff] at hz
          rw [← hz]
          exact hy_last x hx⟩
      let w := NetworkVertex.mk .kautz w_seq hw_len (fun _ ↦ hw_chain)
      have hw1 : w ∈ walkLayer .kautz D u 1 := by
        rw [mem_walkLayer_iff_of_le hD hD]
        refine ⟨?_, fun _ h1D ↦ ?_⟩
        · change y = (y ++ [b]).take (D - 1)
          rw [← hy_len, List.take_left]
        · change u.seq.getLast? ≠ (y ++ [b]).head?
          have hy0 : y = [] := List.length_eq_zero_iff.mp (by rw [hy_len, ← h1D])
          have hhead_b : (y ++ [b]).head? = some b := by simp [hy0]
          rw [getLast?_eq_some_getElem u hD, hhead_b, ne_eq, Option.some.injEq]
          exact fun h ↦ hb h.symm
      exact ⟨w, walkLayer_add_subset hu hw1⟩

lemma nontrivial_of_mem_walkLayer_one_kautz (hD : 1 ≤ D)
    {v w : NetworkVertex .kautz α D} (hw : w ∈ walkLayer .kautz D v 1) : Nontrivial α := by
  rw [mem_walkLayer_iff_of_le hD hD] at hw
  rcases eq_or_lt_of_le hD with hD1 | hD2
  · have hlast := hw.2 rfl hD1
    rw [getLast?_eq_some_getElem v hD, head?_eq_some_getElem w hD, ne_eq,
      Option.some.injEq] at hlast
    exact ⟨⟨v.seq[D - 1]'(by rw [v.length_seq]; omega),
      w.seq[0]'(by rw [w.length_seq]; omega), hlast⟩⟩
  · have h01 := List.isChain_iff_getElem.mp v.isChain_seq_of_kautz 0
      (by rw [v.length_seq]; omega)
    exact ⟨⟨v.seq[0]'(by rw [v.length_seq]; omega),
      v.seq[1]'(by rw [v.length_seq]; omega), h01⟩⟩

lemma walkLayer_nonempty_of_mem_walkLayer_one (hD : 1 ≤ D) {v w : NetworkVertex kind α D}
    (hw : w ∈ walkLayer kind D v 1) (u : NetworkVertex kind α D) (k : ℕ) :
    (walkLayer kind D u k).Nonempty := by
  cases kind with
  | deBruijn => exact walkLayer_nonempty_of_deBruijn hD u k
  | kautz =>
    have : Nontrivial α := nontrivial_of_mem_walkLayer_one_kautz hD hw
    exact walkLayer_nonempty_of_nontrivial hD u k

end BasicWalkLayerHelpers

section MinimalWalkLayer

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- **Definition `def_S_kj`**: Maximal-proper-sublayer minimal walk layer `S_{k,i}(v)`.
For `0 ≤ k ≤ i ≤ D`, `S_{k,i}(v)` equals `S_k(v)` if `S_k(v) ⊆ S_i(v)` and `S_k(v) ⊈ S_j(v)`
for every `j` with `k < j < i` and `S_j(v) ⊆ S_i(v)`; otherwise it is `∅`. -/
def minimalWalkLayer (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v : NetworkVertex kind α D) (k i : ℕ) : Set (NetworkVertex kind α D) :=
  { u | k ≤ i ∧ i ≤ D ∧ u ∈ walkLayer kind D v k ∧
    walkLayer kind D v k ⊆ walkLayer kind D v i ∧
    ∀ j, k < j → j < i → walkLayer kind D v j ⊆ walkLayer kind D v i →
      ¬ (walkLayer kind D v k ⊆ walkLayer kind D v j) }

lemma mem_minimalWalkLayer_iff {v u : NetworkVertex kind α D} {k i : ℕ} :
    u ∈ minimalWalkLayer kind D v k i ↔
      k ≤ i ∧ i ≤ D ∧ u ∈ walkLayer kind D v k ∧
        walkLayer kind D v k ⊆ walkLayer kind D v i ∧
        ∀ j, k < j → j < i → walkLayer kind D v j ⊆ walkLayer kind D v i →
          ¬ (walkLayer kind D v k ⊆ walkLayer kind D v j) :=
  Iff.rfl

lemma minimalWalkLayer_eq_walkLayer_of_cond {v : NetworkVertex kind α D} {k i : ℕ}
    (hk : k ≤ i) (hi : i ≤ D) (hsub : walkLayer kind D v k ⊆ walkLayer kind D v i)
    (hmin : ∀ j, k < j → j < i → walkLayer kind D v j ⊆ walkLayer kind D v i →
      ¬ (walkLayer kind D v k ⊆ walkLayer kind D v j)) :
    minimalWalkLayer kind D v k i = walkLayer kind D v k := by
  ext u
  exact ⟨fun hu ↦ hu.2.2.1, fun hu ↦ ⟨hk, hi, hu, hsub, hmin⟩⟩

lemma minimalWalkLayer_eq_empty_of_not_cond {v : NetworkVertex kind α D} {k i : ℕ}
    (h : ¬ (k ≤ i ∧ i ≤ D ∧ walkLayer kind D v k ⊆ walkLayer kind D v i ∧
      ∀ j, k < j → j < i → walkLayer kind D v j ⊆ walkLayer kind D v i →
        ¬ (walkLayer kind D v k ⊆ walkLayer kind D v j))) :
    minimalWalkLayer kind D v k i = ∅ := by
  ext u
  simp only [mem_minimalWalkLayer_iff, Set.mem_empty_iff_false, iff_false]
  intro hu
  exact h ⟨hu.1, hu.2.1, hu.2.2.2.1, hu.2.2.2.2⟩

lemma minimalWalkLayer_subset_walkLayer (v : NetworkVertex kind α D) (k i : ℕ) :
    minimalWalkLayer kind D v k i ⊆ walkLayer kind D v k :=
  fun _ hu ↦ hu.2.2.1

lemma minimalWalkLayer_subset_target (v : NetworkVertex kind α D) (k i : ℕ) :
    minimalWalkLayer kind D v k i ⊆ walkLayer kind D v i :=
  fun _ hu ↦ hu.2.2.2.1 hu.2.2.1

lemma minimalWalkLayer_eq_walkLayer_of_nonempty {v : NetworkVertex kind α D} {k i : ℕ}
    (hne : (minimalWalkLayer kind D v k i).Nonempty) :
    minimalWalkLayer kind D v k i = walkLayer kind D v k := by
  obtain ⟨_, hki, hiD, _, hsub, hmin⟩ := hne
  exact minimalWalkLayer_eq_walkLayer_of_cond hki hiD hsub hmin

lemma minimalWalkLayer_self {v : NetworkVertex kind α D} {i : ℕ} (hi : i ≤ D) :
    minimalWalkLayer kind D v i i = walkLayer kind D v i :=
  minimalWalkLayer_eq_walkLayer_of_cond (le_refl i) hi Set.Subset.rfl fun _ h1 h2 _ _ ↦ by omega

/-- Finite-set version of `minimalWalkLayer kind D v k i`. -/
noncomputable def minimalWalkLayerFinset [Fintype α] (kind : NetworkKind) (D : ℕ)
    (v : NetworkVertex kind α D) (k i : ℕ) : Finset (NetworkVertex kind α D) := by
  classical
  exact Finset.univ.filter (· ∈ minimalWalkLayer kind D v k i)

@[simp, grind =]
lemma mem_minimalWalkLayerFinset [Fintype α] {v u : NetworkVertex kind α D} {k i : ℕ} :
    u ∈ minimalWalkLayerFinset kind D v k i ↔ u ∈ minimalWalkLayer kind D v k i := by
  classical
  simp [minimalWalkLayerFinset]

lemma coe_minimalWalkLayerFinset [Fintype α] (v : NetworkVertex kind α D) (k i : ℕ) :
    (minimalWalkLayerFinset kind D v k i : Set (NetworkVertex kind α D)) =
      minimalWalkLayer kind D v k i := by
  ext u; simp

lemma minimalWalkLayerFinset_eq_walkLayerFinset_of_nonempty [Fintype α]
    {v : NetworkVertex kind α D} {k i : ℕ}
    (hne : (minimalWalkLayer kind D v k i).Nonempty) :
    minimalWalkLayerFinset kind D v k i = walkLayerFinset kind D v k := by
  ext u
  simp [minimalWalkLayer_eq_walkLayer_of_nonempty hne]

lemma card_minimalWalkLayerFinset_of_nonempty [Fintype α] {d : ℕ}
    (hcard : Fintype.card α = alphabetCard kind d) {v : NetworkVertex kind α D} {k i : ℕ}
    (hne : (minimalWalkLayer kind D v k i).Nonempty) :
    (minimalWalkLayerFinset kind D v k i).card = d ^ k := by
  rw [minimalWalkLayerFinset_eq_walkLayerFinset_of_nonempty hne]
  obtain ⟨_, hki, hiD, _, _, _⟩ := hne
  exact card_walkLayerFinset hcard v (hki.trans hiD)

/-- **Remark `rem_def_S_kj` (Kautz part)**: In `K(d, D)`, `S_{i-1,i}(v) = ∅` for all `v` and
`1 ≤ i ≤ D` (assuming `2 ≤ d` so walk layers are nonempty). -/
theorem minimalWalkLayer_pred_kautz [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) (hD : 1 ≤ D)
    (v : NetworkVertex .kautz α D) {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    minimalWalkLayer .kautz D v (i - 1) i = ∅ := by
  apply minimalWalkLayer_eq_empty_of_not_cond
  rintro ⟨_, _, hsub, _⟩
  rcases eq_or_lt_of_le hiD with hi_eq | hi_lt
  · subst i
    rw [walkLayer_subset_iff_seq_of_lt_dim hd hcard hD v v (by omega)] at hsub
    exact hsub rfl
  · rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v v (by omega) hi_lt] at hsub
    have hsub_eq : v.subseq (i - 1 + 1) (D - (i - (i - 1))) = v.subseq i (D - 1) := by
      congr 1 <;> omega
    rw [hsub_eq] at hsub
    have hlen : 0 < (v.subseq i (D - 1)).length := by
      rw [v.length_subseq hi1 (by omega) (by omega)]; omega
    have h0 := congrArg (fun l : List α ↦ l[0]?) hsub
    have ha : (v.subseq i (D - 1))[0]? = some (v.seq[i - 1]'(by rw [v.length_seq]; omega)) := by
      rw [List.getElem?_eq_getElem hlen, v.getElem_subseq (by omega) (by omega)]
      congr 2
    have hb : (v.subseq (i + 1) D)[0]? = some (v.seq[i]'(by rw [v.length_seq]; omega)) := by
      have hlen2 : 0 < (v.subseq (i + 1) D).length := by
        rw [v.length_subseq (by omega) (by omega) (le_refl D)]; omega
      rw [List.getElem?_eq_getElem hlen2, v.getElem_subseq (by omega) (by omega)]
      congr 2
    rw [ha, hb, Option.some.injEq] at h0
    have hchain := List.isChain_iff_getElem.mp v.isChain_seq_of_kautz (i - 1)
      (by rw [v.length_seq]; omega)
    have hchain' : v.seq[i - 1]'(by rw [v.length_seq]; omega) ≠
        v.seq[i]'(by rw [v.length_seq]; omega) := by
      convert hchain using 2
      omega
    exact hchain' h0

/-- **Remark `rem_def_S_kj` (De Bruijn `i = D` correction)**: In `B(d, D)` (`1 ≤ D`),
`S_{D-1,D}(v) = S_{D-1}(v)` holds for *every* vertex `v`. -/
theorem minimalWalkLayer_pred_deBruijn_dim (hD : 1 ≤ D)
    (v : NetworkVertex .deBruijn α D) :
    minimalWalkLayer .deBruijn D v (D - 1) D = walkLayer .deBruijn D v (D - 1) := by
  apply minimalWalkLayer_eq_walkLayer_of_cond (by omega) (le_refl D)
  · rw [walkLayer_deBruijn_eq_univ_of_le hD v (le_refl D)]
    exact Set.subset_univ _
  · intro j hj1 hj2 _ _; omega

/-- **Remark `rem_def_S_kj` (repaired De Bruijn existence)**: In `B(d, D)` (`2 ≤ d`), for
`1 ≤ i ≤ D`, there exists a vertex `v` with `S_{i-1,i}(v) = S_{i-1}(v)`; and for `1 ≤ i < D`, there
exists a vertex `v` with `S_{i-1,i}(v) = ∅`. -/
theorem exists_minimalWalkLayer_pred_deBruijn_eq_self [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .deBruijn d) (hD : 1 ≤ D)
    {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    ∃ v : NetworkVertex .deBruijn α D,
      minimalWalkLayer .deBruijn D v (i - 1) i = walkLayer .deBruijn D v (i - 1) := by
  have hpos : 0 < Fintype.card α := by rw [hcard, alphabetCard_deBruijn]; omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
  let v := NetworkVertex.mkDeBruijn (List.replicate D a) List.length_replicate
  refine ⟨v, minimalWalkLayer_eq_walkLayer_of_cond (by omega) hiD ?_
    fun j hj1 hj2 _ _ ↦ by omega⟩
  rcases eq_or_lt_of_le hiD with hi_eq | hi_lt
  · subst i
    rw [walkLayer_deBruijn_eq_univ_of_le hD v (le_refl D)]; exact Set.subset_univ _
  · rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v v (by omega) hi_lt]
    have hsub_eq : v.subseq (i - 1 + 1) (D - (i - (i - 1))) = v.subseq i (D - 1) := by
      congr 1 <;> omega
    rw [hsub_eq]
    apply List.ext_getElem
    · rw [v.length_subseq hi1 (by omega) (by omega),
        v.length_subseq (by omega) (by omega) (le_refl D)]
      omega
    · intro k hk1 _
      rw [v.length_subseq hi1 (by omega) (by omega)] at hk1
      rw [v.getElem_subseq (by omega) (by omega), v.getElem_subseq (by omega) (by omega)]
      simp [v]

theorem exists_minimalWalkLayer_pred_deBruijn_eq_empty [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .deBruijn d) {i : ℕ} (hi1 : 1 ≤ i) (hiD : i < D) :
    ∃ v : NetworkVertex .deBruijn α D,
      minimalWalkLayer .deBruijn D v (i - 1) i = ∅ := by
  have hD : 1 ≤ D := by omega
  have hcard2 : 2 ≤ Fintype.card α := by rw [hcard, alphabetCard_deBruijn]; exact hd
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard2
  let l : List α := List.ofFn (fun k : Fin D ↦ if k.1 = i - 1 then a else b)
  let v := NetworkVertex.mkDeBruijn l List.length_ofFn
  refine ⟨v, minimalWalkLayer_eq_empty_of_not_cond ?_⟩
  rintro ⟨_, _, hsub, _⟩
  rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v v (by omega) hiD] at hsub
  have hsub_eq : v.subseq (i - 1 + 1) (D - (i - (i - 1))) = v.subseq i (D - 1) := by
    congr 1 <;> omega
  rw [hsub_eq] at hsub
  have h0 := congrArg (fun x : List α ↦ x[0]?) hsub
  have hlen1 : 0 < (v.subseq i (D - 1)).length := by
    rw [v.length_subseq hi1 (by omega) (by omega)]; omega
  have hlen2 : 0 < (v.subseq (i + 1) D).length := by
    rw [v.length_subseq (by omega) (by omega) (le_refl D)]; omega
  have ha : (v.subseq i (D - 1))[0]? = some a := by
    rw [List.getElem?_eq_getElem hlen1, v.getElem_subseq (by omega) (by omega)]
    simp [v, l, show i - 1 + 0 = i - 1 by omega]
  have hb : (v.subseq (i + 1) D)[0]? = some b := by
    rw [List.getElem?_eq_getElem hlen2, v.getElem_subseq (by omega) (by omega)]
    have hidx : (v.seq[i + 1 - 1 + 0]'(by rw [v.length_seq]; omega)) = b := by
      simp only [v, NetworkVertex.seq_mkDeBruijn, l, List.getElem_ofFn]
      split_ifs <;> [omega; rfl]
    rw [hidx]
  rw [ha, hb, Option.some.injEq] at h0
  exact hab h0

/-- **Remark `rem_S_kj-bis`**: For `0 ≤ k ≤ i ≤ D` (assuming `1 ≤ D`, `2 ≤ d`, `hcard`),
`S_{k,i}(v) = S_k(v)` if and only if `S_k(v) ⊆ S_i(v)` and `S_k(v)` is disjoint from `S_j(v)` for
all `k < j < i`. -/
theorem minimalWalkLayer_iff_disjoint [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {k i : ℕ} (hk : k ≤ i) (hi : i ≤ D) :
    minimalWalkLayer kind D v k i = walkLayer kind D v k ↔
      walkLayer kind D v k ⊆ walkLayer kind D v i ∧
        ∀ j, k < j → j < i → Disjoint (walkLayer kind D v k) (walkLayer kind D v j) := by
  have hne : (walkLayer kind D v k).Nonempty := by
    have hpos : 0 < (walkLayerFinset kind D v k).card := by
      rw [card_walkLayerFinset hcard v (hk.trans hi)]
      exact pow_pos (by omega) k
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, mem_walkLayerFinset.mp hw⟩
  constructor
  · intro heq
    obtain ⟨w, hwk⟩ := hne
    have hmem : w ∈ minimalWalkLayer kind D v k i := by rw [heq]; exact hwk
    refine ⟨hmem.2.2.2.1, fun j hkj hji ↦ ?_⟩
    rw [Set.disjoint_left]
    intro z hzk hzj
    have hjD : j < D := lt_of_lt_of_le hji hi
    have hsub_kj : walkLayer kind D v k ⊆ walkLayer kind D v j := by
      rcases walkLayer_subset_or_disjoint_of_lt hD v v hkj.le hjD with hsub | hdisj
      · exact hsub
      · exact False.elim (Set.disjoint_left.mp hdisj hzk hzj)
    have hsub_ji : walkLayer kind D v j ⊆ walkLayer kind D v i := by
      rcases eq_or_lt_of_le hi with hi_eq | hi_lt
      · rw [hi_eq] at hmem ⊢
        cases kind with
        | deBruijn =>
          rw [walkLayer_deBruijn_eq_univ_of_le hD v (le_refl D)]; exact Set.subset_univ _
        | kautz =>
          rcases walkLayer_subset_or_disjoint_of_lt_dim hD v v hjD with hsub | hdisj
          · exact hsub
          · exact False.elim (Set.disjoint_left.mp hdisj hzj (hmem.2.2.2.1 hzk))
      · rcases walkLayer_subset_or_disjoint_of_lt hD v v hji.le hi_lt with hsub | hdisj
        · exact hsub
        · exact False.elim (Set.disjoint_left.mp hdisj hzj (hmem.2.2.2.1 hzk))
    exact hmem.2.2.2.2 j hkj hji hsub_ji hsub_kj
  · rintro ⟨hsub, hdisj⟩
    refine minimalWalkLayer_eq_walkLayer_of_cond hk hi hsub fun j hkj hji _ hkj_sub ↦ ?_
    obtain ⟨w, hwk⟩ := hne
    exact Set.disjoint_left.mp (hdisj j hkj hji) hwk (hkj_sub hwk)

/-- **Remark `rem_S_kj-seq` (repaired general sequence criterion)**: For `0 ≤ k ≤ i ≤ D`,
excluding only the Kautz endpoint `(k, i) = (D - 1, D)` (`1 ≤ D`, `2 ≤ d`), we have
`S_{k,i}(v) = S_k(v)` iff `v_{[k+1, D-(i-k)]} = v_{[i+1, D]}` and
`v_{[k+1, D-(j-k)]} ≠ v_{[j+1, D]}` for all `k < j < i`. -/
theorem minimalWalkLayer_eq_walkLayer_iff_subseq [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {k i : ℕ} (hk : k ≤ i) (hi : i ≤ D)
    (hvalid : i < D ∨ kind = .deBruijn ∨ k + 1 < D ∨ k = D) :
    minimalWalkLayer kind D v k i = walkLayer kind D v k ↔
      v.subseq (k + 1) (D - (i - k)) = v.subseq (i + 1) D ∧
        ∀ j, k < j → j < i →
          v.subseq (k + 1) (D - (j - k)) ≠ v.subseq (j + 1) D := by
  rw [minimalWalkLayer_iff_disjoint hd hcard hD v hk hi]
  have hdisj_iff : (∀ j, k < j → j < i → Disjoint (walkLayer kind D v k) (walkLayer kind D v j)) ↔
      (∀ j, k < j → j < i → v.subseq (k + 1) (D - (j - k)) ≠ v.subseq (j + 1) D) := by
    refine forall₃_congr fun j hkj hji ↦ ?_
    have hjD : j < D := lt_of_lt_of_le hji hi
    have hnot : Disjoint (walkLayer kind D v k) (walkLayer kind D v j) ↔
        ¬ (walkLayer kind D v k ⊆ walkLayer kind D v j) := by
      constructor
      · intro hd_jk hsub
        have hpos : 0 < (walkLayerFinset kind D v k).card := by
          rw [card_walkLayerFinset hcard v (hk.trans hi)]
          exact pow_pos (by omega) k
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hwk := mem_walkLayerFinset.mp hw
        exact Set.disjoint_left.mp hd_jk hwk (hsub hwk)
      · intro hnsub
        rcases walkLayer_subset_or_disjoint_of_lt hD v v hkj.le hjD with hsub | hd_jk
        · exact absurd hsub hnsub
        · exact hd_jk
    rw [hnot, walkLayer_subset_iff_seq_of_lt hd hcard hD v v hkj.le hjD]
  rw [hdisj_iff]
  rcases eq_or_lt_of_le hi with hi_eq | hi_lt
  · subst i
    have hnil : v.subseq (k + 1) (D - (D - k)) = v.subseq (D + 1) D := by
      rcases eq_or_lt_of_le hk with rfl | hk_lt
      · simp
      · rw [NetworkVertex.subseq_eq_nil_of_lt (by omega) (by omega),
          NetworkVertex.subseq_eq_nil_of_lt (by omega) (by omega)]
    rcases hvalid with hlt | hdb | hklt | rfl
    · omega
    · subst hdb
      rw [walkLayer_deBruijn_eq_univ_of_le hD v (le_refl D)]
      simp [Set.subset_univ, hnil]
    · have hkD1 : k < D - 1 := by omega
      cases kind with
      | deBruijn =>
        rw [walkLayer_deBruijn_eq_univ_of_le hD v (le_refl D)]
        simp [Set.subset_univ, hnil]
      | kautz =>
        rw [walkLayer_subset_iff_seq_of_lt_dim hd hcard hD v v (by omega)]
        constructor
        · rintro ⟨_, hall⟩; exact ⟨hnil, hall⟩
        · rintro ⟨_, hall⟩
          refine ⟨fun heq ↦ hall (D - 1) hkD1 (by omega) ?_, hall⟩
          have hidx1 : v.subseq (k + 1) (D - (D - 1 - k)) = v.subseq (k + 1) (k + 1) := by
            congr 1; omega
          have h1 : v.subseq (k + 1) (k + 1) = [v.seq[k]'(by rw [v.length_seq]; omega)] :=
            v.subseq_singleton (by omega) (by omega)
          have h2 : v.subseq (D - 1 + 1) D = [v.seq[D - 1]'(by rw [v.length_seq]; omega)] :=
            v.subseq_singleton hD (le_refl D)
          rw [hidx1, h1, h2, heq]
    · simp only [Set.Subset.rfl, true_and, hnil]
  · rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v v hk hi_lt]

/-- **Remark `rem_S_kj-seq` (predecessor special case)**: For `1 ≤ i ≤ D`,
`S_{i-1,i}(v) = S_{i-1}(v)` iff `kind = .deBruijn` and all coordinates `v_i, ..., v_D` coincide. -/
theorem minimalWalkLayer_pred_eq_walkLayer_iff [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    minimalWalkLayer kind D v (i - 1) i = walkLayer kind D v (i - 1) ↔
      kind = .deBruijn ∧ ∀ m (hm1 : i - 1 ≤ m) (hmD : m < D),
        v.seq[m]'(by rw [v.length_seq]; exact hmD) =
          v.seq[i - 1]'(by rw [v.length_seq]; omega) := by
  have hi_add : i - 1 + 1 = i := by omega
  rcases eq_or_lt_of_le hiD with hi_eq | hi_lt
  · subst i
    cases kind with
    | deBruijn =>
      simp only [minimalWalkLayer_pred_deBruijn_dim hD v, true_iff, true_and]
      exact fun m hm1 hm2 ↦ by congr 1; omega
    | kautz =>
      have hempty := minimalWalkLayer_pred_kautz hd hcard hD v hi1 (le_refl D)
      have hne : (walkLayer .kautz D v (D - 1)).Nonempty := by
        have hpos : 0 < (walkLayerFinset .kautz D v (D - 1)).card := by
          rw [card_walkLayerFinset hcard v (by omega)]
          exact pow_pos (by omega) _
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, mem_walkLayerFinset.mp hw⟩
      rw [hempty]
      constructor
      · intro heq
        exfalso
        obtain ⟨w, hw⟩ := hne
        rw [← heq] at hw
        exact hw
      · rintro ⟨hk, _⟩; cases hk
  · have heq : minimalWalkLayer kind D v (i - 1) i = walkLayer kind D v (i - 1) ↔
        v.subseq i (D - 1) = v.subseq (i + 1) D := by
      have h := minimalWalkLayer_eq_walkLayer_iff_subseq hd hcard hD v (k := i - 1) (i := i)
        (by omega) hiD (Or.inl hi_lt)
      simp only [hi_add, show D - (i - (i - 1)) = D - 1 by omega] at h
      exact h.trans ⟨fun x ↦ x.1, fun x ↦ ⟨x, fun j hj1 hj2 ↦ by omega⟩⟩
    rw [heq]
    constructor
    · intro hseq
      have hall : ∀ m (hm1 : i - 1 ≤ m) (hm2 : m + 1 < D),
          v.seq[m]'(by rw [v.length_seq]; omega) =
            v.seq[m + 1]'(by rw [v.length_seq]; exact hm2) := by
        intro m hm1 hm2
        let k := m - (i - 1)
        have hlen1 : k < (v.subseq i (D - 1)).length := by
          rw [v.length_subseq hi1 (by omega) (by omega)]; omega
        have hlen2 : k < (v.subseq (i + 1) D).length := by
          rw [v.length_subseq (by omega) (by omega) (le_refl D)]; omega
        have ha := v.getElem_subseq (a := i) (b := D - 1) (k := k) (by omega) (by omega)
        have hb := v.getElem_subseq (a := i + 1) (b := D) (k := k) (by omega) (by omega)
        have hget : (v.subseq i (D - 1))[k]'hlen1 = (v.subseq (i + 1) D)[k]'hlen2 := by
          simp only [hseq]
        rw [ha, hb] at hget
        convert hget using 2 <;> omega
      have hconst : ∀ m (hm1 : i - 1 ≤ m) (hmD : m < D),
          v.seq[m]'(by rw [v.length_seq]; exact hmD) =
            v.seq[i - 1]'(by rw [v.length_seq]; omega) := by
        intro m hm1 hmD
        induction m with
        | zero =>
          have hi1' : i - 1 = 0 := by omega
          congr 1; exact hi1'.symm
        | succ m ih =>
          rcases eq_or_lt_of_le hm1 with hm_eq | hm_lt
          · congr 1; exact hm_eq.symm
          · exact (hall m (by omega) hmD).symm.trans (ih (by omega) (by omega))
      cases kind with
      | deBruijn => exact ⟨rfl, hconst⟩
      | kautz =>
        exfalso
        have hchain := List.isChain_iff_getElem.mp v.isChain_seq_of_kautz (i - 1)
          (by rw [v.length_seq]; omega)
        have hbad := hall (i - 1) (le_refl _) (by omega)
        have hchain' : v.seq[i - 1]'(by rw [v.length_seq]; omega) ≠
            v.seq[i - 1 + 1]'(by rw [v.length_seq]; omega) := hchain
        exact hchain' hbad
    · rintro ⟨_, hconst⟩
      apply List.ext_getElem
      · rw [v.length_subseq hi1 (by omega) (by omega),
          v.length_subseq (by omega) (by omega) (le_refl D)]
        omega
      · intro k hk1 _
        rw [v.length_subseq hi1 (by omega) (by omega)] at hk1
        rw [v.getElem_subseq (by omega) (by omega), v.getElem_subseq (by omega) (by omega)]
        rw [hconst (i - 1 + k) (by omega) (by omega),
          hconst (i + 1 - 1 + k) (by omega) (by omega)]

/-- **Remark `void`**: For distinct indices `k₁, k₂ ∈ {0, ..., i - 1}` (`i ≤ D`, `1 ≤ D`),
the minimal walk layers `S_{k₁,i}(v)` and `S_{k₂,i}(v)` are disjoint. -/
theorem pairwiseDisjoint_minimalWalkLayer (hD : 1 ≤ D) (v : NetworkVertex kind α D)
    {i : ℕ} (hi : i ≤ D) :
    (Finset.range i : Set ℕ).PairwiseDisjoint (fun k ↦ minimalWalkLayer kind D v k i) := by
  intro k₁ hk₁ k₂ hk₂ hne
  simp only [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
  rw [Function.onFun, Set.disjoint_left]
  intro w hw₁ hw₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hsub : walkLayer kind D v k₁ ⊆ walkLayer kind D v k₂ := by
      rcases walkLayer_subset_or_disjoint_of_lt hD v v hlt.le (lt_of_lt_of_le hk₂ hi) with
        hsub | hdisj
      · exact hsub
      · exact False.elim (Set.disjoint_left.mp hdisj hw₁.2.2.1 hw₂.2.2.1)
    exact hw₁.2.2.2.2 k₂ hlt hk₂ hw₂.2.2.2.1 hsub
  · have hsub : walkLayer kind D v k₂ ⊆ walkLayer kind D v k₁ := by
      rcases walkLayer_subset_or_disjoint_of_lt hD v v hlt.le (lt_of_lt_of_le hk₁ hi) with
        hsub | hdisj
      · exact hsub
      · exact False.elim (Set.disjoint_left.mp hdisj hw₂.2.2.1 hw₁.2.2.1)
    exact hw₂.2.2.2.2 k₁ hlt hk₁ hw₁.2.2.2.1 hsub

end MinimalWalkLayer

section LayerDecompositionAndTech4

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- **Lemma `tech-4`**: For `0 ≤ i ≤ D` (`1 ≤ D`),
`S_i^*(v) = S_i(v) \ ⋃_{k < i} S_{k,i}(v)`. -/
theorem distLayer_eq_walkLayer_sdiff_minimalWalkLayer (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ} (hi : i ≤ D) :
    (networkDigraph kind α D).distLayer v i =
      walkLayer kind D v i \ ⋃ k ∈ Finset.range i, minimalWalkLayer kind D v k i := by
  classical
  rw [distLayer_eq_walkLayer_sdiff]
  ext w
  simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and]
  constructor
  · rintro ⟨hwi, hno⟩
    exact ⟨hwi, fun k hk hmem ↦ hno k hk hmem.2.2.1⟩
  · rintro ⟨hwi, hno⟩
    refine ⟨hwi, fun k hk hwk ↦ ?_⟩
    let S : Finset ℕ := (Finset.range i).filter (fun m ↦
      walkLayer kind D v k ⊆ walkLayer kind D v m ∧
        walkLayer kind D v m ⊆ walkLayer kind D v i)
    have hki_sub : walkLayer kind D v k ⊆ walkLayer kind D v i := by
      rcases eq_or_lt_of_le hi with hi_eq | hi_lt
      · rw [hi_eq] at hwi ⊢
        cases kind with
        | deBruijn =>
          rw [walkLayer_deBruijn_eq_univ_of_le hD v (le_refl D)]
          exact Set.subset_univ _
        | kautz =>
          rcases walkLayer_subset_or_disjoint_of_lt_dim hD v v (k := k) (by omega) with
            hsub | hdisj
          · exact hsub
          · exact False.elim (Set.disjoint_left.mp hdisj hwk hwi)
      · rcases walkLayer_subset_or_disjoint_of_lt hD v v hk.le hi_lt with hsub | hdisj
        · exact hsub
        · exact False.elim (Set.disjoint_left.mp hdisj hwk hwi)
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, Set.Subset.rfl, hki_sub⟩
    have hSne : S.Nonempty := ⟨k, hkS⟩
    let k' := S.max' hSne
    have hk'_mem : k' ∈ Finset.range i ∧ walkLayer kind D v k ⊆ walkLayer kind D v k' ∧
        walkLayer kind D v k' ⊆ walkLayer kind D v i :=
      Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hk'_range : k' < i := Finset.mem_range.mp hk'_mem.1
    have hwk' : w ∈ walkLayer kind D v k' := hk'_mem.2.1 hwk
    apply hno k' hk'_range
    refine ⟨hk'_range.le, hi, hwk', hk'_mem.2.2, fun j hj1 hj2 hj_sub hkj_sub ↦ ?_⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj2, hk'_mem.2.1.trans hkj_sub,
      hj_sub⟩
    have hle := Finset.le_max' S j hjS
    omega

/-- Coefficient `a_k ∈ {0, 1}` in the polynomial formula for `|S_i^*(v)|`: `1` iff
`S_{k,i}(v) ≠ ∅`. -/
noncomputable def distLayerCoeff (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v : NetworkVertex kind α D) (i k : ℕ) : ℕ := by
  classical
  exact if (minimalWalkLayer kind D v k i).Nonempty then 1 else 0

lemma distLayerCoeff_eq_one_iff {v : NetworkVertex kind α D} {i k : ℕ} :
    distLayerCoeff kind D v i k = 1 ↔ (minimalWalkLayer kind D v k i).Nonempty := by
  classical
  simp only [distLayerCoeff]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma distLayerCoeff_eq_zero_iff {v : NetworkVertex kind α D} {i k : ℕ} :
    distLayerCoeff kind D v i k = 0 ↔ minimalWalkLayer kind D v k i = ∅ := by
  classical
  simp only [distLayerCoeff]
  split_ifs with h
  · simp [h.ne_empty]
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

lemma distLayerCoeff_le_one (v : NetworkVertex kind α D) (i k : ℕ) :
    distLayerCoeff kind D v i k ≤ 1 := by
  classical
  simp only [distLayerCoeff]
  split_ifs <;> omega

lemma distLayerCoeff_mem_zero_one (v : NetworkVertex kind α D) (i k : ℕ) :
    distLayerCoeff kind D v i k = 0 ∨ distLayerCoeff kind D v i k = 1 := by
  have h := distLayerCoeff_le_one v i k
  omega

/-- **Proposition `propo 2.3` (additive form)**: For `1 ≤ D`, `i ≤ D`, and `Fintype.card α =
alphabetCard kind d`, `|S_i^*(v)| + ∑_{k < i} a_k d^k = d^i`. -/
theorem card_distLayerFinset_add_sum [Fintype α] {d : ℕ}
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ} (hi : i ≤ D) :
    (distLayerFinset kind D v i).card +
        ∑ k ∈ Finset.range i, distLayerCoeff kind D v i k * d ^ k = d ^ i := by
  classical
  let U := (Finset.range i).biUnion (fun k ↦ minimalWalkLayerFinset kind D v k i)
  have hdisj_f : (Finset.range i : Set ℕ).PairwiseDisjoint
      (fun k ↦ minimalWalkLayerFinset kind D v k i) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_minimalWalkLayerFinset] at hw1 hw2
    exact Set.disjoint_left.mp (pairwiseDisjoint_minimalWalkLayer hD v hi hk₁ hk₂ hne) hw1 hw2
  have hsum_U : ∑ k ∈ Finset.range i, distLayerCoeff kind D v i k * d ^ k = U.card := by
    rw [Finset.card_biUnion hdisj_f]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hne : (minimalWalkLayer kind D v k i).Nonempty
    · rw [distLayerCoeff_eq_one_iff.mpr hne, one_mul,
        card_minimalWalkLayerFinset_of_nonempty hcard hne]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [distLayerCoeff_eq_zero_iff.mpr hne, zero_mul]
      have h0 : minimalWalkLayerFinset kind D v k i = ∅ := by
        ext w; simp [hne]
      rw [h0, Finset.card_empty]
  have hsub_U : U ⊆ walkLayerFinset kind D v i := by
    intro w hw
    simp only [U, Finset.mem_biUnion, Finset.mem_range, mem_minimalWalkLayerFinset] at hw
    obtain ⟨k, _, hwk⟩ := hw
    exact mem_walkLayerFinset.mpr (minimalWalkLayer_subset_target v k i hwk)
  have hsdiff_U : distLayerFinset kind D v i = walkLayerFinset kind D v i \ U := by
    ext w
    simp [U, distLayer_eq_walkLayer_sdiff_minimalWalkLayer hD v hi]
  rw [hsum_U, hsdiff_U, Finset.card_sdiff_add_card_eq_card hsub_U, card_walkLayerFinset hcard v hi]

/-- **Proposition `propo 2.3` (polynomial subtraction form)**:
`|S_i^*(v)| = d^i - ∑_{k < i} a_k d^k`. -/
theorem card_distLayerFinset_eq_poly [Fintype α] {d : ℕ}
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ} (hi : i ≤ D) :
    (distLayerFinset kind D v i).card =
      d ^ i - ∑ k ∈ Finset.range i, distLayerCoeff kind D v i k * d ^ k := by
  have h := card_distLayerFinset_add_sum hcard hD v hi
  omega

/-- **Proposition `propo 2.3` (leading coefficient `a_{i-1}`)**: For `1 ≤ i ≤ D` (`2 ≤ d`),
`a_{i-1} = 1` if and only if `G = B(d, D)` and `v_i = v_{i+1} = ⋯ = v_D`. -/
theorem distLayerCoeff_pred_eq_one_iff [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    distLayerCoeff kind D v i (i - 1) = 1 ↔
      kind = .deBruijn ∧ ∀ m (hm1 : i - 1 ≤ m) (hmD : m < D),
        v.seq[m]'(by rw [v.length_seq]; exact hmD) =
          v.seq[i - 1]'(by rw [v.length_seq]; omega) := by
  rw [distLayerCoeff_eq_one_iff]
  have hne : (walkLayer kind D v (i - 1)).Nonempty := by
    have hpos : 0 < (walkLayerFinset kind D v (i - 1)).card := by
      rw [card_walkLayerFinset hcard v (by omega)]
      exact pow_pos (by omega) _
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, mem_walkLayerFinset.mp hw⟩
  have hmin_iff : (minimalWalkLayer kind D v (i - 1) i).Nonempty ↔
      minimalWalkLayer kind D v (i - 1) i = walkLayer kind D v (i - 1) := by
    constructor
    · exact minimalWalkLayer_eq_walkLayer_of_nonempty
    · intro heq; rw [heq]; exact hne
  rw [hmin_iff]
  exact minimalWalkLayer_pred_eq_walkLayer_iff hd hcard hD v hi1 hiD

/-- **Boundary erratum witness (`main.tex` lines 393 and 655)**: In `K(d, D)` at `i = D` and
`k = D - 1` (`1 ≤ D`, `2 ≤ d` — witnessed concretely on `K(2, 2)` over `Fin 3`), the vacuous
subsequence condition `v_{[D, D-1]} = v_{[D+1, D]}` and `v_D = ⋯ = v_D` hold for every vertex `v`,
whereas `S_{D-1, D}(v) = ∅ ≠ S_{D-1}(v)` and `distLayerCoeff .kautz D v D (D - 1) = 0 ≠ 1`. -/
theorem kautz_pred_dim_subseq_counterexample :
    ∃ v : NetworkVertex .kautz (Fin 3) 2,
      Fintype.card (Fin 3) = alphabetCard .kautz 2 ∧
      v.subseq (1 + 1) (2 - (2 - 1)) = v.subseq (2 + 1) 2 ∧
      (∀ j, 1 < j → j < 2 →
        v.subseq (1 + 1) (2 - (j - 1)) ≠ v.subseq (j + 1) 2) ∧
      (∀ m (hm1 : 1 ≤ m) (hmD : m < 2),
        v.seq[m]'(by rw [v.length_seq]; exact hmD) =
          v.seq[1]'(by rw [v.length_seq]; omega)) ∧
      minimalWalkLayer .kautz 2 v 1 2 = ∅ ∧
      minimalWalkLayer .kautz 2 v 1 2 ≠ walkLayer .kautz 2 v 1 ∧
      distLayerCoeff .kautz 2 v 2 1 = 0 := by
  let v : NetworkVertex .kautz (Fin 3) 2 :=
    NetworkVertex.mkKautz [(0 : Fin 3), 1] rfl (by decide)
  have hcard : Fintype.card (Fin 3) = alphabetCard .kautz 2 := by decide
  have hempty : minimalWalkLayer .kautz 2 v 1 2 = ∅ :=
    minimalWalkLayer_pred_kautz (le_refl 2) hcard (by omega) v (by omega) (le_refl 2)
  have hne : (walkLayer .kautz 2 v 1).Nonempty := by
    have hpos : 0 < (walkLayerFinset .kautz 2 v 1).card := by
      rw [card_walkLayerFinset hcard v (by omega)]
      decide
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, mem_walkLayerFinset.mp hw⟩
  have hneq : minimalWalkLayer .kautz 2 v 1 2 ≠ walkLayer .kautz 2 v 1 := fun heq ↦ by
    obtain ⟨w, hw⟩ := hne
    rw [← heq, hempty] at hw
    exact hw
  refine ⟨v, hcard, ?_, fun j hj1 hj2 ↦ by omega, fun m hm1 hmD ↦ ?_, hempty, hneq,
    distLayerCoeff_eq_zero_iff.mpr hempty⟩
  · rw [NetworkVertex.subseq_eq_nil_of_lt (by omega) (by omega),
      NetworkVertex.subseq_eq_nil_of_lt (by omega) (by omega)]
  · congr 1; omega

end LayerDecompositionAndTech4

end Papers.arxiv_2203_09918
