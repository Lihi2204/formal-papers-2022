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

public import Papers.arxiv_2203_09918.Digraphs

import Mathlib.Data.Fintype.BigOperators

/-!
# Walk-Layer Cardinalities and Inclusion/Disjointness Structure

This module establishes the finite walk-layer and distance-layer API (`walkLayerFinset`,
`distLayerFinset`), subsequence helpers (`NetworkVertex.subseq`), and the technical lemmas of
Section 3.1 on walk-layer cardinalities, saturation (`Lemma tech-1`), and inclusion-vs-disjointness
dichotomies (`Lemma tech-2`) for `B(d, D)` and `K(d, D)`.

## Main declarations

- `walkLayerFinset`, `distLayerFinset`: finite-set counterparts of `walkLayer` and `distLayer`.
- `NetworkVertex.subseq_singleton`, `getElem_of_mem_walkLayer_one`,
  `subseq_of_mem_walkLayer_one`, `NetworkVertex.subseq_prefix_overlap`: sequence-slice helpers
  along arcs and walks.
- `card_walkLayerFinset`, `walkLayer_eq_univ_of_le`, `walkLayer_ne_univ_iff`: `Lemma tech-1`
  (exact walk-layer sizes `d ^ i` for `i ≤ D` and full reachability for `D ≤ i` in `B(d, D)` and
  `D + 1 ≤ i` in `K(d, D)`).
- `walkLayer_subset_or_disjoint_of_lt`, `walkLayer_subset_iff_seq_of_lt`,
  `walkLayer_subset_or_disjoint_of_lt_dim`, `walkLayer_subset_iff_seq_of_lt_dim`,
  `walkLayer_kautz_dim_inter`: `Lemma tech-2` (subset/disjointness dichotomies and exact `S_D`
  intersection sizes in `K(d, D)`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Section 3.1:
- `Lemma tech-1` (lines 604–611): `card_walkLayerFinset`, `walkLayer_eq_univ_of_le`,
  `walkLayer_ne_univ_iff`.
- `Lemma tech-2` (lines 615–639): `walkLayer_subset_or_disjoint_of_lt`,
  `walkLayer_subset_iff_seq_of_lt`, `walkLayer_subset_or_disjoint_of_lt_dim`,
  `walkLayer_subset_iff_seq_of_lt_dim`, `walkLayer_kautz_dim_inter`.

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2203_09918

open Finset

section SubseqAndFinsets

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

namespace NetworkVertex

lemma getElem_subseq (v : NetworkVertex kind α D) {a b k : ℕ}
    (hk : k < b - (a - 1)) (hkb : a - 1 + k < D) :
    (v.subseq a b)[k]'(by
      rw [subseq_eq_drop_take, List.length_take, List.length_drop, v.length_seq]
      omega) =
      v.seq[a - 1 + k]'(by rw [v.length_seq]; exact hkb) := by
  simp only [subseq_eq_drop_take, List.getElem_take, List.getElem_drop]

lemma subseq_singleton (v : NetworkVertex kind α D) {a : ℕ} (ha : 1 ≤ a) (haD : a ≤ D) :
    v.subseq a a = [v.seq[a - 1]'(by rw [v.length_seq]; omega)] := by
  apply List.ext_getElem
  · rw [length_subseq ha (le_refl a) haD, List.length_singleton]; omega
  · intro k _ hk2
    simp only [List.length_singleton] at hk2
    have hk0 : k = 0 := by omega
    subst hk0
    have h := v.getElem_subseq (a := a) (b := a) (k := 0) (by omega) (by omega)
    simp only [Nat.add_zero] at h
    exact h

lemma subseq_succ_tail (v : NetworkVertex kind α D) (i : ℕ) :
    v.subseq (i + 1) D = v.seq.drop i := by
  rw [subseq_eq_drop_take, Nat.add_sub_cancel]
  exact List.take_of_length_le (by simp [v.length_seq])

lemma subseq_prefix_overlap (v : NetworkVertex kind α D) {k i : ℕ} (hk : k ≤ i) (hi : i ≤ D) :
    v.subseq (k + 1) (D - (i - k)) = (v.seq.drop k).take (D - i) := by
  rw [subseq_eq_drop_take, Nat.add_sub_cancel]
  congr 1
  omega

end NetworkVertex

lemma getLast?_eq_some_getElem (v : NetworkVertex kind α D) (hD : 1 ≤ D) :
    v.seq.getLast? = some (v.seq[D - 1]'(by rw [v.length_seq]; omega)) := by
  have hne : v.seq ≠ [] := by
    intro h0; have hl := v.length_seq; rw [h0, List.length_nil] at hl; omega
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, Option.some.injEq]
  congr 1
  rw [v.length_seq]

lemma head?_eq_some_getElem (v : NetworkVertex kind α D) (hD : 1 ≤ D) :
    v.seq.head? = some (v.seq[0]'(by rw [v.length_seq]; omega)) := by
  have hne : v.seq ≠ [] := by
    intro h0; have hl := v.length_seq; rw [h0, List.length_nil] at hl; omega
  rw [List.head?_eq_some_head hne, List.head_eq_getElem]

lemma getElem_of_mem_walkLayer_one (hD : 1 ≤ D) {v w : NetworkVertex kind α D}
    (hw : w ∈ walkLayer kind D v 1) {j : ℕ} (hj : j + 1 < D) :
    w.seq[j]'(by rw [w.length_seq]; omega) =
      v.seq[j + 1]'(by rw [v.length_seq]; exact hj) := by
  rw [mem_walkLayer_iff_of_le hD hD] at hw
  have h1 : (w.seq.take (D - 1))[j]? = some (w.seq[j]'(by rw [w.length_seq]; omega)) := by
    rw [List.getElem?_take]
    split_ifs <;> [exact List.getElem?_eq_getElem _; omega]
  have h2 : (v.seq.drop 1)[j]? = some (v.seq[j + 1]'(by rw [v.length_seq]; exact hj)) := by
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by rw [v.length_seq]; omega)]
    congr 2; omega
  rw [← hw.1, h2, Option.some.injEq] at h1
  exact h1.symm

lemma subseq_of_mem_walkLayer_one (hD : 1 ≤ D) {v w : NetworkVertex kind α D}
    (hw : w ∈ walkLayer kind D v 1) {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ D - 1) :
    w.subseq a b = v.subseq (a + 1) (b + 1) := by
  by_cases hab : b < a
  · rw [NetworkVertex.subseq_eq_nil_of_lt ha hab,
      NetworkVertex.subseq_eq_nil_of_lt (by omega) (by omega)]
  · have hle : a ≤ b := by omega
    apply List.ext_getElem
    · rw [NetworkVertex.length_subseq ha hle (by omega),
        NetworkVertex.length_subseq (by omega) (by omega) (by omega)]
      omega
    · intro k hk1 _
      rw [NetworkVertex.length_subseq ha hle (by omega)] at hk1
      rw [w.getElem_subseq (by omega) (by omega),
        v.getElem_subseq (by omega) (by omega)]
      have heq := getElem_of_mem_walkLayer_one hD hw (j := a - 1 + k) (by omega)
      convert heq using 2
      omega

/-- Finite set `S_i(v)` of vertices reachable from `v` via an `i`-edge walk. -/
noncomputable def walkLayerFinset [Fintype α] (kind : NetworkKind) (D : ℕ)
    (v : NetworkVertex kind α D) (i : ℕ) : Finset (NetworkVertex kind α D) := by
  classical
  exact Finset.univ.filter (· ∈ walkLayer kind D v i)

@[simp, grind =]
lemma mem_walkLayerFinset [Fintype α] {v u : NetworkVertex kind α D} {i : ℕ} :
    u ∈ walkLayerFinset kind D v i ↔ u ∈ walkLayer kind D v i := by
  classical
  simp [walkLayerFinset]

lemma coe_walkLayerFinset [Fintype α] (v : NetworkVertex kind α D) (i : ℕ) :
    (walkLayerFinset kind D v i : Set (NetworkVertex kind α D)) = walkLayer kind D v i := by
  ext u; simp

@[simp]
lemma walkLayerFinset_zero [Fintype α] (v : NetworkVertex kind α D) :
    walkLayerFinset kind D v 0 = {v} := by
  ext u; simp [eq_comm]

/-- Finite set `S_i^⋆(v)` of vertices at exact directed distance `i` from `v`. -/
noncomputable def distLayerFinset [Fintype α] (kind : NetworkKind) (D : ℕ)
    (v : NetworkVertex kind α D) (i : ℕ) : Finset (NetworkVertex kind α D) := by
  classical
  exact Finset.univ.filter (· ∈ (networkDigraph kind α D).distLayer v i)

@[simp, grind =]
lemma mem_distLayerFinset [Fintype α] {v u : NetworkVertex kind α D} {i : ℕ} :
    u ∈ distLayerFinset kind D v i ↔ u ∈ (networkDigraph kind α D).distLayer v i := by
  classical
  simp [distLayerFinset]

lemma coe_distLayerFinset [Fintype α] (v : NetworkVertex kind α D) (i : ℕ) :
    (distLayerFinset kind D v i : Set (NetworkVertex kind α D)) =
      (networkDigraph kind α D).distLayer v i := by
  ext u; simp

lemma disjoint_distLayerFinset [Fintype α] (v : NetworkVertex kind α D) {i j : ℕ}
    (hij : i ≠ j) : Disjoint (distLayerFinset kind D v i) (distLayerFinset kind D v j) := by
  rw [Finset.disjoint_left]
  intro u hi hj
  exact Set.disjoint_left.mp ((networkDigraph kind α D).pairwise_disjoint_distLayer v hij)
    (mem_distLayerFinset.mp hi) (mem_distLayerFinset.mp hj)

lemma biUnion_distLayerFinset_eq_univ [Fintype α] [DecidableEq α]
    (v : NetworkVertex kind α D) :
    (Finset.range (D + 1)).biUnion (distLayerFinset kind D v) = Finset.univ := by
  have hsc := isStronglyConnected_networkDigraph kind α D
  ext (u : NetworkVertex kind α D)
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_distLayerFinset,
    hsc.mem_distLayer_iff_dist, Finset.mem_univ, iff_true]
  have hle : (networkDigraph kind α D).dist v u ≤ D := by
    rw [← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist]
    exact Digraph.edist_le_ediam.trans (ediam_networkDigraph_le kind α D)
  exact ⟨_, Nat.lt_succ_of_le hle, rfl⟩

lemma distLayerFinset_eq_sdiff [Fintype α] [DecidableEq α]
    (v : NetworkVertex kind α D) (i : ℕ) :
    distLayerFinset kind D v i =
      walkLayerFinset kind D v i \ (Finset.range i).biUnion (walkLayerFinset kind D v) := by
  ext (u : NetworkVertex kind α D)
  simp [distLayer_eq_walkLayer_sdiff]

end SubseqAndFinsets

section LemmaTech1

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

private lemma walkLayer_succ_eq_biUnion [Fintype α] [DecidableEq α] (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {k : ℕ} (hk : k < D) :
    walkLayerFinset kind D v (k + 1) =
      (walkLayerFinset kind D v k).biUnion (fun u ↦ walkLayerFinset kind D u 1) := by
  ext (z : NetworkVertex kind α D)
  simp only [mem_walkLayerFinset, Finset.mem_biUnion]
  constructor
  · intro hz
    have hz' := hz
    rw [mem_walkLayer_iff_of_le hD (by omega)] at hz
    have hvk_lt : k < v.seq.length := by rw [v.length_seq]; exact hk
    let u_seq : List α := v.seq[k]'hvk_lt :: z.seq.take (D - 1)
    have hu_len : u_seq.length = D := by
      simp only [u_seq, List.length_cons, List.length_take, z.length_seq]
      omega
    have hu_chain : kind = .kautz → u_seq.IsChain (· ≠ ·) := by
      intro hkind
      subst hkind
      refine List.isChain_cons.mpr ⟨fun y hy ↦ ?_, z.isChain_seq_of_kautz.take (D - 1)⟩
      rcases eq_or_lt_of_le (show k + 1 ≤ D by omega) with hkD | hkD
      · rcases eq_or_lt_of_le hD with rfl | hD2
        · simp at hy
        · have htake_ne : z.seq.take (D - 1) ≠ [] := by
            intro h0
            have hl := congrArg List.length h0
            rw [List.length_take_of_le (by rw [z.length_seq]; omega), List.length_nil] at hl
            omega
          have hy_eq : y = z.seq[0]'(by rw [z.length_seq]; omega) := by
            have hhd : (z.seq.take (D - 1)).head? =
                some (z.seq[0]'(by rw [z.length_seq]; omega)) := by
              rw [List.head?_eq_some_head htake_ne, List.head_eq_getElem, List.getElem_take]
            rw [hhd, Option.mem_some_iff] at hy
            exact hy.symm
          have hlast := hz.2 rfl hkD
          rw [getLast?_eq_some_getElem v hD, head?_eq_some_getElem z hD, ne_eq,
            Option.some.injEq] at hlast
          rw [hy_eq]
          convert hlast using 2
          omega
      · have hdz_len : 1 ≤ D - (k + 1) := by omega
        have htake_ne : z.seq.take (D - 1) ≠ [] := by
          intro h0
          have hl := congrArg List.length h0
          rw [List.length_take_of_le (by rw [z.length_seq]; omega), List.length_nil] at hl
          omega
        have hy_eq : y = z.seq[0]'(by rw [z.length_seq]; omega) := by
          have hhd : (z.seq.take (D - 1)).head? =
              some (z.seq[0]'(by rw [z.length_seq]; omega)) := by
            rw [List.head?_eq_some_head htake_ne, List.head_eq_getElem, List.getElem_take]
          rw [hhd, Option.mem_some_iff] at hy
          exact hy.symm
        have hz0 : z.seq[0]'(by rw [z.length_seq]; omega) =
            v.seq[k + 1]'(by rw [v.length_seq]; exact hkD) := by
          have ha : (z.seq.take (D - (k + 1)))[0]? =
              some (z.seq[0]'(by rw [z.length_seq]; omega)) := by
            rw [List.getElem?_take]
            split_ifs <;> [exact List.getElem?_eq_getElem (by rw [z.length_seq]; omega); omega]
          have hb : (v.seq.drop (k + 1))[0]? =
              some (v.seq[k + 1]'(by rw [v.length_seq]; exact hkD)) := by
            rw [List.getElem?_drop, List.getElem?_eq_getElem (by rw [v.length_seq]; omega)]
          rw [← hz.1, hb, Option.some.injEq] at ha
          exact ha.symm
        rw [hy_eq, hz0]
        exact List.isChain_iff_getElem.mp v.isChain_seq_of_kautz k
          (by rw [v.length_seq]; exact hkD)
    let u := NetworkVertex.mk kind u_seq hu_len hu_chain
    refine ⟨u, ?_, ?_⟩
    · rw [mem_walkLayer_iff_of_le hD hk.le]
      refine ⟨?_, fun _ hkD ↦ absurd hkD (by omega)⟩
      have hdrop : v.seq.drop k = v.seq[k]'hvk_lt :: v.seq.drop (k + 1) :=
        List.drop_eq_getElem_cons hvk_lt
      have hsub : u.seq.take (D - k) = v.seq[k]'hvk_lt :: z.seq.take (D - (k + 1)) := by
        have hdk : D - k = (D - (k + 1)) + 1 := by omega
        simp only [u, NetworkVertex.seq_mk, u_seq, hdk, List.take_succ_cons, List.take_take]
        congr 2
        omega
      rw [hdrop, hsub, hz.1]
    · rw [mem_walkLayer_iff_of_le hD hD]
      refine ⟨?_, ?_⟩
      · simp [u, u_seq]
      · intro hkind h1D
        subst hkind
        have hD1 : D = 1 := h1D.symm
        have hk0 : k = 0 := by omega
        have h1D' : k + 1 = D := by omega
        have hlast := hz.2 rfl h1D'
        have hu_last : u.seq.getLast? = v.seq.getLast? := by
          simp only [u, NetworkVertex.seq_mk, u_seq, hD1, Nat.sub_self, List.take_zero,
            List.getLast?_singleton]
          rw [getLast?_eq_some_getElem v hD]
          congr 2; omega
        rw [hu_last]
        exact hlast
  · rintro ⟨u, hu, hzu⟩
    exact walkLayer_add_subset hu hzu

private lemma pairwiseDisjoint_walkLayer_one [Fintype α] (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {k : ℕ} (hk : k < D) :
    (walkLayerFinset kind D v k : Set (NetworkVertex kind α D)).PairwiseDisjoint
      (fun u ↦ walkLayerFinset kind D u 1) := by
  intro u₁ hu₁ u₂ hu₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz₁ hz₂
  apply hne
  simp only [Finset.mem_coe, mem_walkLayerFinset] at hu₁ hu₂ hz₁ hz₂
  rw [mem_walkLayer_iff_of_le hD hk.le] at hu₁ hu₂
  rw [mem_walkLayer_iff_of_le hD hD] at hz₁ hz₂
  apply NetworkVertex.ext
  have hdrop1 : u₁.seq.drop 1 = u₂.seq.drop 1 := hz₁.1.trans hz₂.1.symm
  have htake1 : u₁.seq.take (D - k) = u₂.seq.take (D - k) := hu₁.1.symm.trans hu₂.1
  have hu₁_ne : u₁.seq ≠ [] := by
    intro h0; have hl := u₁.length_seq; rw [h0, List.length_nil] at hl; omega
  have hu₂_ne : u₂.seq ≠ [] := by
    intro h0; have hl := u₂.length_seq; rw [h0, List.length_nil] at hl; omega
  have hhead : u₁.seq.head hu₁_ne = u₂.seq.head hu₂_ne := by
    have ha : (u₁.seq.take (D - k))[0]? = some (u₁.seq.head hu₁_ne) := by
      rw [List.getElem?_take]
      split_ifs <;>
        [rw [List.getElem?_eq_getElem (by rw [u₁.length_seq]; omega), List.head_eq_getElem]; omega]
    have hb : (u₂.seq.take (D - k))[0]? = some (u₂.seq.head hu₂_ne) := by
      rw [List.getElem?_take]
      split_ifs <;>
        [rw [List.getElem?_eq_getElem (by rw [u₂.length_seq]; omega), List.head_eq_getElem]; omega]
    rw [htake1, hb, Option.some.injEq] at ha
    exact ha.symm
  have htail : u₁.seq.tail = u₂.seq.tail := by
    have ht1 : u₁.seq.drop 1 = u₁.seq.tail := by rcases u₁.seq with _ | ⟨_, _⟩ <;> rfl
    have ht2 : u₂.seq.drop 1 = u₂.seq.tail := by rcases u₂.seq with _ | ⟨_, _⟩ <;> rfl
    rw [← ht1, ← ht2, hdrop1]
  rw [← List.cons_head_tail hu₁_ne, ← List.cons_head_tail hu₂_ne, hhead, htail]

/-- **Lemma tech-1 (part 1)**: For `0 ≤ i ≤ D` (assuming `1 ≤ D` and
`Fintype.card α = alphabetCard kind d`), `|S_i(v)| = d ^ i`. -/
theorem card_walkLayerFinset [Fintype α] {d : ℕ} (hcard : Fintype.card α = alphabetCard kind d)
    (v : NetworkVertex kind α D) {i : ℕ} (hi : i ≤ D) :
    (walkLayerFinset kind D v i).card = d ^ i := by
  classical
  induction i with
  | zero => simp
  | succ k ih =>
    have hD : 1 ≤ D := by omega
    rw [walkLayer_succ_eq_biUnion hD v (by omega),
      Finset.card_biUnion (pairwiseDisjoint_walkLayer_one hD v (by omega))]
    have hout : ∀ u : NetworkVertex kind α D, (walkLayerFinset kind D u 1).card = d := by
      intro u
      have hreg := isRegularOfDegree_networkDigraph kind hD hcard
      rw [Digraph.isRegularOfDegree_iff] at hreg
      have hdeg := (hreg u).1
      rw [Digraph.outDegree_eq_card_filter] at hdeg
      have heq : walkLayerFinset kind D u 1 =
          Finset.univ.filter (fun w ↦ (networkDigraph kind α D).Adj u w) := by
        ext w; simp [walkLayer_one]
      rw [heq]
      exact hdeg
    simp only [hout, Finset.sum_const, smul_eq_mul, ih (by omega)]
    rw [pow_succ]

/-- **Lemma tech-1 (part 2)**: In `B(d, D)`, `S_i(v) = V` for all `i ≥ D`; in `K(d, D)`,
`S_i(v) = V` for all `i ≥ D + 1` (assuming `1 ≤ D` and `2 ≤ d`). -/
theorem walkLayer_eq_univ_of_le [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ}
    (hi : (kind = .deBruijn → D ≤ i) ∧ (kind = .kautz → D + 1 ≤ i)) :
    walkLayer kind D v i = Set.univ := by
  ext u
  simp only [Set.mem_univ, iff_true, mem_walkLayer_iff]
  have step_reach : ∀ (m : ℕ), ∃ v' : NetworkVertex kind α D,
      ∃ p : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v v', p.length = m := by
    intro m
    induction m with
    | zero => exact ⟨v, TauCeti.ArrowWalk.nil v, rfl⟩
    | succ m ih =>
      obtain ⟨v', p, hp⟩ := ih
      have hdeg : (walkLayerFinset kind D v' 1).Nonempty := by
        rw [← Finset.card_pos, card_walkLayerFinset hcard v' hD]
        exact pow_pos (by omega) 1
      obtain ⟨w, hw⟩ := hdeg
      rw [mem_walkLayerFinset, walkLayer_one, Digraph.mem_outNeighborSet_iff] at hw
      exact ⟨w, p.cons ⟨hw⟩, by simp [hp]⟩
  cases kind with
  | deBruijn =>
    have hiD : D ≤ i := hi.1 rfl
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
  | kautz =>
    have hiD : D + 1 ≤ i := hi.2 rfl
    obtain ⟨v', p, hp⟩ := step_reach (i - (D + 1))
    have hcard3 : 3 ≤ Fintype.card α := by rw [hcard, alphabetCard_kautz]; omega
    let v'' : Digraph.KautzVertex α D := v'
    let u'' : Digraph.KautzVertex α D := u
    obtain ⟨q, hq⟩ := Digraph.exists_arrowWalk_length_add_one_kautzDigraph hcard3 hD v'' u''
    let q' : TauCeti.ArrowWalk (networkDigraph .kautz α D).AdjHom v' u := q
    have hq' : q'.length = D + 1 := hq
    exact ⟨p.comp q', by simp [hp, hq']; omega⟩

lemma walkLayerFinset_eq_univ_of_le [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ}
    (hi : (kind = .deBruijn → D ≤ i) ∧ (kind = .kautz → D + 1 ≤ i)) :
    walkLayerFinset kind D v i = Finset.univ := by
  ext u
  simp [walkLayer_eq_univ_of_le hd hcard hD v hi]

lemma walkLayer_ne_univ_iff [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) (i : ℕ) :
    walkLayer kind D v i ≠ Set.univ ↔ i < D ∨ (kind = .kautz ∧ i = D) := by
  constructor
  · intro hne
    by_contra! hge
    apply hne
    apply walkLayer_eq_univ_of_le hd hcard hD v
    refine ⟨fun _ ↦ hge.1, fun hk ↦ ?_⟩
    have h1 := hge.1
    have h2 := hge.2 hk
    omega
  · intro hlt heq
    have hcard_eq : (walkLayerFinset kind D v i).card = Fintype.card (NetworkVertex kind α D) := by
      rw [← Finset.card_univ]
      congr 1
      ext u
      simp [heq]
    have hi : i ≤ D := by rcases hlt with h | ⟨_, rfl⟩ <;> omega
    rw [card_walkLayerFinset hcard v hi, card_networkVertex kind hD hcard] at hcard_eq
    cases kind with
    | deBruijn =>
      rcases hlt with hiD | ⟨hk, _⟩
      · simp only [vertexCount_deBruijn] at hcard_eq
        have hlt_pow : d ^ i < d ^ D := Nat.pow_lt_pow_right (by omega) hiD
        omega
      · cases hk
    | kautz =>
      simp only [vertexCount_kautz] at hcard_eq
      have h1 : d ^ i ≤ d ^ D := Nat.pow_le_pow_right (by omega) hi
      have h2 : 0 < d ^ (D - 1) := pow_pos (by omega) _
      omega

end LemmaTech1

section LemmaTech2

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- **Lemma tech-2 (part 1)**: For `0 ≤ k ≤ i < D` (`1 ≤ D`), either `S_k(v) ⊆ S_i(v')` or
`S_k(v) ∩ S_i(v') = ∅`, and `S_k(v) ⊆ S_i(v')` holds iff `v_{[k+1, D-(i-k)]} = v'_{[i+1, D]}`. -/
theorem walkLayer_subset_or_disjoint_of_lt (hD : 1 ≤ D) (v v' : NetworkVertex kind α D)
    {k i : ℕ} (hk : k ≤ i) (hi : i < D) :
    walkLayer kind D v k ⊆ walkLayer kind D v' i ∨
      Disjoint (walkLayer kind D v k) (walkLayer kind D v' i) := by
  by_cases heq : (v.seq.drop k).take (D - i) = v'.seq.drop i
  · left
    intro w hw
    rw [mem_walkLayer_iff_of_le hD (by omega)] at hw
    rw [mem_walkLayer_iff_of_le hD hi.le]
    refine ⟨?_, fun _ hiD ↦ absurd hiD (by omega)⟩
    have htake : w.seq.take (D - i) = (w.seq.take (D - k)).take (D - i) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [htake, ← hw.1, heq]
  · right
    rw [Set.disjoint_left]
    intro w hwk hwi
    rw [mem_walkLayer_iff_of_le hD (by omega)] at hwk
    rw [mem_walkLayer_iff_of_le hD hi.le] at hwi
    apply heq
    have htake : w.seq.take (D - i) = (w.seq.take (D - k)).take (D - i) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [hwk.1, ← htake, hwi.1]

theorem walkLayer_subset_iff_seq_of_lt [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v v' : NetworkVertex kind α D) {k i : ℕ} (hk : k ≤ i) (hi : i < D) :
    walkLayer kind D v k ⊆ walkLayer kind D v' i ↔
      v.subseq (k + 1) (D - (i - k)) = v'.subseq (i + 1) D := by
  have hne : (walkLayer kind D v k).Nonempty := by
    have hpos : 0 < (walkLayerFinset kind D v k).card := by
      rw [card_walkLayerFinset hcard v (by omega)]
      exact pow_pos (by omega) k
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, mem_walkLayerFinset.mp hw⟩
  constructor
  · intro hsub
    obtain ⟨w, hwk⟩ := hne
    have hwi := hsub hwk
    rw [mem_walkLayer_iff_of_le hD (by omega)] at hwk
    rw [mem_walkLayer_iff_of_le hD hi.le] at hwi
    rw [v.subseq_prefix_overlap hk hi.le, v'.subseq_succ_tail]
    have htake : w.seq.take (D - i) = (w.seq.take (D - k)).take (D - i) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [hwk.1, ← htake, hwi.1]
  · intro heq w hw
    rw [v.subseq_prefix_overlap hk hi.le, v'.subseq_succ_tail] at heq
    rw [mem_walkLayer_iff_of_le hD (by omega)] at hw
    rw [mem_walkLayer_iff_of_le hD hi.le]
    refine ⟨?_, fun _ hiD ↦ absurd hiD (by omega)⟩
    have htake : w.seq.take (D - i) = (w.seq.take (D - k)).take (D - i) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [htake, ← hw.1, heq]

theorem walkLayer_inter_nonempty_iff_subset_of_lt [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v v' : NetworkVertex kind α D) {k i : ℕ} (hk : k ≤ i) (hi : i < D) :
    (walkLayer kind D v k ∩ walkLayer kind D v' i).Nonempty ↔
      walkLayer kind D v k ⊆ walkLayer kind D v' i := by
  constructor
  · rintro ⟨w, hwk, hwi⟩
    rcases walkLayer_subset_or_disjoint_of_lt hD v v' hk hi with hsub | hdisj
    · exact hsub
    · exact False.elim (Set.disjoint_left.mp hdisj hwk hwi)
  · intro hsub
    have hpos : 0 < (walkLayerFinset kind D v k).card := by
      rw [card_walkLayerFinset hcard v (by omega)]
      exact pow_pos (by omega) k
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hwk := mem_walkLayerFinset.mp hw
    exact ⟨w, hwk, hsub hwk⟩

/-- **Lemma tech-2 (part 2)**: In `K(d, D)`, for `0 ≤ k < D` (`1 ≤ D`), either `S_k(v) ⊆ S_D(v')`
or `S_k(v) ∩ S_D(v') = ∅`, and `S_k(v) ⊆ S_D(v')` holds iff `v_{k+1} ≠ v'_D`. -/
theorem walkLayer_subset_or_disjoint_of_lt_dim (hD : 1 ≤ D)
    (v v' : NetworkVertex .kautz α D) {k : ℕ} (hk : k < D) :
    walkLayer .kautz D v k ⊆ walkLayer .kautz D v' D ∨
      Disjoint (walkLayer .kautz D v k) (walkLayer .kautz D v' D) := by
  by_cases hne : v.seq[k]'(by rw [v.length_seq]; exact hk) ≠
      v'.seq[D - 1]'(by rw [v'.length_seq]; omega)
  · left
    intro w hw
    rw [mem_walkLayer_iff_of_le hD hk.le] at hw
    rw [mem_walkLayer_iff_of_le hD (le_refl D)]
    refine ⟨by simp, fun _ _ hlast ↦ hne ?_⟩
    have hw0 : (w.seq.take (D - k))[0]? =
        some (w.seq[0]'(by rw [w.length_seq]; omega)) := by
      rw [List.getElem?_take]
      split_ifs <;> [exact List.getElem?_eq_getElem (by rw [w.length_seq]; omega); omega]
    have hvk : (v.seq.drop k)[0]? = some (v.seq[k]'(by rw [v.length_seq]; exact hk)) := by
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem]
    rw [← hw.1, hvk, Option.some.injEq] at hw0
    rw [getLast?_eq_some_getElem v' hD, head?_eq_some_getElem w hD, Option.some.injEq] at hlast
    exact hw0.trans hlast.symm
  · right
    push Not at hne
    rw [Set.disjoint_left]
    intro w hwk hwi
    rw [mem_walkLayer_iff_of_le hD hk.le] at hwk
    rw [mem_walkLayer_iff_of_le hD (le_refl D)] at hwi
    apply hwi.2 rfl rfl
    rw [getLast?_eq_some_getElem v' hD, head?_eq_some_getElem w hD, Option.some.injEq]
    have hw0 : (w.seq.take (D - k))[0]? =
        some (w.seq[0]'(by rw [w.length_seq]; omega)) := by
      rw [List.getElem?_take]
      split_ifs <;> [exact List.getElem?_eq_getElem (by rw [w.length_seq]; omega); omega]
    have hvk : (v.seq.drop k)[0]? = some (v.seq[k]'(by rw [v.length_seq]; exact hk)) := by
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem]
    rw [← hwk.1, hvk, Option.some.injEq] at hw0
    exact hne.symm.trans hw0

theorem walkLayer_subset_iff_seq_of_lt_dim [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) (hD : 1 ≤ D)
    (v v' : NetworkVertex .kautz α D) {k : ℕ} (hk : k < D) :
    walkLayer .kautz D v k ⊆ walkLayer .kautz D v' D ↔
      v.seq[k]'(by rw [v.length_seq]; exact hk) ≠
        v'.seq[D - 1]'(by rw [v'.length_seq]; omega) := by
  have hne : (walkLayer .kautz D v k).Nonempty := by
    have hpos : 0 < (walkLayerFinset .kautz D v k).card := by
      rw [card_walkLayerFinset hcard v hk.le]
      exact pow_pos (by omega) k
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, mem_walkLayerFinset.mp hw⟩
  constructor
  · intro hsub heq
    obtain ⟨w, hwk⟩ := hne
    have hwi := hsub hwk
    rw [mem_walkLayer_iff_of_le hD hk.le] at hwk
    rw [mem_walkLayer_iff_of_le hD (le_refl D)] at hwi
    apply hwi.2 rfl rfl
    rw [getLast?_eq_some_getElem v' hD, head?_eq_some_getElem w hD, Option.some.injEq]
    have hw0 : (w.seq.take (D - k))[0]? =
        some (w.seq[0]'(by rw [w.length_seq]; omega)) := by
      rw [List.getElem?_take]
      split_ifs <;> [exact List.getElem?_eq_getElem (by rw [w.length_seq]; omega); omega]
    have hvk : (v.seq.drop k)[0]? = some (v.seq[k]'(by rw [v.length_seq]; exact hk)) := by
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem]
    rw [← hwk.1, hvk, Option.some.injEq] at hw0
    exact heq.symm.trans hw0
  · intro hneq
    rcases walkLayer_subset_or_disjoint_of_lt_dim hD v v' hk with hsub | hdisj
    · exact hsub
    · exfalso
      obtain ⟨w, hwk⟩ := hne
      apply Set.disjoint_left.mp hdisj hwk
      rw [mem_walkLayer_iff_of_le hD hk.le] at hwk
      rw [mem_walkLayer_iff_of_le hD (le_refl D)]
      refine ⟨by simp, fun _ _ hlast ↦ hneq ?_⟩
      have hw0 : (w.seq.take (D - k))[0]? =
          some (w.seq[0]'(by rw [w.length_seq]; omega)) := by
        rw [List.getElem?_take]
        split_ifs <;> [exact List.getElem?_eq_getElem (by rw [w.length_seq]; omega); omega]
      have hvk : (v.seq.drop k)[0]? = some (v.seq[k]'(by rw [v.length_seq]; exact hk)) := by
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem]
      rw [← hwk.1, hvk, Option.some.injEq] at hw0
      rw [getLast?_eq_some_getElem v' hD, head?_eq_some_getElem w hD, Option.some.injEq] at hlast
      exact hw0.trans hlast.symm

theorem walkLayer_inter_nonempty_iff_subset_of_lt_dim [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) (hD : 1 ≤ D)
    (v v' : NetworkVertex .kautz α D) {k : ℕ} (hk : k < D) :
    (walkLayer .kautz D v k ∩ walkLayer .kautz D v' D).Nonempty ↔
      walkLayer .kautz D v k ⊆ walkLayer .kautz D v' D := by
  constructor
  · rintro ⟨w, hwk, hwi⟩
    rcases walkLayer_subset_or_disjoint_of_lt_dim hD v v' hk with hsub | hdisj
    · exact hsub
    · exact False.elim (Set.disjoint_left.mp hdisj hwk hwi)
  · intro hsub
    have hpos : 0 < (walkLayerFinset .kautz D v k).card := by
      rw [card_walkLayerFinset hcard v hk.le]
      exact pow_pos (by omega) k
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hwk := mem_walkLayerFinset.mp hw
    exact ⟨w, hwk, hsub hwk⟩

/-- **Lemma tech-2 (part 3)**: In `K(d, D)` (`1 ≤ D`, `2 ≤ d`), `S_D(v) ∩ S_D(v') ≠ ∅`;
moreover `v_D = v'_D` implies `S_D(v) = S_D(v')`, whereas `v_D ≠ v'_D` implies
`S_D(v) ≠ S_D(v')` and `|S_D(v) ∩ S_D(v')| = d ^ D - d ^ (D - 1)`. -/
theorem walkLayer_kautz_dim_inter [Fintype α] [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) (hD : 1 ≤ D)
    (v v' : NetworkVertex .kautz α D) :
    (walkLayer .kautz D v D ∩ walkLayer .kautz D v' D).Nonempty ∧
      (v.seq.getLast? = v'.seq.getLast? →
        walkLayer .kautz D v D = walkLayer .kautz D v' D) ∧
      (v.seq.getLast? ≠ v'.seq.getLast? →
        walkLayer .kautz D v D ≠ walkLayer .kautz D v' D ∧
          (walkLayerFinset .kautz D v D ∩ walkLayerFinset .kautz D v' D).card =
            d ^ D - d ^ (D - 1)) := by
  have hcompl_card : ∀ u : NetworkVertex .kautz α D,
      (walkLayerFinset .kautz D u D)ᶜ.card = d ^ (D - 1) := by
    intro u
    rw [Finset.card_compl, card_walkLayerFinset hcard u (le_refl D),
      card_networkVertex .kautz hD hcard, vertexCount_kautz]
    omega
  have hinter_card : v.seq.getLast? ≠ v'.seq.getLast? →
      (walkLayerFinset .kautz D v D ∩ walkLayerFinset .kautz D v' D).card =
        d ^ D - d ^ (D - 1) := by
    intro hneq
    have hdisj : Disjoint (walkLayerFinset .kautz D v D)ᶜ (walkLayerFinset .kautz D v' D)ᶜ := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_compl, mem_walkLayerFinset] at hw1 hw2
      have hdrop_eq : ∀ u : NetworkVertex .kautz α D,
          u.seq.drop D = w.seq.take (D - D) := by
        intro u
        simp [List.drop_eq_nil_of_le u.length_seq.le]
      have ha : v.seq.getLast? = w.seq.head? := by
        by_contra hne
        exact hw1 ((mem_walkLayer_iff_of_le (kind := .kautz) hD (le_refl D) v w).mpr
          ⟨hdrop_eq v, fun _ _ ↦ hne⟩)
      have hb : v'.seq.getLast? = w.seq.head? := by
        by_contra hne
        exact hw2 ((mem_walkLayer_iff_of_le (kind := .kautz) hD (le_refl D) v' w).mpr
          ⟨hdrop_eq v', fun _ _ ↦ hne⟩)
      exact hneq (ha.trans hb.symm)
    have hcomp :
        (walkLayerFinset .kautz D v D ∩ walkLayerFinset .kautz D v' D)ᶜ =
          (walkLayerFinset .kautz D v D)ᶜ ∪ (walkLayerFinset .kautz D v' D)ᶜ :=
      Finset.compl_inter _ _
    have htot := Finset.card_add_card_compl
      (walkLayerFinset .kautz D v D ∩ walkLayerFinset .kautz D v' D)
    rw [hcomp, Finset.card_union_of_disjoint hdisj, hcompl_card v, hcompl_card v',
      card_networkVertex .kautz hD hcard, vertexCount_kautz] at htot
    omega
  refine ⟨?_, ?_, ?_⟩
  · by_cases heq : v.seq.getLast? = v'.seq.getLast?
    · have hpos : 0 < (walkLayerFinset .kautz D v D).card := by
        rw [card_walkLayerFinset hcard v (le_refl D)]
        exact pow_pos (by omega) D
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have hmem : w ∈ walkLayer .kautz D v D := mem_walkLayerFinset.mp hw
      have hmem' : w ∈ walkLayer .kautz D v' D := by
        rw [mem_walkLayer_iff_of_le hD (le_refl D)] at hmem ⊢
        refine ⟨by simp [List.drop_eq_nil_of_le], fun hk hiD ↦ ?_⟩
        rw [← heq]
        exact hmem.2 hk hiD
      exact ⟨w, hmem, hmem'⟩
    · have hpos : 0 < (walkLayerFinset .kautz D v D ∩ walkLayerFinset .kautz D v' D).card := by
        rw [hinter_card heq]
        have hlt : d ^ (D - 1) < d ^ D :=
          Nat.pow_lt_pow_right (by omega) (Nat.sub_lt hD Nat.zero_lt_one)
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_inter, mem_walkLayerFinset, mem_walkLayerFinset] at hw
      exact ⟨w, hw⟩
  · intro heq
    ext w
    simp only [mem_walkLayer_iff_of_le hD (le_refl D),
      List.drop_eq_nil_of_le v.length_seq.le, List.drop_eq_nil_of_le v'.length_seq.le, heq]
  · intro hneq
    refine ⟨?_, hinter_card hneq⟩
    intro heq
    have h1 : (walkLayerFinset .kautz D v D ∩ walkLayerFinset .kautz D v' D).card =
        (walkLayerFinset .kautz D v D).card := by
      congr 1; ext w; simp [heq]
    rw [hinter_card hneq, card_walkLayerFinset hcard v (le_refl D)] at h1
    have hpos : 0 < d ^ (D - 1) := pow_pos (by omega) _
    have hle : d ^ (D - 1) ≤ d ^ D := Nat.pow_le_pow_right (by omega) (Nat.sub_le D 1)
    omega

end LemmaTech2

end Papers.arxiv_2203_09918
