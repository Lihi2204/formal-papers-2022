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

public import Papers.arxiv_2203_09918.EquivalenceClasses

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Distance-Layer Examples, K(d, 4) Vertex-Class Table, and Sharpness Remarks

Formalizes the `B(d, 7)` and `K(d, 10)` distance-layer examples, the five-class coefficient and
cardinality classification for `K(d, 4)`, and the degree-`2` counterexamples in `B(2, 4)` and
`B(2, 10)` (`main.tex`, `arXiv:2203.09918`, Section 2.1–2.2, lines
87–201, 241–262, 409–417), proved under standard Lean axioms.

## Main declarations
- `exampleB7Vertex`, `walkLayer_exampleB7Vertex_prefixes`, `distLayer_exampleB7Vertex_six`;
  `exampleK10Vertex`, `walkLayer_exampleK10Vertex_prefixes`, `distLayer_exampleK10Vertex_eight`.
- `kautz4ClassPred`, `kautz4ClassFinset`, `pairwiseDisjoint_kautz4ClassFinset`,
  `biUnion_kautz4ClassFinset`, `vertexClassesFinset_kautz_four`,
  `vertexClassesFinset_kautz_four_deg_two`,
  `card_kautz4ClassFinset_zero` .. `card_kautz4ClassFinset_four`, `kautz4TableCoeff`,
  `distLayerCoeff_of_mem_kautz4ClassFinset`, `kautz4DistLayerCard`,
  `card_distLayerFinset_of_mem_kautz4ClassFinset`.
- `rem1V`, `rem1W`, `distLayer_rem1_inter_eq_empty`, `rem2V`, `rem2W`,
  `distLayer_rem2_inter_eq_empty`.

## Formalization Notes
- `Example ex-K(d,4)` (`main.tex` line 406) lists `5` vertex classes in `K(d, 4)`; while
  `Example K(d,4)` (line 174) notes `d ≥ 3` for the 4-symbol class `V_5`, at `d = 2` (`|A| = 3`)
  `V_5 = ∅` and there are only `4` nonempty classes (`vertexClassesFinset_kautz_four_deg_two`).
- `Remark rem2-v2-second` (`main.tex` line 255) remarks in passing that for `3 ≤ k < 10` the only
  nonempty `S_{k,10}(w)` (`w = β α^8 β` in `B(2, 10)`) are `S_8(w)` and `S_9(w)`. In fact
  `S_{k,10}(w) = S_k(w) ≠ ∅` for all `1 ≤ k < 10` (`distLayer_rem2_inter_eq_empty`);
  `S_3(v) ⊈ S_{k,10}(w)` still holds for all `3 ≤ k < 10`, so `S_3^⋆(v) ∩ S_{10}^⋆(w) = ∅`.
-/

public section

namespace Papers.arxiv_2203_09918

open Finset

variable {kind : NetworkKind} {α : Type*} {d : ℕ}

private lemma three_le_card_of_ne₃ [Fintype α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : 3 ≤ Fintype.card α := by
  classical
  have h : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  exact h ▸ Finset.card_le_univ _
private lemma eq_or_eq_of_card_two [Fintype α] (hcard : Fintype.card α = 2) {a b : α}
    (hab : a ≠ b) (x : α) : x = a ∨ x = b := by
  classical
  simpa using (show x ∈ ({a, b} : Finset α) from
    (Finset.eq_univ_of_card _ ((Finset.card_pair hab).trans hcard.symm)).symm ▸ Finset.mem_univ x)
private lemma mem_walkLayer_iff_take {D i : ℕ} (hD : 1 ≤ D) (hi : i < D)
    (v u : NetworkVertex kind α D) :
    u ∈ walkLayer kind D v i ↔ u.seq.take (D - i) = v.seq.drop i := by
  rw [mem_walkLayer_iff_of_le hD hi.le]
  exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, fun _ hD' ↦ absurd hD' hi.ne⟩⟩
private lemma walkLayer_subset_of_drop {D k i : ℕ} (hD : 1 ≤ D) (hk : k ≤ i) (hi : i < D)
    {v v' : NetworkVertex kind α D} (h : (v.seq.drop k).take (D - i) = v'.seq.drop i) :
    walkLayer kind D v k ⊆ walkLayer kind D v' i := fun u hu ↦ by
  rw [mem_walkLayer_iff_take hD (lt_of_le_of_lt hk hi)] at hu; rw [mem_walkLayer_iff_take hD hi]
  have ht : u.seq.take (D - i) = (u.seq.take (D - k)).take (D - i) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [ht, hu, h]
private lemma walkLayer_inter_empty_of_drop {D k i : ℕ} (hD : 1 ≤ D) (hk : k ≤ i) (hi : i < D)
    {v v' : NetworkVertex kind α D} (hne : (v.seq.drop k).take (D - i) ≠ v'.seq.drop i) :
    walkLayer kind D v k ∩ walkLayer kind D v' i = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hk', hi'⟩ ↦ hne <| by
    rw [mem_walkLayer_iff_take hD (lt_of_le_of_lt hk hi)] at hk'
    rw [mem_walkLayer_iff_take hD hi] at hi'
    have ht : (u.seq.take (D - k)).take (D - i) = u.seq.take (D - i) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rwa [hk', hi'] at ht
private lemma walkLayer_subset_iff_drop_take [Fintype α] {D : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D) (v v' : NetworkVertex kind α D)
    {k i : ℕ} (hk : k ≤ i) (hi : i < D) :
    walkLayer kind D v k ⊆ walkLayer kind D v' i ↔
      (v.seq.drop k).take (D - i) = v'.seq.drop i := by
  rw [walkLayer_subset_iff_seq_of_lt hd hcard hD v v' hk hi,
    v.subseq_prefix_overlap hk hi.le, v'.subseq_succ_tail]
private lemma walkLayer_inter_eq_empty_iff_not_subset [Fintype α] {D : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D) (v v' : NetworkVertex kind α D)
    {k i : ℕ} (hk : k ≤ i) (hi : i < D) :
    walkLayer kind D v k ∩ walkLayer kind D v' i = ∅ ↔
      ¬ (walkLayer kind D v k ⊆ walkLayer kind D v' i) := by
  rw [← Set.not_nonempty_iff_eq_empty,
    walkLayer_inter_nonempty_iff_subset_of_lt hd hcard hD v v' hk hi]
private lemma minimalWalkLayer_nonempty_iff_eq [Fintype α] {D : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (v : NetworkVertex kind α D) {k i : ℕ}
    (hk : k ≤ i) (hi : i ≤ D) :
    (minimalWalkLayer kind D v k i).Nonempty ↔
      minimalWalkLayer kind D v k i = walkLayer kind D v k := by
  refine ⟨minimalWalkLayer_eq_walkLayer_of_nonempty, fun heq ↦ ?_⟩; rw [heq]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp
    (by rw [card_walkLayerFinset hcard v (hk.trans hi)]; exact pow_pos (by omega) k)
  exact ⟨w, mem_walkLayerFinset.mp hw⟩
private lemma minimalWalkLayer_eq_walkLayer_iff_not_subset [Fintype α] {D : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D) (v : NetworkVertex kind α D)
    {k i : ℕ} (hk : k ≤ i) (hi : i ≤ D) :
    minimalWalkLayer kind D v k i = walkLayer kind D v k ↔
      walkLayer kind D v k ⊆ walkLayer kind D v i ∧
        ∀ j, k < j → j < i → ¬ (walkLayer kind D v k ⊆ walkLayer kind D v j) := by
  rw [minimalWalkLayer_iff_disjoint hd hcard hD v hk hi]
  exact and_congr_right' (forall₃_congr fun j hkj hji ↦ by
    rw [Set.disjoint_iff_inter_eq_empty,
      walkLayer_inter_eq_empty_iff_not_subset hd hcard hD v v hkj.le (lt_of_lt_of_le hji hi)])
private lemma distLayerCoeff_eq_ite {D : ℕ} (v : NetworkVertex kind α D) (i k : ℕ) {P : Prop}
    [Decidable P] (hiff : distLayerCoeff kind D v i k = 1 ↔ P) :
    distLayerCoeff kind D v i k = if P then 1 else 0 := by
  rcases distLayerCoeff_mem_zero_one v i k with h0 | h1
  · exact h0.trans (ite_eq_right_iff.mpr fun hp ↦ by have := hiff.mpr hp; omega).symm
  · exact h1.trans (ite_eq_left_iff.mpr fun hnp ↦ absurd (hiff.mp h1) hnp).symm
private lemma sum_distLayerCoeff_of_iff {D : ℕ} (v : NetworkVertex kind α D) (d i : ℕ)
    {P : ℕ → Prop} [DecidablePred P] (hiff : ∀ k < i, distLayerCoeff kind D v i k = 1 ↔ P k) :
    ∑ k ∈ Finset.range i, distLayerCoeff kind D v i k * d ^ k =
      ∑ k ∈ Finset.range i, (if P k then 1 else 0) * d ^ k :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [distLayerCoeff_eq_ite v i k (hiff k (Finset.mem_range.mp hk))]
private lemma distLayer_eq_sdiff_of_inter {D i : ℕ} (v : NetworkVertex kind α D)
    {S : Set (NetworkVertex kind α D)}
    (h1 : ∀ k < i, ∀ u ∈ walkLayer kind D v k, u ∈ walkLayer kind D v i → u ∈ S)
    (h2 : ∀ u ∈ S, ∃ k < i, u ∈ walkLayer kind D v k) :
    (networkDigraph kind α D).distLayer v i = walkLayer kind D v i \ S := by
  rw [distLayer_eq_walkLayer_sdiff]; ext u
  simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range]
  exact and_congr_right fun hui ↦ not_congr
    ⟨fun ⟨k, hk, huk⟩ ↦ h1 k hk u huk hui, fun huS ↦ let ⟨k, hk, huk⟩ := h2 u huS; ⟨k, hk, huk⟩⟩
private lemma fin5_cases (r : Fin 5) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  fin_cases r <;> decide

/-! ### Examples `B(d, 7)` and `K(d, 10)` -/

/-- Vertex `v = α β β α β α β` in `B(d, 7)`. -/
def exampleB7Vertex (a b : α) : NetworkVertex .deBruijn α 7 :=
  NetworkVertex.mkDeBruijn [a, b, b, a, b, a, b] rfl
lemma exampleB7Vertex_def (a b : α) :
    exampleB7Vertex a b = NetworkVertex.mkDeBruijn [a, b, b, a, b, a, b] rfl := by rfl
@[simp, grind =] lemma seq_exampleB7Vertex (a b : α) :
    (exampleB7Vertex a b).seq = [a, b, b, a, b, a, b] := by rfl

/-- Prefix descriptions of `S_0(v) .. S_6(v)` and `S_2(v) ⊆ S_4(v)`, `S_1(v) ∩ S_4(v) = ∅`. -/
theorem walkLayer_exampleB7Vertex_prefixes (a b : α) :
    let v := exampleB7Vertex a b
    (∀ u : NetworkVertex .deBruijn α 7,
      (u ∈ walkLayer .deBruijn 7 v 0 ↔ u.seq = [a, b, b, a, b, a, b]) ∧
      (u ∈ walkLayer .deBruijn 7 v 1 ↔ u.seq.take 6 = [b, b, a, b, a, b]) ∧
      (u ∈ walkLayer .deBruijn 7 v 2 ↔ u.seq.take 5 = [b, a, b, a, b]) ∧
      (u ∈ walkLayer .deBruijn 7 v 3 ↔ u.seq.take 4 = [a, b, a, b]) ∧
      (u ∈ walkLayer .deBruijn 7 v 4 ↔ u.seq.take 3 = [b, a, b]) ∧
      (u ∈ walkLayer .deBruijn 7 v 5 ↔ u.seq.take 2 = [a, b]) ∧
      (u ∈ walkLayer .deBruijn 7 v 6 ↔ u.seq.take 1 = [b])) ∧
    walkLayer .deBruijn 7 v 2 ⊆ walkLayer .deBruijn 7 v 4 ∧
    (a ≠ b → walkLayer .deBruijn 7 v 1 ∩ walkLayer .deBruijn 7 v 4 = ∅) := by
  refine ⟨fun u ↦ ⟨by rw [mem_walkLayer_iff_take (by omega) (by omega),
    List.take_of_length_le (by simp)]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    walkLayer_subset_of_drop (by omega) (by omega) (by omega) rfl,
    fun hab ↦ walkLayer_inter_empty_of_drop (by omega) (by omega) (by omega) (by simp [hab])⟩
  all_goals rw [mem_walkLayer_iff_take (by omega) (by omega)]; rfl

/-- Vertex `v = α β γ α β γ α β α β` in `K(d, 10)` for pairwise distinct symbols `a, b, c`. -/
def exampleK10Vertex {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    NetworkVertex .kautz α 10 :=
  NetworkVertex.mkKautz [a, b, c, a, b, c, a, b, a, b] rfl
    (by simp [hab, hab.symm, hac.symm, hbc])
lemma exampleK10Vertex_def {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    exampleK10Vertex hab hac hbc = NetworkVertex.mkKautz [a, b, c, a, b, c, a, b, a, b] rfl
      (by simp [hab, hab.symm, hac.symm, hbc]) := by rfl
@[simp, grind =] lemma seq_exampleK10Vertex {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (exampleK10Vertex hab hac hbc).seq = [a, b, c, a, b, c, a, b, a, b] := by rfl

/-- Prefix descriptions of `S_0(v) .. S_8(v)` and pairwise disjointness of `S_0, S_3, S_6`. -/
theorem walkLayer_exampleK10Vertex_prefixes {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    let v := exampleK10Vertex hab hac hbc
    (∀ u : NetworkVertex .kautz α 10,
      (u ∈ walkLayer .kautz 10 v 0 ↔ u.seq = [a, b, c, a, b, c, a, b, a, b]) ∧
      (u ∈ walkLayer .kautz 10 v 1 ↔ u.seq.take 9 = [b, c, a, b, c, a, b, a, b]) ∧
      (u ∈ walkLayer .kautz 10 v 2 ↔ u.seq.take 8 = [c, a, b, c, a, b, a, b]) ∧
      (u ∈ walkLayer .kautz 10 v 3 ↔ u.seq.take 7 = [a, b, c, a, b, a, b]) ∧
      (u ∈ walkLayer .kautz 10 v 4 ↔ u.seq.take 6 = [b, c, a, b, a, b]) ∧
      (u ∈ walkLayer .kautz 10 v 5 ↔ u.seq.take 5 = [c, a, b, a, b]) ∧
      (u ∈ walkLayer .kautz 10 v 6 ↔ u.seq.take 4 = [a, b, a, b]) ∧
      (u ∈ walkLayer .kautz 10 v 7 ↔ u.seq.take 3 = [b, a, b]) ∧
      (u ∈ walkLayer .kautz 10 v 8 ↔ u.seq.take 2 = [a, b])) ∧
    walkLayer .kautz 10 v 0 ∩ walkLayer .kautz 10 v 3 = ∅ ∧
    walkLayer .kautz 10 v 0 ∩ walkLayer .kautz 10 v 6 = ∅ ∧
    walkLayer .kautz 10 v 3 ∩ walkLayer .kautz 10 v 6 = ∅ := by
  refine ⟨fun u ↦ ⟨by rw [mem_walkLayer_iff_take (by omega) (by omega),
    List.take_of_length_le (by simp)]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    walkLayer_inter_empty_of_drop (by omega) (by omega) (by omega) (by simp [hac.symm]),
    walkLayer_inter_empty_of_drop (by omega) (by omega) (by omega) (by simp [hac.symm]),
    walkLayer_inter_empty_of_drop (by omega) (by omega) (by omega) (by simp [hac.symm])⟩
  all_goals rw [mem_walkLayer_iff_take (by omega) (by omega)]; rfl

/-- Complete walk-layer, minimal-layer, coefficient, and cardinality structure for `B(d, 7)`. -/
theorem distLayer_exampleB7Vertex_six [Fintype α]
    (hcard : Fintype.card α = alphabetCard .deBruijn d) {a b : α} (hab : a ≠ b) :
    let v := exampleB7Vertex a b
    (∀ k < 6, (walkLayer .deBruijn 7 v k ⊆ walkLayer .deBruijn 7 v 6 ↔ k = 1 ∨ k = 2 ∨ k = 4) ∧
        (walkLayer .deBruijn 7 v k ∩ walkLayer .deBruijn 7 v 6 = ∅ ↔ k = 0 ∨ k = 3 ∨ k = 5)) ∧
      (networkDigraph .deBruijn α 7).distLayer v 6 = walkLayer .deBruijn 7 v 6 \
        (walkLayer .deBruijn 7 v 1 ∪ walkLayer .deBruijn 7 v 2 ∪ walkLayer .deBruijn 7 v 4) ∧
      (networkDigraph .deBruijn α 7).distLayer v 6 =
        walkLayer .deBruijn 7 v 6 \ (walkLayer .deBruijn 7 v 1 ∪ walkLayer .deBruijn 7 v 4) ∧
      (∀ k < 6, minimalWalkLayer .deBruijn 7 v k 6 =
        if k = 1 ∨ k = 4 then walkLayer .deBruijn 7 v k else ∅) ∧
      (∀ k < 6, distLayerCoeff .deBruijn 7 v 6 k = 1 ↔ k = 1 ∨ k = 4) ∧
      (∀ i ≤ 6, (walkLayerFinset .deBruijn 7 v i).card = d ^ i) ∧
      (distLayerFinset .deBruijn 7 v 6).card = d ^ 6 - d ^ 4 - d ∧
      (distLayerFinset .deBruijn 7 v 6).card + d ^ 4 + d = d ^ 6 := by
  dsimp only; have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  have hd : 2 ≤ d := by rwa [hcard, alphabetCard_deBruijn] at h2
  have hs24 := (walkLayer_exampleB7Vertex_prefixes a b).2.1
  set v := exampleB7Vertex a b; let l := walkLayer .deBruijn 7 v
  have hsub (k : ℕ) (hk : k < 6) : l k ⊆ l 6 ↔ k = 1 ∨ k = 2 ∨ k = 4 := by
    rw [walkLayer_subset_iff_drop_take hd hcard (by omega) v v hk.le (by omega),
      seq_exampleB7Vertex]; interval_cases k <;> simp [hab]
  have hem (k : ℕ) (hk : k < 6) : l k ∩ l 6 = ∅ ↔ k = 0 ∨ k = 3 ∨ k = 5 := by
    rw [walkLayer_inter_eq_empty_iff_not_subset hd hcard (by omega) v v hk.le (by omega),
      hsub k hk]; omega
  have heq1 : (networkDigraph .deBruijn α 7).distLayer v 6 = l 6 \ (l 1 ∪ l 2 ∪ l 4) :=
    distLayer_eq_sdiff_of_inter v (fun k hk u huk hu6 ↦ by
      by_cases h124 : k = 1 ∨ k = 2 ∨ k = 4
      · rcases h124 with rfl | rfl | rfl; exacts [.inl (.inl huk), .inl (.inr huk), .inr huk]
      · exact False.elim (show u ∈ (∅ : Set _) from (hem k hk).mpr (by omega) ▸ ⟨huk, hu6⟩))
      (by rintro u ((h1 | h2) | h4)
          exacts [⟨1, by omega, h1⟩, ⟨2, by omega, h2⟩, ⟨4, by omega, h4⟩])
  have hmin (k : ℕ) (hk : k < 6) :
      minimalWalkLayer .deBruijn 7 v k 6 = if k = 1 ∨ k = 4 then l k else ∅ := by
    by_cases hk14 : k = 1 ∨ k = 4
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hk14).elim,
        minimalWalkLayer_eq_walkLayer_iff_not_subset hd hcard (by omega) v hk.le (by omega)]
      refine ⟨(hsub k hk).mpr (by omega), fun j hkj hj6 ↦ ?_⟩
      rw [walkLayer_subset_iff_drop_take hd hcard (by omega) v v hkj.le (by omega),
        seq_exampleB7Vertex]; rcases hk14 with rfl | rfl <;> interval_cases j <;>
        simp [hab, hab.symm]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk14 h).elim]
      refine minimalWalkLayer_eq_empty_of_not_cond fun ⟨_, _, hs, hm⟩ ↦ ?_
      rcases (hsub k hk).mp hs with rfl | rfl | rfl
      exacts [hk14 (.inl rfl), hm 4 (by omega) (by omega)
        ((hsub 4 (by omega)).mpr (.inr (.inr rfl))) hs24, hk14 (.inr rfl)]
  have hiff (k : ℕ) (hk : k < 6) : distLayerCoeff .deBruijn 7 v 6 k = 1 ↔ k = 1 ∨ k = 4 := by
    rw [distLayerCoeff_eq_one_iff]; by_cases hk14 : k = 1 ∨ k = 4
    · rw [minimalWalkLayer_nonempty_iff_eq hd hcard v hk.le (by omega), hmin k hk]
      simp [hk14]; rfl
    · rw [hmin k hk]; simp [hk14]
  have hpoly := card_distLayerFinset_eq_poly hcard (by omega) v (i := 6) (by omega)
  have hadd := card_distLayerFinset_add_sum hcard (by omega) v (i := 6) (by omega)
  rw [sum_distLayerCoeff_of_iff v d 6 hiff] at hpoly hadd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceEqDiff, or_self, or_false,
    or_true, ↓reduceIte, zero_mul, one_mul, add_zero, zero_add, pow_one] at hpoly hadd
  exact ⟨fun k hk ↦ ⟨hsub k hk, hem k hk⟩, heq1,
    heq1.trans (by ext u; simp only [Set.mem_sdiff, Set.mem_union]; tauto),
    hmin, hiff, fun i hi ↦ card_walkLayerFinset hcard v (by omega), by omega, by omega⟩

/-- Complete walk-layer, minimal-layer, coefficient, and cardinality structure for `K(d, 10)`. -/
theorem distLayer_exampleK10Vertex_eight [Fintype α]
    (hcard : Fintype.card α = alphabetCard .kautz d) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let v := exampleK10Vertex hab hac hbc
    (∀ k < 8, (walkLayer .kautz 10 v k ⊆ walkLayer .kautz 10 v 8 ↔ k = 0 ∨ k = 3 ∨ k = 6) ∧
        (walkLayer .kautz 10 v k ∩ walkLayer .kautz 10 v 8 = ∅ ↔
          k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 7)) ∧
      (networkDigraph .kautz α 10).distLayer v 8 = walkLayer .kautz 10 v 8 \
        (walkLayer .kautz 10 v 0 ∪ walkLayer .kautz 10 v 3 ∪ walkLayer .kautz 10 v 6) ∧
      (∀ k < 8, minimalWalkLayer .kautz 10 v k 8 =
        if k = 0 ∨ k = 3 ∨ k = 6 then walkLayer .kautz 10 v k else ∅) ∧
      (∀ k < 8, distLayerCoeff .kautz 10 v 8 k = 1 ↔ k = 0 ∨ k = 3 ∨ k = 6) ∧
      (∀ i ≤ 8, (walkLayerFinset .kautz 10 v i).card = d ^ i) ∧
      (distLayerFinset .kautz 10 v 8).card = d ^ 8 - d ^ 6 - d ^ 3 - 1 ∧
      (distLayerFinset .kautz 10 v 8).card + d ^ 6 + d ^ 3 + 1 = d ^ 8 ∧
      ∀ v' ∈ vertexClass .kautz 10 v,
        (distLayerFinset .kautz 10 v' 8).card = d ^ 8 - d ^ 6 - d ^ 3 - 1 := by
  dsimp only; have h3 := three_le_card_of_ne₃ hab hac hbc
  have hd : 2 ≤ d := by rw [hcard, alphabetCard_kautz] at h3; omega
  set v := exampleK10Vertex hab hac hbc; let l := walkLayer .kautz 10 v
  have hsub (k : ℕ) (hk : k < 8) : l k ⊆ l 8 ↔ k = 0 ∨ k = 3 ∨ k = 6 := by
    rw [walkLayer_subset_iff_drop_take hd hcard (by omega) v v hk.le (by omega),
      seq_exampleK10Vertex]; interval_cases k <;> simp [hab.symm, hac.symm]
  have hem (k : ℕ) (hk : k < 8) : l k ∩ l 8 = ∅ ↔ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 7 := by
    rw [walkLayer_inter_eq_empty_iff_not_subset hd hcard (by omega) v v hk.le (by omega),
      hsub k hk]; omega
  have hmin (k : ℕ) (hk : k < 8) :
      minimalWalkLayer .kautz 10 v k 8 = if k = 0 ∨ k = 3 ∨ k = 6 then l k else ∅ := by
    by_cases hk036 : k = 0 ∨ k = 3 ∨ k = 6
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hk036).elim,
        minimalWalkLayer_eq_walkLayer_iff_not_subset hd hcard (by omega) v hk.le (by omega)]
      refine ⟨(hsub k hk).mpr hk036, fun j hkj hj8 ↦ ?_⟩
      rw [walkLayer_subset_iff_drop_take hd hcard (by omega) v v hkj.le (by omega),
        seq_exampleK10Vertex]; rcases hk036 with rfl | rfl | rfl <;> interval_cases j <;>
        simp [hab.symm, hac.symm]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk036 h).elim]
      exact minimalWalkLayer_eq_empty_of_not_cond fun ⟨_, _, hs, _⟩ ↦ hk036 ((hsub k hk).mp hs)
  have hiff (k : ℕ) (hk : k < 8) :
      distLayerCoeff .kautz 10 v 8 k = 1 ↔ k = 0 ∨ k = 3 ∨ k = 6 := by
    rw [distLayerCoeff_eq_one_iff]; by_cases hk036 : k = 0 ∨ k = 3 ∨ k = 6
    · rw [minimalWalkLayer_nonempty_iff_eq hd hcard v hk.le (by omega), hmin k hk]
      simp [hk036]; rfl
    · rw [hmin k hk]; simp [hk036]
  have hpoly := card_distLayerFinset_eq_poly hcard (by omega) v (i := 8) (by omega)
  have hadd := card_distLayerFinset_add_sum hcard (by omega) v (i := 8) (by omega)
  rw [sum_distLayerCoeff_of_iff v d 8 hiff] at hpoly hadd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceEqDiff, or_self, or_false,
    or_true, ↓reduceIte, zero_mul, one_mul, add_zero, zero_add, pow_zero] at hpoly hadd
  have hc8 : (distLayerFinset .kautz 10 v 8).card = d ^ 8 - d ^ 6 - d ^ 3 - 1 := by omega
  refine ⟨fun k hk ↦ ⟨hsub k hk, hem k hk⟩, distLayer_eq_sdiff_of_inter v
    (fun k hk u huk hu8 ↦ ?_) (by rintro u ((h0 | h3) | h6); exacts [⟨0, by omega, h0⟩,
      ⟨3, by omega, h3⟩, ⟨6, by omega, h6⟩]),
    hmin, hiff, fun i hi ↦ card_walkLayerFinset hcard v (by omega), hc8, by omega,
    fun v' hv' ↦ ?_⟩
  · by_cases h036 : k = 0 ∨ k = 3 ∨ k = 6
    · rcases h036 with rfl | rfl | rfl; exacts [.inl (.inl huk), .inl (.inr huk), .inr huk]
    · exact False.elim (show u ∈ (∅ : Set _) from (hem k hk).mpr (by omega) ▸ ⟨huk, hu8⟩)
  · obtain ⟨σ, rfl⟩ := mem_vertexClass.mp hv'; rw [card_distLayerFinset_mapEquiv, hc8]

/-! ### Five Vertex Classes and Complete Distance-Layer Polynomials in `K(d, 4)` -/

/-- Predicate classifying vertices `v` of `K(d, 4)` into the five pattern classes `r : Fin 5`. -/
def kautz4ClassPred (r : Fin 5) (v : NetworkVertex .kautz α 4) : Prop :=
  match r with
  | 0 => v.seq[0]'(by simp) = v.seq[2]'(by simp) ∧ v.seq[1]'(by simp) = v.seq[3]'(by simp)
  | 1 => v.seq[0]'(by simp) = v.seq[2]'(by simp) ∧ v.seq[1]'(by simp) ≠ v.seq[3]'(by simp)
  | 2 => v.seq[0]'(by simp) = v.seq[3]'(by simp)
  | 3 => v.seq[0]'(by simp) ≠ v.seq[2]'(by simp) ∧ v.seq[1]'(by simp) = v.seq[3]'(by simp)
  | 4 => v.seq[0]'(by simp) ≠ v.seq[2]'(by simp) ∧ v.seq[0]'(by simp) ≠ v.seq[3]'(by simp) ∧
      v.seq[1]'(by simp) ≠ v.seq[3]'(by simp)
lemma kautz4ClassPred_def : kautz4ClassPred (α := α) = fun r v ↦ match r with
  | 0 => v.seq[0]'(by simp) = v.seq[2]'(by simp) ∧ v.seq[1]'(by simp) = v.seq[3]'(by simp)
  | 1 => v.seq[0]'(by simp) = v.seq[2]'(by simp) ∧ v.seq[1]'(by simp) ≠ v.seq[3]'(by simp)
  | 2 => v.seq[0]'(by simp) = v.seq[3]'(by simp)
  | 3 => v.seq[0]'(by simp) ≠ v.seq[2]'(by simp) ∧ v.seq[1]'(by simp) = v.seq[3]'(by simp)
  | 4 => v.seq[0]'(by simp) ≠ v.seq[2]'(by simp) ∧ v.seq[0]'(by simp) ≠ v.seq[3]'(by simp) ∧
      v.seq[1]'(by simp) ≠ v.seq[3]'(by simp) := by rfl
@[simp, grind =] lemma kautz4ClassPred_zero_iff {v : NetworkVertex .kautz α 4} :
    kautz4ClassPred 0 v ↔
      v.seq[0]'(by simp) = v.seq[2]'(by simp) ∧ v.seq[1]'(by simp) = v.seq[3]'(by simp) := by rfl
@[simp, grind =] lemma kautz4ClassPred_one_iff {v : NetworkVertex .kautz α 4} :
    kautz4ClassPred 1 v ↔
      v.seq[0]'(by simp) = v.seq[2]'(by simp) ∧ v.seq[1]'(by simp) ≠ v.seq[3]'(by simp) := by rfl
@[simp, grind =] lemma kautz4ClassPred_two_iff {v : NetworkVertex .kautz α 4} :
    kautz4ClassPred 2 v ↔ v.seq[0]'(by simp) = v.seq[3]'(by simp) := by rfl
@[simp, grind =] lemma kautz4ClassPred_three_iff {v : NetworkVertex .kautz α 4} :
    kautz4ClassPred 3 v ↔
      v.seq[0]'(by simp) ≠ v.seq[2]'(by simp) ∧ v.seq[1]'(by simp) = v.seq[3]'(by simp) := by rfl
@[simp, grind =] lemma kautz4ClassPred_four_iff {v : NetworkVertex .kautz α 4} :
    kautz4ClassPred 4 v ↔
      v.seq[0]'(by simp) ≠ v.seq[2]'(by simp) ∧ v.seq[0]'(by simp) ≠ v.seq[3]'(by simp) ∧
        v.seq[1]'(by simp) ≠ v.seq[3]'(by simp) := by rfl

/-- Finite set `V_{r+1}` (`r : Fin 5`) of vertices in `K(d, 4)` of sequence pattern `r`. -/
noncomputable def kautz4ClassFinset (α : Type*) [Fintype α] (r : Fin 5) :
    Finset (NetworkVertex .kautz α 4) := by classical exact Finset.univ.filter (kautz4ClassPred r)
lemma kautz4ClassFinset_def (α : Type*) [Fintype α] : kautz4ClassFinset α =
    fun r ↦ @Finset.filter _ (kautz4ClassPred r) (Classical.decPred _) Finset.univ := by
  ext r v; classical simp [kautz4ClassFinset]
@[simp, grind =] lemma mem_kautz4ClassFinset [Fintype α] {r : Fin 5}
    {v : NetworkVertex .kautz α 4} : v ∈ kautz4ClassFinset α r ↔ kautz4ClassPred r v := by
  classical simp [kautz4ClassFinset]

private lemma kautz4_adj_ne (v : NetworkVertex .kautz α 4) :
    v.seq[0]'(by simp) ≠ v.seq[1]'(by simp) ∧ v.seq[1]'(by simp) ≠ v.seq[2]'(by simp) ∧
      v.seq[2]'(by simp) ≠ v.seq[3]'(by simp) := by
  have hc := List.isChain_iff_getElem.mp v.isChain_seq_of_kautz
  exact ⟨hc 0 (by simp), hc 1 (by simp), hc 2 (by simp)⟩
private lemma kautz4_seq_eq (v : NetworkVertex .kautz α 4) :
    v.seq = [v.seq[0]'(by simp), v.seq[1]'(by simp), v.seq[2]'(by simp), v.seq[3]'(by simp)] := by
  apply List.ext_getElem (by simp); intro k hk _
  rw [v.length_seq] at hk; interval_cases k <;> rfl
private def kautz4Pat : Fin 5 → List ℕ
  | 0 => [0, 1, 0, 1] | 1 => [1, 0, 1, 2] | 2 => [2, 0, 1, 2]
  | 3 => [0, 2, 1, 2] | 4 => [0, 1, 2, 3]
private lemma idxOf_triple [DecidableEq α] {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    [x, y, z].dedup = [x, y, z] ∧ [x, y, z].idxOf x = 0 ∧ [x, y, z].idxOf y = 1 ∧
      [x, y, z].idxOf z = 2 :=
  ⟨List.dedup_eq_self.mpr (by simp [hxy, hxz, hyz]), by simp, by simp [hxy], by simp [hxz, hyz]⟩
private lemma canonicalPattern_of_kautz4ClassPred [DecidableEq α] {r : Fin 5}
    {v : NetworkVertex .kautz α 4} (hv : kautz4ClassPred r v) :
    canonicalPattern v = kautz4Pat r := by
  have ⟨h01, h12, h23⟩ := kautz4_adj_ne v
  have hpat : canonicalPattern v =
      [v.seq[0]'(by simp), v.seq[1]'(by simp), v.seq[2]'(by simp), v.seq[3]'(by simp)].map
        [v.seq[0]'(by simp), v.seq[1]'(by simp), v.seq[2]'(by simp),
          v.seq[3]'(by simp)].dedup.idxOf := by
    change v.seq.map v.seq.dedup.idxOf = _; rw [← kautz4_seq_eq v]
  rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    simp only [kautz4ClassPred_zero_iff, kautz4ClassPred_one_iff, kautz4ClassPred_two_iff,
      kautz4ClassPred_three_iff, kautz4ClassPred_four_iff] at hv <;>
    generalize v.seq[0]'(by simp) = a0, v.seq[1]'(by simp) = a1,
      v.seq[2]'(by simp) = a2, v.seq[3]'(by simp) = a3 at hv h01 h12 h23 hpat
  · rw [hpat, hv.1, hv.2, List.dedup_cons_of_mem (by simp), List.dedup_cons_of_mem (by simp),
      List.dedup_eq_self.mpr (by simp [h23])]; simp [kautz4Pat, h23]
  · have ⟨hd3, i0, i1, i2⟩ := idxOf_triple h12 hv.2 h23
    rw [hpat, hv.1, List.dedup_cons_of_mem (by simp), hd3]; simp [kautz4Pat, i0, i1, i2]
  · have ⟨hd3, i0, i1, i2⟩ := idxOf_triple h12 (fun h ↦ h01 (hv.trans h.symm)) h23
    rw [hpat, hv, List.dedup_cons_of_mem (by simp), hd3]; simp [kautz4Pat, i0, i1, i2]
  · have ⟨_, i0, i1, i2⟩ := idxOf_triple hv.1 (hv.2 ▸ h01) h23
    rw [hpat, hv.2, List.dedup_cons_of_notMem (by simp [hv.2 ▸ h01, hv.1]),
      List.dedup_cons_of_mem (by simp), List.dedup_eq_self.mpr (by simp [h23])]
    simp [kautz4Pat, i0, i1, i2]
  · rw [hpat, List.dedup_eq_self.mpr (by simp [h01, hv.1, hv.2.1, h12, hv.2.2, h23])]
    simp [kautz4Pat, h01, hv.1, hv.2.1, h12, hv.2.2, h23]

/-- Polynomial coefficients `a_k^{(r,i)}` (`r : Fin 5`, `1 ≤ i ≤ 4`, `k < i`) in `K(d, 4)`. -/
def kautz4TableCoeff (r : Fin 5) (i k : ℕ) : ℕ :=
  match i, k with
  | 2, 0 => if r = 0 then 1 else 0 | 3, 1 => if r = 0 ∨ r = 3 then 1 else 0
  | 3, 0 => if r = 2 then 1 else 0 | 4, 2 => 1
  | 4, 1 => if r = 1 ∨ r = 2 ∨ r = 4 then 1 else 0
  | 4, 0 => if r = 1 ∨ r = 3 ∨ r = 4 then 1 else 0 | _, _ => 0
lemma kautz4TableCoeff_def : kautz4TableCoeff = fun r i k ↦ match i, k with
  | 2, 0 => if r = 0 then 1 else 0 | 3, 1 => if r = 0 ∨ r = 3 then 1 else 0
  | 3, 0 => if r = 2 then 1 else 0 | 4, 2 => 1
  | 4, 1 => if r = 1 ∨ r = 2 ∨ r = 4 then 1 else 0
  | 4, 0 => if r = 1 ∨ r = 3 ∨ r = 4 then 1 else 0 | _, _ => 0 := by rfl
@[simp, grind =] lemma kautz4TableCoeff_apply (r : Fin 5) (i k : ℕ) :
    kautz4TableCoeff r i k = match i, k with
      | 2, 0 => if r = 0 then 1 else 0 | 3, 1 => if r = 0 ∨ r = 3 then 1 else 0
      | 3, 0 => if r = 2 then 1 else 0 | 4, 2 => 1
      | 4, 1 => if r = 1 ∨ r = 2 ∨ r = 4 then 1 else 0
      | 4, 0 => if r = 1 ∨ r = 3 ∨ r = 4 then 1 else 0 | _, _ => 0 := by rfl

/-- Closed-form polynomial table for `|S_i^⋆(v)|` (`r : Fin 5`, `1 ≤ i ≤ 4`) in `K(d, 4)`. -/
def kautz4DistLayerCard (d : ℕ) (r : Fin 5) (i : ℕ) : ℕ :=
  match i with
  | 0 => 1 | 1 => d | 2 => if r = 0 then d ^ 2 - 1 else d ^ 2
  | 3 => if r = 0 ∨ r = 3 then d ^ 3 - d else if r = 2 then d ^ 3 - 1 else d ^ 3
  | 4 => match r with
    | 0 => d ^ 4 - d ^ 2 | 1 | 4 => d ^ 4 - d ^ 2 - d - 1
    | 2 => d ^ 4 - d ^ 2 - d | 3 => d ^ 4 - d ^ 2 - 1
  | _ => 0
lemma kautz4DistLayerCard_def : kautz4DistLayerCard = fun d r i ↦ match i with
  | 0 => 1 | 1 => d | 2 => if r = 0 then d ^ 2 - 1 else d ^ 2
  | 3 => if r = 0 ∨ r = 3 then d ^ 3 - d else if r = 2 then d ^ 3 - 1 else d ^ 3
  | 4 => match r with
    | 0 => d ^ 4 - d ^ 2 | 1 | 4 => d ^ 4 - d ^ 2 - d - 1
    | 2 => d ^ 4 - d ^ 2 - d | 3 => d ^ 4 - d ^ 2 - 1
  | _ => 0 := by rfl
@[simp, grind =] lemma kautz4DistLayerCard_apply (d : ℕ) (r : Fin 5) (i : ℕ) :
    kautz4DistLayerCard d r i = match i with
      | 0 => 1 | 1 => d | 2 => if r = 0 then d ^ 2 - 1 else d ^ 2
      | 3 => if r = 0 ∨ r = 3 then d ^ 3 - d else if r = 2 then d ^ 3 - 1 else d ^ 3
      | 4 => match r with
        | 0 => d ^ 4 - d ^ 2 | 1 | 4 => d ^ 4 - d ^ 2 - d - 1
        | 2 => d ^ 4 - d ^ 2 - d | 3 => d ^ 4 - d ^ 2 - 1
      | _ => 0 := by rfl

private lemma kautz4ClassPred_props {r : Fin 5} {v : NetworkVertex .kautz α 4}
    (hv : kautz4ClassPred r v) :
    ((v.seq[0]'(by simp) = v.seq[2]'(by simp) ∧ v.seq[1]'(by simp) = v.seq[3]'(by simp)) ↔
        r = 0) ∧
      (v.seq[0]'(by simp) = v.seq[3]'(by simp) ↔ r = 2) ∧
      (v.seq[1]'(by simp) = v.seq[3]'(by simp) ↔ r = 0 ∨ r = 3) ∧
      ((v.seq[0]'(by simp) ≠ v.seq[3]'(by simp) ∧
        ¬ (v.seq[0]'(by simp) = v.seq[2]'(by simp) ∧
          v.seq[1]'(by simp) = v.seq[3]'(by simp))) ↔ r = 1 ∨ r = 3 ∨ r = 4) ∧
      (v.seq[1]'(by simp) ≠ v.seq[3]'(by simp) ↔ r = 1 ∨ r = 2 ∨ r = 4) := by
  have ⟨h01, _, h23⟩ := kautz4_adj_ne v
  rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    simp only [kautz4ClassPred_zero_iff, kautz4ClassPred_one_iff, kautz4ClassPred_two_iff,
      kautz4ClassPred_three_iff, kautz4ClassPred_four_iff] at hv
  all_goals
    generalize v.seq[0]'(by simp) = a0, v.seq[1]'(by simp) = a1,
      v.seq[2]'(by simp) = a2, v.seq[3]'(by simp) = a3 at hv h01 h23 ⊢
    have hc1 : a0 = a2 → a0 = a3 → False := fun h1 h2 ↦ h23 (h1.symm.trans h2)
    have hc2 : a1 = a3 → a0 = a3 → False := fun h1 h2 ↦ h01 (h2.trans h1.symm)
    simp only [Fin.isValue, Fin.reduceEq, or_self, or_true, true_or]; tauto

section
variable [Fintype α]

theorem pairwiseDisjoint_kautz4ClassFinset :
    ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint (kautz4ClassFinset α) := by
  classical
  intro r₁ _ r₂ _ hne; rw [Function.onFun, disjoint_left]; intro v hv₁ hv₂; apply hne
  have hp := (canonicalPattern_of_kautz4ClassPred (mem_kautz4ClassFinset.mp hv₁)).symm.trans
    (canonicalPattern_of_kautz4ClassPred (mem_kautz4ClassFinset.mp hv₂))
  fin_cases r₁ <;> fin_cases r₂ <;> simp [kautz4Pat] at hp ⊢
theorem biUnion_kautz4ClassFinset [DecidableEq α] :
    (Finset.univ : Finset (Fin 5)).biUnion (kautz4ClassFinset α) = Finset.univ := by
  ext v; simp only [mem_biUnion, mem_univ, mem_kautz4ClassFinset, true_and, iff_true]
  by_cases h02 : v.seq[0]'(by simp) = v.seq[2]'(by simp)
  · by_cases h13 : v.seq[1]'(by simp) = v.seq[3]'(by simp); exacts [⟨0, h02, h13⟩, ⟨1, h02, h13⟩]
  · by_cases h13 : v.seq[1]'(by simp) = v.seq[3]'(by simp); · exact ⟨3, h02, h13⟩
    by_cases h03 : v.seq[0]'(by simp) = v.seq[3]'(by simp); exacts [⟨2, h03⟩, ⟨4, h02, h03, h13⟩]
theorem distinctSymbolCount_of_mem_kautz4ClassFinset [DecidableEq α] {r : Fin 5}
    {v : NetworkVertex .kautz α 4} (hv : v ∈ kautz4ClassFinset α r) :
    distinctSymbolCount v = if r = 0 then 2 else if r = 4 then 4 else 3 := by
  have hlen := congrArg List.length (dedup_canonicalPattern v)
  rw [canonicalPattern_of_kautz4ClassPred (mem_kautz4ClassFinset.mp hv),
    List.length_range] at hlen; fin_cases r <;> simpa [kautz4Pat] using hlen.symm
theorem vertexClass_eq_kautz4ClassFinset {r : Fin 5} {u : NetworkVertex .kautz α 4}
    (hu : u ∈ kautz4ClassFinset α r) : vertexClass .kautz 4 u = kautz4ClassFinset α r := by
  classical
  have hu' := mem_kautz4ClassFinset.mp hu
  ext v; rw [mem_vertexClass, ← canonicalPattern_eq_iff, mem_kautz4ClassFinset]
  refine ⟨fun hpat ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨r', _, hr'⟩ := mem_biUnion.mp
      (biUnion_kautz4ClassFinset (α := α).symm ▸ mem_univ v)
    have hpat_eq := (canonicalPattern_of_kautz4ClassPred hu').symm.trans
      (hpat.trans (canonicalPattern_of_kautz4ClassPred (mem_kautz4ClassFinset.mp hr')))
    have hrr' : r = r' := by fin_cases r <;> fin_cases r' <;> simp [kautz4Pat] at hpat_eq ⊢
    exact hrr' ▸ mem_kautz4ClassFinset.mp hr'
  · rw [canonicalPattern_of_kautz4ClassPred hu', canonicalPattern_of_kautz4ClassPred hv]
private lemma nonempty_kautz4_aux (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard .kautz d)
    {r : Fin 5} (hr : r = 4 → 3 ≤ d) : (kautz4ClassFinset α r).Nonempty := by
  have he := Fintype.equivFinOfCardEq (hcard.trans (alphabetCard_kautz d))
  let g (n : ℕ) : α := he.symm ⟨min n d, by omega⟩
  have hg (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) (hne : i ≠ j) : g i ≠ g j := fun h ↦ hne <| by
    simpa [Nat.min_eq_left hi, Nat.min_eq_left hj] using congrArg Fin.val (he.symm.injective h)
  have h01 := hg 0 1 (by omega) (by omega) (by decide)
  have h02 := hg 0 2 (by omega) hd (by decide); have h12 := hg 1 2 (by omega) hd (by decide)
  have mk {l : List α} (hl : l.length = 4) (hc : l.IsChain (· ≠ ·)) {r' : Fin 5}
      (hp : kautz4ClassPred r' (.mkKautz l hl hc)) : (kautz4ClassFinset α r').Nonempty :=
    ⟨.mkKautz l hl hc, mem_kautz4ClassFinset.mpr hp⟩
  rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl
  · exact mk rfl (by simp [h01, h01.symm]) (l := [g 0, g 1, g 0, g 1]) ⟨rfl, rfl⟩
  · exact mk rfl (by simp [h01, h01.symm, h02]) (l := [g 0, g 1, g 0, g 2]) ⟨rfl, h12⟩
  · exact mk rfl (by simp [h01, h12, h02.symm]) (l := [g 0, g 1, g 2, g 0]) rfl
  · exact mk rfl (by simp [h01, h12, h12.symm]) (l := [g 0, g 1, g 2, g 1]) ⟨h02, rfl⟩
  · have hd3 := hr rfl; have h23 := hg 2 3 hd hd3 (by decide)
    exact mk rfl (by simp [h01, h12, h23]) (l := [g 0, g 1, g 2, g 3])
      ⟨h02, hg 0 3 (by omega) hd3 (by decide), hg 1 3 (by omega) hd3 (by decide)⟩
theorem nonempty_kautz4ClassFinset_of_two_le (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) {r : Fin 5} (hr : r ≠ 4) :
    (kautz4ClassFinset α r).Nonempty := nonempty_kautz4_aux hd hcard fun h ↦ (hr h).elim

/-- For `3 ≤ d`, `vertexClassesFinset .kautz α 4` consists of the `5` classes `V_1 .. V_5`. -/
theorem vertexClassesFinset_kautz_four [DecidableEq α] (hd : 3 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) :
    (∀ r : Fin 5, (kautz4ClassFinset α r).Nonempty) ∧
      Function.Injective (kautz4ClassFinset α) ∧
      vertexClassesFinset .kautz α 4 = Finset.univ.image (kautz4ClassFinset α) ∧
      (vertexClassesFinset .kautz α 4).card = 5 := by
  have hne (r : Fin 5) := nonempty_kautz4_aux (by omega) hcard (r := r) fun _ ↦ hd
  have hinj : Function.Injective (kautz4ClassFinset α) := fun r₁ r₂ heq ↦ by
    by_contra h; obtain ⟨v, hv⟩ := hne r₁
    exact disjoint_left.mp (pairwiseDisjoint_kautz4ClassFinset (mem_coe.mpr (mem_univ r₁))
      (mem_coe.mpr (mem_univ r₂)) h) hv (heq ▸ hv)
  have himg : vertexClassesFinset .kautz α 4 = Finset.univ.image (kautz4ClassFinset α) := by
    ext C; rw [mem_vertexClassesFinset, Finset.mem_image]
    refine ⟨fun ⟨u, hC⟩ ↦ ?_, fun ⟨r, _, hC⟩ ↦ ?_⟩
    · subst hC; obtain ⟨r, _, hur⟩ := mem_biUnion.mp
        (biUnion_kautz4ClassFinset (α := α).symm ▸ mem_univ u)
      exact ⟨r, Finset.mem_univ r, (vertexClass_eq_kautz4ClassFinset hur).symm⟩
    · subst hC; obtain ⟨u, hur⟩ := hne r; exact ⟨u, vertexClass_eq_kautz4ClassFinset hur⟩
  exact ⟨hne, hinj, himg, by rw [himg, Finset.card_image_of_injective _ hinj]; simp⟩

/-- When `d = 2` (`Fintype.card α = alphabetCard .kautz 2 = 3`), the 4-symbol class
`kautz4ClassFinset α 4` is empty while the other 4 classes are nonempty and exhaust `V`, so
`vertexClassesFinset .kautz α 4` has cardinality `4 ≠ 5`. -/
theorem vertexClassesFinset_kautz_four_deg_two
    (hcard : Fintype.card α = alphabetCard .kautz 2) :
    kautz4ClassFinset α 4 = ∅ ∧
      (∀ r : Fin 5, r ≠ 4 → (kautz4ClassFinset α r).Nonempty) ∧
      (vertexClassesFinset .kautz α 4).card = 4 := by
  classical
  have hempty : kautz4ClassFinset α 4 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have h4 := distinctSymbolCount_of_mem_kautz4ClassFinset hv
    have hle : distinctSymbolCount v ≤ Fintype.card α := Finset.card_le_univ _
    simp only [Fin.reduceEq, ↓reduceIte] at h4
    rw [h4, hcard, alphabetCard_kautz] at hle
    omega
  have hne := fun (r : Fin 5) (hr : r ≠ 4) ↦
    nonempty_kautz4ClassFinset_of_two_le (le_refl 2) hcard hr
  have himg : vertexClassesFinset .kautz α 4 =
      ((Finset.univ : Finset (Fin 5)).erase 4).image (kautz4ClassFinset α) := by
    ext C
    rw [mem_vertexClassesFinset, Finset.mem_image]
    refine ⟨fun ⟨u, hC⟩ ↦ ?_, fun ⟨r, hr, hC⟩ ↦ ?_⟩
    · subst hC
      obtain ⟨r, _, hur⟩ := mem_biUnion.mp (biUnion_kautz4ClassFinset (α := α).symm ▸ mem_univ u)
      have hr4 : r ≠ 4 := fun heq ↦ by
        subst heq; rw [hempty] at hur; exact Finset.notMem_empty _ hur
      exact ⟨r, Finset.mem_erase.mpr ⟨hr4, Finset.mem_univ r⟩,
        (vertexClass_eq_kautz4ClassFinset hur).symm⟩
    · subst hC
      obtain ⟨u, hur⟩ := hne r (Finset.mem_erase.mp hr).1
      exact ⟨u, vertexClass_eq_kautz4ClassFinset hur⟩
  have hinj : ∀ r₁ ∈ (Finset.univ : Finset (Fin 5)).erase 4,
      ∀ r₂ ∈ (Finset.univ : Finset (Fin 5)).erase 4,
      kautz4ClassFinset α r₁ = kautz4ClassFinset α r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra h
    obtain ⟨v, hv⟩ := hne r₁ (Finset.mem_erase.mp hr₁).1
    exact disjoint_left.mp (pairwiseDisjoint_kautz4ClassFinset (mem_coe.mpr (mem_univ r₁))
      (mem_coe.mpr (mem_univ r₂)) h) hv (heq ▸ hv)
  refine ⟨hempty, hne, ?_⟩
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ 4),
    Finset.card_univ, Fintype.card_fin]
private lemma desc3_kautz (hd : 2 ≤ d) : (d + 1).descFactorial 3 = (d + 1) * d * (d - 1) := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, show d + 1 - 2 = d - 1 by omega, Nat.add_sub_cancel, Nat.sub_zero]
  ring
private lemma card_kautz4ClassFinset_three_sym (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) {r : Fin 5} (hr0 : r ≠ 0) (hr4 : r ≠ 4) :
    (kautz4ClassFinset α r).card = (d + 1) * d * (d - 1) := by
  classical
  obtain ⟨u, hu⟩ := nonempty_kautz4ClassFinset_of_two_le hd hcard hr4
  rw [← vertexClass_eq_kautz4ClassFinset hu, card_vertexClass u,
    distinctSymbolCount_of_mem_kautz4ClassFinset hu, ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hr4 h).elim, hcard, alphabetCard_kautz]; exact desc3_kautz hd
theorem card_kautz4ClassFinset_zero (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) :
    (kautz4ClassFinset α 0).card = (d + 1) * d := by
  classical
  obtain ⟨u, hu⟩ := nonempty_kautz4ClassFinset_of_two_le hd hcard (r := 0) (by decide)
  rw [← vertexClass_eq_kautz4ClassFinset hu, card_vertexClass u,
    distinctSymbolCount_of_mem_kautz4ClassFinset hu, hcard, alphabetCard_kautz]
  simp [Nat.descFactorial_succ, mul_comm]
theorem card_kautz4ClassFinset_one (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard .kautz d) :
    (kautz4ClassFinset α 1).card = (d + 1) * d * (d - 1) :=
  card_kautz4ClassFinset_three_sym hd hcard (by decide) (by decide)
theorem card_kautz4ClassFinset_two (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard .kautz d) :
    (kautz4ClassFinset α 2).card = (d + 1) * d * (d - 1) :=
  card_kautz4ClassFinset_three_sym hd hcard (by decide) (by decide)
theorem card_kautz4ClassFinset_three (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) :
    (kautz4ClassFinset α 3).card = (d + 1) * d * (d - 1) :=
  card_kautz4ClassFinset_three_sym hd hcard (by decide) (by decide)
theorem card_kautz4ClassFinset_four (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) :
    (kautz4ClassFinset α 4).card = (d + 1) * d * (d - 1) * (d - 2) := by
  classical
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [Nat.sub_self, mul_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv; have h4 := distinctSymbolCount_of_mem_kautz4ClassFinset hv
    have hle : distinctSymbolCount v ≤ Fintype.card α := Finset.card_le_univ _
    simp only [Fin.reduceEq, ↓reduceIte] at h4; rw [h4, hcard, alphabetCard_kautz] at hle; omega
  · obtain ⟨u, hu⟩ := (vertexClassesFinset_kautz_four hd3 hcard).1 4
    rw [← vertexClass_eq_kautz4ClassFinset hu, card_vertexClass u,
      distinctSymbolCount_of_mem_kautz4ClassFinset hu, hcard, alphabetCard_kautz]
    simp only [Fin.reduceEq, ↓reduceIte]
    rw [Nat.descFactorial_succ, desc3_kautz hd, show d + 1 - 3 = d - 2 by omega]; ring

/-- Complete coefficient classification `a_k^{(r,i)}` in `K(d, 4)` (`2 ≤ d`). -/
theorem distLayerCoeff_of_mem_kautz4ClassFinset (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) {r : Fin 5}
    {v : NetworkVertex .kautz α 4} (hv : v ∈ kautz4ClassFinset α r)
    {i k : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) (hk : k < i) :
    distLayerCoeff .kautz 4 v i k = kautz4TableCoeff r i k := by
  have ⟨hp20, hp30, hp31, hp40, hp41⟩ := kautz4ClassPred_props (mem_kautz4ClassFinset.mp hv)
  have ⟨_, _, h23⟩ := kautz4_adj_ne v; have hseq := kautz4_seq_eq v; let l := walkLayer .kautz 4 v
  have hpred (m : ℕ) (hm1 : 1 ≤ m) (hm4 : m ≤ 4) : ¬ (l (m - 1) ⊆ l m) := fun hs ↦
    Set.not_nonempty_empty (minimalWalkLayer_pred_kautz hd hcard (by omega) v hm1 hm4 ▸
      (minimalWalkLayer_nonempty_iff_eq hd hcard v (by omega) hm4).mpr
        ((minimalWalkLayer_eq_walkLayer_iff_not_subset hd hcard (by omega) v (by omega) hm4).mpr
          ⟨hs, fun _ _ _ ↦ by omega⟩))
  have hdt (a b : ℕ) (hab : a ≤ b) (hb : b < 4) :=
    (walkLayer_subset_iff_drop_take hd hcard (by omega) v v hab hb).trans
      (by conv_lhs => rw [hseq])
  have hs02 : l 0 ⊆ l 2 ↔
      v.seq[0]'(by simp) = v.seq[2]'(by simp) ∧ v.seq[1]'(by simp) = v.seq[3]'(by simp) :=
    (hdt 0 2 (by omega) (by omega)).trans (by simp)
  have hs03 : l 0 ⊆ l 3 ↔ v.seq[0]'(by simp) = v.seq[3]'(by simp) :=
    (hdt 0 3 (by omega) (by omega)).trans (by simp)
  have hs13 : l 1 ⊆ l 3 ↔ v.seq[1]'(by simp) = v.seq[3]'(by simp) :=
    (hdt 1 3 (by omega) (by omega)).trans (by simp)
  have hdim {a : ℕ} (ha : a < 4) := walkLayer_subset_iff_seq_of_lt_dim hd hcard (by omega) v v ha
  have h1_iff : distLayerCoeff .kautz 4 v i k = 1 ↔
      l k ⊆ l i ∧ ∀ j, k < j → j < i → ¬ (l k ⊆ l j) := by
    rw [distLayerCoeff_eq_one_iff, minimalWalkLayer_nonempty_iff_eq hd hcard v hk.le hi4,
      minimalWalkLayer_eq_walkLayer_iff_not_subset hd hcard (by omega) v hk.le hi4]
  have hite {P Q : Prop} [Decidable Q]
      (hP : (l k ⊆ l i ∧ ∀ j, k < j → j < i → ¬ (l k ⊆ l j)) ↔ P) (hPQ : P ↔ Q) :
      distLayerCoeff .kautz 4 v i k = if Q then 1 else 0 :=
    distLayerCoeff_eq_ite v i k (h1_iff.trans (hP.trans hPQ))
  by_cases hki : k + 1 = i
  · have hk3 : k ≤ 3 := by omega
    subst hki; interval_cases k <;> exact distLayerCoeff_eq_zero_iff.mpr
      (minimalWalkLayer_pred_kautz hd hcard (by omega) v (by omega) hi4)
  interval_cases i <;> interval_cases k <;> try exact (hki rfl).elim
  · exact hite ⟨fun h ↦ hs02.mp h.1, fun h ↦ ⟨hs02.mpr h,
      fun j hj0 hj2 ↦ by interval_cases j; exact hpred 1 (by omega) (by omega)⟩⟩ hp20
  · exact hite ⟨fun h ↦ hs03.mp h.1, fun h ↦ ⟨hs03.mpr h, fun j hj0 hj3 ↦ by
      interval_cases j
      exacts [hpred 1 (by omega) (by omega), fun hs ↦ h23 ((hs02.mp hs).1.symm.trans h)]⟩⟩ hp30
  · exact hite ⟨fun h ↦ hs13.mp h.1, fun h ↦ ⟨hs13.mpr h,
      fun j hj1 hj3 ↦ by interval_cases j; exact hpred 2 (by omega) (by omega)⟩⟩ hp31
  · exact hite ⟨fun ⟨h4, hall⟩ ↦ ⟨(hdim (by omega)).mp h4, hs02.not.mp (hall 2 (by omega)
      (by omega))⟩, fun ⟨h03, hn02⟩ ↦ ⟨(hdim (by omega)).mpr h03, fun j hj0 hj4 ↦ by
        interval_cases j
        exacts [hpred 1 (by omega) (by omega), hs02.not.mpr hn02, hs03.not.mpr h03]⟩⟩ hp40
  · exact hite ⟨fun h ↦ (hdim (by omega)).mp h.1, fun h ↦ ⟨(hdim (by omega)).mpr h,
      fun j hj1 hj4 ↦ by
        interval_cases j; exacts [hpred 2 (by omega) (by omega), hs13.not.mpr h]⟩⟩ hp41
  · exact h1_iff.mpr ⟨(hdim (by omega)).mpr h23,
      fun j hj2 hj4 ↦ by interval_cases j; exact hpred 3 (by omega) (by omega)⟩

/-- Complete distance-layer cardinality polynomials `|S_i^⋆(v)|` in `K(d, 4)` (`2 ≤ d`). -/
theorem card_distLayerFinset_of_mem_kautz4ClassFinset (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard .kautz d) {r : Fin 5}
    {v : NetworkVertex .kautz α 4} (hv : v ∈ kautz4ClassFinset α r)
    {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    (distLayerFinset .kautz 4 v i).card = kautz4DistLayerCard d r i := by
  rw [card_distLayerFinset_eq_poly hcard (by omega) v hi4, Finset.sum_congr rfl fun k hk ↦ by
    rw [distLayerCoeff_of_mem_kautz4ClassFinset hd hcard hv hi1 hi4 (Finset.mem_range.mp hk)]]
  rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;> interval_cases i <;>
    simp [Finset.sum_range_succ] <;> omega
end

/-! ### Degree-`2` Counterexamples in `B(2, 4)` and `B(2, 10)` -/

/-- Vertex `v = α β α α` in `B(2, 4)`. -/
def rem1V (a b : α) : NetworkVertex .deBruijn α 4 := NetworkVertex.mkDeBruijn [a, b, a, a] rfl
lemma rem1V_def (a b : α) : rem1V a b = NetworkVertex.mkDeBruijn [a, b, a, a] rfl := by rfl
@[simp, grind =] lemma seq_rem1V (a b : α) : (rem1V a b).seq = [a, b, a, a] := by rfl
/-- Out-neighbor `w = β α α β ∈ S_1(v)` of `v = α β α α` in `B(2, 4)`. -/
def rem1W (a b : α) : NetworkVertex .deBruijn α 4 := NetworkVertex.mkDeBruijn [b, a, a, b] rfl
lemma rem1W_def (a b : α) : rem1W a b = NetworkVertex.mkDeBruijn [b, a, a, b] rfl := by rfl
@[simp, grind =] lemma seq_rem1W (a b : α) : (rem1W a b).seq = [b, a, a, b] := by rfl

/-- In `B(2, 4)` (`a ≠ b`), decompositions, inclusions, and `S_4^⋆(v) ∩ S_4^⋆(w) = ∅`. -/
theorem distLayer_rem1_inter_eq_empty [Fintype α]
    (hcard : Fintype.card α = alphabetCard .deBruijn 2) {a b : α} (hab : a ≠ b) :
    let v := rem1V a b; let w := rem1W a b
    w ∈ walkLayer .deBruijn 4 v 1 ∧
      (networkDigraph .deBruijn α 4).distLayer v 4 =
        Set.univ \ (walkLayer .deBruijn 4 v 3 ∪ walkLayer .deBruijn 4 v 1) ∧
      (networkDigraph .deBruijn α 4).distLayer w 4 =
        Set.univ \ (walkLayer .deBruijn 4 w 3 ∪ walkLayer .deBruijn 4 w 2 ∪
          walkLayer .deBruijn 4 w 1) ∧
      walkLayer .deBruijn 4 v 1 ⊆ walkLayer .deBruijn 4 w 3 ∧
      walkLayer .deBruijn 4 w 2 ⊆ walkLayer .deBruijn 4 v 3 ∧
      walkLayer .deBruijn 4 w 1 ⊆ walkLayer .deBruijn 4 v 3 ∧
      walkLayer .deBruijn 4 v 3 ∪ walkLayer .deBruijn 4 w 3 = Set.univ ∧
      (networkDigraph .deBruijn α 4).distLayer v 4 ∩
        (networkDigraph .deBruijn α 4).distLayer w 4 = ∅ := by
  let lv := walkLayer .deBruijn 4 (rem1V a b); let lw := walkLayer .deBruijn 4 (rem1W a b)
  have hu4 (x) := walkLayer_deBruijn_eq_univ_of_le (α := α) (by omega) x (le_refl 4)
  have hdv : (networkDigraph .deBruijn α 4).distLayer (rem1V a b) 4 =
      Set.univ \ (lv 3 ∪ lv 1) := by
    rw [← hu4 (rem1V a b)]; exact distLayer_eq_sdiff_of_inter _ (fun k hk u huk _ ↦ by
      interval_cases k
      exacts [.inl (walkLayer_subset_of_drop (by omega) (by omega) (by omega) rfl huk), .inr huk,
        .inl (walkLayer_subset_of_drop (by omega) (by omega) (by omega) rfl huk), .inl huk])
      (by rintro u (h3 | h1); exacts [⟨3, by omega, h3⟩, ⟨1, by omega, h1⟩])
  have hdw : (networkDigraph .deBruijn α 4).distLayer (rem1W a b) 4 =
      Set.univ \ (lw 3 ∪ lw 2 ∪ lw 1) := by
    rw [← hu4 (rem1W a b)]; exact distLayer_eq_sdiff_of_inter _ (fun k hk u huk _ ↦ by
      interval_cases k
      exacts [.inl (.inl (walkLayer_subset_of_drop (by omega) (by omega) (by omega) rfl huk)),
        .inr huk, .inl (.inr huk), .inl (.inl huk)])
      (by rintro u ((h3 | h2) | h1)
          exacts [⟨3, by omega, h3⟩, ⟨2, by omega, h2⟩, ⟨1, by omega, h1⟩])
  have huniv : lv 3 ∪ lw 3 = Set.univ := by
    ext u; simp only [lv, lw, Set.mem_union, Set.mem_univ, iff_true,
      mem_walkLayer_iff_take (D := 4) (i := 3) (by omega) (by omega), seq_rem1V, seq_rem1W]
    have ht : u.seq.take 1 = [u.seq[0]'(by simp)] := by
      simpa using List.take_succ_eq_append_getElem (l := u.seq) (i := 0) (by simp)
    rw [ht]; rcases eq_or_eq_of_card_two hcard hab (u.seq[0]'(by simp)) with hca | hcb
    exacts [.inl (by simp [hca]), .inr (by simp [hcb])]
  refine ⟨(mem_walkLayer_iff_take (D := 4) (i := 1) (by omega) (by omega) _ _).mpr rfl, hdv, hdw,
    walkLayer_subset_of_drop (by omega) (by omega) (by omega) rfl,
    walkLayer_subset_of_drop (by omega) (by omega) (by omega) rfl,
    walkLayer_subset_of_drop (by omega) (by omega) (by omega) rfl, huniv,
    Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hv, hw⟩ ↦ ?_⟩
  rw [hdv] at hv; rw [hdw] at hw
  rcases (show u ∈ lv 3 ∪ lw 3 from huniv.symm ▸ Set.mem_univ u) with hu3v | hu3w
  exacts [hv.2 (.inl hu3v), hw.2 (.inl (.inl hu3w))]

/-- Vertex `v = α β α^8` in `B(2, 10)`. -/
def rem2V (a b : α) : NetworkVertex .deBruijn α 10 :=
  .mkDeBruijn [a, b, a, a, a, a, a, a, a, a] rfl
lemma rem2V_def (a b : α) : rem2V a b = .mkDeBruijn [a, b, a, a, a, a, a, a, a, a] rfl := by rfl
@[simp, grind =] lemma seq_rem2V (a b : α) :
    (rem2V a b).seq = [a, b, a, a, a, a, a, a, a, a] := by rfl
/-- Out-neighbor `w = β α^8 β ∈ S_1(v)` of `v = α β α^8` in `B(2, 10)`. -/
def rem2W (a b : α) : NetworkVertex .deBruijn α 10 :=
  .mkDeBruijn [b, a, a, a, a, a, a, a, a, b] rfl
lemma rem2W_def (a b : α) : rem2W a b = .mkDeBruijn [b, a, a, a, a, a, a, a, a, b] rfl := by rfl
@[simp, grind =] lemma seq_rem2W (a b : α) :
    (rem2W a b).seq = [b, a, a, a, a, a, a, a, a, b] := by rfl

/-- In `B(2, 10)` (`a ≠ b`), minimal layers `S_{k,10}(w)` and `S_3^⋆(v) ∩ S_{10}^⋆(w) = ∅`. -/
theorem distLayer_rem2_inter_eq_empty [Fintype α]
    (hcard : Fintype.card α = alphabetCard .deBruijn 2) {a b : α} (hab : a ≠ b) :
    let v := rem2V a b; let w := rem2W a b
    w ∈ walkLayer .deBruijn 10 v 1 ∧
      (walkLayer .deBruijn 10 v 3 ∩ walkLayer .deBruijn 10 w 10).Nonempty ∧
      (∀ k, 1 ≤ k → k < 10 →
        minimalWalkLayer .deBruijn 10 w k 10 = walkLayer .deBruijn 10 w k) ∧
      (∀ k < 10, (minimalWalkLayer .deBruijn 10 w k 10).Nonempty ↔ 1 ≤ k) ∧
      (∀ k, 3 ≤ k → k < 10 →
        ¬ (walkLayer .deBruijn 10 v 3 ⊆ minimalWalkLayer .deBruijn 10 w k 10)) ∧
      walkLayer .deBruijn 10 v 2 ∪ walkLayer .deBruijn 10 w 2 = walkLayer .deBruijn 10 v 3 ∧
      (networkDigraph .deBruijn α 10).distLayer v 3 ∩
        (networkDigraph .deBruijn α 10).distLayer w 10 = ∅ := by
  let v := rem2V a b; let w := rem2W a b
  let lv := walkLayer .deBruijn 10 v; let lw := walkLayer .deBruijn 10 w
  have heq (k) (hk1 : 1 ≤ k) (hk10 : k < 10) : minimalWalkLayer .deBruijn 10 w k 10 = lw k := by
    rw [minimalWalkLayer_eq_walkLayer_iff_not_subset (le_refl 2) hcard (by omega) w hk10.le
      (le_refl 10)]
    refine ⟨walkLayer_deBruijn_eq_univ_of_le (by omega) w (le_refl 10) ▸ Set.subset_univ _,
      fun j hkj hj10 ↦ ?_⟩
    rw [walkLayer_subset_iff_drop_take (le_refl 2) hcard (by omega) w w hkj.le hj10, seq_rem2W]
    interval_cases k <;> interval_cases j <;> simp [hab]
  have hunion : lv 2 ∪ lw 2 = lv 3 := Set.Subset.antisymm (Set.union_subset
      (walkLayer_subset_of_drop (by omega) (by omega) (by omega) rfl)
      (walkLayer_subset_of_drop (by omega) (by omega) (by omega) rfl)) fun u hu ↦ by
    rw [Set.mem_union, mem_walkLayer_iff_take (by omega) (by omega),
      mem_walkLayer_iff_take (by omega) (by omega), seq_rem2V, seq_rem2W,
      List.take_succ_eq_append_getElem (by simp),
      (mem_walkLayer_iff_take (by omega) (by omega) _ _).mp hu, seq_rem2V]
    rcases eq_or_eq_of_card_two hcard hab (u.seq[7]'(by simp)) with ha | hb
    exacts [.inl (by rw [ha]; rfl), .inr (by rw [hb]; rfl)]
  refine ⟨(mem_walkLayer_iff_take (by omega) (by omega) _ _).mpr rfl,
    by rw [walkLayer_deBruijn_eq_univ_of_le (by omega) w (le_refl 10), Set.inter_univ]
       exact walkLayer_nonempty_of_deBruijn (by omega) v 3,
    heq, fun k hk10 ↦ ?_, fun k hk3 hk10 hsub ↦ ?_, hunion,
    Set.eq_empty_iff_forall_notMem.mpr fun u ⟨huv, huw⟩ ↦ ?_⟩
  · rw [minimalWalkLayer_nonempty_iff_eq (le_refl 2) hcard w hk10.le (le_refl 10)]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp only [Nat.not_le_of_gt Nat.zero_lt_one, iff_false]
      rw [minimalWalkLayer_eq_walkLayer_iff_not_subset (le_refl 2) hcard (by omega) w (by omega)
        (le_refl 10)]; rintro ⟨_, hall⟩; apply hall 9 (by omega) (by omega)
      rw [walkLayer_subset_iff_drop_take (le_refl 2) hcard (by omega) w w (by omega) (by omega),
        seq_rem2W]; rfl
    · exact ⟨fun _ ↦ hpos, fun _ ↦ heq k hpos hk10⟩
  · obtain ⟨u, huv⟩ := walkLayer_nonempty_of_deBruijn (by omega) v 3
    have hem : lv 3 ∩ lw k = ∅ := walkLayer_inter_empty_of_drop (by omega) hk3 hk10
      (by rw [seq_rem2V, seq_rem2W]; interval_cases k <;> simp [hab])
    exact hem.subset ⟨huv, minimalWalkLayer_subset_walkLayer _ _ _ (hsub huv)⟩
  · rw [distLayer_eq_walkLayer_sdiff] at huv huw
    rcases (show u ∈ lv 2 ∪ lw 2 from hunion.symm ▸ huv.1) with h2v | h2w
    exacts [huv.2 (Set.mem_iUnion₂.mpr ⟨2, Finset.mem_range.mpr (by omega), h2v⟩),
      huw.2 (Set.mem_iUnion₂.mpr ⟨2, Finset.mem_range.mpr (by omega), h2w⟩)]

end Papers.arxiv_2203_09918
