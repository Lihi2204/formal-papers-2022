module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro O. Pinheiro, Alexsandro Oliveira
   Alexandrino, Andre R. Oliveira, Cid C. de Souza, Zanoni Dias, "Algorithms for the Maximum
   Eulerian Cycle Decomposition Problem", arXiv:2203.05446, https://arxiv.org/abs/2203.05446.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2203_05446.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient

/-!
# Instance Generation: Random Even Degree Sequences and Connectedness-Restoring 2-Switches

This module formalizes the mathematical instance-generation procedures of Section 5
(`main.tex:526-545`) of Pinheiro, Alexandrino, Oliveira, de Souza, and Dias, *Algorithms for the
Maximum Eulerian Cycle Decomposition Problem* (`arXiv:2203.05446`).

## Main definitions

- `randomEvenDegreeSeq`: Algorithm 3 (`\label{alg:random_sequence}`, `main.tex:528-542`),
  constructing an even degree sequence from `n` vertices and `m - n` random vertex increments.
- `twoSwitch`: the edge-rewiring step (`main.tex:544`) replacing two edges `(u, v)` and `(x, y)`
  from distinct connected components with `(u, x)` and `(v, y)`.
- `TwoSwitchSelector`, `connectEvenGraph`: iterative application of `twoSwitch` while the number
  of connected components exceeds `1`.

## Main results

- `randomEvenDegreeSeq_even`, `two_le_randomEvenDegreeSeq`,
  `exists_pos_two_mul_randomEvenDegreeSeq`, `sum_randomEvenDegreeSeq`: Algorithm 3 returns positive
  even integers `d_i = 2 k_i` (`k_i ≥ 1`) summing to `2 m` whenever `m ≥ n` (`main.tex:526`).
- `twoSwitch_degree_eq`, `twoSwitch_card_edgeFinset_eq`: replacing `(u, v)` and `(x, y)` from
  distinct components by `(u, x)` and `(v, y)` preserves every vertex degree and total edge count
  (`main.tex:544`).
- `twoSwitch_natCard_connectedComponent_add_one`: on any finite even-degree graph, `twoSwitch`
  decreases the number of connected components by exactly `1` (`main.tex:544`).
- `connectEvenGraph_spec`: repeating `twoSwitch` on any nonempty finite graph with positive even
  degrees terminates in `Nat.card G.ConnectedComponent - 1` steps with a connected Eulerian graph
  having the exact same degree sequence (`main.tex:544`).
-/

public section

namespace Papers.arxiv_2203_05446

open SimpleGraph

section AlgorithmThree

/-- **Algorithm 3 (`\label{alg:random_sequence}`, `main.tex:528-542`)**: initializes a sequence
`S` of `n` entries all equal to `2`, and for each index `i` in `choices` (a list of `m - n`
indices in `Fin n`) increments `S_i ← S_i + 2`. -/
@[expose]
def randomEvenDegreeSeq (n : ℕ) (choices : List (Fin n)) : Fin n → ℕ :=
  choices.foldl (fun S i ↦ Function.update S i (S i + 2)) (fun _ ↦ 2)

private lemma randomEvenDegreeSeq_foldl_props (n : ℕ) (choices : List (Fin n)) (S₀ : Fin n → ℕ)
    (heven : ∀ j, Even (S₀ j)) (hpos : ∀ j, 2 ≤ S₀ j) :
    let res := choices.foldl (fun S i ↦ Function.update S i (S i + 2)) S₀
    (∀ j, Even (res j)) ∧ (∀ j, 2 ≤ res j) ∧
      ∑ j : Fin n, res j = (∑ j : Fin n, S₀ j) + 2 * choices.length := by
  induction choices generalizing S₀ with
  | nil =>
    exact ⟨heven, hpos, by simp⟩
  | cons i rest ih =>
    let S₁ := Function.update S₀ i (S₀ i + 2)
    have heven₁ : ∀ j, Even (S₁ j) := by
      intro j
      by_cases hji : j = i
      · subst hji
        obtain ⟨k, hk⟩ := heven j
        exact ⟨k + 1, by simp [S₁]; omega⟩
      · simpa [S₁, hji] using heven j
    have hpos₁ : ∀ j, 2 ≤ S₁ j := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp [S₁]
      · simpa [S₁, hji] using hpos j
    have hsum₁ : ∑ j : Fin n, S₁ j = (∑ j : Fin n, S₀ j) + 2 := by
      have hupd : ∑ j : Fin n, Function.update S₀ i (S₀ i + 2) j =
          (∑ j : Fin n, S₀ j) - S₀ i + (S₀ i + 2) := by
        rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
        have hadd := Finset.add_sum_erase Finset.univ S₀ (Finset.mem_univ i)
        omega
      have hle : S₀ i ≤ ∑ j : Fin n, S₀ j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      change ∑ j : Fin n, Function.update S₀ i (S₀ i + 2) j = _
      omega
    obtain ⟨hev_r, hpos_r, hsum_r⟩ := ih S₁ heven₁ hpos₁
    refine ⟨hev_r, hpos_r, ?_⟩
    simp only [List.foldl_cons, List.length_cons]
    rw [hsum_r, hsum₁]
    omega

/-- Every entry produced by Algorithm 3 is even (`main.tex:526`). -/
theorem randomEvenDegreeSeq_even (n : ℕ) (choices : List (Fin n)) (i : Fin n) :
    Even (randomEvenDegreeSeq n choices i) :=
  (randomEvenDegreeSeq_foldl_props n choices (fun _ ↦ 2) (fun _ ↦ ⟨1, rfl⟩)
    (fun _ ↦ le_rfl)).1 i

/-- Every entry produced by Algorithm 3 is at least `2` (`main.tex:526`). -/
theorem two_le_randomEvenDegreeSeq (n : ℕ) (choices : List (Fin n)) (i : Fin n) :
    2 ≤ randomEvenDegreeSeq n choices i :=
  (randomEvenDegreeSeq_foldl_props n choices (fun _ ↦ 2) (fun _ ↦ ⟨1, rfl⟩)
    (fun _ ↦ le_rfl)).2.1 i

/-- **Section 5 (`main.tex:526`)**: every degree produced by Algorithm 3 has the form `d_i = 2 k`
for some positive integer `k ≥ 1`. -/
theorem exists_pos_two_mul_randomEvenDegreeSeq (n : ℕ) (choices : List (Fin n)) (i : Fin n) :
    ∃ k : ℕ, 0 < k ∧ randomEvenDegreeSeq n choices i = 2 * k := by
  obtain ⟨k, hk⟩ := randomEvenDegreeSeq_even n choices i
  have h2 := two_le_randomEvenDegreeSeq n choices i
  exact ⟨k, by omega, by omega⟩

/-- **Section 5 (`main.tex:526`)**: for `m ≥ n` and `choices.length = m - n`, the degrees
returned by Algorithm 3 sum to `2 * m`. -/
theorem sum_randomEvenDegreeSeq (n m : ℕ) (hmn : n ≤ m) (choices : List (Fin n))
    (hlen : choices.length = m - n) :
    ∑ i : Fin n, randomEvenDegreeSeq n choices i = 2 * m := by
  have hsum := (randomEvenDegreeSeq_foldl_props n choices (fun _ ↦ 2) (fun _ ↦ ⟨1, rfl⟩)
    (fun _ ↦ le_rfl)).2.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hlen] at hsum
  unfold randomEvenDegreeSeq
  omega

end AlgorithmThree

section TwoSwitch

variable {V : Type*}

/-- **Section 5 (`main.tex:544`)**: the 2-switch replacing edges `(u, v)` and `(x, y)` by
`(u, x)` and `(v, y)`. -/
def twoSwitch (G : SimpleGraph V) (u v x y : V) : SimpleGraph V :=
  (G.deleteEdges ({s(u, v), s(x, y)} : Set (Sym2 V))) ⊔
    fromEdgeSet ({s(u, x), s(v, y)} : Set (Sym2 V))

/-- Adjacency characterization of `twoSwitch G u v x y`. -/
theorem twoSwitch_adj_iff {G : SimpleGraph V} {u v x y a b : V} :
    (twoSwitch G u v x y).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(u, v) ∧ s(a, b) ≠ s(x, y)) ∨
      ((s(a, b) = s(u, x) ∨ s(a, b) = s(v, y)) ∧ a ≠ b) := by
  unfold twoSwitch
  simp only [sup_adj, deleteEdges_adj, fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]

private lemma distinct_four_of_twoSwitch_hyps {G : SimpleGraph V} {u v x y : V}
    (huv : G.Adj u v) (hxy : G.Adj x y) (hcomp : ¬ G.Reachable u x) :
    u ≠ v ∧ x ≠ y ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
  refine ⟨huv.ne, hxy.ne, ?_, ?_, ?_, ?_⟩
  · intro h; subst h; exact hcomp (Reachable.refl _)
  · intro h; subst h; exact hcomp hxy.symm.reachable
  · intro h; subst h; exact hcomp huv.reachable
  · intro h; subst h; exact hcomp (huv.reachable.trans hxy.symm.reachable)

/-- **Section 5 (`main.tex:544`)**: replacing two edges `(u, v)` and `(x, y)` in distinct
connected components with `(u, x)` and `(v, y)` preserves the degree of every vertex. -/
theorem twoSwitch_degree_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) (hcomp : ¬ G.Reachable u x)
    [DecidableRel (twoSwitch G u v x y).Adj] (w : V) :
    (twoSwitch G u v x y).degree w = G.degree w := by
  classical
  obtain ⟨huv_ne, hxy_ne, hux_ne, huy_ne, hvx_ne, hvy_ne⟩ :=
    distinct_four_of_twoSwitch_hyps huv hxy hcomp
  have hnot_ux : ¬ G.Adj u x := fun h ↦ hcomp h.reachable
  have hnot_vy : ¬ G.Adj v y := fun h ↦
    hcomp (huv.reachable.trans (h.reachable.trans hxy.symm.reachable))
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  -- Helper: when replacing `a_old ∈ N(w)` with `a_new ∉ N(w)`, the degree is preserved.
  have hcard_swap : ∀ {a_old a_new : V}, a_old ∈ G.neighborFinset w → a_new ∉ G.neighborFinset w →
      (twoSwitch G u v x y).neighborFinset w = insert a_new ((G.neighborFinset w).erase a_old) →
      ((twoSwitch G u v x y).neighborFinset w).card = (G.neighborFinset w).card := by
    intro a_old a_new hold hnew heq
    rw [heq, Finset.card_insert_of_notMem (fun h ↦ hnew (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hold]
    have hpos : 0 < (G.neighborFinset w).card := Finset.card_pos.mpr ⟨a_old, hold⟩
    omega
  by_cases hwu : w = u
  · subst hwu
    refine hcard_swap ((G.mem_neighborFinset w v).mpr huv)
      (by simpa [G.mem_neighborFinset] using hnot_ux) ?_
    ext z
    simp only [mem_neighborFinset, twoSwitch_adj_iff, Finset.mem_insert, Finset.mem_erase,
      ne_eq, Sym2.eq_iff, huv_ne, hux_ne, huy_ne, false_and, true_and, or_false]
    by_cases hz : z = x
    · subst hz; simp [hux_ne]
    · simp [hz]; tauto
  · by_cases hwv : w = v
    · subst hwv
      refine hcard_swap ((G.mem_neighborFinset w u).mpr huv.symm)
        (by simpa [G.mem_neighborFinset] using hnot_vy) ?_
      ext z
      simp only [mem_neighborFinset, twoSwitch_adj_iff, Finset.mem_insert, Finset.mem_erase,
        ne_eq, Sym2.eq_iff, huv_ne.symm, hvx_ne, hvy_ne, false_and, true_and, or_false, false_or]
      by_cases hz : z = y
      · subst hz; simp [hvy_ne]
      · simp [hz]; tauto
    · by_cases hwx : w = x
      · subst hwx
        refine hcard_swap ((G.mem_neighborFinset w y).mpr hxy)
          (by simpa [G.mem_neighborFinset] using fun h ↦ hnot_ux h.symm) ?_
        ext z
        simp only [mem_neighborFinset, twoSwitch_adj_iff, Finset.mem_insert, Finset.mem_erase,
          ne_eq, Sym2.eq_iff, hux_ne.symm, hvx_ne.symm, hxy_ne, false_and, true_and, or_false,
          false_or]
        by_cases hz : z = u
        · subst hz; simp [hux_ne.symm]
        · simp [hz]; tauto
      · by_cases hwy : w = y
        · subst hwy
          refine hcard_swap ((G.mem_neighborFinset w x).mpr hxy.symm)
            (by simpa [G.mem_neighborFinset] using fun h ↦ hnot_vy h.symm) ?_
          ext z
          simp only [mem_neighborFinset, twoSwitch_adj_iff, Finset.mem_insert, Finset.mem_erase,
            ne_eq, Sym2.eq_iff, huy_ne.symm, hxy_ne.symm, hvy_ne.symm, false_and, true_and,
            or_false, false_or]
          by_cases hz : z = v
          · subst hz; simp [hvy_ne.symm]
          · simp [hz]; tauto
        · -- `w ∉ {u, v, x, y}`: neighborhood is unchanged.
          congr 1
          ext z
          simp only [mem_neighborFinset, twoSwitch_adj_iff, ne_eq, Sym2.eq_iff,
            hwu, hwv, hwx, hwy, false_and, or_self, not_false_eq_true, and_true, or_false]

/-- `twoSwitch` preserves the total number of edges (`main.tex:544`). -/
theorem twoSwitch_card_edgeFinset_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) (hcomp : ¬ G.Reachable u x)
    [DecidableRel (twoSwitch G u v x y).Adj] :
    (twoSwitch G u v x y).edgeFinset.card = G.edgeFinset.card := by
  have h1 := (twoSwitch G u v x y).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ w : V, (twoSwitch G u v x y).degree w = ∑ w : V, G.degree w :=
    Finset.sum_congr rfl fun w _ ↦ twoSwitch_degree_eq huv hxy hcomp w
  omega

/-- Reachability characterization after a `twoSwitch` on an even-degree graph: the components of
`u` and `x` merge into one component while all other components stay intact. -/
theorem twoSwitch_reachable_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ∀ w : V, Even (G.degree w)) {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y)
    (hcomp : ¬ G.Reachable u x) (a b : V) :
    (twoSwitch G u v x y).Reachable a b ↔
      G.Reachable a b ∨ (G.Reachable a u ∧ G.Reachable b x) ∨
        (G.Reachable a x ∧ G.Reachable b u) := by
  classical
  obtain ⟨huv_ne, hxy_ne, hux_ne, huy_ne, hvx_ne, hvy_ne⟩ :=
    distinct_four_of_twoSwitch_hyps huv hxy hcomp
  let H : SimpleGraph V := G.deleteEdges ({s(u, v), s(x, y)} : Set (Sym2 V))
  have hHG : H ≤ G := deleteEdges_le _
  have hHG' : H ≤ twoSwitch G u v x y := le_sup_left
  -- Since `G` has all even degrees, neither `s(u, v)` nor `s(x, y)` is a bridge of `G`.
  have hnot_br_uv : ¬ G.IsBridge s(u, v) := not_isBridge_of_even_degree hG huv
  have hnot_br_xy : ¬ G.IsBridge s(x, y) := not_isBridge_of_even_degree hG hxy
  -- Hence `u` and `v` remain reachable in `G.deleteEdges {s(u, v)}`, and any walk between them
  -- stays in `u`'s component so cannot touch `s(x, y)`.
  have huv_H : H.Reachable u v := by
    rw [isBridge_iff_forall_walk_mem_edges] at hnot_br_uv
    push Not at hnot_br_uv
    obtain ⟨w, hw⟩ := hnot_br_uv
    have hmem : ∀ e ∈ w.edges, e ∈ H.edgeSet := by
      intro e he
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨w.edges_subset_edgeSet he, ?_⟩
      rintro (rfl | rfl)
      · exact hw he
      · have hx_supp : x ∈ w.support := w.mem_support_of_mem_edges he (by simp)
        exact hcomp (w.takeUntil x hx_supp).reachable
    exact (w.transfer H hmem).reachable
  have hxy_H : H.Reachable x y := by
    rw [isBridge_iff_forall_walk_mem_edges] at hnot_br_xy
    push Not at hnot_br_xy
    obtain ⟨w, hw⟩ := hnot_br_xy
    have hmem : ∀ e ∈ w.edges, e ∈ H.edgeSet := by
      intro e he
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨w.edges_subset_edgeSet he, ?_⟩
      rintro (rfl | rfl)
      · have hu_supp : u ∈ w.support := w.mem_support_of_mem_edges he (by simp)
        exact hcomp (w.takeUntil u hu_supp).reachable.symm
      · exact hw he
    exact (w.transfer H hmem).reachable
  -- Therefore `G.Reachable p q → H.Reachable p q` for all `p, q`.
  have hG_to_H : ∀ {p q : V}, G.Reachable p q → H.Reachable p q := by
    intro p q ⟨w⟩
    induction w with
    | nil => exact Reachable.refl _
    | @cons p₁ p₂ p₃ hp₁₂ q' ih =>
      have hstep : H.Reachable p₁ p₂ := by
        by_cases h1 : s(p₁, p₂) = s(u, v)
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv_H
          · exact huv_H.symm
        · by_cases h2 : s(p₁, p₂) = s(x, y)
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxy_H
            · exact hxy_H.symm
          · exact (deleteEdges_adj.mpr ⟨hp₁₂, by simp [h1, h2]⟩).reachable
      exact hstep.trans ih
  have hG_to_G' : ∀ {p q : V}, G.Reachable p q → (twoSwitch G u v x y).Reachable p q :=
    fun h ↦ (hG_to_H h).mono hHG'
  have hux_G' : (twoSwitch G u v x y).Reachable u x :=
    (twoSwitch_adj_iff.mpr (Or.inr ⟨Or.inl rfl, hux_ne⟩)).reachable
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (Reachable.refl _)
    | @cons p₁ p₂ p₃ hp₁₂ q' ih =>
      have hstep : G.Reachable p₁ p₂ ∨ (G.Reachable p₁ u ∧ G.Reachable p₂ x) ∨
          (G.Reachable p₁ x ∧ G.Reachable p₂ u) := by
        rw [twoSwitch_adj_iff] at hp₁₂
        rcases hp₁₂ with ⟨hG₁₂, _, _⟩ | ⟨hnew, _⟩
        · exact Or.inl hG₁₂.reachable
        · rcases hnew with h1 | h2
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨Reachable.refl _, Reachable.refl _⟩)
            · exact Or.inr (Or.inr ⟨Reachable.refl _, Reachable.refl _⟩)
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨huv.symm.reachable, hxy.symm.reachable⟩)
            · exact Or.inr (Or.inr ⟨hxy.symm.reachable, huv.symm.reachable⟩)
      rcases hstep with h12 | ⟨h1u, h2x⟩ | ⟨h1x, h2u⟩ <;>
        rcases ih with h23 | ⟨h2u', h3x⟩ | ⟨h2x', h3u⟩
      · exact Or.inl (h12.trans h23)
      · exact Or.inr (Or.inl ⟨h12.trans h2u', h3x⟩)
      · exact Or.inr (Or.inr ⟨h12.trans h2x', h3u⟩)
      · exact Or.inr (Or.inl ⟨h1u, h23.symm.trans h2x⟩)
      · exact (hcomp (h2u'.symm.trans h2x)).elim
      · exact Or.inl (h1u.trans h3u.symm)
      · exact Or.inr (Or.inr ⟨h1x, h23.symm.trans h2u⟩)
      · exact Or.inl (h1x.trans h3x.symm)
      · exact (hcomp (h2u.symm.trans h2x')).elim
  · rintro (hab | ⟨hau, hbx⟩ | ⟨hax, hbu⟩)
    · exact hG_to_G' hab
    · exact (hG_to_G' hau).trans (hux_G'.trans (hG_to_G' hbx).symm)
    · exact (hG_to_G' hax).trans (hux_G'.symm.trans (hG_to_G' hbu).symm)

private lemma degree_eq_of_eq [Fintype V] {H₁ H₂ : SimpleGraph V}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (h : H₁ = H₂) (w : V) :
    H₁.degree w = H₂.degree w := by
  subst h
  simp only [← card_neighborFinset_eq_degree]
  congr 1
  ext z
  simp

/-- **Section 5 (`main.tex:544`)**: on any finite even-degree graph `G`, applying `twoSwitch` to
edges `(u, v)` and `(x, y)` in distinct connected components decreases the number of connected
components by exactly `1`. -/
theorem twoSwitch_natCard_connectedComponent_add_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ∀ w : V, Even (G.degree w)) {u v x y : V} (huv : G.Adj u v)
    (hxy : G.Adj x y) (hcomp : ¬ G.Reachable u x) :
    Nat.card (twoSwitch G u v x y).ConnectedComponent + 1 =
      Nat.card G.ConnectedComponent := by
  classical
  let G' := twoSwitch G u v x y
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hreach_iff := twoSwitch_reachable_iff hG huv hxy hcomp
  let cu : G.ConnectedComponent := G.connectedComponentMk u
  let cx : G.ConnectedComponent := G.connectedComponentMk x
  have hcux : cu ≠ cx := by
    intro h
    exact hcomp (ConnectedComponent.exact h)
  let φ : G.ConnectedComponent → G'.ConnectedComponent :=
    Quot.lift (fun a ↦ G'.connectedComponentMk a) (fun a b hab ↦
      ConnectedComponent.sound ((hreach_iff a b).mpr (Or.inl hab)))
  -- Restricting `φ` to `{ C : G.ConnectedComponent // C ≠ cx }` gives an equivalence with
  -- `G'.ConnectedComponent`.
  have hbij : Function.Bijective (fun C : { C : G.ConnectedComponent // C ≠ cx } ↦ φ C.1) := by
    constructor
    · intro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ heq
      induction C₁ using ConnectedComponent.ind with
      | _ a =>
        induction C₂ using ConnectedComponent.ind with
        | _ b =>
          have hab' : G'.Reachable a b := ConnectedComponent.exact heq
          rcases (hreach_iff a b).mp hab' with hab | ⟨_, hbx⟩ | ⟨hax, _⟩
          · exact Subtype.ext (ConnectedComponent.sound hab)
          · exact (h₂ (ConnectedComponent.sound hbx)).elim
          · exact (h₁ (ConnectedComponent.sound hax)).elim
    · intro C'
      induction C' using ConnectedComponent.ind with
      | _ a =>
        by_cases hax : G.Reachable a x
        · refine ⟨⟨cu, hcux⟩, ?_⟩
          exact ConnectedComponent.sound
            ((hreach_iff u a).mpr (Or.inr (Or.inl ⟨Reachable.refl u, hax⟩)))
        · refine ⟨⟨G.connectedComponentMk a, fun h ↦ hax (ConnectedComponent.exact h)⟩, rfl⟩
  have hcard_eq : Fintype.card { C : G.ConnectedComponent // C ≠ cx } =
      Fintype.card G'.ConnectedComponent :=
    Fintype.card_of_bijective hbij
  have hcard_sub : Fintype.card { C : G.ConnectedComponent // C ≠ cx } + 1 =
      Fintype.card G.ConnectedComponent := by
    rw [Fintype.card_subtype_compl]
    have h1 : Fintype.card { x : G.ConnectedComponent // x = cx } = 1 :=
      Fintype.card_unique
    have hpos : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cu⟩
    omega
  change Fintype.card G'.ConnectedComponent + 1 = Fintype.card G.ConnectedComponent
  omega

/-- Choice oracle for one iteration of the connectedness-restoring 2-switch loop (`main.tex:544`):
whenever a finite graph has `> 1` connected components and positive even degrees, picks two edges
`(u, v)` and `(x, y)` in distinct connected components. -/
structure TwoSwitchSelector (V : Type*) [Fintype V] where
  /-- Picks `(u, v)` and `(x, y)` with `K.Adj u v`, `K.Adj x y`, and `¬ K.Reachable u x`. -/
  pickEdges :
    ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      (∀ w : V, Even (K.degree w) ∧ 0 < K.degree w) →
      1 < Nat.card K.ConnectedComponent →
      { p : (V × V) × (V × V) //
        K.Adj p.1.1 p.1.2 ∧ K.Adj p.2.1 p.2.2 ∧ ¬ K.Reachable p.1.1 p.2.1 }

/-- Canonical non-vacuity instance: every finite vertex type admits a `TwoSwitchSelector`. -/
noncomputable def canonicalTwoSwitchSelector (V : Type*) [Fintype V] : TwoSwitchSelector V where
  pickEdges := fun K _ hdeg hgt1 ↦ by
    have : Fintype K.ConnectedComponent := Fintype.ofFinite _
    have hex : ∃ p : (V × V) × (V × V),
        K.Adj p.1.1 p.1.2 ∧ K.Adj p.2.1 p.2.2 ∧ ¬ K.Reachable p.1.1 p.2.1 := by
      rw [Nat.card_eq_fintype_card] at hgt1
      have hnt : Nontrivial K.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp hgt1
      obtain ⟨C₁, C₂, hne⟩ := hnt
      induction C₁ using ConnectedComponent.ind with
      | _ u =>
        induction C₂ using ConnectedComponent.ind with
        | _ x =>
          have hnr : ¬ K.Reachable u x := fun h ↦ hne (ConnectedComponent.sound h)
          obtain ⟨v, huv⟩ := (K.degree_pos_iff_exists_adj u).mp (hdeg u).2
          obtain ⟨y, hxy⟩ := (K.degree_pos_iff_exists_adj x).mp (hdeg x).2
          exact ⟨((u, v), (x, y)), huv, hxy, hnr⟩
    exact ⟨hex.choose, hex.choose_spec⟩

/-- **Section 5 (`main.tex:544`)**: iterative connectedness-restoring procedure applying `twoSwitch`
while the number of connected components exceeds `1`. Returns `(G*, steps)`. -/
noncomputable def connectEvenGraph [Fintype V] (sel : TwoSwitchSelector V)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ w : V, Even (G.degree w) ∧ 0 < G.degree w) :
    SimpleGraph V × ℕ :=
  if hgt1 : 1 < Nat.card G.ConnectedComponent then
    let pick := sel.pickEdges G hdeg hgt1
    let G' := twoSwitch G pick.1.1.1 pick.1.1.2 pick.1.2.1 pick.1.2.2
    let _ : DecidableRel G'.Adj := Classical.decRel _
    let hdeg' : ∀ w : V, Even (G'.degree w) ∧ 0 < G'.degree w := fun w ↦ by
      rw [twoSwitch_degree_eq pick.2.1 pick.2.2.1 pick.2.2.2 w]
      exact hdeg w
    let res := connectEvenGraph sel G' hdeg'
    (res.1, res.2 + 1)
  else
    (G, 0)
termination_by Nat.card G.ConnectedComponent
decreasing_by
  have hdrop := twoSwitch_natCard_connectedComponent_add_one (fun w ↦ (hdeg w).1)
    pick.2.1 pick.2.2.1 pick.2.2.2
  dsimp only [pick] at hdrop
  omega

/-- **Section 5 (`main.tex:544`)**: on any nonempty finite simple graph `G` where every vertex has
positive even degree (such as any realization of Algorithm 3's output), `connectEvenGraph`
terminates in `Nat.card G.ConnectedComponent - 1` 2-switches and produces a **connected
Eulerian graph** `G*` with the exact same degree at every vertex. -/
theorem connectEvenGraph_spec [Fintype V] [Nonempty V] (sel : TwoSwitchSelector V)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ w : V, Even (G.degree w) ∧ 0 < G.degree w) :
    let res := connectEvenGraph sel G hdeg
    res.1.Connected ∧
    (∀ [DecidableRel res.1.Adj] (w : V), res.1.degree w = G.degree w) ∧
    HasEulerianCircuit res.1 ∧
    res.2 + 1 = Nat.card G.ConnectedComponent := by
  have hmain : ∀ (c : ℕ) (K : SimpleGraph V) [DecidableRel K.Adj]
      (hK : ∀ w : V, Even (K.degree w) ∧ 0 < K.degree w),
      Nat.card K.ConnectedComponent = c →
      let res := connectEvenGraph sel K hK
      res.1.Connected ∧
      (∀ [DecidableRel res.1.Adj] (w : V), res.1.degree w = K.degree w) ∧
      HasEulerianCircuit res.1 ∧
      res.2 + 1 = c := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro K _ hK hc
      by_cases hgt1 : 1 < Nat.card K.ConnectedComponent
      · set pick := sel.pickEdges K hK hgt1
        set K' := twoSwitch K pick.1.1.1 pick.1.1.2 pick.1.2.1 pick.1.2.2
        let _ : DecidableRel K'.Adj := Classical.decRel _
        have hK' : ∀ w : V, Even (K'.degree w) ∧ 0 < K'.degree w := fun w ↦ by
          rw [twoSwitch_degree_eq pick.2.1 pick.2.2.1 pick.2.2.2 w]
          exact hK w
        have hstep : connectEvenGraph sel K hK =
            let res := connectEvenGraph sel K' hK'
            (res.1, res.2 + 1) := by
          conv_lhs => unfold connectEvenGraph
          simp only [hgt1, ↓reduceDIte]
          rfl
        have hdrop : Nat.card K'.ConnectedComponent + 1 = Nat.card K.ConnectedComponent :=
          twoSwitch_natCard_connectedComponent_add_one (fun w ↦ (hK w).1)
            pick.2.1 pick.2.2.1 pick.2.2.2
        have hlt : Nat.card K'.ConnectedComponent < c := by omega
        obtain ⟨hconn', hdeg', heul', hsteps'⟩ :=
          ih (Nat.card K'.ConnectedComponent) hlt K' hK' rfl
        have hres1 : (connectEvenGraph sel K hK).1 = (connectEvenGraph sel K' hK').1 := by
          rw [hstep]
        have hres2 : (connectEvenGraph sel K hK).2 = (connectEvenGraph sel K' hK').2 + 1 := by
          rw [hstep]
        refine ⟨by rw [hres1]; exact hconn', fun w ↦ ?_, by rw [hres1]; exact heul', by omega⟩
        have : DecidableRel (connectEvenGraph sel K' hK').1.Adj := Classical.decRel _
        calc
          (connectEvenGraph sel K hK).1.degree w = (connectEvenGraph sel K' hK').1.degree w :=
            degree_eq_of_eq hres1 w
          _ = K'.degree w := hdeg' w
          _ = K.degree w := twoSwitch_degree_eq pick.2.1 pick.2.2.1 pick.2.2.2 w
      · have hstep : connectEvenGraph sel K hK = (K, 0) := by
          conv_lhs => unfold connectEvenGraph
          simp only [hgt1, ↓reduceDIte]
        have : Fintype K.ConnectedComponent := Fintype.ofFinite _
        have hpos_c : 0 < Nat.card K.ConnectedComponent := by
          rw [Nat.card_eq_fintype_card]
          obtain ⟨v₀⟩ := ‹Nonempty V›
          exact Fintype.card_pos_iff.mpr ⟨K.connectedComponentMk v₀⟩
        have hcard1 : Fintype.card K.ConnectedComponent = 1 := by
          rw [Nat.card_eq_fintype_card] at hgt1 hpos_c
          omega
        have hsub : Subsingleton K.ConnectedComponent :=
          Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
        have hconn : K.Connected :=
          { preconnected := fun a b ↦
              ConnectedComponent.exact (Subsingleton.elim (K.connectedComponentMk a)
                (K.connectedComponentMk b))
            nonempty := ‹Nonempty V› }
        have heul : HasEulerianCircuit K :=
          hasEulerianCircuit_of_connected_even_degree hconn (fun w ↦ (hK w).1)
        have hres1 : (connectEvenGraph sel K hK).1 = K := by rw [hstep]
        refine ⟨by rw [hres1]; exact hconn, fun w ↦ degree_eq_of_eq hres1 w,
          by rw [hres1]; exact heul, ?_⟩
        rw [hstep]
        dsimp only
        rw [Nat.card_eq_fintype_card] at hc
        omega
  exact hmain (Nat.card G.ConnectedComponent) G hdeg rfl

end TwoSwitch

end Papers.arxiv_2203_05446
