module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony V. Petyuk, "On
   word-representability of simplified de Bruijn graphs", arXiv:2210.14762,
   https://arxiv.org/abs/2210.14762. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.WordRepresentable.Characterization
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Semi-Transitive Orientations, 3-Colorable Graphs, and Odd Wheels

This module formalizes the foundational theorems and lemmas of word-representability stated and
used in Petyuk, *On word-representability of simplified de Bruijn graphs* (arXiv:2210.14762),
all proved under standard Lean axioms:

- Theorem 1 (`key-thm`, Halldórsson–Kitaev–Pyatkin): a finite graph is word-representable if and
  only if it is semi-transitively orientable (`theorem_wordRepresentable_iff_semiTransitive`).
- Theorem 2 (`3-col`, Halldórsson–Kitaev–Pyatkin): every 3-colorable graph is semi-transitively
  orientable, and every finite 3-colorable graph is word-representable
  (`theorem_threeColorable_wordRepresentable`).
- Lemma 6 (`lemma`, Kitaev–Pyatkin): in a semi-transitively oriented graph, if $m - 2$ edges of a
  non-clique cycle of length $m \ge 4$ are oriented in one direction, then the remaining two edges
  are oriented in the opposite direction (`lemma_nonCliqueCycle_orientation_forward`,
  `lemma_nonCliqueCycle_orientation_backward`).
- Lemma 7 (`appendix2`, Kitaev–Sun): if $G$ is word-representable and $u$ is any vertex, then $G$
  admits a semi-transitive orientation with source $u$ (`lemma_exists_semiTransitive_with_source`).
- Non-word-representability of odd wheel graphs $W_{2m+1}$ ($m \ge 2$) and in particular $W_5$
  (`not_isWordRepresentable_wheelGraph_five`).
-/

namespace Papers.arxiv_2210_14762

public section

/-- **Theorem 1** (, Halldórsson–Kitaev–Pyatkin): a finite graph is
word-representable if and only if it is semi-transitively orientable. -/
theorem theorem_wordRepresentable_iff_semiTransitive {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsWordRepresentable ↔ G.SemiTransitivelyOrientable :=
  SimpleGraph.isWordRepresentable_iff_semiTransitivelyOrientable

/-- Any 3-colorable graph admits a semi-transitive orientation obtained by directing every edge
from the smaller color to the larger color (so no directed path has length 3). -/
theorem semiTransitivelyOrientable_of_colorable_three {V : Type*} {G : SimpleGraph V}
    (hc : G.Colorable 3) : G.SemiTransitivelyOrientable := by
  obtain ⟨c⟩ := hc
  refine ⟨⟨fun u v ↦ G.Adj u v ∧ c u < c v⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u v huv hvu
    exact lt_asymm huv.2 hvu.2
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h.1
      · exact h.1.symm
    · intro huv
      refine ⟨G.ne_of_adj huv, ?_⟩
      rcases lt_or_gt_of_ne (c.valid huv) with hlt | hgt
      · exact Or.inl ⟨huv, hlt⟩
      · exact Or.inr ⟨huv.symm, hgt⟩
  · have hmono : ∀ {u v : V},
        Relation.TransGen (fun x y ↦ G.Adj x y ∧ c x < c y) u v → c u < c v := by
      intro u v h
      induction h with
      | single hxy => exact hxy.2
      | tail _ hxy ih => exact ih.trans hxy.2
    exact fun v hv ↦ lt_irrefl _ (hmono hv)
  · intro n hn a _ hchain _ _ _ _
    have h01 : (c (a ⟨0, by omega⟩)).1 < (c (a ⟨1, by omega⟩)).1 := (hchain 0 (by omega)).2
    have h12 : (c (a ⟨1, by omega⟩)).1 < (c (a ⟨2, by omega⟩)).1 := (hchain 1 (by omega)).2
    have h23 : (c (a ⟨2, by omega⟩)).1 < (c (a ⟨3, by omega⟩)).1 := (hchain 2 (by omega)).2
    have h3 : (c (a ⟨3, by omega⟩)).1 < 3 := (c (a ⟨3, by omega⟩)).2
    omega

/-- **Theorem 2** (, Halldórsson–Kitaev–Pyatkin): any finite 3-colorable graph is
word-representable. -/
theorem theorem_threeColorable_wordRepresentable {V : Type*} [Finite V] {G : SimpleGraph V}
    (hc : G.Colorable 3) : G.IsWordRepresentable :=
  (theorem_wordRepresentable_iff_semiTransitive G).mpr
    (semiTransitivelyOrientable_of_colorable_three hc)

/-- Next index around a cycle of length `m` (with `0 < m`). -/
def cycleNext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩

/-- Definitional formula for `cycleNext`. -/
lemma cycleNext_val {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (cycleNext hm i).1 = (i.1 + 1) % m := by
  rfl

/-- Helper: in an orientation `D` of `G`, every edge of `G` is oriented in some direction. -/
lemma orientation_adj_or {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) {u v : V} (huv : G.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  have h := hD.toSimpleGraphInclusive_eq
  rw [← h, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
  exact huv.2

/-- Helper: in an orientation `D` of `G`, any directed arc is an edge of `G`. -/
lemma orientation_graph_adj {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) {u v : V} (huv : D.Adj u v) : G.Adj u v := by
  have h := hD.toSimpleGraphInclusive_eq
  rw [← h, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨fun heq ↦ hD.1 (heq ▸ huv) (heq ▸ huv), Or.inl huv⟩

/-- Modular reduction of a natural number strictly below `2 * m`. -/
private lemma mod_eq_ite_of_lt_two_mul {a m : ℕ} (ha : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

/-- Core obstruction for Lemma 6: in a semi-transitive orientation of `G`, a non-clique cycle of
length `m ≥ 4` cannot have `m - 1` edges oriented in the forward cyclic direction. -/
private lemma not_forall_ne_cycle_forward {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {m : ℕ} (hm : 4 ≤ m) (x : Fin m → V)
    (hinj : Function.Injective x)
    (hcyc : ∀ i : Fin m, G.Adj (x i) (x (cycleNext (by omega) i)))
    (hnotClique : ¬ G.IsClique (Set.range x))
    (k : Fin m)
    (hforw : ∀ i : Fin m, i ≠ k → D.Adj (x i) (x (cycleNext (by omega) i))) : False := by
  have hm0 : 0 < m := by omega
  let idx : Fin m → Fin m := fun t ↦ ⟨(k.1 + 1 + t.1) % m, Nat.mod_lt _ hm0⟩
  have hidx_inj : Function.Injective idx := by
    intro t₁ t₂ h
    have hval : (k.1 + 1 + t₁.1) % m = (k.1 + 1 + t₂.1) % m := congrArg Fin.val h
    have ht1 : t₁.1 < m := t₁.2
    have ht2 : t₂.1 < m := t₂.2
    have hk : k.1 < m := k.2
    rw [mod_eq_ite_of_lt_two_mul (by omega), mod_eq_ite_of_lt_two_mul (by omega)] at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  let a : Fin m → V := fun t ↦ x (idx t)
  have ha_inj : Function.Injective a := hinj.comp hidx_inj
  have hstep_idx : ∀ (t : ℕ) (ht : t + 1 < m),
      cycleNext hm0 (idx ⟨t, by omega⟩) = idx ⟨t + 1, ht⟩ := by
    intro t ht
    apply Fin.ext
    simp only [cycleNext_val, idx]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hidx_ne_k : ∀ (t : ℕ) (ht : t + 1 < m), idx ⟨t, by omega⟩ ≠ k := by
    intro t ht heq
    have hval : (k.1 + 1 + t) % m = k.1 := congrArg Fin.val heq
    have hk : k.1 < m := k.2
    rw [mod_eq_ite_of_lt_two_mul (by omega)] at hval
    split_ifs at hval <;> omega
  have hchain : ∀ (t : ℕ) (ht : t + 1 < m), D.Adj (a ⟨t, by omega⟩) (a ⟨t + 1, ht⟩) := by
    intro t ht
    change D.Adj (x (idx ⟨t, by omega⟩)) (x (idx ⟨t + 1, ht⟩))
    rw [← hstep_idx t ht]
    exact hforw (idx ⟨t, by omega⟩) (hidx_ne_k t ht)
  have h0 : idx ⟨0, by omega⟩ = cycleNext hm0 k := by
    apply Fin.ext
    simp [idx, cycleNext_val]
  have hlast : idx ⟨m - 1, by omega⟩ = k := by
    apply Fin.ext
    have hk : k.1 < m := k.2
    simp only [idx]
    have : k.1 + 1 + (m - 1) = k.1 + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hedge : G.Adj (a ⟨m - 1, by omega⟩) (a ⟨0, by omega⟩) := by
    change G.Adj (x (idx ⟨m - 1, by omega⟩)) (x (idx ⟨0, by omega⟩))
    rw [hlast, h0]
    exact hcyc k
  rcases orientation_adj_or hD.isOrientationOf hedge with hback | hshort
  · have hreach : ∀ (t : ℕ) (ht : t < m),
        0 < t → Relation.TransGen D.Adj (a ⟨0, by omega⟩) (a ⟨t, ht⟩) := by
      intro t ht hpos
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht0 : t = 0
        · subst ht0
          exact Relation.TransGen.single (hchain 0 ht)
        · exact Relation.TransGen.tail (ih (by omega) (by omega)) (hchain t ht)
    have hloop : Relation.TransGen D.Adj (a ⟨0, by omega⟩) (a ⟨0, by omega⟩) :=
      Relation.TransGen.tail (hreach (m - 1) (by omega) (by omega)) hback
    exact hD.isAcyclic (a ⟨0, by omega⟩) hloop
  · have hall : ∀ p q : Fin m, p < q → D.Adj (a p) (a q) :=
      hD.isShortcutFree m hm a ha_inj hchain hshort
    apply hnotClique
    intro u hu v hv huv
    rcases hu with ⟨i, rfl⟩
    rcases hv with ⟨j, rfl⟩
    have hidx_surj : Function.Surjective idx := Finite.injective_iff_surjective.mp hidx_inj
    obtain ⟨p, hp⟩ := hidx_surj i
    obtain ⟨q, hq⟩ := hidx_surj j
    have hpq : p ≠ q := fun h ↦ huv (by rw [← hp, ← hq, h])
    rw [← hp, ← hq]
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact orientation_graph_adj hD.isOrientationOf (hall p q hlt)
    · exact (orientation_graph_adj hD.isOrientationOf (hall q p hgt)).symm

/-- **Lemma 6** (, Kitaev–Pyatkin, forward direction): if `m - 2` edges of a
non-clique cycle `C = x_0 x_1 ... x_{m-1} x_0` (`m ≥ 4`) in a semi-transitively oriented graph
are oriented forward (`x_i → x_{i+1}`), then every remaining edge of `C` is oriented backward
(`x_{i+1} → x_i`). -/
theorem lemma_nonCliqueCycle_orientation_forward {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {m : ℕ} (hm : 4 ≤ m) (x : Fin m → V)
    (hinj : Function.Injective x)
    (hcyc : ∀ i : Fin m, G.Adj (x i) (x (cycleNext (by omega) i)))
    (hnotClique : ¬ G.IsClique (Set.range x))
    (S : Finset (Fin m)) (hcard : m - 2 ≤ S.card)
    (hS : ∀ i ∈ S, D.Adj (x i) (x (cycleNext (by omega) i))) :
    ∀ j : Fin m, j ∉ S → D.Adj (x (cycleNext (by omega) j)) (x j) := by
  intro j hj
  rcases orientation_adj_or hD.isOrientationOf (hcyc j) with hfwd | hbwd
  · exfalso
    let S' : Finset (Fin m) := insert j S
    have hcard' : m - 1 ≤ S'.card := by
      rw [Finset.card_insert_of_notMem hj]
      omega
    have hcompl_card : (Finset.univ \ S').card ≤ 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hS'_forw : ∀ i ∈ S', D.Adj (x i) (x (cycleNext (by omega) i)) := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact hfwd
      · exact hS i hiS
    by_cases hemp : (Finset.univ \ S').Nonempty
    · obtain ⟨k, hk⟩ := hemp
      apply not_forall_ne_cycle_forward hD hm x hinj hcyc hnotClique k
      intro i hik
      apply hS'_forw
      by_contra hiS'
      have hi_mem : i ∈ Finset.univ \ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS'⟩
      have hsub : ({i, k} : Finset (Fin m)) ⊆ Finset.univ \ S' := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hi_mem
        · rw [Finset.mem_singleton.mp hz]; exact hk
      have h2 : 2 ≤ (Finset.univ \ S').card := by
        calc 2 = ({i, k} : Finset (Fin m)).card := (Finset.card_pair hik).symm
          _ ≤ (Finset.univ \ S').card := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply not_forall_ne_cycle_forward hD hm x hinj hcyc hnotClique ⟨0, by omega⟩
      intro i _
      apply hS'_forw
      by_contra hiS'
      have : i ∈ (∅ : Finset (Fin m)) := hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS'⟩
      simp at this
  · exact hbwd

/-- **Lemma 6** (, Kitaev–Pyatkin, backward direction): if `m - 2` edges of a
non-clique cycle `C = x_0 x_1 ... x_{m-1} x_0` (`m ≥ 4`) in a semi-transitively oriented graph
are oriented backward (`x_{i+1} → x_i`), then every remaining edge of `C` is oriented forward
(`x_i → x_{i+1}`). -/
theorem lemma_nonCliqueCycle_orientation_backward {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {m : ℕ} (hm : 4 ≤ m) (x : Fin m → V)
    (hinj : Function.Injective x)
    (hcyc : ∀ i : Fin m, G.Adj (x i) (x (cycleNext (by omega) i)))
    (hnotClique : ¬ G.IsClique (Set.range x))
    (S : Finset (Fin m)) (hcard : m - 2 ≤ S.card)
    (hS : ∀ i ∈ S, D.Adj (x (cycleNext (by omega) i)) (x i)) :
    ∀ j : Fin m, j ∉ S → D.Adj (x j) (x (cycleNext (by omega) j)) := by
  have hrev := lemma_nonCliqueCycle_orientation_forward hD.reverse hm x hinj hcyc hnotClique S
    hcard (fun i hi ↦ by simpa only [Digraph.reverse_adj] using hS i hi)
  intro j hj
  simpa only [Digraph.reverse_adj] using hrev j hj

/-- **Lemma 7** (, Kitaev–Sun): if `G` is word-representable and `u` is an
arbitrary vertex of `G`, then there exists a semi-transitive orientation of `G` in which `u` is a
source (`D.IsSource u`). -/
theorem lemma_exists_semiTransitive_with_source {V : Type*} {G : SimpleGraph V}
    (hG : G.IsWordRepresentable) (u : V) :
    ∃ D : Digraph V, D.IsSemiTransitiveOrientationOf G ∧ D.IsSource u := by
  classical
  rw [SimpleGraph.isWordRepresentable_iff] at hG
  obtain ⟨k, hk, w, hunif, hrep⟩ := hG
  let r : ℕ := w.idxOf u
  let w' : List V := w.rotate r
  have hunif' : w'.IsKUniform k := (List.isKUniform_rotate_iff k r w).mpr hunif
  have hrep' : G.WordRepresents w' :=
    (SimpleGraph.wordRepresents_rotate_iff_of_isKUniform G hunif r).mpr hrep
  refine ⟨Digraph.firstOccurrenceOrientation G w',
    hrep'.isSemiTransitiveOrientationOf_firstOccurrenceOrientation hunif' hk, ?_⟩
  have hu_mem : u ∈ w := hrep.1 u
  have hr_lt : r < w.length := List.idxOf_lt_length_of_mem hu_mem
  have hw_pos : 0 < w.length := Nat.zero_lt_of_lt hr_lt
  have hw'_len : 0 < w'.length := by simp [w', hw_pos]
  have hw'_head : w'[0]'hw'_len = u := by
    have hget : (w.rotate r)[0]'(by simpa using hw_pos) =
        w[(0 + r) % w.length]'(Nat.mod_lt _ hw_pos) :=
      List.getElem_rotate (l := w) (n := r) (k := 0) (h := by simpa using hw_pos)
    simp only [w', hget, Nat.zero_add, Nat.mod_eq_of_lt hr_lt]
    exact List.getElem_idxOf hr_lt
  have hidx_u : w'.idxOf u = 0 := by
    cases hw' : w' with
    | nil => simp [hw'] at hw'_len
    | cons a rest =>
      have ha : a = u := by simpa [hw'] using hw'_head
      subst ha
      simp
  rw [Digraph.isSource_iff]
  intro v hv
  rw [Digraph.firstOccurrenceOrientation_adj] at hv
  omega

/-- Every odd wheel graph `wheelGraph (2 * m + 1)` with `m ≥ 2` is non-word-representable. -/
theorem not_isWordRepresentable_odd_wheelGraph {m : ℕ} (hm : 2 ≤ m) :
    ¬ (SimpleGraph.wheelGraph (2 * m + 1)).IsWordRepresentable := by
  classical
  intro hrep
  obtain ⟨D, hD, hsrc⟩ := lemma_exists_semiTransitive_with_source hrep none
  have hhub : ∀ i : Fin (2 * m + 1), D.Adj none (some i) := by
    intro i
    rcases orientation_adj_or hD.isOrientationOf (SimpleGraph.wheelGraph_adj_none_some _ i) with
      h | h
    · exact h
    · exact False.elim (hsrc.not_adj (some i) h)
  have hpos : 0 < 2 * m + 1 := by omega
  let step : Fin (2 * m + 1) → Fin (2 * m + 1) := cycleNext hpos
  let e : Fin (2 * m + 1) → Bool := fun i ↦ decide (D.Adj (some i) (some (step i)))
  have hex : ∃ i : Fin (2 * m + 1), e i = e (step i) := by
    by_contra hall
    push Not at hall
    have halt : ∀ (t : ℕ) (ht : t < 2 * m + 1),
        e ⟨t, ht⟩ = if t % 2 = 0 then e ⟨0, hpos⟩ else !e ⟨0, hpos⟩ := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hprev := ih (by omega)
        have hstep := hall ⟨t, by omega⟩
        have hsucc : step ⟨t, by omega⟩ = ⟨t + 1, ht⟩ := by
          apply Fin.ext
          simp only [step, cycleNext_val]
          exact Nat.mod_eq_of_lt ht
        rw [hsucc] at hstep
        by_cases hpar : t % 2 = 0
        · have hpar' : (t + 1) % 2 ≠ 0 := by omega
          simp only [hpar, ↓reduceIte] at hprev
          simp only [hpar', ↓reduceIte]
          rw [hprev] at hstep
          cases he0 : e ⟨0, hpos⟩ <;> cases hcur : e ⟨t + 1, ht⟩ <;> simp_all
        · have hpar' : (t + 1) % 2 = 0 := by omega
          simp only [hpar, ↓reduceIte] at hprev
          simp only [hpar', ↓reduceIte]
          rw [hprev] at hstep
          cases he0 : e ⟨0, hpos⟩ <;> cases hcur : e ⟨t + 1, ht⟩ <;> simp_all
    have hlast := halt (2 * m) (by omega)
    have hpar_last : (2 * m) % 2 = 0 := by omega
    simp only [hpar_last, ↓reduceIte] at hlast
    have hwrap : step ⟨2 * m, by omega⟩ = ⟨0, hpos⟩ := by
      apply Fin.ext
      simp only [step, cycleNext_val, Nat.mod_self]
    have hcontra := hall ⟨2 * m, by omega⟩
    rw [hwrap] at hcontra
    exact hcontra hlast
  obtain ⟨i, hi⟩ := hex
  have hsub_val : ∀ a b : Fin (2 * m + 1),
      (a - b).1 = if b.1 ≤ a.1 then a.1 - b.1 else 2 * m + 1 + a.1 - b.1 := by
    intro a b
    have ha : a.1 < 2 * m + 1 := a.2
    have hb : b.1 < 2 * m + 1 := b.2
    rw [Fin.val_sub]
    split_ifs with hle
    · have h1 : 2 * m + 1 - b.1 + a.1 = (2 * m + 1) + (a.1 - b.1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hstep_val : ∀ j : Fin (2 * m + 1),
      (step j).1 = if j.1 + 1 < 2 * m + 1 then j.1 + 1 else 0 := by
    intro j
    have hj : j.1 < 2 * m + 1 := j.2
    simp only [step, cycleNext_val]
    rw [mod_eq_ite_of_lt_two_mul (by omega)]
    split_ifs <;> omega
  have hrim : ∀ j : Fin (2 * m + 1),
      (SimpleGraph.wheelGraph (2 * m + 1)).Adj (some j) (some (step j)) := by
    intro j
    rw [SimpleGraph.wheelGraph_adj_some_some, SimpleGraph.cycleGraph_adj']
    right
    rw [hsub_val, hstep_val]
    have hj : j.1 < 2 * m + 1 := j.2
    split_ifs <;> omega
  have hnot_diag : ¬ (SimpleGraph.wheelGraph (2 * m + 1)).Adj (some i) (some (step (step i))) := by
    rw [SimpleGraph.wheelGraph_adj_some_some, SimpleGraph.cycleGraph_adj']
    have hi1 := hstep_val i
    have hi2 := hstep_val (step i)
    have hilt : i.1 < 2 * m + 1 := i.2
    rw [hsub_val, hsub_val]
    split_ifs at hi1 hi2 ⊢ <;> omega
  have hne01 : i ≠ step i := by
    intro h
    have hval := congrArg Fin.val h
    have hi1 := hstep_val i
    have hilt : i.1 < 2 * m + 1 := i.2
    split_ifs at hi1 <;> omega
  have hne12 : step i ≠ step (step i) := by
    intro h
    have hval := congrArg Fin.val h
    have hi2 := hstep_val (step i)
    have hlt : (step i).1 < 2 * m + 1 := (step i).2
    split_ifs at hi2 <;> omega
  have hne02 : i ≠ step (step i) := by
    intro h
    have hval := congrArg Fin.val h
    have hi1 := hstep_val i
    have hi2 := hstep_val (step i)
    have hilt : i.1 < 2 * m + 1 := i.2
    split_ifs at hi1 hi2 <;> omega
  cases hei : e i with
  | true =>
    have h1 : D.Adj (some i) (some (step i)) := of_decide_eq_true hei
    have h2 : D.Adj (some (step i)) (some (step (step i))) :=
      of_decide_eq_true (hi.symm.trans hei)
    let a : Fin 4 → Option (Fin (2 * m + 1)) :=
      ![none, some i, some (step i), some (step (step i))]
    have ha_inj : Function.Injective a := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;>
        simp [a, hne01, hne12, hne02, hne01.symm, hne12.symm, hne02.symm] at hpq ⊢
    have hchain : ∀ (t : ℕ) (ht : t + 1 < 4), D.Adj (a ⟨t, by omega⟩) (a ⟨t + 1, ht⟩) := by
      intro t ht
      match t with
      | 0 => exact hhub i
      | 1 => exact h1
      | 2 => exact h2
    have hdiag := hD.isShortcutFree 4 (le_refl 4) a ha_inj hchain (hhub (step (step i)))
      ⟨1, by omega⟩ ⟨3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    exact hnot_diag (orientation_graph_adj hD.isOrientationOf hdiag)
  | false =>
    have h1n : ¬ D.Adj (some i) (some (step i)) := of_decide_eq_false hei
    have h2n : ¬ D.Adj (some (step i)) (some (step (step i))) :=
      of_decide_eq_false (hi.symm.trans hei)
    have h1 : D.Adj (some (step i)) (some i) :=
      (orientation_adj_or hD.isOrientationOf (hrim i)).resolve_left h1n
    have h2 : D.Adj (some (step (step i))) (some (step i)) :=
      (orientation_adj_or hD.isOrientationOf (hrim (step i))).resolve_left h2n
    let a : Fin 4 → Option (Fin (2 * m + 1)) :=
      ![none, some (step (step i)), some (step i), some i]
    have ha_inj : Function.Injective a := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;>
        simp [a, hne01, hne12, hne02, hne01.symm, hne12.symm, hne02.symm] at hpq ⊢
    have hchain : ∀ (t : ℕ) (ht : t + 1 < 4), D.Adj (a ⟨t, by omega⟩) (a ⟨t + 1, ht⟩) := by
      intro t ht
      match t with
      | 0 => exact hhub (step (step i))
      | 1 => exact h2
      | 2 => exact h1
    have hdiag := hD.isShortcutFree 4 (le_refl 4) a ha_inj hchain (hhub i)
      ⟨1, by omega⟩ ⟨3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    exact hnot_diag (orientation_graph_adj hD.isOrientationOf hdiag).symm

/-- The wheel graph $W_5$ on six vertices is non-word-representable (Section 1.1 & Section 3). -/
theorem not_isWordRepresentable_wheelGraph_five :
    ¬ (SimpleGraph.wheelGraph 5).IsWordRepresentable :=
  not_isWordRepresentable_odd_wheelGraph (m := 2) (le_refl 2)

end

end Papers.arxiv_2210_14762
