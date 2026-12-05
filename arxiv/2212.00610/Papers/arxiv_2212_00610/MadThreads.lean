module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v1,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Papers.arxiv_2212_00610.Defs

import Mathlib.Tactic

/-!
# Threads in Graphs with Maximum Average Degree Less Than $12/5$

This module formalizes structural properties of $\ell$-threads (`IsLThread`) and proves the
discharging lemma showing that every nonempty finite graph $G$ with $\delta(G) \ge 2$ and
$\mathrm{mad}(G) < 12/5$ contains a $4$-thread, a $3$-thread with a $5^-$-endpoint, or a
$2$-thread with a $3^-$-endpoint and a $5^-$-endpoint (`lemma3_4_mad_threads`).

All results are proved under standard Lean axioms.
-/

public section

open scoped Finset

namespace Papers.arxiv_2212_00610

open SimpleGraph

/-! ### 1. Basic Structural Lemmas for $\ell$-Threads -/

private lemma walk_edges_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (w : G.Walk x y) (k : ℕ) (hk : k < w.length),
      w.edges[k]'(by simpa using hk) = s(w.getVert k, w.getVert (k + 1))
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ p, k + 1, hk => by
    simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
    exact walk_edges_getElem p k (by simpa using hk)

private lemma walk_adj_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (w : G.Walk x y) (k : ℕ), k < w.length →
      G.Adj (w.getVert k) (w.getVert (k + 1))
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons h _, 0, _ => by simpa using h
  | _, _, .cons _ p, k + 1, hk => by
    simp only [Walk.getVert_cons_succ]
    exact walk_adj_getVert p k (by simpa using hk)

private lemma walk_edge_ne_of_isTrail {V : Type*} {G : SimpleGraph V} {x y : V}
    {w : G.Walk x y} (ht : w.IsTrail) {k₁ k₂ : ℕ} (hk₁ : k₁ < w.length) (hk₂ : k₂ < w.length)
    (hne : k₁ ≠ k₂) :
    s(w.getVert k₁, w.getVert (k₁ + 1)) ≠ s(w.getVert k₂, w.getVert (k₂ + 1)) := by
  rw [← walk_edges_getElem w k₁ hk₁, ← walk_edges_getElem w k₂ hk₂]
  intro heq
  exact hne ((ht.edges_nodup.getElem_inj_iff).mp heq)

private lemma not_three_neighbors_of_deg_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u a b c : V} (hdeg : G.degree u = 2)
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have hle := Finset.card_le_card hsub
  rw [hcard, card_neighborFinset_eq_degree, hdeg] at hle
  omega

/-- Reversing an $\ell$-thread yields an $\ell$-thread with swapped endpoints. -/
theorem IsLThread.reverse {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : ℕ} {x y : V} {w : G.Walk x y} (hw : IsLThread G ℓ w) :
    IsLThread G ℓ w.reverse := by
  rw [isLThread_def] at hw ⊢
  rcases hw with ⟨htrail, hlen, hdeg⟩
  refine ⟨htrail.reverse, by simpa using hlen, fun i hi1 hi2 ↦ ?_⟩
  rw [Walk.getVert_reverse, hlen]
  exact hdeg (ℓ + 1 - i) (by omega) (by omega)

/-- In an $\ell$-thread `w`, any internal vertex `w.getVert i` (`1 ≤ i ≤ ℓ`) is distinct from
every other vertex `w.getVert j` (`j ≤ ℓ + 1`, `j ≠ i`), including both endpoints and all other
internal vertices. -/
theorem IsLThread.getVert_ne_of_internal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ : ℕ} {x y : V} {w : G.Walk x y} (hw : IsLThread G ℓ w)
    {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ ℓ) (hj : j ≤ ℓ + 1) (hne : i ≠ j) :
    w.getVert i ≠ w.getVert j := by
  rw [isLThread_def] at hw
  rcases hw with ⟨htrail, hlen, hdeg⟩
  intro heq
  have hdu : G.degree (w.getVert i) = 2 := hdeg i hi1 hi2
  have ha : G.Adj (w.getVert i) (w.getVert (i - 1)) := by
    have h := walk_adj_getVert w (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h
    exact h.symm
  have hb : G.Adj (w.getVert i) (w.getVert (i + 1)) := walk_adj_getVert w i (by omega)
  have hab : w.getVert (i - 1) ≠ w.getVert (i + 1) := by
    intro h
    have hed := walk_edge_ne_of_isTrail htrail (k₁ := i - 1) (k₂ := i) (by omega) (by omega)
      (by omega)
    rw [show i - 1 + 1 = i by omega, h] at hed
    exact hed Sym2.eq_swap
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hj1 : i + 1 < j := by
      by_contra hle
      have hjeq : j = i + 1 := by omega
      rw [hjeq] at heq
      exact G.ne_of_adj hb heq
    have hc : G.Adj (w.getVert i) (w.getVert (j - 1)) := by
      have h := walk_adj_getVert w (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega, ← heq] at h
      exact h.symm
    have hac : w.getVert (i - 1) ≠ w.getVert (j - 1) := by
      intro h
      have hed := walk_edge_ne_of_isTrail htrail (k₁ := i - 1) (k₂ := j - 1)
        (by omega) (by omega) (by omega)
      rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega, h, heq] at hed
      exact hed rfl
    have hbc : w.getVert (i + 1) ≠ w.getVert (j - 1) := by
      intro h
      have hed := walk_edge_ne_of_isTrail htrail (k₁ := i) (k₂ := j - 1)
        (by omega) (by omega) (by omega)
      rw [show j - 1 + 1 = j by omega, h, ← heq] at hed
      exact hed Sym2.eq_swap
    exact not_three_neighbors_of_deg_two hdu ha hb hc hab hac hbc
  · have hj1 : j < i - 1 := by
      by_contra hle
      have hjeq : j = i - 1 := by omega
      rw [hjeq] at heq
      exact G.ne_of_adj ha heq
    have hc : G.Adj (w.getVert i) (w.getVert (j + 1)) := by
      have h := walk_adj_getVert w j (by omega)
      rwa [← heq] at h
    have hac : w.getVert (i - 1) ≠ w.getVert (j + 1) := by
      intro h
      have hed := walk_edge_ne_of_isTrail htrail (k₁ := i - 1) (k₂ := j)
        (by omega) (by omega) (by omega)
      rw [show i - 1 + 1 = i by omega, h, heq] at hed
      exact hed Sym2.eq_swap
    have hbc : w.getVert (i + 1) ≠ w.getVert (j + 1) := by
      intro h
      have hed := walk_edge_ne_of_isTrail htrail (k₁ := i) (k₂ := j)
        (by omega) (by omega) (by omega)
      rw [h, heq] at hed
      exact hed rfl
    exact not_three_neighbors_of_deg_two hdu ha hb hc hab hac hbc

/-- Every internal vertex of an $\ell$-thread is distinct from both endpoints. -/
theorem IsLThread.internal_ne_endpoints {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ : ℕ} {x y : V} {w : G.Walk x y} (hw : IsLThread G ℓ w)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ ℓ) :
    w.getVert i ≠ x ∧ w.getVert i ≠ y := by
  have hlen : w.length = ℓ + 1 := (isLThread_def G ℓ w ▸ hw).2.1
  constructor
  · simpa using hw.getVert_ne_of_internal hi1 hi2 (j := 0) (by omega) (by omega)
  · have h := hw.getVert_ne_of_internal hi1 hi2 (j := ℓ + 1) (by omega) (by omega)
    rwa [← hlen, Walk.getVert_length] at h

/-- The $\ell$ internal vertices `w.getVert 1, ..., w.getVert ℓ` of an $\ell$-thread are pairwise
distinct. -/
theorem IsLThread.internal_nodup {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ : ℕ} {x y : V} {w : G.Walk x y} (hw : IsLThread G ℓ w) :
    ((List.range' 1 ℓ).map w.getVert).Nodup := by
  refine List.Nodup.map_on (fun i hi j hj hij ↦ ?_) List.nodup_range'
  rw [List.mem_range'] at hi hj
  by_contra hne
  exact hw.getVert_ne_of_internal (by omega) (by omega) (by omega) hne hij

/-! ### 2. Degree-$2$ Continuation and Dart-Based Discharging -/

private lemma exists_other_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hdeg : G.degree v = 2) (hadj : G.Adj u v) :
    ∃ w : V, G.Adj v w ∧ w ≠ u := by
  classical
  have hmem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hadj.symm
  have hcard : ((G.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree, hdeg]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase u).card)
  rw [Finset.mem_erase, mem_neighborFinset] at hw
  exact ⟨w, hw.2, hw.1⟩

private noncomputable def otherNeighbor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : V :=
  if h : G.degree v = 2 ∧ G.Adj u v then
    (exists_other_neighbor h.1 h.2).choose
  else u

private lemma otherNeighbor_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hdeg : G.degree v = 2) (hadj : G.Adj u v) :
    G.Adj v (otherNeighbor G u v) := by
  have h : G.degree v = 2 ∧ G.Adj u v := ⟨hdeg, hadj⟩
  simp only [otherNeighbor, h]
  exact (exists_other_neighbor h.1 h.2).choose_spec.1

private lemma otherNeighbor_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hdeg : G.degree v = 2) (hadj : G.Adj u v) :
    otherNeighbor G u v ≠ u := by
  have h : G.degree v = 2 ∧ G.Adj u v := ⟨hdeg, hadj⟩
  simp only [otherNeighbor, h]
  exact (exists_other_neighbor h.1 h.2).choose_spec.2

private lemma otherNeighbor_eq_of_adj_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w : V} (hdeg : G.degree v = 2) (hadj : G.Adj u v)
    (hw : G.Adj v w) (hne : w ≠ u) :
    w = otherNeighbor G u v := by
  by_contra hne'
  exact not_three_neighbors_of_deg_two hdeg hadj.symm (otherNeighbor_adj hdeg hadj) hw
    (otherNeighbor_ne hdeg hadj).symm hne.symm (Ne.symm hne')

private lemma otherNeighbor_invol {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hdeg : G.degree v = 2) (hadj : G.Adj u v) :
    otherNeighbor G (otherNeighbor G u v) v = u :=
  (otherNeighbor_eq_of_adj_ne hdeg (otherNeighbor_adj hdeg hadj).symm hadj.symm
    (otherNeighbor_ne hdeg hadj).symm).symm

private lemma mk_two_thread {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hb : G.degree b = 2) (hc : G.degree c = 2) (hca : c ≠ a) (hdb : d ≠ b) :
    ∃ w : G.Walk a d, IsLThread G 2 w := by
  refine ⟨.cons hab (.cons hbc (.cons hcd .nil)), ?_⟩
  rw [isLThread_def]
  refine ⟨?_, rfl, ?_⟩
  · rw [Walk.isTrail_def]
    simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
    have hba : b ≠ a := G.ne_of_adj hab.symm
    have hcb : c ≠ b := G.ne_of_adj hbc.symm
    have hdc : d ≠ c := G.ne_of_adj hcd.symm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Sym2.eq_iff]; tauto
    · simp only [Sym2.eq_iff]; tauto
    · simp only [Sym2.eq_iff]; tauto
  · intro i hi1 hi2
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> simpa using ‹_›

private lemma mk_three_thread {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b c d e : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hb : G.degree b = 2) (hc : G.degree c = 2) (hd : G.degree d = 2)
    (hca : c ≠ a) (hdb : d ≠ b) (hda : d ≠ a) (hec : e ≠ c) :
    ∃ w : G.Walk a e, IsLThread G 3 w := by
  refine ⟨.cons hab (.cons hbc (.cons hcd (.cons hde .nil))), ?_⟩
  rw [isLThread_def]
  refine ⟨?_, rfl, ?_⟩
  · rw [Walk.isTrail_def]
    simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
    have hcb : c ≠ b := G.ne_of_adj hbc.symm
    have hdc : d ≠ c := G.ne_of_adj hcd.symm
    have hed : e ≠ d := G.ne_of_adj hde.symm
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp only [Sym2.eq_iff] <;> tauto
  · intro i hi1 hi2
    have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simpa using ‹_›

private lemma mk_four_thread {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b c d e f : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f)
    (hb : G.degree b = 2) (hc : G.degree c = 2) (hd : G.degree d = 2) (he : G.degree e = 2)
    (hca : c ≠ a) (hdb : d ≠ b) (hda : d ≠ a) (hec : e ≠ c) (heb : e ≠ b) (hea : e ≠ a)
    (hfd : f ≠ d) :
    ∃ w : G.Walk a f, IsLThread G 4 w := by
  refine ⟨.cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef .nil)))), ?_⟩
  rw [isLThread_def]
  refine ⟨?_, rfl, ?_⟩
  · rw [Walk.isTrail_def]
    simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
    have hcb : c ≠ b := G.ne_of_adj hbc.symm
    have hdc : d ≠ c := G.ne_of_adj hcd.symm
    have hed : e ≠ d := G.ne_of_adj hde.symm
    have hfe : f ≠ e := G.ne_of_adj hef.symm
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp only [Sym2.eq_iff] <;> tauto
  · intro i hi1 hi2
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simpa using ‹_›

private def sendWeight (d : ℕ) : ℕ :=
  if d ≤ 3 then 1 else if d ≤ 5 then 2 else 3

private lemma sendWeight_mul_add_le {d : ℕ} (hd : 3 ≤ d) :
    d * sendWeight d + 12 ≤ 5 * d := by
  simp only [sendWeight]
  split_ifs <;> omega

private def threadDarts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V × V) :=
  Finset.univ.filter fun d ↦ G.Adj d.1 d.2 ∧ 3 ≤ G.degree d.1 ∧ G.degree d.2 = 2

private noncomputable def dartLen {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V × V) : ℕ :=
  let v₂ := otherNeighbor G d.1 d.2
  let v₃ := otherNeighbor G d.2 v₂
  if 3 ≤ G.degree v₂ then 1 else if 3 ≤ G.degree v₃ then 2 else 3

private noncomputable def dartVerts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V × V) : Finset V :=
  let v₂ := otherNeighbor G d.1 d.2
  let v₃ := otherNeighbor G d.2 v₂
  if 3 ≤ G.degree v₂ then {d.2}
  else if 3 ≤ G.degree v₃ then {d.2, v₂}
  else {d.2, v₂, v₃}

private noncomputable def dartOpp {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V × V) : V × V :=
  let v₂ := otherNeighbor G d.1 d.2
  let v₃ := otherNeighbor G d.2 v₂
  let v₄ := otherNeighbor G v₂ v₃
  if 3 ≤ G.degree v₂ then (v₂, d.2)
  else if 3 ≤ G.degree v₃ then (v₃, v₂)
  else (v₄, v₃)

private lemma dartLen_mk {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u w : V) :
    dartLen G (u, w) =
      if 3 ≤ G.degree (otherNeighbor G u w) then 1
      else if 3 ≤ G.degree (otherNeighbor G w (otherNeighbor G u w)) then 2 else 3 := rfl

private lemma dartVerts_mk {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u w : V) :
    dartVerts G (u, w) =
      if 3 ≤ G.degree (otherNeighbor G u w) then {w}
      else if 3 ≤ G.degree (otherNeighbor G w (otherNeighbor G u w)) then
        {w, otherNeighbor G u w}
      else {w, otherNeighbor G u w, otherNeighbor G w (otherNeighbor G u w)} := rfl

private lemma dartOpp_mk {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u w : V) :
    dartOpp G (u, w) =
      if 3 ≤ G.degree (otherNeighbor G u w) then (otherNeighbor G u w, w)
      else if 3 ≤ G.degree (otherNeighbor G w (otherNeighbor G u w)) then
        (otherNeighbor G w (otherNeighbor G u w), otherNeighbor G u w)
      else (otherNeighbor G (otherNeighbor G u w) (otherNeighbor G w (otherNeighbor G u w)),
        otherNeighbor G w (otherNeighbor G u w)) := rfl

private noncomputable def dartTransfer {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V × V) (v : V) : ℕ :=
  if v ∈ dartVerts G d then (6 / dartLen G d) * sendWeight (G.degree d.1) else 0

private lemma card_dartVerts_mul_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V × V) :
    (dartVerts G d).card * ((6 / dartLen G d) * sendWeight (G.degree d.1)) ≤
      6 * sendWeight (G.degree d.1) := by
  simp only [dartVerts, dartLen]
  split_ifs with h2 h3
  · simp
  · have hc : ({d.2, otherNeighbor G d.1 d.2} : Finset V).card ≤ 2 := Finset.card_le_two
    calc ({d.2, otherNeighbor G d.1 d.2} : Finset V).card * (6 / 2 * sendWeight (G.degree d.1))
        ≤ 2 * (3 * sendWeight (G.degree d.1)) := Nat.mul_le_mul_right _ hc
      _ = 6 * sendWeight (G.degree d.1) := by ring
  · have hc : ({d.2, otherNeighbor G d.1 d.2,
        otherNeighbor G d.2 (otherNeighbor G d.1 d.2)} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    calc ({d.2, otherNeighbor G d.1 d.2,
          otherNeighbor G d.2 (otherNeighbor G d.1 d.2)} : Finset V).card *
          (6 / 3 * sendWeight (G.degree d.1))
        ≤ 3 * (2 * sendWeight (G.degree d.1)) := Nat.mul_le_mul_right _ hc
      _ = 6 * sendWeight (G.degree d.1) := by ring

private lemma sum_dartTransfer_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V × V) :
    ∑ v : V, dartTransfer G d v ≤ 6 * sendWeight (G.degree d.1) := by
  have hsum : ∑ v : V, dartTransfer G d v =
      (dartVerts G d).card * ((6 / dartLen G d) * sendWeight (G.degree d.1)) := by
    simp [dartTransfer]
  rw [hsum]
  exact card_dartVerts_mul_le G d

private lemma dart_step4_deg_ge_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : ∀ v : V, 2 ≤ G.degree v)
    (hno4 : ∀ (x y : V) (w : G.Walk x y), ¬ IsLThread G 4 w)
    {d : V × V} (hd : d ∈ threadDarts G)
    (hv₂ : ¬ 3 ≤ G.degree (otherNeighbor G d.1 d.2))
    (hv₃ : ¬ 3 ≤ G.degree (otherNeighbor G d.2 (otherNeighbor G d.1 d.2))) :
    3 ≤ G.degree (otherNeighbor G (otherNeighbor G d.1 d.2)
      (otherNeighbor G d.2 (otherNeighbor G d.1 d.2))) := by
  rw [threadDarts, Finset.mem_filter] at hd
  rcases hd.2 with ⟨hadj1, hdu, hdv1⟩
  set v₂ := otherNeighbor G d.1 d.2
  set v₃ := otherNeighbor G d.2 v₂
  set v₄ := otherNeighbor G v₂ v₃
  have hdv₂ : G.degree v₂ = 2 := by have := hδ v₂; omega
  have hdv₃ : G.degree v₃ = 2 := by have := hδ v₃; omega
  by_contra hv₄
  have hdv₄ : G.degree v₄ = 2 := by have := hδ v₄; omega
  have hadj2 : G.Adj d.2 v₂ := otherNeighbor_adj hdv1 hadj1
  have hv₂u : v₂ ≠ d.1 := otherNeighbor_ne hdv1 hadj1
  have hadj3 : G.Adj v₂ v₃ := otherNeighbor_adj hdv₂ hadj2
  have hv₃v₁ : v₃ ≠ d.2 := otherNeighbor_ne hdv₂ hadj2
  have hv₃u : v₃ ≠ d.1 := fun h ↦ by rw [h] at hdv₃; omega
  have hadj4 : G.Adj v₃ v₄ := otherNeighbor_adj hdv₃ hadj3
  have hv₄v₂ : v₄ ≠ v₂ := otherNeighbor_ne hdv₃ hadj3
  have hv₄u : v₄ ≠ d.1 := fun h ↦ by rw [h] at hdv₄; omega
  have hv₄v₁ : v₄ ≠ d.2 := by
    intro h
    have hadj_v1_v3 : G.Adj d.2 v₃ := h ▸ hadj4.symm
    have hveq : v₃ = v₂ := otherNeighbor_eq_of_adj_ne hdv1 hadj1 hadj_v1_v3 hv₃u
    exact G.ne_of_adj hadj3 hveq.symm
  set v₅ := otherNeighbor G v₃ v₄
  have hadj5 : G.Adj v₄ v₅ := otherNeighbor_adj hdv₄ hadj4
  have hv₅v₃ : v₅ ≠ v₃ := otherNeighbor_ne hdv₄ hadj4
  obtain ⟨w, hw⟩ := mk_four_thread hadj1 hadj2 hadj3 hadj4 hadj5 hdv1 hdv₂ hdv₃ hdv₄
    hv₂u hv₃v₁ hv₃u hv₄v₂ hv₄v₁ hv₄u hv₅v₃
  exact hno4 d.1 v₅ w hw

private lemma dartOpp_props {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : ∀ v : V, 2 ≤ G.degree v)
    (hno4 : ∀ (x y : V) (w : G.Walk x y), ¬ IsLThread G 4 w)
    {d : V × V} (hd : d ∈ threadDarts G) :
    dartOpp G d ∈ threadDarts G ∧ dartOpp G d ≠ d ∧
      dartLen G (dartOpp G d) = dartLen G d ∧ dartVerts G (dartOpp G d) = dartVerts G d := by
  have hd' := hd
  rw [threadDarts, Finset.mem_filter] at hd'
  rcases hd'.2 with ⟨hadj1, hdu, hdv1⟩
  set v₂ := otherNeighbor G d.1 d.2
  set v₃ := otherNeighbor G d.2 v₂
  set v₄ := otherNeighbor G v₂ v₃
  have hadj2 : G.Adj d.2 v₂ := otherNeighbor_adj hdv1 hadj1
  have hv₂u : v₂ ≠ d.1 := otherNeighbor_ne hdv1 hadj1
  by_cases h2 : 3 ≤ G.degree v₂
  · have hopp : dartOpp G d = (v₂, d.2) := by
      rw [← Prod.eta d, dartOpp_mk]; simp [v₂, h2]
    have hlen_d : dartLen G d = 1 := by
      rw [← Prod.eta d, dartLen_mk]; simp [v₂, h2]
    have hverts_d : dartVerts G d = {d.2} := by
      rw [← Prod.eta d, dartVerts_mk]; simp [v₂, h2]
    have hinv1 : otherNeighbor G v₂ d.2 = d.1 := otherNeighbor_invol hdv1 hadj1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hopp, threadDarts, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hadj2.symm, h2, hdv1⟩
    · rw [hopp]
      intro h
      exact hv₂u (congrArg Prod.fst h)
    · rw [hopp, hlen_d, dartLen_mk, hinv1]
      simp [hdu]
    · rw [hopp, hverts_d, dartVerts_mk, hinv1]
      simp [hdu]
  · have hdv₂ : G.degree v₂ = 2 := by have := hδ v₂; omega
    have hadj3 : G.Adj v₂ v₃ := otherNeighbor_adj hdv₂ hadj2
    have hv₃v₁ : v₃ ≠ d.2 := otherNeighbor_ne hdv₂ hadj2
    by_cases h3 : 3 ≤ G.degree v₃
    · have hopp : dartOpp G d = (v₃, v₂) := by
        rw [← Prod.eta d, dartOpp_mk]; simp [v₂, v₃, h2, h3]
      have hlen_d : dartLen G d = 2 := by
        rw [← Prod.eta d, dartLen_mk]; simp [v₂, v₃, h2, h3]
      have hverts_d : dartVerts G d = {d.2, v₂} := by
        rw [← Prod.eta d, dartVerts_mk]; simp [v₂, v₃, h2, h3]
      have hinv2 : otherNeighbor G v₃ v₂ = d.2 := otherNeighbor_invol hdv₂ hadj2
      have hinv1 : otherNeighbor G v₂ d.2 = d.1 := otherNeighbor_invol hdv1 hadj1
      have hnot1 : ¬ 3 ≤ G.degree d.2 := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hopp, threadDarts, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hadj3.symm, h3, hdv₂⟩
      · rw [hopp]
        intro h
        exact G.ne_of_adj hadj2 (congrArg Prod.snd h).symm
      · rw [hopp, hlen_d, dartLen_mk, hinv2, hinv1]
        simp [hnot1, hdu]
      · rw [hopp, hverts_d, dartVerts_mk, hinv2, hinv1]
        simp [hnot1, hdu, Finset.pair_comm]
    · have hdv₃ : G.degree v₃ = 2 := by have := hδ v₃; omega
      have hadj4 : G.Adj v₃ v₄ := otherNeighbor_adj hdv₃ hadj3
      have h4 : 3 ≤ G.degree v₄ := dart_step4_deg_ge_three hδ hno4 hd h2 h3
      have hopp : dartOpp G d = (v₄, v₃) := by
        rw [← Prod.eta d, dartOpp_mk]; simp [v₂, v₃, v₄, h2, h3]
      have hlen_d : dartLen G d = 3 := by
        rw [← Prod.eta d, dartLen_mk]; simp [v₂, v₃, h2, h3]
      have hverts_d : dartVerts G d = {d.2, v₂, v₃} := by
        rw [← Prod.eta d, dartVerts_mk]; simp [v₂, v₃, h2, h3]
      have hinv3 : otherNeighbor G v₄ v₃ = v₂ := otherNeighbor_invol hdv₃ hadj3
      have hinv2 : otherNeighbor G v₃ v₂ = d.2 := otherNeighbor_invol hdv₂ hadj2
      have hnot1 : ¬ 3 ≤ G.degree d.2 := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hopp, threadDarts, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hadj4.symm, h4, hdv₃⟩
      · rw [hopp]
        intro h
        exact hv₃v₁ (congrArg Prod.snd h)
      · rw [hopp, hlen_d, dartLen_mk, hinv3, hinv2]
        simp [h2, hnot1]
      · rw [hopp, hverts_d, dartVerts_mk, hinv3, hinv2]
        simp only [h2, hnot1, ↓reduceIte]
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
          fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩

private lemma dart_send_pair_ge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : ∀ v : V, 2 ≤ G.degree v)
    (hno3 : ∀ (x y : V) (w : G.Walk x y), IsLThread G 3 w → 6 ≤ G.degree y)
    (hno2 : ∀ (x y : V) (w : G.Walk x y), IsLThread G 2 w → 4 ≤ G.degree x ∨ 6 ≤ G.degree y)
    {d : V × V} (hd : d ∈ threadDarts G) :
    2 * dartLen G d ≤ sendWeight (G.degree d.1) + sendWeight (G.degree (dartOpp G d).1) := by
  have hd' := hd
  rw [threadDarts, Finset.mem_filter] at hd'
  rcases hd'.2 with ⟨hadj1, hdu, hdv1⟩
  set v₂ := otherNeighbor G d.1 d.2
  set v₃ := otherNeighbor G d.2 v₂
  set v₄ := otherNeighbor G v₂ v₃
  have hadj2 : G.Adj d.2 v₂ := otherNeighbor_adj hdv1 hadj1
  have hv₂u : v₂ ≠ d.1 := otherNeighbor_ne hdv1 hadj1
  by_cases h2 : 3 ≤ G.degree v₂
  · have hlen_d : dartLen G d = 1 := by rw [← Prod.eta d, dartLen_mk]; simp [v₂, h2]
    have hopp : dartOpp G d = (v₂, d.2) := by rw [← Prod.eta d, dartOpp_mk]; simp [v₂, h2]
    rw [hlen_d, hopp]
    simp only [sendWeight]
    split_ifs <;> omega
  · have hdv₂ : G.degree v₂ = 2 := by have := hδ v₂; omega
    have hadj3 : G.Adj v₂ v₃ := otherNeighbor_adj hdv₂ hadj2
    have hv₃v₁ : v₃ ≠ d.2 := otherNeighbor_ne hdv₂ hadj2
    by_cases h3 : 3 ≤ G.degree v₃
    · have hlen_d : dartLen G d = 2 := by rw [← Prod.eta d, dartLen_mk]; simp [v₂, v₃, h2, h3]
      have hopp : dartOpp G d = (v₃, v₂) := by
        rw [← Prod.eta d, dartOpp_mk]; simp [v₂, v₃, h2, h3]
      obtain ⟨w, hw⟩ := mk_two_thread hadj1 hadj2 hadj3 hdv1 hdv₂ hv₂u hv₃v₁
      have hfwd := hno2 d.1 v₃ w hw
      have hrev := hno2 v₃ d.1 w.reverse hw.reverse
      rw [hlen_d, hopp]
      simp only [sendWeight]
      split_ifs <;> omega
    · have hdv₃ : G.degree v₃ = 2 := by have := hδ v₃; omega
      have hadj4 : G.Adj v₃ v₄ := otherNeighbor_adj hdv₃ hadj3
      have hv₄v₂ : v₄ ≠ v₂ := otherNeighbor_ne hdv₃ hadj3
      have hv₃u : v₃ ≠ d.1 := fun h ↦ by rw [h] at hdv₃; omega
      have hlen_d : dartLen G d = 3 := by rw [← Prod.eta d, dartLen_mk]; simp [v₂, v₃, h2, h3]
      have hopp : dartOpp G d = (v₄, v₃) := by
        rw [← Prod.eta d, dartOpp_mk]; simp [v₂, v₃, v₄, h2, h3]
      obtain ⟨w, hw⟩ := mk_three_thread hadj1 hadj2 hadj3 hadj4 hdv1 hdv₂ hdv₃
        hv₂u hv₃v₁ hv₃u hv₄v₂
      have hfwd := hno3 d.1 v₄ w hw
      have hrev := hno3 v₄ d.1 w.reverse hw.reverse
      rw [hlen_d, hopp]
      simp only [sendWeight]
      split_ifs <;> omega

private lemma exists_dart_of_deg_two {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : ∀ v : V, 2 ≤ G.degree v)
    (hno2 : ∀ (x y : V) (w : G.Walk x y), IsLThread G 2 w → 4 ≤ G.degree x ∨ 6 ≤ G.degree y)
    {v : V} (hv : G.degree v = 2) :
    ∃ d ∈ threadDarts G, v ∈ dartVerts G d := by
  have hpos : 0 < (G.neighborFinset v).card := by rw [card_neighborFinset_eq_degree, hv]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  rw [mem_neighborFinset] at ha
  by_cases ha3 : 3 ≤ G.degree a
  · refine ⟨(a, v), ?_, ?_⟩
    · rw [threadDarts, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ha.symm, ha3, hv⟩
    · rw [dartVerts_mk]
      split_ifs <;> simp
  · have hda : G.degree a = 2 := by have := hδ a; omega
    set a₂ := otherNeighbor G v a
    have hadj2 : G.Adj a a₂ := otherNeighbor_adj hda ha
    have ha₂v : a₂ ≠ v := otherNeighbor_ne hda ha
    have hinv1 : otherNeighbor G a₂ a = v := otherNeighbor_invol hda ha
    by_cases ha₂3 : 3 ≤ G.degree a₂
    · refine ⟨(a₂, a), ?_, ?_⟩
      · rw [threadDarts, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hadj2.symm, ha₂3, hda⟩
      · rw [dartVerts_mk, hinv1]
        have hnotv : ¬ 3 ≤ G.degree v := by omega
        simp only [hnotv, ↓reduceIte]
        split_ifs <;> simp
    · have hda₂ : G.degree a₂ = 2 := by have := hδ a₂; omega
      set a₃ := otherNeighbor G a a₂
      have hadj3 : G.Adj a₂ a₃ := otherNeighbor_adj hda₂ hadj2
      have ha₃a : a₃ ≠ a := otherNeighbor_ne hda₂ hadj2
      obtain ⟨w, hw⟩ := mk_two_thread ha hadj2 hadj3 hda hda₂ ha₂v ha₃a
      have ha₃6 : 6 ≤ G.degree a₃ := by
        rcases hno2 v a₃ w hw with h | h <;> omega
      have hinv2 : otherNeighbor G a₃ a₂ = a := otherNeighbor_invol hda₂ hadj2
      refine ⟨(a₃, a₂), ?_, ?_⟩
      · rw [threadDarts, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hadj3.symm, by dsimp; omega, hda₂⟩
      · rw [dartVerts_mk, hinv2, hinv1]
        have hnota : ¬ 3 ≤ G.degree a := by omega
        have hnotv : ¬ 3 ≤ G.degree v := by omega
        simp [hnota, hnotv]

private lemma twelve_le_sum_dartTransfer {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hδ : ∀ v : V, 2 ≤ G.degree v)
    (hno4 : ∀ (x y : V) (w : G.Walk x y), ¬ IsLThread G 4 w)
    (hno3 : ∀ (x y : V) (w : G.Walk x y), IsLThread G 3 w → 6 ≤ G.degree y)
    (hno2 : ∀ (x y : V) (w : G.Walk x y), IsLThread G 2 w → 4 ≤ G.degree x ∨ 6 ≤ G.degree y)
    {v : V} (hv : G.degree v = 2) :
    12 ≤ ∑ d ∈ threadDarts G, dartTransfer G d v := by
  obtain ⟨d, hd, hvd⟩ := exists_dart_of_deg_two hδ hno2 hv
  obtain ⟨hd', hne, hlen, hverts⟩ := dartOpp_props hδ hno4 hd
  have hpair := dart_send_pair_ge hδ hno3 hno2 hd
  have hsub : ({d, dartOpp G d} : Finset (V × V)) ⊆ threadDarts G := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hd
    · exact hd'
  have hle : dartTransfer G d v + dartTransfer G (dartOpp G d) v ≤
      ∑ x ∈ threadDarts G, dartTransfer G x v := by
    calc dartTransfer G d v + dartTransfer G (dartOpp G d) v
        = ∑ x ∈ ({d, dartOpp G d} : Finset (V × V)), dartTransfer G x v := by
          rw [Finset.sum_pair (Ne.symm hne)]
      _ ≤ ∑ x ∈ threadDarts G, dartTransfer G x v :=
          Finset.sum_le_sum_of_subset hsub
  have hvd' : v ∈ dartVerts G (dartOpp G d) := hverts ▸ hvd
  have htr : dartTransfer G d v + dartTransfer G (dartOpp G d) v =
      (6 / dartLen G d) * (sendWeight (G.degree d.1) + sendWeight (G.degree (dartOpp G d).1)) := by
    simp only [dartTransfer, hvd, hvd', ↓reduceIte, hlen]
    ring
  have hlen_cases : dartLen G d = 1 ∨ dartLen G d = 2 ∨ dartLen G d = 3 := by
    simp only [dartLen]
    split_ifs <;> simp
  have h12 : 12 ≤ dartTransfer G d v + dartTransfer G (dartOpp G d) v := by
    rw [htr]
    rcases hlen_cases with h | h | h <;> rw [h] at hpair ⊢ <;> omega
  exact h12.trans hle

/-! ### 3. Main Discharging Theorem (Lemma 3.4) -/

/-- Every nonempty finite graph `G` with minimum degree at least `2` and maximum average degree
strictly less than `12 / 5` contains a `4`-thread, a `3`-thread with a `5⁻`-endpoint, or a
`2`-thread with a `3⁻`-endpoint and a `5⁻`-endpoint. -/
theorem lemma3_4_mad_threads {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : ∀ v : V, 2 ≤ G.degree v)
    (hmad : G.maxAverageDegree < 12 / 5) :
    (∃ (x y : V) (w : G.Walk x y), IsLThread G 4 w) ∨
    (∃ (x y : V) (w : G.Walk x y), IsLThread G 3 w ∧ G.degree y ≤ 5) ∨
    (∃ (x y : V) (w : G.Walk x y), IsLThread G 2 w ∧ G.degree x ≤ 3 ∧ G.degree y ≤ 5) := by
  classical
  by_contra hno
  push Not at hno
  rcases hno with ⟨hno4, hno3', hno2'⟩
  have hno3 : ∀ (x y : V) (w : G.Walk x y), IsLThread G 3 w → 6 ≤ G.degree y :=
    fun x y w hw ↦ by have := hno3' x y w hw; omega
  have hno2 : ∀ (x y : V) (w : G.Walk x y), IsLThread G 2 w →
      4 ≤ G.degree x ∨ 6 ≤ G.degree y := fun x y w hw ↦ by
    by_cases hx : G.degree x ≤ 3
    · right; have := hno2' x y w hw hx; omega
    · left; omega
  let V₂ : Finset V := Finset.univ.filter fun v ↦ G.degree v = 2
  let V₃ : Finset V := Finset.univ.filter fun v ↦ 3 ≤ G.degree v
  have hdisj : Disjoint V₂ V₃ := by
    rw [Finset.disjoint_left]
    intro v hv2 hv3
    simp only [V₂, V₃, Finset.mem_filter, Finset.mem_univ, true_and] at hv2 hv3
    omega
  have hunion : V₂ ∪ V₃ = Finset.univ := by
    ext v
    simp only [V₂, V₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hδ v
    omega
  have hcard : V₂.card + V₃.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hlower : 12 * V₂.card ≤ ∑ d ∈ threadDarts G, 6 * sendWeight (G.degree d.1) := by
    calc 12 * V₂.card
        = ∑ _v ∈ V₂, (12 : ℕ) := by simp [mul_comm]
      _ ≤ ∑ v ∈ V₂, ∑ d ∈ threadDarts G, dartTransfer G d v :=
          Finset.sum_le_sum fun v hv ↦
            twelve_le_sum_dartTransfer hδ hno4 hno3 hno2 (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : V, ∑ d ∈ threadDarts G, dartTransfer G d v :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ V₂)
      _ = ∑ d ∈ threadDarts G, ∑ v : V, dartTransfer G d v := Finset.sum_comm
      _ ≤ ∑ d ∈ threadDarts G, 6 * sendWeight (G.degree d.1) :=
          Finset.sum_le_sum fun d _ ↦ sum_dartTransfer_le G d
  have hupper : ∑ d ∈ threadDarts G, 6 * sendWeight (G.degree d.1) + 72 * V₃.card ≤
      ∑ u ∈ V₃, 30 * G.degree u := by
    have hsplit : ∑ d ∈ threadDarts G, 6 * sendWeight (G.degree d.1) ≤
        ∑ u ∈ V₃, G.degree u * (6 * sendWeight (G.degree u)) := by
      have h1 : ∑ d ∈ threadDarts G, 6 * sendWeight (G.degree d.1) =
          ∑ u : V, ∑ w : V,
            if (u, w) ∈ threadDarts G then 6 * sendWeight (G.degree u) else 0 := by
        rw [← Finset.sum_product']
        simp [Finset.univ_product_univ]
      have hsplit_u : (∑ u : V, ∑ w : V,
            if (u, w) ∈ threadDarts G then 6 * sendWeight (G.degree u) else 0) =
          (∑ u ∈ V₂, ∑ w : V,
            if (u, w) ∈ threadDarts G then 6 * sendWeight (G.degree u) else 0) +
          (∑ u ∈ V₃, ∑ w : V,
            if (u, w) ∈ threadDarts G then 6 * sendWeight (G.degree u) else 0) := by
        rw [← Finset.sum_union hdisj, hunion]
      rw [h1, hsplit_u]
      have hV₂zero : ∑ u ∈ V₂, ∑ w : V,
          (if (u, w) ∈ threadDarts G then 6 * sendWeight (G.degree u) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun w _ ↦ ?_
        have hu2 : G.degree u = 2 := (Finset.mem_filter.mp hu).2
        have hnot : (u, w) ∉ threadDarts G := by
          simp only [threadDarts, Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          omega
        simp [hnot]
      rw [hV₂zero, zero_add]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      calc ∑ w : V, (if (u, w) ∈ threadDarts G then 6 * sendWeight (G.degree u) else 0)
          ≤ ∑ w : V, (if G.Adj u w then 6 * sendWeight (G.degree u) else 0) := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            split_ifs with h1 h2
            · exact le_rfl
            · rw [threadDarts, Finset.mem_filter] at h1
              exact (h2 h1.2.1).elim
            · exact Nat.zero_le _
            · exact le_rfl
        _ = G.degree u * (6 * sendWeight (G.degree u)) := by
            have hfilt : (Finset.univ.filter fun w : V ↦ G.Adj u w) = G.neighborFinset u := by
              ext w
              simp [mem_neighborFinset]
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul,
              card_neighborFinset_eq_degree]
    calc ∑ d ∈ threadDarts G, 6 * sendWeight (G.degree d.1) + 72 * V₃.card
        ≤ (∑ u ∈ V₃, G.degree u * (6 * sendWeight (G.degree u))) + ∑ _u ∈ V₃, (72 : ℕ) := by
          simpa [mul_comm] using Nat.add_le_add_right hsplit (72 * V₃.card)
      _ = ∑ u ∈ V₃, (G.degree u * (6 * sendWeight (G.degree u)) + 72) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ u ∈ V₃, 30 * G.degree u := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp hu).2
          have hsw := sendWeight_mul_add_le hu3
          linarith
  have hsumV₂ : ∑ v ∈ V₂, 30 * G.degree v = 60 * V₂.card := by
    calc ∑ v ∈ V₂, 30 * G.degree v
        = ∑ _v ∈ V₂, (60 : ℕ) := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [(Finset.mem_filter.mp hv).2]
      _ = 60 * V₂.card := by simp [mul_comm]
  have hsum_deg : 72 * Fintype.card V ≤ 30 * ∑ v : V, G.degree v := by
    have htotal : (∑ v ∈ V₂, 30 * G.degree v) + (∑ u ∈ V₃, 30 * G.degree u) =
        30 * ∑ v : V, G.degree v := by
      rw [← Finset.sum_union hdisj, hunion, ← Finset.mul_sum]
    omega
  have hdeg_nat : 12 * Fintype.card V ≤ 5 * ∑ v : V, G.degree v := by omega
  have hdeg_real : (12 : ℝ) * (Fintype.card V : ℝ) ≤ 5 * ∑ v : V, (G.degree v : ℝ) := by
    exact_mod_cast hdeg_nat
  have hmad_bound : ∑ v : V, (G.degree v : ℝ) ≤ G.maxAverageDegree * (Fintype.card V : ℝ) :=
    G.sum_degrees_le_maxAverageDegree_mul_card
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : G.maxAverageDegree * (Fintype.card V : ℝ) < (12 / 5 : ℝ) * (Fintype.card V : ℝ) :=
    mul_lt_mul_of_pos_right hmad hcard_pos
  linarith

end Papers.arxiv_2212_00610
