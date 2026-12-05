/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v1),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import PaperLib.Combinatorics.Graph.Tree

import Papers.arxiv_2210_01327.OutGraphProb
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Disjoint Cycle Packing and Bridgeless Components in $G_{k\text{-out}}(n)$

This module formalizes the disjoint-cycle packing bound and its deterministic application to
bridgeless subgraphs of $G_{k\text{-out}}(n)$ from Deepak Bal, Alan Frieze, and Paweł Prałat,
*Rainbow spanning trees in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v1`):

- `disjoint_cycles_bound_whp`: for fixed $k \ge 2$, w.h.p. in $G_{k\text{-out}}(n)$ every
  family of pairwise vertex-disjoint cycle-supporting subsets has size at most
  $3 n \log(2k) / \log n$.
- `ncard_nonTrivialComponents_le_of_bridgeless`: deterministic helper bounding the number
  of non-trivial connected components of any bridgeless subgraph $H \le G_{k\text{-out}}(n)$
  by the disjoint-cycle packing bound.

## Source correspondence

- `Rkout.tex` (Lemma , lines 420–435). The
  formalization sets $\omega = \lfloor \log n / (2\log(2k)) \rfloor$ and restricts cycles to
  lengths $\ge 2$ since $G_{k\text{-out}}(n)$ is loopless.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Graph

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

section CyclePacking

private lemma walk_isLink_getElem {α β : Type*} {G : Graph α β} {x y : α}
    (p : G.Walk x y) (i : ℕ) (hi : i < p.length) :
    G.IsLink (p.edges[i]'(p.length_edges ▸ hi))
      (p.support[i]'(p.length_support ▸ Nat.lt_succ_of_lt hi))
      (p.support[i + 1]'(p.length_support ▸ Nat.succ_lt_succ hi)) := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons x z y e h q ih =>
    cases i with
    | zero =>
      cases q <;> simpa [Walk.edges_cons, Walk.support_cons] using h
    | succ j =>
      simp only [Walk.edges_cons, Walk.support_cons, List.getElem_cons_succ]
      exact ih j (by simpa [Walk.length_cons] using hi)

private def cycleWitness {n k : ℕ} (S : OutChoice n k) {s : ℕ}
    (tuple : Fin s ↪ Fin n) (dir : Fin s → Bool) : Prop :=
  ∀ i : Fin s,
    let j : Fin s := ⟨(i.1 + 1) % s, Nat.mod_lt _ (Fin.pos i)⟩
    if dir i then tuple j ∈ (S (tuple i)).1 else tuple i ∈ (S (tuple j)).1

private lemma cycle_two_step_mem {n k : ℕ} {S : OutChoice n k} {v : Fin n}
    (p : (outGraph S).Walk v v) (hp : p.IsCycle) (hpos : 0 < p.length) (hp2 : p.length = 2)
    (tuple : Fin p.length ↪ Fin n)
    (hstep_rel : ∀ i : Fin p.length,
      let j : Fin p.length := ⟨(i.1 + 1) % p.length, Nat.mod_lt _ hpos⟩
      (outGraph S).IsLink (p.edges[j.1]'(by rw [p.length_edges]; exact j.2))
        (tuple i) (tuple j)) :
    tuple ⟨1, by omega⟩ ∈ (S (tuple ⟨0, hpos⟩)).1 ∧
      tuple ⟨0, hpos⟩ ∈ (S (tuple ⟨1, by omega⟩)).1 := by
  have h0 := hstep_rel ⟨0, hpos⟩
  have h1 := hstep_rel ⟨1, by omega⟩
  have hne_e : p.edges[0]'(by rw [p.length_edges]; exact hpos) ≠
      p.edges[1]'(by rw [p.length_edges]; omega) := by
    intro heq
    have hnodup : p.edges.Nodup := ((Walk.isCycle_def p).mp hp).2.1
    have := hnodup.getElem_inj_iff.mp heq
    omega
  have hj0 : (⟨(0 + 1) % p.length, Nat.mod_lt _ hpos⟩ : Fin p.length) = ⟨1, by omega⟩ := by
    ext; simp [hp2]
  have hj1 : (⟨(1 + 1) % p.length, Nat.mod_lt _ hpos⟩ : Fin p.length) = ⟨0, hpos⟩ := by
    ext; simp [hp2]
  have hj0v : (0 + 1) % p.length = 1 := by simp [hp2]
  have hj1v : (1 + 1) % p.length = 0 := by simp [hp2]
  have heq_e : ∀ {a b : ℕ} (ha : a < p.edges.length) (hb : b < p.edges.length),
      a = b → p.edges[a] = p.edges[b] := fun _ _ h ↦ by subst h; rfl
  have hl0 : (outGraph S).IsLink (p.edges[1]'(by rw [p.length_edges]; omega))
      (tuple ⟨0, hpos⟩) (tuple ⟨1, by omega⟩) := by
    have h := h0; dsimp only at h; rw [heq_e _ _ hj0v] at h; rwa [hj0] at h
  have hl1 : (outGraph S).IsLink (p.edges[0]'(by rw [p.length_edges]; exact hpos))
      (tuple ⟨0, hpos⟩) (tuple ⟨1, by omega⟩) := by
    have h := h1.symm; dsimp only at h
    have ht : tuple ⟨(1 + 1) % p.length, Nat.mod_lt _ hpos⟩ = tuple ⟨0, hpos⟩ :=
      congrArg tuple hj1
    have he_eq : p.edges[(1 + 1) % p.length]'(by rw [p.length_edges]; exact Nat.mod_lt _ hpos) =
        p.edges[0]'(by rw [p.length_edges]; exact hpos) := heq_e _ _ hj1v
    rw [ht] at h; rwa [he_eq] at h
  have hfst : ∀ e : Fin n × Fin k,
      (outGraph S).IsLink e (tuple ⟨0, hpos⟩) (tuple ⟨1, by omega⟩) →
      (e.1 = tuple ⟨0, hpos⟩ ∧ outNeighbor S (tuple ⟨0, hpos⟩) e.2 = tuple ⟨1, by omega⟩) ∨
      (e.1 = tuple ⟨1, by omega⟩ ∧ outNeighbor S (tuple ⟨1, by omega⟩) e.2 = tuple ⟨0, hpos⟩) :=
    fun e h ↦ by
      rcases (outGraph_isLink S e _ _).mp h with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact Or.inl ⟨ha.symm, ha ▸ hb.symm⟩
      · exact Or.inr ⟨hb.symm, hb ▸ ha.symm⟩
  rcases hfst _ hl0 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;>
    rcases hfst _ hl1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
  · exact absurd (Prod.ext (h0a.trans h1a.symm)
      (outNeighbor_injective S _ (h0b.trans h1b.symm))) hne_e.symm
  · exact ⟨(outNeighbor_mem_iff_exists S _ _).mpr ⟨_, h0b⟩,
      (outNeighbor_mem_iff_exists S _ _).mpr ⟨_, h1b⟩⟩
  · exact ⟨(outNeighbor_mem_iff_exists S _ _).mpr ⟨_, h1b⟩,
      (outNeighbor_mem_iff_exists S _ _).mpr ⟨_, h0b⟩⟩
  · exact absurd (Prod.ext (h0a.trans h1a.symm)
      (outNeighbor_injective S _ (h0b.trans h1b.symm))) hne_e.symm

private lemma cycle_has_witness {n k : ℕ} {S : OutChoice n k} {v : Fin n}
    (p : (outGraph S).Walk v v) (hp : p.IsCycle) :
    2 ≤ p.length ∧ p.support.toFinset.card = p.length ∧
      ∃ (tuple : Fin p.length ↪ Fin n) (dir : Fin p.length → Bool),
        (p.length = 2 → dir = fun _ ↦ true) ∧
        (Finset.univ.image tuple = p.support.toFinset) ∧
        cycleWitness S tuple dir := by
  classical
  have hpos : 0 < p.length := by
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons _ _ _ => simp [Walk.length_cons]
  let L : List (Fin n) := p.support.tail
  have hsup_eq : p.support = v :: L := by
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons _ _ _ => simp [L, Walk.support_cons]
  have hL_len : L.length = p.length := by
    have := p.length_support; rw [hsup_eq, List.length_cons] at this; omega
  have hL_nodup : L.Nodup := hp.support_tail_nodup
  have hv_mem_L : v ∈ L := by
    have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (hL_len ▸ hpos)
    have hlast : p.support.getLast (by simp [hsup_eq]) = v := p.getLast_support
    have hlast_L : L.getLast hL_ne = p.support.getLast (by simp [hsup_eq]) := by
      simp [hsup_eq, List.getLast_cons hL_ne]
    rw [← hlast, ← hlast_L]
    exact List.getLast_mem hL_ne
  have hfin_eq : L.toFinset = p.support.toFinset := by
    rw [hsup_eq, List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hv_mem_L)]
  have hcard_eq : p.support.toFinset.card = p.length := by
    rw [← hfin_eq, List.toFinset_card_of_nodup hL_nodup, hL_len]
  have hL_lt : ∀ i : Fin p.length, i.1 < L.length := fun i ↦ by rw [hL_len]; exact i.2
  let tuple : Fin p.length ↪ Fin n :=
    ⟨fun i ↦ L[i.1]'(hL_lt i), fun i j hij ↦ Fin.ext (hL_nodup.getElem_inj_iff.mp hij)⟩
  have himg : Finset.univ.image tuple = p.support.toFinset := by
    rw [← hfin_eq]; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, hL_lt i, hi⟩,
      fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, by rw [← hL_len]; exact hi⟩, hix⟩⟩
  have hstep_rel : ∀ i : Fin p.length,
      let j : Fin p.length := ⟨(i.1 + 1) % p.length, Nat.mod_lt _ hpos⟩
      (outGraph S).IsLink (p.edges[j.1]'(by rw [p.length_edges]; exact j.2))
        (tuple i) (tuple j) := fun i ↦ by
    intro j
    have hj_lt : j.1 < p.length := j.2
    have hlk := walk_isLink_getElem p j.1 hj_lt
    have hsup_get : ∀ m (hm : m < p.length),
        p.support[m + 1]'(p.length_support ▸ Nat.succ_lt_succ hm) = L[m]'(hL_len.symm ▸ hm) := by
      intro m hm; simp [hsup_eq]
    have heq_get : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a = b → L[a] = L[b] :=
      fun _ _ h ↦ by subst h; rfl
    have hs1 : p.support[j.1]'(p.length_support ▸ Nat.lt_succ_of_lt hj_lt) = tuple i := by
      by_cases hi1 : i.1 + 1 < p.length
      · have hj_eq : j.1 = i.1 + 1 := Nat.mod_eq_of_lt hi1
        have h1 : p.support[j.1]'(p.length_support ▸ Nat.lt_succ_of_lt hj_lt) =
            p.support[i.1 + 1]'(p.length_support ▸ Nat.succ_lt_succ i.2) := by congr 1
        rw [h1, hsup_get i.1 i.2]; rfl
      · have hi_last : i.1 + 1 = p.length := by omega
        have hj0 : j.1 = 0 := by simp [j, hi_last]
        have h1 : p.support[j.1]'(p.length_support ▸ Nat.lt_succ_of_lt hj_lt) = v := by
          simp [hj0, hsup_eq]
        have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (hL_len ▸ hpos)
        have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
        have hlast_L : L[L.length - 1]'(Nat.sub_lt hL_pos Nat.one_pos) = v := by
          rw [← List.getLast_eq_getElem hL_ne]
          simpa [hsup_eq, List.getLast_cons hL_ne] using p.getLast_support
        have hL_i : tuple i = L[L.length - 1]'(Nat.sub_lt hL_pos Nat.one_pos) := by
          dsimp [tuple]; exact heq_get _ _ (by omega)
        rw [h1, hL_i, hlast_L]
    have hs2 : p.support[j.1 + 1]'(p.length_support ▸ Nat.succ_lt_succ hj_lt) = tuple j := by
      dsimp [tuple]; exact hsup_get j.1 hj_lt
    rw [hs1, hs2] at hlk
    exact hlk
  have hlen2 : 2 ≤ p.length := by
    by_contra hlt
    have hl1 : p.length = 1 := by omega
    have hlk := hstep_rel ⟨0, hpos⟩
    have hj0 : (⟨(0 + 1) % p.length, Nat.mod_lt _ hpos⟩ : Fin p.length) = ⟨0, hpos⟩ := by
      ext; simp [hl1]
    rw [hj0] at hlk
    exact (instLooplessOutGraph S).not_isLoopAt _ (tuple ⟨0, hpos⟩) (isLink_self_iff.mpr hlk)
  let dir : Fin p.length → Bool :=
    if hp2 : p.length = 2 then fun _ ↦ true else
      fun i ↦
        let j : Fin p.length := ⟨(i.1 + 1) % p.length, Nat.mod_lt _ hpos⟩
        decide ((tuple j) ∈ (S (tuple i)).1)
  refine ⟨hlen2, hcard_eq, tuple, dir, fun hp2 ↦ by simp [dir, hp2], himg, fun i ↦ ?_⟩
  dsimp only [dir]
  by_cases hp2 : p.length = 2
  · simp only [hp2, ↓reduceDIte, ↓reduceIte]
    have hmem := cycle_two_step_mem p hp hpos hp2 tuple hstep_rel
    have hj0 : (⟨(0 + 1) % p.length, Nat.mod_lt _ hpos⟩ : Fin p.length) = ⟨1, by omega⟩ := by
      ext; simp [hp2]
    have hj1 : (⟨(1 + 1) % p.length, Nat.mod_lt _ hpos⟩ : Fin p.length) = ⟨0, hpos⟩ := by
      ext; simp [hp2]
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi0 | hi1
    · have hi_eq : i = ⟨0, hpos⟩ := Fin.ext hi0; rw [hi_eq]; simpa [hj0] using hmem.1
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi_eq]; simpa [hj1] using hmem.2
  · simp only [hp2, ↓reduceDIte]
    rcases (outGraph_isLink S _ _ _).mp (hstep_rel i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hmem : tuple ⟨(i.1 + 1) % p.length, Nat.mod_lt _ hpos⟩ ∈ (S (tuple i)).1 :=
        (outNeighbor_mem_iff_exists S _ _).mpr ⟨_, h1 ▸ h2.symm⟩
      simp [hmem]
    · have hmem : tuple i ∈ (S (tuple ⟨(i.1 + 1) % p.length, Nat.mod_lt _ hpos⟩)).1 :=
        (outNeighbor_mem_iff_exists S _ _).mpr ⟨_, h1 ▸ h2.symm⟩
      split_ifs with hdec
      · exact of_decide_eq_true hdec
      · exact hmem

private lemma kOutProb_cycleWitness_le {n k s : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n - 1) (hs : 2 ≤ s)
    (tuple : Fin s → Fin n) (hinj : Function.Injective tuple)
    (dir : Fin s → Bool) (hs2 : s = 2 → dir = fun _ ↦ true) :
    (kOutProb n k).real {S : OutChoice n k | cycleWitness S ⟨tuple, hinj⟩ dir} ≤
      ((k : ℝ) / ((n : ℝ) - 1)) ^ s := by
  classical
  let tEmb : Fin s ↪ Fin n := ⟨tuple, hinj⟩
  let next (i : Fin s) : Fin s := ⟨(i.1 + 1) % s, Nat.mod_lt _ (by omega)⟩
  let prev (i : Fin s) : Fin s := ⟨(i.1 + (s - 1)) % s, Nat.mod_lt _ (by omega)⟩
  have hnext_inj : Function.Injective next := fun a b h ↦ by
    have hv := congrArg Fin.val h; dsimp [next] at hv; apply Fin.ext
    have ha : a.1 + 1 < s ∨ a.1 + 1 = s := by omega
    have hb : b.1 + 1 < s ∨ b.1 + 1 = s := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [Nat.mod_eq_of_lt, ha, hb] at hv <;> omega
  have hprev_next : ∀ i : Fin s, prev (next i) = i := fun i ↦ by
    ext; dsimp [prev, next]
    rw [Nat.mod_add_mod, show i.1 + 1 + (s - 1) = i.1 + s by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  let edgeOf (i : Fin s) : Fin n × Fin n :=
    if dir i then (tEmb i, tEmb (next i)) else (tEmb (next i), tEmb i)
  have hedge_inj : Function.Injective edgeOf := fun a b h ↦ by
    by_cases hs_eq : s = 2
    · have hdir : dir = fun _ ↦ true := hs2 hs_eq
      simp only [edgeOf, hdir, ↓reduceIte] at h
      exact tEmb.injective (Prod.ext_iff.mp h).1
    · have hs3 : 3 ≤ s := by omega
      have hne_next : ∀ x : Fin s, next (next x) ≠ x := fun x hx ↦ by
        have hv := congrArg Fin.val hx; dsimp [next] at hv; rw [Nat.mod_add_mod] at hv
        have hx2 : x.1 + 2 < s ∨ x.1 + 2 = s ∨ x.1 + 2 = s + 1 := by omega
        rcases hx2 with h1 | h1 | h1
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [h1, Nat.mod_self] at hv; omega
        · rw [h1, show s + 1 = 1 + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
          omega
      dsimp [edgeOf] at h
      split_ifs at h with ha hb
      · exact tEmb.injective (Prod.ext_iff.mp h).1
      · have h1 := tEmb.injective (Prod.ext_iff.mp h).1
        have h2 := tEmb.injective (Prod.ext_iff.mp h).2
        exfalso; exact hne_next a (by rw [h2, ← h1])
      · have h1 := tEmb.injective (Prod.ext_iff.mp h).1
        have h2 := tEmb.injective (Prod.ext_iff.mp h).2
        exfalso; exact hne_next a (by rw [h1, ← h2])
      · exact hnext_inj (tEmb.injective (Prod.ext_iff.mp h).1)
  let D : Finset (Fin n × Fin n) := Finset.univ.image edgeOf
  have hD_card : D.card = s := by
    rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fin]
  have heq : {S : OutChoice n k | cycleWitness S tEmb dir} =
      {S : OutChoice n k | ∀ p ∈ D, p.2 ∈ (S p.1).1} := by
    ext S; simp only [cycleWitness, D, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    refine forall_congr' fun i ↦ ?_
    by_cases hdi : dir i = true
    · have hed : edgeOf i = (tEmb i, tEmb (next i)) := by
        dsimp [edgeOf]; exact ite_eq_left_iff.mpr fun hn ↦ absurd hdi hn
      rw [hed]; simp [hdi]; rfl
    · have hed : edgeOf i = (tEmb (next i), tEmb i) := by
        dsimp [edgeOf]; exact ite_eq_right_iff.mpr fun hy ↦ absurd hy hdi
      rw [hed]; simp [hdi]; rfl
  rw [heq, ← hD_card]
  refine kOutProb_directed_edges_le hk D (fun p hp ↦ ?_) (fun v ↦ ?_)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have hni : i ≠ next i := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [next] at hv
      have hi1 : i.1 + 1 < s := by
        by_contra hge; have : i.1 + 1 = s := by omega
        rw [this, Nat.mod_self] at hv; omega
      rw [Nat.mod_eq_of_lt hi1] at hv; omega
    dsimp [edgeOf]; split_ifs
    · exact fun h ↦ hni (tEmb.injective h)
    · exact fun h ↦ hni.symm (tEmb.injective h)
  · have hle2 : (D.filter fun p ↦ p.1 = v).card ≤ 2 := by
      have hsub : D.filter (fun p ↦ p.1 = v) ⊆
          (Finset.univ.filter fun i : Fin s ↦ (edgeOf i).1 = v).image edgeOf := by
        intro p hp; rw [Finset.mem_filter] at hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp.1
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      by_cases hv : ∃ w : Fin s, tEmb w = v
      · obtain ⟨w, rfl⟩ := hv
        have hsub_i : (Finset.univ.filter fun i : Fin s ↦ (edgeOf i).1 = tEmb w) ⊆
            {w, prev w} := fun i hi ↦ by
          rw [Finset.mem_filter] at hi
          have h1 := hi.2
          dsimp [edgeOf] at h1
          split_ifs at h1
          · exact Finset.mem_insert.mpr (Or.inl (tEmb.injective h1))
          · exact Finset.mem_insert.mpr (Or.inr (by
              rw [Finset.mem_singleton, ← hprev_next i, tEmb.injective h1]))
        exact (Finset.card_le_card hsub_i).trans (Finset.card_le_two)
      · have hem : (Finset.univ.filter fun i : Fin s ↦ (edgeOf i).1 = v) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro i _
          dsimp [edgeOf]; split_ifs <;> exact fun h ↦ hv ⟨_, h⟩
        rw [hem, Finset.card_empty]; exact Nat.zero_le 2
    exact hle2.trans hk2

private lemma log_sq_div_sqrt_tendsto_zero :
    Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog_sq_atTop : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2)
      Filter.atTop Filter.atTop := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    rw [Filter.tendsto_atTop_atTop] at hlog ⊢
    intro b
    obtain ⟨N, hN⟩ := hlog (max b 1)
    exact ⟨N, fun n hn ↦ by
      have h1 := hN n hn
      dsimp only [Function.comp_apply] at h1
      have hb : b ≤ max b 1 := le_max_left b 1
      have h1_le : 1 ≤ max b 1 := le_max_right b 1
      nlinarith⟩
  have hlog_sq_tend : Filter.Tendsto (fun n : ℕ ↦ (2304 : ℝ) / (Real.log (n : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlog_sq_atTop
  have hsqrt_tend : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt ((2304 : ℝ) / (Real.log (n : ℝ)) ^ 2)) Filter.atTop (nhds 0) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hlog_sq_tend).trans (by simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    let y : ℝ := Real.log (n : ℝ) / 2
    have hy0 : 0 ≤ y := by positivity
    have hy_exp : y ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp y :=
      Real.pow_div_factorial_le_exp (x := y) hy0 3
    have hpow6 : (Real.log (n : ℝ)) ^ 6 ≤ 2304 * (n : ℝ) := by
      have hsq : (y ^ 3 / 6) ^ 2 ≤ (Real.exp y) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        simpa [Nat.factorial] using hy_exp
      have hexp2 : (Real.exp y) ^ 2 = (n : ℝ) := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, show 2 * y = Real.log (n : ℝ) by dsimp [y]; ring,
          Real.exp_log hn0]
      rw [hexp2] at hsq
      have heq : (y ^ 3 / 6) ^ 2 = (Real.log (n : ℝ)) ^ 6 / 2304 := by dsimp [y]; ring
      rw [heq, div_le_iff₀ (by norm_num)] at hsq
      linarith
    have hdiv4 : (Real.log (n : ℝ)) ^ 4 / (n : ℝ) ≤ 2304 / (Real.log (n : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ hn0 (sq_pos_of_pos hlog_pos)]
      calc (Real.log (n : ℝ)) ^ 4 * (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 6 := by ring
        _ ≤ 2304 * (n : ℝ) := hpow6
    have hsqrt_eq : (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) =
        Real.sqrt ((Real.log (n : ℝ)) ^ 4 / (n : ℝ)) := by
      rw [Real.sqrt_div (by positivity), show (Real.log (n : ℝ)) ^ 4 =
        ((Real.log (n : ℝ)) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq]
    exact Real.sqrt_le_sqrt hdiv4

/-- For fixed $k \ge 2$, w.h.p. in $G_{k\text{-out}}(n)$ every family $F$ of pairwise disjoint
subsets each supporting a cycle has size at most $3 n \log(2k) / \log n$. -/
private def cycleWitP {n k : ℕ} (S : OutChoice n k) (s : ℕ)
    (td : (Fin s → Fin n) × (Fin s → Bool)) : Prop :=
  Function.Injective td.1 ∧ (s = 2 → td.2 = fun _ ↦ true) ∧
    ∀ i : Fin s,
      let j : Fin s := ⟨(i.1 + 1) % s, Nat.mod_lt _ (Fin.pos i)⟩
      if td.2 i then td.1 j ∈ (S (td.1 i)).1 else td.1 i ∈ (S (td.1 j)).1

private noncomputable def cycleShortSets {n k : ℕ} (S : OutChoice n k) (ωN : ℕ) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun C ↦ ∃ (s : ℕ) (_ : 2 ≤ s ∧ s ≤ ωN)
    (td : (Fin s → Fin n) × (Fin s → Bool)), cycleWitP S s td ∧ Finset.univ.image td.1 = C

private lemma disjoint_cycles_compl_sub {n k : ℕ} (hn_pos : 0 < (n : ℝ)) (hk2_pos : 1 < 2 * (k : ℝ))
    (hlogn_pos : 0 < Real.log (n : ℝ)) :
    let ωN := Nat.floor (Real.log (n : ℝ) / (2 * Real.log (2 * (k : ℝ))))
    let B := (n : ℝ) * Real.log (2 * (k : ℝ)) / Real.log (n : ℝ)
    ({S : OutChoice n k | ∀ F : Finset (Finset (Fin n)),
        (F : Set (Finset (Fin n))).PairwiseDisjoint id →
        (∀ C ∈ F, ∃ (v : Fin n) (p : (outGraph S).Walk v v),
          p.IsCycle ∧ p.support.toFinset ⊆ C) →
        (F.card : ℝ) ≤ 3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / Real.log (n : ℝ)})ᶜ ⊆
      {S : OutChoice n k | B < (cycleShortSets S ωN).card} := by
  classical
  intro ωN B S hnot
  have hlog2k_pos : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos hk2_pos
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hnot ⊢
  obtain ⟨F, hdisj, hcyc, hFgt⟩ := hnot
  let F_long := F.filter fun C ↦ ωN + 1 ≤ C.card
  let F_short := F.filter fun C ↦ C.card ≤ ωN
  have hF_split : F.card = F_long.card + F_short.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := F) (p := fun C ↦ ωN + 1 ≤ C.card)]
    congr 2; ext C; simp [F_short]
  have hlong_le : (F_long.card : ℝ) ≤ 2 * B := by
    have hsum_le : F_long.card * (ωN + 1) ≤ n := by
      have h1 : F_long.card * (ωN + 1) ≤ ∑ C ∈ F_long, C.card := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun C hC ↦ (Finset.mem_filter.mp hC).2
      have h2 : ∑ C ∈ F_long, C.card = (F_long.biUnion id).card := by
        symm; refine Finset.card_biUnion fun C₁ h1 C₂ h2 hne ↦ ?_
        exact hdisj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
      have h3 : (F_long.biUnion id).card ≤ n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      omega
    have hlt_ω : Real.log (n : ℝ) / (2 * Real.log (2 * (k : ℝ))) < (ωN : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    calc (F_long.card : ℝ) ≤ (n : ℝ) / ((ωN : ℝ) + 1) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast hsum_le
      _ ≤ (n : ℝ) / (Real.log (n : ℝ) / (2 * Real.log (2 * (k : ℝ)))) :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) hlt_ω.le
      _ = 2 * B := by rw [div_div_eq_mul_div]; dsimp [B]; ring
  have hshort_le : F_short.card ≤ (cycleShortSets S ωN).card := by
    have hC_sub : ∀ C ∈ F_short, ∃ C' ∈ cycleShortSets S ωN, C' ⊆ C := fun C hC ↦ by
      obtain ⟨v, p, hp, hpC⟩ := hcyc C (Finset.mem_filter.mp hC).1
      obtain ⟨hp2, hp_card, tuple, dir, hdir2, himg, hwit⟩ := cycle_has_witness p hp
      have hlen_le : p.length ≤ ωN := by
        have := (Finset.card_le_card hpC).trans (Finset.mem_filter.mp hC).2; omega
      refine ⟨p.support.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        p.length, ⟨hp2, hlen_le⟩, (tuple, dir), ⟨tuple.injective, hdir2, hwit⟩, himg⟩, hpC⟩
    let g (C : Finset (Fin n)) : Finset (Fin n) :=
      if h : ∃ C' ∈ cycleShortSets S ωN, C' ⊆ C then Classical.choose h else ∅
    refine Finset.card_le_card_of_injOn g
      (fun C hC ↦ Finset.mem_coe.mpr (by
        dsimp [g]; split_ifs with hc
        · exact (Classical.choose_spec hc).1
        · exact absurd (hC_sub C hC) hc))
      (fun C₁ h1 C₂ h2 heq ↦ ?_)
    by_contra hne
    have hdisj12 : Disjoint C₁ C₂ :=
      hdisj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
    have hg1 : g C₁ ∈ cycleShortSets S ωN ∧ g C₁ ⊆ C₁ := by
      dsimp [g]; split_ifs with hc
      · exact Classical.choose_spec hc
      · exact absurd (hC_sub C₁ h1) hc
    have hg2 : g C₂ ∈ cycleShortSets S ωN ∧ g C₂ ⊆ C₂ := by
      dsimp [g]; split_ifs with hc
      · exact Classical.choose_spec hc
      · exact absurd (hC_sub C₂ h2) hc
    obtain ⟨s, hs, td, _, himg⟩ := (Finset.mem_filter.mp hg1.1).2
    have hne_g : (g C₁).Nonempty := by
      rw [← himg]; exact Finset.image_nonempty.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨x, hx⟩ := hne_g
    exact Finset.disjoint_left.mp hdisj12 (hg1.2 hx) (hg2.2 (heq ▸ hx))
  have hlt_B : B < (F_short.card : ℝ) := by
    have hF_r : (F.card : ℝ) = (F_long.card : ℝ) + (F_short.card : ℝ) := by exact_mod_cast hF_split
    have h3B : 3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / Real.log (n : ℝ) = 3 * B := by
      dsimp [B]; ring
    linarith
  exact hlt_B.trans_le (Nat.cast_le.mpr hshort_le)

private lemma cycleWitP_s_sum_le {n k s ωN : ℕ} (hk : 2 ≤ k) (hn900 : 900 ≤ n) (hnk : k ≤ n - 1)
    (hs2 : 2 ≤ s) (hsω : s ≤ ωN) (hω_lt_n : ωN ≤ n - 1)
    (hω_real_le : (ωN : ℝ) ≤ Real.log (n : ℝ) / (2 * Real.log (2 * (k : ℝ)))) :
    (∑ td : (Fin s → Fin n) × (Fin s → Bool), (kOutProb n k).real {S | cycleWitP S s td}) ≤
      Real.exp 1 * Real.sqrt (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (900 : ℝ) ≤ n := by exact_mod_cast hn900
    linarith
  have hk2_pos : (1 : ℝ) < 2 * (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlog2k_pos : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos hk2_pos
  have htd_le : ∀ td : (Fin s → Fin n) × (Fin s → Bool),
      (kOutProb n k).real {S | cycleWitP S s td} ≤ ((k : ℝ) / ((n : ℝ) - 1)) ^ s := fun td ↦ by
    by_cases hvalid : Function.Injective td.1 ∧ (s = 2 → td.2 = fun _ ↦ true)
    · have heq_set : {S : OutChoice n k | cycleWitP S s td} =
          {S | cycleWitness S ⟨td.1, hvalid.1⟩ td.2} := by
        ext S; simp only [cycleWitP, cycleWitness, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hvalid.1, hvalid.2, h⟩⟩
      rw [heq_set]
      exact kOutProb_cycleWitness_le hk hnk hs2 td.1 hvalid.1 td.2 hvalid.2
    · have hem : {S : OutChoice n k | cycleWitP S s td} = ∅ := by
        ext S; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, cycleWitP]
        rintro ⟨h1, h2, _⟩; exact hvalid ⟨h1, h2⟩
      rw [hem, measureReal_empty]; positivity
  have hsum_td : ∑ td : (Fin s → Fin n) × (Fin s → Bool),
        (kOutProb n k).real {S | cycleWitP S s td} ≤
      ((n : ℝ) ^ s * (2 : ℝ) ^ s) * ((k : ℝ) / ((n : ℝ) - 1)) ^ s := by
    calc _ ≤ ∑ _td : (Fin s → Fin n) × (Fin s → Bool), ((k : ℝ) / ((n : ℝ) - 1)) ^ s :=
          Finset.sum_le_sum fun td _ ↦ htd_le td
      _ = ((n : ℝ) ^ s * (2 : ℝ) ^ s) * ((k : ℝ) / ((n : ℝ) - 1)) ^ s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool,
            nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hrat_pow : ((n : ℝ) / ((n : ℝ) - 1)) ^ s ≤ Real.exp 1 := by
    have h1 : (n : ℝ) / ((n : ℝ) - 1) = 1 + 1 / ((n : ℝ) - 1) := by
      field_simp [hn1_pos.ne']; ring
    have hle_exp : 1 + 1 / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
    calc ((n : ℝ) / ((n : ℝ) - 1)) ^ s ≤ (Real.exp (1 / ((n : ℝ) - 1))) ^ s := by
          rw [h1]; exact pow_le_pow_left₀ (by positivity) hle_exp s
      _ = Real.exp ((s : ℝ) / ((n : ℝ) - 1)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [div_le_one hn1_pos]
          have hs_le : s ≤ n - 1 := hsω.trans hω_lt_n
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [← hcast]; exact_mod_cast hs_le
  have h2k_pow : (2 * (k : ℝ)) ^ s ≤ Real.sqrt (n : ℝ) := by
    have h2k_le : (2 * (k : ℝ)) ^ s ≤ (2 * (k : ℝ)) ^ ωN :=
      pow_le_pow_right₀ (by linarith) hsω
    have hlog_le : Real.log ((2 * (k : ℝ)) ^ ωN) ≤ Real.log (Real.sqrt (n : ℝ)) := by
      rw [Real.log_pow, Real.log_sqrt hn_pos.le]
      calc (ωN : ℝ) * Real.log (2 * (k : ℝ))
          ≤ (Real.log (n : ℝ) / (2 * Real.log (2 * (k : ℝ)))) * Real.log (2 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hω_real_le hlog2k_pos.le
        _ = Real.log (n : ℝ) / 2 := by field_simp [hlog2k_pos.ne']
    exact h2k_le.trans ((Real.log_le_log_iff (by positivity)
      (Real.sqrt_pos.mpr hn_pos)).mp hlog_le)
  calc ∑ td : (Fin s → Fin n) × (Fin s → Bool), (kOutProb n k).real {S | cycleWitP S s td}
      ≤ ((n : ℝ) ^ s * (2 : ℝ) ^ s) * ((k : ℝ) / ((n : ℝ) - 1)) ^ s := hsum_td
    _ = ((n : ℝ) / ((n : ℝ) - 1)) ^ s * (2 * (k : ℝ)) ^ s := by
        rw [mul_pow, div_pow, div_pow]; ring
    _ ≤ Real.exp 1 * Real.sqrt (n : ℝ) :=
        mul_le_mul hrat_pow h2k_pow (by positivity) (Real.exp_pos 1).le

private lemma expected_cycleShortSets_le {n k : ℕ} (hk : 2 ≤ k) (hn900 : 900 ≤ n) (hnk : k ≤ n - 1)
    (hlogn_ge : 4 * Real.log (2 * (k : ℝ)) ≤ Real.log (n : ℝ)) :
    let ωN := Nat.floor (Real.log (n : ℝ) / (2 * Real.log (2 * (k : ℝ))))
    (∑ S : OutChoice n k, ((cycleShortSets S ωN).card : ℝ)) /
        (Fintype.card (OutChoice n k) : ℝ) ≤
      Real.exp 1 * Real.log (n : ℝ) * Real.sqrt (n : ℝ) := by
  classical
  intro ωN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk2_pos : (1 : ℝ) < 2 * (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlog2k_pos : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos hk2_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hω_real_le : (ωN : ℝ) ≤ Real.log (n : ℝ) / (2 * Real.log (2 * (k : ℝ))) :=
    Nat.floor_le (by positivity)
  have hω_le_log : (ωN : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog4 : 1 ≤ Real.log (2 * (k : ℝ)) := by
      have h4 : Real.exp 1 ≤ 2 * (k : ℝ) := by
        have : (4 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * k)
        exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans this
      simpa using Real.log_le_log (Real.exp_pos 1) h4
    refine hω_real_le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right hlogn_pos.le (by linarith)
  have hω_lt_n : ωN ≤ n - 1 := by
    have hlog_lt : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := by
      linarith [Real.add_one_le_exp (Real.log (n : ℝ)), Real.exp_log hn_pos]
    have hle_r : (ωN : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hω_le_log.trans hlog_lt
    exact_mod_cast hle_r
  have hcard_short_bound : ∀ S : OutChoice n k, ((cycleShortSets S ωN).card : ℝ) ≤
      ∑ s ∈ Finset.Icc 2 ωN, ∑ td : (Fin s → Fin n) × (Fin s → Bool),
        if cycleWitP S s td then (1 : ℝ) else 0 := fun S ↦ by
    have hcard_nat : (cycleShortSets S ωN).card ≤ ∑ s ∈ Finset.Icc 2 ωN,
        ((Finset.univ : Finset ((Fin s → Fin n) × (Fin s → Bool))).filter fun td ↦
          cycleWitP S s td).card := by
      have hsub : cycleShortSets S ωN ⊆ (Finset.Icc 2 ωN).biUnion fun s ↦
          ((Finset.univ : Finset ((Fin s → Fin n) × (Fin s → Bool))).filter fun td ↦
            cycleWitP S s td).image (fun td ↦ Finset.univ.image td.1) := fun C hC ↦ by
        obtain ⟨s, hs, td, hwt, himg⟩ := (Finset.mem_filter.mp hC).2
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr hs, Finset.mem_image.mpr
          ⟨td, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩, himg⟩⟩
      calc (cycleShortSets S ωN).card
          ≤ ((Finset.Icc 2 ωN).biUnion fun s ↦ _).card := Finset.card_le_card hsub
        _ ≤ ∑ s ∈ Finset.Icc 2 ωN, (((Finset.univ.filter fun td ↦ cycleWitP S s td).image
              (fun td : (Fin s → Fin n) × (Fin s → Bool) ↦ Finset.univ.image td.1))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ s ∈ Finset.Icc 2 ωN, ((Finset.univ : Finset ((Fin s → Fin n) × (Fin s → Bool))).filter
              fun td ↦ cycleWitP S s td).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    have hstep := Nat.cast_le (α := ℝ).mpr hcard_nat
    rw [Nat.cast_sum] at hstep
    refine hstep.trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [Finset.card_filter, Nat.cast_sum]; simp [Nat.cast_ite]
  have hS_pos : (0 : ℝ) < (Fintype.card (OutChoice n k) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_outChoice hnk))
  have hswap : ∑ S : OutChoice n k, ((cycleShortSets S ωN).card : ℝ) ≤
      ∑ s ∈ Finset.Icc 2 ωN, ∑ td : (Fin s → Fin n) × (Fin s → Bool),
        ((Finset.univ.filter fun S : OutChoice n k ↦ cycleWitP S s td).card : ℝ) := by
    calc ∑ S : OutChoice n k, ((cycleShortSets S ωN).card : ℝ)
        ≤ ∑ S : OutChoice n k, ∑ s ∈ Finset.Icc 2 ωN,
            ∑ td : (Fin s → Fin n) × (Fin s → Bool), if cycleWitP S s td then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun S _ ↦ hcard_short_bound S
      _ = ∑ s ∈ Finset.Icc 2 ωN, ∑ td : (Fin s → Fin n) × (Fin s → Bool),
            ∑ S : OutChoice n k, if cycleWitP S s td then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun td _ ↦ ?_
          rw [Finset.card_filter, Nat.cast_sum]; simp [Nat.cast_ite]
  have hdiv_le : (∑ S : OutChoice n k, ((cycleShortSets S ωN).card : ℝ)) /
        (Fintype.card (OutChoice n k) : ℝ) ≤
      ∑ s ∈ Finset.Icc 2 ωN, ∑ td : (Fin s → Fin n) × (Fin s → Bool),
        (kOutProb n k).real {S | cycleWitP S s td} := by
    rw [div_le_iff₀ hS_pos, Finset.sum_mul]
    calc ∑ S : OutChoice n k, ((cycleShortSets S ωN).card : ℝ)
        ≤ ∑ s ∈ Finset.Icc 2 ωN, ∑ td : (Fin s → Fin n) × (Fin s → Bool),
            ((Finset.univ.filter fun S : OutChoice n k ↦ cycleWitP S s td).card : ℝ) := hswap
      _ = ∑ s ∈ Finset.Icc 2 ωN, ∑ td : (Fin s → Fin n) × (Fin s → Bool),
            (kOutProb n k).real {S | cycleWitP S s td} * (Fintype.card (OutChoice n k) : ℝ) := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun td _ ↦ ?_
          rw [kOutProb_real_setOf hnk, div_mul_cancel₀ _ hS_pos.ne']
      _ = _ := by refine Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.sum_mul]
  refine hdiv_le.trans ?_
  calc ∑ s ∈ Finset.Icc 2 ωN, _
      ≤ ∑ _s ∈ Finset.Icc 2 ωN, (Real.exp 1 * Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum fun s hs ↦ by
          rw [Finset.mem_Icc] at hs
          exact cycleWitP_s_sum_le hk hn900 hnk hs.1 hs.2 hω_lt_n hω_real_le
    _ = ((Finset.Icc 2 ωN).card : ℝ) * (Real.exp 1 * Real.sqrt (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.log (n : ℝ) * (Real.exp 1 * Real.sqrt (n : ℝ)) := by
        have hc : ((Finset.Icc 2 ωN).card : ℝ) ≤ (ωN : ℝ) := by
          exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 2 ωN).card ≤ ωN)
        gcongr; exact hc.trans hω_le_log
    _ = Real.exp 1 * Real.log (n : ℝ) * Real.sqrt (n : ℝ) := by ring

/-- For fixed $k \ge 2$, w.h.p. in $G_{k\text{-out}}(n)$ every family $F$ of pairwise disjoint
subsets each supporting a cycle has size at most $3 n \log(2k) / \log n$. -/
theorem disjoint_cycles_bound_whp (k : ℕ) (hk : 2 ≤ k) :
    Whp fun n ↦ (kOutProb n k).real
      {S | ∀ F : Finset (Finset (Fin n)),
        (F : Set (Finset (Fin n))).PairwiseDisjoint id →
        (∀ C ∈ F, ∃ (v : Fin n) (p : (outGraph S).Walk v v),
          p.IsCycle ∧ p.support.toFinset ⊆ C) →
        (F.card : ℝ) ≤ 3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / Real.log (n : ℝ)} := by
  classical
  apply Whp.of_one_sub_tendsto_zero
  have hk2_pos : (1 : ℝ) < 2 * (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlog2k_pos : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos hk2_pos
  have htend : Filter.Tendsto (fun n : ℕ ↦
      (Real.exp 1 / Real.log (2 * (k : ℝ))) *
        ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul log_sq_div_sqrt_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb (by omega)
    linarith [measureReal_le_one (μ := kOutProb n k)
      (s := {S | ∀ F : Finset (Finset (Fin n)),
        (F : Set (Finset (Fin n))).PairwiseDisjoint id →
        (∀ C ∈ F, ∃ (v : Fin n) (p : (outGraph S).Walk v v),
          p.IsCycle ∧ p.support.toFinset ⊆ C) →
        (F.card : ℝ) ≤ 3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / Real.log (n : ℝ)})]
  · filter_upwards [Filter.eventually_ge_atTop (max 900 ((2 * k) ^ 4 + k + 1))] with n hn
    have hn900 : 900 ≤ n := le_trans (le_max_left _ _) hn
    have hnk4 : (2 * k) ^ 4 + k + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnk : k ≤ n - 1 := by omega
    have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb hnk
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_ge : 4 * Real.log (2 * (k : ℝ)) ≤ Real.log (n : ℝ) := by
      have hpow_r : ((2 * (k : ℝ)) ^ 4) ≤ (n : ℝ) := by exact_mod_cast (by omega : (2 * k) ^ 4 ≤ n)
      calc 4 * Real.log (2 * (k : ℝ))
          = Real.log ((2 * (k : ℝ)) ^ 4) := by rw [Real.log_pow]; ring
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hpow_r
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    let ωN : ℕ := Nat.floor (Real.log (n : ℝ) / (2 * Real.log (2 * (k : ℝ))))
    let B : ℝ := (n : ℝ) * Real.log (2 * (k : ℝ)) / Real.log (n : ℝ)
    have hB_pos : 0 < B := by positivity
    let goodSet : Set (OutChoice n k) :=
      {S | ∀ F : Finset (Finset (Fin n)),
        (F : Set (Finset (Fin n))).PairwiseDisjoint id →
        (∀ C ∈ F, ∃ (v : Fin n) (p : (outGraph S).Walk v v),
          p.IsCycle ∧ p.support.toFinset ⊆ C) →
        (F.card : ℝ) ≤ 3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / Real.log (n : ℝ)}
    have hcompl_sub := disjoint_cycles_compl_sub hn_pos hk2_pos hlogn_pos
    have hexp_bound := expected_cycleShortSets_le hk hn900 hnk hlogn_ge
    have hmarkov : (kOutProb n k).real {S | B < ((cycleShortSets S ωN).card : ℝ)} ≤
        ((∑ S : OutChoice n k, ((cycleShortSets S ωN).card : ℝ)) /
          (Fintype.card (OutChoice n k) : ℝ)) / B := by
      rw [kOutProb_real_setOf hnk, div_div, div_le_div_iff₀
        (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_outChoice hnk)))
        (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_outChoice hnk))) hB_pos)]
      have hcard_mul : ((Finset.univ.filter fun S : OutChoice n k ↦
            B < ((cycleShortSets S ωN).card : ℝ)).card : ℝ) * B ≤
          ∑ S : OutChoice n k, ((cycleShortSets S ωN).card : ℝ) := by
        calc ((Finset.univ.filter fun S : OutChoice n k ↦
                B < ((cycleShortSets S ωN).card : ℝ)).card : ℝ) * B
            = ∑ _S ∈ Finset.univ.filter (fun S : OutChoice n k ↦
                B < ((cycleShortSets S ωN).card : ℝ)), B := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ S ∈ Finset.univ.filter (fun S : OutChoice n k ↦
                B < ((cycleShortSets S ωN).card : ℝ)), ((cycleShortSets S ωN).card : ℝ) :=
              Finset.sum_le_sum fun S hS ↦ (Finset.mem_filter.mp hS).2.le
          _ ≤ ∑ S : OutChoice n k, ((cycleShortSets S ωN).card : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun S ↦ Nat.cast_nonneg _
      nlinarith [show (0 : ℝ) ≤ (Fintype.card (OutChoice n k) : ℝ) from Nat.cast_nonneg _]
    have huniv : (kOutProb n k).real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    calc 1 - (kOutProb n k).real goodSet
        = (kOutProb n k).real goodSetᶜ := by
          rw [measureReal_compl MeasurableSet.of_discrete, huniv]
      _ ≤ (kOutProb n k).real {S | B < ((cycleShortSets S ωN).card : ℝ)} :=
          measureReal_mono (h₂ := measure_ne_top _ _) hcompl_sub
      _ ≤ ((∑ S : OutChoice n k, ((cycleShortSets S ωN).card : ℝ)) /
            (Fintype.card (OutChoice n k) : ℝ)) / B := hmarkov
      _ ≤ (Real.exp 1 * Real.log (n : ℝ) * Real.sqrt (n : ℝ)) / B := by gcongr
      _ = (Real.exp 1 / Real.log (2 * (k : ℝ))) *
            ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) := by
          dsimp [B]
          have hsqr : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          field_simp [hlogn_pos.ne', hlog2k_pos.ne', hsqr]
          rw [Real.sq_sqrt hn_pos.le]

/-- Deterministic bridge-free component count helper: if every pairwise-disjoint family of
cycle-supporting vertex sets in `outGraph S` has size at most `B`, then any subgraph
`H ≤ outGraph S` with no bridges has at most `B` non-trivial connected components. -/
theorem ncard_nonTrivialComponents_le_of_bridgeless {n k : ℕ} (S : OutChoice n k)
    (H : Graph (Fin n) (Fin n × Fin k)) (hHS : H ≤ outGraph S)
    (hnb : ∀ e ∈ E(H), ¬ H.IsBridge e) {B : ℝ}
    (hF : ∀ F : Finset (Finset (Fin n)),
      (F : Set (Finset (Fin n))).PairwiseDisjoint id →
      (∀ C ∈ F, ∃ (v : Fin n) (p : (outGraph S).Walk v v), p.IsCycle ∧ p.support.toFinset ⊆ C) →
      (F.card : ℝ) ≤ B) :
    ({C : H.ConnectedComponent | 2 ≤ V(C.1).ncard}.ncard : ℝ) ≤ B := by
  classical
  have _ : Finite V(H) := Set.Finite.to_subtype
    ((Set.toFinite V(outGraph S)).subset hHS.vertexSet_mono)
  have _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let nontrivialCs : Finset H.ConnectedComponent :=
    Finset.univ.filter fun C ↦ 2 ≤ V(C.1).ncard
  have hncard_eq : {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard}.ncard = nontrivialCs.card := by
    rw [show {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard} = (nontrivialCs : Set _) from by
      ext C; simp [nontrivialCs], Set.ncard_coe_finset]
  let compV (C : H.ConnectedComponent) : Finset (Fin n) := Finset.univ.filter fun x ↦ x ∈ V(C.1)
  have hcompV_inj : Set.InjOn compV (nontrivialCs : Set H.ConnectedComponent) :=
    fun C₁ h1 C₂ h2 heq ↦ by
      obtain ⟨x, hx⟩ := C₁.property.nonempty
      have hx1 : x ∈ compV C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      have hx2 : x ∈ compV C₂ := heq ▸ hx1
      rw [Finset.mem_filter] at hx2
      exact (C₁.eq_connectedComponentOf hx).trans (C₂.eq_connectedComponentOf hx2.2).symm
  let F : Finset (Finset (Fin n)) := nontrivialCs.image compV
  have hF_card : F.card = nontrivialCs.card := Finset.card_image_of_injOn hcompV_inj
  have hF_disj : (F : Set (Finset (Fin n))).PairwiseDisjoint id := by
    rintro s₁ hs1 s₂ hs2 hne
    obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs1)
    obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs2)
    have hCne : C₁ ≠ C₂ := fun h ↦ hne (congrArg compV h)
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ hCne ?_
    change x ∈ compV C₁ at hx1
    change x ∈ compV C₂ at hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact (C₁.eq_connectedComponentOf hx1.2).trans (C₂.eq_connectedComponentOf hx2.2).symm
  have hF_cyc : ∀ C ∈ F, ∃ (v : Fin n) (p : (outGraph S).Walk v v),
      p.IsCycle ∧ p.support.toFinset ⊆ C := by
    intro V₀ hV0
    obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hV0
    have h2 : 2 ≤ V(C.1).ncard := (Finset.mem_filter.mp hCmem).2
    have hVfin : Finite V(C.1) := Set.Finite.to_subtype
      ((Set.toFinite V(outGraph S)).subset (C.property.le.vertexSet_mono.trans hHS.vertexSet_mono))
    have hnot_sub : ¬ V(C.1).Subsingleton := fun hsub ↦ by
      obtain ⟨x₀, hx₀⟩ := C.property.nonempty
      have hsub_eq : V(C.1) ⊆ {x₀} := fun y hy ↦ hsub hy hx₀
      have hle1 := (Set.ncard_le_ncard hsub_eq).trans_eq (Set.ncard_singleton x₀)
      omega
    rw [Set.not_subsingleton_iff] at hnot_sub
    obtain ⟨x, hx, y, hy, hxy⟩ := hnot_sub
    have hreach : C.1.Reachable x y :=
      (connected_iff_forall_reachable.mp C.property.connected).2 hx hy
    obtain ⟨_, ⟨w⟩⟩ := reachable_def.mp hreach
    have hw_pos : 0 < w.length := by
      cases w with
      | nil => exact (hxy rfl).elim
      | cons _ _ _ => simp [Walk.length_cons]
    have he_mem : w.edges[0]'(w.length_edges ▸ hw_pos) ∈ E(C.1) :=
      (walk_isLink_getElem w 0 hw_pos).edge_mem
    have hnot_forest : ¬ C.1.IsForest := fun hf ↦
      hnb _ (C.property.le.edgeSet_mono he_mem)
        ((isForest_iff_forall_isBridge.mp hf he_mem).of_isClosedSubgraph
          C.property.isClosedSubgraph)
    rw [isForest_def] at hnot_forest
    push Not at hnot_forest
    obtain ⟨v, q, hq⟩ := hnot_forest
    let p := q.mapLe (C.property.le.trans hHS)
    have hpos_q : 0 < q.length := by
      cases q with
      | nil => exact (hq.ne_nil rfl).elim
      | cons _ _ _ => simp [Walk.length_cons]
    refine ⟨v, p, (Walk.isCycle_mapLe (C.property.le.trans hHS) q).mpr hq, fun z hz ↦ ?_⟩
    rw [List.mem_toFinset, Walk.support_mapLe_eq_support] at hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.support_subset_vertexSet_of_pos hpos_q z hz⟩
  rw [hncard_eq, ← hF_card]
  exact hF F hF_disj hF_cyc

end CyclePacking

end Papers.arxiv_2210_01327
