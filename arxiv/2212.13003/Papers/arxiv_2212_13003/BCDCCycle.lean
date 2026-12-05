module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Ba, Heping Zhang, "The structure
   connectivity of Data Center Networks", arXiv:2212.13003, https://arxiv.org/abs/2212.13003.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13003.BCDCNeighborhood
public import Papers.arxiv_2212_13003.BCDCCycleLower
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle-Structure Connectivity of the BCDC Graph $B_n$

This module formalizes Section 4 (Lemmas 4.13--4.14 and Theorem 4.15) of Ba--Zhang
(`arXiv:2212.13003v1`), establishing the exact $C_k$-structure connectivity $\kappa(B_n; C_k)$
of the $n$-dimensional BCDC graph $B_n$ (`bcdcGraph n`) for $n \ge 5$ and $6 \le k \le 2n$
(with the lower bound proved for $3 \le k \le 2n$ in `BCDCCycleLower`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* Lemma 4.13 (lower bound, re-exported from `BCDCCycleLower`):
  `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_cycle_ge`.
* Lemma 4.14 (upper bound):
  `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_cycle_le`.
* Theorem 4.15 (exact value):
  `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_cycle_eq`.

## Source correspondence

* `arxiv.tex:637-774` (Section 4):
  * Lemma 4.13 (`arxiv.tex:637-662`): `structureConnectivity_bcdcGraph_cycle_ge`.
  * Lemma 4.14 (`arxiv.tex:664-761`): `structureConnectivity_bcdcGraph_cycle_le`.
  * Theorem 4.15 (`arxiv.tex:763-774`): `structureConnectivity_bcdcGraph_cycle_eq`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2212_13003

/-! ### 1. Cycle Construction Infrastructure for Lemma 4.14 -/

private theorem fin_sub_val_eq_one_iff {k : ℕ} (hk : 3 ≤ k) (a b : Fin k) :
    (b - a).val = 1 ↔ b.1 = (a.1 + 1) % k := by
  rw [Fin.val_sub]
  constructor
  · intro h
    by_cases hlt : a.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlt]
      by_cases hab : a.1 ≤ b.1
      · have h1 : k - a.1 + b.1 = (b.1 - a.1) + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · have haeq : a.1 = k - 1 := by omega
      rw [haeq, show k - 1 + 1 = k by omega, Nat.mod_self]
      rw [haeq, show k - (k - 1) + b.1 = b.1 + 1 by omega] at h
      by_cases hb : b.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hb] at h; omega
      · have hbeq : b.1 + 1 = k := by omega
        rw [hbeq, Nat.mod_self] at h; omega
  · intro h
    rw [h]
    by_cases hx : a.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hx, show k - a.1 + (a.1 + 1) = k + 1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have haeq : a.1 = k - 1 := by omega
      rw [haeq, show k - 1 + 1 = k by omega, Nat.mod_self, add_zero,
        show k - (k - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]

private theorem exists_cycleSubgraph_of_list {n k : ℕ} (hk : 3 ≤ k)
    (L : List (BCDCVertex n)) (hlen : L.length = k) (hnodup : L.Nodup)
    (hadj : ∀ i : Fin k,
      (bcdcGraph n).Adj (L[i.1]'(by omega))
        (L[(i.1 + 1) % k]'(hlen.symm ▸ Nat.mod_lt _ (by omega)))) :
    ∃ T : (bcdcGraph n).Subgraph,
      T.verts = {v | v ∈ L} ∧ Nonempty (T.coe ≃g cycleGraph k) := by
  let T : (bcdcGraph n).Subgraph :=
    { verts := {v | v ∈ L}
      Adj := fun u v ↦ ∃ i : Fin k,
        (u = L[i.1]'(by omega) ∧ v = L[(i.1 + 1) % k]'(hlen.symm ▸ Nat.mod_lt _ (by omega))) ∨
        (v = L[i.1]'(by omega) ∧ u = L[(i.1 + 1) % k]'(hlen.symm ▸ Nat.mod_lt _ (by omega)))
      adj_sub := by
        rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hadj i
        · exact (hadj i).symm
      edge_vert := by
        rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact List.getElem_mem _
        · exact List.getElem_mem _
      symm := ⟨fun _ _ ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩ }
  have hf_bij : Function.Bijective
      (fun i : Fin k ↦ (⟨L[i.1]'(by omega), List.getElem_mem _⟩ : T.verts)) := by
    constructor
    · intro i j hij
      have heq : L[i.1]'(by omega) = L[j.1]'(by omega) := congrArg Subtype.val hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 heq)
    · rintro ⟨v, hv⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      exact ⟨⟨i, by omega⟩, rfl⟩
  let eqv : Fin k ≃ T.verts := Equiv.ofBijective _ hf_bij
  let iso : cycleGraph k ≃g T.coe :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro i j
        change T.Adj (L[i.1]'(by omega)) (L[j.1]'(by omega)) ↔ (cycleGraph k).Adj i j
        rw [cycleGraph_adj']
        constructor
        · rintro ⟨r, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩
          · have hir : i.1 = r.1 := (List.Nodup.getElem_inj_iff hnodup).1 hi
            have hjr : j.1 = (r.1 + 1) % k := (List.Nodup.getElem_inj_iff hnodup).1 hj
            exact Or.inr ((fin_sub_val_eq_one_iff hk i j).2 (hir ▸ hjr))
          · have hjr : j.1 = r.1 := (List.Nodup.getElem_inj_iff hnodup).1 hj
            have hir : i.1 = (r.1 + 1) % k := (List.Nodup.getElem_inj_iff hnodup).1 hi
            exact Or.inl ((fin_sub_val_eq_one_iff hk j i).2 (hjr ▸ hir))
        · rintro (h | h)
          · have hi := (fin_sub_val_eq_one_iff hk j i).1 h
            refine ⟨j, Or.inr ⟨rfl, ?_⟩⟩
            congr 1
          · have hj := (fin_sub_val_eq_one_iff hk i j).1 h
            refine ⟨i, Or.inl ⟨rfl, ?_⟩⟩
            congr 1 }
  exact ⟨T, rfl, ⟨iso.symm⟩⟩

private theorem baseVNbr_nbr_one_eq {n : ℕ} (hn : 5 ≤ n) {m : Fin (n - 1)} (hm : 2 ≤ m.1) :
    crossedCubeNbr n (baseVNbr n m) ⟨1, by omega⟩ =
      crossedCubeNbr n (baseVNbr n ⟨1, by omega⟩) ⟨m.1, by omega⟩ := by
  funext j; rw [crossedCubeNbr_apply, crossedCubeNbr_apply]
  by_cases hj1 : j = ⟨1, by omega⟩
  · subst hj1
    have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨m.1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hlt : 1 < m.1 ∧ 1 % 2 = 1 := by omega
    simp [hne, hlt, show 1 ≠ m.1 by omega]
  · have hj1' : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    have hno1 : ¬ (j.1 < 1 ∧ j.1 % 2 = 1) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hj1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hno1 h).elim]
    by_cases hjm : j = ⟨m.1, by omega⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hjm).elim, hjm]; simp [show m.1 ≠ 1 by omega]
    · have hjm' : j.1 ≠ m.1 := fun h ↦ hjm (Fin.ext h)
      rw [ite_eq_right_iff.mpr fun h ↦ (hjm h).elim]
      by_cases hltm : j.1 < m.1 ∧ j.1 % 2 = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hltm).elim]; simp [hj1', hjm', show j.1 - 1 ≠ 1 by omega]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hltm h).elim]; simp [hj1', hjm']

private theorem baseWNbr_nbr_one_eq {n : ℕ} (hn : 5 ≤ n) {m : Fin (n - 1)} (hm : 2 ≤ m.1) :
    crossedCubeNbr n (baseWNbr n (by omega) m) ⟨1, by omega⟩ =
      crossedCubeNbr n (baseWNbr n (by omega) ⟨1, by omega⟩) ⟨m.1, by omega⟩ := by
  funext j; rw [crossedCubeNbr_apply, crossedCubeNbr_apply]
  have hm_lt : m.1 < n - 1 := m.2
  by_cases hj1 : j = ⟨1, by omega⟩
  · subst hj1
    have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨m.1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hlt : 1 < m.1 ∧ 1 % 2 = 1 := by omega
    simp [hne, hlt, show 1 ≠ m.1 by omega, show 1 ≠ n - 1 by omega, show 0 ≠ n - 1 by omega]
  · have hj1' : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    have hno1 : ¬ (j.1 < 1 ∧ j.1 % 2 = 1) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hj1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hno1 h).elim]
    by_cases hjm : j = ⟨m.1, by omega⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hjm).elim, hjm]
      simp [show m.1 ≠ 1 by omega, show m.1 ≠ n - 1 by omega]
    · have hjm' : j.1 ≠ m.1 := fun h ↦ hjm (Fin.ext h)
      rw [ite_eq_right_iff.mpr fun h ↦ (hjm h).elim]
      by_cases hltm : j.1 < m.1 ∧ j.1 % 2 = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hltm).elim]
        simp [hj1', hjm', show j.1 - 1 ≠ 1 by omega, show j.1 - 1 ≠ n - 1 by omega]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hltm h).elim]; simp [hj1', hjm']

private def leftFiller {n : ℕ} (m : Fin (n - 1)) (d : Fin n) : BCDCVertex n :=
  ⟨s(baseVNbr n m, crossedCubeNbr n (baseVNbr n m) d),
    (crossedCubeGraph n).mem_edgeSet.2 (crossedCubeNbr_adj n _ d)⟩

private def rightFiller {n : ℕ} (hn : 1 ≤ n) (m : Fin (n - 1)) (d : Fin n) : BCDCVertex n :=
  ⟨s(baseWNbr n hn m, crossedCubeNbr n (baseWNbr n hn m) d),
    (crossedCubeGraph n).mem_edgeSet.2 (crossedCubeNbr_adj n _ d)⟩

private theorem leftFiller_injective {n : ℕ} (m : Fin (n - 1)) :
    Function.Injective (leftFiller m) := by
  intro d₁ d₂ h
  have hval := congrArg Subtype.val h
  simp only [leftFiller, Sym2.eq_iff] at hval
  rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact crossedCubeNbr_dim_injective n _ h2
  · exact ((crossedCubeNbr_adj n _ d₂).ne h1).elim

private theorem rightFiller_injective {n : ℕ} (hn : 1 ≤ n) (m : Fin (n - 1)) :
    Function.Injective (rightFiller hn m) := by
  intro d₁ d₂ h
  have hval := congrArg Subtype.val h
  simp only [rightFiller, Sym2.eq_iff] at hval
  rcases hval with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact crossedCubeNbr_dim_injective n _ h2
  · exact ((crossedCubeNbr_adj n _ d₂).ne h1).elim

private theorem baseV_notMem_leftFiller {n : ℕ} {m : Fin (n - 1)} {d : Fin n} (hd : d.1 ≠ m.1) :
    baseV n ∉ (leftFiller m d : Sym2 (Fin n → Bool)) := by
  intro hmem
  rcases Sym2.mem_iff.1 hmem with h1 | h2
  · exact baseVNbr_ne_baseV m h1.symm
  · have hinv : crossedCubeNbr n (baseVNbr n m) ⟨m.1, by omega⟩ = baseV n := by
      rw [baseVNbr_def, crossedCubeNbr_involutive]
    have hd_eq := crossedCubeNbr_dim_injective n (baseVNbr n m) (h2.symm.trans hinv.symm)
    exact hd (congrArg Fin.val hd_eq)

private theorem baseW_notMem_rightFiller {n : ℕ} (hn : 1 ≤ n) {m : Fin (n - 1)} {d : Fin n}
    (hd : d.1 ≠ m.1) :
    baseW n hn ∉ (rightFiller hn m d : Sym2 (Fin n → Bool)) := by
  intro hmem
  rcases Sym2.mem_iff.1 hmem with h1 | h2
  · exact baseWNbr_ne_baseW hn m h1.symm
  · have hinv : crossedCubeNbr n (baseWNbr n hn m) ⟨m.1, by omega⟩ = baseW n hn := by
      rw [baseWNbr_def, crossedCubeNbr_involutive]
    have hd_eq := crossedCubeNbr_dim_injective n (baseWNbr n hn m) (h2.symm.trans hinv.symm)
    exact hd (congrArg Fin.val hd_eq)

private theorem leftFiller_ne_detour_end {n : ℕ} (hn : 5 ≤ n) {m : Fin (n - 1)} (hm : 2 ≤ m.1)
    (d : Fin n) :
    leftFiller m d ≠ leftFiller ⟨1, by omega⟩ ⟨m.1, by omega⟩ := by
  intro h
  have hval := congrArg Subtype.val h
  simp only [leftFiller, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
  · have := congrArg Fin.val (baseVNbr_injective h1); dsimp at this; omega
  · rw [← baseVNbr_nbr_one_eq hn hm] at h1
    exact (crossedCubeNbr_adj n _ ⟨1, by omega⟩).ne h1

private theorem rightFiller_ne_detour_end {n : ℕ} (hn : 5 ≤ n) {m : Fin (n - 1)} (hm : 2 ≤ m.1)
    (d : Fin n) :
    rightFiller (by omega) m d ≠ rightFiller (by omega) ⟨1, by omega⟩ ⟨m.1, by omega⟩ := by
  intro h
  have hval := congrArg Subtype.val h
  simp only [rightFiller, Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
  · have := congrArg Fin.val (baseWNbr_injective (by omega) h1); dsimp at this; omega
  · rw [← baseWNbr_nbr_one_eq hn hm] at h1
    exact (crossedCubeNbr_adj n _ ⟨1, by omega⟩).ne h1

private theorem exists_cliqueCycle {n k : ℕ} (hn : 5 ≤ n) (hk : 3 ≤ k)
    (vert : Fin (n - 1) → BCDCVertex n)
    (hvert_inj : Function.Injective vert)
    (hvert_adj : ∀ {i j : Fin (n - 1)}, i ≠ j → (bcdcGraph n).Adj (vert i) (vert j))
    (hvert_neU : ∀ i, vert i ≠ baseU n (by omega))
    (hvert_wt : ∀ i, ∃ x ∈ (vert i : Sym2 (Fin n → Bool)), boolWeight x ≤ 2)
    (idx : List (Fin (n - 1))) (hlen : idx.length = k) (hnodup : idx.Nodup) :
    ∃ T : (bcdcGraph n).Subgraph,
      Nonempty (T.coe ≃g cycleGraph k) ∧
      baseU n (by omega) ∉ T.verts ∧
      (∀ e ∈ T.verts, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) ∧
      (∀ i ∈ idx, vert i ∈ T.verts) := by
  let L := idx.map vert
  have hLlen : L.length = k := by simp [L, hlen]
  have hLnodup : L.Nodup := hnodup.map hvert_inj
  have hLadj : ∀ i : Fin k,
      (bcdcGraph n).Adj (L[i.1]'(by omega))
        (L[(i.1 + 1) % k]'(hLlen.symm ▸ Nat.mod_lt _ (by omega))) := by
    intro i
    simp only [L, List.getElem_map]
    refine hvert_adj fun h ↦ ?_
    have hidx := (List.Nodup.getElem_inj_iff hnodup).1 h
    by_cases hlt : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
    · have hi : i.1 = k - 1 := by omega
      rw [hi, show k - 1 + 1 = k by omega, Nat.mod_self] at hidx; omega
  obtain ⟨T, hTverts, hTiso⟩ := exists_cycleSubgraph_of_list hk L hLlen hLnodup hLadj
  refine ⟨T, hTiso, ?_, ?_, ?_⟩
  · rw [hTverts]; simp only [Set.mem_ofPred_eq, L, List.mem_map]
    rintro ⟨i, _, hi⟩; exact hvert_neU i hi
  · intro e he; rw [hTverts] at he
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
    exact hvert_wt i
  · intro i hi; rw [hTverts]; exact List.mem_map_of_mem hi

private theorem exists_leftCliqueCycle {n k : ℕ} (hn : 5 ≤ n) (hk : 3 ≤ k)
    (idx : List (Fin (n - 1))) (hlen : idx.length = k) (hnodup : idx.Nodup) :
    ∃ T : (bcdcGraph n).Subgraph,
      Nonempty (T.coe ≃g cycleGraph k) ∧
      baseU n (by omega) ∉ T.verts ∧
      (∀ e ∈ T.verts, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) ∧
      (∀ i ∈ idx, bcdcLeftVert (by omega) i ∈ T.verts) :=
  exists_cliqueCycle hn hk (bcdcLeftVert (by omega)) (bcdcLeftVert_injective (by omega))
    (fun h ↦ bcdcLeftVert_adj (by omega) h) (bcdcLeftVert_ne_baseU (by omega))
    (fun i ↦ ⟨baseV n, bcdcLeftVert_val (by omega) i ▸ Sym2.mem_mk_left _ _, by simp⟩)
    idx hlen hnodup

private theorem exists_rightCliqueCycle {n k : ℕ} (hn : 5 ≤ n) (hk : 3 ≤ k)
    (idx : List (Fin (n - 1))) (hlen : idx.length = k) (hnodup : idx.Nodup) :
    ∃ T : (bcdcGraph n).Subgraph,
      Nonempty (T.coe ≃g cycleGraph k) ∧
      baseU n (by omega) ∉ T.verts ∧
      (∀ e ∈ T.verts, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) ∧
      (∀ i ∈ idx, bcdcRightVert (by omega) i ∈ T.verts) :=
  exists_cliqueCycle hn hk (bcdcRightVert (by omega)) (bcdcRightVert_injective (by omega))
    (fun h ↦ bcdcRightVert_adj (by omega) h) (bcdcRightVert_ne_baseU (by omega))
    (fun i ↦ ⟨baseW n (by omega), bcdcRightVert_val (by omega) i ▸ Sym2.mem_mk_left _ _, by simp⟩)
    idx hlen hnodup

private theorem exists_bridgeCycle {n k : ℕ} (hn : 5 ≤ n)
    (Ridx Lidx : List (Fin (n - 1)))
    (hRnodup : Ridx.Nodup) (hLnodup : Lidx.Nodup)
    (hRlen : 2 ≤ Ridx.length) (hLlen : 2 ≤ Lidx.length)
    (hR0 : Ridx[0]'(by omega) = ⟨1, by omega⟩)
    (hRlast : Ridx[Ridx.length - 1]'(by omega) = ⟨n - 2, by omega⟩)
    (hL0 : Lidx[0]'(by omega) = ⟨n - 2, by omega⟩)
    (hLlast : Lidx[Lidx.length - 1]'(by omega) = ⟨1, by omega⟩)
    (hk : Ridx.length + Lidx.length + 2 = k) :
    ∃ T : (bcdcGraph n).Subgraph,
      Nonempty (T.coe ≃g cycleGraph k) ∧
      baseU n (by omega) ∉ T.verts ∧
      (∀ e ∈ T.verts, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) ∧
      (∀ i ∈ Ridx, bcdcRightVert (by omega) i ∈ T.verts) ∧
      (∀ i ∈ Lidx, bcdcLeftVert (by omega) i ∈ T.verts) := by
  let b1 := bcdcBridgeOne (n := n) (by omega)
  let bL := bcdcBridgeLast (n := n) (by omega)
  let Rs := Ridx.map (bcdcRightVert (by omega))
  let Ls := Lidx.map (bcdcLeftVert (by omega))
  let L : List (BCDCVertex n) := b1 :: (Rs ++ (bL :: Ls))
  have hlen : L.length = k := by simp [L, Rs, Ls]; omega
  have hRs_nodup : Rs.Nodup := hRnodup.map (bcdcRightVert_injective (by omega))
  have hLs_nodup : Ls.Nodup := hLnodup.map (bcdcLeftVert_injective (by omega))
  have hnodup : L.Nodup := by
    rw [List.nodup_cons, List.nodup_append, List.nodup_cons]
    refine ⟨?_, hRs_nodup, ⟨?_, hLs_nodup⟩, ?_⟩
    · simp only [List.mem_append, List.mem_cons, Rs, Ls, List.mem_map]
      rintro (⟨i, _, hi⟩ | h | ⟨i, _, hi⟩)
      · exact bcdcBridgeOne_ne_bcdcRightVert (by omega) i hi.symm
      · exact bcdcBridgeOne_ne_bcdcBridgeLast (by omega) h
      · exact bcdcBridgeOne_ne_bcdcLeftVert (by omega) i hi.symm
    · simp only [Ls, List.mem_map]
      rintro ⟨i, _, hi⟩; exact bcdcBridgeLast_ne_bcdcLeftVert (by omega) i hi.symm
    · intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact bcdcBridgeLast_ne_bcdcRightVert (by omega) i hxy.symm
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy'
        exact bcdcLeftVert_ne_bcdcRightVert (by omega) j i hxy.symm
  have hget : ∀ (j : ℕ) (hj : j < L.length),
      (j = 0 → L[j] = b1) ∧
      (∀ (h1 : 1 ≤ j) (h2 : j ≤ Ridx.length),
        L[j] = bcdcRightVert (by omega) (Ridx[j - 1]'(by omega))) ∧
      (j = Ridx.length + 1 → L[j] = bL) ∧
      (∀ (h1 : Ridx.length + 2 ≤ j),
        L[j] = bcdcLeftVert (by omega) (Lidx[j - Ridx.length - 2]'(by omega))) := by
    intro j hj
    refine ⟨fun h0 ↦ by subst h0; rfl, fun h1 h2 ↦ ?_, fun heq ↦ ?_, fun h1 ↦ ?_⟩
    · rcases Nat.exists_eq_add_of_le' h1 with ⟨j', rfl⟩
      simp only [L, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp [Rs]; omega)]
      simp [Rs]
    · subst heq
      simp only [L, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp [Rs])]
      simp [Rs]
    · have hj_pos : 1 ≤ j := by omega
      rcases Nat.exists_eq_add_of_le' hj_pos with ⟨j', rfl⟩
      simp only [L, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp [Rs]; omega)]
      have hsub : j' - Rs.length = (j' - Ridx.length - 1) + 1 := by simp [Rs]; omega
      simp only [hsub, List.getElem_cons_succ, Ls, List.getElem_map]
      congr 2; omega
  have hadj : ∀ i : Fin k,
      (bcdcGraph n).Adj (L[i.1]'(by omega))
        (L[(i.1 + 1) % k]'(hlen.symm ▸ Nat.mod_lt _ (by omega))) := by
    intro i
    by_cases h0 : i.1 = 0
    · rw [(hget i.1 (by omega)).1 h0]
      have hnxt : (i.1 + 1) % k = 1 := by rw [h0, Nat.mod_eq_of_lt (by omega)]
      simp only [hnxt]
      rw [(hget 1 (by omega)).2.1 (by omega) (by omega)]
      simp only [Nat.sub_self, hR0]
      exact (bcdcRightVert_one_adj_bcdcBridgeOne (n := n) (by omega)).symm
    · by_cases hR : i.1 < Ridx.length
      · have hnxt : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hnxt]
        rw [(hget i.1 (by omega)).2.1 (by omega) (by omega),
          (hget (i.1 + 1) (by omega)).2.1 (by omega) (by omega)]
        refine bcdcRightVert_adj (by omega) fun h ↦ ?_
        have := (List.Nodup.getElem_inj_iff hRnodup).1 h; omega
      · by_cases hRend : i.1 = Ridx.length
        · have hnxt : (i.1 + 1) % k = Ridx.length + 1 := by
            rw [hRend, Nat.mod_eq_of_lt (by omega)]
          simp only [hnxt]
          rw [(hget i.1 (by omega)).2.1 (by omega) (by omega),
            (hget (Ridx.length + 1) (by omega)).2.2.1 rfl]
          simp only [hRend, hRlast]
          exact bcdcRightVert_last_adj_bcdcBridgeLast (by omega)
        · by_cases hB : i.1 = Ridx.length + 1
          · have hnxt : (i.1 + 1) % k = Ridx.length + 2 := by
              rw [hB, Nat.mod_eq_of_lt (by omega)]
            simp only [hnxt]
            rw [(hget i.1 (by omega)).2.2.1 hB,
              (hget (Ridx.length + 2) (by omega)).2.2.2 (by omega)]
            have hidx0 : Ridx.length + 2 - Ridx.length - 2 = 0 := by omega
            simp only [hidx0, hL0]
            exact (bcdcLeftVert_last_adj_bcdcBridgeLast (n := n) (by omega)).symm
          · by_cases hL : i.1 + 1 < k
            · have hnxt : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt hL
              simp only [hnxt]
              rw [(hget i.1 (by omega)).2.2.2 (by omega),
                (hget (i.1 + 1) (by omega)).2.2.2 (by omega)]
              refine bcdcLeftVert_adj (by omega) fun h ↦ ?_
              have := (List.Nodup.getElem_inj_iff hLnodup).1 h; omega
            · have hi_last : i.1 = k - 1 := by omega
              have hnxt : (i.1 + 1) % k = 0 := by
                rw [hi_last, show k - 1 + 1 = k by omega, Nat.mod_self]
              simp only [hnxt]
              rw [(hget i.1 (by omega)).2.2.2 (by omega), (hget 0 (by omega)).1 rfl]
              have hidxL : i.1 - Ridx.length - 2 = Lidx.length - 1 := by omega
              simp only [hidxL, hLlast]
              exact bcdcLeftVert_one_adj_bcdcBridgeOne (by omega)
  obtain ⟨T, hTverts, hTiso⟩ := exists_cycleSubgraph_of_list (by omega) L hlen hnodup hadj
  refine ⟨T, hTiso, ?_, ?_, ?_, ?_⟩
  · rw [hTverts]; simp only [Set.mem_ofPred_eq, L, List.mem_cons, List.mem_append, Rs, Ls,
      List.mem_map]
    rintro (h | ⟨i, _, hi⟩ | h | ⟨i, _, hi⟩)
    · exact bcdcBridgeOne_ne_baseU (by omega) h.symm
    · exact bcdcRightVert_ne_baseU (by omega) i hi
    · exact bcdcBridgeLast_ne_baseU (by omega) h.symm
    · exact bcdcLeftVert_ne_baseU (by omega) i hi
  · intro e he; rw [hTverts] at he
    simp only [Set.mem_ofPred_eq, L, List.mem_cons, List.mem_append, Rs, Ls, List.mem_map] at he
    rcases he with rfl | ⟨i, _, rfl⟩ | rfl | ⟨i, _, rfl⟩
    · exact ⟨baseVNbr n ⟨1, by omega⟩,
        bcdcBridgeOne_val (n := n) (by omega) ▸ Sym2.mem_mk_left _ _, by simp⟩
    · exact ⟨baseW n (by omega), bcdcRightVert_val (by omega) i ▸ Sym2.mem_mk_left _ _, by simp⟩
    · exact ⟨baseVNbr n ⟨n - 2, by omega⟩,
        bcdcBridgeLast_val (n := n) (by omega) ▸ Sym2.mem_mk_left _ _, by simp⟩
    · exact ⟨baseV n, bcdcLeftVert_val (by omega) i ▸ Sym2.mem_mk_left _ _, by simp⟩
  · intro i hi; rw [hTverts]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi))
  · intro i hi; rw [hTverts]
    exact List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hi)))

private theorem exists_detourCycle {n k : ℕ} (hn : 5 ≤ n)
    (base : Fin n → Bool) (nbr : Fin (n - 1) → Fin n → Bool)
    (vert : Fin (n - 1) → BCDCVertex n) (filler : Fin (n - 1) → Fin n → BCDCVertex n)
    (hvert_inj : Function.Injective vert)
    (hvert_adj : ∀ {i j : Fin (n - 1)}, i ≠ j → (bcdcGraph n).Adj (vert i) (vert j))
    (hvert_neU : ∀ i, vert i ≠ baseU n (by omega))
    (hvert_base : ∀ i, base ∈ (vert i : Sym2 (Fin n → Bool)))
    (hvert_nbr : ∀ i, nbr i ∈ (vert i : Sym2 (Fin n → Bool)))
    (hbase_U : base ∈ (baseU n (by omega) : Sym2 (Fin n → Bool)))
    (hvert_wt : ∀ i, ∃ x ∈ (vert i : Sym2 (Fin n → Bool)), boolWeight x ≤ 2)
    (hfil_val : ∀ m d,
      (filler m d : Sym2 (Fin n → Bool)) = s(nbr m, crossedCubeNbr n (nbr m) d))
    (hfil_inj : ∀ m, Function.Injective (filler m))
    (hfil_noBase : ∀ m d, d.1 ≠ m.1 → base ∉ (filler m d : Sym2 (Fin n → Bool)))
    (hfil_wt : ∀ m d, ∃ x ∈ (filler m d : Sym2 (Fin n → Bool)), boolWeight x ≤ 2)
    (m : Fin (n - 1)) (hm : 2 ≤ m.1)
    (hnbr_comm : crossedCubeNbr n (nbr m) ⟨1, by omega⟩ =
      crossedCubeNbr n (nbr ⟨1, by omega⟩) ⟨m.1, by omega⟩)
    (hfil_ne_end : ∀ d, filler m d ≠ filler ⟨1, by omega⟩ ⟨m.1, by omega⟩)
    (idx : List (Fin (n - 1))) (hidx_nodup : idx.Nodup) (hidx_len : 2 ≤ idx.length)
    (hidx0 : idx[0]'(by omega) = ⟨1, by omega⟩)
    (hidxLast : idx[idx.length - 1]'(by omega) = m)
    (fill : List (Fin n)) (hfill_nodup : fill.Nodup)
    (hfill_ne : ∀ d ∈ fill, d.1 ≠ 1 ∧ d.1 ≠ m.1)
    (hk : idx.length + fill.length + 2 = k) :
    ∃ T : (bcdcGraph n).Subgraph,
      Nonempty (T.coe ≃g cycleGraph k) ∧
      baseU n (by omega) ∉ T.verts ∧
      (∀ e ∈ T.verts, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) ∧
      (∀ i ∈ idx, vert i ∈ T.verts) := by
  let fill' : List (Fin n) := fill ++ [⟨1, by omega⟩]
  have hfill'_nodup : fill'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hfill_nodup, List.nodup_singleton _, fun d hd y hy hdy ↦ ?_⟩
    rw [List.mem_singleton.1 hy] at hdy
    exact (hfill_ne d hd).1 (congrArg Fin.val hdy)
  have hfill'_ne : ∀ d ∈ fill', d.1 ≠ m.1 := by
    intro d hd
    rcases List.mem_append.1 hd with h | h
    · exact (hfill_ne d h).2
    · rw [List.mem_singleton.1 h]; dsimp; omega
  have hfill'_len : fill'.length = fill.length + 1 := by simp [fill']
  let fend := filler ⟨1, by omega⟩ ⟨m.1, by omega⟩
  let L1 := idx.map vert
  let L2 := fill'.map (filler m)
  let L : List (BCDCVertex n) := L1 ++ (L2 ++ [fend])
  have hlen : L.length = k := by simp [L, L1, L2, hfill'_len]; omega
  have hnodup : L.Nodup := by
    dsimp only [L]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨hidx_nodup.map hvert_inj,
      ⟨hfill'_nodup.map (hfil_inj m), List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩,
      fun x hx y hy hxy ↦ ?_⟩
    · obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_singleton.1 hy] at hxy
      exact hfil_ne_end d hxy
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      rcases List.mem_append.1 hy with hy2 | hy3
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy2
        exact hfil_noBase m d (hfill'_ne d hd) (hxy ▸ hvert_base i)
      · rw [List.mem_singleton.1 hy3] at hxy
        exact hfil_noBase ⟨1, by omega⟩ ⟨m.1, by omega⟩ (by dsimp; omega) (hxy ▸ hvert_base i)
  have hget : ∀ (j : ℕ) (hj : j < L.length),
      (∀ h1 : j < idx.length, L[j] = vert (idx[j]'h1)) ∧
      (∀ (h1 : idx.length ≤ j) (h2 : j < idx.length + fill'.length),
        L[j] = filler m (fill'[j - idx.length]'(by omega))) ∧
      (j = k - 1 → L[j] = fend) := by
    intro j hj
    refine ⟨fun h1 ↦ ?_, fun h1 h2 ↦ ?_, fun heq ↦ ?_⟩
    · dsimp only [L]; rw [List.getElem_append_left (by simp [L1]; omega)]; simp [L1]
    · dsimp only [L]
      rw [List.getElem_append_right (by simp [L1]; omega),
        List.getElem_append_left (by simp [L1, L2]; omega)]
      simp [L1, L2]
    · dsimp only [L]
      rw [List.getElem_append_right (by simp [L1]; omega),
        List.getElem_append_right (by simp [L1, L2, hfill'_len]; omega)]
      simp [L1, L2, hfill'_len, show j - idx.length - (fill.length + 1) = 0 by omega]
  have hadj : ∀ i : Fin k,
      (bcdcGraph n).Adj (L[i.1]'(by omega))
        (L[(i.1 + 1) % k]'(hlen.symm ▸ Nat.mod_lt _ (by omega))) := by
    intro i
    by_cases h1 : i.1 + 1 < idx.length
    · have hnxt : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hnxt]
      rw [(hget i.1 (by omega)).1 (by omega), (hget (i.1 + 1) (by omega)).1 h1]
      refine hvert_adj fun h ↦ ?_
      have := (List.Nodup.getElem_inj_iff hidx_nodup).1 h; omega
    · by_cases h2 : i.1 = idx.length - 1
      · have hnxt : (i.1 + 1) % k = idx.length := by
          rw [h2, show idx.length - 1 + 1 = idx.length by omega, Nat.mod_eq_of_lt (by omega)]
        simp only [hnxt]
        rw [(hget i.1 (by omega)).1 (by omega),
          (hget idx.length (by omega)).2.1 (by omega) (by omega)]
        simp only [h2, hidxLast, Nat.sub_self]
        refine bcdcGraph_adj_iff.2 ⟨fun h ↦ hfil_noBase m _ (hfill'_ne _ (List.getElem_mem _))
          (h ▸ hvert_base m), nbr m, hvert_nbr m, ?_⟩
        rw [hfil_val]; exact Sym2.mem_mk_left _ _
      · by_cases h3 : i.1 + 1 < idx.length + fill'.length
        · have hnxt : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hnxt]
          rw [(hget i.1 (by omega)).2.1 (by omega) (by omega),
            (hget (i.1 + 1) (by omega)).2.1 (by omega) h3]
          refine bcdcGraph_adj_iff.2 ⟨fun h ↦ ?_, nbr m,
            hfil_val m _ ▸ Sym2.mem_mk_left _ _, hfil_val m _ ▸ Sym2.mem_mk_left _ _⟩
          have := (List.Nodup.getElem_inj_iff hfill'_nodup).1 (hfil_inj m h); omega
        · by_cases h4 : i.1 + 1 < k
          · have hnxt : (i.1 + 1) % k = k - 1 := by rw [Nat.mod_eq_of_lt h4]; omega
            have hi_eq : i.1 - idx.length = fill.length := by omega
            simp only [hnxt]
            rw [(hget i.1 (by omega)).2.1 (by omega) (by omega), (hget (k - 1) (by omega)).2.2 rfl]
            have hlast : fill'[i.1 - idx.length]'(by omega) = ⟨1, by omega⟩ := by
              simp [fill', hi_eq]
            rw [hlast]
            refine bcdcGraph_adj_iff.2 ⟨hfil_ne_end _,
              crossedCubeNbr n (nbr m) ⟨1, by omega⟩,
              hfil_val m _ ▸ Sym2.mem_mk_right _ _, ?_⟩
            rw [hfil_val, hnbr_comm]; exact Sym2.mem_mk_right _ _
          · have hi_eq : i.1 = k - 1 := by omega
            have hnxt : (i.1 + 1) % k = 0 := by
              rw [hi_eq, show k - 1 + 1 = k by omega, Nat.mod_self]
            simp only [hnxt]
            rw [(hget i.1 (by omega)).2.2 hi_eq, (hget 0 (by omega)).1 (by omega), hidx0]
            refine bcdcGraph_adj_iff.2 ⟨fun h ↦ hfil_noBase ⟨1, by omega⟩ ⟨m.1, by omega⟩
              (by dsimp; omega) (h.symm ▸ hvert_base ⟨1, by omega⟩),
              nbr ⟨1, by omega⟩, hfil_val _ _ ▸ Sym2.mem_mk_left _ _, hvert_nbr _⟩
  obtain ⟨T, hTverts, hTiso⟩ := exists_cycleSubgraph_of_list (by omega) L hlen hnodup hadj
  refine ⟨T, hTiso, ?_, ?_, ?_⟩
  · rw [hTverts]
    simp only [Set.mem_ofPred_eq, L, List.mem_append, L1, L2, List.mem_map, List.mem_singleton]
    rintro (⟨i, _, hi⟩ | ⟨d, hd, hd_eq⟩ | h)
    · exact hvert_neU i hi
    · exact hfil_noBase m d (hfill'_ne d hd) (hd_eq.symm ▸ hbase_U)
    · exact hfil_noBase ⟨1, by omega⟩ ⟨m.1, by omega⟩ (by dsimp; omega) (h ▸ hbase_U)
  · intro e he; rw [hTverts] at he
    simp only [Set.mem_ofPred_eq, L, List.mem_append, L1, L2, List.mem_map,
      List.mem_singleton] at he
    rcases he with ⟨i, _, rfl⟩ | ⟨d, _, rfl⟩ | rfl
    · exact hvert_wt i
    · exact hfil_wt m d
    · exact hfil_wt ⟨1, by omega⟩ ⟨m.1, by omega⟩
  · intro i hi; rw [hTverts]
    exact List.mem_append_left _ (List.mem_map_of_mem hi)

private theorem exists_leftDetourCycle {n k : ℕ} (hn : 5 ≤ n)
    (m : Fin (n - 1)) (hm : 2 ≤ m.1)
    (idx : List (Fin (n - 1))) (hidx_nodup : idx.Nodup) (hidx_len : 2 ≤ idx.length)
    (hidx0 : idx[0]'(by omega) = ⟨1, by omega⟩)
    (hidxLast : idx[idx.length - 1]'(by omega) = m)
    (fill : List (Fin n)) (hfill_nodup : fill.Nodup)
    (hfill_ne : ∀ d ∈ fill, d.1 ≠ 1 ∧ d.1 ≠ m.1)
    (hk : idx.length + fill.length + 2 = k) :
    ∃ T : (bcdcGraph n).Subgraph,
      Nonempty (T.coe ≃g cycleGraph k) ∧
      baseU n (by omega) ∉ T.verts ∧
      (∀ e ∈ T.verts, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) ∧
      (∀ i ∈ idx, bcdcLeftVert (by omega) i ∈ T.verts) :=
  exists_detourCycle hn (baseV n) (baseVNbr n) (bcdcLeftVert (by omega)) leftFiller
    (bcdcLeftVert_injective (by omega)) (fun h ↦ bcdcLeftVert_adj (by omega) h)
    (bcdcLeftVert_ne_baseU (by omega))
    (fun i ↦ bcdcLeftVert_val (by omega) i ▸ Sym2.mem_mk_left _ _)
    (fun i ↦ bcdcLeftVert_val (by omega) i ▸ Sym2.mem_mk_right _ _)
    (baseU_val n (by omega) ▸ Sym2.mem_mk_left _ _)
    (fun i ↦ ⟨baseV n, bcdcLeftVert_val (by omega) i ▸ Sym2.mem_mk_left _ _, by simp⟩)
    (fun _ _ ↦ rfl) leftFiller_injective (fun _ _ h ↦ baseV_notMem_leftFiller h)
    (fun m' _ ↦ ⟨baseVNbr n m', Sym2.mem_mk_left _ _, by simp⟩)
    m hm (baseVNbr_nbr_one_eq hn hm) (leftFiller_ne_detour_end hn hm)
    idx hidx_nodup hidx_len hidx0 hidxLast fill hfill_nodup hfill_ne hk

private theorem exists_rightDetourCycle {n k : ℕ} (hn : 5 ≤ n)
    (m : Fin (n - 1)) (hm : 2 ≤ m.1)
    (idx : List (Fin (n - 1))) (hidx_nodup : idx.Nodup) (hidx_len : 2 ≤ idx.length)
    (hidx0 : idx[0]'(by omega) = ⟨1, by omega⟩)
    (hidxLast : idx[idx.length - 1]'(by omega) = m)
    (fill : List (Fin n)) (hfill_nodup : fill.Nodup)
    (hfill_ne : ∀ d ∈ fill, d.1 ≠ 1 ∧ d.1 ≠ m.1)
    (hk : idx.length + fill.length + 2 = k) :
    ∃ T : (bcdcGraph n).Subgraph,
      Nonempty (T.coe ≃g cycleGraph k) ∧
      baseU n (by omega) ∉ T.verts ∧
      (∀ e ∈ T.verts, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) ∧
      (∀ i ∈ idx, bcdcRightVert (by omega) i ∈ T.verts) :=
  exists_detourCycle hn (baseW n (by omega)) (baseWNbr n (by omega)) (bcdcRightVert (by omega))
    (rightFiller (by omega))
    (bcdcRightVert_injective (by omega)) (fun h ↦ bcdcRightVert_adj (by omega) h)
    (bcdcRightVert_ne_baseU (by omega))
    (fun i ↦ bcdcRightVert_val (by omega) i ▸ Sym2.mem_mk_left _ _)
    (fun i ↦ bcdcRightVert_val (by omega) i ▸ Sym2.mem_mk_right _ _)
    (baseU_val n (by omega) ▸ Sym2.mem_mk_right _ _)
    (fun i ↦ ⟨baseW n (by omega), bcdcRightVert_val (by omega) i ▸ Sym2.mem_mk_left _ _, by simp⟩)
    (fun _ _ ↦ rfl) (rightFiller_injective (by omega))
    (fun _ _ h ↦ baseW_notMem_rightFiller (by omega) h)
    (fun m' _ ↦ ⟨baseWNbr n (by omega) m', Sym2.mem_mk_left _ _, by simp⟩)
    m hm (baseWNbr_nbr_one_eq hn hm) (rightFiller_ne_detour_end hn hm)
    idx hidx_nodup hidx_len hidx0 hidxLast fill hfill_nodup hfill_ne hk

/-! ### 2. Lemma 4.14 (Upper Bound) and Theorem 4.15 (Exact Value) -/

private theorem exists_ordered_list_of_finset {N : ℕ} (s : Finset (Fin N)) {a b : Fin N}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ (L : List (Fin N)) (hL : 2 ≤ L.length), L.Nodup ∧ L.length = s.card ∧
      (∀ x, x ∈ L ↔ x ∈ s) ∧
      L[0]'(by omega) = a ∧ L[L.length - 1]'(by omega) = b := by
  let s' := (s.erase a).erase b
  let mid := s'.toList
  have hcard : s'.card + 2 = s.card := by
    have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
    have h1 := Finset.card_erase_add_one hb'
    have h2 := Finset.card_erase_add_one ha
    dsimp only [s']; omega
  have hmid_len : mid.length = s'.card := Finset.length_toList s'
  have hmid_mem : ∀ x, x ∈ mid ↔ x ∈ s ∧ x ≠ a ∧ x ≠ b := fun x ↦ by
    simp only [mid, s', Finset.mem_toList, Finset.mem_erase]; tauto
  refine ⟨a :: (mid ++ [b]), by simp, ?_, ?_, ?_, rfl, ?_⟩
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, Finset.nodup_toList s', List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
    · simp only [List.mem_append, List.mem_singleton, hmid_mem]
      rintro (⟨_, hna, _⟩ | rfl)
      · exact hna rfl
      · exact hab rfl
    · rw [List.mem_singleton.1 hy] at hxy
      exact ((hmid_mem x).1 hx).2.2 hxy
  · simp [hmid_len]; omega
  · intro x
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, hmid_mem]
    constructor
    · rintro (rfl | ⟨hxs, _, _⟩ | rfl) <;> assumption
    · intro hxs
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr (Or.inr hxb)
        · exact Or.inr (Or.inl ⟨hxs, hxa, hxb⟩)
  · simp only [List.length_cons, List.length_append, List.length_nil, zero_add, Nat.add_sub_cancel]
    have hpos : (mid ++ [b]).length = mid.length + 1 := by simp
    rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]
    simp

private theorem exists_finset_card_containing {N : ℕ} {a b : Fin N} (hab : a ≠ b)
    {r : ℕ} (hr2 : 2 ≤ r) (hrN : r ≤ N) :
    ∃ s : Finset (Fin N), s.card = r ∧ a ∈ s ∧ b ∈ s := by
  let rest : Finset (Fin N) := (Finset.univ.erase a).erase b
  have hrest : rest.card = N - 2 := by
    have hb' : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, ht_sub, ht_card⟩ :=
    Finset.exists_subset_card_eq (s := rest) (by omega : r - 2 ≤ rest.card)
  have ha_t : a ∉ t := fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 (ht_sub h)).2).1 rfl
  have hb_t : b ∉ t := fun h ↦ (Finset.mem_erase.1 (ht_sub h)).1 rfl
  refine ⟨insert a (insert b t), ?_, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  rw [Finset.card_insert_of_notMem (by simp [hab, ha_t]), Finset.card_insert_of_notMem hb_t,
    ht_card]
  omega

private theorem exists_partition_cycles {n k q : ℕ} (hn : 5 ≤ n) (hk : 3 ≤ k)
    (M : List (Fin (n - 1))) (hMnodup : M.Nodup) (hMlen : M.length = q * k) :
    ∃ F : Set (bcdcGraph n).Subgraph,
      F.encard ≤ ((2 * q : ℕ) : ℕ∞) ∧
      (∀ T ∈ F, Nonempty (T.coe ≃g cycleGraph k)) ∧
      baseU n (by omega) ∉ subgraphSetVerts F ∧
      (∀ e ∈ subgraphSetVerts F, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) ∧
      (∀ i ∈ M, bcdcLeftVert (by omega) i ∈ subgraphSetVerts F ∧
        bcdcRightVert (by omega) i ∈ subgraphSetVerts F) := by
  have hblk : ∀ j : Fin q, ((M.drop (j.1 * k)).take k).length = k ∧
      ((M.drop (j.1 * k)).take k).Nodup := fun j ↦ by
    have hle : j.1 * k + k ≤ q * k := by
      have : j.1 + 1 ≤ q := j.2
      calc j.1 * k + k = (j.1 + 1) * k := by ring
        _ ≤ q * k := Nat.mul_le_mul_right k this
    exact ⟨by simp [hMlen]; omega, hMnodup.drop.take⟩
  have hL : ∀ j : Fin q, ∃ T : (bcdcGraph n).Subgraph,
      Nonempty (T.coe ≃g cycleGraph k) ∧ baseU n (by omega) ∉ T.verts ∧
      (∀ e ∈ T.verts, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) ∧
      (∀ i ∈ (M.drop (j.1 * k)).take k, bcdcLeftVert (by omega) i ∈ T.verts) :=
    fun j ↦ exists_leftCliqueCycle hn hk _ (hblk j).1 (hblk j).2
  have hR : ∀ j : Fin q, ∃ T : (bcdcGraph n).Subgraph,
      Nonempty (T.coe ≃g cycleGraph k) ∧ baseU n (by omega) ∉ T.verts ∧
      (∀ e ∈ T.verts, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) ∧
      (∀ i ∈ (M.drop (j.1 * k)).take k, bcdcRightVert (by omega) i ∈ T.verts) :=
    fun j ↦ exists_rightCliqueCycle hn hk _ (hblk j).1 (hblk j).2
  let fL : Fin q → (bcdcGraph n).Subgraph := fun j ↦ (hL j).choose
  let fR : Fin q → (bcdcGraph n).Subgraph := fun j ↦ (hR j).choose
  refine ⟨Set.range fL ∪ Set.range fR, ?_, ?_, ?_, ?_, ?_⟩
  · have hrg : ∀ f : Fin q → (bcdcGraph n).Subgraph, (Set.range f).encard ≤ (q : ℕ∞) := fun f ↦
      calc (Set.range f).encard ≤ (Set.univ : Set (Fin q)).encard := by
            rw [← Set.image_univ]; exact Set.encard_image_le _ _
        _ = (q : ℕ∞) := by simp
    calc (Set.range fL ∪ Set.range fR).encard
        ≤ (Set.range fL).encard + (Set.range fR).encard := Set.encard_union_le _ _
      _ ≤ (q : ℕ∞) + (q : ℕ∞) := add_le_add (hrg fL) (hrg fR)
      _ = ((2 * q : ℕ) : ℕ∞) := by rw [two_mul, Nat.cast_add]
  · rintro T (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (hL j).choose_spec.1
    · exact (hR j).choose_spec.1
  · intro hmem; obtain ⟨T, hTF, huT⟩ := mem_subgraphSetVerts.1 hmem
    rcases hTF with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (hL j).choose_spec.2.1 huT
    · exact (hR j).choose_spec.2.1 huT
  · intro e he; obtain ⟨T, hTF, heT⟩ := mem_subgraphSetVerts.1 he
    rcases hTF with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (hL j).choose_spec.2.2.1 e heT
    · exact (hR j).choose_spec.2.2.1 e heT
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hi
    have hp_lt : p < q * k := hMlen ▸ hp
    let j : Fin q := ⟨p / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp_lt)⟩
    have hmem_blk : M[p] ∈ (M.drop (j.1 * k)).take k := by
      have hidx : p % k < ((M.drop (j.1 * k)).take k).length := by
        rw [(hblk j).1]; exact Nat.mod_lt p (by omega)
      have heq : ((M.drop (j.1 * k)).take k)[p % k]'hidx = M[p] := by
        rw [List.getElem_take, List.getElem_drop]
        congr 1; dsimp only [j]; have := Nat.div_add_mod p k; rw [mul_comm] at this; omega
      rw [← heq]; exact List.getElem_mem _
    exact ⟨mem_subgraphSetVerts.2 ⟨fL j, Or.inl ⟨j, rfl⟩, (hL j).choose_spec.2.2.2 _ hmem_blk⟩,
      mem_subgraphSetVerts.2 ⟨fR j, Or.inr ⟨j, rfl⟩, (hR j).choose_spec.2.2.2 _ hmem_blk⟩⟩

private theorem structureConnectivity_cycle_le_of_cover {n k : ℕ} (hn : 5 ≤ n)
    {F : Set (bcdcGraph n).Subgraph} {B : ℕ∞} (hcard : F.encard ≤ B)
    (hiso : ∀ T ∈ F, Nonempty (T.coe ≃g cycleGraph k))
    (hnoU : baseU n (by omega) ∉ subgraphSetVerts F)
    (hwt : ∀ e ∈ subgraphSetVerts F, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2)
    (hcovL : ∀ i : Fin (n - 1), bcdcLeftVert (by omega) i ∈ subgraphSetVerts F)
    (hcovR : ∀ i : Fin (n - 1), bcdcRightVert (by omega) i ∈ subgraphSetVerts F) :
    (bcdcGraph n).structureConnectivity (cycleGraph k) ≤ B := by
  have hcov : (bcdcGraph n).neighborSet (baseU n (by omega)) ⊆ subgraphSetVerts F := by
    intro e he
    rcases (mem_neighborSet_baseU_iff (by omega) e).1 he with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hcovL i
    · exact hcovR i
  have htop := topEdge_notMem_of_weight_le_two (by omega) hwt
  exact (structureConnectivity_le_encard ((isStructureCut_iff _ _ _).2
    ⟨isSubgraphCut_of_neighborSet_subset_of_compl hnoU hcov htop.1 htop.2, hiso⟩)).trans hcard

/-- Upper bound on the $C_k$-structure connectivity of $B_n$ for `5 ≤ n` and `6 ≤ k ≤ 2 * n`. -/
theorem structureConnectivity_bcdcGraph_cycle_le {n k : ℕ}
    (hn : 5 ≤ n) (hk1 : 6 ≤ k) (hk2 : k ≤ 2 * n) :
    (bcdcGraph n).structureConnectivity (cycleGraph k) ≤
      if (6 ≤ k ∧ k ≤ n - 1 ∧ 1 ≤ (n - 1) % k ∧ (n - 1) % k ≤ k / 2 - 1) ∨ k = 2 * n
        then ((2 * ((n - 1 + k - 1) / k) - 1 : ℕ) : ℕ∞)
        else if k = n then 3
        else ((2 * ((n - 1 + k - 1) / k) : ℕ) : ℕ∞) := by
  let q := (n - 1) / k
  let r := (n - 1) % k
  have hdiv : n - 1 = k * q + r := (Nat.div_add_mod (n - 1) k).symm
  have hr_lt : r < k := Nat.mod_lt (n - 1) (by omega)
  have hceil_zero : r = 0 → (n - 1 + k - 1) / k = q := fun hr0 ↦ by
    have h1 : n - 1 + k - 1 = k * q + (k - 1) := by omega
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hceil_pos : 1 ≤ r → (n - 1 + k - 1) / k = q + 1 := fun hr1 ↦ by
    have h1 : n - 1 + k - 1 = k * (q + 1) + (r - 1) := by rw [Nat.mul_add, mul_one]; omega
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have h1neL : (⟨1, by omega⟩ : Fin (n - 1)) ≠ ⟨n - 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have h1neL_n : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  split_ifs with h1 h2
  · rcases h1 with ⟨_, hkn, hr1, hrhalf⟩ | hk2n
    · rw [hceil_pos hr1]
      have hq1 : 1 ≤ q := Nat.div_pos hkn (by omega)
      by_cases hr_eq1 : r = 1
      · let M := (Finset.univ.erase (⟨n - 2, by omega⟩ : Fin (n - 1))).toList
        have hMlen : M.length = q * k := by
          rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, mul_comm]
          omega
        obtain ⟨F₀, hF₀c, hF₀iso, hF₀noU, hF₀wt, hF₀cov⟩ :=
          exists_partition_cycles (k := k) (q := q) hn (by omega) M (Finset.nodup_toList _) hMlen
        obtain ⟨sL, hsL_card, hsL_last, hsL_one⟩ :=
          exists_finset_card_containing h1neL.symm (r := k - 4) (by omega) (by omega)
        obtain ⟨Lidx, hL2, hLnodup, hLlen, hLmem, hL0, hLlast⟩ :=
          exists_ordered_list_of_finset sL hsL_last hsL_one h1neL.symm
        let Ridx : List (Fin (n - 1)) := [⟨1, by omega⟩, ⟨n - 2, by omega⟩]
        have hRnodup : Ridx.Nodup := by simp [Ridx, h1neL]
        obtain ⟨T, hTiso, hTnoU, hTwt, hTR, hTL⟩ := exists_bridgeCycle (k := k) hn Ridx Lidx
          hRnodup hLnodup (by simp [Ridx]) hL2 rfl rfl hL0 hLlast (by simp [Ridx]; omega)
        refine structureConnectivity_cycle_le_of_cover hn (F := insert T F₀) ?_ ?_ ?_ ?_ ?_ ?_
        · calc (insert T F₀).encard ≤ F₀.encard + 1 := Set.encard_insert_le _ _
            _ ≤ ((2 * q : ℕ) : ℕ∞) + 1 := add_le_add hF₀c le_rfl
            _ = ((2 * (q + 1) - 1 : ℕ) : ℕ∞) := by norm_cast
        · rintro S (rfl | hS); exacts [hTiso, hF₀iso S hS]
        · rw [subgraphSetVerts_insert]; rintro (h | h); exacts [hTnoU h, hF₀noU h]
        · intro e he; rw [subgraphSetVerts_insert] at he
          rcases he with h | h; exacts [hTwt e h, hF₀wt e h]
        · intro i; rw [subgraphSetVerts_insert]
          by_cases hi : i = ⟨n - 2, by omega⟩
          · exact Or.inl (hTL i ((hLmem i).2 (hi ▸ hsL_last)))
          · exact Or.inr (hF₀cov i (Finset.mem_toList.2 (Finset.mem_erase.2
              ⟨hi, Finset.mem_univ _⟩))).1
        · intro i; rw [subgraphSetVerts_insert]
          by_cases hi : i = ⟨n - 2, by omega⟩
          · exact Or.inl (hTR i (by simp [Ridx, hi]))
          · exact Or.inr (hF₀cov i (Finset.mem_toList.2 (Finset.mem_erase.2
              ⟨hi, Finset.mem_univ _⟩))).2
      · obtain ⟨sR, hsR_card, hsR_one, hsR_last⟩ :=
          exists_finset_card_containing h1neL (r := r) (by omega) (by omega)
        let sM := Finset.univ \ sR
        have hsM_card : sM.card = q * k := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            hsR_card, mul_comm]
          omega
        obtain ⟨F₀, hF₀c, hF₀iso, hF₀noU, hF₀wt, hF₀cov⟩ :=
          exists_partition_cycles (k := k) (q := q) hn (by omega) sM.toList (Finset.nodup_toList _)
            (by rw [Finset.length_toList, hsM_card])
        obtain ⟨sExt, hsExt_sub, hsExt_card⟩ := Finset.exists_subset_card_eq (s := sM)
          (show k - 2 * r - 2 ≤ sM.card by
            have := Nat.le_mul_of_pos_left k hq1; rw [hsM_card]; omega)
        have hdisj : Disjoint sR sExt :=
          Finset.disjoint_of_subset_right hsExt_sub disjoint_sdiff_self_right
        let sL := sR ∪ sExt
        have hsL_card : sL.card = k - r - 2 := by
          rw [Finset.card_union_of_disjoint hdisj, hsR_card, hsExt_card]; omega
        obtain ⟨Ridx, hR2, hRnodup, hRlen, hRmem, hR0, hRlast⟩ :=
          exists_ordered_list_of_finset sR hsR_one hsR_last h1neL
        obtain ⟨Lidx, hL2, hLnodup, hLlen, hLmem, hL0, hLlast⟩ :=
          exists_ordered_list_of_finset sL (Finset.mem_union_left _ hsR_last)
            (Finset.mem_union_left _ hsR_one) h1neL.symm
        obtain ⟨T, hTiso, hTnoU, hTwt, hTR, hTL⟩ := exists_bridgeCycle (k := k) hn Ridx Lidx
          hRnodup hLnodup hR2 hL2 hR0 hRlast hL0 hLlast (by omega)
        refine structureConnectivity_cycle_le_of_cover hn (F := insert T F₀) ?_ ?_ ?_ ?_ ?_ ?_
        · calc (insert T F₀).encard ≤ F₀.encard + 1 := Set.encard_insert_le _ _
            _ ≤ ((2 * q : ℕ) : ℕ∞) + 1 := add_le_add hF₀c le_rfl
            _ = ((2 * (q + 1) - 1 : ℕ) : ℕ∞) := by norm_cast
        · rintro S (rfl | hS); exacts [hTiso, hF₀iso S hS]
        · rw [subgraphSetVerts_insert]; rintro (h | h); exacts [hTnoU h, hF₀noU h]
        · intro e he; rw [subgraphSetVerts_insert] at he
          rcases he with h | h; exacts [hTwt e h, hF₀wt e h]
        · intro i; rw [subgraphSetVerts_insert]
          by_cases hi : i ∈ sR
          · exact Or.inl (hTL i ((hLmem i).2 (Finset.mem_union_left _ hi)))
          · exact Or.inr (hF₀cov i (Finset.mem_toList.2 (Finset.mem_sdiff.2
              ⟨Finset.mem_univ _, hi⟩))).1
        · intro i; rw [subgraphSetVerts_insert]
          by_cases hi : i ∈ sR
          · exact Or.inl (hTR i ((hRmem i).2 hi))
          · exact Or.inr (hF₀cov i (Finset.mem_toList.2 (Finset.mem_sdiff.2
              ⟨Finset.mem_univ _, hi⟩))).2
    · subst hk2n
      have hceil1 : (n - 1 + 2 * n - 1) / (2 * n) = 1 := by
        rw [show n - 1 + 2 * n - 1 = 2 * n * 1 + (n - 2) by omega,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      rw [hceil1]
      obtain ⟨Ridx, hR2, hRnodup, hRlen, hRmem, hR0, hRlast⟩ := exists_ordered_list_of_finset
        (Finset.univ : Finset (Fin (n - 1))) (Finset.mem_univ _) (Finset.mem_univ _) h1neL
      obtain ⟨Lidx, hL2, hLnodup, hLlen, hLmem, hL0, hLlast⟩ := exists_ordered_list_of_finset
        (Finset.univ : Finset (Fin (n - 1))) (Finset.mem_univ _) (Finset.mem_univ _) h1neL.symm
      simp only [Finset.card_univ, Fintype.card_fin] at hRlen hLlen
      obtain ⟨T, hTiso, hTnoU, hTwt, hTR, hTL⟩ := exists_bridgeCycle (k := 2 * n) hn Ridx Lidx
        hRnodup hLnodup hR2 hL2 hR0 hRlast hL0 hLlast (by omega)
      refine structureConnectivity_cycle_le_of_cover hn (F := {T}) (by simp)
        (fun S hS ↦ by rcases hS with rfl; exact hTiso)
        (by rw [subgraphSetVerts_singleton]; exact hTnoU)
        (by rw [subgraphSetVerts_singleton]; exact hTwt)
        (fun i ↦ by rw [subgraphSetVerts_singleton]; exact hTL i ((hLmem i).2 (Finset.mem_univ _)))
        (fun i ↦ by rw [subgraphSetVerts_singleton]; exact hTR i ((hRmem i).2 (Finset.mem_univ _)))
  · have hkn_eq : k = n := h2
    have hn6 : 6 ≤ n := by omega
    have h1ne3 : (⟨1, by omega⟩ : Fin (n - 1)) ≠ ⟨n - 3, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    let s₁ : Finset (Fin (n - 1)) := Finset.univ.erase ⟨n - 2, by omega⟩
    have hs₁_card : s₁.card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have h1s₁ : ⟨1, by omega⟩ ∈ s₁ := Finset.mem_erase.2 ⟨h1neL, Finset.mem_univ _⟩
    have h3s₁ : ⟨n - 3, by omega⟩ ∈ s₁ := Finset.mem_erase.2 ⟨fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    obtain ⟨idx₁, h12, h1nodup, h1len, h1mem, h10, h1last⟩ :=
      exists_ordered_list_of_finset s₁ h1s₁ h3s₁ h1ne3
    obtain ⟨T₁, hT₁iso, hT₁noU, hT₁wt, hT₁cov⟩ := exists_leftDetourCycle (k := k) hn
      ⟨n - 3, by omega⟩ (by dsimp; omega) idx₁ h1nodup h12 h10 h1last [] List.nodup_nil
      (fun _ h ↦ (List.not_mem_nil h).elim) (by simp; omega)
    obtain ⟨T₂, hT₂iso, hT₂noU, hT₂wt, hT₂cov⟩ := exists_rightDetourCycle (k := k) hn
      ⟨n - 3, by omega⟩ (by dsimp; omega) idx₁ h1nodup h12 h10 h1last [] List.nodup_nil
      (fun _ h ↦ (List.not_mem_nil h).elim) (by simp; omega)
    obtain ⟨s₃, hs₃_card, hs₃_last, hs₃_one⟩ :=
      exists_finset_card_containing h1neL.symm (r := n - 4) (by omega) (by omega)
    obtain ⟨Lidx, hL2, hLnodup, hLlen, hLmem, hL0, hLlast⟩ :=
      exists_ordered_list_of_finset s₃ hs₃_last hs₃_one h1neL.symm
    let Ridx : List (Fin (n - 1)) := [⟨1, by omega⟩, ⟨n - 2, by omega⟩]
    obtain ⟨T₃, hT₃iso, hT₃noU, hT₃wt, hT₃R, hT₃L⟩ := exists_bridgeCycle (k := k) hn Ridx Lidx
      (by simp [Ridx, h1neL]) hLnodup (by simp [Ridx]) hL2 rfl rfl hL0 hLlast
      (by simp [Ridx]; omega)
    refine structureConnectivity_cycle_le_of_cover hn (F := {T₁, T₂, T₃}) ?_ ?_ ?_ ?_ ?_ ?_
    · calc ({T₁, T₂, T₃} : Set _).encard ≤ ({T₂, T₃} : Set _).encard + 1 := Set.encard_insert_le _ _
        _ ≤ (({T₃} : Set _).encard + 1) + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
        _ = 3 := by rw [Set.encard_singleton]; norm_num
    · rintro S (rfl | rfl | rfl); exacts [hT₁iso, hT₂iso, hT₃iso]
    · simp only [subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union]
      rintro (h | h | h); exacts [hT₁noU h, hT₂noU h, hT₃noU h]
    · intro e he
      simp only [subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union] at he
      rcases he with h | h | h; exacts [hT₁wt e h, hT₂wt e h, hT₃wt e h]
    · intro i
      simp only [subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union]
      by_cases hi : i = ⟨n - 2, by omega⟩
      · exact Or.inr (Or.inr (hT₃L i ((hLmem i).2 (hi ▸ hs₃_last))))
      · exact Or.inl (hT₁cov i ((h1mem i).2 (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)))
    · intro i
      simp only [subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union]
      by_cases hi : i = ⟨n - 2, by omega⟩
      · exact Or.inr (Or.inr (hT₃R i (by simp [Ridx, hi])))
      · exact Or.inr (Or.inl (hT₂cov i ((h1mem i).2 (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩))))
  · by_cases hkn : k ≤ n - 1
    · by_cases hr0 : r = 0
      · rw [hceil_zero hr0]
        let M := (Finset.univ : Finset (Fin (n - 1))).toList
        have hMlen : M.length = q * k := by
          rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin, mul_comm]; omega
        obtain ⟨F₀, hF₀c, hF₀iso, hF₀noU, hF₀wt, hF₀cov⟩ :=
          exists_partition_cycles (k := k) (q := q) hn (by omega) M (Finset.nodup_toList _) hMlen
        exact structureConnectivity_cycle_le_of_cover hn hF₀c hF₀iso hF₀noU hF₀wt
          (fun i ↦ (hF₀cov i (Finset.mem_toList.2 (Finset.mem_univ _))).1)
          (fun i ↦ (hF₀cov i (Finset.mem_toList.2 (Finset.mem_univ _))).2)
      · have hr1 : 1 ≤ r := by omega
        have hrhalf : k / 2 ≤ r := by
          by_contra hlt; exact h1 (Or.inl ⟨hk1, hkn, hr1, by omega⟩)
        rw [hceil_pos hr1]
        by_cases hr_last : r = k - 1
        · obtain ⟨sR, _, hsR_card⟩ := Finset.exists_subset_card_eq
            (s := (Finset.univ : Finset (Fin (n - 1)))) (by simp; omega : r ≤ (Finset.univ).card)
          let sM := Finset.univ \ sR
          have hsM_card : sM.card = q * k := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              hsR_card, mul_comm]
            omega
          have hq1 : 1 ≤ q := Nat.div_pos hkn (by omega)
          obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (show 0 < sM.card by
            have := Nat.le_mul_of_pos_left k hq1; rw [hsM_card]; omega)
          have hx₀_not : x₀ ∉ sR := (Finset.mem_sdiff.1 hx₀).2
          let sC := insert x₀ sR
          have hsC_len : sC.toList.length = k := by
            rw [Finset.length_toList, Finset.card_insert_of_notMem hx₀_not, hsR_card]; omega
          obtain ⟨F₀, hF₀c, hF₀iso, hF₀noU, hF₀wt, hF₀cov⟩ :=
            exists_partition_cycles (k := k) (q := q) hn (by omega) sM.toList
              (Finset.nodup_toList _) (by rw [Finset.length_toList, hsM_card])
          obtain ⟨TL, hTLiso, hTLnoU, hTLwt, hTLcov⟩ :=
            exists_leftCliqueCycle (k := k) hn (by omega) sC.toList hsC_len (Finset.nodup_toList _)
          obtain ⟨TR, hTRiso, hTRnoU, hTRwt, hTRcov⟩ :=
            exists_rightCliqueCycle (k := k) hn (by omega) sC.toList hsC_len (Finset.nodup_toList _)
          refine structureConnectivity_cycle_le_of_cover hn (F := insert TL (insert TR F₀))
            ?_ ?_ ?_ ?_ ?_ ?_
          · calc (insert TL (insert TR F₀)).encard
                ≤ (insert TR F₀).encard + 1 := Set.encard_insert_le _ _
              _ ≤ (F₀.encard + 1) + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
              _ ≤ (((2 * q : ℕ) : ℕ∞) + 1) + 1 := add_le_add (add_le_add hF₀c le_rfl) le_rfl
              _ = ((2 * (q + 1) : ℕ) : ℕ∞) := by norm_cast
          · rintro S (rfl | rfl | hS); exacts [hTLiso, hTRiso, hF₀iso S hS]
          · simp only [subgraphSetVerts_insert, Set.mem_union]
            rintro (h | h | h); exacts [hTLnoU h, hTRnoU h, hF₀noU h]
          · intro e he; simp only [subgraphSetVerts_insert, Set.mem_union] at he
            rcases he with h | h | h; exacts [hTLwt e h, hTRwt e h, hF₀wt e h]
          · intro i; simp only [subgraphSetVerts_insert, Set.mem_union]
            by_cases hi : i ∈ sR
            · exact Or.inl (hTLcov i (Finset.mem_toList.2 (Finset.mem_insert_of_mem hi)))
            · exact Or.inr (Or.inr (hF₀cov i (Finset.mem_toList.2
                (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩))).1)
          · intro i; simp only [subgraphSetVerts_insert, Set.mem_union]
            by_cases hi : i ∈ sR
            · exact Or.inr (Or.inl (hTRcov i (Finset.mem_toList.2 (Finset.mem_insert_of_mem hi))))
            · exact Or.inr (Or.inr (hF₀cov i (Finset.mem_toList.2
                (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩))).2)
        · obtain ⟨sR, hsR_card, hsR_one, hsR_last⟩ :=
            exists_finset_card_containing h1neL (r := r) (by omega) (by omega)
          let sM := Finset.univ \ sR
          have hsM_card : sM.card = q * k := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              hsR_card, mul_comm]
            omega
          obtain ⟨F₀, hF₀c, hF₀iso, hF₀noU, hF₀wt, hF₀cov⟩ :=
            exists_partition_cycles (k := k) (q := q) hn (by omega) sM.toList
              (Finset.nodup_toList _) (by rw [Finset.length_toList, hsM_card])
          obtain ⟨idx, hidx2, hidx_nodup, hidx_len, hidx_mem, hidx0, hidxLast⟩ :=
            exists_ordered_list_of_finset sR hsR_one hsR_last h1neL
          let sFillAll : Finset (Fin n) := (Finset.univ.erase ⟨1, by omega⟩).erase ⟨n - 2, by omega⟩
          have hsFillAll : sFillAll.card = n - 2 := by
            have hb : (⟨n - 2, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨1, by omega⟩ :=
              Finset.mem_erase.2 ⟨h1neL_n.symm, Finset.mem_univ _⟩
            rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨sFill, hsFill_sub, hsFill_card⟩ :=
            Finset.exists_subset_card_eq (s := sFillAll) (by omega : k - r - 2 ≤ sFillAll.card)
          have hfill_ne : ∀ d ∈ sFill.toList, d.1 ≠ 1 ∧ d.1 ≠ n - 2 := fun d hd ↦ by
            have h1' := hsFill_sub (Finset.mem_toList.1 hd)
            have hneL := (Finset.mem_erase.1 h1').1
            have hne1 := (Finset.mem_erase.1 (Finset.mem_erase.1 h1').2).1
            exact ⟨fun h ↦ hne1 (Fin.ext h), fun h ↦ hneL (Fin.ext h)⟩
          obtain ⟨TL, hTLiso, hTLnoU, hTLwt, hTLcov⟩ := exists_leftDetourCycle (k := k) hn
            ⟨n - 2, by omega⟩ (by dsimp; omega) idx hidx_nodup hidx2 hidx0 hidxLast
            sFill.toList (Finset.nodup_toList _) hfill_ne
            (by rw [Finset.length_toList, hsFill_card]; omega)
          obtain ⟨TR, hTRiso, hTRnoU, hTRwt, hTRcov⟩ := exists_rightDetourCycle (k := k) hn
            ⟨n - 2, by omega⟩ (by dsimp; omega) idx hidx_nodup hidx2 hidx0 hidxLast
            sFill.toList (Finset.nodup_toList _) hfill_ne
            (by rw [Finset.length_toList, hsFill_card]; omega)
          refine structureConnectivity_cycle_le_of_cover hn (F := insert TL (insert TR F₀))
            ?_ ?_ ?_ ?_ ?_ ?_
          · calc (insert TL (insert TR F₀)).encard
                ≤ (insert TR F₀).encard + 1 := Set.encard_insert_le _ _
              _ ≤ (F₀.encard + 1) + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
              _ ≤ (((2 * q : ℕ) : ℕ∞) + 1) + 1 := add_le_add (add_le_add hF₀c le_rfl) le_rfl
              _ = ((2 * (q + 1) : ℕ) : ℕ∞) := by norm_cast
          · rintro S (rfl | rfl | hS); exacts [hTLiso, hTRiso, hF₀iso S hS]
          · simp only [subgraphSetVerts_insert, Set.mem_union]
            rintro (h | h | h); exacts [hTLnoU h, hTRnoU h, hF₀noU h]
          · intro e he; simp only [subgraphSetVerts_insert, Set.mem_union] at he
            rcases he with h | h | h; exacts [hTLwt e h, hTRwt e h, hF₀wt e h]
          · intro i; simp only [subgraphSetVerts_insert, Set.mem_union]
            by_cases hi : i ∈ sR
            · exact Or.inl (hTLcov i ((hidx_mem i).2 hi))
            · exact Or.inr (Or.inr (hF₀cov i (Finset.mem_toList.2
                (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩))).1)
          · intro i; simp only [subgraphSetVerts_insert, Set.mem_union]
            by_cases hi : i ∈ sR
            · exact Or.inr (Or.inl (hTRcov i ((hidx_mem i).2 hi)))
            · exact Or.inr (Or.inr (hF₀cov i (Finset.mem_toList.2
                (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩))).2)
    · have hkne : k ≠ 2 * n := fun h ↦ h1 (Or.inr h)
      have hceil1 : (n - 1 + k - 1) / k = 1 := by
        rw [show n - 1 + k - 1 = k * 1 + (n - 2) by omega,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      rw [hceil1]
      obtain ⟨idx, hidx2, hidx_nodup, hidx_len, hidx_mem, hidx0, hidxLast⟩ :=
        exists_ordered_list_of_finset (Finset.univ : Finset (Fin (n - 1)))
          (Finset.mem_univ _) (Finset.mem_univ _) h1neL
      simp only [Finset.card_univ, Fintype.card_fin] at hidx_len
      let sFillAll : Finset (Fin n) := (Finset.univ.erase ⟨1, by omega⟩).erase ⟨n - 2, by omega⟩
      have hsFillAll : sFillAll.card = n - 2 := by
        have hb : (⟨n - 2, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨1, by omega⟩ :=
          Finset.mem_erase.2 ⟨h1neL_n.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨sFill, hsFill_sub, hsFill_card⟩ :=
        Finset.exists_subset_card_eq (s := sFillAll) (by omega : k - n - 1 ≤ sFillAll.card)
      have hfill_ne : ∀ d ∈ sFill.toList, d.1 ≠ 1 ∧ d.1 ≠ n - 2 := fun d hd ↦ by
        have h1' := hsFill_sub (Finset.mem_toList.1 hd)
        have hneL := (Finset.mem_erase.1 h1').1
        have hne1 := (Finset.mem_erase.1 (Finset.mem_erase.1 h1').2).1
        exact ⟨fun h ↦ hne1 (Fin.ext h), fun h ↦ hneL (Fin.ext h)⟩
      obtain ⟨TL, hTLiso, hTLnoU, hTLwt, hTLcov⟩ := exists_leftDetourCycle (k := k) hn
        ⟨n - 2, by omega⟩ (by dsimp; omega) idx hidx_nodup hidx2 hidx0 hidxLast
        sFill.toList (Finset.nodup_toList _) hfill_ne
        (by rw [Finset.length_toList, hsFill_card]; omega)
      obtain ⟨TR, hTRiso, hTRnoU, hTRwt, hTRcov⟩ := exists_rightDetourCycle (k := k) hn
        ⟨n - 2, by omega⟩ (by dsimp; omega) idx hidx_nodup hidx2 hidx0 hidxLast
        sFill.toList (Finset.nodup_toList _) hfill_ne
        (by rw [Finset.length_toList, hsFill_card]; omega)
      refine structureConnectivity_cycle_le_of_cover hn (F := {TL, TR}) ?_ ?_ ?_ ?_ ?_ ?_
      · calc ({TL, TR} : Set _).encard ≤ ({TR} : Set _).encard + 1 := Set.encard_insert_le _ _
          _ = 2 := by rw [Set.encard_singleton]; norm_num
      · rintro S (rfl | rfl); exacts [hTLiso, hTRiso]
      · simp only [subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union]
        rintro (h | h); exacts [hTLnoU h, hTRnoU h]
      · intro e he; simp only [subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union]
          at he
        rcases he with h | h; exacts [hTLwt e h, hTRwt e h]
      · intro i; simp only [subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union]
        exact Or.inl (hTLcov i ((hidx_mem i).2 (Finset.mem_univ _)))
      · intro i; simp only [subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union]
        exact Or.inr (hTRcov i ((hidx_mem i).2 (Finset.mem_univ _)))

/-- Exact $C_k$-structure connectivity of $B_n$ for `5 ≤ n` and `6 ≤ k ≤ 2 * n`. -/
theorem structureConnectivity_bcdcGraph_cycle_eq {n k : ℕ}
    (hn : 5 ≤ n) (hk1 : 6 ≤ k) (hk2 : k ≤ 2 * n) :
    (bcdcGraph n).structureConnectivity (cycleGraph k) =
      if (6 ≤ k ∧ k ≤ n - 1 ∧ 1 ≤ (n - 1) % k ∧ (n - 1) % k ≤ k / 2 - 1) ∨ k = 2 * n
        then ((2 * ((n - 1 + k - 1) / k) - 1 : ℕ) : ℕ∞)
        else if k = n then 3
        else ((2 * ((n - 1 + k - 1) / k) : ℕ) : ℕ∞) := by
  have hge := structureConnectivity_bcdcGraph_cycle_ge hn (by omega : 3 ≤ k) hk2
  have hcond :
      ((3 ≤ k ∧ k ≤ n - 1 ∧ 1 ≤ (n - 1) % k ∧ (n - 1) % k ≤ k / 2 - 1) ∨ k = 2 * n) ↔
      ((6 ≤ k ∧ k ≤ n - 1 ∧ 1 ≤ (n - 1) % k ∧ (n - 1) % k ≤ k / 2 - 1) ∨ k = 2 * n) := by
    constructor <;> rintro (⟨_, h2, h3, h4⟩ | h)
    · exact Or.inl ⟨hk1, h2, h3, h4⟩
    · exact Or.inr h
    · exact Or.inl ⟨by omega, h2, h3, h4⟩
    · exact Or.inr h
  simp only [hcond] at hge
  exact le_antisymm (structureConnectivity_bcdcGraph_cycle_le hn hk1 hk2) hge

end Papers.arxiv_2212_13003
