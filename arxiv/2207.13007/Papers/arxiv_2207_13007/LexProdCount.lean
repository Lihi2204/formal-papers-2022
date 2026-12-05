module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Y. Chan, K. Morgan, J. Ugon, "Exact
   Counts of $C_{4}$s in Blow-Up Graphs", arXiv:2207.13007 (v1), https://arxiv.org/abs/2207.13007.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13007.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Induced 4-Cycle Decomposition in Graph Compositions

This file proves the general exact decomposition formula `inducedCycleFourCount_lexProd` for the
number of unlabeled induced $4$-cycles (`cycleGraph 4`) in the lexicographic product
(graph composition) `G.lexProd H` of any two finite simple graphs `G` and `H`:
$$T(G[H]) = |V| \cdot T(H) + T(G) \cdot |W|^4
  + P_3(G) \cdot m^c(H) \cdot |W|^2 + |E(G)| \cdot m^c(H)^2.$$

Every induced $C_4$ vertex subset `S : Finset (V × W)` in `G.lexProd H` has cardinality `4`, and
partitioning by `(S.image Prod.fst).card ∈ {1, 4, 3, 2}` yields four disjoint regimes:
1. `(S.image Prod.fst).card = 1`: `S = {v} ×ˢ T` lies inside a single `H`-fiber over `v : V` and
   `T` induces `C_4` in `H`, contributing `|V| * T(H)`.
2. `(S.image Prod.fst).card = 4`: `A := S.image Prod.fst` induces `C_4` in `G` and `S` is the
   graph of a section `↥A → W`, contributing `T(G) * |W| ^ 4`.
3. `(S.image Prod.fst).card = 3`: `P := S.image Prod.fst` induces `P_3` (`pathGraph 3`) in `G`
   with a unique degree-`2` center `v₀ ∈ P`, the fiber over `v₀` is a non-edge of `H`, and the
   fibers over `P.erase v₀` choose one vertex in `W` each, contributing `P_3(G) * m^c(H) * |W| ^ 2`.
4. `(S.image Prod.fst).card = 2`: `S.image Prod.fst` is the endpoint pair of an edge
   `e ∈ G.edgeFinset` and each fiber over `v ∈ e` is a non-edge of `H`, contributing
   `|E(G)| * m^c(H) ^ 2`.

All results in this module rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_13007.inducedCycleFourCount_lexProd`: exact count of unlabeled induced
  $4$-cycles in `G.lexProd H`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.13007v1`):
- Section 3 (`Exact Counts`, lines 234–360 and 501–540): the blob-by-blob decomposition of
  induced $C_4$ subgraphs across `1`, `4`, `3`, and `2` fibers of $G[H]$, proved here uniformly
  for arbitrary finite simple graphs `G` and `H`.
-/

namespace Papers.arxiv_2207_13007

open SimpleGraph Finset

section Helpers

variable {U V W : Type*}

/-! ### Finite pattern lemmas for `cycleGraph 4` and `pathGraph 3` -/

private lemma cycleGraph4_adj_iff_mod_two (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔ i.val % 2 ≠ j.val % 2 := by decide +revert

private lemma cycleGraph4_ne_adj_iff_of_adj {i j k : Fin 4}
    (hij : (cycleGraph 4).Adj i j) (hki : k ≠ i) (hkj : k ≠ j) :
    ¬ ((cycleGraph 4).Adj i k ↔ (cycleGraph 4).Adj j k) := by decide +revert

private def cycleGraph4ShiftIso : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := Equiv.addRight (1 : Fin 4)
  map_rel_iff' := by intro a b; revert a b; decide

private lemma pathGraph3_center_adj (j : Fin 3) (hj : j ≠ 1) :
    (pathGraph 3).Adj 1 j := by decide +revert

private lemma pathGraph3_eq_one_of_forall_adj {i : Fin 3}
    (h : ∀ j : Fin 3, j ≠ i → (pathGraph 3).Adj i j) : i = 1 := by revert i; decide

private lemma nonempty_iso_cycleGraph_four_of_quadruple
    {K : SimpleGraph U} {S : Finset U} {p₀ p₁ p₂ p₃ : U}
    (hS : ∀ x, x ∈ S ↔ x = p₀ ∨ x = p₁ ∨ x = p₂ ∨ x = p₃)
    (h02_ne : p₀ ≠ p₂) (h13_ne : p₁ ≠ p₃) (h02 : ¬ K.Adj p₀ p₂) (h13 : ¬ K.Adj p₁ p₃)
    (h01 : K.Adj p₀ p₁) (h12 : K.Adj p₁ p₂) (h23 : K.Adj p₂ p₃) (h30 : K.Adj p₃ p₀) :
    Nonempty (cycleGraph 4 ≃g K.induce (S : Set U)) := by
  let f : Fin 4 → (S : Set U) :=
    ![⟨p₀, (hS p₀).mpr (Or.inl rfl)⟩, ⟨p₁, (hS p₁).mpr (Or.inr (Or.inl rfl))⟩,
      ⟨p₂, (hS p₂).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩,
      ⟨p₃, (hS p₃).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩]
  have hinj : Function.Injective f := fun a b hab ↦ by
    have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hval <;>
      first
      | rfl | exact absurd hval h01.ne | exact absurd hval.symm h01.ne
      | exact absurd hval h12.ne | exact absurd hval.symm h12.ne
      | exact absurd hval h23.ne | exact absurd hval.symm h23.ne
      | exact absurd hval h30.ne | exact absurd hval.symm h30.ne
      | exact absurd hval h02_ne | exact absurd hval.symm h02_ne
      | exact absurd hval h13_ne | exact absurd hval.symm h13_ne
  have hsurj : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
    rcases (hS x).mp hx with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  refine ⟨{ toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  change K.Adj (f a).1 (f b).1 ↔ (cycleGraph 4).Adj a b
  rw [cycleGraph4_adj_iff_mod_two]
  fin_cases a <;> fin_cases b <;>
    simp [f, h01, h01.symm, h12, h12.symm, h23, h23.symm, h30, h30.symm, h02, h13,
      show ¬ K.Adj p₂ p₀ from fun h ↦ h02 h.symm, show ¬ K.Adj p₃ p₁ from fun h ↦ h13 h.symm]

private lemma mem_iff_quadruple_of_iso_cycleGraph_four
    {K : SimpleGraph U} {S : Finset U} (e : cycleGraph 4 ≃g K.induce (S : Set U)) (x : U) :
    x ∈ S ↔ x = (e 0).1 ∨ x = (e 1).1 ∨ x = (e 2).1 ∨ x = (e 3).1 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    have hval : (e i).1 = x := congrArg Subtype.val hi
    fin_cases i <;> simp [← hval]
  · rintro (rfl | rfl | rfl | rfl) <;> exact (e _).2

private lemma image_fst_eq_quadruple_of_iso_cycleGraph_four [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset (V × W)}
    (e : cycleGraph 4 ≃g (G.lexProd H).induce (S : Set (V × W))) :
    S.image Prod.fst = {(e 0).1.1, (e 1).1.1, (e 2).1.1, (e 3).1.1} := by
  ext v
  simp only [mem_image, Prod.exists, mem_insert, mem_singleton]
  refine ⟨fun ⟨u, w, hmem, h⟩ ↦ ?_, ?_⟩
  · subst h
    rcases (mem_iff_quadruple_of_iso_cycleGraph_four e (u, w)).mp hmem with h | h | h | h
    exacts [Or.inl (congrArg Prod.fst h), Or.inr (Or.inl (congrArg Prod.fst h)),
      Or.inr (Or.inr (Or.inl (congrArg Prod.fst h))),
      Or.inr (Or.inr (Or.inr (congrArg Prod.fst h)))]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨_, _, (e 0).2, rfl⟩, ⟨_, _, (e 1).2, rfl⟩, ⟨_, _, (e 2).2, rfl⟩,
      ⟨_, _, (e 3).2, rfl⟩]

private lemma card_eq_four_of_nonempty_iso_cycleGraph_four
    {K : SimpleGraph U} {S : Finset U} (h : Nonempty (cycleGraph 4 ≃g K.induce (S : Set U))) :
    S.card = 4 := by
  classical
  obtain ⟨e⟩ := h
  rw [← Fintype.card_coe S, show Fintype.card ↥S = Fintype.card (S : Set U) from rfl,
    ← Fintype.card_congr e.toEquiv, Fintype.card_fin]

private lemma card_eq_three_of_nonempty_iso_pathGraph_three
    {G : SimpleGraph V} {P : Finset V} (h : Nonempty (pathGraph 3 ≃g G.induce (P : Set V))) :
    P.card = 3 := by
  classical
  obtain ⟨e⟩ := h
  rw [← Fintype.card_coe P, show Fintype.card ↥P = Fintype.card (P : Set V) from rfl,
    ← Fintype.card_congr e.toEquiv, Fintype.card_fin]

private lemma nonempty_iso_pathGraph_three_of_triple
    {G : SimpleGraph V} {P : Finset V} {u₁ v₀ u₂ : V}
    (hP : ∀ x, x ∈ P ↔ x = u₁ ∨ x = v₀ ∨ x = u₂)
    (h10 : u₁ ≠ v₀) (h02 : v₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (ha10 : G.Adj u₁ v₀) (ha02 : G.Adj v₀ u₂) (hna12 : ¬ G.Adj u₁ u₂) :
    Nonempty (pathGraph 3 ≃g G.induce (P : Set V)) := by
  let f : Fin 3 → (P : Set V) :=
    ![⟨u₁, (hP u₁).mpr (Or.inl rfl)⟩, ⟨v₀, (hP v₀).mpr (Or.inr (Or.inl rfl))⟩,
      ⟨u₂, (hP u₂).mpr (Or.inr (Or.inr rfl))⟩]
  have hinj : Function.Injective f := fun a b hab ↦ by
    have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hval <;>
      first
      | rfl | exact absurd hval h10 | exact absurd hval.symm h10
      | exact absurd hval h02 | exact absurd hval.symm h02
      | exact absurd hval h12 | exact absurd hval.symm h12
  have hsurj : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
    rcases (hP x).mp hx with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  refine ⟨{ toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  change G.Adj (f a).1 (f b).1 ↔ (pathGraph 3).Adj a b
  fin_cases a <;> fin_cases b <;>
    simp [f, pathGraph_adj, ha10, ha10.symm, ha02, ha02.symm, hna12,
      show ¬ G.Adj u₂ u₁ from fun h ↦ hna12 h.symm]

private lemma iso_pathGraph3_one_adj {G : SimpleGraph V} {P : Finset V}
    (φ : pathGraph 3 ≃g G.induce (P : Set V)) {u : V} (hu : u ∈ P) (hne : u ≠ (φ 1).1) :
    G.Adj (φ 1).1 u := by
  let j : Fin 3 := φ.symm ⟨u, hu⟩
  have hφj : φ j = ⟨u, hu⟩ := φ.apply_symm_apply ⟨u, hu⟩
  have hj : j ≠ 1 := fun h ↦ hne <| congrArg Subtype.val (hφj.symm.trans (congrArg φ h))
  have hadj : (G.induce (P : Set V)).Adj (φ 1) (φ j) :=
    φ.map_adj_iff.mpr (pathGraph3_center_adj j hj)
  rwa [hφj] at hadj

private lemma existsUnique_center_of_induce_pathGraph3
    {G : SimpleGraph V} {P : Finset V}
    (hP : Nonempty (pathGraph 3 ≃g G.induce (P : Set V))) :
    ∃! v₀ : V, v₀ ∈ P ∧ ∀ u ∈ P, u ≠ v₀ → G.Adj v₀ u := by
  obtain ⟨φ⟩ := hP
  refine ⟨(φ 1).1, ⟨(φ 1).2, fun u hu hne ↦ iso_pathGraph3_one_adj φ hu hne⟩, ?_⟩
  rintro v' ⟨hv', hall⟩
  let i : Fin 3 := φ.symm ⟨v', hv'⟩
  have hφi : φ i = ⟨v', hv'⟩ := φ.apply_symm_apply ⟨v', hv'⟩
  have hi : i = 1 := pathGraph3_eq_one_of_forall_adj fun j hj ↦ by
    have hne : (φ j).1 ≠ v' := fun heq ↦ hj (φ.injective (hφi.trans (Subtype.ext heq.symm)).symm)
    have hadj : (G.induce (P : Set V)).Adj (φ i) (φ j) := by
      change G.Adj (φ i).1 (φ j).1; rw [hφi]; exact hall (φ j).1 (φ j).2 hne
    exact φ.map_adj_iff.mp hadj
  exact congrArg Subtype.val (hφi.symm.trans (congrArg φ hi))

private noncomputable def p3Center (G : SimpleGraph V)
    (P : Finset V) (hP : Nonempty (pathGraph 3 ≃g G.induce (P : Set V))) : V :=
  (existsUnique_center_of_induce_pathGraph3 hP).choose

private lemma p3Center_spec {G : SimpleGraph V} {P : Finset V}
    (hP : Nonempty (pathGraph 3 ≃g G.induce (P : Set V))) :
    p3Center G P hP ∈ P ∧ ∀ u ∈ P, u ≠ p3Center G P hP → G.Adj (p3Center G P hP) u :=
  (existsUnique_center_of_induce_pathGraph3 hP).choose_spec.1

private lemma eq_p3Center_of_forall_adj {G : SimpleGraph V} {P : Finset V}
    (hP : Nonempty (pathGraph 3 ≃g G.induce (P : Set V))) {v : V}
    (hv : v ∈ P) (hall : ∀ u ∈ P, u ≠ v → G.Adj v u) :
    v = p3Center G P hP :=
  (existsUnique_center_of_induce_pathGraph3 hP).choose_spec.2 v ⟨hv, hall⟩

private lemma exists_endpoints_of_induce_pathGraph3 [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} (hP : Nonempty (pathGraph 3 ≃g G.induce (P : Set V))) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ P.erase (p3Center G P hP) = {u₁, u₂} ∧
      ¬ G.Adj u₁ u₂ ∧ G.Adj (p3Center G P hP) u₁ ∧ G.Adj (p3Center G P hP) u₂ := by
  obtain ⟨φ⟩ := hP
  have h1 : (φ 1).1 = p3Center G P ⟨φ⟩ :=
    eq_p3Center_of_forall_adj ⟨φ⟩ (φ 1).2 fun u hu hne ↦ iso_pathGraph3_one_adj φ hu hne
  have hne02 : (φ 0).1 ≠ (φ 2).1 := fun h ↦
    (show (0 : Fin 3) ≠ 2 by decide) (φ.injective (Subtype.ext h))
  have hne01 : (φ 0).1 ≠ (φ 1).1 := fun h ↦
    (show (0 : Fin 3) ≠ 1 by decide) (φ.injective (Subtype.ext h))
  have hne21 : (φ 2).1 ≠ (φ 1).1 := fun h ↦
    (show (2 : Fin 3) ≠ 1 by decide) (φ.injective (Subtype.ext h))
  have hP_mem (x : V) : x ∈ P ↔ x = (φ 0).1 ∨ x = (φ 1).1 ∨ x = (φ 2).1 := by
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> exact (φ _).2⟩
    obtain ⟨i, hi⟩ := φ.surjective ⟨x, hx⟩
    have hval : (φ i).1 = x := congrArg Subtype.val hi
    fin_cases i <;> simp [← hval]
  have herase : P.erase (p3Center G P ⟨φ⟩) = {(φ 0).1, (φ 2).1} := by
    rw [← h1]; ext x; simp only [mem_erase, hP_mem x, mem_insert, mem_singleton]
    refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl | rfl | rfl
      exacts [Or.inl rfl, False.elim (hne rfl), Or.inr rfl]
    · rcases h with rfl | rfl
      exacts [⟨hne01, Or.inl rfl⟩, ⟨hne21, Or.inr (Or.inr rfl)⟩]
  exact ⟨(φ 0).1, (φ 2).1, hne02, herase,
    fun hadj ↦ (show ¬ (pathGraph 3).Adj 0 2 by decide) (φ.map_adj_iff.mp hadj),
    h1 ▸ φ.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 1 0),
    h1 ▸ φ.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 1 2)⟩

private lemma exists_endpoints_of_mem_edgeFinset [DecidableEq U] {K : SimpleGraph U}
    [Fintype K.edgeSet] {e : Sym2 U} (he : e ∈ K.edgeFinset) :
    ∃ u₁ u₂ : U, u₁ ≠ u₂ ∧ K.Adj u₁ u₂ ∧ e = s(u₁, u₂) ∧ e.toFinset = {u₁, u₂} := by
  induction e using Sym2.ind with | _ u₁ u₂ =>
  have hadj : K.Adj u₁ u₂ := mem_edgeFinset.mp he
  exact ⟨u₁, u₂, hadj.ne, hadj, rfl, Sym2.toFinset_mk_eq⟩

/-! ### Base-projection dichotomy for induced `4`-cycles in `G.lexProd H` -/

private lemma card_quadruple_of_cyclic_ne [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    #({a, b, c, d} : Finset V) =
      if a = c then (if b = d then 2 else 3) else (if b = d then 3 else 4) := by
  by_cases hac : a = c <;> by_cases hbd : b = d
  · subst hac hbd
    have hpair : ({a, b, a, b} : Finset V) = {a, b} := by ext x; simp [or_comm]
    rw [hpair, Finset.card_pair hab]; simp
  · subst hac
    have htriple : ({a, b, a, d} : Finset V) = insert a {b, d} := by
      ext x; simp [or_comm, or_left_comm]
    simp only [↓reduceIte, hbd, htriple]
    rw [Finset.card_insert_of_notMem (by simp [hab, hda.symm]), Finset.card_pair hbd]
  · subst hbd
    have htriple : ({a, b, c, b} : Finset V) = insert b {a, c} := by
      ext x; simp [or_comm, or_left_comm]
    simp only [hac, ↓reduceIte, htriple]
    rw [Finset.card_insert_of_notMem (by simp [hab.symm, hbc]), Finset.card_pair hac]
  · simp only [hac, hbd, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, hda.symm]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

private lemma fst_eq_all_of_adj_same_fst {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset (V × W)} (e : cycleGraph 4 ≃g (G.lexProd H).induce (S : Set (V × W)))
    {i j : Fin 4} (hij : (cycleGraph 4).Adj i j) (hfst : (e i).1.1 = (e j).1.1) :
    ∀ k : Fin 4, (e k).1.1 = (e i).1.1 := by
  intro k
  by_contra hne
  have hki : k ≠ i := fun h ↦ hne (h ▸ rfl)
  have hkj : k ≠ j := fun h ↦ hne (h ▸ hfst.symm)
  have hik : (cycleGraph 4).Adj i k ↔ G.Adj (e i).1.1 (e k).1.1 :=
    e.map_adj_iff.symm.trans (lexProd_adj_of_ne_fst (Ne.symm hne))
  have hjk : (cycleGraph 4).Adj j k ↔ G.Adj (e j).1.1 (e k).1.1 :=
    e.map_adj_iff.symm.trans (lexProd_adj_of_ne_fst (fun h ↦ hne (hfst.trans h).symm))
  exact cycleGraph4_ne_adj_iff_of_adj hij hki hkj (by rw [hik, hjk, hfst])

private lemma ne_fst_of_adj_of_card_ne_one [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset (V × W)} (e : cycleGraph 4 ≃g (G.lexProd H).induce (S : Set (V × W)))
    (hcard : (S.image Prod.fst).card ≠ 1) {i j : Fin 4} (hij : (cycleGraph 4).Adj i j) :
    (e i).1.1 ≠ (e j).1.1 := by
  intro hfst
  have hall := fst_eq_all_of_adj_same_fst e hij hfst
  have himg : S.image Prod.fst = {(e i).1.1} := by
    rw [image_fst_eq_quadruple_of_iso_cycleGraph_four e]
    ext v; simp [hall 0, hall 1, hall 2, hall 3]
  exact hcard (by rw [himg, card_singleton])

private lemma card_image_fst_eq_ite_of_ne_one [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset (V × W)} (e : cycleGraph 4 ≃g (G.lexProd H).induce (S : Set (V × W)))
    (hcard : (S.image Prod.fst).card ≠ 1) :
    (S.image Prod.fst).card =
      if (e 0).1.1 = (e 2).1.1 then (if (e 1).1.1 = (e 3).1.1 then 2 else 3)
      else (if (e 1).1.1 = (e 3).1.1 then 3 else 4) := by
  have h01 := ne_fst_of_adj_of_card_ne_one e hcard (by decide : (cycleGraph 4).Adj 0 1)
  have h12 := ne_fst_of_adj_of_card_ne_one e hcard (by decide : (cycleGraph 4).Adj 1 2)
  have h23 := ne_fst_of_adj_of_card_ne_one e hcard (by decide : (cycleGraph 4).Adj 2 3)
  have h30 := ne_fst_of_adj_of_card_ne_one e hcard (by decide : (cycleGraph 4).Adj 3 0)
  rw [image_fst_eq_quadruple_of_iso_cycleGraph_four e]
  exact card_quadruple_of_cyclic_ne h01 h12 h23 h30

private lemma snd_ne_and_not_adj_of_same_fst [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset (V × W)} (e : cycleGraph 4 ≃g (G.lexProd H).induce (S : Set (V × W)))
    (hcard : (S.image Prod.fst).card ≠ 1) {i j : Fin 4} (hij : i ≠ j)
    (hfst : (e i).1.1 = (e j).1.1) :
    (e i).1.2 ≠ (e j).1.2 ∧ ¬ H.Adj (e i).1.2 (e j).1.2 :=
  ⟨fun hsnd ↦ hij (e.injective (Subtype.ext (Prod.ext hfst hsnd))),
   fun hadj ↦ ne_fst_of_adj_of_card_ne_one e hcard (e.map_adj_iff.mp (Or.inr ⟨hfst, hadj⟩)) hfst⟩

/-! ### Counting the four base-projection regimes -/

private noncomputable def indC4Finset [Fintype U] (K : SimpleGraph U) : Finset (Finset U) := by
  classical
  exact Finset.univ.filter fun S : Finset U ↦ Nonempty (cycleGraph 4 ≃g K.induce (S : Set U))

private noncomputable def indP3Finset [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun P : Finset V ↦ Nonempty (pathGraph 3 ≃g G.induce (P : Set V))

private noncomputable def indC4RegimeFinset [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) : Finset (Finset (V × W)) := by
  classical
  exact (indC4Finset (G.lexProd H)).filter fun S ↦ (S.image Prod.fst).card = k

private lemma mem_indC4Finset [Fintype U] {K : SimpleGraph U} {S : Finset U} :
    S ∈ indC4Finset K ↔ Nonempty (cycleGraph 4 ≃g K.induce (S : Set U)) := by
  unfold indC4Finset; classical simp

private lemma mem_indP3Finset [Fintype V] {G : SimpleGraph V} {P : Finset V} :
    P ∈ indP3Finset G ↔ Nonempty (pathGraph 3 ≃g G.induce (P : Set V)) := by
  unfold indP3Finset; classical simp

private lemma mem_indC4RegimeFinset [Fintype V] [Fintype W] [instV : DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {S : Finset (V × W)} :
    S ∈ indC4RegimeFinset G H k ↔
      Nonempty (cycleGraph 4 ≃g (G.lexProd H).induce (S : Set (V × W))) ∧
        (S.image Prod.fst).card = k := by
  unfold indC4RegimeFinset
  classical
  rw [mem_filter, mem_indC4Finset]
  refine and_congr_right fun _ ↦ ?_
  have himg : @Finset.image (V × W) V (Classical.decEq V) Prod.fst S =
      @Finset.image (V × W) V instV Prod.fst S := by
    ext v; simp
  rw [himg]

private lemma card_indC4Finset [Fintype U] (K : SimpleGraph U) :
    (indC4Finset K).card = inducedCycleFourCount K := by
  unfold indC4Finset
  classical
  rw [inducedCycleFourCount_def, inducedSubgraphCopyCount_eq_card_finset]

private lemma card_indP3Finset [Fintype V] (G : SimpleGraph V) :
    (indP3Finset G).card = inducedPathThreeCount G := by
  unfold indP3Finset
  classical
  rw [inducedPathThreeCount_def, inducedSubgraphCopyCount_eq_card_finset]

private lemma card_image_fst_cases [Fintype V] [Fintype W] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Finset (V × W)} (hS : S ∈ indC4Finset (G.lexProd H)) :
    (S.image Prod.fst).card = 1 ∨ (S.image Prod.fst).card = 4 ∨
      (S.image Prod.fst).card = 3 ∨ (S.image Prod.fst).card = 2 := by
  rw [mem_indC4Finset] at hS
  have hcard : S.card = 4 := card_eq_four_of_nonempty_iso_cycleGraph_four hS
  have hle : (S.image Prod.fst).card ≤ 4 := hcard ▸ Finset.card_image_le
  have hpos : 1 ≤ (S.image Prod.fst).card :=
    Finset.card_pos.mpr ((Finset.card_pos.mp (by omega : 0 < S.card)).image Prod.fst)
  omega

/-! #### Case 1: `(S.image Prod.fst).card = 1` -/

private lemma fiber_induce_iso (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (T : Finset W) :
    Nonempty (H.induce (T : Set W) ≃g
      (G.lexProd H).induce ((({v} : Finset V) ×ˢ T : Finset (V × W)) : Set (V × W))) :=
  ⟨{ toFun := fun w ↦ ⟨(v, w.1), mem_coe.mpr (mem_product.mpr ⟨mem_singleton_self v, w.2⟩)⟩
     invFun := fun p ↦ ⟨p.1.2, (mem_product.mp (mem_coe.mp p.2)).2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun p ↦ Subtype.ext <| Prod.ext
       (mem_singleton.mp (mem_product.mp (mem_coe.mp p.2)).1).symm rfl
     map_rel_iff' := lexProd_adj_same_fst }⟩

private lemma card_regime_one [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (indC4RegimeFinset G H 1).card = Fintype.card V * inducedCycleFourCount H := by
  classical
  let pieces : V → Finset (Finset (V × W)) :=
    fun v ↦ (indC4Finset H).image fun T ↦ ({v} : Finset V) ×ˢ T
  have heq : indC4RegimeFinset G H 1 = (Finset.univ : Finset V).biUnion pieces := by
    ext S
    simp only [mem_indC4RegimeFinset, mem_biUnion, mem_univ, true_and, pieces, mem_image,
      mem_indC4Finset]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e⟩, hcard1⟩
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
      let T : Finset W := S.image Prod.snd
      have hST : ({v} : Finset V) ×ˢ T = S := by
        ext ⟨u, w⟩
        simp only [mem_product, mem_singleton, T, mem_image, Prod.exists, exists_eq_right]
        refine ⟨fun ⟨huv, u', hu'⟩ ↦ ?_, fun h ↦ ?_⟩
        · subst huv
          have hu'u : u' = u := mem_singleton.mp (hv ▸ mem_image.mpr ⟨(u', w), hu', rfl⟩)
          rwa [hu'u] at hu'
        · exact ⟨mem_singleton.mp (hv ▸ mem_image.mpr ⟨(u, w), h, rfl⟩), u, h⟩
      obtain ⟨eFiber⟩ := fiber_induce_iso G H v T
      exact ⟨v, T, ⟨by rw [← hST] at e; exact e.trans eFiber.symm⟩, hST⟩
    · rintro ⟨v, T, ⟨eT⟩, rfl⟩
      obtain ⟨eFiber⟩ := fiber_induce_iso G H v T
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
        (by have := card_eq_four_of_nonempty_iso_cycleGraph_four ⟨eT⟩; omega : 0 < T.card)
      have himg : (({v} : Finset V) ×ˢ T).image Prod.fst = {v} := by
        ext u; simp only [mem_image, mem_product, mem_singleton, Prod.exists]
        exact ⟨fun ⟨u', _, ⟨hu', _⟩, hu⟩ ↦ hu.symm.trans hu', fun hu ↦ ⟨u, w₀, ⟨hu, hw₀⟩, rfl⟩⟩
      exact ⟨⟨eT.trans eFiber⟩, by rw [himg, card_singleton]⟩
  have hdisj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint pieces :=
    fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
      simp only [pieces, mem_image, mem_indC4Finset] at hS₁ hS₂
      rcases hS₁ with ⟨T₁, hT₁, rfl⟩
      rcases hS₂ with ⟨T₂, _, hprod⟩
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
        (by have := card_eq_four_of_nonempty_iso_cycleGraph_four hT₁; omega : 0 < T₁.card)
      have hmem : (v₁, w₀) ∈ ({v₂} : Finset V) ×ˢ T₂ :=
        hprod ▸ mem_product.mpr ⟨mem_singleton_self v₁, hw₀⟩
      exact hne (mem_singleton.mp (mem_product.mp hmem).1)
  rw [heq, Finset.card_biUnion hdisj]
  have hpiece (v : V) : (pieces v).card = inducedCycleFourCount H := by
    rw [Finset.card_image_of_injective _ (fun T₁ T₂ h ↦ by
      ext w; simpa using Finset.ext_iff.mp h (v, w)), card_indC4Finset]
  simp [hpiece]

/-! #### Case 2: `(S.image Prod.fst).card = 4` -/

private def sectionGraphFinset [DecidableEq V] [DecidableEq W]
    (A : Finset V) (f : ↥A → W) : Finset (V × W) :=
  A.attach.image fun v ↦ (v.1, f v)

private lemma mem_sectionGraphFinset [DecidableEq V] [DecidableEq W]
    {A : Finset V} {f : ↥A → W} {p : V × W} :
    p ∈ sectionGraphFinset A f ↔ ∃ hp : p.1 ∈ A, f ⟨p.1, hp⟩ = p.2 := by
  simp only [sectionGraphFinset, mem_image, mem_attach, true_and, Subtype.exists, Prod.ext_iff]
  exact ⟨fun ⟨a, ha, h1, h2⟩ ↦ ⟨h1 ▸ ha, by subst h1; exact h2⟩, fun ⟨hp, hf⟩ ↦ ⟨p.1, hp, rfl, hf⟩⟩

private lemma image_fst_sectionGraphFinset [DecidableEq V] [DecidableEq W]
    (A : Finset V) (f : ↥A → W) :
    (sectionGraphFinset A f).image Prod.fst = A := by
  ext v; simp only [mem_image, Prod.exists, mem_sectionGraphFinset]
  exact ⟨fun ⟨a, _, ⟨ha, _⟩, hav⟩ ↦ hav ▸ ha, fun hv ↦ ⟨v, f ⟨v, hv⟩, ⟨hv, rfl⟩, rfl⟩⟩

private lemma sectionGraph_induce_iso [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (A : Finset V) (f : ↥A → W) :
    Nonempty (G.induce (A : Set V) ≃g
      (G.lexProd H).induce (sectionGraphFinset A f : Set (V × W))) :=
  ⟨{ toFun := fun v ↦ ⟨(v.1, f ⟨v.1, v.2⟩), mem_sectionGraphFinset.mpr ⟨v.2, rfl⟩⟩
     invFun := fun p ↦ ⟨p.1.1, (mem_sectionGraphFinset.mp p.2).1⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (mem_sectionGraphFinset.mp p.2).2)
     map_rel_iff' := fun {v₁ v₂} ↦ by
       change (G.lexProd H).Adj (v₁.1, f ⟨v₁.1, v₁.2⟩) (v₂.1, f ⟨v₂.1, v₂.2⟩) ↔ G.Adj v₁.1 v₂.1
       by_cases hv : v₁.1 = v₂.1
       · cases Subtype.ext hv; simp
       · exact lexProd_adj_of_ne_fst hv }⟩

private lemma card_regime_four [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (indC4RegimeFinset G H 4).card = inducedCycleFourCount G * Fintype.card W ^ 4 := by
  classical
  let pieces : Finset V → Finset (Finset (V × W)) :=
    fun A ↦ Finset.univ.image (sectionGraphFinset A)
  have heq : indC4RegimeFinset G H 4 = (indC4Finset G).biUnion pieces := by
    ext S
    simp only [mem_indC4RegimeFinset, mem_biUnion, pieces, mem_image, mem_univ, true_and,
      mem_indC4Finset]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e⟩, hcard4⟩
      let A : Finset V := S.image Prod.fst
      have hScard : S.card = 4 := card_eq_four_of_nonempty_iso_cycleGraph_four ⟨e⟩
      have hinj : Set.InjOn Prod.fst (S : Set (V × W)) :=
        Finset.injOn_of_card_image_eq (hcard4.trans hScard.symm)
      let f : ↥A → W := fun v ↦ (Classical.choose (mem_image.mp v.2)).2
      have hf_spec (v : ↥A) : (v.1, f v) ∈ S := by
        have hch := Classical.choose_spec (mem_image.mp v.2)
        have hpair : (v.1, f v) = Classical.choose (mem_image.mp v.2) := Prod.ext hch.2.symm rfl
        exact hpair ▸ hch.1
      have hSA : sectionGraphFinset A f = S := by
        ext ⟨u, w⟩; rw [mem_sectionGraphFinset]; dsimp only
        refine ⟨fun ⟨hu, hfu⟩ ↦ hfu ▸ hf_spec ⟨u, hu⟩, fun hmem ↦ ?_⟩
        have hu : u ∈ A := mem_image.mpr ⟨(u, w), hmem, rfl⟩
        exact ⟨hu, congrArg Prod.snd (hinj (hf_spec ⟨u, hu⟩) hmem rfl)⟩
      obtain ⟨eSec⟩ := sectionGraph_induce_iso G H A f
      exact ⟨A, ⟨by rw [← hSA] at e; exact e.trans eSec.symm⟩, f, hSA⟩
    · rintro ⟨A, ⟨eA⟩, f, rfl⟩
      obtain ⟨eSec⟩ := sectionGraph_induce_iso G H A f
      exact ⟨⟨eA.trans eSec⟩,
        by rw [image_fst_sectionGraphFinset, card_eq_four_of_nonempty_iso_cycleGraph_four ⟨eA⟩]⟩
  have hdisj : (indC4Finset G : Set (Finset V)).PairwiseDisjoint pieces :=
    fun A₁ _ A₂ _ hne ↦ Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
      simp only [pieces, mem_image, mem_univ, true_and] at hS₁ hS₂
      rcases hS₁ with ⟨f₁, rfl⟩; rcases hS₂ with ⟨f₂, h2⟩
      exact hne (by rw [← image_fst_sectionGraphFinset A₁ f₁, ← h2, image_fst_sectionGraphFinset])
  rw [heq, Finset.card_biUnion hdisj]
  have hpiece : ∀ A ∈ indC4Finset G, (pieces A).card = Fintype.card W ^ 4 := fun A hA ↦ by
    rw [mem_indC4Finset] at hA
    rw [Finset.card_image_of_injective _ (fun f₁ f₂ h ↦ funext fun v ↦ by
      have hm : (v.1, f₁ v) ∈ sectionGraphFinset A f₂ :=
        h ▸ mem_sectionGraphFinset.mpr ⟨v.2, rfl⟩
      exact (mem_sectionGraphFinset.mp hm).2.symm),
      Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      card_eq_four_of_nonempty_iso_cycleGraph_four hA]
  rw [Finset.sum_congr rfl hpiece, Finset.sum_const, smul_eq_mul, card_indC4Finset]

/-! #### Case 3: `(S.image Prod.fst).card = 3` -/

private def p3LiftFinset [DecidableEq V] [DecidableEq W] (H : SimpleGraph W)
    [Fintype Hᶜ.edgeSet] (P : Finset V) (v₀ : V)
    (q : Hᶜ.edgeFinset × (↥(P.erase v₀) → W)) : Finset (V × W) :=
  (({v₀} : Finset V) ×ˢ q.1.1.toFinset) ∪ (P.erase v₀).attach.image fun u ↦ (u.1, q.2 u)

private lemma mem_p3LiftFinset [DecidableEq V] [DecidableEq W] {H : SimpleGraph W}
    [Fintype Hᶜ.edgeSet] {P : Finset V} {v₀ : V}
    {q : Hᶜ.edgeFinset × (↥(P.erase v₀) → W)} {x : V × W} :
    x ∈ p3LiftFinset H P v₀ q ↔
      (x.1 = v₀ ∧ x.2 ∈ q.1.1.toFinset) ∨ ∃ hx : x.1 ∈ P.erase v₀, q.2 ⟨x.1, hx⟩ = x.2 := by
  simp only [p3LiftFinset, mem_union, mem_product, mem_singleton, mem_image, mem_attach,
    true_and, Subtype.exists, Prod.ext_iff]
  exact or_congr Iff.rfl
    ⟨fun ⟨a, ha, h1, h2⟩ ↦ ⟨h1 ▸ ha, by subst h1; exact h2⟩, fun ⟨hx, hq⟩ ↦ ⟨x.1, hx, rfl, hq⟩⟩

private lemma image_fst_p3LiftFinset [DecidableEq V] [DecidableEq W] (H : SimpleGraph W)
    [Fintype Hᶜ.edgeSet] {P : Finset V} {v₀ : V}
    (hv₀ : v₀ ∈ P) (q : Hᶜ.edgeFinset × (↥(P.erase v₀) → W)) :
    (p3LiftFinset H P v₀ q).image Prod.fst = P := by
  obtain ⟨w₁, _, _, _, _, hto⟩ := exists_endpoints_of_mem_edgeFinset q.1.2
  ext v; simp only [mem_image, Prod.exists, mem_p3LiftFinset]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨a, _, (⟨rfl, _⟩ | ⟨ha, _⟩), rfl⟩
    exacts [hv₀, mem_of_mem_erase ha]
  · by_cases hvv₀ : v = v₀
    · subst hvv₀; exact ⟨v, w₁, Or.inl ⟨rfl, by simp [hto]⟩, rfl⟩
    · exact ⟨v, q.2 ⟨v, mem_erase.mpr ⟨hvv₀, hv⟩⟩, Or.inr ⟨mem_erase.mpr ⟨hvv₀, hv⟩, rfl⟩, rfl⟩

private lemma deconstruct_regime_three_aligned [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [Fintype Hᶜ.edgeSet] {S : Finset (V × W)}
    (e : cycleGraph 4 ≃g (G.lexProd H).induce (S : Set (V × W)))
    (hcard3 : (S.image Prod.fst).card = 3)
    (h02_eq : (e 0).1.1 = (e 2).1.1) (h13_ne : (e 1).1.1 ≠ (e 3).1.1) :
    ∃ (hP : Nonempty (pathGraph 3 ≃g G.induce (S.image Prod.fst : Set V)))
      (q : Hᶜ.edgeFinset × (↥((S.image Prod.fst).erase (p3Center G (S.image Prod.fst) hP)) → W)),
      p3LiftFinset H (S.image Prod.fst) (p3Center G (S.image Prod.fst) hP) q = S := by
  let P := S.image Prod.fst
  have hcard_ne1 : (S.image Prod.fst).card ≠ 1 := by omega
  let v₀ := (e 0).1.1; let u₁ := (e 1).1.1; let u₂ := (e 3).1.1
  have h10 : u₁ ≠ v₀ :=
    (ne_fst_of_adj_of_card_ne_one e hcard_ne1 (by decide : (cycleGraph 4).Adj 0 1)).symm
  have h02 : v₀ ≠ u₂ :=
    (ne_fst_of_adj_of_card_ne_one e hcard_ne1 (by decide : (cycleGraph 4).Adj 3 0)).symm
  have hP_mem (v : V) : v ∈ P ↔ v = u₁ ∨ v = v₀ ∨ v = u₂ := by
    change v ∈ S.image Prod.fst ↔ _
    rw [image_fst_eq_quadruple_of_iso_cycleGraph_four e]
    simp only [mem_insert, mem_singleton, v₀, u₁, u₂, ← h02_eq]; tauto
  have ha10 : G.Adj u₁ v₀ :=
    (lexProd_adj_of_ne_fst h10).mp (e.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 1 0))
  have ha02 : G.Adj v₀ u₂ :=
    (lexProd_adj_of_ne_fst h02).mp (e.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 0 3))
  have hna12 : ¬ G.Adj u₁ u₂ := fun hadj ↦
    (show ¬ (cycleGraph 4).Adj 1 3 by decide) (e.map_adj_iff.mp (Or.inl hadj))
  have hP : Nonempty (pathGraph 3 ≃g G.induce (P : Set V)) :=
    nonempty_iso_pathGraph_three_of_triple hP_mem h10 h02 h13_ne ha10 ha02 hna12
  have hv₀_center : v₀ = p3Center G P hP :=
    eq_p3Center_of_forall_adj hP ((hP_mem v₀).mpr (Or.inr (Or.inl rfl))) fun u hu hne ↦ by
      rcases (hP_mem u).mp hu with rfl | rfl | rfl
      exacts [ha10.symm, False.elim (hne rfl), ha02]
  obtain ⟨hsnd_ne, hsnd_nadj⟩ :=
    snd_ne_and_not_adj_of_same_fst e hcard_ne1 (by decide : (0 : Fin 4) ≠ 2) h02_eq
  let e₂ : Hᶜ.edgeFinset := ⟨s((e 0).1.2, (e 2).1.2), mem_edgeFinset.mpr ⟨hsnd_ne, hsnd_nadj⟩⟩
  let f : ↥(P.erase (p3Center G P hP)) → W :=
    fun u ↦ if u.1 = u₁ then (e 1).1.2 else (e 3).1.2
  have herase_mem (y : V) : y ∈ P.erase (p3Center G P hP) ↔ y = u₁ ∨ y = u₂ := by
    rw [← hv₀_center, mem_erase, hP_mem y]
    refine ⟨fun ⟨hy, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl | rfl | rfl
      exacts [Or.inl rfl, False.elim (hy rfl), Or.inr rfl]
    · rcases h with rfl | rfl
      exacts [⟨h10, Or.inl rfl⟩, ⟨h02.symm, Or.inr (Or.inr rfl)⟩]
  refine ⟨hP, (e₂, f), ?_⟩
  ext ⟨x, w⟩
  rw [mem_p3LiftFinset, mem_iff_quadruple_of_iso_cycleGraph_four e]; dsimp only
  simp only [e₂, Sym2.toFinset_mk_eq, mem_insert, mem_singleton, Prod.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨hx, rfl | rfl⟩ | ⟨hx, rfl⟩)
    · exact Or.inl ⟨hx.trans hv₀_center.symm, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨(hx.trans hv₀_center.symm).trans h02_eq, rfl⟩))
    · rcases (herase_mem x).mp hx with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, by dsimp [f]; simp⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp [f, u₁, u₂]; simp [h13_ne.symm]⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨hv₀_center, Or.inl rfl⟩
    · exact Or.inr ⟨(herase_mem u₁).mpr (Or.inl rfl), by dsimp [f, u₁]; simp⟩
    · exact Or.inl ⟨h02_eq.symm.trans hv₀_center, Or.inr rfl⟩
    · exact Or.inr ⟨(herase_mem u₂).mpr (Or.inr rfl), by dsimp [f, u₁, u₂]; simp [h13_ne.symm]⟩

private lemma card_regime_three [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (indC4RegimeFinset G H 3).card =
      inducedPathThreeCount G * nonEdgeCount H * Fintype.card W ^ 2 := by
  classical
  let pieces : {P : Finset V // P ∈ indP3Finset G} → Finset (Finset (V × W)) := fun P ↦
    Finset.univ.image (p3LiftFinset H P.1 (p3Center G P.1 (mem_indP3Finset.mp P.2)))
  have heq : indC4RegimeFinset G H 3 = (indP3Finset G).attach.biUnion pieces := by
    ext S
    simp only [mem_indC4RegimeFinset, mem_biUnion, mem_attach, true_and, Subtype.exists, pieces,
      mem_image, mem_univ]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e⟩, hcard3⟩
      have hq := card_image_fst_eq_ite_of_ne_one e (by omega)
      rw [hcard3] at hq
      by_cases h02_eq : (e 0).1.1 = (e 2).1.1
      · have h13_ne : (e 1).1.1 ≠ (e 3).1.1 := fun h ↦ by simp [h02_eq, h] at hq
        obtain ⟨hP, q, hqS⟩ := deconstruct_regime_three_aligned e hcard3 h02_eq h13_ne
        exact ⟨S.image Prod.fst, mem_indP3Finset.mpr hP, q, hqS⟩
      · have h13_eq : (e 1).1.1 = (e 3).1.1 := by by_contra h; simp [h02_eq, h] at hq
        let e' := cycleGraph4ShiftIso.trans e
        obtain ⟨hP, q, hqS⟩ := deconstruct_regime_three_aligned e' hcard3 h13_eq (Ne.symm h02_eq)
        exact ⟨S.image Prod.fst, mem_indP3Finset.mpr hP, q, hqS⟩
    · rintro ⟨P, hP_mem, q, rfl⟩
      have hP := mem_indP3Finset.mp hP_mem
      let v₀ := p3Center G P hP
      obtain ⟨u₁, u₂, hu₁₂, herase, hna₁₂, ha₀₁, ha₀₂⟩ := exists_endpoints_of_induce_pathGraph3 hP
      obtain ⟨w₁, w₂, hw₁₂, hcompl_adj, _, hto⟩ := exists_endpoints_of_mem_edgeFinset q.1.2
      have hna_w : ¬ H.Adj w₁ w₂ := ((SimpleGraph.compl_adj H w₁ w₂).mp hcompl_adj).2
      have hu₁_mem : u₁ ∈ P.erase v₀ := by rw [herase]; simp
      have hu₂_mem : u₂ ∈ P.erase v₀ := by rw [herase]; simp
      have hS_quad : ∀ x, x ∈ p3LiftFinset H P v₀ q ↔
          x = (v₀, w₁) ∨ x = (u₁, q.2 ⟨u₁, hu₁_mem⟩) ∨
            x = (v₀, w₂) ∨ x = (u₂, q.2 ⟨u₂, hu₂_mem⟩) := by
        rintro ⟨x, w⟩; rw [mem_p3LiftFinset, hto]; dsimp only
        simp only [mem_insert, mem_singleton, Prod.ext_iff]
        refine ⟨?_, ?_⟩
        · rintro (⟨rfl, rfl | rfl⟩ | ⟨hx, rfl⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · have hx' : x = u₁ ∨ x = u₂ := by simpa using (herase ▸ hx : x ∈ ({u₁, u₂} : Finset V))
            rcases hx' with rfl | rfl
            exacts [Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))]
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [Or.inl ⟨rfl, Or.inl rfl⟩, Or.inr ⟨hu₁_mem, rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩,
            Or.inr ⟨hu₂_mem, rfl⟩]
      exact ⟨nonempty_iso_cycleGraph_four_of_quadruple hS_quad
          (fun h ↦ hw₁₂ (Prod.ext_iff.mp h).2) (fun h ↦ hu₁₂ (Prod.ext_iff.mp h).1)
          (fun h ↦ hna_w (lexProd_adj_same_fst.mp h))
          (fun h ↦ hna₁₂ ((lexProd_adj_of_ne_fst hu₁₂).mp h))
          (Or.inl ha₀₁) (Or.inl ha₀₁.symm) (Or.inl ha₀₂) (Or.inl ha₀₂.symm),
        by rw [image_fst_p3LiftFinset H (p3Center_spec hP).1,
          card_eq_three_of_nonempty_iso_pathGraph_three hP]⟩
  have hdisj : ((indP3Finset G).attach : Set {P // P ∈ indP3Finset G}).PairwiseDisjoint pieces :=
    fun P₁ _ P₂ _ hne ↦ Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
      simp only [pieces, mem_image, mem_univ, true_and] at hS₁ hS₂
      rcases hS₁ with ⟨q₁, rfl⟩; rcases hS₂ with ⟨q₂, h2⟩
      exact hne <| Subtype.ext <| by
        rw [← image_fst_p3LiftFinset H (p3Center_spec (mem_indP3Finset.mp P₁.2)).1 q₁, ← h2,
          image_fst_p3LiftFinset H (p3Center_spec (mem_indP3Finset.mp P₂.2)).1 q₂]
  rw [heq, Finset.card_biUnion hdisj]
  have hpiece : ∀ P ∈ (indP3Finset G).attach,
      (pieces P).card = nonEdgeCount H * Fintype.card W ^ 2 := by
    rintro ⟨P, hP_mem⟩ _
    have hP := mem_indP3Finset.mp hP_mem
    let v₀ := p3Center G P hP
    obtain ⟨u₁, u₂, hu₁₂, herase, _, _, _⟩ := exists_endpoints_of_induce_pathGraph3 hP
    have her_card : (P.erase v₀).card = 2 := by rw [herase, Finset.card_pair hu₁₂]
    rw [Finset.card_image_of_injective _ (fun q₁ q₂ h ↦ Prod.ext
      (Subtype.ext <| Sym2.ext fun w ↦ by
        rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset]
        have hm := Finset.ext_iff.mp h (v₀, w)
        rw [mem_p3LiftFinset, mem_p3LiftFinset] at hm
        exact ⟨fun hw ↦ (hm.mp (Or.inl ⟨rfl, hw⟩)).elim And.right
            (fun ⟨her, _⟩ ↦ False.elim ((mem_erase.mp her).1 rfl)),
          fun hw ↦ (hm.mpr (Or.inl ⟨rfl, hw⟩)).elim And.right
            (fun ⟨her, _⟩ ↦ False.elim ((mem_erase.mp her).1 rfl))⟩)
      (funext fun u ↦ by
        have hm : (u.1, q₁.2 u) ∈ p3LiftFinset H P v₀ q₂ :=
          h ▸ mem_p3LiftFinset.mpr (Or.inr ⟨u.2, rfl⟩)
        rcases mem_p3LiftFinset.mp hm with ⟨huv, _⟩ | ⟨_, hq⟩
        · exact False.elim ((mem_erase.mp u.2).1 huv)
        · exact hq.symm)),
      Finset.card_univ, Fintype.card_prod, Fintype.card_coe, ← nonEdgeCount_def H,
      Fintype.card_fun, Fintype.card_coe, her_card]
  rw [Finset.sum_congr rfl hpiece, Finset.sum_const, Finset.card_attach, smul_eq_mul,
    card_indP3Finset, mul_assoc]

/-! #### Case 4: `(S.image Prod.fst).card = 2` -/

private def edgeLiftFinset [DecidableEq V] [DecidableEq W] (H : SimpleGraph W)
    [Fintype Hᶜ.edgeSet] (e : Sym2 V) (f : ↥e.toFinset → Hᶜ.edgeFinset) : Finset (V × W) :=
  e.toFinset.attach.biUnion fun v ↦ ({v.1} : Finset V) ×ˢ (f v).1.toFinset

private lemma mem_edgeLiftFinset [DecidableEq V] [DecidableEq W] {H : SimpleGraph W}
    [Fintype Hᶜ.edgeSet] {e : Sym2 V} {f : ↥e.toFinset → Hᶜ.edgeFinset} {x : V × W} :
    x ∈ edgeLiftFinset H e f ↔ ∃ hx : x.1 ∈ e.toFinset, x.2 ∈ (f ⟨x.1, hx⟩).1.toFinset := by
  simp only [edgeLiftFinset, mem_biUnion, mem_attach, true_and, Subtype.exists, mem_product,
    mem_singleton]
  exact ⟨fun ⟨v, hv, hxv, hxw⟩ ↦ ⟨hxv ▸ hv, by subst hxv; exact hxw⟩,
    fun ⟨hx, hxw⟩ ↦ ⟨x.1, hx, rfl, hxw⟩⟩

private lemma image_fst_edgeLiftFinset [DecidableEq V] [DecidableEq W] (H : SimpleGraph W)
    [Fintype Hᶜ.edgeSet] (e : Sym2 V) (f : ↥e.toFinset → Hᶜ.edgeFinset) :
    (edgeLiftFinset H e f).image Prod.fst = e.toFinset := by
  ext v; simp only [mem_image, Prod.exists, mem_edgeLiftFinset]
  refine ⟨fun ⟨a, _, ⟨ha, _⟩, hav⟩ ↦ hav ▸ ha, fun hv ↦ ?_⟩
  obtain ⟨w₁, _, _, _, _, hto⟩ := exists_endpoints_of_mem_edgeFinset (f ⟨v, hv⟩).2
  exact ⟨v, w₁, ⟨hv, by simp [hto]⟩, rfl⟩

private lemma card_regime_two [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype G.edgeSet] :
    (indC4RegimeFinset G H 2).card = G.edgeFinset.card * nonEdgeCount H ^ 2 := by
  classical
  let pieces : {e : Sym2 V // e ∈ G.edgeFinset} → Finset (Finset (V × W)) :=
    fun e ↦ Finset.univ.image (edgeLiftFinset H e.1)
  have heq : indC4RegimeFinset G H 2 = G.edgeFinset.attach.biUnion pieces := by
    ext S
    simp only [mem_indC4RegimeFinset, mem_biUnion, mem_attach, true_and, Subtype.exists, pieces,
      mem_image, mem_univ]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e⟩, hcard2⟩
      have hcard_ne1 : (S.image Prod.fst).card ≠ 1 := by omega
      have hq := card_image_fst_eq_ite_of_ne_one e hcard_ne1
      rw [hcard2] at hq
      have h02_eq : (e 0).1.1 = (e 2).1.1 := by
        by_contra h; simp [h] at hq; split_ifs at hq <;> omega
      have h13_eq : (e 1).1.1 = (e 3).1.1 := by by_contra h; simp [h02_eq, h] at hq
      have h01 := ne_fst_of_adj_of_card_ne_one e hcard_ne1 (by decide : (cycleGraph 4).Adj 0 1)
      let u₁ := (e 0).1.1; let u₂ := (e 1).1.1
      have hadj12 : G.Adj u₁ u₂ :=
        (lexProd_adj_of_ne_fst h01).mp (e.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 0 1))
      obtain ⟨hsnd02_ne, hsnd02_nadj⟩ :=
        snd_ne_and_not_adj_of_same_fst e hcard_ne1 (by decide : (0 : Fin 4) ≠ 2) h02_eq
      obtain ⟨hsnd13_ne, hsnd13_nadj⟩ :=
        snd_ne_and_not_adj_of_same_fst e hcard_ne1 (by decide : (1 : Fin 4) ≠ 3) h13_eq
      let d₁ : Hᶜ.edgeFinset :=
        ⟨s((e 0).1.2, (e 2).1.2), mem_edgeFinset.mpr ⟨hsnd02_ne, hsnd02_nadj⟩⟩
      let d₂ : Hᶜ.edgeFinset :=
        ⟨s((e 1).1.2, (e 3).1.2), mem_edgeFinset.mpr ⟨hsnd13_ne, hsnd13_nadj⟩⟩
      let f : ↥s(u₁, u₂).toFinset → Hᶜ.edgeFinset := fun v ↦ if v.1 = u₁ then d₁ else d₂
      refine ⟨s(u₁, u₂), mem_edgeFinset.mpr hadj12, f, ?_⟩
      ext ⟨x, w⟩
      rw [mem_edgeLiftFinset, mem_iff_quadruple_of_iso_cycleGraph_four e]
      simp only [Prod.ext_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨hx, hw⟩
        have hx' : x = u₁ ∨ x = u₂ := by simpa [Sym2.toFinset_mk_eq] using hx
        rcases hx' with rfl | rfl
        · dsimp only [f] at hw
          simp only [↓reduceIte, d₁, Sym2.toFinset_mk_eq, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          exacts [Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨h02_eq, rfl⟩))]
        · dsimp only [f, u₁, u₂] at hw
          simp only [h01.symm, ↓reduceIte, d₂, Sym2.toFinset_mk_eq, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          exacts [Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inr ⟨h13_eq, rfl⟩))]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨by simp [Sym2.toFinset_mk_eq, u₁], by simp [f, u₁, d₁]⟩
        · exact ⟨by simp [Sym2.toFinset_mk_eq, u₂], by simp [f, u₁, u₂, h01.symm, d₂]⟩
        · exact ⟨by simp [Sym2.toFinset_mk_eq, u₁, ← h02_eq], by simp [f, u₁, ← h02_eq, d₁]⟩
        · exact ⟨by simp [Sym2.toFinset_mk_eq, u₂, ← h13_eq],
            by simp [f, u₁, ← h13_eq, h01.symm, d₂]⟩
    · rintro ⟨eG, heG, f, rfl⟩
      obtain ⟨u₁, u₂, hu₁₂, hadjG, _, htoG⟩ := exists_endpoints_of_mem_edgeFinset heG
      have hu₁_mem : u₁ ∈ eG.toFinset := by simp [htoG]
      have hu₂_mem : u₂ ∈ eG.toFinset := by simp [htoG]
      obtain ⟨a₁, b₁, hab₁, hc₁, _, hto₁⟩ :=
        exists_endpoints_of_mem_edgeFinset (f ⟨u₁, hu₁_mem⟩).2
      obtain ⟨a₂, b₂, hab₂, hc₂, _, hto₂⟩ :=
        exists_endpoints_of_mem_edgeFinset (f ⟨u₂, hu₂_mem⟩).2
      have hna₁ : ¬ H.Adj a₁ b₁ := ((SimpleGraph.compl_adj H a₁ b₁).mp hc₁).2
      have hna₂ : ¬ H.Adj a₂ b₂ := ((SimpleGraph.compl_adj H a₂ b₂).mp hc₂).2
      have hS_quad : ∀ x, x ∈ edgeLiftFinset H eG f ↔
          x = (u₁, a₁) ∨ x = (u₂, a₂) ∨ x = (u₁, b₁) ∨ x = (u₂, b₂) := by
        rintro ⟨x, w⟩; rw [mem_edgeLiftFinset]; simp only [Prod.ext_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨hx, hw⟩
          have hx' : x = u₁ ∨ x = u₂ := by simpa using (htoG ▸ hx : x ∈ ({u₁, u₂} : Finset V))
          rcases hx' with rfl | rfl
          · have hw' : w = a₁ ∨ w = b₁ := by simpa using (hto₁ ▸ hw : w ∈ ({a₁, b₁} : Finset W))
            rcases hw' with rfl | rfl
            exacts [Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))]
          · have hw' : w = a₂ ∨ w = b₂ := by simpa using (hto₂ ▸ hw : w ∈ ({a₂, b₂} : Finset W))
            rcases hw' with rfl | rfl
            exacts [Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))]
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [⟨hu₁_mem, by rw [hto₁]; simp⟩, ⟨hu₂_mem, by rw [hto₂]; simp⟩,
            ⟨hu₁_mem, by rw [hto₁]; simp⟩, ⟨hu₂_mem, by rw [hto₂]; simp⟩]
      exact ⟨nonempty_iso_cycleGraph_four_of_quadruple hS_quad
          (fun h ↦ hab₁ (Prod.ext_iff.mp h).2) (fun h ↦ hab₂ (Prod.ext_iff.mp h).2)
          (fun h ↦ hna₁ (lexProd_adj_same_fst.mp h)) (fun h ↦ hna₂ (lexProd_adj_same_fst.mp h))
          (Or.inl hadjG) (Or.inl hadjG.symm) (Or.inl hadjG) (Or.inl hadjG.symm),
        by rw [image_fst_edgeLiftFinset, htoG, Finset.card_pair hu₁₂]⟩
  have hdisj : (G.edgeFinset.attach : Set {e // e ∈ G.edgeFinset}).PairwiseDisjoint pieces :=
    fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
      simp only [pieces, mem_image, mem_univ, true_and] at hS₁ hS₂
      rcases hS₁ with ⟨f₁, rfl⟩; rcases hS₂ with ⟨f₂, h2⟩
      exact hne <| Subtype.ext <| Sym2.ext fun v ↦ by
        rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, ← image_fst_edgeLiftFinset H e₁.1 f₁, ← h2,
          image_fst_edgeLiftFinset]
  rw [heq, Finset.card_biUnion hdisj]
  have hpiece : ∀ e ∈ G.edgeFinset.attach, (pieces e).card = nonEdgeCount H ^ 2 := by
    rintro ⟨e, he⟩ _
    obtain ⟨u₁, u₂, hu₁₂, _, _, hto⟩ := exists_endpoints_of_mem_edgeFinset he
    have he_card : e.toFinset.card = 2 := by rw [hto, Finset.card_pair hu₁₂]
    rw [Finset.card_image_of_injective _ (fun f₁ f₂ h ↦ funext fun v ↦
      Subtype.ext <| Sym2.ext fun w ↦ by
        rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset]
        simpa [mem_edgeLiftFinset, v.2] using Finset.ext_iff.mp h (v.1, w)),
      Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, he_card,
      ← nonEdgeCount_def H]
  rw [Finset.sum_congr rfl hpiece, Finset.sum_const, Finset.card_attach, smul_eq_mul]

end Helpers

public section

variable {V W : Type*}

/-- Exact count of unlabeled induced `4`-cycles (`cycleGraph 4`) in the graph composition
`G.lexProd H` of two finite simple graphs `G` and `H`:
`T(G[H]) = |V| * T(H) + T(G) * |W|^4 + P_3(G) * m^c(H) * |W|^2 + |E(G)| * m^c(H)^2`. -/
theorem inducedCycleFourCount_lexProd [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [Fintype G.edgeSet] :
    inducedCycleFourCount (G.lexProd H) =
      Fintype.card V * inducedCycleFourCount H +
      inducedCycleFourCount G * Fintype.card W ^ 4 +
      inducedPathThreeCount G * nonEdgeCount H * Fintype.card W ^ 2 +
      G.edgeFinset.card * nonEdgeCount H ^ 2 := by
  classical
  let C := indC4Finset (G.lexProd H)
  let C₁ := indC4RegimeFinset G H 1
  let C₄ := indC4RegimeFinset G H 4
  let C₃ := indC4RegimeFinset G H 3
  let C₂ := indC4RegimeFinset G H 2
  have hpart : C = C₁ ∪ C₄ ∪ C₃ ∪ C₂ := by
    ext S
    simp only [C, C₁, C₄, C₃, C₂, mem_union, mem_indC4RegimeFinset, ← mem_indC4Finset]
    refine ⟨fun hS ↦ ?_, ?_⟩
    · rcases card_image_fst_cases hS with h1 | h4 | h3 | h2
      exacts [Or.inl (Or.inl (Or.inl ⟨hS, h1⟩)), Or.inl (Or.inl (Or.inr ⟨hS, h4⟩)),
        Or.inl (Or.inr ⟨hS, h3⟩), Or.inr ⟨hS, h2⟩]
    · rintro (((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
  have hd14 : Disjoint C₁ C₄ := Finset.disjoint_left.mpr fun S h1 h4 ↦ by
    have := (mem_indC4RegimeFinset.mp h1).2; have := (mem_indC4RegimeFinset.mp h4).2; omega
  have hd14_3 : Disjoint (C₁ ∪ C₄) C₃ := Finset.disjoint_left.mpr fun S h14 h3 ↦ by
    have := (mem_indC4RegimeFinset.mp h3).2
    rcases mem_union.mp h14 with h1 | h4 <;>
      [have := (mem_indC4RegimeFinset.mp h1).2; have := (mem_indC4RegimeFinset.mp h4).2] <;> omega
  have hd143_2 : Disjoint (C₁ ∪ C₄ ∪ C₃) C₂ := Finset.disjoint_left.mpr fun S h143 h2 ↦ by
    have := (mem_indC4RegimeFinset.mp h2).2
    rcases mem_union.mp h143 with (h14 | h3)
    · rcases mem_union.mp h14 with h1 | h4 <;>
        [have := (mem_indC4RegimeFinset.mp h1).2;
          have := (mem_indC4RegimeFinset.mp h4).2] <;> omega
    · have := (mem_indC4RegimeFinset.mp h3).2; omega
  rw [← card_indC4Finset (G.lexProd H)]
  change C.card = _
  rw [hpart, Finset.card_union_of_disjoint hd143_2, Finset.card_union_of_disjoint hd14_3,
    Finset.card_union_of_disjoint hd14,
    card_regime_one G H, card_regime_four G H, card_regime_three G H, card_regime_two G H]

end

end Papers.arxiv_2207_13007
