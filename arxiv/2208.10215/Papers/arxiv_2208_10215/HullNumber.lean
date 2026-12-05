module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neethu P. K., Ullas Chandran S. V.,
   Julliano R. Nascimento, "On the monophonic convexity in complementary prisms",
   arXiv:2208.10215 (v1), https://arxiv.org/abs/2208.10215. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2208_10215.Preliminaries

import Papers.arxiv_2208_10215.MonophonicNumber
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Monophonic Hull Number of Complementary Prisms

This module formalizes Section 5 of *On the monophonic convexity in complementary
prisms* (`arXiv:2208.10215v1`) by Neethu P. K., Ullas Chandran S. V., and Julliano R. Nascimento
under standard Lean axioms, determining the monophonic hull number `h_m(G\overline{G})` of the
complementary prism `G.complementaryPrism` for both disconnected and connected finite graphs.

## Main declarations

- `Papers.arxiv_2208_10215.trivialComponentCount`: the number `t` of trivial (isolated-vertex)
  connected components of `G`, accompanied by
  `Papers.arxiv_2208_10215.trivialComponentCount_eq_card_trivial_components` identifying it with
  the cardinality of `{C : G.ConnectedComponent // Nat.card C.supp = 1}`.
- `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_of_disconnected`: complete
  formula for `G.complementaryPrism.monophonicHullNum` when `G` is disconnected (`2` when `t = 0`,
  `t` when `G = ⊥`, and `t + 1` when `1 ≤ t` and `G ≠ ⊥`), together with the individual case
  theorems
  `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_of_disconnected_of_zero`,
  `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_bot`, and
  `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_of_disconnected_of_ne_bot`.
- `Papers.arxiv_2208_10215.edgelessTwo`,
  `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_edgelessTwo`,
  `Papers.arxiv_2208_10215.counterexample_thm_hull_disconnected`: explicit verification on
  `\overline{K_2}` (`t = 2`, `h_m(\overline{K_2} K_2) = 2 ≠ 3`).
- `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_cycleGraph_five` and
  `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_of_connected`: evaluation
  `h_m(C_5\overline{C_5}) = 2` and `h_m(G\overline{G}) = 2` whenever both `G` and `Gᶜ` are
  connected.

## Source correspondence

- `main.tex` (`arXiv:2208.10215v1`, Section `\label{hull}`):
  - `\label{thm:hull-disconnected}`:
    `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_of_disconnected`,
    `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_of_disconnected_of_zero`,
    `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_bot`,
    `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_of_disconnected_of_ne_bot`
  - `\label{thm:hull-connected}`:
    `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_cycleGraph_five`,
    `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_of_connected`

## Formalization Notes

- In `\label{thm:hull-disconnected}` (`arXiv:2208.10215v1`, lines 376–392), for a disconnected
  graph `G` with `t ≥ 1` trivial components, the source states `h_m(G\overline{G}) = t + 1`
  unconditionally because its proof assumes at least one nontrivial component exists so that
  `[\{v_1, \dots, v_t\}]_{G\overline{G}} = \{v_i, \overline{v}_i : 1 \le i \le t\}` is a proper
  subset of `V(G\overline{G})`. When all components of `G` are trivial (`G = ⊥` on `t ≥ 2`
  vertices), `\{v_i, \overline{v}_i : 1 \le i \le t\} = V(G\overline{G})` and the set
  `\{v_1, \dots, v_t\}` already spans `V(G\overline{G})`, giving `h_m(G\overline{G}) = t` rather
  than `t + 1`. This boundary case is formalized in `monophonicHullNum_complementaryPrism_bot` and
  witnessed on `edgelessTwo` (`\overline{K_2}`) in `counterexample_thm_hull_disconnected`.
-/

public section

namespace Papers.arxiv_2208_10215

open SimpleGraph

/-! ### 1. Trivial Component Count and Induced-Path Helpers -/

section TrivialComponents

variable {V : Type*}

/-- The number `t` of trivial (isolated-vertex) connected components of `G`, defined as the
cardinality of `{v : V // G.neighborSet v = ∅}`. -/
noncomputable def trivialComponentCount (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // G.neighborSet v = ∅}

/-- Definitional equality for `trivialComponentCount`. -/
theorem trivialComponentCount_def (G : SimpleGraph V) :
    trivialComponentCount G = Nat.card {v : V // G.neighborSet v = ∅} := by
  rfl

private lemma supp_connectedComponentMk_eq_singleton_of_neighborSet_eq_empty {G : SimpleGraph V}
    {v : V} (hv : G.neighborSet v = ∅) : (G.connectedComponentMk v).supp = {v} := by
  ext w
  rw [ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hr : G.Reachable v w :=
    (G.connectedComponentMk v).reachable_of_mem_supp
      (by rw [ConnectedComponent.mem_supp_iff]) (by rwa [ConnectedComponent.mem_supp_iff])
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | @cons _ b _ hab _ =>
    have hb : b ∈ G.neighborSet v := hab
    rw [hv] at hb
    exact hb.elim

private noncomputable def isolatedEquivTrivialComponent [Finite V] (G : SimpleGraph V) :
    {v : V // G.neighborSet v = ∅} ≃ {C : G.ConnectedComponent // Nat.card C.supp = 1} where
  toFun v := ⟨G.connectedComponentMk v.1, by
    rw [supp_connectedComponentMk_eq_singleton_of_neighborSet_eq_empty v.2]
    exact Nat.card_unique⟩
  invFun C := by
    let v := C.1.exists_rep.choose
    have hvC : v ∈ C.1.supp :=
      (C.1.mem_supp_iff v).mpr C.1.exists_rep.choose_spec
    refine ⟨v, Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    have hvw : G.Adj v w := hw
    have hwC : w ∈ C.1.supp := C.1.mem_supp_of_adj_mem_supp hvC hvw
    let _ := Fintype.ofFinite C.1.supp
    have hcard : Fintype.card C.1.supp ≤ 1 := by
      have hc := C.2
      rw [Nat.card_eq_fintype_card] at hc
      omega
    have heq : (⟨v, hvC⟩ : C.1.supp) = ⟨w, hwC⟩ := Fintype.card_le_one_iff.mp hcard _ _
    exact hvw.ne (congrArg Subtype.val heq)
  left_inv v := by
    ext
    dsimp only
    have hsupp := supp_connectedComponentMk_eq_singleton_of_neighborSet_eq_empty v.2
    have hvC : (G.connectedComponentMk v.1).exists_rep.choose ∈
        (G.connectedComponentMk v.1).supp :=
      ((G.connectedComponentMk v.1).mem_supp_iff _).mpr
        (G.connectedComponentMk v.1).exists_rep.choose_spec
    rw [hsupp, Set.mem_singleton_iff] at hvC
    exact hvC
  right_inv C := by
    ext1
    exact C.1.exists_rep.choose_spec

/-- On a finite vertex type `V`, `trivialComponentCount G` equals the number of connected
components of `G` of order `1`. -/
theorem trivialComponentCount_eq_card_trivial_components [Finite V] (G : SimpleGraph V) :
    trivialComponentCount G = Nat.card {C : G.ConnectedComponent // Nat.card C.supp = 1} := by
  rw [trivialComponentCount_def]
  exact Nat.card_congr (isolatedEquivTrivialComponent G)

/-- Every monophonic hull set of `G.complementaryPrism` contains all isolated vertices of `G` in
the `G`-copy, so `trivialComponentCount G ≤ G.complementaryPrism.monophonicHullNum`. -/
theorem trivialComponentCount_le_monophonicHullNum_complementaryPrism [Finite V]
    (G : SimpleGraph V) :
    trivialComponentCount G ≤ G.complementaryPrism.monophonicHullNum := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨S, hS, hcard⟩ := G.complementaryPrism.exists_finset_isMonophonicHullSet_card_eq
  rw [← hcard, trivialComponentCount_def, Nat.card_eq_fintype_card]
  have hinj : Function.Injective
      (fun v : {v : V // G.neighborSet v = ∅} ↦ (Sum.inl v.1 : V ⊕ V)) :=
    fun a b hab ↦ Subtype.ext (Sum.inl.inj hab)
  let I : Finset (V ⊕ V) := Finset.univ.map ⟨_, hinj⟩
  have hsub : I ⊆ S := by
    intro x hx
    simp only [I, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
    obtain ⟨v, rfl⟩ := hx
    have hsimp : G.complementaryPrism.IsSimplicial (.inl v.1) :=
      (G.isSimplicial_complementaryPrism_inl_iff v.1).mpr v.2
    exact simplicial_mem_of_isMonophonicHullSet hS hsimp
  calc
    Fintype.card {v : V // G.neighborSet v = ∅} = I.card := by simp [I]
    _ ≤ S.card := Finset.card_le_card hsub

end TrivialComponents

section PrismHullHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma isInducedPath_complementaryPrism_inr_inl_inl_inr {z w : V} (hzw : G.Adj z w) :
    (Walk.cons (by simp : G.complementaryPrism.Adj (.inr z) (.inl z))
      (Walk.cons (by simp [hzw] : G.complementaryPrism.Adj (.inl z) (.inl w))
        (Walk.cons (by simp :
          G.complementaryPrism.Adj (.inl w) (.inr w)) .nil))).IsInducedPath := by
  have hzw_ne : z ≠ w := hzw.ne
  rw [Walk.isInducedPath_iff_getVert]
  refine ⟨fun i j hij ↦ ?_, fun i j hi hj hadj ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [hzw_ne.symm]
  · simp only [Walk.length_cons, Walk.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all [hzw_ne.symm, G.adj_comm]

private lemma inr_mem_of_adj_of_not_reachable {H : Set (V ⊕ V)}
    (hH : G.complementaryPrism.IsMonophonicConvex H) {u v w : V} (huv : G.Adj u v)
    (hu : .inr u ∈ H) (hv : .inr v ∈ H) (hnr : ¬ G.Reachable u w) : .inr w ∈ H := by
  have huw_ne : u ≠ w := fun h ↦ hnr (h ▸ Reachable.refl u)
  have hvw_ne : v ≠ w := fun h ↦ hnr (h ▸ huv.reachable)
  have huw : ¬ G.Adj u w := fun h ↦ hnr h.reachable
  have hvw : ¬ G.Adj v w := fun h ↦ hnr (huv.reachable.trans h.reachable)
  have hp := isInducedPath_complementaryPrism_three_inr huv huw_ne hvw_ne huw hvw
  exact isMonophonicConvex_iff_forall_isInducedPath.mp hH hu hv hp (by simp)

private lemma inl_mem_of_adj_of_inr_mem {H : Set (V ⊕ V)}
    (hH : G.complementaryPrism.IsMonophonicConvex H) {z w : V} (hzw : G.Adj z w)
    (hz : .inr z ∈ H) (hw : .inr w ∈ H) : .inl z ∈ H := by
  have hp := isInducedPath_complementaryPrism_inr_inl_inl_inr hzw
  exact isMonophonicConvex_iff_forall_isInducedPath.mp hH hz hw hp (by simp)

private lemma exists_not_reachable_of_not_connected [Nonempty V] (hG : ¬ G.Connected) :
    ∃ u v : V, ¬ G.Reachable u v := by
  by_contra! hall
  exact hG ⟨hall⟩

private lemma two_le_monophonicHullNum_complementaryPrism [Finite V] [Nonempty V]
    (G : SimpleGraph V) : 2 ≤ G.complementaryPrism.monophonicHullNum := by
  let _ := Fintype.ofFinite V
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hcard : 2 ≤ Nat.card (V ⊕ V) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum]
    omega
  exact G.complementaryPrism.two_le_monophonicHullNum hcard

private lemma mem_support_append_right {W : Type*} {K : SimpleGraph W} {a b c x : W}
    (p : K.Walk a b) (q : K.Walk b c) (hx : x ∈ q.support) : x ∈ (p.append q).support := by
  rw [Walk.support_append, List.mem_append]
  cases q with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact Or.inl (hx ▸ p.end_mem_support)
  | cons _ q' =>
    simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx_tail
    · exact Or.inl p.end_mem_support
    · exact Or.inr hx_tail

private def isolatedPairSet (G : SimpleGraph V) : Set (V ⊕ V) :=
  {x | G.neighborSet (Sum.elim id id x) = ∅}

private lemma inr_of_adj_isolatedPairSet {u x : V ⊕ V} (hu : u ∈ isolatedPairSet G)
    (hx : x ∉ isolatedPairSet G) (hadj : G.complementaryPrism.Adj u x) :
    ∃ y : V, G.neighborSet y = ∅ ∧ u = .inr y := by
  cases u with
  | inl y =>
    have hy : G.neighborSet y = ∅ := hu
    cases x with
    | inl w =>
      rw [complementaryPrism_adj_inl] at hadj
      have hw : w ∈ G.neighborSet y := hadj
      rw [hy] at hw
      exact hw.elim
    | inr w =>
      rw [complementaryPrism_adj_inl_inr] at hadj
      subst hadj
      exact (hx hy).elim
  | inr y =>
    exact ⟨y, hu, rfl⟩

private lemma isMonophonicConvex_isolatedPairSet (G : SimpleGraph V) :
    G.complementaryPrism.IsMonophonicConvex (isolatedPairSet G) := by
  classical
  rw [isMonophonicConvex_iff_forall_isInducedPath]
  intro a b ha hb p hp z hz
  by_contra hz_not
  obtain ⟨k₀, rfl, hk₀_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hex₁ : ∃ k, k ≤ p.length ∧ p.getVert k ∉ isolatedPairSet G := ⟨k₀, hk₀_le, hz_not⟩
  let k₁ := Nat.find hex₁
  have hk₁_spec := Nat.find_spec hex₁
  have hk₁_le : k₁ ≤ p.length := hk₁_spec.1
  have hk₁_not : p.getVert k₁ ∉ isolatedPairSet G := hk₁_spec.2
  have hk₁_ne_zero : k₁ ≠ 0 := by
    intro hk0
    rw [hk0, p.getVert_zero] at hk₁_not
    exact hk₁_not ha
  have hk₁_lt_len : k₁ < p.length := by
    refine lt_of_le_of_ne hk₁_le fun hlen ↦ ?_
    rw [hlen, p.getVert_length] at hk₁_not
    exact hk₁_not hb
  have hk₁_prev_mem : p.getVert (k₁ - 1) ∈ isolatedPairSet G := by
    by_contra hprev
    exact Nat.find_min hex₁ (by omega : k₁ - 1 < k₁) ⟨by omega, hprev⟩
  have hex₂ : ∃ m, k₁ < m ∧ m ≤ p.length ∧ p.getVert m ∈ isolatedPairSet G :=
    ⟨p.length, hk₁_lt_len, le_rfl, p.getVert_length.symm ▸ hb⟩
  let m := Nat.find hex₂
  have hm_spec := Nat.find_spec hex₂
  have hm_gt : k₁ < m := hm_spec.1
  have hm_le : m ≤ p.length := hm_spec.2.1
  have hm_mem : p.getVert m ∈ isolatedPairSet G := hm_spec.2.2
  have hm_prev_not : p.getVert (m - 1) ∉ isolatedPairSet G := by
    by_cases hmk : m - 1 = k₁
    · exact hmk ▸ hk₁_not
    · intro hprev
      exact Nat.find_min hex₂ (by omega : m - 1 < m) ⟨by omega, by omega, hprev⟩
  have hadj₁ : G.complementaryPrism.Adj (p.getVert (k₁ - 1)) (p.getVert k₁) := by
    have hsucc : k₁ - 1 + 1 = k₁ := by omega
    simpa [hsucc] using p.adj_getVert_succ (by omega : k₁ - 1 < p.length)
  have hadj₂ : G.complementaryPrism.Adj (p.getVert m) (p.getVert (m - 1)) := by
    have hsucc : m - 1 + 1 = m := by omega
    have h := p.adj_getVert_succ (by omega : m - 1 < p.length)
    rw [hsucc] at h
    exact h.symm
  obtain ⟨y₁, hy₁, hget₁⟩ := inr_of_adj_isolatedPairSet hk₁_prev_mem hk₁_not hadj₁
  obtain ⟨y₂, _, hget₂⟩ := inr_of_adj_isolatedPairSet hm_mem hm_prev_not hadj₂
  have hy_ne : y₁ ≠ y₂ := by
    intro hy_eq
    have hget_eq : p.getVert (k₁ - 1) = p.getVert m := by rw [hget₁, hget₂, hy_eq]
    have hinj := (Walk.isInducedPath_iff_getVert.mp hp).1
    have hfin : (⟨k₁ - 1, by omega⟩ : Fin (p.length + 1)) = ⟨m, by omega⟩ := hinj hget_eq
    have hval : k₁ - 1 = m := congrArg Fin.val hfin
    omega
  have hnadj : ¬ G.Adj y₁ y₂ := by
    intro hadj
    have hmem : y₂ ∈ G.neighborSet y₁ := hadj
    rw [hy₁] at hmem
    exact hmem.elim
  have hchord : G.complementaryPrism.Adj (p.getVert (k₁ - 1)) (p.getVert m) := by
    rw [hget₁, hget₂, complementaryPrism_adj_inr, compl_adj]
    exact ⟨hy_ne, hnadj⟩
  rcases (hp.adj_getVert_iff (by omega) hm_le).mp hchord with h1 | h2 <;> omega

end PrismHullHelpers

/-! ### 2. Disconnected Base Graphs -/

section DisconnectedHull

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- When `G` is a nonempty disconnected graph with no trivial components
(`trivialComponentCount G = 0`), `G.complementaryPrism.monophonicHullNum = 2`. -/
theorem monophonicHullNum_complementaryPrism_of_disconnected_of_zero [Nonempty V]
    (hG : ¬ G.Connected) (ht : trivialComponentCount G = 0) :
    G.complementaryPrism.monophonicHullNum = 2 := by
  classical
  have hno_iso : ∀ z : V, ∃ w : V, G.Adj z w := by
    intro z
    by_contra! hnone
    have hz_empty : G.neighborSet z = ∅ := Set.eq_empty_iff_forall_notMem.mpr hnone
    have hpos : 0 < trivialComponentCount G := by
      rw [trivialComponentCount_def]
      have : Nonempty {v : V // G.neighborSet v = ∅} := ⟨⟨z, hz_empty⟩⟩
      exact Nat.card_pos
    omega
  obtain ⟨u, x, hux_nr⟩ := exists_not_reachable_of_not_connected hG
  obtain ⟨v, huv⟩ := hno_iso u
  obtain ⟨y, hxy⟩ := hno_iso x
  let S : Finset (V ⊕ V) := {.inr u, .inr v}
  have hS_card : S.card = 2 := Finset.card_pair (by simp [huv.ne])
  let H : Set (V ⊕ V) := G.complementaryPrism.monophonicHull (S : Set (V ⊕ V))
  have hH_conv : G.complementaryPrism.IsMonophonicConvex H :=
    G.complementaryPrism.isMonophonicConvex_monophonicHull _
  have hu_mem : .inr u ∈ H := G.complementaryPrism.subset_monophonicHull _ (by simp [S])
  have hv_mem : .inr v ∈ H := G.complementaryPrism.subset_monophonicHull _ (by simp [S])
  have hx_mem : .inr x ∈ H :=
    inr_mem_of_adj_of_not_reachable hH_conv huv hu_mem hv_mem hux_nr
  have huy_nr : ¬ G.Reachable u y := fun hr ↦ hux_nr (hr.trans hxy.symm.reachable)
  have hy_mem : .inr y ∈ H :=
    inr_mem_of_adj_of_not_reachable hH_conv huv hu_mem hv_mem huy_nr
  have hall_inr : ∀ w : V, .inr w ∈ H := by
    intro w
    by_cases huw : G.Reachable u w
    · have hxw_nr : ¬ G.Reachable x w := fun hxw ↦ hux_nr (huw.trans hxw.symm)
      exact inr_mem_of_adj_of_not_reachable hH_conv hxy hx_mem hy_mem hxw_nr
    · exact inr_mem_of_adj_of_not_reachable hH_conv huv hu_mem hv_mem huw
  have hall_inl : ∀ z : V, .inl z ∈ H := by
    intro z
    obtain ⟨w, hzw⟩ := hno_iso z
    exact inl_mem_of_adj_of_inr_mem hH_conv hzw (hall_inr z) (hall_inr w)
  have hS_hull : G.complementaryPrism.IsMonophonicHullSet (S : Set (V ⊕ V)) := by
    rw [isMonophonicHullSet_iff]
    ext p
    simp only [Set.mem_univ, iff_true]
    cases p with
    | inl z => exact hall_inl z
    | inr z => exact hall_inr z
  have hle : G.complementaryPrism.monophonicHullNum ≤ 2 :=
    hS_card ▸ hS_hull.monophonicHullNum_le_card
  exact le_antisymm hle (two_le_monophonicHullNum_complementaryPrism G)

/-- For an edgeless graph `G = ⊥` on a finite type `V` with `¬ G.Connected` and `[Nonempty V]`
(so `2 ≤ Nat.card V` and all components are trivial),
`G.complementaryPrism.monophonicHullNum = trivialComponentCount G`. -/
theorem monophonicHullNum_complementaryPrism_bot [Nonempty V]
    (hG : ¬ G.Connected) (hbot : G = ⊥) :
    G.complementaryPrism.monophonicHullNum = trivialComponentCount G := by
  classical
  subst hbot
  let _ := Fintype.ofFinite V
  obtain ⟨u₀, v₀, huv_nr⟩ := exists_not_reachable_of_not_connected hG
  have huv_ne : u₀ ≠ v₀ := fun h ↦ huv_nr (h ▸ Reachable.refl u₀)
  have ht_eq : trivialComponentCount (⊥ : SimpleGraph V) = Fintype.card V := by
    rw [trivialComponentCount_def, Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, by simp⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let S : Finset (V ⊕ V) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hS_card : S.card = trivialComponentCount (⊥ : SimpleGraph V) := by
    simp [S, ht_eq]
  have hS_hull : (⊥ : SimpleGraph V).complementaryPrism.IsMonophonicHullSet
      (S : Set (V ⊕ V)) := by
    rw [isMonophonicHullSet_iff]
    ext p
    simp only [Set.mem_univ, iff_true]
    cases p with
    | inl z =>
      exact (⊥ : SimpleGraph V).complementaryPrism.subset_monophonicHull _ (by simp [S])
    | inr z =>
      obtain ⟨w, hzw_ne⟩ : ∃ w : V, z ≠ w := by
        by_cases hzu : z = u₀
        · exact ⟨v₀, hzu ▸ huv_ne⟩
        · exact ⟨u₀, hzu⟩
      have hp := isInducedPath_complementaryPrism_four_of_not_adj (G := (⊥ : SimpleGraph V))
        hzw_ne (by simp)
      have hz_mem : .inl z ∈ (⊥ : SimpleGraph V).complementaryPrism.monophonicHull
          (S : Set (V ⊕ V)) :=
        (⊥ : SimpleGraph V).complementaryPrism.subset_monophonicHull _ (by simp [S])
      have hw_mem : .inl w ∈ (⊥ : SimpleGraph V).complementaryPrism.monophonicHull
          (S : Set (V ⊕ V)) :=
        (⊥ : SimpleGraph V).complementaryPrism.subset_monophonicHull _ (by simp [S])
      exact isMonophonicConvex_iff_forall_isInducedPath.mp
        ((⊥ : SimpleGraph V).complementaryPrism.isMonophonicConvex_monophonicHull _)
        hz_mem hw_mem hp (by simp)
  exact le_antisymm (hS_card ▸ hS_hull.monophonicHullNum_le_card)
    (trivialComponentCount_le_monophonicHullNum_complementaryPrism (⊥ : SimpleGraph V))

/-- When `G` is a disconnected graph possessing at least one trivial component
(`trivialComponentCount G ≠ 0`) and at least one edge (`G ≠ ⊥`),
`G.complementaryPrism.monophonicHullNum = trivialComponentCount G + 1`. -/
theorem monophonicHullNum_complementaryPrism_of_disconnected_of_ne_bot
    (ht : trivialComponentCount G ≠ 0) (hne_bot : G ≠ ⊥) :
    G.complementaryPrism.monophonicHullNum = trivialComponentCount G + 1 := by
  classical
  let _ := Fintype.ofFinite V
  have hex_iso : ∃ v₁ : V, G.neighborSet v₁ = ∅ := by
    have hpos : 0 < Nat.card {v : V // G.neighborSet v = ∅} := by
      rw [← trivialComponentCount_def]
      omega
    obtain ⟨⟨v₁, hv₁⟩⟩ := Nat.card_pos_iff.mp hpos
    exact ⟨v₁, hv₁⟩
  obtain ⟨v₁, hv₁⟩ := hex_iso
  have hex_adj : ∃ u u' : V, G.Adj u u' := by
    by_contra! hall
    refine hne_bot (SimpleGraph.ext ?_)
    exact funext₂ fun a b ↦ propext ⟨fun h ↦ (hall a b h).elim, False.elim⟩
  obtain ⟨u, u', huu'⟩ := hex_adj
  -- Lower bound: `trivialComponentCount G + 1 ≤ G.complementaryPrism.monophonicHullNum`.
  have hlower : trivialComponentCount G + 1 ≤ G.complementaryPrism.monophonicHullNum := by
    obtain ⟨S, hS, hcard⟩ := G.complementaryPrism.exists_finset_isMonophonicHullSet_card_eq
    rw [← hcard]
    let hinj : Function.Injective
        (fun v : {v : V // G.neighborSet v = ∅} ↦ (Sum.inl v.1 : V ⊕ V)) :=
      fun a b hab ↦ Subtype.ext (Sum.inl.inj hab)
    let I : Finset (V ⊕ V) := Finset.univ.map ⟨_, hinj⟩
    have hI_card : I.card = trivialComponentCount G := by
      rw [trivialComponentCount_def, Nat.card_eq_fintype_card]
      simp [I]
    have hI_sub : I ⊆ S := by
      intro x hx
      simp only [I, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
      obtain ⟨v, rfl⟩ := hx
      exact simplicial_mem_of_isMonophonicHullSet hS
        ((G.isSimplicial_complementaryPrism_inl_iff v.1).mpr v.2)
    by_contra! hlt
    have hle : S.card ≤ I.card := by omega
    have hSI : S = I := (Finset.eq_of_subset_of_card_le hI_sub hle).symm
    have hS_sub_T : (S : Set (V ⊕ V)) ⊆ isolatedPairSet G := by
      rw [hSI]
      intro x hx
      simp only [I, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
        Function.Embedding.coeFn_mk] at hx
      obtain ⟨v, rfl⟩ := hx
      exact v.2
    have hHull_sub : G.complementaryPrism.monophonicHull (S : Set (V ⊕ V)) ⊆
        isolatedPairSet G :=
      G.complementaryPrism.monophonicHull_min hS_sub_T (isMonophonicConvex_isolatedPairSet G)
    rw [isMonophonicHullSet_iff.mp hS] at hHull_sub
    have hu_iso : G.neighborSet u = ∅ := hHull_sub (Set.mem_univ (.inl u))
    have hu'_mem : u' ∈ G.neighborSet u := huu'
    rw [hu_iso] at hu'_mem
    exact hu'_mem.elim
  -- Upper bound: `{.inl u} ∪ {.inl v | G.neighborSet v = ∅}` is a monophonic hull set.
  let hinj : Function.Injective
      (fun v : {v : V // G.neighborSet v = ∅} ↦ (Sum.inl v.1 : V ⊕ V)) :=
    fun a b hab ↦ Subtype.ext (Sum.inl.inj hab)
  let I : Finset (V ⊕ V) := Finset.univ.map ⟨_, hinj⟩
  let S₀ : Finset (V ⊕ V) := insert (.inl u) I
  have hu_not_mem_I : (.inl u : V ⊕ V) ∉ I := by
    simp only [I, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      Sum.inl.injEq, not_exists]
    rintro ⟨v, hv⟩ rfl
    have hu'_mem : u' ∈ G.neighborSet v := huu'
    rw [hv] at hu'_mem
    exact hu'_mem.elim
  have hS₀_card : S₀.card = trivialComponentCount G + 1 := by
    rw [Finset.card_insert_of_notMem hu_not_mem_I, trivialComponentCount_def,
      Nat.card_eq_fintype_card]
    simp [I]
  let H : Set (V ⊕ V) := G.complementaryPrism.monophonicHull (S₀ : Set (V ⊕ V))
  have hH_conv : G.complementaryPrism.IsMonophonicConvex H :=
    G.complementaryPrism.isMonophonicConvex_monophonicHull _
  have hu_H : .inl u ∈ H := G.complementaryPrism.subset_monophonicHull _ (by simp [S₀])
  have hiso_H : ∀ v : V, G.neighborSet v = ∅ → .inl v ∈ H := by
    intro v hv
    refine G.complementaryPrism.subset_monophonicHull _ ?_
    simp only [S₀, I, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_map, Finset.coe_univ,
      Set.image_univ, Set.mem_range, Function.Embedding.coeFn_mk]
    exact Or.inr ⟨⟨v, hv⟩, rfl⟩
  have hv₁_H : .inl v₁ ∈ H := hiso_H v₁ hv₁
  have hreach_both : ∀ z : V, G.Reachable u z → .inl z ∈ H ∧ .inr z ∈ H := by
    intro z hrz
    obtain ⟨p, hp, -⟩ := hrz.exists_isInducedPath_length_eq_dist
    have hw_no_adj : ∀ x ∈ p.support, ¬ G.Adj x v₁ := by
      intro x _ hadj
      have hx : x ∈ G.neighborSet v₁ := hadj.symm
      rw [hv₁] at hx
      exact hx.elim
    have hw_not_mem : ∀ x ∈ p.support, x ≠ v₁ := by
      intro x hx hxv
      subst x
      have hrv : G.Reachable v₁ u :=
        (p.reachable_of_mem_support p.start_mem_support hx).symm
      have hu_supp : u ∈ (G.connectedComponentMk v₁).supp := by
        rw [ConnectedComponent.mem_supp_iff]
        exact ConnectedComponent.sound hrv.symm
      rw [supp_connectedComponentMk_eq_singleton_of_neighborSet_eq_empty hv₁,
        Set.mem_singleton_iff] at hu_supp
      subst u
      have hu'_mem : u' ∈ G.neighborSet v₁ := huu'
      rw [hv₁] at hu'_mem
      exact hu'_mem.elim
    have hzw_ne : z ≠ v₁ := hw_not_mem z p.end_mem_support
    have hzw_nadj : ¬ G.Adj z v₁ := hw_no_adj z p.end_mem_support
    have hQ := isInducedPath_complementaryPrism_append_inr_inr_inl
      hp hzw_ne hzw_nadj hw_not_mem hw_no_adj
    refine ⟨isMonophonicConvex_iff_forall_isInducedPath.mp hH_conv hu_H hv₁_H hQ ?_,
      isMonophonicConvex_iff_forall_isInducedPath.mp hH_conv hu_H hv₁_H hQ ?_⟩
    · exact mem_support_append_right _ _ (by simp)
    · exact mem_support_append_right _ _ (by simp)
  have hu_inr_H : .inr u ∈ H := (hreach_both u (Reachable.refl u)).2
  have hu'_inr_H : .inr u' ∈ H := (hreach_both u' huu'.reachable).2
  have hS₀_hull : G.complementaryPrism.IsMonophonicHullSet (S₀ : Set (V ⊕ V)) := by
    rw [isMonophonicHullSet_iff]
    ext q
    simp only [Set.mem_univ, iff_true]
    cases q with
    | inl z =>
      by_cases hrz : G.Reachable u z
      · exact (hreach_both z hrz).1
      · by_cases hz_iso : G.neighborSet z = ∅
        · exact hiso_H z hz_iso
        · obtain ⟨w, hzw⟩ := Set.nonempty_iff_ne_empty.mpr hz_iso
          have hzw' : G.Adj z w := hzw
          have hrw : ¬ G.Reachable u w := fun hr ↦ hrz (hr.trans hzw'.symm.reachable)
          have hz_inr : .inr z ∈ H :=
            inr_mem_of_adj_of_not_reachable hH_conv huu' hu_inr_H hu'_inr_H hrz
          have hw_inr : .inr w ∈ H :=
            inr_mem_of_adj_of_not_reachable hH_conv huu' hu_inr_H hu'_inr_H hrw
          exact inl_mem_of_adj_of_inr_mem hH_conv hzw' hz_inr hw_inr
    | inr z =>
      by_cases hrz : G.Reachable u z
      · exact (hreach_both z hrz).2
      · exact inr_mem_of_adj_of_not_reachable hH_conv huu' hu_inr_H hu'_inr_H hrz
  have hupper : G.complementaryPrism.monophonicHullNum ≤ trivialComponentCount G + 1 :=
    hS₀_card ▸ hS₀_hull.monophonicHullNum_le_card
  exact le_antisymm hupper hlower

attribute [local instance] Classical.propDecidable in
/-- Complete formula for the monophonic hull number of the complementary prism of any nonempty
finite disconnected graph `G`: `2` if `G` has no trivial components, `trivialComponentCount G` if
`G = ⊥`, and `trivialComponentCount G + 1` otherwise. -/
theorem monophonicHullNum_complementaryPrism_of_disconnected [Nonempty V]
    (hG : ¬ G.Connected) :
    G.complementaryPrism.monophonicHullNum =
      if trivialComponentCount G = 0 then 2
      else if G = ⊥ then trivialComponentCount G
      else trivialComponentCount G + 1 := by
  split_ifs with ht hbot
  · exact monophonicHullNum_complementaryPrism_of_disconnected_of_zero hG ht
  · exact monophonicHullNum_complementaryPrism_bot hG hbot
  · exact monophonicHullNum_complementaryPrism_of_disconnected_of_ne_bot ht hbot

end DisconnectedHull

/-! ### 3. Counterexample on `\overline{K_2}` for the All-Trivial Boundary Case -/

section DisconnectedCounterexample

/-- The edgeless graph `\overline{K_2}` on `Fin 2`, consisting of two trivial components. -/
def edgelessTwo : SimpleGraph (Fin 2) :=
  ⊥

/-- Definitional equality for `edgelessTwo`. -/
theorem edgelessTwo_def : edgelessTwo = (⊥ : SimpleGraph (Fin 2)) := by
  rfl

@[simp]
theorem not_edgelessTwo_adj (u v : Fin 2) : ¬ edgelessTwo.Adj u v := by
  rw [edgelessTwo_def]
  simp

/-- The two-vertex edgeless graph `edgelessTwo` is not connected. -/
theorem not_connected_edgelessTwo : ¬ edgelessTwo.Connected := by
  rw [edgelessTwo_def]
  intro hconn
  have hr : (⊥ : SimpleGraph (Fin 2)).Reachable 0 1 := hconn.preconnected 0 1
  rw [reachable_bot] at hr
  exact Fin.zero_ne_one hr

/-- Both vertices of `edgelessTwo` are isolated, so `trivialComponentCount edgelessTwo = 2`. -/
theorem trivialComponentCount_edgelessTwo : trivialComponentCount edgelessTwo = 2 := by
  rw [trivialComponentCount_def, edgelessTwo_def, Nat.card_eq_fintype_card]
  refine Fintype.card_congr
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, by simp⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The complementary prism of `edgelessTwo` (`P_4`) has monophonic hull number `2`. -/
theorem monophonicHullNum_complementaryPrism_edgelessTwo :
    edgelessTwo.complementaryPrism.monophonicHullNum = 2 := by
  rw [monophonicHullNum_complementaryPrism_of_disconnected not_connected_edgelessTwo,
    trivialComponentCount_edgelessTwo, edgelessTwo_def]
  simp

/-- On `edgelessTwo = \overline{K_2}`, `trivialComponentCount edgelessTwo = 2 ≥ 1`, yet
`edgelessTwo.complementaryPrism.monophonicHullNum = 2 ≠ 2 + 1`. -/
theorem counterexample_thm_hull_disconnected :
    edgelessTwo.complementaryPrism.monophonicHullNum ≠
      if trivialComponentCount edgelessTwo = 0 then 2
      else trivialComponentCount edgelessTwo + 1 := by
  rw [monophonicHullNum_complementaryPrism_edgelessTwo, trivialComponentCount_edgelessTwo]
  decide

end DisconnectedCounterexample

/-! ### 4. Connected Base Graphs with Connected Complement -/

section ConnectedHull

/-- The complementary prism of the `5`-cycle `SimpleGraph.cycleGraph 5` (the Petersen graph) has
monophonic hull number `2`, witnessed in two monophonic steps by `{.inl 0, .inl 3}`. -/
theorem monophonicHullNum_complementaryPrism_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).complementaryPrism.monophonicHullNum = 2 := by
  let C5 := SimpleGraph.cycleGraph 5
  let S : Finset (Fin 5 ⊕ Fin 5) := {.inl 0, .inl 3}
  have hS_card : S.card = 2 := by decide
  let H : Set (Fin 5 ⊕ Fin 5) := C5.complementaryPrism.monophonicHull (S : Set (Fin 5 ⊕ Fin 5))
  have hH_conv : C5.complementaryPrism.IsMonophonicConvex H :=
    C5.complementaryPrism.isMonophonicConvex_monophonicHull _
  have h0_H : (.inl 0 : Fin 5 ⊕ Fin 5) ∈ H :=
    C5.complementaryPrism.subset_monophonicHull _ (by simp [S])
  have h3_H : (.inl 3 : Fin 5 ⊕ Fin 5) ∈ H :=
    C5.complementaryPrism.subset_monophonicHull _ (by simp [S])
  -- Step 1a: the induced `P_4` `0 — 1 — 2 — 3` puts `.inl i` and `.inr i` (`i = 0,1,2,3`) in `H`.
  let p₄ : C5.Walk 0 3 :=
    Walk.cons (by decide : C5.Adj 0 1)
      (Walk.cons (by decide : C5.Adj 1 2)
        (Walk.cons (by decide : C5.Adj 2 3) .nil))
  have hp₄ : p₄.IsInducedPath := by
    rw [Walk.isInducedPath_iff_getVert]
    refine ⟨fun i j hij ↦ ?_, fun i j hi hj hadj ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> revert hij <;> decide
    · simp only [p₄, Walk.length_cons, Walk.length_nil] at hi hj
      interval_cases i <;> interval_cases j <;> revert hadj <;> decide
  have hp₄_sub :
      (Sum.inl '' {v : Fin 5 | v ∈ p₄.support}) ∪ (Sum.inr '' {v : Fin 5 | v ∈ p₄.support}) ⊆ H :=
    (monophonic_p4_subset_monophonicInterval hp₄ rfl).trans
      (isMonophonicConvex_iff.mp hH_conv h0_H h3_H)
  -- Step 1b: the induced `P_3` `0 — 4 — 3` puts `.inl 4` in `H`.
  let p₃ : C5.Walk 0 3 :=
    Walk.cons (by decide : C5.Adj 0 4) (Walk.cons (by decide : C5.Adj 4 3) .nil)
  have hp₃_base : p₃.IsInducedPath := (Walk.isInducedPath_cons_cons_nil_iff _ _).mpr (by decide)
  have hp₃ : (p₃.map C5.complementaryPrismInl.toHom).IsInducedPath :=
    hp₃_base.map_embedding C5.complementaryPrismInl
  have h4_supp : (.inl 4 : Fin 5 ⊕ Fin 5) ∈ (p₃.map C5.complementaryPrismInl.toHom).support := by
    rw [Walk.support_map, List.mem_map]
    exact ⟨4, by simp [p₃], rfl⟩
  have h4_inl : (.inl 4 : Fin 5 ⊕ Fin 5) ∈ H :=
    isMonophonicConvex_iff_forall_isInducedPath.mp hH_conv h0_H h3_H hp₃ h4_supp
  -- Step 2: `.inr 1 — .inr 4 — .inr 2` puts `.inr 4` in `H`.
  have h1_inr : (.inr 1 : Fin 5 ⊕ Fin 5) ∈ H := hp₄_sub (Or.inr ⟨1, by simp [p₄], rfl⟩)
  have h2_inr : (.inr 2 : Fin 5 ⊕ Fin 5) ∈ H := hp₄_sub (Or.inr ⟨2, by simp [p₄], rfl⟩)
  have hp_inr4 := isInducedPath_complementaryPrism_three_inr (G := C5)
    (by decide : C5.Adj 1 2) (by decide : (1 : Fin 5) ≠ 4) (by decide : (2 : Fin 5) ≠ 4)
    (by decide : ¬ C5.Adj 1 4) (by decide : ¬ C5.Adj 2 4)
  have h4_inr : (.inr 4 : Fin 5 ⊕ Fin 5) ∈ H :=
    isMonophonicConvex_iff_forall_isInducedPath.mp hH_conv h1_inr h2_inr hp_inr4 (by simp)
  have hS_hull : C5.complementaryPrism.IsMonophonicHullSet (S : Set (Fin 5 ⊕ Fin 5)) := by
    rw [isMonophonicHullSet_iff]
    ext x
    simp only [Set.mem_univ, iff_true]
    cases x with
    | inl i =>
      fin_cases i
      · exact hp₄_sub (Or.inl ⟨0, by simp [p₄], rfl⟩)
      · exact hp₄_sub (Or.inl ⟨1, by simp [p₄], rfl⟩)
      · exact hp₄_sub (Or.inl ⟨2, by simp [p₄], rfl⟩)
      · exact hp₄_sub (Or.inl ⟨3, by simp [p₄], rfl⟩)
      · exact h4_inl
    | inr i =>
      fin_cases i
      · exact hp₄_sub (Or.inr ⟨0, by simp [p₄], rfl⟩)
      · exact h1_inr
      · exact h2_inr
      · exact hp₄_sub (Or.inr ⟨3, by simp [p₄], rfl⟩)
      · exact h4_inr
  have hle : C5.complementaryPrism.monophonicHullNum ≤ 2 :=
    hS_card ▸ hS_hull.monophonicHullNum_le_card
  exact le_antisymm hle (two_le_monophonicHullNum_complementaryPrism C5)

/-- For every finite simple graph `G` such that both `G` and `Gᶜ` are connected,
`G.complementaryPrism.monophonicHullNum = 2`. -/
theorem monophonicHullNum_complementaryPrism_of_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hGc : Gᶜ.Connected) :
    G.complementaryPrism.monophonicHullNum = 2 := by
  classical
  let _ := Fintype.ofFinite V
  have _ : Nonempty V := hG.nonempty
  by_cases hiso : Nonempty (G ≃g SimpleGraph.cycleGraph 5)
  · obtain ⟨e⟩ := hiso
    rw [(complementaryPrismMap e).monophonicHullNum_eq]
    exact monophonicHullNum_complementaryPrism_cycleGraph_five
  · have hm : G.complementaryPrism.monophonicNum = 2 := by
      have h := monophonicNum_complementaryPrism_of_connected hG hGc
      simpa [hiso] using h
    have hupper : G.complementaryPrism.monophonicHullNum ≤ 2 := by
      have hle := (monophonicHullNum_le_min G.complementaryPrism).trans (min_le_left _ _)
      rwa [hm] at hle
    exact le_antisymm hupper (two_le_monophonicHullNum_complementaryPrism G)

end ConnectedHull

end Papers.arxiv_2208_10215
