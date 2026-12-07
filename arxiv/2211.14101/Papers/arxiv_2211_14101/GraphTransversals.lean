module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Dániel Gerbner, Anastasia
   Halfpap, "On the number of $A$-transversals in hypergraphs", arXiv:2211.14101 (v1, 2022-11-25),
   https://arxiv.org/abs/2211.14101. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14101.ElementaryBounds

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complete Resolution of $A$-Transversals in Graphs (`r = 2`)

This module formalizes the complete determination of `maxATransversalsNoIso A 2 n` (`g_A^{(2)}(n)`)
and `maxMaximalATransversals A 2 n` (`h_A^{(2)}(n)`) across all seven non-empty subsets
`A ⊆ {0, 1, 2}` for finite simple graphs (`2`-uniform hypergraphs), proved under standard Lean
axioms:

1. **`{1}`-transversals in graphs**: `maxMaximalATransversals {1} 2 n = 2 ^ (n / 2)` for all `n`
   and `maxATransversalsNoIso {1} 2 n = 2 ^ (n / 2)` for `2 ≤ n`, via bipartite connected-component
   parity and disjoint matchings.
2. **Independent sets in graphs without isolated vertices**: every `n`-vertex simple graph (`2 ≤ n`)
   without isolated vertices has at most `1 + 2 ^ (n - 1)` independent sets
   (`card_indepFinsets_le_of_forall_degree_pos`), attained by the star graph `starGraph n`
   (`card_indepFinsets_starGraph`), giving `g_{\{0, 1\}}^{(2)}(n) = g_{\{1, 2\}}^{(2)}(n) =
   1 + 2 ^ (n - 1)`.
3. **Complete fourteen-entry graph summary**: `graph_transversal_extremal_values` alongside
   individual theorems for every subset `A ⊆ {0, 1, 2}`.

## Main declarations

- **Independent-set bound and star extremal graph**: `card_indepFinsets_le_of_forall_degree_pos`,
  `starGraph`, `forall_degree_pos_starGraph`, `card_indepFinsets_starGraph`.
- **Individual `r = 2` extremal formulas**: `maxMaximalATransversals_singleton_one_two`,
  `maxATransversalsNoIso_singleton_one_two`, `maxATransversalsNoIso_zero_one_two`,
  `maxATransversalsNoIso_one_two_two`, `maxATransversalsNoIso_singleton_zero_two`,
  `maxMaximalATransversals_singleton_zero_two`, `maxATransversalsNoIso_singleton_two_two`,
  `maxMaximalATransversals_singleton_two_two`,
  `maxMaximalATransversals_zero_one_two_eq_moonMoserNat`,
  `cast_maxMaximalATransversals_zero_one_two`, `maxMaximalATransversals_one_two_two`,
  `maxMaximalATransversals_zero_two_two`, `maxMaximalATransversals_zero_one_two_two`,
  `maxATransversalsNoIso_zero_two_two`, `maxATransversalsNoIso_zero_one_two_two`.
- **Combined graph resolution**: `graph_transversal_extremal_values`.

## Source correspondence

- `main.tex` (`arXiv:2211.14101v2`):
  -  and  (`graph_transversal_extremal_values` and all fourteen
    entry theorems, Section 2 proof lines 419–471).

## Formalization Notes

None (for `2 ≤ n`, `n ≠ 1` holds automatically, so every entry of  holds verbatim).
-/

public section

namespace Papers.arxiv_2211_14101

open Finset TauCeti

private lemma card_compl_set_of_finset {V : Type*} [Fintype V] {T : Set V} {s : Finset V}
    (hT : T = (s : Set V)ᶜ) [Fintype T] : Fintype.card T = Fintype.card V - s.card := by
  classical
  have hc : Fintype.card T = (Finset.univ \ s).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x _ ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Set.ext_iff.mp hT x.1).mp x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Set.ext_iff.mp hT y).mpr (Finset.mem_sdiff.mp hy).2⟩,
        Finset.mem_univ _, rfl⟩)
  rw [hc, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]


/-! ### Complete Resolution of the Graph Case -/

section GraphTable

private lemma even_length_iff_mem_iff_mem_of_singleton_one {V : Type*}
    {H : UniformHypergraph 2 V} {S : Finset V} (hS : IsATransversal H ({1} : Set ℕ) S)
    {a b : V} (p : (toSimpleGraph H).Walk a b) : (a ∈ S ↔ b ∈ S) ↔ Even p.length := by
  classical
  rw [isATransversal_iff_card_inter] at hS
  induction p with
  | nil => simp
  | @cons x y _ hxy _ ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    have hpair : ({x, y} : Finset V) ∈ H.edges := (toSimpleGraph_adj_iff_pair_mem.mp hxy).2
    have hxy_ne : x ≠ y := (toSimpleGraph_adj_iff_pair_mem.mp hxy).1
    have hcard1 : #({x, y} ∩ S) = 1 := Set.mem_singleton_iff.mp (hS {x, y} hpair)
    have hxor : x ∈ S ↔ y ∉ S := by
      refine ⟨fun hx hy ↦ ?_, fun hy ↦ ?_⟩
      · have hsub : {x, y} ⊆ {x, y} ∩ S := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_inter.mpr ⟨by simp, hx⟩
          · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_inter.mpr ⟨by simp, hy⟩
        have h2 := (Finset.card_pair hxy_ne).symm.trans_le (Finset.card_le_card hsub)
        omega
      · by_contra hx
        have hemp : {x, y} ∩ S = ∅ := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]; rintro (rfl | rfl) <;> assumption
        rw [hemp, Finset.card_empty] at hcard1; omega
    rw [← ih, hxor]; tauto

private lemma edges_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).toUniformHypergraph).edges = {{0, 1}} := by
  ext e
  rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun h ↦ h ▸ ⟨by simp, by decide⟩⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [Finset.pair_comm]

private lemma maximalATransversalCount_top_fin_two_singleton_one :
    maximalATransversalCount ((⊤ : SimpleGraph (Fin 2)).toUniformHypergraph) ({1} : Set ℕ) = 2 := by
  classical
  have hmax : ∀ s : Finset (Fin 2), (#s = 1) →
      IsMaximalATransversal ((⊤ : SimpleGraph (Fin 2)).toUniformHypergraph) ({1} : Set ℕ) s := by
    intro s hs; rw [isMaximalATransversal_iff, isATransversal_iff_card_inter, edges_top_fin_two]
    refine ⟨fun e he ↦ ?_, fun T hT hsub ↦ ?_⟩
    · rw [Finset.mem_singleton.mp he, show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide,
        Finset.univ_inter, hs]; exact Set.mem_singleton 1
    · have hT1 := isATransversal_iff_card_inter.mp hT {0, 1}
        (by rw [edges_top_fin_two]; exact Finset.mem_singleton_self _)
      simp only [Set.mem_singleton_iff] at hT1
      rw [show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide, Finset.univ_inter] at hT1
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hset : maximalATransversalFinsets ((⊤ : SimpleGraph (Fin 2)).toUniformHypergraph)
      ({1} : Set ℕ) = {{0}, {1}} := by
    ext S; rw [mem_maximalATransversalFinsets_iff]
    refine ⟨fun hS ↦ ?_, fun h ↦ ?_⟩
    · have h1 := isATransversal_iff_card_inter.mp hS.isATransversal {0, 1}
        (by rw [edges_top_fin_two]; exact Finset.mem_singleton_self _)
      simp only [Set.mem_singleton_iff] at h1
      rw [show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide, Finset.univ_inter] at h1
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1; fin_cases v <;> simp
    · rcases Finset.mem_insert.mp h with rfl | h1
      · exact hmax {0} (by decide)
      · rw [Finset.mem_singleton.mp h1]; exact hmax {1} (by decide)
  rw [maximalATransversalCount_def, hset, Finset.card_pair (by decide)]

private lemma exists_matchingHypergraph_two_pow (k : ℕ) :
    ∃ H : UniformHypergraph 2 (Fin (2 * k)),
      maximalATransversalCount H ({1} : Set ℕ) = 2 ^ k := by
  classical
  induction k with
  | zero => exact ⟨UniformHypergraph.empty 2 (Fin 0), maximalATransversalCount_empty_hypergraph 2 _⟩
  | succ k ih =>
    obtain ⟨Hk, hHk⟩ := ih
    let φ : Fin (2 * k) ⊕ Fin 2 ≃ Fin (2 * (k + 1)) := finSumFinEquiv.trans (finCongr (by ring))
    exact ⟨(disjSumHypergraph Hk (⊤ : SimpleGraph (Fin 2)).toUniformHypergraph).mapEquiv φ, by
      rw [maximalATransversalCount_mapEquiv, maximalATransversalCount_disjSumHypergraph, hHk,
        maximalATransversalCount_top_fin_two_singleton_one, pow_succ]⟩

/-- For every `n : ℕ`, `h_{\{1\}}^{(2)}(n) = 2 ^ (n / 2)`. -/
theorem maxMaximalATransversals_singleton_one_two (n : ℕ) :
    maxMaximalATransversals ({1} : Set ℕ) 2 n = 2 ^ (n / 2) := by
  classical
  refine maxMaximalATransversals_eq_iff.mpr ⟨fun H ↦ ?_, ?_⟩
  · let G := toSimpleGraph H
    let C_noniso : Finset G.ConnectedComponent := Finset.univ.filter fun c ↦
      ∃ v : Fin n, G.connectedComponentMk v = c ∧ 0 < G.degree v
    have hcomp_card : ∀ c ∈ C_noniso,
        2 ≤ #(Finset.univ.filter fun v : Fin n ↦ G.connectedComponentMk v = c) := fun c hc ↦ by
      obtain ⟨v, hcv, hdeg⟩ := (Finset.mem_filter.mp hc).2
      rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg; obtain ⟨w, hw⟩ := hdeg
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hcw : G.connectedComponentMk w = c :=
        (SimpleGraph.ConnectedComponent.eq.mpr hvw.reachable.symm).trans hcv
      have hsub : ({v, w} : Finset (Fin n)) ⊆
          Finset.univ.filter fun x : Fin n ↦ G.connectedComponentMk x = c := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩
        · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩
      exact (Finset.card_pair hvw.ne).symm.trans_le (Finset.card_le_card hsub)
    have hC_le : #C_noniso ≤ n / 2 := by
      have hfib : (∑ c : G.ConnectedComponent,
          #(Finset.univ.filter fun v : Fin n ↦ G.connectedComponentMk v = c)) = n := by
        simpa [Fintype.card_fin] using (Finset.card_eq_sum_card_fiberwise
          (f := G.connectedComponentMk) (s := Finset.univ) (t := Finset.univ)
          fun _ _ ↦ Finset.mem_univ _).symm
      have hsum : 2 * #C_noniso ≤ n := calc
        2 * #C_noniso = ∑ _c ∈ C_noniso, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ C_noniso, #(Finset.univ.filter fun v : Fin n ↦ G.connectedComponentMk v = c) :=
            Finset.sum_le_sum hcomp_card
        _ ≤ ∑ c : G.ConnectedComponent,
            #(Finset.univ.filter fun v : Fin n ↦ G.connectedComponentMk v = c) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = n := hfib
      omega
    let rep : G.ConnectedComponent → Fin n := fun c ↦ Classical.choose c.exists_rep
    let Φ : Finset (Fin n) → Finset G.ConnectedComponent :=
      fun S ↦ C_noniso.filter fun c ↦ rep c ∈ S
    have hiso_mem : ∀ {S : Finset (Fin n)}, IsMaximalATransversal H ({1} : Set ℕ) S →
        ∀ v : Fin n, G.degree v = 0 → v ∈ S := fun {S} hS v hdeg ↦ by
      by_contra hvS
      have hins : IsATransversal H ({1} : Set ℕ) (insert v S) := by
        rw [isATransversal_iff_card_inter]; intro e he
        have hv_not : v ∉ e := fun hve ↦ by
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (H.edge_card e he)
          have hdeg_pos : 0 < G.degree v := by
            rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
            rcases Finset.mem_insert.mp hve with rfl | hvb
            · exact ⟨b, (G.mem_neighborFinset v b).mpr
                (toSimpleGraph_adj_iff_pair_mem.mpr ⟨hab, he⟩)⟩
            · have hvb' : v = b := Finset.mem_singleton.mp hvb
              subst hvb'; rw [Finset.pair_comm] at he
              exact ⟨a, (G.mem_neighborFinset v a).mpr
                (toSimpleGraph_adj_iff_pair_mem.mpr ⟨hab.symm, he⟩)⟩
          omega
        have heq : e ∩ insert v S = e ∩ S := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hxe, hx⟩ ↦ ⟨hxe, hx.resolve_left fun hxv ↦ hv_not (hxv ▸ hxe)⟩,
            fun ⟨hxe, hxS⟩ ↦ ⟨hxe, Or.inr hxS⟩⟩
        rw [heq]; exact isATransversal_iff_card_inter.mp hS.isATransversal e he
      exact hvS (by rw [(isMaximalATransversal_iff.mp hS).2 hins (Finset.subset_insert v S)]; simp)
    have hinj : Set.InjOn Φ (maximalATransversalFinsets H ({1} : Set ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ hEq
      have hmax₁ := mem_maximalATransversalFinsets_iff.mp hS₁
      have hmax₂ := mem_maximalATransversalFinsets_iff.mp hS₂
      ext v; by_cases hc : G.connectedComponentMk v ∈ C_noniso
      · have hrep_iff : rep (G.connectedComponentMk v) ∈ S₁ ↔
            rep (G.connectedComponentMk v) ∈ S₂ := by
          have hmem := Finset.ext_iff.mp hEq (G.connectedComponentMk v)
          simp only [Φ, Finset.mem_filter, hc, true_and] at hmem; exact hmem
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp
          (Classical.choose_spec (G.connectedComponentMk v).exists_rep)
        have hp₁ := even_length_iff_mem_iff_mem_of_singleton_one hmax₁.isATransversal p
        have hp₂ := even_length_iff_mem_iff_mem_of_singleton_one hmax₂.isATransversal p; tauto
      · have hdeg0 : G.degree v = 0 := by
          by_contra hne
          exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl, Nat.pos_of_ne_zero hne⟩)
        exact ⟨fun _ ↦ hiso_mem hmax₂ v hdeg0, fun _ ↦ hiso_mem hmax₁ v hdeg0⟩
    rw [maximalATransversalCount_def]
    calc #(maximalATransversalFinsets H ({1} : Set ℕ))
        ≤ #(C_noniso.powerset) := Finset.card_le_card_of_injOn Φ
            (fun S _ ↦ Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hinj
      _ = 2 ^ #C_noniso := Finset.card_powerset _
      _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) hC_le
  · obtain ⟨Hk, hHk⟩ := exists_matchingHypergraph_two_pow (n / 2)
    let φ : Fin (2 * (n / 2)) ⊕ Fin (n % 2) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
    exact ⟨(disjSumHypergraph Hk (UniformHypergraph.empty 2 (Fin (n % 2)))).mapEquiv φ, by
      rw [maximalATransversalCount_mapEquiv, maximalATransversalCount_disjSumHypergraph, hHk,
        maximalATransversalCount_empty_hypergraph, mul_one]⟩

/-- For `2 ≤ n`, `g_{\{1\}}^{(2)}(n) = 2 ^ (n / 2)`. -/
theorem maxATransversalsNoIso_singleton_one_two {n : ℕ} (hn : 2 ≤ n) :
    maxATransversalsNoIso ({1} : Set ℕ) 2 n = 2 ^ (n / 2) := by
  rw [maxATransversalsNoIso_singleton_eq_maxMaximalATransversals (by omega) hn (by omega),
    maxMaximalATransversals_singleton_one_two]

private lemma card_indepFinsets_le_of_forall_degree_eq_one :
    ∀ n : ℕ, ∀ {W : Type _} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → (∀ w : W, H.degree w = 1) →
      #(H.indepFinsets) ≤ 3 ^ (n / 2) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H _ hcard hdeg; classical
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
      have hset : H.indepFinsets = {∅} := by
        ext S; rw [H.mem_indepFinsets, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim S ∅, fun h ↦ h ▸ by simp [SimpleGraph.IsIndepSet]⟩
      rw [hset, Finset.card_singleton, Nat.zero_div, pow_zero]
    · obtain ⟨u⟩ := Fintype.card_pos_iff.mp (hcard ▸ hn)
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp (by rw [H.card_neighborFinset_eq_degree, hdeg u])
      have huv_adj : H.Adj u v := (H.mem_neighborFinset u v).mp (by rw [hv_eq]; simp)
      have huv_ne : u ≠ v := huv_adj.ne
      have hu_eq : H.neighborFinset v = {u} := by
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (by rw [H.card_neighborFinset_eq_degree, hdeg v])
        have hux : u ∈ ({x} : Finset W) := by rw [← hx_eq, H.mem_neighborFinset]; exact huv_adj.symm
        rw [← Finset.mem_singleton.mp hux] at hx_eq; exact hx_eq
      let U : Set W := ({u, v} : Set W)ᶜ; let H' := H.induce U
      have hU_card : Fintype.card U = n - 2 := by
        rw [card_compl_set_of_finset (s := {u, v}) (by ext x; simp [U]), hcard,
          Finset.card_pair huv_ne]
      have hdeg' : ∀ w : U, H'.degree w = 1 := fun w ↦ by
        have hnbhd : (H'.neighborFinset w).card = (H.neighborFinset w.1).card := by
          refine Finset.card_bij (fun x _ ↦ x.1)
            (fun x hx ↦ (H.mem_neighborFinset w.1 x.1).mpr ((H'.mem_neighborFinset w x).mp hx))
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
          have hwy : H.Adj w.1 y := (H.mem_neighborFinset w.1 y).mp hy
          have hyU : y ∈ U := by
            rintro (hyu | hyv)
            · have hw_nb : w.1 ∈ H.neighborFinset u :=
                (H.mem_neighborFinset u w.1).mpr (hyu ▸ hwy.symm)
              rw [hv_eq, Finset.mem_singleton] at hw_nb; exact w.2 (Or.inr hw_nb)
            · have hw_nb : w.1 ∈ H.neighborFinset v :=
                (H.mem_neighborFinset v w.1).mpr (hyv ▸ hwy.symm)
              rw [hu_eq, Finset.mem_singleton] at hw_nb; exact w.2 (Or.inl hw_nb)
          exact ⟨⟨y, hyU⟩, (H'.mem_neighborFinset w ⟨y, hyU⟩).mpr hwy, rfl⟩
        rw [← H'.card_neighborFinset_eq_degree, hnbhd, H.card_neighborFinset_eq_degree, hdeg w.1]
      have hn2 : 2 ≤ n := by
        have hle := Finset.card_le_univ ({u, v} : Finset W)
        rw [Finset.card_pair huv_ne, hcard] at hle; exact hle
      have ih_le := ih (n - 2) (by omega) H' hU_card hdeg'
      let A_set : Finset (Finset W) := {∅, {u}, {v}}
      have hA_card : A_set.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [(Finset.singleton_ne_empty u).symm,
            (Finset.singleton_ne_empty v).symm]),
          Finset.card_pair (fun h ↦ huv_ne (Finset.singleton_injective h))]
      have hle_prod : #(H.indepFinsets) ≤ #(A_set ×ˢ H'.indepFinsets) := by
        refine Finset.card_le_card_of_injOn
          (fun S ↦ (S ∩ {u, v}, S.preimage Subtype.val Subtype.val_injective.injOn))
          (fun S hS ↦ ?_) (fun S₁ _ S₂ _ hEq ↦ ?_)
        · have hSind := (H.mem_indepFinsets S).mp (Finset.mem_coe.mp hS)
          have hA_mem : S ∩ {u, v} ∈ A_set := by
            by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
            · exact (hSind huS hvS huv_ne huv_adj).elim
            · have heq : S ∩ {u, v} = {u} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hxS, h⟩ ↦ h.resolve_right fun hxv ↦ hvS (hxv ▸ hxS),
                  fun h ↦ ⟨h ▸ huS, Or.inl h⟩⟩
              simp [A_set, heq]
            · have heq : S ∩ {u, v} = {v} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hxS, h⟩ ↦ h.resolve_left fun hxu ↦ huS (hxu ▸ hxS),
                  fun h ↦ ⟨h ▸ hvS, Or.inr h⟩⟩
              simp [A_set, heq]
            · have heq : S ∩ {u, v} = ∅ := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                  Finset.notMem_empty, iff_false, not_and]; rintro hxS (rfl | rfl) <;> contradiction
              simp [A_set, heq]
          have hT_mem : S.preimage Subtype.val Subtype.val_injective.injOn ∈ H'.indepFinsets := by
            rw [H'.mem_indepFinsets]; intro a ha b hb hab hadj
            exact hSind (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)
              (Subtype.coe_ne_coe.mpr hab) hadj
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hA_mem, hT_mem⟩)
        · dsimp only at hEq; rcases Prod.mk.inj hEq with ⟨hA, hT⟩; ext x
          by_cases hxuv : x ∈ ({u, v} : Finset W)
          · simpa [hxuv] using Finset.ext_iff.mp hA x
          · have hxU : x ∈ U := fun h ↦ hxuv (by simpa using h)
            simpa using Finset.ext_iff.mp hT ⟨x, hxU⟩
      calc #(H.indepFinsets) ≤ #(A_set ×ˢ H'.indepFinsets) := hle_prod
        _ = 3 * #(H'.indepFinsets) := by rw [Finset.card_product, hA_card]
        _ ≤ 3 * 3 ^ ((n - 2) / 2) := Nat.mul_le_mul_left 3 ih_le
        _ = 3 ^ (n / 2) := by rw [show n / 2 = (n - 2) / 2 + 1 by omega, pow_succ, mul_comm]

private lemma three_pow_le_one_add_two_pow {k : ℕ} (hk : 1 ≤ k) :
    3 ^ k ≤ 1 + 2 ^ (2 * k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · norm_num
    · have ihk := ih hkpos
      have h2 : 2 ≤ 2 ^ (2 * k - 1) :=
        (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      rw [pow_succ, show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]; omega

/-- Every finite simple graph `G` on `n ≥ 2` vertices without isolated vertices has at most
`1 + 2 ^ (n - 1)` independent sets. -/
theorem card_indepFinsets_le_of_forall_degree_pos :
    ∀ n : ℕ, 2 ≤ n → ∀ {V : Type _} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v : V, 0 < G.degree v) →
      #(G.indepFinsets) ≤ 1 + 2 ^ (n - 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn2 V _ G _ hcard hdeg; classical
    by_cases hex : ∃ v : V, ∀ u ∈ G.neighborFinset v, 2 ≤ G.degree u
    · obtain ⟨v, hv⟩ := hex
      obtain ⟨u, hu_nb⟩ :=
        Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; exact hdeg v)
      have huv_adj : G.Adj v u := (G.mem_neighborFinset v u).mp hu_nb
      have huv_ne : v ≠ u := huv_adj.ne
      obtain ⟨w, hw_nb, hwv⟩ := Finset.exists_mem_ne (by
        rw [G.card_neighborFinset_eq_degree]; exact hv u hu_nb : 1 < (G.neighborFinset u).card) v
      have hwu_ne : w ≠ u := ((G.mem_neighborFinset u w).mp hw_nb).ne.symm
      have hn3 : 3 ≤ n := by
        have hc3 : ({v, u, w} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [huv_ne, hwv.symm]),
            Finset.card_pair hwu_ne.symm]
        have hle := Finset.card_le_univ ({v, u, w} : Finset V); rw [hc3, hcard] at hle; exact hle
      let V' : Set V := ({v} : Set V)ᶜ; let G' := G.induce V'
      have hV'_card : Fintype.card V' = n - 1 := by
        rw [card_compl_set_of_finset (s := {v}) (by ext x; simp [V']), hcard, Finset.card_singleton]
      have hdeg' : ∀ x : V', 0 < G'.degree x := fun x ↦ by
        rw [← G'.card_neighborFinset_eq_degree, Finset.card_pos]
        obtain ⟨y, hy⟩ :=
          Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; exact hdeg x.1)
        have hxy : G.Adj x.1 y := (G.mem_neighborFinset x.1 y).mp hy
        by_cases hyv : y = v
        · subst hyv
          obtain ⟨z, hz_nb, hzv⟩ := Finset.exists_mem_ne (by
            rw [G.card_neighborFinset_eq_degree]
            exact hv x.1 ((G.mem_neighborFinset y x.1).mpr hxy.symm) :
              1 < (G.neighborFinset x.1).card) y
          exact ⟨⟨z, hzv⟩,
            (G'.mem_neighborFinset x ⟨z, hzv⟩).mpr ((G.mem_neighborFinset x.1 z).mp hz_nb)⟩
        · exact ⟨⟨y, hyv⟩, (G'.mem_neighborFinset x ⟨y, hyv⟩).mpr hxy⟩
      have ih_le := ih (n - 1) (by omega) (by omega) G' hV'_card hdeg'
      let A₀ := G.indepFinsets.filter fun S ↦ v ∉ S
      let A₁ := G.indepFinsets.filter fun S ↦ v ∈ S
      have hpart : #(G.indepFinsets) = #A₀ + #A₁ := by
        have hunion : G.indepFinsets = A₀ ∪ A₁ := by
          ext S; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]; tauto
        rw [hunion, Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ hnv hv' ↦ hnv hv')]
      have hA₀_le : #A₀ ≤ #(G'.indepFinsets) := by
        refine Finset.card_le_card_of_injOn
          (fun S ↦ S.preimage Subtype.val Subtype.val_injective.injOn)
          (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_)
        · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hS) with ⟨hSind, _⟩
          rw [Finset.mem_coe, G'.mem_indepFinsets]; intro a ha b hb hab hadj
          exact (G.mem_indepFinsets S).mp hSind (Finset.mem_preimage.mp ha)
            (Finset.mem_preimage.mp hb) (Subtype.coe_ne_coe.mpr hab) hadj
        · dsimp only at hEq
          have hv₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).2
          have hv₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).2
          ext x; by_cases hxv : x = v
          · subst hxv; simp [hv₁, hv₂]
          · simpa using Finset.ext_iff.mp hEq ⟨x, hxv⟩
      have hA₁_le : #A₁ ≤ 2 ^ (n - 2) := by
        calc #A₁ ≤ #(Finset.univ \ ({v, u} : Finset V)).powerset := by
              refine Finset.card_le_card_of_injOn (fun S ↦ S.erase v) (fun S hS ↦ ?_)
                (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_)
              · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hS) with ⟨hSind, hvS⟩
                rw [Finset.mem_coe, Finset.mem_powerset]
                intro x hx; rcases Finset.mem_erase.mp hx with ⟨hxv, hxS⟩
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxvu ↦ ?_⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxvu
                rcases hxvu with rfl | rfl
                · exact hxv rfl
                · exact (G.mem_indepFinsets S).mp hSind hvS hxS huv_ne huv_adj
              · dsimp only at hEq
                rw [← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).2,
                  ← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).2, hEq]
          _ = 2 ^ (n - 2) := by
              rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                Finset.card_univ, hcard, Finset.card_pair huv_ne]
      rw [hpart]
      calc #A₀ + #A₁ ≤ #(G'.indepFinsets) + #A₁ := Nat.add_le_add_right hA₀_le #A₁
        _ ≤ (1 + 2 ^ (n - 1 - 1)) + 2 ^ (n - 2) := Nat.add_le_add ih_le hA₁_le
        _ = 1 + 2 ^ (n - 1) := by
            rw [show n - 1 - 1 = n - 2 by omega, show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
    · push Not at hex
      have hdeg1 : ∀ v : V, G.degree v = 1 := fun v ↦ by
        obtain ⟨u, hu_nb, _⟩ := hex v
        have hvu_adj : G.Adj v u := (G.mem_neighborFinset v u).mp hu_nb
        have hdu1 : G.degree u = 1 := by have := hdeg u; omega
        obtain ⟨w, hw_nb, _⟩ := hex u
        have huw_adj : G.Adj u w := (G.mem_neighborFinset u w).mp hw_nb
        have hdw1 : G.degree w = 1 := by have := hdeg w; omega
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree, hdu1])
        have hva : v = a :=
          Finset.mem_singleton.mp <| ha_eq ▸ (G.mem_neighborFinset u v).mpr hvu_adj.symm
        have hwa : w = a :=
          Finset.mem_singleton.mp <| ha_eq ▸ (G.mem_neighborFinset u w).mpr huw_adj
        rw [hva, ← hwa, hdw1]
      have heven : 2 ∣ n := by
        have hhs := G.sum_degrees_eq_twice_card_edges
        have hsum : ∑ v : V, G.degree v = n := by
          calc ∑ v : V, G.degree v = ∑ _v : V, 1 := Finset.sum_congr rfl fun v _ ↦ hdeg1 v
            _ = n := by simp [hcard]
        omega
      obtain ⟨k, hk⟩ := heven
      exact (card_indepFinsets_le_of_forall_degree_eq_one n G hcard hdeg1).trans
        (by rw [hk, Nat.mul_div_right k (by omega)]; exact three_pow_le_one_add_two_pow (by omega))

/-- The star graph $K_{1, n - 1}$ on `Fin n` with center `0`. -/
def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h0, hne⟩ ↦ hne h0) (fun ⟨h0, hne⟩ ↦ hne h0)⟩

lemma starGraph_def (n : ℕ) :
    starGraph n =
      { Adj := fun i j ↦ (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0)
        symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
        loopless := ⟨fun _ h ↦ h.elim (fun ⟨h0, hne⟩ ↦ hne h0) (fun ⟨h0, hne⟩ ↦ hne h0)⟩ } := by rfl

lemma starGraph_adj {n : ℕ} {i j : Fin n} :
    (starGraph n).Adj i j ↔ (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0) := Iff.rfl

/-- Decidable adjacency instance for `starGraph n`. -/
instance instDecidableRelStarGraphAdj (n : ℕ) : DecidableRel (starGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ starGraph_adj

/-- For `2 ≤ n`, `starGraph n` has no isolated vertices. -/
theorem forall_degree_pos_starGraph {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    0 < (starGraph n).degree v := by
  rw [← (starGraph n).card_neighborFinset_eq_degree, Finset.card_pos]
  by_cases hv : v.val = 0
  · exact ⟨⟨1, by omega⟩,
      ((starGraph n).mem_neighborFinset v _).mpr (starGraph_adj.mpr (Or.inl ⟨hv, by simp⟩))⟩
  · exact ⟨⟨0, by omega⟩,
      ((starGraph n).mem_neighborFinset v _).mpr (starGraph_adj.mpr (Or.inr ⟨rfl, hv⟩))⟩

/-- For `2 ≤ n`, `starGraph n` has exactly `1 + 2 ^ (n - 1)` independent sets. -/
theorem card_indepFinsets_starGraph {n : ℕ} (hn : 2 ≤ n) :
    #((starGraph n).indepFinsets) = 1 + 2 ^ (n - 1) := by
  classical
  let v₀ : Fin n := ⟨0, by omega⟩; have hv₀_val : v₀.val = 0 := rfl
  let A₀ := (starGraph n).indepFinsets.filter fun S ↦ v₀ ∉ S
  let A₁ := (starGraph n).indepFinsets.filter fun S ↦ v₀ ∈ S
  have hunion : (starGraph n).indepFinsets = A₀ ∪ A₁ := by
    ext S; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint A₀ A₁ := Finset.disjoint_filter.mpr fun _ _ hnv hv ↦ hnv hv
  have hA₀_eq : A₀ = (Finset.univ \ {v₀}).powerset := by
    ext S; simp only [A₀, Finset.mem_filter, (starGraph n).mem_indepFinsets, Finset.mem_powerset]
    refine ⟨fun ⟨_, hv₀⟩ x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx0 ↦
        hv₀ (Finset.mem_singleton.mp hx0 ▸ hx)⟩, fun hsub ↦ ⟨fun a ha b hb _ hadj ↦ ?_,
        fun hv₀ ↦ (Finset.mem_sdiff.mp (hsub hv₀)).2 (by simp)⟩⟩
    have ha0 : a ≠ v₀ := fun h ↦ (Finset.mem_sdiff.mp (hsub ha)).2 (by simp [h])
    have hb0 : b ≠ v₀ := fun h ↦ (Finset.mem_sdiff.mp (hsub hb)).2 (by simp [h])
    rw [starGraph_adj] at hadj
    rcases hadj with ⟨ha', _⟩ | ⟨hb', _⟩ <;> [exact ha0 (Fin.ext ha'); exact hb0 (Fin.ext hb')]
  have hA₁_eq : A₁ = {{v₀}} := by
    ext S; simp only [A₁, Finset.mem_filter, (starGraph n).mem_indepFinsets, Finset.mem_singleton]
    refine ⟨fun ⟨hSind, hv₀S⟩ ↦ Finset.eq_singleton_iff_unique_mem.mpr ⟨hv₀S, fun x hxS ↦ ?_⟩,
      fun h ↦ h ▸ ⟨by simp [SimpleGraph.IsIndepSet], by simp⟩⟩
    by_contra hxv₀
    have hadj : (starGraph n).Adj v₀ x :=
      starGraph_adj.mpr (Or.inl ⟨hv₀_val, fun h ↦ hxv₀ (Fin.ext h)⟩)
    exact hSind hv₀S hxS hadj.ne hadj
  rw [hunion, Finset.card_union_of_disjoint hdisj, hA₀_eq, hA₁_eq, Finset.card_powerset,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_singleton, Finset.card_singleton, add_comm]

/-- For `2 ≤ n`, `g_{\{0, 1\}}^{(2)}(n) = 1 + 2 ^ (n - 1)`. -/
theorem maxATransversalsNoIso_zero_one_two {n : ℕ} (hn : 2 ≤ n) :
    maxATransversalsNoIso ({0, 1} : Set ℕ) 2 n = 1 + 2 ^ (n - 1) := by
  classical
  refine (maxATransversalsNoIso_eq_iff (Or.inl ⟨by omega, hn⟩)).mpr ⟨fun H hH ↦ ?_,
    (starGraph n).toUniformHypergraph,
    hasNoIsolatedVertices_toUniformHypergraph_iff.mpr (forall_degree_pos_starGraph hn), ?_⟩
  · have heq : aTransversalCount H ({0, 1} : Set ℕ) = #((toSimpleGraph H).indepFinsets) := by
      conv_lhs => rw [← toUniformHypergraph_toSimpleGraph H]
      exact aTransversalCount_zero_one_toUniformHypergraph (toSimpleGraph H)
    rw [heq]
    exact card_indepFinsets_le_of_forall_degree_pos n hn (toSimpleGraph H) (Fintype.card_fin n)
      (hasNoIsolatedVertices_iff_toSimpleGraph_degree_pos.mp hH)
  · rw [aTransversalCount_zero_one_toUniformHypergraph, card_indepFinsets_starGraph hn]

/-- For `2 ≤ n`, `g_{\{1, 2\}}^{(2)}(n) = 1 + 2 ^ (n - 1)`. -/
theorem maxATransversalsNoIso_one_two_two {n : ℕ} (hn : 2 ≤ n) :
    maxATransversalsNoIso ({1, 2} : Set ℕ) 2 n = 1 + 2 ^ (n - 1) := by
  have him : (fun a ↦ 2 - a) '' ({0, 1} : Set ℕ) = ({1, 2} : Set ℕ) := by
    ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, ha, hx⟩ ↦ by rcases ha with rfl | rfl <;> omega,
      fun h ↦ h.elim (fun hx ↦ ⟨1, Or.inr rfl, hx.symm⟩) (fun hx ↦ ⟨0, Or.inl rfl, hx.symm⟩)⟩
  have hsub : ({0, 1} : Set ℕ) ⊆ Set.Iic 2 := fun a ha ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> exact by simp
  rw [← him, ← maxATransversalsNoIso_image_sub hsub, maxATransversalsNoIso_zero_one_two hn]

/-- For `2 ≤ n`, `g_{\{0\}}^{(2)}(n) = 1`. -/
theorem maxATransversalsNoIso_singleton_zero_two {n : ℕ} (hn : 2 ≤ n) :
    maxATransversalsNoIso ({0} : Set ℕ) 2 n = 1 :=
  maxATransversalsNoIso_singleton_zero (by omega) hn

/-- For every `n : ℕ`, `h_{\{0\}}^{(2)}(n) = 1`. -/
theorem maxMaximalATransversals_singleton_zero_two (n : ℕ) :
    maxMaximalATransversals ({0} : Set ℕ) 2 n = 1 :=
  maxMaximalATransversals_singleton_zero 2 n

/-- For `2 ≤ n`, `g_{\{2\}}^{(2)}(n) = 1`. -/
theorem maxATransversalsNoIso_singleton_two_two {n : ℕ} (hn : 2 ≤ n) :
    maxATransversalsNoIso ({2} : Set ℕ) 2 n = 1 :=
  maxATransversalsNoIso_singleton_self (by omega) hn

/-- For every `n : ℕ`, `h_{\{2\}}^{(2)}(n) = 1`. -/
theorem maxMaximalATransversals_singleton_two_two (n : ℕ) :
    maxMaximalATransversals ({2} : Set ℕ) 2 n = 1 :=
  maxMaximalATransversals_eq_one_of_mem (Set.mem_singleton 2)

/-- For every `n : ℕ`, `h_{\{0, 1\}}^{(2)}(n) = moonMoserNat n`. -/
theorem maxMaximalATransversals_zero_one_two_eq_moonMoserNat (n : ℕ) :
    maxMaximalATransversals ({0, 1} : Set ℕ) 2 n = moonMoserNat n := by
  rw [maxMaximalATransversals_zero_one_two_eq_misMax, misMax_eq_moonMoserNat]

/-- For `n ≠ 1` (in particular `2 ≤ n`), `(h_{\{0, 1\}}^{(2)}(n) : ℝ) = moonMoserBound n`. -/
theorem cast_maxMaximalATransversals_zero_one_two {n : ℕ} (hn : n ≠ 1) :
    (maxMaximalATransversals ({0, 1} : Set ℕ) 2 n : ℝ) = moonMoserBound n := by
  rw [maxMaximalATransversals_zero_one_two_eq_misMax, cast_misMax_eq_moonMoserBound hn]

/-- For every `n : ℕ`, `h_{\{1, 2\}}^{(2)}(n) = 1`. -/
theorem maxMaximalATransversals_one_two_two (n : ℕ) :
    maxMaximalATransversals ({1, 2} : Set ℕ) 2 n = 1 :=
  maxMaximalATransversals_eq_one_of_mem (by simp)

/-- For every `n : ℕ`, `h_{\{0, 2\}}^{(2)}(n) = 1`. -/
theorem maxMaximalATransversals_zero_two_two (n : ℕ) :
    maxMaximalATransversals ({0, 2} : Set ℕ) 2 n = 1 :=
  maxMaximalATransversals_eq_one_of_mem (by simp)

/-- For every `n : ℕ`, `h_{\{0, 1, 2\}}^{(2)}(n) = 1`. -/
theorem maxMaximalATransversals_zero_one_two_two (n : ℕ) :
    maxMaximalATransversals ({0, 1, 2} : Set ℕ) 2 n = 1 :=
  maxMaximalATransversals_eq_one_of_mem (by simp)

/-- For `2 ≤ n`, `g_{\{0, 2\}}^{(2)}(n) = 2 ^ (n / 2)`. -/
theorem maxATransversalsNoIso_zero_two_two {n : ℕ} (hn : 2 ≤ n) :
    maxATransversalsNoIso ({0, 2} : Set ℕ) 2 n = 2 ^ (n / 2) :=
  maxATransversalsNoIso_zero_self (by omega) hn

/-- For `2 ≤ n`, `g_{\{0, 1, 2\}}^{(2)}(n) = 2 ^ n`. -/
theorem maxATransversalsNoIso_zero_one_two_two {n : ℕ} (hn : 2 ≤ n) :
    maxATransversalsNoIso ({0, 1, 2} : Set ℕ) 2 n = 2 ^ n := by
  have heq : ({0, 1, 2} : Set ℕ) = Set.Iic 2 := by
    ext k; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Iic]; omega
  rw [heq]; exact maxATransversalsNoIso_Iic_self (by omega) hn

/-- Complete resolution of the graph case (`r = 2`, `2 ≤ n`): all fourteen extremal values of
`maxATransversalsNoIso` and `maxMaximalATransversals` across the seven subsets of `{0, 1, 2}`. -/
theorem graph_transversal_extremal_values {n : ℕ} (hn : 2 ≤ n) :
    maxATransversalsNoIso ({0} : Set ℕ) 2 n = 1 ∧
      maxATransversalsNoIso ({1} : Set ℕ) 2 n = 2 ^ (n / 2) ∧
      maxATransversalsNoIso ({2} : Set ℕ) 2 n = 1 ∧
      maxATransversalsNoIso ({0, 1} : Set ℕ) 2 n = 1 + 2 ^ (n - 1) ∧
      maxATransversalsNoIso ({1, 2} : Set ℕ) 2 n = 1 + 2 ^ (n - 1) ∧
      maxATransversalsNoIso ({0, 2} : Set ℕ) 2 n = 2 ^ (n / 2) ∧
      maxATransversalsNoIso ({0, 1, 2} : Set ℕ) 2 n = 2 ^ n ∧
      maxMaximalATransversals ({0} : Set ℕ) 2 n = 1 ∧
      maxMaximalATransversals ({1} : Set ℕ) 2 n = 2 ^ (n / 2) ∧
      maxMaximalATransversals ({2} : Set ℕ) 2 n = 1 ∧
      (maxMaximalATransversals ({0, 1} : Set ℕ) 2 n : ℝ) = moonMoserBound n ∧
      maxMaximalATransversals ({1, 2} : Set ℕ) 2 n = 1 ∧
      maxMaximalATransversals ({0, 2} : Set ℕ) 2 n = 1 ∧
      maxMaximalATransversals ({0, 1, 2} : Set ℕ) 2 n = 1 :=
  ⟨maxATransversalsNoIso_singleton_zero_two hn, maxATransversalsNoIso_singleton_one_two hn,
    maxATransversalsNoIso_singleton_two_two hn, maxATransversalsNoIso_zero_one_two hn,
    maxATransversalsNoIso_one_two_two hn, maxATransversalsNoIso_zero_two_two hn,
    maxATransversalsNoIso_zero_one_two_two hn, maxMaximalATransversals_singleton_zero_two n,
    maxMaximalATransversals_singleton_one_two n, maxMaximalATransversals_singleton_two_two n,
    cast_maxMaximalATransversals_zero_one_two (by omega), maxMaximalATransversals_one_two_two n,
    maxMaximalATransversals_zero_two_two n, maxMaximalATransversals_zero_one_two_two n⟩

end GraphTable

end Papers.arxiv_2211_14101
