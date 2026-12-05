module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Boyadzhiyska, Dennis Clemens,
   Pranshu Gupta, Jonathan Rollin, "Ramsey Equivalence for Asymmetric Pairs of Graphs",
   arXiv:2206.03898, https://arxiv.org/abs/2206.03898, DOI: https://doi.org/10.1137/23m1558239.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2206_03898.Defs

import Papers.arxiv_2206_03898.TreeDeterminers
import Papers.arxiv_2206_03898.TreeGadgets

/-!
# External Cycles for Asymmetric Ramsey Equivalence

Formalization of Section 4.2 (`thm:non-equivalentpairs` (b), `\label{thm:noexternalcycle}`) of
Boyadzhiyska, Clemens, Gupta, and Rollin, *Ramsey equivalence for asymmetric pairs of graphs*
(`arXiv:2206.03898`, DOI `10.1137/23m1558239`, CC BY 4.0), under standard Lean axioms together
with the Erdős–Hajnal high-girth hypergraph theorem imported via `TreeGadgets.lean`.

## Main declarations

- `Papers.«arxiv-2206.03898».thm_noExternalCycle`: sharp repaired version of
  `thm:non-equivalentpairs` (b) (`\label{thm:noexternalcycle}`): if `T` is a finite tree with at
  least three vertices, `t ≥ 3`, and `H` contains a `t`-clique `K` and a cycle containing at least
  two distinct vertices of `K` and at least one vertex outside `K`, then `(T, K_t) ≁ (G, H)`.
- `Papers.«arxiv-2206.03898».thm_noExternalCycle_counterexample`: explicit counterexample
  (`T = G = K_{1, 2}`, `t = 10`, `H = K_{10} · 1 K_3`) satisfying all standing assumptions and the
  literal single-vertex-intersection hypothesis of `paper.tex:253` while `(T, K_{10}) ~ (G, H)`.
- `Papers.«arxiv-2206.03898».thm_noExternalCycle_literal_false`: disproof of the literal
  universal statement at `paper.tex:253`.
- `Papers.«arxiv-2206.03898».thm_noExternalCycle_nonvacuous`: non-vacuity witness (`T = G = P_4`,
  `t = 3`, `H = K_4 - e`) satisfying all hypotheses of `thm_noExternalCycle` and standing
  connectivity/non-isomorphism assumptions.

## Source correspondence

- `paper.tex:253`, `805-824` (`\label{thm:noexternalcycle}`): `thm_noExternalCycle`,
  `thm_noExternalCycle_counterexample`, `thm_noExternalCycle_literal_false`,
  `thm_noExternalCycle_nonvacuous`.

## Formalization notes

The literal statement of Theorem 1.7(b) at `paper.tex:253` asks only for a cycle
meeting both `V(K)` and `V(H) \ V(K)`, which admits counterexamples sharing a single vertex with
`K` (such as `T = G = K_{1, 2}`, `t = 10`, `H = K_{10} · 1 K_3`); the sharp repaired hypothesis
requiring at least two distinct vertices of `K` matches `paper.tex:243`, Table 1
(`paper.tex:269`), and the proof at `paper.tex:818`.
-/

public section

namespace Papers.arxiv_2206_03898

open SimpleGraph
open scoped Hypergraph

/-! ### 1. Auxiliary Lemmas -/

section Helpers

private lemma fin2_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> simp_all

private lemma labelGraph_adj_iff_get {V K : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling K}
    {k : K} {x y : V} : (C.labelGraph k).Adj x y ↔ ∃ H : G.Adj x y, C.get x y H = k :=
  EdgeLabeling.labelGraph_adj x y

private lemma exists_adj_of_connected_nontrivial {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hnt : Nontrivial V) : ∃ a b : V, G.Adj a b := by
  obtain ⟨a, b, hab⟩ := hnt
  obtain ⟨w⟩ := hG a b
  cases w with
  | nil => exact absurd rfl hab
  | cons hadj _ => exact ⟨_, _, hadj⟩

private lemma ne_bot_of_connected_nontrivial {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hnt : Nontrivial V) : G ≠ ⊥ := by
  intro hbot
  obtain ⟨a, b, hab⟩ := exists_adj_of_connected_nontrivial hG hnt
  rw [hbot] at hab
  exact hab

private lemma top_ne_bot_of_two_le {t : ℕ} (ht : 2 ≤ t) :
    (⊤ : SimpleGraph (Fin t)) ≠ ⊥ := by
  intro hbot
  have hadj : (⊤ : SimpleGraph (Fin t)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    Fin.ne_of_val_ne Nat.zero_ne_one
  rw [hbot] at hadj
  exact hadj

private lemma walk_map_isCycle_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    (c.map f).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_map]
    exact hc.edges_nodup.map (Sym2.map.injective hf)
  · intro hnil
    have hlen := congrArg Walk.length hnil
    rw [Walk.length_map, Walk.length_nil] at hlen
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons _ _ => simp at hlen
  · rw [Walk.support_map, ← List.map_tail]
    exact hc.support_nodup.map hf

end Helpers

/-! ### 2. Section 4.2: External Cycles (`thm:noexternalcycle`) -/

section NoExternalCycle

/-- Build a simple-graph walk of length `L` from an adjacent vertex chain `f 0, ..., f L`. -/
private def walkOfChain {V : Type*} {F : SimpleGraph V} (f : ℕ → V) :
    ∀ (L : ℕ), (∀ i < L, F.Adj (f i) (f (i + 1))) → F.Walk (f 0) (f L)
  | 0, _ => .nil
  | L + 1, h => .cons (h 0 (Nat.zero_lt_succ L))
      (walkOfChain (fun i ↦ f (i + 1)) L fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))

private lemma walkOfChain_length {V : Type*} {F : SimpleGraph V} :
    ∀ (L : ℕ) (f : ℕ → V) (h : ∀ i < L, F.Adj (f i) (f (i + 1))),
      (walkOfChain f L h).length = L
  | 0, _, _ => rfl
  | L + 1, f, h => by
    simp only [walkOfChain, Walk.length_cons,
      walkOfChain_length L (fun i ↦ f (i + 1)) (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))]

private lemma walkOfChain_support {V : Type*} {F : SimpleGraph V} :
    ∀ (L : ℕ) (f : ℕ → V) (h : ∀ i < L, F.Adj (f i) (f (i + 1))),
      (walkOfChain f L h).support = (List.range (L + 1)).map f
  | 0, f, _ => rfl
  | L + 1, f, h => by
    simp only [walkOfChain, Walk.support_cons,
      walkOfChain_support L (fun i ↦ f (i + 1)) (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

private lemma walkOfChain_edges {V : Type*} {F : SimpleGraph V} :
    ∀ (L : ℕ) (f : ℕ → V) (h : ∀ i < L, F.Adj (f i) (f (i + 1))),
      (walkOfChain f L h).edges = (List.range L).map (fun i ↦ s(f i, f (i + 1)))
  | 0, _, _ => rfl
  | L + 1, f, h => by
    simp only [walkOfChain, Walk.edges_cons,
      walkOfChain_edges L (fun i ↦ f (i + 1)) (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

private lemma walkOfChain_isCycle {V : Type*} {F : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : ℕ → V) (h : ∀ i < L, F.Adj (f i) (f (i + 1)))
    (hclosed : f L = f 0)
    (hinj : ∀ i < L, ∀ j < L, f i = f j → i = j) :
    ((walkOfChain f L h).copy rfl hclosed).IsCycle := by
  have hnodup_edges : (walkOfChain f L h).edges.Nodup := by
    rw [walkOfChain_edges, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hinj i hi j hj h1
    · by_cases hi1 : i + 1 < L
      · by_cases hj1 : j + 1 < L
        · have := hinj i hi (j + 1) hj1 h1
          have := hinj (i + 1) hi1 j hj h2
          omega
        · have hjL : j + 1 = L := by omega
          rw [hjL, hclosed] at h1
          have hi0 : i = 0 := hinj i hi 0 (by omega) h1
          rw [hi0] at h2
          have hj_eq : j = 1 := (hinj 1 (by omega) j hj h2).symm
          omega
      · have hiL : i + 1 = L := by omega
        rw [hiL, hclosed] at h2
        have hj0 : j = 0 := (hinj 0 (by omega) j hj h2).symm
        rw [hj0] at h1
        have hi_eq : i = 1 := hinj i hi 1 (by omega) h1
        omega
  have hnodup_tail : (walkOfChain f L h).support.tail.Nodup := by
    rw [walkOfChain_support, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    dsimp only [Function.comp_apply] at hij
    change f (i + 1) = f (j + 1) at hij
    by_cases hi1 : i + 1 < L <;> by_cases hj1 : j + 1 < L
    · have := hinj (i + 1) hi1 (j + 1) hj1 hij; omega
    · have hjL : j + 1 = L := by omega
      rw [hjL, hclosed] at hij
      have := hinj (i + 1) hi1 0 (by omega) hij; omega
    · have hiL : i + 1 = L := by omega
      rw [hiL, hclosed] at hij
      have := hinj 0 (by omega) (j + 1) hj1 hij; omega
    · omega
  rw [Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_copy]; exact hnodup_edges
  · intro hnil
    have hlen := congrArg Walk.length hnil
    rw [Walk.length_copy, walkOfChain_length, Walk.length_nil] at hlen
    omega
  · rw [Walk.support_copy]; exact hnodup_tail

/-- Build a Berge hypergraph walk from chains of vertices and hyperedges. -/
private def hyperWalkOfChain {V : Type*} (ℋ : Hypergraph V) (f : ℕ → V) (e : ℕ → Set V) :
    ∀ (L : ℕ), f L ∈ V(ℋ) →
      (∀ i < L, e i ∈ E(ℋ) ∧ f i ∈ e i ∧ f (i + 1) ∈ e i ∧ f i ≠ f (i + 1)) →
      ℋ.Walk (f 0) (f L)
  | 0, h0, _ => .nil h0
  | L + 1, hL, h =>
    let h0 := h 0 (Nat.zero_lt_succ L)
    .cons (e 0) h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
      (hyperWalkOfChain ℋ (fun i ↦ f (i + 1)) (fun i ↦ e (i + 1)) L hL
        fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))

private lemma hyperWalkOfChain_length {V : Type*} (ℋ : Hypergraph V) :
    ∀ (L : ℕ) (f : ℕ → V) (e : ℕ → Set V) (hL : f L ∈ V(ℋ))
      (h : ∀ i < L, e i ∈ E(ℋ) ∧ f i ∈ e i ∧ f (i + 1) ∈ e i ∧ f i ≠ f (i + 1)),
      (hyperWalkOfChain ℋ f e L hL h).length = L
  | 0, _, _, _, _ => rfl
  | L + 1, f, e, hL, h => by
    simp only [hyperWalkOfChain, Hypergraph.Walk.length_cons,
      hyperWalkOfChain_length ℋ L (fun i ↦ f (i + 1)) (fun i ↦ e (i + 1)) hL
        (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))]

private lemma hyperWalkOfChain_vertices {V : Type*} (ℋ : Hypergraph V) :
    ∀ (L : ℕ) (f : ℕ → V) (e : ℕ → Set V) (hL : f L ∈ V(ℋ))
      (h : ∀ i < L, e i ∈ E(ℋ) ∧ f i ∈ e i ∧ f (i + 1) ∈ e i ∧ f i ≠ f (i + 1)),
      (hyperWalkOfChain ℋ f e L hL h).vertices = (List.range (L + 1)).map f
  | 0, _, _, _, _ => rfl
  | L + 1, f, e, hL, h => by
    simp only [hyperWalkOfChain, Hypergraph.Walk.vertices_cons,
      hyperWalkOfChain_vertices ℋ L (fun i ↦ f (i + 1)) (fun i ↦ e (i + 1)) hL
        (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

private lemma hyperWalkOfChain_edges {V : Type*} (ℋ : Hypergraph V) :
    ∀ (L : ℕ) (f : ℕ → V) (e : ℕ → Set V) (hL : f L ∈ V(ℋ))
      (h : ∀ i < L, e i ∈ E(ℋ) ∧ f i ∈ e i ∧ f (i + 1) ∈ e i ∧ f i ≠ f (i + 1)),
      (hyperWalkOfChain ℋ f e L hL h).edges = (List.range L).map e
  | 0, _, _, _, _ => rfl
  | L + 1, f, e, hL, h => by
    simp only [hyperWalkOfChain, Hypergraph.Walk.edges_cons,
      hyperWalkOfChain_edges ℋ L (fun i ↦ f (i + 1)) (fun i ↦ e (i + 1)) hL
        (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

private lemma exists_hyperWalk_cast {V : Type*} {ℋ : Hypergraph V} {a b c : V}
    (h : b = c) (w : ℋ.Walk a b) :
    ∃ w' : ℋ.Walk a c,
      w'.length = w.length ∧ w'.edges = w.edges ∧ w'.vertices = w.vertices := by
  subst h; exact ⟨w, rfl, rfl, rfl⟩

/-- In the primal graph of a `t`-uniform hypergraph (`t ≥ 3`) with `egirth > 3`, every `t`-clique
equals a hyperedge of the hypergraph. -/
private lemma primalGraph_clique_eq_hyperedge {V : Type*} {t : ℕ} (ht : 3 ≤ t)
    {ℋ : Hypergraph V} (hUnif : ℋ.IsUniform t) (hGirth : (3 : ℕ∞) < ℋ.egirth)
    {S : Finset V} (hS : ℋ.primalGraph.IsNClique t S) :
    ∃ e ∈ E(ℋ), (S : Set V) = e := by
  classical
  have hS_card : S.card = t := hS.card_eq
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b, hbS⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem haS, hS_card]; omega : 0 < (S.erase a).card)
  have hab : a ≠ b := (Finset.ne_of_mem_erase hbS).symm
  have hbS' : b ∈ S := Finset.mem_of_mem_erase hbS
  obtain ⟨-, e₁, he₁, ha₁, hb₁⟩ := Hypergraph.primalGraph_adj.mp (hS.isClique haS hbS' hab)
  have hsub : (S : Set V) ⊆ e₁ := by
    intro c hcS
    by_contra hc₁
    have hac : a ≠ c := fun h ↦ hc₁ (h ▸ ha₁)
    have hbc : b ≠ c := fun h ↦ hc₁ (h ▸ hb₁)
    obtain ⟨-, e₂, he₂, ha₂, hc₂⟩ := Hypergraph.primalGraph_adj.mp (hS.isClique haS hcS hac)
    obtain ⟨-, e₃, he₃, hb₃, hc₃⟩ := Hypergraph.primalGraph_adj.mp (hS.isClique hbS' hcS hbc)
    have he₁₂ : e₁ ≠ e₂ := fun h ↦ hc₁ (h ▸ hc₂)
    have he₁₃ : e₁ ≠ e₃ := fun h ↦ hc₁ (h ▸ hc₃)
    have hLin : ℋ.IsLinear := Hypergraph.three_le_egirth_iff_isLinear.mp hGirth.le
    have he₂₃ : e₂ ≠ e₃ := fun h ↦ by
      subst h
      exact hab (hLin.inter_subsingleton he₁ he₂ he₁₂ ⟨ha₁, ha₂⟩ ⟨hb₁, hb₃⟩)
    let w : ℋ.Walk a a := .cons e₁ he₁ ha₁ hb₁ hab (.cons e₃ he₃ hb₃ hc₃ hbc
      (.cons e₂ he₂ hc₂ ha₂ hac.symm (.nil (ℋ.mem_vertexSet_of_mem_edgeSet he₁ ha₁))))
    have hw : w.IsCycle := Hypergraph.Walk.isCycle_iff.mpr
      ⟨by simp [w], by simp [w, hbc, hab.symm, hac.symm], by simp [w, he₁₃, he₁₂, he₂₃.symm]⟩
    have hlt := Hypergraph.lt_egirth.mp hGirth a w hw
    simp [w] at hlt
  refine ⟨e₁, he₁, Set.eq_of_subset_of_ncard_le hsub ?_ (hUnif.finite_of_mem he₁)⟩
  rw [Set.ncard_coe_finset, hS_card, hUnif.ncard_eq he₁]

/-- In a cycle `p` of length `m`, `p.getVert` is injective on `{0, ..., m - 1}`. -/
private lemma cycle_getVert_inj {V : Type*} {F : SimpleGraph V} {u : V} {p : F.Walk u u}
    (hp : p.IsCycle) {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  have hlen_tail : p.support.tail.length = p.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hget_tail : ∀ k (hk : k < p.length),
      p.support.tail[k]'(by omega) = p.getVert (k + 1) := by
    intro k hk
    rw [List.getElem_tail, Walk.getVert_eq_support_getElem p (by omega)]
  have h_succ_inj : ∀ a b, a < p.length → b < p.length →
      p.getVert (a + 1) = p.getVert (b + 1) → a = b := by
    intro a b ha hb h
    have ha' : a < p.support.tail.length := by omega
    have hb' : b < p.support.tail.length := by omega
    have h' : p.support.tail[a]'ha' = p.support.tail[b]'hb' := by
      rw [hget_tail a ha, hget_tail b hb]; exact h
    exact (List.Nodup.getElem_inj_iff hnodup).mp h'
  have h0 : p.getVert 0 = p.getVert p.length := by
    rw [Walk.getVert_zero, Walk.getVert_length]
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rfl
    · have h1 := h_succ_inj (p.length - 1) (j - 1) (by omega) (by omega) (by
        rw [show p.length - 1 + 1 = p.length by omega, show j - 1 + 1 = j by omega, ← h0]
        exact heq)
      omega
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have h1 := h_succ_inj (i - 1) (p.length - 1) (by omega) (by omega) (by
        rw [show i - 1 + 1 = i by omega, show p.length - 1 + 1 = p.length by omega, ← h0]
        exact heq)
      omega
    · have h1 := h_succ_inj (i - 1) (j - 1) (by omega) (by omega) (by
        rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]; exact heq)
      omega

/-- Every cycle of length at most `g` in `ℋ.primalGraph` (when `g < ℋ.egirth` and `3 ≤ g`) has
its vertex support contained in a single hyperedge of `ℋ`. -/
private lemma primalGraph_short_cycle_subset_hyperedge {V : Type*} {g : ℕ} (hg : 3 ≤ g)
    {ℋ : Hypergraph V} (hGirth : (g : ℕ∞) < ℋ.egirth) :
    ∀ m ≤ g, ∀ (u : V) (p : ℋ.primalGraph.Walk u u), p.IsCycle → p.length = m →
      ∃ e ∈ E(ℋ), ∀ x ∈ p.support, x ∈ e := by
  have hLin : ℋ.IsLinear :=
    Hypergraph.three_le_egirth_iff_isLinear.mp
      (le_trans (by exact_mod_cast hg) hGirth.le)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm u p hp hpm
    have hm3 : 3 ≤ m := hpm ▸ hp.three_le_length
    let v : ℕ → V := fun k ↦ p.getVert (k % m)
    have hv_mod : ∀ k, v (k % m) = v k := fun k ↦ by simp [v]
    have hv_adj : ∀ k, ℋ.primalGraph.Adj (v k) (v (k + 1)) := fun k ↦ by
      dsimp only [v]
      have hkm : k % m < m := Nat.mod_lt k (by omega)
      by_cases hlast : k % m + 1 < m
      · have hmod : (k + 1) % m = k % m + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hlast]
        rw [hmod]
        exact p.adj_getVert_succ (by omega)
      · have hkm_eq : k % m = m - 1 := by omega
        have hmod : (k + 1) % m = 0 := by
          rw [Nat.add_mod, hkm_eq, Nat.mod_eq_of_lt (by omega : 1 < m),
            show m - 1 + 1 = m by omega, Nat.mod_self]
        have hlast_adj := p.adj_getVert_succ (i := m - 1) (by omega)
        have hlast : p.getVert (m - 1 + 1) = u := by
          rw [show m - 1 + 1 = m by omega, ← hpm, Walk.getVert_length]
        rw [hlast] at hlast_adj
        rw [hmod, Walk.getVert_zero, hkm_eq]
        exact hlast_adj
    have hv_inj : ∀ i < m, ∀ j < m, v i = v j → i = j := fun i hi j hj heq ↦ by
      dsimp only [v] at heq
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq
      exact cycle_getVert_inj hp (hpm.symm ▸ hi) (hpm.symm ▸ hj) heq
    have hv_sup : ∀ x ∈ p.support, ∃ k < m, v k = x := fun x hx ↦ by
      obtain ⟨k, rfl, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases hk : k < m
      · exact ⟨k, hk, by simp [v, Nat.mod_eq_of_lt hk]⟩
      · have hkm : k = m := by omega
        subst hkm
        refine ⟨0, by omega, ?_⟩
        simp [v, Walk.getVert_zero, ← hpm, Walk.getVert_length]
    have hstep : ∀ k : ℕ, ∃ e ∈ E(ℋ), v k ∈ e ∧ v (k + 1) ∈ e ∧ v k ≠ v (k + 1) := fun k ↦ by
      obtain ⟨hne, e, he, h1, h2⟩ := Hypergraph.primalGraph_adj.mp (hv_adj k)
      exact ⟨e, he, h1, h2, hne⟩
    let edgeOf : ℕ → Set V := fun k ↦ (hstep k).choose
    have hedgeOf : ∀ k : ℕ,
        edgeOf k ∈ E(ℋ) ∧ v k ∈ edgeOf k ∧ v (k + 1) ∈ edgeOf k ∧ v k ≠ v (k + 1) :=
      fun k ↦ (hstep k).choose_spec
    by_cases hnodup : ((List.range m).map edgeOf).Nodup
    · have hv0_eq : v m = v 0 := by simp [v]
      have hv0_mem : v 0 ∈ V(ℋ) :=
        ℋ.mem_vertexSet_of_mem_edgeSet (hedgeOf 0).1 (hedgeOf 0).2.1
      let w0 : ℋ.Walk (v 0) (v m) :=
        hyperWalkOfChain ℋ v edgeOf m (hv0_eq.symm ▸ hv0_mem) (fun i _ ↦ hedgeOf i)
      obtain ⟨w, hw_len0, hw_edges0, hw_verts0⟩ := exists_hyperWalk_cast hv0_eq w0
      have hw_len : w.length = m :=
        hw_len0.trans (hyperWalkOfChain_length ℋ m v edgeOf _ _)
      have hw_edges : w.edges = (List.range m).map edgeOf :=
        hw_edges0.trans (hyperWalkOfChain_edges ℋ m v edgeOf _ _)
      have hw_verts : w.vertices = (List.range (m + 1)).map v :=
        hw_verts0.trans (hyperWalkOfChain_vertices ℋ m v edgeOf _ _)
      have hw_tail : w.vertices.tail.Nodup := by
        rw [hw_verts, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro i hi j hj hij
        rw [List.mem_range] at hi hj
        dsimp only [Function.comp_apply] at hij
        change v (i + 1) = v (j + 1) at hij
        by_cases hi1 : i + 1 < m <;> by_cases hj1 : j + 1 < m
        · have := hv_inj (i + 1) hi1 (j + 1) hj1 hij; omega
        · have hjL : j + 1 = m := by omega
          rw [hjL, hv0_eq] at hij
          have := hv_inj (i + 1) hi1 0 (by omega) hij; omega
        · have hiL : i + 1 = m := by omega
          rw [hiL, hv0_eq] at hij
          have := hv_inj 0 (by omega) (j + 1) hj1 hij; omega
        · omega
      have hw_cyc : w.IsCycle :=
        Hypergraph.Walk.isCycle_iff.mpr ⟨by omega, hw_tail, hw_edges ▸ hnodup⟩
      have hlt := Hypergraph.lt_egirth.mp hGirth (v 0) w hw_cyc
      omega
    · rw [List.nodup_map_iff_inj_on List.nodup_range] at hnodup
      push Not at hnodup
      obtain ⟨i, hi, j, hj, heij, hij_ne⟩ := hnodup
      rw [List.mem_range] at hi hj
      obtain ⟨i₀, j₀, hi₀, hj₀, hij₀, he_eq⟩ :
          ∃ i₀ j₀, i₀ < m ∧ j₀ < m ∧ i₀ < j₀ ∧ edgeOf i₀ = edgeOf j₀ := by
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        exacts [⟨i, j, hi, hj, hlt, heij⟩, ⟨j, i, hj, hi, hgt, heij.symm⟩]
      let e := edgeOf i₀
      have heE : e ∈ E(ℋ) := (hedgeOf i₀).1
      have hvi₀ : v i₀ ∈ e := (hedgeOf i₀).2.1
      have hvi₁ : v (i₀ + 1) ∈ e := (hedgeOf i₀).2.2.1
      have hvj₀ : v j₀ ∈ e := by dsimp only [e]; rw [he_eq]; exact (hedgeOf j₀).2.1
      have hvj₁ : v (j₀ + 1) ∈ e := by dsimp only [e]; rw [he_eq]; exact (hedgeOf j₀).2.2.1
      by_cases hm3_eq : m = 3
      · refine ⟨e, heE, fun x hx ↦ ?_⟩
        obtain ⟨k, hk, rfl⟩ := hv_sup x hx
        by_cases hi1 : i₀ + 1 < m <;> by_cases hj1 : j₀ + 1 < m
        · have hcases : k = i₀ ∨ k = i₀ + 1 ∨ k = j₀ ∨ k = j₀ + 1 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          exacts [hvi₀, hvi₁, hvj₀, hvj₁]
        · have hjeq : j₀ + 1 = m := by omega
          have h0 : v (j₀ + 1) = v 0 := by rw [← hv_mod (j₀ + 1), hjeq, Nat.mod_self]
          have hcases : k = i₀ ∨ k = i₀ + 1 ∨ k = j₀ ∨ k = 0 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          exacts [hvi₀, hvi₁, hvj₀, h0 ▸ hvj₁]
        · have hieq : i₀ + 1 = m := by omega
          omega
        · omega
      · have hm4 : 4 ≤ m := by omega
        obtain ⟨a, b, ha, hb, hgap1, hgap2, hva, hvb⟩ :
            ∃ a b, a < m ∧ b < m ∧ 2 ≤ b - a ∧ b - a ≤ m - 2 ∧ v a ∈ e ∧ v b ∈ e := by
          by_cases h1 : 2 ≤ j₀ - i₀ ∧ j₀ - i₀ ≤ m - 2
          · exact ⟨i₀, j₀, hi₀, hj₀, h1.1, h1.2, hvi₀, hvj₀⟩
          · by_cases hj_next : j₀ = i₀ + 1
            · by_cases hi2 : i₀ + 2 < m
              · refine ⟨i₀, i₀ + 2, hi₀, hi2, by omega, by omega, hvi₀, ?_⟩
                simpa [hj_next, Nat.add_assoc] using hvj₁
              · have hi_val : i₀ = m - 2 := by omega
                have hj_val : j₀ = m - 1 := by omega
                refine ⟨0, m - 2, by omega, by omega, by omega, by omega, ?_, ?_⟩
                · have hmod0 : v (j₀ + 1) = v 0 := by
                    simp [v, hj_val, show m - 1 + 1 = m by omega]
                  exact hmod0 ▸ hvj₁
                · exact hi_val ▸ hvi₀
            · have hi_val : i₀ = 0 := by omega
              have hj_val : j₀ = m - 1 := by omega
              refine ⟨1, m - 1, by omega, by omega, by omega, by omega, ?_, ?_⟩
              · simpa [hi_val] using hvi₁
              · exact hj_val ▸ hvj₀
        have hvab_ne : v a ≠ v b := fun h ↦ by
          have := hv_inj a ha b hb h; omega
        have hchord : ℋ.primalGraph.Adj (v a) (v b) :=
          Hypergraph.primalGraph_adj.mpr ⟨hvab_ne, e, heE, hva, hvb⟩
        let L₁ := b - a + 1
        let f₁ : ℕ → V := fun k ↦ if k < L₁ then v (a + k) else v a
        have hf₁_adj : ∀ k < L₁, ℋ.primalGraph.Adj (f₁ k) (f₁ (k + 1)) := by
          intro k hk
          dsimp only [f₁]
          by_cases hk1 : k + 1 < L₁
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h), ← Nat.add_assoc]
            exact hv_adj (a + k)
          · have hkeq : k = b - a := by omega
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
              show a + k = b by omega]
            exact hchord.symm
        have hf₁_closed : f₁ L₁ = f₁ 0 := by simp [f₁, L₁]
        have hf₁_inj : ∀ r < L₁, ∀ s < L₁, f₁ r = f₁ s → r = s := by
          intro r hr s hs hrs
          dsimp only [f₁] at hrs
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hs h)] at hrs
          have := hv_inj (a + r) (by omega) (a + s) (by omega) hrs
          omega
        let c₁ : ℋ.primalGraph.Walk (f₁ 0) (f₁ 0) :=
          (walkOfChain f₁ L₁ hf₁_adj).copy rfl hf₁_closed
        have hc₁ : c₁.IsCycle := walkOfChain_isCycle (by omega) f₁ hf₁_adj hf₁_closed hf₁_inj
        have hc₁_len : c₁.length = L₁ := by
          rw [Walk.length_copy, walkOfChain_length]
        obtain ⟨eA, heAE, heA_sup⟩ :=
          ih L₁ (by omega) (by omega) (f₁ 0) c₁ hc₁ hc₁_len
        let L₂ := m - (b - a) + 1
        let f₂ : ℕ → V := fun k ↦ if k < L₂ then v (b + k) else v b
        have hf₂_adj : ∀ k < L₂, ℋ.primalGraph.Adj (f₂ k) (f₂ (k + 1)) := by
          intro k hk
          dsimp only [f₂]
          by_cases hk1 : k + 1 < L₂
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h), ← Nat.add_assoc]
            exact hv_adj (b + k)
          · have hkeq : k = m - (b - a) := by omega
            have hbk : (b + k) % m = a := by
              rw [show b + k = m + a by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
            have hvbk : v (b + k) = v a := by simp only [v, hbk, Nat.mod_eq_of_lt ha]
            rw [hvbk]
            exact hchord
        have hf₂_closed : f₂ L₂ = f₂ 0 := by simp [f₂, L₂]
        have hf₂_inj : ∀ r < L₂, ∀ s < L₂, f₂ r = f₂ s → r = s := by
          intro r hr s hs hrs
          dsimp only [f₂] at hrs
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hs h)] at hrs
          have hmod := hv_inj ((b + r) % m) (Nat.mod_lt _ (by omega))
            ((b + s) % m) (Nat.mod_lt _ (by omega)) (by simpa [hv_mod] using hrs)
          by_cases hbr : b + r < m <;> by_cases hbs : b + s < m
          · rw [Nat.mod_eq_of_lt hbr, Nat.mod_eq_of_lt hbs] at hmod; omega
          · rw [Nat.mod_eq_of_lt hbr,
              show (b + s) % m = b + s - m by
                rw [← Nat.mod_eq_of_lt (by omega : b + s - m < m),
                  ← Nat.add_mod_left m (b + s - m), show m + (b + s - m) = b + s by omega]]
              at hmod
            omega
          · rw [Nat.mod_eq_of_lt hbs,
              show (b + r) % m = b + r - m by
                rw [← Nat.mod_eq_of_lt (by omega : b + r - m < m),
                  ← Nat.add_mod_left m (b + r - m), show m + (b + r - m) = b + r by omega]]
              at hmod
            omega
          · rw [show (b + r) % m = b + r - m by
                rw [← Nat.mod_eq_of_lt (by omega : b + r - m < m),
                  ← Nat.add_mod_left m (b + r - m), show m + (b + r - m) = b + r by omega],
              show (b + s) % m = b + s - m by
                rw [← Nat.mod_eq_of_lt (by omega : b + s - m < m),
                  ← Nat.add_mod_left m (b + s - m), show m + (b + s - m) = b + s by omega]]
              at hmod
            omega
        let c₂ : ℋ.primalGraph.Walk (f₂ 0) (f₂ 0) :=
          (walkOfChain f₂ L₂ hf₂_adj).copy rfl hf₂_closed
        have hc₂ : c₂.IsCycle := walkOfChain_isCycle (by omega) f₂ hf₂_adj hf₂_closed hf₂_inj
        have hc₂_len : c₂.length = L₂ := by
          rw [Walk.length_copy, walkOfChain_length]
        obtain ⟨eB, heBE, heB_sup⟩ :=
          ih L₂ (by omega) (by omega) (f₂ 0) c₂ hc₂ hc₂_len
        have hc₁_mem : ∀ k < L₁, v (a + k) ∈ c₁.support := fun k hk ↦ by
          rw [Walk.support_copy, walkOfChain_support, List.mem_map]
          exact ⟨k, List.mem_range.mpr (by omega), by simp [f₁, hk]⟩
        have hc₂_mem : ∀ k < L₂, v (b + k) ∈ c₂.support := fun k hk ↦ by
          rw [Walk.support_copy, walkOfChain_support, List.mem_map]
          exact ⟨k, List.mem_range.mpr (by omega), by simp [f₂, hk]⟩
        have hva_A : v a ∈ eA := heA_sup _ (by simpa using hc₁_mem 0 (by omega))
        have hvb_A : v b ∈ eA :=
          heA_sup _ (by simpa [show a + (b - a) = b by omega] using hc₁_mem (b - a) (by omega))
        have hva_B : v a ∈ eB := by
          have hmem := hc₂_mem (m - (b - a)) (by omega)
          have hveq : v (b + (m - (b - a))) = v a := by
            simp only [v, show b + (m - (b - a)) = m + a by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt ha]
          exact heB_sup _ (hveq ▸ hmem)
        have hvb_B : v b ∈ eB := heB_sup _ (by simpa using hc₂_mem 0 (by omega))
        have heA_eq : eA = e := by
          by_contra hne
          exact hvab_ne (hLin.inter_subsingleton heAE heE hne ⟨hva_A, hva⟩ ⟨hvb_A, hvb⟩)
        have heB_eq : eB = e := by
          by_contra hne
          exact hvab_ne (hLin.inter_subsingleton heBE heE hne ⟨hva_B, hva⟩ ⟨hvb_B, hvb⟩)
        refine ⟨e, heE, fun x hx ↦ ?_⟩
        obtain ⟨k, hk, rfl⟩ := hv_sup x hx
        by_cases hka : k < a
        · have hmem := hc₂_mem (m - b + k) (by omega)
          have hveq : v (b + (m - b + k)) = v k := by
            simp only [v, show b + (m - b + k) = m + k by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hk]
          exact heB_eq ▸ heB_sup _ (hveq ▸ hmem)
        · by_cases hkb : k ≤ b
          · have hmem := hc₁_mem (k - a) (by omega)
            rw [show a + (k - a) = k by omega] at hmem
            exact heA_eq ▸ heA_sup _ hmem
          · have hmem := hc₂_mem (k - b) (by omega)
            rw [show b + (k - b) = k by omega] at hmem
            exact heB_eq ▸ heB_sup _ hmem

/-- Peeling lemma: a finite graph on `Fin n` with at least `k * n` edges (`1 ≤ n`, `1 ≤ k`)
contains a nonempty induced subgraph of minimum degree at least `k`. -/
private lemma exists_induce_minDegree_of_card_edges {n k : ℕ} (hn : 1 ≤ n)
    (R : SimpleGraph (Fin n)) [DecidableRel R.Adj]
    (hE : k * n ≤ R.edgeFinset.card) :
    ∃ (S : Finset (Fin n)), S.Nonempty ∧
      ∀ z : (S : Set (Fin n)), k ≤ (R.induce (S : Set (Fin n))).degree z := by
  classical
  let Esub : Finset (Fin n) → Finset (Sym2 (Fin n)) :=
    fun S ↦ R.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S)
  have hpeel : ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m → S.Nonempty →
      k * S.card ≤ (Esub S).card →
      ∃ S₀ : Finset (Fin n), S₀.Nonempty ∧
        ∀ v ∈ S₀, k ≤ (R.neighborFinset v ∩ S₀).card := by
    intro m
    induction m with
    | zero =>
      intro S hm hne _
      have hpos : 0 < S.card := hne.card_pos
      omega
    | succ m ih =>
      intro S hm hne hcard
      by_cases hdeg : ∀ v ∈ S, k ≤ (R.neighborFinset v ∩ S).card
      · exact ⟨S, hne, hdeg⟩
      · push Not at hdeg
        obtain ⟨v, hvS, hvdeg⟩ := hdeg
        let S' := S.erase v
        have hsub_le : Esub S' ⊆ Esub S := by
          intro e he
          simp only [Esub, Finset.mem_filter] at he ⊢
          exact ⟨he.1, fun x hx ↦ Finset.mem_of_mem_erase (he.2 x hx)⟩
        have hsdiff_card : (Esub S \ Esub S').card ≤ (R.neighborFinset v ∩ S).card := by
          let f : Fin n → Sym2 (Fin n) := fun w ↦ s(v, w)
          have hsub_img : Esub S \ Esub S' ⊆ (R.neighborFinset v ∩ S).image f := by
            intro e he
            rw [Finset.mem_sdiff] at he
            simp only [Esub, Finset.mem_filter, not_and] at he
            have hnotall : ¬ ∀ x ∈ e, x ∈ S' := he.2 he.1.1
            push Not at hnotall
            obtain ⟨x, hxe, hxS'⟩ := hnotall
            have hxS : x ∈ S := he.1.2 x hxe
            have hxv : x = v := by
              by_contra hne'
              exact hxS' (Finset.mem_erase.mpr ⟨hne', hxS⟩)
            subst hxv
            induction e using Sym2.inductionOn with | hf a b =>
            have hab : R.Adj a b := R.mem_edgeFinset.mp he.1.1
            rcases Sym2.mem_iff.mp hxe with h | h
            · refine Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr
                ⟨(R.mem_neighborFinset x b).mpr (h ▸ hab), he.1.2 b (Sym2.mem_mk_right a b)⟩, ?_⟩
              dsimp only [f]; rw [← h]
            · refine Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr
                ⟨(R.mem_neighborFinset x a).mpr (h ▸ hab.symm),
                  he.1.2 a (Sym2.mem_mk_left a b)⟩, ?_⟩
              dsimp only [f]; rw [← h, Sym2.eq_swap]
          exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
        have hsum_card : (Esub S).card = (Esub S').card + (Esub S \ Esub S').card := by
          rw [add_comm, Finset.card_sdiff_add_card_eq_card hsub_le]
        have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hvS
        have hS'_edges : k * S'.card + 1 ≤ (Esub S').card := by
          have hS_pos : 1 ≤ S.card := hne.card_pos
          have hS_eq : S.card = S'.card + 1 := by omega
          have hmul : k * S.card = k * S'.card + k := by
            rw [hS_eq, Nat.mul_add, Nat.mul_one]
          omega
        have hS'_ne : S'.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hE0 : Esub S' = ∅ := by
            ext e
            simp only [Esub, hemp, Finset.mem_filter, Finset.notMem_empty,
              iff_false, not_and]
            intro heE hall
            induction e using Sym2.inductionOn with | hf a b =>
            exact hall a (Sym2.mem_mk_left a b)
          rw [hE0, Finset.card_empty] at hS'_edges
          omega
        exact ih S' (by omega) hS'_ne (by omega)
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have huniv_E : Esub Finset.univ = R.edgeFinset := by
    ext e; simp [Esub]
  obtain ⟨S₀, hS₀_ne, hS₀_deg⟩ :=
    hpeel n Finset.univ (by simp) huniv_ne (by simpa [huniv_E] using hE)
  refine ⟨S₀, hS₀_ne, fun z ↦ ?_⟩
  have hdeg_eq : (R.induce (S₀ : Set (Fin n))).degree z = (R.neighborFinset z.1 ∩ S₀).card := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ?_)
    · rw [mem_neighborFinset] at hw
      exact Finset.mem_inter.mpr ⟨(R.mem_neighborFinset z.1 w.1).mpr hw, w.2⟩
    · rw [Finset.mem_inter, mem_neighborFinset] at hy
      exact ⟨⟨y, hy.2⟩, (mem_neighborFinset _ _ _).mpr hy.1, rfl⟩
  rw [hdeg_eq]
  exact hS₀_deg z.1 z.2

/-- Double counting in a linear `t`-uniform hypergraph: if every vertex has hyperdegree at least
`k * t` and a two-coloring of `ℋ.primalGraph` has no blue `K_t`, then there are at least `k * n`
red edges. -/
private lemma red_edges_ge_of_no_blue_clique {n t k : ℕ} (ht : 2 ≤ t)
    {ℋ : Hypergraph (Fin n)} (hV : V(ℋ) = Set.univ) (hUnif : ℋ.IsUniform t)
    (hLin : ℋ.IsLinear) (hDeg : ∀ v ∈ V(ℋ), k * t ≤ ℋ.degree v)
    (C : ℋ.primalGraph.EdgeLabeling (Fin 2))
    (hNoK : ¬ (⊤ : SimpleGraph (Fin t)) ⊑ C.labelGraph 1)
    [DecidableRel (C.labelGraph 0).Adj] :
    k * n ≤ (C.labelGraph 0).edgeFinset.card := by
  classical
  let E_fin : Finset (Set (Fin n)) := (Set.toFinite E(ℋ)).toFinset
  have hmem_E : ∀ e, e ∈ E_fin ↔ e ∈ E(ℋ) := fun e ↦ Set.Finite.mem_toFinset _
  have hsum_v : n * (k * t) ≤
      ∑ v : Fin n, ∑ e ∈ E_fin, if v ∈ e then (1 : ℕ) else 0 := by
    calc n * (k * t) = ∑ _v : Fin n, k * t := by simp
      _ ≤ ∑ v : Fin n, ℋ.degree v :=
          Finset.sum_le_sum fun v _ ↦ hDeg v (hV.symm ▸ Set.mem_univ v)
      _ = ∑ v : Fin n, ∑ e ∈ E_fin, if v ∈ e then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Hypergraph.degree_def, Finset.sum_boole, Nat.cast_id]
          have hinc_eq :
              (ℋ.incEdges v) = ((E_fin.filter (fun e ↦ v ∈ e) : Finset _) : Set _) := by
            ext e
            simp only [Hypergraph.mem_incEdges_iff, Finset.mem_coe, Finset.mem_filter, hmem_E]
          rw [hinc_eq, Set.ncard_coe_finset]
  have hsum_e : (∑ e ∈ E_fin, ∑ v : Fin n, if v ∈ e then (1 : ℕ) else 0) = E_fin.card * t := by
    calc (∑ e ∈ E_fin, ∑ v : Fin n, if v ∈ e then (1 : ℕ) else 0)
        = ∑ e ∈ E_fin, t := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
          have he_eq : ((Finset.univ.filter (fun v : Fin n ↦ v ∈ e) : Finset _) : Set _) = e := by
            ext v; simp
          rw [← Set.ncard_coe_finset, he_eq, hUnif.ncard_eq ((hmem_E e).mp he)]
      _ = E_fin.card * t := by simp
  have hE_ge : k * n ≤ E_fin.card := by
    rw [Finset.sum_comm, hsum_e] at hsum_v
    have hmul : k * n * t ≤ E_fin.card * t := by
      have : n * (k * t) = k * n * t := by ring
      omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hred_ex :
      ∀ e ∈ E_fin, ∃ a b : Fin n, a ∈ e ∧ b ∈ e ∧ a ≠ b ∧ (C.labelGraph 0).Adj a b := by
    intro e he
    have heE : e ∈ E(ℋ) := (hmem_E e).mp he
    have he_fin : e.Finite := Set.toFinite e
    have he_card : he_fin.toFinset.card = t := by
      rw [← Set.ncard_eq_toFinset_card e he_fin, hUnif.ncard_eq heE]
    let eqv : Fin t ≃ he_fin.toFinset := (he_fin.toFinset.equivFinOfCardEq he_card).symm
    by_contra! hall
    apply hNoK
    refine ⟨⟨⟨fun i ↦ (eqv i).1, fun {i j} hij ↦ ?_⟩,
      fun _ _ h ↦ eqv.injective (Subtype.ext h)⟩⟩
    have hi : (eqv i).1 ∈ e := he_fin.mem_toFinset.mp (eqv i).2
    have hj : (eqv j).1 ∈ e := he_fin.mem_toFinset.mp (eqv j).2
    have hne : (eqv i).1 ≠ (eqv j).1 := fun h ↦ hij (eqv.injective (Subtype.ext h))
    have hadj : ℋ.primalGraph.Adj (eqv i).1 (eqv j).1 :=
      Hypergraph.primalGraph_adj.mpr ⟨hne, e, heE, hi, hj⟩
    refine labelGraph_adj_iff_get.mpr ⟨hadj, fin2_ne_zero fun h0 ↦ ?_⟩
    exact hall (eqv i).1 (eqv j).1 hi hj hne (labelGraph_adj_iff_get.mpr ⟨hadj, h0⟩)
  let pick : E_fin → Sym2 (Fin n) := fun e ↦
    let h := hred_ex e.1 e.2
    s(h.choose, h.choose_spec.choose)
  have hpick_mem : ∀ e : E_fin, pick e ∈ (C.labelGraph 0).edgeFinset := fun e ↦ by
    have hs := (hred_ex e.1 e.2).choose_spec.choose_spec
    exact (C.labelGraph 0).mem_edgeFinset.mpr hs.2.2.2
  have hpick_inj : Function.Injective pick := by
    intro e₁ e₂ h12
    have hs₁ := (hred_ex e₁.1 e₁.2).choose_spec.choose_spec
    have hs₂ := (hred_ex e₂.1 e₂.2).choose_spec.choose_spec
    have ha₁ : (hred_ex e₁.1 e₁.2).choose ∈ e₁.1 := hs₁.1
    have hb₁ : (hred_ex e₁.1 e₁.2).choose_spec.choose ∈ e₁.1 := hs₁.2.1
    have hne₁ : (hred_ex e₁.1 e₁.2).choose ≠ (hred_ex e₁.1 e₁.2).choose_spec.choose := hs₁.2.2.1
    have ha₂ : (hred_ex e₁.1 e₁.2).choose ∈ e₂.1 := by
      rcases Sym2.eq_iff.mp h12 with ⟨h1, _⟩ | ⟨h1, _⟩
      exacts [h1 ▸ hs₂.1, h1 ▸ hs₂.2.1]
    have hb₂ : (hred_ex e₁.1 e₁.2).choose_spec.choose ∈ e₂.1 := by
      rcases Sym2.eq_iff.mp h12 with ⟨_, h2⟩ | ⟨_, h2⟩
      exacts [h2 ▸ hs₂.2.1, h2 ▸ hs₂.1]
    apply Subtype.ext
    by_contra hne_e
    exact hne₁ (hLin.inter_subsingleton ((hmem_E e₁.1).mp e₁.2) ((hmem_E e₂.1).mp e₂.2)
      hne_e ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩)
  have hcard_le : E_fin.card ≤ (C.labelGraph 0).edgeFinset.card := by
    calc E_fin.card = (Finset.univ : Finset E_fin).card := (Fintype.card_coe E_fin).symm
      _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hpick_inj).symm
      _ ≤ (C.labelGraph 0).edgeFinset.card := Finset.card_le_card fun x hx ↦ by
          obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hx
          exact hpick_mem e
  exact hE_ge.trans hcard_le

/-- **Theorem `thm:non-equivalentpairs` (b), sharp repaired version**
(`\label{thm:noexternalcycle}`, `paper.tex:253`, `805-824`): if `T` is a finite tree with at
least three vertices, `t ≥ 3`, and `H` contains a `t`-clique `K` together with a cycle meeting
at least two distinct vertices of `K` and at least one vertex outside `K`, then
`(T, K_t) ≁ (G, H)`. -/
theorem thm_noExternalCycle {t : ℕ} (ht : 3 ≤ t) {W V_G V_H : Type*}
    [Finite W] [Finite V_G] [Finite V_H]
    {T : SimpleGraph W} {G : SimpleGraph V_G} {H : SimpleGraph V_H}
    (hT : T.IsTree) (hT_card : 3 ≤ Nat.card W)
    (K : Finset V_H) (hK : H.IsNClique t K)
    (v : V_H) (c : H.Walk v v) (hc : c.IsCycle)
    (x₁ x₂ : V_H) (hx₁ : x₁ ∈ c.support) (hx₂ : x₂ ∈ c.support)
    (hx₁K : x₁ ∈ K) (hx₂K : x₂ ∈ K) (hne : x₁ ≠ x₂)
    (h_out : ∃ y ∈ c.support, y ∉ K) :
    ¬ AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) G H := by
  classical
  intro hEq
  have hT_ne : T ≠ ⊥ := ne_bot_of_connected_nontrivial hT.connected
    (Finite.one_lt_card_iff_nontrivial.mp (by omega))
  have hKt_ne : (⊤ : SimpleGraph (Fin t)) ≠ ⊥ := top_ne_bot_of_two_le (by omega)
  obtain ⟨hG_ne, _⟩ := ne_bot_of_areRamseyEquiv hT_ne hKt_ne hEq
  let g := c.length
  have hg : 3 ≤ g := hc.three_le_length
  let k := Nat.card W - 1
  have hk : 1 ≤ k := by omega
  obtain ⟨n, ℋ, hn, hV, -, hUnif, hGirth, hDeg⟩ :=
    erdos_hajnal_high_girth_minDegree_univ (t := t) (kt := k * t) (g := g)
      (by omega) (Nat.mul_pos hk (by omega))
  let F := ℋ.primalGraph
  have hLin : ℋ.IsLinear :=
    Hypergraph.three_le_egirth_iff_isLinear.mp (le_trans (by exact_mod_cast hg) hGirth.le)
  have hnotH : ¬ H ⊑ F := by
    rintro ⟨f⟩
    let S : Finset (Fin n) := K.image f
    have hS_clique : F.IsNClique t S := by
      refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
      · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hb
        exact f.toHom.map_adj (hK.isClique hu₁ hu₂ fun h ↦ hab (congrArg f h))
      · dsimp only [S]
        have hfinj : Function.Injective (f : V_H → Fin n) := f.injective
        rw [Finset.card_image_of_injective K hfinj, hK.card_eq]
    have hGirth3 : (3 : ℕ∞) < ℋ.egirth := lt_of_le_of_lt (by exact_mod_cast hg) hGirth
    obtain ⟨eK, heKE, heK_eq⟩ := primalGraph_clique_eq_hyperedge ht hUnif hGirth3 hS_clique
    let c' : F.Walk (f v) (f v) := c.map f.toHom
    have hc' : c'.IsCycle := walk_map_isCycle_of_injective f.toHom f.injective hc
    have hc'_len : c'.length = g := Walk.length_map f.toHom c
    obtain ⟨eC, heCE, heC_sup⟩ :=
      primalGraph_short_cycle_subset_hyperedge hg hGirth g le_rfl (f v) c' hc' hc'_len
    have hfx₁_C : f x₁ ∈ eC := heC_sup _ (by rw [Walk.support_map]; exact List.mem_map_of_mem hx₁)
    have hfx₂_C : f x₂ ∈ eC := heC_sup _ (by rw [Walk.support_map]; exact List.mem_map_of_mem hx₂)
    have hfx₁_K : f x₁ ∈ eK := heK_eq ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem f hx₁K)
    have hfx₂_K : f x₂ ∈ eK := heK_eq ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem f hx₂K)
    have heC_eq : eC = eK := by
      by_contra hne_e
      exact f.injective.ne hne
        (hLin.inter_subsingleton heCE heKE hne_e ⟨hfx₁_C, hfx₁_K⟩ ⟨hfx₂_C, hfx₂_K⟩)
    obtain ⟨y, hyc, hyK⟩ := h_out
    have hfy_K : f y ∈ eK :=
      heC_eq ▸ heC_sup _ (by rw [Walk.support_map]; exact List.mem_map_of_mem hyc)
    rw [← heK_eq, Finset.mem_coe, Finset.mem_image] at hfy_K
    obtain ⟨z, hzK, hzy⟩ := hfy_K
    exact hyK (f.injective hzy ▸ hzK)
  have hF_not_GH : ¬ F.IsEdgeRamsey₂ G H := by
    intro hRam
    rcases isEdgeRamsey₂_iff.mp hRam (fun _ ↦ 1) with hG0 | hH1
    · exact free_bot hG_ne (hG0.mono_right fun {_ _} hxy ↦
        False.elim (zero_ne_one (labelGraph_adj_iff_get.mp hxy).2.symm))
    · exact hnotH (hH1.mono_right (EdgeLabeling.labelGraph_le _))
  have hF_TK : F.IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin t)) := by
    rw [isEdgeRamsey₂_iff]
    intro C
    by_cases hK1 : (⊤ : SimpleGraph (Fin t)) ⊑ C.labelGraph 1
    · exact Or.inr hK1
    · left
      have hRed := red_edges_ge_of_no_blue_clique (by omega) hV hUnif hLin hDeg C hK1
      obtain ⟨S, hSne, hSdeg⟩ := exists_induce_minDegree_of_card_edges hn (C.labelGraph 0) hRed
      have : Nonempty (S : Set (Fin n)) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
      have hTS : T ⊑ (C.labelGraph 0).induce (S : Set (Fin n)) :=
        greedy_tree_isContained_of_minDegree hT hSdeg
      exact hTS.trans ⟨(Embedding.induce (S : Set (Fin n))).toCopy⟩
  exact hF_not_GH ((hEq.isEdgeRamsey₂_iff F).mp hF_TK)

end NoExternalCycle

/-! ### 3. Counterexample, Disproof, and Non-Vacuity for Theorem 1.7(b) -/

section CounterexampleAndNonvacuity

/-- If `starGraph (0 : Fin 3)` (`K_{1, 2}`) is not contained in `R`, then every vertex has degree
at most `1` in `R`. -/
private lemma starGraph_fin3_maxDeg_one {V : Type*} {R : SimpleGraph V}
    (hno : ¬ starGraph (0 : Fin 3) ⊑ R) {x y z : V} (hxy : R.Adj x y) (hxz : R.Adj x z) :
    y = z := by
  by_contra hyz
  let f : Fin 3 → V := ![x, y, z]
  have hfx : f 0 = x := rfl
  have hfy : f 1 = y := rfl
  have hfz : f 2 = z := rfl
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
    exacts [rfl, absurd hij hxy.ne, absurd hij hxz.ne,
      absurd hij.symm hxy.ne, rfl, absurd hij hyz,
      absurd hij.symm hxz.ne, absurd hij.symm hyz, rfl]
  apply hno
  refine ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, hinj⟩⟩
  rw [starGraph_adj] at hij
  fin_cases i <;> fin_cases j
  all_goals simp_all [f, hxy.symm, hxz.symm]

/-- Direct proof that `(K_{1, 2}, K_{10}) ~ (K_{1, 2}, K_{10} · 1 K_3)`, avoiding any external
wovenness dependency. -/
private lemma star_kt_eq_attached_k3 :
    AreRamseyEquiv (starGraph (0 : Fin 3)) (⊤ : SimpleGraph (Fin 10))
      (starGraph (0 : Fin 3)) (cliqueAttachedCliques 10 1 3) := by
  classical
  rw [areRamseyEquiv_iff]
  intro V _ F
  constructor
  · intro hRam
    by_contra hnot
    rw [isEdgeRamsey₂_iff] at hnot
    obtain ⟨φ₁, hφ₁⟩ := not_forall.mp hnot
    obtain ⟨hnoG, hnoH⟩ := not_or.mp hφ₁
    let R₁ := φ₁.labelGraph 0
    let B₁ := φ₁.labelGraph 1
    have hR₁_deg : ∀ x y z : V, R₁.Adj x y → R₁.Adj x z → y = z :=
      fun x y z hxy hxz ↦ starGraph_fin3_maxDeg_one hnoG hxy hxz
    have hattach_absurd : ∀ {K : Finset V} (_ : B₁.IsNClique 10 K) {a : V} (ha : a ∈ K)
        {x y : V} (hxK : x ∉ K) (hyK : y ∉ K) (hxy : x ≠ y)
        (hax : B₁.Adj a x) (hay : B₁.Adj a y) (hxy_B : B₁.Adj x y), False := by
      intro K hK a ha x y hxK hyK hxy hax hay hxy_B
      apply hnoH
      let eqK : Fin 10 ≃ K := (Finset.equivFinOfCardEq hK.card_eq).symm
      let swap0 : Equiv.Perm K := Equiv.swap (eqK 0) ⟨a, ha⟩
      let gInl : Fin 10 → V := fun i ↦ (swap0 (eqK i)).1
      have hgInl_inj : Function.Injective gInl := fun i j h ↦
        eqK.injective (swap0.injective (Subtype.ext h))
      have hgInl_mem : ∀ i : Fin 10, gInl i ∈ K := fun i ↦ (swap0 (eqK i)).2
      have hgInl_zero : gInl 0 = a := by simp [gInl, swap0]
      let g : Fin 10 ⊕ (Fin 1 × Fin 2) → V
        | .inl i => gInl i
        | .inr (_, j) => if j = 0 then x else y
      have hg_inj : Function.Injective g := by
        rintro (i | ⟨p₁, j₁⟩) (j | ⟨p₂, j₂⟩) h
        · exact congrArg Sum.inl (hgInl_inj h)
        · dsimp only [g] at h
          split_ifs at h
          · exact (hxK (h ▸ hgInl_mem i)).elim
          · exact (hyK (h ▸ hgInl_mem i)).elim
        · dsimp only [g] at h
          split_ifs at h
          · exact (hxK (h.symm ▸ hgInl_mem j)).elim
          · exact (hyK (h.symm ▸ hgInl_mem j)).elim
        · dsimp only [g] at h
          have hp : p₁ = p₂ := Subsingleton.elim p₁ p₂
          subst hp
          fin_cases j₁ <;> fin_cases j₂
          · rfl
          · exact (hxy h).elim
          · exact (hxy h.symm).elim
          · rfl
      refine ⟨⟨⟨g, ?_⟩, hg_inj⟩⟩
      rintro (i | ⟨p₁, j₁⟩) (j | ⟨p₂, j₂⟩) hadj
      · simp only [cliqueAttachedCliques_adj_inl_inl] at hadj
        exact hK.isClique (hgInl_mem i) (hgInl_mem j) (fun h ↦ hadj (hgInl_inj h))
      · simp only [cliqueAttachedCliques_adj_inl_inr] at hadj
        have hi0 : i = 0 := Fin.ext (hadj.trans (congrArg Fin.val (Fin.eq_zero p₂)))
        rw [hi0]
        dsimp only [g]
        rw [hgInl_zero]
        split_ifs
        · exact hax
        · exact hay
      · simp only [cliqueAttachedCliques_adj_inr_inl] at hadj
        have hj0 : j = 0 := Fin.ext (hadj.symm.trans (congrArg Fin.val (Fin.eq_zero p₁)))
        rw [hj0]
        dsimp only [g]
        rw [hgInl_zero]
        split_ifs
        · exact hax.symm
        · exact hay.symm
      · simp only [cliqueAttachedCliques_adj_inr_inr] at hadj
        dsimp only [g]
        fin_cases j₁ <;> fin_cases j₂
        · exact (hadj.2 rfl).elim
        · exact hxy_B
        · exact hxy_B.symm
        · exact (hadj.2 rfl).elim
    have := Fintype.ofFinite V
    let famPred : Finset (Finset V) → Prop := fun ℬ ↦
      (∀ K ∈ ℬ, B₁.IsNClique 10 K) ∧ (ℬ : Set (Finset V)).Pairwise Disjoint
    let allFam := (Finset.univ : Finset (Finset (Finset V))).filter famPred
    obtain ⟨ℬ, hℬ_mem, hℬ_max⟩ := Finset.exists_max_image allFam Finset.card
      ⟨∅, by simp [allFam, famPred]⟩
    obtain ⟨hℬ_cl, hℬ_disj⟩ := (Finset.mem_filter.mp hℬ_mem).2
    have hℬ_max_inter : ∀ K' : Finset V, B₁.IsNClique 10 K' →
        ∃ K ∈ ℬ, (K ∩ K').Nonempty := by
      intro K' hK'
      by_contra! hdisj
      have hnot_mem : K' ∉ ℬ := fun hm ↦ by
        have hself := hdisj K' hm
        rw [Finset.inter_self] at hself
        have hc : 0 < K'.card := by rw [hK'.card_eq]; decide
        exact (Finset.card_pos.mp hc).ne_empty hself
      have hmem' : insert K' ℬ ∈ allFam := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro K hK; rcases Finset.mem_insert.mp hK with rfl | hK
          · exact hK'
          · exact hℬ_cl K hK
        · intro K₁ hK₁ K₂ hK₂ hne
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hK₁ hK₂
          rcases hK₁ with rfl | hK₁ <;> rcases hK₂ with rfl | hK₂
          · exact (hne rfl).elim
          · exact Finset.disjoint_iff_inter_eq_empty.mpr
              (by rw [Finset.inter_comm]; exact hdisj K₂ hK₂)
          · exact Finset.disjoint_iff_inter_eq_empty.mpr (hdisj K₁ hK₁)
          · exact hℬ_disj hK₁ hK₂ hne
      have hcard_le := hℬ_max (insert K' ℬ) hmem'
      rw [Finset.card_insert_of_notMem hnot_mem] at hcard_le
      omega
    have h_inter_ge9 : ∀ K ∈ ℬ, ∀ K' : Finset V, B₁.IsNClique 10 K' →
        (K ∩ K').Nonempty → 9 ≤ (K ∩ K').card := by
      intro K hK K' hK' ⟨a, ha⟩
      rw [Finset.mem_inter] at ha
      by_contra! hlt
      have hsdiff_card : 2 ≤ (K' \ K).card := by
        have h1 := Finset.card_sdiff_add_card_inter K' K
        rw [hK'.card_eq, Finset.inter_comm] at h1
        omega
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hsdiff_card
      obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨y, hyS⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hxS, hS_card]; omega : 0 < (S.erase x).card)
      have hxy : x ≠ y := (Finset.ne_of_mem_erase hyS).symm
      have hyS' : y ∈ S := Finset.mem_of_mem_erase hyS
      have hx_sdiff := Finset.mem_sdiff.mp (hS_sub hxS)
      have hy_sdiff := Finset.mem_sdiff.mp (hS_sub hyS')
      have hax_ne : a ≠ x := fun h ↦ hx_sdiff.2 (h ▸ ha.1)
      have hay_ne : a ≠ y := fun h ↦ hy_sdiff.2 (h ▸ ha.1)
      exact hattach_absurd (hℬ_cl K hK) ha.1 hx_sdiff.2 hy_sdiff.2 hxy
        (hK'.isClique ha.2 hx_sdiff.1 hax_ne)
        (hK'.isClique ha.2 hy_sdiff.1 hay_ne)
        (hK'.isClique hx_sdiff.1 hy_sdiff.1 hxy)
    let eqOf : ∀ K : ℬ, Fin 10 ≃ K.1 := fun K ↦
      (Finset.equivFinOfCardEq (hℬ_cl K.1 K.2).card_eq).symm
    let uM : ℬ → Fin 5 → V := fun K j ↦ (eqOf K ⟨2 * j.1, by omega⟩).1
    let vM : ℬ → Fin 5 → V := fun K j ↦ (eqOf K ⟨2 * j.1 + 1, by omega⟩).1
    let Mset : Set (Sym2 V) := {e | ∃ (K : ℬ) (j : Fin 5), e = s(uM K j, vM K j)}
    have hM_sub : ∀ {K : ℬ} {j : Fin 5}, uM K j ∈ K.1 ∧ vM K j ∈ K.1 ∧ uM K j ≠ vM K j :=
      fun {K j} ↦ ⟨(eqOf K _).2, (eqOf K _).2, fun h ↦ by
        have hv := congrArg Fin.val ((eqOf K).injective (Subtype.ext h))
        dsimp only at hv; omega⟩
    have hM_B₁ : ∀ e ∈ Mset, e ∈ B₁.edgeSet := by
      rintro e ⟨K, j, rfl⟩
      have hs := hM_sub (K := K) (j := j)
      exact (hℬ_cl K.1 K.2).isClique hs.1 hs.2.1 hs.2.2
    have hM_match : ∀ {e₁ e₂ : Sym2 V}, e₁ ∈ Mset → e₂ ∈ Mset →
        (∃ x : V, x ∈ e₁ ∧ x ∈ e₂) → e₁ = e₂ := by
      rintro e₁ e₂ ⟨K₁, j₁, rfl⟩ ⟨K₂, j₂, rfl⟩ ⟨x, hx₁, hx₂⟩
      have hxK₁ : x ∈ K₁.1 := by
        rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
        exacts [hM_sub.1, hM_sub.2.1]
      have hxK₂ : x ∈ K₂.1 := by
        rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
        exacts [hM_sub.1, hM_sub.2.1]
      have hK_eq : K₁ = K₂ := by
        apply Subtype.ext
        by_contra hKne
        exact Finset.disjoint_left.mp (hℬ_disj K₁.2 K₂.2 hKne) hxK₁ hxK₂
      subst hK_eq
      have hj_eq : j₁ = j₂ := by
        rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hx₂ with h2 | h2
        · have hv := congrArg Fin.val ((eqOf K₁).injective (Subtype.ext h2))
          exact Fin.ext (by dsimp only at hv; omega)
        · have hv := congrArg Fin.val ((eqOf K₁).injective (Subtype.ext h2))
          exact Fin.ext (by dsimp only at hv; omega)
        · have hv := congrArg Fin.val ((eqOf K₁).injective (Subtype.ext h2))
          exact Fin.ext (by dsimp only at hv; omega)
        · have hv := congrArg Fin.val ((eqOf K₁).injective (Subtype.ext h2))
          exact Fin.ext (by dsimp only at hv; omega)
      rw [hj_eq]
    have hM_pigeonhole : ∀ {K : ℬ} {S : Finset V}, S ⊆ K.1 → 6 ≤ S.card →
        ∃ j : Fin 5, uM K j ∈ S ∧ vM K j ∈ S := by
      intro K S hSK hS6
      have hlt : Fintype.card (Fin 5) < Fintype.card S := by
        simp only [Fintype.card_fin, Fintype.card_coe]
        omega
      let half : S → Fin 5 := fun z ↦ ⟨((eqOf K).symm ⟨z.1, hSK z.2⟩).1 / 2, by
        have := ((eqOf K).symm ⟨z.1, hSK z.2⟩).2; omega⟩
      obtain ⟨z₁, z₂, hz_ne, hhalf⟩ := Fintype.exists_ne_map_eq_of_card_lt half hlt
      let idx₁ := (eqOf K).symm ⟨z₁.1, hSK z₁.2⟩
      let idx₂ := (eqOf K).symm ⟨z₂.1, hSK z₂.2⟩
      have hidx_ne : idx₁.1 ≠ idx₂.1 := fun h ↦ hz_ne (Subtype.ext
        (congrArg (Subtype.val : K.1 → V) ((eqOf K).symm.injective (Fin.ext h))))
      have hdiv : idx₁.1 / 2 = idx₂.1 / 2 := congrArg Fin.val hhalf
      let j : Fin 5 := ⟨idx₁.1 / 2, by have := idx₁.2; omega⟩
      have hj1 : j.1 = idx₁.1 / 2 := rfl
      have hj2 : j.1 = idx₂.1 / 2 := hdiv
      have hz₁_eq : (eqOf K idx₁).1 = z₁.1 := by simp [idx₁]
      have hz₂_eq : (eqOf K idx₂).1 = z₂.1 := by simp [idx₂]
      refine ⟨j, ?_, ?_⟩ <;>
        rcases (by omega : (idx₁.1 = 2 * j.1 ∧ idx₂.1 = 2 * j.1 + 1) ∨
          (idx₁.1 = 2 * j.1 + 1 ∧ idx₂.1 = 2 * j.1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [show uM K j = (eqOf K idx₁).1 from congrArg (fun i ↦ (eqOf K i).1) (Fin.ext h1.symm),
          hz₁_eq]; exact z₁.2
      · rw [show uM K j = (eqOf K idx₂).1 from congrArg (fun i ↦ (eqOf K i).1) (Fin.ext h2.symm),
          hz₂_eq]; exact z₂.2
      · rw [show vM K j = (eqOf K idx₂).1 from congrArg (fun i ↦ (eqOf K i).1) (Fin.ext h2.symm),
          hz₂_eq]; exact z₂.2
      · rw [show vM K j = (eqOf K idx₁).1 from congrArg (fun i ↦ (eqOf K i).1) (Fin.ext h1.symm),
          hz₁_eq]; exact z₁.2
    let Yset : Set (Sym2 V) := {e ∈ R₁.edgeSet | ∃ e' ∈ Mset, ∃ x : V, x ∈ e ∧ x ∈ e'}
    let φ₃ : F.EdgeLabeling (Fin 2) := fun e ↦
      if e.1 ∈ Mset then 0 else if e.1 ∈ Yset then 1 else φ₁ e
    have hnoG₃ : ¬ starGraph (0 : Fin 3) ⊑ φ₃.labelGraph 0 := by
      rintro ⟨f⟩
      let x := f 0
      let y := f 1
      let z := f 2
      have hyz : y ≠ z := f.injective.ne (by decide : (1 : Fin 3) ≠ 2)
      have hxy := (EdgeLabeling.labelGraph_adj x y).mp (f.toHom.map_adj (by decide))
      have hxz := (EdgeLabeling.labelGraph_adj x z).mp (f.toHom.map_adj (by decide))
      obtain ⟨hFxy, hcol_xy⟩ := hxy
      obtain ⟨hFxz, hcol_xz⟩ := hxz
      dsimp only [φ₃] at hcol_xy hcol_xz
      by_cases hmxy : s(x, y) ∈ Mset <;> by_cases hmxz : s(x, z) ∈ Mset
      · have heq := hM_match hmxy hmxz ⟨x, Sym2.mem_mk_left x y, Sym2.mem_mk_left x z⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
        · exact hyz h
        · exact hFxy.ne h2.symm
      · simp only [hmxy, ↓reduceIte] at hcol_xy
        simp only [hmxz, ↓reduceIte] at hcol_xz
        split_ifs at hcol_xz with hyxz
        · exact one_ne_zero hcol_xz
        · have hR_xz : s(x, z) ∈ R₁.edgeSet :=
              (EdgeLabeling.labelGraph_adj x z).mpr ⟨hFxz, hcol_xz⟩
          exact hyxz ⟨hR_xz, s(x, y), hmxy, x, Sym2.mem_mk_left x z, Sym2.mem_mk_left x y⟩
      · simp only [hmxy, ↓reduceIte] at hcol_xy
        simp only [hmxz, ↓reduceIte] at hcol_xz
        split_ifs at hcol_xy with hyxy
        · exact one_ne_zero hcol_xy
        · have hR_xy : s(x, y) ∈ R₁.edgeSet :=
              (EdgeLabeling.labelGraph_adj x y).mpr ⟨hFxy, hcol_xy⟩
          exact hyxy ⟨hR_xy, s(x, z), hmxz, x, Sym2.mem_mk_left x y, Sym2.mem_mk_left x z⟩
      · simp only [hmxy, hmxz, ↓reduceIte] at hcol_xy hcol_xz
        split_ifs at hcol_xy with hyxy
        · exact one_ne_zero hcol_xy
        · split_ifs at hcol_xz with hyxz
          · exact one_ne_zero hcol_xz
          · exact hyz (hR₁_deg x y z
              ((EdgeLabeling.labelGraph_adj x y).mpr ⟨hFxy, hcol_xy⟩)
              ((EdgeLabeling.labelGraph_adj x z).mpr ⟨hFxz, hcol_xz⟩))
    have hnoK₃ : ¬ (⊤ : SimpleGraph (Fin 10)) ⊑ φ₃.labelGraph 1 := by
      rintro ⟨f⟩
      let K' : Finset V := Finset.univ.image f
      have hK'_card : K'.card = 10 := by
        have hfinj : Function.Injective (f : Fin 10 → V) := f.injective
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      have hK'_F : F.IsClique K' := by
        intro p hp q hq hpq
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
        exact (φ₃.labelGraph_le (k := 1)) (f.toHom.map_adj (fun h ↦ hpq (by rw [h])))
      have hK'_notM : ∀ p ∈ K', ∀ q ∈ K', p ≠ q → s(p, q) ∉ Mset := by
        intro p hp q hq hpq hm
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨_, hc⟩ := (EdgeLabeling.labelGraph_adj (f i) (f j)).mp
          (f.toHom.map_adj (fun h ↦ hpq (by rw [h])))
        dsimp only [φ₃] at hc
        simp only [hm, ↓reduceIte] at hc
        exact zero_ne_one hc
      have hK'_col : ∀ p ∈ K', ∀ q ∈ K', p ≠ q → B₁.Adj p q ∨ s(p, q) ∈ Yset := by
        intro p hp q hq hpq
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hF, hc⟩ := (EdgeLabeling.labelGraph_adj (f i) (f j)).mp
          (f.toHom.map_adj (fun h ↦ hpq (by rw [h])))
        have hm := hK'_notM _ hp _ hq hpq
        dsimp only [φ₃] at hc
        simp only [hm, ↓reduceIte] at hc
        split_ifs at hc with hy
        · exact Or.inr hy
        · exact Or.inl ((EdgeLabeling.labelGraph_adj (f i) (f j)).mpr ⟨hF, hc⟩)
      by_cases hY_ex : ∃ p ∈ K', ∃ q ∈ K', p ≠ q ∧ s(p, q) ∈ Yset
      · obtain ⟨p, hpK', q, hqK', hpq, ⟨hRpq, e', ⟨K, j, rfl⟩, x, hx_pq, hx_e'⟩⟩ := hY_ex
        obtain ⟨a₁, b₁, ha₁K', hb₁K', ha₁b₁, hRa₁b₁, ha₁K⟩ :
            ∃ a₁ b₁, a₁ ∈ K' ∧ b₁ ∈ K' ∧ a₁ ≠ b₁ ∧ R₁.Adj a₁ b₁ ∧ a₁ ∈ K.1 := by
          rcases Sym2.mem_iff.mp hx_pq with rfl | rfl
          · refine ⟨x, q, hpK', hqK', hpq, hRpq, ?_⟩
            rcases Sym2.mem_iff.mp hx_e' with rfl | rfl
            exacts [hM_sub.1, hM_sub.2.1]
          · refine ⟨x, p, hqK', hpK', hpq.symm, hRpq.symm, ?_⟩
            rcases Sym2.mem_iff.mp hx_e' with rfl | rfl
            exacts [hM_sub.1, hM_sub.2.1]
        have hinter_le : (K' ∩ K.1).card ≤ 5 := by
          by_contra! h6
          obtain ⟨j₀, hj_u, hj_v⟩ := hM_pigeonhole (Finset.inter_subset_right) h6
          exact hK'_notM _ (Finset.mem_inter.mp hj_u).1 _ (Finset.mem_inter.mp hj_v).1
            (hM_sub (K := K) (j := j₀)).2.2 ⟨K, j₀, rfl⟩
        let S : Finset V := (K' \ {a₁, b₁}) \ K.1
        have hS_sub : K' \ S ⊆ insert b₁ (K' ∩ K.1) := by
          intro z hz
          rw [Finset.mem_sdiff] at hz
          rw [Finset.mem_insert, Finset.mem_inter]
          by_cases hzb : z = b₁
          · exact Or.inl hzb
          · right
            refine ⟨hz.1, ?_⟩
            by_contra hzK
            apply hz.2
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz.1, ?_⟩, hzK⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact hzK ha₁K
            · exact hzb rfl
        have hS_card : 4 ≤ S.card := by
          have h1 : (K' \ S).card + S.card = K'.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.sdiff_subset.trans Finset.sdiff_subset)
          have h2 : (K' \ S).card ≤ (insert b₁ (K' ∩ K.1)).card := Finset.card_le_card hS_sub
          have h3 : (insert b₁ (K' ∩ K.1)).card ≤ (K' ∩ K.1).card + 1 := Finset.card_insert_le _ _
          omega
        obtain ⟨T₃, hT₃_sub, hT₃_card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
        let eq₃ : Fin 3 ≃ T₃ := (Finset.equivFinOfCardEq hT₃_card).symm
        let s₀ := (eq₃ 0).1
        let s₁ := (eq₃ 1).1
        let s₂ := (eq₃ 2).1
        have hs₀_S : s₀ ∈ S := hT₃_sub (eq₃ 0).2
        have hs₁_S : s₁ ∈ S := hT₃_sub (eq₃ 1).2
        have hs₂_S : s₂ ∈ S := hT₃_sub (eq₃ 2).2
        have hs₀₁ : s₀ ≠ s₁ := fun h ↦ by
          have := eq₃.injective (Subtype.ext h); cases this
        have hs₀₂ : s₀ ≠ s₂ := fun h ↦ by
          have := eq₃.injective (Subtype.ext h); cases this
        have hs₁₂ : s₁ ≠ s₂ := fun h ↦ by
          have := eq₃.injective (Subtype.ext h); cases this
        have hS_mem : ∀ z ∈ S, z ∈ K' ∧ z ≠ a₁ ∧ z ≠ b₁ ∧ z ∉ K.1 := fun z hz ↦ by
          simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          exact ⟨hz.1.1, hz.1.2.1, hz.1.2.2, hz.2⟩
        have hB₁_a₁ : ∀ z ∈ S, B₁.Adj a₁ z := fun z hz ↦ by
          obtain ⟨hzK', -, hzb₁, _⟩ := hS_mem z hz
          have hFz := hK'_F ha₁K' hzK' (hS_mem z hz).2.1.symm
          refine labelGraph_adj_iff_get.mpr ⟨hFz, fin2_ne_zero fun h0 ↦ ?_⟩
          exact hzb₁ (hR₁_deg a₁ b₁ z hRa₁b₁ (labelGraph_adj_iff_get.mpr ⟨hFz, h0⟩)).symm
        have hB₁_pair : ∃ x y : V, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ B₁.Adj x y := by
          by_cases h01 : B₁.Adj s₀ s₁
          · exact ⟨s₀, s₁, hs₀_S, hs₁_S, hs₀₁, h01⟩
          · by_cases h02 : B₁.Adj s₀ s₂
            · exact ⟨s₀, s₂, hs₀_S, hs₂_S, hs₀₂, h02⟩
            · have hF01 := hK'_F (hS_mem s₀ hs₀_S).1 (hS_mem s₁ hs₁_S).1 hs₀₁
              have hF02 := hK'_F (hS_mem s₀ hs₀_S).1 (hS_mem s₂ hs₂_S).1 hs₀₂
              have hR01 : R₁.Adj s₀ s₁ :=
                labelGraph_adj_iff_get.mpr ⟨hF01, by
                  by_contra hne0
                  exact h01 (labelGraph_adj_iff_get.mpr ⟨hF01, fin2_ne_zero hne0⟩)⟩
              have hR02 : R₁.Adj s₀ s₂ :=
                labelGraph_adj_iff_get.mpr ⟨hF02, by
                  by_contra hne0
                  exact h02 (labelGraph_adj_iff_get.mpr ⟨hF02, fin2_ne_zero hne0⟩)⟩
              exact (hs₁₂ (hR₁_deg s₀ s₁ s₂ hR01 hR02)).elim
        obtain ⟨x, y, hxS, hyS, hxy, hBxy⟩ := hB₁_pair
        exact hattach_absurd (hℬ_cl K.1 K.2) ha₁K (hS_mem x hxS).2.2.2 (hS_mem y hyS).2.2.2
          hxy (hB₁_a₁ x hxS) (hB₁_a₁ y hyS) hBxy
      · push Not at hY_ex
        have hK'_B₁ : B₁.IsNClique 10 K' := by
          refine ⟨fun p hp q hq hpq ↦ ?_, hK'_card⟩
          exact (hK'_col p hp q hq hpq).elim id fun hy ↦ (hY_ex p hp q hq hpq hy).elim
        obtain ⟨K, hK, hinter⟩ := hℬ_max_inter K' hK'_B₁
        have h9 := h_inter_ge9 K hK K' hK'_B₁ hinter
        obtain ⟨j, hju, hjv⟩ := hM_pigeonhole (K := ⟨K, hK⟩) (S := K' ∩ K)
          Finset.inter_subset_right (by rw [Finset.inter_comm]; omega)
        exact hK'_notM _ (Finset.mem_inter.mp hju).1 _ (Finset.mem_inter.mp hjv).1
          (hM_sub (K := ⟨K, hK⟩) (j := j)).2.2 ⟨⟨K, hK⟩, j, rfl⟩
    exact (isEdgeRamsey₂_iff.mp hRam φ₃).elim hnoG₃ hnoK₃
  · intro hRam
    exact hRam.mono_target IsContained.rfl (top_isContained_cliqueAttachedCliques 10 1 3)

/-- **Counterexample to Theorem 1.7(b)** (`paper.tex:253`): `T = G = K_{1, 2}`,
`t = 10`, and `H = K_{10} · 1 K_3` satisfy all standing hypotheses and admit a 3-cycle meeting
both `K` and `V(H) \ K` (at a single vertex of `K`), yet `(T, K_{10}) ~ (G, H)`. -/
theorem thm_noExternalCycle_counterexample :
    let T : SimpleGraph (Fin 3) := starGraph 0
    let H := cliqueAttachedCliques 10 1 3
    let K : Finset (Fin 10 ⊕ (Fin 1 × Fin 2)) := Finset.univ.image Sum.inl
    let v : Fin 10 ⊕ (Fin 1 × Fin 2) := .inl 0
    ∃ (c : H.Walk v v),
      T.IsTree ∧ 3 ≤ Nat.card (Fin 3) ∧ T.Connected ∧ H.Connected ∧
      IsEmpty (H ≃g (⊤ : SimpleGraph (Fin 10))) ∧
      H.IsNClique 10 K ∧ c.IsCycle ∧
      v ∈ c.support ∧ v ∈ K ∧
      (.inr (0, 0) : Fin 10 ⊕ (Fin 1 × Fin 2)) ∈ c.support ∧
      (.inr (0, 0) : Fin 10 ⊕ (Fin 1 × Fin 2)) ∉ K ∧
      AreRamseyEquiv T (⊤ : SimpleGraph (Fin 10)) T H := by
  dsimp only
  let H := cliqueAttachedCliques 10 1 3
  let K : Finset (Fin 10 ⊕ (Fin 1 × Fin 2)) := Finset.univ.image Sum.inl
  let v : Fin 10 ⊕ (Fin 1 × Fin 2) := .inl 0
  let w₁ : Fin 10 ⊕ (Fin 1 × Fin 2) := .inr (0, 0)
  let w₂ : Fin 10 ⊕ (Fin 1 × Fin 2) := .inr (0, 1)
  have h01 : H.Adj v w₁ := cliqueAttachedCliques_adj_inl_inr.mpr rfl
  have h12 : H.Adj w₁ w₂ := cliqueAttachedCliques_adj_inr_inr.mpr ⟨rfl, by decide⟩
  have h20 : H.Adj w₂ v := cliqueAttachedCliques_adj_inr_inl.mpr rfl
  let c : H.Walk v v := .cons h01 (.cons h12 (.cons h20 .nil))
  refine ⟨c, isTree_starGraph 0, by simp, (isTree_starGraph 0).connected,
    connected_cliqueAttachedCliques (by decide) (by decide),
    cliqueAttachedCliques_isEmpty_iso_top (by decide) (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_, star_kt_eq_attached_k3⟩
  · refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact cliqueAttachedCliques_adj_inl_inl.mpr (fun h ↦ hxy (congrArg Sum.inl h))
    · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  · simp [c, Walk.cons_isCycle_iff, v, w₁, w₂]
  · exact Walk.start_mem_support c
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · simp [c, w₁]
  · simp

/-- **Literal falsity of `thm:noexternalcycle`** (`paper.tex:253`): without requiring the external
cycle to contain at least two distinct vertices of `K`, the statement fails even with all standing
assumptions (`T.IsTree`, `3 ≤ Nat.card W`, `3 ≤ t`, `G.Connected`, `H.Connected`, and
`(G, H) ≠ (T, K_t)`). -/
theorem thm_noExternalCycle_literal_false :
    ¬ (∀ {t : ℕ} {W V_G V_H : Type} [Finite W] [Finite V_G] [Finite V_H]
        {T : SimpleGraph W} {G : SimpleGraph V_G} {H : SimpleGraph V_H},
        3 ≤ t → T.IsTree → 3 ≤ Nat.card W → G.Connected → H.Connected →
        (IsEmpty (G ≃g T) ∨ IsEmpty (H ≃g (⊤ : SimpleGraph (Fin t)))) →
        (∃ K : Finset V_H, H.IsNClique t K ∧
          ∃ (v : V_H) (c : H.Walk v v), c.IsCycle ∧
            (∃ x ∈ c.support, x ∈ K) ∧ (∃ y ∈ c.support, y ∉ K)) →
        ¬ AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) G H) := by
  intro hAll
  obtain ⟨c, hTree, hcard, hTconn, hHconn, hHne, hK, hc, hv_sup, hvK, hw_sup, hwK, hEq⟩ :=
    thm_noExternalCycle_counterexample
  exact hAll (by decide : 3 ≤ 10) hTree hcard hTconn hHconn (Or.inr hHne)
    ⟨_, hK, _, c, hc, ⟨_, hv_sup, hvK⟩, ⟨_, hw_sup, hwK⟩⟩ hEq

/-- **Non-vacuity witness for `thm_noExternalCycle`**: `T = G = P_4`, `t = 3`, and `H = K_4 - e`
satisfy every hypothesis of `thm_noExternalCycle` as well as all standing connectivity and
non-isomorphism assumptions. -/
theorem thm_noExternalCycle_nonvacuous :
    let T : SimpleGraph (Fin 4) := pathGraph 4
    let H : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}
    let K : Finset (Fin 4) := {0, 1, 2}
    ∃ (c : H.Walk 0 0),
      T.IsTree ∧ 3 ≤ Nat.card (Fin 4) ∧ T.Connected ∧ H.Connected ∧
      IsEmpty (H ≃g (⊤ : SimpleGraph (Fin 3))) ∧
      H.IsNClique 3 K ∧ c.IsCycle ∧
      (0 : Fin 4) ∈ c.support ∧ (1 : Fin 4) ∈ c.support ∧
      (0 : Fin 4) ∈ K ∧ (1 : Fin 4) ∈ K ∧ (0 : Fin 4) ≠ 1 ∧
      (3 : Fin 4) ∈ c.support ∧ (3 : Fin 4) ∉ K ∧
      ¬ AreRamseyEquiv T (⊤ : SimpleGraph (Fin 3)) T H := by
  dsimp only
  let T : SimpleGraph (Fin 4) := pathGraph 4
  let H : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}
  let K : Finset (Fin 4) := {0, 1, 2}
  have h03 : H.Adj 0 3 := by simp [H, deleteEdges_adj]
  have h31 : H.Adj 3 1 := by simp [H, deleteEdges_adj]
  have h10 : H.Adj 1 0 := by simp [H, deleteEdges_adj]
  let c : H.Walk 0 0 := .cons h03 (.cons h31 (.cons h10 .nil))
  have hTree : T.IsTree := isTree_pathGraph.mpr (by decide)
  have hcard : 3 ≤ Nat.card (Fin 4) := by simp
  have hK : H.IsNClique 3 K := by
    refine ⟨?_, by decide⟩
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;> simp_all [K, H, deleteEdges_adj]
  have hc : c.IsCycle := by simp [c, Walk.cons_isCycle_iff]
  have h0_sup : (0 : Fin 4) ∈ c.support := Walk.start_mem_support c
  have h1_sup : (1 : Fin 4) ∈ c.support := by simp [c]
  have h3_sup : (3 : Fin 4) ∈ c.support := by simp [c]
  have h0K : (0 : Fin 4) ∈ K := by decide
  have h1K : (1 : Fin 4) ∈ K := by decide
  have h3K : (3 : Fin 4) ∉ K := by decide
  have hHconn : H.Connected := by
    refine Connected.mk fun a b ↦ ?_
    have hreach0 : ∀ x : Fin 4, H.Reachable 0 x := by
      intro x
      fin_cases x
      · exact Reachable.refl 0
      · exact Adj.reachable h10.symm
      · exact Adj.reachable (by simp [H, deleteEdges_adj])
      · exact Adj.reachable h03
    exact (hreach0 a).symm.trans (hreach0 b)
  have hHne : IsEmpty (H ≃g (⊤ : SimpleGraph (Fin 3))) := ⟨fun e ↦ by
    have hcard_eq := Fintype.card_congr e.toEquiv
    simp at hcard_eq⟩
  refine ⟨c, hTree, hcard, hTree.connected, hHconn, hHne, hK, hc,
    h0_sup, h1_sup, h0K, h1K, by decide, h3_sup, h3K, ?_⟩
  exact thm_noExternalCycle (by decide) hTree hcard K hK 0 c hc 0 1
    h0_sup h1_sup h0K h1K (by decide) ⟨3, h3_sup, h3K⟩

end CounterexampleAndNonvacuity

end Papers.arxiv_2206_03898
