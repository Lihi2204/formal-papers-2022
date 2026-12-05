module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayo Charles Adefokun, Opeoluwa Lawrence
   Ogundipe, Kingsley Nosa Onaiwu, and Deborah Olayide Ajayi, "Hamiltonian Complete Number of
   Some Variants of Caterpillar Graphs", arXiv:2209.04204, https://arxiv.org/abs/2209.04204.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import Papers.arxiv_2209_04204.LinearForest

/-!
# Leaf Lower Bound, Star Graphs, Pendant Sets, and Induced Claws

Establishes the leaf lower bound (Theorem 2.1, `\label{thm1}`), the exact Hamiltonian completion
numbers of star graphs $S_n$ (Theorem 2.2, `\label{thm2}`), the pendant-edge cardinality identity
for caterpillars (Definition 3.1), and the induced claw $CL_{v_i}$ isomorphism to $S_k$
(Definition 3.2 and Remark 3.2).

## Main declarations

- `Papers.arxiv_2209_04204.ceil_div_two_le_hamiltonianCompleteNumber`: **Theorem 2.1**
  (`\label{thm1}`), $\lceil |L(G)| / 2 \rceil \le \lambda_H(G)$.
- `Papers.arxiv_2209_04204.maxLinearForestEdges_starGraph`: maximum linear-forest edge count in
  a star graph $S_n$.
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_starGraph`: **Theorem 2.2**
  (`\label{thm2}`), $\lambda_H(S_n) = n - 1$ for $n \ge 2$.
- `Papers.arxiv_2209_04204.hamiltonianPathCompleteNumber_starGraph`: $\delta_H(S_n) = n - 2$ for
  $n \ge 2$.
- `Papers.arxiv_2209_04204.ncard_pendantEdges_caterpillarGraph`: **Definition 3.1**,
  $|P(\mathrm{Cat}(p))| = \sum_i p(i)$.
- `Papers.arxiv_2209_04204.caterpillarClaw`,
  `Papers.arxiv_2209_04204.caterpillarClawIsoStarGraph`,
  `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_caterpillarClaw`,
  `Papers.arxiv_2209_04204.hamiltonianPathCompleteNumber_caterpillarClaw`:
  **Definition 3.2 & Remark 3.2** for induced claws $CL_{v_i} \cong S_{p(i)}$.

## Source correspondence

Corresponds to Section 2 (Theorems 2.1–2.2) and Section 3 (Definitions 3.1–3.2
and Remark 3.2) of `main.tex` (`arXiv:2209.04204v2`).
-/

public section

namespace Papers.arxiv_2209_04204

open SimpleGraph

variable {V : Type*}

/-! ### 1. Leaf Lower Bound (Theorem 2.1) and Star Graphs (Theorem 2.2) -/

section PreliminariesTheorems

/-- If a finite simple graph `G` on at least `3` vertices has `G.leafSet.ncard` leaves, then
`⌈G.leafSet.ncard / 2⌉ ≤ hamiltonianCompleteNumber G` (expressed in `ℕ` as
`(G.leafSet.ncard + 1) / 2 ≤ hamiltonianCompleteNumber G`). -/
theorem ceil_div_two_le_hamiltonianCompleteNumber [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 3 ≤ Fintype.card V) :
    (G.leafSet.ncard + 1) / 2 ≤ hamiltonianCompleteNumber G := by
  classical
  obtain ⟨E, hEc, hE⟩ := exists_card_eq_hamiltonianCompleteNumber G hcard
  rw [isHamiltonianCompletion_iff] at hE
  obtain ⟨_, _, hH⟩ := hE
  let H : SimpleGraph V := G ⊔ fromEdgeSet (E : Set (Sym2 V))
  have hdegH : ∀ v : V, 2 ≤ H.degree v := by
    intro v
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle v
    have hsub : ({c.snd, c.penultimate} : Finset V) ⊆ H.neighborFinset v := by
      intro w hw
      rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact c.adj_snd hc.not_nil
      · exact (c.adj_penultimate hc.not_nil).symm
    calc 2 = ({c.snd, c.penultimate} : Finset V).card :=
          (Finset.card_pair hc.isCycle.snd_ne_penultimate).symm
      _ ≤ (H.neighborFinset v).card := Finset.card_le_card hsub
      _ = H.degree v := card_neighborFinset_eq_degree H v
  have hinc : ∀ v ∈ G.leafFinset, 1 ≤ (E.filter (fun e ↦ v ∈ e)).card := by
    intro v hv
    have hv_leaf : G.IsLeaf v := mem_leafFinset.mp hv
    have hdegG : G.degree v = 1 := isLeaf_iff_degree_eq_one.mp hv_leaf
    have hdegH2 : 2 ≤ H.degree v := hdegH v
    have hlt : (G.neighborFinset v).card < (H.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]; omega
    obtain ⟨w, hwH, hwG⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [mem_neighborFinset] at hwH hwG
    have heE : s(v, w) ∈ E := by
      rcases hwH with hG' | ⟨hE', _⟩
      · exact (hwG hG').elim
      · exact Finset.mem_coe.mp hE'
    exact Finset.card_pos.mpr ⟨s(v, w), Finset.mem_filter.mpr ⟨heE, Sym2.mem_mk_left v w⟩⟩
  have hsum_le : G.leafFinset.card ≤ 2 * E.card := by
    calc G.leafFinset.card
        = ∑ _v ∈ G.leafFinset, 1 := by simp
      _ ≤ ∑ v ∈ G.leafFinset, (E.filter (fun e ↦ v ∈ e)).card := Finset.sum_le_sum hinc
      _ = ∑ v ∈ G.leafFinset, ∑ e ∈ E, if v ∈ e then 1 else 0 :=
          Finset.sum_congr rfl fun v _ ↦ Finset.card_filter _ _
      _ = ∑ e ∈ E, ∑ v ∈ G.leafFinset, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _e ∈ E, 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [← Finset.card_filter]
          induction e using Sym2.ind with | h a b =>
            have hsub : G.leafFinset.filter (fun v ↦ v ∈ s(a, b)) ⊆ {a, b} := by
              intro v hv
              have := (Finset.mem_filter.mp hv).2
              simp only [Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton] at this ⊢
              exact this
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
      _ = 2 * E.card := by simp [mul_comm]
  rw [card_leafFinset_eq_ncard_leafSet, hEc] at hsum_le
  omega

/-- Maximum edge count of a spanning linear forest of a star `starGraph (none : Option (Fin n))`
is `min n 2`. -/
theorem maxLinearForestEdges_starGraph (n : ℕ) :
    maxLinearForestEdges (starGraph (none : Option (Fin n))) = min n 2 := by
  classical
  let G := starGraph (none : Option (Fin n))
  change maxLinearForestEdges G = min n 2
  apply le_antisymm
  · obtain ⟨F, hFG, hF, hFcard⟩ := exists_linearForest_eq_maxLinearForestEdges G
    rw [← hFcard]
    have hsub_nb : F.edgeSet = (fun w : Option (Fin n) ↦ s(none, w)) '' F.neighborSet none := by
      ext e
      induction e using Sym2.ind with | h a b =>
        constructor
        · intro he
          have heG : G.Adj a b := hFG he
          rcases heG with ⟨_, rfl | rfl⟩
          · exact ⟨b, he, rfl⟩
          · exact ⟨a, he.symm, Sym2.eq_swap⟩
        · rintro ⟨w, hw, heq⟩
          rw [← heq]; exact hw
    have hinj : Set.InjOn (fun w : Option (Fin n) ↦ s((none : Option (Fin n)), w))
        (F.neighborSet none) := by
      intro x hx y _ hxy
      rcases Sym2.eq_iff.mp hxy with ⟨_, rfl⟩ | ⟨_, h2⟩
      · rfl
      · exact (F.ne_of_adj hx h2.symm).elim
    rw [hsub_nb, hinj.ncard_image]
    have hle2 : (F.neighborSet none).ncard ≤ 2 := ((isLinearForest_iff_of_finite F).mp hF).2 none
    have hlen : (F.neighborSet none).ncard ≤ n := by
      have hsubG : F.neighborSet none ⊆ G.neighborSet none := neighborSet_mono hFG none
      have hGnb : (G.neighborSet none).ncard = n := by
        have hset : G.neighborSet none = Set.range Option.some := by
          ext x; cases x <;> simp [G, starGraph_adj]
        rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ (Option.some_injective _),
          Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact (Set.ncard_le_ncard hsubG).trans_eq hGnb
    exact le_min hlen hle2
  · by_cases hn2 : 2 ≤ n
    · have hmin : min n 2 = 2 := min_eq_right hn2
      rw [hmin]
      let F : SimpleGraph (Option (Fin n)) :=
        fromEdgeSet {s(none, some ⟨0, by omega⟩), s(none, some ⟨1, by omega⟩)}
      have hFG : F ≤ G := by
        intro a b hab
        rw [fromEdgeSet_adj] at hab
        rcases hab.1 with h | h
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [G, starGraph_adj]
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [G, starGraph_adj]
      have hF : F.IsLinearForest := by
        refine (isLinearForest_iff_forall_degree_le_two_of_isAcyclic
          (isTree_starGraph (none : Option (Fin n))).isAcyclic hFG).mpr fun v ↦ ?_
        have hsub : F.neighborSet v ⊆ {none, some ⟨0, by omega⟩, some ⟨1, by omega⟩} := by
          intro w hw
          rw [mem_neighborSet, fromEdgeSet_adj] at hw
          rcases hw.1 with h | h
          · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        rcases v with _ | k
        · have hsub' : F.neighborSet none ⊆ {some ⟨0, by omega⟩, some ⟨1, by omega⟩} := by
            intro w hw
            have := hsub hw
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
            rcases this with rfl | h
            · exact (F.irrefl hw).elim
            · exact h
          exact (Set.ncard_le_ncard hsub').trans ((Set.ncard_insert_le _ _).trans (by simp))
        · have hsub' : F.neighborSet (some k) ⊆ {none} := by
            intro w hw
            have hwG : G.Adj (some k) w := hFG hw
            rcases hwG with ⟨_, h1 | rfl⟩
            · cases h1
            · rfl
          exact (Set.ncard_le_ncard hsub').trans (by simp)
      have hcardF : F.edgeSet.ncard = 2 := by
        have hset : F.edgeSet = {s(none, some ⟨0, by omega⟩), s(none, some ⟨1, by omega⟩)} := by
          rw [edgeSet_fromEdgeSet]
          ext e
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · exact And.left
          · intro h
            refine ⟨h, ?_⟩
            rcases h with rfl | rfl <;> simp [Sym2.mk_isDiag_iff]
        rw [hset, Set.ncard_pair]
        intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> simp at h1
      exact hcardF ▸ le_maxLinearForestEdges hFG hF
    · have hmin : min n 2 = n := min_eq_left (by omega)
      rw [hmin]
      have hG_lf : G.IsLinearForest := by
        rw [isLinearForest_iff_of_finite]
        refine ⟨(isTree_starGraph (none : Option (Fin n))).isAcyclic, fun v ↦ ?_⟩
        rcases v with _ | k
        · have hset : G.neighborSet none = Set.range Option.some := by
            ext x; cases x <;> simp [G, starGraph_adj]
          rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ (Option.some_injective _),
            Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
          omega
        · have hset : G.neighborSet (some k) = {none} := by
            ext x; cases x <;> simp [G, starGraph_adj]
          rw [hset, Set.ncard_singleton]; omega
      have hG_edges : G.edgeSet.ncard = n := by
        have htree : G.edgeFinset.card + 1 = Fintype.card (Option (Fin n)) :=
          (isTree_starGraph (none : Option (Fin n))).card_edgeFinset
        rw [← coe_edgeFinset, Set.ncard_coe_finset]
        simp only [Fintype.card_option, Fintype.card_fin] at htree
        omega
      exact hG_edges.symm.le.trans (le_maxLinearForestEdges le_rfl hG_lf)

/-- **Theorem 2.2 (`\label{thm2}`)**: for every star graph `starGraph (none : Option (Fin n))`
with `2 ≤ n` leaves (so `3 ≤ Fintype.card (Option (Fin n))`), its Hamiltonian complete number is
`n - 1`. -/
theorem hamiltonianCompleteNumber_starGraph {n : ℕ} (hn : 2 ≤ n) :
    hamiltonianCompleteNumber (starGraph (none : Option (Fin n))) = n - 1 := by
  have hcard : 3 ≤ Fintype.card (Option (Fin n)) := by simp; omega
  have hnotH : ¬ (starGraph (none : Option (Fin n))).IsHamiltonian :=
    not_isHamiltonian_of_isAcyclic (isTree_starGraph (none : Option (Fin n))).isAcyclic hcard
  rw [hamiltonianCompleteNumber_eq_card_sub_maxLinearForestEdges hcard hnotH,
    maxLinearForestEdges_starGraph]
  simp only [Fintype.card_option, Fintype.card_fin]
  omega

/-- Hamiltonian path complete number of a star graph $S_n$ with $n \ge 2$:
$\delta_H(S_n) = n - 2$. -/
theorem hamiltonianPathCompleteNumber_starGraph {n : ℕ} (hn : 2 ≤ n) :
    hamiltonianPathCompleteNumber (starGraph (none : Option (Fin n))) = n - 2 := by
  have hcard : 3 ≤ Fintype.card (Option (Fin n)) := by simp; omega
  have hnotH : ¬ (starGraph (none : Option (Fin n))).IsHamiltonian :=
    not_isHamiltonian_of_isAcyclic (isTree_starGraph (none : Option (Fin n))).isAcyclic hcard
  rw [hamiltonianPathCompleteNumber_eq_sub_one hcard hnotH, hamiltonianCompleteNumber_starGraph hn]
  omega

end PreliminariesTheorems

/-! ### 2. Pendant Sets and Induced Claws on Caterpillars (Definitions 3.1–3.2 & Remark 3.2) -/

section CaterpillarClaws

/-- Under the sharp endpoint-leaf guards, the pendant-edge set `pendantEdges (caterpillarGraph p)`
has cardinality `∑ i : Fin r, p i` (Definition 3.1). -/
theorem ncard_pendantEdges_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩) :
    (pendantEdges (caterpillarGraph p)).ncard = ∑ i : Fin r, p i := by
  have hcard : 3 ≤ Nat.card (Fin r ⊕ (Σ i : Fin r, Fin (p i))) := by
    rw [Nat.card_eq_fintype_card, card_caterpillarGraph_vertex]
    by_cases h1 : r = 1
    · subst h1
      have h0 : 2 ≤ p 0 := hr1 rfl
      have hsum : (∑ i : Fin 1, p i) = p 0 := Fin.sum_univ_one p
      omega
    · have h2 : 2 ≤ r := by omega
      have hend := hr2 h2
      have hne : (⟨0, hr⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hle : p ⟨0, hr⟩ + p ⟨r - 1, by omega⟩ ≤ ∑ i : Fin r, p i := by
        rw [← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
  rw [ncard_pendantEdges_eq_ncard_leafSet (connected_caterpillarGraph p hr) hcard,
    ncard_leafSet_caterpillarGraph p hr hr1 hr2]

/-- The vertex set of the claw $CL_{v_i}$ induced by spine vertex `i : Fin r` and all pendant
leaves adjacent to `i` in `caterpillarGraph p` (Definition 3.2). -/
def caterpillarClawVerts {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    Set (Fin r ⊕ (Σ j : Fin r, Fin (p j))) :=
  {v | match v with | .inl j => j = i | .inr x => x.1 = i}

lemma caterpillarClawVerts_def {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    caterpillarClawVerts p i = {v | match v with | .inl j => j = i | .inr x => x.1 = i} := by
  unfold caterpillarClawVerts; rfl

@[simp, grind =] lemma mem_caterpillarClawVerts_iff {r : ℕ} {p : Fin r → ℕ} {i : Fin r}
    {v : Fin r ⊕ (Σ j : Fin r, Fin (p j))} :
    v ∈ caterpillarClawVerts p i ↔
      match v with | .inl j => j = i | .inr x => x.1 = i := by
  rw [caterpillarClawVerts_def]; rfl

instance instDecidablePredMemCaterpillarClawVerts {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    DecidablePred (· ∈ caterpillarClawVerts p i)
  | .inl j => decidable_of_iff (j = i) (mem_caterpillarClawVerts_iff (v := .inl j)).symm
  | .inr x => decidable_of_iff (x.1 = i) (mem_caterpillarClawVerts_iff (v := .inr x)).symm

/-- The claw $CL_{v_i}$ in `caterpillarGraph p` induced by spine vertex `i` and its `p i`
adjacent leaves (Definition 3.2). -/
def caterpillarClaw {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    SimpleGraph (caterpillarClawVerts p i) :=
  (caterpillarGraph p).induce (caterpillarClawVerts p i)

lemma caterpillarClaw_def {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    caterpillarClaw p i = (caterpillarGraph p).induce (caterpillarClawVerts p i) := by
  unfold caterpillarClaw; rfl

/-- Remark 3.2: the induced claw `caterpillarClaw p i` on `v_i` and its `p i` adjacent leaves is
isomorphic to the star graph `starGraph (none : Option (Fin (p i)))`. -/
def caterpillarClawIsoStarGraph {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    caterpillarClaw p i ≃g starGraph (none : Option (Fin (p i))) where
  toFun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr ⟨_, k⟩, h⟩ => some (Fin.cast (congrArg p h) k)
  invFun
    | none => ⟨.inl i, rfl⟩
    | some k => ⟨.inr ⟨i, k⟩, rfl⟩
  left_inv
    | ⟨.inl j, h⟩ => by dsimp [caterpillarClawVerts] at h; subst h; rfl
    | ⟨.inr ⟨j, k⟩, h⟩ => by dsimp [caterpillarClawVerts] at h; subst h; rfl
  right_inv
    | none => rfl
    | some _ => rfl
  map_rel_iff' {u v} := by
    rcases u with ⟨j₁ | ⟨j₁, k₁⟩, hu⟩ <;> rcases v with ⟨j₂ | ⟨j₂, k₂⟩, hv⟩
    · dsimp [caterpillarClawVerts] at hu hv
      subst hu hv
      simp [caterpillarClaw_def]
    · dsimp [caterpillarClawVerts] at hu hv
      subst hu hv
      simp [caterpillarClaw_def]
    · dsimp [caterpillarClawVerts] at hu hv
      subst hu hv
      simp [caterpillarClaw_def]
    · simp [caterpillarClaw_def]

/-- Hamiltonian complete number of an induced claw $CL_{v_i}$ with `2 ≤ p i` leaves:
$\lambda_H(CL_{v_i}) = p(i) - 1$. -/
theorem hamiltonianCompleteNumber_caterpillarClaw {r : ℕ} (p : Fin r → ℕ) (i : Fin r)
    (hk : 2 ≤ p i) :
    hamiltonianCompleteNumber (caterpillarClaw p i) = p i - 1 := by
  have hiso := caterpillarClawIsoStarGraph p i
  rw [hamiltonianCompleteNumber_eq_of_iso hiso]
  exact hamiltonianCompleteNumber_starGraph hk

/-- Hamiltonian path complete number of an induced claw $CL_{v_i}$ with `2 ≤ p i` leaves:
$\delta_H(CL_{v_i}) = p(i) - 2$. -/
theorem hamiltonianPathCompleteNumber_caterpillarClaw {r : ℕ} (p : Fin r → ℕ) (i : Fin r)
    (hk : 2 ≤ p i) :
    hamiltonianPathCompleteNumber (caterpillarClaw p i) = p i - 2 := by
  have hiso := caterpillarClawIsoStarGraph p i
  rw [hamiltonianPathCompleteNumber_eq_of_iso hiso]
  exact hamiltonianPathCompleteNumber_starGraph hk

end CaterpillarClaws

end Papers.arxiv_2209_04204
