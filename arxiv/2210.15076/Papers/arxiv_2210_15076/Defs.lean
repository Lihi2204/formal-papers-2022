module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Péter Frankl, "Turán graphs with
   bounded matching number", arXiv:2210.15076, https://arxiv.org/abs/2210.15076, DOI:
   https://doi.org/10.1016/j.jctb.2023.12.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ColorCriticalTuran
public import PaperLib.Combinatorics.SimpleGraph.TutteBerge

/-!
# Split-Turán Extremal Constructions and Edge-Count Identities

This module develops the Section 1 clique-number, matching-number, and Turán bridges together with
the Alon–Frankl split-Turán graph $G(n, k, s)$ (`alonFranklGraph`), its edge count $g(n, k, s)$
(`alonFranklEdgeCount`), its Turán-sum decompositions, and the explicit graph isomorphism
$G(s + \lfloor s / (k - 1) \rfloor, k, s) \cong T(s + \lfloor s / (k - 1) \rfloor, k)$
(`alonFranklGraphIsoTuran`) for Noga Alon and Péter Frankl, *Turán graphs with bounded matching
number* (`arXiv:2210.15076`).

## Main declarations

- **Clique number, matching number, edge-cardinality, and Turán monotonicity bridges**:
  - `ncard_edgeSet_eq_card_edgeFinset`, `cliqueNum_le_iff_cliqueFree_succ`,
    `ncard_edgeSet_eq_zero_of_cliqueNum_le_one`,
    `card_edgeFinset_le_turanGraph_of_cliqueNum_le`,
    `ncard_edgeSet_le_turanGraph_of_cliqueNum_le`,
    `maxMatchingSize_le_of_card_le`, `le_maxMatchingSize_of_pairs`,
    `card_edgeFinset_turanGraph_odd_lt`.
- **The Alon–Frankl split-Turán graph $G(n, k, s)$ and edge count $g(n, k, s)$**:
  - `alonFranklGraph`, `alonFranklGraph_def`, `alonFranklGraph_adj`,
    `instDecidableRelAlonFranklGraphAdj`, `alonFranklEdgeCount`, `alonFranklEdgeCount_def`,
    `alonFranklGraph_of_lt_two`, `alonFranklEdgeCount_of_lt_two`.
  - `alonFranklPart`, `alonFranklPart_def`, `mem_alonFranklPart`,
    `pairwise_disjoint_alonFranklPart`, `biUnion_alonFranklPart`,
    `alonFranklGraph_adj_iff_alonFranklPart`, `card_alonFranklPart_last`,
    `sum_card_alonFranklPart_castSucc`, `card_alonFranklPart_le_add_one`.
  - `isCompleteMultipartite_alonFranklGraph`, `colorable_alonFranklGraph`,
    `cliqueNum_alonFranklGraph_le`, `cliqueFree_alonFranklGraph`,
    `free_alonFranklGraph_of_chromaticNumber`, `maxMatchingSize_alonFranklGraph_le`,
    `maxMatchingSize_alonFranklGraph_eq`.
  - `alonFranklEdgeCount_eq_turan_add`, `alonFranklGraphIsoTuran`,
    `alonFranklGraphIsoTuran_apply`, `alonFranklGraphIsoTuran_symm_apply`,
    `alonFranklEdgeCount_eq_turan_add_sub`, `alonFranklEdgeCount_lt_of_lt`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\label{t11}`, lines 73–98): definitions of clique number, matching number,
  $T(n, k)$, $t(n, k)$, $G(n, k, s)$, and $g(n, k, s)$.
- Section 2 (lines 255–272): Cases 2–3 edge identity
  $g(n, k, s) = t(s + \lfloor s / (k - 1) \rfloor, k) + s(n - s - \lfloor s / (k - 1) \rfloor)$.
- Section 3 (`\label{p31}`, lines 333–392): $k$-colorability, $H$-freeness for $\chi(H) > k$,
  matching number $s$, and the explicit isomorphism between
  $G(s + \lfloor s / (k - 1) \rfloor, k, s)$ and $T(s + \lfloor s / (k - 1) \rfloor, k)$.

## Formalization Notes

See `README.md#formalization-notes` for the boundary parameter analysis at $k = 0$ and
$k = 1, s \ge 1$ in `\label{t11}` (lines 93–107). Guarding `alonFranklGraph` by `2 ≤ k` sets
`alonFranklEdgeCount n 1 s = 0 = #(turanGraph (2 * s + 1) 1).edgeFinset`.
-/

public section

namespace Papers.arxiv_2210_15076

open SimpleGraph Finset

/-! ### 1. Clique Number, Matching Number, Edge-Cardinality, and Turán Step Bridges -/

section Bridges

variable {V : Type*}

/-- On a finite vertex type with decidable adjacency, `G.edgeSet.ncard` equals `#G.edgeFinset`. -/
theorem ncard_edgeSet_eq_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = #G.edgeFinset := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- On a finite vertex type, `G.cliqueNum ≤ k` holds if and only if `G.CliqueFree (k + 1)`. -/
theorem cliqueNum_le_iff_cliqueFree_succ [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.cliqueNum ≤ k ↔ G.CliqueFree (k + 1) := by
  constructor
  · intro h s hs
    have hle : #s ≤ G.cliqueNum := hs.isClique.card_le_cliqueNum
    have hcard : #s = k + 1 := hs.card_eq
    omega
  · intro hcf
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    by_contra! hlt
    exact hcf.mono hlt s hs

private lemma eq_bot_of_cliqueNum_le_one [Finite V] {G : SimpleGraph V} (h : G.cliqueNum ≤ 1) :
    G = ⊥ := by
  have hcf : G.CliqueFree 2 := cliqueNum_le_iff_cliqueFree_succ.mp h
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  classical
  exact hcf {u, v} ⟨by simp [IsClique, Set.Pairwise, huv, huv.symm], Finset.card_pair huv.ne⟩

/-- Any graph on a finite vertex type with `G.cliqueNum ≤ 1` has `G.edgeSet.ncard = 0`. -/
theorem ncard_edgeSet_eq_zero_of_cliqueNum_le_one [Finite V] {G : SimpleGraph V}
    (h : G.cliqueNum ≤ 1) : G.edgeSet.ncard = 0 := by
  rw [eq_bot_of_cliqueNum_le_one h, edgeSet_bot, Set.ncard_empty]

/-- Turán upper bound on `#G.edgeFinset` in terms of `G.cliqueNum ≤ k`. -/
theorem card_edgeFinset_le_turanGraph_of_cliqueNum_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (h : G.cliqueNum ≤ k) :
    #G.edgeFinset ≤ #(turanGraph (Fintype.card V) k).edgeFinset :=
  (cliqueNum_le_iff_cliqueFree_succ.mp h).card_edgeFinset_le

/-- Turán upper bound on `G.edgeSet.ncard` in terms of `G.cliqueNum ≤ k`. -/
theorem ncard_edgeSet_le_turanGraph_of_cliqueNum_le [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.cliqueNum ≤ k) :
    G.edgeSet.ncard ≤ #(turanGraph (Fintype.card V) k).edgeFinset := by
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset G]
  exact card_edgeFinset_le_turanGraph_of_cliqueNum_le h

/-- If `Fintype.card V ≤ 2 * s + 1`, then `G.maxMatchingSize ≤ s`. -/
theorem maxMatchingSize_le_of_card_le [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (hV : Fintype.card V ≤ 2 * s + 1) : G.maxMatchingSize ≤ s := by
  have h := G.two_mul_maxMatchingSize_le_card
  omega

/-- Lower bound on `G.maxMatchingSize` from `s` pairwise vertex-disjoint adjacent pairs. -/
theorem le_maxMatchingSize_of_pairs [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (a b : Fin s → V) (hadj : ∀ i, G.Adj (a i) (b i))
    (hdisj : ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j) :
    s ≤ G.maxMatchingSize := by
  let pairEdge : Fin s → Sym2 V := fun i ↦ s(a i, b i)
  have hinj : Function.Injective pairEdge := fun i j hij ↦ by
    by_contra hne
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (hdisj i j hne).1 h1
    · exact (hdisj i j hne).2.1 h1
  let M : Finset (Sym2 V) := Finset.univ.map ⟨pairEdge, hinj⟩
  have hM : G.IsMatchingSet (M : Set (Sym2 V)) := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨i, -, rfl⟩
      exact hadj i
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨i, -, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨j, -, rfl⟩
      have hij : i ≠ j := fun h ↦ hne (congrArg pairEdge h)
      rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h2 | h2
      · exact (hdisj i j hij).1 h2
      · exact (hdisj i j hij).2.1 h2
      · exact (hdisj i j hij).2.2.1 h2
      · exact (hdisj i j hij).2.2.2 h2
  simpa [M] using hM.card_le_maxMatchingSize

private lemma card_edgeFinset_turanGraph_lt_of_lt {k m₁ m₂ : ℕ} (hk : 2 ≤ k) (hm₁ : 1 ≤ m₁)
    (hlt : m₁ < m₂) :
    #(turanGraph m₁ k).edgeFinset < #(turanGraph m₂ k).edgeFinset := by
  induction m₂ with
  | zero => omega
  | succ m₂ ih =>
    rw [card_edgeFinset_turanGraph_succ_eq_add (by omega) m₂]
    have hdiv : m₂ / k < m₂ := Nat.div_lt_self (by omega) hk
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
    · omega
    · have hprev := ih hlt'
      omega

/-- Strict monotonicity of odd-order Turán edge counts `#(turanGraph (2 * s + 1) k).edgeFinset` in
`s` for `2 ≤ k`. -/
theorem card_edgeFinset_turanGraph_odd_lt {k s₁ s₂ : ℕ} (hk : 2 ≤ k) (hs : s₁ < s₂) :
    #(turanGraph (2 * s₁ + 1) k).edgeFinset < #(turanGraph (2 * s₂ + 1) k).edgeFinset :=
  card_edgeFinset_turanGraph_lt_of_lt hk (by omega) (by omega)

end Bridges

/-! ### 2. The Alon–Frankl Split-Turán Graph $G(n, k, s)$ and Edge Count $g(n, k, s)$ -/

section AlonFranklGraph

private lemma sum_fin_fin_eq_sum_range (n : ℕ) (g : ℕ → ℕ → ℕ) :
    (∑ u : Fin n, ∑ v : Fin n, g u.1 v.1) =
      ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, g u v := by
  conv_lhs => enter [2, u]; rw [Fin.sum_univ_eq_sum_range (g u.1)]
  exact Fin.sum_univ_eq_sum_range (fun u ↦ ∑ v ∈ Finset.range n, g u v) n

/-- The Alon–Frankl split-Turán graph $G(n, k, s)$ on `Fin n`: for `2 ≤ k`, vertices below `s` are
partitioned into `k - 1` residue classes modulo `k - 1`, vertices at or above `s` form one
independent class, and every vertex below `s` is adjacent to every vertex at or above `s`. For
`k < 2`, the graph is edgeless. -/
@[expose]
def alonFranklGraph (n k s : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    2 ≤ k ∧
      ((u.1 < s ∧ v.1 < s ∧ u.1 % (k - 1) ≠ v.1 % (k - 1)) ∨
        (u.1 < s ∧ s ≤ v.1) ∨
        (s ≤ u.1 ∧ v.1 < s))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hk, ⟨hu, hv, hmod⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact ⟨hk, Or.inl ⟨hv, hu, hmod.symm⟩⟩
    · exact ⟨hk, Or.inr (Or.inr ⟨hv, hu⟩)⟩
    · exact ⟨hk, Or.inr (Or.inl ⟨hv, hu⟩)⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, ⟨_, _, hmod⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact hmod rfl
    · omega
    · omega⟩

/-- Definitional unfolding of `alonFranklGraph`. -/
theorem alonFranklGraph_def (n k s : ℕ) :
    alonFranklGraph n k s =
      { Adj := fun u v ↦
          2 ≤ k ∧
            ((u.1 < s ∧ v.1 < s ∧ u.1 % (k - 1) ≠ v.1 % (k - 1)) ∨
              (u.1 < s ∧ s ≤ v.1) ∨
              (s ≤ u.1 ∧ v.1 < s))
        symm := (alonFranklGraph n k s).symm
        loopless := (alonFranklGraph n k s).loopless } :=
  rfl

@[simp, grind =]
theorem alonFranklGraph_adj {n k s : ℕ} {u v : Fin n} :
    (alonFranklGraph n k s).Adj u v ↔
      2 ≤ k ∧
        ((u.1 < s ∧ v.1 < s ∧ u.1 % (k - 1) ≠ v.1 % (k - 1)) ∨
          (u.1 < s ∧ s ≤ v.1) ∨
          (s ≤ u.1 ∧ v.1 < s)) :=
  Iff.rfl

/-- Decidable adjacency instance for `alonFranklGraph`. -/
instance instDecidableRelAlonFranklGraphAdj (n k s : ℕ) :
    DecidableRel (alonFranklGraph n k s).Adj :=
  inferInstanceAs <| DecidableRel fun u v : Fin n ↦
    2 ≤ k ∧
      ((u.1 < s ∧ v.1 < s ∧ u.1 % (k - 1) ≠ v.1 % (k - 1)) ∨
        (u.1 < s ∧ s ≤ v.1) ∨
        (s ≤ u.1 ∧ v.1 < s))

/-- The number of edges $g(n, k, s)$ of `alonFranklGraph n k s`. -/
@[expose]
def alonFranklEdgeCount (n k s : ℕ) : ℕ :=
  #(alonFranklGraph n k s).edgeFinset

/-- Definitional unfolding of `alonFranklEdgeCount`. -/
theorem alonFranklEdgeCount_def (n k s : ℕ) :
    alonFranklEdgeCount n k s = #(alonFranklGraph n k s).edgeFinset :=
  rfl

/-- For `k < 2`, `alonFranklGraph n k s` is the empty graph `⊥`. -/
@[simp]
theorem alonFranklGraph_of_lt_two {n k s : ℕ} (hk : k < 2) :
    alonFranklGraph n k s = ⊥ := by
  ext u v
  simp [Nat.not_le.mpr hk]

/-- For `k < 2`, `alonFranklEdgeCount n k s = 0`. -/
@[simp]
theorem alonFranklEdgeCount_of_lt_two {n k s : ℕ} (hk : k < 2) :
    alonFranklEdgeCount n k s = 0 := by
  simp [alonFranklEdgeCount_def, alonFranklGraph_of_lt_two hk]

/-- Canonical part-index map of `alonFranklGraph n k s` when `2 ≤ k`: vertices `< s` take their
residue modulo `k - 1`, and vertices `≥ s` take part index `k - 1`. -/
private def alonFranklPartIndex (k s : ℕ) (u : ℕ) : ℕ :=
  if u < s then u % (k - 1) else k - 1

private lemma alonFranklGraph_adj_iff_partIndex_ne {n k s : ℕ} (hk : 2 ≤ k) {u v : Fin n} :
    (alonFranklGraph n k s).Adj u v ↔
      alonFranklPartIndex k s u.1 ≠ alonFranklPartIndex k s v.1 := by
  simp only [alonFranklGraph_adj, hk, true_and, alonFranklPartIndex]
  by_cases hu : u.1 < s <;> by_cases hv : v.1 < s
  · simp [hu, hv]
  · have hlt : u.1 % (k - 1) < k - 1 := Nat.mod_lt u.1 (by omega)
    simp [hu, hv, Nat.le_of_not_lt hv, hlt.ne]
  · have hlt : v.1 % (k - 1) < k - 1 := Nat.mod_lt v.1 (by omega)
    simp [hu, hv, Nat.le_of_not_lt hu, hlt.ne']
  · simp [hu, hv]

/-- The `i`-th vertex class of `alonFranklGraph n k s` (`i : Fin k`): for `i.1 < k - 1`, the
vertices `< s` congruent to `i.1` modulo `k - 1`; for `i.1 = k - 1`, the vertices `≥ s`. -/
def alonFranklPart (n k s : ℕ) (i : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦
    if i.1 < k - 1 then u.1 < s ∧ u.1 % (k - 1) = i.1 else s ≤ u.1

/-- Definitional unfolding of `alonFranklPart`. -/
theorem alonFranklPart_def (n k s : ℕ) (i : Fin k) :
    alonFranklPart n k s i =
      Finset.univ.filter fun u : Fin n ↦
        if i.1 < k - 1 then u.1 < s ∧ u.1 % (k - 1) = i.1 else s ≤ u.1 := by
  rfl

@[simp, grind =]
theorem mem_alonFranklPart {n k s : ℕ} {i : Fin k} {u : Fin n} :
    u ∈ alonFranklPart n k s i ↔
      if i.1 < k - 1 then u.1 < s ∧ u.1 % (k - 1) = i.1 else s ≤ u.1 := by
  simp [alonFranklPart]

private lemma mem_alonFranklPart_iff_partIndex {n k s : ℕ} (hk : 2 ≤ k) {i : Fin k}
    {u : Fin n} :
    u ∈ alonFranklPart n k s i ↔ alonFranklPartIndex k s u.1 = i.1 := by
  rw [mem_alonFranklPart]
  dsimp only [alonFranklPartIndex]
  have hi := i.2
  by_cases hus : u.1 < s
  · have hmod : u.1 % (k - 1) < k - 1 := Nat.mod_lt u.1 (by omega)
    by_cases hik : i.1 < k - 1
    · simp [hus, hik]
    · simp only [hus, hik, ↓reduceIte]; omega
  · have hge : s ≤ u.1 := Nat.le_of_not_lt hus
    by_cases hik : i.1 < k - 1
    · simp only [hus, hik, ↓reduceIte, false_and, false_iff]; omega
    · simp only [hus, hge, hik, ↓reduceIte, true_iff]; omega

/-- The `k` vertex classes `alonFranklPart n k s` are pairwise disjoint. -/
theorem pairwise_disjoint_alonFranklPart (n k s : ℕ) :
    Pairwise (Function.onFun Disjoint (alonFranklPart n k s)) := by
  intro i j hij
  by_cases hk : 2 ≤ k
  · refine Finset.disjoint_left.mpr fun u hui huj ↦ hij (Fin.ext ?_)
    rw [← (mem_alonFranklPart_iff_partIndex hk).mp hui,
      (mem_alonFranklPart_iff_partIndex hk).mp huj]
  · exact absurd (Fin.ext (by have := i.2; have := j.2; omega)) hij

/-- For `2 ≤ k`, the `k` vertex classes `alonFranklPart n k s` partition `Fin n`. -/
theorem biUnion_alonFranklPart (n : ℕ) {k : ℕ} (s : ℕ) (hk : 2 ≤ k) :
    Finset.univ.biUnion (alonFranklPart n k s) = Finset.univ := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  have hlt : alonFranklPartIndex k s u.1 < k := by
    dsimp only [alonFranklPartIndex]
    split_ifs
    · exact (Nat.mod_lt u.1 (by omega)).trans (by omega)
    · omega
  exact ⟨⟨alonFranklPartIndex k s u.1, hlt⟩, (mem_alonFranklPart_iff_partIndex hk).mpr rfl⟩

/-- Complete `k`-partite adjacency characterization of `alonFranklGraph`: for `2 ≤ k`, vertices in
classes `i` and `j` are adjacent iff `i ≠ j`. -/
theorem alonFranklGraph_adj_iff_alonFranklPart {n k s : ℕ} (hk : 2 ≤ k) {i j : Fin k}
    {u v : Fin n} (hu : u ∈ alonFranklPart n k s i) (hv : v ∈ alonFranklPart n k s j) :
    (alonFranklGraph n k s).Adj u v ↔ i ≠ j := by
  rw [alonFranklGraph_adj_iff_partIndex_ne hk, (mem_alonFranklPart_iff_partIndex hk).mp hu,
    (mem_alonFranklPart_iff_partIndex hk).mp hv]
  exact not_congr Fin.ext_iff.symm

/-- For `1 ≤ k` and `s ≤ n`, the final vertex class `alonFranklPart n k s ⟨k - 1, _⟩` has
cardinality `n - s`. -/
theorem card_alonFranklPart_last {n k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ n) :
    #(alonFranklPart n k s ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) = n - s := by
  have hbij : Finset.image (fun x : Fin (n - s) ↦ (⟨s + x.1, by omega⟩ : Fin n)) Finset.univ =
      alonFranklPart n k s ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_alonFranklPart, lt_irrefl,
      ↓reduceIte]
    exact ⟨fun ⟨x, hx⟩ ↦ by have := congrArg Fin.val hx; dsimp only at this; omega,
      fun hsu ↦ ⟨⟨u.1 - s, by omega⟩, Fin.ext (by dsimp only; omega)⟩⟩
  rw [← hbij, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
    have := Fin.mk.inj h; omega)), Finset.card_univ, Fintype.card_fin]

/-- For `2 ≤ k` and `s ≤ n`, the sizes of the first `k - 1` vertex classes of `alonFranklGraph` sum
to `s`. -/
theorem sum_card_alonFranklPart_castSucc {n k s : ℕ} (hk : 2 ≤ k) (hs : s ≤ n) :
    (∑ i : Fin (k - 1), #(alonFranklPart n k s ⟨i.1, by omega⟩)) = s := by
  have huniv := congrArg Finset.card (biUnion_alonFranklPart n s hk)
  rw [Finset.card_biUnion (fun a _ b _ hab ↦ pairwise_disjoint_alonFranklPart n k s hab),
    Finset.card_univ, Fintype.card_fin] at huniv
  let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc] at huniv
  have hlast : e (Fin.last (k - 1)) = ⟨k - 1, Nat.sub_lt (by omega : 1 ≤ k) zero_lt_one⟩ :=
    Fin.ext rfl
  have hcast : (∑ i : Fin (k - 1), #(alonFranklPart n k s (e i.castSucc))) =
      ∑ i : Fin (k - 1), #(alonFranklPart n k s ⟨i.1, by omega⟩) :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hcast, hlast, card_alonFranklPart_last (by omega : 1 ≤ k) hs] at huniv
  omega

/-- For `s ≤ n`, the sizes of any two of the first `k - 1` vertex classes of `alonFranklGraph`
differ by at most `1` (as equal as possible). -/
theorem card_alonFranklPart_le_add_one {n k s : ℕ} (hs : s ≤ n) {i j : Fin k}
    (hi : i.1 < k - 1) (hj : j.1 < k - 1) :
    #(alonFranklPart n k s i) ≤ #(alonFranklPart n k s j) + 1 := by
  let S_low := (alonFranklPart n k s i).filter fun u ↦ u.1 < k - 1
  let S_high := (alonFranklPart n k s i).filter fun u ↦ k - 1 ≤ u.1
  have hsplit : #(alonFranklPart n k s i) = #S_low + #S_high := by
    have hunion : S_low ∪ S_high = alonFranklPart n k s i := by
      ext u
      exact ⟨fun h ↦ (Finset.mem_union.mp h).elim (fun h1 ↦ (Finset.mem_filter.mp h1).1)
        (fun h2 ↦ (Finset.mem_filter.mp h2).1),
        fun hu ↦ if h : u.1 < k - 1 then
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h⟩)
        else
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, Nat.le_of_not_lt h⟩)⟩
    have hdisj : Disjoint S_low S_high := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hlow : #S_low ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext <| by
    have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
    have hai := (mem_alonFranklPart.mp ha'.1); simp only [hi, ↓reduceIte] at hai
    have hbi := (mem_alonFranklPart.mp hb'.1); simp only [hi, ↓reduceIte] at hbi
    rw [Nat.mod_eq_of_lt ha'.2] at hai; rw [Nat.mod_eq_of_lt hb'.2] at hbi
    exact hai.2.trans hbi.2.symm
  have hhigh : #S_high ≤ #(alonFranklPart n k s j) := by
    let f : S_high → alonFranklPart n k s j := fun u ↦
      have hu_mem := (Finset.mem_filter.mp u.2).1
      have hu_ge : k - 1 ≤ u.1.1 := (Finset.mem_filter.mp u.2).2
      have hui : u.1.1 < s ∧ u.1.1 % (k - 1) = i.1 := by
        simpa [hi] using mem_alonFranklPart.mp hu_mem
      have hdiv := Nat.div_add_mod u.1.1 (k - 1)
      have hq_pos : 1 ≤ u.1.1 / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hlt_s : (k - 1) * (u.1.1 / (k - 1) - 1) + j.1 < s := by
        have hm : (k - 1) * (u.1.1 / (k - 1) - 1) + (k - 1) = (k - 1) * (u.1.1 / (k - 1)) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
        omega
      ⟨⟨(k - 1) * (u.1.1 / (k - 1) - 1) + j.1, hlt_s.trans_le hs⟩, by
        rw [mem_alonFranklPart]; simp only [hj, ↓reduceIte, hlt_s, true_and]
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]⟩
    have hinj : Function.Injective f := fun a b hab ↦ by
      have hval : (k - 1) * (a.1.1 / (k - 1) - 1) + j.1 =
          (k - 1) * (b.1.1 / (k - 1) - 1) + j.1 := Fin.mk.inj (Subtype.mk.inj hab)
      have hmul : (k - 1) * (a.1.1 / (k - 1) - 1) = (k - 1) * (b.1.1 / (k - 1) - 1) := by omega
      have hq_eq := Nat.eq_of_mul_eq_mul_left (show 0 < k - 1 by omega) hmul
      have ha_ge := (Finset.mem_filter.mp a.2).2; have hb_ge := (Finset.mem_filter.mp b.2).2
      have qa_pos : 1 ≤ a.1.1 / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have qb_pos : 1 ≤ b.1.1 / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hq_ab : a.1.1 / (k - 1) = b.1.1 / (k - 1) := by omega
      have hai : a.1.1 < s ∧ a.1.1 % (k - 1) = i.1 := by
        simpa [hi] using mem_alonFranklPart.mp (Finset.mem_filter.mp a.2).1
      have hbi : b.1.1 < s ∧ b.1.1 % (k - 1) = i.1 := by
        simpa [hi] using mem_alonFranklPart.mp (Finset.mem_filter.mp b.2).1
      have hda := Nat.div_add_mod a.1.1 (k - 1); have hdb := Nat.div_add_mod b.1.1 (k - 1)
      rw [hq_ab, hai.2] at hda
      rw [hbi.2] at hdb
      exact Subtype.ext (Fin.ext (by omega))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  omega

/-- `alonFranklGraph n k s` is a complete multipartite graph for all `n, k, s`. -/
theorem isCompleteMultipartite_alonFranklGraph (n k s : ℕ) :
    (alonFranklGraph n k s).IsCompleteMultipartite := by
  refine ⟨fun u v w huv hvw ↦ ?_⟩
  by_cases hk : 2 ≤ k
  · rw [alonFranklGraph_adj_iff_partIndex_ne hk, not_ne_iff] at huv hvw ⊢
    exact huv.trans hvw
  · simp [hk]

/-- For `1 ≤ k`, `alonFranklGraph n k s` is `k`-colorable. -/
theorem colorable_alonFranklGraph (n : ℕ) {k : ℕ} (s : ℕ) (hk : 1 ≤ k) :
    (alonFranklGraph n k s).Colorable k := by
  by_cases hk2 : 2 ≤ k
  · refine ⟨Coloring.mk (fun u ↦ ⟨alonFranklPartIndex k s u.1, ?_⟩) ?_⟩
    · dsimp only [alonFranklPartIndex]
      split_ifs
      · exact (Nat.mod_lt u.1 (by omega)).trans (by omega)
      · omega
    · intro u v huv
      rw [alonFranklGraph_adj_iff_partIndex_ne hk2] at huv
      exact fun heq ↦ huv (Fin.mk.inj heq)
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [alonFranklGraph_of_lt_two (by omega)]
    simp

/-- For `1 ≤ k`, the clique number of `alonFranklGraph n k s` is at most `k`. -/
theorem cliqueNum_alonFranklGraph_le (n : ℕ) {k : ℕ} (s : ℕ) (hk : 1 ≤ k) :
    (alonFranklGraph n k s).cliqueNum ≤ k := by
  have hchr : ((alonFranklGraph n k s).cliqueNum : ℕ∞) ≤ k :=
    (alonFranklGraph n k s).cliqueNum_le_chromaticNumber.trans
      (colorable_alonFranklGraph n s hk).chromaticNumber_le
  exact Nat.cast_le.mp hchr

/-- For `1 ≤ k`, `alonFranklGraph n k s` is `(k + 1)`-clique-free. -/
theorem cliqueFree_alonFranklGraph (n : ℕ) {k : ℕ} (s : ℕ) (hk : 1 ≤ k) :
    (alonFranklGraph n k s).CliqueFree (k + 1) :=
  cliqueNum_le_iff_cliqueFree_succ.mp (cliqueNum_alonFranklGraph_le n s hk)

/-- If `1 ≤ k` and `(k : ℕ∞) < H.chromaticNumber`, then `alonFranklGraph n k s` is `H`-free. -/
theorem free_alonFranklGraph_of_chromaticNumber {W : Type*} {H : SimpleGraph W} (n : ℕ) {k : ℕ}
    (s : ℕ) (hk : 1 ≤ k) (hχ : (k : ℕ∞) < H.chromaticNumber) :
    H.Free (alonFranklGraph n k s) := by
  rintro ⟨φ⟩
  have hle : H.chromaticNumber ≤ k :=
    (chromaticNumber_mono_of_hom φ.toHom).trans
      (colorable_alonFranklGraph n s hk).chromaticNumber_le
  exact not_le_of_gt hχ hle

private lemma card_filter_val_lt_le (n m : ℕ) :
    #(Finset.univ.filter (fun u : Fin n ↦ u.1 < m)) ≤ m := by
  let S := Finset.univ.filter (fun u : Fin n ↦ u.1 < m)
  have hinj : Function.Injective (fun u : S ↦ (⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩ : Fin m)) := by
    intro a b hab
    exact Subtype.ext (Fin.ext (Fin.mk.inj hab))
  calc
    #S = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin m) := Fintype.card_le_of_injective _ hinj
    _ = m := Fintype.card_fin m

/-- The matching number of `alonFranklGraph n k s` is at most `s`. -/
theorem maxMatchingSize_alonFranklGraph_le (n k s : ℕ) :
    (alonFranklGraph n k s).maxMatchingSize ≤ s := by
  rw [maxMatchingSize_le_iff]
  intro M hM
  let S : Finset (Fin n) := Finset.univ.filter (fun u : Fin n ↦ u.1 < s)
  have hex : ∀ e : M, ∃ u : S, u.1 ∈ e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    have hadj : (alonFranklGraph n k s).Adj a b := hM.1 he
    rw [alonFranklGraph_adj] at hadj
    rcases hadj with ⟨_, ⟨ha, _, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩⟩
    · exact ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩, Sym2.mem_mk_left a b⟩
    · exact ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩, Sym2.mem_mk_left a b⟩
    · exact ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩, Sym2.mem_mk_right a b⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro e₁ e₂ heq
    have hv₁ : (f e₁).1 ∈ e₁.1 := hf e₁
    have hv₂ : (f e₁).1 ∈ e₂.1 := heq ▸ hf e₂
    exact Subtype.ext (hM.eq_of_mem e₁.2 e₂.2 hv₁ hv₂)
  calc
    #M = Fintype.card M := (Fintype.card_coe M).symm
    _ ≤ Fintype.card S := Fintype.card_le_of_injective f hinj
    _ = #S := Fintype.card_coe S
    _ ≤ s := card_filter_val_lt_le n s

/-- For `2 ≤ k` and `2 * s ≤ n`, `alonFranklGraph n k s` has matching number exactly `s`. -/
theorem maxMatchingSize_alonFranklGraph_eq {n k s : ℕ} (hk : 2 ≤ k) (hn : 2 * s ≤ n) :
    (alonFranklGraph n k s).maxMatchingSize = s := by
  refine le_antisymm (maxMatchingSize_alonFranklGraph_le n k s) ?_
  refine le_maxMatchingSize_of_pairs (fun i : Fin s ↦ ⟨i.1, by omega⟩)
    (fun i : Fin s ↦ ⟨s + i.1, by omega⟩)
    (fun i ↦ ⟨hk, Or.inr (Or.inl ⟨i.2, Nat.le_add_right s i.1⟩)⟩) (fun i j hij ↦ ?_)
  have hi := i.2; have hj := j.2; have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := Fin.mk.inj h <;> omega

/-- For `2 ≤ k` and `s ≤ n`, the Alon–Frankl graph has `#(turanGraph s (k - 1)).edgeFinset +
s * (n - s)` edges. -/
theorem alonFranklEdgeCount_eq_turan_add {n k s : ℕ} (hk : 2 ≤ k) (hs : s ≤ n) :
    alonFranklEdgeCount n k s = #(turanGraph s (k - 1)).edgeFinset + s * (n - s) := by
  rw [alonFranklEdgeCount_def, ← mul_right_inj' two_ne_zero]
  simp_rw [mul_add, ← sum_degrees_eq_twice_card_edges, degree, neighborFinset_eq_filter,
    card_filter, alonFranklGraph_adj, turanGraph_adj]
  let g : ℕ → ℕ → ℕ := fun u v ↦
    if 2 ≤ k ∧ ((u < s ∧ v < s ∧ u % (k - 1) ≠ v % (k - 1)) ∨
      (u < s ∧ s ≤ v) ∨ (s ≤ u ∧ v < s)) then 1 else 0
  change (∑ u : Fin n, ∑ v : Fin n, g u.1 v.1) = _
  rw [sum_fin_fin_eq_sum_range n g,
    sum_fin_fin_eq_sum_range s (fun u v ↦ if u % (k - 1) ≠ v % (k - 1) then 1 else 0)]
  have hn_split : n = s + (n - s) := (Nat.add_sub_of_le hs).symm
  conv_lhs =>
    rw [hn_split, Finset.sum_range_add]
    enter [1, 2, u]; rw [Finset.sum_range_add]
  conv_lhs =>
    enter [2, 2, x]; rw [Finset.sum_range_add]
  have h11 : ∀ u ∈ Finset.range s, (∑ v ∈ Finset.range s, g u v) =
      ∑ v ∈ Finset.range s, if u % (k - 1) ≠ v % (k - 1) then 1 else 0 := fun u hu ↦ by
    have hus := Finset.mem_range.mp hu
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvs := Finset.mem_range.mp hv
    simp [g, hk, hus, hvs, show ¬ s ≤ v by omega, show ¬ s ≤ u by omega]
  have h12 : ∀ u ∈ Finset.range s, (∑ y ∈ Finset.range (n - s), g u (s + y)) = n - s :=
    fun u hu ↦ by
      have hus := Finset.mem_range.mp hu
      simpa using Finset.sum_congr rfl fun y (_ : y ∈ Finset.range (n - s)) ↦
        (by simp [g, hk, hus] : g u (s + y) = 1)
  have h21 : ∀ x ∈ Finset.range (n - s), (∑ v ∈ Finset.range s, g (s + x) v) = s :=
    fun x _ ↦ by
      simpa using Finset.sum_congr rfl fun v (hv : v ∈ Finset.range s) ↦
        (by simp [g, hk, Finset.mem_range.mp hv] : g (s + x) v = 1)
  have h22 : ∀ x ∈ Finset.range (n - s), (∑ y ∈ Finset.range (n - s), g (s + x) (s + y)) = 0 :=
    fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      simp [g, show ¬ s + x < s by omega, show ¬ s + y < s by omega]
  rw [Finset.sum_add_distrib, Finset.sum_congr rfl h11, Finset.sum_congr rfl h12,
    Finset.sum_add_distrib, Finset.sum_congr rfl h21, Finset.sum_congr rfl h22]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_zero, add_zero]
  rw [Nat.mul_comm (n - s) s]
  omega

private lemma mul_div_add_mod_eq_add_div {k s : ℕ} (hk : 2 ≤ k) :
    k * (s / (k - 1)) + s % (k - 1) = s + s / (k - 1) := by
  have hs_div := Nat.div_add_mod s (k - 1)
  have hk_eq : k = (k - 1) + 1 := by omega
  calc
    k * (s / (k - 1)) + s % (k - 1) =
        ((k - 1) * (s / (k - 1)) + s % (k - 1)) + s / (k - 1) := by nth_rw 1 [hk_eq]; ring
    _ = s + s / (k - 1) := by rw [hs_div]

private lemma alonFranklIso_toFun_lt {k s u : ℕ} (hk : 2 ≤ k) (hu : u < s + s / (k - 1)) :
    (if u < s then k * (u / (k - 1)) + u % (k - 1) else k * (u - s) + (k - 1)) <
      s + s / (k - 1) := by
  have hk1 : 0 < k - 1 := by omega
  have hsm_eq := mul_div_add_mod_eq_add_div (k := k) (s := s) hk
  have hs_div := Nat.div_add_mod s (k - 1)
  have hs_mod := Nat.mod_lt s hk1
  set m := s / (k - 1)
  split_ifs with hus
  · have hu_div := Nat.div_add_mod u (k - 1)
    have hu_mod := Nat.mod_lt u hk1
    set q := u / (k - 1)
    rcases lt_or_ge q m with hq | hq
    · have h1 := Nat.mul_le_mul_left k hq; rw [Nat.mul_add_one] at h1; omega
    · have hq_eq : q = m := by
        by_contra hne
        have hmul := Nat.mul_le_mul_left (k - 1) (show m + 1 ≤ q by omega)
        rw [Nat.mul_add_one] at hmul; omega
      rw [hq_eq] at hu_div ⊢; omega
  · have h1 := Nat.mul_le_mul_left k (show u - s < m by omega)
    rw [Nat.mul_add_one] at h1; omega

private lemma alonFranklIso_invFun_lt_s {k s w : ℕ} (hk : 2 ≤ k) (hw : w < s + s / (k - 1))
    (hrem : w % k < k - 1) :
    (k - 1) * (w / k) + w % k < s := by
  have hw_div := Nat.div_add_mod w k
  have hs_div := Nat.div_add_mod s (k - 1)
  have hs_mod := Nat.mod_lt s (show 0 < k - 1 by omega)
  have hsm_eq := mul_div_add_mod_eq_add_div (k := k) (s := s) hk
  set m := s / (k - 1); set q := w / k
  rcases lt_or_ge q m with hq | hq
  · have hmul := Nat.mul_le_mul_left (k - 1) hq; rw [Nat.mul_add_one] at hmul; omega
  · have hq_eq : q = m := by
      by_contra hne
      have hmul := Nat.mul_le_mul_left k (show m + 1 ≤ q by omega)
      rw [Nat.mul_add_one] at hmul; omega
    rw [hq_eq] at hw_div ⊢; omega

private lemma alonFranklIso_invFun_lt {k s w : ℕ} (hk : 2 ≤ k) (hw : w < s + s / (k - 1)) :
    (if w % k < k - 1 then (k - 1) * (w / k) + w % k else s + w / k) < s + s / (k - 1) := by
  split_ifs with hrem
  · exact (alonFranklIso_invFun_lt_s hk hw hrem).trans_le (Nat.le_add_right _ _)
  · have hw_mod := Nat.mod_lt w (show 0 < k by omega)
    have hw_div := Nat.div_add_mod w k
    have hs_mod := Nat.mod_lt s (show 0 < k - 1 by omega)
    have hsm_eq := mul_div_add_mod_eq_add_div (k := k) (s := s) hk
    generalize s / (k - 1) = m at hsm_eq hw ⊢; generalize w / k = q at hw_div ⊢
    have hq_lt : q < m := by
      by_contra hge; have hmul := Nat.mul_le_mul_left k (Nat.le_of_not_lt hge); omega
    omega

/-- Explicit graph isomorphism between `alonFranklGraph (s + s / (k - 1)) k s` and
`turanGraph (s + s / (k - 1)) k` for `2 ≤ k`, matching the `k - 1` residue classes below `s` with
residues `0, …, k - 2` modulo `k` and the `s / (k - 1)` vertices at or above `s` with residue
`k - 1` modulo `k`. -/
def alonFranklGraphIsoTuran (k s : ℕ) (hk : 2 ≤ k) :
    alonFranklGraph (s + s / (k - 1)) k s ≃g turanGraph (s + s / (k - 1)) k where
  toFun u := ⟨if u.1 < s then k * (u.1 / (k - 1)) + u.1 % (k - 1) else k * (u.1 - s) + (k - 1),
    alonFranklIso_toFun_lt hk u.2⟩
  invFun w := ⟨if w.1 % k < k - 1 then (k - 1) * (w.1 / k) + w.1 % k else s + w.1 / k,
    alonFranklIso_invFun_lt hk w.2⟩
  left_inv u := by
    ext; dsimp only
    by_cases hus : u.1 < s
    · have hrem := Nat.mod_lt u.1 (show 0 < k - 1 by omega)
      have hrem_k : u.1 % (k - 1) < k := by omega
      have hmod : (k * (u.1 / (k - 1)) + u.1 % (k - 1)) % k = u.1 % (k - 1) := by
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_k]
      have hdiv : (k * (u.1 / (k - 1)) + u.1 % (k - 1)) / k = u.1 / (k - 1) := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_zero_iff.mpr (Or.inr hrem_k), add_zero]
      simp only [hus, hmod, hrem, ite_true, hdiv]; exact Nat.div_add_mod u.1 (k - 1)
    · have hk_lt : k - 1 < k := by omega
      have hmod : (k * (u.1 - s) + (k - 1)) % k = k - 1 := by
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk_lt]
      have hdiv : (k * (u.1 - s) + (k - 1)) / k = u.1 - s := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_zero_iff.mpr (Or.inr hk_lt), add_zero]
      simp only [hus, hmod, lt_irrefl, ite_false, hdiv]; omega
  right_inv w := by
    ext; dsimp only
    by_cases hrem : w.1 % k < k - 1
    · have hlt_s := alonFranklIso_invFun_lt_s hk w.2 hrem
      have hdiv : ((k - 1) * (w.1 / k) + w.1 % k) / (k - 1) = w.1 / k := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_zero_iff.mpr (Or.inr hrem), add_zero]
      have hmod : ((k - 1) * (w.1 / k) + w.1 % k) % (k - 1) = w.1 % k := by
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem]
      simp only [hrem, ite_true, hlt_s, hdiv, hmod]; exact Nat.div_add_mod w.1 k
    · have hnot_lt : ¬ s + w.1 / k < s := Nat.not_lt.mpr (Nat.le_add_right s (w.1 / k))
      have hw_mod_lt := Nat.mod_lt w.1 (show 0 < k by omega)
      simp only [hrem, ite_false, hnot_lt, Nat.add_sub_cancel_left]
      have hw_div := Nat.div_add_mod w.1 k
      omega
  map_rel_iff' {u v} := by
    rw [turanGraph_adj, alonFranklGraph_adj_iff_partIndex_ne hk]
    dsimp only [Equiv.coe_fn_mk, alonFranklPartIndex]
    have hpart : ∀ x : Fin (s + s / (k - 1)),
        (if x.1 < s then k * (x.1 / (k - 1)) + x.1 % (k - 1) else k * (x.1 - s) + (k - 1)) % k =
          if x.1 < s then x.1 % (k - 1) else k - 1 := fun x ↦ by
      split_ifs with hx
      · rw [Nat.mul_add_mod_self_left,
          Nat.mod_eq_of_lt ((Nat.mod_lt x.1 (by omega)).trans (by omega))]
      · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hpart u, hpart v]

@[simp]
theorem alonFranklGraphIsoTuran_apply {k s : ℕ} (hk : 2 ≤ k) (u : Fin (s + s / (k - 1))) :
    (alonFranklGraphIsoTuran k s hk u).1 =
      if u.1 < s then k * (u.1 / (k - 1)) + u.1 % (k - 1) else k * (u.1 - s) + (k - 1) := by
  rfl

@[simp]
theorem alonFranklGraphIsoTuran_symm_apply {k s : ℕ} (hk : 2 ≤ k)
    (w : Fin (s + s / (k - 1))) :
    ((alonFranklGraphIsoTuran k s hk).symm w).1 =
      if w.1 % k < k - 1 then (k - 1) * (w.1 / k) + w.1 % k else s + w.1 / k := by
  rfl

/-- Extended Turán edge-count identity for `alonFranklEdgeCount`: for `2 ≤ k` and
`s + s / (k - 1) ≤ n`, `g(n, k, s) = t(s + ⌊s / (k - 1)⌋, k) + s * (n - s - ⌊s / (k - 1)⌋)`. -/
theorem alonFranklEdgeCount_eq_turan_add_sub {n k s : ℕ} (hk : 2 ≤ k)
    (hsn : s + s / (k - 1) ≤ n) :
    alonFranklEdgeCount n k s =
      #(turanGraph (s + s / (k - 1)) k).edgeFinset + s * (n - s - s / (k - 1)) := by
  have hiso : alonFranklEdgeCount (s + s / (k - 1)) k s =
      #(turanGraph (s + s / (k - 1)) k).edgeFinset := by
    rw [alonFranklEdgeCount_def]; exact (alonFranklGraphIsoTuran k s hk).card_edgeFinset_eq
  have hbase := alonFranklEdgeCount_eq_turan_add (n := s + s / (k - 1)) hk (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at hbase
  rw [alonFranklEdgeCount_eq_turan_add hk ((Nat.le_add_right s (s / (k - 1))).trans hsn)]
  generalize s / (k - 1) = m at hiso hbase hsn ⊢
  have hsplit : s * (n - s) = s * m + s * (n - s - m) := by rw [← mul_add]; congr 1; omega
  omega

/-- Strict monotonicity of `alonFranklEdgeCount n k s` in `s` when `2 ≤ k`, `s₁ < s₂`, and
`2 * s₂ + 1 ≤ n`. -/
theorem alonFranklEdgeCount_lt_of_lt {n k s₁ s₂ : ℕ} (hk : 2 ≤ k) (hs : s₁ < s₂)
    (hn : 2 * s₂ + 1 ≤ n) :
    alonFranklEdgeCount n k s₁ < alonFranklEdgeCount n k s₂ := by
  have hstep : ∀ s : ℕ, 2 * (s + 1) + 1 ≤ n →
      alonFranklEdgeCount n k s < alonFranklEdgeCount n k (s + 1) := by
    intro s hsn
    rw [alonFranklEdgeCount_eq_turan_add hk (by omega),
      alonFranklEdgeCount_eq_turan_add hk (by omega),
      card_edgeFinset_turanGraph_succ_eq_add (by omega) s]
    have hdiv : s / (k - 1) ≤ s := Nat.div_le_self s (k - 1)
    set q := s / (k - 1)
    have hmul : (s + 1) * (n - (s + 1)) = s * (n - s) + (n - 2 * s - 1) := by
      calc
        (s + 1) * (n - (s + 1)) = s * (n - (s + 1)) + (n - (s + 1)) := Nat.succ_mul _ _
        _ = s * (n - s - 1) + (n - s - 1) := rfl
        _ = s * (n - s) - s + (n - s - 1) := by rw [Nat.mul_sub_one]
        _ = s * (n - s) + (n - 2 * s - 1) := by
          have hs_le : s ≤ s * (n - s) := Nat.le_mul_of_pos_right s (by omega)
          omega
    omega
  induction s₂ with
  | zero => omega
  | succ s₂ ih =>
    have hlast := hstep s₂ hn
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hlt
    · exact hlast
    · exact (ih hlt (by omega)).trans hlast

end AlonFranklGraph

end Papers.arxiv_2210_15076
