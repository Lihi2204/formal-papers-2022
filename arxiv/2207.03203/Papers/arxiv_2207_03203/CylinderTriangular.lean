module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, "Thresholds for the monochromatic clique transversal game", arXiv:2207.03203v1,
   https://arxiv.org/abs/2207.03203, DOI: https://doi.org/10.1016/j.exmath.2022.11.001. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03203.DominationSmallGrids
public import Papers.arxiv_2207_03203.TorusGraphs

/-!
# MCT Monotonicity on Cylinder Graphs and Thresholds for Triangular Prisms

Formalization of Lemma  and Proposition  from Section 4.2 of
Csilla Bujtás, Pakanun Dokyeesun, and Sandi Klavžar, *Thresholds for the monochromatic clique
transversal game* (`arXiv:2207.03203v1`), proved from first principles under standard Lean axioms.

For $n \ge 3$ and $m \ge 4$, obtaining $P_m$ from $C_m$ by deleting the wrap-around edge removes
only $2$-cliques from the clique hypergraph of $C_n \mathbin{\square} C_m$ (since $C_m$ is
triangle-free for $m \ge 4$), yielding the threshold monotonicity bounds
$$a_1(C_n \mathbin{\square} P_m) \le a_1(C_n \mathbin{\square} C_m) \quad\text{and}\quad
  a_1'(C_n \mathbin{\square} P_m) \le a_1'(C_n \mathbin{\square} C_m).$$

On triangular cylinder graphs $C_3 \mathbin{\square} P_m$ with $m \ge 2$, the $(a, 1)$-MCT
thresholds split as:
- $a_1(C_3 \mathbin{\square} P_m) = 2$ for $2 \le m \le 5$, and $3$ for $m \ge 6$;
- $a_1'(C_3 \mathbin{\square} P_m) = 2$ for $m = 2$, and $3$ for $m \ge 3$.

## Main declarations

- **Cylinder-to-torus threshold monotonicity**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_boxProd_pathGraph_le`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_boxProd_pathGraph_le`.
- **Complete MCT threshold classifications on $C_3 \mathbin{\square} P_m$**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_three_boxProd_pathGraph`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph`.
- **Concrete representative witnesses**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_two`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph_two`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_three`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph_three`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_five`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph_five`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_six`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph_six`.

## Source correspondence

- `main.tex` (Section 4.2, lines 473–538):
  - :
    `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_boxProd_pathGraph_le`,
    `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_boxProd_pathGraph_le`.
  - :
    `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_three_boxProd_pathGraph`,
    `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03203

open SimpleGraph
open scoped Papers.arxiv_2207_03203

/-! ### 1. Structural Helpers and Cylinder-to-Torus Monotonicity -/

section MonotonicityAndCliques

private lemma makerStep_of_mem {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (hq : 0 < q)
    {ℱ : Set (Finset V)} {M B S : Finset V} (v : V) (hv : v ∈ Finset.univ \ (M ∪ B))
    (hS : S ∈ ℱ) (hSub : S ⊆ M ∪ {v}) :
    Combinatorics.TurnMakerWinsFrom 1 q ℱ true M B :=
  Combinatorics.TurnMakerWinsFrom.makerStep one_pos hq ⟨v, hv⟩ (Finset.singleton_subset_iff.mpr hv)
    (by rw [Finset.card_singleton, Nat.min_eq_left (Finset.Nonempty.card_pos ⟨v, hv⟩)])
    (Combinatorics.TurnMakerWinsFrom.of_mem one_pos hq hS hSub)

private lemma not_isIsolated_cycleGraph {k : ℕ} (hk : 3 ≤ k) (v : Fin k) :
    ¬ (cycleGraph k).IsIsolated v := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  intro hiso
  exact hiso (v + 1) (cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left v 1)))

private lemma not_isIsolated_pathGraph {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    ¬ (pathGraph m).IsIsolated j := by
  by_cases h0 : j.val = 0
  · exact fun hiso ↦ hiso ⟨1, by omega⟩ (pathGraph_adj.mpr (by simp [h0]))
  · exact fun hiso ↦ hiso ⟨j.val - 1, by omega⟩ (pathGraph_adj.mpr (by simp only; omega))

private lemma not_isIsolated_cycleGraph_boxProd {n m : ℕ} (hn : 3 ≤ n) (x : Fin n × Fin m) :
    ¬ (cycleGraph n □ cycleGraph m).IsIsolated x := by
  intro hiso
  apply not_isIsolated_cycleGraph hn x.1
  intro u hadj
  exact hiso (u, x.2) (boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩))

private lemma not_isIsolated_cycleGraph_boxProd_pathGraph {n m : ℕ} (hn : 3 ≤ n)
    (x : Fin n × Fin m) : ¬ (cycleGraph n □ pathGraph m).IsIsolated x := by
  intro hiso
  apply not_isIsolated_cycleGraph hn x.1
  intro u hadj
  exact hiso (u, x.2) (boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩))

private lemma cliqueFree_three_pathGraph (m : ℕ) : (pathGraph m).CliqueFree 3 := by
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have hadj_uv : (pathGraph m).Adj u v := ht.isClique (by simp) (by simp) huv
  have hadj_uw : (pathGraph m).Adj u w := ht.isClique (by simp) (by simp) huw
  have hadj_vw : (pathGraph m).Adj v w := ht.isClique (by simp) (by simp) hvw
  rw [pathGraph_adj] at hadj_uv hadj_uw hadj_vw
  omega

private lemma cliqueFree_three_cycleGraph {k : ℕ} (hk : 4 ≤ k) : (cycleGraph k).CliqueFree 3 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 4 := ⟨k - 4, by omega⟩
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have hadj_uv : (cycleGraph (r + 4)).Adj u v := ht.isClique (by simp) (by simp) huv
  have hadj_uw : (cycleGraph (r + 4)).Adj u w := ht.isClique (by simp) (by simp) huw
  have hadj_vw : (cycleGraph (r + 4)).Adj v w := ht.isClique (by simp) (by simp) hvw
  have hv_mem : v ∈ ({u - 1, u + 1} : Set (Fin (r + 4))) := by
    rw [← cycleGraph_neighborSet]; exact hadj_uv
  have hw_mem : w ∈ ({u - 1, u + 1} : Set (Fin (r + 4))) := by
    rw [← cycleGraph_neighborSet]; exact hadj_uw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_mem hw_mem
  have hadj_pm : (cycleGraph (r + 4)).Adj (u - 1) (u + 1) := by
    rcases hv_mem with rfl | rfl <;> rcases hw_mem with rfl | rfl
    · exact absurd rfl hvw
    · exact hadj_vw
    · exact hadj_vw.symm
    · exact absurd rfl hvw
  rw [cycleGraph_adj] at hadj_pm
  rcases hadj_pm with h1 | h2
  · have h3 : (1 : Fin (r + 4)) + 1 + 1 = 0 := by
      have h1' : u - 1 = 1 + (u + 1) := eq_add_of_sub_eq h1
      have h1'' : u = 1 + (u + 1) + 1 := eq_add_of_sub_eq h1'
      have h3' : u + (1 + 1 + 1) = u + 0 := by
        calc u + (1 + 1 + 1) = 1 + (u + 1) + 1 := by simp [add_comm, add_left_comm]
          _ = u := h1''.symm
          _ = u + 0 := (add_zero u).symm
      exact add_left_cancel h3'
    have hval := congrArg Fin.val h3
    simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_add_mod, Nat.add_mod_mod,
      Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < r + 4)] at hval
    omega
  · have h12 : (1 : Fin (r + 4)) + 1 = 1 := by
      have h2' : u + 1 = 1 + (u - 1) := eq_add_of_sub_eq h2
      have h2'' : u + (1 + 1) = u + 1 := by
        calc u + (1 + 1) = (u + 1) + 1 := (add_assoc u 1 1).symm
          _ = 1 + (u - 1) + 1 := by rw [h2']
          _ = 1 + ((u - 1) + 1) := add_assoc 1 (u - 1) 1
          _ = 1 + u := by rw [sub_add_cancel]
          _ = u + 1 := add_comm 1 u
      exact add_left_cancel h2''
    have hval := congrArg Fin.val h12
    simp only [Fin.val_add, Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < r + 4),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < r + 4)] at hval
    omega

private lemma cliqueHyperedgesFinset_cycleGraph_boxProd_pathGraph_subset {n m : ℕ}
    (hn : 3 ≤ n) (hm : 4 ≤ m) :
    (cycleGraph n □ pathGraph m).cliqueHyperedgesFinset ⊆
      (cycleGraph n □ cycleGraph m).cliqueHyperedgesFinset :=
  cliqueHyperedgesFinset_boxProd_subset_of_le pathGraph_le_cycleGraph
    (not_isIsolated_cycleGraph hn) (not_isIsolated_pathGraph (by omega))
    (cliqueFree_three_cycleGraph hm)

/-- **Alice-start cylinder-to-torus threshold monotonicity**: for all $n \ge 3$ and $m \ge 4$,
$$a_1(C_n \mathbin{\square} P_m) \le a_1(C_n \mathbin{\square} C_m).$$ -/
theorem mctAliceThreshold_cycleGraph_boxProd_pathGraph_le {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) :
    mctAliceThreshold (cycleGraph n □ pathGraph m) 1 ≤
      mctAliceThreshold (cycleGraph n □ cycleGraph m) 1 :=
  mctAliceThreshold_le_of_cliqueHyperedges_subset
    (cliqueHyperedgesFinset_cycleGraph_boxProd_pathGraph_subset hn hm) le_rfl

/-- **Bob-start cylinder-to-torus threshold monotonicity**: for all $n \ge 3$ and $m \ge 4$,
$$a_1'(C_n \mathbin{\square} P_m) \le a_1'(C_n \mathbin{\square} C_m).$$ -/
theorem mctBobStartThreshold_cycleGraph_boxProd_pathGraph_le {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) :
    mctBobStartThreshold (cycleGraph n □ pathGraph m) 1 ≤
      mctBobStartThreshold (cycleGraph n □ cycleGraph m) 1 :=
  mctBobStartThreshold_le_of_cliqueHyperedges_subset
    (cliqueHyperedgesFinset_cycleGraph_boxProd_pathGraph_subset hn hm)
    (not_isIsolated_cycleGraph_boxProd hn)

private lemma cliqueHyperedgesFinset_cycleGraph_three :
    (cycleGraph 3).cliqueHyperedgesFinset = {{0, 1, 2}} := by
  rw [cycleGraph_three_eq_top]
  exact cliqueHyperedgesFinset_top_fin_three

private lemma row_pair_mem_cliqueHyperedgesFinset_pathGraph {m : ℕ} (hm : 2 ≤ m) (i : Fin 3)
    {j₁ j₂ : Fin m} (hadj : (pathGraph m).Adj j₁ j₂) :
    ({(i, j₁), (i, j₂)} : Finset (Fin 3 × Fin m)) ∈
      (cycleGraph 3 □ pathGraph m).cliqueHyperedgesFinset := by
  have hd : ({j₁, j₂} : Finset (Fin m)) ∈ (pathGraph m).cliqueHyperedgesFinset :=
    (mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three (cliqueFree_three_pathGraph m)
      (not_isIsolated_pathGraph hm)).mpr ⟨j₁, j₂, hadj.ne, hadj, rfl⟩
  rw [cliqueHyperedgesFinset_boxProd (not_isIsolated_cycleGraph (by omega))
    (not_isIsolated_pathGraph hm)]
  refine Or.inr ⟨i, {j₁, j₂}, hd, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map]
  exact ⟨by rintro (rfl | rfl); exacts [⟨j₁, Or.inl rfl, rfl⟩, ⟨j₂, Or.inr rfl, rfl⟩],
    by rintro ⟨j, rfl | rfl, rfl⟩; exacts [Or.inl rfl, Or.inr rfl]⟩

private lemma col_triangle_mem_cliqueHyperedgesFinset_pathGraph {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    ({(0, j), (1, j), (2, j)} : Finset (Fin 3 × Fin m)) ∈
      (cycleGraph 3 □ pathGraph m).cliqueHyperedgesFinset := by
  have hc : ({0, 1, 2} : Finset (Fin 3)) ∈ (cycleGraph 3).cliqueHyperedgesFinset := by
    rw [cliqueHyperedgesFinset_cycleGraph_three]; simp
  rw [cliqueHyperedgesFinset_boxProd (not_isIsolated_cycleGraph (by omega))
    (not_isIsolated_pathGraph hm)]
  refine Or.inl ⟨{0, 1, 2}, hc, j, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map]
  refine ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, Or.inl rfl, rfl⟩,
    ⟨1, Or.inr (Or.inl rfl), rfl⟩, ⟨2, Or.inr (Or.inr rfl), rfl⟩], ?_⟩
  rintro ⟨i, rfl | rfl | rfl, rfl⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

private lemma card_sdiff_fin_three_prod_ge {m k : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : S.card + k ≤ 3 * m) : k ≤ (Finset.univ \ S).card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  omega

end MonotonicityAndCliques

/-! ### 2. Degree Upper Bounds and Residual Pairing on $C_3 \mathbin{\square} P_m$ -/

section UpperBounds

private lemma mctThresholds_cycleGraph_three_boxProd_pathGraph_two_le_two :
    mctAliceThreshold (cycleGraph 3 □ pathGraph 2) 1 ≤ 2 ∧
      mctBobStartThreshold (cycleGraph 3 □ pathGraph 2) 1 ≤ 2 := by
  have hb := mctAliceThreshold_le_mctBobStartThreshold_le_of_clique_degree_le
    (not_isIsolated_cycleGraph_boxProd_pathGraph (n := 3) (m := 2) (by omega)) (k := 2) fun x ↦ by
      rw [card_filter_cliqueHyperedgesFinset_boxProd (not_isIsolated_cycleGraph (by omega))
        (not_isIsolated_pathGraph (by omega))]
      have h1 : ((cycleGraph 3).cliqueHyperedgesFinset.filter (x.1 ∈ ·)).card ≤ 1 := by
        rw [cliqueHyperedgesFinset_cycleGraph_three]
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      have h2 : ((pathGraph 2).cliqueHyperedgesFinset.filter (x.2 ∈ ·)).card = 1 := by
        rw [card_filter_cliqueHyperedgesFinset_of_cliqueFree_three (cliqueFree_three_pathGraph 2)
          (not_isIsolated_pathGraph (by omega)), degree_pathGraph_two]
      omega
  exact ⟨hb.1.trans hb.2, hb.2⟩

private lemma mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph_le_three {m : ℕ}
    (hm : 2 ≤ m) : mctBobStartThreshold (cycleGraph 3 □ pathGraph m) 1 ≤ 3 := by
  let _ : Nonempty (Fin 3 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
  refine (mctAliceThreshold_le_mctBobStartThreshold_le_of_clique_degree_le
    (not_isIsolated_cycleGraph_boxProd_pathGraph (by omega)) fun x ↦ ?_).2
  rw [card_filter_cliqueHyperedgesFinset_boxProd (not_isIsolated_cycleGraph (by omega))
    (not_isIsolated_pathGraph hm)]
  have h1 : ((cycleGraph 3).cliqueHyperedgesFinset.filter (x.1 ∈ ·)).card ≤ 1 := by
    rw [cliqueHyperedgesFinset_cycleGraph_three]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have h2 : ((pathGraph m).cliqueHyperedgesFinset.filter (x.2 ∈ ·)).card ≤ 2 := by
    rw [card_filter_cliqueHyperedgesFinset_of_cliqueFree_three (cliqueFree_three_pathGraph m)
      (not_isIsolated_pathGraph hm)]
    exact degree_pathGraph_le_two x.2
  omega

private lemma mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_four_le_two :
    mctAliceThreshold (cycleGraph 3 □ pathGraph 4) 1 ≤ 2 :=
  (mctAliceThreshold_cycleGraph_boxProd_pathGraph_le (n := 3) (m := 4) le_rfl le_rfl).trans_eq
    mctAliceThreshold_cycleGraph_three_boxProd_cycleGraph_four

private lemma mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_le_three_of_six_le {m : ℕ}
    (hm : 6 ≤ m) : mctAliceThreshold (cycleGraph 3 □ pathGraph m) 1 ≤ 3 := by
  have hle := mctAliceThreshold_cycleGraph_boxProd_pathGraph_le (n := 3) (m := m) le_rfl (by omega)
  have heq : mctAliceThreshold (cycleGraph 3 □ cycleGraph m) 1 = 3 := by
    rw [mctAliceThreshold_cycleGraph_boxProd_cycleGraph le_rfl (by omega)]
    split_ifs <;> omega
  exact hle.trans_eq heq

private lemma turnBreakerWinsFrom_of_residual_aux {V : Type*} [Fintype V] [DecidableEq V]
    {p q : ℕ} {ℱ : Finset (Finset V)} {M₀ B₀ : Finset V} {turn₀ : Bool} {M₀' B₀' : Finset V}
    (hW : Combinatorics.TurnBreakerWinsFrom p q
      (((ℱ.filter (Disjoint · B₀)).image (· \ M₀) : Finset (Finset V)) : Set (Finset V))
      turn₀ M₀' B₀') :
    ∀ B' : Finset V, B₀' = M₀ ∪ B' → B₀ ⊆ B' → Disjoint (M₀ ∪ M₀') B' →
      Combinatorics.TurnBreakerWinsFrom p q (ℱ : Set (Finset V)) turn₀ (M₀ ∪ M₀') B' := by
  induction hW with
  | @terminal _ M₁ B₁ hEnd hLose =>
    intro B' hB₁ hB₀ hDisj
    have hUnion : (M₀ ∪ M₁) ∪ B' = M₁ ∪ B₁ := by
      rw [hB₁]; ext x; simp only [Finset.mem_union]; tauto
    refine Combinatorics.TurnBreakerWinsFrom.terminal (by rwa [hUnion]) fun S hS hSM ↦ ?_
    by_cases hSB₀ : Disjoint S B₀
    · refine hLose (S \ M₀)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hS, hSB₀⟩)))
        fun x hx ↦ ?_
      obtain ⟨hxS, hxNotM₀⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (hSM hxS)).resolve_left hxNotM₀
    · obtain ⟨x, hxS, hxB₀⟩ := Finset.not_disjoint_iff.mp hSB₀
      exact Finset.disjoint_left.mp hDisj (hSM hxS) (hB₀ hxB₀)
  | @makerStep M₁ B₁ hp hq hNe _ ih =>
    intro B' hB₁ hB₀ hDisj
    have hUnion : (M₀ ∪ M₁) ∪ B' = M₁ ∪ B₁ := by
      rw [hB₁]; ext x; simp only [Finset.mem_union]; tauto
    refine Combinatorics.TurnBreakerWinsFrom.makerStep hp hq (by rwa [hUnion])
      fun Q hQSub hQCard ↦ ?_
    rw [Finset.union_assoc]
    refine ih Q (by rwa [← hUnion]) (by rwa [← hUnion]) B' hB₁ hB₀ ?_
    rw [← Finset.union_assoc]
    refine Finset.disjoint_union_left.mpr ⟨hDisj, Finset.disjoint_left.mpr fun x hxQ hxB' ↦ ?_⟩
    exact (Finset.mem_sdiff.mp (hQSub hxQ)).2 (Finset.mem_union_right _ hxB')
  | @breakerStep M₁ B₁ Q hp hq hNe hQSub hQCard _ ih =>
    intro B' hB₁ hB₀ hDisj
    have hUnion : (M₀ ∪ M₁) ∪ B' = M₁ ∪ B₁ := by
      rw [hB₁]; ext x; simp only [Finset.mem_union]; tauto
    refine Combinatorics.TurnBreakerWinsFrom.breakerStep (Q := Q) hp hq (by rwa [hUnion])
      (by rwa [hUnion]) (by rwa [hUnion]) ?_
    refine ih (B' ∪ Q) (by rw [hB₁, Finset.union_assoc]) (hB₀.trans Finset.subset_union_left)
      (Finset.disjoint_union_right.mpr ⟨hDisj, Finset.disjoint_left.mpr fun x hxM hxQ ↦ ?_⟩)
    have hxU : x ∉ M₁ ∪ B₁ := (Finset.mem_sdiff.mp (hQSub hxQ)).2
    rw [← hUnion] at hxU
    exact hxU (Finset.mem_union_left _ hxM)

private lemma sdiff_inter_sdiff_eq {V : Type*} [Fintype V] [DecidableEq V]
    (e M B : Finset V) :
    (e \ M) ∩ (Finset.univ \ (∅ ∪ (M ∪ B))) = e ∩ (Finset.univ \ (M ∪ B)) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
    Finset.notMem_empty, false_or, true_and]
  tauto

private lemma turnBreakerWinsFrom_one_of_two_le_unclaimed {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 1 ≤ q) {ℱ : Finset (Finset V)} {turn : Bool} {M B : Finset V}
    (hDisj : Disjoint M B)
    (hCard : ∀ e ∈ ℱ, Disjoint e B → 2 ≤ (e ∩ (Finset.univ \ (M ∪ B))).card)
    (hDeg : ∀ v ∈ Finset.univ \ (M ∪ B), (ℱ.filter fun e ↦ Disjoint e B ∧ v ∈ e).card ≤ q) :
    Combinatorics.TurnBreakerWinsFrom 1 q (ℱ : Set (Finset V)) turn M B := by
  have hWin0 : Combinatorics.TurnBreakerWinsFrom 1 q
      ((((ℱ.filter (Disjoint · B)).image (· \ M)) : Finset (Finset V)) : Set (Finset V))
      turn ∅ (M ∪ B) := by
    refine Combinatorics.turnBreakerWinsFrom_one_of_two_le_card hq (Finset.disjoint_empty_left _)
      (fun _ _ hx ↦ by simp at hx)
      (fun e' he' _ ↦ by
        obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp he'
        obtain ⟨heℱ, heB⟩ := Finset.mem_filter.mp heF
        rw [sdiff_inter_sdiff_eq]
        exact hCard e heℱ heB)
      fun v hv ↦ ?_
    rw [Finset.empty_union] at hv
    have hSubImg :
        ((ℱ.filter (Disjoint · B)).image (· \ M)).filter
            (fun e' ↦ Disjoint e' (M ∪ B) ∧ v ∈ e') ⊆
          (ℱ.filter fun e ↦ Disjoint e B ∧ v ∈ e).image (· \ M) := by
      intro e' he'
      obtain ⟨he'Img, _, hve'⟩ := Finset.mem_filter.mp he'
      obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp he'Img
      obtain ⟨heℱ, heB⟩ := Finset.mem_filter.mp heF
      exact Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨heℱ, heB, (Finset.mem_sdiff.mp hve').1⟩)
    exact ((Finset.card_le_card hSubImg).trans Finset.card_image_le).trans (hDeg v hv)
  simpa using turnBreakerWinsFrom_of_residual_aux
    hWin0 B rfl Finset.Subset.rfl (by simpa using hDisj)

private def checkUnclaimedTwoDegState {V : Type*} [Fintype V] [DecidableEq V]
    (ℱ : Finset (Finset V)) (M B : Finset V) : Bool :=
  (ℱ.filter fun e ↦
    (e ∩ B).card.beq 0 && !decide (2 ≤ (e ∩ (Finset.univ \ (M ∪ B))).card)).card.beq 0 &&
  ((Finset.univ \ (M ∪ B)).filter fun v ↦
    !decide ((ℱ.filter fun e ↦ (e ∩ B).card.beq 0 && decide (v ∈ e)).card ≤ 2)).card.beq 0

private lemma checkUnclaimedTwoDegState_spec {V : Type*} [Fintype V] [DecidableEq V]
    {ℱ : Finset (Finset V)} {M B : Finset V} (hDisj : Disjoint M B)
    (hCheck : checkUnclaimedTwoDegState ℱ M B = true) :
    Combinatorics.TurnBreakerWinsFrom 1 2 (ℱ : Set (Finset V)) true M B := by
  simp only [checkUnclaimedTwoDegState, Bool.and_eq_true, Nat.beq_eq, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Bool.not_eq_true'] at hCheck
  rcases hCheck with ⟨hTwo, hDeg⟩
  refine turnBreakerWinsFrom_one_of_two_le_unclaimed (by omega) hDisj
    (fun e he heB ↦ by
      by_contra hlt
      refine @hTwo e he ⟨?_, ?_⟩
      · simp [Finset.disjoint_iff_inter_eq_empty.mp heB]
      · simp [hlt])
    fun v hv ↦ ?_
  have hvLe : (ℱ.filter fun e ↦ e ∩ B = ∅ ∧ decide (v ∈ e) = true).card ≤ 2 := by
    by_contra hlt
    exact @hDeg v hv (decide_eq_false hlt)
  refine (Finset.card_le_card fun e he ↦ ?_).trans hvLe
  obtain ⟨heℱ, heB, hve⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨heℱ, ?_⟩
  simp [Finset.disjoint_iff_inter_eq_empty.mp heB, hve]

end UpperBounds

/-! ### 3. Explicit Alice Strategies for $m = 3$ and $m = 5$ -/

section SmallCasesThreeAndFive

private def cylThreeThreeCliques : Finset (Finset (Fin 3 × Fin 3)) :=
  { {(0, 0), (1, 0), (2, 0)}, {(0, 1), (1, 1), (2, 1)}, {(0, 2), (1, 2), (2, 2)},
    {(0, 0), (0, 1)}, {(0, 1), (0, 2)},
    {(1, 0), (1, 1)}, {(1, 1), (1, 2)},
    {(2, 0), (2, 1)}, {(2, 1), (2, 2)} }

private lemma cliqueHyperedgesFinset_cycleGraph_three_boxProd_pathGraph_three :
    (cycleGraph 3 □ pathGraph 3).cliqueHyperedgesFinset = cylThreeThreeCliques := by
  refine Finset.Subset.antisymm (fun K hK ↦ ?_) (fun K hK ↦ ?_)
  · rw [cliqueHyperedgesFinset_boxProd (not_isIsolated_cycleGraph (by omega))
      (not_isIsolated_pathGraph (by omega)),
      cliqueHyperedgesFinset_cycleGraph_three, cliqueHyperedgesFinset_pathGraph_three] at hK
    simp only [Finset.mem_singleton, exists_eq_left] at hK
    rcases hK with ⟨h, rfl⟩ | ⟨g, hd, hhd, rfl⟩
    · fin_cases h <;> decide
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hhd
      fin_cases g <;> rcases hhd with rfl | rfl <;> decide
  · simp only [cylThreeThreeCliques, Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact col_triangle_mem_cliqueHyperedgesFinset_pathGraph (by omega) 0
    · exact col_triangle_mem_cliqueHyperedgesFinset_pathGraph (by omega) 1
    · exact col_triangle_mem_cliqueHyperedgesFinset_pathGraph (by omega) 2
    all_goals exact row_pair_mem_cliqueHyperedgesFinset_pathGraph (by omega) _ (by decide)

private def cylThreeThreeReply (b : Fin 3 × Fin 3) : Finset (Fin 3 × Fin 3) :=
  if b = (1, 2) then {(1, 1), (2, 2)}
  else if b = (2, 1) then {(2, 0), (2, 2)}
  else {(1, 2), (2, 1)}

private def checkCylThreeThreeReply (b : Fin 3 × Fin 3) : Bool :=
  let Q₁ : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 0)}
  let U₁ : Finset (Fin 3 × Fin 3) := Finset.univ \ ({b} ∪ Q₁)
  let Q₂ : Finset (Fin 3 × Fin 3) := cylThreeThreeReply b
  let B₁ : Finset (Fin 3 × Fin 3) := Q₁ ∪ Q₂
  decide (0 < U₁.card) &&
  decide (Q₂ ⊆ U₁) &&
  decide (Q₂.card = min 2 U₁.card) &&
  decide (b ∉ B₁) &&
  checkUnclaimedTwoDegState cylThreeThreeCliques {b} B₁

private lemma checkCylThreeThreeReply_true (b : Fin 3 × Fin 3)
    (hb : b ∉ ({(0, 1), (1, 0)} : Finset (Fin 3 × Fin 3))) :
    checkCylThreeThreeReply b = true := by
  fin_cases b <;> simp at hb <;> decide

private lemma mctAliceWins_cycleGraph_three_boxProd_pathGraph_three_two_one :
    mctAliceWins (cycleGraph 3 □ pathGraph 3) 2 1 true := by
  rw [mctAliceWins_iff_breakerWins, Bool.not_true, Combinatorics.turnBreakerWins_def,
    cliqueHyperedgesFinset_cycleGraph_three_boxProd_pathGraph_three]
  refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos (by omega) (by decide)
    (Q := {(0, 1), (1, 0)}) (by decide) (by decide) ?_
  rw [Finset.empty_union]
  refine Combinatorics.TurnBreakerWinsFrom.makerStep one_pos (by omega) (by decide)
    fun M₁ hM₁Sub hM₁Card ↦ ?_
  rw [Finset.empty_union] at hM₁Sub hM₁Card ⊢
  have hM₁_eq : M₁.card = 1 := by
    have hmin : min 1 (Finset.univ \ ({(0, 1), (1, 0)} : Finset (Fin 3 × Fin 3))).card = 1 := by
      decide
    rw [hM₁Card, hmin]
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hM₁_eq
  have hbNot : b ∉ ({(0, 1), (1, 0)} : Finset (Fin 3 × Fin 3)) :=
    (Finset.mem_sdiff.mp (hM₁Sub (Finset.mem_singleton_self b))).2
  have hR := checkCylThreeThreeReply_true b hbNot
  simp only [checkCylThreeThreeReply, Bool.and_eq_true, decide_eq_true_eq] at hR
  rcases hR with ⟨⟨⟨⟨hPos, hSub⟩, hCard⟩, hbNotB₁⟩, hState⟩
  refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos (by omega)
    (Finset.card_pos.mp hPos) hSub hCard ?_
  exact checkUnclaimedTwoDegState_spec (Finset.disjoint_singleton_left.mpr hbNotB₁) hState

private lemma mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_three_le_two :
    mctAliceThreshold (cycleGraph 3 □ pathGraph 3) 1 ≤ 2 :=
  (mctAliceWins_iff_le_mctAliceThreshold (by omega) le_rfl _).mp
    mctAliceWins_cycleGraph_three_boxProd_pathGraph_three_two_one

private lemma cliqueHyperedgesFinset_pathGraph_five :
    (pathGraph 5).cliqueHyperedgesFinset = {{0, 1}, {1, 2}, {2, 3}, {3, 4}} := by
  have hdec : ∀ s : Finset (Fin 5),
      (∃ u v : Fin 5, u ≠ v ∧ (pathGraph 5).Adj u v ∧ s = {u, v}) ↔
        s ∈ ({{0, 1}, {1, 2}, {2, 3}, {3, 4}} : Finset (Finset (Fin 5))) := by decide
  ext s
  rw [mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three (cliqueFree_three_pathGraph 5)
    (not_isIsolated_pathGraph (by omega))]
  exact hdec s

private def cylThreeFiveCliques : Finset (Finset (Fin 3 × Fin 5)) :=
  { {(0, 0), (1, 0), (2, 0)}, {(0, 1), (1, 1), (2, 1)}, {(0, 2), (1, 2), (2, 2)},
    {(0, 3), (1, 3), (2, 3)}, {(0, 4), (1, 4), (2, 4)},
    {(0, 0), (0, 1)}, {(0, 1), (0, 2)}, {(0, 2), (0, 3)}, {(0, 3), (0, 4)},
    {(1, 0), (1, 1)}, {(1, 1), (1, 2)}, {(1, 2), (1, 3)}, {(1, 3), (1, 4)},
    {(2, 0), (2, 1)}, {(2, 1), (2, 2)}, {(2, 2), (2, 3)}, {(2, 3), (2, 4)} }

private lemma cliqueHyperedgesFinset_cycleGraph_three_boxProd_pathGraph_five :
    (cycleGraph 3 □ pathGraph 5).cliqueHyperedgesFinset = cylThreeFiveCliques := by
  refine Finset.Subset.antisymm (fun K hK ↦ ?_) (fun K hK ↦ ?_)
  · rw [cliqueHyperedgesFinset_boxProd (not_isIsolated_cycleGraph (by omega))
      (not_isIsolated_pathGraph (by omega)),
      cliqueHyperedgesFinset_cycleGraph_three, cliqueHyperedgesFinset_pathGraph_five] at hK
    simp only [Finset.mem_singleton, exists_eq_left] at hK
    rcases hK with ⟨h, rfl⟩ | ⟨g, hd, hhd, rfl⟩
    · fin_cases h <;> decide
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hhd
      fin_cases g <;> rcases hhd with rfl | rfl | rfl | rfl <;> decide
  · simp only [cylThreeFiveCliques, Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact col_triangle_mem_cliqueHyperedgesFinset_pathGraph (by omega) 0
    · exact col_triangle_mem_cliqueHyperedgesFinset_pathGraph (by omega) 1
    · exact col_triangle_mem_cliqueHyperedgesFinset_pathGraph (by omega) 2
    · exact col_triangle_mem_cliqueHyperedgesFinset_pathGraph (by omega) 3
    · exact col_triangle_mem_cliqueHyperedgesFinset_pathGraph (by omega) 4
    all_goals exact row_pair_mem_cliqueHyperedgesFinset_pathGraph (by omega) _ (by decide)

private def cylThreeFiveReply (b : Fin 3 × Fin 5) : Finset (Fin 3 × Fin 5) :=
  if b = (2, 2) then {(2, 1), (2, 3)}
  else if b = (0, 1) then {(0, 0), (0, 2)}
  else if b = (1, 3) then {(1, 2), (1, 4)}
  else if b = (2, 1) then {(2, 0), (2, 2)}
  else if b = (2, 3) then {(2, 2), (2, 4)}
  else if b = (0, 2) then {(0, 1), (1, 2)}
  else if b = (0, 0) then {(0, 1), (2, 2)}
  else if b = (0, 4) then {(1, 4), (2, 2)}
  else if b = (1, 0) then {(2, 0), (2, 2)}
  else if b = (1, 2) then {(1, 3), (2, 2)}
  else if b = (1, 4) then {(1, 3), (2, 2)}
  else if b = (2, 0) then {(2, 1), (2, 2)}
  else {(2, 3), (2, 2)}

private def checkCylThreeFiveReply (b : Fin 3 × Fin 5) : Bool :=
  let Q₁ : Finset (Fin 3 × Fin 5) := {(0, 3), (1, 1)}
  let U₁ : Finset (Fin 3 × Fin 5) := Finset.univ \ ({b} ∪ Q₁)
  let Q₂ : Finset (Fin 3 × Fin 5) := cylThreeFiveReply b
  let B₁ : Finset (Fin 3 × Fin 5) := Q₁ ∪ Q₂
  decide (0 < U₁.card) &&
  decide (Q₂ ⊆ U₁) &&
  decide (Q₂.card = min 2 U₁.card) &&
  decide (b ∉ B₁) &&
  checkUnclaimedTwoDegState cylThreeFiveCliques {b} B₁

private lemma checkCylThreeFiveReply_true (b : Fin 3 × Fin 5)
    (hb : b ∉ ({(0, 3), (1, 1)} : Finset (Fin 3 × Fin 5))) :
    checkCylThreeFiveReply b = true := by
  fin_cases b <;> simp at hb <;> decide

private lemma mctAliceWins_cycleGraph_three_boxProd_pathGraph_five_two_one :
    mctAliceWins (cycleGraph 3 □ pathGraph 5) 2 1 true := by
  rw [mctAliceWins_iff_breakerWins, Bool.not_true, Combinatorics.turnBreakerWins_def,
    cliqueHyperedgesFinset_cycleGraph_three_boxProd_pathGraph_five]
  refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos (by omega) (by decide)
    (Q := {(0, 3), (1, 1)}) (by decide) (by decide) ?_
  rw [Finset.empty_union]
  refine Combinatorics.TurnBreakerWinsFrom.makerStep one_pos (by omega) (by decide)
    fun M₁ hM₁Sub hM₁Card ↦ ?_
  rw [Finset.empty_union] at hM₁Sub hM₁Card ⊢
  have hM₁_eq : M₁.card = 1 := by
    have hmin : min 1 (Finset.univ \ ({(0, 3), (1, 1)} : Finset (Fin 3 × Fin 5))).card = 1 := by
      decide
    rw [hM₁Card, hmin]
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hM₁_eq
  have hbNot : b ∉ ({(0, 3), (1, 1)} : Finset (Fin 3 × Fin 5)) :=
    (Finset.mem_sdiff.mp (hM₁Sub (Finset.mem_singleton_self b))).2
  have hR := checkCylThreeFiveReply_true b hbNot
  simp only [checkCylThreeFiveReply, Bool.and_eq_true, decide_eq_true_eq] at hR
  rcases hR with ⟨⟨⟨⟨hPos, hSub⟩, hCard⟩, hbNotB₁⟩, hState⟩
  refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos (by omega)
    (Finset.card_pos.mp hPos) hSub hCard ?_
  exact checkUnclaimedTwoDegState_spec (Finset.disjoint_singleton_left.mpr hbNotB₁) hState

private lemma mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_five_le_two :
    mctAliceThreshold (cycleGraph 3 □ pathGraph 5) 1 ≤ 2 :=
  (mctAliceWins_iff_le_mctAliceThreshold (by omega) le_rfl _).mp
    mctAliceWins_cycleGraph_three_boxProd_pathGraph_five_two_one

end SmallCasesThreeAndFive

/-! ### 4. Bob's Lower-Bound Strategies on $C_3 \mathbin{\square} P_m$ -/

section LowerBounds

private lemma fin_three_succ_facts (i : Fin 3) :
    i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 ∧
      ({0, 1, 2} : Finset (Fin 3)) = {i, i + 1, i + 2} := by
  fin_cases i <;> decide

private lemma mctBobWins_cycleGraph_three_boxProd_pathGraph_one_one_true {m : ℕ} (hm : 2 ≤ m) :
    mctBobWins (cycleGraph 3 □ pathGraph m) 1 1 true := by
  classical
  rw [mctBobWins_iff_makerWins, Bool.not_true, Combinatorics.turnMakerWins_def]
  let c0 : Fin m := ⟨0, by omega⟩
  let c1 : Fin m := ⟨1, by omega⟩
  have hc01 : c0 ≠ c1 := by simp [Fin.ext_iff, c0, c1]
  have hadj01 : (pathGraph m).Adj c0 c1 := pathGraph_adj.mpr (by simp [c0, c1])
  have hU0 := card_sdiff_fin_three_prod_ge (m := m) (k := 1) (S := ∅ ∪ ∅) (by simp; omega)
  refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos one_pos (Finset.card_pos.mp hU0)
    fun A₁ _ hA₁Card ↦ ?_
  rw [Finset.empty_union]
  obtain ⟨⟨i, j⟩, rfl⟩ := Finset.card_eq_one.mp (hA₁Card.trans (Nat.min_eq_left hU0))
  obtain ⟨hi01, hi02, hi12, hTri⟩ := fin_three_succ_facts i
  let i' : Fin 3 := i + 1
  let i'' : Fin 3 := i + 2
  let j' : Fin m := if j = c0 then c1 else c0
  let j'' : Fin m := if j = c0 then c0 else c1
  have hj'_ne_j : j' ≠ j := by
    dsimp [j']; split_ifs with h
    · exact h ▸ hc01.symm
    · exact Ne.symm h
  have hj'_ne_j'' : j' ≠ j'' := by
    dsimp [j', j'']; split_ifs <;> [exact hc01.symm; exact hc01]
  have hadj_j' : (pathGraph m).Adj j' j'' := by
    dsimp [j', j'']; split_ifs <;> [exact hadj01.symm; exact hadj01]
  have hy_U : (i', j') ∈ Finset.univ \ ((∅ : Finset (Fin 3 × Fin m)) ∪ {(i, j)}) := by
    simp [i', hi01.symm]
  refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos one_pos ⟨(i', j'), hy_U⟩
    (Q := {(i', j')}) (Finset.singleton_subset_iff.mpr hy_U)
    (by rw [Finset.card_singleton,
      Nat.min_eq_left (Finset.Nonempty.card_pos ⟨(i', j'), hy_U⟩)]) ?_
  rw [Finset.empty_union]
  have hU2 := card_sdiff_fin_three_prod_ge (m := m) (k := 1)
    (S := ({(i', j')} : Finset (Fin 3 × Fin m)) ∪ {(i, j)})
    (by
      have h := Finset.card_union_le ({(i', j')} : Finset (Fin 3 × Fin m)) {(i, j)}
      simp only [Finset.card_singleton] at h
      omega)
  refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos one_pos (Finset.card_pos.mp hU2)
    fun A₂ _ hA₂Card ↦ ?_
  obtain ⟨a₂, rfl⟩ := Finset.card_eq_one.mp (hA₂Card.trans (Nat.min_eq_left hU2))
  by_cases ha₂ : a₂ = (i', j'')
  · subst ha₂
    have hz_U :
        (i'', j') ∈ Finset.univ \ (({(i', j')} : Finset _) ∪ ({(i, j)} ∪ {(i', j'')})) := by
      simp [i', i'', hi02.symm, hi12.symm]
    refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos one_pos ⟨(i'', j'), hz_U⟩
      (Q := {(i'', j')}) (Finset.singleton_subset_iff.mpr hz_U)
      (by rw [Finset.card_singleton,
        Nat.min_eq_left (Finset.Nonempty.card_pos ⟨(i'', j'), hz_U⟩)]) ?_
    have hU3 := card_sdiff_fin_three_prod_ge (m := m) (k := 1)
      (S := (({(i', j')} : Finset (Fin 3 × Fin m)) ∪ {(i'', j')}) ∪ ({(i, j)} ∪ {(i', j'')}))
      (by
        have h1 := Finset.card_union_le
          (({(i', j')} : Finset (Fin 3 × Fin m)) ∪ {(i'', j')}) ({(i, j)} ∪ {(i', j'')})
        have h2 := Finset.card_union_le ({(i', j')} : Finset (Fin 3 × Fin m)) {(i'', j')}
        have h3 := Finset.card_union_le ({(i, j)} : Finset (Fin 3 × Fin m)) {(i', j'')}
        simp only [Finset.card_singleton] at h2 h3
        omega)
    refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos one_pos (Finset.card_pos.mp hU3)
      fun A₃ _ hA₃Card ↦ ?_
    obtain ⟨a₃, rfl⟩ := Finset.card_eq_one.mp (hA₃Card.trans (Nat.min_eq_left hU3))
    by_cases ha₃ : a₃ = (i, j')
    · subst ha₃
      refine makerStep_of_mem one_pos (i'', j'')
        (by simp [i', i'', hi02.symm, hi12.symm, hj'_ne_j''.symm])
        (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset_pathGraph hm i'' hadj_j')) ?_
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hu ⊢
      tauto
    · refine makerStep_of_mem one_pos (i, j')
        (by simp [i', i'', hi01, hi02, hj'_ne_j, Ne.symm ha₃])
        (Finset.mem_coe.mpr (col_triangle_mem_cliqueHyperedgesFinset_pathGraph hm j')) ?_
      intro u hu
      have hu1 : u.1 ∈ ({0, 1, 2} : Finset (Fin 3)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl <;> simp
      have hu2 : u.2 = j' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> rfl
      rw [hTri] at hu1
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, i', i''] at hu1 ⊢
      rcases hu1 with h0 | h1 | h2
      · exact Or.inr (Prod.ext h0 hu2)
      · exact Or.inl (Or.inl (Prod.ext h1 hu2))
      · exact Or.inl (Or.inr (Prod.ext h2 hu2))
  · refine makerStep_of_mem one_pos (i', j'')
      (by simp [i', hi01.symm, hj'_ne_j''.symm, Ne.symm ha₂])
      (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset_pathGraph hm i' hadj_j')) ?_
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hu ⊢
    tauto

private lemma exists_pair_superset_of_card_le_two {α : Type*} [DecidableEq α] [Nonempty α]
    {s : Finset α} (hs : s.card ≤ 2) : ∃ x y : α, s ⊆ {x, y} := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]
    exact ⟨a₀, a₀, Finset.empty_subset _⟩
  · by_cases h1 : s.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨x, x, by simp⟩
    · have hs2 : s.card = 2 := by omega
      obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hs2
      exact ⟨x, y, Finset.Subset.rfl⟩

private lemma exists_good_interior_column_pathGraph {m : ℕ} (hm : 6 ≤ m)
    (A₁ : Finset (Fin 3 × Fin m)) (hA₁ : A₁.card ≤ 2) :
    ∃ (jL j jR : Fin m) (r_bad : Fin 3),
      (pathGraph m).Adj jL j ∧ (pathGraph m).Adj j jR ∧
      jL ≠ j ∧ jR ≠ j ∧ jL ≠ jR ∧
      (∀ i : Fin 3, (i, j) ∉ A₁) ∧
      ∀ i : Fin 3, i ≠ r_bad → (i, jL) ∉ A₁ ∧ (i, jR) ∉ A₁ := by
  let _ : Nonempty (Fin 3 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
  obtain ⟨x, y, hsub⟩ := exists_pair_superset_of_card_le_two hA₁
  have hpick :
      (x.2.val ≠ 1 ∧ y.2.val ≠ 1 ∧
        ¬ ((x.2.val = 0 ∨ x.2.val = 2) ∧ (y.2.val = 0 ∨ y.2.val = 2))) ∨
      (x.2.val ≠ 4 ∧ y.2.val ≠ 4 ∧
        ¬ ((x.2.val = 3 ∨ x.2.val = 5) ∧ (y.2.val = 3 ∨ y.2.val = 5))) ∨
      (x.2.val ≠ 2 ∧ y.2.val ≠ 2 ∧
        ¬ ((x.2.val = 1 ∨ x.2.val = 3) ∧ (y.2.val = 1 ∨ y.2.val = 3))) := by
    omega
  have hbuild : ∀ (jv : ℕ), 1 ≤ jv → jv + 1 < m →
      x.2.val ≠ jv → y.2.val ≠ jv →
      ¬ ((x.2.val = jv - 1 ∨ x.2.val = jv + 1) ∧ (y.2.val = jv - 1 ∨ y.2.val = jv + 1)) →
      ∃ (jL j jR : Fin m) (r_bad : Fin 3),
        (pathGraph m).Adj jL j ∧ (pathGraph m).Adj j jR ∧
        jL ≠ j ∧ jR ≠ j ∧ jL ≠ jR ∧
        (∀ i : Fin 3, (i, j) ∉ A₁) ∧
        ∀ i : Fin 3, i ≠ r_bad → (i, jL) ∉ A₁ ∧ (i, jR) ∉ A₁ := by
    intro jv hj1 hj2 hxj hyj hnotboth
    let jL : Fin m := ⟨jv - 1, by omega⟩
    let j : Fin m := ⟨jv, by omega⟩
    let jR : Fin m := ⟨jv + 1, by omega⟩
    let r_bad : Fin 3 := if x.2.val = jv - 1 ∨ x.2.val = jv + 1 then x.1 else y.1
    refine ⟨jL, j, jR, r_bad,
      pathGraph_adj.mpr (by dsimp [jL, j]; omega),
      pathGraph_adj.mpr (by dsimp [j, jR]; omega),
      fun h ↦ by have := congrArg Fin.val h; dsimp [jL, j] at this; omega,
      fun h ↦ by have := congrArg Fin.val h; dsimp [jR, j] at this; omega,
      fun h ↦ by have := congrArg Fin.val h; dsimp [jL, jR] at this; omega,
      fun i hi ↦ ?_, fun i hi ↦ ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩⟩
    · rcases Finset.mem_insert.mp (hsub hi) with hEq | hEq
      · exact hxj (congrArg (fun z : Fin 3 × Fin m ↦ z.2.val) hEq).symm
      · rw [Finset.mem_singleton] at hEq
        exact hyj (congrArg (fun z : Fin 3 × Fin m ↦ z.2.val) hEq).symm
    · rcases Finset.mem_insert.mp (hsub hL) with hEq | hEq
      · have hx1 : i = x.1 := congrArg Prod.fst hEq
        have hx2 : x.2.val = jv - 1 := (congrArg (fun z : Fin 3 × Fin m ↦ z.2.val) hEq).symm
        have hr : r_bad = x.1 := ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hx2) h
        exact hi (hx1.trans hr.symm)
      · rw [Finset.mem_singleton] at hEq
        have hy1 : i = y.1 := congrArg Prod.fst hEq
        have hy2 : y.2.val = jv - 1 := (congrArg (fun z : Fin 3 × Fin m ↦ z.2.val) hEq).symm
        have hr : r_bad = y.1 :=
          ite_eq_right_iff.mpr fun hx ↦ absurd ⟨hx, Or.inl hy2⟩ hnotboth
        exact hi (hy1.trans hr.symm)
    · rcases Finset.mem_insert.mp (hsub hR) with hEq | hEq
      · have hx1 : i = x.1 := congrArg Prod.fst hEq
        have hx2 : x.2.val = jv + 1 := (congrArg (fun z : Fin 3 × Fin m ↦ z.2.val) hEq).symm
        have hr : r_bad = x.1 := ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hx2) h
        exact hi (hx1.trans hr.symm)
      · rw [Finset.mem_singleton] at hEq
        have hy1 : i = y.1 := congrArg Prod.fst hEq
        have hy2 : y.2.val = jv + 1 := (congrArg (fun z : Fin 3 × Fin m ↦ z.2.val) hEq).symm
        have hr : r_bad = y.1 :=
          ite_eq_right_iff.mpr fun hx ↦ absurd ⟨hx, Or.inr hy2⟩ hnotboth
        exact hi (hy1.trans hr.symm)
  rcases hpick with ⟨hx, hy, hn⟩ | ⟨hx, hy, hn⟩ | ⟨hx, hy, hn⟩
  · exact hbuild 1 le_rfl (by omega) hx hy hn
  · exact hbuild 4 (by omega) (by omega) hx hy hn
  · exact hbuild 2 (by omega) (by omega) hx hy hn

private lemma mctBobWins_cycleGraph_three_boxProd_pathGraph_two_one_true {m : ℕ} (hm : 6 ≤ m) :
    mctBobWins (cycleGraph 3 □ pathGraph m) 2 1 true := by
  classical
  rw [mctBobWins_iff_makerWins, Bool.not_true, Combinatorics.turnMakerWins_def]
  have hU0 := card_sdiff_fin_three_prod_ge (m := m) (k := 2) (S := ∅ ∪ ∅) (by simp; omega)
  refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos (by omega)
    (Finset.card_pos.mp (by omega)) fun A₁ _ hA₁Card ↦ ?_
  rw [Finset.empty_union]
  have hA₁_eq : A₁.card = 2 := by rw [hA₁Card, Nat.min_eq_left hU0]
  obtain ⟨jL, j, jR, r_bad, hadjL, hadjR, hjLj, hjRj, hjLjR, hjEmpty, hjAdj⟩ :=
    exists_good_interior_column_pathGraph hm A₁ hA₁_eq.le
  obtain ⟨hr01, hr02, hr12, hTri⟩ := fin_three_succ_facts r_bad
  let i₀ : Fin 3 := r_bad + 1
  let i₁ : Fin 3 := r_bad + 2
  have hi₀₁ : i₀ ≠ i₁ := hr12
  obtain ⟨hi₀L_A₁, hi₀R_A₁⟩ := hjAdj i₀ hr01.symm
  obtain ⟨hi₁L_A₁, hi₁R_A₁⟩ := hjAdj i₁ hr02.symm
  have hx0_U : (i₀, j) ∈ Finset.univ \ ((∅ : Finset (Fin 3 × Fin m)) ∪ A₁) := by
    simp [hjEmpty i₀]
  refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos (by omega) ⟨(i₀, j), hx0_U⟩
    (Q := {(i₀, j)}) (Finset.singleton_subset_iff.mpr hx0_U)
    (by rw [Finset.card_singleton,
      Nat.min_eq_left (Finset.Nonempty.card_pos ⟨(i₀, j), hx0_U⟩)]) ?_
  rw [Finset.empty_union]
  have hU2 := card_sdiff_fin_three_prod_ge (m := m) (k := 2)
    (S := ({(i₀, j)} : Finset (Fin 3 × Fin m)) ∪ A₁)
    (by
      have h := Finset.card_union_le ({(i₀, j)} : Finset (Fin 3 × Fin m)) A₁
      simp only [Finset.card_singleton, hA₁_eq] at h
      omega)
  refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos (by omega)
    (Finset.card_pos.mp (by omega)) fun A₂ _ hA₂Card ↦ ?_
  have hA₂_eq : A₂.card = 2 := by rw [hA₂Card, Nat.min_eq_left hU2]
  by_cases hz0L : (i₀, jL) ∈ A₂
  · by_cases hz0R : (i₀, jR) ∈ A₂
    · have hA₂_pair : A₂ = {(i₀, jL), (i₀, jR)} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hz0L (Finset.singleton_subset_iff.mpr hz0R))
          (by rw [Finset.card_pair (fun h ↦ hjLjR (congrArg Prod.snd h)), hA₂_eq])).symm
      have hx1_U :
          (i₁, j) ∈ Finset.univ \ (({(i₀, j)} : Finset (Fin 3 × Fin m)) ∪ (A₁ ∪ A₂)) := by
        simp [hA₂_pair, hjEmpty i₁, hi₀₁.symm]
      refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos (by omega) ⟨(i₁, j), hx1_U⟩
        (Q := {(i₁, j)}) (Finset.singleton_subset_iff.mpr hx1_U)
        (by rw [Finset.card_singleton,
          Nat.min_eq_left (Finset.Nonempty.card_pos ⟨(i₁, j), hx1_U⟩)]) ?_
      have hU3 := card_sdiff_fin_three_prod_ge (m := m) (k := 2)
        (S := (({(i₀, j)} : Finset (Fin 3 × Fin m)) ∪ {(i₁, j)}) ∪ (A₁ ∪ A₂))
        (by
          have h1 := Finset.card_union_le
            (({(i₀, j)} : Finset (Fin 3 × Fin m)) ∪ {(i₁, j)}) (A₁ ∪ A₂)
          have h2 := Finset.card_union_le ({(i₀, j)} : Finset (Fin 3 × Fin m)) {(i₁, j)}
          have h3 := Finset.card_union_le A₁ A₂
          simp only [Finset.card_singleton] at h2
          omega)
      refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos (by omega)
        (Finset.card_pos.mp (by omega)) fun A₃ _ hA₃Card ↦ ?_
      have hA₃_eq : A₃.card = 2 := by rw [hA₃Card, Nat.min_eq_left hU3]
      by_cases hz1L : (i₁, jL) ∈ A₃
      · by_cases hz1R : (i₁, jR) ∈ A₃
        · have hA₃_pair : A₃ = {(i₁, jL), (i₁, jR)} :=
            (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hz1L (Finset.singleton_subset_iff.mpr hz1R))
              (by rw [Finset.card_pair (fun h ↦ hjLjR (congrArg Prod.snd h)), hA₃_eq])).symm
          refine makerStep_of_mem (by omega) (r_bad, j)
            (by simp [hA₂_pair, hA₃_pair, hjEmpty r_bad, i₀, i₁, hr01, hr02])
            (Finset.mem_coe.mpr
              (col_triangle_mem_cliqueHyperedgesFinset_pathGraph (by omega) j)) ?_
          intro u hu
          have hu1 : u.1 ∈ ({0, 1, 2} : Finset (Fin 3)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            rcases hu with rfl | rfl | rfl <;> simp
          have hu2 : u.2 = j := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> rfl
          rw [hTri] at hu1
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, i₀, i₁] at hu1 ⊢
          rcases hu1 with h0 | h1 | h2
          · exact Or.inr (Prod.ext h0 hu2)
          · exact Or.inl (Or.inl (Prod.ext h1 hu2))
          · exact Or.inl (Or.inr (Prod.ext h2 hu2))
        · refine makerStep_of_mem (by omega) (i₁, jR)
            (by simp [hA₂_pair, hz1R, hi₁R_A₁, hi₀₁.symm, hjRj])
            (Finset.mem_coe.mpr
              (row_pair_mem_cliqueHyperedgesFinset_pathGraph (by omega) i₁ hadjR)) ?_
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hu ⊢; tauto
      · refine makerStep_of_mem (by omega) (i₁, jL)
          (by simp [hA₂_pair, hz1L, hi₁L_A₁, hi₀₁.symm, hjLj])
          (Finset.mem_coe.mpr
            (row_pair_mem_cliqueHyperedgesFinset_pathGraph (by omega) i₁ hadjL)) ?_
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hu ⊢; tauto
    · refine makerStep_of_mem (by omega) (i₀, jR)
        (by simp [hz0R, hi₀R_A₁, hjRj])
        (Finset.mem_coe.mpr
          (row_pair_mem_cliqueHyperedgesFinset_pathGraph (by omega) i₀ hadjR)) ?_
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hu ⊢; tauto
  · refine makerStep_of_mem (by omega) (i₀, jL)
      (by simp [hz0L, hi₀L_A₁, hjLj])
      (Finset.mem_coe.mpr
        (row_pair_mem_cliqueHyperedgesFinset_pathGraph (by omega) i₀ hadjL)) ?_
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hu ⊢; tauto

private lemma mctBobWins_cycleGraph_three_boxProd_pathGraph_two_one_false {m : ℕ} (hm : 3 ≤ m) :
    mctBobWins (cycleGraph 3 □ pathGraph m) 2 1 false := by
  classical
  rw [mctBobWins_iff_makerWins, Bool.not_false, Combinatorics.turnMakerWins_def]
  let c0 : Fin m := ⟨0, by omega⟩
  let c1 : Fin m := ⟨1, by omega⟩
  let c2 : Fin m := ⟨2, by omega⟩
  have hc01 : c0 ≠ c1 := by simp [Fin.ext_iff, c0, c1]
  have hc02 : c0 ≠ c2 := by simp [Fin.ext_iff, c0, c2]
  have hc12 : c1 ≠ c2 := by simp [Fin.ext_iff, c1, c2]
  have hadj01 : (pathGraph m).Adj c0 c1 := pathGraph_adj.mpr (by simp [c0, c1])
  have hadj12 : (pathGraph m).Adj c1 c2 := pathGraph_adj.mpr (by simp [c1, c2])
  let x01 : Fin 3 × Fin m := (0, c1)
  let x00 : Fin 3 × Fin m := (0, c0)
  let x02 : Fin 3 × Fin m := (0, c2)
  let x11 : Fin 3 × Fin m := (1, c1)
  let x21 : Fin 3 × Fin m := (2, c1)
  let x10 : Fin 3 × Fin m := (1, c0)
  let x12 : Fin 3 × Fin m := (1, c2)
  have hU0 : (Finset.univ \ ((∅ : Finset (Fin 3 × Fin m)) ∪ ∅)).Nonempty := ⟨x01, by simp⟩
  refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos (by omega) hU0
    (Q := {x01}) (by simp) (by rw [Finset.card_singleton, Nat.min_eq_left hU0.card_pos]) ?_
  rw [Finset.empty_union]
  have hU1 := card_sdiff_fin_three_prod_ge (m := m) (k := 2)
    (S := ({x01} : Finset (Fin 3 × Fin m)) ∪ ∅) (by simp; omega)
  refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos (by omega)
    (Finset.card_pos.mp (by omega)) fun A₁ _ hA₁Card ↦ ?_
  rw [Finset.empty_union]
  have hA₁_eq : A₁.card = 2 := by rw [hA₁Card, Nat.min_eq_left hU1]
  by_cases hx00 : x00 ∈ A₁
  · by_cases hx02 : x02 ∈ A₁
    · have hA₁_pair : A₁ = {x00, x02} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hx00 (Finset.singleton_subset_iff.mpr hx02))
          (by rw [Finset.card_pair (fun h ↦ hc02 (congrArg Prod.snd h)), hA₁_eq])).symm
      have hx11_U : x11 ∈ Finset.univ \ (({x01} : Finset (Fin 3 × Fin m)) ∪ A₁) := by
        simp [hA₁_pair, x11, x01, x00, x02]
      refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos (by omega) ⟨x11, hx11_U⟩
        (Q := {x11}) (Finset.singleton_subset_iff.mpr hx11_U)
        (by rw [Finset.card_singleton,
          Nat.min_eq_left (Finset.Nonempty.card_pos ⟨x11, hx11_U⟩)]) ?_
      have hU2 := card_sdiff_fin_three_prod_ge (m := m) (k := 2)
        (S := (({x01} : Finset (Fin 3 × Fin m)) ∪ {x11}) ∪ A₁)
        (by
          have h1 := Finset.card_union_le (({x01} : Finset (Fin 3 × Fin m)) ∪ {x11}) A₁
          have h2 := Finset.card_union_le ({x01} : Finset (Fin 3 × Fin m)) {x11}
          simp only [Finset.card_singleton] at h2
          omega)
      refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos (by omega)
        (Finset.card_pos.mp (by omega)) fun A₂ _ hA₂Card ↦ ?_
      have hA₂_eq : A₂.card = 2 := by rw [hA₂Card, Nat.min_eq_left hU2]
      have hy_not_all : x21 ∉ A₂ ∨ x10 ∉ A₂ ∨ x12 ∉ A₂ := by
        by_contra! hall
        rcases hall with ⟨h21, h10, h12⟩
        have h3sub : ({x21, x10, x12} : Finset (Fin 3 × Fin m)) ⊆ A₂ :=
          Finset.insert_subset h21
            (Finset.insert_subset h10 (Finset.singleton_subset_iff.mpr h12))
        have h3card : ({x21, x10, x12} : Finset (Fin 3 × Fin m)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [x10, x12, hc02]
          · simp [x21, x10, x12]
        have hle := Finset.card_le_card h3sub
        omega
      rcases hy_not_all with hx21 | hx10 | hx12
      · refine makerStep_of_mem (by omega) x21
          (by simp [hA₁_pair, hx21, x21, x01, x11, x00, x02])
          (Finset.mem_coe.mpr (col_triangle_mem_cliqueHyperedgesFinset_pathGraph (by omega) c1)) ?_
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
        tauto
      · refine makerStep_of_mem (by omega) x10
          (by simp [hA₁_pair, hx10, x10, x01, x11, x00, x02, hc01])
          (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset_pathGraph (by omega) 1 hadj01))
          ?_
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
        tauto
      · refine makerStep_of_mem (by omega) x12
          (by simp [hA₁_pair, hx12, x12, x01, x11, x00, x02, hc12.symm])
          (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset_pathGraph (by omega) 1 hadj12))
          ?_
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
        tauto
    · refine makerStep_of_mem (by omega) x02
        (by simp [hx02, x02, x01, hc12.symm])
        (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset_pathGraph (by omega) 0 hadj12)) ?_
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
      tauto
  · refine makerStep_of_mem (by omega) x00
      (by simp [hx00, x00, x01, hc01])
      (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset_pathGraph (by omega) 0 hadj01)) ?_
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
    tauto

end LowerBounds

/-! ### 5. Complete Classifications and Concrete Witnesses -/

section MainTheorems

/-- **Alice-start MCT threshold for triangular cylinder graphs**: for all $m \ge 2$,
$$a_1(C_3 \mathbin{\square} P_m) = \begin{cases}
  2, & 2 \le m \le 5, \\
  3, & m \ge 6.
\end{cases}$$ -/
theorem mctAliceThreshold_cycleGraph_three_boxProd_pathGraph {m : ℕ} (hm : 2 ≤ m) :
    mctAliceThreshold (cycleGraph 3 □ pathGraph m) 1 = if m ≤ 5 then 2 else 3 := by
  let _ : Nonempty (Fin 3 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
  split_ifs with hm5
  · have hgt : 1 < mctAliceThreshold (cycleGraph 3 □ pathGraph m) 1 :=
      (mctBobWins_iff_lt_mctAliceThreshold (a := 1) le_rfl le_rfl _).mp
        (mctBobWins_cycleGraph_three_boxProd_pathGraph_one_one_true hm)
    have hle : mctAliceThreshold (cycleGraph 3 □ pathGraph m) 1 ≤ 2 := by
      have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl
      · exact mctThresholds_cycleGraph_three_boxProd_pathGraph_two_le_two.1
      · exact mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_three_le_two
      · exact mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_four_le_two
      · exact mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_five_le_two
    omega
  · have hle := mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_le_three_of_six_le
      (m := m) (by omega)
    have hgt : 2 < mctAliceThreshold (cycleGraph 3 □ pathGraph m) 1 :=
      (mctBobWins_iff_lt_mctAliceThreshold (a := 2) (by omega) le_rfl _).mp
        (mctBobWins_cycleGraph_three_boxProd_pathGraph_two_one_true (by omega))
    omega

/-- **Bob-start MCT threshold for triangular cylinder graphs**: for all $m \ge 2$,
$$a_1'(C_3 \mathbin{\square} P_m) = \begin{cases}
  2, & m = 2, \\
  3, & m \ge 3.
\end{cases}$$ -/
theorem mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph {m : ℕ} (hm : 2 ≤ m) :
    mctBobStartThreshold (cycleGraph 3 □ pathGraph m) 1 = if m = 2 then 2 else 3 := by
  let _ : Nonempty (Fin 3 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
  split_ifs with hm2
  · subst hm2
    have hle := mctThresholds_cycleGraph_three_boxProd_pathGraph_two_le_two.2
    have hA : mctAliceThreshold (cycleGraph 3 □ pathGraph 2) 1 = 2 := by
      rw [mctAliceThreshold_cycleGraph_three_boxProd_pathGraph (m := 2) le_rfl]
      decide
    have hge : mctAliceThreshold (cycleGraph 3 □ pathGraph 2) 1 ≤
        mctBobStartThreshold (cycleGraph 3 □ pathGraph 2) 1 :=
      mctAliceThreshold_le_mctBobStartThreshold
        (not_isIsolated_cycleGraph_boxProd_pathGraph (n := 3) (m := 2) (by omega))
    omega
  · have hle := mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph_le_three hm
    have hgt : 2 < mctBobStartThreshold (cycleGraph 3 □ pathGraph m) 1 :=
      (mctBobWins_false_iff_lt_mctBobStartThreshold (a := 2) (by omega)
        (not_isIsolated_cycleGraph_boxProd_pathGraph (by omega))).mp
        (mctBobWins_cycleGraph_three_boxProd_pathGraph_two_one_false (by omega))
    omega

/-- Concrete witness for `(3, 2)`: `a₁(C₃ □ P₂) = 2`. -/
theorem mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_two :
    mctAliceThreshold (cycleGraph 3 □ pathGraph 2) 1 = 2 :=
  mctAliceThreshold_cycleGraph_three_boxProd_pathGraph le_rfl

/-- Concrete witness for `(3, 2)`: `a₁'(C₃ □ P₂) = 2`. -/
theorem mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph_two :
    mctBobStartThreshold (cycleGraph 3 □ pathGraph 2) 1 = 2 :=
  mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph le_rfl

/-- Concrete witness for `(3, 3)`: `a₁(C₃ □ P₃) = 2`. -/
theorem mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_three :
    mctAliceThreshold (cycleGraph 3 □ pathGraph 3) 1 = 2 :=
  mctAliceThreshold_cycleGraph_three_boxProd_pathGraph (by omega)

/-- Concrete witness for `(3, 3)`: `a₁'(C₃ □ P₃) = 3`. -/
theorem mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph_three :
    mctBobStartThreshold (cycleGraph 3 □ pathGraph 3) 1 = 3 :=
  mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph (by omega)

/-- Concrete witness for `(3, 5)`: `a₁(C₃ □ P₅) = 2`. -/
theorem mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_five :
    mctAliceThreshold (cycleGraph 3 □ pathGraph 5) 1 = 2 :=
  mctAliceThreshold_cycleGraph_three_boxProd_pathGraph (by omega)

/-- Concrete witness for `(3, 5)`: `a₁'(C₃ □ P₅) = 3`. -/
theorem mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph_five :
    mctBobStartThreshold (cycleGraph 3 □ pathGraph 5) 1 = 3 :=
  mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph (by omega)

/-- Concrete witness for `(3, 6)`: `a₁(C₃ □ P₆) = 3`. -/
theorem mctAliceThreshold_cycleGraph_three_boxProd_pathGraph_six :
    mctAliceThreshold (cycleGraph 3 □ pathGraph 6) 1 = 3 :=
  mctAliceThreshold_cycleGraph_three_boxProd_pathGraph (by omega)

/-- Concrete witness for `(3, 6)`: `a₁'(C₃ □ P₆) = 3`. -/
theorem mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph_six :
    mctBobStartThreshold (cycleGraph 3 □ pathGraph 6) 1 = 3 :=
  mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph (by omega)

end MainTheorems

end Papers.arxiv_2207_03203
