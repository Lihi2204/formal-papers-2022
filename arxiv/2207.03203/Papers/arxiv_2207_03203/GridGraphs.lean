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
public import Papers.arxiv_2207_03203.TriangleFree

/-!
# MCT Thresholds for Rectangular Grid Graphs

Formalization of Section 4.3 of Csilla Bujtás, Pakanun Dokyeesun, and Sandi Klavžar, *Thresholds
for the
monochromatic clique transversal game* (`arXiv:2207.03203v1`).

For $2 \le n \le m$, the rectangular grid graph $P_n \mathbin{\square} P_m$ is bipartite (hence
triangle-free) and isolate-free. Consequently, the Bob-start $(a, 1)$-MCT threshold equals the
maximum degree $\Delta(P_n \mathbin{\square} P_m) \in \{2, 3, 4\}$, whereas the Alice-start
threshold $a_1(P_n \mathbin{\square} P_m) \in \{2, 3, 4\}$ is governed by:
- Proposition  on ladder graphs $P_2 \mathbin{\square} P_m$ ($2$ for
  $2 \le m \le 5$, and $3$ for $m \ge 6$);
- Lemma  equating $a_1(P_n \mathbin{\square} P_m) \le 3$ for $n, m \ge 3$
  with $\gamma(P_{n - 2} \mathbin{\square} P_{m - 2}) \le 3$ on the interior grid;
- Lemma  showing $a_1(P_n \mathbin{\square} P_m) = 2$ for $3 \le n \le m$ if
  and only if $n = 3$ and $m \in \{3, 4\}$;
- Proposition  classifying small grids with domination number at most $3$.

## Main declarations

- **Ladder grids**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_two_boxProd_pathGraph`.
- **Interior domination reduction**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_boxProd_pathGraph_le_three_iff`.
- **Threshold-$2$ characterization**:
  `Papers.arxiv_2207_03203.two_lt_mctAliceThreshold_pathGraph_boxProd_pathGraph`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_boxProd_pathGraph_eq_two_iff`.
- **Complete rectangular-grid classification**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_boxProd_pathGraph`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_pathGraph_boxProd_pathGraph`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_rectGridGraph`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_rectGridGraph`.
- **Concrete witnesses**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_two_boxProd_pathGraph_five`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_two_boxProd_pathGraph_six`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_three_boxProd_pathGraph_four`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_three_boxProd_pathGraph_eleven`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_three_boxProd_pathGraph_twelve`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_four_boxProd_pathGraph_seven`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_five_boxProd_pathGraph_five`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_five_boxProd_pathGraph_six`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_pathGraph_two_boxProd_pathGraph_two`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_pathGraph_two_boxProd_pathGraph_three`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_pathGraph_three_boxProd_pathGraph_three`.

## Source correspondence

- `main.tex` (Section 4.3):
  - :
    `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_two_boxProd_pathGraph`.
  - :
    `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_boxProd_pathGraph_le_three_iff`.
  - :
    `Papers.arxiv_2207_03203.two_lt_mctAliceThreshold_pathGraph_boxProd_pathGraph`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_boxProd_pathGraph_eq_two_iff`.
  - :
    `Papers.arxiv_2207_03203.mctAliceThreshold_pathGraph_boxProd_pathGraph`,
    `Papers.arxiv_2207_03203.mctBobStartThreshold_pathGraph_boxProd_pathGraph`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_rectGridGraph`,
    `Papers.arxiv_2207_03203.mctBobStartThreshold_rectGridGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03203

open SimpleGraph
open scoped Papers.arxiv_2207_03203

/-! ### 1. Structural and Degree Helpers on Grid Graphs -/

section Helpers

private lemma cliqueFree_three_pathGraph_boxProd_pathGraph (n m : ℕ) :
    (pathGraph n □ pathGraph m).CliqueFree 3 := by
  rw [← Combinatorics.Grid.rectGridGraph_eq_boxProd]
  intro t ht
  let c := Combinatorics.Grid.rectGridColoring n m
  have hinj : Set.InjOn c (t : Set (Fin n × Fin m)) := fun u hu v hv hc ↦ by
    by_contra hne
    exact c.valid (ht.isClique hu hv hne) hc
  have hcard : (t.image c).card = 3 := by
    rw [Finset.card_image_of_injOn hinj, ht.card_eq]
  have hle : (t.image c).card ≤ Fintype.card (Fin 2) := Finset.card_le_univ _
  rw [Fintype.card_fin] at hle
  omega

private lemma not_isIsolated_pathGraph_boxProd_pathGraph {n m : ℕ} (hn : 2 ≤ n)
    (v : Fin n × Fin m) : ¬ (pathGraph n □ pathGraph m).IsIsolated v := by
  by_cases h0 : v.1.val = 0
  · have hadj : (pathGraph n □ pathGraph m).Adj v (⟨1, by omega⟩, v.2) := by
      rw [boxProd_adj, pathGraph_adj]
      exact Or.inl ⟨by simp [h0], rfl⟩
    exact fun hiso ↦ hiso (⟨1, by omega⟩, v.2) hadj
  · have hadj : (pathGraph n □ pathGraph m).Adj v (⟨v.1.val - 1, by omega⟩, v.2) := by
      rw [boxProd_adj, pathGraph_adj]
      exact Or.inl ⟨by simp only; omega, rfl⟩
    exact fun hiso ↦ hiso (⟨v.1.val - 1, by omega⟩, v.2) hadj

private lemma degree_le_maxDegree_fintype {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) [Fintype (G.neighborSet v)] :
    G.degree v ≤ G.maxDegree := by
  have h : G.degree v = @degree V G v (Subtype.fintype _) :=
    congrArg (@degree V G v) (Subsingleton.elim _ _)
  exact h ▸ G.degree_le_maxDegree v

private lemma degree_pathGraph_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (pathGraph n).degree i = if i.val = 0 ∨ i.val = n - 1 then 1 else 2 := by
  rw [← card_neighborFinset_eq_degree]
  split_ifs with hbd
  · rcases hbd with h0 | hlast
    · have hEq : (pathGraph n).neighborFinset i = {⟨1, by omega⟩} := by
        ext w
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hEq, Finset.card_singleton]
    · have hEq : (pathGraph n).neighborFinset i = {⟨n - 2, by omega⟩} := by
        ext w
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hEq, Finset.card_singleton]
  · have hEq : (pathGraph n).neighborFinset i =
        {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
      ext w
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
      rw [ne_eq, Fin.ext_iff]
      simp only
      omega
    rw [hEq, Finset.card_pair hne]

private lemma degree_pathGraph_of_interior {n : ℕ} (hn : 3 ≤ n) {i : Fin n}
    (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ n - 2) : (pathGraph n).degree i = 2 := by
  rw [degree_pathGraph_eq (by omega) i]
  split_ifs with h <;> omega

private lemma one_le_degree_pathGraph {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    1 ≤ (pathGraph n).degree i := by
  rw [degree_pathGraph_eq hn i]
  split_ifs <;> omega

private lemma two_le_degree_pathGraph_boxProd_pathGraph {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (v : Fin n × Fin m) : 2 ≤ (pathGraph n □ pathGraph m).degree v := by
  rw [degree_boxProd]
  have h1 := one_le_degree_pathGraph hn v.1
  have h2 := one_le_degree_pathGraph hm v.2
  omega

private lemma maxDegree_pathGraph_boxProd_pathGraph_eq {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    (pathGraph n □ pathGraph m).maxDegree =
      if n = 2 ∧ m = 2 then 2 else if n = 2 then 3 else 4 := by
  split_ifs with h22 hn2
  · rcases h22 with ⟨rfl, rfl⟩
    refine le_antisymm ?_ ?_
    · exact (maxDegree_boxProd_le (pathGraph 2) (pathGraph 2)).trans
        (by simp [maxDegree_pathGraph_two])
    · have hdeg : (pathGraph 2 □ pathGraph 2).degree (0, 0) = 2 := by
        simp [degree_boxProd, degree_pathGraph_two]
      exact hdeg ▸ degree_le_maxDegree_fintype (pathGraph 2 □ pathGraph 2) (0, 0)
  · subst hn2
    have hm3 : 3 ≤ m := by omega
    refine le_antisymm (maxDegree_pathGraph_two_boxProd_pathGraph_le_three m) ?_
    let v : Fin 2 × Fin m := (0, ⟨1, by omega⟩)
    have hdeg : (pathGraph 2 □ pathGraph m).degree v = 3 := by
      rw [degree_boxProd, degree_pathGraph_two,
        degree_pathGraph_of_interior hm3 (by simp [v]) (by simp only [v]; omega)]
    exact hdeg ▸ degree_le_maxDegree_fintype (pathGraph 2 □ pathGraph m) v
  · have hn3 : 3 ≤ n := by omega
    have hm3 : 3 ≤ m := by omega
    refine le_antisymm (maxDegree_pathGraph_boxProd_pathGraph_le_four n m) ?_
    let v : Fin n × Fin m := (⟨1, by omega⟩, ⟨1, by omega⟩)
    have hdeg : (pathGraph n □ pathGraph m).degree v = 4 := by
      rw [degree_boxProd, degree_pathGraph_of_interior hn3 (by simp [v]) (by simp only [v]; omega),
        degree_pathGraph_of_interior hm3 (by simp [v]) (by simp only [v]; omega)]
    exact hdeg ▸ degree_le_maxDegree_fintype (pathGraph n □ pathGraph m) v

private lemma degree_induce_compl_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) {u : V} [Fintype (G.neighborSet u)]
    (hu : u ∈ ((Xᶜ : Finset V) : Set V)) :
    (G.induce ((Xᶜ : Finset V) : Set V)).degree ⟨u, hu⟩ = (G.neighborFinset u \ X).card := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w' _ ↦ w'.1) (fun w' hw' ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
  · rw [Finset.mem_sdiff, mem_neighborFinset]
    exact ⟨by simpa [mem_neighborFinset] using hw', Finset.mem_compl.mp (Finset.mem_coe.mp w'.2)⟩
  · obtain ⟨hadj, hwX⟩ := Finset.mem_sdiff.mp hw
    refine ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_compl.mpr hwX)⟩, ?_, rfl⟩
    simpa [mem_neighborFinset] using (mem_neighborFinset G u w).mp hadj

private lemma degree_induce_compl_add_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) {u : V} [Fintype (G.neighborSet u)]
    (hu : u ∈ ((Xᶜ : Finset V) : Set V)) :
    (G.induce ((Xᶜ : Finset V) : Set V)).degree ⟨u, hu⟩ + (G.neighborFinset u ∩ X).card =
      G.degree u := by
  rw [degree_induce_compl_eq G X hu, Finset.card_sdiff_add_card_inter,
    card_neighborFinset_eq_degree]

private lemma maxDegree_induce_compl_le_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [∀ w, Fintype (G.neighborSet w)]
    (X : Finset V) (d : ℕ) :
    (G.induce ((Xᶜ : Finset V) : Set V)).maxDegree ≤ d ↔
      ∀ u, u ∉ X → G.degree u ≤ d + (G.neighborFinset u ∩ X).card := by
  refine ⟨fun h u huX ↦ ?_, fun h ↦ ?_⟩
  · have hu : u ∈ ((Xᶜ : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_compl.mpr huX)
    have hle := ((G.induce ((Xᶜ : Finset V) : Set V)).degree_le_maxDegree ⟨u, hu⟩).trans h
    have hadd := degree_induce_compl_add_card_inter G X hu
    omega
  · refine (G.induce ((Xᶜ : Finset V) : Set V)).maxDegree_le_of_forall_degree_le d fun ⟨u, hu⟩ ↦ ?_
    have huX : u ∉ X := Finset.mem_compl.mp (Finset.mem_coe.mp hu)
    have hle := h u huX
    have hadd := degree_induce_compl_add_card_inter G X hu
    omega

private lemma degree_le_maxDegree_induce_compl_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V} {u : V} [Fintype (G.neighborSet u)]
    (huX : u ∉ X) (hadj : ∀ x ∈ X, ¬ G.Adj u x) :
    G.degree u ≤ (G.induce ((Xᶜ : Finset V) : Set V)).maxDegree := by
  have hu : u ∈ ((Xᶜ : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_compl.mpr huX)
  have hinter : G.neighborFinset u ∩ X = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨hux, hxX⟩ := Finset.mem_inter.mp hx
    exact hadj x hxX ((mem_neighborFinset G u x).mp hux)
  have hadd := degree_induce_compl_add_card_inter G X hu
  rw [hinter, Finset.card_empty, add_zero] at hadd
  exact hadd ▸ (G.induce ((Xᶜ : Finset V) : Set V)).degree_le_maxDegree ⟨u, hu⟩

private lemma two_le_mctAliceThreshold_pathGraph_boxProd_pathGraph {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    2 ≤ mctAliceThreshold (pathGraph n □ pathGraph m) 1 := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  by_contra! hlt
  have hle1 : mctAliceThreshold (pathGraph n □ pathGraph m) 1 ≤ 1 := by omega
  rw [mctAliceThreshold_le_iff_of_cliqueFree_three
    (cliqueFree_three_pathGraph_boxProd_pathGraph n m)
    (not_isIsolated_pathGraph_boxProd_pathGraph hn)] at hle1
  obtain ⟨X, hX⟩ := hle1
  have hdeg1 :
      (((pathGraph n □ pathGraph m).induce
        ((Xᶜ : Finset (Fin n × Fin m)) : Set (Fin n × Fin m))).maxDegree) ≤ 1 :=
    (le_max_left _ _).trans hX
  have hcard1 : X.card ≤ 1 := (le_max_right _ _).trans hX
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · let u : Fin n × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hu : 2 ≤ (pathGraph n □ pathGraph m).degree u :=
      two_le_degree_pathGraph_boxProd_pathGraph hn hm u
    have hle := degree_le_maxDegree_induce_compl_of_disjoint (pathGraph n □ pathGraph m)
      (X := ∅) (u := u) (by simp) (by simp)
    omega
  · have hx_only : ∀ y ∈ X, y = x := fun y hy ↦ Finset.card_le_one.mp hcard1 y hy x hx
    let i' : Fin n := if x.1.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let j' : Fin m := if x.2.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let u : Fin n × Fin m := (i', j')
    have hu1 : u.1 ≠ x.1 := by
      intro hEq
      have hval : i'.val = x.1.val := congrArg Fin.val hEq
      dsimp [i'] at hval
      split_ifs at hval <;> simp only at hval <;> omega
    have hu2 : u.2 ≠ x.2 := by
      intro hEq
      have hval : j'.val = x.2.val := congrArg Fin.val hEq
      dsimp [j'] at hval
      split_ifs at hval <;> simp only at hval <;> omega
    have huX : u ∉ X := fun huX ↦ hu1 (congrArg Prod.fst (hx_only u huX))
    have hadj : ∀ y ∈ X, ¬ (pathGraph n □ pathGraph m).Adj u y := by
      intro y hy hadj
      rw [hx_only y hy, boxProd_adj] at hadj
      exact hadj.elim (fun h ↦ hu2 h.2) (fun h ↦ hu1 h.2)
    have hu : 2 ≤ (pathGraph n □ pathGraph m).degree u :=
      two_le_degree_pathGraph_boxProd_pathGraph hn hm u
    have hle := degree_le_maxDegree_induce_compl_of_disjoint (pathGraph n □ pathGraph m) huX hadj
    omega

end Helpers

/-! ### 2. Ladder Grids $P_2 \mathbin{\square} P_m$ -/

section LadderGrids

private lemma mctAliceThreshold_pathGraph_two_boxProd_le_two {m : ℕ} (hm2 : 2 ≤ m) (hm5 : m ≤ 5) :
    mctAliceThreshold (pathGraph 2 □ pathGraph m) 1 ≤ 2 := by
  let _ : Nonempty (Fin 2 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
  by_cases hm_eq2 : m = 2
  · subst hm_eq2
    refine (mctAliceThreshold_le_maxDegree_of_cliqueFree_three
      (cliqueFree_three_pathGraph_boxProd_pathGraph 2 2)
      (not_isIsolated_pathGraph_boxProd_pathGraph (by omega))).trans ?_
    rw [maxDegree_pathGraph_boxProd_pathGraph_eq (by omega) le_rfl]
    simp
  · have hm3 : 3 ≤ m := by omega
    let x₁ : Fin 2 × Fin m := (0, ⟨1, by omega⟩)
    let x₂ : Fin 2 × Fin m := (1, ⟨m - 2, by omega⟩)
    let X : Finset (Fin 2 × Fin m) := {x₁, x₂}
    refine (mctAliceThreshold_le_max_maxDegree_induce_compl
      (cliqueFree_three_pathGraph_boxProd_pathGraph 2 m)
      (not_isIsolated_pathGraph_boxProd_pathGraph (by omega)) X).trans (max_le ?_ ?_)
    · rw [maxDegree_induce_compl_le_iff]
      rintro ⟨i, j⟩ huX
      rw [degree_boxProd, degree_pathGraph_two, degree_pathGraph_eq hm2 j]
      split_ifs with hbd
      · omega
      · push Not at hbd
        have hj1 : 1 ≤ j.val := by omega
        have hjm2 : j.val ≤ m - 2 := by omega
        have hhit : ∃ x ∈ X, (pathGraph 2 □ pathGraph m).Adj (i, j) x := by
          rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
          · have hjne1 : j.val ≠ 1 := fun h1 ↦ huX (by
              simp only [X, x₁, Finset.mem_insert, Prod.ext_iff, Fin.ext_iff]
              exact Or.inl ⟨hi0, h1⟩)
            by_cases hj2 : j.val = 2
            · refine ⟨x₁, by simp [X], ?_⟩
              rw [boxProd_adj, pathGraph_adj, pathGraph_adj]
              exact Or.inr ⟨by simp [x₁, hj2], Fin.ext hi0⟩
            · refine ⟨x₂, by simp [X], ?_⟩
              rw [boxProd_adj, pathGraph_adj, pathGraph_adj]
              exact Or.inl ⟨by simp [x₂, hi0], Fin.ext (by simp only [x₂]; omega)⟩
          · have hjnemi : j.val ≠ m - 2 := fun hm ↦ huX (by
              simp only [X, x₂, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
              exact Or.inr ⟨hi1, hm⟩)
            by_cases hj1' : j.val = 1
            · refine ⟨x₁, by simp [X], ?_⟩
              rw [boxProd_adj, pathGraph_adj, pathGraph_adj]
              exact Or.inl ⟨by simp [x₁, hi1], Fin.ext (by simp [x₁, hj1'])⟩
            · refine ⟨x₂, by simp [X], ?_⟩
              rw [boxProd_adj, pathGraph_adj, pathGraph_adj]
              exact Or.inr ⟨by simp only [x₂]; omega, Fin.ext hi1⟩
        obtain ⟨x, hxX, hadj⟩ := hhit
        have hpos : 1 ≤ ((pathGraph 2 □ pathGraph m).neighborFinset (i, j) ∩ X).card :=
          Finset.card_pos.mpr
            ⟨x, Finset.mem_inter.mpr ⟨(mem_neighborFinset _ (i, j) x).mpr hadj, hxX⟩⟩
        omega
    · exact (Finset.card_insert_le _ _).trans (by simp)

private lemma exists_unhit_interior_fin_six :
    ∀ x₁ x₂ : Fin 2 × Fin 6, ∃ v : Fin 2 × Fin 6,
      1 ≤ v.2.val ∧ v.2.val ≤ 4 ∧
      v ≠ x₁ ∧ v ≠ x₂ ∧
      ¬ (pathGraph 2 □ pathGraph 6).Adj v x₁ ∧
      ¬ (pathGraph 2 □ pathGraph 6).Adj v x₂ := by
  decide

private lemma three_le_mctAliceThreshold_pathGraph_two_boxProd {m : ℕ} (hm6 : 6 ≤ m) :
    3 ≤ mctAliceThreshold (pathGraph 2 □ pathGraph m) 1 := by
  let _ : Nonempty (Fin 2 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
  by_contra! hlt
  have hle2 : mctAliceThreshold (pathGraph 2 □ pathGraph m) 1 ≤ 2 := by omega
  rw [mctAliceThreshold_le_iff_of_cliqueFree_three
    (cliqueFree_three_pathGraph_boxProd_pathGraph 2 m)
    (not_isIsolated_pathGraph_boxProd_pathGraph (by omega))] at hle2
  obtain ⟨X, hX⟩ := hle2
  have hdeg2 :
      (((pathGraph 2 □ pathGraph m).induce
        ((Xᶜ : Finset (Fin 2 × Fin m)) : Set (Fin 2 × Fin m))).maxDegree) ≤ 2 :=
    (le_max_left _ _).trans hX
  have hcard2 : X.card ≤ 2 := (le_max_right _ _).trans hX
  let clamp6 : Fin 2 × Fin m → Fin 2 × Fin 6 := fun x ↦ (x.1, ⟨min x.2.val 5, by omega⟩)
  let Y : Finset (Fin 2 × Fin 6) := X.image clamp6
  have hY2 : Y.card ≤ 2 := Finset.card_image_le.trans hcard2
  have hpair : ∃ x₁ x₂ : Fin 2 × Fin 6, ∀ y ∈ Y, y = x₁ ∨ y = x₂ := by
    rcases Y.eq_empty_or_nonempty with hEmp | ⟨x₁, hx₁⟩
    · exact ⟨(0, 0), (0, 0), fun _ hy ↦ False.elim (by simp [hEmp] at hy)⟩
    · rcases (Y.erase x₁).eq_empty_or_nonempty with hEmp2 | ⟨x₂, hx₂⟩
      · refine ⟨x₁, x₁, fun y hy ↦ Or.inl ?_⟩
        by_contra hne
        have hmem : y ∈ Y.erase x₁ := Finset.mem_erase.mpr ⟨hne, hy⟩
        simp [hEmp2] at hmem
      · refine ⟨x₁, x₂, fun y hy ↦ ?_⟩
        by_cases hy1 : y = x₁
        · exact Or.inl hy1
        · have herase_le : (Y.erase x₁).card ≤ 1 := by
            rw [Finset.card_erase_of_mem hx₁]
            omega
          exact Or.inr (Finset.card_le_one.mp herase_le y (Finset.mem_erase.mpr ⟨hy1, hy⟩) x₂ hx₂)
  obtain ⟨x₁, x₂, hYpair⟩ := hpair
  obtain ⟨v₀, hv1, hv4, hne1, hne2, hnadj1, hnadj2⟩ := exists_unhit_interior_fin_six x₁ x₂
  let v : Fin 2 × Fin m := (v₀.1, ⟨v₀.2.val, by omega⟩)
  have hclamp_rel : ∀ x : Fin 2 × Fin m,
      (v = x ∨ (pathGraph 2 □ pathGraph m).Adj v x) →
        (v₀ = clamp6 x ∨ (pathGraph 2 □ pathGraph 6).Adj v₀ (clamp6 x)) := by
    intro x hrel
    rcases hrel with hEq | hadj
    · left
      rw [Prod.ext_iff]
      refine ⟨congrArg (fun p : Fin 2 × Fin m ↦ p.1) hEq, Fin.ext ?_⟩
      have hj : v₀.2.val = x.2.val := congrArg (fun p : Fin 2 × Fin m ↦ p.2.val) hEq
      simp only [clamp6]
      omega
    · right
      rw [boxProd_adj, pathGraph_adj, pathGraph_adj] at hadj ⊢
      rcases hadj with ⟨hadj2, hj⟩ | ⟨hadjm, hi⟩
      · left
        have hj' : v₀.2.val = x.2.val := congrArg Fin.val hj
        refine ⟨hadj2, Fin.ext ?_⟩
        simp only [clamp6]
        omega
      · right
        refine ⟨?_, hi⟩
        have hv2 : v.2.val = v₀.2.val := rfl
        simp only [clamp6] at hadjm ⊢
        omega
  have hvX : v ∉ X := fun hvX ↦ by
    have hy : clamp6 v ∈ Y := Finset.mem_image_of_mem clamp6 hvX
    rcases hclamp_rel v (Or.inl rfl) with hEq | hadj
    · rcases hYpair (clamp6 v) hy with h1 | h2
      · exact hne1 (hEq.trans h1)
      · exact hne2 (hEq.trans h2)
    · exact (pathGraph 2 □ pathGraph 6).loopless.irrefl v₀
        (by
          have hv0 : clamp6 v = v₀ := by
            rw [Prod.ext_iff]
            refine ⟨rfl, Fin.ext ?_⟩
            have hv2 : v.2.val = v₀.2.val := rfl
            simp only [clamp6]
            omega
          rwa [hv0] at hadj)
  have hv_disj : ∀ x ∈ X, ¬ (pathGraph 2 □ pathGraph m).Adj v x := fun x hxX hadj ↦ by
    have hy : clamp6 x ∈ Y := Finset.mem_image_of_mem clamp6 hxX
    rcases hclamp_rel x (Or.inr hadj) with hEq | hadj6
    · rcases hYpair (clamp6 x) hy with h1 | h2
      · exact hne1 (hEq.trans h1)
      · exact hne2 (hEq.trans h2)
    · rcases hYpair (clamp6 x) hy with h1 | h2
      · exact hnadj1 (h1 ▸ hadj6)
      · exact hnadj2 (h2 ▸ hadj6)
  have hv_deg : (pathGraph 2 □ pathGraph m).degree v = 3 := by
    rw [degree_boxProd, degree_pathGraph_two,
      degree_pathGraph_of_interior (by omega) (by simp only [v]; omega) (by simp only [v]; omega)]
  have hle := degree_le_maxDegree_induce_compl_of_disjoint (pathGraph 2 □ pathGraph m) hvX hv_disj
  omega

/-- Alice-start MCT threshold on the ladder graph $P_2 \mathbin{\square} P_m$ for $m \ge 2$:
$a_1(P_2 \mathbin{\square} P_m) = 2$ for $2 \le m \le 5$, and
$a_1(P_2 \mathbin{\square} P_m) = 3$ for $m \ge 6$. -/
theorem mctAliceThreshold_pathGraph_two_boxProd_pathGraph {m : ℕ} (hm : 2 ≤ m) :
    mctAliceThreshold (pathGraph 2 □ pathGraph m) 1 = if m ≤ 5 then 2 else 3 := by
  split_ifs with hm5
  · exact le_antisymm (mctAliceThreshold_pathGraph_two_boxProd_le_two hm hm5)
      (two_le_mctAliceThreshold_pathGraph_boxProd_pathGraph le_rfl hm)
  · have hm6 : 6 ≤ m := by omega
    let _ : Nonempty (Fin 2 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
    have hle3 : mctAliceThreshold (pathGraph 2 □ pathGraph m) 1 ≤ 3 :=
      (mctAliceThreshold_le_maxDegree_of_cliqueFree_three
        (cliqueFree_three_pathGraph_boxProd_pathGraph 2 m)
        (not_isIsolated_pathGraph_boxProd_pathGraph le_rfl)).trans
        (maxDegree_pathGraph_two_boxProd_pathGraph_le_three m)
    exact le_antisymm hle3 (three_le_mctAliceThreshold_pathGraph_two_boxProd hm6)

end LadderGrids

/-! ### 3. Interior Domination Reduction -/

section InteriorDomination

private def clampInteriorCoord {len : ℕ} (hlen : 3 ≤ len) (k : Fin len) : Fin (len - 2) :=
  ⟨min (max k.val 1 - 1) (len - 3), by omega⟩

@[simp]
private lemma val_clampInteriorCoord {len : ℕ} (hlen : 3 ≤ len) (k : Fin len) :
    (clampInteriorCoord hlen k).val = min (max k.val 1 - 1) (len - 3) := rfl

private def liftInterior {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (p : Fin (n - 2) × Fin (m - 2)) : Fin n × Fin m :=
  (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩)

@[simp]
private lemma val_liftInterior_fst {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (p : Fin (n - 2) × Fin (m - 2)) :
    (liftInterior hn hm p).1.val = p.1.val + 1 := rfl

@[simp]
private lemma val_liftInterior_snd {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (p : Fin (n - 2) × Fin (m - 2)) :
    (liftInterior hn hm p).2.val = p.2.val + 1 := rfl

private lemma clampInterior_rel {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (p₀ : Fin (n - 2) × Fin (m - 2)) (x : Fin n × Fin m)
    (h : liftInterior hn hm p₀ = x ∨
      (pathGraph n □ pathGraph m).Adj (liftInterior hn hm p₀) x) :
    p₀ = (clampInteriorCoord hn x.1, clampInteriorCoord hm x.2) ∨
      (pathGraph (n - 2) □ pathGraph (m - 2)).Adj p₀
        (clampInteriorCoord hn x.1, clampInteriorCoord hm x.2) := by
  rcases h with hEq | hadj
  · left
    have h1 : p₀.1.val + 1 = x.1.val := by
      simpa using congrArg (fun q : Fin n × Fin m ↦ q.1.val) hEq
    have h2 : p₀.2.val + 1 = x.2.val := by
      simpa using congrArg (fun q : Fin n × Fin m ↦ q.2.val) hEq
    ext <;> simp only [val_clampInteriorCoord] <;> omega
  · rw [boxProd_adj, pathGraph_adj, pathGraph_adj] at hadj
    simp only [val_liftInterior_fst, val_liftInterior_snd] at hadj
    rcases hadj with ⟨hadj1, hEq2⟩ | ⟨hadj2, hEq1⟩
    · have h2 : p₀.2.val + 1 = x.2.val := by simpa using congrArg Fin.val hEq2
      have hc2 : (clampInteriorCoord hm x.2).val = p₀.2.val := by
        simp only [val_clampInteriorCoord]; omega
      by_cases hc1 : p₀.1.val = (clampInteriorCoord hn x.1).val
      · left
        exact Prod.ext (Fin.ext hc1) (Fin.ext hc2.symm)
      · right
        rw [boxProd_adj, pathGraph_adj]
        refine Or.inl ⟨?_, Fin.ext hc2.symm⟩
        simp only [val_clampInteriorCoord] at hc1 ⊢
        omega
    · have h1 : p₀.1.val + 1 = x.1.val := by simpa using congrArg Fin.val hEq1
      have hc1 : (clampInteriorCoord hn x.1).val = p₀.1.val := by
        simp only [val_clampInteriorCoord]; omega
      by_cases hc2 : p₀.2.val = (clampInteriorCoord hm x.2).val
      · left
        exact Prod.ext (Fin.ext hc1.symm) (Fin.ext hc2)
      · right
        rw [boxProd_adj]
        refine Or.inr ⟨pathGraph_adj.mpr ?_, Fin.ext hc1.symm⟩
        simp only [val_clampInteriorCoord] at hc2 ⊢
        omega

/-- For $n \ge 3$ and $m \ge 3$, the Alice-start MCT threshold satisfies
$a_1(P_n \mathbin{\square} P_m) \le 3$ if and only if the interior grid satisfies
$\gamma(P_{n - 2} \mathbin{\square} P_{m - 2}) \le 3$. -/
theorem mctAliceThreshold_pathGraph_boxProd_pathGraph_le_three_iff {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    mctAliceThreshold (pathGraph n □ pathGraph m) 1 ≤ 3 ↔
      (pathGraph (n - 2) □ pathGraph (m - 2)).dominationNumber ≤ 3 := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  rw [mctAliceThreshold_le_iff_of_cliqueFree_three
    (cliqueFree_three_pathGraph_boxProd_pathGraph n m)
    (not_isIsolated_pathGraph_boxProd_pathGraph (by omega))]
  refine ⟨fun ⟨X, hX⟩ ↦ ?_, fun hdom ↦ ?_⟩
  · have hdeg3 :
        (((pathGraph n □ pathGraph m).induce
          ((Xᶜ : Finset (Fin n × Fin m)) : Set (Fin n × Fin m))).maxDegree) ≤ 3 :=
      (le_max_left _ _).trans hX
    have hcard3 : X.card ≤ 3 := (le_max_right _ _).trans hX
    let clamp : Fin n × Fin m → Fin (n - 2) × Fin (m - 2) :=
      fun x ↦ (clampInteriorCoord hn x.1, clampInteriorCoord hm x.2)
    let T : Finset (Fin (n - 2) × Fin (m - 2)) := X.image clamp
    have hTdom :
        (pathGraph (n - 2) □ pathGraph (m - 2)).IsDominatingSet
          (T : Set (Fin (n - 2) × Fin (m - 2))) := by
      rw [isDominatingSet_iff]
      intro p₀ hp₀T
      let u : Fin n × Fin m := liftInterior hn hm p₀
      have hu1 : u.1.val = p₀.1.val + 1 := rfl
      have hu2 : u.2.val = p₀.2.val + 1 := rfl
      have huX : u ∉ X := fun huX ↦ by
        rcases clampInterior_rel hn hm p₀ u (Or.inl rfl) with hEq | hadj
        · exact hp₀T (Finset.mem_coe.mpr (hEq ▸ Finset.mem_image_of_mem clamp huX))
        · have hEq : clamp u = p₀ := by
            ext <;> simp only [clamp, val_clampInteriorCoord, hu1, hu2] <;> omega
          exact (pathGraph (n - 2) □ pathGraph (m - 2)).loopless.irrefl p₀ (hEq ▸ hadj)
      have hdeg_u : (pathGraph n □ pathGraph m).degree u = 4 := by
        rw [degree_boxProd,
          degree_pathGraph_of_interior hn (by simp [u]) (by simp [u]),
          degree_pathGraph_of_interior hm (by simp [u]) (by simp [u])]
      have hle_u := (maxDegree_induce_compl_le_iff (pathGraph n □ pathGraph m) X 3).mp hdeg3 u huX
      have hpos : 0 < ((pathGraph n □ pathGraph m).neighborFinset u ∩ X).card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      obtain ⟨hux, hxX⟩ := Finset.mem_inter.mp hx
      have hadj : (pathGraph n □ pathGraph m).Adj u x := (mem_neighborFinset _ u x).mp hux
      have hxT : clamp x ∈ (T : Set (Fin (n - 2) × Fin (m - 2))) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem clamp hxX)
      rcases clampInterior_rel hn hm p₀ x (Or.inr hadj) with hEq | hadj_int
      · exact absurd (hEq ▸ hxT) hp₀T
      · exact ⟨clamp x, hxT, hadj_int⟩
    exact ((pathGraph (n - 2) □ pathGraph (m - 2)).dominationNumber_le_of_isDominatingSet
      hTdom).trans (Finset.card_image_le.trans hcard3)
  · obtain ⟨S, hS, hScard⟩ :=
      (pathGraph (n - 2) □ pathGraph (m - 2)).exists_isDominatingSet_card_eq_dominationNumber
    let X : Finset (Fin n × Fin m) := S.image (liftInterior hn hm)
    refine ⟨X, max_le ?_ ?_⟩
    · rw [maxDegree_induce_compl_le_iff]
      intro u huX
      by_cases hbd : u.1.val = 0 ∨ u.1.val = n - 1 ∨ u.2.val = 0 ∨ u.2.val = m - 1
      · have hle3 : (pathGraph n □ pathGraph m).degree u ≤ 3 := by
          rw [degree_boxProd, degree_pathGraph_eq (by omega) u.1,
            degree_pathGraph_eq (by omega) u.2]
          split_ifs <;> omega
        omega
      · push Not at hbd
        let p₀ : Fin (n - 2) × Fin (m - 2) := (⟨u.1.val - 1, by omega⟩, ⟨u.2.val - 1, by omega⟩)
        have hlift_p₀ : liftInterior hn hm p₀ = u := by
          ext <;> simp only [val_liftInterior_fst, val_liftInterior_snd, p₀] <;> omega
        have hp₀S : p₀ ∉ (S : Set (Fin (n - 2) × Fin (m - 2))) := fun hp₀ ↦
          huX (hlift_p₀ ▸ Finset.mem_image_of_mem (liftInterior hn hm) hp₀)
        obtain ⟨q₀, hq₀S, hadj₀⟩ := (isDominatingSet_iff _ _).mp hS p₀ hp₀S
        have hadj_lift : (pathGraph n □ pathGraph m).Adj u (liftInterior hn hm q₀) := by
          rw [← hlift_p₀]
          rw [boxProd_adj, pathGraph_adj, pathGraph_adj] at hadj₀ ⊢
          rcases hadj₀ with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · refine Or.inl ⟨?_, Fin.ext (by simp [congrArg Fin.val h2])⟩
            simp only [val_liftInterior_fst]
            omega
          · refine Or.inr ⟨?_, Fin.ext (by simp [congrArg Fin.val h1])⟩
            simp only [val_liftInterior_snd]
            omega
        have hq₀X : liftInterior hn hm q₀ ∈ X :=
          Finset.mem_image_of_mem (liftInterior hn hm) hq₀S
        have hpos : 1 ≤ ((pathGraph n □ pathGraph m).neighborFinset u ∩ X).card :=
          Finset.card_pos.mpr ⟨liftInterior hn hm q₀,
            Finset.mem_inter.mpr ⟨(mem_neighborFinset _ u _).mpr hadj_lift, hq₀X⟩⟩
        have hle4 : (pathGraph n □ pathGraph m).degree u ≤ 4 :=
          (degree_le_maxDegree_fintype (pathGraph n □ pathGraph m) u).trans
            (maxDegree_pathGraph_boxProd_pathGraph_le_four n m)
        omega
    · exact Finset.card_image_le.trans (hScard ▸ hdom)

end InteriorDomination

/-! ### 4. Threshold-$2$ Characterization -/

section ThresholdTwo

private lemma sum_degree_pathGraph_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin n, ((pathGraph n).degree i - 1) = n - 2 := by
  let e₀ : Fin n := ⟨0, by omega⟩
  let e₁ : Fin n := ⟨n - 1, by omega⟩
  have hne : e₀ ≠ e₁ := by
    rw [ne_eq, Fin.ext_iff]
    simp only [e₀, e₁]
    omega
  have hterm : ∀ i : Fin n,
      (pathGraph n).degree i - 1 = if i ∈ ({e₀, e₁} : Finset (Fin n)) then 0 else 1 := by
    intro i
    rw [degree_pathGraph_eq hn i]
    have hmem : i ∈ ({e₀, e₁} : Finset (Fin n)) ↔ i.val = 0 ∨ i.val = n - 1 := by
      simp [e₀, e₁, Fin.ext_iff]
    by_cases hc : i.val = 0 ∨ i.val = n - 1
    · simp [hc, hmem.mpr hc]
    · simp [hc, mt hmem.mp hc]
  simp_rw [hterm]
  have hcompl : (Finset.univ.filter fun i : Fin n ↦ i ∉ ({e₀, e₁} : Finset (Fin n))) =
      (Finset.univ \ ({e₀, e₁} : Finset (Fin n))) := by
    ext i
    simp
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one,
    hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hne]

private lemma sum_degree_boxProd_sub_two {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∑ v : Fin n × Fin m, ((pathGraph n □ pathGraph m).degree v - 2) =
      m * (n - 2) + n * (m - 2) := by
  have hsplit : ∀ v : Fin n × Fin m,
      (pathGraph n □ pathGraph m).degree v - 2 =
        ((pathGraph n).degree v.1 - 1) + ((pathGraph m).degree v.2 - 1) := by
    intro v
    rw [degree_boxProd]
    have h1 := one_le_degree_pathGraph hn v.1
    have h2 := one_le_degree_pathGraph hm v.2
    omega
  calc ∑ v : Fin n × Fin m, ((pathGraph n □ pathGraph m).degree v - 2)
      = ∑ i : Fin n, ∑ j : Fin m,
          (((pathGraph n).degree i - 1) + ((pathGraph m).degree j - 1)) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit (i, j)
    _ = ∑ i : Fin n, (m * ((pathGraph n).degree i - 1) + (m - 2)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, sum_degree_pathGraph_sub_one hm]
    _ = m * (n - 2) + n * (m - 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_degree_pathGraph_sub_one hn,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma sum_card_neighborFinset_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [∀ w, Fintype (G.neighborSet w)] (X : Finset V) :
    ∑ v : V, (G.neighborFinset v ∩ X).card = ∑ x ∈ X, G.degree x := by
  classical
  have hcard : ∀ v : V,
      (G.neighborFinset v ∩ X).card = ∑ x ∈ X, if G.Adj x v then 1 else 0 := by
    intro v
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [mem_neighborFinset, adj_comm]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← card_neighborFinset_eq_degree, ← Finset.card_filter]
  congr 1
  ext v
  simp [mem_neighborFinset]

/-- If $(n = 3 \wedge m \ge 5)$ or $4 \le n \le m$, then
$2 < a_1(P_n \mathbin{\square} P_m)$. -/
theorem two_lt_mctAliceThreshold_pathGraph_boxProd_pathGraph {n m : ℕ}
    (h : (n = 3 ∧ 5 ≤ m) ∨ (4 ≤ n ∧ n ≤ m)) :
    2 < mctAliceThreshold (pathGraph n □ pathGraph m) 1 := by
  have hn3 : 3 ≤ n := by omega
  have hm3 : 3 ≤ m := by omega
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  by_contra! hle2
  rw [mctAliceThreshold_le_iff_of_cliqueFree_three
    (cliqueFree_three_pathGraph_boxProd_pathGraph n m)
    (not_isIsolated_pathGraph_boxProd_pathGraph (by omega))] at hle2
  obtain ⟨X, hX⟩ := hle2
  have hdeg2 :
      (((pathGraph n □ pathGraph m).induce
        ((Xᶜ : Finset (Fin n × Fin m)) : Set (Fin n × Fin m))).maxDegree) ≤ 2 :=
    (le_max_left _ _).trans hX
  have hcard2 : X.card ≤ 2 := (le_max_right _ _).trans hX
  have hchar := (maxDegree_induce_compl_le_iff (pathGraph n □ pathGraph m) X 2).mp hdeg2
  have hpt : ∀ v : Fin n × Fin m,
      (pathGraph n □ pathGraph m).degree v - 2 ≤
        (if v ∈ X then (pathGraph n □ pathGraph m).degree v - 2 else 0) +
          ((pathGraph n □ pathGraph m).neighborFinset v ∩ X).card := by
    intro v
    by_cases hvX : v ∈ X
    · simp [hvX]
    · have hle := hchar v hvX
      simp only [hvX, ↓reduceIte, zero_add]
      omega
  have hsum_le : ∑ v : Fin n × Fin m, ((pathGraph n □ pathGraph m).degree v - 2) ≤
      (∑ v : Fin n × Fin m, if v ∈ X then (pathGraph n □ pathGraph m).degree v - 2 else 0) +
        ∑ v : Fin n × Fin m, ((pathGraph n □ pathGraph m).neighborFinset v ∩ X).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ ↦ hpt v
  have hite :
      (∑ v : Fin n × Fin m, if v ∈ X then (pathGraph n □ pathGraph m).degree v - 2 else 0) =
        ∑ x ∈ X, ((pathGraph n □ pathGraph m).degree x - 2) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext x
    simp
  rw [sum_degree_boxProd_sub_two (by omega) (by omega), hite,
    sum_card_neighborFinset_inter (pathGraph n □ pathGraph m) X,
    ← Finset.sum_add_distrib] at hsum_le
  have h6 : ∑ x ∈ X,
      (((pathGraph n □ pathGraph m).degree x - 2) + (pathGraph n □ pathGraph m).degree x) ≤
        6 * X.card := by
    calc ∑ x ∈ X,
          (((pathGraph n □ pathGraph m).degree x - 2) + (pathGraph n □ pathGraph m).degree x)
        ≤ ∑ _x ∈ X, 6 := Finset.sum_le_sum fun x _ ↦ by
          have hd4 : (pathGraph n □ pathGraph m).degree x ≤ 4 :=
            (degree_le_maxDegree_fintype (pathGraph n □ pathGraph m) x).trans
              (maxDegree_pathGraph_boxProd_pathGraph_le_four n m)
          omega
      _ = 6 * X.card := by simp [mul_comm]
  have hbound : m * (n - 2) + n * (m - 2) ≤ 12 := by omega
  rcases h with ⟨rfl, hm5⟩ | ⟨hn4, hnm⟩
  · omega
  · have hm4 : 4 ≤ m := hn4.trans hnm
    have h1 : 8 ≤ m * (n - 2) := Nat.mul_le_mul hm4 (by omega : 2 ≤ n - 2)
    have h2 : 8 ≤ n * (m - 2) := Nat.mul_le_mul hn4 (by omega : 2 ≤ m - 2)
    omega

private lemma mctAliceThreshold_pathGraph_three_boxProd_three_le_two :
    mctAliceThreshold (pathGraph 3 □ pathGraph 3) 1 ≤ 2 := by
  let X : Finset (Fin 3 × Fin 3) := {(1, 1)}
  refine (mctAliceThreshold_le_max_maxDegree_induce_compl
    (cliqueFree_three_pathGraph_boxProd_pathGraph 3 3)
    (not_isIsolated_pathGraph_boxProd_pathGraph (by omega)) X).trans (max_le ?_ (by decide))
  rw [maxDegree_induce_compl_le_iff]
  rintro ⟨i, j⟩ huX
  fin_cases i <;> fin_cases j <;> revert huX <;> decide

private lemma mctAliceThreshold_pathGraph_three_boxProd_four_le_two :
    mctAliceThreshold (pathGraph 3 □ pathGraph 4) 1 ≤ 2 := by
  let X : Finset (Fin 3 × Fin 4) := {(1, 1), (1, 2)}
  refine (mctAliceThreshold_le_max_maxDegree_induce_compl
    (cliqueFree_three_pathGraph_boxProd_pathGraph 3 4)
    (not_isIsolated_pathGraph_boxProd_pathGraph (by omega)) X).trans (max_le ?_ (by decide))
  rw [maxDegree_induce_compl_le_iff]
  rintro ⟨i, j⟩ huX
  fin_cases i <;> fin_cases j <;> revert huX <;> decide

/-- For $3 \le n \le m$, $a_1(P_n \mathbin{\square} P_m) = 2$ if and only if $n = 3$ and
$m \in \{3, 4\}$. -/
theorem mctAliceThreshold_pathGraph_boxProd_pathGraph_eq_two_iff {n m : ℕ}
    (hn : 3 ≤ n) (hnm : n ≤ m) :
    mctAliceThreshold (pathGraph n □ pathGraph m) 1 = 2 ↔ n = 3 ∧ (m = 3 ∨ m = 4) := by
  refine ⟨fun hEq ↦ ?_, fun hcond ↦ ?_⟩
  · by_contra hnot
    have hgt : 2 < mctAliceThreshold (pathGraph n □ pathGraph m) 1 :=
      two_lt_mctAliceThreshold_pathGraph_boxProd_pathGraph (by omega)
    omega
  · rcases hcond with ⟨rfl, rfl | rfl⟩
    · exact le_antisymm mctAliceThreshold_pathGraph_three_boxProd_three_le_two
        (two_le_mctAliceThreshold_pathGraph_boxProd_pathGraph (by omega) (by omega))
    · exact le_antisymm mctAliceThreshold_pathGraph_three_boxProd_four_le_two
        (two_le_mctAliceThreshold_pathGraph_boxProd_pathGraph (by omega) (by omega))

end ThresholdTwo

/-! ### 5. Complete Classification for Grid Graphs -/

section MainTheorem

/-- Exact Alice-start $(a, 1)$-MCT threshold on rectangular grid graphs
$P_n \mathbin{\square} P_m$ for $2 \le n \le m$. -/
theorem mctAliceThreshold_pathGraph_boxProd_pathGraph {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    mctAliceThreshold (pathGraph n □ pathGraph m) 1 =
      if (n = 2 ∧ m ≤ 5) ∨ (n = 3 ∧ m ≤ 4) then 2
      else if (n = 2 ∧ 6 ≤ m) ∨ (n = 3 ∧ 5 ≤ m ∧ m ≤ 11) ∨
        (n = 4 ∧ 4 ≤ m ∧ m ≤ 7) ∨ (n = 5 ∧ m = 5) then 3
      else 4 := by
  by_cases hn2 : n = 2
  · subst hn2
    rw [mctAliceThreshold_pathGraph_two_boxProd_pathGraph hnm]
    split_ifs <;> omega
  · have hn3 : 3 ≤ n := by omega
    have hm3 : 3 ≤ m := hn3.trans hnm
    let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    have hle4 : mctAliceThreshold (pathGraph n □ pathGraph m) 1 ≤ 4 :=
      (mctAliceThreshold_le_maxDegree_of_cliqueFree_three
        (cliqueFree_three_pathGraph_boxProd_pathGraph n m)
        (not_isIsolated_pathGraph_boxProd_pathGraph hn)).trans
        (maxDegree_pathGraph_boxProd_pathGraph_le_four n m)
    split_ifs with hc2 hc3
    · have hc2' : n = 3 ∧ (m = 3 ∨ m = 4) := by omega
      exact (mctAliceThreshold_pathGraph_boxProd_pathGraph_eq_two_iff hn3 hnm).mpr hc2'
    · have hgt2 : 2 < mctAliceThreshold (pathGraph n □ pathGraph m) 1 :=
        two_lt_mctAliceThreshold_pathGraph_boxProd_pathGraph (by omega)
      have hle3 : mctAliceThreshold (pathGraph n □ pathGraph m) 1 ≤ 3 := by
        rw [mctAliceThreshold_pathGraph_boxProd_pathGraph_le_three_iff hn3 hm3,
          dominationNumber_pathGraph_boxProd_pathGraph_le_three (by omega) (by omega)]
        omega
      omega
    · have hgt2 : 2 < mctAliceThreshold (pathGraph n □ pathGraph m) 1 :=
        two_lt_mctAliceThreshold_pathGraph_boxProd_pathGraph (by omega)
      have hnot3 : ¬ mctAliceThreshold (pathGraph n □ pathGraph m) 1 ≤ 3 := by
        rw [mctAliceThreshold_pathGraph_boxProd_pathGraph_le_three_iff hn3 hm3,
          dominationNumber_pathGraph_boxProd_pathGraph_le_three (by omega) (by omega)]
        omega
      omega

/-- Exact Bob-start $(a, 1)$-MCT threshold on rectangular grid graphs
$P_n \mathbin{\square} P_m$ for $2 \le n \le m$: $a_1'(P_2 \mathbin{\square} P_2) = 2$,
$a_1'(P_2 \mathbin{\square} P_m) = 3$ for $m \ge 3$, and
$a_1'(P_n \mathbin{\square} P_m) = 4$ for $3 \le n \le m$. -/
theorem mctBobStartThreshold_pathGraph_boxProd_pathGraph {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    mctBobStartThreshold (pathGraph n □ pathGraph m) 1 =
      if n = 2 ∧ m = 2 then 2 else if n = 2 then 3 else 4 := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  rw [mctBobStartThreshold_eq_maxDegree (cliqueFree_three_pathGraph_boxProd_pathGraph n m)
    (not_isIsolated_pathGraph_boxProd_pathGraph hn)]
  exact maxDegree_pathGraph_boxProd_pathGraph_eq hn hnm

/-- Equivalent Alice-start $(a, 1)$-MCT threshold formula stated directly on
`Combinatorics.Grid.rectGridGraph n m` for $2 \le n \le m$. -/
theorem mctAliceThreshold_rectGridGraph {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    mctAliceThreshold (Combinatorics.Grid.rectGridGraph n m) 1 =
      if (n = 2 ∧ m ≤ 5) ∨ (n = 3 ∧ m ≤ 4) then 2
      else if (n = 2 ∧ 6 ≤ m) ∨ (n = 3 ∧ 5 ≤ m ∧ m ≤ 11) ∨
        (n = 4 ∧ 4 ≤ m ∧ m ≤ 7) ∨ (n = 5 ∧ m = 5) then 3
      else 4 := by
  rw [Iso.mctAliceThreshold_eq (Combinatorics.Grid.rectGridIsoBoxProd n m) 1]
  exact mctAliceThreshold_pathGraph_boxProd_pathGraph hn hnm

/-- Equivalent Bob-start $(a, 1)$-MCT threshold formula stated directly on
`Combinatorics.Grid.rectGridGraph n m` for $2 \le n \le m$. -/
theorem mctBobStartThreshold_rectGridGraph {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    mctBobStartThreshold (Combinatorics.Grid.rectGridGraph n m) 1 =
      if n = 2 ∧ m = 2 then 2 else if n = 2 then 3 else 4 := by
  rw [Iso.mctBobStartThreshold_eq (Combinatorics.Grid.rectGridIsoBoxProd n m) 1]
  exact mctBobStartThreshold_pathGraph_boxProd_pathGraph hn hnm

end MainTheorem

/-! ### 6. Concrete Representative Witnesses -/

section Witnesses

/-- On $P_2 \mathbin{\square} P_5$, Alice's Alice-start threshold satisfies
$a_1(P_2 \mathbin{\square} P_5) = 2$. -/
theorem mctAliceThreshold_pathGraph_two_boxProd_pathGraph_five :
    mctAliceThreshold (pathGraph 2 □ pathGraph 5) 1 = 2 := by
  simpa using mctAliceThreshold_pathGraph_boxProd_pathGraph (n := 2) (m := 5) (by omega) (by omega)

/-- On $P_2 \mathbin{\square} P_6$, Alice's Alice-start threshold jumps to
$a_1(P_2 \mathbin{\square} P_6) = 3$. -/
theorem mctAliceThreshold_pathGraph_two_boxProd_pathGraph_six :
    mctAliceThreshold (pathGraph 2 □ pathGraph 6) 1 = 3 := by
  simpa using mctAliceThreshold_pathGraph_boxProd_pathGraph (n := 2) (m := 6) (by omega) (by omega)

/-- On $P_3 \mathbin{\square} P_4$, Alice's Alice-start threshold satisfies
$a_1(P_3 \mathbin{\square} P_4) = 2$. -/
theorem mctAliceThreshold_pathGraph_three_boxProd_pathGraph_four :
    mctAliceThreshold (pathGraph 3 □ pathGraph 4) 1 = 2 := by
  simpa using mctAliceThreshold_pathGraph_boxProd_pathGraph (n := 3) (m := 4) (by omega) (by omega)

/-- On $P_3 \mathbin{\square} P_{11}$, Alice's Alice-start threshold satisfies
$a_1(P_3 \mathbin{\square} P_{11}) = 3$. -/
theorem mctAliceThreshold_pathGraph_three_boxProd_pathGraph_eleven :
    mctAliceThreshold (pathGraph 3 □ pathGraph 11) 1 = 3 := by
  simpa using mctAliceThreshold_pathGraph_boxProd_pathGraph (n := 3) (m := 11) (by omega) (by omega)

/-- On $P_3 \mathbin{\square} P_{12}$, Alice's Alice-start threshold jumps to
$a_1(P_3 \mathbin{\square} P_{12}) = 4$. -/
theorem mctAliceThreshold_pathGraph_three_boxProd_pathGraph_twelve :
    mctAliceThreshold (pathGraph 3 □ pathGraph 12) 1 = 4 := by
  simpa using mctAliceThreshold_pathGraph_boxProd_pathGraph (n := 3) (m := 12) (by omega) (by omega)

/-- On $P_4 \mathbin{\square} P_7$, Alice's Alice-start threshold satisfies
$a_1(P_4 \mathbin{\square} P_7) = 3$. -/
theorem mctAliceThreshold_pathGraph_four_boxProd_pathGraph_seven :
    mctAliceThreshold (pathGraph 4 □ pathGraph 7) 1 = 3 := by
  simpa using mctAliceThreshold_pathGraph_boxProd_pathGraph (n := 4) (m := 7) (by omega) (by omega)

/-- On $P_5 \mathbin{\square} P_5$, Alice's Alice-start threshold satisfies
$a_1(P_5 \mathbin{\square} P_5) = 3$. -/
theorem mctAliceThreshold_pathGraph_five_boxProd_pathGraph_five :
    mctAliceThreshold (pathGraph 5 □ pathGraph 5) 1 = 3 := by
  simpa using mctAliceThreshold_pathGraph_boxProd_pathGraph (n := 5) (m := 5) (by omega) (by omega)

/-- On $P_5 \mathbin{\square} P_6$, Alice's Alice-start threshold jumps to
$a_1(P_5 \mathbin{\square} P_6) = 4$. -/
theorem mctAliceThreshold_pathGraph_five_boxProd_pathGraph_six :
    mctAliceThreshold (pathGraph 5 □ pathGraph 6) 1 = 4 := by
  simpa using mctAliceThreshold_pathGraph_boxProd_pathGraph (n := 5) (m := 6) (by omega) (by omega)

/-- On $P_2 \mathbin{\square} P_2$, Alice's Bob-start threshold satisfies
$a_1'(P_2 \mathbin{\square} P_2) = 2$. -/
theorem mctBobStartThreshold_pathGraph_two_boxProd_pathGraph_two :
    mctBobStartThreshold (pathGraph 2 □ pathGraph 2) 1 = 2 := by
  simpa using
    mctBobStartThreshold_pathGraph_boxProd_pathGraph (n := 2) (m := 2) (by omega) (by omega)

/-- On $P_2 \mathbin{\square} P_3$, Alice's Bob-start threshold satisfies
$a_1'(P_2 \mathbin{\square} P_3) = 3$. -/
theorem mctBobStartThreshold_pathGraph_two_boxProd_pathGraph_three :
    mctBobStartThreshold (pathGraph 2 □ pathGraph 3) 1 = 3 := by
  simpa using
    mctBobStartThreshold_pathGraph_boxProd_pathGraph (n := 2) (m := 3) (by omega) (by omega)

/-- On $P_3 \mathbin{\square} P_3$, Alice's Bob-start threshold satisfies
$a_1'(P_3 \mathbin{\square} P_3) = 4$. -/
theorem mctBobStartThreshold_pathGraph_three_boxProd_pathGraph_three :
    mctBobStartThreshold (pathGraph 3 □ pathGraph 3) 1 = 4 := by
  simpa using
    mctBobStartThreshold_pathGraph_boxProd_pathGraph (n := 3) (m := 3) (by omega) (by omega)

end Witnesses

end Papers.arxiv_2207_03203
