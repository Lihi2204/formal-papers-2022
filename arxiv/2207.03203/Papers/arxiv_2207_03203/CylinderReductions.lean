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
# Cylinder Graph Reductions for the Monochromatic Clique Transversal Game

Formalization of the triangle-free cylinder threshold formulas and interior-cylinder domination
reduction from Section 4.2 of
Csilla Bujtás, Pakanun Dokyeesun, and Sandi Klavžar, *Thresholds for the monochromatic clique
transversal game* (`arXiv:2207.03203v1`), proved from first principles under standard Lean axioms.

For $n \ge 4$ and $m \ge 2$, the cylinder graph $C_n \mathbin{\square} P_m$
(`cycleGraph n □ pathGraph m`) is triangle-free and isolate-free:
- On the prism graph $C_n \mathbin{\square} P_2$ ($n \ge 4$), the Alice-start $(a, 1)$-MCT
  threshold equals $2$ for $n = 4$ (witnessed by deleting two opposite vertices across the two
  $C_4$-layers) and $3$ for $n \ge 5$ (since no $2$-element vertex set can dominate $2n \ge 10$
  vertices of degree $3$).
- The Bob-start $(a, 1)$-MCT threshold equals $\Delta(C_n \mathbin{\square} P_m)$, giving $3$ when
  $m = 2$ and $4$ when $m \ge 3$.
- When $n \ge 4$ and $m \ge 3$, closed-neighborhood counting rules out threshold $\le 2$ (as two
  vertices cover at most $10 < 12 \le nm$ vertices), so $a_1(C_n \mathbin{\square} P_m) > 2$;
  moreover, $a_1(C_n \mathbin{\square} P_m) = 3$ holds if and only if the interior cylinder
  $C_n \mathbin{\square} P_{m - 2}$ obtained by deleting the two boundary $C_n$-layers satisfies
  $\gamma(C_n \mathbin{\square} P_{m - 2}) \le 3$.

## Main declarations

- **Prism thresholds**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_boxProd_pathGraph_two`.
- **Bob-start cylinder thresholds**:
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_of_four_le`.
- **Interior-cylinder domination reduction**:
  `Papers.arxiv_2207_03203.two_lt_mctAliceThreshold_cycleGraph_boxProd_pathGraph`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_boxProd_pathGraph_eq_three_iff`.

## Source correspondence

- `main.tex` (Section 4.2, lines 540–585):
  - :
    `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_boxProd_pathGraph_two`.
  - :
    `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_of_four_le`.
  - :
    `Papers.arxiv_2207_03203.two_lt_mctAliceThreshold_cycleGraph_boxProd_pathGraph`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_boxProd_pathGraph_eq_three_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03203

open SimpleGraph
open scoped Papers.arxiv_2207_03203

/-! ### 1. Triangle-Freeness, Non-Isolation, and Degree Formulas on Cylinders -/

section StructuralHelpers

private lemma not_cliqueFree_three_of_adj {V : Type*} {G : SimpleGraph V}
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : ¬ G.CliqueFree 3 := by
  classical
  intro hG
  refine hG {a, b, c} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact hab | exact hac | exact hbc |
        exact hab.symm | exact hac.symm | exact hbc.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc.ne]
    · simp [hab.ne, hac.ne]

private lemma cliqueFree_three_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).CliqueFree 3 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have hadj_uv : (cycleGraph (r + 4)).Adj u v := ht.isClique (by simp) (by simp) huv
  have hadj_uw : (cycleGraph (r + 4)).Adj u w := ht.isClique (by simp) (by simp) huw
  have hadj_vw : (cycleGraph (r + 4)).Adj v w := ht.isClique (by simp) (by simp) hvw
  have hv_mem : v ∈ ({u - 1, u + 1} : Set (Fin (r + 4))) := by
    rw [← cycleGraph_neighborSet]
    exact hadj_uv
  have hw_mem : w ∈ ({u - 1, u + 1} : Set (Fin (r + 4))) := by
    rw [← cycleGraph_neighborSet]
    exact hadj_uw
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

private lemma cliqueFree_three_pathGraph (m : ℕ) : (pathGraph m).CliqueFree 3 := by
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have hadj_uv : (pathGraph m).Adj u v := ht.isClique (by simp) (by simp) huv
  have hadj_uw : (pathGraph m).Adj u w := ht.isClique (by simp) (by simp) huw
  have hadj_vw : (pathGraph m).Adj v w := ht.isClique (by simp) (by simp) hvw
  rw [pathGraph_adj] at hadj_uv hadj_uw hadj_vw
  omega

private lemma cliqueFree_three_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3) : (G □ H).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, ht_eq⟩ := Finset.card_eq_three.mp ht.card_eq
  subst ht_eq
  have hadj_xy : (G □ H).Adj x y := ht.isClique (by simp) (by simp) hxy
  have hadj_xz : (G □ H).Adj x z := ht.isClique (by simp) (by simp) hxz
  have hadj_yz : (G □ H).Adj y z := ht.isClique (by simp) (by simp) hyz
  rw [boxProd_adj] at hadj_xy hadj_xz hadj_yz
  rcases hadj_xy with ⟨hG_xy, h2_xy⟩ | ⟨hH_xy, h1_xy⟩
  · have h2_xz : x.2 = z.2 := by
      rcases hadj_xz with ⟨_, h⟩ | ⟨_, h1⟩
      · exact h
      · rcases hadj_yz with ⟨_, h⟩ | ⟨_, h1'⟩
        · exact h2_xy.trans h
        · exact absurd (h1.trans h1'.symm) hG_xy.ne
    have h1_xz : x.1 ≠ z.1 := fun h ↦ hxz (Prod.ext h h2_xz)
    have h1_yz : y.1 ≠ z.1 := fun h ↦ hyz (Prod.ext h (h2_xy.symm.trans h2_xz))
    have hG_xz : G.Adj x.1 z.1 := hadj_xz.elim (fun h ↦ h.1) fun ⟨_, h⟩ ↦ absurd h h1_xz
    have hG_yz : G.Adj y.1 z.1 := hadj_yz.elim (fun h ↦ h.1) fun ⟨_, h⟩ ↦ absurd h h1_yz
    exact not_cliqueFree_three_of_adj hG_xy hG_xz hG_yz hG
  · have h1_xz : x.1 = z.1 := by
      rcases hadj_xz with ⟨_, h2⟩ | ⟨_, h⟩
      · rcases hadj_yz with ⟨_, h2'⟩ | ⟨_, h⟩
        · exact absurd (h2.trans h2'.symm) hH_xy.ne
        · exact h1_xy.trans h
      · exact h
    have h2_xz : x.2 ≠ z.2 := fun h ↦ hxz (Prod.ext h1_xz h)
    have h2_yz : y.2 ≠ z.2 := fun h ↦ hyz (Prod.ext (h1_xy.symm.trans h1_xz) h)
    have hH_xz : H.Adj x.2 z.2 := hadj_xz.elim (fun ⟨_, h⟩ ↦ absurd h h2_xz) fun h ↦ h.1
    have hH_yz : H.Adj y.2 z.2 := hadj_yz.elim (fun ⟨_, h⟩ ↦ absurd h h2_yz) fun h ↦ h.1
    exact not_cliqueFree_three_of_adj hH_xy hH_xz hH_yz hH

private lemma cliqueFree_three_cycleGraph_boxProd_pathGraph {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    (cycleGraph n □ pathGraph m).CliqueFree 3 :=
  cliqueFree_three_boxProd (cliqueFree_three_cycleGraph hn) (cliqueFree_three_pathGraph m)

private lemma not_isIsolated_cycleGraph {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ¬ (cycleGraph n).IsIsolated i := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  intro hiso
  exact hiso (i + 1) (cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left i 1)))

private lemma not_isIsolated_cycleGraph_boxProd_pathGraph {n m : ℕ} (hn : 3 ≤ n)
    (v : Fin n × Fin m) : ¬ (cycleGraph n □ pathGraph m).IsIsolated v := by
  intro hiso
  apply not_isIsolated_cycleGraph hn v.1
  intro u hadj
  exact hiso (u, v.2) (boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩))

private lemma degree_cycleGraph_eq_two {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).degree i = 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma degree_pathGraph_eq {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    (pathGraph m).degree j = if j.val = 0 ∨ j.val = m - 1 then 1 else 2 := by
  rw [← card_neighborFinset_eq_degree]
  split_ifs with hbd
  · rcases hbd with h0 | hlast
    · have hEq : (pathGraph m).neighborFinset j = {⟨1, by omega⟩} := by
        ext w
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hEq, Finset.card_singleton]
    · have hEq : (pathGraph m).neighborFinset j = {⟨m - 2, by omega⟩} := by
        ext w
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hEq, Finset.card_singleton]
  · have hEq : (pathGraph m).neighborFinset j =
        {⟨j.val - 1, by omega⟩, ⟨j.val + 1, by omega⟩} := by
      ext w
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    have hne : (⟨j.val - 1, by omega⟩ : Fin m) ≠ ⟨j.val + 1, by omega⟩ := by
      rw [ne_eq, Fin.ext_iff]
      simp only
      omega
    rw [hEq, Finset.card_pair hne]

private lemma degree_pathGraph_of_interior {m : ℕ} (hm : 3 ≤ m) {j : Fin m}
    (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ m - 2) : (pathGraph m).degree j = 2 := by
  rw [degree_pathGraph_eq (by omega) j]
  split_ifs with h <;> omega

private lemma degree_cycleGraph_boxProd_pathGraph_two {n : ℕ} (hn : 3 ≤ n)
    (v : Fin n × Fin 2) : (cycleGraph n □ pathGraph 2).degree v = 3 := by
  rw [degree_boxProd, degree_cycleGraph_eq_two hn v.1, degree_pathGraph_two v.2]

private lemma three_le_degree_cycleGraph_boxProd_pathGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    (v : Fin n × Fin m) : 3 ≤ (cycleGraph n □ pathGraph m).degree v := by
  rw [degree_boxProd, degree_cycleGraph_eq_two hn v.1, degree_pathGraph_eq hm v.2]
  split_ifs <;> omega

private lemma degree_le_maxDegree_fintype {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) [Fintype (G.neighborSet v)] :
    G.degree v ≤ G.maxDegree := by
  have h : G.degree v = @degree V G v (Subtype.fintype _) :=
    congrArg (@degree V G v) (Subsingleton.elim _ _)
  exact h ▸ G.degree_le_maxDegree v

private lemma maxDegree_cycleGraph_boxProd_pathGraph_eq {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) :
    (cycleGraph n □ pathGraph m).maxDegree = if m = 2 then 3 else 4 := by
  split_ifs with hm2
  · subst hm2
    refine le_antisymm (maxDegree_cycleGraph_boxProd_pathGraph_two_le_three n) ?_
    let v : Fin n × Fin 2 := (⟨0, by omega⟩, 0)
    have hdeg : (cycleGraph n □ pathGraph 2).degree v = 3 :=
      degree_cycleGraph_boxProd_pathGraph_two hn v
    exact hdeg ▸ degree_le_maxDegree_fintype (cycleGraph n □ pathGraph 2) v
  · have hm3 : 3 ≤ m := by omega
    refine le_antisymm (maxDegree_cycleGraph_boxProd_pathGraph_le_four n m) ?_
    let v : Fin n × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
    have hdeg : (cycleGraph n □ pathGraph m).degree v = 4 := by
      rw [degree_boxProd, degree_cycleGraph_eq_two hn v.1,
        degree_pathGraph_of_interior hm3 (by simp [v]) (by simp only [v]; omega)]
    exact hdeg ▸ degree_le_maxDegree_fintype (cycleGraph n □ pathGraph m) v

/-! ### 2. Induced-Complement Degree and Domination-Forcing Helpers -/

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

private lemma isDominatingSet_of_maxDegree_induce_compl_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [∀ w, Fintype (G.neighborSet w)]
    {X : Finset V} {d : ℕ} (hdeg : ∀ u : V, d + 1 ≤ G.degree u)
    (hmax : (G.induce ((Xᶜ : Finset V) : Set V)).maxDegree ≤ d) :
    G.IsDominatingSet (X : Set V) := by
  rw [isDominatingSet_iff]
  intro u huX
  have huX' : u ∉ X := Finset.mem_coe.not.mp huX
  have hle := (maxDegree_induce_compl_le_iff G X d).mp hmax u huX'
  have hdu := hdeg u
  have hpos : 0 < (G.neighborFinset u ∩ X).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hux, hxX⟩ := Finset.mem_inter.mp hx
  exact ⟨x, Finset.mem_coe.mpr hxX, (mem_neighborFinset G u x).mp hux⟩

end StructuralHelpers

/-! ### 3. Prism Graphs $C_n \mathbin{\square} P_2$ and Bob-Start Cylinder Thresholds -/

section PrismAndBobStart

private lemma cycleGraph_four_boxProd_pathGraph_two_dom_witness :
    ∀ u : Fin 4 × Fin 2,
      u ∈ ({(0, 0), (2, 1)} : Finset (Fin 4 × Fin 2)) ∨
        ∃ x ∈ ({(0, 0), (2, 1)} : Finset (Fin 4 × Fin 2)),
          (cycleGraph 4 □ pathGraph 2).Adj u x := by
  decide

private lemma mctAliceThreshold_cycleGraph_four_boxProd_pathGraph_two :
    mctAliceThreshold (cycleGraph 4 □ pathGraph 2) 1 = 2 := by
  have htf := cliqueFree_three_cycleGraph_boxProd_pathGraph (le_rfl : 4 ≤ 4) 2
  have hiso := not_isIsolated_cycleGraph_boxProd_pathGraph (m := 2) (by omega : 3 ≤ 4)
  refine le_antisymm ?_ ?_
  · let X : Finset (Fin 4 × Fin 2) := {(0, 0), (2, 1)}
    refine (mctAliceThreshold_le_max_maxDegree_induce_compl htf hiso X).trans (max_le ?_ ?_)
    · rw [maxDegree_induce_compl_le_iff]
      intro u huX
      rw [degree_cycleGraph_boxProd_pathGraph_two (by omega) u]
      rcases cycleGraph_four_boxProd_pathGraph_two_dom_witness u with hmem | ⟨x, hxX, hadj⟩
      · exact absurd hmem huX
      · have hpos : 1 ≤ ((cycleGraph 4 □ pathGraph 2).neighborFinset u ∩ X).card :=
          Finset.card_pos.mpr
            ⟨x, Finset.mem_inter.mpr ⟨(mem_neighborFinset _ u x).mpr hadj, hxX⟩⟩
        omega
    · decide
  · by_contra! hlt
    have hle1 : mctAliceThreshold (cycleGraph 4 □ pathGraph 2) 1 ≤ 1 := by omega
    rw [mctAliceThreshold_le_iff_of_cliqueFree_three htf hiso] at hle1
    obtain ⟨X, hX⟩ := hle1
    have hdeg1 :
        (((cycleGraph 4 □ pathGraph 2).induce
          ((Xᶜ : Finset (Fin 4 × Fin 2)) : Set (Fin 4 × Fin 2))).maxDegree) ≤ 1 :=
      (le_max_left _ _).trans hX
    have hcard1 : X.card ≤ 1 := (le_max_right _ _).trans hX
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have h3 : (cycleGraph 4 □ pathGraph 2).degree (0, 0) = 3 :=
        degree_cycleGraph_boxProd_pathGraph_two (by omega) (0, 0)
      have hle := degree_le_maxDegree_induce_compl_of_disjoint (cycleGraph 4 □ pathGraph 2)
        (X := ∅) (u := (0, 0)) (by simp) (by simp)
      omega
    · have hx_only : ∀ y ∈ X, y = x := fun y hy ↦ Finset.card_le_one.mp hcard1 y hy x hx
      let u : Fin 4 × Fin 2 := (x.1 + 1, x.2 + 1)
      have hu1 : u.1 ≠ x.1 := by
        have h4 : ∀ a : Fin 4, a + 1 ≠ a := by decide
        exact h4 x.1
      have hu2 : u.2 ≠ x.2 := by
        have h2 : ∀ b : Fin 2, b + 1 ≠ b := by decide
        exact h2 x.2
      have huX : u ∉ X := fun huX ↦ hu1 (congrArg Prod.fst (hx_only u huX))
      have hadj : ∀ y ∈ X, ¬ (cycleGraph 4 □ pathGraph 2).Adj u y := by
        intro y hy hadj
        rw [hx_only y hy, boxProd_adj] at hadj
        exact hadj.elim (fun h ↦ hu2 h.2) (fun h ↦ hu1 h.2)
      have h3 : (cycleGraph 4 □ pathGraph 2).degree u = 3 :=
        degree_cycleGraph_boxProd_pathGraph_two (by omega) u
      have hle := degree_le_maxDegree_induce_compl_of_disjoint
        (cycleGraph 4 □ pathGraph 2) huX hadj
      omega

private lemma three_le_mctAliceThreshold_cycleGraph_boxProd_pathGraph_two {n : ℕ} (hn : 5 ≤ n) :
    3 ≤ mctAliceThreshold (cycleGraph n □ pathGraph 2) 1 := by
  let _ : Nonempty (Fin n × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  by_contra! hlt
  have hle2 : mctAliceThreshold (cycleGraph n □ pathGraph 2) 1 ≤ 2 := by omega
  rw [mctAliceThreshold_le_iff_of_cliqueFree_three
    (cliqueFree_three_cycleGraph_boxProd_pathGraph (by omega) 2)
    (not_isIsolated_cycleGraph_boxProd_pathGraph (by omega))] at hle2
  obtain ⟨X, hX⟩ := hle2
  have hdeg2 :
      (((cycleGraph n □ pathGraph 2).induce
        ((Xᶜ : Finset (Fin n × Fin 2)) : Set (Fin n × Fin 2))).maxDegree) ≤ 2 :=
    (le_max_left _ _).trans hX
  have hcard2 : X.card ≤ 2 := (le_max_right _ _).trans hX
  have hdom : (cycleGraph n □ pathGraph 2).IsDominatingSet (X : Set (Fin n × Fin 2)) :=
    isDominatingSet_of_maxDegree_induce_compl_le
      (fun u ↦ (degree_cycleGraph_boxProd_pathGraph_two (by omega) u).symm.le) hdeg2
  have hcov := card_univ_le_sum_card_closedNeighborFinset_of_isDominatingSet hdom
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcov
  have hsum :
      ∑ v ∈ X, ((cycleGraph n □ pathGraph 2).closedNeighborFinset v).card ≤ X.card * 4 := by
    calc ∑ v ∈ X, ((cycleGraph n □ pathGraph 2).closedNeighborFinset v).card
        ≤ ∑ _v ∈ X, ((cycleGraph n □ pathGraph 2).maxDegree + 1) :=
          Finset.sum_le_sum fun v _ ↦
            card_closedNeighborFinset_le_maxDegree_add_one (cycleGraph n □ pathGraph 2) v
      _ = X.card * ((cycleGraph n □ pathGraph 2).maxDegree + 1) := by simp
      _ ≤ X.card * 4 := Nat.mul_le_mul_left _
          (Nat.succ_le_succ (maxDegree_cycleGraph_boxProd_pathGraph_two_le_three n))
  omega

/-- Alice-start $(a, 1)$-MCT threshold on the prism graph $C_n \mathbin{\square} P_2$ for
$n \ge 4$: $a_1(C_4 \mathbin{\square} P_2) = 2$, and $a_1(C_n \mathbin{\square} P_2) = 3$ for
$n \ge 5$. -/
theorem mctAliceThreshold_cycleGraph_boxProd_pathGraph_two {n : ℕ} (hn : 4 ≤ n) :
    mctAliceThreshold (cycleGraph n □ pathGraph 2) 1 = if n = 4 then 2 else 3 := by
  split_ifs with hn4
  · subst hn4
    exact mctAliceThreshold_cycleGraph_four_boxProd_pathGraph_two
  · have hn5 : 5 ≤ n := by omega
    let _ : Nonempty (Fin n × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
    have hle3 : mctAliceThreshold (cycleGraph n □ pathGraph 2) 1 ≤ 3 :=
      (mctAliceThreshold_le_maxDegree_of_cliqueFree_three
        (cliqueFree_three_cycleGraph_boxProd_pathGraph hn 2)
        (not_isIsolated_cycleGraph_boxProd_pathGraph (by omega))).trans
        (maxDegree_cycleGraph_boxProd_pathGraph_two_le_three n)
    exact le_antisymm hle3 (three_le_mctAliceThreshold_cycleGraph_boxProd_pathGraph_two hn5)

/-- Bob-start $(a, 1)$-MCT threshold on the cylinder graph $C_n \mathbin{\square} P_m$ for
$n \ge 4$ and $m \ge 2$: $a_1'(C_n \mathbin{\square} P_2) = 3$, and
$a_1'(C_n \mathbin{\square} P_m) = 4$ for $m \ge 3$. -/
theorem mctBobStartThreshold_cycleGraph_of_four_le {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m) :
    mctBobStartThreshold (cycleGraph n □ pathGraph m) 1 = if m = 2 then 3 else 4 := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  rw [mctBobStartThreshold_eq_maxDegree (cliqueFree_three_cycleGraph_boxProd_pathGraph hn m)
    (not_isIsolated_cycleGraph_boxProd_pathGraph (by omega)),
    maxDegree_cycleGraph_boxProd_pathGraph_eq (by omega) hm]

end PrismAndBobStart

/-! ### 4. Interior-Cylinder Domination Reduction -/

section InteriorCylinderReduction

private def clampInteriorCoord {m : ℕ} (hm : 3 ≤ m) (j : Fin m) : Fin (m - 2) :=
  ⟨min (max j.val 1 - 1) (m - 3), by omega⟩

@[simp]
private lemma val_clampInteriorCoord {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    (clampInteriorCoord hm j).val = min (max j.val 1 - 1) (m - 3) := rfl

private def liftInteriorCyl {n m : ℕ} (hm : 3 ≤ m)
    (p : Fin n × Fin (m - 2)) : Fin n × Fin m :=
  (p.1, ⟨p.2.val + 1, by omega⟩)

@[simp]
private lemma fst_liftInteriorCyl {n m : ℕ} (hm : 3 ≤ m) (p : Fin n × Fin (m - 2)) :
    (liftInteriorCyl hm p).1 = p.1 := rfl

@[simp]
private lemma val_snd_liftInteriorCyl {n m : ℕ} (hm : 3 ≤ m) (p : Fin n × Fin (m - 2)) :
    (liftInteriorCyl hm p).2.val = p.2.val + 1 := rfl

private lemma clampInteriorCyl_rel {n m : ℕ} (hm : 3 ≤ m)
    (p₀ : Fin n × Fin (m - 2)) (x : Fin n × Fin m)
    (h : liftInteriorCyl hm p₀ = x ∨
      (cycleGraph n □ pathGraph m).Adj (liftInteriorCyl hm p₀) x) :
    p₀ = (x.1, clampInteriorCoord hm x.2) ∨
      (cycleGraph n □ pathGraph (m - 2)).Adj p₀ (x.1, clampInteriorCoord hm x.2) := by
  rcases h with hEq | hadj
  · left
    have h1 : p₀.1 = x.1 := congrArg Prod.fst hEq
    have h2 : p₀.2.val + 1 = x.2.val := by
      simpa using congrArg (fun q : Fin n × Fin m ↦ q.2.val) hEq
    exact Prod.ext h1 (Fin.ext (by simp only [val_clampInteriorCoord]; omega))
  · rw [boxProd_adj, pathGraph_adj] at hadj
    simp only [fst_liftInteriorCyl, val_snd_liftInteriorCyl] at hadj
    rcases hadj with ⟨hadj1, hEq2⟩ | ⟨hadj2, hEq1⟩
    · right
      have h2 : p₀.2.val + 1 = x.2.val := by simpa using congrArg Fin.val hEq2
      have hc2 : p₀.2 = clampInteriorCoord hm x.2 :=
        Fin.ext (by simp only [val_clampInteriorCoord]; omega)
      exact boxProd_adj.mpr (Or.inl ⟨hadj1, hc2⟩)
    · by_cases hc2 : p₀.2.val = (clampInteriorCoord hm x.2).val
      · left
        exact Prod.ext hEq1 (Fin.ext hc2)
      · right
        rw [boxProd_adj, pathGraph_adj]
        refine Or.inr ⟨?_, hEq1⟩
        simp only [val_clampInteriorCoord] at hc2 ⊢
        omega

/-- For $n \ge 4$ and $m \ge 3$, the Alice-start $(a, 1)$-MCT threshold on the cylinder graph
$C_n \mathbin{\square} P_m$ is strictly greater than $2$. -/
theorem two_lt_mctAliceThreshold_cycleGraph_boxProd_pathGraph {n m : ℕ} (hn : 4 ≤ n)
    (hm : 3 ≤ m) :
    2 < mctAliceThreshold (cycleGraph n □ pathGraph m) 1 := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  by_contra! hle2
  rw [mctAliceThreshold_le_iff_of_cliqueFree_three
    (cliqueFree_three_cycleGraph_boxProd_pathGraph hn m)
    (not_isIsolated_cycleGraph_boxProd_pathGraph (by omega))] at hle2
  obtain ⟨X, hX⟩ := hle2
  have hdeg2 :
      (((cycleGraph n □ pathGraph m).induce
        ((Xᶜ : Finset (Fin n × Fin m)) : Set (Fin n × Fin m))).maxDegree) ≤ 2 :=
    (le_max_left _ _).trans hX
  have hcard2 : X.card ≤ 2 := (le_max_right _ _).trans hX
  have hdom : (cycleGraph n □ pathGraph m).IsDominatingSet (X : Set (Fin n × Fin m)) :=
    isDominatingSet_of_maxDegree_induce_compl_le
      (three_le_degree_cycleGraph_boxProd_pathGraph (by omega) (by omega)) hdeg2
  have hcov := card_univ_le_sum_card_closedNeighborFinset_of_isDominatingSet hdom
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcov
  have hsum :
      ∑ v ∈ X, ((cycleGraph n □ pathGraph m).closedNeighborFinset v).card ≤ X.card * 5 := by
    calc ∑ v ∈ X, ((cycleGraph n □ pathGraph m).closedNeighborFinset v).card
        ≤ ∑ _v ∈ X, ((cycleGraph n □ pathGraph m).maxDegree + 1) :=
          Finset.sum_le_sum fun v _ ↦
            card_closedNeighborFinset_le_maxDegree_add_one (cycleGraph n □ pathGraph m) v
      _ = X.card * ((cycleGraph n □ pathGraph m).maxDegree + 1) := by simp
      _ ≤ X.card * 5 := Nat.mul_le_mul_left _
          (Nat.succ_le_succ (maxDegree_cycleGraph_boxProd_pathGraph_le_four n m))
  have h12 : 12 ≤ n * m := Nat.mul_le_mul hn hm
  omega

private lemma mctAliceThreshold_cycleGraph_boxProd_pathGraph_le_three_iff {n m : ℕ}
    (hn : 4 ≤ n) (hm : 3 ≤ m) :
    mctAliceThreshold (cycleGraph n □ pathGraph m) 1 ≤ 3 ↔
      (cycleGraph n □ pathGraph (m - 2)).dominationNumber ≤ 3 := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  rw [mctAliceThreshold_le_iff_of_cliqueFree_three
    (cliqueFree_three_cycleGraph_boxProd_pathGraph hn m)
    (not_isIsolated_cycleGraph_boxProd_pathGraph (by omega))]
  refine ⟨fun ⟨X, hX⟩ ↦ ?_, fun hdom ↦ ?_⟩
  · have hdeg3 :
        (((cycleGraph n □ pathGraph m).induce
          ((Xᶜ : Finset (Fin n × Fin m)) : Set (Fin n × Fin m))).maxDegree) ≤ 3 :=
      (le_max_left _ _).trans hX
    have hcard3 : X.card ≤ 3 := (le_max_right _ _).trans hX
    let clamp : Fin n × Fin m → Fin n × Fin (m - 2) :=
      fun x ↦ (x.1, clampInteriorCoord hm x.2)
    let T : Finset (Fin n × Fin (m - 2)) := X.image clamp
    have hTdom :
        (cycleGraph n □ pathGraph (m - 2)).IsDominatingSet
          (T : Set (Fin n × Fin (m - 2))) := by
      rw [isDominatingSet_iff]
      intro p₀ hp₀T
      let u : Fin n × Fin m := liftInteriorCyl hm p₀
      have hu2 : u.2.val = p₀.2.val + 1 := rfl
      have huX : u ∉ X := fun huX ↦ by
        rcases clampInteriorCyl_rel hm p₀ u (Or.inl rfl) with hEq | hadj
        · exact hp₀T (Finset.mem_coe.mpr (hEq ▸ Finset.mem_image_of_mem clamp huX))
        · have hEq : clamp u = p₀ :=
            Prod.ext rfl (Fin.ext (by simp only [clamp, val_clampInteriorCoord, hu2]; omega))
          exact (cycleGraph n □ pathGraph (m - 2)).loopless.irrefl p₀ (hEq ▸ hadj)
      have hdeg_u : (cycleGraph n □ pathGraph m).degree u = 4 := by
        rw [degree_boxProd, degree_cycleGraph_eq_two (by omega) u.1,
          degree_pathGraph_of_interior hm (by rw [hu2]; omega) (by rw [hu2]; omega)]
      have hle_u := (maxDegree_induce_compl_le_iff (cycleGraph n □ pathGraph m) X 3).mp hdeg3 u huX
      have hpos : 0 < ((cycleGraph n □ pathGraph m).neighborFinset u ∩ X).card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      obtain ⟨hux, hxX⟩ := Finset.mem_inter.mp hx
      have hadj : (cycleGraph n □ pathGraph m).Adj u x := (mem_neighborFinset _ u x).mp hux
      have hxT : clamp x ∈ (T : Set (Fin n × Fin (m - 2))) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem clamp hxX)
      rcases clampInteriorCyl_rel hm p₀ x (Or.inr hadj) with hEq | hadj_int
      · exact absurd (hEq ▸ hxT) hp₀T
      · exact ⟨clamp x, hxT, hadj_int⟩
    exact ((cycleGraph n □ pathGraph (m - 2)).dominationNumber_le_of_isDominatingSet
      hTdom).trans (Finset.card_image_le.trans hcard3)
  · obtain ⟨S, hS, hScard⟩ :=
      (cycleGraph n □ pathGraph (m - 2)).exists_isDominatingSet_card_eq_dominationNumber
    let X : Finset (Fin n × Fin m) := S.image (liftInteriorCyl hm)
    refine ⟨X, max_le ?_ ?_⟩
    · rw [maxDegree_induce_compl_le_iff]
      intro u huX
      by_cases hbd : u.2.val = 0 ∨ u.2.val = m - 1
      · have hdeg3 : (cycleGraph n □ pathGraph m).degree u = 3 := by
          rw [degree_boxProd, degree_cycleGraph_eq_two (by omega) u.1,
            degree_pathGraph_eq (by omega) u.2, ite_eq_left_iff.mpr fun h ↦ absurd hbd h]
        omega
      · push Not at hbd
        let p₀ : Fin n × Fin (m - 2) := (u.1, ⟨u.2.val - 1, by omega⟩)
        have hlift_p₀ : liftInteriorCyl hm p₀ = u :=
          Prod.ext rfl (Fin.ext (by simp only [val_snd_liftInteriorCyl, p₀]; omega))
        have hp₀S : p₀ ∉ (S : Set (Fin n × Fin (m - 2))) := fun hp₀ ↦
          huX (hlift_p₀ ▸ Finset.mem_image_of_mem (liftInteriorCyl hm) hp₀)
        obtain ⟨q₀, hq₀S, hadj₀⟩ := (isDominatingSet_iff _ _).mp hS p₀ hp₀S
        have hadj_lift : (cycleGraph n □ pathGraph m).Adj u (liftInteriorCyl hm q₀) := by
          rw [← hlift_p₀]
          rw [boxProd_adj, pathGraph_adj] at hadj₀ ⊢
          rcases hadj₀ with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · exact Or.inl ⟨h1, Fin.ext (by simp [congrArg Fin.val h2])⟩
          · refine Or.inr ⟨?_, h1⟩
            simp only [val_snd_liftInteriorCyl]
            omega
        have hq₀X : liftInteriorCyl hm q₀ ∈ X :=
          Finset.mem_image_of_mem (liftInteriorCyl hm) hq₀S
        have hpos : 1 ≤ ((cycleGraph n □ pathGraph m).neighborFinset u ∩ X).card :=
          Finset.card_pos.mpr ⟨liftInteriorCyl hm q₀,
            Finset.mem_inter.mpr ⟨(mem_neighborFinset _ u _).mpr hadj_lift, hq₀X⟩⟩
        have hle4 : (cycleGraph n □ pathGraph m).degree u ≤ 4 :=
          (degree_le_maxDegree_fintype (cycleGraph n □ pathGraph m) u).trans
            (maxDegree_cycleGraph_boxProd_pathGraph_le_four n m)
        omega
    · exact Finset.card_image_le.trans (hScard ▸ hdom)

/-- For $n \ge 4$ and $m \ge 3$, the Alice-start $(a, 1)$-MCT threshold on the cylinder graph
$C_n \mathbin{\square} P_m$ equals $3$ if and only if the interior cylinder
$C_n \mathbin{\square} P_{m - 2}$ has domination number at most $3$. -/
theorem mctAliceThreshold_cycleGraph_boxProd_pathGraph_eq_three_iff {n m : ℕ} (hn : 4 ≤ n)
    (hm : 3 ≤ m) :
    mctAliceThreshold (cycleGraph n □ pathGraph m) 1 = 3 ↔
      (cycleGraph n □ pathGraph (m - 2)).dominationNumber ≤ 3 := by
  have hgt := two_lt_mctAliceThreshold_cycleGraph_boxProd_pathGraph hn hm
  rw [← mctAliceThreshold_cycleGraph_boxProd_pathGraph_le_three_iff hn hm]
  omega

end InteriorCylinderReduction

end Papers.arxiv_2207_03203
