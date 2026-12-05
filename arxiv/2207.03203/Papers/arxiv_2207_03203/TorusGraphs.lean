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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2207_03203.TriangleFree

/-!
# MCT Thresholds for Torus Graphs

Formalization of Section 4.1 of Csilla Bujtás, Pakanun Dokyeesun, and Sandi
Klavžar, *Thresholds for the monochromatic clique transversal game* (`arXiv:2207.03203v1`).

For $3 \le n \le m$, the torus graph $C_n \mathbin{\square} C_m$ (`cycleGraph n □ cycleGraph m`)
is a $4$-regular graph whose Alice-start and Bob-start $(a, 1)$-MCT thresholds are completely
determined across four regimes:
- When $n = m = 3$, $C_3 \mathbin{\square} C_3$ has $6$ maximal $3$-cliques (three row triangles
  and three column triangles) and
  $a_1(C_3 \mathbin{\square} C_3) = a_1'(C_3 \mathbin{\square} C_3) = 1$.
- When $n = 3$ and $m = 4$, each vertex lies in one vertical triangle and two horizontal edges,
  giving $a_1(C_3 \mathbin{\square} C_4) = 2$ and $a_1'(C_3 \mathbin{\square} C_4) = 3$.
- When $n = 3$ and $m \ge 5$, each vertex still lies in three maximal cliques while two
  consecutive empty columns allow Bob to force a vertical triangle in the $(2, 1)$-game, giving
  $a_1(C_3 \mathbin{\square} C_m) = a_1'(C_3 \mathbin{\square} C_m) = 3$.
- When $4 \le n \le m$, $C_n \mathbin{\square} C_m$ is $4$-regular and triangle-free, and any
  $3$-vertex deletion leaves an untouched row and column whose intersection retains degree $4$,
  giving $a_1(C_n \mathbin{\square} C_m) = a_1'(C_n \mathbin{\square} C_m) = 4$.

## Main declarations

- **Complete torus-graph MCT threshold classifications**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_boxProd_cycleGraph`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_boxProd_cycleGraph`.
- **Concrete representative witnesses**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_three_boxProd_cycleGraph_three`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_three_boxProd_cycleGraph_three`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_three_boxProd_cycleGraph_four`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_three_boxProd_cycleGraph_four`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_three_boxProd_cycleGraph_five`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_three_boxProd_cycleGraph_five`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_four_boxProd_cycleGraph_four`,
  `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_four_boxProd_cycleGraph_four`.

## Source correspondence

- `main.tex` (Section 4.1, lines 350–404):
  - :
    `Papers.arxiv_2207_03203.mctAliceThreshold_cycleGraph_boxProd_cycleGraph`,
    `Papers.arxiv_2207_03203.mctBobStartThreshold_cycleGraph_boxProd_cycleGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03203

open SimpleGraph

/-! ### 1. Degree, Non-Isolation, and Triangle-Freeness on Torus Graphs -/

section StructuralHelpers

/-- Decidable adjacency relation on `cycleGraph n □ cycleGraph m`. -/
local instance instDecidableRelCycleGraphBoxProdAdj (n m : ℕ) :
    DecidableRel (cycleGraph n □ cycleGraph m).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((cycleGraph n).Adj x.1 y.1 ∧ x.2 = y.2 ∨ (cycleGraph m).Adj x.2 y.2 ∧ x.1 = y.1))

private lemma makerStep_of_mem {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (hq : 0 < q)
    {ℱ : Set (Finset V)} {M B S : Finset V} (v : V) (hv : v ∈ Finset.univ \ (M ∪ B))
    (hS : S ∈ ℱ) (hSub : S ⊆ M ∪ {v}) :
    Combinatorics.TurnMakerWinsFrom 1 q ℱ true M B :=
  Combinatorics.TurnMakerWinsFrom.makerStep one_pos hq ⟨v, hv⟩ (Finset.singleton_subset_iff.mpr hv)
    (by rw [Finset.card_singleton, Nat.min_eq_left (Finset.Nonempty.card_pos ⟨v, hv⟩)])
    (Combinatorics.TurnMakerWinsFrom.of_mem one_pos hq hS hSub)

private lemma breakerStep_singleton {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ} (hp : 0 < p)
    {ℱ : Set (Finset V)} {M B : Finset V} (v : V) (hv : v ∈ Finset.univ \ (M ∪ B))
    (hNext : Combinatorics.TurnBreakerWinsFrom p 1 ℱ true M (B ∪ {v})) :
    Combinatorics.TurnBreakerWinsFrom p 1 ℱ false M B :=
  Combinatorics.TurnBreakerWinsFrom.breakerStep hp one_pos ⟨v, hv⟩
    (Finset.singleton_subset_iff.mpr hv)
    (by rw [Finset.card_singleton, Nat.min_eq_left (Finset.Nonempty.card_pos ⟨v, hv⟩)]) hNext

private lemma degree_cycleGraph {k : ℕ} (hk : 3 ≤ k) (v : Fin k) :
    (cycleGraph k).degree v = 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma not_isIsolated_cycleGraph {k : ℕ} (hk : 3 ≤ k) (v : Fin k) :
    ¬ (cycleGraph k).IsIsolated v := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  intro hiso
  exact hiso (v + 1) (cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left v 1)))

private lemma not_isIsolated_cycleGraph_boxProd {n m : ℕ} (hn : 3 ≤ n) (x : Fin n × Fin m) :
    ¬ (cycleGraph n □ cycleGraph m).IsIsolated x := by
  intro hiso
  apply not_isIsolated_cycleGraph hn x.1
  intro u hadj
  exact hiso (u, x.2) (boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩))

private lemma degree_cycleGraph_boxProd {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (x : Fin n × Fin m) : (cycleGraph n □ cycleGraph m).degree x = 4 := by
  rw [degree_boxProd, degree_cycleGraph hn x.1, degree_cycleGraph hm x.2]

private lemma degree_le_maxDegree_boxProd {n m : ℕ} (x : Fin n × Fin m)
    [inst : Fintype ((cycleGraph n □ cycleGraph m).neighborSet x)] :
    (cycleGraph n □ cycleGraph m).degree x ≤ (cycleGraph n □ cycleGraph m).maxDegree := by
  rw [Subsingleton.elim inst (Subtype.fintype _)]
  exact (cycleGraph n □ cycleGraph m).degree_le_maxDegree x

private lemma maxDegree_cycleGraph_boxProd {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (cycleGraph n □ cycleGraph m).maxDegree = 4 := by
  refine le_antisymm ?_ ?_
  · refine (cycleGraph n □ cycleGraph m).maxDegree_le_of_forall_degree_le 4 fun x ↦ ?_
    convert (degree_cycleGraph_boxProd hn hm x).le
  · let x₀ : Fin n × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hdeg : (cycleGraph n □ cycleGraph m).degree x₀ = 4 :=
      degree_cycleGraph_boxProd hn hm x₀
    exact hdeg ▸ degree_le_maxDegree_boxProd x₀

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

private lemma cliqueFree_three_cycleGraph_boxProd {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    (cycleGraph n □ cycleGraph m).CliqueFree 3 :=
  cliqueFree_three_boxProd (cliqueFree_three_cycleGraph hn) (cliqueFree_three_cycleGraph hm)

private lemma cliqueHyperedgesFinset_cycleGraph_three :
    (cycleGraph 3).cliqueHyperedgesFinset = {{0, 1, 2}} := by
  rw [cycleGraph_three_eq_top]
  exact cliqueHyperedgesFinset_top_fin_three

private lemma row_pair_mem_cliqueHyperedgesFinset {m : ℕ} (hm : 4 ≤ m) (i : Fin 3)
    {j₁ j₂ : Fin m} (hadj : (cycleGraph m).Adj j₁ j₂) :
    ({(i, j₁), (i, j₂)} : Finset (Fin 3 × Fin m)) ∈
      (cycleGraph 3 □ cycleGraph m).cliqueHyperedgesFinset := by
  have hd : ({j₁, j₂} : Finset (Fin m)) ∈ (cycleGraph m).cliqueHyperedgesFinset :=
    (mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three (cliqueFree_three_cycleGraph hm)
      (not_isIsolated_cycleGraph (by omega))).mpr ⟨j₁, j₂, hadj.ne, hadj, rfl⟩
  rw [cliqueHyperedgesFinset_boxProd (not_isIsolated_cycleGraph (by omega))
    (not_isIsolated_cycleGraph (by omega))]
  refine Or.inr ⟨i, {j₁, j₂}, hd, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map]
  exact ⟨by rintro (rfl | rfl); exacts [⟨j₁, Or.inl rfl, rfl⟩, ⟨j₂, Or.inr rfl, rfl⟩],
    by rintro ⟨j, rfl | rfl, rfl⟩; exacts [Or.inl rfl, Or.inr rfl]⟩

private lemma col_triangle_mem_cliqueHyperedgesFinset {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    ({(0, j), (1, j), (2, j)} : Finset (Fin 3 × Fin m)) ∈
      (cycleGraph 3 □ cycleGraph m).cliqueHyperedgesFinset := by
  have hc : ({0, 1, 2} : Finset (Fin 3)) ∈ (cycleGraph 3).cliqueHyperedgesFinset := by
    rw [cliqueHyperedgesFinset_cycleGraph_three]; simp
  rw [cliqueHyperedgesFinset_boxProd (not_isIsolated_cycleGraph (by omega))
    (not_isIsolated_cycleGraph hm)]
  refine Or.inl ⟨{0, 1, 2}, hc, j, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map]
  refine ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, Or.inl rfl, rfl⟩,
    ⟨1, Or.inr (Or.inl rfl), rfl⟩, ⟨2, Or.inr (Or.inr rfl), rfl⟩], ?_⟩
  rintro ⟨i, rfl | rfl | rfl, rfl⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

private lemma two_le_card_sdiff_fin_three_prod {m : ℕ} (hm : 4 ≤ m)
    {S : Finset (Fin 3 × Fin m)} (hS : S.card ≤ 6) : 2 ≤ (Finset.univ \ S).card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  omega

end StructuralHelpers

/-! ### 2. Regime $m \ge n \ge 4$: Triangle-Free $4$-Regular Torus Graphs -/

section LargeTorus

/-- Decidable adjacency relation on `cycleGraph n □ cycleGraph m`. -/
local instance instDecidableRelLargeTorusAdj (n m : ℕ) :
    DecidableRel (cycleGraph n □ cycleGraph m).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((cycleGraph n).Adj x.1 y.1 ∧ x.2 = y.2 ∨ (cycleGraph m).Adj x.2 y.2 ∧ x.1 = y.1))

private lemma mctBobStartThreshold_cycleGraph_boxProd_of_four_le {n m : ℕ}
    (hn : 4 ≤ n) (hm : 4 ≤ m) :
    mctBobStartThreshold (cycleGraph n □ cycleGraph m) 1 = 4 := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  rw [mctBobStartThreshold_eq_maxDegree (cliqueFree_three_cycleGraph_boxProd hn hm)
    (not_isIsolated_cycleGraph_boxProd (by omega)),
    maxDegree_cycleGraph_boxProd (by omega) (by omega)]

private lemma mctAliceThreshold_cycleGraph_boxProd_of_four_le {n m : ℕ}
    (hn : 4 ≤ n) (hm : 4 ≤ m) :
    mctAliceThreshold (cycleGraph n □ cycleGraph m) 1 = 4 := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hle : mctAliceThreshold (cycleGraph n □ cycleGraph m) 1 ≤ 4 :=
    (mctAliceThreshold_le_mctBobStartThreshold
      (not_isIsolated_cycleGraph_boxProd (by omega))).trans
      (mctBobStartThreshold_cycleGraph_boxProd_of_four_le hn hm).le
  refine le_antisymm hle ?_
  by_contra! hlt
  have hle3 : mctAliceThreshold (cycleGraph n □ cycleGraph m) 1 ≤ 3 := by omega
  rw [mctAliceThreshold_le_iff_of_cliqueFree_three (cliqueFree_three_cycleGraph_boxProd hn hm)
    (not_isIsolated_cycleGraph_boxProd (by omega))] at hle3
  obtain ⟨X, hX⟩ := hle3
  have hdeg3 : (((cycleGraph n □ cycleGraph m).induce
      ((Xᶜ : Finset (Fin n × Fin m)) : Set (Fin n × Fin m))).maxDegree) ≤ 3 :=
    (le_max_left _ _).trans hX
  have hcard3 : X.card ≤ 3 := (le_max_right _ _).trans hX
  have hfst_lt : (X.image Prod.fst).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_image_le.trans hcard3).trans_lt (by omega)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hfst_lt
  have hsnd_lt : (X.image Prod.snd).card < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_image_le.trans hcard3).trans_lt (by omega)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hsnd_lt
  have huX : (i, j) ∉ X := fun hmem ↦ hi (Finset.mem_image.mpr ⟨(i, j), hmem, rfl⟩)
  have hu : (i, j) ∈ ((Xᶜ : Finset (Fin n × Fin m)) : Set (Fin n × Fin m)) :=
    Finset.mem_coe.mpr (Finset.mem_compl.mpr huX)
  have hdeg_eq : (((cycleGraph n □ cycleGraph m).induce
      ((Xᶜ : Finset (Fin n × Fin m)) : Set (Fin n × Fin m))).degree ⟨(i, j), hu⟩) =
      (cycleGraph n □ cycleGraph m).degree (i, j) := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w' _ ↦ w'.1)
      (fun w' hw' ↦ by simpa [mem_neighborFinset] using hw')
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
    have hadj : (cycleGraph n □ cycleGraph m).Adj (i, j) w := (mem_neighborFinset _ _ _).mp hw
    have hwX : w ∉ X := by
      intro hwMem
      rw [boxProd_adj] at hadj
      rcases hadj with ⟨_, h2⟩ | ⟨_, h1⟩
      · exact hj (Finset.mem_image.mpr ⟨w, hwMem, h2.symm⟩)
      · exact hi (Finset.mem_image.mpr ⟨w, hwMem, h1.symm⟩)
    refine ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_compl.mpr hwX)⟩, ?_, rfl⟩
    simpa [mem_neighborFinset] using hadj
  have hle_max := (((cycleGraph n □ cycleGraph m).induce
    ((Xᶜ : Finset (Fin n × Fin m)) : Set (Fin n × Fin m))).degree_le_maxDegree ⟨(i, j), hu⟩).trans
    hdeg3
  rw [hdeg_eq, degree_cycleGraph_boxProd (by omega) (by omega) (i, j)] at hle_max
  omega

end LargeTorus

/-! ### 3. Regime $n = 3, m \ge 4$: Common Bounds ($a_1' = 3$ and $a_1 \le 3$) -/

section PrismTorusBounds

private lemma mctBobStartThreshold_cycleGraph_three_boxProd_le_three {m : ℕ} (hm : 4 ≤ m) :
    mctBobStartThreshold (cycleGraph 3 □ cycleGraph m) 1 ≤ 3 := by
  let _ : Nonempty (Fin 3 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
  refine (mctAliceThreshold_le_mctBobStartThreshold_le_of_clique_degree_le
    (not_isIsolated_cycleGraph_boxProd (by omega)) fun x ↦ ?_).2
  rw [card_filter_cliqueHyperedgesFinset_boxProd (not_isIsolated_cycleGraph (by omega))
    (not_isIsolated_cycleGraph (by omega))]
  have h1 : ((cycleGraph 3).cliqueHyperedgesFinset.filter (x.1 ∈ ·)).card ≤ 1 := by
    rw [cliqueHyperedgesFinset_cycleGraph_three]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have h2 : ((cycleGraph m).cliqueHyperedgesFinset.filter (x.2 ∈ ·)).card = 2 := by
    rw [card_filter_cliqueHyperedgesFinset_of_cliqueFree_three (cliqueFree_three_cycleGraph hm)
      (not_isIsolated_cycleGraph (by omega)), degree_cycleGraph (by omega)]
  omega

private lemma mctAliceThreshold_cycleGraph_three_boxProd_le_three {m : ℕ} (hm : 4 ≤ m) :
    mctAliceThreshold (cycleGraph 3 □ cycleGraph m) 1 ≤ 3 :=
  (mctAliceThreshold_le_mctBobStartThreshold
    (not_isIsolated_cycleGraph_boxProd (by omega))).trans
    (mctBobStartThreshold_cycleGraph_three_boxProd_le_three hm)

private lemma cycleGraph_adj_mk {m : ℕ} (hm : 4 ≤ m) (a b : ℕ) (ha : a < m) (hb : b < m)
    (hab : a + 1 = b) : (cycleGraph m).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  let _ : NeZero m := ⟨by omega⟩
  rw [cycleGraph_adj']
  refine Or.inr ?_
  have hval : ((⟨b, hb⟩ : Fin m) - ⟨a, ha⟩).val = (m - a + b) % m := Fin.val_sub _ _
  have hmod : (m - a + b) % m = 1 := by
    rw [show m - a + b = m + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  exact hval.trans hmod

private lemma mctBobWins_cycleGraph_three_boxProd_two_one_false {m : ℕ} (hm : 4 ≤ m) :
    mctBobWins (cycleGraph 3 □ cycleGraph m) 2 1 false := by
  classical
  rw [mctBobWins_iff_makerWins, Bool.not_false, Combinatorics.turnMakerWins_def]
  let c0 : Fin m := ⟨0, by omega⟩
  let c1 : Fin m := ⟨1, by omega⟩
  let c2 : Fin m := ⟨2, by omega⟩
  have hc01 : c0 ≠ c1 := by simp [Fin.ext_iff, c0, c1]
  have hc02 : c0 ≠ c2 := by simp [Fin.ext_iff, c0, c2]
  have hc12 : c1 ≠ c2 := by simp [Fin.ext_iff, c1, c2]
  have hadj01 : (cycleGraph m).Adj c0 c1 :=
    cycleGraph_adj_mk hm 0 1 (by omega) (by omega) rfl
  have hadj12 : (cycleGraph m).Adj c1 c2 :=
    cycleGraph_adj_mk hm 1 2 (by omega) (by omega) rfl
  let x11 : Fin 3 × Fin m := (1, c1)
  let x10 : Fin 3 × Fin m := (1, c0)
  let x12 : Fin 3 × Fin m := (1, c2)
  let x01 : Fin 3 × Fin m := (0, c1)
  let x21 : Fin 3 × Fin m := (2, c1)
  let x00 : Fin 3 × Fin m := (0, c0)
  let x02 : Fin 3 × Fin m := (0, c2)
  have hU0 : (Finset.univ \ ((∅ : Finset (Fin 3 × Fin m)) ∪ ∅)).Nonempty := ⟨x11, by simp⟩
  refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos (by omega) hU0
    (Q := {x11}) (by simp) (by rw [Finset.card_singleton, Nat.min_eq_left hU0.card_pos]) ?_
  rw [Finset.empty_union]
  have hU1_card := two_le_card_sdiff_fin_three_prod hm
    (S := ({x11} : Finset (Fin 3 × Fin m)) ∪ ∅) (by simp)
  refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos (by omega)
    (Finset.card_pos.mp (by omega)) fun A₁ _ hA₁Card ↦ ?_
  rw [Finset.empty_union]
  have hA₁_eq : A₁.card = 2 := by rw [hA₁Card, Nat.min_eq_left hU1_card]
  by_cases hx10 : x10 ∈ A₁
  · by_cases hx12 : x12 ∈ A₁
    · have hA₁_pair : A₁ = {x10, x12} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hx10 (Finset.singleton_subset_iff.mpr hx12))
          (by rw [Finset.card_pair (fun h ↦ hc02 (congrArg Prod.snd h)), hA₁_eq])).symm
      have hx01_U : x01 ∈ Finset.univ \ (({x11} : Finset (Fin 3 × Fin m)) ∪ A₁) := by
        simp [hA₁_pair, x01, x11, x10, x12]
      have hU2 : (Finset.univ \ (({x11} : Finset (Fin 3 × Fin m)) ∪ A₁)).Nonempty := ⟨x01, hx01_U⟩
      refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos (by omega) hU2
        (Q := {x01}) (Finset.singleton_subset_iff.mpr hx01_U)
        (by rw [Finset.card_singleton, Nat.min_eq_left hU2.card_pos]) ?_
      have hU3_card := two_le_card_sdiff_fin_three_prod hm
        (S := (({x11} : Finset (Fin 3 × Fin m)) ∪ {x01}) ∪ A₁)
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add ((Finset.card_union_le _ _).trans (by simp)) hA₁_eq.le))
      refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos (by omega)
        (Finset.card_pos.mp (by omega)) fun A₂ _ hA₂Card ↦ ?_
      have hA₂_eq : A₂.card = 2 := by rw [hA₂Card, Nat.min_eq_left hU3_card]
      have hy_not_all : x21 ∉ A₂ ∨ x00 ∉ A₂ ∨ x02 ∉ A₂ := by
        by_contra! hall
        rcases hall with ⟨h21, h00, h02⟩
        have h3sub : ({x21, x00, x02} : Finset (Fin 3 × Fin m)) ⊆ A₂ :=
          Finset.insert_subset h21
            (Finset.insert_subset h00 (Finset.singleton_subset_iff.mpr h02))
        have h3card : ({x21, x00, x02} : Finset (Fin 3 × Fin m)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [x00, x02, hc02]
          · simp [x21, x00, x02]
        have hle := Finset.card_le_card h3sub
        omega
      rcases hy_not_all with hx21 | hx00 | hx02
      · refine makerStep_of_mem (by omega) x21
          (by simp [hA₁_pair, hx21, x21, x11, x01, x10, x12])
          (Finset.mem_coe.mpr (col_triangle_mem_cliqueHyperedgesFinset (by omega) c1)) ?_
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
        tauto
      · refine makerStep_of_mem (by omega) x00
          (by simp [hA₁_pair, hx00, x00, x11, x01, x10, x12, hc01, hc02])
          (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset hm 0 hadj01)) ?_
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
        tauto
      · refine makerStep_of_mem (by omega) x02
          (by simp [hA₁_pair, hx02, x02, x11, x01, x10, x12, hc12.symm])
          (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset hm 0 hadj12)) ?_
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
        tauto
    · refine makerStep_of_mem (by omega) x12
        (by simp [hx12, x12, x11, hc12.symm])
        (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset hm 1 hadj12)) ?_
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
      tauto
  · refine makerStep_of_mem (by omega) x10
      (by simp [hx10, x10, x11, hc01])
      (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset hm 1 hadj01)) ?_
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
    tauto

private lemma mctBobStartThreshold_cycleGraph_three_boxProd_eq_three {m : ℕ} (hm : 4 ≤ m) :
    mctBobStartThreshold (cycleGraph 3 □ cycleGraph m) 1 = 3 := by
  let _ : Nonempty (Fin 3 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
  have hle := mctBobStartThreshold_cycleGraph_three_boxProd_le_three hm
  have hgt : 2 < mctBobStartThreshold (cycleGraph 3 □ cycleGraph m) 1 :=
    (mctBobWins_false_iff_lt_mctBobStartThreshold (by omega)
      (not_isIsolated_cycleGraph_boxProd (by omega))).mp
      (mctBobWins_cycleGraph_three_boxProd_two_one_false hm)
  omega

end PrismTorusBounds

/-! ### 4. Regime $n = 3, m \ge 5$: $a_1(C_3 \mathbin{\square} C_m) = 3$ -/

section LargePrismTorus

private lemma fin_add_const_ne_self {m : ℕ} [NeZero m] (x d : Fin m)
    (hd1 : 1 ≤ d.val) (hd3 : d.val ≤ 3) : x + d ≠ x := by
  intro hEq
  have hd0 : d = 0 := by
    have h := congrArg (fun z : Fin m ↦ z - x) hEq
    simpa [add_sub_cancel_left] using h
  have hval := congrArg Fin.val hd0
  simp only [Fin.val_zero] at hval
  omega

private lemma exists_good_column_fin_five_le {m : ℕ} [NeZero m] (hm : 5 ≤ m)
    (A₁ : Finset (Fin 3 × Fin m)) (hA₁ : A₁.card ≤ 2) :
    ∃ k : Fin m,
      (∀ i : Fin 3, (i, k) ∉ A₁) ∧
      (∀ i : Fin 3, (i, k + 1) ∉ A₁) ∧
      (Finset.univ.filter fun i : Fin 3 ↦ (i, k - 1) ∈ A₁).card ≤ 1 := by
  classical
  let C : Finset (Fin m) := A₁.image Prod.snd
  have hC_le : C.card ≤ 2 := Finset.card_image_le.trans hA₁
  by_cases hC1 : C.card ≤ 1
  · rcases C.eq_empty_or_nonempty with hEmp | ⟨c, hc⟩
    · refine ⟨0, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · have : (0 : Fin m) ∈ C := Finset.mem_image.mpr ⟨(i, 0), hi, rfl⟩
        simp [hEmp] at this
      · have : (0 : Fin m) + 1 ∈ C := Finset.mem_image.mpr ⟨(i, 0 + 1), hi, rfl⟩
        simp [hEmp] at this
      · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ (i, (0 : Fin m) - 1) ∈ A₁) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ by
            have : (0 : Fin m) - 1 ∈ C := Finset.mem_image.mpr ⟨(i, 0 - 1), hi, rfl⟩
            simp [hEmp] at this
        rw [hfilt]; simp
    · have hC_sing : C = {c} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, fun x hx ↦
        Finset.card_le_one.mp hC1 x hx c hc⟩
      let d2 : Fin m := 1 + 1
      let d3 : Fin m := (1 + 1) + 1
      let k : Fin m := c + d2
      have h1m : ((1 : Fin m)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
      have h2m : d2.val = 2 := by
        simp only [d2, Fin.val_add, h1m, Nat.mod_eq_of_lt (by omega : 1 + 1 < m)]
      have h3m : d3.val = 3 := by
        simp only [d3, Fin.val_add, h1m, Nat.mod_add_mod,
          Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < m)]
      have hk0_ne : k ≠ c := fin_add_const_ne_self c d2 (by omega) (by omega)
      have hk1_ne : k + 1 ≠ c := by
        have hk3 : k + 1 = c + d3 := add_assoc c d2 1
        rw [hk3]
        exact fin_add_const_ne_self c d3 (by omega) (by omega)
      have hkm1_ne : k - 1 ≠ c := by
        have hk1 : k - 1 = c + 1 := by
          dsimp [k, d2]
          rw [← add_assoc, add_sub_cancel_right]
        rw [hk1]
        exact fin_add_const_ne_self c 1 (by omega) (by omega)
      refine ⟨k, fun i hi ↦ hk0_ne ?_, fun i hi ↦ hk1_ne ?_, ?_⟩
      · exact Finset.mem_singleton.mp (hC_sing ▸ Finset.mem_image.mpr ⟨(i, k), hi, rfl⟩)
      · exact Finset.mem_singleton.mp (hC_sing ▸ Finset.mem_image.mpr ⟨(i, k + 1), hi, rfl⟩)
      · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ (i, k - 1) ∈ A₁) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ hkm1_ne
            (Finset.mem_singleton.mp (hC_sing ▸ Finset.mem_image.mpr ⟨(i, k - 1), hi, rfl⟩))
        rw [hfilt]; simp
  · have hC2 : C.card = 2 := Nat.le_antisymm hC_le (Nat.not_le.mp hC1)
    have hA₁_eq : A₁.card = 2 := Nat.le_antisymm hA₁ (hC2 ▸ Finset.card_image_le)
    let bad : Finset (Fin m) := C ∪ C.image (fun c ↦ c - 1)
    have hbad_lt : bad.card < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc bad.card ≤ C.card + (C.image (fun c ↦ c - 1)).card := Finset.card_union_le _ _
        _ ≤ C.card + C.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 4 := by omega
        _ < m := by omega
    obtain ⟨k, _, hk_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
    have hkC : k ∉ C := fun h ↦ hk_not_bad (Finset.mem_union_left _ h)
    have hk1C : k + 1 ∉ C := fun h ↦ hk_not_bad (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨k + 1, h, add_sub_cancel_right k 1⟩))
    refine ⟨k, fun i hi ↦ hkC (Finset.mem_image.mpr ⟨(i, k), hi, rfl⟩),
      fun i hi ↦ hk1C (Finset.mem_image.mpr ⟨(i, k + 1), hi, rfl⟩), ?_⟩
    by_contra! hgt
    obtain ⟨i₀, hi₀, i₁, hi₁, hne⟩ := Finset.one_lt_card.mp hgt
    have hi₀_mem : (i₀, k - 1) ∈ A₁ := (Finset.mem_filter.mp hi₀).2
    have hi₁_mem : (i₁, k - 1) ∈ A₁ := (Finset.mem_filter.mp hi₁).2
    have hsub_img : (A₁.erase (i₁, k - 1)).image Prod.snd = C := by
      ext c
      simp only [Finset.mem_image, Finset.mem_erase, C]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        by_cases hxEq : x = (i₁, k - 1)
        · subst hxEq
          exact ⟨(i₀, k - 1), ⟨fun h ↦ hne (congrArg Prod.fst h), hi₀_mem⟩, rfl⟩
        · exact ⟨x, ⟨hxEq, hx⟩, rfl⟩
    have herase_card : (A₁.erase (i₁, k - 1)).card = 1 := by
      rw [Finset.card_erase_of_mem hi₁_mem, hA₁_eq]
    have hCle : C.card ≤ 1 := by
      rw [← hsub_img]
      exact Finset.card_image_le.trans herase_card.le
    omega

private lemma mctBobWins_cycleGraph_three_boxProd_two_one_true {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    mctBobWins (cycleGraph 3 □ cycleGraph m) 2 1 true := by
  classical
  rw [mctBobWins_iff_makerWins, Bool.not_true, Combinatorics.turnMakerWins_def]
  have hU0_card := two_le_card_sdiff_fin_three_prod (by omega : 4 ≤ m)
    (S := (∅ : Finset (Fin 3 × Fin m)) ∪ ∅) (by simp)
  refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos (by omega)
    (Finset.card_pos.mp (by omega)) fun A₁ _ hA₁Card ↦ ?_
  rw [Finset.empty_union]
  have hA₁_eq : A₁.card = 2 := by rw [hA₁Card, Nat.min_eq_left hU0_card]
  obtain ⟨k, hk0, hk1, hkm1⟩ := exists_good_column_fin_five_le hm A₁ hA₁_eq.le
  let d2 : Fin m := 1 + 1
  have h1m : ((1 : Fin m)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
  have h2m : d2.val = 2 := by
    simp only [d2, Fin.val_add, h1m, Nat.mod_eq_of_lt (by omega : 1 + 1 < m)]
  have hk_ne_kp1 : k ≠ k + 1 := (fin_add_const_ne_self k 1 (by omega) (by omega)).symm
  have hk_ne_km1 : k ≠ k - 1 := fun hEq ↦
    fin_add_const_ne_self (k - 1) 1 (by omega) (by omega) (by simpa [sub_add_cancel] using hEq)
  have hkm1_ne_kp1 : k - 1 ≠ k + 1 := fun hEq ↦
    fin_add_const_ne_self (k - 1) d2 (by omega) (by omega)
      (by
        have h2 : (k - 1) + d2 = k + 1 := by
          dsimp [d2]
          rw [← add_assoc, sub_add_cancel]
        exact h2.trans hEq.symm)
  have hadj_km1_k : (cycleGraph m).Adj (k - 1) k := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    exact cycleGraph_adj.mpr (Or.inr (sub_sub_self k 1))
  have hadj_k_kp1 : (cycleGraph m).Adj k (k + 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    exact cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left k 1))
  let goodRows : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ (i, k - 1) ∉ A₁
  have hgood_card : 2 ≤ goodRows.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
      (p := fun i : Fin 3 ↦ (i, k - 1) ∈ A₁)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    change (Finset.univ.filter fun i : Fin 3 ↦ (i, k - 1) ∈ A₁).card + goodRows.card = 3 at hsplit
    omega
  obtain ⟨i₀, hi₀g, i₁, hi₁g, hi₀₁⟩ := Finset.one_lt_card.mp (by omega : 1 < goodRows.card)
  have hi₀_km1 : (i₀, k - 1) ∉ A₁ := (Finset.mem_filter.mp hi₀g).2
  have hi₁_km1 : (i₁, k - 1) ∉ A₁ := (Finset.mem_filter.mp hi₁g).2
  have hrem_pos : 0 < (Finset.univ \ ({i₀, i₁} : Finset (Fin 3))).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hi₀₁]
    omega
  obtain ⟨i₂, hi₂_rem⟩ := Finset.card_pos.mp hrem_pos
  have hi₂₀ : i₂ ≠ i₀ := fun h ↦ by simp [h] at hi₂_rem
  have hi₂₁ : i₂ ≠ i₁ := fun h ↦ by simp [h] at hi₂_rem
  have hrows_univ : ({i₀, i₁, i₂} : Finset (Fin 3)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton,
      Fintype.card_fin]
    · simp [hi₂₁.symm]
    · simp [hi₀₁, hi₂₀.symm]
  have hx0_U : (i₀, k) ∈ Finset.univ \ ((∅ : Finset (Fin 3 × Fin m)) ∪ A₁) := by
    simp [hk0 i₀]
  refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos (by omega) ⟨(i₀, k), hx0_U⟩
    (Q := {(i₀, k)}) (Finset.singleton_subset_iff.mpr hx0_U)
    (by rw [Finset.card_singleton,
      Nat.min_eq_left (Finset.Nonempty.card_pos ⟨(i₀, k), hx0_U⟩)]) ?_
  rw [Finset.empty_union]
  have hU2_card := two_le_card_sdiff_fin_three_prod (by omega : 4 ≤ m)
    (S := ({(i₀, k)} : Finset (Fin 3 × Fin m)) ∪ A₁)
    ((Finset.card_union_le _ _).trans (by simp [hA₁_eq]))
  refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos (by omega)
    (Finset.card_pos.mp (by omega)) fun A₂ _ hA₂Card ↦ ?_
  have hA₂_eq : A₂.card = 2 := by rw [hA₂Card, Nat.min_eq_left hU2_card]
  by_cases hz0L : (i₀, k - 1) ∈ A₂
  · by_cases hz0R : (i₀, k + 1) ∈ A₂
    · have hA₂_pair : A₂ = {(i₀, k - 1), (i₀, k + 1)} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hz0L (Finset.singleton_subset_iff.mpr hz0R))
          (by rw [Finset.card_pair (fun h ↦ hkm1_ne_kp1 (congrArg Prod.snd h)), hA₂_eq])).symm
      have hx1_U :
          (i₁, k) ∈ Finset.univ \ (({(i₀, k)} : Finset (Fin 3 × Fin m)) ∪ (A₁ ∪ A₂)) := by
        simp [hA₂_pair, hk0 i₁, hi₀₁.symm]
      refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos (by omega) ⟨(i₁, k), hx1_U⟩
        (Q := {(i₁, k)}) (Finset.singleton_subset_iff.mpr hx1_U)
        (by rw [Finset.card_singleton,
          Nat.min_eq_left (Finset.Nonempty.card_pos ⟨(i₁, k), hx1_U⟩)]) ?_
      have hM2_le : (({(i₀, k)} : Finset (Fin 3 × Fin m)) ∪ {(i₁, k)}).card ≤ 2 :=
        (Finset.card_union_le _ _).trans (by simp)
      have hB2_le : (A₁ ∪ A₂).card ≤ 4 :=
        (Finset.card_union_le A₁ A₂).trans (by omega)
      have hU3_card := two_le_card_sdiff_fin_three_prod (by omega : 4 ≤ m)
        (S := (({(i₀, k)} : Finset (Fin 3 × Fin m)) ∪ {(i₁, k)}) ∪ (A₁ ∪ A₂))
        ((Finset.card_union_le _ _).trans (by omega))
      refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos (by omega)
        (Finset.card_pos.mp (by omega)) fun A₃ _ hA₃Card ↦ ?_
      have hA₃_eq : A₃.card = 2 := by rw [hA₃Card, Nat.min_eq_left hU3_card]
      by_cases hz1L : (i₁, k - 1) ∈ A₃
      · by_cases hz1R : (i₁, k + 1) ∈ A₃
        · have hA₃_pair : A₃ = {(i₁, k - 1), (i₁, k + 1)} :=
            (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hz1L (Finset.singleton_subset_iff.mpr hz1R))
              (by rw [Finset.card_pair (fun h ↦ hkm1_ne_kp1 (congrArg Prod.snd h)), hA₃_eq])).symm
          refine makerStep_of_mem (by omega) (i₂, k)
            (by simp [hA₂_pair, hA₃_pair, hk0 i₂, hi₂₀, hi₂₁])
            (Finset.mem_coe.mpr (col_triangle_mem_cliqueHyperedgesFinset (by omega) k)) ?_
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          have hz1 : z.1 ∈ Finset.univ := Finset.mem_univ z.1
          rw [← hrows_univ, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz1
          have hz2 : z.2 = k := by rcases hz with rfl | rfl | rfl <;> rfl
          simp only [Finset.mem_union, Finset.mem_singleton]
          rcases hz1 with h0 | h1 | h2
          · exact Or.inl (Or.inl (Prod.ext h0 hz2))
          · exact Or.inl (Or.inr (Prod.ext h1 hz2))
          · exact Or.inr (Prod.ext h2 hz2)
        · refine makerStep_of_mem (by omega) (i₁, k + 1)
            (by simp [hA₂_pair, hz1R, hk1 i₁, hi₀₁.symm, hk_ne_kp1.symm])
            (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset (by omega) i₁ hadj_k_kp1))
            fun z hz ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; tauto
      · refine makerStep_of_mem (by omega) (i₁, k - 1)
          (by simp [hA₂_pair, hz1L, hi₁_km1, hi₀₁.symm, hk_ne_km1.symm])
          (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset (by omega) i₁ hadj_km1_k))
          fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; tauto
    · refine makerStep_of_mem (by omega) (i₀, k + 1)
        (by simp [hz0R, hk1 i₀, hk_ne_kp1.symm])
        (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset (by omega) i₀ hadj_k_kp1))
        fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; tauto
  · refine makerStep_of_mem (by omega) (i₀, k - 1)
      (by simp [hz0L, hi₀_km1, hk_ne_km1.symm])
      (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset (by omega) i₀ hadj_km1_k))
      fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; tauto

private lemma mctAliceThreshold_cycleGraph_three_boxProd_of_five_le {m : ℕ} (hm : 5 ≤ m) :
    mctAliceThreshold (cycleGraph 3 □ cycleGraph m) 1 = 3 := by
  let _ : Nonempty (Fin 3 × Fin m) := ⟨(0, ⟨0, by omega⟩)⟩
  let _ : NeZero m := ⟨by omega⟩
  have hle := mctAliceThreshold_cycleGraph_three_boxProd_le_three (m := m) (by omega)
  have hgt := (mctBobWins_iff_lt_mctAliceThreshold (by omega) le_rfl _).mp
    (mctBobWins_cycleGraph_three_boxProd_two_one_true hm)
  omega

end LargePrismTorus

/-! ### 5. Regime $n = 3, m = 4$: $a_1(C_3 \mathbin{\square} C_4) = 2$ -/

section TorusThreeFour

private def torusThreeFourCliques : Finset (Finset (Fin 3 × Fin 4)) :=
  { {(0, 0), (1, 0), (2, 0)}, {(0, 1), (1, 1), (2, 1)},
    {(0, 2), (1, 2), (2, 2)}, {(0, 3), (1, 3), (2, 3)},
    {(0, 0), (0, 1)}, {(0, 1), (0, 2)}, {(0, 2), (0, 3)}, {(0, 3), (0, 0)},
    {(1, 0), (1, 1)}, {(1, 1), (1, 2)}, {(1, 2), (1, 3)}, {(1, 3), (1, 0)},
    {(2, 0), (2, 1)}, {(2, 1), (2, 2)}, {(2, 2), (2, 3)}, {(2, 3), (2, 0)} }

private lemma cliqueHyperedgesFinset_cycleGraph_four :
    (cycleGraph 4).cliqueHyperedgesFinset = {{0, 1}, {1, 2}, {2, 3}, {3, 0}} := by
  have hdec : ∀ s : Finset (Fin 4),
      (∃ u v : Fin 4, u ≠ v ∧ (cycleGraph 4).Adj u v ∧ s = {u, v}) ↔
        s ∈ ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset (Fin 4))) := by decide
  ext s
  rw [mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three (cliqueFree_three_cycleGraph le_rfl)
    (not_isIsolated_cycleGraph (by omega))]
  exact hdec s

private lemma cliqueHyperedgesFinset_cycleGraph_three_boxProd_cycleGraph_four :
    (cycleGraph 3 □ cycleGraph 4).cliqueHyperedgesFinset = torusThreeFourCliques := by
  refine Finset.Subset.antisymm (fun K hK ↦ ?_) (fun K hK ↦ ?_)
  · rw [cliqueHyperedgesFinset_boxProd (not_isIsolated_cycleGraph (by omega))
      (not_isIsolated_cycleGraph (by omega)),
      cliqueHyperedgesFinset_cycleGraph_three, cliqueHyperedgesFinset_cycleGraph_four] at hK
    simp only [Finset.mem_singleton, exists_eq_left] at hK
    rcases hK with ⟨h, rfl⟩ | ⟨g, hd, hhd, rfl⟩
    · fin_cases h <;> decide
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hhd
      fin_cases g <;> rcases hhd with rfl | rfl | rfl | rfl <;> decide
  · simp only [torusThreeFourCliques, Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact col_triangle_mem_cliqueHyperedgesFinset (by omega) 0
    · exact col_triangle_mem_cliqueHyperedgesFinset (by omega) 1
    · exact col_triangle_mem_cliqueHyperedgesFinset (by omega) 2
    · exact col_triangle_mem_cliqueHyperedgesFinset (by omega) 3
    all_goals exact row_pair_mem_cliqueHyperedgesFinset le_rfl _ (by decide)

private lemma mctBobWins_cycleGraph_three_boxProd_cycleGraph_four_one_one :
    mctBobWins (cycleGraph 3 □ cycleGraph 4) 1 1 true := by
  classical
  rw [mctBobWins_iff_makerWins, Bool.not_true, Combinatorics.turnMakerWins_def]
  refine Combinatorics.TurnMakerWinsFrom.breakerStep
    one_pos one_pos (by decide) fun A₁ _ hA₁Card ↦ ?_
  rw [Finset.empty_union]
  have hA₁_eq : A₁.card = 1 := by simpa using hA₁Card
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA₁_eq
  let y : Fin 3 × Fin 4 := (x.1 + 1, x.2 + 1)
  have hyx : y ≠ x := by fin_cases x <;> decide
  have hy_U : y ∈ Finset.univ \ ((∅ : Finset (Fin 3 × Fin 4)) ∪ {x}) := by simp [hyx]
  have hU1 : (Finset.univ \ ((∅ : Finset (Fin 3 × Fin 4)) ∪ {x})).Nonempty := ⟨y, hy_U⟩
  refine Combinatorics.TurnMakerWinsFrom.makerStep one_pos one_pos hU1
    (Q := {y}) (Finset.singleton_subset_iff.mpr hy_U)
    (by rw [Finset.card_singleton, Nat.min_eq_left hU1.card_pos]) ?_
  rw [Finset.empty_union]
  have hU2_card := two_le_card_sdiff_fin_three_prod le_rfl
    (S := ({y} : Finset (Fin 3 × Fin 4)) ∪ {x}) ((Finset.card_union_le _ _).trans (by simp))
  refine Combinatorics.TurnMakerWinsFrom.breakerStep one_pos one_pos
    (Finset.card_pos.mp (by omega)) fun A₂ _ hA₂Card ↦ ?_
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (hA₂Card.trans (Nat.min_eq_left (by omega)))
  let w₁ : Fin 3 × Fin 4 := (x.1 + 1, x.2)
  let w₂ : Fin 3 × Fin 4 := (x.1 + 1, x.2 + 2)
  have hxFacts : w₁ ≠ w₂ ∧ w₁ ≠ x ∧ w₂ ≠ x ∧ w₁ ≠ y ∧ w₂ ≠ y ∧
      (cycleGraph 4).Adj x.2 (x.2 + 1) ∧ (cycleGraph 4).Adj (x.2 + 1) (x.2 + 2) := by
    fin_cases x <;> decide
  obtain ⟨hw12, hw1x, hw2x, hw1y, hw2y, hadj1, hadj2⟩ := hxFacts
  by_cases hzw1 : z = w₁
  · subst hzw1
    refine makerStep_of_mem one_pos w₂ (by simp [hw2y, hw2x, hw12.symm])
      (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset le_rfl (x.1 + 1) hadj2))
      fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hu ⊢; tauto
  · refine makerStep_of_mem one_pos w₁ (by simp [hw1y, hw1x, Ne.symm hzw1])
      (Finset.mem_coe.mpr (row_pair_mem_cliqueHyperedgesFinset le_rfl (x.1 + 1) hadj1))
      fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hu ⊢; tauto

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

private lemma turnBreakerWinsFrom_one_of_unblocked_two_le {V : Type*} [Fintype V] [DecidableEq V]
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

private lemma turnBreakerWinsFrom_one_one_of_two_unblocked {V : Type*} [Fintype V] [DecidableEq V]
    {ℱ : Finset (Finset V)} {turn : Bool} {M B e₁ e₂ : Finset V} (hDisj : Disjoint M B)
    (hSub : ℱ.filter (Disjoint · B) ⊆ {e₁, e₂})
    (h1 : 2 ≤ (e₁ ∩ (Finset.univ \ (M ∪ B))).card)
    (h2 : 3 ≤ (e₂ ∩ (Finset.univ \ (M ∪ B))).card) :
    Combinatorics.TurnBreakerWinsFrom 1 1 (ℱ : Set (Finset V)) turn M B := by
  have hWin0 : Combinatorics.TurnBreakerWinsFrom 1 1
      ((((ℱ.filter (Disjoint · B)).image (· \ M)) : Finset (Finset V)) : Set (Finset V))
      turn ∅ (M ∪ B) := by
    refine Combinatorics.turnBreakerWinsFrom_one_one_of_card_le_two (Finset.disjoint_empty_left _)
      (fun _ _ hx ↦ by simp at hx)
      (Or.inr ⟨e₁ \ M, e₂ \ M, fun e' he' ↦ ?_,
        by rwa [sdiff_inter_sdiff_eq], by rwa [sdiff_inter_sdiff_eq]⟩)
    obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he').1
    rcases Finset.mem_insert.mp (hSub heF) with rfl | he₂
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp he₂]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simpa using turnBreakerWinsFrom_of_residual_aux
    hWin0 B rfl Finset.Subset.rfl (by simpa using hDisj)

private def torusThreeFourReply (b : Fin 3 × Fin 4) : Finset (Fin 3 × Fin 4) :=
  if b.2 = 0 ∨ b.2 = 2 then {(b.1, 1), (b.1, 3)}
  else if b = (0, 1) then {(1, 1), (0, 2)}
  else if b = (0, 3) then {(1, 3), (0, 2)}
  else if b = (1, 1) then {(0, 1), (1, 0)}
  else if b = (1, 3) then {(0, 3), (1, 0)}
  else {(2, 0), (2, 2)}

private def torusThreeFourReply3 (b₁ b₂ : Fin 3 × Fin 4) : Finset (Fin 3 × Fin 4) :=
  if b₂.1 = 2 then
    if b₂.2 = 0 ∨ b₂.2 = 2 then {(2, 1), (2, 3)} else {(2, 0), (2, 2)}
  else
    let c : Fin 4 := if b₁.2 = 1 then 3 else 1
    let r : Fin 3 := if b₁.1 = 0 then 1 else 0
    let eCol : Fin 4 := if b₁.1 = 0 then 0 else 2
    {(2, c), if b₂ = (r, c) then (r, eCol) else (r, c)}

private def checkTorusThreeFourState (M B : Finset (Fin 3 × Fin 4)) : Bool :=
  (torusThreeFourCliques.filter fun e ↦
    (e ∩ B).card.beq 0 && !decide (2 ≤ (e ∩ (Finset.univ \ (M ∪ B))).card)).card.beq 0 &&
  ((Finset.univ : Finset (Fin 3 × Fin 4)).filter fun v ↦
    !decide ((torusThreeFourCliques.filter fun e ↦
      (e ∩ B).card.beq 0 && decide (v ∈ e)).card ≤ 2)).card.beq 0

private lemma checkTorusThreeFourState_spec {M B : Finset (Fin 3 × Fin 4)}
    (hDisj : Disjoint M B) (hCheck : checkTorusThreeFourState M B = true) :
    Combinatorics.TurnBreakerWinsFrom 1 2
      (torusThreeFourCliques : Set (Finset (Fin 3 × Fin 4))) true M B := by
  simp only [checkTorusThreeFourState, Bool.and_eq_true, Nat.beq_eq, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left, Bool.not_eq_true'] at hCheck
  rcases hCheck with ⟨hTwo, hDeg⟩
  refine turnBreakerWinsFrom_one_of_unblocked_two_le (by omega) hDisj
    (fun e he heB ↦ by
      by_contra hlt
      refine @hTwo e he ⟨?_, ?_⟩
      · simp [Finset.disjoint_iff_inter_eq_empty.mp heB]
      · simp [hlt])
    fun v _ ↦ ?_
  have hvLe :
      (torusThreeFourCliques.filter fun e ↦ e ∩ B = ∅ ∧ decide (v ∈ e) = true).card ≤ 2 := by
    by_contra hlt
    exact @hDeg v (decide_eq_false hlt)
  refine (Finset.card_le_card fun e he ↦ ?_).trans hvLe
  obtain ⟨heℱ, heB, hve⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨heℱ, ?_⟩
  simp [Finset.disjoint_iff_inter_eq_empty.mp heB, hve]

private def checkTorusThreeFourImmediate (b : Fin 3 × Fin 4) : Bool :=
  let U₁ : Finset (Fin 3 × Fin 4) := Finset.univ \ ({b} ∪ {(0, 0), (1, 2)})
  let B₁ : Finset (Fin 3 × Fin 4) := {(0, 0), (1, 2)} ∪ torusThreeFourReply b
  decide (0 < U₁.card) &&
  decide (torusThreeFourReply b ⊆ U₁) &&
  decide ((torusThreeFourReply b).card = min 2 U₁.card) &&
  decide (b ∉ B₁) &&
  checkTorusThreeFourState {b} B₁

private lemma checkTorusThreeFourImmediate_true (b : Fin 3 × Fin 4)
    (hb00 : b ≠ (0, 0)) (hb12 : b ≠ (1, 2))
    (hbImm : b.2 = 0 ∨ b.2 = 2 ∨ b.1 = 2) :
    checkTorusThreeFourImmediate b = true := by
  fin_cases b <;> simp at hb00 hb12 hbImm <;> decide

private def checkTorusThreeFourOdd1 (b₁ : Fin 3 × Fin 4) : Bool :=
  let U₁ : Finset (Fin 3 × Fin 4) := Finset.univ \ ({b₁} ∪ {(0, 0), (1, 2)})
  let B₁ : Finset (Fin 3 × Fin 4) := {(0, 0), (1, 2)} ∪ torusThreeFourReply b₁
  decide (0 < U₁.card) &&
  decide (torusThreeFourReply b₁ ⊆ U₁) &&
  decide ((torusThreeFourReply b₁).card = min 2 U₁.card) &&
  decide (1 ≤ (Finset.univ \ ({b₁} ∪ B₁)).card)

private lemma checkTorusThreeFourOdd1_true (b₁ : Fin 3 × Fin 4)
    (hbOdd : ¬ (b₁.2 = 0 ∨ b₁.2 = 2 ∨ b₁.1 = 2)) :
    checkTorusThreeFourOdd1 b₁ = true := by
  fin_cases b₁ <;> simp at hbOdd <;> decide

private def checkTorusThreeFourOdd2 (b₁ b₂ : Fin 3 × Fin 4) : Bool :=
  let B₁ : Finset (Fin 3 × Fin 4) := {(0, 0), (1, 2)} ∪ torusThreeFourReply b₁
  let M₂ : Finset (Fin 3 × Fin 4) := {b₁} ∪ {b₂}
  let U₂ : Finset (Fin 3 × Fin 4) := Finset.univ \ (M₂ ∪ B₁)
  let Q₃ : Finset (Fin 3 × Fin 4) := torusThreeFourReply3 b₁ b₂
  let B₂ : Finset (Fin 3 × Fin 4) := B₁ ∪ Q₃
  decide (0 < U₂.card) &&
  decide (Q₃ ⊆ U₂) &&
  decide (Q₃.card = min 2 U₂.card) &&
  decide (b₁ ∉ B₂) &&
  decide (b₂ ∉ B₂) &&
  checkTorusThreeFourState M₂ B₂

private lemma checkTorusThreeFourOdd2_true (b₁ b₂ : Fin 3 × Fin 4)
    (hbOdd : ¬ (b₁.2 = 0 ∨ b₁.2 = 2 ∨ b₁.1 = 2))
    (hb₂ : b₂ ≠ b₁ ∧ b₂ ∉ ({(0, 0), (1, 2)} : Finset (Fin 3 × Fin 4)) ∪ torusThreeFourReply b₁) :
    checkTorusThreeFourOdd2 b₁ b₂ = true := by
  fin_cases b₁ <;> simp at hbOdd <;> fin_cases b₂ <;> simp [torusThreeFourReply] at hb₂ <;> decide

private lemma mctAliceWins_cycleGraph_three_boxProd_cycleGraph_four_two_one :
    mctAliceWins (cycleGraph 3 □ cycleGraph 4) 2 1 true := by
  rw [mctAliceWins_iff_breakerWins, Bool.not_true, Combinatorics.turnBreakerWins_def,
    cliqueHyperedgesFinset_cycleGraph_three_boxProd_cycleGraph_four]
  refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos (by omega) (by decide)
    (Q := {(0, 0), (1, 2)}) (by decide) (by decide) ?_
  rw [Finset.empty_union]
  refine Combinatorics.TurnBreakerWinsFrom.makerStep one_pos (by omega) (by decide)
    fun M₁ hM₁Sub hM₁Card ↦ ?_
  rw [Finset.empty_union] at hM₁Sub hM₁Card
  have hM₁_eq : M₁.card = 1 := by
    have hmin : min 1 (Finset.univ \ ({(0, 0), (1, 2)} : Finset (Fin 3 × Fin 4))).card = 1 := by
      decide
    rw [hM₁Card, hmin]
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hM₁_eq
  have hbNotQ₁ : b ∉ ({(0, 0), (1, 2)} : Finset (Fin 3 × Fin 4)) :=
    (Finset.mem_sdiff.mp (hM₁Sub (Finset.mem_singleton_self b))).2
  have hb00 : b ≠ (0, 0) := fun h ↦ hbNotQ₁ (by simp [h])
  have hb12 : b ≠ (1, 2) := fun h ↦ hbNotQ₁ (by simp [h])
  rw [Finset.empty_union]
  by_cases hbImm : b.2 = 0 ∨ b.2 = 2 ∨ b.1 = 2
  · have hE := checkTorusThreeFourImmediate_true b hb00 hb12 hbImm
    simp only [checkTorusThreeFourImmediate, Bool.and_eq_true, decide_eq_true_eq] at hE
    rcases hE with ⟨⟨⟨⟨hPos, hSub⟩, hCard⟩, hbNotB₁⟩, hState⟩
    refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos (by omega)
      (Finset.card_pos.mp hPos) hSub hCard ?_
    exact checkTorusThreeFourState_spec (Finset.disjoint_singleton_left.mpr hbNotB₁) hState
  · have hO1 := checkTorusThreeFourOdd1_true b hbImm
    simp only [checkTorusThreeFourOdd1, Bool.and_eq_true, decide_eq_true_eq] at hO1
    rcases hO1 with ⟨⟨⟨hPos1, hSub1⟩, hCard1⟩, hLe2⟩
    refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos (by omega)
      (Finset.card_pos.mp hPos1) hSub1 hCard1 ?_
    refine Combinatorics.TurnBreakerWinsFrom.makerStep one_pos (by omega)
      (Finset.card_pos.mp hLe2) fun M₂ hM₂Sub hM₂Card ↦ ?_
    obtain ⟨b₂, rfl⟩ := Finset.card_eq_one.mp (hM₂Card.trans (Nat.min_eq_left hLe2))
    have hb₂Not := (Finset.mem_sdiff.mp (hM₂Sub (Finset.mem_singleton_self b₂))).2
    have hb₂Cond :
        b₂ ≠ b ∧ b₂ ∉ ({(0, 0), (1, 2)} : Finset (Fin 3 × Fin 4)) ∪ torusThreeFourReply b :=
      ⟨fun h ↦ hb₂Not (by simp [h]), fun h ↦ hb₂Not (Finset.mem_union_right _ h)⟩
    have hO2 := checkTorusThreeFourOdd2_true b b₂ hbImm hb₂Cond
    simp only [checkTorusThreeFourOdd2, Bool.and_eq_true, decide_eq_true_eq] at hO2
    rcases hO2 with ⟨⟨⟨⟨⟨hPos2, hSub2⟩, hCard2⟩, hb₁NotB₂⟩, hb₂NotB₂⟩, hState⟩
    refine Combinatorics.TurnBreakerWinsFrom.breakerStep one_pos (by omega)
      (Finset.card_pos.mp hPos2) hSub2 hCard2 ?_
    exact checkTorusThreeFourState_spec
      (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_singleton_left.mpr hb₁NotB₂,
          Finset.disjoint_singleton_left.mpr hb₂NotB₂⟩) hState

private lemma mctAliceThreshold_cycleGraph_three_boxProd_cycleGraph_four_aux :
    mctAliceThreshold (cycleGraph 3 □ cycleGraph 4) 1 = 2 := by
  have hle := (mctAliceWins_iff_le_mctAliceThreshold (by omega) le_rfl _).mp
    mctAliceWins_cycleGraph_three_boxProd_cycleGraph_four_two_one
  have hgt := (mctBobWins_iff_lt_mctAliceThreshold (by omega) le_rfl _).mp
    mctBobWins_cycleGraph_three_boxProd_cycleGraph_four_one_one
  omega

end TorusThreeFour

/-! ### 6. Regime $n = m = 3$: Threshold $1$ on $C_3 \mathbin{\square} C_3$ -/

section TorusThreeThree

private def torusThreeThreeCliques : Finset (Finset (Fin 3 × Fin 3)) :=
  { {(0, 0), (1, 0), (2, 0)}, {(0, 1), (1, 1), (2, 1)}, {(0, 2), (1, 2), (2, 2)},
    {(0, 0), (0, 1), (0, 2)}, {(1, 0), (1, 1), (1, 2)}, {(2, 0), (2, 1), (2, 2)} }

private lemma cliqueHyperedgesFinset_cycleGraph_three_boxProd_cycleGraph_three :
    (cycleGraph 3 □ cycleGraph 3).cliqueHyperedgesFinset = torusThreeThreeCliques := by
  refine Finset.Subset.antisymm (fun K hK ↦ ?_) (fun K hK ↦ ?_)
  · rw [cliqueHyperedgesFinset_boxProd (not_isIsolated_cycleGraph (by omega))
      (not_isIsolated_cycleGraph (by omega)),
      cliqueHyperedgesFinset_cycleGraph_three] at hK
    simp only [Finset.mem_singleton, exists_eq_left] at hK
    rcases hK with ⟨h, rfl⟩ | ⟨g, rfl⟩
    · fin_cases h <;> decide
    · fin_cases g <;> decide
  · simp only [torusThreeThreeCliques, Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl | hK
    · exact col_triangle_mem_cliqueHyperedgesFinset le_rfl 0
    · exact col_triangle_mem_cliqueHyperedgesFinset le_rfl 1
    · exact col_triangle_mem_cliqueHyperedgesFinset le_rfl 2
    · rw [cliqueHyperedgesFinset_boxProd (not_isIsolated_cycleGraph (by omega))
        (not_isIsolated_cycleGraph (by omega)), cliqueHyperedgesFinset_cycleGraph_three]
      rcases hK with rfl | rfl | rfl
      · exact Or.inr ⟨(0 : Fin 3), {0, 1, 2}, Finset.mem_singleton_self _,
          by ext x; fin_cases x <;> decide⟩
      · exact Or.inr ⟨(1 : Fin 3), {0, 1, 2}, Finset.mem_singleton_self _,
          by ext x; fin_cases x <;> decide⟩
      · exact Or.inr ⟨(2 : Fin 3), {0, 1, 2}, Finset.mem_singleton_self _,
          by ext x; fin_cases x <;> decide⟩

private def torusThreeThreeMove1 (b₁ : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (b₁.1 + 1, b₁.2)

private def torusThreeThreeMove2 (b₁ b₂ : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  if b₂ = (b₁.1, b₁.2 + 1) ∨ (b₂.2 = b₁.2 + 2 ∧ b₂.1 ≠ b₁.1) then
    (b₁.1, b₁.2 + 2)
  else
    (b₁.1, b₁.2 + 1)

private def torusThreeThreePair (b₁ b₂ : Fin 3 × Fin 3) :
    Finset (Fin 3 × Fin 3) × Finset (Fin 3 × Fin 3) :=
  let a₂ := torusThreeThreeMove2 b₁ b₂
  let c : Fin 3 := if a₂.2 = b₁.2 + 1 then b₁.2 + 2 else b₁.2 + 1
  let colTri : Finset (Fin 3 × Fin 3) := {(0, c), (1, c), (2, c)}
  let row2 : Finset (Fin 3 × Fin 3) := {(b₁.1 + 2, 0), (b₁.1 + 2, 1), (b₁.1 + 2, 2)}
  if b₂.1 = b₁.1 + 2 then (row2, colTri) else (colTri, row2)

private lemma torusThreeThree_step1 (b₁ : Fin 3 × Fin 3) :
    torusThreeThreeMove1 b₁ ≠ b₁ := by revert b₁; decide

private def checkTorusThreeThreeStep2 (b₁ b₂ : Fin 3 × Fin 3) : Bool :=
  let a₁ := torusThreeThreeMove1 b₁
  let a₂ := torusThreeThreeMove2 b₁ b₂
  let M₂ : Finset (Fin 3 × Fin 3) := {b₁} ∪ {b₂}
  let B₂ : Finset (Fin 3 × Fin 3) := {a₁} ∪ {a₂}
  let p := torusThreeThreePair b₁ b₂
  decide (a₂ ≠ b₁) &&
  decide (a₂ ≠ b₂) &&
  decide (a₂ ≠ a₁) &&
  (torusThreeThreeCliques.filter fun e ↦
    (e ∩ B₂).card.beq 0 && !decide (e ∈ ({p.1, p.2} : Finset _))).card.beq 0 &&
  decide (2 ≤ (p.1 ∩ (Finset.univ \ (M₂ ∪ B₂))).card) &&
  decide (3 ≤ (p.2 ∩ (Finset.univ \ (M₂ ∪ B₂))).card)

private lemma checkTorusThreeThreeStep2_true (b₁ b₂ : Fin 3 × Fin 3)
    (hb₂₁ : b₂ ≠ b₁) (hb₂a₁ : b₂ ≠ torusThreeThreeMove1 b₁) :
    checkTorusThreeThreeStep2 b₁ b₂ = true := by
  fin_cases b₁ <;> fin_cases b₂ <;> simp [torusThreeThreeMove1] at hb₂₁ hb₂a₁ <;> decide

private lemma mctAliceWins_cycleGraph_three_boxProd_cycleGraph_three_one_one_false :
    mctAliceWins (cycleGraph 3 □ cycleGraph 3) 1 1 false := by
  rw [mctAliceWins_iff_breakerWins, Combinatorics.turnBreakerWins_def,
    cliqueHyperedgesFinset_cycleGraph_three_boxProd_cycleGraph_three]
  refine Combinatorics.TurnBreakerWinsFrom.makerStep
    one_pos one_pos (by decide) fun M₁ _ hM₁Card ↦ ?_
  rw [Finset.empty_union]
  obtain ⟨b₁, rfl⟩ := Finset.card_eq_one.mp (by simpa using hM₁Card : M₁.card = 1)
  have ha₁_ne : torusThreeThreeMove1 b₁ ≠ b₁ := torusThreeThree_step1 b₁
  refine breakerStep_singleton one_pos (torusThreeThreeMove1 b₁) (by simp [ha₁_ne]) ?_
  rw [Finset.empty_union]
  have hNe2 :
      (Finset.univ \ (({b₁} : Finset (Fin 3 × Fin 3)) ∪ {torusThreeThreeMove1 b₁})).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    have := Finset.card_union_le ({b₁} : Finset (Fin 3 × Fin 3)) {torusThreeThreeMove1 b₁}
    simp only [Finset.card_singleton] at this
    omega
  refine Combinatorics.TurnBreakerWinsFrom.makerStep one_pos one_pos hNe2 fun M₂ hM₂Sub hM₂Card ↦ ?_
  obtain ⟨b₂, rfl⟩ := Finset.card_eq_one.mp (hM₂Card.trans (Nat.min_eq_left hNe2.card_pos))
  have hb₂Not : b₂ ∉ ({b₁} : Finset (Fin 3 × Fin 3)) ∪ {torusThreeThreeMove1 b₁} :=
    (Finset.mem_sdiff.mp (hM₂Sub (Finset.mem_singleton_self b₂))).2
  have hb₂₁ : b₂ ≠ b₁ := fun h ↦ hb₂Not (by simp [h])
  have hb₂a₁ : b₂ ≠ torusThreeThreeMove1 b₁ := fun h ↦ hb₂Not (by simp [h])
  have hS2 := checkTorusThreeThreeStep2_true b₁ b₂ hb₂₁ hb₂a₁
  simp only [checkTorusThreeThreeStep2, Bool.and_eq_true, Nat.beq_eq, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, decide_eq_true_eq] at hS2
  rcases hS2 with ⟨⟨⟨⟨⟨ha₂b₁, ha₂b₂⟩, ha₂a₁⟩, hSub⟩, hp1Card⟩, hp2Card⟩
  have ha₂U : torusThreeThreeMove2 b₁ b₂ ∈ Finset.univ \
      ((({b₁} : Finset (Fin 3 × Fin 3)) ∪ {b₂}) ∪ {torusThreeThreeMove1 b₁}) := by
    simp [ha₂b₁, ha₂b₂, ha₂a₁]
  refine breakerStep_singleton one_pos (torusThreeThreeMove2 b₁ b₂) ha₂U ?_
  have hDisj : Disjoint (({b₁} : Finset (Fin 3 × Fin 3)) ∪ {b₂})
      ({torusThreeThreeMove1 b₁} ∪ {torusThreeThreeMove2 b₁ b₂}) := by
    rw [Finset.disjoint_left]
    intro z hzM hzB
    simp only [Finset.mem_union, Finset.mem_singleton] at hzM hzB
    rcases hzM with rfl | rfl <;> rcases hzB with h1 | h2
    · exact ha₁_ne h1.symm
    · exact ha₂b₁ h2.symm
    · exact hb₂a₁ h1
    · exact ha₂b₂ h2.symm
  refine turnBreakerWinsFrom_one_one_of_two_unblocked hDisj (fun e he ↦ ?_) hp1Card hp2Card
  obtain ⟨heℱ, heB⟩ := Finset.mem_filter.mp he
  by_contra hNotMem
  exact @hSub e heℱ ⟨Finset.disjoint_iff_inter_eq_empty.mp heB, by simp [hNotMem]⟩

private lemma mctBobStartThreshold_cycleGraph_three_boxProd_cycleGraph_three_aux :
    mctBobStartThreshold (cycleGraph 3 □ cycleGraph 3) 1 = 1 :=
  le_antisymm
    ((mctAliceWins_false_iff_le_mctBobStartThreshold le_rfl
      (not_isIsolated_cycleGraph_boxProd (n := 3) (m := 3) (by omega))).mp
      mctAliceWins_cycleGraph_three_boxProd_cycleGraph_three_one_one_false)
    (one_le_mctBobStartThreshold (not_isIsolated_cycleGraph_boxProd (n := 3) (m := 3) (by omega)))

private lemma mctAliceThreshold_cycleGraph_three_boxProd_cycleGraph_three_aux :
    mctAliceThreshold (cycleGraph 3 □ cycleGraph 3) 1 = 1 :=
  le_antisymm
    ((mctAliceThreshold_le_mctBobStartThreshold
      (not_isIsolated_cycleGraph_boxProd (n := 3) (m := 3) (by omega))).trans
      mctBobStartThreshold_cycleGraph_three_boxProd_cycleGraph_three_aux.le)
    (one_le_mctAliceThreshold le_rfl (cycleGraph 3 □ cycleGraph 3))

end TorusThreeThree

/-! ### 7. Main Torus-Graph Threshold Theorems and Witnesses -/

section MainTheorems

/-- **Alice-start MCT threshold for torus graphs**: for all $3 \le n \le m$,
$$a_1(C_n \mathbin{\square} C_m) = \begin{cases}
  1, & n = m = 3, \\
  2, & n = 3, m = 4, \\
  3, & n = 3, m \ge 5, \\
  4, & m \ge n \ge 4.
\end{cases}$$ -/
theorem mctAliceThreshold_cycleGraph_boxProd_cycleGraph {n m : ℕ} (hn : 3 ≤ n) (hnm : n ≤ m) :
    mctAliceThreshold (cycleGraph n □ cycleGraph m) 1 =
      if n = 3 ∧ m = 3 then 1 else if n = 3 ∧ m = 4 then 2 else if n = 3 then 3 else 4 := by
  split_ifs with h33 h34 hn3
  · rcases h33 with ⟨rfl, rfl⟩
    exact mctAliceThreshold_cycleGraph_three_boxProd_cycleGraph_three_aux
  · rcases h34 with ⟨rfl, rfl⟩
    exact mctAliceThreshold_cycleGraph_three_boxProd_cycleGraph_four_aux
  · subst hn3; exact mctAliceThreshold_cycleGraph_three_boxProd_of_five_le (by omega)
  · exact mctAliceThreshold_cycleGraph_boxProd_of_four_le (by omega) (by omega)

/-- **Bob-start MCT threshold for torus graphs**: for all $3 \le n \le m$,
$$a_1'(C_n \mathbin{\square} C_m) = \begin{cases}
  1, & n = m = 3, \\
  3, & n = 3, m \ge 4, \\
  4, & m \ge n \ge 4.
\end{cases}$$ -/
theorem mctBobStartThreshold_cycleGraph_boxProd_cycleGraph {n m : ℕ} (hn : 3 ≤ n) (hnm : n ≤ m) :
    mctBobStartThreshold (cycleGraph n □ cycleGraph m) 1 =
      if n = 3 ∧ m = 3 then 1 else if n = 3 then 3 else 4 := by
  split_ifs with h33 hn3
  · rcases h33 with ⟨rfl, rfl⟩
    exact mctBobStartThreshold_cycleGraph_three_boxProd_cycleGraph_three_aux
  · subst hn3; exact mctBobStartThreshold_cycleGraph_three_boxProd_eq_three (by omega)
  · exact mctBobStartThreshold_cycleGraph_boxProd_of_four_le (by omega) (by omega)

end MainTheorems

/-! ### 8. Concrete Representative Witnesses -/

section Witnesses

/-- Concrete witness for `(3, 3)`: `a₁(C₃ □ C₃) = 1`. -/
theorem mctAliceThreshold_cycleGraph_three_boxProd_cycleGraph_three :
    mctAliceThreshold (cycleGraph 3 □ cycleGraph 3) 1 = 1 :=
  mctAliceThreshold_cycleGraph_boxProd_cycleGraph le_rfl le_rfl
/-- Concrete witness for `(3, 3)`: `a₁'(C₃ □ C₃) = 1`. -/
theorem mctBobStartThreshold_cycleGraph_three_boxProd_cycleGraph_three :
    mctBobStartThreshold (cycleGraph 3 □ cycleGraph 3) 1 = 1 :=
  mctBobStartThreshold_cycleGraph_boxProd_cycleGraph le_rfl le_rfl
/-- Concrete witness for `(3, 4)`: `a₁(C₃ □ C₄) = 2`. -/
theorem mctAliceThreshold_cycleGraph_three_boxProd_cycleGraph_four :
    mctAliceThreshold (cycleGraph 3 □ cycleGraph 4) 1 = 2 :=
  mctAliceThreshold_cycleGraph_boxProd_cycleGraph le_rfl (by omega)
/-- Concrete witness for `(3, 4)`: `a₁'(C₃ □ C₄) = 3`. -/
theorem mctBobStartThreshold_cycleGraph_three_boxProd_cycleGraph_four :
    mctBobStartThreshold (cycleGraph 3 □ cycleGraph 4) 1 = 3 :=
  mctBobStartThreshold_cycleGraph_boxProd_cycleGraph le_rfl (by omega)
/-- Concrete witness for `(3, 5)`: `a₁(C₃ □ C₅) = 3`. -/
theorem mctAliceThreshold_cycleGraph_three_boxProd_cycleGraph_five :
    mctAliceThreshold (cycleGraph 3 □ cycleGraph 5) 1 = 3 :=
  mctAliceThreshold_cycleGraph_boxProd_cycleGraph le_rfl (by omega)
/-- Concrete witness for `(3, 5)`: `a₁'(C₃ □ C₅) = 3`. -/
theorem mctBobStartThreshold_cycleGraph_three_boxProd_cycleGraph_five :
    mctBobStartThreshold (cycleGraph 3 □ cycleGraph 5) 1 = 3 :=
  mctBobStartThreshold_cycleGraph_boxProd_cycleGraph le_rfl (by omega)
/-- Concrete witness for `(4, 4)`: `a₁(C₄ □ C₄) = 4`. -/
theorem mctAliceThreshold_cycleGraph_four_boxProd_cycleGraph_four :
    mctAliceThreshold (cycleGraph 4 □ cycleGraph 4) 1 = 4 :=
  mctAliceThreshold_cycleGraph_boxProd_cycleGraph (by omega) le_rfl
/-- Concrete witness for `(4, 4)`: `a₁'(C₄ □ C₄) = 4`. -/
theorem mctBobStartThreshold_cycleGraph_four_boxProd_cycleGraph_four :
    mctBobStartThreshold (cycleGraph 4 □ cycleGraph 4) 1 = 4 :=
  mctBobStartThreshold_cycleGraph_boxProd_cycleGraph (by omega) le_rfl

end Witnesses

end Papers.arxiv_2207_03203
