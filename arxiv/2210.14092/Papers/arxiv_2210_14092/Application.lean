module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kavya. R. Nair, M. S. Sunitha, "Operations
   on Fuzzy Incidence Graphs and Strong Incidence Domination", arXiv:2210.14092v1,
   https://arxiv.org/abs/2210.14092v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2210_14092.Tensor
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Collaboration Network Application of Tensor Products of Fuzzy Incidence Graphs

Formalization of the two-group research collaboration network modeled as the tensor product
$X_1 \diamond X_2$ of fuzzy incidence graphs on $P_3$ and $P_4$, proving that both factor graphs
and their tensor product are strong fuzzy incidence graphs (`SFIG`), verifying the 4-team strong
incidence dominating set $\{(a, u), (a, v), (b, v), (c, u)\}$, and establishing that the minimum
`SIDS` cardinality is `4` and the strong incidence domination number (`SIDN`) is `0.6`, proved
under standard Lean axioms.

## Vertex indexing conventions

- `collabGroup1 : FuzzyIncidenceGraph (Fin 3)` on `pathGraph 3` (`0 - 1 - 2`):
  `0 = b`, `1 = a` (center vertex), `2 = c`.
- `collabGroup2 : FuzzyIncidenceGraph (Fin 4)` on `pathGraph 4` (`0 - 1 - 2 - 3`):
  `0 = x`, `1 = u`, `2 = v`, `3 = w`.
- `collabDomSet : Finset (Fin 3 × Fin 4)`:
  `{(1, 1), (1, 2), (0, 2), (2, 1)}`, representing `{(a, u), (a, v), (b, v), (c, u)}`.

## Main declarations

- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.collabGroup1`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.collabGroup2`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.collabDomSet`
- `Papers.arxiv_2210_14092.FuzzyIncidenceGraph.collab_network_isSFIG_and_minSIDS`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.14092v1`), Section 7
(Application, Fig. 6): `FuzzyIncidenceGraph.collabGroup1`, `FuzzyIncidenceGraph.collabGroup2`,
`FuzzyIncidenceGraph.collabDomSet`, and `FuzzyIncidenceGraph.collab_network_isSFIG_and_minSIDS`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_14092

open SimpleGraph

namespace FuzzyIncidenceGraph

/-! ### 1. Acyclicity Helper for Path-Graph Fuzzy Incidence Graphs -/

section PathGraphSFIG

/-- Every fuzzy incidence graph whose underlying simple graph is `pathGraph n` is a strong fuzzy
incidence graph (`SFIG`), since `pathGraph n` is acyclic and thus contains no active cycles. -/
theorem isSFIG_of_graph_eq_pathGraph {n : ℕ} {X : FuzzyIncidenceGraph (Fin n)}
    (hG : X.graph = pathGraph n) : X.IsSFIG := by
  rw [X.fuzzyIncidenceGraph_isSFIG_iff_forall_isWFIC]
  intro v c hc
  have hle : X.activeGraph ≤ pathGraph n := hG ▸ X.activeGraph_le
  have hc' : (c.map (SimpleGraph.Hom.ofLE hle)).IsCycle := hc.map Function.injective_id
  exact ((SimpleGraph.isAcyclic_pathGraph n) _ hc').elim

end PathGraphSFIG

/-! ### 2. Research Group 1 (`P₃` on `0 = b, 1 = a, 2 = c`) -/

section CollabGroup1

/-- Edge membership weights on `pathGraph 3` (`0 = b, 1 = a, 2 = c`):
$\rho(ab) = 0.5$ and $\rho(ac) = 0.6$. -/
def collabGroup1Rho (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) then 0.5
  else if e = s(1, 2) then 0.6
  else 0

/-- Directed incidence pair weights on `pathGraph 3` (`0 = b, 1 = a, 2 = c`):
$\eta(b, ab) = 0.2$, $\eta(a, ab) = 0.3$, $\eta(a, ac) = 0.4$, $\eta(c, ac) = 0.5$. -/
def collabGroup1Eta (u v : Fin 3) : ℝ :=
  if u = 0 ∧ v = 1 then 0.2
  else if u = 1 ∧ v = 0 then 0.3
  else if u = 1 ∧ v = 2 then 0.4
  else if u = 2 ∧ v = 1 then 0.5
  else 0

private lemma pathGraph3_adj_iff (u v : Fin 3) :
    (pathGraph 3).Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) := by
  fin_cases u <;> fin_cases v <;> decide

/-- Fuzzy incidence graph `collabGroup1` representing the first 3-person research group on
`pathGraph 3` (`0 = b, 1 = a, 2 = c`). -/
def collabGroup1 : FuzzyIncidenceGraph (Fin 3) where
  graph := pathGraph 3
  pairMem := Set.univ
  eps := fun _ ↦ 1
  rho := collabGroup1Rho
  eta d := collabGroup1Eta d.fst d.snd
  eps_nonneg _ := by norm_num
  eps_le_one _ := le_rfl
  rho_nonneg e := by dsimp [collabGroup1Rho]; split_ifs <;> norm_num
  rho_eq_zero_of_notMem e he := by
    induction e with | h u v =>
    have h := (pathGraph3_adj_iff u v).not.mp he
    simp only [not_or] at h
    dsimp [collabGroup1Rho]
    simp [h.1, h.2]
  rho_le u v := by dsimp [collabGroup1Rho]; simp; split_ifs <;> norm_num
  eta_nonneg d := by dsimp [collabGroup1Eta]; split_ifs <;> norm_num
  eta_eq_zero_of_notMem d hd := (hd (Set.mem_univ d)).elim
  eta_le d := by
    have hadj := d.adj
    revert hadj
    change ∀ h : (pathGraph 3).Adj d.fst d.snd,
      collabGroup1Eta d.fst d.snd ≤ min 1 (collabGroup1Rho s(d.fst, d.snd))
    generalize d.fst = u, d.snd = v
    fin_cases u <;> fin_cases v <;> intro h
    all_goals
      first | exact absurd h (by decide) | (dsimp [collabGroup1Eta, collabGroup1Rho]; norm_num)

@[simp]
theorem collabGroup1_graph : collabGroup1.graph = pathGraph 3 := rfl

theorem collabGroup1_isSFIG : collabGroup1.IsSFIG :=
  isSFIG_of_graph_eq_pathGraph rfl

private lemma collabGroup1_eta_pos_of_adj {u v : Fin 3} (h : (pathGraph 3).Adj u v) :
    0 < collabGroup1Eta u v := by
  revert h
  fin_cases u <;> fin_cases v <;> intro h
  all_goals
    first | exact absurd h (by decide) | (dsimp [collabGroup1Eta]; norm_num)

theorem collabGroup1_activeGraph : collabGroup1.activeGraph = pathGraph 3 := by
  ext u v
  refine ⟨fun h ↦ collabGroup1.activeGraph_le h, fun h ↦ ?_⟩
  exact (collabGroup1.activeGraph_adj u v).mpr
    ⟨h, collabGroup1_eta_pos_of_adj h, collabGroup1_eta_pos_of_adj h.symm⟩

theorem collabGroup1_strongNeighborGraph : collabGroup1.strongNeighborGraph = pathGraph 3 := by
  rw [collabGroup1_isSFIG.strongNeighborGraph_eq_activeGraph, collabGroup1_activeGraph]

private lemma collabGroup1_isSIN_iff (u v : Fin 3) :
    collabGroup1.IsSIN u v ↔ (pathGraph 3).Adj u v := by
  rw [← collabGroup1.strongNeighborGraph_adj, collabGroup1_strongNeighborGraph]

theorem collabGroup1_not_isIsolatedSIN (i : Fin 3) : ¬ collabGroup1.IsIsolatedSIN i := by
  rw [collabGroup1.isIsolatedSIN_iff]
  fin_cases i
  · exact fun h ↦ h 1 ((collabGroup1_isSIN_iff 0 1).mpr (by decide))
  · exact fun h ↦ h 0 ((collabGroup1_isSIN_iff 1 0).mpr (by decide))
  · exact fun h ↦ h 1 ((collabGroup1_isSIN_iff 2 1).mpr (by decide))

/-- Strong vertex weights `![0.2, 0.3, 0.5]` on `collabGroup1` (`0 = b, 1 = a, 2 = c`). -/
def collabGroup1Weight : Fin 3 → ℝ := ![0.2, 0.3, 0.5]

theorem collabGroup1_vertexStrongWeight (i : Fin 3) :
    collabGroup1.vertexStrongWeight i = collabGroup1Weight i := by
  have hne : (collabGroup1.strongNeighborSet i).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact mt (collabGroup1.isIsolatedSIN_iff_strongNeighborSet_eq_empty i).mpr
      (collabGroup1_not_isIsolatedSIN i)
  refine le_antisymm ?_ ?_
  · clear hne
    fin_cases i
    · have h01 : (pathGraph 3).Adj 0 1 := by decide
      calc
        collabGroup1.vertexStrongWeight 0
            ≤ collabGroup1.eta ⟨(0, 1), h01⟩ :=
          collabGroup1.vertexStrongWeight_le_eta_of_isSIN
            ((collabGroup1_isSIN_iff 0 1).mpr h01) h01
        _ = collabGroup1Weight 0 := by simp [collabGroup1, collabGroup1Eta, collabGroup1Weight]
    · have h10 : (pathGraph 3).Adj 1 0 := by decide
      calc
        collabGroup1.vertexStrongWeight 1
            ≤ collabGroup1.eta ⟨(1, 0), h10⟩ :=
          collabGroup1.vertexStrongWeight_le_eta_of_isSIN
            ((collabGroup1_isSIN_iff 1 0).mpr h10) h10
        _ = collabGroup1Weight 1 := by simp [collabGroup1, collabGroup1Eta, collabGroup1Weight]
    · have h21 : (pathGraph 3).Adj 2 1 := by decide
      calc
        collabGroup1.vertexStrongWeight 2
            ≤ collabGroup1.eta ⟨(2, 1), h21⟩ :=
          collabGroup1.vertexStrongWeight_le_eta_of_isSIN
            ((collabGroup1_isSIN_iff 2 1).mpr h21) h21
        _ = collabGroup1Weight 2 := by simp [collabGroup1, collabGroup1Eta, collabGroup1Weight]
  · rw [collabGroup1.le_vertexStrongWeight_iff hne]
    clear hne
    intro y _ hxy
    change (pathGraph 3).Adj i y at hxy
    change collabGroup1Weight i ≤ collabGroup1Eta i y
    revert hxy
    fin_cases i <;> fin_cases y <;> intro hxy
    all_goals
      first
      | exact absurd hxy (by decide)
      | (simp [collabGroup1Weight, collabGroup1Eta]; done)
      | (simp [collabGroup1Weight, collabGroup1Eta]; norm_num)

end CollabGroup1

/-! ### 3. Research Group 2 (`P₄` on `0 = x, 1 = u, 2 = v, 3 = w`) -/

section CollabGroup2

/-- Edge membership weights on `pathGraph 4` (`0 = x, 1 = u, 2 = v, 3 = w`):
$\rho(xu) = 0.4$, $\rho(uv) = 0.3$, $\rho(vw) = 0.4$. -/
def collabGroup2Rho (e : Sym2 (Fin 4)) : ℝ :=
  if e = s(0, 1) then 0.4
  else if e = s(1, 2) then 0.3
  else if e = s(2, 3) then 0.4
  else 0

/-- Directed incidence pair weights on `pathGraph 4` (`0 = x, 1 = u, 2 = v, 3 = w`):
$\eta(x, xu) = 0.3$, $\eta(u, xu) = 0.2$, $\eta(u, uv) = 0.2$, $\eta(v, uv) = 0.1$,
$\eta(v, vw) = 0.3$, $\eta(w, vw) = 0.3$. -/
def collabGroup2Eta (p q : Fin 4) : ℝ :=
  if p = 0 ∧ q = 1 then 0.3
  else if p = 1 ∧ q = 0 then 0.2
  else if p = 1 ∧ q = 2 then 0.2
  else if p = 2 ∧ q = 1 then 0.1
  else if p = 2 ∧ q = 3 then 0.3
  else if p = 3 ∧ q = 2 then 0.3
  else 0

private lemma pathGraph4_adj_iff (p q : Fin 4) :
    (pathGraph 4).Adj p q ↔ s(p, q) = s(0, 1) ∨ s(p, q) = s(1, 2) ∨ s(p, q) = s(2, 3) := by
  fin_cases p <;> fin_cases q <;> decide

/-- Fuzzy incidence graph `collabGroup2` representing the second 4-person research group on
`pathGraph 4` (`0 = x, 1 = u, 2 = v, 3 = w`). -/
def collabGroup2 : FuzzyIncidenceGraph (Fin 4) where
  graph := pathGraph 4
  pairMem := Set.univ
  eps := fun _ ↦ 1
  rho := collabGroup2Rho
  eta d := collabGroup2Eta d.fst d.snd
  eps_nonneg _ := by norm_num
  eps_le_one _ := le_rfl
  rho_nonneg e := by dsimp [collabGroup2Rho]; split_ifs <;> norm_num
  rho_eq_zero_of_notMem e he := by
    induction e with | h p q =>
    have h := (pathGraph4_adj_iff p q).not.mp he
    simp only [not_or] at h
    dsimp [collabGroup2Rho]
    simp [h.1, h.2.1, h.2.2]
  rho_le p q := by dsimp [collabGroup2Rho]; simp; split_ifs <;> norm_num
  eta_nonneg d := by dsimp [collabGroup2Eta]; split_ifs <;> norm_num
  eta_eq_zero_of_notMem d hd := (hd (Set.mem_univ d)).elim
  eta_le d := by
    have hadj := d.adj
    revert hadj
    change ∀ h : (pathGraph 4).Adj d.fst d.snd,
      collabGroup2Eta d.fst d.snd ≤ min 1 (collabGroup2Rho s(d.fst, d.snd))
    generalize d.fst = p, d.snd = q
    fin_cases p <;> fin_cases q <;> intro h
    all_goals
      first | exact absurd h (by decide) | (dsimp [collabGroup2Eta, collabGroup2Rho]; norm_num)

@[simp]
theorem collabGroup2_graph : collabGroup2.graph = pathGraph 4 := rfl

theorem collabGroup2_isSFIG : collabGroup2.IsSFIG :=
  isSFIG_of_graph_eq_pathGraph rfl

private lemma collabGroup2_eta_pos_of_adj {p q : Fin 4} (h : (pathGraph 4).Adj p q) :
    0 < collabGroup2Eta p q := by
  revert h
  fin_cases p <;> fin_cases q <;> intro h
  all_goals
    first | exact absurd h (by decide) | (dsimp [collabGroup2Eta]; norm_num)

theorem collabGroup2_activeGraph : collabGroup2.activeGraph = pathGraph 4 := by
  ext p q
  refine ⟨fun h ↦ collabGroup2.activeGraph_le h, fun h ↦ ?_⟩
  exact (collabGroup2.activeGraph_adj p q).mpr
    ⟨h, collabGroup2_eta_pos_of_adj h, collabGroup2_eta_pos_of_adj h.symm⟩

theorem collabGroup2_strongNeighborGraph : collabGroup2.strongNeighborGraph = pathGraph 4 := by
  rw [collabGroup2_isSFIG.strongNeighborGraph_eq_activeGraph, collabGroup2_activeGraph]

private lemma collabGroup2_isSIN_iff (p q : Fin 4) :
    collabGroup2.IsSIN p q ↔ (pathGraph 4).Adj p q := by
  rw [← collabGroup2.strongNeighborGraph_adj, collabGroup2_strongNeighborGraph]

theorem collabGroup2_not_isIsolatedSIN (j : Fin 4) : ¬ collabGroup2.IsIsolatedSIN j := by
  rw [collabGroup2.isIsolatedSIN_iff]
  fin_cases j
  · exact fun h ↦ h 1 ((collabGroup2_isSIN_iff 0 1).mpr (by decide))
  · exact fun h ↦ h 0 ((collabGroup2_isSIN_iff 1 0).mpr (by decide))
  · exact fun h ↦ h 1 ((collabGroup2_isSIN_iff 2 1).mpr (by decide))
  · exact fun h ↦ h 2 ((collabGroup2_isSIN_iff 3 2).mpr (by decide))

/-- Strong vertex weights `![0.3, 0.2, 0.1, 0.3]` on `collabGroup2`
(`0 = x, 1 = u, 2 = v, 3 = w`). -/
def collabGroup2Weight : Fin 4 → ℝ := ![0.3, 0.2, 0.1, 0.3]

theorem collabGroup2_vertexStrongWeight (j : Fin 4) :
    collabGroup2.vertexStrongWeight j = collabGroup2Weight j := by
  have hne : (collabGroup2.strongNeighborSet j).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact mt (collabGroup2.isIsolatedSIN_iff_strongNeighborSet_eq_empty j).mpr
      (collabGroup2_not_isIsolatedSIN j)
  refine le_antisymm ?_ ?_
  · clear hne
    fin_cases j
    · have h01 : (pathGraph 4).Adj 0 1 := by decide
      calc
        collabGroup2.vertexStrongWeight 0
            ≤ collabGroup2.eta ⟨(0, 1), h01⟩ :=
          collabGroup2.vertexStrongWeight_le_eta_of_isSIN
            ((collabGroup2_isSIN_iff 0 1).mpr h01) h01
        _ = collabGroup2Weight 0 := by simp [collabGroup2, collabGroup2Eta, collabGroup2Weight]
    · have h10 : (pathGraph 4).Adj 1 0 := by decide
      calc
        collabGroup2.vertexStrongWeight 1
            ≤ collabGroup2.eta ⟨(1, 0), h10⟩ :=
          collabGroup2.vertexStrongWeight_le_eta_of_isSIN
            ((collabGroup2_isSIN_iff 1 0).mpr h10) h10
        _ = collabGroup2Weight 1 := by simp [collabGroup2, collabGroup2Eta, collabGroup2Weight]
    · have h21 : (pathGraph 4).Adj 2 1 := by decide
      calc
        collabGroup2.vertexStrongWeight 2
            ≤ collabGroup2.eta ⟨(2, 1), h21⟩ :=
          collabGroup2.vertexStrongWeight_le_eta_of_isSIN
            ((collabGroup2_isSIN_iff 2 1).mpr h21) h21
        _ = collabGroup2Weight 2 := by simp [collabGroup2, collabGroup2Eta, collabGroup2Weight]
    · have h32 : (pathGraph 4).Adj 3 2 := by decide
      calc
        collabGroup2.vertexStrongWeight 3
            ≤ collabGroup2.eta ⟨(3, 2), h32⟩ :=
          collabGroup2.vertexStrongWeight_le_eta_of_isSIN
            ((collabGroup2_isSIN_iff 3 2).mpr h32) h32
        _ = collabGroup2Weight 3 := by simp [collabGroup2, collabGroup2Eta, collabGroup2Weight]
  · rw [collabGroup2.le_vertexStrongWeight_iff hne]
    clear hne
    intro y _ hxy
    change (pathGraph 4).Adj j y at hxy
    change collabGroup2Weight j ≤ collabGroup2Eta j y
    revert hxy
    fin_cases j <;> fin_cases y <;> intro hxy
    all_goals
      first
      | exact absurd hxy (by decide)
      | (simp [collabGroup2Weight, collabGroup2Eta]; done)
      | (simp [collabGroup2Weight, collabGroup2Eta]; norm_num)

end CollabGroup2

/-! ### 4. Tensor Product Collaboration Network and Minimum SIDS -/

section CollabNetwork

/-- The 4-team strong incidence dominating set $\{(a, u), (a, v), (b, v), (c, u)\}$ of
`collabGroup1.tensorProd collabGroup2`, corresponding to `{(1, 1), (1, 2), (0, 2), (2, 1)}`. -/
def collabDomSet : Finset (Fin 3 × Fin 4) := {(1, 1), (1, 2), (0, 2), (2, 1)}

private lemma collab_isSIN_iff (z w : Fin 3 × Fin 4) :
    (collabGroup1.tensorProd collabGroup2).IsSIN z w ↔
      ((pathGraph 3).tensorProd (pathGraph 4)).Adj z w := by
  rw [tensorProd_isSIN_iff_of_isSFIG collabGroup1_isSFIG collabGroup2_isSFIG,
    collabGroup1_isSIN_iff, collabGroup2_isSIN_iff, SimpleGraph.tensorProd_adj]

private lemma collab_vertexStrongWeight_eq (z : Fin 3 × Fin 4) :
    (collabGroup1.tensorProd collabGroup2).vertexStrongWeight z =
      min (collabGroup1Weight z.1) (collabGroup2Weight z.2) := by
  rcases z with ⟨i, j⟩
  rw [tensorProd_vertexStrongWeight_eq collabGroup1_isSFIG collabGroup2_isSFIG
    (collabGroup1_not_isIsolatedSIN i) (collabGroup2_not_isIsolatedSIN j),
    collabGroup1_vertexStrongWeight, collabGroup2_vertexStrongWeight]

theorem collabDomSet_isSIDS :
    (collabGroup1.tensorProd collabGroup2).IsSIDS (collabDomSet : Set (Fin 3 × Fin 4)) := by
  rw [(collabGroup1.tensorProd collabGroup2).isSIDS_iff]
  rintro ⟨i, j⟩ hnot
  simp only [Finset.mem_coe] at hnot
  have hex : ∃ w ∈ collabDomSet, ((pathGraph 3).tensorProd (pathGraph 4)).Adj (i, j) w := by
    revert hnot
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨w, hw, hadj⟩ := hex
  exact ⟨w, hw, (collab_isSIN_iff (i, j) w).mpr hadj⟩

theorem collabDomSet_sidsWeight :
    (collabGroup1.tensorProd collabGroup2).sidsWeight collabDomSet = 0.6 := by
  rw [sidsWeight_def]
  have hsum : (∑ x ∈ collabDomSet, (collabGroup1.tensorProd collabGroup2).vertexStrongWeight x) =
      ∑ x ∈ collabDomSet, min (collabGroup1Weight x.1) (collabGroup2Weight x.2) :=
    Finset.sum_congr rfl fun x _ ↦ collab_vertexStrongWeight_eq x
  rw [hsum]
  simp only [collabDomSet]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp [collabGroup1Weight, collabGroup2Weight]
  norm_num

private def collabEvenComp : Finset (Fin 3 × Fin 4) :=
  {(1, 1), (1, 3), (0, 0), (0, 2), (2, 0), (2, 2)}

private def collabOddComp : Finset (Fin 3 × Fin 4) :=
  {(1, 0), (1, 2), (0, 1), (0, 3), (2, 1), (2, 3)}

private lemma collab_even_witness {D : Finset (Fin 3 × Fin 4)}
    (hD : (collabGroup1.tensorProd collabGroup2).IsSIDS (D : Set (Fin 3 × Fin 4))) :
    (∃ w : Fin 3 × Fin 4, (w = (1, 3) ∨ w = (0, 2) ∨ w = (2, 2)) ∧ (1, 1) ∈ D ∧ w ∈ D) ∨
      ((0, 0) ∈ D ∧ (2, 0) ∈ D) := by
  rw [(collabGroup1.tensorProd collabGroup2).isSIDS_iff] at hD
  by_cases h11 : ((1, 1) : Fin 3 × Fin 4) ∈ D
  · left
    by_cases h13 : ((1, 3) : Fin 3 × Fin 4) ∈ D
    · exact ⟨(1, 3), Or.inl rfl, h11, h13⟩
    · obtain ⟨w, hw, hsin⟩ := hD (1, 3) h13
      rw [collab_isSIN_iff] at hsin
      have hw_cases : w = (0, 2) ∨ w = (2, 2) := by
        rcases w with ⟨i, j⟩
        revert hsin
        fin_cases i <;> fin_cases j <;> decide
      exact ⟨w, Or.inr hw_cases, h11, hw⟩
  · right
    have h00 : ((0, 0) : Fin 3 × Fin 4) ∈ D := by
      by_contra hnot
      obtain ⟨w, hw, hsin⟩ := hD (0, 0) hnot
      rw [collab_isSIN_iff] at hsin
      have hw_eq : w = (1, 1) := by
        rcases w with ⟨i, j⟩
        revert hsin
        fin_cases i <;> fin_cases j <;> decide
      exact h11 (hw_eq ▸ hw)
    have h20 : ((2, 0) : Fin 3 × Fin 4) ∈ D := by
      by_contra hnot
      obtain ⟨w, hw, hsin⟩ := hD (2, 0) hnot
      rw [collab_isSIN_iff] at hsin
      have hw_eq : w = (1, 1) := by
        rcases w with ⟨i, j⟩
        revert hsin
        fin_cases i <;> fin_cases j <;> decide
      exact h11 (hw_eq ▸ hw)
    exact ⟨h00, h20⟩

private lemma collab_odd_witness {D : Finset (Fin 3 × Fin 4)}
    (hD : (collabGroup1.tensorProd collabGroup2).IsSIDS (D : Set (Fin 3 × Fin 4))) :
    (∃ w : Fin 3 × Fin 4, (w = (1, 0) ∨ w = (0, 1) ∨ w = (2, 1)) ∧ (1, 2) ∈ D ∧ w ∈ D) ∨
      ((0, 3) ∈ D ∧ (2, 3) ∈ D) := by
  rw [(collabGroup1.tensorProd collabGroup2).isSIDS_iff] at hD
  by_cases h12 : ((1, 2) : Fin 3 × Fin 4) ∈ D
  · left
    by_cases h10 : ((1, 0) : Fin 3 × Fin 4) ∈ D
    · exact ⟨(1, 0), Or.inl rfl, h12, h10⟩
    · obtain ⟨w, hw, hsin⟩ := hD (1, 0) h10
      rw [collab_isSIN_iff] at hsin
      have hw_cases : w = (0, 1) ∨ w = (2, 1) := by
        rcases w with ⟨i, j⟩
        revert hsin
        fin_cases i <;> fin_cases j <;> decide
      exact ⟨w, Or.inr hw_cases, h12, hw⟩
  · right
    have h03 : ((0, 3) : Fin 3 × Fin 4) ∈ D := by
      by_contra hnot
      obtain ⟨w, hw, hsin⟩ := hD (0, 3) hnot
      rw [collab_isSIN_iff] at hsin
      have hw_eq : w = (1, 2) := by
        rcases w with ⟨i, j⟩
        revert hsin
        fin_cases i <;> fin_cases j <;> decide
      exact h12 (hw_eq ▸ hw)
    have h23 : ((2, 3) : Fin 3 × Fin 4) ∈ D := by
      by_contra hnot
      obtain ⟨w, hw, hsin⟩ := hD (2, 3) hnot
      rw [collab_isSIN_iff] at hsin
      have hw_eq : w = (1, 2) := by
        rcases w with ⟨i, j⟩
        revert hsin
        fin_cases i <;> fin_cases j <;> decide
      exact h12 (hw_eq ▸ hw)
    exact ⟨h03, h23⟩

private lemma collab_two_pair_card_and_weight {D S : Finset (Fin 3 × Fin 4)}
    {p q : Fin 3 × Fin 4} (hpq : p ≠ q)
    (hpD : p ∈ D) (hqD : q ∈ D) (hpS : p ∈ S) (hqS : q ∈ S) :
    2 ≤ (D ∩ S).card ∧
      (collabGroup1.tensorProd collabGroup2).vertexStrongWeight p +
        (collabGroup1.tensorProd collabGroup2).vertexStrongWeight q ≤
        ∑ z ∈ D ∩ S, (collabGroup1.tensorProd collabGroup2).vertexStrongWeight z := by
  have hsub : ({p, q} : Finset (Fin 3 × Fin 4)) ⊆ D ∩ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hpD, hpS⟩
    · exact Finset.mem_inter.mpr ⟨hqD, hqS⟩
  have hcard : ({p, q} : Finset (Fin 3 × Fin 4)).card = 2 := Finset.card_pair hpq
  refine ⟨hcard ▸ Finset.card_le_card hsub, ?_⟩
  have hsum_pair :
      (∑ z ∈ ({p, q} : Finset (Fin 3 × Fin 4)),
        (collabGroup1.tensorProd collabGroup2).vertexStrongWeight z) =
      (collabGroup1.tensorProd collabGroup2).vertexStrongWeight p +
        (collabGroup1.tensorProd collabGroup2).vertexStrongWeight q :=
    Finset.sum_pair hpq
  exact hsum_pair ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦
    (collabGroup1.tensorProd collabGroup2).vertexStrongWeight_nonneg z

private lemma collab_card_and_weight_ge_of_isSIDS {D : Finset (Fin 3 × Fin 4)}
    (hD : (collabGroup1.tensorProd collabGroup2).IsSIDS (D : Set (Fin 3 × Fin 4))) :
    4 ≤ D.card ∧ 0.6 ≤ (collabGroup1.tensorProd collabGroup2).sidsWeight D := by
  have heven : 2 ≤ (D ∩ collabEvenComp).card ∧
      0.3 ≤ ∑ z ∈ D ∩ collabEvenComp,
        (collabGroup1.tensorProd collabGroup2).vertexStrongWeight z := by
    rcases collab_even_witness hD with ⟨w, hw_cases, h11, hw⟩ | ⟨h00, h20⟩
    · rcases hw_cases with rfl | rfl | rfl
      · obtain ⟨hc, hwsum⟩ := collab_two_pair_card_and_weight (S := collabEvenComp)
          (p := (1, 1)) (q := (1, 3)) (by decide) h11 hw (by decide) (by decide)
        refine ⟨hc, le_trans ?_ hwsum⟩
        rw [collab_vertexStrongWeight_eq, collab_vertexStrongWeight_eq]
        simp [collabGroup1Weight, collabGroup2Weight]; norm_num
      · obtain ⟨hc, hwsum⟩ := collab_two_pair_card_and_weight (S := collabEvenComp)
          (p := (1, 1)) (q := (0, 2)) (by decide) h11 hw (by decide) (by decide)
        refine ⟨hc, le_trans ?_ hwsum⟩
        rw [collab_vertexStrongWeight_eq, collab_vertexStrongWeight_eq]
        simp [collabGroup1Weight, collabGroup2Weight]; norm_num
      · obtain ⟨hc, hwsum⟩ := collab_two_pair_card_and_weight (S := collabEvenComp)
          (p := (1, 1)) (q := (2, 2)) (by decide) h11 hw (by decide) (by decide)
        refine ⟨hc, le_trans ?_ hwsum⟩
        rw [collab_vertexStrongWeight_eq, collab_vertexStrongWeight_eq]
        simp [collabGroup1Weight, collabGroup2Weight]; norm_num
    · obtain ⟨hc, hwsum⟩ := collab_two_pair_card_and_weight (S := collabEvenComp)
        (p := (0, 0)) (q := (2, 0)) (by decide) h00 h20 (by decide) (by decide)
      refine ⟨hc, le_trans ?_ hwsum⟩
      rw [collab_vertexStrongWeight_eq, collab_vertexStrongWeight_eq]
      simp [collabGroup1Weight, collabGroup2Weight]; norm_num
  have hodd : 2 ≤ (D ∩ collabOddComp).card ∧
      0.3 ≤ ∑ z ∈ D ∩ collabOddComp,
        (collabGroup1.tensorProd collabGroup2).vertexStrongWeight z := by
    rcases collab_odd_witness hD with ⟨w, hw_cases, h12, hw⟩ | ⟨h03, h23⟩
    · rcases hw_cases with rfl | rfl | rfl
      · obtain ⟨hc, hwsum⟩ := collab_two_pair_card_and_weight (S := collabOddComp)
          (p := (1, 2)) (q := (1, 0)) (by decide) h12 hw (by decide) (by decide)
        refine ⟨hc, le_trans ?_ hwsum⟩
        rw [collab_vertexStrongWeight_eq, collab_vertexStrongWeight_eq]
        simp [collabGroup1Weight, collabGroup2Weight]; norm_num
      · obtain ⟨hc, hwsum⟩ := collab_two_pair_card_and_weight (S := collabOddComp)
          (p := (1, 2)) (q := (0, 1)) (by decide) h12 hw (by decide) (by decide)
        refine ⟨hc, le_trans ?_ hwsum⟩
        rw [collab_vertexStrongWeight_eq, collab_vertexStrongWeight_eq]
        simp [collabGroup1Weight, collabGroup2Weight]; norm_num
      · obtain ⟨hc, hwsum⟩ := collab_two_pair_card_and_weight (S := collabOddComp)
          (p := (1, 2)) (q := (2, 1)) (by decide) h12 hw (by decide) (by decide)
        refine ⟨hc, le_trans ?_ hwsum⟩
        rw [collab_vertexStrongWeight_eq, collab_vertexStrongWeight_eq]
        simp [collabGroup1Weight, collabGroup2Weight]; norm_num
    · obtain ⟨hc, hwsum⟩ := collab_two_pair_card_and_weight (S := collabOddComp)
        (p := (0, 3)) (q := (2, 3)) (by decide) h03 h23 (by decide) (by decide)
      refine ⟨hc, le_trans ?_ hwsum⟩
      rw [collab_vertexStrongWeight_eq, collab_vertexStrongWeight_eq]
      simp [collabGroup1Weight, collabGroup2Weight]; norm_num
  have hdisj_comp : Disjoint collabEvenComp collabOddComp := by decide
  have hdisj : Disjoint (D ∩ collabEvenComp) (D ∩ collabOddComp) :=
    hdisj_comp.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsub_D : (D ∩ collabEvenComp) ∪ (D ∩ collabOddComp) ⊆ D :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  refine ⟨?_, ?_⟩
  · calc
      4 = 2 + 2 := rfl
      _ ≤ (D ∩ collabEvenComp).card + (D ∩ collabOddComp).card := Nat.add_le_add heven.1 hodd.1
      _ = ((D ∩ collabEvenComp) ∪ (D ∩ collabOddComp)).card :=
        (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ D.card := Finset.card_le_card hsub_D
  · rw [sidsWeight_def]
    calc
      (0.6 : ℝ) = 0.3 + 0.3 := by norm_num
      _ ≤ (∑ z ∈ D ∩ collabEvenComp,
              (collabGroup1.tensorProd collabGroup2).vertexStrongWeight z) +
            ∑ z ∈ D ∩ collabOddComp,
              (collabGroup1.tensorProd collabGroup2).vertexStrongWeight z :=
        add_le_add heven.2 hodd.2
      _ = ∑ z ∈ (D ∩ collabEvenComp) ∪ (D ∩ collabOddComp),
            (collabGroup1.tensorProd collabGroup2).vertexStrongWeight z :=
        (Finset.sum_union hdisj).symm
      _ ≤ ∑ z ∈ D, (collabGroup1.tensorProd collabGroup2).vertexStrongWeight z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_D fun z _ _ ↦
          (collabGroup1.tensorProd collabGroup2).vertexStrongWeight_nonneg z

/-- Main verification theorem for the two-group research collaboration network:
both `collabGroup1` ($P_3$) and `collabGroup2` ($P_4$) and their tensor product
`collabGroup1.tensorProd collabGroup2` are strong fuzzy incidence graphs (`SFIG`), the 4-team set
`collabDomSet = {(a, u), (a, v), (b, v), (c, u)}` is a strong incidence dominating set (`SIDS`),
the minimum `SIDS` cardinality is `4`, the strong incidence domination number (`SIDN`) is `0.6`,
and `collabDomSet` is a minimum-weight `SIDS`. -/
theorem collab_network_isSFIG_and_minSIDS :
    collabGroup1.IsSFIG ∧
      collabGroup2.IsSFIG ∧
      (collabGroup1.tensorProd collabGroup2).IsSFIG ∧
      (collabGroup1.tensorProd collabGroup2).IsSIDS (collabDomSet : Set (Fin 3 × Fin 4)) ∧
      (collabGroup1.tensorProd collabGroup2).minSIDSCard = 4 ∧
      (collabGroup1.tensorProd collabGroup2).sidn = 0.6 ∧
      (collabGroup1.tensorProd collabGroup2).IsMinWeightSIDS collabDomSet := by
  have hSFIG1 : collabGroup1.IsSFIG := collabGroup1_isSFIG
  have hSFIG2 : collabGroup2.IsSFIG := collabGroup2_isSFIG
  have hSFIG : (collabGroup1.tensorProd collabGroup2).IsSFIG := hSFIG1.tensorProd hSFIG2
  have hDom : (collabGroup1.tensorProd collabGroup2).IsSIDS
      (collabDomSet : Set (Fin 3 × Fin 4)) := collabDomSet_isSIDS
  have hCard : (collabGroup1.tensorProd collabGroup2).minSIDSCard = 4 := by
    refine le_antisymm ?_ ?_
    · exact ((collabGroup1.tensorProd collabGroup2).minSIDSCard_le_card_of_isSIDS hDom).trans_eq
        (by decide)
    · obtain ⟨D, hD, hDcard⟩ :=
        (collabGroup1.tensorProd collabGroup2).exists_isSIDS_card_eq_minSIDSCard
      exact (collab_card_and_weight_ge_of_isSIDS hD).1.trans_eq hDcard
  have hSidn : (collabGroup1.tensorProd collabGroup2).sidn = 0.6 := by
    refine le_antisymm ?_ ?_
    · rw [← collabDomSet_sidsWeight]
      exact (collabGroup1.tensorProd collabGroup2).sidn_le_sidsWeight hDom
    · obtain ⟨D, hD, hDw⟩ :=
        (collabGroup1.tensorProd collabGroup2).exists_isSIDS_sidsWeight_eq_sidn
      rw [← hDw]
      exact (collab_card_and_weight_ge_of_isSIDS hD).2
  have hMinW : (collabGroup1.tensorProd collabGroup2).IsMinWeightSIDS collabDomSet :=
    ⟨hDom, collabDomSet_sidsWeight.trans hSidn.symm⟩
  exact ⟨hSFIG1, hSFIG2, hSFIG, hDom, hCard, hSidn, hMinW⟩

end CollabNetwork

end FuzzyIncidenceGraph

end Papers.arxiv_2210_14092
