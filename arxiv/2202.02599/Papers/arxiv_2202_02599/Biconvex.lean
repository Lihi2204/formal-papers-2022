module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzo Gómez, Juan Gutiérrez, "Path
   eccentricity of graphs", arXiv:2202.02599 (v1), https://arxiv.org/abs/2202.02599. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.Basic
public import Papers.arxiv_2202_02599.BiconvexCore

/-!
# Dominating Paths and Path Eccentricity of Biconvex Bipartite Graphs

This module formalizes the endpoint-neighborhood analysis, dominating
path construction, path
eccentricity bound $\mathrm{pe}(G) \le 1$, and $K_{k, k+2}$ tightness
from Section 2.2 (`convex.tex`, lines 398–523) of Gómez and Gutiérrez, *Path eccentricity of
graphs* (`arXiv:2202.02599v1`), under standard Lean axioms.

## Main declarations

- **Counterexample and sharp repair for the endpoint-neighborhood corollary**:
  `biconvexFirstLastCounterexample`, `connected_biconvexFirstLastCounterexample`,
  `isBiconvexOrdering_biconvexFirstLastCounterexample`,
  `cor_firstlast_second_inclusion_counterexample`,
  `algDomPathBiconvex_literal_line16_not_isPath`,
  `cor_firstlast_left`, `cor_firstlast_right_repaired`.
- **Repaired dominating-path construction, upper bound, and $K_{k, k+2}$ tightness**:
  `algDomPathBiconvex`, `thm_dompath_biconvex`,
  `exists_isDominatingPath_one_of_isBiconvexBipartite`, `cor_biconvexbound`,
  `pathEccent_completeBipartiteGraph_add_two`, `biconvexbound_tight`.

## Source correspondence

- `convex.tex` lines 398–408:
  `biconvexFirstLastCounterexample`, `cor_firstlast_second_inclusion_counterexample`,
  `cor_firstlast_left`, `cor_firstlast_right_repaired`.
- `convex.tex` lines 427–510:
  `algDomPathBiconvex`, `thm_dompath_biconvex`,
  `exists_isDominatingPath_one_of_isBiconvexBipartite`.
- `convex.tex` lines 514–523 (Corollary 3 and $K_{k, k+2}$ tightness):
  `cor_biconvexbound`, `pathEccent_completeBipartiteGraph_add_two`, `biconvexbound_tight`.

## Formalization Notes

In `arXiv:2202.02599v1` (`convex.tex`, lines 398–408), Corollary 2 states
that for the complete bipartite decomposition $(K_1, J_1), \dots, (K_k, J_k)$ of $G_p$,
$N_G(x_j) \subseteq V(K_k) \cup J_k$ holds for all $j \in \{R, \dots, n\}$. On the $6$-vertex
connected biconvex caterpillar `biconvexFirstLastCounterexample` with $X = \{x_0, x_1, x_2\}$,
$Y = \{y_0, y_1, y_2\}$, $N(x_0) = \{y_0, y_1\}$, $N(x_1) = \{y_1, y_2\}$, and $N(x_2) = \{y_1\}$,
the anchors are $L = 0$ and $R = 1$, $G_p = G[\{x_0, x_1\} \cup Y] \cong P_5$ has decomposition
$K_1 = \{x_0, y_0, y_1\}$, $J_1 = \emptyset$, $K_2 = \{x_1, y_2\}$, $J_2 = \emptyset$, and
$N_G(x_2) = \{y_1\}$ is disjoint from $V(K_2) \cup J_2 = \{x_1, y_2\}$
(`cor_firstlast_second_inclusion_counterexample`). Moreover, in `convex.tex` line 449
(Algorithm 3, line 16), testing $V(P') \cap N_G(x_n) = \emptyset$ rather than
$V(P \cdot P') \cap N_G(x_n) = \emptyset$ on the same graph appends $y_1$ a second time to
$P = \langle x_0, y_1 \rangle$ and $P' = \langle x_1 \rangle$, producing the non-simple walk
$\langle x_0, y_1, x_1, y_1 \rangle$ (`algDomPathBiconvex_literal_line16_not_isPath`); similarly,
when $k = 1$ and $\ell_X(K_1) = r_X(K_1)$, concatenating $\langle \ell_X(K_1) \rangle$ with
$\langle r_Y(K_1), r_X(K_1) \rangle$ repeats $\ell_X(K_1)$. We prove the sharp repaired right-tail
property that every $y \in N_G(x_j)$ ($j \ge R$) is adjacent to $r_X(K_k)$ and lies in
$V(K_{k-1}) \cup V(K_k) \cup J_k$ when $k \ge 2$ (`cor_firstlast_right_repaired`), and formalize
the repaired construction `algDomPathBiconvex` establishing Theorem 3 and
Corollary 3 (`thm_dompath_biconvex`, `cor_biconvexbound`).
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

/-! ### 3. Counterexample and Sharp Repair for Endpoint Neighborhoods -/

section FirstLastCorollary

private def cExAdj : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → Prop
  | Sum.inl i, Sum.inr b => (i.1 = 0 ∧ b.1 ≤ 1) ∨ (i.1 = 1 ∧ 1 ≤ b.1) ∨ (i.1 = 2 ∧ b.1 = 1)
  | Sum.inr b, Sum.inl i => (i.1 = 0 ∧ b.1 ≤ 1) ∨ (i.1 = 1 ∧ 1 ≤ b.1) ∨ (i.1 = 2 ∧ b.1 = 1)
  | _, _ => False

/-- Six-vertex connected biconvex caterpillar on `Fin 3 ⊕ Fin 3` with $N(x_0) = \{y_0, y_1\}$,
$N(x_1) = \{y_1, y_2\}$, and $N(x_2) = \{y_1\}$. -/
def biconvexFirstLastCounterexample : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj := cExAdj
  symm := ⟨by rintro (i | b) (j | c) <;> simp [cExAdj]⟩
  loopless := ⟨by rintro (i | b) <;> simp [cExAdj]⟩

/-- Left-to-right adjacency criterion in `biconvexFirstLastCounterexample`. -/
@[simp]
theorem biconvexFirstLastCounterexample_adj_inl_inr (i b : Fin 3) :
    biconvexFirstLastCounterexample.Adj (Sum.inl i) (Sum.inr b) ↔
      (i.1 = 0 ∧ b.1 ≤ 1) ∨ (i.1 = 1 ∧ 1 ≤ b.1) ∨ (i.1 = 2 ∧ b.1 = 1) := by rfl

/-- Right-to-left adjacency criterion in `biconvexFirstLastCounterexample`. -/
@[simp]
theorem biconvexFirstLastCounterexample_adj_inr_inl (b i : Fin 3) :
    biconvexFirstLastCounterexample.Adj (Sum.inr b) (Sum.inl i) ↔
      (i.1 = 0 ∧ b.1 ≤ 1) ∨ (i.1 = 1 ∧ 1 ≤ b.1) ∨ (i.1 = 2 ∧ b.1 = 1) := by rfl

/-- Left-part vertices are pairwise non-adjacent in `biconvexFirstLastCounterexample`. -/
@[simp]
theorem not_biconvexFirstLastCounterexample_adj_inl_inl (i j : Fin 3) :
    ¬ biconvexFirstLastCounterexample.Adj (Sum.inl i) (Sum.inl j) := by exact id

/-- Right-part vertices are pairwise non-adjacent in `biconvexFirstLastCounterexample`. -/
@[simp]
theorem not_biconvexFirstLastCounterexample_adj_inr_inr (b c : Fin 3) :
    ¬ biconvexFirstLastCounterexample.Adj (Sum.inr b) (Sum.inr c) := by exact id

/-- Left part $X = \{x_0, x_1, x_2\}$ of `biconvexFirstLastCounterexample`. -/
def cExPartX : Set (Fin 3 ⊕ Fin 3) := Set.range Sum.inl

/-- Right part $Y = \{y_0, y_1, y_2\}$ of `biconvexFirstLastCounterexample`. -/
def cExPartY : Set (Fin 3 ⊕ Fin 3) := Set.range Sum.inr

/-- Standard enumeration of `cExPartX`. -/
noncomputable def cExXOrd : Fin 3 ≃ ↑cExPartX := Equiv.ofInjective Sum.inl Sum.inl_injective

/-- Standard enumeration of `cExPartY`. -/
noncomputable def cExYOrd : Fin 3 ≃ ↑cExPartY := Equiv.ofInjective Sum.inr Sum.inr_injective

/-- Underlying vertex of `cExXOrd i`. -/
@[simp] theorem cExXOrd_coe (i : Fin 3) : (cExXOrd i).1 = Sum.inl i := by rfl

/-- Underlying vertex of `cExYOrd b`. -/
@[simp] theorem cExYOrd_coe (b : Fin 3) : (cExYOrd b).1 = Sum.inr b := by rfl

/-- `biconvexFirstLastCounterexample` is connected. -/
theorem connected_biconvexFirstLastCounterexample :
    biconvexFirstLastCounterexample.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  suffices h : ∀ w : Fin 3 ⊕ Fin 3, biconvexFirstLastCounterexample.Reachable (Sum.inr 1) w from
    (h u).symm.trans (h v)
  rintro (i | b)
  · exact Adj.reachable (by have := i.2; simp; omega)
  · fin_cases b
    · exact (Adj.reachable (v := Sum.inl 0) (by simp)).trans (Adj.reachable (by simp))
    · exact .rfl
    · exact (Adj.reachable (v := Sum.inl 1) (by simp)).trans (Adj.reachable (by simp))

/-- `(cExXOrd, cExYOrd)` is a biconvex ordering of `biconvexFirstLastCounterexample`. -/
theorem isBiconvexOrdering_biconvexFirstLastCounterexample :
    IsBiconvexOrdering biconvexFirstLastCounterexample cExPartX cExPartY cExXOrd cExYOrd := by
  have hbip : biconvexFirstLastCounterexample.IsBipartiteWith cExPartX cExPartY := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨b, hb⟩; cases hb
    · rintro (i | b) (j | c) hadj
      · exact False.elim hadj
      · exact Or.inl ⟨⟨i, rfl⟩, ⟨c, rfl⟩⟩
      · exact Or.inr ⟨⟨b, rfl⟩, ⟨j, rfl⟩⟩
      · exact False.elim hadj
  have hcov : cExPartX ∪ cExPartY = Set.univ := by ext (i | b) <;> simp [cExPartX, cExPartY]
  rw [isBiconvexOrdering_iff, isConvexOrdering_iff, isConvexOrdering_iff]
  refine ⟨⟨hbip, hcov, ?_⟩, ⟨hbip.symm, Set.union_comm _ _ ▸ hcov, ?_⟩⟩
  · rintro _ ⟨b, rfl⟩ i j k hij hjk hi hk
    have := i.2; have := j.2; have := k.2; have := b.2
    have h1 : i.1 ≤ j.1 := hij; have h2 : j.1 ≤ k.1 := hjk
    simp only [cExXOrd_coe, biconvexFirstLastCounterexample_adj_inr_inl] at hi hk ⊢; omega
  · rintro _ ⟨i, rfl⟩ a b c hab hbc ha hc
    have := a.2; have := b.2; have := c.2; have := i.2
    have h1 : a.1 ≤ b.1 := hab; have h2 : b.1 ≤ c.1 := hbc
    simp only [cExYOrd_coe, biconvexFirstLastCounterexample_adj_inl_inr] at ha hc ⊢; omega

/-- `biconvexFirstLastCounterexample` has extremal anchors `anchorLIdx = 0` and `anchorRIdx = 1`. -/
theorem anchors_biconvexFirstLastCounterexample :
    anchorLIdx biconvexFirstLastCounterexample cExXOrd cExYOrd = 0 ∧
      anchorRIdx biconvexFirstLastCounterexample cExXOrd cExYOrd = 1 := by
  have hconn := connected_biconvexFirstLastCounterexample
  have hbic := isBiconvexOrdering_biconvexFirstLastCounterexample
  obtain ⟨hadjL, _, _⟩ := anchorLIdx_spec hconn hbic
  obtain ⟨hadjR, _, _⟩ := anchorRIdx_spec hconn hbic
  simp only [cExXOrd_coe, cExYOrd_coe, biconvexFirstLastCounterexample_adj_inl_inr] at hadjL hadjR
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Counterexample to the right-tail neighborhood inclusion $N_G(x_j) \subseteq V(K_k) \cup J_k$
($j \ge R$): on `biconvexFirstLastCounterexample`, `(cExXOrd, cExYOrd)` satisfies
`anchorLIdx = 0 ≤ 1 = anchorRIdx` (and hence all three conclusions of Abbas–Stewart's lemma), yet
in every complete bipartite decomposition `d` of $G_p$, `d.len = 2`,
`Subtype.val '' d.K ⟨0, d.len_pos⟩ = {x_0, y_0, y_1}`, `d.J ⟨0, d.len_pos⟩ = ∅`,
`Subtype.val '' d.K d.lastIdx = {x_1, y_2}`, `d.J d.lastIdx = ∅`, and `N_G(x_2) = {y_1}` is
disjoint from `Subtype.val '' (d.K d.lastIdx ∪ d.J d.lastIdx)`. -/
theorem cor_firstlast_second_inclusion_counterexample
    (hLR : anchorLIdx biconvexFirstLastCounterexample cExXOrd cExYOrd ≤
      anchorRIdx biconvexFirstLastCounterexample cExXOrd cExYOrd)
    (d : CompleteBipartiteDecomp
      (biconvexCoreGraph biconvexFirstLastCounterexample cExXOrd cExYOrd)
      (biconvexCorePartX biconvexFirstLastCounterexample cExXOrd cExYOrd)
      (biconvexCorePartY biconvexFirstLastCounterexample cExXOrd cExYOrd)
      (biconvexCoreXOrd hLR)
      (biconvexCoreYOrd biconvexFirstLastCounterexample cExXOrd cExYOrd)) :
    d.len = 2 ∧
      Subtype.val '' d.K ⟨0, d.len_pos⟩ = {Sum.inl 0, Sum.inr 0, Sum.inr 1} ∧
      d.J ⟨0, d.len_pos⟩ = ∅ ∧
      Subtype.val '' d.K d.lastIdx = {Sum.inl 1, Sum.inr 2} ∧
      d.J d.lastIdx = ∅ ∧
      biconvexFirstLastCounterexample.neighborSet (cExXOrd 2).1 = {Sum.inr 1} ∧
      Disjoint (biconvexFirstLastCounterexample.neighborSet (cExXOrd 2).1)
        (Subtype.val '' (d.K d.lastIdx ∪ d.J d.lastIdx)) ∧
      ¬ (biconvexFirstLastCounterexample.neighborSet (cExXOrd 2).1 ⊆
        Subtype.val '' (d.K d.lastIdx ∪ d.J d.lastIdx)) := by
  have hconn := connected_biconvexFirstLastCounterexample
  have hbic := isBiconvexOrdering_biconvexFirstLastCounterexample
  obtain ⟨hL0, hR1⟩ := anchors_biconvexFirstLastCounterexample
  have hS := biconvexCore_isStrongBipartiteOrdering hconn hbic hLR
  have hcardX : biconvexCoreCardX biconvexFirstLastCounterexample cExXOrd cExYOrd = 2 := by
    simp [biconvexCoreCardX_def, hL0, hR1]
  have hxOrd_val : ∀ t : Fin (biconvexCoreCardX biconvexFirstLastCounterexample cExXOrd cExYOrd),
      ((biconvexCoreXOrd hLR t).1 : Fin 3 ⊕ Fin 3) = Sum.inl ⟨t.1, by omega⟩ := fun t ↦ by
    rw [biconvexCoreXOrd_coe_val, cExXOrd_coe]
    congr 1; ext; simp [hL0]
  have hyOrd_val : ∀ b : Fin 3,
      ((biconvexCoreYOrd biconvexFirstLastCounterexample cExXOrd cExYOrd b).1 : Fin 3 ⊕ Fin 3) =
        Sum.inr b := fun _ ↦ by simp
  have hcardX_pos : 0 < biconvexCoreCardX biconvexFirstLastCounterexample cExXOrd cExYOrd := by
    omega
  have hK0_eq := d.K_zero_eq hS hcardX_pos (by decide)
  let t0 : Fin (biconvexCoreCardX biconvexFirstLastCounterexample cExXOrd cExYOrd) :=
    ⟨0, hcardX_pos⟩
  let t1 : Fin (biconvexCoreCardX biconvexFirstLastCounterexample cExXOrd cExYOrd) :=
    ⟨1, by omega⟩
  have hx0_K0 : (biconvexCoreXOrd hLR t0).1 ∈ d.K ⟨0, d.len_pos⟩ := by
    have hidx : d.lXIdx ⟨0, d.len_pos⟩ = t0 := Fin.ext d.lXIdx_zero_val
    simpa [d.lX_def, hidx] using (d.lX_mem_K ⟨0, d.len_pos⟩).1
  have hy0_K0 :
      (biconvexCoreYOrd biconvexFirstLastCounterexample cExXOrd cExYOrd 0).1 ∈
        d.K ⟨0, d.len_pos⟩ := by
    have hidx : d.lYIdx ⟨0, d.len_pos⟩ = 0 := Fin.ext d.lYIdx_zero_val
    simpa [d.lY_def, hidx] using (d.lY_mem_K ⟨0, d.len_pos⟩).1
  have hx1_not_K0 : (biconvexCoreXOrd hLR t1).1 ∉ d.K ⟨0, d.len_pos⟩ := by
    rw [hK0_eq]; rintro (h1 | h2)
    · rw [SimpleGraph.mem_neighborSet, biconvexCoreGraph_adj, hxOrd_val, hxOrd_val] at h1
      simp at h1
    · rw [SimpleGraph.mem_neighborSet, biconvexCoreGraph_adj, hyOrd_val, hxOrd_val] at h2
      simp [t1] at h2
  have hrX0 : (d.rXIdx ⟨0, d.len_pos⟩).1 = 0 := by
    have := (d.rXIdx ⟨0, d.len_pos⟩).2; by_contra hne0
    have heq : d.rXIdx ⟨0, d.len_pos⟩ = t1 := by ext; change _ = 1; omega
    exact hx1_not_K0 (heq ▸ (d.rX_mem_K ⟨0, d.len_pos⟩).1)
  have hy1_K0 :
      (biconvexCoreYOrd biconvexFirstLastCounterexample cExXOrd cExYOrd 1).1 ∈
        d.K ⟨0, d.len_pos⟩ := by
    rw [hK0_eq]; left
    rw [SimpleGraph.mem_neighborSet, biconvexCoreGraph_adj, hxOrd_val, hyOrd_val]; simp
  have hy2_not_K0 :
      (biconvexCoreYOrd biconvexFirstLastCounterexample cExXOrd cExYOrd 2).1 ∉
        d.K ⟨0, d.len_pos⟩ := by
    rw [hK0_eq]; rintro (h1 | h2)
    · rw [SimpleGraph.mem_neighborSet, biconvexCoreGraph_adj, hxOrd_val, hyOrd_val] at h1
      simp at h1
    · rw [SimpleGraph.mem_neighborSet, biconvexCoreGraph_adj, hyOrd_val, hyOrd_val] at h2
      simp at h2
  have hrY0 : (d.rYIdx ⟨0, d.len_pos⟩).1 = 1 := by
    have hge1 : 1 ≤ (d.rYIdx ⟨0, d.len_pos⟩).1 :=
      ((d.mem_K_yOrd_iff hS ⟨0, d.len_pos⟩ 1).mp hy1_K0).2
    have := (d.rYIdx ⟨0, d.len_pos⟩).2; by_contra hne1
    exact hy2_not_K0 ((show d.rYIdx ⟨0, d.len_pos⟩ = 2 from Fin.ext (by omega)) ▸
      (d.rY_mem_K ⟨0, d.len_pos⟩).1)
  have hadj_x1_y2 : (biconvexCoreGraph biconvexFirstLastCounterexample cExXOrd cExYOrd).Adj
      (biconvexCoreXOrd hLR t1).1
      (biconvexCoreYOrd biconvexFirstLastCounterexample cExXOrd cExYOrd 2).1 := by
    rw [biconvexCoreGraph_adj, hxOrd_val, hyOrd_val]; simp [t1]
  have hlen_gt1 : 1 < d.len := by
    by_contra hle1
    have hnot : ¬ ((⟨0, d.len_pos⟩ : Fin d.len).1 + 1 < d.len) := by simp; omega
    have hx1_J0 : (biconvexCoreXOrd hLR t1).1 ∈ d.J ⟨0, d.len_pos⟩ := by
      rw [d.mem_J_xOrd_iff hS]; simp only [hrX0, hnot, ↓reduceDIte, t1]; omega
    exact hy2_not_K0 (d.prop_d_neighborSet_J_subset hS ⟨0, d.len_pos⟩ _ hx1_J0 hadj_x1_y2)
  have hlX1 : (d.lXIdx ⟨1, hlen_gt1⟩).1 = 1 := by
    have hgt : (d.rXIdx ⟨0, d.len_pos⟩).1 < (d.lXIdx ⟨1, hlen_gt1⟩).1 :=
      d.rXIdx_lt_succ ⟨0, d.len_pos⟩ hlen_gt1
    have hlt := (d.lXIdx ⟨1, hlen_gt1⟩).2; omega
  have hrX1 : (d.rXIdx ⟨1, hlen_gt1⟩).1 = 1 := by
    have := Fin.le_iff_val_le_val.mp (d.lXIdx_le_rXIdx ⟨1, hlen_gt1⟩)
    have := (d.rXIdx ⟨1, hlen_gt1⟩).2; omega
  have hlen_eq : d.len = 2 := by
    by_contra hne2; have hgt2 : 1 + 1 < d.len := by omega
    have hgt : (d.rXIdx ⟨1, hlen_gt1⟩).1 < (d.lXIdx ⟨2, hgt2⟩).1 :=
      d.rXIdx_lt_succ ⟨1, hlen_gt1⟩ hgt2
    have := (d.lXIdx ⟨2, hgt2⟩).2; omega
  have hlY1 : (d.lYIdx ⟨1, hlen_gt1⟩).1 = 2 := by
    have hgt : (d.rYIdx ⟨0, d.len_pos⟩).1 < (d.lYIdx ⟨1, hlen_gt1⟩).1 :=
      d.rYIdx_lt_succ ⟨0, d.len_pos⟩ hlen_gt1
    have := (d.lYIdx ⟨1, hlen_gt1⟩).2; omega
  have hrY1 : (d.rYIdx ⟨1, hlen_gt1⟩).1 = 2 := by
    have := Fin.le_iff_val_le_val.mp (d.lYIdx_le_rYIdx ⟨1, hlen_gt1⟩)
    have := (d.rYIdx ⟨1, hlen_gt1⟩).2; omega
  have hJ0_empty : d.J ⟨0, d.len_pos⟩ = ∅ := by
    ext w; simp only [Set.mem_empty_iff_false, iff_false]; intro hwJ
    have h01 : (⟨0, d.len_pos⟩ : Fin d.len).1 + 1 < d.len := hlen_gt1
    rcases (d.J_iff ⟨0, d.len_pos⟩ w).mp hwJ with ⟨t, ht1, ht2, _⟩ | ⟨b, hb1, hb2, _⟩
    · simp only [h01, ↓reduceDIte] at ht2; change _ < (d.lXIdx ⟨1, hlen_gt1⟩).1 at ht2; omega
    · simp only [h01, ↓reduceDIte] at hb2; change _ < (d.lYIdx ⟨1, hlen_gt1⟩).1 at hb2; omega
  have hlast_eq : d.lastIdx = ⟨1, hlen_gt1⟩ := Fin.ext (by simp [d.lastIdx_def, hlen_eq])
  have hK0_img : Subtype.val '' d.K ⟨0, d.len_pos⟩ = {Sum.inl 0, Sum.inr 0, Sum.inr 1} := by
    ext v; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨w, hwK, rfl⟩
      rcases (d.K_iff ⟨0, d.len_pos⟩ w).mp hwK with ⟨t, _, ht2, rfl⟩ | ⟨b, _, hb2, rfl⟩
      · rw [hxOrd_val]; left; congr 1
        have := Fin.le_iff_val_le_val.mp ht2; exact Fin.ext (by change t.1 = 0; omega)
      · rw [hyOrd_val]; have := Fin.le_iff_val_le_val.mp hb2
        rcases (by omega : b.1 = 0 ∨ b.1 = 1) with hb0 | hb1
        · exact Or.inr (Or.inl (congrArg Sum.inr (Fin.ext hb0)))
        · exact Or.inr (Or.inr (congrArg Sum.inr (Fin.ext hb1)))
    · rintro (rfl | rfl | rfl)
      · exact ⟨(biconvexCoreXOrd hLR t0).1, hx0_K0, by rw [hxOrd_val]; rfl⟩
      · exact ⟨(biconvexCoreYOrd _ cExXOrd cExYOrd 0).1, hy0_K0, hyOrd_val 0⟩
      · exact ⟨(biconvexCoreYOrd _ cExXOrd cExYOrd 1).1, hy1_K0, hyOrd_val 1⟩
  have hK1_img : Subtype.val '' d.K d.lastIdx = {Sum.inl 1, Sum.inr 2} := by
    rw [hlast_eq]; ext v; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hwK, rfl⟩
      rcases (d.K_iff ⟨1, hlen_gt1⟩ w).mp hwK with ⟨t, ht1, ht2, rfl⟩ | ⟨b, hb1, hb2, rfl⟩
      · rw [hxOrd_val]; left; congr 1
        have := Fin.le_iff_val_le_val.mp ht1; have := Fin.le_iff_val_le_val.mp ht2
        exact Fin.ext (by change t.1 = 1; omega)
      · rw [hyOrd_val]; right; congr 1
        have := Fin.le_iff_val_le_val.mp hb1; have := Fin.le_iff_val_le_val.mp hb2
        exact Fin.ext (by change b.1 = 2; omega)
    · rintro (rfl | rfl)
      · refine ⟨(biconvexCoreXOrd hLR t1).1, ?_, by rw [hxOrd_val]; rfl⟩
        rw [d.mem_K_xOrd_iff hS]; exact ⟨Fin.le_iff_val_le_val.mpr (by simp [hlX1, t1]),
          Fin.le_iff_val_le_val.mpr (by simp [hrX1, t1])⟩
      · refine ⟨(biconvexCoreYOrd _ cExXOrd cExYOrd 2).1, ?_, hyOrd_val 2⟩
        rw [d.mem_K_yOrd_iff hS]; exact ⟨Fin.le_iff_val_le_val.mpr (by simp [hlY1]),
          Fin.le_iff_val_le_val.mpr (by simp [hrY1])⟩
  have hJ1_empty : d.J d.lastIdx = ∅ := by
    rw [hlast_eq]; ext w; simp only [Set.mem_empty_iff_false, iff_false]; intro hwJ
    have hnot : ¬ ((⟨1, hlen_gt1⟩ : Fin d.len).1 + 1 < d.len) := by simp [hlen_eq]
    rcases (d.J_iff ⟨1, hlen_gt1⟩ w).mp hwJ with ⟨t, _, ht2, _⟩ | ⟨b, _, hb2, _⟩
    · simp only [hnot, ↓reduceDIte] at ht2; have := t.2; omega
    · simp only [hnot, ↓reduceDIte] at hb2; have := b.2; omega
  have hNx2 : biconvexFirstLastCounterexample.neighborSet (cExXOrd 2).1 = {Sum.inr 1} := by
    ext (i | b); · simp
    simp [Set.mem_singleton_iff, Fin.ext_iff]
  have hdisj : Disjoint (biconvexFirstLastCounterexample.neighborSet (cExXOrd 2).1)
      (Subtype.val '' (d.K d.lastIdx ∪ d.J d.lastIdx)) := by
    rw [hNx2, hJ1_empty, Set.union_empty, hK1_img, Set.disjoint_singleton_left]; simp
  refine ⟨hlen_eq, hK0_img, hJ0_empty, hK1_img, hJ1_empty, hNx2, hdisj, fun hsub ↦ ?_⟩
  have hmem : (Sum.inr 1 : Fin 3 ⊕ Fin 3) ∈
      biconvexFirstLastCounterexample.neighborSet (cExXOrd 2).1 := by simp
  exact Set.disjoint_left.mp hdisj hmem (hsub hmem)

/-- On `biconvexFirstLastCounterexample`, the partial-walk guard `V(P') ∩ N_G(x_n) = ∅` (where
`P = ⟨x_0, y_1⟩` and `P' = ⟨x_1⟩`) evaluates to true even though `y_1` already belongs to `P`, so
appending the unique neighbor `y_1 ∈ N_G(x_2)` yields `⟨x_0, y_1, x_1, y_1⟩`, which is not a simple
path. -/
theorem algDomPathBiconvex_literal_line16_not_isPath
    (hadj01 : biconvexFirstLastCounterexample.Adj (Sum.inl 0) (Sum.inr 1))
    (hadj11 : biconvexFirstLastCounterexample.Adj (Sum.inr 1) (Sum.inl 1)) :
    let P : biconvexFirstLastCounterexample.Walk (Sum.inl 0) (Sum.inr 1) := Walk.cons hadj01 .nil
    let P' : biconvexFirstLastCounterexample.Walk (Sum.inl 1) (Sum.inl 1) := Walk.nil
    let P_full := (P.append (Walk.cons hadj11 P')).append (Walk.cons hadj11.symm Walk.nil)
    walkVertSet P' ∩ biconvexFirstLastCounterexample.neighborSet (Sum.inl 2) = ∅ ∧
      (walkVertSet (P.append (Walk.cons hadj11 P')) ∩
        biconvexFirstLastCounterexample.neighborSet (Sum.inl 2)).Nonempty ∧ ¬ P_full.IsPath := by
  refine ⟨?_, ⟨Sum.inr 1, by simp, by simp⟩, by rw [Walk.isPath_def]; simp⟩
  ext v; simp only [walkVertSet_nil, Set.mem_inter_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl; simp

/-- **Left-tail endpoint neighborhood inclusion**: in any connected biconvex graph with
`anchorLIdx ≤ anchorRIdx` and complete bipartite decomposition `d` of $G_p$, every vertex
`(xOrd i).1` with `i ≤ anchorLIdx` satisfies
`G.neighborSet (xOrd i).1 ⊆ Subtype.val '' d.K ⟨0, d.len_pos⟩`. -/
theorem cor_firstlast_left {V : Type*} {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd)
    (d : CompleteBipartiteDecomp (biconvexCoreGraph G xOrd yOrd)
      (biconvexCorePartX G xOrd yOrd) (biconvexCorePartY G xOrd yOrd)
      (biconvexCoreXOrd hLR) (biconvexCoreYOrd G xOrd yOrd))
    {i : Fin n} (hi : i ≤ anchorLIdx G xOrd yOrd) :
    G.neighborSet (xOrd i).1 ⊆ Subtype.val '' d.K ⟨0, d.len_pos⟩ := by
  intro y hy
  have hyL := biconvexCore_neighborSet_subset_left hconn hbic hLR hi le_rfl hy
  let y_p : ↑(biconvexCoreVerts G xOrd yOrd) :=
    ⟨y, Or.inr (hbic.isBipartiteWith.mem_of_mem_adj (xOrd i).2 hy)⟩
  have hadj_p : (biconvexCoreGraph G xOrd yOrd).Adj
      (biconvexCoreXOrd hLR ⟨0, Nat.succ_pos _⟩).1 y_p := by
    rw [biconvexCoreGraph_adj]; simpa using hyL
  refine ⟨y_p, ?_, rfl⟩
  rw [d.K_zero_eq (biconvexCore_isStrongBipartiteOrdering hconn hbic hLR)
    (Nat.succ_pos _) (NeZero.pos m)]
  exact Or.inl hadj_p

/-- **Sharp repaired right-tail endpoint neighborhood inclusion**: in any connected biconvex graph
with `anchorLIdx ≤ anchorRIdx` and complete bipartite decomposition `d` of $G_p$, for every `j`
with `anchorRIdx ≤ j` and every `y ∈ G.neighborSet (xOrd j).1`:
1. `y ∈ G.neighborSet (xOrd anchorRIdx).1`,
2. `y` lifts to a vertex `y_p ∈ Y_p` adjacent in $G_p$ (and in $G$) to `d.rX d.lastIdx`, and
3. `y` belongs to `Subtype.val '' (d.K d.lastIdx ∪ d.J d.lastIdx)`, or `2 ≤ d.len` and `y` belongs
   to `Subtype.val '' d.K ⟨d.len - 2, _⟩`. -/
theorem cor_firstlast_right_repaired {V : Type*} {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd)
    (d : CompleteBipartiteDecomp (biconvexCoreGraph G xOrd yOrd)
      (biconvexCorePartX G xOrd yOrd) (biconvexCorePartY G xOrd yOrd)
      (biconvexCoreXOrd hLR) (biconvexCoreYOrd G xOrd yOrd))
    {j : Fin n} (hj : anchorRIdx G xOrd yOrd ≤ j) {y : V} (hy : y ∈ G.neighborSet (xOrd j).1) :
    y ∈ G.neighborSet (xOrd (anchorRIdx G xOrd yOrd)).1 ∧
      (∃ y_p : ↑(biconvexCoreVerts G xOrd yOrd), y_p.1 = y ∧
        (biconvexCoreGraph G xOrd yOrd).Adj (d.rX d.lastIdx) y_p) ∧
      G.Adj (d.rX d.lastIdx).1 y ∧
      (y ∈ Subtype.val '' (d.K d.lastIdx ∪ d.J d.lastIdx) ∨
        ∃ h2 : 2 ≤ d.len, y ∈ Subtype.val '' d.K ⟨d.len - 2, by omega⟩) := by
  have hS := biconvexCore_isStrongBipartiteOrdering hconn hbic hLR
  have hyR := biconvexCore_neighborSet_subset_right hconn hbic hLR le_rfl hj hy
  have hyY := hbic.isBipartiteWith.mem_of_mem_adj (xOrd j).2 hy
  let y_p : ↑(biconvexCoreVerts G xOrd yOrd) := ⟨y, Or.inr hyY⟩
  let lastCoreIdx : Fin (biconvexCoreCardX G xOrd yOrd) :=
    ⟨biconvexCoreCardX G xOrd yOrd - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩
  have hxR_val : (biconvexCoreXOrd hLR lastCoreIdx).1.1 = (xOrd (anchorRIdx G xOrd yOrd)).1 :=
    biconvexCoreXOrd_last_coe_val hLR
  have hadj_xR : (biconvexCoreGraph G xOrd yOrd).Adj (biconvexCoreXOrd hLR lastCoreIdx).1 y_p := by
    rw [biconvexCoreGraph_adj, hxR_val]; exact hyR
  have hadj_rX : (biconvexCoreGraph G xOrd yOrd).Adj (d.rX d.lastIdx) y_p := by
    rcases d.mem_last_rX_or_J hS (Nat.succ_pos _) with heq | hmemJ
    · exact heq ▸ hadj_xR
    · exact (d.prop_a_completeBipartite hS d.lastIdx).2.2 _ (d.rX_mem_K d.lastIdx) y_p
        ⟨d.prop_d_neighborSet_J_subset hS d.lastIdx _ hmemJ hadj_xR, hyY⟩
  refine ⟨hyR, ⟨y_p, rfl, hadj_rX⟩, hadj_rX, ?_⟩
  obtain ⟨t, hyt⟩ := Set.mem_iUnion.mp (d.iUnion_K_union_J hS ▸ Set.mem_univ y_p)
  by_cases ht_last : t = d.lastIdx
  · exact Or.inl ⟨y_p, ht_last ▸ hyt, rfl⟩
  · have ht_lt : t.1 < d.len - 1 := by
      have hne : t.1 ≠ d.len - 1 := fun h ↦ ht_last (Fin.ext (by simp [d.lastIdx_def, h]))
      have := t.2; omega
    rcases hyt with hyKt | hyJt
    · by_cases ht2 : t.1 + 1 < d.lastIdx.1
      · exact False.elim (d.prop_a_not_adj_gt_succ hS ht2 y_p hyKt
          (d.rX d.lastIdx) (d.rX_mem_K d.lastIdx).1 hadj_rX.symm)
      · have hlast_val : d.lastIdx.1 = d.len - 1 := by rw [d.lastIdx_def]
        have h2 : 2 ≤ d.len := by omega
        have ht_eq : t = ⟨d.len - 2, by omega⟩ := Fin.ext (by change t.1 = d.len - 2; omega)
        exact Or.inr ⟨h2, y_p, ht_eq ▸ hyKt, rfl⟩
    · exact False.elim (Set.disjoint_left.mp (d.pairwise_disjoint_block hS ht_last)
        (Or.inl (d.prop_d_neighborSet_J_subset hS t y_p hyJt hadj_rX.symm))
        (Or.inl (d.rX_mem_K d.lastIdx).1))

end FirstLastCorollary

/-! ### 4. Repaired Dominating-Path Algorithm, Upper Bound, and $K_{k, k+2}$ Tightness -/

section BiconvexDomPath

variable {V : Type*}

private theorem mem_support_append_iff' {G : SimpleGraph V} {u v w : V}
    (P : G.Walk u v) (Q : G.Walk v w) (z : V) :
    z ∈ (P.append Q).support ↔ z ∈ P.support ∨ z ∈ Q.support := by
  simp only [← mem_walkVertSet, walkVertSet_append, Set.mem_union]

private theorem isPath_append_of_inter_end {G : SimpleGraph V} {u v w : V}
    {P : G.Walk u v} {Q : G.Walk v w} (hP : P.IsPath) (hQ : Q.IsPath)
    (hinter : ∀ z ∈ P.support, z ∈ Q.support → z = v) : (P.append Q).IsPath := by
  induction P with
  | nil => simpa using hQ
  | @cons a _ c hadj P' ih =>
    rw [Walk.cons_isPath_iff] at hP; rw [Walk.cons_append, Walk.cons_isPath_iff]
    refine ⟨ih hP.1 hQ fun z hzP' hzQ ↦ hinter z (List.mem_cons_of_mem a hzP') hzQ, fun ha ↦ ?_⟩
    exact ((mem_support_append_iff' P' Q a).mp ha).elim hP.2 fun haQ ↦
      hP.2 (hinter a List.mem_cons_self haQ ▸ P'.end_mem_support)

private theorem rYIdx_le_last {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (d : CompleteBipartiteDecomp G X Y xOrd yOrd) (t : Fin d.len) :
    d.rYIdx t ≤ d.rYIdx d.lastIdx := by
  rcases eq_or_lt_of_le (show t ≤ d.lastIdx from
    Fin.le_iff_val_le_val.mpr (by rw [d.lastIdx_def]; exact Nat.le_sub_one_of_lt t.2)) with
    rfl | hlt
  · exact le_rfl
  · have hlt_val : t.1 < d.len - 1 := by simpa [d.lastIdx_def] using Fin.lt_def.mp hlt
    have ht1 : t.1 + 1 < d.len := by omega
    have hlt1 : (d.rYIdx t).1 < (d.lYIdx ⟨t.1 + 1, ht1⟩).1 := d.rYIdx_lt_succ t ht1
    have hle2 : d.lYIdx ⟨t.1 + 1, ht1⟩ ≤ d.lYIdx d.lastIdx := d.lYIdx_strictMono.monotone
      (Fin.le_iff_val_le_val.mpr (by simp [d.lastIdx_def]; omega))
    exact Fin.le_iff_val_le_val.mpr (le_trans hlt1.le (le_trans hle2 (d.lYIdx_le_rYIdx d.lastIdx)))

private noncomputable def coreMinY (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) (x : V) :
    ↑(biconvexCoreVerts G xOrd yOrd) :=
  ⟨leftNeighbor G yOrd x, Or.inr (leftNeighbor_mem G yOrd x)⟩

private theorem coreMinY_first_mem_K_zero {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd)
    (d : CompleteBipartiteDecomp (biconvexCoreGraph G xOrd yOrd)
      (biconvexCorePartX G xOrd yOrd) (biconvexCorePartY G xOrd yOrd)
      (biconvexCoreXOrd hLR) (biconvexCoreYOrd G xOrd yOrd)) :
    coreMinY G xOrd yOrd (xOrd 0).1 ∈ d.K ⟨0, d.len_pos⟩ := by
  have hadj0 : G.Adj (xOrd 0).1 (coreMinY G xOrd yOrd (xOrd 0).1).1 :=
    adj_leftNeighbor_of_mem hconn (isBiconvexOrdering_iff.mp hbic).2 (xOrd 0).2
  obtain ⟨y_p, hy_pK, hy_peq⟩ := cor_firstlast_left hconn hbic hLR d (Fin.zero_le _) hadj0
  exact Subtype.ext hy_peq.symm ▸ hy_pK

private noncomputable def baseCoreWalk {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd)
    (d : CompleteBipartiteDecomp (biconvexCoreGraph G xOrd yOrd)
      (biconvexCorePartX G xOrd yOrd) (biconvexCorePartY G xOrd yOrd)
      (biconvexCoreXOrd hLR) (biconvexCoreYOrd G xOrd yOrd)) :
    (s₀ : ↑(biconvexCoreVerts G xOrd yOrd)) ×
      (biconvexCoreGraph G xOrd yOrd).Walk s₀ (d.rX d.lastIdx) := by
  classical
  let hS := biconvexCore_isStrongBipartiteOrdering hconn hbic hLR
  let y_min := coreMinY G xOrd yOrd (xOrd 0).1
  have hy_min_K := coreMinY_first_mem_K_zero hconn hbic hLR d
  exact if h1 : d.len = 1 then
    have h0_eq : (⟨0, d.len_pos⟩ : Fin d.len) = d.lastIdx := Fin.ext (by simp [d.lastIdx_def, h1])
    ⟨y_min, Walk.cons ((d.prop_a_completeBipartite hS d.lastIdx).2.2 _ (d.rX_mem_K _) y_min
      ⟨h0_eq ▸ hy_min_K, leftNeighbor_mem G yOrd (xOrd 0).1⟩).symm .nil⟩
  else
    have h01 : (⟨0, d.len_pos⟩ : Fin d.len).1 + 1 < d.len := by have := d.len_pos; simp; omega
    let v₀ : ↑(biconvexCoreVerts G xOrd yOrd) :=
      if G.Adj (xOrd 0).1 (d.rY ⟨0, d.len_pos⟩).1 then
        if d.loopExit ⟨0, d.len_pos⟩ h01 = d.rX ⟨0, d.len_pos⟩ then d.rY ⟨0, d.len_pos⟩
        else d.lX ⟨0, d.len_pos⟩
      else y_min
    have hv₀ : v₀ ∈ d.K ⟨0, d.len_pos⟩ := by
      dsimp [v₀]; split_ifs; · exact (d.rY_mem_K _).1
      · exact (d.lX_mem_K _).1
      · exact hy_min_K
    ⟨v₀, (d.prefixLoopWalk hS v₀ hv₀ (d.len - 1) (Nat.sub_lt d.len_pos Nat.one_pos)).append
      ((d.blockPath hS d.lastIdx (d.loopEntry v₀ d.lastIdx) (d.rX d.lastIdx)
        (d.loopEntry_mem_K hv₀ d.lastIdx) (d.rX_mem_K _).1).copy (by rw [d.lastIdx_def]) rfl)⟩

private theorem baseCoreWalk_spec {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd)
    (d : CompleteBipartiteDecomp (biconvexCoreGraph G xOrd yOrd)
      (biconvexCorePartX G xOrd yOrd) (biconvexCorePartY G xOrd yOrd)
      (biconvexCoreXOrd hLR) (biconvexCoreYOrd G xOrd yOrd)) :
    let W := (baseCoreWalk hconn hbic hLR d).2
    W.IsPath ∧ (∀ z ∈ W.support, ∃ t : Fin d.len, z ∈ d.K t) ∧
      (∃ y₀ ∈ W.support, G.Adj (xOrd 0).1 y₀.1) ∧
      (∀ t : Fin d.len, ∀ z ∈ d.K t, z ∈ W.support ∨
        ∃ q ∈ W.support, (biconvexCoreGraph G xOrd yOrd).Adj z q) ∧
      (∀ (t : ℕ) (ht : t + 1 < d.len), ∀ z ∈ d.J ⟨t, Nat.lt_of_succ_lt ht⟩,
        ∃ q ∈ W.support, (biconvexCoreGraph G xOrd yOrd).Adj z q) := by
  classical
  dsimp only
  let hS := biconvexCore_isStrongBipartiteOrdering hconn hbic hLR
  let hconn_p := biconvexCoreGraph_connected hconn hbic hLR
  let y_min := coreMinY G xOrd yOrd (xOrd 0).1
  have hy_min_K := coreMinY_first_mem_K_zero hconn hbic hLR d
  have hadj_first_ymin : G.Adj (xOrd 0).1 y_min.1 :=
    adj_leftNeighbor_of_mem hconn (isBiconvexOrdering_iff.mp hbic).2 (xOrd 0).2
  by_cases h1 : d.len = 1
  · have h0_eq : (⟨0, d.len_pos⟩ : Fin d.len) = d.lastIdx := Fin.ext (by simp [d.lastIdx_def, h1])
    have hy_last : y_min ∈ d.K d.lastIdx := h0_eq ▸ hy_min_K
    have hy_memY : y_min ∈ biconvexCorePartY G xOrd yOrd := leftNeighbor_mem G yOrd (xOrd 0).1
    have hadj1 := ((d.prop_a_completeBipartite hS d.lastIdx).2.2 _ (d.rX_mem_K _) y_min
      ⟨hy_last, hy_memY⟩).symm
    have hBW : baseCoreWalk hconn hbic hLR d = ⟨y_min, Walk.cons hadj1 .nil⟩ := by
      unfold baseCoreWalk; exact dite_eq_left h1
    rw [hBW]; dsimp only
    refine ⟨Walk.IsPath.cons Walk.IsPath.nil (fun h ↦ hadj1.ne (List.mem_singleton.mp h)), ?_,
      ⟨y_min, by simp, hadj_first_ymin⟩, ?_, fun _ ht ↦ by omega⟩
    · intro z hz; simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      exact hz.elim (fun h ↦ ⟨d.lastIdx, h ▸ hy_last⟩) (fun h ↦ ⟨d.lastIdx, h ▸ (d.rX_mem_K _).1⟩)
    · intro t z hzK
      rw [show t = d.lastIdx from Fin.ext (by have := t.2; simp [d.lastIdx_def, h1] at *; omega)]
        at hzK
      rcases hS.cover ▸ Set.mem_univ z with hzX | hzY
      · exact Or.inr ⟨y_min, by simp,
          (d.prop_a_completeBipartite hS d.lastIdx).2.2 z ⟨hzK, hzX⟩ y_min ⟨hy_last, hy_memY⟩⟩
      · exact Or.inr ⟨d.rX d.lastIdx, by simp,
          ((d.prop_a_completeBipartite hS d.lastIdx).2.2 _ (d.rX_mem_K _) z ⟨hzK, hzY⟩).symm⟩
  · have h01 : (⟨0, d.len_pos⟩ : Fin d.len).1 + 1 < d.len := by have := d.len_pos; simp; omega
    let v₀ : ↑(biconvexCoreVerts G xOrd yOrd) :=
      if G.Adj (xOrd 0).1 (d.rY ⟨0, d.len_pos⟩).1 then
        if d.loopExit ⟨0, d.len_pos⟩ h01 = d.rX ⟨0, d.len_pos⟩ then d.rY ⟨0, d.len_pos⟩
        else d.lX ⟨0, d.len_pos⟩
      else y_min
    have hv₀ : v₀ ∈ d.K ⟨0, d.len_pos⟩ := by
      dsimp [v₀]; split_ifs; · exact (d.rY_mem_K _).1
      · exact (d.lX_mem_K _).1
      · exact hy_min_K
    let hs : d.len - 1 < d.len := Nat.sub_lt d.len_pos Nat.one_pos
    let W_pre := d.prefixLoopWalk hS v₀ hv₀ (d.len - 1) hs
    let P_last0 := d.blockPath hS d.lastIdx (d.loopEntry v₀ d.lastIdx) (d.rX d.lastIdx)
      (d.loopEntry_mem_K hv₀ d.lastIdx) (d.rX_mem_K _).1
    let P_last := P_last0.copy (by rw [d.lastIdx_def]) rfl
    have hBW : baseCoreWalk hconn hbic hLR d = ⟨v₀, W_pre.append P_last⟩ := by
      unfold baseCoreWalk; exact dite_eq_right h1
    rw [hBW]; dsimp only
    obtain ⟨hWpath, hWsupp, hWsub⟩ := d.prefixLoopWalk_isPath_and_support hS v₀ hv₀ (d.len - 1) hs
    obtain ⟨hPlast0_path, hPlast0_sub⟩ := d.blockPath_isPath_and_subset hS d.lastIdx _ _
      (d.loopEntry_mem_K hv₀ d.lastIdx) (d.rX_mem_K _).1
    have hPlast_sub : ∀ z ∈ P_last.support, z ∈ d.K d.lastIdx := fun z hz ↦
      hPlast0_sub z (by simpa [P_last] using hz)
    have hpath : (W_pre.append P_last).IsPath :=
      isPath_append_of_inter_end hWpath (by simpa [P_last] using hPlast0_path) fun z hzW hzP ↦
        (hWsupp z hzW).elim id fun ⟨t, hts, hzKt⟩ ↦
          absurd (Or.inl (d.lastIdx_def ▸ hPlast_sub z hzP))
            (Set.disjoint_left.mp (d.pairwise_disjoint_block hS
              (Fin.ne_of_lt (Fin.mk_lt_mk.mpr hts))) (Or.inl hzKt))
    have hsupp_K : ∀ z ∈ (W_pre.append P_last).support, ∃ t : Fin d.len, z ∈ d.K t := fun z hz ↦
      ((mem_support_append_iff' W_pre P_last z).mp hz).elim
        (fun hzW ↦ (hWsupp z hzW).elim (fun h ↦ ⟨⟨d.len - 1, hs⟩, h ▸ d.loopEntry_mem_K hv₀ _⟩)
          fun ⟨t, _, hKt⟩ ↦ ⟨t, hKt⟩) (fun hzP ↦ ⟨d.lastIdx, hPlast_sub z hzP⟩)
    have hs0 : 0 < d.len - 1 := by simp at h01; omega
    let P_0 := d.blockPath hS ⟨0, d.len_pos⟩ (d.loopEntry v₀ ⟨0, d.len_pos⟩)
      (d.loopExit ⟨0, d.len_pos⟩ h01) (d.loopEntry_mem_K hv₀ _) (d.loopExit_mem_K _ h01)
    have hP0_sub : ∀ z ∈ P_0.support, z ∈ (W_pre.append P_last).support := fun z hz ↦
      (mem_support_append_iff' W_pre P_last z).mpr (Or.inl (hWsub 0 hs0 z hz))
    have hv0_mem := hP0_sub _ P_0.start_mem_support
    have hexit0_mem := hP0_sub _ P_0.end_mem_support
    have h0_bundle : (∃ y₀ ∈ (W_pre.append P_last).support, G.Adj (xOrd 0).1 y₀.1) ∧
        (∃ x₀ ∈ (W_pre.append P_last).support,
          x₀ ∈ d.K ⟨0, d.len_pos⟩ ∩ biconvexCorePartX G xOrd yOrd) ∧
        (∃ y₀ ∈ (W_pre.append P_last).support,
          y₀ ∈ d.K ⟨0, d.len_pos⟩ ∩ biconvexCorePartY G xOrd yOrd) := by
      by_cases hrY : G.Adj (xOrd 0).1 (d.rY ⟨0, d.len_pos⟩).1
      · by_cases hexit_rX : d.loopExit ⟨0, d.len_pos⟩ h01 = d.rX ⟨0, d.len_pos⟩
        · have hv0_eq : v₀ = d.rY ⟨0, d.len_pos⟩ := by simp [v₀, hrY, hexit_rX]
          exact ⟨⟨d.rY ⟨0, d.len_pos⟩, hv0_eq ▸ hv0_mem, hrY⟩,
            ⟨d.rX ⟨0, d.len_pos⟩, hexit_rX ▸ hexit0_mem, d.rX_mem_K _⟩,
            ⟨d.rY ⟨0, d.len_pos⟩, hv0_eq ▸ hv0_mem, d.rY_mem_K _⟩⟩
        · have hv0_eq : v₀ = d.lX ⟨0, d.len_pos⟩ := by simp [v₀, hrY, hexit_rX]
          have hexit_rY := (d.loopExit_eq_rX_or_rY _ h01).resolve_left hexit_rX
          exact ⟨⟨d.rY ⟨0, d.len_pos⟩, hexit_rY ▸ hexit0_mem, hrY⟩,
            ⟨d.lX ⟨0, d.len_pos⟩, hv0_eq ▸ hv0_mem, d.lX_mem_K _⟩,
            ⟨d.rY ⟨0, d.len_pos⟩, hexit_rY ▸ hexit0_mem, d.rY_mem_K _⟩⟩
      · have hv0_eq : v₀ = y_min := by simp [v₀, hrY]
        obtain ⟨x₀, hx₀P, hx₀K⟩ := d.blockPath_exists_mem_X_of_mem_Y_ne_rY hS ⟨0, d.len_pos⟩
          (d.loopEntry_mem_K hv₀ _) (by change v₀ ∈ _; rw [hv0_eq]; exact leftNeighbor_mem G yOrd _)
          (by change v₀ ≠ _; rw [hv0_eq]; intro h; exact hrY (h ▸ hadj_first_ymin))
          (d.loopExit_mem_K _ h01) (d.loopExit_eq_rX_or_rY _ h01)
        exact ⟨⟨y_min, hv0_eq ▸ hv0_mem, hadj_first_ymin⟩, ⟨x₀, hP0_sub x₀ hx₀P, hx₀K⟩,
          ⟨y_min, hv0_eq ▸ hv0_mem, hy_min_K, leftNeighbor_mem G yOrd (xOrd 0).1⟩⟩
    obtain ⟨hdom_first, ⟨x₀, hx₀W, hx₀K⟩, ⟨y₀, hy₀W, hy₀K⟩⟩ := h0_bundle
    obtain ⟨hdomJ, hdomMidK⟩ :=
      d.prefixLoopWalk_dominates_J_and_mid_K hS hconn_p v₀ hv₀ (d.len - 1) hs
    refine ⟨hpath, hsupp_K, hdom_first, fun t z hzK ↦ ?_, fun t ht z hzJ ↦ ?_⟩
    · rcases eq_or_lt_of_le (Nat.zero_le t.1) with ht0 | ht_pos
      · rw [show t = ⟨0, d.len_pos⟩ from Fin.ext ht0.symm] at hzK
        rcases hS.cover ▸ Set.mem_univ z with hzX | hzY
        · exact Or.inr ⟨y₀, hy₀W, (d.prop_a_completeBipartite hS _).2.2 z ⟨hzK, hzX⟩ y₀ hy₀K⟩
        · exact Or.inr ⟨x₀, hx₀W, ((d.prop_a_completeBipartite hS _).2.2 x₀ hx₀K z ⟨hzK, hzY⟩).symm⟩
      · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt t.2) with hts | ht_last
        · exact (hdomMidK t.1 ht_pos hts z hzK).elim
            (fun h ↦ Or.inl ((mem_support_append_iff' W_pre P_last z).mpr (Or.inl h)))
            (fun ⟨q, hq, hzq⟩ ↦ Or.inr ⟨q, (mem_support_append_iff' W_pre P_last q).mpr (Or.inl hq),
              hzq⟩)
        · rw [show t = d.lastIdx from Fin.ext (by simp [d.lastIdx_def, ht_last])] at hzK
          have h2 : d.len - 2 + 1 < d.len := by simp at h01; omega
          have hlr : d.loopEntry v₀ d.lastIdx = d.lX d.lastIdx ∨
              d.loopEntry v₀ d.lastIdx = d.lY d.lastIdx := by
            rw [show d.lastIdx = ⟨(d.len - 2) + 1, h2⟩ from
              Fin.ext (by simp [d.lastIdx_def]; simp at h01; omega)]
            exact d.loopEntry_succ_eq_lX_or_lY v₀ h2
          exact (d.blockPath_dominates_K hS d.lastIdx (d.loopEntry_mem_K hv₀ d.lastIdx)
            (d.rX_mem_K _).1 hlr (Or.inl rfl) z hzK).elim
            (fun h ↦ Or.inl ((mem_support_append_iff' W_pre P_last z).mpr
              (Or.inr (by simpa [P_last] using h))))
            (fun ⟨q, hq, hzq⟩ ↦ Or.inr ⟨q, (mem_support_append_iff' W_pre P_last q).mpr
              (Or.inr (by simpa [P_last] using hq)), hzq⟩)
    · obtain ⟨q, hqW, hzq⟩ := hdomJ t (by omega) z hzJ
      exact ⟨q, (mem_support_append_iff' W_pre P_last q).mpr (Or.inl hqW), hzq⟩

private noncomputable def fullCoreWalk {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd)
    (d : CompleteBipartiteDecomp (biconvexCoreGraph G xOrd yOrd)
      (biconvexCorePartX G xOrd yOrd) (biconvexCorePartY G xOrd yOrd)
      (biconvexCoreXOrd hLR) (biconvexCoreYOrd G xOrd yOrd)) :
    (s₀ : ↑(biconvexCoreVerts G xOrd yOrd)) × (e₀ : ↑(biconvexCoreVerts G xOrd yOrd)) ×
      (biconvexCoreGraph G xOrd yOrd).Walk s₀ e₀ := by
  classical
  let hS := biconvexCore_isStrongBipartiteOrdering hconn hbic hLR
  let hconn_p := biconvexCoreGraph_connected hconn hbic hLR
  let s₀ := (baseCoreWalk hconn hbic hLR d).1
  let W := (baseCoreWalk hconn hbic hLR d).2
  let lastX : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  exact if hJ : ∃ u ∈ d.J d.lastIdx, G.Adj (xOrd lastX).1 u.1 then
    let u := hJ.choose
    ⟨s₀, u, W.append (Walk.cons (d.adj_rX_of_mem_J_inter_Y hS hconn_p d.lastIdx
      ⟨hJ.choose_spec.1, hbic.isBipartiteWith.mem_of_mem_adj (xOrd lastX).2 hJ.choose_spec.2⟩)
      Walk.nil)⟩
  else if _ : ∃ q ∈ W.support, G.Adj (xOrd lastX).1 q.1 then
    ⟨s₀, d.rX d.lastIdx, W⟩
  else
    let u_any := coreMinY G xOrd yOrd (xOrd lastX).1
    have hadj_last : G.Adj (xOrd lastX).1 u_any.1 :=
      adj_leftNeighbor_of_mem hconn (isBiconvexOrdering_iff.mp hbic).2 (xOrd lastX).2
    have hadj_uany : (biconvexCoreGraph G xOrd yOrd).Adj (d.rX d.lastIdx) u_any :=
      (cor_firstlast_right_repaired hconn hbic hLR d
        (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (anchorRIdx G xOrd yOrd).isLt))
        hadj_last).2.2.1
    ⟨s₀, u_any, W.append (Walk.cons hadj_uany Walk.nil)⟩

private def biconvexCoreHom (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) :
    biconvexCoreGraph G xOrd yOrd →g G where
  toFun := Subtype.val
  map_rel' h := h

@[simp]
private theorem biconvexCoreHom_apply (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y)
    (u : ↑(biconvexCoreVerts G xOrd yOrd)) :
    biconvexCoreHom G xOrd yOrd u = u.1 := rfl

private theorem isDominatingPath_fullCoreWalk [Finite V] {G : SimpleGraph V} {X Y : Set V}
    {n m : ℕ} [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd)
    (d : CompleteBipartiteDecomp (biconvexCoreGraph G xOrd yOrd)
      (biconvexCorePartX G xOrd yOrd) (biconvexCorePartY G xOrd yOrd)
      (biconvexCoreXOrd hLR) (biconvexCoreYOrd G xOrd yOrd)) :
    IsDominatingPath G 1
      ((fullCoreWalk hconn hbic hLR d).2.2.map (biconvexCoreHom G xOrd yOrd)) := by
  classical
  let hS := biconvexCore_isStrongBipartiteOrdering hconn hbic hLR
  let hconn_p := biconvexCoreGraph_connected hconn hbic hLR
  let W := (baseCoreWalk hconn hbic hLR d).2
  obtain ⟨hWpath, hWsuppK, ⟨y_first, hy_firstW, hadj_first⟩, hdomK, hdomJ⟩ :=
    baseCoreWalk_spec hconn hbic hLR d
  let lastX : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let Q := (fullCoreWalk hconn hbic hLR d).2.2
  have hQ_bundle : Q.IsPath ∧ (∀ z ∈ W.support, z ∈ Q.support) ∧
      (∃ q ∈ Q.support, G.Adj (xOrd lastX).1 q.1) ∧
      (∀ z ∈ d.J d.lastIdx, ∃ q ∈ Q.support, (biconvexCoreGraph G xOrd yOrd).Adj z q) := by
    have hdom_JX_of_mem_K : ∀ {q : ↑(biconvexCoreVerts G xOrd yOrd)} {t : Fin d.len},
        q ∈ d.K t → G.Adj (xOrd lastX).1 q.1 →
        ∀ z ∈ d.J d.lastIdx, (biconvexCoreGraph G xOrd yOrd).Adj z q ∨
          (biconvexCoreGraph G xOrd yOrd).Adj z (d.rX d.lastIdx) := by
      intro q t hqKt hadj_xq z hzJ
      rcases hS.cover ▸ Set.mem_univ z with hzX | hzY
      · obtain ⟨b, rfl⟩ := mem_xOrd_of_mem (biconvexCoreYOrd G xOrd yOrd)
          (hbic.isBipartiteWith.mem_of_mem_adj (xOrd lastX).2 hadj_xq)
        obtain ⟨s, rfl⟩ := mem_xOrd_of_mem (biconvexCoreXOrd hLR) hzX
        have hb_le := ((d.mem_K_yOrd_iff hS t b).mp hqKt).2.trans (rYIdx_le_last d t)
        let lastCoreIdx : Fin (biconvexCoreCardX G xOrd yOrd) :=
          ⟨biconvexCoreCardX G xOrd yOrd - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩
        have hs_le : s ≤ lastCoreIdx := Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt s.isLt)
        have hyR := biconvexCore_neighborSet_subset_right hconn hbic hLR le_rfl
          (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (anchorRIdx G xOrd yOrd).isLt)) hadj_xq
        have hxR_val :
            (biconvexCoreXOrd hLR lastCoreIdx).1.1 = (xOrd (anchorRIdx G xOrd yOrd)).1 :=
          biconvexCoreXOrd_last_coe_val hLR
        have hadj_Rb : (biconvexCoreGraph G xOrd yOrd).Adj
            (biconvexCoreXOrd hLR lastCoreIdx).1 ((biconvexCoreYOrd G xOrd yOrd) b).1 := by
          rw [biconvexCoreGraph_adj, hxR_val]; exact hyR
        have hadj_srY : (biconvexCoreGraph G xOrd yOrd).Adj ((biconvexCoreXOrd hLR) s).1
            ((biconvexCoreYOrd G xOrd yOrd) (d.rYIdx d.lastIdx)).1 := by
          rw [← d.rY_def]; exact d.adj_rY_of_mem_J_inter_X hS hconn_p d.lastIdx
            ⟨hzJ, ((biconvexCoreXOrd hLR) s).2⟩
        exact Or.inl (hS.cross hs_le hb_le hadj_srY hadj_Rb).1
      · exact Or.inr (d.adj_rX_of_mem_J_inter_Y hS hconn_p d.lastIdx ⟨hzJ, hzY⟩).symm
    dsimp only [Q]
    by_cases hJ : ∃ u ∈ d.J d.lastIdx, G.Adj (xOrd lastX).1 u.1
    · let u := hJ.choose
      have huJ : u ∈ d.J d.lastIdx := hJ.choose_spec.1
      have huY : u ∈ biconvexCorePartY G xOrd yOrd :=
        hbic.isBipartiteWith.mem_of_mem_adj (xOrd lastX).2 hJ.choose_spec.2
      have hadj_u := d.adj_rX_of_mem_J_inter_Y hS hconn_p d.lastIdx ⟨huJ, huY⟩
      have hFW : fullCoreWalk hconn hbic hLR d =
          ⟨(baseCoreWalk hconn hbic hLR d).1, u, W.append (Walk.cons hadj_u Walk.nil)⟩ := by
        unfold fullCoreWalk; exact dite_eq_left hJ
      rw [hFW]; dsimp only
      have hu_notW : u ∉ W.support := fun huW ↦ by
        obtain ⟨t, hut⟩ := hWsuppK u huW
        exact if ht : t = d.lastIdx then
          Set.disjoint_left.mp (d.disjoint_K_J hS d.lastIdx) (ht ▸ hut) huJ
        else Set.disjoint_left.mp (d.pairwise_disjoint_block hS ht) (Or.inl hut) (Or.inr huJ)
      have hQpath : (W.append (Walk.cons hadj_u Walk.nil)).IsPath :=
        isPath_append_of_inter_end hWpath
          (Walk.IsPath.cons Walk.IsPath.nil (fun h ↦ hadj_u.ne (List.mem_singleton.mp h)))
          fun z hzW hzE ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hzE
          exact hzE.elim id fun hzu ↦ absurd (hzu ▸ hzW) hu_notW
      have hJY : d.J d.lastIdx ⊆ biconvexCorePartY G xOrd yOrd :=
        (d.prop_b_J_subset hS hconn_p d.lastIdx).resolve_left fun hJX ↦
          Set.disjoint_left.mp hS.bipartite.disjoint (hJX huJ) huY
      refine ⟨hQpath, fun z hz ↦ (mem_support_append_iff' W _ z).mpr (Or.inl hz),
        ⟨u, (mem_support_append_iff' W _ u).mpr (Or.inr (by simp)), hJ.choose_spec.2⟩,
        fun z hzJ ↦ ⟨d.rX d.lastIdx, (mem_support_append_iff' W _ _).mpr (Or.inl W.end_mem_support),
          (d.adj_rX_of_mem_J_inter_Y hS hconn_p d.lastIdx ⟨hzJ, hJY hzJ⟩).symm⟩⟩
    · by_cases hHit : ∃ q ∈ W.support, G.Adj (xOrd lastX).1 q.1
      · have hFW : fullCoreWalk hconn hbic hLR d =
            ⟨(baseCoreWalk hconn hbic hLR d).1, d.rX d.lastIdx, W⟩ := by
          unfold fullCoreWalk; exact (dite_eq_right hJ).trans (dite_eq_left hHit)
        rw [hFW]; dsimp only
        obtain ⟨q, hqW, hadj_xq⟩ := hHit; obtain ⟨t, hqKt⟩ := hWsuppK q hqW
        exact ⟨hWpath, fun _ hz ↦ hz, ⟨q, hqW, hadj_xq⟩, fun z hzJ ↦
          (hdom_JX_of_mem_K hqKt hadj_xq z hzJ).elim
            (fun h ↦ ⟨q, hqW, h⟩) (fun h ↦ ⟨d.rX d.lastIdx, W.end_mem_support, h⟩)⟩
      · let u_any := coreMinY G xOrd yOrd (xOrd lastX).1
        have hadj_last : G.Adj (xOrd lastX).1 u_any.1 :=
          adj_leftNeighbor_of_mem hconn (isBiconvexOrdering_iff.mp hbic).2 (xOrd lastX).2
        obtain ⟨_, _, hadj_rX, hloc⟩ := cor_firstlast_right_repaired hconn hbic hLR d
          (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (anchorRIdx G xOrd yOrd).isLt)) hadj_last
        have hadj_uany : (biconvexCoreGraph G xOrd yOrd).Adj (d.rX d.lastIdx) u_any := hadj_rX
        have hFW : fullCoreWalk hconn hbic hLR d =
            ⟨(baseCoreWalk hconn hbic hLR d).1, u_any,
              W.append (Walk.cons hadj_uany Walk.nil)⟩ := by
          unfold fullCoreWalk; exact (dite_eq_right hJ).trans (dite_eq_right hHit)
        rw [hFW]; dsimp only
        have hQpath : (W.append (Walk.cons hadj_uany Walk.nil)).IsPath :=
          isPath_append_of_inter_end hWpath
            (Walk.IsPath.cons Walk.IsPath.nil (fun h ↦ hadj_uany.ne (List.mem_singleton.mp h)))
            fun z hzW hzE ↦ by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hzE
            exact hzE.elim id fun hzu ↦ absurd ⟨u_any, hzu ▸ hzW, hadj_last⟩ hHit
        have hu_Kt : ∃ t : Fin d.len, u_any ∈ d.K t := by
          rcases hloc with ⟨w, hwKJ, hweq⟩ | ⟨h2, w, hwK, hweq⟩
          · rcases (Subtype.ext hweq : w = u_any) ▸ hwKJ with huK | huJ
            · exact ⟨d.lastIdx, huK⟩
            · exact absurd ⟨u_any, huJ, hadj_last⟩ hJ
          · exact ⟨⟨d.len - 2, by omega⟩, (Subtype.ext hweq) ▸ hwK⟩
        obtain ⟨t, huKt⟩ := hu_Kt
        refine ⟨hQpath, fun z hz ↦ (mem_support_append_iff' W _ z).mpr (Or.inl hz),
          ⟨u_any, (mem_support_append_iff' W _ u_any).mpr (Or.inr (by simp)), hadj_last⟩,
          fun z hzJ ↦ (hdom_JX_of_mem_K huKt hadj_last z hzJ).elim
            (fun h ↦ ⟨u_any, (mem_support_append_iff' W _ u_any).mpr (Or.inr (by simp)), h⟩)
            (fun h ↦ ⟨d.rX d.lastIdx,
              (mem_support_append_iff' W _ _).mpr (Or.inl W.end_mem_support), h⟩)⟩
  obtain ⟨hQpath, hW_sub_Q, ⟨q_last, hq_lastQ, hadj_last⟩, hdom_Jlast⟩ := hQ_bundle
  have hmem_map : ∀ q ∈ Q.support,
      q.1 ∈ walkVertSet (Q.map (biconvexCoreHom G xOrd yOrd)) :=
    fun q hq ↦ by rw [walkVertSet_map]; exact ⟨q, hq, rfl⟩
  refine ⟨by rw [Walk.isPath_def, Walk.support_map]
             exact hQpath.support_nodup.map Subtype.val_injective, ?_⟩
  rw [walkEccent_le_one_iff_isDominatingSet hconn, isDominatingSet_iff]
  intro w hw_notP
  by_cases hwS : w ∈ biconvexCoreVerts G xOrd yOrd
  · let w_p : ↑(biconvexCoreVerts G xOrd yOrd) := ⟨w, hwS⟩
    obtain ⟨t, hwt⟩ := Set.mem_iUnion.mp (d.iUnion_K_union_J hS ▸ Set.mem_univ w_p)
    rcases hwt with hwKt | hwJt
    · rcases hdomK t w_p hwKt with hwW | ⟨q, hqW, hadj_wq⟩
      · exact absurd (hmem_map w_p (hW_sub_Q w_p hwW)) hw_notP
      · exact ⟨q.1, hmem_map q (hW_sub_Q q hqW), hadj_wq⟩
    · by_cases ht_last : t = d.lastIdx
      · obtain ⟨q, hqQ, hadj_wq⟩ := hdom_Jlast w_p (ht_last ▸ hwJt)
        exact ⟨q.1, hmem_map q hqQ, hadj_wq⟩
      · have ht1 : t.1 + 1 < d.len := by
          have hne : t.1 ≠ d.len - 1 := fun h ↦ ht_last (Fin.ext (by simp [d.lastIdx_def, h]))
          have := t.2; omega
        obtain ⟨q, hqW, hadj_wq⟩ := hdomJ t.1 ht1 w_p hwJt
        exact ⟨q.1, hmem_map q (hW_sub_Q q hqW), hadj_wq⟩
  · obtain ⟨i, rfl⟩ := mem_xOrd_of_mem xOrd
      ((hbic.union_eq_univ ▸ Set.mem_univ w).resolve_right (hwS ∘ Or.inr))
    have hnot_range : ¬ (anchorLIdx G xOrd yOrd ≤ i ∧ i ≤ anchorRIdx G xOrd yOrd) :=
      fun ⟨h1, h2⟩ ↦ hwS (Or.inl ⟨i, h1, h2, rfl⟩)
    by_cases hiL : i < anchorLIdx G xOrd yOrd
    · exact ⟨y_first.1, hmem_map y_first (hW_sub_Q _ hy_firstW),
        biconvexCore_neighborSet_subset_left hconn hbic hLR (Fin.zero_le i) hiL.le hadj_first⟩
    · have hRi : anchorRIdx G xOrd yOrd ≤ i :=
        le_of_lt (lt_of_not_ge fun hiR ↦ hnot_range ⟨le_of_not_gt hiL, hiR⟩)
      exact ⟨q_last.1, hmem_map q_last hq_lastQ, biconvexCore_neighborSet_subset_right hconn hbic
        hLR hRi (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt)) hadj_last⟩

/-- Initial vertex of the repaired `Dom-Path-Biconvex` path (`algDomPathBiconvex`). -/
noncomputable def algDomPathBiconvexStart {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd) : V :=
  (fullCoreWalk hconn hbic hLR
    (completeBipartiteDecomp (biconvexCore_isStrongBipartiteOrdering hconn hbic hLR)
      (biconvexCoreGraph_connected hconn hbic hLR) (Nat.succ_pos _) (NeZero.pos m))).1.1

/-- Terminal vertex of the repaired `Dom-Path-Biconvex` path (`algDomPathBiconvex`). -/
noncomputable def algDomPathBiconvexEnd {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd) : V :=
  (fullCoreWalk hconn hbic hLR
    (completeBipartiteDecomp (biconvexCore_isStrongBipartiteOrdering hconn hbic hLR)
      (biconvexCoreGraph_connected hconn hbic hLR) (Nat.succ_pos _) (NeZero.pos m))).2.1.1

/-- **Repaired `Dom-Path-Biconvex` construction**: explicit `1`-dominating path in a finite
connected biconvex graph equipped with a biconvex ordering satisfying `anchorLIdx ≤ anchorRIdx`. -/
noncomputable def algDomPathBiconvex {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd) :
    G.Walk (algDomPathBiconvexStart hconn hbic hLR) (algDomPathBiconvexEnd hconn hbic hLR) :=
  (fullCoreWalk hconn hbic hLR
    (completeBipartiteDecomp (biconvexCore_isStrongBipartiteOrdering hconn hbic hLR)
      (biconvexCoreGraph_connected hconn hbic hLR) (Nat.succ_pos _) (NeZero.pos m))).2.2.map
    (biconvexCoreHom G xOrd yOrd)

/-- **Main correctness theorem for biconvex graphs**: `algDomPathBiconvex` is a `1`-dominating
simple path of `G`. -/
theorem thm_dompath_biconvex [Finite V] {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd) :
    IsDominatingPath G 1 (algDomPathBiconvex hconn hbic hLR) :=
  isDominatingPath_fullCoreWalk hconn hbic hLR _

/-- Every finite connected biconvex bipartite graph admits a `1`-dominating path. -/
theorem exists_isDominatingPath_one_of_isBiconvexBipartite [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbic : IsBiconvexBipartite G) :
    ∃ u v : V, ∃ P : G.Walk u v, IsDominatingPath G 1 P := by
  obtain ⟨X, Y, hpX, hpY⟩ := isBiconvexBipartite_iff.mp hbic
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨v₀, v₀, Walk.nil, Walk.IsPath.nil, ?_⟩
    rw [walkEccent_le_iff]; intro w
    have hwv₀ : w = v₀ := by
      by_contra hne; obtain ⟨z, hadj⟩ := exists_adj_of_ne hconn hne
      rcases hpX.isBipartiteWith.mem_of_adj hadj with ⟨h, _⟩ | ⟨_, h⟩ <;> exact h
    subst hwv₀; simp
  · rcases Y.eq_empty_or_nonempty with rfl | hYne
    · obtain ⟨v₀⟩ := hconn.nonempty
      refine ⟨v₀, v₀, Walk.nil, Walk.IsPath.nil, ?_⟩
      rw [walkEccent_le_iff]; intro w
      have hwv₀ : w = v₀ := by
        by_contra hne; obtain ⟨z, hadj⟩ := exists_adj_of_ne hconn hne
        rcases hpX.isBipartiteWith.mem_of_adj hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> exact h
      subst hwv₀; simp
    · obtain ⟨n, m, _, _, xOrd, yOrd, hLR, hbicOrd, _⟩ := lem_lorna hconn hXne hYne hpX hpY
      exact ⟨_, _, algDomPathBiconvex hconn hbicOrd hLR, thm_dompath_biconvex hconn hbicOrd hLR⟩

/-- **Path eccentricity bound for biconvex bipartite graphs**: every finite connected biconvex
bipartite graph `G` satisfies `pathEccent G ≤ 1`. -/
theorem cor_biconvexbound [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hbic : IsBiconvexBipartite G) : pathEccent G ≤ 1 := by
  have := hconn.nonempty
  exact (exists_isDominatingPath_iff_pathEccent_le (G := G) (ℓ := 1)).mp
    (exists_isDominatingPath_one_of_isBiconvexBipartite hconn hbic)

private lemma countRight_le_countLeft_walk {α β : Type*} {u v : α ⊕ β}
    (P : (completeBipartiteGraph α β).Walk u v) :
    (Sum.isLeft u → (P.support.filter Sum.isRight).length ≤ (P.support.filter Sum.isLeft).length) ∧
      (Sum.isRight u →
        (P.support.filter Sum.isRight).length ≤ (P.support.filter Sum.isLeft).length + 1) := by
  induction P with
  | @nil w => rcases w with a | b <;> simp [List.filter_cons]
  | @cons a b _ hadj _ ih =>
    rcases a with aL | aR <;> rcases b with bL | bR
    · simp at hadj
    · simp [List.filter_cons]; have := ih.2 rfl; omega
    · simp [List.filter_cons]; have := ih.1 rfl; omega
    · simp at hadj

/-- Every complete bipartite graph $K_{k, k+2}$ with $k \ge 1$ has path eccentricity `1`
(attaining the upper bound of `cor_biconvexbound`, since $K_{k, k+2}$ has no Hamiltonian path). -/
theorem pathEccent_completeBipartiteGraph_add_two (k : ℕ) [NeZero k] :
    pathEccent (completeBipartiteGraph (Fin k) (Fin (k + 2))) = 1 := by
  have hconn : (completeBipartiteGraph (Fin k) (Fin (k + 2))).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach : ∀ w : Fin k ⊕ Fin (k + 2),
        (completeBipartiteGraph (Fin k) (Fin (k + 2))).Reachable (Sum.inl 0) w := by
      rintro (i | b)
      · exact (Adj.reachable (v := Sum.inr 0) (by simp)).trans (Adj.reachable (by simp))
      · exact Adj.reachable (by simp)
    exact (hreach u).symm.trans (hreach v)
  have hle1 : pathEccent (completeBipartiteGraph (Fin k) (Fin (k + 2))) ≤ 1 :=
    cor_biconvexbound hconn (isBiconvexBipartite_completeBipartiteGraph (Fin k) (Fin (k + 2)))
  suffices hne0 : pathEccent (completeBipartiteGraph (Fin k) (Fin (k + 2))) ≠ 0 by omega
  intro h0
  obtain ⟨u, v, P, hPpath, hPecc⟩ :=
    (exists_isDominatingPath_iff_pathEccent_le
      (G := completeBipartiteGraph (Fin k) (Fin (k + 2))) (ℓ := 0)).mpr (Nat.le_zero.mpr h0)
  have hall := (walkEccent_eq_zero_iff_forall_mem_support hconn P).mp (Nat.le_zero.mp hPecc)
  have hcount : (P.support.filter Sum.isRight).length ≤
      (P.support.filter Sum.isLeft).length + 1 := by
    rcases u with a | b
    · exact ((countRight_le_countLeft_walk P).1 rfl).trans (Nat.le_succ _)
    · exact (countRight_le_countLeft_walk P).2 rfl
  have hL_le : (P.support.filter Sum.isLeft).length ≤ k := by
    rw [← List.toFinset_card_of_nodup (hPpath.support_nodup.filter _)]
    calc (P.support.filter Sum.isLeft).toFinset.card
      _ ≤ ((Finset.univ : Finset (Fin k)).image
          (Sum.inl : Fin k → Fin k ⊕ Fin (k + 2))).card := by
          apply Finset.card_le_card; intro w hw
          rcases w with i | b
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
          · simp at hw
      _ = k := by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  have hR_ge : k + 2 ≤ (P.support.filter Sum.isRight).length := by
    rw [← List.toFinset_card_of_nodup (hPpath.support_nodup.filter _)]
    calc k + 2 = ((Finset.univ : Finset (Fin (k + 2))).image
          (Sum.inr : Fin (k + 2) → Fin k ⊕ Fin (k + 2))).card := by
          rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
      _ ≤ (P.support.filter Sum.isRight).toFinset.card := by
          apply Finset.card_le_card; intro w hw
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hw; simp [hall (Sum.inr b)]
  omega

/-- Packaged tightness witness for `cor_biconvexbound`: for every $k \ge 1$, $K_{k, k+2}$ is a
connected biconvex bipartite graph with `pathEccent = 1`. -/
theorem biconvexbound_tight (k : ℕ) [NeZero k] :
    (completeBipartiteGraph (Fin k) (Fin (k + 2))).Connected ∧
      IsBiconvexBipartite (completeBipartiteGraph (Fin k) (Fin (k + 2))) ∧
      pathEccent (completeBipartiteGraph (Fin k) (Fin (k + 2))) = 1 := by
  refine ⟨⟨fun u v ↦ ?_⟩, isBiconvexBipartite_completeBipartiteGraph (Fin k) (Fin (k + 2)),
    pathEccent_completeBipartiteGraph_add_two k⟩
  have hreach : ∀ w : Fin k ⊕ Fin (k + 2),
      (completeBipartiteGraph (Fin k) (Fin (k + 2))).Reachable (Sum.inl 0) w := by
    rintro (i | b)
    · exact (Adj.reachable (v := Sum.inr 0) (by simp)).trans (Adj.reachable (by simp))
    · exact Adj.reachable (by simp)
  exact (hreach u).symm.trans (hreach v)

end BiconvexDomPath

end Papers.arxiv_2202_02599
