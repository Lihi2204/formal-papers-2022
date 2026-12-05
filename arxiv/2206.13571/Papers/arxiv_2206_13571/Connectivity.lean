module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald G. Ferschweiler, Ryan Blair,
   Alexander R. Klotz, "Percolation and Dissolution of Borromean Networks", arXiv:2206.13571
   (v1), https://arxiv.org/abs/2206.13571, DOI: https://doi.org/10.1103/PhysRevE.107.024304.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13571.Defs
public import Papers.arxiv_2206_13571.ChainmailSymmetry

/-!
# Connectivity, Cluster Decomposition, and Bridge Disconnection of Borromean Networks

Proves structural connectivity, cluster-size, two-stage Hopf decomposition, single-site deletion
persistence, and bridge-disconnection results for Hopf-linked and symmetric Borromean square-lattice
networks under standard Lean axioms (re-exporting lattice symmetry and chainmail sublattice results
from `Papers.«arxiv-2206.13571».ChainmailSymmetry`).

## Main declarations

- `Papers.«arxiv-2206.13571».borromeanGraphZ2_triangle_clique`,
  `Papers.«arxiv-2206.13571».borromeanRectGraph_triangle_clique`,
  `Papers.«arxiv-2206.13571».borromeanGraphZ2_isolated_iff`,
  `Papers.«arxiv-2206.13571».borromeanRectGraph_isolated_iff`: triangle $3$-cliques and
  degree-$0$ isolated site characterizations.
- `Papers.«arxiv-2206.13571».borromeanGraphZ2_exists_third_of_adj`,
  `Papers.«arxiv-2206.13571».borromeanGraphZ2_no_dimer_component`,
  `Papers.«arxiv-2206.13571».borromeanRectGraph_card_component_ne_two`,
  `Papers.«arxiv-2206.13571».chainmailGraphZ2_exists_third_of_adj`,
  `Papers.«arxiv-2206.13571».chainmailGraphZ2_no_dimer_component`,
  `Papers.«arxiv-2206.13571».chainmailRectGraph_exists_third_of_adj`,
  `Papers.«arxiv-2206.13571».chainmailRectGraph_no_dimer_component`,
  `Papers.«arxiv-2206.13571».chainmailRectGraph_card_component_ne_two`,
  `Papers.«arxiv-2206.13571».chainmailRectGraph_card_component_one_or_ge_three`: absence of
  $2$-site (dimer) connected components in symmetric and chainmail Borromean networks.
- `Papers.«arxiv-2206.13571».borromeanGraphZ2_card_three_component_is_triangle`,
  `Papers.«arxiv-2206.13571».borromeanRectGraph_card_three_component_is_triangle`: every
  $3$-site Borromean connected component is an L-shaped unit right triangle.
- `Papers.«arxiv-2206.13571».borromeanGraphZ2_reachable_imp_hopf`,
  `Papers.«arxiv-2206.13571».borromeanGraphZ2_reachable_iff_induce_hopf`,
  `Papers.«arxiv-2206.13571».borromeanRectGraph_reachable_imp_hopf`,
  `Papers.«arxiv-2206.13571».borromeanRectGraph_reachable_iff_induce_hopf`,
  `Papers.«arxiv-2206.13571».borromeanRectGraph_connectedComponent_subset_hopf`: exactness of
  two-stage Hopf-component decomposition and component embedding for Borromean clustering on
  $\mathbb{Z}^2$ and $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$.
- `Papers.«arxiv-2206.13571».borromeanGraphZ2_full_not_brunnian`: global connectivity of the
  infinite square-lattice Borromean network after removing any single site.
- `Papers.«arxiv-2206.13571».hopf_bridge_disconnects_borromean`,
  `Papers.«arxiv-2206.13571».hopf_two_column_bridge_disconnects_borromean`: disconnection of
  one-site-wide Hopf bridges under Borromean connectivity.

## Source correspondence

- `main.tex` (`arXiv:2206.13571v1`), Section I (line 28),
  Section II (`Mapping and Computation`, lines 50–70 and 158), Figure 2 (`\label{fig:mapping}`),
  Section III.A (line 183), Figure 4 (`\label{fig:perczample}`), Section III.B (line 196),
  Section III.C (line 219), Section IV (line 230), and Appendix (line 241).
-/

public section

namespace Papers.arxiv_2206_13571

open Combinatorics.Grid SimpleGraph

section CliquesAndIsolated

/-- Any three occupied sites on $\mathbb{Z} \times \mathbb{Z}$ forming a unit-leg right triangle
are pairwise adjacent in `borromeanGraphZ2`, forming a $3$-clique (Section II, lines 50–60,
Figure 2). -/
theorem borromeanGraphZ2_triangle_clique {ω : ℤ × ℤ → Bool} {a b c : ℤ × ℤ}
    (ha : ω a = true) (hb : ω b = true) (hc : ω c = true)
    (htri : IsUnitRightTriangle a b c) :
    (borromeanGraphZ2 ω).Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧
      (borromeanGraphZ2 ω).Adj ⟨b, hb⟩ ⟨c, hc⟩ ∧
      (borromeanGraphZ2 ω).Adj ⟨a, ha⟩ ⟨c, hc⟩ := by
  simp only [borromeanGraphZ2_adj]
  exact ⟨⟨c, hc, htri⟩, ⟨a, ha, htri.symm₁₂.symm₂₃⟩, ⟨b, hb, htri.symm₂₃⟩⟩

/-- Any three occupied sites on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$ forming a unit-leg right
triangle are pairwise adjacent in `borromeanRectGraph`, forming a $3$-clique (Section II,
lines 50–60, Figure 2). -/
theorem borromeanRectGraph_triangle_clique {m n : ℕ} {ω : Fin m × Fin n → Bool}
    {a b c : Fin m × Fin n}
    (ha : ω a = true) (hb : ω b = true) (hc : ω c = true)
    (htri : IsUnitRightTriangle (rectSiteToZ2 a) (rectSiteToZ2 b) (rectSiteToZ2 c)) :
    (borromeanRectGraph ω).Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧
      (borromeanRectGraph ω).Adj ⟨b, hb⟩ ⟨c, hc⟩ ∧
      (borromeanRectGraph ω).Adj ⟨a, ha⟩ ⟨c, hc⟩ := by
  simp only [borromeanRectGraph_adj]
  exact ⟨⟨c, hc, htri⟩, ⟨a, ha, htri.symm₁₂.symm₂₃⟩, ⟨b, hb, htri.symm₂₃⟩⟩

/-- An occupied site $u$ in `borromeanGraphZ2 ω` is isolated (adjacent to no occupied site) if
and only if no pair of occupied sites completes a unit-leg right triangle with $u$ (Section II,
lines 50–68, Figure 2). -/
theorem borromeanGraphZ2_isolated_iff {ω : ℤ × ℤ → Bool} (u : OccupiedSite ω) :
    (∀ v : OccupiedSite ω, ¬(borromeanGraphZ2 ω).Adj u v) ↔
      ¬∃ a b : ℤ × ℤ, ω a = true ∧ ω b = true ∧ IsUnitRightTriangle u.1 a b := by
  simp only [borromeanGraphZ2_adj]
  constructor
  · rintro hiso ⟨a, b, ha, hb, htri⟩
    exact hiso ⟨a, ha⟩ ⟨b, hb, htri⟩
  · rintro hno v ⟨w, hw, htri⟩
    exact hno ⟨v.1, w, v.2, hw, htri⟩

/-- An occupied site $u$ in `borromeanRectGraph ω` is isolated (adjacent to no occupied site) if
and only if no pair of occupied sites completes a unit-leg right triangle with $u$ (Section II,
lines 50–68, Figure 2). -/
theorem borromeanRectGraph_isolated_iff {m n : ℕ} {ω : Fin m × Fin n → Bool}
    (u : RectOccupiedSite ω) :
    (∀ v : RectOccupiedSite ω, ¬(borromeanRectGraph ω).Adj u v) ↔
      ¬∃ a b : Fin m × Fin n, ω a = true ∧ ω b = true ∧
        IsUnitRightTriangle (rectSiteToZ2 u.1) (rectSiteToZ2 a) (rectSiteToZ2 b) := by
  simp only [borromeanRectGraph_adj]
  constructor
  · rintro hiso ⟨a, b, ha, hb, htri⟩
    exact hiso ⟨a, ha⟩ ⟨b, hb, htri⟩
  · rintro hno v ⟨w, hw, htri⟩
    exact hno ⟨v.1, w, v.2, hw, htri⟩

/-- On a finite rectangular lattice, an occupied site has Borromean degree $0$ if and only if no
two occupied sites complete a unit-leg right triangle with it (Section II, lines 50–68). -/
theorem borromeanRectGraph_degree_eq_zero_iff {m n : ℕ} {ω : Fin m × Fin n → Bool}
    (u : RectOccupiedSite ω) :
    (borromeanRectGraph ω).degree u = 0 ↔
      ¬∃ a b : Fin m × Fin n, ω a = true ∧ ω b = true ∧
        IsUnitRightTriangle (rectSiteToZ2 u.1) (rectSiteToZ2 a) (rectSiteToZ2 b) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  simp only [SimpleGraph.mem_neighborFinset]
  exact borromeanRectGraph_isolated_iff u

end CliquesAndIsolated

section NoDimers

/-- Every edge $\{u, v\}$ in `borromeanGraphZ2 ω` extends to a triangle $\{u, v, w\}$ with a
third occupied site $w$ distinct from $u$ and $v$ (Section II, line 50). -/
theorem borromeanGraphZ2_exists_third_of_adj {ω : ℤ × ℤ → Bool} {u v : OccupiedSite ω}
    (hadj : (borromeanGraphZ2 ω).Adj u v) :
    ∃ w : OccupiedSite ω, w ≠ u ∧ w ≠ v ∧
      (borromeanGraphZ2 ω).Adj u w ∧ (borromeanGraphZ2 ω).Adj v w := by
  rw [borromeanGraphZ2_adj] at hadj
  rcases hadj with ⟨w₀, hw₀, htri⟩
  rcases htri.pairwise_ne with ⟨_, huw, hvw⟩
  simp only [borromeanGraphZ2_adj]
  refine ⟨⟨w₀, hw₀⟩, ?_, ?_, ⟨v.1, v.2, htri.symm₂₃⟩, ⟨u.1, u.2, htri.symm₁₂.symm₂₃⟩⟩
  · intro h
    exact huw (congrArg Subtype.val h).symm
  · intro h
    exact hvw (congrArg Subtype.val h).symm

/-- Every edge $\{u, v\}$ in `borromeanRectGraph ω` extends to a triangle $\{u, v, w\}$ with a
third occupied site $w$ distinct from $u$ and $v$ (Section II, line 50). -/
theorem borromeanRectGraph_exists_third_of_adj {m n : ℕ} {ω : Fin m × Fin n → Bool}
    {u v : RectOccupiedSite ω} (hadj : (borromeanRectGraph ω).Adj u v) :
    ∃ w : RectOccupiedSite ω, w ≠ u ∧ w ≠ v ∧
      (borromeanRectGraph ω).Adj u w ∧ (borromeanRectGraph ω).Adj v w := by
  rw [borromeanRectGraph_adj] at hadj
  rcases hadj with ⟨w₀, hw₀, htri⟩
  rcases htri.pairwise_ne with ⟨_, huw, hvw⟩
  simp only [borromeanRectGraph_adj]
  refine ⟨⟨w₀, hw₀⟩, ?_, ?_, ⟨v.1, v.2, htri.symm₂₃⟩, ⟨u.1, u.2, htri.symm₁₂.symm₂₃⟩⟩
  · intro h
    exact huw (congrArg (fun z : RectOccupiedSite ω ↦ rectSiteToZ2 z.1) h).symm
  · intro h
    exact hvw (congrArg (fun z : RectOccupiedSite ω ↦ rectSiteToZ2 z.1) h).symm

private theorem no_two_element_component_of_triangle_property {V : Type*} (G : SimpleGraph V)
    (htri : ∀ {u v : V}, G.Adj u v → ∃ w : V, w ≠ u ∧ w ≠ v ∧ G.Adj u w ∧ G.Adj v w)
    (C : G.ConnectedComponent) :
    ¬∃ u v : V, u ≠ v ∧ C.supp = {u, v} := by
  rintro ⟨u, v, huv, hsupp⟩
  have hu : u ∈ C.supp := by rw [hsupp]; simp
  have hv : v ∈ C.supp := by rw [hsupp]; simp
  have hreach : G.Reachable u v := by
    rw [ConnectedComponent.mem_supp_iff] at hu hv
    exact ConnectedComponent.exact (hu.trans hv.symm)
  rcases hreach with ⟨p⟩
  cases p with
  | nil => exact huv rfl
  | @cons _ y _ hadj _ =>
    rcases htri hadj with ⟨w, hwu, hwy, huw, _⟩
    have hyC : y ∈ C.supp := C.mem_supp_of_adj_mem_supp hu hadj
    have hwC : w ∈ C.supp := C.mem_supp_of_adj_mem_supp hu huw
    rw [hsupp, Set.mem_insert_iff, Set.mem_singleton_iff] at hyC hwC
    rcases hyC with rfl | rfl
    · exact G.loopless.irrefl _ hadj
    · rcases hwC with rfl | rfl
      · exact hwu rfl
      · exact hwy rfl

/-- No connected component of `borromeanGraphZ2 ω` has support $\{u, v\}$ with $u \neq v$:
Borromean networks contain no $2$-component dimers (Section III.B, line 196; Section IV,
line 230). -/
theorem borromeanGraphZ2_no_dimer_component {ω : ℤ × ℤ → Bool}
    (C : (borromeanGraphZ2 ω).ConnectedComponent) :
    ¬∃ u v : OccupiedSite ω, u ≠ v ∧ C.supp = {u, v} :=
  no_two_element_component_of_triangle_property (borromeanGraphZ2 ω)
    borromeanGraphZ2_exists_third_of_adj C

/-- No connected component of `borromeanRectGraph ω` has support $\{u, v\}$ with $u \neq v$
(Section III.B, line 196; Section IV, line 230). -/
theorem borromeanRectGraph_no_dimer_component {m n : ℕ} {ω : Fin m × Fin n → Bool}
    (C : (borromeanRectGraph ω).ConnectedComponent) :
    ¬∃ u v : RectOccupiedSite ω, u ≠ v ∧ C.supp = {u, v} :=
  no_two_element_component_of_triangle_property (borromeanRectGraph ω)
    borromeanRectGraph_exists_third_of_adj C

/-- Every connected component of `borromeanRectGraph ω` has cardinality unequal to $2$
(Section III.B, line 196; Section IV, line 230). -/
theorem borromeanRectGraph_card_component_ne_two {m n : ℕ} {ω : Fin m × Fin n → Bool}
    (C : (borromeanRectGraph ω).ConnectedComponent) [Fintype C.supp] :
    Fintype.card C.supp ≠ 2 := by
  classical
  intro hcard
  have hfin : (Finset.univ.filter (· ∈ C.supp)).card = 2 := by
    simpa [Fintype.card_subtype] using hcard
  rcases Finset.card_eq_two.mp hfin with ⟨u, v, huv, heq⟩
  apply borromeanRectGraph_no_dimer_component C
  refine ⟨u, v, huv, ?_⟩
  ext z
  have hz : z ∈ Finset.univ.filter (· ∈ C.supp) ↔ z ∈ ({u, v} : Finset _) := by rw [heq]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] using hz

/-- Every connected component of `borromeanRectGraph ω` has size $1$ (an isolated loop) or at
least $3$ (Section III.B, line 196; Section IV, line 230). -/
theorem borromeanRectGraph_card_component_one_or_ge_three {m n : ℕ} {ω : Fin m × Fin n → Bool}
    (C : (borromeanRectGraph ω).ConnectedComponent) [Fintype C.supp] :
    Fintype.card C.supp = 1 ∨ 3 ≤ Fintype.card C.supp := by
  have hpos : 0 < Fintype.card C.supp := by
    have : Nonempty C.supp := C.nonempty_supp.to_subtype
    exact Fintype.card_pos
  have hne2 : Fintype.card C.supp ≠ 2 := borromeanRectGraph_card_component_ne_two C
  omega

/-- Every edge $\{u, v\}$ in `chainmailGraphZ2 ω` extends to a chainmail $3$-clique
$\{u, v, w\}$ with a third occupied site $w$ distinct from $u$ and $v$. -/
theorem chainmailGraphZ2_exists_third_of_adj {ω : ℤ × ℤ → Bool} {u v : OccupiedSite ω}
    (hadj : (chainmailGraphZ2 ω).Adj u v) :
    ∃ w : OccupiedSite ω, w ≠ u ∧ w ≠ v ∧
      (chainmailGraphZ2 ω).Adj u w ∧ (chainmailGraphZ2 ω).Adj v w := by
  rw [chainmailGraphZ2_adj] at hadj
  rcases hadj with ⟨w₀, hw₀, htri⟩
  rcases htri.isUnitRightTriangle.pairwise_ne with ⟨_, huw, hvw⟩
  simp only [chainmailGraphZ2_adj]
  refine ⟨⟨w₀, hw₀⟩, ?_, ?_, ⟨v.1, v.2, htri.symm₂₃⟩, ⟨u.1, u.2, htri.symm₁₂.symm₂₃⟩⟩
  · intro h
    exact huw (congrArg Subtype.val h).symm
  · intro h
    exact hvw (congrArg Subtype.val h).symm

/-- No connected component of `chainmailGraphZ2 ω` has support $\{u, v\}$ with $u \neq v$:
asymmetric $2 \times 2$ chainmail Borromean networks contain no $2$-site dimer components. -/
theorem chainmailGraphZ2_no_dimer_component {ω : ℤ × ℤ → Bool}
    (C : (chainmailGraphZ2 ω).ConnectedComponent) :
    ¬∃ u v : OccupiedSite ω, u ≠ v ∧ C.supp = {u, v} :=
  no_two_element_component_of_triangle_property (chainmailGraphZ2 ω)
    chainmailGraphZ2_exists_third_of_adj C

/-- Every edge $\{u, v\}$ in `chainmailRectGraph ω` extends to a chainmail $3$-clique
$\{u, v, w\}$ with a third occupied site $w$ distinct from $u$ and $v$ (Section II, line 158;
Appendix, line 241). -/
theorem chainmailRectGraph_exists_third_of_adj {m n : ℕ} {ω : Fin m × Fin n → Bool}
    {u v : RectOccupiedSite ω} (hadj : (chainmailRectGraph ω).Adj u v) :
    ∃ w : RectOccupiedSite ω, w ≠ u ∧ w ≠ v ∧
      (chainmailRectGraph ω).Adj u w ∧ (chainmailRectGraph ω).Adj v w := by
  rw [chainmailRectGraph_adj] at hadj
  rcases hadj with ⟨w₀, hw₀, htri⟩
  rcases htri.isUnitRightTriangle.pairwise_ne with ⟨_, huw, hvw⟩
  simp only [chainmailRectGraph_adj]
  refine ⟨⟨w₀, hw₀⟩, ?_, ?_, ⟨v.1, v.2, htri.symm₂₃⟩, ⟨u.1, u.2, htri.symm₁₂.symm₂₃⟩⟩
  · intro h
    exact huw (congrArg (fun z : RectOccupiedSite ω ↦ rectSiteToZ2 z.1) h).symm
  · intro h
    exact hvw (congrArg (fun z : RectOccupiedSite ω ↦ rectSiteToZ2 z.1) h).symm

/-- No connected component of `chainmailRectGraph ω` has support $\{u, v\}$ with $u \neq v$:
finite rectangular asymmetric $2 \times 2$ chainmail networks contain no $2$-site dimer components
(Section III.B, line 196; Section III.C, line 219; Appendix, line 241). -/
theorem chainmailRectGraph_no_dimer_component {m n : ℕ} {ω : Fin m × Fin n → Bool}
    (C : (chainmailRectGraph ω).ConnectedComponent) :
    ¬∃ u v : RectOccupiedSite ω, u ≠ v ∧ C.supp = {u, v} :=
  no_two_element_component_of_triangle_property (chainmailRectGraph ω)
    chainmailRectGraph_exists_third_of_adj C

/-- Every connected component of `chainmailRectGraph ω` has cardinality unequal to $2$
(Section III.B, line 196; Section III.C, line 219; Appendix, line 241). -/
theorem chainmailRectGraph_card_component_ne_two {m n : ℕ} {ω : Fin m × Fin n → Bool}
    (C : (chainmailRectGraph ω).ConnectedComponent) [Fintype C.supp] :
    Fintype.card C.supp ≠ 2 := by
  classical
  intro hcard
  have hfin : (Finset.univ.filter (· ∈ C.supp)).card = 2 := by
    simpa [Fintype.card_subtype] using hcard
  rcases Finset.card_eq_two.mp hfin with ⟨u, v, huv, heq⟩
  apply chainmailRectGraph_no_dimer_component C
  refine ⟨u, v, huv, ?_⟩
  ext z
  have hz : z ∈ Finset.univ.filter (· ∈ C.supp) ↔ z ∈ ({u, v} : Finset _) := by rw [heq]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] using hz

/-- Every connected component of `chainmailRectGraph ω` has size $1$ (an isolated loop) or at
least $3$ (Section III.B, line 196; Section III.C, line 219; Appendix, line 241). -/
theorem chainmailRectGraph_card_component_one_or_ge_three {m n : ℕ} {ω : Fin m × Fin n → Bool}
    (C : (chainmailRectGraph ω).ConnectedComponent) [Fintype C.supp] :
    Fintype.card C.supp = 1 ∨ 3 ≤ Fintype.card C.supp := by
  have hpos : 0 < Fintype.card C.supp := by
    have : Nonempty C.supp := C.nonempty_supp.to_subtype
    exact Fintype.card_pos
  have hne2 : Fintype.card C.supp ≠ 2 := chainmailRectGraph_card_component_ne_two C
  omega

/-- Every $3$-site connected component of `borromeanGraphZ2 ω` consists of three sites forming an
L-shaped unit-leg right triangle on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem borromeanGraphZ2_card_three_component_is_triangle {ω : ℤ × ℤ → Bool}
    (C : (borromeanGraphZ2 ω).ConnectedComponent) {u v w : OccupiedSite ω}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hsupp : C.supp = {u, v, w}) :
    IsUnitRightTriangle u.1 v.1 w.1 := by
  have hu : u ∈ C.supp := by rw [hsupp]; simp
  have hv : v ∈ C.supp := by rw [hsupp]; simp
  have hreach : (borromeanGraphZ2 ω).Reachable u v := by
    rw [ConnectedComponent.mem_supp_iff] at hu hv
    exact ConnectedComponent.exact (hu.trans hv.symm)
  rcases hreach with ⟨p⟩
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ y _ hadj _ =>
    have hyC : y ∈ C.supp := C.mem_supp_of_adj_mem_supp hu hadj
    rw [borromeanGraphZ2_adj] at hadj
    rcases hadj with ⟨z₀, hz₀, htri⟩
    let z : OccupiedSite ω := ⟨z₀, hz₀⟩
    have huz : (borromeanGraphZ2 ω).Adj u z :=
      borromeanGraphZ2_adj.mpr ⟨y.1, y.2, htri.symm₂₃⟩
    have hzC : z ∈ C.supp := C.mem_supp_of_adj_mem_supp hu huz
    rcases htri.pairwise_ne with ⟨huy, huz_ne, hyz⟩
    have hyu : y ≠ u := fun h ↦ huy (congrArg Subtype.val h).symm
    have hzu : z ≠ u := fun h ↦ huz_ne (congrArg Subtype.val h).symm
    have hzy : z ≠ y := fun h ↦ hyz (congrArg Subtype.val h).symm
    rw [hsupp, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hyC hzC
    rcases hyC with rfl | rfl | rfl
    · exact absurd rfl hyu
    · rcases hzC with rfl | rfl | rfl
      · exact absurd rfl hzu
      · exact absurd rfl hzy
      · exact htri
    · rcases hzC with rfl | rfl | rfl
      · exact absurd rfl hzu
      · exact htri.symm₂₃
      · exact absurd rfl hzy

/-- Every $3$-site connected component of `borromeanRectGraph ω` consists of three sites forming an
L-shaped unit-leg right triangle under `rectSiteToZ2`. -/
theorem borromeanRectGraph_card_three_component_is_triangle {m n : ℕ}
    {ω : Fin m × Fin n → Bool} (C : (borromeanRectGraph ω).ConnectedComponent)
    {u v w : RectOccupiedSite ω} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hsupp : C.supp = {u, v, w}) :
    IsUnitRightTriangle (rectSiteToZ2 u.1) (rectSiteToZ2 v.1) (rectSiteToZ2 w.1) := by
  have hu : u ∈ C.supp := by rw [hsupp]; simp
  have hv : v ∈ C.supp := by rw [hsupp]; simp
  have hreach : (borromeanRectGraph ω).Reachable u v := by
    rw [ConnectedComponent.mem_supp_iff] at hu hv
    exact ConnectedComponent.exact (hu.trans hv.symm)
  rcases hreach with ⟨p⟩
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ y _ hadj _ =>
    have hyC : y ∈ C.supp := C.mem_supp_of_adj_mem_supp hu hadj
    rw [borromeanRectGraph_adj] at hadj
    rcases hadj with ⟨z₀, hz₀, htri⟩
    let z : RectOccupiedSite ω := ⟨z₀, hz₀⟩
    have huz : (borromeanRectGraph ω).Adj u z :=
      borromeanRectGraph_adj.mpr ⟨y.1, y.2, htri.symm₂₃⟩
    have hzC : z ∈ C.supp := C.mem_supp_of_adj_mem_supp hu huz
    rcases htri.pairwise_ne with ⟨huy, huz_ne, hyz⟩
    have hyu : y ≠ u :=
      fun h ↦ huy (congrArg (fun a : RectOccupiedSite ω ↦ rectSiteToZ2 a.1) h).symm
    have hzu : z ≠ u :=
      fun h ↦ huz_ne (congrArg (fun a : RectOccupiedSite ω ↦ rectSiteToZ2 a.1) h).symm
    have hzy : z ≠ y :=
      fun h ↦ hyz (congrArg (fun a : RectOccupiedSite ω ↦ rectSiteToZ2 a.1) h).symm
    rw [hsupp, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hyC hzC
    rcases hyC with rfl | rfl | rfl
    · exact absurd rfl hyu
    · rcases hzC with rfl | rfl | rfl
      · exact absurd rfl hzu
      · exact absurd rfl hzy
      · exact htri
    · rcases hzC with rfl | rfl | rfl
      · exact absurd rfl hzu
      · exact htri.symm₂₃
      · exact absurd rfl hzy

end NoDimers

section HopfDecomposition

/-- Adjacent sites in `borromeanGraphZ2 ω` are reachable in `hopfGraphZ2 ω` via either a direct
orthogonal leg or the shared right-angle corner (Section II, line 70). -/
theorem borromeanGraphZ2_adj_imp_hopf_reachable {ω : ℤ × ℤ → Bool} {u v : OccupiedSite ω}
    (hadj : (borromeanGraphZ2 ω).Adj u v) :
    (hopfGraphZ2 ω).Reachable u v := by
  rw [borromeanGraphZ2_adj] at hadj
  rcases hadj with ⟨w₀, hw₀, htri⟩
  rcases htri.adj_or_common_neighbor with huv | ⟨huw, hwv⟩
  · exact Adj.reachable (hopfGraphZ2_adj.mpr huv)
  · have huw' : (hopfGraphZ2 ω).Adj u ⟨w₀, hw₀⟩ := hopfGraphZ2_adj.mpr huw
    have hwv' : (hopfGraphZ2 ω).Adj ⟨w₀, hw₀⟩ v := hopfGraphZ2_adj.mpr hwv
    exact huw'.reachable.trans hwv'.reachable

/-- Borromean reachability on $\mathbb{Z} \times \mathbb{Z}$ implies Hopf reachability
(Section II, line 70). -/
theorem borromeanGraphZ2_reachable_imp_hopf {ω : ℤ × ℤ → Bool} {u v : OccupiedSite ω}
    (hreach : (borromeanGraphZ2 ω).Reachable u v) :
    (hopfGraphZ2 ω).Reachable u v := by
  rcases hreach with ⟨p⟩
  induction p with
  | nil => exact Reachable.refl _
  | cons h _ ih => exact (borromeanGraphZ2_adj_imp_hopf_reachable h).trans ih

private theorem borromeanGraphZ2_walk_induce_hopf {ω : ℤ × ℤ → Bool}
    (C : (hopfGraphZ2 ω).ConnectedComponent) {a b : OccupiedSite ω}
    (p : (borromeanGraphZ2 ω).Walk a b) (ha : a ∈ C.supp) (hb : b ∈ C.supp) :
    ((borromeanGraphZ2 ω).induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons _ z _ hadj _ ih =>
    have hz : z ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at ha ⊢
      exact (ConnectedComponent.sound (borromeanGraphZ2_adj_imp_hopf_reachable hadj)).symm.trans
        ha
    have hadj_ind : ((borromeanGraphZ2 ω).induce C.supp).Adj ⟨_, ha⟩ ⟨z, hz⟩ := hadj
    exact hadj_ind.reachable.trans (ih hz hb)

/-- Exactness of the two-stage Hopf-component decomposition algorithm on
$\mathbb{Z} \times \mathbb{Z}$ (Section II, line 70): two occupied sites are Borromean-reachable
if and only if they lie in the same `hopfGraphZ2` connected component and are reachable in the
induced Borromean subgraph on that Hopf component. -/
theorem borromeanGraphZ2_reachable_iff_induce_hopf {ω : ℤ × ℤ → Bool} (u v : OccupiedSite ω) :
    (borromeanGraphZ2 ω).Reachable u v ↔
      ∃ h : (hopfGraphZ2 ω).Reachable u v,
        ((borromeanGraphZ2 ω).induce
          ((hopfGraphZ2 ω).connectedComponentMk u).supp).Reachable
          ⟨u, rfl⟩ ⟨v, (ConnectedComponent.sound h).symm⟩ := by
  constructor
  · intro hb
    have hh : (hopfGraphZ2 ω).Reachable u v := borromeanGraphZ2_reachable_imp_hopf hb
    rcases hb with ⟨p⟩
    exact ⟨hh, borromeanGraphZ2_walk_induce_hopf
      ((hopfGraphZ2 ω).connectedComponentMk u) p rfl (ConnectedComponent.sound hh).symm⟩
  · rintro ⟨_, hind⟩
    exact hind.map (SimpleGraph.Embedding.induce _).toHom

/-- Adjacent sites in `borromeanRectGraph ω` are reachable in `hopfRectGraph ω` (Section II,
line 70). -/
theorem borromeanRectGraph_adj_imp_hopf_reachable {m n : ℕ} {ω : Fin m × Fin n → Bool}
    {u v : RectOccupiedSite ω} (hadj : (borromeanRectGraph ω).Adj u v) :
    (hopfRectGraph ω).Reachable u v := by
  rw [borromeanRectGraph_adj] at hadj
  rcases hadj with ⟨w₀, hw₀, htri⟩
  rcases htri.adj_or_common_neighbor with huv | ⟨huw, hwv⟩
  · rw [rectSiteToZ2_def, rectSiteToZ2_def,
      ← rectGridToZ2Embedding_apply (m := m) (n := n) u.1,
      ← rectGridToZ2Embedding_apply (m := m) (n := n) v.1] at huv
    have hrect : (rectGridGraph m n).Adj u.1 v.1 :=
      (rectGridToZ2Embedding m n).map_adj_iff.mp huv
    exact Adj.reachable (hopfRectGraph_adj.mpr hrect)
  · rw [rectSiteToZ2_def, rectSiteToZ2_def,
      ← rectGridToZ2Embedding_apply (m := m) (n := n) u.1,
      ← rectGridToZ2Embedding_apply (m := m) (n := n) w₀] at huw
    rw [rectSiteToZ2_def, rectSiteToZ2_def,
      ← rectGridToZ2Embedding_apply (m := m) (n := n) w₀,
      ← rectGridToZ2Embedding_apply (m := m) (n := n) v.1] at hwv
    have huw_rect : (rectGridGraph m n).Adj u.1 w₀ :=
      (rectGridToZ2Embedding m n).map_adj_iff.mp huw
    have hwv_rect : (rectGridGraph m n).Adj w₀ v.1 :=
      (rectGridToZ2Embedding m n).map_adj_iff.mp hwv
    have huw' : (hopfRectGraph ω).Adj u ⟨w₀, hw₀⟩ := hopfRectGraph_adj.mpr huw_rect
    have hwv' : (hopfRectGraph ω).Adj ⟨w₀, hw₀⟩ v := hopfRectGraph_adj.mpr hwv_rect
    exact huw'.reachable.trans hwv'.reachable

/-- Borromean reachability on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$ implies Hopf reachability
(Section II, line 70). -/
theorem borromeanRectGraph_reachable_imp_hopf {m n : ℕ} {ω : Fin m × Fin n → Bool}
    {u v : RectOccupiedSite ω} (hreach : (borromeanRectGraph ω).Reachable u v) :
    (hopfRectGraph ω).Reachable u v := by
  rcases hreach with ⟨p⟩
  induction p with
  | nil => exact Reachable.refl _
  | cons h _ ih => exact (borromeanRectGraph_adj_imp_hopf_reachable h).trans ih

private theorem borromeanRectGraph_walk_induce_hopf {m n : ℕ} {ω : Fin m × Fin n → Bool}
    (C : (hopfRectGraph ω).ConnectedComponent) {a b : RectOccupiedSite ω}
    (p : (borromeanRectGraph ω).Walk a b) (ha : a ∈ C.supp) (hb : b ∈ C.supp) :
    ((borromeanRectGraph ω).induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons _ z _ hadj _ ih =>
    have hz : z ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at ha ⊢
      exact (ConnectedComponent.sound (borromeanRectGraph_adj_imp_hopf_reachable hadj)).symm.trans
        ha
    have hadj_ind : ((borromeanRectGraph ω).induce C.supp).Adj ⟨_, ha⟩ ⟨z, hz⟩ := hadj
    exact hadj_ind.reachable.trans (ih hz hb)

/-- Exactness of the two-stage Hopf-component decomposition algorithm (Section II, line 70):
two occupied sites on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$ are Borromean-reachable if and
only if they lie in the same `hopfRectGraph` connected component and are reachable in the
induced Borromean subgraph on that Hopf component. -/
theorem borromeanRectGraph_reachable_iff_induce_hopf {m n : ℕ} {ω : Fin m × Fin n → Bool}
    (u v : RectOccupiedSite ω) :
    (borromeanRectGraph ω).Reachable u v ↔
      ∃ h : (hopfRectGraph ω).Reachable u v,
        ((borromeanRectGraph ω).induce
          ((hopfRectGraph ω).connectedComponentMk u).supp).Reachable
          ⟨u, rfl⟩ ⟨v, (ConnectedComponent.sound h).symm⟩ := by
  constructor
  · intro hb
    have hh : (hopfRectGraph ω).Reachable u v := borromeanRectGraph_reachable_imp_hopf hb
    rcases hb with ⟨p⟩
    exact ⟨hh, borromeanRectGraph_walk_induce_hopf
      ((hopfRectGraph ω).connectedComponentMk u) p rfl (ConnectedComponent.sound hh).symm⟩
  · rintro ⟨_, hind⟩
    exact hind.map (SimpleGraph.Embedding.induce _).toHom

/-- Every connected component of `borromeanRectGraph ω` is contained in a connected component of
`hopfRectGraph ω` (Section II, line 70). -/
theorem borromeanRectGraph_connectedComponent_subset_hopf {m n : ℕ} {ω : Fin m × Fin n → Bool}
    (C : (borromeanRectGraph ω).ConnectedComponent) :
    ∃ H : (hopfRectGraph ω).ConnectedComponent, C.supp ⊆ H.supp := by
  rcases C.nonempty_supp with ⟨u, hu⟩
  refine ⟨(hopfRectGraph ω).connectedComponentMk u, fun v hv ↦ ?_⟩
  rw [ConnectedComponent.mem_supp_iff] at hu hv ⊢
  exact ConnectedComponent.sound
    (borromeanRectGraph_reachable_imp_hopf (ConnectedComponent.exact (hv.trans hu.symm)))

end HopfDecomposition

section BridgeDisconnection

private theorem no_triangle_crossing_bottleneck {ω : ℤ × ℤ → Bool} {x₀ y₀ : ℤ}
    (hx0 : ∀ y : ℤ, ω (x₀, y) = true → y = y₀)
    (hleft : ω (x₀ - 1, y₀ + 1) = false ∧ ω (x₀ - 1, y₀ - 1) = false)
    {a b c : ℤ × ℤ} (ha : ω a = true) (hb : ω b = true) (hc : ω c = true)
    (htri : IsUnitRightTriangle a b c) (hax : a.1 < x₀) :
    b.1 < x₀ := by
  by_contra hbx
  push Not at hbx
  have hadj_ab : (a.1 - b.1).natAbs ≤ 1 := by
    rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
      isRightAngleCorner_iff_coords] at htri
    omega
  have ha1 : a.1 = x₀ - 1 := by omega
  have hb1 : b.1 = x₀ := by omega
  have hb_pair : ω (b.1, b.2) = true := hb
  rw [hb1] at hb_pair
  have hb2 : b.2 = y₀ := hx0 b.2 hb_pair
  have hbc_x : c.1 = x₀ - 1 ∨ c.1 = x₀ := by
    rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
      isRightAngleCorner_iff_coords] at htri
    omega
  rcases hbc_x with hc1 | hc1
  · have ha2 : a.2 = y₀ - 1 ∨ a.2 = y₀ ∨ a.2 = y₀ + 1 := by
      rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
        isRightAngleCorner_iff_coords] at htri
      omega
    have hc2 : c.2 = y₀ - 1 ∨ c.2 = y₀ ∨ c.2 = y₀ + 1 := by
      rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
        isRightAngleCorner_iff_coords] at htri
      omega
    have ha_eq : a = (x₀ - 1, y₀) := by
      rcases ha2 with ha2 | ha2 | ha2
      · exfalso
        have hfalse : ω (a.1, a.2) = true := ha
        rw [ha1, ha2, hleft.2] at hfalse
        contradiction
      · exact Prod.ext ha1 ha2
      · exfalso
        have hfalse : ω (a.1, a.2) = true := ha
        rw [ha1, ha2, hleft.1] at hfalse
        contradiction
    have hc_eq : c = (x₀ - 1, y₀) := by
      rcases hc2 with hc2 | hc2 | hc2
      · exfalso
        have hfalse : ω (c.1, c.2) = true := hc
        rw [hc1, hc2, hleft.2] at hfalse
        contradiction
      · exact Prod.ext hc1 hc2
      · exfalso
        have hfalse : ω (c.1, c.2) = true := hc
        rw [hc1, hc2, hleft.1] at hfalse
        contradiction
    exact htri.pairwise_ne.2.1 (ha_eq.trans hc_eq.symm)
  · have hc_pair : ω (c.1, c.2) = true := hc
    rw [hc1] at hc_pair
    have hc2 : c.2 = y₀ := hx0 c.2 hc_pair
    have hb_eq : b = (x₀, y₀) := Prod.ext hb1 hb2
    have hc_eq : c = (x₀, y₀) := Prod.ext hc1 hc2
    exact htri.pairwise_ne.2.2 (hb_eq.trans hc_eq.symm)

private theorem borromeanGraphZ2_walk_stays_left {ω : ℤ × ℤ → Bool} {x₀ y₀ : ℤ}
    (hx0 : ∀ y : ℤ, ω (x₀, y) = true → y = y₀)
    (hleft : ω (x₀ - 1, y₀ + 1) = false ∧ ω (x₀ - 1, y₀ - 1) = false)
    {u v : OccupiedSite ω} (p : (borromeanGraphZ2 ω).Walk u v) (hu : u.1.1 < x₀) :
    v.1.1 < x₀ := by
  induction p with
  | nil => exact hu
  | @cons a b c hadj _ ih =>
    rw [borromeanGraphZ2_adj] at hadj
    rcases hadj with ⟨w, hw, htri⟩
    exact ih (no_triangle_crossing_bottleneck hx0 hleft a.2 b.2 hw htri hu)

/-- A one-site-wide Hopf bridge at $(x_0, y_0)$ with no flanking sites at $(x_0 - 1, y_0 \pm 1)$
connects $(x_0 - 1, y_0)$ and $(x_0 + 1, y_0)$ in `hopfGraphZ2 ω` via a two-step walk, but
disconnects them in `borromeanGraphZ2 ω` (Section III.A, line 183; Figure 4). -/
theorem hopf_bridge_disconnects_borromean {ω : ℤ × ℤ → Bool} {x₀ y₀ : ℤ}
    (hx0 : ∀ y : ℤ, ω (x₀, y) = true → y = y₀)
    (hleft : ω (x₀ - 1, y₀ + 1) = false ∧ ω (x₀ - 1, y₀ - 1) = false)
    (hocc_left : ω (x₀ - 1, y₀) = true)
    (hocc_mid : ω (x₀, y₀) = true)
    (hocc_right : ω (x₀ + 1, y₀) = true) :
    (hopfGraphZ2 ω).Reachable ⟨(x₀ - 1, y₀), hocc_left⟩ ⟨(x₀ + 1, y₀), hocc_right⟩ ∧
      ¬(borromeanGraphZ2 ω).Reachable ⟨(x₀ - 1, y₀), hocc_left⟩ ⟨(x₀ + 1, y₀), hocc_right⟩ := by
  refine ⟨?_, ?_⟩
  · have h1 : (hopfGraphZ2 ω).Adj ⟨(x₀ - 1, y₀), hocc_left⟩ ⟨(x₀, y₀), hocc_mid⟩ := by
      rw [hopfGraphZ2_adj, gridGraphZ2_adj]
      dsimp only
      omega
    have h2 : (hopfGraphZ2 ω).Adj ⟨(x₀, y₀), hocc_mid⟩ ⟨(x₀ + 1, y₀), hocc_right⟩ := by
      rw [hopfGraphZ2_adj, gridGraphZ2_adj]
      dsimp only
      omega
    exact h1.reachable.trans h2.reachable
  · rintro ⟨p⟩
    have hlt := borromeanGraphZ2_walk_stays_left hx0 hleft p (by dsimp; omega)
    dsimp at hlt
    omega

/-- Any two-column one-site-wide Hopf bridge along $x = x_0$ and $x = x_0 + 1$ at height $y_0$
connects $(x_0, y_0)$ and $(x_0 + 1, y_0)$ in `hopfGraphZ2 ω` but disconnects them in
`borromeanGraphZ2 ω` (Section III.A, line 183; Figure 4). -/
theorem hopf_two_column_bridge_disconnects_borromean {ω : ℤ × ℤ → Bool} {x₀ y₀ : ℤ}
    (hx0 : ∀ y : ℤ, ω (x₀, y) = true → y = y₀)
    (hx1 : ∀ y : ℤ, ω (x₀ + 1, y) = true → y = y₀)
    (hocc0 : ω (x₀, y₀) = true)
    (hocc1 : ω (x₀ + 1, y₀) = true) :
    (hopfGraphZ2 ω).Reachable ⟨(x₀, y₀), hocc0⟩ ⟨(x₀ + 1, y₀), hocc1⟩ ∧
      ¬(borromeanGraphZ2 ω).Reachable ⟨(x₀, y₀), hocc0⟩ ⟨(x₀ + 1, y₀), hocc1⟩ := by
  have hstep : ∀ {u v : OccupiedSite ω},
      (borromeanGraphZ2 ω).Adj u v → u.1.1 ≤ x₀ → v.1.1 ≤ x₀ := by
    intro u v hadj hu
    rw [borromeanGraphZ2_adj] at hadj
    rcases hadj with ⟨w, hw, htri⟩
    by_contra hv
    push Not at hv
    have hu1 : u.1.1 = x₀ := by
      rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
        isRightAngleCorner_iff_coords] at htri
      omega
    have hv1 : v.1.1 = x₀ + 1 := by
      rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
        isRightAngleCorner_iff_coords] at htri
      omega
    have hw1 : w.1 = x₀ ∨ w.1 = x₀ + 1 := by
      rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
        isRightAngleCorner_iff_coords] at htri
      omega
    rcases hw1 with hw1 | hw1
    · have hu_pair : ω (u.1.1, u.1.2) = true := u.2
      rw [hu1] at hu_pair
      have hu2 : u.1.2 = y₀ := hx0 u.1.2 hu_pair
      have hw_pair : ω (w.1, w.2) = true := hw
      rw [hw1] at hw_pair
      have hw2 : w.2 = y₀ := hx0 w.2 hw_pair
      exact htri.pairwise_ne.2.1 (Prod.ext (hu1.trans hw1.symm) (hu2.trans hw2.symm))
    · have hv_pair : ω (v.1.1, v.1.2) = true := v.2
      rw [hv1] at hv_pair
      have hv2 : v.1.2 = y₀ := hx1 v.1.2 hv_pair
      have hw_pair : ω (w.1, w.2) = true := hw
      rw [hw1] at hw_pair
      have hw2 : w.2 = y₀ := hx1 w.2 hw_pair
      exact htri.pairwise_ne.2.2 (Prod.ext (hv1.trans hw1.symm) (hv2.trans hw2.symm))
  refine ⟨?_, ?_⟩
  · refine Adj.reachable ?_
    rw [hopfGraphZ2_adj, gridGraphZ2_adj]
    dsimp only
    omega
  · rintro ⟨p⟩
    have hle : ∀ {u v : OccupiedSite ω},
        (borromeanGraphZ2 ω).Walk u v → u.1.1 ≤ x₀ → v.1.1 ≤ x₀ := by
      intro u v q hu
      induction q with
      | nil => exact hu
      | cons hadj _ ih => exact ih (hstep hadj hu)
    have hcontra := hle p (by dsimp; omega)
    dsimp at hcontra
    omega

end BridgeDisconnection

section SingleSiteDeletion

private lemma decide_ne_of_snd_ne (s : ℤ × ℤ) {x y : ℤ} (hy : y ≠ s.2) :
    decide ((x, y) ≠ s) = true :=
  decide_eq_true fun h ↦ hy (congrArg Prod.snd h)

private lemma decide_ne_of_fst_ne (s : ℤ × ℤ) {x y : ℤ} (hx : x ≠ s.1) :
    decide ((x, y) ≠ s) = true :=
  decide_eq_true fun h ↦ hx (congrArg Prod.fst h)

private lemma borromeanGraphZ2_del_row_step (s : ℤ × ℤ) {x y : ℤ} (hy : y ≠ s.2) :
    (borromeanGraphZ2 (fun u ↦ decide (u ≠ s))).Adj
      ⟨(x, y), decide_ne_of_snd_ne s hy⟩ ⟨(x + 1, y), decide_ne_of_snd_ne s hy⟩ := by
  rw [borromeanGraphZ2_adj]
  let y' : ℤ := if y + 1 ≠ s.2 then y + 1 else y - 1
  have hy' : y' ≠ s.2 := by
    dsimp [y']
    split_ifs <;> omega
  refine ⟨(x, y'), decide_ne_of_snd_ne s hy', isUnitRightTriangle_def.mpr (Or.inl ?_)⟩
  rw [isRightAngleCorner_iff_coords]
  dsimp [y']
  split_ifs <;> omega

private lemma borromeanGraphZ2_del_row_add_nat (s : ℤ × ℤ) {x y : ℤ} (hy : y ≠ s.2) (n : ℕ) :
    (borromeanGraphZ2 (fun u ↦ decide (u ≠ s))).Reachable
      ⟨(x, y), decide_ne_of_snd_ne s hy⟩ ⟨(x + n, y), decide_ne_of_snd_ne s hy⟩ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : x + ((k + 1 : ℕ) : ℤ) = (x + k) + 1 := by omega
    have hstep : (borromeanGraphZ2 (fun u ↦ decide (u ≠ s))).Adj
        ⟨(x + k, y), decide_ne_of_snd_ne s hy⟩
        ⟨(x + ((k + 1 : ℕ) : ℤ), y), decide_ne_of_snd_ne s hy⟩ := by
      simpa only [hk] using borromeanGraphZ2_del_row_step s (x := x + k) hy
    exact ih.trans hstep.reachable

private lemma borromeanGraphZ2_del_row_reachable (s : ℤ × ℤ) {x₁ x₂ y : ℤ} (hy : y ≠ s.2) :
    (borromeanGraphZ2 (fun u ↦ decide (u ≠ s))).Reachable
      ⟨(x₁, y), decide_ne_of_snd_ne s hy⟩ ⟨(x₂, y), decide_ne_of_snd_ne s hy⟩ := by
  by_cases hle : x₁ ≤ x₂
  · have hx : x₁ + ((x₂ - x₁).toNat : ℤ) = x₂ := by omega
    simpa only [hx] using borromeanGraphZ2_del_row_add_nat s (x := x₁) hy (x₂ - x₁).toNat
  · have hx : x₂ + ((x₁ - x₂).toNat : ℤ) = x₁ := by omega
    have hrev : (borromeanGraphZ2 (fun u ↦ decide (u ≠ s))).Reachable
        ⟨(x₂, y), decide_ne_of_snd_ne s hy⟩ ⟨(x₁, y), decide_ne_of_snd_ne s hy⟩ := by
      simpa only [hx] using borromeanGraphZ2_del_row_add_nat s (x := x₂) hy (x₁ - x₂).toNat
    exact hrev.symm

private lemma borromeanGraphZ2_del_col_step (s : ℤ × ℤ) {x y : ℤ} (hx : x ≠ s.1) :
    (borromeanGraphZ2 (fun u ↦ decide (u ≠ s))).Adj
      ⟨(x, y), decide_ne_of_fst_ne s hx⟩ ⟨(x, y + 1), decide_ne_of_fst_ne s hx⟩ := by
  rw [borromeanGraphZ2_adj]
  let x' : ℤ := if x + 1 ≠ s.1 then x + 1 else x - 1
  have hx' : x' ≠ s.1 := by
    dsimp [x']
    split_ifs <;> omega
  refine ⟨(x', y), decide_ne_of_fst_ne s hx', isUnitRightTriangle_def.mpr (Or.inl ?_)⟩
  rw [isRightAngleCorner_iff_coords]
  dsimp [x']
  split_ifs <;> omega

private lemma borromeanGraphZ2_del_col_add_nat (s : ℤ × ℤ) {x y : ℤ} (hx : x ≠ s.1) (n : ℕ) :
    (borromeanGraphZ2 (fun u ↦ decide (u ≠ s))).Reachable
      ⟨(x, y), decide_ne_of_fst_ne s hx⟩ ⟨(x, y + n), decide_ne_of_fst_ne s hx⟩ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : y + ((k + 1 : ℕ) : ℤ) = (y + k) + 1 := by omega
    have hstep : (borromeanGraphZ2 (fun u ↦ decide (u ≠ s))).Adj
        ⟨(x, y + k), decide_ne_of_fst_ne s hx⟩
        ⟨(x, y + ((k + 1 : ℕ) : ℤ)), decide_ne_of_fst_ne s hx⟩ := by
      simpa only [hk] using borromeanGraphZ2_del_col_step s (y := y + k) hx
    exact ih.trans hstep.reachable

private lemma borromeanGraphZ2_del_col_reachable (s : ℤ × ℤ) {x y₁ y₂ : ℤ} (hx : x ≠ s.1) :
    (borromeanGraphZ2 (fun u ↦ decide (u ≠ s))).Reachable
      ⟨(x, y₁), decide_ne_of_fst_ne s hx⟩ ⟨(x, y₂), decide_ne_of_fst_ne s hx⟩ := by
  by_cases hle : y₁ ≤ y₂
  · have hy : y₁ + ((y₂ - y₁).toNat : ℤ) = y₂ := by omega
    simpa only [hy] using borromeanGraphZ2_del_col_add_nat s (y := y₁) hx (y₂ - y₁).toNat
  · have hy : y₂ + ((y₁ - y₂).toNat : ℤ) = y₁ := by omega
    have hrev : (borromeanGraphZ2 (fun u ↦ decide (u ≠ s))).Reachable
        ⟨(x, y₂), decide_ne_of_fst_ne s hx⟩ ⟨(x, y₁), decide_ne_of_fst_ne s hx⟩ := by
      simpa only [hy] using borromeanGraphZ2_del_col_add_nat s (y := y₂) hx (y₁ - y₂).toNat
    exact hrev.symm

/-- Deleting any single site $s \in \mathbb{Z} \times \mathbb{Z}$ from the fully occupied
square lattice leaves `borromeanGraphZ2` connected: Borromean square-lattice networks are not
globally Brunnian under single-site removal (Section I, line 28). -/
theorem borromeanGraphZ2_full_not_brunnian (s : ℤ × ℤ) :
    (borromeanGraphZ2 (fun u ↦ decide (u ≠ s))).Connected := by
  let ω : ℤ × ℤ → Bool := fun u ↦ decide (u ≠ s)
  have hx0 : s.1 + 1 ≠ s.1 := by omega
  have hy0 : s.2 + 1 ≠ s.2 := by omega
  let b : OccupiedSite ω := ⟨(s.1 + 1, s.2 + 1), decide_ne_of_fst_ne s hx0⟩
  have hreach_b : ∀ u : OccupiedSite ω, (borromeanGraphZ2 ω).Reachable u b := by
    intro u
    have hu_ne : u.1 ≠ s := of_decide_eq_true u.2
    have hcoord : u.1.1 ≠ s.1 ∨ u.1.2 ≠ s.2 := by
      by_cases hx : u.1.1 = s.1
      · right
        intro hy
        exact hu_ne (Prod.ext hx hy)
      · exact Or.inl hx
    rcases hcoord with hx | hy
    · have h1 :=
        borromeanGraphZ2_del_col_reachable s (x := u.1.1) (y₁ := u.1.2) (y₂ := s.2 + 1) hx
      have h2 :=
        borromeanGraphZ2_del_row_reachable s (x₁ := u.1.1) (x₂ := s.1 + 1) (y := s.2 + 1) hy0
      exact h1.trans h2
    · have h1 :=
        borromeanGraphZ2_del_row_reachable s (x₁ := u.1.1) (x₂ := s.1 + 1) (y := u.1.2) hy
      have h2 :=
        borromeanGraphZ2_del_col_reachable s (x := s.1 + 1) (y₁ := u.1.2) (y₂ := s.2 + 1) hx0
      exact h1.trans h2
  have : Nonempty (OccupiedSite ω) := ⟨b⟩
  exact ⟨fun u v ↦ (hreach_b u).trans (hreach_b v).symm⟩

end SingleSiteDeletion

end Papers.arxiv_2206_13571
