module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Gallo, Caio Pena, "Critical
   Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime", arXiv:2206.13695,
   https://arxiv.org/abs/2206.13695, DOI: https://doi.org/10.1007/s10955-022-03049-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13695.Model
public import Papers.arxiv_2206_13695.TwoTypeBranching

/-!
# Frog Model Tree Branching Geometry and Monotone Coupling Partitions

This module formalizes Subsections 2.2 and 2.3 (,
Figure 1) of Sandro Gallo and Caio Pena, *Critical Parameter of the Frog Model on Homogeneous
Trees with Geometric Lifetime* (`arXiv:2206.13695`):

1. **Rooted visited subtree geometry (, Subsection 2.2)**:
   rooted subtree predicate `IsRootedSubtree`, visited neighbor degree `visitedDegree`, Type 1
   (tip) and Type 2 ($\le d - 1$ unvisited neighbors) classification, proof that once
   $|T| \ge d + 3$ every Type 2 vertex has $a \ge 1$ Type 2 neighbors and $a + b \ge 2$ visited
   neighbors (`one_le_typeTwoNeighborCount_of_isTypeTwo`), and conditional offspring distributions
   `fmbpOffspring` (`\eqref{eq:type1Frog}` and `\eqref{middle}`).
2. **Monotone coupling partitions (, Subsection 2.3, Figure 1)**:
   interval partitions $\mathcal{P}_1$ (`ttbpPart1`), $\mathcal{P}_2$ (`ttbpPart2`), and
   $\mathcal{P}_{(a,b)}$ (`fmbpPart`) of $[0, 1]$ and the one-step coupling domination inequality
   `coupling_step_le`.

## Main declarations

- `Papers.arxiv_2206_13695.IsRootedSubtree`, `Papers.arxiv_2206_13695.visitedNeighbors`,
  `Papers.arxiv_2206_13695.visitedDegree`, `Papers.arxiv_2206_13695.IsTypeOneVertex`,
  `Papers.arxiv_2206_13695.IsTypeTwoVertex`: rooted visited subtree and Type 1 / Type 2
  vertex classification.
- `Papers.arxiv_2206_13695.typeTwoNeighborCount`,
  `Papers.arxiv_2206_13695.typeOneNeighborCount`,
  `Papers.arxiv_2206_13695.one_le_typeTwoNeighborCount_of_isTypeTwo`,
  `Papers.arxiv_2206_13695.fmbpOffspring`,
  `Papers.arxiv_2206_13695.fmbpOffspring_eq_ttbpOffspring1`: neighbor type counts ($a \ge 1$,
  $a + b \ge 2$ when $|T| \ge d + 3$) and conditional frog offspring law.
- `Papers.arxiv_2206_13695.ttbpPart1`, `Papers.arxiv_2206_13695.ttbpPart2`,
  `Papers.arxiv_2206_13695.fmbpPart`, `Papers.arxiv_2206_13695.fmbpCountStep`,
  `Papers.arxiv_2206_13695.coupling_step_le`: interval partitions and one-step monotone coupling
  inequality.

## Source correspondence

`arxiv.tex`:
- Subsection 2.2 (, `\eqref{eq:type1Frog}`, `\eqref{middle}`):
  `Papers.arxiv_2206_13695.IsRootedSubtree`, `Papers.arxiv_2206_13695.IsTypeOneVertex`,
  `Papers.arxiv_2206_13695.IsTypeTwoVertex`,
  `Papers.arxiv_2206_13695.one_le_typeTwoNeighborCount_of_isTypeTwo`,
  `Papers.arxiv_2206_13695.fmbpOffspring`,
  `Papers.arxiv_2206_13695.fmbpOffspring_eq_ttbpOffspring1`.
- Subsection 2.3 (, Figure 1):
  `Papers.arxiv_2206_13695.ttbpPart1`, `Papers.arxiv_2206_13695.ttbpPart2`,
  `Papers.arxiv_2206_13695.fmbpPart`, `Papers.arxiv_2206_13695.fmbpCountStep`,
  `Papers.arxiv_2206_13695.coupling_step_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Set SimpleGraph

namespace Papers.arxiv_2206_13695

/-! ### 1. Frog model branching process (, Subsection 2.2) -/

section FrogBranchingGeometry

/-- A finite vertex subset $T \subset \mathbb{T}_d$ is a **rooted visited subtree** if it
contains the root `base` and is closed under taking parent vertices toward `base`. -/
def IsRootedSubtree (d : ℕ) (T : Finset (RegularTreeBranch d)) : Prop :=
  .base ∈ T ∧ ∀ v ∈ T, ∀ u, v.parent = some u → u ∈ T

/-- Definitional unfolding of `IsRootedSubtree`. -/
theorem isRootedSubtree_iff (d : ℕ) (T : Finset (RegularTreeBranch d)) :
    IsRootedSubtree d T ↔ .base ∈ T ∧ ∀ v ∈ T, ∀ u, v.parent = some u → u ∈ T :=
  Iff.rfl

/-- Set of neighbors of $v$ in $\mathbb{T}_d$ that already belong to $T$. -/
def visitedNeighbors (d : ℕ) (T : Finset (RegularTreeBranch d)) (v : RegularTreeBranch d) :
    Finset (RegularTreeBranch d) :=
  (regularTreeBranchNeighbors v).filter (· ∈ T)

/-- Definitional unfolding of `visitedNeighbors`. -/
theorem visitedNeighbors_def (d : ℕ) (T : Finset (RegularTreeBranch d))
    (v : RegularTreeBranch d) :
    visitedNeighbors d T v = (regularTreeBranchNeighbors v).filter (· ∈ T) :=
  rfl

/-- Number of already-visited neighbors of $v$ in $T$. -/
def visitedDegree (d : ℕ) (T : Finset (RegularTreeBranch d)) (v : RegularTreeBranch d) : ℕ :=
  (visitedNeighbors d T v).card

/-- Definitional unfolding of `visitedDegree`. -/
theorem visitedDegree_def (d : ℕ) (T : Finset (RegularTreeBranch d)) (v : RegularTreeBranch d) :
    visitedDegree d T v = (visitedNeighbors d T v).card :=
  rfl

/-- A vertex $v \in T$ is **Type 1** (at a tip of $T$) if it has exactly $1$ visited neighbor in
$T$ (equivalently, $d$ unvisited neighbors outside $T$, Subsection 2.2). -/
def IsTypeOneVertex (d : ℕ) (T : Finset (RegularTreeBranch d)) (v : RegularTreeBranch d) : Prop :=
  v ∈ T ∧ visitedDegree d T v = 1

/-- Definitional unfolding of `IsTypeOneVertex`. -/
theorem isTypeOneVertex_iff (d : ℕ) (T : Finset (RegularTreeBranch d))
    (v : RegularTreeBranch d) :
    IsTypeOneVertex d T v ↔ v ∈ T ∧ visitedDegree d T v = 1 :=
  Iff.rfl

/-- A vertex $v \in T$ is **Type 2** if it has at least $2$ visited neighbors in $T$
(equivalently, $\le d - 1$ unvisited neighbors outside $T$, Subsection 2.2). -/
def IsTypeTwoVertex (d : ℕ) (T : Finset (RegularTreeBranch d)) (v : RegularTreeBranch d) : Prop :=
  v ∈ T ∧ 2 ≤ visitedDegree d T v

/-- Definitional unfolding of `IsTypeTwoVertex`. -/
theorem isTypeTwoVertex_iff (d : ℕ) (T : Finset (RegularTreeBranch d))
    (v : RegularTreeBranch d) :
    IsTypeTwoVertex d T v ↔ v ∈ T ∧ 2 ≤ visitedDegree d T v :=
  Iff.rfl

/-- Number $a$ of Type 2 neighbors of $v$ inside $T$ (Subsection 2.2). -/
def typeTwoNeighborCount (d : ℕ) (T : Finset (RegularTreeBranch d)) (v : RegularTreeBranch d) :
    ℕ :=
  ((visitedNeighbors d T v).filter (fun w ↦ 2 ≤ visitedDegree d T w)).card

/-- Definitional unfolding of `typeTwoNeighborCount`. -/
theorem typeTwoNeighborCount_def (d : ℕ) (T : Finset (RegularTreeBranch d))
    (v : RegularTreeBranch d) :
    typeTwoNeighborCount d T v =
      ((visitedNeighbors d T v).filter (fun w ↦ 2 ≤ visitedDegree d T w)).card :=
  rfl

/-- Number $b$ of Type 1 neighbors of $v$ inside $T$ (Subsection 2.2). -/
def typeOneNeighborCount (d : ℕ) (T : Finset (RegularTreeBranch d)) (v : RegularTreeBranch d) :
    ℕ :=
  ((visitedNeighbors d T v).filter (fun w ↦ visitedDegree d T w = 1)).card

/-- Definitional unfolding of `typeOneNeighborCount`. -/
theorem typeOneNeighborCount_def (d : ℕ) (T : Finset (RegularTreeBranch d))
    (v : RegularTreeBranch d) :
    typeOneNeighborCount d T v =
      ((visitedNeighbors d T v).filter (fun w ↦ visitedDegree d T w = 1)).card :=
  rfl

/-- The singleton `{RegularTreeBranch.base}` is a rooted subtree. -/
theorem isRootedSubtree_singleton_base (d : ℕ) : IsRootedSubtree d {.base} := by
  refine ⟨Finset.mem_singleton_self _, fun v hv u hu ↦ ?_⟩
  rw [Finset.mem_singleton] at hv; subst hv; simp at hu

/-- Adjoining a neighbor $w$ of $v \in T$ preserves `IsRootedSubtree d`. -/
theorem isRootedSubtree_insert_of_adj {d : ℕ} {T : Finset (RegularTreeBranch d)}
    (hT : IsRootedSubtree d T) {v w : RegularTreeBranch d} (hv : v ∈ T)
    (hadj : (regularTreeBranchGraph d).Adj v w) :
    IsRootedSubtree d (insert w T) := by
  refine ⟨Finset.mem_insert_of_mem hT.1, fun x hx u hu ↦ ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hxT
  · rcases regularTreeBranchGraph_adj.mp hadj with hpar | hpar
    · rw [hpar] at hu; injection hu with huv; subst huv; exact Finset.mem_insert_of_mem hv
    · exact Finset.mem_insert_of_mem (hT.2 x (hT.2 v hv x hpar) u hu)
  · exact Finset.mem_insert_of_mem (hT.2 x hxT u hu)

private lemma mem_visitedNeighbors_iff {d : ℕ} {T : Finset (RegularTreeBranch d)}
    {v w : RegularTreeBranch d} :
    w ∈ visitedNeighbors d T v ↔ (regularTreeBranchGraph d).Adj v w ∧ w ∈ T := by
  simp [visitedNeighbors, mem_regularTreeBranchNeighbors]

private lemma mem_of_isTreeAncestor_of_isRootedSubtree {d : ℕ}
    {T : Finset (RegularTreeBranch d)} (hT : IsRootedSubtree d T)
    {u v : RegularTreeBranch d} (hv : v ∈ T) (hanc : IsTreeAncestor u v) : u ∈ T := by
  cases v with
  | base =>
    cases u with
    | base => exact hv
    | branch _ _ => exact False.elim hanc
  | branch j l =>
    induction l generalizing u with
    | nil =>
      cases u with
      | base => exact hT.1
      | branch j' l' =>
        rcases hanc with ⟨rfl, hsuf⟩
        cases l' with
        | nil => exact hv
        | cons _ _ => have := hsuf.length_le; simp at this
    | cons c₀ l' ih =>
      have hpar : RegularTreeBranch.branch j l' ∈ T := hT.2 _ hv _ rfl
      cases u with
      | base => exact hT.1
      | branch j' l'' =>
        rcases hanc with ⟨rfl, hsuf⟩
        rcases eq_or_lt_of_le hsuf.length_le with heq | hlt
        · rw [hsuf.eq_of_length heq]; exact hv
        · refine ih hpar ⟨rfl, ?_⟩
          rcases hsuf with ⟨t, ht⟩
          cases t with
          | nil => simp only [List.nil_append] at ht; subst ht; omega
          | cons a t' =>
            have hcons : a :: (t' ++ l'') = c₀ :: l' := by simpa [List.cons_append] using ht
            exact ⟨t', (List.cons.inj hcons).2⟩

/-- In a rooted subtree $T$ with $|T| \ge 2$, every vertex $v \in T$ has at least $1$ neighbor
in $T$. -/
theorem one_le_visitedDegree_of_isRootedSubtree {d : ℕ} {T : Finset (RegularTreeBranch d)}
    (hT : IsRootedSubtree d T) (hcard : 2 ≤ T.card) {v : RegularTreeBranch d} (hv : v ∈ T) :
    1 ≤ visitedDegree d T v := by
  cases v with
  | base =>
    obtain ⟨x, hxT, hxne⟩ : ∃ x ∈ T, x ≠ .base := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (fun x hx ↦ Finset.mem_singleton.mpr (hall x hx))
      simp at this; omega
    cases x with
    | base => exact (hxne rfl).elim
    | branch j l =>
      have hy : RegularTreeBranch.branch j [] ∈ T :=
        mem_of_isTreeAncestor_of_isRootedSubtree hT hxT ⟨rfl, List.nil_suffix⟩
      exact Finset.card_pos.mpr ⟨.branch j [],
        Finset.mem_filter.mpr ⟨by rw [regularTreeBranchNeighbors_def]; simp, hy⟩⟩
  | branch j l =>
    cases l with
    | nil =>
      exact Finset.card_pos.mpr ⟨.base,
        Finset.mem_filter.mpr ⟨by rw [regularTreeBranchNeighbors_def]; simp, hT.1⟩⟩
    | cons c l' =>
      exact Finset.card_pos.mpr ⟨.branch j l',
        Finset.mem_filter.mpr ⟨by rw [regularTreeBranchNeighbors_def]; simp, hT.2 _ hv _ rfl⟩⟩

/-- For every vertex $v \in T$ in a rooted subtree with $|T| \ge 2$, the visited neighbors of $v$
partition into Type 2 neighbors ($a$) and Type 1 neighbors ($b$), so $a + b = \deg_T(v)$. -/
theorem typeTwoNeighborCount_add_typeOneNeighborCount_eq {d : ℕ}
    {T : Finset (RegularTreeBranch d)} (hT : IsRootedSubtree d T) (hcard : 2 ≤ T.card)
    {v : RegularTreeBranch d} (_hv : v ∈ T) :
    typeTwoNeighborCount d T v + typeOneNeighborCount d T v = visitedDegree d T v := by
  unfold typeTwoNeighborCount typeOneNeighborCount visitedDegree
  have hpart := Finset.card_filter_add_card_filter_not
    (s := visitedNeighbors d T v) (fun w ↦ 2 ≤ visitedDegree d T w)
  have hcongr : (visitedNeighbors d T v).filter (fun w ↦ ¬ 2 ≤ visitedDegree d T w) =
      (visitedNeighbors d T v).filter (fun w ↦ visitedDegree d T w = 1) := by
    ext w; simp only [Finset.mem_filter, visitedNeighbors]
    constructor
    · rintro ⟨⟨hw1, hw2⟩, hlt⟩
      have hge := one_le_visitedDegree_of_isRootedSubtree hT hcard hw2
      exact ⟨⟨hw1, hw2⟩, by omega⟩
    · rintro ⟨hw, heq⟩; exact ⟨hw, by omega⟩
  rw [hcongr] at hpart; exact hpart

private lemma exists_adj_of_not_mem_closed_star {d : ℕ}
    {T : Finset (RegularTreeBranch d)} (hT : IsRootedSubtree d T)
    {S : Finset (RegularTreeBranch d)} (hv : ∃ v ∈ T, v ∈ S) (hnot_sub : ¬ T ⊆ S) :
    ∃ u ∈ T, u ∈ S ∧ ∃ z ∈ T, z ∉ S ∧ (regularTreeBranchGraph d).Adj u z := by
  obtain ⟨v₀, hv₀T, hv₀S⟩ := hv
  obtain ⟨x₀, hx₀T, hx₀S⟩ := Finset.not_subset.mp hnot_sub
  by_cases hbase : (RegularTreeBranch.base : RegularTreeBranch d) ∈ S
  · have hwalk : ∀ cur : RegularTreeBranch d, cur ∈ T → cur ∉ S →
        ∃ u ∈ T, u ∈ S ∧ ∃ z ∈ T, z ∉ S ∧ (regularTreeBranchGraph d).Adj u z := by
      intro cur
      cases cur with
      | base => intro _ hcur; exact (hcur hbase).elim
      | branch j l =>
        induction l with
        | nil => intro hcurT hcurS; exact ⟨.base, hT.1, hbase, .branch j [], hcurT, hcurS,
            regularTreeBranchGraph_adj.mpr (Or.inl rfl)⟩
        | cons c₀ l' ih =>
          intro hcurT hcurS
          have hpcT : RegularTreeBranch.branch j l' ∈ T := hT.2 _ hcurT _ rfl
          by_cases hpcS : RegularTreeBranch.branch j l' ∈ S
          · exact ⟨.branch j l', hpcT, hpcS, .branch j (c₀ :: l'), hcurT, hcurS,
              regularTreeBranchGraph_adj.mpr (Or.inl rfl)⟩
          · exact ih hpcT hpcS
    exact hwalk x₀ hx₀T hx₀S
  · have hwalk : ∀ cur : RegularTreeBranch d, cur ∈ T → cur ∈ S →
        ∃ u ∈ T, u ∈ S ∧ ∃ z ∈ T, z ∉ S ∧ (regularTreeBranchGraph d).Adj u z := by
      intro cur
      cases cur with
      | base => intro _ hcur; exact (hbase hcur).elim
      | branch j l =>
        induction l with
        | nil => intro hcurT hcurS; exact ⟨.branch j [], hcurT, hcurS, .base, hT.1, hbase,
            regularTreeBranchGraph_adj.mpr (Or.inr rfl)⟩
        | cons c₀ l' ih =>
          intro hcurT hcurS
          have hpcT : RegularTreeBranch.branch j l' ∈ T := hT.2 _ hcurT _ rfl
          by_cases hpcS : RegularTreeBranch.branch j l' ∈ S
          · exact ih hpcT hpcS
          · exact ⟨.branch j (c₀ :: l'), hcurT, hcurS, .branch j l', hpcT, hpcS,
              regularTreeBranchGraph_adj.mpr (Or.inr rfl)⟩
    exact hwalk v₀ hv₀T hv₀S

/-- **Key structural lemma of Subsection 2.2**: for any rooted visited subtree
$T \subset \mathbb{T}_d$ with $|T| \ge d + 3$, every Type 2 vertex $v \in T$ has at least one
Type 2 neighbor in $T$ ($a \ge 1$) and at least two visited neighbors in $T$ ($a + b \ge 2$). -/
theorem one_le_typeTwoNeighborCount_of_isTypeTwo {d : ℕ}
    {T : Finset (RegularTreeBranch d)} (hT : IsRootedSubtree d T) (hcard : d + 3 ≤ T.card)
    {v : RegularTreeBranch d} (hv : IsTypeTwoVertex d T v) :
    1 ≤ typeTwoNeighborCount d T v ∧
      2 ≤ typeTwoNeighborCount d T v + typeOneNeighborCount d T v := by
  have hv2 := hv.2
  have hsum : typeTwoNeighborCount d T v + typeOneNeighborCount d T v = visitedDegree d T v :=
    typeTwoNeighborCount_add_typeOneNeighborCount_eq hT (by omega) hv.1
  refine ⟨?_, by omega⟩
  by_contra hzero
  push Not at hzero
  have ha0 : typeTwoNeighborCount d T v = 0 := by omega
  have huniq_nbr : ∀ w ∈ visitedNeighbors d T v, ∀ z ∈ visitedNeighbors d T w, z = v := by
    intro w hw z hz
    have hwT : w ∈ T := (mem_visitedNeighbors_iff.mp hw).2
    have hge1 := one_le_visitedDegree_of_isRootedSubtree hT (by omega) hwT
    have hnot2 : ¬ 2 ≤ visitedDegree d T w := fun hge2 ↦ by
      have hpos : 0 < ((visitedNeighbors d T v).filter (fun u ↦ 2 ≤ visitedDegree d T u)).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hge2⟩⟩
      unfold typeTwoNeighborCount at ha0; omega
    have hv_in : v ∈ visitedNeighbors d T w :=
      mem_visitedNeighbors_iff.mpr ⟨(mem_visitedNeighbors_iff.mp hw).1.symm, hv.1⟩
    unfold visitedDegree at hge1 hnot2
    rcases Finset.card_eq_one.mp (by omega : (visitedNeighbors d T w).card = 1) with ⟨u, hu⟩
    rw [hu, Finset.mem_singleton] at hv_in hz
    exact hz.trans hv_in.symm
  have hsub : T ⊆ insert v (regularTreeBranchNeighbors v) := by
    by_contra hnot
    obtain ⟨u, huT, huS, z, hzT, hzS, hadj⟩ :=
      exists_adj_of_not_mem_closed_star hT ⟨v, hv.1, Finset.mem_insert_self _ _⟩ hnot
    rcases Finset.mem_insert.mp huS with rfl | hu_nbr
    · exact hzS (Finset.mem_insert_of_mem (mem_regularTreeBranchNeighbors.mpr hadj))
    · have hu_in : u ∈ visitedNeighbors d T v :=
        mem_visitedNeighbors_iff.mpr ⟨mem_regularTreeBranchNeighbors.mp hu_nbr, huT⟩
      have hz_in : z ∈ visitedNeighbors d T u := mem_visitedNeighbors_iff.mpr ⟨hadj, hzT⟩
      rw [huniq_nbr u hu_in z hz_in] at hzS
      exact hzS (Finset.mem_insert_self _ _)
  have hle := Finset.card_le_card hsub
  have hcard_ins : (insert v (regularTreeBranchNeighbors v)).card ≤ d + 2 := by
    calc (insert v (regularTreeBranchNeighbors v)).card
        ≤ (regularTreeBranchNeighbors v).card + 1 := Finset.card_insert_le _ _
      _ = d + 2 := by simp
  omega

/-- Conditional offspring distribution $p_v(i, j \mid T)$ of a frog located at vertex $v \in T$
(Displays `\eqref{eq:type1Frog}` and `\eqref{middle}`, Subsection 2.2). -/
def fmbpOffspring (d : ℕ) (p : ℝ) (T : Finset (RegularTreeBranch d))
    (v : RegularTreeBranch d) : ℕ → ℕ → ℝ
  | 0, 0 => 1 - p
  | 1, 0 => p * (typeOneNeighborCount d T v : ℝ) / ((d : ℝ) + 1)
  | 2, 0 => p - p * ((typeTwoNeighborCount d T v : ℝ) + (typeOneNeighborCount d T v : ℝ)) /
      ((d : ℝ) + 1)
  | 0, 1 => p * (typeTwoNeighborCount d T v : ℝ) / ((d : ℝ) + 1)
  | _, _ => 0

/-- Definitional unfolding of `fmbpOffspring`. -/
theorem fmbpOffspring_def (d : ℕ) (p : ℝ) (T : Finset (RegularTreeBranch d))
    (v : RegularTreeBranch d) :
    fmbpOffspring d p T v = fun i j ↦ match i, j with
      | 0, 0 => 1 - p
      | 1, 0 => p * (typeOneNeighborCount d T v : ℝ) / ((d : ℝ) + 1)
      | 2, 0 => p - p * ((typeTwoNeighborCount d T v : ℝ) + (typeOneNeighborCount d T v : ℝ)) /
          ((d : ℝ) + 1)
      | 0, 1 => p * (typeTwoNeighborCount d T v : ℝ) / ((d : ℝ) + 1)
      | _, _ => 0 := by
  funext i j; rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> rfl

/-- For a Type 1 frog ($v \in T$ with $\deg_T(v) = 1$) in a rooted subtree with $|T| \ge d + 3$,
the conditional offspring distribution `fmbpOffspring` equals `ttbpOffspring1`
(`\eqref{eq:type1Frog}`). -/
theorem fmbpOffspring_eq_ttbpOffspring1 {d : ℕ} (p : ℝ)
    {T : Finset (RegularTreeBranch d)} (hT : IsRootedSubtree d T) (hcard : d + 3 ≤ T.card)
    {v : RegularTreeBranch d} (hv : IsTypeOneVertex d T v) :
    fmbpOffspring d p T v = ttbpOffspring1 d p := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hv.2
  have hw_mem : w ∈ visitedNeighbors d T v := by rw [hw]; exact Finset.mem_singleton_self _
  have hwT : w ∈ T := (mem_visitedNeighbors_iff.mp hw_mem).2
  have hw_deg2 : 2 ≤ visitedDegree d T w := by
    by_contra hlt
    have hw_deg1 : visitedDegree d T w = 1 := by
      have := one_le_visitedDegree_of_isRootedSubtree hT (by omega) hwT; omega
    have hv_in_w : v ∈ visitedNeighbors d T w :=
      mem_visitedNeighbors_iff.mpr ⟨(mem_visitedNeighbors_iff.mp hw_mem).1.symm, hv.1⟩
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hw_deg1
    have hvw_eq : u = v := by rw [hu, Finset.mem_singleton] at hv_in_w; exact hv_in_w.symm
    subst u
    have hsub : T ⊆ ({v, w} : Finset (RegularTreeBranch d)) := by
      by_contra hnot
      obtain ⟨z, hzT, hzS, y, hyT, hyS, hadj⟩ :=
        exists_adj_of_not_mem_closed_star hT ⟨v, hv.1, Finset.mem_insert_self _ _⟩ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | hzw
      · have hy_in : y ∈ visitedNeighbors d T z := mem_visitedNeighbors_iff.mpr ⟨hadj, hyT⟩
        rw [hw, Finset.mem_singleton] at hy_in
        exact hyS (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hy_in))
      · subst z
        have hy_in : y ∈ visitedNeighbors d T w := mem_visitedNeighbors_iff.mpr ⟨hadj, hyT⟩
        rw [hu, Finset.mem_singleton] at hy_in
        exact hyS (Finset.mem_insert.mpr (Or.inl hy_in))
    have hle := Finset.card_le_card hsub
    have h2 : ({v, w} : Finset (RegularTreeBranch d)).card ≤ 2 := Finset.card_le_two
    omega
  have ha1 : typeTwoNeighborCount d T v = 1 := by
    unfold typeTwoNeighborCount
    rw [hw, Finset.filter_true_of_mem (by simpa using hw_deg2), Finset.card_singleton]
  have hb0 : typeOneNeighborCount d T v = 0 := by
    unfold typeOneNeighborCount
    rw [hw, Finset.filter_false_of_mem (by simp; omega), Finset.card_empty]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [ttbpOffspring1_def]
  funext i j
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;>
    simp [fmbpOffspring, ha1, hb0]
  field_simp; ring

/-- Inserting a fresh neighbor $w \notin T$ of $v \in T$ leaves $v$ as the unique visited
neighbor of $w$ in `insert w T`. -/
theorem visitedNeighbors_insert_self_of_notMem {d : ℕ}
    {T : Finset (RegularTreeBranch d)} (hT : IsRootedSubtree d T)
    {v w : RegularTreeBranch d} (hv : v ∈ T) (hadj : (regularTreeBranchGraph d).Adj v w)
    (hw_not : w ∉ T) :
    visitedNeighbors d (insert w T) w = {v} := by
  have hw_par : w.parent = some v := by
    rcases regularTreeBranchGraph_adj.mp hadj with h1 | h2
    · exact h1
    · exact (hw_not (hT.2 v hv w h2)).elim
  ext u
  simp only [mem_visitedNeighbors_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hadjuw, rfl | huT⟩
    · exact ((regularTreeBranchGraph d).loopless.irrefl u hadjuw).elim
    · rcases regularTreeBranchGraph_adj.mp hadjuw with h1 | h2
      · exact (hw_not (hT.2 u huT w h1)).elim
      · rw [hw_par] at h2; exact (Option.some.inj h2).symm
  · rintro rfl; exact ⟨hadj.symm, Or.inr hv⟩

end FrogBranchingGeometry

/-! ### 2. Monotone coupling partitions (, Subsection 2.3) -/

section CouplingPartitions

/-- Partition $\mathcal{P}_1 = \{I_1^{0,1}, I_1^{2,0}, I_1^{0,0}\}$ of $[0, 1]$ generating $p_1$
(Subsection 2.3). -/
def ttbpPart1 (d : ℕ) (p : ℝ) : ℕ → ℕ → Set ℝ
  | 0, 1 => Ico 0 (p / ((d : ℝ) + 1))
  | 2, 0 => Ico (p / ((d : ℝ) + 1)) p
  | 0, 0 => Icc p 1
  | _, _ => ∅

/-- Partition $\mathcal{P}_2 = \{I_2^{0,1}, I_2^{1,0}, I_2^{2,0}, I_2^{0,0}\}$ of $[0, 1]$
generating $p_2$ (Subsection 2.3). -/
def ttbpPart2 (d : ℕ) (p : ℝ) : ℕ → ℕ → Set ℝ
  | 0, 1 => Ico 0 (p / ((d : ℝ) + 1))
  | 1, 0 => Ico (p / ((d : ℝ) + 1)) (2 * p / ((d : ℝ) + 1))
  | 2, 0 => Ico (2 * p / ((d : ℝ) + 1)) p
  | 0, 0 => Icc p 1
  | _, _ => ∅

/-- Partition $\mathcal{P}_{(a,b)} = \{I_{(a,b)}^{0,1}, I_{(a,b)}^{1,0}, I_{(a,b)}^{2,0},
I_{(a,b)}^{0,0}\}$ of $[0, 1]$ generating $p_v(\cdot \mid T)$ for a Type 2 frog
(Subsection 2.3, Figure 1). -/
def fmbpPart (d : ℕ) (p : ℝ) (a b : ℕ) : ℕ → ℕ → Set ℝ
  | 0, 1 => Ico 0 ((a : ℝ) * p / ((d : ℝ) + 1))
  | 1, 0 => Ico ((a : ℝ) * p / ((d : ℝ) + 1)) (((a : ℝ) + (b : ℝ)) * p / ((d : ℝ) + 1))
  | 2, 0 => Ico (((a : ℝ) + (b : ℝ)) * p / ((d : ℝ) + 1)) p
  | 0, 0 => Icc p 1
  | _, _ => ∅

/-- One-step count update $(N_{t+1}^{FM,1}, N_{t+1}^{FM,2})$ of the frog model branching process
driven by $u \in [0, 1]$ using $\mathcal{P}_1$ for Type 1 and $\mathcal{P}_{(a,b)}$ for Type 2. -/
def fmbpCountStep (d : ℕ) (p : ℝ) (a b : ℕ) (st : ℕ × ℕ) (isType2 : Bool) (u : ℝ) : ℕ × ℕ :=
  if isType2 then
    if u < (a : ℝ) * p / ((d : ℝ) + 1) then (st.1, st.2)
    else if u < ((a : ℝ) + (b : ℝ)) * p / ((d : ℝ) + 1) then (st.1 + 1, st.2 - 1)
    else if u < p then (st.1 + 2, st.2 - 1)
    else (st.1, st.2 - 1)
  else
    if u < p / ((d : ℝ) + 1) then (st.1 - 1, st.2 + 1)
    else if u < p then (st.1 + 1, st.2)
    else (st.1 - 1, st.2)

/-- Definitional unfolding of `fmbpCountStep`. -/
theorem fmbpCountStep_def (d : ℕ) (p : ℝ) (a b : ℕ) (st : ℕ × ℕ) (isType2 : Bool) (u : ℝ) :
    fmbpCountStep d p a b st isType2 u =
      if isType2 then
        if u < (a : ℝ) * p / ((d : ℝ) + 1) then (st.1, st.2)
        else if u < ((a : ℝ) + (b : ℝ)) * p / ((d : ℝ) + 1) then (st.1 + 1, st.2 - 1)
        else if u < p then (st.1 + 2, st.2 - 1)
        else (st.1, st.2 - 1)
      else
        if u < p / ((d : ℝ) + 1) then (st.1 - 1, st.2 + 1)
        else if u < p then (st.1 + 1, st.2)
        else (st.1 - 1, st.2) :=
  rfl

/-- **One-step monotone coupling inequality (Subsection 2.3)**: if $N_t^{TT,1} \ge N_t^{FM,1}$ and
$N_t^{TT,1} + N_t^{TT,2} \ge N_t^{FM,1} + N_t^{FM,2}$ before a step with $a \ge 1$,
$a + b \ge 2$, and $a + b \le d + 1$ (and Type 2 frogs chosen whenever available), then the
same inequalities hold after updating both processes with any shared $u \in [0, 1]$. -/
theorem coupling_step_le {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    {stTT stFM : ℕ × ℕ} (h1 : stFM.1 ≤ stTT.1) (htot : stFM.1 + stFM.2 ≤ stTT.1 + stTT.2)
    {isType2 : Bool} (hactive : if isType2 then 1 ≤ stFM.2 else 1 ≤ stFM.1)
    (hFM2_zero : isType2 = false → stFM.2 = 0)
    {a b : ℕ} (ha : isType2 = true → 1 ≤ a) (hab_lo : isType2 = true → 2 ≤ a + b)
    (hab_hi : a + b ≤ d + 1)
    {u : ℝ} (_hu : u ∈ Icc (0 : ℝ) 1) :
    (fmbpCountStep d p a b stFM isType2 u).1 ≤ (ttbpStep d p stTT u).1 ∧
      (fmbpCountStep d p a b stFM isType2 u).1 + (fmbpCountStep d p a b stFM isType2 u).2 ≤
        (ttbpStep d p stTT u).1 + (ttbpStep d p stTT u).2 := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hqa_le_qab : (a : ℝ) * p / ((d : ℝ) + 1) ≤ ((a : ℝ) + (b : ℝ)) * p / ((d : ℝ) + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp0) hd1_pos.le
  have hab_le : (a : ℝ) + (b : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hab_hi
  have hqab_le_p : ((a : ℝ) + (b : ℝ)) * p / ((d : ℝ) + 1) ≤ p := by
    rw [div_le_iff₀ hd1_pos]; nlinarith
  have hq1_le_p : p / ((d : ℝ) + 1) ≤ p := by rw [div_le_iff₀ hd1_pos]; nlinarith
  have hq2_le_p : 2 * p / ((d : ℝ) + 1) ≤ p := by rw [div_le_iff₀ hd1_pos]; nlinarith
  cases isType2
  · have hstFM2 : stFM.2 = 0 := hFM2_zero rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hactive
    rw [fmbpCountStep_def, ttbpStep_def]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  · have ha_ge : (1 : ℝ) ≤ a := by exact_mod_cast ha rfl
    have hab_ge : (2 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hab_lo rfl
    have hq1_le_qa : p / ((d : ℝ) + 1) ≤ (a : ℝ) * p / ((d : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right ha_ge hp0) hd1_pos.le
    have hq2_le_qab : 2 * p / ((d : ℝ) + 1) ≤ ((a : ℝ) + (b : ℝ)) * p / ((d : ℝ) + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab_ge hp0) hd1_pos.le
    simp only [↓reduceIte] at hactive
    rw [fmbpCountStep_def, ttbpStep_def]
    simp only [↓reduceIte]
    by_cases hTT2 : 0 < stTT.2
    · simp only [hTT2, ↓reduceIte]
      split_ifs <;> first | omega | (exfalso; linarith)
    · have hTT2_eq : stTT.2 = 0 := by omega
      have hTT1_pos : 0 < stTT.1 := by omega
      simp only [hTT2, hTT1_pos, ↓reduceIte]
      split_ifs <;> first | omega | (exfalso; linarith)

end CouplingPartitions

end Papers.arxiv_2206_13695
