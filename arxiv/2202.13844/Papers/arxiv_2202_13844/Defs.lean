module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Angelo Monti, Fabrizio
   Petroni, "All Graphs with at most 8 nodes are 2-interval-PCGs", arXiv:2202.13844 (v4),
   https://arxiv.org/abs/2202.13844, DOI: https://doi.org/10.46298/fi.12237. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Pairwise Compatibility Graphs, Multi-Interval PCGs, and the Seven 8-Node Non-PCG Graphs

This module formalizes the foundational definitions and basic structural properties of
`arXiv:2202.13844v4` (*All Graphs with at Most 8 Nodes are 2-interval-PCGs* by T. Calamoneri,
A. Monti, and F. Petroni) on canonical `Mathlib` and `PaperLib` `SimpleGraph` carriers:

- **Edge-weighted walks and tree distances** (`walkWeight`, `treeDist`): weighted path distance
  $d_T(u, v)$ between vertices in a tree `T : SimpleGraph W` (`hT : T.IsTree`) along its unique
  simple path `hT.uniquePath u v`.
- **Pairwise compatibility graphs (`IsPCGOf`, `IsPCG`) and $k$-interval-PCGs
  (`IsMultiIntervalPCGOf`, `IsMultiIntervalPCG`)** (`13664-ARX.tex:52-55, 70-92`): equivalence
  between `IsPCG` and `IsMultiIntervalPCG 1`, monotonicity `IsMultiIntervalPCG k G →
  IsMultiIntervalPCG (k + 1) G`, and invariance under graph isomorphisms `G ≃g H`.
- **Universal and almost universal vertices** (`SimpleGraph.IsUniversal`, `IsAlmostUniversal`,
  `13664-ARX.tex:134-135`) and **full binary trees** (`IsFullBinaryTreeWithRoot`,
  `IsFullBinaryTree`, `IsUnrootedFullBinaryTree`, `13664-ARX.tex:218-221`).
- **The seven 8-node non-PCG graphs $G_1, \dots, G_7$** (`G1`, `G2`, `G3`, `G4`, `G5`, `G6`, `G7`,
  `nonPCGGraph : Fin 7 → SimpleGraph (Fin 8)`, Figure 1, `13664-ARX.tex:94-103, 118, 160, 199`),
  together with verification that node 4 (`3 : Fin 8`) is universal in $G_6$ and $G_7$, and node 1
  (`0 : Fin 8`) is almost universal (with unique non-neighbor node 8, `7 : Fin 8`) in $G_4$.

## Main declarations

- `Papers.arxiv_2202_13844.walkWeight`, `Papers.arxiv_2202_13844.treeDist`
- `Papers.arxiv_2202_13844.IsMultiIntervalPCGOf`, `Papers.arxiv_2202_13844.IsMultiIntervalPCG`
- `Papers.arxiv_2202_13844.IsPCGOf`, `Papers.arxiv_2202_13844.IsPCG`
- `Papers.arxiv_2202_13844.isMultiIntervalPCG_one_iff_isPCG`,
  `Papers.arxiv_2202_13844.isMultiIntervalPCG_iff_exists_ordConnected`,
  `Papers.arxiv_2202_13844.isPCG_iff_exists_ordConnected`
- `Papers.arxiv_2202_13844.IsMultiIntervalPCG.mono_succ`,
  `Papers.arxiv_2202_13844.IsPCG.isMultiIntervalPCG_two`
- `Papers.arxiv_2202_13844.IsAlmostUniversal`
- `Papers.arxiv_2202_13844.IsFullBinaryTreeWithRoot`,
  `Papers.arxiv_2202_13844.IsFullBinaryTree`,
  `Papers.arxiv_2202_13844.IsUnrootedFullBinaryTree`
- `Papers.arxiv_2202_13844.G1` .. `Papers.arxiv_2202_13844.G7`,
  `Papers.arxiv_2202_13844.nonPCGGraph`
-/

public section

namespace Papers.arxiv_2202_13844

open SimpleGraph

/-! ### 1. Edge-Weighted Walks and Tree Distances -/

section TreeDistance

variable {W : Type*} {T : SimpleGraph W}

/-- Total weight of a walk `p : T.Walk u v` under an edge-weight function `w : Sym2 W → ℝ`,
defined as the sum of `w e` over the edges `e ∈ p.edges`. -/
def walkWeight (w : Sym2 W → ℝ) {u v : W} (p : T.Walk u v) : ℝ :=
  (p.edges.map w).sum

lemma walkWeight_def (w : Sym2 W → ℝ) {u v : W} (p : T.Walk u v) :
    walkWeight w p = (p.edges.map w).sum := by rfl

@[simp]
lemma walkWeight_nil (w : Sym2 W → ℝ) (u : W) :
    walkWeight w (.nil : T.Walk u u) = 0 := by rfl

@[simp]
lemma walkWeight_cons (w : Sym2 W → ℝ) {u v z : W} (h : T.Adj u v) (p : T.Walk v z) :
    walkWeight w (.cons h p) = w s(u, v) + walkWeight w p := by
  simp [walkWeight]

@[simp]
lemma walkWeight_append (w : Sym2 W → ℝ) {u v z : W} (p : T.Walk u v) (q : T.Walk v z) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  simp [walkWeight, Walk.edges_append]

@[simp]
lemma walkWeight_reverse (w : Sym2 W → ℝ) {u v : W} (p : T.Walk u v) :
    walkWeight w p.reverse = walkWeight w p := by
  simp [walkWeight, Walk.edges_reverse, List.map_reverse, List.sum_reverse]

@[simp]
lemma walkWeight_copy (w : Sym2 W → ℝ) {u v u' v' : W} (p : T.Walk u v)
    (hu : u = u') (hv : v = v') :
    walkWeight w (p.copy hu hv) = walkWeight w p := by
  subst hu; subst hv; rfl

/-- If every edge weight is non-negative, every walk has non-negative weight. -/
lemma walkWeight_nonneg {w : Sym2 W → ℝ} (hw : ∀ e, 0 ≤ w e) {u v : W} (p : T.Walk u v) :
    0 ≤ walkWeight w p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkWeight_cons]
    exact add_nonneg (hw _) ih

/-- Weighted distance $d_T(u, v)$ between vertices `u` and `v` in an edge-weighted tree `(T, w)`
(`hT : T.IsTree`), defined as the sum of edge weights along the unique simple path
`hT.uniquePath u v` (`13664-ARX.tex:74`). -/
noncomputable def treeDist (hT : T.IsTree) (w : Sym2 W → ℝ) (u v : W) : ℝ :=
  walkWeight w (hT.uniquePath u v)

lemma treeDist_def (hT : T.IsTree) (w : Sym2 W → ℝ) (u v : W) :
    treeDist hT w u v = walkWeight w (hT.uniquePath u v) := by rfl

/-- Any simple path `p : T.Walk u v` (`hp : p.IsPath`) in a tree `T` realizes
`treeDist hT w u v`. -/
theorem treeDist_eq_walkWeight_of_isPath (hT : T.IsTree) (w : Sym2 W → ℝ)
    {u v : W} {p : T.Walk u v} (hp : p.IsPath) :
    treeDist hT w u v = walkWeight w p := by
  rw [treeDist_def, ← hT.uniquePath_eq_of_isPath hp]

@[simp]
theorem treeDist_self (hT : T.IsTree) (w : Sym2 W → ℝ) (u : W) :
    treeDist hT w u u = 0 := by
  simp [treeDist_def]

/-- Weighted tree distance `treeDist` is symmetric: `treeDist hT w u v = treeDist hT w v u`. -/
theorem treeDist_comm (hT : T.IsTree) (w : Sym2 W → ℝ) (u v : W) :
    treeDist hT w u v = treeDist hT w v u := by
  rw [treeDist_def, ← hT.uniquePath_reverse v u, walkWeight_reverse, ← treeDist_def]

/-- Weighted tree distance `treeDist` is non-negative when every edge weight is non-negative. -/
theorem treeDist_nonneg (hT : T.IsTree) {w : Sym2 W → ℝ} (hw : ∀ e, 0 ≤ w e) (u v : W) :
    0 ≤ treeDist hT w u v :=
  walkWeight_nonneg hw _

@[simp]
theorem treeDist_of_adj (hT : T.IsTree) (w : Sym2 W → ℝ) {u v : W} (h : T.Adj u v) :
    treeDist hT w u v = w s(u, v) := by
  have hp : (Walk.cons h .nil).IsPath := Walk.IsPath.cons .nil (by simp [T.ne_of_adj h])
  rw [treeDist_eq_walkWeight_of_isPath hT w hp]
  simp

/-- If `z` lies on the unique path between `u` and `v` in `T`, then weighted distances add along
`z`: $d_T(u, z) + d_T(z, v) = d_T(u, v)$. -/
theorem treeDist_add_of_mem_support (hT : T.IsTree) (w : Sym2 W → ℝ) {u z v : W}
    (hz : z ∈ (hT.uniquePath u v).support) :
    treeDist hT w u z + treeDist hT w z v = treeDist hT w u v := by
  rw [treeDist_def, treeDist_def, treeDist_def, ← walkWeight_append,
    hT.uniquePath_append_of_mem_support hz]

/-- If the unique path from `u` to `z` and the unique path from `z` to `v` share no vertices other
than `z` (`(hT.uniquePath u z).append (hT.uniquePath z v)` is a path), then `z` lies on the unique
path from `u` to `v` and $d_T(u, v) = d_T(u, z) + d_T(z, v)$. -/
theorem treeDist_eq_add_of_append_isPath (hT : T.IsTree) (w : Sym2 W → ℝ) {u z v : W}
    (hp : ((hT.uniquePath u z).append (hT.uniquePath z v)).IsPath) :
    treeDist hT w u v = treeDist hT w u z + treeDist hT w z v := by
  rw [treeDist_eq_walkWeight_of_isPath hT w hp, walkWeight_append, ← treeDist_def, ← treeDist_def]

end TreeDistance

/-! ### 2. Multi-Interval PCGs and Pairwise Compatibility Graphs -/

section MultiIntervalPCG

/-- `IsMultiIntervalPCGOf k G hT w a b σ` states that the graph `G` on `V` is the
`k`-interval pairwise compatibility graph of the finite edge-weighted tree `(T, w)` (`hT : T.IsTree`
on a nontrivial finite vertex type `W`) with respect to the `k` pairwise disjoint closed intervals
`[a i, b i] ⊆ [0, ∞)` (`i : Fin k`) and the leaf bijection `σ : V ≃ T.leafSet`
(`13664-ARX.tex:52-55, 85-88`). -/
def IsMultiIntervalPCGOf {V W : Type*} (k : ℕ) (G : SimpleGraph V)
    {T : SimpleGraph W} (hT : T.IsTree) (w : Sym2 W → ℝ) (a b : Fin k → ℝ)
    (σ : V ≃ T.leafSet) : Prop :=
  Nontrivial W ∧
  (∀ e : Sym2 W, 0 ≤ w e) ∧
  (∀ i : Fin k, 0 ≤ a i ∧ a i ≤ b i) ∧
  Pairwise (fun i j : Fin k ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) ∧
  ∀ ⦃u v : V⦄, u ≠ v →
    (G.Adj u v ↔ ∃ i : Fin k, treeDist hT w (σ u).1 (σ v).1 ∈ Set.Icc (a i) (b i))

lemma isMultiIntervalPCGOf_def {V W : Type*} (k : ℕ) (G : SimpleGraph V)
    {T : SimpleGraph W} (hT : T.IsTree) (w : Sym2 W → ℝ) (a b : Fin k → ℝ)
    (σ : V ≃ T.leafSet) :
    IsMultiIntervalPCGOf k G hT w a b σ =
      (Nontrivial W ∧
      (∀ e : Sym2 W, 0 ≤ w e) ∧
      (∀ i : Fin k, 0 ≤ a i ∧ a i ≤ b i) ∧
      Pairwise (fun i j : Fin k ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) ∧
      ∀ ⦃u v : V⦄, u ≠ v →
        (G.Adj u v ↔ ∃ i : Fin k, treeDist hT w (σ u).1 (σ v).1 ∈ Set.Icc (a i) (b i))) := by rfl

@[simp, grind =]
lemma isMultiIntervalPCGOf_iff {V W : Type*} {k : ℕ} {G : SimpleGraph V}
    {T : SimpleGraph W} {hT : T.IsTree} {w : Sym2 W → ℝ} {a b : Fin k → ℝ}
    {σ : V ≃ T.leafSet} :
    IsMultiIntervalPCGOf k G hT w a b σ ↔
      Nontrivial W ∧
      (∀ e : Sym2 W, 0 ≤ w e) ∧
      (∀ i : Fin k, 0 ≤ a i ∧ a i ≤ b i) ∧
      Pairwise (fun i j : Fin k ↦ Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) ∧
      ∀ ⦃u v : V⦄, u ≠ v →
        (G.Adj u v ↔ ∃ i : Fin k, treeDist hT w (σ u).1 (σ v).1 ∈ Set.Icc (a i) (b i)) := by rfl

/-- A graph `G` is a `k`-interval pairwise compatibility graph (`k`-interval-PCG, written
`\Int{k}` in `13664-ARX.tex:7, 55, 88`) if there exist a finite tree `T` with non-negative real
edge weights, `k` pairwise disjoint closed intervals `[a i, b i]` of `[0, ∞)`, and a bijection
`σ : V ≃ T.leafSet` such that two distinct vertices of `G` are adjacent if and only if the
weighted distance between their associated leaves in `T` lies in one of the `k` intervals. -/
def IsMultiIntervalPCG {V : Type*} (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree)
    (w : Sym2 W → ℝ) (a b : Fin k → ℝ) (σ : V ≃ T.leafSet),
    IsMultiIntervalPCGOf k G hT w a b σ

lemma isMultiIntervalPCG_def {V : Type*} (k : ℕ) (G : SimpleGraph V) :
    IsMultiIntervalPCG k G =
      ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree)
        (w : Sym2 W → ℝ) (a b : Fin k → ℝ) (σ : V ≃ T.leafSet),
        IsMultiIntervalPCGOf k G hT w a b σ := by rfl

@[simp, grind =]
lemma isMultiIntervalPCG_iff {V : Type*} {k : ℕ} {G : SimpleGraph V} :
    IsMultiIntervalPCG k G ↔
      ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree)
        (w : Sym2 W → ℝ) (a b : Fin k → ℝ) (σ : V ≃ T.leafSet),
        IsMultiIntervalPCGOf k G hT w a b σ := by rfl

/-- `IsPCGOf G hT w dMin dMax σ` states that `G` is the pairwise compatibility graph of `(T, w)`
for the interval `[dMin, dMax] ⊆ [0, ∞)` under the leaf bijection `σ : V ≃ T.leafSet`
(`G = PCG(T, I)` in `13664-ARX.tex:70-77`). -/
def IsPCGOf {V W : Type*} (G : SimpleGraph V)
    {T : SimpleGraph W} (hT : T.IsTree) (w : Sym2 W → ℝ) (dMin dMax : ℝ)
    (σ : V ≃ T.leafSet) : Prop :=
  Nontrivial W ∧
  (∀ e : Sym2 W, 0 ≤ w e) ∧
  0 ≤ dMin ∧ dMin ≤ dMax ∧
  ∀ ⦃u v : V⦄, u ≠ v →
    (G.Adj u v ↔ treeDist hT w (σ u).1 (σ v).1 ∈ Set.Icc dMin dMax)

lemma isPCGOf_def {V W : Type*} (G : SimpleGraph V)
    {T : SimpleGraph W} (hT : T.IsTree) (w : Sym2 W → ℝ) (dMin dMax : ℝ)
    (σ : V ≃ T.leafSet) :
    IsPCGOf G hT w dMin dMax σ =
      (Nontrivial W ∧
      (∀ e : Sym2 W, 0 ≤ w e) ∧
      0 ≤ dMin ∧ dMin ≤ dMax ∧
      ∀ ⦃u v : V⦄, u ≠ v →
        (G.Adj u v ↔ treeDist hT w (σ u).1 (σ v).1 ∈ Set.Icc dMin dMax)) := by rfl

@[simp, grind =]
lemma isPCGOf_iff {V W : Type*} {G : SimpleGraph V}
    {T : SimpleGraph W} {hT : T.IsTree} {w : Sym2 W → ℝ} {dMin dMax : ℝ}
    {σ : V ≃ T.leafSet} :
    IsPCGOf G hT w dMin dMax σ ↔
      Nontrivial W ∧
      (∀ e : Sym2 W, 0 ≤ w e) ∧
      0 ≤ dMin ∧ dMin ≤ dMax ∧
      ∀ ⦃u v : V⦄, u ≠ v →
        (G.Adj u v ↔ treeDist hT w (σ u).1 (σ v).1 ∈ Set.Icc dMin dMax) := by rfl

/-- A graph `G` is a **pairwise compatibility graph** (`PCG`, `13664-ARX.tex:70-77`) if there
exist a finite edge-weighted tree `(T, w)` with non-negative real weights, an interval
`[dMin, dMax] ⊆ [0, ∞)`, and a leaf bijection `σ : V ≃ T.leafSet` satisfying
`IsPCGOf G hT w dMin dMax σ`. -/
def IsPCG {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree)
    (w : Sym2 W → ℝ) (dMin dMax : ℝ) (σ : V ≃ T.leafSet),
    IsPCGOf G hT w dMin dMax σ

lemma isPCG_def {V : Type*} (G : SimpleGraph V) :
    IsPCG G =
      ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree)
        (w : Sym2 W → ℝ) (dMin dMax : ℝ) (σ : V ≃ T.leafSet),
        IsPCGOf G hT w dMin dMax σ := by rfl

@[simp, grind =]
lemma isPCG_iff {V : Type*} {G : SimpleGraph V} :
    IsPCG G ↔
      ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree)
        (w : Sym2 W → ℝ) (dMin dMax : ℝ) (σ : V ≃ T.leafSet),
        IsPCGOf G hT w dMin dMax σ := by rfl

/-- When $k = 1$, the $1$-interval-PCG class coincides with the PCG class
(`13664-ARX.tex:90`). -/
theorem isMultiIntervalPCG_one_iff_isPCG {V : Type*} (G : SimpleGraph V) :
    IsMultiIntervalPCG 1 G ↔ IsPCG G := by
  constructor
  · rintro ⟨W, hFW, T, hT, w, a, b, σ, hnt, hw, hab, _, hadj⟩
    refine ⟨W, hFW, T, hT, w, a 0, b 0, σ, hnt, hw, (hab 0).1, (hab 0).2, fun u v huv ↦ ?_⟩
    rw [hadj huv]
    exact ⟨fun ⟨i, hi⟩ ↦ by simpa [Subsingleton.elim i 0] using hi, fun h0 ↦ ⟨0, h0⟩⟩
  · rintro ⟨W, hFW, T, hT, w, dMin, dMax, σ, hnt, hw, hmin, hmax, hadj⟩
    refine ⟨W, hFW, T, hT, w, fun _ ↦ dMin, fun _ ↦ dMax, σ, hnt, hw,
      fun _ ↦ ⟨hmin, hmax⟩, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun u v huv ↦ ?_⟩
    rw [hadj huv]
    exact ⟨fun h0 ↦ ⟨0, h0⟩, fun ⟨_, hi⟩ ↦ hi⟩

/-- Graph isomorphisms preserve `IsMultiIntervalPCGOf`. -/
theorem isMultiIntervalPCGOf_iff_of_iso {V₁ V₂ W : Type*} {k : ℕ}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {T : SimpleGraph W} {hT : T.IsTree} {w : Sym2 W → ℝ} {a b : Fin k → ℝ}
    {σ : V₂ ≃ T.leafSet} :
    IsMultiIntervalPCGOf k G₁ hT w a b (e.toEquiv.trans σ) ↔
      IsMultiIntervalPCGOf k G₂ hT w a b σ := by
  rw [isMultiIntervalPCGOf_iff, isMultiIntervalPCGOf_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · have h' := h (e.symm.injective.ne huv)
    rw [← e.symm.map_adj_iff]
    simpa [e.apply_symm_apply] using h'
  · rw [← e.map_adj_iff]
    exact h (e.injective.ne huv)

/-- Graph isomorphisms preserve `IsMultiIntervalPCG k`. -/
theorem isMultiIntervalPCG_iff_of_iso {V₁ V₂ : Type*} {k : ℕ}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    IsMultiIntervalPCG k G₁ ↔ IsMultiIntervalPCG k G₂ := by
  constructor
  · rintro ⟨W, hFW, T, hT, w, a, b, σ, h⟩
    refine ⟨W, hFW, T, hT, w, a, b, e.symm.toEquiv.trans σ, ?_⟩
    have heq : e.toEquiv.trans (e.symm.toEquiv.trans σ) = σ := by
      ext x; simp
    exact (isMultiIntervalPCGOf_iff_of_iso e).mp (heq.symm ▸ h)
  · rintro ⟨W, hFW, T, hT, w, a, b, σ, h⟩
    exact ⟨W, hFW, T, hT, w, a, b, e.toEquiv.trans σ,
      (isMultiIntervalPCGOf_iff_of_iso e).mpr h⟩

/-- Graph isomorphisms preserve `IsPCG`. -/
theorem isPCG_iff_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : IsPCG G₁ ↔ IsPCG G₂ := by
  rw [← isMultiIntervalPCG_one_iff_isPCG, ← isMultiIntervalPCG_one_iff_isPCG,
    isMultiIntervalPCG_iff_of_iso e]

/-- Every $k$-interval-PCG is a $(k+1)$-interval-PCG (`13664-ARX.tex:91, 109`), obtained by
appending an unused interval strictly above all pairwise leaf distances and existing intervals. -/
theorem IsMultiIntervalPCG.mono_succ {V : Type*} {k : ℕ} {G : SimpleGraph V}
    (hG : IsMultiIntervalPCG k G) : IsMultiIntervalPCG (k + 1) G := by
  classical
  rcases hG with ⟨W, hFW, T, hT, w, a, b, σ, hnt, hw, hab, hdisj, hadj⟩
  let M_dist : ℝ := ∑ x : W, ∑ y : W, treeDist hT w x y
  let M_int : ℝ := ∑ i : Fin k, b i
  let P : ℝ := M_dist + M_int + 1
  have hM_dist_nonneg : 0 ≤ M_dist :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ treeDist_nonneg hT hw x y
  have hM_int_nonneg : 0 ≤ M_int :=
    Finset.sum_nonneg fun i _ ↦ (hab i).1.trans (hab i).2
  have hdist_le : ∀ x y : W, treeDist hT w x y ≤ M_dist := fun x y ↦ by
    have h1 : treeDist hT w x y ≤ ∑ z : W, treeDist hT w x z :=
      Finset.single_le_sum (fun z _ ↦ treeDist_nonneg hT hw x z) (Finset.mem_univ y)
    have h2 : ∑ z : W, treeDist hT w x z ≤ M_dist :=
      Finset.single_le_sum
        (fun u _ ↦ Finset.sum_nonneg fun z _ ↦ treeDist_nonneg hT hw u z) (Finset.mem_univ x)
    exact h1.trans h2
  have hb_le : ∀ i : Fin k, b i ≤ M_int := fun i ↦
    Finset.single_le_sum (fun j _ ↦ (hab j).1.trans (hab j).2) (Finset.mem_univ i)
  let a' : Fin (k + 1) → ℝ := Fin.snoc a P
  let b' : Fin (k + 1) → ℝ := Fin.snoc b P
  refine ⟨W, hFW, T, hT, w, a', b', σ, hnt, hw, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [a', b', Fin.snoc_last]
      exact ⟨by linarith, le_rfl⟩
    · simp only [a', b', Fin.snoc_castSucc]
      exact hab j
  · intro i j
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · refine Fin.lastCases (fun hij ↦ (hij rfl).elim) (fun j₀ _ ↦ ?_) j
      simp only [a', b', Fin.snoc_last, Fin.snoc_castSucc]
      rw [Set.disjoint_iff]
      rintro x ⟨⟨hPx, _⟩, ⟨_, hxb⟩⟩
      have := hb_le j₀
      linarith
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j₀ hij ↦ ?_) j
      · simp only [a', b', Fin.snoc_last, Fin.snoc_castSucc]
        rw [Set.disjoint_iff]
        rintro x ⟨⟨_, hxb⟩, ⟨hPx, _⟩⟩
        have := hb_le i₀
        linarith
      · simp only [a', b', Fin.snoc_castSucc]
        exact hdisj (fun h ↦ hij (congrArg Fin.castSucc h))
  · intro u v huv
    rw [hadj huv]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.castSucc, by simpa [a', b', Fin.snoc_castSucc] using hi⟩
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · intro hi
        simp only [a', b', Fin.snoc_last, Set.mem_Icc] at hi
        have hd := hdist_le (σ u).1 (σ v).1
        linarith
      · intro hi
        exact ⟨j, by simpa [a', b', Fin.snoc_castSucc] using hi⟩

/-- Every PCG is a $2$-interval-PCG (`13664-ARX.tex:91, 109`). -/
theorem IsPCG.isMultiIntervalPCG_two {V : Type*} {G : SimpleGraph V} (hG : IsPCG G) :
    IsMultiIntervalPCG 2 G :=
  ((isMultiIntervalPCG_one_iff_isPCG G).mpr hG).mono_succ

/-- Equivalence between `IsMultiIntervalPCG k G` (using closed intervals `[a i, b i] ⊆ [0, ∞)`)
and the definition using arbitrary pairwise disjoint `Set.OrdConnected` intervals of `[0, ∞)`
(`13664-ARX.tex:52-55, 85-88`). -/
theorem isMultiIntervalPCG_iff_exists_ordConnected {V : Type*} (k : ℕ) (G : SimpleGraph V) :
    IsMultiIntervalPCG k G ↔
      ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree)
        (w : Sym2 W → ℝ) (J : Fin k → Set ℝ) (σ : V ≃ T.leafSet),
        Nontrivial W ∧
        (∀ e : Sym2 W, 0 ≤ w e) ∧
        (∀ i : Fin k, (J i).OrdConnected ∧ J i ⊆ Set.Ici 0) ∧
        Pairwise (fun i j : Fin k ↦ Disjoint (J i) (J j)) ∧
        ∀ ⦃u v : V⦄, u ≠ v →
          (G.Adj u v ↔ ∃ i : Fin k, treeDist hT w (σ u).1 (σ v).1 ∈ J i) := by
  classical
  constructor
  · rintro ⟨W, hFW, T, hT, w, a, b, σ, h⟩
    rw [isMultiIntervalPCGOf_iff] at h
    rcases h with ⟨hnt, hw, hab, hdisj, hadj⟩
    refine ⟨W, hFW, T, hT, w, fun i ↦ Set.Icc (a i) (b i), σ, hnt, hw, ?_, hdisj, hadj⟩
    exact fun i ↦ ⟨Set.ordConnected_Icc, fun x hx ↦ (hab i).1.trans hx.1⟩
  · rintro ⟨W, hFW, T, hT, w, J, σ, hnt, hw, hJ, hdisj, hadj⟩
    let _ : Fintype V := Fintype.ofEquiv T.leafSet σ.symm
    let pairs : Finset (V × V) := Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2)
    let M : ℝ := ∑ p : V × V, treeDist hT w (σ p.1).1 (σ p.2).1
    have hM_nonneg : 0 ≤ M :=
      Finset.sum_nonneg fun p _ ↦ treeDist_nonneg hT hw (σ p.1).1 (σ p.2).1
    have hd_le_M : ∀ u v : V, treeDist hT w (σ u).1 (σ v).1 ≤ M := fun u v ↦
      Finset.single_le_sum (fun p _ ↦ treeDist_nonneg hT hw (σ p.1).1 (σ p.2).1)
        (Finset.mem_univ (u, v))
    let S : Fin k → Finset ℝ := fun i ↦
      (pairs.filter (fun p ↦ treeDist hT w (σ p.1).1 (σ p.2).1 ∈ J i)).image
        (fun p ↦ treeDist hT w (σ p.1).1 (σ p.2).1)
    have hS_sub_J : ∀ (i : Fin k) {x : ℝ}, x ∈ S i → x ∈ J i := by
      intro i x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2
    have hS_le_M : ∀ (i : Fin k) {x : ℝ}, x ∈ S i → x ≤ M := by
      intro i x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨p, _, rfl⟩
      exact hd_le_M p.1 p.2
    let a : Fin k → ℝ := fun i ↦
      if h : (S i).Nonempty then (S i).min' h else M + 1 + (i : ℝ)
    let b : Fin k → ℝ := fun i ↦
      if h : (S i).Nonempty then (S i).max' h else M + 1 + (i : ℝ)
    have hIcc_sub_J : ∀ {i : Fin k} (h : (S i).Nonempty), Set.Icc (a i) (b i) ⊆ J i := by
      intro i h x hx
      have ha_mem : a i ∈ J i := by
        simpa [a, h] using hS_sub_J i ((S i).min'_mem h)
      have hb_mem : b i ∈ J i := by
        simpa [b, h] using hS_sub_J i ((S i).max'_mem h)
      exact (hJ i).1.out ha_mem hb_mem hx
    have hb_le_M : ∀ {i : Fin k} (h : (S i).Nonempty), b i ≤ M := by
      intro i h
      simpa [b, h] using hS_le_M i ((S i).max'_mem h)
    refine ⟨W, hFW, T, hT, w, a, b, σ, ?_⟩
    rw [isMultiIntervalPCGOf_iff]
    refine ⟨hnt, hw, ?_, ?_, fun u v huv ↦ ?_⟩
    · intro i
      by_cases h : (S i).Nonempty
      · have ha_mem : a i ∈ J i := by
          simpa [a, h] using hS_sub_J i ((S i).min'_mem h)
        have ha0 : 0 ≤ a i := (hJ i).2 ha_mem
        have hab' : a i ≤ b i := by
          simpa [a, b, h] using (S i).min'_le _ ((S i).max'_mem h)
        exact ⟨ha0, hab'⟩
      · simp only [a, b, dite_eq_right, h, not_false_eq_true, dite_eq_right]
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
        exact ⟨by linarith, le_rfl⟩
    · intro i j hij
      rw [Set.disjoint_iff]
      rintro x ⟨hxi, hxj⟩
      by_cases hi : (S i).Nonempty <;> by_cases hj : (S j).Nonempty
      · exact Set.disjoint_left.mp (hdisj hij) (hIcc_sub_J hi hxi) (hIcc_sub_J hj hxj)
      · simp only [a, b, dite_eq_right, hj, not_false_eq_true, Set.mem_Icc] at hxj
        have hx_le : x ≤ M := hxi.2.trans (hb_le_M hi)
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
        linarith
      · simp only [a, b, dite_eq_right, hi, not_false_eq_true, Set.mem_Icc] at hxi
        have hx_le : x ≤ M := hxj.2.trans (hb_le_M hj)
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
        linarith
      · simp only [a, b, dite_eq_right, hi, hj, not_false_eq_true, Set.mem_Icc] at hxi hxj
        have hcast : (i : ℝ) = (j : ℝ) := by linarith
        exact hij (Fin.ext (Nat.cast_injective hcast))
    · rw [hadj huv]
      constructor
      · rintro ⟨i, hi⟩
        have hmemS : treeDist hT w (σ u).1 (σ v).1 ∈ S i := by
          rw [Finset.mem_image]
          exact ⟨(u, v), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, hi⟩, rfl⟩
        have hne : (S i).Nonempty := ⟨_, hmemS⟩
        refine ⟨i, ?_⟩
        simp only [a, b, dite_eq_left, hne, Set.mem_Icc]
        exact ⟨(S i).min'_le _ hmemS, (S i).le_max' _ hmemS⟩
      · rintro ⟨i, hi⟩
        by_cases hne : (S i).Nonempty
        · exact ⟨i, hIcc_sub_J hne hi⟩
        · simp only [a, b, dite_eq_right, hne, not_false_eq_true, Set.mem_Icc] at hi
          have hle := hd_le_M u v
          have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
          linarith

/-- Equivalence between `IsPCG G` (using a closed interval `[dMin, dMax] ⊆ [0, ∞)`) and the
definition using an arbitrary `Set.OrdConnected` interval `I ⊆ [0, ∞)` (`13664-ARX.tex:70-77`). -/
theorem isPCG_iff_exists_ordConnected {V : Type*} (G : SimpleGraph V) :
    IsPCG G ↔
      ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree)
        (w : Sym2 W → ℝ) (I : Set ℝ) (σ : V ≃ T.leafSet),
        Nontrivial W ∧
        (∀ e : Sym2 W, 0 ≤ w e) ∧
        I.OrdConnected ∧ I ⊆ Set.Ici 0 ∧
        ∀ ⦃u v : V⦄, u ≠ v →
          (G.Adj u v ↔ treeDist hT w (σ u).1 (σ v).1 ∈ I) := by
  rw [← isMultiIntervalPCG_one_iff_isPCG, isMultiIntervalPCG_iff_exists_ordConnected]
  constructor
  · rintro ⟨W, hFW, T, hT, w, J, σ, hnt, hw, hJ, _, hadj⟩
    refine ⟨W, hFW, T, hT, w, J 0, σ, hnt, hw, (hJ 0).1, (hJ 0).2, fun u v huv ↦ ?_⟩
    rw [hadj huv]
    exact ⟨fun ⟨i, hi⟩ ↦ by simpa [Subsingleton.elim i 0] using hi, fun h0 ↦ ⟨0, h0⟩⟩
  · rintro ⟨W, hFW, T, hT, w, I, σ, hnt, hw, hI, hI0, hadj⟩
    refine ⟨W, hFW, T, hT, w, fun _ ↦ I, σ, hnt, hw, fun _ ↦ ⟨hI, hI0⟩,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun u v huv ↦ ?_⟩
    rw [hadj huv]
    exact ⟨fun h0 ↦ ⟨0, h0⟩, fun ⟨_, hi⟩ ↦ hi⟩

end MultiIntervalPCG

/-! ### 3. Almost Universal Vertices and Full Binary Trees -/

section AlmostUniversalAndFullBinary

/-- A node `u` is **almost universal** for `G` if it is adjacent to all the nodes in `G` except
exactly one node `v ≠ u` (`13664-ARX.tex:134-135`). -/
def IsAlmostUniversal {V : Type*} (G : SimpleGraph V) (u : V) : Prop :=
  ∃! v : V, v ≠ u ∧ ¬ G.Adj u v

lemma isAlmostUniversal_def {V : Type*} (G : SimpleGraph V) (u : V) :
    IsAlmostUniversal G u = (∃! v : V, v ≠ u ∧ ¬ G.Adj u v) := by rfl

@[simp, grind =]
lemma isAlmostUniversal_iff {V : Type*} {G : SimpleGraph V} {u : V} :
    IsAlmostUniversal G u ↔ ∃! v : V, v ≠ u ∧ ¬ G.Adj u v := by rfl

/-- Explicit unpacking of `IsAlmostUniversal G u`: there exists a non-neighbor `v ≠ u` of `u` such
that every vertex `w ∉ {u, v}` is adjacent to `u`. -/
theorem isAlmostUniversal_iff_exists {V : Type*} {G : SimpleGraph V} {u : V} :
    IsAlmostUniversal G u ↔
      ∃ v : V, v ≠ u ∧ ¬ G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → G.Adj u w := by
  constructor
  · rintro ⟨v, ⟨hvu, hnad⟩, huniq⟩
    refine ⟨v, hvu, hnad, fun w hwu hwv ↦ ?_⟩
    by_contra hnw
    exact hwv (huniq w ⟨hwu, hnw⟩)
  · rintro ⟨v, hvu, hnad, hall⟩
    refine ⟨v, ⟨hvu, hnad⟩, fun w ⟨hwu, hnw⟩ ↦ ?_⟩
    by_contra hwv
    exact hnw (hall w hwu hwv)

/-- A tree `T` is a **full binary tree with root `r`** (`13664-ARX.tex:218`) if `T` is a
tree, the root `r` is an internal vertex of degree `2`, and every other internal (non-leaf)
vertex `v ≠ r` has degree `3`. -/
def IsFullBinaryTreeWithRoot {W : Type*} (T : SimpleGraph W) (r : W) : Prop :=
  T.IsTree ∧ (T.neighborSet r).ncard = 2 ∧
    ∀ v : W, ¬ T.IsLeaf v → v ≠ r → (T.neighborSet v).ncard = 3

lemma isFullBinaryTreeWithRoot_def {W : Type*} (T : SimpleGraph W) (r : W) :
    IsFullBinaryTreeWithRoot T r =
      (T.IsTree ∧ (T.neighborSet r).ncard = 2 ∧
        ∀ v : W, ¬ T.IsLeaf v → v ≠ r → (T.neighborSet v).ncard = 3) := by rfl

@[simp, grind =]
lemma isFullBinaryTreeWithRoot_iff {W : Type*} {T : SimpleGraph W} {r : W} :
    IsFullBinaryTreeWithRoot T r ↔
      T.IsTree ∧ (T.neighborSet r).ncard = 2 ∧
        ∀ v : W, ¬ T.IsLeaf v → v ≠ r → (T.neighborSet v).ncard = 3 := by rfl

/-- A tree `T` is a **full binary tree** (`13664-ARX.tex:218`) if it admits a root `r` of
degree `2` such that every other internal (non-leaf) vertex `v ≠ r` has degree `3`. -/
def IsFullBinaryTree {W : Type*} (T : SimpleGraph W) : Prop :=
  ∃ r : W, IsFullBinaryTreeWithRoot T r

lemma isFullBinaryTree_def {W : Type*} (T : SimpleGraph W) :
    IsFullBinaryTree T = ∃ r : W, IsFullBinaryTreeWithRoot T r := by rfl

@[simp, grind =]
lemma isFullBinaryTree_iff {W : Type*} {T : SimpleGraph W} :
    IsFullBinaryTree T ↔ ∃ r : W, IsFullBinaryTreeWithRoot T r := by rfl

/-- An unrooted full binary tree (or special full binary tree in the sense of
`13664-ARX.tex:220-221`, such as the caterpillars of Figure 3 where electing any internal node as
root gives degree `3` at the root as well) is a tree in which every internal (non-leaf) vertex has
degree `3`. -/
def IsUnrootedFullBinaryTree {W : Type*} (T : SimpleGraph W) : Prop :=
  T.IsTree ∧ ∀ v : W, ¬ T.IsLeaf v → (T.neighborSet v).ncard = 3

lemma isUnrootedFullBinaryTree_def {W : Type*} (T : SimpleGraph W) :
    IsUnrootedFullBinaryTree T =
      (T.IsTree ∧ ∀ v : W, ¬ T.IsLeaf v → (T.neighborSet v).ncard = 3) := by rfl

@[simp, grind =]
lemma isUnrootedFullBinaryTree_iff {W : Type*} {T : SimpleGraph W} :
    IsUnrootedFullBinaryTree T ↔
      T.IsTree ∧ ∀ v : W, ¬ T.IsLeaf v → (T.neighborSet v).ncard = 3 := by rfl

end AlmostUniversalAndFullBinary

/-! ### 4. The Seven 8-Node Non-PCG Graphs $G_1, \dots, G_7$ (Figure 1) -/

section SevenNonPCGGraphs

/-- Helper building a `SimpleGraph (Fin 8)` from an explicit list of undirected 0-indexed edges
`(u, v)` (where `0..7 : Fin 8` correspond to nodes `1..8` in Figure 1 of `13664-ARX.tex:94-103`). -/
@[expose]
def graphOfEdgeList (edges : List (Fin 8 × Fin 8)) : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl := fun _ h ↦ h.1 rfl

@[simp]
lemma graphOfEdgeList_adj {edges : List (Fin 8 × Fin 8)} {u v : Fin 8} :
    (graphOfEdgeList edges).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges) := by rfl

/-- Decidability of adjacency for `graphOfEdgeList edges`. -/
instance instDecidableRelGraphOfEdgeListAdj (edges : List (Fin 8 × Fin 8)) :
    DecidableRel (graphOfEdgeList edges).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

/-- Edge list of $G_1$ (20 edges; nodes `1..8` in Figure 1 of `13664-ARX.tex:94-103` indexed as
`0..7 : Fin 8`). -/
@[expose]
def g1Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 3), (0, 4), (0, 5), (0, 7), (1, 2), (1, 4), (1, 5), (1, 6), (2, 3),
   (2, 5), (2, 6), (2, 7), (3, 4), (3, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)]

/-- Edge list of $G_2$ (16 edges; nodes `1..8` in Figure 1 of `13664-ARX.tex:94-103` indexed as
`0..7 : Fin 8`). -/
@[expose]
def g2Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 6), (0, 7), (1, 2), (1, 3), (1, 7), (2, 3),
   (2, 4), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)]

/-- Edge list of $G_3$ (16 edges; nodes `1..8` in Figure 1 of `13664-ARX.tex:94-103` indexed as
`0..7 : Fin 8`). -/
@[expose]
def g3Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (1, 5), (2, 3),
   (2, 6), (3, 6), (3, 7), (4, 5), (4, 6), (5, 6), (5, 7), (6, 7)]

/-- Edge list of $G_4$ (16 edges; nodes `1..8` in Figure 1 of `13664-ARX.tex:94-103` indexed as
`0..7 : Fin 8`). -/
@[expose]
def g4Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 6),
   (2, 3), (2, 7), (3, 4), (3, 7), (4, 5), (5, 6), (5, 7), (6, 7)]

/-- Edge list of $G_5$ (16 edges; nodes `1..8` in Figure 1 of `13664-ARX.tex:94-103` indexed as
`0..7 : Fin 8`). -/
@[expose]
def g5Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3),
   (2, 7), (3, 6), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

/-- Edge list of $G_6$ (16 edges; nodes `1..8` in Figure 1 of `13664-ARX.tex:94-103` indexed as
`0..7 : Fin 8`). -/
@[expose]
def g6Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 6), (2, 3),
   (2, 5), (3, 4), (3, 5), (3, 6), (3, 7), (4, 7), (5, 7), (6, 7)]

/-- Edge list of $G_7$ (17 edges; nodes `1..8` in Figure 1 of `13664-ARX.tex:94-103` indexed as
`0..7 : Fin 8`). -/
@[expose]
def g7Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 6), (2, 3),
   (2, 5), (3, 4), (3, 5), (3, 6), (3, 7), (4, 7), (5, 6), (5, 7), (6, 7)]

/-- The first 8-node non-PCG graph $G_1$ (Figure 1, `13664-ARX.tex:94-103, 118`). -/
abbrev G1 : SimpleGraph (Fin 8) := graphOfEdgeList g1Edges

/-- The second 8-node non-PCG graph $G_2$ (Figure 1, `13664-ARX.tex:94-103, 262`). -/
abbrev G2 : SimpleGraph (Fin 8) := graphOfEdgeList g2Edges

/-- The third 8-node non-PCG graph $G_3$ (Figure 1, `13664-ARX.tex:94-103, 262`). -/
abbrev G3 : SimpleGraph (Fin 8) := graphOfEdgeList g3Edges

/-- The fourth 8-node non-PCG graph $G_4$ (Figure 1, `13664-ARX.tex:94-103, 199-205`). -/
abbrev G4 : SimpleGraph (Fin 8) := graphOfEdgeList g4Edges

/-- The fifth 8-node non-PCG graph $G_5$ (Figure 1, `13664-ARX.tex:94-103, 262`). -/
abbrev G5 : SimpleGraph (Fin 8) := graphOfEdgeList g5Edges

/-- The sixth 8-node non-PCG graph $G_6$ (Figure 1, `13664-ARX.tex:94-103, 160-165`). -/
abbrev G6 : SimpleGraph (Fin 8) := graphOfEdgeList g6Edges

/-- The seventh 8-node non-PCG graph $G_7$ (Figure 1, `13664-ARX.tex:94-103, 160-165`). -/
abbrev G7 : SimpleGraph (Fin 8) := graphOfEdgeList g7Edges

/-- The family of seven 8-node non-PCG graphs $G_1, \dots, G_7$ depicted in Figure 1
(`13664-ARX.tex:94-103, 118`). -/
@[expose]
def nonPCGGraph : Fin 7 → SimpleGraph (Fin 8)
  | 0 => G1
  | 1 => G2
  | 2 => G3
  | 3 => G4
  | 4 => G5
  | 5 => G6
  | 6 => G7

/-- Edge counts of $G_1, \dots, G_7$ in Figure 1 (`13664-ARX.tex:94-103`). -/
theorem length_edges_nonPCGGraph :
    g1Edges.length = 20 ∧
    g2Edges.length = 16 ∧
    g3Edges.length = 16 ∧
    g4Edges.length = 16 ∧
    g5Edges.length = 16 ∧
    g6Edges.length = 16 ∧
    g7Edges.length = 17 := by
  decide

/-- Node 4 (`3 : Fin 8`) in graph $G_6$ of Figure 1 is a universal node
(`13664-ARX.tex:160`). -/
theorem isUniversal_G6_node4 : G6.IsUniversal (3 : Fin 8) := by
  intro w hw
  revert w hw
  decide

/-- Node 4 (`3 : Fin 8`) in graph $G_7$ of Figure 1 is a universal node
(`13664-ARX.tex:160`). -/
theorem isUniversal_G7_node4 : G7.IsUniversal (3 : Fin 8) := by
  intro w hw
  revert w hw
  decide

/-- Node 1 (`0 : Fin 8`) in graph $G_4$ of Figure 1 is an almost universal node, whose unique
non-neighbor is node 8 (`7 : Fin 8`) (`13664-ARX.tex:199`). -/
theorem isAlmostUniversal_G4_node1 : IsAlmostUniversal G4 (0 : Fin 8) := by
  refine ⟨7, by decide, ?_⟩
  intro v hv
  revert v hv
  decide

end SevenNonPCGGraphs

end Papers.arxiv_2202_13844
