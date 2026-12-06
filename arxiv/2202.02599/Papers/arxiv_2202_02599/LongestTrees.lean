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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2202_02599.Defs

/-!
# Longest Paths and Minimum-Length Central Paths in Trees

This module formalizes the tree results of Section 4.1 of Gómez and Gutiérrez, *Path eccentricity
of graphs* (`arXiv:2202.02599v1`), proving under standard Lean axioms that in every finite tree
every longest path and every central path contains all centers of the tree, the minimum-length
central path $P^*$ is unique up to reversal, $V(P^*) \subseteq V(P)$ holds for every longest path
$P$, and consequently every longest path of a finite tree is a central path.

## Main declarations

- **Minimum-length central paths**: `IsMinCentralPath`, `isMinCentralPath_def`,
  `isMinCentralPath_iff`, `exists_isMinCentralPath`, `iso_isMinCentralPath_iff`,
  `IsMinCentralPath.exists_notMem_dist_eq_walkEccent`.
- **Tree metric and projection**: `path_eq_of_isTree`, `length_eq_dist_of_isTree`,
  `mem_walkVertSet_iff_dist_add_dist`, `walkVertSet_subset_of_isTree`, `dist_trichotomy_on_path`,
  `dist_eq_of_dist_add_overlap`, `treePathProj`, `dist_eq_dist_treePathProj_add`,
  `exists_common_subpath_of_inter_nonempty`, `eq_or_reverse_of_walkVertSet_eq`.
- **Centers, uniqueness, and inclusion in longest paths**: `center_subset_longestPath_of_isTree`,
  `center_subset_centralPath_of_isTree`, `cockayne_minCentralPath_contains_center_and_unique`,
  `IsMinCentralPath.eq_of_isTree`, `minCentralPath_subset_longestPath_of_isTree`,
  `cor_longest_tree`, `isTree_claw`, `isMinCentralPath_claw_center`, `hasCentralLongestPaths_claw`.

## Source correspondence

- `longest.tex` lines 21–22 (Chartrand–Lesniak–Zhang): `center_subset_longestPath_of_isTree`.
- `longest.tex` lines 25–29 (Cockayne–Hedetniemi–Hedetniemi): `IsMinCentralPath`,
  `exists_isMinCentralPath`, `cockayne_minCentralPath_contains_center_and_unique`.
- `longest.tex` lines 34–74 (Theorem 7, $V(P^*) \subseteq V(P)$):
  `IsMinCentralPath.exists_notMem_dist_eq_walkEccent`,
  `minCentralPath_subset_longestPath_of_isTree`.
- `longest.tex` lines 78–80: `cor_longest_tree`.

## Formalization Notes

None in the material formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

private theorem dist_comm' {V : Type*} {G : SimpleGraph V} (x y : V) :
    G.dist x y = G.dist y x := G.dist_comm

/-! ### 1. Minimum-Length Central Paths and Endpoint Witnesses -/

section MinCentralPath

variable {V W : Type*}

/-- Reversing a central path yields a central path. -/
theorem IsCentralPath.reverse {G : SimpleGraph V} {u v : V} {P : G.Walk u v}
    (hP : IsCentralPath G P) : IsCentralPath G P.reverse :=
  isCentralPath_iff.mpr ⟨(isCentralPath_iff.mp hP).1.reverse,
    (walkEccent_reverse P).trans (isCentralPath_iff.mp hP).2⟩

/-- Reversal invariance of `IsCentralPath`. -/
theorem isCentralPath_reverse_iff {G : SimpleGraph V} {u v : V} (P : G.Walk u v) :
    IsCentralPath G P.reverse ↔ IsCentralPath G P :=
  ⟨fun h ↦ by simpa using h.reverse, IsCentralPath.reverse⟩

/-- Reversing a longest path yields a longest path. -/
theorem IsLongestPath.reverse {G : SimpleGraph V} {u v : V} {P : G.Walk u v}
    (hP : IsLongestPath G P) : IsLongestPath G P.reverse :=
  isLongestPath_iff.mpr ⟨(isLongestPath_iff.mp hP).1.reverse, fun u' v' Q hQ ↦
    ((isLongestPath_iff.mp hP).2 u' v' Q hQ).trans_eq (Walk.length_reverse P).symm⟩

/-- A walk `P` is a **minimum-length central path** of `G` if `P` is a central path of `G` and its
length is minimum among all central paths of `G`. -/
def IsMinCentralPath (G : SimpleGraph V) {u v : V} (P : G.Walk u v) : Prop :=
  IsCentralPath G P ∧ ∀ (u' v' : V) (Q : G.Walk u' v'), IsCentralPath G Q → P.length ≤ Q.length

/-- Definitional expansion of `IsMinCentralPath`. -/
theorem isMinCentralPath_def (G : SimpleGraph V) {u v : V} (P : G.Walk u v) :
    IsMinCentralPath G P = (IsCentralPath G P ∧
      ∀ (u' v' : V) (Q : G.Walk u' v'), IsCentralPath G Q → P.length ≤ Q.length) := rfl

/-- Logical characterization of `IsMinCentralPath`. -/
@[simp, grind =]
theorem isMinCentralPath_iff {G : SimpleGraph V} {u v : V} {P : G.Walk u v} :
    IsMinCentralPath G P ↔ IsCentralPath G P ∧
      ∀ (u' v' : V) (Q : G.Walk u' v'), IsCentralPath G Q → P.length ≤ Q.length := Iff.rfl

/-- Every nonempty graph admits a minimum-length central path. -/
theorem exists_isMinCentralPath [Nonempty V] (G : SimpleGraph V) :
    ∃ (u v : V) (P : G.Walk u v), IsMinCentralPath G P := by
  obtain ⟨u₀, v₀, P₀, hP₀⟩ := exists_isCentralPath G
  let S : Set ℕ := {L : ℕ | ∃ (u v : V) (P : G.Walk u v), IsCentralPath G P ∧ P.length = L}
  obtain ⟨u, v, P, hP, hlen⟩ := Nat.sInf_mem (s := S) ⟨P₀.length, u₀, v₀, P₀, hP₀, rfl⟩
  exact ⟨u, v, P, hP, fun u' v' Q hQ ↦ hlen ▸ Nat.sInf_le ⟨u', v', Q, hQ, rfl⟩⟩

/-- Reversing a minimum-length central path yields a minimum-length central path. -/
theorem IsMinCentralPath.reverse {G : SimpleGraph V} {u v : V} {P : G.Walk u v}
    (hP : IsMinCentralPath G P) : IsMinCentralPath G P.reverse :=
  ⟨hP.1.reverse, fun u' v' Q hQ ↦ (Walk.length_reverse P).trans_le (hP.2 u' v' Q hQ)⟩

/-- Reversal invariance of `IsMinCentralPath`. -/
theorem isMinCentralPath_reverse_iff {G : SimpleGraph V} {u v : V} (P : G.Walk u v) :
    IsMinCentralPath G P.reverse ↔ IsMinCentralPath G P :=
  ⟨fun h ↦ by simpa using h.reverse, IsMinCentralPath.reverse⟩

/-- Graph isomorphisms preserve minimum-length central paths. -/
theorem iso_isMinCentralPath_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {u v : V}
    {P : G.Walk u v} :
    IsMinCentralPath H (P.map e.toHom) ↔ IsMinCentralPath G P := by
  refine ⟨fun ⟨hC, hall⟩ ↦ ⟨(iso_isCentralPath_iff e).mp hC, fun u' v' Q hQ ↦ ?_⟩,
    fun ⟨hC, hall⟩ ↦ ⟨(iso_isCentralPath_iff e).mpr hC, fun u' v' Q hQ ↦ ?_⟩⟩
  · simpa using hall (e u') (e v') (Q.map e.toHom) ((iso_isCentralPath_iff e).mpr hQ)
  · simpa using hall (e.symm u') (e.symm v') (Q.map e.symm.toHom)
      ((iso_isCentralPath_iff e.symm).mpr hQ)

/-- In a finite connected graph, if the vertex set of a walk `P` is not all of `Set.univ`, then
`0 < walkEccent G P`. -/
theorem walkEccent_pos_of_walkVertSet_ne_univ [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {P : G.Walk u v} (hne : walkVertSet P ≠ Set.univ) :
    0 < walkEccent G P := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hne (Set.eq_univ_iff_forall.mpr fun w ↦ ?_)
  exact mem_walkVertSet.mpr ((walkEccent_eq_zero_iff_forall_mem_support hconn P).mp h0 w)

/-- Endpoint witness at the start vertex `u` of a nontrivial minimum-length central path `P` in a
finite connected graph: dropping `u` strictly increases walk eccentricity, yielding a vertex `a'`
whose unique closest vertex on `P` is `u` at exact distance `walkEccent G P`. -/
theorem IsMinCentralPath.exists_dist_eq_walkEccent_start [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} {P : G.Walk u v} (hP : IsMinCentralPath G P) (huv : u ≠ v) :
    ∃ a' : V, (0 < walkEccent G P → a' ∉ walkVertSet P) ∧
      G.dist u a' = walkEccent G P ∧
      ∀ b ∈ walkVertSet P, b ≠ u → walkEccent G P < G.dist b a' := by
  cases P with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj Q =>
    rcases isCentralPath_iff.mp hP.1 with ⟨hPpath, hPecc⟩
    have hQpath : Q.IsPath := ((Walk.cons_isPath_iff hadj Q).mp hPpath).1
    have hlt_ecc : walkEccent G (Walk.cons hadj Q) < walkEccent G Q := by
      by_contra! hle
      have hQeq := le_antisymm (hle.trans hPecc.le) (pathEccent_le_walkEccent hQpath)
      have hlen := hP.2 w v Q (isCentralPath_iff.mpr ⟨hQpath, hQeq⟩)
      simp only [Walk.length_cons] at hlen; omega
    obtain ⟨a', ha'⟩ := exists_distToSet_eq_walkEccent Q
    have ha'_gt : ∀ b ∈ walkVertSet (Walk.cons hadj Q), b ≠ u →
        walkEccent G (Walk.cons hadj Q) < G.dist b a' := by
      intro b hb hbu
      rw [walkVertSet_cons, Set.mem_insert_iff] at hb
      have hle := distToSet_le_of_mem (G := G) (u := a') (hb.resolve_left hbu)
      rw [dist_comm' a' b] at hle; omega
    have hu_eq : G.dist u a' = walkEccent G (Walk.cons hadj Q) := by
      apply le_antisymm
      · obtain ⟨x, hxP, hxdist⟩ :=
          exists_mem_dist_eq_distToSet (G := G) (walkVertSet_nonempty (Walk.cons hadj Q)) a'
        have hle := distToSet_le_walkEccent (Walk.cons hadj Q) a'
        by_cases hxu : x = u
        · rw [hxu, dist_comm' a' u] at hxdist; omega
        · have hgt := ha'_gt x hxP hxu
          rw [dist_comm' a' x] at hxdist; omega
      · have hwP : w ∈ walkVertSet (Walk.cons hadj Q) := by
          rw [walkVertSet_cons]
          exact Set.mem_insert_of_mem _ (mem_walkVertSet.mpr Q.start_mem_support)
        have hw_gt := ha'_gt w hwP hadj.ne.symm
        have htri : G.dist w a' ≤ G.dist w u + G.dist u a' := hconn.dist_triangle
        have hwu : G.dist w u = 1 := dist_eq_one_iff_adj.mpr hadj.symm
        omega
    refine ⟨a', fun hpos ha'P ↦ ?_, hu_eq, ha'_gt⟩
    by_cases ha'u : a' = u
    · subst ha'u; rw [SimpleGraph.dist_self] at hu_eq; omega
    · have hgt := ha'_gt a' ha'P ha'u
      rw [SimpleGraph.dist_self] at hgt; omega

/-- Start-endpoint witness with `a' ∉ walkVertSet P` when `0 < walkEccent G P`. -/
theorem IsMinCentralPath.exists_notMem_dist_eq_walkEccent_start [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} {P : G.Walk u v} (hP : IsMinCentralPath G P) (huv : u ≠ v)
    (hpos : 0 < walkEccent G P) :
    ∃ a' ∉ walkVertSet P, G.dist u a' = walkEccent G P ∧
      ∀ b ∈ walkVertSet P, b ≠ u → walkEccent G P < G.dist b a' := by
  obtain ⟨a', hnot, hdist, hgt⟩ := hP.exists_dist_eq_walkEccent_start hconn huv
  exact ⟨a', hnot hpos, hdist, hgt⟩

/-- Unified endpoint witness for either endpoint `a = u` or `a = v` of a nontrivial minimum-length
central path `P` with positive walk eccentricity in a finite connected graph. -/
theorem IsMinCentralPath.exists_notMem_dist_eq_walkEccent [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v a : V} {P : G.Walk u v} (hP : IsMinCentralPath G P) (huv : u ≠ v)
    (hpos : 0 < walkEccent G P) (ha : a = u ∨ a = v) :
    ∃ a' ∉ walkVertSet P, G.dist a a' = walkEccent G P ∧
      ∀ b ∈ walkVertSet P, b ≠ a → walkEccent G P < G.dist b a' := by
  rcases ha with rfl | rfl
  · exact hP.exists_notMem_dist_eq_walkEccent_start hconn huv hpos
  · obtain ⟨a', hnot, hdist, hgt⟩ := hP.reverse.exists_notMem_dist_eq_walkEccent_start hconn
      huv.symm (by rwa [walkEccent_reverse])
    simp only [walkVertSet_reverse, walkEccent_reverse] at hnot hdist hgt
    exact ⟨a', hnot, hdist, hgt⟩

end MinCentralPath

/-! ### 2. Tree Metric, Path Convexity, Common Subpaths, and Tree Projection -/

section TreeMetric

variable {V : Type*}

/-- In a tree, any two paths with the same start and end vertices are equal. -/
theorem path_eq_of_isTree {G : SimpleGraph V} (hT : G.IsTree) {x y : V} {P Q : G.Walk x y}
    (hP : P.IsPath) (hQ : Q.IsPath) : P = Q :=
  (hT.existsUnique_path x y).unique hP hQ

/-- In a tree, the length of the unique path between `x` and `y` equals `G.dist x y`. -/
theorem length_eq_dist_of_isTree {G : SimpleGraph V} (hT : G.IsTree) {x y : V} {P : G.Walk x y}
    (hP : P.IsPath) : P.length = G.dist x y := by
  obtain ⟨Q, hQpath, hQlen⟩ := hT.connected.exists_path_of_dist x y
  rw [path_eq_of_isTree hT hP hQpath, hQlen]

/-- In a tree, if two paths `P : a -- b` and `Q : b -- c` satisfy `G.dist a c = G.dist a b +
G.dist b c`, then their concatenation `P.append Q` is a path. -/
theorem isPath_append_of_dist_eq {G : SimpleGraph V} (hT : G.IsTree) {a b c : V}
    {P : G.Walk a b} {Q : G.Walk b c} (hP : P.IsPath) (hQ : Q.IsPath)
    (hd : G.dist a c = G.dist a b + G.dist b c) :
    (P.append Q).IsPath := by
  apply Walk.isPath_of_length_eq_dist
  rw [Walk.length_append, length_eq_dist_of_isTree hT hP, length_eq_dist_of_isTree hT hQ, hd]

/-- In a tree, a vertex `x` belongs to the vertex set of a path `P : u -- v` if and only if
`G.dist u x + G.dist x v = G.dist u v`. -/
theorem mem_walkVertSet_iff_dist_add_dist {G : SimpleGraph V} (hT : G.IsTree) {u v x : V}
    {P : G.Walk u v} (hP : P.IsPath) :
    x ∈ walkVertSet P ↔ G.dist u x + G.dist x v = G.dist u v := by
  classical
  constructor
  · intro hx
    rw [mem_walkVertSet] at hx
    have h₁ : (P.takeUntil x hx).IsPath := Walk.isPath_of_isSubwalk (P.isSubwalk_takeUntil hx) hP
    have h₂ : (P.dropUntil x hx).IsPath := Walk.isPath_of_isSubwalk (P.isSubwalk_dropUntil hx) hP
    have hspec := congrArg Walk.length (P.take_spec hx)
    rw [Walk.length_append, length_eq_dist_of_isTree hT h₁, length_eq_dist_of_isTree hT h₂,
      length_eq_dist_of_isTree hT hP] at hspec
    exact hspec
  · intro hd
    obtain ⟨Q₁, hQ₁path, _⟩ := hT.connected.exists_path_of_dist u x
    obtain ⟨Q₂, hQ₂path, _⟩ := hT.connected.exists_path_of_dist x v
    rw [path_eq_of_isTree hT hP (isPath_append_of_dist_eq hT hQ₁path hQ₂path hd.symm),
      walkVertSet_append]
    exact Set.mem_union_left _ (mem_walkVertSet.mpr Q₁.end_mem_support)

/-- Path convexity in a tree: if the endpoints `x, y` of a path `R` both lie on a path `P`, then
`R` is a subwalk of `P` or `P.reverse`. -/
theorem isSubwalk_or_reverse_of_mem_walkVertSet {G : SimpleGraph V} (hT : G.IsTree)
    {u v x y : V} {P : G.Walk u v} {R : G.Walk x y} (hP : P.IsPath) (hR : R.IsPath)
    (hx : x ∈ walkVertSet P) (hy : y ∈ walkVertSet P) :
    R.IsSubwalk P ∨ R.reverse.IsSubwalk P := by
  classical
  rw [mem_walkVertSet] at hx hy
  have hy_mem : y ∈ ((P.takeUntil x hx).append (P.dropUntil x hx)).support :=
    (P.take_spec hx).symm ▸ hy
  rw [Walk.mem_support_append_iff] at hy_mem
  rcases hy_mem with hy₁ | hy₂
  · have hSsub : ((P.takeUntil x hx).dropUntil y hy₁).IsSubwalk P :=
      (Walk.isSubwalk_dropUntil _ hy₁).trans (P.isSubwalk_takeUntil hx)
    exact Or.inr (path_eq_of_isTree hT hR.reverse (Walk.isPath_of_isSubwalk hSsub hP) ▸ hSsub)
  · have hSsub : ((P.dropUntil x hx).takeUntil y hy₂).IsSubwalk P :=
      (Walk.isSubwalk_takeUntil _ hy₂).trans (P.isSubwalk_dropUntil hx)
    exact Or.inl (path_eq_of_isTree hT hR (Walk.isPath_of_isSubwalk hSsub hP) ▸ hSsub)

/-- Path convexity for vertex sets in a tree: if `x, y ∈ walkVertSet P`, then the unique path `R`
between `x` and `y` satisfies `walkVertSet R ⊆ walkVertSet P`. -/
theorem walkVertSet_subset_of_isTree {G : SimpleGraph V} (hT : G.IsTree) {u v x y : V}
    {P : G.Walk u v} {R : G.Walk x y} (hP : P.IsPath) (hR : R.IsPath)
    (hx : x ∈ walkVertSet P) (hy : y ∈ walkVertSet P) :
    walkVertSet R ⊆ walkVertSet P := by
  intro z hz
  rw [mem_walkVertSet] at hz ⊢
  rcases isSubwalk_or_reverse_of_mem_walkVertSet hT hP hR hx hy with hsub | hsub
  · exact hsub.support_subset hz
  · exact hsub.support_subset (R.support_reverse ▸ List.mem_reverse.mpr hz)

/-- Linear order of distances for two vertices `x, y` on a tree path `P : u -- v`: either `x` lies
between `u` and `y`, or `y` lies between `u` and `x`. -/
theorem dist_trichotomy_on_path {G : SimpleGraph V} (hT : G.IsTree) {u v x y : V}
    {P : G.Walk u v} (hP : P.IsPath) (hx : x ∈ walkVertSet P) (hy : y ∈ walkVertSet P) :
    (G.dist u x + G.dist x y = G.dist u y ∧ G.dist x y + G.dist y v = G.dist x v) ∨
      (G.dist u y + G.dist y x = G.dist u x ∧ G.dist y x + G.dist x v = G.dist y v) := by
  classical
  have hx_all := (mem_walkVertSet_iff_dist_add_dist hT hP).mp hx
  have hy_all := (mem_walkVertSet_iff_dist_add_dist hT hP).mp hy
  rw [mem_walkVertSet] at hx hy
  have hy_mem : y ∈ ((P.takeUntil x hx).append (P.dropUntil x hx)).support :=
    (P.take_spec hx).symm ▸ hy
  rw [Walk.mem_support_append_iff] at hy_mem
  rcases hy_mem with hy₁ | hy₂
  · have hPux : (P.takeUntil x hx).IsPath := Walk.isPath_of_isSubwalk (P.isSubwalk_takeUntil hx) hP
    have hd₁ := (mem_walkVertSet_iff_dist_add_dist hT hPux).mp (mem_walkVertSet.mpr hy₁)
    exact Or.inr ⟨hd₁, by omega⟩
  · have hPxv : (P.dropUntil x hx).IsPath := Walk.isPath_of_isSubwalk (P.isSubwalk_dropUntil hx) hP
    have hd₂ := (mem_walkVertSet_iff_dist_add_dist hT hPxv).mp (mem_walkVertSet.mpr hy₂)
    exact Or.inl ⟨by omega, hd₂⟩

private theorem isChain_append_overlap {α : Type*} {r : α → α → Prop} {l₁ m l₂ : List α}
    (hm : m ≠ []) (h₁ : List.IsChain r (l₁ ++ m)) (h₂ : List.IsChain r (m ++ l₂)) :
    List.IsChain r ((l₁ ++ m) ++ l₂) := by
  rw [List.append_assoc]
  refine List.IsChain.append h₁.left_of_append h₂ fun x hx y hy ↦ ?_
  cases m with
  | nil => exact absurd rfl hm
  | cons _ _ => exact (List.isChain_append.mp h₁).2.2 x hx y hy

/-- In an acyclic graph, if `Q₁ : a -- b`, `R : b -- c`, and `Q₂ : c -- d` are walks with `b ≠ c`
such that both `Q₁.append R` and `R.append Q₂` are paths, then `(Q₁.append R).append Q₂` is a
path. -/
theorem isPath_append_overlap {G : SimpleGraph V} (hacyc : G.IsAcyclic) {a b c d : V}
    {Q₁ : G.Walk a b} {R : G.Walk b c} {Q₂ : G.Walk c d} (hbc : b ≠ c)
    (h₁ : (Q₁.append R).IsPath) (h₂ : (R.append Q₂).IsPath) :
    ((Q₁.append R).append Q₂).IsPath := by
  rw [hacyc.isPath_iff_isChain] at h₁ h₂ ⊢
  simp only [Walk.edges_append] at h₁ h₂ ⊢
  have hm : R.edges ≠ [] := fun hempty ↦ hbc <| Walk.Nil.eq <| Walk.length_eq_zero_iff.mp <| by
    rw [← R.length_edges, hempty, List.length_nil]
  exact isChain_append_overlap hm h₁ h₂

/-- Metric gluing across a nontrivial overlap in a tree: if `b ≠ c`,
`G.dist a c = G.dist a b + G.dist b c`, and `G.dist b d = G.dist b c + G.dist c d`, then
`G.dist a d = G.dist a b + G.dist b c + G.dist c d`. -/
theorem dist_eq_of_dist_add_overlap {G : SimpleGraph V} (hT : G.IsTree) {a b c d : V}
    (hbc : b ≠ c) (h₁ : G.dist a c = G.dist a b + G.dist b c)
    (h₂ : G.dist b d = G.dist b c + G.dist c d) :
    G.dist a d = G.dist a b + G.dist b c + G.dist c d := by
  obtain ⟨Q₁, hQ₁, _⟩ := hT.connected.exists_path_of_dist a b
  obtain ⟨R, hR, _⟩ := hT.connected.exists_path_of_dist b c
  obtain ⟨Q₂, hQ₂, _⟩ := hT.connected.exists_path_of_dist c d
  have hp := isPath_append_overlap hT.isAcyclic hbc (isPath_append_of_dist_eq hT hQ₁ hR h₁)
    (isPath_append_of_dist_eq hT hR hQ₂ h₂)
  have hlen := length_eq_dist_of_isTree hT hp
  rw [Walk.length_append, Walk.length_append, length_eq_dist_of_isTree hT hQ₁,
    length_eq_dist_of_isTree hT hR, length_eq_dist_of_isTree hT hQ₂] at hlen
  exact hlen.symm

/-- Bridge distance identity in a tree: across an edge `hadj : G.Adj w p`, if `z` is on the
`w`-side (`G.dist z p = G.dist z w + 1`) and `y` is on the `p`-side (`G.dist y w = G.dist y p + 1`),
then `G.dist z y = G.dist z w + 1 + G.dist p y`. -/
theorem dist_eq_of_adj_of_dist_succ {G : SimpleGraph V} (hT : G.IsTree) {w p z y : V}
    (hadj : G.Adj w p) (hz : G.dist z p = G.dist z w + 1) (hy : G.dist y w = G.dist y p + 1) :
    G.dist z y = G.dist z w + 1 + G.dist p y := by
  have hwp : G.dist w p = 1 := dist_eq_one_iff_adj.mpr hadj
  have hy' : G.dist w y = G.dist w p + G.dist p y := by
    rw [dist_comm' w y, dist_comm' p y, hwp]; omega
  have hz' : G.dist z p = G.dist z w + G.dist w p := by rw [hwp, hz]
  have hd := dist_eq_of_dist_add_overlap hT hadj.ne hz' hy'
  rwa [hwp] at hd

/-- Existence and uniqueness of the tree projection of a vertex `w` onto a path `P`: there is a
unique vertex `p ∈ walkVertSet P` realizing `distToSet G w (walkVertSet P)`, and for every
`z ∈ walkVertSet P`, `G.dist w z = G.dist w p + G.dist p z`. -/
theorem existsUnique_mem_walkVertSet_dist_eq_distToSet {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} {P : G.Walk u v} (hP : P.IsPath) (w : V) :
    ∃! p : V, p ∈ walkVertSet P ∧ G.dist w p = distToSet G w (walkVertSet P) ∧
      ∀ z ∈ walkVertSet P, G.dist w z = G.dist w p + G.dist p z := by
  obtain ⟨p, hpP, Q, hQpath, hQlen, hQonly⟩ :=
    exists_shortest_path_to_set (walkVertSet_nonempty P) hT.connected w
  have hp_dist : G.dist w p = distToSet G w (walkVertSet P) :=
    (length_eq_dist_of_isTree hT hQpath).symm.trans hQlen
  have hp_add : ∀ z ∈ walkVertSet P, G.dist w z = G.dist w p + G.dist p z := by
    intro z hzP
    obtain ⟨R, hRpath, _⟩ := hT.connected.exists_path_of_dist p z
    have hRsub := walkVertSet_subset_of_isTree hT hP hRpath hpP hzP
    have hQRpath : (Q.append R).IsPath := by
      rw [Walk.isPath_append]
      refine ⟨hQpath, hRpath.tail, List.disjoint_left.mpr fun x hxQ hxRtail ↦ ?_⟩
      have hxp : x = p := hQonly x hxQ (hRsub (mem_walkVertSet.mpr (List.tail_subset _ hxRtail)))
      subst hxp
      have hnodup : (x :: R.support.tail).Nodup := R.cons_tail_support.symm ▸ hRpath.support_nodup
      exact (List.nodup_cons.mp hnodup).1 hxRtail
    have hlen := length_eq_dist_of_isTree hT hQRpath
    rw [Walk.length_append, length_eq_dist_of_isTree hT hQpath,
      length_eq_dist_of_isTree hT hRpath] at hlen
    exact hlen.symm
  refine ⟨p, ⟨hpP, hp_dist, hp_add⟩, fun p' ⟨hp'P, hp'dist, _⟩ ↦ ?_⟩
  have hadd := hp_add p' hp'P
  exact ((hT.connected.dist_eq_zero_iff).mp (by omega : G.dist p p' = 0)).symm

/-- The **tree projection** of a vertex `w` onto a path `P` in a tree `G`: the unique vertex in
`walkVertSet P` closest to `w`. -/
noncomputable def treePathProj {G : SimpleGraph V} (hT : G.IsTree) {u v : V} {P : G.Walk u v}
    (hP : P.IsPath) (w : V) : V :=
  (existsUnique_mem_walkVertSet_dist_eq_distToSet hT hP w).choose

/-- The tree projection `treePathProj hT hP w` belongs to `walkVertSet P`. -/
theorem treePathProj_mem {G : SimpleGraph V} (hT : G.IsTree) {u v : V} {P : G.Walk u v}
    (hP : P.IsPath) (w : V) : treePathProj hT hP w ∈ walkVertSet P :=
  (existsUnique_mem_walkVertSet_dist_eq_distToSet hT hP w).choose_spec.1.1

/-- Distance from `w` to `treePathProj hT hP w` equals `distToSet G w (walkVertSet P)`. -/
@[simp]
theorem dist_treePathProj {G : SimpleGraph V} (hT : G.IsTree) {u v : V} {P : G.Walk u v}
    (hP : P.IsPath) (w : V) : G.dist w (treePathProj hT hP w) = distToSet G w (walkVertSet P) :=
  (existsUnique_mem_walkVertSet_dist_eq_distToSet hT hP w).choose_spec.1.2.1

/-- Exact tree-projection decomposition: for every vertex `z ∈ walkVertSet P`, the unique path from
`w` to `z` passes through `treePathProj hT hP w`, so
`G.dist w z = G.dist w (treePathProj hT hP w) + G.dist (treePathProj hT hP w) z`. -/
theorem dist_eq_dist_treePathProj_add {G : SimpleGraph V} (hT : G.IsTree) {u v : V}
    {P : G.Walk u v} (hP : P.IsPath) (w : V) {z : V} (hz : z ∈ walkVertSet P) :
    G.dist w z = G.dist w (treePathProj hT hP w) + G.dist (treePathProj hT hP w) z :=
  (existsUnique_mem_walkVertSet_dist_eq_distToSet hT hP w).choose_spec.1.2.2 z hz

/-- Uniqueness characterization of `treePathProj`: a vertex `p` equals `treePathProj hT hP w` if
and only if `p ∈ walkVertSet P` and `G.dist w p = distToSet G w (walkVertSet P)`. -/
theorem treePathProj_eq_iff {G : SimpleGraph V} (hT : G.IsTree) {u v : V} {P : G.Walk u v}
    (hP : P.IsPath) {w p : V} :
    treePathProj hT hP w = p ↔
      p ∈ walkVertSet P ∧ G.dist w p = distToSet G w (walkVertSet P) := by
  refine ⟨fun h ↦ h ▸ ⟨treePathProj_mem hT hP w, dist_treePathProj hT hP w⟩, fun ⟨hpP, hpdist⟩ ↦ ?_⟩
  have hqdist := dist_treePathProj hT hP w
  have hadd := dist_eq_dist_treePathProj_add hT hP w hpP
  exact (hT.connected.dist_eq_zero_iff).mp (by omega : G.dist (treePathProj hT hP w) p = 0)

/-- Every vertex already on `P` projects to itself. -/
@[simp]
theorem treePathProj_eq_self_of_mem {G : SimpleGraph V} (hT : G.IsTree) {u v w : V}
    {P : G.Walk u v} (hP : P.IsPath) (hw : w ∈ walkVertSet P) :
    treePathProj hT hP w = w :=
  (treePathProj_eq_iff hT hP).mpr ⟨hw, by rw [SimpleGraph.dist_self, distToSet_eq_zero_of_mem hw]⟩

/-- If `P` and `Q` are two paths in a tree that share at least one vertex, then for any `w ∈
walkVertSet P`, its tree projection onto `Q` also belongs to `walkVertSet P ∩ walkVertSet Q`. -/
theorem treePathProj_mem_inter_of_mem {G : SimpleGraph V} (hT : G.IsTree) {u₁ v₁ u₂ v₂ : V}
    {P : G.Walk u₁ v₁} {Q : G.Walk u₂ v₂} (hP : P.IsPath) (hQ : Q.IsPath)
    (hne : (walkVertSet P ∩ walkVertSet Q).Nonempty) {w : V} (hw : w ∈ walkVertSet P) :
    treePathProj hT hQ w ∈ walkVertSet P ∩ walkVertSet Q := by
  obtain ⟨c, hcP, hcQ⟩ := hne
  obtain ⟨R, hR, _⟩ := hT.connected.exists_path_of_dist w c
  refine ⟨walkVertSet_subset_of_isTree hT hP hR hw hcP ?_, treePathProj_mem hT hQ w⟩
  exact (mem_walkVertSet_iff_dist_add_dist hT hR).mpr
    (dist_eq_dist_treePathProj_add hT hQ w hcQ).symm

/-- Common-subpath intersection theorem for trees: if two paths `P : u₁ -- v₁` and `Q : u₂ -- v₂`
in a tree `G` have nonempty vertex intersection `X = walkVertSet P ∩ walkVertSet Q`, then `X` is
the vertex set of the unique path `R : x₁ -- x₂` between `x₁ = treePathProj hT hQ u₁` and
`x₂ = treePathProj hT hQ v₁`, which is a common subwalk (up to reversal) of `P` and `Q`. -/
theorem exists_common_subpath_of_inter_nonempty {G : SimpleGraph V} (hT : G.IsTree)
    {u₁ v₁ u₂ v₂ : V} {P : G.Walk u₁ v₁} {Q : G.Walk u₂ v₂} (hP : P.IsPath) (hQ : Q.IsPath)
    (hne : (walkVertSet P ∩ walkVertSet Q).Nonempty) :
    ∃ R : G.Walk (treePathProj hT hQ u₁) (treePathProj hT hQ v₁),
      R.IsPath ∧ walkVertSet R = walkVertSet P ∩ walkVertSet Q ∧
      R.IsSubwalk P ∧ (R.IsSubwalk Q ∨ R.reverse.IsSubwalk Q) := by
  have hx₁X := treePathProj_mem_inter_of_mem hT hP hQ hne (mem_walkVertSet.mpr P.start_mem_support)
  have hx₂X := treePathProj_mem_inter_of_mem hT hP hQ hne (mem_walkVertSet.mpr P.end_mem_support)
  have hux₁_le : ∀ x ∈ walkVertSet P ∩ walkVertSet Q,
      G.dist u₁ (treePathProj hT hQ u₁) ≤ G.dist u₁ x := fun x hx ↦ by
    have := dist_eq_dist_treePathProj_add hT hQ u₁ hx.2; omega
  have hvx₂_le : ∀ x ∈ walkVertSet P ∩ walkVertSet Q,
      G.dist (treePathProj hT hQ v₁) v₁ ≤ G.dist x v₁ := fun x hx ↦ by
    have hadd := dist_eq_dist_treePathProj_add hT hQ v₁ hx.2
    rw [dist_comm' v₁ x, dist_comm' v₁ (treePathProj hT hQ v₁)] at hadd; omega
  set x₁ := treePathProj hT hQ u₁
  set x₂ := treePathProj hT hQ v₁
  obtain ⟨R, hR, _⟩ := hT.connected.exists_path_of_dist x₁ x₂
  have hx₁_x₂ : G.dist u₁ x₁ + G.dist x₁ x₂ = G.dist u₁ x₂ := by
    rcases dist_trichotomy_on_path hT hP hx₁X.1 hx₂X.1 with ⟨h₁, _⟩ | ⟨h₁, _⟩
    · exact h₁
    · have hle := hux₁_le x₂ hx₂X
      have heq : x₂ = x₁ := (hT.connected.dist_eq_zero_iff).mp (by omega : G.dist x₂ x₁ = 0)
      rw [heq, SimpleGraph.dist_self, add_zero]
  have horder : G.dist u₁ x₁ + G.dist x₁ x₂ + G.dist x₂ v₁ = G.dist u₁ v₁ := by
    have hx₂all := (mem_walkVertSet_iff_dist_add_dist hT hP).mp hx₂X.1; omega
  have hRset : walkVertSet R = walkVertSet P ∩ walkVertSet Q := by
    refine Set.Subset.antisymm (Set.subset_inter
      (walkVertSet_subset_of_isTree hT hP hR hx₁X.1 hx₂X.1)
      (walkVertSet_subset_of_isTree hT hQ hR hx₁X.2 hx₂X.2)) fun x hx ↦ ?_
    rw [mem_walkVertSet_iff_dist_add_dist hT hR]
    have h₁ : G.dist u₁ x₁ + G.dist x₁ x = G.dist u₁ x := by
      rcases dist_trichotomy_on_path hT hP hx₁X.1 hx.1 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact ha
      · have hle := hux₁_le x hx
        have heq : x = x₁ := (hT.connected.dist_eq_zero_iff).mp (by omega : G.dist x x₁ = 0)
        rw [heq, SimpleGraph.dist_self, add_zero]
    have h₂ : G.dist x x₂ + G.dist x₂ v₁ = G.dist x v₁ := by
      rcases dist_trichotomy_on_path hT hP hx.1 hx₂X.1 with ⟨_, hb⟩ | ⟨_, hb⟩
      · exact hb
      · have hle := hvx₂_le x hx
        have heq : x₂ = x := (hT.connected.dist_eq_zero_iff).mp (by omega : G.dist x₂ x = 0)
        rw [heq, SimpleGraph.dist_self, zero_add]
    have hxall := (mem_walkVertSet_iff_dist_add_dist hT hP).mp hx.1; omega
  have hRsubP : R.IsSubwalk P := by
    obtain ⟨P₁, hP₁, _⟩ := hT.connected.exists_path_of_dist u₁ x₁
    obtain ⟨P₂, hP₂, _⟩ := hT.connected.exists_path_of_dist x₂ v₁
    have hall : ((P₁.append R).append P₂).IsPath := Walk.isPath_of_length_eq_dist _ <| by
      rw [Walk.length_append, Walk.length_append, length_eq_dist_of_isTree hT hP₁,
        length_eq_dist_of_isTree hT hR, length_eq_dist_of_isTree hT hP₂, horder]
    exact ⟨P₁, P₂, path_eq_of_isTree hT hP hall⟩
  exact ⟨R, hR, hRset, hRsubP, isSubwalk_or_reverse_of_mem_walkVertSet hT hQ hR hx₁X.2 hx₂X.2⟩

/-- In a tree, two paths with identical vertex sets are either equal or reverses of one another. -/
theorem eq_or_reverse_of_walkVertSet_eq {G : SimpleGraph V} (hT : G.IsTree) {u₁ v₁ u₂ v₂ : V}
    {P₁ : G.Walk u₁ v₁} {P₂ : G.Walk u₂ v₂} (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (hset : walkVertSet P₁ = walkVertSet P₂) :
    (∃ (hu : u₂ = u₁) (hv : v₂ = v₁), P₂ = P₁.copy hu.symm hv.symm) ∨
      (∃ (hu : u₂ = v₁) (hv : v₂ = u₁), P₂ = P₁.reverse.copy hu.symm hv.symm) := by
  have hcard : P₁.length + 1 = P₂.length + 1 := by
    rw [← ncard_walkVertSet_of_isPath hP₁, hset, ncard_walkVertSet_of_isPath hP₂]
  have hlen : G.dist u₁ v₁ = G.dist u₂ v₂ := by
    rw [← length_eq_dist_of_isTree hT hP₁, ← length_eq_dist_of_isTree hT hP₂]; omega
  have hu₂P₁ : u₂ ∈ walkVertSet P₁ := hset ▸ mem_walkVertSet.mpr P₂.start_mem_support
  have hv₂P₁ : v₂ ∈ walkVertSet P₁ := hset ▸ mem_walkVertSet.mpr P₂.end_mem_support
  have eq₁ := (mem_walkVertSet_iff_dist_add_dist hT hP₁).mp hu₂P₁
  have eq₂ := (mem_walkVertSet_iff_dist_add_dist hT hP₁).mp hv₂P₁
  have eq₃ := (mem_walkVertSet_iff_dist_add_dist hT hP₂).mp
    (hset.symm ▸ mem_walkVertSet.mpr P₁.start_mem_support)
  have eq₄ := (mem_walkVertSet_iff_dist_add_dist hT hP₂).mp
    (hset.symm ▸ mem_walkVertSet.mpr P₁.end_mem_support)
  rw [dist_comm' u₂ u₁] at eq₃; rw [dist_comm' v₂ v₁] at eq₂
  rw [dist_comm' u₂ v₁, dist_comm' v₁ v₂] at eq₄
  rcases dist_trichotomy_on_path hT hP₁ hu₂P₁ hv₂P₁ with ⟨ht, _⟩ | ⟨ht, _⟩
  · left
    have hu : u₂ = u₁ := ((hT.connected.dist_eq_zero_iff).mp (by omega : G.dist u₁ u₂ = 0)).symm
    have hv : v₂ = v₁ := ((hT.connected.dist_eq_zero_iff).mp (by omega : G.dist v₁ v₂ = 0)).symm
    exact ⟨hu, hv, path_eq_of_isTree hT hP₂ (by simpa using hP₁)⟩
  · right
    rw [dist_comm' v₂ u₂] at ht
    have hu : u₂ = v₁ := (hT.connected.dist_eq_zero_iff).mp (by omega : G.dist u₂ v₁ = 0)
    have hv : v₂ = u₁ := ((hT.connected.dist_eq_zero_iff).mp (by omega : G.dist u₁ v₂ = 0)).symm
    exact ⟨hu, hv, path_eq_of_isTree hT hP₂ (by simpa using hP₁.reverse)⟩

end TreeMetric

/-! ### 3. Every Longest Path in a Tree Contains the Center(s) -/

section LongestContainsCenter

variable {V : Type*}

/-- Arm-length bound for longest paths in trees: for any vertex `z` with tree projection `q` onto a
longest path `P : u -- v`, `G.dist z q ≤ G.dist q u` and `G.dist z q ≤ G.dist q v`. -/
theorem dist_treePathProj_le_of_isLongestPath {G : SimpleGraph V} (hT : G.IsTree) {u v : V}
    {P : G.Walk u v} (hP : IsLongestPath G P) (z : V) :
    G.dist z (treePathProj hT hP.1 z) ≤ G.dist (treePathProj hT hP.1 z) u ∧
      G.dist z (treePathProj hT hP.1 z) ≤ G.dist (treePathProj hT hP.1 z) v := by
  have hzv := dist_eq_dist_treePathProj_add hT hP.1 z (mem_walkVertSet.mpr P.end_mem_support)
  have hzu := dist_eq_dist_treePathProj_add hT hP.1 z (mem_walkVertSet.mpr P.start_mem_support)
  set q := treePathProj hT hP.1 z
  have hP_split : G.dist u q + G.dist q v = P.length :=
    (mem_walkVertSet_iff_dist_add_dist hT hP.1).mp (treePathProj_mem hT hP.1 z) |>.trans
      (length_eq_dist_of_isTree hT hP.1).symm
  obtain ⟨Q_zq, hQ_zq, _⟩ := hT.connected.exists_path_of_dist z q
  constructor
  · obtain ⟨Q_qv, hQ_qv, _⟩ := hT.connected.exists_path_of_dist q v
    have hle := hP.2 z v (Q_zq.append Q_qv) (isPath_append_of_dist_eq hT hQ_zq hQ_qv hzv)
    rw [Walk.length_append, length_eq_dist_of_isTree hT hQ_zq,
      length_eq_dist_of_isTree hT hQ_qv] at hle
    rw [dist_comm' q u]; omega
  · obtain ⟨Q_qu, hQ_qu, _⟩ := hT.connected.exists_path_of_dist q u
    have hle := hP.2 z u (Q_zq.append Q_qu) (isPath_append_of_dist_eq hT hQ_zq hQ_qu hzu)
    rw [Walk.length_append, length_eq_dist_of_isTree hT hQ_zq, length_eq_dist_of_isTree hT hQ_qu,
      dist_comm' q u] at hle
    omega

/-- Chartrand–Lesniak–Zhang theorem: in any tree `G`, every longest path contains all centers of
`G`. -/
theorem center_subset_longestPath_of_isTree {G : SimpleGraph V} (hT : G.IsTree) {u v : V}
    {P : G.Walk u v} (hP : IsLongestPath G P) :
    G.center ⊆ walkVertSet P := by
  intro c hc
  by_contra hc_not
  set k := P.length / 2
  set m := P.getVert k
  have hmP : m ∈ walkVertSet P := mem_walkVertSet.mpr (P.getVert_mem_support k)
  have hum : G.dist u m = k := by
    rw [← length_eq_dist_of_isTree hT (hP.1.take k), Walk.take_length]; omega
  have hm_split : G.dist u m + G.dist m v = P.length :=
    ((mem_walkVertSet_iff_dist_add_dist hT hP.1).mp hmP).trans
      (length_eq_dist_of_isTree hT hP.1).symm
  have hm_ecc : G.eccent m ≤ ((P.length + 1) / 2 : ℕ) := by
    rw [eccent_le_iff]
    intro z
    rw [← (hT.connected m z).coe_dist_eq_edist, Nat.cast_le]
    have hzm := dist_eq_dist_treePathProj_add hT hP.1 z hmP
    obtain ⟨harm_u, harm_v⟩ := dist_treePathProj_le_of_isLongestPath hT hP z
    have hqP := treePathProj_mem hT hP.1 z
    set q := treePathProj hT hP.1 z
    rw [dist_comm' m z]; rw [dist_comm' q u] at harm_u
    rcases dist_trichotomy_on_path hT hP.1 hmP hqP with ⟨_, h₂⟩ | ⟨h₁, _⟩
    · rw [dist_comm' m q] at h₂; omega
    · omega
  have hcu := dist_eq_dist_treePathProj_add hT hP.1 c (mem_walkVertSet.mpr P.start_mem_support)
  have hcv := dist_eq_dist_treePathProj_add hT hP.1 c (mem_walkVertSet.mpr P.end_mem_support)
  have hpP := treePathProj_mem hT hP.1 c
  set p := treePathProj hT hP.1 c
  have hcp_pos : 1 ≤ G.dist c p := hT.connected.pos_dist_of_ne fun heq ↦ hc_not (heq ▸ hpP)
  have hp_split : G.dist u p + G.dist p v = P.length :=
    ((mem_walkVertSet_iff_dist_add_dist hT hP.1).mp hpP).trans
      (length_eq_dist_of_isTree hT hP.1).symm
  rw [dist_comm' p u] at hcu
  have hc_rad : G.eccent c ≤ ((P.length + 1) / 2 : ℕ) :=
    ((G.mem_center_iff c).mp hc).le.trans (radius_le_eccent.trans hm_ecc)
  have hcw : ∀ w : V, G.dist c w ≤ (P.length + 1) / 2 := fun w ↦ by
    have hle : G.edist c w ≤ ((P.length + 1) / 2 : ℕ) := edist_le_eccent.trans hc_rad
    rwa [← (hT.connected c w).coe_dist_eq_edist, Nat.cast_le] at hle
  have := hcw u; have := hcw v; omega

end LongestContainsCenter

/-! ### 4. Cockayne–Hedetniemi–Hedetniemi Theorem on Minimum-Length Central Paths in Trees -/

section Cockayne

variable {V : Type*}

/-- Every central path in a finite tree contains all centers of the tree. -/
theorem center_subset_centralPath_of_isTree [Finite V] {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} {P : G.Walk u v} (hP : IsCentralPath G P) :
    G.center ⊆ walkVertSet P := by
  rcases isCentralPath_iff.mp hP with ⟨hPpath, hPecc⟩
  intro c hc
  by_contra hc_not
  have hpe_pos : 1 ≤ pathEccent G := Nat.pos_of_ne_zero fun h0 ↦ hc_not <| by
    have hle := distToSet_le_walkEccent P c
    exact (distToSet_eq_zero_iff hT.connected (walkVertSet_nonempty P)).mp (by omega)
  have hpP : treePathProj hT hPpath c ∈ walkVertSet P := treePathProj_mem hT hPpath c
  have hp_dist := dist_treePathProj hT hPpath c
  generalize treePathProj hT hPpath c = p at hpP hp_dist
  have hpc_ne : p ≠ c := fun heq ↦ hc_not (heq ▸ hpP)
  obtain ⟨Q_pc, hQ_pc, _⟩ := hT.connected.exists_path_of_dist p c
  cases Q_pc with
  | nil => exact absurd rfl hpc_ne
  | @cons _ w _ hadj_pw Q_wc =>
    have hcp_succ : G.dist c p = G.dist c w + 1 := by
      have hlen := length_eq_dist_of_isTree hT hQ_pc
      rw [Walk.length_cons, length_eq_dist_of_isTree hT hQ_pc.of_cons, dist_comm' p c,
        dist_comm' w c] at hlen; omega
    have hw_not_P : w ∉ walkVertSet P := fun hwP ↦ by
      have := distToSet_le_of_mem (G := G) (u := c) hwP; omega
    have hP_side : ∀ y ∈ walkVertSet P, G.dist y w = G.dist y p + 1 := fun y hyP ↦ by
      rcases hT.dist_eq_dist_add_one_of_adj y hadj_pw with hyp | hyw
      · obtain ⟨R_py, hR_py, _⟩ := hT.connected.exists_path_of_dist p y
        have hpw : G.dist p w = 1 := dist_eq_one_iff_adj.mpr hadj_pw
        have hwR : w ∈ walkVertSet R_py := by
          rw [mem_walkVertSet_iff_dist_add_dist hT hR_py, hpw, dist_comm' w y, dist_comm' p y]
          omega
        exact False.elim (hw_not_P (walkVertSet_subset_of_isTree hT hPpath hR_py hpP hyP hwR))
      · exact hyw
    have hw_side_bound : ∀ z : V, G.dist z p = G.dist z w + 1 → G.dist z p ≤ pathEccent G := by
      intro z hz
      have hle_toSet : G.dist z p ≤ distToSet G z (walkVertSet P) :=
        (le_distToSet_iff (walkVertSet_nonempty P)).mpr fun y hyP ↦ by
          have := dist_eq_of_adj_of_dist_succ hT hadj_pw.symm hz (hP_side y hyP); omega
      have := distToSet_le_walkEccent P z; omega
    obtain ⟨z₀, hz₀⟩ := G.exists_edist_eq_eccent_of_finite p
    have hz₀_w_side : G.dist z₀ p = G.dist z₀ w + 1 := by
      rcases hT.dist_eq_dist_add_one_of_adj z₀ hadj_pw with hz₀p | hz₀w
      · exact hz₀p
      · exfalso
        have hbridge := dist_eq_of_adj_of_dist_succ hT hadj_pw.symm hcp_succ hz₀w
        have hcecc : G.edist c z₀ ≤ G.eccent p :=
          edist_le_eccent.trans (((G.mem_center_iff c).mp hc).le.trans radius_le_eccent)
        rw [← hz₀, ← (hT.connected c z₀).coe_dist_eq_edist,
          ← (hT.connected p z₀).coe_dist_eq_edist, Nat.cast_le] at hcecc; omega
    have hecc_c_le : G.eccent c ≤ (pathEccent G : ℕ∞) := by
      have hpz₀ : G.eccent p = (G.dist z₀ p : ℕ∞) := by
        rw [← hz₀, ← (hT.connected p z₀).coe_dist_eq_edist, dist_comm' p z₀]
      exact ((G.mem_center_iff c).mp hc).le.trans <| radius_le_eccent.trans <|
        hpz₀.le.trans (Nat.cast_le.mpr (hw_side_bound z₀ hz₀_w_side))
    have hE_le : walkEccent G hadj_pw.toWalk ≤ pathEccent G - 1 := by
      rw [walkEccent_le_iff_exists_mem]
      intro z
      rcases hT.dist_eq_dist_add_one_of_adj z hadj_pw with hzp | hzw
      · have := hw_side_bound z hzp
        exact ⟨w, hadj_pw.toWalk.end_mem_support, by omega⟩
      · have hbridge := dist_eq_of_adj_of_dist_succ hT hadj_pw.symm hcp_succ hzw
        have hcz_le : G.edist c z ≤ (pathEccent G : ℕ∞) := edist_le_eccent.trans hecc_c_le
        rw [← (hT.connected c z).coe_dist_eq_edist, Nat.cast_le] at hcz_le
        refine ⟨p, hadj_pw.toWalk.start_mem_support, ?_⟩
        rw [dist_comm' z p]; omega
    have hpe_le_E := pathEccent_le_walkEccent hadj_pw.isPath_toWalk; omega

/-- In a finite tree, the common subpath induced by the nonempty intersection of two central paths
is again a central path. -/
theorem isCentralPath_common_subpath_of_isTree [Finite V] {G : SimpleGraph V} (hT : G.IsTree)
    {u₁ v₁ u₂ v₂ x₁ x₂ : V} {P₁ : G.Walk u₁ v₁} {P₂ : G.Walk u₂ v₂} {R : G.Walk x₁ x₂}
    (hP₁ : IsCentralPath G P₁) (hP₂ : IsCentralPath G P₂) (hR : R.IsPath)
    (hRset : walkVertSet R = walkVertSet P₁ ∩ walkVertSet P₂) :
    IsCentralPath G R := by
  rcases isCentralPath_iff.mp hP₁ with ⟨hP₁path, hP₁ecc⟩
  rcases isCentralPath_iff.mp hP₂ with ⟨hP₂path, hP₂ecc⟩
  refine isCentralPath_iff.mpr ⟨hR, le_antisymm (walkEccent_le_iff.mpr fun z ↦ ?_)
    (pathEccent_le_walkEccent hR)⟩
  have hrR : treePathProj hT hR z ∈ walkVertSet R := treePathProj_mem hT hR z
  have hr_dist := dist_treePathProj hT hR z
  generalize treePathProj hT hR z = r at hrR hr_dist
  have hrP₁ : r ∈ walkVertSet P₁ := (hRset ▸ hrR).1
  have hrP₂ : r ∈ walkVertSet P₂ := (hRset ▸ hrR).2
  by_cases hp₁r : treePathProj hT hP₁path z = r
  · exact hr_dist.symm.trans (hp₁r ▸ dist_treePathProj hT hP₁path z) |>.le.trans
      (hP₁ecc ▸ distToSet_le_walkEccent P₁ z)
  · by_cases hp₂r : treePathProj hT hP₂path z = r
    · exact hr_dist.symm.trans (hp₂r ▸ dist_treePathProj hT hP₂path z) |>.le.trans
        (hP₂ecc ▸ distToSet_le_walkEccent P₂ z)
    · exfalso
      have hrz_ne : r ≠ z := fun h ↦ hp₁r (h ▸ treePathProj_eq_self_of_mem hT hP₁path (h ▸ hrP₁))
      obtain ⟨Q_rz, hQ_rz, _⟩ := hT.connected.exists_path_of_dist r z
      cases Q_rz with
      | nil => exact absurd rfl hrz_ne
      | @cons _ s _ hadj_rs Q_sz =>
        have step_mem : ∀ {a b : V} {P : G.Walk a b} (hP : P.IsPath),
            r ∈ walkVertSet P → treePathProj hT hP z ≠ r → s ∈ walkVertSet P := by
          intro a b P hP hrP hpr; classical
          have hp_on : treePathProj hT hP z ∈ (Walk.cons hadj_rs Q_sz).support := by
            rw [← mem_walkVertSet, mem_walkVertSet_iff_dist_add_dist hT hQ_rz]
            have hadd := dist_eq_dist_treePathProj_add hT hP z hrP
            rw [dist_comm' z r, dist_comm' z (treePathProj hT hP z),
              dist_comm' (treePathProj hT hP z) r] at hadd; omega
          have hp_tail := (List.mem_cons.mp hp_on).resolve_left hpr
          let T := Walk.cons hadj_rs (Q_sz.takeUntil _ hp_tail)
          have hTsub : T.IsSubwalk (Walk.cons hadj_rs Q_sz) :=
            ⟨Walk.nil, Q_sz.dropUntil _ hp_tail, by simp [T]⟩
          exact walkVertSet_subset_of_isTree hT hP (Walk.isPath_of_isSubwalk hTsub hQ_rz) hrP
            (treePathProj_mem hT hP z)
            (mem_walkVertSet.mpr (List.mem_cons_of_mem r (Walk.start_mem_support _)))
        have hsR : s ∈ walkVertSet R :=
          hRset ▸ ⟨step_mem hP₁path hrP₁ hp₁r, step_mem hP₂path hrP₂ hp₂r⟩
        have hzs_le : distToSet G z (walkVertSet R) ≤ G.dist z s := distToSet_le_of_mem hsR
        have hlen := length_eq_dist_of_isTree hT hQ_rz
        rw [Walk.length_cons, length_eq_dist_of_isTree hT hQ_rz.of_cons, dist_comm' s z,
          dist_comm' r z, hr_dist] at hlen; omega

/-- Cockayne–Hedetniemi–Hedetniemi theorem: in any finite tree `G`, if `P` is a central path of
minimum length, then `P` contains all centers of `G`, and `P` is unique up to walk reversal. -/
theorem cockayne_minCentralPath_contains_center_and_unique [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) {u v : V} {P : G.Walk u v} (hP : IsMinCentralPath G P) :
    G.center ⊆ walkVertSet P ∧
      ∀ (u' v' : V) (Q : G.Walk u' v'), IsMinCentralPath G Q →
        walkVertSet P = walkVertSet Q ∧
          ((∃ (hu : u' = u) (hv : v' = v), Q = P.copy hu.symm hv.symm) ∨
            (∃ (hu : u' = v) (hv : v' = u), Q = P.reverse.copy hu.symm hv.symm)) := by
  have hcenterP : G.center ⊆ walkVertSet P := center_subset_centralPath_of_isTree hT hP.1
  refine ⟨hcenterP, fun u' v' Q hQ ↦ ?_⟩
  have := hT.connected.nonempty
  obtain ⟨c, hc⟩ := G.center_nonempty
  have hne : (walkVertSet P ∩ walkVertSet Q).Nonempty :=
    ⟨c, hcenterP hc, center_subset_centralPath_of_isTree hT hQ.1 hc⟩
  have hPpath := (isCentralPath_iff.mp hP.1).1
  have hQpath := (isCentralPath_iff.mp hQ.1).1
  obtain ⟨R, hR, hRset, _, _⟩ := exists_common_subpath_of_inter_nonempty hT hPpath hQpath hne
  have hRcent := isCentralPath_common_subpath_of_isTree hT hP.1 hQ.1 hR hRset
  have hPR_len := hP.2 _ _ R hRcent
  have hQR_len := hQ.2 _ _ R hRcent
  have hRP_eq := Set.eq_of_subset_of_ncard_le (hRset ▸ Set.inter_subset_left)
    (by rw [ncard_walkVertSet_of_isPath hR, ncard_walkVertSet_of_isPath hPpath]; omega)
    (walkVertSet_finite P)
  have hRQ_eq := Set.eq_of_subset_of_ncard_le (hRset ▸ Set.inter_subset_right)
    (by rw [ncard_walkVertSet_of_isPath hR, ncard_walkVertSet_of_isPath hQpath]; omega)
    (walkVertSet_finite Q)
  have hset : walkVertSet P = walkVertSet Q := hRP_eq.symm.trans hRQ_eq
  exact ⟨hset, eq_or_reverse_of_walkVertSet_eq hT hPpath hQpath hset⟩

/-- Fixed-endpoint uniqueness of minimum-length central paths in a finite tree: any two
minimum-length central paths with the same ordered endpoints `(u, v)` are equal. -/
theorem IsMinCentralPath.eq_of_isTree [Finite V] {G : SimpleGraph V} (hT : G.IsTree) {u v : V}
    {P Q : G.Walk u v} (hP : IsMinCentralPath G P) (hQ : IsMinCentralPath G Q) :
    Q = P := by
  obtain ⟨_, huniq⟩ := cockayne_minCentralPath_contains_center_and_unique hT hP
  obtain ⟨_, (⟨_, _, hcopy⟩ | ⟨huv, _, _⟩)⟩ := huniq u v Q hQ
  · simpa using hcopy
  · subst huv
    exact path_eq_of_isTree hT (isCentralPath_iff.mp hQ.1).1 (isCentralPath_iff.mp hP.1).1

end Cockayne

/-! ### 5. Every Longest Path in a Finite Tree Contains the Minimum-Length Central Path -/

section LongestContainsMinCentral

variable {V : Type*}

private theorem minCentralPath_start_mem_longestPath [Finite V] {G : SimpleGraph V} (hT : G.IsTree)
    {u v a b₀ : V} {P : G.Walk u v} {Pstar : G.Walk a b₀}
    (hP : IsLongestPath G P) (hPstar : IsMinCentralPath G Pstar) : a ∈ walkVertSet P := by
  by_contra ha_not
  have hPstar_path : Pstar.IsPath := (isCentralPath_iff.mp hPstar.1).1
  have := hT.connected.nonempty
  obtain ⟨c, hc⟩ := G.center_nonempty
  have hcP : c ∈ walkVertSet P := center_subset_longestPath_of_isTree hT hP hc
  have hcPstar := (cockayne_minCentralPath_contains_center_and_unique hT hPstar).1 hc
  have hne : (walkVertSet P ∩ walkVertSet Pstar).Nonempty := ⟨c, hcP, hcPstar⟩
  have hab₀ : a ≠ b₀ := fun h ↦ by
    subst h; rw [Walk.Nil.eq_nil (hPstar_path.nil_iff_eq.mpr rfl), walkVertSet_nil,
      Set.mem_singleton_iff] at hcPstar
    exact ha_not (hcPstar ▸ hcP)
  have hpos : 0 < walkEccent G Pstar := walkEccent_pos_of_walkVertSet_ne_univ hT.connected
    fun huniv ↦ ha_not <| by
      have hlen_le := hP.2 a b₀ Pstar hPstar_path
      have hcard_le : (Set.univ : Set V).ncard ≤ (walkVertSet P).ncard := by
        have hcard_star : (walkVertSet Pstar).ncard = (Set.univ : Set V).ncard := by rw [huniv]
        rw [← hcard_star, ncard_walkVertSet_of_isPath hPstar_path, ncard_walkVertSet_of_isPath hP.1]
        omega
      exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) hcard_le Set.univ.toFinite ▸
        Set.mem_univ a
  obtain ⟨R₀, hR, hRset, _, _⟩ := exists_common_subpath_of_inter_nonempty hT hP.1 hPstar_path hne
  have hqX : treePathProj hT hP.1 a ∈ walkVertSet P ∩ walkVertSet Pstar :=
    (Set.inter_comm _ _ ▸ treePathProj_mem_inter_of_mem hT hPstar_path hP.1
      (Set.inter_comm _ _ ▸ hne) (mem_walkVertSet.mpr Pstar.start_mem_support))
  have hx₁X := hRset ▸ mem_walkVertSet.mpr R₀.start_mem_support
  have hx₂X := hRset ▸ mem_walkVertSet.mpr R₀.end_mem_support
  have hax₁ := dist_eq_dist_treePathProj_add hT hP.1 a hx₁X.1
  have hax₂ := dist_eq_dist_treePathProj_add hT hP.1 a hx₂X.1
  have hR_split := (mem_walkVertSet_iff_dist_add_dist hT hR).mp (hRset.symm ▸ hqX)
  set x₁ := treePathProj hT hPstar_path u; set x₂ := treePathProj hT hPstar_path v
  set q := treePathProj hT hP.1 a
  have hq_end : q = x₁ ∨ q = x₂ := by
    rw [dist_comm' x₁ q] at hR_split
    rcases dist_trichotomy_on_path hT hPstar_path hx₁X.2 hx₂X.2 with ⟨hd, _⟩ | ⟨hd, _⟩
    · exact Or.inl ((hT.connected.dist_eq_zero_iff).mp (by omega : G.dist q x₁ = 0))
    · rw [dist_comm' x₂ x₁] at hd
      exact Or.inr ((hT.connected.dist_eq_zero_iff).mp (by omega : G.dist q x₂ = 0))
  obtain ⟨a', _, ha'_dist, ha'_gt⟩ :=
    hPstar.exists_notMem_dist_eq_walkEccent_start hT.connected hab₀ hpos
  have hqa'_gt := ha'_gt q hqX.2 (fun heq ↦ ha_not (heq ▸ hqX.1))
  have hproj_a' : treePathProj hT hP.1 a' = q := by
    have haq' := dist_eq_dist_treePathProj_add hT hP.1 a (treePathProj_mem hT hP.1 a')
    have ha'q := dist_eq_dist_treePathProj_add hT hP.1 a' hqX.1
    set q' := treePathProj hT hP.1 a'
    by_contra hqq'
    have ha'q' : G.dist q a' = G.dist q q' + G.dist q' a' := by
      rw [dist_comm' a' q, dist_comm' q' q, dist_comm' a' q'] at ha'q; omega
    have := dist_eq_of_dist_add_overlap hT (Ne.symm hqq') haq' ha'q'; omega
  have hcontra : ∀ (u₀ v₀ : V) (P₀ : G.Walk u₀ v₀), IsLongestPath G P₀ →
      walkVertSet P₀ = walkVertSet P → treePathProj hT hPstar_path u₀ = q → False := by
    intro u₀ v₀ P₀ hP₀ hset₀ hu₀q
    have hqP₀ : q ∈ walkVertSet P₀ := hset₀ ▸ hqX.1
    have hproj_a'₀ : treePathProj hT hP₀.1 a' = q :=
      (treePathProj_eq_iff hT hP₀.1).mpr (hset₀.symm ▸ (treePathProj_eq_iff hT hP.1).mp hproj_a')
    obtain ⟨Q_a'q, hQ_a'q, _⟩ := hT.connected.exists_path_of_dist a' q
    obtain ⟨Q_qv₀, hQ_qv₀, _⟩ := hT.connected.exists_path_of_dist q v₀
    have ha'v₀ : G.dist a' v₀ = G.dist a' q + G.dist q v₀ :=
      hproj_a'₀ ▸ dist_eq_dist_treePathProj_add hT hP₀.1 a' (mem_walkVertSet.mpr P₀.end_mem_support)
    have hR'_le :=
      hP₀.2 a' v₀ (Q_a'q.append Q_qv₀) (isPath_append_of_dist_eq hT hQ_a'q hQ_qv₀ ha'v₀)
    rw [Walk.length_append, length_eq_dist_of_isTree hT hQ_a'q,
      length_eq_dist_of_isTree hT hQ_qv₀, length_eq_dist_of_isTree hT hP₀.1,
      ← (mem_walkVertSet_iff_dist_add_dist hT hP₀.1).mp hqP₀, dist_comm' a' q] at hR'_le
    have := (hu₀q ▸ dist_treePathProj hT hPstar_path u₀).le.trans (distToSet_le_walkEccent Pstar u₀)
    omega
  rcases hq_end with hqx₁ | hqx₂
  · exact hcontra u v P hP rfl hqx₁.symm
  · exact hcontra v u P.reverse hP.reverse (walkVertSet_reverse P) hqx₂.symm

/-- In any finite tree `G`, the vertex set of a minimum-length central path `Pstar` is contained in
the vertex set of every longest path `P` of `G`. -/
theorem minCentralPath_subset_longestPath_of_isTree [Finite V] {G : SimpleGraph V} (hT : G.IsTree)
    {u v u' v' : V} {P : G.Walk u v} {Pstar : G.Walk u' v'}
    (hP : IsLongestPath G P) (hPstar : IsMinCentralPath G Pstar) :
    walkVertSet Pstar ⊆ walkVertSet P :=
  walkVertSet_subset_of_isTree hT hP.1 (isCentralPath_iff.mp hPstar.1).1
    (minCentralPath_start_mem_longestPath hT hP hPstar)
    (minCentralPath_start_mem_longestPath hT hP hPstar.reverse)

/-- Every longest path in a finite tree is a central path. -/
theorem cor_longest_tree [Finite V] {G : SimpleGraph V} (hT : G.IsTree) :
    HasCentralLongestPaths G := by
  rw [hasCentralLongestPaths_def]
  intro u v P hP
  have := hT.connected.nonempty
  obtain ⟨u', v', Pstar, hPstar⟩ := exists_isMinCentralPath G
  have hsub := minCentralPath_subset_longestPath_of_isTree hT hP hPstar
  have hle : walkEccent G P ≤ pathEccent G :=
    (walkEccent_anti_support fun x hx ↦ mem_walkVertSet.mp (hsub (mem_walkVertSet.mpr hx))).trans
      (isCentralPath_iff.mp hPstar.1).2.le
  exact isCentralPath_iff.mpr ⟨hP.1, le_antisymm hle (pathEccent_le_walkEccent hP.1)⟩

end LongestContainsMinCentral

/-! ### 6. Non-Degenerate Tree Benchmark ($K_{1,3}$) -/

section Benchmark

private theorem claw_two_step {a b d : Fin 1 ⊕ Fin 3}
    (h₁ : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj a b)
    (h₂ : (completeBipartiteGraph (Fin 1) (Fin 3)).Adj b d) : b = Sum.inl 0 ∨ a = d := by
  rcases b with ib | _
  · fin_cases ib; exact Or.inl rfl
  · rcases a with ia | _ <;> rcases d with id_ | _
    · fin_cases ia; fin_cases id_; exact Or.inr rfl
    · simp at h₂
    · simp at h₁
    · simp at h₁

/-- The claw graph $K_{1,3}$ (`completeBipartiteGraph (Fin 1) (Fin 3)`) is a finite tree. -/
theorem isTree_claw : (completeBipartiteGraph (Fin 1) (Fin 3)).IsTree := by
  refine ⟨Connected.of_isUniversal (v := Sum.inl 0) fun w hw ↦ ?_, fun v c hc ↦ ?_⟩
  · rcases w with i | _; · fin_cases i; exact absurd rfl hw
    · simp
  · have h3 := hc.three_le_length
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ w _ hadj₁ c₁ =>
      cases c₁ with
      | nil => simp at h3
      | @cons _ x _ hadj₂ c₂ =>
        cases c₂ with
        | nil => simp at h3
        | @cons _ y _ hadj₃ c₃ =>
          rcases claw_two_step hadj₁ hadj₂ with rfl | rfl
          · rcases claw_two_step hadj₂ hadj₃ with rfl | hwy
            · exact hadj₂.ne rfl
            · have hnodup := hc.support_nodup
              simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons]
                at hnodup
              exact hnodup.1 (Or.inr (hwy ▸ c₃.start_mem_support))
          · have hnodup := (hc.isPath_take (n := 2) (by simp)).support_nodup
            simp [Walk.take] at hnodup

/-- On the claw $K_{1,3}$, the single-vertex walk at the hub `Sum.inl 0` is the unique
minimum-length central path (with length `0 < 2`, strictly contained in every longest path). -/
theorem isMinCentralPath_claw_center :
    IsMinCentralPath (completeBipartiteGraph (Fin 1) (Fin 3))
      (Walk.nil : (completeBipartiteGraph (Fin 1) (Fin 3)).Walk (Sum.inl 0) (Sum.inl 0)) := by
  let G := completeBipartiteGraph (Fin 1) (Fin 3)
  refine ⟨isCentralPath_iff.mpr ⟨Walk.IsPath.nil, ?_⟩, fun _ _ _ _ ↦ Nat.zero_le _⟩
  rw [pathEccent_claw]
  refine le_antisymm (walkEccent_le_iff_exists_mem.mpr fun w ↦ ⟨Sum.inl 0,
    Walk.start_mem_support _, ?_⟩) ?_
  · rcases w with i | j; · fin_cases i; simp
    · exact G.dist_le (by simp [G] : G.Adj (Sum.inr j) (Sum.inl 0)).toWalk
  · simpa [G, pathEccent_claw] using pathEccent_le_walkEccent (G := G)
      (P := (Walk.nil : G.Walk (Sum.inl 0) (Sum.inl 0))) Walk.IsPath.nil

/-- Every longest path of the claw $K_{1,3}$ is a central path. -/
theorem hasCentralLongestPaths_claw :
    HasCentralLongestPaths (completeBipartiteGraph (Fin 1) (Fin 3)) :=
  cor_longest_tree isTree_claw

end Benchmark

end Papers.arxiv_2202_02599
