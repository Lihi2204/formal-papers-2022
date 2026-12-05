module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Davis Issac, Nikhil
   Kumar, Nadym Mallek, Ziena Zeif, "Approximate Max-Flow Min-Multicut Theorem for Graphs of
   Bounded Treewidth", arXiv:2211.06267, https://arxiv.org/abs/2211.06267. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06267.Phase1

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Section 8: Shadow Bounds on Cores and Edges

This module formalizes Section 8 (`main.tex:660-989`) of *Approximate Max-Flow Min-Multicut
Theorem for Graphs of Bounded Treewidth* (`arXiv:2211.06267`):

* **Shadows and strict shadows (`shadow`, `strictShadow`)**: we define `shadow W l a b R` as the
  radius-`b` ball around `R.center` in the shadow-domain `SD_≤(R)` (matching the path-length `≤ b`
  characterization used in Claims 20–21, `main.tex:916, 948`). By the triangle inequality
  (`ball_shadowDomain_subset_shadow`), this contains the radius-`(b - a)` ball around `R.verts`
  from `main.tex:684`, and we include a concrete 2-vertex witness
  (`shadow_ball_strict_subset_center_ball`) showing the inclusion can be strict.
* **Lemmas 15, 16, 17, 18 (`main.tex:715-790`)**: at most `r^2` cores intersect any bag
  (`card_cores_intersecting_bag_le`), non-center bag vertices have strictly lower rank
  (`vertexRank_lt_of_mem_bag_sdiff_center`), existence of an intermediate lower-rank core
  (`exists_between_core_of_shadowDomain_inter`), and shadow-domain inclusion
  (`shadowDomain_subset_of_no_lower_between`, generalized to `R₂.rank ≤ R₁.rank`).
* **Claims 20–21 and Lemma 19 (`main.tex:795-952`)**: unique minimum-rank core in each
  descendant-closed remainder (`unique_min_rank_in_descClosed`), center-intersection for each
  peeled layer (`mem_layer_intersects_center`), and the `r^3` strict-shadow bound
  (`card_strictShadow_cores_le`).
* **Lemma 14 (`lem:edgeVolbound`, `main.tex:664-668, 954-958`)**: each vertex lies in at most
  `r^3 + r` core shadows (`card_shadow_cores_le`), and each edge intersects the shadow of at most
  `2 * r ^ 3 + 2 * r` cores (`card_edge_in_shadow_le`).
-/

namespace Papers.arxiv_2211_06267

open SimpleGraph

public section

section ShadowDefinitions

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}

/-- The rank of a vertex `v` (`main.tex:728-741`): the smallest rank (Phase 1 iteration) among all
cores in `phase1Cores W l a` containing `v`. -/
noncomputable def vertexRank (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a : ℝ) (v : V) : ℕ :=
  sInf {k : ℕ | ∃ R ∈ phase1Cores W l a, v ∈ R.verts ∧ R.rank = k}

/-- Every core containing `v` gives an upper bound on `vertexRank W l a v`. -/
theorem vertexRank_le_of_mem {W : WidthDecomposition G r} {l : Sym2 V → ℝ} {a : ℝ}
    {R : Core W} (hR : R ∈ phase1Cores W l a) {v : V} (hv : v ∈ R.verts) :
    vertexRank W l a v ≤ R.rank :=
  Nat.sInf_le ⟨R, hR, hv, rfl⟩

/-- Some core containing `v` achieves `vertexRank W l a v`. -/
theorem exists_core_rank_eq_vertexRank {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a) (v : V) :
    ∃ R ∈ phase1Cores W l a, v ∈ R.verts ∧ R.rank = vertexRank W l a v := by
  obtain ⟨R, hR, hv⟩ := mem_some_core (W := W) hl ha v
  exact Nat.sInf_mem (s := {k : ℕ | ∃ R ∈ phase1Cores W l a, v ∈ R.verts ∧ R.rank = k})
    ⟨R.rank, R, hR, hv, rfl⟩

omit [Fintype V] in
/-- Core `R₁` is an ancestor of core `R₂` iff `R₁.centerBag` is an ancestor of `R₂.centerBag`
(`main.tex:675`). -/
def IsAncestorCore (W : WidthDecomposition G r) (R₁ R₂ : Core W) : Prop :=
  W.IsAncestor R₁.centerBag R₂.centerBag

omit [Fintype V] in
/-- Characterization of `IsAncestorCore`. -/
theorem isAncestorCore_iff {W : WidthDecomposition G r} {R₁ R₂ : Core W} :
    IsAncestorCore W R₁ R₂ ↔ W.IsAncestor R₁.centerBag R₂.centerBag := by
  rfl

omit [Fintype V] in
/-- Core `R₁` is a strict ancestor of core `R₂` iff `R₁.centerBag` is a strict ancestor of
`R₂.centerBag`. -/
def IsStrictAncestorCore (W : WidthDecomposition G r) (R₁ R₂ : Core W) : Prop :=
  W.IsStrictAncestor R₁.centerBag R₂.centerBag

omit [Fintype V] in
/-- Characterization of `IsStrictAncestorCore`. -/
theorem isStrictAncestorCore_iff {W : WidthDecomposition G r} {R₁ R₂ : Core W} :
    IsStrictAncestorCore W R₁ R₂ ↔ W.IsStrictAncestor R₁.centerBag R₂.centerBag := by
  rfl

/-- The shadow of a core `R`: the radius-`b` ball around `R.center` in the shadow-domain
`SD_≤(R)` (`main.tex:684, 916, 948`). -/
noncomputable def shadow (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a b : ℝ) (R : Core W) :
    Finset V :=
  ball (restrictGraph G (shadowDomainVerts (phase1Cores W l a) R.centerBag R.rank)) l R.center b

/-- The strict shadow of a core `R`: `shadow W l a b R \ R.verts` (`main.tex:686`). -/
noncomputable def strictShadow (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a b : ℝ)
    (R : Core W) : Finset V := by
  classical
  exact shadow W l a b R \ R.verts

/-- Membership characterization for `shadow`. -/
theorem mem_shadow_iff {W : WidthDecomposition G r} {l : Sym2 V → ℝ} {a b : ℝ} {R : Core W}
    {v : V} :
    v ∈ shadow W l a b R ↔
      setDist (restrictGraph G (shadowDomainVerts (phase1Cores W l a) R.centerBag R.rank)) l
        R.center v ≤ (b : WithTop ℝ) :=
  mem_ball_iff

/-- Membership characterization for `strictShadow`. -/
theorem mem_strictShadow_iff {W : WidthDecomposition G r} {l : Sym2 V → ℝ} {a b : ℝ} {R : Core W}
    {v : V} :
    v ∈ strictShadow W l a b R ↔ v ∈ shadow W l a b R ∧ v ∉ R.verts := by
  classical
  simp [strictShadow]

/-- Every vertex of `shadow W l a b R` lies in the shadow-domain of `R`. -/
theorem shadow_subset_shadowDomain {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a b : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) :
    (shadow W l a b R : Set V) ⊆ shadowDomainVerts (phase1Cores W l a) R.centerBag R.rank := by
  have hsub : (R.center : Set V) ⊆ shadowDomainVerts (phase1Cores W l a) R.centerBag R.rank :=
    fun v hv ↦ verts_subset_shadowDomain hl ha hR (center_subset_verts hl ha hR hv)
  exact ball_restrictGraph_subset hsub b

/-- Every vertex of `shadow W l a b R` lies in `W.subtreeVerts R.centerBag`. -/
theorem shadow_subset_subtreeVerts {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a b : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) :
    shadow W l a b R ⊆ W.subtreeVerts R.centerBag := fun _ hv ↦
  (mem_shadowDomainVerts_iff.mp (shadow_subset_shadowDomain hl ha hR hv)).1

/-- For `a ≤ b`, every core `R` is contained in its shadow `shadow W l a b R`. -/
theorem verts_subset_shadow {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {R : Core W} (hR : R ∈ phase1Cores W l a) :
    R.verts ⊆ shadow W l a b R := by
  rw [verts_eq_ball_shadowDomain hl ha hR]
  exact ball_mono_radius R.center hab

/-- For `a ≤ b`, the radius-`(b - a)` ball around `R.verts` inside the shadow-domain of `R`
(the definition in `main.tex:684`) is contained in `shadow W l a b R`. -/
theorem ball_shadowDomain_subset_shadow {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a b : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) :
    ball (restrictGraph G (shadowDomainVerts (phase1Cores W l a) R.centerBag R.rank)) l
        R.verts (b - a) ⊆ shadow W l a b R := by
  set H := restrictGraph G (shadowDomainVerts (phase1Cores W l a) R.centerBag R.rank)
  have hlH : IsNonnegEdgeWeight H l := hl.restrictGraph _
  intro v hv
  rw [mem_ball_iff, setDist_le_coe_iff] at hv
  obtain ⟨y, hyR, hyv⟩ := hv
  rw [verts_eq_ball_shadowDomain hl ha hR, mem_ball_iff, setDist_le_coe_iff] at hyR
  obtain ⟨x, hxC, hxy⟩ := hyR
  rw [mem_shadow_iff]
  have htri := weightedDist_triangle hlH x y v
  have hsum : weightedDist H l x y + weightedDist H l y v ≤ ((a + (b - a) : ℝ) : WithTop ℝ) := by
    rw [WithTop.coe_add]
    exact add_le_add hxy hyv
  have hba : a + (b - a) = b := by ring
  rw [hba] at hsum
  exact (setDist_le_of_mem hxC v).trans (htri.trans hsum)

end ShadowDefinitions

section StructuralShadowLemmas

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}

omit [Fintype V] in
/-- Prefix walk extraction: any walk `p : H.Walk u v` visiting `w` has a prefix walk from `u` to
`w` of length at most `walkLength l p`. -/
private theorem exists_prefix_walk_of_mem_support {H : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight H l) {u v w : V} (p : H.Walk u v) (hw : w ∈ p.support) :
    ∃ q : H.Walk u w, walkLength l q ≤ walkLength l p := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact ⟨Walk.nil, le_rfl⟩
  | cons hadj rest ih =>
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨Walk.nil, by
        rw [walkLength_nil, walkLength_cons]
        linarith [hl.apply hadj, walkLength_nonneg l (isNonnegEdgeWeight_iff.mp hl) rest]⟩
    · obtain ⟨q, hq⟩ := ih hw'
      exact ⟨Walk.cons hadj q, by rw [walkLength_cons, walkLength_cons]; linarith⟩

/-- **Lemma 15 (`lem:coresinabag`, `main.tex:715-723`)**: the number of Phase-1 cores intersecting
any given bag `B` is at most `r ^ 2`. -/
theorem card_cores_intersecting_bag_le {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a) (B : Fin (W.numBags + 1)) :
    (by classical
      exact ((phase1Cores W l a).toFinset.filter (fun R ↦ ¬ Disjoint R.verts (W.bag B))).card) ≤
      r ^ 2 := by
  classical
  set I := (phase1Cores W l a).toFinset.filter (fun R ↦ ¬ Disjoint R.verts (W.bag B))
  have hpick : ∀ R : I, ∃ v : V, v ∈ R.1.verts ∧ v ∈ W.bag B := fun R ↦ by
    have hnd : ¬ Disjoint R.1.verts (W.bag B) := (Finset.mem_filter.mp R.2).2
    exact Finset.not_disjoint_iff.mp hnd
  let f : I → Fin r × {v : V // v ∈ W.bag B} := fun R ↦
    let hRmem : R.1 ∈ phase1Cores W l a := List.mem_toFinset.mp (Finset.mem_filter.mp R.2).1
    let hrk := rank_pos_and_le hl ha hRmem
    (⟨R.1.rank - 1, by omega⟩, ⟨(hpick R).choose, (hpick R).choose_spec.2⟩)
  have hf_inj : Function.Injective f := by
    intro R₁ R₂ heq
    have hR₁ : R₁.1 ∈ phase1Cores W l a := List.mem_toFinset.mp (Finset.mem_filter.mp R₁.2).1
    have hR₂ : R₂.1 ∈ phase1Cores W l a := List.mem_toFinset.mp (Finset.mem_filter.mp R₂.2).1
    have hrk₁ := rank_pos_and_le hl ha hR₁
    have hrk₂ := rank_pos_and_le hl ha hR₂
    have hrank_sub : R₁.1.rank - 1 = R₂.1.rank - 1 :=
      congrArg (fun p : Fin r × {v : V // v ∈ W.bag B} ↦ p.1.val) heq
    have hrank_eq : R₁.1.rank = R₂.1.rank := by omega
    have hv_eq : (hpick R₁).choose = (hpick R₂).choose :=
      congrArg (fun p : Fin r × {v : V // v ∈ W.bag B} ↦ p.2.val) heq
    have hv₁ : (hpick R₁).choose ∈ R₁.1.verts := (hpick R₁).choose_spec.1
    have hv₂ : (hpick R₁).choose ∈ R₂.1.verts := hv_eq ▸ (hpick R₂).choose_spec.1
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (cores_disjoint_of_same_rank hl ha hR₁ hR₂ hrank_eq hne) hv₁ hv₂
  have hcard : Fintype.card I ≤ Fintype.card (Fin r × {v : V // v ∈ W.bag B}) :=
    Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hcard
  have hbag_le : (W.bag B).card ≤ r := W.card_bag_le B
  calc I.card ≤ r * (W.bag B).card := hcard
    _ ≤ r * r := Nat.mul_le_mul_left r hbag_le
    _ = r ^ 2 := (sq r).symm

/-- Corollary of Lemma 15: any subset `S` of Phase-1 cores whose elements all intersect a bag `B`
has cardinality at most `r ^ 2`. -/
theorem card_subset_intersecting_bag_le {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a) (B : Fin (W.numBags + 1))
    {S : Finset (Core W)}
    (hS_sub : ∀ R ∈ S, R ∈ phase1Cores W l a)
    (hS_int : ∀ R ∈ S, ¬ Disjoint R.verts (W.bag B)) :
    S.card ≤ r ^ 2 := by
  classical
  have hsub : S ⊆ (phase1Cores W l a).toFinset.filter (fun R ↦ ¬ Disjoint R.verts (W.bag B)) := by
    intro R hR
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hS_sub R hR), hS_int R hR⟩
  exact (Finset.card_le_card hsub).trans (card_cores_intersecting_bag_le hl ha B)

/-- **Lemma 16 (`lem:noncentervertices`, `main.tex:726-741`)**: if `B = R.centerBag` contains the
center of a core `R` of rank `i`, then every vertex in `B \ R.center` has vertex-rank strictly
less than `i`. -/
theorem vertexRank_lt_of_mem_bag_sdiff_center {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R : Core W} (hR : R ∈ phase1Cores W l a) {v : V}
    (hvB : v ∈ W.bag R.centerBag) (hvnot : v ∉ R.center) :
    vertexRank W l a v < R.rank := by
  obtain ⟨R', hR', hrk, hv'⟩ := exists_lower_rank_core_of_mem_bag_sdiff_center hl ha hR hvB hvnot
  exact lt_of_le_of_lt (vertexRank_le_of_mem hR' hv') hrk

/-- **Lemma 17 (`lem:corewithhigherrank`, `main.tex:753-766`)**: if `R₁` is an ancestor of `R₂`
with `R₂.rank ≤ R₁.rank` and some `x ∈ W.bag R₂.centerBag \ R₂.center` lies in the shadow-domain
of `R₁`, then there exists a core `R₃` strictly between `R₁` and `R₂` with `R₃.rank < R₂.rank`
and `x ∈ R₃.verts`. -/
theorem exists_between_core_of_shadowDomain_inter {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R₁ R₂ : Core W} (hR₁ : R₁ ∈ phase1Cores W l a) (hR₂ : R₂ ∈ phase1Cores W l a)
    (hrk : R₂.rank ≤ R₁.rank) (hanc : W.IsAncestor R₁.centerBag R₂.centerBag)
    {x : V} (hx_sd : x ∈ shadowDomainVerts (phase1Cores W l a) R₁.centerBag R₁.rank)
    (hxB : x ∈ W.bag R₂.centerBag) (hxnot : x ∉ R₂.center) :
    ∃ R₃ ∈ phase1Cores W l a,
      W.IsStrictAncestor R₁.centerBag R₃.centerBag ∧
      W.IsStrictAncestor R₃.centerBag R₂.centerBag ∧
      R₃.rank < R₂.rank ∧ x ∈ R₃.verts := by
  obtain ⟨R₃, hR₃, hrk₃, hx₃⟩ :=
    exists_lower_rank_core_of_mem_bag_sdiff_center hl ha hR₂ hxB hxnot
  have hanc₃₂ : W.IsAncestor R₃.centerBag R₂.centerBag := by
    have hsub := verts_subset_subtreeVerts hl ha hR₃ hx₃
    rw [W.mem_subtreeVerts_iff, W.bagOf_eq_of_mem hxB] at hsub
    exact hsub
  have hne₃₂ : R₃.centerBag ≠ R₂.centerBag := by
    intro heq
    have := centerBag_injective hl ha hR₃ hR₂ heq
    subst this
    exact (lt_irrefl _ hrk₃).elim
  have hstrict₃₂ : W.IsStrictAncestor R₃.centerBag R₂.centerBag :=
    W.isStrictAncestor_iff.mpr ⟨hanc₃₂, hne₃₂⟩
  have hne₁₃ : R₁.centerBag ≠ R₃.centerBag := by
    intro heq
    have := centerBag_injective hl ha hR₁ hR₃ heq
    subst this
    omega
  have hanc₁₃ : W.IsAncestor R₁.centerBag R₃.centerBag := by
    rcases W.isAncestor_total_of_common_descendant hanc hanc₃₂ with h13 | h31
    · exact h13
    · exfalso
      have hstrict₃₁ : W.IsStrictAncestor R₃.centerBag R₁.centerBag :=
        W.isStrictAncestor_iff.mpr ⟨h31, hne₁₃.symm⟩
      exact (mem_shadowDomainVerts_iff.mp hx_sd).2 R₃ hR₃ hstrict₃₁ (hrk₃.le.trans hrk) hx₃
  exact ⟨R₃, hR₃, W.isStrictAncestor_iff.mpr ⟨hanc₁₃, hne₁₃⟩, hstrict₃₂, hrk₃, hx₃⟩

/-- **Lemma 18 (`lem:shadowGraphInclusion`, `main.tex:770-790`, generalized to
`R₂.rank ≤ R₁.rank`)**: if `R₁` is a strict ancestor of `R₂` with `R₂.rank ≤ R₁.rank` and no
core strictly between `R₁` and `R₂` has rank strictly smaller than `R₂.rank`, then every vertex
of `V[T_{centerBag(R₂)}]` in the shadow-domain of `R₁` also lies in the shadow-domain of `R₂`. -/
theorem shadowDomain_subset_of_no_lower_between {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a)
    {R₁ R₂ : Core W} (hR₁ : R₁ ∈ phase1Cores W l a) (hR₂ : R₂ ∈ phase1Cores W l a)
    (hrk : R₂.rank ≤ R₁.rank) (hanc : W.IsStrictAncestor R₁.centerBag R₂.centerBag)
    (hno : ∀ R₃ ∈ phase1Cores W l a,
      W.IsStrictAncestor R₁.centerBag R₃.centerBag →
      W.IsStrictAncestor R₃.centerBag R₂.centerBag → R₂.rank ≤ R₃.rank)
    {w : V} (hw_sub : w ∈ W.subtreeVerts R₂.centerBag)
    (hw_sd₁ : w ∈ shadowDomainVerts (phase1Cores W l a) R₁.centerBag R₁.rank) :
    w ∈ shadowDomainVerts (phase1Cores W l a) R₂.centerBag R₂.rank := by
  refine mem_shadowDomainVerts_iff.mpr ⟨hw_sub, fun R₃ hR₃ hstrict₃₂ hrk₃₂ hw₃ ↦ ?_⟩
  rcases W.isAncestor_total_of_common_descendant hanc.isAncestor hstrict₃₂.isAncestor with h13 | h31
  · -- `R₁` is an ancestor of `R₃`, and `R₃` is a strict ancestor of `R₂`.
    have hrk₃_eq : R₃.rank = R₂.rank := by
      by_cases h13eq : R₁.centerBag = R₃.centerBag
      · have hReq := centerBag_injective hl ha hR₁ hR₃ h13eq
        subst hReq
        omega
      · have hstrict₁₃ : W.IsStrictAncestor R₁.centerBag R₃.centerBag :=
          W.isStrictAncestor_iff.mpr ⟨h13, h13eq⟩
        have hge := hno R₃ hR₃ hstrict₁₃ hstrict₃₂
        omega
    -- Since `w ∈ R₃.verts ∩ V[T_{B₂}]`, the walk inside `R₃` from `R₃.center` to `w` visits `B₂`.
    rw [verts_eq_ball_shadowDomain hl ha hR₃, mem_ball_iff, setDist_le_coe_iff] at hw₃
    obtain ⟨y, hyC, hyw⟩ := hw₃
    have hlSD₃ := hl.restrictGraph (shadowDomainVerts (phase1Cores W l a) R₃.centerBag R₃.rank)
    rw [weightedDist_le_coe_iff_exists_walk hlSD₃] at hyw
    obtain ⟨q, hq_len⟩ := hyw
    have hyB : y ∈ W.bag R₃.centerBag := (center_subset_bag hl ha hR₃).2 hyC
    have hy_not_sub : ¬ W.IsAncestor R₂.centerBag (W.bagOf y) := by
      rw [W.bagOf_eq_of_mem hyB]
      intro h23
      exact hstrict₃₂.ne (hstrict₃₂.isAncestor.antisymm h23)
    have hw_anc : W.IsAncestor R₂.centerBag (W.bagOf w) := W.mem_subtreeVerts_iff.mp hw_sub
    have hqG_sup : (q.map (Hom.ofLE (restrictGraph_le G _))).support = q.support := by
      simp
    obtain ⟨c, hc_supG, hcB⟩ := W.walk_intersects_bag_of_not_mem_subtreeVerts
      (q.map (Hom.ofLE (restrictGraph_le G _))) hy_not_sub hw_anc
    rw [hqG_sup] at hc_supG
    -- Every vertex of `q.support` lies in `SD_≤(R₃)`, and prefix length `≤ a` puts `c ∈ R₃.verts`.
    have hy_sd₃ : y ∈ shadowDomainVerts (phase1Cores W l a) R₃.centerBag R₃.rank :=
      verts_subset_shadowDomain hl ha hR₃ (center_subset_verts hl ha hR₃ hyC)
    have hc_sd₃ : c ∈ shadowDomainVerts (phase1Cores W l a) R₃.centerBag R₃.rank :=
      mem_of_mem_walk_support_restrictGraph q hy_sd₃ c hc_supG
    obtain ⟨q_pre, hq_pre_len⟩ := exists_prefix_walk_of_mem_support hlSD₃ q hc_supG
    have hcR₃ : c ∈ R₃.verts := by
      rw [verts_eq_ball_shadowDomain hl ha hR₃, mem_ball_iff]
      exact (setDist_le_of_mem hyC c).trans
        ((weightedDist_le_walkLength hlSD₃ q_pre).trans
          (WithTop.coe_le_coe.mpr (hq_pre_len.trans hq_len)))
    have hne₃₂ : R₃ ≠ R₂ := fun heq ↦ hstrict₃₂.ne (congrArg Core.centerBag heq)
    have hc_not_C₂ : c ∉ R₂.center := fun hcC₂ ↦
      Finset.disjoint_left.mp (cores_disjoint_of_same_rank hl ha hR₃ hR₂ hrk₃_eq hne₃₂)
        hcR₃ (center_subset_verts hl ha hR₂ hcC₂)
    -- Apply Lemma 16 to `(R₃, R₂)` at `c ∈ SD_≤(R₃) ∩ (B₂ \ R₂.center)`.
    obtain ⟨R₄, hR₄, hstrict₃₄, hstrict₄₂, hrk₄₂, _⟩ :=
      exists_between_core_of_shadowDomain_inter hl ha hR₃ hR₂ hrk₃_eq.ge
        hstrict₃₂.isAncestor hc_sd₃ hcB hc_not_C₂
    have hstrict₁₄ : W.IsStrictAncestor R₁.centerBag R₄.centerBag := by
      refine W.isStrictAncestor_iff.mpr ⟨h13.trans hstrict₃₄.isAncestor, fun heq ↦ ?_⟩
      have h31 : W.IsAncestor R₃.centerBag R₁.centerBag := heq ▸ hstrict₃₄.isAncestor
      exact hstrict₃₄.ne ((h13.antisymm h31) ▸ heq)
    exact absurd (hno R₄ hR₄ hstrict₁₄ hstrict₄₂) (not_le_of_gt hrk₄₂)
  · -- `R₃` is an ancestor of `R₁`.
    by_cases h31eq : R₃.centerBag = R₁.centerBag
    · -- `R₃ = R₁`, impossible unless `R₁.rank = R₂.rank`, handled identically to the `h13` branch!
      have hReq := centerBag_injective hl ha hR₃ hR₁ h31eq
      subst hReq
      have hrk₃_eq : R₃.rank = R₂.rank := by omega
      rw [verts_eq_ball_shadowDomain hl ha hR₃, mem_ball_iff, setDist_le_coe_iff] at hw₃
      obtain ⟨y, hyC, hyw⟩ := hw₃
      have hlSD₃ := hl.restrictGraph (shadowDomainVerts (phase1Cores W l a) R₃.centerBag R₃.rank)
      rw [weightedDist_le_coe_iff_exists_walk hlSD₃] at hyw
      obtain ⟨q, hq_len⟩ := hyw
      have hyB : y ∈ W.bag R₃.centerBag := (center_subset_bag hl ha hR₃).2 hyC
      have hy_not_sub : ¬ W.IsAncestor R₂.centerBag (W.bagOf y) := by
        rw [W.bagOf_eq_of_mem hyB]
        intro h23
        exact hstrict₃₂.ne (hstrict₃₂.isAncestor.antisymm h23)
      have hw_anc : W.IsAncestor R₂.centerBag (W.bagOf w) := W.mem_subtreeVerts_iff.mp hw_sub
      have hqG_sup : (q.map (Hom.ofLE (restrictGraph_le G _))).support = q.support := by simp
      obtain ⟨c, hc_supG, hcB⟩ := W.walk_intersects_bag_of_not_mem_subtreeVerts
        (q.map (Hom.ofLE (restrictGraph_le G _))) hy_not_sub hw_anc
      rw [hqG_sup] at hc_supG
      have hy_sd₃ : y ∈ shadowDomainVerts (phase1Cores W l a) R₃.centerBag R₃.rank :=
        verts_subset_shadowDomain hl ha hR₃ (center_subset_verts hl ha hR₃ hyC)
      have hc_sd₃ : c ∈ shadowDomainVerts (phase1Cores W l a) R₃.centerBag R₃.rank :=
        mem_of_mem_walk_support_restrictGraph q hy_sd₃ c hc_supG
      obtain ⟨q_pre, hq_pre_len⟩ := exists_prefix_walk_of_mem_support hlSD₃ q hc_supG
      have hcR₃ : c ∈ R₃.verts := by
        rw [verts_eq_ball_shadowDomain hl ha hR₃, mem_ball_iff]
        exact (setDist_le_of_mem hyC c).trans
          ((weightedDist_le_walkLength hlSD₃ q_pre).trans
            (WithTop.coe_le_coe.mpr (hq_pre_len.trans hq_len)))
      have hne₃₂ : R₃ ≠ R₂ := fun heq ↦ hstrict₃₂.ne (congrArg Core.centerBag heq)
      have hc_not_C₂ : c ∉ R₂.center := fun hcC₂ ↦
        Finset.disjoint_left.mp (cores_disjoint_of_same_rank hl ha hR₃ hR₂ hrk₃_eq hne₃₂)
          hcR₃ (center_subset_verts hl ha hR₂ hcC₂)
      obtain ⟨R₄, hR₄, hstrict₃₄, hstrict₄₂, hrk₄₂, _⟩ :=
        exists_between_core_of_shadowDomain_inter hl ha hR₃ hR₂ hrk₃_eq.ge
          hstrict₃₂.isAncestor hc_sd₃ hcB hc_not_C₂
      exact absurd (hno R₄ hR₄ hstrict₃₄ hstrict₄₂) (not_le_of_gt hrk₄₂)
    · -- `R₃` is a strict ancestor of `R₁` with `R₃.rank ≤ R₁.rank`, contradicting `hw_sd₁`.
      exact (mem_shadowDomainVerts_iff.mp hw_sd₁).2 R₃ hR₃
        (W.isStrictAncestor_iff.mpr ⟨h31, h31eq⟩) (hrk₃₂.trans hrk) hw₃

/-- Shared shadow-crossing dichotomy underlying Claims 20 and 21 (`main.tex:880-952`):
if `b = 2 * a`, `R₁` is a strict ancestor of `R₂` with `R₂.rank ≤ R₁.rank`, `u` lies in the
strict shadow of both `R₁` and `R₂`, and `R₁.verts` is disjoint from `R₂.center`, then there
exists a core `R₃` strictly between `R₁` and `R₂` of rank `< R₂.rank` whose strict shadow also
contains `u`. -/
private theorem exists_lower_strictShadow_between_of_disjoint_center
    {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a b : ℝ} (ha : 0 ≤ a) (hba : b = 2 * a)
    {R₁ R₂ : Core W} (hR₁ : R₁ ∈ phase1Cores W l a) (hR₂ : R₂ ∈ phase1Cores W l a)
    (hrk : R₂.rank ≤ R₁.rank) (hanc : W.IsStrictAncestor R₁.centerBag R₂.centerBag)
    {u : V} (hu₁ : u ∈ strictShadow W l a b R₁) (hu₂ : u ∈ strictShadow W l a b R₂)
    (hdisj : Disjoint R₁.verts R₂.center) :
    ∃ R₃ ∈ phase1Cores W l a,
      W.IsStrictAncestor R₁.centerBag R₃.centerBag ∧
      W.IsStrictAncestor R₃.centerBag R₂.centerBag ∧
      R₃.rank < R₂.rank ∧ u ∈ strictShadow W l a b R₃ := by
  classical
  set cores := phase1Cores W l a
  have hu₁_sh : u ∈ shadow W l a b R₁ := (mem_strictShadow_iff.mp hu₁).1
  have hu₂_sh : u ∈ shadow W l a b R₂ := (mem_strictShadow_iff.mp hu₂).1
  have hu₂_not : u ∉ R₂.verts := (mem_strictShadow_iff.mp hu₂).2
  have hu₂_sd : u ∈ shadowDomainVerts cores R₂.centerBag R₂.rank :=
    shadow_subset_shadowDomain hl ha hR₂ hu₂_sh
  have hu_anc₂ : W.IsAncestor R₂.centerBag (W.bagOf u) :=
    W.mem_subtreeVerts_iff.mp (mem_shadowDomainVerts_iff.mp hu₂_sd).1
  -- Extract a walk `Z` of length `≤ b` from `y₁ ∈ R₁.center` to `u` inside `SD_≤(R₁)`.
  rw [mem_shadow_iff, setDist_le_coe_iff] at hu₁_sh
  obtain ⟨y₁, hy₁C, hy₁u⟩ := hu₁_sh
  have hlSD₁ := hl.restrictGraph (shadowDomainVerts cores R₁.centerBag R₁.rank)
  rw [weightedDist_le_coe_iff_exists_walk hlSD₁] at hy₁u
  obtain ⟨Z, hZ_len⟩ := hy₁u
  have hy₁_sd : y₁ ∈ shadowDomainVerts cores R₁.centerBag R₁.rank :=
    verts_subset_shadowDomain hl ha hR₁ (center_subset_verts hl ha hR₁ hy₁C)
  have hZ_sd : ∀ w ∈ Z.support, w ∈ shadowDomainVerts cores R₁.centerBag R₁.rank :=
    mem_of_mem_walk_support_restrictGraph Z hy₁_sd
  have hZG_sup : (Z.map (Hom.ofLE (restrictGraph_le G _))).support = Z.support := by simp
  have hZG_len : walkLength l (Z.map (Hom.ofLE (restrictGraph_le G _))) = walkLength l Z :=
    walkLength_map_ofLE (restrictGraph_le G _) l Z
  have hy₁B : y₁ ∈ W.bag R₁.centerBag := (center_subset_bag hl ha hR₁).2 hy₁C
  -- Candidate set of cores strictly between `R₁` and `R₂` with rank `< R₂.rank`.
  let Cand : Finset (Core W) := cores.toFinset.filter fun R₃ ↦
    W.IsStrictAncestor R₁.centerBag R₃.centerBag ∧
    W.IsStrictAncestor R₃.centerBag R₂.centerBag ∧
    R₃.rank < R₂.rank
  by_cases hCand : Cand.Nonempty
  · -- Case A: pick `R₃ ∈ Cand` minimizing `W.level R₃.centerBag`.
    obtain ⟨R₃, hR₃C, hR₃min⟩ := Cand.exists_min_image (fun R ↦ W.level R.centerBag) hCand
    rcases Finset.mem_filter.mp hR₃C with ⟨hR₃m, hstrict₁₃, hstrict₃₂, hrk₃₂⟩
    have hR₃ : R₃ ∈ cores := List.mem_toFinset.mp hR₃m
    have hno₁₃ : ∀ R₄ ∈ cores,
        W.IsStrictAncestor R₁.centerBag R₄.centerBag →
        W.IsStrictAncestor R₄.centerBag R₃.centerBag → R₃.rank ≤ R₄.rank := by
      intro R₄ hR₄ h14 h43
      by_contra hlt
      push Not at hlt
      have h42 : W.IsStrictAncestor R₄.centerBag R₂.centerBag := by
        refine W.isStrictAncestor_iff.mpr ⟨h43.isAncestor.trans hstrict₃₂.isAncestor, fun heq ↦ ?_⟩
        exact h43.ne (h43.isAncestor.antisymm (heq ▸ hstrict₃₂.isAncestor))
      have hR₄C : R₄ ∈ Cand := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hR₄, h14, h42, hlt.trans hrk₃₂⟩
      exact absurd h43.level_lt (not_lt_of_ge (hR₃min R₄ hR₄C))
    -- Split `Z` at its last visit `x ∈ W.bag R₃.centerBag`.
    have hy₁_not₃ : ¬ W.IsAncestor R₃.centerBag (W.bagOf y₁) := by
      rw [W.bagOf_eq_of_mem hy₁B]
      intro h31
      exact hstrict₁₃.ne (hstrict₁₃.isAncestor.antisymm h31)
    have hu_anc₃ : W.IsAncestor R₃.centerBag (W.bagOf u) := hstrict₃₂.isAncestor.trans hu_anc₂
    obtain ⟨x, p₁, p₂, hxB₃, _, hp₂_sup, hp₂_anc, hplen⟩ :=
      W.exists_split_last_bag l (Z.map (Hom.ofLE (restrictGraph_le G _)))
        (Or.inr hy₁_not₃) hu_anc₃
    have hx_sd₁ : x ∈ shadowDomainVerts cores R₁.centerBag R₁.rank :=
      hZ_sd x (hZG_sup ▸ hp₂_sup x p₂.start_mem_support)
    have hxC₃ : x ∈ R₃.center := by
      by_contra hxnot
      obtain ⟨R₄, hR₄, h14, h43, hrk₄₃, _⟩ :=
        exists_between_core_of_shadowDomain_inter hl ha hR₁ hR₃
          (hrk₃₂.le.trans hrk) hstrict₁₃.isAncestor hx_sd₁ hxB₃ hxnot
      exact absurd (hno₁₃ R₄ hR₄ h14 h43) (not_le_of_gt hrk₄₃)
    -- Every vertex on `p₂` lies in `V[T_{B₃}] ∩ SD_≤(R₁) ⊆ SD_≤(R₃)` by Lemma 17.
    have hp₂_sd₃ : ∀ w ∈ p₂.support, w ∈ shadowDomainVerts cores R₃.centerBag R₃.rank := by
      intro w hw
      exact shadowDomain_subset_of_no_lower_between hl ha hR₁ hR₃
        (hrk₃₂.le.trans hrk) hstrict₁₃ hno₁₃
        (W.mem_subtreeVerts_iff.mpr (hp₂_anc w hw))
        (hZ_sd w (hZG_sup ▸ hp₂_sup w hw))
    let p₂' := walkToRestrictGraph p₂ hp₂_sd₃
    have hp₂'_len : walkLength l p₂' ≤ b := by
      rw [walkLength_walkToRestrictGraph]
      have hp₁_nn : 0 ≤ walkLength l p₁ := walkLength_nonneg l (isNonnegEdgeWeight_iff.mp hl) p₁
      linarith [hplen, hZG_len, hZ_len]
    have hu_sh₃ : u ∈ shadow W l a b R₃ := by
      rw [mem_shadow_iff]
      exact (setDist_le_of_mem hxC₃ u).trans
        ((weightedDist_le_walkLength (hl.restrictGraph _) p₂').trans
          (WithTop.coe_le_coe.mpr hp₂'_len))
    have hu_not₃ : u ∉ R₃.verts := (mem_shadowDomainVerts_iff.mp hu₂_sd).2 R₃ hR₃ hstrict₃₂ hrk₃₂.le
    exact ⟨R₃, hR₃, hstrict₁₃, hstrict₃₂, hrk₃₂, mem_strictShadow_iff.mpr ⟨hu_sh₃, hu_not₃⟩⟩
  · -- Case B: no candidate exists; split `Z` at its last visit to `B₂` for `walkLength Z > b`.
    exfalso
    have hno₁₂ : ∀ R₃ ∈ cores,
        W.IsStrictAncestor R₁.centerBag R₃.centerBag →
        W.IsStrictAncestor R₃.centerBag R₂.centerBag → R₂.rank ≤ R₃.rank := by
      intro R₃ hR₃ h13 h32
      by_contra hlt
      push Not at hlt
      exact hCand ⟨R₃, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hR₃, h13, h32, hlt⟩⟩
    have hy₁_not₂ : ¬ W.IsAncestor R₂.centerBag (W.bagOf y₁) := by
      rw [W.bagOf_eq_of_mem hy₁B]
      intro h21
      exact hanc.ne (hanc.isAncestor.antisymm h21)
    obtain ⟨x, p₁, p₂, hxB₂, hp₁_sup, hp₂_sup, hp₂_anc, hplen⟩ :=
      W.exists_split_last_bag l (Z.map (Hom.ofLE (restrictGraph_le G _)))
        (Or.inr hy₁_not₂) hu_anc₂
    have hx_sd₁ : x ∈ shadowDomainVerts cores R₁.centerBag R₁.rank :=
      hZ_sd x (hZG_sup ▸ hp₂_sup x p₂.start_mem_support)
    have hxC₂ : x ∈ R₂.center := by
      by_contra hxnot
      obtain ⟨R₃, hR₃, h13, h32, hrk₃₂, _⟩ :=
        exists_between_core_of_shadowDomain_inter hl ha hR₁ hR₂
          hrk hanc.isAncestor hx_sd₁ hxB₂ hxnot
      exact absurd (hno₁₂ R₃ hR₃ h13 h32) (not_le_of_gt hrk₃₂)
    have hx_not₁ : x ∉ R₁.verts := Finset.disjoint_right.mp hdisj hxC₂
    have hp₁_sd₁ : ∀ w ∈ p₁.support, w ∈ shadowDomainVerts cores R₁.centerBag R₁.rank :=
      fun w hw ↦ hZ_sd w (hZG_sup ▸ hp₁_sup w hw)
    have hp₁_gt : a < walkLength l p₁ := by
      have hgt := exit_shadowDomain_walkLength_gt hl ha hR₁ hy₁C hx_not₁
        (walkToRestrictGraph p₁ hp₁_sd₁)
      rwa [walkLength_walkToRestrictGraph] at hgt
    have hp₂_sd₂ : ∀ w ∈ p₂.support, w ∈ shadowDomainVerts cores R₂.centerBag R₂.rank := by
      intro w hw
      exact shadowDomain_subset_of_no_lower_between hl ha hR₁ hR₂ hrk hanc hno₁₂
        (W.mem_subtreeVerts_iff.mpr (hp₂_anc w hw))
        (hZ_sd w (hZG_sup ▸ hp₂_sup w hw))
    have hp₂_gt : a < walkLength l p₂ := by
      have hgt := exit_shadowDomain_walkLength_gt hl ha hR₂ hxC₂ hu₂_not
        (walkToRestrictGraph p₂ hp₂_sd₂)
      rwa [walkLength_walkToRestrictGraph] at hgt
    linarith [hplen, hZG_len, hZ_len, hba]

end StructuralShadowLemmas

section StrictShadowAndEdgeBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}

/-- A subset `S` of cores whose strict shadow contains `u` is descendant-closed (matching the
peeled remainders `\barC_{j-1}` of Lemma 19, `main.tex:859-877`). -/
def IsDescClosedInStrictShadow (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a b : ℝ) (u : V)
    (S : Finset (Core W)) : Prop :=
  (∀ R ∈ S, R ∈ phase1Cores W l a ∧ u ∈ strictShadow W l a b R) ∧
    ∀ R₁ ∈ S, ∀ R₂ ∈ phase1Cores W l a,
      u ∈ strictShadow W l a b R₂ → W.IsAncestor R₁.centerBag R₂.centerBag → R₂ ∈ S

/-- **Claim 20 (`lem:oner_j`, `main.tex:880-923`)**: in any descendant-closed remainder `S` of
cores whose strict shadow contains `u`, there is at most one core attaining the minimum rank
`r_min` in `S`. -/
theorem unique_min_rank_in_descClosed {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a b : ℝ} (ha : 0 ≤ a) (hba : b = 2 * a)
    {u : V} {S : Finset (Core W)}
    (hS : IsDescClosedInStrictShadow W l a b u S)
    {r_min : ℕ} (hmin : ∀ R ∈ S, r_min ≤ R.rank)
    {R₁ R₂ : Core W} (h₁ : R₁ ∈ S) (h₂ : R₂ ∈ S)
    (hr₁ : R₁.rank = r_min) (hr₂ : R₂.rank = r_min) : R₁ = R₂ := by
  by_contra hne
  obtain ⟨hR₁, hu₁⟩ := hS.1 R₁ h₁
  obtain ⟨hR₂, hu₂⟩ := hS.1 R₂ h₂
  have hanc₁ : W.IsAncestor R₁.centerBag (W.bagOf u) :=
    W.mem_subtreeVerts_iff.mp (shadow_subset_subtreeVerts hl ha hR₁ (mem_strictShadow_iff.mp hu₁).1)
  have hanc₂ : W.IsAncestor R₂.centerBag (W.bagOf u) :=
    W.mem_subtreeVerts_iff.mp (shadow_subset_subtreeVerts hl ha hR₂ (mem_strictShadow_iff.mp hu₂).1)
  have hbag_ne : R₁.centerBag ≠ R₂.centerBag := fun heq ↦
    hne (centerBag_injective hl ha hR₁ hR₂ heq)
  have hdisj₁₂ : Disjoint R₁.verts R₂.verts :=
    cores_disjoint_of_same_rank hl ha hR₁ hR₂ (hr₁.trans hr₂.symm) hne
  rcases W.isAncestor_total_of_common_descendant hanc₁ hanc₂ with h12 | h21
  · have hdisjC : Disjoint R₁.verts R₂.center :=
      hdisj₁₂.mono_right (center_subset_verts hl ha hR₂)
    obtain ⟨R₃, hR₃, h13, _, hrk₃, hu₃⟩ :=
      exists_lower_strictShadow_between_of_disjoint_center hl ha hba hR₁ hR₂
        (hr₂.trans hr₁.symm).le (W.isStrictAncestor_iff.mpr ⟨h12, hbag_ne⟩) hu₁ hu₂ hdisjC
    have hR₃S : R₃ ∈ S := hS.2 R₁ h₁ R₃ hR₃ hu₃ h13.isAncestor
    have := hmin R₃ hR₃S
    omega
  · have hdisjC : Disjoint R₂.verts R₁.center :=
      hdisj₁₂.symm.mono_right (center_subset_verts hl ha hR₁)
    obtain ⟨R₃, hR₃, h23, _, hrk₃, hu₃⟩ :=
      exists_lower_strictShadow_between_of_disjoint_center hl ha hba hR₂ hR₁
        (hr₁.trans hr₂.symm).le (W.isStrictAncestor_iff.mpr ⟨h21, hbag_ne.symm⟩) hu₂ hu₁ hdisjC
    have hR₃S : R₃ ∈ S := hS.2 R₂ h₂ R₃ hR₃ hu₃ h23.isAncestor
    have := hmin R₃ hR₃S
    omega

/-- **Claim 21 (`lem:intersectQ_j`, `main.tex:925-952`)**: every core `R ∈ S` that is an ancestor
of the minimum-rank core `P ∈ S` intersects `P.center`. -/
theorem mem_layer_intersects_center {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a b : ℝ} (ha : 0 ≤ a) (hba : b = 2 * a)
    {u : V} {S : Finset (Core W)}
    (hS : IsDescClosedInStrictShadow W l a b u S)
    {P : Core W} (hP : P ∈ S) (hPmin : ∀ R ∈ S, P.rank ≤ R.rank)
    {R : Core W} (hR : R ∈ S) (hanc : W.IsAncestor R.centerBag P.centerBag) :
    ¬ Disjoint R.verts P.center := by
  intro hdisj
  obtain ⟨hRm, huR⟩ := hS.1 R hR
  obtain ⟨hPm, huP⟩ := hS.1 P hP
  by_cases heq : R = P
  · subst heq
    obtain ⟨x, hx⟩ := (center_subset_bag hl ha hRm).1
    exact Finset.disjoint_left.mp hdisj (center_subset_verts hl ha hRm hx) hx
  · have hbag_ne : R.centerBag ≠ P.centerBag := fun hb ↦
      heq (centerBag_injective hl ha hRm hPm hb)
    obtain ⟨R₃, hR₃, hR3, _, hrk₃, hu₃⟩ :=
      exists_lower_strictShadow_between_of_disjoint_center hl ha hba hRm hPm
        (hPmin R hR) (W.isStrictAncestor_iff.mpr ⟨hanc, hbag_ne⟩) huR huP hdisj
    have hR₃S : R₃ ∈ S := hS.2 R hR R₃ hR₃ hu₃ hR3.isAncestor
    exact absurd (hPmin R₃ hR₃S) (not_le_of_gt hrk₃)

/-- Peeling induction step for Lemma 18: if every core in a descendant-closed subset `S` has
rank at least `m`, then `S.card ≤ (r + 1 - m) * r ^ 2`. -/
private theorem card_descClosed_le {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a b : ℝ} (ha : 0 ≤ a) (hba : b = 2 * a)
    {u : V} :
    ∀ (d m : ℕ) (S : Finset (Core W)),
      r + 1 - m ≤ d →
      IsDescClosedInStrictShadow W l a b u S →
      (∀ R ∈ S, m ≤ R.rank) →
      S.card ≤ d * r ^ 2 := by
  classical
  intro d
  induction d with
  | zero =>
    intro m S hd hS hm
    have hempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro R hR
      have hrk := (rank_pos_and_le hl ha (hS.1 R hR).1).2
      have hge := hm R hR
      omega
    simp [hempty]
  | succ d ih =>
    intro m S hd hS hm
    by_cases hne : S.Nonempty
    · obtain ⟨P, hPS, hPmin⟩ := S.exists_min_image Core.rank hne
      let layer := S.filter (fun R ↦ W.IsAncestor R.centerBag P.centerBag)
      let rem := S \ layer
      have hlayer_sub : layer ⊆ S := Finset.filter_subset _ _
      have hcard_split : S.card = layer.card + rem.card := by
        have hu : layer ∪ rem = S := Finset.union_sdiff_of_subset hlayer_sub
        have hdisj : Disjoint layer rem := disjoint_sdiff_self_right
        rw [← hu, Finset.card_union_of_disjoint hdisj]
      -- Bound `layer.card ≤ r ^ 2` by Claim 20 and Lemma 14.
      have hlayer_le : layer.card ≤ r ^ 2 := by
        refine card_subset_intersecting_bag_le hl ha P.centerBag
          (fun R hR ↦ (hS.1 R (hlayer_sub hR)).1) fun R hR ↦ ?_
        have hR' := Finset.mem_filter.mp hR
        have hnotC := mem_layer_intersects_center hl ha hba hS hPS hPmin hR'.1 hR'.2
        intro hdisjB
        exact hnotC (hdisjB.mono_right (center_subset_bag hl ha (hS.1 P hPS).1).2)
      -- Verify `rem` is descendant-closed with minimum rank at least `P.rank + 1`.
      have hrem_closed : IsDescClosedInStrictShadow W l a b u rem := by
        refine ⟨fun R hR ↦ hS.1 R (Finset.sdiff_subset hR), fun R₁ hR₁ R₂ hR₂ hu₂ h12 ↦ ?_⟩
        rcases Finset.mem_sdiff.mp hR₁ with ⟨hR₁S, hR₁not⟩
        have hR₂S : R₂ ∈ S := hS.2 R₁ hR₁S R₂ hR₂ hu₂ h12
        refine Finset.mem_sdiff.mpr ⟨hR₂S, fun hR₂L ↦ hR₁not ?_⟩
        exact Finset.mem_filter.mpr ⟨hR₁S, h12.trans (Finset.mem_filter.mp hR₂L).2⟩
      have hrem_rank : ∀ R ∈ rem, P.rank + 1 ≤ R.rank := by
        intro R hR
        rcases Finset.mem_sdiff.mp hR with ⟨hRS, hRnot⟩
        have hge : P.rank ≤ R.rank := hPmin R hRS
        by_cases heq : R.rank = P.rank
        · exfalso
          have hRP : R = P := unique_min_rank_in_descClosed hl ha hba hS hPmin hRS hPS heq rfl
          subst hRP
          exact hRnot (Finset.mem_filter.mpr ⟨hPS, W.isAncestor_refl _⟩)
        · omega
      have hPge : m ≤ P.rank := hm P hPS
      have hrem_le : rem.card ≤ d * r ^ 2 :=
        ih (P.rank + 1) rem (by omega) hrem_closed hrem_rank
      calc S.card = layer.card + rem.card := hcard_split
        _ ≤ r ^ 2 + d * r ^ 2 := Nat.add_le_add hlayer_le hrem_le
        _ = (d + 1) * r ^ 2 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]

/-- **Lemma 19 (`lem:vertexshadowbound`, `main.tex:795-798`)**: when `b = 2 * a`, for every
vertex `u`, the number of Phase-1 cores whose strict shadow contains `u` is at most `r ^ 3`. -/
theorem card_strictShadow_cores_le {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a b : ℝ} (ha : 0 ≤ a) (hba : b = 2 * a) (u : V) :
    (by classical
      exact ((phase1Cores W l a).toFinset.filter (fun R ↦ u ∈ strictShadow W l a b R)).card) ≤
      r ^ 3 := by
  classical
  set C := (phase1Cores W l a).toFinset.filter (fun R ↦ u ∈ strictShadow W l a b R)
  have hC_closed : IsDescClosedInStrictShadow W l a b u C := by
    refine ⟨fun R hR ↦ ?_, fun _ _ R₂ hR₂ hu₂ _ ↦ ?_⟩
    · rcases Finset.mem_filter.mp hR with ⟨hRm, hu⟩
      exact ⟨List.mem_toFinset.mp hRm, hu⟩
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hR₂, hu₂⟩
  have hC_rank : ∀ R ∈ C, 1 ≤ R.rank := fun R hR ↦
    (rank_pos_and_le hl ha (hC_closed.1 R hR).1).1
  have hbound := card_descClosed_le hl ha hba r 1 C (by omega) hC_closed hC_rank
  simpa [pow_succ, mul_comm] using hbound

/-- Every vertex `u` belongs to at most `r` cores in `phase1Cores W l a` (`main.tex:955`). -/
theorem card_cores_containing_vertex_le {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a) (u : V) :
    (by classical
      exact ((phase1Cores W l a).toFinset.filter (fun R ↦ u ∈ R.verts)).card) ≤ r := by
  classical
  set I := (phase1Cores W l a).toFinset.filter (fun R ↦ u ∈ R.verts)
  let f : I → Fin r := fun R ↦
    let hR : R.1 ∈ phase1Cores W l a := List.mem_toFinset.mp (Finset.mem_filter.mp R.2).1
    ⟨R.1.rank - 1, by have := rank_pos_and_le hl ha hR; omega⟩
  have hf : Function.Injective f := by
    intro R₁ R₂ heq
    have hR₁ : R₁.1 ∈ phase1Cores W l a := List.mem_toFinset.mp (Finset.mem_filter.mp R₁.2).1
    have hR₂ : R₂.1 ∈ phase1Cores W l a := List.mem_toFinset.mp (Finset.mem_filter.mp R₂.2).1
    have hrk₁ := rank_pos_and_le hl ha hR₁
    have hrk₂ := rank_pos_and_le hl ha hR₂
    have hsub : R₁.1.rank - 1 = R₂.1.rank - 1 := congrArg Fin.val heq
    have hreq : R₁.1.rank = R₂.1.rank := by omega
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (cores_disjoint_of_same_rank hl ha hR₁ hR₂ hreq hne)
      (Finset.mem_filter.mp R₁.2).2 (Finset.mem_filter.mp R₂.2).2
  have hle := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_fin] using hle

/-- Every vertex `u` belongs to the shadow of at most `r ^ 3 + r` Phase-1 cores (`main.tex:955`). -/
theorem card_shadow_cores_le {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a b : ℝ} (ha : 0 ≤ a) (hba : b = 2 * a) (u : V) :
    (by classical
      exact ((phase1Cores W l a).toFinset.filter (fun R ↦ u ∈ shadow W l a b R)).card) ≤
      r ^ 3 + r := by
  classical
  set Sh := (phase1Cores W l a).toFinset.filter (fun R ↦ u ∈ shadow W l a b R)
  set St := (phase1Cores W l a).toFinset.filter (fun R ↦ u ∈ strictShadow W l a b R)
  set Co := (phase1Cores W l a).toFinset.filter (fun R ↦ u ∈ R.verts)
  have hsub : Sh ⊆ St ∪ Co := by
    intro R hR
    rcases Finset.mem_filter.mp hR with ⟨hRm, huSh⟩
    rw [Finset.mem_union]
    by_cases huR : u ∈ R.verts
    · exact Or.inr (Finset.mem_filter.mpr ⟨hRm, huR⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hRm, mem_strictShadow_iff.mpr ⟨huSh, huR⟩⟩)
  calc Sh.card ≤ (St ∪ Co).card := Finset.card_le_card hsub
    _ ≤ St.card + Co.card := Finset.card_union_le St Co
    _ ≤ r ^ 3 + r := Nat.add_le_add (card_strictShadow_cores_le hl ha hba u)
        (card_cores_containing_vertex_le hl ha u)

/-- **Lemma 14 (`lem:edgeVolbound`, shadow form, `main.tex:664-668, 954-958`)**: when `b = 2 * a`,
for every pair of vertices `u, v` (in particular every edge `s(u, v)`), the number of Phase-1
cores whose shadow contains at least one of `u` or `v` is at most `2 * r ^ 3 + 2 * r`. -/
theorem card_edge_in_shadow_le {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a b : ℝ} (ha : 0 ≤ a) (hba : b = 2 * a) (u v : V) :
    (by classical
      exact ((phase1Cores W l a).toFinset.filter
        (fun R ↦ u ∈ shadow W l a b R ∨ v ∈ shadow W l a b R)).card) ≤
      2 * r ^ 3 + 2 * r := by
  classical
  set Esh := (phase1Cores W l a).toFinset.filter
    (fun R ↦ u ∈ shadow W l a b R ∨ v ∈ shadow W l a b R)
  set Shu := (phase1Cores W l a).toFinset.filter (fun R ↦ u ∈ shadow W l a b R)
  set Shv := (phase1Cores W l a).toFinset.filter (fun R ↦ v ∈ shadow W l a b R)
  have hsub : Esh ⊆ Shu ∪ Shv := by
    intro R hR
    rcases Finset.mem_filter.mp hR with ⟨hRm, hu | hv⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hRm, hu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hRm, hv⟩)
  calc Esh.card ≤ (Shu ∪ Shv).card := Finset.card_le_card hsub
    _ ≤ Shu.card + Shv.card := Finset.card_union_le Shu Shv
    _ ≤ (r ^ 3 + r) + (r ^ 3 + r) := Nat.add_le_add
        (card_shadow_cores_le hl ha hba u) (card_shadow_cores_le hl ha hba v)
    _ = 2 * r ^ 3 + 2 * r := by ring

end StrictShadowAndEdgeBounds

section ShadowDefinitionWitness

/-- **Witness to the shadow-definition mismatch (`main.tex:684` vs `main.tex:916, 948`)**:
on the 2-vertex single-edge graph `K₂` with edge length `3 * a / 2` (`a > 0`, `b = 2 * a`),
the radius-`a` core `R = B_G({0}, a)` equals `{0}`, so the literal radius-`(b - a)` ball
`B_G(R, b - a) = {0}` (`main.tex:684`) is strictly smaller than the radius-`b` center ball
`B_G({0}, b) = {0, 1}` used in Claims 20–21 (`main.tex:916, 948`). -/
theorem shadow_ball_strict_subset_center_ball {a : ℝ} (ha : 0 < a) :
    let G : SimpleGraph (Fin 2) := ⊤
    let l : Sym2 (Fin 2) → ℝ := fun _ ↦ 3 * a / 2
    let b : ℝ := 2 * a
    let R : Finset (Fin 2) := ball G l {0} a
    IsNonnegEdgeWeight G l ∧
      ball G l R (b - a) ⊂ ball G l {0} b := by
  let G : SimpleGraph (Fin 2) := ⊤
  let l : Sym2 (Fin 2) → ℝ := fun _ ↦ 3 * a / 2
  let b : ℝ := 2 * a
  let R : Finset (Fin 2) := ball G l {0} a
  have hl : IsNonnegEdgeWeight G l :=
    isNonnegEdgeWeight_iff.mpr fun _ _ _ ↦ by dsimp only [l]; linarith
  have h01 : G.Adj 0 1 := by decide
  have h1_not_R : (1 : Fin 2) ∉ R := by
    intro h1
    rw [mem_ball_iff, setDist_singleton, weightedDist_le_coe_iff_exists_walk hl] at h1
    obtain ⟨p, hp⟩ := h1
    cases p with
    | cons hadj rest =>
      rw [walkLength_cons] at hp
      have hrest := walkLength_nonneg l (isNonnegEdgeWeight_iff.mp hl) rest
      dsimp only [l] at hp
      linarith
  have hR_eq : R = {0} := by
    ext v
    fin_cases v
    · change (0 : Fin 2) ∈ R ↔ (0 : Fin 2) ∈ ({0} : Finset (Fin 2))
      simp only [Finset.mem_singleton, iff_true]
      exact subset_ball_of_nonneg hl {0} ha.le (by simp)
    · change (1 : Fin 2) ∈ R ↔ (1 : Fin 2) ∈ ({0} : Finset (Fin 2))
      simp only [Finset.mem_singleton, show (1 : Fin 2) ≠ 0 by decide, iff_false]
      exact h1_not_R
  have h1_in_b : (1 : Fin 2) ∈ ball G l {0} b := by
    rw [mem_ball_iff, setDist_singleton, weightedDist_le_coe_iff_exists_walk hl]
    refine ⟨Walk.cons h01 Walk.nil, ?_⟩
    rw [walkLength_cons, walkLength_nil]
    dsimp only [l, b]
    linarith
  refine ⟨hl, ?_⟩
  change ball G l R (b - a) ⊂ ball G l {0} b
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨1, h1_in_b, ?_⟩
    rw [hR_eq, show b - a = a by dsimp only [b]; ring]
    exact h1_not_R
  · rw [hR_eq, show b - a = a by dsimp only [b]; ring]
    exact ball_mono_radius {0} (by dsimp only [b]; linarith)

end ShadowDefinitionWitness

end

end Papers.arxiv_2211_06267
