module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: V. Manuilov,
"Inverse semigroups of metrics on doubles related to certain subsets",
arXiv:2212.01863 (v1), https://arxiv.org/abs/2212.01863. Original paper
copyright (c) 2022 V. Manuilov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2212_01863.GeodesicRay
public import TauCeti.Analysis.Normed.Group.Finsupp

import Mathlib.Tactic

/-!
# Evaluation of $M(X)_r$ for Rooted Trees Without Dead Ends

Formalization of Section 6 of V. Manuilov, *Inverse semigroups of metrics on doubles related to
certain subsets* (`arXiv:2212.01863v1`, standard Lean axioms):

- `Papers.arxiv_2212_01863.RootedTreeSpace`,
  `Papers.arxiv_2212_01863.instMetricSpaceRootedTreeSpace`,
  `Papers.arxiv_2212_01863.TreeVertexRay`,
  `Papers.arxiv_2212_01863.TreeBoundary`,
  `Papers.arxiv_2212_01863.treeRayHomeomorphVertexRay`,
  `Papers.arxiv_2212_01863.uniqueRayRepresentatives_rootedTreeSpace`: unit-edge-length geometric
  realization of a rooted tree $(G, o)$ without dead ends, identification of geodesic rays with
  infinite non-backtracking vertex paths, and the visual boundary ultrametric
  $d(\lambda, \mu) = e^{-|\gamma|}$.
- `Papers.arxiv_2212_01863.IsLipschitzOn`,
  `Papers.arxiv_2212_01863.IsLocallyLipschitzOn`,
  `Papers.arxiv_2212_01863.IsLocallyBiLipschitzOn`,
  `Papers.arxiv_2212_01863.PartialLocallyBiLipschitz`: the inverse semigroup
  $\mathrm{PBLBL}(Y)$ of partial bijective locally bi-Lipschitz maps between $F_\sigma$ subsets.
- `treeBoundary_biLipschitz_of_rayDoubleMetricSemigroup`: Lemma 6.1 proving uniform bi-Lipschitz
  control on sublevel sets of $f_\rho$.
- `Papers.arxiv_2212_01863.treeRayMap_almostIsometric_on_branch`,
  `Papers.arxiv_2212_01863.treeRayForwardHom`,
  `Papers.arxiv_2212_01863.treeRaySection`,
  `Papers.arxiv_2212_01863.treeRayForwardHom_comp_section`: nested Lemma 6.3 and Theorem 6.2
  constructing a split star-preserving semigroup surjection
  $\psi : M(X)_r \to \mathrm{PBLBL}(\partial X)$ with right inverse $\chi$.
- `Papers.arxiv_2212_01863.rayDoubleMetricSubsemigroup_nonneg_eq_zero_or_one`,
  `Papers.arxiv_2212_01863.rayDoubleMetricSubsemigroup_real_mulEquiv_partialBijection_bool`:
  Corollary 6.4 evaluating $M([0, \infty))_0 = \{0, 1\}$ and
  $M(\mathbb{R})_0 \cong \mathrm{PB}(\{0, 1\})$.

## Source correspondence

- `main.tex`, Section 6 (lines 429–530: Lemma `\label{rays}`,
  Theorem 6.2 with nested Lemma 6.3, and Corollary 6.4).
-/

public section

namespace Papers.arxiv_2212_01863

/-! ### 1. Metric Rooted Tree Without Dead Ends and Visual Boundary -/

section RootedTreeMetric

/-- Unit-edge-length geometric realization of a rooted tree `(G, o)`: either the root `o` at
depth `0`, or a point on the unit edge `(treeParent o v, v]` at distance `s ∈ (0, 1]` from
`treeParent o v` toward `v ≠ o`. -/
inductive RootedTreeSpace {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) : Type _
  | root : RootedTreeSpace hG o
  | branch (v : {v : V // v ≠ o}) (s : Set.Ioc (0 : ℝ) 1) : RootedTreeSpace hG o

instance instNonemptyRootedTreeSpace {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) : Nonempty (RootedTreeSpace hG o) := ⟨.root⟩

/-- Canonical embedding of tree vertices `V` into `RootedTreeSpace hG o`. -/
noncomputable def RootedTreeSpace.vertex {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o v : V) : RootedTreeSpace hG o :=
  let _ := Classical.decEq V
  if hv : v = o then .root else .branch ⟨v, hv⟩ ⟨1, zero_lt_one, le_rfl⟩

@[simp]
theorem RootedTreeSpace.vertex_root {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) : RootedTreeSpace.vertex hG o o = .root := by
  classical
  simp [RootedTreeSpace.vertex]

theorem RootedTreeSpace.vertex_of_ne {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {o v : V} (hv : v ≠ o) :
    RootedTreeSpace.vertex hG o v = .branch ⟨v, hv⟩ ⟨1, zero_lt_one, le_rfl⟩ := by
  classical
  simp [RootedTreeSpace.vertex, hv]

/-- Depth (distance from the root) of a point in `RootedTreeSpace hG o`. -/
@[expose] noncomputable def RootedTreeSpace.depth {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) : RootedTreeSpace hG o → ℝ
  | .root => 0
  | .branch v s => (G.vertexLength o v.1 - 1 : ℕ) + s.1

@[simp]
theorem RootedTreeSpace.depth_root {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) : (RootedTreeSpace.root : RootedTreeSpace hG o).depth = 0 := rfl

theorem RootedTreeSpace.depth_branch {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (v : {v : V // v ≠ o}) (s : Set.Ioc (0 : ℝ) 1) :
    (RootedTreeSpace.branch v s : RootedTreeSpace hG o).depth =
      (G.vertexLength o v.1 : ℝ) - 1 + s.1 := by
  have hpos : 1 ≤ G.vertexLength o v.1 := hG.vertexLength_pos_of_ne v.2
  simp only [RootedTreeSpace.depth, Nat.cast_sub hpos, Nat.cast_one]

@[simp]
theorem RootedTreeSpace.depth_vertex {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o v : V) :
    (RootedTreeSpace.vertex hG o v).depth = G.vertexLength o v := by
  by_cases hv : v = o
  · subst hv; simp
  · rw [RootedTreeSpace.vertex_of_ne hG hv, RootedTreeSpace.depth_branch]; ring

theorem RootedTreeSpace.depth_nonneg {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (x : RootedTreeSpace hG o) : 0 ≤ x.depth := by
  cases x with
  | root => simp
  | branch v s =>
    dsimp [RootedTreeSpace.depth]
    linarith [Nat.cast_nonneg (α := ℝ) (G.vertexLength o v.1 - 1), s.2.1]

/-- Edge-coordinate representation of a branch point in `V →₀ ℝ`. -/
@[expose] noncomputable def branchFinsupp {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (v : {v : V // v ≠ o}) (s : Set.Ioc (0 : ℝ) 1) : V →₀ ℝ :=
  let _ := Classical.decEq V
  let A : Finset V := (hG.ancestorFinset o v.1).erase o
  Finsupp.onFinset A (fun w ↦ if w = v.1 then s.1 else if w ∈ A then 1 else 0) (by
    intro w hw
    by_cases hwv : w = v.1
    · subst hwv
      exact Finset.mem_erase.mpr ⟨v.2, hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_refl o v.1)⟩
    · simp only [hwv, ↓reduceIte, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hw
      exact hw)

private lemma branchFinsupp_apply_of_eq {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (v : {v : V // v ≠ o}) (s : Set.Ioc (0 : ℝ) 1) :
    branchFinsupp hG o v s v.1 = s.1 := by
  classical
  simp [branchFinsupp]

private lemma mem_ancestorFinset_erase_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) (o u w : V) :
    w ∈ (hG.ancestorFinset o u).erase o ↔ w ≠ o ∧ hG.IsAncestor o w u := by
  rw [Finset.mem_erase, hG.mem_ancestorFinset_iff]

private lemma branchFinsupp_apply_of_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (v : {v : V // v ≠ o}) (s : Set.Ioc (0 : ℝ) 1) {w : V}
    (hwv : w ≠ v.1) (hw : w ∈ (hG.ancestorFinset o v.1).erase o) :
    branchFinsupp hG o v s w = 1 := by
  obtain ⟨hwo, hanc⟩ := (mem_ancestorFinset_erase_iff hG o v.1 w).mp hw
  let _ := Classical.decEq V
  simp_all [branchFinsupp]

private lemma branchFinsupp_apply_of_not_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (v : {v : V // v ≠ o}) (s : Set.Ioc (0 : ℝ) 1) {w : V}
    (hwv : w ≠ v.1) (hw : w ∉ (hG.ancestorFinset o v.1).erase o) :
    branchFinsupp hG o v s w = 0 := by
  have hnot : ¬ (w ≠ o ∧ hG.IsAncestor o w v.1) := fun h ↦
    hw ((mem_ancestorFinset_erase_iff hG o v.1 w).mpr h)
  let _ := Classical.decEq V
  simp_all [branchFinsupp]

/-- Edge-coordinate embedding of `RootedTreeSpace hG o` into `V →₀ ℝ`. -/
@[expose] noncomputable def treeToFinsupp {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) : RootedTreeSpace hG o → V →₀ ℝ
  | .root => 0
  | .branch v s => branchFinsupp hG o v s

private lemma treeToFinsupp_injective {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) : Function.Injective (treeToFinsupp hG o) := by
  classical
  intro x y hxy
  cases x with
  | root =>
    cases y with
    | root => rfl
    | branch v t =>
      have h0 : treeToFinsupp hG o (.root : RootedTreeSpace hG o) v.1 =
          treeToFinsupp hG o (.branch v t) v.1 := congrFun (congrArg DFunLike.coe hxy) v.1
      simp only [treeToFinsupp, Finsupp.zero_apply, branchFinsupp_apply_of_eq] at h0
      linarith [t.2.1]
  | branch u s =>
    cases y with
    | root =>
      have h0 : treeToFinsupp hG o (.branch u s) u.1 =
          treeToFinsupp hG o (.root : RootedTreeSpace hG o) u.1 :=
        congrFun (congrArg DFunLike.coe hxy) u.1
      simp only [treeToFinsupp, Finsupp.zero_apply, branchFinsupp_apply_of_eq] at h0
      linarith [s.2.1]
    | branch v t =>
      have hu_eq : branchFinsupp hG o u s u.1 = branchFinsupp hG o v t u.1 :=
        congrFun (congrArg DFunLike.coe hxy) u.1
      have hv_eq : branchFinsupp hG o u s v.1 = branchFinsupp hG o v t v.1 :=
        congrFun (congrArg DFunLike.coe hxy) v.1
      rw [branchFinsupp_apply_of_eq] at hu_eq hv_eq
      have huv : hG.IsAncestor o u.1 v.1 := by
        by_cases huv_eq : u.1 = v.1
        · rw [huv_eq]; exact hG.isAncestor_refl o v.1
        · by_cases hu_mem : u.1 ∈ (hG.ancestorFinset o v.1).erase o
          · exact hG.mem_ancestorFinset_iff.mp (Finset.mem_erase.mp hu_mem).2
          · rw [branchFinsupp_apply_of_not_mem hG o v t huv_eq hu_mem] at hu_eq
            linarith [s.2.1]
      have hvu : hG.IsAncestor o v.1 u.1 := by
        by_cases hvu_eq : v.1 = u.1
        · rw [hvu_eq]; exact hG.isAncestor_refl o u.1
        · by_cases hv_mem : v.1 ∈ (hG.ancestorFinset o u.1).erase o
          · exact hG.mem_ancestorFinset_iff.mp (Finset.mem_erase.mp hv_mem).2
          · rw [branchFinsupp_apply_of_not_mem hG o u s hvu_eq hv_mem] at hv_eq
            linarith [t.2.1]
      have huv_eq : u.1 = v.1 := hG.isAncestor_antisymm huv hvu
      have hu_sub : u = v := Subtype.ext huv_eq
      subst hu_sub
      rw [branchFinsupp_apply_of_eq] at hu_eq
      exact congrArg (RootedTreeSpace.branch u) (Subtype.ext hu_eq)

/-- Canonical intrinsic tree `MetricSpace` structure on `RootedTreeSpace hG o`, induced by the
`ℓ¹` edge-coordinate embedding into `V →₀ ℝ`. -/
noncomputable instance instMetricSpaceRootedTreeSpace {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) : MetricSpace (RootedTreeSpace hG o) where
  dist x y := (treeToFinsupp hG o x - treeToFinsupp hG o y).sum fun _ a ↦ ‖a‖
  dist_self x := by simp
  dist_comm x y := by
    rw [← neg_sub (treeToFinsupp hG o x) (treeToFinsupp hG o y), Finsupp.sum_norm_neg]
  dist_triangle x y z := by
    have hsplit : treeToFinsupp hG o x - treeToFinsupp hG o z =
        (treeToFinsupp hG o x - treeToFinsupp hG o y) +
          (treeToFinsupp hG o y - treeToFinsupp hG o z) := by abel
    rw [hsplit]
    exact Finsupp.sum_norm_add_le _ _
  eq_of_dist_eq_zero {x y} h := by
    classical
    apply treeToFinsupp_injective hG o
    rw [← sub_eq_zero]
    ext w
    rw [Finsupp.zero_apply]
    by_contra hw
    have hw_mem : w ∈ (treeToFinsupp hG o x - treeToFinsupp hG o y).support :=
      Finsupp.mem_support_iff.mpr hw
    have hle : ‖(treeToFinsupp hG o x - treeToFinsupp hG o y) w‖ ≤
        (treeToFinsupp hG o x - treeToFinsupp hG o y).sum fun _ a ↦ ‖a‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hw_mem
    rw [h, norm_le_zero_iff] at hle
    exact hw hle

/-- Distance from `root` to any point in `RootedTreeSpace hG o` equals its `depth`. -/
theorem dist_root_eq_depth {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (x : RootedTreeSpace hG o) :
    dist (RootedTreeSpace.root : RootedTreeSpace hG o) x = x.depth := by
  classical
  cases x with
  | root => simp
  | branch v s =>
    change (0 - branchFinsupp hG o v s).sum (fun _ a ↦ ‖a‖) = _
    rw [zero_sub, Finsupp.sum_norm_neg]
    let A : Finset V := (hG.ancestorFinset o v.1).erase o
    have hsupp : (branchFinsupp hG o v s).support ⊆ A := by
      intro w hw
      rw [Finsupp.mem_support_iff] at hw
      by_contra hwA
      have hwv : w ≠ v.1 := fun h ↦ hwA (h ▸ Finset.mem_erase.mpr
        ⟨v.2, hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_refl o v.1)⟩)
      exact hw (branchFinsupp_apply_of_not_mem hG o v s hwv hwA)
    rw [Finsupp.sum_norm_eq_sum_of_support_subset _ hsupp]
    have hvA : v.1 ∈ A :=
      Finset.mem_erase.mpr ⟨v.2, hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_refl o v.1)⟩
    rw [← Finset.add_sum_erase A _ hvA]
    have hv_term : ‖branchFinsupp hG o v s v.1‖ = s.1 := by
      rw [branchFinsupp_apply_of_eq, Real.norm_of_nonneg s.2.1.le]
    have hrest : ∑ w ∈ A.erase v.1, ‖branchFinsupp hG o v s w‖ =
        (G.vertexLength o v.1 - 1 : ℕ) := by
      have hconst : ∀ w ∈ A.erase v.1, ‖branchFinsupp hG o v s w‖ = 1 := by
        intro w hw
        rw [branchFinsupp_apply_of_mem hG o v s (Finset.mem_erase.mp hw).1
          (Finset.mem_erase.mp hw).2, norm_one]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hoA : o ∈ hG.ancestorFinset o v.1 :=
        hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o v.1)
      have hcardA : A.card = G.vertexLength o v.1 := by
        dsimp [A]; rw [Finset.card_erase_of_mem hoA, hG.card_ancestorFinset]; omega
      rw [Finset.card_erase_of_mem hvA, hcardA]
    rw [hv_term, hrest, RootedTreeSpace.depth]; ring

/-- Distance between two points on the same edge `(treeParent o v, v]`. -/
theorem dist_branch_branch_of_eq {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (v : {v : V // v ≠ o}) (s t : Set.Ioc (0 : ℝ) 1) :
    dist (RootedTreeSpace.branch v s : RootedTreeSpace hG o) (.branch v t) = |s.1 - t.1| := by
  classical
  change (branchFinsupp hG o v s - branchFinsupp hG o v t).sum (fun _ a ↦ ‖a‖) = |s.1 - t.1|
  have hsupp : (branchFinsupp hG o v s - branchFinsupp hG o v t).support ⊆ {v.1} := by
    intro w hw
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero] at hw
    rw [Finset.mem_singleton]
    by_contra hwv
    by_cases hwA : w ∈ (hG.ancestorFinset o v.1).erase o
    · apply hw
      rw [branchFinsupp_apply_of_mem hG o v s hwv hwA, branchFinsupp_apply_of_mem hG o v t hwv hwA]
    · apply hw
      rw [branchFinsupp_apply_of_not_mem hG o v s hwv hwA,
        branchFinsupp_apply_of_not_mem hG o v t hwv hwA]
  rw [Finsupp.sum_norm_eq_sum_of_support_subset _ hsupp, Finset.sum_singleton, Finsupp.sub_apply,
    branchFinsupp_apply_of_eq, branchFinsupp_apply_of_eq, Real.norm_eq_abs]

/-- Lowest common ancestor of two vertices `u, v` in a rooted tree `(G, o)`. -/
noncomputable def treeLCA {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o u v : V) : V :=
  let _ := Classical.decEq V
  let I : Finset V := hG.ancestorFinset o u ∩ hG.ancestorFinset o v
  have hIne : I.Nonempty := ⟨o, Finset.mem_inter.mpr
    ⟨hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o u),
      hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o v)⟩⟩
  Classical.choose (Finset.exists_max_image I (G.vertexLength o) hIne)

theorem treeLCA_spec {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o u v : V) :
    hG.IsAncestor o (treeLCA hG o u v) u ∧
    hG.IsAncestor o (treeLCA hG o u v) v ∧
    ∀ w, hG.IsAncestor o w u ∧ hG.IsAncestor o w v ↔ hG.IsAncestor o w (treeLCA hG o u v) := by
  let _ := Classical.decEq V
  let I : Finset V := hG.ancestorFinset o u ∩ hG.ancestorFinset o v
  have hIne : I.Nonempty := ⟨o, Finset.mem_inter.mpr
    ⟨hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o u),
      hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o v)⟩⟩
  have hmax := Classical.choose_spec (Finset.exists_max_image I (G.vertexLength o) hIne)
  have hc_eq : treeLCA hG o u v =
      Classical.choose (Finset.exists_max_image I (G.vertexLength o) hIne) := rfl
  set c : V := treeLCA hG o u v
  have hcI : c ∈ I := by rw [hc_eq]; exact hmax.1
  have hcu : hG.IsAncestor o c u := hG.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hcI).1
  have hcv : hG.IsAncestor o c v := hG.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hcI).2
  refine ⟨hcu, hcv, fun w ↦ ?_⟩
  refine ⟨fun ⟨hwu, hwv⟩ ↦ ?_, fun hwc ↦ ⟨hG.isAncestor_trans hwc hcu, hG.isAncestor_trans hwc hcv⟩⟩
  have hw_len : G.vertexLength o w ≤ G.vertexLength o c := by
    rw [hc_eq]
    exact hmax.2 w (Finset.mem_inter.mpr
      ⟨hG.mem_ancestorFinset_iff.mpr hwu, hG.mem_ancestorFinset_iff.mpr hwv⟩)
  have hpath := hG.uniquePath_append_of_mem_support hcu
  have hw_supp : w ∈ ((hG.uniquePath o c).append (hG.uniquePath c u)).support := by
    rwa [hpath]
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hw_supp with hwc | hcu_w
  · exact hwc
  · have hcw : hG.IsAncestor o c w := by
      have h1 : G.dist o c + G.dist c u = G.dist o u := hG.isAncestor_iff_dist_add_dist_eq.mp hcu
      have h2 : G.dist o w + G.dist w u = G.dist o u := hG.isAncestor_iff_dist_add_dist_eq.mp hwu
      have h3 : G.dist c w + G.dist w u = G.dist c u :=
        hG.dist_add_dist_eq_of_mem_uniquePath_support hcu_w
      exact hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    have hcw_eq : c = w := by
      by_contra hne
      have hlt := hG.vertexLength_lt_of_isAncestor_ne hcw hne
      omega
    subst hcw_eq
    exact hG.isAncestor_refl o c

private lemma treeLCA_eq_left_of_isAncestor {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {o u v : V} (huv : hG.IsAncestor o u v) :
    treeLCA hG o u v = u := by
  obtain ⟨hcu, _, hAncEq⟩ := treeLCA_spec hG o u v
  exact hG.isAncestor_antisymm hcu ((hAncEq u).mp ⟨hG.isAncestor_refl o u, huv⟩)

/-- Exact distance between two branch points when `u.1` is a strict ancestor of `v.1`. -/
theorem dist_branch_branch_of_isAncestor_ne {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) {u v : {v : V // v ≠ o}} (huv : u ≠ v)
    (hanc : hG.IsAncestor o u.1 v.1) (s t : Set.Ioc (0 : ℝ) 1) :
    dist (RootedTreeSpace.branch u s : RootedTreeSpace hG o) (.branch v t) =
      (RootedTreeSpace.branch v t : RootedTreeSpace hG o).depth -
        (RootedTreeSpace.branch u s : RootedTreeSpace hG o).depth := by
  classical
  let Au : Finset V := (hG.ancestorFinset o u.1).erase o
  let Av : Finset V := (hG.ancestorFinset o v.1).erase o
  have huAu : u.1 ∈ Au :=
    Finset.mem_erase.mpr ⟨u.2, hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_refl o u.1)⟩
  have hvAv : v.1 ∈ Av :=
    Finset.mem_erase.mpr ⟨v.2, hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_refl o v.1)⟩
  have hAu_sub_Av : Au ⊆ Av := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
      hG.mem_ancestorFinset_iff.mpr
        (hG.isAncestor_trans (hG.mem_ancestorFinset_iff.mp (Finset.mem_erase.mp hw).2) hanc)⟩
  have huv_ne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  have huAv : u.1 ∈ Av := hAu_sub_Av huAu
  have hv_not_Au : v.1 ∉ Au := fun hvAu ↦
    huv_ne (hG.isAncestor_antisymm hanc (hG.mem_ancestorFinset_iff.mp (Finset.mem_erase.mp hvAu).2))
  have hsupp : (branchFinsupp hG o u s - branchFinsupp hG o v t).support ⊆ Av := by
    intro w hw; rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero] at hw
    by_contra hwAv
    have hwu : w ≠ u.1 := fun h ↦ hwAv (h ▸ huAv)
    have hwv : w ≠ v.1 := fun h ↦ hwAv (h ▸ hvAv)
    apply hw
    rw [branchFinsupp_apply_of_not_mem hG o u s hwu (fun h ↦ hwAv (hAu_sub_Av h)),
      branchFinsupp_apply_of_not_mem hG o v t hwv hwAv]
  change (branchFinsupp hG o u s - branchFinsupp hG o v t).sum (fun _ a ↦ ‖a‖) = _
  rw [Finsupp.sum_norm_eq_sum_of_support_subset _ hsupp]
  have hterm : ∀ w ∈ Av, ‖(branchFinsupp hG o u s - branchFinsupp hG o v t) w‖ =
      (if w ∈ Av then 1 else 0) - (if w ∈ Au then 1 else 0) +
        (if w = u.1 then 1 - s.1 else 0) - (if w = v.1 then 1 - t.1 else 0) := by
    intro w hwAv
    rw [Finsupp.sub_apply, ite_eq_left_iff.mpr (fun nh ↦ absurd hwAv nh)]
    by_cases hwu : w = u.1
    · subst hwu
      rw [branchFinsupp_apply_of_eq, branchFinsupp_apply_of_mem hG o v t huv_ne huAv,
        Real.norm_eq_abs, abs_of_nonpos (by linarith [s.2.2]),
        ite_eq_left_iff.mpr (fun nh ↦ absurd huAu nh), ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh),
        ite_eq_right_iff.mpr (fun h ↦ absurd h huv_ne)]
      ring
    · by_cases hwv : w = v.1
      · subst hwv
        rw [branchFinsupp_apply_of_not_mem hG o u s huv_ne.symm hv_not_Au,
          branchFinsupp_apply_of_eq, zero_sub, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg t.2.1.le, ite_eq_right_iff.mpr (fun h ↦ absurd h hv_not_Au),
          ite_eq_right_iff.mpr (fun h ↦ absurd h huv_ne.symm),
          ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh)]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwu),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hwv)]
        by_cases hwAu : w ∈ Au
        · rw [branchFinsupp_apply_of_mem hG o u s hwu hwAu,
            branchFinsupp_apply_of_mem hG o v t hwv hwAv, sub_self, norm_zero,
            ite_eq_left_iff.mpr (fun nh ↦ absurd hwAu nh)]
          ring
        · rw [branchFinsupp_apply_of_not_mem hG o u s hwu hwAu,
            branchFinsupp_apply_of_mem hG o v t hwv hwAv, zero_sub, norm_neg, norm_one,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hwAu)]
          ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilterAv : Av.filter (· ∈ Av) = Av := Finset.filter_true_of_mem fun _ h ↦ h
  have hfilterAu : Av.filter (· ∈ Au) = Au := by
    ext w; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hAu_sub_Av h, h⟩⟩
  have hfilter_u : Av.filter (· = u.1) = {u.1} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ huAv, h⟩⟩
  have hfilter_v : Av.filter (· = v.1) = {v.1} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hvAv, h⟩⟩
  have hoAu : o ∈ hG.ancestorFinset o u.1 :=
    hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o u.1)
  have hoAv : o ∈ hG.ancestorFinset o v.1 :=
    hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o v.1)
  have hcardAu : Au.card = G.vertexLength o u.1 := by
    dsimp [Au]; rw [Finset.card_erase_of_mem hoAu, hG.card_ancestorFinset]; omega
  have hcardAv : Av.card = G.vertexLength o v.1 := by
    dsimp [Av]; rw [Finset.card_erase_of_mem hoAv, hG.card_ancestorFinset]; omega
  simp only [hfilterAv, hfilterAu, hfilter_u, hfilter_v, Finset.card_singleton, hcardAv, hcardAu,
    RootedTreeSpace.depth_branch]
  ring

/-- Exact distance between two branch points on incomparable branches (`¬ IsAncestor o u.1 v.1`
and `¬ IsAncestor o v.1 u.1`). -/
theorem dist_branch_branch_of_not_isAncestor {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) {u v : {v : V // v ≠ o}}
    (huv : ¬ hG.IsAncestor o u.1 v.1) (hvu : ¬ hG.IsAncestor o v.1 u.1)
    (s t : Set.Ioc (0 : ℝ) 1) :
    dist (RootedTreeSpace.branch u s : RootedTreeSpace hG o) (.branch v t) =
      (RootedTreeSpace.branch u s : RootedTreeSpace hG o).depth +
        (RootedTreeSpace.branch v t : RootedTreeSpace hG o).depth -
        2 * (G.vertexLength o (treeLCA hG o u.1 v.1) : ℝ) := by
  classical
  let c : V := treeLCA hG o u.1 v.1
  obtain ⟨_, _, hAncEq⟩ := treeLCA_spec hG o u.1 v.1
  let Au : Finset V := (hG.ancestorFinset o u.1).erase o
  let Av : Finset V := (hG.ancestorFinset o v.1).erase o
  let Ac : Finset V := (hG.ancestorFinset o c).erase o
  have hAuAv : Au ∩ Av = Ac := by
    ext w
    simp only [Au, Av, Ac, Finset.mem_inter, Finset.mem_erase, hG.mem_ancestorFinset_iff]
    refine ⟨fun ⟨⟨hwo, hwu⟩, ⟨_, hwv⟩⟩ ↦ ⟨hwo, (hAncEq w).mp ⟨hwu, hwv⟩⟩, fun ⟨hwo, hwc⟩ ↦ ?_⟩
    rcases (hAncEq w).mpr hwc with ⟨hwu, hwv⟩
    exact ⟨⟨hwo, hwu⟩, ⟨hwo, hwv⟩⟩
  have huAu : u.1 ∈ Au :=
    Finset.mem_erase.mpr ⟨u.2, hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_refl o u.1)⟩
  have hvAv : v.1 ∈ Av :=
    Finset.mem_erase.mpr ⟨v.2, hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_refl o v.1)⟩
  have huv_ne : u.1 ≠ v.1 := fun h ↦ huv (h ▸ hG.isAncestor_refl o v.1)
  have hu_not_Av : u.1 ∉ Av := fun huAv ↦
    huv (hG.mem_ancestorFinset_iff.mp (Finset.mem_erase.mp huAv).2)
  have hv_not_Au : v.1 ∉ Au := fun hvAu ↦
    hvu (hG.mem_ancestorFinset_iff.mp (Finset.mem_erase.mp hvAu).2)
  have hsupp : (branchFinsupp hG o u s - branchFinsupp hG o v t).support ⊆ Au ∪ Av := by
    intro w hw; rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero] at hw
    by_contra hnot; rw [Finset.mem_union, not_or] at hnot
    apply hw
    rw [branchFinsupp_apply_of_not_mem hG o u s (fun h ↦ hnot.1 (by rw [h]; exact huAu)) hnot.1,
      branchFinsupp_apply_of_not_mem hG o v t (fun h ↦ hnot.2 (by rw [h]; exact hvAv)) hnot.2]
  change (branchFinsupp hG o u s - branchFinsupp hG o v t).sum (fun _ a ↦ ‖a‖) = _
  rw [Finsupp.sum_norm_eq_sum_of_support_subset _ hsupp]
  have hterm : ∀ w ∈ Au ∪ Av, ‖(branchFinsupp hG o u s - branchFinsupp hG o v t) w‖ =
      (if w ∈ Au then 1 else 0) + (if w ∈ Av then 1 else 0) - 2 * (if w ∈ Ac then 1 else 0) -
        (if w = u.1 then 1 - s.1 else 0) - (if w = v.1 then 1 - t.1 else 0) := by
    intro w _
    rw [Finsupp.sub_apply]
    have hAc_iff : w ∈ Ac ↔ w ∈ Au ∧ w ∈ Av := by rw [← hAuAv, Finset.mem_inter]
    by_cases hwu : w = u.1
    · subst hwu
      rw [branchFinsupp_apply_of_eq, branchFinsupp_apply_of_not_mem hG o v t huv_ne hu_not_Av,
        sub_zero, Real.norm_eq_abs, abs_of_nonneg s.2.1.le,
        ite_eq_left_iff.mpr (fun nh ↦ absurd huAu nh),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hu_not_Av),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hAc_iff.mp h).2 hu_not_Av),
        ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh),
        ite_eq_right_iff.mpr (fun h ↦ absurd h huv_ne)]
      ring
    · by_cases hwv : w = v.1
      · subst hwv
        rw [branchFinsupp_apply_of_not_mem hG o u s huv_ne.symm hv_not_Au,
          branchFinsupp_apply_of_eq, zero_sub, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg t.2.1.le, ite_eq_right_iff.mpr (fun h ↦ absurd h hv_not_Au),
          ite_eq_left_iff.mpr (fun nh ↦ absurd hvAv nh),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hAc_iff.mp h).1 hv_not_Au),
          ite_eq_right_iff.mpr (fun h ↦ absurd h huv_ne.symm),
          ite_eq_left_iff.mpr (fun nh ↦ absurd rfl nh)]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwu),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hwv)]
        by_cases hwAu : w ∈ Au <;> by_cases hwAv : w ∈ Av
        · rw [branchFinsupp_apply_of_mem hG o u s hwu hwAu,
            branchFinsupp_apply_of_mem hG o v t hwv hwAv, sub_self, norm_zero,
            ite_eq_left_iff.mpr (fun nh ↦ absurd hwAu nh),
            ite_eq_left_iff.mpr (fun nh ↦ absurd hwAv nh),
            ite_eq_left_iff.mpr (fun nh ↦ absurd (hAc_iff.mpr ⟨hwAu, hwAv⟩) nh)]
          ring
        · rw [branchFinsupp_apply_of_mem hG o u s hwu hwAu,
            branchFinsupp_apply_of_not_mem hG o v t hwv hwAv, sub_zero, norm_one,
            ite_eq_left_iff.mpr (fun nh ↦ absurd hwAu nh),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hwAv),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hAc_iff.mp h).2 hwAv)]
          ring
        · rw [branchFinsupp_apply_of_not_mem hG o u s hwu hwAu,
            branchFinsupp_apply_of_mem hG o v t hwv hwAv, zero_sub, norm_neg, norm_one,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hwAu),
            ite_eq_left_iff.mpr (fun nh ↦ absurd hwAv nh),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hAc_iff.mp h).1 hwAu)]
          ring
        · rw [branchFinsupp_apply_of_not_mem hG o u s hwu hwAu,
            branchFinsupp_apply_of_not_mem hG o v t hwv hwAv, sub_zero, norm_zero,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hwAu),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hwAv),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hAc_iff.mp h).1 hwAu)]
          ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilterAu : (Au ∪ Av).filter (· ∈ Au) = Au := by
    ext w; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hfilterAv : (Au ∪ Av).filter (· ∈ Av) = Av := by
    ext w; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hfilterAc : (Au ∪ Av).filter (· ∈ Ac) = Ac := by
    ext w; simp only [Finset.mem_filter, Finset.mem_union, ← hAuAv, Finset.mem_inter]; tauto
  have hfilter_u : (Au ∪ Av).filter (· = u.1) = {u.1} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl (h ▸ huAu), h⟩⟩
  have hfilter_v : (Au ∪ Av).filter (· = v.1) = {v.1} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inr (h ▸ hvAv), h⟩⟩
  have hoAu : o ∈ hG.ancestorFinset o u.1 :=
    hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o u.1)
  have hoAv : o ∈ hG.ancestorFinset o v.1 :=
    hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o v.1)
  have hoAc : o ∈ hG.ancestorFinset o c :=
    hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o c)
  have hcardAu : Au.card = G.vertexLength o u.1 := by
    dsimp [Au]; rw [Finset.card_erase_of_mem hoAu, hG.card_ancestorFinset]; omega
  have hcardAv : Av.card = G.vertexLength o v.1 := by
    dsimp [Av]; rw [Finset.card_erase_of_mem hoAv, hG.card_ancestorFinset]; omega
  have hcardAc : Ac.card = G.vertexLength o c := by
    dsimp [Ac]; rw [Finset.card_erase_of_mem hoAc, hG.card_ancestorFinset]; omega
  simp only [hfilterAu, hfilterAv, hfilterAc, hfilter_u, hfilter_v, Finset.card_singleton,
    hcardAu, hcardAv, hcardAc, RootedTreeSpace.depth_branch]
  ring

/-- The vertex embedding `RootedTreeSpace.vertex hG o` is an isometric embedding of `(V, G.dist)`
into `RootedTreeSpace hG o`. -/
theorem dist_vertex_vertex {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o u v : V) :
    dist (RootedTreeSpace.vertex hG o u) (RootedTreeSpace.vertex hG o v) = G.dist u v := by
  classical
  by_cases hu : u = o
  · subst hu
    rw [RootedTreeSpace.vertex_root, dist_root_eq_depth, RootedTreeSpace.depth_vertex,
      SimpleGraph.vertexLength_def]
  · by_cases hv : v = o
    · subst hv
      rw [dist_comm, RootedTreeSpace.vertex_root, dist_root_eq_depth, RootedTreeSpace.depth_vertex,
        SimpleGraph.vertexLength_def, SimpleGraph.dist_comm]
    · rw [RootedTreeSpace.vertex_of_ne hG hu, RootedTreeSpace.vertex_of_ne hG hv]
      by_cases huv : u = v
      · subst huv; simp [dist_self]
      · have huv_sub : (⟨u, hu⟩ : {w : V // w ≠ o}) ≠ ⟨v, hv⟩ :=
          fun h ↦ huv (congrArg Subtype.val h)
        by_cases hanc_uv : hG.IsAncestor o u v
        · rw [dist_branch_branch_of_isAncestor_ne hG o huv_sub hanc_uv,
            RootedTreeSpace.depth_branch, RootedTreeSpace.depth_branch]
          have hdist := hG.isAncestor_iff_dist_add_dist_eq.mp hanc_uv
          have hnat : G.dist o v - G.dist o u = G.dist u v := by omega
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def]
          have hle : G.dist o u ≤ G.dist o v := by omega
          have hcast : ((G.dist o v - G.dist o u : ℕ) : ℝ) =
              (G.dist o v : ℝ) - (G.dist o u : ℝ) := Nat.cast_sub hle
          linarith [show ((G.dist o v - G.dist o u : ℕ) : ℝ) = (G.dist u v : ℝ) by
            exact_mod_cast hnat]
        · by_cases hanc_vu : hG.IsAncestor o v u
          · rw [dist_comm, dist_branch_branch_of_isAncestor_ne hG o huv_sub.symm hanc_vu,
              RootedTreeSpace.depth_branch, RootedTreeSpace.depth_branch, SimpleGraph.dist_comm]
            have hdist := hG.isAncestor_iff_dist_add_dist_eq.mp hanc_vu
            have hnat : G.dist o u - G.dist o v = G.dist v u := by omega
            rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def]
            have hle : G.dist o v ≤ G.dist o u := by omega
            have hcast : ((G.dist o u - G.dist o v : ℕ) : ℝ) =
                (G.dist o u : ℝ) - (G.dist o v : ℝ) := Nat.cast_sub hle
            linarith [show ((G.dist o u - G.dist o v : ℕ) : ℝ) = (G.dist v u : ℝ) by
              exact_mod_cast hnat]
          · rw [dist_branch_branch_of_not_isAncestor hG o hanc_uv hanc_vu,
              RootedTreeSpace.depth_branch, RootedTreeSpace.depth_branch]
            let c : V := treeLCA hG o u v
            obtain ⟨hcu, hcv, hAncEq⟩ := treeLCA_spec hG o u v
            have hdist_ou : G.dist o c + G.dist c u = G.dist o u :=
              hG.isAncestor_iff_dist_add_dist_eq.mp hcu
            have hdist_ov : G.dist o c + G.dist c v = G.dist o v :=
              hG.isAncestor_iff_dist_add_dist_eq.mp hcv
            have hhead : ∀ {a b : V} (p : G.Walk a b), p.support.head? = some a := fun p ↦ by
              cases p <;> rfl
            have hdisj :
                List.Disjoint (hG.uniquePath u c).support (hG.uniquePath c v).support.tail := by
              intro w hwu hwv_tail
              have hwv : w ∈ (hG.uniquePath c v).support := List.mem_of_mem_tail hwv_tail
              have hwc_ne : w ≠ c := by
                intro hwc
                subst hwc
                have hnodup : (hG.uniquePath c v).support.Nodup :=
                  (hG.uniquePath_isPath c v).support_nodup
                have h0 := hhead (hG.uniquePath c v)
                cases hsupp : (hG.uniquePath c v).support with
                | nil => simp [hsupp] at hwv_tail
                | cons a tl =>
                  rw [hsupp] at h0 hnodup hwv_tail
                  injection h0 with ha; subst ha
                  rw [List.tail_cons] at hwv_tail
                  rw [List.nodup_cons] at hnodup
                  exact hnodup.1 hwv_tail
              have h1 : G.dist u w + G.dist w c = G.dist u c :=
                hG.dist_add_dist_eq_of_mem_uniquePath_support hwu
              have h2 : G.dist c w + G.dist w v = G.dist c v :=
                hG.dist_add_dist_eq_of_mem_uniquePath_support hwv
              have htri_ow : G.dist o w ≤ G.dist o c + G.dist c w := hG.connected.dist_triangle
              have htri_ou : G.dist o u ≤ G.dist o w + G.dist w u := hG.connected.dist_triangle
              have htri_ov : G.dist o v ≤ G.dist o w + G.dist w v := hG.connected.dist_triangle
              have hwc_comm : G.dist w c = G.dist c w := SimpleGraph.dist_comm
              have hwu_comm : G.dist w u = G.dist u w := SimpleGraph.dist_comm
              have hcu_comm : G.dist c u = G.dist u c := SimpleGraph.dist_comm
              have hwu_anc : hG.IsAncestor o w u :=
                hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
              have hwv_anc : hG.IsAncestor o w v :=
                hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
              have hwc_anc : hG.IsAncestor o w c :=
                (hAncEq w).mp ⟨hwu_anc, hwv_anc⟩
              have hcw_anc : hG.IsAncestor o c w :=
                hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
              exact hwc_ne (hG.isAncestor_antisymm hwc_anc hcw_anc)
            have hpath_uv : ((hG.uniquePath u c).append (hG.uniquePath c v)).IsPath := by
              rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
              exact List.nodup_append.mpr ⟨(hG.uniquePath_isPath u c).support_nodup,
                (hG.uniquePath_isPath c v).support_nodup.sublist (List.tail_sublist _),
                List.disjoint_iff_ne.mp hdisj⟩
            have heq_uv : (hG.uniquePath u c).append (hG.uniquePath c v) = hG.uniquePath u v :=
              hG.uniquePath_eq_of_isPath hpath_uv
            have hdist_uv : G.dist u c + G.dist c v = G.dist u v := by
              rw [← hG.uniquePath_length_eq_dist u c, ← hG.uniquePath_length_eq_dist c v,
                ← hG.uniquePath_length_eq_dist u v, ← SimpleGraph.Walk.length_append, heq_uv]
            rw [SimpleGraph.dist_comm (G := G) (u := c) (v := u)] at hdist_ou
            have hnat : G.dist u v + 2 * G.dist o c = G.dist o u + G.dist o v := by omega
            have hreal : (G.dist u v : ℝ) + 2 * (G.dist o c : ℝ) =
                (G.vertexLength o u : ℝ) + (G.vertexLength o v : ℝ) := by
              simp only [SimpleGraph.vertexLength_def]
              exact_mod_cast hnat
            simp only [SimpleGraph.vertexLength_def] at hreal ⊢
            linarith

end RootedTreeMetric

section TreeBoundarySection

/-- An infinite non-backtracking vertex ray `v 0 = o, v 1, v 2, ...` in a rooted tree `(G, o)`. -/
@[ext] structure TreeVertexRay {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) where
  /-- Sequence of vertices along the ray. -/
  toFun : ℕ → V
  /-- The ray starts at the root `o`. -/
  map_zero' : toFun 0 = o
  /-- Each step advances from parent to child. -/
  isChild_step' : ∀ n : ℕ, hG.IsChild o (toFun n) (toFun (n + 1))

instance instFunLikeTreeVertexRay {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) :
    FunLike (TreeVertexRay hG o) ℕ V where
  coe r := r.toFun
  coe_injective _ _ h := TreeVertexRay.ext h

@[simp]
theorem TreeVertexRay.apply_zero {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {o : V}
    (r : TreeVertexRay hG o) : r 0 = o := r.map_zero'

theorem TreeVertexRay.isChild_step {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {o : V}
    (r : TreeVertexRay hG o) (n : ℕ) : hG.IsChild o (r n) (r (n + 1)) := r.isChild_step' n

@[simp]
theorem TreeVertexRay.vertexLength_apply {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {o : V}
    (r : TreeVertexRay hG o) (n : ℕ) : G.vertexLength o (r n) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [(r.isChild_step n).vertexLength_eq, ih]

theorem TreeVertexRay.isAncestor_of_le {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {o : V}
    (r : TreeVertexRay hG o) {m n : ℕ} (hmn : m ≤ n) : hG.IsAncestor o (r m) (r n) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp hmn
    subst hm; exact hG.isAncestor_refl o (r 0)
  | succ n ih =>
    rcases Nat.of_le_succ hmn with hle | rfl
    · exact hG.isAncestor_trans (ih hle) (r.isChild_step n).isAncestor
    · exact hG.isAncestor_refl o (r (n + 1))

theorem TreeVertexRay.ne_root_of_pos {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {o : V}
    (r : TreeVertexRay hG o) {n : ℕ} (hn : 0 < n) : r n ≠ o := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (r.isChild_step k).ne_root

theorem TreeVertexRay.eq_of_isAncestor {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {o : V}
    (r : TreeVertexRay hG o) {n : ℕ} {w : V} (hanc : hG.IsAncestor o w (r n)) :
    w = r (G.vertexLength o w) := by
  have hlen_le : G.vertexLength o w ≤ n := by
    simpa [r.vertexLength_apply n] using hG.vertexLength_le_of_isAncestor hanc
  have hanc' : hG.IsAncestor o (r (G.vertexLength o w)) (r n) := r.isAncestor_of_le hlen_le
  have h1 : G.dist o w + G.dist w (r n) = G.dist o (r n) :=
    hG.isAncestor_iff_dist_add_dist_eq.mp hanc
  have h2 : G.dist o (r (G.vertexLength o w)) + G.dist (r (G.vertexLength o w)) (r n) =
      G.dist o (r n) := hG.isAncestor_iff_dist_add_dist_eq.mp hanc'
  have hlen1 : G.dist o w = G.vertexLength o w := rfl
  have hlen2 : G.dist o (r (G.vertexLength o w)) = G.vertexLength o w := by
    rw [← SimpleGraph.vertexLength_def, r.vertexLength_apply]
  have hdist_eq : G.dist w (r n) = G.dist (r (G.vertexLength o w)) (r n) := by omega
  have hpath1 : (hG.uniquePath o w).append (hG.uniquePath w (r n)) = hG.uniquePath o (r n) :=
    hG.uniquePath_append_of_mem_support hanc
  have hpath2 : (hG.uniquePath o (r (G.vertexLength o w))).append
      (hG.uniquePath (r (G.vertexLength o w)) (r n)) = hG.uniquePath o (r n) :=
    hG.uniquePath_append_of_mem_support hanc'
  have hlen_p1 : (hG.uniquePath o w).length = G.vertexLength o w :=
    hG.uniquePath_length_eq_dist o w
  have hget1 := SimpleGraph.Walk.getVert_append (hG.uniquePath o w) (hG.uniquePath w (r n))
    (G.vertexLength o w)
  have hget2 := SimpleGraph.Walk.getVert_append (hG.uniquePath o (r (G.vertexLength o w)))
    (hG.uniquePath (r (G.vertexLength o w)) (r n)) (G.vertexLength o w)
  rw [hlen_p1, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self,
    SimpleGraph.Walk.getVert_zero] at hget1
  have hlen_p2 : (hG.uniquePath o (r (G.vertexLength o w))).length = G.vertexLength o w := by
    rw [hG.uniquePath_length_eq_dist, ← SimpleGraph.vertexLength_def, r.vertexLength_apply]
  rw [hlen_p2, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self,
    SimpleGraph.Walk.getVert_zero] at hget2
  rw [hpath1] at hget1
  rw [hpath2] at hget2
  exact hget1.symm.trans hget2

/-- In a nontrivial tree without terminal vertices, there is a `TreeVertexRay` passing through
any prescribed vertex `v`. -/
theorem exists_treeVertexRay_through {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (hnt : G.HasNoTerminalVertices) (v : V) :
    ∃ r : TreeVertexRay hG o, r (G.vertexLength o v) = v := by
  classical
  have hchild : ∀ w : V, (hG.children o w).Nonempty :=
    hG.children_nonempty_of_hasNoTerminalVertices o hnt
  let step : V → V := fun w ↦ Classical.choose (hchild w)
  have hstep : ∀ w, hG.IsChild o w (step w) := fun w ↦ Classical.choose_spec (hchild w)
  let k : ℕ := G.vertexLength o v
  let p := hG.uniquePath o v
  have hp_len : p.length = k := hG.uniquePath_length_eq_dist o v
  let f : ℕ → V := fun n ↦ if n ≤ k then p.getVert n else step^[n - k] v
  have hf_le : ∀ {n : ℕ}, n ≤ k → f n = p.getVert n := fun hn ↦ ite_eq_left hn
  have hf_gt : ∀ {n : ℕ}, k < n → f n = step^[n - k] v := fun hn ↦
    ite_eq_right (not_le.mpr hn)
  have hf_k : f k = v := by rw [hf_le le_rfl, ← hp_len, SimpleGraph.Walk.getVert_length]
  have hf_step_ge : ∀ j : ℕ, hG.IsChild o (step^[j] v) (step^[j + 1] v) := by
    intro j
    rw [Function.iterate_succ_apply' step j v]
    exact hstep _
  have hget_left : ∀ {m : ℕ}, m ≤ k → G.dist o (p.getVert m) ≤ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hadj : G.Adj (p.getVert m) (p.getVert (m + 1)) :=
        p.adj_getVert_succ (by omega)
      have h1 : G.dist o (p.getVert (m + 1)) ≤
          G.dist o (p.getVert m) + G.dist (p.getVert m) (p.getVert (m + 1)) :=
        hG.connected.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h1
      have h2 := ih (by omega)
      omega
  have hget_right : ∀ {j : ℕ}, j ≤ k → G.dist (p.getVert (k - j)) v ≤ j := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.sub_zero, ← hp_len, SimpleGraph.Walk.getVert_length, SimpleGraph.dist_self,
        le_refl]
    | succ j ih =>
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      have hadj : G.Adj (p.getVert (k - (j + 1))) (p.getVert (k - j)) := by
        rw [hsub]; exact p.adj_getVert_succ (by omega)
      have h1 : G.dist (p.getVert (k - (j + 1))) v ≤
          G.dist (p.getVert (k - (j + 1))) (p.getVert (k - j)) +
            G.dist (p.getVert (k - j)) v :=
        hG.connected.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h1
      have h2 := ih (by omega)
      omega
  have hget_dist : ∀ {m : ℕ}, m ≤ k → G.dist o (p.getVert m) = m := by
    intro m hm
    have h1 := hget_left hm
    have h2 : G.dist (p.getVert m) v ≤ k - m := by
      have hr := hget_right (j := k - m) (by omega)
      have hsub : k - (k - m) = m := by omega
      rwa [hsub] at hr
    have htri : G.dist o v ≤ G.dist o (p.getVert m) + G.dist (p.getVert m) v :=
      hG.connected.dist_triangle
    have hov : G.dist o v = k := rfl
    omega
  refine ⟨⟨f, by rw [hf_le (Nat.zero_le k), SimpleGraph.Walk.getVert_zero], fun n ↦ ?_⟩, hf_k⟩
  by_cases hn_lt : n + 1 ≤ k
  · rw [hf_le (by omega), hf_le hn_lt, hG.isChild_iff_adj_and_dist_eq]
    refine ⟨p.adj_getVert_succ (by omega), ?_⟩
    rw [hget_dist hn_lt, hget_dist (by omega)]
  · by_cases hnk : n = k
    · subst hnk
      rw [hf_k, hf_gt (Nat.lt_succ_self k)]
      have hsub : k + 1 - k = 1 := by omega
      rw [hsub]
      simpa using hf_step_ge 0
    · have hk_lt : k < n := by omega
      rw [hf_gt hk_lt, hf_gt (by omega)]
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub]
      exact hf_step_ge (n - k)

/-- Nonemptiness of `TreeVertexRay hG o` when `V` is nontrivial and `G` has no dead ends. -/
theorem nonempty_treeVertexRay {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (hnd : G.HasNoTerminalVertices) :
    Nonempty (TreeVertexRay hG o) :=
  let ⟨r, _⟩ := exists_treeVertexRay_through hG o hnd o
  ⟨r⟩

private noncomputable def treeVertexRayFun {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} (r : TreeVertexRay hG o) (t : Set.Ici (0 : ℝ)) :
    RootedTreeSpace hG o :=
  if ht : t.1 = 0 then .root
  else
    let n : ℕ := Nat.ceil t.1
    have hn_pos : 0 < n := Nat.ceil_pos.mpr (lt_of_le_of_ne t.2 (Ne.symm ht))
    have hceil_lt : (n : ℝ) - 1 < t.1 := by
      have := Nat.ceil_lt_add_one t.2
      linarith
    have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn_pos, Nat.cast_one]
    .branch ⟨r n, r.ne_root_of_pos hn_pos⟩
      ⟨t.1 - ((n - 1 : ℕ) : ℝ), ⟨by linarith, by linarith [Nat.le_ceil t.1]⟩⟩

private lemma dist_treeVertexRayFun {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} (r : TreeVertexRay hG o) (t₁ t₂ : Set.Ici (0 : ℝ)) :
    dist (treeVertexRayFun r t₁) (treeVertexRayFun r t₂) = |t₁.1 - t₂.1| := by
  have haux : ∀ {a b : Set.Ici (0 : ℝ)}, a.1 ≤ b.1 →
      dist (treeVertexRayFun r a) (treeVertexRayFun r b) = b.1 - a.1 := by
    intro a b hab
    by_cases ha : a.1 = 0
    · have ha_eq : treeVertexRayFun r a = .root := dite_eq_left ha
      rw [ha_eq]
      by_cases hb : b.1 = 0
      · have hb_eq : treeVertexRayFun r b = .root := dite_eq_left hb
        rw [hb_eq, dist_self]; linarith
      · dsimp [treeVertexRayFun]
        rw [dite_eq_right hb, dist_root_eq_depth, RootedTreeSpace.depth_branch,
          r.vertexLength_apply]
        dsimp only
        have hn : 0 < Nat.ceil b.1 := Nat.ceil_pos.mpr (lt_of_le_of_ne b.2 (Ne.symm hb))
        rw [Nat.cast_sub hn, Nat.cast_one]; linarith
    · have hb : b.1 ≠ 0 := fun hb0 ↦ by rw [hb0] at hab; exact ha (le_antisymm hab a.2)
      dsimp [treeVertexRayFun]
      rw [dite_eq_right ha, dite_eq_right hb]
      set n₁ : ℕ := Nat.ceil a.1
      set n₂ : ℕ := Nat.ceil b.1
      have hn₁ : 0 < n₁ := Nat.ceil_pos.mpr (lt_of_le_of_ne a.2 (Ne.symm ha))
      have hn₂ : 0 < n₂ := Nat.ceil_pos.mpr (lt_of_le_of_ne b.2 (Ne.symm hb))
      have hn₁₂ : n₁ ≤ n₂ := Nat.ceil_mono hab
      by_cases heq : n₁ = n₂
      · have hsub_eq : (⟨r n₁, r.ne_root_of_pos hn₁⟩ : {w : V // w ≠ o}) =
            ⟨r n₂, r.ne_root_of_pos hn₂⟩ := Subtype.ext (congrArg r heq)
        have hceil_eq : Nat.ceil a.1 = Nat.ceil b.1 := heq
        rw [hsub_eq, dist_branch_branch_of_eq]
        dsimp only
        rw [hceil_eq, abs_of_nonpos (by linarith)]
        ring
      · have hne_sub : (⟨r n₁, r.ne_root_of_pos hn₁⟩ : {w : V // w ≠ o}) ≠
            ⟨r n₂, r.ne_root_of_pos hn₂⟩ := by
          intro h
          have hlen := congrArg (G.vertexLength o ∘ Subtype.val) h
          simp only [Function.comp_apply, r.vertexLength_apply] at hlen
          exact heq hlen
        rw [dist_branch_branch_of_isAncestor_ne hG o hne_sub (r.isAncestor_of_le hn₁₂),
          RootedTreeSpace.depth_branch, RootedTreeSpace.depth_branch,
          r.vertexLength_apply, r.vertexLength_apply]
        dsimp only
        rw [Nat.cast_sub hn₁, Nat.cast_sub hn₂, Nat.cast_one]
        ring
  rcases le_total t₁.1 t₂.1 with h12 | h21
  · rw [haux h12, abs_of_nonpos (by linarith)]; ring
  · rw [dist_comm, haux h21, abs_of_nonneg (by linarith)]

/-- Unit-speed geodesic ray in `RootedTreeSpace hG o` starting at `root` induced by a combinatorial
vertex ray `r : TreeVertexRay hG o`. -/
noncomputable def TreeVertexRay.toGeodesicRay {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} (r : TreeVertexRay hG o) :
    Metric.GeodesicRay (RootedTreeSpace.root : RootedTreeSpace hG o) :=
  ⟨⟨treeVertexRayFun r,
      Isometry.continuous (fun a b ↦ by
        rw [edist_dist, edist_dist, dist_treeVertexRayFun, Subtype.dist_eq, Real.dist_eq])⟩,
    dite_eq_left rfl,
    dist_treeVertexRayFun r⟩

@[simp]
theorem TreeVertexRay.toGeodesicRay_nat {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} (r : TreeVertexRay hG o) (n : ℕ) :
    r.toGeodesicRay ⟨n, Nat.cast_nonneg n⟩ = RootedTreeSpace.vertex hG o (r n) := by
  cases n with
  | zero =>
    have h0 : (⟨((0 : ℕ) : ℝ), Nat.cast_nonneg 0⟩ : Set.Ici (0 : ℝ)) = ⟨0, le_rfl⟩ :=
      Subtype.ext Nat.cast_zero
    rw [h0, r.toGeodesicRay.apply_zero, r.apply_zero, RootedTreeSpace.vertex_root]
  | succ n =>
    change treeVertexRayFun r ⟨((n + 1 : ℕ) : ℝ), Nat.cast_nonneg (n + 1)⟩ =
      RootedTreeSpace.vertex hG o (r (n + 1))
    dsimp [treeVertexRayFun]
    rw [dite_eq_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
      RootedTreeSpace.vertex_of_ne hG (r.ne_root_of_pos (Nat.succ_pos n))]
    have hceil : Nat.ceil (((n + 1 : ℕ) : ℝ)) = n + 1 := Nat.ceil_natCast (n + 1)
    have hcast : (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    congr 1
    · exact Subtype.ext (by simp only [hceil])
    · ext
      dsimp only
      simp only [hceil, Nat.add_sub_cancel]
      push_cast; ring

/-- Representation of `r.toGeodesicRay t` as a branch point for any positive time `t.1 ≠ 0`. -/
theorem TreeVertexRay.toGeodesicRay_eq_branch {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} (r : TreeVertexRay hG o) {t : Set.Ici (0 : ℝ)} (ht : t.1 ≠ 0) :
    ∃ (hn : 0 < Nat.ceil t.1) (s : Set.Ioc (0 : ℝ) 1),
      r.toGeodesicRay t = .branch ⟨r (Nat.ceil t.1), r.ne_root_of_pos hn⟩ s := by
  have hn : 0 < Nat.ceil t.1 := Nat.ceil_pos.mpr (lt_of_le_of_ne t.2 (Ne.symm ht))
  have hcast_sub : ((Nat.ceil t.1 - 1 : ℕ) : ℝ) = (Nat.ceil t.1 : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  refine ⟨hn, ⟨t.1 - ((Nat.ceil t.1 - 1 : ℕ) : ℝ),
    ⟨by linarith [Nat.ceil_lt_add_one t.2], by linarith [Nat.le_ceil t.1]⟩⟩, ?_⟩
  change treeVertexRayFun r t = _
  dsimp [treeVertexRayFun]
  rw [dite_eq_right ht]

/-- Two vertex rays agreeing at `Nat.ceil t.1` induce the same geodesic ray point at time `t`. -/
theorem TreeVertexRay.toGeodesicRay_eq_of_apply_ceil_eq {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} {r₁ r₂ : TreeVertexRay hG o} {t : Set.Ici (0 : ℝ)}
    (h : r₁ (Nat.ceil t.1) = r₂ (Nat.ceil t.1)) :
    r₁.toGeodesicRay t = r₂.toGeodesicRay t := by
  by_cases ht0 : t.1 = 0
  · have ht_eq : t = ⟨0, le_rfl⟩ := Subtype.ext ht0
    subst ht_eq; simp
  · change treeVertexRayFun r₁ t = treeVertexRayFun r₂ t
    dsimp [treeVertexRayFun]
    rw [dite_eq_right ht0, dite_eq_right ht0]
    congr 1; exact Subtype.ext h

private lemma ge_toGeodesicRay_injective {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} :
    Function.Injective (TreeVertexRay.toGeodesicRay (hG := hG) (o := o)) := by
  intro r₁ r₂ h
  ext n
  have h1 := congrFun (congrArg DFunLike.coe h) ⟨n, Nat.cast_nonneg n⟩
  rw [r₁.toGeodesicRay_nat, r₂.toGeodesicRay_nat] at h1
  have hdist := congrArg (dist (RootedTreeSpace.vertex hG o (r₁ n))) h1
  rw [dist_self, dist_vertex_vertex, eq_comm] at hdist
  have hnat : G.dist (r₁ n) (r₂ n) = 0 := Nat.cast_eq_zero.mp hdist
  exact hG.connected.dist_eq_zero_iff.mp hnat

private lemma exists_treeVertexRay_of_geodesicRay {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V)
    (γ : Metric.GeodesicRay (RootedTreeSpace.root : RootedTreeSpace hG o)) :
    ∃ r : TreeVertexRay hG o, r.toGeodesicRay = γ := by
  have hdepth : ∀ t : Set.Ici (0 : ℝ), (γ t).depth = t.1 := fun t ↦ by
    rw [← dist_root_eq_depth, γ.dist_base_apply t]
  have hnat_vert : ∀ n : ℕ, ∃ v : V,
      γ ⟨n, Nat.cast_nonneg n⟩ = RootedTreeSpace.vertex hG o v ∧ G.vertexLength o v = n := by
    intro n
    cases n with
    | zero =>
      refine ⟨o, ?_, by simp⟩
      have h0 : γ ⟨(0 : ℕ), Nat.cast_nonneg 0⟩ = .root := by simp
      rw [RootedTreeSpace.vertex_root]; exact h0
    | succ n =>
      have hd := hdepth ⟨(n + 1 : ℕ), Nat.cast_nonneg _⟩
      cases hγ : γ ⟨(n + 1 : ℕ), Nat.cast_nonneg _⟩ with
      | root =>
        rw [hγ, RootedTreeSpace.depth_root] at hd
        have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        linarith
      | branch u s =>
        rw [hγ, RootedTreeSpace.depth_branch] at hd
        have hs_le : s.1 ≤ 1 := s.2.2
        have hs_pos : 0 < s.1 := s.2.1
        have hlen_nat : G.vertexLength o u.1 = n + 1 := by
          have hlt1 : (G.vertexLength o u.1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by
            push_cast at hd ⊢; linarith
          have hgt1 : (n : ℝ) < (G.vertexLength o u.1 : ℝ) := by push_cast at hd; linarith
          have h1 : G.vertexLength o u.1 < n + 2 := Nat.cast_lt.mp hlt1
          have h2 : n < G.vertexLength o u.1 := Nat.cast_lt.mp hgt1
          omega
        have hs_eq : s = ⟨1, zero_lt_one, le_rfl⟩ := by
          ext; push_cast at hd; rw [hlen_nat] at hd; push_cast at hd; linarith
        subst hs_eq
        refine ⟨u.1, ?_, hlen_nat⟩
        rw [RootedTreeSpace.vertex_of_ne hG u.2]
  choose v hv_eq hv_len using hnat_vert
  have hv_child : ∀ n : ℕ, hG.IsChild o (v n) (v (n + 1)) := by
    intro n
    rw [hG.isChild_iff_adj_and_dist_eq]
    refine ⟨?_, by rw [← SimpleGraph.vertexLength_def, ← SimpleGraph.vertexLength_def,
      hv_len n, hv_len (n + 1)]⟩
    rw [← SimpleGraph.dist_eq_one_iff_adj]
    have hdist_r : (G.dist (v n) (v (n + 1)) : ℝ) = ((1 : ℕ) : ℝ) := by
      rw [← dist_vertex_vertex hG o, ← hv_eq n, ← hv_eq (n + 1), γ.dist_apply]
      push_cast; rw [abs_of_nonpos (by linarith)]; ring
    exact Nat.cast_injective hdist_r
  let r : TreeVertexRay hG o := ⟨v, by
    have h0 := hv_len 0
    exact (hG.vertexLength_eq_zero_iff).mp h0, hv_child⟩
  refine ⟨r, Metric.GeodesicRay.ext fun t ↦ ?_⟩
  by_cases ht : t.1 = 0
  · have ht0 : t = ⟨0, le_rfl⟩ := Subtype.ext ht
    subst ht0
    have h0_r : r.toGeodesicRay ⟨0, le_rfl⟩ = .root := r.toGeodesicRay.apply_zero
    rw [h0_r, γ.apply_zero]
  · set n : ℕ := Nat.ceil t.1
    have hn_pos : 0 < n := Nat.ceil_pos.mpr (lt_of_le_of_ne t.2 (Ne.symm ht))
    have ht_lt_n : t.1 ≤ (n : ℝ) := Nat.le_ceil t.1
    have hn1_lt_t : (n : ℝ) - 1 < t.1 := by linarith [Nat.ceil_lt_add_one t.2]
    have hdist_tn : dist (γ t) (γ ⟨n, Nat.cast_nonneg n⟩) = (n : ℝ) - t.1 := by
      rw [γ.dist_apply, abs_of_nonpos (by linarith)]; ring
    have hγn : γ ⟨n, Nat.cast_nonneg n⟩ =
        .branch ⟨r n, r.ne_root_of_pos hn_pos⟩ ⟨1, zero_lt_one, le_rfl⟩ := by
      have hv_n : γ ⟨n, Nat.cast_nonneg n⟩ = RootedTreeSpace.vertex hG o (r n) := hv_eq n
      rw [hv_n, RootedTreeSpace.vertex_of_ne hG (r.ne_root_of_pos hn_pos)]
    have hdt := hdepth t
    cases hγt : γ t with
    | root =>
      rw [hγt, RootedTreeSpace.depth_root] at hdt
      exact absurd hdt.symm ht
    | branch u s =>
      rw [hγt, RootedTreeSpace.depth_branch] at hdt
      have hu_len : G.vertexLength o u.1 = n := by
        have hlt1 : (G.vertexLength o u.1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [s.2.1]
        have hgt1 : ((n - 1 : ℕ) : ℝ) < (G.vertexLength o u.1 : ℝ) := by
          rw [Nat.cast_sub hn_pos, Nat.cast_one]; linarith [s.2.2]
        have h1 : G.vertexLength o u.1 < n + 1 := Nat.cast_lt.mp hlt1
        have h2 : n - 1 < G.vertexLength o u.1 := Nat.cast_lt.mp hgt1
        omega
      have hu_eq : u = ⟨r n, r.ne_root_of_pos hn_pos⟩ := by
        by_contra hu_ne
        rw [hγt, hγn] at hdist_tn
        by_cases hanc_ur : hG.IsAncestor o u.1 (r n)
        · have hlen_lt := hG.vertexLength_lt_of_isAncestor_ne hanc_ur
            (fun h ↦ hu_ne (Subtype.ext h))
          rw [hu_len, r.vertexLength_apply] at hlen_lt
          omega
        · by_cases hanc_ru : hG.IsAncestor o (r n) u.1
          · have hlen_lt := hG.vertexLength_lt_of_isAncestor_ne hanc_ru
              (fun h ↦ hu_ne (Subtype.ext h.symm))
            rw [hu_len, r.vertexLength_apply] at hlen_lt
            omega
          · rw [dist_branch_branch_of_not_isAncestor hG o hanc_ur hanc_ru,
              RootedTreeSpace.depth_branch, RootedTreeSpace.depth_branch,
              hu_len, r.vertexLength_apply] at hdist_tn
            have hlca_anc : hG.IsAncestor o (treeLCA hG o u.1 (r n)) u.1 :=
              (treeLCA_spec hG o u.1 (r n)).1
            have hlca_ne : treeLCA hG o u.1 (r n) ≠ u.1 := fun h ↦
              hanc_ur (h ▸ (treeLCA_spec hG o u.1 (r n)).2.1)
            have hlca_lt := hG.vertexLength_lt_of_isAncestor_ne hlca_anc hlca_ne
            rw [hu_len] at hlca_lt
            have hlca_cast : (G.vertexLength o (treeLCA hG o u.1 (r n)) : ℝ) ≤ (n : ℝ) - 1 := by
              have : G.vertexLength o (treeLCA hG o u.1 (r n)) ≤ n - 1 := by omega
              have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                rw [Nat.cast_sub hn_pos, Nat.cast_one]
              rw [← hcast]
              exact Nat.cast_le.mpr this
            linarith [s.2.1, s.2.2]
      subst hu_eq
      rw [r.vertexLength_apply] at hdt
      change treeVertexRayFun r t = _
      dsimp [treeVertexRayFun]
      rw [dite_eq_right ht]
      congr 1
      ext
      dsimp only
      rw [Nat.cast_sub hn_pos, Nat.cast_one]
      linarith

/-- Canonical equivalence between unit-speed geodesic rays starting at `root` and infinite
non-backtracking vertex paths `TreeVertexRay hG o`. -/
noncomputable def treeRayEquivVertexRay {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) :
    Metric.GeodesicRay (RootedTreeSpace.root : RootedTreeSpace hG o) ≃ TreeVertexRay hG o :=
  (Equiv.ofBijective TreeVertexRay.toGeodesicRay
    ⟨ge_toGeodesicRay_injective, exists_treeVertexRay_of_geodesicRay hG o⟩).symm

@[simp]
theorem treeRayEquivVertexRay_symm_apply {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (r : TreeVertexRay hG o) :
    (treeRayEquivVertexRay hG o).symm r = r.toGeodesicRay := by
  dsimp [treeRayEquivVertexRay]; rfl

@[simp]
theorem treeRayEquivVertexRay_toGeodesicRay {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (r : TreeVertexRay hG o) :
    treeRayEquivVertexRay hG o r.toGeodesicRay = r :=
  (treeRayEquivVertexRay hG o).right_inv r

/-- In a rooted tree `(RootedTreeSpace hG o, .root)`, every asymptotic ray equivalence class has a
unique geodesic ray representative starting at `root`. -/
theorem uniqueRayRepresentatives_rootedTreeSpace {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) :
    UniqueRayRepresentatives (RootedTreeSpace hG o) .root := by
  intro γ₁ γ₂ ⟨C, hC, hbd⟩
  obtain ⟨r₁, rfl⟩ := exists_treeVertexRay_of_geodesicRay hG o γ₁
  obtain ⟨r₂, rfl⟩ := exists_treeVertexRay_of_geodesicRay hG o γ₂
  congr 1
  by_contra hne
  have hex : ∃ n : ℕ, r₁ n ≠ r₂ n := by
    by_contra hall; push Not at hall; exact hne (TreeVertexRay.ext (funext hall))
  classical
  let k : ℕ := Nat.find hex
  have hk_ne : r₁ k ≠ r₂ k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq0 : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk_eq0, r₁.apply_zero, r₂.apply_zero] at hk_ne
    exact hk_ne rfl
  let m : ℕ := k - 1
  have hm_eq : r₁ m = r₂ m := by
    by_contra hne_m
    exact absurd (Nat.find_min' hex hne_m) (by omega)
  let N : ℕ := m + Nat.ceil C + 1
  have hN_ge : m ≤ N := by omega
  have hanc₁ : hG.IsAncestor o (r₁ m) (r₁ N) := r₁.isAncestor_of_le hN_ge
  have hanc₂ : hG.IsAncestor o (r₁ m) (r₂ N) := hm_eq ▸ r₂.isAncestor_of_le hN_ge
  have hnot_anc₁₂ : ¬ hG.IsAncestor o (r₁ N) (r₂ N) := by
    intro h12
    have hk_le : k ≤ N := by omega
    have hk_anc : hG.IsAncestor o (r₁ k) (r₂ N) :=
      hG.isAncestor_trans (r₁.isAncestor_of_le hk_le) h12
    have hq := r₂.eq_of_isAncestor hk_anc
    rw [r₁.vertexLength_apply] at hq
    exact hk_ne hq
  have hnot_anc₂₁ : ¬ hG.IsAncestor o (r₂ N) (r₁ N) := by
    intro h21
    have hk_le : k ≤ N := by omega
    have hk_anc : hG.IsAncestor o (r₂ k) (r₁ N) :=
      hG.isAncestor_trans (r₂.isAncestor_of_le hk_le) h21
    have hq := r₁.eq_of_isAncestor hk_anc
    rw [r₂.vertexLength_apply] at hq
    exact hk_ne hq.symm
  have h1N_ne : r₁ N ≠ o := r₁.ne_root_of_pos (by omega)
  have h2N_ne : r₂ N ≠ o := r₂.ne_root_of_pos (by omega)
  have hlca_le : G.vertexLength o (treeLCA hG o (r₁ N) (r₂ N)) ≤ m := by
    by_contra hgt
    push Not at hgt
    have hk_le_lca : k ≤ G.vertexLength o (treeLCA hG o (r₁ N) (r₂ N)) := by omega
    have h1 := r₁.eq_of_isAncestor (treeLCA_spec hG o (r₁ N) (r₂ N)).1
    have h2 := r₂.eq_of_isAncestor (treeLCA_spec hG o (r₁ N) (r₂ N)).2.1
    have hL_eq : r₁ (G.vertexLength o (treeLCA hG o (r₁ N) (r₂ N))) =
        r₂ (G.vertexLength o (treeLCA hG o (r₁ N) (r₂ N))) := h1.symm.trans h2
    have hanc_k : hG.IsAncestor o (r₁ k) (r₂ (G.vertexLength o (treeLCA hG o (r₁ N) (r₂ N)))) :=
      hL_eq ▸ r₁.isAncestor_of_le hk_le_lca
    have hk_eq := r₂.eq_of_isAncestor hanc_k
    rw [r₁.vertexLength_apply] at hk_eq
    exact hk_ne hk_eq
  have hdist := hbd ⟨N, Nat.cast_nonneg N⟩
  rw [r₁.toGeodesicRay_nat, r₂.toGeodesicRay_nat, RootedTreeSpace.vertex_of_ne hG h1N_ne,
    RootedTreeSpace.vertex_of_ne hG h2N_ne,
    dist_branch_branch_of_not_isAncestor hG o hnot_anc₁₂ hnot_anc₂₁,
    RootedTreeSpace.depth_branch, RootedTreeSpace.depth_branch,
    r₁.vertexLength_apply, r₂.vertexLength_apply] at hdist
  have hlca_real : (G.vertexLength o (treeLCA hG o (r₁ N) (r₂ N)) : ℝ) ≤ (m : ℝ) :=
    Nat.cast_le.mpr hlca_le
  have hceil_ge : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
  have hN_real : (N : ℝ) = (m : ℝ) + (Nat.ceil C : ℝ) + 1 := by dsimp [N]; push_cast; ring
  linarith

/-- Length `|γ|` of the maximal common initial geodesic segment of two distinct rays
`r₁, r₂ : TreeVertexRay hG o` (defaulting to `0` when `r₁ = r₂`). -/
noncomputable def commonPrefixLen {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} (r₁ r₂ : TreeVertexRay hG o) : ℕ :=
  let _ := Classical.propDecidable
  if h : r₁ = r₂ then 0
  else
    have hex : ∃ n : ℕ, r₁ n ≠ r₂ n := by
      by_contra hall; push Not at hall; exact h (TreeVertexRay.ext (funext hall))
    Nat.find hex - 1

theorem le_commonPrefixLen_iff_apply_eq {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} {r₁ r₂ : TreeVertexRay hG o} (hne : r₁ ≠ r₂) (m : ℕ) :
    m ≤ commonPrefixLen r₁ r₂ ↔ r₁ m = r₂ m := by
  have hex : ∃ n : ℕ, r₁ n ≠ r₂ n := by
    by_contra hall; push Not at hall; exact hne (TreeVertexRay.ext (funext hall))
  set f : ℕ := @Nat.find (fun n ↦ r₁ n ≠ r₂ n) (fun _ ↦ Classical.propDecidable _) hex
  have hdef : commonPrefixLen r₁ r₂ = f - 1 := by
    let _ := Classical.propDecidable
    dsimp [commonPrefixLen]; rw [dite_eq_right hne]
  have hf_ne : r₁ f ≠ r₂ f := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
  have hf_min : ∀ {n : ℕ}, r₁ n ≠ r₂ n → f ≤ n := fun hn ↦
    @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hex _ hn
  have hf_pos : 0 < f := by
    by_contra hf0
    have hf0' : f = 0 := Nat.eq_zero_of_not_pos hf0
    rw [hf0', r₁.apply_zero, r₂.apply_zero] at hf_ne
    exact hf_ne rfl
  rw [hdef]
  constructor
  · intro hm
    by_contra hne_m
    have hle := hf_min hne_m
    omega
  · intro heq
    by_contra hgt
    have hf_le : f ≤ m := by omega
    have hanc1 : hG.IsAncestor o (r₁ f) (r₂ m) := by
      rw [← heq]; exact r₁.isAncestor_of_le hf_le
    have h1 := r₂.eq_of_isAncestor hanc1
    have h2 := r₂.eq_of_isAncestor (r₂.isAncestor_of_le hf_le)
    rw [r₁.vertexLength_apply] at h1
    rw [r₂.vertexLength_apply] at h2
    exact hf_ne (h1.trans h2.symm)

theorem apply_commonPrefixLen_eq {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} {r₁ r₂ : TreeVertexRay hG o} (hne : r₁ ≠ r₂) :
    r₁ (commonPrefixLen r₁ r₂) = r₂ (commonPrefixLen r₁ r₂) :=
  (le_commonPrefixLen_iff_apply_eq hne _).mp le_rfl

theorem commonPrefixLen_comm {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} (r₁ r₂ : TreeVertexRay hG o) :
    commonPrefixLen r₁ r₂ = commonPrefixLen r₂ r₁ := by
  by_cases h : r₁ = r₂
  · subst h; rfl
  · have h' : r₂ ≠ r₁ := Ne.symm h
    exact le_antisymm
      ((le_commonPrefixLen_iff_apply_eq h' _).mpr (apply_commonPrefixLen_eq h).symm)
      ((le_commonPrefixLen_iff_apply_eq h _).mpr (apply_commonPrefixLen_eq h').symm)

theorem apply_commonPrefixLen_add_one_ne {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} {r₁ r₂ : TreeVertexRay hG o} (hne : r₁ ≠ r₂) :
    r₁ (commonPrefixLen r₁ r₂ + 1) ≠ r₂ (commonPrefixLen r₁ r₂ + 1) := by
  intro heq
  have hle := (le_commonPrefixLen_iff_apply_eq hne (commonPrefixLen r₁ r₂ + 1)).mpr heq
  omega

theorem min_commonPrefixLen_le {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} {r₁ r₂ r₃ : TreeVertexRay hG o} (h13 : r₁ ≠ r₃) :
    min (commonPrefixLen r₁ r₂) (commonPrefixLen r₂ r₃) ≤ commonPrefixLen r₁ r₃ := by
  rw [le_commonPrefixLen_iff_apply_eq h13]
  set m : ℕ := min (commonPrefixLen r₁ r₂) (commonPrefixLen r₂ r₃)
  have h12 : r₁ m = r₂ m := by
    by_cases heq : r₁ = r₂
    · subst heq; rfl
    · exact (le_commonPrefixLen_iff_apply_eq heq m).mp (min_le_left _ _)
  have h23 : r₂ m = r₃ m := by
    by_cases heq : r₂ = r₃
    · subst heq; rfl
    · exact (le_commonPrefixLen_iff_apply_eq heq m).mp (min_le_right _ _)
  exact h12.trans h23

/-- Visual boundary $\partial X$ of a rooted tree `(G, o)`, realized by infinite non-backtracking
vertex rays equipped with the ultrametric $d(\lambda, \mu) = e^{-|\gamma|}$. -/
abbrev TreeBoundary {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) : Type _ :=
  TreeVertexRay hG o

/-- Visual boundary ultrametric $d(r_1, r_2) = e^{-\mathrm{commonPrefixLen}(r_1, r_2)}$ on
`TreeVertexRay hG o` (and `TreeBoundary hG o`). -/
noncomputable instance instMetricSpaceTreeVertexRay {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) : MetricSpace (TreeVertexRay hG o) where
  dist r₁ r₂ :=
    let _ := Classical.propDecidable
    if r₁ = r₂ then 0 else Real.exp (-(commonPrefixLen r₁ r₂ : ℝ))
  dist_self r := by classical simp
  dist_comm r₁ r₂ := by
    classical
    dsimp only
    by_cases h : r₁ = r₂
    · subst h; simp
    · rw [ite_eq_right (fun h' ↦ absurd h' h),
        ite_eq_right (fun h' ↦ absurd h'.symm h), commonPrefixLen_comm]
  dist_triangle r₁ r₂ r₃ := by
    classical
    dsimp only
    by_cases h13 : r₁ = r₃
    · subst h13
      rw [ite_eq_left rfl]
      have hnonneg : ∀ a b : TreeVertexRay hG o,
          0 ≤ if a = b then 0 else Real.exp (-(commonPrefixLen a b : ℝ)) := fun a b ↦ by
        split_ifs
        · exact le_rfl
        · exact (Real.exp_pos _).le
      linarith [hnonneg r₁ r₂, hnonneg r₂ r₁]
    · rw [ite_eq_right (fun h ↦ absurd h h13)]
      by_cases h12 : r₁ = r₂
      · subst h12
        rw [ite_eq_left rfl, ite_eq_right (fun h ↦ absurd h h13), zero_add]
      · by_cases h23 : r₂ = r₃
        · subst h23
          rw [ite_eq_right (fun h ↦ absurd h h13), ite_eq_left rfl, add_zero]
        · rw [ite_eq_right (fun h ↦ absurd h h12),
            ite_eq_right (fun h ↦ absurd h h23)]
          have hmin := min_commonPrefixLen_le (r₂ := r₂) h13
          have hle : Real.exp (-(commonPrefixLen r₁ r₃ : ℝ)) ≤
              max (Real.exp (-(commonPrefixLen r₁ r₂ : ℝ)))
                (Real.exp (-(commonPrefixLen r₂ r₃ : ℝ))) := by
            rcases le_total (commonPrefixLen r₁ r₂) (commonPrefixLen r₂ r₃) with h | h
            · rw [min_eq_left h] at hmin
              exact le_max_of_le_left
                (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hmin)))
            · rw [min_eq_right h] at hmin
              exact le_max_of_le_right
                (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hmin)))
          have hp1 : 0 ≤ Real.exp (-(commonPrefixLen r₁ r₂ : ℝ)) := (Real.exp_pos _).le
          have hp2 : 0 ≤ Real.exp (-(commonPrefixLen r₂ r₃ : ℝ)) := (Real.exp_pos _).le
          exact hle.trans (max_le (by linarith) (by linarith))
  eq_of_dist_eq_zero {r₁ r₂} h := by
    classical
    dsimp only at h
    by_contra hne
    rw [ite_eq_right (fun h' ↦ absurd h' hne)] at h
    exact (Real.exp_pos _).ne' h

theorem treeBoundary_dist_of_ne {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} {r₁ r₂ : TreeVertexRay hG o} (hne : r₁ ≠ r₂) :
    dist r₁ r₂ = Real.exp (-(commonPrefixLen r₁ r₂ : ℝ)) := by
  classical
  change (if r₁ = r₂ then 0 else Real.exp (-(commonPrefixLen r₁ r₂ : ℝ))) = _
  exact ite_eq_right (fun h ↦ absurd h hne)

theorem treeBoundary_dist_lt_exp_iff {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} (r₁ r₂ : TreeVertexRay hG o) (N : ℕ) :
    dist r₁ r₂ < Real.exp (-(N : ℝ)) ↔ r₁ (N + 1) = r₂ (N + 1) := by
  by_cases h : r₁ = r₂
  · subst h
    simp [dist_self, Real.exp_pos]
  · rw [treeBoundary_dist_of_ne h, Real.exp_lt_exp, neg_lt_neg_iff, Nat.cast_lt,
      Nat.lt_iff_add_one_le, le_commonPrefixLen_iff_apply_eq h]

/-- Homeomorphism between `Metric.GeodesicRay (RootedTreeSpace.root : RootedTreeSpace hG o)`
and `TreeVertexRay hG o` endowed with the boundary ultrametric. -/
noncomputable def treeRayHomeomorphVertexRay {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) :
    Metric.GeodesicRay (RootedTreeSpace.root : RootedTreeSpace hG o) ≃ₜ TreeVertexRay hG o where
  toEquiv := treeRayEquivVertexRay hG o
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro γ U hU
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨ε, hε, hsub⟩ := hU
    obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log ε)
    have hexp_lt : Real.exp (-(N : ℝ)) < ε := by
      rw [← Real.log_lt_log_iff (Real.exp_pos _) hε, Real.log_exp]
      linarith
    rw [Filter.mem_map]
    refine Filter.mem_of_superset
      (rayBasisBall_mem_nhds (RootedTreeSpace.root : RootedTreeSpace hG o) γ
        ((N + 2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)) ?_
    intro γ' hγ'
    apply hsub
    obtain ⟨r, rfl⟩ := exists_treeVertexRay_of_geodesicRay hG o γ
    obtain ⟨r', rfl⟩ := exists_treeVertexRay_of_geodesicRay hG o γ'
    change dist (treeRayEquivVertexRay hG o r'.toGeodesicRay)
      (treeRayEquivVertexRay hG o r.toGeodesicRay) < ε
    rw [treeRayEquivVertexRay_toGeodesicRay, treeRayEquivVertexRay_toGeodesicRay]
    have heq_N1 : r' (N + 1) = r (N + 1) := by
      have hdist_pt := hγ' ⟨(N + 1 : ℕ), Nat.cast_nonneg _⟩ (by push_cast; linarith)
      rw [r'.toGeodesicRay_nat, r.toGeodesicRay_nat, dist_vertex_vertex] at hdist_pt
      have hnat_lt : G.dist (r' (N + 1)) (r (N + 1)) < 1 := by
        exact_mod_cast (show (G.dist (r' (N + 1)) (r (N + 1)) : ℝ) < (1 : ℕ) by
          push_cast; linarith)
      exact hG.connected.dist_eq_zero_iff.mp (Nat.lt_one_iff.mp hnat_lt)
    exact ((treeBoundary_dist_lt_exp_iff r' r N).mpr heq_N1).trans hexp_lt
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro r U hU
    rw [mem_nhds_geodesicRay_iff] at hU
    obtain ⟨R, hR, ε, hε, hsub⟩ := hU
    rw [Filter.mem_map, Metric.mem_nhds_iff]
    let N : ℕ := Nat.ceil R
    refine ⟨Real.exp (-(N : ℝ)), Real.exp_pos _, fun r' hr' ↦ hsub fun t ht ↦ ?_⟩
    change dist ((treeRayEquivVertexRay hG o).symm r' t)
      ((treeRayEquivVertexRay hG o).symm r t) < ε
    rw [treeRayEquivVertexRay_symm_apply, treeRayEquivVertexRay_symm_apply]
    have heq_N1 : r' (N + 1) = r (N + 1) := (treeBoundary_dist_lt_exp_iff r' r N).mp hr'
    have heq_le : ∀ k ≤ N + 1, r' k = r k := by
      intro k hk
      have hanc : hG.IsAncestor o (r k) (r' (N + 1)) := heq_N1 ▸ r.isAncestor_of_le hk
      have h1 := r'.eq_of_isAncestor hanc
      rw [r.vertexLength_apply] at h1
      exact h1.symm
    have hray_eq : r'.toGeodesicRay t = r.toGeodesicRay t := by
      by_cases ht0 : t.1 = 0
      · have ht_eq : t = ⟨0, le_rfl⟩ := Subtype.ext ht0
        subst ht_eq
        simp
      · change treeVertexRayFun r' t = treeVertexRayFun r t
        dsimp [treeVertexRayFun]
        rw [dite_eq_right ht0, dite_eq_right ht0]
        have hceil_le : Nat.ceil t.1 ≤ N + 1 :=
          le_trans (Nat.ceil_mono ht.le) (Nat.le_succ N)
        have hvert_eq : r' (Nat.ceil t.1) = r (Nat.ceil t.1) := heq_le _ hceil_le
        congr 1
        exact Subtype.ext hvert_eq
    rw [hray_eq, dist_self]
    exact hε

end TreeBoundarySection

end Papers.arxiv_2212_01863
