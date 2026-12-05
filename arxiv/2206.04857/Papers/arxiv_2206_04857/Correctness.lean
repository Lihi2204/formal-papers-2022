module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Alston, Hamidreza Validi, Illya V.
   Hicks, "Mixed integer linear optimization formulations for learning optimal binary
   classification trees", arXiv:2206.04857 (v2), https://arxiv.org/abs/2206.04857. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04857.ClassificationTree
public import Papers.arxiv_2206_04857.Formulations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness and MILO Equivalence of Binary Classification Tree Formulations

Formalizes `Theorem~\ref{flowcorrect}`, `Theorem~\ref{cutcorrect}`, and binary MILO equivalence
across `FlowOCT`, `MCF1`, `MCF2`, `CUT1`, `CUT2`, and `BinaryClassificationTree` for Alston,
Validi, and Hicks (`arXiv:2206.04857v2`).

## Main declarations

- `basePoint_leaf_structure`, `basePoint_branch_structure`, `decodeBaseTree`: pruned tree
  structure and recursive decoder for binary points in `basePolytope`.
- `flowOCT_feasible_correct`, `flowOCT_correct_count_le`, `flowOCT_optimal_tree`:
  `Theorem~\ref{flowcorrect}` (`main.tex:627-629, 1839-1857`) and optimality correspondence.
- `treeToCutPoint`, `cutTwo_of_tree`, `treeToCutPoint_objective`: tree encoding and
  `Theorem~\ref{cutcorrect}` (`main.tex:630-632, 1860-1882`).
- `cutOneBinary_iff_cutTwoBinary`, `cutPoint_binary_equiv`, `flowOCT_of_mcfOne`,
  `cutTwo_of_flowOCT_binary`, `treeToCutPoint_mem_all_formulations`, `binary_feasible_base_equiv`,
  `milo_binary_optima_equiv`: binary feasibility and bi-objective equivalence across all five MILOs.

## Source correspondence

- `main.tex:627-629, 1839-1857`: `Theorem~\ref{flowcorrect}`; `main.tex:630-632, 1860-1882`:
  `Theorem~\ref{cutcorrect}`.
-/

public section

namespace Papers.arxiv_2206_04857

open BinaryClassificationTree (oneDepth oneDepth_one oneDepth_of_one_lt
  oneDepth_le_iff_lt_two_pow mem_vertexSet_iff_oneDepth oneDepth_add_depth_le subtreeAt?_one
  subtreeAt?_leftChild subtreeAt?_rightChild subtreeAt?_some_of_mem_path
  subtreeAt?_not_branch_of_leafSet exists_unique_leaf_on_path_of_none branchCount_leaf
  branchCount_branch depth_branch routedVertexFrom_branch eval_branch routedVertex_def
  routedVertex_mem_vertexSet routedVertex_branching)
open Optimization (IsBinary isBinary_ite isBinary_one)

section Helpers

private lemma ite_pos' {α : Type*} {P : Prop} [Decidable P] {a b : α} (hP : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun h ↦ (h hP).elim
private lemma ite_neg' {α : Type*} {P : Prop} [Decidable P] {a b : α} (hN : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun h ↦ (hN h).elim
private lemma sum_isBinary_eq_zero_iff {α : Type*} {S : Finset α} {g : α → ℝ}
    (hg : ∀ x ∈ S, IsBinary (g x)) : ∑ x ∈ S, g x = 0 ↔ ∀ x ∈ S, g x = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦ (hg x hx).nonneg
private lemma forall_eq_zero_of_sum_isBinary {α : Type*} [Fintype α] {g : α → ℝ}
    (hg : ∀ x, IsBinary (g x)) (hs : ∑ x : α, g x = 0) : ∀ x, g x = 0 :=
  fun x ↦ (sum_isBinary_eq_zero_iff fun y _ ↦ hg y).mp hs x (Finset.mem_univ x)
private lemma sum_isBinary_le_one_eq_zero_of_ne {α : Type*} {S : Finset α} {g : α → ℝ}
    (hg : ∀ x ∈ S, IsBinary (g x)) (hle : ∑ x ∈ S, g x ≤ 1)
    {a : α} (ha : a ∈ S) (ha1 : g a = 1) : ∀ x ∈ S, x ≠ a → g x = 0 := by
  classical
  have := Finset.add_sum_erase S g ha
  have := Finset.sum_nonneg (s := S.erase a) fun y hy ↦ (hg y (Finset.mem_of_mem_erase hy)).nonneg
  exact fun x hx hxa ↦ (sum_isBinary_eq_zero_iff fun y hy ↦
    hg y (Finset.mem_of_mem_erase hy)).mp (by linarith) x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
private lemma sum_isBinary_eq_one_of_unique {α : Type*} {S : Finset α}
    {g : α → ℝ} {a : α} (ha : a ∈ S) (ha1 : g a = 1) (h0 : ∀ x ∈ S, x ≠ a → g x = 0) :
    ∑ x ∈ S, g x = 1 := by
  classical
  rw [← Finset.add_sum_erase S g ha, Finset.sum_eq_zero fun x hx ↦
    h0 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx), ha1, add_zero]
private lemma sum_isBinary_le_one_isBinary {α : Type*} {S : Finset α} {g : α → ℝ}
    (hg : ∀ x ∈ S, IsBinary (g x)) (hle : ∑ x ∈ S, g x ≤ 1) : IsBinary (∑ x ∈ S, g x) := by
  classical
  by_cases h1 : ∃ a ∈ S, g a = 1
  · rcases h1 with ⟨a, ha, ha1⟩; exact Or.inr
      (sum_isBinary_eq_one_of_unique ha ha1 (sum_isBinary_le_one_eq_zero_of_ne hg hle ha ha1))
  · push Not at h1
    exact Or.inl (Finset.sum_eq_zero fun x hx ↦ (hg x hx).eq_zero_of_ne_one (h1 x hx))
private lemma existsUnique_of_sum_isBinary_eq_one {α : Type*} {S : Finset α} {g : α → ℝ}
    (hg : ∀ x ∈ S, IsBinary (g x)) (heq : ∑ x ∈ S, g x = 1) : ∃! x, x ∈ S ∧ g x = 1 := by
  obtain ⟨a, haS, ha1⟩ : ∃ x ∈ S, g x = 1 := by
    by_contra hn; push Not at hn
    linarith [(sum_isBinary_eq_zero_iff hg).mpr fun x hx ↦ (hg x hx).eq_zero_of_ne_one (hn x hx)]
  exact ⟨a, ⟨haS, ha1⟩, fun x ⟨hxS, _⟩ ↦ by_contra fun hxa ↦ by
    linarith [sum_isBinary_le_one_eq_zero_of_ne hg heq.le haS ha1 x hxS hxa]⟩
private lemma existsUnique_univ_of_sum_eq_one {α : Type*} [Fintype α] {g : α → ℝ}
    (hg : ∀ x, IsBinary (g x)) (hs : ∑ x : α, g x = 1) : ∃! x : α, g x = 1 :=
  let ⟨x, ⟨_, hx1⟩, hu⟩ := existsUnique_of_sum_isBinary_eq_one (fun y _ ↦ hg y) hs
  ⟨x, hx1, fun y hy ↦ hu y ⟨Finset.mem_univ y, hy⟩⟩

section BP
variable {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ} {y : I → K} {pt : BasePoint I F K}
private lemma bp_pw (hB : IsBasePoint h y pt) {v : ℕ} (hv : v ∈ vertexSet h) :
    pt.p v = ∑ k : K, pt.w v k := ((isBasePoint_def h y pt).mp hB).2.2.2.2.2.2.2.2.1 v hv
private lemma bp_bp (hB : IsBasePoint h y pt) {v : ℕ} (hv : v ∈ vertexSet h) :
    (∑ f : F, pt.b v f) + ∑ u ∈ pathToRoot v, pt.p u = 1 :=
  ((isBasePoint_def h y pt).mp hB).2.2.2.2.2.2.2.2.2.1 v hv
private lemma bp_bl (hB : IsBasePoint h y pt) {v : ℕ} (hv : v ∈ leafSet h) (f : F) :
    pt.b v f = 0 := ((isBasePoint_def h y pt).mp hB).2.2.2.2.2.2.2.2.2.2.1 v hv f
private lemma bp_snn (hB : IsBasePoint h y pt) (i : I) {v : ℕ} (hv : v ∈ vertexSet h) :
    0 ≤ pt.s i v := (((isBasePoint_def h y pt).mp hB).2.2.2.2.2.2.2.1 i v hv).1
private lemma bp_wnn (hB : IsBasePoint h y pt) {v : ℕ} (hv : v ∈ vertexSet h) (k : K) :
    0 ≤ pt.w v k := (((isBasePoint_def h y pt).mp hB).2.2.2.2.2.1 v hv k).1
private lemma bp_sum_s_mono (hB : IsBasePoint h y pt) (i : I) (S₁ S₂ : Finset ℕ)
    (hsub : S₁ ⊆ S₂) (hS2 : ∀ w ∈ S₂, w ∈ vertexSet h) : ∑ w ∈ S₁, pt.s i w ≤ ∑ w ∈ S₂, pt.s i w :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ ↦ bp_snn hB i (hS2 w hw)
end BP

private lemma not_isTreeArc_children {h u : ℕ} (hu : u ∉ branchSet h) :
    ¬ isTreeArc h u (leftChild u) ∧ ¬ isTreeArc h u (rightChild u) := by simp [isTreeArc_iff, hu]
private lemma sum_s_add_descendants (h : ℕ) (s : ℕ → ℝ) {v : ℕ} (hv : v ∈ vertexSet h) :
    s v + ∑ u ∈ descendants h v, s u = ∑ u ∈ subtree h v, s u := by
  rw [← Finset.sum_insert (self_notMem_descendants h v), ← subtree_eq_insert_descendants hv]
private lemma flow_eq_sum_subtree {h : ℕ} {z : ℕ → ℕ → ℝ} {s : ℕ → ℝ}
    (hz0 : ∀ u w, ¬ isTreeArc h u w → z u w = 0)
    (hzCons : ∀ u ∈ nonRootSet h, z (parent u) u = z u (leftChild u) + z u (rightChild u) + s u)
    {v : ℕ} (hv : v ∈ nonRootSet h) : z (parent v) v = ∑ w ∈ subtree h v, s w := by
  rw [show ∑ u ∈ subtree h v, s u = ∑ u ∈ subtree h v, (z (parent u) u -
      if u ∈ branchSet h then z u (leftChild u) + z u (rightChild u) else 0) from
    Finset.sum_congr rfl fun u hu ↦ by
      rw [mem_subtree] at hu
      have hc := hzCons u (mem_nonRootSet.mpr ⟨by
        have := (mem_nonRootSet.mp hv).1; have := (mem_pathToRoot_le hu.2).2; omega,
        (mem_vertexSet.mp hu.1).2⟩)
      split_ifs with huB
      · linarith
      · have hnb := not_isTreeArc_children huB
        rw [hz0 u (leftChild u) hnb.1, hz0 u (rightChild u) hnb.2] at hc; linarith]
  exact (sum_subtree_net_flow h z (nonRootSet_subset_vertexSet h hv)).symm
private lemma vertexSet_zero : vertexSet 0 = {1} := by
  ext v; simp only [mem_vertexSet, Finset.mem_singleton]; omega
private lemma subtreeAt?_none_of_leaf_ancestor {F K : Type*} {T : BinaryClassificationTree F K}
    {v u : ℕ} {k : K} (hleaf : T.subtreeAt? v = some (.leaf k))
    (hvu : v ∈ pathToRoot u) (hne : v ≠ u) : T.subtreeAt? u = none := by
  cases hU : T.subtreeAt? u with
  | none => rfl
  | some _ =>
    obtain ⟨_, hSv, hB⟩ := subtreeAt?_some_of_mem_path hvu (by rw [hU]; rfl)
    obtain ⟨_, _, _, hEq⟩ := hB hne; cases (Option.some.inj (hleaf.symm.trans hSv)).trans hEq
private lemma tree_branchCount_eq_sum {F K : Type*} [Fintype F] {h : ℕ}
    (T : BinaryClassificationTree F K) (b : ℕ → F → ℝ)
    (hb1 : ∀ v ∈ vertexSet h, ∀ f l r, T.subtreeAt? v = some (.branch f l r) →
      v ∈ branchSet h ∧ ∑ g : F, b v g = 1)
    (hb0 : ∀ v ∈ branchSet h, (¬ ∃ f l r, T.subtreeAt? v = some (.branch f l r)) →
      ∑ g : F, b v g = 0) :
    (T.branchCount : ℝ) = ∑ v ∈ branchSet h, ∑ f : F, b v f := by
  let rec go : ∀ (S : BinaryClassificationTree F K) (v : ℕ), v ∈ vertexSet h →
      T.subtreeAt? v = some S →
      (S.branchCount : ℝ) = ∑ u ∈ subtree h v, if u ∈ branchSet h then ∑ f : F, b u f else 0
    | .leaf _, v, _, hEq => by
      rw [branchCount_leaf, Nat.cast_zero]; symm; refine Finset.sum_eq_zero fun u hu ↦ ?_
      split_ifs with huB
      · refine hb0 u huB fun ⟨_, _, _, hbr⟩ ↦ ?_
        rcases eq_or_ne v u with rfl | hne <;> [cases hEq.symm.trans hbr;
          cases (subtreeAt?_none_of_leaf_ancestor hEq (mem_subtree.mp hu).2 hne).symm.trans hbr]
      · rfl
    | .branch f l r, v, hv, hEq => by
      obtain ⟨hvB, hsumBv⟩ := hb1 v hv f l r hEq; have hv1 := (mem_branchSet.mp hvB).1
      rw [subtree_branch hvB, Finset.sum_insert (descendants_branch hvB ▸
          self_notMem_descendants h v), Finset.sum_union (disjoint_subtree_left_right h v),
        ite_pos' hvB, hsumBv, ← go l _ (leftChild_mem_vertexSet hvB)
          (by rw [subtreeAt?_leftChild T hv1, hEq]), ← go r _ (rightChild_mem_vertexSet hvB)
          (by rw [subtreeAt?_rightChild T hv1, hEq]), branchCount_branch]
      push_cast; ring
  have h1 := go T 1 (one_mem_vertexSet h) (subtreeAt?_one T)
  rwa [subtree_one, ← branchSet_union_leafSet h, Finset.sum_union (disjoint_branchSet_leafSet h),
    Finset.sum_congr rfl fun u hu ↦ ite_pos' hu, Finset.sum_eq_zero fun u hu ↦
      ite_neg' (Finset.disjoint_right.mp (disjoint_branchSet_leafSet h) hu), add_zero] at h1

end Helpers

section DecodeSubtree

variable {I F K : Type*}

private noncomputable def decodeSubtree (k0 : K) (pt : BasePoint I F K) :
    ℕ → ℕ → BinaryClassificationTree F K
  | 0, v => @dite _ (∃ k : K, pt.w v k = 1) (Classical.propDecidable _)
      (fun hk ↦ .leaf (Classical.choose hk)) (fun _ ↦ .leaf k0)
  | d + 1, v =>
    @dite _ (∃ k : K, pt.w v k = 1) (Classical.propDecidable _)
      (fun hk ↦ .leaf (Classical.choose hk))
      (fun _ ↦ @dite _ (∃ f : F, pt.b v f = 1) (Classical.propDecidable _)
        (fun hf ↦ .branch (Classical.choose hf) (decodeSubtree k0 pt d (leftChild v))
          (decodeSubtree k0 pt d (rightChild v)))
        (fun _ ↦ .leaf k0))
private lemma decodeSubtree_depth_le (k0 : K) (pt : BasePoint I F K) :
    ∀ (d v : ℕ), (decodeSubtree k0 pt d v).depth ≤ d
  | 0, _ => by
    classical
    dsimp only [decodeSubtree]; split_ifs <;> simp
  | d + 1, v => by
    classical
    dsimp only [decodeSubtree]; split_ifs <;> first | (simp; done) |
      (simp only [depth_branch]; have := decodeSubtree_depth_le k0 pt d (leftChild v)
       have := decodeSubtree_depth_le k0 pt d (rightChild v); omega)
private lemma decodeSubtree_leaf_eq (k0 : K) (pt : BasePoint I F K) (d v : ℕ) (k : K)
    (hk : pt.w v k = 1) (huniq : ∀ k' : K, pt.w v k' = 1 → k' = k) :
    decodeSubtree k0 pt d v = .leaf k := by
  classical
  cases d <;> dsimp only [decodeSubtree] <;> split_ifs with h <;>
    first | exact congrArg _ (huniq _ (Classical.choose_spec h)) | exact (h ⟨k, hk⟩).elim
private lemma decodeSubtree_branch_eq (k0 : K) (pt : BasePoint I F K) (d v : ℕ) (f : F)
    (hnow : ∀ k : K, pt.w v k ≠ 1) (hf : pt.b v f = 1) (huniq : ∀ g : F, pt.b v g = 1 → g = f) :
    decodeSubtree k0 pt (d + 1) v =
      .branch f (decodeSubtree k0 pt d (leftChild v)) (decodeSubtree k0 pt d (rightChild v)) := by
  classical
  dsimp only [decodeSubtree]; split_ifs with hk hbf
  exacts [(hnow _ (Classical.choose_spec hk)).elim, by rw [huniq _ (Classical.choose_spec hbf)],
    (hbf ⟨f, hf⟩).elim]

end DecodeSubtree

section BaseDecoding

variable {I F K : Type*} [Fintype F] [Fintype K]

private lemma basePoint_p_binary {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) {v : ℕ} (hv : v ∈ vertexSet h) :
    IsBinary (pt.p v) :=
  base_p_binary_of_w_binary (mem_basePolytope.mpr hBase) ((isBaseBinary_def h pt).mp hBin).2.1 hv
private lemma basePoint_nonempty_K {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) : Nonempty K := by
  have hl : 2 ^ h ∈ leafSet h := by
    rw [mem_leafSet, pow_succ]; have := Nat.one_le_two_pow (n := h); omega
  have hv := leafSet_subset_vertexSet h hl
  obtain ⟨u, huP, hu0⟩ : ∃ u ∈ pathToRoot (2 ^ h), pt.p u ≠ 0 := by
    by_contra hn; push Not at hn
    linarith [Finset.sum_eq_zero hn,
      Finset.sum_eq_zero (s := Finset.univ) fun f _ ↦ bp_bl hBase hl f, bp_bp hBase hv]
  rw [bp_pw hBase (pathToRoot_subset_vertexSet hv huP)] at hu0
  by_contra hK; rw [not_nonempty_iff] at hK; simp [Finset.univ_eq_empty] at hu0
private lemma anc_p_one_facts {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) {v a : ℕ} (hv : v ∈ vertexSet h)
    (haP : a ∈ pathToRoot v) (hpa1 : pt.p a = 1) :
    (∀ u ∈ pathToRoot v, u ≠ a → pt.p u = 0) ∧ ∑ u ∈ pathToRoot v, pt.p u = 1 := by
  have hBinP : ∀ u ∈ pathToRoot v, IsBinary (pt.p u) :=
    fun u hu ↦ basePoint_p_binary hBase hBin (pathToRoot_subset_vertexSet hv hu)
  have hle : ∑ u ∈ pathToRoot v, pt.p u ≤ 1 := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun f _ ↦
      (((isBasePoint_def h y pt).mp hBase).2.2.2.2.1 v hv f).1, bp_bp hBase hv]
  exact ⟨sum_isBinary_le_one_eq_zero_of_ne hBinP hle haP hpa1,
    by linarith [Finset.single_le_sum (fun u hu ↦ (hBinP u hu).nonneg) haP]⟩
private lemma unique_branch_of_anc_p_zero {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) {u : ℕ} (huV : u ∈ vertexSet h)
    (hAnc : ∀ a ∈ pathToRoot u, pt.p a = 0) : pt.p u = 0 ∧ ∃! f : F, pt.b u f = 1 :=
  ⟨hAnc u (self_mem_pathToRoot (mem_vertexSet.mp huV).1), existsUnique_univ_of_sum_eq_one
    (((isBaseBinary_def h pt).mp hBin).1 u huV)
    (by linarith [Finset.sum_eq_zero hAnc, bp_bp hBase huV])⟩
private lemma mem_branchSet_of_b_eq_one {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) {v : ℕ} (hv : v ∈ vertexSet h) {f : F} (hbf : pt.b v f = 1) :
    v ∈ branchSet h :=
  (Finset.mem_union.mp (branchSet_union_leafSet h ▸ hv)).resolve_right fun hvL ↦ by
    linarith [bp_bl hBase hvL f]

/-- Structure of a prediction vertex `v` (`pt.p v = 1`) in a binary `BasePoint`: unique class
`k`, zero branching at `v`, unique branching on strict ancestors, and pruned strict descendants. -/
theorem basePoint_leaf_structure {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) {v : ℕ} (hv : v ∈ vertexSet h)
    (hpv : pt.p v = 1) :
    (∃! k : K, pt.w v k = 1) ∧ (∀ f : F, pt.b v f = 0) ∧
    (∀ u ∈ pathToRoot v, u ≠ v → pt.p u = 0 ∧ ∃! f : F, pt.b u f = 1) ∧
    (∀ c ∈ descendants h v, pt.p c = 0 ∧ (∀ f : F, pt.b c f = 0) ∧ ∀ k : K, pt.w c k = 0) := by
  have hB := (isBaseBinary_def h pt).mp hBin
  obtain ⟨hAncZero, _⟩ :=
    anc_p_one_facts hBase hBin hv (self_mem_pathToRoot (mem_vertexSet.mp hv).1) hpv
  refine ⟨existsUnique_univ_of_sum_eq_one (hB.2.1 v hv) ((bp_pw hBase hv).symm.trans hpv),
    forall_eq_zero_of_sum_isBinary (hB.1 v hv) (by linarith [bp_bp hBase hv]),
    fun u huP _ ↦ unique_branch_of_anc_p_zero hBase hBin (pathToRoot_subset_vertexSet hv huP)
      fun a ha ↦ hAncZero a (pathToRoot_trans ha huP)
        (by have := (mem_pathToRoot_le ha).2; have := (mem_pathToRoot_le huP).2; omega),
    fun c hc ↦ ?_⟩
  obtain ⟨hcV, hlt, hvcP⟩ := mem_descendants.mp hc
  obtain ⟨hancC, hsumC⟩ := anc_p_one_facts hBase hBin hcV hvcP hpv
  have hpc0 := hancC c (self_mem_pathToRoot (mem_vertexSet.mp hcV).1) (by omega)
  exact ⟨hpc0, forall_eq_zero_of_sum_isBinary (hB.1 c hcV) (by linarith [bp_bp hBase hcV]),
    forall_eq_zero_of_sum_isBinary (hB.2.1 c hcV) ((bp_pw hBase hcV).symm.trans hpc0)⟩

/-- Structure of a branching vertex `v` (`pt.b v f = 1`) in a binary `BasePoint`: `v ∈ branchSet`,
unique feature `f`, zero weights at `v`, branching ancestors, and active children. -/
theorem basePoint_branch_structure {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) {v : ℕ} (hv : v ∈ vertexSet h)
    {f : F} (hbf : pt.b v f = 1) :
    v ∈ branchSet h ∧ pt.p v = 0 ∧ (∀ g : F, g ≠ f → pt.b v g = 0) ∧
    (∀ k : K, pt.w v k = 0) ∧
    (∀ u ∈ pathToRoot v, u ≠ v → pt.p u = 0 ∧ ∃! g : F, pt.b u g = 1) ∧
    (∀ c ∈ ({leftChild v, rightChild v} : Finset ℕ),
      (pt.p c = 1 ∧ ∀ g : F, pt.b c g = 0) ∨ (pt.p c = 0 ∧ ∃! g : F, pt.b c g = 1)) := by
  have hB := (isBaseBinary_def h pt).mp hBin; have hvB := mem_branchSet_of_b_eq_one hBase hv hbf
  have hpnn : 0 ≤ ∑ u ∈ pathToRoot v, pt.p u := Finset.sum_nonneg fun u hu ↦
    (((isBasePoint_def h y pt).mp hBase).2.2.2.2.2.2.1 u (pathToRoot_subset_vertexSet hv hu)).1
  have := Finset.single_le_sum (fun g _ ↦ (hB.1 v hv g).nonneg) (Finset.mem_univ f)
  have hAncP0 := (sum_isBinary_eq_zero_iff fun u hu ↦
    basePoint_p_binary hBase hBin (pathToRoot_subset_vertexSet hv hu)).mp
    (by linarith [bp_bp hBase hv])
  have hpv0 := hAncP0 v (self_mem_pathToRoot (mem_vertexSet.mp hv).1)
  refine ⟨hvB, hpv0, fun g hgf ↦ sum_isBinary_le_one_eq_zero_of_ne (fun x _ ↦ hB.1 v hv x)
      (by linarith [bp_bp hBase hv]) (Finset.mem_univ f) hbf g (Finset.mem_univ g) hgf,
    forall_eq_zero_of_sum_isBinary (hB.2.1 v hv) ((bp_pw hBase hv).symm.trans hpv0),
    fun u huP _ ↦ unique_branch_of_anc_p_zero hBase hBin (pathToRoot_subset_vertexSet hv huP)
      fun a ha ↦ hAncP0 a (pathToRoot_trans ha huP), fun c hc ↦ ?_⟩
  have hv1 := (mem_branchSet.mp hvB).1; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  have hcV : c ∈ vertexSet h :=
    hc.elim (· ▸ leftChild_mem_vertexSet hvB) (· ▸ rightChild_mem_vertexSet hvB)
  have hcNotP : c ∉ pathToRoot v := fun hcP ↦ by
    have := (mem_pathToRoot_le hcP).2
    rcases hc with rfl | rfl <;> simp only [leftChild_apply, rightChild_apply] at this <;> omega
  have hbc : (∑ g : F, pt.b c g) + pt.p c = 1 := by
    have := bp_bp hBase hcV
    rcases hc with rfl | rfl <;> [rw [pathToRoot_leftChild hv1] at this;
      rw [pathToRoot_rightChild hv1] at this] <;>
      rwa [Finset.sum_insert hcNotP, Finset.sum_eq_zero hAncP0, add_zero] at this
  rcases basePoint_p_binary hBase hBin hcV with hpc0 | hpc1
  exacts [Or.inr ⟨hpc0, existsUnique_univ_of_sum_eq_one (hB.1 c hcV) (by linarith)⟩,
    Or.inl ⟨hpc1, forall_eq_zero_of_sum_isBinary (hB.1 c hcV) (by linarith)⟩]


/-- Recursively decode a binary point `(b, w, p, s) ∈ basePolytope h y` into a
`BinaryClassificationTree` of depth at most `h`. -/
noncomputable def decodeBaseTree (h : ℕ) (y : I → K) (pt : BasePoint I F K)
    (hBase : IsBasePoint h y pt) : BinaryClassificationTree F K :=
  decodeSubtree (Classical.choice (basePoint_nonempty_K hBase)) pt h 1

/-- The decoded tree `decodeBaseTree h y pt hBase` always has depth at most `h`. -/
theorem decodeBaseTree_depth_le (h : ℕ) (y : I → K) (pt : BasePoint I F K)
    (hBase : IsBasePoint h y pt) : (decodeBaseTree h y pt hBase).depth ≤ h :=
  decodeSubtree_depth_le _ pt h 1

private lemma basePoint_active_vertex_cases {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) {v : ℕ} (hv : v ∈ vertexSet h)
    (hanc : ∀ a ∈ pathToRoot v, a ≠ v → pt.p a = 0) :
    (pt.p v = 1 ∧ ∃! k : K, pt.w v k = 1) ∨
      (pt.p v = 0 ∧ v ∈ branchSet h ∧ ∃! f : F, pt.b v f = 1) := by
  have hB := (isBaseBinary_def h pt).mp hBin
  have hsumP : ∑ a ∈ pathToRoot v, pt.p a = pt.p v := by
    rw [← Finset.add_sum_erase (pathToRoot v) pt.p (self_mem_pathToRoot (mem_vertexSet.mp hv).1),
      Finset.sum_eq_zero fun a ha ↦ hanc a (Finset.mem_of_mem_erase ha)
        (Finset.ne_of_mem_erase ha), add_zero]
  rcases basePoint_p_binary hBase hBin hv with hp0 | hp1
  · obtain ⟨f, hf1, hu⟩ :=
      existsUnique_univ_of_sum_eq_one (hB.1 v hv) (by linarith [bp_bp hBase hv])
    exact Or.inr ⟨hp0, mem_branchSet_of_b_eq_one hBase hv hf1, f, hf1, hu⟩
  · exact Or.inl
      ⟨hp1, existsUnique_univ_of_sum_eq_one (hB.2.1 v hv) ((bp_pw hBase hv).symm.trans hp1)⟩
private lemma oneDepth_lt_of_mem_branchSet {h v : ℕ} (hvB : v ∈ branchSet h) : oneDepth v < h := by
  obtain ⟨hv1, hv_lt⟩ := mem_branchSet.mp hvB
  have hh1 : 1 ≤ h := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; norm_num at hv_lt; omega
  have := (oneDepth_le_iff_lt_two_pow hv1 (h := h - 1)).mpr (by rwa [show h - 1 + 1 = h by omega])
  omega
private lemma w_ne_one_of_p_zero {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) {v : ℕ} (hvV : v ∈ vertexSet h)
    (hpv0 : pt.p v = 0) : ∀ j : K, pt.w v j ≠ 1 := fun j _ ↦ by
  linarith [forall_eq_zero_of_sum_isBinary (((isBaseBinary_def h pt).mp hBin).2.1 v hvV)
    ((bp_pw hBase hvV).symm.trans hpv0) j]
private lemma decodeSubtree_active_eq {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) :
    ∀ v : ℕ, v ∈ vertexSet h → (∀ a ∈ pathToRoot v, a ≠ v → pt.p a = 0) →
      (decodeBaseTree h y pt hBase).subtreeAt? v =
        some (decodeSubtree (Classical.choice (basePoint_nonempty_K hBase)) pt
          (h - oneDepth v) v) := by
  intro v; induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv hanc; rcases le_or_gt v 1 with hv1 | hv1
    · rw [show v = 1 by have := (mem_vertexSet.mp hv).1; omega,
        subtreeAt?_one, oneDepth_one, Nat.sub_zero, decodeBaseTree]
    · set u := parent v
      have huB : u ∈ branchSet h :=
        parent_mem_branchSet (mem_nonRootSet.mpr ⟨hv1, (mem_vertexSet.mp hv).2⟩)
      have huV := branchSet_subset_vertexSet h huB; have hu1 := (mem_branchSet.mp huB).1
      have hpathV : pathToRoot v = insert v (pathToRoot u) := by
        simpa only [u, parent_apply] using pathToRoot_of_one_lt hv1
      have hancU : ∀ a ∈ pathToRoot u, a ≠ u → pt.p a = 0 := fun a ha _ ↦ hanc a
        (hpathV ▸ Finset.mem_insert_of_mem ha)
        (by have := (mem_pathToRoot_le ha).2; simp only [u, parent_apply] at *; omega)
      have hih := ih u (by simp only [u, parent_apply]; omega) huV hancU
      rcases basePoint_active_vertex_cases hBase hBin huV hancU with
        ⟨_, _⟩ | ⟨hpu0, _, f, hbf1, huF⟩
      · linarith [hanc u (hpathV ▸ Finset.mem_insert_of_mem (self_mem_pathToRoot hu1))
          (by simp only [u, parent_apply]; omega)]
      · have := oneDepth_lt_of_mem_branchSet huB; have hdv := oneDepth_of_one_lt hv1
        rw [show v / 2 = u from (parent_apply v).symm] at hdv
        rw [show h - oneDepth u = h - oneDepth v + 1 by omega, decodeSubtree_branch_eq _ pt _ u f
          (w_ne_one_of_p_zero hBase hBin huV hpu0) hbf1 huF] at hih
        rcases eq_leftChild_or_rightChild_parent v with hL | hR
        · (conv_lhs => rw [hL]); rw [subtreeAt?_leftChild _ hu1, hih, ← hL]
        · (conv_lhs => rw [hR]); rw [subtreeAt?_rightChild _ hu1, hih, ← hR]
private lemma decodeSubtree_pruned_eq_none {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) :
    ∀ v : ℕ, v ∈ vertexSet h → (∃ a ∈ pathToRoot v, a ≠ v ∧ pt.p a = 1) →
      (decodeBaseTree h y pt hBase).subtreeAt? v = none := by
  intro v; induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv ⟨a, haP, hav, hpa1⟩
    have hv1 : 1 < v := (eq_or_lt_of_le (mem_vertexSet.mp hv).1).resolve_left fun h1 ↦ by
      subst h1; exact hav (Finset.mem_singleton.mp (pathToRoot_one ▸ haP))
    set u := parent v
    have huB := parent_mem_branchSet (mem_nonRootSet.mpr ⟨hv1, (mem_vertexSet.mp hv).2⟩)
    have huV := branchSet_subset_vertexSet h huB; have hu1 := (mem_branchSet.mp huB).1
    have haU : a ∈ pathToRoot u := by
      simpa only [u, parent_apply] using (Finset.mem_insert.mp
        (pathToRoot_of_one_lt hv1 ▸ haP)).resolve_left hav
    have huNone : (decodeBaseTree h y pt hBase).subtreeAt? u = none ∨
        ∃ k, (decodeBaseTree h y pt hBase).subtreeAt? u = some (.leaf k) := by
      rcases eq_or_ne a u with rfl | hau
      · have hstr := basePoint_leaf_structure hBase hBin huV hpa1; obtain ⟨k, hwk1, huK⟩ := hstr.1
        have hact := decodeSubtree_active_eq hBase hBin u huV fun c hc hcu ↦ (hstr.2.2.1 c hc hcu).1
        rw [decodeSubtree_leaf_eq _ pt _ u k hwk1 huK] at hact; exact Or.inr ⟨k, hact⟩
      · exact Or.inl (ih u (by simp only [u, parent_apply]; omega) huV ⟨a, haU, hau, hpa1⟩)
    rcases eq_leftChild_or_rightChild_parent v with hL | hR
    · (conv_lhs => rw [hL]); rw [subtreeAt?_leftChild _ hu1]
      rcases huNone with h | ⟨_, h⟩ <;> rw [h]
    · (conv_lhs => rw [hR]); rw [subtreeAt?_rightChild _ hu1]
      rcases huNone with h | ⟨_, h⟩ <;> rw [h]
private lemma active_of_subtreeAt?_some {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) {v : ℕ}
    {S : BinaryClassificationTree F K}
    (hEq : (decodeBaseTree h y pt hBase).subtreeAt? v = some S) :
    v ∈ vertexSet h ∧ ∀ a ∈ pathToRoot v, a ≠ v → pt.p a = 0 := by
  have hv1 : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hEq
  have hvV : v ∈ vertexSet h := mem_vertexSet_iff_oneDepth.mpr ⟨hv1, by
    have := oneDepth_add_depth_le hv1 hEq; have := decodeBaseTree_depth_le h y pt hBase; omega⟩
  refine ⟨hvV, fun a ha hav ↦ by_contra fun hpa0 ↦ ?_⟩
  cases (decodeSubtree_pruned_eq_none hBase hBin v hvV ⟨a, ha, hav, (basePoint_p_binary hBase hBin
    (pathToRoot_subset_vertexSet hvV ha)).eq_one_of_ne_zero hpa0⟩).symm.trans hEq
private lemma decodeSubtree_active_branch {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) {v : ℕ} (hvB : v ∈ branchSet h)
    {f : F} (hnow : ∀ j : K, pt.w v j ≠ 1) (hbf1 : pt.b v f = 1)
    (huniqF : ∀ g : F, pt.b v g = 1 → g = f) (hanc : ∀ a ∈ pathToRoot v, a ≠ v → pt.p a = 0) :
    ∃ l r, (decodeBaseTree h y pt hBase).subtreeAt? v = some (.branch f l r) := by
  have hact := decodeSubtree_active_eq hBase hBin v (branchSet_subset_vertexSet h hvB) hanc
  obtain ⟨d', hd⟩ := Nat.exists_eq_succ_of_ne_zero
    (by have := oneDepth_lt_of_mem_branchSet hvB; omega : h - oneDepth v ≠ 0)
  rw [hd, decodeSubtree_branch_eq _ pt d' v f hnow hbf1 huniqF] at hact; exact ⟨_, _, hact⟩
private lemma decodeBaseTree_some_spec {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) {v : ℕ}
    {S : BinaryClassificationTree F K}
    (hEq : (decodeBaseTree h y pt hBase).subtreeAt? v = some S) :
    (∃ k, S = .leaf k ∧ v ∈ vertexSet h ∧ pt.p v = 1 ∧ pt.w v k = 1) ∨
      (∃ f l r, S = .branch f l r ∧ v ∈ branchSet h ∧ pt.b v f = 1) := by
  obtain ⟨hvV, hanc⟩ := active_of_subtreeAt?_some hBase hBin hEq
  rcases basePoint_active_vertex_cases hBase hBin hvV hanc with
    ⟨hpv1, k0, hwk0, huniqK⟩ | ⟨hpv0, hvB, f, hbf1, huniqF⟩
  · have hact := decodeSubtree_active_eq hBase hBin v hvV hanc
    rw [decodeSubtree_leaf_eq _ pt _ v k0 hwk0 huniqK, hEq] at hact
    exact Or.inl ⟨k0, Option.some.inj hact, hvV, hpv1, hwk0⟩
  · obtain ⟨l, r, hbr⟩ := decodeSubtree_active_branch hBase hBin hvB
      (w_ne_one_of_p_zero hBase hBin hvV hpv0) hbf1 huniqF hanc
    exact Or.inr ⟨f, l, r, (Option.some.inj (hbr.symm.trans hEq)).symm, hvB, hbf1⟩

/-- Leaf correspondence for `decodeBaseTree`. -/
theorem decodeBaseTree_subtreeAt?_leaf_iff {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) (v : ℕ) (k : K) :
    (decodeBaseTree h y pt hBase).subtreeAt? v = some (.leaf k) ↔
      v ∈ vertexSet h ∧ pt.p v = 1 ∧ pt.w v k = 1 := by
  constructor
  · intro hEq; rcases decodeBaseTree_some_spec hBase hBin hEq with ⟨_, hS, hres⟩ | ⟨_, _, _, hS, _⟩
    exacts [(by cases hS; exact hres), (by cases hS)]
  · rintro ⟨hvV, hpv1, hwk1⟩; have hstr := basePoint_leaf_structure hBase hBin hvV hpv1
    have hact := decodeSubtree_active_eq hBase hBin v hvV fun a ha hav ↦ (hstr.2.2.1 a ha hav).1
    rwa [decodeSubtree_leaf_eq _ pt _ v k hwk1 fun k' hk' ↦ hstr.1.unique hk' hwk1] at hact

/-- Branching correspondence for `decodeBaseTree`. -/
theorem decodeBaseTree_subtreeAt?_branch_iff {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) (v : ℕ) (f : F) :
    (∃ l r, (decodeBaseTree h y pt hBase).subtreeAt? v = some (.branch f l r)) ↔
      v ∈ branchSet h ∧ pt.b v f = 1 := by
  constructor
  · rintro ⟨l, r, hEq⟩
    rcases decodeBaseTree_some_spec hBase hBin hEq with ⟨_, hS, _⟩ | ⟨_, _, _, hS, hres⟩
    exacts [(by cases hS), (by cases hS; exact hres)]
  · rintro ⟨hvB, hbf1⟩
    have hstr := basePoint_branch_structure hBase hBin (branchSet_subset_vertexSet h hvB) hbf1
    exact decodeSubtree_active_branch hBase hBin hvB (fun j _ ↦ by linarith [hstr.2.2.2.1 j])
      hbf1 (fun g _ ↦ by by_contra hne; linarith [hstr.2.2.1 g hne])
      fun a ha hav ↦ (hstr.2.2.2.2.1 a ha hav).1

/-- Pruned-vertex correspondence for `decodeBaseTree` on `v ∈ vertexSet h`. -/
theorem decodeBaseTree_subtreeAt?_none_iff {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) {v : ℕ} (hv : v ∈ vertexSet h) :
    (decodeBaseTree h y pt hBase).subtreeAt? v = none ↔ pt.p v = 0 ∧ ∀ f : F, pt.b v f = 0 := by
  constructor
  · intro hnone; by_cases hpv : pt.p v = 1
    · obtain ⟨k, hwk1, _⟩ := (basePoint_leaf_structure hBase hBin hv hpv).1
      cases hnone.symm.trans
        ((decodeBaseTree_subtreeAt?_leaf_iff hBase hBin v k).mpr ⟨hv, hpv, hwk1⟩)
    · refine ⟨(basePoint_p_binary hBase hBin hv).eq_zero_of_ne_one hpv, fun f ↦ ?_⟩
      by_cases hbf : pt.b v f = 1
      · cases hnone.symm.trans ((decodeBaseTree_subtreeAt?_branch_iff hBase hBin v f).mpr
          ⟨(basePoint_branch_structure hBase hBin hv hbf).1, hbf⟩).choose_spec.choose_spec
      · exact ((isBaseBinary_def h pt).mp hBin).1 v hv f |>.eq_zero_of_ne_one hbf
  · rintro ⟨hpv0, hbf0⟩; have : ∑ f : F, pt.b v f = 0 := Finset.sum_eq_zero fun f _ ↦ hbf0 f
    obtain ⟨a, ⟨haP, hpa1⟩, _⟩ := existsUnique_of_sum_isBinary_eq_one
      (fun u hu ↦ basePoint_p_binary hBase hBin (pathToRoot_subset_vertexSet hv hu))
      (by linarith [bp_bp hBase hv])
    exact decodeSubtree_pruned_eq_none hBase hBin v hv ⟨a, haP, by rintro rfl; linarith, hpa1⟩

/-- Branch-count correspondence for `decodeBaseTree`. -/
theorem decodeBaseTree_branchCount {h : ℕ} {y : I → K} {pt : BasePoint I F K}
    (hBase : IsBasePoint h y pt) (hBin : IsBaseBinary h pt) :
    ((decodeBaseTree h y pt hBase).branchCount : ℝ) = ∑ v ∈ branchSet h, ∑ f : F, pt.b v f := by
  refine tree_branchCount_eq_sum (decodeBaseTree h y pt hBase) pt.b (fun v _ f l r hEq ↦ by
    obtain ⟨hvB, hbf1⟩ := (decodeBaseTree_subtreeAt?_branch_iff hBase hBin v f).mp ⟨l, r, hEq⟩
    have hstr := basePoint_branch_structure hBase hBin (branchSet_subset_vertexSet h hvB) hbf1
    exact ⟨hvB, sum_isBinary_eq_one_of_unique (Finset.mem_univ f) hbf1 fun g _ ↦ hstr.2.2.1 g⟩)
    fun v hvB hno ↦ Finset.sum_eq_zero fun f _ ↦ (((isBaseBinary_def h pt).mp hBin).1 v
      (branchSet_subset_vertexSet h hvB) f).eq_zero_of_ne_one fun hbf1 ↦
        let ⟨l, r, hEq⟩ := (decodeBaseTree_subtreeAt?_branch_iff hBase hBin v f).mpr ⟨hvB, hbf1⟩
        hno ⟨f, l, r, hEq⟩

end BaseDecoding

section FlowOCTCorrectness
variable {I F K : Type*} [Fintype F] [Fintype K]

private lemma flowOCT_isBasePoint {h : ℕ} {x : I → F → Bool} {y : I → K}
    {pt : BasePoint I F K} {z : I → ℕ → ℕ → ℝ} (hp : (pt, z) ∈ flowOCTPolytope h x y) :
    IsBasePoint h y pt := ((isFlowOCT_def h x y pt z).mp (mem_flowOCTPolytope.mp hp)).1
private lemma flowOCT_flow_eq_sum_subtree {h : ℕ} {x : I → F → Bool} {y : I → K}
    {pt : BasePoint I F K} {z : I → ℕ → ℕ → ℝ} (hp : (pt, z) ∈ flowOCTPolytope h x y)
    (i : I) {v : ℕ} (hv : v ∈ nonRootSet h) :
    z i (parent v) v = ∑ w ∈ subtree h v, pt.s i w :=
  let hF := (isFlowOCT_def h x y pt z).mp (mem_flowOCTPolytope.mp hp)
  flow_eq_sum_subtree (hF.2.2.1 i) (hF.2.2.2.2.1 i) hv
private lemma flowOCT_sum_s_le_one_all {h : ℕ} {x : I → F → Bool} {y : I → K}
    {pt : BasePoint I F K} {z : I → ℕ → ℕ → ℝ} (hp : (pt, z) ∈ flowOCTPolytope h x y) (i : I) :
    ∑ v ∈ vertexSet h, pt.s i v ≤ 1 := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hF := (isFlowOCT_def 0 x y pt z).mp (mem_flowOCTPolytope.mp hp)
    have hnot := not_isTreeArc_children (show 1 ∉ branchSet 0 by simp [mem_branchSet])
    have := hF.2.2.2.1 i; rw [hF.2.2.1 i 1 (leftChild 1) hnot.1,
      hF.2.2.1 i 1 (rightChild 1) hnot.2, vertexSet_zero, Finset.sum_singleton] at *; linarith
  · exact flowOCT_sum_s_le_one hh hp i
private lemma flowOCT_routed_of_s_eq_one {h : ℕ} {x : I → F → Bool} {y : I → K}
    {pt : BasePoint I F K} {z : I → ℕ → ℕ → ℝ} (hFlow : (pt, z) ∈ flowOCTPolytope h x y)
    (hBin : IsBaseBinary h pt) (i : I) {v : ℕ} (hv : v ∈ vertexSet h) (hs : pt.s i v = 1) :
    (decodeBaseTree h y pt (flowOCT_isBasePoint hFlow)).routedVertex (x i) = v ∧
    (decodeBaseTree h y pt (flowOCT_isBasePoint hFlow)).eval (x i) = y i ∧
    (∀ u ∈ nonRootPath v, z i (parent u) u = 1) ∧
    (∀ u ∈ nonRootSet h, u ∉ nonRootPath v → z i (parent u) u = 0) := by
  have hBase := flowOCT_isBasePoint hFlow; set T := decodeBaseTree h y pt hBase
  have hF := (isFlowOCT_def h x y pt z).mp (mem_flowOCTPolytope.mp hFlow)
  have hs0 := sum_isBinary_le_one_eq_zero_of_ne
    (fun w hw ↦ ((isBaseBinary_def h pt).mp hBin).2.2 i w hw)
    (flowOCT_sum_s_le_one_all hFlow i) hv hs
  have hz_path : ∀ u ∈ nonRootPath v, z i (parent u) u = 1 := fun u hu ↦ by
    obtain ⟨huP, _⟩ := mem_nonRootPath.mp hu; have huV := pathToRoot_subset_vertexSet hv huP
    rw [flowOCT_flow_eq_sum_subtree hFlow i (mem_nonRootSet.mpr
      ⟨by have := (mem_vertexSet.mp huV).1; omega, (mem_vertexSet.mp huV).2⟩)]
    exact sum_isBinary_eq_one_of_unique (mem_subtree.mpr ⟨hv, huP⟩) hs
      fun w hw ↦ hs0 w (mem_subtree.mp hw).1
  have hz_not_path : ∀ u ∈ nonRootSet h, u ∉ nonRootPath v → z i (parent u) u = 0 :=
    fun u hu hN ↦ by
      rw [flowOCT_flow_eq_sum_subtree hFlow i hu]
      exact Finset.sum_eq_zero fun w hw ↦ hs0 w (mem_subtree.mp hw).1 fun hEq ↦ hN
        (mem_nonRootPath.mpr
          ⟨hEq ▸ (mem_subtree.mp hw).2, by have := (mem_nonRootSet.mp hu).1; omega⟩)
  have hwy : pt.w v (y i) = 1 := by
    have := isBasePoint_s_le_w_of_eq hBase (rfl : y i = y i) hv
    linarith [(((isBasePoint_def h y pt).mp hBase).2.2.2.2.2.1 v hv (y i)).2]
  have hpv1 : pt.p v = 1 := by
    have := Finset.single_le_sum (fun k _ ↦ bp_wnn hBase hv k) (Finset.mem_univ (y i))
    have := bp_pw hBase hv; linarith [(((isBasePoint_def h y pt).mp hBase).2.2.2.2.2.2.1 v hv).2]
  have hLeafStr := basePoint_leaf_structure hBase hBin hv hpv1
  have hRoute : ∀ (S : BinaryClassificationTree F K) (c : ℕ), 1 ≤ c → c ∈ pathToRoot v →
      T.subtreeAt? c = some S → S.routedVertexFrom c (x i) = v ∧ S.eval (x i) = y i := by
    intro S; induction S with
    | leaf k =>
      intro c _ hcP hcEq; have hsp := (decodeBaseTree_subtreeAt?_leaf_iff hBase hBin c k).mp hcEq
      have hcv : c = v := by_contra fun hn ↦ by linarith [(hLeafStr.2.2.1 c hcP hn).1, hsp.2.1]
      subst hcv; rw [hLeafStr.1.unique hsp.2.2 hwy]; simp
    | branch f l r ihl ihr =>
      intro c hc1 hcP hcEq
      obtain ⟨hcB, hbf1⟩ := (decodeBaseTree_subtreeAt?_branch_iff hBase hBin c f).mp ⟨l, r, hcEq⟩
      have hBr := basePoint_branch_structure hBase hBin (branchSet_subset_vertexSet h hcB) hbf1
      have hfl := hF.2.2.2.2.2 i c hcB
      have hgo (b : Bool) (ch : ℕ) (hP : ch ∈ pathToRoot v) (h1 : ch ≠ 1) (hp : parent ch = c)
          (_ : z i c ch ≤ ∑ g with x i g = b, pt.b c g) : x i f = b := by
        have hz1 := hz_path ch (mem_nonRootPath.mpr ⟨hP, h1⟩); rw [hp] at hz1
        by_contra hn; linarith [Finset.sum_eq_zero (s := Finset.univ.filter fun g ↦ x i g = b)
          fun g hg ↦ hBr.2.2.1 g fun hgf ↦ hn (hgf ▸ (Finset.mem_filter.mp hg).2)]
      rcases mem_pathToRoot_of_child hc1 hcP with rfl | hL | hR
      · linarith [hLeafStr.2.1 f]
      · have hx := hgo false _ hL (by rw [leftChild_apply]; omega) (parent_leftChild c) hfl.1
        rw [routedVertexFrom_branch, eval_branch, ite_pos' hx, ite_pos' hx]
        exact ihl _ (by rw [leftChild_apply]; omega) hL (by rw [subtreeAt?_leftChild T hc1, hcEq])
      · have hx := hgo true _ hR (by rw [rightChild_apply]; omega) (parent_rightChild c) hfl.2
        rw [routedVertexFrom_branch, eval_branch, ite_neg' (by simp [hx]), ite_neg' (by simp [hx])]
        exact ihr _ (by rw [rightChild_apply]; omega) hR (by rw [subtreeAt?_rightChild T hc1, hcEq])
  have h1 := hRoute T 1 (by decide) (one_mem_pathToRoot (mem_vertexSet.mp hv).1) (subtreeAt?_one T)
  rw [← routedVertex_def] at h1; exact ⟨h1.1, h1.2, hz_path, hz_not_path⟩

/-- Formalization of `Theorem~\ref{flowcorrect}` (`main.tex:627-629, 1839-1857`): binary feasible
`FlowOCT` points `(pt, z)` decode to trees `T` of depth `≤ h` matching `(pt, z)`. -/
theorem flowOCT_feasible_correct {h : ℕ} {x : I → F → Bool} {y : I → K}
    {pt : BasePoint I F K} {z : I → ℕ → ℕ → ℝ}
    (hFlow : (pt, z) ∈ flowOCTPolytope h x y) (hBin : IsBaseBinary h pt) :
    ∃ T : BinaryClassificationTree F K,
      T.depth ≤ h ∧
      (∀ v k, T.subtreeAt? v = some (.leaf k) ↔ v ∈ vertexSet h ∧ pt.p v = 1 ∧ pt.w v k = 1) ∧
      (∀ v f, (∃ l r, T.subtreeAt? v = some (.branch f l r)) ↔
        v ∈ branchSet h ∧ pt.b v f = 1) ∧
      (∀ v ∈ vertexSet h, T.subtreeAt? v = none ↔ pt.p v = 0 ∧ ∀ f, pt.b v f = 0) ∧
      (T.branchCount : ℝ) = ∑ v ∈ branchSet h, ∑ f : F, pt.b v f ∧
      (∀ i, ∀ v ∈ vertexSet h, pt.s i v = 1 →
        T.routedVertex (x i) = v ∧ T.eval (x i) = y i ∧
        (∀ u ∈ nonRootPath v, z i (parent u) u = 1) ∧
        (∀ u ∈ nonRootSet h, u ∉ nonRootPath v → z i (parent u) u = 0)) ∧
      (∀ i, ∑ v ∈ vertexSet h, pt.s i v ≤ 1 ∧
        (T.eval (x i) ≠ y i → ∑ v ∈ vertexSet h, pt.s i v = 0)) := by
  classical
  have hBase := flowOCT_isBasePoint hFlow
  refine ⟨decodeBaseTree h y pt hBase, decodeBaseTree_depth_le h y pt hBase,
    decodeBaseTree_subtreeAt?_leaf_iff hBase hBin, decodeBaseTree_subtreeAt?_branch_iff hBase hBin,
    fun v hv ↦ decodeBaseTree_subtreeAt?_none_iff hBase hBin hv,
    decodeBaseTree_branchCount hBase hBin,
    fun i v hv hs ↦ flowOCT_routed_of_s_eq_one hFlow hBin i hv hs, fun i ↦ ?_⟩
  refine ⟨flowOCT_sum_s_le_one_all hFlow i, fun hne ↦ ?_⟩
  have hno : ∀ v ∈ vertexSet h, pt.s i v ≠ 1 := fun v hv hs1 ↦
    hne (flowOCT_routed_of_s_eq_one hFlow hBin i hv hs1).2.1
  exact Finset.sum_eq_zero fun v hv ↦
    ((isBaseBinary_def h pt).mp hBin).2.2 i v hv |>.eq_zero_of_ne_one (hno v hv)

/-- Classification objective upper bound for any binary feasible `FlowOCT` solution. -/
theorem flowOCT_correct_count_le [Fintype I] [DecidableEq K] {h : ℕ}
    {x : I → F → Bool} {y : I → K} {pt : BasePoint I F K} {z : I → ℕ → ℕ → ℝ}
    (hFlow : (pt, z) ∈ flowOCTPolytope h x y) (hBin : IsBaseBinary h pt) :
    ∃ T : BinaryClassificationTree F K,
      T.depth ≤ h ∧ (T.branchCount : ℝ) = ∑ v ∈ branchSet h, ∑ f : F, pt.b v f ∧
      ∑ i : I, ∑ v ∈ vertexSet h, pt.s i v ≤
        ((Finset.univ.filter fun i ↦ T.eval (x i) = y i).card : ℝ) := by
  obtain ⟨T, hD, _, _, _, hBr, _, hS⟩ := flowOCT_feasible_correct hFlow hBin
  have hle : ∑ i : I, ∑ v ∈ vertexSet h, pt.s i v ≤
      ∑ i : I, if T.eval (x i) = y i then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hev : T.eval (x i) = y i
    · rw [ite_pos' hev]; exact (hS i).1
    · rw [ite_neg' hev, (hS i).2 hev]
  rw [Finset.sum_boole] at hle
  exact ⟨T, hD, hBr, hle⟩

end FlowOCTCorrectness

section TreeEncoding
/-- Encode a `BinaryClassificationTree` into a `CutPoint` on `G_h` (`Theorem~\ref{cutcorrect}`). -/
noncomputable def treeToCutPoint {I F K : Type*} (h : ℕ) (T : BinaryClassificationTree F K)
    (x : I → F → Bool) (y : I → K) : CutPoint I F K where
  b v f := @ite _ (v ∈ branchSet h ∧ ∃ l r, T.subtreeAt? v = some (.branch f l r))
    (Classical.propDecidable _) 1 0
  w v k := @ite _ (v ∈ vertexSet h ∧ T.subtreeAt? v = some (.leaf k))
    (Classical.propDecidable _) 1 0
  p v := @ite _ (v ∈ vertexSet h ∧ ∃ k, T.subtreeAt? v = some (.leaf k))
    (Classical.propDecidable _) 1 0
  s i v := @ite _ (v = T.routedVertex (x i) ∧ T.eval (x i) = y i)
    (Classical.propDecidable _) 1 0
  q i v := if v ∈ pathToRoot (T.routedVertex (x i)) then 1 else 0

section TCP
variable {I F K : Type*} (h : ℕ) (T : BinaryClassificationTree F K) (x : I → F → Bool)
  (y : I → K)

private lemma prop_ite_isBinary {P : Prop} :
    IsBinary (@ite ℝ P (Classical.propDecidable P) 1 0) := by
  cases Classical.propDecidable P with
  | isTrue _ => exact Or.inr rfl
  | isFalse _ => exact Or.inl rfl

private lemma prop_ite_eq_one_iff {P : Prop} :
    @ite ℝ P (Classical.propDecidable P) 1 0 = 1 ↔ P := by
  cases Classical.propDecidable P with
  | isTrue hP => exact iff_of_true rfl hP
  | isFalse hN => exact iff_of_false zero_ne_one hN

private lemma prop_ite_eq_zero_iff {P : Prop} :
    @ite ℝ P (Classical.propDecidable P) 1 0 = 0 ↔ ¬ P := by
  cases Classical.propDecidable P with
  | isTrue hP => exact iff_of_false one_ne_zero (fun hn ↦ hn hP)
  | isFalse hN => exact iff_of_true rfl hN

@[simp] lemma treeToCutPoint_q (i : I) (v : ℕ) : (treeToCutPoint h T x y).q i v =
    if v ∈ pathToRoot (T.routedVertex (x i)) then 1 else 0 := by rfl

lemma treeToCutPoint_b_isBinary (v : ℕ) (f : F) :
    IsBinary ((treeToCutPoint h T x y).b v f) := prop_ite_isBinary

lemma treeToCutPoint_w_isBinary (v : ℕ) (k : K) :
    IsBinary ((treeToCutPoint h T x y).w v k) := prop_ite_isBinary

lemma treeToCutPoint_p_isBinary (v : ℕ) :
    IsBinary ((treeToCutPoint h T x y).p v) := prop_ite_isBinary

lemma treeToCutPoint_s_isBinary (i : I) (v : ℕ) :
    IsBinary ((treeToCutPoint h T x y).s i v) := prop_ite_isBinary

lemma treeToCutPoint_b_eq_one_iff (v : ℕ) (f : F) : (treeToCutPoint h T x y).b v f = 1 ↔
    v ∈ branchSet h ∧ ∃ l r, T.subtreeAt? v = some (.branch f l r) :=
  prop_ite_eq_one_iff

lemma treeToCutPoint_b_eq_zero_iff (v : ℕ) (f : F) : (treeToCutPoint h T x y).b v f = 0 ↔
    ¬ (v ∈ branchSet h ∧ ∃ l r, T.subtreeAt? v = some (.branch f l r)) :=
  prop_ite_eq_zero_iff

lemma treeToCutPoint_w_eq_one_iff (v : ℕ) (k : K) : (treeToCutPoint h T x y).w v k = 1 ↔
    v ∈ vertexSet h ∧ T.subtreeAt? v = some (.leaf k) :=
  prop_ite_eq_one_iff

lemma treeToCutPoint_w_eq_zero_iff (v : ℕ) (k : K) : (treeToCutPoint h T x y).w v k = 0 ↔
    ¬ (v ∈ vertexSet h ∧ T.subtreeAt? v = some (.leaf k)) :=
  prop_ite_eq_zero_iff

lemma treeToCutPoint_p_eq_one_iff (v : ℕ) : (treeToCutPoint h T x y).p v = 1 ↔
    v ∈ vertexSet h ∧ ∃ k, T.subtreeAt? v = some (.leaf k) :=
  prop_ite_eq_one_iff

lemma treeToCutPoint_p_eq_zero_iff (v : ℕ) : (treeToCutPoint h T x y).p v = 0 ↔
    ¬ (v ∈ vertexSet h ∧ ∃ k, T.subtreeAt? v = some (.leaf k)) :=
  prop_ite_eq_zero_iff

lemma treeToCutPoint_s_eq_one_iff (i : I) (v : ℕ) :
    (treeToCutPoint h T x y).s i v = 1 ↔ v = T.routedVertex (x i) ∧ T.eval (x i) = y i :=
  prop_ite_eq_one_iff

lemma treeToCutPoint_s_eq_zero_iff (i : I) (v : ℕ) :
    (treeToCutPoint h T x y).s i v = 0 ↔ ¬ (v = T.routedVertex (x i) ∧ T.eval (x i) = y i) :=
  prop_ite_eq_zero_iff
end TCP

section TCPHelpers
variable {I F K : Type*} {h : ℕ} {T : BinaryClassificationTree F K} {x : I → F → Bool} {y : I → K}
private lemma tc_b1 {v : ℕ} {f : F}
    (hP : v ∈ branchSet h ∧ ∃ l r, T.subtreeAt? v = some (.branch f l r)) :
    (treeToCutPoint h T x y).b v f = 1 :=
  (treeToCutPoint_b_eq_one_iff h T x y v f).mpr hP
private lemma tc_b0 {v : ℕ} {f : F}
    (hN : ¬ (v ∈ branchSet h ∧ ∃ l r, T.subtreeAt? v = some (.branch f l r))) :
    (treeToCutPoint h T x y).b v f = 0 :=
  (treeToCutPoint_b_eq_zero_iff h T x y v f).mpr hN
private lemma tc_w1 {v : ℕ} {k : K} (hP : v ∈ vertexSet h ∧ T.subtreeAt? v = some (.leaf k)) :
    (treeToCutPoint h T x y).w v k = 1 :=
  (treeToCutPoint_w_eq_one_iff h T x y v k).mpr hP
private lemma tc_w0 {v : ℕ} {k : K} (hN : ¬ (v ∈ vertexSet h ∧ T.subtreeAt? v = some (.leaf k))) :
    (treeToCutPoint h T x y).w v k = 0 :=
  (treeToCutPoint_w_eq_zero_iff h T x y v k).mpr hN
private lemma tc_p1 {v : ℕ} (hP : v ∈ vertexSet h ∧ ∃ k, T.subtreeAt? v = some (.leaf k)) :
    (treeToCutPoint h T x y).p v = 1 :=
  (treeToCutPoint_p_eq_one_iff h T x y v).mpr hP
private lemma tc_p0 {v : ℕ} (hN : ¬ (v ∈ vertexSet h ∧ ∃ k, T.subtreeAt? v = some (.leaf k))) :
    (treeToCutPoint h T x y).p v = 0 :=
  (treeToCutPoint_p_eq_zero_iff h T x y v).mpr hN
end TCPHelpers

private lemma branchSet_of_subtreeAt?_branch {F K : Type*} {h : ℕ}
    {T : BinaryClassificationTree F K} (hT : T.depth ≤ h) {v : ℕ} (hv : v ∈ vertexSet h)
    {f : F} {l r : BinaryClassificationTree F K} (hS : T.subtreeAt? v = some (.branch f l r)) :
    v ∈ branchSet h :=
  (Finset.mem_union.mp (branchSet_union_leafSet h ▸ hv)).resolve_right fun hvL ↦
    subtreeAt?_not_branch_of_leafSet hT hvL hS
private lemma tc_sum_s_eq {I F K : Type*} [DecidableEq K] {h : ℕ}
    {T : BinaryClassificationTree F K} (hT : T.depth ≤ h) (x : I → F → Bool) (y : I → K)
    (i : I) :
    ∑ v ∈ vertexSet h, (treeToCutPoint h T x y).s i v = if T.eval (x i) = y i then 1 else 0 := by
  rw [← Finset.add_sum_erase (vertexSet h) _ (routedVertex_mem_vertexSet hT (x i)),
    Finset.sum_eq_zero fun v hv ↦ (treeToCutPoint_s_eq_zero_iff h T x y i v).mpr fun h' ↦
      (Finset.ne_of_mem_erase hv) h'.1, add_zero]
  by_cases hev : T.eval (x i) = y i
  · rw [(treeToCutPoint_s_eq_one_iff h T x y i _).mpr ⟨rfl, hev⟩, ite_pos' hev]
  · rw [(treeToCutPoint_s_eq_zero_iff h T x y i _).mpr fun h' ↦ hev h'.2, ite_neg' hev]
private lemma treeCutPoint_isBasePoint {I F K : Type*} [Fintype F] [Fintype K]
    {h : ℕ} {T : BinaryClassificationTree F K} (hT : T.depth ≤ h)
    {x : I → F → Bool} {y : I → K} {s : I → ℕ → ℝ}
    (hsOut : ∀ i, ∀ v ∉ vertexSet h, s i v = 0)
    (hsIcc : ∀ i, ∀ v ∈ vertexSet h, s i v ∈ Set.Icc (0 : ℝ) 1)
    (hsLe : ∀ i, ∀ v ∈ vertexSet h, s i v ≤ (treeToCutPoint h T x y).s i v) :
    IsBasePoint h y ⟨(treeToCutPoint h T x y).b, (treeToCutPoint h T x y).w,
      (treeToCutPoint h T x y).p, s⟩ := by
  classical
  set tc := treeToCutPoint h T x y; rw [isBasePoint_def]; dsimp only
  refine ⟨fun v hv f ↦ tc_b0 fun hm ↦ hv (branchSet_subset_vertexSet h hm.1),
    fun v hv k ↦ tc_w0 fun hm ↦ hv hm.1, fun v hv ↦ tc_p0 fun hm ↦ hv hm.1, hsOut,
    fun v _ f ↦ (treeToCutPoint_b_isBinary h T x y v f).mem_Icc,
    fun v _ k ↦ (treeToCutPoint_w_isBinary h T x y v k).mem_Icc,
    fun v _ ↦ (treeToCutPoint_p_isBinary h T x y v).mem_Icc, hsIcc, ?_, ?_,
    fun v hvL f ↦ tc_b0 fun hm ↦ Finset.disjoint_left.mp (disjoint_branchSet_leafSet h) hm.1 hvL,
    fun i v hv ↦ (hsLe i v hv).trans ?_⟩
  · intro v hv; by_cases hk : ∃ k0, T.subtreeAt? v = some (.leaf k0)
    · rcases hk with ⟨k0, hS⟩; rw [tc_p1 ⟨hv, k0, hS⟩]
      exact (sum_isBinary_eq_one_of_unique (Finset.mem_univ k0) (tc_w1 ⟨hv, hS⟩) fun k _ hk0 ↦
        tc_w0 fun ⟨_, hSk⟩ ↦ hk0 (BinaryClassificationTree.leaf.inj
          (Option.some.inj (hSk.symm.trans hS)))).symm
    · rw [tc_p0 fun h' ↦ hk h'.2]
      exact (Finset.sum_eq_zero fun k _ ↦ tc_w0 fun h' ↦ hk ⟨k, h'.2⟩).symm
  · intro v hv
    have hB0 (hnb : ∀ f l r, T.subtreeAt? v ≠ some (.branch f l r)) : ∑ f : F, tc.b v f = 0 :=
      Finset.sum_eq_zero fun f _ ↦ tc_b0 fun ⟨_, l, r, hbr⟩ ↦ hnb f l r hbr
    match hS : T.subtreeAt? v with
    | none =>
      obtain ⟨u0, ⟨hu0P, k0, hu0leaf⟩, hu0Uniq⟩ :=
        exists_unique_leaf_on_path_of_none (mem_vertexSet.mp hv).1 hS
      linarith [hB0 (fun _ _ _ hbr ↦ (by cases hS.symm.trans hbr)),
        sum_isBinary_eq_one_of_unique hu0P (tc_p1 (T := T) (x := x) (y := y)
          ⟨pathToRoot_subset_vertexSet hv hu0P, k0, hu0leaf⟩)
          fun u hu hu0 ↦ tc_p0 fun ⟨_, k, hk⟩ ↦ hu0 (hu0Uniq u ⟨hu, k, hk⟩)]
    | some (.leaf k0) =>
      linarith [hB0 (fun _ _ _ hbr ↦ (by cases hS.symm.trans hbr)),
        sum_isBinary_eq_one_of_unique (self_mem_pathToRoot (mem_vertexSet.mp hv).1)
          (tc_p1 (T := T) (x := x) (y := y) ⟨hv, k0, hS⟩) fun u hu huv ↦ tc_p0 fun ⟨_, _, hl⟩ ↦
            (by cases (subtreeAt?_none_of_leaf_ancestor hl hu huv).symm.trans hS)]
    | some (.branch f0 l r) =>
      have hvB := branchSet_of_subtreeAt?_branch hT hv hS
      linarith [sum_isBinary_eq_one_of_unique (Finset.mem_univ f0)
          (tc_b1 (T := T) (x := x) (y := y) ⟨hvB, l, r, hS⟩) fun f _ hff0 ↦ tc_b0
            fun ⟨_, _, _, hbr⟩ ↦ hff0 (by cases Option.some.inj (hS.symm.trans hbr); rfl),
        (show ∑ u ∈ pathToRoot v, tc.p u = 0 from Finset.sum_eq_zero fun u hu ↦
          tc_p0 fun ⟨_, _, hl⟩ ↦
            (eq_or_ne u v).elim (fun huv ↦ (by subst huv; cases hS.symm.trans hl))
              fun huv ↦ (by cases (subtreeAt?_none_of_leaf_ancestor hl hu huv).symm.trans hS))]
  · by_cases hs : v = T.routedVertex (x i) ∧ T.eval (x i) = y i
    · rw [(treeToCutPoint_s_eq_one_iff h T x y i v).mpr hs,
        tc_w1 ⟨hv, by rw [hs.1, ← hs.2]; exact T.subtreeAt?_routedVertex (x i)⟩]
    · rw [(treeToCutPoint_s_eq_zero_iff h T x y i v).mpr hs]
      exact (treeToCutPoint_w_isBinary h T x y v (y i)).nonneg
private lemma treeCutPoint_mem_cutTwo_of_s {I F K : Type*} [Fintype F] [Fintype K]
    {h : ℕ} {T : BinaryClassificationTree F K} (hT : T.depth ≤ h)
    {x : I → F → Bool} {y : I → K} {s : I → ℕ → ℝ}
    (hsOut : ∀ i, ∀ v ∉ vertexSet h, s i v = 0)
    (hsIcc : ∀ i, ∀ v ∈ vertexSet h, s i v ∈ Set.Icc (0 : ℝ) 1)
    (hsLe : ∀ i, ∀ v ∈ vertexSet h, s i v ≤ (treeToCutPoint h T x y).s i v) :
    let pt : CutPoint I F K :=
      ⟨(treeToCutPoint h T x y).b, (treeToCutPoint h T x y).w, (treeToCutPoint h T x y).p, s,
        (treeToCutPoint h T x y).q⟩
    pt ∈ cutTwoPolytope h x y := by
  classical
  intro pt; set tc := treeToCutPoint h T x y
  refine mem_cutTwoPolytope.mpr ((isCut2_def h x y pt).mpr ⟨treeCutPoint_isBasePoint hT hsOut hsIcc
      hsLe, (isValidQ_def h pt.q).mpr ⟨fun i v hv ↦ (treeToCutPoint_q h T x y i v).symm ▸
        ite_neg' fun hP ↦ hv (pathToRoot_subset_vertexSet (routedVertex_mem_vertexSet hT (x i)) hP),
      fun i v _ ↦ (treeToCutPoint_q h T x y i v).symm ▸ (isBinary_ite _).mem_Icc⟩,
    fun i v hv c hc ↦ ?_, (satisfiesQBranching_def h x pt.b pt.q).mpr fun i v hvB ↦ ?_, fun i ↦ ?_⟩)
  · rw [sum_s_add_descendants h _ (nonRootSet_subset_vertexSet h hv)]
    have := Finset.sum_le_sum (s := subtree h v) fun u hu ↦ hsLe i u (mem_subtree.mp hu).1
    by_cases hmem : T.routedVertex (x i) ∈ subtree h v ∧ T.eval (x i) = y i
    · have hqc1 : pt.q i c = 1 := (treeToCutPoint_q h T x y i c).trans
        (ite_pos' (pathToRoot_trans (mem_nonRootPath.mp hc).1 (mem_subtree.mp hmem.1).2))
      have := sum_isBinary_eq_one_of_unique hmem.1
        ((treeToCutPoint_s_eq_one_iff h T x y i _).mpr ⟨rfl, hmem.2⟩)
        fun u _ hne ↦ (treeToCutPoint_s_eq_zero_iff h T x y i u).mpr fun h' ↦ hne h'.1
      linarith
    · have : ∑ u ∈ subtree h v, tc.s i u = 0 := Finset.sum_eq_zero fun u hu ↦
        (treeToCutPoint_s_eq_zero_iff h T x y i u).mpr fun h' ↦ hmem ⟨h'.1 ▸ hu, h'.2⟩
      linarith [((treeToCutPoint_q h T x y i c).symm ▸ (isBinary_ite _).nonneg : 0 ≤ pt.q i c)]
  · have hbn (g : F) : 0 ≤ tc.b v g := (treeToCutPoint_b_isBinary h T x y v g).nonneg
    have hbr (b : Bool) (ch : ℕ)
        (hch : (b = false ∧ ch = leftChild v) ∨ (b = true ∧ ch = rightChild v)) :
        tc.q i ch ≤ ∑ g with x i g = b, tc.b v g := by
      have hv1 := (mem_branchSet.mp hvB).1
      have hch1 : ch ≠ 1 := by
        rcases hch with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          [rw [leftChild_apply]; rw [rightChild_apply]] <;> omega
      have hpar : parent ch = v := by
        rcases hch with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          [exact parent_leftChild v; exact parent_rightChild v]
      by_cases hmem : ch ∈ pathToRoot (T.routedVertex (x i))
      · obtain ⟨_, f, l, r, hbr, hlr⟩ :=
          routedVertex_branching (x i) (mem_nonRootPath.mpr ⟨hmem, hch1⟩)
        rw [hpar] at hbr hlr
        have hxf : x i f = b := by
          rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hlr with ⟨_, hxf⟩ | ⟨h', _⟩
            · exact hxf
            · exact (leftChild_ne_rightChild v v h').elim
          · rcases hlr with ⟨h', _⟩ | ⟨_, hxf⟩
            · exact (leftChild_ne_rightChild v v h'.symm).elim
            · exact hxf
        rw [treeToCutPoint_q, ite_pos' hmem, ← tc_b1 (T := T) (x := x) (y := y) ⟨hvB, l, r, hbr⟩]
        exact Finset.single_le_sum (fun g _ ↦ hbn g)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hxf⟩)
      · rw [treeToCutPoint_q, ite_neg' hmem]; exact Finset.sum_nonneg fun g _ ↦ hbn g
    exact ⟨hbr false (leftChild v) (Or.inl ⟨rfl, rfl⟩),
      hbr true (rightChild v) (Or.inr ⟨rfl, rfl⟩)⟩
  · have hSumLe : ∑ v ∈ vertexSet h, tc.s i v ≤ 1 := by
      rw [← Finset.add_sum_erase (vertexSet h) _ (routedVertex_mem_vertexSet hT (x i)),
        Finset.sum_eq_zero fun v hv ↦ (treeToCutPoint_s_eq_zero_iff h T x y i v).mpr fun h' ↦
          (Finset.ne_of_mem_erase hv) h'.1, add_zero]
      exact (treeToCutPoint_s_isBinary h T x y i _).le_one
    linarith [Finset.sum_le_sum fun v hv ↦ hsLe i v hv]

/-- Formalization of `Theorem~\ref{cutcorrect}` (`main.tex:630-632, 1860-1882`): any tree `T` of
depth `≤ h` encodes to a binary point `treeToCutPoint h T x y ∈ cutTwoPolytope h x y`. -/
theorem cutTwo_of_tree {I F K : Type*} [Fintype F] [Fintype K] {h : ℕ}
    {T : BinaryClassificationTree F K} (hT : T.depth ≤ h) (x : I → F → Bool) (y : I → K) :
    IsCutBinary h (treeToCutPoint h T x y) ∧
    treeToCutPoint h T x y ∈ cutTwoPolytope h x y ∧
    (∀ i v, (treeToCutPoint h T x y).s i v = 1 ↔ v = T.routedVertex (x i) ∧ T.eval (x i) = y i) ∧
    ∑ v ∈ branchSet h, ∑ f : F, (treeToCutPoint h T x y).b v f = (T.branchCount : ℝ) := by
  classical
  refine ⟨(isCutBinary_def h _).mpr ⟨(isBaseBinary_def h _).mpr
      ⟨fun v _ f ↦ by rw [CutPoint.toBase_b]; exact treeToCutPoint_b_isBinary h T x y v f,
       fun v _ k ↦ by rw [CutPoint.toBase_w]; exact treeToCutPoint_w_isBinary h T x y v k,
       fun i v _ ↦ by rw [CutPoint.toBase_s]; exact treeToCutPoint_s_isBinary h T x y i v⟩,
      fun i v _ ↦ (treeToCutPoint_q h T x y i v).symm ▸ isBinary_ite _⟩,
    treeCutPoint_mem_cutTwo_of_s hT (x := x) (y := y) (s := (treeToCutPoint h T x y).s)
      (fun i v hv ↦ (treeToCutPoint_s_eq_zero_iff h T x y i v).mpr fun h' ↦
        hv (h'.1 ▸ routedVertex_mem_vertexSet hT (x i)))
      (fun i v _ ↦ (treeToCutPoint_s_isBinary h T x y i v).mem_Icc)
      (fun _ _ _ ↦ le_rfl),
    treeToCutPoint_s_eq_one_iff h T x y, ?_⟩
  refine (tree_branchCount_eq_sum T (treeToCutPoint h T x y).b (fun v hv f l r hEq ↦ by
    have hvB := branchSet_of_subtreeAt?_branch hT hv hEq
    exact ⟨hvB, sum_isBinary_eq_one_of_unique (Finset.mem_univ f) (tc_b1 ⟨hvB, l, r, hEq⟩)
      fun g _ hgf ↦ tc_b0 fun ⟨_, _, _, hEq'⟩ ↦ by
        cases Option.some.inj (hEq.symm.trans hEq'); exact hgf rfl⟩)
    fun v _ hno ↦ Finset.sum_eq_zero fun f _ ↦ tc_b0 fun ⟨_, l, r, hbr⟩ ↦ hno ⟨f, l, r, hbr⟩).symm

/-- Exact classification-count objective of `treeToCutPoint h T x y` when `T.depth ≤ h`. -/
theorem treeToCutPoint_objective {I F K : Type*} [Fintype I] [DecidableEq K] {h : ℕ}
    {T : BinaryClassificationTree F K} (hT : T.depth ≤ h) (x : I → F → Bool) (y : I → K) :
    ∑ i : I, ∑ v ∈ vertexSet h, (treeToCutPoint h T x y).s i v =
      ((Finset.univ.filter fun i ↦ T.eval (x i) = y i).card : ℝ) := by
  rw [Finset.sum_congr rfl fun i _ ↦ tc_sum_s_eq hT x y i, Finset.sum_boole]

end TreeEncoding

section MiloBinaryEquivalence

variable {I F K : Type*} [Fintype F] [Fintype K]

private lemma cutOne_of_cutTwo {h : ℕ} {x : I → F → Bool} {y : I → K} {pt : CutPoint I F K}
    (hCut2 : pt ∈ cutTwoPolytope h x y) : pt ∈ cutOnePolytope h x y := by
  rw [mem_cutTwoPolytope, isCut2_def] at hCut2; rw [mem_cutOnePolytope, isCut1_def]
  refine ⟨hCut2.1, hCut2.2.1, fun i v hv c hc ↦ ?_, hCut2.2.2.2.1, hCut2.2.2.2.2⟩
  linarith [hCut2.2.2.1 i v hv c hc, (Finset.sum_nonneg (s := descendants h v) fun u hu ↦
    bp_snn hCut2.1 i (mem_descendants.mp hu).1 : 0 ≤ ∑ u ∈ descendants h v, pt.s i u)]
private lemma cutTwo_of_cutOne_binary {h : ℕ} {x : I → F → Bool} {y : I → K} {pt : CutPoint I F K}
    (hBin : IsBaseBinary h pt.toBase) (hCut1 : pt ∈ cutOnePolytope h x y) :
    pt ∈ cutTwoPolytope h x y := by
  classical
  obtain ⟨hBase, hQ, hCut, hQB, hSum⟩ := (isCut1_def h x y pt).mp (mem_cutOnePolytope.mp hCut1)
  rw [mem_cutTwoPolytope, isCut2_def]; refine ⟨hBase, hQ, fun i v hv c hc ↦ ?_, hQB, hSum⟩
  rw [sum_s_add_descendants h _ (nonRootSet_subset_vertexSet h hv)]
  by_cases hex : ∃ u ∈ subtree h v, pt.s i u = 1
  · rcases hex with ⟨u, huSub, _⟩; obtain ⟨huV, hvu⟩ := mem_subtree.mp huSub
    have := (mem_nonRootSet.mp hv).1; have := (mem_pathToRoot_le hvu).2
    have hleV := bp_sum_s_mono hBase i (subtree h v) (vertexSet h)
      (fun w hw ↦ (mem_subtree.mp hw).1) fun _ hw ↦ hw
    simp only [CutPoint.toBase_s] at hleV
    linarith [hSum i, hCut i u (mem_nonRootSet.mpr ⟨by omega, (mem_vertexSet.mp huV).2⟩) c
      (mem_nonRootPath.mpr
        ⟨pathToRoot_trans (mem_nonRootPath.mp hc).1 hvu, (mem_nonRootPath.mp hc).2⟩)]
  · push Not at hex
    have h0 : ∑ u ∈ subtree h v, pt.s i u = 0 := Finset.sum_eq_zero fun u hu ↦
      (((isBaseBinary_def h pt.toBase).mp hBin).2.2 i u
        (mem_subtree.mp hu).1).eq_zero_of_ne_one (hex u hu)
    linarith [((isValidQ_def h pt.q).mp hQ).2 i c
      (nonRootSet_subset_vertexSet h (nonRootPath_subset_nonRootSet hv hc)) |>.1]

/-- For binary `pt : CutPoint I F K`, `CUT1` and `CUT2` coincide. -/
theorem cutOneBinary_iff_cutTwoBinary {h : ℕ} {x : I → F → Bool} {y : I → K}
    {pt : CutPoint I F K} (hBin : IsCutBinary h pt) :
    pt ∈ cutOnePolytope h x y ↔ pt ∈ cutTwoPolytope h x y :=
  ⟨cutTwo_of_cutOne_binary ((isCutBinary_def h pt).mp hBin).1, cutOne_of_cutTwo⟩

private lemma mcfTwo_of_cutOne_binary {h : ℕ} {x : I → F → Bool} {y : I → K} {pt : CutPoint I F K}
    (hBin : IsBaseBinary h pt.toBase) (hCut1 : pt ∈ cutOnePolytope h x y) :
    pt ∈ projCut (mcfTwoPolytope h x y) := by
  classical
  simp only [isBaseBinary_def, CutPoint.toBase_b, CutPoint.toBase_w, CutPoint.toBase_s] at hBin
  obtain ⟨hBase, hQ, hCut, hQB, hSum⟩ := (isCut1_def h x y pt).mp (mem_cutOnePolytope.mp hCut1)
  let z : I → ℕ → ℕ → ℕ → ℝ := fun i d u w ↦
    if d ∈ nonRootSet h ∧ pt.s i d = 1 ∧ isTreeArc h u w ∧ w ∈ pathToRoot d then 1 else 0
  have hz_s0 {i d u w} (h0 : pt.s i d = 0) : z i d u w = 0 := ite_neg' fun c ↦ by linarith [c.2.1]
  have hz_notP {i d u w} (hN : w ∉ pathToRoot d) : z i d u w = 0 := ite_neg' fun c ↦ hN c.2.2.2
  have hz1 {i d u w} (h1 : d ∈ nonRootSet h) (h2 : pt.s i d = 1) (h3 : isTreeArc h u w)
      (h4 : w ∈ pathToRoot d) : z i d u w = 1 := ite_pos' ⟨h1, h2, h3, h4⟩
  have hChildSum : ∀ i v, v ∈ nonRootSet h → pt.s i v = 1 → ∀ u ∈ pathToRoot v, u ≠ v →
      z i v u (leftChild u) + z i v u (rightChild u) = 1 := fun i v hv hs1 u huP huv ↦ by
    have hvV := nonRootSet_subset_vertexSet h hv; have hu1 := (mem_pathToRoot_le huP).1
    have hdisj (hL : leftChild u ∈ pathToRoot v) (hR : rightChild u ∈ pathToRoot v) : False :=
      Finset.disjoint_left.mp (disjoint_subtree_left_right h u)
        (mem_subtree.mpr ⟨hvV, hL⟩) (mem_subtree.mpr ⟨hvV, hR⟩)
    have huB {c} (hcP : c ∈ pathToRoot v) (hc1 : 1 < c) (hpar : parent c = u) :
        u ∈ branchSet h := hpar ▸ parent_mem_branchSet
      (mem_nonRootSet.mpr ⟨hc1, (mem_vertexSet.mp (pathToRoot_subset_vertexSet hvV hcP)).2⟩)
    rcases mem_pathToRoot_of_child hu1 huP with rfl | hL | hR
    · exact (huv rfl).elim
    · rw [hz1 hv hs1 (isTreeArc_leftChild (huB hL (by rw [leftChild_apply]; omega)
          (parent_leftChild u))) hL, hz_notP fun hR ↦ hdisj hL hR, add_zero]
    · rw [hz_notP fun hL ↦ hdisj hL hR, hz1 hv hs1 (isTreeArc_rightChild
          (huB hR (by rw [rightChild_apply]; omega) (parent_rightChild u))) hR, zero_add]
  rw [mem_projCut]; refine ⟨z, mem_mcfTwoPolytope.mpr ((isMCF2_def h x y pt z).mpr
    ⟨hBase, hQ, fun _ _ _ _ ↦ (isBinary_ite _).nonneg, fun _ _ _ _ hn ↦
      ite_neg' fun hc ↦ hn.elim (· hc.1) (· hc.2.2.1), ?_, ?_, ?_, ?_, hQB, hSum⟩)⟩
  · intro i v hv; rcases hBin.2.2 i v (nonRootSet_subset_vertexSet h hv) with hs0 | hs1
    · simp [hz_s0 hs0, hs0]
    · have := (mem_nonRootSet.mp hv).1
      rw [hChildSum i v hv hs1 1 (one_mem_pathToRoot (by omega)) (by omega), hs1]
  · intro i v hv u hu huv; rcases hBin.2.2 i v (nonRootSet_subset_vertexSet h hv) with hs0 | hs1
    · simp [hz_s0 hs0]
    · by_cases huP : u ∈ pathToRoot v
      · rw [hChildSum i v hv hs1 u huP huv, hz1 hv hs1 (isTreeArc_parent_self hu) huP, sub_self]
      · have hu1 : 1 ≤ u := by have := (mem_nonRootSet.mp hu).1; omega
        have hnc {c} (hp : pathToRoot c = insert c (pathToRoot u)) : c ∉ pathToRoot v :=
          fun hc ↦ huP (pathToRoot_trans (hp ▸ Finset.mem_insert_of_mem
            (self_mem_pathToRoot hu1)) hc)
        rw [hz_notP (hnc (pathToRoot_leftChild hu1)), hz_notP (hnc (pathToRoot_rightChild hu1)),
          hz_notP huP]; ring
  · intro i v hv
    have hqv0 := ((isValidQ_def h pt.q).mp hQ).2 i v (nonRootSet_subset_vertexSet h hv) |>.1
    by_cases hex : ∃ u ∈ nonRootSet h, pt.s i u = 1
    · rcases hex with ⟨u0, hu0NR, hu01⟩
      have hs0 := sum_isBinary_le_one_eq_zero_of_ne (fun w hw ↦ hBin.2.2 i w hw)
        (hSum i) (nonRootSet_subset_vertexSet h hu0NR) hu01
      rw [← Finset.add_sum_erase (nonRootSet h) _ hu0NR, Finset.sum_eq_zero fun u hu ↦ hz_s0
        (hs0 u (nonRootSet_subset_vertexSet h (Finset.mem_of_mem_erase hu))
          (Finset.ne_of_mem_erase hu)), add_zero]
      by_cases hvP : v ∈ pathToRoot u0
      · rw [hz1 hu0NR hu01 (isTreeArc_parent_self hv) hvP]; linarith [hCut i u0 hu0NR v
          (mem_nonRootPath.mpr ⟨hvP, by have := (mem_nonRootSet.mp hv).1; omega⟩)]
      · rw [hz_notP hvP]; exact hqv0
    · push Not at hex; rw [Finset.sum_eq_zero fun u hu ↦ ite_neg' fun hc ↦ hex u hu hc.2.1]
      exact hqv0
  · intro i v hv; rcases hBin.2.2 i v (nonRootSet_subset_vertexSet h hv) with hs0 | hs1
    · rw [hs0, hz_s0 hs0]
    · have := (mem_nonRootSet.mp hv).1
      rw [hs1, hz1 hv hs1 (isTreeArc_parent_self hv) (self_mem_pathToRoot (by omega))]
private lemma mcfOne_of_mcfTwo {h : ℕ} {x : I → F → Bool} {y : I → K} {pt : CutPoint I F K}
    (hm2 : pt ∈ projCut (mcfTwoPolytope h x y)) : pt ∈ projCut (mcfOnePolytope h x y) := by
  obtain ⟨z, hm2Mem⟩ := mem_projCut.mp hm2
  obtain ⟨hBase, hQ, hzNonneg, hz0, hRoot, hCons, hCap, hArr, hQB, hSum⟩ :=
    (isMCF2_def h x y pt z).mp (mem_mcfTwoPolytope.mp hm2Mem)
  refine mem_projCut.mpr ⟨(fun i ↦ ∑ v ∈ vertexSet h, pt.s i v,
      fun i u w ↦ ∑ d ∈ nonRootSet h, z i d u w),
    mem_mcfOnePolytope.mpr ((isMCF1_def h x y pt _ _).mpr ⟨hBase, hQ,
      fun i ↦ ⟨Finset.sum_nonneg fun v hv ↦ bp_snn hBase i hv, hSum i⟩,
      fun i u w ↦ Finset.sum_nonneg fun d _ ↦ hzNonneg i d u w,
      fun i u w harc ↦ Finset.sum_eq_zero fun d _ ↦ hz0 i d u w (Or.inr harc), hCap, ?_, ?_,
      hQB⟩)⟩
  · intro i v hv; dsimp only
    have hh1 : 1 ≤ h := Nat.pos_of_ne_zero fun h0 ↦ by
      have := mem_nonRootSet.mp hv; subst h0; simp at this; omega
    have hout0 := mcfTwo_outFlow_dest_eq_zero hh1 hm2Mem i hv
    rw [← Finset.add_sum_erase (nonRootSet h) (fun d ↦ z i d (parent v) v) hv,
      ← Finset.add_sum_erase (nonRootSet h) (fun d ↦ z i d v (leftChild v)) hv,
      ← Finset.add_sum_erase (nonRootSet h) (fun d ↦ z i d v (rightChild v)) hv, hArr i v hv,
      Finset.sum_congr rfl fun d hd ↦ (eq_of_sub_eq_zero (hCons i d
        (Finset.mem_of_mem_erase hd) v hv (Finset.ne_of_mem_erase hd).symm)).symm,
      Finset.sum_add_distrib]; linarith
  · intro i; dsimp only; rw [← insert_one_nonRootSet h, Finset.sum_insert (one_notMem_nonRootSet h),
      ← Finset.sum_add_distrib, Finset.sum_congr rfl fun d hd ↦ hRoot i d hd]; ring
private lemma cutTwo_of_mcfOne {h : ℕ} {x : I → F → Bool} {y : I → K} {pt : CutPoint I F K}
    (hm1 : pt ∈ projCut (mcfOnePolytope h x y)) : pt ∈ cutTwoPolytope h x y := by
  obtain ⟨⟨qt, z⟩, hm1Mem⟩ := mem_projCut.mp hm1
  obtain ⟨hBase, hQ, hqtIcc, _, hz0, hzCap, hzCons, hzRoot, hQB⟩ :=
    (isMCF1_def h x y pt qt z).mp (mem_mcfOnePolytope.mp hm1Mem)
  rw [mem_cutTwoPolytope, isCut2_def]; refine ⟨hBase, hQ, fun i v hv c hc ↦ ?_, hQB, fun i ↦ ?_⟩
  · have hcNR := nonRootPath_subset_nonRootSet hv hc
    rw [sum_s_add_descendants h _ (nonRootSet_subset_vertexSet h hv)]
    have hle := bp_sum_s_mono hBase i (subtree h v) (subtree h c)
      (subtree_subset_of_mem_path (mem_nonRootPath.mp hc).1) fun u hu ↦ (mem_subtree.mp hu).1
    simp only [CutPoint.toBase_s] at hle
    linarith [flow_eq_sum_subtree (hz0 i) (hzCons i) hcNR, hzCap i c hcNR]
  · rcases Nat.eq_zero_or_pos h with rfl | hh
    · have hnot := not_isTreeArc_children (show 1 ∉ branchSet 0 by simp [mem_branchSet])
      have := hzRoot i; rw [hz0 i 1 (leftChild 1) hnot.1, hz0 i 1 (rightChild 1) hnot.2,
        vertexSet_zero, Finset.sum_singleton] at *; linarith [(hqtIcc i).2]
    · rw [mcfOne_sum_s_eq_qt hh hm1Mem i]; exact (hqtIcc i).2

/-- Equivalence across `CUT2`, `CUT1`, `MCF2`, and `MCF1` for any binary `CutPoint`. -/
theorem cutPoint_binary_equiv {h : ℕ} {x : I → F → Bool} {y : I → K} {pt : CutPoint I F K}
    (hBin : IsCutBinary h pt) :
    List.TFAE [pt ∈ cutTwoPolytope h x y, pt ∈ cutOnePolytope h x y,
      pt ∈ projCut (mcfTwoPolytope h x y), pt ∈ projCut (mcfOnePolytope h x y)] := by
  tfae_have 1 → 2 := cutOne_of_cutTwo
  tfae_have 2 → 3 := mcfTwo_of_cutOne_binary ((isCutBinary_def h pt).mp hBin).1
  tfae_have 3 → 4 := mcfOne_of_mcfTwo; tfae_have 4 → 1 := cutTwo_of_mcfOne; tfae_finish

/-- Projecting any `MCF1` feasible point onto `(pt.toBase, z)` yields a `FlowOCT` solution. -/
theorem flowOCT_of_mcfOne {h : ℕ} {x : I → F → Bool} {y : I → K}
    {pt : CutPoint I F K} {qt : I → ℝ} {z : I → ℕ → ℕ → ℝ}
    (hm1 : (pt, qt, z) ∈ mcfOnePolytope h x y) : (pt.toBase, z) ∈ flowOCTPolytope h x y := by
  obtain ⟨hBase, _, hqt, hzNonneg, hz0, hzCap, hzCons, hzRoot, hQB⟩ :=
    (isMCF1_def h x y pt qt z).mp (mem_mcfOnePolytope.mp hm1)
  refine mem_flowOCTPolytope.mpr ((isFlowOCT_def h x y pt.toBase z).mpr ⟨hBase, hzNonneg, hz0,
    fun i ↦ by rw [CutPoint.toBase_s, hzRoot i]; exact (hqt i).2, hzCons, fun i v hv ↦ ?_⟩)
  rw [CutPoint.toBase_b]; have hB := (satisfiesQBranching_def h x pt.b pt.q).mp hQB i v hv
  have hL := hzCap i (leftChild v) (leftChild_mem_nonRootSet hv)
  have hR := hzCap i (rightChild v) (rightChild_mem_nonRootSet hv)
  rw [parent_leftChild] at hL; rw [parent_rightChild] at hR; exact ⟨hL.trans hB.1, hR.trans hB.2⟩

/-- Every binary feasible `FlowOCT` point lifts to a binary feasible `CUT2` point. -/
theorem cutTwo_of_flowOCT_binary {h : ℕ} {x : I → F → Bool} {y : I → K}
    {bp : BasePoint I F K} (hBin : IsBaseBinary h bp)
    (hFlow : bp ∈ projFlowBase (flowOCTPolytope h x y)) :
    ∃ pt : CutPoint I F K, IsCutBinary h pt ∧ pt.toBase = bp ∧ pt ∈ cutTwoPolytope h x y := by
  obtain ⟨z, hz⟩ := mem_projFlowBase.mp hFlow; have hBase := flowOCT_isBasePoint hz
  let q : I → ℕ → ℝ := fun i v ↦
    if v = 1 then 1 else if v ∈ nonRootSet h then z i (parent v) v else 0
  let pt : CutPoint I F K := ⟨bp.b, bp.w, bp.p, bp.s, q⟩
  have hptBin : IsCutBinary h pt := (isCutBinary_def h pt).mpr ⟨hBin, fun i v hv ↦ by
    dsimp only [pt, q]; split_ifs with hv1 hvNR
    · exact isBinary_one
    · rw [flowOCT_flow_eq_sum_subtree hz i hvNR]; exact sum_isBinary_le_one_isBinary
        (fun w hw ↦ ((isBaseBinary_def h bp).mp hBin).2.2 i w (mem_subtree.mp hw).1)
        ((bp_sum_s_mono hBase i (subtree h v) (vertexSet h) (fun w hw ↦ (mem_subtree.mp hw).1)
          fun _ hw ↦ hw).trans (flowOCT_sum_s_le_one_all hz i))
    · exact (hvNR ((Finset.mem_insert.mp (insert_one_nonRootSet h ▸ hv)).resolve_left hv1)).elim⟩
  have hqNR (i c : _) (hcNR : c ∈ nonRootSet h) : pt.q i c = z i (parent c) c := by
    dsimp only [pt, q]; rw [ite_neg' (by rintro rfl; exact one_notMem_nonRootSet h hcNR),
      ite_pos' hcNR]
  refine ⟨pt, hptBin, rfl, mem_cutTwoPolytope.mpr ((isCut2_def h x y pt).mpr ⟨hBase,
    (isValidQ_def h pt.q).mpr ⟨fun i v hv ↦ by dsimp only [pt, q]; split_ifs with h1 h2 <;>
      first | exact (hv (h1 ▸ one_mem_vertexSet h)).elim |
        exact (hv (nonRootSet_subset_vertexSet h h2)).elim | rfl,
      fun i v hv ↦ ((isCutBinary_def h pt).mp hptBin |>.2 i v hv).mem_Icc⟩,
    fun i v hv c hc ↦ ?_, (satisfiesQBranching_def h x pt.b pt.q).mpr fun i v hv ↦ ?_,
    flowOCT_sum_s_le_one_all hz⟩)⟩
  · have hcNR := nonRootPath_subset_nonRootSet hv hc
    rw [sum_s_add_descendants h _ (nonRootSet_subset_vertexSet h hv)]
    change ∑ w ∈ subtree h v, bp.s i w ≤ pt.q i c
    rw [hqNR i c hcNR, flowOCT_flow_eq_sum_subtree hz i hcNR]
    exact bp_sum_s_mono hBase i (subtree h v) (subtree h c)
      (subtree_subset_of_mem_path (mem_nonRootPath.mp hc).1) fun w hw ↦ (mem_subtree.mp hw).1
  · rw [hqNR i _ (leftChild_mem_nonRootSet hv), hqNR i _ (rightChild_mem_nonRootSet hv),
      parent_leftChild, parent_rightChild]
    exact ((isFlowOCT_def h x y bp z).mp (mem_flowOCTPolytope.mp hz)).2.2.2.2.2 i v hv

/-- `treeToCutPoint h T x y` is binary and feasible in `CUT2`, `CUT1`, `MCF2`, `MCF1`, `FlowOCT`. -/
theorem treeToCutPoint_mem_all_formulations {h : ℕ} {T : BinaryClassificationTree F K}
    (hT : T.depth ≤ h) (x : I → F → Bool) (y : I → K) :
    IsCutBinary h (treeToCutPoint h T x y) ∧ treeToCutPoint h T x y ∈ cutTwoPolytope h x y ∧
    treeToCutPoint h T x y ∈ cutOnePolytope h x y ∧
    treeToCutPoint h T x y ∈ projCut (mcfTwoPolytope h x y) ∧
    treeToCutPoint h T x y ∈ projCut (mcfOnePolytope h x y) ∧
    (treeToCutPoint h T x y).toBase ∈ projFlowBase (flowOCTPolytope h x y) := by
  obtain ⟨hBin, hCut2, _⟩ := cutTwo_of_tree hT x y; have hCut1 := cutOne_of_cutTwo hCut2
  have hMcf2 := mcfTwo_of_cutOne_binary ((isCutBinary_def h _).mp hBin).1 hCut1
  have hMcf1 := mcfOne_of_mcfTwo hMcf2; obtain ⟨⟨_, z⟩, hz⟩ := mem_projCut.mp hMcf1
  exact ⟨hBin, hCut2, hCut1, hMcf2, hMcf1, mem_projFlowBase.mpr ⟨z, flowOCT_of_mcfOne hz⟩⟩

/-- Full binary feasibility equivalence across all five MILO formulations and trees. -/
theorem binary_feasible_base_equiv {h : ℕ} {x : I → F → Bool} {y : I → K}
    {bp : BasePoint I F K} (hBin : IsBaseBinary h bp) :
    List.TFAE [
      bp ∈ projFlowBase (flowOCTPolytope h x y),
      ∃ pt : CutPoint I F K, IsCutBinary h pt ∧ pt.toBase = bp ∧
        pt ∈ projCut (mcfOnePolytope h x y),
      ∃ pt : CutPoint I F K, IsCutBinary h pt ∧ pt.toBase = bp ∧
        pt ∈ projCut (mcfTwoPolytope h x y),
      ∃ pt : CutPoint I F K, IsCutBinary h pt ∧ pt.toBase = bp ∧ pt ∈ cutOnePolytope h x y,
      ∃ pt : CutPoint I F K, IsCutBinary h pt ∧ pt.toBase = bp ∧ pt ∈ cutTwoPolytope h x y,
      ∃ T : BinaryClassificationTree F K, T.depth ≤ h ∧
        bp.b = (treeToCutPoint h T x y).b ∧ bp.w = (treeToCutPoint h T x y).w ∧
        bp.p = (treeToCutPoint h T x y).p ∧ (∀ i, ∀ v ∉ vertexSet h, bp.s i v = 0) ∧
        (∀ i, ∀ v ∈ vertexSet h, bp.s i v = 1 →
          v = T.routedVertex (x i) ∧ T.eval (x i) = y i)] := by
  tfae_have 1 → 5 := cutTwo_of_flowOCT_binary hBin
  tfae_have 5 → 4 := fun ⟨pt, hB, hE, hc⟩ ↦ ⟨pt, hB, hE, cutOne_of_cutTwo hc⟩
  tfae_have 4 → 3 := fun ⟨pt, hB, hE, hc⟩ ↦
    ⟨pt, hB, hE, mcfTwo_of_cutOne_binary ((isCutBinary_def h pt).mp hB).1 hc⟩
  tfae_have 3 → 2 := fun ⟨pt, hB, hE, hc⟩ ↦ ⟨pt, hB, hE, mcfOne_of_mcfTwo hc⟩
  tfae_have 2 → 1 := fun ⟨pt, _, hE, hm⟩ ↦
    let ⟨⟨_, z⟩, hz⟩ := mem_projCut.mp hm; hE ▸ mem_projFlowBase.mpr ⟨z, flowOCT_of_mcfOne hz⟩
  tfae_have 1 → 6 := fun hFlowP ↦ by
    obtain ⟨z, hFlow⟩ := mem_projFlowBase.mp hFlowP; have hBase := flowOCT_isBasePoint hFlow
    have hE := (isBasePoint_def h y bp).mp hBase; have hB := (isBaseBinary_def h bp).mp hBin
    obtain ⟨T, hD, hLeaf, hBr, _, _, hRoute, _⟩ := flowOCT_feasible_correct hFlow hBin
    refine ⟨T, hD, ?_, ?_, ?_, hE.2.2.2.1,
      fun i v hv hs ↦ ⟨(hRoute i v hv hs).1.symm, (hRoute i v hv hs).2.1⟩⟩
    · ext v f; by_cases hv : v ∈ vertexSet h
      · rcases hB.1 v hv f with hb0 | hb1
        · rw [hb0, tc_b0 fun hc ↦ by have := (hBr v f).mp hc.2; linarith]
        · have hvB := mem_branchSet_of_b_eq_one hBase hv hb1
          rw [hb1, tc_b1 ⟨hvB, (hBr v f).mpr ⟨hvB, hb1⟩⟩]
      · rw [hE.1 v hv f, tc_b0 fun hc ↦ hv (branchSet_subset_vertexSet h hc.1)]
    · ext v k; by_cases hv : v ∈ vertexSet h
      · rcases hB.2.1 v hv k with hw0 | hw1
        · rw [hw0, tc_w0 fun hc ↦ by have := (hLeaf v k).mp hc.2; linarith]
        · have := bp_pw hBase hv; have := Finset.single_le_sum
            (fun j _ ↦ bp_wnn hBase hv j) (Finset.mem_univ k)
          rw [hw1, tc_w1 ⟨hv, (hLeaf v k).mpr
            ⟨hv, (basePoint_p_binary hBase hBin hv).eq_one_of_ne_zero (by linarith), hw1⟩⟩]
      · rw [hE.2.1 v hv k, tc_w0 fun hc ↦ hv hc.1]
    · ext v; by_cases hv : v ∈ vertexSet h
      · rcases basePoint_p_binary hBase hBin hv with hp0 | hp1
        · rw [hp0, tc_p0 fun ⟨_, k, hk⟩ ↦ by have := (hLeaf v k).mp hk; linarith]
        · obtain ⟨k, hwk1, _⟩ := (basePoint_leaf_structure hBase hBin hv hp1).1
          rw [hp1, tc_p1 ⟨hv, k, (hLeaf v k).mpr ⟨hv, hp1, hwk1⟩⟩]
      · rw [hE.2.2.1 v hv, tc_p0 fun hc ↦ hv hc.1]
  tfae_have 6 → 5 := fun ⟨T, hD, hb, hw, hp, hsOut, hs1⟩ ↦ by
    let pt : CutPoint I F K := ⟨bp.b, bp.w, bp.p, bp.s, (treeToCutPoint h T x y).q⟩
    have hsub := treeCutPoint_mem_cutTwo_of_s hD (x := x) (y := y) hsOut
      (fun i v hv ↦ (((isBaseBinary_def h bp).mp hBin).2.2 i v hv).mem_Icc) fun i v hv ↦ by
        rcases ((isBaseBinary_def h bp).mp hBin).2.2 i v hv with hs0 | hs1'
        · rw [hs0]; exact (treeToCutPoint_s_isBinary h T x y i v).nonneg
        · rw [hs1', (treeToCutPoint_s_eq_one_iff h T x y i v).mpr (hs1 i v hv hs1')]
    exact ⟨pt, (isCutBinary_def h pt).mpr ⟨hBin, fun i v _ ↦ (treeToCutPoint_q h T x y i v).symm ▸
      isBinary_ite _⟩, rfl, by convert hsub using 1; ext <;> simp [pt, hb, hw, hp]⟩
  tfae_finish

/-- An accuracy-maximizing binary `FlowOCT` point encodes an optimal depth-`≤ h` tree. -/
theorem flowOCT_optimal_tree [Fintype I] [DecidableEq K] {h : ℕ} {x : I → F → Bool} {y : I → K}
    {pt : BasePoint I F K} {z : I → ℕ → ℕ → ℝ}
    (hFlow : (pt, z) ∈ flowOCTPolytope h x y) (hBin : IsBaseBinary h pt)
    (hMax : ∀ pt' z', (pt', z') ∈ flowOCTPolytope h x y → IsBaseBinary h pt' →
      ∑ i : I, ∑ v ∈ vertexSet h, pt'.s i v ≤ ∑ i : I, ∑ v ∈ vertexSet h, pt.s i v) :
    ∃ T : BinaryClassificationTree F K,
      T.depth ≤ h ∧ (T.branchCount : ℝ) = ∑ v ∈ branchSet h, ∑ f : F, pt.b v f ∧
      ∑ i : I, ∑ v ∈ vertexSet h, pt.s i v =
        ((Finset.univ.filter fun i ↦ T.eval (x i) = y i).card : ℝ) ∧
      ∀ T' : BinaryClassificationTree F K, T'.depth ≤ h →
        (Finset.univ.filter fun i ↦ T'.eval (x i) = y i).card ≤
          (Finset.univ.filter fun i ↦ T.eval (x i) = y i).card := by
  obtain ⟨T, hD, hBr, hLe⟩ := flowOCT_correct_count_le hFlow hBin
  have hCardLe (S : BinaryClassificationTree F K) (hS : S.depth ≤ h) :
      ((Finset.univ.filter fun i ↦ S.eval (x i) = y i).card : ℝ) ≤
        ∑ i : I, ∑ v ∈ vertexSet h, pt.s i v := by
    have hSm := treeToCutPoint_mem_all_formulations hS x y
    obtain ⟨zS, hzS⟩ := mem_projFlowBase.mp hSm.2.2.2.2.2; rw [← treeToCutPoint_objective hS x y]
    exact hMax _ zS hzS ((isCutBinary_def h _).mp hSm.1).1
  exact ⟨T, hD, hBr, le_antisymm hLe (hCardLe T hD),
    fun T' hD' ↦ by exact_mod_cast (hCardLe T' hD').trans hLe⟩

/-- Bi-objective equivalence across all five MILOs and `BinaryClassificationTree`. -/
theorem milo_binary_optima_equiv [Fintype I] [DecidableEq K] {h : ℕ} (x : I → F → Bool)
    (y : I → K) (c b : ℝ) :
    List.TFAE [
      ∃ bp z, (bp, z) ∈ flowOCTPolytope h x y ∧ IsBaseBinary h bp ∧
        c ≤ ∑ i : I, ∑ v ∈ vertexSet h, bp.s i v ∧ ∑ v ∈ branchSet h, ∑ f : F, bp.b v f ≤ b,
      ∃ pt qt z, (pt, qt, z) ∈ mcfOnePolytope h x y ∧ IsCutBinary h pt ∧
        c ≤ ∑ i : I, ∑ v ∈ vertexSet h, pt.s i v ∧ ∑ v ∈ branchSet h, ∑ f : F, pt.b v f ≤ b,
      ∃ pt z, (pt, z) ∈ mcfTwoPolytope h x y ∧ IsCutBinary h pt ∧
        c ≤ ∑ i : I, ∑ v ∈ vertexSet h, pt.s i v ∧ ∑ v ∈ branchSet h, ∑ f : F, pt.b v f ≤ b,
      ∃ pt, pt ∈ cutOnePolytope h x y ∧ IsCutBinary h pt ∧
        c ≤ ∑ i : I, ∑ v ∈ vertexSet h, pt.s i v ∧ ∑ v ∈ branchSet h, ∑ f : F, pt.b v f ≤ b,
      ∃ pt, pt ∈ cutTwoPolytope h x y ∧ IsCutBinary h pt ∧
        c ≤ ∑ i : I, ∑ v ∈ vertexSet h, pt.s i v ∧ ∑ v ∈ branchSet h, ∑ f : F, pt.b v f ≤ b,
      ∃ T : BinaryClassificationTree F K, T.depth ≤ h ∧
        c ≤ ((Finset.univ.filter fun i ↦ T.eval (x i) = y i).card : ℝ) ∧
        (T.branchCount : ℝ) ≤ b] := by
  tfae_have 1 → 6 := fun ⟨_, _, hFlow, hBin, hc, hb⟩ ↦
    let ⟨T, hD, hBr, hLe⟩ := flowOCT_correct_count_le hFlow hBin; ⟨T, hD, hc.trans hLe, by linarith⟩
  tfae_have 6 → 5 := fun ⟨T, hD, hc, hb⟩ ↦
    ⟨treeToCutPoint h T x y, (treeToCutPoint_mem_all_formulations hD x y).2.1,
      (treeToCutPoint_mem_all_formulations hD x y).1,
      (treeToCutPoint_objective hD x y).symm ▸ hc, (cutTwo_of_tree hD x y).2.2.2.symm ▸ hb⟩
  tfae_have 5 → 4 := fun ⟨pt, hm, hB, hc, hb⟩ ↦ ⟨pt, cutOne_of_cutTwo hm, hB, hc, hb⟩
  tfae_have 4 → 3 := fun ⟨pt, hm, hB, hc, hb⟩ ↦
    let ⟨z, hz⟩ := mem_projCut.mp (mcfTwo_of_cutOne_binary ((isCutBinary_def h pt).mp hB).1 hm)
    ⟨pt, z, hz, hB, hc, hb⟩
  tfae_have 3 → 2 := fun ⟨pt, z, hz, hB, hc, hb⟩ ↦
    let ⟨⟨qt, z1⟩, hz1⟩ := mem_projCut.mp (mcfOne_of_mcfTwo (mem_projCut.mpr ⟨z, hz⟩))
    ⟨pt, qt, z1, hz1, hB, hc, hb⟩
  tfae_have 2 → 1 := fun ⟨pt, _, z, hz, hB, hc, hb⟩ ↦
    ⟨pt.toBase, z, flowOCT_of_mcfOne hz, ((isCutBinary_def h pt).mp hB).1, hc, hb⟩
  tfae_finish

end MiloBinaryEquivalence

end Papers.arxiv_2206_04857
