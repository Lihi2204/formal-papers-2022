/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, Zheng Xie, "The
   minimum spectral radius of graphs with a given domination number", arXiv:2212.01017,
   https://arxiv.org/abs/2212.01017, DOI: https://doi.org/10.1016/j.laa.2023.04.029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01017.Families

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

/-!
# Section 4 Characteristic Polynomials, Root Separation, and Graph Eliminations

Characteristic polynomials, factorizations, root separation, and graph-transformation spectral
inequalities for Section 4 ($\gamma = 3$) of Chang Liu, Jianping Li, and Zheng Xie, *The minimum
spectral radius of graphs with a given domination number* (`arXiv:2212.01017`,
`Manuscript_radomin_0812.tex`, lines 371–885).

## Main declarations

- **Spectral root-sign helpers and star lower bounds**:
  `adjSpectralRadius_lt_of_eval_charpoly_neg`, `eval_charpoly_pos_of_adjSpectralRadius_lt`,
  `eval_charpoly_adjSpectralRadius_eq_zero`, `add_one_lt_adjSpectralRadius_sq_gammaThreePathTree`,
  `add_one_lt_adjSpectralRadius_sq_gammaThreePathTree_right`.
- **$G_1$ vs $G_2$ Perron edge-rotation**:
  `adjSpectralRadius_gammaThreePathTree_lt_gammaThreeStarTree`.
- **Symmetry and Lin–Guo leaf-balancing on $G_2(a, b, c)$**:
  `gammaThreePathTreeSymmIso`, `adjSpectralRadius_gammaThreePathTree_comm`,
  `adjSpectralRadius_gammaThreePathTree_lt_of_unbalanced`,
  `adjSpectralRadius_gammaThreePathTree_balanced_le`,
  `adjSpectralRadius_gammaThreePathTree_balanced_lt`.
- **Characteristic polynomial of $G_2(a, b, c)$ and root separation for $f_1, f_2, f_3$**:
  `g2Poly`, `X_pow_three_mul_charpoly_gammaThreePathTree`, `eval_charpoly_gammaThreePathTree`,
  `q1Poly`, `c1Poly`, `f1Poly`, `f2Poly`, `f3Poly`, `mu12`, `mu14`, `mu32`, `mu34`,
  `mu12_lt_adjSpectralRadius_sq_symm`, `c1Poly_pos_iff_adjSpectralRadius_sq_lt`,
  `c1Poly_neg_iff_lt_adjSpectralRadius_sq`, `f1Poly_pos_iff_adjSpectralRadius_sq_lt`,
  `f1Poly_neg_iff_lt_adjSpectralRadius_sq`.

## Source correspondence

- Lemma 4.1 (`\label{lemform}`, lines 393–402):
  `adjSpectralRadius_gammaThreePathTree_lt_gammaThreeStarTree`.
- Lemma 4.2 (lines 404–490): `gammaThreePathTreeSymmIso`,
  `adjSpectralRadius_gammaThreePathTree_lt_of_unbalanced`, `g2Poly`,
  `eval_charpoly_gammaThreePathTree`, `f1Poly`, `f2Poly`, `f3Poly`, `mu12`, `mu14`, `mu32`,
  `mu34`, and root-separation sign criteria.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2212_01017

open SimpleGraph

/-! ### 1. Spectral-Radius Root-Sign Helpers and Star-Subgraph Bounds -/

section SpectralHelpers

/-- If the real adjacency characteristic polynomial of `H` is negative at `x`, then `x` is
strictly smaller than `H.adjSpectralRadius`. -/
theorem adjSpectralRadius_lt_of_eval_charpoly_neg {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {x : ℝ}
    (hneg : ((H.adjMatrix ℝ).charpoly).eval x < 0) : x < H.adjSpectralRadius := by
  by_contra hle
  push Not at hle
  have hnn : 0 ≤ ((H.adjMatrix ℝ).charpoly).eval x := by
    rw [charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod]
    exact Finset.prod_nonneg fun i _ ↦ by
      simpa [sub_nonneg] using (H.adjEigenvalues_le_adjSpectralRadius i).trans hle
  linarith

/-- For any `x` strictly above `H.adjSpectralRadius`, the real adjacency characteristic polynomial
of `H` evaluates positively at `x`. -/
theorem eval_charpoly_pos_of_adjSpectralRadius_lt {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {x : ℝ} (hlt : H.adjSpectralRadius < x) :
    0 < ((H.adjMatrix ℝ).charpoly).eval x := by
  rw [charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod]
  exact Finset.prod_pos fun i _ ↦ by
    simpa [sub_pos] using (H.adjEigenvalues_le_adjSpectralRadius i).trans_lt hlt

/-- For any nonempty finite graph `H`, `H.adjSpectralRadius` is a root of the real adjacency
characteristic polynomial. -/
theorem eval_charpoly_adjSpectralRadius_eq_zero {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    ((H.adjMatrix ℝ).charpoly).eval H.adjSpectralRadius = 0 := by
  rw [adjSpectralRadius_eq_adjEigenvalues_zero]
  exact H.eval_charpoly_adjMatrix_adjEigenvalues ⟨0, Fintype.card_pos⟩

private def starGraphLeftHom (a b c : ℕ) :
    starGraph (0 : Fin (a + 2)) →g gammaThreePathTree a b c where
  toFun i :=
    if hi0 : i.val = 0 then .inl 0
    else if hi1 : i.val = 1 then .inl 1
    else .inr (.inl ⟨i.val - 2, by have := i.isLt; omega⟩)
  map_rel' := by
    intro u v huv
    rw [starGraph_adj] at huv
    rcases huv with ⟨hne, rfl | rfl⟩
    · have hv0 : v.val ≠ 0 := fun h ↦ hne (Fin.ext h.symm)
      by_cases hv1 : v.val = 1
      · simp [hv1, pathGraph_adj]
      · simp [hv0, hv1]
    · have hu0 : u.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      by_cases hu1 : u.val = 1
      · simp [hu1, pathGraph_adj]
      · simp [hu0, hu1]

private lemma starGraphLeftHom_injective (a b c : ℕ) :
    Function.Injective (starGraphLeftHom a b c) := by
  intro u v huv
  dsimp [starGraphLeftHom] at huv
  by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0
  · exact Fin.ext (by omega)
  · simp only [dite_eq_left hu0, dite_eq_right hv0] at huv
    split_ifs at huv; simp at huv
  · simp only [dite_eq_right hu0, dite_eq_left hv0] at huv
    split_ifs at huv; simp at huv
  · by_cases hu1 : u.val = 1 <;> by_cases hv1 : v.val = 1
    · exact Fin.ext (by omega)
    · simp [hv0, hu1, hv1] at huv
    · simp [hu0, hu1, hv1] at huv
    · simp only [dite_eq_right hu0, dite_eq_right hv0, dite_eq_right hu1, dite_eq_right hv1,
        Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff] at huv
      exact Fin.ext (by omega)

private lemma starGraphLeftHom_not_surjective (a b c : ℕ) :
    ¬ Function.Surjective (starGraphLeftHom a b c) := by
  intro hsurj
  obtain ⟨i, hi⟩ := hsurj (.inl 6)
  dsimp [starGraphLeftHom] at hi
  split_ifs at hi <;> simp at hi

/-- Since `gammaThreePathTree a b c` contains the `(a + 2)`-vertex star centered at `v₁` as a
proper subgraph, its spectral radius strictly exceeds `√(a + 1)`. -/
theorem adjSpectralRadius_gammaThreePathTree_gt_sqrt_left (a b c : ℕ) :
    Real.sqrt ((a : ℝ) + 1) < (gammaThreePathTree a b c).adjSpectralRadius := by
  have hlt := (connected_gammaThreePathTree a b c).adjSpectralRadius_lt_of_hom_injective_of_not_iso
    (starGraphLeftHom a b c) (starGraphLeftHom_injective a b c) fun ⟨hbij, _⟩ ↦
      starGraphLeftHom_not_surjective a b c hbij.2
  rw [adjSpectralRadius_starGraph, Fintype.card_fin] at hlt
  have hcast : ((a + 2 : ℕ) : ℝ) - 1 = (a : ℝ) + 1 := by push_cast; ring
  rwa [hcast] at hlt

/-- Lower bound `(a : ℝ) + 1 < (gammaThreePathTree a b c).adjSpectralRadius ^ 2`. -/
theorem add_one_lt_adjSpectralRadius_sq_gammaThreePathTree (a b c : ℕ) :
    (a : ℝ) + 1 < (gammaThreePathTree a b c).adjSpectralRadius ^ 2 := by
  have hlt := adjSpectralRadius_gammaThreePathTree_gt_sqrt_left a b c
  have hnonneg : 0 ≤ Real.sqrt ((a : ℝ) + 1) := Real.sqrt_nonneg _
  have hsq : Real.sqrt ((a : ℝ) + 1) ^ 2 < (gammaThreePathTree a b c).adjSpectralRadius ^ 2 := by
    nlinarith
  rwa [Real.sq_sqrt (by positivity)] at hsq

end SpectralHelpers

/-! ### 2. $G_1$ vs $G_2$ Perron Edge-Rotation -/

section G1VsG2

private def rotateLeftCenterToStarEquiv {a b c : ℕ} (hb : 1 ≤ b) :
    (Fin 7 ⊕ Fin a ⊕ Fin (b - 1) ⊕ Fin c) ≃ (Fin 6 ⊕ Fin a ⊕ Fin b ⊕ Fin c) where
  toFun := fun
    | .inl 0 => .inl 0
    | .inl 1 => .inl 1
    | .inl 2 => .inl 2
    | .inl 3 => .inl 5
    | .inl 4 => .inr (.inr (.inl ⟨b - 1, by omega⟩))
    | .inl 5 => .inl 3
    | .inl 6 => .inl 4
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr (.inl j)) => .inr (.inr (.inl ⟨j.val, by omega⟩))
    | .inr (.inr (.inr k)) => .inr (.inr (.inr k))
  invFun := fun
    | .inl 0 => .inl 0
    | .inl 1 => .inl 1
    | .inl 2 => .inl 2
    | .inl 3 => .inl 5
    | .inl 4 => .inl 6
    | .inl 5 => .inl 3
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr (.inl j)) =>
      if hj : j.val < b - 1 then .inr (.inr (.inl ⟨j.val, hj⟩)) else .inl 4
    | .inr (.inr (.inr k)) => .inr (.inr (.inr k))
  left_inv x := by
    rcases x with i | (i | (j | k))
    · fin_cases i <;> simp
    · rfl
    · simp [j.isLt]
    · rfl
  right_inv y := by
    rcases y with i | (i | (j | k))
    · fin_cases i <;> rfl
    · rfl
    · by_cases hj : j.val < b - 1
      · simp [hj]
      · have hjeq : j = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        simp [hjeq]
    · rfl

private def rotateLeftCenterIsoStar {a b c : ℕ} (hb : 1 ≤ b) :
    (gammaThreePathTree a (b - 1) c).rotateEdges (.inl 2) (.inl 4) {.inl 5} ≃g
      gammaThreeStarTree a b c where
  toEquiv := rotateLeftCenterToStarEquiv hb
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ix | (ix | (jx | kx)) <;> rcases y with iy | (iy | (jy | ky))
    · fin_cases ix <;> fin_cases iy <;>
        simp [rotateLeftCenterToStarEquiv, rotateEdges_adj, pathGraph_adj, Fin.ext_iff]
    · fin_cases ix <;> simp [rotateLeftCenterToStarEquiv, rotateEdges_adj, pathGraph_adj]
    · fin_cases ix <;> simp [rotateLeftCenterToStarEquiv, rotateEdges_adj, pathGraph_adj]
    · fin_cases ix <;> simp [rotateLeftCenterToStarEquiv, rotateEdges_adj, pathGraph_adj]
    · fin_cases iy <;> simp [rotateLeftCenterToStarEquiv, rotateEdges_adj, pathGraph_adj]
    · simp [rotateLeftCenterToStarEquiv, rotateEdges_adj]
    · simp [rotateLeftCenterToStarEquiv, rotateEdges_adj]
    · simp [rotateLeftCenterToStarEquiv, rotateEdges_adj]
    · fin_cases iy <;> simp [rotateLeftCenterToStarEquiv, rotateEdges_adj, pathGraph_adj]
    · simp [rotateLeftCenterToStarEquiv, rotateEdges_adj]
    · simp [rotateLeftCenterToStarEquiv, rotateEdges_adj]
    · simp [rotateLeftCenterToStarEquiv, rotateEdges_adj]
    · fin_cases iy <;> simp [rotateLeftCenterToStarEquiv, rotateEdges_adj, pathGraph_adj]
    · simp [rotateLeftCenterToStarEquiv, rotateEdges_adj]
    · simp [rotateLeftCenterToStarEquiv, rotateEdges_adj]
    · simp [rotateLeftCenterToStarEquiv, rotateEdges_adj]

private def rotateRightCenterToStarEquiv {a b c : ℕ} (hb : 1 ≤ b) :
    (Fin 7 ⊕ Fin a ⊕ Fin (b - 1) ⊕ Fin c) ≃ (Fin 6 ⊕ Fin a ⊕ Fin b ⊕ Fin c) where
  toFun := fun
    | .inl 0 => .inl 0
    | .inl 1 => .inl 1
    | .inl 2 => .inr (.inr (.inl ⟨b - 1, by omega⟩))
    | .inl 3 => .inl 5
    | .inl 4 => .inl 2
    | .inl 5 => .inl 3
    | .inl 6 => .inl 4
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr (.inl j)) => .inr (.inr (.inl ⟨j.val, by omega⟩))
    | .inr (.inr (.inr k)) => .inr (.inr (.inr k))
  invFun := fun
    | .inl 0 => .inl 0
    | .inl 1 => .inl 1
    | .inl 2 => .inl 4
    | .inl 3 => .inl 5
    | .inl 4 => .inl 6
    | .inl 5 => .inl 3
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr (.inl j)) =>
      if hj : j.val < b - 1 then .inr (.inr (.inl ⟨j.val, hj⟩)) else .inl 2
    | .inr (.inr (.inr k)) => .inr (.inr (.inr k))
  left_inv x := by
    rcases x with i | (i | (j | k))
    · fin_cases i <;> simp
    · rfl
    · simp [j.isLt]
    · rfl
  right_inv y := by
    rcases y with i | (i | (j | k))
    · fin_cases i <;> rfl
    · rfl
    · by_cases hj : j.val < b - 1
      · simp [hj]
      · have hjeq : j = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        simp [hjeq]
    · rfl

private def rotateRightCenterIsoStar {a b c : ℕ} (hb : 1 ≤ b) :
    (gammaThreePathTree a (b - 1) c).rotateEdges (.inl 4) (.inl 2) {.inl 1} ≃g
      gammaThreeStarTree a b c where
  toEquiv := rotateRightCenterToStarEquiv hb
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ix | (ix | (jx | kx)) <;> rcases y with iy | (iy | (jy | ky))
    · fin_cases ix <;> fin_cases iy <;>
        simp [rotateRightCenterToStarEquiv, rotateEdges_adj, pathGraph_adj, Fin.ext_iff]
    · fin_cases ix <;> simp [rotateRightCenterToStarEquiv, rotateEdges_adj, pathGraph_adj]
    · fin_cases ix <;> simp [rotateRightCenterToStarEquiv, rotateEdges_adj, pathGraph_adj]
    · fin_cases ix <;> simp [rotateRightCenterToStarEquiv, rotateEdges_adj, pathGraph_adj]
    · fin_cases iy <;> simp [rotateRightCenterToStarEquiv, rotateEdges_adj, pathGraph_adj]
    · simp [rotateRightCenterToStarEquiv, rotateEdges_adj]
    · simp [rotateRightCenterToStarEquiv, rotateEdges_adj]
    · simp [rotateRightCenterToStarEquiv, rotateEdges_adj]
    · fin_cases iy <;> simp [rotateRightCenterToStarEquiv, rotateEdges_adj, pathGraph_adj]
    · simp [rotateRightCenterToStarEquiv, rotateEdges_adj]
    · simp [rotateRightCenterToStarEquiv, rotateEdges_adj]
    · simp [rotateRightCenterToStarEquiv, rotateEdges_adj]
    · fin_cases iy <;> simp [rotateRightCenterToStarEquiv, rotateEdges_adj, pathGraph_adj]
    · simp [rotateRightCenterToStarEquiv, rotateEdges_adj]
    · simp [rotateRightCenterToStarEquiv, rotateEdges_adj]
    · simp [rotateRightCenterToStarEquiv, rotateEdges_adj]

/-- **Lemma 4.1 spectral elimination (`lemform`)**: for `1 ≤ b`, `G₂(a, b - 1, c)` has strictly
smaller adjacency spectral radius than `G₁(a, b, c)` via Perron-eigenvector edge rotation at
`v₅` and `v₆`. -/
theorem adjSpectralRadius_gammaThreePathTree_lt_gammaThreeStarTree {a b c : ℕ} (hb : 1 ≤ b) :
    (gammaThreePathTree a (b - 1) c).adjSpectralRadius <
      (gammaThreeStarTree a b c).adjSpectralRadius := by
  let G := gammaThreePathTree a (b - 1) c
  obtain ⟨x, hx_pos, _, hx_eig⟩ :=
    (connected_gammaThreePathTree a (b - 1) c).exists_pos_unit_eigenvector_adjSpectralRadius
  rcases le_total (x (.inl 4)) (x (.inl 2)) with hle | hle
  · let _ : DecidableRel (G.rotateEdges (.inl 2) (.inl 4) {.inl 5}).Adj := Classical.decRel _
    have hlt : G.adjSpectralRadius <
        (G.rotateEdges (.inl 2) (.inl 4) {.inl 5}).adjSpectralRadius := by
      refine G.adjSpectralRadius_lt_rotateEdges hx_pos hx_eig hle ?_ ⟨.inl 5, rfl⟩
      rintro w hw
      rw [Set.mem_singleton_iff.mp hw]
      refine ⟨?_, ?_⟩
      · simp [G, mem_neighborSet, pathGraph_adj]
      · simp [G, mem_neighborSet, pathGraph_adj]
    exact hlt.trans_eq (rotateLeftCenterIsoStar hb).adjSpectralRadius_eq
  · let _ : DecidableRel (G.rotateEdges (.inl 4) (.inl 2) {.inl 1}).Adj := Classical.decRel _
    have hlt : G.adjSpectralRadius <
        (G.rotateEdges (.inl 4) (.inl 2) {.inl 1}).adjSpectralRadius := by
      refine G.adjSpectralRadius_lt_rotateEdges hx_pos hx_eig hle ?_ ⟨.inl 1, rfl⟩
      rintro w hw
      rw [Set.mem_singleton_iff.mp hw]
      refine ⟨?_, ?_⟩
      · simp [G, mem_neighborSet, pathGraph_adj]
      · simp [G, mem_neighborSet, pathGraph_adj]
    exact hlt.trans_eq (rotateRightCenterIsoStar hb).adjSpectralRadius_eq

end G1VsG2

/-! ### 3. Symmetry and Lin–Guo Balancing on $G_2(a, b, c)$ -/

section Balancing

/-- Wing-reversal isomorphism `gammaThreePathTree a b c ≃g gammaThreePathTree c b a`. -/
def gammaThreePathTreeSymmIso (a b c : ℕ) :
    gammaThreePathTree a b c ≃g gammaThreePathTree c b a where
  toEquiv :=
    { toFun := fun
        | .inl i => .inl i.rev
        | .inr (.inl x) => .inr (.inr (.inr x))
        | .inr (.inr (.inl y)) => .inr (.inr (.inl y))
        | .inr (.inr (.inr z)) => .inr (.inl z)
      invFun := fun
        | .inl i => .inl i.rev
        | .inr (.inl z) => .inr (.inr (.inr z))
        | .inr (.inr (.inl y)) => .inr (.inr (.inl y))
        | .inr (.inr (.inr x)) => .inr (.inl x)
      left_inv x := by rcases x with i | (_ | (_ | _)) <;> simp [Fin.rev_rev]
      right_inv y := by rcases y with i | (_ | (_ | _)) <;> simp [Fin.rev_rev] }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ix | (_ | (_ | _)) <;> rcases y with iy | (_ | (_ | _))
    · simp only [Equiv.coe_fn_mk, gammaThreePathTree_adj, pathGraph_adj]
      fin_cases ix <;> fin_cases iy <;> decide
    · fin_cases ix <;> simp [Fin.rev]
    · fin_cases ix <;> simp [Fin.rev]
    · fin_cases ix <;> simp [Fin.rev]
    · fin_cases iy <;> simp [Fin.rev]
    · simp
    · simp
    · simp
    · fin_cases iy <;> simp [Fin.rev]
    · simp
    · simp
    · simp
    · fin_cases iy <;> simp [Fin.rev]
    · simp
    · simp
    · simp

/-- Symmetry of the adjacency spectral radius of `gammaThreePathTree a b c` under swapping
`a` and `c`. -/
theorem adjSpectralRadius_gammaThreePathTree_comm (a b c : ℕ) :
    (gammaThreePathTree a b c).adjSpectralRadius =
      (gammaThreePathTree c b a).adjSpectralRadius :=
  (gammaThreePathTreeSymmIso a b c).adjSpectralRadius_eq

/-- Lower bound `(c : ℝ) + 1 < (gammaThreePathTree a b c).adjSpectralRadius ^ 2`. -/
theorem add_one_lt_adjSpectralRadius_sq_gammaThreePathTree_right (a b c : ℕ) :
    (c : ℝ) + 1 < (gammaThreePathTree a b c).adjSpectralRadius ^ 2 := by
  rw [adjSpectralRadius_gammaThreePathTree_comm]
  exact add_one_lt_adjSpectralRadius_sq_gammaThreePathTree c b a

private lemma connected_pathGraph_seven_attachLeaves (b : ℕ) :
    ((pathGraph 7).attachPendantLeaves 3 b).Connected :=
  (connected_pathGraph.mpr (by decide : 7 ≠ 0)).attachPendantLeaves 3 b

/-- Lin–Guo wing balancing on `gammaThreePathTree`: for `1 ≤ c ≤ a`, shifting one pendant leaf
from `v₃` to `v₁` strictly increases the adjacency spectral radius. -/
theorem adjSpectralRadius_gammaThreePathTree_lt_of_unbalanced {a b c : ℕ} (hc : 1 ≤ c)
    (hca : c ≤ a) :
    (gammaThreePathTree a b c).adjSpectralRadius <
      (gammaThreePathTree (a + 1) b (c - 1)).adjSpectralRadius := by
  rw [(gammaThreePathTreeIsoAttachTwoLeaves a b c).adjSpectralRadius_eq,
    (gammaThreePathTreeIsoAttachTwoLeaves (a + 1) b (c - 1)).adjSpectralRadius_eq]
  exact (connected_pathGraph_seven_attachLeaves b).adjSpectralRadius_attachTwoLeaves_lt
    (by simp : (.inl 0 : Fin 7 ⊕ Fin b) ≠ .inl 6)
    ⟨pathGraphSevenAttachLeavesDeleteInlZeroIsoDeleteInlSix b⟩ hc hca

/-- Iterated Lin–Guo minimality on `gammaThreePathTree`: for `a + c = s`, `(s / 2, (s + 1) / 2)`
minimizes the adjacency spectral radius among all `(a, c)` with `a + c = s`. -/
theorem adjSpectralRadius_gammaThreePathTree_balanced_le {a b c s : ℕ} (hac : a + c = s) :
    (gammaThreePathTree (s / 2) b ((s + 1) / 2)).adjSpectralRadius ≤
      (gammaThreePathTree a b c).adjSpectralRadius := by
  rw [(gammaThreePathTreeIsoAttachTwoLeaves (s / 2) b ((s + 1) / 2)).adjSpectralRadius_eq,
    (gammaThreePathTreeIsoAttachTwoLeaves a b c).adjSpectralRadius_eq]
  exact (connected_pathGraph_seven_attachLeaves b).adjSpectralRadius_attachTwoLeaves_balanced_le
    (by simp : (.inl 0 : Fin 7 ⊕ Fin b) ≠ .inl 6)
    ⟨pathGraphSevenAttachLeavesDeleteInlZeroIsoDeleteInlSix b⟩ hac

/-- Strict iterated Lin–Guo minimality on `gammaThreePathTree`: whenever `a + c = s` and
`{a, c} ≠ {s / 2, (s + 1) / 2}`, balancing `a` and `c` strictly decreases the spectral radius. -/
theorem adjSpectralRadius_gammaThreePathTree_balanced_lt {a b c s : ℕ} (hac : a + c = s)
    (hne : ¬ ((a = s / 2 ∧ c = (s + 1) / 2) ∨ (a = (s + 1) / 2 ∧ c = s / 2))) :
    (gammaThreePathTree (s / 2) b ((s + 1) / 2)).adjSpectralRadius <
      (gammaThreePathTree a b c).adjSpectralRadius := by
  rw [(gammaThreePathTreeIsoAttachTwoLeaves (s / 2) b ((s + 1) / 2)).adjSpectralRadius_eq,
    (gammaThreePathTreeIsoAttachTwoLeaves a b c).adjSpectralRadius_eq]
  exact (connected_pathGraph_seven_attachLeaves b).adjSpectralRadius_attachTwoLeaves_balanced_lt
    (by simp : (.inl 0 : Fin 7 ⊕ Fin b) ≠ .inl 6)
    ⟨pathGraphSevenAttachLeavesDeleteInlZeroIsoDeleteInlSix b⟩ hac hne

end Balancing

/-! ### 4. Characteristic Polynomial of $G_2(a, b, c)$ via Double Bridge Join -/

section G2Charpoly

/-- Reduced degree-`5` polynomial `g₂(a, b, c, μ)` governing `χ(G₂(a, b, c), λ)` via
`λ^3 χ(G₂(a, b, c), λ) = λ^(a + b + c) g₂(a, b, c, λ^2)`. -/
@[expose] def g2Poly (a b c μ : ℝ) : ℝ :=
  μ ^ 2 * (μ - (a + 1)) * (μ - (b + 2)) * (μ - (c + 1))
    - μ * (μ - (a + 1)) * (μ - (b + 1)) * (μ - c)
    - μ * (μ - a) * (μ - (b + 1)) * (μ - (c + 1))
    + (μ - a) * (μ - b) * (μ - c)

/-- Definitional expansion of `g2Poly`. -/
theorem g2Poly_def (a b c μ : ℝ) :
    g2Poly a b c μ =
      μ ^ 2 * (μ - (a + 1)) * (μ - (b + 2)) * (μ - (c + 1))
        - μ * (μ - (a + 1)) * (μ - (b + 1)) * (μ - c)
        - μ * (μ - a) * (μ - (b + 1)) * (μ - (c + 1))
        + (μ - a) * (μ - b) * (μ - c) := rfl

/-- Evaluation simplification for `g2Poly`. -/
@[simp, grind =]
theorem g2Poly_apply (a b c μ : ℝ) :
    g2Poly a b c μ =
      μ ^ 2 * (μ - (a + 1)) * (μ - (b + 2)) * (μ - (c + 1))
        - μ * (μ - (a + 1)) * (μ - (b + 1)) * (μ - c)
        - μ * (μ - a) * (μ - (b + 1)) * (μ - (c + 1))
        + (μ - a) * (μ - b) * (μ - c) := rfl

private lemma X_mul_charpoly_adjMatrix_starGraph (k : ℕ) (R : Type*) [CommRing R] :
    Polynomial.X * ((starGraph (0 : Fin (k + 1))).adjMatrix R).charpoly =
      Polynomial.X ^ k * (Polynomial.X ^ 2 - Polynomial.C (k : R)) := by
  cases k with
  | zero =>
    let _ : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun x ↦ Fin.ext (Nat.lt_one_iff.mp x.isLt)⟩
    rw [charpoly_adjMatrix_of_unique]
    simp only [Nat.cast_zero, map_zero, sub_zero, pow_zero, one_mul]
    ring
  | succ m =>
    rw [charpoly_adjMatrix_starGraph (0 : Fin (m + 2)) R (by rw [Fintype.card_fin]; omega),
      Fintype.card_fin]
    have h1 : m + 2 - 2 = m := by omega
    have h2 : m + 2 - 1 = m + 1 := by omega
    rw [h1, h2, Nat.cast_succ, ← mul_assoc, mul_comm Polynomial.X (Polynomial.X ^ m), ← pow_succ]

private def starGraphDeleteIso (m : ℕ) (v : Fin (m + 2)) (hv : v.val ≠ 0) :
    (starGraph (0 : Fin (m + 2))).induce {w | w ≠ v} ≃g starGraph (0 : Fin (m + 1)) where
  toEquiv :=
    { toFun := fun ⟨i, hi⟩ ↦
        if hiv : i.val < v.val then ⟨i.val, by have := v.isLt; omega⟩
        else ⟨i.val - 1, by
          have hlt := i.isLt
          have hne : i.val ≠ v.val := fun h ↦ hi (Fin.ext h)
          omega⟩
      invFun := fun j ↦
        if hjv : j.val < v.val then
          ⟨⟨j.val, by omega⟩, fun h ↦ by
            have := congrArg Fin.val h
            dsimp at this; omega⟩
        else
          ⟨⟨j.val + 1, by omega⟩, fun h ↦ by
            have := congrArg Fin.val h
            dsimp at this; omega⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        have hne : i.val ≠ v.val := fun h ↦ hi (Fin.ext h)
        by_cases hiv : i.val < v.val
        · simp only [dite_eq_left hiv]
        · have hnot : ¬ (i.val - 1 < v.val) := by omega
          simp only [dite_eq_right hiv, dite_eq_right hnot]
          exact Subtype.ext (Fin.ext (by change i.val - 1 + 1 = i.val; omega))
      right_inv := fun j ↦ by
        by_cases hjv : j.val < v.val
        · simp only [dite_eq_left hjv]
        · have hnot : ¬ (j.val + 1 < v.val) := by omega
          simp only [dite_eq_right hjv, dite_eq_right hnot]
          exact Fin.ext (by change j.val + 1 - 1 = j.val; omega) }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨ix, hix⟩; rcases y with ⟨iy, hiy⟩
    have hixv : ix.val ≠ v.val := fun h ↦ hix (Fin.ext h)
    have hiyv : iy.val ≠ v.val := fun h ↦ hiy (Fin.ext h)
    simp only [Equiv.coe_fn_mk, comap_adj, Function.Embedding.coe_subtype, starGraph_adj]
    by_cases hx : ix.val < v.val <;> by_cases hy : iy.val < v.val
    · simp only [dite_eq_left hx, dite_eq_left hy, ne_eq, Fin.ext_iff, Fin.val_zero]
    · simp only [dite_eq_left hx, dite_eq_right hy, ne_eq, Fin.ext_iff, Fin.val_zero]
      omega
    · simp only [dite_eq_right hx, dite_eq_left hy, ne_eq, Fin.ext_iff, Fin.val_zero]
      omega
    · simp only [dite_eq_right hx, dite_eq_right hy, ne_eq, Fin.ext_iff, Fin.val_zero]
      omega

private abbrev midRightGraph (b c : ℕ) :=
  bridgeJoin (starGraph (0 : Fin (b + 3))) (starGraph (0 : Fin (c + 2))) 2 1

private abbrev pathTreeBridgeGraph (a b c : ℕ) :=
  bridgeJoin (starGraph (0 : Fin (a + 2))) (midRightGraph b c) 1 (.inl 1)

private lemma starGraphDeleteIso_one_two (b : ℕ) (h1 : (1 : Fin (b + 3)).val ≠ 0)
    (h2 : (2 : Fin (b + 3)) ≠ 1) :
    starGraphDeleteIso (b + 1) 1 h1 ⟨2, h2⟩ = 1 := by
  have hv1 : (1 : Fin (b + 3)).val = 1 := by
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hv2 : (2 : Fin (b + 3)).val = 2 := by
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hv1' : (1 : Fin (b + 2)).val = 1 := by
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]
  apply Fin.ext
  change (if (2 : Fin (b + 3)).val < (1 : Fin (b + 3)).val then (2 : Fin (b + 3)).val
    else (2 : Fin (b + 3)).val - 1) = (1 : Fin (b + 2)).val
  rw [hv1, hv2, hv1']
  simp

private def midRightDeleteOneIso (b c : ℕ) :
    (midRightGraph b c).induce {w | w ≠ (.inl 1 : Fin (b + 3) ⊕ Fin (c + 2))} ≃g
      bridgeJoin (starGraph (0 : Fin (b + 2))) (starGraph (0 : Fin (c + 2))) 1 1 :=
  have h1 : (1 : Fin (b + 3)).val ≠ 0 := by
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : (2 : Fin (b + 3)) ≠ 1 := Fin.ne_of_val_ne (by
    rw [Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega)
  { toEquiv :=
      { toFun := fun ⟨w, hw⟩ ↦ match w with
          | .inl i => .inl (starGraphDeleteIso (b + 1) 1 h1 ⟨i, fun h ↦ hw (congrArg Sum.inl h)⟩)
          | .inr j => .inr j
        invFun := fun
          | .inl i =>
            let p := (starGraphDeleteIso (b + 1) 1 h1).symm i
            ⟨.inl p.1, fun h ↦ p.2 (Sum.inl.inj h)⟩
          | .inr j => ⟨.inr j, Sum.inr_ne_inl⟩
        left_inv := fun ⟨w, hw⟩ ↦ by
          rcases w with i | j
          · apply Subtype.ext; dsimp only; exact congrArg (fun z ↦ Sum.inl z.1)
              ((starGraphDeleteIso (b + 1) 1 h1).left_inv ⟨i, fun h ↦ hw (congrArg Sum.inl h)⟩)
          · rfl
        right_inv := fun
          | .inl i => congrArg Sum.inl ((starGraphDeleteIso (b + 1) 1 h1).right_inv i)
          | .inr j => rfl }
    map_rel_iff' := fun {x y} ↦ by
      rcases x with ⟨ix | jx, hx⟩ <;> rcases y with ⟨iy | jy, hy⟩
      · simp only [Equiv.coe_fn_mk, comap_adj, Function.Embedding.coe_subtype,
          bridgeJoin_adj_inl_inl]
        exact (starGraphDeleteIso (b + 1) 1 h1).map_rel_iff
      · have heq : (starGraphDeleteIso (b + 1) 1 h1
            ⟨ix, fun h ↦ hx (congrArg Sum.inl h)⟩ = 1) ↔ ix = 2 := by
          have himg := starGraphDeleteIso_one_two b h1 h2
          constructor
          · intro h
            exact congrArg Subtype.val ((starGraphDeleteIso (b + 1) 1 h1).injective
              (h.trans himg.symm))
          · rintro rfl; exact himg
        simp only [Equiv.coe_fn_mk, comap_adj, Function.Embedding.coe_subtype,
          bridgeJoin_adj_inl_inr, heq]
      · have heq : (starGraphDeleteIso (b + 1) 1 h1
            ⟨iy, fun h ↦ hy (congrArg Sum.inl h)⟩ = 1) ↔ iy = 2 := by
          have himg := starGraphDeleteIso_one_two b h1 h2
          constructor
          · intro h
            exact congrArg Subtype.val ((starGraphDeleteIso (b + 1) 1 h1).injective
              (h.trans himg.symm))
          · rintro rfl; exact himg
        simp only [Equiv.coe_fn_mk, comap_adj, Function.Embedding.coe_subtype,
          bridgeJoin_adj_inr_inl, heq]
      · simp }

private def gammaThreePathTreeIsoBridge (a b c : ℕ) :
    gammaThreePathTree a b c ≃g pathTreeBridgeGraph a b c where
  toEquiv :=
    { toFun := fun
        | .inl 0 => .inl 0
        | .inl 1 => .inl 1
        | .inl 2 => .inr (.inl 1)
        | .inl 3 => .inr (.inl 0)
        | .inl 4 => .inr (.inl 2)
        | .inl 5 => .inr (.inr 1)
        | .inl 6 => .inr (.inr 0)
        | .inr (.inl i) => .inl ⟨i.val + 2, by omega⟩
        | .inr (.inr (.inl j)) => .inr (.inl ⟨j.val + 3, by omega⟩)
        | .inr (.inr (.inr k)) => .inr (.inr ⟨k.val + 2, by omega⟩)
      invFun := fun
        | .inl 0 => .inl 0
        | .inl 1 => .inl 1
        | .inl ⟨i + 2, hi⟩ => .inr (.inl ⟨i, by omega⟩)
        | .inr (.inl 0) => .inl 3
        | .inr (.inl 1) => .inl 2
        | .inr (.inl 2) => .inl 4
        | .inr (.inl ⟨j + 3, hj⟩) => .inr (.inr (.inl ⟨j, by omega⟩))
        | .inr (.inr 0) => .inl 6
        | .inr (.inr 1) => .inl 5
        | .inr (.inr ⟨k + 2, hk⟩) => .inr (.inr (.inr ⟨k, by omega⟩))
      left_inv := fun x ↦ by
        rcases x with i | (i | (j | k))
        · fin_cases i <;> rfl
        · simp
        · simp
        · simp
      right_inv := fun y ↦ by
        rcases y with i | (j | k)
        · rcases i with ⟨_ | _ | iv, hi⟩ <;> simp
        · rcases j with ⟨_ | _ | _ | jv, hj⟩ <;> simp [Fin.ext_iff]
        · rcases k with ⟨_ | _ | kv, hk⟩ <;> simp }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ix | (ix | (jx | kx)) <;> rcases y with iy | (iy | (jy | ky))
    · fin_cases ix <;> fin_cases iy <;>
        simp [pathGraph_adj, starGraph_adj, Fin.ext_iff,
          Nat.mod_eq_of_lt (by omega : 2 < b + 3)]
    · fin_cases ix <;> simp [starGraph_adj, Fin.ext_iff,
        Nat.mod_eq_of_lt (by omega : 2 < b + 3)]
    · fin_cases ix <;> simp [starGraph_adj, Fin.ext_iff,
        Nat.mod_eq_of_lt (by omega : 2 < b + 3)]
    · fin_cases ix <;> simp [starGraph_adj, Fin.ext_iff,
        Nat.mod_eq_of_lt (by omega : 2 < b + 3)]
    · fin_cases iy <;> simp [starGraph_adj, Fin.ext_iff,
        Nat.mod_eq_of_lt (by omega : 2 < b + 3)]
    · simp [starGraph_adj, Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · fin_cases iy <;> simp [starGraph_adj, Fin.ext_iff,
        Nat.mod_eq_of_lt (by omega : 2 < b + 3)]
    · simp [Fin.ext_iff]
    · simp [starGraph_adj, Fin.ext_iff]
    · simp [Fin.ext_iff]
    · fin_cases iy <;> simp [starGraph_adj, Fin.ext_iff,
        Nat.mod_eq_of_lt (by omega : 2 < b + 3)]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp [starGraph_adj, Fin.ext_iff]

/-- Exact characteristic polynomial identity for `gammaThreePathTree a b c` over any
commutative ring `R`, holding for all `a b c : ℕ`. -/
theorem X_pow_three_mul_charpoly_gammaThreePathTree (a b c : ℕ) (R : Type*) [CommRing R] :
    Polynomial.X ^ 3 * ((gammaThreePathTree a b c).adjMatrix R).charpoly =
      Polynomial.X ^ (a + b + c) *
        (Polynomial.X ^ 4 * (Polynomial.X ^ 2 - Polynomial.C ((a + 1 : ℕ) : R)) *
            (Polynomial.X ^ 2 - Polynomial.C ((b + 2 : ℕ) : R)) *
            (Polynomial.X ^ 2 - Polynomial.C ((c + 1 : ℕ) : R)) -
          Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.C ((a + 1 : ℕ) : R)) *
            (Polynomial.X ^ 2 - Polynomial.C ((b + 1 : ℕ) : R)) *
            (Polynomial.X ^ 2 - Polynomial.C (c : R)) -
          Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.C (a : R)) *
            (Polynomial.X ^ 2 - Polynomial.C ((b + 1 : ℕ) : R)) *
            (Polynomial.X ^ 2 - Polynomial.C ((c + 1 : ℕ) : R)) +
          (Polynomial.X ^ 2 - Polynomial.C (a : R)) *
            (Polynomial.X ^ 2 - Polynomial.C (b : R)) *
            (Polynomial.X ^ 2 - Polynomial.C (c : R))) := by
  classical
  let S : ℕ → R[X] := fun k ↦ ((starGraph (0 : Fin (k + 1))).adjMatrix R).charpoly
  have hS : ∀ k : ℕ, Polynomial.X * S k =
      Polynomial.X ^ k * (Polynomial.X ^ 2 - Polynomial.C (k : R)) :=
    fun k ↦ X_mul_charpoly_adjMatrix_starGraph k R
  have hb2 : (2 : Fin (b + 3)).val ≠ 0 := by
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]; omega
  have ha1 : (1 : Fin (a + 2)).val ≠ 0 := by
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]; omega
  have hb1' : (1 : Fin (b + 2)).val ≠ 0 := by
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]; omega
  have hc1 : (1 : Fin (c + 2)).val ≠ 0 := by
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]; omega
  have hmid : ((midRightGraph b c).adjMatrix R).charpoly =
      S (b + 2) * S (c + 1) - S (b + 1) * S c := by
    rw [charpoly_adjMatrix_bridgeJoin, (starGraphDeleteIso (b + 1) 2 hb2).charpoly_adjMatrix_eq R,
      (starGraphDeleteIso c 1 hc1).charpoly_adjMatrix_eq R]
  have hmid_del : (((midRightGraph b c).induce {w | w ≠ .inl 1}).adjMatrix R).charpoly =
      S (b + 1) * S (c + 1) - S b * S c := by
    rw [(midRightDeleteOneIso b c).charpoly_adjMatrix_eq R, charpoly_adjMatrix_bridgeJoin,
      (starGraphDeleteIso b 1 hb1').charpoly_adjMatrix_eq R,
      (starGraphDeleteIso c 1 hc1).charpoly_adjMatrix_eq R]
  have hG : ((gammaThreePathTree a b c).adjMatrix R).charpoly =
      S (a + 1) * (S (b + 2) * S (c + 1) - S (b + 1) * S c) -
        S a * (S (b + 1) * S (c + 1) - S b * S c) := by
    rw [(gammaThreePathTreeIsoBridge a b c).charpoly_adjMatrix_eq R,
      charpoly_adjMatrix_bridgeJoin, (starGraphDeleteIso a 1 ha1).charpoly_adjMatrix_eq R,
      hmid, hmid_del]
  rw [hG]
  have hterm1 : Polynomial.X ^ 3 * (S (a + 1) * S (b + 2) * S (c + 1)) =
      (Polynomial.X * S (a + 1)) * (Polynomial.X * S (b + 2)) * (Polynomial.X * S (c + 1)) := by
    ring
  have hterm2 : Polynomial.X ^ 3 * (S (a + 1) * S (b + 1) * S c) =
      (Polynomial.X * S (a + 1)) * (Polynomial.X * S (b + 1)) * (Polynomial.X * S c) := by ring
  have hterm3 : Polynomial.X ^ 3 * (S a * S (b + 1) * S (c + 1)) =
      (Polynomial.X * S a) * (Polynomial.X * S (b + 1)) * (Polynomial.X * S (c + 1)) := by ring
  have hterm4 : Polynomial.X ^ 3 * (S a * S b * S c) =
      (Polynomial.X * S a) * (Polynomial.X * S b) * (Polynomial.X * S c) := by ring
  have hexp :
      Polynomial.X ^ 3 *
          (S (a + 1) * (S (b + 2) * S (c + 1) - S (b + 1) * S c) -
            S a * (S (b + 1) * S (c + 1) - S b * S c)) =
        Polynomial.X ^ 3 * (S (a + 1) * S (b + 2) * S (c + 1)) -
          Polynomial.X ^ 3 * (S (a + 1) * S (b + 1) * S c) -
          Polynomial.X ^ 3 * (S a * S (b + 1) * S (c + 1)) +
          Polynomial.X ^ 3 * (S a * S b * S c) := by ring
  rw [hexp, hterm1, hterm2, hterm3, hterm4, hS (a + 1), hS (b + 2), hS (c + 1), hS (b + 1),
    hS c, hS a, hS b]
  simp only [pow_add, pow_one, pow_two]
  ring

/-- Evaluation identity relating the real characteristic polynomial of `gammaThreePathTree a b c`
at `x` to `g2Poly a b c (x ^ 2)`. -/
theorem eval_charpoly_gammaThreePathTree (a b c : ℕ) (x : ℝ) :
    x ^ 3 * ((gammaThreePathTree a b c).adjMatrix ℝ).charpoly.eval x =
      x ^ (a + b + c) * g2Poly a b c (x ^ 2) := by
  have h := congrArg (Polynomial.eval x) (X_pow_three_mul_charpoly_gammaThreePathTree a b c ℝ)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_C] at h
  push_cast at h
  rw [h, g2Poly_apply]
  ring

/-- `g2Poly a b c` vanishes at `(gammaThreePathTree a b c).adjSpectralRadius ^ 2`. -/
theorem g2Poly_adjSpectralRadius_sq_eq_zero (a b c : ℕ) :
    g2Poly a b c ((gammaThreePathTree a b c).adjSpectralRadius ^ 2) = 0 := by
  let G := gammaThreePathTree a b c
  have hpos : 0 < G.adjSpectralRadius := by
    have hsq := add_one_lt_adjSpectralRadius_sq_gammaThreePathTree a b c
    nlinarith [G.adjSpectralRadius_nonneg]
  have hev := eval_charpoly_gammaThreePathTree a b c G.adjSpectralRadius
  rw [eval_charpoly_adjSpectralRadius_eq_zero, mul_zero] at hev
  exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hpos.ne')

/-- If `0 < μ` and `g2Poly a b c μ < 0`, then
`μ < (gammaThreePathTree a b c).adjSpectralRadius ^ 2`. -/
theorem adjSpectralRadius_sq_gt_of_g2Poly_neg {a b c : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (hneg : g2Poly a b c μ < 0) :
    μ < (gammaThreePathTree a b c).adjSpectralRadius ^ 2 := by
  let x := Real.sqrt μ
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hμ
  have hx_sq : x ^ 2 = μ := Real.sq_sqrt hμ.le
  have hev := eval_charpoly_gammaThreePathTree a b c x
  rw [hx_sq] at hev
  have hrhs_neg : x ^ (a + b + c) * g2Poly a b c μ < 0 :=
    mul_neg_of_pos_of_neg (pow_pos hx_pos _) hneg
  have hchar_neg : ((gammaThreePathTree a b c).adjMatrix ℝ).charpoly.eval x < 0 := by
    nlinarith [pow_pos hx_pos 3]
  have hlt := adjSpectralRadius_lt_of_eval_charpoly_neg hchar_neg
  have hsq : x ^ 2 < (gammaThreePathTree a b c).adjSpectralRadius ^ 2 := by nlinarith
  rwa [hx_sq] at hsq

/-- If `(gammaThreePathTree a b c).adjSpectralRadius ^ 2 < μ`, then `0 < g2Poly a b c μ`. -/
theorem g2Poly_pos_of_adjSpectralRadius_sq_lt {a b c : ℕ} {μ : ℝ}
    (hlt : (gammaThreePathTree a b c).adjSpectralRadius ^ 2 < μ) :
    0 < g2Poly a b c μ := by
  have hρ_nn : 0 ≤ (gammaThreePathTree a b c).adjSpectralRadius :=
    (gammaThreePathTree a b c).adjSpectralRadius_nonneg
  have hμ_pos : 0 < μ := lt_of_le_of_lt (sq_nonneg _) hlt
  let x := Real.sqrt μ
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hμ_pos
  have hx_sq : x ^ 2 = μ := Real.sq_sqrt hμ_pos.le
  have hρ_lt : (gammaThreePathTree a b c).adjSpectralRadius < x := by
    rw [← Real.sqrt_sq hρ_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hchar_pos : 0 < ((gammaThreePathTree a b c).adjMatrix ℝ).charpoly.eval x :=
    eval_charpoly_pos_of_adjSpectralRadius_lt hρ_lt
  have hev := eval_charpoly_gammaThreePathTree a b c x
  rw [hx_sq] at hev
  have hlhs_pos : 0 < x ^ 3 * ((gammaThreePathTree a b c).adjMatrix ℝ).charpoly.eval x :=
    mul_pos (pow_pos hx_pos 3) hchar_pos
  nlinarith [pow_pos hx_pos (a + b + c)]

end G2Charpoly

/-! ### 5. Factorizations of $f_1, f_2, f_3$, Root Separation, and Sign Criteria -/

section RootSeparation

/-- Quadratic factor `q₁(a, μ) = μ² - (a + 2) μ + a` of `f₁(μ, n)`. -/
@[expose] def q1Poly (a μ : ℝ) : ℝ := μ ^ 2 - (a + 2) * μ + a

/-- Cubic factor `c₁(a, n, μ)` of `f₁(μ, n) = q₁(a, μ) · c₁(a, n, μ)`. -/
@[expose] def c1Poly (a n μ : ℝ) : ℝ :=
  μ ^ 3 + (a - n + 3) * μ ^ 2 + (2 * n - 8 * a + a * n - 2 * a ^ 2 - 12) * μ +
    (7 * a - a * n + 2 * a ^ 2)

/-- Reduced polynomial `f₁(μ, n)` for `G₂(a, n - 2a - 7, a)`. -/
@[expose] def f1Poly (a n μ : ℝ) : ℝ := q1Poly a μ * c1Poly a n μ

/-- Reduced polynomial `f₂(μ, n)` for `G₂(a, n - 2a - 6, a - 1)`. -/
@[expose] def f2Poly (a n μ : ℝ) : ℝ :=
  μ ^ 5 + (1 - n) * μ ^ 4 + (3 * n - 9 * a + 2 * a * n - 3 * a ^ 2 - 13) * μ ^ 3 +
    (24 * a - n - 5 * a * n - a ^ 2 * n + 12 * a ^ 2 + 2 * a ^ 3 + 8) * μ ^ 2 +
    (2 * a * n - 2 * n - 9 * a + 2 * a ^ 2 * n - 13 * a ^ 2 - 4 * a ^ 3 + 11) * μ +
    (a * n - 6 * a - a ^ 2 * n + 4 * a ^ 2 + 2 * a ^ 3)

/-- Reduced polynomial `f₃(μ, n)` for `G₂(a - 1, n - 2a - 5, a - 1)`. -/
@[expose] def f3Poly (a n μ : ℝ) : ℝ := f1Poly (a - 1) n μ

/-- Larger root `μ_{1,2} = (a + 2 + √(a² + 4)) / 2` of `q₁(a, μ)`. -/
@[expose] noncomputable def mu12 (a : ℝ) : ℝ := (a + 2 + Real.sqrt (a ^ 2 + 4)) / 2

/-- Smaller root `μ_{1,4} = (a + 2 - √(a² + 4)) / 2` of `q₁(a, μ)`. -/
@[expose] noncomputable def mu14 (a : ℝ) : ℝ := (a + 2 - Real.sqrt (a ^ 2 + 4)) / 2

/-- Larger quadratic root `μ_{3,2} = μ_{1,2}(a - 1)` of `f₃(μ, n)`. -/
@[expose] noncomputable def mu32 (a : ℝ) : ℝ := mu12 (a - 1)

/-- Smaller quadratic root `μ_{3,4} = μ_{1,4}(a - 1)` of `f₃(μ, n)`. -/
@[expose] noncomputable def mu34 (a : ℝ) : ℝ := mu14 (a - 1)

theorem q1Poly_def (a μ : ℝ) : q1Poly a μ = μ ^ 2 - (a + 2) * μ + a := rfl
@[simp, grind =] theorem q1Poly_apply (a μ : ℝ) :
    q1Poly a μ = μ ^ 2 - (a + 2) * μ + a := rfl

theorem c1Poly_def (a n μ : ℝ) :
    c1Poly a n μ =
      μ ^ 3 + (a - n + 3) * μ ^ 2 + (2 * n - 8 * a + a * n - 2 * a ^ 2 - 12) * μ +
        (7 * a - a * n + 2 * a ^ 2) := rfl
@[simp, grind =] theorem c1Poly_apply (a n μ : ℝ) :
    c1Poly a n μ =
      μ ^ 3 + (a - n + 3) * μ ^ 2 + (2 * n - 8 * a + a * n - 2 * a ^ 2 - 12) * μ +
        (7 * a - a * n + 2 * a ^ 2) := rfl

theorem f1Poly_def (a n μ : ℝ) : f1Poly a n μ = q1Poly a μ * c1Poly a n μ := rfl
@[simp, grind =] theorem f1Poly_apply (a n μ : ℝ) :
    f1Poly a n μ = q1Poly a μ * c1Poly a n μ := rfl

theorem f2Poly_def (a n μ : ℝ) :
    f2Poly a n μ =
      μ ^ 5 + (1 - n) * μ ^ 4 + (3 * n - 9 * a + 2 * a * n - 3 * a ^ 2 - 13) * μ ^ 3 +
        (24 * a - n - 5 * a * n - a ^ 2 * n + 12 * a ^ 2 + 2 * a ^ 3 + 8) * μ ^ 2 +
        (2 * a * n - 2 * n - 9 * a + 2 * a ^ 2 * n - 13 * a ^ 2 - 4 * a ^ 3 + 11) * μ +
        (a * n - 6 * a - a ^ 2 * n + 4 * a ^ 2 + 2 * a ^ 3) := rfl

theorem f3Poly_def (a n μ : ℝ) : f3Poly a n μ = f1Poly (a - 1) n μ := rfl
@[simp, grind =] theorem f3Poly_apply (a n μ : ℝ) :
    f3Poly a n μ = f1Poly (a - 1) n μ := rfl

theorem mu12_def (a : ℝ) : mu12 a = (a + 2 + Real.sqrt (a ^ 2 + 4)) / 2 := rfl
theorem mu14_def (a : ℝ) : mu14 a = (a + 2 - Real.sqrt (a ^ 2 + 4)) / 2 := rfl
theorem mu32_def (a : ℝ) : mu32 a = mu12 (a - 1) := rfl
theorem mu34_def (a : ℝ) : mu34 a = mu14 (a - 1) := rfl

theorem g2Poly_symm_eq_f1Poly {a b n : ℕ} (hn : 2 * a + b + 7 = n) (μ : ℝ) :
    g2Poly a b a μ = f1Poly a n μ := by
  have hbn : (b : ℝ) = (n : ℝ) - 2 * (a : ℝ) - 7 := by
    have : (2 * a + b + 7 : ℝ) = (n : ℝ) := by exact_mod_cast hn
    linarith
  simp only [g2Poly_apply, f1Poly_apply, q1Poly_apply, c1Poly_apply, hbn]
  ring

theorem g2Poly_unbalanced_eq_f2Poly {a b n : ℕ} (ha : 1 ≤ a) (hn : 2 * a + b + 6 = n) (μ : ℝ) :
    g2Poly a b (a - 1 : ℕ) μ = f2Poly a n μ := by
  have hbn : (b : ℝ) = (n : ℝ) - 2 * (a : ℝ) - 6 := by
    have : (2 * a + b + 6 : ℝ) = (n : ℝ) := by exact_mod_cast hn
    linarith
  have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha, Nat.cast_one]
  simp only [g2Poly_apply, f2Poly_def, hbn, ha1]
  ring

theorem g2Poly_prev_symm_eq_f3Poly {a b n : ℕ} (ha : 1 ≤ a) (hn : 2 * a + b + 5 = n) (μ : ℝ) :
    g2Poly (a - 1 : ℕ) b (a - 1 : ℕ) μ = f3Poly a n μ := by
  have hbn : (b : ℝ) = (n : ℝ) - 2 * (a : ℝ) - 5 := by
    have : (2 * a + b + 5 : ℝ) = (n : ℝ) := by exact_mod_cast hn
    linarith
  have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha, Nat.cast_one]
  simp only [g2Poly_apply, f3Poly_apply, f1Poly_apply, q1Poly_apply, c1Poly_apply, hbn, ha1]
  ring

theorem q1Poly_eq_mul_roots (a μ : ℝ) :
    q1Poly a μ = (μ - mu14 a) * (μ - mu12 a) := by
  simp only [q1Poly_apply, mu14, mu12]
  have hsq : Real.sqrt (a ^ 2 + 4) ^ 2 = a ^ 2 + 4 := Real.sq_sqrt (by positivity)
  linear_combination (1 / 4 : ℝ) * hsq

theorem add_one_lt_mu12 {a : ℝ} (ha : 0 ≤ a) : a + 1 < mu12 a := by
  have hlt : a < Real.sqrt (a ^ 2 + 4) := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith
  simp only [mu12]
  linarith

theorem mu14_lt_one {a : ℝ} (ha : 0 ≤ a) : mu14 a < 1 := by
  have hlt : a < Real.sqrt (a ^ 2 + 4) := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith
  simp only [mu14]
  linarith

theorem q1Poly_pos_of_mu12_lt {a μ : ℝ} (ha : 0 ≤ a) (hμ : mu12 a < μ) :
    0 < q1Poly a μ := by
  rw [q1Poly_eq_mul_roots]
  have h14 : mu14 a < mu12 a := by linarith [mu14_lt_one ha, add_one_lt_mu12 ha]
  exact mul_pos (by linarith) (by linarith)

theorem q1Poly_mu12 (a : ℝ) : q1Poly a (mu12 a) = 0 := by
  rw [q1Poly_eq_mul_roots, sub_self, mul_zero]

theorem c1Poly_eq_mul_q1Poly_sub (a n μ : ℝ) :
    c1Poly a n μ = (μ + 2 * a - n + 5) * q1Poly a μ - 2 * (μ - a) := by
  simp only [c1Poly_apply, q1Poly_apply]
  ring

theorem c1Poly_mu12_neg {a : ℝ} (ha : 0 ≤ a) (n : ℝ) : c1Poly a n (mu12 a) < 0 := by
  rw [c1Poly_eq_mul_q1Poly_sub, q1Poly_mu12, mul_zero, zero_sub]
  linarith [add_one_lt_mu12 ha]

private lemma continuous_c1Poly (a n : ℝ) : Continuous (c1Poly a n) := by
  change Continuous fun μ ↦ c1Poly a n μ
  simp only [c1Poly_apply]
  fun_prop

/-- Root separation for the symmetric cubic `c₁(a, n, μ)` when `2a + 7 ≤ n` and `9 ≤ n`:
`c₁` factors as `(μ - r₁)(μ - r₂)(μ - ρ²)` with `0 ≤ r₁ < 1 < r₂ < μ_{1,2} < ρ²`. -/
theorem root_separation_symm {a b : ℕ} (hn9 : 9 ≤ 2 * a + b + 7) :
    ∃ r₁ r₂ : ℝ, 0 ≤ r₁ ∧ r₁ < 1 ∧ 1 < r₂ ∧ r₂ < mu12 a ∧
      mu12 a < (gammaThreePathTree a b a).adjSpectralRadius ^ 2 ∧
      ∀ μ : ℝ, c1Poly a (2 * a + b + 7 : ℕ) μ =
        (μ - r₁) * (μ - r₂) * (μ - (gammaThreePathTree a b a).adjSpectralRadius ^ 2) := by
  let n : ℕ := 2 * a + b + 7
  let ρ2 : ℝ := (gammaThreePathTree a b a).adjSpectralRadius ^ 2
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hmu : (1 : ℝ) < mu12 a := by linarith [add_one_lt_mu12 ha0]
  have hc0 : c1Poly a n 0 ≤ 0 := by
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hnat : (n : ℝ) - 2 * (a : ℝ) - 7 = b := by
      have : (n : ℝ) = 2 * (a : ℝ) + (b : ℝ) + 7 := by exact_mod_cast (rfl : n = 2 * a + b + 7)
      linarith
    have hval : c1Poly a n 0 = -((a : ℝ) * (b : ℝ)) := by
      simp only [c1Poly_apply]
      linear_combination -(a : ℝ) * hnat
    nlinarith
  have hc1 : 0 < c1Poly a n 1 := by
    have hn_real : (9 : ℝ) ≤ n := by exact_mod_cast hn9
    have hval : c1Poly a n 1 = (n : ℝ) - 8 := by simp only [c1Poly_apply]; ring
    linarith
  have hcmu : c1Poly a n (mu12 a) < 0 := c1Poly_mu12_neg ha0 n
  obtain ⟨r₁, ⟨hr1_ge, hr1_le⟩, hr1_root⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (continuous_c1Poly a n).continuousOn ⟨hc0, hc1.le⟩
  have hr1_lt : r₁ < 1 := lt_of_le_of_ne hr1_le fun h ↦ by rw [h] at hr1_root; linarith
  obtain ⟨r₂, ⟨hr2_ge, hr2_le⟩, hr2_root⟩ := intermediate_value_Icc' hmu.le
    (continuous_c1Poly a n).continuousOn ⟨hcmu.le, hc1.le⟩
  have hr2_gt : 1 < r₂ := lt_of_le_of_ne hr2_ge fun h ↦ by rw [← h] at hr2_root; linarith
  have hr2_lt : r₂ < mu12 a := lt_of_le_of_ne hr2_le fun h ↦ by rw [h] at hr2_root; linarith
  let r₃ : ℝ := -((a : ℝ) - (n : ℝ) + 3) - r₁ - r₂
  let K : ℝ := (2 * (n : ℝ) - 8 * a + a * n - 2 * a ^ 2 - 12) - (r₁ * r₂ + r₂ * r₃ + r₁ * r₃)
  let L : ℝ := (7 * (a : ℝ) - a * n + 2 * a ^ 2) + r₁ * r₂ * r₃
  have hP : ∀ μ : ℝ, c1Poly a n μ - (μ - r₁) * (μ - r₂) * (μ - r₃) = K * μ + L := fun μ ↦ by
    simp only [c1Poly_apply, K, L, r₃]
    ring
  have hKL1 : K * r₁ + L = 0 := by
    have h := (hP r₁).symm
    rw [hr1_root, sub_self, zero_mul, zero_mul, sub_zero] at h
    exact h
  have hKL2 : K * r₂ + L = 0 := by
    have h := (hP r₂).symm
    rw [hr2_root, sub_self, mul_zero, zero_mul, sub_zero] at h
    exact h
  have hK : K = 0 := by
    have hmul : K * (r₂ - r₁) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (by linarith)
  have hL : L = 0 := by
    rw [hK, zero_mul, zero_add] at hKL1
    exact hKL1
  have hfac : ∀ μ : ℝ, c1Poly a n μ = (μ - r₁) * (μ - r₂) * (μ - r₃) := fun μ ↦ by
    have h := hP μ
    rw [hK, hL, zero_mul, add_zero] at h
    exact sub_eq_zero.mp h
  have hr3_gt : mu12 a < r₃ := by
    have hc_eq := hfac (mu12 a)
    have h12_pos : 0 < (mu12 a - r₁) * (mu12 a - r₂) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hnot_lt : ¬ ρ2 < r₃ := by
    intro hlt
    set μ := (max (mu12 a) ρ2 + r₃) / 2
    have hmax : max (mu12 a) ρ2 < r₃ := max_lt hr3_gt hlt
    have hmu_gt : mu12 a < μ := by
      dsimp only [μ]
      linarith [le_max_left (mu12 a) ρ2]
    have hρ_lt : (gammaThreePathTree a b a).adjSpectralRadius ^ 2 < μ := by
      change ρ2 < μ
      dsimp only [μ]
      linarith [le_max_right (mu12 a) ρ2]
    have hμ_lt : μ < r₃ := by
      dsimp only [μ]
      linarith
    have hf1_pos : 0 < f1Poly a n μ := by
      rw [← g2Poly_symm_eq_f1Poly (rfl : 2 * a + b + 7 = n)]
      exact g2Poly_pos_of_adjSpectralRadius_sq_lt hρ_lt
    have hq1_pos : 0 < q1Poly a μ := q1Poly_pos_of_mu12_lt ha0 hmu_gt
    have hc1_neg : c1Poly a n μ < 0 := by
      rw [hfac μ]
      exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
    have hf1_neg : f1Poly a n μ < 0 := by
      rw [f1Poly_apply]
      exact mul_neg_of_pos_of_neg hq1_pos hc1_neg
    linarith
  have hμ12_lt_ρ2 : mu12 a < ρ2 := lt_of_lt_of_le hr3_gt (le_of_not_gt hnot_lt)
  have hr3_eq : r₃ = ρ2 := by
    have hf1_zero : f1Poly a n ρ2 = 0 := by
      rw [← g2Poly_symm_eq_f1Poly (rfl : 2 * a + b + 7 = n)]
      exact g2Poly_adjSpectralRadius_sq_eq_zero a b a
    have hq1_pos : 0 < q1Poly a ρ2 := q1Poly_pos_of_mu12_lt ha0 hμ12_lt_ρ2
    have hc1_zero : c1Poly a n ρ2 = 0 := by
      rw [f1Poly_apply] at hf1_zero
      exact (mul_eq_zero.mp hf1_zero).resolve_left hq1_pos.ne'
    rw [hfac ρ2] at hc1_zero
    have h12_pos : 0 < (ρ2 - r₁) * (ρ2 - r₂) := mul_pos (by linarith) (by linarith)
    linarith [(mul_eq_zero.mp hc1_zero).resolve_left h12_pos.ne']
  refine ⟨r₁, r₂, hr1_ge, hr1_lt, hr2_gt, hr2_lt, hμ12_lt_ρ2, fun μ ↦ ?_⟩
  rw [hfac μ, hr3_eq]

/-- Strict root lower bound `mu12 a < (gammaThreePathTree a b a).adjSpectralRadius ^ 2`. -/
theorem mu12_lt_adjSpectralRadius_sq_symm {a b : ℕ} (hn9 : 9 ≤ 2 * a + b + 7) :
    mu12 a < (gammaThreePathTree a b a).adjSpectralRadius ^ 2 := by
  obtain ⟨_, _, _, _, _, _, hlt, _⟩ := root_separation_symm hn9
  exact hlt

/-- Sign equivalence for `c₁(a, n, μ)` when `mu12 a ≤ μ` and `9 ≤ 2a + b + 7`. -/
theorem c1Poly_pos_iff_adjSpectralRadius_sq_lt {a b : ℕ} (hn9 : 9 ≤ 2 * a + b + 7) {μ : ℝ}
    (hμ : mu12 a ≤ μ) :
    0 < c1Poly a (2 * a + b + 7 : ℕ) μ ↔
      (gammaThreePathTree a b a).adjSpectralRadius ^ 2 < μ := by
  obtain ⟨r₁, r₂, _, hr1_lt, hr2_gt, hr2_lt, _, hfac⟩ := root_separation_symm hn9
  rw [hfac μ]
  have h12_pos : 0 < (μ - r₁) * (μ - r₂) := mul_pos (by linarith) (by linarith)
  constructor
  · intro hpos
    have hsub : 0 < μ - (gammaThreePathTree a b a).adjSpectralRadius ^ 2 :=
      pos_of_mul_pos_right hpos h12_pos.le
    linarith
  · intro hlt
    exact mul_pos h12_pos (sub_pos.mpr hlt)

/-- Negative sign equivalence for `c₁(a, n, μ)` when `mu12 a ≤ μ` and `9 ≤ 2a + b + 7`. -/
theorem c1Poly_neg_iff_lt_adjSpectralRadius_sq {a b : ℕ} (hn9 : 9 ≤ 2 * a + b + 7) {μ : ℝ}
    (hμ : mu12 a ≤ μ) :
    c1Poly a (2 * a + b + 7 : ℕ) μ < 0 ↔
      μ < (gammaThreePathTree a b a).adjSpectralRadius ^ 2 := by
  obtain ⟨r₁, r₂, _, hr1_lt, hr2_gt, hr2_lt, _, hfac⟩ := root_separation_symm hn9
  rw [hfac μ]
  have h12_pos : 0 < (μ - r₁) * (μ - r₂) := mul_pos (by linarith) (by linarith)
  constructor
  · intro hneg
    have hsub : μ - (gammaThreePathTree a b a).adjSpectralRadius ^ 2 < 0 :=
      neg_of_mul_neg_right hneg h12_pos.le
    linarith
  · intro hlt
    exact mul_neg_of_pos_of_neg h12_pos (sub_neg.mpr hlt)

/-- Positive sign equivalence for `f₁(μ, n)` when `mu12 a < μ` and `9 ≤ 2a + b + 7`. -/
theorem f1Poly_pos_iff_adjSpectralRadius_sq_lt {a b : ℕ} (hn9 : 9 ≤ 2 * a + b + 7) {μ : ℝ}
    (hμ : mu12 a < μ) :
    0 < f1Poly a (2 * a + b + 7 : ℕ) μ ↔
      (gammaThreePathTree a b a).adjSpectralRadius ^ 2 < μ := by
  rw [f1Poly_apply, mul_pos_iff_of_pos_left (q1Poly_pos_of_mu12_lt (Nat.cast_nonneg a) hμ)]
  exact c1Poly_pos_iff_adjSpectralRadius_sq_lt hn9 hμ.le

/-- Negative sign equivalence for `f₁(μ, n)` when `mu12 a < μ` and `9 ≤ 2a + b + 7`. -/
theorem f1Poly_neg_iff_lt_adjSpectralRadius_sq {a b : ℕ} (hn9 : 9 ≤ 2 * a + b + 7) {μ : ℝ}
    (hμ : mu12 a < μ) :
    f1Poly a (2 * a + b + 7 : ℕ) μ < 0 ↔
      μ < (gammaThreePathTree a b a).adjSpectralRadius ^ 2 := by
  rw [f1Poly_apply, ← c1Poly_neg_iff_lt_adjSpectralRadius_sq hn9 hμ.le]
  have hq := q1Poly_pos_of_mu12_lt (Nat.cast_nonneg a) hμ
  exact ⟨fun h ↦ neg_of_mul_neg_right h hq.le, fun h ↦ mul_neg_of_pos_of_neg hq h⟩

/-- `μ_{3,2}(a) < a + 1` for all real `a ≥ 2`. -/
theorem mu32_lt_add_one {a : ℝ} (ha : 2 ≤ a) : mu32 a < a + 1 := by
  have hsq : Real.sqrt ((a - 1) ^ 2 + 4) < a + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  simp only [mu32, mu12]
  linarith

/-- Positive sign equivalence for `f₃(μ, n)` on `(mu32 a, ∞)` when `2 ≤ a` and
`n = 2a + b + 5`. -/
theorem f3Poly_pos_iff_adjSpectralRadius_sq_lt {a b : ℕ} (ha : 2 ≤ a) {μ : ℝ}
    (hμ : mu32 a < μ) :
    0 < f3Poly a (2 * a + b + 5 : ℕ) μ ↔
      (gammaThreePathTree (a - 1) b (a - 1)).adjSpectralRadius ^ 2 < μ := by
  have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hnat : (2 * (a - 1) + b + 7 : ℕ) = 2 * a + b + 5 := by omega
  have hn9 : 9 ≤ 2 * (a - 1) + b + 7 := by omega
  have hiff := f1Poly_pos_iff_adjSpectralRadius_sq_lt hn9 (a := a - 1) (b := b)
    (by simpa [mu32, ha1] using hμ)
  rw [ha1, hnat, ← f3Poly_apply] at hiff
  exact hiff

/-- Negative sign equivalence for `f₃(μ, n)` on `(mu32 a, ∞)` when `2 ≤ a` and
`n = 2a + b + 5`. -/
theorem f3Poly_neg_iff_lt_adjSpectralRadius_sq {a b : ℕ} (ha : 2 ≤ a) {μ : ℝ}
    (hμ : mu32 a < μ) :
    f3Poly a (2 * a + b + 5 : ℕ) μ < 0 ↔
      μ < (gammaThreePathTree (a - 1) b (a - 1)).adjSpectralRadius ^ 2 := by
  have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hnat : (2 * (a - 1) + b + 7 : ℕ) = 2 * a + b + 5 := by omega
  have hn9 : 9 ≤ 2 * (a - 1) + b + 7 := by omega
  have hiff := f1Poly_neg_iff_lt_adjSpectralRadius_sq hn9 (a := a - 1) (b := b)
    (by simpa [mu32, ha1] using hμ)
  rw [ha1, hnat, ← f3Poly_apply] at hiff
  exact hiff

/-- For `2 ≤ a` and `n ≤ 3a + 1`, `f₃(a + 2, n) > 0`. -/
theorem f3Poly_add_two_pos {a n : ℝ} (ha : 2 ≤ a) (hn : n ≤ 3 * a + 1) :
    0 < f3Poly a n (a + 2) := by
  have hid : f3Poly a n (a + 2) =
      -((2 * a + 1) ^ 2) * n + 12 * a ^ 3 + 32 * a ^ 2 + 11 * a - 1 := by
    simp only [f3Poly_apply, f1Poly_apply, q1Poly_apply, c1Poly_apply]
    ring
  rw [hid]
  nlinarith [sq_nonneg (2 * a + 1)]

end RootSeparation

end Papers.arxiv_2212_01017
