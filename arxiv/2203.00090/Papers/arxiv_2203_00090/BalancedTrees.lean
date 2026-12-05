module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović,
   "Assigned rational functions of a rooted tree", arXiv:2203.00090 (v1),
   https://arxiv.org/abs/2203.00090 (Appl. Math. Comput. Sci. 7 (2023) 1-16).
   Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2203_00090.AssignedRatFunc
public import PaperLib.Combinatorics.SpectralGraph.BalancedTree

/-!
# Spectral Properties of Balanced Trees via Assigned Rational Functions

Formalizes Subsection 3.1 (, lines 564–701) of
`main.tex` (`arXiv:2203.00090v1`):

1. **Level-invariance of assigned rational functions**: on any finite balanced tree `(G, hG, o)`
   of height `l` with branching vector `c : Fin l → ℕ+`, any level-constant vertex weight function
   `β : V → R` produces equal assigned rational functions `assignedRatFunc hG o β v` on each level.
2. **Adjacency and Laplacian rational function recurrences**: reduction of `adjAssignedRatFunc`
   ($\mathcal{G}_j$) and `lapAssignedRatFunc` ($\mathcal{H}_j$, for `1 ≤ l`) to scalar
   downward recurrences `balancedAdjRatFunc` and `balancedLapRatFunc`, yielding rational-function
   product formulas for `(G.adjMatrix R).charpoly` and `(G.lapMatrix R).charpoly`, together with
   the trivial-tree (`l = 0`) counterexample `not_lapAssignedRatFunc_root_eq_sub_one_of_zero`.
3. **Polynomial quotient representations and characteristic polynomial factorizations**: expressing
   `balancedAdjRatFunc` as quotients of `balancedTreePoly` ($W_k$) and `balancedLapRatFunc` as
   quotients of `lapBalancedTreePoly` ($Y_k$), telescoping the level products to recover the
   characteristic polynomials of `G.adjMatrix R` and `G.lapMatrix R`, and characterizing the
   distinct real adjacency eigenvalues `Set.range G.adjEigenvalues` via active levels.

## Main declarations

- **Level-invariance & level products**: `card_levelVertex_of_isBalancedTree`,
  `assignedRatFunc_eq_of_isBalancedTree`.
- **Adjacency rational function sequence**: `balancedAdjRatFunc`, `balancedAdjRatFunc_self`,
  `balancedAdjRatFunc_of_lt`, `adjAssignedRatFunc_eq_balancedAdjRatFunc`,
  `charpoly_adjMatrix_eq_prod_balancedAdjRatFunc`.
- **Laplacian rational function sequence & trivial-tree witness**: `balancedLapRatFunc`,
  `balancedLapRatFunc_self`, `balancedLapRatFunc_of_pos_of_lt`, `balancedLapRatFunc_zero`,
  `lapAssignedRatFunc_eq_balancedLapRatFunc`, `charpoly_lapMatrix_eq_prod_balancedLapRatFunc`,
  `lapAssignedRatFunc_balancedTreeRoot_zero`, `not_lapAssignedRatFunc_root_eq_sub_one_of_zero`,
  `charpoly_lapMatrix_balancedTree_zero`, `charpoly_lapMatrix_balancedTree_zero_ne`.
- **Polynomial recurrences & characteristic polynomial factorizations**:
  `balancedAdjRatFunc_eq_div`, `charpoly_adjMatrix_of_isBalancedTree_via_ratFunc`,
  `lapBalancedTreePoly`, `lapBalancedTreePoly_zero`, `lapBalancedTreePoly_one`,
  `lapBalancedTreePoly_add_two_of_lt`, `lapBalancedTreePoly_succ_self`,
  `lapBalancedTreePoly_add_two_of_le`, `map_lapBalancedTreePoly`, `monic_lapBalancedTreePoly`,
  `natDegree_lapBalancedTreePoly`, `lapBalancedTreePoly_ne_zero`, `balancedLapRatFunc_eq_div`,
  `charpoly_lapMatrix_of_isBalancedTree`, `charpoly_lapMatrix_balancedTree_one_three`.
- **Distinct real adjacency & Laplacian spectra**: `mem_balancedTreeActiveLevels_iff_eq_or_gt_one`,
  `balancedTreeActiveLevels_eq_insert_filter`, `range_adjEigenvalues_of_isBalancedTree_eq_iUnion`,
  `lapMatrix_charpoly_rootSet_of_isBalancedTree`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.00090v1`), Section 3.1
(, lines 564–701):
- Lemma 3 (, lines 568–580): `assignedRatFunc_eq_of_isBalancedTree`.
- Corollary 3 (, lines 584–594): `balancedAdjRatFunc`,
  `adjAssignedRatFunc_eq_balancedAdjRatFunc`, `charpoly_adjMatrix_eq_prod_balancedAdjRatFunc`.
- Corollary 4 (, lines 595–606) and Remark (lines 607–609): `balancedLapRatFunc`,
  `lapAssignedRatFunc_eq_balancedLapRatFunc`, `charpoly_lapMatrix_eq_prod_balancedLapRatFunc`,
  `lapAssignedRatFunc_balancedTreeRoot_zero`, `not_lapAssignedRatFunc_root_eq_sub_one_of_zero`,
  `charpoly_lapMatrix_balancedTree_zero`, `charpoly_lapMatrix_balancedTree_zero_ne`.
- Theorem 2 (, lines 613–671): `balancedAdjRatFunc_eq_div`,
  `charpoly_adjMatrix_of_isBalancedTree_via_ratFunc`, `lapBalancedTreePoly`,
  `monic_lapBalancedTreePoly`, `natDegree_lapBalancedTreePoly`, `lapBalancedTreePoly_ne_zero`,
  `balancedLapRatFunc_eq_div`, `charpoly_lapMatrix_of_isBalancedTree`.
- Corollary 5 (, lines 675–696): `mem_balancedTreeActiveLevels_iff_eq_or_gt_one`,
  `balancedTreeActiveLevels_eq_insert_filter`, `range_adjEigenvalues_of_isBalancedTree_eq_iUnion`.
- Remark (lines 698–700): `lapMatrix_charpoly_rootSet_of_isBalancedTree`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2203_00090

open SimpleGraph

/-! ### 1. Level Cardinalities and Level-Invariance on Balanced Trees -/

section BalancedLevelInvariance

variable {V : Type*} [Fintype V]

private lemma childrenFinset_eq_empty_of_vertexLength_eq_height {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {o v : V} {l : ℕ} {c : Fin l → ℕ+}
    (hbal : hG.IsBalancedTree o l c) (hv : G.vertexLength o v = l) :
    hG.childrenFinset o v = ∅ := by
  ext w
  simp only [IsTree.mem_childrenFinset_iff, Finset.notMem_empty, iff_false]
  intro hw
  have hlen := hw.vertexLength_eq
  have hle := hbal.1 w
  omega

private lemma card_childrenFinset_of_isBalancedTree {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {o v : V} {l : ℕ} {c : Fin l → ℕ+}
    (hbal : hG.IsBalancedTree o l c) (j : Fin l) (hv : G.vertexLength o v = j.val) :
    (hG.childrenFinset o v).card = (c j : ℕ) := by
  rw [← Set.ncard_coe_finset, hG.coe_childrenFinset]
  exact (hbal.2 j v hv).2

/-- In a finite balanced tree `(G, hG, o)` of height `l` with branching vector `c`, the number of
vertices at depth `j` equals `levelCard l c j` for every `j : ℕ`. -/
theorem card_levelVertex_of_isBalancedTree {G : SimpleGraph V} (hG : G.IsTree)
    {o : V} {l : ℕ} {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) :
    ∀ j : ℕ, Fintype.card (LevelVertex G o j) = levelCard l c j
  | 0 => by
    rw [levelCard_zero, Fintype.card_eq_one_iff]
    exact ⟨⟨o, vertexLength_self G o⟩, fun v ↦ Subtype.ext (hG.vertexLength_eq_zero_iff.mp v.2)⟩
  | j + 1 => by
    classical
    by_cases hjl : j < l
    · let e : (Σ u : LevelVertex G o j, hG.childrenFinset o u.1) ≃ LevelVertex G o (j + 1) :=
        { toFun := fun p ↦ ⟨p.2.1, by
            rw [((hG.mem_childrenFinset_iff).mp p.2.2).vertexLength_eq, p.1.2]⟩
          invFun := fun w ↦
            have hwne : w.1 ≠ o := fun h ↦ by
              have hlen := w.2; rw [h, vertexLength_self] at hlen; omega
            ⟨⟨hG.treeParent o w.1, by
              have hp := hG.vertexLength_treeParent_add_one hwne; have hw := w.2; omega⟩,
              ⟨w.1, (hG.mem_childrenFinset_iff).mpr (hG.isChild_treeParent hwne)⟩⟩
          left_inv := fun p ↦ by
            rcases p with ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
            have hpar : hG.treeParent o w = u :=
              hG.isAncestor_treeParent_of_isChild ((hG.mem_childrenFinset_iff).mp hw)
            exact Sigma.ext (Subtype.ext hpar)
              ((Subtype.heq_iff_coe_eq fun x ↦ by simp [hpar]).mpr rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [← Fintype.card_congr e, Fintype.card_sigma, levelCard_succ_of_lt hjl]
      have hcard : ∀ u : LevelVertex G o j,
          Fintype.card (hG.childrenFinset o u.1) = (c ⟨j, hjl⟩ : ℕ) := fun u ↦ by
        rw [Fintype.card_coe]; exact card_childrenFinset_of_isBalancedTree hG hbal ⟨j, hjl⟩ u.2
      simp_rw [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        card_levelVertex_of_isBalancedTree hG hbal j]
    · have hemp : IsEmpty (LevelVertex G o (j + 1)) := ⟨fun v ↦ by
        have h1 := hbal.1 v.1; have h2 := v.2; omega⟩
      rw [Fintype.card_eq_zero, levelCard_succ_of_le (Nat.le_of_not_lt hjl)]

private lemma prod_level_of_isBalancedTree {G : SimpleGraph V} (hG : G.IsTree)
    {o : V} {l : ℕ} {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c)
    {M : Type*} [CommMonoid M] (f : V → M) (g : ℕ → M)
    (hfg : ∀ v : V, f v = g (G.vertexLength o v)) :
    ∏ v : V, f v = ∏ j ∈ Finset.Icc 0 l, (g j) ^ (levelCard l c j) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to
    (fun v _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, hbal.1 v⟩)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hfiber :
      (∏ v ∈ Finset.univ.filter fun v : V ↦ G.vertexLength o v = j, f v) =
        ∏ _ ∈ Finset.univ.filter fun v : V ↦ G.vertexLength o v = j, g j :=
    Finset.prod_congr rfl fun v hv ↦ by rw [hfg v, (Finset.mem_filter.mp hv).2]
  rw [hfiber, Finset.prod_const, ← Fintype.card_subtype,
    card_levelVertex_of_isBalancedTree hG hbal j]

private lemma assignedRatFunc_eq_of_isBalancedTree_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) {o : V} {l : ℕ} {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c)
    {R : Type*} [CommRing R] [IsDomain R] {β : V → R}
    (hβ : ∀ u v : V, G.vertexLength o u = G.vertexLength o v → β u = β v) :
    ∀ (k : ℕ) {u v : V},
      l - G.vertexLength o u = k → G.vertexLength o u = G.vertexLength o v →
        assignedRatFunc hG o β u = assignedRatFunc hG o β v
  | 0, u, v, hk, huv => by
    have hlu : G.vertexLength o u = l := by have := hbal.1 u; omega
    have hlv : G.vertexLength o v = l := huv.symm.trans hlu
    rw [assignedRatFunc_of_childrenFinset_eq_empty hG o β
          (childrenFinset_eq_empty_of_vertexLength_eq_height hG hbal hlu),
        assignedRatFunc_of_childrenFinset_eq_empty hG o β
          (childrenFinset_eq_empty_of_vertexLength_eq_height hG hbal hlv),
        hβ u v huv]
  | k + 1, u, v, hk, huv => by
    have hlt : G.vertexLength o u < l := by have := hbal.1 u; omega
    let j : Fin l := ⟨G.vertexLength o u, hlt⟩
    have hcu : (hG.childrenFinset o u).card = (c j : ℕ) :=
      card_childrenFinset_of_isBalancedTree hG hbal j rfl
    have hcv : (hG.childrenFinset o v).card = (c j : ℕ) :=
      card_childrenFinset_of_isBalancedTree hG hbal j huv.symm
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (hcu ▸ (c j).pos)
    have hw₀_len : G.vertexLength o w₀ = G.vertexLength o u + 1 :=
      ((hG.mem_childrenFinset_iff).mp hw₀).vertexLength_eq
    have hwk : l - G.vertexLength o w₀ = k := by omega
    have hsum_u :
        (∑ w ∈ hG.childrenFinset o u, (assignedRatFunc hG o β w)⁻¹) =
          ∑ _ ∈ hG.childrenFinset o u, (assignedRatFunc hG o β w₀)⁻¹ :=
      Finset.sum_congr rfl fun w hw ↦ by
        have hw_len := ((hG.mem_childrenFinset_iff).mp hw).vertexLength_eq
        rw [assignedRatFunc_eq_of_isBalancedTree_aux hG hbal hβ k hwk (hw₀_len.trans hw_len.symm)]
    have hsum_v :
        (∑ w ∈ hG.childrenFinset o v, (assignedRatFunc hG o β w)⁻¹) =
          ∑ _ ∈ hG.childrenFinset o v, (assignedRatFunc hG o β w₀)⁻¹ :=
      Finset.sum_congr rfl fun w hw ↦ by
        have hw_len := ((hG.mem_childrenFinset_iff).mp hw).vertexLength_eq
        rw [assignedRatFunc_eq_of_isBalancedTree_aux hG hbal hβ k (u := w₀) (v := w) hwk
          (by have := hw₀_len; omega)]
    rw [assignedRatFunc_eq hG o β u, assignedRatFunc_eq hG o β v,
      hsum_u, hsum_v, Finset.sum_const, Finset.sum_const, hcu, hcv, hβ u v huv]

/-- On any finite balanced tree `(G, hG, o)` with level-constant weights `β : V → R`, vertices at
the same root distance have equal `assignedRatFunc`. -/
theorem assignedRatFunc_eq_of_isBalancedTree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) {o : V} {l : ℕ} {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c)
    {R : Type*} [CommRing R] [IsDomain R] {β : V → R}
    (hβ : ∀ u v : V, G.vertexLength o u = G.vertexLength o v → β u = β v)
    {u v : V} (huv : G.vertexLength o u = G.vertexLength o v) :
    assignedRatFunc hG o β u = assignedRatFunc hG o β v :=
  assignedRatFunc_eq_of_isBalancedTree_aux hG hbal hβ (l - G.vertexLength o u) rfl huv

end BalancedLevelInvariance

/-! ### 2. Adjacency and Laplacian Balanced-Tree Rational Functions -/

section BalancedRatFuncSequences

/-- Auxiliary height-offset recursion defining `balancedAdjRatFunc`. -/
noncomputable def balancedAdjRatFuncAux (R : Type*) [CommRing R] [IsDomain R]
    (l : ℕ) (c : Fin l → ℕ+) : ℕ → RatFunc R
  | 0 => RatFunc.X
  | k + 1 =>
    if h : k < l then
      RatFunc.X - RatFunc.C ((c ⟨l - 1 - k, by omega⟩ : ℕ) : R) / balancedAdjRatFuncAux R l c k
    else RatFunc.X

/-- Downward rational function sequence $\mathcal{G}_j \in R(x)$ assigned to depth `j` of a
balanced tree of height `l` with branching vector `c : Fin l → ℕ+`, satisfying
$\mathcal{G}_l = X$ and $\mathcal{G}_j = X - c_j / \mathcal{G}_{j+1}$ for `j < l`. -/
noncomputable def balancedAdjRatFunc (R : Type*) [CommRing R] [IsDomain R]
    (l : ℕ) (c : Fin l → ℕ+) (j : ℕ) : RatFunc R :=
  balancedAdjRatFuncAux R l c (l - j)

/-- At depth `l`, `balancedAdjRatFunc R l c l = RatFunc.X`. -/
@[simp]
theorem balancedAdjRatFunc_self (R : Type*) [CommRing R] [IsDomain R]
    (l : ℕ) (c : Fin l → ℕ+) :
    balancedAdjRatFunc R l c l = RatFunc.X := by
  simp [balancedAdjRatFunc, balancedAdjRatFuncAux]

/-- Downward recurrence step for `balancedAdjRatFunc` at `j < l`. -/
theorem balancedAdjRatFunc_of_lt (R : Type*) [CommRing R] [IsDomain R]
    {l : ℕ} (c : Fin l → ℕ+) {j : ℕ} (hj : j < l) :
    balancedAdjRatFunc R l c j =
      RatFunc.X - RatFunc.C ((c ⟨j, hj⟩ : ℕ) : R) / balancedAdjRatFunc R l c (j + 1) := by
  have hsub : l - j = (l - 1 - j) + 1 := by omega
  have hlt : l - 1 - j < l := by omega
  have hidx : (⟨l - 1 - (l - 1 - j), by omega⟩ : Fin l) = ⟨j, hj⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [balancedAdjRatFunc, hsub, balancedAdjRatFuncAux, dite_eq_left hlt, hidx,
    balancedAdjRatFunc]
  exact congrArg (fun k ↦ RatFunc.X - RatFunc.C ((c ⟨j, hj⟩ : ℕ) : R) /
    balancedAdjRatFuncAux R l c k) (by omega)

private lemma adjAssignedRatFunc_eq_balancedAdjRatFunc_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c)
    (R : Type*) [CommRing R] [IsDomain R] :
    ∀ (k : ℕ) (v : V), l - G.vertexLength o v = k →
      adjAssignedRatFunc hG o R v = balancedAdjRatFunc R l c (G.vertexLength o v)
  | 0, v, hk => by
    have hlv : G.vertexLength o v = l := by have := hbal.1 v; omega
    rw [adjAssignedRatFunc_of_childrenFinset_eq_empty hG o R
        (childrenFinset_eq_empty_of_vertexLength_eq_height hG hbal hlv),
      hlv, balancedAdjRatFunc_self]
  | k + 1, v, hk => by
    have hlt : G.vertexLength o v < l := by have := hbal.1 v; omega
    let j : Fin l := ⟨G.vertexLength o v, hlt⟩
    have hc : (hG.childrenFinset o v).card = (c j : ℕ) :=
      card_childrenFinset_of_isBalancedTree hG hbal j rfl
    have hsum :
        (∑ w ∈ hG.childrenFinset o v, (adjAssignedRatFunc hG o R w)⁻¹) =
          ∑ _ ∈ hG.childrenFinset o v, (balancedAdjRatFunc R l c (j.val + 1))⁻¹ :=
      Finset.sum_congr rfl fun w hw ↦ by
        have hw_len := ((hG.mem_childrenFinset_iff).mp hw).vertexLength_eq
        rw [adjAssignedRatFunc_eq_balancedAdjRatFunc_aux hG hbal R k w (by omega), hw_len]
    have hcast : ((c j : ℕ) : RatFunc R) = RatFunc.C ((c j : ℕ) : R) := by
      rw [← RatFunc.algebraMap_eq_C, map_natCast]
    rw [adjAssignedRatFunc_eq, hsum, Finset.sum_const, hc, nsmul_eq_mul, hcast,
      ← div_eq_mul_inv, balancedAdjRatFunc_of_lt R c hlt]

/-- On any finite balanced tree `(G, hG, o)`, the adjacency assigned rational function at vertex
`v` equals `balancedAdjRatFunc R l c (G.vertexLength o v)`. -/
theorem adjAssignedRatFunc_eq_balancedAdjRatFunc {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c)
    (R : Type*) [CommRing R] [IsDomain R] (v : V) :
    adjAssignedRatFunc hG o R v = balancedAdjRatFunc R l c (G.vertexLength o v) :=
  adjAssignedRatFunc_eq_balancedAdjRatFunc_aux hG hbal R (l - G.vertexLength o v) v rfl

/-- Over an integral domain `R`, the adjacency characteristic polynomial of a finite balanced
tree `(G, hG, o)` equals `∏ j ∈ Finset.Icc 0 l, (balancedAdjRatFunc R l c j) ^ (levelCard l c j)`
in `RatFunc R`. -/
theorem charpoly_adjMatrix_eq_prod_balancedAdjRatFunc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c)
    (R : Type*) [CommRing R] [IsDomain R] :
    algebraMap R[X] (RatFunc R) (G.adjMatrix R).charpoly =
      ∏ j ∈ Finset.Icc 0 l, (balancedAdjRatFunc R l c j) ^ (levelCard l c j) := by
  rw [charpoly_adjMatrix_eq_prod_adjAssignedRatFunc hG o R]
  exact prod_level_of_isBalancedTree hG hbal (adjAssignedRatFunc hG o R)
    (balancedAdjRatFunc R l c) (adjAssignedRatFunc_eq_balancedAdjRatFunc hG hbal R)

/-- Auxiliary height-offset recursion defining `balancedLapRatFunc`. -/
noncomputable def balancedLapRatFuncAux (R : Type*) [CommRing R] [IsDomain R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) : ℕ → RatFunc R
  | 0 => RatFunc.X - 1
  | k + 1 =>
    if h : k + 1 < l then
      RatFunc.X - RatFunc.C (((c ⟨l - 1 - k, by omega⟩ : ℕ) + 1 : ℕ) : R) -
        RatFunc.C ((c ⟨l - 1 - k, by omega⟩ : ℕ) : R) / balancedLapRatFuncAux R l c hl k
    else
      RatFunc.X - RatFunc.C ((c ⟨0, hl⟩ : ℕ) : R) -
        RatFunc.C ((c ⟨0, hl⟩ : ℕ) : R) / balancedLapRatFuncAux R l c hl k

/-- Downward rational function sequence $\mathcal{H}_j \in R(x)$ assigned to depth `j` of a
nontrivial balanced tree of height `l` (`1 ≤ l`) with branching vector `c : Fin l → ℕ+`,
satisfying $\mathcal{H}_l = X - 1$, $\mathcal{H}_j = X - (c_j + 1) - c_j / \mathcal{H}_{j+1}$
for `0 < j < l`, and $\mathcal{H}_0 = X - c_0 - c_0 / \mathcal{H}_1$. -/
noncomputable def balancedLapRatFunc (R : Type*) [CommRing R] [IsDomain R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) (j : ℕ) : RatFunc R :=
  balancedLapRatFuncAux R l c hl (l - j)

/-- At depth `l`, `balancedLapRatFunc R l c hl l = RatFunc.X - 1`. -/
@[simp]
theorem balancedLapRatFunc_self (R : Type*) [CommRing R] [IsDomain R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) :
    balancedLapRatFunc R l c hl l = RatFunc.X - 1 := by
  simp [balancedLapRatFunc, balancedLapRatFuncAux]

/-- Downward recurrence step for `balancedLapRatFunc` at interior depths `0 < j < l`. -/
theorem balancedLapRatFunc_of_pos_of_lt (R : Type*) [CommRing R] [IsDomain R]
    {l : ℕ} (c : Fin l → ℕ+) (hl : 1 ≤ l) {j : ℕ} (hj0 : 0 < j) (hjl : j < l) :
    balancedLapRatFunc R l c hl j =
      RatFunc.X - RatFunc.C (((c ⟨j, hjl⟩ : ℕ) + 1 : ℕ) : R) -
        RatFunc.C ((c ⟨j, hjl⟩ : ℕ) : R) / balancedLapRatFunc R l c hl (j + 1) := by
  have hsub : l - j = (l - 1 - j) + 1 := by omega
  have hlt : (l - 1 - j) + 1 < l := by omega
  have hidx : (⟨l - 1 - (l - 1 - j), by omega⟩ : Fin l) = ⟨j, hjl⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [balancedLapRatFunc, hsub, balancedLapRatFuncAux, dite_eq_left hlt, hidx,
    balancedLapRatFunc]
  exact congrArg (fun k ↦ RatFunc.X - RatFunc.C (((c ⟨j, hjl⟩ : ℕ) + 1 : ℕ) : R) -
    RatFunc.C ((c ⟨j, hjl⟩ : ℕ) : R) / balancedLapRatFuncAux R l c hl k) (by omega)

/-- Root recurrence step for `balancedLapRatFunc` at depth `j = 0`. -/
theorem balancedLapRatFunc_zero (R : Type*) [CommRing R] [IsDomain R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) :
    balancedLapRatFunc R l c hl 0 =
      RatFunc.X - RatFunc.C ((c ⟨0, hl⟩ : ℕ) : R) -
        RatFunc.C ((c ⟨0, hl⟩ : ℕ) : R) / balancedLapRatFunc R l c hl 1 := by
  have hsub : l - 0 = (l - 1) + 1 := by omega
  have hnlt : ¬ ((l - 1) + 1 < l) := by omega
  rw [balancedLapRatFunc, hsub, balancedLapRatFuncAux, dite_eq_right hnlt]
  simp [balancedLapRatFunc]

private lemma lapAssignedRatFunc_eq_balancedLapRatFunc_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) (hl : 1 ≤ l)
    (R : Type*) [CommRing R] [IsDomain R] :
    ∀ (k : ℕ) (v : V), l - G.vertexLength o v = k →
      lapAssignedRatFunc hG o R v = balancedLapRatFunc R l c hl (G.vertexLength o v)
  | 0, v, hk => by
    have hlv : G.vertexLength o v = l := by have := hbal.1 v; omega
    have hdeg := ((hG.isBalancedTree_iff_degree hl c).mp hbal).2.2 v hlv
    rw [lapAssignedRatFunc_of_childrenFinset_eq_empty hG o R
        (childrenFinset_eq_empty_of_vertexLength_eq_height hG hbal hlv),
      hdeg, Nat.cast_one, map_one, hlv, balancedLapRatFunc_self]
  | k + 1, v, hk => by
    have hlt : G.vertexLength o v < l := by have := hbal.1 v; omega
    let j : Fin l := ⟨G.vertexLength o v, hlt⟩
    have hc : (hG.childrenFinset o v).card = (c j : ℕ) :=
      card_childrenFinset_of_isBalancedTree hG hbal j rfl
    have hsum :
        (∑ w ∈ hG.childrenFinset o v, (lapAssignedRatFunc hG o R w)⁻¹) =
          ∑ _ ∈ hG.childrenFinset o v, (balancedLapRatFunc R l c hl (j.val + 1))⁻¹ :=
      Finset.sum_congr rfl fun w hw ↦ by
        have hw_len := ((hG.mem_childrenFinset_iff).mp hw).vertexLength_eq
        rw [lapAssignedRatFunc_eq_balancedLapRatFunc_aux hG hbal hl R k w (by omega), hw_len]
    have hcast : ((c j : ℕ) : RatFunc R) = RatFunc.C ((c j : ℕ) : R) := by
      rw [← RatFunc.algebraMap_eq_C, map_natCast]
    rw [lapAssignedRatFunc_eq, hsum, Finset.sum_const, hc, nsmul_eq_mul, hcast,
      ← div_eq_mul_inv]
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hvo : v = o := hG.vertexLength_eq_zero_iff.mp hj0
      have hj_eq : j = ⟨0, hl⟩ := Fin.ext hj0
      have hdeg0 := ((hG.isBalancedTree_iff_degree hl c).mp hbal).1
      rw [hvo, vertexLength_self, hdeg0, hj_eq]
      exact (balancedLapRatFunc_zero R l c hl).symm
    · have hdegj := ((hG.isBalancedTree_iff_degree hl c).mp hbal).2.1 j v hjpos rfl
      rw [hdegj, balancedLapRatFunc_of_pos_of_lt R c hl hjpos hlt]

/-- On any finite nontrivial balanced tree `(G, hG, o)` (`1 ≤ l`), the Laplacian assigned rational
function at vertex `v` equals `balancedLapRatFunc R l c hl (G.vertexLength o v)`. -/
theorem lapAssignedRatFunc_eq_balancedLapRatFunc {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) (hl : 1 ≤ l)
    (R : Type*) [CommRing R] [IsDomain R] (v : V) :
    lapAssignedRatFunc hG o R v = balancedLapRatFunc R l c hl (G.vertexLength o v) :=
  lapAssignedRatFunc_eq_balancedLapRatFunc_aux hG hbal hl R (l - G.vertexLength o v) v rfl

/-- Over an integral domain `R`, the Laplacian characteristic polynomial of a finite nontrivial
balanced tree `(G, hG, o)` (`1 ≤ l`) equals
`∏ j ∈ Finset.Icc 0 l, (balancedLapRatFunc R l c hl j) ^ (levelCard l c j)` in `RatFunc R`. -/
theorem charpoly_lapMatrix_eq_prod_balancedLapRatFunc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) (hl : 1 ≤ l)
    (R : Type*) [CommRing R] [IsDomain R] :
    algebraMap R[X] (RatFunc R) (G.lapMatrix R).charpoly =
      ∏ j ∈ Finset.Icc 0 l, (balancedLapRatFunc R l c hl j) ^ (levelCard l c j) := by
  rw [charpoly_lapMatrix_eq_prod_lapAssignedRatFunc hG o R]
  exact prod_level_of_isBalancedTree hG hbal (lapAssignedRatFunc hG o R)
    (balancedLapRatFunc R l c hl) (lapAssignedRatFunc_eq_balancedLapRatFunc hG hbal hl R)

/-- On the trivial one-vertex balanced tree `balancedTree 0 Fin.elim0`, the Laplacian assigned
rational function at the root evaluates to `RatFunc.X`. -/
theorem lapAssignedRatFunc_balancedTreeRoot_zero
    (R : Type*) [CommRing R] [IsDomain R] :
    lapAssignedRatFunc (balancedTree_isTree 0 Fin.elim0)
      (balancedTreeRoot 0 Fin.elim0) R (balancedTreeRoot 0 Fin.elim0) = RatFunc.X := by
  have hch := childrenFinset_balancedTreeRoot_of_ge (l := 0) (c := Fin.elim0)
    (u := balancedTreeRoot 0 Fin.elim0) (le_refl 0)
  have hdeg : (balancedTree 0 Fin.elim0).degree (balancedTreeRoot 0 Fin.elim0) = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun w hw ↦ ?_)
    rw [SimpleGraph.mem_neighborFinset, balancedTree_adj_iff] at hw
    rcases hw with ⟨hl, _⟩ | ⟨hl, _⟩ <;> have := w.level.isLt <;> omega
  rw [lapAssignedRatFunc_of_childrenFinset_eq_empty _ _ R hch,
    hdeg, Nat.cast_zero, map_zero, sub_zero]

/-- Counterexample showing why `1 ≤ l` (nontriviality) is necessary in the Laplacian balanced-tree
recurrence: on the trivial balanced tree `balancedTree 0 Fin.elim0`, the root Laplacian assigned
rational function is `RatFunc.X`, which differs from `RatFunc.X - 1`. -/
theorem not_lapAssignedRatFunc_root_eq_sub_one_of_zero
    (R : Type*) [CommRing R] [IsDomain R] :
    lapAssignedRatFunc (balancedTree_isTree 0 Fin.elim0)
      (balancedTreeRoot 0 Fin.elim0) R (balancedTreeRoot 0 Fin.elim0) ≠ RatFunc.X - 1 := by
  rw [lapAssignedRatFunc_balancedTreeRoot_zero]
  intro h
  have h' := congrArg (fun z : RatFunc R ↦ RatFunc.X - z) h
  simp at h'

/-- On the trivial one-vertex balanced tree `balancedTree 0 Fin.elim0`, the Laplacian
characteristic polynomial over any commutative ring `R` equals `Polynomial.X`. -/
theorem charpoly_lapMatrix_balancedTree_zero (R : Type*) [CommRing R] :
    ((balancedTree 0 Fin.elim0).lapMatrix R).charpoly = Polynomial.X := by
  have hint : ((balancedTree 0 Fin.elim0).lapMatrix ℤ).charpoly = Polynomial.X := by
    refine IsFractionRing.injective ℤ[X] (RatFunc ℤ) ?_
    rw [charpoly_lapMatrix_eq_prod_lapAssignedRatFunc (balancedTree_isTree 0 Fin.elim0)
      (balancedTreeRoot 0 Fin.elim0) ℤ]
    have hcard : Fintype.card (BalancedTreeVertex 0 Fin.elim0) = 1 := by
      rw [card_balancedTreeVertex_eq_sum_range]
      simp [levelCard_zero]
    have huniq : (Finset.univ : Finset (BalancedTreeVertex 0 Fin.elim0)) =
        {balancedTreeRoot 0 Fin.elim0} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      have hsub : Subsingleton (BalancedTreeVertex 0 Fin.elim0) :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim v _
    rw [huniq, Finset.prod_singleton, lapAssignedRatFunc_balancedTreeRoot_zero,
      RatFunc.algebraMap_X]
  have hmap : ((balancedTree 0 Fin.elim0).lapMatrix ℤ).map (Int.castRingHom R) =
      (balancedTree 0 Fin.elim0).lapMatrix R := by
    ext u v
    simp only [Matrix.map_apply, lapMatrix, degMatrix, adjMatrix_apply, Matrix.sub_apply,
      Matrix.diagonal_apply]
    by_cases huv : u = v <;> split_ifs <;> simp
  rw [← hmap, Matrix.charpoly_map, hint, Polynomial.map_X]

/-- Over any nontrivial commutative ring `R`, the Laplacian characteristic polynomial of the
1-vertex balanced tree `balancedTree 0 Fin.elim0` differs from
`(X - 1) ^ (levelCard 0 Fin.elim0 0)`. -/
theorem charpoly_lapMatrix_balancedTree_zero_ne (R : Type*) [CommRing R] [Nontrivial R] :
    ((balancedTree 0 Fin.elim0).lapMatrix R).charpoly ≠
      (Polynomial.X - 1) ^ (levelCard 0 Fin.elim0 0) := by
  rw [charpoly_lapMatrix_balancedTree_zero, levelCard_zero, pow_one]
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  simp at h0

end BalancedRatFuncSequences

/-! ### 3. Polynomial Quotients and Characteristic Polynomial Factorizations -/

section BalancedPolyFactorizations

private lemma balancedAdjRatFunc_eq_div_aux (R : Type*) [CommRing R] [IsDomain R]
    (l : ℕ) (c : Fin l → ℕ+) :
    ∀ (k : ℕ) {j : ℕ}, j ≤ l → l - j = k →
      balancedAdjRatFunc R l c j =
        algebraMap R[X] (RatFunc R) (balancedTreePoly R l c (l + 1 - j)) /
          algebraMap R[X] (RatFunc R) (balancedTreePoly R l c (l - j))
  | 0, j, hjl, hk => by
    have hj : j = l := by omega
    subst hj
    simp [balancedTreePoly_one, balancedTreePoly_zero, RatFunc.algebraMap_X]
  | k + 1, j, hjl, hk => by
    have hjlt : j < l := by omega
    have ih := balancedAdjRatFunc_eq_div_aux R l c k (j := j + 1) (by omega) (by omega)
    rw [show l + 1 - (j + 1) = l - j by omega, show l - (j + 1) = l - 1 - j by omega] at ih
    have hinj := IsFractionRing.injective R[X] (RatFunc R)
    have hne1 : algebraMap R[X] (RatFunc R) (balancedTreePoly R l c (l - j)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (balancedTreePoly_ne_zero R l c (by omega))
    have hrec :
        balancedTreePoly R l c (l + 1 - j) =
          Polynomial.X * balancedTreePoly R l c (l - j) -
            Polynomial.C ((c ⟨j, hjlt⟩ : ℕ) : R) * balancedTreePoly R l c (l - 1 - j) := by
      have h0 := balancedTreePoly_add_two R l c (j := l - 1 - j) (by omega)
      have hidx : (⟨l - 1 - (l - 1 - j), by omega⟩ : Fin l) = ⟨j, hjlt⟩ := by
        apply Fin.ext; dsimp only; omega
      simp_rw [hidx] at h0
      rw [show l - 1 - j + 2 = l + 1 - j by omega, show l - 1 - j + 1 = l - j by omega] at h0
      exact h0
    rw [balancedAdjRatFunc_of_lt R c hjlt, ih, hrec]
    simp only [map_sub, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [div_div_eq_mul_div, sub_div' hne1]

/-- Polynomial quotient representation $\mathcal{G}_j = W_{l + 1 - j} / W_{l - j}$ for all
`j ≤ l`. -/
theorem balancedAdjRatFunc_eq_div (R : Type*) [CommRing R] [IsDomain R]
    (l : ℕ) (c : Fin l → ℕ+) {j : ℕ} (hj : j ≤ l) :
    balancedAdjRatFunc R l c j =
      algebraMap R[X] (RatFunc R) (balancedTreePoly R l c (l + 1 - j)) /
        algebraMap R[X] (RatFunc R) (balancedTreePoly R l c (l - j)) :=
  balancedAdjRatFunc_eq_div_aux R l c (l - j) hj rfl

private lemma algebraMap_prod_pow_balancedTreeExp_eq_prod_div
    {R : Type*} [CommRing R] [IsDomain R] (l : ℕ) (c : Fin l → ℕ+)
    (P : ℕ → R[X]) (hP0 : P 0 = 1) (hPne : ∀ k ≤ l, P k ≠ 0)
    (F : ℕ → RatFunc R)
    (hF : ∀ j ≤ l,
      F j = algebraMap R[X] (RatFunc R) (P (l + 1 - j)) /
        algebraMap R[X] (RatFunc R) (P (l - j))) :
    algebraMap R[X] (RatFunc R)
        (∏ j ∈ Finset.Icc 1 (l + 1), (P j) ^ (balancedTreeExp l c j)) =
      ∏ j ∈ Finset.Icc 0 l, (F j) ^ (levelCard l c j) := by
  let φ := algebraMap R[X] (RatFunc R)
  have hinj := IsFractionRing.injective R[X] (RatFunc R)
  have hprod_div :
      (∏ j ∈ Finset.Icc 0 l, (F j) ^ (levelCard l c j)) =
        (∏ j ∈ Finset.Icc 0 l, (φ (P (l + 1 - j))) ^ (levelCard l c j)) /
          (∏ j ∈ Finset.Icc 0 l, (φ (P (l - j))) ^ (levelCard l c j)) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [hF j (Finset.mem_Icc.mp hj).2, div_pow]
  have hnum :
      (∏ j ∈ Finset.Icc 0 l, (φ (P (l + 1 - j))) ^ (levelCard l c j)) =
        ∏ k ∈ Finset.Icc 1 (l + 1), (φ (P k)) ^ (shiftedLevelCard l c (l + 2 - k)) := by
    refine Finset.prod_bij (fun j _ ↦ l + 1 - j)
      (fun j hj ↦ by
        have := (Finset.mem_Icc.mp hj).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := (Finset.mem_Icc.mp hj₁).2; have := (Finset.mem_Icc.mp hj₂).2; omega)
      (fun k hk ↦ by
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkl⟩
        exact ⟨l + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        have hjl := (Finset.mem_Icc.mp hj).2
        rw [show l + 2 - (l + 1 - j) = j + 1 by omega, shiftedLevelCard_succ])
  have hIco : Finset.Icc 0 l = insert l (Finset.Ico 0 l) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hIcc1 : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hden :
      (∏ j ∈ Finset.Icc 0 l, (φ (P (l - j))) ^ (levelCard l c j)) =
        ∏ k ∈ Finset.Icc 1 (l + 1), (φ (P k)) ^ (shiftedLevelCard l c (l + 1 - k)) := by
    rw [hIco, Finset.prod_insert (by simp), Nat.sub_self, hP0, map_one, one_pow, one_mul,
      hIcc1, Finset.prod_insert (by simp), Nat.sub_self, shiftedLevelCard_zero, pow_zero, one_mul]
    refine Finset.prod_bij (fun j _ ↦ l - j)
      (fun j hj ↦ by
        rcases Finset.mem_Ico.mp hj with ⟨_, hjl⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := (Finset.mem_Ico.mp hj₁).2; have := (Finset.mem_Ico.mp hj₂).2; omega)
      (fun k hk ↦ by
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkl⟩
        exact ⟨l - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        have hjl := (Finset.mem_Ico.mp hj).2
        rw [show l + 1 - (l - j) = j + 1 by omega, shiftedLevelCard_succ])
  rw [hprod_div, hnum, hden, ← Finset.prod_div_distrib, map_prod]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkl⟩
  by_cases htop : k = l + 1
  · subst htop
    have h0 : l + 1 - (l + 1) = 0 := Nat.sub_self _
    have h1 : l + 2 - (l + 1) = 1 := by omega
    rw [h0, h1, shiftedLevelCard_zero, shiftedLevelCard_succ, levelCard_zero,
      pow_zero, pow_one, div_one, balancedTreeExp_succ_self, pow_one]
  · have hkl' : k ≤ l := by omega
    have hle_exp : shiftedLevelCard l c (l + 1 - k) ≤ shiftedLevelCard l c (l + 2 - k) := by
      rw [show l + 2 - k = (l + 1 - k) + 1 by omega,
        show l + 1 - k = (l - k) + 1 by omega, shiftedLevelCard_succ, shiftedLevelCard_succ]
      exact levelCard_mono (Nat.le_succ _) (by omega)
    have hbase_ne : φ (P k) ≠ 0 := (map_ne_zero_iff _ hinj).mpr (hPne k hkl')
    rw [div_eq_mul_inv, ← pow_sub₀ _ hbase_ne hle_exp, ← balancedTreeExp_def, map_pow]

/-- Deduction of the Rojo–Soto adjacency characteristic polynomial factorization over any integral
domain `R` via telescoping products of `balancedAdjRatFunc`. -/
theorem charpoly_adjMatrix_of_isBalancedTree_via_ratFunc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c)
    (R : Type*) [CommRing R] [IsDomain R] :
    (G.adjMatrix R).charpoly =
      ∏ j ∈ Finset.Icc 1 (l + 1), (balancedTreePoly R l c j) ^ (balancedTreeExp l c j) := by
  refine IsFractionRing.injective R[X] (RatFunc R) ?_
  rw [charpoly_adjMatrix_eq_prod_balancedAdjRatFunc hG hbal R]
  exact (algebraMap_prod_pow_balancedTreeExp_eq_prod_div l c (balancedTreePoly R l c)
    (balancedTreePoly_zero R l c) (fun k hk ↦ balancedTreePoly_ne_zero R l c (by omega))
    (balancedAdjRatFunc R l c) (fun _ hj ↦ balancedAdjRatFunc_eq_div R l c hj)).symm

/-- Recurrence polynomials `Y_j(X)` for the Laplacian characteristic polynomial of a nontrivial
balanced tree of height `l` (`1 ≤ l`) with branching vector `c : Fin l → ℕ+`, defined by
`Y_0 = 1`, `Y_1 = X - 1`, `Y_{j+2} = (X - C (c_{l-1-j} + 1)) * Y_{j+1} - C (c_{l-1-j}) * Y_j`
for `j + 1 < l`, `Y_{l+1} = (X - C (c_0)) * Y_l - C (c_0) * Y_{l-1}`, and `0` above `l + 1`. -/
noncomputable def lapBalancedTreePoly (R : Type*) [CommRing R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) : ℕ → R[X]
  | 0 => 1
  | 1 => Polynomial.X - 1
  | j + 2 =>
    if h : j + 1 < l then
      (Polynomial.X - Polynomial.C (((c ⟨l - 1 - j, by omega⟩ : ℕ) + 1 : ℕ) : R)) *
          lapBalancedTreePoly R l c hl (j + 1) -
        Polynomial.C ((c ⟨l - 1 - j, by omega⟩ : ℕ) : R) * lapBalancedTreePoly R l c hl j
    else if j + 1 = l then
      (Polynomial.X - Polynomial.C ((c ⟨0, hl⟩ : ℕ) : R)) *
          lapBalancedTreePoly R l c hl (j + 1) -
        Polynomial.C ((c ⟨0, hl⟩ : ℕ) : R) * lapBalancedTreePoly R l c hl j
    else 0

/-- Base case `Y_0 = 1` of `lapBalancedTreePoly`. -/
@[simp]
theorem lapBalancedTreePoly_zero (R : Type*) [CommRing R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) :
    lapBalancedTreePoly R l c hl 0 = 1 := by
  rfl

/-- Base case `Y_1 = X - 1` of `lapBalancedTreePoly`. -/
@[simp]
theorem lapBalancedTreePoly_one (R : Type*) [CommRing R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) :
    lapBalancedTreePoly R l c hl 1 = Polynomial.X - 1 := by
  rfl

/-- Interior three-term recurrence for `lapBalancedTreePoly R l c hl (j + 2)` when `j + 1 < l`. -/
theorem lapBalancedTreePoly_add_two_of_lt (R : Type*) [CommRing R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) {j : ℕ} (h : j + 1 < l) :
    lapBalancedTreePoly R l c hl (j + 2) =
      (Polynomial.X - Polynomial.C (((c ⟨l - 1 - j, by omega⟩ : ℕ) + 1 : ℕ) : R)) *
          lapBalancedTreePoly R l c hl (j + 1) -
        Polynomial.C ((c ⟨l - 1 - j, by omega⟩ : ℕ) : R) * lapBalancedTreePoly R l c hl j :=
  dite_eq_left h

/-- Top three-term recurrence for `lapBalancedTreePoly R l c hl (l + 1)`. -/
theorem lapBalancedTreePoly_succ_self (R : Type*) [CommRing R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) :
    lapBalancedTreePoly R l c hl (l + 1) =
      (Polynomial.X - Polynomial.C ((c ⟨0, hl⟩ : ℕ) : R)) * lapBalancedTreePoly R l c hl l -
        Polynomial.C ((c ⟨0, hl⟩ : ℕ) : R) * lapBalancedTreePoly R l c hl (l - 1) := by
  have hidx : l + 1 = (l - 1) + 2 := by omega
  have h1 : (l - 1) + 1 = l := by omega
  have hnlt : ¬ ((l - 1) + 1 < l) := by omega
  rw [hidx, lapBalancedTreePoly, dite_eq_right hnlt, ite_eq_left h1, h1]

/-- Above index `l + 1`, `lapBalancedTreePoly` vanishes. -/
theorem lapBalancedTreePoly_add_two_of_le (R : Type*) [CommRing R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) {j : ℕ} (h : l ≤ j) :
    lapBalancedTreePoly R l c hl (j + 2) = 0 := by
  rw [lapBalancedTreePoly, dite_eq_right (by omega), ite_eq_right (by omega)]

/-- Base-change compatibility of `lapBalancedTreePoly` along any ring homomorphism `f : R →+* S`.
-/
@[simp]
theorem map_lapBalancedTreePoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) (k : ℕ) :
    (lapBalancedTreePoly R l c hl k).map f = lapBalancedTreePoly S l c hl k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | j + 2 =>
      by_cases hlt : j + 1 < l
      · rw [lapBalancedTreePoly_add_two_of_lt R l c hl hlt,
          lapBalancedTreePoly_add_two_of_lt S l c hl hlt]
        simp [ih (j + 1) (by omega), ih j (by omega)]
      · by_cases heq : j + 1 = l
        · have hL : lapBalancedTreePoly R l c hl (j + 2) =
              (Polynomial.X - Polynomial.C ((c ⟨0, hl⟩ : ℕ) : R)) *
                  lapBalancedTreePoly R l c hl (j + 1) -
                Polynomial.C ((c ⟨0, hl⟩ : ℕ) : R) * lapBalancedTreePoly R l c hl j := by
            rw [lapBalancedTreePoly, dite_eq_right hlt, ite_eq_left heq]
          have hS : lapBalancedTreePoly S l c hl (j + 2) =
              (Polynomial.X - Polynomial.C ((c ⟨0, hl⟩ : ℕ) : S)) *
                  lapBalancedTreePoly S l c hl (j + 1) -
                Polynomial.C ((c ⟨0, hl⟩ : ℕ) : S) * lapBalancedTreePoly S l c hl j := by
            rw [lapBalancedTreePoly, dite_eq_right hlt, ite_eq_left heq]
          rw [hL, hS]
          simp [ih (j + 1) (by omega), ih j (by omega)]
        · rw [lapBalancedTreePoly_add_two_of_le R l c hl (by omega),
            lapBalancedTreePoly_add_two_of_le S l c hl (by omega), Polynomial.map_zero]

private lemma monic_and_natDegree_lapBalancedTreePoly (R : Type*) [CommRing R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) :
    ∀ k ≤ l + 1, (lapBalancedTreePoly R l c hl k).Monic ∧
      (∀ [Nontrivial R], (lapBalancedTreePoly R l c hl k).natDegree = k) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact ⟨Polynomial.monic_one, fun {_} ↦ Polynomial.natDegree_one⟩
    | 1 => exact ⟨Polynomial.monic_X_sub_C 1, fun {_} ↦ Polynomial.natDegree_X_sub_C 1⟩
    | j + 2 =>
      obtain ⟨h1m, h1d⟩ := ih (j + 1) (by omega) (by omega)
      obtain ⟨_, h0d⟩ := ih j (by omega) (by omega)
      have hstep (a b : R) :
          ((Polynomial.X - Polynomial.C a) * lapBalancedTreePoly R l c hl (j + 1) -
              Polynomial.C b * lapBalancedTreePoly R l c hl j).Monic ∧
            (∀ [Nontrivial R],
              ((Polynomial.X - Polynomial.C a) * lapBalancedTreePoly R l c hl (j + 1) -
                Polynomial.C b * lapBalancedTreePoly R l c hl j).natDegree = j + 2) := by
        have hlin_m :
            ((Polynomial.X - Polynomial.C a) * lapBalancedTreePoly R l c hl (j + 1)).Monic :=
          (Polynomial.monic_X_sub_C a).mul h1m
        have hlin_d [Nontrivial R] :
            ((Polynomial.X - Polynomial.C a) * lapBalancedTreePoly R l c hl (j + 1)).natDegree =
              j + 2 := by
          rw [(Polynomial.monic_X_sub_C a).natDegree_mul h1m, Polynomial.natDegree_X_sub_C,
            h1d, add_comm]
        have hdeg [Nontrivial R] :
            (Polynomial.C b * lapBalancedTreePoly R l c hl j).natDegree <
              ((Polynomial.X - Polynomial.C a) *
                lapBalancedTreePoly R l c hl (j + 1)).natDegree := by
          rw [hlin_d]
          have := (Polynomial.natDegree_C_mul_le b (lapBalancedTreePoly R l c hl j)).trans h0d.le
          omega
        refine ⟨?_, ?_⟩
        · rcases subsingleton_or_nontrivial R with _ | hnt
          · exact Polynomial.monic_of_subsingleton _
          · exact hlin_m.sub_of_left (Polynomial.degree_lt_degree (@hdeg hnt))
        · intro _
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg, hlin_d]
      by_cases hlt : j + 1 < l
      · rw [lapBalancedTreePoly_add_two_of_lt R l c hl hlt]; exact hstep _ _
      · have heq : j + 1 = l := by omega
        have hL : lapBalancedTreePoly R l c hl (j + 2) =
            (Polynomial.X - Polynomial.C ((c ⟨0, hl⟩ : ℕ) : R)) *
                lapBalancedTreePoly R l c hl (j + 1) -
              Polynomial.C ((c ⟨0, hl⟩ : ℕ) : R) * lapBalancedTreePoly R l c hl j := by
          rw [lapBalancedTreePoly, dite_eq_right hlt, ite_eq_left heq]
        rw [hL]; exact hstep _ _

/-- For every `k ≤ l + 1`, `lapBalancedTreePoly R l c hl k` is monic. -/
theorem monic_lapBalancedTreePoly (R : Type*) [CommRing R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) {k : ℕ} (hk : k ≤ l + 1) :
    (lapBalancedTreePoly R l c hl k).Monic :=
  (monic_and_natDegree_lapBalancedTreePoly R l c hl k hk).1

/-- Over any nontrivial commutative ring `R`, `lapBalancedTreePoly R l c hl k` has exact degree `k`
for all `k ≤ l + 1`. -/
theorem natDegree_lapBalancedTreePoly (R : Type*) [CommRing R] [Nontrivial R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) {k : ℕ} (hk : k ≤ l + 1) :
    (lapBalancedTreePoly R l c hl k).natDegree = k :=
  (monic_and_natDegree_lapBalancedTreePoly R l c hl k hk).2

/-- Over any nontrivial commutative ring `R`, `lapBalancedTreePoly R l c hl k` is nonzero for all
`k ≤ l + 1`. -/
theorem lapBalancedTreePoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) {k : ℕ} (hk : k ≤ l + 1) :
    lapBalancedTreePoly R l c hl k ≠ 0 :=
  (monic_lapBalancedTreePoly R l c hl hk).ne_zero

private lemma balancedLapRatFunc_eq_div_aux (R : Type*) [CommRing R] [IsDomain R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) :
    ∀ (k : ℕ) {j : ℕ}, j ≤ l → l - j = k →
      balancedLapRatFunc R l c hl j =
        algebraMap R[X] (RatFunc R) (lapBalancedTreePoly R l c hl (l + 1 - j)) /
          algebraMap R[X] (RatFunc R) (lapBalancedTreePoly R l c hl (l - j))
  | 0, j, hjl, hk => by
    have hj : j = l := by omega
    subst hj
    simp [lapBalancedTreePoly_one, lapBalancedTreePoly_zero, RatFunc.algebraMap_X]
  | k + 1, j, hjl, hk => by
    have hjlt : j < l := by omega
    have ih := balancedLapRatFunc_eq_div_aux R l c hl k (j := j + 1) (by omega) (by omega)
    rw [show l + 1 - (j + 1) = l - j by omega, show l - (j + 1) = l - 1 - j by omega] at ih
    have hinj := IsFractionRing.injective R[X] (RatFunc R)
    have hne1 : algebraMap R[X] (RatFunc R) (lapBalancedTreePoly R l c hl (l - j)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (lapBalancedTreePoly_ne_zero R l c hl (by omega))
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [Nat.sub_zero] at ih hne1 ⊢
      rw [balancedLapRatFunc_zero R l c hl, ih, lapBalancedTreePoly_succ_self R l c hl]
      simp only [map_sub, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [div_div_eq_mul_div, sub_div' hne1]
    · have hrec :
          lapBalancedTreePoly R l c hl (l + 1 - j) =
            (Polynomial.X - Polynomial.C (((c ⟨j, hjlt⟩ : ℕ) + 1 : ℕ) : R)) *
                lapBalancedTreePoly R l c hl (l - j) -
              Polynomial.C ((c ⟨j, hjlt⟩ : ℕ) : R) *
                lapBalancedTreePoly R l c hl (l - 1 - j) := by
        have h0 := lapBalancedTreePoly_add_two_of_lt R l c hl (j := l - 1 - j) (by omega)
        have hidx : (⟨l - 1 - (l - 1 - j), by omega⟩ : Fin l) = ⟨j, hjlt⟩ := by
          apply Fin.ext; dsimp only; omega
        simp_rw [hidx] at h0
        rw [show l - 1 - j + 2 = l + 1 - j by omega, show l - 1 - j + 1 = l - j by omega] at h0
        exact h0
      rw [balancedLapRatFunc_of_pos_of_lt R c hl hj0 hjlt, ih, hrec]
      simp only [map_sub, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [div_div_eq_mul_div, sub_div' hne1]

/-- Polynomial quotient representation $\mathcal{H}_j = Y_{l + 1 - j} / Y_{l - j}$ for all
`j ≤ l`. -/
theorem balancedLapRatFunc_eq_div (R : Type*) [CommRing R] [IsDomain R]
    (l : ℕ) (c : Fin l → ℕ+) (hl : 1 ≤ l) {j : ℕ} (hj : j ≤ l) :
    balancedLapRatFunc R l c hl j =
      algebraMap R[X] (RatFunc R) (lapBalancedTreePoly R l c hl (l + 1 - j)) /
        algebraMap R[X] (RatFunc R) (lapBalancedTreePoly R l c hl (l - j)) :=
  balancedLapRatFunc_eq_div_aux R l c hl (l - j) hj rfl

private lemma charpoly_lapMatrix_of_isBalancedTree_int {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) (hl : 1 ≤ l) :
    (G.lapMatrix ℤ).charpoly =
      ∏ j ∈ Finset.Icc 1 (l + 1), (lapBalancedTreePoly ℤ l c hl j) ^ (balancedTreeExp l c j) := by
  refine IsFractionRing.injective ℤ[X] (RatFunc ℤ) ?_
  rw [charpoly_lapMatrix_eq_prod_balancedLapRatFunc hG hbal hl ℤ]
  exact (algebraMap_prod_pow_balancedTreeExp_eq_prod_div l c (lapBalancedTreePoly ℤ l c hl)
    (lapBalancedTreePoly_zero ℤ l c hl) (fun k hk ↦ lapBalancedTreePoly_ne_zero ℤ l c hl (by omega))
    (balancedLapRatFunc ℤ l c hl) (fun _ hj ↦ balancedLapRatFunc_eq_div ℤ l c hl hj)).symm

/-- **Laplacian characteristic polynomial factorization** for any finite nontrivial balanced tree
`(G, hG, o)` (`1 ≤ l`) over an arbitrary commutative ring `R`. -/
theorem charpoly_lapMatrix_of_isBalancedTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) (hl : 1 ≤ l)
    (R : Type*) [CommRing R] :
    (G.lapMatrix R).charpoly =
      ∏ j ∈ Finset.Icc 1 (l + 1), (lapBalancedTreePoly R l c hl j) ^ (balancedTreeExp l c j) := by
  have hmap : (G.lapMatrix ℤ).map (Int.castRingHom R) = G.lapMatrix R := by
    ext u v
    simp only [Matrix.map_apply, lapMatrix, degMatrix, adjMatrix_apply, Matrix.sub_apply,
      Matrix.diagonal_apply]
    by_cases huv : u = v <;> split_ifs <;> simp
  rw [← hmap, Matrix.charpoly_map, charpoly_lapMatrix_of_isBalancedTree_int hG hbal hl,
    Polynomial.map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Polynomial.map_pow, map_lapBalancedTreePoly]

/-- Concrete claw witness `l = 1`, `c = ![3]` (`K_{1,3}` on `4` vertices): over every commutative
ring `R`, `((balancedTree 1 ![3]).lapMatrix R).charpoly = (X * (X - 4)) * (X - 1) ^ 2`. -/
theorem charpoly_lapMatrix_balancedTree_one_three (R : Type*) [CommRing R] :
    ((balancedTree 1 ![3]).lapMatrix R).charpoly =
      (Polynomial.X * (Polynomial.X - 4)) * (Polynomial.X - 1) ^ 2 := by
  rw [charpoly_lapMatrix_of_isBalancedTree (balancedTree_isTree 1 ![3])
      (IsTree.isBalancedTree_balancedTree 1 ![3]) (le_refl 1) R,
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.prod_pair (by decide)]
  have hY2 : lapBalancedTreePoly R 1 ![3] (le_refl 1) 2 = Polynomial.X * (Polynomial.X - 4) := by
    rw [lapBalancedTreePoly_succ_self, lapBalancedTreePoly_one, lapBalancedTreePoly_zero]
    simp only [Fin.zero_eta, Matrix.cons_val_zero, PNat.val_ofNat, Nat.cast_ofNat, map_ofNat]
    ring
  have he1 : balancedTreeExp 1 ![3] 1 = 2 := by
    rw [balancedTreeExp_of_le (le_refl 1)]; simp [levelCard_succ_of_lt]
  rw [lapBalancedTreePoly_one, hY2, he1, balancedTreeExp_succ_self, pow_one, mul_comm]

end BalancedPolyFactorizations

/-! ### 4. Distinct Real Adjacency Eigenvalues via Active Levels -/

section BalancedDistinctSpectrum

/-- Characterization of active polynomial levels $\Phi$ for a balanced tree of height `l` with
branching vector `c : Fin l → ℕ+`: `j ∈ balancedTreeActiveLevels l c` iff `j = l + 1` or
`1 ≤ j ≤ l` with `1 < (c ⟨l - j, _⟩ : ℕ)`. -/
theorem mem_balancedTreeActiveLevels_iff_eq_or_gt_one {l : ℕ} {c : Fin l → ℕ+} {j : ℕ} :
    j ∈ balancedTreeActiveLevels l c ↔
      j = l + 1 ∨ ∃ (hj1 : 1 ≤ j) (hjl : j ≤ l), 1 < (c ⟨l - j, by omega⟩ : ℕ) := by
  rw [mem_balancedTreeActiveLevels_iff, balancedTreeExp_pos_iff]
  constructor
  · rintro ⟨_, _, rfl | ⟨⟨hj1, hjl⟩, hne⟩⟩
    · exact Or.inl rfl
    · have hpos := (c ⟨l - j, by omega⟩).pos
      exact Or.inr ⟨hj1, hjl, by omega⟩
  · rintro (rfl | ⟨hj1, hjl, hgt⟩)
    · exact ⟨by omega, le_rfl, Or.inl rfl⟩
    · exact ⟨hj1, by omega, Or.inr ⟨⟨hj1, hjl⟩, by omega⟩⟩

/-- Explicit finite-set representation
$\Phi = \{l + 1\} \cup \{1 \le j \le l \mid 1 < c_{l - j}\}$ of `balancedTreeActiveLevels l c`.
-/
theorem balancedTreeActiveLevels_eq_insert_filter (l : ℕ) (c : Fin l → ℕ+) :
    balancedTreeActiveLevels l c =
      insert (l + 1) ((Finset.Icc 1 l).filter fun j ↦
        if h : 1 ≤ j ∧ j ≤ l then 1 < (c ⟨l - j, by omega⟩ : ℕ) else False) := by
  ext j
  rw [mem_balancedTreeActiveLevels_iff_eq_or_gt_one, Finset.mem_insert, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · rintro (rfl | ⟨hj1, hjl, hgt⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨hj1, hjl⟩, by rw [dite_eq_left ⟨hj1, hjl⟩]; exact hgt⟩
  · rintro (rfl | ⟨⟨hj1, hjl⟩, hgt⟩)
    · exact Or.inl rfl
    · rw [dite_eq_left ⟨hj1, hjl⟩] at hgt
      exact Or.inr ⟨hj1, hjl, hgt⟩

/-- Exact distinct real adjacency eigenvalue set $\sigma^*(T)$ of a finite balanced tree
`(G, hG, o)`, expressed as the union of real root sets of `balancedTreePoly ℝ l c j` over the
explicit active index set $\Phi = \{l + 1\} \cup \{1 \le j \le l \mid 1 < c_{l - j}\}$. -/
theorem range_adjEigenvalues_of_isBalancedTree_eq_iUnion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) :
    Set.range G.adjEigenvalues =
      ⋃ j ∈ insert (l + 1) ((Finset.Icc 1 l).filter fun j ↦
        if h : 1 ≤ j ∧ j ≤ l then 1 < (c ⟨l - j, by omega⟩ : ℕ) else False),
        {x : ℝ | (balancedTreePoly ℝ l c j).eval x = 0} := by
  ext x
  have hmem_roots : x ∈ Set.range G.adjEigenvalues ↔ x ∈ ((G.adjMatrix ℝ).charpoly).roots := by
    rw [G.roots_charpoly_adjMatrix_real]
    simp only [Set.mem_range, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  rw [← balancedTreeActiveLevels_eq_insert_filter l c]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [hmem_roots, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
    charpoly_adjMatrix_of_isBalancedTree_via_ratFunc hG hbal ℝ, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_Icc, Polynomial.eval_pow, pow_eq_zero_iff',
    mem_balancedTreeActiveLevels_iff]
  constructor
  · rintro ⟨j, ⟨hj1, hjl⟩, hroot, hexp⟩
    exact ⟨j, ⟨hj1, hjl, Nat.pos_of_ne_zero hexp⟩, hroot⟩
  · rintro ⟨j, ⟨hj1, hjl, hexp⟩, hroot⟩
    exact ⟨j, ⟨hj1, hjl⟩, hroot, hexp.ne'⟩

/-- Exact real root set of the Laplacian characteristic polynomial (equivalently, the distinct
Laplacian eigenvalues) of any finite nontrivial balanced tree `(G, hG, o)` (`1 ≤ l`), expressed as
the union of real root sets of `lapBalancedTreePoly ℝ l c hl j` over the active level indices
`j ∈ balancedTreeActiveLevels l c`. -/
theorem lapMatrix_charpoly_rootSet_of_isBalancedTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    {c : Fin l → ℕ+} (hbal : hG.IsBalancedTree o l c) (hl : 1 ≤ l) :
    {x : ℝ | ((G.lapMatrix ℝ).charpoly).eval x = 0} =
      ⋃ j ∈ balancedTreeActiveLevels l c,
        {x : ℝ | (lapBalancedTreePoly ℝ l c hl j).eval x = 0} := by
  ext x
  rw [charpoly_lapMatrix_of_isBalancedTree hG hbal hl ℝ]
  simp only [Set.mem_ofPred_eq, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.mem_Icc,
    Polynomial.eval_pow, pow_eq_zero_iff', Set.mem_iUnion, mem_balancedTreeActiveLevels_iff]
  constructor
  · rintro ⟨j, ⟨hj1, hjl⟩, hroot, hexp⟩
    exact ⟨j, ⟨hj1, hjl, Nat.pos_of_ne_zero hexp⟩, hroot⟩
  · rintro ⟨j, ⟨hj1, hjl, hexp⟩, hroot⟩
    exact ⟨j, ⟨hj1, hjl⟩, hroot, hexp.ne'⟩

end BalancedDistinctSpectrum

end Papers.arxiv_2203_00090
