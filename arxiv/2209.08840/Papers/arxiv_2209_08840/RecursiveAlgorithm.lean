module

/- Source paper attribution (adapted work):
   Adapted from: Ivan Jokić and Piet Van Mieghem, "Number of paths in a graph",
   arXiv:2209.08840 (v1), https://arxiv.org/abs/2209.08840.
   Copyright (c) 2022 Ivan Jokić and Piet Van Mieghem, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2209_08840.WalkMatrices

/-!
# Recursive Path-Counting Algorithm

Formalization of Section 6 of Ivan Jokić and Piet Van Mieghem, *Number of paths in a graph*
(`arXiv:2209.08840v1`).

## Main declarations

- **Vertex-edge deletion and recursive DFS path counting**:
  `Papers.arxiv_2209_08840.deleteVertexEdges`,
  `Papers.arxiv_2209_08840.deleteVertexEdges_def`,
  `Papers.arxiv_2209_08840.deleteVertexEdges_apply`,
  `Papers.arxiv_2209_08840.computePathsDelta`,
  `Papers.arxiv_2209_08840.computePathsDelta_def`,
  `Papers.arxiv_2209_08840.computePathsDelta_eq_zero_of_le`,
  `Papers.arxiv_2209_08840.computePathsDelta_at_succ`,
  `Papers.arxiv_2209_08840.computePaths`,
  `Papers.arxiv_2209_08840.computePaths_def`,
  `Papers.arxiv_2209_08840.computePaths_eq_add_computePathsDelta`.
- **Driver and exact correctness**:
  `Papers.arxiv_2209_08840.determinePaths`,
  `Papers.arxiv_2209_08840.determinePaths_def`,
  `Papers.arxiv_2209_08840.determinePaths_apply`,
  `Papers.arxiv_2209_08840.determinePathsFin`,
  `Papers.arxiv_2209_08840.determinePathsFin_def`,
  `Papers.arxiv_2209_08840.determinePathsFin_apply`,
  `Papers.arxiv_2209_08840.maskedAdjMatrix`,
  `Papers.arxiv_2209_08840.maskedAdjMatrix_def`,
  `Papers.arxiv_2209_08840.maskedAdjMatrix_apply`,
  `Papers.arxiv_2209_08840.maskedAdjMatrix_empty`,
  `Papers.arxiv_2209_08840.deleteVertexEdges_maskedAdjMatrix`,
  `Papers.arxiv_2209_08840.computePathsDelta_maskedAdjMatrix_eq_card`,
  `Papers.arxiv_2209_08840.computePathsDelta_maskedAdjMatrix_eq_induce_pathMatrix`,
  `Papers.arxiv_2209_08840.pathMatrix_eq_zero_of_card_le`,
  `Papers.arxiv_2209_08840.determinePaths_eq_pathMatrix`,
  `Papers.arxiv_2209_08840.determinePathsFin_eq_pathMatrix`,
  `Papers.arxiv_2209_08840.determinePaths_eq_zero_of_card_le`.

## Source correspondence

Corresponds to `20220919_Network_Paths_ArXiv.tex`
(`arXiv:2209.08840v1`), Section 6:
-  (`ComputePaths`): `Papers.arxiv_2209_08840.deleteVertexEdges`,
  `Papers.arxiv_2209_08840.computePathsDelta`, `Papers.arxiv_2209_08840.computePaths`,
  `Papers.arxiv_2209_08840.computePaths_eq_add_computePathsDelta`.
-  (`DeterminePaths`): `Papers.arxiv_2209_08840.determinePaths`,
  `Papers.arxiv_2209_08840.determinePathsFin`,
  `Papers.arxiv_2209_08840.computePathsDelta_maskedAdjMatrix_eq_card`,
  `Papers.arxiv_2209_08840.determinePaths_eq_pathMatrix`,
  `Papers.arxiv_2209_08840.determinePathsFin_eq_pathMatrix`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2209_08840

/-! ### 1. Vertex-Edge Deletion and Recursive Path Counting -/

section RecursiveProcedure

/-- Zeroes out row `v` and column `v` of a `ℕ`-valued adjacency matrix `A`, deleting all edges
incident to `v`. -/
@[expose] def deleteVertexEdges {V : Type*} [DecidableEq V] (A : Matrix V V ℕ) (v : V) :
    Matrix V V ℕ :=
  Matrix.of fun x y ↦ if x = v ∨ y = v then 0 else A x y

/-- Definitional unfolding of `deleteVertexEdges`. -/
theorem deleteVertexEdges_def {V : Type*} [DecidableEq V] (A : Matrix V V ℕ) (v : V) :
    deleteVertexEdges A v = Matrix.of fun x y ↦ if x = v ∨ y = v then 0 else A x y := rfl

/-- Entrywise evaluation of `deleteVertexEdges`. -/
@[simp, grind =]
theorem deleteVertexEdges_apply {V : Type*} [DecidableEq V] (A : Matrix V V ℕ) (v x y : V) :
    deleteVertexEdges A v x y = if x = v ∨ y = v then 0 else A x y := rfl

/-- Net increment added to the node-based path table `T` by a single recursive call starting at
destination vertex `n_k` with current hopcount `k`. -/
@[expose] def computePathsDelta {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℕ)
    (n_k : V) (k : ℕ) : ℕ → V → ℕ :=
  let k' := k + 1
  let nbrs := Finset.univ.filter fun j ↦ A n_k j = 1
  let base := fun len j ↦ if len = k' ∧ j ∈ nbrs then 1 else 0
  let A' := deleteVertexEdges A n_k
  if nbrs = ∅ ∨ Fintype.card V - 1 ≤ k' then base
  else base + ∑ j ∈ nbrs, computePathsDelta A' j k'
termination_by Fintype.card V - 1 - k
decreasing_by
  simp only [not_or, not_le] at *
  omega

/-- One-step recursive unfolding of `computePathsDelta`. -/
theorem computePathsDelta_def {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℕ)
    (n_k : V) (k : ℕ) :
    computePathsDelta A n_k k =
      let k' := k + 1
      let nbrs := Finset.univ.filter fun j ↦ A n_k j = 1
      let base := fun len j ↦ if len = k' ∧ j ∈ nbrs then 1 else 0
      let A' := deleteVertexEdges A n_k
      if nbrs = ∅ ∨ Fintype.card V - 1 ≤ k' then base
      else base + ∑ j ∈ nbrs, computePathsDelta A' j k' := by
  rw [computePathsDelta]

/-- For any target length `len ≤ k`, `computePathsDelta A n_k k len dst` vanishes. -/
theorem computePathsDelta_eq_zero_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℕ) (n_k : V) {k len : ℕ} (hlen : len ≤ k) (dst : V) :
    computePathsDelta A n_k k len dst = 0 := by
  suffices h : ∀ m : ℕ, ∀ (A : Matrix V V ℕ) (n_k : V) (k : ℕ),
      Fintype.card V - 1 - k = m → len ≤ k → computePathsDelta A n_k k len dst = 0 from
    h (Fintype.card V - 1 - k) A n_k k rfl hlen
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A n_k k hm hle
    rw [computePathsDelta_def]
    dsimp only
    split_ifs with hstop
    · simp [show len ≠ k + 1 by omega]
    · simp only [not_or, not_le] at hstop
      simp only [Pi.add_apply, Finset.sum_apply, show len ≠ k + 1 by omega, false_and, ↓reduceIte,
        zero_add]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact ih (Fintype.card V - 1 - (k + 1)) (by omega) _ j (k + 1) rfl (by omega)

/-- Evaluating `computePathsDelta A n_k k` at hopcount `k + 1` records only the
one-step neighbors `{dst | A n_k dst = 1}`. -/
@[simp, grind =]
theorem computePathsDelta_at_succ {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℕ)
    (n_k : V) (k : ℕ) (dst : V) :
    computePathsDelta A n_k k (k + 1) dst = if A n_k dst = 1 then 1 else 0 := by
  rw [computePathsDelta_def]
  dsimp only
  by_cases hstop : (Finset.univ.filter fun j ↦ A n_k j = 1) = ∅ ∨ Fintype.card V - 1 ≤ k + 1
  · simp only [hstop, ↓reduceIte]
    simp
  · simp only [hstop, ↓reduceIte, Pi.add_apply, Finset.sum_apply]
    rw [Finset.sum_eq_zero, add_zero]
    · simp
    · intro j _
      exact computePathsDelta_eq_zero_of_le _ j le_rfl dst

/-- Sequential list-traversal version of the recursive path-counting procedure, threading the
node-based path table `T` through `(order.filter fun j ↦ A n_k j = 1)` via `List.foldl`. -/
@[expose] def computePaths {V : Type*} [Fintype V] [DecidableEq V] (T : ℕ → V → ℕ)
    (A : Matrix V V ℕ) (n_k : V) (k : ℕ) (order : List V) : ℕ → V → ℕ :=
  let k' := k + 1
  let nbrs := order.filter fun j ↦ A n_k j = 1
  let T₁ := fun len j ↦ if len = k' ∧ j ∈ nbrs then T len j + 1 else T len j
  let A' := deleteVertexEdges A n_k
  if nbrs.isEmpty ∨ Fintype.card V - 1 ≤ k' then T₁
  else nbrs.foldl (fun acc j ↦ computePaths acc A' j k' order) T₁
termination_by Fintype.card V - 1 - k
decreasing_by
  simp only [not_or, not_le] at *
  omega

/-- One-step recursive unfolding of `computePaths`. -/
theorem computePaths_def {V : Type*} [Fintype V] [DecidableEq V] (T : ℕ → V → ℕ)
    (A : Matrix V V ℕ) (n_k : V) (k : ℕ) (order : List V) :
    computePaths T A n_k k order =
      let k' := k + 1
      let nbrs := order.filter fun j ↦ A n_k j = 1
      let T₁ := fun len j ↦ if len = k' ∧ j ∈ nbrs then T len j + 1 else T len j
      let A' := deleteVertexEdges A n_k
      if nbrs.isEmpty ∨ Fintype.card V - 1 ≤ k' then T₁
      else nbrs.foldl (fun acc j ↦ computePaths acc A' j k' order) T₁ := by
  rw [computePaths]

private lemma foldl_add_fun {α M : Type*} [AddCommMonoid M] (xs : List α) (g : M → α → M)
    (f : α → M) (hg : ∀ acc x, x ∈ xs → g acc x = acc + f x) (init : M) :
    xs.foldl g init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (fun acc y hy ↦ hg acc y (List.mem_cons_of_mem x hy)) (g init x),
      hg init x List.mem_cons_self, add_assoc]

/-- For every duplicate-free complete vertex enumeration `order`, the sequential list-traversal
procedure `computePaths` adds `computePathsDelta A n_k k` to the input table `T`. -/
theorem computePaths_eq_add_computePathsDelta {V : Type*} [Fintype V] [DecidableEq V]
    {T : ℕ → V → ℕ} {A : Matrix V V ℕ} {n_k : V} {k : ℕ} {order : List V}
    (horder : order.Nodup ∧ ∀ v : V, v ∈ order) :
    computePaths T A n_k k order = T + computePathsDelta A n_k k := by
  suffices h : ∀ m : ℕ, ∀ (T : ℕ → V → ℕ) (A : Matrix V V ℕ) (n_k : V) (k : ℕ),
      Fintype.card V - 1 - k = m → computePaths T A n_k k order = T + computePathsDelta A n_k k from
    h (Fintype.card V - 1 - k) T A n_k k rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T A n_k k hm
    rw [computePaths_def, computePathsDelta_def]
    dsimp only
    set nbrsList : List V := order.filter fun j ↦ A n_k j = 1
    set nbrsSet : Finset V := Finset.univ.filter fun j ↦ A n_k j = 1
    have hmem : ∀ j : V, j ∈ nbrsList ↔ j ∈ nbrsSet := by
      intro j
      simp [nbrsList, nbrsSet, horder.2 j]
    have hnodup : nbrsList.Nodup := horder.1.filter _
    have htofin : nbrsList.toFinset = nbrsSet := by
      ext j
      simpa using hmem j
    have hempty : nbrsList.isEmpty ↔ nbrsSet = ∅ := by
      rw [List.isEmpty_iff, ← htofin]
      simp [Finset.ext_iff, List.eq_nil_iff_forall_not_mem]
    have hT1 :
        (fun len j ↦ if len = k + 1 ∧ j ∈ nbrsList then T len j + 1 else T len j) =
          T + fun len j ↦ if len = k + 1 ∧ j ∈ nbrsSet then 1 else 0 := by
      ext len j
      by_cases hcond : len = k + 1 ∧ j ∈ nbrsSet
      · simp [hcond, (hmem j).mpr hcond.2]
      · have hcond' : ¬ (len = k + 1 ∧ j ∈ nbrsList) := by simpa [hmem j] using hcond
        simp [hcond, hcond']
    have hcond_iff :
        (nbrsList.isEmpty ∨ Fintype.card V - 1 ≤ k + 1) ↔
          (nbrsSet = ∅ ∨ Fintype.card V - 1 ≤ k + 1) := by
      simp [hempty]
    simp only [hcond_iff]
    by_cases hstop : nbrsSet = ∅ ∨ Fintype.card V - 1 ≤ k + 1
    · simp only [hstop, ↓reduceIte, hT1]
    · simp only [hstop, ↓reduceIte]
      simp only [not_or, not_le] at hstop
      have hfold :
          nbrsList.foldl (fun acc j ↦ computePaths acc (deleteVertexEdges A n_k) j (k + 1) order)
              (fun len j ↦ if len = k + 1 ∧ j ∈ nbrsList then T len j + 1 else T len j) =
            (T + fun len j ↦ if len = k + 1 ∧ j ∈ nbrsSet then 1 else 0) +
              (nbrsList.map fun j ↦
                computePathsDelta (deleteVertexEdges A n_k) j (k + 1)).sum := by
        rw [hT1]
        refine foldl_add_fun nbrsList _ _ (fun acc j _ ↦ ?_) _
        exact ih (Fintype.card V - 1 - (k + 1)) (by omega) acc (deleteVertexEdges A n_k) j (k + 1)
          rfl
      rw [hfold, ← List.sum_toFinset _ hnodup, htofin, add_assoc]

end RecursiveProcedure

/-! ### 2. Driver Procedure (`DeterminePaths`) -/

section Driver

/-- Matrix of length-`k` path counts computed by running `computePaths` from each
source vertex `i : V` along the vertex traversal order `order`. -/
@[expose] def determinePaths {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (order : List V) (k : ℕ) : Matrix V V ℕ :=
  Matrix.of fun i j ↦ computePaths (fun _ _ ↦ 0) (G.adjMatrix ℕ) i 0 order k j

/-- Definitional unfolding of `determinePaths`. -/
theorem determinePaths_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (order : List V) (k : ℕ) :
    determinePaths G order k =
      Matrix.of fun i j ↦ computePaths (fun _ _ ↦ 0) (G.adjMatrix ℕ) i 0 order k j := rfl

/-- Entrywise evaluation of `determinePaths`. -/
@[simp, grind =]
theorem determinePaths_apply {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (order : List V) (k : ℕ) (i j : V) :
    determinePaths G order k i j = computePaths (fun _ _ ↦ 0) (G.adjMatrix ℕ) i 0 order k j :=
  rfl

/-- Canonical computable `Fin n` specialization of `determinePaths` using
`List.finRange n`. -/
@[expose] def determinePathsFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    Matrix (Fin n) (Fin n) ℕ :=
  determinePaths G (List.finRange n) k

/-- Definitional unfolding of `determinePathsFin`. -/
theorem determinePathsFin_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    determinePathsFin G k = determinePaths G (List.finRange n) k := rfl

/-- Entrywise evaluation of `determinePathsFin`. -/
@[simp, grind =]
theorem determinePathsFin_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (i j : Fin n) :
    determinePathsFin G k i j = determinePaths G (List.finRange n) k i j := rfl

end Driver

/-! ### 3. Loop Invariant and Exact Correctness Theorem -/

section Correctness

/-- The adjacency matrix of `G` with all edges incident to vertices in `S` zeroed out. -/
def maskedAdjMatrix {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) : Matrix V V ℕ :=
  Matrix.of fun x y ↦ if x ∈ S ∨ y ∈ S then 0 else G.adjMatrix ℕ x y

/-- Definitional unfolding of `maskedAdjMatrix`. -/
theorem maskedAdjMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) :
    maskedAdjMatrix G S = Matrix.of fun x y ↦ if x ∈ S ∨ y ∈ S then 0 else G.adjMatrix ℕ x y := by
  simp only [maskedAdjMatrix]

/-- Entrywise evaluation of `maskedAdjMatrix`. -/
@[simp, grind =]
theorem maskedAdjMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (x y : V) :
    maskedAdjMatrix G S x y = if x ∈ S ∨ y ∈ S then 0 else G.adjMatrix ℕ x y := by
  simp only [maskedAdjMatrix, Matrix.of_apply]

/-- Masking the empty vertex set leaves `G.adjMatrix ℕ` unchanged. -/
@[simp]
theorem maskedAdjMatrix_empty {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    maskedAdjMatrix G ∅ = G.adjMatrix ℕ := by
  ext x y
  simp [maskedAdjMatrix_apply]

/-- Deleting edges incident to `v` from `maskedAdjMatrix G S` yields
`maskedAdjMatrix G (insert v S)`. -/
@[simp]
theorem deleteVertexEdges_maskedAdjMatrix {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (v : V) :
    deleteVertexEdges (maskedAdjMatrix G S) v = maskedAdjMatrix G (insert v S) := by
  ext x y
  simp only [deleteVertexEdges_apply, maskedAdjMatrix_apply, Finset.mem_insert]
  by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy]

private lemma maskedAdjMatrix_eq_one_iff {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] {S : Finset V} {x y : V} (hx : x ∉ S) :
    maskedAdjMatrix G S x y = 1 ↔ y ∉ S ∧ G.Adj x y := by
  rw [maskedAdjMatrix_apply, adjMatrix_apply]
  by_cases hy : y ∈ S
  · simp [hx, hy]
  · by_cases hadj : G.Adj x y <;> simp [hx, hy, hadj]

/-- Loop invariant for `computePathsDelta`: when the input adjacency matrix equals
`maskedAdjMatrix G S` for a visited set `S` of cardinality `k < Fintype.card V - 1` with `n_k ∉ S`,
and `k < len`, `computePathsDelta (maskedAdjMatrix G S) n_k k len dst` equals the number of
length-`(len - k)` simple paths in `G` from `n_k` to `dst` whose vertex support is disjoint from
`S`. -/
theorem computePathsDelta_maskedAdjMatrix_eq_card {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) (n_k : V) (hnk : n_k ∉ S) (k : ℕ)
    (hk_card : S.card = k) (hk_lt : k < Fintype.card V - 1) (len : ℕ) (hlen : k < len)
    (dst : V) :
    computePathsDelta (maskedAdjMatrix G S) n_k k len dst =
      ((pathFinset G (len - k) n_k dst).filter fun w ↦ ∀ v ∈ w.support, v ∉ S).card := by
  suffices h : ∀ m : ℕ, ∀ (S : Finset V) (n_k : V), n_k ∉ S → ∀ (k : ℕ), S.card = k →
      k < Fintype.card V - 1 → Fintype.card V - 1 - k = m → ∀ (len : ℕ), k < len → ∀ dst : V,
      computePathsDelta (maskedAdjMatrix G S) n_k k len dst =
        ((pathFinset G (len - k) n_k dst).filter fun w ↦ ∀ v ∈ w.support, v ∉ S).card from
    h (Fintype.card V - 1 - k) S n_k hnk k hk_card hk_lt rfl len hlen dst
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S n_k hnk k hk_card hk_lt hm len hlen dst
    by_cases hlen1 : len = k + 1
    · subst hlen1
      rw [computePathsDelta_at_succ, Nat.add_sub_cancel_left]
      simp only [maskedAdjMatrix_eq_one_iff G hnk]
      by_cases hcond : dst ∉ S ∧ G.Adj n_k dst
      · have hsingleton :
            ((pathFinset G 1 n_k dst).filter fun w ↦ ∀ v ∈ w.support, v ∉ S) =
              {Walk.cons hcond.2 Walk.nil} := by
          ext w
          simp only [Finset.mem_filter, mem_pathFinset_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hl⟩, _⟩
            cases w with
            | nil => simp at hl
            | cons hadj' w' =>
              simp only [Walk.length_cons] at hl
              have hw'0 : w'.length = 0 := by omega
              obtain rfl := Walk.eq_of_length_eq_zero hw'0
              cases w' with
              | nil => rfl
              | cons _ _ => simp at hl
          · rintro rfl
            refine ⟨⟨by simp [hcond.2.ne], by simp⟩, ?_⟩
            intro v hv
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hv
            rcases hv with rfl | rfl
            · exact hnk
            · exact hcond.1
        rw [hsingleton, Finset.card_singleton]
        simp [hcond]
      · have hempty :
            ((pathFinset G 1 n_k dst).filter fun w ↦ ∀ v ∈ w.support, v ∉ S) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          simp only [Finset.mem_filter, mem_pathFinset_iff] at hw
          cases w with
          | nil => simp at hw
          | cons hadj' w' =>
            simp only [Walk.length_cons] at hw
            have hw'0 : w'.length = 0 := by omega
            obtain rfl := Walk.eq_of_length_eq_zero hw'0
            exact hcond ⟨hw.2 _ (by simp), hadj'⟩
        rw [hempty, Finset.card_empty]
        simp [hcond]
    · have hlen2 : k + 2 ≤ len := by omega
      rw [computePathsDelta_def]
      dsimp only
      set nbrs : Finset V := Finset.univ.filter fun j ↦ maskedAdjMatrix G S n_k j = 1
      have hbase : (if len = k + 1 ∧ dst ∈ nbrs then 1 else 0) = 0 := by
        simp [hlen1]
      split_ifs with hstop
      · dsimp only
        rw [hbase]
        symm
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        simp only [Finset.mem_filter, mem_pathFinset_iff] at hw
        obtain ⟨⟨hp, hlen_w⟩, hsupp⟩ := hw
        rcases hstop with hnbrs | hcard
        · cases w with
          | nil =>
            simp at hlen_w
            omega
          | cons hadj' w' =>
            rename_i j
            have hj_nbrs : j ∈ nbrs := by
              simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (maskedAdjMatrix_eq_one_iff G hnk).mpr ⟨hsupp j (by simp), hadj'⟩
            rw [hnbrs] at hj_nbrs
            exact Finset.notMem_empty j hj_nbrs
        · have hk_eq : k = Fintype.card V - 2 := by omega
          have hsub : w.support.toFinset ⊆ Finset.univ \ S := by
            intro v hv
            simp only [List.mem_toFinset] at hv
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hsupp v hv⟩
          have hcard_le : w.support.length ≤ (Finset.univ \ S).card := by
            rw [← List.toFinset_card_of_nodup hp.support_nodup]
            exact Finset.card_le_card hsub
          have hcomp : (Finset.univ \ S).card = 2 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hk_card]
            omega
          have hlen_supp : w.support.length = len - k + 1 := by
            rw [Walk.length_support, hlen_w]
          omega
      · simp only [not_or, not_le] at hstop
        simp only [Pi.add_apply, Finset.sum_apply, hbase, zero_add]
        have hsum :
            (∑ j ∈ nbrs, computePathsDelta (deleteVertexEdges (maskedAdjMatrix G S) n_k) j
                (k + 1) len dst) =
              ∑ j ∈ nbrs,
                ((pathFinset G (len - (k + 1)) j dst).filter
                  fun w' ↦ ∀ v ∈ w'.support, v ∉ insert n_k S).card := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_spec : j ∉ S ∧ G.Adj n_k j :=
            (maskedAdjMatrix_eq_one_iff G hnk).mp (Finset.mem_filter.mp hj).2
          have hj_not : j ∉ insert n_k S := by
            simp [Finset.mem_insert, hj_spec.1, hj_spec.2.ne.symm]
          rw [deleteVertexEdges_maskedAdjMatrix]
          exact ih (Fintype.card V - 1 - (k + 1)) (by omega) (insert n_k S) j hj_not (k + 1)
            (by rw [Finset.card_insert_of_notMem hnk, hk_card]) hstop.2 rfl len (by omega) dst
        rw [hsum]
        have hsum_card :
            (∑ j ∈ nbrs,
              ((pathFinset G (len - (k + 1)) j dst).filter
                fun w' ↦ ∀ v ∈ w'.support, v ∉ insert n_k S).card) =
              (nbrs.sigma fun j ↦
                (pathFinset G (len - (k + 1)) j dst).filter
                  fun w' ↦ ∀ v ∈ w'.support, v ∉ insert n_k S).card := by
          rw [Finset.card_sigma]
        rw [hsum_card]
        refine Finset.card_bij
          (fun p hp ↦
            Walk.cons ((maskedAdjMatrix_eq_one_iff G hnk).mp
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2).2 p.2)
          ?_ ?_ ?_
        · rintro ⟨j, w'⟩ hw
          simp only [Finset.mem_sigma, Finset.mem_filter, mem_pathFinset_iff, Finset.mem_insert,
            not_or] at hw
          obtain ⟨hj_adj, ⟨hp', hl'⟩, hsupp'⟩ := hw
          simp only [Finset.mem_filter, mem_pathFinset_iff]
          refine ⟨⟨hp'.cons fun hmem ↦ (hsupp' n_k hmem).1 rfl, ?_⟩, ?_⟩
          · rw [Walk.length_cons, hl']
            omega
          · intro v hv
            simp only [Walk.support_cons, List.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact hnk
            · exact (hsupp' v hv').2
        · rintro ⟨j₁, w₁⟩ _ ⟨j₂, w₂⟩ _ hcons
          cases hcons
          rfl
        · intro w hw
          simp only [Finset.mem_filter, mem_pathFinset_iff] at hw
          obtain ⟨⟨hp, hl⟩, hsupp⟩ := hw
          cases w with
          | nil =>
            simp at hl
            omega
          | @cons _ j _ hadj' w' =>
            have hj_nbrs : j ∈ nbrs := by
              simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (maskedAdjMatrix_eq_one_iff G hnk).mpr ⟨hsupp j (by simp), hadj'⟩
            have hcons_isPath : (Walk.cons hadj' w').IsPath := hp
            rw [Walk.cons_isPath_iff] at hcons_isPath
            refine ⟨⟨j, w'⟩, ?_, rfl⟩
            simp only [Finset.mem_sigma, Finset.mem_filter, mem_pathFinset_iff, Finset.mem_insert,
              not_or]
            refine ⟨hj_nbrs, ⟨hcons_isPath.1, ?_⟩, fun v hv ↦ ⟨?_, hsupp v (by simp [hv])⟩⟩
            · simp only [Walk.length_cons] at hl
              omega
            · rintro rfl
              exact hcons_isPath.2 hv

private lemma length_induce {V : Type*} {G : SimpleGraph V} {s : Set V} {u v : V} :
    ∀ (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∈ s), (w.induce s hw).length = w.length
  | .nil, _ => rfl
  | .cons _ w, hw => by simp [length_induce w]

/-- Induced-subgraph formulation of the loop invariant: when `dst ∉ S` (alongside `n_k ∉ S`,
`S.card = k < Fintype.card V - 1`, and `k < len`), `computePathsDelta (maskedAdjMatrix G S) n_k k
len dst` equals the `(n_k, dst)` entry of `pathMatrix (G.induce (Sᶜ : Set V)) ℕ (len - k)`. -/
theorem computePathsDelta_maskedAdjMatrix_eq_induce_pathMatrix {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) (n_k : V) (hnk : n_k ∉ S)
    (k : ℕ) (hk_card : S.card = k) (hk_lt : k < Fintype.card V - 1) (len : ℕ) (hlen : k < len)
    {dst : V} (hdst : dst ∉ S) :
    computePathsDelta (maskedAdjMatrix G S) n_k k len dst =
      pathMatrix (G.induce ((S : Set V)ᶜ)) ℕ (len - k) ⟨n_k, hnk⟩ ⟨dst, hdst⟩ := by
  rw [computePathsDelta_maskedAdjMatrix_eq_card G S n_k hnk k hk_card hk_lt len hlen dst,
    pathMatrix_apply]
  refine Finset.card_bij
    (fun w hw ↦ w.induce ((S : Set V)ᶜ) fun v hv ↦ (Finset.mem_filter.mp hw).2 v hv) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, mem_pathFinset_iff] at hw
    rw [mem_pathFinset_iff]
    have hmap :
        (w.induce ((S : Set V)ᶜ) fun v hv ↦ hw.2 v hv).map
            (Embedding.induce ((S : Set V)ᶜ)).toHom = w :=
      Walk.map_induce w _
    refine ⟨((Walk.isPath_map_iff_of_injective Subtype.coe_injective).mp (hmap ▸ hw.1.1)), ?_⟩
    rw [length_induce, hw.1.2]
  · intro w₁ hw₁ w₂ hw₂ h
    have hmap := congrArg (Walk.map (Embedding.induce ((S : Set V)ᶜ)).toHom) h
    simpa [Walk.map_induce] using hmap
  · intro w' hw'
    rw [mem_pathFinset_iff] at hw'
    let w : G.Walk n_k dst := w'.map (Embedding.induce ((S : Set V)ᶜ)).toHom
    have hsupp : ∀ v ∈ w.support, v ∉ S := by
      intro v hv
      have hv' : v ∈ (w'.map (Embedding.induce ((S : Set V)ᶜ)).toHom).support := hv
      rw [Walk.support_map, List.mem_map] at hv'
      rcases hv' with ⟨⟨x, hx⟩, _, rfl⟩
      exact hx
    have hw_len : w.length = len - k :=
      (Walk.length_map (Embedding.induce ((S : Set V)ᶜ)).toHom w').trans hw'.2
    have hw_mem : w ∈ (pathFinset G (len - k) n_k dst).filter fun w ↦ ∀ v ∈ w.support, v ∉ S := by
      simp only [Finset.mem_filter, mem_pathFinset_iff]
      exact ⟨⟨hw'.1.map Subtype.coe_injective, hw_len⟩, hsupp⟩
    refine ⟨w, hw_mem, ?_⟩
    exact Walk.map_injective_of_injective (f := (Embedding.induce ((S : Set V)ᶜ)).toHom)
      Subtype.coe_injective ⟨n_k, hnk⟩ ⟨dst, hdst⟩ (Walk.map_induce w _)

/-- For every hopcount `k ≥ Fintype.card V`, there are no simple paths of length `k`, so
`pathMatrix G R k = 0`. -/
theorem pathMatrix_eq_zero_of_card_le {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [AddMonoidWithOne R] {k : ℕ}
    (hk : Fintype.card V ≤ k) :
    pathMatrix G R k = 0 := by
  ext u v
  rw [pathMatrix_apply, Matrix.zero_apply]
  have hemp : pathFinset G k u v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_pathFinset_iff] at hw
    have hlt : w.length < Fintype.card V := hw.1.length_lt
    omega
  simp [hemp]

/-- Exact correctness of `determinePaths`: for any duplicate-free complete vertex
enumeration `order` and any hopcount `1 ≤ k < Fintype.card V`, `determinePaths G order k`
equals `pathMatrix G ℕ k`. -/
theorem determinePaths_eq_pathMatrix {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {order : List V} (horder : order.Nodup ∧ ∀ v : V, v ∈ order)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < Fintype.card V) :
    determinePaths G order k = pathMatrix G ℕ k := by
  ext i j
  rw [determinePaths_apply, computePaths_eq_add_computePathsDelta horder, Pi.add_apply,
    Pi.add_apply, zero_add, ← maskedAdjMatrix_empty G]
  have hk_lt : 0 < Fintype.card V - 1 := by omega
  rw [computePathsDelta_maskedAdjMatrix_eq_card G ∅ i (Finset.notMem_empty i) 0
    Finset.card_empty hk_lt k hk1 j, Nat.sub_zero, pathMatrix_apply]
  congr 1
  ext w
  simp [mem_pathFinset_iff]

/-- Exact correctness of `determinePathsFin` for `1 ≤ k < n`. -/
theorem determinePathsFin_eq_pathMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n) :
    determinePathsFin G k = pathMatrix G ℕ k :=
  determinePaths_eq_pathMatrix G ⟨List.nodup_finRange n, List.mem_finRange⟩ hk1
    (by simpa using hk2)

/-- For `1 ≤ k` and `Fintype.card V ≤ k`, `determinePaths G order k = 0`. -/
theorem determinePaths_eq_zero_of_card_le {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {order : List V}
    (horder : order.Nodup ∧ ∀ v : V, v ∈ order) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : Fintype.card V ≤ k) :
    determinePaths G order k = 0 := by
  ext i j
  rw [determinePaths_apply, computePaths_eq_add_computePathsDelta horder, Pi.add_apply,
    Pi.add_apply, zero_add, Matrix.zero_apply]
  by_cases hle1 : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
    rw [computePathsDelta_def]
    dsimp only
    split_ifs with hstop
    · simp [Subsingleton.elim i j]
    · omega
  · have hk_lt : 0 < Fintype.card V - 1 := by omega
    rw [← maskedAdjMatrix_empty G, computePathsDelta_maskedAdjMatrix_eq_card G ∅ i
      (Finset.notMem_empty i) 0 Finset.card_empty hk_lt k hk1 j, Nat.sub_zero]
    have hzero := congrFun (congrFun (pathMatrix_eq_zero_of_card_le G ℕ hk2) i) j
    rw [pathMatrix_apply, Matrix.zero_apply] at hzero
    have hcard0 : (pathFinset G k i j).card = 0 := by simpa using hzero
    have heq :
        ((pathFinset G k i j).filter fun w ↦ ∀ v ∈ w.support, v ∉ (∅ : Finset V)) =
          pathFinset G k i j := by
      ext w
      simp [mem_pathFinset_iff]
    rw [heq, hcard0]

end Correctness

end Papers.arxiv_2209_08840
