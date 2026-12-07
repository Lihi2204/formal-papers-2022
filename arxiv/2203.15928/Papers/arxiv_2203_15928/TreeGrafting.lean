module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Ilse C. F. Ipsen,
   "Precision-aware deterministic and probabilistic error bounds for floating point summation",
   arXiv:2203.15928v1, https://arxiv.org/abs/2203.15928, DOI:
   https://doi.org/10.1007/s00211-023-01370-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15928.TreeSummation
public import Papers.arxiv_2203_15928.TreeSummationBounds
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computational Tree Grafting, Joins, and General Pairwise Summation

Compositional operations on computational summation trees (`CompTree`) under standard Lean axioms:
index casting (`CompTree.cast`), binary root joins (`CompTree.join`), balanced pairwise summation
trees for all `n ≥ 1` (`CompTree.pairwise`), and uniform two-stage block grafting
(`CompTree.graftUniform`) with mixed-precision weighted-height bounds.

## Main declarations

- `Papers.arxiv_2203_15928.CompTree.cast`, `Papers.arxiv_2203_15928.CompTree.join`,
  `Papers.arxiv_2203_15928.CompTree.pairwise`,
  `Papers.arxiv_2203_15928.CompTree.graftUniform`.
- `Papers.arxiv_2203_15928.CompTree.height_pairwise`,
  `Papers.arxiv_2203_15928.CompTree.numLeafPairNodes_pairwise`,
  `Papers.arxiv_2203_15928.CompTree.computedSum_graftUniform`,
  `Papers.arxiv_2203_15928.CompTree.sum_sq_exactPartialSum_graftUniform`,
  `Papers.arxiv_2203_15928.CompTree.weightedHeight_graftUniform_le`.

## Source correspondence

- `main.tex` (, Section 2.2): `CompTree.pairwise`,
  `CompTree.height_pairwise`, `CompTree.numLeafPairNodes_pairwise`.
- `Centering.tex`:
  `CompTree.join`, `CompTree.graftUniform`.
- `mixedPrec.tex`:
  `CompTree.graftUniform`, `CompTree.graftPrecision`, `CompTree.weightedHeight_graftUniform_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15928

namespace CompTree

/-! ### Internal child-slot, Fin-sum, and tree-morphism helpers -/

private theorem childSlot_eq_ite {n : ℕ} (T : CompTree n) (k : Fin (n - 1)) (b : Bool) :
    T.childSlot k b = if b then T.leftChild k else T.rightChild k := by cases b <;> simp
private theorem childSlot_inr_lt {n : ℕ} (T : CompTree n) (k j : Fin (n - 1)) (b : Bool)
    (h : T.childSlot k b = Sum.inr j) : j < k := by
  cases b <;> [rw [childSlot_false] at h; rw [childSlot_true] at h]
  · exact T.right_lt k j h
  · exact T.left_lt k j h
private theorem childSlot_inj {n : ℕ} (T : CompTree n) {k₁ k₂ : Fin (n - 1)} {b₁ b₂ : Bool}
    (h : T.childSlot k₁ b₁ = T.childSlot k₂ b₂) : k₁ = k₂ ∧ b₁ = b₂ := by
  rw [childSlot_eq_ite, childSlot_eq_ite] at h; exact T.child_inj k₁ k₂ b₁ b₂ h
private def ofChildSlot {n : ℕ} (hn : 1 ≤ n) (slot : Fin (n - 1) → Bool → TreeVertex n)
    (hlt : ∀ k j b, slot k b = Sum.inr j → j < k)
    (hinj : ∀ {k₁ k₂ b₁ b₂}, slot k₁ b₁ = slot k₂ b₂ → k₁ = k₂ ∧ b₁ = b₂) : CompTree n where
  one_le := hn
  leftChild k := slot k true
  rightChild k := slot k false
  left_lt k j h := hlt k j true h
  right_lt k j h := hlt k j false h
  left_ne_right _ h := Bool.noConfusion (hinj h).2
  child_inj _ _ b₁ b₂ h := hinj (by cases b₁ <;> cases b₂ <;> exact h)
private theorem ofChildSlot_childSlot {n : ℕ} {hn : 1 ≤ n}
    {slot : Fin (n - 1) → Bool → TreeVertex n} {hlt hinj} (k : Fin (n - 1)) (b : Bool) :
    (ofChildSlot hn slot hlt hinj).childSlot k b = slot k b := by cases b <;> simp [ofChildSlot]
private theorem sum_fin_add {a b : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin (a + b) → M) :
    ∑ x : Fin (a + b), g x =
      (∑ i : Fin a, g ⟨i.val, by omega⟩) + ∑ j : Fin b, g ⟨a + j.val, by omega⟩ := by
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; rfl
@[elab_as_elim] private theorem vertex_ind {n : ℕ} (T : CompTree n) {P : TreeVertex n → Prop}
    (hl : ∀ i, P (Sum.inl i))
    (hi : ∀ k, P (T.leftChild k) → P (T.rightChild k) → P (Sum.inr k)) : ∀ v, P v
  | Sum.inl i => hl i
  | Sum.inr k => hi k (vertex_ind T hl hi (T.leftChild k)) (vertex_ind T hl hi (T.rightChild k))
termination_by v => vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k
private def embVertex {n N : ℕ} (fL : Fin n → Fin N) (fI : Fin (n - 1) → Fin (N - 1)) :
    TreeVertex n → TreeVertex N
  | Sum.inl i => Sum.inl (fL i)
  | Sum.inr k => Sum.inr (fI k)
private theorem embVertex_eq_inr {n N : ℕ} {fL : Fin n → Fin N} {fI : Fin (n - 1) → Fin (N - 1)}
    {v : TreeVertex n} {z : Fin (N - 1)} :
    embVertex fL fI v = Sum.inr z ↔ ∃ m, v = Sum.inr m ∧ fI m = z := by
  cases v <;> simp [embVertex, eq_comm]
private theorem root_eq_inr_info {n : ℕ} (T : CompTree n) {m : Fin (n - 1)}
    (h : T.root = Sum.inr m) : m.val = n - 2 ∧ 2 ≤ n := by
  by_cases h2 : 2 ≤ n
  · rw [T.root_of_two_le h2, Sum.inr.injEq, Fin.ext_iff] at h; exact ⟨h.symm, h2⟩
  · rw [T.root_of_eq_one (by have := T.one_le; omega)] at h; cases h
private def TreeHom {n N : ℕ} (T : CompTree n) (G : CompTree N)
    (F : TreeVertex n → TreeVertex N) (fI : Fin (n - 1) → Fin (N - 1)) : Prop :=
  (∀ k, F (Sum.inr k) = Sum.inr (fI k)) ∧ ∀ k s, G.childSlot (fI k) s = F (T.childSlot k s)
section TreeHomAPI
variable {n N : ℕ} {T : CompTree n} {G : CompTree N}
  {F : TreeVertex n → TreeVertex N} {fI : Fin (n - 1) → Fin (N - 1)}
private theorem TreeHom.map_left (h : TreeHom T G F fI) (k : Fin (n - 1)) :
    G.leftChild (fI k) = F (T.leftChild k) := by simpa using h.2 k true
private theorem TreeHom.map_right (h : TreeHom T G F fI) (k : Fin (n - 1)) :
    G.rightChild (fI k) = F (T.rightChild k) := by simpa using h.2 k false
private theorem TreeHom.nodeHeight {h₀ : ℕ} (h : TreeHom T G F fI)
    (hl : ∀ i, G.nodeHeight (F (Sum.inl i)) = h₀) (v : TreeVertex n) :
    G.nodeHeight (F v) = T.nodeHeight v + h₀ :=
  T.vertex_ind (fun i ↦ by rw [nodeHeight_inl, zero_add, hl i])
    (fun k ihL ihR ↦ by
      rw [h.1, nodeHeight_inr, nodeHeight_inr, h.map_left, h.map_right, ihL, ihR]; omega) v
private theorem TreeHom.exactVertexSum {x : Fin N → ℝ} {y : Fin n → ℝ} (h : TreeHom T G F fI)
    (hl : ∀ i, G.exactVertexSum x (F (Sum.inl i)) = y i) (v : TreeVertex n) :
    G.exactVertexSum x (F v) = T.exactVertexSum y v :=
  T.vertex_ind (fun i ↦ by rw [exactVertexSum_inl, hl i])
    (fun k ihL ihR ↦ by
      rw [h.1, exactVertexSum_inr, exactVertexSum_inr, h.map_left, h.map_right, ihL, ihR]) v
private theorem TreeHom.exactPartialSum {x : Fin N → ℝ} {y : Fin n → ℝ} (h : TreeHom T G F fI)
    (hl : ∀ i, G.exactVertexSum x (F (Sum.inl i)) = y i) (k : Fin (n - 1)) :
    G.exactPartialSum x (fI k) = T.exactPartialSum y k := by
  rw [exactPartialSum_def, exactPartialSum_def, ← h.1, h.exactVertexSum hl]
private theorem TreeHom.computedVertexSum {x : Fin N → ℝ} {δ : Fin (N - 1) → ℝ} {y : Fin n → ℝ}
    (h : TreeHom T G F fI) (hl : ∀ i, G.computedVertexSum x δ (F (Sum.inl i)) = y i)
    (v : TreeVertex n) : G.computedVertexSum x δ (F v) = T.computedVertexSum y (δ ∘ fI) v :=
  T.vertex_ind (fun i ↦ by rw [computedVertexSum_inl, hl i])
    (fun k ihL ihR ↦ by
      rw [h.1, computedVertexSum_inr, computedVertexSum_inr, h.map_left, h.map_right,
        ihL, ihR]; rfl) v

private theorem TreeHom.weightedDepth {u : Fin (N - 1) → ℝ} {u₀ : ℝ} (h : TreeHom T G F fI)
    (hu : ∀ k, u (fI k) = u₀) (v : TreeVertex n) :
    G.weightedDepth u (F v) = T.weightedDepth (fun _ ↦ u₀) v + G.weightedDepth u (F T.root) := by
  by_cases hv : v = T.root
  · subst hv; rw [T.weightedDepth_def, strictAncestors_root, Finset.sum_empty, zero_add]
  · obtain ⟨⟨k, s⟩, hk, -⟩ := T.existsUnique_parent hv
    have hk' : T.childSlot k s = v := (childSlot_eq_ite T k s).trans hk
    have hpG : G.childSlot (fI k) s = F v := (h.2 k s).trans (congrArg F hk')
    have hrk : vertexRank v < vertexRank (Sum.inr k : TreeVertex n) :=
      hk' ▸ T.vertexRank_childSlot_lt k s
    have hbound := vertexRank_le (Sum.inr k : TreeVertex n)
    have hstep : ∀ {m : ℕ} (H : CompTree m) (w : Fin (m - 1) → ℝ) (z : TreeVertex m)
        (p : Fin (m - 1)) (b : Bool), H.childSlot p b = z →
        H.weightedDepth w z = w p ^ 2 + H.weightedDepth w (Sum.inr p) := fun H w _ p _ hp ↦ by
      rw [H.weightedDepth_def, H.weightedDepth_def, H.strictAncestors_of_parent hp,
        Finset.sum_insert (H.notMem_strictAncestors_self p)]
    rw [hstep G u _ _ _ hpG, hstep T _ _ _ _ hk', hu k, ← h.1 k,
      h.weightedDepth hu (Sum.inr k), add_assoc]
termination_by n - vertexRank v
decreasing_by omega

private theorem embVertex_isLeafPairNode {fL : Fin n → Fin N}
    (h : TreeHom T G (embVertex fL fI) fI) (k : Fin (n - 1)) :
    G.IsLeafPairNode (fI k) ↔ T.IsLeafPairNode k := by
  rw [isLeafPairNode_def, isLeafPairNode_def, h.map_left, h.map_right]
  cases T.leftChild k <;> cases T.rightChild k <;> simp [embVertex]
end TreeHomAPI

/-! ### 1. Index equivalence (`CompTree.cast`) -/

/-- Reindex a computational tree along an equality `h : n₁ = n₂` of input counts. -/
def cast {n₁ n₂ : ℕ} (T : CompTree n₁) (h : n₁ = n₂) : CompTree n₂ := h ▸ T

theorem cast_def {n₁ n₂ : ℕ} (T : CompTree n₁) (h : n₁ = n₂) : T.cast h = h ▸ T := by rfl
@[simp] theorem cast_rfl {n : ℕ} (T : CompTree n) : T.cast rfl = T := by rfl
theorem cast_trans {n₁ n₂ n₃ : ℕ} (T : CompTree n₁) (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) :
    (T.cast h₁).cast h₂ = T.cast (h₁.trans h₂) := by subst h₁; subst h₂; rfl
@[simp] theorem height_cast {n₁ n₂ : ℕ} (T : CompTree n₁) (h : n₁ = n₂) :
    (T.cast h).height = T.height := by subst h; rfl
@[simp] theorem numLeafPairNodes_cast {n₁ n₂ : ℕ} (T : CompTree n₁) (h : n₁ = n₂) :
    (T.cast h).numLeafPairNodes = T.numLeafPairNodes := by subst h; rfl
@[simp] theorem numNonLeafParentNodes_cast {n₁ n₂ : ℕ} (T : CompTree n₁) (h : n₁ = n₂) :
    (T.cast h).numNonLeafParentNodes = T.numNonLeafParentNodes := by subst h; rfl
theorem exactSum_cast {n₁ n₂ : ℕ} (T : CompTree n₁) (h : n₁ = n₂) (x : Fin n₂ → ℝ) :
    (T.cast h).exactSum x = T.exactSum (fun i ↦ x (Fin.cast h i)) := by subst h; rfl
@[simp] theorem computedSum_cast {n₁ n₂ : ℕ} (T : CompTree n₁) (h : n₁ = n₂) (x : Fin n₂ → ℝ)
    (δ : Fin (n₂ - 1) → ℝ) : (T.cast h).computedSum x δ =
      T.computedSum (fun i ↦ x (Fin.cast h i)) (fun k ↦ δ (Fin.cast (congrArg (· - 1) h) k)) := by
  subst h; rfl
@[simp] theorem forwardError_cast {n₁ n₂ : ℕ} (T : CompTree n₁) (h : n₁ = n₂) (x : Fin n₂ → ℝ)
    (δ : Fin (n₂ - 1) → ℝ) : (T.cast h).forwardError x δ =
      T.forwardError (fun i ↦ x (Fin.cast h i))
        (fun k ↦ δ (Fin.cast (congrArg (· - 1) h) k)) := by subst h; rfl
@[simp] theorem weightedHeight_cast {n₁ n₂ : ℕ} (T : CompTree n₁) (h : n₁ = n₂)
    (u : Fin (n₂ - 1) → ℝ) : (T.cast h).weightedHeight u =
      T.weightedHeight (fun k ↦ u (Fin.cast (congrArg (· - 1) h) k)) := by subst h; rfl
theorem exactPartialSum_cast {n₁ n₂ : ℕ} (T : CompTree n₁) (h : n₁ = n₂) (x : Fin n₂ → ℝ)
    (k : Fin (n₂ - 1)) : (T.cast h).exactPartialSum x k =
      T.exactPartialSum (fun i ↦ x (Fin.cast h i)) (Fin.cast (congrArg (· - 1) h.symm) k) := by
  subst h; rfl
@[simp] theorem sum_sq_exactPartialSum_cast {n₁ n₂ : ℕ} (T : CompTree n₁) (h : n₁ = n₂)
    (x : Fin n₂ → ℝ) : ∑ k : Fin (n₂ - 1), ((T.cast h).exactPartialSum x k) ^ 2 =
      ∑ k : Fin (n₁ - 1), (T.exactPartialSum (fun i ↦ x (Fin.cast h i)) k) ^ 2 := by subst h; rfl
@[simp] theorem sum_sq_mul_exactPartialSum_cast {n₁ n₂ : ℕ} (T : CompTree n₁) (h : n₁ = n₂)
    (u : Fin (n₂ - 1) → ℝ) (x : Fin n₂ → ℝ) :
    ∑ k : Fin (n₂ - 1), (u k * (T.cast h).exactPartialSum x k) ^ 2 =
      ∑ k : Fin (n₁ - 1), (u (Fin.cast (congrArg (· - 1) h) k) *
        T.exactPartialSum (fun i ↦ x (Fin.cast h i)) k) ^ 2 := by subst h; rfl

/-! ### 2. Binary tree join (`CompTree.join`) -/

/-- Left-subtree input slice `x₀, …, x_{n₁ - 1}` of `x : Fin (n₁ + n₂) → ℝ`. -/
def joinLeftInput {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → ℝ) (i : Fin n₁) : ℝ := x ⟨i.val, by omega⟩

/-- Right-subtree input slice `x_{n₁}, …, x_{n₁ + n₂ - 1}` of `x : Fin (n₁ + n₂) → ℝ`. -/
def joinRightInput {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → ℝ) (i : Fin n₂) : ℝ :=
  x ⟨n₁ + i.val, by omega⟩

/-- Left-subtree roundoff slice on internal nodes `0 .. n₁ - 2`. -/
def joinLeftRoundoff {n₁ n₂ : ℕ} (δ : Fin (n₁ + n₂ - 1) → ℝ) (k : Fin (n₁ - 1)) : ℝ :=
  δ ⟨k.val, by omega⟩

/-- Right-subtree roundoff slice on internal nodes `n₁ - 1 .. (n₁ - 1) + (n₂ - 1) - 1`. -/
def joinRightRoundoff {n₁ n₂ : ℕ} (δ : Fin (n₁ + n₂ - 1) → ℝ) (k : Fin (n₂ - 1)) : ℝ :=
  δ ⟨n₁ - 1 + k.val, by omega⟩

/-- Root addition roundoff at internal node `n₁ + n₂ - 2` of `T₁.join T₂`. -/
def joinRootRoundoff {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (δ : Fin (n₁ + n₂ - 1) → ℝ) : ℝ :=
  δ ⟨n₁ + n₂ - 2, by omega⟩

@[simp] theorem joinLeftInput_apply {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → ℝ) (i : Fin n₁) :
    joinLeftInput x i = x ⟨i.val, by omega⟩ := by rfl
@[simp] theorem joinRightInput_apply {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → ℝ) (i : Fin n₂) :
    joinRightInput x i = x ⟨n₁ + i.val, by omega⟩ := by rfl
@[simp] theorem joinLeftRoundoff_apply {n₁ n₂ : ℕ} (δ : Fin (n₁ + n₂ - 1) → ℝ)
    (k : Fin (n₁ - 1)) : joinLeftRoundoff δ k = δ ⟨k.val, by omega⟩ := by rfl
@[simp] theorem joinRightRoundoff_apply {n₁ n₂ : ℕ} (δ : Fin (n₁ + n₂ - 1) → ℝ)
    (k : Fin (n₂ - 1)) : joinRightRoundoff δ k = δ ⟨n₁ - 1 + k.val, by omega⟩ := by rfl
@[simp] theorem joinRootRoundoff_apply {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (δ : Fin (n₁ + n₂ - 1) → ℝ) : joinRootRoundoff hn₁ hn₂ δ = δ ⟨n₁ + n₂ - 2, by omega⟩ := by rfl

private abbrev joinEmbedLeft {n₁ n₂ : ℕ} : TreeVertex n₁ → TreeVertex (n₁ + n₂) :=
  embVertex (fun i ↦ ⟨i.val, by omega⟩) (fun k ↦ ⟨k.val, by omega⟩)
private abbrev joinEmbedRight {n₁ n₂ : ℕ} : TreeVertex n₂ → TreeVertex (n₁ + n₂) :=
  embVertex (fun i ↦ ⟨n₁ + i.val, by omega⟩) (fun k ↦ ⟨n₁ - 1 + k.val, by omega⟩)
private theorem joinSum_injective {n₁ n₂ : ℕ} (_hn₁ : 1 ≤ n₁) :
    Function.Injective (Sum.elim (joinEmbedLeft (n₁ := n₁) (n₂ := n₂)) joinEmbedRight) := by
  rintro ((i₁ | k₁) | (i₁ | k₁)) ((i₂ | k₂) | (i₂ | k₂)) h <;>
    simp only [Sum.elim_inl, Sum.elim_inr, joinEmbedLeft, joinEmbedRight, embVertex,
      Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq] at h
  · exact congrArg Sum.inl (congrArg Sum.inl (Fin.ext h))
  · have := i₁.isLt; omega
  · exact congrArg Sum.inl (congrArg Sum.inr (Fin.ext h))
  · have := k₁.isLt; omega
  · have := i₂.isLt; omega
  · exact congrArg Sum.inr (congrArg Sum.inl (Fin.ext (by omega)))
  · have := k₂.isLt; omega
  · exact congrArg Sum.inr (congrArg Sum.inr (Fin.ext (by omega)))

private def joinPreChild {n₁ n₂ : ℕ} (T₁ : CompTree n₁) (T₂ : CompTree n₂)
    (k : Fin (n₁ + n₂ - 1)) (b : Bool) : TreeVertex n₁ ⊕ TreeVertex n₂ :=
  if hk₁ : k.val < n₁ - 1 then Sum.inl (T₁.childSlot ⟨k.val, hk₁⟩ b)
  else if _hk₂ : k.val < (n₁ - 1) + (n₂ - 1) then
    Sum.inr (T₂.childSlot ⟨k.val - (n₁ - 1), by omega⟩ b)
  else if b then Sum.inl T₁.root else Sum.inr T₂.root
private def joinChildSlot {n₁ n₂ : ℕ} (T₁ : CompTree n₁) (T₂ : CompTree n₂)
    (k : Fin (n₁ + n₂ - 1)) (b : Bool) : TreeVertex (n₁ + n₂) :=
  Sum.elim joinEmbedLeft joinEmbedRight (joinPreChild T₁ T₂ k b)
private theorem joinChildSlot_inr_lt {n₁ n₂ : ℕ} (T₁ : CompTree n₁) (T₂ : CompTree n₂)
    (k j : Fin (n₁ + n₂ - 1)) (b : Bool) (h : joinChildSlot T₁ T₂ k b = Sum.inr j) : j < k := by
  have hn₁ := T₁.one_le; have hn₂ := T₂.one_le; dsimp only [joinChildSlot, joinPreChild] at h
  by_cases hk₁ : k.val < n₁ - 1
  · rw [dite_eq_left hk₁, Sum.elim_inl, embVertex_eq_inr] at h; obtain ⟨m, hm, rfl⟩ := h
    have hlt := T₁.childSlot_inr_lt ⟨k.val, hk₁⟩ m b hm; rw [Fin.lt_def] at hlt ⊢; exact hlt
  · rw [dite_eq_right hk₁] at h
    by_cases hk₂ : k.val < (n₁ - 1) + (n₂ - 1)
    · rw [dite_eq_left hk₂, Sum.elim_inr, embVertex_eq_inr] at h; obtain ⟨m, hm, rfl⟩ := h
      have hlt := T₂.childSlot_inr_lt ⟨k.val - (n₁ - 1), by omega⟩ m b hm
      rw [Fin.lt_def] at hlt ⊢; dsimp at hlt ⊢; omega
    · rw [dite_eq_right hk₂] at h; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inr, embVertex_eq_inr] at h
        obtain ⟨m, hm, rfl⟩ := h; obtain ⟨_, _⟩ := T₂.root_eq_inr_info hm
        rw [Fin.lt_def]; dsimp; omega
      · simp only [↓reduceIte, Sum.elim_inl, embVertex_eq_inr] at h
        obtain ⟨m, hm, rfl⟩ := h; obtain ⟨_, _⟩ := T₁.root_eq_inr_info hm
        rw [Fin.lt_def]; dsimp; omega

/-- Binary join of `T₁` and `T₂` under a new root node joining their roots. -/
def join {n₁ n₂ : ℕ} (T₁ : CompTree n₁) (T₂ : CompTree n₂) : CompTree (n₁ + n₂) :=
  ofChildSlot (by have := T₁.one_le; omega) (joinChildSlot T₁ T₂) (joinChildSlot_inr_lt T₁ T₂)
    fun {k₁ k₂ b₁ b₂} h ↦ by
      have hn₁ := T₁.one_le; have hn₂ := T₂.one_le
      have hp := joinSum_injective hn₁ h; dsimp only [joinPreChild] at hp
      by_cases hk₁ : k₁.val < n₁ - 1 <;> by_cases hk₂ : k₂.val < n₁ - 1
      · rw [dite_eq_left hk₁, dite_eq_left hk₂, Sum.inl.injEq] at hp
        obtain ⟨hf, rfl⟩ := T₁.childSlot_inj hp
        exact ⟨Fin.ext (by simpa using congrArg Fin.val hf), rfl⟩
      · rw [dite_eq_left hk₁, dite_eq_right hk₂] at hp; split_ifs at hp
        exact absurd (Sum.inl.inj hp) (T₁.childSlot_ne_root _ b₁)
      · rw [dite_eq_right hk₁, dite_eq_left hk₂] at hp; split_ifs at hp
        exact absurd (Sum.inl.inj hp.symm) (T₁.childSlot_ne_root _ b₂)
      · rw [dite_eq_right hk₁, dite_eq_right hk₂] at hp
        by_cases hk₁' : k₁.val < (n₁ - 1) + (n₂ - 1) <;>
          by_cases hk₂' : k₂.val < (n₁ - 1) + (n₂ - 1)
        · rw [dite_eq_left hk₁', dite_eq_left hk₂', Sum.inr.injEq] at hp
          obtain ⟨hf, rfl⟩ := T₂.childSlot_inj hp
          have hv : k₁.val - (n₁ - 1) = k₂.val - (n₁ - 1) := congrArg Fin.val hf
          exact ⟨Fin.ext (by omega), rfl⟩
        · rw [dite_eq_left hk₁', dite_eq_right hk₂'] at hp; split_ifs at hp
          exact absurd (Sum.inr.inj hp) (T₂.childSlot_ne_root _ b₁)
        · rw [dite_eq_right hk₁', dite_eq_left hk₂'] at hp; split_ifs at hp
          exact absurd (Sum.inr.inj hp.symm) (T₂.childSlot_ne_root _ b₂)
        · rw [dite_eq_right hk₁', dite_eq_right hk₂'] at hp
          exact ⟨Fin.ext (by omega), by cases b₁ <;> cases b₂ <;> simp at hp <;> rfl⟩

private theorem joinHomLeft {n₁ n₂ : ℕ} (T₁ : CompTree n₁) (T₂ : CompTree n₂) :
    TreeHom T₁ (T₁.join T₂) joinEmbedLeft (fun k ↦ ⟨k.val, by omega⟩) :=
  ⟨fun _ ↦ rfl, fun k _ ↦ by rw [join, ofChildSlot_childSlot]; simp [joinChildSlot, joinPreChild]⟩
private theorem joinHomRight {n₁ n₂ : ℕ} (T₁ : CompTree n₁) (T₂ : CompTree n₂) :
    TreeHom T₂ (T₁.join T₂) joinEmbedRight (fun k ↦ ⟨n₁ - 1 + k.val, by omega⟩) :=
  ⟨fun _ ↦ rfl, fun k _ ↦ by
    have hk₁ : ¬ (n₁ - 1 + k.val < n₁ - 1) := by omega
    have hk₂ : n₁ - 1 + k.val < (n₁ - 1) + (n₂ - 1) := by omega
    rw [join, ofChildSlot_childSlot]; simp [joinChildSlot, joinPreChild, hk₁, hk₂]⟩
private theorem join_children_root {n₁ n₂ : ℕ} (T₁ : CompTree n₁) (T₂ : CompTree n₂) :
    (T₁.join T₂).leftChild ⟨n₁ + n₂ - 2, by have := T₁.one_le; have := T₂.one_le; omega⟩ =
        joinEmbedLeft T₁.root ∧
      (T₁.join T₂).rightChild ⟨n₁ + n₂ - 2, by have := T₁.one_le; have := T₂.one_le; omega⟩ =
        joinEmbedRight T₂.root := by
  have hn₁ := T₁.one_le; have hn₂ := T₂.one_le
  have hk₁ : ¬ (n₁ + n₂ - 2 < n₁ - 1) := by omega
  have hk₂ : ¬ (n₁ + n₂ - 2 < (n₁ - 1) + (n₂ - 1)) := by omega
  exact ⟨by simp [join, ofChildSlot, joinChildSlot, joinPreChild, hk₁, hk₂],
    by simp [join, ofChildSlot, joinChildSlot, joinPreChild, hk₁, hk₂]⟩

/-- The height of `T₁.join T₂` is `1 + max T₁.height T₂.height`. -/
@[simp] theorem height_join {n₁ n₂ : ℕ} (T₁ : CompTree n₁) (T₂ : CompTree n₂) :
    (T₁.join T₂).height = 1 + max T₁.height T₂.height := by
  have h2 : 2 ≤ n₁ + n₂ := by have := T₁.one_le; have := T₂.one_le; omega
  obtain ⟨hL, hR⟩ := join_children_root T₁ T₂
  rw [height_def, (T₁.join T₂).root_of_two_le h2, nodeHeight_inr, hL, hR,
    (joinHomLeft T₁ T₂).nodeHeight (fun _ ↦ nodeHeight_inl _ _),
    (joinHomRight T₁ T₂).nodeHeight (fun _ ↦ nodeHeight_inl _ _),
    add_zero, add_zero, ← height_def, ← height_def]

private theorem sum_fin_join {n₁ n₂ : ℕ} {M : Type*} [AddCommMonoid M] (hn₁ : 1 ≤ n₁)
    (hn₂ : 1 ≤ n₂) (f : Fin (n₁ + n₂ - 1) → M) :
    ∑ k : Fin (n₁ + n₂ - 1), f k =
      (∑ k₁ : Fin (n₁ - 1), f ⟨k₁.val, by omega⟩) +
        (∑ k₂ : Fin (n₂ - 1), f ⟨n₁ - 1 + k₂.val, by omega⟩) + f ⟨n₁ + n₂ - 2, by omega⟩ := by
  have heq : (n₁ - 1 + (n₂ - 1)) + 1 = n₁ + n₂ - 1 := by omega
  rw [← (finCongr heq).sum_comp, Fin.sum_univ_castSucc, sum_fin_add]
  exact congrArg (_ + ·) (congrArg f (Fin.ext (by dsimp [finCongr]; omega)))

/-- When `2 ≤ n₁ ∨ 2 ≤ n₂`, leaf-pair node counts add across `T₁.join T₂`. -/
theorem numLeafPairNodes_join_of_two_le {n₁ n₂ : ℕ} (T₁ : CompTree n₁) (T₂ : CompTree n₂)
    (h : 2 ≤ n₁ ∨ 2 ≤ n₂) :
    (T₁.join T₂).numLeafPairNodes = T₁.numLeafPairNodes + T₂.numLeafPairNodes := by
  have hn₁ := T₁.one_le; have hn₂ := T₂.one_le
  simp only [numLeafPairNodes_def, Finset.card_filter]; rw [sum_fin_join hn₁ hn₂]
  have hroot : ¬ (T₁.join T₂).IsLeafPairNode ⟨n₁ + n₂ - 2, by omega⟩ := by
    obtain ⟨hL, hR⟩ := join_children_root T₁ T₂
    rw [isLeafPairNode_def, hL, hR]; rintro ⟨⟨_, hi⟩, ⟨_, hj⟩⟩
    rcases h with h2 | h2
    · rw [T₁.root_of_two_le h2] at hi; simp [joinEmbedLeft, embVertex] at hi
    · rw [T₂.root_of_two_le h2] at hj; simp [joinEmbedRight, embVertex] at hj
  simp only [embVertex_isLeafPairNode (joinHomLeft T₁ T₂),
    embVertex_isLeafPairNode (joinHomRight T₁ T₂), hroot, ↓reduceIte, add_zero]

/-- When `n₁ = 1` and `n₂ = 1`, `T₁.join T₂` has a single leaf-pair node (its root). -/
theorem numLeafPairNodes_join_of_eq_one {n₁ n₂ : ℕ} (T₁ : CompTree n₁) (T₂ : CompTree n₂)
    (h₁ : n₁ = 1) (h₂ : n₂ = 1) : (T₁.join T₂).numLeafPairNodes = 1 := by
  subst h₁; subst h₂
  have := (T₁.join T₂).one_le_numLeafPairNodes (by decide)
  have := (T₁.join T₂).numLeafPairNodes_add_numNonLeafParentNodes; omega

/-- Floating-point evaluation of `T₁.join T₂` adds the computed sums of `T₁` and `T₂`. -/
theorem computedSum_join {n₁ n₂ : ℕ} (T₁ : CompTree n₁) (T₂ : CompTree n₂)
    (x : Fin (n₁ + n₂) → ℝ) (δ : Fin (n₁ + n₂ - 1) → ℝ) :
    (T₁.join T₂).computedSum x δ =
      FloatingPoint.flAdd (T₁.computedSum (joinLeftInput x) (joinLeftRoundoff δ))
        (T₂.computedSum (joinRightInput x) (joinRightRoundoff δ))
        (joinRootRoundoff T₁.one_le T₂.one_le δ) := by
  have h2 : 2 ≤ n₁ + n₂ := by have := T₁.one_le; have := T₂.one_le; omega
  obtain ⟨hL, hR⟩ := join_children_root T₁ T₂
  rw [computedSum_def, (T₁.join T₂).root_of_two_le h2, computedVertexSum_inr, hL, hR,
    (joinHomLeft T₁ T₂).computedVertexSum (fun _ ↦ computedVertexSum_inl _ _ _ _),
    (joinHomRight T₁ T₂).computedVertexSum (fun _ ↦ computedVertexSum_inl _ _ _ _),
    computedSum_def, computedSum_def, joinRootRoundoff_apply]; rfl

/-- Sum of squared exact partial sums on `T₁.join T₂` decomposes across left, right, and root. -/
theorem sum_sq_exactPartialSum_join {n₁ n₂ : ℕ} (T₁ : CompTree n₁) (T₂ : CompTree n₂)
    (x : Fin (n₁ + n₂) → ℝ) :
    ∑ k : Fin (n₁ + n₂ - 1), ((T₁.join T₂).exactPartialSum x k) ^ 2 =
      (∑ k₁ : Fin (n₁ - 1), (T₁.exactPartialSum (joinLeftInput x) k₁) ^ 2) +
        (∑ k₂ : Fin (n₂ - 1), (T₂.exactPartialSum (joinRightInput x) k₂) ^ 2) +
        (∑ i : Fin (n₁ + n₂), x i) ^ 2 := by
  have h2 : 2 ≤ n₁ + n₂ := by have := T₁.one_le; have := T₂.one_le; omega
  rw [sum_fin_join T₁.one_le T₂.one_le]
  have hL := (joinHomLeft T₁ T₂).exactPartialSum (x := x) (fun _ ↦ exactVertexSum_inl _ _ _)
  have hR := (joinHomRight T₁ T₂).exactPartialSum (x := x) (fun _ ↦ exactVertexSum_inl _ _ _)
  have hRoot : (T₁.join T₂).exactPartialSum x ⟨n₁ + n₂ - 2, by omega⟩ =
      ∑ i : Fin (n₁ + n₂), x i := by
    rw [exactPartialSum_def, ← (T₁.join T₂).root_of_two_le h2, ← exactSum_def, exactSum_eq_sum]
  simp only [hL, hR, hRoot]; rfl

/-! ### 3. General-`n` balanced pairwise tree (`CompTree.pairwise`) -/

/-- Balanced pairwise tree on `n ≥ 1` inputs with height `⌈log₂ n⌉` and `⌊n / 2⌋` leaf pairs. -/
def pairwise (n : ℕ) (hn : 1 ≤ n) : CompTree n :=
  if h1 : n = 1 then (sequential 1 le_rfl).cast h1.symm
  else if h2 : n = 2 then (sequential 2 (by decide)).cast h2.symm
  else if h3 : n = 3 then ((sequential 2 (by decide)).join (sequential 1 le_rfl)).cast h3.symm
  else
    let n₁ := 2 * ((n + 2) / 4)
    ((pairwise n₁ (by omega)).join (pairwise (n - n₁) (by omega))).cast (by omega)
termination_by n
decreasing_by all_goals omega

private theorem clog_two_odd_eq_succ {m : ℕ} (hm3 : 3 ≤ m) (hodd : m % 2 = 1) :
    Nat.clog 2 m = Nat.clog 2 (m + 1) := by
  refine (Nat.clog_eq_clog_succ_iff (by decide : 1 < 2)).mpr fun hpow ↦ ?_
  cases hc : Nat.clog 2 m <;> [rw [hc] at hpow; rw [hc, pow_succ] at hpow] <;> omega

/-- The height of `CompTree.pairwise n hn` equals `⌈log₂ n⌉` (`Nat.clog 2 n`) for all `n ≥ 1`. -/
@[simp] theorem height_pairwise (n : ℕ) (hn : 1 ≤ n) :
    (CompTree.pairwise n hn).height = Nat.clog 2 n := by
  rw [pairwise]; split_ifs with h1 h2 h3
  · subst h1; simp
  · subst h2; simp [Nat.clog_of_two_le]
  · subst h3; simp only [height_cast, height_join, height_sequential]
    rw [Nat.clog_of_two_le (by decide) (by decide)]; norm_num [Nat.clog_of_two_le]
  · simp only [height_cast, height_join]
    rw [height_pairwise (2 * ((n + 2) / 4)) (by omega),
      height_pairwise (n - 2 * ((n + 2) / 4)) (by omega),
      ← (Nat.clog_monotone 2).map_max, Nat.clog_of_two_le (by decide) (by omega : 2 ≤ n),
      show n + 2 - 1 = n + 1 by omega, add_comm 1]; congr 1
    have hsplit : max (2 * ((n + 2) / 4)) (n - 2 * ((n + 2) / 4)) = (n + 1) / 2 ∨
        (max (2 * ((n + 2) / 4)) (n - 2 * ((n + 2) / 4)) = (n + 1) / 2 + 1 ∧
          3 ≤ (n + 1) / 2 ∧ ((n + 1) / 2) % 2 = 1) := by omega
    rcases hsplit with heq | ⟨heq, hm3, hodd⟩
    · rw [heq]
    · rw [heq, ← clog_two_odd_eq_succ hm3 hodd]
termination_by n
decreasing_by all_goals omega

/-- For all `n ≥ 2`, `CompTree.pairwise n hn` has `⌊n / 2⌋` leaf-pair nodes. -/
@[simp] theorem numLeafPairNodes_pairwise {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n) :
    (CompTree.pairwise n hn).numLeafPairNodes = n / 2 := by
  rw [pairwise]; split_ifs with h1 h2 h3
  · omega
  · subst h2; simp
  · subst h3; simp only [numLeafPairNodes_cast]
    rw [numLeafPairNodes_join_of_two_le _ _ (Or.inl le_rfl),
      numLeafPairNodes_sequential (by decide) (by decide),
      show (sequential 1 le_rfl).numLeafPairNodes = 0 by simp [numLeafPairNodes_def]]
  · simp only [numLeafPairNodes_cast]
    rw [numLeafPairNodes_join_of_two_le _ _ (Or.inl (by omega)),
      numLeafPairNodes_pairwise (by omega) (by omega),
      numLeafPairNodes_pairwise (by omega) (by omega)]; omega
termination_by n
decreasing_by all_goals omega

/-- For all `n ≥ 2`, `CompTree.pairwise n hn` has `n - 1 - n / 2` non-leaf-parent nodes. -/
theorem numNonLeafParentNodes_pairwise {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n) :
    (CompTree.pairwise n hn).numNonLeafParentNodes = n - 1 - n / 2 := by
  rw [numNonLeafParentNodes_eq_sub, numLeafPairNodes_pairwise hn hn2]

/-! ### 4. Uniform block grafting (`CompTree.graftUniform`) -/

private theorem div_mul_add_mod (x s : ℕ) : x / s * s + x % s = x := by
  rw [mul_comm]; exact Nat.div_add_mod x s
private theorem div_lt_of_lt_mul_right {x m s : ℕ} (h : x < m * s) : x / s < m := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp at h
  · exact (Nat.div_lt_iff_lt_mul hs).mpr h
private theorem block_index_lt {m s : ℕ} (q : Fin m) (r : Fin s) : q.val * s + r.val < m * s := by
  nlinarith [Nat.succ_le_of_lt q.isLt, Nat.succ_le_of_lt r.isLt]
private theorem mul_pred_add_pred {m b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) :
    m * (b - 1) + (m - 1) = m * b - 1 := by
  have := Nat.mul_sub_one m b; have := Nat.le_mul_of_pos_right m hb; omega
private theorem mul_add_div_mod_inj {s : ℕ} {q₁ q₂ r₁ r₂ : ℕ} (hr₁ : r₁ < s) (hr₂ : r₂ < s)
    (h : q₁ * s + r₁ = q₂ * s + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hs : 0 < s := by omega
  have hdiv : (r₁ + q₁ * s) / s = (r₂ + q₂ * s) / s := by rw [add_comm r₁, add_comm r₂, h]
  rw [Nat.add_mul_div_right _ _ hs, Nat.add_mul_div_right _ _ hs,
    Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂, zero_add, zero_add] at hdiv
  subst hdiv; exact ⟨rfl, Nat.add_left_cancel h⟩
private theorem block_internal_lt {m b : ℕ} (q : Fin m) (k : Fin (b - 1)) :
    q.val * (b - 1) + k.val < m * b - 1 := by
  have hm : 1 ≤ m := by have := q.isLt; omega
  have hb : 1 ≤ b := by have := k.isLt; omega
  have := block_index_lt q k; have := mul_pred_add_pred hm hb; omega
private theorem top_internal_lt {m b : ℕ} (hb : 1 ≤ b) (j : Fin (m - 1)) :
    m * (b - 1) + j.val < m * b - 1 := by
  have hm : 1 ≤ m := by have := j.isLt; omega
  have := mul_pred_add_pred hm hb; have := j.isLt; omega

/-- Input slice of block `q : Fin m` in a uniform `m × b` partition. -/
def graftBlockInput {m b : ℕ} (x : Fin (m * b) → ℝ) (q : Fin m) (r : Fin b) : ℝ :=
  x ⟨q.val * b + r.val, block_index_lt q r⟩

/-- Roundoff slice of intra-block tree `q : Fin m` on internal nodes `q * (b - 1) + k`. -/
def graftBlockRoundoff {m b : ℕ} (_hb : 1 ≤ b) (δ : Fin (m * b - 1) → ℝ) (q : Fin m)
    (k : Fin (b - 1)) : ℝ := δ ⟨q.val * (b - 1) + k.val, block_internal_lt q k⟩

/-- Roundoff slice of the top-stage tree on internal nodes `m * (b - 1) + j`. -/
def graftTopRoundoff {m b : ℕ} (hb : 1 ≤ b) (δ : Fin (m * b - 1) → ℝ) (j : Fin (m - 1)) : ℝ :=
  δ ⟨m * (b - 1) + j.val, top_internal_lt hb j⟩

/-- Two-stage precision vector: `u_lo` on `m * (b - 1)` block nodes and `u_hi` on top nodes. -/
def graftPrecision {m b : ℕ} (_hb : 1 ≤ b) (u_lo u_hi : ℝ) (idx : Fin (m * b - 1)) : ℝ :=
  if idx.val < m * (b - 1) then u_lo else u_hi

@[simp] theorem graftBlockInput_apply {m b : ℕ} (x : Fin (m * b) → ℝ) (q : Fin m) (r : Fin b) :
    graftBlockInput x q r =
      x ⟨q.val * b + r.val, by nlinarith [Nat.succ_le_of_lt q.isLt, Nat.succ_le_of_lt r.isLt]⟩ :=
  by rfl
@[simp] theorem graftBlockRoundoff_apply {m b : ℕ} (hb : 1 ≤ b) (δ : Fin (m * b - 1) → ℝ)
    (q : Fin m) (k : Fin (b - 1)) :
    graftBlockRoundoff hb δ q k = δ ⟨q.val * (b - 1) + k.val, by
      have := Nat.mul_le_mul_right (b - 1) q.isLt; have := Nat.succ_mul q.val (b - 1)
      have := Nat.mul_sub_one m b; have := Nat.le_mul_of_pos_right m hb
      have := k.isLt; have := q.isLt; omega⟩ := by rfl
@[simp] theorem graftTopRoundoff_apply {m b : ℕ} (hb : 1 ≤ b) (δ : Fin (m * b - 1) → ℝ)
    (j : Fin (m - 1)) : graftTopRoundoff hb δ j = δ ⟨m * (b - 1) + j.val, by
      have := Nat.mul_sub_one m b; have := Nat.le_mul_of_pos_right m hb
      have := j.isLt; omega⟩ := by rfl
theorem graftPrecision_def {m b : ℕ} (hb : 1 ≤ b) (u_lo u_hi : ℝ) (idx : Fin (m * b - 1)) :
    graftPrecision hb u_lo u_hi idx = if idx.val < m * (b - 1) then u_lo else u_hi := by rfl
@[simp] theorem graftPrecision_of_lt {m b : ℕ} (hb : 1 ≤ b) (u_lo u_hi : ℝ)
    {idx : Fin (m * b - 1)} (h : idx.val < m * (b - 1)) :
    graftPrecision hb u_lo u_hi idx = u_lo := by rw [graftPrecision_def]; split_ifs; rfl
@[simp] theorem graftPrecision_of_ge {m b : ℕ} (hb : 1 ≤ b) (u_lo u_hi : ℝ)
    {idx : Fin (m * b - 1)} (h : m * (b - 1) ≤ idx.val) :
    graftPrecision hb u_lo u_hi idx = u_hi := by
  rw [graftPrecision_def]; split_ifs with hlt <;> [omega; rfl]

private def botBlock {m b idx : ℕ} (h : idx < m * (b - 1)) : Fin m :=
  ⟨idx / (b - 1), div_lt_of_lt_mul_right h⟩
private def botSlot {m b idx : ℕ} (h : idx < m * (b - 1)) : Fin (b - 1) :=
  ⟨idx % (b - 1), Nat.mod_lt _ (by
    rcases Nat.eq_zero_or_pos (b - 1) with hz | hp <;> [simp [hz] at h; exact hp])⟩
private theorem botBlock_botSlot_eq {m b idx : ℕ} (h : idx < m * (b - 1)) :
    (botBlock h).val * (b - 1) + (botSlot h).val = idx := div_mul_add_mod idx (b - 1)
private abbrev graftEmbedBot {m b : ℕ} (q : Fin m) : TreeVertex b → TreeVertex (m * b) :=
  embVertex (fun r ↦ ⟨q.val * b + r.val, block_index_lt q r⟩)
    (fun k ↦ ⟨q.val * (b - 1) + k.val, block_internal_lt q k⟩)
private def graftEmbedTop {m b : ℕ} (hb : 1 ≤ b) (T_bot : Fin m → CompTree b) :
    TreeVertex m → TreeVertex (m * b)
  | Sum.inl q => graftEmbedBot q (T_bot q).root
  | Sum.inr j => Sum.inr ⟨m * (b - 1) + j.val, top_internal_lt hb j⟩
private theorem graftEmbedBot_eq_iff {m b : ℕ} {q₁ q₂ : Fin m} {u v : TreeVertex b} :
    graftEmbedBot q₁ u = graftEmbedBot q₂ v ↔ q₁ = q₂ ∧ u = v := by
  refine ⟨fun h ↦ ?_, fun ⟨hq, huv⟩ ↦ by subst hq; subst huv; rfl⟩
  rcases u with r₁ | k₁ <;> rcases v with r₂ | k₂ <;>
    simp only [graftEmbedBot, embVertex, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq,
      reduceCtorEq] at h
  · obtain ⟨hq, hr⟩ := mul_add_div_mod_inj r₁.isLt r₂.isLt h
    exact ⟨Fin.ext hq, congrArg Sum.inl (Fin.ext hr)⟩
  · obtain ⟨hq, hk⟩ := mul_add_div_mod_inj k₁.isLt k₂.isLt h
    exact ⟨Fin.ext hq, congrArg Sum.inr (Fin.ext hk)⟩
private theorem graftEmbedBot_ne_top_inr {m b : ℕ} (hb : 1 ≤ b) (q : Fin m) (u : TreeVertex b)
    (j : Fin (m - 1)) :
    graftEmbedBot q u ≠ Sum.inr ⟨m * (b - 1) + j.val, top_internal_lt hb j⟩ := by
  rcases u with _ | k <;> simp only [graftEmbedBot, embVertex, ne_eq, Sum.inr.injEq,
    Fin.mk.injEq, reduceCtorEq, not_false_eq_true]
  have := block_index_lt q k; omega
private theorem graftEmbedTop_injective {m b : ℕ} (hb : 1 ≤ b) (T_bot : Fin m → CompTree b) :
    Function.Injective (graftEmbedTop hb T_bot) := by
  rintro (q₁ | j₁) (q₂ | j₂) h
  · exact congrArg Sum.inl (graftEmbedBot_eq_iff.mp h).1
  · exact absurd h (graftEmbedBot_ne_top_inr hb q₁ _ j₂)
  · exact absurd h.symm (graftEmbedBot_ne_top_inr hb q₂ _ j₁)
  · simp only [graftEmbedTop, Sum.inr.injEq, Fin.mk.injEq] at h
    exact congrArg Sum.inr (Fin.ext (by omega))
private theorem graftEmbedBot_ne_top {m b : ℕ} (hb : 1 ≤ b) (T_bot : Fin m → CompTree b)
    {q : Fin m} {u : TreeVertex b} (hu : u ≠ (T_bot q).root) (w : TreeVertex m) :
    graftEmbedBot q u ≠ graftEmbedTop hb T_bot w := by
  rcases w with _ | j
  · intro h; obtain ⟨rfl, rfl⟩ := graftEmbedBot_eq_iff.mp h; exact hu rfl
  · exact graftEmbedBot_ne_top_inr hb q u j
private def graftChildSlot {m b : ℕ} (T_top : CompTree m) (hb : 1 ≤ b)
    (T_bot : Fin m → CompTree b) (idx : Fin (m * b - 1)) (side : Bool) : TreeVertex (m * b) :=
  if h_bot : idx.val < m * (b - 1) then
    graftEmbedBot (botBlock h_bot) ((T_bot (botBlock h_bot)).childSlot (botSlot h_bot) side)
  else
    graftEmbedTop hb T_bot (T_top.childSlot ⟨idx.val - m * (b - 1), by
      have := mul_pred_add_pred T_top.one_le hb; have := idx.isLt; omega⟩ side)
private theorem graftChildSlot_inr_lt {m b : ℕ} (T_top : CompTree m) (hb : 1 ≤ b)
    (T_bot : Fin m → CompTree b) (idx z : Fin (m * b - 1)) (side : Bool)
    (h : graftChildSlot T_top hb T_bot idx side = Sum.inr z) : z < idx := by
  dsimp only [graftChildSlot] at h
  by_cases h_bot : idx.val < m * (b - 1)
  · rw [dite_eq_left h_bot, embVertex_eq_inr] at h; obtain ⟨k', hc, rfl⟩ := h
    have hlt := (T_bot (botBlock h_bot)).childSlot_inr_lt (botSlot h_bot) k' side hc
    have := botBlock_botSlot_eq h_bot; rw [Fin.lt_def] at hlt ⊢; dsimp at hlt ⊢; omega
  · rw [dite_eq_right h_bot] at h
    set j : Fin (m - 1) := ⟨idx.val - m * (b - 1), by
      have := mul_pred_add_pred T_top.one_le hb; have := idx.isLt; omega⟩
    cases hc : T_top.childSlot j side with
    | inl q =>
      rw [hc] at h; obtain ⟨kr, _, rfl⟩ := embVertex_eq_inr.mp h
      have := block_index_lt q kr; rw [Fin.lt_def]; dsimp; omega
    | inr j' =>
      rw [hc] at h; simp only [graftEmbedTop, Sum.inr.injEq] at h
      have hlt := T_top.childSlot_inr_lt j j' side hc
      subst h; rw [Fin.lt_def] at hlt ⊢; simp only [j] at hlt ⊢; omega

/-- Uniform two-stage block grafting of `m` bottom trees `T_bot q` under a top tree `T_top`. -/
def graftUniform {m b : ℕ} (T_top : CompTree m) (hb : 1 ≤ b)
    (T_bot : Fin m → CompTree b) : CompTree (m * b) :=
  ofChildSlot (Nat.mul_pos T_top.one_le hb) (graftChildSlot T_top hb T_bot)
    (graftChildSlot_inr_lt T_top hb T_bot) fun {idx₁ idx₂ s₁ s₂} h ↦ by
      dsimp only [graftChildSlot] at h
      by_cases hb₁ : idx₁.val < m * (b - 1) <;> by_cases hb₂ : idx₂.val < m * (b - 1)
      · rw [dite_eq_left hb₁, dite_eq_left hb₂] at h
        obtain ⟨hq, hc⟩ := graftEmbedBot_eq_iff.mp h
        rw [hq] at hc; obtain ⟨hk, rfl⟩ := (T_bot _).childSlot_inj hc
        have h₁ := botBlock_botSlot_eq hb₁; rw [hq, hk, botBlock_botSlot_eq hb₂] at h₁
        exact ⟨Fin.ext h₁.symm, rfl⟩
      · rw [dite_eq_left hb₁, dite_eq_right hb₂] at h
        exact absurd h (graftEmbedBot_ne_top hb T_bot ((T_bot _).childSlot_ne_root _ s₁) _)
      · rw [dite_eq_right hb₁, dite_eq_left hb₂] at h
        exact absurd h.symm (graftEmbedBot_ne_top hb T_bot ((T_bot _).childSlot_ne_root _ s₂) _)
      · rw [dite_eq_right hb₁, dite_eq_right hb₂] at h
        obtain ⟨hj, rfl⟩ := T_top.childSlot_inj (graftEmbedTop_injective hb T_bot h)
        have hj_val : idx₁.val - m * (b - 1) = idx₂.val - m * (b - 1) := congrArg Fin.val hj
        exact ⟨Fin.ext (by omega), rfl⟩

private theorem graftHomBot {m b : ℕ} (T_top : CompTree m) (hb : 1 ≤ b)
    (T_bot : Fin m → CompTree b) (q : Fin m) :
    TreeHom (T_bot q) (graftUniform T_top hb T_bot) (graftEmbedBot q)
      (fun k ↦ ⟨q.val * (b - 1) + k.val, block_internal_lt q k⟩) :=
  ⟨fun _ ↦ rfl, fun k _ ↦ by
    have hlt := block_index_lt q k; have hb1 : 0 < b - 1 := by have := k.isLt; omega
    rw [graftUniform, ofChildSlot_childSlot]; dsimp only [graftChildSlot]; rw [dite_eq_left hlt]
    have hq : botBlock hlt = q := Fin.ext (by
      dsimp [botBlock]; rw [add_comm, Nat.add_mul_div_right _ _ hb1, Nat.div_eq_of_lt k.isLt,
        zero_add])
    have hk : botSlot hlt = k := Fin.ext (by
      dsimp [botSlot]; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt])
    rw [hq, hk]⟩
private theorem graftHomTop {m b : ℕ} (T_top : CompTree m) (hb : 1 ≤ b)
    (T_bot : Fin m → CompTree b) :
    TreeHom T_top (graftUniform T_top hb T_bot) (graftEmbedTop hb T_bot)
      (fun j ↦ ⟨m * (b - 1) + j.val, top_internal_lt hb j⟩) :=
  ⟨fun _ ↦ rfl, fun j _ ↦ by
    have hge : ¬ (m * (b - 1) + j.val < m * (b - 1)) := by omega
    rw [graftUniform, ofChildSlot_childSlot]; dsimp only [graftChildSlot]; rw [dite_eq_right hge]
    congr 2; exact Fin.ext (Nat.add_sub_cancel_left _ _)⟩
private theorem graftUniform_root_eq {m b : ℕ} (T_top : CompTree m) (hb : 1 ≤ b)
    (T_bot : Fin m → CompTree b) :
    (graftUniform T_top hb T_bot).root = graftEmbedTop hb T_bot T_top.root := by
  have hm := T_top.one_le
  by_cases hm2 : 2 ≤ m
  · have hmb2 : 2 ≤ m * b := le_trans (by omega : 2 ≤ m * 1) (Nat.mul_le_mul_left m hb)
    rw [(graftUniform T_top hb T_bot).root_of_two_le hmb2, T_top.root_of_two_le hm2]
    dsimp only [graftEmbedTop]; congr 1; apply Fin.ext; dsimp
    have := mul_pred_add_pred hm hb; omega
  · obtain rfl : m = 1 := by omega
    rw [T_top.root_of_eq_one rfl]; dsimp only [graftEmbedTop]
    by_cases hb2 : 2 ≤ b
    · rw [(graftUniform T_top hb T_bot).root_of_two_le (by omega),
        (T_bot ⟨0, Nat.zero_lt_one⟩).root_of_two_le hb2]; simp [graftEmbedBot, embVertex]
    · obtain rfl : b = 1 := by omega
      rw [(graftUniform T_top hb T_bot).root_of_eq_one rfl,
        (T_bot ⟨0, Nat.zero_lt_one⟩).root_of_eq_one rfl]; rfl

/-- Floating-point evaluation of `graftUniform T_top hb T_bot` equals two-stage evaluation. -/
theorem computedSum_graftUniform {m b : ℕ} (T_top : CompTree m) (hb : 1 ≤ b)
    (T_bot : Fin m → CompTree b) (x : Fin (m * b) → ℝ) (δ : Fin (m * b - 1) → ℝ) :
    (CompTree.graftUniform T_top hb T_bot).computedSum x δ =
      T_top.computedSum
        (fun q ↦ (T_bot q).computedSum (graftBlockInput x q) (graftBlockRoundoff hb δ q))
        (graftTopRoundoff hb δ) := by
  rw [computedSum_def, computedSum_def, graftUniform_root_eq]
  refine (graftHomTop T_top hb T_bot).computedVertexSum (fun q ↦ ?_) T_top.root
  rw [computedSum_def]
  exact (graftHomBot T_top hb T_bot q).computedVertexSum (fun _ ↦ computedVertexSum_inl _ _ _ _) _

/-- Constant bottom height `h₀` yields grafted height `T_top.height + h₀`. -/
theorem height_graftUniform_const {m b : ℕ} (T_top : CompTree m) (hb : 1 ≤ b)
    (T_bot : Fin m → CompTree b) {h₀ : ℕ} (hbot : ∀ q : Fin m, (T_bot q).height = h₀) :
    (CompTree.graftUniform T_top hb T_bot).height = T_top.height + h₀ := by
  rw [height_def, height_def, graftUniform_root_eq]
  refine (graftHomTop T_top hb T_bot).nodeHeight (fun q ↦ ?_) T_top.root
  change (graftUniform T_top hb T_bot).nodeHeight (graftEmbedBot q (T_bot q).root) = h₀
  rw [(graftHomBot T_top hb T_bot q).nodeHeight (fun _ ↦ nodeHeight_inl _ _), add_zero,
    ← height_def, hbot q]

private theorem sum_fin_graft {m b : ℕ} {M : Type*} [AddCommMonoid M] (hm : 1 ≤ m) (hb : 1 ≤ b)
    (f : Fin (m * b - 1) → M) :
    ∑ idx : Fin (m * b - 1), f idx =
      (∑ q : Fin m, ∑ k : Fin (b - 1), f ⟨q.val * (b - 1) + k.val, block_internal_lt q k⟩) +
        ∑ j : Fin (m - 1), f ⟨m * (b - 1) + j.val, top_internal_lt hb j⟩ := by
  rw [← (finCongr (mul_pred_add_pred hm hb)).sum_comp, sum_fin_add,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  exact congrArg (· + _) (Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦
    congrArg f (Fin.ext (by dsimp [finCongr, finProdFinEquiv]; ring)))

/-- When `2 ≤ b`, leaf-pair nodes of `graftUniform T_top hb T_bot` are those of `T_bot`. -/
theorem numLeafPairNodes_graftUniform_of_two_le {m b : ℕ} (T_top : CompTree m) (hb : 1 ≤ b)
    (hb2 : 2 ≤ b) (T_bot : Fin m → CompTree b) :
    (CompTree.graftUniform T_top hb T_bot).numLeafPairNodes =
      ∑ q : Fin m, (T_bot q).numLeafPairNodes := by
  simp only [numLeafPairNodes_def, Finset.card_filter]; rw [sum_fin_graft T_top.one_le hb]
  have hbot_iff := fun (q : Fin m) (k : Fin (b - 1)) ↦
    embVertex_isLeafPairNode (graftHomBot T_top hb T_bot q) k
  have htop_false : ∀ j : Fin (m - 1),
      ¬ (graftUniform T_top hb T_bot).IsLeafPairNode
          ⟨m * (b - 1) + j.val, top_internal_lt hb j⟩ := by
    intro j hp; rw [isLeafPairNode_def] at hp; rcases hp with ⟨⟨_, hi⟩, -⟩
    rw [(graftHomTop T_top hb T_bot).map_left] at hi
    cases hc : T_top.leftChild j with
    | inl q =>
      rw [hc] at hi; dsimp only [graftEmbedTop] at hi
      rw [(T_bot q).root_of_two_le hb2] at hi; simp [graftEmbedBot, embVertex] at hi
    | inr _ => rw [hc] at hi; simp [graftEmbedTop] at hi
  simp only [hbot_iff, htop_false, ↓reduceIte, Finset.sum_const_zero, add_zero]

/-- Sum of squared exact partial sums of `graftUniform T_top hb T_bot` splits across stages. -/
theorem sum_sq_exactPartialSum_graftUniform {m b : ℕ} (T_top : CompTree m) (hb : 1 ≤ b)
    (T_bot : Fin m → CompTree b) (x : Fin (m * b) → ℝ) :
    ∑ idx : Fin (m * b - 1), ((CompTree.graftUniform T_top hb T_bot).exactPartialSum x idx) ^ 2 =
      (∑ q : Fin m, ∑ k : Fin (b - 1),
          ((T_bot q).exactPartialSum (graftBlockInput x q) k) ^ 2) +
        ∑ j : Fin (m - 1),
          (T_top.exactPartialSum (fun q ↦ ∑ r : Fin b, graftBlockInput x q r) j) ^ 2 := by
  rw [sum_fin_graft T_top.one_le hb]
  have hbot_sum := fun (q : Fin m) ↦ (graftHomBot T_top hb T_bot q).exactVertexSum (x := x)
    (fun _ ↦ exactVertexSum_inl _ _ _)
  have hB := fun (q : Fin m) (k : Fin (b - 1)) ↦
    (graftHomBot T_top hb T_bot q).exactPartialSum (x := x) (fun _ ↦ exactVertexSum_inl _ _ _) k
  have hT := (graftHomTop T_top hb T_bot).exactPartialSum (x := x) fun q ↦ by
    change (graftUniform T_top hb T_bot).exactVertexSum x (graftEmbedBot q (T_bot q).root) = _
    rw [hbot_sum, ← exactSum_def, exactSum_eq_sum]
  simp only [hB, hT]; rfl

/-- Two-stage weighted-height bound for `graftUniform T_top hb T_bot` under `graftPrecision`. -/
theorem weightedHeight_graftUniform_le {m b : ℕ} (T_top : CompTree m) (hb : 1 ≤ b)
    (T_bot : Fin m → CompTree b) (u_lo u_hi : ℝ) {h_lo : ℕ}
    (hbot : ∀ q : Fin m, (T_bot q).height ≤ h_lo) :
    (CompTree.graftUniform T_top hb T_bot).weightedHeight (graftPrecision hb u_lo u_hi) ≤
      (h_lo : ℝ) * u_lo ^ 2 + (T_top.height : ℝ) * u_hi ^ 2 := by
  let G := CompTree.graftUniform T_top hb T_bot
  let u : Fin (m * b - 1) → ℝ := graftPrecision hb u_lo u_hi
  have hwd_top : ∀ w : TreeVertex m,
      G.weightedDepth u (graftEmbedTop hb T_bot w) = T_top.weightedDepth (fun _ ↦ u_hi) w :=
    fun w ↦ by
      rw [(graftHomTop T_top hb T_bot).weightedDepth
        (fun _ ↦ graftPrecision_of_ge hb u_lo u_hi (Nat.le_add_right _ _)) w,
        ← graftUniform_root_eq, G.weightedDepth_def, G.strictAncestors_root, Finset.sum_empty,
        add_zero]
  have hwd_bot : ∀ (q : Fin m) (v : TreeVertex b), G.weightedDepth u (graftEmbedBot q v) =
      (T_bot q).weightedDepth (fun _ ↦ u_lo) v + T_top.weightedDepth (fun _ ↦ u_hi) (Sum.inl q) :=
    fun q v ↦ by
      rw [(graftHomBot T_top hb T_bot q).weightedDepth
        (fun k ↦ graftPrecision_of_lt hb u_lo u_hi (block_index_lt q k)) v,
        ← hwd_top (Sum.inl q)]; rfl
  have htop_le := fun w ↦
    (T_top.weightedDepth_le_weightedHeight _ w).trans_eq (T_top.weightedHeight_const u_hi)
  have hbot_le := fun q v ↦ ((T_bot q).weightedDepth_le_weightedHeight _ v).trans
    ((T_bot q).weightedHeight_const u_lo ▸
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hbot q)) (sq_nonneg u_lo))
  rw [weightedHeight_def]; refine Finset.sup'_le _ _ fun z _ ↦ ?_
  cases z with
  | inl idx =>
    rw [show (Sum.inl idx : TreeVertex (m * b)) =
        graftEmbedBot ⟨idx.val / b, div_lt_of_lt_mul_right idx.isLt⟩
          (Sum.inl ⟨idx.val % b, Nat.mod_lt _ hb⟩) from
      congrArg Sum.inl (Fin.ext (div_mul_add_mod idx.val b).symm), hwd_bot]
    exact add_le_add (hbot_le _ _) (htop_le _)
  | inr idx =>
    by_cases h_lt : idx.val < m * (b - 1)
    · rw [show (Sum.inr idx : TreeVertex (m * b)) =
          graftEmbedBot (botBlock h_lt) (Sum.inr (botSlot h_lt)) from
        congrArg Sum.inr (Fin.ext (botBlock_botSlot_eq h_lt).symm), hwd_bot]
      exact add_le_add (hbot_le _ _) (htop_le _)
    · rw [show (Sum.inr idx : TreeVertex (m * b)) =
          graftEmbedTop hb T_bot (Sum.inr ⟨idx.val - m * (b - 1), by
            have := mul_pred_add_pred T_top.one_le hb; have := idx.isLt; omega⟩) from
        congrArg Sum.inr (Fin.ext (by simp only; omega)), hwd_top]
      exact le_add_of_nonneg_of_le
        (mul_nonneg (Nat.cast_nonneg h_lo) (sq_nonneg u_lo)) (htop_le _)

end CompTree

end Papers.arxiv_2203_15928
