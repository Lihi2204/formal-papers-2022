module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Carvalho, "QUBO formulations for
   NP-Hard spanning tree problems", arXiv:2209.05024 (v1), https://arxiv.org/abs/2209.05024.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Qubo.Basic
public import Papers.arxiv_2209_05024.TreeCorrespondence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `k`-Minimum Spanning Tree QUBO Formulation

Formalizes Section 5.1 (`k`-Minimum Spanning Tree) of Ivan Carvalho, *"QUBO formulations for
NP-Hard spanning tree problems"* (`arXiv:2209.05024v1`) on canonical `SimpleGraph`,
`SimpleGraph.IsTree`, `UnitCommitment.IsBinaryVec`, and `Optimization.Qubo.quboObj` carriers
under standard Lean axioms.

## Main declarations

- `KMSTVar`, `kmstX`, `kmstY`, `kmstVec`, `isBinaryVec_kmstVec_iff`, `card_kmstVar`:
  variable index type `(V × Fin k) ⊕ (V × Fin (k - 1))` of cardinality `2 |V| k - |V|`.
- `kmstEdgeCost`, `kmstHTree`, `kmstHCst1`, `kmstHCst2`, `kmstHamiltonian`,
  `kmstHamiltonian_witness`: kMST QUBO Hamiltonian and evaluation on feasible tree witnesses.
- `kmstQuboMatrix`, `kmstQuboLinear`, `kmstQuboConst`, `kmstHamiltonian_eq_quboObj`,
  `card_kmstQuboMatrix_offDiag_ne_zero_le`: exact matrix QUBO representation for all `z` and
  `O(|V|^2 k + |V| k^2)` off-diagonal interaction bound.
- `kmstHamiltonian_lt_of_invalid`, `kmst_qubo_sound_and_optimal`: penalty lower bound
  `\lambda_A > \lambda_B |V| W_{\max}`, strict gap over invalid binary states, and exact
  ground-state equivalence with minimum-weight `k`-trees (and connected subgraphs on `≥ k`
  vertices).
- `kmst_concrete_witness`: non-vacuity witness on `⊤ : SimpleGraph (Fin 3)` with `k = 2`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2209.05024v1`), Section 5.1
(`paper.tex:189-233`):

- `paper.tex:194-198`: `k`-MST definition on connected subgraphs with at least `k` vertices,
  reduction to `k`-vertex trees, and variable count `2 |V| k - |V|`.
- `paper.tex:204-228`: Hamiltonian components `H_{Tree}`, `H_{Cst}^{(1)}`, `H_{Cst}^{(2)}`,
  and `H_{kMST}`.
- `paper.tex:230-232`: penalty bound `\lambda_A > \lambda_B |V| \max_{(u,v) \in E} W_{u,v} > 0`
  and `\mathcal{O}(|V|^2 k + |V| k^2)` variable interactions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_05024

open scoped BigOperators
open PaperLib

section Variables

/-- Index type for the `k`-MST QUBO variables: `x_{v, i}` for `i ∈ Fin k` and `y_{v, j}` for
`j ∈ Fin (k - 1)`. -/
abbrev KMSTVar (V : Type*) (k : ℕ) : Type _ :=
  (V × Fin k) ⊕ (V × Fin (k - 1))

/-- Position-variable slice `x_{v, i}` extracted from `z : KMSTVar V k → ℝ`. -/
def kmstX {V : Type*} {k : ℕ} (z : KMSTVar V k → ℝ) : V → Fin k → ℝ :=
  fun v i ↦ z (Sum.inl (v, i))

/-- Parent-position variable slice `y_{v, j}` extracted from `z : KMSTVar V k → ℝ`. -/
def kmstY {V : Type*} {k : ℕ} (z : KMSTVar V k → ℝ) : V → Fin (k - 1) → ℝ :=
  fun v j ↦ z (Sum.inr (v, j))

/-- Combine `(x, y)` into a single variable vector on `KMSTVar V k`. -/
def kmstVec {V : Type*} {k : ℕ} (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    KMSTVar V k → ℝ
  | Sum.inl (v, i) => x v i
  | Sum.inr (v, j) => y v j

lemma kmstX_def {V : Type*} {k : ℕ} (z : KMSTVar V k → ℝ) :
    kmstX z = fun v i ↦ z (Sum.inl (v, i)) := by rfl

@[simp, grind =]
lemma kmstX_apply {V : Type*} {k : ℕ} (z : KMSTVar V k → ℝ) (v : V) (i : Fin k) :
    kmstX z v i = z (Sum.inl (v, i)) := by rfl

lemma kmstY_def {V : Type*} {k : ℕ} (z : KMSTVar V k → ℝ) :
    kmstY z = fun v j ↦ z (Sum.inr (v, j)) := by rfl

@[simp, grind =]
lemma kmstY_apply {V : Type*} {k : ℕ} (z : KMSTVar V k → ℝ) (v : V) (j : Fin (k - 1)) :
    kmstY z v j = z (Sum.inr (v, j)) := by rfl

lemma kmstVec_def {V : Type*} {k : ℕ} (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    kmstVec x y = Sum.elim (fun p ↦ x p.1 p.2) (fun p ↦ y p.1 p.2) := by
  ext p; rcases p with ⟨v, i⟩ | ⟨v, j⟩ <;> rfl

@[simp, grind =]
lemma kmstVec_inl {V : Type*} {k : ℕ} (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ)
    (v : V) (i : Fin k) : kmstVec x y (Sum.inl (v, i)) = x v i := by rfl

@[simp, grind =]
lemma kmstVec_inr {V : Type*} {k : ℕ} (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ)
    (v : V) (j : Fin (k - 1)) : kmstVec x y (Sum.inr (v, j)) = y v j := by rfl

@[simp]
lemma kmstX_kmstVec {V : Type*} {k : ℕ} (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    kmstX (kmstVec x y) = x := by rfl

@[simp]
lemma kmstY_kmstVec {V : Type*} {k : ℕ} (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    kmstY (kmstVec x y) = y := by rfl

@[simp]
lemma kmstVec_kmstX_kmstY {V : Type*} {k : ℕ} (z : KMSTVar V k → ℝ) :
    kmstVec (kmstX z) (kmstY z) = z := by
  ext p; rcases p with ⟨v, i⟩ | ⟨v, j⟩ <;> simp

/-- A combined vector `kmstVec x y` is binary iff both `x` and `y` are binary matrices. -/
theorem isBinaryVec_kmstVec_iff {V : Type*} {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    UnitCommitment.IsBinaryVec (kmstVec x y) ↔ IsBinaryMatrix x ∧ IsBinaryMatrix y := by
  rw [UnitCommitment.isBinaryVec_iff]
  constructor
  · intro hz
    exact ⟨fun v i ↦ by simpa using hz (Sum.inl (v, i)),
      fun v j ↦ by simpa using hz (Sum.inr (v, j))⟩
  · rintro ⟨hx, hy⟩ (⟨v, i⟩ | ⟨v, j⟩)
    · simpa using hx v i
    · simpa using hy v j

/-- A vector `z : KMSTVar V k → ℝ` is binary iff its slices `kmstX z` and `kmstY z` are binary
matrices. -/
theorem isBinaryVec_iff_kmstX_kmstY {V : Type*} {k : ℕ} (z : KMSTVar V k → ℝ) :
    UnitCommitment.IsBinaryVec z ↔ IsBinaryMatrix (kmstX z) ∧ IsBinaryMatrix (kmstY z) := by
  simpa using isBinaryVec_kmstVec_iff (kmstX z) (kmstY z)

/-- Exact variable count `2 |V| k - |V|` for the `k`-MST QUBO formulation (`1 ≤ k`). -/
theorem card_kmstVar {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (KMSTVar V k) = 2 * Fintype.card V * k - Fintype.card V := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  ring_nf
  omega

end Variables

section Hamiltonian

/-- Edge-cost sum over edges of `G`:
`\sum_{(u, v) \in E} W_{u, v} \sum_{i=1}^{k-1} x_{u, i} y_{v, i}`. -/
def kmstEdgeCost {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) {k : ℕ} (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, if G.Adj u v then W u v * dirEdgeIndicator x y u v else 0

lemma kmstEdgeCost_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) {k : ℕ} (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    kmstEdgeCost G W x y =
      ∑ u : V, ∑ v : V, if G.Adj u v then W u v * dirEdgeIndicator x y u v else 0 := by rfl

/-- Tree-cost and non-edge penalty Hamiltonian `H_{Tree}` for `k`-MST. -/
def kmstHTree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) : ℝ :=
  lamB * kmstEdgeCost G W x y + lamA * nonEdgePenalty G x y

lemma kmstHTree_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    kmstHTree G W lamA lamB x y = lamB * kmstEdgeCost G W x y + lamA * nonEdgePenalty G x y := by
  rfl

/-- Permutation collision and occupancy Hamiltonian `H_{Cst}^{(1)}` for `k`-MST. -/
def kmstHCst1 {V : Type*} [Fintype V] [LinearOrder V] (lamA : ℝ) {k : ℕ}
    (x : V → Fin k → ℝ) : ℝ :=
  lamA * permCollisionPenalty x

lemma kmstHCst1_def {V : Type*} [Fintype V] [LinearOrder V] (lamA : ℝ) {k : ℕ}
    (x : V → Fin k → ℝ) :
    kmstHCst1 lamA x = lamA * permCollisionPenalty x := by rfl

/-- Forward-parent and parent-count Hamiltonian `H_{Cst}^{(2)}` for `k`-MST. -/
def kmstHCst2 {V : Type*} [Fintype V] (lamA : ℝ) {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) : ℝ :=
  lamA * (forwardParentPenalty x y + parentCountPenaltyKMST x y)

lemma kmstHCst2_def {V : Type*} [Fintype V] (lamA : ℝ) {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    kmstHCst2 lamA x y = lamA * (forwardParentPenalty x y + parentCountPenaltyKMST x y) := by rfl

/-- Total `k`-MST QUBO Hamiltonian `H_{kMST} = H_{Tree} + H_{Cst}^{(1)} + H_{Cst}^{(2)}`. -/
def kmstHamiltonian {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ}
    (z : KMSTVar V k → ℝ) : ℝ :=
  kmstHTree G W lamA lamB (kmstX z) (kmstY z) + kmstHCst1 lamA (kmstX z) +
    kmstHCst2 lamA (kmstX z) (kmstY z)

lemma kmstHamiltonian_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ}
    (z : KMSTVar V k → ℝ) :
    kmstHamiltonian G W lamA lamB z =
      kmstHTree G W lamA lamB (kmstX z) (kmstY z) + kmstHCst1 lamA (kmstX z) +
        kmstHCst2 lamA (kmstX z) (kmstY z) := by rfl

/-- Decomposition of `kmstHamiltonian` into objective cost and structural/non-edge penalties. -/
theorem kmstHamiltonian_eq_penalties {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ}
    (z : KMSTVar V k → ℝ) :
    kmstHamiltonian G W lamA lamB z =
      lamB * kmstEdgeCost G W (kmstX z) (kmstY z) +
        lamA * (nonEdgePenalty G (kmstX z) (kmstY z) +
          kmstStructuralPenalty (kmstX z) (kmstY z)) := by
  have hst : kmstStructuralPenalty (kmstX z) (kmstY z) =
      permCollisionPenalty (kmstX z) + forwardParentPenalty (kmstX z) (kmstY z) +
        parentCountPenaltyKMST (kmstX z) (kmstY z) := rfl
  rw [kmstHamiltonian_def, kmstHTree_def, kmstHCst1_def, kmstHCst2_def, hst]
  ring

/-- On any valid witness `w` whose tree lies in `G`, `kmstHamiltonian` evaluates to
`\lambda_B * edgeWeightSum W (orderingTree w)`. -/
theorem kmstHamiltonian_witness {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : V → V → ℝ} (hW : ∀ u v, W u v = W v u)
    (lamA lamB : ℝ) {k : ℕ} (w : RootedTreeOrdering V k) [DecidableRel (orderingTree w).Adj]
    (hle : orderingTree w ≤ G) :
    kmstHamiltonian G W lamA lamB (kmstVec (ordPosX w) (ordParY w)) =
      lamB * edgeWeightSum W (orderingTree w) := by
  rw [kmstHamiltonian_eq_penalties, kmstX_kmstVec, kmstY_kmstVec]
  have hpen_nonedge : nonEdgePenalty G (ordPosX w) (ordParY w) = 0 :=
    (nonEdgePenalty_witness_eq_zero_iff G w).mpr hle
  have hpen_struct : kmstStructuralPenalty (ordPosX w) (ordParY w) = 0 :=
    (kmstStructuralPenalty_eq_zero_iff (isBinaryMatrix_ordPosX w)
      (isBinaryMatrix_ordParY w)).mpr ⟨w, rfl, rfl⟩
  have hedge : kmstEdgeCost G W (ordPosX w) (ordParY w) = edgeWeightSum W (orderingTree w) := by
    rw [kmstEdgeCost_def, edgeWeightSum_orderingTree w hW]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hadj
    · rfl
    · rw [dirEdgeIndicator_witness]
      split_ifs with hex
      · rcases hex with ⟨i, hi, h⟩
        exact absurd (hle ((orderingTree_adj_iff w u v).mpr ⟨i, hi, Or.inl h⟩)) hadj
      · simp
  rw [hpen_nonedge, hpen_struct, hedge, add_zero, mul_zero, add_zero]

end Hamiltonian

section QuboMatrix

/-- Quadratic coefficient matrix `A` representing `kmstHamiltonian` as a canonical QUBO
instance over `KMSTVar V k`. -/
def kmstQuboMatrix {V : Type*} [DecidableEq V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ} :
    Matrix (KMSTVar V k) (KMSTVar V k) ℝ :=
  Matrix.of fun p q ↦ match p, q with
    | Sum.inl (u, i₁), Sum.inl (v, i₂) =>
        (if v < u ∧ i₁ = i₂ then lamA else 0) +
          (if u = v ∧ i₁ < i₂ then lamA else 0) +
          (if i₁ = i₂ then lamA else 0) +
          (if u = v ∧ 1 ≤ i₁.1 ∧ 1 ≤ i₂.1 then lamA else 0)
    | Sum.inl (u, i), Sum.inr (v, j) =>
        (if i.1 = j.1 then (if G.Adj u v then lamB * W u v else lamA) else 0) +
          (if u = v ∧ 1 ≤ i.1 ∧ i.1 ≤ j.1 then lamA else 0) +
          (if u = v ∧ 1 ≤ i.1 then -lamA else 0)
    | Sum.inr (u, _), Sum.inl (v, i) =>
        if u = v ∧ 1 ≤ i.1 then -lamA else 0
    | Sum.inr (u, _), Sum.inr (v, _) =>
        if u = v then lamA else 0

@[simp]
lemma kmstQuboMatrix_inl_inl {V : Type*} [DecidableEq V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ}
    (u v : V) (i₁ i₂ : Fin k) :
    kmstQuboMatrix G W lamA lamB (Sum.inl (u, i₁)) (Sum.inl (v, i₂)) =
      (if v < u ∧ i₁ = i₂ then lamA else 0) +
        (if u = v ∧ i₁ < i₂ then lamA else 0) +
        (if i₁ = i₂ then lamA else 0) +
        (if u = v ∧ 1 ≤ i₁.1 ∧ 1 ≤ i₂.1 then lamA else 0) := by rfl

@[simp]
lemma kmstQuboMatrix_inl_inr {V : Type*} [DecidableEq V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ}
    (u v : V) (i : Fin k) (j : Fin (k - 1)) :
    kmstQuboMatrix G W lamA lamB (Sum.inl (u, i)) (Sum.inr (v, j)) =
      (if i.1 = j.1 then (if G.Adj u v then lamB * W u v else lamA) else 0) +
        (if u = v ∧ 1 ≤ i.1 ∧ i.1 ≤ j.1 then lamA else 0) +
        (if u = v ∧ 1 ≤ i.1 then -lamA else 0) := by rfl

@[simp]
lemma kmstQuboMatrix_inr_inl {V : Type*} [DecidableEq V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ}
    (u v : V) (j : Fin (k - 1)) (i : Fin k) :
    kmstQuboMatrix G W lamA lamB (Sum.inr (u, j)) (Sum.inl (v, i)) =
      if u = v ∧ 1 ≤ i.1 then -lamA else 0 := by rfl

@[simp]
lemma kmstQuboMatrix_inr_inr {V : Type*} [DecidableEq V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ}
    (u v : V) (j₁ j₂ : Fin (k - 1)) :
    kmstQuboMatrix G W lamA lamB (Sum.inr (u, j₁)) (Sum.inr (v, j₂)) =
      if u = v then lamA else 0 := by rfl

/-- Linear coefficient vector `b` for the `k`-MST QUBO objective. -/
def kmstQuboLinear {V : Type*} {k : ℕ} (lamA : ℝ) : KMSTVar V k → ℝ
  | Sum.inl _ => -2 * lamA
  | Sum.inr _ => 0

lemma kmstQuboLinear_def {V : Type*} {k : ℕ} (lamA : ℝ) :
    kmstQuboLinear (V := V) (k := k) lamA =
      Sum.elim (fun _ ↦ -2 * lamA) (fun _ ↦ 0) := by
  ext p; rcases p with ⟨v, i⟩ | ⟨v, j⟩ <;> rfl

@[simp, grind =]
lemma kmstQuboLinear_inl {V : Type*} {k : ℕ} (lamA : ℝ) (v : V) (i : Fin k) :
    kmstQuboLinear (V := V) (k := k) lamA (Sum.inl (v, i)) = -2 * lamA := by rfl

@[simp, grind =]
lemma kmstQuboLinear_inr {V : Type*} {k : ℕ} (lamA : ℝ) (v : V) (j : Fin (k - 1)) :
    kmstQuboLinear (V := V) (k := k) lamA (Sum.inr (v, j)) = 0 := by rfl

/-- Constant offset `c = k * \lambda_A` for the `k`-MST QUBO objective. -/
def kmstQuboConst (k : ℕ) (lamA : ℝ) : ℝ :=
  (k : ℝ) * lamA

lemma kmstQuboConst_def (k : ℕ) (lamA : ℝ) : kmstQuboConst k lamA = (k : ℝ) * lamA := by rfl

private lemma sum_ite_eq_collapse {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (u : α) (f : α → β → ℝ) :
    (∑ v : α, ∑ j : β, if u = v then f v j else 0) = ∑ j : β, f u j := by
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

private lemma sum_kmst_inl_inl {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ}
    (x : V → Fin k → ℝ) :
    (∑ p : V × Fin k, ∑ q : V × Fin k,
        kmstQuboMatrix G W lamA lamB (Sum.inl p) (Sum.inl q) * x p.1 p.2 * x q.1 q.2) =
      lamA * (∑ v : V, ∑ u : V, if v < u then ∑ i : Fin k, x u i * x v i else 0) +
        lamA * (∑ i : Fin k, ∑ j : Fin k, if i < j then ∑ v : V, x v i * x v j else 0) +
        lamA * (∑ i : Fin k, (∑ v : V, x v i) ^ 2) +
        lamA * (∑ v : V, (∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) ^ 2) := by
  simp only [Fintype.sum_prod_type, kmstQuboMatrix_inl_inl]
  have t1 : ∀ u (i₁ : Fin k) v i₂,
      (if v < u ∧ i₁ = i₂ then lamA else 0) * x u i₁ * x v i₂ =
        if i₁ = i₂ then (if v < u then lamA * (x u i₁ * x v i₂) else 0) else 0 := by
    intro u i₁ v i₂; by_cases h1 : v < u <;> by_cases h2 : i₁ = i₂ <;> simp [h1, h2]; ring
  have t2 : ∀ u (i₁ : Fin k) v i₂,
      (if u = v ∧ i₁ < i₂ then lamA else 0) * x u i₁ * x v i₂ =
        if u = v then (if i₁ < i₂ then lamA * (x u i₁ * x v i₂) else 0) else 0 := by
    intro u i₁ v i₂; by_cases h1 : u = v <;> by_cases h2 : i₁ < i₂ <;> simp [h1, h2]; ring
  have t3 : ∀ u (i₁ : Fin k) v i₂,
      (if i₁ = i₂ then lamA else 0) * x u i₁ * x v i₂ =
        if i₁ = i₂ then lamA * (x u i₁ * x v i₂) else 0 := by
    intro u i₁ v i₂; by_cases h1 : i₁ = i₂ <;> simp [h1]; ring
  have t4 : ∀ u (i₁ : Fin k) v i₂,
      (if u = v ∧ 1 ≤ i₁.1 ∧ 1 ≤ i₂.1 then lamA else 0) * x u i₁ * x v i₂ =
        if u = v then (if 1 ≤ i₁.1 ∧ 1 ≤ i₂.1 then lamA * (x u i₁ * x v i₂) else 0) else 0 := by
    intro u i₁ v i₂
    by_cases h1 : u = v <;> by_cases h2 : 1 ≤ i₁.1 ∧ 1 ≤ i₂.1 <;> simp [h1, h2]; ring
  have hexpand : ∀ u (i₁ : Fin k) v i₂,
      ((if v < u ∧ i₁ = i₂ then lamA else 0) + (if u = v ∧ i₁ < i₂ then lamA else 0) +
        (if i₁ = i₂ then lamA else 0) +
        (if u = v ∧ 1 ≤ i₁.1 ∧ 1 ≤ i₂.1 then lamA else 0)) * x u i₁ * x v i₂ =
        (if i₁ = i₂ then (if v < u then lamA * (x u i₁ * x v i₂) else 0) else 0) +
          (if u = v then (if i₁ < i₂ then lamA * (x u i₁ * x v i₂) else 0) else 0) +
          (if i₁ = i₂ then lamA * (x u i₁ * x v i₂) else 0) +
          (if u = v then (if 1 ≤ i₁.1 ∧ 1 ≤ i₂.1 then lamA * (x u i₁ * x v i₂) else 0)
            else 0) := fun u i₁ v i₂ ↦ by
    rw [add_mul, add_mul, add_mul, add_mul, add_mul, add_mul,
      t1 u i₁ v i₂, t2 u i₁ v i₂, t3 u i₁ v i₂, t4 u i₁ v i₂]
  simp_rw [hexpand, Finset.sum_add_distrib]
  have ha :
      (∑ u : V, ∑ i₁ : Fin k, ∑ v : V, ∑ i₂ : Fin k,
        if i₁ = i₂ then (if v < u then lamA * (x u i₁ * x v i₂) else 0) else 0) =
        lamA * (∑ v : V, ∑ u : V, if v < u then ∑ i : Fin k, x u i * x v i else 0) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [show (∑ u : V, ∑ i₁ : Fin k, ∑ v : V, if v < u then lamA * (x u i₁ * x v i₁) else 0) =
        ∑ v : V, ∑ u : V, ∑ i₁ : Fin k, if v < u then lamA * (x u i₁ * x v i₁) else 0 from by
      rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm, Finset.sum_comm]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp [Finset.mul_sum]
  have hb :
      (∑ u : V, ∑ i₁ : Fin k, ∑ v : V, ∑ i₂ : Fin k,
        if u = v then (if i₁ < i₂ then lamA * (x u i₁ * x v i₂) else 0) else 0) =
        lamA * (∑ i₁ : Fin k, ∑ i₂ : Fin k, if i₁ < i₂ then ∑ v : V, x v i₁ * x v i₂ else 0) := by
    simp_rw [sum_ite_eq_collapse]
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    split_ifs <;> simp [Finset.mul_sum]
  have hc :
      (∑ u : V, ∑ i₁ : Fin k, ∑ v : V, ∑ i₂ : Fin k,
        if i₁ = i₂ then lamA * (x u i₁ * x v i₂) else 0) =
        lamA * (∑ i : Fin k, (∑ v : V, x v i) ^ 2) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.mul_sum, sq, Finset.sum_mul]
  have hd :
      (∑ u : V, ∑ i₁ : Fin k, ∑ v : V, ∑ i₂ : Fin k,
        if u = v then (if 1 ≤ i₁.1 ∧ 1 ≤ i₂.1 then lamA * (x u i₁ * x v i₂) else 0) else 0) =
        lamA * (∑ v : V, (∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) ^ 2) := by
    simp_rw [sum_ite_eq_collapse]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    by_cases h1 : 1 ≤ i₁.1 <;> by_cases h2 : 1 ≤ i₂.1 <;> simp [h1, h2]
  rw [ha, hb, hc, hd]

private lemma sum_kmst_inl_inr {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    (∑ p : V × Fin k, ∑ q : V × Fin (k - 1),
        kmstQuboMatrix G W lamA lamB (Sum.inl p) (Sum.inr q) * x p.1 p.2 * y q.1 q.2) =
      lamB * kmstEdgeCost G W x y + lamA * nonEdgePenalty G x y +
        lamA * forwardParentPenalty x y -
        lamA * ∑ v : V,
          (∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) * (∑ j : Fin (k - 1), y v j) := by
  simp only [Fintype.sum_prod_type, kmstQuboMatrix_inl_inr]
  have t1 : ∀ u (i : Fin k) v (j : Fin (k - 1)),
      (if i.1 = j.1 then (if G.Adj u v then lamB * W u v else lamA) else 0) * x u i * y v j =
        if i.1 = j.1 then (if G.Adj u v then lamB * (W u v * (x u i * y v j))
          else lamA * (x u i * y v j)) else 0 := by
    intro u i v j; by_cases h1 : i.1 = j.1 <;> by_cases h2 : G.Adj u v <;> simp [h1, h2] <;> ring
  have t2 : ∀ u (i : Fin k) v (j : Fin (k - 1)),
      (if u = v ∧ 1 ≤ i.1 ∧ i.1 ≤ j.1 then lamA else 0) * x u i * y v j =
        if u = v then (if 1 ≤ i.1 ∧ i.1 ≤ j.1 then lamA * (x u i * y v j) else 0) else 0 := by
    intro u i v j
    by_cases h1 : u = v <;> by_cases h2 : 1 ≤ i.1 ∧ i.1 ≤ j.1 <;> simp [h1, h2]; ring
  have t3 : ∀ u (i : Fin k) v (j : Fin (k - 1)),
      (if u = v ∧ 1 ≤ i.1 then -lamA else 0) * x u i * y v j =
        if u = v then (if 1 ≤ i.1 then (-lamA) * (x u i * y v j) else 0) else 0 := by
    intro u i v j; by_cases h1 : u = v <;> by_cases h2 : 1 ≤ i.1 <;> simp [h1, h2]; ring
  have hexpand : ∀ u (i : Fin k) v (j : Fin (k - 1)),
      ((if i.1 = j.1 then (if G.Adj u v then lamB * W u v else lamA) else 0) +
        (if u = v ∧ 1 ≤ i.1 ∧ i.1 ≤ j.1 then lamA else 0) +
        (if u = v ∧ 1 ≤ i.1 then -lamA else 0)) * x u i * y v j =
        (if i.1 = j.1 then (if G.Adj u v then lamB * (W u v * (x u i * y v j))
          else lamA * (x u i * y v j)) else 0) +
          (if u = v then (if 1 ≤ i.1 ∧ i.1 ≤ j.1 then lamA * (x u i * y v j) else 0) else 0) +
          (if u = v then (if 1 ≤ i.1 then (-lamA) * (x u i * y v j) else 0) else 0) :=
      fun u i v j ↦ by
    rw [add_mul, add_mul, add_mul, add_mul, t1 u i v j, t2 u i v j, t3 u i v j]
  simp_rw [hexpand, Finset.sum_add_distrib]
  have hnon : nonEdgePenalty G x y =
      ∑ u : V, ∑ v : V, if ¬G.Adj u v then dirEdgeIndicator x y u v else 0 := rfl
  have hdir : ∀ u v : V,
      dirEdgeIndicator x y u v = ∑ j : Fin (k - 1), x u ⟨j.1, by omega⟩ * y v j :=
    fun _ _ ↦ rfl
  have hfwd : forwardParentPenalty x y =
      ∑ u : V, ∑ i : Fin k, if 1 ≤ i.1 then
        x u i * ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0 := rfl
  have he :
      (∑ u : V, ∑ i : Fin k, ∑ v : V, ∑ j : Fin (k - 1),
        if i.1 = j.1 then (if G.Adj u v then lamB * (W u v * (x u i * y v j))
          else lamA * (x u i * y v j)) else 0) =
        lamB * kmstEdgeCost G W x y + lamA * nonEdgePenalty G x y := by
    have hswap : ∀ u : V,
        (∑ i : Fin k, ∑ v : V, ∑ j : Fin (k - 1),
          if i.1 = j.1 then (if G.Adj u v then lamB * (W u v * (x u i * y v j))
            else lamA * (x u i * y v j)) else 0) =
          ∑ v : V, ∑ j : Fin (k - 1),
            if G.Adj u v then lamB * (W u v * (x u ⟨j.1, by omega⟩ * y v j))
            else lamA * (x u ⟨j.1, by omega⟩ * y v j) := fun u ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (⟨j.1, by omega⟩ : Fin k)]
      · simp
      · intro i _ hne; simp [show i.1 ≠ j.1 from fun h ↦ hne (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hswap]
    rw [kmstEdgeCost_def, hnon, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hdir]
    split_ifs <;> simp only [mul_zero, add_zero, zero_add, Finset.mul_sum]
  have hf :
      (∑ u : V, ∑ i : Fin k, ∑ v : V, ∑ j : Fin (k - 1),
        if u = v then (if 1 ≤ i.1 ∧ i.1 ≤ j.1 then lamA * (x u i * y v j) else 0) else 0) =
        lamA * forwardParentPenalty x y := by
    simp_rw [sum_ite_eq_collapse]
    rw [hfwd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · simp only [hi, true_and, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    · simp [hi]
  have hg :
      (∑ u : V, ∑ i : Fin k, ∑ v : V, ∑ j : Fin (k - 1),
        if u = v then (if 1 ≤ i.1 then (-lamA) * (x u i * y v j) else 0) else 0) =
        -(lamA * ∑ v : V,
          (∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) * (∑ j : Fin (k - 1), y v j)) := by
    simp_rw [sum_ite_eq_collapse]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp
  rw [he, hf, hg]
  ring

/-- Exact polynomial equivalence between `kmstHamiltonian` and the canonical QUBO objective
`Optimization.Qubo.quboObj` for all `z : KMSTVar V k → ℝ`. -/
theorem kmstHamiltonian_eq_quboObj {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ) (lamA lamB : ℝ) {k : ℕ}
    (z : KMSTVar V k → ℝ) :
    kmstHamiltonian G W lamA lamB z =
      Optimization.Qubo.quboObj (kmstQuboMatrix G W lamA lamB) (kmstQuboLinear lamA)
        (kmstQuboConst k lamA) z := by
  rw [Optimization.Qubo.quboObj_eq_sum, kmstHamiltonian_eq_penalties, kmstQuboConst_def]
  set x : V → Fin k → ℝ := kmstX z
  set y : V → Fin (k - 1) → ℝ := kmstY z
  have hxz : ∀ v i, z (Sum.inl (v, i)) = x v i := fun v i ↦ (kmstX_apply z v i).symm
  have hyz : ∀ v j, z (Sum.inr (v, j)) = y v j := fun v j ↦ (kmstY_apply z v j).symm
  have hsplit :
      (∑ p : KMSTVar V k, ∑ q : KMSTVar V k, kmstQuboMatrix G W lamA lamB p q * z p * z q) =
        (∑ p : V × Fin k, ∑ q : V × Fin k,
            kmstQuboMatrix G W lamA lamB (Sum.inl p) (Sum.inl q) * x p.1 p.2 * x q.1 q.2) +
          (∑ p : V × Fin k, ∑ q : V × Fin (k - 1),
            kmstQuboMatrix G W lamA lamB (Sum.inl p) (Sum.inr q) * x p.1 p.2 * y q.1 q.2) +
          (∑ p : V × Fin (k - 1), ∑ q : V × Fin k,
            kmstQuboMatrix G W lamA lamB (Sum.inr p) (Sum.inl q) * y p.1 p.2 * x q.1 q.2) +
          (∑ p : V × Fin (k - 1), ∑ q : V × Fin (k - 1),
            kmstQuboMatrix G W lamA lamB (Sum.inr p) (Sum.inr q) *
              y p.1 p.2 * y q.1 q.2) := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, hxz, hyz]
    ring
  have h21 :
      (∑ p : V × Fin (k - 1), ∑ q : V × Fin k,
          kmstQuboMatrix G W lamA lamB (Sum.inr p) (Sum.inl q) * y p.1 p.2 * x q.1 q.2) =
        -(lamA * ∑ v : V,
          (∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) * (∑ j : Fin (k - 1), y v j)) := by
    simp only [Fintype.sum_prod_type, kmstQuboMatrix_inr_inl]
    have hcol : ∀ (u : V) (j : Fin (k - 1)),
        (∑ v : V, ∑ i : Fin k, (if u = v ∧ 1 ≤ i.1 then -lamA else 0) * y u j * x v i) =
          ∑ i : Fin k, if 1 ≤ i.1 then (-lamA) * (x u i * y u j) else 0 := fun u j ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single u]
      · by_cases hi : 1 ≤ i.1 <;> simp [hi]; ring
      · intro v _ hne; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hcol]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp
  have h22 :
      (∑ p : V × Fin (k - 1), ∑ q : V × Fin (k - 1),
          kmstQuboMatrix G W lamA lamB (Sum.inr p) (Sum.inr q) * y p.1 p.2 * y q.1 q.2) =
        lamA * ∑ v : V, (∑ j : Fin (k - 1), y v j) ^ 2 := by
    simp only [Fintype.sum_prod_type, kmstQuboMatrix_inr_inr]
    have hcol : ∀ (u : V) (j₁ : Fin (k - 1)),
        (∑ v : V, ∑ j₂ : Fin (k - 1), (if u = v then lamA else 0) * y u j₁ * y v j₂) =
          ∑ j₂ : Fin (k - 1), lamA * (y u j₁ * y u j₂) := fun u j₁ ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte]; ring
      · intro v _ hne; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hcol]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hlin :
      (∑ p : KMSTVar V k, kmstQuboLinear lamA p * z p) =
        -2 * lamA * ∑ i : Fin k, ∑ v : V, x v i := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_prod_type, kmstQuboLinear_inl, kmstQuboLinear_inr, zero_mul,
      Finset.sum_const_zero, add_zero, hxz]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hperm : permCollisionPenalty x =
      (∑ v : V, ∑ u : V, if v < u then ∑ i : Fin k, x u i * x v i else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if i < j then ∑ v : V, x v i * x v j else 0) +
        ∑ i : Fin k, (1 - ∑ v : V, x v i) ^ 2 := rfl
  have hpar : parentCountPenaltyKMST x y =
      ∑ v : V, ((∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) - ∑ j : Fin (k - 1), y v j) ^ 2 :=
    rfl
  have hstruct : kmstStructuralPenalty x y =
      permCollisionPenalty x + forwardParentPenalty x y + parentCountPenaltyKMST x y := rfl
  have hperm_sq :
      lamA * (∑ i : Fin k, (∑ v : V, x v i) ^ 2) +
          (-2 * lamA * ∑ i : Fin k, ∑ v : V, x v i) + (k : ℝ) * lamA =
        lamA * ∑ i : Fin k, (1 - ∑ v : V, x v i) ^ 2 := by
    have hk_sum : (k : ℝ) * lamA = lamA * ∑ _i : Fin k, (1 : ℝ) := by simp [mul_comm]
    rw [hk_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hpar_sq :
      lamA * (∑ v : V, (∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) ^ 2) -
          lamA * ∑ v : V,
            (∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) * (∑ j : Fin (k - 1), y v j) +
          -(lamA * ∑ v : V,
            (∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) * (∑ j : Fin (k - 1), y v j)) +
          lamA * ∑ v : V, (∑ j : Fin (k - 1), y v j) ^ 2 =
        lamA * parentCountPenaltyKMST x y := by
    rw [hpar, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsplit, sum_kmst_inl_inl, sum_kmst_inl_inr, h21, h22, hlin, hstruct, hperm]
  linarith [hperm_sq, hpar_sq]

/-- Off-diagonal interaction bound `O(|V|^2 k + |V| k^2)` for `kmstQuboMatrix`. -/
theorem card_kmstQuboMatrix_offDiag_ne_zero_le {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → V → ℝ)
    (lamA lamB : ℝ) (k : ℕ) :
    ((Finset.univ : Finset (KMSTVar V k × KMSTVar V k)).filter fun p ↦
        p.1 ≠ p.2 ∧ kmstQuboMatrix G W lamA lamB p.1 p.2 ≠ 0).card ≤
      4 * (Fintype.card V ^ 2 * k + Fintype.card V * k ^ 2) := by
  let fiber : V → Finset (KMSTVar V k) := fun v ↦
    Finset.univ.image (fun i : Fin k ↦ Sum.inl (v, i)) ∪
      Finset.univ.image (fun j : Fin (k - 1) ↦ Sum.inr (v, j))
  let sameVertex : Finset (KMSTVar V k × KMSTVar V k) :=
    Finset.univ.biUnion fun v : V ↦ fiber v ×ˢ fiber v
  let samePos : Finset (KMSTVar V k × KMSTVar V k) :=
    Finset.univ.image fun p : V × V × Fin k ↦ (Sum.inl (p.1, p.2.2), Sum.inl (p.2.1, p.2.2))
  let edgeCross : Finset (KMSTVar V k × KMSTVar V k) :=
    Finset.univ.image fun p : V × V × Fin (k - 1) ↦
      (Sum.inl (p.1, ⟨p.2.2.1, by omega⟩), Sum.inr (p.2.1, p.2.2))
  have hsub :
      ((Finset.univ : Finset (KMSTVar V k × KMSTVar V k)).filter fun p ↦
          p.1 ≠ p.2 ∧ kmstQuboMatrix G W lamA lamB p.1 p.2 ≠ 0) ⊆
        sameVertex ∪ samePos ∪ edgeCross := by
    intro pq hpq
    have hne0 : kmstQuboMatrix G W lamA lamB pq.1 pq.2 ≠ 0 := (Finset.mem_filter.mp hpq).2.2
    rcases pq with ⟨p, q⟩
    rcases p with ⟨u, i⟩ | ⟨u, j⟩ <;> rcases q with ⟨v, i'⟩ | ⟨v, j'⟩
    · by_cases huv : u = v
      · subst huv
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_product.mpr ⟨?_, ?_⟩⟩ <;>
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · have hii' : i = i' := by
          by_contra hne; apply hne0; simp [kmstQuboMatrix_inl_inl, huv, hne]
        subst hii'
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(u, v, i), Finset.mem_univ _, rfl⟩))
    · by_cases huv : u = v
      · subst huv
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · have hij : i.1 = j'.1 := by
          by_contra hne; apply hne0; simp [kmstQuboMatrix_inl_inr, huv, hne]
        refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(u, v, j'), Finset.mem_univ _, ?_⟩)
        exact Prod.ext (congrArg (fun x ↦ Sum.inl (u, x)) (Fin.ext hij).symm) rfl
    · have huv : u = v := by
        by_contra hne; apply hne0; simp [kmstQuboMatrix_inr_inl, hne]
      subst huv
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · have huv : u = v := by
        by_contra hne; apply hne0; simp [kmstQuboMatrix_inr_inr, hne]
      subst huv
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_product.mpr ⟨?_, ?_⟩⟩ <;>
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hfiber_card : ∀ v : V, (fiber v).card ≤ 2 * k := fun v ↦ by
    have h1 : (fiber v).card ≤
        (Finset.univ.image (fun i : Fin k ↦ (Sum.inl (v, i) : KMSTVar V k))).card +
          (Finset.univ.image (fun j : Fin (k - 1) ↦ (Sum.inr (v, j) : KMSTVar V k))).card :=
      Finset.card_union_le _ _
    have h2 :
        (Finset.univ.image (fun i : Fin k ↦ (Sum.inl (v, i) : KMSTVar V k))).card ≤ k :=
      (Finset.card_image_le).trans (by simp)
    have h3 :
        (Finset.univ.image (fun j : Fin (k - 1) ↦ (Sum.inr (v, j) : KMSTVar V k))).card ≤
          k - 1 :=
      (Finset.card_image_le).trans (by simp)
    omega
  have hsameVertex : sameVertex.card ≤ 4 * (Fintype.card V * k ^ 2) := by
    calc
      sameVertex.card ≤ ∑ v : V, (fiber v ×ˢ fiber v).card := Finset.card_biUnion_le
      _ = ∑ v : V, (fiber v).card * (fiber v).card :=
        Finset.sum_congr rfl fun v _ ↦ Finset.card_product _ _
      _ ≤ ∑ _v : V, (2 * k) * (2 * k) :=
        Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul (hfiber_card v) (hfiber_card v)
      _ = 4 * (Fintype.card V * k ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hsamePos : samePos.card ≤ Fintype.card V ^ 2 * k :=
    (Finset.card_image_le).trans (by simp [Fintype.card_prod, pow_two, mul_assoc])
  have hedgeCross : edgeCross.card ≤ Fintype.card V ^ 2 * k := by
    calc
      edgeCross.card ≤ Fintype.card (V × V × Fin (k - 1)) :=
        (Finset.card_image_le).trans (by simp)
      _ = Fintype.card V ^ 2 * (k - 1) := by simp [Fintype.card_prod, pow_two, mul_assoc]
      _ ≤ Fintype.card V ^ 2 * k := Nat.mul_le_mul_left _ (Nat.sub_le k 1)
  calc
    ((Finset.univ : Finset (KMSTVar V k × KMSTVar V k)).filter fun p ↦
        p.1 ≠ p.2 ∧ kmstQuboMatrix G W lamA lamB p.1 p.2 ≠ 0).card
        ≤ (sameVertex ∪ samePos ∪ edgeCross).card := Finset.card_le_card hsub
    _ ≤ (sameVertex ∪ samePos).card + edgeCross.card := Finset.card_union_le _ _
    _ ≤ sameVertex.card + samePos.card + edgeCross.card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 4 * (Fintype.card V * k ^ 2) + Fintype.card V ^ 2 * k + Fintype.card V ^ 2 * k :=
      Nat.add_le_add (Nat.add_le_add hsameVertex hsamePos) hedgeCross
    _ ≤ 4 * (Fintype.card V ^ 2 * k + Fintype.card V * k ^ 2) := by omega

end QuboMatrix

section SoundnessAndOptimality

private lemma sum_dirEdgeIndicator_witness {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (w : RootedTreeOrdering V k) :
    (∑ u : V, ∑ v : V, dirEdgeIndicator (ordPosX w) (ordParY w) u v) = (k : ℝ) - 1 := by
  simp_rw [dirEdgeIndicator_witness]
  have hinner : ∀ u v : V,
      (if ∃ (i : Fin k) (hi : 1 ≤ i.1),
        w.ord ⟨(w.par i hi).1, by omega⟩ = u ∧ w.ord i = v then (1 : ℝ) else 0) =
        ∑ i : Fin k, if hi : 1 ≤ i.1 then
          (if w.ord ⟨(w.par i hi).1, by omega⟩ = u ∧ w.ord i = v then 1 else 0) else 0 := by
    intro u v
    split_ifs with hex
    · rcases hex with ⟨i, hi, hu, hv⟩
      rw [Finset.sum_eq_single i]
      · simp [hi, hu, hv]
      · intro i' _ hne
        split_ifs with hi' h2
        · exact absurd (w.ord.injective (h2.2.trans hv.symm)) hne
        · rfl
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
      split_ifs with hi h2
      · exact absurd ⟨i, hi, h2⟩ hex
      · rfl
      · rfl
  simp_rw [hinner]
  have hswap1 :
      (∑ u : V, ∑ v : V, ∑ i : Fin k, if hi : 1 ≤ i.1 then
        (if w.ord ⟨(w.par i hi).1, by omega⟩ = u ∧ w.ord i = v then (1 : ℝ) else 0) else 0) =
        ∑ v : V, ∑ i : Fin k, ∑ u : V, if hi : 1 ≤ i.1 then
          (if w.ord ⟨(w.par i hi).1, by omega⟩ = u ∧ w.ord i = v then 1 else 0) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [Finset.sum_comm]
  rw [hswap1, Finset.sum_comm]
  have heach : ∀ i : Fin k,
      (∑ v : V, ∑ u : V, if hi : 1 ≤ i.1 then
        (if w.ord ⟨(w.par i hi).1, by omega⟩ = u ∧ w.ord i = v then (1 : ℝ) else 0) else 0) =
        if 1 ≤ i.1 then 1 else 0 := by
    intro i
    by_cases hi : 1 ≤ i.1
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
      rw [Finset.sum_eq_single (w.ord i)]
      · rw [Finset.sum_eq_single (w.ord ⟨(w.par i hi).1, by omega⟩)]
        · simp
        · intro u _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro v _ hne
        exact Finset.sum_eq_zero fun u _ ↦ by simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp [hi]
  simp_rw [heach]
  have hboole : (∑ i : Fin k, if 1 ≤ i.1 then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun i : Fin k ↦ 1 ≤ i.1).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hcompl : (Finset.univ.filter fun i : Fin k ↦ 1 ≤ i.1) = Finset.univ.erase ⟨0, hk⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff]
    exact ⟨fun h1 ↦ ⟨Nat.one_le_iff_ne_zero.mp h1, trivial⟩,
      fun ⟨h0, _⟩ ↦ Nat.one_le_iff_ne_zero.mpr h0⟩
  rw [hboole, hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
    Nat.cast_sub hk, Nat.cast_one]

private lemma edgeWeightSum_orderingTree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {W : V → V → ℝ} (hW : ∀ u v, W u v = W v u)
    {Wmax : ℝ} (hWmax : ∀ u v, G.Adj u v → W u v ≤ Wmax)
    {k : ℕ} (hk : 1 ≤ k) (w : RootedTreeOrdering V k) [DecidableRel (orderingTree w).Adj]
    (hle : orderingTree w ≤ G) :
    edgeWeightSum W (orderingTree w) ≤ ((k : ℝ) - 1) * Wmax := by
  classical
  rw [edgeWeightSum_orderingTree w hW]
  calc
    (∑ u : V, ∑ v : V, W u v * dirEdgeIndicator (ordPosX w) (ordParY w) u v)
        ≤ ∑ u : V, ∑ v : V, Wmax * dirEdgeIndicator (ordPosX w) (ordParY w) u v := by
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      rw [dirEdgeIndicator_witness]
      split_ifs with hex
      · rcases hex with ⟨i, hi, h⟩
        have hadj : G.Adj u v := hle ((orderingTree_adj_iff w u v).mpr ⟨i, hi, Or.inl h⟩)
        simpa using hWmax u v hadj
      · simp
    _ = Wmax * ∑ u : V, ∑ v : V, dirEdgeIndicator (ordPosX w) (ordParY w) u v := by
      simp_rw [← Finset.mul_sum]
    _ = ((k : ℝ) - 1) * Wmax := by rw [sum_dirEdgeIndicator_witness hk w, mul_comm]

private lemma kmstEdgeCost_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {W : V → V → ℝ} (hW_nonneg : ∀ u v, G.Adj u v → 0 ≤ W u v)
    {k : ℕ} {x : V → Fin k → ℝ} {y : V → Fin (k - 1) → ℝ}
    (hx : IsBinaryMatrix x) (hy : IsBinaryMatrix y) :
    0 ≤ kmstEdgeCost G W x y := by
  rw [kmstEdgeCost_def]
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs with hadj
  · exact mul_nonneg (hW_nonneg u v hadj)
      (Finset.sum_nonneg fun j _ ↦ hx.mul_nonneg hy u ⟨j.1, by omega⟩ v j)
  · exact le_rfl

private lemma edgeWeightSum_congr_decidable {V : Type*} [Fintype V] (W : V → V → ℝ)
    (T : SimpleGraph V) (inst₁ inst₂ : DecidableRel T.Adj) :
    @edgeWeightSum V _ W T inst₁ = @edgeWeightSum V _ W T inst₂ := by
  have : inst₁ = inst₂ := Subsingleton.elim inst₁ inst₂
  subst this
  rfl

/-- Strict penalty gap (`paper.tex:230`): when `\lambda_A > \lambda_B |V| W_{\max}` and
`\lambda_B > 0`, every invalid or non-subgraph binary vector has strictly larger `kmstHamiltonian`
energy than every feasible `k`-tree witness. -/
theorem kmstHamiltonian_lt_of_invalid {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : V → V → ℝ}
    (hW : ∀ u v, W u v = W v u) (hW_nonneg : ∀ u v, G.Adj u v → 0 ≤ W u v)
    {Wmax : ℝ} (hWmax_nonneg : 0 ≤ Wmax) (hWmax : ∀ u v, G.Adj u v → W u v ≤ Wmax)
    {lamA lamB : ℝ} (hlamB : 0 < lamB)
    (hlamA : lamB * (Fintype.card V : ℝ) * Wmax < lamA)
    {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V)
    (w₀ : RootedTreeOrdering V k) (hw₀ : orderingTree w₀ ≤ G)
    {z : KMSTVar V k → ℝ} (hz : UnitCommitment.IsBinaryVec z)
    (hinv : ¬∃ w : RootedTreeOrdering V k,
      z = kmstVec (ordPosX w) (ordParY w) ∧ orderingTree w ≤ G) :
    kmstHamiltonian G W lamA lamB (kmstVec (ordPosX w₀) (ordParY w₀)) <
      kmstHamiltonian G W lamA lamB z := by
  classical
  have hlamA_pos : 0 < lamA := by
    have hnonneg : 0 ≤ lamB * (Fintype.card V : ℝ) * Wmax :=
      mul_nonneg (mul_nonneg hlamB.le (Nat.cast_nonneg _)) hWmax_nonneg
    linarith
  have hfeas_lt :
      kmstHamiltonian G W lamA lamB (kmstVec (ordPosX w₀) (ordParY w₀)) < lamA := by
    rw [kmstHamiltonian_witness G hW lamA lamB w₀ hw₀]
    have hweight : edgeWeightSum W (orderingTree w₀) ≤ ((k : ℝ) - 1) * Wmax :=
      edgeWeightSum_orderingTree_le G hW hWmax hk w₀ hw₀
    have hk_le : (k : ℝ) - 1 ≤ (Fintype.card V : ℝ) := by
      have : (k : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hkV
      linarith
    have hmul : lamB * edgeWeightSum W (orderingTree w₀) ≤
        lamB * (Fintype.card V : ℝ) * Wmax := by
      calc
        lamB * edgeWeightSum W (orderingTree w₀) ≤ lamB * (((k : ℝ) - 1) * Wmax) :=
          mul_le_mul_of_nonneg_left hweight hlamB.le
        _ = (lamB * ((k : ℝ) - 1)) * Wmax := by ring
        _ ≤ (lamB * (Fintype.card V : ℝ)) * Wmax :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hlamB.le) hWmax_nonneg
        _ = lamB * (Fintype.card V : ℝ) * Wmax := by ring
    linarith
  have hinv_ge : lamA ≤ kmstHamiltonian G W lamA lamB z := by
    rw [kmstHamiltonian_eq_penalties]
    have hbin := (isBinaryVec_iff_kmstX_kmstY z).mp hz
    have hcost : 0 ≤ lamB * kmstEdgeCost G W (kmstX z) (kmstY z) :=
      mul_nonneg hlamB.le (kmstEdgeCost_nonneg G hW_nonneg hbin.1 hbin.2)
    have hpen_sum : 1 ≤ nonEdgePenalty G (kmstX z) (kmstY z) +
        kmstStructuralPenalty (kmstX z) (kmstY z) := by
      by_cases henc : EncodesRootedTreeOrdering k (kmstX z) (kmstY z)
      · rcases henc with ⟨w, hx, hy⟩
        have hnot_le : ¬(orderingTree w ≤ G) := by
          intro hle; apply hinv; refine ⟨w, ?_, hle⟩; rw [← kmstVec_kmstX_kmstY z, hx, hy]
        have h1 : 1 ≤ nonEdgePenalty G (kmstX z) (kmstY z) := by
          rw [hx, hy]; exact one_le_nonEdgePenalty_of_not_le G w hnot_le
        have h2 := kmstStructuralPenalty_nonneg hbin.1 hbin.2
        linarith
      · have h1 := nonEdgePenalty_nonneg G hbin.1 hbin.2
        have h2 := one_le_kmstStructuralPenalty_of_not hbin.1 hbin.2 henc
        linarith
    have hpen_scaled : lamA ≤ lamA * (nonEdgePenalty G (kmstX z) (kmstY z) +
        kmstStructuralPenalty (kmstX z) (kmstY z)) := by nlinarith
    linarith
  linarith

/-- **Soundness and Optimality of the `k`-MST QUBO Formulation** (`paper.tex:194-232`):
under `\lambda_A > \lambda_B |V| W_{\max}` and `\lambda_B > 0` on a graph admitting at least one
`k`-vertex tree, a vector `z` minimizes the `k`-MST QUBO objective iff it encodes a valid
`k`-tree subgraph `orderingTree w ≤ G` whose edge weight is minimal among all connected
subgraphs of `G` on at least `k` vertices (and hence among all `k`-tree subgraphs). -/
theorem kmst_qubo_sound_and_optimal {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : V → V → ℝ}
    (hW : ∀ u v, W u v = W v u) (hW_nonneg : ∀ u v, G.Adj u v → 0 ≤ W u v)
    {Wmax : ℝ} (hWmax_nonneg : 0 ≤ Wmax) (hWmax : ∀ u v, G.Adj u v → W u v ≤ Wmax)
    {lamA lamB : ℝ} (hlamB : 0 < lamB)
    (hlamA : lamB * (Fintype.card V : ℝ) * Wmax < lamA)
    {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V)
    (hfeas : ∃ S₀ T₀, IsKTreeSubgraph G k S₀ T₀)
    (z : KMSTVar V k → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (kmstQuboMatrix G W lamA lamB)
        (kmstQuboLinear lamA) (kmstQuboConst k lamA) z ↔
      ∃ w : RootedTreeOrdering V k,
        z = kmstVec (ordPosX w) (ordParY w) ∧
          IsKTreeSubgraph G k (orderingVertexSet w) (orderingTree w) ∧
          ∀ (S' : Finset V) (H' : SimpleGraph V) [DecidableRel H'.Adj],
            H' ≤ G → k ≤ S'.card → (H'.induce (S' : Set V)).Connected →
              ∀ [DecidableRel (orderingTree w).Adj],
                edgeWeightSum W (orderingTree w) ≤ edgeWeightSum W H' := by
  classical
  constructor
  · intro hmin
    have hz_bin := hmin.isBinaryVec
    rcases hfeas with ⟨S₀, T₀, hKT₀⟩
    rcases exists_validTreeWitness_of_isKTreeSubgraph hk hKT₀ with ⟨w₀, _, hw₀_eq⟩
    have hw₀_le : orderingTree w₀ ≤ G := by rw [hw₀_eq]; exact hKT₀.1
    have hz₀_bin : UnitCommitment.IsBinaryVec (kmstVec (ordPosX w₀) (ordParY w₀)) :=
      (isBinaryVec_kmstVec_iff _ _).mpr ⟨isBinaryMatrix_ordPosX w₀, isBinaryMatrix_ordParY w₀⟩
    have hle_z₀ : kmstHamiltonian G W lamA lamB z ≤
        kmstHamiltonian G W lamA lamB (kmstVec (ordPosX w₀) (ordParY w₀)) := by
      simpa only [kmstHamiltonian_eq_quboObj] using hmin.le_of_isBinaryVec hz₀_bin
    have hex_w : ∃ w : RootedTreeOrdering V k,
        z = kmstVec (ordPosX w) (ordParY w) ∧ orderingTree w ≤ G := by
      by_contra hinv
      have hlt := kmstHamiltonian_lt_of_invalid G hW hW_nonneg hWmax_nonneg hWmax
        hlamB hlamA hk hkV w₀ hw₀_le hz_bin hinv
      linarith
    rcases hex_w with ⟨w, rfl, hw_le⟩
    refine ⟨w, rfl, isKTreeSubgraph_orderingTree G hk w hw_le, ?_⟩
    intro S' H' instH' hHG hScard hconn instW
    rcases exists_kTreeSubgraph_le_of_connected hk hHG hScard hconn hW_nonneg with
      ⟨S'', T'', instT'', hKT'', hweight_le⟩
    rcases exists_validTreeWitness_of_isKTreeSubgraph hk hKT'' with ⟨w'', _, hw''_eq⟩
    have hw''_le : orderingTree w'' ≤ G := by rw [hw''_eq]; exact hKT''.1
    have hz''_bin : UnitCommitment.IsBinaryVec (kmstVec (ordPosX w'') (ordParY w'')) :=
      (isBinaryVec_kmstVec_iff _ _).mpr ⟨isBinaryMatrix_ordPosX w'', isBinaryMatrix_ordParY w''⟩
    have hobj_le :
        kmstHamiltonian G W lamA lamB (kmstVec (ordPosX w) (ordParY w)) ≤
          kmstHamiltonian G W lamA lamB (kmstVec (ordPosX w'') (ordParY w'')) := by
      simpa only [kmstHamiltonian_eq_quboObj] using hmin.le_of_isBinaryVec hz''_bin
    rw [kmstHamiltonian_witness G hW lamA lamB w hw_le,
      kmstHamiltonian_witness G hW lamA lamB w'' hw''_le] at hobj_le
    have hweight_w : edgeWeightSum W (orderingTree w) ≤ edgeWeightSum W (orderingTree w'') :=
      (mul_le_mul_iff_right₀ hlamB).mp hobj_le
    have heq_T'' : edgeWeightSum W (orderingTree w'') = @edgeWeightSum V _ W T'' instT'' := by
      subst hw''_eq; exact edgeWeightSum_congr_decidable W (orderingTree w'') _ instT''
    linarith
  · rintro ⟨w, rfl, hKT, hopt⟩
    rw [Optimization.Qubo.isQUBOMinSol_def]; refine ⟨?_, ?_⟩
    · exact (isBinaryVec_kmstVec_iff _ _).mpr
        ⟨isBinaryMatrix_ordPosX w, isBinaryMatrix_ordParY w⟩
    · intro z' hz'
      rw [← kmstHamiltonian_eq_quboObj, ← kmstHamiltonian_eq_quboObj]
      by_cases hvalid : ∃ w' : RootedTreeOrdering V k,
          z' = kmstVec (ordPosX w') (ordParY w') ∧ orderingTree w' ≤ G
      · rcases hvalid with ⟨w', rfl, hw'_le⟩
        have hKT' := isKTreeSubgraph_orderingTree G hk w' hw'_le
        have hle_w : edgeWeightSum W (orderingTree w) ≤ edgeWeightSum W (orderingTree w') :=
          hopt (orderingVertexSet w') (orderingTree w') hw'_le
            (by rw [card_orderingVertexSet]) hKT'.2.2.2.connected
        rw [kmstHamiltonian_witness G hW lamA lamB w hKT.1,
          kmstHamiltonian_witness G hW lamA lamB w' hw'_le]
        exact mul_le_mul_of_nonneg_left hle_w hlamB.le
      · exact le_of_lt (kmstHamiltonian_lt_of_invalid G hW hW_nonneg hWmax_nonneg hWmax
          hlamB hlamA hk hkV w hKT.1 hz' hvalid)

end SoundnessAndOptimality

section ConcreteWitness

/-- Explicit symmetric edge-weight matrix on `Fin 3` giving weight `1` to `{0, 1}` and weight `2`
to all other pairs. -/
@[expose]
def exampleKMSTWeight (u v : Fin 3) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 else 2

lemma exampleKMSTWeight_def (u v : Fin 3) :
    exampleKMSTWeight u v = if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 else 2 :=
  rfl

lemma exampleKMSTWeight_symm (u v : Fin 3) :
    exampleKMSTWeight u v = exampleKMSTWeight v u := by
  fin_cases u <;> fin_cases v <;> simp [exampleKMSTWeight]

lemma exampleKMSTWeight_ge_one (u v : Fin 3) : 1 ≤ exampleKMSTWeight u v := by
  fin_cases u <;> fin_cases v <;> norm_num [exampleKMSTWeight]

lemma exampleKMSTWeight_le_two (u v : Fin 3) : exampleKMSTWeight u v ≤ 2 := by
  fin_cases u <;> fin_cases v <;> norm_num [exampleKMSTWeight]

/-- Non-vacuity witness on `⊤ : SimpleGraph (Fin 3)` with `k = 2`, `Wmax = 2`, `\lambda_B = 1`,
and `\lambda_A = 7 > 1 * 3 * 2`: all hypotheses of `kmst_qubo_sound_and_optimal` hold jointly,
the optimal witness spanning `{0, 1}` is a global QUBO minimizer, and the zero vector is strictly
suboptimal. -/
theorem kmst_concrete_witness :
    ∃ (w : RootedTreeOrdering (Fin 3) 2),
      Optimization.Qubo.IsQUBOMinSol
          (kmstQuboMatrix (⊤ : SimpleGraph (Fin 3)) exampleKMSTWeight 7 1)
          (kmstQuboLinear 7) (kmstQuboConst 2 7) (kmstVec (ordPosX w) (ordParY w)) ∧
        kmstHamiltonian (⊤ : SimpleGraph (Fin 3)) exampleKMSTWeight 7 1
            (kmstVec (ordPosX w) (ordParY w)) <
          kmstHamiltonian (⊤ : SimpleGraph (Fin 3)) exampleKMSTWeight 7 1
            (0 : KMSTVar (Fin 3) 2 → ℝ) := by
  classical
  let w : RootedTreeOrdering (Fin 3) 2 :=
    { ord := Fin.castLEEmb (by decide : 2 ≤ 3)
      par := fun _ _ ↦ 0
      par_lt := fun i hi ↦ by fin_cases i <;> simp at hi ⊢ }
  have hw_le : orderingTree w ≤ (⊤ : SimpleGraph (Fin 3)) := fun u v hadj ↦
    (orderingTree w).ne_of_adj hadj
  have hKT := isKTreeSubgraph_orderingTree (⊤ : SimpleGraph (Fin 3)) (by omega) w hw_le
  have hW_nonneg : ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v →
      0 ≤ exampleKMSTWeight u v := fun u v _ ↦ by linarith [exampleKMSTWeight_ge_one u v]
  have hWmax : ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj u v →
      exampleKMSTWeight u v ≤ 2 := fun u v _ ↦ exampleKMSTWeight_le_two u v
  have hlamA : (1 : ℝ) * (Fintype.card (Fin 3) : ℝ) * 2 < 7 := by norm_num
  have hfeas : ∃ S₀ T₀, IsKTreeSubgraph (⊤ : SimpleGraph (Fin 3)) 2 S₀ T₀ :=
    ⟨orderingVertexSet w, orderingTree w, hKT⟩
  have hedge_w : ∀ [DecidableRel (orderingTree w).Adj],
      edgeWeightSum exampleKMSTWeight (orderingTree w) = 1 := by
    intro inst
    rw [edgeWeightSum_orderingTree w exampleKMSTWeight_symm]
    have hterm : ∀ u v : Fin 3,
        dirEdgeIndicator (ordPosX w) (ordParY w) u v = if u = 0 ∧ v = 1 then 1 else 0 := by
      intro u v
      rw [dirEdgeIndicator_witness]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        rcases h1 with ⟨i, hi, hu, hv⟩
        fin_cases i
        · simp at hi
        · simp only [w, Fin.castLEEmb_apply, Fin.val_zero] at hu hv
          exact h2 ⟨hu.symm, hv.symm⟩
      · exfalso; rcases h2 with ⟨rfl, rfl⟩; exact h1 ⟨1, by simp, rfl, rfl⟩
      · rfl
    simp_rw [hterm]
    rw [Fin.sum_univ_three]
    simp [exampleKMSTWeight]
  have hmin :
      Optimization.Qubo.IsQUBOMinSol
        (kmstQuboMatrix (⊤ : SimpleGraph (Fin 3)) exampleKMSTWeight 7 1)
        (kmstQuboLinear 7) (kmstQuboConst 2 7) (kmstVec (ordPosX w) (ordParY w)) := by
    refine (kmst_qubo_sound_and_optimal (⊤ : SimpleGraph (Fin 3)) exampleKMSTWeight_symm
      hW_nonneg (by norm_num) hWmax (by norm_num) hlamA (by omega) (by norm_num) hfeas
      (kmstVec (ordPosX w) (ordParY w))).mpr ⟨w, rfl, hKT, ?_⟩
    intro S' H' instH' _ hScard hconn instW
    rw [hedge_w]
    rcases Finset.one_lt_card.mp (by omega : 1 < S'.card) with ⟨a, ha, b, hb, hab⟩
    obtain ⟨walk⟩ := hconn.preconnected ⟨a, Finset.mem_coe.mpr ha⟩ ⟨b, Finset.mem_coe.mpr hb⟩
    have hne : (⟨a, Finset.mem_coe.mpr ha⟩ : S') ≠ ⟨b, Finset.mem_coe.mpr hb⟩ := fun h ↦
      hab (congrArg Subtype.val h)
    cases walk with
    | nil => exact absurd rfl hne
    | @cons _ v _ hadj _ =>
      have hadj_H : H'.Adj a v.1 := hadj
      have hpair : (a, v.1) ≠ (v.1, a) := fun h ↦ H'.ne_of_adj hadj_H (congrArg Prod.fst h)
      have hsub_sum :
          (if H'.Adj a v.1 then exampleKMSTWeight a v.1 else 0) +
            (if H'.Adj v.1 a then exampleKMSTWeight v.1 a else 0) ≤
            ∑ p : Fin 3 × Fin 3, if H'.Adj p.1 p.2 then exampleKMSTWeight p.1 p.2 else 0 := by
        have hnonneg : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
            0 ≤ if H'.Adj p.1 p.2 then exampleKMSTWeight p.1 p.2 else 0 := fun p _ ↦ by
          split_ifs
          · linarith [exampleKMSTWeight_ge_one p.1 p.2]
          · exact le_rfl
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({(a, v.1), (v.1, a)} : Finset (Fin 3 × Fin 3)))
          (fun p hp _ ↦ hnonneg p hp)
        rw [Finset.sum_pair hpair] at hle
        exact hle
      have hdouble_ge : (2 : ℝ) ≤ ∑ u : Fin 3, ∑ v : Fin 3,
          if H'.Adj u v then exampleKMSTWeight u v else 0 := by
        rw [← Fintype.sum_prod_type']
        have h1 := exampleKMSTWeight_ge_one a v.1
        have h2 := exampleKMSTWeight_ge_one v.1 a
        have hadj_H' := hadj_H.symm
        simp only [hadj_H, hadj_H', ↓reduceIte] at hsub_sum
        linarith
      have hedge_def : edgeWeightSum exampleKMSTWeight H' =
          (∑ u : Fin 3, ∑ v : Fin 3, if H'.Adj u v then exampleKMSTWeight u v else 0) / 2 := rfl
      rw [hedge_def]
      linarith
  have hzero_not : ¬∃ w' : RootedTreeOrdering (Fin 3) 2,
      (0 : KMSTVar (Fin 3) 2 → ℝ) = kmstVec (ordPosX w') (ordParY w') ∧ orderingTree w' ≤ ⊤ := by
    rintro ⟨w', hw', _⟩
    have h0 := congrFun hw' (Sum.inl (w'.ord 0, 0))
    simp only [Pi.zero_apply, kmstVec_inl, ordPosX_apply, ↓reduceIte] at h0
    norm_num at h0
  refine ⟨w, hmin, ?_⟩
  exact kmstHamiltonian_lt_of_invalid (⊤ : SimpleGraph (Fin 3)) exampleKMSTWeight_symm
    hW_nonneg (by norm_num) hWmax (by norm_num) hlamA (by omega) (by norm_num) w hw_le
    UnitCommitment.isBinaryVec_zero hzero_not

end ConcreteWitness

end Papers.arxiv_2209_05024
